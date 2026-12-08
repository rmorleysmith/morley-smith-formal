#!/usr/bin/env python3
"""Apply docs/naming-map.tsv: move the batch folders of tau-track/TauTrack to folders named by subject.

    python3 scripts/apply_naming_map.py --check     report only (unmapped files, name clashes, unresolved references)
    python3 scripts/apply_naming_map.py --apply     git mv, then rewrite imports, namespaces and references
    python3 scripts/apply_naming_map.py --markdown  write docs/NAMING-MAP.md from the table

What is rewritten.

* A moved file `Sxx/Name.lean` becomes `Folder/NewName.lean`; its declarations move from the
  namespace `TauTrack.Sxx` to `TauTrack.Folder` (a sub-namespace keeps its last part:
  `TauTrack.S54.Lattice` becomes `TauTrack.<Folder>.Lattice`).
* One batch namespace is split over several folders. Names that used to be found because two
  files shared a namespace are found afterwards because each `namespace TauTrack.Folder` line
  is followed by an `open` of the other folders the old namespace went to (only those the file
  imports, directly or not).
* `open TauTrack.Sxx` becomes an `open` of the folders that namespace went to (again only those
  imported). `open TauTrack.Sxx (a b)` is split by where `a` and `b` are declared.
* A qualified name `TauTrack.Sxx.foo` or `Sxx.foo` is resolved through an index of the
  declarations and becomes `TauTrack.Folder.foo`.
* Paths (`TauTrack/Sxx/Name.lean`, `Sxx/Name.lean`) and module names (`TauTrack.Sxx.Name`) in
  Lean comments, in `docs/`, in `scripts/` and in the README are rewritten. A bare `Name.lean` is
  rewritten to `Folder/NewName.lean` when it names exactly one moved module, or the one in the
  batch that the surrounding file belongs to.

Batch labels in prose ("S52 step 3") are left alone: they are the key to the progress logs.
"""
import argparse
import os
import re
import subprocess
import sys
from collections import defaultdict, OrderedDict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TT = os.path.join(ROOT, "tau-track", "TauTrack")
MAP = os.path.join(ROOT, "docs", "naming-map.tsv")
SKIP_TEXT = {"the brief of the tidying", "docs/NAMING-MAP.md", "docs/naming-map.tsv", "docs/INVENTORY.md",
             "docs/inventory.json", "scripts/apply_naming_map.py", "the record of the tidying",
             "the record of the tidying"}

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|notation|infixl|infixr|infix|prefix)"
    r"\s+([^\s:({\[⦃]+)")
IDENT = r"[^\W\d][\w'!?]*"
QUAL = re.compile(r"(?<![\w./«-])((?:TauTrack\.)?S\d\d(?:\.Systole)?(?:\." + IDENT + r")+)")
BATCHNS = re.compile(r"^TauTrack\.S\d\d(?=\.|$)")
# Batch folders whose work is still in progress: their files stay where they are until the batch is done
# (they are not promoted; scripts/build_promote.py holds them). A finished file of such a folder that a
# promoted file needs is mapped like any other.
UNFINISHED = ("S73/", "S75/", "S56/EulerCoeffBad", "S56/Modularity32All", "S62/GaloisFrobenius")


def read(p):
    with open(p, encoding="utf-8") as fh:
        return fh.read()


def load_map():
    m = OrderedDict()
    for line in read(MAP).splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        a, b = line.split("\t")[:2]
        m[a.strip()] = b.strip()
    return m


def strip_comments(src):
    out, depth, i, n = [], 0, 0, len(src)
    in_str = False
    while i < n:
        two = src[i:i + 2]
        c = src[i]
        if depth == 0 and in_str:
            out.append(c)
            if c == "\\":
                out.append(src[i + 1:i + 2]); i += 2; continue
            if c == '"':
                in_str = False
            i += 1
        elif two == "/-":
            depth += 1; i += 2
        elif two == "-/" and depth:
            depth -= 1; i += 2
        elif depth:
            if c == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif c == '"':
            in_str = True; out.append(c); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


class File:
    """A Lean file. `rel` is always its OLD path (the key of every index); `cur` is where it is now."""

    def __init__(self, cur, nmap, rev):
        self.cur = cur
        if cur in nmap:
            self.rel, self.new, self.moving, self.already = cur, nmap[cur], True, False
        elif cur in rev:
            self.rel, self.new, self.moving, self.already = rev[cur], cur, False, True
        else:
            self.rel, self.new, self.moving, self.already = cur, cur, False, False
        self.moved = self.moving or self.already
        self.folder = self.new.split("/")[0]
        self.src = read(os.path.join(TT, cur + ".lean"))
        self.lines = self.src.split("\n")
        self.code = strip_comments(self.src).split("\n")
        assert len(self.lines) == len(self.code), cur
        self.module = "TauTrack." + self.rel.replace("/", ".")
        self.newmodule = "TauTrack." + self.new.replace("/", ".")
        self.imports = []
        self.ns_lines = {}                  # line index -> (kind, token, full old namespace)
        self.decls = []                     # (old fqn, line)
        self.namespaces = []                # full old namespaces declared
        self.scan()

    def to_old(self, full):
        """Old name of a namespace or declaration read from a file that an earlier run moved."""
        if not self.already:
            return full
        pre = "TauTrack." + self.folder
        if full == pre or full.startswith(pre + "."):
            oldroot = "TauTrack.S44.Systole" if self.rel.startswith("S44/Systole/") else \
                "TauTrack." + self.rel.split("/")[0]
            return oldroot + full[len(pre):]
        return full

    def rename_ns(self, full):
        """New name of a namespace declared in this file."""
        if not self.moved:
            return full
        if self.rel.startswith("S44/Systole/"):
            full2 = re.sub(r"^TauTrack\.S44\.Systole(?=\.|$)", "TauTrack." + self.folder, full)
            if full2 != full:
                return full2
        return BATCHNS.sub("TauTrack." + self.folder, full)

    def scan(self):
        stack = []
        for i, line in enumerate(self.code):
            m = re.match(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(TauTrack\.[\w.]+)", line)
            if m:
                self.imports.append(m.group(1)); continue
            m = re.match(r"^\s*namespace\s+(\S+)", line)
            if m:
                tok = m.group(1)
                stack.append(("ns", tok))
                full = self.to_old(".".join(t for k, t in stack if k == "ns"))
                self.ns_lines[i] = ("namespace", tok, full)
                self.namespaces.append(full)
                continue
            if re.match(r"^\s*(?:(?:public|private|noncomputable|meta)\s+)*section\b", line) or \
                    re.match(r"^\s*mutual\s*$", line):
                stack.append(("sec", "")); continue
            m = re.match(r"^\s*end(?:\s+(\S+))?\s*$", line)
            if m:
                if stack:
                    k, tok = stack[-1]
                    full = ".".join(t for kk, t in stack if kk == "ns")
                    if k == "ns":
                        self.ns_lines[i] = ("end", m.group(1) or "", full)
                    stack.pop()
                continue
            m = DECL.match(line)
            if m and m.group(1) not in ("notation", "infixl", "infixr", "infix", "prefix"):
                name = m.group(2)
                if name.startswith("_root_."):
                    self.decls.append((name[7:], i))
                else:
                    cur = ".".join(t for k, t in stack if k == "ns")
                    self.decls.append((self.to_old((cur + "." if cur else "") + name), i))


def build(nmap):
    files = {}
    rev = {v: k for k, v in nmap.items()}
    for d, _, fs in os.walk(TT):
        for f in fs:
            if f.endswith(".lean"):
                cur = os.path.relpath(os.path.join(d, f), TT)[:-5]
                F = File(cur, nmap, rev)
                files[F.rel] = F
    bymod = {f.module: f for f in files.values()}
    bynew = {f.newmodule: f for f in files.values()}
    closure = {}

    def clos(f):
        if f.rel in closure:
            return closure[f.rel]
        closure[f.rel] = s = {f.rel}
        for imp in f.imports:
            g = bymod.get(imp) or bynew.get(imp)
            if g:
                s |= clos(g)
        return s
    for f in files.values():
        clos(f)
    ns_new = defaultdict(list)       # old namespace -> [(file rel, new namespace)]
    decl = {}                        # old fqn -> (file, new fqn)
    dups = []
    for f in sorted(files.values(), key=lambda f: f.rel):
        for full in f.namespaces:
            if not BATCHNS.match(full):
                continue
            parts = full.split(".")
            for k in range(2, len(parts) + 1):
                old = ".".join(parts[:k])
                new = f.rename_ns(old)
                if (f.rel, new) not in ns_new[old]:
                    ns_new[old].append((f.rel, new))
        for fq, _ in f.decls:
            cur, _, short = fq.rpartition(".")
            # the namespace part is renamed by the declaring file's rule
            newfq = f.rename_ns(fq) if BATCHNS.match(fq) else fq
            if fq in decl and all(g.rel != f.rel for g, _ in decl[fq]):
                dups.append((fq, decl[fq][0][0].rel, f.rel))
            decl.setdefault(fq, []).append((f, newfq))
    return files, bymod, closure, ns_new, decl, dups


def expand_open(tok, f, closure, ns_new):
    full = tok if tok.startswith("TauTrack.") else "TauTrack." + tok
    cands = ns_new.get(full)
    if not cands:
        return None
    out = []
    for rel, new in cands:
        if rel in closure[f.rel] and new not in out:
            out.append(new)
    if not out:
        out = []
        for rel, new in cands:
            if new not in out:
                out.append(new)
    return out


def pick(cands, clos):
    """The declaration visible from a file with import closure `clos` (or the first, for a document)."""
    if clos is not None:
        for g, n in cands:
            if g.rel in clos:
                return g, n
    return cands[0]


def resolve_qualified(name, decl, bymod, ns_new, report, where, clos=None):
    rel_form = not name.startswith("TauTrack.")
    full = "TauTrack." + name if rel_form else name
    parts = full.split(".")
    for k in range(len(parts), 2, -1):
        pre = ".".join(parts[:k])
        if pre in decl:
            if clos is None and len({n for _, n in decl[pre]}) > 1:
                report.append(f"{name} in {where} names two declarations; took the first")
            new = pick(decl[pre], clos)[1] + "".join("." + p for p in parts[k:])
            return new
        if pre in bymod and bymod[pre].moved and k == len(parts):
            return bymod[pre].newmodule
        if pre in ns_new and len({n for _, n in ns_new[pre]}) == 1:
            return ns_new[pre][0][1] + "".join("." + p for p in parts[k:])
    if full in bymod:
        return bymod[full].newmodule
    report.append(f"unresolved qualified name {name} in {where}")
    return None


class Rewriter:
    def __init__(self, nmap):
        self.nmap = nmap
        (self.files, self.bymod, self.closure, self.ns_new, self.decl, self.dups) = build(nmap)
        self.report = []
        base = defaultdict(list)
        for old in nmap:
            base[old.split("/")[-1]].append(old)
        self.base = base
        allbase = defaultdict(int)
        for rel in self.files:
            allbase[rel.split("/")[-1]] += 1
        self.allbase = allbase
        self.pathre = re.compile(r"(?<![\w.])(?<![\w]/)((?:tau-track/)?(?:TauTrack/)?)(S\d\d(?:/Systole)?/\w+)(?=\.lean\b|\b)")
        self.barere = re.compile(r"(?<![\w/.])(" + "|".join(sorted(map(re.escape, base), key=len, reverse=True)) +
                                 r")\.lean\b")

    # ---- text rules shared by Lean comments, documents and scripts -------------------------------
    def text_rules(self, text, where, batch=None, clos=None):
        def path_sub(m):
            old = m.group(2)
            if old in self.nmap:
                return m.group(1) + self.nmap[old]
            return m.group(0)
        text = self.pathre.sub(path_sub, text)

        def bare_sub(m):
            b = m.group(1)
            cands = self.base[b]
            pick = None
            if batch and f"{batch}/{b}" in self.nmap:
                pick = f"{batch}/{b}"
            elif batch and f"{batch}/Systole/{b}" in self.nmap:
                pick = f"{batch}/Systole/{b}"
            elif len(cands) == 1 and self.allbase[b] == 1:
                pick = cands[0]
            if pick is None:
                self.report.append(f"ambiguous bare file name {b}.lean in {where}")
                return m.group(0)
            ctx = text[max(0, m.start() - 160):m.start()]
            if b in LIBRARY_BASENAMES and re.search(r"Mathlib|eta|η|Δ", ctx) and batch != pick.split("/")[0]:
                # a file of Mathlib with the same name (`Discriminant.lean` is also Mathlib's file for Δ = η²⁴)
                return m.group(0)
            return self.nmap[pick] + ".lean"
        text = self.barere.sub(bare_sub, text)

        def qual_sub(m):
            new = resolve_qualified(m.group(1), self.decl, self.bymod, self.ns_new, self.report, where, clos)
            return new if new else m.group(0)
        text = QUAL.sub(qual_sub, text)
        if not where.endswith(".lean"):
            # a batch folder named as a folder: it no longer exists
            text = re.sub(r"`(tau-track/)?TauTrack/S44/Systole/?`", r"`\1TauTrack/Systole/`", text)
            text = re.sub(r"`(tau-track/)?TauTrack/(S\d\d)/?`",
                          lambda m: f"`{m.group(1) or ''}TauTrack/` (batch {m.group(2)}; present paths in "
                                    f"`docs/NAMING-MAP.md`)", text)
            text = text.replace("`TauTrack/S51/Seed*.lean`",
                                "`TauTrack/WeilSeed/Coordinates.lean`, `Member.lean`, `Transport.lean`")
        return text

    # ---- one Lean file ------------------------------------------------------------------------------
    def rewrite_lean(self, f):
        out = []
        batch = f.rel.split("/")[0] if re.match(r"S\d\d/", f.rel) else None
        where = f.rel + ".lean"
        for i, line in enumerate(f.lines):
            code = f.code[i]
            m = re.match(r"^(\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?)(TauTrack\.[\w.]+)(.*)$", line)
            if m and code.strip():
                g = self.bymod.get(m.group(2))
                out.append(m.group(1) + (g.newmodule if g else m.group(2)) + m.group(3))
                continue
            if i in f.ns_lines:
                kind, tok, full = f.ns_lines[i]
                if kind == "namespace":
                    newtok = tok
                    if BATCHNS.match(tok):
                        newtok = f.rename_ns(tok)
                    elif re.match(r"^S\d\d(\.|$)", tok) and full.startswith("TauTrack.S"):
                        newtok = f.rename_ns("TauTrack." + tok)[len("TauTrack."):]
                    out.append(line.replace(tok, newtok, 1))
                    if BATCHNS.match(full) and f.moving:
                        newfull = f.rename_ns(full)
                        sib = []
                        parts = full.split(".")
                        for k in range(len(parts), 1, -1):
                            for rel, new in self.ns_new.get(".".join(parts[:k]), []):
                                if rel in self.closure[f.rel] and new not in sib and \
                                        not (newfull == new or newfull.startswith(new + ".")):
                                    sib.append(new)
                        if sib:
                            indent = re.match(r"\s*", line).group(0)
                            out.append("")
                            out.append(indent + "open " + " ".join(sib))
                    continue
                if kind == "end" and tok:
                    newtok = tok
                    if BATCHNS.match(tok):
                        newtok = f.rename_ns(tok)
                    elif re.match(r"^S\d\d(\.|$)", tok):
                        newtok = f.rename_ns("TauTrack." + tok)[len("TauTrack."):]
                    out.append(line.replace(tok, newtok, 1))
                    continue
            if re.search(r"\bopen\b", code) and re.search(r"\bS\d\d\b", code):
                out.append(self.rewrite_open(f, line, where))
                continue
            line = self.text_rules(line, where, batch, self.closure[f.rel])
            if code.strip() and re.search(r"(?<![\w.])TauTrack\.S\d\d(?![\w])", strip_comments(line)):
                # a namespace on a continuation line of an `open`
                def tok_sub(mm):
                    ex = expand_open(mm.group(0), f, self.closure, self.ns_new)
                    return " ".join(ex) if ex else mm.group(0)
                line = re.sub(r"(?<![\w.])TauTrack\.S\d\d(?:\.[A-Z]\w*)*(?![\w.])", tok_sub, line)
            out.append(line)
        return "\n".join(out)

    def rewrite_open(self, f, line, where):
        m = re.match(r"^(\s*open\s+)((?:TauTrack\.)?S\d\d[\w.]*)\s*\(([^)]*)\)(.*)$", line)
        if m:
            ids = m.group(3).split()
            full = m.group(2) if m.group(2).startswith("TauTrack.") else "TauTrack." + m.group(2)
            groups = OrderedDict()
            for x in ids:
                d = self.decl.get(full + "." + x)
                if d is not None:
                    d = pick(d, self.closure[f.rel])
                if d is None:
                    self.report.append(f"open ( … ): {x} not found under {full} in {where}")
                    continue
                groups.setdefault(d[1].rsplit("." + x, 1)[0], []).append(x)
            return "\n".join(f"{m.group(1)}{ns} ({' '.join(xs)}){m.group(4)}" for ns, xs in groups.items())

        def tok_sub(mm):
            ex = expand_open(mm.group(0), f, self.closure, self.ns_new)
            if ex is None:
                self.report.append(f"open: unknown namespace {mm.group(0)} in {where}")
                return mm.group(0)
            return " ".join(ex)
        pre, sep, rest = line.partition("open")
        new = re.sub(r"(?<![\w.])(?:TauTrack\.)?S\d\d(?:\.[A-Z]\w*)*(?![\w.])", tok_sub, rest)
        # remove duplicates produced by two old namespaces going to the same folder
        toks = new.split(" ")
        seen, keep = set(), []
        for t in toks:
            if t.startswith("TauTrack.") and t in seen:
                continue
            seen.add(t); keep.append(t)
        return pre + sep + " ".join(keep)

    # ---- checks -------------------------------------------------------------------------------------
    def check(self):
        rep = []
        for rel, f in sorted(self.files.items()):
            if re.match(r"S\d\d/", f.cur) and not f.moved and not f.cur.startswith(UNFINISHED):
                rep.append(f"not in the map: {rel}")
            if not re.match(r"S\d\d/", rel):
                for full in f.namespaces:
                    if BATCHNS.match(full):
                        rep.append(f"{rel} (not moved) declares in {full}")
        targets = defaultdict(list)
        for old, new in self.nmap.items():
            targets[new].append(old)
            if old not in self.files:
                rep.append(f"map entry without a file: {old}")
            if new in self.files and new not in self.nmap and not self.files[new].already:
                rep.append(f"target exists already: {new}")
        for new, olds in targets.items():
            if len(olds) > 1:
                rep.append(f"two files map to {new}: {olds}")
        newfq = defaultdict(list)
        for fq, lst in self.decl.items():
            for f, n in lst:
                newfq[n].append((fq, f.rel))
        for n, lst in newfq.items():
            if len(lst) > 1 and any(fq != n for fq, _ in lst):
                rep.append(f"clash after renaming: {n} from {lst}")
        for d in self.dups:
            rep.append(f"declared twice already (same old name): {d}")
        # short names that live in two different new namespaces coming from batch namespaces:
        short = defaultdict(set)
        for fq, lst in self.decl.items():
            for f, n in lst:
                if BATCHNS.match(fq):
                    short[n.split(".", 2)[2] if n.count(".") >= 2 else n].add(n)
        amb = {k: v for k, v in short.items() if len(v) > 1}
        return rep, amb


def git(*args):
    subprocess.run(["git", "-C", ROOT, *args], check=True)


def text_targets():
    out = []
    for base in ("docs", "scripts"):
        for d, dirs, fs in os.walk(os.path.join(ROOT, base)):
            dirs[:] = [x for x in dirs if x not in ("private", "__pycache__", "overview")]
            for f in fs:
                if f.endswith((".md", ".py", ".sh", ".html", ".svg", ".tex")):
                    out.append(os.path.relpath(os.path.join(d, f), ROOT))
    out.append("README.md")
    for d, _, fs in os.walk(TT):
        for f in fs:
            if f.endswith((".yaml", ".json", ".md")):
                out.append(os.path.relpath(os.path.join(d, f), ROOT))
    return [p for p in out if p not in SKIP_TEXT]


def write_markdown(nmap, files):
    by_new = defaultdict(list)
    for old, new in nmap.items():
        by_new[new.split("/")[0]].append((old, new))
    L = ["# Naming map: from batch folders to folders named by subject\n",
         "Generated from `docs/naming-map.tsv` by `scripts/apply_naming_map.py --markdown`. The table is the "
         "concordance between the progress logs, which speak of batches (`S41` … `S56`) and of the file names "
         "used at the time, and the code as it is now laid out.\n",
         "## The rule\n",
         "- The folders `S41` … `S56` of `tau-track/TauTrack` held the files of one batch of work each. Every "
         "file in them moves to a folder named by its subject. The batch number stays in the module docstring "
         "and in the documents.",
         "- A file's declarations move with it: the namespace `TauTrack.Sxx` becomes `TauTrack.<Folder>`. "
         "Declaration names are unchanged by the move; the few renamed afterwards, because their names said more "
         "or other than their statements, are listed under *Renames after the move* below.",
         "- The folders that already had descriptive names (`Cohomology`, `Dedekind`, `ElevenFive`, "
         "`ElevenFunctionalEquation`, `Haberland`, `Laplace`, `LevelEleven`, `Manin`, `Orbifold`, `Puncture`, "
         "`RamanujanLValues`, `RamanujanTau`, `RankinSelberg`, `SerreDerivative`, `Siegel`, `SiegelTheta`, "
         "`SymplecticGeneration`, `Tones`, `TwoRings`, `Zeros`) are unchanged; ten of them are in the public "
         "repository under these names.",
         "- File names that carry a level keep it: `27` and `32` are the conductors of `y² + y = x³` "
         "(CM by `ℤ[ρ]`) and `y² = x³ − x` (CM by `ℤ[i]`); `11`, `37`, `389`, `5077` are the conductors of the "
         "curves 11a1, 37a1, 389a1, 5077a1. In `LatticeLadder` the two CM points are written out: `AtRho`, `AtI`.\n",
         "## New folders\n",
         "| folder | subject | files |\n|---|---|---|"]
    for folder in sorted(by_new):
        L.append(f"| `{folder}` | {FOLDER_SUBJECT.get(folder, '')} | {len(by_new[folder])} |")
    L.append("\n## File by file, by batch\n")
    cur = None
    for old, new in nmap.items():
        b = old.split("/")[0]
        if b != cur:
            cur = b
            L.append(f"\n### {b}\n")
            L.append("| old path | new path | old namespace → new namespace |\n|---|---|---|")
        f = files.get(old)
        nss = []
        if f is not None:
            for full in dict.fromkeys(f.namespaces):
                if BATCHNS.match(full):
                    nss.append(f"`{full}` → `{f.rename_ns(full)}`")
        if not nss:
            nss = ["(declares in `TauTrack` or a namespace of its own; unchanged)"]
        L.append(f"| `{old}.lean` | `{new}.lean` | {'; '.join(nss[:3])} |")
    L.append("\n## Renames after the move\n")
    L.append("Generated from `docs/renames.tsv` (applied by `scripts/apply_renames.py`). The paths in the tables "
             "above are already the new ones. A family row renames every declaration whose name has the old word "
             "as a segment (`kunnethTr_even` → `planePowerCoeff_even`). Renaming `Manin/Bilinear.lean` also moved "
             "its namespace, shared with `Manin/Bilinear2.lean`: `TauTrack.Manin.Bilinear` → "
             "`TauTrack.Manin.PeterssonSymbols`.\n")
    kinds = {"file": "file", "decl": "declaration", "prefix": "family", "prefix_": "family"}
    L.append("| kind | old | new | why |\n|---|---|---|---|")
    for line in open(os.path.join(ROOT, "docs", "renames.tsv"), encoding="utf-8").read().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        k, o, n, why = (line.split("\t") + [""])[:4]
        L.append(f"| {kinds.get(k, k)} | `{o}` | `{n}` | {why} |")
    L.append("\n## By new path\n")
    L.append("| new path | old path |\n|---|---|")
    for new, old in sorted((n, o) for o, n in nmap.items()):
        L.append(f"| `{new}.lean` | `{old}.lean` |")
    L.append("")
    with open(os.path.join(ROOT, "docs", "NAMING-MAP.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(L))


# Base names that are also file names of Mathlib, cited bare in the documents.
LIBRARY_BASENAMES = {"Discriminant"}

# Edits that the renaming makes necessary and that no rule above produces: (new path, pattern, replacement).
FIXUPS = [
    # `sq` (the square as an integer function, `CMCurves/Level27Series.lean`) used to be found in the file's own
    # namespace; found through an `open` it is ambiguous with Mathlib's `sq`.
    ("LatticeCounts/HexagonalCount", r"(?<![\w.])sq(?![\w'])", "CMCurves.Lattice.sq"),
    ("LatticeCounts/TwoSquares", r"(?<![\w.])sq(?![\w'])", "CMCurves.Lattice.sq"),
    # `constantCoeff_pent` is declared in `LatticeLadder` and in `LatticeCounts` with the same statement; the
    # file used the one of its own batch.
    ("BirchSwinnertonDyerCM/CentralValue27Fermat", r"(?<![\w.])constantCoeff_pent(?![\w'])",
     "LatticeLadder.constantCoeff_pent"),
]

FOLDER_SUBJECT = {
    "BirchSwinnertonDyer": "the Birch and Swinnerton-Dyer formula for 11a1 from named inputs; torsion, Tamagawa "
                           "numbers, Heegner points, a geodesic period; under modularity, rank at most the "
                           "order of vanishing at 37 and 389",
    "BirchSwinnertonDyerCM": "the Birch and Swinnerton-Dyer formula for the CM curve 27a3 (`y² + y = x³`) given "
                             "`#Ш = 1`, with its torsion, Tamagawa product, period and central value",
    "CMCurves": "the two CM curves `y² + y = x³` (level 27, `ℤ[ρ]`) and `y² = x³ − x` (level 32, `ℤ[i]`): point "
                "counts, Gauss's theorems, their eta quotients as lattice series (Jacobi's triple product), "
                "modularity at every prime, Frobenius on `H²` of `E × E`",
    "CyclesOnTori": "classes of subtori, graphs, divisors and isogeny cycles on complex tori and on `E_i × E_i`; "
                    "intersections, integral classes, the Abel–Jacobi curve",
    "Descent": "2-descents: the ranks of 37a1, 389a1, 5077a1, the cubic fields they use, parity of valuations at "
               "2, Selmer groups and `Ш[2]`",
    "EisensteinLine": "level-one Eisenstein series in `E₄`, `E₆`; the line `E₄³ − λE₆²`; supersingular zeros",
    "EpsteinZeta": "Epstein zeta functions of lattices: functional equation, the Gaussian integers, class zeta "
                   "functions, planar lattices",
    "EtaQuotients": "eta quotients as modular forms and as functions on `X₀(N)`; congruences with `Δ`; "
                    "Rademacher's `Φ`; Siegel functions",
    "ExteriorBridge": "the bitmask model of the exterior algebra identified with Mathlib's exterior powers; the "
                      "Hodge classes of `Eⁿ` restated there; type `(p, p)`; the Bianchi relation",
    "FermatVarieties": "characters and Hodge counts of Fermat hypersurfaces; the instances of the Hodge "
                       "conjecture from named inputs",
    "HeckeBoundary": "Hecke eigenvalues at the cusps of `X₀(11)`: the recursion, `a_p ≡ 1 + p` modulo the "
                     "torsion, the Eisenstein series as a logarithmic derivative",
    "HeckeCharacters": "Hecke characters of `ℚ(i)` and their L-functions (`ψ`, `ψ²`, `αⁿ`): continuation, "
                       "functional equation, non-vanishing",
    "HodgeOnPowers": "Hodge classes of `E × E′` and of `Eⁿ` in codimension 2; Picard numbers",
    "HodgeStructures": "Hodge classes of a Hodge structure on a lattice; weight two on `Λ²`; the Deligne circle; "
                       "the statement of the Hodge conjecture for a sublattice",
    "KroneckerLimit": "Kronecker's first limit formula and its values at `i` and `ρ`",
    "LatticeLadder": "the ladder of lattice-point series `Σ αᵏ q^{N(α)}` at `ρ` and at `i`, rung by rung, with "
                     "the Eisenstein factors: the cubic system at `ρ`, Ramanujan's identity for `Σσ(n)xⁿ`, four "
                     "and eight squares",
    "LatticeCounts": "counts of lattice points as Lambert series: `r₂(N) = 4Σχ₋₄(d)`, the hexagonal lattice and "
                     "`χ₋₃`, the pentagonal numbers",
    "LevelThirtySeven": "four lattices of level 37, their theta series, and the cusp form of 37a1",
    "ManinSymbols": "Manin symbols at prime level: the linear system, `T₂`, certificates at 37 and 389",
    "MixedHodge": "extensions of `ℤ(m)` by a Hodge structure: points of a torus, the Tate parameter",
    "Schottky": "the Schottky form: vanishing on products and block sums, the cusp property, the count behind "
                "genus 4, the boundary operator `Φ`, reflection loci",
    "SiegelDiagonal": "Siegel modular forms of degree two restricted to the diagonal; the theta series of the "
                      "Gaussian integers in degree two",
    "Systole": "the systole of a flat torus on the modular curve: maximum, saddle, cusp, the Epstein zeta "
               "function as its smooth form",
    "TatePoles": "orders of poles of products of L-functions, Euler factors of tensor squares",
    "WeilClasses": "Weil classes on abelian varieties of Weil type: Hodge on the whole family and on `X × X̂`, "
                   "the discriminant, spinors, integral classes `θ^c/c!`",
    "WeilSeed": "the seed `X × X̂` as a member of the Weil family, the Lefschetz step at the seed, and the shape "
                "of Markman's theorem with semiregular transport as a named input",
    "ParityDescent": "2-descents by the parity of valuations at any prime: rank 0 for 11a3, 11a1, 27a3; "
                     "Fermat's theorem for cubes; the cubic fields used",
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--markdown", action="store_true")
    a = ap.parse_args()
    nmap = load_map()
    R = Rewriter(nmap)
    rep, amb = R.check()
    if a.check or a.apply:
        for r in rep:
            print("CHECK:", r)
        print(f"{len(nmap)} files in the map; {len(rep)} findings; "
              f"{len(amb)} short names live in more than one new namespace")
        if a.check:
            for k, v in sorted(amb.items()):
                print("  shared short name:", k, sorted(v))
    if a.markdown:
        write_markdown(nmap, R.files)
    if a.apply:
        fatal = [r for r in rep if not r.startswith("declared twice")]
        if fatal:
            sys.exit("fix the findings first")
        new_text = {f.rel: R.rewrite_lean(f) for f in R.files.values()}
        for f in R.files.values():
            for path, pat, repl in FIXUPS:
                if f.new == path and f.moving:
                    head, sep, body = new_text[f.rel].partition("\nnamespace ")
                    new_text[f.rel] = head + sep + re.sub(pat, repl, body)
        docs = {}
        for p in text_targets():
            full = os.path.join(ROOT, p)
            if not os.path.exists(full):
                continue
            m = re.search(r"(S\d\d)", os.path.basename(p))
            batch = m.group(1) if m and p.startswith("docs/") else None
            docs[p] = R.text_rules(read(full), p, batch)
        nmoved = nchanged = 0
        for f in R.files.values():
            if f.moving:
                os.makedirs(os.path.dirname(os.path.join(TT, f.new + ".lean")), exist_ok=True)
                git("mv", os.path.join("tau-track/TauTrack", f.rel + ".lean"),
                    os.path.join("tau-track/TauTrack", f.new + ".lean"))
                nmoved += 1
        for f in R.files.values():
            if new_text[f.rel] != f.src:
                with open(os.path.join(TT, f.new + ".lean"), "w", encoding="utf-8") as fh:
                    fh.write(new_text[f.rel])
                nchanged += 1
        for p, t in docs.items():
            if t != read(os.path.join(ROOT, p)):
                with open(os.path.join(ROOT, p), "w", encoding="utf-8") as fh:
                    fh.write(t)
                nchanged += 1
        print(f"{nmoved} files moved, {nchanged} files rewritten")
        for d, dirs, fs in os.walk(TT, topdown=False):
            if not dirs and not fs:
                os.rmdir(d)
        with open(os.path.join(ROOT, "docs", "an unpublished working note"), "a", encoding="utf-8") as fh:
            fh.write("\n".join(sorted(set(R.report))) + "\n")
        print(f"applied; {len(set(R.report))} notes in an unpublished working note")
        write_markdown(nmap, R.files)


if __name__ == "__main__":
    main()
