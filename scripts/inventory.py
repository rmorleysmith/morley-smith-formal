#!/usr/bin/env python3
"""Inventory of the repository: every Lean module, document and script.

Writes docs/INVENTORY.md (to read) and docs/inventory.json (for scripts/build_overview.py).

    python3 scripts/inventory.py [--public DIR] [--root DIR]

--public DIR   a checkout of the public repository to compare with, by path and content
               (read only). Without it the comparison column is taken from the previous
               docs/inventory.json if there is one, and is "not compared" otherwise.
--root DIR     the tree to list (default: the repository this script sits in). Used to list
               the staging tree promote/.

For a Lean module the inventory records: path, lines, the title of the module docstring, the
batch it came from (the `S..` labels in the docstring), its imports inside the project, the
headline declarations (declared in the file and named in backticks in the module docstring),
and the named inputs it declares or assumes (names listed in docs/INPUTS.md). For a document:
title, lines, the range of dates it mentions, and its kind. For a script: its first docstring
line, whether it asserts, and its last recorded run (scripts/RUN-RESULTS.tsv).
"""
import argparse
import hashlib
import json
import os
import re
import sys
from collections import defaultdict
from datetime import date

HERE = os.path.dirname(os.path.abspath(__file__))

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec|unsafe|partial)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque)\s+([^\s:({\[⦃]+)", re.M)
IMPORT = re.compile(r"^(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.«»']+)", re.M)
MONTHS = {m: i + 1 for i, m in enumerate(
    ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"])}
DATE = re.compile(r"\b(\d{1,2})\s+(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\.?\s+(20\d\d)\b")
FORBIDDEN = re.compile(r"\b(sorry|native_decide)\b|^\s*axiom\s", re.M)


def read(path):
    with open(path, encoding="utf-8", errors="replace") as fh:
        return fh.read()


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def strip_comments(src):
    """Remove block comments (nested) and line comments; keeps line structure roughly."""
    out, depth, i, n = [], 0, 0, len(src)
    while i < n:
        two = src[i:i + 2]
        if two == "/-":
            depth += 1; i += 2
        elif two == "-/" and depth:
            depth -= 1; i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def module_doc(src):
    m = re.search(r"/-!(.*?)-/", src, re.S)
    return m.group(1).strip() if m else ""


def doc_title(doc):
    for line in doc.splitlines():
        line = line.strip()
        if line.startswith("#"):
            return line.lstrip("#").strip()
    for line in doc.splitlines():
        if line.strip():
            return line.strip()
    return ""


def lean_modules(root, inputs):
    mods = []
    for pkg, top in (("tau-track", "TauTrack"), ("", "Workshop")):
        base = os.path.join(root, pkg, top)
        if not os.path.isdir(base):
            continue
        for d, _, files in sorted(os.walk(base)):
            if ".lake" in d:
                continue
            for f in sorted(files):
                if not f.endswith(".lean"):
                    continue
                p = os.path.join(d, f)
                src = read(p)
                code = strip_comments(src)
                doc = module_doc(src)
                rel = os.path.relpath(p, root)
                name = os.path.relpath(p, os.path.join(root, pkg))[:-5].replace(os.sep, ".")
                decls = [(k, n) for k, n in DECL.findall(code) if k != "instance" or True]
                names = [n for _, n in decls]
                ticks = set(re.findall(r"`([^`\s]+)`", doc))
                short = {t.split(".")[-1] for t in ticks} | ticks
                headline = []
                for k, n in decls:
                    if k in ("theorem", "lemma", "def", "abbrev", "structure") and (
                            n in short or n.split(".")[-1] in short):
                        if n not in headline:
                            headline.append(n)
                imps = IMPORT.findall(src)
                words = set(re.findall(r"[\w.']+", code))
                used_inputs = sorted(i for i in inputs if i in words or i in names)
                batches = sorted(set(re.findall(r"\bS(\d\d)\b", doc)), key=int)
                folder = rel.split(os.sep)[2] if pkg else rel.split(os.sep)[1]
                mods.append({
                    "path": rel, "module": name, "package": pkg or "workshop", "folder": folder,
                    "lines": src.count("\n") + 1, "title": doc_title(doc), "has_doc": bool(doc),
                    "imports": [i for i in imps if i.startswith(top + ".")],
                    "external_imports": sorted({i.split(".")[0] for i in imps if not i.startswith(top + ".")}),
                    "declarations": len(decls),
                    "theorems": sum(1 for k, _ in decls if k in ("theorem", "lemma")),
                    "headline": headline, "inputs": used_inputs,
                    "batches": ["S" + b for b in batches],
                    "forbidden": sorted({m.group(0).strip() for m in FORBIDDEN.finditer(code)}),
                    "is_challenge": f == "Challenge.lean",
                    "sha256": sha(p),
                })
    return mods


def doc_kind(name):
    n = name.upper()
    table = [("GOAL-", "goal prompt"), ("-PROGRESS", "progress log"),
             ("-PLAN", "plan"), ("-PACKAGE", "package"), ("-SOURCES", "sources"),
             ("-NOTES", "notes"), ("-LIMITS", "notes"), ("-EVIDENCE", "notes"), ("-PICTURES", "notes"),
             ("-INPUTS", "inputs"), ("INPUTS", "inputs"), ("ROADMAP", "roadmap"),
             ("DICTIONARY", "dictionary"), ("PROOF-OUTLINES", "proof outlines"),
             ("the unpublished notes on physical parallels", "notes"), ("HODGE-STATUS", "status"), ("NUMERICS", "numerics log"),
             ("WHERE-THINGS-GO", "notes"), ("INVENTORY", "generated"), ("AXIOMS", "generated"),
             ("NAMING-MAP", "concordance"), ("PROMOTION-", "promotion"), ("RESULTS", "results"),
             ("OVERVIEW", "overview"), ("README", "front page")]
    for key, kind in table:
        if key in n:
            return kind
    return "notes"


def documents(root):
    docs = []
    base = os.path.join(root, "docs")
    for d, dirs, files in sorted(os.walk(base)):
        for f in sorted(files):
            p = os.path.join(d, f)
            rel = os.path.relpath(p, root)
            if f == "inventory.json":
                continue
            entry = {"path": rel, "kind": doc_kind(f), "private": "private" in rel.split(os.sep),
                     "bytes": os.path.getsize(p)}
            if f.endswith((".md", ".tex", ".html", ".svg")):
                text = read(p)
                entry["lines"] = text.count("\n") + 1
                if f.endswith(".md"):
                    entry["title"] = doc_title(text)
                    if re.match(r"\w+ loop\b", entry["title"]):
                        entry["kind"] = "loop prompt"
                    ds = []
                    for dd, mm, yy in DATE.findall(text):
                        try:
                            ds.append(date(int(yy), MONTHS[mm.lower()[:3]], int(dd)))
                        except ValueError:
                            pass
                    if ds:
                        entry["first_date"] = min(ds).isoformat()
                        entry["last_date"] = max(ds).isoformat()
                    b = re.match(r"S(\d\d)", f)
                    if b:
                        entry["batch"] = "S" + b.group(1)
                else:
                    entry["kind"] = "figure" if "figures" in rel or "overview" in rel else entry["kind"]
            elif f.endswith((".tsv", ".json", ".txt")):
                entry["kind"] = "data"
            else:
                entry["kind"] = "binary"
            docs.append(entry)
    return docs


def scripts(root, docs_text):
    runs = {}
    tsv = os.path.join(root, "scripts", "RUN-RESULTS.tsv")
    if os.path.exists(tsv):
        for line in read(tsv).splitlines()[1:]:
            parts = line.split("\t")
            if len(parts) == 4:
                runs[parts[0]] = parts[1:]
    out = []
    base = os.path.join(root, "scripts")
    for d, _, files in sorted(os.walk(base)):
        if "__pycache__" in d:
            continue
        for f in sorted(files):
            p = os.path.join(d, f)
            rel = os.path.relpath(p, root)
            key = os.path.relpath(p, base)
            if f.endswith((".tsv", ".json", ".pyc", ".md", ".txt")) and "schema" not in rel:
                continue
            src = read(p)
            first = ""
            m = re.search(r'^\s*(?:#![^\n]*\n)?\s*(?:r|u)?("""|\'\'\')(.*?)\1', src, re.S)
            if m:
                first = next((l.strip() for l in m.group(2).splitlines() if l.strip()), "")
            elif f.endswith(".sh"):
                first = next((l.lstrip("# ").strip() for l in src.splitlines()[1:] if l.startswith("#")), "")
            asserting = bool(re.search(r"^\s*assert\b|sys\.exit\(|raise (SystemExit|AssertionError)", src, re.M))
            run = runs.get(key)
            out.append({
                "path": rel, "lines": src.count("\n") + 1, "summary": first,
                "asserting": asserting,
                "status": run[1] if run else ("not run" if key.startswith(("numerics/", "explore/")) else "tool"), "seconds": float(run[2]) if run else None,
                "lean": sorted(set(re.findall(r"TauTrack/[\w/]+\.lean", src))),
                "documents": sorted(n for n, t in docs_text.items() if f in t),
                "needs": sorted(set(re.findall(r"^\s*(?:import|from)\s+(mpmath|numpy|sympy|scipy)\b", src, re.M))),
            })
    return out


def added_dates(root):
    """Date of the commit that first added each tracked file, followed through renames."""
    import subprocess
    try:
        out = subprocess.run(["git", "-C", root, "log", "--format=@%as", "--name-status", "-M", "--", "tau-track",
                              "docs", "scripts"], capture_output=True, text=True, check=True).stdout
    except Exception:
        return {}
    cur = {}        # name at the commit being read -> present name
    dates = {}
    day = None
    for line in out.splitlines():
        if line.startswith("@"):
            day = line[1:]
            continue
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        st = parts[0]
        if st.startswith("R") and len(parts) == 3:
            old, new = parts[1], parts[2]
            present = cur.pop(new, new)
            cur[old] = present
            dates[present] = day
        elif st in ("A", "M"):
            present = cur.get(parts[1], parts[1])
            dates[present] = day      # the log runs from newest to oldest: the last write wins
    return dates


def batch_of(root):
    """Batch folder of each moved module, from docs/naming-map.tsv."""
    p = os.path.join(root, "docs", "naming-map.tsv")
    out = {}
    if os.path.exists(p):
        for line in read(p).splitlines():
            if line.strip() and not line.startswith("#"):
                old, new = line.split("\t")[:2]
                b = old.split("/")[0]
                if old.startswith("S44/Systole/"):
                    b = "S45"
                out["tau-track/TauTrack/" + new.strip() + ".lean"] = b
    return out


def compare_public(mods, public):
    """Mark each module as same / changed / new against the public checkout."""
    for m in mods:
        if m["package"] == "tau-track":
            q = os.path.join(public, m["path"])
        else:
            q = os.path.join(public, m["path"].replace("Workshop", "MorleySmithFormal", 1))
        if not os.path.exists(q):
            m["public"] = "new"
        elif m["package"] == "tau-track":
            m["public"] = "same" if sha(q) == m["sha256"] else "changed"
        else:
            a = read(os.path.join(ROOT, m["path"])).replace("Workshop", "MorleySmithFormal")
            m["public"] = "same" if a == read(q) else "changed"


def folder_graph(mods):
    edges = defaultdict(int)
    for m in mods:
        if m["package"] != "tau-track":
            continue
        for i in m["imports"]:
            parts = i.split(".")
            if len(parts) < 3:
                continue
            if parts[1] != m["folder"]:
                edges[(m["folder"], parts[1])] += 1
    return [{"from": a, "to": b, "count": c} for (a, b), c in sorted(edges.items())]


def md_escape(s):
    return s.replace("|", "\\|")


def write_markdown(inv, path):
    mods, docs, scr = inv["modules"], inv["documents"], inv["scripts"]
    T = inv["totals"]
    L = []
    L.append("# Inventory\n")
    L.append("Generated by `scripts/inventory.py`; do not edit by hand. Every count on the overview page is "
             "read from the companion file `docs/inventory.json`.\n")
    L.append("## Totals\n")
    L.append("| | count |\n|---|---|")
    for k in ("Lean modules", "Lean lines", "folders in tau-track", "declarations", "theorems and lemmas",
              "modules with a module docstring", "modules already public and unchanged",
              "modules public but changed since", "modules not yet public",
              "documents", "document lines", "scripts", "asserting scripts", "scripts passing at the last run",
              "tools and other files in scripts/"):
        if k in T:
            L.append(f"| {k} | {T[k]} |")
    L.append("")
    if T.get("forbidden"):
        L.append("Occurrences of `sorry`, `axiom` or `native_decide` outside comments: " +
                 ", ".join(f"`{p}` ({', '.join(w)})" for p, w in T["forbidden"]) +
                 ". The `Challenge.lean` files state their theorems with `sorry` by design; "
                 "each is proved in the `Solution.lean` beside it.\n")
    L.append("## Lean folders\n")
    L.append("| folder | modules | lines | theorems | batches | imports from |\n|---|---|---|---|---|---|")
    byf = defaultdict(list)
    for m in mods:
        byf[(m["package"], m["folder"])].append(m)
    deps = defaultdict(set)
    for e in inv["folder_graph"]:
        deps[e["from"]].add(e["to"])
    for (pkg, f), ms in sorted(byf.items()):
        b = sorted({x for m in ms for x in m["batches"]})
        L.append(f"| `{pkg}/{f}` | {len(ms)} | {sum(m['lines'] for m in ms)} | "
                 f"{sum(m['theorems'] for m in ms)} | {', '.join(b[:8])}{' …' if len(b) > 8 else ''} | "
                 f"{', '.join(sorted(deps.get(f, []))) if pkg == 'tau-track' else ''} |")
    L.append("")
    L.append("## Lean modules\n")
    pub = any("public" in m for m in mods)
    L.append("Columns: lines; " + ("public = `same` (in the public repository with the same content), `changed`, "
             "`new`; " if pub else "") + "title = first line of the module docstring; headline = declarations "
             "of the file named in its module docstring; inputs = named inputs (see `docs/INPUTS.md`) and "
             "conditional theorems that the file declares or assumes.\n")
    for (pkg, f), ms in sorted(byf.items()):
        L.append(f"### `{pkg}/{f}`\n")
        L.append("| module | lines | " + ("public | " if pub else "") + "title | headline | inputs |\n|---|---|"
                 + ("---|" if pub else "") + "---|---|---|")
        for m in ms:
            hl = ", ".join(f"`{h}`" for h in m["headline"][:12]) + (" …" if len(m["headline"]) > 12 else "")
            L.append(f"| `{m['module']}` | {m['lines']} | " + (f"{m.get('public', 'not compared')} | " if pub else "") +
                     f"{md_escape(m['title'])} | {md_escape(hl)} | "
                     f"{', '.join('`' + i + '`' for i in m['inputs'])} |")
        L.append("")
    L.append("## Documents\n")
    L.append("| document | kind | lines | dates mentioned | title |\n|---|---|---|---|---|")
    for d in docs:
        if d.get("private"):
            continue
        dr = ""
        if d.get("first_date"):
            dr = d["first_date"] if d["first_date"] == d["last_date"] else f"{d['first_date']} to {d['last_date']}"
        L.append(f"| `{d['path']}` | {d['kind']} | {d.get('lines', '')} | {dr} | {md_escape(d.get('title', ''))} |")
    L.append("")
    L.append("## Scripts\n")
    L.append("The totals count the scripts under `scripts/numerics/` and `scripts/explore/`; the other files of "
             "`scripts/` are tools. `asserting` = the script checks its results with `assert` (or exits non-zero "
             "on a failed check); status and seconds are from the last run of `scripts/run_all.sh`.\n")
    L.append("| script | asserting | status | seconds | first line |\n|---|---|---|---|---|")
    for s in scr:
        sec = "" if s["seconds"] is None else f"{s['seconds']:.1f}"
        L.append(f"| `{s['path']}` | {'yes' if s['asserting'] else 'no'} | {s['status']} | {sec} | "
                 f"{md_escape(s['summary'][:160])} |")
    L.append("")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(L))


def main():
    global ROOT
    ap = argparse.ArgumentParser()
    ap.add_argument("--public")
    ap.add_argument("--no-public", action="store_true", help="no comparison with the public repository (for the tree to be published)")
    ap.add_argument("--root", default=os.path.dirname(HERE))
    ap.add_argument("--dates-from", help="an inventory.json to take the dates from (for a tree without git history)")
    a = ap.parse_args()
    ROOT = os.path.abspath(a.root)
    inputs = set()
    ip = os.path.join(ROOT, "docs", "INPUTS.md")
    if os.path.exists(ip):
        for line in read(ip).splitlines():
            if line.startswith("|") and not line.startswith("|---"):
                cells = line.split("|")
                if len(cells) > 2:
                    inputs |= {t.split()[0].split(".")[-1] for t in re.findall(r"`([A-Za-z][\w.']*)", cells[2])}
    inputs -= {"Prop", "Type"}
    mods = lean_modules(ROOT, inputs)
    prev = {}
    jp = os.path.join(ROOT, "docs", "inventory.json")
    if os.path.exists(jp):
        try:
            prev = {m["path"]: m for m in json.load(open(jp))["modules"]}
        except Exception:
            prev = {}
    if a.no_public:
        pass
    elif a.public:
        compare_public(mods, os.path.abspath(os.path.expanduser(a.public)))
    else:
        for m in mods:
            old = prev.get(m["path"])
            if old and old.get("sha256") == m["sha256"] and "public" in old:
                m["public"] = old["public"]
    dates = added_dates(ROOT)
    if a.dates_from and os.path.exists(a.dates_from):
        dates = {m["path"]: m["added"] for m in json.load(open(a.dates_from))["modules"] if m.get("added")}
    bmap = batch_of(ROOT)
    for m in mods:
        if m["path"] in dates:
            m["added"] = dates[m["path"]]
        if m["path"] in bmap:
            m["batch_folder"] = bmap[m["path"]]
    docs = documents(ROOT)
    docs_text = {}
    for d in docs:
        if d["path"].endswith(".md") and not d.get("private"):
            docs_text[os.path.basename(d["path"])] = read(os.path.join(ROOT, d["path"]))
    scr = scripts(ROOT, docs_text)
    pub = [d for d in docs if not d.get("private")]
    num = [x for x in scr if "/numerics/" in x["path"] or "/explore/" in x["path"]]
    tt = [m for m in mods if m["package"] == "tau-track"]
    totals = {
        "Lean modules": len(mods), "Lean lines": sum(m["lines"] for m in mods),
        "folders in tau-track": len({m["folder"] for m in tt}),
        "declarations": sum(m["declarations"] for m in mods),
        "theorems and lemmas": sum(m["theorems"] for m in mods),
        "modules with a module docstring": sum(1 for m in mods if m["has_doc"]),
        "documents": len(pub), "document lines": sum(d.get("lines", 0) for d in pub),
        "scripts": len(num), "asserting scripts": sum(1 for s in num if s["asserting"]),
        "scripts passing at the last run": sum(1 for s in num if s["status"] == "pass"),
        "tools and other files in scripts/": len(scr) - len(num),
        "forbidden": [(m["path"], m["forbidden"]) for m in mods if m["forbidden"]],
    }
    if any("public" in m for m in mods):
        totals["modules already public and unchanged"] = sum(1 for m in mods if m.get("public") == "same")
        totals["modules public but changed since"] = sum(1 for m in mods if m.get("public") == "changed")
        totals["modules not yet public"] = sum(1 for m in mods if m.get("public") == "new")
    inv = {"modules": mods, "documents": docs, "scripts": scr, "folder_graph": folder_graph(mods),
           "totals": totals}
    with open(jp, "w", encoding="utf-8") as fh:
        json.dump(inv, fh, indent=1, ensure_ascii=False, sort_keys=True)
        fh.write("\n")
    write_markdown(inv, os.path.join(ROOT, "docs", "INVENTORY.md"))
    print(json.dumps({k: v for k, v in totals.items() if k != "forbidden"}, indent=1))
    print("forbidden:", totals["forbidden"])


if __name__ == "__main__":
    main()
