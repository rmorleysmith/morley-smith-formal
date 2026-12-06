#!/usr/bin/env python3
"""Apply docs/renames.tsv: renames of files and declarations made after the move to subject folders.

    python3 scripts/apply_renames.py            report what would change
    python3 scripts/apply_renames.py --apply    move the files (git mv) and rewrite every reference

Kinds of row:
  file     a module file: `Folder/Old.lean` → `Folder/New.lean`; the path (with or without `.lean`) and the module
           name `TauTrack.Folder.Old` are rewritten wherever they occur, and the new path is written into the second
           column of docs/naming-map.tsv (the first column, the batch path, is history and is kept).
  decl     one declaration: every name segment equal to `old` (or the dotted name `old` itself) becomes `new`.
  prefix   a family: every name segment equal to `old`, beginning with `old_`, ending with `_old` or containing
           `_old_` has `old` replaced by `new`; `kunnethTr` is not matched inside `kunnethTrace`.
  prefix_  as `prefix`, but the bare word `old` is left alone (it is also an English word).

A name segment is a maximal run of letters, digits, `_`, `'`, `!`, `?` and subscripts; dotted names are split at
the dots. In Markdown, JSON and TSV documents a row whose `old` is an English word (`bell`) is applied only inside
backtick code spans; in Python files only `decl` rows apply, and never to a name followed by `.py`. The staged
copy promote/ and the folders left out of it are not touched.
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV = os.path.join(ROOT, "docs", "renames.tsv")
ENGLISH = {"bell"}
SEG = re.compile(r"[^\W\d][\w'!?₀-₉]*|\d+")


def rows():
    out = []
    for line in open(TSV, encoding="utf-8").read().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        k, old, new = line.split("\t")[:3]
        out.append((k, old, new))
    return out


def seg_map(R):
    decl = {o: n for k, o, n in R if k == "decl" and "." not in o}
    dotted = [(o, n) for k, o, n in R if k == "decl" and "." in o]
    pref = [(k, o, n) for k, o, n in R if k in ("prefix", "prefix_")]

    def one(seg):
        if seg in decl:
            return decl[seg]
        for k, o, n in pref:          # every family that matches (a name can join two: `bracket_deltaEven_deltaOdd`)
            if seg == o:
                return seg if k == "prefix_" else n
            if seg.startswith(o + "_") or seg.endswith("_" + o) or ("_" + o + "_") in seg or (
                    o == "kunnethTr" and re.search(r"kunnethTr(?!ace)", seg)):
                seg = re.sub(r"kunnethTr(?!ace)", n, seg) if o == "kunnethTr" else seg.replace(o, n)
        return seg
    return one, dotted


def rewrite_names(text, one, dotted, english_ok):
    for o, n in dotted:
        text = re.sub(r"(?<![\w.'])" + re.escape(o) + r"(?![\w'])", n, text)

    def rep(m):
        s = m.group(0)
        if m.string[m.end():m.end() + 3] == ".py":      # a script's file name, not a declaration
            return s
        if not english_ok and s in ENGLISH:
            return s
        r = one(s)
        if not english_ok and any(s == o or s.startswith(o + "_") for o in ENGLISH) and r != s:
            return s
        return r
    return SEG.sub(rep, text)


def rewrite(text, R, one, dotted, doc, py=False, one_decl=None):
    # files: paths and module names
    for k, o, n in R:
        if k != "file":
            continue
        o0, n0 = o[:-5], n[:-5]
        text = re.sub(r"(?<![\w])" + re.escape(o0) + r"(?![\w])", n0, text)
        om, nm = "TauTrack." + o0.replace("/", "."), "TauTrack." + n0.replace("/", ".")
        text = re.sub(r"(?<![\w.])" + re.escape(om) + r"(?![\w])", nm, text)
        om2, nm2 = o0.replace("/", "."), n0.replace("/", ".")
        text = re.sub(r"(?<![\w.])" + re.escape(om2) + r"(?![\w])", nm2, text)
    if not doc:
        return rewrite_names(text, one, dotted, True)
    if py:   # Python: exact declaration names only (a script may use `trace_H2` for its own function)
        return rewrite_names(text, one_decl, dotted, True)
    # documents: names everywhere, English words only inside code spans
    parts = re.split(r"(`[^`\n]*`)", text)
    return "".join(rewrite_names(p, one, dotted, p.startswith("`")) for p in parts)


def targets():
    out = []
    for base, exts in (("tau-track/TauTrack", (".lean",)), ("docs", (".md", ".json", ".tsv", ".txt")),
                       ("scripts", (".py", ".md", ".tsv", ".sh"))):
        for d, dirs, fs in os.walk(os.path.join(ROOT, base)):
            dirs[:] = [x for x in dirs if x not in (".lake", "private", "__pycache__", "overview")]
            for f in fs:
                if f.endswith(exts):
                    out.append(os.path.join(d, f))
    out.append(os.path.join(ROOT, "tau-track", "TauTrack.lean"))
    # the records of the promotion keep the names they were written with
    skip = {TSV, os.path.abspath(__file__), os.path.join(ROOT, "docs", "naming-map.tsv"),
            os.path.join(ROOT, "docs", "an unpublished working note"), os.path.join(ROOT, "docs", "an unpublished working note"),
            os.path.join(ROOT, "docs", "NAMING-MAP.md"), os.path.join(ROOT, "scripts", "apply_naming_map.py")}
    return [p for p in out if p not in skip and os.path.exists(p)]


def main():
    apply = "--apply" in sys.argv
    R = rows()
    one, dotted = seg_map(R)
    one_decl, _ = seg_map([r for r in R if r[0] in ("decl", "file")])
    changed = 0
    for p in targets():
        t = open(p, encoding="utf-8").read()
        u = rewrite(t, R, one, dotted, not p.endswith(".lean"), p.endswith(".py"), one_decl)
        if u != t:
            changed += 1
            if apply:
                open(p, "w", encoding="utf-8").write(u)
            else:
                print("would change", os.path.relpath(p, ROOT))
    # naming-map.tsv: new column only
    nm = os.path.join(ROOT, "docs", "naming-map.tsv")
    lines = open(nm, encoding="utf-8").read().split("\n")
    files = {o[:-5]: n[:-5] for k, o, n in R if k == "file"}
    new = []
    for l in lines:
        c = l.split("\t")
        if len(c) >= 2 and not l.startswith("#") and c[1] in files:
            c[1] = files[c[1]]
            l = "\t".join(c)
        new.append(l)
    if apply:
        open(nm, "w", encoding="utf-8").write("\n".join(new))
        for k, o, n in R:
            if k == "file":
                src = os.path.join("tau-track", "TauTrack", o)
                if os.path.exists(os.path.join(ROOT, src)):
                    subprocess.run(["git", "mv", src, os.path.join("tau-track", "TauTrack", n)], cwd=ROOT,
                                   check=True)
    print(f"{changed} files {'changed' if apply else 'to change'}; {sum(1 for r in R if r[0] == 'file')} file "
          f"renames, {sum(1 for r in R if r[0] != 'file')} name rows")


if __name__ == "__main__":
    main()
