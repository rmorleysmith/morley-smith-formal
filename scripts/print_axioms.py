#!/usr/bin/env python3
"""Write docs/AXIOMS.md: the axioms that every declaration of tau-track depends on.

    python3 scripts/print_axioms.py [--root DIR] [--sample N]

A Lean program imports every module of the library except the `Challenge.lean` files (the list of
the root file `TauTrack.lean`) and computes, for every constant declared in a `TauTrack` module, the set of axioms reachable
from its type and value: the computation `#print axioms` makes, done once for the whole library
with the result remembered for each constant. `--sample N` (default 40) also runs Lean's own
`collectAxioms` (the function behind `#print axioms`) on N headline theorems spread over the
library and checks that the two agree.

The report lists the headline declarations of each module (those named in its module docstring,
as in docs/INVENTORY.md) with their axioms, and gives the totals. The standard axioms are
`propext`, `Classical.choice` and `Quot.sound`. `sorryAx` would mean a `sorry`;
`Lean.ofReduceBool` or `Lean.trustCompiler` would mean `native_decide`.
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

LEAN = r'''
open Lean

structure St where
  memo : Std.HashMap Name UInt64 := {}
  axs : Array Name := #[]

partial def axOf (env : Environment) (n : Name) : StateM St UInt64 := do
  if let some r := (← get).memo[n]? then return r
  modify fun s => { s with memo := s.memo.insert n 0 }
  let some ci := env.find? n | return 0
  let goExpr (e : Expr) : StateM St UInt64 := do
    let mut r : UInt64 := 0
    for c in e.getUsedConstants do
      r := r ||| (← axOf env c)
    return r
  let r ← match ci with
    | .axiomInfo v => do
      let s ← get
      let i ← match s.axs.idxOf? n with
        | some i => pure i
        | none => do
          modify fun s => { s with axs := s.axs.push n }
          pure s.axs.size
      let t ← goExpr v.type
      pure (t ||| ((1 : UInt64) <<< i.toUInt64))
    | .defnInfo v => do pure ((← goExpr v.type) ||| (← goExpr v.value))
    | .thmInfo v => do pure ((← goExpr v.type) ||| (← goExpr v.value))
    | .opaqueInfo v => do pure ((← goExpr v.type) ||| (← goExpr v.value))
    | .quotInfo _ => pure 0
    | .ctorInfo v => goExpr v.type
    | .recInfo v => goExpr v.type
    | .inductInfo v => do
      let mut r ← goExpr v.type
      for c in v.ctors do
        r := r ||| (← axOf env c)
      pure r
  modify fun s => { s with memo := s.memo.insert n r }
  return r

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def run (outPath samplePath : String) : CoreM Unit := do
  let env ← getEnv
  let all : Array (Name × ConstantInfo) := env.constants.fold (fun acc n ci => acc.push (n, ci)) #[]
  let mut st : St := {}
  let mut rows : Array (Name × Name × String × UInt64) := #[]
  for p in all do
    let n : Name := p.1
    let ci : ConstantInfo := p.2
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot != `TauTrack then continue
    let (r, st1) := (axOf env n).run st
    st := st1
    rows := rows.push (m, n, kindOf ci, r)
  let axs := st.axs
  let fmt (r : UInt64) : String := Id.run do
    let mut l : Array String := #[]
    for h : i in [0:axs.size] do
      if (r >>> i.toUInt64) &&& 1 == 1 then l := l.push (toString axs[i])
    return String.intercalate "," l.qsort.toList
  let lines := rows.map fun (m, n, k, r) => s!"{m}\t{n}\t{k}\t{fmt r}"
  IO.FS.writeFile outPath (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
  IO.println s!"{rows.size} constants; axioms met: {axs}"
  -- cross-check with Lean's own collectAxioms on the sample
  let mut bad := 0
  let mut done := 0
  if samplePath != "" then
    for line in (← IO.FS.lines samplePath) do
      if line.isEmpty then continue
      let n := line.toName
      unless env.contains n do
        IO.println s!"sample: unknown constant {n}"
        continue
      let theirs := (← Lean.collectAxioms n).map toString |>.qsort
      let mine := fmt ((axOf env n).run st).1
      done := done + 1
      if String.intercalate "," theirs.toList != mine then
        bad := bad + 1
        IO.println s!"MISMATCH {n}: collectAxioms {theirs} here {mine}"
    IO.println s!"cross-check with collectAxioms: {done} declarations, {bad} mismatches"

#eval run OUTPATH SAMPLEPATH
'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.dirname(HERE))
    ap.add_argument("--sample", type=int, default=40)
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    tt = os.path.join(root, "tau-track")
    inv = json.load(open(os.path.join(root, "docs", "inventory.json"), encoding="utf-8"))
    mods = [m for m in inv["modules"] if m["package"] == "tau-track" and not m["is_challenge"]
            and m["module"] != "TauTrack"]
    out = os.path.join(root, "docs", "axioms.tsv")
    lean_path = os.path.join(tt, "PrintAxioms_tmp.lean")
    sample_path = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False).name

    def lean_run(sample):
        body = LEAN.replace("OUTPATH", '"%s"' % out).replace("SAMPLEPATH", '"%s"' % sample)
        with open(lean_path, "w", encoding="utf-8") as fh:
            fh.write("import Lean\n" + "".join(f"import {m['module']}\n" for m in mods) + body)
        try:
            r = subprocess.run(["lake", "env", "lean", lean_path], cwd=tt, capture_output=True, text=True)
        finally:
            os.unlink(lean_path)
        sys.stdout.write(r.stdout[-4000:])
        sys.stderr.write(r.stderr[-4000:])
        if r.returncode:
            sys.exit(1)
        return r.stdout

    lean_run("")
    by_mod = defaultdict(dict)
    for line in open(out, encoding="utf-8").read().splitlines():
        m, n, k, ax = line.split("\t")
        by_mod[m][n] = (k, set(filter(None, ax.split(","))))
    # headline declarations: resolve the short names of the inventory to full names
    head = {}
    for m in mods:
        decls = by_mod.get(m["module"], {})
        found = []
        for h in m["headline"]:
            cands = [n for n in decls if n == h or n.endswith("." + h)]
            if cands:
                found.append(min(cands, key=len))
        head[m["module"]] = found
    # cross-check on a sample of headline theorems
    flat = [n for m in mods for n in head[m["module"]] if by_mod[m["module"]][n][0] == "theorem"]
    step = max(1, len(flat) // max(1, a.sample))
    sample = flat[::step][:a.sample]
    with open(sample_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(sample) + "\n")
    check = lean_run(sample_path)
    check_line = next((l for l in check.splitlines() if l.startswith("cross-check")), "cross-check not run")
    mism = [l for l in check.splitlines() if l.startswith("MISMATCH")]

    allc = [(m, n, k, ax) for m, d in by_mod.items() for n, (k, ax) in d.items()]
    sets = Counter(", ".join(sorted(ax)) or "(none)" for _, _, _, ax in allc)
    nonstd = [(m, n, k, ax) for m, n, k, ax in allc if ax - STANDARD]
    declared = [(m, n) for m, n, k, ax in allc if k == "axiom"]
    nhead = sum(len(v) for v in head.values())
    L = ["# Axioms\n",
         "Generated by `scripts/print_axioms.py`; do not edit by hand. For every constant declared in a "
         "`TauTrack` module, the axioms reachable from its type and value were computed in Lean (the "
         "computation that `#print axioms` makes), with every module imported together "
         "except the `Challenge.lean` files, whose theorems are stated with `sorry` by design and proved "
         "under the same names in the `Solution.lean` beside each.\n",
         "## Totals\n",
         "| | |\n|---|---|",
         f"| constants examined (theorems, definitions, structures and the declarations Lean derives from them) | {len(allc)} |",
         f"| of which theorems (kernel constants, including lemmas Lean generates; `docs/INVENTORY.md` counts the `theorem` and `lemma` commands in the source) | {sum(1 for _, _, k, _ in allc if k == 'theorem')} |",
         f"| axioms declared in the library | {len(declared)} |",
         f"| constants depending on an axiom other than `propext`, `Classical.choice`, `Quot.sound` | {len(nonstd)} |",
         f"| headline declarations listed below | {nhead} |",
         f"| {check_line.split(':')[0]} | {check_line.split(':', 1)[1].strip() if ':' in check_line else ''} |",
         ""]
    L.append("Sets of axioms met, with the number of constants depending on exactly that set:\n")
    L.append("| axioms | constants |\n|---|---|")
    for s, c in sorted(sets.items(), key=lambda x: -x[1]):
        L.append(f"| {', '.join('`' + x + '`' for x in s.split(', ')) if s != '(none)' else 'none'} | {c} |")
    L.append("")
    if nonstd or declared or mism:
        L.append("## Exceptions\n")
        for m, n in declared:
            L.append(f"- axiom declared: `{n}` in `{m}`")
        for m, n, k, ax in nonstd[:200]:
            L.append(f"- `{n}` (`{m}`): {', '.join(sorted(ax - STANDARD))}")
        L += [f"- {x}" for x in mism]
        L.append("")
    L.append("## Headline declarations, module by module\n")
    L.append("The declarations of each module that its module docstring names. `std` = a subset of "
             "`propext`, `Classical.choice`, `Quot.sound`; the letters say which: `p`, `c`, `q`; `–` = no axiom.\n")
    cur = None
    for m in mods:
        folder = m["folder"]
        if folder != cur:
            cur = folder
            L.append(f"\n### `{folder}`\n")
            L.append("| module | declaration | axioms |\n|---|---|---|")
        hs = head[m["module"]]
        if not hs:
            L.append(f"| `{m['module'].replace('TauTrack.', '')}` | (no declaration named in the docstring) | |")
        for n in hs:
            k, ax = by_mod[m["module"]][n]
            if ax <= STANDARD:
                tag = "".join(c for c, a_ in (("p", "propext"), ("c", "Classical.choice"), ("q", "Quot.sound"))
                              if a_ in ax) or "–"
                tag = "std: " + tag if tag != "–" else "–"
            else:
                tag = "**" + ", ".join(sorted(ax)) + "**"
            L.append(f"| `{m['module'].replace('TauTrack.', '')}` | `{n}` | {tag} |")
    L.append("")
    with open(os.path.join(root, "docs", "AXIOMS.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(L))
    print(f"{len(allc)} constants, {nhead} headline declarations, non-standard: {len(nonstd)}, "
          f"axioms declared: {len(declared)}; {check_line}")
    sys.exit(1 if (nonstd or declared or mism) else 0)


if __name__ == "__main__":
    main()
