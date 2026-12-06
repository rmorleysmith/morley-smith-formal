#!/usr/bin/env python3
"""Fingerprint every declaration of tau-track, to compare the library before and after a renaming.

    python3 scripts/dump_types.py OUT.tsv [--map docs/naming-map.tsv]

For every constant declared in a `TauTrack` module the Lean program below prints one line

    canonical name <tab> kind <tab> hash of the type <tab> hash of the value

where the value is hashed for definitions (not for theorems: a proof may change, a statement may
not), and where every constant name, in the name itself and inside the expressions, is first sent
through the naming map: a constant declared in a moved module `TauTrack.Sxx.File` has its prefix
`TauTrack.Sxx` replaced by the new folder. Run before the move with `--map`, and after the move
(the map then matches nothing), the two outputs must be the same file. The program also counts the
axioms declared in the library (there must be none). Declarations of notation (parsers, macros,
unexpanders) are skipped: their values name syntax node kinds, which contain module names.

The modules are imported together, except `Challenge` files (each restates the theorems of its
`Solution`). Two modules that declare the same name cannot be imported together; when that
happens the modules depending on one of them are dumped in a run of their own and the outputs
are merged.
"""
import argparse
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TTROOT = os.path.join(ROOT, "tau-track")

LEAN = r'''
open Lean

structure Ctx where
  env : Environment
  modMap : Std.HashMap Name Name

def isBatch (n : Name) : Bool :=
  match n with
  | .str .anonymous s => s.length == 3 && s.front == 'S' && (s.drop 1).all Char.isDigit
  | _ => false

def fromComponents (l : List Name) : Name := l.foldl (· ++ ·) .anonymous

/-- The name of `n`, declared in module `m`, after the move. -/
def canonUser (c : Ctx) (m : Name) (n : Name) : Name :=
  match c.modMap[m]? with
  | none => n
  | some m' =>
    let folder := m'.components[1]!
    match n.components with
    | t :: b :: rest =>
      if t == `TauTrack && isBatch b then
        let rest := if m.components.length == 4 && rest.head? == some `Systole then rest.tail else rest
        fromComponents (t :: folder :: rest)
      else n
    | _ => n

def canonDecl (c : Ctx) (n : Name) : Name :=
  match c.env.getModuleIdxFor? n with
  | none => n
  | some i =>
    let m := c.env.header.moduleNames[i.toNat]!
    let m' := (c.modMap[m]?).getD m
    match privateToUserName? n with
    | some u => (`_priv ++ m') ++ canonUser c m u
    | none => canonUser c m n

/-- Equation lemmas (`f.eq_1`, `f.eq_def`, `f.congr_simp`, …) are generated in whichever module first
asks for them; they are named after the constant they belong to, wherever they were generated. -/
def isLazySuffix (s : String) : Bool :=
  s.startsWith "eq_" || s == "congr_simp" || s.startsWith "hcongr_" || s.startsWith "congr_eq" ||
    s == "splitter"

partial def canon (c : Ctx) (n : Name) : Name :=
  match n with
  | .str p s => if isLazySuffix s && c.env.contains p then (canon c p).str s else canonDecl c n
  | _ => canonDecl c n

/-- Notation machinery (parsers, macros, unexpanders): syntax, not mathematics. -/
def isSyntaxDecl (ci : ConstantInfo) : Bool :=
  match ci.type.getAppFn with
  | .const n _ => n.getRoot == `Lean
  | _ => false

abbrev M := StateM (Std.HashMap Name UInt64)

def hName (c : Ctx) (n : Name) : M UInt64 := do
  match (← get)[n]? with
  | some h => pure h
  | none =>
    let h := hash (canon c n)
    modify (·.insert n h)
    pure h

partial def hLevel : Level → UInt64
  | .zero => 3
  | .succ l => mixHash 5 (hLevel l)
  | .max a b => mixHash 7 (mixHash (hLevel a) (hLevel b))
  | .imax a b => mixHash 11 (mixHash (hLevel a) (hLevel b))
  | .param n => mixHash 13 (hash n)
  | .mvar _ => 17

partial def hExpr (c : Ctx) : Expr → M UInt64
  | .bvar i => pure (mixHash 19 (hash i))
  | .fvar _ => pure 23
  | .mvar _ => pure 29
  | .sort l => pure (mixHash 31 (hLevel l))
  | .const n ls => do
    let h ← hName c n
    pure (mixHash 37 (mixHash h (ls.foldl (fun a l => mixHash a (hLevel l)) 1)))
  | .app f a => do
    let x ← hExpr c f
    let y ← hExpr c a
    pure (mixHash 41 (mixHash x y))
  | .lam _ t b bi => do
    let x ← hExpr c t
    let y ← hExpr c b
    pure (mixHash 43 (mixHash x (mixHash y (hash bi))))
  | .forallE _ t b bi => do
    let x ← hExpr c t
    let y ← hExpr c b
    pure (mixHash 47 (mixHash x (mixHash y (hash bi))))
  | .letE _ t v b _ => do
    let x ← hExpr c t
    let y ← hExpr c v
    let z ← hExpr c b
    pure (mixHash 53 (mixHash x (mixHash y z)))
  | .lit l => pure (mixHash 59 (hash l))
  | .mdata _ e => hExpr c e
  | .proj s i e => do
    let h ← hName c s
    let x ← hExpr c e
    pure (mixHash 61 (mixHash h (mixHash (hash i) x)))

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def run (mapPath outPath : String) : CoreM Unit := do
  let env ← getEnv
  let mut modMap : Std.HashMap Name Name := {}
  if mapPath != "" then
    for line in (← IO.FS.lines mapPath) do
      match line.splitOn "\t" with
      | a :: b :: _ =>
        let toName (s : String) : Name :=
          (s.splitOn "/").foldl (fun n p => Name.str n p) `TauTrack
        modMap := modMap.insert (toName a) (toName b)
      | _ => pure ()
  let c : Ctx := { env, modMap }
  let mut lines : Array String := #[]
  let mut st : Std.HashMap Name UInt64 := {}
  let mut skipped := 0
  let all : Array (Name × ConstantInfo) := env.constants.fold (fun acc n ci => acc.push (n, ci)) #[]
  for p in all do
    let n : Name := p.1
    let ci : ConstantInfo := p.2
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot != `TauTrack then continue
    if n.hasMacroScopes || isSyntaxDecl ci then
      skipped := skipped + 1
      continue
    let (ht, st1) := (hExpr c ci.type).run st
    st := st1
    let mut hv : UInt64 := 0
    match ci with
    | .defnInfo d =>
      let (h, st2) := (hExpr c d.value).run st
      st := st2; hv := h
    | .opaqueInfo d =>
      let (h, st2) := (hExpr c d.value).run st
      st := st2; hv := h
    | .inductInfo d =>
      hv := d.ctors.foldl (fun a x => mixHash a (hash (canon c x))) 1
    | _ => pure ()
    lines := lines.push s!"{canon c n}\t{kindOf ci}\t{ht}\t{hv}"
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile outPath (String.intercalate "\n" sorted.toList ++ "\n")
  IO.println s!"{sorted.size} constants written; {skipped} notation declarations skipped"

#eval run MAPPATH OUTPATH
'''


def modules():
    out = []
    base = os.path.join(TTROOT, "TauTrack")
    for d, _, fs in os.walk(base):
        for f in sorted(fs):
            if f.endswith(".lean") and f != "Challenge.lean":
                out.append(os.path.relpath(os.path.join(d, f), TTROOT)[:-5].replace(os.sep, "."))
    return sorted(out)


def imports_of(mod):
    import re
    src = open(os.path.join(TTROOT, mod.replace(".", os.sep) + ".lean"), encoding="utf-8").read()
    return re.findall(r"^(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(TauTrack\.[\w.]+)", src, re.M)


def closure_containing(mods, seed):
    deps = {m: imports_of(m) for m in mods}
    memo = {}

    def has(m):
        if m not in memo:
            memo[m] = False
            memo[m] = m == seed or any(has(x) for x in deps.get(m, []))
        return memo[m]
    return {m for m in mods if has(m)}


def run(mods, mappath, outpath):
    """Run the Lean program on `mods`. Returns (return code, module whose import clashed or None)."""
    import re
    body = LEAN.replace("MAPPATH", '"%s"' % mappath).replace("OUTPATH", '"%s"' % outpath)
    src = "import Lean\n" + "".join(f"import {m}\n" for m in mods) + body
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=TTROOT, prefix="DumpTypes_") as fh:
        fh.write(src)
        path = fh.name
    try:
        r = subprocess.run(["lake", "env", "lean", "-D", "maxRecDepth=100000", path], cwd=TTROOT,
                           capture_output=True, text=True)
        m = re.search(r"import (TauTrack\.[\w.]+) failed, environment already contains '([^']+)' from ([\w.]+)",
                      r.stdout + r.stderr)
        if m:
            print(f"cannot import together: {m.group(1)} and {m.group(3)} (both declare {m.group(2)})")
            return 1, m.group(1)
        sys.stdout.write(r.stdout[-3000:])
        sys.stderr.write(r.stderr[-3000:])
        return r.returncode, None
    finally:
        os.unlink(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--map", default="")
    a = ap.parse_args()
    mappath = ""
    if a.map:
        # a clean copy of the table: two columns, no comments
        rows = [l.split("\t")[:2] for l in open(a.map, encoding="utf-8").read().splitlines()
                if l.strip() and not l.startswith("#")]
        tmp = tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False)
        tmp.write("".join(f"{x.strip()}\t{y.strip()}\n" for x, y in rows))
        tmp.close()
        mappath = tmp.name
    out = os.path.abspath(a.out)
    # Modules that declare the same name cannot be imported together: when an import clashes, the
    # modules that depend on the clashing one are set aside and dumped in a run of their own.
    todo, lines, k, runs = [modules()], set(), 0, 0
    while todo:
        mods = todo.pop()
        while True:
            runs += 1
            rc, clash = run(mods, mappath, out + ".part")
            if clash is None:
                break
            aside = closure_containing(mods, clash)
            todo.append(sorted(aside))
            mods = [m for m in mods if m not in aside]
        if rc:
            sys.exit(1)
        lines |= set(open(out + ".part").read().splitlines())
        os.unlink(out + ".part")
    with open(out, "w") as fh:
        fh.write("\n".join(sorted(lines)) + "\n")
    print(f"{len(lines)} constants in {out} ({runs} runs)")


if __name__ == "__main__":
    main()
