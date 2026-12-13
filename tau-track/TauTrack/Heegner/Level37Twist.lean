module

public import TauTrack.Heegner.ManinPaths
public import TauTrack.LevelThirtySeven.HeckeTwo
public import TauTrack.Zeros.CatalanDerivative
public import Mathlib.Tactic

/-!
# `L(E^D, 1) ≠ 0` for 37a1 at `D = −7` and `D = −4`, by exact modular symbols

Let `f = cusp37a` be the newform of 37a1 (S52), `T₂ f = −2f`, and write `Y_j = stdSym f j` for its
38 Manin symbols (`Y_j` the symbol of `(1 : j)`, `Y₃₇` that of `(0 : 1)`).

**The symbols reduce to two** (`stdSym37_eq`, certificates `certs37`): every `Y_j` is one of
`0, ±Y₄, ±Y₅, ±(Y₄ − Y₅), ±(Y₄ + Y₅)`, by 389 integer multiples of the 2-term, 3-term
and `T₂` relations, checked by the kernel. So the periods of `f` lie in `ℤY₄ + ℤY₅`.

**`Y₄ ≠ 0`** (`stdSym_four_ne_zero`): otherwise every period lies in `ℤY₅`, and a nonzero weight-2
cusp form never has cyclic periods (`Manin/Level11Lattice`). This is the only analytic input.

**The twisted sums** (`twistSum_seven`, `twistSum_four`). Along the Farey paths of `a/7` and
`a/4` (continued fractions), for `χ₋₇` (the character mod 7 with `χ(3) = −1`) and `χ₋₄`,

`∑_{a mod 7} χ₋₇(a) ∫₀^{a/7} f = 2Y₄ = ∑_{a mod 4} χ₋₄(a) ∫₀^{a/4} f`.

**The central values** (`BirchManin.gaussSum_mul_L_twistForm`):

* `g(χ₋₇)·L(f ⊗ χ₋₇, 1) = 4πi·Y₄` and `L(f ⊗ χ₋₇, 1) ≠ 0` (`L_twist_seven_ne_zero`);
* `L(f ⊗ χ₋₄, 1) = 2π·Y₄ ≠ 0` (`L_twist_four`, `g(χ₋₄) = 2i`);
* `7·L(f ⊗ χ₋₇, 1)² = 4·L(f ⊗ χ₋₄, 1)²` (`seven_mul_L_sq`, from `g(χ₋₇)² = −7`): the two values
  times `√|D|` agree up to sign.

`L(f ⊗ χ_D, s) = ∑ χ_D(n) a(n) n^{−s}` (`BirchManin.hasSum_L_twistForm`) is the `L`-function of
the quadratic twist `E^D` of 37a1 once `f` is identified with 37a1 (S52, H1). With
`L(E, 1) = 0` (S52) these are the inputs `L(E/K, s) = L(E, s) L(E^D, s)` needs at the Heegner
discriminants `−7` and `−4` of H1: `L(E^D, 1) ≠ 0` for both.

The equality `|L(E^{−7}, 1)|·√7 = |L(E^{−4}, 1)|·√4` is the shape Gross–Zagier predicts, since
the Heegner points are `y_{−7} = P` and (as a limit at the elliptic point) `y_{−4} = −2P` with
`u = 1, 2` (`Heegner/Level37`): `ĥ(y_K)/u²` is the same for both.

## Witness

`scripts/numerics/level37_twists.py` recomputes the relations, the reduction, the Farey paths and
the twisted sums, and checks `L(f ⊗ χ_D, 1) = 4πY₄/√7` and `2πY₄` against the smoothed series for
the twisted `L`-values (exploration only; no floats are asserted in Lean).

## References

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66.
* B. J. Birch, *Elliptic curves over ℚ: a progress report*, Proc. Sympos. Pure Math. **20**
  (1971), 396–400.
* J. E. Cremona, *Algorithms for modular elliptic curves*, 2nd ed., §2.8 (from memory).
* B. Gross, D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. **84** (1986)
  (the comparison of the two discriminants; from memory).

Lane D, S79 (8 Dec 2026).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN TauTrack.LevelThirtySeven TauTrack.ManinSymbols
open TauTrack.Heegner.ManinPaths TauTrack.Heegner.BirchManin
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Heegner.Level37Twist

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## The reduction certificates -/

open Line in
/-- The reduction certificates at level 37 for the eigenvalue `−2`: `certs37[j]` proves
`60·Y_j = a_j Y₄ + b_j Y₅` with `(a_j, b_j) = coefs37[j]`. Found by
`scripts/numerics/level37_twists.py` (Gaussian elimination over `ℚ`); 389 lines. -/
def certs37 : List (List Line) := [
  -- j = 0
  [.S 0 (-18) 37 0, .T 0 18 0 37 36, .H 0 12 0 0 19 0 0, .S 1 (-18) 36 1, .T 1 12 1 35 18,
    .S 2 (-12) 18 2, .H 2 6 4 1 20 26 2, .T 4 (-6) 4 8 22, .S 5 6 22 5, .T 5 (-6) 5 21 6,
    .S 6 3 6 6, .S 7 6 21 7, .T 7 (-6) 7 20 23, .S 8 6 23 8, .S 19 (-12) 35 19,
    .T 26 (-2) 26 26 26],
  -- j = 1
  [.S 0 60 37 0, .T 0 (-60) 0 37 36, .S 1 60 36 1],
  -- j = 2
  [.S 0 (-30) 37 0, .T 0 30 0 37 36, .S 1 (-30) 36 1, .H 2 30 4 1 20 26 2, .T 4 (-30) 4 8 22,
    .S 5 30 22 5, .T 5 (-30) 5 21 6, .S 6 15 6 6, .S 7 30 21 7, .T 7 (-30) 7 20 23, .S 8 30 23 8,
    .T 26 (-10) 26 26 26],
  -- j = 3
  [.T 3 60 3 11 9, .S 4 (-60) 9 4, .S 10 (-60) 11 10, .T 10 20 10 10 10],
  -- j = 4
  [],
  -- j = 5
  [],
  -- j = 6
  [.S 6 30 6 6],
  -- j = 7
  [.T 5 (-60) 5 21 6, .S 6 30 6 6, .S 7 60 21 7],
  -- j = 8
  [.T 4 60 4 8 22, .S 5 (-60) 22 5],
  -- j = 9
  [.S 4 60 9 4],
  -- j = 10
  [.T 10 20 10 10 10],
  -- j = 11
  [.S 10 60 11 10, .T 10 (-20) 10 10 10],
  -- j = 12
  [.S 3 60 12 3, .T 3 (-60) 3 11 9, .S 4 60 9 4, .S 10 60 11 10, .T 10 (-20) 10 10 10],
  -- j = 13
  [.S 0 (-30) 37 0, .T 0 30 0 37 36, .S 1 (-30) 36 1, .T 2 (-60) 2 17 12, .H 2 30 4 1 20 26 2,
    .S 3 60 12 3, .T 3 (-60) 3 11 9, .S 4 60 9 4, .T 4 (-30) 4 8 22, .S 5 30 22 5,
    .T 5 (-30) 5 21 6, .S 6 15 6 6, .S 7 30 21 7, .T 7 (-30) 7 20 23, .S 8 30 23 8,
    .S 10 60 11 10, .T 10 (-20) 10 10 10, .S 13 60 17 13, .T 26 (-10) 26 26 26],
  -- j = 14
  [.T 3 (-60) 3 11 9, .S 4 60 9 4, .T 5 (-60) 5 21 6, .H 5 60 10 21 3 14 5, .S 6 30 6 6,
    .S 10 60 11 10, .T 10 (-40) 10 10 10],
  -- j = 15
  [.S 0 90 37 0, .T 0 (-90) 0 37 36, .S 1 90 36 1, .T 1 (-60) 1 35 18, .S 2 60 18 2,
    .H 2 (-30) 4 1 20 26 2, .T 3 (-60) 3 11 9, .S 4 60 9 4, .T 4 (-30) 4 8 22, .S 5 30 22 5,
    .T 5 (-90) 5 21 6, .H 5 60 10 21 3 14 5, .S 6 45 6 6, .S 7 30 21 7, .T 7 (-30) 7 20 23,
    .S 8 30 23 8, .S 10 60 11 10, .T 10 (-40) 10 10 10, .T 14 (-60) 14 28 32, .S 15 60 32 15,
    .S 19 60 35 19, .T 19 (-60) 19 34 24, .S 20 60 24 20, .S 25 60 34 25, .T 25 (-60) 25 33 27,
    .S 26 60 27 26, .T 26 (-10) 26 26 26, .S 28 60 33 28],
  -- j = 16
  [.S 0 30 37 0, .T 0 (-30) 0 37 36, .S 1 30 36 1, .T 2 60 2 17 12, .H 2 (-30) 4 1 20 26 2,
    .S 3 (-60) 12 3, .T 4 30 4 8 22, .S 5 (-30) 22 5, .T 5 (-30) 5 21 6, .H 5 60 10 21 3 14 5,
    .S 6 15 6 6, .S 7 (-30) 21 7, .T 7 30 7 20 23, .S 8 (-30) 23 8, .T 10 (-20) 10 10 10,
    .S 13 (-60) 17 13, .T 13 60 13 16 29, .S 14 (-60) 29 14, .T 26 10 26 26 26],
  -- j = 17
  [.S 0 30 37 0, .T 0 (-30) 0 37 36, .S 1 30 36 1, .T 2 60 2 17 12, .H 2 (-30) 4 1 20 26 2,
    .S 3 (-60) 12 3, .T 3 60 3 11 9, .S 4 (-60) 9 4, .T 4 30 4 8 22, .S 5 (-30) 22 5,
    .T 5 30 5 21 6, .S 6 (-15) 6 6, .S 7 (-30) 21 7, .T 7 30 7 20 23, .S 8 (-30) 23 8,
    .S 10 (-60) 11 10, .T 10 20 10 10 10, .T 26 10 26 26 26],
  -- j = 18
  [.S 0 30 37 0, .T 0 (-30) 0 37 36, .S 1 30 36 1, .S 2 60 18 2, .H 2 (-30) 4 1 20 26 2,
    .T 4 30 4 8 22, .S 5 (-30) 22 5, .T 5 30 5 21 6, .S 6 (-15) 6 6, .S 7 (-30) 21 7,
    .T 7 30 7 20 23, .S 8 (-30) 23 8, .T 26 10 26 26 26],
  -- j = 19
  [.S 0 90 37 0, .T 0 (-90) 0 37 36, .S 1 90 36 1, .T 1 (-60) 1 35 18, .S 2 60 18 2,
    .H 2 (-30) 4 1 20 26 2, .T 4 30 4 8 22, .S 5 (-30) 22 5, .T 5 30 5 21 6, .S 6 (-15) 6 6,
    .S 7 (-30) 21 7, .T 7 30 7 20 23, .S 8 (-30) 23 8, .S 19 60 35 19, .T 26 10 26 26 26],
  -- j = 20
  [.T 4 60 4 8 22, .S 5 (-60) 22 5, .T 5 60 5 21 6, .S 6 (-30) 6 6, .S 7 (-60) 21 7,
    .T 7 60 7 20 23, .S 8 (-60) 23 8],
  -- j = 21
  [.T 5 60 5 21 6, .S 6 (-30) 6 6],
  -- j = 22
  [.S 5 60 22 5],
  -- j = 23
  [.T 4 (-60) 4 8 22, .S 5 60 22 5, .S 8 60 23 8],
  -- j = 24
  [.T 4 (-60) 4 8 22, .S 5 60 22 5, .T 5 (-60) 5 21 6, .S 6 30 6 6, .S 7 60 21 7,
    .T 7 (-60) 7 20 23, .S 8 60 23 8, .S 20 60 24 20],
  -- j = 25
  [.S 0 90 37 0, .T 0 (-90) 0 37 36, .S 1 90 36 1, .T 1 (-60) 1 35 18, .S 2 60 18 2,
    .H 2 (-30) 4 1 20 26 2, .T 4 (-30) 4 8 22, .S 5 30 22 5, .T 5 (-30) 5 21 6, .S 6 15 6 6,
    .S 7 30 21 7, .T 7 (-30) 7 20 23, .S 8 30 23 8, .S 19 60 35 19, .T 19 (-60) 19 34 24,
    .S 20 60 24 20, .S 25 60 34 25, .T 26 10 26 26 26],
  -- j = 26
  [.T 26 20 26 26 26],
  -- j = 27
  [.S 26 60 27 26, .T 26 (-20) 26 26 26],
  -- j = 28
  [.S 0 90 37 0, .T 0 (-90) 0 37 36, .S 1 90 36 1, .T 1 (-60) 1 35 18, .S 2 60 18 2,
    .H 2 (-30) 4 1 20 26 2, .T 4 (-30) 4 8 22, .S 5 30 22 5, .T 5 (-30) 5 21 6, .S 6 15 6 6,
    .S 7 30 21 7, .T 7 (-30) 7 20 23, .S 8 30 23 8, .S 19 60 35 19, .T 19 (-60) 19 34 24,
    .S 20 60 24 20, .S 25 60 34 25, .T 25 (-60) 25 33 27, .S 26 60 27 26, .T 26 (-10) 26 26 26,
    .S 28 60 33 28],
  -- j = 29
  [.T 3 60 3 11 9, .S 4 (-60) 9 4, .T 5 60 5 21 6, .H 5 (-60) 10 21 3 14 5, .S 6 (-30) 6 6,
    .S 10 (-60) 11 10, .T 10 40 10 10 10, .S 14 60 29 14],
  -- j = 30
  [.S 0 (-30) 37 0, .T 0 30 0 37 36, .S 1 (-30) 36 1, .T 2 (-60) 2 17 12, .H 2 30 4 1 20 26 2,
    .S 3 60 12 3, .T 4 (-30) 4 8 22, .S 5 30 22 5, .T 5 30 5 21 6, .H 5 (-60) 10 21 3 14 5,
    .S 6 (-15) 6 6, .S 7 30 21 7, .T 7 (-30) 7 20 23, .S 8 30 23 8, .T 10 20 10 10 10,
    .S 13 60 17 13, .T 13 (-60) 13 16 29, .S 14 60 29 14, .S 16 60 30 16, .T 26 (-10) 26 26 26],
  -- j = 31
  [.S 0 (-60) 37 0, .T 0 60 0 37 36, .S 1 (-60) 36 1, .T 1 60 1 35 18, .S 2 (-60) 18 2,
    .T 2 60 2 17 12, .S 3 (-60) 12 3, .T 3 60 3 11 9, .S 4 (-60) 9 4, .T 4 60 4 8 22,
    .S 5 (-60) 22 5, .T 5 60 5 21 6, .S 6 (-30) 6 6, .S 7 (-60) 21 7, .T 7 60 7 20 23,
    .S 8 (-60) 23 8, .S 10 (-60) 11 10, .T 10 20 10 10 10, .S 13 (-60) 17 13, .T 13 60 13 16 29,
    .S 14 (-60) 29 14, .T 14 60 14 28 32, .S 15 (-60) 32 15, .T 15 60 15 31 30,
    .S 16 (-60) 30 16, .S 19 (-60) 35 19, .T 19 60 19 34 24, .S 20 (-60) 24 20,
    .S 25 (-60) 34 25, .T 25 60 25 33 27, .S 26 (-60) 27 26, .T 26 20 26 26 26,
    .S 28 (-60) 33 28],
  -- j = 32
  [.S 0 (-90) 37 0, .T 0 90 0 37 36, .S 1 (-90) 36 1, .T 1 60 1 35 18, .S 2 (-60) 18 2,
    .H 2 30 4 1 20 26 2, .T 3 60 3 11 9, .S 4 (-60) 9 4, .T 4 30 4 8 22, .S 5 (-30) 22 5,
    .T 5 90 5 21 6, .H 5 (-60) 10 21 3 14 5, .S 6 (-45) 6 6, .S 7 (-30) 21 7, .T 7 30 7 20 23,
    .S 8 (-30) 23 8, .S 10 (-60) 11 10, .T 10 40 10 10 10, .T 14 60 14 28 32, .S 19 (-60) 35 19,
    .T 19 60 19 34 24, .S 20 (-60) 24 20, .S 25 (-60) 34 25, .T 25 60 25 33 27,
    .S 26 (-60) 27 26, .T 26 10 26 26 26, .S 28 (-60) 33 28],
  -- j = 33
  [.S 0 (-90) 37 0, .T 0 90 0 37 36, .S 1 (-90) 36 1, .T 1 60 1 35 18, .S 2 (-60) 18 2,
    .H 2 30 4 1 20 26 2, .T 4 30 4 8 22, .S 5 (-30) 22 5, .T 5 30 5 21 6, .S 6 (-15) 6 6,
    .S 7 (-30) 21 7, .T 7 30 7 20 23, .S 8 (-30) 23 8, .S 19 (-60) 35 19, .T 19 60 19 34 24,
    .S 20 (-60) 24 20, .S 25 (-60) 34 25, .T 25 60 25 33 27, .S 26 (-60) 27 26,
    .T 26 10 26 26 26],
  -- j = 34
  [.S 0 (-90) 37 0, .T 0 90 0 37 36, .S 1 (-90) 36 1, .T 1 60 1 35 18, .S 2 (-60) 18 2,
    .H 2 30 4 1 20 26 2, .T 4 30 4 8 22, .S 5 (-30) 22 5, .T 5 30 5 21 6, .S 6 (-15) 6 6,
    .S 7 (-30) 21 7, .T 7 30 7 20 23, .S 8 (-30) 23 8, .S 19 (-60) 35 19, .T 19 60 19 34 24,
    .S 20 (-60) 24 20, .T 26 (-10) 26 26 26],
  -- j = 35
  [.S 0 (-90) 37 0, .T 0 90 0 37 36, .S 1 (-90) 36 1, .T 1 60 1 35 18, .S 2 (-60) 18 2,
    .H 2 30 4 1 20 26 2, .T 4 (-30) 4 8 22, .S 5 30 22 5, .T 5 (-30) 5 21 6, .S 6 15 6 6,
    .S 7 30 21 7, .T 7 (-30) 7 20 23, .S 8 30 23 8, .T 26 (-10) 26 26 26],
  -- j = 36
  [.S 0 (-60) 37 0, .T 0 60 0 37 36],
  -- j = 37
  [.S 0 78 37 0, .T 0 (-18) 0 37 36, .H 0 (-12) 0 0 19 0 0, .S 1 18 36 1, .T 1 (-12) 1 35 18,
    .S 2 12 18 2, .H 2 (-6) 4 1 20 26 2, .T 4 6 4 8 22, .S 5 (-6) 22 5, .T 5 6 5 21 6,
    .S 6 (-3) 6 6, .S 7 (-6) 21 7, .T 7 6 7 20 23, .S 8 (-6) 23 8, .S 19 12 35 19,
    .T 26 2 26 26 26]
  ]

/-- The reduction coefficients `(a_j, b_j)`, `60·Y_j = a_j Y₄ + b_j Y₅`. -/
def coefs37 : List (ℤ × ℤ) :=
  [(0, 0), (0, 0), (0, 0), (60, 0), (60, 0), (0, 60), (0, 0), (0, 60), (-60, 60), (-60, 0),
    (0, 0), (0, 0), (-60, 0), (-60, 0), (-60, -60), (0, -60), (0, -60), (60, 0), (0, 0), (0, 0),
    (-60, 0), (0, -60), (0, -60), (60, -60), (60, 0), (60, 0), (0, 0), (0, 0), (60, 0), (60, 60),
    (0, 60), (0, 0), (0, 60), (-60, 0), (-60, 0), (0, 0), (0, 0), (0, 0)]

theorem redCheck37_a :
    (List.range' 0 10).all (redCheck 37 (-2) 60 4 5 certs37 coefs37) = true := by
  decide +kernel

theorem redCheck37_b :
    (List.range' 10 10).all (redCheck 37 (-2) 60 4 5 certs37 coefs37) = true := by
  decide +kernel

theorem redCheck37_c :
    (List.range' 20 10).all (redCheck 37 (-2) 60 4 5 certs37 coefs37) = true := by
  decide +kernel

theorem redCheck37_d :
    (List.range' 30 8).all (redCheck 37 (-2) 60 4 5 certs37 coefs37) = true := by
  decide +kernel

theorem redCheck37 {j : ℕ} (hj : j ≤ 37) : redCheck 37 (-2) 60 4 5 certs37 coefs37 j = true := by
  have h : (List.range' 0 10 ++ List.range' 10 10 ++ List.range' 20 10 ++ List.range' 30 8).all
      (redCheck 37 (-2) 60 4 5 certs37 coefs37) = true := by
    simp only [List.all_append, redCheck37_a, redCheck37_b, redCheck37_c, redCheck37_d,
      Bool.and_self]
  rw [show List.range' 0 10 ++ List.range' 10 10 ++ List.range' 20 10 ++ List.range' 30 8 =
    List.range 38 by decide, List.all_eq_true] at h
  exact h j (List.mem_range.mpr (by omega))

/-- `a_j`. -/
def a37 (j : ℕ) : ℤ := (coefs37.getD j (0, 0)).1

/-- `b_j`. -/
def b37 (j : ℕ) : ℤ := (coefs37.getD j (0, 0)).2

variable (f : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2)
  (hT : heckeTCuspNat (N := 37) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) =
    ((-2 : ℤ) : ℂ) • res f)

include hT in
/-- **The reduction**: `60·Y_j = a_j Y₄ + b_j Y₅` for every `j ≤ 37`, for every eigenform with
`T₂ f = −2f`. -/
theorem reduce37 {j : ℕ} (hj : j ≤ 37) :
    (60 : ℂ) * stdSym f j = a37 j * stdSym f 4 + b37 j * stdSym f 5 := by
  have h := reduce_of_redCheck f (by norm_num) hT (redCheck37 hj)
  exact_mod_cast h

theorem coefs37_dvd : ∀ j < 38, 60 ∣ a37 j ∧ 60 ∣ b37 j := by decide

include hT in
/-- **Every symbol is an integer combination of `Y₄` and `Y₅`**: `Y_j = (a_j/60) Y₄ + (b_j/60) Y₅`
with `a_j/60, b_j/60 ∈ {−1, 0, 1}`. -/
theorem stdSym37_eq {j : ℕ} (hj : j ≤ 37) :
    stdSym f j = ((a37 j / 60 : ℤ) : ℂ) * stdSym f 4 + ((b37 j / 60 : ℤ) : ℂ) * stdSym f 5 := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coefs37_dvd j (by omega)
  have h := reduce37 f hT hj
  rw [hu, hv] at h ⊢
  rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast at h
  linear_combination h / 60

include hT in
/-- **`Y₄ ≠ 0`** for every nonzero eigenform with `T₂ f = −2f`. -/
theorem stdSym_four_ne_zero (hf : f ≠ 0) : stdSym f 4 ≠ 0 :=
  stdSym_ne_zero_of_reduce f hf (by norm_num : (60 : ℤ) ≠ 0) a37 b37
    fun j hj ↦ by exact_mod_cast reduce37 f hT hj

/-! ## The twisted sums -/

/-- The values of `χ₋₇` on `0, …, 6`. -/
def vals7 : List ℤ := [0, 1, 1, -1, 1, -1, -1]

/-- The values of `χ₋₄` on `0, …, 3`. -/
def vals4 : List ℤ := [0, 1, 0, -1]

/-- The Farey paths from `0` to `a/7`, `a = 1, …, 6` (continued fractions). -/
def paths7 : List (List Step) := [
  [],
  [⟨0, 1, 1, 7, 1, 16⟩],
  [⟨0, 1, 1, 3, 1, 25⟩, ⟨1, 3, 2, 7, -1, 27⟩],
  [⟨0, 1, 1, 2, 1, 19⟩, ⟨1, 2, 3, 7, -1, 22⟩],
  [⟨0, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 2, -1, 2⟩, ⟨1, 2, 4, 7, 1, 32⟩],
  [⟨0, 1, 1, 1, 1, 1⟩, ⟨1, 1, 2, 3, -1, 3⟩, ⟨2, 3, 5, 7, 1, 11⟩],
  [⟨0, 1, 1, 1, 1, 1⟩, ⟨1, 1, 6, 7, -1, 7⟩]]

/-- The Farey paths from `0` to `1/4` and `3/4`. -/
def paths4 : List (List Step) := [
  [],
  [⟨0, 1, 1, 4, 1, 28⟩],
  [],
  [⟨0, 1, 1, 1, 1, 1⟩, ⟨1, 1, 3, 4, -1, 4⟩]]

/-- The linear form of the twisted sum for `χ₋₇`. -/
def form7 : List (ℕ × ℤ) := twistList (vals7.getD · 0) (paths7.getD · []) 7

/-- The linear form of the twisted sum for `χ₋₄`. -/
def form4 : List (ℕ × ℤ) := twistList (vals4.getD · 0) (paths4.getD · []) 4

theorem twistCheck7 : twistCheck 37 (vals7.getD · 0) (paths7.getD · []) 7 = true := by
  decide +kernel

theorem twistCheck4 : twistCheck 37 (vals4.getD · 0) (paths4.getD · []) 4 = true := by
  decide +kernel

include hT in
/-- **The twisted sum for `χ₋₇`**: `∑_{a mod 7} ψ(a) ∫₀^{a/7} f = 2Y₄`. -/
theorem twistSum_seven (ψ : DirichletCharacter ℂ 7) (hψ : ∀ k : ℕ, k < 7 → ψ k = vals7.getD k 0) :
    ∑ a : ZMod 7, ψ a * cuspIntegral f 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) = 2 * stdSym f 4 := by
  rw [twistSum_eq f ψ _ hψ _ twistCheck7, ← form7]
  have h := mul_evalForm_eq_of_reduce a37 b37 (stdSym f)
    (fun j hj ↦ by exact_mod_cast reduce37 f hT hj) form7 (by decide +kernel)
  have hA : (form7.map fun q ↦ q.2 * a37 q.1).sum = 120 := by decide +kernel
  have hB : (form7.map fun q ↦ q.2 * b37 q.1).sum = 0 := by decide +kernel
  rw [hA, hB] at h
  push_cast at h
  linear_combination h / 60

include hT in
/-- **The twisted sum for `χ₋₄`**: `∑_{a mod 4} χ₋₄(a) ∫₀^{a/4} f = 2Y₄`. -/
theorem twistSum_four (ψ : DirichletCharacter ℂ 4) (hψ : ∀ k : ℕ, k < 4 → ψ k = vals4.getD k 0) :
    ∑ a : ZMod 4, ψ a * cuspIntegral f 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) = 2 * stdSym f 4 := by
  rw [twistSum_eq f ψ _ hψ _ twistCheck4, ← form4]
  have h := mul_evalForm_eq_of_reduce a37 b37 (stdSym f)
    (fun j hj ↦ by exact_mod_cast reduce37 f hT hj) form4 (by decide +kernel)
  have hA : (form4.map fun q ↦ q.2 * a37 q.1).sum = 120 := by decide +kernel
  have hB : (form4.map fun q ↦ q.2 * b37 q.1).sum = 0 := by decide +kernel
  rw [hA, hB] at h
  push_cast at h
  linear_combination h / 60

/-! ## The characters -/

section Seven

private instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable (ψ : DirichletCharacter ℂ 7) (h3 : ψ 3 = -1)

include h3 in
theorem vals7_spec : ∀ k : ℕ, k < 7 → ψ k = vals7.getD k 0 := by
  have h2 : ψ 2 = 1 := by
    rw [show (2 : ZMod 7) = 3 * 3 from rfl, map_mul, h3]
    norm_num
  have h4 : ψ 4 = 1 := by
    rw [show (4 : ZMod 7) = 2 * 2 from rfl, map_mul, h2]
    norm_num
  have h5 : ψ 5 = -1 := by
    rw [show (5 : ZMod 7) = 3 * 4 from rfl, map_mul, h3, h4]
    norm_num
  have h6 : ψ 6 = -1 := by
    rw [show (6 : ZMod 7) = 3 * 2 from rfl, map_mul, h3, h2]
    norm_num
  have h0 : ψ 0 = 0 := MulChar.map_nonunit ψ (by decide)
  have h1 : ψ 1 = 1 := map_one ψ
  intro k hk
  interval_cases k <;> simp [vals7, h0, h1, h2, h3, h4, h5, h6]

include h3 in
theorem ne_one_seven : ψ ≠ 1 := by
  rintro rfl
  have h : (1 : DirichletCharacter ℂ 7) 3 = 1 := MulChar.one_apply (IsUnit.of_mul_eq_one 5 rfl)
  rw [h] at h3
  norm_num at h3

include h3 in
theorem isPrimitive_seven : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have h1 : ψ.conductor ≠ 1 := fun h ↦
    ne_one_seven ψ h3 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp (DirichletCharacter.conductor_dvd_level ψ)
    with h | h
  · exact absurd h h1
  · exact h

include h3 in
theorem isQuadratic_seven : ψ.IsQuadratic := by
  intro a
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 7 ∧ (k : ZMod 7) = a :=
    ⟨a.val, a.val_lt, ZMod.natCast_zmod_val a⟩
  rw [vals7_spec ψ h3 k hk]
  interval_cases k <;> simp [vals7]

include h3 in
theorem inv_seven : ψ⁻¹ = ψ := (isQuadratic_seven ψ h3).inv

include h3 in
/-- `g(χ₋₇)² = −7`. -/
theorem gaussSum_sq_seven : gaussSum ψ ZMod.stdAddChar ^ 2 = -7 := by
  have h6 := vals7_spec ψ h3 6 (by norm_num)
  rw [gaussSum_sq (ne_one_seven ψ h3) (isQuadratic_seven ψ h3) (ZMod.isPrimitive_stdAddChar 7),
    ZMod.card, show (-1 : ZMod 7) = ((6 : ℕ) : ZMod 7) from rfl, h6]
  norm_num [vals7]

/-- **The character exists**: the Legendre symbol modulo 7 has `χ(3) = −1`. -/
theorem exists_three_eq_neg_one : ∃ ψ : DirichletCharacter ℂ 7, ψ 3 = -1 := by
  refine ⟨(quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ), ?_⟩
  rw [MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)]
  simp

end Seven

theorem vals4_spec : ∀ k : ℕ, k < 4 → chiFour k = vals4.getD k 0 := by
  intro k hk
  rw [chiFour_natCast]
  congr 1
  interval_cases k <;> rfl

/-! ## The central values -/

/-- **Birch–Manin for `χ₋₇`**: `g(χ₋₇)·L(f ⊗ χ₋₇, 1) = 4πi·Y₄`. -/
theorem gaussSum_mul_L_seven (ψ : DirichletCharacter ℂ 7) (h3 : ψ 3 = -1) :
    gaussSum ψ ZMod.stdAddChar * ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm cusp37a ψ) 1 =
      4 * π * I * stdSym cusp37a 4 := by
  have h := gaussSum_mul_L_twistForm cusp37a (isPrimitive_seven ψ h3) (ne_one_seven ψ h3)
  rw [inv_seven ψ h3, twistSum_seven cusp37a heckeT_two_cusp37a ψ (vals7_spec ψ h3)] at h
  rw [h]
  ring

/-- **`L(E^{−7}, 1) ≠ 0`** for 37a1: `L(f ⊗ χ₋₇, 1) ≠ 0`. -/
theorem L_twist_seven_ne_zero (ψ : DirichletCharacter ℂ 7) (h3 : ψ 3 = -1) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm cusp37a ψ) 1 ≠ 0 := by
  intro h0
  have h := gaussSum_mul_L_seven ψ h3
  rw [h0, mul_zero] at h
  have hY := stdSym_four_ne_zero cusp37a heckeT_two_cusp37a cusp37a_ne_zero
  have : (4 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact hY (by simpa [this] using h.symm)

/-- **`L(E^{−4}, 1) = 2π·Y₄`** for 37a1 (`g(χ₋₄) = 2i`). -/
theorem L_twist_four :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm cusp37a chiFour) 1 =
      2 * π * stdSym cusp37a 4 := by
  have h := gaussSum_mul_L_twistForm cusp37a chiFour_isPrimitive chiFour_ne_one
  rw [chiFour_inv, twistSum_four cusp37a heckeT_two_cusp37a chiFour vals4_spec,
    gaussSum_chiFour] at h
  have hI : (2 * I : ℂ) ≠ 0 := by simp [I_ne_zero]
  apply mul_left_cancel₀ hI
  rw [h]
  ring

/-- **`L(E^{−4}, 1) ≠ 0`** for 37a1. -/
theorem L_twist_four_ne_zero :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm cusp37a chiFour) 1 ≠ 0 := by
  rw [L_twist_four]
  exact mul_ne_zero (by simp [Real.pi_ne_zero])
    (stdSym_four_ne_zero cusp37a heckeT_two_cusp37a cusp37a_ne_zero)

/-- **`7·L(E^{−7}, 1)² = 4·L(E^{−4}, 1)²`**: the central values times `√|D|` agree up to sign. -/
theorem seven_mul_L_sq (ψ : DirichletCharacter ℂ 7) (h3 : ψ 3 = -1) :
    7 * ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm cusp37a ψ) 1 ^ 2 =
      4 * ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm cusp37a chiFour) 1 ^ 2 := by
  have h := congrArg (· ^ 2) (gaussSum_mul_L_seven ψ h3)
  simp only [mul_pow, gaussSum_sq_seven ψ h3, I_sq] at h
  rw [L_twist_four]
  linear_combination -h

end TauTrack.Heegner.Level37Twist
