module

public import TauTrack.Descent.RankLower
import Mathlib.Tactic

/-!
# The curve 389a1 has rank at least 2, and no torsion

`E : y² + y = x³ + x² − 2x` over `ℚ`, of discriminant 389 (Cremona's 389a1, the curve of rank 2 of least
conductor in Cremona's tables and the LMFDB).

* `torsion_curve389a1_eq_bot`: **`E(ℚ)` is torsion-free.** `#E(𝔽₂) = 5` and `#E(𝔽₇) = 13`, counted by the kernel;
  `2·5` and `7·13` are coprime.
* `linearIndependent_points389`: **the points `(0, 0)` and `(−1, 1)` are linearly independent over `ℤ`.**
  The certificate, two parity functionals (`TauTrack.Descent.even_sum_mul_of_sum_zsmul_eq_zero`):
  modulo 3, `3·(0, 0) = 0` and `3·(−1, 1) = (2, 1)`, a point of order 2: so `a₂` is even in a relation
  `a₁(0, 0) + a₂(−1, 1) = 0`;
  modulo 17, `6·(0, 0) = 6·(−1, 1) = (5, 8)`, a point of order 2: so `a₁ + a₂` is even.
  Then descent, using that there is no 2-torsion.
* `two_le_finrank_point_curve389a1`: **`2 ≤ rank E(ℚ)`**, with TauCeti's Mordell–Weil theorem for the finite
  generation.

The upper bound is in `Descent/Rank389.lean`: `finrank_point_curve389a1` (rank exactly 2).

S51 stage 8(a) (`docs/batches/S51-progress.md`). The certificates were found by `scripts/numerics/rank_lower_certificates.py`.
-/

@[expose] public section

open WeierstrassCurve Affine

namespace TauTrack.Descent

/-- The curve 389a1, `y² + y = x³ + x² − 2x`, as an integral Weierstrass model. -/
abbrev curve389a1 : WeierstrassCurve ℤ := ⟨0, 1, 1, -2, 0⟩

/-- Over any commutative ring, the affine points of 389a1 are the solutions of `y² + y = x³ + x² − 2x`. -/
theorem equation_curve389a1_iff {R : Type*} [CommRing R] (x y : R) :
    (curve389a1.baseChange R).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_one, map_neg, map_ofNat]
  grind

/-- The discriminant of 389a1 is 389. -/
@[simp]
theorem Δ_curve389a1 : curve389a1.Δ = 389 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- 389a1 is an elliptic curve over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve389a1 {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve389a1.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve389a1, map_ofNat,
    ← map_ofNat (algebraMap ℚ R)]
  exact (IsUnit.mk0 (389 : ℚ) (by norm_num)).map _

/-! ### The two points -/

/-- The `x`-coordinates of the points `(0, 0)` and `(−1, 1)`. -/
def X389 : Fin 2 → ℤ := ![0, -1]

/-- The `y`-coordinates of the points `(0, 0)` and `(−1, 1)`. -/
def Y389 : Fin 2 → ℤ := ![0, 1]

/-- `(0, 0)` and `(−1, 1)` are points of 389a1. -/
theorem nonsingular_points389 (i : Fin 2) :
    (curve389a1.baseChange ℚ).toAffine.Nonsingular (X389 i : ℚ) (Y389 i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curve389a1_iff]
  fin_cases i
  · simp [X389, Y389]
  · simp [X389, Y389]
    norm_num

/-- The rational points `(0, 0)` and `(−1, 1)` of 389a1. -/
def points389 (i : Fin 2) : (curve389a1.baseChange ℚ).toAffine.Point :=
  .some _ _ (nonsingular_points389 i)

/-! ### Torsion: the counts modulo 2 and 7 -/

private instance prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private instance prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private instance elliptic389_zmod_two :
    (curve389a1.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance elliptic389_zmod_seven :
    (curve389a1.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private theorem card_point_curve389a1_zmod (p : ℕ) [Fact p.Prime]
    [(curve389a1.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (curve389a1.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 2 * xy.1} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 2 * xy.1)
      fun xy ↦ by rw [← algebraMap_int_eq]; exact equation_curve389a1_iff xy.1 xy.2),
    Nat.card_eq_fintype_card]

/-- 389a1 has 5 points over `𝔽₂`, including the point at infinity. -/
theorem card_point_curve389a1_zmod_two :
    Nat.card (curve389a1.map (Int.castRingHom (ZMod 2))).toAffine.Point = 5 := by
  rw [card_point_curve389a1_zmod]
  decide

/-- 389a1 has 13 points over `𝔽₇`, including the point at infinity. -/
theorem card_point_curve389a1_zmod_seven :
    Nat.card (curve389a1.map (Int.castRingHom (ZMod 7))).toAffine.Point = 13 := by
  rw [card_point_curve389a1_zmod]
  decide

/-- **The rational torsion of 389a1 is trivial.** -/
theorem torsion_curve389a1_eq_bot :
    AddCommGroup.torsion (curve389a1.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curve389a1 (p := 2) (q := 7) (by rw [Δ_curve389a1]; norm_num)
    (by rw [Δ_curve389a1]; norm_num) card_point_curve389a1_zmod_two card_point_curve389a1_zmod_seven
    (by norm_num)

/-! ### The certificate modulo 3 -/

private theorem nonsingular389_zmod_three (i : Fin 2) :
    (curve389a1.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular (X389 i : ZMod 3) (Y389 i : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingular389_T_three :
    (curve389a1.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular 2 1 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 3: `3·(0, 0) = 0` and `3·(−1, 1) = (2, 1)`. -/
private theorem cert389_three (i : Fin 2) :
    3 • (Point.some _ _ (nonsingular389_zmod_three i) :
        (curve389a1.map (Int.castRingHom (ZMod 3))).toAffine.Point) =
      (![0, 1] : Fin 2 → ℕ) i • Point.some 2 1 nonsingular389_T_three := by
  fin_cases i <;> decide +kernel

/-- Modulo 3, `(2, 1)` has order 2. -/
private theorem two_nsmul389_T_three : 2 • Point.some 2 1 nonsingular389_T_three = 0 := by
  decide +kernel

/-! ### The certificate modulo 17 -/

private theorem nonsingular389_zmod_seventeen (i : Fin 2) :
    (curve389a1.map (Int.castRingHom (ZMod 17))).toAffine.Nonsingular (X389 i : ZMod 17) (Y389 i : ZMod 17) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingular389_T_seventeen :
    (curve389a1.map (Int.castRingHom (ZMod 17))).toAffine.Nonsingular 5 8 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 17: `6·(0, 0) = 6·(−1, 1) = (5, 8)`. -/
private theorem cert389_seventeen (i : Fin 2) :
    6 • (Point.some _ _ (nonsingular389_zmod_seventeen i) :
        (curve389a1.map (Int.castRingHom (ZMod 17))).toAffine.Point) =
      (![1, 1] : Fin 2 → ℕ) i • Point.some 5 8 nonsingular389_T_seventeen := by
  fin_cases i <;> decide +kernel

/-- Modulo 17, `(5, 8)` has order 2. -/
private theorem two_nsmul389_T_seventeen : 2 • Point.some 5 8 nonsingular389_T_seventeen = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `a₁·(0, 0) + a₂·(−1, 1) = 0` on 389a1 both coefficients are even. -/
theorem even_of_sum_zsmul_points389_eq_zero (a : Fin 2 → ℤ) (ha : ∑ i, a i • points389 i = 0)
    (i : Fin 2) : Even (a i) := by
  have h3 := sum_zsmul_some_zmod_eq_zero curve389a1 3 (by rw [Δ_curve389a1]; norm_num) X389 Y389
    nonsingular_points389 nonsingular389_zmod_three a ha
  have e3 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 3 ![0, 1] (Point.some_ne_zero _)
    two_nsmul389_T_three cert389_three a h3
  have h17 := sum_zsmul_some_zmod_eq_zero curve389a1 17 (by rw [Δ_curve389a1]; norm_num) X389 Y389
    nonsingular_points389 nonsingular389_zmod_seventeen a ha
  have e17 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 6 ![1, 1] (Point.some_ne_zero _)
    two_nsmul389_T_seventeen cert389_seventeen a h17
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, zero_add] at e3 e17
  rw [Int.even_iff] at e3 e17 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · exact e3

/-- **The points `(0, 0)` and `(−1, 1)` of 389a1 are linearly independent over `ℤ`.** -/
theorem linearIndependent_points389 : LinearIndependent ℤ points389 :=
  linearIndependent_of_forall_even points389
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_curve389a1_eq_bot) even_of_sum_zsmul_points389_eq_zero

/-- **389a1 has rank at least 2.** -/
theorem two_le_finrank_point_curve389a1 :
    2 ≤ Module.finrank ℤ (curve389a1.baseChange ℚ).toAffine.Point := by
  simpa using linearIndependent_points389.fintype_card_le_finrank

end TauTrack.Descent
