module

public import TauTrack.Descent.RankLower
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.Curve37a1
import Mathlib.Tactic

/-!
# The curve 5077a1 has rank at least 3; 37a1 and 5077a1 have no torsion

`E : y² + y = x³ − 7x + 6` over `ℚ`, of discriminant 5077 (Cremona's 5077a1, the curve of rank 3 of least
conductor in Cremona's tables and the LMFDB; the curve of Buhler, Gross and Zagier, Math. Comp. 44 (1985)).

* `torsion_curve5077a1_eq_bot`: **`E(ℚ)` is torsion-free.** `#E(𝔽₂) = 5` and `#E(𝔽₃) = 7`.
* `linearIndependent_points5077`: **the points `(−2, 3)`, `(−1, 3)`, `(0, 2)` are linearly independent over `ℤ`.**
  Three parity functionals (`TauTrack.Descent.even_sum_mul_of_sum_zsmul_eq_zero`); in a relation
  `a₁(−2, 3) + a₂(−1, 3) + a₃(0, 2) = 0`:
  modulo 5, with `m = 5` and `T = (0, 2)`: `a₁ + a₃` is even;
  modulo 11, with `m = 9` and `T = (5, 5)`: `a₃` is even;
  modulo 13, with `m = 9` and `T = (4, 6)`: `a₁ + a₂` is even.
* `three_le_finrank_point_curve5077a1`: **`3 ≤ rank E(ℚ)`.**
* `torsion_curve37a1_eq_bot`: the rational torsion of 37a1 is trivial (`#E(𝔽₂) = 5`, `#E(𝔽₃) = 7`); with
  TauCeti's `finrank_point_curve37a1_pos`, `one_le_finrank_point_curve37a1`.

The upper bounds are in `Descent/Rank5077.lean` (`finrank_point_curve5077a1`, rank exactly 3) and `Descent/Rank37.lean`
(`finrank_point_curve37a1`, rank exactly 1).

S51 stage 8(b) (`docs/batches/S51-progress.md`). The certificates were found by `scripts/numerics/rank_lower_certificates.py`.
-/

@[expose] public section

open WeierstrassCurve Affine TauCeti.WorkedExamples

namespace TauTrack.Descent

/-- The curve 5077a1, `y² + y = x³ − 7x + 6`, as an integral Weierstrass model. -/
abbrev curve5077a1 : WeierstrassCurve ℤ := ⟨0, 0, 1, -7, 6⟩

/-- Over any commutative ring, the affine points of 5077a1 are the solutions of `y² + y = x³ − 7x + 6`. -/
theorem equation_curve5077a1_iff {R : Type*} [CommRing R] (x y : R) :
    (curve5077a1.baseChange R).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - 7 * x + 6 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_one, map_neg, map_ofNat]
  grind

/-- The discriminant of 5077a1 is 5077. -/
@[simp]
theorem Δ_curve5077a1 : curve5077a1.Δ = 5077 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- 5077a1 is an elliptic curve over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve5077a1 {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve5077a1.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve5077a1, map_ofNat,
    ← map_ofNat (algebraMap ℚ R)]
  exact (IsUnit.mk0 (5077 : ℚ) (by norm_num)).map _

/-! ### The three points -/

/-- The `x`-coordinates of the points `(−2, 3)`, `(−1, 3)`, `(0, 2)`. -/
def X5077 : Fin 3 → ℤ := ![-2, -1, 0]

/-- The `y`-coordinates of the points `(−2, 3)`, `(−1, 3)`, `(0, 2)`. -/
def Y5077 : Fin 3 → ℤ := ![3, 3, 2]

/-- `(−2, 3)`, `(−1, 3)` and `(0, 2)` are points of 5077a1. -/
theorem nonsingular_points5077 (i : Fin 3) :
    (curve5077a1.baseChange ℚ).toAffine.Nonsingular (X5077 i : ℚ) (Y5077 i : ℚ) := by
  apply equation_iff_nonsingular.1
  rw [equation_curve5077a1_iff]
  fin_cases i <;> simp [X5077, Y5077] <;> norm_num

/-- The rational points `(−2, 3)`, `(−1, 3)`, `(0, 2)` of 5077a1. -/
def points5077 (i : Fin 3) : (curve5077a1.baseChange ℚ).toAffine.Point :=
  .some _ _ (nonsingular_points5077 i)

/-! ### Torsion: the counts modulo 2 and 3 -/

private instance prime_five' : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private instance prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private instance prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

private instance elliptic5077_zmod_two :
    (curve5077a1.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance elliptic5077_zmod_three :
    (curve5077a1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private theorem card_point_curve5077a1_zmod (p : ℕ) [Fact p.Prime]
    [(curve5077a1.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (curve5077a1.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - 7 * xy.1 + 6} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - 7 * xy.1 + 6)
      fun xy ↦ by rw [← algebraMap_int_eq]; exact equation_curve5077a1_iff xy.1 xy.2),
    Nat.card_eq_fintype_card]

/-- 5077a1 has 5 points over `𝔽₂`, including the point at infinity. -/
theorem card_point_curve5077a1_zmod_two :
    Nat.card (curve5077a1.map (Int.castRingHom (ZMod 2))).toAffine.Point = 5 := by
  rw [card_point_curve5077a1_zmod]
  decide

/-- 5077a1 has 7 points over `𝔽₃`, including the point at infinity. -/
theorem card_point_curve5077a1_zmod_three :
    Nat.card (curve5077a1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 7 := by
  rw [card_point_curve5077a1_zmod]
  decide

/-- **The rational torsion of 5077a1 is trivial.** -/
theorem torsion_curve5077a1_eq_bot :
    AddCommGroup.torsion (curve5077a1.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curve5077a1 (p := 2) (q := 3) (by rw [Δ_curve5077a1]; norm_num)
    (by rw [Δ_curve5077a1]; norm_num) card_point_curve5077a1_zmod_two
    card_point_curve5077a1_zmod_three (by norm_num)

/-! ### The certificate modulo 5 -/

private theorem nonsingular5077_zmod_five (i : Fin 3) :
    (curve5077a1.map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular (X5077 i : ZMod 5) (Y5077 i : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingular5077_T_five :
    (curve5077a1.map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular 0 2 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 5: `5·(−2, 3) = 5·(0, 2) = (0, 2)` and `5·(−1, 3) = 0`. -/
private theorem cert5077_five (i : Fin 3) :
    5 • (Point.some _ _ (nonsingular5077_zmod_five i) :
        (curve5077a1.map (Int.castRingHom (ZMod 5))).toAffine.Point) =
      (![1, 0, 1] : Fin 3 → ℕ) i • Point.some 0 2 nonsingular5077_T_five := by
  fin_cases i <;> decide +kernel

/-- Modulo 5, `(0, 2)` has order 2. -/
private theorem two_nsmul5077_T_five : 2 • Point.some 0 2 nonsingular5077_T_five = 0 := by
  decide +kernel

/-! ### The certificate modulo 11 -/

private theorem nonsingular5077_zmod_eleven (i : Fin 3) :
    (curve5077a1.map (Int.castRingHom (ZMod 11))).toAffine.Nonsingular (X5077 i : ZMod 11)
      (Y5077 i : ZMod 11) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingular5077_T_eleven :
    (curve5077a1.map (Int.castRingHom (ZMod 11))).toAffine.Nonsingular 5 5 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 11: `9·(−2, 3) = 9·(−1, 3) = 0` and `9·(0, 2) = (5, 5)`. -/
private theorem cert5077_eleven (i : Fin 3) :
    9 • (Point.some _ _ (nonsingular5077_zmod_eleven i) :
        (curve5077a1.map (Int.castRingHom (ZMod 11))).toAffine.Point) =
      (![0, 0, 1] : Fin 3 → ℕ) i • Point.some 5 5 nonsingular5077_T_eleven := by
  fin_cases i <;> decide +kernel

/-- Modulo 11, `(5, 5)` has order 2. -/
private theorem two_nsmul5077_T_eleven : 2 • Point.some 5 5 nonsingular5077_T_eleven = 0 := by
  decide +kernel

/-! ### The certificate modulo 13 -/

private theorem nonsingular5077_zmod_thirteen (i : Fin 3) :
    (curve5077a1.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular (X5077 i : ZMod 13)
      (Y5077 i : ZMod 13) := by
  rw [nonsingular_iff, equation_iff]
  fin_cases i <;> decide

private theorem nonsingular5077_T_thirteen :
    (curve5077a1.map (Int.castRingHom (ZMod 13))).toAffine.Nonsingular 4 6 := by
  rw [nonsingular_iff, equation_iff]
  decide

/-- Modulo 13: `9·(−2, 3) = 9·(−1, 3) = (4, 6)` and `9·(0, 2) = 0`. -/
private theorem cert5077_thirteen (i : Fin 3) :
    9 • (Point.some _ _ (nonsingular5077_zmod_thirteen i) :
        (curve5077a1.map (Int.castRingHom (ZMod 13))).toAffine.Point) =
      (![1, 1, 0] : Fin 3 → ℕ) i • Point.some 4 6 nonsingular5077_T_thirteen := by
  fin_cases i <;> decide +kernel

/-- Modulo 13, `(4, 6)` has order 2. -/
private theorem two_nsmul5077_T_thirteen : 2 • Point.some 4 6 nonsingular5077_T_thirteen = 0 := by
  decide +kernel

/-! ### Independence -/

/-- In a relation `a₁·(−2, 3) + a₂·(−1, 3) + a₃·(0, 2) = 0` on 5077a1 the three coefficients are even. -/
theorem even_of_sum_zsmul_points5077_eq_zero (a : Fin 3 → ℤ) (ha : ∑ i, a i • points5077 i = 0)
    (i : Fin 3) : Even (a i) := by
  have h5 := sum_zsmul_some_zmod_eq_zero curve5077a1 5 (by rw [Δ_curve5077a1]; norm_num) X5077 Y5077
    nonsingular_points5077 nonsingular5077_zmod_five a ha
  have e5 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 5 ![1, 0, 1] (Point.some_ne_zero _)
    two_nsmul5077_T_five cert5077_five a h5
  have h11 := sum_zsmul_some_zmod_eq_zero curve5077a1 11 (by rw [Δ_curve5077a1]; norm_num) X5077 Y5077
    nonsingular_points5077 nonsingular5077_zmod_eleven a ha
  have e11 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 9 ![0, 0, 1] (Point.some_ne_zero _)
    two_nsmul5077_T_eleven cert5077_eleven a h11
  have h13 := sum_zsmul_some_zmod_eq_zero curve5077a1 13 (by rw [Δ_curve5077a1]; norm_num) X5077 Y5077
    nonsingular_points5077 nonsingular5077_zmod_thirteen a ha
  have e13 := even_sum_mul_of_sum_zsmul_eq_zero _ _ 9 ![1, 1, 0] (Point.some_ne_zero _)
    two_nsmul5077_T_thirteen cert5077_thirteen a h13
  rw [Fin.sum_univ_three] at e5 e11 e13
  have c0 : ((![1, 0, 1] : Fin 3 → ℕ) 0 : ℤ) = 1 := rfl
  have c1 : ((![1, 0, 1] : Fin 3 → ℕ) 1 : ℤ) = 0 := rfl
  have c2 : ((![1, 0, 1] : Fin 3 → ℕ) 2 : ℤ) = 1 := rfl
  have d0 : ((![0, 0, 1] : Fin 3 → ℕ) 0 : ℤ) = 0 := rfl
  have d1 : ((![0, 0, 1] : Fin 3 → ℕ) 1 : ℤ) = 0 := rfl
  have d2 : ((![0, 0, 1] : Fin 3 → ℕ) 2 : ℤ) = 1 := rfl
  have f0 : ((![1, 1, 0] : Fin 3 → ℕ) 0 : ℤ) = 1 := rfl
  have f1 : ((![1, 1, 0] : Fin 3 → ℕ) 1 : ℤ) = 1 := rfl
  have f2 : ((![1, 1, 0] : Fin 3 → ℕ) 2 : ℤ) = 0 := rfl
  rw [c0, c1, c2] at e5
  rw [d0, d1, d2] at e11
  rw [f0, f1, f2] at e13
  rw [Int.even_iff] at e5 e11 e13 ⊢
  fin_cases i
  · change a 0 % 2 = 0
    omega
  · change a 1 % 2 = 0
    omega
  · change a 2 % 2 = 0
    omega

/-- **The points `(−2, 3)`, `(−1, 3)`, `(0, 2)` of 5077a1 are linearly independent over `ℤ`.** -/
theorem linearIndependent_points5077 : LinearIndependent ℤ points5077 :=
  linearIndependent_of_forall_even points5077
    (two_nsmul_eq_zero_of_torsion_eq_bot torsion_curve5077a1_eq_bot)
    even_of_sum_zsmul_points5077_eq_zero

/-- **5077a1 has rank at least 3.** -/
theorem three_le_finrank_point_curve5077a1 :
    3 ≤ Module.finrank ℤ (curve5077a1.baseChange ℚ).toAffine.Point := by
  simpa using linearIndependent_points5077.fintype_card_le_finrank

/-! ### The curve 37a1 -/

private instance elliptic37_zmod_two :
    (curve37a1.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private instance elliptic37_zmod_three :
    (curve37a1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]
  decide

private theorem card_point_curve37a1_zmod (p : ℕ) [Fact p.Prime]
    [(curve37a1.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (curve37a1.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1)
      fun xy ↦ by rw [← algebraMap_int_eq]; exact equation_curve37a1_iff xy.1 xy.2),
    Nat.card_eq_fintype_card]

/-- 37a1 has 5 points over `𝔽₂`, including the point at infinity. -/
theorem card_point_curve37a1_zmod_two :
    Nat.card (curve37a1.map (Int.castRingHom (ZMod 2))).toAffine.Point = 5 := by
  rw [card_point_curve37a1_zmod]
  decide

/-- 37a1 has 7 points over `𝔽₃`, including the point at infinity. -/
theorem card_point_curve37a1_zmod_three :
    Nat.card (curve37a1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 7 := by
  rw [card_point_curve37a1_zmod]
  decide

/-- **The rational torsion of 37a1 is trivial.** -/
theorem torsion_curve37a1_eq_bot :
    AddCommGroup.torsion (curve37a1.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_coprime curve37a1 (p := 2) (q := 3) (by rw [Δ_curve37a1]; norm_num)
    (by rw [Δ_curve37a1]; norm_num) card_point_curve37a1_zmod_two card_point_curve37a1_zmod_three
    (by norm_num)

/-- 37a1 has rank at least 1 (TauCeti's `finrank_point_curve37a1_pos`). -/
theorem one_le_finrank_point_curve37a1 :
    1 ≤ Module.finrank ℤ (curve37a1.baseChange ℚ).toAffine.Point :=
  finrank_point_curve37a1_pos

end TauTrack.Descent
