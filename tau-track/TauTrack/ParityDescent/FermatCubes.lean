module

public import TauTrack.ParityDescent.Rank27
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant
public import Mathlib.NumberTheory.FLT.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The rational points of `y² + y = x³`, and Fermat's theorem for cubes

`ParityDescent/Rank27.lean` proves that `E : y² + y = x³` has rank 0 over `ℚ`, by the parity descent. So every
rational point is torsion, and the torsion is a finite search (Nagell–Lutz, TauCeti).

* `x_eq_zero_of_curve27a3`: **a rational solution of `y² + y = x³` has `x = 0`.**
* `rat_points_curve27a3`: the affine rational points are `(0, 0)` and `(0, −1)`.
* `card_point_curve27a3`: **`#E(ℚ) = 3`.**
* `fermatLastTheoremWith_rat_three_of_descent`, `fermatLastTheoremFor_three_of_descent`,
  `rat_sum_two_cubes_ne_1728_of_descent`:
  **`r³ + s³ = t³` has no solution in non-zero rationals.** If it had one, `y = r³/s³` and
  `x = rt/s²` would satisfy `y² + y = y(y + 1) = r³t³/s⁶ = x³` with `x ≠ 0`.

Fermat's theorem for exponent 3 (Euler) is in Mathlib as `fermatLastTheoremThree`, proved by
descent in `ℤ[ζ₃]`. The proof here does not use that file: it is a 2-descent on the curve, in
`ℚ(∛2)`. It is recorded as a second route to a known theorem.

S52 queue row 6b (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open WeierstrassCurve Affine Module

namespace TauTrack.ParityDescent

/-- The discriminant of `y² + y = x³` is `−27`. -/
theorem Δ_curve27a3 : curve27a3.Δ = -27 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- `y² + y = x³` is an elliptic curve over `ℚ`. -/
instance : (curve27a3.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve27a3]
  norm_num

/-- The rational points of the curve are the solutions of `y² + y = x³`. -/
theorem equation_curve27a3_iff (x y : ℚ) :
    (curve27a3.baseChange ℚ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_one]
  constructor <;> intro h <;> linear_combination h

/-- Every rational solution of `y² + y = x³` is a nonsingular point. -/
theorem nonsingular_curve27a3 {x y : ℚ} (h : y ^ 2 + y = x ^ 3) :
    (curve27a3.baseChange ℚ).toAffine.Nonsingular x y :=
  equation_iff_nonsingular.1 ((equation_curve27a3_iff x y).2 h)

private theorem negY_curve27a3 (x y : ℚ) :
    (curve27a3.baseChange ℚ).toAffine.negY x y = -y - 1 := by
  simp [negY, WeierstrassCurve.baseChange]

/-! ### The torsion search -/

/-- The integral search: an integral point with `ψ₂ = 0` or `ψ₂² ∣ 4Δ = −108` has `x = 0`.
`(2y + 1)² ∣ 108` leaves `y ∈ {0, −1, 1, −2}`; then `x³ = 0` or `x³ = 2`. -/
private theorem x_eq_zero_of_sq_dvd {x₀ y₀ : ℤ} (heq : y₀ ^ 2 + y₀ = x₀ ^ 3)
    (hd : 2 * y₀ + 1 = 0 ∨ (2 * y₀ + 1) ^ 2 ∣ 4 * -27) : x₀ = 0 := by
  rcases hd with hd | hd
  · omega
  have hle : (2 * y₀ + 1) ^ 2 ≤ 108 := Int.le_of_dvd (by norm_num) (dvd_neg.2 hd)
  have hy₁ : -6 ≤ y₀ := by nlinarith
  have hy₂ : y₀ ≤ 5 := by nlinarith
  have hy : y₀ = 0 ∨ y₀ = -1 ∨ y₀ = 1 ∨ y₀ = -2 := by
    interval_cases y₀ <;> first | omega | norm_num at hd
  have h02 : x₀ ^ 3 = 0 ∨ x₀ ^ 3 = 2 := by
    rcases hy with rfl | rfl | rfl | rfl
    · left; linarith
    · left; linarith
    · right; linarith
    · right; linarith
  rcases h02 with h | h
  · exact pow_eq_zero_iff (by norm_num) |>.mp h
  · exfalso
    have h1 : x₀ ≤ 2 := Int.le_of_dvd (by norm_num) ⟨x₀ ^ 2, by linarith⟩
    have h2 : -x₀ ≤ 2 := Int.le_of_dvd (by norm_num) ⟨-x₀ ^ 2, by linarith⟩
    have h3 : -2 ≤ x₀ := by linarith
    interval_cases x₀ <;> norm_num at h

/-- The order-two search: `u³ + 16 = 0` has no integral solution. -/
private theorem not_cubic_eq_zero (u : ℤ) : u ^ 3 + 16 ≠ 0 := by
  intro h
  have hu : u ^ 2 ≤ 16 := Int.le_of_dvd (by norm_num) ⟨-u, by linear_combination h⟩
  have h₁ : -4 ≤ u := by nlinarith
  have h₂ : u ≤ 4 := by nlinarith
  interval_cases u <;> omega

/-- Nagell–Lutz for `y² + y = x³`: a rational affine torsion point has `x = 0`. -/
private theorem x_eq_zero_of_isOfFinAddOrder {x y : ℚ}
    (h : (curve27a3.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Point.some x y h)) : x = 0 := by
  have heq := (equation_curve27a3_iff x y).1 h.1
  rcases isInteger_or_order_two_of_torsion_rat h htor with
    ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ | ⟨h2, ⟨u, hu⟩, -⟩
  · have hd := evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat h htor rfl rfl
    rw [ψ₂, evalEval_polynomialY, Δ_curve27a3] at hd
    simp only [algebraMap_int_eq, eq_intCast] at heq ⊢
    exact_mod_cast x_eq_zero_of_sq_dvd (by exact_mod_cast heq) (by simpa using hd)
  · have h0 : Point.some x y h + Point.some x y h = 0 := by
      rw [← two_nsmul, ← h2, addOrderOf_nsmul_eq_zero]
    rw [add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, negY_curve27a3] at h0
    simp only [algebraMap_int_eq, eq_intCast] at hu
    obtain rfl : y = -1 / 2 := by linarith [h0.2]
    obtain rfl : x = u / 4 := by linarith
    refine absurd ?_ (not_cubic_eq_zero u)
    exact_mod_cast (by push_cast; linear_combination -64 * heq :
      ((u ^ 3 + 16 : ℤ) : ℚ) = 0)

/-! ### Every rational point is torsion -/

/-- **Every rational point of `y² + y = x³` has finite order**: the rank is 0. -/
theorem isOfFinAddOrder_point_curve27a3 (P : (curve27a3.baseChange ℚ).toAffine.Point) :
    IsOfFinAddOrder P := by
  have hfg : AddGroup.FG (curve27a3.baseChange ℚ).toAffine.Point :=
    fg_point_of_numberField (W := (curve27a3.baseChange ℚ).toAffine)
  have : Module.Finite ℤ (curve27a3.baseChange ℚ).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ (curve27a3.baseChange ℚ).toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve27a3
  exact (isAddTorsion_iff_isTorsion_int.mpr htors) P

/-- **A rational solution of `y² + y = x³` has `x = 0`.** -/
theorem x_eq_zero_of_curve27a3 {x y : ℚ} (h : y ^ 2 + y = x ^ 3) : x = 0 :=
  x_eq_zero_of_isOfFinAddOrder (nonsingular_curve27a3 h) (isOfFinAddOrder_point_curve27a3 _)

/-- **The affine rational points are `(0, 0)` and `(0, −1)`.** -/
theorem rat_points_curve27a3 {x y : ℚ} (h : y ^ 2 + y = x ^ 3) : x = 0 ∧ (y = 0 ∨ y = -1) := by
  have hx := x_eq_zero_of_curve27a3 h
  refine ⟨hx, ?_⟩
  rw [hx] at h
  have hy : y * (y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hy with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- **`E(ℚ)` has exactly three elements**: infinity, `(0, 0)` and `(0, −1)`. -/
theorem card_point_curve27a3 : Nat.card (curve27a3.baseChange ℚ).toAffine.Point = 3 := by
  let P0 : (curve27a3.baseChange ℚ).toAffine.Point :=
    .some 0 0 (nonsingular_curve27a3 (by norm_num))
  let P1 : (curve27a3.baseChange ℚ).toAffine.Point :=
    .some 0 (-1) (nonsingular_curve27a3 (by norm_num))
  let f : Fin 3 → (curve27a3.baseChange ℚ).toAffine.Point := ![0, P0, P1]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; simp [f, P0, P1])
    · intro Q
      rcases Q with _ | ⟨x, y, h⟩
      · exact ⟨0, rfl⟩
      · obtain ⟨rfl, rfl | rfl⟩ := rat_points_curve27a3 ((equation_curve27a3_iff x y).1 h.1)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Fermat's theorem for cubes -/

/-- **A sum of two non-zero rational cubes is not a cube**, from the descent on `y² + y = x³`:
a solution `r³ + s³ = t³` gives the point `(rt/s², r³/s³)` with `x ≠ 0`. -/
theorem fermatLastTheoremWith_rat_three_of_descent : FermatLastTheoremWith ℚ 3 := by
  intro r s t hr hs ht h
  have e : (r ^ 3 / s ^ 3) ^ 2 + r ^ 3 / s ^ 3 - (r * t / s ^ 2) ^ 3 =
      r ^ 3 * (r ^ 3 + s ^ 3 - t ^ 3) / s ^ 6 := by
    field_simp
  have key : (r ^ 3 / s ^ 3) ^ 2 + r ^ 3 / s ^ 3 = (r * t / s ^ 2) ^ 3 := by
    rw [← sub_eq_zero, e, h, sub_self, mul_zero, zero_div]
  exact div_ne_zero (mul_ne_zero hr ht) (pow_ne_zero 2 hs) (x_eq_zero_of_curve27a3 key)

/-- **Fermat's Last Theorem for exponent 3, from the descent on `y² + y = x³`.** -/
theorem fermatLastTheoremFor_three_of_descent : FermatLastTheoremFor 3 :=
  fermatLastTheoremFor_iff_rat.mpr fermatLastTheoremWith_rat_three_of_descent

/-- **`1728 = 12³` is not a sum of two non-zero rational cubes**, by the same route. -/
theorem rat_sum_two_cubes_ne_1728_of_descent {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ 3 + y ^ 3 ≠ 1728 := by
  have h := fermatLastTheoremWith_rat_three_of_descent x y 12 hx hy (by norm_num)
  norm_num at h
  exact h

end TauTrack.ParityDescent
