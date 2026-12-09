module

public import TauCeti.NumberTheory.MulChar.Orthogonality
public import TauCeti.NumberTheory.MulChar.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The points of `y² + y = x³` over a finite field, counted by cubic characters

The curve `y² + y = x³` (27a3; `ParityDescent/Rank27.lean` proves its rank is `0`) has the equation
`y(y + 1) = x³`. The number of cube roots of `c` in a finite field `F` is `1 + Σ χ(c)` over the
non-trivial characters with `χ³ = 1` (TauCeti's `card_pow_eq_eq_one_add_sum_filter_mulChar`), and
`Σ_y χ(y)χ(y + 1) = χ(−1)·J(χ, χ)`. So, over every finite field with `q` elements,

`#{(x, y) : y² + y = x³} = q + Σ_{χ³ = 1, χ ≠ 1} J(χ, χ)`.

* `card_cubic27`: the count above, with complex characters.
* `card_cubic27_of_not_dvd`: **if `3 ∤ q − 1` there are exactly `q` affine points** (no cubic character).
* `card_cubic27_of_orderOf`: **if `χ` has order `3`, the count is `q + J(χ, χ) + J(χ⁻¹, χ⁻¹)`**,
  and `J(χ⁻¹, χ⁻¹)` is the complex conjugate of `J(χ, χ)`.
* `curve27`, `frobeniusTrace_curve27`: for TauCeti's `frobeniusTrace` of the Weierstrass model,
  **`a_q = −Σ_{χ³ = 1, χ ≠ 1} J(χ, χ)`**; `a_q = 0` when `3 ∤ q − 1`.

No modular form enters. This is the curve–Hecke-character edge of the CM triangle at level 27
(S54 strand C, stage 3; the unpublished plan of S54).
-/

@[expose] public section

open Finset

namespace TauTrack.CMCurves

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- `Σ_y χ(y² + y) = χ(−1)·J(χ, χ)`. -/
theorem sum_mulChar_sq_add_self (χ : MulChar F ℂ) :
    ∑ y : F, χ (y ^ 2 + y) = χ (-1) * jacobiSum χ χ := by
  rw [jacobiSum, mul_sum, ← Equiv.sum_comp (Equiv.neg F) (fun x ↦ χ (-1) * (χ x * χ (1 - x)))]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Equiv.neg_apply, ← map_mul, ← map_mul]
  congr 1
  ring

/-- The number of solutions as a sum over `y` of the number of cube roots of `y² + y`. -/
theorem card_cubic27_eq_sum :
    #{p : F × F | p.2 ^ 2 + p.2 = p.1 ^ 3} = ∑ y : F, #{x : F | x ^ 3 = y ^ 2 + y} := by
  rw [card_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [card_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [eq_comm]

/-- **The affine count**: `#{(x, y) : y² + y = x³} = q + Σ_{χ³ = 1, χ ≠ 1} J(χ, χ)`. -/
theorem card_cubic27 [DecidableEq (MulChar F ℂ)] :
    (#{p : F × F | p.2 ^ 2 + p.2 = p.1 ^ 3} : ℂ) =
      Fintype.card F + ∑ χ : MulChar F ℂ with χ ^ 3 = 1 ∧ χ ≠ 1, jacobiSum χ χ := by
  have hroots : ∀ c : F, (#{x : F | x ^ 3 = c} : ℂ) =
      1 + ∑ χ : MulChar F ℂ with χ ^ 3 = 1 ∧ χ ≠ 1, χ c := by
    intro c
    rw [← TauCeti.card_pow_eq_eq_one_add_sum_filter_mulChar (by norm_num : (3 : ℕ) ≠ 0) c,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_cubic27_eq_sum, Nat.cast_sum]
  simp_rw [hroots]
  rw [sum_add_distrib, sum_comm]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  congr 1
  refine sum_congr rfl fun χ hχ ↦ ?_
  rw [sum_mulChar_sq_add_self,
    MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) (mem_filter.mp hχ).2.1, one_mul]

omit [DecidableEq F] in
/-- With `3 ∤ q − 1` there is no non-trivial character with `χ³ = 1`. -/
theorem eq_one_of_pow_three_eq_one (h : ¬ 3 ∣ Fintype.card F - 1) {χ : MulChar F ℂ}
    (hχ : χ ^ 3 = 1) : χ = 1 := by
  have h1 : orderOf χ ∣ 3 := orderOf_dvd_of_pow_eq_one hχ
  have h2 : orderOf χ ∣ Fintype.card F - 1 := χ.orderOf_dvd_card_sub_one
  rcases (Nat.dvd_prime Nat.prime_three).mp h1 with h3 | h3
  · exact orderOf_eq_one_iff.mp h3
  · exact absurd (h3 ▸ h2) h

/-- **Half of the primes**: if `3 ∤ q − 1` the curve has exactly `q` affine points. -/
theorem card_cubic27_of_not_dvd (h : ¬ 3 ∣ Fintype.card F - 1) :
    #{p : F × F | p.2 ^ 2 + p.2 = p.1 ^ 3} = Fintype.card F := by
  classical
  have h0 := card_cubic27 (F := F)
  rw [sum_eq_zero, add_zero] at h0
  · exact_mod_cast h0
  · intro χ hχ
    exact absurd (eq_one_of_pow_three_eq_one h (mem_filter.mp hχ).2.1) (mem_filter.mp hχ).2.2

omit [DecidableEq F] in
/-- The non-trivial characters with `χ³ = 1` are a character of order `3` and its inverse. -/
theorem filter_cubic_eq [DecidableEq (MulChar F ℂ)] {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    ({ψ : MulChar F ℂ | ψ ^ 3 = 1 ∧ ψ ≠ 1} : Finset (MulChar F ℂ)) = {χ, χ⁻¹} := by
  have h3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hne : χ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hχ; norm_num at hχ
  have hinv : χ ≠ χ⁻¹ := fun h ↦ by
    have h2 : χ ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel χ
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hχ] at this
    norm_num at this
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro ψ hψ
    rcases mem_insert.mp hψ with rfl | hψ
    · exact mem_filter.mpr ⟨mem_univ _, h3, hne⟩
    · rw [mem_singleton.mp hψ]
      exact mem_filter.mpr ⟨mem_univ _, by rw [inv_pow, h3, inv_one], inv_ne_one.mpr hne⟩
  · rw [card_pair hinv]
    exact MulChar.card_filter_pow_eq_one_and_ne_one_le (M := F) (R := ℂ)
      (by norm_num : (3 : ℕ) ≠ 0)

omit [DecidableEq F] in
/-- `J(χ⁻¹, χ⁻¹)` is the complex conjugate of `J(χ, χ)`. -/
theorem jacobiSum_inv_eq_conj (χ : MulChar F ℂ) :
    jacobiSum χ⁻¹ χ⁻¹ = (starRingEnd ℂ) (jacobiSum χ χ) := by
  simp only [jacobiSum, map_sum, map_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← MulChar.star_apply', ← MulChar.star_apply']
  rfl

/-- **The other half**: with a character `χ` of order `3`, the affine count is
`q + J(χ, χ) + conj J(χ, χ)`. -/
theorem card_cubic27_of_orderOf {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    (#{p : F × F | p.2 ^ 2 + p.2 = p.1 ^ 3} : ℂ) =
      Fintype.card F + (jacobiSum χ χ + (starRingEnd ℂ) (jacobiSum χ χ)) := by
  classical
  have hinv : χ ≠ χ⁻¹ := fun h ↦ by
    have h2 : χ ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel χ
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hχ] at this
    norm_num at this
  rw [card_cubic27, filter_cubic_eq hχ, sum_pair hinv, jacobiSum_inv_eq_conj]

/-! ### The Weierstrass model and its Frobenius trace -/

/-- The Weierstrass model `y² + y = x³` over any field. -/
def curve27 (F : Type*) [Field F] : WeierstrassCurve F := ⟨0, 0, 1, 0, 0⟩

omit [Fintype F] [DecidableEq F] in
theorem curve27_equation_iff (x y : F) :
    (curve27 F).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve27]

theorem pointCount_curve27 :
    (curve27 F).pointCount = #{p : F × F | p.2 ^ 2 + p.2 = p.1 ^ 3} + 1 := by
  rw [WeierstrassCurve.pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun p : F × F ↦ curve27_equation_iff p.1 p.2),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **The trace of Frobenius of `y² + y = x³`** is minus the sum of the cubic Jacobi sums. -/
theorem frobeniusTrace_curve27 [DecidableEq (MulChar F ℂ)] :
    ((curve27 F).frobeniusTrace : ℂ) =
      -∑ χ : MulChar F ℂ with χ ^ 3 = 1 ∧ χ ≠ 1, jacobiSum χ χ := by
  rw [WeierstrassCurve.frobeniusTrace_def, pointCount_curve27, Nat.card_eq_fintype_card]
  push_cast
  rw [card_cubic27]
  ring

/-- **`a_q = 0` when `3 ∤ q − 1`.** -/
theorem frobeniusTrace_curve27_of_not_dvd (h : ¬ 3 ∣ Fintype.card F - 1) :
    (curve27 F).frobeniusTrace = 0 := by
  rw [WeierstrassCurve.frobeniusTrace_def, pointCount_curve27, Nat.card_eq_fintype_card,
    card_cubic27_of_not_dvd h]
  push_cast
  ring

/-- **`a_q = −(J(χ, χ) + conj J(χ, χ))` for a character `χ` of order `3`.** -/
theorem frobeniusTrace_curve27_of_orderOf {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    ((curve27 F).frobeniusTrace : ℂ) = -(jacobiSum χ χ + (starRingEnd ℂ) (jacobiSum χ χ)) := by
  rw [WeierstrassCurve.frobeniusTrace_def, pointCount_curve27, Nat.card_eq_fintype_card]
  push_cast
  rw [card_cubic27_of_orderOf hχ]
  ring

end TauTrack.CMCurves
