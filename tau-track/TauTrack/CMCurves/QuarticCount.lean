module

public import TauTrack.CMCurves.CubicCount
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The points of `y² = x³ − x` over a finite field, counted by quartic characters

The curve `y² = x³ − x` (32a2, the curve `E_i` of this library, `j = 1728`). Let `F` be a finite field
with a character `χ` of order `4` (so `q ≡ 1 (mod 4)`). The number of square roots of `c` is
`1 + χ²(c)`, and `χ²(x) = χ(x²)`, so the count becomes a sum over `t = x²`:

`#{(x, y) : y² = x³ − x} = q + J(χ, χ²) + conj J(χ, χ²)`.

* `card_sq_eq`: `#{u : u² = c} = 1 + χ²(c)`.
* `card_quartic32`: the count above.
* `jacobiSum_sq_eq`: **`J(χ, χ²) = χ(−1)·J(χ, χ)`**, by the substitution `t = (1 + u)/2`.
* `curve32`, `frobeniusTrace_curve32_of_orderOf`: **`a_q = −(J + J̄)`, `J = χ(−1)J(χ, χ)`**.

For `q ≡ 3 (mod 4)` TauCeti has `a_q = 0` (`frobeniusTrace_eq_zero_of_b₂_eq_zero_of_b₆_eq_zero`).

S54 strand C, stage 3 at level 32 (the unpublished plan of S54).
-/

@[expose] public section

open Finset

namespace TauTrack.CMCurves

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- `J(χ⁻¹, ψ⁻¹)` is the complex conjugate of `J(χ, ψ)`. -/
theorem jacobiSum_inv_inv_eq_conj (χ ψ : MulChar F ℂ) :
    jacobiSum χ⁻¹ ψ⁻¹ = (starRingEnd ℂ) (jacobiSum χ ψ) := by
  simp only [jacobiSum, map_sum, map_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← MulChar.star_apply', ← MulChar.star_apply']
  rfl

omit [Fintype F] [DecidableEq F] in
theorem sq_ne_one_of_orderOf_four {χ : MulChar F ℂ} (hχ : orderOf χ = 4) : χ ^ 2 ≠ 1 := fun h ↦ by
  have := orderOf_dvd_of_pow_eq_one h
  rw [hχ] at this
  norm_num at this

omit [Fintype F] [DecidableEq F] in
theorem pow_four_of_orderOf_four {χ : MulChar F ℂ} (hχ : orderOf χ = 4) : χ ^ 4 = 1 :=
  hχ ▸ pow_orderOf_eq_one χ

/-- **Square roots**: `#{u : u² = c} = 1 + χ²(c)` for a character `χ` of order `4`. -/
theorem card_sq_eq {χ : MulChar F ℂ} (hχ : orderOf χ = 4) (c : F) :
    (#{u : F | u ^ 2 = c} : ℂ) = 1 + (χ ^ 2) c := by
  classical
  have h2 : (χ ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact pow_four_of_orderOf_four hχ
  have hfilter : ({ψ : MulChar F ℂ | ψ ^ 2 = 1 ∧ ψ ≠ 1} : Finset (MulChar F ℂ)) = {χ ^ 2} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro ψ hψ
      rw [mem_singleton.mp hψ]
      exact mem_filter.mpr ⟨mem_univ _, h2, sq_ne_one_of_orderOf_four hχ⟩
    · rw [card_singleton]
      exact MulChar.card_filter_pow_eq_one_and_ne_one_le (M := F) (R := ℂ)
        (by norm_num : (2 : ℕ) ≠ 0)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    TauCeti.card_pow_eq_eq_one_add_sum_filter_mulChar (by norm_num : (2 : ℕ) ≠ 0) c, hfilter,
    sum_singleton]

/-- A sum over `x` of a function of `x²` is a sum over `t` weighted by `1 + χ²(t)`. -/
theorem sum_comp_sq {χ : MulChar F ℂ} (hχ : orderOf χ = 4) (g : F → ℂ) :
    ∑ x : F, g (x ^ 2) = ∑ t : F, (1 + (χ ^ 2) t) * g t := by
  rw [← Finset.sum_fiberwise' univ (fun x : F ↦ x ^ 2) g]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_const, nsmul_eq_mul, card_sq_eq hχ]

omit [Fintype F] [DecidableEq F] in
theorem sq_apply_neg_one {χ : MulChar F ℂ} : (χ ^ 2) (-1) = 1 := by
  rw [MulChar.pow_apply' χ (by norm_num), ← map_pow]
  simp

omit [Fintype F] [DecidableEq F] in
theorem sq_apply_sub_comm {χ : MulChar F ℂ} (a b : F) : (χ ^ 2) (a - b) = (χ ^ 2) (b - a) := by
  rw [← neg_sub b a, neg_eq_neg_one_mul, map_mul, sq_apply_neg_one, one_mul]

theorem card_quartic32_eq_sum :
    #{p : F × F | p.2 ^ 2 = p.1 ^ 3 - p.1} = ∑ x : F, #{y : F | y ^ 2 = x ^ 3 - x} := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [card_filter]

/-- **The affine count**: `#{(x, y) : y² = x³ − x} = q + J(χ, χ²) + conj J(χ, χ²)`. -/
theorem card_quartic32 {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    (#{p : F × F | p.2 ^ 2 = p.1 ^ 3 - p.1} : ℂ) =
      Fintype.card F + (jacobiSum χ (χ ^ 2) + (starRingEnd ℂ) (jacobiSum χ (χ ^ 2))) := by
  have h4 := pow_four_of_orderOf_four hχ
  have e3 : χ⁻¹ = χ ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h4)).symm
  have e2 : (χ ^ 2)⁻¹ = χ ^ 2 :=
    (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h4)).symm
  rw [card_quartic32_eq_sum, Nat.cast_sum]
  simp_rw [card_sq_eq hχ]
  rw [sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  congr 1
  -- `χ²(x³ − x) = G(x²)` with `G(t) = χ(t)·χ²(t − 1)`
  have hG : ∀ x : F, (χ ^ 2) (x ^ 3 - x) = χ (x ^ 2) * (χ ^ 2) (x ^ 2 - 1) := by
    intro x
    rw [show x ^ 3 - x = x * (x ^ 2 - 1) by ring, map_mul, MulChar.pow_apply' χ (by norm_num) x,
      map_pow]
  simp_rw [hG]
  rw [sum_comp_sq hχ (fun t ↦ χ t * (χ ^ 2) (t - 1)), ← jacobiSum_inv_inv_eq_conj, e3, e2,
    jacobiSum, jacobiSum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sq_apply_sub_comm t 1, pow_succ χ 2, MulChar.mul_apply]
  ring

/-- **`J(χ, χ²) = χ(−1)·J(χ, χ)`** for a character of order `4`. -/
theorem jacobiSum_sq_eq {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    jacobiSum χ (χ ^ 2) = χ (-1) * jacobiSum χ χ := by
  have h4 := pow_four_of_orderOf_four hχ
  have hχ1 : χ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hχ; norm_num at hχ
  have hq : 4 ∣ Fintype.card F - 1 := hχ ▸ χ.orderOf_dvd_card_sub_one
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  -- `2 ≠ 0`
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hsq : (χ ^ 2) = 1 := by
      -- in characteristic 2 every element is a square root of its square: `−1 = 1`
      have hneg : (-1 : F) = 1 := by linear_combination -h
      exfalso
      have hc := FiniteField.even_card_of_char_two (F := F) (by
        exact CharP.ringChar_of_prime_eq_zero Nat.prime_two h)
      obtain ⟨k, hk⟩ := hq
      omega
    exact sq_ne_one_of_orderOf_four hχ hsq
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  -- `−4` is a fourth power
  have hm4 : χ (-4) = 1 := by
    have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
    obtain ⟨j, hj⟩ := hsq
    have hj2 : j ^ 2 = -1 := by rw [pow_two]; exact hj.symm
    have h1j : (1 + j) ^ 4 = -4 := by
      linear_combination (j ^ 2 + 4 * j + 5) * hj2
    have hne : 1 + j ≠ 0 := by
      intro h0
      rw [h0] at h1j
      apply h2
      have : (4 : F) = 0 := by linear_combination h1j
      have h22 : (2 : F) * 2 = 0 := by linear_combination this
      exact (mul_self_eq_zero.mp h22)
    rw [← h1j, map_pow, ← MulChar.pow_apply' χ (by norm_num), h4]
    exact MulChar.one_apply (IsUnit.mk0 _ hne)
  have h4inv : χ (4⁻¹ : F) = χ (-1) := by
    have hneg1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have : χ (4⁻¹ : F) * χ (-4) = χ (-1) := by
      rw [← map_mul]; congr 1; field_simp
    rw [hm4, mul_one] at this
    exact this
  -- the substitution `t = (1 + u)/2`
  let e : F ≃ F :=
    { toFun := fun u ↦ (1 + u) / 2
      invFun := fun t ↦ 2 * t - 1
      left_inv := fun u ↦ by field_simp; ring
      right_inv := fun t ↦ by field_simp; ring }
  have hJ : jacobiSum χ χ = χ (4⁻¹ : F) * ∑ u : F, χ (1 - u ^ 2) := by
    rw [jacobiSum, ← Equiv.sum_comp e, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← map_mul, ← map_mul]
    congr 1
    show (1 + u) / 2 * (1 - (1 + u) / 2) = 4⁻¹ * (1 - u ^ 2)
    field_simp
    ring
  have hsum : ∑ u : F, χ (1 - u ^ 2) = jacobiSum χ (χ ^ 2) := by
    rw [sum_comp_sq hχ (fun t ↦ χ (1 - t)), jacobiSum_comm, jacobiSum]
    have h0 : ∑ t : F, χ (1 - t) = 0 := by
      have h := Equiv.sum_comp (Equiv.subLeft (1 : F)) (fun t ↦ χ t)
      simp only [Equiv.subLeft_apply] at h
      rw [h]
      exact MulChar.sum_eq_zero_of_ne_one hχ1
    simp_rw [add_mul, one_mul]
    rw [sum_add_distrib, h0, zero_add]
  rw [hJ, hsum, h4inv, ← mul_assoc]
  have hneg1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  rw [hneg1, one_mul]

/-! ### The Weierstrass model and its Frobenius trace -/

/-- The Weierstrass model `y² = x³ − x` over any field. -/
def curve32 (F : Type*) [Field F] : WeierstrassCurve F := ⟨0, 0, 0, -1, 0⟩

omit [Fintype F] [DecidableEq F] in
theorem curve32_equation_iff (x y : F) :
    (curve32 F).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve32, sub_eq_add_neg]

theorem pointCount_curve32 :
    (curve32 F).pointCount = #{p : F × F | p.2 ^ 2 = p.1 ^ 3 - p.1} + 1 := by
  rw [WeierstrassCurve.pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun p : F × F ↦ curve32_equation_iff p.1 p.2),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **The trace of Frobenius of `y² = x³ − x`**: `a_q = −(J + J̄)` with `J = χ(−1)·J(χ, χ)` for a
character `χ` of order `4`. -/
theorem frobeniusTrace_curve32_of_orderOf {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    ((curve32 F).frobeniusTrace : ℂ) =
      -(χ (-1) * jacobiSum χ χ + (starRingEnd ℂ) (χ (-1) * jacobiSum χ χ)) := by
  rw [WeierstrassCurve.frobeniusTrace_def, pointCount_curve32, Nat.card_eq_fintype_card]
  push_cast
  rw [card_quartic32 hχ, jacobiSum_sq_eq hχ]
  ring

end TauTrack.CMCurves
