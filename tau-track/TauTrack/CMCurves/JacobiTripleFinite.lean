module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Jacobi's triple product, the finite form

For an element `x` of a commutative ring and `M ≥ 0`, let

`Q_M(z) = ∏_{k < M} (1 + x^{2k+1}·z)(z + x^{2k+1})`,

a polynomial in `z` of degree `2M`. It is `z^M` times the truncated triple product
`∏_{k < M} (1 + x^{2k+1}z)(1 + x^{2k+1}/z)`.

* `Q_comp`: the functional equation
  `Q_{M+1}(x²z)·(z + x^{2M+1}) = x^{2M+1}·(1 + x^{2M+3}z)·Q_{M+1}(z)`.
* `coeff_rec`: the recursion it gives on the coefficients `b_j` of `Q_{M+1}`.
* `coeff_Q_top`: `b_{2M} = x^{M²}` for `Q_M`.
* `coeff_closed`: **the closed form.** In a domain with `x ≠ 0`, for `j + i = 2(M + 1)`,
  `b_j·∏_{k < i}(1 − x^{2(k+1)}) = x^{(j − M − 1)²}·∏_{k < i}(1 − x^{2(j+1+k)})`.

As `M → ∞` with `m = j − M − 1` fixed this says `b_j·∏_{k ≥ 1}(1 − x^{2k}) → x^{m²}`: Jacobi's triple
product `∏(1 − x^{2k})(1 + x^{2k−1}z)(1 + x^{2k−1}/z) = Σ_m x^{m²}z^m`. TauCeti has the analytic
identity, `TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow` (`Analysis/SpecialFunctions/JacobiTripleProduct.lean`,
`‖q‖ < 1` in a complete normed field); this file is a finite, formal version over any commutative ring,
used for coefficient identities in `ℤ⟦X⟧` at level 32 (CS-C4-32 in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open Polynomial Finset

namespace TauTrack.CMCurves.Triple

variable {R : Type*} [CommRing R] (x : R)

/-- `Q_M(z) = ∏_{k < M} (1 + x^{2k+1}z)(z + x^{2k+1})`. -/
noncomputable def Q (M : ℕ) : R[X] :=
  ∏ k ∈ range M, ((1 + C (x ^ (2 * k + 1)) * X) * (X + C (x ^ (2 * k + 1))))

theorem Q_zero : Q x 0 = 1 := by simp [Q]

theorem Q_succ (M : ℕ) :
    Q x (M + 1) = Q x M * ((1 + C (x ^ (2 * M + 1)) * X) * (X + C (x ^ (2 * M + 1)))) :=
  prod_range_succ _ _

/-- One factor, expanded. -/
theorem factor_eq (c : R) :
    (1 + C c * X) * (X + C c) = C c * X ^ 2 + C (1 + c ^ 2) * X + C c := by
  simp only [map_add, map_one, map_pow]
  ring

theorem natDegree_Q_le (M : ℕ) : (Q x M).natDegree ≤ 2 * M := by
  induction M with
  | zero => simp [Q_zero]
  | succ M ih =>
    rw [Q_succ, factor_eq]
    calc _ ≤ (Q x M).natDegree + (C (x ^ (2 * M + 1)) * X ^ 2 + C (1 + (x ^ (2 * M + 1)) ^ 2) * X
            + C (x ^ (2 * M + 1))).natDegree := natDegree_mul_le
      _ ≤ 2 * M + 2 := Nat.add_le_add ih (natDegree_quadratic_le)
      _ = 2 * (M + 1) := by ring

/-- **The top coefficient**: `b_{2M} = x^{M²}`. -/
theorem coeff_Q_top (M : ℕ) : (Q x M).coeff (2 * M) = x ^ (M ^ 2) := by
  induction M with
  | zero => simp [Q_zero]
  | succ M ih =>
    rw [Q_succ, factor_eq, show 2 * (M + 1) = 2 * M + 2 by ring,
      coeff_mul_add_eq_of_natDegree_le (natDegree_Q_le x M) natDegree_quadratic_le, ih]
    have : (C (x ^ (2 * M + 1)) * X ^ 2 + C (1 + (x ^ (2 * M + 1)) ^ 2) * X
        + C (x ^ (2 * M + 1))).coeff 2 = x ^ (2 * M + 1) := by
      rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [this, ← pow_add]
    congr 1
    ring

/-- **The functional equation.** -/
theorem Q_comp (M : ℕ) :
    (Q x (M + 1)).comp (C (x ^ 2) * X) * (X + C (x ^ (2 * M + 1))) =
      C (x ^ (2 * M + 1)) * (1 + C (x ^ (2 * M + 3)) * X) * Q x (M + 1) := by
  induction M with
  | zero =>
    simp only [Q, range_one, prod_singleton, mul_zero, zero_add, pow_one, mul_comp, add_comp,
      one_comp, C_comp, X_comp, map_pow]
    ring
  | succ M ih =>
    rw [Q_succ x (M + 1), mul_comp]
    simp only [mul_comp, add_comp, one_comp, C_comp, X_comp, map_pow, pow_comp] at ih ⊢
    linear_combination ((1 + C x ^ (2 * (M + 1) + 3) * X) * C x ^ 2 *
      (X + C x ^ (2 * (M + 1) + 1))) * ih

/-- **The recursion on the coefficients** `b_j` of `Q_{M+1}`. -/
theorem coeff_rec (M j : ℕ) :
    x ^ (2 * j) * (Q x (M + 1)).coeff j +
        x ^ (2 * M + 1) * (x ^ (2 * j + 2) * (Q x (M + 1)).coeff (j + 1)) =
      x ^ (2 * M + 1) * ((Q x (M + 1)).coeff (j + 1) + x ^ (2 * M + 3) * (Q x (M + 1)).coeff j) := by
  have hr : C (x ^ (2 * M + 1)) * (1 + C (x ^ (2 * M + 3)) * X) * Q x (M + 1) =
      C (x ^ (2 * M + 1)) * Q x (M + 1) +
        C (x ^ (2 * M + 1) * x ^ (2 * M + 3)) * (Q x (M + 1) * X) := by
    simp only [map_mul]
    ring
  have h := congrArg (fun p : R[X] ↦ p.coeff (j + 1)) ((Q_comp x M).trans hr)
  simp only [mul_add, coeff_add, coeff_mul_X, coeff_mul_C, comp_C_mul_X_coeff,
    coeff_C_mul] at h
  linear_combination h

variable [IsDomain R]

/-- **The closed form of the coefficients.** For `j + i = 2(M + 1)`:
`b_j·∏_{k < i}(1 − x^{2(k+1)}) = x^{(j − M − 1)²}·∏_{k < i}(1 − x^{2(j+1+k)})`. -/
theorem coeff_closed (hx : x ≠ 0) (M : ℕ) : ∀ i j : ℕ, j + i = 2 * (M + 1) →
    (Q x (M + 1)).coeff j * ∏ k ∈ range i, (1 - x ^ (2 * (k + 1))) =
      x ^ (((j : ℤ) - (M + 1)).natAbs ^ 2) * ∏ k ∈ range i, (1 - x ^ (2 * (j + 1 + k))) := by
  intro i
  induction i with
  | zero =>
    intro j hj
    rw [add_zero] at hj
    subst hj
    rw [coeff_Q_top]
    simp only [range_zero, prod_empty, mul_one]
    congr 1
    have : ((2 * (M + 1) : ℕ) : ℤ) - (M + 1) = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  | succ i ih =>
    intro j hj
    have hrec := coeff_rec x M j
    have ih' := ih (j + 1) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero (2 * j) hx)
    rw [prod_range_succ, prod_range_succ' (fun k ↦ (1 - x ^ (2 * (j + 1 + k))))]
    -- exponents
    have he : 2 * M + 1 + ((((j + 1 : ℕ) : ℤ)) - (M + 1)).natAbs ^ 2 =
        2 * j + ((j : ℤ) - (M + 1)).natAbs ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      ring
    have hprod : ∀ k : ℕ, x ^ (2 * (j + 1 + (k + 1))) = x ^ (2 * (j + 1 + 1 + k)) := fun k ↦ by
      congr 1; ring
    simp only [hprod, add_zero]
    have h4 : x ^ (2 * M + 1) * x ^ (2 * M + 3) = x ^ (2 * j) * x ^ (2 * (i + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hx2 : x ^ (2 * j + 2) = x ^ (2 * (j + 1)) := by congr 1
    have key : x ^ (2 * j) * (Q x (M + 1)).coeff j * (1 - x ^ (2 * (i + 1))) =
        x ^ (2 * M + 1) * (Q x (M + 1)).coeff (j + 1) * (1 - x ^ (2 * (j + 1))) := by
      rw [hx2] at hrec
      linear_combination hrec + (Q x (M + 1)).coeff j * h4
    have hpow : x ^ (2 * j) * x ^ (((j : ℤ) - (M + 1)).natAbs ^ 2) =
        x ^ (2 * M + 1) * x ^ ((((j + 1 : ℕ) : ℤ)) - (M + 1)).natAbs ^ 2 := by
      rw [← pow_add, ← pow_add, he]
    push_cast at ih' hpow ⊢
    linear_combination (∏ k ∈ range i, (1 - x ^ (2 * (k + 1)))) * key +
      (x ^ (2 * M + 1) * (1 - x ^ (2 * (j + 1)))) * ih' +
      ((1 - x ^ (2 * (j + 1))) * ∏ k ∈ range i, (1 - x ^ (2 * (j + 1 + 1 + k)))) * hpow.symm

end TauTrack.CMCurves.Triple
