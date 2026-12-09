module

public import TauTrack.CMCurves.JacobiTripleFinite
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The finite forms of Gauss's and Jacobi's identities

From the closed form of the coefficients of `Q_{M'}(z) = ∏_{k < M'} (1 + x^{2k+1}z)(z + x^{2k+1})`
(`CMCurves/JacobiTripleFinite.lean`), with `M' = M + 1`,

`E n = ∏_{k < n} (1 − x^{2(k+1)})`,   `O n = ∏_{k < n} (1 − x^{2k+1})`,

and correction factors `U_j` with `x^{2(min(j, 2M'−j)+1)} ∣ U_j − 1`:

* `coeff_mul_E`: `b_j·E(2M') = x^{(j−M')²}·U_j`.
* `gauss_finite` (the value at `z = −1`): **`E(2M')·O(M')² = Σ_j (−1)^{j+M'}·x^{(j−M')²}·U_j`**.
* `jacobi_finite` (the derivative at the root `z = −x`):
  **`(−1)^{M'}·E(2M')·E(M')·E(M) = Σ_j (j − M')·(−1)^j·x^{(j−M')(j−M'+1)}·U_j`**.

As `M → ∞` these become `∏(1 − x^{2k})(1 − x^{2k−1})² = Σ_m (−1)^m x^{m²}` (Gauss) and
`∏(1 − x^{2k})³ = Σ_m m(−1)^m x^{m²+m}` (Jacobi; pairing `m` with `−m − 1` gives
`Σ_{m ≥ 0} (−1)^m (2m + 1) x^{m(m+1)}`).

S54 strand C, stage 4 at level 32 (CS-C4-32 in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open Polynomial Finset

namespace TauTrack.CMCurves.Triple

variable {R : Type*} [CommRing R] (x : R)

/-- `E n = ∏_{k < n} (1 − x^{2(k+1)})`. -/
def E (n : ℕ) : R := ∏ k ∈ range n, (1 - x ^ (2 * (k + 1)))

/-- `O n = ∏_{k < n} (1 − x^{2k+1})`. -/
def O (n : ℕ) : R := ∏ k ∈ range n, (1 - x ^ (2 * k + 1))

/-- The correction factor of the coefficient `b_j` of `Q_{M+1}`. -/
def U (M j : ℕ) : R :=
  (∏ k ∈ range (2 * (M + 1) - j), (1 - x ^ (2 * (j + 1 + k)))) *
    ∏ k ∈ Ico (2 * (M + 1) - j) (2 * (M + 1)), (1 - x ^ (2 * (k + 1)))

/-- `(j − M')²` as a natural number. -/
def sqDist (M j : ℕ) : ℕ := ((j : ℤ) - (M + 1)).natAbs ^ 2

/-- `(j − M')(j − M' + 1)` as a natural number. -/
def obDist (M j : ℕ) : ℕ := (((j : ℤ) - (M + 1)) * ((j : ℤ) - (M + 1) + 1)).natAbs

theorem add_sqDist (M j : ℕ) : j + sqDist M j = (M + 1) + obDist M j := by
  unfold sqDist obDist
  zify
  have h0 : (0 : ℤ) ≤ ((j : ℤ) - (M + 1)) * ((j : ℤ) - (M + 1) + 1) := by
    rcases le_or_gt 0 ((j : ℤ) - (M + 1)) with h | h <;> nlinarith
  rw [sq_abs, abs_of_nonneg h0]
  ring

theorem dvd_prod_sub_one {ι : Type*} (s : Finset ι) (f : ι → R) (d : R)
    (h : ∀ k ∈ s, d ∣ f k - 1) : d ∣ ∏ k ∈ s, f k - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := h a (mem_insert_self a s)
    have h2 := ih fun k hk ↦ h k (mem_insert_of_mem hk)
    have : f a * ∏ k ∈ s, f k - 1 = f a * (∏ k ∈ s, f k - 1) + (f a - 1) := by ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_left h2 _) h1

/-- The correction factors are `1` up to a high power of `x`. -/
theorem dvd_U_sub_one (M j : ℕ) :
    x ^ (2 * (min j (2 * (M + 1) - j) + 1)) ∣ U x M j - 1 := by
  unfold U
  have h1 := dvd_prod_sub_one (range (2 * (M + 1) - j)) (fun k ↦ 1 - x ^ (2 * (j + 1 + k)))
    (x ^ (2 * (min j (2 * (M + 1) - j) + 1))) (fun k _ ↦ by
      have : (1 - x ^ (2 * (j + 1 + k))) - 1 = -x ^ (2 * (j + 1 + k)) := by ring
      rw [this]
      exact (dvd_neg).mpr (pow_dvd_pow x (by omega)))
  have h2 := dvd_prod_sub_one (Ico (2 * (M + 1) - j) (2 * (M + 1))) (fun k ↦ 1 - x ^ (2 * (k + 1)))
    (x ^ (2 * (min j (2 * (M + 1) - j) + 1))) (fun k hk ↦ by
      have : (1 - x ^ (2 * (k + 1))) - 1 = -x ^ (2 * (k + 1)) := by ring
      rw [this]
      have := (mem_Ico.mp hk).1
      exact (dvd_neg).mpr (pow_dvd_pow x (by omega)))
  set A := ∏ k ∈ range (2 * (M + 1) - j), (1 - x ^ (2 * (j + 1 + k)))
  set B := ∏ k ∈ Ico (2 * (M + 1) - j) (2 * (M + 1)), (1 - x ^ (2 * (k + 1)))
  have : A * B - 1 = A * (B - 1) + (A - 1) := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left h2 _) h1

/-- The evaluation of a polynomial as a sum over a range. -/
theorem eval_eq_sum_coeff (p : R[X]) (z : R) {n : ℕ} (hn : p.natDegree < n) :
    p.eval z = ∑ i ∈ range n, p.coeff i * z ^ i :=
  eval_eq_sum_range' hn z

/-- `z·p′(z) = Σ_i i·b_i·z^i`. -/
theorem mul_eval_derivative (p : R[X]) (z : R) {n : ℕ} (hn : p.natDegree < n) :
    z * (derivative p).eval z = ∑ i ∈ range n, (i : R) * p.coeff i * z ^ i := by
  rw [derivative_apply, Polynomial.sum_over_range' _ (by simp) n hn, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | i
  · simp
  · simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel, pow_succ]
    ring

theorem natDegree_Q_lt (M : ℕ) : (Q x (M + 1)).natDegree < 2 * (M + 1) + 1 :=
  Nat.lt_succ_of_le (natDegree_Q_le x (M + 1))

/-- The value at `z = −1`. -/
theorem eval_Q_neg_one (M : ℕ) : (Q x M).eval (-1) = (-1) ^ M * O x M ^ 2 := by
  unfold Q O
  rw [eval_prod]
  have : ∀ k ∈ range M, eval (-1) ((1 + C (x ^ (2 * k + 1)) * X) * (X + C (x ^ (2 * k + 1)))) =
      (-1) * (1 - x ^ (2 * k + 1)) ^ 2 := by
    intro k _
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_X]
    ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range, prod_pow]

/-- The factorisation `Q_{M+1}(z) = (z + x)·R(z)`. -/
theorem Q_succ_eq (M : ℕ) :
    Q x (M + 1) = (X + C x) * ((1 + C x * X) *
      ∏ k ∈ range M, ((1 + C (x ^ (2 * k + 3)) * X) * (X + C (x ^ (2 * k + 3))))) := by
  unfold Q
  rw [prod_range_succ']
  simp only [mul_zero, zero_add, pow_one]
  have : ∀ k : ℕ, 2 * (k + 1) + 1 = 2 * k + 3 := fun k ↦ by ring
  simp only [this]
  ring

theorem E_succ' (M : ℕ) : E x (M + 1) = (1 - x ^ 2) * ∏ k ∈ range M, (1 - x ^ (2 * (k + 2))) := by
  unfold E
  rw [prod_range_succ']
  simp only [zero_add, mul_one]
  ring

/-- `−x` is a root. -/
theorem eval_Q_neg_x (M : ℕ) : (Q x (M + 1)).eval (-x) = 0 := by
  rw [Q_succ_eq]
  simp

/-- The derivative at the root `−x`. -/
theorem eval_derivative_Q (M : ℕ) :
    (derivative (Q x (M + 1))).eval (-x) = (-x) ^ M * E x (M + 1) * E x M := by
  rw [Q_succ_eq, derivative_mul]
  simp only [eval_add, eval_mul, derivative_add, derivative_X, derivative_C, add_zero, eval_one,
    one_mul, eval_X, eval_C, neg_add_cancel, zero_mul, eval_prod]
  have : ∀ k ∈ range M, (1 + x ^ (2 * k + 3) * -x) * (-x + x ^ (2 * k + 3)) =
      (-x) * ((1 - x ^ (2 * (k + 2))) * (1 - x ^ (2 * (k + 1)))) := by
    intro k _
    ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range, prod_mul_distrib, E_succ', E]
  ring

variable [IsDomain R]

/-- `b_j·E(2M') = x^{(j−M')²}·U_j`. -/
theorem coeff_mul_E (hx : x ≠ 0) (M j : ℕ) (hj : j ≤ 2 * (M + 1)) :
    (Q x (M + 1)).coeff j * E x (2 * (M + 1)) = x ^ sqDist M j * U x M j := by
  have h := coeff_closed x hx M (2 * (M + 1) - j) j (by omega)
  unfold E U sqDist
  rw [← prod_range_mul_prod_Ico _ (by omega : 2 * (M + 1) - j ≤ 2 * (M + 1)), ← mul_assoc, h]
  ring

/-- **Gauss's identity, finite form.** -/
theorem gauss_finite (hx : x ≠ 0) (M : ℕ) :
    E x (2 * (M + 1)) * O x (M + 1) ^ 2 =
      ∑ j ∈ range (2 * (M + 1) + 1), (-1) ^ (j + (M + 1)) * (x ^ sqDist M j * U x M j) := by
  have h := eval_eq_sum_coeff (Q x (M + 1)) (-1) (natDegree_Q_lt x M)
  rw [eval_Q_neg_one] at h
  have h2 : E x (2 * (M + 1)) * O x (M + 1) ^ 2 =
      (-1) ^ (M + 1) * (E x (2 * (M + 1)) * ((-1) ^ (M + 1) * O x (M + 1) ^ 2)) := by
    have : ((-1 : R) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(E x (2 * (M + 1)) * O x (M + 1) ^ 2)) * this
  rw [h2, h, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [pow_add, ← coeff_mul_E x hx M j hj']
  ring

/-- **Jacobi's identity, finite form.** -/
theorem jacobi_finite (hx : x ≠ 0) (M : ℕ) :
    (-1) ^ (M + 1) * (E x (2 * (M + 1)) * E x (M + 1) * E x M) =
      ∑ j ∈ range (2 * (M + 1) + 1),
        (((j : ℤ) - (M + 1) : ℤ) : R) * ((-1) ^ j * (x ^ obDist M j * U x M j)) := by
  have h0 := eval_eq_sum_coeff (Q x (M + 1)) (-x) (natDegree_Q_lt x M)
  rw [eval_Q_neg_x] at h0
  have h1 := mul_eval_derivative (Q x (M + 1)) (-x) (natDegree_Q_lt x M)
  rw [eval_derivative_Q] at h1
  apply mul_left_cancel₀ (pow_ne_zero (M + 1) hx)
  have hsum : ∑ j ∈ range (2 * (M + 1) + 1),
      (((j : ℤ) - (M + 1) : ℤ) : R) * ((Q x (M + 1)).coeff j * (-x) ^ j) =
      -x * ((-x) ^ M * E x (M + 1) * E x M) := by
    rw [h1]
    have : ∑ j ∈ range (2 * (M + 1) + 1), ((M + 1 : ℕ) : R) * ((Q x (M + 1)).coeff j * (-x) ^ j)
        = 0 := by rw [← mul_sum, ← h0, mul_zero]
    rw [← sub_zero (∑ i ∈ range (2 * (M + 1) + 1), (i : R) * (Q x (M + 1)).coeff i * (-x) ^ i),
      ← this, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hE : x ^ (M + 1) * ((-1) ^ (M + 1) * (E x (2 * (M + 1)) * E x (M + 1) * E x M)) =
      E x (2 * (M + 1)) * (-x * ((-x) ^ M * E x (M + 1) * E x M)) := by
    rw [neg_pow x M, pow_succ, pow_succ]
    ring
  rw [hE, ← hsum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hc := coeff_mul_E x hx M j hj'
  have hp : (-x) ^ j * x ^ sqDist M j = (-1) ^ j * (x ^ (M + 1) * x ^ obDist M j) := by
    rw [neg_pow x j, mul_assoc, ← pow_add, ← pow_add, add_sqDist]
  linear_combination ((((j : ℤ) - (M + 1) : ℤ) : R) * (-x) ^ j) * hc +
    ((((j : ℤ) - (M + 1) : ℤ) : R) * U x M j) * hp

end TauTrack.CMCurves.Triple
