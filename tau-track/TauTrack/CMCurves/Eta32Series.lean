module

public import TauTrack.CMCurves.JacobiTripleSpecial
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The coefficients of `η(4z)²η(8z)²`

`eta32Series = q·P(q⁴)²·P(q⁸)²` with `P(x) = ∏(1 − xⁿ)` (Mathlib's `pentagonalSeries`), the
`q`-expansion of the eta quotient `η(4z)²η(8z)²` of level 32. With `x = q⁴`,

`P(q⁴)²·P(q⁸)² = [∏(1 − x^{2k})(1 − x^{2k−1})²]·[∏(1 − x^{2k})³]`,

the product of the two sides of Gauss's and Jacobi's identities (`CMCurves/JacobiTripleSpecial.lean`). So

**`c(N + 1) = Σ (−1)^{j+j'}·(j' − M')`** over `j, j' ≤ 2M'` with `4((j − M')² + (j' − M')(j' − M' + 1)) = N`

(`coeff_eta32Series`, for any `M' = M + 1 > N`). With `m = j − M'`, `m' = j' − M'` this is

`c(n) = Σ_{4m² + (2m'+1)² = n} (−1)^{m+m'}·m'`,

a sum over the points of the lattice `ℤ[i]` of norm `n`: Hecke's theta series.

S54 strand C, stage 4 at level 32 (CS-C4-32 in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves

open Triple

/-- The integer power series `q∏(1 − q^{4n})²(1 − q^{8n})²`, the `q`-expansion of `η(4z)²η(8z)²`. -/
noncomputable def eta32Series : ℤ⟦X⟧ :=
  X * (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 2 *
    (expand 8 (by norm_num) (pentagonalSeries ℤ)) ^ 2

theorem prod_trunc_dvd (N N' : ℕ) (h : N ≤ N') :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣
      ∏ k ∈ range N', (1 - X ^ (k + 1) : ℤ⟦X⟧) - ∏ k ∈ range N, (1 - X ^ (k + 1) : ℤ⟦X⟧) := by
  induction N', h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_range_succ]
    have : (∏ k ∈ range n, (1 - X ^ (k + 1) : ℤ⟦X⟧)) * (1 - X ^ (n + 1)) -
        ∏ k ∈ range N, (1 - X ^ (k + 1) : ℤ⟦X⟧) =
        (∏ k ∈ range n, (1 - X ^ (k + 1) : ℤ⟦X⟧) - ∏ k ∈ range N, (1 - X ^ (k + 1) : ℤ⟦X⟧)) -
          X ^ (n + 1) * ∏ k ∈ range n, (1 - X ^ (k + 1) : ℤ⟦X⟧) := by ring
    rw [this]
    exact dvd_sub ih (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)

/-- `P ≡ ∏_{k < N}(1 − X^{k+1}) (mod X^{N+1})`. -/
theorem pent_trunc (N : ℕ) :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣ pentagonalSeries ℤ - ∏ k ∈ range N, (1 - X ^ (k + 1) : ℤ⟦X⟧) := by
  rw [X_pow_dvd_iff]
  intro m hm
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  set N' := max N (s₀.sup id + 1) with hN'
  have hsub : s₀ ≤ range N' := by
    intro a ha
    rw [mem_range]
    have : a ≤ s₀.sup id := Finset.le_sup (f := id) ha
    omega
  have h1 := hs₀ (range N') hsub
  have h2 := (X_pow_dvd_iff.mp (prod_trunc_dvd N N' (le_max_left _ _))) m hm
  rw [map_sub] at h2 ⊢
  rw [← h1]
  exact h2

/-- `P(X^d) ≡ ∏_{k < N}(1 − X^{d(k+1)}) (mod X^{N+1})`. -/
theorem expand_pent_trunc (d : ℕ) (hd : d ≠ 0) (N : ℕ) :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣
      expand d hd (pentagonalSeries ℤ) - ∏ k ∈ range N, (1 - X ^ (d * (k + 1)) : ℤ⟦X⟧) := by
  obtain ⟨c, hc⟩ := pent_trunc N
  have h := congrArg (expand d hd) hc
  simp only [map_sub, map_prod, map_one, map_pow, map_mul, expand_X, ← pow_mul] at h
  rw [h]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd))) _

theorem prod_range_two_mul (g : ℕ → ℤ⟦X⟧) (n : ℕ) :
    ∏ k ∈ range (2 * n), g k = ∏ k ∈ range n, (g (2 * k) * g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      prod_range_succ]
    ring

/-- `x = X⁴`. -/
noncomputable abbrev x4 : ℤ⟦X⟧ := X ^ 4

theorem x4_ne_zero : x4 ≠ 0 := pow_ne_zero 4 X_ne_zero

theorem E_x4 (n : ℕ) : E x4 n = ∏ k ∈ range n, (1 - X ^ (8 * (k + 1)) : ℤ⟦X⟧) := by
  unfold E x4
  refine prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul]
  congr 2
  ring

theorem E_mul_O_x4 (n : ℕ) :
    E x4 n * O x4 n = ∏ k ∈ range (2 * n), (1 - X ^ (4 * (k + 1)) : ℤ⟦X⟧) := by
  rw [prod_range_two_mul, mul_comm, O, E, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  unfold x4
  rw [← pow_mul, ← pow_mul]
  congr 3

/-- `P(X⁸) ≡ E(n) (mod X^{n+1})`. -/
theorem e8_trunc (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ expand 8 (by norm_num) (pentagonalSeries ℤ) - E x4 n := by
  rw [E_x4]
  exact expand_pent_trunc 8 (by norm_num) n

/-- `P(X⁴) ≡ E(n)·O(n) (mod X^{2n+1})`. -/
theorem e4_trunc (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (2 * n + 1) ∣
      expand 4 (by norm_num) (pentagonalSeries ℤ) - E x4 n * O x4 n := by
  rw [E_mul_O_x4]
  exact expand_pent_trunc 4 (by norm_num) (2 * n)

/-- The theta side of Gauss's identity, truncated. -/
noncomputable def gaussSum (M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1), (-1) ^ (j + (M + 1)) * X ^ (4 * sqDist M j)

/-- The theta side of Jacobi's identity, truncated. -/
noncomputable def jacobiSum' (M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1),
    (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ (4 * obDist M j))

theorem natAbs_le_of_le {M j : ℕ} (hj : j ≤ 2 * (M + 1)) :
    ((j : ℤ) - (M + 1)).natAbs + min j (2 * (M + 1) - j) = M + 1 := by
  omega

/-- A term with its correction factor is the bare term modulo `X^{M+1}`. -/
theorem term_dvd (M j e : ℕ)
    (he : M + 1 ≤ 4 * e + 8 * (min j (2 * (M + 1) - j) + 1)) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣ x4 ^ e * U x4 M j - X ^ (4 * e) := by
  obtain ⟨c, hc⟩ := dvd_U_sub_one x4 M j
  have : x4 ^ e * U x4 M j - X ^ (4 * e) =
      X ^ (4 * e + 8 * (min j (2 * (M + 1) - j) + 1)) * c := by
    have h1 : x4 ^ e = X ^ (4 * e) := by unfold x4; rw [← pow_mul]
    have h2 : x4 ^ (2 * (min j (2 * (M + 1) - j) + 1)) =
        X ^ (8 * (min j (2 * (M + 1) - j) + 1)) := by
      unfold x4; rw [← pow_mul]; congr 1; ring
    rw [h2] at hc
    rw [h1, pow_add]
    linear_combination (X ^ (4 * e) : ℤ⟦X⟧) * hc
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ he) _

theorem gauss_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣ E x4 (2 * (M + 1)) * O x4 (M + 1) ^ 2 - gaussSum M := by
  rw [gauss_finite x4 x4_ne_zero M, gaussSum, ← sum_sub_distrib]
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← mul_sub]
  refine Dvd.dvd.mul_left (term_dvd M j _ ?_) _
  have := natAbs_le_of_le hj'
  unfold sqDist
  nlinarith [sq_nonneg ((((j : ℤ) - (M + 1)).natAbs : ℤ) - 1),
    Nat.zero_le ((j : ℤ) - (M + 1)).natAbs]

theorem obDist_ge (M j : ℕ) :
    ((j : ℤ) - (M + 1)).natAbs ^ 2 ≤ obDist M j + ((j : ℤ) - (M + 1)).natAbs := by
  unfold obDist
  zify
  rw [sq_abs]
  have h0 : (0 : ℤ) ≤ ((j : ℤ) - (M + 1)) * ((j : ℤ) - (M + 1) + 1) := by
    rcases le_or_gt 0 ((j : ℤ) - (M + 1)) with h | h <;> nlinarith
  rw [abs_of_nonneg h0]
  nlinarith [neg_abs_le ((j : ℤ) - (M + 1))]

theorem jacobi_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (-1) ^ (M + 1) * (E x4 (2 * (M + 1)) * E x4 (M + 1) * E x4 M) - jacobiSum' M := by
  rw [jacobi_finite x4 x4_ne_zero M, jacobiSum', ← sum_sub_distrib]
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← mul_sub, ← mul_sub]
  refine Dvd.dvd.mul_left (Dvd.dvd.mul_left (term_dvd M j _ ?_) _) _
  have h1 := natAbs_le_of_le hj'
  have h2 := obDist_ge M j
  nlinarith [sq_nonneg ((((j : ℤ) - (M + 1)).natAbs : ℤ) - 2),
    Nat.zero_le ((j : ℤ) - (M + 1)).natAbs]

/-- **The product is the product of the two theta sums**, modulo `X^{M+1}`. -/
theorem eta32_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 2 *
          (expand 8 (by norm_num) (pentagonalSeries ℤ)) ^ 2 -
        (-1) ^ (M + 1) * gaussSum M * jacobiSum' M := by
  set I : Ideal ℤ⟦X⟧ := Ideal.span {(X : ℤ⟦X⟧) ^ (M + 1)} with hI
  set π := Ideal.Quotient.mk I with hπ
  have key : ∀ {a b : ℤ⟦X⟧} {n : ℕ}, M + 1 ≤ n → (X : ℤ⟦X⟧) ^ n ∣ a - b → π a = π b := by
    intro a b n hn h
    rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hn).trans h
  set e4 := expand 4 (by norm_num) (pentagonalSeries ℤ) with he4
  set e8 := expand 8 (by norm_num) (pentagonalSeries ℤ) with he8
  have h8a : π e8 = π (E x4 (2 * (M + 1))) := key (by omega) (e8_trunc (2 * (M + 1)))
  have h8b : π e8 = π (E x4 (M + 1)) := key (by omega) (e8_trunc (M + 1))
  have h8c : π e8 = π (E x4 M) := key (by omega) (e8_trunc M)
  have h4 : π e4 = π (E x4 (M + 1)) * π (O x4 (M + 1)) := by
    rw [← map_mul]; exact key (by omega) (e4_trunc (M + 1))
  have hG : π (E x4 (2 * (M + 1)) * O x4 (M + 1) ^ 2) = π (gaussSum M) :=
    key le_rfl (gauss_cong M)
  have hJ : π ((-1) ^ (M + 1) * (E x4 (2 * (M + 1)) * E x4 (M + 1) * E x4 M)) =
      π (jacobiSum' M) := key le_rfl (jacobi_cong M)
  have goal : π (e4 ^ 2 * e8 ^ 2) = π ((-1) ^ (M + 1) * gaussSum M * jacobiSum' M) := by
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [← hG, ← hJ]
    simp only [map_mul, map_pow, map_neg, map_one, h4, ← h8a, ← h8b, ← h8c]
    have h1 : ((-1 : ℤ⟦X⟧ ⧸ I) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow, show ((-1 : ℤ⟦X⟧ ⧸ I) * -1) = 1 by ring, one_pow]
    linear_combination (-(π e8 ^ 4 * π (O x4 (M + 1)) ^ 2)) * h1
  rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at goal
  exact goal

/-- One term of the product of the two theta sums, as a monomial. -/
theorem term_eq (M j j' : ℕ) :
    (-1 : ℤ⟦X⟧) ^ (M + 1) * ((-1) ^ (j + (M + 1)) * X ^ (4 * sqDist M j)) *
        ((((j' : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j' * X ^ (4 * obDist M j'))) =
      C ((-1) ^ (j + j') * ((j' : ℤ) - (M + 1))) * X ^ (4 * (sqDist M j + obDist M j')) := by
  have h1 : ((-1 : ℤ⟦X⟧) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hc : (((j' : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) = C ((j' : ℤ) - (M + 1)) :=
    (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  rw [hc, map_mul, map_pow, map_neg, map_one, mul_add, pow_add X, pow_add (-1 : ℤ⟦X⟧) j j',
    pow_add (-1 : ℤ⟦X⟧) j (M + 1)]
  linear_combination ((-1 : ℤ⟦X⟧) ^ j * X ^ (4 * sqDist M j) * C ((j' : ℤ) - (M + 1)) *
    ((-1) ^ j' * X ^ (4 * obDist M j'))) * h1

/-- **The coefficients of `η(4z)²η(8z)²`.** For `N ≤ M`, with `M' = M + 1`:
`c(N + 1) = Σ_{j, j' ≤ 2M'} [4((j − M')² + (j' − M')(j' − M' + 1)) = N]·(−1)^{j+j'}·(j' − M')`. -/
theorem coeff_eta32Series (M N : ℕ) (hN : N ≤ M) :
    coeff (N + 1) eta32Series =
      ∑ j ∈ range (2 * (M + 1) + 1), ∑ j' ∈ range (2 * (M + 1) + 1),
        if N = 4 * (sqDist M j + obDist M j') then (-1) ^ (j + j') * ((j' : ℤ) - (M + 1))
        else 0 := by
  have h0 : eta32Series = X * ((expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 2 *
      (expand 8 (by norm_num) (pentagonalSeries ℤ)) ^ 2) := by
    rw [eta32Series, mul_assoc]
  rw [h0, coeff_succ_X_mul]
  have h1 := (X_pow_dvd_iff.mp (eta32_cong M)) N (Nat.lt_succ_of_le hN)
  rw [map_sub, sub_eq_zero] at h1
  have hprod : (-1) ^ (M + 1) * gaussSum M * jacobiSum' M =
      ∑ j ∈ range (2 * (M + 1) + 1), ∑ j' ∈ range (2 * (M + 1) + 1),
        C ((-1) ^ (j + j') * ((j' : ℤ) - (M + 1))) * X ^ (4 * (sqDist M j + obDist M j')) := by
    rw [gaussSum, jacobiSum', mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j' _ ↦ ?_
    rw [← term_eq]
    ring
  rw [h1, hprod, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun j' _ ↦ ?_
  rw [coeff_C_mul_X_pow]

end TauTrack.CMCurves
