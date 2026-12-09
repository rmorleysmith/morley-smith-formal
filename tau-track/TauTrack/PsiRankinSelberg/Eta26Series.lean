module

public import TauTrack.CMCurves.Eta16Series

/-!
# The coefficients of `η(2z)³η(6z)³`

S69 stage 1(c), part C (`docs/S69-RANKIN-SELBERG-P.md`). `eta26Series = q·P(q²)³·P(q⁶)³`, with
`P(x) = ∏(1 − xⁿ)` (Mathlib's `pentagonalSeries`), is the `q`-expansion of the eta quotient
`η(2z)³η(6z)³ ∈ S₃(Γ₀(12), χ₋₃)`. Jacobi's identity `P(x²)³ = Σ_m m(−1)^m x^{m(m+1)}`
(`CMCurves/JacobiTripleSpecial.lean`, used with `x = q` and `x = q³`) gives

**`c(N + 1) = Σ (−1)^{j+j'}·(j − M')(j' − M')`** over `j, j' ≤ 2M'` with
`(j − M')(j − M' + 1) + 3(j' − M')(j' − M' + 1) = N`   (`coeff_eta26Series`, `N ≤ M`, `M' = M + 1`).

With `x = 2(j − M') + 1`, `y = 2(j' − M') + 1` the condition is `x² + 3y² = 4(N + 1)`: the
coefficients are a sum over the lattice points `(x + y√−3)/2` of `ℤ[ω]` of norm `N + 1` with `x`,
`y` odd. This is the same route as S54's `Eta16Series` (`η(4z)⁶`), with Jacobi's identity at two
different scales.
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.PsiRankinSelberg

open TauTrack.CMCurves TauTrack.CMCurves.Triple

/-- The integer power series `q∏(1 − q^{2n})³(1 − q^{6n})³`, the `q`-expansion of
`η(2z)³η(6z)³`. -/
noncomputable def eta26Series : ℤ⟦X⟧ :=
  X * ((expand 2 (by norm_num) (pentagonalSeries ℤ)) ^ 3 *
    (expand 6 (by norm_num) (pentagonalSeries ℤ)) ^ 3)

/-- `x = X^d`. -/
noncomputable abbrev xd (d : ℕ) : ℤ⟦X⟧ := X ^ d

theorem xd_ne_zero (d : ℕ) : xd d ≠ 0 := pow_ne_zero d X_ne_zero

theorem E_xd (d n : ℕ) : E (xd d) n = ∏ k ∈ range n, (1 - X ^ (2 * d * (k + 1)) : ℤ⟦X⟧) := by
  unfold E xd
  refine prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul]
  congr 2
  ring

/-- `P(X^{2d}) ≡ E(n) (mod X^{n+1})` for `x = X^d`. -/
theorem e_trunc_d (d : ℕ) (hd : d ≠ 0) (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ expand (2 * d) (by omega) (pentagonalSeries ℤ) - E (xd d) n := by
  rw [E_xd]
  exact expand_pent_trunc (2 * d) (by omega) n

/-- The theta side of Jacobi's identity for `x = X^d`, truncated. -/
noncomputable def jacobiSumD (d M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1),
    (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ (d * obDist M j))

theorem term_dvd_d (d M j e : ℕ)
    (he : M + 1 ≤ d * e + 2 * d * (min j (2 * (M + 1) - j) + 1)) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣ xd d ^ e * U (xd d) M j - X ^ (d * e) := by
  obtain ⟨c, hc⟩ := dvd_U_sub_one (xd d) M j
  have : xd d ^ e * U (xd d) M j - X ^ (d * e) =
      X ^ (d * e + 2 * d * (min j (2 * (M + 1) - j) + 1)) * c := by
    have h1 : xd d ^ e = X ^ (d * e) := by unfold xd; rw [← pow_mul]
    have h2 : xd d ^ (2 * (min j (2 * (M + 1) - j) + 1)) =
        X ^ (2 * d * (min j (2 * (M + 1) - j) + 1)) := by
      unfold xd; rw [← pow_mul]; congr 1; ring
    rw [h2] at hc
    rw [h1, pow_add]
    linear_combination (X ^ (d * e) : ℤ⟦X⟧) * hc
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ he) _

theorem jacobi_cong_d (d : ℕ) (hd : d ≠ 0) (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (-1) ^ (M + 1) * (E (xd d) (2 * (M + 1)) * E (xd d) (M + 1) * E (xd d) M) -
        jacobiSumD d M := by
  rw [jacobi_finite (xd d) (xd_ne_zero d) M, jacobiSumD, ← sum_sub_distrib]
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← mul_sub, ← mul_sub]
  refine Dvd.dvd.mul_left (Dvd.dvd.mul_left (term_dvd_d d M j _ ?_) _) _
  have h1 := natAbs_le_of_le hj'
  have h2 := obDist_ge M j
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have key : M + 1 ≤ obDist M j + 2 * (min j (2 * (M + 1) - j) + 1) := by
    nlinarith [sq_nonneg ((((j : ℤ) - (M + 1)).natAbs : ℤ) - 2),
      Nat.zero_le ((j : ℤ) - (M + 1)).natAbs]
  calc M + 1 ≤ obDist M j + 2 * (min j (2 * (M + 1) - j) + 1) := key
    _ ≤ d * obDist M j + 2 * d * (min j (2 * (M + 1) - j) + 1) := by
      have := Nat.mul_le_mul_right (obDist M j + 2 * (min j (2 * (M + 1) - j) + 1)) hd1
      nlinarith

/-- **`P(q²)³P(q⁶)³` is the product of two theta sums**, modulo `X^{M+1}`. -/
theorem eta26_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (expand 2 (by norm_num) (pentagonalSeries ℤ)) ^ 3 *
          (expand 6 (by norm_num) (pentagonalSeries ℤ)) ^ 3 -
        jacobiSumD 1 M * jacobiSumD 3 M := by
  set I : Ideal ℤ⟦X⟧ := Ideal.span {(X : ℤ⟦X⟧) ^ (M + 1)} with hI
  set π := Ideal.Quotient.mk I with hπ
  have key : ∀ {a b : ℤ⟦X⟧} {n : ℕ}, M + 1 ≤ n → (X : ℤ⟦X⟧) ^ n ∣ a - b → π a = π b := by
    intro a b n hn h
    rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hn).trans h
  set e2 := expand 2 (by norm_num) (pentagonalSeries ℤ) with he2
  set e6 := expand 6 (by norm_num) (pentagonalSeries ℤ) with he6
  have t1 : ∀ n, (X : ℤ⟦X⟧) ^ (n + 1) ∣ e2 - E (xd 1) n := fun n ↦ e_trunc_d 1 one_ne_zero n
  have t3 : ∀ n, (X : ℤ⟦X⟧) ^ (n + 1) ∣ e6 - E (xd 3) n := fun n ↦ e_trunc_d 3 (by norm_num) n
  have ha : π e2 = π (E (xd 1) (2 * (M + 1))) := key (by omega) (t1 _)
  have hb : π e2 = π (E (xd 1) (M + 1)) := key (by omega) (t1 _)
  have hc : π e2 = π (E (xd 1) M) := key (by omega) (t1 _)
  have ha' : π e6 = π (E (xd 3) (2 * (M + 1))) := key (by omega) (t3 _)
  have hb' : π e6 = π (E (xd 3) (M + 1)) := key (by omega) (t3 _)
  have hc' : π e6 = π (E (xd 3) M) := key (by omega) (t3 _)
  have hJ1 : π ((-1) ^ (M + 1) * (E (xd 1) (2 * (M + 1)) * E (xd 1) (M + 1) * E (xd 1) M)) =
      π (jacobiSumD 1 M) := key le_rfl (jacobi_cong_d 1 one_ne_zero M)
  have hJ3 : π ((-1) ^ (M + 1) * (E (xd 3) (2 * (M + 1)) * E (xd 3) (M + 1) * E (xd 3) M)) =
      π (jacobiSumD 3 M) := key le_rfl (jacobi_cong_d 3 (by norm_num) M)
  have goal : π (e2 ^ 3 * e6 ^ 3) = π (jacobiSumD 1 M * jacobiSumD 3 M) := by
    rw [show π (jacobiSumD 1 M * jacobiSumD 3 M) = π (jacobiSumD 1 M) * π (jacobiSumD 3 M) from
      map_mul _ _ _, ← hJ1, ← hJ3]
    simp only [map_mul, map_pow, map_neg, map_one, ← ha, ← hb, ← hc, ← ha', ← hb', ← hc']
    have h1 : ((-1 : ℤ⟦X⟧ ⧸ I) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow, show ((-1 : ℤ⟦X⟧ ⧸ I) * -1) = 1 by ring, one_pow]
    linear_combination (-(π e2 ^ 3 * π e6 ^ 3)) * h1
  rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at goal
  exact goal

theorem term_eq26 (M j j' : ℕ) :
    ((((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ (1 * obDist M j))) *
        ((((j' : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j' * X ^ (3 * obDist M j'))) =
      C ((-1) ^ (j + j') * (((j : ℤ) - (M + 1)) * ((j' : ℤ) - (M + 1)))) *
        X ^ (obDist M j + 3 * obDist M j') := by
  have hc : ∀ v : ℤ, ((v : ℤ) : ℤ⟦X⟧) = C v := fun v ↦ (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  rw [hc, hc, map_mul, map_mul, map_pow, map_neg, map_one, one_mul, pow_add X,
    pow_add (-1 : ℤ⟦X⟧) j j']
  ring

/-- **The coefficients of `η(2z)³η(6z)³`.** For `N ≤ M`, with `M' = M + 1`:
`c(N + 1) = Σ_{j, j' ≤ 2M'} [(j−M')(j−M'+1) + 3(j'−M')(j'−M'+1) = N]·(−1)^{j+j'}(j − M')(j' − M')`. -/
theorem coeff_eta26Series (M N : ℕ) (hN : N ≤ M) :
    coeff (N + 1) eta26Series =
      ∑ j ∈ range (2 * (M + 1) + 1), ∑ j' ∈ range (2 * (M + 1) + 1),
        if N = obDist M j + 3 * obDist M j' then
          (-1) ^ (j + j') * (((j : ℤ) - (M + 1)) * ((j' : ℤ) - (M + 1)))
        else 0 := by
  rw [eta26Series, coeff_succ_X_mul]
  have h1 := (X_pow_dvd_iff.mp (eta26_cong M)) N (Nat.lt_succ_of_le hN)
  rw [map_sub, sub_eq_zero] at h1
  have hprod : jacobiSumD 1 M * jacobiSumD 3 M =
      ∑ j ∈ range (2 * (M + 1) + 1), ∑ j' ∈ range (2 * (M + 1) + 1),
        C ((-1) ^ (j + j') * (((j : ℤ) - (M + 1)) * ((j' : ℤ) - (M + 1)))) *
          X ^ (obDist M j + 3 * obDist M j') := by
    rw [jacobiSumD, jacobiSumD, sum_mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ ?_
    rw [← term_eq26]
  rw [h1, hprod, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun j' _ ↦ ?_
  rw [coeff_C_mul_X_pow]

end TauTrack.PsiRankinSelberg
