module

public import TauTrack.CMCurves.Eta32Series

/-!
# The coefficients of `η(4z)⁶`

`eta16Series = q·P(q⁴)⁶`, the `q`-expansion of the eta power `η(4z)⁶` (weight 3, level 16; the CM
form of the Hecke character `ψ²` of `ℚ(i)`, `HeckeCharacters/GaussianPsi.lean`). It is `q·(P(q⁴)³)²`, the
square of Jacobi's identity with `x = q²` (`CMCurves/JacobiTripleSpecial.lean`). So

**`c(N + 1) = Σ (−1)^{j+j'}·(j − M')(j' − M')`** over `j, j' ≤ 2M'` with
`2((j − M')(j − M' + 1) + (j' − M')(j' − M' + 1)) = N`

(`coeff_eta16Series`). With `A = 2(j − M') + 1`, `B = 2(j' − M') + 1` the condition is
`A² + B² = 2(N + 1)`.

S54 strand C, stage 6 (the Hodge rung on the eta side).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves

open Triple

/-- The integer power series `q∏(1 − q^{4n})⁶`, the `q`-expansion of `η(4z)⁶`. -/
noncomputable def eta16Series : ℤ⟦X⟧ :=
  X * (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 6

/-- `x = X²`. -/
noncomputable abbrev x2 : ℤ⟦X⟧ := X ^ 2

theorem x2_ne_zero : x2 ≠ 0 := pow_ne_zero 2 X_ne_zero

theorem E_x2 (n : ℕ) : E x2 n = ∏ k ∈ range n, (1 - X ^ (4 * (k + 1)) : ℤ⟦X⟧) := by
  unfold E x2
  refine prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul]
  congr 2
  ring

/-- `P(X⁴) ≡ E(n) (mod X^{n+1})` for `x = X²`. -/
theorem e4_trunc' (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ expand 4 (by norm_num) (pentagonalSeries ℤ) - E x2 n := by
  rw [E_x2]
  exact expand_pent_trunc 4 (by norm_num) n

/-- The theta side of Jacobi's identity for `x = X²`, truncated. -/
noncomputable def jacobiSum2 (M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1),
    (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ (2 * obDist M j))

theorem term_dvd2 (M j e : ℕ)
    (he : M + 1 ≤ 2 * e + 4 * (min j (2 * (M + 1) - j) + 1)) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣ x2 ^ e * U x2 M j - X ^ (2 * e) := by
  obtain ⟨c, hc⟩ := dvd_U_sub_one x2 M j
  have : x2 ^ e * U x2 M j - X ^ (2 * e) =
      X ^ (2 * e + 4 * (min j (2 * (M + 1) - j) + 1)) * c := by
    have h1 : x2 ^ e = X ^ (2 * e) := by unfold x2; rw [← pow_mul]
    have h2 : x2 ^ (2 * (min j (2 * (M + 1) - j) + 1)) =
        X ^ (4 * (min j (2 * (M + 1) - j) + 1)) := by
      unfold x2; rw [← pow_mul]; congr 1; ring
    rw [h2] at hc
    rw [h1, pow_add]
    linear_combination (X ^ (2 * e) : ℤ⟦X⟧) * hc
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ he) _

theorem jacobi_cong2 (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (-1) ^ (M + 1) * (E x2 (2 * (M + 1)) * E x2 (M + 1) * E x2 M) - jacobiSum2 M := by
  rw [jacobi_finite x2 x2_ne_zero M, jacobiSum2, ← sum_sub_distrib]
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← mul_sub, ← mul_sub]
  refine Dvd.dvd.mul_left (Dvd.dvd.mul_left (term_dvd2 M j _ ?_) _) _
  have h1 := natAbs_le_of_le hj'
  have h2 := obDist_ge M j
  nlinarith [sq_nonneg ((((j : ℤ) - (M + 1)).natAbs : ℤ) - 2),
    Nat.zero_le ((j : ℤ) - (M + 1)).natAbs]

/-- **`P(X⁴)⁶` is the square of the theta sum**, modulo `X^{M+1}`. -/
theorem eta16_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 6 - jacobiSum2 M * jacobiSum2 M := by
  set I : Ideal ℤ⟦X⟧ := Ideal.span {(X : ℤ⟦X⟧) ^ (M + 1)} with hI
  set π := Ideal.Quotient.mk I with hπ
  have key : ∀ {a b : ℤ⟦X⟧} {n : ℕ}, M + 1 ≤ n → (X : ℤ⟦X⟧) ^ n ∣ a - b → π a = π b := by
    intro a b n hn h
    rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hn).trans h
  set e4 := expand 4 (by norm_num) (pentagonalSeries ℤ) with he4
  have ha : π e4 = π (E x2 (2 * (M + 1))) := key (by omega) (e4_trunc' (2 * (M + 1)))
  have hb : π e4 = π (E x2 (M + 1)) := key (by omega) (e4_trunc' (M + 1))
  have hc : π e4 = π (E x2 M) := key (by omega) (e4_trunc' M)
  have hJ : π ((-1) ^ (M + 1) * (E x2 (2 * (M + 1)) * E x2 (M + 1) * E x2 M)) =
      π (jacobiSum2 M) := key le_rfl (jacobi_cong2 M)
  have goal : π (e4 ^ 6) = π (jacobiSum2 M * jacobiSum2 M) := by
    rw [map_mul, ← hJ]
    simp only [map_mul, map_pow, map_neg, map_one, ← ha, ← hb, ← hc]
    have h1 : ((-1 : ℤ⟦X⟧ ⧸ I) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow, show ((-1 : ℤ⟦X⟧ ⧸ I) * -1) = 1 by ring, one_pow]
    linear_combination (-(π e4 ^ 6)) * h1
  rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at goal
  exact goal

theorem term_eq2 (M j j' : ℕ) :
    ((((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ (2 * obDist M j))) *
        ((((j' : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j' * X ^ (2 * obDist M j'))) =
      C ((-1) ^ (j + j') * (((j : ℤ) - (M + 1)) * ((j' : ℤ) - (M + 1)))) *
        X ^ (2 * (obDist M j + obDist M j')) := by
  have hc : ∀ v : ℤ, ((v : ℤ) : ℤ⟦X⟧) = C v := fun v ↦ (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  rw [hc, hc, map_mul, map_mul, map_pow, map_neg, map_one, mul_add, pow_add X,
    pow_add (-1 : ℤ⟦X⟧) j j']
  ring

/-- **The coefficients of `η(4z)⁶`.** For `N ≤ M`, with `M' = M + 1`:
`c(N + 1) = Σ_{j, j' ≤ 2M'} [2((j−M')(j−M'+1) + (j'−M')(j'−M'+1)) = N]·(−1)^{j+j'}(j − M')(j' − M')`. -/
theorem coeff_eta16Series (M N : ℕ) (hN : N ≤ M) :
    coeff (N + 1) eta16Series =
      ∑ j ∈ range (2 * (M + 1) + 1), ∑ j' ∈ range (2 * (M + 1) + 1),
        if N = 2 * (obDist M j + obDist M j') then
          (-1) ^ (j + j') * (((j : ℤ) - (M + 1)) * ((j' : ℤ) - (M + 1)))
        else 0 := by
  rw [eta16Series, coeff_succ_X_mul]
  have h1 := (X_pow_dvd_iff.mp (eta16_cong M)) N (Nat.lt_succ_of_le hN)
  rw [map_sub, sub_eq_zero] at h1
  have hprod : jacobiSum2 M * jacobiSum2 M =
      ∑ j ∈ range (2 * (M + 1) + 1), ∑ j' ∈ range (2 * (M + 1) + 1),
        C ((-1) ^ (j + j') * (((j : ℤ) - (M + 1)) * ((j' : ℤ) - (M + 1)))) *
          X ^ (2 * (obDist M j + obDist M j')) := by
    rw [jacobiSum2, sum_mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ ?_
    rw [← term_eq2]
  rw [h1, hprod, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun j' _ ↦ ?_
  rw [coeff_C_mul_X_pow]

end TauTrack.CMCurves
