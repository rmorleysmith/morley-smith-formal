module

public import TauTrack.LatticeLadder.AtIEulerFactors
public import TauTrack.LatticeLadder.AtRhoMultiplicative
public import TauTrack.CauchyDirichlet.Bell
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The local factors of the rungs, and the rungs as formal Euler products

The rung results of `LatticeLadder/AtIEulerFactors.lean` (at `i`) and `LatticeLadder/AtRhoMultiplicative.lean` (at `ρ`) are
recursions at prime powers. The multiplicative sieve `bellSeries_mul_heckePoly_eq_one_iff`
(`CauchyDirichlet/Bell.lean`) turns each one into a closed local factor, and `eulerProduct_bellSeries` turns
the family of local factors into a formal Euler product.

At `i`, the `j`-th rung `c_j(n)` (`rungIFun j`, weight `k = j + 1`, character `χ₄^{j+1}`):

* `bellSeries_rungFun`: at **every** prime `p`,
  `∑_e c_j(pᵉ) Xᵉ = 1/(1 − c_j(p) X + χ₄(p)^{j+1} pʲ X²)`;
  the split, inert and ramified cases are the single formula `1 − a_p X + χ(p)p^{k−1}X²`.
* `rungFun_eq_eulerProduct`: `c_j = ∏_p (1 − c_j(p) p^{−s} + χ₄(p)^{j+1} p^{j−2s})^{−1}` as formal
  Dirichlet series.

At `ρ`, the `j`-th rung `r_j(n)/2` (`rhoFun j`, over `ℚ`; `χ₋₃(p) = (p/3)`):

* `bellSeries_rhoFun`, `rhoFun_eq_eulerProduct`: the same with `χ₋₃` in place of `χ₄`; the ramified
  prime is `3`.

This supplies the closed form of the local factor that `LatticeLadder/AtIEulerProduct.lean` left underived.
-/

@[expose] public section

open ArithmeticFunction PowerSeries ZMod

namespace TauTrack.LatticeLadder

/-! ## At `i` -/

/-- **The local factor of the rung at `i`, at every prime.** -/
theorem bellSeries_rungFun (j p : ℕ) [hp : Fact p.Prime] :
    TauTrack.bellSeries p (rungIFun j) *
      TauTrack.heckePoly (rungIFun j p) (χ₄ (p : ZMod 4) ^ (j + 1) * (p : ℤ) ^ j) = 1 := by
  refine TauTrack.bellSeries_mul_heckePoly_of_isMultiplicative (rungFun_isMultiplicative j)
    fun e => ?_
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · have h2 : ∀ e, rungIFun j (2 ^ (e + 1)) = 0 := rungFun_two_pow j
    have : χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [this, zero_pow (Nat.succ_ne_zero j), zero_mul, zero_mul, sub_zero,
      show (2 : ℕ) ^ (e + 2) = 2 ^ (e + 1 + 1) by ring, h2, h2]
    ring
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rcases h4 with h4 | h4
  · rw [χ₄_nat_one_mod_four h4, one_pow, one_mul]
    exact rungFun_split_pow p h4 j e
  · have hp1 : rungIFun j p = 0 := by
      simpa using rungFun_inert_odd h4 j 0
    rw [χ₄_nat_three_mod_four h4, hp1, zero_mul, zero_sub]
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 2 = 2 * (m + 1) by ring, show m + m = 2 * m by ring,
        rungFun_inert_even p h4, rungFun_inert_even p h4]
      rw [show (m + 1) * j = m * j + j by ring, pow_add, neg_pow (p : ℤ) j]
      ring
    · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, rungFun_inert_odd h4,
        rungFun_inert_odd h4]
      ring

/-- **The rung at `i` is the Euler product of its local factors**, as formal Dirichlet series. -/
theorem rungFun_eq_eulerProduct (j : ℕ) :
    rungIFun j = eulerProduct fun p : Nat.Primes => ofPowerSeries p
      (invOfUnit (TauTrack.heckePoly (rungIFun j p)
        (χ₄ ((p : ℕ) : ZMod 4) ^ (j + 1) * ((p : ℕ) : ℤ) ^ j)) 1) := by
  conv_lhs => rw [← TauTrack.eulerProduct_bellSeries (rungFun_isMultiplicative j)]
  congr 1
  funext p
  have := Fact.mk p.prop
  rw [TauTrack.bellSeries_eq_invOfUnit (bellSeries_rungFun j p)]

/-! ## At `ρ` -/

/-- The character `χ₋₃(n) = (n/3)` of `ℚ(√−3)`. -/
def chiNeg3 (n : ℕ) : ℚ := if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- The `j`-th rung at `ρ`, `n ↦ r_j(n)/2`, as an arithmetic function over `ℚ`. -/
noncomputable def rhoFun (j : ℕ) : ArithmeticFunction ℚ :=
  ⟨fun n => (rung j n : ℚ) / 2, by
    show (rung j 0 : ℚ) / 2 = 0
    rw [rung_of_mod_three j (N := 0) (by norm_num)]
    simp⟩

theorem rhoFun_apply (j n : ℕ) : rhoFun j n = (rung j n : ℚ) / 2 := rfl

theorem rhoFun_isMultiplicative (j : ℕ) : (rhoFun j).IsMultiplicative := by
  refine ⟨?_, fun {m n} h => ?_⟩
  · rw [rhoFun_apply, rung_at_one]
    norm_num
  · rw [rhoFun_apply, rhoFun_apply, rhoFun_apply]
    have := rung_mul_coprime j h
    have hq : (2 : ℚ) * rung j (m * n) = rung j m * rung j n := by exact_mod_cast this
    linear_combination hq / 4

/-- **The local factor of the rung at `ρ`, at every prime.** -/
theorem bellSeries_rhoFun (j p : ℕ) [hp : Fact p.Prime] :
    TauTrack.bellSeries p (rhoFun j) *
      TauTrack.heckePoly (rhoFun j p) (chiNeg3 p ^ (j + 1) * (p : ℚ) ^ j) = 1 := by
  refine TauTrack.bellSeries_mul_heckePoly_of_isMultiplicative (rhoFun_isMultiplicative j)
    fun e => ?_
  simp only [rhoFun_apply]
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · have hp3 : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).mp (Nat.dvd_of_mod_eq_zero h3)).symm
    subst hp3
    have hc : chiNeg3 3 = 0 := by simp [chiNeg3]
    rw [hc, zero_pow (Nat.succ_ne_zero j), zero_mul, zero_mul, sub_zero,
      show (3 : ℕ) ^ (e + 2) = 3 ^ (e + 1 + 1) by ring, rung_three_pow, rung_three_pow]
    simp
  · have hc : chiNeg3 p = 1 := by simp [chiNeg3, h3]
    rw [hc, one_pow, one_mul]
    have := rung_split_pow p h3 j e
    have hq : (2 : ℚ) * rung j (p ^ (e + 2)) =
        rung j p * rung j (p ^ (e + 1)) - 2 * (p : ℚ) ^ j * rung j (p ^ e) := by
      exact_mod_cast this
    linear_combination hq / 4
  · have hc : chiNeg3 p = -1 := by simp [chiNeg3, h3]
    have hp1 : rung j p = 0 := by simpa using rung_inert_odd h3 j 0
    rw [hc, hp1]
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 2 = 2 * (m + 1) by ring, show m + m = 2 * m by ring,
        rung_inert_even p h3, rung_inert_even p h3]
      push_cast
      rw [show (m + 1) * j = m * j + j by ring, pow_add, neg_pow (p : ℚ) j]
      ring
    · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, rung_inert_odd h3,
        rung_inert_odd h3]
      simp

/-- **The rung at `ρ` is the Euler product of its local factors**, as formal Dirichlet series. -/
theorem rhoFun_eq_eulerProduct (j : ℕ) :
    rhoFun j = eulerProduct fun p : Nat.Primes => ofPowerSeries p
      (invOfUnit (TauTrack.heckePoly (rhoFun j p)
        (chiNeg3 p ^ (j + 1) * ((p : ℕ) : ℚ) ^ j)) 1) := by
  conv_lhs => rw [← TauTrack.eulerProduct_bellSeries (rhoFun_isMultiplicative j)]
  congr 1
  funext p
  have := Fact.mk p.prop
  rw [TauTrack.bellSeries_eq_invOfUnit (bellSeries_rhoFun j p)]

end TauTrack.LatticeLadder
