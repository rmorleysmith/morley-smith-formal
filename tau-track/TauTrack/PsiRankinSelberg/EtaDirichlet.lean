module

public import TauTrack.PsiRankinSelberg.EtaCharMul

/-!
# The Dirichlet polynomial of an eta quotient

For an exponent vector `r` of level `N` put

  `P_r(s) = Σ_{δ ∣ N} r_δ δ^{−s}`   (`etaPoly`).

This is the Mellin shadow of the eta quotient: `log η(iy) = −πy/12 − Σ σ_{−1}(n) e^{−2πny}`, and
the Mellin transform of the second part is `(2π)^{−s} Γ(s) ζ(s) ζ(s + 1)`. Replacing `y` by `δy`
multiplies it by `δ^{−s}`, so `log η^r` has Mellin transform `(2π)^{−s}Γ(s)ζ(s)ζ(s+1) · P_r(s)`:
the eta quotient lives in this one Dirichlet polynomial. `r ↦ P_r` is additive
(`etaPoly_add`), so the graded monoid of `EtaCharMul` embeds in the Dirichlet polynomials.

The whole Newman–Ligozat bookkeeping is read off `P_r` at `s = −1, 0, 1`:

* weight: `P_r(0) = Σ r_δ = 2k`   (`etaPoly_zero`);
* order at `∞`: `P_r(−1)/24 = Σ δ r_δ / 24`   (`etaQuotientOrder_zero_eq`);
* order at `0`: `P_r(1)/24 = Σ r_δ/(24δ)`   (`etaQuotientOrder_one_eq`), so Newman's second
  condition `24 ∣ Σ (N/δ) r_δ` is `24 ∣ N·P_r(1)`   (`natCast_mul_etaPoly_one`);
* character: `∏ δ^{r_δ} = exp(−P_r′(0))`, since `P_r′(0) = −Σ r_δ log δ`
  (`log_prod_eq` gives `log ∏ δ^{r_δ} = Σ r_δ log δ`).

The three points are exchanged by the Fricke involution `r_δ ↦ r_{N/δ}`:
`P_{r∘(N/·)}(s) = N^{−s} P_r(−s)`   (`etaPoly_fricke`), which swaps the cusps `∞` and `0` and fixes
`s = 0` (the weight). The constant `24` is `1/(ζ(−1)ζ(0)) = 1/((−1/12)(−1/2))`: at `s = −1` the
factor `ζ(s)ζ(s + 1)` equals `1/24`.

The other cusps `1/c` use the twisted polynomial `Σ gcd(δ, c)² r_δ δ^{−s}` at `s = 1`
(`etaQuotientOrder_eq_twist`).
-/

@[expose] public section

open TauCeti TauCeti.ModularForm

namespace TauTrack.PsiRankinSelberg.EtaDirichlet

/-- **The Dirichlet polynomial** `P_r(s) = Σ_{δ ∣ N} r_δ δ^{−s}`, at integer `s`. -/
def etaPoly (N : ℕ) (r : ℕ → ℤ) (s : ℤ) : ℚ := ∑ δ ∈ N.divisors, (r δ : ℚ) * (δ : ℚ) ^ (-s)

/-- The twisted polynomial for the cusp `1/c`: `Σ gcd(δ, c)² r_δ δ^{−s}`. -/
def etaPolyTwist (N : ℕ) (r : ℕ → ℤ) (c : ℤ) (s : ℤ) : ℚ :=
  ∑ δ ∈ N.divisors, (Nat.gcd δ c.natAbs ^ 2 : ℚ) * (r δ : ℚ) * (δ : ℚ) ^ (-s)

theorem etaPoly_add (N : ℕ) (r r' : ℕ → ℤ) (s : ℤ) :
    etaPoly N (r + r') s = etaPoly N r s + etaPoly N r' s := by
  simp only [etaPoly, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  push_cast; ring

/-- **Weight**: `P_r(0) = Σ r_δ`. -/
theorem etaPoly_zero (N : ℕ) (r : ℕ → ℤ) : etaPoly N r 0 = ∑ δ ∈ N.divisors, (r δ : ℚ) := by
  simp [etaPoly]

theorem etaPoly_neg_one (N : ℕ) (r : ℕ → ℤ) :
    etaPoly N r (-1) = ∑ δ ∈ N.divisors, (δ : ℚ) * r δ := by
  simp [etaPoly, mul_comm]

/-- **Order at `∞`** is `P_r(−1)/24`. -/
theorem etaQuotientOrder_zero_eq (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientOrder N r 0 = etaPoly N r (-1) / 24 := by
  rw [etaQuotientOrder_def, etaPoly_neg_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hδ).ne'
  simp only [Int.natAbs_zero, Nat.gcd_zero_right]
  field_simp

/-- **Order at `0`** is `P_r(1)/24`. -/
theorem etaQuotientOrder_one_eq (N : ℕ) (r : ℕ → ℤ) :
    etaQuotientOrder N r 1 = etaPoly N r 1 / 24 := by
  rw [etaQuotientOrder_def, etaPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  simp only [Int.natAbs_one, Nat.gcd_one_right, zpow_neg, zpow_one]
  push_cast; ring

/-- Every cusp: the order at `1/c` is the twisted polynomial at `s = 1`, over `24`. -/
theorem etaQuotientOrder_eq_twist (N : ℕ) (r : ℕ → ℤ) (c : ℤ) :
    etaQuotientOrder N r c = etaPolyTwist N r c 1 / 24 := by
  rw [etaQuotientOrder_def, etaPolyTwist, Finset.sum_div]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  simp only [zpow_neg, zpow_one]
  ring

/-- Newman's second condition is about `N · P_r(1)`. -/
theorem natCast_mul_etaPoly_one (N : ℕ) (r : ℕ → ℤ) :
    (N : ℚ) * etaPoly N r 1 = ∑ δ ∈ N.divisors, (((N / δ : ℕ) : ℤ) : ℚ) * r δ := by
  rw [etaPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have hδ0 : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hδ).ne'
  rw [Int.cast_natCast, Nat.cast_div (Nat.dvd_of_mem_divisors hδ) hδ0]
  simp only [zpow_neg, zpow_one]
  field_simp

/-- **Fricke reflection**: `P_{r∘(N/·)}(s) = N^{−s} P_r(−s)`. -/
theorem etaPoly_fricke {N : ℕ} (hN : N ≠ 0) (r : ℕ → ℤ) (s : ℤ) :
    etaPoly N (fun δ ↦ r (N / δ)) s = (N : ℚ) ^ (-s) * etaPoly N r (-s) := by
  set h : ℕ → ℚ := fun e ↦ (r e : ℚ) * ((N / e : ℕ) : ℚ) ^ (-s) with hh
  rw [etaPoly, etaPoly, Finset.mul_sum]
  have hL : ∀ δ ∈ N.divisors, (r (N / δ) : ℚ) * (δ : ℚ) ^ (-s) = h (N / δ) := by
    intro δ hδ
    simp only [hh, Nat.div_div_self (Nat.dvd_of_mem_divisors hδ) hN]
  rw [Finset.sum_congr rfl hL, Nat.sum_div_divisors]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have hδ0 : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hδ).ne'
  simp only [hh]
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hδ) hδ0, div_zpow, neg_neg, div_eq_mul_inv,
    ← zpow_neg]
  ring_nf

/-- **Character numerator**: `log ∏ δ^{r_δ} = Σ r_δ log δ` (`= −P_r′(0)`). -/
theorem log_prod_eq (N : ℕ) (r : ℕ → ℤ) :
    Real.log (∏ δ ∈ N.divisors, (δ : ℝ) ^ r δ) = ∑ δ ∈ N.divisors, (r δ : ℝ) * Real.log δ := by
  rw [Real.log_prod]
  · exact Finset.sum_congr rfl fun δ _ ↦ Real.log_zpow _ _
  · intro δ hδ
    exact zpow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hδ).ne')

end TauTrack.PsiRankinSelberg.EtaDirichlet
