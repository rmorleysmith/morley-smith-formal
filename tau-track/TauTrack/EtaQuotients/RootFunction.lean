module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauTrack.EtaQuotients.LogDerivative
import Mathlib.Tactic

/-!
# `(η(τ)/η(Nτ))^r` is a function on `X₀(N)`, with divisor `n_N·((0) − (∞))` at a prime

TauCeti has the eta-quotient criterion (Newman; Gordon–Hughes; Ligozat for the orders): for exponents `r_δ` on the
divisors `δ ∣ N` with `∑ r_δ = 2k`, `24 ∣ ∑ δ r_δ` and `24 ∣ ∑ (N/δ) r_δ`, the eta quotient `∏ η(δτ)^{r_δ}`
transforms under `Γ₀(N)` by the character `(−1/d)^k·∏ (δ/d)^{r_δ}` (`etaQuotient_slash_eq_smul`), and its order at a
cusp of denominator `c` is `∑ gcd(δ, c)² r_δ/(24δ)` (`orderAtInfty_etaQuotient_slash`). This file applies it to the
exponents `r` at `δ = 1` and `−r` at `δ = N` (`rootExponents N r`):

* `etaQuotient_rootExponents`: the eta quotient is `η(τ)^r·η(Nτ)^{−r} = (η(τ)/η(Nτ))^r`.
* `etaQuotient_rootExponents_smul`: **for even `r` with `24 ∣ r(N − 1)` it is invariant under `Γ₀(N)`.** The weight
  is 0, the two congruences are `24 ∣ r(1 − N)` and `24 ∣ r(N − 1)`, and the character is `(N/d)^{−r} = 1`.
* `etaRoot_smul`: **for every `N > 1`, `(η(τ)/η(Nτ))^{r_N}` is invariant under `Γ₀(N)`**, with stage 1's exponent
  `r_N = 24/gcd(N − 1, 12)`. `discriminantQuot_smul`: so is `Δ(τ)/Δ(Nτ)` (`r = 24`).
* `etaQuotient_rootExponents_ne_zero`: no zero and no pole on the upper half-plane.
* The orders at the cusps: `etaQuotientOrder_rootExponents_zero` (at `∞`: `r(1 − N)/24`) and
  `etaQuotientOrder_rootExponents_one` (at `0`: `r(N − 1)/(24N)`, in the parameter `e(τ)`). For `r = r_N`:
  `etaQuotientOrder_etaRoot_zero`, **`−n_N` at `∞`**, and `natCast_mul_etaQuotientOrder_etaRoot_one`,
  **`n_N` at `0`** after multiplying by the width `N` of that cusp (TauCeti's reading of `w·L` as the order in the
  local parameter is an interpretation, not formalised there or here). `orderAtInfty_etaRoot`,
  `orderAtInfty_etaRoot_S`: the same as statements about `orderAtInfty`.
  With `n_N = cuspidalIndex N`: at a prime `p` the two cusps are `0` and `∞`, so the divisor is
  `n_p·((0) − (∞))`: 5, 11, 3, 97, 423 at 11, 23, 37, 389, 5077.
* `etaQuotient_rootExponents_eleven`: at `N = 11`, `r = 12` this is S48's `etaQuot11`, whose invariance S48 proved
  by hand through the multiplier of `η²`; it is now an instance.

S51 stage 6 (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm Complex CongruenceSubgroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups Real

namespace TauTrack

/-- The exponents `r` at `δ = 1` and `−r` at `δ = N`. -/
def rootExponents (N : ℕ) (r : ℤ) : ℕ → ℤ := fun δ => if δ = 1 then r else if δ = N then -r else 0

variable {N : ℕ}

theorem rootExponents_one (r : ℤ) : rootExponents N r 1 = r := by
  simp [rootExponents]

theorem rootExponents_self (hN : 1 < N) (r : ℤ) : rootExponents N r N = -r := by
  have : N ≠ 1 := by omega
  simp [rootExponents, this]

theorem rootExponents_of_ne {δ : ℕ} (h1 : δ ≠ 1) (hN : δ ≠ N) (r : ℤ) : rootExponents N r δ = 0 := by
  simp [rootExponents, h1, hN]

theorem one_mem_divisors (hN : 1 < N) : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr (by omega)

theorem self_mem_divisors (hN : 1 < N) : N ∈ N.divisors := Nat.mem_divisors_self N (by omega)

/-- The weight is 0. -/
theorem sum_rootExponents (hN : 1 < N) (r : ℤ) : ∑ δ ∈ N.divisors, rootExponents N r δ = 2 * 0 := by
  rw [Finset.sum_eq_add_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN) (by omega)
    (fun c _ hc => rootExponents_of_ne hc.1 hc.2 r), rootExponents_one, rootExponents_self hN]
  ring

theorem sum_mul_rootExponents (hN : 1 < N) (r : ℤ) :
    ∑ δ ∈ N.divisors, (δ : ℤ) * rootExponents N r δ = r * (1 - N) := by
  rw [Finset.sum_eq_add_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN) (by omega)
    (fun c _ hc => by rw [rootExponents_of_ne hc.1 hc.2 r, mul_zero]), rootExponents_one,
    rootExponents_self hN]
  push_cast
  ring

theorem sum_div_mul_rootExponents (hN : 1 < N) (r : ℤ) :
    ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * rootExponents N r δ = r * (N - 1) := by
  rw [Finset.sum_eq_add_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN) (by omega)
    (fun c _ hc => by rw [rootExponents_of_ne hc.1 hc.2 r, mul_zero]), rootExponents_one,
    rootExponents_self hN, Nat.div_one, Nat.div_self (by omega)]
  push_cast
  ring

/-- **The eta quotient with these exponents is `η(τ)^r·η(Nτ)^{−r}`.** -/
theorem etaQuotient_rootExponents (hN : 1 < N) (r : ℤ) (τ : ℂ) :
    etaQuotient N (rootExponents N r) τ = η τ ^ r * η (N * τ) ^ (-r) := by
  rw [etaQuotient_apply, Finset.prod_eq_mul_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN) (by omega)
    (fun c _ hc => by rw [rootExponents_of_ne hc.1 hc.2 r, zpow_zero]), rootExponents_one,
    rootExponents_self hN]
  simp

/-- No zero and no pole on the upper half-plane. -/
theorem etaQuotient_rootExponents_ne_zero (r : ℤ) (τ : ℍ) : etaQuotient N (rootExponents N r) τ ≠ 0 :=
  etaQuotient_ne_zero N _ τ.coe_im_pos

/-- For `γ ∈ Γ₀(N)` the lower right entry is prime to `N`. -/
theorem gcd_natCast_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : Int.gcd (N : ℤ) (γ 1 1) = 1 := by
  obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  rw [← Int.isCoprime_iff_gcd_eq_one]
  refine ⟨-(γ 0 1 * t), γ 0 0, ?_⟩
  rw [ht] at hdet
  linear_combination hdet

/-- **For even `r` with `24 ∣ r(N − 1)`, `(η(τ)/η(Nτ))^r` is invariant under `Γ₀(N)`.** -/
theorem etaQuotient_rootExponents_smul (hN : 1 < N) {r : ℤ} (hr : Even r) (h24 : (24 : ℤ) ∣ r * (N - 1))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    etaQuotient N (rootExponents N r) ((γ • τ : ℍ) : ℂ) = etaQuotient N (rootExponents N r) τ := by
  have h := etaQuotient_slash_eq_smul (N := N) (r := rootExponents N r) (k := 0) (sum_rootExponents hN r)
    (by rw [sum_mul_rootExponents hN]; obtain ⟨c, hc⟩ := h24; exact ⟨-c, by linear_combination -hc⟩)
    (by rw [sum_div_mul_rootExponents hN]; exact h24) hγ
  have hτ := congrFun h τ
  rw [ModularForm.SL_slash_apply] at hτ
  simp only [neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul, one_mul] at hτ
  rw [hτ, Finset.prod_eq_mul_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN) (by omega)
    (fun c _ hc => by rw [rootExponents_of_ne hc.1 hc.2 r, zpow_zero]), rootExponents_one,
    rootExponents_self hN]
  obtain ⟨m, rfl⟩ := hr
  have hsq : ((kroneckerSym (N : ℤ) (γ 1 1) : ℤ) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one (gcd_natCast_of_mem_Gamma0 hγ)
  have hone : ((kroneckerSym ((1 : ℕ) : ℤ) (γ 1 1) : ℤ) : ℂ) = 1 := by
    simp [kroneckerSym_one_left]
  have hpow : ((kroneckerSym (N : ℤ) (γ 1 1) : ℤ) : ℂ) ^ (-(m + m)) = 1 := by
    have h2 : -(m + m) = 2 * -m := by ring
    rw [h2, zpow_mul, zpow_ofNat, hsq, one_zpow]
  rw [hone, one_zpow, hpow]
  ring

/-- **`(η(τ)/η(Nτ))^{r_N}` is invariant under `Γ₀(N)`, for every `N > 1`.** -/
theorem etaRoot_smul (hN : 1 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    etaQuotient N (rootExponents N (etaRootExponent N)) ((γ • τ : ℍ) : ℂ) =
      etaQuotient N (rootExponents N (etaRootExponent N)) τ := by
  refine etaQuotient_rootExponents_smul hN ?_ ?_ hγ τ
  · exact_mod_cast (even_etaRootExponent N).natCast
  · have h := etaRootExponent_mul N
    refine ⟨cuspidalIndex N, ?_⟩
    have h' : ((etaRootExponent N * (N - 1) : ℕ) : ℤ) = ((24 * cuspidalIndex N : ℕ) : ℤ) := by rw [h]
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at h'
    exact h'

/-- **`Δ(τ)/Δ(Nτ)` is invariant under `Γ₀(N)`** (`r = 24`). -/
theorem discriminantQuot_smul (hN : 1 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    etaQuotient N (rootExponents N 24) ((γ • τ : ℍ) : ℂ) = etaQuotient N (rootExponents N 24) τ :=
  etaQuotient_rootExponents_smul hN (by decide) ⟨N - 1, by ring⟩ hγ τ

/-- With `r = 24` the eta quotient is `η(τ)²⁴/η(Nτ)²⁴ = Δ(τ)/Δ(Nτ)`. -/
theorem etaQuotient_rootExponents_twentyFour (hN : 1 < N) (τ : ℂ) :
    etaQuotient N (rootExponents N 24) τ = η τ ^ 24 / η (N * τ) ^ 24 := by
  rw [etaQuotient_rootExponents hN, div_eq_mul_inv]
  norm_cast

/-! ### The orders at the cusps -/

/-- At the cusp `∞` the order is `r(1 − N)/24`. -/
theorem etaQuotientOrder_rootExponents_zero (hN : 1 < N) (r : ℤ) :
    etaQuotientOrder N (rootExponents N r) 0 = r * (1 - N) / 24 := by
  rw [etaQuotientOrder_def, Finset.sum_eq_add_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN)
    (by omega) (fun c _ hc => by rw [rootExponents_of_ne hc.1 hc.2 r]; simp), rootExponents_one,
    rootExponents_self hN]
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp
  field_simp
  ring

/-- At the cusp `0` the order is `r(N − 1)/(24N)` in the parameter `e(τ)`: `r(N − 1)/24` in the local parameter
`e(τ/N)`. -/
theorem etaQuotientOrder_rootExponents_one (hN : 1 < N) (r : ℤ) :
    etaQuotientOrder N (rootExponents N r) 1 = r * (N - 1) / (24 * N) := by
  rw [etaQuotientOrder_def, Finset.sum_eq_add_of_mem 1 N (one_mem_divisors hN) (self_mem_divisors hN)
    (by omega) (fun c _ hc => by rw [rootExponents_of_ne hc.1 hc.2 r]; simp), rootExponents_one,
    rootExponents_self hN]
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp
  field_simp
  ring

theorem etaRootExponent_mul_cast (hN : 1 < N) :
    (etaRootExponent N : ℚ) * ((N : ℚ) - 1) = 24 * cuspidalIndex N := by
  have h := etaRootExponent_mul N
  have h' : ((etaRootExponent N * (N - 1) : ℕ) : ℚ) = ((24 * cuspidalIndex N : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at h'
  exact h'

/-- **At `∞` the order of `(η(τ)/η(Nτ))^{r_N}` is `−n_N`.** -/
theorem etaQuotientOrder_etaRoot_zero (hN : 1 < N) :
    etaQuotientOrder N (rootExponents N (etaRootExponent N)) 0 = -(cuspidalIndex N : ℚ) := by
  rw [etaQuotientOrder_rootExponents_zero hN]
  have h := etaRootExponent_mul_cast hN
  push_cast
  linear_combination (-(1 : ℚ) / 24) * h

/-- **At `0` the order is `n_N`, after multiplying by the width `N` of the cusp.** -/
theorem natCast_mul_etaQuotientOrder_etaRoot_one (hN : 1 < N) :
    (N : ℚ) * etaQuotientOrder N (rootExponents N (etaRootExponent N)) 1 = cuspidalIndex N := by
  rw [etaQuotientOrder_rootExponents_one hN]
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h := etaRootExponent_mul_cast hN
  push_cast
  field_simp
  linear_combination h

/-- The order at `i∞` of the function, in Mathlib's `orderAtInfty`: `−n_N`. -/
theorem orderAtInfty_etaRoot (hN : 1 < N) :
    orderAtInfty (fun τ : ℍ ↦ etaQuotient N (rootExponents N (etaRootExponent N)) τ) =
      ((-(cuspidalIndex N : ℚ) : ℚ) : ℝ) := by
  have h := orderAtInfty_etaQuotient_slash N (rootExponents N (etaRootExponent N)) (k := 0)
    (sum_rootExponents hN _) 1
  rw [SlashAction.slash_one] at h
  have h0 : ((1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by simp
  rw [h, h0, etaQuotientOrder_etaRoot_zero hN]

/-- The order at `i∞` of the function transported to the cusp `0` by `S`: `n_N/N` in `e(τ)`. -/
theorem orderAtInfty_etaRoot_S (hN : 1 < N) :
    orderAtInfty ((fun τ : ℍ ↦ etaQuotient N (rootExponents N (etaRootExponent N)) τ) ∣[(0 : ℤ)] ModularGroup.S) =
      ((etaQuotientOrder N (rootExponents N (etaRootExponent N)) 1 : ℚ) : ℝ) := by
  have h := orderAtInfty_etaQuotient_slash N (rootExponents N (etaRootExponent N)) (k := 0)
    (sum_rootExponents hN _) ModularGroup.S
  rw [h]
  simp [ModularGroup.S]

/-! ### Level 11 -/

/-- **At `N = 11`, `r = 12`, the eta quotient is S48's `u = (η(z)/η(11z))¹²`.** -/
theorem etaQuotient_rootExponents_eleven (z : ℍ) : etaQuotient 11 (rootExponents 11 12) z = etaQuot11 z := by
  rw [etaQuotient_rootExponents (by norm_num), etaQuot11_eq, div_pow, div_eq_mul_inv]
  norm_cast

/-- S48's `etaQuot11_smul`, as an instance of the criterion. -/
theorem etaQuot11_smul_of_criterion {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (z : ℍ) :
    etaQuot11 (γ • z) = etaQuot11 z := by
  rw [← etaQuotient_rootExponents_eleven, ← etaQuotient_rootExponents_eleven]
  have h := etaRoot_smul (N := 11) (by norm_num) hγ z
  rwa [show etaRootExponent 11 = 12 from etaRootExponent_values.1] at h

end TauTrack
