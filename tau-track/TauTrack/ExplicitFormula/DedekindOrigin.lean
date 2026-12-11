module

public import TauTrack.ExplicitFormula.RieszWeil
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.EulerKronecker
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.TrivialZeros
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
public import TauCeti.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-!
# `ζ_K′/ζ_K` at the origin (S75)

Let `K` be a number field of degree `n = r₁ + 2r₂` and discriminant `d`, and let
`ξ_K(s) = s(s − 1) |d|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` (`dedekindXi`). Hecke's functional
equation `ξ_K(1 − s) = ξ_K(s)`, differentiated, gives `ξ_K′(0) = −ξ_K′(1)`; since
`ξ_K(0) = ξ_K(1)`, the logarithmic derivative is odd about `1/2`:
`ξ_K′/ξ_K(0) + ξ_K′/ξ_K(1) = 0` (`logDeriv_dedekindXi_zero_add_one`).

Both values are read off the factorisation of `ξ_K`. At `s = 1` the pole of `ζ_K` cancels
against `s − 1`, and the constant term of `ζ_K′/ζ_K` there is the Euler–Kronecker constant
`γ_K`; at `s = 0` the zero of `ζ_K` (order `r₁ + r₂ − 1`) and the pole of the gamma factor
(order `r₁ + r₂`) cancel against `s`, and only finite parts survive:

* `ξ_K′/ξ_K(0) = FP_{s=0} ζ_K′/ζ_K + FP_{s=0} Γ_K′/Γ_K + ½ log |d| − 1`
  (`logDeriv_dedekindXi_zero_eq`);
* `ξ_K′/ξ_K(1) = γ_K + Γ_K′/Γ_K(1) + ½ log |d| + 1` (`logDeriv_dedekindXi_one_eq`).

With `Γ_ℝ′/Γ_ℝ(s) = ½ψ(s/2) − ½ log π`, `Γ_ℂ′/Γ_ℂ(s) = ψ(s) − log 2π`, `ψ(1) = −γ` and
`ψ(1/2) = −γ − 2 log 2`, the gamma terms add up to `−n(γ + log 2π)`, and

  `FP_{s=0} ζ_K′/ζ_K = n (γ + log 2π) − log |d| − γ_K`
  (`logDerivFinitePart_dedekindZetaC_zero`).

For `K = ℚ` (`n = 1`, `d = 1`, `γ_ℚ = γ`) this is the classical `ζ′(0)/ζ(0) = log 2π`. In the
first Riesz explicit formula (`TauTrack.ExplicitFormula.dedekindRieszMain`) this is the
constant `c_K`.

The two evaluations reproduce, as public theorems, the private `logDeriv_clearedCompletion_zero`
and `logDeriv_clearedCompletion_one` of TauCeti's
`TauCeti/NumberTheory/LFunctions/DedekindZeta/Riesz/ExplicitFormula.lean`, and the gamma-factor
finite part reproduces the private `regularGammaLogDeriv_zero` of `Riesz/Gamma.lean` (TauCeti,
Apache-2.0); the proofs are adapted from theirs.

Classical: Dedekind (1877) for `ζ_K`; Hecke (1917) for its continuation and functional
equation; Ihara (2006) for the Euler–Kronecker constant `γ_K`. The case `K = ℚ`,
`ζ′(0)/ζ(0) = log 2π`, is classical.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex Filter NumberField NumberField.InfinitePlace Set TauCeti TauCeti.LFunctions
open scoped Topology

/-! ### The archimedean values -/

/-- `Γ_ℝ′/Γ_ℝ(1) = ½ψ(1/2) − ½ log π = −½(γ + log π) − log 2`. -/
theorem logDeriv_Gammaℝ_one_eq :
    logDeriv Gammaℝ 1 =
      -((Real.eulerMascheroniConstant : ℂ) + Real.log Real.pi) / 2 - Real.log 2 := by
  have h (n : ℕ) : (1 : ℂ) ≠ -(2 * n) := by
    simpa using ne_neg_natCast_of_re_pos (b := 1) (by norm_num) (2 * n)
  have h2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [ofReal_log zero_le_two, ofReal_ofNat]
  rw [logDeriv_Gammaℝ h, one_div, ← one_div, digamma_one_half, h2]
  ring

/-- `Γ_ℝ′/Γ_ℝ(2) = ½ψ(1) − ½ log π = −½(γ + log π)`. -/
theorem logDeriv_Gammaℝ_two_eq :
    logDeriv Gammaℝ 2 = -((Real.eulerMascheroniConstant : ℂ) + Real.log Real.pi) / 2 := by
  have h (n : ℕ) : (2 : ℂ) ≠ -(2 * n) := by
    simpa using ne_neg_natCast_of_re_pos (b := 2) (by norm_num) (2 * n)
  rw [logDeriv_Gammaℝ h, div_self two_ne_zero, digamma_one]
  ring

/-- `Γ_ℂ′/Γ_ℂ(1) = ψ(1) − log 2π = −γ − log 2π`. -/
theorem logDeriv_Gammaℂ_one_eq :
    logDeriv Gammaℂ 1 = -(Real.eulerMascheroniConstant : ℂ) - Real.log (2 * Real.pi) := by
  rw [logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos (by norm_num)), digamma_one]

section Dedekind

variable (K : Type*) [Field K] [NumberField K]

/-! ### The gamma factor `Γ_K = Γ_ℝ^{r₁} Γ_ℂ^{r₂}` -/

/-- `Γ_K` has no zeros or poles in `Re s > 0`. -/
theorem dedekindZetaData_gammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) :
    (dedekindZetaData K).gammaFactor s ≠ 0 := by
  rw [dedekindZetaData_gammaFactor]
  exact mul_ne_zero (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))
    (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))

/-- `Γ_K′/Γ_K(1) = r₁ Γ_ℝ′/Γ_ℝ(1) + r₂ Γ_ℂ′/Γ_ℂ(1)`. -/
theorem logDeriv_dedekindZetaData_gammaFactor_one :
    logDeriv (dedekindZetaData K).gammaFactor 1 =
      nrRealPlaces K * logDeriv Gammaℝ 1 + nrComplexPlaces K * logDeriv Gammaℂ 1 := by
  have hR : Gammaℝ 1 ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hC : Gammaℂ 1 ≠ 0 := Gammaℂ_ne_zero_of_re_pos (by norm_num)
  rw [funext (dedekindZetaData_gammaFactor K),
    logDeriv_fun_mul (f := fun z ↦ Gammaℝ z ^ nrRealPlaces K)
      (g := fun z ↦ Gammaℂ z ^ nrComplexPlaces K) 1 (pow_ne_zero _ hR) (pow_ne_zero _ hC)
      ((differentiableAt_Gammaℝ hR).pow _) ((differentiableAt_Gammaℂ hC).pow _),
    logDeriv_fun_pow (differentiableAt_Gammaℝ hR), logDeriv_fun_pow (differentiableAt_Gammaℂ hC)]

/-- `Γ_K′/Γ_K(1) = −½ r₁ (γ + log π + 2 log 2) − r₂ (γ + log 2π)`. -/
theorem logDeriv_dedekindZetaData_gammaFactor_one_eq :
    logDeriv (dedekindZetaData K).gammaFactor 1 =
      nrRealPlaces K * (-((Real.eulerMascheroniConstant : ℂ) + Real.log Real.pi) / 2 -
          Real.log 2) +
        nrComplexPlaces K *
          (-(Real.eulerMascheroniConstant : ℂ) - Real.log (2 * Real.pi)) := by
  rw [logDeriv_dedekindZetaData_gammaFactor_one, logDeriv_Gammaℝ_one_eq, logDeriv_Gammaℂ_one_eq]

/-- Removing the pole of `Γ_K′/Γ_K` at `0` by the shifts `Γ_ℝ(s + 2)`, `Γ_ℂ(s + 1)`:
`Γ_K′/Γ_K(s) + (r₁ + r₂)/s = r₁ Γ_ℝ′/Γ_ℝ(s + 2) + r₂ Γ_ℂ′/Γ_ℂ(s + 1)` for `Re s > −1`,
`s ≠ 0`. Adapted from TauCeti's private `regularGammaLogDeriv_eq`. -/
theorem logDeriv_dedekindZetaData_gammaFactor_add_div {s : ℂ} (hs : -1 < s.re) (h₀ : s ≠ 0) :
    logDeriv (dedekindZetaData K).gammaFactor s +
        (↑(nrRealPlaces K) + ↑(nrComplexPlaces K)) / s =
      nrRealPlaces K * logDeriv Gammaℝ (s + 2) +
        nrComplexPlaces K * logDeriv Gammaℂ (s + 1) := by
  have hC := ne_neg_natCast_of_neg_one_lt_re_of_ne_zero hs h₀
  have hR (n : ℕ) : s ≠ -(2 * n) := by simpa using hC (2 * n)
  have hhalf (n : ℕ) : s / 2 ≠ -(n : ℂ) := by
    intro h
    exact hR n (by linear_combination 2 * h)
  have hsR : Gammaℝ s ≠ 0 := by simpa [Gammaℝ_eq_zero_iff] using hR
  have hsC : Gammaℂ s ≠ 0 := by simpa [Gammaℂ_eq_zero_iff] using hC
  have h2 : (s + 2) / 2 = s / 2 + 1 := by ring
  rw [funext (dedekindZetaData_gammaFactor K),
    logDeriv_fun_mul (f := fun z ↦ Gammaℝ z ^ nrRealPlaces K)
      (g := fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s (pow_ne_zero _ hsR) (pow_ne_zero _ hsC)
      ((differentiableAt_Gammaℝ hsR).pow _) ((differentiableAt_Gammaℂ hsC).pow _),
    logDeriv_fun_pow (differentiableAt_Gammaℝ hsR), logDeriv_fun_pow (differentiableAt_Gammaℂ hsC)]
  simp only [logDeriv_Gammaℝ hR, logDeriv_Gammaℂ hC,
    logDeriv_Gammaℝ (s := s + 2) (fun n ↦ by
      simpa using ne_neg_natCast_of_re_pos (by simp; linarith : 0 < (s + 2).re) (2 * n)),
    logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos (by simp; linarith : 0 < (s + 1).re)), h2,
    digamma_apply_add_one _ hC, digamma_apply_add_one _ hhalf]
  ring

/-- **The finite part of `Γ_K′/Γ_K` at `0`**: `r₁ Γ_ℝ′/Γ_ℝ(2) + r₂ Γ_ℂ′/Γ_ℂ(1)`.
Adapted from TauCeti's private `regularGammaLogDeriv_zero`. -/
theorem logDerivFinitePart_dedekindZetaData_gammaFactor_zero :
    logDerivFinitePart (dedekindZetaData K).gammaFactor 0 =
      nrRealPlaces K * logDeriv Gammaℝ 2 + nrComplexPlaces K * logDeriv Gammaℂ 1 := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ nrRealPlaces K * logDeriv Gammaℝ (z + 2) +
      nrComplexPlaces K * logDeriv Gammaℂ (z + 1)) 0 := by
    have hR₂ := analyticAt_logDeriv_Gammaℝ (Gammaℝ_ne_zero_of_re_pos (s := 2) (by norm_num))
    have hC₁ := analyticAt_logDeriv_Gammaℂ (Gammaℂ_ne_zero_of_re_pos (s := 1) (by norm_num))
    have hR' : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv Gammaℝ (z + 2)) 0 :=
      AnalyticAt.comp (g := logDeriv Gammaℝ) (by simpa only [zero_add] using hR₂)
        (f := fun z : ℂ ↦ z + 2) (by fun_prop)
    have hC' : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv Gammaℂ (z + 1)) 0 :=
      AnalyticAt.comp (g := logDeriv Gammaℂ) (by simpa only [zero_add] using hC₁)
        (f := fun z : ℂ ↦ z + 1) (by fun_prop)
    exact (analyticAt_const.mul hR').add (analyticAt_const.mul hC')
  refine (ha.logDerivFinitePart_eq ?_).trans (by simp only [zero_add])
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, -1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (0 : ℂ) ∈ {z | -1 < z.re})
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz₀
  rw [← logDeriv_dedekindZetaData_gammaFactor_add_div K hz hz₀,
    meromorphicOrderAt_dedekindZetaData_gammaFactor_zero, WithTop.untop₀_coe]
  push_cast
  ring

/-- `FP_{s=0} Γ_K′/Γ_K = −½ r₁ (γ + log π) − r₂ (γ + log 2π)`. -/
theorem logDerivFinitePart_dedekindZetaData_gammaFactor_zero_eq :
    logDerivFinitePart (dedekindZetaData K).gammaFactor 0 =
      nrRealPlaces K * (-((Real.eulerMascheroniConstant : ℂ) + Real.log Real.pi) / 2) +
        nrComplexPlaces K *
          (-(Real.eulerMascheroniConstant : ℂ) - Real.log (2 * Real.pi)) := by
  rw [logDerivFinitePart_dedekindZetaData_gammaFactor_zero, logDeriv_Gammaℝ_two_eq,
    logDeriv_Gammaℂ_one_eq]

/-! ### `ξ_K′/ξ_K` -/

/-- `ξ_K(0) = ξ_K(1) ≠ 0`. -/
theorem dedekindXi_one_ne_zero : dedekindXi K 1 ≠ 0 := by
  rw [dedekindXi]
  exact toMeromorphicNFOn_mul_completedDedekindZeta_ne_zero_of_one_le_re K (s := 1) (by simp)

theorem dedekindXi_zero_ne_zero : dedekindXi K 0 ≠ 0 := by
  rw [dedekindXi_zero]
  exact dedekindXi_one_ne_zero K

/-- **The functional equation of `ξ_K′/ξ_K` at the ends of the strip**:
`ξ_K′/ξ_K(0) + ξ_K′/ξ_K(1) = 0`, from `ξ_K(1 − s) = ξ_K(s)` and `ξ_K(0) = ξ_K(1)`. -/
theorem logDeriv_dedekindXi_zero_add_one :
    logDeriv (dedekindXi K) 0 + logDeriv (dedekindXi K) 1 = 0 := by
  have h := deriv_comp_const_sub (f := dedekindXi K) (a := (1 : ℂ)) (x := 0)
  rw [funext (dedekindXi_one_sub K), sub_zero] at h
  rw [logDeriv_apply, logDeriv_apply, h, dedekindXi_zero, neg_div, neg_add_cancel]

/-- The integer `|d_K|`, cast to `ℂ`, has complex logarithm `log |d_K|`. -/
theorem log_intCast_abs_discr :
    Complex.log ((|discr K| : ℤ) : ℂ) = (Real.log |(discr K : ℝ)| : ℂ) := by
  rw [ofReal_log (abs_nonneg _), ← Int.cast_abs, ofReal_intCast]

/-- `ξ_K′/ξ_K(s) = 1/s + 1/(s − 1) + ½ log |d| + Γ_K′/Γ_K(s) + ζ_K′/ζ_K(s)` away from `0`, `1`,
the poles of `Γ_K` and the zeros of `ζ_K`. Adapted from TauCeti's private
`logDeriv_clearedCompletion`. -/
theorem logDeriv_dedekindXi_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (hγ : (dedekindZetaData K).gammaFactor s ≠ 0) (hζ : dedekindZetaC K s ≠ 0) :
    logDeriv (dedekindXi K) s = s⁻¹ + (s - 1)⁻¹ + (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      logDeriv (dedekindZetaData K).gammaFactor s + logDeriv (dedekindZetaC K) s := by
  let D : ℂ := ((|discr K| : ℤ) : ℂ)
  have hD : D ≠ 0 := Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))
  have hA (z : ℂ) : D ^ (z / 2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hD)
  have hdA (z : ℂ) : DifferentiableAt ℂ (fun w : ℂ ↦ D ^ (w / 2)) z :=
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w / 2) z).const_cpow (.inl hD)
  have haγ := (dedekindZetaData K).analyticAt_gammaFactor hγ
  have heq : dedekindXi K =ᶠ[𝓝 s] fun z ↦
      z * (z - 1) * (D ^ (z / 2) * (dedekindZetaData K).gammaFactor z * dedekindZetaC K z) := by
    filter_upwards [eventually_ne_nhds h₀, eventually_ne_nhds h₁,
      haγ.continuousAt.eventually_ne hγ] with z hz₀ hz₁ hzγ
    rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K hz₀ hz₁,
      dedekindZetaC_eq_mul_completedDedekindZeta K hz₀ hz₁]
    have hneg : D ^ (-z / 2) = (D ^ (z / 2))⁻¹ := by rw [neg_div, cpow_neg]
    rw [hneg, dedekindZetaData_gammaFactor]
    rw [dedekindZetaData_gammaFactor] at hzγ
    have hR := left_ne_zero_of_mul hzγ
    have hC := right_ne_zero_of_mul hzγ
    rw [inv_pow, inv_pow]
    field_simp [hA z, hR, hC]
  have hz₁ : s - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have hdζ := (analyticAt_dedekindZetaC K h₁).differentiableAt
  have hdγ := haγ.differentiableAt
  have hsub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by
    simp [logDeriv_apply]
  have hpow : logDeriv (fun z : ℂ ↦ D ^ (z / 2)) s = (Real.log |(discr K : ℝ)| : ℂ) / 2 := by
    have h := logDeriv_comp (f := fun z : ℂ ↦ D ^ z) (g := fun z : ℂ ↦ z / 2)
      (differentiableAt_id.const_cpow (.inl hD)) (by fun_prop) (x := s)
    rw [← log_intCast_abs_discr]
    simpa [Function.comp_def, logDeriv_const_cpow hD, div_eq_mul_inv] using h
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul (f := fun z ↦ z * (z - 1))
      (g := fun z ↦ D ^ (z / 2) * (dedekindZetaData K).gammaFactor z * dedekindZetaC K z) s
      (mul_ne_zero h₀ hz₁) (mul_ne_zero (mul_ne_zero (hA s) hγ) hζ)
      (by fun_prop) (((hdA s).mul hdγ).mul hdζ),
    logDeriv_fun_mul (f := fun z ↦ z) (g := fun z ↦ z - 1) s h₀ hz₁ (by fun_prop) (by fun_prop),
    logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2) * (dedekindZetaData K).gammaFactor z)
      (g := dedekindZetaC K) s (mul_ne_zero (hA s) hγ) hζ ((hdA s).mul hdγ) hdζ,
    logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2)) (g := (dedekindZetaData K).gammaFactor) s
      (hA s) hγ (hdA s) hdγ,
    logDeriv_id', one_div, hsub, hpow]
  ring

/-- **`ξ_K′/ξ_K` at `0`**: `FP ζ_K′/ζ_K(0) + FP Γ_K′/Γ_K(0) + ½ log |d| − 1`; the zero of `ζ_K`
(order `r₁ + r₂ − 1`) and the pole of `Γ_K` (order `r₁ + r₂`) cancel against `1/s`. Adapted
from TauCeti's private `logDeriv_clearedCompletion_zero`. -/
theorem logDeriv_dedekindXi_zero_eq :
    logDeriv (dedekindXi K) 0 = logDerivFinitePart (dedekindZetaC K) 0 +
      logDerivFinitePart (dedekindZetaData K).gammaFactor 0 +
        (Real.log |(discr K : ℝ)| : ℂ) / 2 - 1 := by
  have hordζ := meromorphicOrderAt_dedekindZetaC_zero K
  have hordγ := meromorphicOrderAt_dedekindZetaData_gammaFactor_zero K
  have hmζ := meromorphic_dedekindZetaC K (0 : ℂ)
  obtain ⟨f, hf, hfEq⟩ := hmζ.exists_analyticAt_logDeriv_sub_order_div
  have hmγ := (dedekindZetaData K).meromorphic_gammaFactor 0
  obtain ⟨g, hg, hgEq⟩ := hmγ.exists_analyticAt_logDeriv_sub_order_div
  rw [hf.logDerivFinitePart_eq hfEq, hg.logDerivFinitePart_eq hgEq]
  have hζ := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmζ).mp (by simp [hordζ])
  have h₁ : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 1 := (eventually_ne_nhds zero_ne_one).filter_mono
    nhdsWithin_le_nhds
  have hcont := ((differentiable_dedekindXi K).analyticAt 0).logDeriv
    (dedekindXi_zero_ne_zero K)
  have hcont' : ContinuousAt (fun z : ℂ ↦ f z + g z + (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      (z - 1)⁻¹) 0 := by
    have := hf.continuousAt
    have := hg.continuousAt
    fun_prop (disch := norm_num)
  have hrank : (NumberField.Units.rank K : ℂ) + 1 = nrRealPlaces K + nrComplexPlaces K := by
    exact_mod_cast NumberField.Units.rank_add_one_eq_nrRealPlaces_add_nrComplexPlaces K
  have heq := hcont.continuousAt.eq_of_eventuallyEq_nhdsNE hcont' (by
    filter_upwards [hfEq, hgEq, hζ, (dedekindZetaData K).eventually_gammaFactor_ne_zero 0,
      h₁, self_mem_nhdsWithin] with z hzF hzG hzζ hzγ hz₁ hz₀
    have hz₀' : z ≠ 0 := hz₀
    rw [logDeriv_dedekindXi_eq K hz₀' hz₁ hzγ hzζ, ← hzF, ← hzG, hordζ, hordγ]
    simp only [sub_zero, WithTop.untop₀_coe, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      div_eq_mul_inv]
    rw [← hrank]
    ring)
  simpa [sub_eq_add_neg] using heq

/-- **`ξ_K′/ξ_K` at `1`**: `γ_K + Γ_K′/Γ_K(1) + ½ log |d| + 1`, `γ_K` the Euler–Kronecker
constant. Adapted from TauCeti's private `logDeriv_clearedCompletion_one`. -/
theorem logDeriv_dedekindXi_one_eq :
    logDeriv (dedekindXi K) 1 = (eulerKroneckerConstant K : ℂ) +
      logDeriv (dedekindZetaData K).gammaFactor 1 + (Real.log |(discr K : ℝ)| : ℂ) / 2 + 1 := by
  have hγ := dedekindZetaData_gammaFactor_ne_zero K (s := 1) (by norm_num)
  have hG := (dedekindZetaData K).analyticAt_gammaFactor hγ
  have hF := analyticAt_logDeriv_dedekindZetaPoleRemoved_one K
  have hX := ((differentiable_dedekindXi K).analyticAt 1).logDeriv (dedekindXi_one_ne_zero K)
  have hmζ := meromorphic_dedekindZetaC K 1
  have hζ := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmζ).mp
    (by simp [meromorphicOrderAt_dedekindZetaC_one])
  have hcont : ContinuousAt (fun z : ℂ ↦ logDeriv (dedekindZetaPoleRemoved K) z +
      logDeriv (dedekindZetaData K).gammaFactor z + (Real.log |(discr K : ℝ)| : ℂ) / 2 +
        z⁻¹) 1 := by
    have := hF.continuousAt
    have := (hG.logDeriv hγ).continuousAt
    fun_prop (disch := norm_num)
  have heq := hX.continuousAt.eq_of_eventuallyEq_nhdsNE hcont (by
    filter_upwards [logDeriv_dedekindZetaC_sub_order_eventuallyEq K, hζ,
      (hG.continuousAt.eventually_ne hγ).filter_mono nhdsWithin_le_nhds,
      (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hzF hzζ hzγ hz₀ hz₁
    have hz₁' : z ≠ 1 := hz₁
    rw [logDeriv_dedekindXi_eq K hz₀ hz₁' hzγ hzζ, ← hzF,
      meromorphicOrderAt_dedekindZetaC_one]
    simp only [WithTop.untop₀_coe, Int.cast_neg, Int.cast_one, div_eq_mul_inv]
    ring)
  simpa [logDeriv_dedekindZetaPoleRemoved_one] using heq

/-! ### The finite part of `ζ_K′/ζ_K` at `0` -/

/-- **The constant term of `ζ_K′/ζ_K` at `s = 0`**:
`FP_{s=0} ζ_K′/ζ_K = n (γ + log 2π) − log |d_K| − γ_K`, `n = [K : ℚ]`, `γ` Euler's constant and
`γ_K` the Euler–Kronecker constant of `K`. For `K = ℚ` it is `ζ′(0)/ζ(0) = log 2π`. -/
theorem logDerivFinitePart_dedekindZetaC_zero :
    logDerivFinitePart (dedekindZetaC K) 0 =
      (Module.finrank ℚ K : ℂ) * ((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * Real.pi)) -
        (Real.log |(NumberField.discr K : ℝ)| : ℂ) -
          (NumberField.eulerKroneckerConstant K : ℂ) := by
  have h := logDeriv_dedekindXi_zero_add_one K
  rw [logDeriv_dedekindXi_zero_eq, logDeriv_dedekindXi_one_eq,
    logDerivFinitePart_dedekindZetaData_gammaFactor_zero_eq,
    logDeriv_dedekindZetaData_gammaFactor_one_eq] at h
  have hn : (Module.finrank ℚ K : ℂ) = nrRealPlaces K + 2 * nrComplexPlaces K := by
    exact_mod_cast (card_add_two_mul_card_eq_rank K).symm
  have hlog : (Real.log (2 * Real.pi) : ℂ) = Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
    push_cast
    ring
  rw [hn]
  linear_combination h - (nrRealPlaces K : ℂ) * hlog

end Dedekind

end TauTrack.ExplicitFormula
