module

public import TauTrack.LatticeLadder.SigmaThree
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Ramanujan's identity for `Σ σ(n)xⁿ`

`ramanujan_sigma : RamanujanSigma`, that is `6·θS = S − 12·S² + 5·S₃` in `ℤ⟦X⟧`, with
`S = Σ σ(n)xⁿ`, `S₃ = Σ σ₃(n)xⁿ`, `θ = x·d/dx`; coefficient by coefficient,
`12·Σ_{j=1}^{n−1} σ(j)σ(n−j) = 5σ₃(n) − (6n − 1)σ(n)`.

The identity is Mathlib's, read on coefficients. Mathlib proves Ramanujan's formula
`D E₂ = (E₂² − E₄)/12` for functions on the upper half-plane
(`Derivative.normalizedDerivOfComplex_E₂`, S. Lee, `RamanujanFormula.lean`) and gives the
q-expansions `E₂ = 1 − 24·Σσ(n)qⁿ` (`EisensteinSeries.hasSum_qExpansion_E2`) and
`E₄ = 1 + 240·Σσ₃(n)qⁿ` (`EisensteinSeries.E_qExpansion_coeff`). Here:

* `hasSum_D_E2`: the q-series of `D E₂`, by differentiating term by term
  (`Complex.hasSum_deriv_of_summable_norm`);
* `hasSum_E2_sq`: the q-series of `E₂²`, a Cauchy product;
* `ramanujan_coeff`: the resulting series sums to `0` at every point, so every coefficient is `0`
  (`ModularFormClass.qExpansion_coeff_unique`, applied to the zero form);
* `ramanujan_sigma`: the same over `ℤ`.

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I σ
open Complex Finset Filter EisensteinSeries ModularForm
open scoped Real Topology ArithmeticFunction.sigma MatrixGroups Derivative

namespace TauTrack.LatticeLadder

/-- `q = e^{2πiw}`. -/
noncomputable def qq (w : ℂ) : ℂ := cexp (2 * π * I * w)

theorem qq_eq_qParam (w : ℂ) : qq w = Function.Periodic.qParam 1 w := by
  simp [qq, Function.Periodic.qParam]

theorem norm_qq (w : ℂ) : ‖qq w‖ = Real.exp (-2 * π * w.im) := by
  rw [qq_eq_qParam, Function.Periodic.norm_qParam, div_one]

theorem hasDerivAt_qq (w : ℂ) : HasDerivAt qq (2 * π * I * qq w) w := by
  have h : HasDerivAt (fun w : ℂ ↦ 2 * π * I * w) (2 * π * I) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * π * I)
  have h2 := h.cexp
  have e : cexp (2 * π * I * w) * (2 * π * I) = 2 * π * I * qq w := by
    unfold qq
    ring
  rw [e] at h2
  exact h2

/-- The coefficients of `E₂ = 1 − 24·Σ σ(n)qⁿ`. -/
noncomputable def cE2 (m : ℕ) : ℂ := if m = 0 then 1 else -24 * σ 1 m

/-- The coefficients of `E₄ = 1 + 240·Σ σ₃(n)qⁿ`. -/
noncomputable def cE4 (m : ℕ) : ℂ := if m = 0 then 1 else 240 * σ 3 m

theorem hasSum_E2 (τ : ℍ) : HasSum (fun m : ℕ ↦ cE2 m * qq τ ^ m) (E2 τ) := by
  simpa [cE2, qq] using EisensteinSeries.hasSum_qExpansion_E2 (z := τ)

theorem hasSum_E4 (τ : ℍ) : HasSum (fun m : ℕ ↦ cE4 m * qq τ ^ m) (E₄ τ) := by
  have h := ModularForm.hasSum_qExpansion (f := E₄) one_pos
    one_mem_strictPeriods_SL τ
  have hb : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    norm_num
  convert h using 2 with m
  rw [qq_eq_qParam, EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide), cE4]
  split_ifs
  · rfl
  · rw [hb]
    push_cast
    norm_num

/-- The q-series of `D E₂`, term by term. -/
theorem hasSum_D_E2 (τ : ℍ) : HasSum (fun m : ℕ ↦ (m : ℂ) * cE2 m * qq τ ^ m) (D E2 τ) := by
  set ε := τ.im / 2 with hε
  have hεpos : 0 < ε := half_pos τ.im_pos
  set U : Set ℂ := {w : ℂ | ε < w.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : (τ : ℂ) ∈ U := half_lt_self τ.im_pos
  let τ' : ℍ := ⟨ε * I, by simpa using hεpos⟩
  have hu : Summable fun m : ℕ ↦ ‖cE2 m‖ * Real.exp (-2 * π * ε) ^ m := by
    have h := (hasSum_E2 τ').summable.norm
    simp only [norm_mul, norm_pow, norm_qq] at h
    convert h using 4
    simp [τ']
  have hdiff (m : ℕ) : DifferentiableOn ℂ (fun w : ℂ ↦ cE2 m * qq w ^ m) U := fun w _ ↦
    (((hasDerivAt_qq w).pow m).const_mul _).differentiableAt.differentiableWithinAt
  have hle (m : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖cE2 m * qq w ^ m‖ ≤ ‖cE2 m‖ * Real.exp (-2 * π * ε) ^ m := by
    rw [norm_mul, norm_pow, norm_qq]
    have : ε < w.im := hw
    have := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 2 * π)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (by linarith)) m) (norm_nonneg _)
  have hev : E2 ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun w : ℂ ↦ ∑' m : ℕ, cE2 m * qq w ^ m := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (hasSum_E2 ⟨w, hw⟩).tsum_eq.symm
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq]
  convert (hasSum_deriv_of_summable_norm hu hdiff hU hle hτU).mul_left (2 * π * I)⁻¹ using 2 with m
  have hd : deriv (fun w : ℂ ↦ cE2 m * qq w ^ m) (τ : ℂ) = _ :=
    (((hasDerivAt_qq (τ : ℂ)).pow m).const_mul (cE2 m)).deriv
  rw [hd]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- The q-series of `E₂²`. -/
theorem hasSum_E2_sq (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (∑ kl ∈ antidiagonal m, cE2 kl.1 * cE2 kl.2) * qq τ ^ m) (E2 τ ^ 2) := by
  have hn : Summable fun m : ℕ ↦ ‖cE2 m * qq τ ^ m‖ := (hasSum_E2 τ).summable.norm
  have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn
  have h2 := (summable_norm_sum_mul_antidiagonal_of_summable_norm hn hn).of_norm
  rw [(hasSum_E2 τ).tsum_eq] at h1
  have h3 := h2.hasSum
  rw [← h1, ← sq] at h3
  convert h3 using 2 with m
  rw [sum_mul]
  refine sum_congr rfl fun kl hkl ↦ ?_
  rw [← mem_antidiagonal.mp hkl, pow_add]
  ring

/-- **Ramanujan's identity on coefficients**, over `ℂ`. -/
theorem ramanujan_coeff (m : ℕ) :
    (m : ℂ) * cE2 m = 12⁻¹ * ((∑ kl ∈ antidiagonal m, cE2 kl.1 * cE2 kl.2) - cE4 m) := by
  set c : ℕ → ℂ := fun m ↦
    (m : ℂ) * cE2 m - 12⁻¹ * ((∑ kl ∈ antidiagonal m, cE2 kl.1 * cE2 kl.2) - cE4 m) with hc
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam 1 τ ^ m)
      ((0 : ModularForm 𝒮ℒ 0) τ) := by
    intro τ
    have hR : D E2 τ = 12⁻¹ * (E2 τ ^ 2 - E₄ τ) := by
      have := congrFun Derivative.normalizedDerivOfComplex_E₂ τ
      simpa using this
    have h := (hasSum_D_E2 τ).sub (((hasSum_E2_sq τ).sub (hasSum_E4 τ)).mul_left 12⁻¹)
    rw [hR, sub_self] at h
    convert h using 2 with m
    · rw [← qq_eq_qParam, smul_eq_mul, hc]
      ring
  have h0 := ModularFormClass.qExpansion_coeff_unique one_pos
    one_mem_strictPeriods_SL hsum m
  have hz : (UpperHalfPlane.qExpansion 1 ((0 : ModularForm 𝒮ℒ 0) : ℍ → ℂ)).coeff m = 0 := by
    rw [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
    simp
  rw [hz] at h0
  exact sub_eq_zero.mp h0

open PowerSeries in
/-- **Ramanujan's identity for `S = Σ σ(n)xⁿ`**: `6·θS = S − 12·S² + 5·S₃`. -/
theorem ramanujan_sigma : RamanujanSigma := by
  unfold RamanujanSigma
  ext m
  have hs : ∀ n : ℕ, coeff n sigmaS = ((σ 1 n : ℕ) : ℤ) := fun n ↦ by
    rw [coeff_sigmaS, ArithmeticFunction.sigma_one_apply]
    push_cast
    rfl
  have hs3 : coeff m sigma3S = ((σ 3 m : ℕ) : ℤ) := by
    rw [coeff_sigma3S, ArithmeticFunction.sigma_apply]
    push_cast
    rfl
  have hcast : ∀ n : ℕ, cE2 n = (if n = 0 then 1 else 0) - 24 * ((σ 1 n : ℕ) : ℂ) := fun n ↦ by
    unfold cE2
    split_ifs with h
    · simp [h]
    · ring
  have key := ramanujan_coeff m
  have hconv : (∑ kl ∈ antidiagonal m, cE2 kl.1 * cE2 kl.2) =
      (if m = 0 then 1 else 0) - 48 * ((σ 1 m : ℕ) : ℂ) +
        576 * ∑ kl ∈ antidiagonal m, ((σ 1 kl.1 : ℕ) : ℂ) * ((σ 1 kl.2 : ℕ) : ℂ) := by
    simp only [hcast]
    have e : ∀ kl : ℕ × ℕ, ((if kl.1 = 0 then (1 : ℂ) else 0) - 24 * ((σ 1 kl.1 : ℕ) : ℂ)) *
        ((if kl.2 = 0 then (1 : ℂ) else 0) - 24 * ((σ 1 kl.2 : ℕ) : ℂ)) =
        (if kl.1 = 0 then (1 : ℂ) else 0) * (if kl.2 = 0 then (1 : ℂ) else 0)
        - 24 * ((if kl.1 = 0 then (1 : ℂ) else 0) * ((σ 1 kl.2 : ℕ) : ℂ))
        - 24 * (((σ 1 kl.1 : ℕ) : ℂ) * (if kl.2 = 0 then (1 : ℂ) else 0))
        + 576 * (((σ 1 kl.1 : ℕ) : ℂ) * ((σ 1 kl.2 : ℕ) : ℂ)) := fun kl ↦ by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hl : ∀ f : ℕ → ℂ, ∑ kl ∈ antidiagonal m, (if kl.1 = 0 then (1 : ℂ) else 0) * f kl.2 =
        f m := fun f ↦ by
      have h := coeff_mul m (1 : ℂ⟦X⟧) (PowerSeries.mk f)
      rw [one_mul, coeff_mk] at h
      refine (sum_congr rfl fun kl _ ↦ ?_).trans h.symm
      rw [coeff_one, coeff_mk]
    have hr : ∀ f : ℕ → ℂ, ∑ kl ∈ antidiagonal m, f kl.1 * (if kl.2 = 0 then (1 : ℂ) else 0) =
        f m := fun f ↦ by
      have h := coeff_mul m (PowerSeries.mk f) (1 : ℂ⟦X⟧)
      rw [mul_one, coeff_mk] at h
      refine (sum_congr rfl fun kl _ ↦ ?_).trans h.symm
      rw [coeff_one, coeff_mk]
    have a1 := hl fun n ↦ if n = 0 then (1 : ℂ) else 0
    have a2 := hl fun n ↦ ((σ 1 n : ℕ) : ℂ)
    have a3 := hr fun n ↦ ((σ 1 n : ℕ) : ℂ)
    beta_reduce at a1 a2 a3
    rw [a1, a2, a3]
    ring
  rw [hconv] at key
  have hfin : (6 * (m : ℂ) * ((σ 1 m : ℕ) : ℂ)) = ((σ 1 m : ℕ) : ℂ) -
      12 * ∑ kl ∈ antidiagonal m, ((σ 1 kl.1 : ℕ) : ℂ) * ((σ 1 kl.2 : ℕ) : ℂ) +
        5 * ((σ 3 m : ℕ) : ℂ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm' : m ≠ 0 := hm.ne'
      simp only [hcast, cE4, hm', ite_false] at key
      linear_combination (-1 / 4 : ℂ) * key
  rw [coeff_C_mul, coeff_thetaD, map_add, map_sub, coeff_C_mul, coeff_C_mul, sq, coeff_mul, hs,
    hs3]
  simp only [hs]
  have : ((6 * ((m : ℤ) * ((σ 1 m : ℕ) : ℤ)) : ℤ) : ℂ) = (((σ 1 m : ℕ) : ℤ) -
      12 * ∑ kl ∈ antidiagonal m, ((σ 1 kl.1 : ℕ) : ℤ) * ((σ 1 kl.2 : ℕ) : ℤ) +
        5 * ((σ 3 m : ℕ) : ℤ) : ℤ) := by
    push_cast
    linear_combination hfin
  exact_mod_cast this

end TauTrack.LatticeLadder
