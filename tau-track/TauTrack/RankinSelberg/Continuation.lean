module

public import TauTrack.RankinSelberg.Residue
public import TauTrack.RankinSelberg.Kernel
import Mathlib.Tactic

/-!
# The continuation of the Rankin–Selberg series

For a level-one cusp form `f = ∑ aₙ qⁿ` of weight `k > 0`, `w(z) = |f(z)|² yᵏ` is a kernel in the
sense of `Kernel.lean` (`isKernel_norm_sq`: its moments are bounded by the Rankin–Selberg integral).
So, with `P = ∫_𝒟 w dμ = ⟨f, f⟩` (`rsNorm`, `rsNorm_eq`), the completed Rankin–Selberg function
`Λ_RS` (`rsΛ`) is meromorphic with `Λ_RS(1 − s) = Λ_RS(s)` (`rsΛ_one_sub`) and simple poles at
`0, 1` only (`differentiableAt_rsΛ`), with residues `∓⟨f, f⟩` (`tendsto_rsΛ_residue_zero`,
`tendsto_rsΛ_residue_one`), and for real `σ > 1`

`Λ_RS(σ) = π^{−σ} Γ(σ) ζ(2σ) · 2 Γ(s) (4π)^{−s} ∑ |aₙ|² n^{−s}`,  `s = σ + k − 1`

(`rsΛ_ofReal`), which continues `∑ |aₙ|² n^{−s}` to the complex plane.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, the continuation).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Filter Topology EisensteinSeries Asymptotics
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-! ## `|f|² yᵏ` is a kernel -/

theorem continuous_norm_sq_mul (f : CuspForm 𝒮ℒ k) :
    Continuous fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k :=
  ((ModularFormClass.continuous f).norm.pow 2).mul
    (UpperHalfPlane.continuous_im.zpow₀ k fun z ↦ Or.inl z.im_ne_zero)

theorem norm_sq_mul_nonneg (f : CuspForm 𝒮ℒ k) (z : ℍ) : 0 ≤ ‖f z‖ ^ 2 * z.im ^ k :=
  mul_nonneg (sq_nonneg _) (zpow_nonneg z.im_pos.le _)

/-- **Moments**: `∫_𝒟 |f|² yᵏ y^σ dμ < ∞` for `σ > 1` (bounded by the Rankin–Selberg integral). -/
theorem integrableOn_mul_im_rpow (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k * z.im ^ σ) fdo := by
  have hfin : ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (z.im ^ σ) ≠ ∞ :=
    ne_top_of_le_ne_top (lintegral_ne_top_of_one_lt hk f hσ)
      (lintegral_mono fun z ↦ by gcongr; exact im_rpow_le_coprimeEisenstein hσ z)
  have hm : Measurable fun z : ℍ ↦
      ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (z.im ^ σ) :=
    (ENNReal.measurable_ofReal.comp (continuous_norm_sq_mul f).measurable).mul
      (ENNReal.measurable_ofReal.comp
        (UpperHalfPlane.continuous_im.measurable.pow_const σ))
  refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).congr
    (Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_sq_mul_nonneg f z),
    ENNReal.toReal_ofReal (Real.rpow_nonneg z.im_pos.le _)]


/-- **`|f|² yᵏ` is a Rankin–Selberg kernel.** -/
theorem isKernel_norm_sq (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    IsKernel fun z ↦ ‖f z‖ ^ 2 * z.im ^ k :=
  ⟨continuous_norm_sq_mul f, norm_sq_mul_nonneg f,
    fun _ hσ ↦ integrableOn_mul_im_rpow hk f (by linarith)⟩

/-- `P = ∫_𝒟 |f|² yᵏ dμ` (`= ⟨f, f⟩`, `toReal_lintegral_fdo_eq`). -/
noncomputable def rsNorm (f : CuspForm 𝒮ℒ k) : ℝ := ∫ z in fdo, ‖f z‖ ^ 2 * z.im ^ k

theorem rsNorm_eq (f : CuspForm 𝒮ℒ k) : rsNorm f = (peterssonInner k fd f f).re := by
  rw [rsNorm, ← toReal_lintegral_fdo_eq, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (norm_sq_mul_nonneg f)) (continuous_norm_sq_mul f).aestronglyMeasurable]

/-! ## The completed Rankin–Selberg function -/

/-- **The completed Rankin–Selberg function** `Λ_RS(s)`, meromorphic on `ℂ`. -/
noncomputable def rsΛ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ :=
  kernelΛ (isKernel_norm_sq hk f) s

/-- `Λ_RS(s) + P/s + P/(1 − s)`, entire. -/
noncomputable def rsΛ₀ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ :=
  kernelΛ₀ (isKernel_norm_sq hk f) s

/-- **The functional equation** `Λ_RS(1 − s) = Λ_RS(s)`. -/
theorem rsΛ_one_sub (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    rsΛ hk f (1 - s) = rsΛ hk f s :=
  kernelΛ_one_sub _ s

theorem differentiable_rsΛ₀ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) : Differentiable ℂ (rsΛ₀ hk f) :=
  differentiable_kernelΛ₀ _

theorem rsΛ_eq_sub (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    rsΛ hk f s = rsΛ₀ hk f s - rsNorm f / s - rsNorm f / (1 - s) :=
  kernelΛ_eq_sub _ s

/-- `Λ_RS` is holomorphic away from `s = 0, 1`. -/
theorem differentiableAt_rsΛ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : DifferentiableAt ℂ (rsΛ hk f) s :=
  differentiableAt_kernelΛ _ hs0 hs1

/-- **The residue at `s = 1` is `P = ⟨f, f⟩`.** -/
theorem tendsto_rsΛ_residue_one (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℂ ↦ (s - 1) * rsΛ hk f s) (𝓝[≠] 1) (𝓝 (rsNorm f : ℂ)) :=
  tendsto_kernelΛ_residue_one _

/-- The residue at `s = 0` is `−P`. -/
theorem tendsto_rsΛ_residue_zero (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℂ ↦ s * rsΛ hk f s) (𝓝[≠] 0) (𝓝 (-(rsNorm f : ℂ))) :=
  tendsto_kernelΛ_residue_zero _

/-- **`Λ_RS` at real `σ > 1`**: `Λ_RS(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2Γ(s)(4π)^{−s} ∑ |aₙ|² n^{−s}`,
`s = σ + k − 1`. -/
theorem rsΛ_ofReal (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    rsΛ hk f σ = ((π ^ (-σ) * Real.Gamma σ * (∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) *
      (2 * gammaFactor (σ + k - 1) *
        ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1))) : ℝ) : ℂ) := by
  rw [rsΛ, kernelΛ_ofReal _ hσ, toReal_lintegral_eq hk f hσ]

end TauTrack.RankinSelberg
