module

public import TauTrack.Haberland.BoundaryGreen
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
# Integrals over the fundamental domain as plane integrals

Mathlib's invariant measure on `ℍ` is `dx dy / y²`: the pull-back of Lebesgue measure on `ℂ`
with density `1 / y²` (`UpperHalfPlane.volume_def`). This file moves integrals over measurable
sets `D ⊆ ℍ` to integrals over the corresponding sets of `ℝ × ℝ`:

`∫_D F dμ = ∫_{(x, y) ∈ D} F(x + iy) / y² dx dy`   (`setIntegral_upperHalfPlane`),

with the same statement for integrability (`integrableOn_upperHalfPlane_iff`). For the standard
fundamental domain, the set of `ℝ × ℝ` is `{|x| ≤ 1/2, √(1 − x²) ≤ y}` (`toC_preimage_fd`). The
Petersson product of two cusp forms is then a plane integral of `ḡ f yʷ`
(`setIntegral_fd`; for the Petersson integrand, `setIntegral_areaIntegrand` in `Formula.lean`), the
shape that Green's theorem produces.

Batch S34(c) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm ComplexConjugate NNReal

namespace TauTrack.Haberland

/-- `toC` is the inverse of Mathlib's measurable equivalence `ℂ ≃ ℝ × ℝ`. -/
theorem toC_eq_symm (p : ℝ × ℝ) : toC p = Complex.measurableEquivRealProd.symm p := by
  apply Complex.ext <;> simp [toC_apply]

/-- The density `1 / y²` of the invariant measure. -/
noncomputable def hypDensity (z : ℍ) : ℝ≥0 := Real.toNNReal ((z.im ^ 2)⁻¹)

theorem measurable_hypDensity : Measurable hypDensity :=
  measurable_real_toNNReal.comp ((UpperHalfPlane.continuous_im.pow 2).inv₀
    fun z ↦ pow_ne_zero 2 z.im_ne_zero).measurable

theorem volume_eq_withDensity :
    (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity fun z ↦ hypDensity z := by
  rw [UpperHalfPlane.volume_def]
  congr 1
  funext z
  congr 1
  ext
  simp [hypDensity, Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg z.im)), inv_pow]

theorem hypDensity_smul (z : ℍ) (c : ℂ) : hypDensity z • c = ((z.im ^ 2)⁻¹ : ℂ) * c := by
  rw [NNReal.smul_def, hypDensity, Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg z.im)),
    Complex.real_smul]
  push_cast
  rfl

/-- The coordinate map `ℍ → ℂ` is measure preserving onto its range. -/
theorem measurePreserving_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
  ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩

/-- The plane integrand attached to `F : ℍ → ℂ`. -/
noncomputable def planeIntegrand (F : ℍ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((p.2 ^ 2)⁻¹ : ℂ) * F (ofComplex (toC p))

/-- **Integrals over subsets of `ℍ` as plane integrals.** -/
theorem setIntegral_upperHalfPlane (F : ℍ → ℂ) {D : Set ℍ} (hD : MeasurableSet D) :
    ∫ τ in D, F τ = ∫ p in toC ⁻¹' (UpperHalfPlane.coe '' D), planeIntegrand F p := by
  set H : ℂ → ℂ := fun y ↦ ((y.im ^ 2)⁻¹ : ℂ) * F (ofComplex y) with hH
  have hDc : MeasurableSet (UpperHalfPlane.coe '' D) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hD
  rw [volume_eq_withDensity, setIntegral_withDensity_eq_setIntegral_smul
    measurable_hypDensity F hD]
  have h1 : ∫ τ in D, hypDensity τ • F τ ∂(volume.comap UpperHalfPlane.coe) =
      ∫ y in UpperHalfPlane.coe '' D, H y := by
    have := measurePreserving_coe.setIntegral_preimage_emb
      UpperHalfPlane.measurableEmbedding_coe H (UpperHalfPlane.coe '' D)
    rw [UpperHalfPlane.measurableEmbedding_coe.injective.preimage_image,
      Measure.restrict_restrict hDc,
      inter_eq_self_of_subset_left (image_subset_range _ _)] at this
    rw [← this]
    refine setIntegral_congr_fun hD fun τ _ ↦ ?_
    simp [hH, hypDensity_smul]
  rw [h1]
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) H (UpperHalfPlane.coe '' D)
  have hpre : (Complex.measurableEquivRealProd.symm) ⁻¹' (UpperHalfPlane.coe '' D) =
      toC ⁻¹' (UpperHalfPlane.coe '' D) := by
    ext p
    simp [toC_eq_symm]
  rw [← h2, hpre]
  refine setIntegral_congr_fun (hDc.preimage toC.continuous.measurable) fun p _ ↦ ?_
  simp [hH, planeIntegrand, toC_apply, Complex.mk_eq_add_mul_I]

/-- **Integrability over subsets of `ℍ` as plane integrability.** -/
theorem integrableOn_upperHalfPlane_iff (F : ℍ → ℂ) {D : Set ℍ} (hD : MeasurableSet D) :
    IntegrableOn F D ↔ IntegrableOn (planeIntegrand F) (toC ⁻¹' (UpperHalfPlane.coe '' D)) := by
  set H : ℂ → ℂ := fun y ↦ ((y.im ^ 2)⁻¹ : ℂ) * F (ofComplex y) with hH
  have hDc : MeasurableSet (UpperHalfPlane.coe '' D) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hD
  rw [IntegrableOn, volume_eq_withDensity, restrict_withDensity hD,
    integrable_withDensity_iff_integrable_smul measurable_hypDensity]
  have h1 : Integrable (fun τ ↦ hypDensity τ • F τ)
      ((volume.comap UpperHalfPlane.coe).restrict D) ↔
      IntegrableOn H (UpperHalfPlane.coe '' D) := by
    have := measurePreserving_coe.integrableOn_comp_preimage
      UpperHalfPlane.measurableEmbedding_coe (f := H) (s := UpperHalfPlane.coe '' D)
    rw [UpperHalfPlane.measurableEmbedding_coe.injective.preimage_image, IntegrableOn,
      IntegrableOn,
      Measure.restrict_restrict hDc,
      inter_eq_self_of_subset_left (image_subset_range _ _)] at this
    have hfun : (fun τ ↦ hypDensity τ • F τ) = H ∘ UpperHalfPlane.coe := by
      funext τ
      simp [hH, hypDensity_smul]
    rw [hfun]
    exact this
  rw [h1]
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).integrableOn_comp_preimage
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) (f := H)
    (s := UpperHalfPlane.coe '' D)
  have hpre : (Complex.measurableEquivRealProd.symm) ⁻¹' (UpperHalfPlane.coe '' D) =
      toC ⁻¹' (UpperHalfPlane.coe '' D) := by
    ext p
    simp [toC_eq_symm]
  rw [← h2, hpre]
  refine integrableOn_congr_fun (fun p _ ↦ ?_) (hDc.preimage toC.continuous.measurable)
  simp [hH, planeIntegrand, toC_apply, Complex.mk_eq_add_mul_I]

/-! ## The fundamental domain in coordinates -/

/-- The standard fundamental domain in coordinates: `|x| ≤ 1/2`, `y ≥ √(1 − x²)`. -/
def fdPlane : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ arcHeight p.1 ≤ p.2}

theorem measurableSet_fdPlane : MeasurableSet fdPlane :=
  (measurableSet_Icc.preimage measurable_fst).inter
    (measurableSet_le (continuous_arcHeight.measurable.comp measurable_fst) measurable_snd)

theorem toC_preimage_fd : toC ⁻¹' (UpperHalfPlane.coe '' ModularGroup.fd) = fdPlane := by
  ext p
  simp only [mem_preimage, mem_image, fdPlane, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨τ, ⟨hn, hre⟩, hτ⟩
    have h1 : τ.re = p.1 := by simpa [toC_apply] using congrArg Complex.re hτ
    have h2 : τ.im = p.2 := by simpa [toC_apply] using congrArg Complex.im hτ
    have hpos : 0 < p.2 := h2 ▸ τ.im_pos
    rw [← h1]
    refine ⟨(abs_le.mp hre), ?_⟩
    have hn' : 1 ≤ τ.re ^ 2 + p.2 ^ 2 := by
      rw [← h2]
      simpa [Complex.normSq_apply, pow_two] using hn
    rw [arcHeight, Real.sqrt_le_left hpos.le]
    linarith
  · rintro ⟨hx, hy⟩
    have hx2 : p.1 ^ 2 < 1 := sq_lt_one_of_mem_Icc hx
    have hpos : 0 < p.2 := (arcHeight_pos hx2).trans_le hy
    refine ⟨⟨toC p, by simpa [toC_apply] using hpos⟩, ⟨?_, ?_⟩, rfl⟩
    · have hsq := arcHeight_sq hx2
      have : arcHeight p.1 ^ 2 ≤ p.2 ^ 2 :=
        pow_le_pow_left₀ (arcHeight_pos hx2).le hy 2
      simp only [Complex.normSq_apply, toC_apply]
      simp
      nlinarith
    · simpa [toC_apply, abs_le] using hx

theorem measurableSet_fd : MeasurableSet ModularGroup.fd := by
  have h : ModularGroup.fd = (fun z : ℍ ↦ 1 ≤ Complex.normSq (z : ℂ)) ⁻¹' {True} ∩
      (fun z : ℍ ↦ |z.re| ≤ 1 / 2) ⁻¹' {True} := by
    ext z
    simp [ModularGroup.fd]
  exact (measurableSet_le measurable_const
      (Complex.continuous_normSq.measurable.comp UpperHalfPlane.measurable_coe)).inter
    (measurableSet_le (continuous_abs.measurable.comp
      (Complex.continuous_re.measurable.comp UpperHalfPlane.measurable_coe)) measurable_const)

/-- **Integrals over the fundamental domain as plane integrals.** -/
theorem setIntegral_fd (F : ℍ → ℂ) :
    ∫ τ in ModularGroup.fd, F τ = ∫ p in fdPlane, planeIntegrand F p := by
  rw [setIntegral_upperHalfPlane F measurableSet_fd, toC_preimage_fd]

theorem integrableOn_fd_iff (F : ℍ → ℂ) :
    IntegrableOn F ModularGroup.fd ↔ IntegrableOn (planeIntegrand F) fdPlane := by
  rw [integrableOn_upperHalfPlane_iff F measurableSet_fd, toC_preimage_fd]

end TauTrack.Haberland
