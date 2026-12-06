module

public import TauTrack.RankinSelberg.Unfolding
public import Mathlib.NumberTheory.ModularForms.Bounds
public import TauTrack.Haberland.PeterssonPlane
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Nonnegative integrals over subsets of `ℍ` in coordinates, and the strip

The `ℝ≥0∞`-valued analogue of `Haberland/PeterssonPlane.lean`: for measurable `G : ℍ → ℝ≥0∞`
and measurable `D ⊆ ℍ`,

`∫⁻_D G dμ = ∫⁻_{(x, y) ∈ D} G(x + iy) / y² dx dy`   (`lintegral_upperHalfPlane`),

and the strip `{0 ≤ Re z < 1}` is `[0, 1) × (0, ∞)` in coordinates (`toC_preimage_strip`).

For a cusp form `f = ∑ aₙ qⁿ` of weight `k` and period `1`, and `s = σ + k − 1 > 0`
(`lintegral_strip_eq_tsum`),

`∫_{strip} |f|² yᵏ y^σ dμ = ∑ₙ |aₙ|² (4πn)^{−s} Γ(s)`:

the integral in `x` is Parseval's identity for `q`-expansions (Mathlib's
`UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp`), the integral in `y` is the Gamma
integral.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, step 5).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open scoped ENNReal NNReal MatrixGroups

namespace TauTrack.RankinSelberg

open TauTrack.Haberland

/-- **Nonnegative integrals over subsets of `ℍ` as plane integrals.** -/
theorem lintegral_upperHalfPlane (G : ℍ → ℝ≥0∞) (hG : Measurable G) {D : Set ℍ}
    (hD : MeasurableSet D) :
    ∫⁻ τ in D, G τ = ∫⁻ p in toC ⁻¹' (UpperHalfPlane.coe '' D),
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * G (ofComplex (toC p)) := by
  set H : ℂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((y.im ^ 2)⁻¹) * G (ofComplex y) with hH
  have hDc : MeasurableSet (UpperHalfPlane.coe '' D) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hD
  rw [volume_eq_withDensity, setLIntegral_withDensity_eq_setLIntegral_mul _
    measurable_hypDensity.coe_nnreal_ennreal hG hD]
  have h1 : ∫⁻ τ in D, ((fun z ↦ (hypDensity z : ℝ≥0∞)) * G) τ ∂(volume.comap UpperHalfPlane.coe) =
      ∫⁻ y in UpperHalfPlane.coe '' D, H y := by
    have := measurePreserving_coe.setLIntegral_comp_emb
      UpperHalfPlane.measurableEmbedding_coe H D
    rw [Measure.restrict_restrict hDc,
      inter_eq_self_of_subset_left (image_subset_range _ _)] at this
    rw [← this]
    refine setLIntegral_congr_fun hD fun τ _ ↦ ?_
    simp [hH, hypDensity, ofComplex_apply, ENNReal.ofReal]
  rw [h1]
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) H (UpperHalfPlane.coe '' D)
  have hpre : (Complex.measurableEquivRealProd.symm) ⁻¹' (UpperHalfPlane.coe '' D) =
      toC ⁻¹' (UpperHalfPlane.coe '' D) := by
    ext p
    simp [toC_eq_symm]
  rw [← h2, hpre]
  refine setLIntegral_congr_fun (hDc.preimage toC.continuous.measurable) fun p _ ↦ ?_
  simp [hH, toC_eq_symm]

/-- The strip in coordinates. -/
theorem toC_preimage_strip :
    toC ⁻¹' (UpperHalfPlane.coe '' strip) = Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by
  ext p
  simp only [mem_preimage, mem_image, strip, mem_ofPred_eq, mem_prod, mem_Ico, mem_Ioi]
  constructor
  · rintro ⟨τ, ⟨h0, h1⟩, hτ⟩
    have hre : τ.re = p.1 := by simpa [toC_apply] using congrArg Complex.re hτ
    have him : τ.im = p.2 := by simpa [toC_apply] using congrArg Complex.im hτ
    exact ⟨⟨hre ▸ h0, hre ▸ h1⟩, him ▸ τ.im_pos⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨⟨toC p, by simpa [toC_apply] using h2⟩, ⟨?_, ?_⟩, rfl⟩
    · simpa [toC_apply] using h0
    · simpa [toC_apply] using h1

open scoped Real

/-- **The `y`-integral**: `∫₀^∞ c y^{a−1} e^{−ry} dy = c r^{−a} Γ(a)`, as a nonnegative integral. -/
theorem lintegral_rpow_mul_exp {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 ≤ c) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (c * (y ^ (a - 1) * Real.exp (-(r * y)))) =
      ENNReal.ofReal (c * ((1 / r) ^ a * Real.Gamma a)) := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * Real.exp (-(r * y))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := r)
      (by linarith) one_pos hr
    refine this.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul c)]
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
  exact mul_nonneg hc (mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_pos _).le)

/-- The point `x + iy` of `ℍ`. -/
def pt (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ := ⟨x + y * I, by simpa using hy⟩

theorem coe_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : (pt x hy : ℂ) = x + y * I := rfl

variable {k : ℤ}

/-- **Parseval along a horizontal line** (Mathlib's
`UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp`, for forms of period `1`):
`∑ |aₙ|² e^{−4πny} = ∫₀¹ |f(x + iy)|² dx`. -/
theorem hasSum_norm_sq_horizontal {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (f : ModularForm Γ k) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n‖ ^ 2 * Real.exp (-(4 * π * n * y)))
      (∫ x in Ioc (0 : ℝ) 1, ‖f (pt x hy)‖ ^ 2) := by
  have h := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hy
  simp only [div_one, inv_one, one_mul] at h
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  convert h using 3 with x
  rfl

theorem continuousOn_comp_ofComplex {Γ : Subgroup (GL (Fin 2) ℝ)} (f : ModularForm Γ k) :
    ContinuousOn (fun z ↦ f (ofComplex z)) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).continuousOn

theorem ofComplex_toC {p : ℝ × ℝ} (hp : 0 < p.2) : ofComplex (toC p) = pt p.1 hp := by
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos (by simpa [toC_apply] using hp), coe_pt]
  simp [toC_apply]

theorem im_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : (pt x hy).im = y := by
  change ((x : ℂ) + y * I).im = y
  simp

/-- **The strip integral of `|f|² yᵏ · y^σ`**: for a cusp form `f` of weight `k` with period `1`
(for an arithmetic `Γ` with `1 ∈ Γ.strictPeriods`) and
`s = σ + k − 1 > 0`,

`∫_{strip} |f|² yᵏ y^σ dμ = ∑ₙ |aₙ|² (4πn)^{−s} Γ(s)`. -/
theorem lintegral_strip_eq_tsum {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (f : CuspForm Γ k) {σ : ℝ}
    (hs : 0 < σ + k - 1) :
    ∫⁻ z in strip, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * imPow σ z =
      ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        ((1 / (4 * π * n)) ^ (σ + k - 1) * Real.Gamma (σ + k - 1))) := by
  set s : ℝ := σ + k - 1 with hs_def
  set F : ModularForm Γ k := (f : ModularForm Γ k) with hFdef
  have hFf : ∀ z, F z = f z := fun _ ↦ rfl
  have hFq : qExpansion 1 ⇑F = qExpansion 1 ⇑f := rfl
  -- measurability of the integrand on `ℍ`
  have hcont : Continuous fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k :=
    ((ModularFormClass.continuous f).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.zpow₀ k fun z ↦ Or.inl z.im_ne_zero)
  have hGm : Measurable fun z : ℍ ↦ ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * imPow σ z :=
    (ENNReal.measurable_ofReal.comp hcont.measurable).mul
      (ENNReal.measurable_ofReal.comp (UpperHalfPlane.continuous_im.measurable.pow_const σ))
  rw [lintegral_upperHalfPlane _ hGm measurableSet_strip, toC_preimage_strip]
  -- the integrand in coordinates
  set Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖f (ofComplex (toC p))‖ ^ 2) * ENNReal.ofReal (p.2 ^ (s - 1)) with hΦ
  have hint : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * (ENNReal.ofReal (‖f (ofComplex (toC p))‖ ^ 2 *
        (ofComplex (toC p)).im ^ k) * imPow σ (ofComplex (toC p))) = Φ p := by
    rintro p ⟨-, hp⟩
    have hp' : (0 : ℝ) < p.2 := hp
    have him : (ofComplex (toC p)).im = p.2 := by rw [ofComplex_toC hp', im_pt]
    have hb : 0 ≤ ‖f (ofComplex (toC p))‖ ^ 2 * p.2 ^ k :=
      mul_nonneg (sq_nonneg _) (zpow_nonneg hp'.le _)
    rw [imPow, him, hΦ]
    beta_reduce
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg p.2)),
      ← ENNReal.ofReal_mul (sq_nonneg ‖f (ofComplex (toC p))‖)]
    congr 1
    rw [← Real.rpow_intCast, hs_def]
    have h2 : (p.2 ^ 2)⁻¹ = p.2 ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hp'.le, Real.rpow_two]
    rw [h2]
    have : p.2 ^ (σ + (k : ℝ) - 1 - 1) = p.2 ^ (-2 : ℝ) * p.2 ^ (k : ℝ) * p.2 ^ σ := by
      rw [← Real.rpow_add hp', ← Real.rpow_add hp']
      ring_nf
    rw [this]
    ring
  rw [setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) hint]
  -- measurability of `Φ` on the product set
  have hset : MeasurableSet (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := measurableSet_Ico.prod measurableSet_Ioi
  have hmaps : MapsTo toC (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) {z : ℂ | 0 < z.im} := by
    rintro p ⟨-, hp⟩
    simpa [toC_apply] using hp
  have hA : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f (ofComplex (toC p))‖ ^ 2)
      (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
    (((continuousOn_comp_ofComplex F).comp toC.continuous.continuousOn hmaps).norm).pow 2
  have hB : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (s - 1)) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
    continuous_snd.continuousOn.rpow_const fun p hp ↦ Or.inl (ne_of_gt hp.2)
  have hΦm : AEMeasurable Φ ((volume.prod volume).restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn hA).aemeasurable hset).mul
      ((ENNReal.continuous_ofReal.comp_continuousOn hB).aemeasurable hset)
  rw [Measure.volume_eq_prod, setLIntegral_prod Φ hΦm,
    lintegral_lintegral_swap (by rw [Measure.prod_restrict]; exact hΦm)]
  -- the inner integral, for fixed `y > 0`
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ico (0 : ℝ) 1, Φ (x, y) =
      ENNReal.ofReal (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (s - 1) * Real.exp (-(4 * π * n * y)))) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    have hpt : ∀ x : ℝ, Φ (x, y) =
        ENNReal.ofReal (‖F (pt x hy')‖ ^ 2) * ENNReal.ofReal (y ^ (s - 1)) := by
      intro x
      rw [hΦ]
      beta_reduce
      rw [ofComplex_toC (p := (x, y)) hy']
      rfl
    simp_rw [hpt]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hptc : Continuous fun x : ℝ ↦ pt x hy' := by
      refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr ?_
      change Continuous fun x : ℝ ↦ ((x : ℂ) + y * Complex.I)
      fun_prop
    have hc : Continuous fun x : ℝ ↦ ‖F (pt x hy')‖ ^ 2 :=
      ((ModularFormClass.continuous F).comp hptc).norm.pow 2
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self)
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg _),
      integral_Ico_eq_integral_Ioc, ← (hasSum_norm_sq_horizontal hΓ F hy').tsum_eq,
      ← ENNReal.ofReal_mul (tsum_nonneg fun n ↦ by positivity), ← tsum_mul_right]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [hFq]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  -- exchange the sum and the outer integral
  have hsum : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 *
      (y ^ (s - 1) * Real.exp (-(4 * π * n * y)))) =
      ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        (y ^ (s - 1) * Real.exp (-(4 * π * n * y)))) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    refine ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) ?_
    have h := (hasSum_norm_sq_horizontal hΓ F hy').summable.mul_left (y ^ (s - 1))
    refine h.congr fun n ↦ ?_
    rw [hFq]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hsum,
    lintegral_tsum (f := fun (n : ℕ) (y : ℝ) ↦ ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
      (y ^ (s - 1) * Real.exp (-(4 * π * n * y)))))
      fun n ↦ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (qExpansion 1 f).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero f one_pos hΓ
    simp [h0]
  · have hr : (0 : ℝ) < 4 * π * n := by positivity
    exact lintegral_rpow_mul_exp hs hr (sq_nonneg ‖(qExpansion 1 f).coeff n‖)

end TauTrack.RankinSelberg
