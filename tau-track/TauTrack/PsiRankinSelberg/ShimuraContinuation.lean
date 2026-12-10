module

public import TauTrack.PsiRankinSelberg.ShimuraKernel

/-!
# Continuation of the Shimura integral for `f₁ ⊗ f₂`

S69 stage 5(b) (`docs/S69-RANKIN-SELBERG-P.md`). Let `H = f₁ f̄₂ y³` (`PairingWeight.pairing`)
and `D₁₄₄` TauCeti's fundamental domain for `Γ̄₀(144)` (`ShimuraUnfold.domainN`). For a weight
`φ` on `(ℤ/144)²` put

  `Θ_I(φ, t) = ∫_{D₁₄₄} H(z) y^{−1} G_φ(144z, t) dμ`   (`shimuraTheta`),

with `G_φ` stage 3's theta function (`TwistFE.thetaFE`).

* **Domination** (`lintegral_thetaIntegrand_le`): `D₁₄₄` is the union of the translates
  `γ_q 𝒟ᵒ` over the `Γ̄₀(144)`-cosets (`cosetLift`), and on each translate the theta bound of
  `ShimuraKernel` and `2ab ≤ a² + b²` give
  `∫_{D₁₄₄} |H y^{−1} G_φ(144z, t)| dμ ≤ (Σ|φ|) 144 (πt)^{−1/2} Φ_K(t/(2·144²))`, where `Φ_K` is the
  theta function of the level-one kernel `K(w) = Σ_q (|f₁|² y² + |f₂|² y³)(γ_q w)`
  (`shimuraKernel`, a kernel by cusp decay at every cusp: `isKernel_shimuraKernel`).
* Hence `Θ_I` decays faster than every power (`isBigO_shimuraTheta`), is locally integrable
  (`locallyIntegrableOn_shimuraTheta`), and inherits `Θ_I(φ, 1/x) = 144^{−1} x² Θ_I(φ', x)` from
  `G_φ` (`shimuraTheta_inv`), with `φ'` the symplectic Fourier transform.
* `shimuraFEPair`: a strong `WeakFEPair`, weight `2`, root number `144^{−1}`. Its completion
  `Λ_I(φ, s)` (`shimuraΛ`) is **entire** (`differentiable_shimuraΛ`) with **the functional
  equation `Λ_I(φ, 2 − s) = 144^{−1} Λ_I(φ', s)`** (`shimuraΛ_two_sub`).
* **Fubini** (`shimuraΛ_eq_integral`): for `Re s > 3/2`,
  `Λ_I(φ, s) = ∫_{D₁₄₄} H(z) y^{−1} Λ_φ(144z, s) dμ`; the Mellin weight is dominated by a
  rescaled `t^{σ−3/2} Φ_K(t)` (`integrableOn_mellin_bound`).
* **The Dirichlet side** (`shimuraΛ_eta_eq`): for `φ_η(c, d) = η(d)` (`etaWeight`) and
  `Re s > 5/2`, with stage 4,

    `Λ_I(φ_η, s) = 144^{2s} π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ \bar bₙ (4πn)^{−(s+1)} Γ(s + 1)`.

  So the right side continues to an entire function of `s`. The dual side `Λ_I(φ_η', s)` is
  stage 5(c).
-/

@[expose] public section

open Complex MeasureTheory Filter Asymptotics UpperHalfPlane Set
open CongruenceSubgroup ModularGroup
open scoped Real ComplexConjugate ENNReal Topology MatrixGroups ModularForm Pointwise

namespace TauTrack.PsiRankinSelberg.ShimuraContinuation

open TauTrack.RankinSelberg TwistTheta TwistFE ShimuraLink ShimuraKernel ShimuraInputs
  ShimuraUnfold UnfoldGamma0 PairingWeight F1Form Eta26Form PrimitiveSplit

/-! ## The cosets of `Γ̄₀(144)` -/

instance : (Gamma0bar 144).FiniteIndex := by
  refine ⟨fun h ↦ ?_⟩
  have hd := Subgroup.index_map_dvd (Gamma0 144) (QuotientGroup.mk'_surjective
    (Subgroup.center SL(2, ℤ)))
  rw [← Gamma0bar, h, zero_dvd_iff] at hd
  exact Subgroup.FiniteIndex.index_ne_zero hd

noncomputable instance : Fintype (PSL(2, ℤ) ⧸ Gamma0bar 144) := Fintype.ofFinite _

/-- A lift to `SL(2, ℤ)`. -/
noncomputable def pslLift (x : PSL(2, ℤ)) : SL(2, ℤ) := Quotient.out x

/-- A lift to `SL(2, ℤ)` of `(q.out)⁻¹`. -/
noncomputable def cosetLift (q : PSL(2, ℤ) ⧸ Gamma0bar 144) : SL(2, ℤ) :=
  pslLift (q.out : PSL(2, ℤ))⁻¹

theorem cosetLift_coe (q : PSL(2, ℤ) ⧸ Gamma0bar 144) :
    ((cosetLift q : SL(2, ℤ)) : PSL(2, ℤ)) = (q.out : PSL(2, ℤ))⁻¹ :=
  QuotientGroup.out_eq' _

theorem setLIntegral_cosetLift (G : ℍ → ℝ≥0∞) (q : PSL(2, ℤ) ⧸ Gamma0bar 144) :
    ∫⁻ z in (q.out : PSL(2, ℤ))⁻¹ • (fdo : Set ℍ), G z = ∫⁻ w in fdo, G (cosetLift q • w) := by
  rw [← cosetLift_coe, ← Set.image_smul,
    ← (measurePreserving_smul ((cosetLift q : SL(2, ℤ)) : PSL(2, ℤ)) volume).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) G fdo]
  rfl

theorem measurableSet_domainN : MeasurableSet (domainN 144) :=
  MeasurableSet.iUnion fun _ ↦ isOpen_fdo.measurableSet.const_smul _

/-! ## The kernel -/

/-- **The level-one kernel** `K(w) = Σ_q (|f₁|² y² + |f₂|² y³)(γ_q w)`. -/
noncomputable def shimuraKernel (w : ℍ) : ℝ :=
  ∑ q, (petAt 2 f1Form (cosetLift q) w + petAt 3 eta26Form (cosetLift q) w)

theorem isKernel_shimuraKernel : IsKernel shimuraKernel :=
  isKernel_finset_sum _ fun _ _ ↦ isKernel_add (isKernel_petAt _ _) (isKernel_petAt _ _)

/-! ## The integrand -/

/-- **The integrated theta integrand** `H(z) y^{−1} G_φ(144z, t)`, `H = f₁ f̄₂ y³`. -/
noncomputable def thetaIntegrand (φ : ZMod 144 × ZMod 144 → ℂ) (t : ℝ) (z : ℍ) : ℂ :=
  pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ * thetaFE (scalePt 144 z) φ t

theorem petAt_two (f : ℍ → ℂ) (γ : SL(2, ℤ)) (w : ℍ) :
    petAt 2 f γ w = (‖f (γ • w)‖ * (γ • w).im) ^ 2 := by
  have hy := (γ • w).im_pos
  simp only [petAt, petersson, zpow_ofNat, norm_mul, Complex.norm_conj, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hy.le]
  ring

theorem petAt_three (f : ℍ → ℂ) (γ : SL(2, ℤ)) (w : ℍ) :
    petAt 3 f γ w = ‖f (γ • w)‖ ^ 2 * (γ • w).im ^ 3 := by
  have hy := (γ • w).im_pos
  simp only [petAt, petersson, zpow_ofNat, norm_mul, Complex.norm_conj, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hy.le]
  ring

/-- **Pointwise bound** on a translate `z = γw`. -/
theorem norm_thetaIntegrand_smul_le (φ : ZMod 144 × ZMod 144 → ℂ) (γ : SL(2, ℤ)) (w : ℍ)
    {t : ℝ} (ht : 0 < t) :
    ‖thetaIntegrand φ t (γ • w)‖ ≤ (∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * t))⁻¹ *
      (petAt 2 f1Form γ w + petAt 3 eta26Form γ w) *
        (epsteinTheta w (t / (2 * (144 : ℕ) ^ 2)) - 1) := by
  set z := γ • w
  have hy := z.im_pos
  have hθ := norm_thetaFE_smul_le (N := 144) φ γ w ht
  rw [scalePt_im] at hθ
  set S := ∑ i, ‖φ i‖
  set E := epsteinTheta w (t / (2 * (144 : ℕ) ^ 2)) - 1
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hE : 0 ≤ E := epsteinTheta_sub_one_nonneg w (by positivity)
  have hpt : 0 < π * t := mul_pos Real.pi_pos ht
  have hsq1 : Real.sqrt ((144 : ℕ) * z.im) = 12 * Real.sqrt z.im := by
    rw [Real.sqrt_mul (by positivity), show Real.sqrt ((144 : ℕ) : ℝ) = 12 by
      rw [show ((144 : ℕ) : ℝ) = 12 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have hsq2 : (Real.sqrt (π * (t / (144 : ℕ))))⁻¹ = 12 * (Real.sqrt (π * t))⁻¹ := by
    rw [show π * (t / (144 : ℕ)) = (π * t) / 12 ^ 2 by push_cast; ring, Real.sqrt_div' _
      (by norm_num : (0 : ℝ) ≤ 12 ^ 2), Real.sqrt_sq (by norm_num), inv_div, div_eq_mul_inv]
  rw [hsq1, hsq2] at hθ
  have hnorm : ‖thetaIntegrand φ t z‖ =
      ‖f1Form z‖ * ‖eta26Form z‖ * z.im ^ 3 * z.im⁻¹ * ‖thetaFE (scalePt 144 z) φ t‖ := by
    simp only [thetaIntegrand, pairing, norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (pow_nonneg hy.le _)]
  rw [hnorm, petAt_two, petAt_three]
  set a := ‖f1Form z‖ * z.im
  set b := ‖eta26Form z‖ * z.im * Real.sqrt z.im
  have hsy : Real.sqrt z.im ^ 2 = z.im := Real.sq_sqrt hy.le
  have hab : 2 * (a * b) ≤ a ^ 2 + ‖eta26Form z‖ ^ 2 * z.im ^ 3 := by
    have h := two_mul_le_add_sq a b
    have hb2 : b ^ 2 = ‖eta26Form z‖ ^ 2 * z.im ^ 3 := by
      simp only [b]
      rw [mul_pow, mul_pow, hsy]
      ring
    linarith
  have hab0 : 0 ≤ a * b := by positivity
  have hc : 0 ≤ S * 144 * (Real.sqrt (π * t))⁻¹ := by positivity
  calc ‖f1Form z‖ * ‖eta26Form z‖ * z.im ^ 3 * z.im⁻¹ * ‖thetaFE (scalePt 144 z) φ t‖
      ≤ ‖f1Form z‖ * ‖eta26Form z‖ * z.im ^ 3 * z.im⁻¹ *
          (S * (12 * Real.sqrt z.im) * (12 * (Real.sqrt (π * t))⁻¹) * E) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
    _ = S * 144 * (Real.sqrt (π * t))⁻¹ * (a * b) * E := by
        simp only [a, b]
        field_simp
        ring
    _ ≤ S * 144 * (Real.sqrt (π * t))⁻¹ * (a ^ 2 + ‖eta26Form z‖ ^ 2 * z.im ^ 3) * E := by
        gcongr
        linarith

/-! ## Measurability -/

theorem measurable_thetaFE_uncurry (φ : ZMod 144 × ZMod 144 → ℂ) :
    Measurable fun x : ℝ × ℍ ↦ thetaFE (scalePt 144 x.2) φ x.1 := by
  unfold thetaFE wTheta
  refine Measurable.tsum fun p ↦ ?_
  have hre : Measurable fun x : ℝ × ℍ ↦ (scalePt 144 x.2).re := by
    simp only [scalePt_re]
    exact measurable_const.mul (UpperHalfPlane.continuous_re.measurable.comp measurable_snd)
  have him : Measurable fun x : ℝ × ℍ ↦ (scalePt 144 x.2).im := by
    simp only [scalePt_im]
    exact measurable_const.mul (UpperHalfPlane.continuous_im.measurable.comp measurable_snd)
  have hqf : Measurable fun x : ℝ × ℍ ↦ qf (scalePt 144 x.2) p.1 p.2 := by
    unfold qf
    exact ((measurable_const.mul hre).add measurable_const).pow_const 2 |>.div him
      |>.add (measurable_const.mul him)
  have hpf : Measurable fun x : ℝ × ℍ ↦ pf (scalePt 144 x.2) p.1 p.2 := by
    unfold pf
    exact (Complex.measurable_ofReal.comp ((measurable_const.mul hre).add measurable_const)).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul him)))
  unfold wTerm
  exact measurable_const.mul (hpf.mul (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp
    ((measurable_const.mul (measurable_fst.div_const _)).mul hqf))))

theorem measurable_pairing :
    Measurable fun z : ℍ ↦ pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ := by
  have hf := (ModularFormClass.continuous f1Form).measurable
  have hg := (ModularFormClass.continuous eta26Form).measurable
  have him : Measurable fun z : ℍ ↦ z.im := UpperHalfPlane.continuous_im.measurable
  unfold pairing
  exact ((hf.mul (Complex.continuous_conj.measurable.comp hg)).mul
    (Complex.measurable_ofReal.comp (him.pow_const _))).mul
    (Complex.measurable_ofReal.comp him).inv

theorem measurable_thetaIntegrand (φ : ZMod 144 × ZMod 144 → ℂ) :
    Measurable fun x : ℝ × ℍ ↦ thetaIntegrand φ x.1 x.2 :=
  (measurable_pairing.comp measurable_snd).mul (measurable_thetaFE_uncurry φ)

/-! ## The bound over `D₁₄₄` -/

/-- **`∫_{D₁₄₄} |H y^{−1} G_φ(144z, t)| dμ ≤ c(t) Φ_K(t/(2·144²))`**, with `Φ_K` the theta
function of the kernel `K`. -/
theorem lintegral_thetaIntegrand_le (φ : ZMod 144 × ZMod 144 → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in domainN 144, ‖thetaIntegrand φ t z‖ₑ ≤
      ENNReal.ofReal ((∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * t))⁻¹ *
        kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2))) := by
  set c := (∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * t))⁻¹ with hc_def
  set t₂ := t / (2 * (144 : ℕ) ^ 2) with ht₂_def
  have hc : 0 ≤ c := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have hK := isKernel_shimuraKernel
  have hmeas : ∀ q : PSL(2, ℤ) ⧸ Gamma0bar 144, Measurable fun w : ℍ ↦ ENNReal.ofReal
      (c * (petAt 2 f1Form (cosetLift q) w + petAt 3 eta26Form (cosetLift q) w) *
        (epsteinTheta w t₂ - 1)) := fun q ↦
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (((continuous_petAt _ _).add (continuous_petAt _ _)).measurable)).mul
      ((measurable_epsteinTheta t₂).sub measurable_const))
  calc ∫⁻ z in domainN 144, ‖thetaIntegrand φ t z‖ₑ
      ≤ ∑' q : PSL(2, ℤ) ⧸ Gamma0bar 144,
          ∫⁻ z in (q.out : PSL(2, ℤ))⁻¹ • (fdo : Set ℍ), ‖thetaIntegrand φ t z‖ₑ :=
        lintegral_iUnion_le _ _
    _ = ∑ q, ∫⁻ w in fdo, ‖thetaIntegrand φ t (cosetLift q • w)‖ₑ := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun q _ ↦ setLIntegral_cosetLift _ q
    _ ≤ ∑ q, ∫⁻ w in fdo, ENNReal.ofReal
          (c * (petAt 2 f1Form (cosetLift q) w + petAt 3 eta26Form (cosetLift q) w) *
            (epsteinTheta w t₂ - 1)) := by
        refine Finset.sum_le_sum fun q _ ↦ lintegral_mono fun w ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_thetaIntegrand_smul_le φ _ w ht)
    _ = ∫⁻ w in fdo, ∑ q, ENNReal.ofReal
          (c * (petAt 2 f1Form (cosetLift q) w + petAt 3 eta26Form (cosetLift q) w) *
            (epsteinTheta w t₂ - 1)) :=
        (lintegral_finsetSum _ fun q _ ↦ hmeas q).symm
    _ = ∫⁻ w in fdo, ENNReal.ofReal (c * (shimuraKernel w * (epsteinTheta w t₂ - 1))) := by
        refine lintegral_congr fun w ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (mul_nonneg hc
          (add_nonneg (show 0 ≤ petAt 2 f1Form (cosetLift q) w from norm_nonneg _)
            (show 0 ≤ petAt 3 eta26Form (cosetLift q) w from norm_nonneg _)))
          (epsteinTheta_sub_one_nonneg w ht₂)]
        refine congrArg ENNReal.ofReal ?_
        rw [shimuraKernel, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ENNReal.ofReal (c * kernelTheta shimuraKernel t₂) := by
        rw [kernelTheta, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          ((hK.integrableOn_theta ht₂).const_mul c)
          (ae_of_all _ fun w ↦ mul_nonneg hc (mul_nonneg (hK.nonneg w)
            (epsteinTheta_sub_one_nonneg w ht₂)))]

theorem integrableOn_thetaIntegrand (φ : ZMod 144 × ZMod 144 → ℂ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (thetaIntegrand φ t) (domainN 144) :=
  ⟨((measurable_thetaIntegrand φ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    (lintegral_thetaIntegrand_le φ ht).trans_lt ENNReal.ofReal_lt_top⟩

/-! ## The integrated theta function -/

/-- **`Θ_I(t) = ∫_{D₁₄₄} H(z) y^{−1} G_φ(144z, t) dμ`.** -/
noncomputable def shimuraTheta (φ : ZMod 144 × ZMod 144 → ℂ) (t : ℝ) : ℂ :=
  ∫ z in domainN 144, thetaIntegrand φ t z

theorem norm_shimuraTheta_le (φ : ZMod 144 × ZMod 144 → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖shimuraTheta φ t‖ ≤ (∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * t))⁻¹ *
      kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2)) := by
  have hK := isKernel_shimuraKernel
  have h0 : 0 ≤ (∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * t))⁻¹ *
      kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2)) :=
    mul_nonneg (by positivity) (hK.theta_nonneg (by positivity))
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal h0 ?_)
  simp only [ofReal_norm]
  exact lintegral_thetaIntegrand_le φ ht

theorem measurable_shimuraTheta (φ : ZMod 144 × ZMod 144 → ℂ) :
    StronglyMeasurable (shimuraTheta φ) :=
  (measurable_thetaIntegrand φ).stronglyMeasurable.integral_prod_right'

/-- **The functional equation** `Θ_I(1/x) = 144^{−1} x² Θ'_I(x)`, from `G_φ`'s. -/
theorem shimuraTheta_inv (φ : ZMod 144 × ZMod 144 → ℂ) {x : ℝ} (hx : 0 < x) :
    shimuraTheta φ (1 / x) =
      (((144 : ℕ) : ℂ)⁻¹ * ((x ^ (2 : ℝ) : ℝ) : ℂ)) • shimuraTheta (symplFT φ) x := by
  rw [shimuraTheta, shimuraTheta, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [thetaIntegrand]
  rw [thetaFE_inv _ φ hx, smul_eq_mul]
  ring

/-- **Decay**: `Θ_I(t) = O(t^r)` at `∞` for every `r`. -/
theorem isBigO_shimuraTheta (φ : ZMod 144 × ZMod 144 → ℂ) (r : ℝ) :
    shimuraTheta φ =O[atTop] (· ^ r) := by
  have hK := isKernel_shimuraKernel
  set n := Nat.ceil (-r)
  obtain ⟨Kn, hKn⟩ := hK.exists_theta_le n
  set A : ℝ := 2 * (144 : ℕ) ^ 2 with hA_def
  have hA : 0 < A := by positivity
  set S := ∑ i, ‖φ i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine IsBigO.of_bound (S * 144 * (Real.sqrt π)⁻¹ * (Kn * A ^ (n : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * A))] with t ht
  have ht1 : 1 ≤ t := le_of_max_le_left ht
  have htA : 2 * A ≤ t := le_of_max_le_right ht
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t / A := by rw [le_div_iff₀ hA]; linarith
  have hθ0 := hK.theta_nonneg (show 0 < t / A by positivity)
  have hKt := hKn (t / A) ht2
  have hb := norm_shimuraTheta_le φ ht0
  rw [← hA_def] at hb
  have hsq : (Real.sqrt (π * t))⁻¹ ≤ (Real.sqrt π)⁻¹ := by
    gcongr
    nlinarith [Real.pi_pos]
  have hpow : (t / A) ^ (-(n : ℝ)) = A ^ (n : ℝ) * t ^ (-(n : ℝ)) := by
    rw [Real.div_rpow ht0.le hA.le, Real.rpow_neg hA.le, Real.rpow_neg ht0.le]
    field_simp
  have htr : t ^ (-(n : ℝ)) ≤ t ^ r :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by have := Nat.le_ceil (-r); linarith)
  have hKn0 : 0 ≤ Kn * A ^ (n : ℝ) := by
    have h := hθ0.trans hKt
    rw [hpow, ← mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos ht0 _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc ‖shimuraTheta φ t‖ ≤ S * 144 * (Real.sqrt (π * t))⁻¹ * kernelTheta shimuraKernel (t / A) :=
        hb
    _ ≤ S * 144 * (Real.sqrt π)⁻¹ * (Kn * (t / A) ^ (-(n : ℝ))) := by
        gcongr
    _ = S * 144 * (Real.sqrt π)⁻¹ * (Kn * A ^ (n : ℝ)) * t ^ (-(n : ℝ)) := by
        rw [hpow]; ring
    _ ≤ S * 144 * (Real.sqrt π)⁻¹ * (Kn * A ^ (n : ℝ)) * t ^ r := by
        gcongr

theorem locallyIntegrableOn_shimuraTheta (φ : ZMod 144 × ZMod 144 → ℂ) :
    LocallyIntegrableOn (shimuraTheta φ) (Ioi 0) := by
  have hK := isKernel_shimuraKernel
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK0 hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  obtain ⟨a, haK, ha⟩ := hKc.exists_isLeast hne
  have ha0 : 0 < a := hK0 haK
  set A : ℝ := 2 * (144 : ℕ) ^ 2
  refine Measure.integrableOn_of_bounded
    (M := (∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * a))⁻¹ * kernelTheta shimuraKernel (a / A))
    hKc.measure_lt_top.ne (measurable_shimuraTheta φ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hKc.measurableSet).mpr (Eventually.of_forall fun t ht ↦ ?_)
  have hat : a ≤ t := ha ht
  have ht0 : 0 < t := ha0.trans_le hat
  refine (norm_shimuraTheta_le φ ht0).trans ?_
  have hA : 0 < A := by positivity
  gcongr
  · exact hK.theta_nonneg (by positivity)
  · exact hK.theta_anti (by positivity) (div_le_div_of_nonneg_right hat hA.le)

/-! ## The functional-equation pair -/

/-- **The Shimura pair** `(Θ_I, Θ'_I)`: weight `2`, root number `144^{−1}`, no constant terms. -/
noncomputable def shimuraFEPair (φ : ZMod 144 × ZMod 144 → ℂ) : WeakFEPair ℂ where
  f := shimuraTheta φ
  g := shimuraTheta (symplFT φ)
  k := 2
  ε := ((144 : ℕ) : ℂ)⁻¹
  f₀ := 0
  g₀ := 0
  hf_int := locallyIntegrableOn_shimuraTheta φ
  hg_int := locallyIntegrableOn_shimuraTheta (symplFT φ)
  hk := two_pos
  hε := by norm_num
  h_feq := fun _ hx ↦ shimuraTheta_inv φ hx
  hf_top := fun e ↦ by simpa only [sub_zero] using isBigO_shimuraTheta φ e
  hg_top := fun e ↦ by simpa only [sub_zero] using isBigO_shimuraTheta (symplFT φ) e

theorem isStrong_shimuraFEPair (φ : ZMod 144 × ZMod 144 → ℂ) :
    IsStrongFEPair (shimuraFEPair φ) :=
  ⟨rfl, rfl⟩

/-- **The completed Shimura integral** `Λ_I(φ, s)`, the Mellin transform of `Θ_I`. -/
noncomputable def shimuraΛ (φ : ZMod 144 × ZMod 144 → ℂ) (s : ℂ) : ℂ := (shimuraFEPair φ).Λ s

theorem shimuraΛ_eq_mellin (φ : ZMod 144 × ZMod 144 → ℂ) :
    shimuraΛ φ = mellin (shimuraTheta φ) :=
  (isStrong_shimuraFEPair φ).Λ_eq

/-- **`Λ_I` is entire.** -/
theorem differentiable_shimuraΛ (φ : ZMod 144 × ZMod 144 → ℂ) :
    Differentiable ℂ (shimuraΛ φ) :=
  (isStrong_shimuraFEPair φ).differentiable_Λ

/-- **The functional equation `Λ_I(φ, 2 − s) = 144^{−1} Λ_I(φ', s)`.** -/
theorem shimuraΛ_two_sub (φ : ZMod 144 × ZMod 144 → ℂ) (s : ℂ) :
    shimuraΛ φ (2 - s) = ((144 : ℕ) : ℂ)⁻¹ * shimuraΛ (symplFT φ) s := by
  have h := (shimuraFEPair φ).functional_equation s
  rw [(isStrong_shimuraFEPair φ).symm_Λ_eq, smul_eq_mul] at h
  rw [shimuraΛ_eq_mellin (symplFT φ)]
  change (shimuraFEPair φ).Λ (((2 : ℝ) : ℂ) - s) = _ at h
  rw [show (((2 : ℝ) : ℂ)) = 2 by norm_num] at h
  exact h

/-! ## `Λ_I` is the Shimura integral of `Λ_φ` -/

/-- The Mellin weight against `Θ_I` is integrable for `σ > 3/2`: `t^{σ−1} c(t) Φ_K(t/A)` is a
rescaled `t^{σ'−1} Φ_K(t)` with `σ' = σ − 1/2 > 1`. -/
theorem integrableOn_mellin_bound {σ : ℝ} (hσ : 3 / 2 < σ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ *
      kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2)))) (Ioi 0) := by
  have hK := isKernel_shimuraKernel
  set A : ℝ := 2 * (144 : ℕ) ^ 2 with hA_def
  have hA : 0 < A := by positivity
  have h1 := (hK.mellin_theta (σ := σ - 1 / 2) (by linarith)).1
  have h2 : IntegrableOn (fun t : ℝ ↦ (A⁻¹ * t) ^ (σ - 1 / 2 - 1) *
      kernelTheta shimuraKernel (A⁻¹ * t)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ t ^ (σ - 1 / 2 - 1) *
      kernelTheta shimuraKernel t) 0 (inv_pos.mpr hA)).mpr (by simpa using h1)
    exact this
  refine IntegrableOn.congr_fun (h2.const_mul ((Real.sqrt π)⁻¹ * A ^ (σ - 1 / 2 - 1)))
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := ht
  have hsq : Real.sqrt (π * t) = Real.sqrt π * t ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hdiv : (A⁻¹ * t) ^ (σ - 1 / 2 - 1) = t ^ (σ - 1 / 2 - 1) / A ^ (σ - 1 / 2 - 1) := by
    rw [← div_eq_inv_mul, Real.div_rpow ht0.le hA.le]
  have hAp : 0 < A ^ (σ - 1 / 2 - 1) := Real.rpow_pos_of_pos hA _
  rw [hdiv, hsq, show t / A = A⁻¹ * t by rw [div_eq_inv_mul], mul_inv]
  field_simp
  have hc : t ^ ((σ * 2 - 1 - 2) / 2) * t ^ (1 / 2 : ℝ) = t ^ (σ - 1) := by
    rw [← Real.rpow_add ht0]; ring_nf
  linear_combination (kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2))) * hc

/-- **Fubini**: for `Re s > 3/2`, `Λ_I(φ, s) = ∫_{D₁₄₄} H(z) y^{−1} Λ_φ(144z, s) dμ`. -/
theorem shimuraΛ_eq_integral (φ : ZMod 144 × ZMod 144 → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    shimuraΛ φ s = ∫ z in domainN 144, pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ *
      completedTwist (scalePt 144 z) φ s := by
  set F : ℝ × ℍ → ℂ := fun x ↦ (x.1 : ℂ) ^ (s - 1) • thetaIntegrand φ x.1 x.2 with hF_def
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).smul
      (measurable_thetaIntegrand φ)
  have hint : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (domainN 144))) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      exact (integrableOn_thetaIntegrand φ ht).smul ((t : ℂ) ^ (s - 1))
    · have hb := (integrableOn_mellin_bound hs).const_mul ((∑ i, ‖φ i‖) * 144)
      refine hb.mono' ?_ ?_
      · exact (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : (0 : ℝ) < t := ht
        have hnorm : ∀ z, ‖F (t, z)‖ = t ^ (s.re - 1) * ‖thetaIntegrand φ t z‖ := by
          intro z
          simp only [hF_def, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
            Complex.one_re]
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
        simp only [hnorm]
        rw [integral_const_mul]
        have hle : ∫ z in domainN 144, ‖thetaIntegrand φ t z‖ ≤ (∑ i, ‖φ i‖) * 144 *
            (Real.sqrt (π * t))⁻¹ * kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2)) := by
          rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
            (isKernel_shimuraKernel.theta_nonneg (by positivity))),
            ofReal_integral_eq_lintegral_ofReal (integrableOn_thetaIntegrand φ ht).norm
            (ae_of_all _ fun z ↦ norm_nonneg _)]
          simp only [ofReal_norm]
          exact lintegral_thetaIntegrand_le φ ht
        calc t ^ (s.re - 1) * ∫ z in domainN 144, ‖thetaIntegrand φ t z‖
            ≤ t ^ (s.re - 1) * ((∑ i, ‖φ i‖) * 144 * (Real.sqrt (π * t))⁻¹ *
                kernelTheta shimuraKernel (t / (2 * (144 : ℕ) ^ 2))) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0.le _)
          _ = _ := by ring
  rw [shimuraΛ_eq_mellin, mellin]
  have hswap := integral_integral_swap (f := fun (t : ℝ) (z : ℍ) ↦ (t : ℂ) ^ (s - 1) • thetaIntegrand φ t z)
    hint
  calc ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • shimuraTheta φ t
      = ∫ t : ℝ in Ioi 0, ∫ z in domainN 144, (t : ℂ) ^ (s - 1) • thetaIntegrand φ t z := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [shimuraTheta]
        exact (integral_smul _ _).symm
    _ = ∫ z in domainN 144, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • thetaIntegrand φ t z := hswap
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [thetaIntegrand, smul_eq_mul]
        rw [completedTwist_eq_mellin, mellin, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [smul_eq_mul]
        ring

/-! ## The Dirichlet side -/

/-- The weight `φ_η(c, d) = η(d)` of the Shimura series. -/
noncomputable def etaWeight : ZMod 144 × ZMod 144 → ℂ := fun r ↦ etaShimura r.2

/-- **The continuation of the Shimura–Rankin series of `f₁ ⊗ f₂`.** For `Re s > 5/2`,

  `Λ_I(φ_η, s) = 144^{2s} π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ \bar bₙ (4πn)^{−(s+1)} Γ(s + 1)`,

and the left side is entire (`differentiable_shimuraΛ`), with `Λ_I(φ_η, 2 − s) =
144^{−1} Λ_I(φ_η', s)` (`shimuraΛ_two_sub`). -/
theorem shimuraΛ_eta_eq {s : ℂ} (hs : 5 / 2 < s.re) :
    shimuraΛ etaWeight s = ((144 : ℕ) : ℂ) ^ s * ((144 : ℕ) : ℂ) ^ s * (π : ℂ) ^ (-s) *
      Gamma s * (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1))) := by
  have hs' : 3 / 2 < s.re := by linarith
  have h144 : ((144 : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  rw [shimuraΛ_eq_integral etaWeight hs', ← integral_shimura_f1_f2 hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  beta_reduce
  rw [completedTwist_eq _ _ hs']
  have hT := tsum_shimuraTerm_eq_twistSeries z etaShimura s
  have hT' : twistSeries (scalePt 144 z) etaWeight s =
      ((144 : ℕ) : ℂ) ^ s * ∑' v, shimuraTerm z etaShimura s v := by
    rw [hT]
    unfold etaWeight
    field_simp
  rw [hT']
  ring

end TauTrack.PsiRankinSelberg.ShimuraContinuation
