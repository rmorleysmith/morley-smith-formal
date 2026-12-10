module

public import TauTrack.SiegelEisenstein.LagrangianSeed
public import TauTrack.Haberland.VectorEichler

/-!
# S4: the Petersson product of the Hecke kernel, unfolded to the strip

For a level-one cusp form `f` of weight `κ > 6`, `x ≠ 0` and `w ∈ ℍ`:

**`∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{f(z)} y^κ dμ = 2 ∫_{strip} H(z, w) \overline{f(z)} y^κ dμ`**
(`integral_fdo_heckeKernel`), with `H` the seed of `SiegelEisenstein/LagrangianUnfold.lean`, given the absolute
integrability of the right-hand integrand.

* General unfolding, for any `1`-periodic `G` on `ℍ` (the corpus's `RankinSelberg/Unfolding.lean`
  has it for `F(z) Im(z)^σ` with `F` invariant): `lintegral_strip_unfold` (nonnegative) and
  `integral_strip_unfold` (complex, with `∫_{strip} |G| < ∞`):
  `∫_{strip} G = ∫_{𝒟ᵒ} Σ_{γ ∈ PSL(2, ℤ)/Γ∞} G(γ⁻¹ z)`.
* `periodic_out_inv_smul`, `periodic_cosetOfPair`, `tsum_cosetOfPair_complex`: the coset sum is half
  the sum over coprime pairs, for periodic `G` and complex summable series.
* `differentiableOn_seedKernel_left`, `seedKernel_vadd`: the seed is holomorphic in `z` and has
  period one (from its Lipschitz expansion).
* `cuspForm_smul_SL`, `cuspForm_vadd`: `f(γ z) = (cz + d)^κ f(z)`, period one.
* `stripFun`, `stripFun_SL`: **`G(γ z) = (cz + d)^{−κ} H(γ z, w) \overline{f(z)} y^κ`**, from
  `Im(γ z) = y/|cz + d|²`, so the unfolded kernel times `\overline{f(z)} y^κ` is `Σ_v G(γ_v z)`
  (`heckeKernel_integrand_unfold`).

## Status (29 Nov 2026)

Done: the unfolding identity. The integrability hypothesis is discharged, and the strip integral
computed, in `SiegelEisenstein/LagrangianPetersson.lean` (`strip_stripFun`, `petersson_heckeKernel`), through the
strip Parseval of `SiegelEisenstein/StripParseval.lean`.
-/

@[expose] public section

open Matrix UpperHalfPlane Metric
open scoped MatrixGroups Nat ModularForm Pointwise ENNReal Function
open MeasureTheory ModularGroup Matrix.SpecialLinearGroup TauTrack.RankinSelberg

namespace TauTrack.Siegel

theorem pairM_fiber {x : ℤ} (hx : x ≠ 0) (M : primMats (x ^ 2)) (z w : ℂ) :
    pairM M.1 z w = Lfun ((fiberEquiv hx).symm M).1.1 z 0 w := by
  conv_lhs => rw [← (fiberEquiv hx).apply_symm_apply M]
  rw [Lfun_heckeMp]; rfl

/-- **The seed is holomorphic in `z`.** -/
theorem differentiableOn_seedKernel_left {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (w : ℍ) :
    DifferentiableOn ℂ (fun z ↦ seedKernel κ (x ^ 2) z w) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  obtain ⟨r, hr, u, hu, hb⟩ := exists_local_bound (UpperHalfPlane.mk z₀ hz₀) w hκ x
  have hw0 : ‖(w : ℂ) - w‖ < r := by simpa using hr
  set e := fiberEquiv hx
  have hu' : Summable fun M : seedSet (x ^ 2) ↦ u (e.symm M.1) :=
    (e.symm.summable_iff.mpr hu).comp_injective Subtype.val_injective
  have hD : DifferentiableOn ℂ (fun z ↦ seedKernel κ (x ^ 2) z w) (ball z₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu' (fun M z hz ↦ ?_) isOpen_ball
      (fun M z hz ↦ ?_)
    · have h0 := (hb (e.symm M.1) z w (mem_ball_iff_norm.mp hz) hw0).1
      rw [← pairM_fiber] at h0
      exact ((show Differentiable ℂ fun z ↦ pairM M.1.1 z w by unfold pairM; fun_prop) z).zpow
        (Or.inl h0) |>.differentiableWithinAt
    · have h1 := (hb (e.symm M.1) z w (mem_ball_iff_norm.mp hz) hw0).2
      rwa [← pairM_fiber] at h1
  exact (hD.differentiableAt (ball_mem_nhds z₀ hr)).differentiableWithinAt

/-- `f(γ z) = (cz + d)^κ f(z)` for a level-one cusp form. -/
theorem cuspForm_smul_SL {κ : ℕ} (f : CuspForm 𝒮ℒ (κ : ℤ)) (g : SL(2, ℤ)) (z : ℍ) :
    f (g • z) = ((g 1 0 : ℂ) * z + g 1 1) ^ κ * f z := by
  have h := congrFun (TauTrack.Haberland.slash_SL_eq f g) z
  rw [ModularForm.SL_slash_apply] at h
  have hj := denom_SL_ne_zero g z
  have hd : denom g z = (g 1 0 : ℂ) * z + g 1 1 := by simp [denom]
  rw [hd, _root_.zpow_neg, zpow_natCast] at h
  rw [← h]; field_simp

/-- `f` has period one. -/
theorem cuspForm_vadd {κ : ℕ} (f : CuspForm 𝒮ℒ (κ : ℤ)) (n : ℤ) (z : ℍ) :
    f ((n : ℝ) +ᵥ z) = f z := by
  rw [← modular_T_zpow_smul, cuspForm_smul_SL]
  simp [ModularGroup.coe_T_zpow]

theorem exp_vadd_aux (n : ℤ) (u c : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) : ℂ) + u + c)) =
      Complex.exp (2 * Real.pi * Complex.I * (u + c)) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) : ℂ) + u + c) =
      2 * Real.pi * Complex.I * (u + c) + n * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The seed has period one in `z`. -/
theorem seedKernel_vadd {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (n : ℤ) (z w : ℍ) :
    seedKernel κ (x ^ 2) (((n : ℝ) +ᵥ z : ℍ) : ℂ) w = seedKernel κ (x ^ 2) z w := by
  have h1 := seedKernel_expansion hκ hx ((n : ℝ) +ᵥ z) w
  have h2 := seedKernel_expansion hκ hx z w
  rw [UpperHalfPlane.coe_vadd] at h1
  simp only [exp_vadd_aux] at h1
  rw [UpperHalfPlane.coe_vadd, h1, h2]

/-- Translates of `𝒟ᵒ` by coset representatives, as a family. -/
theorem lintegral_iUnion_fdo (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in ⋃ q : PSL(2, ℤ) ⧸ GammaInf, ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ), F z =
      ∑' q : PSL(2, ℤ) ⧸ GammaInf, ∫⁻ z in fdo, F (((q.out : PSL(2, ℤ)))⁻¹ • z) := by
  rw [lintegral_iUnion₀ (fun q ↦ (isOpen_fdo.measurableSet.const_smul _).nullMeasurableSet)
    (fun q q' hqq' ↦ ?_) F]
  · refine tsum_congr fun q ↦ ?_
    rw [← Set.image_smul, ← (measurePreserving_smul _ volume).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) F fdo]
  · have hne : ((q.out : PSL(2, ℤ)))⁻¹ ≠ ((q'.out : PSL(2, ℤ)))⁻¹ := fun h ↦
      hqq' (by rw [← Quotient.out_eq q, ← Quotient.out_eq q', inv_inj.mp h])
    exact isFundamentalDomain_fdo.aedisjoint hne

/-- **The unfolding for nonnegative `1`-periodic functions**:
`∫_{strip} G dμ = ∫_{𝒟ᵒ} Σ_{γ ∈ PSL(2, ℤ)/Γ∞} G(γ⁻¹ z) dμ`. -/
theorem lintegral_strip_unfold (G : ℍ → ℝ≥0∞) (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) :
    ∫⁻ z in strip, G z =
      ∫⁻ z in fdo, ∑' q : PSL(2, ℤ) ⧸ GammaInf, G (((q.out : PSL(2, ℤ)))⁻¹ • z) := by
  have h1 : ∫⁻ z in strip, G z =
      ∫⁻ z in ⋃ q : PSL(2, ℤ) ⧸ GammaInf, ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ), G z := by
    refine isFundamentalDomain_strip.setLIntegral_eq
      (isFundamentalDomain_iUnion_out_inv_smul_fdo GammaInf) G fun g z ↦ ?_
    obtain ⟨g, hg⟩ := g
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change G ((Tpsl ^ m) • z) = G z
    rw [Tpsl_zpow_smul, hG]
  rw [h1, lintegral_iUnion_fdo G]
  exact (lintegral_tsum fun q ↦ (hGm.comp (measurable_const_smul _)).aemeasurable).symm

/-- **The unfolding for complex `1`-periodic functions** with `∫_{strip} |G| < ∞`:
`∫_{strip} G dμ = ∫_{𝒟ᵒ} Σ_{γ ∈ PSL(2, ℤ)/Γ∞} G(γ⁻¹ z) dμ`. -/
theorem integral_strip_unfold (G : ℍ → ℂ) (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (hfin : ∫⁻ z in strip, ‖G z‖ₑ ≠ ∞) :
    ∫ z in strip, G z =
      ∫ z in fdo, ∑' q : PSL(2, ℤ) ⧸ GammaInf, G (((q.out : PSL(2, ℤ)))⁻¹ • z) := by
  have hU : ∫⁻ z in ⋃ q : PSL(2, ℤ) ⧸ GammaInf, ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ),
      ‖G z‖ₑ = ∫⁻ z in strip, ‖G z‖ₑ := by
    refine (isFundamentalDomain_strip.setLIntegral_eq
      (isFundamentalDomain_iUnion_out_inv_smul_fdo GammaInf) _ fun g z ↦ ?_).symm
    obtain ⟨g, hg⟩ := g
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change ‖G ((Tpsl ^ m) • z)‖ₑ = ‖G z‖ₑ
    rw [Tpsl_zpow_smul, hG]
  have hdisj : Pairwise (AEDisjoint volume on fun q : PSL(2, ℤ) ⧸ GammaInf ↦
      ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ)) := fun (q q' : PSL(2, ℤ) ⧸ GammaInf) hqq' ↦ by
    have hne : ((q.out : PSL(2, ℤ)))⁻¹ ≠ ((q'.out : PSL(2, ℤ)))⁻¹ := fun h ↦
      hqq' (by rw [← Quotient.out_eq q, ← Quotient.out_eq q', inv_inj.mp h])
    exact isFundamentalDomain_fdo.aedisjoint hne
  have hint : IntegrableOn G
      (⋃ q : PSL(2, ℤ) ⧸ GammaInf, ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ)) volume :=
    ⟨hGm.aestronglyMeasurable, by rw [HasFiniteIntegral, hU]; exact hfin.lt_top⟩
  rw [setIntegral_strip_eq_iUnion G hG, integral_iUnion_ae
    (fun q ↦ (isOpen_fdo.measurableSet.const_smul _).nullMeasurableSet) hdisj hint]
  have hfin' : ∑' q : PSL(2, ℤ) ⧸ GammaInf,
      ∫⁻ z in fdo, ‖G (((q.out : PSL(2, ℤ)))⁻¹ • z)‖ₑ ≠ ∞ := by
    rw [← lintegral_iUnion_fdo (fun z ↦ ‖G z‖ₑ), hU]; exact hfin
  rw [integral_tsum (f := fun (q : PSL(2, ℤ) ⧸ GammaInf) (z : ℍ) ↦ G (((q.out : PSL(2, ℤ)))⁻¹ • z))
    (fun q ↦ (hGm.comp (measurable_const_smul _)).aestronglyMeasurable) hfin']
  refine tsum_congr fun q ↦ ?_
  rw [← Set.image_smul, (measurePreserving_smul _ volume).setIntegral_image_emb
    (measurableEmbedding_const_smul _) G fdo]

/-- On a coset, `G(γ⁻¹ z)` does not depend on the representative, for `1`-periodic `G`. -/
theorem periodic_out_inv_smul {α : Type*} (G : ℍ → α) (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z)
    (z : ℍ) (g : PSL(2, ℤ)) :
    G ((((g : PSL(2, ℤ) ⧸ GammaInf).out : PSL(2, ℤ)))⁻¹ • z) = G (g⁻¹ • z) := by
  obtain ⟨⟨h, hh⟩, hout⟩ := QuotientGroup.mk_out_eq_mul GammaInf g
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rw [hout, _root_.mul_inv_rev, mul_smul, ← _root_.zpow_neg, Tpsl_zpow_smul, hG]

theorem periodic_cosetOfPair {α : Type*} (G : ℍ → α)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (z : ℍ) (v : Pairs) :
    G ((((cosetOfPair v).out : PSL(2, ℤ)))⁻¹ • z) = G (pairLift v • z) := by
  rw [cosetOfPair, periodic_out_inv_smul G hG, inv_inv, pslMk_smul]

/-- **Each coset is hit by exactly two coprime pairs**, for complex summable series. -/
theorem tsum_cosetOfPair_complex (ψ : PSL(2, ℤ) ⧸ GammaInf → ℂ)
    (hψ : Summable fun v : Pairs ↦ ψ (cosetOfPair v)) :
    ∑' v : Pairs, ψ (cosetOfPair v) = 2 * ∑' q, ψ q := by
  rw [← (hψ.hasSum.tsum_fiberwise cosetOfPair).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨v, rfl⟩ := exists_cosetOfPair_eq q
  classical
  rw [cosetOfPair_preimage, show ({v, negPair v} : Set Pairs) = ↑({v, negPair v} : Finset Pairs) by
    simp, Finset.tsum_subtype' ({v, negPair v} : Finset Pairs) (fun x ↦ ψ (cosetOfPair x)),
    Finset.sum_pair (negPair_ne v).symm]
  have h : cosetOfPair (negPair v) = cosetOfPair v :=
    (cosetOfPair_eq_iff _ _).mpr (Or.inr rfl)
  rw [h, two_mul]

/-- **The strip integrand**: `H(z, w) \overline{f(z)} y^κ`. -/
noncomputable def stripFun (κ : ℕ) (n : ℤ) (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ) (z : ℍ) : ℂ :=
  seedKernel κ n z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ

theorem stripFun_SL {κ : ℕ} (n : ℤ) (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ) (g : SL(2, ℤ)) (z : ℍ) :
    stripFun κ n f w (g • z) = ((g 1 0 : ℂ) * z + g 1 1) ^ (-(κ : ℤ)) *
      seedKernel κ n ((g • z : ℍ) : ℂ) w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ := by
  have hj := denom_SL_ne_zero g z
  set j : ℂ := (g 1 0 : ℂ) * z + g 1 1 with hjdef
  have hjc : (starRingEnd ℂ) j ≠ 0 := (map_ne_zero _).2 hj
  have him : ((g • z).im : ℂ) = (z.im : ℂ) / (j * (starRingEnd ℂ) j) := by
    rw [Complex.mul_conj, ModularGroup.im_smul_eq_div_normSq]
    push_cast
    congr 2
  rw [stripFun, cuspForm_smul_SL, ← hjdef, him, map_mul, map_pow, _root_.zpow_neg, zpow_natCast,
    div_pow, mul_pow]
  field_simp

theorem stripFun_vadd {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (f : CuspForm 𝒮ℒ (κ : ℤ))
    (w : ℍ) (n : ℤ) (z : ℍ) : stripFun κ (x ^ 2) f w ((n : ℝ) +ᵥ z) = stripFun κ (x ^ 2) f w z := by
  rw [stripFun, stripFun, seedKernel_vadd hκ hx, cuspForm_vadd, UpperHalfPlane.vadd_im]

theorem continuous_stripFun {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (f : CuspForm 𝒮ℒ (κ : ℤ))
    (w : ℍ) : Continuous (stripFun κ (x ^ 2) f w) := by
  have h1 : Continuous fun z : ℍ ↦ seedKernel κ (x ^ 2) z w :=
    (differentiableOn_seedKernel_left hκ hx w).continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe fun z ↦ z.im_pos
  exact (h1.mul (Complex.continuous_conj.comp (ModularFormClass.continuous f))).mul
    ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow κ)

/-- **The Petersson integrand, unfolded**: `K(z, w) \overline{f(z)} y^κ = Σ_{(c,d)} G(γ_{(c,d)} z)`
with `G = stripFun`. -/
theorem heckeKernel_integrand_unfold {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (f : CuspForm 𝒮ℒ (κ : ℤ)) (z w : ℍ) :
    HasSum (fun v : Pairs ↦ stripFun κ (x ^ 2) f w (pairLift v • z))
      (heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ) := by
  have hn : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  set e := unfoldEquiv hn
  set F : primMats (x ^ 2) → ℂ := fun M ↦ pairM M.1 z w ^ (-(κ : ℤ))
  have hF : Summable F := (summable_heckeKernel hκ hx z w).of_norm
  have hFe : Summable (F ∘ e) := e.summable_iff.mpr hF
  have hS : Summable fun v : Pairs ↦ (((pairLift v) 1 0 : ℂ) * z + (pairLift v) 1 1) ^ (-(κ : ℤ)) *
      seedKernel κ (x ^ 2) ((pairLift v • z : ℍ) : ℂ) w := by
    refine hFe.prod.congr fun v ↦ ?_
    rw [seedKernel, ← tsum_mul_left]
    refine tsum_congr fun M' ↦ ?_
    have hj := denom_SL_ne_zero (pairLift v) z
    have h := pairM_smul_left M'.1.1 (pairLift v) z w
    rw [eq_div_iff hj] at h
    show pairM (((pairLift v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M'.1.1) z w ^ (-(κ : ℤ)) = _
    rw [← h, mul_zpow, mul_comm]
  rw [heckeKernel_unfold hκ hx z w, ← tsum_mul_right, ← tsum_mul_right]
  convert ((hS.mul_right ((starRingEnd ℂ) (f z))).mul_right (((z.im : ℂ)) ^ κ)).hasSum using 1
  funext v
  rw [stripFun_SL]

/-- **S4: the Petersson product of the kernel against a cusp form, unfolded to the strip**:
`∫_{𝒟ᵒ} K(z, w) \overline{f(z)} y^κ dμ = 2 ∫_{strip} H(z, w) \overline{f(z)} y^κ dμ`, given the
absolute integrability of the strip integrand. -/
theorem integral_fdo_heckeKernel {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (f : CuspForm 𝒮ℒ (κ : ℤ)) (w : ℍ)
    (hfin : ∫⁻ z in strip, ‖stripFun κ (x ^ 2) f w z‖ₑ ≠ ⊤) :
    ∫ z in fdo, heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ∫ z in strip, stripFun κ (x ^ 2) f w z := by
  set G := stripFun κ (x ^ 2) f w with hGdef
  have hper := stripFun_vadd hκ hx f w
  have hpt : ∀ z : ℍ, heckeKernel κ (x ^ 2) z w * (starRingEnd ℂ) (f z) * ((z.im : ℂ)) ^ κ =
      2 * ∑' q : PSL(2, ℤ) ⧸ GammaInf, G (((q.out : PSL(2, ℤ)))⁻¹ • z) := by
    intro z
    have h := heckeKernel_integrand_unfold hκ hx f z w
    have hc : ∀ v : Pairs, G (((cosetOfPair v).out : PSL(2, ℤ))⁻¹ • z) = G (pairLift v • z) :=
      fun v ↦ periodic_cosetOfPair G hper z v
    have hψ : Summable fun v : Pairs ↦ G (((cosetOfPair v).out : PSL(2, ℤ))⁻¹ • z) := by
      rw [funext hc]; exact h.summable
    rw [← h.tsum_eq, ← tsum_cosetOfPair_complex (fun q ↦ G (((q.out : PSL(2, ℤ)))⁻¹ • z)) hψ]
    exact (tsum_congr hc).symm
  rw [integral_strip_unfold G (continuous_stripFun hκ hx f w).measurable hper hfin,
    ← integral_const_mul]
  exact setIntegral_congr_fun isOpen_fdo.measurableSet fun z _ ↦ hpt z

end TauTrack.Siegel
