module

public import TauTrack.RankinSelberg.Kernel
public import TauTrack.RankinSelberg.CosetSum
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import Mathlib.Tactic

/-!
# The trace kernel of a cusp form for a finite-index subgroup

For a finite-index `Γ ≤ SL(2, ℤ)` and `f ∈ S_k(Γ)`, the **trace weight**

`G_f(z) = ∑_{q ∈ SL₂(ℤ)/Γ·{±I}} |(f ∣[k] q⁻¹)(z)|² yᵏ`

(`traceWeight`) is a continuous nonnegative function on `ℍ`, invariant under all of `SL(2, ℤ)`
(`traceWeight_smul`), and its integral over the level-one domain `𝒟` is TauCeti's Petersson norm
`⟨f, f⟩_Γ = peterssonInnerCosets f f` (`integral_traceWeight`). Each summand depends only on the
coset (`norm_slash_out_inv`), so any set of coset representatives computes it
(`traceWeight_eq_sum`). Unfolding against `E(z, σ)` turns `∫_𝒟 G_f E(z, σ)` into a strip integral
(`lintegral_traceWeight_coprimeEisenstein`).

With finite moments, `G_f` is a kernel for `Kernel.lean`, whose continuation then gives the
Rankin–Selberg function of `f` at level `Γ` (`Level11.lean` for `Γ₀(11)`).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg at level 11).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm ComplexConjugate

namespace TauTrack.RankinSelberg

/-- `|(h ∣[k] γ)(z)|² yᵏ = |h(γz)|² Im(γz)ᵏ`, as the real part of the Petersson integrand. -/
theorem norm_sq_slash_mul_eq (k : ℤ) (h : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    ‖(h ∣[k] γ) z‖ ^ 2 * z.im ^ k = (petersson k h h (γ • z)).re := by
  rw [← petersson_slash_SL, petersson_self_eq_ofReal, ofReal_re, Complex.normSq_eq_norm_sq]

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-- **The trace weight** `G_f(z) = ∑_q |(f ∣[k] q⁻¹)(z)|² yᵏ`, over the cosets of `Γ·{±I}`. -/
noncomputable def traceWeight (f : CuspForm (Γ.map (mapGL ℝ)) k) (z : ℍ) : ℝ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, ‖(⇑f ∣[k] (q.out)⁻¹) z‖ ^ 2 * z.im ^ k

omit [Γ.FiniteIndex] in
/-- Slashing by `Γ·{±I}` first does not change the absolute value. -/
theorem norm_slash_slash_of_mem_withCenter (f : CuspForm (Γ.map (mapGL ℝ)) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ.withCenter) (β : SL(2, ℤ)) (z : ℍ) :
    ‖((⇑f ∣[k] γ) ∣[k] β) z‖ = ‖(⇑f ∣[k] β) z‖ := by
  obtain ⟨c, hc, hslash⟩ := CuspForm.exists_slash_eq_smul_of_mem_withCenter (k := k) hγ
  have hc1 : ‖c‖ = 1 := by
    have h := congrArg Complex.re hc
    rw [← Complex.normSq_eq_conj_mul_self, ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.one_re] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).mp h
  rw [hslash f, ModularForm.SL_smul_slash, Pi.smul_apply, smul_eq_mul, norm_mul, hc1, one_mul]

omit [Γ.FiniteIndex] in
/-- **The summand depends only on the coset**: `|(f ∣ q⁻¹)(z)|` is the same for every
representative of `q`. -/
theorem norm_slash_out_inv (f : CuspForm (Γ.map (mapGL ℝ)) k) (δ : SL(2, ℤ)) (z : ℍ) :
    ‖(⇑f ∣[k] ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹) z‖ =
      ‖(⇑f ∣[k] δ⁻¹) z‖ := by
  have hmem : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ ∈ Γ.withCenter :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have h := norm_slash_slash_of_mem_withCenter f hmem δ⁻¹ z
  have hcancel : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ * δ⁻¹ =
      ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ := by group
  rwa [← SlashAction.slash_mul, hcancel] at h

/-- **Any set of coset representatives computes the trace weight.** -/
theorem traceWeight_eq_sum {ι : Type*} [Fintype ι] (f : CuspForm (Γ.map (mapGL ℝ)) k)
    (δ : ι → SL(2, ℤ))
    (hδ : Function.Bijective fun i ↦ (QuotientGroup.mk (δ i) : SL(2, ℤ) ⧸ Γ.withCenter)) (z : ℍ) :
    traceWeight f z = ∑ i, ‖(⇑f ∣[k] (δ i)⁻¹) z‖ ^ 2 * z.im ^ k := by
  rw [traceWeight, ← (Equiv.ofBijective _ hδ).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.ofBijective_apply, norm_slash_out_inv]

theorem traceWeight_nonneg (f : CuspForm (Γ.map (mapGL ℝ)) k) (z : ℍ) : 0 ≤ traceWeight f z :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (zpow_nonneg z.im_pos.le _)

/-- **The trace weight is `SL(2, ℤ)`-invariant.** -/
theorem traceWeight_smul (f : CuspForm (Γ.map (mapGL ℝ)) k) (γ : SL(2, ℤ)) (z : ℍ) :
    traceWeight f (γ • z) = traceWeight f z := by
  have h1 : traceWeight f (γ • z) =
      ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, ‖(⇑f ∣[k] (γ⁻¹ * q.out)⁻¹) z‖ ^ 2 * z.im ^ k := by
    rw [traceWeight]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_inv_rev, inv_inv, SlashAction.slash_mul,
      norm_sq_slash_mul_eq k (⇑f) (q.out)⁻¹ (γ • z),
      norm_sq_slash_mul_eq k (⇑f ∣[k] (q.out)⁻¹) γ z, petersson_slash_SL]
  have hbij : Function.Bijective fun q : SL(2, ℤ) ⧸ Γ.withCenter ↦
      (QuotientGroup.mk (γ⁻¹ * q.out) : SL(2, ℤ) ⧸ Γ.withCenter) := by
    have h : (fun q : SL(2, ℤ) ⧸ Γ.withCenter ↦
        (QuotientGroup.mk (γ⁻¹ * q.out) : SL(2, ℤ) ⧸ Γ.withCenter)) = fun q ↦ γ⁻¹ • q := by
      funext q
      conv_rhs => rw [← Quotient.out_eq q]
      rfl
    rw [h]
    exact MulAction.bijective γ⁻¹
  rw [h1, traceWeight_eq_sum f _ hbij]

theorem traceWeight_psl_smul (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : PSL(2, ℤ)) (z : ℍ) :
    traceWeight f (g • z) = traceWeight f z := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pslMk_smul, traceWeight_smul]

theorem continuous_traceWeight (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    Continuous (traceWeight f) := by
  refine continuous_finsetSum _ fun q _ ↦ ?_
  have hsmul : Continuous fun τ : ℍ ↦ (q.out)⁻¹ • τ := by
    simp only [MulAction.compHom_smul_def]
    exact continuous_const_smul (mapGL ℝ (q.out)⁻¹)
  have h : (fun z ↦ ‖(⇑f ∣[k] (q.out)⁻¹) z‖ ^ 2 * z.im ^ k) =
      fun z ↦ (petersson k f f ((q.out)⁻¹ • z)).re :=
    funext fun z ↦ norm_sq_slash_mul_eq k _ _ z
  rw [h]
  exact Complex.continuous_re.comp ((petersson_continuous k (ModularFormClass.continuous f)
    (ModularFormClass.continuous f)).comp hsmul)

/-- **`∫_𝒟 G_f dμ = ⟨f, f⟩_Γ`** (TauCeti's `peterssonInnerCosets`). -/
theorem integral_traceWeight (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    ∫ z in fdo, traceWeight f z = (CuspForm.peterssonInnerCosets f f).re := by
  have hint : ∀ q : SL(2, ℤ) ⧸ Γ.withCenter,
      IntegrableOn (fun z ↦ ‖(⇑f ∣[k] (q.out)⁻¹) z‖ ^ 2 * z.im ^ k) fd := by
    intro q
    have h := (integrableOn_petersson_slash_left k _ f f (q.out)⁻¹).re
    refine h.congr_fun (fun z _ ↦ ?_) isClosed_fd.measurableSet
    simp only [RCLike.re_to_complex, petersson_self_eq_ofReal, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [CuspForm.peterssonInnerCosets_def, Complex.re_sum, ← setIntegral_congr_set fd_ae_eq_fdo]
  unfold traceWeight
  rw [integral_finsetSum _ fun q _ ↦ hint q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [peterssonInner_self_eq_ofReal, ofReal_re]
  simp only [Complex.normSq_eq_norm_sq]

/-- **Unfolding the trace weight**: `∫_𝒟 G_f E(z, σ) dμ = 2 ∫_{strip} G_f y^σ dμ` for `σ > 1`. -/
theorem lintegral_traceWeight_coprimeEisenstein (f : CuspForm (Γ.map (mapGL ℝ)) k) {σ : ℝ}
    (hσ : 1 < σ) :
    ∫⁻ z in fdo, ENNReal.ofReal (traceWeight f z) * ENNReal.ofReal (coprimeEisenstein σ z) =
      2 * ∫⁻ z in strip, ENNReal.ofReal (traceWeight f z) * imPow σ z := by
  rw [lintegral_strip_eq_lintegral_fdo (fun z ↦ ENNReal.ofReal (traceWeight f z))
    (ENNReal.measurable_ofReal.comp (continuous_traceWeight f).measurable)
    (fun g z ↦ by rw [traceWeight_psl_smul]) σ]
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun isOpen_fdo.measurableSet fun z _ ↦ ?_
  rw [← two_mul_tsum_imPow_coset hσ z]
  ring

end TauTrack.RankinSelberg
