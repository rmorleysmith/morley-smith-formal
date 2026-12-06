module

public import TauTrack.Manin.PeterssonSymbols
import Mathlib.Tactic

/-!
# The two Riemann bilinear relations for weight-2 cusp forms, through Manin symbols

For a finite-index `Γ ≤ SL(2, ℤ)` and cusp forms `f, g` of weight 2 on `Γ`, with Manin symbols
`m_f(q) = ∫_{A_q 0}^{A_q ∞} f` on the cosets `q ∈ SL(2, ℤ)/Γ·{±1}` (`PeterssonSymbols.m`) and `σ` the action
of `ST` on the cosets (`σ q = (ST)⁻¹ • q`, right multiplication of `A_q` by `ST`), put

  `⟪m, m'⟫ = ∑_q (m(σ q) m'(q) − m(q) m'(σ q))`,

the intersection pairing written in Manin symbols. This file proves

* **(R1)** `⟪m_f, m_g⟫ = 0` (`riemannBilinear_first`): the periods of two holomorphic differentials
  are isotropic;
* **(R2)** `⟨g, f⟩ = (i/12) ⟪m_f, conj m_g⟫` (`peterssonInnerCosets_eq_intersection`): the
  Petersson product is the intersection pairing of the periods of `f` with the conjugate periods
  of `g`.

These are Riemann's bilinear relations for the curve `Γ\ℍ*`, in the coordinates of modular
symbols. For a basis `f₁, …, f_g` they say that the period matrix, written against a symplectic
basis of `H₁`, lies in the Siegel upper half-space `𝔥_g`. That is the bridge to the Siegel work
(SymplecticGeneration, SiegelTheta), which this file does not cross: the symplectic basis is not
constructed. For `g = f` (R2) is `PeterssonSymbols.peterssonInnerCosets_eq`.

## The proof

* (R2): `G = ∑_q conj(h^g_q) Ψ^f_q` (`G₂`) has curl `2i ∑ conj(h^g_q) h^f_q`. Green's theorem and the
  limit give `∫_arc G dz̄ = 2i⟨g, f⟩`. The `S`-law gives `∑_q m_f(q) conj(Ψ^g_q(ρ) − Ψ^g_q(i))`.
* (R1): `H = ∑_q conj(h^g_q Ψ^f_q)` (`H₂`) is antiholomorphic, so its curl vanishes and
  `∑_q m_f(q)(Ψ^g_q(ρ) − Ψ^g_q(i)) = 0`.
* The values at `i` and `ρ` are eliminated by two identities for finite sums, valid for any ring
  endomorphism `F` of `ℂ` (`F = conj` for (R2), `F = id` for (R1)):
  - `2 ∑ m F(b) = ∑ m F(m')` when `b = b ∘ S + m'` and `m ∘ S = −m`;
  - `3 ∑ m F(a) = 2 ∑ m F(m') + ∑ m F(m' ∘ σ)` when `a = a ∘ σ + m'` and `m` satisfies the
    three-term relation.

Part of S36(c) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter OnePoint Matrix.SpecialLinearGroup ModularGroup ConjAct
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Haberland
open scoped MatrixGroups ModularForm Real ComplexConjugate Topology Pointwise Manifold

namespace TauTrack.Manin.PeterssonSymbols

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Finite sums -/

section Sums

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The three-term relation from `a = a ∘ σ + m` and `σ³ = 1`. -/
theorem three_term_of (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ (σ i)) = i) (m a : ι → ℂ)
    (ha : ∀ i, a i = a (σ i) + m i) (i : ι) : m i + m (σ i) + m (σ (σ i)) = 0 := by
  have h1 := ha i
  have h2 := ha (σ i)
  have h3 := ha (σ (σ i))
  rw [hσ] at h3
  linear_combination -h1 - h2 - h3

theorem sum_mul_map_of_involution (F : ℂ →+* ℂ) (τ : Equiv.Perm ι) (hτ : ∀ i, τ (τ i) = i)
    (m m' b : ι → ℂ) (hm : ∀ i, m (τ i) = -m i) (hb : ∀ i, b i = b (τ i) + m' i) :
    2 * ∑ i, m i * F (b i) = ∑ i, m i * F (m' i) := by
  have e1 : ∑ i, m i * F (b (τ i)) = -∑ i, m i * F (b i) := by
    rw [← Equiv.sum_comp τ (fun i ↦ m i * F (b (τ i))), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm, hτ]
    ring
  have e2 : ∑ i, m i * F (b i) = ∑ i, m i * F (b (τ i)) + ∑ i, m i * F (m' i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hb i]
    rw [map_add]
    ring
  rw [e1] at e2
  linear_combination e2

theorem sum_mul_map_of_order_three (F : ℂ →+* ℂ) (σ : Equiv.Perm ι)
    (hσ : ∀ i, σ (σ (σ i)) = i) (m m' a : ι → ℂ) (hm3 : ∀ i, m i + m (σ i) + m (σ (σ i)) = 0)
    (ha : ∀ i, a i = a (σ i) + m' i) :
    3 * ∑ i, m i * F (a i) = 2 * ∑ i, m i * F (m' i) + ∑ i, m i * F (m' (σ i)) := by
  have hzero : ∑ i, m i * F (a i) + ∑ i, m (σ i) * F (a i) + ∑ i, m (σ (σ i)) * F (a i) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by linear_combination F (a i) * hm3 i
  have hB1 : ∑ i, m (σ i) * F (a i) = ∑ i, m i * F (a (σ (σ i))) := by
    rw [← Equiv.sum_comp σ (fun i ↦ m i * F (a (σ (σ i))))]
    simp only [hσ]
  have hB2 : ∑ i, m (σ (σ i)) * F (a i) = ∑ i, m i * F (a (σ i)) := by
    rw [← Equiv.sum_comp σ (fun i ↦ m (σ (σ i)) * F (a i))]
    simp only [hσ]
  have ha1 (i : ι) : a (σ i) = a i - m' i := by rw [ha i]; ring
  simp only [ha1, map_sub, mul_sub, Finset.sum_sub_distrib] at hB1 hB2
  rw [hB1, hB2] at hzero
  linear_combination hzero

/-- The symmetric part of `∑ m(σ i) F(m'(i))` is fixed by the three-term relation of `m'`. -/
theorem sum_symm_of_three_term (F : ℂ →+* ℂ) (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ (σ i)) = i)
    (m m' : ι → ℂ) (hm3 : ∀ i, m' i + m' (σ i) + m' (σ (σ i)) = 0) :
    ∑ i, m (σ i) * F (m' i) + ∑ i, m i * F (m' (σ i)) = -∑ i, m i * F (m' i) := by
  have h2 : ∑ i, m i * F (m' (σ (σ i))) = ∑ i, m (σ i) * F (m' i) := by
    rw [← Equiv.sum_comp σ (fun i ↦ m i * F (m' (σ (σ i))))]
    simp only [hσ]
  rw [← h2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := congrArg F (hm3 i)
  rw [map_add, map_add, map_zero] at this
  linear_combination m i * this

end Sums

/-! ## The boundary form of two forms -/

section Green

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f g : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- `G₂ = ∑_q conj(h^g_q) Ψ^f_q`. -/
noncomputable def G₂ (z : ℂ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, conj (h g q (ofComplex z)) * Ψ f q z

theorem contDiffOn_G₂ : ContDiffOn ℝ 1 (G₂ f g) upperSet := by
  have hU : IsOpen upperSet := isOpen_lt continuous_const Complex.continuous_im
  change ContDiffOn ℝ 1 (fun z ↦ ∑ q ∈ Finset.univ,
    conj (h g q (ofComplex z)) * Ψ f q z) upperSet
  refine ContDiffOn.sum fun q _ ↦ ContDiffOn.mul ?_ ?_
  · have hc : ContDiff ℝ 1 (fun z : ℂ ↦ conj z) := Complex.conjCLE.contDiff
    exact hc.comp_contDiffOn (((differentiableOn_h g q).contDiffOn hU).restrict_scalars ℝ)
  · exact ((differentiableOn_Ψ f q).contDiffOn hU).restrict_scalars ℝ

theorem curl_G₂ {z : ℂ} (hz : 0 < z.im) :
    -I * fderiv ℝ (G₂ f g) z 1 - fderiv ℝ (G₂ f g) z I =
      2 * I * ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        conj (h g q (ofComplex z)) * h f q (ofComplex z) := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) :
      DifferentiableAt ℝ (fun w ↦ conj (h g q (ofComplex w)) * Ψ f q w) z :=
    (Complex.conjCLE.differentiableAt.comp z ((differentiableAt_h g q hz).restrictScalars ℝ)).mul
      ((hasDerivAt_Ψ f q hz).differentiableAt.restrictScalars ℝ)
  have hfd : fderiv ℝ (G₂ f g) z = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      fderiv ℝ (fun w ↦ conj (h g q (ofComplex w)) * Ψ f q w) z :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hterm q).hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [curl_conj_mul (differentiableAt_h g q hz) (hasDerivAt_Ψ f q hz).differentiableAt,
    (hasDerivAt_Ψ f q hz).deriv]
  ring

theorem G₂_T (z : ℍ) : G₂ f g ((T • z : ℍ) : ℂ) = G₂ f g z := by
  have hz1 : ((T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd]
    push_cast
    ring
  simp only [G₂, ofComplex_apply]
  rw [hz1]
  simp_rw [h_T_smul, Ψ_add_one f _ z.im_pos]
  exact Fintype.sum_equiv (MulAction.toPerm T⁻¹) _ _ fun q ↦ rfl

theorem tendsto_h (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    Tendsto (fun τ : ℍ ↦ h f q τ) atImInfty (𝓝 0) := by
  have : Fact (IsCusp ∞ (conjGroup Γ (rep q))) :=
    ⟨(conjGroup Γ (rep q)).isCusp_of_mem_strictPeriods (wd_pos _) (wd_mem _)⟩
  exact CuspFormClass.zero_at_infty (tr f (rep q))

theorem tendsto_Ψ (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    Tendsto (fun τ : ℍ ↦ Ψ f q τ) atImInfty (𝓝 0) := by
  have hE := isZeroAtImInfty_eichlerIntegral (wd_pos (Γ := Γ) (rep q))
    (SlashInvariantFormClass.periodic_comp_ofComplex (tr f (rep q)) (wd_mem _))
    (ModularFormClass.holo (tr f (rep q))) (ModularFormClass.bdd_at_infty (tr f (rep q))) 0
  have h2 := hE.const_mul (((Nat.factorial 0 : ℕ) : ℂ) / (-2 * π * I) ^ (0 + 1))
  rw [mul_zero] at h2
  refine h2.congr fun τ ↦ ?_
  exact (rayEichler_eq (tr f (rep q)) (wd_pos _) (wd_mem _) 0 τ).symm

theorem tendsto_G₂ : Tendsto (fun τ : ℍ ↦ G₂ f g τ) atImInfty (𝓝 0) := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) :
      Tendsto (fun τ : ℍ ↦ conj (h g q τ) * Ψ f q τ) atImInfty (𝓝 0) := by
    have hc := (Complex.continuous_conj.tendsto 0).comp (tendsto_h g q)
    rw [map_zero] at hc
    simpa using hc.mul (tendsto_Ψ f q)
  have := tendsto_finsetSum (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ.withCenter))
    fun q _ ↦ hterm q
  simp only [Finset.sum_const_zero] at this
  refine this.congr fun τ ↦ ?_
  simp [G₂, ofComplex_apply]

/-- The arc integral `∫_arc G₂ dz̄`. -/
noncomputable def arcG₂ : ℂ :=
  ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G₂ f g (arcPt u)

/-- The area integrand `∑_q conj(h^g_q) h^f_q`. -/
noncomputable def area₂ (p : ℝ × ℝ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, conj (h g q (ofComplex (toC p))) * h f q (ofComplex (toC p))

omit [Γ.FiniteIndex] in
theorem term₂_eq_planeIntegrand {p : ℝ × ℝ} (hp : p ∈ fdPlane) (F₁ F₂ : ℍ → ℂ) :
    conj (F₂ (ofComplex (toC p))) * F₁ (ofComplex (toC p)) =
      planeIntegrand (fun τ ↦ petersson 2 F₂ F₁ τ) p := by
  have hpos : 0 < p.2 := (arcHeight_pos (sq_lt_one_of_mem_Icc hp.1)).trans_le hp.2
  have him : (toC p).im = p.2 := by simp [toC_apply]
  have hτim : (ofComplex (toC p)).im = p.2 := by
    rw [← UpperHalfPlane.coe_im, ofComplex_apply_of_im_pos (by rw [him]; exact hpos)]
    exact him
  rw [planeIntegrand, petersson, hτim]
  have hq2 : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  field_simp

theorem integrableOn_term₂ (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    IntegrableOn (fun p ↦ conj (h g q (ofComplex (toC p))) * h f q (ofComplex (toC p)))
      fdPlane := by
  have hi := (integrableOn_fd_iff (fun τ ↦ petersson 2 (h g q) (h f q) τ)).mp
    (integrableOn_petersson_fd_left 2 (conjGroup Γ (rep q)) (tr g (rep q)) (tr f (rep q)))
  exact hi.congr_fun (fun p hp ↦ (term₂_eq_planeIntegrand hp (h f q) (h g q)).symm)
    measurableSet_fdPlane

theorem integrableOn_area₂ : IntegrableOn (area₂ f g) fdPlane :=
  integrable_finsetSum (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ.withCenter))
    fun q _ ↦ integrableOn_term₂ f g q

theorem integral_area₂ :
    ∫ p in fdPlane, area₂ f g p = CuspForm.peterssonInnerCosets g f := by
  rw [CuspForm.peterssonInnerCosets_def]
  simp only [area₂]
  rw [integral_finsetSum _ fun q _ ↦ integrableOn_term₂ f g q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (⇑g ∣[(2 : ℤ)] (q.out)⁻¹) = h g q from (h_eq g q).symm,
    show (⇑f ∣[(2 : ℤ)] (q.out)⁻¹) = h f q from (h_eq f q).symm,
    UpperHalfPlane.peterssonInner_def, setIntegral_fd]
  exact setIntegral_congr_fun measurableSet_fdPlane fun p hp ↦
    term₂_eq_planeIntegrand hp (h f q) (h g q)

/-- **Green's theorem and the limit**: `∫_arc G₂ dz̄ = 2i⟨g, f⟩`. -/
theorem arcG₂_eq : arcG₂ f g = 2 * I * CuspForm.peterssonInnerCosets g f := by
  have hgreen : ∀ n : ℕ, ∫ p in fdTrunc n, 2 * I * area₂ f g p =
      arcG₂ f g - topEdge (G₂ f g) n := by
    intro n
    rw [← setIntegral_Icc_shear (fun p ↦ 2 * I * area₂ f g p)]
    exact green_of_periodic (c := fun z ↦ 2 * I * ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      conj (h g q (ofComplex z)) * h f q (ofComplex z)) (contDiffOn_G₂ f g)
      (fun z hz ↦ curl_G₂ f g hz) (G₂_T f g) (Nat.cast_nonneg n)
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ p in fdTrunc n, 2 * I * area₂ f g p) atTop
      (𝓝 (∫ p in fdPlane, 2 * I * area₂ f g p)) := by
    have hl := tendsto_setIntegral_of_monotone (μ := volume)
      (f := fun p ↦ 2 * I * area₂ f g p)
      (fun n : ℕ ↦ measurableSet_fdTrunc n) (fdTrunc_mono.comp Nat.mono_cast)
      (by rw [iUnion_fdTrunc]; exact (integrableOn_area₂ f g).const_mul _)
    rwa [iUnion_fdTrunc] at hl
  have hlim2 : Tendsto (fun n : ℕ ↦ arcG₂ f g - topEdge (G₂ f g) n) atTop
      (𝓝 (arcG₂ f g - 0)) :=
    tendsto_const_nhds.sub ((tendsto_topEdge (tendsto_G₂ f g)).comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim2
  have hmain := tendsto_nhds_unique (hlim1.congr fun n ↦ hgreen n) hlim2
  rw [← hmain, integral_const_mul, integral_area₂]

/-- The correction term of `G₂` under `S`. -/
noncomputable def K₂ (z : ℂ) : ℂ :=
  -∑ q : SL(2, ℤ) ⧸ Γ.withCenter, m f q * conj (h g q (ofComplex z))

theorem G₂_S (z : ℍ) : G₂ f g ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (G₂ f g z + K₂ f g z) := by
  simp only [G₂, K₂, ofComplex_apply]
  simp_rw [h_S_smul, Ψ_S_smul]
  have hre := Equiv.sum_comp (MulAction.toPerm S⁻¹ : Equiv.Perm (SL(2, ℤ) ⧸ Γ.withCenter))
    (fun q ↦ conj ((z : ℂ) ^ 2 * h g q z) * (Ψ f q z - m f q))
  simp only [MulAction.toPerm_apply] at hre
  rw [hre, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [map_mul, map_pow]
  ring

theorem continuousOn_h_arc (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    ContinuousOn (fun u ↦ h f q (ofComplex (arcPt u))) (uIcc (-(1 / 2) : ℝ) 0) :=
  (differentiableOn_h f q).continuousOn.comp continuous_arcPt.continuousOn
    fun _ hu ↦ arcPt_im_pos (sq_lt_one_of_mem_uIcc hu)

theorem continuousOn_deriv_arcHeight :
    ContinuousOn (deriv arcHeight) (uIcc (-(1 / 2) : ℝ) 0) := fun _ hu ↦
  (hasDerivAt_deriv_arcHeight (sq_lt_one_of_mem_uIcc hu)).continuousAt.continuousWithinAt

/-- `∫_ρ^i conj(h_q) dz̄ = conj(Ψ_q(ρ) − Ψ_q(i))`, times a constant `c`, summed. -/
theorem integral_arc_sum (c : SL(2, ℤ) ⧸ Γ.withCenter → ℂ) :
    ∫ u in (-(1 / 2) : ℝ)..0, (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        -(-∑ q : SL(2, ℤ) ⧸ Γ.withCenter, c q * conj (h g q (ofComplex (arcPt u)))) =
      ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, c q * conj (Ψ g q rhoPt - Ψ g q UpperHalfPlane.I) := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) : IntervalIntegrable
      (fun u ↦ c q * ((1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        conj (h g q (ofComplex (arcPt u))))) MeasureTheory.volume (-(1 / 2)) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul ((continuousOn_const.sub ((continuous_ofReal.comp_continuousOn
      continuousOn_deriv_arcHeight).mul continuousOn_const)).mul
      (Complex.continuous_conj.comp_continuousOn (continuousOn_h_arc g q)))
  have hK : (fun u ↦ (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
      -(-∑ q : SL(2, ℤ) ⧸ Γ.withCenter, c q * conj (h g q (ofComplex (arcPt u))))) =
      fun u ↦ ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, c q * ((1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        conj (h g q (ofComplex (arcPt u)))) := by
    funext u
    rw [neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hK, intervalIntegral.integral_finsetSum fun q _ ↦ hterm q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← integral_arc_h, ← intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [map_mul, map_add, map_one, Complex.conj_ofReal, conj_I]
  ring

/-- **The arc integral through the symbols**:
`∫_arc G₂ dz̄ = ∑_q m_f(q) conj(Ψ^g_q(ρ) − Ψ^g_q(i))`. -/
theorem arcG₂_eq_sum :
    arcG₂ f g = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      m f q * conj (Ψ g q rhoPt - Ψ g q UpperHalfPlane.I) := by
  rw [arcG₂, integral_arc_reflect (contDiffOn_G₂ f g).continuousOn (G₂_S f g),
    ← intervalIntegral.integral_neg, ← integral_arc_sum g (m f)]
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  simp only [K₂]
  ring

end Green

/-! ## The antiholomorphic form -/

section Anti

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f g : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- `H₂ = ∑_q conj(h^g_q Ψ^f_q)`, antiholomorphic. -/
noncomputable def H₂ (z : ℂ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, conj (h g q (ofComplex z) * Ψ f q z) * 1

theorem differentiableAt_hΨ (q : SL(2, ℤ) ⧸ Γ.withCenter) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w ↦ h g q (ofComplex w) * Ψ f q w) z :=
  (differentiableAt_h g q hz).mul (hasDerivAt_Ψ f q hz).differentiableAt

theorem contDiffOn_H₂ : ContDiffOn ℝ 1 (H₂ f g) upperSet := by
  have hU : IsOpen upperSet := isOpen_lt continuous_const Complex.continuous_im
  change ContDiffOn ℝ 1 (fun z ↦ ∑ q ∈ Finset.univ,
    conj (h g q (ofComplex z) * Ψ f q z) * 1) upperSet
  refine ContDiffOn.sum fun q _ ↦ ContDiffOn.mul ?_ contDiffOn_const
  have hc : ContDiff ℝ 1 (fun z : ℂ ↦ conj z) := Complex.conjCLE.contDiff
  have hd : DifferentiableOn ℂ (fun w ↦ h g q (ofComplex w) * Ψ f q w) upperSet :=
    fun _ hz ↦ (differentiableAt_hΨ f g q hz).differentiableWithinAt
  exact hc.comp_contDiffOn ((hd.contDiffOn hU).restrict_scalars ℝ)

theorem curl_H₂ {z : ℂ} (hz : 0 < z.im) :
    -I * fderiv ℝ (H₂ f g) z 1 - fderiv ℝ (H₂ f g) z I = 0 := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) : DifferentiableAt ℝ
      (fun w ↦ conj (h g q (ofComplex w) * Ψ f q w) * 1) z :=
    (Complex.conjCLE.differentiableAt.comp z
      ((differentiableAt_hΨ f g q hz).restrictScalars ℝ)).mul (differentiableAt_const _)
  have hfd : fderiv ℝ (H₂ f g) z = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      fderiv ℝ (fun w ↦ conj (h g q (ofComplex w) * Ψ f q w) * 1) z :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hterm q).hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [curl_conj_mul (B := fun _ ↦ (1 : ℂ)) (differentiableAt_hΨ f g q hz)
    (differentiableAt_const _), deriv_const]
  ring

theorem H₂_T (z : ℍ) : H₂ f g ((T • z : ℍ) : ℂ) = H₂ f g z := by
  have hz1 : ((T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd]
    push_cast
    ring
  simp only [H₂, ofComplex_apply]
  rw [hz1]
  simp_rw [h_T_smul, Ψ_add_one f _ z.im_pos]
  exact Fintype.sum_equiv (MulAction.toPerm T⁻¹) _ _ fun q ↦ rfl

theorem tendsto_H₂ : Tendsto (fun τ : ℍ ↦ H₂ f g τ) atImInfty (𝓝 0) := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) :
      Tendsto (fun τ : ℍ ↦ conj (h g q τ * Ψ f q τ) * 1) atImInfty (𝓝 0) := by
    have hp := (tendsto_h g q).mul (tendsto_Ψ f q)
    rw [mul_zero] at hp
    have hc := (Complex.continuous_conj.tendsto 0).comp hp
    rw [map_zero] at hc
    exact hc.congr fun τ ↦ by simp
  have := tendsto_finsetSum (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ.withCenter))
    fun q _ ↦ hterm q
  simp only [Finset.sum_const_zero] at this
  refine this.congr fun τ ↦ ?_
  simp [H₂, ofComplex_apply]

/-- The correction term of `H₂` under `S`. -/
noncomputable def K₃ (z : ℂ) : ℂ :=
  -∑ q : SL(2, ℤ) ⧸ Γ.withCenter, conj (m f q) * conj (h g q (ofComplex z))

theorem H₂_S (z : ℍ) : H₂ f g ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (H₂ f g z + K₃ f g z) := by
  simp only [H₂, K₃, ofComplex_apply]
  simp_rw [h_S_smul, Ψ_S_smul]
  have hre := Equiv.sum_comp (MulAction.toPerm S⁻¹ : Equiv.Perm (SL(2, ℤ) ⧸ Γ.withCenter))
    (fun q ↦ conj ((z : ℂ) ^ 2 * h g q z * (Ψ f q z - m f q)) * 1)
  simp only [MulAction.toPerm_apply] at hre
  rw [hre, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [map_mul, map_pow, map_sub]
  ring

/-- **The arc integral of `H₂` vanishes** (Green with zero curl). -/
theorem arcH₂_eq_zero :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * H₂ f g (arcPt u) =
      0 := by
  set B := ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
    H₂ f g (arcPt u)
  have hgreen : ∀ n : ℕ, B - topEdge (H₂ f g) n = 0 := by
    intro n
    have h := green_of_periodic (c := fun _ ↦ 0) (contDiffOn_H₂ f g)
      (fun z hz ↦ curl_H₂ f g hz) (H₂_T f g) (Nat.cast_nonneg n)
    rw [← h]
    simp
  have hlim : Tendsto (fun n : ℕ ↦ B - topEdge (H₂ f g) n) atTop (𝓝 (B - 0)) :=
    tendsto_const_nhds.sub ((tendsto_topEdge (tendsto_H₂ f g)).comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hlim (by simp only [hgreen]; exact tendsto_const_nhds)

theorem sum_m_mul_sub_eq_zero :
    ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, m f q * (Ψ g q rhoPt - Ψ g q UpperHalfPlane.I) = 0 := by
  have h := arcH₂_eq_zero f g
  rw [integral_arc_reflect (contDiffOn_H₂ f g).continuousOn (H₂_S f g),
    ← intervalIntegral.integral_neg] at h
  have h2 : ∫ u in (-(1 / 2) : ℝ)..0, -((1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
      K₃ f g (arcPt u)) = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        conj (m f q) * conj (Ψ g q rhoPt - Ψ g q UpperHalfPlane.I) := by
    rw [← integral_arc_sum g (fun q ↦ conj (m f q))]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    simp only [K₃]
    ring
  rw [h2] at h
  have h3 := congrArg conj h
  rw [map_sum, map_zero] at h3
  simpa only [map_mul, Complex.conj_conj] using h3

end Anti

/-! ## The two bilinear relations -/

section Relations

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (f g : CuspForm (Γ.map (mapGL ℝ)) 2)

omit [Γ.FiniteIndex] in
theorem S_S_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) : S • S • q = q := by
  rw [← mul_smul, S_mul_S']
  exact smul_eq_of_mem_center neg_one_mem_center q

omit [Γ.FiniteIndex] in
theorem σ_three (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    (S * T)⁻¹ • (S * T)⁻¹ • (S * T)⁻¹ • q = q := by
  rw [← mul_smul, ← mul_smul, show (S * T)⁻¹ * (S * T)⁻¹ * (S * T)⁻¹ = ((S * T) ^ 3)⁻¹ by
    rw [← inv_pow, pow_three, mul_assoc]]
  exact smul_eq_of_mem_center
    (Subgroup.inv_mem _ (by rw [ST_pow_three]; exact neg_one_mem_center)) q

theorem m_three_term (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    m f q + m f ((S * T)⁻¹ • q) + m f ((S * T)⁻¹ • (S * T)⁻¹ • q) = 0 :=
  three_term_of (MulAction.toPerm (S * T)⁻¹) σ_three (m f) (fun q ↦ Ψ f q rhoPt) (Ψ_rho f) q

/-- The arc sum `∑_q m_f(q) F(Ψ^g_q(ρ) − Ψ^g_q(i))`, multiplied by 6, through the symbols. -/
theorem six_mul_sum (F : ℂ →+* ℂ) :
    6 * ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        m f q * F (Ψ g q rhoPt - Ψ g q UpperHalfPlane.I) =
      ∑ q, m f q * F (m g ((S * T)⁻¹ • q)) - ∑ q, m f ((S * T)⁻¹ • q) * F (m g q) := by
  have hb := sum_mul_map_of_involution F (MulAction.toPerm S) S_S_smul (m f) (m g)
    (fun q ↦ Ψ g q UpperHalfPlane.I) (m_S_smul f) (Ψ_I g)
  have ha := sum_mul_map_of_order_three F (MulAction.toPerm (S * T)⁻¹) σ_three (m f) (m g)
    (fun q ↦ Ψ g q rhoPt) (m_three_term f) (Ψ_rho g)
  have hs := sum_symm_of_three_term F (MulAction.toPerm (S * T)⁻¹) σ_three (m f) (m g)
    (m_three_term g)
  simp only [MulAction.toPerm_apply] at hb ha hs
  have hsplit : ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      m f q * F (Ψ g q rhoPt - Ψ g q UpperHalfPlane.I) =
      ∑ q, m f q * F (Ψ g q rhoPt) - ∑ q, m f q * F (Ψ g q UpperHalfPlane.I) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_sub]
    ring
  rw [hsplit]
  linear_combination 2 * ha - 3 * hb + hs

/-- **(R1) The periods of two holomorphic differentials are isotropic**:
`∑_q m_f(q) m_g(q⋅ST) = ∑_q m_f(q⋅ST) m_g(q)`. -/
theorem riemannBilinear_first :
    ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, m f q * m g ((S * T)⁻¹ • q) =
      ∑ q, m f ((S * T)⁻¹ • q) * m g q := by
  have h := six_mul_sum f g (RingHom.id ℂ)
  simp only [RingHom.id_apply] at h
  rw [sum_m_mul_sub_eq_zero f g, mul_zero] at h
  linear_combination -h

/-- **(R2) The Petersson product through the intersection pairing**:
`⟨g, f⟩ = (i/12) ∑_q (m_f(q⋅ST) conj m_g(q) − m_f(q) conj m_g(q⋅ST))`. -/
theorem peterssonInnerCosets_eq_intersection :
    CuspForm.peterssonInnerCosets g f = I / 12 * ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      (m f ((S * T)⁻¹ • q) * conj (m g q) - m f q * conj (m g ((S * T)⁻¹ • q))) := by
  have h := six_mul_sum f g (starRingEnd ℂ)
  rw [← arcG₂_eq_sum, arcG₂_eq] at h
  rw [Finset.sum_sub_distrib]
  have hI : (I : ℂ) * I = -1 := I_mul_I
  linear_combination (-I / 12) * h + (CuspForm.peterssonInnerCosets g f) * hI

end Relations

end TauTrack.Manin.PeterssonSymbols
