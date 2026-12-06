module

public import TauTrack.Haberland.Formula
public import TauTrack.Manin.Level11Lattice
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import Mathlib.Tactic

/-!
# The Petersson norm of a weight-2 cusp form through its Manin symbols

For a finite-index `Γ ≤ SL(2, ℤ)` and a cusp form `f` of weight 2 on `Γ`, let `Q = SL(2, ℤ)/Γ·{±1}`
and, for `q ∈ Q`, `A_q = q.out⁻¹` (a representative of the right coset `Γ A_q`),
`h_q = f ∣ A_q`, and the Manin symbol `m(q) = ∫₀^{i∞} h_q(z) dz = ∫_{A_q 0}^{A_q ∞} f(z) dz`.
This file proves (`peterssonInnerCosets_eq`)

  `⟨f, f⟩ = (1/6) Im ∑_{q ∈ Q} m(q) · conj m(q ⋅ ST)`,

with `⟨f, f⟩` TauCeti's Petersson product over the cosets, `∑_q ∫_𝒟 |h_q|² dx dy`, and `q ⋅ ST`
the coset of `A_q S T` (`(ST)⁻¹ • q` in the left-coset notation of `Q`). This is the weight-2 case
of Haberland's formula at level `Γ` (Merel's formula for the Petersson norm through Manin
symbols; Paşol–Popa, arXiv:1202.5802, for general weight), and for a curve it is the Riemann
bilinear relation (`Level11Bilinear.lean`).

## The proof

The template is `Haberland/Formula.lean` (level one, general weight). Put
`Ψ_q(z) = ∫_z^{i∞} h_q` (`rayEichler`, `Ψ_q' = −h_q`) and `G = ∑_q conj(h_q) Ψ_q`.

* `G` is `1`-periodic: `h_q(z + 1) = h_{T⁻¹q}(z)`, `Ψ_q(z + 1) = Ψ_{T⁻¹q}(z)`, and `q ↦ T⁻¹ q` permutes
  `Q`. Its curl is `2i ∑_q |h_q|²`. Green's theorem on the truncated fundamental domain
  (`green_of_periodic`), and the limit, give `∫_arc G dz̄ = 2i ⟨f, f⟩`.
* Under `S`: `Ψ_q(Sz) = Ψ_{S⁻¹q}(z) − m(S⁻¹q)` (TauCeti's `eichlerIntegral_slash_apply`), so
  `G(Sz) = z̄² (G(z) − ∑_q m(q) conj h_q(z))`, and the reflection of the arc gives
  `∫_arc G dz̄ = ∑_q m(q) conj(Ψ_q(ρ) − Ψ_q(i))`.
* At `i` (fixed by `S`): `Ψ_q(i) = Ψ_{Sq}(i) + m(q)`, so `Im ∑_q m(q) conj Ψ_q(i) = 0`. At `ρ` (fixed
  by `ST`): `Ψ_q(ρ) = Ψ_{(ST)⁻¹q}(ρ) + m(q)`, and since `(ST)³ = −1` the sum
  `Im ∑_q m(q) conj Ψ_q(ρ)` is a third of `Im ∑_q m(q) conj m((ST)⁻¹q)`.

Numerically at level 11 both sides are `0.046900147873495…` (`scripts/numerics/level11_bilinear.py`).

Part of S36(c) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter OnePoint Matrix.SpecialLinearGroup ModularGroup ConjAct
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Haberland
open scoped MatrixGroups ModularForm Real ComplexConjugate Topology Pointwise Manifold

namespace TauTrack.Manin.PeterssonSymbols

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

variable {Γ : Subgroup SL(2, ℤ)}

/-! ## The cosets and the translated forms -/

section Cosets

/-- The representative `A_q = q.out⁻¹` of the right coset `Γ·{±1} A_q`. -/
noncomputable def rep (q : SL(2, ℤ) ⧸ Γ.withCenter) : SL(2, ℤ) := (q.out)⁻¹

/-- The conjugated group `A⁻¹ Γ A`, on which `f ∣ A` is a cusp form. -/
noncomputable abbrev conjGroup (Γ : Subgroup SL(2, ℤ)) (A : SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (mapGL ℝ A)⁻¹ • Γ.map (mapGL ℝ)

variable [Γ.FiniteIndex]

instance (A : SL(2, ℤ)) : (conjGroup Γ A).IsArithmetic := by
  simpa [conjGroup, ← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
    using Subgroup.IsArithmetic.conj (Γ.map (mapGL ℝ)) (mapGL ℚ A)⁻¹

variable (f : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- `f ∣ A`, as a cusp form on `A⁻¹ Γ A`. -/
noncomputable def tr (A : SL(2, ℤ)) : CuspForm (conjGroup Γ A) 2 :=
  _root_.CuspForm.translate f (mapGL ℝ A)

omit [Γ.FiniteIndex] in
theorem coe_tr (A : SL(2, ℤ)) : ⇑(tr f A) = ⇑f ∣[(2 : ℤ)] A := by
  rw [tr, CuspForm.coe_translate, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

/-- A width of `A⁻¹ Γ A` at `i∞`. -/
noncomputable def wd (A : SL(2, ℤ)) : ℝ := (conjGroup Γ A).strictWidthInfty

theorem wd_pos (A : SL(2, ℤ)) : 0 < wd (Γ := Γ) A := (conjGroup Γ A).strictWidthInfty_pos

omit [Γ.FiniteIndex] in
theorem wd_mem (A : SL(2, ℤ)) : wd (Γ := Γ) A ∈ (conjGroup Γ A).strictPeriods :=
  (conjGroup Γ A).strictWidthInfty_mem_strictPeriods

omit [Γ.FiniteIndex] in
/-- `f` is invariant under `Γ·{±1}` in weight 2. -/
theorem slash_of_mem_withCenter {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.withCenter) :
    ⇑f ∣[(2 : ℤ)] γ = ⇑f := by
  obtain ⟨c, -, hc⟩ := CuspForm.exists_slash_eq_smul_of_mem_withCenter (k := 2) hγ
  obtain ⟨γ', hγ', hcase⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
  rcases hcase with rfl | rfl
  · exact SlashInvariantFormClass.SL_slash_eq f _ hγ'
  · have hcoe : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 := mapGL_neg_one
    rw [← mul_neg_one γ', SlashAction.slash_mul, ModularForm.SL_slash (γ := (-1 : SL(2, ℤ))),
      hcoe, ModularForm.slash_neg_one, SlashInvariantFormClass.SL_slash_eq f _ hγ']
    funext τ
    simp

/-- `h_q = f ∣ A_q`. -/
noncomputable def h (q : SL(2, ℤ) ⧸ Γ.withCenter) : ℍ → ℂ := ⇑(tr f (rep q))

theorem h_eq (q : SL(2, ℤ) ⧸ Γ.withCenter) : h f q = ⇑f ∣[(2 : ℤ)] rep q := coe_tr f _

/-- **Moving the coset**: `h_{g q} = h_q ∣ g⁻¹`. -/
theorem h_smul (g : SL(2, ℤ)) (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    h f (g • q) = h f q ∣[(2 : ℤ)] g⁻¹ := by
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ.withCenter (g * q.out)
  have hq : (g • q : SL(2, ℤ) ⧸ Γ.withCenter) = QuotientGroup.mk (g * q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [h_eq, h_eq, rep, rep, hq, hγ, mul_inv_rev, mul_inv_rev, SlashAction.slash_mul,
    slash_of_mem_withCenter f (Subgroup.inv_mem _ γ.2), ← SlashAction.slash_mul]

theorem h_inv_smul (g : SL(2, ℤ)) (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    h f (g⁻¹ • q) = h f q ∣[(2 : ℤ)] g := by
  rw [h_smul, inv_inv]

omit [Γ.FiniteIndex] in
/-- Central elements act trivially on `Q`. -/
theorem smul_eq_of_mem_center {c : SL(2, ℤ)} (hc : c ∈ Subgroup.center SL(2, ℤ))
    (q : SL(2, ℤ) ⧸ Γ.withCenter) : c • q = q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
  change QuotientGroup.mk (c * x) = QuotientGroup.mk x
  rw [QuotientGroup.eq]
  have hcx : c * x = x * c := (Subgroup.mem_center_iff.mp hc x).symm
  rw [hcx, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Subgroup.withCenter_def]
  exact Subgroup.inv_mem _ (Subgroup.mem_sup_right hc)

/-- `S² = −1`, so `S⁻¹` and `S` act alike on `Q`. -/
theorem S_inv_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) : S⁻¹ • q = S • q := by
  have hS : S⁻¹ = S * (-1 : SL(2, ℤ)) := by
    rw [S_inv_eq_neg_S, mul_neg_one]
  rw [hS, mul_smul, smul_eq_of_mem_center (c := (-1 : SL(2, ℤ)))
    (Subgroup.mem_center_iff.mpr fun g ↦ by rw [mul_neg_one, neg_one_mul])]

theorem neg_one_mem_center : (-1 : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) :=
  Subgroup.mem_center_iff.mpr fun g ↦ by rw [mul_neg_one, neg_one_mul]

theorem S_mul_S' : S * S = (-1 : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `(ST)³ = −1`. -/
theorem ST_pow_three : (S * T) ^ 3 = (-1 : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Cosets

/-! ## The Eichler integrals and the Manin symbols of the cosets -/

section Eichler

variable [Γ.FiniteIndex] (f : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- `Ψ_q(z) = ∫_z^{i∞} h_q(τ) dτ` along the vertical ray. -/
noncomputable def Ψ (q : SL(2, ℤ) ⧸ Γ.withCenter) : ℂ → ℂ := rayEichler (h f q) 0

/-- **The Manin symbol of the coset**: `m(q) = ∫₀^{i∞} h_q = ∫_{A_q 0}^{A_q ∞} f`. -/
noncomputable def m (q : SL(2, ℤ) ⧸ Γ.withCenter) : ℂ := cuspIntegral (h f q) 𝟎 ∞

theorem m_eq (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    m f q = cuspIntegral f (mapGL ℚ (rep q) • 𝟎) (mapGL ℚ (rep q) • ∞) := by
  rw [m, h_eq, ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    ← ModularForm.rat_slash_mapGL, cuspIntegral_slash _ (det_mapGL_pos _)]

theorem hasDerivAt_Ψ (q : SL(2, ℤ) ⧸ Γ.withCenter) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Ψ f q) (-h f q (ofComplex z)) z :=
  hasDerivAt_rayEichler_zero (tr f (rep q)) (wd_pos _) (wd_mem _) hz

omit [Γ.FiniteIndex] in
theorem differentiableAt_h (q : SL(2, ℤ) ⧸ Γ.withCenter) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w ↦ h f q (ofComplex w)) z :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (tr f (rep q)))).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

/-- `h_q(z + 1) = h_{T⁻¹q}(z)`. -/
theorem h_T_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) (τ : ℍ) :
    h f q (T • τ) = h f (T⁻¹ • q) τ := by
  rw [h_inv_smul, ModularForm.SL_slash_apply]
  simp [ModularGroup.coe_T, denom]

/-- **`Ψ` under `T`**: `Ψ_q(z + 1) = Ψ_{T⁻¹q}(z)`. -/
theorem Ψ_add_one (q : SL(2, ℤ) ⧸ Γ.withCenter) {z : ℂ} (hz : 0 < z.im) :
    Ψ f q (z + 1) = Ψ f (T⁻¹ • q) z := by
  simp only [Ψ, rayEichler, pow_zero, mul_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hzt : 0 < (z + t * I).im := by simpa using add_pos hz ht
  have hzt1 : 0 < (z + 1 + t * I).im := by simpa using add_pos hz ht
  have hT : ofComplex (z + 1 + t * I) = T • ofComplex (z + t * I) := by
    apply UpperHalfPlane.ext
    rw [ofComplex_apply_of_im_pos hzt1, UpperHalfPlane.modular_T_smul, coe_vadd,
      ofComplex_apply_of_im_pos hzt]
    push_cast
    ring
  rw [hT, h_T_smul]

/-- `S⁻¹ ∞ = 0`. -/
theorem mapGL_S_inv_smul_infty : mapGL ℚ S⁻¹ • (∞ : OnePoint ℚ) = 𝟎 := by
  rw [mapGL_smul_infty', S_inv_eq_neg_S]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ModularGroup.coe_S]
  simp

theorem mapGL_S_smul_zero : mapGL ℚ S • 𝟎 = (∞ : OnePoint ℚ) := by
  rw [mapGL_smul_zero']
  simp [ModularGroup.S]

theorem mapGL_S_smul_infty' : mapGL ℚ S • (∞ : OnePoint ℚ) = 𝟎 := by
  rw [mapGL_smul_infty']
  simp [ModularGroup.S]

/-- **The two-term relation**: `m(S⁻¹q) = −m(q)`. -/
theorem m_S_inv_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) : m f (S⁻¹ • q) = -m f q := by
  rw [m, h_inv_smul, ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    ← ModularForm.rat_slash_mapGL, cuspIntegral_slash _ (det_mapGL_pos _),
    mapGL_S_smul_zero, mapGL_S_smul_infty', cuspIntegral_symm, m]

theorem m_S_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) : m f (S • q) = -m f q := by
  rw [← S_inv_smul, m_S_inv_smul]

/-- **`Ψ` under `S`**: `Ψ_q(Sτ) = Ψ_{S⁻¹q}(τ) − m(S⁻¹q)`. -/
theorem Ψ_S_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) (τ : ℍ) :
    Ψ f q (S • τ : ℍ) = Ψ f (S⁻¹ • q) τ - m f (S⁻¹ • q) := by
  have hf' : ⇑(tr f (rep (S⁻¹ • q))) = ⇑(tr f (rep q)) ∣[(2 : ℤ)] S := by
    change h f (S⁻¹ • q) = h f q ∣[(2 : ℤ)] S
    exact h_inv_smul f S q
  have key := TauCeti.CuspFormClass.eichlerIntegral_slash_apply (n := 0) (by norm_num)
    (tr f (rep q)) (wd_pos _) (wd_mem _) (tr f (rep (S⁻¹ • q))) (wd_pos _) (wd_mem _) S hf' τ
  simp only [zero_add, CharP.cast_eq_zero, neg_zero, pow_one, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, mul_one] at key
  rw [slash_zero_apply, mapGL_S_inv_smul_infty] at key
  have e1 := rayEichler_eq (tr f (rep q)) (wd_pos _) (wd_mem _) 0 (S • τ)
  have e2 := rayEichler_eq (tr f (rep (S⁻¹ • q))) (wd_pos _) (wd_mem _) 0 τ
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at e1 e2
  rw [Ψ, Ψ, m]
  change rayEichler (⇑(tr f (rep q))) 0 _ = rayEichler (⇑(tr f (rep (S⁻¹ • q)))) 0 _ -
    cuspIntegral (⇑(tr f (rep (S⁻¹ • q)))) 𝟎 ∞
  rw [e1, e2, key]
  have hc : (-2 * π * I : ℂ) ≠ 0 := neg_two_pi_I_ne_zero
  field_simp
  ring

end Eichler

/-! ## Green's theorem for `G = ∑_q conj(h_q) Ψ_q` -/

section Green

variable [Γ.FiniteIndex] (f : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- The boundary form `G = ∑_q conj(h_q) Ψ_q`. -/
noncomputable def G (z : ℂ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, conj (h f q (ofComplex z)) * Ψ f q z

theorem differentiableOn_h (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    DifferentiableOn ℂ (fun w ↦ h f q (ofComplex w)) upperSet := fun _ hz ↦
  (differentiableAt_h f q hz).differentiableWithinAt

theorem differentiableOn_Ψ (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    DifferentiableOn ℂ (Ψ f q) upperSet := fun _ hz ↦
  (hasDerivAt_Ψ f q hz).differentiableAt.differentiableWithinAt

theorem contDiffOn_G : ContDiffOn ℝ 1 (G f) upperSet := by
  have hU : IsOpen upperSet := isOpen_lt continuous_const Complex.continuous_im
  change ContDiffOn ℝ 1 (fun z ↦ ∑ q ∈ Finset.univ,
    conj (h f q (ofComplex z)) * Ψ f q z) upperSet
  refine ContDiffOn.sum fun q _ ↦ ContDiffOn.mul ?_ ?_
  · have hc : ContDiff ℝ 1 (fun z : ℂ ↦ conj z) := Complex.conjCLE.contDiff
    exact hc.comp_contDiffOn (((differentiableOn_h f q).contDiffOn hU).restrict_scalars ℝ)
  · exact ((differentiableOn_Ψ f q).contDiffOn hU).restrict_scalars ℝ

/-- **The curl of `G dz̄`**: `2i ∑_q conj(h_q) h_q`. -/
theorem curl_G {z : ℂ} (hz : 0 < z.im) :
    -I * fderiv ℝ (G f) z 1 - fderiv ℝ (G f) z I =
      2 * I * ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        conj (h f q (ofComplex z)) * h f q (ofComplex z) := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) :
      DifferentiableAt ℝ (fun w ↦ conj (h f q (ofComplex w)) * Ψ f q w) z :=
    (Complex.conjCLE.differentiableAt.comp z ((differentiableAt_h f q hz).restrictScalars ℝ)).mul
      ((hasDerivAt_Ψ f q hz).differentiableAt.restrictScalars ℝ)
  have hfd : fderiv ℝ (G f) z = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      fderiv ℝ (fun w ↦ conj (h f q (ofComplex w)) * Ψ f q w) z :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hterm q).hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [curl_conj_mul (differentiableAt_h f q hz) (hasDerivAt_Ψ f q hz).differentiableAt,
    (hasDerivAt_Ψ f q hz).deriv]
  ring

/-- **`G` is `1`-periodic.** -/
theorem G_T (z : ℍ) : G f ((T • z : ℍ) : ℂ) = G f z := by
  have hz1 : ((T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd]
    push_cast
    ring
  simp only [G, ofComplex_apply]
  rw [hz1]
  simp_rw [h_T_smul, Ψ_add_one f _ z.im_pos]
  exact Fintype.sum_equiv (MulAction.toPerm T⁻¹) _ _ fun q ↦ rfl

/-- **`G` vanishes at `i∞`.** -/
theorem tendsto_G : Tendsto (fun τ : ℍ ↦ G f τ) atImInfty (𝓝 0) := by
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) :
      Tendsto (fun τ : ℍ ↦ conj (h f q τ) * Ψ f q τ) atImInfty (𝓝 0) := by
    have : Fact (IsCusp ∞ (conjGroup Γ (rep q))) :=
      ⟨(conjGroup Γ (rep q)).isCusp_of_mem_strictPeriods (wd_pos _) (wd_mem _)⟩
    have hh : Tendsto (fun τ : ℍ ↦ h f q τ) atImInfty (𝓝 0) :=
      CuspFormClass.zero_at_infty (tr f (rep q))
    have hE := isZeroAtImInfty_eichlerIntegral (wd_pos (Γ := Γ) (rep q))
      (SlashInvariantFormClass.periodic_comp_ofComplex (tr f (rep q)) (wd_mem _))
      (ModularFormClass.holo (tr f (rep q))) (ModularFormClass.bdd_at_infty (tr f (rep q))) 0
    have hΨ : Tendsto (fun τ : ℍ ↦ Ψ f q τ) atImInfty (𝓝 0) := by
      have h2 := hE.const_mul (((Nat.factorial 0 : ℕ) : ℂ) / (-2 * π * I) ^ (0 + 1))
      rw [mul_zero] at h2
      refine h2.congr fun τ ↦ ?_
      exact (rayEichler_eq (tr f (rep q)) (wd_pos _) (wd_mem _) 0 τ).symm
    have hc := (Complex.continuous_conj.tendsto 0).comp hh
    rw [map_zero] at hc
    simpa using hc.mul hΨ
  have := tendsto_finsetSum (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ.withCenter))
    fun q _ ↦ hterm q
  simp only [Finset.sum_const_zero] at this
  refine this.congr fun τ ↦ ?_
  simp [G, ofComplex_apply]

end Green

/-! ## The area: Green's theorem and the limit -/

section Area

variable [Γ.FiniteIndex] (f : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- The arc integral `∫_arc G dz̄`, from `ρ` to `ρ + 1`. -/
noncomputable def arcG : ℂ :=
  ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G f (arcPt u)

/-- The area integrand `∑_q |h_q|²` at `x + iy`. -/
noncomputable def area (p : ℝ × ℝ) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter, conj (h f q (ofComplex (toC p))) * h f q (ofComplex (toC p))

theorem term_eq_planeIntegrand {p : ℝ × ℝ} (hp : p ∈ fdPlane) (F : ℍ → ℂ) :
    conj (F (ofComplex (toC p))) * F (ofComplex (toC p)) =
      planeIntegrand (fun τ ↦ petersson 2 F F τ) p := by
  have hpos : 0 < p.2 := (arcHeight_pos (sq_lt_one_of_mem_Icc hp.1)).trans_le hp.2
  have him : (toC p).im = p.2 := by simp [toC_apply]
  have hτim : (ofComplex (toC p)).im = p.2 := by
    rw [← UpperHalfPlane.coe_im, ofComplex_apply_of_im_pos (by rw [him]; exact hpos)]
    exact him
  rw [planeIntegrand, petersson, hτim]
  have hq2 : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  field_simp

theorem integrableOn_term (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    IntegrableOn (fun p ↦ conj (h f q (ofComplex (toC p))) * h f q (ofComplex (toC p)))
      fdPlane := by
  have hi := (integrableOn_fd_iff (fun τ ↦ petersson 2 (h f q) (h f q) τ)).mp
    (integrableOn_petersson_fd_left 2 (conjGroup Γ (rep q)) (tr f (rep q)) (tr f (rep q)))
  exact hi.congr_fun (fun p hp ↦ (term_eq_planeIntegrand hp (h f q)).symm) measurableSet_fdPlane

theorem integrableOn_area : IntegrableOn (area f) fdPlane := by
  have := integrable_finsetSum (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ.withCenter))
    fun q _ ↦ integrableOn_term f q
  exact this

/-- **The area integral is TauCeti's Petersson product over the cosets.** -/
theorem integral_area : ∫ p in fdPlane, area f p = CuspForm.peterssonInnerCosets f f := by
  rw [CuspForm.peterssonInnerCosets_def]
  simp only [area]
  rw [integral_finsetSum _ fun q _ ↦ integrableOn_term f q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (⇑f ∣[(2 : ℤ)] (q.out)⁻¹) = h f q from (h_eq f q).symm,
    UpperHalfPlane.peterssonInner_def, setIntegral_fd]
  exact setIntegral_congr_fun measurableSet_fdPlane fun p hp ↦ term_eq_planeIntegrand hp (h f q)

/-- **Green's theorem and the limit**: `∫_arc G dz̄ = 2i ⟨f, f⟩`. -/
theorem arcG_eq : arcG f = 2 * I * CuspForm.peterssonInnerCosets f f := by
  have hgreen : ∀ n : ℕ, ∫ p in fdTrunc n, 2 * I * area f p =
      arcG f - topEdge (G f) n := by
    intro n
    rw [← setIntegral_Icc_shear (fun p ↦ 2 * I * area f p)]
    exact green_of_periodic (c := fun z ↦ 2 * I * ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      conj (h f q (ofComplex z)) * h f q (ofComplex z)) (contDiffOn_G f)
      (fun z hz ↦ curl_G f hz) (G_T f) (Nat.cast_nonneg n)
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ p in fdTrunc n, 2 * I * area f p) atTop
      (𝓝 (∫ p in fdPlane, 2 * I * area f p)) := by
    have hl := tendsto_setIntegral_of_monotone (μ := volume) (f := fun p ↦ 2 * I * area f p)
      (fun n : ℕ ↦ measurableSet_fdTrunc n) (fdTrunc_mono.comp Nat.mono_cast)
      (by rw [iUnion_fdTrunc]; exact (integrableOn_area f).const_mul _)
    rwa [iUnion_fdTrunc] at hl
  have hlim2 : Tendsto (fun n : ℕ ↦ arcG f - topEdge (G f) n) atTop (𝓝 (arcG f - 0)) :=
    tendsto_const_nhds.sub ((tendsto_topEdge (tendsto_G f)).comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim2
  have hmain := tendsto_nhds_unique (hlim1.congr fun n ↦ hgreen n) hlim2
  rw [← hmain, integral_const_mul, integral_area]

end Area

/-! ## The arc -/

section Arc

/-- **The reflection of an arc integral**: if `G(Sz) = z̄² (G(z) + K(z))` on `ℍ`, then
`∫_arc G dz̄ = −∫_ρ^i K dz̄`. -/
theorem integral_arc_reflect {G K : ℂ → ℂ} (hGc : ContinuousOn G {z : ℂ | 0 < z.im})
    (hGS : ∀ z : ℍ, G ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (G z + K z)) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (arcPt u) =
      -∫ u in (-(1 / 2) : ℝ)..0, (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * K (arcPt u) := by
  set ψ : ℝ → ℂ := fun u ↦ (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * G (arcPt u) with hψ
  have hI : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), u ^ 2 < 1 := fun u hu ↦ sq_lt_one_of_mem_Icc hu
  have hcont : ContinuousOn ψ (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have hd : ContinuousOn (deriv arcHeight) (Icc (-(1 / 2) : ℝ) (1 / 2)) := fun u hu ↦
      (hasDerivAt_deriv_arcHeight (hI u hu)).continuousAt.continuousWithinAt
    refine (continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hd).mul
      continuousOn_const)).mul ?_
    exact hGc.comp continuous_arcPt.continuousOn fun u hu ↦ arcPt_im_pos (hI u hu)
  have hsub1 : Icc (-(1 / 2) : ℝ) 0 ⊆ Icc (-(1 / 2)) (1 / 2) :=
    Icc_subset_Icc le_rfl (by norm_num)
  have hsub2 : Icc (0 : ℝ) (1 / 2) ⊆ Icc (-(1 / 2)) (1 / 2) :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hint1 : IntervalIntegrable ψ MeasureTheory.volume (-(1 / 2)) 0 :=
    (hcont.mono hsub1).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable ψ MeasureTheory.volume 0 (1 / 2) :=
    (hcont.mono hsub2).intervalIntegrable_of_Icc (by norm_num)
  have hint3 : IntervalIntegrable (fun u ↦ ψ (-u)) MeasureTheory.volume (-(1 / 2)) 0 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact hcont.comp continuous_neg.continuousOn fun u hu ↦ by
      simp only [mem_Icc] at hu ⊢
      constructor <;> linarith [hu.1, hu.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hrefl : ∫ u in (0 : ℝ)..(1 / 2), ψ u = ∫ u in (-(1 / 2) : ℝ)..0, ψ (-u) := by
    rw [intervalIntegral.integral_comp_neg]
    simp only [neg_zero, neg_neg]
  rw [hrefl, ← intervalIntegral.integral_add hint1 hint3, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hu
  have hu1 : u ^ 2 < 1 := hI u (hsub1 hu)
  set z : ℍ := ofComplex (arcPt u) with hz
  have hzc : (z : ℂ) = arcPt u := by rw [hz, ofComplex_apply_of_im_pos (arcPt_im_pos hu1)]
  have hGS' : G (arcPt (-u)) = conj (arcPt u) ^ 2 * (G (arcPt u) + K (arcPt u)) := by
    have h := hGS z
    rw [← ofComplex_arcPt_neg hu1, hzc] at h
    rw [← h, ofComplex_apply_of_im_pos (arcPt_im_pos (by simpa using hu1))]
  simp only [hψ]
  rw [hGS', deriv_arcHeight_neg hu1]
  have ht := arc_tangent_identity hu1
  push_cast
  linear_combination (G (arcPt u) + K (arcPt u)) * ht

variable [Γ.FiniteIndex] (f : CuspForm (Γ.map (mapGL ℝ)) 2)

/-- The correction term of `G` under `S`: `K = −∑_q m(q) conj(h_q)`. -/
noncomputable def K (z : ℂ) : ℂ :=
  -∑ q : SL(2, ℤ) ⧸ Γ.withCenter, m f q * conj (h f q (ofComplex z))

theorem h_S_smul (q : SL(2, ℤ) ⧸ Γ.withCenter) (z : ℍ) :
    h f q (S • z) = (z : ℂ) ^ 2 * h f (S⁻¹ • q) z := by
  rw [h_inv_smul, ModularForm.SL_slash_apply, denom_S]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [zpow_neg, zpow_two, ← pow_two]
  field_simp

/-- **`G` under `S`**: `G(Sz) = z̄² (G(z) + K(z))`. -/
theorem G_S (z : ℍ) : G f ((S • z : ℍ) : ℂ) = conj (z : ℂ) ^ 2 * (G f z + K f z) := by
  simp only [G, K, ofComplex_apply]
  simp_rw [h_S_smul, Ψ_S_smul]
  have hre := Equiv.sum_comp (MulAction.toPerm S⁻¹ : Equiv.Perm (SL(2, ℤ) ⧸ Γ.withCenter))
    (fun q ↦ conj ((z : ℂ) ^ 2 * h f q z) * (Ψ f q z - m f q))
  simp only [MulAction.toPerm_apply] at hre
  rw [hre, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [map_mul, map_pow]
  ring

theorem continuousOn_G : ContinuousOn (G f) {z : ℂ | 0 < z.im} :=
  (contDiffOn_G f).continuousOn

/-- **The integral along the arc from `ρ` to `i`**: `∫_ρ^i h_q dz = Ψ_q(ρ) − Ψ_q(i)`. -/
theorem integral_arc_h (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    ∫ u in (-(1 / 2) : ℝ)..0, h f q (ofComplex (arcPt u)) *
        (1 + ((deriv arcHeight u : ℝ) : ℂ) * I) =
      Ψ f q rhoPt - Ψ f q UpperHalfPlane.I := by
  have hderiv : ∀ u ∈ uIcc (-(1 / 2) : ℝ) 0,
      HasDerivAt (fun u ↦ -Ψ f q (arcPt u))
        (h f q (ofComplex (arcPt u)) * (1 + ((deriv arcHeight u : ℝ) : ℂ) * I)) u := by
    intro u hu
    have hu' := sq_lt_one_of_mem_uIcc hu
    have hd := (hasDerivAt_Ψ f q (arcPt_im_pos hu')).comp u (hasDerivAt_arcPt hu')
    convert hd.neg using 1
    · funext x
      rfl
    · ring
  have hcont : ContinuousOn (fun u ↦ h f q (ofComplex (arcPt u)) *
      (1 + ((deriv arcHeight u : ℝ) : ℂ) * I)) (uIcc (-(1 / 2) : ℝ) 0) := by
    have hg : ContinuousOn (fun u ↦ h f q (ofComplex (arcPt u))) (uIcc (-(1 / 2) : ℝ) 0) :=
      (differentiableOn_h f q).continuousOn.comp continuous_arcPt.continuousOn
        fun u hu ↦ arcPt_im_pos (sq_lt_one_of_mem_uIcc hu)
    have hd : ContinuousOn (deriv arcHeight) (uIcc (-(1 / 2) : ℝ) 0) := fun u hu ↦
      (hasDerivAt_deriv_arcHeight (sq_lt_one_of_mem_uIcc hu)).continuousAt.continuousWithinAt
    exact hg.mul (continuousOn_const.add ((continuous_ofReal.comp_continuousOn hd).mul
      continuousOn_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    arcPt_zero, arcPt_neg_half]
  ring

/-- **The arc integral through the symbols**: `∫_arc G dz̄ = ∑_q m(q) conj(Ψ_q(ρ) − Ψ_q(i))`. -/
theorem arcG_eq_sum :
    arcG f = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      m f q * conj (Ψ f q rhoPt - Ψ f q UpperHalfPlane.I) := by
  rw [arcG, integral_arc_reflect (continuousOn_G f) (G_S f)]
  have hterm (q : SL(2, ℤ) ⧸ Γ.withCenter) : IntervalIntegrable
      (fun u ↦ m f q * ((1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        conj (h f q (ofComplex (arcPt u))))) MeasureTheory.volume (-(1 / 2)) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hg : ContinuousOn (fun u ↦ h f q (ofComplex (arcPt u))) (uIcc (-(1 / 2) : ℝ) 0) :=
      (differentiableOn_h f q).continuousOn.comp continuous_arcPt.continuousOn
        fun u hu ↦ arcPt_im_pos (sq_lt_one_of_mem_uIcc hu)
    have hd : ContinuousOn (deriv arcHeight) (uIcc (-(1 / 2) : ℝ) 0) := fun u hu ↦
      (hasDerivAt_deriv_arcHeight (sq_lt_one_of_mem_uIcc hu)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul ((continuousOn_const.sub ((continuous_ofReal.comp_continuousOn
      hd).mul continuousOn_const)).mul (Complex.continuous_conj.comp_continuousOn hg))
  have hK : (fun u ↦ (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * K f (arcPt u)) =
      fun u ↦ -∑ q : SL(2, ℤ) ⧸ Γ.withCenter, m f q * ((1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        conj (h f q (ofComplex (arcPt u)))) := by
    funext u
    rw [K, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hK, intervalIntegral.integral_neg, neg_neg,
    intervalIntegral.integral_finsetSum fun q _ ↦ hterm q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← integral_arc_h, ← intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [map_mul, map_add, map_one, Complex.conj_ofReal, conj_I]
  ring

end Arc

/-! ## Two identities for finite sums -/

section Sums

variable {ι : Type*} [Fintype ι]

/-- If `σ` is an involution, `m ∘ σ = −m` and `b = b ∘ σ + m`, then `∑ m conj b` is real. -/
theorem im_sum_mul_conj_of_involution (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ i) = i)
    (m b : ι → ℂ) (hm : ∀ i, m (σ i) = -m i) (hb : ∀ i, b i = b (σ i) + m i) :
    (∑ i, m i * conj (b i)).im = 0 := by
  have e1 : ∑ i, m i * conj (b (σ i)) = -∑ i, m i * conj (b i) := by
    rw [← Equiv.sum_comp σ (fun i ↦ m i * conj (b (σ i))), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm, hσ]
    ring
  have e2 : ∑ i, m i * conj (b i) =
      ∑ i, m i * conj (b (σ i)) + ∑ i, m i * conj (m i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hb i]
    rw [map_add]
    ring
  have hreal : (∑ i, m i * conj (m i)).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Complex.mul_conj]; simp
  rw [e1] at e2
  have := congrArg Complex.im e2
  rw [Complex.add_im, Complex.neg_im, hreal] at this
  linarith

/-- If `σ³ = 1` and `a = a ∘ σ + m`, then `3 Im ∑ m conj a = Im ∑ m conj (m ∘ σ)`. -/
theorem im_sum_mul_conj_of_order_three (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ (σ i)) = i)
    (m a : ι → ℂ) (ha : ∀ i, a i = a (σ i) + m i) :
    3 * (∑ i, m i * conj (a i)).im = (∑ i, m i * conj (m (σ i))).im := by
  have hm : ∀ i, m i = a i - a (σ i) := fun i ↦ by rw [ha i]; ring
  set Z := ∑ i, a i * conj (a (σ i)) with hZ
  set A := ∑ i, a i * conj (a i) with hA
  have e1 : ∑ i, a (σ i) * conj (a (σ (σ i))) = Z :=
    Equiv.sum_comp σ (fun i ↦ a i * conj (a (σ i)))
  have e2 : ∑ i, a (σ i) * conj (a (σ i)) = A := Equiv.sum_comp σ (fun i ↦ a i * conj (a i))
  have e4 : ∑ i, a (σ i) * conj (a i) = conj Z := by
    rw [hZ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  have e3 : ∑ i, a i * conj (a (σ (σ i))) = conj Z := by
    rw [← e4, ← Equiv.sum_comp σ (fun i ↦ a i * conj (a (σ (σ i))))]
    simp only [hσ]
  have hS1' : ∑ i, m i * conj (m (σ i)) = ∑ i, a i * conj (a (σ i)) -
      ∑ i, a i * conj (a (σ (σ i))) - ∑ i, a (σ i) * conj (a (σ i)) +
      ∑ i, a (σ i) * conj (a (σ (σ i))) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm i, hm (σ i), map_sub]
    ring
  have hS1 : ∑ i, m i * conj (m (σ i)) = Z - conj Z - A + Z := by
    rw [hS1', e1, e2, e3]
  have hS2 : ∑ i, m i * conj (a i) = A - conj Z := by
    rw [← e4, hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm i]
    ring
  have hAre : A.im = 0 := by
    rw [hA, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Complex.mul_conj]; simp
  rw [hS1, hS2]
  simp only [Complex.sub_im, Complex.add_im, Complex.conj_im, hAre]
  ring

end Sums

/-! ## The formula -/

section Formula

variable [Γ.FiniteIndex] (f : CuspForm (Γ.map (mapGL ℝ)) 2)

theorem S_smul_I : S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp

/-- **At `i`**: `Ψ_q(i) = Ψ_{Sq}(i) + m(q)`. -/
theorem Ψ_I (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    Ψ f q UpperHalfPlane.I = Ψ f (S • q) UpperHalfPlane.I + m f q := by
  have h := Ψ_S_smul f q UpperHalfPlane.I
  rw [S_smul_I, m_S_inv_smul, S_inv_smul] at h
  linear_combination h

/-- **At `ρ`**: `Ψ_q(ρ) = Ψ_{(ST)⁻¹q}(ρ) + m(q)`. -/
theorem Ψ_rho (q : SL(2, ℤ) ⧸ Γ.withCenter) :
    Ψ f q rhoPt = Ψ f ((S * T)⁻¹ • q) rhoPt + m f q := by
  have h := Ψ_S_smul f q (T • rhoPt)
  rw [S_smul_T_smul_rhoPt] at h
  have hT : ((T • rhoPt : ℍ) : ℂ) = (rhoPt : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd]
    push_cast
    ring
  rw [hT, Ψ_add_one f _ rhoPt.im_pos, m_S_inv_smul] at h
  rw [mul_inv_rev, mul_smul]
  linear_combination h

/-- **The Petersson norm through the Manin symbols** (weight 2, any finite-index `Γ`):

`⟨f, f⟩ = (1/6) Im ∑_q m(q) conj m(q ⋅ ST)`. -/
theorem peterssonInnerCosets_eq :
    CuspForm.peterssonInnerCosets f f =
      ((∑ q : SL(2, ℤ) ⧸ Γ.withCenter, m f q * conj (m f ((S * T)⁻¹ • q))).im / 6 : ℝ) := by
  set P := CuspForm.peterssonInnerCosets f f
  have hB := arcG_eq_sum f
  rw [arcG_eq] at hB
  have hsplit : ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      m f q * conj (Ψ f q rhoPt - Ψ f q UpperHalfPlane.I) =
      ∑ q, m f q * conj (Ψ f q rhoPt) - ∑ q, m f q * conj (Ψ f q UpperHalfPlane.I) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_sub]
    ring
  have hinv := im_sum_mul_conj_of_involution (MulAction.toPerm S) (fun q ↦ by
      simp only [MulAction.toPerm_apply, ← mul_smul]
      rw [S_mul_S']
      exact smul_eq_of_mem_center neg_one_mem_center q)
    (m f) (fun q ↦ Ψ f q UpperHalfPlane.I) (fun q ↦ m_S_smul f q) (fun q ↦ Ψ_I f q)
  have hthree := im_sum_mul_conj_of_order_three (MulAction.toPerm (S * T)⁻¹) (fun q ↦ by
      simp only [MulAction.toPerm_apply, ← mul_smul]
      rw [show (S * T)⁻¹ * ((S * T)⁻¹ * (S * T)⁻¹) = ((S * T) ^ 3)⁻¹ by
        rw [← inv_pow, pow_three]]
      exact smul_eq_of_mem_center
        (Subgroup.inv_mem _ (by rw [ST_pow_three]; exact neg_one_mem_center)) q)
    (m f) (fun q ↦ Ψ f q rhoPt) (fun q ↦ Ψ_rho f q)
  simp only [MulAction.toPerm_apply] at hinv hthree
  have him := congrArg Complex.im hB
  rw [hsplit, Complex.sub_im, hinv, sub_zero] at him
  have hP : (2 * I * P).im = 2 * P.re := by simp
  rw [hP] at him
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    linarith
  · simp only [Complex.ofReal_im]
    exact CuspForm.peterssonInnerCosets_self_im f

end Formula

end TauTrack.Manin.PeterssonSymbols
