module

public import TauTrack.PsiRankinSelberg.ShimuraUnfold
public import TauTrack.PsiRankinSelberg.ShimuraKernel
public import TauTrack.PsiRankinSelberg.ShimuraInputs
public import TauTrack.PsiRankinSelberg.RankinEuler
public import TauTrack.GrossZagier.QuadraticTwistChar
public import TauCeti.NumberTheory.ModularForms.Petersson.Hecke
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
public import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import Mathlib.Tactic

/-!
# Uniform analytic Rankin–Selberg theorem at `s = 1` (Gross 1987, §§7–8)

For every level `N ≥ 1`, every normalized weight-2 newform `f ∈ S₂(Γ₀(N))` with real Fourier
coefficients, and every negative fundamental discriminant `D < 0` with `gcd(N, |D|) = 1`:

1. **Petersson pairing for `(CuspForm, ModularForm)`, trace adjoint, and Hecke-orthogonality**
   (`peterssonInnerCosetsMF`, `traceMF`, `peterssonInnerCosetsMF_traceMF_right`,
    `peterssonInnerCosetsMF_heckeTCuspNat_left`,
    `peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne`).
2. **Holomorphic weight-1 Eisenstein series at `s = 1`** (`thetaK`, `E1ND`, `thetaKE1Prod`,
   `completedTwist_chi_one`, `holomorphic_twistFE_at_one`): the specialization at `s = 1` of
   `PsiRankinSelberg/TwistFE.lean`'s entire function `y⁻¹ Λ_φ(Mz, s)` equals `4 √|D| M · E1ND N hD_fund z`.
3. **Rankin–Selberg continuation, global Fubini, and unfolding** (`rsTheta`, `rsFEPair`,
   `rsLambda`, `differentiable_rsLambda`, `rsLambda_eq_integral`, `rsLambda_at_one`,
   `rsLambda_eq_dirichlet`).
4. **Euler product matching and headline central value formula** (`IsWeightTwoHeckeSeq`,
   `rankinSelberg_eulerProduct_eq`, `twistChiD`, `petersson_trace_eq_central_L_product`).
-/

@[expose] public section

open Complex MeasureTheory Filter Asymptotics Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularForm TauCeti.EisensteinSeries
open TauTrack.RankinSelberg TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.TwistTheta TauTrack.PsiRankinSelberg.TwistFE
  TauTrack.PsiRankinSelberg.ShimuraLink TauTrack.PsiRankinSelberg.ShimuraKernel TauTrack.PsiRankinSelberg.ShimuraUnfold
  TauTrack.PsiRankinSelberg.UnfoldGamma0 TauTrack.PsiRankinSelberg.PairingWeight TauTrack.PsiRankinSelberg.PrimitiveSplit
  TauTrack.PsiRankinSelberg.StripPair TauTrack.PsiRankinSelberg.ShimuraInputs
open TauTrack.GrossZagier.QuadraticTwistChar (chiD gaussSum_chiD)

open scoped Real ComplexConjugate ENNReal Topology MatrixGroups ModularForm Pointwise

namespace TauTrack.GrossZagier.RankinSelbergOne

/-! ## Section 1: Petersson pairing for `(CuspForm, ModularForm)`, trace adjoint,
Hecke-orthogonality -/

section PeterssonMF

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-- The un-normalized Petersson pairing `⟪f, g⟫_Γ` of a cusp form `f ∈ S_k(Γ)` and any modular
form `g ∈ M_k(Γ)`, defined as the coset sum over `SL(2, ℤ) / Γ·{±I}` matching
`CuspForm.peterssonInnerCosets`. -/
noncomputable def peterssonInnerCosetsMF
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
    UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] (q.out)⁻¹) (⇑g ∣[k] (q.out)⁻¹)

theorem peterssonInnerCosetsMF_def
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f g = ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
      UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] (q.out)⁻¹) (⇑g ∣[k] (q.out)⁻¹) := rfl

/-- When the second argument is a cusp form, `peterssonInnerCosetsMF` agrees with
`CuspForm.peterssonInnerCosets`. -/
@[simp]
theorem peterssonInnerCosetsMF_coe_cuspForm
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f (g : ModularForm (Γ.map (mapGL ℝ)) k) =
      CuspForm.peterssonInnerCosets f g :=
  (CuspForm.peterssonInnerCosets_def f g).symm

@[simp]
theorem peterssonInnerCosetsMF_zero_right (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f 0 = 0 := by
  simp [peterssonInnerCosetsMF]

@[simp]
theorem peterssonInnerCosetsMF_zero_left (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF 0 g = 0 := by
  simp [peterssonInnerCosetsMF]

@[simp]
theorem peterssonInnerCosetsMF_smul_right (c : ℂ)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f (c • g) = c * peterssonInnerCosetsMF f g := by
  simp only [peterssonInnerCosetsMF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_smul, ModularForm.SL_smul_slash]
  exact peterssonInner_smul_right k _ c _ _

@[simp]
theorem peterssonInnerCosetsMF_smul_left (c : ℂ)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF (c • f) g = conj c * peterssonInnerCosetsMF f g := by
  simp only [peterssonInnerCosetsMF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_smul, ModularForm.SL_smul_slash]
  exact peterssonInner_smul_left k _ c _ _

@[simp]
theorem peterssonInnerCosetsMF_add_right
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g₁ g₂ : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f (g₁ + g₂) =
      peterssonInnerCosetsMF f g₁ + peterssonInnerCosetsMF f g₂ := by
  simp only [peterssonInnerCosetsMF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_add, SlashAction.add_slash]
  exact peterssonInner_add_right k fd _ _ _
    (integrableOn_petersson_slash_left k _ f g₁ (q.out)⁻¹)
    (integrableOn_petersson_slash_left k _ f g₂ (q.out)⁻¹)

@[simp]
theorem peterssonInnerCosetsMF_add_left
    (f₁ f₂ : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF (f₁ + f₂) g =
      peterssonInnerCosetsMF f₁ g + peterssonInnerCosetsMF f₂ g := by
  simp only [peterssonInnerCosetsMF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_add, SlashAction.add_slash]
  exact peterssonInner_add_left k fd _ _ _
    (integrableOn_petersson_slash_left k _ f₁ g (q.out)⁻¹)
    (integrableOn_petersson_slash_left k _ f₂ g (q.out)⁻¹)

omit [Γ.FiniteIndex] in
private theorem exists_slash_eq_smul_of_mem_withCenter_MF {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.withCenter) :
    ∃ c : ℂ, conj c * c = 1 ∧
      ∀ {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k] (f : F),
        ⇑f ∣[k] γ = c • ⇑f := by
  obtain ⟨γ', hγ', hcase⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
  rcases hcase with rfl | rfl
  · exact ⟨1, by simp, fun f ↦ by rw [SlashInvariantFormClass.SL_slash_eq f _ hγ', one_smul]⟩
  · refine ⟨(-1 : ℂ) ^ k, ?_, fun f ↦ ?_⟩
    · have hreal : conj ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by simp
      rw [hreal, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
      norm_num
    · have hcoe : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 := mapGL_neg_one
      rw [← mul_neg_one γ', SlashAction.slash_mul, ModularForm.SL_slash (γ := (-1 : SL(2, ℤ))),
        hcoe, ModularForm.slash_neg_one, SlashInvariantFormClass.SL_slash_eq f _ hγ']
      rfl

omit [Γ.FiniteIndex] in
private theorem peterssonInner_slash_slash_of_mem_withCenter_MF
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ.withCenter) (β : SL(2, ℤ)) :
    UpperHalfPlane.peterssonInner k fd ((⇑f ∣[k] γ) ∣[k] β) ((⇑g ∣[k] γ) ∣[k] β) =
      UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] β) (⇑g ∣[k] β) := by
  obtain ⟨c, hc, hslash⟩ := exists_slash_eq_smul_of_mem_withCenter_MF (Γ := Γ) (k := k) hγ
  rw [hslash f, hslash g, ModularForm.SL_smul_slash, ModularForm.SL_smul_slash,
    peterssonInner_smul_left, peterssonInner_smul_right, ← mul_assoc, hc, one_mul]

omit [Γ.FiniteIndex] in
private theorem peterssonInner_slash_inv_out_MF
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) (δ : SL(2, ℤ)) :
    UpperHalfPlane.peterssonInner k fd
        (⇑f ∣[k] ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹)
        (⇑g ∣[k] ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹) =
      UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] δ⁻¹) (⇑g ∣[k] δ⁻¹) := by
  have hmem : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ ∈ Γ.withCenter :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have h := peterssonInner_slash_slash_of_mem_withCenter_MF f g hmem δ⁻¹
  have hcancel : ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ * δ⁻¹ =
      ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ := by group
  rwa [← SlashAction.slash_mul, ← SlashAction.slash_mul, hcancel] at h

/-- `peterssonInnerCosetsMF` equals a single integral over the fundamental domain
`⋃_q q⁻¹ • 𝒟ᵒ`. -/
theorem peterssonInnerCosetsMF_eq_peterssonInner
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f g =
      UpperHalfPlane.peterssonInner k
        (⋃ q : SL(2, ℤ) ⧸ Γ.withCenter, ((q.out)⁻¹ • fdo)) ⇑f ⇑g := by
  rw [UpperHalfPlane.peterssonInner_def, integral_iUnion_fintype
      (fun q ↦ (isOpen_smul_fdo _).measurableSet)
      (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter Γ)
      (fun q ↦ (UpperHalfPlane.integrableOn_petersson_sl_smul_fd_left
        k (Γ.map (mapGL ℝ)) f g _).mono_set (Set.smul_set_mono fdo_subset_fd)),
    peterssonInnerCosetsMF_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [UpperHalfPlane.peterssonInner_slash_slash_SL]
  have hae : ((((q.out)⁻¹ : SL(2, ℤ)) • fd : Set ℍ)) =ᵐ[volume]
      (((q.out)⁻¹ : SL(2, ℤ)) • fdo) := by
    rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
    exact (MeasureTheory.smul_set_ae_eq _).mpr fd_ae_eq_fdo
  rw [UpperHalfPlane.peterssonInner_congr_set hae, UpperHalfPlane.peterssonInner_def]

/-- On `Γ₀(M)`, `peterssonInnerCosetsMF` equals the integral over `ShimuraUnfold.domainN M`. -/
theorem peterssonInnerCosetsMF_Gamma0_eq_domainN {M : ℕ} [NeZero M]
    (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) k)
    (g : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f g =
      ∫ z in domainN M, UpperHalfPlane.petersson k ⇑f ⇑g z := by
  rw [peterssonInnerCosetsMF_eq_peterssonInner, ← UpperHalfPlane.peterssonInner_def]
  exact UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain k f g
    (ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma0 M))
    (ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo (Gamma0bar M))

/-- Restricting both arguments to a sublevel multiplies `peterssonInnerCosetsMF` by the index
`[Γ·{±I} : Γ'·{±I}]`. -/
theorem peterssonInnerCosetsMF_restrict_restrict {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    (hle : Γ'.map (mapGL ℝ) ≤ Γ.map (mapGL ℝ))
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF (CuspForm.restrict hle f) (ModularForm.restrict hle g) =
      (Γ'.withCenter.relIndex Γ.withCenter : ℂ) * peterssonInnerCosetsMF f g := by
  have hle' : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective mapGL_injective).mp hle
  have hwc : Γ'.withCenter ≤ Γ.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle'.trans Γ.le_withCenter, Γ.center_le_withCenter⟩
  let : Fintype (Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter) := Fintype.ofFinite _
  have key : ∀ (p : SL(2, ℤ) ⧸ Γ.withCenter)
      (i : Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter),
      UpperHalfPlane.peterssonInner k fd
        (⇑(CuspForm.restrict hle f) ∣[k]
          (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹)
        (⇑(ModularForm.restrict hle g) ∣[k]
          (((Subgroup.quotientEquivProdOfLE hwc).symm (p, i)).out)⁻¹) =
      UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] (p.out)⁻¹) (⇑g ∣[k] (p.out)⁻¹) := by
    intro p i
    induction i using QuotientGroup.induction_on with
    | H γ =>
      have hsymm : (Subgroup.quotientEquivProdOfLE hwc).symm (p, QuotientGroup.mk γ) =
          (QuotientGroup.mk (p.out * (γ : SL(2, ℤ))) : SL(2, ℤ) ⧸ Γ'.withCenter) := rfl
      rw [hsymm, peterssonInner_slash_inv_out_MF, CuspForm.coe_restrict, ModularForm.coe_restrict,
        mul_inv_rev, SlashAction.slash_mul, SlashAction.slash_mul,
        peterssonInner_slash_slash_of_mem_withCenter_MF f g (Γ.withCenter.inv_mem γ.property)]
  rw [peterssonInnerCosetsMF_def, peterssonInnerCosetsMF_def,
    ← (Subgroup.quotientEquivProdOfLE hwc).symm.sum_comp, Fintype.sum_prod_type]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

private theorem peterssonInnerCosetsMF_slash_of_inv_conjAct_eq {Γ' : Subgroup SL(2, ℤ)}
    [Γ'.FiniteIndex] {α : GL (Fin 2) ℝ} (hdet : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det)
    (hα : ConjAct.toConjAct α⁻¹ • Γ'.map (mapGL ℝ) = Γ.map (mapGL ℝ))
    {f : CuspForm (Γ'.map (mapGL ℝ)) k} {g : ModularForm (Γ'.map (mapGL ℝ)) k}
    {F : CuspForm (Γ.map (mapGL ℝ)) k} {G : ModularForm (Γ.map (mapGL ℝ)) k}
    (hF : ⇑F = ⇑f ∣[k] α) (hG : ⇑G = ⇑g ∣[k] α) :
    peterssonInnerCosetsMF F G =
      ((α : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) * peterssonInnerCosetsMF f g := by
  rw [peterssonInnerCosetsMF_eq_peterssonInner, peterssonInnerCosetsMF_eq_peterssonInner, hF, hG,
    UpperHalfPlane.peterssonInner_slash_slash_of_det_pos k hdet,
    UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain k f g
      (isFundamentalDomain_smul_of_inv_conjAct_eq hα
        (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ))
      (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ')]

/-! ### Trace adjoint for `(CuspForm, ModularForm)` -/

omit [Γ.FiniteIndex] in
private theorem coset_bijective_withCenter {Γ' : Subgroup SL(2, ℤ)}
    (hle : Γ' ≤ Γ) (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    {ι : Type*} (γ : ι → Γ)
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i) : Γ ⧸ Γ'.subgroupOf Γ)) :
    Function.Bijective (fun x : (SL(2, ℤ) ⧸ Γ.withCenter) × ι ↦
      (QuotientGroup.mk (x.1.out * (γ x.2 : SL(2, ℤ))) : SL(2, ℤ) ⧸ Γ'.withCenter)) := by
  have hwc : Γ'.withCenter ≤ Γ.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle.trans Γ.le_withCenter, Γ.center_le_withCenter⟩
  set j : ι → Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter :=
    fun i ↦ QuotientGroup.mk ⟨γ i, Γ.le_withCenter (γ i).property⟩
  have hj : Function.Bijective j := by
    refine ⟨fun i i' hii' ↦ hγ.1 (QuotientGroup.eq.mpr ?_), fun q ↦ ?_⟩
    · have hx : (γ i : SL(2, ℤ))⁻¹ * γ i' ∈ Γ ⊓ Γ'.withCenter :=
        ⟨Γ.mul_mem (Γ.inv_mem (γ i).property) (γ i').property,
          Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq (s := Γ'.withCenter.subgroupOf _)).mp hii')⟩
      rwa [Subgroup.inf_withCenter_eq_of_le hle hneg] at hx
    · obtain ⟨x, hx, hsign⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.property
      obtain ⟨i, hi⟩ := hγ.2 (QuotientGroup.mk ⟨x, hx⟩)
      have hix : (γ i : SL(2, ℤ))⁻¹ * x ∈ Γ' := by
        have := (QuotientGroup.eq (s := Γ'.subgroupOf Γ)).mp hi
        rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at this
      refine ⟨i, ?_⟩
      rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.mpr (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨_, hix, ?_⟩)
      rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rcases hsign with hsign | hsign <;> rw [hsign]
      · exact Or.inl rfl
      · exact Or.inr (mul_neg _ _)
  exact (Subgroup.quotientEquivProdOfLE' hwc Quotient.out Quotient.out_eq').symm.bijective.comp
    (Function.bijective_id.prodMap hj)

private theorem peterssonInnerCosetsMF_sum_slash_right {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    (hle : Γ' ≤ Γ) (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    {ι : Type*} [Fintype ι] (γ : ι → Γ)
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i) : Γ ⧸ Γ'.subgroupOf Γ))
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (h : ModularForm (Γ'.map (mapGL ℝ)) k)
    (H : ModularForm (Γ.map (mapGL ℝ)) k)
    (hH : ⇑H = ∑ i, ⇑h ∣[k] ((γ i : SL(2, ℤ)))⁻¹) :
    peterssonInnerCosetsMF f H =
      peterssonInnerCosetsMF (CuspForm.restrict (Subgroup.map_mono hle) f) h := by
  have hΦ := coset_bijective_withCenter hle hneg γ hγ
  rw [peterssonInnerCosetsMF_def, peterssonInnerCosetsMF_def,
    ← (Equiv.ofBijective _ hΦ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsummand : ∀ i, (⇑f ∣[k] (p.out)⁻¹) = (⇑f ∣[k] ((γ i : SL(2, ℤ))⁻¹ * (p.out)⁻¹)) :=
    fun i ↦ by
      rw [SlashAction.slash_mul, SlashInvariantFormClass.SL_slash_eq f _ (Γ.inv_mem (γ i).property)]
  rw [hH, SlashAction.sum_slash, UpperHalfPlane.peterssonInner_sum_right k fd Finset.univ _ _
    fun i _ ↦ by
      rw [hsummand i, ← SlashAction.slash_mul]
      simpa only [CuspForm.coe_restrict] using
        integrableOn_petersson_slash_left k _ (CuspForm.restrict (Subgroup.map_mono hle) f) h _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.ofBijective_apply, peterssonInner_slash_inv_out_MF, mul_inv_rev, hsummand i,
    CuspForm.coe_restrict, SlashAction.slash_mul, SlashAction.slash_mul]

private theorem peterssonInnerCosetsMF_sum_slash_left {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    (hle : Γ' ≤ Γ) (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    {ι : Type*} [Fintype ι] (γ : ι → Γ)
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i) : Γ ⧸ Γ'.subgroupOf Γ))
    (h : CuspForm (Γ'.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k)
    (F : CuspForm (Γ.map (mapGL ℝ)) k)
    (hF : ⇑F = ∑ i, ⇑h ∣[k] ((γ i : SL(2, ℤ)))⁻¹) :
    peterssonInnerCosetsMF F g =
      peterssonInnerCosetsMF h (ModularForm.restrict (Subgroup.map_mono hle) g) := by
  have hΦ := coset_bijective_withCenter hle hneg γ hγ
  rw [peterssonInnerCosetsMF_def, peterssonInnerCosetsMF_def,
    ← (Equiv.ofBijective _ hΦ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsummand : ∀ i, (⇑g ∣[k] (p.out)⁻¹) = (⇑g ∣[k] ((γ i : SL(2, ℤ))⁻¹ * (p.out)⁻¹)) :=
    fun i ↦ by
      rw [SlashAction.slash_mul, SlashInvariantFormClass.SL_slash_eq g _ (Γ.inv_mem (γ i).property)]
  rw [hF, SlashAction.sum_slash, UpperHalfPlane.peterssonInner_sum_left k fd Finset.univ _ _
    fun i _ ↦ by
      rw [hsummand i, ← SlashAction.slash_mul]
      simpa only [ModularForm.coe_restrict] using
        integrableOn_petersson_slash_left k _ h (ModularForm.restrict (Subgroup.map_mono hle) g) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.ofBijective_apply, peterssonInner_slash_inv_out_MF, mul_inv_rev, hsummand i,
    ModularForm.coe_restrict, SlashAction.slash_mul, SlashAction.slash_mul]

/-- **Trace adjoint on the right** for `peterssonInnerCosetsMF`: `⟪f, tr h⟫_Γ = ⟪f, h⟫_Γ'`
whenever `f ∈ S_k(Γ)` and `h ∈ M_k(𝒢)` with `Γ' = 𝒢 ∩ Γ` and `-I ∈ Γ → -I ∈ Γ'`. -/
theorem peterssonInnerCosetsMF_trace_right {𝒢 : Subgroup (GL (Fin 2) ℝ)} {Γ' : Subgroup SL(2, ℤ)}
    [Γ'.FiniteIndex] [𝒢.IsFiniteRelIndex (Γ.map (mapGL ℝ))]
    (hΓ' : Γ'.map (mapGL ℝ) = 𝒢 ⊓ Γ.map (mapGL ℝ))
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (h : ModularForm 𝒢 k) :
    peterssonInnerCosetsMF f (ModularForm.trace (Γ.map (mapGL ℝ)) h) =
      peterssonInnerCosetsMF (CuspForm.restrict (hΓ'.trans_le inf_le_right) f)
        (ModularForm.restrict (hΓ'.trans_le inf_le_left) h) := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  have hle : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective hinj).mp (hΓ'.trans_le inf_le_right)
  set e := Subgroup.equivMapOfInjective Γ (mapGL ℝ) hinj
  have key : ∀ y : Γ.map (mapGL ℝ), ((e.symm y : Γ) : SL(2, ℤ)) ∈ Γ' ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
    intro y
    have hy : mapGL ℝ ((e.symm y : Γ) : SL(2, ℤ)) = y := by
      rw [← Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
    rw [← Subgroup.mem_map_iff_mem hinj, hΓ', Subgroup.mem_inf, hy]
    exact and_iff_left y.property
  let : Fintype (Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) := Fintype.ofFinite _
  let E : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ≃ Γ ⧸ Γ'.subgroupOf Γ :=
    Quotient.congr e.symm.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv,
        ← map_mul, key]
  have hE : (fun q ↦ (QuotientGroup.mk (e.symm q.out) : Γ ⧸ Γ'.subgroupOf Γ)) = E := by
    funext q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  refine peterssonInnerCosetsMF_sum_slash_right hle hneg
    (fun q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ↦ e.symm q.out)
    (hE ▸ E.bijective) f _ _ ?_
  rw [ModularForm.coe_trace]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : (((e.symm q.out : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = (q.out : GL (Fin 2) ℝ) :=
    (Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply _))
  conv_lhs => rw [← Quotient.out_eq q]
  rw [SlashInvariantForm.quotientFunc_mk, ModularForm.coe_restrict, ModularForm.SL_slash,
    map_inv, map_inv, hq]

/-- **Trace adjoint on the left** for `peterssonInnerCosetsMF`: `⟪tr h, g⟫_Γ = ⟪h, g⟫_Γ'`
whenever `h ∈ S_k(𝒢)` and `g ∈ M_k(Γ)` with `Γ' = 𝒢 ∩ Γ` and `-I ∈ Γ → -I ∈ Γ'`. -/
theorem peterssonInnerCosetsMF_trace_left {𝒢 : Subgroup (GL (Fin 2) ℝ)} {Γ' : Subgroup SL(2, ℤ)}
    [Γ'.FiniteIndex] [𝒢.IsFiniteRelIndex (Γ.map (mapGL ℝ))]
    (hΓ' : Γ'.map (mapGL ℝ) = 𝒢 ⊓ Γ.map (mapGL ℝ))
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    (h : CuspForm 𝒢 k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF (CuspForm.trace (Γ.map (mapGL ℝ)) h) g =
      peterssonInnerCosetsMF (CuspForm.restrict (hΓ'.trans_le inf_le_left) h)
        (ModularForm.restrict (hΓ'.trans_le inf_le_right) g) := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  have hle : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective hinj).mp (hΓ'.trans_le inf_le_right)
  set e := Subgroup.equivMapOfInjective Γ (mapGL ℝ) hinj
  have key : ∀ y : Γ.map (mapGL ℝ), ((e.symm y : Γ) : SL(2, ℤ)) ∈ Γ' ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
    intro y
    have hy : mapGL ℝ ((e.symm y : Γ) : SL(2, ℤ)) = y := by
      rw [← Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
    rw [← Subgroup.mem_map_iff_mem hinj, hΓ', Subgroup.mem_inf, hy]
    exact and_iff_left y.property
  let : Fintype (Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) := Fintype.ofFinite _
  let E : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ≃ Γ ⧸ Γ'.subgroupOf Γ :=
    Quotient.congr e.symm.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv,
        ← map_mul, key]
  have hE : (fun q ↦ (QuotientGroup.mk (e.symm q.out) : Γ ⧸ Γ'.subgroupOf Γ)) = E := by
    funext q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  refine peterssonInnerCosetsMF_sum_slash_left hle hneg
    (fun q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ↦ e.symm q.out)
    (hE ▸ E.bijective) _ g _ ?_
  rw [CuspForm.coe_trace]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : (((e.symm q.out : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = (q.out : GL (Fin 2) ℝ) :=
    (Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply _))
  conv_lhs => rw [← Quotient.out_eq q]
  rw [SlashInvariantForm.quotientFunc_mk, CuspForm.coe_restrict, ModularForm.SL_slash,
    map_inv, map_inv, hq]

lemma isFiniteRelIndex_of_le {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    [H.FiniteIndex] : H.IsFiniteRelIndex K :=
  ⟨fun h ↦ Subgroup.FiniteIndex.index_ne_zero
    (by rw [← Subgroup.relIndex_mul_index hle, h, zero_mul])⟩

lemma isFiniteRelIndex_Gamma0_map {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    ((Gamma0 M).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 N).map (mapGL ℝ)) :=
  (isFiniteRelIndex_of_le (Gamma0_le_Gamma0_of_dvd hNM)).map (mapGL ℝ)

/-- Trace of a modular form from `Γ₀(M)` down to `Γ₀(N)` for `N ∣ M`. -/
noncomputable def traceMF (N M : ℕ) [NeZero N] [NeZero M] (hNM : N ∣ M)
    (g : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) k :=
  have := isFiniteRelIndex_Gamma0_map hNM
  ModularForm.trace ((Gamma0 N).map (mapGL ℝ)) g

/-- **Petersson adjoint of `traceMF`**: for `N ∣ M`, `f ∈ S_k(Γ₀(N))`, `g ∈ M_k(Γ₀(M))`,
`⟪f, tr g⟫_{Γ₀(N)} = ⟪f, g⟫_{Γ₀(M)}`. -/
theorem peterssonInnerCosetsMF_traceMF_right (N M : ℕ) [NeZero N] [NeZero M] (hNM : N ∣ M)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (g : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f (traceMF N M hNM g) =
      peterssonInnerCosetsMF
        (CuspForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hNM)) f) g := by
  have := isFiniteRelIndex_Gamma0_map hNM
  have hle : (Gamma0 M).map (mapGL ℝ) ≤ (Gamma0 N).map (mapGL ℝ) :=
    Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hNM)
  have hinf : (Gamma0 M).map (mapGL ℝ) = (Gamma0 M).map (mapGL ℝ) ⊓ (Gamma0 N).map (mapGL ℝ) :=
    (inf_eq_left.mpr hle).symm
  have hneg : (-1 : SL(2, ℤ)) ∈ Gamma0 N → (-1 : SL(2, ℤ)) ∈ Gamma0 M := fun _ ↦ by
    rw [Gamma0_mem]
    simp
  rw [traceMF, peterssonInnerCosetsMF_trace_right hinf hneg f g]
  rfl

/-! ### Hecke adjoint and Hecke-orthogonality for `(CuspForm, ModularForm)` -/

private lemma neg_one_mem_inf_comap_conjAct_MF {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (a : GL (Fin 2) ℝ)
    (h : (-1 : SL(2, ℤ)) ∈ Γ₁) (h' : (-1 : SL(2, ℤ)) ∈ Γ₂) :
    (-1 : SL(2, ℤ)) ∈ Γ₁ ⊓ (ConjAct.toConjAct a • Γ₂.map (mapGL ℝ)).comap (mapGL ℝ) := by
  refine Subgroup.mem_inf.mpr ⟨h, ?_⟩
  rw [Subgroup.mem_comap, mapGL_neg_one,
    Subgroup.mem_conjAct_smul_iff_of_commute (Commute.neg_one_right a)]
  exact ⟨-1, h', mapGL_neg_one⟩

private lemma conjAct_smul_map_inf_comap_eq_MF {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (α : GL (Fin 2) ℝ) :
    ConjAct.toConjAct α⁻¹ •
        (Γ₁ ⊓ (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).comap (mapGL ℝ)).map
          (mapGL ℝ) =
      (Γ₂ ⊓ (ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)).comap (mapGL ℝ)).map (mapGL ℝ) := by
  have hmul : α⁻¹ * α.adjugate⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α)⁻¹ := by
    rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, mul_inv_rev, inv_inv,
      inv_mul_cancel_left, map_inv]
  have hc : Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α)⁻¹ ∈
      Subgroup.center (GL (Fin 2) ℝ) :=
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ⟨_, rfl⟩
  rw [Subgroup.map_inf_comap, Subgroup.map_inf_comap, Subgroup.smul_inf, ← mul_smul, ← map_mul,
    hmul, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.center_le_normalizer _ hc),
    inf_comm (Γ₂.map (mapGL ℝ)), inf_comm]

private theorem peterssonInnerCosetsMF_trace_translate {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex]
    [Γ₂.FiniteIndex] {α : GL (Fin 2) ℝ} (hα : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det)
    [(ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)).IsFiniteRelIndex (Γ₂.map (mapGL ℝ))]
    [(ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).IsFiniteRelIndex
      (Γ₁.map (mapGL ℝ))]
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ₁ ↔ (-1 : SL(2, ℤ)) ∈ Γ₂)
    (f : CuspForm (Γ₁.map (mapGL ℝ)) k) (g : ModularForm (Γ₂.map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF (CuspForm.trace (Γ₂.map (mapGL ℝ)) (CuspForm.translate f α)) g =
      peterssonInnerCosetsMF f
        (ModularForm.trace (Γ₁.map (mapGL ℝ)) (ModularForm.translate g α.adjugate)) := by
  set 𝒢₁ := ConjAct.toConjAct α⁻¹ • Γ₁.map (mapGL ℝ)
  set 𝒢₂ := ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)
  have h₃ : (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₁ ⊓ Γ₂.map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have h₃' : (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₂ ⊓ Γ₁.map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have := Subgroup.finiteIndex_inf_comap Γ₂ 𝒢₁ (mapGL ℝ)
  have := Subgroup.finiteIndex_inf_comap Γ₁ 𝒢₂ (mapGL ℝ)
  have hneg₁ : (-1 : SL(2, ℤ)) ∈ Γ₂ → (-1 : SL(2, ℤ)) ∈ Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ) := fun h ↦
    neg_one_mem_inf_comap_conjAct_MF _ h (hneg.mpr h)
  have hneg₂ : (-1 : SL(2, ℤ)) ∈ Γ₁ → (-1 : SL(2, ℤ)) ∈ Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ) := fun h ↦
    neg_one_mem_inf_comap_conjAct_MF _ h (hneg.mp h)
  have hconj : ConjAct.toConjAct α⁻¹ • (Γ₁ ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) =
      (Γ₂ ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) := conjAct_smul_map_inf_comap_eq_MF α
  have hscal : α.adjugate * α =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α) := by
    rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, inv_mul_cancel_right]
  set d : ℂ := ((α : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2)
  have hd : d ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα.ne')
  have hC := peterssonInnerCosetsMF_slash_of_inv_conjAct_eq hα hconj
    (f := CuspForm.restrict (h₃'.trans_le inf_le_right) f)
    (g := ModularForm.restrict (h₃'.trans_le inf_le_left)
      (ModularForm.translate g α.adjugate))
    (F := CuspForm.restrict (h₃.trans_le inf_le_left) (CuspForm.translate f α))
    (G := d • ModularForm.restrict (h₃.trans_le inf_le_right) g)
    (by rw [CuspForm.coe_restrict, CuspForm.coe_translate, CuspForm.coe_restrict])
    (by rw [ModularForm.coe_restrict, ModularForm.coe_translate, ← SlashAction.slash_mul, hscal,
      ModularForm.slash_scalar, FunLike.coe_smul, ModularForm.coe_restrict,
      Matrix.GeneralLinearGroup.val_det_apply])
  rw [peterssonInnerCosetsMF_smul_right] at hC
  rw [peterssonInnerCosetsMF_trace_left h₃ hneg₁, mul_left_cancel₀ hd hC,
    ← peterssonInnerCosetsMF_trace_right h₃' hneg₂]

/-- **Petersson adjoint of `Tₙ` against any modular form**: for `gcd(n, N) = 1`, `f ∈ S_k(Γ₁(N))`,
and `g ∈ M_k(Γ₁(N))`, `⟪Tₙ f, g⟫ = ⟪f, ⟨n⟩⁻¹ (Tₙ g)⟫`. -/
theorem peterssonInnerCosetsMF_heckeTCuspNat_left {N n : ℕ} [NeZero N] [NeZero n] (k : ℤ)
    (hn : n.Coprime N) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF (heckeTCuspNat k n f) g =
      peterssonInnerCosetsMF f
        (diamondOp k (ZMod.unitOfCoprime n hn)⁻¹ (heckeTNat k n g)) := by
  have := isFiniteRelIndex_adjugate_natDiagGL hn
  have hdet : 0 < ((Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)
      (natDiagGL 2 ![1, n]) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    have h : Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ) (natDiagGL 2 ![1, n]) ∈
        Matrix.GLPos (Fin 2) ℝ :=
      (Matrix.GeneralLinearGroup.map_mem_glpos_iff
        (f := algebraMap ℚ ℝ) Rat.cast_strictMono.monotone).mpr
        (posDetInt_le_glpos 2 (natDiagGL_mem_posDetInt 2 ![1, n]))
    rwa [Matrix.mem_glpos] at h
  rw [TauCeti.heckeTCuspNat_eq_trace_translate,
    peterssonInnerCosetsMF_trace_translate hdet Iff.rfl,
    trace_translate_adjugate_natDiagGL_eq_diamondOp_heckeTNat k hn]

/-- **Hecke-orthogonality on `Γ₁(N)`**: if `f ∈ S_k(Γ₁(N))` and `g ∈ M_k(Γ₁(N), χ)` have distinct
Hecke eigenvalues (`conj α ≠ χ(n)⁻¹ β`) at some `n` coprime to `N`, then `⟪f, g⟫ = 0`. -/
theorem peterssonInnerCosetsMF_eq_zero_of_hecke_ne {N n : ℕ} [NeZero N] [NeZero n] (k : ℤ)
    {χ : (ZMod N)ˣ →* ℂˣ} (hn : n.Coprime N)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hgχ : g ∈ modFormCharSpace k χ) {α β : ℂ}
    (hf : heckeTCuspNat k n f = α • f) (hg : heckeTNat k n g = β • g)
    (hne : conj α ≠ (χ (ZMod.unitOfCoprime n hn) : ℂ)⁻¹ * β) :
    peterssonInnerCosetsMF f g = 0 := by
  have hcomm := DFunLike.congr_fun
    (commute_heckeTNat_diamondOp k n (ZMod.unitOfCoprime n hn)⁻¹).eq g
  simp only [mul_apply_eq_comp] at hcomm
  have hadj := peterssonInnerCosetsMF_heckeTCuspNat_left k hn f g
  rw [hf, ← hcomm, diamondOp_apply_of_mem_modFormCharSpace k χ _ hgχ, map_smul, hg, map_inv,
    Units.val_inv_eq_inv_val, smul_smul, peterssonInnerCosetsMF_smul_left,
    peterssonInnerCosetsMF_smul_right] at hadj
  have hdiff : (conj α - (χ (ZMod.unitOfCoprime n hn) : ℂ)⁻¹ * β) *
      peterssonInnerCosetsMF f g = 0 := by
    linear_combination hadj
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- **Hecke-orthogonality on `Γ₀(N)`** (in particular, every weight-2 Eisenstein series is
orthogonal to any eigenform `f ∈ S₂(Γ₀(N))` with `a_p(f) ≠ p + 1` at some prime `p ∤ N`). -/
theorem peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne {N n : ℕ} [NeZero N] [NeZero n] (k : ℤ)
    (hn : n.Coprime N) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {α β : ℂ}
    (hf : heckeTCuspNat k n (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f) =
      α • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f)
    (hg : heckeTNat k n (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) g) =
      β • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) g)
    (hne : conj α ≠ β) :
    peterssonInnerCosetsMF f g = 0 := by
  have hle : (Gamma1 N).map (mapGL ℝ) ≤ (Gamma0 N).map (mapGL ℝ) :=
    Subgroup.map_mono (Gamma1_le_Gamma0 N)
  have hg1 : ModularForm.restrict hle g ∈ modFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) :=
    (mem_modFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
      rw [ModularForm.coe_restrict]
      exact SlashInvariantFormClass.slash_action_eq g γ hγ
  have h0 := peterssonInnerCosetsMF_eq_zero_of_hecke_ne k hn _ _ hg1 hf hg (by simpa using hne)
  rw [peterssonInnerCosetsMF_restrict_restrict hle f g] at h0
  have hwc : (Gamma1 N).withCenter ≤ (Gamma0 N).withCenter :=
    Subgroup.withCenter_le_iff.mpr
      ⟨(Gamma1_le_Gamma0 N).trans (Gamma0 N).le_withCenter, (Gamma0 N).center_le_withCenter⟩
  have : (Gamma1 N).withCenter.IsFiniteRelIndex (Gamma0 N).withCenter :=
    isFiniteRelIndex_of_le hwc
  have hidx : ((Gamma1 N).withCenter.relIndex (Gamma0 N).withCenter : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Subgroup.relIndex_ne_zero (H := (Gamma1 N).withCenter)
      (K := (Gamma0 N).withCenter))
  exact (mul_eq_zero.mp h0).resolve_left hidx

end PeterssonMF

/-! ## Section 2: Holomorphic weight-1 Eisenstein series at `s = 1` -/

section WeightOneAtOne

private lemma ne_one_of_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hodd : χ.Odd) :
    q ≠ 1 := by
  intro h
  have h1 : χ = 1 := χ.level_one' h
  rw [h1] at hodd
  exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one

private instance neZero_div_of_mem_divisors {N : ℕ} [NeZero N] (t : {x // x ∈ N.divisors}) :
    NeZero (N / (t : ℕ)) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors t.2))
    (Nat.pos_of_mem_divisors t.2)).ne'⟩

private lemma coe_normalizedCharE1MF_congr {N₁ N₂ M M' : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero M] [NeZero M'] (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂)
    (hM : M = M') (h : N₁ * N₂ ∣ M) (h' : N₁ * N₂ ∣ M') :
    ⇑(normalizedCharE1MF (N := M) χ₁ χ₂ h) = ⇑(normalizedCharE1MF (N := M') χ₁ χ₂ h') := by
  subst hM; rfl

/-! ### Elementary Cauchy–Schlömilch integrals -/

/-- `∫₀^∞ (a + b/t) t^{-1/2} exp(-(a²t + b²/t)) dt = 2 √π exp(-2ab)` for `a, b > 0`. -/
private theorem integral_Ioi_cauchySchlomilch_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), (a + b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t)) =
      2 * Real.sqrt π * Real.exp (-(2 * a * b)) := by
  -- Step 1: substitute `t = v²` on `Ioi 0`
  have hsq_img : (fun v : ℝ ↦ v ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hsq_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ ↦ v ^ 2) (2 * v) (Ioi 0) v :=
    fun v _ ↦ by
      simpa using (hasDerivAt_pow 2 v).hasDerivWithinAt
  have hsq_inj : InjOn (fun v : ℝ ↦ v ^ 2) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    nlinarith [sq_nonneg (x - y)]
  rw [← hsq_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsq_deriv hsq_inj]
  have hstep1 : ∀ v ∈ Ioi (0 : ℝ),
      |2 * v| • ((a + b / v ^ 2) * (v ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(a ^ 2 * v ^ 2 + b ^ 2 / v ^ 2))) =
      (2 * Real.exp (-(2 * a * b))) *
        ((a + b / v ^ 2) * Real.exp (-((a * v - b / v) ^ 2))) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hpow : (v ^ 2) ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hexp : -(a ^ 2 * v ^ 2 + b ^ 2 / v ^ 2) = -(2 * a * b) + -((a * v - b / v) ^ 2) := by
      field_simp; ring
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * v), hpow, hexp, Real.exp_add]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hstep1, integral_const_mul]
  -- Step 2: substitute `w = a v - b / v` (`Ioi 0 → univ`)
  let φ : ℝ → ℝ := fun v ↦ a * v - b / v
  have hφ_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (a + b / v ^ 2) (Ioi 0) v := fun v hv ↦ by
    have hv0 : (v : ℝ) ≠ 0 := (show (0 : ℝ) < v from hv).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ a * x) a v := by simpa using (hasDerivAt_id v).const_mul a
    have h2 : HasDerivAt (fun x : ℝ ↦ b / x) (-b / v ^ 2) v := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hv0).const_mul b
    convert (h1.sub h2).hasDerivWithinAt using 1
    ring
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have h1 : a * (x - y) + b * (x - y) / (x * y) = 0 := by
      have : a * x - b / x = a * y - b / y := hxy
      field_simp at this ⊢
      linarith
    have h2 : (x - y) * (a + b / (x * y)) = 0 := by
      rw [← h1]; ring
    have hpos : 0 < a + b / (x * y) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpos.ne')
  have hφ_img : φ '' Ioi (0 : ℝ) = Set.univ := by
    ext w
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    set s := Real.sqrt (w ^ 2 + 4 * a * b) with hs_def
    have hdisc : 0 < w ^ 2 + 4 * a * b := by positivity
    have hs_sq : s ^ 2 = w ^ 2 + 4 * a * b := Real.sq_sqrt hdisc.le
    have hws : |w| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith [mul_pos ha hb])
    have hv_pos : 0 < (w + s) / (2 * a) := by
      have : -w < s := (neg_le_abs w).trans_lt hws
      exact div_pos (by linarith) (by positivity)
    refine ⟨(w + s) / (2 * a), hv_pos, ?_⟩
    simp only [φ]
    have hws0 : w + s ≠ 0 := by
      have : -w < s := (neg_le_abs w).trans_lt hws
      linarith
    field_simp
    linear_combination hs_sq
  have hstep2 : ∫ v in Ioi (0 : ℝ), (a + b / v ^ 2) * Real.exp (-((a * v - b / v) ^ 2)) =
      Real.sqrt π := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun w : ℝ ↦ Real.exp (-(w ^ 2)))
    rw [hφ_img, Measure.restrict_univ] at h
    have hgauss : ∫ w : ℝ, Real.exp (-(w ^ 2)) = Real.sqrt π := by
      simpa using integral_gaussian (1 : ℝ)
    dsimp only [φ] at h
    rw [← hgauss, h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < a + b / v ^ 2)]
  rw [hstep2]
  ring

/-- `∫₀^∞ (a - b/t) t^{-1/2} exp(-(a²t + b²/t)) dt = 0` for `a, b > 0`. -/
private theorem integral_Ioi_cauchySchlomilch_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), (a - b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t)) =
      0 := by
  let c : ℝ := (b / a) ^ 2
  have hc : 0 < c := by positivity
  let ψ : ℝ → ℝ := fun u ↦ c * u⁻¹
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi, ψ]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro ht; exact ⟨c * t⁻¹, by positivity, by field_simp⟩
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (-(c * (u ^ 2)⁻¹)) (Ioi 0) u :=
    fun u hu ↦ by
      have hu0 : u ≠ 0 := (show (0 : ℝ) < u from hu).ne'
      convert ((hasDerivAt_inv hu0).const_mul c).hasDerivWithinAt using 1
      ring
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := fun x _ y _ hxy ↦ by
    have : x⁻¹ = y⁻¹ := mul_left_cancel₀ hc.ne' hxy
    exact inv_injective this
  set I := ∫ t in Ioi (0 : ℝ), (a - b / t) * t ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(a ^ 2 * t + b ^ 2 / t))
  have hneg : I = -I := by
    conv_lhs => rw [show I = ∫ t in ψ '' Ioi (0 : ℝ), (a - b / t) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 * t + b ^ 2 / t)) by rw [hψ_img]]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : (0 : ℝ) < u := hu
    have hψ0 : 0 < ψ u := by simp only [ψ]; positivity
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < c * (u ^ 2)⁻¹)]
    have hpow : (ψ u) ^ (-(1 / 2 : ℝ)) = (a / b) * u ^ (1 / 2 : ℝ) := by
      simp only [ψ, c]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hu0.le,
        ← Real.rpow_natCast (b / a) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_div,
        Real.rpow_neg hu0.le, inv_inv]
    have hpow2 : (u ^ 2)⁻¹ * u ^ (1 / 2 : ℝ) = u⁻¹ * u ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0,
        ← Real.rpow_neg_one, ← Real.rpow_add hu0]
      congr 1; norm_num
    have hexp : a ^ 2 * ψ u + b ^ 2 / ψ u = a ^ 2 * u + b ^ 2 / u := by
      simp only [ψ, c]; field_simp; ring
    rw [hpow, hexp]
    have hpre : c * (u ^ 2)⁻¹ * ((a - b / ψ u) * (a / b * u ^ (1 / 2 : ℝ))) =
        -((a - b / u) * u ^ (-(1 / 2 : ℝ))) := by
      have h1 : (a - b / ψ u) * (c * (a / b)) = b - a * u := by
        simp only [ψ, c]; field_simp
      calc c * (u ^ 2)⁻¹ * ((a - b / ψ u) * (a / b * u ^ (1 / 2 : ℝ)))
          = ((a - b / ψ u) * (c * (a / b))) * ((u ^ 2)⁻¹ * u ^ (1 / 2 : ℝ)) := by ring
        _ = (b - a * u) * (u⁻¹ * u ^ (-(1 / 2 : ℝ))) := by rw [h1, hpow2]
        _ = -((a - b / u) * u ^ (-(1 / 2 : ℝ))) := by field_simp; ring
    calc c * (u ^ 2)⁻¹ * ((a - b / ψ u) * (a / b * u ^ (1 / 2 : ℝ)) *
            Real.exp (-(a ^ 2 * u + b ^ 2 / u)))
        = (c * (u ^ 2)⁻¹ * ((a - b / ψ u) * (a / b * u ^ (1 / 2 : ℝ)))) *
            Real.exp (-(a ^ 2 * u + b ^ 2 / u)) := by ring
      _ = -((a - b / u) * u ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * u + b ^ 2 / u))) := by
          rw [hpre]; ring
  linarith

private theorem integrableOn_cauchySchlomilch_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ (a + b / t) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 * t + b ^ 2 / t))) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ (a + b / t) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 * t + b ^ 2 / t))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
    exact (((continuousAt_const.add (continuousAt_const.div continuousAt_id ht0)).mul
      (continuousAt_id.rpow_const (Or.inl ht0))).mul
      (Real.continuous_exp.continuousAt.comp (((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.div continuousAt_id ht0)).neg))).continuousWithinAt
  -- Bound on `Ioc 0 1` and `Ioi 1` using `exp(-u) ≤ 2! / u²`
  have h1 : IntegrableOn (fun t : ℝ ↦ (a + b / t) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 * t + b ^ 2 / t))) (Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (a + b) * Real.exp (-(a ^ 2 * t))) (Ioi 1) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := a ^ 2)
        (by norm_num) one_pos (by positivity)
      refine IntegrableOn.congr_fun
        ((h.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (a + b))
        (fun t _ ↦ by simp [Real.rpow_zero, Real.rpow_one]) measurableSet_Ioi
    refine hdom.mono' (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have ht1 : 1 ≤ t := le_of_lt ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hbt : b / t ≤ b := div_le_self hb.le ht1
    have htp : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have hexp : Real.exp (-(a ^ 2 * t + b ^ 2 / t)) ≤ Real.exp (-(a ^ 2 * t)) :=
      Real.exp_le_exp.mpr (by linarith [div_pos (pow_pos hb 2) ht0])
    calc (a + b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))
        ≤ (a + b) * 1 * Real.exp (-(a ^ 2 * t)) := by gcongr
      _ = (a + b) * Real.exp (-(a ^ 2 * t)) := by ring
  have h2 : IntegrableOn (fun t : ℝ ↦ (a + b / t) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 * t + b ^ 2 / t))) (Ioc 0 1) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (a + b) * (2 / b ^ 4)) (Ioc 0 1) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' (hm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-(a ^ 2 * t + b ^ 2 / t)) ≤ 2 * t ^ 2 / b ^ 4 := by
      have h3 := exp_neg_le_factorial_div (div_pos (pow_pos hb 2) ht0) 2
      have h4 : Real.exp (-(a ^ 2 * t + b ^ 2 / t)) ≤ Real.exp (-(b ^ 2 / t)) :=
        Real.exp_le_exp.mpr (by linarith [mul_pos (pow_pos ha 2) ht0])
      refine h4.trans (h3.trans (le_of_eq ?_))
      simp only [Nat.factorial]
      field_simp
      ring
    have hpow : t ^ (-(1 / 2 : ℝ)) * t ^ 2 = t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
    have hpow' : t ^ (-(1 / 2 : ℝ)) * t ^ 2 / t = t ^ (1 / 2 : ℝ) := by
      rw [hpow, ← Real.rpow_sub_one ht0.ne']; norm_num
    have hle1 : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
    have hle2 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
    calc (a + b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))
        ≤ (a + b / t) * t ^ (-(1 / 2 : ℝ)) * (2 * t ^ 2 / b ^ 4) := by gcongr
      _ = (a * (t ^ (-(1 / 2 : ℝ)) * t ^ 2) + b * (t ^ (-(1 / 2 : ℝ)) * t ^ 2 / t)) *
            (2 / b ^ 4) := by field_simp
      _ = (a * t ^ (3 / 2 : ℝ) + b * t ^ (1 / 2 : ℝ)) * (2 / b ^ 4) := by rw [hpow', hpow]
      _ ≤ (a * 1 + b * 1) * (2 / b ^ 4) := by gcongr
      _ = (a + b) * (2 / b ^ 4) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h2.union h1

/-- Unified integral for `c, m ∈ ℤ \ {0}` and `α > 0`:
`∫₀^∞ (c + m/t) t^{-1/2} exp(-α²(c²t + m²/t)) dt` equals `2√π/α · sign(c) exp(-2α²|cm|)` if
`c m > 0` and `0` if `c m < 0`. -/
private theorem integral_Ioi_cm {α : ℝ} (hα : 0 < α) {c m : ℤ} (hc : c ≠ 0) (hm : m ≠ 0) :
    ∫ t in Ioi (0 : ℝ), ((c : ℝ) + (m : ℝ) / t) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-α ^ 2 * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) =
      if 0 < c * m then
        (if 0 < c then (1 : ℝ) else -1) * (2 * Real.sqrt π / α) *
          Real.exp (-(2 * α ^ 2 * |(c : ℝ)| * |(m : ℝ)|))
      else 0 := by
  set a : ℝ := α * |(c : ℝ)| with ha_def
  set b : ℝ := α * |(m : ℝ)| with hb_def
  have ha : 0 < a := mul_pos hα (abs_pos.mpr (Int.cast_ne_zero.mpr hc))
  have hb : 0 < b := mul_pos hα (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
  have hexp : ∀ t : ℝ, -α ^ 2 * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t) = -(a ^ 2 * t + b ^ 2 / t) := by
    intro t; simp only [a, b, mul_pow, sq_abs]; ring
  have h2ab : 2 * a * b = 2 * α ^ 2 * |(c : ℝ)| * |(m : ℝ)| := by simp only [a, b]; ring
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos <;> rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · -- `c < 0, m < 0`
    have hcm : 0 < c * m := mul_pos_of_neg_of_neg hc_neg hm_neg
    simp only [hcm, ↓reduceIte, not_lt.mpr hc_neg.le]
    have hfc : (c : ℝ) = -a / α := by
      rw [ha_def, abs_of_neg (Int.cast_lt_zero.mpr hc_neg)]; field_simp
    have hfm : (m : ℝ) = -b / α := by
      rw [hb_def, abs_of_neg (Int.cast_lt_zero.mpr hm_neg)]; field_simp
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ((c : ℝ) + (m : ℝ) / t) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-α ^ 2 * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) =
        -(1 / α) * ((a + b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))) := by
      intro t _
      rw [hexp, hfc, hfm]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_cauchySchlomilch_add ha hb, h2ab]
    ring
  · -- `c < 0, m > 0`
    have hcm : ¬ (0 < c * m) := not_lt.mpr (mul_neg_of_neg_of_pos hc_neg hm_pos).le
    simp only [hcm, ↓reduceIte]
    have hfc : (c : ℝ) = -a / α := by
      rw [ha_def, abs_of_neg (Int.cast_lt_zero.mpr hc_neg)]; field_simp
    have hfm : (m : ℝ) = b / α := by
      rw [hb_def, abs_of_pos (Int.cast_pos.mpr hm_pos)]; field_simp
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ((c : ℝ) + (m : ℝ) / t) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-α ^ 2 * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) =
        -(1 / α) * ((a - b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))) := by
      intro t _
      rw [hexp, hfc, hfm]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_cauchySchlomilch_sub ha hb, mul_zero]
  · -- `c > 0, m < 0`
    have hcm : ¬ (0 < c * m) := not_lt.mpr (mul_neg_of_pos_of_neg hc_pos hm_neg).le
    simp only [hcm, ↓reduceIte]
    have hfc : (c : ℝ) = a / α := by
      rw [ha_def, abs_of_pos (Int.cast_pos.mpr hc_pos)]; field_simp
    have hfm : (m : ℝ) = -b / α := by
      rw [hb_def, abs_of_neg (Int.cast_lt_zero.mpr hm_neg)]; field_simp
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ((c : ℝ) + (m : ℝ) / t) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-α ^ 2 * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) =
        (1 / α) * ((a - b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))) := by
      intro t _
      rw [hexp, hfc, hfm]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_cauchySchlomilch_sub ha hb, mul_zero]
  · -- `c > 0, m > 0`
    have hcm : 0 < c * m := mul_pos hc_pos hm_pos
    simp only [hcm, hc_pos, ↓reduceIte]
    have hfc : (c : ℝ) = a / α := by
      rw [ha_def, abs_of_pos (Int.cast_pos.mpr hc_pos)]; field_simp
    have hfm : (m : ℝ) = b / α := by
      rw [hb_def, abs_of_pos (Int.cast_pos.mpr hm_pos)]; field_simp
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ((c : ℝ) + (m : ℝ) / t) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-α ^ 2 * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) =
        (1 / α) * ((a + b / t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))) := by
      intro t _
      rw [hexp, hfc, hfm]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_cauchySchlomilch_add ha hb, h2ab]
    ring

/-! ### Row-by-row Poisson summation and evaluation of `completedTwist` at `s = 1` -/

/-- The `c = 0` row of `wTheta Z (fun r ↦ χ r.2) (t / q)`. -/
private noncomputable def rowZero {q : ℕ} [NeZero q] (Z : ℍ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) : ℂ :=
  ∑' d : ℤ, χ d * (d : ℂ) * cexp ((-π * (t / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ))

/-- Dual term after Poisson summation in `d` of the `c`-th row of
`wTheta Z (fun r ↦ χ r.2) (t / q)`. -/
private noncomputable def dualRowTerm {q : ℕ} [NeZero q] (Z : ℍ) (χ : DirichletCharacter ℂ q)
    (c m : ℤ) (t : ℝ) : ℂ :=
  (-I * gaussSum χ ZMod.stdAddChar * ((Real.sqrt Z.im * Z.im / Real.sqrt q : ℝ) : ℂ)) *
    χ⁻¹ m * cexp (2 * π * I * ((c * m : ℤ) : ℂ) * Z.re / q) *
      ((((c : ℝ) + (m : ℝ) / t) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ) : ℂ)

private lemma sum_chi_stdAddChar_mul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (m : ℤ) :
    ∑ r : ZMod q, χ r * ZMod.stdAddChar ((m : ZMod q) * r) =
      χ⁻¹ (m : ZMod q) * gaussSum χ ZMod.stdAddChar := by
  have h := gaussSum_mulShift_of_isPrimitive (e := ZMod.stdAddChar) hprim (m : ZMod q)
  rw [← h, gaussSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [AddChar.mulShift_apply]

/-- Poisson summation in `d` for any fixed row `c : ℤ` and `t > 0`. -/
private theorem hasSum_row_poisson {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (c : ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℤ ↦ dualRowTerm Z χ c m t)
      (∑' d : ℤ, wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c, d)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hy : 0 < Z.im := Z.im_pos
  have hb : 0 < t * q / Z.im := by positivity
  -- Split `d = q d' + r.val` using `resEquiv q`
  have hsumm_d : Summable fun d : ℤ ↦ wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c, d) :=
    (summable_wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (div_pos ht hq)).comp_injective
      (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hsplit : ∑' d : ℤ, wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c, d) =
      ∑ r : ZMod q, χ r * ∑' d' : ℤ,
        pf Z c (resEquiv q (d', r)) *
          cexp ((-π * (t / q) * qf Z c (resEquiv q (d', r)) : ℝ)) := by
    let e : ZMod q × ℤ ≃ ℤ := (Equiv.prodComm (ZMod q) ℤ).trans (resEquiv q)
    have he_summ : Summable fun p : ZMod q × ℤ ↦
        wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c, e p) :=
      e.summable_iff.mpr hsumm_d
    rw [← e.tsum_eq, he_summ.tsum_prod' (fun r ↦ he_summ.comp_injective
      (fun _ _ h ↦ (Prod.mk.inj h).2)), tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun d' ↦ ?_
    simp only [wTerm, e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, resEquiv_cast]
  -- Evaluate each residue class `r` by `hasSum_shift` and `hasSum_shift_lin`
  have hres (r : ZMod q) :
      HasSum (fun m : ℤ ↦
        (-I * Z.im * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ)) *
          cexp (2 * π * I * m * (((r.val : ℝ) + c * Z.re) / q : ℝ)) *
          (((c : ℝ) + (m : ℝ) / t) *
            Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ))
      (∑' d' : ℤ, pf Z c (resEquiv q (d', r)) *
          cexp ((-π * (t / q) * qf Z c (resEquiv q (d', r)) : ℝ))) := by
    set α : ℝ := ((r.val : ℝ) + c * Z.re) / q with hα
    have h1 := hasSum_shift_lin hb α
    have h0 := hasSum_shift hb α
    have hs1 := (hasSum_dual_phase_lin hb α 0).summable
    have hs0 := (hasSum_dual_phase hb α 0).summable
    simp only [Complex.ofReal_zero, sub_zero] at hs1 hs0
    have hcomb := ((h1.mul_left (q : ℂ)).sub (h0.mul_left (I * ((c * Z.im : ℝ) : ℂ)))).mul_left
      (cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)))
    have hlhs : ∑' d' : ℤ, pf Z c (resEquiv q (d', r)) *
        cexp ((-π * (t / q) * qf Z c (resEquiv q (d', r)) : ℝ)) =
        cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) *
          ((q : ℂ) * (((Real.sqrt (t * q / Z.im))⁻¹ : ℝ) *
            ∑' m : ℤ, (-I * m / ((t * q / Z.im : ℝ) : ℂ)) *
              cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ))) -
          I * ((c * Z.im : ℝ) : ℂ) * (((Real.sqrt (t * q / Z.im))⁻¹ : ℝ) *
            ∑' m : ℤ, cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ)))) := by
      rw [← hcomb.tsum_eq]
      refine tsum_congr fun d' ↦ ?_
      have hd' : ((resEquiv q (d', r) : ℤ) : ℝ) + (c : ℝ) * Z.re = q * ((d' : ℝ) + α) := by
        rw [resEquiv_real, hα]; field_simp; ring
      have hpf : pf Z c (resEquiv q (d', r)) =
          (q : ℂ) * ((d' : ℂ) + α) - I * ((c * Z.im : ℝ) : ℂ) := by
        unfold pf
        have : (((c : ℝ) * Z.re + ((resEquiv q (d', r) : ℤ) : ℝ) : ℝ) : ℂ) =
            (q : ℂ) * ((d' : ℂ) + α) := by
          have : (c : ℝ) * Z.re + ((resEquiv q (d', r) : ℤ) : ℝ) = q * ((d' : ℝ) + α) := by
            linarith
          rw [this]; push_cast; ring
        rw [this]
      have hqf_eq : cexp ((-π * (t / q) * qf Z c (resEquiv q (d', r)) : ℝ)) =
          cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) *
            cexp (-π * ((t * q / Z.im : ℝ) : ℂ) * ((d' : ℂ) + α) ^ 2) := by
        rw [← Complex.exp_add]
        congr 1
        unfold qf
        have hsq : ((c : ℝ) * Z.re + ((resEquiv q (d', r) : ℤ) : ℝ)) ^ 2 =
            q ^ 2 * ((d' : ℝ) + α) ^ 2 := by
          rw [← mul_pow]; congr 1; linarith
        rw [hsq]
        push_cast
        have hyC : (Z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        field_simp
        ring
      rw [hpf, hqf_eq]
      ring
    rw [hlhs]
    have hsum_m := (((hs1.hasSum.mul_left (q : ℂ)).sub
      (hs0.hasSum.mul_left (I * ((c * Z.im : ℝ) : ℂ)))).mul_left
      (cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ)))
    have hsum_m' : HasSum (fun m : ℤ ↦
        (-I * Z.im * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ)) *
          cexp (2 * π * I * m * (((r.val : ℝ) + c * Z.re) / q : ℝ)) *
          (((c : ℝ) + (m : ℝ) / t) *
            Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ))
        (cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ) *
          ((q : ℂ) * (∑' m : ℤ, (-I * m / ((t * q / Z.im : ℝ) : ℂ)) *
              cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ))) -
            I * ((c * Z.im : ℝ) : ℂ) * (∑' m : ℤ,
              cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ))))) := by
      refine hsum_m.congr_fun fun m ↦ ?_
      symm
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hyC : (Z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have hexp : cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) *
          cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ)) =
          cexp (2 * π * I * m * α) *
            ((Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp
        ring
      have hlin : (q : ℂ) * (-I * m / ((t * q / Z.im : ℝ) : ℂ)) - I * ((c * Z.im : ℝ) : ℂ) =
          (-I * Z.im) * (((c : ℝ) + (m : ℝ) / t : ℝ) : ℂ) := by
        push_cast
        field_simp
        ring
      rw [← hα]
      calc cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ) *
            ((q : ℂ) * (-I * m / ((t * q / Z.im : ℝ) : ℂ) *
                cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ))) -
              I * ((c * Z.im : ℝ) : ℂ) *
                cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ)))
          = ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ) *
              ((q : ℂ) * (-I * m / ((t * q / Z.im : ℝ) : ℂ)) - I * ((c * Z.im : ℝ) : ℂ)) *
              (cexp ((-π * (t / q) * ((c : ℝ) ^ 2 * Z.im) : ℝ)) *
                cexp (2 * π * I * m * α - π * (m : ℂ) ^ 2 / ((t * q / Z.im : ℝ) : ℂ))) := by
            ring
        _ = ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ) *
              ((-I * Z.im) * (((c : ℝ) + (m : ℝ) / t : ℝ) : ℂ)) *
              (cexp (2 * π * I * m * α) *
                ((Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ) : ℂ)) := by
            rw [hlin, hexp]
        _ = _ := by push_cast; ring
    convert hsum_m' using 1
    ring
  -- Sum `hres r` over `r : ZMod q` weighted by `χ r`
  rw [hsplit]
  have hsum_r := hasSum_sum (s := Finset.univ) fun r _ ↦ (hres r).mul_left (χ r)
  refine hsum_r.congr_fun fun m ↦ ?_
  have hphase (r : ZMod q) :
      cexp (2 * π * I * m * (((r.val : ℝ) + c * Z.re) / q : ℝ)) =
        ZMod.stdAddChar ((m : ZMod q) * r) * cexp (2 * π * I * ((c * m : ℤ) : ℂ) * Z.re / q) := by
    have hcast : (m : ZMod q) * r = (((m * (r.val : ℤ)) : ℤ) : ZMod q) := by
      push_cast; simp
    rw [hcast, ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    push_cast
    field_simp
  have hsqrt : (Real.sqrt (t * q / Z.im))⁻¹ =
      (Real.sqrt Z.im / Real.sqrt q) * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul ht.le, inv_div,
      Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp
  simp_rw [hphase]
  have hfactor : ∑ r : ZMod q, χ r *
      ((-I * Z.im * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ)) *
        (ZMod.stdAddChar ((m : ZMod q) * r) * cexp (2 * π * I * ((c * m : ℤ) : ℂ) * Z.re / q)) *
        ((((c : ℝ) + (m : ℝ) / t) *
          Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ) : ℂ)) =
      (∑ r : ZMod q, χ r * ZMod.stdAddChar ((m : ZMod q) * r)) *
        ((-I * Z.im * ((Real.sqrt (t * q / Z.im))⁻¹ : ℝ)) *
          cexp (2 * π * I * ((c * m : ℤ) : ℂ) * Z.re / q) *
          ((((c : ℝ) + (m : ℝ) / t) *
            Real.exp (-(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t)) : ℝ) : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfactor, sum_chi_stdAddChar_mul hprim m, hsqrt, dualRowTerm]
  push_cast
  ring

/-- The `c = 0` row matches `wTerm` at `c = 0`. -/
private theorem rowZero_eq_tsum_wTerm {q : ℕ} [NeZero q] (Z : ℍ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    rowZero Z χ t = ∑' d : ℤ, wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (0, d) := by
  refine tsum_congr fun d ↦ ?_
  simp only [wTerm, Int.cast_zero, pf, qf, zero_mul, zero_add, Complex.ofReal_zero, mul_zero,
    sub_zero, add_zero, zero_pow two_ne_zero, Complex.ofReal_intCast]
  ring

/-- Poisson inversion for `rowZero`: `rowZero Z χ t = ∑' m, dualRowTerm Z χ 0 m t`. -/
private theorem rowZero_eq_tsum_dual {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {t : ℝ} (ht : 0 < t) :
    rowZero Z χ t = ∑' m : ℤ, dualRowTerm Z χ 0 m t := by
  rw [rowZero_eq_tsum_wTerm, (hasSum_row_poisson Z hprim 0 ht).tsum_eq]

private theorem rowZero_isBigO_atTop {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hodd : χ.Odd) : rowZero Z χ =O[atTop] (· ^ (-3 : ℝ)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : q ≠ 1 := ne_one_of_odd hodd
  have hc : 0 < π / (q * Z.im) := div_pos Real.pi_pos (mul_pos hq Z.im_pos)
  have hS : Summable fun d : ℤ ↦ |(d : ℝ)| * Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2) := by
    have h := TwistTheta.summable_abs_gauss_shift (b := 1 / (q * Z.im)) (by positivity) 0
    refine h.congr fun d ↦ ?_
    simp only [add_zero]
    congr 2; ring
  have h1 : rowZero Z χ =O[atTop] fun t : ℝ ↦ Real.exp (-(π / (q * Z.im)) * t) := by
    refine IsBigO.of_bound (Real.exp (π / (q * Z.im)) *
      ∑' d : ℤ, |(d : ℝ)| * Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound : ∀ d : ℤ, ‖χ d * (d : ℂ) * cexp ((-π * (t / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ))‖ ≤
        Real.exp (-(π / (q * Z.im)) * (t - 1)) *
          (|(d : ℝ)| * Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2)) := by
      intro d
      rcases eq_or_ne d 0 with rfl | hd
      · simp only [Int.cast_zero, mul_zero, zero_mul, norm_zero]
        positivity
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
        have : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast this
        nlinarith [sq_abs (d : ℝ)]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal, Complex.norm_intCast]
      have hχ1 : ‖χ (d : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hexp : Real.exp (-π * (t / q) * ((d : ℝ) ^ 2 / Z.im)) ≤
          Real.exp (-(π / (q * Z.im)) * (t - 1)) *
            Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hstep : (t - 1) * 1 ≤ (t - 1) * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hd1 (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hstep hc.le
        have heq : -π * (t / q) * ((d : ℝ) ^ 2 / Z.im) =
            -(π / (q * Z.im)) * (t * (d : ℝ) ^ 2) := by ring
        rw [heq]; linarith
      calc ‖χ (d : ZMod q)‖ * |(d : ℝ)| * Real.exp (-π * (t / q) * ((d : ℝ) ^ 2 / Z.im))
          ≤ 1 * |(d : ℝ)| * (Real.exp (-(π / (q * Z.im)) * (t - 1)) *
              Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2)) := by gcongr
        _ = _ := by ring
    have hs_norm : Summable fun d : ℤ ↦
        ‖χ d * (d : ℂ) * cexp ((-π * (t / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (hS.mul_left _)
    calc ‖rowZero Z χ t‖
        ≤ ∑' d : ℤ, ‖χ d * (d : ℂ) * cexp ((-π * (t / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' d : ℤ, Real.exp (-(π / (q * Z.im)) * (t - 1)) *
            (|(d : ℝ)| * Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2)) :=
          hs_norm.tsum_le_tsum hbound (hS.mul_left _)
      _ = Real.exp (-(π / (q * Z.im)) * (t - 1)) *
            ∑' d : ℤ, |(d : ℝ)| * Real.exp (-(π / (q * Z.im)) * (d : ℝ) ^ 2) := tsum_mul_left
      _ = _ := by
          rw [show -(π / (q * Z.im)) * (t - 1) =
            π / (q * Z.im) + -(π / (q * Z.im)) * t by ring, Real.exp_add]
          ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc (-3)).isBigO

private theorem rowZero_isBigO_nhdsGT {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) : rowZero Z χ =O[𝓝[>] 0] (· ^ (3 : ℝ)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : q ≠ 1 := ne_one_of_odd hodd
  have hc : 0 < π * Z.im / q := by positivity
  have hS : Summable fun m : ℤ ↦ |(m : ℝ)| * Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2) := by
    have h := TwistTheta.summable_abs_gauss_shift (b := Z.im / (2 * q)) (by positivity) 0
    refine h.congr fun m ↦ ?_
    simp only [add_zero]
    congr 2; ring
  set C₀ : ℝ := ‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) *
    ((5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5) *
    ∑' m : ℤ, |(m : ℝ)| * Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2)
  refine IsBigO.of_bound C₀ (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht1 (ht0 : 0 < t)
  rw [rowZero_eq_tsum_dual Z hprim ht0, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  have hbound : ∀ m : ℤ, ‖dualRowTerm Z χ 0 m t‖ ≤
      (‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) *
        ((5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5) * t ^ (3 : ℝ)) *
        (|(m : ℝ)| * Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2)) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [dualRowTerm, Int.cast_zero, zero_div, zero_add, zero_mul, mul_zero,
        Complex.ofReal_zero, norm_zero, abs_zero, le_refl]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast this
      nlinarith [sq_abs (m : ℝ)]
    have hinv_t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
    have hsplit_exp : Real.exp (-(π * Z.im / q) * ((m : ℝ) ^ 2 / t)) ≤
        Real.exp (-(π * Z.im / (2 * q) / t)) *
          Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (m : ℝ) ^ 2 / t = (m : ℝ) ^ 2 * (1 / t) := by ring
      have h2 : 1 / t + (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 * (1 / t)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hinv_t)]
      have h3 : (π * Z.im / (2 * q)) * (1 / t + (m : ℝ) ^ 2) ≤
          (π * Z.im / (2 * q)) * (2 * ((m : ℝ) ^ 2 * (1 / t))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (π * Z.im / (2 * q)) * (2 * ((m : ℝ) ^ 2 * (1 / t))) =
          (π * Z.im / q) * ((m : ℝ) ^ 2 / t) := by ring
      have h5 : (π * Z.im / (2 * q)) * (1 / t + (m : ℝ) ^ 2) =
          π * Z.im / (2 * q) / t + (π * Z.im / (2 * q)) * (m : ℝ) ^ 2 := by ring
      linarith
    have hfac : Real.exp (-(π * Z.im / (2 * q) / t)) ≤
        (5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5 * t ^ (5 : ℝ) := by
      have h := exp_neg_le_factorial_div (show 0 < π * Z.im / (2 * q) / t by positivity) 5
      refine h.trans (le_of_eq ?_)
      rw [div_pow, Real.rpow_ofNat]
      field_simp
    have hpow : t⁻¹ * t ^ (-(1 / 2 : ℝ)) * t ^ (5 : ℝ) ≤ t ^ (3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    simp only [dualRowTerm, Int.cast_zero, zero_mul, mul_zero, zero_div, zero_pow two_ne_zero,
      zero_add, Complex.exp_zero, mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ht0,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (Real.exp_pos _),
      abs_of_pos (show 0 < Real.sqrt Z.im * Z.im / Real.sqrt q by positivity)]
    have hχ1 : ‖χ⁻¹ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ _
    have hmul_eq : |(m : ℝ)| / t * t ^ (-(1 / 2 : ℝ)) = |(m : ℝ)| * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) := by
      rw [div_eq_mul_inv, mul_assoc]
    calc ‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) *
            ‖χ⁻¹ (m : ZMod q)‖ *
            (|(m : ℝ)| / t * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * Z.im / q) * ((m : ℝ) ^ 2 / t)))
        ≤ ‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) * 1 *
            (|(m : ℝ)| * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) *
              (Real.exp (-(π * Z.im / (2 * q) / t)) *
                Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2))) := by
          rw [hmul_eq]
          gcongr
      _ ≤ ‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) * 1 *
            (|(m : ℝ)| * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) *
              (((5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5 * t ^ (5 : ℝ)) *
                Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2))) := by
          gcongr
      _ = ‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) *
            ((5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5) *
            (t⁻¹ * t ^ (-(1 / 2 : ℝ)) * t ^ (5 : ℝ)) *
            (|(m : ℝ)| * Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2)) := by ring
      _ ≤ ‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) *
            ((5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5) * t ^ (3 : ℝ) *
            (|(m : ℝ)| * Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2)) := by
          gcongr
  have hs_norm : Summable fun m : ℤ ↦ ‖dualRowTerm Z χ 0 m t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (hS.mul_left _)
  calc ‖∑' m : ℤ, dualRowTerm Z χ 0 m t‖
      ≤ ∑' m : ℤ, ‖dualRowTerm Z χ 0 m t‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' m : ℤ, (‖gaussSum χ ZMod.stdAddChar‖ * (Real.sqrt Z.im * Z.im / Real.sqrt q) *
          ((5 : ℕ).factorial / (π * Z.im / (2 * q)) ^ 5) * t ^ (3 : ℝ)) *
          (|(m : ℝ)| * Real.exp (-(π * Z.im / (2 * q)) * (m : ℝ) ^ 2)) :=
        hs_norm.tsum_le_tsum hbound (hS.mul_left _)
    _ = C₀ * t ^ (3 : ℝ) := by rw [tsum_mul_left]; simp only [C₀]; ring

private theorem continuousOn_rowZero {q : ℕ} [NeZero q] (Z : ℍ) (χ : DirichletCharacter ℂ q) :
    ContinuousOn (rowZero Z χ) (Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hS : Summable fun d : ℤ ↦
      |(d : ℝ)| * Real.exp (-π * ((t / 2) / q) * ((d : ℝ) ^ 2 / Z.im)) := by
    have h := TwistTheta.summable_abs_gauss_shift (b := (t / 2) / (q * Z.im)) (by positivity) 0
    refine h.congr fun d ↦ ?_
    simp only [add_zero]
    congr 2; ring
  have hcont : ContinuousOn (rowZero Z χ) (Ioi (t / 2)) := by
    refine continuousOn_tsum (fun d ↦ ?_) hS fun d x hx ↦ ?_
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        χ d * (d : ℂ) * cexp ((-π * (x / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ))).continuousOn
    · have hx' : t / 2 < x := hx
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal, Complex.norm_intCast]
      have hχ1 : ‖χ (d : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hexp : Real.exp (-π * (x / q) * ((d : ℝ) ^ 2 / Z.im)) ≤
          Real.exp (-π * (t / 2 / q) * ((d : ℝ) ^ 2 / Z.im)) := by
        apply Real.exp_le_exp.mpr
        have hpos : 0 ≤ π * ((d : ℝ) ^ 2 / (q * Z.im)) := by positivity
        have := mul_le_mul_of_nonneg_left hx'.le hpos
        nlinarith [show π * (x / q) * ((d : ℝ) ^ 2 / Z.im) =
          π * ((d : ℝ) ^ 2 / (q * Z.im)) * x by ring,
          show π * (t / 2 / q) * ((d : ℝ) ^ 2 / Z.im) =
          π * ((d : ℝ) ^ 2 / (q * Z.im)) * (t / 2) by ring]
      calc ‖χ (d : ZMod q)‖ * |(d : ℝ)| * Real.exp (-π * (x / q) * ((d : ℝ) ^ 2 / Z.im))
          ≤ 1 * |(d : ℝ)| * Real.exp (-π * (t / 2 / q) * ((d : ℝ) ^ 2 / Z.im)) := by gcongr
        _ = _ := by ring
  exact (hcont.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

/-- For `Re s > 1`, `mellin (rowZero Z χ) s = 2 (q Y / π)^s Γ(s) L(2s - 1, χ)`. -/
private theorem mellin_rowZero_eq {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hodd : χ.Odd) {s : ℂ} (hs : 1 < s.re) :
    mellin (rowZero Z χ) s =
      2 * ((q * Z.im / π : ℝ) : ℂ) ^ s * Gamma s * χ.LFunction (2 * s - 1) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hy : 0 < Z.im := Z.im_pos
  have h2s : 1 < (2 * s - 1).re := by simp; linarith
  have hs0 : 0 < s.re := by linarith
  -- Rewrite `rowZero` as `2 ∑_{n : ℕ} χ(n) n exp(-π n² / (q Y) * t)`
  have hrow : ∀ t : ℝ, 0 < t →
      rowZero Z χ t = ∑' n : ℕ, (2 * χ n * (n : ℂ)) *
        cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ)) := by
    intro t ht
    have hS : Summable fun d : ℤ ↦ χ d * (d : ℂ) *
        cexp ((-π * (t / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ)) := by
      have h := (TwistTheta.summable_abs_gauss_shift (b := t / (q * Z.im)) (by positivity) 0)
      refine Summable.of_norm_bounded h fun d ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal, Complex.norm_intCast]
      have hχ1 : ‖χ (d : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      calc ‖χ (d : ZMod q)‖ * |(d : ℝ)| * Real.exp (-π * (t / q) * ((d : ℝ) ^ 2 / Z.im))
          ≤ 1 * |(d : ℝ)| * Real.exp (-π * (t / (q * Z.im)) * ((d : ℝ) + 0) ^ 2) := by
            rw [add_zero, show -π * (t / q) * ((d : ℝ) ^ 2 / Z.im) =
              -π * (t / (q * Z.im)) * (d : ℝ) ^ 2 by ring]
            gcongr
        _ = _ := by ring_nf
    have heven : Function.Even fun d : ℤ ↦ χ d * (d : ℂ) *
        cexp ((-π * (t / q) * ((d : ℝ) ^ 2 / Z.im) : ℝ)) := by
      intro d
      dsimp only
      rw [Int.cast_neg, hodd.eval_neg, Int.cast_neg, Int.cast_neg, neg_sq]
      ring
    rw [rowZero, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hS]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add]
    have h0 : (2 * χ (0 : ℕ) * ((0 : ℕ) : ℂ)) *
        cexp ((-π * (((0 : ℕ) : ℝ) ^ 2 / (q * Z.im)) * t : ℝ)) = 0 := by simp
    rw [nsmul_eq_mul, Nat.cast_ofNat, ← tsum_pnat_eq_tsum_of_eq_zero h0, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : (-π * (t / q) * ((((n : ℕ) : ℤ) : ℝ) ^ 2 / Z.im) : ℝ) =
        -π * (((n : ℕ) : ℝ) ^ 2 / (q * Z.im)) * t := by push_cast; ring
    rw [hexp]
    push_cast
    ring
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [hrow t ht, smul_eq_mul, ← tsum_mul_left]]
  -- Exchange `∫` and `∑'`
  have hterm_int (n : ℕ) : ∫⁻ t in Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (s - 1) * ((2 * χ n * (n : ℂ)) *
        cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ)))‖ₑ =
      ENNReal.ofReal (‖2 * χ n * (n : ℂ)‖ *
        ((1 / (π * ((n : ℝ) ^ 2 / (q * Z.im)))) ^ s.re * Real.Gamma s.re)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hr : 0 < π * ((n : ℝ) ^ 2 / (q * Z.im)) := by positivity
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (s - 1) * ((2 * χ n * (n : ℂ)) *
          cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ)))‖ₑ =
        ENNReal.ofReal (‖2 * χ n * (n : ℂ)‖ *
          (t ^ (s.re - 1) * Real.exp (-(π * ((n : ℝ) ^ 2 / (q * Z.im)) * t)))) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_exp_ofReal, Complex.sub_re, Complex.one_re,
        show -π * ((n : ℝ) ^ 2 / (q * Z.im)) * t = -(π * ((n : ℝ) ^ 2 / (q * Z.im)) * t) by ring]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    exact lintegral_rpow_mul_exp hs0 hr (norm_nonneg _)
  have hsum_norm : Summable fun n : ℕ ↦ ‖2 * χ n * (n : ℂ)‖ *
      ((1 / (π * ((n : ℝ) ^ 2 / (q * Z.im)))) ^ s.re * Real.Gamma s.re) := by
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * s.re) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ by
      have := Real.Gamma_pos_of_pos hs0; positivity) (fun n ↦ ?_)
      (hbase.mul_left (2 * (q * Z.im / π) ^ s.re * Real.Gamma s.re))
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, norm_zero, zero_mul]
      have := Real.Gamma_pos_of_pos hs0; positivity
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hχ1 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hpow : (1 / (π * ((n : ℝ) ^ 2 / (q * Z.im)))) ^ s.re =
        (q * Z.im / π) ^ s.re * (n : ℝ) ^ (-(2 * s.re)) := by
      rw [show 1 / (π * ((n : ℝ) ^ 2 / (q * Z.im))) = (q * Z.im / π) * ((n : ℝ) ^ 2)⁻¹ by
        field_simp, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn'.le, ← Real.rpow_neg hn'.le]
      congr 2
    rw [hpow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have h1 : (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) = (n : ℝ) ^ (1 - 2 * s.re) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn']; congr 1
    calc 2 * ‖χ n‖ * (n : ℝ) * ((q * Z.im / π) ^ s.re * (n : ℝ) ^ (-(2 * s.re)) * Real.Gamma s.re)
        ≤ 2 * 1 * (n : ℝ) *
          ((q * Z.im / π) ^ s.re * (n : ℝ) ^ (-(2 * s.re)) * Real.Gamma s.re) := by
          have := Real.Gamma_pos_of_pos hs0; gcongr
      _ = 2 * (q * Z.im / π) ^ s.re * Real.Gamma s.re * ((n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by
          ring
      _ = _ := by rw [h1]
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (s - 1) * ((2 * χ n * (n : ℂ)) *
        cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ)))‖ₑ ≠ ⊤ := by
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
      have := Real.Gamma_pos_of_pos hs0; positivity) hsum_norm]
    exact ENNReal.ofReal_ne_top
  have hmeas_n (n : ℕ) : AEStronglyMeasurable (fun t : ℝ ↦
      (t : ℂ) ^ (s - 1) * ((2 * χ n * (n : ℂ)) *
        cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ)))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    have h1 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) t :=
      Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0.ne')
    have h2 : ContinuousAt (fun x : ℝ ↦ (2 * χ n * (n : ℂ)) *
        cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * x : ℝ))) t :=
      continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
    exact (h1.mul h2).continuousWithinAt
  rw [integral_tsum hmeas_n hfin]
  rw [χ.LFunction_eq_LSeries h2s, LSeries, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hr : 0 < π * ((n : ℝ) ^ 2 / (q * Z.im)) := by positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((2 * χ n * (n : ℂ)) *
      cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ))) =
      (2 * χ n * (n : ℂ)) *
        ((1 / (π * ((n : ℝ) ^ 2 / (q * Z.im)) : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
    have hrew : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((2 * χ n * (n : ℂ)) *
        cexp ((-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ))) =
        (2 * χ n * (n : ℂ)) * ((t : ℂ) ^ (s - 1) *
          cexp (-(((π * ((n : ℝ) ^ 2 / (q * Z.im)) : ℝ) : ℂ) * (t : ℂ)))) := by
      intro t _
      have hexp : (-π * ((n : ℝ) ^ 2 / (q * Z.im)) * t : ℝ) =
          -(π * ((n : ℝ) ^ 2 / (q * Z.im)) * t) := by ring
      rw [hexp, Complex.ofReal_neg, Complex.ofReal_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
      integral_cpow_mul_exp_neg_mul_Ioi hs0 hr]
  rw [h1, LSeries.term_of_ne_zero hn]
  have hpow : ((1 / (π * ((n : ℝ) ^ 2 / (q * Z.im)) : ℝ) : ℂ) ^ s) =
      ((q * Z.im / π : ℝ) : ℂ) ^ s * ((n : ℂ) ^ (2 * s))⁻¹ := by
    have hsplit : (1 / ((π * ((n : ℝ) ^ 2 / (q * Z.im)) : ℝ) : ℂ)) =
        ((q * Z.im / π : ℝ) : ℂ) * ((((n : ℝ) ^ 2 : ℝ) : ℂ))⁻¹ := by
      push_cast; field_simp
    have harg : (((n : ℝ) ^ 2 : ℝ) : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
    rw [hsplit, Complex.ofReal_mul_cpow (by positivity), Complex.inv_cpow _ _ harg,
      PrimitiveSplit.natSq_cpow s hn]
  rw [hpow, Complex.cpow_sub _ _ hnC, Complex.cpow_one]
  have hns : (n : ℂ) ^ (2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
  field_simp

/-- The integral of the `c = 0` row at `s = 1` equals `2 (q Y / π) L(1, χ)`. -/
private theorem integral_rowZero {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∫ t in Ioi (0 : ℝ), rowZero Z χ t =
      2 * ((q * Z.im / π : ℝ) : ℂ) * χ.LFunction 1 := by
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hbase : ((q * Z.im / π : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < q * Z.im / π).ne'
  set U : Set ℂ := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 3}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hbot : rowZero Z χ =O[𝓝[>] 0] (· ^ (-(-3 : ℝ))) := by
    simpa only [neg_neg] using rowZero_isBigO_nhdsGT Z hprim hodd
  have hf_diff : DifferentiableOn ℂ (mellin (rowZero Z χ)) U := fun s hs ↦ by
    have hs1 : 0 < s.re := hs.1
    have hs2 : s.re < 3 := hs.2
    exact (mellin_differentiableAt_of_isBigO_rpow (a := 3) (b := -3)
      ((continuousOn_rowZero Z χ).locallyIntegrableOn measurableSet_Ioi)
      (rowZero_isBigO_atTop Z hodd) hs2
      hbot (by linarith)).differentiableWithinAt
  set G : ℂ → ℂ := fun s ↦
    2 * ((q * Z.im / π : ℝ) : ℂ) ^ s * Complex.Gamma s * χ.LFunction (2 * s - 1)
  have hg_diff : DifferentiableOn ℂ G U := fun s hs ↦ by
    have hs1 : 0 < s.re := hs.1
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((q * Z.im / π : ℝ) : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl hbase)
    have h2 : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s (fun m ↦ by
      intro h; have := congrArg Complex.re h; simp at this; linarith)
    have h3 : DifferentiableAt ℂ (fun s : ℂ ↦ χ.LFunction (2 * s - 1)) s :=
      (DirichletCharacter.differentiable_LFunction hχ1 _).comp s
        ((differentiableAt_id.const_mul 2).sub_const 1)
    exact ((((differentiableAt_const 2).mul h1).mul h2).mul h3).differentiableWithinAt
  have heq : EqOn (mellin (rowZero Z χ)) G U := by
    have h1 := hf_diff.analyticOnNhd hU_open
    have h2 := hg_diff.analyticOnNhd hU_open
    have hz0 : (2 : ℂ) ∈ U := by simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]; norm_num
    have hev : mellin (rowZero Z χ) =ᶠ[𝓝 (2 : ℂ)] G := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{s : ℂ | 1 < s.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num), fun s hs ↦ mellin_rowZero_eq Z hodd hs⟩
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hU_conn hz0 hev
  have h1 := heq (show (1 : ℂ) ∈ U by simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]; norm_num)
  simp only [G, Complex.cpow_one, Complex.Gamma_one, mul_one,
    show (2 : ℂ) - 1 = 1 by norm_num] at h1
  rw [← h1, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp

private theorem integrableOn_rowZero {q : ℕ} [NeZero q] (Z : ℍ) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    IntegrableOn (rowZero Z χ) (Ioi 0) := by
  have hbot : rowZero Z χ =O[𝓝[>] 0] (· ^ (-(-3 : ℝ))) := by
    simpa only [neg_neg] using rowZero_isBigO_nhdsGT Z hprim hodd
  have hm := mellinConvergent_of_isBigO_rpow (a := 3) (b := -3) (s := (1 : ℂ))
    ((continuousOn_rowZero Z χ).locallyIntegrableOn measurableSet_Ioi)
    (rowZero_isBigO_atTop Z hodd) (by norm_num) hbot (by norm_num)
  refine hm.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

private theorem two_mul_LFunction_one_of_isQuadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hquad : χ.IsQuadratic) :
    2 * ((q : ℂ) / π) * χ.LFunction 1 =
      -4 * I * gaussSum χ ZMod.stdAddChar * (-(χ.generalizedBernoulli 1) / 2) := by
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hL := χ.two_mul_LFunction_one_eq_sum_mul_cot hodd
  have hsum := hprim.sum_inv_mul_pi_mul_cot (dvd_refl q) hχ1
  rw [hquad.inv] at hsum
  simp only [ZMod.natCast_zmod_val] at hsum
  simp_rw [div_mul_eq_mul_div] at hL
  rw [← Finset.sum_div, hsum] at hL
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc 2 * ((q : ℂ) / π) * χ.LFunction 1
      = ((q : ℂ) / π) * (2 * χ.LFunction 1) := by ring
    _ = ((q : ℂ) / π) * (q * (2 * π * I / q * gaussSum χ ZMod.stdAddChar *
          χ.generalizedBernoulli 1) / q) := by rw [hL]
    _ = -4 * I * gaussSum χ ZMod.stdAddChar * (-(χ.generalizedBernoulli 1) / 2) := by
        field_simp; ring

/-- **Evaluation of `completedTwist` at `s = 1`** for any primitive odd quadratic character `χ`
mod `q`: `(Im (q z))⁻¹ Λ_χ(q z, 1) = -4 i g(χ) · normalizedCharE1MF 1 χ z`. -/
theorem completedTwist_chi_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hquad : χ.IsQuadratic) (z : ℍ) :
    completedTwist (scalePt q z) (fun r : ZMod q × ZMod q ↦ χ r.2) 1 =
      ((scalePt q z).im : ℂ) * (-4 * I * gaussSum χ ZMod.stdAddChar *
        normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ (by simp) z) := by
  set Z := scalePt q z
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : q ≠ 1 := ne_one_of_odd hodd
  have hy : 0 < Z.im := Z.im_pos
  have hα : 0 < Real.sqrt (π * Z.im / q) := by positivity
  set α : ℝ := Real.sqrt (π * Z.im / q) with hα_def
  have hα2 : α ^ 2 = π * Z.im / q := Real.sq_sqrt (by positivity)
  set C : ℂ := -I * gaussSum χ ZMod.stdAddChar *
    ((Real.sqrt Z.im * Z.im / Real.sqrt q : ℝ) : ℂ) with hC_def
  -- Rewrite `completedTwist Z φ_χ 1` as `∫₀^∞ wTheta Z φ_χ (t/q) dt`
  have hΛ : completedTwist Z (fun r : ZMod q × ZMod q ↦ χ r.2) 1 =
      ∫ t in Ioi (0 : ℝ), wTheta Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) := by
    rw [completedTwist_eq_mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [thetaFE]
  -- Split `wTheta` into `rowZero` and the `c ≠ 0` double sum of `dualRowTerm`
  set S_nz : ℝ → ℂ := fun t ↦
    ∑' p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0}, dualRowTerm Z χ p.1 p.2 t
  have hdual_summ_norm_t (t : ℝ) (ht : 0 < t) :
      Summable fun p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦ ‖dualRowTerm Z χ p.1 p.2 t‖ := by
    have hs1 := TwistTheta.summable_gauss_shift (b := Z.im * t / q) (by positivity) 0
    have hs2 := TwistTheta.summable_abs_gauss_shift (b := Z.im * t / q) (by positivity) 0
    have hm1 := TwistTheta.summable_gauss_shift (b := Z.im / (q * t)) (by positivity) 0
    have hm2 := TwistTheta.summable_abs_gauss_shift (b := Z.im / (q * t)) (by positivity) 0
    have hprod1 := (hs2.mul_of_nonneg hm1 (fun _ ↦ by positivity)
      (fun _ ↦ (Real.exp_pos _).le)).mul_left (‖C‖ * t ^ (-(1 / 2 : ℝ)))
    have hprod2 := (hs1.mul_of_nonneg hm2 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ by positivity)).mul_left (‖C‖ * t⁻¹ * t ^ (-(1 / 2 : ℝ)))
    have hdom := (hprod1.add hprod2).comp_injective
      (Subtype.val_injective.prodMap Subtype.val_injective :
        Function.Injective fun p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦ (p.1.1, p.2.1))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hdom
    simp only [Function.comp_apply, dualRowTerm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.exp_pos _),
      ← hC_def]
    have hχ1 : ‖χ⁻¹ (p.2.1 : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ _
    have hph : ‖cexp (2 * π * I * ((p.1.1 * p.2.1 : ℤ) : ℂ) * Z.re / q)‖ = 1 := by
      rw [Complex.norm_exp, show (2 * π * I * ((p.1.1 * p.2.1 : ℤ) : ℂ) * Z.re / q).re = 0 by
        simp, Real.exp_zero]
    rw [hph, mul_one]
    have hexp : Real.exp (-(π * Z.im / q) * ((p.1.1 : ℝ) ^ 2 * t + (p.2.1 : ℝ) ^ 2 / t)) =
        Real.exp (-π * (Z.im * t / q) * ((p.1.1 : ℝ) + 0) ^ 2) *
          Real.exp (-π * (Z.im / (q * t)) * ((p.2.1 : ℝ) + 0) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have habs : |(p.1.1 : ℝ) + (p.2.1 : ℝ) / t| ≤ |(p.1.1 : ℝ) + 0| + |(p.2.1 : ℝ) + 0| * t⁻¹ := by
      rw [add_zero, add_zero, div_eq_mul_inv]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (inv_pos.mpr ht)])
    calc ‖C‖ * ‖χ⁻¹ (p.2.1 : ZMod q)‖ *
          (|(p.1.1 : ℝ) + (p.2.1 : ℝ) / t| * t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-π * (Z.im * t / q) * ((p.1.1 : ℝ) + 0) ^ 2) *
              Real.exp (-π * (Z.im / (q * t)) * ((p.2.1 : ℝ) + 0) ^ 2)))
        ≤ ‖C‖ * 1 * ((|(p.1.1 : ℝ) + 0| + |(p.2.1 : ℝ) + 0| * t⁻¹) * t ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-π * (Z.im * t / q) * ((p.1.1 : ℝ) + 0) ^ 2) *
              Real.exp (-π * (Z.im / (q * t)) * ((p.2.1 : ℝ) + 0) ^ 2))) := by gcongr
      _ = _ := by dsimp only [Prod.map]; ring
  have hdual_summ_t (t : ℝ) (ht : 0 < t) :
      Summable fun p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦ dualRowTerm Z χ p.1 p.2 t :=
    (hdual_summ_norm_t t ht).of_norm
  have hsplit_t (t : ℝ) (ht : 0 < t) :
      wTheta Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) = rowZero Z χ t + S_nz t := by
    have hsw := summable_wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (div_pos ht hq)
    rw [wTheta, hsw.tsum_prod]
    have hrow_s : Summable fun c : ℤ ↦
        ∑' d : ℤ, wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c, d) :=
      (hsw.hasSum.prod_fiberwise fun c ↦
        (hsw.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)).hasSum).summable
    rw [← hrow_s.tsum_subtype_add_tsum_subtype_compl ({0} : Set ℤ),
      tsum_singleton (0 : ℤ) (fun c ↦ ∑' d : ℤ,
        wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c, d)),
      ← rowZero_eq_tsum_wTerm]
    congr 1
    have hnz : ∀ c : {c : ℤ // c ≠ 0},
        ∑' d : ℤ, wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c.1, d) =
        ∑' m : {m : ℤ // m ≠ 0}, dualRowTerm Z χ c.1 m.1 t := by
      intro c
      rw [← (hasSum_row_poisson Z hprim c.1 ht).tsum_eq]
      symm
      refine Subtype.val_injective.tsum_eq (f := fun m : ℤ ↦ dualRowTerm Z χ c.1 m t) fun m hm ↦ ?_
      refine ⟨⟨m, fun h0 ↦ hm ?_⟩, rfl⟩
      simp [dualRowTerm, h0, χ⁻¹.map_zero' hq1]
    change ∑' c : {c : ℤ // c ≠ 0},
        ∑' d : ℤ, wTerm Z (fun r : ZMod q × ZMod q ↦ χ r.2) (t / q) (c.1, d) = S_nz t
    rw [tsum_congr hnz, ← (hdual_summ_t t ht).tsum_prod]
  -- Absolute integrability of `dualRowTerm` over `(c, m) × Ioi 0`
  have hnorm_dual_le (c m : ℤ) (hc : c ≠ 0) (hm : m ≠ 0) {t : ℝ} (ht : 0 < t) :
      ‖dualRowTerm Z χ c m t‖ ≤
        (‖C‖ / α) * ((α * |(c : ℝ)| + α * |(m : ℝ)| / t) * t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((α * |(c : ℝ)|) ^ 2 * t + (α * |(m : ℝ)|) ^ 2 / t))) := by
    simp only [dualRowTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.exp_pos _), ← hC_def]
    have hχ1 : ‖χ⁻¹ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ _
    have hph : ‖cexp (2 * π * I * ((c * m : ℤ) : ℂ) * Z.re / q)‖ = 1 := by
      rw [Complex.norm_exp, show (2 * π * I * ((c * m : ℤ) : ℂ) * Z.re / q).re = 0 by
        simp, Real.exp_zero]
    rw [hph, mul_one]
    have hexp : -(π * Z.im / q) * ((c : ℝ) ^ 2 * t + (m : ℝ) ^ 2 / t) =
        -((α * |(c : ℝ)|) ^ 2 * t + (α * |(m : ℝ)|) ^ 2 / t) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, hα2]; ring
    rw [hexp]
    have habs : |(c : ℝ) + (m : ℝ) / t| ≤ (1 / α) * (α * |(c : ℝ)| + α * |(m : ℝ)| / t) := by
      have h1 : |(c : ℝ) + (m : ℝ) / t| ≤ |(c : ℝ)| + |(m : ℝ)| / t := by
        refine (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos ht])
      refine h1.trans (le_of_eq ?_)
      field_simp
    calc ‖C‖ * ‖χ⁻¹ (m : ZMod q)‖ *
          (|(c : ℝ) + (m : ℝ) / t| * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((α * |(c : ℝ)|) ^ 2 * t + (α * |(m : ℝ)|) ^ 2 / t)))
        ≤ ‖C‖ * 1 * ((1 / α * (α * |(c : ℝ)| + α * |(m : ℝ)| / t)) * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((α * |(c : ℝ)|) ^ 2 * t + (α * |(m : ℝ)|) ^ 2 / t))) := by gcongr
      _ = _ := by ring
  have hlint_dual_le (p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0}) :
      ∫⁻ t in Ioi (0 : ℝ), ‖dualRowTerm Z χ p.1 p.2 t‖ₑ ≤
        ENNReal.ofReal ((‖C‖ / α) * (2 * Real.sqrt π *
          Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|)))) := by
    set a := α * |(p.1.1 : ℝ)|
    set b := α * |(p.2.1 : ℝ)|
    have ha : 0 < a := mul_pos hα (abs_pos.mpr (Int.cast_ne_zero.mpr p.1.2))
    have hb : 0 < b := mul_pos hα (abs_pos.mpr (Int.cast_ne_zero.mpr p.2.2))
    have h2ab : 2 * a * b = 2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)| := by simp only [a, b]; ring
    rw [← h2ab, ← integral_Ioi_cauchySchlomilch_add ha hb, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((integrableOn_cauchySchlomilch_add ha hb).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ by
          have : (0 : ℝ) < t := ht; positivity))]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm_dual_le p.1 p.2 p.1.2 p.2.2 ht)
  have hsum_exp_nz : Summable fun p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦
      (‖C‖ / α) * (2 * Real.sqrt π *
        Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|))) := by
    have h1 : Summable fun p : ℕ+ × ℕ+ ↦ Real.exp (-(2 * α ^ 2 * (p.1 : ℕ) * (p.2 : ℕ))) := by
      have hr : ‖cexp ((-(2 * α ^ 2) : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
        linarith [pow_pos hα 2]
      have h := TauCeti.summable_mul_pow_mul hr (f := fun _ : ℕ+ × ℕ+ ↦ (1 : ℂ)) (C := 1)
        (fun _ ↦ by simp)
      refine (h.norm).congr fun p ↦ ?_
      rw [one_mul, norm_pow, Complex.norm_exp_ofReal, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    have h4 : Summable fun p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦
        Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|)) := by
      -- Map `(c, m)` to `((c < 0, m < 0), (|c|, |m|)) : (Bool × Bool) × (ℕ+ × ℕ+)`
      let e : ({c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0}) → (Bool × Bool) × (ℕ+ × ℕ+) :=
        fun p ↦ ((decide (p.1.1 < 0), decide (p.2.1 < 0)),
          (⟨p.1.1.natAbs, Int.natAbs_pos.mpr p.1.2⟩,
           ⟨p.2.1.natAbs, Int.natAbs_pos.mpr p.2.2⟩))
      have he : Function.Injective e := by
        intro p₁ p₂ h
        simp only [e, Prod.mk.injEq, decide_eq_decide] at h
        have h1' : p₁.1.1.natAbs = p₂.1.1.natAbs := congrArg (fun x : ℕ+ × ℕ+ ↦ x.1.val) h.2
        have h2' : p₁.2.1.natAbs = p₂.2.1.natAbs := congrArg (fun x : ℕ+ × ℕ+ ↦ x.2.val) h.2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> omega
      have hprod : Summable fun x : (Bool × Bool) × (ℕ+ × ℕ+) ↦
          Real.exp (-(2 * α ^ 2 * (x.2.1 : ℕ) * (x.2.2 : ℕ))) := by
        rw [summable_prod_of_nonneg (fun _ ↦ (Real.exp_pos _).le)]
        exact ⟨fun _ ↦ h1, Summable.of_finite⟩
      refine (hprod.comp_injective he).congr fun p ↦ ?_
      simp only [Function.comp_apply, e, PNat.mk_coe]
      have ha1 : (p.1.1.natAbs : ℝ) = |(p.1.1 : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      have ha2 : (p.2.1.natAbs : ℝ) = |(p.2.1 : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [ha1, ha2]
    exact (h4.mul_left ((‖C‖ / α) * (2 * Real.sqrt π))).congr fun p ↦ mul_assoc _ _ _
  have hfin_nz : ∑' p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0},
      ∫⁻ t in Ioi (0 : ℝ), ‖dualRowTerm Z χ p.1 p.2 t‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0},
      ENNReal.ofReal ((‖C‖ / α) * (2 * Real.sqrt π *
        Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|))))) ?_
      (CompleteLattice.summable.tsum_le_tsum hlint_dual_le CompleteLattice.summable)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_exp_nz]
    exact ENNReal.ofReal_ne_top
  have hmeas_dual (p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0}) :
      AEStronglyMeasurable (dualRowTerm Z χ p.1 p.2) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
    unfold dualRowTerm
    refine (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp ?_)).continuousWithinAt
    exact (((continuousAt_const.add (continuousAt_const.div continuousAt_id ht0)).mul
      (continuousAt_id.rpow_const (Or.inl ht0))).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        ((continuousAt_const.mul continuousAt_id).add
          (continuousAt_const.div continuousAt_id ht0)))))
  have hint_nz : IntegrableOn S_nz (Ioi 0) := by
    have hmeas_S : AEStronglyMeasurable S_nz (volume.restrict (Ioi 0)) := by
      have hsub : ContinuousOn (fun t ↦ thetaFE Z (fun r : ZMod q × ZMod q ↦ χ r.2) t -
          rowZero Z χ t) (Ioi 0) :=
        (continuousOn_thetaFE Z _).sub (continuousOn_rowZero Z χ)
      refine (hsub.aestronglyMeasurable measurableSet_Ioi).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      exact (eq_sub_of_add_eq' (hsplit_t t ht).symm).symm
    refine ⟨hmeas_S, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (b := ∑' p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0},
        ∫⁻ t in Ioi (0 : ℝ), ‖dualRowTerm Z χ p.1 p.2 t‖ₑ) ?_ (lt_top_iff_ne_top.mpr hfin_nz)
    rw [← lintegral_tsum fun p ↦ (hmeas_dual p).eNorm]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖S_nz t‖
        ≤ ENNReal.ofReal (∑' p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0},
            ‖dualRowTerm Z χ p.1 p.2 t‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hdual_summ_norm_t t ht))
      _ = ∑' p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0},
            ENNReal.ofReal ‖dualRowTerm Z χ p.1 p.2 t‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hdual_summ_norm_t t ht)
      _ = _ := tsum_congr fun p ↦ ofReal_norm _
  -- Evaluate `∫ S_nz` term-by-term
  have hInt_nz : ∫ t in Ioi (0 : ℝ), S_nz t =
      (Z.im : ℂ) * (-4 * I * gaussSum χ ZMod.stdAddChar) *
        ∑' p : ℕ+ × ℕ+, χ p.2 * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2) := by
    rw [integral_tsum hmeas_dual hfin_nz]
    have hterm_val (p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0}) :
        ∫ t in Ioi (0 : ℝ), dualRowTerm Z χ p.1 p.2 t =
          if 0 < p.1.1 * p.2.1 then
            (if 0 < p.1.1 then (1 : ℂ) else -1) *
              (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
              χ⁻¹ p.2.1 * cexp (2 * π * I * ((p.1.1 * p.2.1 : ℤ) : ℂ) * Z.re / q) *
              ((Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|)) : ℝ) : ℂ)
          else 0 := by
      simp only [dualRowTerm, integral_const_mul, integral_complex_ofReal]
      have harg : ∀ t : ℝ, -(π * Z.im / q) * ((p.1.1 : ℝ) ^ 2 * t + (p.2.1 : ℝ) ^ 2 / t) =
          -α ^ 2 * ((p.1.1 : ℝ) ^ 2 * t + (p.2.1 : ℝ) ^ 2 / t) := fun t ↦ by rw [hα2]
      simp_rw [harg]
      rw [integral_Ioi_cm hα p.1.2 p.2.2]
      split_ifs with hcm hc_pos
      · have hratio : (Real.sqrt Z.im * Z.im / Real.sqrt q) * (2 * Real.sqrt π / α) = 2 * Z.im := by
          rw [hα_def, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
          have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
          have hsy : Real.sqrt Z.im ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
          have hsp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp
        have hratioC : ((Real.sqrt Z.im * Z.im / Real.sqrt q : ℝ) : ℂ) *
            ((2 * Real.sqrt π / α : ℝ) : ℂ) = 2 * (Z.im : ℂ) := by
          rw [← Complex.ofReal_mul, hratio, Complex.ofReal_mul, Complex.ofReal_ofNat]
        simp only [Complex.ofReal_mul, one_mul]
        linear_combination (-I * gaussSum χ ZMod.stdAddChar * χ⁻¹ p.2.1 *
          cexp (2 * π * I * ((p.1.1 * p.2.1 : ℤ) : ℂ) * Z.re / q) *
          ((Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|)) : ℝ) : ℂ)) * hratioC
      · have hratio : (Real.sqrt Z.im * Z.im / Real.sqrt q) * (2 * Real.sqrt π / α) = 2 * Z.im := by
          rw [hα_def, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
          have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
          have hsy : Real.sqrt Z.im ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
          have hsp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp
        have hratioC : ((Real.sqrt Z.im * Z.im / Real.sqrt q : ℝ) : ℂ) *
            ((2 * Real.sqrt π / α : ℝ) : ℂ) = 2 * (Z.im : ℂ) := by
          rw [← Complex.ofReal_mul, hratio, Complex.ofReal_mul, Complex.ofReal_ofNat]
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
        linear_combination (I * gaussSum χ ZMod.stdAddChar * χ⁻¹ p.2.1 *
          cexp (2 * π * I * ((p.1.1 * p.2.1 : ℤ) : ℂ) * Z.re / q) *
          ((Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|)) : ℝ) : ℂ)) * hratioC
      · simp
    simp_rw [hterm_val]
    -- Restrict to `c * m > 0`, i.e., `(+, +)` and `(-, -)` parameterized by `Bool × (ℕ+ × ℕ+)`
    let emb : Bool × (ℕ+ × ℕ+) → {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} :=
      fun x ↦ if x.1 then
          (⟨(x.2.1 : ℤ), by exact_mod_cast x.2.1.ne_zero⟩,
           ⟨(x.2.2 : ℤ), by exact_mod_cast x.2.2.ne_zero⟩)
        else
          (⟨-(x.2.1 : ℤ), by simp [x.2.1.ne_zero]⟩,
           ⟨-(x.2.2 : ℤ), by simp [x.2.2.ne_zero]⟩)
    have hemb : Function.Injective emb := by
      intro x₁ x₂ h
      cases b₁ : x₁.1 <;> cases b₂ : x₂.1 <;> simp only [emb, b₁, b₂, ↓reduceIte,
        Bool.false_eq_true, Prod.mk.injEq, Subtype.mk.injEq] at h
      · exact Prod.ext (b₁.trans b₂.symm) (Prod.ext (PNat.eq (by omega)) (PNat.eq (by omega)))
      · exfalso; have := x₁.2.1.pos; have := x₂.2.1.pos; omega
      · exfalso; have := x₁.2.1.pos; have := x₂.2.1.pos; omega
      · exact Prod.ext (b₁.trans b₂.symm) (Prod.ext (PNat.eq (by omega)) (PNat.eq (by omega)))
    have hsupp : Function.support (fun p : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦
        if 0 < p.1.1 * p.2.1 then
          (if 0 < p.1.1 then (1 : ℂ) else -1) *
            (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
            χ⁻¹ p.2.1 * cexp (2 * π * I * ((p.1.1 * p.2.1 : ℤ) : ℂ) * Z.re / q) *
            ((Real.exp (-(2 * α ^ 2 * |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)|)) : ℝ) : ℂ)
        else 0) ⊆ Set.range emb := by
      intro p hp
      by_contra hr
      apply hp
      rw [ite_eq_right_iff]
      intro hpos
      exfalso
      apply hr
      rcases lt_or_gt_of_ne p.1.2 with hc | hc
      · have hm : p.2.1 < 0 := by nlinarith
        refine ⟨(false, (⟨p.1.1.natAbs, Int.natAbs_pos.mpr p.1.2⟩,
          ⟨p.2.1.natAbs, Int.natAbs_pos.mpr p.2.2⟩)), ?_⟩
        simp only [emb, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (Subtype.ext (by simp only [PNat.mk_coe]; omega))
          (Subtype.ext (by simp only [PNat.mk_coe]; omega))
      · have hm : 0 < p.2.1 := by nlinarith
        refine ⟨(true, (⟨p.1.1.natAbs, Int.natAbs_pos.mpr p.1.2⟩,
          ⟨p.2.1.natAbs, Int.natAbs_pos.mpr p.2.2⟩)), ?_⟩
        simp only [emb, ↓reduceIte]
        exact Prod.ext (Subtype.ext (by simp only [PNat.mk_coe]; omega))
          (Subtype.ext (by simp only [PNat.mk_coe]; omega))
    rw [← hemb.tsum_eq hsupp]
    have hqpow (p : ℕ+ × ℕ+) :
        cexp (2 * π * I * (((p.1 : ℕ) * (p.2 : ℕ) : ℕ) : ℂ) * Z.re / q) *
          ((Real.exp (-(2 * α ^ 2 * (p.1 : ℕ) * (p.2 : ℕ))) : ℝ) : ℂ) =
        cexp (2 * π * I * z) ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_natCast_mul, hα2]
      congr 1
      have hZre : Z.re = q * z.re := scalePt_re z
      have hZim : Z.im = q * z.im := scalePt_im z
      have hz : (z : ℂ) = z.re + z.im * I := (Complex.re_add_im _).symm
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      rw [hZre, hZim, hz]
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    have hpair (b : Bool) (p : ℕ+ × ℕ+) :
        (fun x : {c : ℤ // c ≠ 0} × {m : ℤ // m ≠ 0} ↦
          if 0 < x.1.1 * x.2.1 then
            (if 0 < x.1.1 then (1 : ℂ) else -1) *
              (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
              χ⁻¹ x.2.1 * cexp (2 * π * I * ((x.1.1 * x.2.1 : ℤ) : ℂ) * Z.re / q) *
              ((Real.exp (-(2 * α ^ 2 * |(x.1.1 : ℝ)| * |(x.2.1 : ℝ)|)) : ℝ) : ℂ)
          else 0) (emb (b, p)) =
        (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
          (χ p.2 * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2)) := by
      have hp1 : (0 : ℤ) < p.1 := by exact_mod_cast p.1.pos
      have hp2 : (0 : ℤ) < p.2 := by exact_mod_cast p.2.pos
      have ha1 : |(((p.1 : ℕ) : ℤ) : ℝ)| = ((p.1 : ℕ) : ℝ) := by
        rw [Int.cast_natCast, abs_of_pos (by exact_mod_cast p.1.pos)]
      have ha2 : |(((p.2 : ℕ) : ℤ) : ℝ)| = ((p.2 : ℕ) : ℝ) := by
        rw [Int.cast_natCast, abs_of_pos (by exact_mod_cast p.2.pos)]
      cases b
      · simp only [emb, Bool.false_eq_true, ↓reduceIte, neg_mul_neg, mul_pos hp1 hp2,
          not_lt.mpr (neg_lt_zero.mpr hp1).le, Int.cast_neg, abs_neg, ha1, ha2]
        rw [hquad.inv, hodd.eval_neg, Int.cast_natCast, ← hqpow p]
        push_cast; ring
      · simp only [emb, ↓reduceIte, mul_pos hp1 hp2, hp1, ha1, ha2]
        rw [hquad.inv, Int.cast_natCast, ← hqpow p]
        push_cast; ring
    have hs_pnat : Summable fun p : ℕ+ × ℕ+ ↦
        (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
          (χ p.2 * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2)) := by
      have h := TauCeti.summable_mul_pow_mul
        (by simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_qParam_lt_one 1 z)
        (f := fun p : ℕ+ × ℕ+ ↦ (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) * χ p.2)
        (C := ‖-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)‖)
        (fun p ↦ by
          rw [norm_mul]
          calc _ ≤ ‖-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)‖ * 1 := by
                gcongr; exact DirichletCharacter.norm_le_one χ _
            _ = _ := mul_one _)
      refine h.congr fun p ↦ by simp [mul_assoc]
    have hsp : Summable fun x : Bool × (ℕ+ × ℕ+) ↦
        ‖(-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
          (χ x.2.2 * cexp (2 * π * I * z) ^ ((x.2.1 : ℕ) * x.2.2))‖ := by
      rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
      exact ⟨fun _ ↦ hs_pnat.norm, Summable.of_finite⟩
    have hsp' : Summable fun x : Bool × (ℕ+ × ℕ+) ↦
        (-2 * I * gaussSum χ ZMod.stdAddChar * (Z.im : ℂ)) *
          (χ x.2.2 * cexp (2 * π * I * z) ^ ((x.2.1 : ℕ) * x.2.2)) :=
      Summable.of_norm hsp
    simp_rw [hpair]
    rw [hsp'.tsum_prod, tsum_fintype]
    simp only [Fintype.sum_bool, tsum_mul_left]
    ring
  -- Regroup `∑_{p : ℕ+ × ℕ+} χ(p.2) q^{p.1 p.2}` into the `q`-expansion of `normalizedCharE1MF 1 χ`
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * χ (-1) = -1 := by
    rw [DirichletCharacter.modOne_eq_one', one_mul, hodd]
  have hsum_q : HasSum (fun n : ℕ ↦
      (qExpansion 1
        (normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ (by simp))).coeff n *
        Function.Periodic.qParam 1 z ^ n)
      (normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ (by simp) z) :=
    ModularForm.hasSum_qExpansion
      (f := normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ (by simp))
      one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map q) z
  have hgroup_pnat : ∑' p : ℕ+ × ℕ+, χ p.2 * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2) =
      normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ (by simp) z -
        (-(χ.generalizedBernoulli 1) / 2) := by
    have hs_p : Summable fun p : ℕ+ × ℕ+ ↦ χ p.2 * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2) := by
      have h := TauCeti.summable_mul_pow_mul
        (by simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_qParam_lt_one 1 z)
        (f := fun p : ℕ+ × ℕ+ ↦ χ p.2) (C := 1)
        (fun p ↦ DirichletCharacter.norm_le_one χ _)
      refine h.congr fun p ↦ by simp
    have hregroup : ∑' p : ℕ+ × ℕ+, χ p.2 * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2) =
        ∑' n : ℕ+, ∑ x ∈ (n : ℕ).divisorsAntidiagonal,
          χ x.2 * cexp (2 * π * I * z) ^ (x.1 * x.2) := by
      have hS_sig := sigmaAntidiagonalEquivProd.summable_iff.mpr hs_p
      rw [← sigmaAntidiagonalEquivProd.tsum_eq]
      refine hS_sig.tsum_sigma.trans (tsum_congr fun n ↦ ?_)
      rw [tsum_fintype, Finset.univ_eq_attach]
      exact (n : ℕ).divisorsAntidiagonal.sum_attach fun x : ℕ × ℕ ↦
        χ x.2 * cexp (2 * π * I * z) ^ (x.1 * x.2)
    have hcoeff_n (n : ℕ+) :
        ∑ x ∈ (n : ℕ).divisorsAntidiagonal, χ x.2 * cexp (2 * π * I * z) ^ (x.1 * x.2) =
        (qExpansion 1 (normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ
          (by simp))).coeff n * Function.Periodic.qParam 1 z ^ (n : ℕ) := by
      rw [qExpansion_normalizedCharE1MF_coeff _ _ (by simp) hpar hprim n.ne_zero,
        DirichletCharacter.twistedDivisorSum_apply,
        ← Nat.sum_divisorsAntidiagonal' (f := fun a b : ℕ ↦
          (1 : DirichletCharacter ℂ 1) a * χ b * (b : ℂ) ^ 0), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1, DirichletCharacter.modOne_eq_one', one_mul,
        pow_zero, mul_one]
      simp [Function.Periodic.qParam]
    have h0 : (qExpansion 1 (normalizedCharE1MF (N := q) (1 : DirichletCharacter ℂ 1) χ
        (by simp))).coeff 0 = -(χ.generalizedBernoulli 1) / 2 := by
      rw [qExpansion_normalizedCharE1MF_coeff_zero _ _ (by simp) hpar hprim]
      simp [hq1]
    have hsplit_q := tsum_zero_pnat_eq_tsum_nat hsum_q.summable
    rw [hsum_q.tsum_eq, pow_zero, mul_one, h0] at hsplit_q
    rw [hregroup, tsum_congr hcoeff_n]
    exact eq_sub_of_add_eq' hsplit_q
  -- Put `rowZero` and `S_nz` together!
  rw [hΛ]
  rw [setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun t ht ↦ hsplit_t t ht),
    integral_add (integrableOn_rowZero Z hprim hodd) hint_nz,
    integral_rowZero Z hprim hodd, hInt_nz, hgroup_pnat]
  have hzero := two_mul_LFunction_one_of_isQuadratic hprim hodd hquad
  have hL0 : 2 * ((q * Z.im / π : ℝ) : ℂ) * χ.LFunction 1 =
      (Z.im : ℂ) * (-4 * I * gaussSum χ ZMod.stdAddChar * (-(χ.generalizedBernoulli 1) / 2)) := by
    rw [← hzero]
    push_cast; ring
  rw [hL0]
  ring

/-! ### `thetaK`, `E1ND`, `thetaKE1Prod`, and level-`M` evaluation at `s = 1` -/

/-- `Θ_K(z) = normalizedCharE1MF 1 χ_D`: the weight-1 modular form on `Γ₁(|D|)` with character `χ_D`
and positive Fourier coefficients `r_K(n) = ∑_{d ∣ n} χ_D(d)`. -/
noncomputable def thetaK {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) :
    ModularForm ((Gamma1 D.natAbs).map (mapGL ℝ)) 1 :=
  normalizedCharE1MF (N := D.natAbs) (1 : DirichletCharacter ℂ 1) (chiD hD_fund) (by simp)

/-- `r_K(n) = ∑_{d ∣ n} χ_D(d)` (`0` at `n = 0`). -/
noncomputable def rK {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, chiD hD_fund d

theorem rK_zero {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) :
    rK hD_fund 0 = 0 := by
  simp [rK]

theorem rK_one {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) :
    rK hD_fund 1 = 1 := by
  simp [rK]

theorem chiD_odd_of_neg {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) : (chiD hD_fund).Odd := by
  rw [DirichletCharacter.Odd, chiD,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one, Int.sign_eq_neg_one_of_neg hD_neg]
  simp

theorem qExpansion_thetaK_coeff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (thetaK hD_fund)).coeff n = rK hD_fund n := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * chiD hD_fund (-1) = -1 := by
    rw [DirichletCharacter.modOne_eq_one', one_mul, chiD_odd_of_neg hD_neg hD_fund]
  rw [thetaK, qExpansion_normalizedCharE1MF_coeff _ _ (by simp) hpar
    (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD_fund) hn,
    DirichletCharacter.twistedDivisorSum_apply, rK]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [DirichletCharacter.modOne_eq_one', one_mul, pow_zero, mul_one]

theorem qExpansion_thetaK_coeff_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    (qExpansion 1 (thetaK hD_fund)).coeff 0 = -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * chiD hD_fund (-1) = -1 := by
    rw [DirichletCharacter.modOne_eq_one', one_mul, chiD_odd_of_neg hD_neg hD_fund]
  have hq1 : D.natAbs ≠ 1 := ne_one_of_odd (chiD_odd_of_neg hD_neg hD_fund)
  rw [thetaK, qExpansion_normalizedCharE1MF_coeff_zero _ _ (by simp) hpar
    (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD_fund)]
  simp [hq1]

theorem thetaK_mem_modFormCharSpace {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    thetaK hD_fund ∈ modFormCharSpace 1 (chiD hD_fund).toUnitHom := by
  rw [thetaK]
  have h := normalizedCharE1MF_mem_modFormCharSpace (N := D.natAbs)
    (1 : DirichletCharacter ℂ 1) (chiD hD_fund) (by simp)
  convert h using 2
  ext u
  simp [DirichletCharacter.changeLevel_self]

/-- The level-`N * |D|` weight-1 Eisenstein series with `N`-Euler factor stripped:
`E₁^{(N, D)}(z) = ∑_{t ∣ N} μ(t) χ_D(t) (N / t) Θ_K((N / t) z)`. -/
noncomputable def E1ND (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    ModularForm ((Gamma1 (N * D.natAbs)).map (mapGL ℝ)) 1 :=
  ∑ t ∈ N.divisors.attach,
    ((ArithmeticFunction.moebius (t : ℕ) : ℂ) * chiD hD_fund (t : ℕ) * ((N / (t : ℕ) : ℕ) : ℂ)) •
      normalizedCharE1MFRaise (N := N * D.natAbs) (1 : DirichletCharacter ℂ 1) (chiD hD_fund)
        (N / (t : ℕ)) (by
          rw [one_mul]
          exact Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors t.2)) _)

/-- The lifted Dirichlet character `η = χ_D^{(N)}` modulo `N * |D|`. -/
noncomputable def etaND (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) : DirichletCharacter ℂ (N * D.natAbs) :=
  (chiD hD_fund).changeLevel (dvd_mul_left D.natAbs N)

/-- The periodic weight `φ_η(c, d) = η(d)` on `(ZMod (N * |D|))²`. -/
noncomputable def etaWeightND (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ :=
  fun r ↦ etaND N hD_fund r.2

instance instNeZeroDivDivisors {N : ℕ} [NeZero N] (t : {x // x ∈ N.divisors}) :
    NeZero (N / (t : ℕ)) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors t.2))
    (Nat.pos_of_mem_divisors t.2)).ne'⟩

theorem E1ND_apply (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) :
    E1ND N hD_fund z = ∑ t ∈ N.divisors.attach,
      ((ArithmeticFunction.moebius (t : ℕ) : ℂ) * chiD hD_fund (t : ℕ) *
        ((N / (t : ℕ) : ℕ) : ℂ)) *
        thetaK hD_fund (scaleGL (N / (t : ℕ)) • z) := by
  simp only [E1ND, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hdvd : (N / (t : ℕ)) * (1 * D.natAbs) ∣ N * D.natAbs := by
    rw [one_mul]
    exact Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors t.2)) _
  have h1 := normalizedCharE1MFRaise_apply (1 : DirichletCharacter ℂ 1) (chiD hD_fund) hdvd z
  rw [h1]
  congr 1
  exact congrFun (coe_normalizedCharE1MF_congr (1 : DirichletCharacter ℂ 1) (chiD hD_fund)
    (one_mul D.natAbs) dvd_rfl (by simp)) _

theorem E1ND_mem_modFormCharSpace (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    E1ND N hD_fund ∈ modFormCharSpace 1 (etaND N hD_fund).toUnitHom := by
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
  have hdvd : (N / (t : ℕ)) * (1 * D.natAbs) ∣ N * D.natAbs := by
    rw [one_mul]
    exact Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors t.2)) _
  have h := normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1)
    (chiD hD_fund) hdvd
  convert h using 2
  ext u
  simp [etaND]

theorem thetaK_restrict_mem_modFormCharSpace (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd (dvd_mul_left D.natAbs N)))
      (thetaK hD_fund) ∈ modFormCharSpace 1 (etaND N hD_fund).toUnitHom := by
  have h := normalizedCharE1MFRaise_mem_modFormCharSpace (N := N * D.natAbs)
    (1 : DirichletCharacter ℂ 1) (chiD hD_fund) (t := 1)
    (by rw [one_mul, one_mul]; exact dvd_mul_left D.natAbs N)
  have h1 : normalizedCharE1MFRaise (N := N * D.natAbs) (1 : DirichletCharacter ℂ 1)
      (chiD hD_fund) 1 (by rw [one_mul, one_mul]; exact dvd_mul_left D.natAbs N) =
      ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd (dvd_mul_left D.natAbs N)))
        (thetaK hD_fund) := by
    apply DFunLike.ext
    intro z
    rw [normalizedCharE1MFRaise_apply, ModularForm.coe_restrict, scaleGL_one, one_smul]
    exact congrFun (coe_normalizedCharE1MF_congr (1 : DirichletCharacter ℂ 1) (chiD hD_fund)
      (one_mul D.natAbs) dvd_rfl (by simp)) z
  rw [← h1]
  convert h using 2
  ext u
  simp [etaND]

/-- The weight-2 modular form `Θ_K · E₁^{(N, D)}` on `Γ₀(N * |D|)` with trivial nebentypus
(since `χ_D` is quadratic, `η · η = 1`). -/
noncomputable def thetaKE1Prod (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    ModularForm ((Gamma0 (N * D.natAbs)).map (mapGL ℝ)) 2 := by
  let f₁ : ModularForm ((Gamma1 (N * D.natAbs)).map (mapGL ℝ)) 1 :=
    ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd (dvd_mul_left D.natAbs N)))
      (thetaK hD_fund)
  let f₂ : ModularForm ((Gamma1 (N * D.natAbs)).map (mapGL ℝ)) 1 := E1ND N hD_fund
  let prod : ModularForm ((Gamma1 (N * D.natAbs)).map (mapGL ℝ)) 2 :=
    (show (1 : ℤ) + 1 = 2 by norm_num) ▸ f₁.mul f₂
  have hmem : prod ∈ modFormCharSpace 2 (1 : (ZMod (N * D.natAbs))ˣ →* ℂˣ) := by
    rw [mem_modFormCharSpace_one_iff]
    intro γ hγ
    obtain ⟨g, hg, rfl⟩ := hγ
    have h1 := (TauCeti.mem_modFormCharSpace_iff_nebentypus 1 _ _).mp
      (thetaK_restrict_mem_modFormCharSpace N hD_fund) ⟨g, hg⟩
    have h2 := (TauCeti.mem_modFormCharSpace_iff_nebentypus 1 _ _).mp
      (E1ND_mem_modFormCharSpace N hD_fund) ⟨g, hg⟩
    have hquad : ((etaND N hD_fund).toUnitHom ((Gamma0Map _).toHomUnits ⟨g, hg⟩) : ℂ) *
        ((etaND N hD_fund).toUnitHom ((Gamma0Map _).toHomUnits ⟨g, hg⟩) : ℂ) = 1 := by
      rw [MulChar.coe_toUnitHom, etaND]
      set u := (Gamma0Map (N * D.natAbs)).toHomUnits ⟨g, hg⟩
      have hsq := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic
        (R := ℂ) hD_fund
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_left D.natAbs N)]
      have hu : IsUnit (ZMod.cast (u : ZMod (N * D.natAbs)) : ZMod D.natAbs) := by
        have : (ZMod.cast (u : ZMod (N * D.natAbs)) : ZMod D.natAbs) =
            (ZMod.unitsMap (dvd_mul_left D.natAbs N) u : (ZMod D.natAbs)ˣ) := by
          rw [ZMod.unitsMap_val]
        rw [this]
        exact Units.isUnit _
      obtain ⟨v, hv⟩ := hu
      rw [← hv]
      exact TauTrack.GrossZagier.QuadraticTwistChar.apply_mul_self_of_isQuadratic hsq v
    ext z
    have hprod_coe : ⇑prod = ⇑f₁ * ⇑f₂ := rfl
    rw [hprod_coe]
    have hmul_slash : ((⇑f₁ * ⇑f₂) ∣[(2 : ℤ)] mapGL ℝ g) z =
        (⇑f₁ ∣[(1 : ℤ)] mapGL ℝ g) z * (⇑f₂ ∣[(1 : ℤ)] mapGL ℝ g) z := by
      have h := ModularForm.mul_slash (k1 := 1) (k2 := 1) (mapGL ℝ g) ⇑f₁ ⇑f₂
      simpa using congrFun h z
    rw [hmul_slash, h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    linear_combination (f₁ z * f₂ z) * hquad
  exact modFormCharSpaceOneEquiv (N * D.natAbs) 2 ⟨prod, hmem⟩

@[simp]
theorem coe_thetaKE1Prod (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) :
    thetaKE1Prod N hD_fund z = thetaK hD_fund z * E1ND N hD_fund z := by
  unfold thetaKE1Prod
  dsimp only
  rw [coe_modFormCharSpaceOneEquiv_apply]
  rfl

/-- Möbius expansion of the lifted character `η = χ_D^{(N)}` on integers:
`η(d) = ∑_{t ∣ N} μ(t) [t ∣ d] χ_D(d)`. -/
private theorem etaND_intCast_eq_sum_moebius (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (d : ℤ) :
    etaND N hD_fund (d : ZMod (N * D.natAbs)) =
      ∑ t ∈ N.divisors, (ArithmeticFunction.moebius t : ℂ) *
        (if (t : ℤ) ∣ d then chiD hD_fund (d : ZMod D.natAbs) else 0) := by
  have hq1 : D.natAbs ≠ 1 := ne_one_of_odd (chiD_odd_of_neg hD_neg hD_fund)
  have hM1 : N * D.natAbs ≠ 1 := by
    intro h
    exact hq1 (Nat.eq_one_of_mul_eq_one_left h)
  rcases eq_or_ne d 0 with rfl | hd
  · simp [DirichletCharacter.map_zero' _ hM1, DirichletCharacter.map_zero' _ hq1]
  -- For `d ≠ 0`, use `∑_{t ∣ gcd(N, |d|)} μ(t) = [gcd(N, |d|) = 1]`
  set m := d.natAbs with hm_def
  have hm0 : 0 < m := Int.natAbs_pos.mpr hd
  have hsum_mob : (∑ t ∈ N.divisors,
      if (t : ℤ) ∣ d then (ArithmeticFunction.moebius t : ℂ) else 0) =
      if Nat.Coprime m N then 1 else 0 := by
    have hfilt : (∑ t ∈ N.divisors, if (t : ℤ) ∣ d then (ArithmeticFunction.moebius t : ℂ) else 0) =
        ∑ t ∈ (Nat.gcd N m).divisors, (ArithmeticFunction.moebius t : ℂ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t
      simp only [Finset.mem_filter, Nat.mem_divisors, Ne, Nat.gcd_eq_zero_iff, hm0.ne',
        and_false, not_false_eq_true, and_true, NeZero.ne N, Nat.dvd_gcd_iff, Int.natCast_dvd,
        ← hm_def]
    have hmob : (∑ t ∈ (Nat.gcd N m).divisors, (ArithmeticFunction.moebius t : ℤ)) =
        if Nat.gcd N m = 1 then 1 else 0 := by
      have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta)
        (Nat.gcd N m)
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    rw [hfilt, ← Int.cast_sum, hmob]
    split_ifs with h1 h2
    · simp
    · exact absurd (by rwa [Nat.Coprime, Nat.gcd_comm]) h2
    · exact absurd (by rwa [Nat.gcd_comm] : Nat.gcd N m = 1) h1
    · simp
  have hrhs : ∑ t ∈ N.divisors, (ArithmeticFunction.moebius t : ℂ) *
      (if (t : ℤ) ∣ d then chiD hD_fund (d : ZMod D.natAbs) else 0) =
      (if Nat.Coprime m N then 1 else 0) * chiD hD_fund (d : ZMod D.natAbs) := by
    rw [← hsum_mob, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
  rw [hrhs]
  have hcop_int : ∀ k : ℕ, IsUnit (d : ZMod k) ↔ Nat.Coprime m k := fun k ↦ by
    rcases Int.natAbs_eq d with h | h
    · rw [h, Int.cast_natCast, ZMod.isUnit_iff_coprime]
    · rw [h, Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff, ZMod.isUnit_iff_coprime]
  split_ifs with hN
  · rw [one_mul]
    by_cases hq : Nat.Coprime m D.natAbs
    · have hM : Nat.Coprime m (N * D.natAbs) := hN.mul_right hq
      have hisCop : IsCoprime d ((N * D.natAbs : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, ← hm_def, Int.natAbs_natCast]
        exact hM
      exact DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_left D.natAbs N) hisCop
    · have hM : ¬ Nat.Coprime m (N * D.natAbs) := fun h ↦ hq h.coprime_mul_left_right
      rw [(etaND N hD_fund).map_nonunit (mt (hcop_int _).mp hM),
        (chiD hD_fund).map_nonunit (mt (hcop_int _).mp hq)]
  · rw [zero_mul]
    have hM : ¬ Nat.Coprime m (N * D.natAbs) := fun h ↦ hN h.coprime_mul_right_right
    exact (etaND N hD_fund).map_nonunit (mt (hcop_int _).mp hM)

/-- Möbius decomposition of `completedTwist (M z) φ_η s` into level-`q` completed series for all
`s ∈ ℂ`. -/
private theorem completedTwist_etaND_eq (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) (s : ℂ) :
    completedTwist (scalePt (N * D.natAbs) z) (etaWeightND N hD_fund) s =
      (N : ℂ) ^ s * ∑ t ∈ N.divisors.attach,
        (ArithmeticFunction.moebius (t : ℕ) : ℂ) * chiD hD_fund (t : ℕ) * ((t : ℕ) : ℂ) ^ (1 - s) *
          completedTwist (scalePt ((N / (t : ℕ)) * D.natAbs) z)
            (fun r : ZMod D.natAbs × ZMod D.natAbs ↦ chiD hD_fund r.2) s := by
  set M := N * D.natAbs
  set q := D.natAbs
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have ht_ne (t : {x // x ∈ N.divisors}) : ((t : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors t.2).ne'
  -- Both sides are entire in `s`
  have hdiffR : Differentiable ℂ fun s : ℂ ↦
      (N : ℂ) ^ s * ∑ t ∈ N.divisors.attach,
        (ArithmeticFunction.moebius (t : ℕ) : ℂ) * chiD hD_fund (t : ℕ) * ((t : ℕ) : ℂ) ^ (1 - s) *
          completedTwist (scalePt ((N / (t : ℕ)) * q) z)
            (fun r : ZMod q × ZMod q ↦ chiD hD_fund r.2) s := by
    refine (EisensteinDual.differentiable_const_cpow hN0 differentiable_id).mul ?_
    refine Differentiable.fun_sum fun t _ ↦ ?_
    exact (((differentiable_const _).mul (EisensteinDual.differentiable_const_cpow (ht_ne t)
      ((differentiable_const 1).sub differentiable_id))).mul
      (differentiable_completedTwist _ _))
  refine EisensteinDual.eq_of_eq_on_re_gt (differentiable_completedTwist _ _) hdiffR (3 / 2)
    (fun s hs ↦ ?_) s
  -- Prove the identity on `Re s > 3/2` directly on `twistSeries`
  rw [completedTwist_eq _ _ hs]
  have hterm_eq (t : {x // x ∈ N.divisors}) :
      completedTwist (scalePt ((N / (t : ℕ)) * q) z)
        (fun r : ZMod q × ZMod q ↦ chiD hD_fund r.2) s =
      (q : ℂ) ^ s * (π : ℂ) ^ (-s) * Gamma s *
        twistSeries (scalePt ((N / (t : ℕ)) * q) z)
          (fun r : ZMod q × ZMod q ↦ chiD hD_fund r.2) s :=
    completedTwist_eq _ _ hs
  simp_rw [hterm_eq]
  have hMs : ((M : ℕ) : ℂ) ^ s = (N : ℂ) ^ s * (q : ℂ) ^ s := by
    simp only [M, Nat.cast_mul]
    exact Complex.natCast_mul_cpow N q s
  -- Expand `twistSeries (M z) φ_η s` using `etaND_intCast_eq_sum_moebius`
  have hts : twistSeries (scalePt M z) (etaWeightND N hD_fund) s =
      ∑ t ∈ N.divisors.attach,
        (ArithmeticFunction.moebius (t : ℕ) : ℂ) * chiD hD_fund (t : ℕ) * ((t : ℕ) : ℂ) ^ (1 - s) *
          twistSeries (scalePt ((N / (t : ℕ)) * q) z)
            (fun r : ZMod q × ZMod q ↦ chiD hD_fund r.2) s := by
    set Z := scalePt M z
    have hA : Summable fun p : ℤ × ℤ ↦
        chiD hD_fund (p.2 : ZMod q) * pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s :=
      EisensteinDual.summable_twistTerm Z (fun r : ZMod q × ZMod q ↦ chiD hD_fund r.2) hs
    have hC (t : ℕ) : Summable fun p : ℤ × ℤ ↦
        (ArithmeticFunction.moebius t : ℂ) *
          (if (t : ℤ) ∣ p.2 then chiD hD_fund (p.2 : ZMod q) else 0) *
            pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s := by
      refine Summable.of_norm_bounded (hA.norm.mul_left ‖(ArithmeticFunction.moebius t : ℂ)‖)
        fun p ↦ ?_
      split_ifs
      · rw [mul_assoc, mul_div_assoc, norm_mul]
      · simp only [mul_zero, zero_mul, zero_div, norm_zero]; positivity
    have hpt : ∀ p : ℤ × ℤ,
        etaWeightND N hD_fund ((p.1 : ZMod M), (p.2 : ZMod M)) * pf Z p.1 p.2 /
            ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s =
        ∑ t ∈ N.divisors.attach,
          (ArithmeticFunction.moebius (t : ℕ) : ℂ) *
            (if ((t : ℕ) : ℤ) ∣ p.2 then chiD hD_fund (p.2 : ZMod q) else 0) *
              pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s := by
      intro p
      simp only [etaWeightND]
      rw [etaND_intCast_eq_sum_moebius N hD_neg hD_fund p.2,
        ← Finset.sum_attach N.divisors, Finset.sum_mul, Finset.sum_div]
    rw [twistSeries, tsum_congr hpt,
      Summable.tsum_finsetSum (f := fun (t : {x // x ∈ N.divisors}) (p : ℤ × ℤ) ↦
        (ArithmeticFunction.moebius (t : ℕ) : ℂ) *
          (if ((t : ℕ) : ℤ) ∣ p.2 then chiD hD_fund (p.2 : ZMod q) else 0) *
            pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s) (fun t _ ↦ hC (t : ℕ))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_pos : 0 < (t : ℕ) := Nat.pos_of_mem_divisors t.2
    have ht_dvd : (t : ℕ) ∣ N := Nat.dvd_of_mem_divisors t.2
    have hZ_eq : (M : ℝ) = (t : ℕ) * (((N / (t : ℕ)) * q : ℕ) : ℝ) := by
      have : M = (t : ℕ) * ((N / (t : ℕ)) * q) := by
        simp only [M]; rw [← mul_assoc, Nat.mul_div_cancel' ht_dvd]
      exact_mod_cast this
    let g : ℤ × ℤ → ℤ × ℤ := fun u ↦ (u.1, ((t : ℕ) : ℤ) * u.2)
    have hg : Function.Injective g := fun u₁ u₂ h ↦ by
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext h.1 (mul_left_cancel₀ (by exact_mod_cast ht_pos.ne') h.2)
    have hsupp : Function.support (fun p : ℤ × ℤ ↦
        (ArithmeticFunction.moebius (t : ℕ) : ℂ) *
          (if ((t : ℕ) : ℤ) ∣ p.2 then chiD hD_fund (p.2 : ZMod q) else 0) *
            pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s) ⊆ Set.range g := by
      intro p hp
      by_contra hr
      apply hp
      have hnd : ¬ ((t : ℕ) : ℤ) ∣ p.2 := by
        rintro ⟨d', hd'⟩
        exact hr ⟨(p.1, d'), Prod.ext rfl (by simp only [g, hd'])⟩
      simp [hnd]
    rw [← hg.tsum_eq hsupp, twistSeries, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    have hdvd_g : ((t : ℕ) : ℤ) ∣ (g u).2 := dvd_mul_right _ _
    simp only [g, hdvd_g, ↓reduceIte]
    have hpf : pf Z (u.1 : ℝ) (((t : ℕ) : ℝ) * (u.2 : ℝ)) =
        ((t : ℕ) : ℂ) * pf (scalePt ((N / (t : ℕ)) * q) z) u.1 u.2 := by
      unfold pf
      rw [scalePt_re, scalePt_im, scalePt_re, scalePt_im, hZ_eq]
      push_cast; ring
    have hqf : qf Z (u.1 : ℝ) (((t : ℕ) : ℝ) * (u.2 : ℝ)) =
        ((t : ℕ) : ℝ) * qf (scalePt ((N / (t : ℕ)) * q) z) u.1 u.2 := by
      unfold qf
      rw [scalePt_re, scalePt_im, scalePt_re, scalePt_im, hZ_eq]
      have htR : ((t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      have hNq : (0 : ℝ) < ((N / (t : ℕ)) * q : ℕ) := by
        have h1 : 0 < N / (t : ℕ) := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) ht_dvd) ht_pos
        exact_mod_cast Nat.mul_pos h1 (NeZero.pos q)
      have hy0 : z.im ≠ 0 := z.im_pos.ne'
      push_cast
      field_simp
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hpf, hqf, Complex.ofReal_mul, Complex.ofReal_mul_cpow (Nat.cast_nonneg _),
      map_mul, Complex.cpow_sub _ _ (ht_ne t), Complex.cpow_one]
    have hts0 : (((t : ℕ) : ℝ) : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast ht_pos.ne'))
    push_cast at hts0 ⊢
    field_simp
  rw [hMs, hts, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

private theorem completedTwist_chiD_one {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) :
    completedTwist (scalePt D.natAbs z)
        (fun r : ZMod D.natAbs × ZMod D.natAbs ↦ chiD hD_fund r.2) 1 =
      ((scalePt D.natAbs z).im : ℂ) * (4 * (Real.sqrt D.natAbs : ℂ) * thetaK hD_fund z) := by
  rw [completedTwist_chi_one
    (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD_fund)
    (chiD_odd_of_neg hD_neg hD_fund)
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD_fund),
    gaussSum_chiD hD_fund hD_neg]
  have hI : (-4 : ℂ) * I * (Real.sqrt D.natAbs : ℂ) * I = 4 * (Real.sqrt D.natAbs : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [← mul_assoc (-4 * I), hI]
  rfl

/-- **Holomorphic specialization of `PsiRankinSelberg/TwistFE` at `s = 1`**: for every level `N`, every negative
fundamental discriminant `D < 0` with `gcd(N, |D|) = 1`, and `M = N * |D|`,
`y⁻¹ Λ_{φ_η}(M z, 1) = 4 √|D| M · E₁^{(N, D)}(z)`. -/
theorem holomorphic_twistFE_at_one (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) :
    ((z.im : ℂ))⁻¹ * completedTwist (scalePt (N * D.natAbs) z) (etaWeightND N hD_fund) 1 =
      (4 * (Real.sqrt D.natAbs : ℂ) * ((N * D.natAbs : ℕ) : ℂ)) * E1ND N hD_fund z := by
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  rw [completedTwist_etaND_eq N hD_neg hD_fund z 1, E1ND_apply, Finset.mul_sum, Finset.mul_sum]
  simp only [Complex.cpow_one, sub_self, Complex.cpow_zero, mul_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hscale : scalePt ((N / (t : ℕ)) * D.natAbs) z =
      scalePt D.natAbs (scaleGL (N / (t : ℕ)) • z) := by
    apply UpperHalfPlane.ext
    simp only [scalePt, UpperHalfPlane.coe_mk, TauCeti.coe_scaleGL_smul, Nat.cast_mul]
    ring
  rw [hscale, completedTwist_chiD_one hD_neg hD_fund]
  have him : (scalePt D.natAbs (scaleGL (N / (t : ℕ)) • z)).im =
      ((N / (t : ℕ) : ℕ) : ℝ) * (D.natAbs : ℝ) * z.im := by
    rw [← hscale, scalePt_im]
    push_cast; ring
  rw [him, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Nat.cast_mul]
  have hcancel : ((z.im : ℂ))⁻¹ * (z.im : ℂ) = 1 := inv_mul_cancel₀ hy
  linear_combination ((N : ℂ) * (ArithmeticFunction.moebius (t : ℕ) : ℂ) * chiD hD_fund (t : ℕ) *
    ((N / (t : ℕ) : ℕ) : ℂ) * (D.natAbs : ℂ) * (4 * (Real.sqrt D.natAbs : ℂ)) *
    thetaK hD_fund (scaleGL (N / (t : ℕ)) • z)) * hcancel

end WeightOneAtOne

/-! ## Section 3: Rankin–Selberg continuation, global Fubini, evaluation at `s = 1`, unfolding -/

section RankinSelbergContinuation

/-! ### Cosets of `Γ̄₀(M)` for general level `M` -/

private instance finiteIndex_Gamma0bar (M : ℕ) [NeZero M] : (Gamma0bar M).FiniteIndex := by
  refine ⟨fun h ↦ ?_⟩
  have hd := Subgroup.index_map_dvd (Gamma0 M) (QuotientGroup.mk'_surjective
    (Subgroup.center SL(2, ℤ)))
  rw [← Gamma0bar, h, zero_dvd_iff] at hd
  exact Subgroup.FiniteIndex.index_ne_zero hd

private noncomputable instance fintype_quot_Gamma0bar (M : ℕ) [NeZero M] :
    Fintype (PSL(2, ℤ) ⧸ Gamma0bar M) :=
  Fintype.ofFinite _

private noncomputable def pslLiftM (x : PSL(2, ℤ)) : SL(2, ℤ) := Quotient.out x

private noncomputable def cosetLiftM (M : ℕ) [NeZero M] (q : PSL(2, ℤ) ⧸ Gamma0bar M) :
    SL(2, ℤ) :=
  pslLiftM (q.out : PSL(2, ℤ))⁻¹

private theorem cosetLiftM_coe (M : ℕ) [NeZero M] (q : PSL(2, ℤ) ⧸ Gamma0bar M) :
    ((cosetLiftM M q : SL(2, ℤ)) : PSL(2, ℤ)) = (q.out : PSL(2, ℤ))⁻¹ :=
  QuotientGroup.out_eq' _

private theorem setLIntegral_cosetLiftM (M : ℕ) [NeZero M] (G : ℍ → ℝ≥0∞)
    (q : PSL(2, ℤ) ⧸ Gamma0bar M) :
    ∫⁻ z in (q.out : PSL(2, ℤ))⁻¹ • (fdo : Set ℍ), G z =
      ∫⁻ w in fdo, G (cosetLiftM M q • w) := by
  rw [← cosetLiftM_coe M q, ← Set.image_smul,
    ← (measurePreserving_smul ((cosetLiftM M q : SL(2, ℤ)) : PSL(2, ℤ))
      volume).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) G fdo]
  rfl

private theorem measurableSet_domainN_M (M : ℕ) [NeZero M] : MeasurableSet (domainN M) :=
  MeasurableSet.iUnion fun _ ↦ isOpen_fdo.measurableSet.const_smul _

/-! ### The mixed level-1 kernel `w ↦ |Θ(γw)| |f(γw)| Im(γw)^{3/2}` -/

private noncomputable def mixedAt (Θ f : ℍ → ℂ) (γ : SL(2, ℤ)) (w : ℍ) : ℝ :=
  ‖Θ (γ • w)‖ * ‖f (γ • w)‖ * (γ • w).im ^ (3 / 2 : ℝ)

private theorem mixedAt_eq_slash (Θ f : ℍ → ℂ) (γ : SL(2, ℤ)) (w : ℍ) :
    mixedAt Θ f γ w =
      ‖(Θ ∣[(1 : ℤ)] (γ : GL (Fin 2) ℝ)) w‖ * ‖(f ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) w‖ *
        w.im ^ (3 / 2 : ℝ) := by
  have hD : denom (γ : GL (Fin 2) ℝ) w ≠ 0 := UpperHalfPlane.denom_ne_zero _ w
  have hnD : 0 < ‖denom (γ : GL (Fin 2) ℝ) w‖ := norm_pos_iff.mpr hD
  have h1 : ‖(Θ ∣[(1 : ℤ)] (γ : GL (Fin 2) ℝ)) w‖ =
      ‖Θ (γ • w)‖ * ‖denom (γ : GL (Fin 2) ℝ) w‖⁻¹ := by
    rw [← ModularForm.SL_slash, ModularForm.SL_slash_apply, zpow_neg_one, norm_mul, norm_inv]
  have h2 : ‖(f ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ)) w‖ =
      ‖f (γ • w)‖ * (‖denom (γ : GL (Fin 2) ℝ) w‖ ^ 2)⁻¹ := by
    rw [← ModularForm.SL_slash, ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, norm_mul,
      norm_inv, norm_pow]
  have him : (γ • w).im = w.im / ‖denom (γ : GL (Fin 2) ℝ) w‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have himpow : (γ • w).im ^ (3 / 2 : ℝ) =
      w.im ^ (3 / 2 : ℝ) / ‖denom (γ : GL (Fin 2) ℝ) w‖ ^ 3 := by
    rw [him, Real.div_rpow w.im_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hnD.le, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [mixedAt, h1, h2, himpow]
  field_simp

private theorem continuous_mixedAt {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    (Θ : ModularForm Γ₁ 1) (f : CuspForm Γ₂ 2) (γ : SL(2, ℤ)) :
    Continuous (mixedAt ⇑Θ ⇑f γ) := by
  have hsmul : Continuous fun w : ℍ ↦ γ • w :=
    (continuous_const_smul (γ : GL (Fin 2) ℝ)).congr fun w ↦ (ModularGroup.sl_moeb γ w).symm
  unfold mixedAt
  exact (((ModularFormClass.continuous Θ).comp hsmul).norm.mul
    ((ModularFormClass.continuous f).comp hsmul).norm).mul
    ((UpperHalfPlane.continuous_im.comp hsmul).rpow_const fun w ↦ Or.inl (γ • w).im_ne_zero)

open ConjAct Pointwise in
private theorem isKernel_mixedAt {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    [Γ₁.IsArithmetic] [Γ₂.IsArithmetic]
    (Θ : ModularForm Γ₁ 1) (f : CuspForm Γ₂ 2) (γ : SL(2, ℤ)) :
    IsKernel (mixedAt ⇑Θ ⇑f γ) := by
  have hcont := continuous_mixedAt Θ f γ
  have hnonneg : ∀ w : ℍ, 0 ≤ mixedAt ⇑Θ ⇑f γ w := fun w ↦ by unfold mixedAt; positivity
  have hO : ∀ t : ℝ, (fun w ↦ mixedAt ⇑Θ ⇑f γ w) =O[atImInfty] fun w ↦ w.im ^ t := by
    intro t
    have : ((toConjAct (γ : GL (Fin 2) ℝ)⁻¹) • Γ₁).IsArithmetic := by
      simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
        using! Subgroup.IsArithmetic.conj Γ₁ (mapGL ℚ γ)⁻¹
    have : ((toConjAct (γ : GL (Fin 2) ℝ)⁻¹) • Γ₂).IsArithmetic := by
      simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
        using! Subgroup.IsArithmetic.conj Γ₂ (mapGL ℚ γ)⁻¹
    have hΘ_bdd : (fun w ↦ ‖(ModularForm.translate Θ (γ : GL (Fin 2) ℝ)) w‖) =O[atImInfty]
        fun _ : ℍ ↦ (1 : ℝ) :=
      (ModularFormClass.bdd_at_infty (ModularForm.translate Θ (γ : GL (Fin 2) ℝ))).norm_left
    obtain ⟨c, hc, hf_exp⟩ := CuspFormClass.exp_decay_atImInfty'
      (CuspForm.translate f (γ : GL (Fin 2) ℝ))
    have hf_O : (fun w ↦ ‖(CuspForm.translate f (γ : GL (Fin 2) ℝ)) w‖) =O[atImInfty]
        fun w : ℍ ↦ Real.exp (-c * w.im) :=
      hf_exp.norm_left
    have hprod : (fun w : ℍ ↦ mixedAt ⇑Θ ⇑f γ w) =O[atImInfty]
        fun w : ℍ ↦ Real.exp (-c * w.im) * w.im ^ (3 / 2 : ℝ) := by
      have heq : (fun w : ℍ ↦ mixedAt ⇑Θ ⇑f γ w) = fun w ↦
          ‖(ModularForm.translate Θ (γ : GL (Fin 2) ℝ)) w‖ *
            ‖(CuspForm.translate f (γ : GL (Fin 2) ℝ)) w‖ * w.im ^ (3 / 2 : ℝ) := by
        funext w
        rw [mixedAt_eq_slash, ModularForm.coe_translate, CuspForm.coe_translate]
      rw [heq]
      have h1 := (hΘ_bdd.mul hf_O).mul (isBigO_refl (fun w : ℍ ↦ w.im ^ (3 / 2 : ℝ)) atImInfty)
      exact h1.congr' EventuallyEq.rfl (Eventually.of_forall fun w ↦ by simp)
    refine hprod.trans ?_
    have hpow := (isLittleO_exp_neg_mul_rpow_atTop hc (t - 3 / 2)).isBigO.comp_tendsto
      (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap)
    refine (hpow.mul (isBigO_refl (fun w : ℍ ↦ w.im ^ (3 / 2 : ℝ)) atImInfty)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_add w.im_pos, sub_add_cancel]
  refine ⟨hcont, hnonneg, fun σ _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_fundamental_domain_of_isBigO hcont (hO (-σ))
  refine Measure.integrableOn_of_bounded (M := C)
    (ne_top_of_le_ne_top volume_fd_lt_top.ne (measure_mono fdo_subset_fd))
    (hcont.mul (UpperHalfPlane.continuous_im.rpow_const fun w ↦
      Or.inl w.im_ne_zero)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' isOpen_fdo.measurableSet).mpr (Eventually.of_forall fun w hw ↦ ?_)
  have h := hC w (fdo_subset_fd hw)
  have hy := w.im_pos
  rw [Real.norm_of_nonneg (hnonneg w)] at h
  rw [Real.norm_of_nonneg (mul_nonneg (hnonneg w) (Real.rpow_nonneg hy.le _))]
  calc mixedAt ⇑Θ ⇑f γ w * w.im ^ σ ≤ C * w.im ^ (-σ) * w.im ^ σ :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy.le _)
    _ = C := by rw [mul_assoc, ← Real.rpow_add hy]; simp

private noncomputable def rsKernel {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (w : ℍ) :
    ℝ :=
  ∑ q : PSL(2, ℤ) ⧸ Gamma0bar (N * D.natAbs),
    mixedAt ⇑(thetaK hD_fund) ⇑f (cosetLiftM (N * D.natAbs) q) w

private theorem isKernel_rsKernel {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    IsKernel (rsKernel hD_fund f) :=
  isKernel_finset_sum _ fun _ _ ↦ isKernel_mixedAt (thetaK hD_fund) f _

/-! ### The integrated theta function `rsTheta` and strong FE pair `rsFEPair` -/

/-- The integrand `pairing 1 Θ_K f z * y⁻¹ * G_φ(M z, t)` on `D_M`. -/
noncomputable def rsThetaIntegrand {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (t : ℝ) (z : ℍ) : ℂ :=
  pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ * thetaFE (scalePt (N * D.natAbs) z) φ t

private theorem norm_rsThetaIntegrand_smul_le {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (γ : SL(2, ℤ)) (w : ℍ)
    {t : ℝ} (ht : 0 < t) :
    ‖rsThetaIntegrand hD_fund f φ t (γ • w)‖ ≤
      (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
        mixedAt ⇑(thetaK hD_fund) ⇑f γ w *
          (epsteinTheta w (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) - 1) := by
  set z := γ • w
  have hM : (0 : ℝ) < (N * D.natAbs : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hy : 0 < z.im := z.im_pos
  have hθ := norm_thetaFE_smul_le (N := N * D.natAbs) φ γ w ht
  rw [scalePt_im] at hθ
  have hsq : Real.sqrt (((N * D.natAbs : ℕ) : ℝ) * z.im) *
      (Real.sqrt (π * (t / ((N * D.natAbs : ℕ) : ℝ))))⁻¹ =
      ((N * D.natAbs : ℕ) : ℝ) * Real.sqrt z.im * (Real.sqrt (π * t))⁻¹ := by
    rw [Real.sqrt_mul hM.le, show π * (t / ((N * D.natAbs : ℕ) : ℝ)) =
        (π * t) / ((N * D.natAbs : ℕ) : ℝ) by ring,
      Real.sqrt_div (by positivity), inv_div, div_eq_mul_inv]
    have hsm : Real.sqrt ((N * D.natAbs : ℕ) : ℝ) ^ 2 = ((N * D.natAbs : ℕ) : ℝ) :=
      Real.sq_sqrt hM.le
    calc Real.sqrt ((N * D.natAbs : ℕ) : ℝ) * Real.sqrt z.im *
            (Real.sqrt ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹)
        = (Real.sqrt ((N * D.natAbs : ℕ) : ℝ) ^ 2) * Real.sqrt z.im *
            (Real.sqrt (π * t))⁻¹ := by ring
      _ = _ := by rw [hsm]
  have hpow : z.im ^ 2 * z.im⁻¹ * Real.sqrt z.im = z.im ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show z.im ^ 2 * z.im⁻¹ = z.im ^ (1 : ℝ) by
      rw [Real.rpow_one]; field_simp, ← Real.rpow_add hy]
    congr 1; norm_num
  have hnorm : ‖rsThetaIntegrand hD_fund f φ t z‖ =
      ‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ 2 * z.im⁻¹ *
        ‖thetaFE (scalePt (N * D.natAbs) z) φ t‖ := by
    simp only [rsThetaIntegrand, pairing, norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (pow_nonneg hy.le _)]
  rw [hnorm, mixedAt]
  calc ‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ 2 * z.im⁻¹ * ‖thetaFE (scalePt (N * D.natAbs) z) φ t‖
      ≤ ‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ 2 * z.im⁻¹ *
          ((∑ i, ‖φ i‖) * Real.sqrt (((N * D.natAbs : ℕ) : ℝ) * z.im) *
            (Real.sqrt (π * (t / ((N * D.natAbs : ℕ) : ℝ))))⁻¹ *
            (epsteinTheta w (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) - 1)) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
    _ = ‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ 2 * z.im⁻¹ *
          ((∑ i, ‖φ i‖) * (Real.sqrt (((N * D.natAbs : ℕ) : ℝ) * z.im) *
            (Real.sqrt (π * (t / ((N * D.natAbs : ℕ) : ℝ))))⁻¹) *
            (epsteinTheta w (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) - 1)) := by ring
    _ = ‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ 2 * z.im⁻¹ *
          ((∑ i, ‖φ i‖) * (((N * D.natAbs : ℕ) : ℝ) * Real.sqrt z.im * (Real.sqrt (π * t))⁻¹) *
            (epsteinTheta w (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) - 1)) := by rw [hsq]
    _ = (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
          (‖thetaK hD_fund z‖ * ‖f z‖ * (z.im ^ 2 * z.im⁻¹ * Real.sqrt z.im)) *
          (epsteinTheta w (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) - 1) := by ring
    _ = _ := by rw [hpow]

private theorem measurable_thetaFE_uncurry_M (M : ℕ) [NeZero M] (φ : ZMod M × ZMod M → ℂ) :
    Measurable fun x : ℝ × ℍ ↦ thetaFE (scalePt M x.2) φ x.1 := by
  unfold thetaFE wTheta
  refine Measurable.tsum fun p ↦ ?_
  have hre : Measurable fun x : ℝ × ℍ ↦ (scalePt M x.2).re := by
    simp only [scalePt_re]
    exact measurable_const.mul (UpperHalfPlane.continuous_re.measurable.comp measurable_snd)
  have him : Measurable fun x : ℝ × ℍ ↦ (scalePt M x.2).im := by
    simp only [scalePt_im]
    exact measurable_const.mul (UpperHalfPlane.continuous_im.measurable.comp measurable_snd)
  have hqf : Measurable fun x : ℝ × ℍ ↦ qf (scalePt M x.2) p.1 p.2 := by
    unfold qf
    exact ((measurable_const.mul hre).add measurable_const).pow_const 2 |>.div him
      |>.add (measurable_const.mul him)
  have hpf : Measurable fun x : ℝ × ℍ ↦ pf (scalePt M x.2) p.1 p.2 := by
    unfold pf
    exact (Complex.measurable_ofReal.comp ((measurable_const.mul hre).add measurable_const)).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul him)))
  unfold wTerm
  exact measurable_const.mul (hpf.mul (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp
    ((measurable_const.mul (measurable_fst.div_const _)).mul hqf))))

private theorem measurable_rsThetaIntegrand {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) :
    Measurable fun x : ℝ × ℍ ↦ rsThetaIntegrand hD_fund f φ x.1 x.2 := by
  have hΘ := (ModularFormClass.continuous (thetaK hD_fund)).measurable
  have hf := (ModularFormClass.continuous f).measurable
  have him : Measurable fun z : ℍ ↦ z.im := UpperHalfPlane.continuous_im.measurable
  have hpair : Measurable fun z : ℍ ↦ pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ := by
    unfold pairing
    exact ((hΘ.mul (Complex.continuous_conj.measurable.comp hf)).mul
      (Complex.measurable_ofReal.comp (him.pow_const _))).mul
      (Complex.measurable_ofReal.comp him).inv
  exact (hpair.comp measurable_snd).mul (measurable_thetaFE_uncurry_M (N * D.natAbs) φ)

private theorem lintegral_rsThetaIntegrand_le {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in domainN (N * D.natAbs), ‖rsThetaIntegrand hD_fund f φ t z‖ₑ ≤
      ENNReal.ofReal ((∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
        kernelTheta (rsKernel hD_fund f) (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2))) := by
  set c := (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹
  set t₂ := t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)
  have hM : (0 : ℝ) < (N * D.natAbs : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : 0 ≤ c := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have hK := isKernel_rsKernel hD_fund f
  have hmeas : ∀ q : PSL(2, ℤ) ⧸ Gamma0bar (N * D.natAbs), Measurable fun w : ℍ ↦ ENNReal.ofReal
      (c * mixedAt ⇑(thetaK hD_fund) ⇑f (cosetLiftM (N * D.natAbs) q) w *
        (epsteinTheta w t₂ - 1)) := fun q ↦
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (continuous_mixedAt (thetaK hD_fund) f (cosetLiftM (N * D.natAbs) q)).measurable).mul
      ((measurable_epsteinTheta t₂).sub measurable_const))
  calc ∫⁻ z in domainN (N * D.natAbs), ‖rsThetaIntegrand hD_fund f φ t z‖ₑ
      ≤ ∑' q : PSL(2, ℤ) ⧸ Gamma0bar (N * D.natAbs),
          ∫⁻ z in (q.out : PSL(2, ℤ))⁻¹ • (fdo : Set ℍ), ‖rsThetaIntegrand hD_fund f φ t z‖ₑ :=
        lintegral_iUnion_le _ _
    _ = ∑ q : PSL(2, ℤ) ⧸ Gamma0bar (N * D.natAbs),
          ∫⁻ w in fdo, ‖rsThetaIntegrand hD_fund f φ t (cosetLiftM (N * D.natAbs) q • w)‖ₑ := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun q _ ↦ setLIntegral_cosetLiftM (N * D.natAbs) _ q
    _ ≤ ∑ q : PSL(2, ℤ) ⧸ Gamma0bar (N * D.natAbs), ∫⁻ w in fdo, ENNReal.ofReal
          (c * mixedAt ⇑(thetaK hD_fund) ⇑f (cosetLiftM (N * D.natAbs) q) w *
            (epsteinTheta w t₂ - 1)) := by
        refine Finset.sum_le_sum fun q _ ↦ lintegral_mono fun w ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_rsThetaIntegrand_smul_le hD_fund f φ _ w ht)
    _ = ∫⁻ w in fdo, ∑ q : PSL(2, ℤ) ⧸ Gamma0bar (N * D.natAbs), ENNReal.ofReal
          (c * mixedAt ⇑(thetaK hD_fund) ⇑f (cosetLiftM (N * D.natAbs) q) w *
            (epsteinTheta w t₂ - 1)) :=
        (lintegral_finsetSum _ fun q _ ↦ hmeas q).symm
    _ = ∫⁻ w in fdo, ENNReal.ofReal (c * (rsKernel hD_fund f w * (epsteinTheta w t₂ - 1))) := by
        refine lintegral_congr fun w ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (mul_nonneg hc (by
          unfold mixedAt; positivity)) (epsteinTheta_sub_one_nonneg w ht₂)]
        refine congrArg ENNReal.ofReal ?_
        rw [rsKernel, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ENNReal.ofReal (c * kernelTheta (rsKernel hD_fund f) t₂) := by
        rw [kernelTheta, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          ((hK.integrableOn_theta ht₂).const_mul c)
          (ae_of_all _ fun w ↦ mul_nonneg hc (mul_nonneg (hK.nonneg w)
            (epsteinTheta_sub_one_nonneg w ht₂)))]

private theorem integrableOn_rsThetaIntegrand {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (rsThetaIntegrand hD_fund f φ t) (domainN (N * D.natAbs)) :=
  ⟨((measurable_rsThetaIntegrand hD_fund f φ).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    (lintegral_rsThetaIntegrand_le hD_fund f φ ht).trans_lt ENNReal.ofReal_lt_top⟩

/-- **The integrated Rankin–Selberg theta function**
`Θ_{f, D}(φ, t) = ∫_{D_M} Θ_K(z) f̄(z) y G_φ(M z, t) dμ`. -/
noncomputable def rsTheta {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (t : ℝ) : ℂ :=
  ∫ z in domainN (N * D.natAbs), rsThetaIntegrand hD_fund f φ t z

private theorem norm_rsTheta_le {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖rsTheta hD_fund f φ t‖ ≤
      (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
        kernelTheta (rsKernel hD_fund f) (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) := by
  have hK := isKernel_rsKernel hD_fund f
  have hM : (0 : ℝ) < (N * D.natAbs : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h0 : 0 ≤ (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
      kernelTheta (rsKernel hD_fund f) (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) :=
    mul_nonneg (by positivity) (hK.theta_nonneg (by positivity))
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal h0 ?_)
  simp only [ofReal_norm]
  exact lintegral_rsThetaIntegrand_le hD_fund f φ ht

private theorem measurable_rsTheta {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) :
    StronglyMeasurable (rsTheta hD_fund f φ) :=
  (measurable_rsThetaIntegrand hD_fund f φ).stronglyMeasurable.integral_prod_right'

theorem rsTheta_inv {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) {x : ℝ} (hx : 0 < x) :
    rsTheta hD_fund f φ (1 / x) =
      ((((N * D.natAbs : ℕ) : ℂ)⁻¹ * ((x ^ (2 : ℝ) : ℝ) : ℂ)) •
        rsTheta hD_fund f (symplFT φ) x) := by
  rw [rsTheta, rsTheta, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [rsThetaIntegrand]
  rw [thetaFE_inv _ φ hx, smul_eq_mul]
  ring

theorem isBigO_rsTheta {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (r : ℝ) :
    rsTheta hD_fund f φ =O[atTop] (· ^ r) := by
  have hK := isKernel_rsKernel hD_fund f
  set n := Nat.ceil (-r)
  obtain ⟨Kn, hKn⟩ := hK.exists_theta_le n
  set A : ℝ := 2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2 with hA_def
  have hM : (0 : ℝ) < (N * D.natAbs : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hA : 0 < A := by positivity
  set S := ∑ i, ‖φ i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine IsBigO.of_bound (S * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt π)⁻¹ * (Kn * A ^ (n : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * A))] with t ht
  have ht1 : 1 ≤ t := le_of_max_le_left ht
  have htA : 2 * A ≤ t := le_of_max_le_right ht
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t / A := by rw [le_div_iff₀ hA]; linarith
  have hθ0 := hK.theta_nonneg (show 0 < t / A by positivity)
  have hKt := hKn (t / A) ht2
  have hb := norm_rsTheta_le hD_fund f φ ht0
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
  calc ‖rsTheta hD_fund f φ t‖
      ≤ S * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
          kernelTheta (rsKernel hD_fund f) (t / A) := hb
    _ ≤ S * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt π)⁻¹ * (Kn * (t / A) ^ (-(n : ℝ))) := by gcongr
    _ = S * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt π)⁻¹ * (Kn * A ^ (n : ℝ)) * t ^ (-(n : ℝ)) := by
        rw [hpow]; ring
    _ ≤ S * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt π)⁻¹ * (Kn * A ^ (n : ℝ)) * t ^ r := by gcongr

theorem locallyIntegrableOn_rsTheta {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) :
    LocallyIntegrableOn (rsTheta hD_fund f φ) (Ioi 0) := by
  have hK := isKernel_rsKernel hD_fund f
  have hM : (0 : ℝ) < (N * D.natAbs : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK0 hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  obtain ⟨a, haK, ha⟩ := hKc.exists_isLeast hne
  have ha0 : 0 < a := hK0 haK
  set A : ℝ := 2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2
  have hA : 0 < A := by positivity
  refine Measure.integrableOn_of_bounded
    (M := (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * a))⁻¹ *
      kernelTheta (rsKernel hD_fund f) (a / A))
    hKc.measure_lt_top.ne (measurable_rsTheta hD_fund f φ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hKc.measurableSet).mpr (Eventually.of_forall fun t ht ↦ ?_)
  have hat : a ≤ t := ha ht
  have ht0 : 0 < t := ha0.trans_le hat
  refine (norm_rsTheta_le hD_fund f φ ht0).trans ?_
  gcongr
  · exact hK.theta_nonneg (by positivity)
  · exact hK.theta_anti (by positivity) (div_le_div_of_nonneg_right hat hA.le)

/-- **The strong functional-equation pair** `(rsTheta φ, rsTheta φ')`: weight `2`, root number
`M⁻¹`, zero constant terms. -/
noncomputable def rsFEPair {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) : WeakFEPair ℂ where
  f := rsTheta hD_fund f φ
  g := rsTheta hD_fund f (symplFT φ)
  k := 2
  ε := ((N * D.natAbs : ℕ) : ℂ)⁻¹
  f₀ := 0
  g₀ := 0
  hf_int := locallyIntegrableOn_rsTheta hD_fund f φ
  hg_int := locallyIntegrableOn_rsTheta hD_fund f (symplFT φ)
  hk := two_pos
  hε := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _))
  h_feq := fun _ hx ↦ rsTheta_inv hD_fund f φ hx
  hf_top := fun e ↦ by simpa only [sub_zero] using isBigO_rsTheta hD_fund f φ e
  hg_top := fun e ↦ by simpa only [sub_zero] using isBigO_rsTheta hD_fund f (symplFT φ) e

theorem isStrong_rsFEPair {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) :
    IsStrongFEPair (rsFEPair hD_fund f φ) :=
  ⟨rfl, rfl⟩

/-- **The entire completed Rankin–Selberg integral** `Λ_{f, D}(φ, s)`. -/
noncomputable def rsLambda {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (s : ℂ) : ℂ :=
  (rsFEPair hD_fund f φ).Λ s

/-- `rsLambda` is entire on `ℂ`. -/
theorem differentiable_rsLambda {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) :
    Differentiable ℂ (rsLambda hD_fund f φ) :=
  (isStrong_rsFEPair hD_fund f φ).differentiable_Λ

/-! ### Global Fubini for ALL `s ∈ ℂ` (via Mellin split at `t = 1`) -/

/-- For any strong `WeakFEPair`, `P.Λ s` equals the sum of two `Ioi 1` integrals (valid for ALL
`s ∈ ℂ`!). -/
private theorem strongFEPair_Lambda_eq_split {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (s : ℂ) :
    P.Λ s = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • P.f t) +
      P.ε * (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((P.k : ℂ) - s - 1) • P.g t) := by
  have hm := (hP.hasMellin s).1
  rw [hP.Λ_eq, mellin, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hm.mono_set Ioc_subset_Ioi_self) (hm.mono_set (Ioi_subset_Ioi zero_le_one)),
    add_comm]
  congr 1
  -- Substitute `t = x⁻¹` (`x ∈ Ioi 1`) on `Ioc 0 1 =ᵐ Ioo 0 1`
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have himg : (fun x : ℝ ↦ x⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩
    · rintro ⟨ht0, ht1⟩
      exact ⟨t⁻¹, one_lt_inv₀ ht0 |>.mpr ht1, inv_inv t⟩
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    fun x hx ↦ (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x⁻¹) (Ioi (1 : ℝ)) := fun _ _ _ _ h ↦ inv_injective h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  rw [abs_neg, abs_of_pos (by positivity : 0 < (x ^ 2)⁻¹), Complex.real_smul, smul_eq_mul,
    smul_eq_mul, show P.f x⁻¹ = P.f (1 / x) by rw [one_div], P.h_feq x hx0, smul_eq_mul]
  have hcpow : ((x⁻¹ : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (1 - s) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hx0.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg]
    congr 1; ring
  have hk : ((x ^ P.k : ℝ) : ℂ) = (x : ℂ) ^ (P.k : ℂ) := Complex.ofReal_cpow hx0.le P.k
  have hsq : (((x ^ 2)⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ (-2 : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_neg, Complex.cpow_natCast]
  rw [hcpow, hk, hsq]
  have hcomb : (x : ℂ) ^ (-2 : ℂ) * (x : ℂ) ^ (1 - s) * (x : ℂ) ^ (P.k : ℂ) =
      (x : ℂ) ^ ((P.k : ℂ) - s - 1) := by
    rw [← Complex.cpow_add _ _ hxC, ← Complex.cpow_add _ _ hxC]
    congr 1; ring
  calc (x : ℂ) ^ (-2 : ℂ) * ((x : ℂ) ^ (1 - s) * (P.ε * (x : ℂ) ^ (P.k : ℂ) * P.g x))
      = P.ε * ((x : ℂ) ^ (-2 : ℂ) * (x : ℂ) ^ (1 - s) * (x : ℂ) ^ (P.k : ℂ) * P.g x) := by ring
    _ = _ := by rw [hcomb]

private theorem integrableOn_Ioi_one_kernelTheta {K : ℍ → ℝ} (hK : IsKernel K) {A : ℝ} (hA : 0 < A)
    (σ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ * kernelTheta K (t / A)))
      (Ioi 1) := by
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ * kernelTheta K (t / A)))
      (volume.restrict (Ioi 1)) := by
    have h1 : Measurable fun t : ℝ ↦ t ^ (σ - 1) := measurable_id.pow_const _
    have h2 : Measurable fun t : ℝ ↦ (Real.sqrt (π * t))⁻¹ :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv
    have h3 : Measurable fun t : ℝ ↦ kernelTheta K (t / A) := by
      have hm0 : Measurable fun t : ℝ ↦ kernelTheta K t := by
        unfold kernelTheta
        exact ((hK.continuous.measurable.comp measurable_snd).mul
           ((measurable_epsteinTheta_uncurry).sub
            measurable_const)).stronglyMeasurable.integral_prod_right'.measurable
      exact hm0.comp (measurable_id.div_const A)
    exact (h1.mul (h2.mul h3)).aestronglyMeasurable
  set B : ℝ := max 1 (2 * A)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBA : 2 * A ≤ B := le_max_right _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  -- Piece 1: bounded on `Ioc 1 B`
  have h1 : IntegrableOn
      (fun t : ℝ ↦ t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ * kernelTheta K (t / A)))
      (Ioc 1 B) := by
    set C₁ : ℝ := max 1 (B ^ (σ - 1)) * (Real.sqrt π)⁻¹ * kernelTheta K (1 / A)
    have hconst : IntegrableOn (fun _ : ℝ ↦ C₁) (Ioc 1 B) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' (hm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have ht1 : 1 ≤ t := ht.1.le
    have htB : t ≤ B := ht.2
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hθ0 := hK.theta_nonneg (div_pos ht0 hA)
    rw [Real.norm_of_nonneg (by positivity)]
    have htp : t ^ (σ - 1) ≤ max 1 (B ^ (σ - 1)) := by
      rcases le_or_gt 0 (σ - 1) with h | h
      · exact (Real.rpow_le_rpow ht0.le htB h).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos ht1 h.le).trans (le_max_left _ _)
    have hsq : (Real.sqrt (π * t))⁻¹ ≤ (Real.sqrt π)⁻¹ := by
      gcongr; nlinarith [Real.pi_pos]
    have hθ : kernelTheta K (t / A) ≤ kernelTheta K (1 / A) :=
      hK.theta_anti (div_pos one_pos hA) (div_le_div_of_nonneg_right ht1 hA.le)
    calc t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ * kernelTheta K (t / A))
        ≤ max 1 (B ^ (σ - 1)) * ((Real.sqrt π)⁻¹ * kernelTheta K (1 / A)) := by gcongr
      _ = C₁ := by ring
  -- Piece 2: rapid decay on `Ioi B` (`t / A ≥ 2`)
  have h2 : IntegrableOn
      (fun t : ℝ ↦ t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ * kernelTheta K (t / A)))
      (Ioi B) := by
    set n : ℕ := Nat.ceil (|σ| + 3)
    obtain ⟨Kn, hKn⟩ := hK.exists_theta_le n
    have hKn0 : 0 ≤ Kn := by
      have h := (hK.theta_nonneg (show (0 : ℝ) < 2 by norm_num)).trans (hKn 2 le_rfl)
      exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by norm_num) _)
    have hdom : IntegrableOn (fun t : ℝ ↦ ((Real.sqrt π)⁻¹ * Kn * A ^ (n : ℝ)) * t ^ (-2 : ℝ))
        (Ioi B) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hB0).const_mul _
    refine hdom.mono' (hm.mono_set (Ioi_subset_Ioi hB1)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have htB : B < t := ht
    have ht1 : 1 ≤ t := hB1.trans htB.le
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have ht2 : 2 ≤ t / A := by rw [le_div_iff₀ hA]; linarith
    have hθ0 := hK.theta_nonneg (div_pos ht0 hA)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : (Real.sqrt (π * t))⁻¹ ≤ (Real.sqrt π)⁻¹ := by
      gcongr; nlinarith [Real.pi_pos]
    have hpow : (t / A) ^ (-(n : ℝ)) = A ^ (n : ℝ) * t ^ (-(n : ℝ)) := by
      rw [Real.div_rpow ht0.le hA.le, Real.rpow_neg hA.le, Real.rpow_neg ht0.le]
      field_simp
    have hexp : t ^ (σ - 1) * t ^ (-(n : ℝ)) ≤ t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht0]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      have hn : |σ| + 3 ≤ (n : ℝ) := Nat.le_ceil _
      have hσ : σ ≤ |σ| := le_abs_self σ
      linarith
    calc t ^ (σ - 1) * ((Real.sqrt (π * t))⁻¹ * kernelTheta K (t / A))
        ≤ t ^ (σ - 1) * ((Real.sqrt π)⁻¹ * (Kn * (t / A) ^ (-(n : ℝ)))) := by
          gcongr; exact hKn (t / A) ht2
      _ = ((Real.sqrt π)⁻¹ * Kn * A ^ (n : ℝ)) * (t ^ (σ - 1) * t ^ (-(n : ℝ))) := by
          rw [hpow]; ring
      _ ≤ ((Real.sqrt π)⁻¹ * Kn * A ^ (n : ℝ)) * t ^ (-2 : ℝ) := by gcongr
  rw [← Ioc_union_Ioi_eq_Ioi hB1]
  exact h1.union h2

/-- Fubini on `Ioi 1 × domainN M`, valid for **ALL `s ∈ ℂ`** and **ALL weights `φ`**. -/
private theorem integral_Ioi_one_rsTheta_eq {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (s : ℂ) :
    (IntegrableOn (fun z : ℍ ↦ pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ *
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • thetaFE (scalePt (N * D.natAbs) z) φ t)
      (domainN (N * D.natAbs))) ∧
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • rsTheta hD_fund f φ t =
      ∫ z in domainN (N * D.natAbs), pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ *
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • thetaFE (scalePt (N * D.natAbs) z) φ t) := by
  set F : ℝ × ℍ → ℂ := fun x ↦ (x.1 : ℂ) ^ (s - 1) • rsThetaIntegrand hD_fund f φ x.1 x.2
  have hM : (0 : ℝ) < (N * D.natAbs : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).smul
      (measurable_rsThetaIntegrand hD_fund f φ)
  have hint : Integrable F
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (domainN (N * D.natAbs)))) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      exact (integrableOn_rsThetaIntegrand hD_fund f φ (zero_lt_one.trans ht)).smul
        ((t : ℂ) ^ (s - 1))
    · have hb := (integrableOn_Ioi_one_kernelTheta (isKernel_rsKernel hD_fund f)
        (show 0 < 2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2 by positivity) s.re).const_mul
          ((∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ))
      refine hb.mono' (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      have hnorm : ∀ z, ‖F (t, z)‖ = t ^ (s.re - 1) * ‖rsThetaIntegrand hD_fund f φ t z‖ := by
        intro z
        simp only [F, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
          Complex.one_re]
      rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
      simp only [hnorm]
      rw [integral_const_mul]
      have hle : ∫ z in domainN (N * D.natAbs), ‖rsThetaIntegrand hD_fund f φ t z‖ ≤
          (∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
            kernelTheta (rsKernel hD_fund f) (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2)) := by
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
          ((isKernel_rsKernel hD_fund f).theta_nonneg (by positivity))),
          ofReal_integral_eq_lintegral_ofReal (integrableOn_rsThetaIntegrand hD_fund f φ ht0).norm
            (ae_of_all _ fun z ↦ norm_nonneg _)]
        simp only [ofReal_norm]
        exact lintegral_rsThetaIntegrand_le hD_fund f φ ht0
      calc t ^ (s.re - 1) * ∫ z in domainN (N * D.natAbs), ‖rsThetaIntegrand hD_fund f φ t z‖
          ≤ t ^ (s.re - 1) * ((∑ i, ‖φ i‖) * ((N * D.natAbs : ℕ) : ℝ) * (Real.sqrt (π * t))⁻¹ *
              kernelTheta (rsKernel hD_fund f) (t / (2 * ((N * D.natAbs : ℕ) : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0.le _)
        _ = _ := by ring
  have hinner (z : ℍ) :
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • rsThetaIntegrand hD_fund f φ t z =
      pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ *
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • thetaFE (scalePt (N * D.natAbs) z) φ t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [rsThetaIntegrand, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · have hright := hint.integral_prod_right
    exact hright.congr (ae_of_all _ fun z ↦ hinner z)
  · have hswap := integral_integral_swap (f := fun (t : ℝ) (z : ℍ) ↦ F (t, z)) hint
    calc ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • rsTheta hD_fund f φ t
        = ∫ t in Ioi (1 : ℝ), ∫ z in domainN (N * D.natAbs), F (t, z) := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          simp only [rsTheta, F]
          exact (integral_smul _ _).symm
      _ = ∫ z in domainN (N * D.natAbs), ∫ t in Ioi (1 : ℝ), F (t, z) := hswap
      _ = _ := integral_congr_ae (ae_of_all _ fun z ↦ hinner z)

/-- **Global Fubini for ALL `s ∈ ℂ` (including `s = 1`!)**:
`rsLambda hD_fund f φ s = ∫_{D_M} Θ_K(z) f̄(z) y Λ_φ(M z, s) dμ`. -/
theorem rsLambda_eq_integral {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (φ : ZMod (N * D.natAbs) × ZMod (N * D.natAbs) → ℂ) (s : ℂ) :
    rsLambda hD_fund f φ s =
      ∫ z in domainN (N * D.natAbs), pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ *
        completedTwist (scalePt (N * D.natAbs) z) φ s := by
  have h1 := integral_Ioi_one_rsTheta_eq hD_fund f φ s
  have h2 := integral_Ioi_one_rsTheta_eq hD_fund f (symplFT φ) (2 - s)
  rw [rsLambda, strongFEPair_Lambda_eq_split (isStrong_rsFEPair hD_fund f φ) s]
  change (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • rsTheta hD_fund f φ t) +
      (((N * D.natAbs : ℕ) : ℂ)⁻¹ * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (((2 : ℝ) : ℂ) - s - 1) •
        rsTheta hD_fund f (symplFT φ) t) = _
  rw [show (((2 : ℝ) : ℂ) - s - 1) = (2 - s) - 1 by norm_num]
  rw [h1.2, h2.2, ← integral_const_mul, ← integral_add h1.1 (h2.1.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [completedTwist,
    strongFEPair_Lambda_eq_split (isStrong_twistFEPair (scalePt (N * D.natAbs) z) φ) s]
  change _ = pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ *
    ((∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) • thetaFE (scalePt (N * D.natAbs) z) φ t) +
      ((N * D.natAbs : ℕ) : ℂ)⁻¹ * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (((2 : ℝ) : ℂ) - s - 1) •
        thetaFE (scalePt (N * D.natAbs) z) (symplFT φ) t)
  rw [show (((2 : ℝ) : ℂ) - s - 1) = (2 - s) - 1 by norm_num]
  ring

/-! ### Evaluation of `rsLambda` at `s = 1` -/

/-- **Evaluation of `rsLambda` at `s = 1`**:
`rsLambda hD_fund f φ_η 1 = 4 √|D| M · ⟪f, tr_{M → N}(Θ_K · E₁^{(N, D)})⟫_{Γ₀(N)}`. -/
theorem rsLambda_at_one {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    rsLambda hD_fund f (etaWeightND N hD_fund) 1 =
      (4 * (Real.sqrt D.natAbs : ℂ) * ((N * D.natAbs : ℕ) : ℂ)) *
        peterssonInnerCosetsMF f
          (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKE1Prod N hD_fund)) := by
  rw [rsLambda_eq_integral, peterssonInnerCosetsMF_traceMF_right,
    peterssonInnerCosetsMF_Gamma0_eq_domainN, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [mul_assoc, holomorphic_twistFE_at_one N hD_neg hD_fund z]
  simp only [pairing, UpperHalfPlane.petersson, CuspForm.coe_restrict, coe_thetaKE1Prod, zpow_ofNat,
    Complex.ofReal_pow]
  ring

/-! ### Unfolding for `Re s > 7/2` -/

/-- Conjugated version of `StripPair.integral_strip_mul_conj`, assuming
`(qExpansion 1 g).coeff 0 = 0`
instead of `(qExpansion 1 f).coeff 0 = 0`. -/
private theorem integral_strip_mul_conj_right {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g)
    (hb0 : (qExpansion 1 g).coeff 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (hint : IntegrableOn (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ (s + 1))) strip)
    (hsum : Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n)‖ *
      ((1 / (4 * π * n)) ^ s.re * Real.Gamma s.re)) :
    ∫ z in strip, f z * conj (g z) * ((z.im : ℂ) ^ (s + 1)) =
      ∑' n : ℕ, (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) *
        ((1 / (4 * π * n : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
  have hsc : 0 < (conj s).re := by simpa using hs
  have hconj_integrand : ∀ z : ℍ,
      conj (g z * conj (f z) * ((z.im : ℂ) ^ (conj s + 1))) =
        f z * conj (g z) * ((z.im : ℂ) ^ (s + 1)) := by
    intro z
    have harg : (z.im : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg z.im_pos.le]; exact Real.pi_pos.ne
    have hpow : conj ((z.im : ℂ) ^ (conj s + 1)) = (z.im : ℂ) ^ (s + 1) := by
      have h := Complex.conj_cpow (z.im : ℂ) (s + 1) harg
      simp only [Complex.conj_ofReal, map_add, map_one] at h
      exact h.symm
    rw [map_mul, map_mul, Complex.conj_conj, hpow]
    ring
  have hint' : IntegrableOn (fun z : ℍ ↦ g z * conj (f z) * ((z.im : ℂ) ^ (conj s + 1))) strip := by
    have hhint : IntegrableOn (fun z : ℍ ↦ conj (f z * conj (g z) * ((z.im : ℂ) ^ (s + 1))))
        strip :=
      ⟨Complex.continuous_conj.comp_aestronglyMeasurable hint.1, by
        simpa [HasFiniteIntegral] using hint.2⟩
    refine hhint.congr (ae_of_all _ fun z ↦ ?_)
    have := congrArg conj (hconj_integrand z)
    simpa [Complex.conj_conj] using this.symm
  have hsum' : Summable fun n : ℕ ↦ ‖(qExpansion 1 g).coeff n * conj ((qExpansion 1 f).coeff n)‖ *
      ((1 / (4 * π * n)) ^ (conj s).re * Real.Gamma (conj s).re) := by
    refine hsum.congr fun n ↦ ?_
    simp only [Complex.conj_re, norm_mul, Complex.norm_conj]
    ring
  have hmain := StripPair.integral_strip_mul_conj hg hf hb0 hsc hint' hsum'
  have hres := congrArg conj hmain
  rw [← integral_conj] at hres
  have htsum_conj : conj (∑' n : ℕ, (qExpansion 1 g).coeff n * conj ((qExpansion 1 f).coeff n) *
      ((1 / (4 * π * n : ℝ) : ℂ) ^ (conj s) * Complex.Gamma (conj s))) =
      ∑' n : ℕ, (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) *
        ((1 / (4 * π * n : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
    have hS_term : Summable fun n : ℕ ↦
        (qExpansion 1 g).coeff n * conj ((qExpansion 1 f).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (conj s) * Complex.Gamma (conj s)) := by
      have hG : 0 ≤ ‖Complex.Gamma (conj s)‖ := norm_nonneg _
      have hGpos : 0 < Real.Gamma (conj s).re := Real.Gamma_pos_of_pos hsc
      refine Summable.of_norm_bounded (hsum'.mul_left (‖Complex.Gamma (conj s)‖ /
        Real.Gamma (conj s).re)) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hb0]
      have hpos : 0 < 1 / (4 * π * (n : ℝ)) := by positivity
      have hcast : (1 / ((4 * π * (n : ℝ) : ℝ) : ℂ)) = ((1 / (4 * π * (n : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [norm_mul, norm_mul, norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have : ‖Complex.Gamma (conj s)‖ / Real.Gamma (conj s).re *
          (‖(qExpansion 1 g).coeff n * conj ((qExpansion 1 f).coeff n)‖ *
            ((1 / (4 * π * ↑n)) ^ (conj s).re * Real.Gamma (conj s).re)) =
          ‖(qExpansion 1 g).coeff n * conj ((qExpansion 1 f).coeff n)‖ *
            ((1 / (4 * π * ↑n)) ^ (conj s).re * ‖Complex.Gamma (conj s)‖) := by
        field_simp
      rw [norm_mul] at this
      exact le_of_eq this.symm
    have hconj_sum := hS_term.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    change (starRingEnd ℂ).toAddMonoidHom _ = _
    rw [← hconj_sum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hb0]
    have hpos : 0 < 1 / (4 * π * (n : ℝ)) := by positivity
    have harg : ((1 / (4 * π * n : ℝ) : ℝ) : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_pos.ne
    have hpow : conj (((1 / (4 * π * n : ℝ) : ℝ) : ℂ) ^ conj s) =
        ((1 / (4 * π * n : ℝ) : ℝ) : ℂ) ^ s := by
      have h := Complex.conj_cpow ((1 / (4 * π * n : ℝ) : ℝ) : ℂ) s harg
      simp only [Complex.conj_ofReal] at h
      exact h.symm
    have hcast : (1 / ((4 * π * (n : ℝ) : ℝ) : ℂ)) = ((1 / (4 * π * (n : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    change conj ((qExpansion 1 g).coeff n * conj ((qExpansion 1 f).coeff n) *
      ((1 / ((4 * π * (n : ℝ) : ℝ) : ℂ)) ^ conj s * Complex.Gamma (conj s))) = _
    simp only [map_mul, Complex.conj_conj, Complex.Gamma_conj, hcast]
    rw [hpow]
    ring
  rw [htsum_conj] at hres
  rw [← hres]
  exact setIntegral_congr_fun measurableSet_strip fun z _ ↦ (hconj_integrand z).symm

/-- Shimura unfolding at `Γ₀(M)` with `a_0(g) = 0`
(mirroring `ShimuraUnfold.integral_shimura_eq`). -/
private theorem integral_shimura_eq_right {M : ℕ} [NeZero M] {k : ℕ} {χ ψ : (ZMod M)ˣ →* ℂˣ}
    {f g : ℍ → ℂ} (hfχ : f ∈ functionCharSpace k χ) (hgψ : g ∈ functionCharSpace (k + 1 : ℕ) ψ)
    (hf : IsQSeries f) (hg : IsQSeries g) (hb0 : (qExpansion 1 g).coeff 0 = 0)
    (η₀ : DirichletCharacter ℂ M) (hη : ∀ u : (ZMod M)ˣ, η₀ (u : ZMod M) = χ u * conj (ψ u : ℂ))
    {s : ℂ} (hs : 3 / 2 < s.re)
    (hfin : ∫⁻ z in strip, ‖shimuraG k f g s z‖ₑ ≠ ⊤)
    (hsum : Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n)‖ *
      ((1 / (4 * π * n)) ^ (s + k - 1).re * Real.Gamma (s + k - 1).re)) :
    ∫ z in domainN M, pairing k f g z * ((z.im : ℂ))⁻¹ * ∑' v, shimuraTerm z η₀ s v =
      2 * LSeries (fun m ↦ η₀ m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + k - 1) * Complex.Gamma (s + k - 1)) := by
  have hG := shimuraG_vadd (k := k) hf hg s
  have hpt : ∀ z : ℍ, pairing k f g z * ((z.im : ℂ))⁻¹ * ∑' v, shimuraTerm z η₀ s v =
      2 * LSeries (fun m ↦ η₀ m) (2 * s - 1) *
        ∑' p : Gamma0bar M ⧸ GammaInf.subgroupOf (Gamma0bar M),
          shimuraG k f g s (((p.out : Gamma0bar M))⁻¹ • z) := by
    intro z
    have hsv : Summable fun v : CosetPairs.PairsN M ↦
        shimuraG k f g s (pairLift v.1 • z) := by
      have h := ((summable_shimuraTerm z η₀ s hs).comp_injective
        (i := fun v : CosetPairs.PairsN M ↦ (v.1 : Fin 2 → ℤ))
        (Subtype.val_injective.comp Subtype.val_injective)).mul_left
        (pairing k f g z * ((z.im : ℂ))⁻¹)
      refine h.congr fun v ↦ ?_
      simp only [Function.comp_apply]
      rw [pairing_mul_shimuraTerm hfχ hgψ η₀ hη s v z, shimuraG]
    rw [tsum_shimuraTerm_eq z η₀ s hs, mul_left_comm, ← tsum_mul_left,
      show (∑' v : CosetPairs.PairsN M,
          pairing k f g z * ((z.im : ℂ))⁻¹ * shimuraTerm z η₀ s (v.1 : Fin 2 → ℤ))
        = ∑' v : CosetPairs.PairsN M, shimuraG k f g s (pairLift v.1 • z) from
          tsum_congr fun v ↦ by rw [pairing_mul_shimuraTerm hfχ hgψ η₀ hη s v z, shimuraG],
      ← CosetPairs.tsum_coset_eq_half_pairs_complex hG z hsv]
    ring
  rw [setIntegral_congr_fun (measurableSet_domainN_M M) fun z _ ↦ hpt z, integral_const_mul,
    ← integral_strip_eq_Gamma0_tsum M (measurable_shimuraG hf hg s) hG hfin]
  have hint : IntegrableOn (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1)))
      strip := by
    have hm : Measurable fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1)) := by
      rw [show (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1))) =
        shimuraG k f g s from funext fun w ↦ (shimuraG_eq f g s w).symm]
      exact measurable_shimuraG hf hg s
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp only [← shimuraG_eq]
    exact hfin.lt_top
  rw [show (fun z ↦ shimuraG k f g s z) = fun z : ℍ ↦
      f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1)) from funext (shimuraG_eq f g s),
    integral_strip_mul_conj_right hf hg hb0 (by simp; linarith) hint hsum]

private theorem norm_rK_le {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (n : ℕ) : ‖rK hD_fund n‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rK_zero]
  rw [rK]
  calc ‖∑ d ∈ n.divisors, chiD hD_fund d‖
      ≤ ∑ d ∈ n.divisors, ‖chiD hD_fund d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ DirichletCharacter.norm_le_one _ _
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (show n.divisors ⊆ Finset.Icc 1 n from fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩)).trans
        (by simp)

private theorem norm_thetaK_le {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (z : ℍ) :
    ‖thetaK hD_fund z‖ ≤
      ‖(qExpansion 1 (thetaK hD_fund)).coeff 0‖ + (1 - Real.exp (-2 * π * z.im))⁻¹ ^ 2 := by
  have hsum := ModularForm.hasSum_qExpansion (f := thetaK hD_fund) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map D.natAbs) z
  have hr_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hr_lt : Real.exp (-2 * π * z.im) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
  have hqnorm : ‖Function.Periodic.qParam 1 (z : ℂ)‖ = Real.exp (-2 * π * z.im) := by
    rw [Function.Periodic.qParam, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * π * z.im) ^ n)
      (1 / (1 - Real.exp (-2 * π * z.im)) ^ 2) := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one 1
      (r := Real.exp (-2 * π * z.im)) (by rwa [Real.norm_of_nonneg hr_pos.le])
    simpa [Nat.choose_one_right] using h
  have hbound : ∀ n : ℕ, ‖(qExpansion 1 (thetaK hD_fund)).coeff n *
        Function.Periodic.qParam 1 (z : ℂ) ^ n‖ ≤
      (if n = 0 then ‖(qExpansion 1 (thetaK hD_fund)).coeff 0‖ else 0) +
        ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * π * z.im) ^ n := by
    intro n
    rw [norm_mul, norm_pow, hqnorm]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, zero_add]
      rw [qExpansion_thetaK_coeff hD_neg hD_fund hn]
      have h1 : ‖rK hD_fund n‖ ≤ ((n + 1 : ℕ) : ℝ) :=
        (norm_rK_le hD_fund n).trans (by exact_mod_cast Nat.le_succ n)
      gcongr
  have hdom := (hasSum_ite_eq 0 ‖(qExpansion 1 (thetaK hD_fund)).coeff 0‖).add hgeom
  have hS_norm : Summable fun n : ℕ ↦ ‖(qExpansion 1 (thetaK hD_fund)).coeff n *
      Function.Periodic.qParam 1 (z : ℂ) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hdom.summable
  rw [← hsum.tsum_eq]
  calc ‖∑' n : ℕ, (qExpansion 1 (thetaK hD_fund)).coeff n *
          Function.Periodic.qParam 1 (z : ℂ) ^ n‖
      ≤ ∑' n : ℕ, ‖(qExpansion 1 (thetaK hD_fund)).coeff n *
          Function.Periodic.qParam 1 (z : ℂ) ^ n‖ := norm_tsum_le_tsum_norm hS_norm
    _ ≤ ∑' n : ℕ, ((if n = 0 then ‖(qExpansion 1 (thetaK hD_fund)).coeff 0‖ else 0) +
          ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * π * z.im) ^ n) :=
        hS_norm.tsum_le_tsum hbound hdom.summable
    _ = ‖(qExpansion 1 (thetaK hD_fund)).coeff 0‖ + 1 / (1 - Real.exp (-2 * π * z.im)) ^ 2 :=
        hdom.tsum_eq
    _ = _ := by rw [one_div, inv_pow]

private theorem lintegral_shimuraG_thetaK_f_ne_top {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {s : ℂ} (hs : 7 / 2 < s.re) :
    ∫⁻ z in strip, ‖shimuraG 1 (thetaK hD_fund) f s z‖ₑ ≠ ⊤ := by
  have hΘq : IsQSeries ⇑(thetaK hD_fund) :=
    ⟨SlashInvariantFormClass.periodic_comp_ofComplex (thetaK hD_fund)
      (TauCeti.one_mem_strictPeriods_Gamma1_map D.natAbs),
      ModularFormClass.holo (thetaK hD_fund), ModularFormClass.bdd_at_infty (thetaK hD_fund)⟩
  have hfq : IsQSeries ⇑f :=
    ShimuraInputs.isQSeries_cuspForm (TauCeti.one_mem_strictPeriods_Gamma0_map N) f
  -- Bound `f` globally by `Cf * y⁻¹` via Petersson boundedness
  obtain ⟨Cf_sq, hCf_sq⟩ := CuspFormClass.petersson_bounded_left 2 ((Gamma0 N).map (mapGL ℝ)) f f
  have hCf_sq0 : 0 ≤ Cf_sq := by
    have := hCf_sq UpperHalfPlane.I
    exact (norm_nonneg _).trans this
  set Cf : ℝ := Real.sqrt Cf_sq
  have hf_glob : ∀ z : ℍ, ‖f z‖ ≤ Cf * z.im⁻¹ := by
    intro z
    have h := hCf_sq z
    simp only [UpperHalfPlane.petersson, zpow_ofNat, norm_mul, Complex.norm_conj,
      Complex.norm_real, norm_pow, Real.norm_of_nonneg z.im_pos.le] at h
    have hsq : (‖f z‖ * z.im) ^ 2 ≤ Cf_sq := by nlinarith
    have h1 : ‖f z‖ * z.im ≤ Cf := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    rwa [← le_div_iff₀ z.im_pos, div_eq_mul_inv] at h1
  -- Bound `f` exponentially for `y ≥ 1` via `q`-expansion
  have hf_coeff : (fun n : ℕ ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
    have h := ShimuraInputs.coeff_isBigO (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f
    simpa [Real.rpow_one] using h
  obtain ⟨Bf, hBf_pos, hBf⟩ : ∃ Bf : ℝ, 0 < Bf ∧ ∀ n : ℕ, ‖(qExpansion 1 f).coeff n‖ ≤ Bf * n := by
    rw [isBigO_iff] at hf_coeff
    obtain ⟨C, hC⟩ := hf_coeff
    rw [eventually_atTop] at hC
    obtain ⟨N₀, hN₀⟩ := hC
    set B := max (max C 1) (∑ n ∈ Finset.range (N₀ + 1), ‖(qExpansion 1 f).coeff n‖)
    refine ⟨B, lt_of_lt_of_le zero_lt_one ((le_max_right C 1).trans (le_max_left _ _)), fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ShimuraInputs.qExpansion_coeff_zero_cuspForm
        (TauCeti.one_mem_strictPeriods_Gamma0_map N) f]
      simp
    by_cases hge : N₀ ≤ n
    · have h := hN₀ n hge
      rw [Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
      calc ‖(qExpansion 1 f).coeff n‖ ≤ C * n := h
        _ ≤ B * n := by
          gcongr; exact (le_max_left C 1).trans (le_max_left _ _)
    · have hlt : n < N₀ + 1 := by omega
      have h1 : ‖(qExpansion 1 f).coeff n‖ ≤ B :=
        (Finset.single_le_sum (f := fun k ↦ ‖(qExpansion 1 f).coeff k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      calc ‖(qExpansion 1 f).coeff n‖ ≤ B * 1 := by linarith
        _ ≤ B * n := by gcongr
  have hf_top : ∀ z : ℍ, 1 ≤ z.im →
      ‖f z‖ ≤ (Bf * (1 - Real.exp (-2 * π))⁻¹ ^ 2) * Real.exp (-2 * π * z.im) := by
    intro z hz1
    have hsum := ModularForm.hasSum_qExpansion (f := f) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N) z
    have hqnorm : ‖Function.Periodic.qParam 1 (z : ℂ)‖ = Real.exp (-2 * π * z.im) := by
      rw [Function.Periodic.qParam, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    have hr1 : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * π) ^ n)
        (1 / (1 - Real.exp (-2 * π)) ^ 2) := by
      have h := hasSum_choose_mul_geometric_of_norm_lt_one 1
        (r := Real.exp (-2 * π)) (by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
      simpa [Nat.choose_one_right] using h
    have hbound : ∀ n : ℕ, ‖(qExpansion 1 f).coeff n *
          Function.Periodic.qParam 1 (z : ℂ) ^ n‖ ≤
        (Bf * Real.exp (-2 * π * z.im)) *
          (if n = 0 then 0 else ((n : ℕ) : ℝ) * Real.exp (-2 * π) ^ (n - 1)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [ShimuraInputs.qExpansion_coeff_zero_cuspForm
          (TauCeti.one_mem_strictPeriods_Gamma0_map N) f]
        simp
      simp only [hn, ↓reduceIte, norm_mul, norm_pow, hqnorm]
      have hpow : Real.exp (-2 * π * z.im) ^ n =
          Real.exp (-2 * π * z.im) * Real.exp (-2 * π * z.im) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
      have hle_r : Real.exp (-2 * π * z.im) ≤ Real.exp (-2 * π) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      rw [hpow]
      calc ‖(qExpansion 1 f).coeff n‖ *
          (Real.exp (-2 * π * z.im) * Real.exp (-2 * π * z.im) ^ (n - 1))
          ≤ (Bf * n) * (Real.exp (-2 * π * z.im) * Real.exp (-2 * π) ^ (n - 1)) := by
            gcongr; exact hBf n
        _ = _ := by ring
    have hdom_raw : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (n : ℝ) * Real.exp (-2 * π) ^ (n - 1)) (1 / (1 - Real.exp (-2 * π)) ^ 2) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa using hgeom
    have hdom := hdom_raw.mul_left (Bf * Real.exp (-2 * π * z.im))
    have hS_norm : Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n *
        Function.Periodic.qParam 1 (z : ℂ) ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hdom.summable
    rw [← hsum.tsum_eq]
    calc ‖∑' n : ℕ, (qExpansion 1 f).coeff n * Function.Periodic.qParam 1 (z : ℂ) ^ n‖
        ≤ ∑' n : ℕ, ‖(qExpansion 1 f).coeff n * Function.Periodic.qParam 1 (z : ℂ) ^ n‖ :=
          norm_tsum_le_tsum_norm hS_norm
      _ ≤ ∑' n : ℕ, (Bf * Real.exp (-2 * π * z.im)) *
            (if n = 0 then 0 else ((n : ℕ) : ℝ) * Real.exp (-2 * π) ^ (n - 1)) :=
          hS_norm.tsum_le_tsum hbound hdom.summable
      _ = Bf * Real.exp (-2 * π * z.im) * (1 / (1 - Real.exp (-2 * π)) ^ 2) := hdom.tsum_eq
      _ = _ := by rw [one_div, inv_pow]; ring
  -- Bound `‖shimuraG‖ / y²` by an integrable function of `y` alone!
  set A₀ : ℝ := ‖(qExpansion 1 (thetaK hD_fund)).coeff 0‖
  set C_low : ℝ := (A₀ + Real.exp (4 * π) / (4 * π ^ 2)) * Cf
  set C_hi : ℝ := (A₀ + (1 - Real.exp (-2 * π))⁻¹ ^ 2) * (Bf * (1 - Real.exp (-2 * π))⁻¹ ^ 2)
  let Bfun : ℝ → ℝ := fun y ↦
    if y ≤ 1 then C_low * y ^ (s.re - 4) else C_hi * (y ^ (s.re - 1) * Real.exp (-2 * π * y))
  have hB_int : IntegrableOn Bfun (Ioi 0) := by
    have h1 : IntegrableOn Bfun (Ioc 0 1) := by
      have hi : IntegrableOn (fun y : ℝ ↦ C_low * y ^ (s.re - 4)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < s.re - 4)).1.const_mul _
      exact hi.congr_fun (fun y hy ↦ by simp only [Bfun, hy.2, ↓reduceIte]) measurableSet_Ioc
    have h2 : IntegrableOn Bfun (Ioi 1) := by
      have hi : IntegrableOn (fun y : ℝ ↦ y ^ (s.re - 1) * Real.exp (-(2 * π * y))) (Ioi 0) := by
        have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := 2 * π)
          (by linarith) one_pos (by positivity)
        exact IntegrableOn.congr_fun h (fun y _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi
      have hi' := (hi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C_hi
      refine IntegrableOn.congr_fun hi' (fun y hy ↦ ?_) measurableSet_Ioi
      have hy1 : ¬ (y ≤ 1) := not_le.mpr hy
      simp only [Bfun, hy1, ↓reduceIte]
      congr 2; ring_nf
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have hB_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ Bfun y := by
    intro y hy
    simp only [Bfun]
    split_ifs <;> positivity
  have hpt_le : ∀ z : ℍ, (z.im ^ 2)⁻¹ * ‖shimuraG 1 (thetaK hD_fund) f s z‖ ≤ Bfun z.im := by
    intro z
    have hy : 0 < z.im := z.im_pos
    have hsh : ‖shimuraG 1 (thetaK hD_fund) f s z‖ =
        ‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ (s.re + 1) := by
      rw [shimuraG_eq, norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [Nat.cast_one, add_sub_cancel_right, Complex.add_re, Complex.one_re]
    rw [hsh]
    simp only [Bfun]
    split_ifs with hy1
    · -- `0 < z.im ≤ 1`
      have hexp_le : (1 - Real.exp (-2 * π * z.im))⁻¹ ^ 2 ≤
          (Real.exp (4 * π) / (4 * π ^ 2)) * (z.im ^ 2)⁻¹ := by
        have hu : 0 < 2 * π * z.im := by positivity
        have h1 : 2 * π * z.im / Real.exp (2 * π) ≤ 1 - Real.exp (-2 * π * z.im) := by
          have ha : 1 + 2 * π * z.im ≤ Real.exp (2 * π * z.im) := by
            linarith [Real.add_one_le_exp (2 * π * z.im)]
          have hb : Real.exp (2 * π * z.im) ≤ Real.exp (2 * π) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          have hc : 1 - Real.exp (-2 * π * z.im) =
              (Real.exp (2 * π * z.im) - 1) / Real.exp (2 * π * z.im) := by
            rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg]
            have hne : Real.exp (2 * π * z.im) ≠ 0 := (Real.exp_pos _).ne'
            field_simp
          rw [hc]
          calc 2 * π * z.im / Real.exp (2 * π)
              ≤ (Real.exp (2 * π * z.im) - 1) / Real.exp (2 * π) := by gcongr; linarith
            _ ≤ (Real.exp (2 * π * z.im) - 1) / Real.exp (2 * π * z.im) := by
                gcongr; linarith
        have hinv : (1 - Real.exp (-2 * π * z.im))⁻¹ ≤ Real.exp (2 * π) / (2 * π * z.im) := by
          rw [← inv_div]
          exact inv_anti₀ (by positivity) h1
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (by
          have := Real.exp_lt_one_iff.mpr
            (show -2 * π * z.im < 0 by nlinarith [Real.pi_pos]); linarith))
          hinv 2
        refine hsq.trans (le_of_eq ?_)
        rw [div_pow, ← Real.exp_natCast_mul]
        push_cast
        have h4 : (2 : ℝ) * (2 * π) = 4 * π := by ring
        rw [h4]
        field_simp
        ring
      have hΘ_le : ‖thetaK hD_fund z‖ ≤ (A₀ + Real.exp (4 * π) / (4 * π ^ 2)) * (z.im ^ 2)⁻¹ := by
        have hyinv : (1 : ℝ) ≤ (z.im ^ 2)⁻¹ :=
          (one_le_inv₀ (pow_pos hy 2)).mpr (by nlinarith)
        calc ‖thetaK hD_fund z‖
            ≤ A₀ + (1 - Real.exp (-2 * π * z.im))⁻¹ ^ 2 := norm_thetaK_le hD_neg hD_fund z
          _ ≤ A₀ * (z.im ^ 2)⁻¹ + (Real.exp (4 * π) / (4 * π ^ 2)) * (z.im ^ 2)⁻¹ := by
              have : A₀ ≤ A₀ * (z.im ^ 2)⁻¹ := le_mul_of_one_le_right (norm_nonneg _) hyinv
              linarith
          _ = _ := by ring
      have hpow : (z.im ^ 2)⁻¹ * ((z.im ^ 2)⁻¹ * z.im⁻¹ * z.im ^ (s.re + 1)) =
          z.im ^ (s.re - 4) := by
        have h1 : (z.im ^ 2)⁻¹ * ((z.im ^ 2)⁻¹ * z.im⁻¹) = z.im ^ (-5 : ℝ) := by
          rw [← Real.rpow_natCast z.im 2, ← Real.rpow_neg hy.le, ← Real.rpow_neg_one,
            ← Real.rpow_add hy, ← Real.rpow_add hy]
          congr 1; norm_num
        calc (z.im ^ 2)⁻¹ * ((z.im ^ 2)⁻¹ * z.im⁻¹ * z.im ^ (s.re + 1))
            = ((z.im ^ 2)⁻¹ * ((z.im ^ 2)⁻¹ * z.im⁻¹)) * z.im ^ (s.re + 1) := by ring
          _ = z.im ^ (-5 : ℝ) * z.im ^ (s.re + 1) := by rw [h1]
          _ = z.im ^ (s.re - 4) := by rw [← Real.rpow_add hy]; congr 1; ring
      calc (z.im ^ 2)⁻¹ * (‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ (s.re + 1))
          ≤ (z.im ^ 2)⁻¹ * (((A₀ + Real.exp (4 * π) / (4 * π ^ 2)) * (z.im ^ 2)⁻¹) *
              (Cf * z.im⁻¹) * z.im ^ (s.re + 1)) := by
            gcongr; exact hf_glob z
        _ = C_low * ((z.im ^ 2)⁻¹ * ((z.im ^ 2)⁻¹ * z.im⁻¹ * z.im ^ (s.re + 1))) := by
            simp only [C_low]; ring
        _ = _ := by rw [hpow]
    · -- `1 < z.im`
      have hy1' : 1 ≤ z.im := (not_le.mp hy1).le
      have hΘ_le : ‖thetaK hD_fund z‖ ≤ A₀ + (1 - Real.exp (-2 * π))⁻¹ ^ 2 := by
        refine (norm_thetaK_le hD_neg hD_fund z).trans ?_
        have h1 : 1 - Real.exp (-2 * π) ≤ 1 - Real.exp (-2 * π * z.im) := by
          have := Real.exp_le_exp.mpr (show -2 * π * z.im ≤ -2 * π by nlinarith [Real.pi_pos])
          linarith
        have hpos : 0 < 1 - Real.exp (-2 * π) := by
          have := Real.exp_lt_one_iff.mpr (show -2 * π < 0 by linarith [Real.pi_pos])
          linarith
        have hinv : (1 - Real.exp (-2 * π * z.im))⁻¹ ≤ (1 - Real.exp (-2 * π))⁻¹ :=
          inv_anti₀ hpos h1
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans h1)) hinv 2
        linarith
      have hpow : (z.im ^ 2)⁻¹ * z.im ^ (s.re + 1) = z.im ^ (s.re - 1) := by
        rw [← Real.rpow_natCast z.im 2, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
        congr 1; norm_num; ring
      calc (z.im ^ 2)⁻¹ * (‖thetaK hD_fund z‖ * ‖f z‖ * z.im ^ (s.re + 1))
          ≤ (z.im ^ 2)⁻¹ * ((A₀ + (1 - Real.exp (-2 * π))⁻¹ ^ 2) *
              ((Bf * (1 - Real.exp (-2 * π))⁻¹ ^ 2) * Real.exp (-2 * π * z.im)) *
              z.im ^ (s.re + 1)) := by
            gcongr; exact hf_top z hy1'
        _ = C_hi * (((z.im ^ 2)⁻¹ * z.im ^ (s.re + 1)) * Real.exp (-2 * π * z.im)) := by
            simp only [C_hi]; ring
        _ = _ := by rw [hpow]
  -- Convert strip lintegral to plane lintegral and bound by `∫⁻ y in Ioi 0, ofReal (Bfun y)`
  rw [lintegral_upperHalfPlane _ (measurable_shimuraG hΘq hfq s).eNorm measurableSet_strip,
    toC_preimage_strip]
  have hbound_le :
      ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), ENNReal.ofReal ((p.2 ^ 2)⁻¹) *
          ‖shimuraG 1 (thetaK hD_fund) f s (ofComplex (TauTrack.Haberland.toC p))‖ₑ ≤
      ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (Bfun p.2) := by
    refine setLIntegral_mono' (measurableSet_Ico.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hy0 : (0 : ℝ) < p.2 := hp.2
    have hof : ofComplex (TauTrack.Haberland.toC p) = pt p.1 hy0 := by
      apply UpperHalfPlane.ext
      rw [ofComplex_toC hy0, coe_pt]
    rw [hof, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa [im_pt] using hpt_le (pt p.1 hy0))
  refine ne_top_of_le_ne_top ?_ hbound_le
  have hB_meas : Measurable Bfun := by
    refine Measurable.ite measurableSet_Iic ?_ ?_
    · exact measurable_const.mul (measurable_id.pow_const (s.re - 4))
    · exact measurable_const.mul ((measurable_id.pow_const (s.re - 1)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  have hBm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Bfun p.2) :=
    ENNReal.measurable_ofReal.comp (hB_meas.comp measurable_snd)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hBm.aemeasurable]
  dsimp only
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    mul_one, ← ofReal_integral_eq_lintegral_ofReal hB_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hB_nonneg))]
  exact ENNReal.ofReal_ne_top

/-- **Unfolded Dirichlet-series representation** of `rsLambda` for `Re s > 7/2`:
`rsLambda hD_fund f φ_η s = 2 M^{2s} (4π²)^{-s} Γ(s)² L(2s - 1, η) ∑ r_K(n) conj(a_n(f)) n^{-s}`. -/
theorem rsLambda_eq_dirichlet {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {s : ℂ} (hs : 7 / 2 < s.re) :
    rsLambda hD_fund f (etaWeightND N hD_fund) s =
      2 * ((N * D.natAbs : ℕ) : ℂ) ^ (2 * s) * (4 * (π : ℂ) ^ 2) ^ (-s) *
        Complex.Gamma s ^ 2 *
        LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1) *
        LSeries (fun n ↦ rK hD_fund n * conj ((qExpansion 1 f).coeff n)) s := by
  set M := N * D.natAbs
  have hs' : 3 / 2 < s.re := by linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; linarith
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMs0 : (M : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hM0)
  -- Nebentypus and `IsQSeries` hypotheses
  have hΘχ : ⇑(thetaK hD_fund) ∈ functionCharSpace 1 (etaND N hD_fund).toUnitHom := by
    have h := (TauCeti.coe_mem_functionCharSpace_iff 1 (etaND N hD_fund).toUnitHom _).mpr
      (thetaK_restrict_mem_modFormCharSpace N hD_fund)
    simpa [ModularForm.coe_restrict] using h
  have hfψ : ⇑f ∈ functionCharSpace ((1 + 1 : ℕ) : ℤ) (1 : (ZMod M)ˣ →* ℂˣ) := by
    rw [TauCeti.mem_functionCharSpace_iff]
    intro g
    have hgN : (g : SL(2, ℤ)) ∈ Gamma0 N := Gamma0_le_Gamma0_of_dvd (dvd_mul_right N D.natAbs) g.2
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact f.slash_action_eq' _ ⟨(g : SL(2, ℤ)), hgN, rfl⟩
  have hΘq : IsQSeries ⇑(thetaK hD_fund) :=
    ⟨SlashInvariantFormClass.periodic_comp_ofComplex (thetaK hD_fund)
      (TauCeti.one_mem_strictPeriods_Gamma1_map D.natAbs),
      ModularFormClass.holo (thetaK hD_fund), ModularFormClass.bdd_at_infty (thetaK hD_fund)⟩
  have hfq : IsQSeries ⇑f :=
    ShimuraInputs.isQSeries_cuspForm (TauCeti.one_mem_strictPeriods_Gamma0_map N) f
  have hb0 : (qExpansion 1 f).coeff 0 = 0 :=
    ShimuraInputs.qExpansion_coeff_zero_cuspForm (TauCeti.one_mem_strictPeriods_Gamma0_map N) f
  have hη : ∀ u : (ZMod M)ˣ,
      etaND N hD_fund (u : ZMod M) = (etaND N hD_fund).toUnitHom u *
        conj (((1 : (ZMod M)ˣ →* ℂˣ) u : ℂˣ) : ℂ) := by
    intro u; simp
  -- Summability `hsum`
  have hΘ_O : (fun n : ℕ ↦ (qExpansion 1 (thetaK hD_fund)).coeff n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [qExpansion_thetaK_coeff hD_neg hD_fund (by omega), one_mul, Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact norm_rK_le hD_fund n
  have hf_O : (fun n : ℕ ↦ (qExpansion 1 f).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    have h := ShimuraInputs.coeff_isBigO (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f
    simpa [show ((2 : ℤ) : ℝ) / 2 = 1 by norm_num] using h
  have hsum : Summable fun n : ℕ ↦
      ‖(qExpansion 1 (thetaK hD_fund)).coeff n * conj ((qExpansion 1 f).coeff n)‖ *
        ((1 / (4 * π * n)) ^ (s + (1 : ℕ) - 1).re * Real.Gamma (s + (1 : ℕ) - 1).re) := by
    have h := ShimuraInputs.summable_norm_mul_coeff hΘ_O hf_O
      (t := s.re) (by linarith) (Real.Gamma s.re)
    refine h.congr fun n ↦ ?_
    simp only [Nat.cast_one, add_sub_cancel_right, norm_mul, Complex.norm_conj]
  -- Unfold!
  have hunf := integral_shimura_eq_right hΘχ hfψ hΘq hfq hb0 (etaND N hD_fund) hη hs'
    (lintegral_shimuraG_thetaK_f_ne_top hD_neg hD_fund f hs) hsum
  have hstep1 : rsLambda hD_fund f (etaWeightND N hD_fund) s =
      ((M : ℂ) ^ s * (M : ℂ) ^ s * (π : ℂ) ^ (-s) * Complex.Gamma s) *
        ∫ z in domainN M, pairing 1 (thetaK hD_fund) f z * ((z.im : ℂ))⁻¹ *
          ∑' v, shimuraTerm z (etaND N hD_fund) s v := by
    rw [rsLambda_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [completedTwist_eq _ _ hs']
    have hT := ShimuraLink.tsum_shimuraTerm_eq_twistSeries z (etaND N hD_fund) s
    have hT' : twistSeries (scalePt M z) (etaWeightND N hD_fund) s =
        (M : ℂ) ^ s * ∑' v, shimuraTerm z (etaND N hD_fund) s v := by
      rw [hT]; unfold etaWeightND; dsimp only [M]; field_simp
      exact (mul_div_cancel_right₀ _ hMs0).symm
    rw [hT']
    ring
  rw [hstep1, hunf]
  -- Factor `(4π)^{-s} Γ(s)` out of the `n`-sum
  have htsum : ∑' n : ℕ, (qExpansion 1 (thetaK hD_fund)).coeff n *
        conj ((qExpansion 1 f).coeff n) *
        ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + (1 : ℕ) - 1) * Complex.Gamma (s + (1 : ℕ) - 1)) =
      (4 * (π : ℂ)) ^ (-s) * Complex.Gamma s *
        LSeries (fun n ↦ rK hD_fund n * conj ((qExpansion 1 f).coeff n)) s := by
    rw [LSeries, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Nat.cast_one, add_sub_cancel_right]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hb0, LSeries.term]
    rw [qExpansion_thetaK_coeff hD_neg hD_fund hn, LSeries.term_of_ne_zero hn]
    have h4pi : (0 : ℝ) < 4 * π := by positivity
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsplit : (1 / ((4 * π * (n : ℝ) : ℝ) : ℂ)) ^ s =
        (4 * (π : ℂ)) ^ (-s) * ((n : ℂ) ^ s)⁻¹ := by
      have heq : (1 / ((4 * π * (n : ℝ) : ℝ) : ℂ)) = (((4 * π)⁻¹ : ℝ) : ℂ) * ((n : ℝ)⁻¹ : ℂ) := by
        push_cast; field_simp
      have harg1 : ((4 * π : ℝ) : ℂ).arg ≠ π := by
        rw [Complex.arg_ofReal_of_nonneg h4pi.le]; exact Real.pi_pos.ne
      have harg2 : ((n : ℝ) : ℂ).arg ≠ π := by
        rw [Complex.arg_ofReal_of_nonneg hn'.le]; exact Real.pi_pos.ne
      rw [heq, Complex.ofReal_mul_cpow (by positivity),
        Complex.ofReal_inv, Complex.inv_cpow _ _ harg1,
        Complex.inv_cpow _ _ harg2, ← Complex.cpow_neg]
      push_cast; rfl
    rw [hsplit]
    ring
  rw [htsum]
  have hM2s : (M : ℂ) ^ s * (M : ℂ) ^ s = (M : ℂ) ^ (2 * s) := by
    rw [← Complex.cpow_add _ _ hM0, two_mul]
  have hpi : (π : ℂ) ^ (-s) * (4 * (π : ℂ)) ^ (-s) = (4 * (π : ℂ) ^ 2) ^ (-s) := by
    have h := Complex.ofReal_mul_cpow Real.pi_pos.le (4 * (π : ℂ)) (-s)
    rw [← h]
    congr 1; ring
  calc (M : ℂ) ^ s * (M : ℂ) ^ s * (π : ℂ) ^ (-s) * Complex.Gamma s *
        (2 * LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1) *
          ((4 * (π : ℂ)) ^ (-s) * Complex.Gamma s *
            LSeries (fun n ↦ rK hD_fund n * conj ((qExpansion 1 f).coeff n)) s))
      = 2 * ((M : ℂ) ^ s * (M : ℂ) ^ s) * ((π : ℂ) ^ (-s) * (4 * (π : ℂ)) ^ (-s)) *
          Complex.Gamma s ^ 2 * LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1) *
          LSeries (fun n ↦ rK hD_fund n * conj ((qExpansion 1 f).coeff n)) s := by ring
    _ = _ := by rw [hM2s, hpi]

end RankinSelbergContinuation

/-! ## Section 4: Euler product matching, quadratic twist, and central value theorem -/

section EulerProductAndHeadline

/-- A normalized multiplicative Hecke eigenvalue sequence of weight 2 and level `N` (trivial
nebentypus): `a 0 = 0`, `a 1 = 1`, multiplicative on coprime indices, and satisfying the weight-2
Hecke recursion `a(p^{r+2}) = a(p) a(p^{r+1}) - [p ∤ N] p · a(p^r)` at EVERY prime `p` (both
good primes `p ∤ N` and bad primes `p ∣ N` where `a(p^r) = a(p)^r`). -/
structure IsWeightTwoHeckeSeq (N : ℕ) (a : ℕ → ℂ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n
  prime_pow_add_two : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
    a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) -
      (if p ∣ N then 0 else (p : ℂ)) * a (p ^ r)

/-- Any normalized full Hecke eigenform of weight `2`, level `N`, and trivial nebentypus
satisfies `IsWeightTwoHeckeSeq`. -/
theorem isWeightTwoHeckeSeq_of_eigenform {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Eigenform N 2) (h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    (hχ : f.χ = 1) :
    IsWeightTwoHeckeSeq N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) where
  zero := ShimuraInputs.qExpansion_coeff_zero_cuspForm
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) f.toCuspForm
  one := h₁
  mul := fun hm hn hmn ↦ f.qExpansion_coeff_mul h₁ hmn
  prime_pow_add_two := fun p hp r ↦ by
    have hrec := f.qExpansion_coeff_prime_pow_add_two h₁ hp r
    rw [hχ, show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one] at hrec
    have hchar : (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) p =
        if p ∣ N then 0 else 1 := by
      split_ifs with hdvd
      · have hnc : ¬ Nat.Coprime p N := by
          intro hc; exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl hdvd))
        exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p N).mp hnc)
      · have hc : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hdvd
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p N).mpr hc
        rw [← hu, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
        simp
    rw [hchar] at hrec
    simpa [ite_mul, zero_mul, one_mul] using hrec

private theorem isWeightTwoHeckeSeq_prime_pow {N : ℕ} {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    a (p ^ r) = heckeSeq (a p) (if p ∣ N then 0 else (p : ℂ)) r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [ha.one, heckeSeq]
    | 1 => simp [heckeSeq]
    | r + 2 =>
      rw [ha.prime_pow_add_two p hp r, ih (r + 1) (by omega), ih r (by omega), heckeSeq_add_two]

/-- `r_K` is multiplicative on coprime arguments. -/
theorem rK_mul {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {m n : ℕ} (hmn : m.Coprime n) :
    rK hD_fund (m * n) = rK hD_fund m * rK hD_fund n := by
  let χAF : ArithmeticFunction ℂ :=
    ⟨fun k ↦ if k = 0 then 0 else chiD hD_fund k, by simp⟩
  have hχ_mul : χAF.IsMultiplicative := by
    refine ⟨by simp [χAF], fun {a b} _ ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [χAF]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [χAF]
    simp [χAF, mul_ne_zero ha hb, ha, hb, map_mul]
  have hζ_mul : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsMultiplicative := by
    rw [← ArithmeticFunction.natCoe_nat ArithmeticFunction.zeta]
    exact ArithmeticFunction.isMultiplicative_zeta.natCast
  have hprod : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * χAF).IsMultiplicative :=
    hζ_mul.mul hχ_mul
  have heval (k : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * χAF) k =
      rK hD_fund k := by
    rw [ArithmeticFunction.mul_apply, rK, Nat.sum_divisorsAntidiagonal' (f := fun a b ↦
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a * χAF b)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hkd0 : k / d ≠ 0 := by
      have hk0 : k ≠ 0 := by rintro rfl; simp at hd
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, hkd0, χAF, hd0]
  rw [← heval (m * n), hprod.map_mul_of_coprime hmn, heval m, heval n]

private theorem heckeSeq_one_add (c : ℂ) (r : ℕ) :
    heckeSeq (1 + c) c r = ∑ i ∈ Finset.range (r + 1), c ^ i := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [heckeSeq]
    | 1 => simp [heckeSeq, Finset.sum_range_succ]
    | r + 2 =>
      rw [heckeSeq_add_two, ih (r + 1) (by omega), ih r (by omega),
        Finset.sum_range_succ _ (r + 2), add_mul, one_mul, Finset.mul_sum, Finset.mul_sum]
      have hshift : ∑ x ∈ Finset.range (r + 2), c * c ^ x =
          c ^ (r + 2) + ∑ x ∈ Finset.range (r + 1), c * c ^ x := by
        rw [Finset.sum_range_succ, add_comm, ← pow_succ']
      rw [hshift]
      ring

private theorem rK_prime_pow_eq_heckeSeq {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    rK hD_fund (p ^ r) = heckeSeq (1 + chiD hD_fund p) (chiD hD_fund p) r := by
  rw [rK, Nat.sum_divisors_prime_pow hp, heckeSeq_one_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow, map_pow]

private theorem etaND_prime_eq (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {p : ℕ} (hp : p.Prime) :
    etaND N hD_fund p = if p ∣ N then 0 else chiD hD_fund p := by
  split_ifs with hpN
  · have hnc : ¬ Nat.Coprime p (N * D.natAbs) := by
      intro hc
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left hpN _)))
    exact (etaND N hD_fund).map_nonunit (mt (ZMod.isUnit_iff_coprime p _).mp hnc)
  · by_cases hpD : p ∣ D.natAbs
    · have hncD : ¬ Nat.Coprime p D.natAbs := by
        intro hc
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl hpD))
      have hncM : ¬ Nat.Coprime p (N * D.natAbs) := fun hc ↦ hncD hc.coprime_mul_left_right
      rw [(etaND N hD_fund).map_nonunit (mt (ZMod.isUnit_iff_coprime p _).mp hncM),
        (chiD hD_fund).map_nonunit (mt (ZMod.isUnit_iff_coprime p _).mp hncD)]
    · have hcN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
      have hcD : Nat.Coprime p D.natAbs := hp.coprime_iff_not_dvd.mpr hpD
      have hisCop : IsCoprime (p : ℤ) ((N * D.natAbs : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hcN.mul_right hcD)
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (chiD hD_fund)
        (dvd_mul_left D.natAbs N) hisCop
      simpa [etaND] using h

/-- Evaluating `LocalRankin.rankin_local` for `(s, P, 1 + c, c)` at a convergent point `x`:
`(1 - s x + P x²)(1 - c s x + c² P x²) · ∑ a_r b_r x^r = 1 - P c x²`. -/
private theorem satake_factor_mul_tsum (s P c x : ℂ)
    (hS : Summable fun r : ℕ ↦ (heckeSeq s P r * heckeSeq (1 + c) c r) * x ^ r) :
    (1 - s * x + P * x ^ 2) * (1 - c * s * x + c ^ 2 * P * x ^ 2) *
        (∑' r : ℕ, (heckeSeq s P r * heckeSeq (1 + c) c r) * x ^ r) =
      1 - P * c * x ^ 2 := by
  have hP := rankin_local s P (1 + c) c
  let coeff : ℕ → ℂ := fun j ↦
    if j = 0 then 1
    else if j = 1 then -e₁ s (1 + c)
    else if j = 2 then e₂ s P (1 + c) c
    else if j = 3 then -e₃ s P (1 + c) c
    else e₄ P c
  have hpoly : (1 - PowerSeries.C (e₁ s (1 + c)) * PowerSeries.X +
      PowerSeries.C (e₂ s P (1 + c) c) * PowerSeries.X ^ 2 -
      PowerSeries.C (e₃ s P (1 + c) c) * PowerSeries.X ^ 3 +
      PowerSeries.C (e₄ P c) * PowerSeries.X ^ 4 : PowerSeries ℂ) =
      ∑ j ∈ Finset.range 5, PowerSeries.C (coeff j) * PowerSeries.X ^ j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff]
    norm_num; ring
  have hval : (1 - s * x + P * x ^ 2) * (1 - c * s * x + c ^ 2 * P * x ^ 2) =
      ∑ j ∈ Finset.range 5, coeff j * x ^ j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff, e₁, e₂, e₃, e₄]
    norm_num; ring
  have h1 := RankinEuler.hasSum_coeff_mul_mk coeff 5 (rsSeq s P (1 + c) c) x hS
  rw [← hpoly, hP] at h1
  rw [hval]
  exact h1.unique (RankinEuler.hasSum_one_sub_C_mul_X_sq (P * c) x)

/-- Euler product for a completely multiplicative twist of a weight-2 Hecke sequence. -/
private theorem hasProd_twist_aux {N : ℕ} {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a)
    (χ : ℕ → ℂ) (hχ1 : χ 1 = 1) (hχm : ∀ m n : ℕ, χ (m * n) = χ m * χ n) {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ χ n * a n) s) :
    HasProd (fun p : Nat.Primes ↦
      (1 - (χ p * a p) * (p : ℂ) ^ (-s) +
        (χ p ^ 2 * (if (p : ℕ) ∣ N then 0 else ((p : ℕ) : ℂ))) * (p : ℂ) ^ (-2 * s))⁻¹)
      (LSeries (fun n ↦ χ n * a n) s) := by
  have hpow : ∀ (p r : ℕ), χ (p ^ r) = χ p ^ r := by
    intro p r
    induction r with
    | zero => simpa using hχ1
    | succ r ih => rw [pow_succ, hχm, ih, pow_succ]
  refine TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence
    (a := fun n ↦ χ n * a n) (c := fun p ↦ χ p ^ 2 * (if p ∣ N then 0 else (p : ℂ)))
    (by simp only [hχ1, ha.one, one_mul])
    (fun {m n} hm hn hmn ↦ by
      simp only [hχm, ha.mul hm hn hmn]; ring)
    (fun p hp r ↦ by
      simp only [hpow, ha.prime_pow_add_two p hp r]; ring) hs

/-- Nonvanishing of the twisted local Euler factor. -/
private theorem localFactor_twist_aux {N : ℕ} {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a)
    (χ : ℕ → ℂ) (hχ1 : χ 1 = 1) (hχm : ∀ m n : ℕ, χ (m * n) = χ m * χ n) {s : ℂ}
    (hs : LSeriesSummable (fun n ↦ χ n * a n) s) (p : Nat.Primes) :
    1 - (χ p * a p) * (p : ℂ) ^ (-s) +
      (χ p ^ 2 * (if (p : ℕ) ∣ N then 0 else ((p : ℕ) : ℂ))) * (p : ℂ) ^ (-2 * s) ≠ 0 := by
  have hpow : ∀ (p r : ℕ), χ (p ^ r) = χ p ^ r := by
    intro p r
    induction r with
    | zero => simpa using hχ1
    | succ r ih => rw [pow_succ, hχm, ih, pow_succ]
  refine TauCeti.LSeries.localFactor_ne_zero_of_recurrence
    (a := fun n ↦ χ n * a n) (c := fun p ↦ χ p ^ 2 * (if p ∣ N then 0 else (p : ℂ)))
    (by simp only [hχ1, ha.one, one_mul]) p
    (fun r ↦ by
      simp only [hpow, ha.prime_pow_add_two p p.prop r]; ring)
    (hs.comp_injective (Nat.pow_right_injective p.prop.two_le))

/-- **Uniform Rankin–Selberg Euler product matching at EVERY prime `p`** (including `p ∣ N` and
`p ∣ |D|`): for any weight-2 level-`N` Hecke sequence `a` and `Re s > 1` where both `L(a, s)` and
`L(r_K · a, s)` converge absolutely,
`L(2s - 1, η) · L(r_K · a, s) = L(a, s) · L(χ_D · a, s)`. -/
theorem rankinSelberg_eulerProduct_eq {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a)
    {s : ℂ} (hs : 1 < s.re) (hsa : LSeriesSummable a s)
    (hsr : LSeriesSummable (fun n ↦ rK hD_fund n * a n) s) :
    LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1) *
        LSeries (fun n ↦ rK hD_fund n * a n) s =
      LSeries a s * LSeries (fun n ↦ chiD hD_fund n * a n) s := by
  let P : ℕ → ℂ := fun p ↦ if p ∣ N then 0 else (p : ℂ)
  -- 1. Euler product of `L(a, s)`
  have hEP_a : HasProd (fun p : Nat.Primes ↦
      (1 - a p * (p : ℂ) ^ (-s) + P p * (p : ℂ) ^ (-2 * s))⁻¹) (LSeries a s) :=
    TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence ha.one
      (fun hm hn hmn ↦ ha.mul hm hn hmn) (fun p hp r ↦ ha.prime_pow_add_two p hp r) hsa
  -- 2. Euler product of `L(χ_D · a, s)`
  have hsa_tw : LSeriesSummable (fun n ↦ chiD hD_fund n * a n) s := by
    refine Summable.of_norm_bounded hsa.norm fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul]
    have hχ1 : ‖chiD hD_fund n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    calc ‖chiD hD_fund n‖ * ‖a n‖ / ‖(n : ℂ) ^ s‖
        ≤ 1 * ‖a n‖ / ‖(n : ℂ) ^ s‖ := by gcongr
      _ = ‖a n‖ / ‖(n : ℂ) ^ s‖ := by rw [one_mul]
  have hEP_tw : HasProd (fun p : Nat.Primes ↦
      (1 - (chiD hD_fund p * a p) * (p : ℂ) ^ (-s) +
        (chiD hD_fund p ^ 2 * P p) * (p : ℂ) ^ (-2 * s))⁻¹)
      (LSeries (fun n ↦ chiD hD_fund n * a n) s) :=
    hasProd_twist_aux ha (fun n : ℕ ↦ chiD hD_fund (n : ZMod D.natAbs))
      (by simp only [Nat.cast_one, map_one])
      (fun m n ↦ by simp only [Nat.cast_mul, map_mul]) hsa_tw
  -- 3. Euler product of `L(2s - 1, η)` times `L(r_K · a, s)`
  have hEP_η : HasProd (fun p : Nat.Primes ↦
      (1 - etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹)
      (LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1)) :=
    DirichletCharacter.LSeries_eulerProduct_hasProd (etaND N hD_fund) (by simp; linarith)
  have hEP_ra : HasProd (fun p : Nat.Primes ↦
      ∑' e : ℕ, LSeries.term (fun n ↦ rK hD_fund n * a n) s ((p : ℕ) ^ e))
      (LSeries (fun n ↦ rK hD_fund n * a n) s) := by
    refine EulerProduct.eulerProduct_hasProd
      (by rw [LSeries.term_of_ne_zero one_ne_zero, rK_one, ha.one]; simp)
      (fun {m n} hmn ↦ ?_) hsr.norm (LSeries.term_zero _ _)
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, rK_mul hD_fund hmn, ha.mul hm hn hmn,
      Nat.cast_mul, Complex.natCast_mul_cpow, div_mul_div_comm]
    ring
  -- 4. Compare local factors at every prime `p`
  have hLHS := hEP_η.mul hEP_ra
  have hRHS := hEP_a.mul hEP_tw
  have hlocal : ∀ p : Nat.Primes,
      (1 - etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ, LSeries.term (fun n ↦ rK hD_fund n * a n) s ((p : ℕ) ^ e)) =
      (1 - a p * (p : ℂ) ^ (-s) + P p * (p : ℂ) ^ (-2 * s))⁻¹ *
        (1 - (chiD hD_fund p * a p) * (p : ℂ) ^ (-s) +
          (chiD hD_fund p ^ 2 * P p) * (p : ℂ) ^ (-2 * s))⁻¹ := by
    intro ⟨p, hp⟩
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    set x : ℂ := (p : ℂ) ^ (-s)
    have hx2 : x ^ 2 = (p : ℂ) ^ (-2 * s) := by
      rw [show -2 * s = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have hterm_eq (e : ℕ) :
        LSeries.term (fun n ↦ rK hD_fund n * a n) s (p ^ e) =
          (heckeSeq (a p) (P p) e * heckeSeq (1 + chiD hD_fund p) (chiD hD_fund p) e) * x ^ e := by
      rw [TauCeti.LSeries.term_pow p hp.ne_zero e, isWeightTwoHeckeSeq_prime_pow ha hp e,
        rK_prime_pow_eq_heckeSeq hD_fund hp e]
      ring
    have hSp : Summable fun e : ℕ ↦
        (heckeSeq (a p) (P p) e * heckeSeq (1 + chiD hD_fund p) (chiD hD_fund p) e) * x ^ e := by
      have h := hsr.comp_injective (Nat.pow_right_injective hp.two_le)
      exact h.congr hterm_eq
    have hsat := satake_factor_mul_tsum (a p) (P p) (chiD hD_fund p) x hSp
    have hη_eq : P p * chiD hD_fund p * x ^ 2 = etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1)) := by
      rw [hx2, etaND_prime_eq N hD_fund hp]
      split_ifs with hpN
      · simp [P, hpN]
      · simp only [P, hpN, ↓reduceIte]
        have hpow : (p : ℂ) * (p : ℂ) ^ (-2 * s) = (p : ℂ) ^ (-(2 * s - 1)) := by
          conv_lhs => arg 1; rw [← Complex.cpow_one (p : ℂ)]
          rw [← Complex.cpow_add _ _ hp0]
          congr 1; ring
        rw [mul_right_comm, hpow]; ring
    have hne_a : 1 - a p * x + P p * x ^ 2 ≠ 0 := by
      rw [hx2]
      exact TauCeti.LSeries.localFactor_ne_zero_of_recurrence ha.one ⟨p, hp⟩
        (fun r ↦ ha.prime_pow_add_two p hp r)
        (hsa.comp_injective (Nat.pow_right_injective hp.two_le))
    have hne_tw : 1 - (chiD hD_fund p * a p) * x + (chiD hD_fund p ^ 2 * P p) * x ^ 2 ≠ 0 := by
      rw [hx2]
      exact localFactor_twist_aux ha (fun n : ℕ ↦ chiD hD_fund (n : ZMod D.natAbs))
        (by simp only [Nat.cast_one, map_one])
        (fun m n ↦ by simp only [Nat.cast_mul, map_mul]) hsa_tw ⟨p, hp⟩
    have hne_η : 1 - etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1)) ≠ 0 := by
      intro h0
      have h1 : ‖etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1))‖ < 1 := by
        rw [norm_mul, show ((p : ℕ) : ℂ) = (((p : ℕ) : ℝ) : ℂ) from (Complex.ofReal_natCast p).symm,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hexp : (-(2 * s - 1)).re < 0 := by simp; linarith
        have hr : (p : ℝ) ^ (-(2 * s - 1)).re < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hexp
        have hη1 : ‖etaND N hD_fund p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        calc ‖etaND N hD_fund p‖ * (p : ℝ) ^ (-(2 * s - 1)).re
            ≤ 1 * (p : ℝ) ^ (-(2 * s - 1)).re := by gcongr
          _ < 1 := by linarith
      have : etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1)) = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at h1
      exact lt_irrefl 1 h1
    rw [tsum_congr hterm_eq, ← hx2]
    rw [hη_eq] at hsat
    have hmul_eq : (1 - a p * x + P p * x ^ 2) *
        (1 - chiD hD_fund p * a p * x + chiD hD_fund p ^ 2 * P p * x ^ 2) *
        (∑' e : ℕ, (heckeSeq (a p) (P p) e * heckeSeq (1 + chiD hD_fund p) (chiD hD_fund p) e) *
          x ^ e) = 1 - etaND N hD_fund p * (p : ℂ) ^ (-(2 * s - 1)) := by
      simpa only [mul_assoc] using hsat
    have hT0 : (∑' e : ℕ, (heckeSeq (a p) (P p) e * heckeSeq (1 + chiD hD_fund p)
        (chiD hD_fund p) e) * x ^ e) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul_eq
      exact hne_η hmul_eq.symm
    rw [← hmul_eq]
    field_simp
  rw [funext hlocal] at hLHS
  exact hLHS.unique hRHS

/-! ### The quadratic twist `f ⊗ χ_D` and the headline central-value theorem -/

/-- The quadratic twist `f ⊗ χ_D ∈ S₂(Γ₁(N |D|²))` of a weight-2 cusp form `f ∈ S₂(Γ₀(N))`. -/
noncomputable def twistChiD (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    CuspForm ((Gamma1 (N * D.natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  CuspForm.twist (fun x : ZMod D.natAbs ↦ chiD hD_fund x)
    (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _)
    (by rw [sq]; exact dvd_mul_left _ _)
    (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f)

@[simp]
theorem qExpansion_twistChiD_coeff (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (n : ℕ) :
    (qExpansion 1 (twistChiD N hD_fund f)).coeff n =
      chiD hD_fund n * (qExpansion 1 f).coeff n := by
  rw [twistChiD, CuspForm.qExpansion_twist_coeff, CuspForm.coe_restrict]

/-- The explicit nonzero prefactor `(N / (8π²)) · √|D|` in the central value formula. -/
theorem central_L_product_const_ne_zero (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs] :
    ((N : ℂ) / (8 * (π : ℂ) ^ 2)) * (Real.sqrt D.natAbs : ℂ) ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt D.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D.natAbs))).ne'
  exact mul_ne_zero (div_ne_zero hN (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))) hsq

/-- **Uniform analytic Rankin–Selberg theorem at `s = 1` (Gross 1987, §§7–8)**:
For EVERY level `N ≥ 1`, EVERY negative fundamental discriminant `D < 0`, and EVERY normalized
weight-2 Hecke eigenform `f ∈ S₂(Γ₀(N))` with real Fourier coefficients:

`⟪f, tr_{N|D| → N}(Θ_K · E₁^{(N, D)})⟫_{Γ₀(N)} = (N / (8π²)) √|D| · L(f, 1) · L(f ⊗ χ_D, 1)`. -/
theorem petersson_trace_eq_central_L_product {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun n ↦ (qExpansion 1 f).coeff n))
    (hreal : ∀ n : ℕ, conj ((qExpansion 1 f).coeff n) = (qExpansion 1 f).coeff n) :
    peterssonInnerCosetsMF f
        (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKE1Prod N hD_fund)) =
      ((N : ℂ) / (8 * (π : ℂ) ^ 2)) * (Real.sqrt D.natAbs : ℂ) *
        ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD_fund f) 1 := by
  set M := N * D.natAbs
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h4pi2 : (4 * (π : ℂ) ^ 2) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
  -- Compare `rsLambda` with `G(s) = 2 M^{2s} (4π²)^{-s} Γ(s)² L(f, s) L(f ⊗ χ_D, s)` on `Re s > 0`
  let G : ℂ → ℂ := fun s ↦
    2 * ((M : ℕ) : ℂ) ^ (2 * s) * (4 * (π : ℂ) ^ 2) ^ (-s) * Complex.Gamma s ^ 2 *
      ModularForm.L two_pos f s * ModularForm.L two_pos (twistChiD N hD_fund f) s
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hG_diff : DifferentiableOn ℂ G U := fun s hs ↦ by
    have hs0 : 0 < s.re := hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((M : ℕ) : ℂ) ^ (2 * s)) s :=
      (differentiableAt_id.const_mul 2).const_cpow (Or.inl hM)
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (4 * (π : ℂ) ^ 2) ^ (-s)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl h4pi2)
    have h3 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma s ^ 2) s :=
      (Complex.differentiableAt_Gamma s fun m h ↦ by
        have := congrArg Complex.re h; simp at this; linarith).pow 2
    have h4 : DifferentiableAt ℂ (ModularForm.L two_pos f) s :=
      (CuspForm.differentiable_L two_pos f).differentiableAt
    have h5 : DifferentiableAt ℂ (ModularForm.L two_pos (twistChiD N hD_fund f)) s :=
      (CuspForm.differentiable_L two_pos (twistChiD N hD_fund f)).differentiableAt
    exact ((((((differentiableAt_const 2).mul h1).mul h2).mul h3).mul h4).mul
      h5).differentiableWithinAt
  have heq_right : ∀ s : ℂ, 7 / 2 < s.re → rsLambda hD_fund f (etaWeightND N hD_fund) s = G s := by
    intro s hs
    rw [rsLambda_eq_dirichlet hD_neg hD_fund f hs]
    have hconj_eq : (fun n ↦ rK hD_fund n * conj ((qExpansion 1 f).coeff n)) =
        fun n ↦ rK hD_fund n * (qExpansion 1 f).coeff n := funext fun n ↦ by rw [hreal n]
    rw [hconj_eq]
    have hsa : LSeriesSummable (fun n ↦ (qExpansion 1 f).coeff n) s := by
      have h := CuspForm.LSeriesSummable_qExpansion_coeff f (s := s) (by norm_num; linarith)
      rwa [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
    have hsr : LSeriesSummable (fun n ↦ rK hD_fund n * (qExpansion 1 f).coeff n) s := by
      have hf_O : (fun n : ℕ ↦ (qExpansion 1 f).coeff n) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
        have h := ShimuraInputs.coeff_isBigO (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f
        simpa [show ((2 : ℤ) : ℝ) / 2 = 1 by norm_num] using h
      have hprod_O : (fun n : ℕ ↦ rK hD_fund n * (qExpansion 1 f).coeff n) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) := by
        have hr_O : (fun n : ℕ ↦ rK hD_fund n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
          refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
          rw [one_mul, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
          exact norm_rK_le hD_fund n
        refine (hr_O.mul hf_O).congr' EventuallyEq.rfl ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [← Real.rpow_add hn']; norm_num
      exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((LSeries.abscissaOfAbsConv_le_of_isBigO_rpow hprod_O).trans_lt (by
          exact_mod_cast (show (2 : ℝ) + 1 < s.re by linarith)))
    have hEP := rankinSelberg_eulerProduct_eq hD_fund hhecke (by linarith) hsa hsr
    have hLf : LSeries (fun n ↦ (qExpansion 1 f).coeff n) s = ModularForm.L two_pos f s := by
      have h := CuspForm.LSeries_qExpansion_coeff_eq two_pos f (s := s) (by norm_num; linarith)
      rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
      simpa using h
    have hLtw : LSeries (fun n ↦ chiD hD_fund n * (qExpansion 1 f).coeff n) s =
        ModularForm.L two_pos (twistChiD N hD_fund f) s := by
      have h := CuspForm.LSeries_qExpansion_coeff_eq two_pos (twistChiD N hD_fund f) (s := s)
        (by norm_num; linarith)
      rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
      have hq : (fun n ↦ (qExpansion 1 (twistChiD N hD_fund f)).coeff n) =
          fun n : ℕ ↦ chiD hD_fund n * (qExpansion 1 f).coeff n :=
        funext fun n ↦ qExpansion_twistChiD_coeff N hD_fund f n
      rw [hq] at h
      simpa using h
    calc 2 * ((M : ℕ) : ℂ) ^ (2 * s) * (4 * (π : ℂ) ^ 2) ^ (-s) * Complex.Gamma s ^ 2 *
          LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1) *
          LSeries (fun n ↦ rK hD_fund n * (qExpansion 1 f).coeff n) s
        = 2 * ((M : ℕ) : ℂ) ^ (2 * s) * (4 * (π : ℂ) ^ 2) ^ (-s) * Complex.Gamma s ^ 2 *
            (LSeries (fun m ↦ etaND N hD_fund m) (2 * s - 1) *
              LSeries (fun n ↦ rK hD_fund n * (qExpansion 1 f).coeff n) s) := by ring
      _ = 2 * ((M : ℕ) : ℂ) ^ (2 * s) * (4 * (π : ℂ) ^ 2) ^ (-s) * Complex.Gamma s ^ 2 *
            (LSeries (fun n ↦ (qExpansion 1 f).coeff n) s *
              LSeries (fun n ↦ chiD hD_fund n * (qExpansion 1 f).coeff n) s) := by rw [hEP]
      _ = G s := by rw [hLf, hLtw]; simp only [G]; ring
  -- Analytic continuation to `s = 1 ∈ U`
  have heq_U : EqOn (rsLambda hD_fund f (etaWeightND N hD_fund)) G U := by
    have h1 := ((differentiable_rsLambda hD_fund f
      (etaWeightND N hD_fund)).differentiableOn).analyticOnNhd
      hU_open
    have h2 := hG_diff.analyticOnNhd hU_open
    have hz0 : (4 : ℂ) ∈ U := by simp only [U, Set.mem_ofPred_eq]; norm_num
    have hev : rsLambda hD_fund f (etaWeightND N hD_fund) =ᶠ[𝓝 (4 : ℂ)] G :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | 7 / 2 < s.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num),
        fun s hs ↦ heq_right s hs⟩
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hU_conn hz0 hev
  -- Evaluate at `s = 1` and divide by `4 √|D| M`
  have h1 := heq_U (show (1 : ℂ) ∈ U by simp only [U, Set.mem_ofPred_eq]; norm_num)
  rw [rsLambda_at_one hD_neg hD_fund f] at h1
  simp only [G, mul_one, Complex.Gamma_one, one_pow, Complex.cpow_neg_one,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at h1
  have hpre : (4 * (Real.sqrt D.natAbs : ℂ) * ((N * D.natAbs : ℕ) : ℂ)) ≠ 0 := by
    have hsq : (Real.sqrt D.natAbs : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D.natAbs))).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsq)
      (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne N) (NeZero.ne _)))
  have hsq2 : (Real.sqrt D.natAbs : ℂ) ^ 2 = (D.natAbs : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hpre
  rw [h1]
  have hconst : (4 * (Real.sqrt D.natAbs : ℂ) * ((N * D.natAbs : ℕ) : ℂ)) *
      ((N : ℂ) / (8 * (π : ℂ) ^ 2) * (Real.sqrt D.natAbs : ℂ)) =
      2 * ((M : ℕ) : ℂ) ^ 2 * (4 * (π : ℂ) ^ 2)⁻¹ := by
    simp only [M, Nat.cast_mul]
    linear_combination ((N : ℂ) ^ 2 * (D.natAbs : ℂ) / (2 * (π : ℂ) ^ 2)) * hsq2
  calc 2 * ((M : ℕ) : ℂ) ^ 2 * (4 * (π : ℂ) ^ 2)⁻¹ *
          ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1
      = (2 * ((M : ℕ) : ℂ) ^ 2 * (4 * (π : ℂ) ^ 2)⁻¹) *
          (ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1) := by ring
    _ = ((4 * (Real.sqrt D.natAbs : ℂ) * ((N * D.natAbs : ℕ) : ℂ)) *
          ((N : ℂ) / (8 * (π : ℂ) ^ 2) * (Real.sqrt D.natAbs : ℂ))) *
          (ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1) := by
        rw [← hconst]
    _ = _ := by ring

end EulerProductAndHeadline

end TauTrack.GrossZagier.RankinSelbergOne

