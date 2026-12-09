module

public import TauTrack.ShaThreeDescent.Sha27ThreeMuEquiv
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction

/-!
# Restriction and unramified classes across a coefficient map

S56, Ш[3] batch (stage B1b). The global identification
`ε : E'(ℚˢ)[φ̂] ≅ μ₃` of stage B1a has to be compared with restriction to each completion `ℚ_v`. The
comparison needs no local Weil pairing: when the local coefficient map `a : A → A'` (here
`kerCoeffBaseChange τ` of `φ̂`) is bijective, the map `ε' = b ∘ ε ∘ a⁻¹` (with `b` the base change of
roots of unity) is equivariant for the local Galois group, and the square `b ∘ ε = ε' ∘ a` commutes
by construction. Then

* restriction of `ε_* c` equals `ε'_*` of the restriction of `c` (`explicitMap1_explicitCoeff1_conj`,
  from TauCeti's `explicitMap1_explicitMap1_of_comp_eq`);
* an equivariant coefficient map carries unramified classes to unramified classes
  (`explicitCoeff1_mem_unramifiedH1`, restriction to inertia commutes with coefficient maps).

So **if the restriction of `c` is unramified, so is the restriction of `ε_* c`**
(`explicitMap1_explicitCoeff1_mem_unramifiedH1`). For `φ = phi27` the local coefficient map of `φ̂` is
bijective at every field `L ⊇ ℚ` (`kerCoeffBaseChange_dual_phi27_bijective`: it is injective, and both
kernels have three points).

## Main results

* `conjCoeff`, `conjCoeff_comp`: the transported equivariant map and its square.
* `explicitMap1_explicitCoeff1_conj`: restriction commutes with coefficient maps across the square.
* `explicitCoeff1_mem_unramifiedH1`: coefficient maps preserve `H¹_ur`.
* `explicitMap1_explicitCoeff1_mem_unramifiedH1`: the combination.
* `kerCoeffBaseChange_dual_phi27_bijective`.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

section Transport

variable {G : Type*} [Monoid G] [TopologicalSpace G] {H : Type*} [Monoid H] [TopologicalSpace H]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]
  {A' : Type*} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
  [IsTopologicalAddGroup A'] [DistribMulAction H A'] [ContinuousSMul H A']
  {B' : Type*} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
  [IsTopologicalAddGroup B'] [DistribMulAction H B'] [ContinuousSMul H B']

/-- **The transported coefficient map** `b ∘ f ∘ a⁻¹ : A' → B'`, equivariant for `H`. -/
noncomputable def conjCoeff (ρ : H →ₜ* G) (a : A →+ A') (ha : ∀ h m, a (ρ h • m) = h • a m)
    (hab : Function.Bijective a) (b : B →+ B') (hb : ∀ h m, b (ρ h • m) = h • b m)
    (f : A →+[G] B) : A' →+[H] B' where
  toFun x := b (f ((AddEquiv.ofBijective a hab).symm x))
  map_zero' := by simp
  map_add' x y := by simp
  map_smul' h x := by
    obtain ⟨m, rfl⟩ := hab.2 x
    have e1 : (AddEquiv.ofBijective a hab).symm (a m) = m :=
      (AddEquiv.ofBijective a hab).symm_apply_apply m
    have e2 : (AddEquiv.ofBijective a hab).symm (h • a m) = ρ h • m := by
      rw [← ha, ← AddEquiv.ofBijective_apply a hab, AddEquiv.symm_apply_apply]
    have e3 : f (ρ h • m) = ρ h • f m := by simpa using f.map_smul (ρ h) m
    simp only [MonoidHom.id_apply, e1, e2]
    rw [e3, hb]

theorem conjCoeff_apply (ρ : H →ₜ* G) (a : A →+ A') (ha : ∀ h m, a (ρ h • m) = h • a m)
    (hab : Function.Bijective a) (b : B →+ B') (hb : ∀ h m, b (ρ h • m) = h • b m)
    (f : A →+[G] B) (m : A) : conjCoeff ρ a ha hab b hb f (a m) = b (f m) := by
  change b (f ((AddEquiv.ofBijective a hab).symm (a m))) = b (f m)
  rw [← AddEquiv.ofBijective_apply a hab, AddEquiv.symm_apply_apply]

/-- **Restriction commutes with the coefficient map across the square** `b ∘ f = f' ∘ a`. -/
theorem explicitMap1_explicitCoeff1_conj (ρ : H →ₜ* G) (a : A →+ A')
    (ha : ∀ h m, a (ρ h • m) = h • a m) (hab : Function.Bijective a) (b : B →+ B')
    (hb : ∀ h m, b (ρ h • m) = h • b m) (f : A →+[G] B) (c : H1 G A) :
    explicitMap1 G B H B' ρ b continuous_of_discreteTopology hb
        (explicitCoeff1 G A f continuous_of_discreteTopology c) =
      explicitCoeff1 H A' (conjCoeff ρ a ha hab b hb f) continuous_of_discreteTopology
        (explicitMap1 G A H A' ρ a continuous_of_discreteTopology ha c) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq G A G B (ContinuousMonoidHom.id G) f
    continuous_of_discreteTopology (fun g m ↦ f.map_smul g m) H B' ρ b
    continuous_of_discreteTopology hb ρ a continuous_of_discreteTopology ha
    (ContinuousMonoidHom.id H) (conjCoeff ρ a ha hab b hb f) continuous_of_discreteTopology
    (fun g m ↦ (conjCoeff ρ a ha hab b hb f).map_smul g m) (by ext; rfl)
    (AddMonoidHom.ext fun m ↦ (conjCoeff_apply ρ a ha hab b hb f m).symm) c

end Transport

section Unramified

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : Type*} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
  [IsTopologicalAddGroup A'] [DistribMulAction (AbsoluteGaloisGroup L) A']
  [ContinuousSMul (AbsoluteGaloisGroup L) A']
  {B' : Type*} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
  [IsTopologicalAddGroup B'] [DistribMulAction (AbsoluteGaloisGroup L) B']
  [ContinuousSMul (AbsoluteGaloisGroup L) B']

omit [DiscreteTopology B'] in
/-- **Coefficient maps preserve unramified classes**: restriction to inertia commutes with them. -/
theorem explicitCoeff1_mem_unramifiedH1 (g : A' →+[AbsoluteGaloisGroup L] B')
    {x : H1 (AbsoluteGaloisGroup L) A'} (hx : x ∈ unramifiedH1 L A') :
    explicitCoeff1 _ _ g continuous_of_discreteTopology x ∈ unramifiedH1 L B' := by
  rw [unramifiedH1_def, AddMonoidHom.mem_ker] at hx ⊢
  set I := separableClosureInertiaSubgroup L
  have key := explicitMap1_explicitMap1_of_comp_eq (AbsoluteGaloisGroup L) A'
    (AbsoluteGaloisGroup L) B' (ContinuousMonoidHom.id _) g continuous_of_discreteTopology
    (fun h m ↦ g.map_smul h m) I B' (ContinuousMonoidHom.subgroupSubtype I) (AddMonoidHom.id B')
    continuous_id (ContinuousMonoidHom.id_subgroupSubtype_smul B' I)
    (ContinuousMonoidHom.subgroupSubtype I) (AddMonoidHom.id A') continuous_id
    (ContinuousMonoidHom.id_subgroupSubtype_smul A' I) (ContinuousMonoidHom.id I) g
    continuous_of_discreteTopology (fun h m ↦ g.map_smul (h : AbsoluteGaloisGroup L) m)
    (by ext; rfl) (by ext; rfl) x
  rw [explicitRes1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, key]
  rw [explicitRes1_eq_explicitMap1] at hx
  rw [hx, map_zero]

omit [DiscreteTopology B'] in
/-- **If the restriction of `c` is unramified, so is the restriction of `f_* c`**, across a square
with bijective local coefficient map `a`. -/
theorem explicitMap1_explicitCoeff1_mem_unramifiedH1 {G : Type*} [Monoid G] [TopologicalSpace G]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A]
    {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [IsTopologicalAddGroup B]
    [DistribMulAction G B] [ContinuousSMul G B] [DiscreteTopology B']
    (ρ : AbsoluteGaloisGroup L →ₜ* G) (a : A →+ A') (ha : ∀ h m, a (ρ h • m) = h • a m)
    (hab : Function.Bijective a) (b : B →+ B') (hb : ∀ h m, b (ρ h • m) = h • b m)
    (f : A →+[G] B) {c : H1 G A}
    (hc : explicitMap1 G A _ A' ρ a continuous_of_discreteTopology ha c ∈ unramifiedH1 L A') :
    explicitMap1 G B _ B' ρ b continuous_of_discreteTopology hb
      (explicitCoeff1 G A f continuous_of_discreteTopology c) ∈ unramifiedH1 L B' := by
  rw [explicitMap1_explicitCoeff1_conj ρ a ha hab b hb f c]
  exact explicitCoeff1_mem_unramifiedH1 L _ hc

end Unramified

/-! ### For `φ = phi27` -/

attribute [-instance] DivisionRing.toRatAlgebra

theorem pointCoeffBaseChange_injective {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] {L : Type*} [Field L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (W.pointCoeffBaseChange τ) := by
  classical
  intro x y h
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective x
  obtain ⟨Q, rfl⟩ := W.pointCoeffEquiv.surjective y
  rw [pointCoeffBaseChange_pointCoeffEquiv, pointCoeffBaseChange_pointCoeffEquiv] at h
  have h1 := (W⁄L).pointCoeffEquiv.injective h
  have h2 := (AddEquiv.injective _) h1
  have h3 : P = Q := Affine.Point.map_injective τ h2
  rw [h3]

/-- **The base change `E'(ℚˢ)[φ̂] → E'(Lˢ)[φ̂]` is bijective** for every field `L ⊇ ℚ`: it is injective
and both kernels have three points. -/
theorem kerCoeffBaseChange_dual_phi27_bijective (L : Type*) [Field L] [CharZero L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    Function.Bijective (phi27.dual.kerCoeffBaseChange τ) := by
  have hinj : Function.Injective (phi27.dual.kerCoeffBaseChange τ) := fun x y h ↦ by
    apply Subtype.ext
    have := congrArg Subtype.val h
    rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange] at this
    exact pointCoeffBaseChange_injective _ τ this
  have hd : phi27.dual.degree = 3 := by rw [Isogeny.degree_dual, degree_phi27]
  have hdL : (phi27.dual.baseChange L).degree = 3 := (Isogeny.degree_map _ _).trans hd
  have h1 := (phi27.dual.isSeparable_dual_and_self_iff.2 (by rw [hd]; norm_num)).2
  have h2 := ((phi27.dual.baseChange L).isSeparable_dual_and_self_iff.2
    (by rw [hdL]; norm_num)).2
  have : Finite (Hom.ofIsogeny (phi27.dual.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [Isogeny.natCard_kerCoeff_eq_degree, hdL]; norm_num)
  refine hinj.bijective_of_nat_card_le ?_
  rw [Isogeny.natCard_kerCoeff_eq_degree, Isogeny.natCard_kerCoeff_eq_degree, hd, hdL]

end TauTrack.ShaThreeDescent.Sha27Three
