module

public import TauTrack.ShaThreeDescent.Sha27ThreeMuLocal
public import TauTrack.ShaThreeDescent.Sha27ThreeLocalPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified
public import TauCeti.NumberTheory.DedekindDomain.Kummer.SelmerGroup
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion

/-!
# `φ̂`-Selmer classes of 27a3 are Kummer classes unramified outside 3

S56, Ш[3] batch (stage B1c). Let `φ = phi27 : E → E'` (27a3 → 27a1) over `ℚ`.

* Every point of `E(ℚˢ)[φ]` is fixed by `G_ℚ` (the three points `O, T, −T` are rational), and a
  nonzero one, `kerGen`, generates. So B1a's pairing `ε = e_φ(kerGen, ·)` identifies
  `E'[φ̂] ≅ μ₃` and `H¹(ℚ, E'[φ̂]) ≅ H¹(ℚ, μ₃)` (`h1MuThree`).
* `E'` (`y² + y = x³ − 7`, `Δ = −3⁹`) has good reduction at every prime `v ≠ 3` of `𝓞 ℚ`, and `3` is
  prime to `v`, so a `φ̂`-Selmer class restricts into the unramified classes at `v` (TauCeti
  `localKummerCondition_le_unramifiedKerCohomology`, Silverman X.4).
* B1b carries this across `ε`: the image of a Selmer class in `H¹(ℚ, μ₃)` is unramified outside 3,
  so by Kummer theory (TauCeti `mem_unramifiedOutsideKummerCohomology_iff_exists`) it is the
  Kummer class of some `a ∈ ℚˣ` with `[a] ∈ ℚ({3}, 3)`.

## Main results

* `smul_kerCoeff_phi27`, `kerGen`, `zmultiples_kerGen`: the kernel `E(ℚˢ)[φ]` is fixed and cyclic.
* `isElliptic_integralModel_E27Q'_of_notMem`: good reduction of 27a1 at `v ∤ 3`.
* `three_notMem_of_ne_placeThree`.
* `h1MuThree_mem_unramifiedOutsideKummerCohomology`: `ε_*(Sel_φ̂) ⊆ H¹_{ur outside 3}(ℚ, μ₃)`.
* `exists_kummer_of_mem_selmerGroup_dual`: each `φ̂`-Selmer class is `ε_*⁻¹` of the Kummer class
  of some `a` with `[a] ∈ ℚ({3}, 3)`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### The kernel of `φ` over `ℚ` -/

theorem isUnit_degree_phi27 : IsUnit (phi27.degree : ℚ) := by
  rw [degree_phi27]; exact IsUnit.mk0 _ (by norm_num)

/-- **`G_ℚ` acts trivially on `E(ℚˢ)[φ]`**: its three points `O, T, −T` are rational. -/
theorem smul_kerCoeff_phi27 (σ : AbsoluteGaloisGroup ℚ) (P : (Hom.ofIsogeny phi27).KerCoeff) :
    σ • P = P := by
  classical
  have hsep := (phi27.isSeparable_dual_and_self_iff.2 (by rw [degree_phi27]; norm_num)).2
  have hc := Isogeny.natCard_kerCoeff_eq_degree phi27
  rw [degree_phi27] at hc
  have : Finite (Hom.ofIsogeny phi27).KerCoeff := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  set e := (Hom.ofIsogeny phi27).kerPointMapEquivInvariants
  set H := (Hom.ofIsogeny phi27).pointMapHom.ker
  have : Finite H := Finite.of_equiv _ e.toEquiv.symm
  let _ : Fintype H := Fintype.ofFinite H
  let a : H := ⟨_, (Hom.mem_ker_pointMapHom_iff _ _).2 pointMap_phi27_pointT⟩
  let b : H := ⟨_, (Hom.mem_ker_pointMapHom_iff _ _).2 pointMap_phi27_pointNegT⟩
  have hT0 : pointT₀ ≠ 0 := by simpa [pointT₀] using pointT_ne_zero
  have hNT0 : pointNegT₀ ≠ 0 := by simpa [pointNegT₀] using pointNegT_ne_zero
  have hTN : pointT₀ ≠ pointNegT₀ := by simpa [pointT₀, pointNegT₀] using pointT_ne_pointNegT
  have ha : a ≠ 0 := fun h ↦ hT0 (by simpa [a] using congrArg Subtype.val h)
  have hb : b ≠ 0 := fun h ↦ hNT0 (by simpa [b] using congrArg Subtype.val h)
  have hab : a ≠ b := fun h ↦ hTN (by simpa [a, b] using congrArg Subtype.val h)
  have h3 : 3 ≤ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    calc 3 = ({0, a, b} : Finset H).card := by
          rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]), Finset.card_pair hab]
      _ ≤ Fintype.card H := Finset.card_le_univ _
  have hH : Nat.card (H0 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff) = 3 := by
    rw [← Nat.card_congr e.toEquiv]
    refine le_antisymm ?_ h3
    rw [Nat.card_congr e.toEquiv, ← hc]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have htop : H0 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (by rw [hH, hc])
  have hP : P ∈ H0 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff :=
    htop ▸ AddSubgroup.mem_top P
  exact (FixedPoints.mem_addSubgroup _ _ _).1 hP σ

theorem exists_zmultiples_eq_top_kerCoeff_phi27 :
    ∃ P : (Hom.ofIsogeny phi27).KerCoeff, AddSubgroup.zmultiples P = ⊤ := by
  have := (phi27.isSeparable_dual_and_self_iff.2 (by rw [degree_phi27]; norm_num)).2
  have hc : Nat.card (Hom.ofIsogeny phi27).KerCoeff = 3 := by
    rw [Isogeny.natCard_kerCoeff_eq_degree, degree_phi27]
  have : Fact (Nat.card (Hom.ofIsogeny phi27).KerCoeff).Prime := ⟨hc ▸ Nat.prime_three⟩
  have : Finite (Hom.ofIsogeny phi27).KerCoeff := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have : Nontrivial (Hom.ofIsogeny phi27).KerCoeff :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [hc]; norm_num)
  obtain ⟨P, hP⟩ := exists_ne (0 : (Hom.ofIsogeny phi27).KerCoeff)
  refine ⟨P, (AddSubgroup.zmultiples P).eq_bot_or_eq_top_of_prime_card.resolve_left fun h ↦ hP ?_⟩
  exact AddSubgroup.zmultiples_eq_bot.1 h

/-- **A generator of `E(ℚˢ)[φ]`.** -/
noncomputable def kerGen : (Hom.ofIsogeny phi27).KerCoeff :=
  exists_zmultiples_eq_top_kerCoeff_phi27.choose

theorem zmultiples_kerGen : AddSubgroup.zmultiples kerGen = ⊤ :=
  exists_zmultiples_eq_top_kerCoeff_phi27.choose_spec

/-- **`ε = e_φ(kerGen, ·) : E'(ℚˢ)[φ̂] ≅ μ₃`**, `G_ℚ`-equivariant. -/
noncomputable abbrev muThree :
    (Hom.ofIsogeny phi27.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ phi27.degree :=
  weilDualAt phi27 isUnit_degree_phi27 kerGen (smul_kerCoeff_phi27 · kerGen)

/-- **`ε_* : H¹(ℚ, E'[φ̂]) ≅ H¹(ℚ, μ₃)`.** -/
noncomputable abbrev h1MuThree :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ phi27.degree) :=
  h1WeilDualAt phi27 isUnit_degree_phi27 kerGen (smul_kerCoeff_phi27 · kerGen) zmultiples_kerGen

/-! ### Good reduction of 27a1 away from 3 -/

theorem three_notMem_of_ne_placeThree (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ placeThree) :
    (3 : 𝓞 ℚ) ∉ v.asIdeal := by
  intro h
  apply hv
  apply HeightOneSpectrum.ext
  have hle : placeThree.asIdeal ≤ v.asIdeal := by
    rw [placeThree_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact h
  exact (placeThree.isMaximal.eq_of_le v.isPrime.ne_top hle).symm

theorem isIntegral_E27Q'_adicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsIntegral 𝒪[v.adicCompletion ℚ] (E27Q'.baseChange (v.adicCompletion ℚ)) :=
  isIntegral_of_exists_lift _ ⟨0, by simp [E27Q', curve27a1]⟩ ⟨0, by simp [E27Q', curve27a1]⟩
    ⟨1, by simp [E27Q', curve27a1]⟩ ⟨0, by simp [E27Q', curve27a1]⟩
    ⟨-7, by simp [E27Q', curve27a1]; exact map_ofNat _ 7⟩

/-- **27a1 has good reduction at every `v ∤ 3`**: `Δ = −3⁹` is a unit there. -/
theorem isElliptic_integralModel_E27Q'_of_notMem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∉ v.asIdeal) :
    letI := isIntegral_E27Q'_adicCompletion v
    (integralModel 𝒪[v.adicCompletion ℚ] (E27Q'.baseChange (v.adicCompletion ℚ))).IsElliptic := by
  let _ := isIntegral_E27Q'_adicCompletion v
  have hΔ' : v.valuation ℚ E27Q'.Δ = 1 := by
    have h1 : E27Q'.Δ = algebraMap (𝓞 ℚ) ℚ (-3 ^ 9) := by
      rw [Δ_E27Q', map_neg, map_pow, map_ofNat]; norm_num
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    rw [neg_mem_iff] at h
    exact hv (v.isPrime.mem_of_pow_mem 9 h)
  rw [isElliptic_iff]
  exact (isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 ℚ) v
    (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'

theorem degree_dual_phi27_ne_zero_residueField (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∉ v.asIdeal) :
    ((phi27.dual.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
  rw [degree_baseChange_dual_phi27, Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
  exact_mod_cast hv

/-! ### Assembly -/

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **A `φ̂`-Selmer class is unramified at every prime `v ≠ 3`.** -/
theorem kerRes_mem_unramifiedKerCohomology_of_ne_placeThree
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff}
    (hc : c ∈ phi27.dual.selmerGroup τ) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ placeThree) :
    phi27.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (phi27.dual.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  have h3 := three_notMem_of_ne_placeThree v hv
  let _ := isIntegral_E27Q'_adicCompletion v
  have := isElliptic_integralModel_E27Q'_of_notMem v h3
  have hloc := (phi27.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc
    (.inl v)
  exact (phi27.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
    (degree_dual_phi27_ne_zero_residueField v h3) hloc

/-- **`ε_*` sends `Sel_φ̂` into the Kummer classes unramified outside 3.** -/
theorem h1MuThree_mem_unramifiedOutsideKummerCohomology
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff}
    (hc : c ∈ phi27.dual.selmerGroup τ) :
    h1MuThree c ∈ unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v))
      {placeThree} phi27.degree := by
  rw [mem_unramifiedOutsideKummerCohomology_iff]
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  have hur := kerRes_mem_unramifiedKerCohomology_of_ne_placeThree τ hc v hv
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1] at hur
  rw [h1WeilDualAt_apply]
  exact explicitMap1_explicitCoeff1_mem_unramifiedH1 (v.adicCompletion ℚ)
    (absoluteGaloisGroupMap (τ (.inl v))) (phi27.dual.kerCoeffBaseChange (τ (.inl v)))
    (phi27.dual.kerCoeffBaseChange_smul (τ (.inl v)))
    (kerCoeffBaseChange_dual_phi27_bijective (v.adicCompletion ℚ) (τ (.inl v)))
    (kummerCoeffBaseChange phi27.degree (τ (.inl v)))
    (kummerCoeffBaseChange_smul phi27.degree (τ (.inl v))) muThree hur

/-- **Each `φ̂`-Selmer class comes from `ℚ({3}, 3)`**: `ε_* c` is the Kummer class of some `a ∈ ℚˣ`
with `[a] ∈ ℚ({3}, 3)`. -/
theorem exists_kummer_of_mem_selmerGroup_dual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff}
    (hc : c ∈ phi27.dual.selmerGroup τ) :
    ∃ a : ℚˣ, (QuotientGroup.mk a : ℚˣ ⧸ (powMonoidHom phi27.degree : ℚˣ →* ℚˣ).range) ∈
        selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := {placeThree}) (n := phi27.degree) ∧
      (kummerMap ℚ phi27.degree isUnit_degree_phi27 a).toAdd = h1MuThree c := by
  refine (mem_unramifiedOutsideKummerCohomology_iff_exists isUnit_degree_phi27 ?_).1
    (h1MuThree_mem_unramifiedOutsideKummerCohomology τ hc)
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  rw [degree_phi27]
  exact_mod_cast three_notMem_of_ne_placeThree v hv

end TauTrack.ShaThreeDescent.Sha27Three
