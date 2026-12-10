module

public import TauTrack.ShaThreeDescent.Sha27ThreeRelaxedClass

/-!
# The strict `φ`-Selmer group at 3 is unramified everywhere

S56, Ш[3] batch (stage E1). Let `Sel_φ,{3}` be the `φ`-Selmer group of
`φ = phi27 : E → E'` (27a3 → 27a1) made strict at the place 3 (TauCeti's
`SelmerStructure.strictAt` at `Sum.inl '' {placeThree}`): the classes of `Sel_φ` whose restriction
to `ℚ₃` vanishes. Every such class restricts to an unramified class at *every* prime `v`:

* at `v ≠ 3`, `E = 27a3` has good reduction (`Δ = −3³`) and `deg φ = 3` is a unit in the residue
  field, so the local Kummer condition lies in the unramified subgroup (TauCeti
  `localKummerCondition_le_unramifiedKerCohomology`, Silverman X.4);
* at `v = 3` the restriction is `0`.

Stage E2 reads such a class as a cubic character of `G_ℚ` trivial on every local inertia group, and
E3–E4 conclude with Minkowski's theorem that it is trivial.

## Main results

* `strictSelmer`: `Sel_φ,{3}`.
* `kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer`: unramified at every prime.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ,{3}`**: the `φ`-Selmer group of `phi27` strict at the place 3. -/
noncomputable abbrev strictSelmer :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff) :=
  ((phi27.selmerStructure τ).strictAt
    (Sum.inl '' ({placeThree} : Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup

variable {τ}

theorem degree_phi27_ne_zero_residueField (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∉ v.asIdeal) :
    ((phi27.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
  rw [degree_baseChange_phi27, Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
  exact_mod_cast hv

/-- A class of `Sel_φ,{3}` restricts to `0` at `ℚ₃`. -/
theorem kerRes_placeThree_eq_zero_of_mem_strictSelmer
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff} (hc : c ∈ strictSelmer τ) :
    phi27.kerRes (L := placeThree.adicCompletion ℚ) (τ (.inl placeThree)) c = 0 := by
  rw [SelmerStructure.mem_selmerGroup_strictAt_iff] at hc
  have h := hc.2 (.inl placeThree) ⟨placeThree, rfl, rfl⟩
  rwa [Isogeny.selmerStructure_localization] at h

/-- **A class of `Sel_φ,{3}` restricts to an unramified class at every prime `v`.** -/
theorem kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27).KerCoeff} (hc : c ∈ strictSelmer τ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    phi27.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (phi27.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  by_cases hv : v = placeThree
  · subst hv
    rw [kerRes_placeThree_eq_zero_of_mem_strictSelmer hc]
    exact zero_mem _
  · have h3 := three_notMem_of_ne_placeThree v hv
    let _ := isIntegral_E27Q_adicCompletion v
    have := isElliptic_integralModel_E27Q_of_notMem v h3
    rw [SelmerStructure.mem_selmerGroup_strictAt_iff, ← phi27.selmerGroup_def τ] at hc
    have hloc := (phi27.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc.1
      (.inl v)
    exact (phi27.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
      (degree_phi27_ne_zero_residueField v h3) hloc

end TauTrack.ShaThreeDescent.Sha27Three
