module

public import TauTrack.ShaThreeDescent.Sha27ThreeSelmerDual
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison

/-!
# The `φ̂`-Selmer group of 27a1 relaxed at 3 has at most three classes

S56, Ш[3] batch (stage B2a). Let `Sel_φ̂^{3}` be the `φ̂`-Selmer group with the
local condition at the place 3 dropped (TauCeti's `SelmerStructure.relaxedAt` at
`Sum.inl '' {placeThree}`). The argument of B1c used only the local conditions at the primes
`v ≠ 3`, so it applies to `Sel_φ̂^{3}` as it stands: `ε_*` sends a relaxed class to the Kummer class of
some `a` with `[a] ∈ ℚ({3}, 3)`, and by B1d that is the Kummer class of `3^k`, `k < 3`. Since `ε_*`
is injective, `Sel_φ̂^{3}` has at most the three classes `ε_*⁻¹ κ(1), ε_*⁻¹ κ(3), ε_*⁻¹ κ(9)`; in
particular it is finite, which the orthogonality bound of stage F needs (a relative index of an
infinite group would be `0`).

## Main results

* `relaxedSelmerDual`: `Sel_φ̂^{3}`.
* `kerRes_mem_localKummerCondition_of_mem_relaxedSelmerDual`: the local conditions at `v ≠ 3`.
* `h1MuThree_mem_range_of_mem_relaxedSelmerDual`: `ε_* c = κ(3^k)` for some `k < 3`.
* `natCard_relaxedSelmerDual_le`: `#Sel_φ̂^{3} ≤ 3`; `finite_relaxedSelmerDual`.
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

/-- **`Sel_φ̂^{3}`**: the `φ̂`-Selmer group of `phi27` relaxed at the place 3. -/
noncomputable abbrev relaxedSelmerDual :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff) :=
  ((phi27.dual.selmerStructure τ).relaxedAt
    (Sum.inl '' ({placeThree} : Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup

variable {τ}

/-- A relaxed class satisfies the local Kummer condition at every prime `v ≠ 3`. -/
theorem kerRes_mem_localKummerCondition_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ placeThree) :
    phi27.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (phi27.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff] at hc
  have h := hc (.inl v) (by
    rintro ⟨w, hw, hwv⟩
    exact hv ((Sum.inl_injective hwv).symm.trans hw))
  rwa [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition] at h

/-- **`ε_*` sends a relaxed class to a Kummer class unramified outside 3.** -/
theorem h1MuThree_mem_unramifiedOutsideKummerCohomology_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) :
    h1MuThree c ∈ unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v))
      {placeThree} phi27.degree := by
  rw [mem_unramifiedOutsideKummerCohomology_iff]
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  have h3 := three_notMem_of_ne_placeThree v hv
  let _ := isIntegral_E27Q'_adicCompletion v
  have := isElliptic_integralModel_E27Q'_of_notMem v h3
  have hur := (phi27.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
    (degree_dual_phi27_ne_zero_residueField v h3)
    (kerRes_mem_localKummerCondition_of_mem_relaxedSelmerDual hc v hv)
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1] at hur
  rw [h1WeilDualAt_apply]
  exact explicitMap1_explicitCoeff1_mem_unramifiedH1 (v.adicCompletion ℚ)
    (absoluteGaloisGroupMap (τ (.inl v))) (phi27.dual.kerCoeffBaseChange (τ (.inl v)))
    (phi27.dual.kerCoeffBaseChange_smul (τ (.inl v)))
    (kerCoeffBaseChange_dual_phi27_bijective (v.adicCompletion ℚ) (τ (.inl v)))
    (kummerCoeffBaseChange phi27.degree (τ (.inl v)))
    (kummerCoeffBaseChange_smul phi27.degree (τ (.inl v))) muThree hur

/-- **`ε_* c = κ(3^k)` with `k < 3`** for a relaxed class `c`. -/
theorem h1MuThree_mem_range_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) :
    ∃ k : Fin 3, h1MuThree c =
      (kummerMap ℚ phi27.degree isUnit_degree_phi27 (threeUnit ^ (k : ℕ))).toAdd := by
  obtain ⟨a, ha, hac⟩ := (mem_unramifiedOutsideKummerCohomology_iff_exists isUnit_degree_phi27
    (fun v hv ↦ by
      rw [Set.mem_singleton_iff] at hv
      rw [degree_phi27]
      exact_mod_cast three_notMem_of_ne_placeThree v hv)).1
    (h1MuThree_mem_unramifiedOutsideKummerCohomology_of_mem_relaxedSelmerDual hc)
  rw [degree_phi27] at ha
  obtain ⟨k, hk, d, hd⟩ := exists_eq_three_pow_mul_cube_of_mem_selmerGroup ha
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [← hac]
  have ha' : a = threeUnit ^ k * d ^ phi27.degree := by
    rw [degree_phi27]; ext; simpa using hd
  have hd3 : kummerMap ℚ phi27.degree isUnit_degree_phi27 (d ^ phi27.degree) = 1 :=
    (kummerMap_eq_one_iff _ _).2 ⟨d, rfl⟩
  rw [ha', map_mul, hd3, mul_one]

/-- **`#Sel_φ̂^{3} ≤ 3`.** -/
theorem natCard_relaxedSelmerDual_le : Nat.card (relaxedSelmerDual τ) ≤ 3 := by
  let f : Fin 3 → H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff := fun k ↦
    h1MuThree.symm (kummerMap ℚ phi27.degree isUnit_degree_phi27 (threeUnit ^ (k : ℕ))).toAdd
  have hsub : ((relaxedSelmerDual τ : AddSubgroup _) : Set _) ⊆ Set.range f := by
    intro c hc
    obtain ⟨k, hk⟩ := h1MuThree_mem_range_of_mem_relaxedSelmerDual hc
    exact ⟨k, by simp only [f, ← hk, AddEquiv.symm_apply_apply]⟩
  calc Nat.card (relaxedSelmerDual τ)
      = Nat.card ((relaxedSelmerDual τ : AddSubgroup _) : Set _) := rfl
    _ ≤ Nat.card (Set.range f) := Nat.card_mono (Set.finite_range f) hsub
    _ ≤ Nat.card (Fin 3) := Finite.card_range_le f
    _ = 3 := Nat.card_fin 3

theorem finite_relaxedSelmerDual : Finite (relaxedSelmerDual τ) := by
  let f : Fin 3 → H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff := fun k ↦
    h1MuThree.symm (kummerMap ℚ phi27.degree isUnit_degree_phi27 (threeUnit ^ (k : ℕ))).toAdd
  have hsub : ((relaxedSelmerDual τ : AddSubgroup _) : Set _) ⊆ Set.range f := by
    intro c hc
    obtain ⟨k, hk⟩ := h1MuThree_mem_range_of_mem_relaxedSelmerDual hc
    exact ⟨k, by simp only [f, ← hk, AddEquiv.symm_apply_apply]⟩
  exact ((Set.finite_range f).subset hsub).to_subtype

end TauTrack.ShaThreeDescent.Sha27Three
