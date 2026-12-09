module

public import TauTrack.ShaThreeDescent.Sha27ThreeRelaxed

/-!
# The class `ε_*⁻¹ κ(3)` at the primes `v ≠ 3`

S56, Ш[3] batch (stage B2b). Let `κ(3) ∈ H¹(ℚ, μ₃)` be the Kummer class of 3 and
`x₃ = ε_*⁻¹ κ(3) ∈ H¹(ℚ, E'[φ̂])` the class matching it under B1a's `ε : E'[φ̂] ≅ μ₃`. At every prime
`v ≠ 3` of `𝓞 ℚ`, `x₃` satisfies the local condition of the `φ̂`-Selmer structure:

* `κ(3)` is unramified at `v` (`3` is a `v`-adic unit; TauCeti
  `kummerMap_mem_unramifiedOutsideKummerCohomology_iff` with B1d's `[3] ∈ ℚ({3}, 3)`);
* B1b's square, read with `ε⁻¹` and the bijective base change `μ₃(ℚˢ) → μ₃(ℚ_vˢ)`, carries this to
  `x₃`: its restriction to `ℚ_v` is unramified;
* both 27a1 (`Δ = −3⁹`) and 27a3 (`Δ = −3³`) have good reduction at `v` and `3 ∉ v`, so the local
  condition there *is* the unramified subgroup (TauCeti
  `localKummerCondition_eq_unramifiedKerCohomology`, Silverman X.4).

## Main results

* `muThreeInv`, `h1MuThree_symm_apply`: `ε⁻¹` and `ε_*⁻¹ = (ε⁻¹)_*`.
* `kummerCoeffBaseChange_bijective`: `μ_n(Kˢ) → μ_n(Lˢ)` is bijective.
* `isElliptic_integralModel_E27Q_of_notMem`: good reduction of 27a3 at `v ∤ 3`.
* `classThree`, `kerRes_classThree_mem_localKummerCondition`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### `ε⁻¹` -/

/-- **`ε⁻¹ : μ₃ → E'(ℚˢ)[φ̂]`**, `G_ℚ`-equivariant. -/
noncomputable def muThreeInv :
    KummerCoeff ℚ phi27.degree →+[AbsoluteGaloisGroup ℚ] (Hom.ofIsogeny phi27.dual).KerCoeff :=
  { (AddEquiv.ofBijective muThree.toAddMonoidHom
      (weilDualAt_bijective phi27 isUnit_degree_phi27 kerGen (smul_kerCoeff_phi27 · kerGen)
        zmultiples_kerGen)).symm.toAddMonoidHom with
    map_smul' := AddEquiv.symm_map_smul_of_map_smul _ fun σ Q ↦ muThree.map_smul σ Q }

theorem h1MuThree_symm_apply (y : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ phi27.degree)) :
    h1MuThree.symm y = explicitCoeff1 _ _ muThreeInv continuous_of_discreteTopology y := by
  unfold h1MuThree h1WeilDualAt
  rw [explicitCoeff1Equiv_symm_apply]
  refine congrArg (fun f : KummerCoeff ℚ phi27.degree →+[AbsoluteGaloisGroup ℚ]
      (Hom.ofIsogeny phi27.dual).KerCoeff ↦
    explicitCoeff1 _ _ f continuous_of_discreteTopology y) ?_
  ext x
  rfl

/-- **`μ_n(Kˢ) → μ_n(Lˢ)` is bijective** when `n` is invertible in both fields. -/
theorem kummerCoeffBaseChange_bijective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {n : ℕ} (hn : IsUnit (n : K))
    (hnL : IsUnit (n : L)) : Function.Bijective (kummerCoeffBaseChange n τ) := by
  have hinj : Function.Injective (kummerCoeffBaseChange n τ) := fun x y h ↦ by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have := congrArg (fun z ↦ ((z.toMul : (SeparableClosure L)ˣ) : SeparableClosure L)) h
    simp only [toMul_kummerCoeffBaseChange, Units.coe_map, MonoidHom.coe_ofClass] at this
    exact τ.injective this
  have : NeZero n := ⟨fun h ↦ by simp [h] at hn⟩
  have : Finite (KummerCoeff L n) :=
    Finite.of_equiv _ (kummerCoeffAddEquivZMod hnL).symm.toEquiv
  refine hinj.bijective_of_nat_card_le ?_
  rw [natCard_kummerCoeff hn, natCard_kummerCoeff hnL]

/-! ### Good reduction of 27a3 away from 3 -/

theorem isIntegral_E27Q_adicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsIntegral 𝒪[v.adicCompletion ℚ] (E27Q.baseChange (v.adicCompletion ℚ)) :=
  isIntegral_of_exists_lift _ ⟨0, by simp [E27Q, curve27a3]⟩ ⟨0, by simp [E27Q, curve27a3]⟩
    ⟨1, by simp [E27Q, curve27a3]⟩ ⟨0, by simp [E27Q, curve27a3]⟩
    ⟨0, by simp [E27Q, curve27a3]⟩

/-- **27a3 has good reduction at every `v ∤ 3`**: `Δ = −3³` is a unit there. -/
theorem isElliptic_integralModel_E27Q_of_notMem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∉ v.asIdeal) :
    letI := isIntegral_E27Q_adicCompletion v
    (integralModel 𝒪[v.adicCompletion ℚ] (E27Q.baseChange (v.adicCompletion ℚ))).IsElliptic := by
  let _ := isIntegral_E27Q_adicCompletion v
  have hΔ' : v.valuation ℚ E27Q.Δ = 1 := by
    have h1 : E27Q.Δ = algebraMap (𝓞 ℚ) ℚ (-3 ^ 3) := by
      show (curve27a3.map (algebraMap ℤ ℚ)).Δ = _
      rw [map_Δ, Δ_curve27a3]
      simp only [map_neg, map_pow, map_ofNat]
      norm_num
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    rw [neg_mem_iff] at h
    exact hv (v.isPrime.mem_of_pow_mem 3 h)
  rw [isElliptic_iff]
  exact (isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 ℚ) v
    (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'

/-! ### Transport of unramified Kummer classes into `H¹(K, E₁[ψ])` -/

/-- **If `κ` restricts to an unramified class at `L`, so does `f_* κ`**, for an equivariant
`f : μ_n → E₁[ψ]` over `K`; stated with `kerRes` and `unramifiedKerCohomology` so that it can be
applied at a completion without re-elaborating the coefficient modules. -/
theorem kerRes_explicitCoeff1_mem_unramifiedKerCohomology {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (ψ : Isogeny W₁.toAffine W₂.toAffine) (L : Type*) [Field L] [Algebra K L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {n : ℕ} (hn : IsUnit (n : K))
    (hnL : IsUnit (n : L)) (f : KummerCoeff K n →+[AbsoluteGaloisGroup K] (Hom.ofIsogeny ψ).KerCoeff)
    {y : H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)}
    (hy : explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ) y ∈
        unramifiedH1 L (KummerCoeff L n)) :
    ψ.kerRes τ (explicitCoeff1 _ _ f continuous_of_discreteTopology y) ∈
      (ψ.baseChange L).unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1]
  exact explicitMap1_explicitCoeff1_mem_unramifiedH1 L (absoluteGaloisGroupMap τ)
    (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange_smul n τ)
    (kummerCoeffBaseChange_bijective τ hn hnL) (ψ.kerCoeffBaseChange τ)
    (ψ.kerCoeffBaseChange_smul τ) f hy

/-! ### The class `x₃ = ε_*⁻¹ κ(3)` -/

/-- **`x₃ = ε_*⁻¹ κ(3)`**, the class of `H¹(ℚ, E'[φ̂])` matching the Kummer class of 3. -/
noncomputable def classThree : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff :=
  h1MuThree.symm (kummerMap ℚ phi27.degree isUnit_degree_phi27 threeUnit).toAdd

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- `κ(3)` is unramified at every prime `v ≠ 3`. -/
theorem kummerMap_three_mem_unramifiedOutside :
    (kummerMap ℚ phi27.degree isUnit_degree_phi27 threeUnit).toAdd ∈
      unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v)) {placeThree}
        phi27.degree := by
  rw [kummerMap_mem_unramifiedOutsideKummerCohomology_iff]
  · have h := mk_three_pow_mem_selmerGroup 1
    rw [pow_one] at h
    rw [degree_phi27]
    exact h
  · intro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [degree_phi27]
    exact_mod_cast three_notMem_of_ne_placeThree v hv

/-- `(ε⁻¹)_* κ(3)` restricts to an unramified class at every prime `v ≠ 3`. -/
theorem kerRes_explicitCoeff1_kummerMap_three_mem_unramified (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ≠ placeThree) :
    phi27.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v))
      (explicitCoeff1 _ _ muThreeInv continuous_of_discreteTopology
        (kummerMap ℚ phi27.degree isUnit_degree_phi27 threeUnit).toAdd) ∈
      (phi27.dual.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  have hur := (mem_unramifiedOutsideKummerCohomology_iff.1
    (kummerMap_three_mem_unramifiedOutside τ)) v (by simpa using hv)
  have hnL : IsUnit ((phi27.degree : ℕ) : v.adicCompletion ℚ) := by
    rw [degree_phi27]; exact IsUnit.mk0 _ (by norm_num)
  exact kerRes_explicitCoeff1_mem_unramifiedKerCohomology phi27.dual (v.adicCompletion ℚ)
    (τ (.inl v)) isUnit_degree_phi27 hnL muThreeInv hur

/-- The same class satisfies the local Kummer condition at `v ≠ 3`, which there is the unramified
subgroup (good reduction of both curves, `3 ∉ v`). -/
theorem kerRes_explicitCoeff1_kummerMap_three_mem_localKummerCondition
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ placeThree) :
    phi27.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v))
      (explicitCoeff1 _ _ muThreeInv continuous_of_discreteTopology
        (kummerMap ℚ phi27.degree isUnit_degree_phi27 threeUnit).toAdd) ∈
      (phi27.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  have h3 := three_notMem_of_ne_placeThree v hv
  let _ := isIntegral_E27Q'_adicCompletion v
  have := isElliptic_integralModel_E27Q'_of_notMem v h3
  let _ := isIntegral_E27Q_adicCompletion v
  have := isElliptic_integralModel_E27Q_of_notMem v h3
  rw [(phi27.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_eq_unramifiedKerCohomology
    (by
      rw [degree_baseChange_dual_phi27]
      intro h
      exact h3 (by exact_mod_cast
        (IsDedekindDomain.HeightOneSpectrum.natCast_residueField_adicCompletion_eq_zero_iff
          (K := ℚ) (v := v) (n := 3)).mp (by exact_mod_cast h)))]
  exact kerRes_explicitCoeff1_kummerMap_three_mem_unramified τ v hv

/-- **`x₃` satisfies the `φ̂`-Selmer local condition at every prime `v ≠ 3`.** (Kept as three
declarations: in one proof the kernel's check of the combined rewrites exhausts memory.) -/
theorem kerRes_classThree_mem_localKummerCondition (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ≠ placeThree) :
    phi27.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) classThree ∈
      (phi27.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  rw [classThree, h1MuThree_symm_apply]
  exact kerRes_explicitCoeff1_kummerMap_three_mem_localKummerCondition τ v hv

end TauTrack.ShaThreeDescent.Sha27Three
