module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange

/-!
# Local inertia fixing a number field forces an unramified place

S56, Ш[3] batch (stage E3a). Let `K` be a number field, `v` a finite place,
`τ : Kˢ →ₐ[K] K_vˢ` an embedding of separable closures and `E ⊆ Kˢ` a finite subextension. TauCeti
proves that away from the ramified support of `E`, the local inertia group `I_v ⊆ G_{K_v}` maps
into the fixing subgroup of `E` along `τ`
(`IntermediateField.absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport`). This file
proves a converse: **if `I_v` maps into the fixing subgroup of `E`, some place `w | v` of `E` is
unramified over `K`.**

* TauCeti's `exists_algHom_adicCompletion_eq` extends `τ|_E : E → K_vˢ` to a `K_v`-embedding
  `τ' : E_w → K_vˢ` of a completion of `E` above `v`; it factors through `K_v ⊗[K] E ≅ ∏_{u | v} E_u`.
  The same proof shows more (`exists_algHom_adicCompletion_eq_and_fixes`): every `K_v`-endomorphism of
  `K_vˢ` fixing `τ(E)` fixes `τ'(E_w)`, since `τ'(E_w)` is spanned over `K_v` by `τ(E)`.
* An inertia element `g` acts on `τ(E)` through `absoluteGaloisGroupMap τ g ∈ Fix(E)`, so it fixes
  `τ(E)`, hence `τ'(E_w)`. So `I_v` fixes the local field `τ'(E_w)`, which is therefore unramified
  over `K_v` (TauCeti `separableClosureInertiaSubgroup_le_fixingSubgroup_iff`), and so is `E_w`.
* The local ramification index of `E_w / K_v` is `e(w | v)` (TauCeti
  `ramificationIndex_adicCompletion`), so `e(w | v) = 1`.

The first lemma reproduces TauCeti's proof of `exists_algHom_adicCompletion_eq` (Apache 2.0, the
Tau Ceti contributors) with the additional conclusion.

## Main results

* `exists_algHom_adicCompletion_eq_and_fixes`.
* `exists_ramificationIdx_eq_one_of_inertia_le`: some `w | v` has `e(w | v) = 1`.
-/

@[expose] public section

open IsDedekindDomain NumberField TauCeti
open scoped TensorProduct NumberField AdicCompletionExtension

namespace TauTrack.ShaThreeDescent.Sha27Three

open IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))

attribute [local instance] Fintype.ofFinite in
/-- **An embedding of `L` into a `K_v`-domain extends to a completion `L_w`, and whatever fixes the
image of `L` fixes the image of `L_w`.** -/
theorem exists_algHom_adicCompletion_eq_and_fixes {M : Type*} [CommRing M] [IsDomain M]
    [Algebra K M] [Algebra (v.adicCompletion K) M] [IsScalarTower K (v.adicCompletion K) M]
    (φ : L →ₐ[K] M) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal)
      (φ' : w.adicCompletion L →ₐ[v.adicCompletion K] M),
      (∀ x : L, φ x = φ' (algebraMap L (w.adicCompletion L) x)) ∧
      ∀ g : M →ₐ[v.adicCompletion K] M, (∀ x : L, g (φ x) = φ x) →
        ∀ y, g (φ' y) = φ' y := by
  classical
  let ℓ := Algebra.TensorProduct.lift (Algebra.ofId (v.adicCompletion K) M) φ
    fun _ _ ↦ .all _ _
  let f := ℓ.comp (v.adicCompletionSemilocalEquiv K (𝓞 L) L).symm.toAlgHom
  -- `f` takes values fixed by any `g` fixing `φ(L)`.
  have hfixf : ∀ g : M →ₐ[v.adicCompletion K] M, (∀ x : L, g (φ x) = φ x) → ∀ t, g (f t) = f t := by
    intro g hg t
    change g (ℓ ((v.adicCompletionSemilocalEquiv K (𝓞 L) L).symm t)) =
      ℓ ((v.adicCompletionSemilocalEquiv K (𝓞 L) L).symm t)
    generalize (v.adicCompletionSemilocalEquiv K (𝓞 L) L).symm t = s
    induction s using TensorProduct.inductionOn with
    | tmul a x =>
      rw [Algebra.TensorProduct.lift_tmul, map_mul, hg]
      simp
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  let e (i : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) :
      (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
        w.val.adicCompletion L := Function.update 1 i 0
  have he (i) : e i + Pi.single i 1 = 1 := funext fun j ↦ by
    by_cases h : j = i
    · subst h
      simp [e]
    · simp [e, h]
  obtain ⟨i, hi⟩ : ∃ i, f (e i) = 0 := by
    have H : ∏ i, e i = 0 := funext fun j ↦ by
      rw [Finset.prod_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e])
    have := congrArg f H
    rw [map_prod, map_zero] at this
    simpa using Finset.prod_eq_zero_iff.1 this
  have hi1 : f (Pi.single i 1) = 1 := by
    have := congrArg f (he i)
    rwa [map_add, hi, zero_add, map_one] at this
  have hf (x) : f x = f (Pi.single i (x i)) := by
    have hx : x * Pi.single i 1 = Pi.single i (x i) := funext fun j ↦ by
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    rw [← hx, map_mul, hi1, mul_one]
  let φ' : i.val.adicCompletion L →ₐ[v.adicCompletion K] M :=
    AlgHom.ofLinearMap (f.toLinearMap.comp (LinearMap.single (v.adicCompletion K)
      (fun w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} ↦
        w.val.adicCompletion L) i)) hi1
      (fun x y ↦ by simp [Pi.single_mul])
  refine ⟨i.val, i.property, φ', fun x ↦ ?_, fun g hg y ↦ hfixf g hg _⟩
  have : φ x = f (fun w ↦ algebraMap L (w.val.adicCompletion L) x) := by
    simp [f, ℓ, v.adicCompletionSemilocalEquiv_symm_algebraMap (K := K) (B := 𝓞 L) (L := L) x]
  rw [this, hf]
  rfl

/-- **If local inertia fixes `E` along `τ`, some place `w | v` of `E` has `e(w | v) = 1`.** -/
theorem exists_ramificationIdx_eq_one_of_inertia_le
    (E : IntermediateField K (SeparableClosure K)) [NumberField E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (h : ∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
      absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (_ : w.asIdeal.LiesOver v.asIdeal),
      w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨w, hw, φ', -, hfix⟩ := exists_algHom_adicCompletion_eq_and_fixes v
    (τ.comp (IsScalarTower.toAlgHom K E (SeparableClosure K)))
  refine ⟨w, hw, ?_⟩
  have hinert : separableClosureInertiaSubgroup (v.adicCompletion K) ≤
      φ'.fieldRange.fixingSubgroup := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    refine hfix (g : SeparableClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K] _).toAlgHom
      (fun x ↦ ?_) y
    change g (τ (x : SeparableClosure K)) = τ (x : SeparableClosure K)
    rw [← absoluteGaloisGroupMap_commutes]
    congr 1
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (h g hg) x x.2
  have : Module.Finite (v.adicCompletion K) (w.adicCompletion E) :=
    finite_of_valuativeExtension _ _
  have : Module.Finite (v.adicCompletion K) φ'.fieldRange :=
    Module.Finite.equiv φ'.equivFieldRange.toLinearEquiv
  let _ := finiteIntermediateFieldValuativeRel (v.adicCompletion K)
    (SeparableClosure (v.adicCompletion K)) φ'.fieldRange
  let _ := finiteIntermediateFieldTopology (v.adicCompletion K)
    (SeparableClosure (v.adicCompletion K)) φ'.fieldRange
  have := finiteIntermediateField_isNonarchimedeanLocalField (v.adicCompletion K)
    (SeparableClosure (v.adicCompletion K)) φ'.fieldRange
  have := finiteIntermediateField_valuativeExtension (v.adicCompletion K)
    (SeparableClosure (v.adicCompletion K)) φ'.fieldRange
  have : IsUnramified (v.adicCompletion K) φ'.fieldRange :=
    (separableClosureInertiaSubgroup_le_fixingSubgroup_iff φ'.fieldRange).1 hinert
  have : IsUnramified (v.adicCompletion K) (w.adicCompletion E) :=
    IsUnramified.of_algEquiv φ'.equivFieldRange.symm
  rw [← ramificationIndex_adicCompletion (K := K) (L := E) (B := 𝓞 E) v w]
  exact IsUnramified.ramificationIndex_eq_one

end TauTrack.ShaThreeDescent.Sha27Three
