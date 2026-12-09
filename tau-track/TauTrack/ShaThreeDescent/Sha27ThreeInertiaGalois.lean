module

public import TauTrack.ShaThreeDescent.Sha27ThreeInertiaLocal
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Local inertia fixing a Galois number field: the place is unramified

S56, Ш[3] batch (stage E3b). Let `E ⊆ Kˢ` be a finite Galois extension of the
number field `K`, `v` a finite place of `K` and `τ : Kˢ →ₐ[K] K_vˢ`. If the inertia group of `K_v`
maps into the fixing subgroup of `E` along `τ`, then `v` lies outside the ramified support of `E/K`,
and so every prime of `E` above `v` is unramified:

* E3a gives one `w | v` with `e(w | v) = 1`;
* `Gal(E/K)` acts transitively on the primes above `v`, so all of them have the same ramification
  index (Mathlib `Ideal.ramificationIdx_eq_of_isGaloisGroup`, for the Galois group of `𝓞 E` over
  `𝓞 K`, `IsGaloisGroup.of_isFractionRing`);
* a prime of the ramified support has a prime above it with `e > 1` (TauCeti
  `mem_ramifiedSupport_iff_exists`), and outside it every prime above is unramified (TauCeti
  `isUnramifiedAway_ramifiedSupport`).

This is the converse of TauCeti's
`IntermediateField.absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport` for Galois
`E`.

## Main results

* `notMem_ramifiedSupport_of_inertia_le`.
* `isUnramifiedAt_of_inertia_le`: every prime of `E` above `v` is unramified over `K`.
-/

@[expose] public section

open IsDedekindDomain NumberField TauCeti
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- **If local inertia fixes the Galois extension `E` along `τ`, `v` is outside its ramified
support.** -/
theorem notMem_ramifiedSupport_of_inertia_le
    (E : IntermediateField K (SeparableClosure K)) [NumberField E] [IsGalois K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (h : ∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
      absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup) :
    v ∉ TauCeti.NumberField.ramifiedSupport K E := by
  obtain ⟨w, hw, he⟩ := exists_ramificationIdx_eq_one_of_inertia_le v E τ h
  rw [TauCeti.NumberField.mem_ramifiedSupport_iff_exists]
  rintro ⟨⟨P, hP⟩, hlt⟩
  have := hP.1
  have := hP.2
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ K E
  have heq := Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal P w.asIdeal Gal(E/K)
  simp only at hlt
  omega

/-- **Every prime of `E` above `v` is unramified over `K`** when local inertia fixes `E`. -/
theorem isUnramifiedAt_of_inertia_le
    (E : IntermediateField K (SeparableClosure K)) [NumberField E] [IsGalois K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (h : ∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
      absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v (notMem_ramifiedSupport_of_inertia_le v E τ h) Q

end TauTrack.ShaThreeDescent.Sha27Three
