module

public import TauTrack.ShaThreeDescent.Sha27ThreeStrictChar
public import TauTrack.ShaThreeDescent.Sha27ThreeInertiaGalois
public import TauCeti.NumberTheory.NumberField.ExistsRamified

/-!
# `Sel_φ,{3} = 0`: no cubic character of `G_ℚ` is unramified everywhere

S56, Ш[3] batch (stage E4). Let `χ : G_ℚ → A` be a continuous homomorphism
to a discrete group that kills the image of every local inertia group `I_v ⊆ G_{ℚ_v}` along
`τ_v : G_{ℚ_v} → G_ℚ`. Then `χ = 1`:

* `H = ker χ` is open (so closed) and normal in `G_ℚ`. By Krull's Galois correspondence (Mathlib
  `InfiniteGalois.fixingSubgroup_fixedField`, `isOpen_iff_finite`, `normal_iff_isGalois`), its
  fixed field `E ⊆ ℚˢ` is a finite Galois extension of `ℚ` with `Fix(E) = H`.
* Inertia at `v` maps into `H = Fix(E)`, so no prime of `E` above `v` ramifies (E3b,
  `isUnramifiedAt_of_inertia_le`).
* By Minkowski's theorem, a number field unramified at every prime has degree 1 (Mathlib
  `NumberField.exists_not_isUnramifiedAt_int`, in TauCeti's relative form
  `NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn` with base `ℚ`). So `E = ℚ`,
  `H = Fix(ℚ) = G_ℚ` and `χ = 1`.

For `φ = phi27`, stage E2 reads a class `c` of the strict Selmer group `Sel_φ,{3}` as such a
character `χ_c : G_ℚ → E[φ] ≅ ℤ/3` (`strictChar_apply_inertia`). So `χ_c = 1` and `c = 0`.

Worked example: the cyclic cubic field `ℚ(ζ₉)⁺ = ℚ(2cos(2π/9))` has discriminant `81 = 3⁴`; its
character kills inertia at every prime but 3, and fails at 3. This is why the Selmer group must be
strict at 3 for the argument to close: the relaxed group `Sel_φ^{3}` can contain such a class.

## Main results

* `eq_one_of_forall_inertia`: an everywhere unramified character of `G_ℚ` is trivial.
* `strictSelmer_eq_bot`: **`Sel_φ,{3} = 0`**.
-/

@[expose] public section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-- **A continuous character of `G_ℚ` killing every local inertia group is trivial** (Minkowski). -/
theorem eq_one_of_forall_inertia {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) A)
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (h : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (g : AbsoluteGaloisGroup (v.adicCompletion ℚ)),
      g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ) →
        χ (absoluteGaloisGroupMap (τ v) g) = 1) :
    χ = 1 := by
  let H : Subgroup (AbsoluteGaloisGroup ℚ) := (χ : AbsoluteGaloisGroup ℚ →* A).ker
  have hHo : IsOpen (H : Set (AbsoluteGaloisGroup ℚ)) :=
    (isOpen_discrete ({1} : Set A)).preimage χ.continuous
  have hHc : IsClosed (H : Set (AbsoluteGaloisGroup ℚ)) := Subgroup.isClosed_of_isOpen H hHo
  let E := IntermediateField.fixedField H
  have hfix : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hfin : FiniteDimensional ℚ E := (InfiniteGalois.isOpen_iff_finite E).1 (by
    rw [hfix]
    exact hHo)
  have hgal : IsGalois ℚ E := (InfiniteGalois.normal_iff_isGalois E).1 (by
    rw [hfix]
    exact MonoidHom.normal_ker _)
  have : NumberField E := { to_finiteDimensional := hfin }
  have hunr : ∀ q : Ideal (𝓞 ℚ), q.IsPrime → q ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 E) q := by
    intro q hq hne P hP hPq
    exact isUnramifiedAt_of_inertia_le ⟨q, hq, hne⟩ E (τ ⟨q, hq, hne⟩)
      (fun g hg ↦ by rw [hfix]; exact h _ g hg) P
  have h1 := NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn (F := ℚ) (M := E)
    (Module.finrank_self ℚ) hunr
  have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
  have htop : H = ⊤ := by rw [← hfix, hbot, IntermediateField.fixingSubgroup_bot]
  ext g
  have hg : g ∈ H := htop ▸ Subgroup.mem_top g
  exact hg

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ,{3} = 0`**: the strict Selmer group of `phi27` at 3 is trivial. -/
theorem strictSelmer_eq_bot : strictSelmer τ = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  have h1 := eq_one_of_forall_inertia (Additive.toMul (strictChar c)) (fun v ↦ τ (.inl v))
    (fun v _ hg ↦ strictChar_apply_inertia hc v hg)
  rw [AddSubgroup.mem_bot]
  apply strictChar.injective
  rw [map_zero]
  exact congrArg Additive.ofMul h1

end TauTrack.ShaThreeDescent.Sha27Three
