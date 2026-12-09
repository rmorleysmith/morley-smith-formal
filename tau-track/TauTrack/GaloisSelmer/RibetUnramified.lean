module

public import TauTrack.GaloisSelmer.RibetClass
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia

/-!
# The Ribet class is unramified outside `S`

Step 3 of the Galois strand, the condition away from `S` (`docs/S74-GALOIS-SELMER.md`). Let `K` be a
number field, `S` a set of finite places, `G_K = Gal(Kˢ/K)` and `G_{K,S}` the Galois group of the
maximal extension unramified outside `S` (TauCeti: `galoisGroupS`, `restrictionS`,
`inertiaOutsideSubgroup`, `ker_restrictionS_eq_inertiaOutsideSubgroup`).

* `descend`, `descend_apply`, `range_descend`: a hom trivial on the kernel of a surjection
  `π : G → H` factors through `H` (into any monoid, so into `M₂(O)`).
* `galRepS`: `ρ : G_K → M₂(O)` trivial on `inertiaOutsideSubgroup K S`, as a hom on `G_{K,S}`.
* **`ribet_class_unramifiedOutside`**: under the hypotheses of `ribet_lemma`, the nonzero class of
  `RibetClass.lean` lives on `G_{K,S}`: a cocycle of `G_{K,S}` with values in `k(ā/d̄)` and nonzero
  class in `H¹(G_{K,S}, k(ā/d̄))`, whose inflation is the extension function of the same lattice for
  `ρ` on `G_K`. This is the Selmer condition at every finite place outside `S` (unramified).
* `trivial_on_inertiaOutside_of_local`: the hypothesis follows from `ρ` killing local inertia at
  each `v ∉ S` along each embedding, when `ker ρ` is closed (TauCeti's
  `inertiaOutsideSubgroup_le_iff_of_isClosed`).

For a modular form `f` of level `N` and `ℓ`, `S = {ℓ, primes of N}`: `ρ_f` is unramified outside
`ℓN` (Deligne, cited). The conditions at `q ∣ N` and at `ℓ` are not here.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology IsDedekindDomain NumberField
open TauCeti TauCeti.RestrictedRamification
open scoped NumberField

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

/-! ## Descent along a surjection -/

section descend

variable {G H M : Type*} [Group G] [Group H] [Monoid M]

theorem eq_of_map_eq (ρ : G →* M) {π : G →* H} (hρ : ∀ g, π g = 1 → ρ g = 1) {x y : G}
    (hxy : π x = π y) : ρ x = ρ y := by
  have h1 : ρ (x * y⁻¹) = 1 := hρ _ (by rw [map_mul, map_inv, hxy, mul_inv_cancel])
  calc ρ x = ρ (x * y⁻¹ * y) := by rw [inv_mul_cancel_right]
    _ = ρ y := by rw [map_mul, h1, one_mul]

/-- `ρ` on `H`, when `ρ` is trivial on the kernel of a surjection `π : G → H`. -/
noncomputable def descend (π : G →* H) (hπ : Function.Surjective π) (ρ : G →* M)
    (hρ : ∀ g, π g = 1 → ρ g = 1) : H →* M where
  toFun h := ρ (Function.surjInv hπ h)
  map_one' := hρ _ (Function.surjInv_eq hπ 1)
  map_mul' h₁ h₂ := by
    rw [← map_mul]
    exact eq_of_map_eq ρ hρ (by
      rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ])

theorem descend_apply (π : G →* H) (hπ : Function.Surjective π) (ρ : G →* M)
    (hρ : ∀ g, π g = 1 → ρ g = 1) (g : G) : descend π hπ ρ hρ (π g) = ρ g :=
  eq_of_map_eq ρ hρ (Function.surjInv_eq hπ _)

theorem range_descend (π : G →* H) (hπ : Function.Surjective π) (ρ : G →* M)
    (hρ : ∀ g, π g = 1 → ρ g = 1) : Set.range (descend π hπ ρ hρ) = Set.range ρ := by
  ext m
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := hπ h
    exact ⟨g, (descend_apply π hπ ρ hρ g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨π g, descend_apply π hπ ρ hρ g⟩

end descend

/-! ## The Galois case -/

variable (K : Type u) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "G_K" => AbsoluteGaloisGroup K
local notation "G_KS" => galoisGroupS K (SeparableClosure K) S

/-- The restriction `G_K → G_{K,S}` as a monoid hom. -/
noncomputable abbrev resS : G_K →* G_KS := (restrictionS K (SeparableClosure K) S).toMonoidHom

theorem resS_surjective : Function.Surjective (resS K S) :=
  restrictionS_surjective K (SeparableClosure K) S

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem eq_one_of_resS_eq_one {ρ : G_K →* M₂} (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1)
    (g : G_K) (hg : resS K S g = 1) : ρ g = 1 := by
  refine hS g ?_
  rw [← ker_restrictionS_eq_inertiaOutsideSubgroup K S]
  exact hg

/-- `ρ` as a representation of `G_{K,S}`. -/
noncomputable def galRepS (ρ : G_K →* M₂) (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1) :
    G_KS →* M₂ :=
  descend (resS K S) (resS_surjective K S) ρ (eq_one_of_resS_eq_one K S hS)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem galRepS_resS (ρ : G_K →* M₂) (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1)
    (g : G_K) : galRepS K S ρ hS (resS K S g) = ρ g :=
  descend_apply _ _ _ _ g

/-- **Ribet's class lives on `G_{K,S}`.** Let `ρ : G_K → GL₂(O)` be trivial on the inertia
subgroup outside `S` (`ρ` unramified outside `S`), with upper-triangular reduction and
`b • E₀₁` in the `O`-span of `ρ(G_K)`. Then `ρ` descends to `ρ_S` on `G_{K,S}`, and some lattice
`P O²` gives a cocycle of `G_{K,S}` with values in `k(ā/d̄)` and nonzero class. Its inflation to
`G_K` is the extension function of the same lattice for `ρ`. -/
theorem ribet_class_unramifiedOutside (hϖ : Irreducible ϖ) (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1) (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0,
      ∃ (P : M₂) (σ : G_KS →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS K S g)) ∧
        ∃ z : cocycles₁ (charRep.{u} (extChar hϖ (galRepS K S ρ hS) hcS)), ⇑z = extFun σ ∧
          H1π (charRep.{u} (extChar hϖ (galRepS K S ρ hS) hcS)) z ≠ 0 := by
  have hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0 := fun h ↦ by
    obtain ⟨g, rfl⟩ := resS_surjective K S h
    rw [galRepS_resS]
    exact hc g
  have hspanS : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈
      Submodule.span O (Set.range (galRepS K S ρ hS)) := by
    rw [galRepS, range_descend]
    exact hspan
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0⟩ := ribet_class hϖ (galRepS K S ρ hS) hcS hb hspanS
  refine ⟨hcS, P, σ, hP, fun g ↦ ?_, z, hz, hz0⟩
  rw [← hρσ, galRepS_resS]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **From local inertia.** If `ρ` kills the local inertia subgroups at every finite `v ∉ S`
(along every embedding `Kˢ → K_vˢ`) and has closed kernel (for example `ρ` continuous to a `T₁`
target), then `ρ` is trivial on `inertiaOutsideSubgroup K S`. -/
theorem trivial_on_inertiaOutside_of_local (ρ : G_K →* M₂)
    (hcl : IsClosed (ρ.ker : Set G_K))
    (hloc : ∀ (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
        ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
          (g : AbsoluteGaloisGroup (v.adicCompletion K)),
          g ∈ TauCeti.separableClosureInertiaSubgroup (v.adicCompletion K) →
          ρ (TauCeti.absoluteGaloisGroupMap τ g) = 1) :
    ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1 := fun _g hg ↦
  (inertiaOutsideSubgroup_le_iff_of_isClosed K hcl).mpr
    (fun v hv τ g hg ↦ MonoidHom.mem_ker.mpr (hloc v hv τ g hg)) hg

end TauTrack.GaloisSelmer
