module

public import TauTrack.GaloisSelmer.RibetLocal
public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauTrack.GaloisSelmer.RibetUnramified

/-!
# The Ribet class at a prime of the level, on TauCeti's local Galois groups

Step 3 (b) of S74, with TauCeti's local Galois theory: `inertiaSubgroup`, `wildInertiaSubgroup`,
`IsArithFrobeniusLift`, the tame quotient and its Iwasawa relation
`toTameQuotient_mul_toTameQuotient_mul_inv` (`σ τ σ⁻¹ = τ^q`, Neukirch–Schmidt–Wingberg (7.5.2)).

* **`map_frob_conj_eq_pow`**: a hom trivial on wild inertia satisfies `ρ(σ τ σ⁻¹) = ρ(τ)^q` for an
  arithmetic Frobenius lift `σ` and `τ` in inertia.
* **`ribet_class_unramified_at_place`** (and `_swap_`): for a decomposition map
  `ι : G_{K_v} → G` with `ρ ∘ ι` trivial on wild inertia and unipotent on inertia, and
  `ψ(ι σ_F) ≠ q`, the nonzero Ribet class vanishes on `ι(I_v)`.
* `natCast_pow_three_ne_self`, `inv_pow_three_eq_self_iff`, **`examples_at_level`**: for `ψ = χ̄³`,
  `ψ(Frob_q) = q³ ≠ q` iff `ℓ ∤ q³ − q`. This holds for `(q, ℓ) = (5, 13)` and `(11, 61)`, so the `χ̄³`
  classes of `5.4.a.a` and `11.4.a.a` are unramified at `q`. For `ψ = χ̄⁻³`, `q⁻³ = q` iff `q⁴ = 1`.
  That is the condition `ℓ ∣ q⁴ − 1` under which `1 ⊕ χ̄³` arises at level `q` (Billerey–Menares,
  case `N^k ≡ 1`, arXiv:1309.3717). So the criterion is silent for that class exactly when the
  congruence exists.
* `decompMap`, **`ribet_class_unramified_outside_and_at`**: on `G_K` for a number field `K`, one
  lattice whose nonzero class vanishes on inertia outside `S` and on the inertia group at `v`.

The hypotheses on `ρ` at `v` (wild inertia trivial, inertia unipotent) are the Steinberg shape of
`ρ_f` at `q ∥ N`, cited (Carayol); they are not proved here.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology IsDedekindDomain NumberField
open TauCeti ValuativeRel
open scoped NumberField

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

/-! ## The tame relation for a representation trivial on wild inertia -/

section tame

variable {Kv : Type u} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
  [IsNonarchimedeanLocalField Kv]

/-- If `ρ` kills wild inertia, an arithmetic Frobenius lift acts on `ρ(I)` by `q`-th powers
(TauCeti's Iwasawa relation `σ τ σ⁻¹ = τ ^ q` in the tame quotient). -/
theorem map_frob_conj_eq_pow {M : Type*} [Monoid M] (ρ : Field.absoluteGaloisGroup Kv →* M)
    (hw : ∀ g ∈ wildInertiaSubgroup Kv, ρ g = 1) {σ τ : Field.absoluteGaloisGroup Kv}
    (hσ : IsArithFrobeniusLift Kv σ) (hτ : τ ∈ inertiaSubgroup Kv) :
    ρ (σ * τ * σ⁻¹) = ρ τ ^ Nat.card 𝓀[Kv] := by
  rw [← map_pow]
  refine eq_of_map_eq ρ (π := (toTameQuotient Kv).toMonoidHom)
    (fun g hg ↦ hw g (toTameQuotient_eq_one_iff.mp hg)) ?_
  simp only [map_mul, map_inv, map_pow, ContinuousMonoidHom.coe_toMonoidHom]
  exact hσ.toTameQuotient_mul_toTameQuotient_mul_inv hτ

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type u} [Group G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- **The Ribet class is unramified at a place where `ρ` is tame and unipotent and `ψ(Frob) ≠ q`.**
Let `ι : G_{K_v} → G` be a decomposition map, `ρ ∘ ι` trivial on wild inertia and unipotent on
inertia, and `σ_F` an arithmetic Frobenius lift with `(ā/d̄)(ι σ_F) ≠ q`. Then the nonzero Ribet
class of `ribet_class` vanishes on `ι(I_v)`. -/
theorem ribet_class_unramified_at_place (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ι : Field.absoluteGaloisGroup Kv →* G)
    (hw : ∀ g ∈ wildInertiaSubgroup Kv, ρ (ι g) = 1)
    (hu : ∀ t ∈ inertiaSubgroup Kv, (ρ (ι t) - 1) ^ 2 = 0)
    {σF : Field.absoluteGaloisGroup Kv} (hσF : IsArithFrobeniusLift Kv σF)
    (hF : extChar hϖ ρ hc (ι σF) ≠ Nat.card 𝓀[Kv]) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 ∧ ∀ t ∈ inertiaSubgroup Kv, z (ι t) = 0 := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0, hI⟩ := ribet_class_unramified_at hϖ ρ hc hb hspan
    (ι '' (inertiaSubgroup Kv : Set _)) (ι σF) (Nat.card 𝓀[Kv])
    (by rintro _ ⟨t, ht, rfl⟩; exact hu t ht)
    (by
      rintro _ ⟨t, ht, rfl⟩
      have := map_frob_conj_eq_pow (ρ.comp ι) (fun g hg ↦ hw g hg) hσF ht
      simpa only [MonoidHom.comp_apply, map_mul, map_inv] using this)
    hF
  exact ⟨P, σ, hP, hρσ, z, hz, hz0, fun t ht ↦ hI _ ⟨t, ht, rfl⟩⟩

/-- **The other order**, character `d̄/ā`. -/
theorem ribet_class_swap_unramified_at_place (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (1 : Fin 2) (0 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (ι : Field.absoluteGaloisGroup Kv →* G)
    (hw : ∀ g ∈ wildInertiaSubgroup Kv, ρ (ι g) = 1)
    (hu : ∀ t ∈ inertiaSubgroup Kv, (ρ (ι t) - 1) ^ 2 = 0)
    {σF : Field.absoluteGaloisGroup Kv} (hσF : IsArithFrobeniusLift Kv σF)
    (hF : extCharSwap hϖ ρ hc (ι σF) ≠ Nat.card 𝓀[Kv]) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extCharSwap hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extCharSwap hϖ ρ hc)) z ≠ 0 ∧
          ∀ t ∈ inertiaSubgroup Kv, z (ι t) = 0 := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0, hI⟩ := ribet_class_swap_unramified_at hϖ ρ hc hb hspan
    (ι '' (inertiaSubgroup Kv : Set _)) (ι σF) (Nat.card 𝓀[Kv])
    (by rintro _ ⟨t, ht, rfl⟩; exact hu t ht)
    (by
      rintro _ ⟨t, ht, rfl⟩
      have := map_frob_conj_eq_pow (ρ.comp ι) (fun g hg ↦ hw g hg) hσF ht
      simpa only [MonoidHom.comp_apply, map_mul, map_inv] using this)
    hF
  exact ⟨P, σ, hP, hρσ, z, hz, hz0, fun t ht ↦ hI _ ⟨t, ht, rfl⟩⟩

end tame

/-! ## The numerical condition -/

/-- In characteristic `ℓ`, `q³ ≠ q` unless `ℓ ∣ q³ − q`. -/
theorem natCast_pow_three_ne_self {k : Type*} [Field k] (ℓ : ℕ) [CharP k ℓ] {q : ℕ}
    (h : ¬ (ℓ : ℤ) ∣ (q : ℤ) ^ 3 - q) : (q : k) ^ 3 ≠ q := by
  intro hq
  apply h
  rw [← CharP.intCast_eq_zero_iff k ℓ]
  push_cast
  rw [hq, sub_self]

/-- `q⁻³ = q` exactly when `q⁴ = 1`: for the twist `χ̄⁻³`, the Frobenius criterion is silent
exactly at the Eisenstein congruence condition `ℓ ∣ q⁴ − 1`. -/
theorem inv_pow_three_eq_self_iff {k : Type*} [Field k] {x : k} (hx : x ≠ 0) :
    (x ^ 3)⁻¹ = x ↔ x ^ 4 = 1 := by
  have h3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  constructor
  · intro h
    calc x ^ 4 = x * x ^ 3 := by ring
      _ = (x ^ 3)⁻¹ * x ^ 3 := by rw [h]
      _ = 1 := inv_mul_cancel₀ h3
  · intro h
    exact (eq_inv_of_mul_eq_one_left (by rw [← h]; ring)).symm

/-- **The two examples.** `q = 5, ℓ = 13` (`5.4.a.a`) and `q = 11, ℓ = 61` (`11.4.a.a`): `q³ ≢ q`,
so the `χ̄³` class is unramified at `q`; `q⁴ ≡ 1`, so the `χ̄⁻³` class is not constrained. -/
theorem examples_at_level :
    (¬ (13 : ℤ) ∣ 5 ^ 3 - 5 ∧ (13 : ℤ) ∣ 5 ^ 4 - 1) ∧
      (¬ (61 : ℤ) ∣ 11 ^ 3 - 11 ∧ (61 : ℤ) ∣ 11 ^ 4 - 1) := by
  norm_num

/-! ## At a finite place of a number field -/

section numberField

variable (K : Type u) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The decomposition map `Gal(K_v^{alg}/K_v) → Gal(Kˢ/K)` along an embedding `τ`. -/
noncomputable def decompMap (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    Field.absoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K :=
  (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K).comp
    (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)).toMonoidHom

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

/-- **The Ribet class with its conditions away from `ℓ`.** For `ρ : G_K → GL₂(O)` trivial on
inertia outside `S`, and at a place `v` (in `S`) tame and unipotent on inertia with
`(ā/d̄)(Frob_v) ≠ Nv`, some lattice gives a nonzero class in `H¹(G_K, k(ā/d̄))` whose cocycle
vanishes on inertia outside `S` and on the inertia group at `v`. -/
theorem ribet_class_unramified_outside_and_at (S : Set (HeightOneSpectrum (𝓞 K)))
    (hϖ : Irreducible ϖ) (ρ : AbsoluteGaloisGroup K →* Matrix (Fin 2) (Fin 2) O)
    (hS : ∀ g ∈ RestrictedRamification.inertiaOutsideSubgroup K S, ρ g = 1)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hw : ∀ g ∈ wildInertiaSubgroup (v.adicCompletion K), ρ (decompMap K v τ g) = 1)
    (hu : ∀ t ∈ inertiaSubgroup (v.adicCompletion K), (ρ (decompMap K v τ t) - 1) ^ 2 = 0)
    {σF : Field.absoluteGaloisGroup (v.adicCompletion K)}
    (hσF : IsArithFrobeniusLift (v.adicCompletion K) σF)
    (hF : extChar hϖ ρ hc (decompMap K v τ σF) ≠ Nat.card 𝓀[v.adicCompletion K]) :
    ∃ (P : Matrix (Fin 2) (Fin 2) O) (σ : AbsoluteGaloisGroup K →* Matrix (Fin 2) (Fin 2) O),
      P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∃ z : cocycles₁ (charRep.{u} (extChar hϖ ρ hc)), ⇑z = extFun σ ∧
        H1π (charRep.{u} (extChar hϖ ρ hc)) z ≠ 0 ∧
        (∀ g ∈ RestrictedRamification.inertiaOutsideSubgroup K S, z g = 0) ∧
        ∀ t ∈ inertiaSubgroup (v.adicCompletion K), z (decompMap K v τ t) = 0 := by
  obtain ⟨P, σ, hP, hρσ, z, hz, hz0, hv⟩ :=
    ribet_class_unramified_at_place hϖ ρ hc hb hspan (decompMap K v τ) hw hu hσF hF
  refine ⟨P, σ, hP, hρσ, z, hz, hz0, fun g hg ↦ ?_, hv⟩
  rw [hz]
  exact extFun_eq_zero_of_eq_one hP hρσ (hS g hg)

end numberField

end TauTrack.GaloisSelmer
