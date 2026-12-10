module

public import TauTrack.GaloisSelmer.RibetLocalTrivial
public import TauTrack.GaloisSelmer.RibetUnramified
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

/-!
# The Ribet class in continuous cohomology, in a finite group

Step 3 (d) of S74 (`docs/S74-GALOIS-SELMER.md`). The class of `RibetClass.lean` lives in Mathlib's
`H¹` of the abstract group. Here it is put into TauCeti's continuous cohomology of `G_{K,S}`, where
`H¹` of a finite discrete module is finite (`finite_H1_galoisGroupS`, Hermite's theorem).

* `CharMod ψ`: the field `κ` with `G` acting through a character `ψ`, discrete. It is a continuous
  module once `ker ψ` is open (`continuousSMul_charMod`).
* `extFun_mem_Z1`: the extension function `c = b̄/d̄` of a lattice is a continuous `1`-cocycle of
  `κ(ā/d̄)` when it is locally constant, and `H1pi_contExtCocycle_eq_zero_iff`: its class in the
  continuous `H¹` vanishes iff the reduction splits. Continuity changes neither the cocycles nor
  the coboundaries in degree one, only which functions are allowed.
* `isOpen_congrSubgroup_galRepS`: a congruence subgroup of `ρ` open in `G_K` gives an open one for
  `ρ` descended to `G_{K,S}` (TauCeti's `isQuotientMap_restrictionS`).
* **`ribet_class_continuous`**: for `ρ : G_K → GL₂(O)` unramified outside `S` and continuous (its
  congruence subgroups open), with upper-triangular reduction and `b E₀₁` in the `O`-span of
  `ρ(G_K)`, some lattice gives a continuous `1`-cocycle of `G_{K,S}` in `k(ā/d̄)` with nonzero
  class in the explicit `H¹`, and a nonzero class in Mathlib's `continuousCohomology 1` of the
  discrete module.
* `ribet_class_continuous_inflation`: the same lattice on `G_K` gives the inflated cocycle
  `c ∘ res`, continuous, with nonzero class in `H¹(G_K, k(ā/d̄))`.
* **`ribet_class_continuous_finite`**: with `S` finite and `k` finite, `H¹(G_{K,S}, k(ā/d̄))` is finite
  (`finite_H1_charMod`, from TauCeti's `finite_H1_galoisGroupS`) and nonzero.
-/

@[expose] public section

open IsLocalRing Matrix groupCohomology IsDedekindDomain NumberField
open TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology
open scoped NumberField Pointwise

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

universe u

/-! ## The discrete module `κ(ψ)` -/

section charMod

variable {G : Type u} [Group G] {κ : Type u} [Field κ]

/-- **`κ(ψ)`**: the field `κ` with `G` acting by `g • x = ψ(g) x`, as a discrete module. -/
@[nolint unusedArguments]
def CharMod (_ψ : G →* κ) : Type u := κ

namespace CharMod

variable (ψ : G →* κ)

instance : AddCommGroup (CharMod ψ) := inferInstanceAs (AddCommGroup κ)

instance : TopologicalSpace (CharMod ψ) := ⊥

instance : DiscreteTopology (CharMod ψ) := ⟨rfl⟩

instance : IsTopologicalAddGroup (CharMod ψ) := isTopologicalAddGroup_of_discreteTopology

instance [Finite κ] : Finite (CharMod ψ) := inferInstanceAs (Finite κ)

instance : DistribMulAction G (CharMod ψ) where
  smul g x := (ψ g * (show κ from x) : κ)
  one_smul x := show ψ 1 * (show κ from x) = x by rw [map_one, one_mul]
  mul_smul g h x := show ψ (g * h) * (show κ from x) = ψ g * (ψ h * (show κ from x)) by
    rw [map_mul, mul_assoc]
  smul_zero g := show ψ g * (0 : κ) = 0 from mul_zero _
  smul_add g x y := show ψ g * ((show κ from x) + (show κ from y)) =
    ψ g * (show κ from x) + ψ g * (show κ from y) from mul_add _ _ _

variable {ψ}

theorem smul_def (g : G) (x : CharMod ψ) : g • x = (ψ g * (show κ from x) : κ) := rfl

variable (ψ) in
/-- A `κ`-valued function, read as `κ(ψ)`-valued. -/
def ofFun {X : Type*} (f : X → κ) : X → CharMod ψ := f

end CharMod

/-- **`κ(ψ)` is a continuous module** when `ker ψ` is open: `(g, x) ↦ ψ(g) x` is constant on
`g ker ψ × {x}`. -/
theorem continuousSMul_charMod [TopologicalSpace G] [IsTopologicalGroup G] {ψ : G →* κ}
    (hψ : IsOpen (ψ.ker : Set G)) : ContinuousSMul G (CharMod ψ) := by
  constructor
  have hloc : IsLocallyConstant (fun p : G × CharMod ψ ↦ p.1 • p.2) := by
    rw [IsLocallyConstant.iff_exists_open]
    rintro ⟨g, x⟩
    refine ⟨(g • (ψ.ker : Set G)) ×ˢ {x}, (hψ.leftCoset g).prod (isOpen_discrete _),
      ⟨⟨1, ψ.ker.one_mem, by simp⟩, rfl⟩, ?_⟩
    rintro ⟨_, y⟩ ⟨⟨n, hn, rfl⟩, hy⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    show ψ (g * n) * (show κ from y) = ψ g * (show κ from y)
    rw [map_mul, MonoidHom.mem_ker.1 hn, mul_one]
  exact hloc.continuous

/-- The unbundled cocycle condition in `κ(ψ)` is Mathlib's `cocycles₁` of `charRep ψ`. -/
theorem isCocycle₁_charMod_iff {ψ : G →* κ} (f : G → κ) :
    IsCocycle₁ (CharMod.ofFun ψ f) ↔ f ∈ cocycles₁ (charRep.{u} ψ) := by
  rw [mem_cocycles₁_iff]
  exact forall₂_congr fun g h ↦ by rw [charRep_ρ_apply]; rfl

/-- The unbundled coboundary condition in `κ(ψ)` is Mathlib's `coboundaries₁` of `charRep ψ`. -/
theorem isCoboundary₁_charMod_iff {ψ : G →* κ} (f : G → κ) :
    IsCoboundary₁ (CharMod.ofFun ψ f) ↔ f ∈ coboundaries₁ (charRep.{u} ψ) := by
  unfold coboundaries₁
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(id x : κ), funext fun g ↦ by rw [d₀₁_hom_apply, charRep_ρ_apply]; exact hx g⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun g ↦ ?_⟩
    have := congrFun hx g
    rw [d₀₁_hom_apply, charRep_ρ_apply] at this
    exact this

end charMod

/-! ## The continuous cocycle and its class -/

section cocycle

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type u} [Group G] [TopologicalSpace G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-- **The extension function is a continuous `1`-cocycle** of `k(ψ)`, `ψ = ā/d̄`, once it is
locally constant. -/
theorem extFun_mem_Z1 (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0)
    {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹)
    (hloc : IsLocallyConstant (extFun σ)) :
    CharMod.ofFun ψ (extFun σ) ∈ Z1 G (CharMod ψ) :=
  mem_Z1_iff.2 ⟨(show IsLocallyConstant (CharMod.ofFun ψ (extFun σ)) from hloc).continuous,
    (isCocycle₁_charMod_iff (ψ := ψ) (extFun σ)).2 (extFun_mem_cocycles₁ hϖ σ hc hψ)⟩

/-- The extension function as a continuous cocycle. -/
noncomputable def contExtCocycle (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0)
    {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹)
    (hloc : IsLocallyConstant (extFun σ)) : Z1 G (CharMod ψ) :=
  ⟨_, extFun_mem_Z1 hϖ σ hc hψ hloc⟩

/-- **The continuous class vanishes iff the reduction splits.** -/
theorem H1pi_contExtCocycle_eq_zero_iff (hϖ : Irreducible ϖ) (σ : G →* M₂)
    (hc : ∀ g, ϖ ∣ σ g 1 0) {ψ : G →* ResidueField O} (hψ : ∀ g, ψ g = resA σ g * (resD σ g)⁻¹)
    (hloc : IsLocallyConstant (extFun σ)) [ContinuousSMul G (CharMod ψ)] :
    (contExtCocycle hϖ σ hc hψ hloc : H1 G (CharMod ψ)) = 0 ↔ ResSplit σ := by
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  exact (isCoboundary₁_charMod_iff (ψ := ψ) (extFun σ)).trans
    (extFun_mem_coboundaries₁_iff hϖ σ hc hψ)

/-- `ker(ā/d̄)` is open when the congruence subgroup modulo `ϖ` is. -/
theorem isOpen_ker_extChar [IsTopologicalGroup G] (hϖ : Irreducible ϖ) (ρ : G →* M₂)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) (hU : IsOpen (congrSubgroup ρ ϖ : Set G)) :
    IsOpen ((extChar hϖ ρ hc).ker : Set G) :=
  Subgroup.isOpen_mono (fun _n hn ↦ MonoidHom.mem_ker.2
    (extChar_eq_one_of_mem_congrSubgroup hϖ ρ hc hn)) hU

end cocycle

/-! ## On `G_{K,S}` -/

section galois

variable (K : Type u) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "G_K" => AbsoluteGaloisGroup K
local notation "G_KS" => galoisGroupS K (SeparableClosure K) S

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **Congruence subgroups descend.** Open in `G_K` gives open in `G_{K,S}`, since
`G_K → G_{K,S}` is a quotient map and the congruence subgroup of `ρ` is the preimage of that of
`ρ_S`. -/
theorem isOpen_congrSubgroup_galRepS (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1) {m : O}
    (hU : IsOpen (congrSubgroup ρ m : Set G_K)) :
    IsOpen (congrSubgroup (galRepS K S ρ hS) m : Set G_KS) := by
  rw [← (isQuotientMap_restrictionS K (SeparableClosure K) S).isOpen_preimage]
  convert hU using 1
  ext g
  show (∀ i j, m ∣ (galRepS K S ρ hS (resS K S g) - 1) i j) ↔ _
  rw [galRepS_resS]
  rfl

/-- **Finiteness.** For `S` finite and a finite residue field, `H¹(G_{K,S}, k(ψ))` is finite for every
continuous character `ψ` (TauCeti's `finite_H1_galoisGroupS`, through the explicit model). -/
theorem finite_H1_charMod [Finite (ResidueField O)] (hSfin : S.Finite)
    (ψ : G_KS →* ResidueField O) [ContinuousSMul G_KS (CharMod ψ)] :
    Finite (H1 G_KS (CharMod ψ)) := by
  have := finite_H1_galoisGroupS (Ω := SeparableClosure K) S hSfin (CharMod ψ)
  exact Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology G_KS (CharMod ψ)).symm.toEquiv

/-- **Ribet's class in continuous cohomology.** Let `ρ : G_K → GL₂(O)` be unramified outside `S`
(trivial on `inertiaOutsideSubgroup K S`) and continuous (every congruence subgroup open), with
upper-triangular reduction and `b • E₀₁` in the `O`-span of `ρ(G_K)`. Then `k(ā/d̄)` of the
descended `ρ_S` is a continuous `G_{K,S}`-module, and some lattice `P O²` gives a continuous
`1`-cocycle of `G_{K,S}` whose class is nonzero, both in the explicit `H¹` and in Mathlib's
`continuousCohomology 1` of the discrete module. -/
theorem ribet_class_continuous (hϖ : Irreducible ϖ) (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set G_K)) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0,
      ∃ _ : ContinuousSMul G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)),
      ∃ (P : M₂) (σ : G_KS →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS K S g)) ∧
        ∃ z : Z1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)),
          z.1 = CharMod.ofFun _ (extFun σ) ∧
          (z : H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ≠ 0 ∧
          explicitH1AddEquivContinuousCohomology G_KS _
            (z : H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ≠ 0 := by
  have hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0 := fun h ↦ by
    obtain ⟨g, rfl⟩ := resS_surjective K S h
    rw [galRepS_resS]
    exact hc g
  have hspanS : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈
      Submodule.span O (Set.range (galRepS K S ρ hS)) := by
    rw [galRepS, range_descend]
    exact hspan
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma hϖ (galRepS K S ρ hS) hcS hb hspanS
  have hσ : ∀ g, ϖ ∣ σ g 1 0 := fun g ↦ (hdiag g).1
  have hψ : ∀ g, extChar hϖ (galRepS K S ρ hS) hcS g = resA σ g * (resD σ g)⁻¹ := fun g ↦ by
    rw [extChar_apply, resA, resD, resA, resD, (hdiag g).2.1, (hdiag g).2.2]
  have hUS : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup (galRepS K S ρ hS) m : Set G_KS) :=
    fun m hm ↦ isOpen_congrSubgroup_galRepS K S ρ hS (hU m hm)
  have hloc := isLocallyConstant_extFun hϖ hP hρσ (hUS _ (mul_ne_zero hϖ.ne_zero hP))
  have hcont : ContinuousSMul G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)) :=
    continuousSMul_charMod (isOpen_ker_extChar hϖ _ hcS (hUS ϖ hϖ.ne_zero))
  have hz : (contExtCocycle hϖ σ hσ hψ hloc :
      H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ≠ 0 := fun h ↦
    hns ((H1pi_contExtCocycle_eq_zero_iff hϖ σ hσ hψ hloc).1 h)
  refine ⟨hcS, hcont, P, σ, hP, fun g ↦ ?_, contExtCocycle hϖ σ hσ hψ hloc, rfl, hz,
    (AddEquiv.map_ne_zero_iff _).2 hz⟩
  rw [← hρσ, galRepS_resS]

omit [NumberField K] in
/-- A splitting of `σ ∘ π` for a surjection `π` splits `σ`. -/
theorem resSplit_comp_of_surjective {G H : Type*} [Group G] [Group H] {σ : H →* M₂} {π : G →* H}
    (hπ : Function.Surjective π) (h : ResSplit (σ.comp π)) : ResSplit σ := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun k ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hπ k
  exact hx g

/-- **The inflation to `G_K`.** Under the hypotheses of `ribet_class_continuous`, the same lattice
read on `G_K` (the representation `σ ∘ res`) gives a continuous `1`-cocycle of `G_K` in `k(ā/d̄)` of
`ρ`, equal to the `G_{K,S}`-cocycle composed with restriction, with nonzero class. -/
theorem ribet_class_continuous_inflation (hϖ : Irreducible ϖ) (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set G_K)) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G_KS →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ (resS K S g)) ∧
      ¬ ResSplit σ ∧
      ∃ _ : ContinuousSMul G_K (CharMod (extChar hϖ ρ hc)),
        ∃ z : Z1 G_K (CharMod (extChar hϖ ρ hc)),
          z.1 = CharMod.ofFun _ (fun g ↦ extFun σ (resS K S g)) ∧
          (z : H1 G_K (CharMod (extChar hϖ ρ hc))) ≠ 0 := by
  have hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0 := fun h ↦ by
    obtain ⟨g, rfl⟩ := resS_surjective K S h
    rw [galRepS_resS]
    exact hc g
  have hspanS : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈
      Submodule.span O (Set.range (galRepS K S ρ hS)) := by
    rw [galRepS, range_descend]
    exact hspan
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma hϖ (galRepS K S ρ hS) hcS hb hspanS
  have hρσK : ∀ g, ρ g * P = P * (σ.comp (resS K S)) g := fun g ↦ by
    rw [MonoidHom.comp_apply, ← hρσ, galRepS_resS]
  have hσK : ∀ g, ϖ ∣ (σ.comp (resS K S)) g 1 0 := fun g ↦ (hdiag _).1
  have hψ : ∀ g, extChar hϖ ρ hc g =
      resA (σ.comp (resS K S)) g * (resD (σ.comp (resS K S)) g)⁻¹ := fun g ↦ by
    rw [extChar_apply, resA, resD, resA, resD, MonoidHom.comp_apply, ← galRepS_resS K S ρ hS g,
      (hdiag _).2.1, (hdiag _).2.2]
  have hloc := isLocallyConstant_extFun hϖ hP hρσK (hU _ (mul_ne_zero hϖ.ne_zero hP))
  have hcont : ContinuousSMul G_K (CharMod (extChar hϖ ρ hc)) :=
    continuousSMul_charMod (isOpen_ker_extChar hϖ ρ hc (hU ϖ hϖ.ne_zero))
  refine ⟨P, σ, hP, fun g ↦ hρσK g, hns, hcont, contExtCocycle hϖ _ hσK hψ hloc, rfl, fun h ↦ ?_⟩
  exact hns (resSplit_comp_of_surjective (resS_surjective K S)
    ((H1pi_contExtCocycle_eq_zero_iff hϖ _ hσK hψ hloc).1 h))

/-- **Ribet's class in a finite group.** Under the hypotheses of `ribet_class_continuous`, with `S`
finite and a finite residue field, `H¹(G_{K,S}, k(ā/d̄))` is finite and nonzero. -/
theorem ribet_class_continuous_finite [Finite (ResidueField O)] (hSfin : S.Finite)
    (hϖ : Irreducible ϖ) (ρ : G_K →* M₂)
    (hS : ∀ g ∈ inertiaOutsideSubgroup K S, ρ g = 1) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (hU : ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set G_K)) {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ hcS : ∀ h, ϖ ∣ galRepS K S ρ hS h 1 0,
      ∃ _ : ContinuousSMul G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS)),
        Finite (H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) ∧
        Nontrivial (H1 G_KS (CharMod (extChar hϖ (galRepS K S ρ hS) hcS))) := by
  obtain ⟨hcS, hcont, -, -, -, -, z, -, hz, -⟩ :=
    ribet_class_continuous K S hϖ ρ hS hc hU hb hspan
  exact ⟨hcS, hcont, finite_H1_charMod K S hSfin _, ⟨_, _, hz⟩⟩

end galois

end TauTrack.GaloisSelmer
