module

public import TauTrack.GaloisSelmer.ClassArtin
public import TauTrack.GaloisSelmer.Herbrand
public import TauTrack.GaloisSelmer.LocalOrder
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Herbrand bounds the Selmer groups (S74 §3g)

Let `F₀ / ℚ` be abelian, totally complex, inside `ℚˢ = SeparableClosure ℚ`, and `χ` a character of
`Gal(F₀/ℚ)` with values in a field `κ`. Inflate it to `ψ̃ = χ ∘ res` on `G_ℚ`. A continuous cocycle
`z` of `G_{ℚ,S}` with coefficients `κ(ψ)`, `ψ` lifting `ψ̃`, that is **locally trivial at every place
of `S`** is a coboundary, provided the `χ`-part of the class group of `F₀` vanishes
(`H1_eq_zero_of_locallyTrivial`). The proof:

1. On `N = Gal(ℚˢ/F₀)` the character is trivial, so `z` is a homomorphism there, and it is
   `ψ̃`-equivariant under conjugation (`cocycle_conj_of_eq_one`).
2. Its kernel `cocycleKer` is open and normal in `G_ℚ`; the fixed field `L₀ = cocycleField` is finite
   Galois over `ℚ`, contains `F₀`, and `Gal(L₀/F₀)` is abelian (`isMulCommutative_cocycleField`).
3. `L₀ / F₀` is unramified everywhere: at `v ∉ S` because `L₀ ⊆ ℚ_S`; at `v ∈ S` because local
   triviality makes the decomposition group trivial (`eq_one_of_mem_stabilizer`, through TauCeti's
   description of the stabiliser by `absoluteGaloisGroupMap`); at the infinite places because `F₀` is
   totally complex. So the modulus `1` is admissible (`isAdmissibleModulus_one_of_locallyTrivial`).
4. The Artin map `Cl(F₀) ↠ Gal(L₀/F₀)` turns `z|_N` into a `χ`-equivariant additive map
   `Cl(F₀) → κ` (`ClassArtin`), which is zero by hypothesis. So `z = 0` on `N`
   (`eq_zero_of_mem_fixingSubgroup_of_locallyTrivial`).
5. A cocycle vanishing on a normal subgroup containing all commutators, with `ψ(δ) ≠ 1` for some
   `δ`, is the coboundary of `z(δ)/(ψ(δ) − 1)` (`exists_eq_coboundary_of_eq_zero`).

**The index bound** (`natCard_selmerH1_le_of_herbrand`). Relaxing the strict condition at one place
`v₀` of `S` costs at most `#H¹(ℚ_{v₀}, κ(ψ))` (`natCard_selmerH1_le` in `LocalOrder`), so

  `#Sel ≤ #Sel_{strict at S} · #H¹(ℚ_{v₀}) = #H¹(ℚ_{v₀})`.

`natCard_selmerH1_le_cycloPow` specialises to `ψ = ω^j`, `j` odd, `F₀ = ℚ(μ_ℓ)`, coefficients in any
field `κ` of characteristic `ℓ`, using the local compatibility `ψ ∘ ι_v = ω^j` on `G_{ℚ_v}`
(`comp_localToGaloisGroupS_eq_cycloPow`). Its Herbrand hypothesis is the nonvanishing of the
Stickelberger scalar `∑_a ⌊2a/ℓ⌋ a^{−j}` in `𝔽_ℓ`; it passes to `κ` along `𝔽_ℓ ↪ κ`
(`stickelbergerScalar_map`). A nonzero class
then pins the order: `H¹` is killed by `ℓ`, so `#Sel = ℓ` (`natCard_selmerH1_eq_of_mem`).

**Examples** (`S = {q, ℓ}`, coefficients in any `κ` with `#κ = ℓ`; the Ribet classes of `5.4.a.a`
mod 13 and `11.4.a.a` mod 61, joined in `RibetSelmerOrder`):

* `natCard_selmerH1_five_four_three`: `𝔽₁₃(ω³)`, relaxed at 13; at 5 the local `H¹` is zero.
* `natCard_selmerH1_five_four_nine`: `𝔽₁₃(ω⁹) = 𝔽₁₃(ω⁻³)`, strict at 13, relaxed at 5.
* `natCard_selmerH1_eleven_four_three`: `𝔽₆₁(ω³)`, relaxed at 61; at 11 the local `H¹` is zero.
* `natCard_selmerH1_eleven_four_fiftySeven`: `𝔽₆₁(ω⁵⁷) = 𝔽₆₁(ω⁻³)`, strict at 61, relaxed at 11.

Each Selmer group has at most `ℓ` elements, and exactly `ℓ` once it contains a nonzero class. The
class-group input is `Herbrand.lean` (Stickelberger kills the `ω^{±3}` eigenspaces).

Classical: Herbrand (1932) and Ribet (1976) for the eigenspaces and the converse; Washington,
*Cyclotomic fields*, §6.2–6.3 `[memory]`; the Selmer-group comparison is the Greenberg–Wiles
pattern (Wiles 1995, Prop. 1.6; Darmon–Diamond–Taylor Thm 2.19 `[memory]`), here only in the
one-place-relaxed inequality form. Artin reciprocity for `L₀ / F₀` is TauCeti's.
-/

@[expose] public section

open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.RestrictedRamification
  TauCeti.ContCohomology TauCeti.GlobalNumberFields IsDedekindDomain IsCyclotomicExtension.Rat
open scoped Pointwise nonZeroDivisors

namespace TauTrack.GaloisSelmer

/-! ## Cocycles on the kernel of the character -/

section CocycleGroup

variable {G : Type*} [Group G] {κ : Type*} [Field κ] {ψ : G →* κ} {z : G → κ}

theorem cocycle_one_eq_zero (hz : ∀ g h, z (g * h) = z g + ψ g * z h) : z 1 = 0 := by
  have h := hz 1 1
  rwa [mul_one, map_one, one_mul, left_eq_add] at h

/-- On the kernel of `ψ` a cocycle is additive. -/
theorem cocycle_mul_of_eq_one (hz : ∀ g h, z (g * h) = z g + ψ g * z h) {n : G} (hn : ψ n = 1)
    (m : G) : z (n * m) = z n + z m := by
  rw [hz, hn, one_mul]

/-- On the kernel of `ψ` a cocycle is odd. -/
theorem cocycle_inv_of_eq_one (hz : ∀ g h, z (g * h) = z g + ψ g * z h) {n : G} (hn : ψ n = 1) :
    z n⁻¹ = -z n := by
  have h := cocycle_mul_of_eq_one hz hn n⁻¹
  rw [mul_inv_cancel, cocycle_one_eq_zero hz] at h
  linear_combination -h

/-- On the kernel of `ψ` a cocycle is `ψ`-equivariant under conjugation. -/
theorem cocycle_conj_of_eq_one (hz : ∀ g h, z (g * h) = z g + ψ g * z h) {n : G} (hn : ψ n = 1)
    (g : G) : z (g * n * g⁻¹) = ψ g * z n := by
  have h1 : z (g * g⁻¹) = 0 := by rw [mul_inv_cancel]; exact cocycle_one_eq_zero hz
  rw [hz g g⁻¹] at h1
  rw [mul_assoc, hz, hz n, hn]
  linear_combination h1

/-- **The cocycle trick.** A cocycle vanishing on a subgroup `N` that contains all commutators is a
coboundary as soon as `ψ` is nontrivial: `z(g) = (ψ(g) − 1) z(δ) / (ψ(δ) − 1)` for any `δ` with
`ψ(δ) ≠ 1`. -/
theorem exists_eq_coboundary_of_eq_zero (hz : ∀ g h, z (g * h) = z g + ψ g * z h)
    {N : Subgroup G} (hzN : ∀ n ∈ N, z n = 0) (hcomm : ∀ a b : G, (a * b)⁻¹ * (b * a) ∈ N)
    {δ : G} (hδ : ψ δ ≠ 1) : ∃ x : κ, ∀ g, z g = ψ g * x - x := by
  have hsub : ψ δ - 1 ≠ 0 := sub_ne_zero.2 hδ
  refine ⟨z δ / (ψ δ - 1), fun g ↦ ?_⟩
  have key : z (δ * g) = z (g * δ) := by
    have h : δ * g = g * δ * ((g * δ)⁻¹ * (δ * g)) := by group
    rw [h, hz (g * δ), hzN _ (hcomm g δ), mul_zero, add_zero]
  rw [hz, hz] at key
  field_simp
  linear_combination key

end CocycleGroup

/-- TauCeti's embeddings `Kˢ → K_vˢ` over `K`. Stated for a general number field, so that for
`K = ℚ` the `ℚ`-algebra structure on `ℚ_vˢ` is the one through the completion, as in
`localToGaloisGroupS`, and not `DivisionRing.toRatAlgebra`. -/
abbrev SepClosureEmb (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : Type :=
  SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)

section SepClosureEmb

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

/-- The decomposition map `G_{K_v} → G_K` along `τ` (TauCeti's `absoluteGaloisGroupMap`), with the
completion's `K`-algebra structure. -/
noncomputable abbrev sepClosureEmbMap (τ : SepClosureEmb K v) :
    AbsoluteGaloisGroup (v.adicCompletion K) →ₜ* AbsoluteGaloisGroup K :=
  absoluteGaloisGroupMap τ

/-- **Changing the embedding conjugates the decomposition map.** -/
theorem exists_sepClosureEmbMap_eq_conj (τ τ' : SepClosureEmb K v) :
    ∃ ρ : AbsoluteGaloisGroup K, ∀ d,
      sepClosureEmbMap τ' d = ρ⁻¹ * sepClosureEmbMap τ d * ρ := by
  obtain ⟨ρ, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  exact ⟨ρ, fun d ↦ absoluteGaloisGroupMap_comp τ ρ d⟩

theorem sepClosureEmbMap_commutes (τ : SepClosureEmb K v)
    (d : AbsoluteGaloisGroup (v.adicCompletion K)) (x : SeparableClosure K) :
    τ (sepClosureEmbMap τ d x) = d (τ x) :=
  absoluteGaloisGroupMap_commutes τ d x

theorem localToGaloisGroupS_eq_restrictionS (S : Set (HeightOneSpectrum (𝓞 K)))
    (τ : SepClosureEmb K v) (d : AbsoluteGaloisGroup (v.adicCompletion K)) :
    localToGaloisGroupS K S v τ d = restrictionS K (SeparableClosure K) S (sepClosureEmbMap τ d) :=
  localToGaloisGroupS_apply K S v τ d

end SepClosureEmb

/-! ## The cyclotomic character of `G_ℚ` read on `ℚ(μ_ℓ) ⊂ ℚˢ` -/

section Cyclo

local notation "Ω" => SeparableClosure ℚ

variable {ℓ : ℕ} [NeZero ℓ] (F₀ : IntermediateField ℚ Ω) [IsCyclotomicExtension {ℓ} ℚ F₀]

/-- Every `ℓ`-th root of unity of `ℚˢ` lies in `ℚ(μ_ℓ)`. -/
theorem mem_of_pow_eq_one {x : Ω} (hx : x ^ ℓ = 1) : x ∈ F₀ := by
  have hζ := (IsCyclotomicExtension.zeta_spec ℓ ℚ F₀).map_of_injective
    (f := F₀.val) F₀.val.injective
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  exact pow_mem (IsCyclotomicExtension.zeta ℓ ℚ F₀).2 i

variable [NumberField F₀] [IsGalois ℚ F₀]

/-- **`ω` on `G_ℚ` is `galEquivZMod` on `Gal(ℚ(μ_ℓ)/ℚ)`.** -/
theorem cycloCharMod_eq_galEquivZMod (g : AbsoluteGaloisGroup ℚ) :
    cycloCharMod ℚ ℓ g = galEquivZMod ℓ F₀ (g.restrictNormal F₀) := by
  refine Units.ext ?_
  rw [cycloCharMod_eq_of_forall (m := (galEquivZMod ℓ F₀ (g.restrictNormal F₀) : ZMod ℓ).val),
    ZMod.natCast_zmod_val]
  intro x hx
  have hxF := mem_of_pow_eq_one F₀ hx
  have h := galEquivZMod_apply_of_pow_eq ℓ F₀ (g.restrictNormal F₀) (x := ⟨x, hxF⟩)
    (Subtype.ext (by simpa using hx))
  have h' := congrArg Subtype.val h
  rw [AlgEquiv.restrictNormal_apply] at h'
  simpa using h'

end Cyclo

/-! ## The field cut out by a cocycle -/

section CocycleField

local notation "Ω" => SeparableClosure ℚ

variable (F₀ : IntermediateField ℚ Ω) [IsGalois ℚ F₀] {κ : Type} [Field κ]
  (χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ)

/-- The character `g ↦ χ(g|_{F₀})` of `G_ℚ`, with values in `κ`. -/
noncomputable def inflChar : AbsoluteGaloisGroup ℚ →* κ :=
  (Units.coeHom κ).comp (χ.comp (AlgEquiv.restrictNormalHom F₀))

theorem inflChar_apply (g : AbsoluteGaloisGroup ℚ) :
    inflChar F₀ χ g = (χ (g.restrictNormal F₀) : κ) := rfl

theorem restrictNormal_eq_one_of_mem {n : AbsoluteGaloisGroup ℚ} (hn : n ∈ F₀.fixingSubgroup) :
    n.restrictNormal F₀ = 1 :=
  (AlgEquiv.restrictNormal_eq_one_iff F₀ n).2 ((IntermediateField.mem_fixingSubgroup_iff F₀ n).1 hn)

theorem inflChar_eq_one_of_mem {n : AbsoluteGaloisGroup ℚ} (hn : n ∈ F₀.fixingSubgroup) :
    inflChar F₀ χ n = 1 := by
  rw [inflChar_apply, restrictNormal_eq_one_of_mem F₀ hn, map_one, Units.val_one]

variable {F₀ χ} {z : AbsoluteGaloisGroup ℚ → κ}

variable (F₀ χ) in
/-- **The kernel of a cocycle on `Gal(ℚˢ/F₀)`**, where `ψ` is trivial and the cocycle is a
homomorphism. -/
def cocycleKer (hz : ∀ g h, z (g * h) = z g + inflChar F₀ χ g * z h) :
    Subgroup (AbsoluteGaloisGroup ℚ) where
  carrier := {g | g ∈ F₀.fixingSubgroup ∧ z g = 0}
  one_mem' := ⟨one_mem _, cocycle_one_eq_zero hz⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by
      rw [cocycle_mul_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ ha), ha', hb', add_zero]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    have h := cocycle_mul_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ ha) a⁻¹
    rwa [mul_inv_cancel, cocycle_one_eq_zero hz, ha', zero_add, eq_comm] at h

variable (hz : ∀ g h, z (g * h) = z g + inflChar F₀ χ g * z h)

include hz in
theorem mem_cocycleKer {g : AbsoluteGaloisGroup ℚ} :
    g ∈ cocycleKer F₀ χ hz ↔ g ∈ F₀.fixingSubgroup ∧ z g = 0 := Iff.rfl

theorem cocycleKer_normal : (cocycleKer F₀ χ hz).Normal := by
  have hN : F₀.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois F₀).2 inferInstance
  refine ⟨fun n ⟨hn, hn'⟩ g ↦ ⟨hN.conj_mem n hn g, ?_⟩⟩
  rw [cocycle_conj_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ hn), hn', mul_zero]

theorem isOpen_cocycleKer [FiniteDimensional ℚ F₀] (hlc : IsLocallyConstant z) :
    IsOpen (cocycleKer F₀ χ hz : Set (AbsoluteGaloisGroup ℚ)) :=
  F₀.fixingSubgroup_isOpen.inter (hlc.isOpen_fiber 0)

variable (F₀ χ) in
/-- **The field cut out by the cocycle**: the fixed field of `cocycleKer`. -/
noncomputable def cocycleField : IntermediateField ℚ Ω :=
  IntermediateField.fixedField (cocycleKer F₀ χ hz)

theorem le_cocycleField : F₀ ≤ cocycleField F₀ χ hz :=
  (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).2 fun _ h ↦ h.1

variable [FiniteDimensional ℚ F₀] (hlc : IsLocallyConstant z)

include hlc in
theorem fixingSubgroup_cocycleField :
    (cocycleField F₀ χ hz).fixingSubgroup = cocycleKer F₀ χ hz :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨cocycleKer F₀ χ hz, Subgroup.isClosed_of_isOpen _ (isOpen_cocycleKer hz hlc)⟩

include hlc in
theorem finiteDimensional_cocycleField : FiniteDimensional ℚ (cocycleField F₀ χ hz) := by
  refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
  have h := isOpen_cocycleKer hz hlc
  rw [← fixingSubgroup_cocycleField hz hlc] at h
  exact h

include hlc in
theorem isGalois_cocycleField : IsGalois ℚ (cocycleField F₀ χ hz) := by
  refine (InfiniteGalois.normal_iff_isGalois _).1 ?_
  rw [fixingSubgroup_cocycleField hz hlc]
  exact cocycleKer_normal hz

end CocycleField

/-! ## Descent to `Gal(L₀/ℚ)` -/

section Descent

local notation "Ω" => SeparableClosure ℚ

variable {F₀ : IntermediateField ℚ Ω} [IsGalois ℚ F₀] {κ : Type} [Field κ]
  {χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ} {z : AbsoluteGaloisGroup ℚ → κ}
  (hz : ∀ g h, z (g * h) = z g + inflChar F₀ χ g * z h)
  (L₀ : IntermediateField ℚ Ω) [IsGalois ℚ L₀]

/-- The cocycle on `Gal(L₀/ℚ)`, through a lift to `G_ℚ`. -/
noncomputable def descendCocycle (z : AbsoluteGaloisGroup ℚ → κ) (b : L₀ ≃ₐ[ℚ] L₀) : κ :=
  z (b.liftNormal Ω)

variable {L₀}

theorem mem_fixingSubgroup_of_restrictNormal_eq {g g' : AbsoluteGaloisGroup ℚ}
    (h : g.restrictNormal L₀ = g'.restrictNormal L₀) : g⁻¹ * g' ∈ L₀.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h' := congrArg (fun b ↦ ((b ⟨x, hx⟩ : L₀) : Ω)) h
  simp only [AlgEquiv.restrictNormal_apply] at h'
  rw [AlgEquiv.mul_apply, ← h']
  exact g.symm_apply_apply x

variable (hfix : L₀.fixingSubgroup ≤ cocycleKer F₀ χ hz)

include hfix in
theorem descendCocycle_restrictNormal (g : AbsoluteGaloisGroup ℚ) :
    descendCocycle L₀ z (g.restrictNormal L₀) = z g := by
  have hmem := hfix (mem_fixingSubgroup_of_restrictNormal_eq (g := g)
    (g' := (g.restrictNormal L₀).liftNormal Ω) (AlgEquiv.restrict_liftNormal _ _).symm)
  have h : (g.restrictNormal L₀).liftNormal Ω = g * (g⁻¹ * (g.restrictNormal L₀).liftNormal Ω) := by
    group
  unfold descendCocycle
  rw [h, hz, hmem.2, mul_zero, add_zero]

theorem restrictNormal_restrictNormal_eq [Algebra F₀ L₀]
    (halg : ∀ x : F₀, ((algebraMap F₀ L₀ x : L₀) : Ω) = x) (g : AbsoluteGaloisGroup ℚ) :
    (g.restrictNormal L₀).restrictNormal F₀ = g.restrictNormal F₀ := by
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  have h1 := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (g.restrictNormal L₀) F₀ x)
  rw [halg, AlgEquiv.restrictNormal_apply, halg] at h1
  rw [h1, AlgEquiv.restrictNormal_apply]

include hfix in
/-- The descended map is a cocycle for `b ↦ χ(b|_{F₀})`. -/
theorem descendCocycle_mul [Algebra F₀ L₀] (halg : ∀ x : F₀, ((algebraMap F₀ L₀ x : L₀) : Ω) = x)
    (b c : L₀ ≃ₐ[ℚ] L₀) :
    descendCocycle L₀ z (b * c) =
      descendCocycle L₀ z b + (χ (b.restrictNormal F₀) : κ) * descendCocycle L₀ z c := by
  obtain ⟨g, rfl⟩ : ∃ g : AbsoluteGaloisGroup ℚ, g.restrictNormal L₀ = b :=
    ⟨_, b.restrict_liftNormal Ω⟩
  obtain ⟨h, rfl⟩ : ∃ h : AbsoluteGaloisGroup ℚ, h.restrictNormal L₀ = c :=
    ⟨_, c.restrict_liftNormal Ω⟩
  have hmul : (g * h).restrictNormal L₀ = g.restrictNormal L₀ * h.restrictNormal L₀ :=
    map_mul (AlgEquiv.restrictNormalHom L₀) g h
  rw [← hmul, descendCocycle_restrictNormal hz hfix, descendCocycle_restrictNormal hz hfix,
    descendCocycle_restrictNormal hz hfix, restrictNormal_restrictNormal_eq halg, hz, inflChar_apply]

end Descent

/-! ## The cut-out field is unramified over `F₀` -/

section Unramified

local notation "Ω" => SeparableClosure ℚ

variable {F₀ : IntermediateField ℚ Ω} [IsGalois ℚ F₀] {κ : Type} [Field κ]
  {χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ} {z : AbsoluteGaloisGroup ℚ → κ}
  (hz : ∀ g h, z (g * h) = z g + inflChar F₀ χ g * z h)
  {L₀ : IntermediateField ℚ Ω} (hfix : L₀.fixingSubgroup = cocycleKer F₀ χ hz)

omit [IsGalois ℚ F₀] in
theorem restrictNormal_eq_of_mem_fixingSubgroup [Normal ℚ L₀] {g g' : AbsoluteGaloisGroup ℚ}
    (h : g⁻¹ * g' ∈ L₀.fixingSubgroup) : g.restrictNormal L₀ = g'.restrictNormal L₀ := by
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  rw [AlgEquiv.restrictNormal_apply, AlgEquiv.restrictNormal_apply]
  have h' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2
  rw [AlgEquiv.mul_apply] at h'
  calc g x = g (g⁻¹ (g' x)) := by rw [h']
    _ = g' x := g.apply_symm_apply _

omit [IsGalois ℚ F₀] in
theorem le_maxUnramifiedOutside_of_fixingSubgroup_le [IsGalois ℚ L₀]
    {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (h : (maxUnramifiedOutside ℚ Ω S).fixingSubgroup ≤ L₀.fixingSubgroup) :
    L₀ ≤ maxUnramifiedOutside ℚ Ω S := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L₀,
    ← InfiniteGalois.fixedField_fixingSubgroup (maxUnramifiedOutside ℚ Ω S)]
  exact IntermediateField.fixedField_le h

variable [NumberField F₀] [NumberField L₀] [IsGalois ℚ L₀] [Algebra F₀ L₀]
  (halg : ∀ x : F₀, ((algebraMap F₀ L₀ x : L₀) : Ω) = x)

include halg in
omit [IsGalois ℚ F₀] [NumberField F₀] [NumberField L₀] in
theorem mem_fixingSubgroup_of_restrictNormal_eq_restrictScalars (c : L₀ ≃ₐ[F₀] L₀)
    {g : AbsoluteGaloisGroup ℚ} (hg : g.restrictNormal L₀ = c.restrictScalars ℚ) :
    g ∈ F₀.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have h1 := congrArg (fun e : L₀ ≃ₐ[ℚ] L₀ ↦ ((e (algebraMap F₀ L₀ ⟨y, hy⟩) : L₀) : Ω)) hg
  simp only [AlgEquiv.restrictNormal_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
    halg] at h1
  exact h1

include hfix halg in
omit [NumberField F₀] [NumberField L₀] in
/-- **`L₀/F₀` is abelian**: on `Gal(ℚˢ/F₀)` the cocycle is a homomorphism with kernel
`Gal(ℚˢ/L₀)`. -/
theorem isMulCommutative_cocycleField : IsMulCommutative (L₀ ≃ₐ[F₀] L₀) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨ga, hga⟩ : ∃ g : AbsoluteGaloisGroup ℚ, g.restrictNormal L₀ = a.restrictScalars ℚ :=
    ⟨_, (a.restrictScalars ℚ).restrict_liftNormal Ω⟩
  obtain ⟨gb, hgb⟩ : ∃ g : AbsoluteGaloisGroup ℚ, g.restrictNormal L₀ = b.restrictScalars ℚ :=
    ⟨_, (b.restrictScalars ℚ).restrict_liftNormal Ω⟩
  have ha := mem_fixingSubgroup_of_restrictNormal_eq_restrictScalars halg a hga
  have hb := mem_fixingSubgroup_of_restrictNormal_eq_restrictScalars halg b hgb
  have hba : gb * ga ∈ F₀.fixingSubgroup := mul_mem hb ha
  have hcomm : (gb * ga)⁻¹ * (ga * gb) ∈ L₀.fixingSubgroup := by
    rw [hfix]
    refine ⟨mul_mem (inv_mem hba) (mul_mem ha hb), ?_⟩
    rw [cocycle_mul_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ (inv_mem hba)),
      cocycle_inv_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ hba),
      cocycle_mul_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ ha),
      cocycle_mul_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ hb)]
    ring
  have e (c d : L₀ ≃ₐ[F₀] L₀) :
      (c * d).restrictScalars ℚ = c.restrictScalars ℚ * d.restrictScalars ℚ :=
    AlgEquiv.ext fun _ ↦ rfl
  have hm (g h : AbsoluteGaloisGroup ℚ) :
      (g * h).restrictNormal L₀ = g.restrictNormal L₀ * h.restrictNormal L₀ :=
    map_mul (AlgEquiv.restrictNormalHom L₀) g h
  apply AlgEquiv.restrictScalars_injective ℚ
  rw [e, e, ← hga, ← hgb, ← hm, ← hm]
  exact (restrictNormal_eq_of_mem_fixingSubgroup hcomm).symm

include hz hfix halg in
omit [IsGalois ℚ L₀] in
/-- **Local triviality kills the decomposition group.** If the cocycle is a coboundary on the
image of `G_{ℚ_v}` along some embedding `τ`, every element of `Gal(L₀/F₀)` fixing a prime `w` of
`L₀` over `v` is trivial. -/
theorem eq_one_of_mem_stabilizer (w : HeightOneSpectrum (𝓞 L₀)) {v : HeightOneSpectrum (𝓞 ℚ)}
    {u : HeightOneSpectrum (𝓞 F₀)} [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal]
    (τ : SepClosureEmb ℚ v) (x : κ)
    (hx : ∀ d, z (sepClosureEmbMap τ d) = inflChar F₀ χ (sepClosureEmbMap τ d) * x - x)
    (σ : L₀ ≃ₐ[F₀] L₀) (hσ : σ ∈ MulAction.stabilizer (L₀ ≃ₐ[F₀] L₀) w.asIdeal) : σ = 1 := by
  obtain ⟨τ₀, hτ₀⟩ := AlgHom.exists_absoluteGaloisGroupMap_apply_eq_of_mem_stabilizer
    (K := ℚ) (F := F₀) (E := L₀) L₀.val (v := v) (u := u) w
  obtain ⟨g, hg⟩ := hτ₀ σ hσ
  obtain ⟨ρ, hρ⟩ := exists_sepClosureEmbMap_eq_conj τ τ₀
  have hN : sepClosureEmbMap τ₀ g ∈ F₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have h1 := hg (algebraMap F₀ L₀ ⟨y, hy⟩)
    rw [AlgEquiv.commutes] at h1
    simpa [halg] using h1
  have hconj : sepClosureEmbMap τ₀ g = ρ⁻¹ * sepClosureEmbMap τ g * ρ := hρ g
  have hN' : sepClosureEmbMap τ g ∈ F₀.fixingSubgroup := by
    have hnorm : F₀.fixingSubgroup.Normal :=
      (InfiniteGalois.normal_iff_isGalois F₀).2 inferInstance
    have h2 : sepClosureEmbMap τ g = ρ * sepClosureEmbMap τ₀ g * ρ⁻¹ := by
      rw [hconj]; group
    rw [h2]
    exact hnorm.conj_mem _ hN ρ
  have hz' : z (sepClosureEmbMap τ g) = 0 := by
    rw [hx g, inflChar_eq_one_of_mem F₀ χ hN', one_mul, sub_self]
  have hzh : z (sepClosureEmbMap τ₀ g) = 0 := by
    have h3 := cocycle_conj_of_eq_one hz (inflChar_eq_one_of_mem F₀ χ hN') ρ⁻¹
    rw [inv_inv, ← hconj] at h3
    rw [h3, hz', mul_zero]
  have hK : sepClosureEmbMap τ₀ g ∈ L₀.fixingSubgroup := hfix ▸ ⟨hN, hzh⟩
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  have h5 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hK _ y.2
  exact (hg y).symm.trans h5

include hz hfix halg in
/-- **`L₀/F₀` is unramified everywhere.** At a finite place over `v ∈ S` the decomposition group is
trivial (`eq_one_of_mem_stabilizer`); at `v ∉ S` the field `L₀` lies in `ℚ_S`; `F₀` is totally
complex. So the modulus `1` is admissible for `L₀/F₀`. -/
theorem isAdmissibleModulus_one_of_locallyTrivial [IsGalois F₀ L₀] [IsTotallyComplex F₀]
    (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    (hS : (maxUnramifiedOutside ℚ Ω S).fixingSubgroup ≤ cocycleKer F₀ χ hz)
    (hloc : ∀ v ∈ S, ∃ τ : SepClosureEmb ℚ v, ∃ x : κ,
      ∀ d, z (sepClosureEmbMap τ d) = inflChar F₀ χ (sepClosureEmbMap τ d) * x - x) :
    IsAdmissibleModulus F₀ L₀ (Modulus.one F₀) := by
  refine isAdmissibleModulus_of_isUnramifiedAt (fun w ↦ ?_) (fun v _ w _ ↦ ?_)
  · let u : HeightOneSpectrum (𝓞 F₀) := w.under (𝓞 F₀)
    let v : HeightOneSpectrum (𝓞 ℚ) := u.under (𝓞 ℚ)
    have hwu : w.asIdeal.LiesOver u.asIdeal :=
      inferInstanceAs (w.asIdeal.LiesOver (w.asIdeal.under (𝓞 F₀)))
    have huv : u.asIdeal.LiesOver v.asIdeal :=
      inferInstanceAs (u.asIdeal.LiesOver (u.asIdeal.under (𝓞 ℚ)))
    by_cases hv : v ∈ S
    · obtain ⟨τ, x, hx⟩ := hloc v hv
      refine (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F₀) (L := L₀) w.asIdeal).2 ?_
      exact eq_bot_iff.2 fun σ hσ ↦ Subgroup.mem_bot.2
        (eq_one_of_mem_stabilizer hz hfix halg w (u := u) τ x hx σ (Ideal.inertia_le_stabilizer _ hσ))
    · have hwv : w.asIdeal.LiesOver v.asIdeal :=
        Ideal.LiesOver.trans (𝔓 := w.asIdeal) (P := u.asIdeal) (p := v.asIdeal)
      have hL : L₀ ≤ maxUnramifiedOutside ℚ Ω S :=
        le_maxUnramifiedOutside_of_fixingSubgroup_le (hfix ▸ hS)
      have h1 : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
        le_maxUnramifiedOutside_iff.1 hL v hv w.asIdeal w.isPrime hwv
      exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 ℚ) w.asIdeal
  · have := IsTotallyComplex.isUnramifiedAtInfinitePlaces (k := F₀) (K := L₀)
    exact InfinitePlace.isUnramified F₀ w

end Unramified

/-! ## Herbrand kills the locally trivial classes -/

section Vanishing

local notation "Ω" => SeparableClosure ℚ

variable {F₀ : IntermediateField ℚ Ω} [IsGalois ℚ F₀] [NumberField F₀]
  {κ : Type} [Field κ] {χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ} {z : AbsoluteGaloisGroup ℚ → κ}

/-- **Class field theory and Herbrand: a locally trivial cocycle vanishes on `Gal(ℚˢ/F₀)`.**
Suppose the `χ`-part of `Cl(F₀)` vanishes (`hHerb`), `F₀` is totally complex and unramified
outside `S`, and the cocycle `z` (for `g ↦ χ(g|_{F₀})`) is inflated from `G_{ℚ,S}` and is a
coboundary on the decomposition groups at `v ∈ S`. Then `z = 0` on `Gal(ℚˢ/F₀)`: the field `L₀` it
cuts out is an abelian extension of `F₀` unramified everywhere, and its Artin map turns `z` into a
`χ`-equivariant map on `Cl(F₀)`. -/
theorem eq_zero_of_mem_fixingSubgroup_of_locallyTrivial [IsTotallyComplex F₀]
    (hHerb : ∀ f : Additive (ClassGroup (𝓞 F₀)) →+ κ,
      (∀ (σ : F₀ ≃ₐ[ℚ] F₀) (I : (Ideal (𝓞 F₀))⁰),
        f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          χ σ * f (Additive.ofMul (ClassGroup.mk0 I))) → f = 0)
    (hz : ∀ g h, z (g * h) = z g + inflChar F₀ χ g * z h) (hlc : IsLocallyConstant z)
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S)
    (hzS : ∀ g ∈ (maxUnramifiedOutside ℚ Ω S).fixingSubgroup, z g = 0)
    (hloc : ∀ v ∈ S, ∃ τ : SepClosureEmb ℚ v, ∃ x : κ,
      ∀ d, z (sepClosureEmbMap τ d) = inflChar F₀ χ (sepClosureEmbMap τ d) * x - x)
    {n : AbsoluteGaloisGroup ℚ} (hn : n ∈ F₀.fixingSubgroup) : z n = 0 := by
  have hfix := fixingSubgroup_cocycleField hz hlc
  have : FiniteDimensional ℚ (cocycleField F₀ χ hz) := finiteDimensional_cocycleField hz hlc
  have : IsGalois ℚ (cocycleField F₀ χ hz) := isGalois_cocycleField hz hlc
  have : NumberField (cocycleField F₀ χ hz) := NumberField.mk
  let : Algebra F₀ (cocycleField F₀ χ hz) :=
    (IntermediateField.inclusion (le_cocycleField hz)).toRingHom.toAlgebra
  have halg : ∀ x : F₀,
      ((algebraMap F₀ (cocycleField F₀ χ hz) x : cocycleField F₀ χ hz) : Ω) = x := fun _ ↦ rfl
  have : IsGalois F₀ (cocycleField F₀ χ hz) := IsGalois.tower_top_of_isGalois ℚ F₀ _
  have : IsAbelianGalois F₀ (cocycleField F₀ χ hz) :=
    { toIsMulCommutative := isMulCommutative_cocycleField hz hfix halg }
  have hS : (maxUnramifiedOutside ℚ Ω S).fixingSubgroup ≤ cocycleKer F₀ χ hz :=
    fun g hg ↦ ⟨IntermediateField.fixingSubgroup_le hF₀S hg, hzS g hg⟩
  have hadm := isAdmissibleModulus_one_of_locallyTrivial hz hfix halg S hS hloc
  have key := cocycle_eq_zero_of_classGroup_eigen hadm χ (descendCocycle _ z)
    (descendCocycle_mul hz hfix.le halg) hHerb
  let a : cocycleField F₀ χ hz ≃ₐ[F₀] cocycleField F₀ χ hz :=
    AlgEquiv.ofRingEquiv (f := (n.restrictNormal (cocycleField F₀ χ hz)).toRingEquiv) fun r ↦
      Subtype.ext ((AlgEquiv.restrictNormal_apply _ n _).trans
        ((IntermediateField.mem_fixingSubgroup_iff F₀ n).1 hn r r.2))
  have ha : a.restrictScalars ℚ = n.restrictNormal (cocycleField F₀ χ hz) :=
    AlgEquiv.ext fun _ ↦ rfl
  rw [← descendCocycle_restrictNormal hz hfix.le n, ← ha]
  exact key a

omit [NumberField F₀] in
/-- Commutators of `G_ℚ` fix an abelian `F₀`. -/
theorem mem_fixingSubgroup_commutator [IsMulCommutative (F₀ ≃ₐ[ℚ] F₀)]
    (a b : AbsoluteGaloisGroup ℚ) : (a * b)⁻¹ * (b * a) ∈ F₀.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff, ← AlgEquiv.restrictNormal_eq_one_iff]
  change AlgEquiv.restrictNormalHom F₀ ((a * b)⁻¹ * (b * a)) = 1
  have hc (x y : F₀ ≃ₐ[ℚ] F₀) : x * y = y * x :=
    (IsMulCommutative.is_comm (M := F₀ ≃ₐ[ℚ] F₀)).comm x y
  rw [map_mul, map_inv, map_mul, map_mul, hc (AlgEquiv.restrictNormalHom F₀ b), inv_mul_cancel]

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **A class of `G_{ℚ,S}` that is locally trivial at every place of `S` is zero**, when the
`χ`-part of `Cl(F₀)` vanishes and `χ` is nontrivial. -/
theorem H1_eq_zero_of_locallyTrivial [IsTotallyComplex F₀] [IsMulCommutative (F₀ ≃ₐ[ℚ] F₀)]
    (hHerb : ∀ f : Additive (ClassGroup (𝓞 F₀)) →+ κ,
      (∀ (σ : F₀ ≃ₐ[ℚ] F₀) (I : (Ideal (𝓞 F₀))⁰),
        f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          χ σ * f (Additive.ofMul (ClassGroup.mk0 I))) → f = 0)
    (hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S) {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = inflChar F₀ χ g) {δ : AbsoluteGaloisGroup ℚ}
    (hδ : inflChar F₀ χ δ ≠ 1) (τ : ∀ v, SepClosureEmb ℚ v) {c : H1 G_S (CharMod ψ)}
    (hc : ∀ v ∈ S, charLocalRes ψ (localToGaloisGroupS ℚ S v (τ v)) c = 0) : c = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hZ := mem_Z1_iff.1 z.2
  set z' : AbsoluteGaloisGroup ℚ → κ := fun g ↦ z.1 (restrictionS ℚ Ω S g) with hz'
  have hz : ∀ g h, z' (g * h) = z' g + inflChar F₀ χ g * z' h := by
    intro g h
    simp only [z', map_mul]
    rw [hZ.2, CharMod.smul_def, hψ]
    exact add_comm _ _
  have hlc : IsLocallyConstant z' := by
    have h1 : IsLocallyConstant (fun h : G_S ↦ (z.1 h : CharMod ψ)) :=
      (IsLocallyConstant.iff_continuous _).2 hZ.1
    exact h1.comp_continuous (restrictionS ℚ Ω S).continuous
  have hzS : ∀ g ∈ (maxUnramifiedOutside ℚ Ω S).fixingSubgroup, z' g = 0 := fun g hg ↦ by
    simp only [z', (restrictionS_eq_one_iff ℚ Ω S).2 hg]
    exact map_one_of_mem_Z1 (M := CharMod ψ) z.2
  have hloc : ∀ v ∈ S, ∃ τ : SepClosureEmb ℚ v, ∃ x : κ,
      ∀ d, z' (sepClosureEmbMap τ d) = inflChar F₀ χ (sepClosureEmbMap τ d) * x - x := by
    intro v hv
    obtain ⟨x, hx⟩ := (charLocalRes_mk_eq_zero_iff _ z).1 (hc v hv)
    refine ⟨τ v, x, fun d ↦ ?_⟩
    have h1 := hx d
    rw [localToGaloisGroupS_eq_restrictionS, hψ] at h1
    exact h1
  have hN : ∀ n ∈ F₀.fixingSubgroup, z' n = 0 := fun n hn ↦
    eq_zero_of_mem_fixingSubgroup_of_locallyTrivial hHerb hz hlc S hF₀S hzS hloc hn
  obtain ⟨x, hx⟩ := exists_eq_coboundary_of_eq_zero hz hN mem_fixingSubgroup_commutator hδ
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨x, fun h ↦ ?_⟩
  obtain ⟨g, rfl⟩ := restrictionS_surjective ℚ Ω S h
  show ψ (restrictionS ℚ Ω S g) * x - x = z.1 (restrictionS ℚ Ω S g)
  rw [hψ]
  exact (hx g).symm

end Vanishing

/-! ## The cyclotomic character on decomposition groups -/

section CycloLocal

/-- `g ∈ G_K` raises `ℓ`-th roots of unity of `Kˢ` to the power `ω(g)`. -/
theorem apply_eq_pow_cycloCharMod (Kv : Type) [Field Kv] (ℓ : ℕ) [NeZero ℓ] [NeZero (ℓ : Kv)]
    (g : AbsoluteGaloisGroup Kv) {y : SeparableClosure Kv} (hy : y ^ ℓ = 1) :
    g y = y ^ (cycloCharMod Kv ℓ g : ZMod ℓ).val := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne ℓ)] at hy
    exact zero_ne_one hy
  have ht : Units.mk0 y hy0 ∈ rootsOfUnity ℓ (SeparableClosure Kv) := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using hy)
  exact modularCyclotomicCharacter.spec (SeparableClosure Kv)
    (natCard_rootsOfUnity_separableClosure Kv ℓ)
    (MulSemiringAction.toRingAut (AbsoluteGaloisGroup Kv) (SeparableClosure Kv) g) ht

/-- **`ω` commutes with the decomposition maps**: `ω_ℚ(ι_τ(d)) = ω_{ℚ_v}(d)`. -/
theorem cycloCharMod_sepClosureEmbMap {v : HeightOneSpectrum (𝓞 ℚ)} (ℓ : ℕ) [NeZero ℓ]
    (τ : SepClosureEmb ℚ v) (d : AbsoluteGaloisGroup (v.adicCompletion ℚ)) :
    cycloCharMod (v.adicCompletion ℚ) ℓ d = cycloCharMod ℚ ℓ (sepClosureEmbMap τ d) := by
  refine Units.ext ?_
  rw [cycloCharMod_eq_of_forall (m := (cycloCharMod ℚ ℓ (sepClosureEmbMap τ d) : ZMod ℓ).val),
    ZMod.natCast_zmod_val]
  intro x hx
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) ℓ
  have hτζ := hζ.map_of_injective (f := τ) τ.injective
  obtain ⟨i, -, rfl⟩ := hτζ.eq_pow_of_pow_eq_one hx
  have hy : (ζ ^ i) ^ ℓ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [← map_pow, ← sepClosureEmbMap_commutes τ d, apply_eq_pow_cycloCharMod ℚ ℓ _ hy, map_pow]

/-- A rational prime `ℓ` lies outside every height-one prime of `𝓞 ℚ` other than `(ℓ)`. -/
theorem natCast_notMem_asIdeal_rat {v : HeightOneSpectrum (𝓞 ℚ)} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hv : Rat.HeightOneSpectrum.natGenerator v ≠ ℓ) : (ℓ : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd Rat.ringOfIntegersEquiv h
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast] at h'
  exact hv ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h')

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **`ψ = ω^j` on `G_{ℚ,S}` restricts to `ω^j` on every decomposition group.** -/
theorem comp_localToGaloisGroupS_eq_cycloPow {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] [CharP κ ℓ]
    {ψ : G_S →* κ} {j : ℕ}
    (hψ : ∀ g, ψ (restrictionS ℚ (SeparableClosure ℚ) S g) = cycloPow ℚ ℓ κ j g)
    (v : HeightOneSpectrum (𝓞 ℚ)) (τ : SepClosureEmb ℚ v) :
    ψ.comp (localToGaloisGroupS ℚ S v τ : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S) =
      cycloPow (v.adicCompletion ℚ) ℓ κ j := by
  ext d
  show ψ (localToGaloisGroupS ℚ S v τ d) = _
  rw [localToGaloisGroupS_eq_restrictionS, hψ, cycloPow_apply, cycloPow_apply, cycloCharIn_apply,
    cycloCharIn_apply, cycloCharMod_sepClosureEmbMap ℓ τ d]

end CycloLocal

/-! ## The Selmer index bound -/

section SelmerOrder

local notation "Ω" => SeparableClosure ℚ

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- `H¹(G_{ℚ,S}, κ(ψ))` is finite for finite `S` and finite `κ`. -/
theorem finite_H1_charMod_rat (hSfin : S.Finite) {κ : Type} [Field κ] [Finite κ] (ψ : G_S →* κ)
    [ContinuousSMul G_S (CharMod ψ)] : Finite (H1 G_S (CharMod ψ)) := by
  have : Finite (continuousCohomology 1 (ofDiscreteModule ℤ G_S (CharMod ψ))) :=
    finite_H1_galoisGroupS S hSfin (CharMod ψ)
  exact Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology G_S (CharMod ψ)).symm.toEquiv

variable {F₀ : IntermediateField ℚ Ω} [IsGalois ℚ F₀] [NumberField F₀] [IsTotallyComplex F₀]
  [IsMulCommutative (F₀ ≃ₐ[ℚ] F₀)] {κ : Type} [Field κ] {χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ}

/-- **Herbrand plus the index bound.** If the `χ`-part of `Cl(F₀)` vanishes, then a Selmer group of
`G_{ℚ,S}` that is strict at every place of `S` except `v₀` has at most `#H¹(ℚ_{v₀}, κ(ψ))`
elements: the subgroup strict at all of `S` is zero (`H1_eq_zero_of_locallyTrivial`), and relaxing
one place costs at most the local `H¹` (`natCard_selmerH1_le`). -/
theorem natCard_selmerH1_le_of_herbrand
    (hHerb : ∀ f : Additive (ClassGroup (𝓞 F₀)) →+ κ,
      (∀ (σ : F₀ ≃ₐ[ℚ] F₀) (I : (Ideal (𝓞 F₀))⁰),
        f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          χ σ * f (Additive.ofMul (ClassGroup.mk0 I))) → f = 0)
    (hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S) {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = inflChar F₀ χ g) {δ : AbsoluteGaloisGroup ℚ}
    (hδ : inflChar F₀ χ δ ≠ 1) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))))
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (hL : ∀ v ∈ S, v ≠ v₀ → L v = ⊥)
    [Finite (H1 G_S (CharMod ψ))]
    [Finite (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v₀ (τ v₀) :
        AbsoluteGaloisGroup (v₀.adicCompletion ℚ) →* G_S))))] :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤
      Nat.card (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
        (CharMod (ψ.comp (localToGaloisGroupS ℚ S v₀ (τ v₀) :
          AbsoluteGaloisGroup (v₀.adicCompletion ℚ) →* G_S)))) := by
  classical
  let L₁ : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))) := fun v ↦ if v ∈ S then ⊥ else ⊤
  have hle := natCard_selmerH1_le (L := L₁) (L' := L) v₀ fun v hv ↦ by
    by_cases hvS : v ∈ S
    · simp only [L₁, hvS, ↓reduceIte]
      exact (hL v hvS hv).le
    · simp only [L₁, hvS, ↓reduceIte]
      exact le_top
  have h0 : selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L₁ = ⊥ := by
    refine eq_bot_iff.2 fun c hc ↦ (AddSubgroup.mem_bot).2 ?_
    refine H1_eq_zero_of_locallyTrivial S hHerb hF₀S hψ hδ τ fun v hv ↦ ?_
    have h1 := mem_selmerH1_iff.1 hc v
    simp only [L₁, hv, ↓reduceIte, AddSubgroup.mem_bot] at h1
    exact h1
  rw [h0, AddSubgroup.card_bot, one_mul] at hle
  exact hle

end SelmerOrder

/-! ## Exact orders: `5.4.a.a` mod 13 and `11.4.a.a` mod 61 -/

section CycloSelmer

local notation "Ω" => SeparableClosure ℚ

/-- `#H¹(D, κ(ψ))` depends only on `ψ`. -/
theorem natCard_H1_charMod_congr {D : Type} [Group D] [TopologicalSpace D] {κ : Type} [Field κ]
    {ψ₁ ψ₂ : D →* κ} [ContinuousSMul D (CharMod ψ₁)] [ContinuousSMul D (CharMod ψ₂)]
    (h : ψ₁ = ψ₂) : Nat.card (H1 D (CharMod ψ₁)) = Nat.card (H1 D (CharMod ψ₂)) := by
  subst h
  rfl

/-- `H¹(G, κ(ψ))` is killed by the characteristic `ℓ` of `κ`. -/
theorem nsmul_H1_charMod_eq_zero {G : Type} [Group G] [TopologicalSpace G] {κ : Type} [Field κ]
    (ℓ : ℕ) [CharP κ ℓ] {ψ : G →* κ} [ContinuousSMul G (CharMod ψ)] (c : H1 G (CharMod ψ)) :
    ℓ • c = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hz : ℓ • z = 0 := by
    refine Subtype.ext (funext fun g ↦ ?_)
    have key (x : κ) : ℓ • x = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    exact key (z.1 g)
  rw [← QuotientAddGroup.mk_nsmul, hz, QuotientAddGroup.mk_zero]

/-- A finite group of prime exponent `ℓ` with a nonzero element and at most `ℓ` elements has
exactly `ℓ`. -/
theorem natCard_eq_of_le_of_ne_zero {A : Type*} [AddGroup A] [Finite A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hexp : ∀ a : A, ℓ • a = 0) (hle : Nat.card A ≤ ℓ) {a : A} (ha : a ≠ 0) : Nat.card A = ℓ := by
  have hord : addOrderOf a = ℓ :=
    (hℓ.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero (hexp a))).resolve_left
      fun h ↦ ha (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have hdvd : ℓ ∣ Nat.card A := hord ▸ addOrderOf_dvd_natCard a
  exact le_antisymm hle (Nat.le_of_dvd Nat.card_pos hdvd)

/-- **A nonzero class pins the order.** If a Selmer group with coefficients in a field of
characteristic `ℓ` has at most `ℓ` elements and contains a nonzero class, it has exactly `ℓ`. -/
theorem natCard_selmerH1_eq_of_mem {G : Type} [Group G] [TopologicalSpace G] {ℓ : ℕ}
    [Fact ℓ.Prime] {κ : Type} [Field κ] [CharP κ ℓ] {ψ : G →* κ} [ContinuousSMul G (CharMod ψ)]
    [Finite (H1 G (CharMod ψ))]
    {V : Type*} {Dv : V → Type} [∀ v, Group (Dv v)] [∀ v, TopologicalSpace (Dv v)]
    {ι : ∀ v, Dv v →ₜ* G} {L : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))}
    (hle : Nat.card (selmerH1 ψ ι L) ≤ ℓ) {c : H1 G (CharMod ψ)} (hc : c ∈ selmerH1 ψ ι L)
    (hc0 : c ≠ 0) : Nat.card (selmerH1 ψ ι L) = ℓ :=
  natCard_eq_of_le_of_ne_zero Fact.out
    (fun a ↦ Subtype.ext (nsmul_H1_charMod_eq_zero (κ := κ) ℓ a.1)) hle
    (a := ⟨c, hc⟩) fun h ↦ hc0 (congrArg Subtype.val h)

/-- The Stickelberger scalar commutes with ring maps of the coefficients. -/
theorem stickelbergerScalar_map {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {κ κ' : Type*} [CommRing κ] [CommRing κ'] (φ : κ →+* κ')
    (b : ℕ) (χ : Gal(K/ℚ) →* κˣ) :
    stickelbergerScalar m b ((Units.map φ.toMonoidHom).comp χ) =
      φ (stickelbergerScalar m b χ) := by
  simp [stickelbergerScalar, map_sum, map_mul]

/-- Every rational prime is the generator of a height-one prime of `𝓞 ℚ`. -/
theorem exists_natGenerator_eq {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Rat.HeightOneSpectrum.natGenerator v = p :=
  ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩,
    Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm _⟩

/-- `S = {q, ℓ}` is finite. -/
theorem finite_of_forall_natGenerator {S : Set (HeightOneSpectrum (𝓞 ℚ))} {q ℓ : ℕ}
    (hS : ∀ v, v ∈ S ↔ Rat.HeightOneSpectrum.natGenerator v = q ∨
      Rat.HeightOneSpectrum.natGenerator v = ℓ) : S.Finite :=
  ((Set.toFinite ({q, ℓ} : Set ℕ)).preimage
    Rat.HeightOneSpectrum.natGenerator_injective.injOn).subset fun v hv ↦ by
      simpa using (hS v).1 hv

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- **The cyclotomic case of the index bound.** Let `ψ = ω^j` on `G_{ℚ,S}` with values in a finite
field `κ` of characteristic `ℓ > 2`, `j` odd and `ℓ ∈ S`. If the Stickelberger scalar of `ω^j` at
`b = 2` is nonzero (so the `ω^j`-part of the class group of `ℚ(μ_ℓ)` vanishes), then a Selmer group
strict at every place of `S` other than `v₀` has at most `#H¹(ℚ_{v₀}, κ(ω^j))` elements. -/
theorem natCard_selmerH1_le_cycloPow {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : 2 < ℓ) {j : ℕ}
    (hj : Odd j)
    (hs : ∑ a : (ZMod ℓ)ˣ, ((2 * (a : ZMod ℓ).val / ℓ : ℕ) : ZMod ℓ) * ((a ^ j)⁻¹ : (ZMod ℓ)ˣ) ≠ 0)
    {κ : Type} [Field κ] [CharP κ ℓ] [Finite κ]
    (hSfin : S.Finite) (hℓS : ∀ v, v ∉ S → Rat.HeightOneSpectrum.natGenerator v ≠ ℓ)
    {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ κ j g)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))))
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (hL : ∀ v ∈ S, v ≠ v₀ → L v = ⊥)
    (h₀ : Nat.card (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
      (CharMod (cycloPow (v₀.adicCompletion ℚ) ℓ κ j))) ≠ 0) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤
      Nat.card (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
        (CharMod (cycloPow (v₀.adicCompletion ℚ) ℓ κ j))) := by
  classical
  have : NeZero ℓ := ⟨hℓp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω ℓ
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {ℓ} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {ℓ} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {ℓ} ℚ F₀
  have : IsTotallyComplex F₀ := IsCyclotomicExtension.Rat.isTotallyComplex F₀ hℓ
  have : IsMulCommutative (F₀ ≃ₐ[ℚ] F₀) := IsCyclotomicExtension.isMulCommutative {ℓ} ℚ F₀
  let φ : ZMod ℓ →+* κ := ZMod.castHom (dvd_refl ℓ) κ
  let χ : (F₀ ≃ₐ[ℚ] F₀) →* κˣ := (Units.map φ.toMonoidHom).comp (cycloGalPow ℓ F₀ j)
  have hHerb : ∀ f : Additive (ClassGroup (𝓞 F₀)) →+ κ,
      (∀ (σ : F₀ ≃ₐ[ℚ] F₀) (I : (Ideal (𝓞 F₀))⁰),
        f (Additive.ofMul (ClassGroup.mk0 ⟨σ • I.1, smul_mem_nonZeroDivisors_ringOfIntegers σ I.2⟩)) =
          χ σ * f (Additive.ofMul (ClassGroup.mk0 I))) → f = 0 := by
    intro f hf
    refine eq_zero_of_stickelbergerScalar_ne_zero (m := ℓ) hℓ.le (b := 2)
      ((Nat.coprime_primes Nat.prime_two hℓp.out).2 (by omega)) χ f hf ?_
    rw [stickelbergerScalar_map, stickelbergerScalar_comp_galEquivZMod]
    simp only [powMonoidHom_apply]
    exact fun h ↦ hs (ZMod.castHom_injective κ (h.trans (map_zero φ).symm))
  have hinfl (g : AbsoluteGaloisGroup ℚ) : inflChar F₀ χ g = cycloPow ℚ ℓ κ j g := by
    simp only [inflChar_apply, cycloPow_apply, cycloCharIn, MonoidHom.comp_apply,
      cycloCharMod_eq_galEquivZMod F₀]
    simp [χ, φ, cycloGalPow]
  have hψ' (g : AbsoluteGaloisGroup ℚ) : ψ (restrictionS ℚ Ω S g) = inflChar F₀ χ g :=
    (hψ g).trans (hinfl g).symm
  obtain ⟨σ, hσ⟩ := (galEquivZMod ℓ F₀).surjective (-1)
  have hδ : inflChar F₀ χ (σ.liftNormal Ω) ≠ 1 := by
    rw [inflChar_apply, σ.restrict_liftNormal Ω]
    have h2 : ringChar κ ≠ 2 := by rw [ringChar.eq κ ℓ]; omega
    simpa [χ, φ, cycloGalPow, hσ, hj.neg_one_pow] using Ring.neg_one_ne_one_of_char_ne_two h2
  have hF₀S : F₀ ≤ maxUnramifiedOutside ℚ Ω S :=
    le_maxUnramifiedOutside_iff.2 fun v hv Q _ _ ↦
      IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F₀ ℓ
        (natCast_notMem_asIdeal_rat hℓp.out (hℓS v hv)) Q
  have := finite_H1_charMod_rat S hSfin ψ
  have hcard := natCard_H1_charMod_congr (comp_localToGaloisGroupS_eq_cycloPow S hψ v₀ (τ v₀))
  have : Finite (H1 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v₀ (τ v₀) :
        AbsoluteGaloisGroup (v₀.adicCompletion ℚ) →* G_S)))) :=
    Nat.finite_of_card_ne_zero (hcard ▸ h₀)
  rw [← hcard]
  exact natCard_selmerH1_le_of_herbrand S (χ := χ) hHerb hF₀S hψ' hδ τ L v₀ hL

end CycloSelmer

/-! ### The four examples -/

section Examples

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenSelmer : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneSelmer : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

/-- A local condition at a place where `H¹` has one element is `⊥`. -/
theorem eq_bot_of_natCard_H1_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] [CharP κ ℓ]
    {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)] {j : ℕ}
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ κ j g)
    (v : HeightOneSpectrum (𝓞 ℚ)) (τ : SepClosureEmb ℚ v)
    (h1 : Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) ℓ κ j))) = 1)
    (L : AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v τ :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))))) : L = ⊥ := by
  have hc := (natCard_H1_charMod_congr (comp_localToGaloisGroupS_eq_cycloPow S hψ v τ)).trans h1
  have : Subsingleton (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v τ :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))) :=
    (Nat.card_eq_one_iff_unique.1 hc).1
  exact AddSubgroup.eq_bot_of_subsingleton L

/-- **`5.4.a.a` mod 13, the `χ̄³ = ω³` side.** With `S = {5, 13}`, coefficients `κ ≅ 𝔽₁₃` and any local
conditions (at `5` they are forced to be zero), the Selmer group of `κ(ω³)` has at most `13`
elements, and exactly `13` once it contains a nonzero class (the Ribet class). -/
theorem natCard_selmerH1_five_four_three {κ : Type} [Field κ] [CharP κ 13] [Finite κ] (hκ : Nat.card κ = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 3 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))))) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 13 ∧
      ∀ c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L, c ≠ 0 →
        Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) = 13 := by
  have hSfin := finite_of_forall_natGenerator hS
  have := finite_H1_charMod_rat S hSfin ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 13) (by norm_num)
  have hc := ((natCard_H1_ell13_cycloPow v₀ κ hv₀).1).trans hκ
  have hle : Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 13 := by
    refine (natCard_selmerH1_le_cycloPow S (by norm_num) (by decide) stickelbergerScalar_thirteen_three hSfin
      (fun v hv h ↦ hv ((hS v).2 (Or.inr h))) hψ τ L v₀ (fun v hv hne ↦ ?_)
      (by rw [hc]; norm_num)).trans hc.le
    have hq : natGen v = 5 := ((hS v).1 hv).resolve_right fun h ↦
      hne (Rat.HeightOneSpectrum.natGenerator_injective (h.trans hv₀.symm))
    exact eq_bot_of_natCard_H1_eq_one S hψ v (τ v) (natCard_H1_q5_cycloPow_three v κ hq) (L v)
  exact ⟨hle, fun c hc hc0 ↦ natCard_selmerH1_eq_of_mem hle hc hc0⟩

/-- **`5.4.a.a` mod 13, the `χ̄⁻³ = ω⁹` side.** With `S = {5, 13}`, coefficients `κ ≅ 𝔽₁₃` and local
conditions strict at `13`, the Selmer group of `κ(ω⁹)` has at most `13` elements, and exactly `13`
once it contains a nonzero class. -/
theorem natCard_selmerH1_five_four_nine {κ : Type} [Field κ] [CharP κ 13] [Finite κ] (hκ : Nat.card κ = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 κ 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))))
    (hL : ∀ v, natGen v = 13 → L v = ⊥) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 13 ∧
      ∀ c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L, c ≠ 0 →
        Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) = 13 := by
  have hSfin := finite_of_forall_natGenerator hS
  have := finite_H1_charMod_rat S hSfin ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 5) (by norm_num)
  have hc := ((natCard_H1_q5_cycloPow_nine v₀ κ hv₀).1).trans hκ
  have hle : Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 13 :=
    (natCard_selmerH1_le_cycloPow S (by norm_num) (by decide) stickelbergerScalar_thirteen_nine hSfin
      (fun v hv h ↦ hv ((hS v).2 (Or.inr h))) hψ τ L v₀
      (fun v hv hne ↦ hL v (((hS v).1 hv).resolve_left fun h ↦
        hne (Rat.HeightOneSpectrum.natGenerator_injective (h.trans hv₀.symm))))
      (by rw [hc]; norm_num)).trans hc.le
  exact ⟨hle, fun c hc hc0 ↦ natCard_selmerH1_eq_of_mem hle hc hc0⟩

/-- **`11.4.a.a` mod `(61, √3 − 8)`, the `χ̄³ = ω³` side.** With `S = {11, 61}`, coefficients `κ ≅ 𝔽₆₁`
and any local conditions (at `11` they are forced to be zero), the Selmer group of `κ(ω³)` has at
most `61` elements, and exactly `61` once it contains a nonzero class. -/
theorem natCard_selmerH1_eleven_four_three {κ : Type} [Field κ] [CharP κ 61] [Finite κ] (hκ : Nat.card κ = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 3 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))))) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 61 ∧
      ∀ c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L, c ≠ 0 →
        Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) = 61 := by
  have hSfin := finite_of_forall_natGenerator hS
  have := finite_H1_charMod_rat S hSfin ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 61) (by norm_num)
  have hc := ((natCard_H1_ell61_cycloPow v₀ κ hv₀).1).trans hκ
  have hle : Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 61 := by
    refine (natCard_selmerH1_le_cycloPow S (by norm_num) (by decide) stickelbergerScalar_sixtyOne_three hSfin
      (fun v hv h ↦ hv ((hS v).2 (Or.inr h))) hψ τ L v₀ (fun v hv hne ↦ ?_)
      (by rw [hc]; norm_num)).trans hc.le
    have hq : natGen v = 11 := ((hS v).1 hv).resolve_right fun h ↦
      hne (Rat.HeightOneSpectrum.natGenerator_injective (h.trans hv₀.symm))
    exact eq_bot_of_natCard_H1_eq_one S hψ v (τ v) (natCard_H1_q11_cycloPow_three v κ hq) (L v)
  exact ⟨hle, fun c hc hc0 ↦ natCard_selmerH1_eq_of_mem hle hc hc0⟩

/-- **`11.4.a.a` mod `(61, √3 − 8)`, the `χ̄⁻³ = ω⁵⁷` side.** With `S = {11, 61}`, coefficients
`κ ≅ 𝔽₆₁` and local conditions strict at `61`, the Selmer group of `κ(ω⁵⁷)` has at most `61`
elements, and exactly `61` once it contains a nonzero class. -/
theorem natCard_selmerH1_eleven_four_fiftySeven {κ : Type} [Field κ] [CharP κ 61] [Finite κ] (hκ : Nat.card κ = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) {ψ : G_S →* κ}
    [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 κ 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    (L : ∀ v, AddSubgroup (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (ψ.comp (localToGaloisGroupS ℚ S v (τ v) :
        AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S)))))
    (hL : ∀ v, natGen v = 61 → L v = ⊥) :
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 61 ∧
      ∀ c ∈ selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L, c ≠ 0 →
        Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) = 61 := by
  have hSfin := finite_of_forall_natGenerator hS
  have := finite_H1_charMod_rat S hSfin ψ
  obtain ⟨v₀, hv₀⟩ := exists_natGenerator_eq (p := 11) (by norm_num)
  have hc := ((natCard_H1_q11_cycloPow_fiftySeven v₀ κ hv₀).1).trans hκ
  have hle : Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) L) ≤ 61 :=
    (natCard_selmerH1_le_cycloPow S (by norm_num) (by decide) stickelbergerScalar_sixtyOne_fiftySeven hSfin
      (fun v hv h ↦ hv ((hS v).2 (Or.inr h))) hψ τ L v₀
      (fun v hv hne ↦ hL v (((hS v).1 hv).resolve_left fun h ↦
        hne (Rat.HeightOneSpectrum.natGenerator_injective (h.trans hv₀.symm))))
      (by rw [hc]; norm_num)).trans hc.le
  exact ⟨hle, fun c hc hc0 ↦ natCard_selmerH1_eq_of_mem hle hc hc0⟩

end Examples

end TauTrack.GaloisSelmer
