module

public import TauTrack.GaloisSelmer.RibetKummerLine
public import TauTrack.EisensteinCongruences.EisensteinGalois

/-!
# The bridge to `ρ_f` (S74 §3k)

§3h and §3j take an integral `ρ : G_ℚ → M₂(O)` as a hypothesis, with upper-triangular reduction and
the Eisenstein congruence on its diagonal. This file derives those hypotheses from the classical
inputs about Deligne's `ρ_f`, stated without the lattice or the congruence (`NewformRep`).

## Step 1: the residual characteristic polynomial at every element

`ResidualFrob ϖ ℓ ρ a w S` is Eichler–Shimura modulo `ϖ`, at finite level: for a finite Galois
`L ⊆ ℚˢ` containing `μ_ℓ` through which `ρ mod ϖ` factors, an arithmetic Frobenius at an unramified
prime above `q ∉ S` acts with characteristic polynomial `X² − ā_q X + q^{w−1}`. With the congruence
`ā_q = 1 + q^{w−1}`, Chebotarev (TauCeti) puts every element of `G_ℚ` at a Frobenius, so `ρ mod ϖ`
has the characteristic polynomial `(X − 1)(X − ω^{w−1}(g))` at every `g`
(`charpoly_residue_eq_of_residualFrob`), and conversely (`residualFrob_iff`).

## Step 2: a stable line

Brauer–Nesbitt (TauCeti): a `2`-dimensional representation over a field with the characteristic
polynomials of `1 ⊕ χ` has a stable line (`exists_stable_line`).

## Step 3: the Eisenstein lattice

A stable line gives a triangular lattice; trace and determinant fix its diagonal up to order; in the
wrong order Ribet's lemma reverses it (`exists_lattice`). Congruence subgroups, unramifiedness, the
span of the image and ordinary lines all move with a change of lattice.

## Step 4: the cited inputs

`NewformRep` records Deligne's `ρ_f` on a lattice: continuity, unramified outside `S`,
Eichler–Shimura modulo `ϖ`, absolute irreducibility (Ribet 1977) and the ordinary line at `ℓ`
(Wiles 1988). Under the Eisenstein congruence, `NewformRep.exists_eisensteinLattice` gives a lattice
`ρ'` with reduction `(1 *; 0 ω^{w−1})` carrying every hypothesis of §3h–§3j.

## Step 5: the examples

For `5.4.a.a` mod 13 and `11.4.a.a` mod `(61, √3 − 8)`, the Ribet class of a lattice of `ρ_f`
spans the strict Selmer line and is `n • [3 c₁ + c₂]`, resp. `n • [31 c₁ + c₂]`
(`NewformRep.ribet_class_kummerLine_five_four_nine`,
`NewformRep.ribet_class_kummerLine_eleven_four_fiftySeven`), from `NewformRep` and the
congruences of `EisensteinCongruences/` alone. In the other order (`exists_lattice_swap`), the Ribet class of the `ω³`
twist spans the whole `H¹(G_{ℚ,S}, k(ω³))`, of order `ℓ`
(`NewformRep.ribet_H1_line_five_four_three`, `NewformRep.ribet_H1_line_eleven_four_three`).
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain
  IsLocalRing Polynomial

open scoped Pointwise nonZeroDivisors IntermediateField

namespace TauTrack.GaloisSelmer

open TauTrack.LatticeWalks.RibetWalk

section Residual

local notation "Ω" => SeparableClosure ℚ

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The congruence subgroup is normal. -/
theorem congrSubgroup_normal {G : Type} [Group G] (ρ : G →* M₂) (m : O) :
    (congrSubgroup ρ m).Normal := by
  refine ⟨fun n hn g i j ↦ ?_⟩
  have h1 : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e : ρ (g * n * g⁻¹) - 1 = ρ g * (ρ n - 1) * ρ g⁻¹ := by
    rw [map_mul, map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  rw [e]
  exact dvd_mul_entry (dvd_mul_entry' hn) i j

variable (ϖ : O) (ℓ : ℕ) in
/-- **Eichler–Shimura modulo `ϖ`, at finite level** (the cited content of Deligne's theorem used
here). For every finite Galois `L ⊆ ℚˢ` containing `μ_ℓ` with `ρ ≡ 1 mod ϖ` on `Gal(ℚˢ/L)`, every
prime `q ∉ S`
unramified in `L`, and every `g ∈ G_ℚ` restricting to an arithmetic Frobenius at a prime of `𝓞 L`
above `q`, the reduction of `ρ(g)` has characteristic polynomial `X² − ā_q X + q^{w−1}`. For
Deligne's `ρ_f` of weight `w` this holds with `a_q` the Hecke eigenvalues: `ρ_f mod ϖ` factors
through `Gal(L/ℚ)`, and there every Frobenius lifts to a Frobenius of `G_ℚ`. -/
def ResidualFrob (ρ : AbsoluteGaloisGroup ℚ →* M₂) (a : ℕ → ℤ) (w : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (L : IntermediateField ℚ Ω) [NumberField L] [IsGalois ℚ L],
    (∀ x : Ω, x ^ ℓ = 1 → x ∈ L) → L.fixingSubgroup ≤ congrSubgroup ρ ϖ →
    ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm 𝔭.asIdeal ∉ S →
    (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q) →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] (g : AbsoluteGaloisGroup ℚ),
      IsArithFrobAt (𝓞 ℚ) (g.restrictNormal L) Q →
        ((ρ g).map (residue O)).charpoly =
          X ^ 2 - C ((a (Ideal.absNorm 𝔭.asIdeal) : k)) * X +
            C ((Ideal.absNorm 𝔭.asIdeal : k) ^ (w - 1))

/-- **`ω` at a Frobenius.** If `μ_ℓ ⊆ L` and `g|_L` is an arithmetic Frobenius at a prime of
`𝓞 L` above `p ∤ ℓ`, then `ω(g) = p`. -/
theorem cycloCharMod_eq_absNorm_of_isArithFrobAt {ℓ : ℕ} [NeZero ℓ]
    {L : IntermediateField ℚ Ω} [NumberField L] [IsGalois ℚ L] (hμL : ∀ x : Ω, x ^ ℓ = 1 → x ∈ L)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (hℓ : (ℓ : 𝓞 ℚ) ∉ 𝔭.asIdeal) (Q : Ideal (𝓞 L))
    [Q.LiesOver 𝔭.asIdeal] {g : AbsoluteGaloisGroup ℚ}
    (hg : IsArithFrobAt (𝓞 ℚ) (g.restrictNormal L) Q) :
    (cycloCharMod ℚ ℓ g : ZMod ℓ) = Ideal.absNorm 𝔭.asIdeal := by
  refine cycloCharMod_eq_of_forall fun x hx ↦ ?_
  have hxL : x ∈ L := hμL x hx
  have h := AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one (ζ := (⟨x, hxL⟩ : L))
    (Subtype.ext (by simpa using hx)) 𝔭 hℓ Q hg
  have h' := congrArg Subtype.val h
  rw [AlgEquiv.restrictNormal_apply] at h'
  simpa using h'

/-- **The residual characteristic polynomial at every element** (Chebotarev). Let `ρ mod ϖ` be
locally constant (`ρ ≡ 1 mod ϖ` on an open subgroup), satisfy Eichler–Shimura modulo `ϖ`
(`ResidualFrob`), and let `ā_q = 1 + q^{w−1}` at the primes `q ∉ S`, with `ℓ ∈ S`. Then every
`g ∈ G_ℚ` acts through `ρ mod ϖ` with characteristic polynomial `(X − 1)(X − ω^{w−1}(g))`. -/
theorem charpoly_residue_eq_of_residualFrob {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {ϖ : O}
    {ρ : AbsoluteGaloisGroup ℚ →* M₂}
    (hU : IsOpen (congrSubgroup ρ ϖ : Set (AbsoluteGaloisGroup ℚ))) {a : ℕ → ℤ} {w : ℕ}
    {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (ha : ∀ q, q.Prime → q ∉ S → (a q : k) = 1 + (q : k) ^ (w - 1))
    (hρ : ResidualFrob ϖ ℓ ρ a w S) (g : AbsoluteGaloisGroup ℚ) :
    ((ρ g).map (residue O)).charpoly = (X - 1) * (X - C (cycloPow ℚ ℓ k (w - 1) g)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  -- `ℚ(μ_ℓ)` inside `ℚˢ`
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω ℓ
  let F₀ : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {ℓ} ℚ F₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F₀ := IsCyclotomicExtension.numberField {ℓ} ℚ F₀
  have : IsGalois ℚ F₀ := IsCyclotomicExtension.isGalois {ℓ} ℚ F₀
  -- the field cut out by `ρ mod ϖ` and `ω`
  let N : Subgroup (AbsoluteGaloisGroup ℚ) := congrSubgroup ρ ϖ ⊓ F₀.fixingSubgroup
  have hNo : IsOpen (N : Set (AbsoluteGaloisGroup ℚ)) := hU.inter F₀.fixingSubgroup_isOpen
  have := congrSubgroup_normal ρ ϖ
  have : F₀.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois F₀).2 inferInstance
  have hNn : N.Normal := Subgroup.normal_inf_normal _ _
  let L : IntermediateField ℚ Ω := IntermediateField.fixedField N
  have hLN : L.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, Subgroup.isClosed_of_isOpen _ hNo⟩
  have hfd : FiniteDimensional ℚ L := by
    refine (InfiniteGalois.isOpen_iff_finite _).1 ?_
    rw [hLN]
    exact hNo
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := by
    refine (InfiniteGalois.normal_iff_isGalois _).1 ?_
    rw [hLN]
    exact hNn
  have hfix : L.fixingSubgroup ≤ congrSubgroup ρ ϖ := hLN ▸ inf_le_left
  have hF₀L : F₀ ≤ L := (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).2 inf_le_right
  have hμL : ∀ x : Ω, x ^ ℓ = 1 → x ∈ L := fun x hx ↦ hF₀L (mem_of_pow_eq_one F₀ hx)
  -- Chebotarev: `g|_L` is a Frobenius at some prime `𝔭 ∉ S`
  have hT : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ S}.Finite :=
    S.finite_toSet.preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn
  obtain ⟨𝔭, h𝔭, h𝔭S⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L
    (ConjClasses.mk (g.restrictNormal L))).sdiff hT).nonempty
  obtain ⟨⟨Q, hQ⟩, hσ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have := hQ.1
  have := hQ.2
  have hS : Ideal.absNorm 𝔭.asIdeal ∉ S := h𝔭S
  have hq := Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭
  rw [hρ L hμL hfix 𝔭 hS
    (fun Q' _ _ ↦ NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q') Q g hσ,
    ha _ hq hS, cycloPow_apply, cycloCharIn_apply,
    cycloCharMod_eq_absNorm_of_isArithFrobAt hμL 𝔭
      (TauTrack.EisensteinCongruences.EisensteinGalois.natCast_notMem Fact.out hℓ 𝔭 hS) Q hσ,
    ZMod.val_natCast, ← CharP.cast_eq_mod k ℓ]
  exact TauTrack.EisensteinCongruences.EisensteinGalois.heckePoly_eq rfl

/-- **The converse.** Under the congruence `ā_q = 1 + q^{w−1}` (`q ∉ S`, `ℓ ∈ S`), a `ρ` whose
reduction has characteristic polynomial `(X − 1)(X − ω^{w−1}(g))` at every `g` satisfies
Eichler–Shimura modulo `ϖ`: at a Frobenius over `q`, `ω(g) = q`. -/
theorem residualFrob_of_charpoly {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {ϖ : O}
    {ρ : AbsoluteGaloisGroup ℚ →* M₂} {a : ℕ → ℤ} {w : ℕ} {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (ha : ∀ q, q.Prime → q ∉ S → (a q : k) = 1 + (q : k) ^ (w - 1))
    (h : ∀ g, ((ρ g).map (residue O)).charpoly = (X - 1) * (X - C (cycloPow ℚ ℓ k (w - 1) g))) :
    ResidualFrob ϖ ℓ ρ a w S := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  intro L _ _ hμL _ 𝔭 hS _ Q _ _ g hg
  rw [h g, cycloPow_apply, cycloCharIn_apply,
    cycloCharMod_eq_absNorm_of_isArithFrobAt hμL 𝔭
      (TauTrack.EisensteinCongruences.EisensteinGalois.natCast_notMem Fact.out hℓ 𝔭 hS) Q hg,
    ZMod.val_natCast, ← CharP.cast_eq_mod k ℓ,
    ha _ (Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭) hS]
  exact (TauTrack.EisensteinCongruences.EisensteinGalois.heckePoly_eq rfl).symm

/-- **Eichler–Shimura modulo `ϖ` is the residual Eisenstein shape.** For `ρ` continuous modulo `ϖ`,
under the congruence `ā_q = 1 + q^{w−1}` (`q ∉ S`, `ℓ ∈ S`): `ResidualFrob` holds exactly when
`ρ mod ϖ` has characteristic polynomial `(X − 1)(X − ω^{w−1}(g))` at every `g ∈ G_ℚ`, that is,
`(ρ mod ϖ)^{ss} ≅ 1 ⊕ ω^{w−1}` (the `G_ℚ` form of `five_four_galois`). -/
theorem residualFrob_iff {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {ϖ : O}
    {ρ : AbsoluteGaloisGroup ℚ →* M₂}
    (hU : IsOpen (congrSubgroup ρ ϖ : Set (AbsoluteGaloisGroup ℚ))) {a : ℕ → ℤ} {w : ℕ}
    {S : Finset ℕ} (hℓ : ℓ ∈ S)
    (ha : ∀ q, q.Prime → q ∉ S → (a q : k) = 1 + (q : k) ^ (w - 1)) :
    ResidualFrob ϖ ℓ ρ a w S ↔
      ∀ g, ((ρ g).map (residue O)).charpoly = (X - 1) * (X - C (cycloPow ℚ ℓ k (w - 1) g)) :=
  ⟨charpoly_residue_eq_of_residualFrob hU hℓ ha, residualFrob_of_charpoly hℓ ha⟩

/-- **Witness**: the trivial representation satisfies Eichler–Shimura modulo `ϖ` in weight `1`
with `a_q = 2`. -/
theorem residualFrob_one {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (ϖ : O) {S : Finset ℕ}
    (hℓ : ℓ ∈ S) : ResidualFrob ϖ ℓ (1 : AbsoluteGaloisGroup ℚ →* M₂) (fun _ ↦ 2) 1 S := by
  exact residualFrob_of_charpoly hℓ (fun q _ _ ↦ by norm_num) fun g ↦ by
    simp [Matrix.charpoly_one, cycloPow_apply, sq]

end Residual

/-! ## Step 2: a stable line -/

section StableLine

open Matrix

/-- **A stable line from the characteristic polynomials** (Brauer–Nesbitt, TauCeti). If every `g`
acts on `F²` with characteristic polynomial `(X − 1)(X − χ(g))`, `χ` a character, then some line is
stable: `ρ(g) v = c(g) v`. If the action is irreducible it is isomorphic to `1 ⊕ χ`, which fixes
`(1, 0)`; otherwise a proper subrepresentation of `F²` is a line. -/
theorem exists_stable_line {G : Type} [Group G] {F : Type} [Field F]
    (ρ : G →* Matrix (Fin 2) (Fin 2) F) (χ : G →* Fˣ)
    (h : ∀ g, (ρ g).charpoly = (X - 1) * (X - C (χ g : F))) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ ∃ c : G → F, ∀ g, ρ g *ᵥ v = c g • v := by
  let R : Representation F G (Fin 2 → F) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) F ≃ₐ[F] _).toRingEquiv.toMonoidHom.comp ρ
  have hR : ∀ g v, R g v = ρ g *ᵥ v := fun g v ↦ Matrix.toLin'_apply (ρ g) v
  by_cases hirr : R.IsIrreducible
  · let E : Representation F G (F × F) :=
      (Representation.ofLinearCharacter 1).prod (Representation.ofLinearCharacter χ)
    have hE : ∀ g, (R g).charpoly = (E g).charpoly := fun g ↦ by
      rw [show R g = Matrix.toLin' (ρ g) from rfl, Matrix.charpoly_toLin', h]
      simp [E, Representation.charpoly_prod_apply,
        Representation.charpoly_ofLinearCharacter_apply]
    obtain ⟨e₁⟩ := R.nonempty_equiv_semisimplification_of_isIrreducible
    obtain ⟨e₂⟩ := (Representation.nonempty_equiv_semisimplification_iff_charpoly_eq R E).mpr hE
    obtain ⟨e₃⟩ := E.nonempty_equiv_semisimplification_iff.mpr inferInstance
    let f := e₁.symm.trans (e₂.trans e₃)
    refine ⟨f.symm (1, 0), fun h0 ↦ ?_, fun _ ↦ 1, fun g ↦ ?_⟩
    · have h1 := congrArg f h0
      rw [Representation.Equiv.apply_symm_apply, map_zero] at h1
      simp at h1
    · rw [← hR, one_smul]
      have h1 := LinearMap.congr_fun (f.symm.toIntertwiningMap.isIntertwining' g) (1, 0)
      have h2 : E g (1, 0) = (1, 0) := by simp [E]
      simp only [LinearMap.coe_comp, Function.comp_apply, h2] at h1
      exact h1.symm
  · have htop : (⊤ : Subrepresentation R).toSubmodule = ⊤ := rfl
    have hbot : (⊥ : Subrepresentation R).toSubmodule = ⊥ := rfl
    have : Nontrivial (Subrepresentation R) := ⟨⟨⊥, ⊤, fun h0 ↦ by
      have h1 := congrArg Subrepresentation.toSubmodule h0
      rw [htop, hbot] at h1
      exact bot_ne_top h1⟩⟩
    obtain ⟨W, hW⟩ : ∃ W : Subrepresentation R, ¬ (W = ⊥ ∨ W = ⊤) := by
      by_contra hall
      push Not at hall
      exact hirr ⟨fun W ↦ hall W⟩
    push Not at hW
    have hW0 : W.toSubmodule ≠ ⊥ := fun h0 ↦
      hW.1 (Subrepresentation.toSubmodule_injective (h0.trans hbot.symm))
    have hW2 : W.toSubmodule ≠ ⊤ := fun h0 ↦
      hW.2 (Subrepresentation.toSubmodule_injective (h0.trans htop.symm))
    have hlt := Submodule.finrank_lt hW2
    have hpos := Submodule.one_le_finrank_iff.2 hW0
    rw [Module.finrank_fin_fun] at hlt
    obtain ⟨⟨v, hvW⟩, hv0, hspan⟩ :=
      finrank_eq_one_iff'.1 (by omega : Module.finrank F W.toSubmodule = 1)
    refine ⟨v, fun h0 ↦ hv0 (Subtype.ext h0),
      fun g ↦ (hspan ⟨R g v, W.apply_mem_toSubmodule g hvW⟩).choose, fun g ↦ ?_⟩
    rw [← hR]
    exact (congrArg Subtype.val (hspan ⟨R g v, W.apply_mem_toSubmodule g hvW⟩).choose_spec).symm

end StableLine

/-! ## Step 3: the lattice -/

section Lattice

open Matrix

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {G : Type} [Group G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

/-- **Trace and determinant on a triangular lattice.** If `ρ mod ϖ` has characteristic polynomial
`(X − 1)(X − c(g))` and `ρ g · P = P · τ g` with `det P` a unit and `ϖ ∣ τ_{10}`, then the diagonal
of `τ mod ϖ` has sum `1 + c(g)` and product `c(g)`. -/
theorem diag_add_mul_of_charpoly (hϖ : Irreducible ϖ) {ρ τ : G →* M₂} {P : M₂} (hP : IsUnit P.det)
    (h : ∀ g, ρ g * P = P * τ g) (hc : ∀ g, ϖ ∣ τ g 1 0) {c : G → k}
    (hchar : ∀ g, ((ρ g).map (residue O)).charpoly = (X - 1) * (X - C (c g))) (g : G) :
    residue O (τ g 0 0) + residue O (τ g 1 1) = 1 + c g ∧
      residue O (τ g 0 0) * residue O (τ g 1 1) = c g := by
  set Pk := P.map (residue O)
  have hdet : IsUnit Pk.det := by
    rw [show Pk.det = residue O P.det from (RingHom.map_det (residue O) P).symm]
    exact hP.map _
  have hPk : IsUnit Pk := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hmap : (ρ g).map (residue O) * Pk = Pk * (τ g).map (residue O) := by
    rw [← Matrix.map_mul, h, Matrix.map_mul]
  have hτ : (τ g).map (residue O) = Pk⁻¹ * (ρ g).map (residue O) * Pk := by
    rw [Matrix.mul_assoc, hmap, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hcp : ((τ g).map (residue O)).charpoly = ((ρ g).map (residue O)).charpoly := by
    have := Matrix.charpoly_units_conj' hPk.unit ((ρ g).map (residue O))
    rw [IsUnit.unit_spec] at this
    rw [hτ, this]
  have h10 : residue O (τ g 1 0) = 0 := residue_eq_zero_of_dvd hϖ (hc g)
  have e := (Matrix.charpoly_fin_two _).symm.trans (hcp.trans (hchar g))
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at e
  have e' : (X - 1) * (X - C (c g)) = X ^ 2 - C (1 + c g) * X + C (c g) := by
    simp only [map_add, map_one]
    ring
  rw [e'] at e
  have h1 := congrArg (fun p : k[X] ↦ p.coeff 1) e
  have h0 := congrArg (fun p : k[X] ↦ p.coeff 0) e
  simp [coeff_X, coeff_C, h10] at h1 h0
  exact ⟨by linear_combination -h1, h0⟩

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- `det P · (σ(g) − 1) = adj P · (ρ(g) − 1) · P` when `ρ(g) P = P σ(g)`. -/
theorem det_smul_sub_one_eq {ρ σ : G →* M₂} {P : M₂} (h : ∀ g, ρ g * P = P * σ g) (g : G) :
    P.det • (σ g - 1) = P.adjugate * (ρ g - 1) * P := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, adjugate_mul,
    Matrix.mul_one, adjugate_mul]
  simp only [Matrix.smul_mul, Matrix.one_mul, smul_sub]

omit [IsDiscreteValuationRing O] in
/-- **Congruence subgroups move with the lattice**: `ρ ≡ 1 mod m · det P` gives `σ ≡ 1 mod m`. -/
theorem congrSubgroup_le_of_conj {ρ σ : G →* M₂} {P : M₂} (hP : P.det ≠ 0)
    (h : ∀ g, ρ g * P = P * σ g) (m : O) :
    congrSubgroup ρ (m * P.det) ≤ congrSubgroup σ m := by
  intro g hg i j
  have hd : m * P.det ∣ (P.adjugate * (ρ g - 1) * P) i j :=
    dvd_mul_entry (dvd_mul_entry' hg) i j
  rw [← det_smul_sub_one_eq h g, Matrix.smul_apply, smul_eq_mul, mul_comm P.det] at hd
  exact (mul_dvd_mul_iff_right hP).1 hd

/-- **The lattice with `ρ̄ = (1 *; 0 χ)`.** If every `ρ̄(g)` has characteristic polynomial
`(X − 1)(X − χ(g))` and `ρ(G)` spans `M₂(K)` (Ribet's hypothesis, cleared of denominators), some
lattice `P O²` has reduction upper triangular with diagonal `(1, χ)` in this order. A stable line
gives a triangular lattice (`exists_triangular`); trace and determinant fix its diagonal up to order
(`diag_eq_or_eq_of_trace_det`); in the wrong order, Ribet's lemma for the swapped diagonal
(`ribet_lemma_both`) moves to a lattice with the order reversed. -/
theorem exists_lattice (hϖ : Irreducible ϖ) (ρ : G →* M₂) (χ : G →* k)
    (hchar : ∀ g, ((ρ g).map (residue O)).charpoly = (X - 1) * (X - C (χ g)))
    {b : O} (hb : b ≠ 0) (hspan : ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = 1 ∧ residue O (σ g 1 1) = χ g := by
  obtain ⟨v, hv, c, hc⟩ := exists_stable_line ((residue O).mapMatrix.toMonoidHom.comp ρ)
    χ.toHomUnits fun g ↦ by simpa using hchar g
  obtain ⟨P, τ, hP, hτ, hτc⟩ := exists_triangular hϖ ρ hv c fun g ↦ by simpa using hc g
  have hP0 : P.det ≠ 0 := hP.ne_zero
  have htd := diag_add_mul_of_charpoly hϖ hP hτ (fun g ↦ (hτc g).1) hchar
  rcases diag_eq_or_eq_of_trace_det (a := resA τ) (d := resD τ) (χ := χ)
    (resA_mul hϖ τ fun g ↦ (hτc g).1) (resD_mul hϖ τ fun g ↦ (hτc g).1)
    (fun g ↦ (htd g).1) (fun g ↦ (htd g).2) with hd | hd
  · obtain ⟨-, ⟨Q, σ, hQ, hσ, hσc, -⟩⟩ := ribet_lemma_both hϖ τ (fun g ↦ (hτc g).1)
      (mul_ne_zero hb (pow_ne_zero 2 hP0)) (fullRank_conj hτ hspan)
    refine ⟨P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP0 hQ, fun g ↦ ?_, fun g ↦ ?_⟩
    · rw [← Matrix.mul_assoc, hτ, Matrix.mul_assoc, hσ, Matrix.mul_assoc]
    · obtain ⟨h1, h2, h3⟩ := hσc g
      exact ⟨h1, h2.trans (hd g).2, h3.trans (hd g).1⟩
  · exact ⟨P, τ, hP0, hτ, fun g ↦ ⟨(hτc g).1, (hd g).1, (hd g).2⟩⟩

/-- **The Eisenstein lattice, other order**: diagonal `(χ, 1)`. The swapped half of Ribet's lemma
applied to the lattice of `exists_lattice`. -/
theorem exists_lattice_swap (hϖ : Irreducible ϖ) (ρ : G →* M₂) (χ : G →* k)
    (hchar : ∀ g, ((ρ g).map (residue O)).charpoly = (X - 1) * (X - C (χ g)))
    {b : O} (hb : b ≠ 0) (hspan : ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      ∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = χ g ∧ residue O (σ g 1 1) = 1 := by
  obtain ⟨P, τ, hP, hτ, hτc⟩ := exists_lattice hϖ ρ χ hchar hb hspan
  obtain ⟨-, ⟨Q, σ, hQ, hσ, hσc, -⟩⟩ := ribet_lemma_both hϖ τ (fun g ↦ (hτc g).1)
    (mul_ne_zero hb (pow_ne_zero 2 hP)) (fullRank_conj hτ hspan)
  refine ⟨P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP hQ, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [← Matrix.mul_assoc, hτ, Matrix.mul_assoc, hσ, Matrix.mul_assoc]
  · obtain ⟨h1, h2, h3⟩ := hσc g
    exact ⟨h1, h2.trans (hτc g).2.2, h3.trans (hτc g).2.1⟩

end Lattice

/-! ## Step 4: the cited inputs about `ρ_f` -/

section Newform

open Matrix

local notation "Ω" => SeparableClosure ℚ
local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

variable (ϖ : O) (ℓ : ℕ) (a : ℕ → ℤ) (w : ℕ) (Sf : Finset ℕ)
  (S : Set (HeightOneSpectrum (𝓞 ℚ))) in
/-- **The `ϖ`-adic representation of a newform, as cited inputs.** For a newform `f` of weight `w`
and level `N`, with Hecke eigenvalues congruent to `a_q` modulo `ϖ`, and `ℓ` the residue
characteristic, Deligne's `ρ_f : G_ℚ → GL₂(O)` on a `G_ℚ`-stable lattice satisfies:

* `isOpen_congrSubgroup`: continuity for the `ϖ`-adic topology;
* `unramified`: unramified outside `S ⊇ {p ∣ Nℓ}` (Deligne; Carayol);
* `residualFrob`: Eichler–Shimura modulo `ϖ` at the primes outside `Sf ⊇ {p ∣ Nℓ}` (Deligne);
* `span_eq_top`: `ρ_f(G_ℚ)` spans `M₂(K)`, `K = Frac O`. Ribet (1977) proved `ρ_f ⊗ K`
  irreducible; complex conjugation has the distinct eigenvalues `±1`, so it is absolutely
  irreducible, and Burnside gives the span;
* `ordinary`: for `f` ordinary at `ℓ`, the restriction to every decomposition group at `ℓ` has a
  stable line whose character is `χ^{w−1}` times an unramified character (Deligne; Mazur–Wiles;
  Wiles 1988, Theorem 2.1.4). Its reduction is `ω^{w−1} ≠ 1` on inertia when `ℓ − 1 ∤ w − 1`;
  recorded here as `ε̄(t) ≠ 1` at one `t`. -/
structure NewformRep where
  /-- The representation on the lattice `O²`. -/
  ρ : AbsoluteGaloisGroup ℚ →* M₂
  isOpen_congrSubgroup :
    ∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ m : Set (AbsoluteGaloisGroup ℚ))
  unramified : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1
  residualFrob : ResidualFrob ϖ ℓ ρ a w Sf
  span_eq_top : Submodule.span (FractionRing O)
    (Set.range fun g ↦ (ρ g).map (algebraMap O (FractionRing O))) = ⊤
  ordinary : ∀ v, natGen v = ℓ → ∀ τ : SepClosureEmb ℚ v, ∃ u : Fin 2 → O, u ≠ 0 ∧
    ∃ ε : AbsoluteGaloisGroup (v.adicCompletion ℚ) → O,
      (∀ d, ρ (sepClosureEmbMap τ d) *ᵥ u = ε d • u) ∧ ∃ t, residue O (ε t) ≠ 1

/-- **The Eisenstein lattice of `ρ_f`.** Under the congruence `ā_q = 1 + q^{w−1}` (`q ∉ Sf`,
`ℓ ∈ Sf`), a change of lattice `P` carries `ρ_f` to `ρ'` with reduction `(1 *; 0 ω^{w−1})`, and
`ρ'` keeps every hypothesis of §3h–§3j: unramified outside `S`, continuous, `b • M` in the span of
its image, and an ordinary line at `ℓ` whose character differs from `ā = 1`. -/
theorem NewformRep.exists_eisensteinLattice {ϖ : O} {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {a : ℕ → ℤ} {w : ℕ} {Sf : Finset ℕ} {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (R : NewformRep ϖ ℓ a w Sf S) (hϖ : Irreducible ϖ) (hℓ : ℓ ∈ Sf)
    (ha : ∀ q, q.Prime → q ∉ Sf → (a q : k) = 1 + (q : k) ^ (w - 1)) :
    ∃ (P : M₂) (ρ' : AbsoluteGaloisGroup ℚ →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * ρ' g) ∧
      (∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ' g = 1) ∧
      (∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ' m : Set (AbsoluteGaloisGroup ℚ))) ∧
      (∀ g, ϖ ∣ ρ' g 1 0 ∧ residue O (ρ' g 0 0) = 1 ∧
        residue O (ρ' g 1 1) = cycloPow ℚ ℓ k (w - 1) g) ∧
      (∃ b : O, b ≠ 0 ∧ ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ')) ∧
      ∀ v, natGen v = ℓ → ∀ τ : SepClosureEmb ℚ v, ∃ u : Fin 2 → O, u ≠ 0 ∧
        ∃ ε : AbsoluteGaloisGroup (v.adicCompletion ℚ) → O,
          (∀ d, ρ' (sepClosureEmbMap τ d) *ᵥ u = ε d • u) ∧
          ∃ t, residue O (ε t) ≠ residue O (ρ' (sepClosureEmbMap τ t) 0 0) := by
  obtain ⟨b, hb, hspan⟩ :=
    exists_smul_mem_span_of_span_eq_top (FractionRing O) R.ρ R.span_eq_top
  have hchar := charpoly_residue_eq_of_residualFrob (R.isOpen_congrSubgroup ϖ hϖ.ne_zero) hℓ ha
    R.residualFrob
  obtain ⟨P, ρ', hP, h, hdiag⟩ := exists_lattice hϖ R.ρ (cycloPow ℚ ℓ k (w - 1)) hchar hb hspan
  refine ⟨P, ρ', hP, h, fun g hg ↦ conj_eq_one hP h (R.unramified g hg), fun m hm ↦ ?_, hdiag,
    ⟨b * P.det ^ 2, mul_ne_zero hb (pow_ne_zero 2 hP), fullRank_conj h hspan⟩,
    fun v hv τ ↦ ?_⟩
  · exact Subgroup.isOpen_mono (congrSubgroup_le_of_conj hP h m)
      (R.isOpen_congrSubgroup _ (mul_ne_zero hm hP))
  · obtain ⟨u, hu, ε, hε, t, ht⟩ := R.ordinary v hv τ
    refine ⟨P.adjugate *ᵥ u, adjugate_mulVec_ne_zero hP hu, ε,
      fun d ↦ adjugate_mulVec_eigen hP (h _) (hε d), t, ?_⟩
    rw [(hdiag _).2.1]
    exact ht

/-- **The Eisenstein lattice of `ρ_f`, other order**: reduction `(ω^{w−1} *; 0 1)`, unramified
outside `S`, continuous, `b • M` in the span of its image. These are the inputs of the `ω^{w−1}`
twist (§3h), which needs no ordinary line. -/
theorem NewformRep.exists_eisensteinLattice_swap {ϖ : O} {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {a : ℕ → ℤ} {w : ℕ} {Sf : Finset ℕ} {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (R : NewformRep ϖ ℓ a w Sf S) (hϖ : Irreducible ϖ) (hℓ : ℓ ∈ Sf)
    (ha : ∀ q, q.Prime → q ∉ Sf → (a q : k) = 1 + (q : k) ^ (w - 1)) :
    ∃ (P : M₂) (ρ' : AbsoluteGaloisGroup ℚ →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * ρ' g) ∧
      (∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ' g = 1) ∧
      (∀ m : O, m ≠ 0 → IsOpen (congrSubgroup ρ' m : Set (AbsoluteGaloisGroup ℚ))) ∧
      (∀ g, ϖ ∣ ρ' g 1 0 ∧ residue O (ρ' g 0 0) = cycloPow ℚ ℓ k (w - 1) g ∧
        residue O (ρ' g 1 1) = 1) ∧
      ∃ b : O, b ≠ 0 ∧ ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ') := by
  obtain ⟨b, hb, hspan⟩ :=
    exists_smul_mem_span_of_span_eq_top (FractionRing O) R.ρ R.span_eq_top
  have hchar := charpoly_residue_eq_of_residualFrob (R.isOpen_congrSubgroup ϖ hϖ.ne_zero) hℓ ha
    R.residualFrob
  obtain ⟨P, ρ', hP, h, hdiag⟩ :=
    exists_lattice_swap hϖ R.ρ (cycloPow ℚ ℓ k (w - 1)) hchar hb hspan
  refine ⟨P, ρ', hP, h, fun g hg ↦ conj_eq_one hP h (R.unramified g hg), fun m hm ↦ ?_, hdiag,
    b * P.det ^ 2, mul_ne_zero hb (pow_ne_zero 2 hP), fullRank_conj h hspan⟩
  exact Subgroup.isOpen_mono (congrSubgroup_le_of_conj hP h m)
    (R.isOpen_congrSubgroup _ (mul_ne_zero hm hP))

end Newform

/-! ## Step 5: the examples from the cited inputs -/

section Examples

open Matrix

local notation "Ω" => SeparableClosure ℚ
local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

local instance factPrimeThirteenBridge : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOneBridge : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

local notation "M₂" => Matrix (Fin 2) (Fin 2) O
local notation "k" => ResidueField O

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- `ρ_S` on a decomposition group is `ρ` along the decomposition map. -/
theorem galRepS_localToGaloisGroupS {ρ : AbsoluteGaloisGroup ℚ →* M₂}
    (hS : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1) {v : HeightOneSpectrum (𝓞 ℚ)}
    (τ : SepClosureEmb ℚ v) (d : AbsoluteGaloisGroup (v.adicCompletion ℚ)) :
    galRepS ℚ S ρ hS ((localToGaloisGroupS ℚ S v τ :
      AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S) d) = ρ (sepClosureEmbMap τ d) := by
  change galRepS ℚ S ρ hS (localToGaloisGroupS ℚ S v τ d) = _
  rw [localToGaloisGroupS_eq_restrictionS]
  exact galRepS_resS ℚ S ρ hS _

/-- An ordinary line of `ρ` on `G_{ℚ_v}` along `τ` is one of `ρ_S` along the local map. -/
theorem hasOrdinaryLine_galRepS {ρ : AbsoluteGaloisGroup ℚ →* M₂}
    (hS : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1) {v : HeightOneSpectrum (𝓞 ℚ)}
    (τ : SepClosureEmb ℚ v)
    (h : ∃ u : Fin 2 → O, u ≠ 0 ∧ ∃ ε : AbsoluteGaloisGroup (v.adicCompletion ℚ) → O,
      (∀ d, ρ (sepClosureEmbMap τ d) *ᵥ u = ε d • u) ∧
      ∃ t, residue O (ε t) ≠ residue O (ρ (sepClosureEmbMap τ t) 0 0)) :
    HasOrdinaryLine (galRepS ℚ S ρ hS)
      (localToGaloisGroupS ℚ S v τ : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S) := by
  obtain ⟨u, hu, ε, hε, t, ht⟩ := h
  refine ⟨u, hu, ε, fun d ↦ ?_, t, ?_⟩
  · rw [galRepS_localToGaloisGroupS]
    exact hε d
  · rw [galRepS_localToGaloisGroupS]
    exact ht

/-- **The character is `ā/d̄`.** A character `ψ` of `G_{ℚ,S}` equal to `ω^{j'}` on `G_ℚ` is the
character `ā/d̄` of a lattice with `ā = 1`, `d̄ = ω^j`, when `j + j' = ℓ − 1`. -/
theorem eq_extChar_of_cycloPow {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (hϖ : Irreducible ϖ)
    {ρ : AbsoluteGaloisGroup ℚ →* M₂} (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {j j' : ℕ} (hjj : j + j' = ℓ - 1)
    (ha : ∀ g, residue O (ρ g 0 0) = 1) (hd : ∀ g, residue O (ρ g 1 1) = cycloPow ℚ ℓ k j g)
    {ψ : G_S →* k} (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j' g) :
    ψ = extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) := by
  ext x
  obtain ⟨g, rfl⟩ := resS_surjective ℚ S x
  show ψ (restrictionS ℚ Ω S g) =
    extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) (restrictionS ℚ Ω S g)
  rw [hψ, extChar_galRepS_restrictionS S hϖ ρ hSρ hc, ha, hd, one_mul]
  exact eq_inv_of_mul_eq_one_right (cycloPow_mul_cycloPow_eq_one hjj g)

/-- **The character is `ā/d̄`, other order**: `ψ = ω^j` on `G_ℚ` is `ā/d̄` of a lattice with
`ā = ω^j`, `d̄ = 1`. -/
theorem eq_extChar_of_cycloPow_swap {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (hϖ : Irreducible ϖ)
    {ρ : AbsoluteGaloisGroup ℚ →* M₂} (hSρ : ∀ g ∈ inertiaOutsideSubgroup ℚ S, ρ g = 1)
    (hc : ∀ g, ϖ ∣ ρ g 1 0) {j : ℕ} (ha : ∀ g, residue O (ρ g 0 0) = cycloPow ℚ ℓ k j g)
    (hd : ∀ g, residue O (ρ g 1 1) = 1) {ψ : G_S →* k}
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j g) :
    ψ = extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) := by
  ext x
  obtain ⟨g, rfl⟩ := resS_surjective ℚ S x
  show ψ (restrictionS ℚ Ω S g) =
    extChar hϖ (galRepS ℚ S ρ hSρ) (dvd_galRepS_one_zero ℚ S hSρ hc) (restrictionS ℚ Ω S g)
  rw [hψ, extChar_galRepS_restrictionS S hϖ ρ hSρ hc, ha, hd, inv_one, mul_one]

/-- **Witness for the continuity hypothesis of the examples.** For `ψ = ω^{j'}` on `G_ℚ` with
`(w − 1) + j' = ℓ − 1`, the cited inputs make `k(ψ)` a continuous `G_{ℚ,S}`-module: `ψ` is `ā/d̄`
of the Eisenstein lattice, whose congruence subgroups are open. -/
theorem NewformRep.continuousSMul_charMod_of_cycloPow {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {a : ℕ → ℤ} {w : ℕ} {Sf : Finset ℕ} (R : NewformRep ϖ ℓ a w Sf S) (hϖ : Irreducible ϖ)
    (hℓ : ℓ ∈ Sf) (ha : ∀ q, q.Prime → q ∉ Sf → (a q : k) = 1 + (q : k) ^ (w - 1)) {j' : ℕ}
    (hj : (w - 1) + j' = ℓ - 1) {ψ : G_S →* k}
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ ℓ k j' g) :
    ContinuousSMul G_S (CharMod ψ) := by
  obtain ⟨P, ρ', hP, h, hSρ, hU, hdiag, -, -⟩ := R.exists_eisensteinLattice hϖ hℓ ha
  have hc : ∀ g, ϖ ∣ ρ' g 1 0 := fun g ↦ (hdiag g).1
  obtain rfl := eq_extChar_of_cycloPow S hϖ hSρ hc hj (fun g ↦ (hdiag g).2.1)
    (fun g ↦ (hdiag g).2.2) hψ
  exact continuousSMul_charMod_galRepS ℚ S hϖ hSρ hU (dvd_galRepS_one_zero ℚ S hSρ hc)

set_option maxHeartbeats 400000 in
/-- **`5.4.a.a` mod 13 from the cited inputs.** Let `R` be the `ϖ`-adic representation of `5.4.a.a`
(weight 4, level 5), with residue field `𝔽_13`, `S` the places over `5, 13`, and `ψ` a character of
`G_{ℚ,S}` with `ψ = ω^9` on `G_ℚ`. Then some lattice `P O²` of `ρ_f` gives a cocycle `z` of `k(ψ)`
whose class spans the Selmer group strict at 13 and equals `n • [3 c₁ + c₂]` with `0 < n < 13`, for
Kummer cocycles `c₁`, `c₂`. The only hypotheses on `ρ_f` are the fields of `NewformRep`. -/
theorem NewformRep.ribet_class_kummerLine_five_four_nine [CharP k 13] [Finite k]
    (hk : Nat.card k = 13) (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13)
    (hϖ : Irreducible ϖ) (R : NewformRep ϖ 13 TauTrack.EisensteinCongruences.FiveFour.newform5 4 {5, 13} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 k 9 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {13} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 13) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 13 = algebraMap (𝓞 F₀) Ω (kummerW 13 4 thirteenP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) k (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 13) k (kummerLog 13 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧
        selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 13 τ) =
          AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ)) ∧
        ∃ n : ℕ, 0 < n ∧ n < 13 ∧ (z : H1 G_S (CharMod ψ)) =
          n • ((3 • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) := by
  obtain ⟨P, ρ', hP, h, hSρ, hU, hdiag, ⟨b, hb, hspan⟩, hord⟩ :=
    R.exists_eisensteinLattice hϖ (by simp) fun q hq hqS ↦ by
      simpa using congrArg (ZMod.castHom (dvd_refl 13) k)
        (TauTrack.EisensteinCongruences.EisensteinGalois.newform5_prime hq fun h ↦ hqS (by simp [h]))
  have hc : ∀ g, ϖ ∣ ρ' g 1 0 := fun g ↦ (hdiag g).1
  obtain rfl := eq_extChar_of_cycloPow S hϖ hSρ hc (j := 3) (by norm_num)
    (fun g ↦ (hdiag g).2.1) (fun g ↦ (hdiag g).2.2) hψ
  obtain ⟨Q, σ, hQ, hσ, rest⟩ := TauTrack.GaloisSelmer.ribet_class_kummerLine_five_four_nine S
    hk hS hϖ ρ' hSρ hU hc hb (hspan _) (fun g ↦ (hdiag g).2.1) (fun g ↦ (hdiag g).2.2) τ
    (fun v hv ↦ hasOrdinaryLine_galRepS S hSρ (τ v) (hord v hv (τ v))) hζ hX₁0 hX₂0 hX₁ hX₂
    c₁ c₂ hc₁ hc₂
  refine ⟨P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP hQ, fun g ↦ ?_, rest⟩
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hσ, Matrix.mul_assoc]

-- Matching the `G_S` types unfolds `galoisGroupS` past the default recursion depth.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- **`11.4.a.a` mod `(61, √3 − 8)` from the cited inputs.** Let `R` be the `ϖ`-adic representation
of `11.4.a.a` (weight 4, level 11, coefficients in `ℤ[√3]`, `ϖ` over `(61, √3 − 8)`, `ā_q = h(q) + 8
G₂(q)`), with residue field `𝔽_61`, `S` the places over `11, 61`, and `ψ` a character of `G_{ℚ,S}`
with `ψ = ω^57` on `G_ℚ`. Then some lattice `P O²` of `ρ_f` gives a cocycle `z` of `k(ψ)` whose
class spans the Selmer group strict at 61 and equals `n • [31 c₁ + c₂]` with `0 < n < 61`, for
Kummer cocycles `c₁`, `c₂`. The only hypotheses on `ρ_f` are the fields of `NewformRep`. -/
theorem NewformRep.ribet_class_kummerLine_eleven_four_fiftySeven [CharP k 61] [Finite k]
    (hk : Nat.card k = 61) (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61)
    (hϖ : Irreducible ϖ) (R : NewformRep ϖ 61 TauTrack.EisensteinCongruences.EisensteinGalois.a11 4 {11, 61} S)
    {ψ : G_S →* k} [ContinuousSMul G_S (CharMod ψ)]
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 k 57 g) (τ : ∀ v, SepClosureEmb ℚ v)
    {F₀ : IntermediateField ℚ Ω} [IsCyclotomicExtension {61} ℚ F₀] [NumberField F₀]
    [IsGalois ℚ F₀] {ζ : F₀} (hζ : IsPrimitiveRoot ζ 61) {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0)
    (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₁ hζ.toInteger))
    (hX₂ : X₂ ^ 61 = algebraMap (𝓞 F₀) Ω (kummerW 61 4 sixtyOneP₂ hζ.toInteger))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) k (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl 61) k (kummerLog 61 (algebraMap (𝓞 F₀) Ω hζ.toInteger) X₂ n)) :
    ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧ (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧
        selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S 61 τ) =
          AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ)) ∧
        ∃ n : ℕ, 0 < n ∧ n < 61 ∧ (z : H1 G_S (CharMod ψ)) =
          n • ((31 • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) := by
  obtain ⟨P, ρ', hP, h, hSρ, hU, hdiag, ⟨b, hb, hspan⟩, hord⟩ :=
    R.exists_eisensteinLattice hϖ (by simp) fun q hq hqS ↦ by
      simpa using congrArg (ZMod.castHom (dvd_refl 61) k)
        (TauTrack.EisensteinCongruences.EisensteinGalois.a11_prime hq fun h ↦ hqS (by simp [h]))
  have hc : ∀ g, ϖ ∣ ρ' g 1 0 := fun g ↦ (hdiag g).1
  obtain rfl := eq_extChar_of_cycloPow S hϖ hSρ hc (j := 3) (by norm_num)
    (fun g ↦ (hdiag g).2.1) (fun g ↦ (hdiag g).2.2) hψ
  obtain ⟨Q, σ, hQ, hσ, rest⟩ :=
    TauTrack.GaloisSelmer.ribet_class_kummerLine_eleven_four_fiftySeven S hk hS hϖ ρ' hSρ hU hc
    hb (hspan _) (fun g ↦ (hdiag g).2.1) (fun g ↦ (hdiag g).2.2) τ
    (fun v hv ↦ hasOrdinaryLine_galRepS S hSρ (τ v) (hord v hv (τ v))) hζ hX₁0 hX₂0 hX₁ hX₂
    c₁ c₂ hc₁ hc₂
  refine ⟨P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP hQ, fun g ↦ ?_, rest⟩
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hσ, Matrix.mul_assoc]

/-- **`5.4.a.a`, the `ω³` twist, from the cited inputs.** For `R : NewformRep` of `5.4.a.a` mod 13
and `ψ` a character of `G_{ℚ,S}` with `ψ = ω³` on `G_ℚ`, some lattice `P O²` of `ρ_f` (the other
order, `ā = ω³`, `d̄ = 1`) gives a cocycle `z` of `k(ψ)` whose class spans the whole `H¹(G_{ℚ,S},
k(ψ))`, which has `13` elements. `k(ψ)` is a continuous module, and no ordinary line is needed. -/
theorem NewformRep.ribet_H1_line_five_four_three [CharP k 13] [Finite k] (hk : Nat.card k = 13)
    (hS : ∀ v, v ∈ S ↔ natGen v = 5 ∨ natGen v = 13) (hϖ : Irreducible ϖ)
    (R : NewformRep ϖ 13 TauTrack.EisensteinCongruences.FiveFour.newform5 4 {5, 13} S) {ψ : G_S →* k}
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 13 k 3 g) :
    ∃ _ : ContinuousSMul G_S (CharMod ψ), ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧
      (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧ AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ)) = ⊤ ∧
        Nat.card (H1 G_S (CharMod ψ)) = 13 := by
  obtain ⟨P, ρ', hP, h, hSρ, hU, hdiag, b, hb, hspan⟩ :=
    R.exists_eisensteinLattice_swap hϖ (by simp) fun q hq hqS ↦ by
      simpa using congrArg (ZMod.castHom (dvd_refl 13) k)
        (TauTrack.EisensteinCongruences.EisensteinGalois.newform5_prime hq fun h ↦ hqS (by simp [h]))
  have hc : ∀ g, ϖ ∣ ρ' g 1 0 := fun g ↦ (hdiag g).1
  obtain rfl := eq_extChar_of_cycloPow_swap S hϖ hSρ hc (j := 3) (fun g ↦ (hdiag g).2.1)
    (fun g ↦ (hdiag g).2.2) hψ
  have hcS := dvd_galRepS_one_zero ℚ S hSρ hc
  have inst := continuousSMul_charMod_galRepS ℚ S hϖ hSρ hU hcS
  obtain ⟨_, -, -, hcard⟩ := ribet_natCard_H1_five_four_three S hk hS hϖ ρ' hSρ hU hc hb (hspan _)
    (fun g ↦ (hdiag g).2.1) fun g ↦ (hdiag g).2.2
  obtain ⟨Q, σ, hQ, hσ, -, z, hz, hz0, -⟩ := ribet_class_selmer ℚ S hϖ ρ' hSρ hU hcS hb (hspan _)
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS)
    (extChar hϖ (galRepS ℚ S ρ' hSρ) hcS)
  refine ⟨inst, P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP hQ, fun g ↦ ?_, z, hz, hz0,
    ?_, hcard⟩
  · rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← galRepS_resS ℚ S ρ' hSρ g, hσ,
      Matrix.mul_assoc]
  · refine AddSubgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zmultiples, addOrderOf_eq_prime (nsmul_H1_charMod_eq_zero (κ := k) 13 _) hz0,
      hcard]

/-- **`11.4.a.a`, the `ω³` twist, from the cited inputs.** For `R : NewformRep` of `11.4.a.a` mod
`(61, √3 − 8)` and `ψ` a character of `G_{ℚ,S}` with `ψ = ω³` on `G_ℚ`, some lattice `P O²` of `ρ_f`
(the other order, `ā = ω³`, `d̄ = 1`) gives a cocycle `z` of `k(ψ)` whose class spans the whole
`H¹(G_{ℚ,S}, k(ψ))`, which has `61` elements. `k(ψ)` is a continuous module, and no ordinary line is
needed. -/
theorem NewformRep.ribet_H1_line_eleven_four_three [CharP k 61] [Finite k] (hk : Nat.card k = 61)
    (hS : ∀ v, v ∈ S ↔ natGen v = 11 ∨ natGen v = 61) (hϖ : Irreducible ϖ)
    (R : NewformRep ϖ 61 TauTrack.EisensteinCongruences.EisensteinGalois.a11 4 {11, 61} S) {ψ : G_S →* k}
    (hψ : ∀ g, ψ (restrictionS ℚ Ω S g) = cycloPow ℚ 61 k 3 g) :
    ∃ _ : ContinuousSMul G_S (CharMod ψ), ∃ (P : M₂) (σ : G_S →* M₂), P.det ≠ 0 ∧
      (∀ g, R.ρ g * P = P * σ (resS ℚ S g)) ∧
      ∃ z : Z1 G_S (CharMod ψ), z.1 = CharMod.ofFun _ (extFun σ) ∧
        (z : H1 G_S (CharMod ψ)) ≠ 0 ∧ AddSubgroup.zmultiples (z : H1 G_S (CharMod ψ)) = ⊤ ∧
        Nat.card (H1 G_S (CharMod ψ)) = 61 := by
  obtain ⟨P, ρ', hP, h, hSρ, hU, hdiag, b, hb, hspan⟩ :=
    R.exists_eisensteinLattice_swap hϖ (by simp) fun q hq hqS ↦ by
      simpa using congrArg (ZMod.castHom (dvd_refl 61) k)
        (TauTrack.EisensteinCongruences.EisensteinGalois.a11_prime hq fun h ↦ hqS (by simp [h]))
  have hc : ∀ g, ϖ ∣ ρ' g 1 0 := fun g ↦ (hdiag g).1
  obtain rfl := eq_extChar_of_cycloPow_swap S hϖ hSρ hc (j := 3) (fun g ↦ (hdiag g).2.1)
    (fun g ↦ (hdiag g).2.2) hψ
  have hcS := dvd_galRepS_one_zero ℚ S hSρ hc
  have inst := continuousSMul_charMod_galRepS ℚ S hϖ hSρ hU hcS
  obtain ⟨_, -, -, hcard⟩ := ribet_natCard_H1_eleven_four_three S hk hS hϖ ρ' hSρ hU hc hb (hspan _)
    (fun g ↦ (hdiag g).2.1) fun g ↦ (hdiag g).2.2
  obtain ⟨Q, σ, hQ, hσ, -, z, hz, hz0, -⟩ := ribet_class_selmer ℚ S hϖ ρ' hSρ hU hcS hb (hspan _)
  have := finite_H1_charMod_rat S (finite_of_forall_natGenerator hS)
    (extChar hϖ (galRepS ℚ S ρ' hSρ) hcS)
  refine ⟨inst, P * Q, σ, by rw [Matrix.det_mul]; exact mul_ne_zero hP hQ, fun g ↦ ?_, z, hz, hz0,
    ?_, hcard⟩
  · rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← galRepS_resS ℚ S ρ' hSρ g, hσ,
      Matrix.mul_assoc]
  · refine AddSubgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zmultiples, addOrderOf_eq_prime (nsmul_H1_charMod_eq_zero (κ := k) 61 _) hz0,
      hcard]

end Examples

end TauTrack.GaloisSelmer
