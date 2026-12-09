module

public import TauTrack.GaloisSelmer.Selmer
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.RatCompletion
public import TauCeti.Algebra.Module.ZMod.Dual
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Tactic.NormNum.Prime
public import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Local orders of `H¹(K_v, κ(ψ))` for characters (S74 §3f)

For a `p`-adic field `K_v`, a finite field `κ` of characteristic `ℓ` (with `ℓ` invertible in
`K_v`) and a continuous character `ψ : G_{K_v} → κˣ`, Tate's local Euler characteristic and local
duality (TauCeti's `natCard_H1_eq_mul` and `natCard_H2_eq_natCard_H0_internalHom`) give

  `#H¹(K_v, κ(ψ)) = #κ ^ ([ψ = 1] + [ψ = ω] + [p = ℓ]·[K_v : ℚ_p])`,

where `ω` is the mod-`ℓ` cyclotomic character (`natCard_H1_charMod_eq_pow`). For `ψ = ω^{a+1}`
at `v ∤ ℓ` with residue field of order `q`, the two brackets become `q^{a+1} = 1` and `q^a = 1`
in `ℤ/ℓ` (`natCard_H1_cycloPow`), since `ω` is the unramified character sending Frobenius to `q`.
At `v = ℓ` over `ℚ` the character `ω` is surjective (`Φ_ℓ` is irreducible over `ℚ_ℓ`), so the
brackets become `ℓ - 1 ∣ a + 1` and `ℓ - 1 ∣ a` (`natCard_H1_cycloPow_of_surjective`).

Examples (`5.4.a.a` mod `13` and `11.4.a.a` mod `61`, Ribet characters `ω^{±3}`):
* `H¹(ℚ_5, 𝔽₁₃(ω³)) = 0` and `H¹(ℚ_11, 𝔽₆₁(ω³)) = 0`: the local condition at `q` is automatic;
* `H¹(ℚ_5, 𝔽₁₃(ω⁹))` and `H¹(ℚ_11, 𝔽₆₁(ω⁵⁷))` are lines with no unramified class;
* `H¹(ℚ_ℓ, κ(ω^{±3}))` is a line at `ℓ = 13, 61`.

Two consequences for Selmer groups (`natCard_selmerH1_le`, `selmerH1_eq_of_subsingleton`):
relaxing the condition at one place multiplies the order by at most `#H¹(K_v, κ(ψ))`, and a place
with `H¹(K_v, κ(ψ)) = 0` imposes no condition.

The global order of `H¹(G_{ℚ,S}, κ(ψ))` needs the global Euler characteristic (Poitou–Tate),
which TauCeti does not have; see S74 §3f for the expected numbers.
-/

@[expose] public section

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory ValuativeRel

namespace TauTrack.GaloisSelmer

/-! ## The mod-`ℓ` cyclotomic character of `G_{K_v}` -/

section cyclo

variable (Kv : Type) [Field Kv] (ℓ : ℕ) [NeZero ℓ] [NeZero (ℓ : Kv)]

omit [NeZero ℓ] in
theorem natCard_rootsOfUnity_separableClosure :
    Nat.card (rootsOfUnity ℓ (SeparableClosure Kv)) = ℓ :=
  (Nat.card_congr Additive.toMul).symm.trans (natCard_kummerCoeff (NeZero.ne _).isUnit)

/-- **The mod-`ℓ` cyclotomic character** `ω : G_{K_v} → (ℤ/ℓ)ˣ`, `g(ζ) = ζ^{ω(g)}` on the
`ℓ`-th roots of unity of `K_vˢ` (Mathlib's `modularCyclotomicCharacter`). -/
noncomputable def cycloCharMod : AbsoluteGaloisGroup Kv →* (ZMod ℓ)ˣ :=
  (modularCyclotomicCharacter (SeparableClosure Kv)
    (natCard_rootsOfUnity_separableClosure Kv ℓ)).comp
    (MulSemiringAction.toRingAut (AbsoluteGaloisGroup Kv) (SeparableClosure Kv))

variable {Kv ℓ}

/-- `g` acts on `μ_ℓ` (written additively) as multiplication by `ω(g)`. -/
theorem smul_kummerCoeff_eq (g : AbsoluteGaloisGroup Kv) (ζ : KummerCoeff Kv ℓ) :
    g • ζ = (cycloCharMod Kv ℓ g : ZMod ℓ).val • ζ := by
  refine KummerCoeff.ext ?_
  have h := modularCyclotomicCharacter.spec (SeparableClosure Kv)
    (natCard_rootsOfUnity_separableClosure Kv ℓ)
    (MulSemiringAction.toRingAut (AbsoluteGaloisGroup Kv) (SeparableClosure Kv) g)
    (ζ.toMul).2
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass, toMul_nsmul, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  exact h

variable (Kv ℓ) in
/-- `ω` with values in a field `κ` of characteristic `ℓ`. -/
noncomputable def cycloCharIn (κ : Type) [Field κ] [CharP κ ℓ] : AbsoluteGaloisGroup Kv →* κ :=
  (ZMod.castHom (dvd_refl ℓ) κ).toMonoidHom.comp ((Units.coeHom (ZMod ℓ)).comp (cycloCharMod Kv ℓ))

theorem cycloCharIn_apply {κ : Type} [Field κ] [CharP κ ℓ] (g : AbsoluteGaloisGroup Kv) :
    cycloCharIn Kv ℓ κ g = ((cycloCharMod Kv ℓ g : ZMod ℓ).val : κ) :=
  ZMod.cast_eq_val _

end cyclo

/-! ## `H⁰` of `κ(ψ)` and of its Tate dual -/

section duals

variable {Kv : Type} [Field Kv] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Kv)]
  {κ : Type} [Field κ] [CharP κ ℓ] (ψ : AbsoluteGaloisGroup Kv →* κ)

/-- `H⁰(K_v, κ(ψ)) = κ` when `ψ` is trivial. -/
theorem H0_charMod_eq_top (h : ∀ g, ψ g = 1) : H0 (AbsoluteGaloisGroup Kv) (CharMod ψ) = ⊤ :=
  eq_top_iff.2 fun x _ g ↦ show ψ g * (show κ from x) = x by rw [h g, one_mul]

omit [Fact ℓ.Prime] [NeZero (ℓ : Kv)] in
/-- `κ(ψ)` is killed by `ℓ`. -/
theorem nsmul_charMod_eq_zero (x : CharMod ψ) : ℓ • x = 0 :=
  show ℓ • (show κ from x) = 0 by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- **The invariants of the Tate dual `Hom(κ(ψ), μ_ℓ)` are everything when `ψ = ω`**: every
additive map commutes with the action, since `ψ(g)` and `ω(g)` are the same integer mod `ℓ`. -/
theorem H0_tateDual_charMod_eq_top
    (h : ∀ g, ψ g = cycloCharIn Kv ℓ κ g) :
    H0 (AbsoluteGaloisGroup Kv)
      (InternalHom (AbsoluteGaloisGroup Kv) (CharMod ψ) (KummerCoeff Kv ℓ)) = ⊤ := by
  refine eq_top_iff.2 fun φ _ g ↦ ?_
  rw [InternalHom.smul_eq_self_iff]
  intro x
  rw [smul_kummerCoeff_eq, ← map_nsmul]
  congr 1
  show ψ g * (show κ from x) = ((cycloCharMod Kv ℓ g : ZMod ℓ).val • (show κ from x))
  rw [h g, cycloCharIn_apply, nsmul_eq_mul]

/-- **The invariants of the Tate dual vanish when `ψ ≠ ω`**: an equivariant `φ` kills
`(ψ(g) − ω(g)) x` for every `x`, and `ψ(g) − ω(g)` is a unit. -/
theorem H0_tateDual_charMod_eq_bot
    (h : ∃ g, ψ g ≠ cycloCharIn Kv ℓ κ g) :
    H0 (AbsoluteGaloisGroup Kv)
      (InternalHom (AbsoluteGaloisGroup Kv) (CharMod ψ) (KummerCoeff Kv ℓ)) = ⊥ := by
  obtain ⟨g, hg⟩ := h
  refine eq_bot_iff.2 fun φ hφ ↦ ?_
  have hφg := InternalHom.smul_eq_self_iff.1 (hφ g)
  set m := (cycloCharMod Kv ℓ g : ZMod ℓ).val with hm
  have hc : ψ g - (m : κ) ≠ 0 := by rwa [sub_ne_zero, hm, ← cycloCharIn_apply]
  have key : ∀ x : κ, φ.toAddMonoidHom (show CharMod ψ from (ψ g - (m : κ)) * x) = 0 := by
    intro x
    have hx := hφg (show CharMod ψ from x)
    rw [smul_kummerCoeff_eq, ← map_nsmul] at hx
    have hsub : (show CharMod ψ from (ψ g - (m : κ)) * x) =
        g • (show CharMod ψ from x) - m • (show CharMod ψ from x) := by
      show (ψ g - (m : κ)) * x = ψ g * x - m • x
      rw [sub_mul, nsmul_eq_mul]
    rw [hsub, map_sub, hx, sub_self]
  refine (AddSubgroup.mem_bot).2 (InternalHom.ext (AddMonoidHom.ext fun x ↦ ?_))
  have := key ((ψ g - (m : κ))⁻¹ * (show κ from x))
  rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at this

/-- `Hom(κ(ψ), μ_ℓ)` has `#κ` elements. -/
theorem natCard_internalHom_charMod :
    Nat.card (InternalHom (AbsoluteGaloisGroup Kv) (CharMod ψ) (KummerCoeff Kv ℓ)) =
      Nat.card κ := by
  have e : InternalHom (AbsoluteGaloisGroup Kv) (CharMod ψ) (KummerCoeff Kv ℓ) ≃
      (CharMod ψ →+ KummerCoeff Kv ℓ) :=
    ⟨InternalHom.toAddMonoidHom, InternalHom.of _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, (kummerCoeffAddEquivZMod (NeZero.ne (ℓ : Kv)).isUnit).natCard_addMonoidHom_zmod
    (nsmul_charMod_eq_zero ψ)]
  rfl

end duals

/-! ## The order of `H¹(K_v, κ(ψ))` -/

section count

variable {Kv : Type} [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
  [IsNonarchimedeanLocalField Kv] (p : ℕ) [Fact p.Prime] [FinitePadicExtension Kv p]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Kv)] {κ : Type} [Field κ] [Finite κ] [CharP κ ℓ]
  (ψ : AbsoluteGaloisGroup Kv →* κ) [ContinuousSMul (AbsoluteGaloisGroup Kv) (CharMod ψ)]

omit [Fact ℓ.Prime] in
/-- **Tate's local Euler characteristic and local duality for `κ(ψ)`**:
`#H¹ = #H⁰(κ(ψ)) · #H⁰(Hom(κ(ψ), μ_ℓ)) · p^{[K_v : ℚ_p] v_p(#κ)}`. -/
theorem natCard_H1_charMod :
    Nat.card (H1 (AbsoluteGaloisGroup Kv) (CharMod ψ)) =
      Nat.card (H0 (AbsoluteGaloisGroup Kv) (CharMod ψ)) *
        Nat.card (H0 (AbsoluteGaloisGroup Kv)
          (InternalHom (AbsoluteGaloisGroup Kv) (CharMod ψ) (KummerCoeff Kv ℓ))) *
        p ^ (Module.finrank ℚ_[p] Kv * padicValNat p (Nat.card κ)) := by
  rw [natCard_H1_eq_mul p Kv (CharMod ψ),
    natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (ℓ : Kv)).isUnit (CharMod ψ)
      (nsmul_charMod_eq_zero ψ)]
  rfl

omit [IsNonarchimedeanLocalField Kv] [FinitePadicExtension Kv p] [NeZero (ℓ : Kv)] [ValuativeRel Kv]
  [TopologicalSpace Kv] in
/-- The `p`-part of the Euler characteristic is `#κ^{[K_v : ℚ_p]}` at `p = ℓ` and `1` otherwise. -/
theorem pow_padicValNat_natCard (d : ℕ) :
    p ^ (d * padicValNat p (Nat.card κ)) = Nat.card κ ^ (if p = ℓ then d else 0) := by
  let := Fintype.ofFinite κ
  obtain ⟨n, hℓ, hcard⟩ := FiniteField.card κ ℓ
  rw [Nat.card_eq_fintype_card, hcard]
  split_ifs with hp
  · subst hp
    rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow, ← pow_mul, mul_comm]
  · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd, mul_zero, pow_zero, pow_zero]
    intro hdvd
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ).1
      ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd))

open Classical in
/-- **The order of `H¹(K_v, κ(ψ))`**: `#κ` to the power
`[ψ = 1] + [ψ = ω] + [K_v : ℚ_ℓ]·[p = ℓ]`. -/
theorem natCard_H1_charMod_eq_pow :
    Nat.card (H1 (AbsoluteGaloisGroup Kv) (CharMod ψ)) =
      Nat.card κ ^ ((if ∀ g, ψ g = 1 then 1 else 0) +
        (if ∀ g, ψ g = cycloCharIn Kv ℓ κ g then 1 else 0) +
        (if p = ℓ then Module.finrank ℚ_[p] Kv else 0)) := by
  rw [natCard_H1_charMod p ψ, pow_padicValNat_natCard p, pow_add, pow_add]
  congr 2
  · split_ifs with h
    · rw [H0_charMod_eq_top ψ h, AddSubgroup.card_top, pow_one]; rfl
    · push Not at h
      rw [H0_charMod_eq_bot h, AddSubgroup.card_bot, pow_zero]
  · split_ifs with h
    · rw [H0_tateDual_charMod_eq_top ψ h, AddSubgroup.card_top, pow_one,
        natCard_internalHom_charMod]
    · push Not at h
      rw [H0_tateDual_charMod_eq_bot ψ h, AddSubgroup.card_bot, pow_zero]

/-- **No local classes** at `v ∤ ℓ` when `ψ ≠ 1` and `ψ ≠ ω` on `G_{K_v}`. -/
theorem subsingleton_H1_charMod (hpℓ : p ≠ ℓ) (h1 : ∃ g, ψ g ≠ 1)
    (hω : ∃ g, ψ g ≠ cycloCharIn Kv ℓ κ g) :
    Subsingleton (H1 (AbsoluteGaloisGroup Kv) (CharMod ψ)) := by
  have h := natCard_H1_charMod_eq_pow p ψ
  have h1' : ¬ ∀ g, ψ g = 1 := by push Not; exact h1
  have hω' : ¬ ∀ g, ψ g = cycloCharIn Kv ℓ κ g := by push Not; exact hω
  simp only [h1', hω', hpℓ, ↓reduceIte, add_zero, pow_zero] at h
  exact (Nat.card_eq_one_iff_unique.1 h).1

/-- **A line of ramified classes** at `v ∤ ℓ` when `ψ = ω ≠ 1` on `G_{K_v}`: `H¹` has `#κ`
elements and `H¹_ur = 0`. -/
theorem natCard_H1_charMod_of_eq_cyclo (hpℓ : p ≠ ℓ) (h1 : ∃ g, ψ g ≠ 1)
    (hω : ∀ g, ψ g = cycloCharIn Kv ℓ κ g) :
    Nat.card (H1 (AbsoluteGaloisGroup Kv) (CharMod ψ)) = Nat.card κ ∧
      unramifiedH1 Kv (CharMod ψ) = ⊥ := by
  refine ⟨?_, unramifiedH1_charMod_eq_bot h1⟩
  have h1' : ¬ ∀ g, ψ g = 1 := by push Not; exact h1
  rw [natCard_H1_charMod_eq_pow p ψ]
  simp only [h1', hpℓ, ↓reduceIte]
  simp only [hω, implies_true, ↓reduceIte, zero_add, add_zero, pow_one]

/-- **At `v ∣ ℓ`**, when `ψ ≠ 1` and `ψ ≠ ω`, `H¹` has `#κ^{[K_v : ℚ_ℓ]}` elements. -/
theorem natCard_H1_charMod_at_ell (h1 : ∃ g, ψ g ≠ 1) (hω : ∃ g, ψ g ≠ cycloCharIn Kv ℓ κ g)
    (hpℓ : p = ℓ) :
    Nat.card (H1 (AbsoluteGaloisGroup Kv) (CharMod ψ)) =
      Nat.card κ ^ Module.finrank ℚ_[p] Kv := by
  have h1' : ¬ ∀ g, ψ g = 1 := by push Not; exact h1
  have hω' : ¬ ∀ g, ψ g = cycloCharIn Kv ℓ κ g := by push Not; exact hω
  rw [natCard_H1_charMod_eq_pow p ψ]
  simp only [h1', hω', hpℓ, ↓reduceIte, zero_add]

end count

/-! ## `ω` at a place `v ∤ ℓ`: its value on Frobenius and its image -/

section frobenius

variable {Kv : Type} [Field Kv] {ℓ : ℕ} [NeZero ℓ] [NeZero (ℓ : Kv)]

/-- If `g ∈ G_{K_v}` raises every `ℓ`-th root of unity of `K_vˢ` to the `m`-th power, then
`ω(g) = m`. -/
theorem cycloCharMod_eq_of_forall {g : AbsoluteGaloisGroup Kv} {m : ℕ}
    (h : ∀ x : SeparableClosure Kv, x ^ ℓ = 1 → g x = x ^ m) :
    (cycloCharMod Kv ℓ g : ZMod ℓ) = m := by
  refine (modularCyclotomicCharacter.unique (SeparableClosure Kv)
    (natCard_rootsOfUnity_separableClosure Kv ℓ) _ fun t ht ↦ ?_).symm
  have ht' : (t : SeparableClosure Kv) ^ ℓ = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity ℓ t).1 ht, Units.val_one]
  show g t = _
  rw [h _ ht', ZMod.val_natCast]
  exact pow_eq_pow_mod m ht'

/-- The same for `g ∈ Gal(K̄_v/K_v)`, restricted to `K_vˢ`. -/
theorem cycloCharMod_restrict_eq_of_forall {g : Field.absoluteGaloisGroup Kv} {m : ℕ}
    (h : ∀ x : AlgebraicClosure Kv, x ^ ℓ = 1 →
      DFunLike.coe (F := Gal(AlgebraicClosure Kv/Kv)) g x = x ^ m) :
    (cycloCharMod Kv ℓ (absoluteGaloisGroupRestrictEquiv Kv g) : ZMod ℓ) = m := by
  refine cycloCharMod_eq_of_forall fun x hx ↦ Subtype.val_injective ?_
  refine (coe_absoluteGaloisGroupRestrictEquiv_apply Kv g x).trans ?_
  rw [h _ (by exact_mod_cast congrArg Subtype.val hx)]
  rfl

/-- `ker ω` is open in `G_{K_v}`: it contains the subgroup fixing `K_v(ζ_ℓ)`. -/
theorem isOpen_ker_cycloCharMod :
    IsOpen ((cycloCharMod Kv ℓ).ker : Set (AbsoluteGaloisGroup Kv)) := by
  have : NeZero (ℓ : SeparableClosure Kv) :=
    ‹NeZero (ℓ : Kv)›.of_injective (algebraMap Kv (SeparableClosure Kv)).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure Kv) ℓ
  let E := IntermediateField.adjoin Kv {ζ}
  have : FiniteDimensional Kv E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) (fun g hg ↦ ?_) E.fixingSubgroup_isOpen
  have hgζ : g ζ = ζ :=
    (IntermediateField.mem_fixingSubgroup_iff E g).1 hg ζ (IntermediateField.mem_adjoin_simple_self Kv ζ)
  rw [MonoidHom.mem_ker]
  refine Units.ext ?_
  rw [cycloCharMod_eq_of_forall (m := 1) fun x hx ↦ ?_, Nat.cast_one, Units.val_one]
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, hgζ, pow_one]

/-- `κ(ψ)` is a continuous module when `ψ` factors through `ω`. -/
theorem continuousSMul_charMod_of_ker_le {κ : Type} [Field κ] {ψ : AbsoluteGaloisGroup Kv →* κ}
    (h : (cycloCharMod Kv ℓ).ker ≤ ψ.ker) :
    ContinuousSMul (AbsoluteGaloisGroup Kv) (CharMod ψ) :=
  continuousSMul_charMod (Subgroup.isOpen_mono h isOpen_ker_cycloCharMod)

/-- **`ω` is onto `(ℤ/ℓ)ˣ` when `Φ_ℓ` is irreducible over `K_v`** (TauCeti's
`modularCyclotomicCharacter_surjective_of_irreducible`). -/
theorem cycloCharMod_surjective (hirr : Irreducible (Polynomial.cyclotomic ℓ Kv)) :
    Function.Surjective (cycloCharMod Kv ℓ) :=
  modularCyclotomicCharacter_surjective_of_irreducible
    (natCard_rootsOfUnity_separableClosure Kv ℓ) hirr

variable [ValuativeRel Kv] [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv]

/-- **`ω(Frob_v) = q`**: an arithmetic Frobenius lift raises `ℓ`-th roots of unity to the power
`q = #𝓀[K_v]` (TauCeti's `IsArithFrobeniusLift.apply_of_pow_eq_one`). -/
theorem cycloCharMod_frob {σ : Field.absoluteGaloisGroup Kv} (hσ : IsArithFrobeniusLift Kv σ)
    (hℓ : ℓ.Coprime (ringChar 𝓀[Kv])) :
    (cycloCharMod Kv ℓ (absoluteGaloisGroupRestrictEquiv Kv σ) : ZMod ℓ) = Nat.card 𝓀[Kv] :=
  cycloCharMod_restrict_eq_of_forall fun _ hx ↦ hσ.apply_of_pow_eq_one hℓ hx

/-- **`ω` is unramified at `v ∤ ℓ`**: inertia fixes the `ℓ`-th roots of unity. -/
theorem cycloCharMod_inertia {τ : Field.absoluteGaloisGroup Kv} (hτ : τ ∈ inertiaSubgroup Kv)
    (hℓ : ℓ.Coprime (ringChar 𝓀[Kv])) :
    cycloCharMod Kv ℓ (absoluteGaloisGroupRestrictEquiv Kv τ) = 1 := by
  refine Units.ext ?_
  rw [cycloCharMod_restrict_eq_of_forall (m := 1) fun _ hx ↦ ?_, Nat.cast_one, Units.val_one]
  rw [pow_one]
  exact apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hτ hℓ hx

/-- **`ω^j` is trivial on `G_{K_v}` iff `q^j ≡ 1 (mod ℓ)`**, for `v ∤ ℓ`. One direction is the
value at Frobenius; for the other, `{g : ω(g)^j = 1}` is an open, hence closed, subgroup containing
a Frobenius lift and inertia, which generate `G_{K_v}` topologically (TauCeti's
`topologicalClosure_zpowers_sup_inertiaSubgroup`). -/
theorem cycloCharMod_pow_eq_one_iff (hℓ : ℓ.Coprime (ringChar 𝓀[Kv])) (j : ℕ) :
    (∀ g, cycloCharMod Kv ℓ g ^ j = 1) ↔ (Nat.card 𝓀[Kv] : ZMod ℓ) ^ j = 1 := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift Kv
  constructor
  · intro h
    have := congrArg (fun u : (ZMod ℓ)ˣ ↦ (u : ZMod ℓ)) (h (absoluteGaloisGroupRestrictEquiv Kv σ))
    simpa [Units.val_pow_eq_pow_val, cycloCharMod_frob hσ hℓ] using this
  · intro hq g
    let φ : Field.absoluteGaloisGroup Kv →* (ZMod ℓ)ˣ :=
      (powMonoidHom j).comp ((cycloCharMod Kv ℓ).comp
        (absoluteGaloisGroupRestrictEquiv Kv : Field.absoluteGaloisGroup Kv →* AbsoluteGaloisGroup Kv))
    have hopen : IsOpen (φ.ker : Set (Field.absoluteGaloisGroup Kv)) := by
      refine Subgroup.isOpen_mono (H₁ := (cycloCharMod Kv ℓ).ker.comap
        (absoluteGaloisGroupRestrictEquiv Kv : Field.absoluteGaloisGroup Kv →* AbsoluteGaloisGroup Kv))
        (fun τ hτ ↦ ?_) (isOpen_ker_cycloCharMod.preimage (absoluteGaloisGroupRestrictEquiv Kv).continuous)
      rw [Subgroup.mem_comap, MonoidHom.mem_ker] at hτ
      have hτ' : cycloCharMod Kv ℓ (absoluteGaloisGroupRestrictEquiv Kv τ) = 1 := hτ
      rw [MonoidHom.mem_ker]
      simp [φ, hτ']
    have hle : Subgroup.zpowers σ ⊔ inertiaSubgroup Kv ≤ φ.ker := by
      refine sup_le ((Subgroup.zpowers_le).2 ?_) fun τ hτ ↦ ?_
      · rw [MonoidHom.mem_ker]
        refine Units.ext ?_
        simp [φ, Units.val_pow_eq_pow_val, cycloCharMod_frob hσ hℓ, hq]
      · rw [MonoidHom.mem_ker]
        simp [φ, cycloCharMod_inertia hτ hℓ]
    have htop : φ.ker = ⊤ := top_le_iff.1 (hσ.topologicalClosure_zpowers_sup_inertiaSubgroup ▸
      Subgroup.topologicalClosure_minimal _ hle (Subgroup.isClosed_of_isOpen _ hopen))
    obtain ⟨τ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv Kv).surjective g
    have hτ : τ ∈ φ.ker := htop ▸ Subgroup.mem_top τ
    simpa [φ] using hτ

end frobenius

/-! ## The local order for `ψ = ω^{a+1}` at `v ∤ ℓ`, in terms of `q` -/

section cycloPow

variable {Kv : Type} [Field Kv] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Kv)] (κ : Type) [Field κ]
  [CharP κ ℓ]

variable (Kv ℓ) in
/-- `ω^n` with values in `κ`. -/
noncomputable def cycloPow (n : ℕ) : AbsoluteGaloisGroup Kv →* κ :=
  (powMonoidHom n).comp (cycloCharIn Kv ℓ κ)

theorem cycloPow_apply (n : ℕ) (g : AbsoluteGaloisGroup Kv) :
    cycloPow Kv ℓ κ n g = cycloCharIn Kv ℓ κ g ^ n := rfl

theorem cycloCharIn_pow_eq_one_iff {g : AbsoluteGaloisGroup Kv} {n : ℕ} :
    cycloCharIn Kv ℓ κ g ^ n = 1 ↔ cycloCharMod Kv ℓ g ^ n = 1 := by
  have h : cycloCharIn Kv ℓ κ g ^ n =
      ZMod.castHom (dvd_refl ℓ) κ ((cycloCharMod Kv ℓ g ^ n : (ZMod ℓ)ˣ) : ZMod ℓ) := by
    simp [cycloCharIn]
  rw [h, ← map_one (ZMod.castHom (dvd_refl ℓ) κ), (ZMod.castHom (dvd_refl ℓ) κ).injective.eq_iff,
    Units.val_eq_one]

theorem cycloCharIn_ne_zero (g : AbsoluteGaloisGroup Kv) : cycloCharIn Kv ℓ κ g ≠ 0 := by
  intro h
  have h1 := (cycloCharIn_pow_eq_one_iff κ (g := g) (n := ℓ - 1)).2 (by
    rw [← Units.val_eq_one, Units.val_pow_eq_pow_val]
    exact ZMod.pow_card_sub_one_eq_one (Units.ne_zero _))
  rw [h, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : ℓ.Prime).one_lt)] at h1
  exact zero_ne_one h1

/-- `ω^{a+1} = ω` iff `ω^a = 1`. -/
theorem forall_cycloPow_succ_eq_iff (a : ℕ) :
    (∀ g, cycloPow Kv ℓ κ (a + 1) g = cycloCharIn Kv ℓ κ g) ↔ ∀ g, cycloPow Kv ℓ κ a g = 1 := by
  refine forall_congr' fun g ↦ ?_
  rw [cycloPow_apply, cycloPow_apply, pow_succ]
  constructor
  · intro h
    exact mul_right_cancel₀ (cycloCharIn_ne_zero κ g) (h.trans (one_mul _).symm)
  · intro h
    rw [h, one_mul]

/-- **If `ω` is onto `(ℤ/ℓ)ˣ`, then `ω^n` is trivial iff `ℓ − 1 ∣ n`.** -/
theorem forall_cycloPow_eq_one_iff_of_surjective (hs : Function.Surjective (cycloCharMod Kv ℓ))
    (n : ℕ) : (∀ g, cycloPow Kv ℓ κ n g = 1) ↔ ℓ - 1 ∣ n := by
  simp_rw [cycloPow_apply, cycloCharIn_pow_eq_one_iff κ]
  constructor
  · intro h
    have hu : ∀ u : (ZMod ℓ)ˣ, u ^ n = 1 := fun u ↦ by
      obtain ⟨g, rfl⟩ := hs u
      exact h g
    have := Monoid.exponent_dvd_of_forall_pow_eq_one hu
    rwa [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units] at this
  · rintro ⟨k, rfl⟩ g
    rw [pow_mul, ← ZMod.card_units ℓ, pow_card_eq_one, one_pow]

/-- `κ(ω^n)` is a continuous module. -/
instance continuousSMul_charMod_cycloPow (n : ℕ) :
    ContinuousSMul (AbsoluteGaloisGroup Kv) (CharMod (cycloPow Kv ℓ κ n)) :=
  continuousSMul_charMod_of_ker_le fun g hg ↦ by
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [cycloPow_apply, cycloCharIn_pow_eq_one_iff, hg, one_pow]

variable [ValuativeRel Kv] [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv]

/-- `ω^n` is trivial on `G_{K_v}` iff `q^n ≡ 1 (mod ℓ)`, for `v ∤ ℓ`. -/
theorem forall_cycloPow_eq_one_iff (hℓ : ℓ.Coprime (ringChar 𝓀[Kv])) (n : ℕ) :
    (∀ g, cycloPow Kv ℓ κ n g = 1) ↔ (Nat.card 𝓀[Kv] : ZMod ℓ) ^ n = 1 := by
  rw [← cycloCharMod_pow_eq_one_iff hℓ]
  exact forall_congr' fun g ↦ cycloCharIn_pow_eq_one_iff κ

/-- `ω^{a+1} = ω` on `G_{K_v}` iff `q^a ≡ 1 (mod ℓ)`, for `v ∤ ℓ`. -/
theorem forall_cycloPow_eq_cycloCharIn_iff (hℓ : ℓ.Coprime (ringChar 𝓀[Kv])) (a : ℕ) :
    (∀ g, cycloPow Kv ℓ κ (a + 1) g = cycloCharIn Kv ℓ κ g) ↔
      (Nat.card 𝓀[Kv] : ZMod ℓ) ^ a = 1 :=
  (forall_cycloPow_succ_eq_iff κ a).trans (forall_cycloPow_eq_one_iff κ hℓ a)

variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension Kv p] [Finite κ]

open Classical in
/-- **The order of `H¹(K_v, κ(ω^{a+1}))` at `v ∤ ℓ`**: `#κ` to the power
`[q^{a+1} ≡ 1] + [q^a ≡ 1] (mod ℓ)`, where `q = #𝓀[K_v]`. -/
theorem natCard_H1_cycloPow (hℓ : ℓ.Coprime (ringChar 𝓀[Kv])) (hpℓ : p ≠ ℓ) (a : ℕ) :
    Nat.card (H1 (AbsoluteGaloisGroup Kv) (CharMod (cycloPow Kv ℓ κ (a + 1)))) =
      Nat.card κ ^ ((if (Nat.card 𝓀[Kv] : ZMod ℓ) ^ (a + 1) = 1 then 1 else 0) +
        (if (Nat.card 𝓀[Kv] : ZMod ℓ) ^ a = 1 then 1 else 0)) := by
  rw [natCard_H1_charMod_eq_pow p]
  simp only [forall_cycloPow_eq_one_iff κ hℓ, forall_cycloPow_eq_cycloCharIn_iff κ hℓ, hpℓ,
    ↓reduceIte, add_zero]

open Classical in
/-- **The order of `H¹(K_v, κ(ω^{a+1}))` when `ω` is onto**, e.g. at `v = ℓ` over `ℚ`: `#κ` to the
power `[ℓ − 1 ∣ a + 1] + [ℓ − 1 ∣ a] + [K_v : ℚ_ℓ]·[p = ℓ]`. -/
theorem natCard_H1_cycloPow_of_surjective (hs : Function.Surjective (cycloCharMod Kv ℓ)) (a : ℕ) :
    Nat.card (H1 (AbsoluteGaloisGroup Kv) (CharMod (cycloPow Kv ℓ κ (a + 1)))) =
      Nat.card κ ^ ((if ℓ - 1 ∣ a + 1 then 1 else 0) + (if ℓ - 1 ∣ a then 1 else 0) +
        (if p = ℓ then Module.finrank ℚ_[p] Kv else 0)) := by
  rw [natCard_H1_charMod_eq_pow p]
  simp only [forall_cycloPow_eq_one_iff_of_surjective κ hs,
    (forall_cycloPow_succ_eq_iff κ a).trans (forall_cycloPow_eq_one_iff_of_surjective κ hs a)]

end cycloPow

/-! ## Places of `ℚ` -/

section rat

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- `#𝓀[ℚ_v] = p` for the place `v` over `p`. -/
theorem natCard_residueField_rat : Nat.card 𝓀[v.adicCompletion ℚ] = natGenerator v := by
  rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, absNorm_asIdeal]

/-- `ℓ` is prime to the residue characteristic of `ℚ_v` when it is prime to `p`. -/
theorem coprime_ringChar_residueField_rat {ℓ : ℕ} (hℓ : ℓ.Coprime (natGenerator v)) :
    ℓ.Coprime (ringChar 𝓀[v.adicCompletion ℚ]) :=
  hℓ.coprime_dvd_right ((HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff v).2 (by
    rw [natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_asIdeal]))

/-- `Φ_p` is irreducible over `ℚ_v` for the place `v` over `p`: transport TauCeti's
`irreducible_cyclotomic_prime_pow_ratPadic` along `ℚ_v ≅ ℚ_p`. -/
theorem irreducible_cyclotomic_adicCompletion_rat :
    Irreducible (Polynomial.cyclotomic (natGenerator v) (v.adicCompletion ℚ)) := by
  let : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v
  let e : ℚ_[natGenerator v] ≃+* v.adicCompletion ℚ :=
    (adicCompletion.padicEquiv v).toRingEquiv.symm
  have h := irreducible_cyclotomic_prime_pow_ratPadic (natGenerator v) 1
  rw [pow_one] at h
  have he : (Polynomial.mapEquiv e).toMulEquiv
      (Polynomial.cyclotomic (natGenerator v) ℚ_[natGenerator v]) =
      Polynomial.cyclotomic (natGenerator v) (v.adicCompletion ℚ) := by
    show Polynomial.map (e : ℚ_[natGenerator v] →+* v.adicCompletion ℚ) _ = _
    rw [Polynomial.map_cyclotomic]
  rw [← he]
  exact (MulEquiv.irreducible_iff _).2 h

/-- `[ℚ_v : ℚ_p] = 1`. -/
theorem finrank_adicCompletion_rat :
    Module.finrank ℚ_[natGenerator v] (v.adicCompletion ℚ) = 1 := by
  have : Nontrivial ℚ_[natGenerator v] := DivisionRing.toNontrivial
  have : StrongRankCondition ℚ_[natGenerator v] := commRing_strongRankCondition _
  have hs : Function.Surjective (algebraMap ℚ_[natGenerator v] (v.adicCompletion ℚ)) := by
    let : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v
    exact (adicCompletion.padicEquiv v).symm.surjective
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap ℚ_[natGenerator v] (v.adicCompletion ℚ))
    ⟨(algebraMap ℚ_[natGenerator v] (v.adicCompletion ℚ)).injective, hs⟩).finrank_eq,
    Module.finrank_self]

instance neZero_natCast_adicCompletion_rat (n : ℕ) [NeZero n] : NeZero (n : v.adicCompletion ℚ) :=
  have := algebraRat.charZero (v.adicCompletion ℚ)
  inferInstance

end rat

/-! ## The examples at `q`: `5.4.a.a` mod 13 and `11.4.a.a` mod 61 -/

section examples

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

local instance factPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance factPrimeSixtyOne : Fact (Nat.Prime 61) := ⟨by norm_num⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- **`5.4.a.a` mod 13 at `q = 5`, the `χ̄³` side**: `H¹(ℚ_5, 𝔽₁₃(ω³)) = 0`, since
`5³ ≡ 8` and `5² ≡ 12 (mod 13)`. A class of `G_{ℚ,S}` with these coefficients is automatically
locally trivial at `5`. -/
theorem natCard_H1_q5_cycloPow_three (κ : Type) [Field κ] [CharP κ 13] [Finite κ]
    (hv : natGenerator v = 5) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 13 κ 3))) = 1 := by
  have hℓ := coprime_ringChar_residueField_rat v (ℓ := 13) (by rw [hv]; norm_num)
  have h3 : ((5 : ℕ) : ZMod 13) ^ (2 + 1) ≠ 1 := by decide
  have h2 : ((5 : ℕ) : ZMod 13) ^ 2 ≠ 1 := by decide
  rw [natCard_H1_cycloPow κ (natGenerator v) hℓ (by rw [hv]; norm_num) 2,
    natCard_residueField_rat, hv]
  simp only [h3, h2, ↓reduceIte, add_zero, pow_zero]

/-- **`5.4.a.a` mod 13 at `q = 5`, the `χ̄⁻³` side**: `ω⁻³ = ω⁹`, and `H¹(ℚ_5, 𝔽₁₃(ω⁹))` is a line
(`5⁹ ≡ 5`, `5⁸ ≡ 1 (mod 13)`) with no unramified classes: every nonzero local class at `5` is
ramified. -/
theorem natCard_H1_q5_cycloPow_nine (κ : Type) [Field κ] [CharP κ 13] [Finite κ]
    (hv : natGenerator v = 5) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 13 κ 9))) = Nat.card κ ∧
    unramifiedH1 (v.adicCompletion ℚ) (CharMod (cycloPow (v.adicCompletion ℚ) 13 κ 9)) =
      ⊥ := by
  have hℓ := coprime_ringChar_residueField_rat v (ℓ := 13) (by rw [hv]; norm_num)
  have h9 : ((5 : ℕ) : ZMod 13) ^ (8 + 1) ≠ 1 := by decide
  have h8 : ((5 : ℕ) : ZMod 13) ^ 8 = 1 := by decide
  refine ⟨?_, unramifiedH1_charMod_eq_bot ?_⟩
  · rw [natCard_H1_cycloPow κ (natGenerator v) hℓ (by rw [hv]; norm_num) 8,
      natCard_residueField_rat, hv]
    simp only [h9, h8, ↓reduceIte, zero_add, pow_one]
  · by_contra h
    push Not at h
    exact h9 (by rw [← hv, ← natCard_residueField_rat v]; exact
      (forall_cycloPow_eq_one_iff κ hℓ 9).1 h)

/-- **`11.4.a.a` mod `(61, √3 − 8)` at `q = 11`, the `χ̄³` side**: `H¹(ℚ₁₁, 𝔽₆₁(ω³)) = 0`
(`11³ ≡ 50`, `11² ≡ 60 (mod 61)`). -/
theorem natCard_H1_q11_cycloPow_three (κ : Type) [Field κ] [CharP κ 61] [Finite κ]
    (hv : natGenerator v = 11) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 61 κ 3))) = 1 := by
  have hℓ := coprime_ringChar_residueField_rat v (ℓ := 61) (by rw [hv]; norm_num)
  have h3 : ((11 : ℕ) : ZMod 61) ^ (2 + 1) ≠ 1 := by decide
  have h2 : ((11 : ℕ) : ZMod 61) ^ 2 ≠ 1 := by decide
  rw [natCard_H1_cycloPow κ (natGenerator v) hℓ (by rw [hv]; norm_num) 2,
    natCard_residueField_rat, hv]
  simp only [h3, h2, ↓reduceIte, add_zero, pow_zero]

/-- **`11.4.a.a` mod `(61, √3 − 8)` at `q = 11`, the `χ̄⁻³` side**: `ω⁻³ = ω⁵⁷`, and
`H¹(ℚ₁₁, 𝔽₆₁(ω⁵⁷))` is a line (`11⁵⁷ ≡ 11`, `11⁵⁶ ≡ 1 (mod 61)`) with no unramified classes. -/
theorem natCard_H1_q11_cycloPow_fiftySeven (κ : Type) [Field κ] [CharP κ 61] [Finite κ]
    (hv : natGenerator v = 11) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 61 κ 57))) = Nat.card κ ∧
    unramifiedH1 (v.adicCompletion ℚ) (CharMod (cycloPow (v.adicCompletion ℚ) 61 κ 57)) =
      ⊥ := by
  have hℓ := coprime_ringChar_residueField_rat v (ℓ := 61) (by rw [hv]; norm_num)
  have h57 : ((11 : ℕ) : ZMod 61) ^ (56 + 1) ≠ 1 := by decide
  have h56 : ((11 : ℕ) : ZMod 61) ^ 56 = 1 := by decide
  refine ⟨?_, unramifiedH1_charMod_eq_bot ?_⟩
  · rw [natCard_H1_cycloPow κ (natGenerator v) hℓ (by rw [hv]; norm_num) 56,
      natCard_residueField_rat, hv]
    simp only [h57, h56, ↓reduceIte, zero_add, pow_one]
  · by_contra h
    push Not at h
    exact h57 (by rw [← hv, ← natCard_residueField_rat v]; exact
      (forall_cycloPow_eq_one_iff κ hℓ 57).1 h)

/-- **`5.4.a.a` mod 13 at `ℓ = 13`**: `H¹(ℚ₁₃, 𝔽₁₃(ω³))` and `H¹(ℚ₁₃, 𝔽₁₃(ω⁹))` are lines
(`12 ∤ 3, 2` and `12 ∤ 9, 8`; `[ℚ₁₃ : ℚ₁₃] = 1`), so a strict condition at `13` has index at
most `13` in the relaxed one. -/
theorem natCard_H1_ell13_cycloPow (κ : Type) [Field κ] [CharP κ 13] [Finite κ]
    (hv : natGenerator v = 13) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 13 κ 3))) = Nat.card κ ∧
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 13 κ 9))) = Nat.card κ := by
  have hirr := irreducible_cyclotomic_adicCompletion_rat v
  rw [hv] at hirr
  have hs := cycloCharMod_surjective (Kv := v.adicCompletion ℚ) hirr
  have hf := finrank_adicCompletion_rat v
  refine ⟨?_, ?_⟩
  · rw [natCard_H1_cycloPow_of_surjective κ (natGenerator v) hs 2, hf]
    simp [hv]
  · rw [natCard_H1_cycloPow_of_surjective κ (natGenerator v) hs 8, hf]
    simp [hv]

/-- **`11.4.a.a` mod `(61, √3 − 8)` at `ℓ = 61`**: `H¹(ℚ₆₁, 𝔽₆₁(ω³))` and
`H¹(ℚ₆₁, 𝔽₆₁(ω⁵⁷))` are lines. -/
theorem natCard_H1_ell61_cycloPow (κ : Type) [Field κ] [CharP κ 61] [Finite κ]
    (hv : natGenerator v = 61) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 61 κ 3))) = Nat.card κ ∧
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion ℚ))
      (CharMod (cycloPow (v.adicCompletion ℚ) 61 κ 57))) = Nat.card κ := by
  have hirr := irreducible_cyclotomic_adicCompletion_rat v
  rw [hv] at hirr
  have hs := cycloCharMod_surjective (Kv := v.adicCompletion ℚ) hirr
  have hf := finrank_adicCompletion_rat v
  refine ⟨?_, ?_⟩
  · rw [natCard_H1_cycloPow_of_surjective κ (natGenerator v) hs 2, hf]
    simp [hv]
  · rw [natCard_H1_cycloPow_of_surjective κ (natGenerator v) hs 56, hf]
    simp [hv]

end examples

/-! ## Changing one local condition -/

section selmerIndex

variable {G : Type} [Group G] [TopologicalSpace G] {κ : Type} [Field κ] {ψ : G →* κ}
  [ContinuousSMul G (CharMod ψ)] {V : Type*} {Dv : V → Type} [∀ v, Group (Dv v)]
  [∀ v, TopologicalSpace (Dv v)] {ι : ∀ v, Dv v →ₜ* G}

/-- **Changing the condition at one place changes the Selmer group by at most the local `H¹`**:
if `L' v ≤ L v` for every `v ≠ v₀`, then `#Sel(L') ≤ #Sel(L) · #H¹(D_{v₀})`. The kernel of
restriction to `v₀` on `Sel(L')` lies in `Sel(L)`. -/
theorem natCard_selmerH1_le
    {L L' : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))} (v₀ : V)
    (hL : ∀ v, v ≠ v₀ → L' v ≤ L v) [Finite (H1 G (CharMod ψ))]
    [Finite (H1 (Dv v₀) (CharMod (ψ.comp (ι v₀ : Dv v₀ →* G))))] :
    Nat.card (selmerH1 ψ ι L') ≤
      Nat.card (selmerH1 ψ ι L) * Nat.card (H1 (Dv v₀) (CharMod (ψ.comp (ι v₀ : Dv v₀ →* G)))) := by
  let f : selmerH1 ψ ι L' →+ H1 (Dv v₀) (CharMod (ψ.comp (ι v₀ : Dv v₀ →* G))) :=
    (charLocalRes ψ (ι v₀)).comp (selmerH1 ψ ι L').subtype
  rw [← AddSubgroup.card_ker_mul_card_range f]
  refine Nat.mul_le_mul ?_ ?_
  · refine Nat.card_le_card_of_injective (fun x ↦ ⟨x.1.1, mem_selmerH1_iff.2 fun v ↦ ?_⟩)
      fun x y h ↦ Subtype.ext (Subtype.ext (by have := congrArg Subtype.val h; exact this))
    by_cases hv : v = v₀
    · subst hv
      have hx : f x.1 = 0 := x.2
      exact hx ▸ (L v).zero_mem
    · exact hL v hv (mem_selmerH1_iff.1 x.1.2 v)
  · exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- **Where the local `H¹` vanishes, the condition there is automatic.** -/
theorem selmerH1_eq_of_subsingleton
    {L L' : ∀ v, AddSubgroup (H1 (Dv v) (CharMod (ψ.comp (ι v : Dv v →* G))))} (v₀ : V)
    (hL : ∀ v, v ≠ v₀ → L v = L' v)
    [Subsingleton (H1 (Dv v₀) (CharMod (ψ.comp (ι v₀ : Dv v₀ →* G))))] :
    selmerH1 ψ ι L = selmerH1 ψ ι L' := by
  ext c
  simp only [mem_selmerH1_iff]
  refine forall_congr' fun v ↦ ?_
  by_cases hv : v = v₀
  · subst hv
    simp only [Subsingleton.elim (charLocalRes ψ (ι v) c) 0, zero_mem]
  · rw [hL v hv]

end selmerIndex

end TauTrack.GaloisSelmer
