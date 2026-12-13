module

public import TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Tactic

/-!
# Counting optimal embeddings: orbits and stabilisers (S73 route B, B6–B7, generic)

The counting half of the class group action, for any ring `B` and order `𝒪` (no class number one,
definiteness or maximality is assumed here).

* `unitsMulAction`: `𝒪ˣ` acts on `Emb(R, 𝒪)` by conjugation (`isOptimal_conj_units`). Its
  orbits are the classes `EmbClass` (`embClassEquiv`), and `u` fixes `φ` exactly when it commutes
  with `φ(K)` (`mem_stabilizer_iff_commute`).
* `card_mul_eq_of_card_stabilizer`: if every stabiliser of a finite group action on a finite set
  has `w` elements, then `#X · w = #orbits · #G`.
* `card_eq_of_stabilizer_eq`: if every stabiliser is one subgroup `P`, then
  `#X = #orbits · [G : P]`. With `G` the invertible fractional ideals and `P` the principal ones
  this counts classes of embeddings by the class group.
* `stabilizer_eq_principal`, `card_embClass_eq` (B7): when the centraliser of every `φ(K)` is
  `φ(K)`, each class has the principal ideals as stabiliser, so
  `#(Emb/𝒪ˣ) = #(Pic-orbits) · #ClassGroup(R)`.

Classical: the orbit–stabiliser theorem; for optimal embeddings, Eichler (1955) and Vignéras
(1980, Ch. III §5) count `Emb/𝒪ˣ` this way.
-/

@[expose] public section

open scoped nonZeroDivisors

set_option linter.unusedSectionVars false

namespace TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic

/-! ## Orbit counts for group actions -/

section Count

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Constant stabilisers**: `#X · w = #orbits · #G` when every stabiliser has `w` elements. -/
theorem card_mul_eq_of_card_stabilizer [Finite G] [Finite X] {w : ℕ}
    (hw : ∀ x : X, Nat.card (MulAction.stabilizer G x) = w) :
    Nat.card X * w = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X), Nat.card_sigma,
    Finset.sum_mul]
  have h : ∀ ω : MulAction.orbitRel.Quotient G X,
      Nat.card (G ⧸ MulAction.stabilizer G ω.out) * w = Nat.card G := fun ω => by
    rw [← hw ω.out, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- **One stabiliser**: `#X = #orbits · [G : P]` when every stabiliser is `P`. -/
theorem card_eq_of_stabilizer_eq [Finite X] (P : Subgroup G) [Finite (G ⧸ P)]
    (hP : ∀ x : X, MulAction.stabilizer G x = P) :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card (G ⧸ P) := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  have : ∀ ω : MulAction.orbitRel.Quotient G X, Finite (G ⧸ MulAction.stabilizer G ω.out) :=
    fun ω => by rw [hP]; infer_instance
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X), Nat.card_sigma]
  have h : ∀ ω : MulAction.orbitRel.Quotient G X,
      Nat.card (G ⧸ MulAction.stabilizer G ω.out) = Nat.card (G ⧸ P) := fun ω => by rw [hP]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end Count

/-! ## `𝒪ˣ` acting on optimal embeddings -/

section Units

variable {R K B : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring B] {𝒪 : Subalgebra ℤ B}

/-- Conjugation by a unit of `𝒪` keeps an embedding optimal. -/
theorem isOptimal_conj_units {φ : K →+* B} (hφ : IsOptimal R 𝒪 φ) {u : Bˣ}
    (hu : u ∈ 𝒪.toSubmonoid.units) : IsOptimal R 𝒪 (conj u φ) := by
  intro x
  rw [← hφ x, conj_apply]
  rw [Submonoid.mem_units_iff] at hu
  constructor
  · intro h
    have h' : (↑u⁻¹ : B) * (u * φ x * ↑u⁻¹) * u ∈ 𝒪 := 𝒪.mul_mem (𝒪.mul_mem hu.2 h) hu.1
    simpa [mul_assoc] using h'
  · intro h
    exact 𝒪.mul_mem (𝒪.mul_mem hu.1 h) hu.2

/-- **`𝒪ˣ` acts on `Emb(R, 𝒪)` by conjugation.** -/
instance unitsMulAction : MulAction 𝒪.toSubmonoid.units (Emb R K 𝒪) where
  smul u φ := ⟨conj u φ.1, isOptimal_conj_units φ.2 u.2⟩
  one_smul φ := Subtype.ext (conj_one φ.1)
  mul_smul u v φ := Subtype.ext (conj_mul u v φ.1)

theorem smul_val (u : 𝒪.toSubmonoid.units) (φ : Emb R K 𝒪) : (u • φ).1 = conj u φ.1 := rfl

theorem orbitRel_iff {φ ψ : Emb R K 𝒪} :
    MulAction.orbitRel 𝒪.toSubmonoid.units (Emb R K 𝒪) φ ψ ↔ ψ ≈ φ := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, emb_equiv_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, hu⟩, Subtype.ext h.symm⟩

/-- **The classes are the `𝒪ˣ`-orbits.** -/
def embClassEquiv :
    EmbClass R K 𝒪 ≃ MulAction.orbitRel.Quotient 𝒪.toSubmonoid.units (Emb R K 𝒪) :=
  Quotient.congr (Equiv.refl _) fun φ ψ => by
    rw [Equiv.refl_apply, Equiv.refl_apply, orbitRel_iff]
    exact ⟨Setoid.symm, Setoid.symm⟩

/-- **The stabiliser of `φ` is the centraliser of `φ(K)` in `𝒪ˣ`.** -/
theorem mem_stabilizer_iff_commute (φ : Emb R K 𝒪) (u : 𝒪.toSubmonoid.units) :
    u ∈ MulAction.stabilizer 𝒪.toSubmonoid.units φ ↔
      ∀ x : K, ((u : Bˣ) : B) * φ.1 x = φ.1 x * ((u : Bˣ) : B) := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h x
    have h' := congrArg (fun χ : Emb R K 𝒪 => χ.1 x) h
    simp only [smul_val, conj_apply] at h'
    calc ((u : Bˣ) : B) * φ.1 x
        = ((u : Bˣ) : B) * φ.1 x * ↑(u : Bˣ)⁻¹ * ((u : Bˣ) : B) := by
          rw [mul_assoc _ (↑(u : Bˣ)⁻¹ : B), Units.inv_mul, mul_one]
      _ = φ.1 x * ((u : Bˣ) : B) := by rw [h']
  · intro h
    refine Subtype.ext (RingHom.ext fun x => ?_)
    rw [smul_val, conj_apply, h x, mul_assoc, Units.mul_inv, mul_one]

end Units

/-! ## Classes, orbits and the class group (B7) -/

section ClassGroup

variable {R K B : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring B] {𝒪 : Subalgebra ℤ B} [Nontrivial B] [Fact (PrincipalImages R K 𝒪)]

/-- **Every stabiliser is the group of principal ideals**, when the centraliser of each `φ(K)` is
`φ(K)` (freeness, `smul_mk_eq_self_iff`). -/
theorem stabilizer_eq_principal
    (hcent : ∀ φ : Emb R K 𝒪, ∀ b : B, (∀ x : K, b * φ.1 x = φ.1 x * b) → ∃ y : K, φ.1 y = b)
    (c : EmbClass R K 𝒪) :
    MulAction.stabilizer (FractionalIdeal R⁰ K)ˣ c = (toPrincipalIdeal R K).range := by
  induction c using Quotient.ind with
  | _ φ =>
    ext I
    rw [MulAction.mem_stabilizer_iff, smul_mk_eq_self_iff φ (hcent φ) I, mem_principal_ideals_iff]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp [I.ne_zero.symm] at hy
      exact ⟨y, hy0, Units.ext hy.symm⟩

/-- **Classes = orbits × class number (B7)**: `#(Emb/𝒪ˣ) = #(Pic-orbits) · h(R)`. -/
theorem card_embClass_eq [Finite (EmbClass R K 𝒪)] [Finite (ClassGroup R)]
    (hcent : ∀ φ : Emb R K 𝒪, ∀ b : B, (∀ x : K, b * φ.1 x = φ.1 x * b) → ∃ y : K, φ.1 y = b) :
    Nat.card (EmbClass R K 𝒪) =
      Nat.card (MulAction.orbitRel.Quotient (FractionalIdeal R⁰ K)ˣ (EmbClass R K 𝒪)) *
        Nat.card (ClassGroup R) := by
  let e := (ClassGroup.equiv (R := R) K).toEquiv
  have : Finite ((FractionalIdeal R⁰ K)ˣ ⧸ (toPrincipalIdeal R K).range) := Finite.of_equiv _ e
  rw [Nat.card_congr e]
  exact card_eq_of_stabilizer_eq _ (stabilizer_eq_principal hcent)

end ClassGroup

end TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
