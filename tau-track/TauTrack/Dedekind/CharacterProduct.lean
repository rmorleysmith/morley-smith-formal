module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# The product `∏_χ (1 − χ(a) X)` over the Dirichlet characters modulo `n`

For a unit `a` modulo `n` of order `f`,

  `∏_{χ mod n} (1 − χ(a) X) = (1 − X^f)^{φ(n)/f}`

(`prod_one_sub_dirichletCharacter`). This is the identity of Euler factors behind the
factorisation of the zeta function of a cyclotomic field into Dirichlet `L`-functions.

## Proof

`χ ↦ χ(a)` is a homomorphism from the group of characters to `ℂˣ`. Its image is a finite subgroup
of `ℂˣ`, hence the group of `d`-th roots of unity for `d` its order, and
`∏_{ζ^d = 1} (1 − ζX) = 1 − X^d` (`prod_subgroup_one_sub`). All fibres have the same size `c`, so
the product is `(1 − X^d)^c` with `c d = φ(n)`. Finally `d = f`: `χ(a)^f = χ(a^f) = 1` gives
`d ∣ f`, and `χ(a^d) = 1` for all `χ` gives `a^d = 1` because the characters separate the points
of `(ℤ/n)ˣ`, so `f ∣ d`.

The identity `xᵈ − yᵈ = ∏(x − ζy)` is Mathlib's `IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`, and
the separation of points is Mathlib's
`DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity`.

Batch S24(b), general `n` (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Polynomial Finset

namespace TauTrack

/-- `∏_{ζ^d = 1} (1 − ζX) = 1 − X^d`. -/
theorem prod_one_sub_root_mul_X {d : ℕ} (hd : 0 < d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    ∏ z ∈ nthRootsFinset d (1 : ℂ), (1 - C z * X : ℂ[X]) = 1 - X ^ d := by
  apply Polynomial.funext
  intro x
  rw [eval_prod]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (x := (1 : ℂ)) (y := x) hd
  rw [one_pow] at h
  exact h.symm

/-- A finite subgroup of `ℂˣ`, listed as a finset `T`, has an element of order `|T|`, and every
element has order dividing `|T|`. -/
theorem exists_orderOf_eq_card (T : Finset ℂˣ) (S : Subgroup ℂˣ) (hT : ∀ u, u ∈ T ↔ u ∈ S) :
    (∃ u ∈ T, orderOf u = T.card) ∧ ∀ v ∈ T, v ^ T.card = 1 := by
  have hfin : Finite S :=
    (T.finite_toSet.subset fun u hu => (hT u).mpr hu).to_subtype
  have hcard : Nat.card S = T.card := by
    have e : (S : Set ℂˣ) = (T : Set ℂˣ) := by
      ext u
      exact (hT u).symm
    rw [← Set.ncard_coe_finset T, ← e]
    exact Nat.card_coe_set_eq (S : Set ℂˣ)
  constructor
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
    exact ⟨g.1, (hT _).mpr g.2, by rw [Subgroup.orderOf_coe, hg, hcard]⟩
  · intro v hv
    have h := pow_card_eq_one' (G := S) (x := ⟨v, (hT v).mp hv⟩)
    rw [hcard] at h
    exact congrArg Subtype.val h

/-- For a finite subgroup of `ℂˣ` with `d` elements, `∏_u (1 − uX) = 1 − X^d`. -/
theorem prod_subgroup_one_sub (T : Finset ℂˣ) (S : Subgroup ℂˣ) (hT : ∀ u, u ∈ T ↔ u ∈ S) :
    ∏ u ∈ T, (1 - C (u : ℂ) * X : ℂ[X]) = 1 - X ^ T.card := by
  classical
  obtain ⟨⟨g, hgT, hg⟩, hpow⟩ := exists_orderOf_eq_card T S hT
  have hd : 0 < T.card := Finset.card_pos.mpr ⟨g, hgT⟩
  have hζ : IsPrimitiveRoot ((g : ℂˣ) : ℂ) T.card := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hg]
    exact IsPrimitiveRoot.orderOf g
  have hinj : Function.Injective (fun u : ℂˣ => (u : ℂ)) := Units.val_injective
  have himage : T.image (fun u : ℂˣ => (u : ℂ)) = nthRootsFinset T.card (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_nthRootsFinset hd]
      have := congrArg Units.val (hpow u hu)
      simpa using this
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ hinj]
  rw [← prod_one_sub_root_mul_X hd hζ, ← himage, Finset.prod_image fun x _ y _ h => hinj h]

/-- **`∏_{χ mod n} (1 − χ(a) X) = (1 − X^f)^g`**, where `f` is the order of the unit `a` modulo
`n` and `g f = φ(n)`. -/
theorem prod_one_sub_dirichletCharacter {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) {g : ℕ}
    (hg : g * orderOf a = n.totient) :
    ∏ χ : DirichletCharacter ℂ n, (1 - C (χ (a : ZMod n)) * X : ℂ[X]) =
      (1 - X ^ orderOf a) ^ g := by
  classical
  have : NeZero (Monoid.exponent (ZMod n)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let ev : DirichletCharacter ℂ n →* ℂˣ :=
    (MonoidHom.eval a).comp (MulChar.mulEquivToUnitHom (R := ZMod n) (R' := ℂ)).toMonoidHom
  have hev : ∀ χ : DirichletCharacter ℂ n, ((ev χ : ℂˣ) : ℂ) = χ (a : ZMod n) := fun χ =>
    MulChar.coe_toUnitHom χ a
  set T : Finset ℂˣ := Finset.univ.image ev with hTdef
  have hTS : ∀ u, u ∈ T ↔ u ∈ ev.range := fun u => by
    simp [hTdef, MonoidHom.mem_range]
  set c : ℕ := (Finset.univ.filter fun χ : DirichletCharacter ℂ n => ev χ = 1).card with hc
  have hfib : ∀ u ∈ T,
      (Finset.univ.filter fun χ : DirichletCharacter ℂ n => ev χ = u).card = c := fun u hu => by
    obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hu
    exact MonoidHom.card_fiber_eq_of_mem_range ev ⟨χ, rfl⟩ ⟨1, map_one ev⟩
  -- the product is a power of the product over the image
  have h1 : ∏ χ : DirichletCharacter ℂ n, (1 - C (χ (a : ZMod n)) * X : ℂ[X]) =
      (∏ u ∈ T, (1 - C (u : ℂ) * X : ℂ[X])) ^ c := by
    have h := Finset.prod_comp (s := (Finset.univ : Finset (DirichletCharacter ℂ n)))
      (fun u : ℂˣ => (1 - C (u : ℂ) * X : ℂ[X])) ev
    simp only [hev] at h
    rw [h, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun u hu => by rw [hfib u hu]
  have h2 := prod_subgroup_one_sub T ev.range hTS
  obtain ⟨⟨u₀, hu₀T, hu₀⟩, hpow⟩ := exists_orderOf_eq_card T ev.range hTS
  -- `c · |T| = φ(n)`
  have hcard : c * T.card = n.totient := by
    have h := Finset.card_eq_sum_card_image ev (Finset.univ : Finset (DirichletCharacter ℂ n))
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n] at h
    rw [mul_comm]
    exact h.symm
  -- `|T|` is the order of `a`
  have hd : T.card = orderOf a := by
    apply Nat.dvd_antisymm
    · -- every `χ(a)` is an `f`-th root of unity
      rw [← hu₀]
      apply orderOf_dvd_of_pow_eq_one
      obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hu₀T
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hev, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
        Units.val_one, map_one, Units.val_one]
    · -- the characters separate points
      apply orderOf_dvd_of_pow_eq_one
      by_contra hne
      have hne' : ((a ^ T.card : (ZMod n)ˣ) : ZMod n) ≠ 1 := fun h => hne (Units.ext h)
      obtain ⟨χ, hχ⟩ :=
        DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne'
      apply hχ
      have h := congrArg Units.val (hpow (ev χ) (Finset.mem_image_of_mem ev (Finset.mem_univ χ)))
      rw [Units.val_pow_eq_pow_val, hev, Units.val_one, ← map_pow] at h
      rw [Units.val_pow_eq_pow_val]
      exact h
  have hpos : 0 < orderOf a := orderOf_pos a
  have hcg : c = g := by
    rw [hd] at hcard
    exact Nat.eq_of_mul_eq_mul_right hpos (hcard.trans hg.symm)
  rw [h1, h2, hd, hcg]

end TauTrack
