module

public import TauTrack.Siegel.HeckeLagrangian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic

/-!
# Duality on `(ℤ/m)^{2n}` and the size of a Lagrangian

The symplectic form `ω` on `V = (ℤ/m)^{2n}` and the character `e(t) = e^{2πi t/m}` of `ℤ/m` give
the pairing `(y, z) ↦ e(ω(y, z))` of `V` with itself. This pairing is perfect: it identifies `V`
with its own Pontryagin dual. The file proves the counting form of this fact.

* `omegaMod_eq_zero_left`: `ω` is nondegenerate: if `ω(y, z) = 0` for all `y` then `z = 0`.
* `orth L`: the orthogonal `{y : ω(y, z) = 0 for all z ∈ L}` of a submodule `L`.
* `card_mul_card_orth`: **`|L| · |L^⊥| = m^{2n}`** for every submodule `L` of `(ℤ/m)^{2n}`.
* `Sim.card_rowSpace`: **the row space of `γ ∈ O(m)` modulo `m` has exactly `m^n` elements**,
  because it is its own orthogonal (`Sim.mem_rowSpace_iff_omegaMod`).

## Proof of the count

Let `S = ∑_{z ∈ L} ∑_{y ∈ V} e(ω(y, z))`. For fixed `z`, `y ↦ e(ω(y, z))` is a character of `V`,
trivial only for `z = 0` (nondegeneracy, and `e` is a primitive character), so the inner sum is
`|V|` for `z = 0` and `0` otherwise: `S = |V|`. For fixed `y`, `z ↦ e(ω(y, z))` is a character of
`L`, trivial exactly when `y ∈ L^⊥`, so `S = |L| · |L^⊥|`.

Batch S26(a), S19(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

theorem omegaMod_add_left (x x' y : n ⊕ n → ZMod m) :
    omegaMod m (x + x') y = omegaMod m x y + omegaMod m x' y := by
  simp [omegaMod, add_dotProduct]

theorem omegaMod_add_right (x y y' : n ⊕ n → ZMod m) :
    omegaMod m x (y + y') = omegaMod m x y + omegaMod m x y' := by
  simp [omegaMod, mulVec_add, dotProduct_add]

theorem omegaMod_smul_right (t : ZMod m) (x y : n ⊕ n → ZMod m) :
    omegaMod m x (t • y) = t * omegaMod m x y := by
  simp [omegaMod, mulVec_smul, dotProduct_smul]

theorem omegaMod_zero_left (y : n ⊕ n → ZMod m) : omegaMod m 0 y = 0 := by
  simp [omegaMod]

theorem omegaMod_zero_right (x : n ⊕ n → ZMod m) : omegaMod m x 0 = 0 := by
  simp [omegaMod]

/-- `ω(t eᵢ, z) = t (J z)ᵢ`. -/
theorem omegaMod_single_left (i : n ⊕ n) (t : ZMod m) (z : n ⊕ n → ZMod m) :
    omegaMod m (Pi.single i t) z = t * (J n (ZMod m) *ᵥ z) i := by
  rw [omegaMod, single_dotProduct]

/-- **`ω` is nondegenerate**: if `ω(y, z) = 0` for all `y`, then `z = 0`. -/
theorem omegaMod_eq_zero_left {z : n ⊕ n → ZMod m} (h : ∀ y, omegaMod m y z = 0) : z = 0 := by
  have hJz : J n (ZMod m) *ᵥ z = 0 := by
    funext i
    have := h (Pi.single i 1)
    rwa [omegaMod_single_left, one_mul] at this
  have := congrArg (fun v => J n (ZMod m) *ᵥ v) hJz
  simp only [mulVec_mulVec, J_squared, mulVec_zero, neg_mulVec, one_mulVec] at this
  exact neg_eq_zero.mp this

/-- The orthogonal `L^⊥ = {y : ω(y, z) = 0 for all z ∈ L}`. -/
def orth (L : Submodule (ZMod m) (n ⊕ n → ZMod m)) : Submodule (ZMod m) (n ⊕ n → ZMod m) where
  carrier := {y | ∀ z ∈ L, omegaMod m y z = 0}
  add_mem' := fun {a b} ha hb z hz => by
    rw [omegaMod_add_left, ha z hz, hb z hz, add_zero]
  zero_mem' := fun z _ => omegaMod_zero_left z
  smul_mem' := fun t a ha z hz => by
    have : omegaMod m (t • a) z = t * omegaMod m a z := by
      simp [omegaMod, smul_dotProduct]
    rw [this, ha z hz, mul_zero]

theorem mem_orth {L : Submodule (ZMod m) (n ⊕ n → ZMod m)} {y : n ⊕ n → ZMod m} :
    y ∈ orth L ↔ ∀ z ∈ L, omegaMod m y z = 0 := Iff.rfl

variable [NeZero m]

/-- The character `y ↦ e(ω(y, z))` of `V`. -/
noncomputable def pairCharLeft (z : n ⊕ n → ZMod m) : AddChar (n ⊕ n → ZMod m) ℂ where
  toFun y := ZMod.stdAddChar (omegaMod m y z)
  map_zero_eq_one' := by rw [omegaMod_zero_left, AddChar.map_zero_eq_one]
  map_add_eq_mul' := fun y y' => by rw [omegaMod_add_left, AddChar.map_add_eq_mul]

/-- The character `z ↦ e(ω(y, z))` of a submodule `L`. -/
noncomputable def pairCharRight (L : Submodule (ZMod m) (n ⊕ n → ZMod m))
    (y : n ⊕ n → ZMod m) : AddChar L ℂ where
  toFun z := ZMod.stdAddChar (omegaMod m y z.1)
  map_zero_eq_one' := by
    rw [Submodule.coe_zero, omegaMod_zero_right, AddChar.map_zero_eq_one]
  map_add_eq_mul' := fun z z' => by
    rw [Submodule.coe_add, omegaMod_add_right, AddChar.map_add_eq_mul]

theorem pairCharLeft_ne_one {z : n ⊕ n → ZMod m} (hz : z ≠ 0) : pairCharLeft z ≠ 1 := by
  have hJz : J n (ZMod m) *ᵥ z ≠ 0 := by
    intro h0
    apply hz
    apply omegaMod_eq_zero_left
    intro y
    rw [omegaMod, h0, dotProduct_zero]
  obtain ⟨i, hi⟩ : ∃ i, (J n (ZMod m) *ᵥ z) i ≠ 0 := by
    by_contra hcon
    exact hJz (funext fun i => not_not.mp fun h => hcon ⟨i, h⟩)
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (ZMod.isPrimitive_stdAddChar m hi)
  rw [AddChar.mulShift_apply] at ht
  refine AddChar.ne_one_iff.mpr ⟨Pi.single i t, ?_⟩
  change ZMod.stdAddChar (omegaMod m (Pi.single i t) z) ≠ 1
  rwa [omegaMod_single_left, mul_comm]

theorem pairCharRight_ne_one {L : Submodule (ZMod m) (n ⊕ n → ZMod m)} {y : n ⊕ n → ZMod m}
    (hy : y ∉ orth L) : pairCharRight L y ≠ 1 := by
  obtain ⟨z, hz, hc⟩ : ∃ z ∈ L, omegaMod m y z ≠ 0 := by
    by_contra hcon
    exact hy fun z hz => not_not.mp fun h => hcon ⟨z, hz, h⟩
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (ZMod.isPrimitive_stdAddChar m hc)
  rw [AddChar.mulShift_apply] at ht
  refine AddChar.ne_one_iff.mpr ⟨⟨t • z, L.smul_mem t hz⟩, ?_⟩
  change ZMod.stdAddChar (omegaMod m y (t • z)) ≠ 1
  rwa [omegaMod_smul_right, mul_comm]

/-- **`|L| · |L^⊥| = m^{2n}`** for every submodule `L` of `(ℤ/m)^{2n}`. -/
theorem card_mul_card_orth (L : Submodule (ZMod m) (n ⊕ n → ZMod m)) :
    Nat.card L * Nat.card (orth L) = m ^ (2 * Fintype.card n) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Fintype (orth L) := Fintype.ofFinite (orth L)
  have hV : Fintype.card (n ⊕ n → ZMod m) = m ^ (2 * Fintype.card n) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_sum, two_mul]
  -- the double sum, computed in two ways
  have h1 : ∑ z : L, ∑ y : n ⊕ n → ZMod m, ZMod.stdAddChar (omegaMod m y z.1) =
      (Fintype.card (n ⊕ n → ZMod m) : ℂ) := by
    rw [Finset.sum_eq_single (0 : L)]
    · simp [omegaMod_zero_right]
    · intro z _ hz
      have hz' : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
      exact AddChar.sum_eq_zero_of_ne_one (pairCharLeft_ne_one hz')
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∀ y : n ⊕ n → ZMod m, ∑ z : L, ZMod.stdAddChar (omegaMod m y z.1) =
      if y ∈ orth L then (Fintype.card L : ℂ) else 0 := fun y => by
    split_ifs with hy
    · rw [Finset.sum_congr rfl fun z _ => by rw [hy z.1 z.2, AddChar.map_zero_eq_one]]
      simp
    · exact AddChar.sum_eq_zero_of_ne_one (pairCharRight_ne_one hy)
  rw [Finset.sum_comm] at h1
  simp_rw [h2] at h1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  have hcard : (Finset.univ.filter fun y : n ⊕ n → ZMod m => y ∈ orth L).card =
      Fintype.card (orth L) := (Fintype.card_subtype _).symm
  rw [hcard] at h1
  have h3 : ((Fintype.card L * Fintype.card (orth L) : ℕ) : ℂ) =
      ((Fintype.card (n ⊕ n → ZMod m) : ℕ) : ℂ) := by
    rw [← h1]
    push_cast
    ring
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.cast_injective h3, hV]

/-- **The row space of `γ ∈ O(m)` modulo `m` has exactly `m^n` elements.** -/
theorem Sim.card_rowSpace (γ : Sim n m) : Nat.card γ.rowSpace = m ^ Fintype.card n := by
  have horth : orth γ.rowSpace = γ.rowSpace := by
    ext y
    rw [mem_orth, ← γ.mem_rowSpace_iff_omegaMod]
  have h := card_mul_card_orth γ.rowSpace
  rw [horth, two_mul, pow_add] at h
  exact Nat.mul_self_inj.mp h

end TauTrack.Siegel
