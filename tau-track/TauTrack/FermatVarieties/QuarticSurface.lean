module

public import TauTrack.FermatVarieties.Characters
import Mathlib.Tactic

/-!
# The 21 characters of the Fermat quartic surface

`X : x⁴ + y⁴ + z⁴ + w⁴ = 0`, `d = m = 4`. `H²_prim(X)` has rank 21; its eigenlines under `μ₄⁴/μ₄` are
indexed by `fermatChars 4 4`. All statements here are checked by `decide`.

* `card_fermatChars_four`: **21 characters**.
* `card_level_one`, `card_level_two`, `card_level_three`: **levels 1, 2, 3 occur 1, 19, 1 times**,
  the Hodge numbers `h^{2,0} = 1`, `h^{1,1}_prim = 19`, `h^{0,2} = 1` (`[memory]` for the reading of
  levels as Hodge types).
* `units_zmod_four`, `unitAct_three`: `(ℤ/4)ˣ = {1, 3}`, and `3` acts as `a ↦ −a`.
* `level_two_stable`: every character of level 2 keeps level 2 under `(ℤ/4)ˣ`: the Galois orbit of a
  type-`(1,1)` eigenline stays of type `(1,1)`. With the hyperplane class this gives the 20 Hodge
  classes of `X` (Picard number 20).
* `transcendental_chars`: **the characters whose Galois orbit leaves level 2 are exactly
  `T = {(1,1,1,1), (3,3,3,3)}`**, one orbit (`orbit_one`): the transcendental lattice has rank 2.
* `level_two_selfConjugate`: the only character of level 2 fixed by `a ↦ −a` is `(2,2,2,2)`, so the 19
  level-2 characters fall into `1 + 9 = 10` Galois orbits.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

/-- **21 characters.** -/
theorem card_fermatChars_four : (fermatChars 4 4).card = 21 := by decide

/-- **Levels 1, 2, 3 occur 1, 19, 1 times.** -/
theorem card_level_one : ((fermatChars 4 4).filter fun a ↦ charLevel a = 1).card = 1 := by decide

theorem card_level_two : ((fermatChars 4 4).filter fun a ↦ charLevel a = 2).card = 19 := by decide

theorem card_level_three : ((fermatChars 4 4).filter fun a ↦ charLevel a = 3).card = 1 := by decide

theorem level_one_chars : (fermatChars 4 4).filter (fun a ↦ charLevel a = 1) = {![1, 1, 1, 1]} := by
  decide

theorem level_three_chars :
    (fermatChars 4 4).filter (fun a ↦ charLevel a = 3) = {![3, 3, 3, 3]} := by
  decide

/-- `(ℤ/4)ˣ = {1, 3}`. -/
theorem units_zmod_four (u : (ZMod 4)ˣ) : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
  fin_cases u <;> decide

/-- The unit `3 = −1` acts as conjugation. -/
theorem unitAct_three (u : (ZMod 4)ˣ) (hu : (u : ZMod 4) = 3) (a : Fin 4 → ZMod 4) :
    unitAct u a = -a := by
  funext i
  change (u : ZMod 4) * a i = -a i
  rw [hu, show (3 : ZMod 4) = -1 from rfl, neg_one_mul]

theorem unitAct_one (u : (ZMod 4)ˣ) (hu : (u : ZMod 4) = 1) (a : Fin 4 → ZMod 4) :
    unitAct u a = a := by
  funext i
  change (u : ZMod 4) * a i = a i
  rw [hu, one_mul]

/-- **Level 2 is Galois-stable**: a type-`(1,1)` eigenline stays of type `(1,1)`. -/
theorem level_two_stable {a : Fin 4 → ZMod 4} (ha : a ∈ fermatChars 4 4) (h2 : charLevel a = 2)
    (u : (ZMod 4)ˣ) : charLevel (unitAct u a) = 2 := by
  rcases units_zmod_four u with hu | hu
  · rw [unitAct_one u hu, h2]
  · rw [unitAct_three u hu, charLevel_neg ha, h2]

/-- **The transcendental characters**: those whose conjugate or self has level `≠ 2`. -/
theorem transcendental_chars :
    (fermatChars 4 4).filter (fun a ↦ charLevel a ≠ 2 ∨ charLevel (-a) ≠ 2) =
      {![1, 1, 1, 1], ![3, 3, 3, 3]} := by
  decide

/-- The Galois orbit of `(1,1,1,1)` is `T`. -/
theorem orbit_one (u : (ZMod 4)ˣ) :
    unitAct u ![1, 1, 1, 1] = ![1, 1, 1, 1] ∨ unitAct u ![1, 1, 1, 1] = ![3, 3, 3, 3] := by
  rcases units_zmod_four u with hu | hu
  · exact Or.inl (unitAct_one u hu _)
  · refine Or.inr ?_
    rw [unitAct_three u hu]
    decide

/-- The only self-conjugate character of level 2 is `(2,2,2,2)`: 19 = 1 + 2·9, ten Galois orbits. -/
theorem level_two_selfConjugate :
    (fermatChars 4 4).filter (fun a ↦ charLevel a = 2 ∧ -a = a) = {![2, 2, 2, 2]} := by
  decide

end TauTrack.FermatVarieties
