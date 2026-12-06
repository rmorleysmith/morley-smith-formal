module

public import TauTrack.FermatVarieties.QuarticSurface
import Mathlib.Tactic

/-!
# The 183 characters of the Fermat quartic fourfold

`Y : x₀⁴ + ⋯ + x₅⁴ = 0` in `ℙ⁵`, `d = 4`, `m = 6`. `H⁴_prim(Y)` has rank 183; its eigenlines under
`μ₄⁶/μ₄` are indexed by `fermatChars 4 6`. Counts by `decide` (4096 tuples; the recursion limit is
raised for the kernel).

* `card_fermatChars_four_six`: **183 characters**.
* `card_six_level_two`, `card_six_level_three`, `card_six_level_four`: **levels 2, 3, 4 occur 21, 141, 21
  times**: `h^{3,1} = 21`, `h^{2,2}_prim = 141`, `h^{1,3} = 21` (`[memory]` for the reading as Hodge numbers).
* `card_six_level_one`, `card_six_level_five`: no characters of level 1 or 5 (`h^{4,0} = 0`).
* `six_level_three_stable`: **every character of level 3 keeps level 3 under `(ℤ/4)ˣ`** (from
  `charLevel_neg`, `6 − 3 = 3`): all 141 type-`(2,2)` eigenlines are Hodge classes, 142 with `h²`.
* `card_six_level_three_even_ones`, `card_six_level_three_odd_ones`: the level-3 characters with an even
  (odd) number of entries equal to 1 number 91 (50): the classes defined over `ℚ(i)` (needing `√2`), by
  the Jacobi-sum rule `j(a) = p²(2/p)^{n₁(a)}` of `scripts/numerics/fermat_fourfold.py`.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

set_option maxRecDepth 100000

/-- **183 characters.** -/
theorem card_fermatChars_four_six : (fermatChars 4 6).card = 183 := by decide

theorem card_six_level_one : ((fermatChars 4 6).filter fun a ↦ charLevel a = 1).card = 0 := by decide

/-- **Levels 2, 3, 4 occur 21, 141, 21 times.** -/
theorem card_six_level_two : ((fermatChars 4 6).filter fun a ↦ charLevel a = 2).card = 21 := by decide

theorem card_six_level_three : ((fermatChars 4 6).filter fun a ↦ charLevel a = 3).card = 141 := by
  decide

theorem card_six_level_four : ((fermatChars 4 6).filter fun a ↦ charLevel a = 4).card = 21 := by decide

theorem card_six_level_five : ((fermatChars 4 6).filter fun a ↦ charLevel a = 5).card = 0 := by decide

/-- The number of entries equal to `1`. -/
def onesCount {m : ℕ} (a : Fin m → ZMod 4) : ℕ := (Finset.univ.filter fun i ↦ a i = 1).card

/-- Level-3 characters with an even number of `1`s: 91 (the classes over `ℚ(i)`). -/
theorem card_six_level_three_even_ones :
    ((fermatChars 4 6).filter fun a ↦ charLevel a = 3 ∧ onesCount a % 2 = 0).card = 91 := by
  decide

/-- Level-3 characters with an odd number of `1`s: 50 (the classes that need `√2`). -/
theorem card_six_level_three_odd_ones :
    ((fermatChars 4 6).filter fun a ↦ charLevel a = 3 ∧ onesCount a % 2 = 1).card = 50 := by
  decide

/-- The unit `3 = −1` acts as conjugation, for any number of variables. -/
theorem unitAct_three' {m : ℕ} (u : (ZMod 4)ˣ) (hu : (u : ZMod 4) = 3) (a : Fin m → ZMod 4) :
    unitAct u a = -a := by
  funext i
  change (u : ZMod 4) * a i = -a i
  rw [hu, show (3 : ZMod 4) = -1 from rfl, neg_one_mul]

theorem unitAct_one' {m : ℕ} (u : (ZMod 4)ˣ) (hu : (u : ZMod 4) = 1) (a : Fin m → ZMod 4) :
    unitAct u a = a := by
  funext i
  change (u : ZMod 4) * a i = a i
  rw [hu, one_mul]

/-- **Level 3 is Galois-stable on the fourfold**: a type-`(2,2)` eigenline stays of type `(2,2)`. -/
theorem six_level_three_stable {a : Fin 6 → ZMod 4} (ha : a ∈ fermatChars 4 6)
    (h3 : charLevel a = 3) (u : (ZMod 4)ˣ) : charLevel (unitAct u a) = 3 := by
  rcases units_zmod_four u with hu | hu
  · rw [unitAct_one' u hu, h3]
  · rw [unitAct_three' u hu, charLevel_neg ha, h3]

/-- In general, on a Fermat hypersurface of degree 4 in an even number `m = 2k` of variables, the middle
level `k` is stable under `(ℤ/4)ˣ`: every eigenline of the middle Hodge type `(k−1, k−1)` is a Hodge class. -/
theorem middle_level_stable {k : ℕ} {a : Fin (2 * k) → ZMod 4} (ha : a ∈ fermatChars 4 (2 * k))
    (hk : charLevel a = k) (u : (ZMod 4)ˣ) : charLevel (unitAct u a) = k := by
  rcases units_zmod_four u with hu | hu
  · rw [unitAct_one' u hu, hk]
  · rw [unitAct_three' u hu, charLevel_neg ha, hk]
    omega

end TauTrack.FermatVarieties
