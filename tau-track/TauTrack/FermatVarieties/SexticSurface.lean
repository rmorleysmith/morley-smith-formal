module

public import TauTrack.FermatVarieties.Characters
import Mathlib.Tactic

/-!
# Hodge characters of the Fermat sextic surface, by `decide`

For the Fermat surface `X_6² : x₀⁶ + x₁⁶ + x₂⁶ + x₃⁶ = 0`, a character `a ∈ (ℤ/6)⁴` (all `aᵢ ≠ 0`,
`∑ aᵢ = 0`, S42 `fermatChars`) indexes a line of `H²_prim`. **Shioda's criterion**: the line is spanned by a
rational Hodge class iff the level `⟨ta⟩` equals `2` for both units `t = 1, 5` of `ℤ/6`. A character is
**linear** if its entries pair off to sums `0` (it is then carried by a line on the surface).

* `card_hodge_sextic_surface`: **85 Hodge characters.**
* `card_nonlinear_hodge_sextic_surface`: **24 of them are not linear**: degree 6 is the first where lines do
  not carry every Hodge class (Aoki's theorem: all Hodge characters of `X_d^n` are linear iff `d = 4`, `d`
  is prime, or `gcd(d, (n+2)!) = 1`). On a surface the remaining 24 are algebraic anyway (Lefschetz `(1,1)`).
  The counts agree with `scripts/numerics/fermat_hodge_characters.py`.

The definitions (Hodge and linear characters) and the statement of Aoki's theorem are those of
Miranda–Movasati–Rufino–Villaflor, arXiv:2609.27301, Def. 3.9, Def. 3.6 and Thm 3.1, as recorded in
`docs/batches/S43-progress.md`, stage 3.

Batch S43 (`docs/batches/S43-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

open TauTrack.FermatVarieties

/-- Shioda's Hodge condition in degree 6 with four entries: level 2 for `t = 1` and `t = 5`. -/
def IsHodge6 (a : Fin 4 → ZMod 6) : Prop :=
  charLevel a = 2 ∧ charLevel (fun i ↦ 5 * a i) = 2

instance : DecidablePred IsHodge6 := fun a ↦ by unfold IsHodge6; infer_instance

/-- The entries pair off to sums `0`. -/
def IsLinear4 (a : Fin 4 → ZMod 6) : Prop :=
  (a 0 + a 1 = 0 ∧ a 2 + a 3 = 0) ∨ (a 0 + a 2 = 0 ∧ a 1 + a 3 = 0) ∨
    (a 0 + a 3 = 0 ∧ a 1 + a 2 = 0)

instance : DecidablePred IsLinear4 := fun a ↦ by unfold IsLinear4; infer_instance

set_option maxRecDepth 100000 in
/-- **The Fermat sextic surface has 85 Hodge characters.** -/
theorem card_hodge_sextic_surface : ((fermatChars 6 4).filter IsHodge6).card = 85 := by
  decide

set_option maxRecDepth 100000 in
/-- **24 of them are not linear.** -/
theorem card_nonlinear_hodge_sextic_surface :
    ((fermatChars 6 4).filter fun a ↦ IsHodge6 a ∧ ¬ IsLinear4 a).card = 24 := by
  decide

end TauTrack.FermatVarieties
