module

public import TauTrack.FermatVarieties.Characters
import Mathlib.Tactic

/-!
# The open character of the Fermat sixfold `X^6_{44}`

`X^6_{44} : x₀⁴⁴ + ⋯ + x₇⁴⁴ = 0`. A character `a ∈ (ℤ/44)⁸` (all `aᵢ ≠ 0`, `∑ aᵢ = 0`, S42 `fermatChars`) indexes a
line of `H⁶_prim`. **Shioda's criterion**: the line carries rational Hodge classes iff the level
`⟨ta⟩ = (∑ (t aᵢ).val)/44` is `4` for every unit `t` (S43 stage 3; the class is then of type `(3, 3)`).

Miranda–Movasati–Rufino–Villaflor (arXiv:2609.27301, Table 2, Remark 4.15, `[source, P]`) single out the exceptional
tuple `ξ₄₄ = (8, 11, 15, 19, 27, 31, 43)`: `X^6_{44}` is the Fermat variety of smallest degree and dimension where the
Hodge conjecture is open, and the open classes are those whose characters involve `ξ₄₄`. On the sixfold `ξ₄₄` appears
joined with `ε = (22)`:

* `chi44_mem`: `χ = (8, 11, 15, 19, 27, 31, 43, 22)` is a character of `X^6_{44}`.
* `chi44_hodge`: **it satisfies Shioda's criterion: level 4 under each of the 20 units of `ℤ/44`.**
* `chi44_hodge_subtuples`: **its only proper Hodge sub-tuples are `ξ₄₄` (the first seven entries) and `ε = (22)`**, so
  the class is the join `ξ₄₄ ∗ ε` and nothing else (MMRV's tuples of any length: `∑ ⟨t aᵢ⟩ = 22 · #S`).
* `xi44_stabiliser`: no unit `t ≠ 1` maps the set of entries of `ξ₄₄` to itself, so the Galois orbit has
  `φ(44) = 20` members.

`scripts/numerics/fermat_sixfold_44.py` classifies every Hodge character of `X^6_{44}` (`[script]`): the ones no known
construction reaches are exactly the 20 conjugates `tξ₄₄ ⊔ (22)`, `20 · 8! = 806400` characters.

S47 stage 8(b) (`docs/batches/S47-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

open TauTrack.FermatVarieties Finset

/-- The open character of `X^6_{44}`: `ξ₄₄` joined with `ε = (22)`. -/
def chi44 : Fin 8 → ZMod 44 := ![8, 11, 15, 19, 27, 31, 43, 22]

theorem chi44_mem : chi44 ∈ fermatChars 44 8 := by
  rw [mem_fermatChars]
  decide

/-- **Shioda's criterion for `χ`**: level 4 under every unit of `ℤ/44`. -/
theorem chi44_hodge : ∀ t : ZMod 44, Nat.Coprime t.val 44 → charLevel (fun i ↦ t * chi44 i) = 4 := by
  decide

/-- The Hodge condition for a sub-tuple on the index set `S`: `∑_{i ∈ S} (t aᵢ).val = 22 · #S` for every unit. -/
def IsHodgeSub44 (a : Fin 8 → ZMod 44) (S : Finset (Fin 8)) : Prop :=
  ∀ t : ZMod 44, Nat.Coprime t.val 44 → ∑ i ∈ S, (t * a i).val = 22 * S.card

instance (a : Fin 8 → ZMod 44) (S : Finset (Fin 8)) : Decidable (IsHodgeSub44 a S) := by
  unfold IsHodgeSub44; infer_instance

set_option maxRecDepth 100000 in
/-- **The only proper Hodge sub-tuples of `χ` are `ξ₄₄` and `ε`.** -/
theorem chi44_hodge_subtuples :
    ∀ S : Finset (Fin 8), S.Nonempty → S ≠ univ →
      (IsHodgeSub44 chi44 S ↔ S = {7} ∨ S = univ.erase 7) := by
  decide

/-- **The Galois orbit of `ξ₄₄` has 20 members**: no unit `t ≠ 1` maps its entries into themselves. -/
theorem xi44_stabiliser : ∀ t : ZMod 44, Nat.Coprime t.val 44 → t ≠ 1 →
    ∃ i : Fin 7, ∀ j : Fin 7, t * chi44 (Fin.castSucc i) ≠ chi44 (Fin.castSucc j) := by
  decide

end TauTrack.FermatVarieties
