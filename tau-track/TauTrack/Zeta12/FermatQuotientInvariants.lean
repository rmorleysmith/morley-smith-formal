module

public import Mathlib

/-!
# C2d: the invariant pieces of `∧³H¹` for the cyclic quotients of the Fermat curve `F₁₂`

S68, construction sheet `docs/CS-GKS-TRIPLE.md`. The curves are `C^12_{a,b} : y¹² = xᵃ(1 − x)ᵇ`
with `c = −a − b`, `a, b ≠ 0`, and no prime dividing `12`, `a` and `b` (Lilienfeldt–Shnidman's
notation). Scaling `(a, b, c)` by a unit, or permuting it (a Möbius map permuting `0, 1, ∞`), gives an
isomorphic curve.

`H¹ ⊗ ℂ` is the sum of the characters `u` of `μ₁₂ = ⟨y ↦ ζy⟩` with `ua, ub, uc ≠ 0`. The character `u`
has type `(1,0)` exactly when the representatives in `[0, 12)` satisfy `ua + ub + uc = 12`. A cycle
attached to `(C, e)` with `e` fixed by `μ₁₂` (the Gross–Kudla–Schoen or Ceresa cycle) has its class
in the span of the triples `{u₁, u₂, u₃}` with `u₁ + u₂ + u₃ = 0` (`inv3`). Such a triple carries the
Hecke character `∏ α_{uᵢ}` of `ℚ(ζ₁₂)`, `α_u = −J(χ^{ua}, χ^{ub})`. Its infinity type is the vector
`(#{i : v uᵢ of type (1,0)})` over `v = 1, 5, 7, 11` (`hlist`).

The forced zero `M = f_{ψ_i} ⊗ f_{ψ_ρ²}` of `H³(E_i × E_ρ²)` has infinity types the Galois orbit of
`(3, 1, 2, 0)` (`orbit12`); the mirror `(2, 1)` has the orbit of `(3, 2, 1, 0)` (`orbit21`).

* `classification`: every admissible `(a, b)` is equivalent to one of six (`sixCurves`).
* `inv3_one_two`: on `y¹² = x(1 − x)²` (genus 4) the invariant triples are one Galois orbit of four,
  all of `M`'s infinity type (`hlist_one_two`).
* `inv3_one_three`, `inv3_one_five`: the two genus-3 curves (`C^12_{1,3}` is the Picard curve
  `y³ = x⁴ + 1`) have no invariant triple, as in `PicardInvariants`.
* `inv3_one_four`: two triples, of the `ψ_ρ³` type `(0,3,0,3)`, `(3,0,3,0)` (Schoen's family).
* `inv3_one_one`: the hyperelliptic `C^12_{1,1}` has ten, with one orbit of the mirror type.
* `no_other_M_type`: of the six, only `(1, 2)` has an invariant triple of `M`'s infinity type.

`scripts/numerics/zeta12_fermat_quotients.py` then shows, exactly at every prime `p ≡ 1 (mod 12)`
below 700, that the `(1, 2)` piece is **not** `M` itself but a relative with the same infinity type.
PARI identifies its Hecke character (conductor of norm 144) and finds root number `−1`.
-/

@[expose] public section

namespace TauTrack.Zeta12.FermatQuotientInvariants

/-- The characters of `μ₁₂` in `H¹(C^12_{a,b})`. -/
def H1 (a b : ZMod 12) : Finset (ZMod 12) :=
  Finset.univ.filter fun u ↦ u * a ≠ 0 ∧ u * b ≠ 0 ∧ u * (-a - b) ≠ 0

/-- The characters of type `(1,0)`. -/
def Hol (a b : ZMod 12) : Finset (ZMod 12) :=
  (H1 a b).filter fun u ↦ (u * a).val + (u * b).val + (u * (-a - b)).val = 12

/-- Triples of characters of `∧³H¹` fixed by `μ₁₂`. -/
def inv3 (a b : ZMod 12) : Finset (Finset (ZMod 12)) :=
  ((H1 a b).powersetCard 3).filter fun T ↦ T.sum id = 0

/-- Infinity type of the triple `T` over the embeddings `v = 1, 5, 7, 11` of `ℚ(ζ₁₂)`. -/
def hlist (a b : ZMod 12) (T : Finset (ZMod 12)) : List ℕ :=
  [1, 5, 7, 11].map fun v : ZMod 12 ↦ (T.filter fun u ↦ v * u ∈ Hol a b).card

/-- Infinity types of `M = f_{ψ_i} ⊗ f_{ψ_ρ²}`: `ψ_i` counts at `v ≡ 1 (mod 4)`, `ψ_ρ²` twice at
`v ≡ 1 (mod 3)`, and the Galois orbit. -/
def orbit12 : Finset (List ℕ) := {[3, 1, 2, 0], [1, 3, 0, 2], [2, 0, 3, 1], [0, 2, 1, 3]}

/-- Infinity types of the mirror `f_{ψ_i²} ⊗ f_{ψ_ρ}`. -/
def orbit21 : Finset (List ℕ) := {[3, 2, 1, 0], [2, 3, 0, 1], [1, 0, 3, 2], [0, 1, 2, 3]}

/-- No prime dividing 12 divides both `a` and `b` (so `y¹² = xᵃ(1 − x)ᵇ` is irreducible). -/
def Admissible (a b : ZMod 12) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ¬(2 ∣ a.val ∧ 2 ∣ b.val) ∧ ¬(3 ∣ a.val ∧ 3 ∣ b.val)

instance (a b : ZMod 12) : Decidable (Admissible a b) := by unfold Admissible; infer_instance

/-- Isomorphic curves: `(a, b, c)` and `(a', b', c')` agree up to a unit and a permutation. -/
def Equiv (a b a' b' : ZMod 12) : Prop :=
  ∃ t ∈ ({1, 5, 7, 11} : Finset (ZMod 12)),
    ({t * a, t * b, t * (-a - b)} : Multiset (ZMod 12)) = {a', b', -a' - b'}

instance (a b a' b' : ZMod 12) : Decidable (Equiv a b a' b') := by unfold Equiv; infer_instance

def sixCurves : Finset (ZMod 12 × ZMod 12) := {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 11)}

theorem classification :
    ∀ a b : ZMod 12, Admissible a b → ∃ c ∈ sixCurves, Equiv a b c.1 c.2 := by decide

theorem card_H1_Hol :
    ((H1 1 1).card, (H1 1 2).card, (H1 1 3).card, (H1 1 4).card, (H1 1 5).card, (H1 1 11).card)
      = (10, 8, 6, 8, 6, 0) ∧
    ((Hol 1 1).card, (Hol 1 2).card, (Hol 1 3).card, (Hol 1 4).card, (Hol 1 5).card)
      = (5, 4, 3, 4, 3) := by decide

theorem inv3_one_two : inv3 1 2 = {{1, 2, 9}, {2, 3, 7}, {3, 10, 11}, {5, 9, 10}} := by decide

set_option maxRecDepth 100000 in
theorem hlist_one_two : ∀ T ∈ inv3 1 2, hlist 1 2 T ∈ orbit12 := by
  rw [inv3_one_two]; decide

theorem inv3_one_three : inv3 1 3 = ∅ := by decide

theorem inv3_one_five : inv3 1 5 = ∅ := by decide

theorem inv3_one_four : inv3 1 4 = {{1, 4, 7}, {5, 8, 11}} := by decide

theorem hlist_one_four :
    hlist 1 4 {1, 4, 7} = [3, 0, 3, 0] ∧ hlist 1 4 {5, 8, 11} = [0, 3, 0, 3] := by decide

theorem card_inv3_one_one : (inv3 1 1).card = 10 := by decide

set_option maxRecDepth 100000 in
theorem mirror_one_one : ∀ T ∈ ({{1, 3, 8}, {3, 4, 5}, {4, 9, 11}, {7, 8, 9}} :
    Finset (Finset (ZMod 12))), T ∈ inv3 1 1 ∧ hlist 1 1 T ∈ orbit21 := by decide

set_option maxRecDepth 100000 in
/-- Of the six curves, only `y¹² = x(1 − x)²` has an invariant triple of `M`'s infinity type. -/
theorem no_other_M_type :
    ∀ c ∈ sixCurves, (∃ T ∈ inv3 c.1 c.2, hlist c.1 c.2 T ∈ orbit12) ↔ c = (1, 2) := by
  decide

end TauTrack.Zeta12.FermatQuotientInvariants
