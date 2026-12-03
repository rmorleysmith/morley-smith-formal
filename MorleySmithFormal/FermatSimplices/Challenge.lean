module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

/-!
# Challenge: Pham's simplicial join, Fermat quartic Hodge counts, and K3 Frobenius traces

1. `pham_join_alt_sum`: the alternating count of `(k − 1)`-simplices in the `m`-fold join
   `μ_d * ⋯ * μ_d` (where each join adds one coordinate of `ℤ/d`) equals `(1 − d)^m`.
2. `pham_quartic_surface_counts`: for the Fermat quartic K3 surface (`d = 4, m = 3`), Pham's
   polyhedron has `12` vertices, `48` edges, and `64` triangles, giving reduced Betti rank
   `dim H̃₂ = 12 − 48 + 64 − 1 = 27 = (4 − 1)³`.
3. `fermat_quartic_surface_hodge`: the `3⁴ = 81` interior characters `a ∈ {1, 2, 3}⁴` of
   the Fermat quartic surface split by Hodge weight `(∑ a_i)/4 ∈ {1, 2, 3}` into `(1, 19, 1)`.
4. `fermat_quartic_fourfold_hodge`: the `3⁶ = 729` interior characters `a ∈ {1, 2, 3}⁶` of
   the Fermat quartic fourfold split by Hodge weight `∈ {2, 3, 4}` into `(21, 141, 21)`.
5. `fermat_k3_ns_trace`: for odd primes `p`, the Néron–Severi Frobenius trace multiplier
   `5 + 3 χ₋₄(p) + 6(χ₈(p) + χ₋₈(p))` takes only the three rank/Galois values `20, 2, −4`.

This file imports only Mathlib and states the results only; the proofs are in `Solution.lean`.
-/

@[expose] public section

namespace FermatSimplices

/-- Characters `a : Fin m → Fin 3` with values `a_i + 1 ∈ {1, 2, 3}` of total weight `4 * w`. -/
def quarticChars (m w : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun a => (∑ i : Fin m, ((a i).val + 1)) = 4 * w)

theorem pham_join_alt_sum (d : ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * d ^ k) = (1 - d) ^ m := by
  sorry

theorem pham_quartic_surface_counts :
    Nat.choose 3 1 * 4 ^ 1 = 12 ∧ Nat.choose 3 2 * 4 ^ 2 = 48 ∧ Nat.choose 3 3 * 4 ^ 3 = 64 ∧
      (12 - 48 + 64 : ℤ) - 1 = (4 - 1) ^ 3 := by
  sorry

theorem fermat_quartic_surface_hodge :
    (quarticChars 4 1).card = 1 ∧ (quarticChars 4 2).card = 19 ∧
      (quarticChars 4 3).card = 1 := by
  sorry

theorem fermat_quartic_fourfold_hodge :
    (quarticChars 6 2).card = 21 ∧ (quarticChars 6 3).card = 141 ∧
      (quarticChars 6 4).card = 21 := by
  sorry

theorem fermat_k3_ns_trace (c8 cm8 : ℤ) (h8 : c8 = 1 ∨ c8 = -1) (hm8 : cm8 = 1 ∨ cm8 = -1) :
    let h := 5 + 3 * (c8 * cm8) + 6 * (c8 + cm8)
    h = 20 ∨ h = 2 ∨ h = -4 := by
  sorry

end FermatSimplices
