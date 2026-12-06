module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import MorleySmithFormal.FermatSimplices.Basic

/-!
# Solution: Pham's simplicial join, Fermat quartic Hodge counts, and K3 Frobenius traces
-/

@[expose] public section

namespace FermatSimplices

def quarticChars (m w : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun a => (∑ i : Fin m, ((a i).val + 1)) = 4 * w)

theorem pham_join_alt_sum (d : ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.choose m k : ℤ) * d ^ k) = (1 - d) ^ m :=
  MorleySmithFormal.FermatSimplices.pham_join_alt_sum d m

theorem pham_quartic_surface_counts :
    Nat.choose 3 1 * 4 ^ 1 = 12 ∧ Nat.choose 3 2 * 4 ^ 2 = 48 ∧ Nat.choose 3 3 * 4 ^ 3 = 64 ∧
      (12 - 48 + 64 : ℤ) - 1 = (4 - 1) ^ 3 :=
  MorleySmithFormal.FermatSimplices.pham_quartic_surface_counts

theorem fermat_quartic_surface_hodge :
    (quarticChars 4 1).card = 1 ∧ (quarticChars 4 2).card = 19 ∧
      (quarticChars 4 3).card = 1 :=
  MorleySmithFormal.FermatSimplices.fermat_quartic_surface_hodge

theorem fermat_quartic_fourfold_hodge :
    (quarticChars 6 2).card = 21 ∧ (quarticChars 6 3).card = 141 ∧
      (quarticChars 6 4).card = 21 :=
  MorleySmithFormal.FermatSimplices.fermat_quartic_fourfold_hodge

theorem fermat_k3_ns_trace (c8 cm8 : ℤ) (h8 : c8 = 1 ∨ c8 = -1) (hm8 : cm8 = 1 ∨ cm8 = -1) :
    let h := 5 + 3 * (c8 * cm8) + 6 * (c8 + cm8)
    h = 20 ∨ h = 2 ∨ h = -4 :=
  MorleySmithFormal.FermatSimplices.fermat_k3_ns_trace c8 cm8 h8 hm8

end FermatSimplices
