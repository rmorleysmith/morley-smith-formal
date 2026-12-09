module

public import TauTrack.LatticeCounts.LambertChi3
public import TauTrack.CMCurves.KunnethTrace27Form

/-!
# `chi3` is the Kronecker symbol `(−3/·)`

`chi3_eq_kroneckerSym`: the function `chi3` of `LatticeCounts/LambertChi3.lean` is TauCeti's `kroneckerSym (-3)`
on the natural numbers. So `card_hex` (our proof, through the pentagonal numbers) and
`coeff_thetaHex_eq_divisor_sum` (TauCeti's count for `A₂`, through a Sturm bound) are the same
statement, `card_hex_kronecker`.

Batch S54 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open TauCeti

namespace TauTrack.LatticeCounts.Lattice

open TauTrack.CMCurves.Lattice TauTrack.CMCurves

theorem chi3_eq_kroneckerSym (d : ℕ) : chi3 d = kroneckerSym (-3) d := by
  have hD : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  rw [kroneckerSym_mod_right hD (d : ℤ)]
  unfold chi3
  have h3 : ((d : ℤ) % (-3 : ℤ)) = ((d % 3 : ℕ) : ℤ) := by
    rw [Int.emod_neg]; norm_cast
  rw [h3]
  have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : d % 3
  · simp
  · simp
  · have : kroneckerSym (-3) ((2 : ℕ) : ℤ) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, kroneckerSym_two_right]; decide
    simpa using this.symm

/-- The hexagonal count with the Kronecker symbol. -/
theorem card_hex_kronecker {N : ℕ} (hN : N ≠ 0) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N}, (1 : ℤ) =
      6 * ∑ d ∈ N.divisors, kroneckerSym (-3) d := by
  rw [card_hex hN]
  simp_rw [chi3_eq_kroneckerSym]

end TauTrack.LatticeCounts.Lattice
