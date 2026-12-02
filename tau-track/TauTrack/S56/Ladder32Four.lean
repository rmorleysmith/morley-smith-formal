import TauTrack.S56.Ladder32High
import TauTrack.S56.RamanujanSigma

/-!
# The fourth rung at `i`, with Ramanujan's identity supplied

`rung4_four` of `Ladder32High.lean` takes `RamanujanSigma` as a hypothesis; `ramanujan_sigma`
(`RamanujanSigma.lean`, from Mathlib's `D E₂ = (E₂² − E₄)/12`) discharges it.

* `nine_psiBracket_eq`: `9·[Ψ, Ψ]₂ = Ψ²·(2𝓔² + 8E₄(x²) − E₄(x))`.
* `rung4_four_eq`: **`9·Σ α⁴ q^{N(α)} = q·(Ψ²·(2𝓔² + 8E₄(x²) − E₄(x)))(q⁴)`** at every `N`, with
  `Ψ = Σ_{n ≥ 0} x^{n(n+1)/2}`, `𝓔 = 1 + 24Σ(σ(n) − 2σ(n/2))xⁿ`, `E₄ = 1 + 240Σσ₃(n)xⁿ`.

That the bracket in `E₄` equals `9·P(x)¹⁶/P(x²)⁸` (so that the rung is `η(4z)¹⁴/η(8z)⁴`) is Jacobi's
eight-square theorem; it is checked by script (`scripts/numerics/s56_rung_i34.py`), not proved here.
-/

open PowerSeries

namespace TauTrack.S56

open TauTrack.S54 TauTrack.S54.Lattice

theorem nine_psiBracket_eq :
    C 9 * psiBracket =
      psiT ^ 2 * (C 2 * eisTwo ^ 2 + C 8 * expand 2 two_ne_zero eisFour - eisFour) :=
  nine_psiBracket ramanujan_sigma

theorem rung4_four_eq (N : ℕ) :
    9 * rung4 4 N = 2 * coeff N (X * expand 4 (by norm_num)
      (psiT ^ 2 * (C 2 * eisTwo ^ 2 + C 8 * expand 2 two_ne_zero eisFour - eisFour))) :=
  rung4_four ramanujan_sigma N

end TauTrack.S56
