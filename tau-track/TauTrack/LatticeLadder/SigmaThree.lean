module

public import TauTrack.LatticeLadder.EulerSigma

/-!
# `Σ σ₃(n)xⁿ` and the statement of Ramanujan's identity for `Σ σ(n)xⁿ`

* `sigma3S = Σ_{N ≥ 1} σ₃(N) x^N`.
* `RamanujanSigma`: the statement `6·θS = S − 12·S² + 5·S₃` for `S = Σ σ(N)x^N` (`sigmaS`), which is
  Ramanujan's `D E₂ = (E₂² − E₄)/12` with `E₂ = 1 − 24·S`, `E₄ = 1 + 240·S₃`, coefficient by
  coefficient: `12·Σ_{j=1}^{n−1} σ(j)σ(n−j) = 5σ₃(n) − (6n − 1)σ(n)`.

The proof is `ramanujan_sigma` in `LatticeLadder/RamanujanSigma.lean`; the statement is kept apart so that the
rungs that use it do not depend on how it is proved.

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.LatticeLadder

/-- `Σ_{N ≥ 1} σ₃(N) x^N`. -/
noncomputable def sigma3S : ℤ⟦X⟧ := mk fun N ↦ ∑ d ∈ N.divisors, (d : ℤ) ^ 3

theorem coeff_sigma3S (N : ℕ) : coeff N sigma3S = ∑ d ∈ N.divisors, (d : ℤ) ^ 3 := coeff_mk _ _

/-- Ramanujan's identity `D E₂ = (E₂² − E₄)/12`, as a statement about `S = Σ σ(N)x^N`. -/
def RamanujanSigma : Prop :=
  C (6 : ℤ) * thetaD sigmaS = sigmaS - C (12 : ℤ) * sigmaS ^ 2 + C (5 : ℤ) * sigma3S

end TauTrack.LatticeLadder
