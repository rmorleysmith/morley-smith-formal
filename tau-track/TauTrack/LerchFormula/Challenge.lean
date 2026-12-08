module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Challenge: Lerch's formula for the derivative of Hurwitz's zeta function at `s = 0`

For `a ∈ (0, 1]`, Hurwitz's zeta function `ζ(s, a) = ∑_{n ≥ 0} (n + a)^{−s}` (Mathlib's
`HurwitzZeta.hurwitzZeta`, continued to `ℂ ∖ {1}`, with `a` read in `ℝ/ℤ`) satisfies

  `∂ₛζ(0, a) = log Γ(a) − ½ log 2π`   (Lerch 1894).

In zeta-regularised form this is `∏_{n ≥ 0} (n + a) = √(2π)/Γ(a)`; at `a = 1` it is
`ζ′(0) = −½ log 2π`.

Only Mathlib definitions are used. `Mathlib.Analysis.CStarAlgebra.Classes` is imported only so that
the normed-ring instance on `ℂ` is found by the same path as in the proof's imports. This file
states the result only; the proof is in `Solution.lean`.
-/

@[expose] public section

open scoped Real

namespace LerchFormula

theorem deriv_hurwitzZeta_zero {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    deriv (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  sorry

end LerchFormula
