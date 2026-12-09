module

public import TauTrack.Zeros.LerchStirling
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Solution: Lerch's formula for the derivative of Hurwitz's zeta function at `s = 0`

Restates `Challenge.lean` and proves it from `TauTrack.Zeros.LerchStirling.deriv_hurwitzZeta_zero`
(`Zeros/LerchStirling.lean`).

The route: the periodic quadratic `P(t) = (fract t − fract t²)/2` is the kernel of both sides.
On each interval `[n, n + 1]` the fundamental theorem of calculus gives
`ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1) ∫₀^∞ P(t)(t + a)^{−s−2} dt` for `Re s > 1`; the
integral is holomorphic for `Re s > −1`, so the identity holds there by the identity theorem; at
`s = 0` the integral is Stieltjes's form of Stirling's remainder for `log Γ(a)` (TauCeti), and the
three derivatives add up to `log Γ(a) − ½ log 2π`. No Bohr–Mollerup argument, convexity or
Stieltjes constants are used. The usual routes are Hurwitz's or Hermite's integral formula with
Binet's second formula, or the functional equation of Hurwitz's zeta function.
-/

@[expose] public section

open scoped Real

namespace LerchFormula

theorem deriv_hurwitzZeta_zero {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    deriv (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) :=
  TauTrack.Zeros.LerchStirling.deriv_hurwitzZeta_zero ha

end LerchFormula
