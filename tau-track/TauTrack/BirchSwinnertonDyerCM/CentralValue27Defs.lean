module

public import TauTrack.CMCurves.Modularity27
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The central value of `27a3`: the shared objects of the Fermat-cubic route

`docs/batches/S56-central-value-27.md`, route F. With `x = q³`:

* `fermatSeries = P(x)²·P(x³)²`, so that `η(3z)²η(9z)² = q·fermatSeries(q³)` (`eta27Series_eq_fermat`);
* `fermatG x`, its sum on the real interval;
* `FermatSide`: the statement `∫₀¹ x^{−2/3}·G(x) dx = ∫₀¹ ds/(1 − s³)^{2/3}`, the change of variables
  `s = b(x)/a(x)` along the Fermat cubic `X³ + Y³ = 1` parametrised by the cubic theta functions.

The Mellin side, `L(f, 1) = (1/3)·∫₀¹ x^{−2/3}·G(x) dx`, is stated where the cusp form is available.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.CMCurves

/-- `P(x)²·P(x³)²`: the first rung in the variable `x = q³`, without its factor `x^{1/3}`. -/
noncomputable def fermatSeries : ℤ⟦X⟧ :=
  (pentagonalSeries ℤ) ^ 2 * (expand 3 (by norm_num) (pentagonalSeries ℤ)) ^ 2

theorem eta27Series_eq_fermat : eta27Series = X * expand 3 (by norm_num) fermatSeries := by
  have h9 : expand 9 (by norm_num) (pentagonalSeries ℤ) =
      expand 3 (by norm_num) (expand 3 (by norm_num) (pentagonalSeries ℤ)) := by
    rw [← expand_mul]
  rw [eta27Series, fermatSeries, map_mul, map_pow, map_pow, h9, mul_assoc]

/-- The sum of `fermatSeries` at a real point. -/
noncomputable def fermatG (x : ℝ) : ℝ := ∑' n : ℕ, ((coeff n fermatSeries : ℤ) : ℝ) * x ^ n

/-- The change of variables along the Fermat cubic (steps F4–F8 of the sheet). -/
def FermatSide : Prop :=
  ∫ x in (0 : ℝ)..1, x ^ (-(2 / 3) : ℝ) * fermatG x =
    ∫ s in (0 : ℝ)..1, ((1 - s ^ 3) ^ (2 / 3 : ℝ))⁻¹

end TauTrack.BirchSwinnertonDyerCM
