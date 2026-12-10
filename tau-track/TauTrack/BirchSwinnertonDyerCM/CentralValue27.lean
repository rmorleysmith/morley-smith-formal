module

public import TauTrack.BirchSwinnertonDyerCM.Period27

/-!
# Towards the central value of 27a3: the Fermat integral is the real period

The construction sheet `docs/batches/S56-central-value-27.md` reduces `L(f, 1) = Ω/9`
(`BSDInputs27Two.centralValue`, `f = η(3z)²η(9z)²`, `Ω` the real period of `y² + y = x³`) to

`L(f, 1) = (1/3)·∫₀¹ dX/(1 − X³)^{2/3}`,

the integral of the invariant differential `dX/Y²` of the Fermat cubic `X³ + Y³ = 1` along its real
arc from `(0, 1)` to `(1, 0)`, by the substitution `X = b/a`, `Y = c/a` in the cubic theta functions
(`cubic_identity`, `logDeriv_c_div_b` of `LatticeLadder/CubicSystem.lean`). This file proves the part that is
special-function algebra:

* `integral_fermat_cubic`: `∫₀¹ dX/(1 − X³)^{2/3} = B(1/3, 1/3)/3` (Euler's beta integral, TauCeti's
  `integral_one_sub_rpow_rpow`).
* `beta_third_third`: `B(1/3, 1/3) = √3·Γ(1/3)³/(2π)` (reflection formula).
* `beta_third_third_eq_period`: **`B(1/3, 1/3) = Ω`**, the real period of `y² + y = x³`
  (`realPeriod27`).
* `fermat_integral_eq_period`: `(1/3)·∫₀¹ dX/(1 − X³)^{2/3} = Ω/9`.

Not proved here: that `L(f, 1)` equals one third of the Fermat integral (steps 1–4 of the sheet).
-/

@[expose] public section

open Real MeasureTheory Set ProbabilityTheory

namespace TauTrack.BirchSwinnertonDyerCM

/-- `B(1/3, 1/3) = √3·Γ(1/3)³/(2π)`. -/
theorem beta_third_third : beta (1 / 3) (1 / 3) = √3 * Gamma (1 / 3) ^ 3 / (2 * π) := by
  have h := Gamma_third_mul_two_thirds
  have hG2 : 0 < Gamma (2 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : (0 : ℝ) < √3 := by positivity
  have h' : √3 * (Gamma (1 / 3) * Gamma (2 / 3)) = 2 * π := by rw [h]; field_simp
  rw [beta, show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by norm_num, div_eq_div_iff hG2.ne' (by positivity)]
  linear_combination (-(Gamma (1 / 3)) ^ 2) * h'

/-- **`B(1/3, 1/3)` is the real period of `y² + y = x³`.** -/
theorem beta_third_third_eq_period : beta (1 / 3) (1 / 3) = E27Q.minimalRealPeriod := by
  rw [beta_third_third, realPeriod27]

/-- The integral of `dX/Y²` along the real arc of the Fermat cubic `X³ + Y³ = 1`. -/
theorem integral_fermat_cubic :
    ∫ s in (0 : ℝ)..1, ((1 - s ^ 3) ^ (2 / 3 : ℝ))⁻¹ = beta (1 / 3) (1 / 3) / 3 := by
  have h := TauCeti.integral_one_sub_rpow_rpow (p := 3) (b := 1 / 3) (by norm_num) (by norm_num)
  rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have h0 : 0 ≤ 1 - s ^ 3 := by
    have := pow_le_one₀ hs.1 hs.2 (n := 3)
    linarith
  rw [rpow_three, show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num, Real.rpow_neg h0]

/-- One third of the Fermat integral is `Ω/9`: the value `BSDInputs27Two.centralValue` asks of
`L(f, 1)`. -/
theorem fermat_integral_eq_period :
    (1 / 3 : ℝ) * ∫ s in (0 : ℝ)..1, ((1 - s ^ 3) ^ (2 / 3 : ℝ))⁻¹ =
      E27Q.minimalRealPeriod / 9 := by
  rw [integral_fermat_cubic, beta_third_third_eq_period]
  ring

end TauTrack.BirchSwinnertonDyerCM
