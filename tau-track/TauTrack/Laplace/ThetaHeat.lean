module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The heat equation for the Jacobi theta function

Mathlib's `jacobiTheta₂ z τ = ∑_{n ∈ ℤ} e^{2πi n z + πi n² τ}` (for `Im τ > 0`), with
`jacobiTheta₂' z τ` its derivative in `z`.

* `hasSum_deriv_jacobiTheta₂_snd`: `∂θ/∂τ = ∑ πi n² · (term)`.
* `hasSum_deriv_jacobiTheta₂'`: `∂²θ/∂z² = ∑ (2πi n)² · (term)`.
* `jacobiTheta₂_heat`: **the heat equation `∂²θ/∂z² = 4πi · ∂θ/∂τ`**.
* `iteratedDeriv_two_jacobiTheta₂`: the same with the second derivative written as
  `iteratedDeriv 2`.

Each term satisfies the equation because `(2πi n)² = 4πi · πi n²`; the content is that both
series may be differentiated term by term, which follows from Mathlib's uniform bounds for the
terms and the theorem on locally uniform limits of holomorphic functions
(`hasSum_deriv_of_summable_norm`).

At `τ = i t` the equation reads `∂θ/∂t = (1/4π) ∂²θ/∂x²`: `θ` is the heat kernel of the circle.
This is the rank one case of the heat equation `Δ_w ϑ_L = 4πi ∂_τ ϑ_L` for the Jacobi theta
function of a lattice (roadmap S20(a)); the general case is not proved here.
-/

@[expose] public section

open Complex Real

namespace TauTrack

theorem hasDerivAt_jacobiTheta₂_term_snd (n : ℤ) (z τ : ℂ) :
    HasDerivAt (fun t : ℂ => jacobiTheta₂_term n z t)
      (jacobiTheta₂_term n z τ * (π * I * n ^ 2)) τ := by
  have h1 : HasDerivAt (fun t : ℂ => 2 * π * I * n * z + π * I * n ^ 2 * t) (π * I * n ^ 2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (π * I * (n : ℂ) ^ 2)).const_add
      (2 * π * I * n * z)
  exact h1.cexp

theorem hasDerivAt_jacobiTheta₂'_term_fst (n : ℤ) (z τ : ℂ) :
    HasDerivAt (fun w : ℂ => jacobiTheta₂'_term n w τ)
      (2 * π * I * n * (jacobiTheta₂_term n z τ * (2 * π * I * n))) z := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * π * I * n * w + π * I * n ^ 2 * τ) (2 * π * I * n) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * π * I * (n : ℂ))).add_const
      (π * I * (n : ℂ) ^ 2 * τ)
  exact h1.cexp.const_mul (2 * π * I * n)

/-- **`∂θ/∂τ = ∑ πi n² e^{2πi n z + πi n² τ}`.** -/
theorem hasSum_deriv_jacobiTheta₂_snd (z : ℂ) {τ : ℂ} (hτ : 0 < im τ) :
    HasSum (fun n : ℤ => π * I * n ^ 2 * jacobiTheta₂_term n z τ)
      (deriv (fun t : ℂ => jacobiTheta₂ z t) τ) := by
  set T : ℝ := τ.im / 2 with hTdef
  have hT : 0 < T := half_pos hτ
  set U : Set ℂ := {t | T < t.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : τ ∈ U := by
    change T < τ.im
    rw [hTdef]
    linarith
  have hsum : Summable fun n : ℤ => rexp (-π * (T * n ^ 2 - 2 * |z.im| * |n|)) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound |z.im| hT 0
  have key := hasSum_deriv_of_summable_norm (F := fun (n : ℤ) (t : ℂ) => jacobiTheta₂_term n z t)
    hsum (fun n t _ => (hasDerivAt_jacobiTheta₂_term_snd n z t).differentiableAt.differentiableWithinAt)
    hUo (fun n t ht => norm_jacobiTheta₂_term_le hT le_rfl (le_of_lt ht) n) hτU
  have e : (fun t : ℂ => ∑' n : ℤ, jacobiTheta₂_term n z t) = fun t : ℂ => jacobiTheta₂ z t := rfl
  rw [e] at key
  convert key using 1
  funext n
  rw [(hasDerivAt_jacobiTheta₂_term_snd n z τ).deriv]
  ring

/-- **`∂²θ/∂z² = ∑ (2πi n)² e^{2πi n z + πi n² τ}`.** -/
theorem hasSum_deriv_jacobiTheta₂' (z : ℂ) {τ : ℂ} (hτ : 0 < im τ) :
    HasSum (fun n : ℤ => (2 * π * I * n) ^ 2 * jacobiTheta₂_term n z τ)
      (deriv (fun w : ℂ => jacobiTheta₂' w τ) z) := by
  set S : ℝ := |z.im| + 1 with hSdef
  set U : Set ℂ := {w | |w.im| < S} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hzU : z ∈ U := by
    change |z.im| < S
    rw [hSdef]
    linarith
  have hsum : Summable fun n : ℤ => 2 * π * |(n : ℝ)| * rexp (-π * (τ.im * n ^ 2 - 2 * S * |n|)) := by
    have h := (summable_pow_mul_jacobiTheta₂_term_bound S hτ 1).mul_left (2 * π)
    refine h.congr fun n => ?_
    simp only [pow_one]
    push_cast
    ring
  have key := hasSum_deriv_of_summable_norm (F := fun (n : ℤ) (w : ℂ) => jacobiTheta₂'_term n w τ)
    hsum (fun n w _ =>
      (hasDerivAt_jacobiTheta₂'_term_fst n w τ).differentiableAt.differentiableWithinAt)
    hUo (fun n w hw => by
      have := norm_jacobiTheta₂'_term_le hτ (le_of_lt hw) le_rfl n
      simpa using this) hzU
  have e : (fun w : ℂ => ∑' n : ℤ, jacobiTheta₂'_term n w τ) = fun w : ℂ => jacobiTheta₂' w τ := rfl
  rw [e] at key
  convert key using 1
  funext n
  rw [(hasDerivAt_jacobiTheta₂'_term_fst n z τ).deriv]
  ring

/-- **The heat equation for the Jacobi theta function**: `∂²θ/∂z² = 4πi · ∂θ/∂τ`. -/
theorem jacobiTheta₂_heat (z : ℂ) {τ : ℂ} (hτ : 0 < im τ) :
    deriv (fun w : ℂ => jacobiTheta₂' w τ) z =
      4 * π * I * deriv (fun t : ℂ => jacobiTheta₂ z t) τ := by
  refine (hasSum_deriv_jacobiTheta₂' z hτ).unique ?_
  have h := (hasSum_deriv_jacobiTheta₂_snd z hτ).mul_left (4 * π * I)
  convert h using 1
  funext n
  ring

theorem deriv_jacobiTheta₂_fst {τ : ℂ} (hτ : 0 < im τ) :
    deriv (fun w : ℂ => jacobiTheta₂ w τ) = fun w : ℂ => jacobiTheta₂' w τ :=
  funext fun w => (hasDerivAt_jacobiTheta₂_fst w hτ).deriv

/-- The heat equation with the second derivative written as `iteratedDeriv 2`. -/
theorem iteratedDeriv_two_jacobiTheta₂ (z : ℂ) {τ : ℂ} (hτ : 0 < im τ) :
    iteratedDeriv 2 (fun w : ℂ => jacobiTheta₂ w τ) z =
      4 * π * I * deriv (fun t : ℂ => jacobiTheta₂ z t) τ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_jacobiTheta₂_fst hτ, jacobiTheta₂_heat z hτ]

end TauTrack
