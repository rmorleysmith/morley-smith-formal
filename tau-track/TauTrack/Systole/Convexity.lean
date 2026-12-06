module

public import TauTrack.Systole.Maximum
import Mathlib.Tactic

/-!
# Sums of lengths over a symmetry orbit are least at the orbifold points (Nielsen realisation in genus 1)

Kerckhoff (1983) and Wolpert (1987) find the curve fixed by a finite group of symmetries as the unique minimum of a
sum of length functions over an orbit: length functions are strictly convex (positive definite Hessian), so the
sum is too, its minimum is unique, and the group, which permutes the summands, must fix it. In genus 1 every
length function `ℓ_{(m,n)}(τ) = |m + nτ|²/Im τ` has hyperbolic Hessian `ℓ·g` (S45 stage 3,
`scripts/numerics/systole_saddle.py`), and the two symmetry orbits give:

* `sumS_eq`, `two_le_sumS`, `sumS_eq_two_iff`: **`ℓ₁ + ℓ_τ = (1 + |τ|²)/Im τ ≥ 2`, with equality only at `i`**: the
  orbit `{1, τ}` of `S` (which swaps the two classes) is minimised exactly at the square torus;
* `sumST_eq`, `two_sqrt_three_le_sumST`, `sumST_eq_iff`: **`ℓ₁ + ℓ_τ + ℓ_{1+τ} ≥ 2√3`, with equality only at
  `ρ`**: the orbit of `ST` (order 3, permuting `1, τ, 1 + τ` up to sign) is minimised exactly at the hexagonal
  torus.

Both inequalities are sums of squares: `1 + x² + y² − 2y = x² + (y − 1)²` and
`2 + 2x + 2x² + 2y² − 2√3 y = 2(x + 1/2)² + 2(y − √3/2)²`.

S45 stage 6 (`docs/batches/S45-progress.md`): the smooth Hessian that finds orbifold points, in its first case.
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex
open scoped MatrixGroups Modular

/-- The sum of the lengths over the `S`-orbit `{1, τ}`. -/
noncomputable def sumS (τ : ℍ) : ℝ := lengthSq τ (1, 0) + lengthSq τ (0, 1)

/-- The sum of the lengths over the `ST`-orbit `{1, τ, 1 + τ}`. -/
noncomputable def sumST (τ : ℍ) : ℝ := lengthSq τ (1, 0) + lengthSq τ (0, 1) + lengthSq τ (1, 1)

theorem lengthSq_eq (τ : ℍ) (m n : ℤ) :
    lengthSq τ (m, n) = (((m : ℝ) + n * τ.re) ^ 2 + ((n : ℝ) * τ.im) ^ 2) / τ.im := by
  rw [lengthSq, normSq_add_mul]

theorem sumS_eq (τ : ℍ) : sumS τ = (1 + τ.re ^ 2 + τ.im ^ 2) / τ.im := by
  rw [sumS, lengthSq_eq, lengthSq_eq]
  push_cast
  ring

theorem sumST_eq (τ : ℍ) : sumST τ = (2 + 2 * τ.re + 2 * τ.re ^ 2 + 2 * τ.im ^ 2) / τ.im := by
  rw [sumST, lengthSq_eq, lengthSq_eq, lengthSq_eq]
  push_cast
  ring

/-- **The `S`-orbit sum is at least `2`.** -/
theorem two_le_sumS (τ : ℍ) : 2 ≤ sumS τ := by
  rw [sumS_eq, le_div_iff₀ τ.im_pos]
  nlinarith [sq_nonneg τ.re, sq_nonneg (τ.im - 1)]

/-- **... with equality only at the square torus `i`.** -/
theorem sumS_eq_two_iff (τ : ℍ) : sumS τ = 2 ↔ τ = UpperHalfPlane.I := by
  constructor
  · intro h
    rw [sumS_eq, div_eq_iff τ.im_pos.ne'] at h
    have hx : τ.re = 0 := by nlinarith [sq_nonneg τ.re, sq_nonneg (τ.im - 1)]
    have hy : τ.im = 1 := by nlinarith [sq_nonneg τ.re, sq_nonneg (τ.im - 1)]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rw [coe_re, hx, UpperHalfPlane.coe_I, Complex.I_re]
    · rw [coe_im, hy, UpperHalfPlane.coe_I, Complex.I_im]
  · rintro rfl
    rw [sumS_eq, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
    norm_num

/-- **The `ST`-orbit sum is at least `2√3`.** -/
theorem two_sqrt_three_le_sumST (τ : ℍ) : 2 * √3 ≤ sumST τ := by
  rw [sumST_eq, le_div_iff₀ τ.im_pos]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (τ.re + 1 / 2), sq_nonneg (τ.im - √3 / 2)]

/-- **... with equality only at the hexagonal torus `ρ`.** -/
theorem sumST_eq_iff (τ : ℍ) : sumST τ = 2 * √3 ↔ τ = ρ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [sumST_eq, div_eq_iff τ.im_pos.ne'] at h
    have hx : τ.re = -1 / 2 := by
      nlinarith [sq_nonneg (τ.re + 1 / 2), sq_nonneg (τ.im - √3 / 2)]
    have hy : τ.im = √3 / 2 := by
      nlinarith [sq_nonneg (τ.re + 1 / 2), sq_nonneg (τ.im - √3 / 2)]
    exact eq_rho_of hx hy
  · rintro rfl
    rw [sumST_eq, rho_re, rho_im]
    have hs : √3 ≠ 0 := by positivity
    field_simp
    nlinarith [h3]

end TauTrack.Systole
