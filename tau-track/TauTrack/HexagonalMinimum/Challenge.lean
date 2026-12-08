module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Challenge: the hexagonal lattice is the minimum of theta and Epstein; `y⁶|Δ|` peaks at `ρ`

For `τ` in the upper half-plane `ℍ` the lattice `ℤτ + ℤ`, scaled by `(Im τ)^{−1/2}`, has covolume
one; every planar lattice of covolume one arises this way up to rotation. Write
`Q_τ(c, d) = |cτ + d|² / Im τ` for its norm form. Let `ρ = −1/2 + i√3/2` (Mathlib's
`UpperHalfPlane.ρ`), the hexagonal lattice. The statements are:

1. **Montgomery (1988).** For every `t > 0` the theta function
   `Θ_τ(t) = ∑_{(c, d) ∈ ℤ²} exp(−π t Q_τ(c, d))` converges, and `Θ_ρ(t) ≤ Θ_τ(t)` for every
   `τ ∈ ℍ`: among lattices of covolume one the hexagonal lattice has the smallest Gaussian sum, at
   every temperature.
2. **Rankin (1953), Cassels (1959), Ennola (1964), Diananda (1964).** For every real `s > 1` the
   Epstein zeta function `E(τ, s) = ∑_{(c, d) ≠ 0} Q_τ(c, d)^{−s}` converges, and
   `E(ρ, s) ≤ E(τ, s)`. In the sum as written the term at `(0, 0)` is `(Im τ / 0)^s`, which Lean
   evaluates to `0^s = 0`, so it is the sum over the non-zero vectors.
3. **The maximum of `y⁶|Δ(τ)|` is at `ρ`.** For Mathlib's discriminant `Δ = η²⁴`,
   `(Im τ)⁶ |Δ(τ)| ≤ (Im ρ)⁶ |Δ(ρ)|` for every `τ ∈ ℍ`. The function `y⁶|Δ|` is invariant under
   `SL(2, ℤ)`; by Kronecker's first limit formula its logarithm is, up to constants, the constant
   term of `E(τ, s)` at its pole `s = 1`, so this follows from 2.

Only Mathlib definitions are used. This file states the result only; the proof is in
`Solution.lean`.
-/

@[expose] public section

open UpperHalfPlane
open scoped Real

namespace HexagonalMinimum

theorem summable_theta (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦ Real.exp (-π * t * ‖(p.1 : ℂ) * τ + p.2‖ ^ 2 / τ.im) := by
  sorry

/-- Montgomery's theorem: the hexagonal lattice minimises the theta function. -/
theorem theta_minimal (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    ∑' p : ℤ × ℤ, Real.exp (-π * t * ‖(p.1 : ℂ) * UpperHalfPlane.ρ + p.2‖ ^ 2 /
        UpperHalfPlane.ρ.im) ≤
      ∑' p : ℤ × ℤ, Real.exp (-π * t * ‖(p.1 : ℂ) * τ + p.2‖ ^ 2 / τ.im) := by
  sorry

theorem summable_epstein (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable fun p : ℤ × ℤ ↦ (τ.im / ‖(p.1 : ℂ) * τ + p.2‖ ^ 2) ^ s := by
  sorry

/-- The Rankin–Cassels–Ennola–Diananda theorem: the hexagonal lattice minimises the Epstein zeta
function for `s > 1`. -/
theorem epstein_minimal (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    ∑' p : ℤ × ℤ, (UpperHalfPlane.ρ.im / ‖(p.1 : ℂ) * UpperHalfPlane.ρ + p.2‖ ^ 2) ^ s ≤
      ∑' p : ℤ × ℤ, (τ.im / ‖(p.1 : ℂ) * τ + p.2‖ ^ 2) ^ s := by
  sorry

/-- `(Im τ)⁶ |Δ(τ)|` is largest at `ρ`. -/
theorem discriminant_max (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤
      UpperHalfPlane.ρ.im ^ 6 * ‖ModularForm.discriminant UpperHalfPlane.ρ‖ := by
  sorry

end HexagonalMinimum
