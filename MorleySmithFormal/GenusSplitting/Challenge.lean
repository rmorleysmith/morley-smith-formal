module

public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Challenge: genus splitting and composition at discriminants −20 and −23

For discriminant `−20`, the two reduced binary quadratic forms are `Q₀(x, y) = x² + 5y²` and
`Q₁(x, y) = 2x² + 2xy + 3y²`.

1. `q0_mod_twenty`, `q1_mod_twenty`, `q0_q1_coprime_disjoint`: numbers coprime to `20` represented
   by `Q₀` lie in `{1, 9} mod 20`, those represented by `Q₁` lie in `{3, 7} mod 20`, so the two
   forms represent disjoint sets of primes and coprime integers.
2. `q0_mul_q0`, `q0_mul_q1`, `q1_mul_q1`: explicit Brahmagupta–Gauss composition identities for
   the class group `Cl(−20) ≅ ℤ/2`.
3. `cubic_class_diff`: for discriminant `−23` (`Cl(−23) ≅ ℤ/3`), a cubic root of unity `ω` with
   `1 + ω + ω² = 0` and conjugate symmetry `Z₁ = Z₂` collapses `Z₀ + ω Z₁ + ω² Z₂` to `Z₀ − Z₁`.

This file imports only Mathlib and states the results only; the proofs are in `Solution.lean`.
-/

@[expose] public section

namespace GenusSplitting

/-- Principal form `x² + 5y²` of discriminant `−20`. -/
def Q0 (x y : ℤ) : ℤ := x ^ 2 + 5 * y ^ 2

/-- Non-principal form `2x² + 2xy + 3y²` of discriminant `−20`. -/
def Q1 (x y : ℤ) : ℤ := 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2

theorem q0_mod_twenty (x y : ℤ) (h2 : ¬ (2 : ℤ) ∣ Q0 x y) (h5 : ¬ (5 : ℤ) ∣ Q0 x y) :
    Q0 x y % 20 = 1 ∨ Q0 x y % 20 = 9 := by
  sorry

theorem q1_mod_twenty (x y : ℤ) (h2 : ¬ (2 : ℤ) ∣ Q1 x y) (h5 : ¬ (5 : ℤ) ∣ Q1 x y) :
    Q1 x y % 20 = 3 ∨ Q1 x y % 20 = 7 := by
  sorry

theorem q0_q1_coprime_disjoint (x₁ y₁ x₂ y₂ n : ℤ) (h0 : Q0 x₁ y₁ = n) (h1 : Q1 x₂ y₂ = n)
    (h2 : ¬ (2 : ℤ) ∣ n) (h5 : ¬ (5 : ℤ) ∣ n) : False := by
  sorry

theorem q0_mul_q0 (x₁ y₁ x₂ y₂ : ℤ) :
    Q0 x₁ y₁ * Q0 x₂ y₂ = Q0 (x₁ * x₂ - 5 * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
  sorry

theorem q0_mul_q1 (x₁ y₁ x₂ y₂ : ℤ) :
    Q0 x₁ y₁ * Q1 x₂ y₂ =
      Q1 (x₁ * x₂ - y₁ * x₂ - 3 * y₁ * y₂) (x₁ * y₂ + 2 * y₁ * x₂ + y₁ * y₂) := by
  sorry

theorem q1_mul_q1 (x₁ y₁ x₂ y₂ : ℤ) :
    Q1 x₁ y₁ * Q1 x₂ y₂ =
      Q0 (2 * x₁ * x₂ + x₁ * y₂ + y₁ * x₂ - 2 * y₁ * y₂) (x₁ * y₂ + y₁ * x₂ + y₁ * y₂) := by
  sorry

theorem cubic_class_diff {R : Type*} [CommRing R] (Z₀ Z₁ Z₂ ω : R)
    (hconj : Z₁ = Z₂) (hω : 1 + ω + ω ^ 2 = 0) :
    Z₀ + ω * Z₁ + ω ^ 2 * Z₂ = Z₀ - Z₁ := by
  sorry

end GenusSplitting
