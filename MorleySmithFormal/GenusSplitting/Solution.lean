module

public import Mathlib.Algebra.Ring.Int.Defs
public import MorleySmithFormal.GenusSplitting.Basic

/-!
# Solution: genus splitting and composition at discriminants −20 and −23

Restates `GenusSplitting.Challenge` and discharges every theorem from
`MorleySmithFormal.GenusSplitting`.
-/

@[expose] public section

namespace GenusSplitting

/-- Principal form `x² + 5y²` of discriminant `−20`. -/
def Q0 (x y : ℤ) : ℤ := x ^ 2 + 5 * y ^ 2

/-- Non-principal form `2x² + 2xy + 3y²` of discriminant `−20`. -/
def Q1 (x y : ℤ) : ℤ := 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2

theorem q0_mod_twenty (x y : ℤ) (h2 : ¬ (2 : ℤ) ∣ Q0 x y) (h5 : ¬ (5 : ℤ) ∣ Q0 x y) :
    Q0 x y % 20 = 1 ∨ Q0 x y % 20 = 9 :=
  MorleySmithFormal.GenusSplitting.q0_mod_twenty x y h2 h5

theorem q1_mod_twenty (x y : ℤ) (h2 : ¬ (2 : ℤ) ∣ Q1 x y) (h5 : ¬ (5 : ℤ) ∣ Q1 x y) :
    Q1 x y % 20 = 3 ∨ Q1 x y % 20 = 7 :=
  MorleySmithFormal.GenusSplitting.q1_mod_twenty x y h2 h5

theorem q0_q1_coprime_disjoint (x₁ y₁ x₂ y₂ n : ℤ) (h0 : Q0 x₁ y₁ = n) (h1 : Q1 x₂ y₂ = n)
    (h2 : ¬ (2 : ℤ) ∣ n) (h5 : ¬ (5 : ℤ) ∣ n) : False :=
  MorleySmithFormal.GenusSplitting.q0_q1_coprime_disjoint x₁ y₁ x₂ y₂ n h0 h1 h2 h5

theorem q0_mul_q0 (x₁ y₁ x₂ y₂ : ℤ) :
    Q0 x₁ y₁ * Q0 x₂ y₂ = Q0 (x₁ * x₂ - 5 * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) :=
  MorleySmithFormal.GenusSplitting.q0_mul_q0 x₁ y₁ x₂ y₂

theorem q0_mul_q1 (x₁ y₁ x₂ y₂ : ℤ) :
    Q0 x₁ y₁ * Q1 x₂ y₂ =
      Q1 (x₁ * x₂ - y₁ * x₂ - 3 * y₁ * y₂) (x₁ * y₂ + 2 * y₁ * x₂ + y₁ * y₂) :=
  MorleySmithFormal.GenusSplitting.q0_mul_q1 x₁ y₁ x₂ y₂

theorem q1_mul_q1 (x₁ y₁ x₂ y₂ : ℤ) :
    Q1 x₁ y₁ * Q1 x₂ y₂ =
      Q0 (2 * x₁ * x₂ + x₁ * y₂ + y₁ * x₂ - 2 * y₁ * y₂) (x₁ * y₂ + y₁ * x₂ + y₁ * y₂) :=
  MorleySmithFormal.GenusSplitting.q1_mul_q1 x₁ y₁ x₂ y₂

theorem cubic_class_diff {R : Type*} [CommRing R] (Z₀ Z₁ Z₂ ω : R)
    (hconj : Z₁ = Z₂) (hω : 1 + ω + ω ^ 2 = 0) :
    Z₀ + ω * Z₁ + ω ^ 2 * Z₂ = Z₀ - Z₁ :=
  MorleySmithFormal.GenusSplitting.cubic_class_diff Z₀ Z₁ Z₂ ω hconj hω

end GenusSplitting
