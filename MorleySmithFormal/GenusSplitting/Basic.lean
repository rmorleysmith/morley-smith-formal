module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic

/-!
# Genus splitting and composition at discriminants −20 and −23

Proofs of the seven statements in `GenusSplitting.Challenge`.
-/

@[expose] public section

namespace MorleySmithFormal.GenusSplitting

def Q0 (x y : ℤ) : ℤ := x ^ 2 + 5 * y ^ 2

def Q1 (x y : ℤ) : ℤ := 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2

private theorem sq_mod_four (m : ℤ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [h]

private theorem sq_mod_five (m : ℤ) : m ^ 2 % 5 = 0 ∨ m ^ 2 % 5 = 1 ∨ m ^ 2 % 5 = 4 := by
  rw [sq, Int.mul_emod]
  have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hm with h | h | h | h | h <;> simp [h]

theorem q0_mod_twenty (x y : ℤ) (h2 : ¬ (2 : ℤ) ∣ Q0 x y) (h5 : ¬ (5 : ℤ) ∣ Q0 x y) :
    Q0 x y % 20 = 1 ∨ Q0 x y % 20 = 9 := by
  have hx4 := sq_mod_four x
  have hy4 := sq_mod_four y
  have hx5 := sq_mod_five x
  have hnd2 : Q0 x y % 2 ≠ 0 := fun h => h2 (Int.dvd_iff_emod_eq_zero.mpr h)
  have hnd5 : Q0 x y % 5 ≠ 0 := fun h => h5 (Int.dvd_iff_emod_eq_zero.mpr h)
  have hmod4 : Q0 x y % 4 = (x ^ 2 % 4 + y ^ 2 % 4) % 4 := by
    dsimp [Q0]
    rw [Int.add_emod, Int.mul_emod 5]
    rcases hy4 with h | h <;> simp [h]
  have hmod5 : Q0 x y % 5 = x ^ 2 % 5 := by
    dsimp [Q0]
    rw [Int.add_emod, Int.mul_emod 5]
    simp
  have hq4 : Q0 x y % 4 = 1 := by omega
  have hq5 : Q0 x y % 5 = 1 ∨ Q0 x y % 5 = 4 := by omega
  omega

private theorem two_mul_add_even (x y : ℤ) (hy : y % 2 = 1) : (2 * (x * (x + y))) % 4 = 0 := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hmul : (x * (x + y)) % 2 = 0 := by
    rw [Int.mul_emod, Int.add_emod]
    rcases hx with hx | hx <;> simp [hx, hy]
  omega

theorem q1_mod_twenty (x y : ℤ) (h2 : ¬ (2 : ℤ) ∣ Q1 x y) (h5 : ¬ (5 : ℤ) ∣ Q1 x y) :
    Q1 x y % 20 = 3 ∨ Q1 x y % 20 = 7 := by
  have hnd2 : Q1 x y % 2 ≠ 0 := fun h => h2 (Int.dvd_iff_emod_eq_zero.mpr h)
  have hy_odd : y % 2 = 1 := by
    have hq2 : Q1 x y % 2 = (2 * x ^ 2 + 2 * x * y + 3 * y ^ 2) % 2 := rfl
    have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hy2 with hy0 | hy1
    · exfalso; apply hnd2; dsimp [Q1]
      have hy2 : y ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hy0]; norm_num
      rw [Int.add_emod, Int.add_emod (2 * x ^ 2), Int.mul_emod 2, Int.mul_emod (2 * x) y,
        Int.mul_emod 2 x, Int.mul_emod 3, hy0, hy2]
      norm_num
    · exact hy1
  have hev := two_mul_add_even x y hy_odd
  have hy4 := sq_mod_four y
  have hlin : Q1 x y = 2 * (x * (x + y)) + 3 * y ^ 2 := by dsimp [Q1]; ring
  have hnd2 : Q1 x y % 2 ≠ 0 := fun h => h2 (Int.dvd_iff_emod_eq_zero.mpr h)
  have hnd5 : Q1 x y % 5 ≠ 0 := fun h => h5 (Int.dvd_iff_emod_eq_zero.mpr h)
  have hq4 : Q1 x y % 4 = 3 := by
    have hm4 : Q1 x y % 4 = (2 * (x * (x + y)) % 4 + (3 * (y ^ 2 % 4)) % 4) % 4 := by
      rw [hlin, Int.add_emod, Int.mul_emod 3]
      simp
    rcases hy4 with h | h <;> rw [h] at hm4 <;> omega
  have h2q : 2 * Q1 x y = (2 * x + y) ^ 2 + 5 * y ^ 2 := by dsimp [Q1]; ring
  have hs5 := sq_mod_five (2 * x + y)
  have h2q5 : (2 * Q1 x y) % 5 = (2 * x + y) ^ 2 % 5 := by
    rw [h2q, Int.add_emod, Int.mul_emod 5]
    simp
  have h2mul : (2 * Q1 x y) % 5 = (2 * (Q1 x y % 5)) % 5 := by
    rw [Int.mul_emod 2]
    simp
  have hq5 : Q1 x y % 5 = 2 ∨ Q1 x y % 5 = 3 := by
    rcases hs5 with h | h | h <;> rw [h] at h2q5 <;> omega
  omega

theorem q0_q1_coprime_disjoint (x₁ y₁ x₂ y₂ n : ℤ) (h0 : Q0 x₁ y₁ = n) (h1 : Q1 x₂ y₂ = n)
    (h2 : ¬ (2 : ℤ) ∣ n) (h5 : ¬ (5 : ℤ) ∣ n) : False := by
  have m0 := q0_mod_twenty x₁ y₁ (by rwa [h0]) (by rwa [h0])
  have m1 := q1_mod_twenty x₂ y₂ (by rwa [h1]) (by rwa [h1])
  omega

theorem q0_mul_q0 (x₁ y₁ x₂ y₂ : ℤ) :
    Q0 x₁ y₁ * Q0 x₂ y₂ = Q0 (x₁ * x₂ - 5 * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
  dsimp [Q0]; ring

theorem q0_mul_q1 (x₁ y₁ x₂ y₂ : ℤ) :
    Q0 x₁ y₁ * Q1 x₂ y₂ =
      Q1 (x₁ * x₂ - y₁ * x₂ - 3 * y₁ * y₂) (x₁ * y₂ + 2 * y₁ * x₂ + y₁ * y₂) := by
  dsimp [Q0, Q1]; ring

theorem q1_mul_q1 (x₁ y₁ x₂ y₂ : ℤ) :
    Q1 x₁ y₁ * Q1 x₂ y₂ =
      Q0 (2 * x₁ * x₂ + x₁ * y₂ + y₁ * x₂ - 2 * y₁ * y₂) (x₁ * y₂ + y₁ * x₂ + y₁ * y₂) := by
  dsimp [Q0, Q1]; ring

theorem cubic_class_diff {R : Type*} [CommRing R] (Z₀ Z₁ Z₂ ω : R)
    (hconj : Z₁ = Z₂) (hω : 1 + ω + ω ^ 2 = 0) :
    Z₀ + ω * Z₁ + ω ^ 2 * Z₂ = Z₀ - Z₁ := by
  subst hconj
  linear_combination Z₁ * hω

end MorleySmithFormal.GenusSplitting
