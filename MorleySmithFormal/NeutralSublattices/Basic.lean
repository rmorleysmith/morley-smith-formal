module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Neutral sublattices, ramified-prime cosets and pole cancellation

Proofs of the seven statements in `NeutralSublattices.Challenge`.
-/

@[expose] public section

namespace MorleySmithFormal.NeutralSublattices

private theorem dvd_two_sq_iff (m : ℤ) : (2 : ℤ) ∣ m ^ 2 ↔ (2 : ℤ) ∣ m := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, sq, Int.mul_emod]
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem dvd_three_sq_iff (m : ℤ) : (3 : ℤ) ∣ m ^ 2 ↔ (3 : ℤ) ∣ m := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, sq, Int.mul_emod]
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h]

theorem sq_norm_even_iff (x y : ℤ) :
    (2 : ℤ) ∣ x ^ 2 + y ^ 2 ↔ (2 : ℤ) ∣ x + y := by
  rw [← dvd_two_sq_iff (x + y)]
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
  rw [h]
  exact (dvd_add_left (dvd_mul_right (2 : ℤ) (x * y))).symm

theorem eisenstein_norm_dvd_three_iff (a b : ℤ) :
    (3 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 ↔ (3 : ℤ) ∣ a + b := by
  rw [← dvd_three_sq_iff (a + b)]
  have h : (a + b) ^ 2 = a ^ 2 - a * b + b ^ 2 + 3 * (a * b) := by ring
  rw [h]
  exact (dvd_add_left (dvd_mul_right (3 : ℤ) (a * b))).symm

theorem eisenstein_norm_neg (a b : ℤ) :
    (-a) ^ 2 - (-a) * (-b) + (-b) ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  ring

theorem neutral_two_pair_weight (q₀ q₁ : ℝ) (h : q₀ + q₁ = 0) :
    2 * q₀ * q₁ = -(q₀ ^ 2 + q₁ ^ 2) := by
  linear_combination (q₀ + q₁) * h

theorem neutral_two_shell_sum (q₀ q₁ S₀ S_all : ℝ) (h : q₀ + q₁ = 0) :
    ((q₀ ^ 2 + q₁ ^ 2) * S₀ + 2 * q₀ * q₁ * (S_all - S₀)) / 2 =
      (q₀ ^ 2 + q₁ ^ 2) * (2 * S₀ - S_all) / 2 := by
  linear_combination (S_all - S₀) * (q₀ + q₁) / 2 * h

theorem neutral_three_shell_sum (q₀ q₁ q₂ S₀ S₁ S₂ : ℝ)
    (hq : q₀ + q₁ + q₂ = 0) (hinv : S₁ = S₂) :
    ((q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) * S₀ + (q₀ * q₁ + q₁ * q₂ + q₂ * q₀) * S₁ +
        (q₀ * q₂ + q₁ * q₀ + q₂ * q₁) * S₂) / 2 =
      (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) * (3 * S₀ - (S₀ + S₁ + S₂)) / 4 := by
  subst hinv
  linear_combination (S₁ / 2) * (q₀ + q₁ + q₂) * hq

theorem mod_seven_not_universal :
    ∃ q q' : Fin 7 → ℝ,
      (∑ i, q i = 0) ∧ (∑ i, q' i = 0) ∧
        (∑ i, q i ^ 2 = ∑ i, q' i ^ 2) ∧ (∑ i, q i * q (i + 1) ≠ ∑ i, q' i * q' (i + 1)) := by
  refine ⟨fun i => if i = 1 then 1 else if i = 6 then -1 else 0,
    fun i => if i = 0 then 1 else if i = 1 then -1 else 0, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num

end MorleySmithFormal.NeutralSublattices
