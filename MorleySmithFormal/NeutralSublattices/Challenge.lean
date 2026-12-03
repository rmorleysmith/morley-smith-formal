module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Challenge: neutral sublattices, ramified-prime cosets and pole cancellation

A periodic charge distribution on `ℤ[i]` modulo `(1 + i)` or on `ℤ[ω]` modulo `(1 − ω)` assigns
charges `q_r` to the cosets `r` modulo the ramified prime `p ∈ {2, 3}`.

1. `sq_norm_even_iff`: in `ℤ[i]`, `2 ∣ x² + y² ↔ 2 ∣ x + y` (cosets modulo `1 + i`).
2. `eisenstein_norm_dvd_three_iff`: in `ℤ[ω]`, `3 ∣ a² − ab + b² ↔ 3 ∣ a + b` (cosets modulo `1 − ω`).
3. `eisenstein_norm_neg`: inversion `(a, b) ↦ (−a, −b)` preserves `a² − ab + b²`.
4. `neutral_two_pair_weight`: for `q₀ + q₁ = 0`, `2 q₀ q₁ = −(q₀² + q₁²)`.
5. `neutral_two_shell_sum`: the algebraic identity collapsing any neutral two-coset crystal on
   `ℤ[i] / (1 + i)` to a multiple of `2 S₀ − S_all`.
6. `neutral_three_shell_sum`: the algebraic identity collapsing any neutral three-coset crystal on
   `ℤ[ω] / (1 − ω)` (with inversion symmetry `S₁ = S₂`) to a multiple of `3 S₀ − (S₀ + S₁ + S₂)`.
7. `mod_seven_not_universal`: at `p = 7`, two neutral charge vectors with the same `∑ qᵢ²` can
   have different nearest-coset pair sums `∑ qᵢ q_{i+1}` (failure of universality).

This file imports only Mathlib and states the results only; the proofs are in `Solution.lean`.
-/

@[expose] public section

namespace NeutralSublattices

theorem sq_norm_even_iff (x y : ℤ) :
    (2 : ℤ) ∣ x ^ 2 + y ^ 2 ↔ (2 : ℤ) ∣ x + y := by
  sorry

theorem eisenstein_norm_dvd_three_iff (a b : ℤ) :
    (3 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 ↔ (3 : ℤ) ∣ a + b := by
  sorry

theorem eisenstein_norm_neg (a b : ℤ) :
    (-a) ^ 2 - (-a) * (-b) + (-b) ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  sorry

theorem neutral_two_pair_weight (q₀ q₁ : ℝ) (h : q₀ + q₁ = 0) :
    2 * q₀ * q₁ = -(q₀ ^ 2 + q₁ ^ 2) := by
  sorry

theorem neutral_two_shell_sum (q₀ q₁ S₀ S_all : ℝ) (h : q₀ + q₁ = 0) :
    ((q₀ ^ 2 + q₁ ^ 2) * S₀ + 2 * q₀ * q₁ * (S_all - S₀)) / 2 =
      (q₀ ^ 2 + q₁ ^ 2) * (2 * S₀ - S_all) / 2 := by
  sorry

theorem neutral_three_shell_sum (q₀ q₁ q₂ S₀ S₁ S₂ : ℝ)
    (hq : q₀ + q₁ + q₂ = 0) (hinv : S₁ = S₂) :
    ((q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) * S₀ + (q₀ * q₁ + q₁ * q₂ + q₂ * q₀) * S₁ +
        (q₀ * q₂ + q₁ * q₀ + q₂ * q₁) * S₂) / 2 =
      (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) * (3 * S₀ - (S₀ + S₁ + S₂)) / 4 := by
  sorry

theorem mod_seven_not_universal :
    ∃ q q' : Fin 7 → ℝ,
      (∑ i, q i = 0) ∧ (∑ i, q' i = 0) ∧
        (∑ i, q i ^ 2 = ∑ i, q' i ^ 2) ∧ (∑ i, q i * q (i + 1) ≠ ∑ i, q' i * q' (i + 1)) := by
  sorry

end NeutralSublattices
