module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import MorleySmithFormal.NeutralSublattices.Basic

/-!
# Solution: neutral sublattices, ramified-prime cosets and pole cancellation

Restates `NeutralSublattices.Challenge` and discharges every theorem from
`MorleySmithFormal.NeutralSublattices`.
-/

@[expose] public section

namespace NeutralSublattices

theorem sq_norm_even_iff (x y : ℤ) :
    (2 : ℤ) ∣ x ^ 2 + y ^ 2 ↔ (2 : ℤ) ∣ x + y :=
  MorleySmithFormal.NeutralSublattices.sq_norm_even_iff x y

theorem eisenstein_norm_dvd_three_iff (a b : ℤ) :
    (3 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 ↔ (3 : ℤ) ∣ a + b :=
  MorleySmithFormal.NeutralSublattices.eisenstein_norm_dvd_three_iff a b

theorem eisenstein_norm_neg (a b : ℤ) :
    (-a) ^ 2 - (-a) * (-b) + (-b) ^ 2 = a ^ 2 - a * b + b ^ 2 :=
  MorleySmithFormal.NeutralSublattices.eisenstein_norm_neg a b

theorem neutral_two_pair_weight (q₀ q₁ : ℝ) (h : q₀ + q₁ = 0) :
    2 * q₀ * q₁ = -(q₀ ^ 2 + q₁ ^ 2) :=
  MorleySmithFormal.NeutralSublattices.neutral_two_pair_weight q₀ q₁ h

theorem neutral_two_shell_sum (q₀ q₁ S₀ S_all : ℝ) (h : q₀ + q₁ = 0) :
    ((q₀ ^ 2 + q₁ ^ 2) * S₀ + 2 * q₀ * q₁ * (S_all - S₀)) / 2 =
      (q₀ ^ 2 + q₁ ^ 2) * (2 * S₀ - S_all) / 2 :=
  MorleySmithFormal.NeutralSublattices.neutral_two_shell_sum q₀ q₁ S₀ S_all h

theorem neutral_three_shell_sum (q₀ q₁ q₂ S₀ S₁ S₂ : ℝ)
    (hq : q₀ + q₁ + q₂ = 0) (hinv : S₁ = S₂) :
    ((q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) * S₀ + (q₀ * q₁ + q₁ * q₂ + q₂ * q₀) * S₁ +
        (q₀ * q₂ + q₁ * q₀ + q₂ * q₁) * S₂) / 2 =
      (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) * (3 * S₀ - (S₀ + S₁ + S₂)) / 4 :=
  MorleySmithFormal.NeutralSublattices.neutral_three_shell_sum q₀ q₁ q₂ S₀ S₁ S₂ hq hinv

theorem mod_seven_not_universal :
    ∃ q q' : Fin 7 → ℝ,
      (∑ i, q i = 0) ∧ (∑ i, q' i = 0) ∧
        (∑ i, q i ^ 2 = ∑ i, q' i ^ 2) ∧ (∑ i, q i * q (i + 1) ≠ ∑ i, q' i * q' (i + 1)) :=
  MorleySmithFormal.NeutralSublattices.mod_seven_not_universal

end NeutralSublattices
