module

public import TauTrack.BirchSwinnertonDyer.Tamagawa11
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tate's rule `c_p = −v_p(j)` for 11a1 at 11

At a prime of split multiplicative reduction, `E` over `ℚ_p` is Tate's curve `𝔾_m/q^ℤ` with
`v_p(q) = −v_p(j)`, and `c_p = v_p(q)`. For 11a1 (`y² + y = x³ − x² − 10x − 20`, TauCeti's `curve11a2`):

* `j_curve11a2`: `j = 496³/(−11⁵)`;
* `padicValRat_j_curve11a2`: **`v₁₁(j) = −5`**;
* `tate_rule_curve11a2`: **`c₁₁ = 5 = −v₁₁(j)` and `11 ∤ c₄`**. The Tamagawa number is the corpus's
  `tamagawaNumberAt_curve11a2_primeEleven` (`BirchSwinnertonDyer/Tamagawa11.lean`, TauCeti's Tate algorithm, type `I₅`).
-/

@[expose] public section

open WeierstrassCurve TauCeti.WorkedExamples

namespace TauTrack.Hub.Tamagawa

/-- `j(11a1) = 496³/(−11⁵)`. -/
theorem j_curve11a2 : (curve11a2.baseChange ℚ).j = (496 : ℚ) ^ 3 / (-11 ^ 5) := by
  simp [WeierstrassCurve.j, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    WeierstrassCurve.map_c₄, Δ_curve11a2, c₄_curve11a2]
  norm_num

/-- **`v₁₁(j) = −5`**: the Tate parameter of 11a1 at 11 has `v₁₁(q) = −v₁₁(j) = 5`. -/
theorem padicValRat_j_curve11a2 : padicValRat 11 (curve11a2.baseChange ℚ).j = -5 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h496 : padicValRat 11 (496 : ℚ) = 0 := by
    rw [show (496 : ℚ) = ((496 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp
  rw [j_curve11a2, show (496 : ℚ) ^ 3 / (-11 ^ 5) = -((496 : ℚ) ^ 3 / (11 : ℚ) ^ 5) by ring,
    padicValRat.neg, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.pow, padicValRat.pow, h496]
  have h11 : padicValRat 11 (11 : ℚ) = 1 := by
    rw [show (11 : ℚ) = ((11 : ℕ) : ℚ) by norm_num]
    exact padicValRat.self (by norm_num)
  rw [h11]
  norm_num

/-- **Tate's rule at 11 for 11a1**: `c₁₁ = 5 = −v₁₁(j)`, at a prime of multiplicative reduction
(`11 ∤ c₄`). The Tamagawa number is the corpus's (`BirchSwinnertonDyer/Tamagawa11.lean`, through TauCeti's Tate
algorithm, type `I₅`). -/
theorem tate_rule_curve11a2 :
    (curve11a2.baseChange ℚ).tamagawaNumberAt TauTrack.BirchSwinnertonDyer.primeEleven = 5 ∧
      ((5 : ℕ) : ℤ) = -padicValRat 11 (curve11a2.baseChange ℚ).j ∧ ¬ (11 : ℤ) ∣ curve11a2.c₄ :=
  ⟨TauTrack.BirchSwinnertonDyer.tamagawaNumberAt_curve11a2_primeEleven, by rw [padicValRat_j_curve11a2]; norm_num,
    by rw [c₄_curve11a2]; norm_num⟩

end TauTrack.Hub.Tamagawa
