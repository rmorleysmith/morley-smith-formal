module

public import TauTrack.Dedekind.Twelve
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Euler's product `∏(1 − qⁿ)` is a theta series for the character modulo 12

Euler's pentagonal number theorem (Mathlib's `pentagonalSeries`) says
`∏(1 − qⁿ) = Σ_k (−1)ᵏ q^{k(3k−1)/2}`. With `m = k(3k − 1)/2` one has `24m + 1 = (6k − 1)²`, and the
sign `(−1)ᵏ` is the value at `6k − 1` of the quadratic character `χ₁₂ = χ₋₄·χ₋₃` modulo 12
(`TauTrack.chiTwelve`, `Dedekind/Twelve.lean`). So

`η(z) = q^{1/24}∏(1 − qⁿ) = Σ_k χ₁₂(6k − 1)·q^{(6k−1)²/24}`:

the Dedekind eta function is the theta series of the lattice `ℤ` (rank one) with the character
modulo 12.

* `twentyFour_mul_pentagonal_add_one`: `24·pentagonal k + 1 = (6k − 1)²`.
* `chiTwelve_six_mul_sub_one`: `χ₁₂(6k − 1) = (−1)ᵏ`.
* `coeff_pentagonalSeries_eq_chiTwelve`: **the coefficient of `q^{k(3k−1)/2}` in `∏(1 − qⁿ)` is
  `χ₁₂(6k − 1)`**; Mathlib's `coeff_pentagonalSeries_eq_zero` gives `0` at every other exponent.

S52, after the batch, 27 Nov 2026 (`docs/batches/S52-progress.md`). The twelve tones are the residues
modulo 12; the four units `1, 5, 7, 11` are where `χ₁₂` is `1, −1, −1, 1`.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.EtaQuotients

/-- `24·(k(3k − 1)/2) + 1 = (6k − 1)²`: a pentagonal exponent is a square, shifted and scaled. -/
theorem twentyFour_mul_pentagonal_add_one (k : ℤ) :
    24 * (pentagonal k : ℤ) + 1 = (6 * k - 1) ^ 2 := by
  linear_combination 12 * two_mul_natCast_pentagonal k

theorem chiTwelve_eleven : chiTwelve ((11 : ℕ) : ZMod 12) = 1 := by
  rw [chiTwelve_of_coprime (by decide), chiFour_of_mod_four_eq_three (by norm_num),
    chiThree_of_mod_three_eq_two (by norm_num)]
  norm_num

theorem chiTwelve_five : chiTwelve ((5 : ℕ) : ZMod 12) = -1 := by
  rw [chiTwelve_of_coprime (by decide), chiFour_of_mod_four_eq_one (by norm_num),
    chiThree_of_mod_three_eq_two (by norm_num)]
  norm_num

/-- **`χ₁₂(6k − 1) = (−1)ᵏ`.** -/
theorem chiTwelve_six_mul_sub_one (k : ℤ) :
    chiTwelve ((6 * k - 1 : ℤ) : ZMod 12) = (Int.negOnePow k : ℂ) := by
  have h12 : (12 : ZMod 12) = 0 := by decide
  rcases Int.even_or_odd k with hk | hk
  · obtain ⟨j, rfl⟩ := hk
    have h : ((6 * (j + j) - 1 : ℤ) : ZMod 12) = ((11 : ℕ) : ZMod 12) := by
      push_cast
      linear_combination ((j : ZMod 12) - 1) * h12
    rw [h, chiTwelve_eleven, Int.negOnePow_even _ ⟨j, rfl⟩]
    simp
  · obtain ⟨j, rfl⟩ := hk
    have h : ((6 * (2 * j + 1) - 1 : ℤ) : ZMod 12) = ((5 : ℕ) : ZMod 12) := by
      push_cast
      linear_combination (j : ZMod 12) * h12
    rw [h, chiTwelve_five, Int.negOnePow_odd _ ⟨j, rfl⟩]
    simp

/-- **The coefficient of `q^{k(3k−1)/2}` in `∏(1 − qⁿ)` is `χ₁₂(6k − 1)`.** -/
theorem coeff_pentagonalSeries_eq_chiTwelve (k : ℤ) :
    (pentagonalSeries ℂ).coeff (pentagonal k) = chiTwelve ((6 * k - 1 : ℤ) : ZMod 12) := by
  rw [coeff_pentagonalSeries_pentagonal, chiTwelve_six_mul_sub_one]

end TauTrack.EtaQuotients
