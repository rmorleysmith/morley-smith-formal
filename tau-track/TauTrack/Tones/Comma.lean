module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Fifths and octaves: the Pythagorean comma

A pure fifth is the frequency ratio `3/2`, an octave is `2`. Stacking fifths never returns to a
stack of octaves, because a power of `3` is never a power of `2`.

* `three_pow_ne_two_pow`: `3^m ≠ 2^n` for `m > 0`.
* `irrational_logb_two_three`: **`log₂ 3` is irrational**.
* `pythagorean_comma`: twelve fifths exceed seven octaves by `3¹²/2¹⁹ = 531441/524288`, which
  lies between `1` and `74/73` (`pythagorean_comma_bounds`).
* `tempered_fifth_pow`, `tempered_fifth_lt`, `pure_fifth_lt`: the fifth `2^{7/12}` of twelve-tone
  equal temperament satisfies `(2^{7/12})¹² = 2⁷` and `2^{7/12} < 3/2 < 2^{7/12}(1 + 1/800)`.
* `mercator_comma_bounds`: fifty-three fifths exceed thirty-one octaves by a factor between `1`
  and `1.0021` (the convergent `31/53` of `log₂(3/2)`, after `7/12`).
* `equal_temperament_fifth_ne`: **no equal temperament contains a pure fifth**:
  `2^{k/N} ≠ 3/2` for all `k` and `N > 0`.

Not proved: that `7/12` and `31/53` are convergents of the continued fraction of `log₂(3/2)`.

Batch S33(c) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

namespace TauTrack.Tones

/-- A power of `3` is not a power of `2`. -/
theorem three_pow_ne_two_pow {m : ℕ} (hm : 0 < m) (n : ℕ) : 3 ^ m ≠ 2 ^ n := by
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : 1 < 3 ^ m := Nat.one_lt_pow hm.ne' (by norm_num)
    rw [h] at h1
    simp at h1
  · have h3 : Odd (3 ^ m) := Odd.pow (by decide)
    have h2 : Even (2 ^ n) := Nat.even_pow.mpr ⟨even_two, hn.ne'⟩
    rw [h] at h3
    exact (Nat.not_even_iff_odd.mpr h3) h2

/-- **`log₂ 3` is irrational.** -/
theorem irrational_logb_two_three : Irrational (Real.logb 2 3) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  have hL : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hn : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hn' : (b.natAbs : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : Real.logb 2 3 = (a.natAbs : ℝ) / (b.natAbs : ℝ) := by
    rw [← abs_of_pos hL, h, abs_div, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs,
      Int.cast_abs]
  have h2 : Real.logb 2 3 * (b.natAbs : ℝ) = (a.natAbs : ℝ) := by
    rw [h1]
    field_simp
  have h3 : (3 : ℝ) ^ b.natAbs = 2 ^ a.natAbs := by
    rw [← Real.rpow_natCast 2, ← h2, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  exact three_pow_ne_two_pow hn a.natAbs (by exact_mod_cast h3)

/-- **The Pythagorean comma**: twelve pure fifths against seven octaves. -/
theorem pythagorean_comma : ((3 : ℚ) / 2) ^ 12 / 2 ^ 7 = 531441 / 524288 := by norm_num

theorem pythagorean_comma_bounds :
    (1 : ℚ) < 531441 / 524288 ∧ (531441 : ℚ) / 524288 < 74 / 73 := by norm_num

/-- Twelve tempered fifths are exactly seven octaves. -/
theorem tempered_fifth_pow : ((2 : ℝ) ^ ((7 : ℝ) / 12)) ^ 12 = 2 ^ 7 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The tempered fifth is flat. -/
theorem tempered_fifth_lt : (2 : ℝ) ^ ((7 : ℝ) / 12) < 3 / 2 := by
  have h : ((2 : ℝ) ^ ((7 : ℝ) / 12)) ^ 12 < (3 / 2) ^ 12 := by
    rw [tempered_fifth_pow]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 12 (by norm_num) h

/-- The tempered fifth is flat by less than one part in `800`. -/
theorem pure_fifth_lt : (3 : ℝ) / 2 < 2 ^ ((7 : ℝ) / 12) * (1 + 1 / 800) := by
  have h : ((3 : ℝ) / 2) ^ 12 < (2 ^ ((7 : ℝ) / 12) * (1 + 1 / 800)) ^ 12 := by
    rw [mul_pow, tempered_fifth_pow]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 12 (by positivity) h

/-- Fifty-three fifths against thirty-one octaves (Mercator's comma). -/
theorem mercator_comma_bounds :
    (1 : ℚ) < (3 / 2) ^ 53 / 2 ^ 31 ∧ ((3 : ℚ) / 2) ^ 53 / 2 ^ 31 < 1 + 21 / 10000 := by
  norm_num

/-- **No equal temperament contains a pure fifth.** -/
theorem equal_temperament_fifth_ne (k : ℕ) {N : ℕ} (hN : 0 < N) :
    (2 : ℝ) ^ ((k : ℝ) / N) ≠ 3 / 2 := by
  intro h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ((2 : ℝ) ^ ((k : ℝ) / N)) ^ N = 2 ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hN',
      Real.rpow_natCast]
  rw [h, div_pow] at h1
  have h2 : (3 : ℝ) ^ N = 2 ^ (k + N) := by
    rw [pow_add, ← h1]
    field_simp
  exact three_pow_ne_two_pow hN (k + N) (by exact_mod_cast h2)

end TauTrack.Tones
