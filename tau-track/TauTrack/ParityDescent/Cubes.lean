module

public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Cubes: the congruence modulo 9, the cube 1728, and the two sums at 1729

A lead of 27 Nov 2026 ("Squares, cubes and 1728", `docs/batches/S52-progress.md`, Leads). Step 1
excluded a class by reading two quadratic forms modulo 4. For cubes the modulus is 9.

* `cube_zmod_nine`: a cube modulo 9 is `0`, `1` or `−1`.
* `sum_two_cubes_zmod_nine`, `sum_three_cubes_zmod_nine`: a sum of two cubes is never `3, 4, 5, 6`
  modulo 9; a sum of three cubes is never `4` or `5` modulo 9.
* `int_sum_two_cubes_emod_nine`, `int_sum_three_cubes_emod_nine`: the same for integers.
* `thirteen_eq_sum_two_rat_cubes`, `thirteen_ne_sum_two_int_cubes`: **the congruence stops
  integers, not fractions**: `13 = (7/3)³ + (2/3)³`, and `13 ≡ 4 (mod 9)`.
* `rat_sum_two_cubes_ne_cube`, `rat_sum_two_cubes_ne_1728`: a cube, and `1728 = 12³` in
  particular, is not a sum of two non-zero rational cubes. This is Euler's case of Fermat's
  theorem, proved in Mathlib (`fermatLastTheoremThree`); here it is restated over `ℚ`.
* `taxicab_1729`, `sum_two_cubes_eq_1729`, `sum_two_cubes_unique_of_lt_1729`: `1729 = 12³ + 1³ =
  10³ + 9³`, these are its only two representations, and every smaller number has at most one.

The parity method itself on a curve of `j = 0` is in `ParityDescent/ParityCube.lean`.
S52 queue row 6 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

namespace TauTrack.ParityDescent

/-! ### Cubes modulo 9 -/

/-- A cube modulo 9 is `0`, `1` or `−1`. -/
theorem cube_zmod_nine : ∀ x : ZMod 9, x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = -1 := by decide

/-- A sum of two cubes is never `3`, `4`, `5` or `6` modulo 9. -/
theorem sum_two_cubes_zmod_nine : ∀ x y : ZMod 9,
    x ^ 3 + y ^ 3 ≠ 3 ∧ x ^ 3 + y ^ 3 ≠ 4 ∧ x ^ 3 + y ^ 3 ≠ 5 ∧ x ^ 3 + y ^ 3 ≠ 6 := by
  decide

/-- A sum of three cubes is never `4` or `5` modulo 9. -/
theorem sum_three_cubes_zmod_nine : ∀ x y z : ZMod 9,
    x ^ 3 + y ^ 3 + z ^ 3 ≠ 4 ∧ x ^ 3 + y ^ 3 + z ^ 3 ≠ 5 := by
  decide +kernel

/-- An integer with residue `r` modulo 9 has image `r` in `ZMod 9`. -/
private theorem intCast_eq_of_emod {n r : ℤ} (h : n % 9 = r) : (n : ZMod 9) = (r : ZMod 9) := by
  have hd : ((9 : ℕ) : ℤ) ∣ n - r := ⟨n / 9, by push_cast; omega⟩
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - r) 9).mpr hd
  push_cast at h0
  exact sub_eq_zero.mp h0

/-- **Two integer cubes.** `x³ + y³` is never `3, 4, 5, 6` modulo 9. -/
theorem int_sum_two_cubes_emod_nine (x y : ℤ) :
    (x ^ 3 + y ^ 3) % 9 ≠ 3 ∧ (x ^ 3 + y ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3) % 9 ≠ 5 ∧
      (x ^ 3 + y ^ 3) % 9 ≠ 6 := by
  obtain ⟨h3, h4, h5, h6⟩ := sum_two_cubes_zmod_nine x y
  refine ⟨fun h ↦ h3 ?_, fun h ↦ h4 ?_, fun h ↦ h5 ?_, fun h ↦ h6 ?_⟩ <;>
  · have e := intCast_eq_of_emod h
    push_cast at e
    exact e

/-- **Three integer cubes.** `x³ + y³ + z³` is never `4` or `5` modulo 9. -/
theorem int_sum_three_cubes_emod_nine (x y z : ℤ) :
    (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 4 ∧ (x ^ 3 + y ^ 3 + z ^ 3) % 9 ≠ 5 := by
  obtain ⟨h4, h5⟩ := sum_three_cubes_zmod_nine x y z
  refine ⟨fun h ↦ h4 ?_, fun h ↦ h5 ?_⟩ <;>
  · have e := intCast_eq_of_emod h
    push_cast at e
    exact e

/-! ### The congruence stops integers, not fractions -/

/-- `13 = (7/3)³ + (2/3)³`. -/
theorem thirteen_eq_sum_two_rat_cubes : (13 : ℚ) = (7 / 3) ^ 3 + (2 / 3) ^ 3 := by norm_num

/-- `13 ≡ 4 (mod 9)` is not a sum of two integer cubes. -/
theorem thirteen_ne_sum_two_int_cubes (x y : ℤ) : x ^ 3 + y ^ 3 ≠ 13 := fun h ↦
  (int_sum_two_cubes_emod_nine x y).2.1 (by rw [h]; rfl)

/-- `13` is not a sum of three integer cubes either. -/
theorem thirteen_ne_sum_three_int_cubes (x y z : ℤ) : x ^ 3 + y ^ 3 + z ^ 3 ≠ 13 := fun h ↦
  (int_sum_three_cubes_emod_nine x y z).1 (by rw [h]; rfl)

/-! ### A cube is not a sum of two rational cubes -/

/-- **A cube is not a sum of two non-zero rational cubes.** Mathlib's `fermatLastTheoremThree`,
over `ℚ`. In the language of the point ladder: the curve `x³ + y³ = 1` has no rational point
besides `(1, 0)` and `(0, 1)`. -/
theorem rat_sum_two_cubes_ne_cube {x y z : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 :=
  fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree x y z hx hy hz

/-- **`1728 = 12³` is not a sum of two non-zero rational cubes.** -/
theorem rat_sum_two_cubes_ne_1728 {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) : x ^ 3 + y ^ 3 ≠ 1728 := by
  have h := rat_sum_two_cubes_ne_cube hx hy (z := 12) (by norm_num)
  norm_num at h
  exact h

/-! ### 1729 -/

/-- `1729 = 12³ + 1³ = 10³ + 9³`. -/
theorem taxicab_1729 : (1729 : ℕ) = 1 ^ 3 + 12 ^ 3 ∧ (1729 : ℕ) = 9 ^ 3 + 10 ^ 3 := by
  constructor <;> norm_num

/-- **The two representations of 1729 are the only ones.** -/
theorem sum_two_cubes_eq_1729 {a b : ℕ} (hab : a ≤ b) (h : a ^ 3 + b ^ 3 = 1729) :
    (a = 1 ∧ b = 12) ∨ (a = 9 ∧ b = 10) := by
  have hb : b < 13 := by
    by_contra hb
    have h13 : 13 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (not_lt.mp hb) 3
    omega
  have ha : a < 13 := lt_of_le_of_lt hab hb
  have key : ∀ a b : Fin 13, (a : ℕ) ≤ b → (a : ℕ) ^ 3 + (b : ℕ) ^ 3 = 1729 →
      ((a : ℕ) = 1 ∧ (b : ℕ) = 12) ∨ ((a : ℕ) = 9 ∧ (b : ℕ) = 10) := by decide +kernel
  exact key ⟨a, ha⟩ ⟨b, hb⟩ hab h

/-- **Below 1729 a sum of two cubes has one representation.** With `0` allowed as a cube, so the
statement covers the cubes themselves: no cube below 1729 is a sum of two positive cubes. -/
theorem sum_two_cubes_unique_of_lt_1729 {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) (hlt : a ^ 3 + b ^ 3 < 1729) : a = c ∧ b = d := by
  have bound : ∀ {u v : ℕ}, u ≤ v → u ^ 3 + v ^ 3 < 1729 → u < 13 ∧ v < 13 := by
    intro u v huv hlt
    have hv : v < 13 := by
      by_contra hv
      have h13 : 13 ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left (not_lt.mp hv) 3
      omega
    exact ⟨lt_of_le_of_lt huv hv, hv⟩
  obtain ⟨ha, hb⟩ := bound hab hlt
  obtain ⟨hc, hd⟩ := bound hcd (h ▸ hlt)
  have key : ∀ a b c d : Fin 13, (a : ℕ) ≤ b → (c : ℕ) ≤ d →
      (a : ℕ) ^ 3 + (b : ℕ) ^ 3 = (c : ℕ) ^ 3 + (d : ℕ) ^ 3 → (a : ℕ) ^ 3 + (b : ℕ) ^ 3 < 1729 →
      (a : ℕ) = c ∧ (b : ℕ) = d := by
    decide +kernel
  exact key ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hab hcd h hlt

end TauTrack.ParityDescent
