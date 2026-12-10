module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Tactic

/-!
# The covering of `ε = ∛2 − 1` has no point over a field with a 2-adic valuation

In the 2-descent of `27a3` (model `y² = x³ + 1/4`, étale algebra `ℚ(θ)`, `θ³ = −1/4`), the unit
`ε = −1 − 2θ = ∛2 − 1` survives the norm. It is excluded at 2: `x − θ = ε·w²` with
`w = a + bθ + cθ²` forces (comparing coefficients, `ParityDescent/Descent27Local.lean`)

`Q₂ := c² − 2b² − 4ac − 8ab = 0` and `Q₁ := 4a² − 2ac − 2bc − b² = 2`,

and the same with `Q₁ = 0` for `ε = w²`. This file proves that neither system has a solution over
any field `F` with a valuation `v : F → ℤᵐ⁰` such that `v 2 = exp (−1)` (for instance `ℚ₂`, or the
completion of `ℚ` at 2).

The argument, with `π = exp (−1)` and `M = max (v a, v b, v c) ≠ 0`: from `Q₂ = 0`, written once as
`c² = 2b² + 4ac + 8ab` and once as `2b² = c² − 4ac − 8ab`, the ultrametric inequality gives in turn
`v c ≤ πM`, `v b ≤ πM` (so `v a = M`), `v c ≤ π²M`, `v b ≤ π²M`; the value group is `ℤ`, so a strict
inequality loses a whole power of `π`. Then in `Q₁` the term `4a²` dominates, `v Q₁ = π²·M²`, an
even power of `π`, while `v 2 = π` is odd (`valuation_Q1_eq`).

* `valuation_Q1_eq`: `v Q₁ = exp (−2) · (v a)²` and `v a ≠ 0`.
* **`not_Q2_and_Q1_eq_two`**, **`not_Q2_and_Q1_eq_zero`**.

S56, the 2-descent of 27a3 (`docs/batches/S56-progress.md`); checked by `scripts/numerics/s56_descent27.py`.
-/

@[expose] public section

open WithZero

namespace TauTrack.ParityDescent.Descent27

local notation "π" => (exp (-1 : ℤ) : ℤᵐ⁰)

theorem pi_mul_lt {M : ℤᵐ⁰} (hM : M ≠ 0) : π * M < M := by
  rw [← exp_log hM, ← exp_add, exp_lt_exp]
  omega

theorem le_pi_mul_of_lt {x y : ℤᵐ⁰} (h : x < y) : x ≤ π * y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [← exp_log hx, ← exp_log hy, exp_lt_exp] at h
  rw [← exp_log hx, ← exp_log hy, ← exp_add, exp_le_exp]
  omega

theorem lt_of_sq_lt_sq {x y : ℤᵐ⁰} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact absurd h (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))

theorem le_of_pi_mul_le {x y : ℤᵐ⁰} (h : π * x ≤ π * y) : x ≤ y := by
  have h' := mul_le_mul' (le_refl (exp (1 : ℤ))) h
  rwa [← mul_assoc, ← mul_assoc, ← exp_add, show (1 : ℤ) + -1 = 0 by norm_num, exp_zero, one_mul,
    one_mul] at h'

theorem pi_le_one : π ≤ 1 := by
  rw [← exp_zero, exp_le_exp]
  norm_num

/-- `πᵏ·X ≤ πʲ·X` for `j ≤ k`. -/
theorem pi_pow_mul_le {j k : ℕ} (hjk : j ≤ k) (X : ℤᵐ⁰) : π ^ k * X ≤ π ^ j * X :=
  mul_le_mul' (pow_le_pow_right_of_le_one' pi_le_one hjk) le_rfl

/-- Monotonicity steps in `ℤᵐ⁰`. -/
macro "mring" : tactic =>
  `(tactic| (simp only [sq, pow_succ, pow_zero, one_mul, mul_one, mul_pow]; try ac_rfl))

macro "mono" : tactic => `(tactic| (gcongr <;> first | assumption | exact zero_le))

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

theorem valuation_Q1_eq (hv2 : v 2 = π) {a b c : F}
    (hQ2 : c ^ 2 = 2 * b ^ 2 + 4 * a * c + 8 * a * b) (h0 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    v (4 * a ^ 2 - 2 * a * c - 2 * b * c - b ^ 2) = π ^ 2 * v a ^ 2 ∧ v a ≠ 0 := by
  have hv4 : v 4 = π ^ 2 := by rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, hv2]
  have hv8 : v 8 = π ^ 3 := by rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow, hv2]
  set M := max (v a) (max (v b) (v c)) with hMdef
  have ha : v a ≤ M := le_max_left _ _
  have hb : v b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hc : v c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : M ≠ 0 := by
    rcases h0 with h | h | h
    · exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr h)) ha)
    · exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr h)) hb)
    · exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr h)) hc)
  have hQ2' : 2 * b ^ 2 = c ^ 2 - 4 * a * c - 8 * a * b := by linear_combination -hQ2
  have e2 : ∀ y : F, v (2 * y ^ 2) = π * v y ^ 2 := fun y ↦ by rw [map_mul, map_pow, hv2]
  have e4 : ∀ y z : F, v (4 * y * z) = π ^ 2 * (v y * v z) := fun y z ↦ by
    rw [map_mul, map_mul, hv4, mul_assoc]
  have e8 : ∀ y z : F, v (8 * y * z) = π ^ 3 * (v y * v z) := fun y z ↦ by
    rw [map_mul, map_mul, hv8, mul_assoc]
  -- Q₂ as two inequalities
  have up_c : ∀ B : ℤᵐ⁰, π * v b ^ 2 ≤ B → π ^ 2 * (v a * v c) ≤ B → π ^ 3 * (v a * v b) ≤ B →
      v c ^ 2 ≤ B := fun B h1 h2 h3 ↦ by
    rw [← map_pow, hQ2]
    exact v.map_add_le (v.map_add_le (by rwa [e2]) (by rwa [e4])) (by rwa [e8])
  have up_b : ∀ B : ℤᵐ⁰, v c ^ 2 ≤ B → π ^ 2 * (v a * v c) ≤ B → π ^ 3 * (v a * v b) ≤ B →
      π * v b ^ 2 ≤ B := fun B h1 h2 h3 ↦ by
    rw [← e2, hQ2']
    exact v.map_sub_le (v.map_sub_le (by rwa [map_pow]) (by rwa [e4])) (by rwa [e8])
  have hMM : M * M = M ^ 2 := (sq M).symm
  -- step 1
  have s1 : v c ≤ π * M := by
    have h : v c ^ 2 ≤ π * M ^ 2 := by
      refine up_c _ (by mono) ?_ ?_
      · calc π ^ 2 * (v a * v c) ≤ π ^ 2 * (M * M) := by mono
          _ ≤ π ^ 1 * (M * M) := pi_pow_mul_le (by norm_num) _
          _ = π * M ^ 2 := by rw [pow_one, hMM]
      · calc π ^ 3 * (v a * v b) ≤ π ^ 3 * (M * M) := by mono
          _ ≤ π ^ 1 * (M * M) := pi_pow_mul_le (by norm_num) _
          _ = π * M ^ 2 := by rw [pow_one, hMM]
    exact le_pi_mul_of_lt (lt_of_sq_lt_sq (lt_of_le_of_lt h (pi_mul_lt (pow_ne_zero 2 hM))))
  -- step 2
  have s2 : v b ≤ π * M := by
    have h : π * v b ^ 2 ≤ π * (π * M ^ 2) := by
      refine up_b _ ?_ ?_ ?_
      · calc v c ^ 2 ≤ (π * M) ^ 2 := by mono
          _ = π ^ 2 * M ^ 2 := by mring
          _ ≤ π * (π * M ^ 2) := by rw [← mul_assoc, ← sq]
      · calc π ^ 2 * (v a * v c) ≤ π ^ 2 * (M * M) := by mono
          _ = π * (π * M ^ 2) := by mring
      · calc π ^ 3 * (v a * v b) ≤ π ^ 3 * (M * M) := by mono
          _ ≤ π ^ 2 * (M * M) := pi_pow_mul_le (by norm_num) _
          _ = π * (π * M ^ 2) := by mring
    have h' := le_of_pi_mul_le h
    exact le_pi_mul_of_lt (lt_of_sq_lt_sq (lt_of_le_of_lt h' (pi_mul_lt (pow_ne_zero 2 hM))))
  have hlt : π * M < M := pi_mul_lt hM
  have haM : v a = M := by
    rcases le_total (v a) (max (v b) (v c)) with h | h
    · exfalso
      have hM' : M = max (v b) (v c) := max_eq_right h
      have : max (v b) (v c) ≤ π * M := max_le s2 s1
      rw [← hM'] at this
      exact absurd hlt (not_lt.mpr this)
    · exact (max_eq_left h).symm
  have hπM : π * M ≠ 0 := mul_ne_zero exp_ne_zero hM
  -- step 3
  have s3 : v c ≤ π * (π * M) := by
    have h : v c ^ 2 ≤ π * (π * M) ^ 2 := by
      refine up_c _ ?_ ?_ ?_
      · mono
      · calc π ^ 2 * (v a * v c) ≤ π ^ 2 * (M * (π * M)) := by mono
          _ = π * (π * M) ^ 2 := by mring
      · calc π ^ 3 * (v a * v b) ≤ π ^ 3 * (M * (π * M)) := by mono
          _ = π ^ 4 * M ^ 2 := by mring
          _ ≤ π ^ 3 * M ^ 2 := pi_pow_mul_le (by norm_num) _
          _ = π * (π * M) ^ 2 := by mring
    exact le_pi_mul_of_lt (lt_of_sq_lt_sq (lt_of_le_of_lt h (pi_mul_lt (pow_ne_zero 2 hπM))))
  -- step 4
  have s4 : v b ≤ π * (π * M) := by
    have h : π * v b ^ 2 ≤ π * (π * (π * M) ^ 2) := by
      refine up_b _ ?_ ?_ ?_
      · calc v c ^ 2 ≤ (π * (π * M)) ^ 2 := by mono
          _ = π * (π * (π * M) ^ 2) := by mring
      · calc π ^ 2 * (v a * v c) ≤ π ^ 2 * (M * (π * (π * M))) := by mono
          _ = π * (π * (π * M) ^ 2) := by mring
      · calc π ^ 3 * (v a * v b) ≤ π ^ 3 * (M * (π * M)) := by mono
          _ = π * (π * (π * M) ^ 2) := by mring
    have h' := le_of_pi_mul_le h
    exact le_pi_mul_of_lt (lt_of_sq_lt_sq (lt_of_le_of_lt h' (pi_mul_lt (pow_ne_zero 2 hπM))))
  -- step 5
  have hmain : v (4 * a ^ 2) = π ^ 2 * M ^ 2 := by rw [map_mul, hv4, map_pow, haM]
  have hrest : v (2 * a * c + 2 * b * c + b ^ 2) < v (4 * a ^ 2) := by
    rw [hmain]
    have hB : v (2 * a * c + 2 * b * c + b ^ 2) ≤ π * (π ^ 2 * M ^ 2) := by
      refine v.map_add_le (v.map_add_le ?_ ?_) ?_
      · rw [map_mul, map_mul, hv2]
        calc π * v a * v c ≤ π * M * (π * (π * M)) := by mono
          _ = π * (π ^ 2 * M ^ 2) := by mring
      · rw [map_mul, map_mul, hv2]
        calc π * v b * v c ≤ π * (π * (π * M)) * (π * (π * M)) := by mono
          _ = π ^ 2 * (π * (π ^ 2 * M ^ 2)) := by mring
          _ ≤ π ^ 0 * (π * (π ^ 2 * M ^ 2)) := pi_pow_mul_le (by norm_num) _
          _ = π * (π ^ 2 * M ^ 2) := by mring
      · rw [map_pow]
        calc v b ^ 2 ≤ (π * (π * M)) ^ 2 := by mono
          _ = π ^ 1 * (π * (π ^ 2 * M ^ 2)) := by mring
          _ ≤ π ^ 0 * (π * (π ^ 2 * M ^ 2)) := pi_pow_mul_le (by norm_num) _
          _ = π * (π ^ 2 * M ^ 2) := by mring
    exact lt_of_le_of_lt hB (pi_mul_lt (mul_ne_zero (pow_ne_zero 2 exp_ne_zero) (pow_ne_zero 2 hM)))
  refine ⟨?_, by rw [haM]; exact hM⟩
  have hsplit : 4 * a ^ 2 - 2 * a * c - 2 * b * c - b ^ 2 =
      4 * a ^ 2 - (2 * a * c + 2 * b * c + b ^ 2) := by ring
  rw [hsplit, v.map_sub_eq_of_lt_left hrest, hmain, haM]

/-- `ε·w² = x − θ` has no solution: `Q₂ = 0` and `Q₁ = 2` are incompatible. -/
theorem not_Q2_and_Q1_eq_two (hv2 : v 2 = π) {a b c : F}
    (hQ2 : c ^ 2 = 2 * b ^ 2 + 4 * a * c + 8 * a * b)
    (hQ1 : 4 * a ^ 2 - 2 * a * c - 2 * b * c - b ^ 2 = 2) : False := by
  have h0 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have h2 := congrArg v hQ1
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      map_zero, hv2] at h2
    exact exp_ne_zero h2.symm
  obtain ⟨h1, ha⟩ := valuation_Q1_eq v hv2 hQ2 h0
  rw [hQ1, hv2, ← exp_log ha, ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  omega

/-- `ε·w² = 1` has no solution with `w ≠ 0`: `Q₂ = 0` and `Q₁ = 0` are incompatible. -/
theorem not_Q2_and_Q1_eq_zero (hv2 : v 2 = π) {a b c : F} (h0 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hQ2 : c ^ 2 = 2 * b ^ 2 + 4 * a * c + 8 * a * b)
    (hQ1 : 4 * a ^ 2 - 2 * a * c - 2 * b * c - b ^ 2 = 0) : False := by
  obtain ⟨h1, ha⟩ := valuation_Q1_eq v hv2 hQ2 h0
  rw [hQ1, map_zero] at h1
  exact (mul_ne_zero (pow_ne_zero 2 exp_ne_zero) (pow_ne_zero 2 ha)) h1.symm

end TauTrack.ParityDescent.Descent27
