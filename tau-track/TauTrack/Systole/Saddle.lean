module

public import TauTrack.Systole.Maximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# The saddle at `i`: the square torus is neither a maximum nor a minimum of the systole

Two hyperbolic geodesics cross at `i` at right angles, both with unit speed:

* `up s = i eˢ`, the imaginary axis;
* `arc s = (sinh s + i)/cosh s = tanh s + i sech s`, the unit circle (`|arc s| = 1`).

Along them:

* `sys_mkI_eq_min`: `sys (t i) = min t (1/t)` for every `t > 0` (the vectors `1` and `ti` compete);
  `sys_up`: **`sys (up s) = e^{−|s|}`**, largest at `s = 0`;
* `sys_arc`: **`sys (arc s) = cosh s`** while `arc s` stays in the fundamental domain (`2|sinh s| ≤ cosh s`),
  smallest at `s = 0`.

Hence (`not_isLocalMax_sys_I`, `not_isLocalMin_sys_I`) **`i` is neither a local maximum nor a local minimum of the
systole**, although `sys i = 1` is attained by two independent shortest vectors; while `ρ` is a local (indeed
global) maximum (`isLocalMax_sys_rho`).

**The ties** (the shortest vectors, which replace the Hessian at a corner of `sys`):

* `lengthSq_I_eq_one_iff`: at `i`, exactly `±1, ±i`: two pairs;
* `lengthSq_rho_eq_iff`: at `ρ`, exactly `±1, ±ρ, ±(1 + ρ)`: three pairs (`m² − mn + n² = 1`);
* `normSq_eq_one_of_mem_fdo`: at every interior point of the fundamental domain, only `±1`: one pair, so there
  `sys = 1/Im τ` is smooth with nonzero gradient;
* `normSq_eq_one_of_arc`: on the open arc `|τ| = 1`, `|Re τ| < 1/2`: exactly `±1, ±τ`.

S45 stage 3 (`docs/batches/S45-progress.md`).
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex Filter Topology
open scoped MatrixGroups Modular

/-! ### The imaginary axis -/

/-- **On the imaginary axis `sys (t i) = min t (1/t)`**: the vectors `1` (squared length `1/t`) and `t i`
(squared length `t`) compete, and they tie at `t = 1`. -/
theorem sys_mkI_eq_min {t : ℝ} (ht : 0 < t) : sys (mkI t ht) = min t (1 / t) := by
  apply le_antisymm
  · apply le_min
    · calc sys (mkI t ht) ≤ lengthSq (mkI t ht) (0, 1) := sys_le _ (by simp)
        _ = t := by rw [lengthSq, normSq_add_mul]; simp; field_simp
    · calc sys (mkI t ht) ≤ lengthSq (mkI t ht) (1, 0) := sys_le _ (by simp)
        _ = 1 / t := by simp [lengthSq]
  · refine le_sys fun ⟨m, n⟩ hp ↦ ?_
    rw [lengthSq, normSq_add_mul]
    simp only [mkI_re, mkI_im, mul_zero, add_zero]
    by_cases hn : n = 0
    · subst hn
      have hm : m ≠ 0 := by rintro rfl; exact hp rfl
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have := Int.one_le_abs hm
        have h' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast this
        nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
      refine (min_le_right _ _).trans ?_
      simp only [Int.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      exact div_le_div_of_nonneg_right h1 ht.le
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
      refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ ht]
      nlinarith [sq_nonneg (m : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]

/-- The imaginary axis as a unit-speed hyperbolic geodesic: `up s = i eˢ`. -/
noncomputable def up (s : ℝ) : ℍ := mkI (Real.exp s) (Real.exp_pos s)

theorem continuous_up : Continuous up := by
  unfold up mkI
  exact Continuous.upperHalfPlaneMk (by fun_prop) _

theorem up_zero : up 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  simp [up, mkI, UpperHalfPlane.coe_I]

/-- **Along the imaginary axis the systole is `e^{−|s|}`**: largest at `i`. -/
theorem sys_up (s : ℝ) : sys (up s) = Real.exp (-|s|) := by
  rw [up, sys_mkI_eq_min, one_div, ← Real.exp_neg]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, min_eq_right (Real.exp_le_exp.2 (by linarith))]
  · rw [abs_of_nonpos h, neg_neg, min_eq_left (Real.exp_le_exp.2 (by linarith))]

theorem sys_I : sys UpperHalfPlane.I = 1 := by
  rw [sys_eq_inv_im_of_mem_fd I_mem_fd, UpperHalfPlane.I_im]
  norm_num

/-! ### The unit circle -/

/-- The unit circle as a unit-speed hyperbolic geodesic through `i`: `arc s = tanh s + i sech s`. -/
noncomputable def arc (s : ℝ) : ℍ :=
  ⟨⟨Real.sinh s / Real.cosh s, 1 / Real.cosh s⟩, one_div_pos.2 (Real.cosh_pos s)⟩

@[simp] theorem arc_re (s : ℝ) : (arc s).re = Real.sinh s / Real.cosh s := rfl

@[simp] theorem arc_im (s : ℝ) : (arc s).im = 1 / Real.cosh s := rfl

theorem continuous_arc : Continuous arc := by
  have hc : ∀ s, Real.cosh s ≠ 0 := fun s ↦ (Real.cosh_pos s).ne'
  have hf : Continuous fun s : ℝ ↦ (⟨Real.sinh s / Real.cosh s, 1 / Real.cosh s⟩ : ℂ) := by
    have : (fun s : ℝ ↦ (⟨Real.sinh s / Real.cosh s, 1 / Real.cosh s⟩ : ℂ)) =
        fun s ↦ ((Real.sinh s / Real.cosh s : ℝ) : ℂ) + ((1 / Real.cosh s : ℝ) : ℂ) * Complex.I :=
      funext fun s ↦ Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop (disch := exact hc _)
  exact hf.upperHalfPlaneMk _

theorem arc_zero : arc 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [arc, UpperHalfPlane.coe_I]

theorem normSq_arc (s : ℝ) : normSq (arc s : ℂ) = 1 := by
  rw [normSq_apply, coe_re, coe_im, arc_re, arc_im]
  have hc := (Real.cosh_pos s).ne'
  have h := Real.cosh_sq_sub_sinh_sq s
  field_simp
  linarith

theorem arc_mem_fd {s : ℝ} (hs : 2 * |Real.sinh s| ≤ Real.cosh s) : arc s ∈ 𝒟 := by
  refine ⟨(normSq_arc s).ge, ?_⟩
  rw [arc_re, abs_div, abs_of_pos (Real.cosh_pos s), div_le_iff₀ (Real.cosh_pos s)]
  linarith

/-- **Along the unit circle the systole is `cosh s`**, smallest at `i`, while `arc s` stays in `𝒟`. -/
theorem sys_arc {s : ℝ} (hs : 2 * |Real.sinh s| ≤ Real.cosh s) : sys (arc s) = Real.cosh s := by
  rw [sys_eq_inv_im_of_mem_fd (arc_mem_fd hs), arc_im, one_div_one_div]

/-! ### The saddle -/

private theorem false_of_eventually_eq_zero (h : ∀ᶠ s in 𝓝 (0 : ℝ), s = 0) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  have := hball (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  linarith

/-- **`i` is not a local maximum of the systole**: along the unit circle it increases away from `i`. -/
theorem not_isLocalMax_sys_I : ¬ IsLocalMax sys UpperHalfPlane.I := by
  intro h
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), sys (arc s) ≤ sys UpperHalfPlane.I := by
    have ht := continuous_arc.tendsto 0
    rw [arc_zero] at ht
    exact ht.eventually h
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), 2 * |Real.sinh s| < Real.cosh s :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
  refine false_of_eventually_eq_zero ((h1.and h2).mono fun s ⟨hs1, hs2⟩ ↦ ?_)
  rw [sys_arc hs2.le, sys_I] at hs1
  by_contra hne
  exact absurd hs1 (not_le.2 (Real.one_lt_cosh.2 hne))

/-- **`i` is not a local minimum of the systole**: up the imaginary axis it decreases away from `i`. -/
theorem not_isLocalMin_sys_I : ¬ IsLocalMin sys UpperHalfPlane.I := by
  intro h
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), sys UpperHalfPlane.I ≤ sys (up s) := by
    have ht := continuous_up.tendsto 0
    rw [up_zero] at ht
    exact ht.eventually h
  refine false_of_eventually_eq_zero (h1.mono fun s hs ↦ ?_)
  rw [sys_up, sys_I] at hs
  have : -|s| ≥ 0 := by
    by_contra hlt
    exact absurd hs (not_le.2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)))
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg s))

/-- `ρ` is a local maximum (indeed a global one). -/
theorem isLocalMax_sys_rho : IsLocalMax sys ρ :=
  Eventually.of_forall fun τ ↦ by rw [sys_rho]; exact sys_le_two_div_sqrt_three τ

/-! ### The ties -/

/-- **At `i` the shortest vectors are exactly `±1, ±i`.** -/
theorem lengthSq_I_eq_one_iff (m n : ℤ) :
    lengthSq UpperHalfPlane.I (m, n) = 1 ↔ (m, n) = (1, 0) ∨ (m, n) = (-1, 0) ∨ (m, n) = (0, 1) ∨ (m, n) = (0, -1) := by
  have hL : lengthSq UpperHalfPlane.I (m, n) = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    rw [lengthSq, normSq_add_mul, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
    ring
  rw [hL]
  have hZ : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 = 1 ↔ m ^ 2 + n ^ 2 = 1 := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [hZ]
  constructor
  · intro h
    have hm : m ≤ 1 ∧ -1 ≤ m := ⟨by nlinarith [sq_nonneg n], by nlinarith [sq_nonneg n]⟩
    have hn : n ≤ 1 ∧ -1 ≤ n := ⟨by nlinarith [sq_nonneg m], by nlinarith [sq_nonneg m]⟩
    obtain ⟨hm1, hm2⟩ := hm
    obtain ⟨hn1, hn2⟩ := hn
    interval_cases m <;> interval_cases n <;> simp_all
  · rintro (h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num

/-- `lengthSq ρ (m, n) = (2/√3)(m² − mn + n²)`. -/
theorem lengthSq_rho (m n : ℤ) :
    lengthSq ρ (m, n) = 2 / √3 * ((m : ℝ) ^ 2 - m * n + (n : ℝ) ^ 2) := by
  rw [lengthSq, normSq_add_mul, rho_re, rho_im]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : √3 ≠ 0 := by positivity
  field_simp
  linear_combination (n : ℝ) ^ 2 * h3

/-- **At `ρ` the shortest vectors are exactly `±1, ±ρ, ±(1 + ρ)`** (`m² − mn + n² = 1`). -/
theorem lengthSq_rho_eq_iff (m n : ℤ) :
    lengthSq ρ (m, n) = 2 / √3 ↔
      (m, n) = (1, 0) ∨ (m, n) = (-1, 0) ∨ (m, n) = (0, 1) ∨ (m, n) = (0, -1) ∨
        (m, n) = (1, 1) ∨ (m, n) = (-1, -1) := by
  rw [lengthSq_rho]
  have hs : (0 : ℝ) < 2 / √3 := by positivity
  have hZ : 2 / √3 * ((m : ℝ) ^ 2 - m * n + (n : ℝ) ^ 2) = 2 / √3 ↔ m ^ 2 - m * n + n ^ 2 = 1 := by
    rw [mul_eq_left₀ hs.ne']
    constructor <;> intro h <;> exact_mod_cast h
  rw [hZ]
  constructor
  · intro h
    have hn1 : n ≤ 1 := by nlinarith [sq_nonneg (2 * m - n)]
    have hn2 : -1 ≤ n := by nlinarith [sq_nonneg (2 * m - n)]
    have hm1 : m ≤ 1 := by nlinarith [sq_nonneg (2 * n - m)]
    have hm2 : -1 ≤ m := by nlinarith [sq_nonneg (2 * n - m)]
    interval_cases m <;> interval_cases n <;> simp_all
  · rintro (h | h | h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      norm_num

/-- **In the interior of the fundamental domain the only shortest vectors are `±1`**: a single pair, so near such
a point `sys = 1/Im τ` is smooth, with nonzero gradient. -/
theorem normSq_eq_one_of_mem_fdo {τ : ℍ} (hτ : τ ∈ 𝒟ᵒ) {m n : ℤ}
    (h : normSq ((m : ℂ) + (n : ℂ) * τ) = 1) : n = 0 ∧ (m = 1 ∨ m = -1) := by
  rw [normSq_add_mul] at h
  have h1 : 1 < τ.re ^ 2 + τ.im ^ 2 := by
    have := hτ.1
    simp only [normSq_apply, coe_re, coe_im] at this
    nlinarith
  have hx := abs_lt.mp (show |τ.re| < 1 / 2 from by
    have := abs_two_mul_re_lt_one_of_mem_fdo hτ
    rw [abs_mul, abs_two] at this
    linarith)
  have h3 : -|(m : ℝ) * n| ≤ 2 * ((m : ℝ) * n) * τ.re := by
    rcases le_total 0 ((m : ℝ) * n) with h' | h'
    · rw [abs_of_nonneg h']
      nlinarith [mul_nonneg h' (by linarith : (0 : ℝ) ≤ τ.re + 1 / 2)]
    · rw [abs_of_nonpos h']
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h' (by linarith : τ.re - 1 / 2 ≤ 0)]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h
    have : m ^ 2 = 1 := by exact_mod_cast h
    refine ⟨rfl, ?_⟩
    have hm : (m - 1) * (m + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hm with h' | h'
    · left; linarith
    · right; linarith
  · exfalso
    have hint : (1 : ℝ) ≤ (m : ℝ) ^ 2 - |(m : ℝ) * n| + (n : ℝ) ^ 2 := by
      have := one_le_sq_sub_abs_mul_add_sq (p := (m, n)) (by simp [hn])
      exact_mod_cast this
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h4 : 0 < (n : ℝ) ^ 2 * (τ.re ^ 2 + τ.im ^ 2 - 1) := mul_pos hn2 (by linarith)
    nlinarith [h3, h4, hint]

/-- **On the open arc** (`|τ| = 1`, `|Re τ| < 1/2`) **the shortest vectors are exactly `±1` and `±τ`.** -/
theorem normSq_eq_one_of_arc {τ : ℍ} (hτ1 : normSq (τ : ℂ) = 1) (hτ2 : |τ.re| < 1 / 2) {m n : ℤ}
    (h : normSq ((m : ℂ) + (n : ℂ) * τ) = 1) :
    (n = 0 ∧ (m = 1 ∨ m = -1)) ∨ (m = 0 ∧ (n = 1 ∨ n = -1)) := by
  rw [normSq_add_mul] at h
  have h1 : τ.re ^ 2 + τ.im ^ 2 = 1 := by
    simp only [normSq_apply, coe_re, coe_im] at hτ1
    nlinarith
  have hx := abs_lt.mp hτ2
  have hsq : ∀ k : ℤ, (k : ℝ) ^ 2 = 1 → k = 1 ∨ k = -1 := by
    intro k hk
    have : k ^ 2 = 1 := by exact_mod_cast hk
    have hk' : (k - 1) * (k + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hk' with h' | h'
    · left; linarith
    · right; linarith
  by_cases hn : n = 0
  · subst hn
    left
    refine ⟨rfl, hsq m ?_⟩
    simpa using h
  · by_cases hm : m = 0
    · subst hm
      right
      refine ⟨rfl, hsq n ?_⟩
      simp only [Int.cast_zero, zero_add] at h
      nlinarith [h1]
    · exfalso
      have hmn : (m : ℝ) * n ≠ 0 := by exact_mod_cast mul_ne_zero hm hn
      have h3 : -|(m : ℝ) * n| < 2 * ((m : ℝ) * n) * τ.re := by
        rcases lt_or_gt_of_ne hmn with h' | h'
        · rw [abs_of_neg h']
          nlinarith [mul_pos_of_neg_of_neg h' (by linarith : τ.re - 1 / 2 < 0)]
        · rw [abs_of_pos h']
          nlinarith [mul_pos h' (by linarith : (0 : ℝ) < τ.re + 1 / 2)]
      have hint : (1 : ℝ) ≤ (m : ℝ) ^ 2 - |(m : ℝ) * n| + (n : ℝ) ^ 2 := by
        have := one_le_sq_sub_abs_mul_add_sq (p := (m, n)) (by simp [hn])
        exact_mod_cast this
      nlinarith [h3, hint, h1]

end TauTrack.Systole
