module

public import TauTrack.Zeros.RealEisenstein
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic

/-!
# The theta function of the real-analytic Eisenstein series

For `z = x + i y` in the upper half-plane, `Q_z(c, d) = |c z + d|² / y` is a positive definite
binary quadratic form of determinant `1` (`epsteinForm`), and the term of the Eisenstein series
is `Q_z(c, d)^{−s}` (`epsteinTerm_eq_rpow`). Its theta function is

  `Θ_z(t) = ∑_{(c, d) ∈ ℤ²} exp(−π t Q_z(c, d))`,   `t > 0`   (`epsteinTheta`).

* `summable_epsteinTheta_term`: the series converges for `t > 0`.
* `hasSum_epsteinTheta_sub_one`: `Θ_z(t) − 1` is the sum over `(c, d) ≠ (0, 0)`.
* `epsteinTheta_sub_one_le`: `Θ_z(t) − 1 ≤ e^{−π m (t − 1)} (Θ_z(1) − 1)` for `t ≥ 1`, where
  `m > 0` is a lower bound for `Q_z` on nonzero vectors: exponential decay at infinity.
* `continuousOn_epsteinTheta`: `Θ_z` is continuous on `t > 0`.
* `epsteinTheta_inv`: **the inversion `Θ_z(1/t) = t Θ_z(t)`**.

The inversion is Poisson summation in two variables, done one variable at a time with Mathlib's
formula for `∑_n exp(−π a n² + 2π b n)` (`Complex.tsum_exp_neg_quadratic`): first in `d` for fixed
`c`, which produces the kernel `exp(−π t y c² − π (y/t) n² − 2π i x c n)` (`thetaKernel`), symmetric
in the roles of `c` and `n`; then the two sums are exchanged; then Poisson summation in `c` for
fixed `n`.

Batch S27(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries
open scoped Real

namespace TauTrack

/-! ## The quadratic form `Q_z` -/

/-- The quadratic form `Q_z(c, d) = |c z + d|² / y`. -/
noncomputable def epsteinForm (z : ℍ) (x : Fin 2 → ℤ) : ℝ :=
  ‖(x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ)‖ ^ 2 / z.im

theorem epsteinForm_eq (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinForm z x = ((x 0 : ℝ) * z.re + x 1) ^ 2 / z.im + (x 0 : ℝ) ^ 2 * z.im := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  unfold epsteinForm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

theorem epsteinForm_nonneg (z : ℍ) (x : Fin 2 → ℤ) : 0 ≤ epsteinForm z x :=
  div_nonneg (sq_nonneg _) z.im_pos.le

@[simp]
theorem epsteinForm_zero (z : ℍ) : epsteinForm z 0 = 0 := by simp [epsteinForm]

/-- `Q_z ≥ r(z)²/y` on nonzero vectors. -/
theorem le_epsteinForm (z : ℍ) {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    r z ^ 2 / z.im ≤ epsteinForm z x := by
  have h1 : r z * ‖x‖ ≤ ‖(x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ)‖ := r_mul_max_le z hx
  have h2 : (1 : ℝ) ≤ ‖x‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h3 : (1 : ℝ) ≤ ‖x i‖ := by
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hi
    exact h3.trans (norm_le_pi_norm x i)
  have h4 : r z ≤ ‖(x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ)‖ :=
    le_trans (by nlinarith [r_pos z]) h1
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (r_pos z).le h4 2) z.im_pos.le

theorem epsteinForm_pos (z : ℍ) {x : Fin 2 → ℤ} (hx : x ≠ 0) : 0 < epsteinForm z x :=
  lt_of_lt_of_le (div_pos (pow_pos (r_pos z) 2) z.im_pos) (le_epsteinForm z hx)

/-- The term of the Eisenstein series is `Q_z(c, d)^{−s}`. -/
theorem epsteinTerm_eq_rpow (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinTerm s z x = epsteinForm z x ^ (-s) := by
  have e : ((2 : ℕ) : ℝ) * -s = -(2 * s) := by push_cast; ring
  unfold epsteinTerm epsteinForm
  rw [Real.div_rpow (sq_nonneg _) z.im_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), Real.rpow_neg z.im_pos.le, div_inv_eq_mul, mul_comm, e]

theorem epsteinForm_eq_epsteinTerm (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinForm z x = epsteinTerm (-1) z x := by
  rw [epsteinTerm_eq_rpow, neg_neg, Real.rpow_one]

/-- `Q_{γ z}(c, d) = Q_z((c, d) γ)`. -/
theorem epsteinForm_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinForm (γ • z) x = epsteinForm z (Matrix.vecMul x γ.1) := by
  rw [epsteinForm_eq_epsteinTerm, epsteinForm_eq_epsteinTerm, epsteinTerm_smul]

/-! ## The theta function -/

/-- **The theta function** `Θ_z(t) = ∑_{(c, d)} exp(−π t |c z + d|² / y)`. -/
noncomputable def epsteinTheta (z : ℍ) (t : ℝ) : ℝ :=
  ∑' x : Fin 2 → ℤ, Real.exp (-π * epsteinForm z x * t)

theorem exp_neg_le_two_div_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 2 / u ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hu.le
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
  nlinarith

theorem epsteinTheta_term_le (z : ℍ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℤ) :
    Real.exp (-π * epsteinForm z x * t) ≤
      (if x = 0 then 1 else 0) + 2 / (π * t) ^ 2 * epsteinTerm 2 z x := by
  by_cases hx : x = 0
  · have h : 0 ≤ 2 / (π * t) ^ 2 * epsteinTerm 2 z 0 :=
      mul_nonneg (by positivity) (epsteinTerm_nonneg 2 z 0)
    simp only [hx, epsteinForm_zero, mul_zero, zero_mul, Real.exp_zero, ↓reduceIte]
    linarith
  · have hq := epsteinForm_pos z hx
    have h := exp_neg_le_two_div_sq (u := π * epsteinForm z x * t) (by positivity)
    have e : -π * epsteinForm z x * t = -(π * epsteinForm z x * t) := by ring
    rw [epsteinTerm_eq_rpow, Real.rpow_neg hq.le, Real.rpow_two, e]
    simp only [hx, ↓reduceIte, zero_add]
    refine h.trans (le_of_eq ?_)
    field_simp

/-- **The theta series converges for `t > 0`.** -/
theorem summable_epsteinTheta_term (z : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun x : Fin 2 → ℤ => Real.exp (-π * epsteinForm z x * t) := by
  have h1 : Summable fun x : Fin 2 → ℤ => (if x = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 1).summable
  exact Summable.of_nonneg_of_le (fun x => (Real.exp_pos _).le) (epsteinTheta_term_le z ht)
    (h1.add ((summable_epsteinTerm (by norm_num) z).mul_left _))

theorem hasSum_epsteinTheta (z : ℍ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : Fin 2 → ℤ => Real.exp (-π * epsteinForm z x * t)) (epsteinTheta z t) :=
  (summable_epsteinTheta_term z ht).hasSum

/-- `Θ_z(t) − 1` is the sum over the nonzero vectors. -/
theorem hasSum_epsteinTheta_sub_one (z : ℍ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : Fin 2 → ℤ =>
      (if x = 0 then 0 else 1) * Real.exp (-π * epsteinForm z x * t)) (epsteinTheta z t - 1) := by
  have h2 : HasSum (fun x : Fin 2 → ℤ => if x = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have e : (fun x : Fin 2 → ℤ =>
      (if x = 0 then (0 : ℝ) else 1) * Real.exp (-π * epsteinForm z x * t)) =
      fun x => Real.exp (-π * epsteinForm z x * t) - (if x = 0 then 1 else 0) := by
    funext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [e]
  exact (hasSum_epsteinTheta z ht).sub h2

theorem epsteinTheta_sub_one_nonneg (z : ℍ) {t : ℝ} (ht : 0 < t) : 0 ≤ epsteinTheta z t - 1 :=
  (hasSum_epsteinTheta_sub_one z ht).nonneg
    fun x => mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le

/-- **Exponential decay**: `Θ_z(t) − 1 ≤ e^{−π m (t − 1)} (Θ_z(1) − 1)` for `t ≥ 1`, with
`m = r(z)²/y`. -/
theorem epsteinTheta_sub_one_le (z : ℍ) {t : ℝ} (ht : 1 ≤ t) :
    epsteinTheta z t - 1 ≤
      Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) * (epsteinTheta z 1 - 1) := by
  have h1 := hasSum_epsteinTheta_sub_one z (lt_of_lt_of_le one_pos ht)
  have h2 := (hasSum_epsteinTheta_sub_one z one_pos).mul_left
    (Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)))
  refine hasSum_le (fun x => ?_) h1 h2
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, one_mul, mul_one]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq := le_epsteinForm z hx
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq)) (sub_nonneg.mpr ht)]

/-- `Θ_z` is continuous on `t > 0`. -/
theorem continuousOn_epsteinTheta (z : ℍ) : ContinuousOn (epsteinTheta z) (Set.Ioi 0) := by
  intro t ht
  have ha : 0 < t / 2 := half_pos ht
  have h : ContinuousOn (fun s : ℝ => ∑' x : Fin 2 → ℤ, Real.exp (-π * epsteinForm z x * s))
      (Set.Ici (t / 2)) := by
    refine continuousOn_tsum (u := fun x => Real.exp (-π * epsteinForm z x * (t / 2)))
      (fun x => ?_) (summable_epsteinTheta_term z ha) fun x s hs => ?_
    · exact Continuous.continuousOn (by fun_prop)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hq := epsteinForm_nonneg z x
      have hs' : t / 2 ≤ s := hs
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hq) (sub_nonneg.mpr hs')]
  exact (h.continuousAt (Ici_mem_nhds (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt

/-- `Θ_{γ z} = Θ_z` for `γ ∈ SL(2, ℤ)`. -/
theorem epsteinTheta_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    epsteinTheta (γ • z) = epsteinTheta z := by
  funext t
  unfold epsteinTheta
  simp_rw [epsteinForm_smul]
  exact (vecMulSLEquiv γ).tsum_eq fun x => Real.exp (-π * epsteinForm z x * t)

/-! ## Poisson summation in one variable -/

/-- Poisson summation for a Gaussian with a linear phase:
`∑_n exp(−π a n² + 2π i v n) = a^{−1/2} ∑_m exp(−π (m − v)²/a)`. -/
theorem tsum_gauss_phase {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ∑' n : ℤ, Complex.exp (-π * a * (n : ℂ) ^ 2 + 2 * π * (Complex.I * v) * n) =
      ((Real.sqrt a)⁻¹ : ℝ) * ∑' m : ℤ, Complex.exp (-π / a * ((m : ℂ) - v) ^ 2) := by
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) (Complex.I * v)
  rw [h]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_cpow ha.le, one_div]
    norm_num
  · refine tsum_congr fun m => ?_
    congr 2
    rw [← mul_assoc, Complex.I_mul_I]
    ring

theorem summable_gauss_int {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-π * a * (n : ℝ) ^ 2) := by
  have h := (summable_epsteinTheta_term UpperHalfPlane.I ha).comp_injective
    (i := fun n : ℤ => ![n, 0]) (fun m n h => by simpa using congrFun h 0)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, epsteinForm_eq, UpperHalfPlane.I_im, UpperHalfPlane.I_re]
  simp
  ring_nf

/-! ## The inversion -/

/-- The kernel `exp(−π a c² − π b n² − 2π i w c n)` produced by Poisson summation in one of the
two variables. -/
noncomputable def thetaKernel (a b w : ℝ) (c n : ℤ) : ℂ :=
  Complex.exp ((-π * a * (c : ℝ) ^ 2 : ℝ)) * Complex.exp ((-π * b * (n : ℝ) ^ 2 : ℝ)) *
    Complex.exp ((-2 * π * w * c * n : ℝ) * Complex.I)

theorem summable_thetaKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    Summable (Function.uncurry (thetaKernel a b w)) := by
  refine Summable.of_norm ?_
  have h := (summable_gauss_int ha).mul_of_nonneg (summable_gauss_int hb)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine h.congr fun p => ?_
  simp only [Function.uncurry, thetaKernel, norm_mul, Complex.norm_exp, Complex.ofReal_re]
  simp

theorem epsteinForm_zero_left (z : ℍ) (n : ℤ) : epsteinForm z ![0, n] = (n : ℝ) ^ 2 / z.im := by
  rw [epsteinForm_eq]
  simp

/-- The terms of `Θ_z(t)`, indexed by `ℤ × ℤ`, are summable. -/
theorem summable_cexp_epsteinForm_prod (z : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ => Complex.exp ((-π * epsteinForm z ![p.1, p.2] * t : ℝ)) := by
  have h' : Summable fun p : ℤ × ℤ => Real.exp (-π * epsteinForm z ![p.1, p.2] * t) :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_epsteinTheta_term z ht)
  simpa only [Complex.ofReal_exp] using (Complex.hasSum_ofReal.mpr h'.hasSum).summable

/-- `Θ_z(t)` as a sum over `ℤ × ℤ`. -/
theorem hasSum_cexp_epsteinForm_prod (z : ℍ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => Complex.exp ((-π * epsteinForm z ![p.1, p.2] * t : ℝ)))
      (epsteinTheta z t : ℂ) := by
  have hs := summable_cexp_epsteinForm_prod z ht
  have e : (epsteinTheta z t : ℂ) =
      ∑' p : ℤ × ℤ, Complex.exp ((-π * epsteinForm z ![p.1, p.2] * t : ℝ)) := by
    rw [epsteinTheta, Complex.ofReal_tsum, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    refine tsum_congr fun p => ?_
    rw [Complex.ofReal_exp]
    rfl
  rw [e]
  exact hs.hasSum

/-- `Θ_z(t)` as an iterated sum over `c` and `d`. -/
theorem epsteinTheta_eq_tsum_tsum (z : ℍ) {t : ℝ} (ht : 0 < t) :
    (epsteinTheta z t : ℂ) =
      ∑' c : ℤ, ∑' d : ℤ, Complex.exp ((-π * epsteinForm z ![c, d] * t : ℝ)) := by
  rw [← (summable_cexp_epsteinForm_prod z ht).tsum_prod]
  exact (hasSum_cexp_epsteinForm_prod z ht).tsum_eq.symm

/-- Poisson summation in `d`, for fixed `c`. -/
theorem tsum_epsteinTheta_inner (z : ℍ) {t : ℝ} (ht : 0 < t) (c : ℤ) :
    ∑' d : ℤ, Complex.exp ((-π * epsteinForm z ![c, d] * t : ℝ)) =
      (Real.sqrt (z.im / t) : ℝ) * ∑' n : ℤ, thetaKernel (t * z.im) (z.im / t) z.re c n := by
  have hy := z.im_pos
  have ha : 0 < z.im / t := div_pos hy ht
  have hyC : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := tsum_gauss_phase ha (-(c * z.re))
  have hsq : ((Real.sqrt (z.im / t) : ℝ) : ℂ) * ((Real.sqrt (z.im / t))⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', Complex.ofReal_one]
  have h2 : ∑' m : ℤ, Complex.exp (-π / (z.im / t : ℝ) * ((m : ℂ) - (-(c * z.re) : ℝ)) ^ 2) =
      (Real.sqrt (z.im / t) : ℝ) * ∑' n : ℤ, Complex.exp (-π * (z.im / t : ℝ) * (n : ℂ) ^ 2 +
        2 * π * (Complex.I * (-(c * z.re) : ℝ)) * n) := by
    rw [h, ← mul_assoc, hsq, one_mul]
  calc ∑' d : ℤ, Complex.exp ((-π * epsteinForm z ![c, d] * t : ℝ))
      = ∑' d : ℤ, Complex.exp ((-π * (t * z.im) * (c : ℝ) ^ 2 : ℝ)) *
          Complex.exp (-π / (z.im / t : ℝ) * ((d : ℂ) - (-(c * z.re) : ℝ)) ^ 2) := by
        refine tsum_congr fun d => ?_
        rw [← Complex.exp_add]
        congr 1
        rw [epsteinForm_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        field_simp
        ring
    _ = Complex.exp ((-π * (t * z.im) * (c : ℝ) ^ 2 : ℝ)) * ((Real.sqrt (z.im / t) : ℝ) *
          ∑' n : ℤ, Complex.exp (-π * (z.im / t : ℝ) * (n : ℂ) ^ 2 +
            2 * π * (Complex.I * (-(c * z.re) : ℝ)) * n)) := by
        rw [tsum_mul_left, h2]
    _ = (Real.sqrt (z.im / t) : ℝ) * ∑' n : ℤ, thetaKernel (t * z.im) (z.im / t) z.re c n := by
        rw [mul_left_comm, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun n => ?_
        unfold thetaKernel
        rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring

/-- Poisson summation in `c`, for fixed `n`. -/
theorem tsum_thetaKernel_outer (z : ℍ) {t : ℝ} (ht : 0 < t) (n : ℤ) :
    ∑' c : ℤ, thetaKernel (t * z.im) (z.im / t) z.re c n =
      ((Real.sqrt (t * z.im))⁻¹ : ℝ) *
        ∑' m : ℤ, Complex.exp ((-π * epsteinForm z ![n, m] * (1 / t) : ℝ)) := by
  have hy := z.im_pos
  have ha : 0 < t * z.im := mul_pos ht hy
  have hyC : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := tsum_gauss_phase ha (-(n * z.re))
  calc ∑' c : ℤ, thetaKernel (t * z.im) (z.im / t) z.re c n
      = ∑' c : ℤ, Complex.exp ((-π * (z.im / t) * (n : ℝ) ^ 2 : ℝ)) *
          Complex.exp (-π * (t * z.im : ℝ) * (c : ℂ) ^ 2 +
            2 * π * (Complex.I * (-(n * z.re) : ℝ)) * c) := by
        refine tsum_congr fun c => ?_
        unfold thetaKernel
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    _ = Complex.exp ((-π * (z.im / t) * (n : ℝ) ^ 2 : ℝ)) * (((Real.sqrt (t * z.im))⁻¹ : ℝ) *
          ∑' m : ℤ, Complex.exp (-π / (t * z.im : ℝ) * ((m : ℂ) - (-(n * z.re) : ℝ)) ^ 2)) := by
        rw [tsum_mul_left, h]
    _ = ((Real.sqrt (t * z.im))⁻¹ : ℝ) *
          ∑' m : ℤ, Complex.exp ((-π * epsteinForm z ![n, m] * (1 / t) : ℝ)) := by
        rw [mul_left_comm, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun m => ?_
        rw [← Complex.exp_add]
        congr 1
        rw [epsteinForm_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        field_simp
        ring

/-- **The inversion of the theta function**: `Θ_z(1/t) = t Θ_z(t)` for `t > 0`. -/
theorem epsteinTheta_inv (z : ℍ) {t : ℝ} (ht : 0 < t) :
    epsteinTheta z (1 / t) = t * epsteinTheta z t := by
  have hy := z.im_pos
  have hc : Real.sqrt (z.im / t) * (Real.sqrt (t * z.im))⁻¹ = t⁻¹ := by
    have h1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h2 : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr hy
    rw [Real.sqrt_div hy.le, Real.sqrt_mul ht.le]
    field_simp
    rw [Real.sq_sqrt ht.le]
  have h1 : (epsteinTheta z t : ℂ) = (t⁻¹ : ℝ) * (epsteinTheta z (1 / t) : ℂ) := by
    rw [epsteinTheta_eq_tsum_tsum z ht, epsteinTheta_eq_tsum_tsum z (one_div_pos.mpr ht)]
    simp_rw [tsum_epsteinTheta_inner z ht]
    rw [tsum_mul_left, ← (summable_thetaKernel (mul_pos ht hy) (div_pos hy ht) z.re).tsum_comm]
    simp_rw [tsum_thetaKernel_outer z ht]
    rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul, hc]
  have h2 : epsteinTheta z t = t⁻¹ * epsteinTheta z (1 / t) := by exact_mod_cast h1
  rw [h2]
  field_simp

end TauTrack
