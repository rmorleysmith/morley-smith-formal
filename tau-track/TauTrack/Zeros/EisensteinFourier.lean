module

public import TauTrack.Zeros.EisensteinFE
public import TauTrack.Zeros.BesselK
import Mathlib.Tactic

/-!
# The Fourier expansion of the completed Eisenstein series: the sum over pairs

For `Re s > 1`, `Λ(z, s) = ∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt`. Poisson summation in `d` for each
`c ≠ 0` (`tsum_epsteinTheta_inner`) writes `Θ_z(t) − 1` as a sum over pairs `(c, n) ∈ ℤ²`:

* `c = 0`, `n ≠ 0`: `e^{−π t n²/y}` (the terms `(0, d)` of the original series, kept as they are);
* `c ≠ 0`: `√(y/t) · e^{−π t y c² − π (y/t) n²} · e^{−2π i x c n}`.

Integrating against `t^{s−1}` term by term gives

* `eisFourierCoeff`: the value of the integral of the term `(c, n)`:
  `Γ(s) (π n²/y)^{−s}` for `c = 0`; `√y Γ(s − 1/2) (π y c²)^{−(s − 1/2)}` for `n = 0`;
  `2 √y (|n|/|c|)^{s − 1/2} K_{s − 1/2}(2π y |c n|) e^{−2π i x c n}` for `c, n ≠ 0`;
* `hasSum_eisFourierCoeff`: **`Λ(z, s) = ∑_{(c, n)} eisFourierCoeff z s (c, n)`** for `Re s > 1`.

The exchange of sum and integral is Mathlib's `hasSum_integral_of_summable_integral_norm`; the
integrals of the norms are bounded using `a t + b/t ≥ (a/2) t + √(ab)`
(`integral_norm_mellin_exp_le`), which gives the factor `e^{−π y |c n|}`.

Batch S27(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane Filter Asymptotics Set MeasureTheory
open scoped Real Topology

namespace TauTrack

/-! ## The function `e^{−a t − b/t}` -/

theorem continuousOn_exp_neg_add_div (a b : ℝ) :
    ContinuousOn (fun t : ℝ => Real.exp (-a * t - b / t)) (Ioi 0) :=
  Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul continuousOn_id).sub
    (continuousOn_const.div continuousOn_id fun _ ht => (mem_Ioi.mp ht).ne'))

/-- `∫₀^∞ e^{−a t − b/t} t^{w−1} dt` converges for `a > 0`, `b ≥ 0`, `Re w > 0`. -/
theorem mellinConvergent_exp_neg_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {w : ℂ}
    (hw : 0 < w.re) :
    MellinConvergent (fun t : ℝ => (Real.exp (-a * t - b / t) : ℂ)) w := by
  have hle : ∀ t : ℝ, 0 < t → Real.exp (-a * t - b / t) ≤ Real.exp (-a * t) := fun t ht =>
    Real.exp_le_exp.mpr (by have := div_nonneg hb ht.le; linarith)
  refine mellinConvergent_of_isBigO_rpow_exp (b := 0) ha
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_exp_neg_add_div a b)).locallyIntegrableOn measurableSet_Ioi) ?_ ?_ hw
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact hle t ht
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
      norm_one, one_mul]
    exact (hle t ht0).trans (Real.exp_le_one_iff.mpr (by nlinarith))

theorem norm_cpow_smul_exp {w : ℂ} {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ‖(t : ℂ) ^ (w - 1) • (Real.exp u : ℂ)‖ = t ^ (w.re - 1) * Real.exp u := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

/-- `a t + b/t ≥ (a/2) t + r` when `r² ≤ a b`. -/
theorem add_div_ge {a b r t : ℝ} (ha : 0 < a) (hrab : r ^ 2 ≤ a * b) (ht : 0 < t) :
    a / 2 * t + r ≤ a * t + b / t := by
  have key : a * (r * t) ≤ a * (a / 2 * t ^ 2 + b) := by
    nlinarith [sq_nonneg (a * t - r), sq_nonneg r]
  have h1 : r * t ≤ a / 2 * t ^ 2 + b := le_of_mul_le_mul_left key ha
  have h2 : a * t + b / t - (a / 2 * t + r) = (a / 2 * t ^ 2 + b - r * t) / t := by
    field_simp
    ring
  rw [← sub_nonneg, h2]
  exact div_nonneg (by linarith) ht.le

/-- The integral of the norm: `∫₀^∞ |t^{w−1}| e^{−a t − b/t} dt ≤ e^{−r} (2/a)^{Re w} Γ(Re w)`
when `0 ≤ r` and `r² ≤ a b`. -/
theorem integral_norm_mellin_exp_le {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hrab : r ^ 2 ≤ a * b) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) • (Real.exp (-a * t - b / t) : ℂ)‖ ≤
      Real.exp (-r) * ((1 / (a / 2)) ^ w.re * Real.Gamma w.re) := by
  have hI : IntegrableOn
      (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) • (Real.exp (-a * t - b / t) : ℂ)‖) (Ioi 0) :=
    Integrable.norm (mellinConvergent_exp_neg_add_div ha hb hw)
  have hI2 : IntegrableOn (fun t : ℝ =>
      ‖(t : ℂ) ^ ((w.re : ℂ) - 1) • (Real.exp (-(a / 2) * t - 0 / t) : ℂ)‖) (Ioi 0) :=
    Integrable.norm (mellinConvergent_exp_neg_add_div (half_pos ha) le_rfl
      (w := (w.re : ℂ)) (by simpa using hw))
  have hI3 : IntegrableOn (fun t : ℝ =>
      Real.exp (-r) * (t ^ (w.re - 1) * Real.exp (-(a / 2 * t)))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hI2.const_mul (Real.exp (-r))) (fun t ht => ?_)
      measurableSet_Ioi
    rw [norm_cpow_smul_exp (mem_Ioi.mp ht), Complex.ofReal_re]
    congr 3
    ring
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hw (half_pos ha), ← integral_const_mul]
  refine setIntegral_mono_on hI hI3 measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  rw [norm_cpow_smul_exp ht0, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg ht0.le _)
  have := add_div_ge ha hrab ht0
  linarith

/-- `∫₀^∞ e^{−a t} t^{w−1} dt = a^{−w} Γ(w)`. -/
theorem integral_cpow_smul_exp_neg_mul {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • (Real.exp (-a * t - 0 / t) : ℂ) =
      (1 / (a : ℂ)) ^ w * Complex.Gamma w := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hw ha]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, zero_div, sub_zero, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem summable_exp_neg_mul_abs_int {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℤ => Real.exp (-δ * |(n : ℝ)|) := by
  have h : Summable fun m : ℕ => Real.exp (-δ * |((m : ℤ) : ℝ)|) := by
    have e : (fun m : ℕ => Real.exp (-δ * |((m : ℤ) : ℝ)|)) =
        fun m : ℕ => Real.exp (-δ) ^ m := by
      funext m
      rw [← Real.exp_nat_mul]
      congr 1
      have : |((m : ℤ) : ℝ)| = m := by simp
      rw [this]
      ring
    rw [e]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  refine Summable.of_nat_of_neg h ?_
  simpa using h

/-! ## The family of integrands -/

/-- The phase `e^{−2π i x c n}`. -/
noncomputable def eisPhase (z : ℍ) (c n : ℤ) : ℂ :=
  Complex.exp ((-2 * π * z.re * c * n : ℝ) * Complex.I)

@[simp]
theorem norm_eisPhase (z : ℍ) (c n : ℤ) : ‖eisPhase z c n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The term `(c, n)` of `t^{s−1} (Θ_z(t) − 1)` after Poisson summation in `d` for `c ≠ 0`. -/
noncomputable def eisFourierFun (z : ℍ) (s : ℂ) (p : ℤ × ℤ) (t : ℝ) : ℂ :=
  if p.1 = 0 then
    if p.2 = 0 then 0
    else (t : ℂ) ^ (s - 1) • (Real.exp (-(π * (p.2 : ℝ) ^ 2 / z.im) * t - 0 / t) : ℂ)
  else
    ((Real.sqrt z.im : ℝ) * eisPhase z p.1 p.2) * ((t : ℂ) ^ (s - 1 / 2 - 1) •
      (Real.exp (-(π * z.im * (p.1 : ℝ) ^ 2) * t - π * z.im * (p.2 : ℝ) ^ 2 / t) : ℂ))

theorem cpow_mul_sqrt_div {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (s - 1) * ((Real.sqrt (y / t) : ℝ) : ℂ) =
      (Real.sqrt y : ℝ) * (t : ℂ) ^ (s - 1 / 2 - 1) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : s - 1 / 2 - 1 = (s - 1) - ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h1 : (t : ℂ) ^ (s - 1 - ((1 / 2 : ℝ) : ℂ)) =
      (t : ℂ) ^ (s - 1) / (t : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) := Complex.cpow_sub _ _ ht0
  rw [e, h1, Real.sqrt_div hy.le, Real.sqrt_eq_rpow t, Complex.ofReal_div,
    Complex.ofReal_cpow ht.le]
  ring

theorem eisFourierFun_of_ne (z : ℍ) (s : ℂ) {c : ℤ} (hc : c ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t) :
    eisFourierFun z s (c, n) t = (t : ℂ) ^ (s - 1) *
      ((Real.sqrt (z.im / t) : ℝ) * thetaKernel (t * z.im) (z.im / t) z.re c n) := by
  have hE : thetaKernel (t * z.im) (z.im / t) z.re c n =
      (Real.exp (-(π * z.im * (c : ℝ) ^ 2) * t - π * z.im * (n : ℝ) ^ 2 / t) : ℂ) *
        eisPhase z c n := by
    unfold thetaKernel eisPhase
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [← mul_assoc, cpow_mul_sqrt_div z.im_pos ht, hE]
  simp only [eisFourierFun, hc, ↓reduceIte, smul_eq_mul]
  ring

theorem eisFourierFun_zero_left (z : ℍ) (s : ℂ) (n : ℤ) (t : ℝ) :
    eisFourierFun z s (0, n) t = (t : ℂ) ^ (s - 1) *
      (if n = 0 then 0 else Complex.exp ((-π * epsteinForm z ![0, n] * t : ℝ))) := by
  by_cases hn : n = 0
  · simp [eisFourierFun, hn]
  · simp only [eisFourierFun, hn, ↓reduceIte, smul_eq_mul, epsteinForm_zero_left,
      Complex.ofReal_exp]
    congr 3
    ring

/-- **The pairs `(c, n)` sum to `t^{s−1} (Θ_z(t) − 1)`.** -/
theorem hasSum_eisFourierFun (z : ℍ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => eisFourierFun z s p t)
      ((t : ℂ) ^ (s - 1) * ((epsteinTheta z t : ℂ) - 1)) := by
  have hy := z.im_pos
  set u : ℤ × ℤ → ℂ := fun p =>
    if p.1 = 0 then (if p.2 = 0 then 0 else Complex.exp ((-π * epsteinForm z ![0, p.2] * t : ℝ)))
    else (Real.sqrt (z.im / t) : ℝ) * thetaKernel (t * z.im) (z.im / t) z.re p.1 p.2 with hu
  set v : ℤ × ℤ → ℂ := fun p =>
    Complex.exp ((-π * epsteinForm z ![p.1, p.2] * t : ℝ)) - (if p = 0 then 1 else 0) with hv
  have hFu : ∀ p : ℤ × ℤ, eisFourierFun z s p t = (t : ℂ) ^ (s - 1) * u p := by
    rintro ⟨c, n⟩
    by_cases hc : c = 0
    · subst hc
      rw [eisFourierFun_zero_left]
      simp [hu]
    · rw [eisFourierFun_of_ne z s hc n ht]
      simp [hu, hc]
  have hvsum : HasSum v ((epsteinTheta z t : ℂ) - 1) :=
    (hasSum_cexp_epsteinForm_prod z ht).sub (hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℂ))
  have husum : Summable u := by
    have hg1 : Summable fun p : ℤ × ℤ =>
        (if p.1 = 0 then (1 : ℝ) else 0) * Real.exp (-π * (t / z.im) * (p.2 : ℝ) ^ 2) :=
      Summable.mul_of_nonneg (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
        (summable_gauss_int (div_pos ht hy)) (fun c => by
          show (0 : ℝ) ≤ if c = 0 then 1 else 0
          split_ifs <;> norm_num)
        (fun n => (Real.exp_pos _).le)
    have hg2 : Summable fun p : ℤ × ℤ =>
        ‖((Real.sqrt (z.im / t) : ℝ) : ℂ) * thetaKernel (t * z.im) (z.im / t) z.re p.1 p.2‖ :=
      ((summable_thetaKernel (mul_pos ht hy) (div_pos hy ht) z.re).mul_left _).norm
    refine Summable.of_norm_bounded (hg1.add hg2) fun p => ?_
    obtain ⟨c, n⟩ := p
    simp only [hu]
    by_cases hc : c = 0
    · by_cases hn : n = 0
      · simp only [hc, hn, ↓reduceIte, norm_zero]
        positivity
      · simp only [hc, hn, ↓reduceIte, Complex.norm_exp, Complex.ofReal_re, one_mul,
          epsteinForm_zero_left]
        have e : -π * ((n : ℝ) ^ 2 / z.im) * t = -π * (t / z.im) * (n : ℝ) ^ 2 := by
          field_simp
        rw [e]
        exact le_add_of_nonneg_right (norm_nonneg _)
    · simp only [hc, ↓reduceIte, zero_mul, zero_add]
      exact le_rfl
  have hfib : ∀ c : ℤ, ∑' n : ℤ, u (c, n) = ∑' d : ℤ, v (c, d) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hu, hv, hn, epsteinForm_zero_left]
      · simp [hu, hv, hn]
    · have e1 : ∀ n : ℤ, u (c, n) =
          (Real.sqrt (z.im / t) : ℝ) * thetaKernel (t * z.im) (z.im / t) z.re c n := fun n => by
        simp [hu, hc]
      have e2 : ∀ d : ℤ, v (c, d) = Complex.exp ((-π * epsteinForm z ![c, d] * t : ℝ)) :=
        fun d => by simp [hv, hc]
      simp_rw [e1, e2]
      rw [tsum_mul_left, ← tsum_epsteinTheta_inner z ht c]
  have htsum : ∑' p, u p = (epsteinTheta z t : ℂ) - 1 := by
    rw [husum.tsum_prod, ← hvsum.tsum_eq, hvsum.summable.tsum_prod]
    exact tsum_congr hfib
  have h0 : HasSum u ((epsteinTheta z t : ℂ) - 1) := by
    rw [← htsum]
    exact husum.hasSum
  have e : (fun p : ℤ × ℤ => eisFourierFun z s p t) = fun p => (t : ℂ) ^ (s - 1) * u p :=
    funext hFu
  rw [e]
  exact h0.mul_left _

/-! ## Integrability and the bound for the integrals of the norms -/

theorem sub_half_re (s : ℂ) : (s - 1 / 2).re = s.re - 1 / 2 := by
  rw [Complex.sub_re]
  norm_num

theorem integrableOn_eisFourierFun (z : ℍ) {s : ℂ} (hs : 1 < s.re) (p : ℤ × ℤ) :
    IntegrableOn (eisFourierFun z s p) (Ioi 0) := by
  have hy := z.im_pos
  obtain ⟨c, n⟩ := p
  by_cases hc : c = 0
  · by_cases hn : n = 0
    · have e : eisFourierFun z s (c, n) = fun _ => 0 := by
        funext t
        simp only [eisFourierFun, hc, hn, ↓reduceIte]
      rw [e]
      exact integrableOn_zero
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have ha : 0 < π * (n : ℝ) ^ 2 / z.im := by positivity
      have e : eisFourierFun z s (c, n) = fun t : ℝ => (t : ℂ) ^ (s - 1) •
          (Real.exp (-(π * (n : ℝ) ^ 2 / z.im) * t - 0 / t) : ℂ) := by
        funext t
        simp only [eisFourierFun, hc, hn, ↓reduceIte]
      rw [e]
      exact mellinConvergent_exp_neg_add_div ha le_rfl (by linarith)
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have ha : 0 < π * z.im * (c : ℝ) ^ 2 := by positivity
    have hb : 0 ≤ π * z.im * (n : ℝ) ^ 2 := by positivity
    have e : eisFourierFun z s (c, n) = fun t : ℝ => ((Real.sqrt z.im : ℝ) * eisPhase z c n) *
        ((t : ℂ) ^ (s - 1 / 2 - 1) •
          (Real.exp (-(π * z.im * (c : ℝ) ^ 2) * t - π * z.im * (n : ℝ) ^ 2 / t) : ℂ)) := by
      funext t
      simp only [eisFourierFun, hc, ↓reduceIte]
    rw [e]
    exact Integrable.const_mul (mellinConvergent_exp_neg_add_div ha hb (w := s - 1 / 2)
      (by rw [sub_half_re]; linarith)) _

/-- The bound for the integral of the norm of the term `(c, n)`. -/
noncomputable def eisFourierBound (z : ℍ) (σ : ℝ) (p : ℤ × ℤ) : ℝ :=
  (if p.1 = 0 then 1 else 0) *
      ((2 * z.im / π) ^ σ * Real.Gamma σ * |(p.2 : ℝ)| ^ (-(2 * σ))) +
    |(p.1 : ℝ)| ^ (-(2 * σ - 1)) *
      (Real.sqrt z.im * ((2 / (π * z.im)) ^ (σ - 1 / 2) * Real.Gamma (σ - 1 / 2)) *
        Real.exp (-(π * z.im) * |(p.2 : ℝ)|))

theorem eisFourierBound_nonneg (z : ℍ) {σ : ℝ} (hσ : 1 < σ) (p : ℤ × ℤ) :
    0 ≤ eisFourierBound z σ p := by
  have hy := z.im_pos
  have hG1 : 0 ≤ Real.Gamma σ := (Real.Gamma_pos_of_pos (by linarith)).le
  have hG2 : 0 ≤ Real.Gamma (σ - 1 / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have h1 : (0 : ℝ) ≤ if p.1 = 0 then 1 else 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ (2 * z.im / π) ^ σ := Real.rpow_nonneg (by positivity) _
  have h3 : 0 ≤ |(p.2 : ℝ)| ^ (-(2 * σ)) := Real.rpow_nonneg (abs_nonneg _) _
  have h4 : 0 ≤ |(p.1 : ℝ)| ^ (-(2 * σ - 1)) := Real.rpow_nonneg (abs_nonneg _) _
  have h5 : 0 ≤ (2 / (π * z.im)) ^ (σ - 1 / 2) := Real.rpow_nonneg (by positivity) _
  unfold eisFourierBound
  positivity

theorem summable_eisFourierBound (z : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (eisFourierBound z σ) := by
  have hy := z.im_pos
  have hG1 : 0 ≤ Real.Gamma σ := (Real.Gamma_pos_of_pos (by linarith)).le
  have hG2 : 0 ≤ Real.Gamma (σ - 1 / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have h1 : Summable fun p : ℤ × ℤ => (if p.1 = 0 then (1 : ℝ) else 0) *
      ((2 * z.im / π) ^ σ * Real.Gamma σ * |(p.2 : ℝ)| ^ (-(2 * σ))) :=
    Summable.mul_of_nonneg (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
      ((Real.summable_abs_int_rpow (by linarith : 1 < 2 * σ)).mul_left _)
      (fun c => by
        show (0 : ℝ) ≤ if c = 0 then 1 else 0
        split_ifs <;> norm_num)
      (fun n => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hG1)
        (Real.rpow_nonneg (abs_nonneg _) _))
  have h2 : Summable fun p : ℤ × ℤ => |(p.1 : ℝ)| ^ (-(2 * σ - 1)) *
      (Real.sqrt z.im * ((2 / (π * z.im)) ^ (σ - 1 / 2) * Real.Gamma (σ - 1 / 2)) *
        Real.exp (-(π * z.im) * |(p.2 : ℝ)|)) :=
    Summable.mul_of_nonneg (Real.summable_abs_int_rpow (by linarith : 1 < 2 * σ - 1))
      ((summable_exp_neg_mul_abs_int (mul_pos Real.pi_pos hy)).mul_left _)
      (fun c => Real.rpow_nonneg (abs_nonneg _) _)
      (fun n => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) hG2)) (Real.exp_pos _).le)
  exact h1.add h2

theorem inv_abs_sq_rpow (m σ : ℝ) : ((|m| ^ 2)⁻¹) ^ σ = |m| ^ (-(2 * σ)) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg m),
    ← Real.rpow_neg (abs_nonneg m)]
  congr 1

theorem integral_norm_eisFourierFun_le (z : ℍ) {s : ℂ} (hs : 1 < s.re) (p : ℤ × ℤ) :
    ∫ t in Ioi (0 : ℝ), ‖eisFourierFun z s p t‖ ≤ eisFourierBound z s.re p := by
  have hy := z.im_pos
  have hG1 : 0 ≤ Real.Gamma s.re := (Real.Gamma_pos_of_pos (by linarith)).le
  have hG2 : 0 ≤ Real.Gamma (s.re - 1 / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  obtain ⟨c, n⟩ := p
  by_cases hc : c = 0
  · by_cases hn : n = 0
    · have e : (fun t : ℝ => ‖eisFourierFun z s (c, n) t‖) = fun _ => 0 := by
        funext t
        simp only [eisFourierFun, hc, hn, ↓reduceIte, norm_zero]
      rw [e, integral_zero]
      exact eisFourierBound_nonneg z hs _
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have ha : 0 < π * (n : ℝ) ^ 2 / z.im := by positivity
      have e : (fun t : ℝ => ‖eisFourierFun z s (c, n) t‖) = fun t : ℝ => ‖(t : ℂ) ^ (s - 1) •
          (Real.exp (-(π * (n : ℝ) ^ 2 / z.im) * t - 0 / t) : ℂ)‖ := by
        funext t
        simp only [eisFourierFun, hc, hn, ↓reduceIte]
      have h := integral_norm_mellin_exp_le ha le_rfl (r := 0) (by simp) (w := s)
        (by linarith)
      rw [e]
      refine h.trans (le_of_eq ?_)
      have e2 : 1 / (π * (n : ℝ) ^ 2 / z.im / 2) = 2 * z.im / π * (|(n : ℝ)| ^ 2)⁻¹ := by
        rw [sq_abs]
        field_simp
      simp only [eisFourierBound, hc, ↓reduceIte, Int.cast_zero, abs_zero]
      rw [e2, Real.mul_rpow (by positivity) (by positivity), inv_abs_sq_rpow, neg_zero,
        Real.exp_zero, Real.zero_rpow (by linarith : -(2 * s.re - 1) ≠ 0)]
      ring
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    have ha : 0 < π * z.im * (c : ℝ) ^ 2 := by positivity
    have hb : 0 ≤ π * z.im * (n : ℝ) ^ 2 := by positivity
    have e : (fun t : ℝ => ‖eisFourierFun z s (c, n) t‖) = fun t : ℝ => Real.sqrt z.im *
        ‖(t : ℂ) ^ (s - 1 / 2 - 1) •
          (Real.exp (-(π * z.im * (c : ℝ) ^ 2) * t - π * z.im * (n : ℝ) ^ 2 / t) : ℂ)‖ := by
      funext t
      simp only [eisFourierFun, hc, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_eisPhase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hr : (π * z.im * |(c : ℝ)| * |(n : ℝ)|) ^ 2 ≤
        π * z.im * (c : ℝ) ^ 2 * (π * z.im * (n : ℝ) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
      exact le_of_eq (by ring)
    have h := integral_norm_mellin_exp_le ha hb hr (w := s - 1 / 2)
      (by rw [sub_half_re]; linarith)
    rw [sub_half_re] at h
    have e2 : 1 / (π * z.im * (c : ℝ) ^ 2 / 2) = 2 / (π * z.im) * (|(c : ℝ)| ^ 2)⁻¹ := by
      rw [sq_abs]
      field_simp
    have e3 : -(2 * (s.re - 1 / 2)) = -(2 * s.re - 1) := by ring
    rw [e2, Real.mul_rpow (by positivity) (by positivity), inv_abs_sq_rpow, e3] at h
    have hexp : Real.exp (-(π * z.im * |(c : ℝ)| * |(n : ℝ)|)) ≤
        Real.exp (-(π * z.im) * |(n : ℝ)|) := by
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ π * z.im * |(n : ℝ)| := by positivity
      nlinarith
    have hP : 0 ≤ |(c : ℝ)| ^ (-(2 * s.re - 1)) := Real.rpow_nonneg (abs_nonneg _) _
    have hB : 0 ≤ (2 / (π * z.im)) ^ (s.re - 1 / 2) := Real.rpow_nonneg (by positivity) _
    rw [e, integral_const_mul]
    simp only [eisFourierBound, hc, ↓reduceIte, zero_mul, zero_add]
    calc Real.sqrt z.im * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1 / 2 - 1) •
          (Real.exp (-(π * z.im * (c : ℝ) ^ 2) * t - π * z.im * (n : ℝ) ^ 2 / t) : ℂ)‖
        ≤ Real.sqrt z.im * (Real.exp (-(π * z.im * |(c : ℝ)| * |(n : ℝ)|)) *
            ((2 / (π * z.im)) ^ (s.re - 1 / 2) * |(c : ℝ)| ^ (-(2 * s.re - 1)) *
              Real.Gamma (s.re - 1 / 2))) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = (Real.sqrt z.im * (2 / (π * z.im)) ^ (s.re - 1 / 2) * |(c : ℝ)| ^ (-(2 * s.re - 1)) *
            Real.Gamma (s.re - 1 / 2)) * Real.exp (-(π * z.im * |(c : ℝ)| * |(n : ℝ)|)) := by
          ring
      _ ≤ (Real.sqrt z.im * (2 / (π * z.im)) ^ (s.re - 1 / 2) * |(c : ℝ)| ^ (-(2 * s.re - 1)) *
            Real.Gamma (s.re - 1 / 2)) * Real.exp (-(π * z.im) * |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

/-! ## The exchange of sum and integral -/

theorem completedEisenstein_eq_mellin (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completedEisenstein z s = mellin (fun t : ℝ => (epsteinTheta z t : ℂ) - 1) s :=
  ((eisensteinFEPair z).hasMellin (s := s) hs).2.symm

/-- **`Λ(z, s)` is the sum over the pairs `(c, n)` of the integrals of the terms**, for
`Re s > 1`. -/
theorem hasSum_integral_eisFourierFun (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => ∫ t in Ioi (0 : ℝ), eisFourierFun z s p t)
      (completedEisenstein z s) := by
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    (F := eisFourierFun z s) (integrableOn_eisFourierFun z hs)
    (Summable.of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _)
      (integral_norm_eisFourierFun_le z hs) (summable_eisFourierBound z hs))
  have e : completedEisenstein z s =
      ∫ t in Ioi (0 : ℝ), ∑' p : ℤ × ℤ, eisFourierFun z s p t := by
    rw [completedEisenstein_eq_mellin z hs, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [(hasSum_eisFourierFun z s ht).tsum_eq, smul_eq_mul]
  rw [e]
  exact h

/-! ## The values of the integrals -/

/-- The integral of the term `(c, n)`. -/
noncomputable def eisFourierCoeff (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  if p.1 = 0 then
    if p.2 = 0 then 0
    else (1 / ((π * (p.2 : ℝ) ^ 2 / z.im : ℝ) : ℂ)) ^ s * Complex.Gamma s
  else if p.2 = 0 then
    (Real.sqrt z.im : ℝ) * ((1 / ((π * z.im * (p.1 : ℝ) ^ 2 : ℝ) : ℂ)) ^ (s - 1 / 2) *
      Complex.Gamma (s - 1 / 2))
  else
    (Real.sqrt z.im : ℝ) * eisPhase z p.1 p.2 *
      (2 * ((|(p.2 : ℝ)| / |(p.1 : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) *
        besselK (s - 1 / 2) (2 * π * z.im * |(p.1 : ℝ)| * |(p.2 : ℝ)|))

theorem integral_eisFourierFun (z : ℍ) {s : ℂ} (hs : 1 < s.re) (p : ℤ × ℤ) :
    ∫ t in Ioi (0 : ℝ), eisFourierFun z s p t = eisFourierCoeff z s p := by
  have hy := z.im_pos
  obtain ⟨c, n⟩ := p
  by_cases hc : c = 0
  · by_cases hn : n = 0
    · simp only [eisFourierFun, eisFourierCoeff, hc, hn, ↓reduceIte, integral_zero]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have ha : 0 < π * (n : ℝ) ^ 2 / z.im := by positivity
      simp only [eisFourierFun, eisFourierCoeff, hc, hn, ↓reduceIte]
      exact integral_cpow_smul_exp_neg_mul ha (by linarith)
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have ha : 0 < π * z.im * (c : ℝ) ^ 2 := by positivity
    have hw : 0 < (s - 1 / 2).re := by rw [sub_half_re]; linarith
    by_cases hn : n = 0
    · have e : ∀ t : ℝ, eisFourierFun z s (c, n) t = (Real.sqrt z.im : ℝ) *
          ((t : ℂ) ^ (s - 1 / 2 - 1) •
            (Real.exp (-(π * z.im * (c : ℝ) ^ 2) * t - 0 / t) : ℂ)) := by
        intro t
        simp [eisFourierFun, hc, hn, eisPhase]
      simp_rw [e]
      rw [integral_const_mul, integral_cpow_smul_exp_neg_mul ha hw]
      simp only [eisFourierCoeff, hc, hn, ↓reduceIte]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hb : 0 < π * z.im * (n : ℝ) ^ 2 := by positivity
      have e1 : Real.sqrt (π * z.im * (n : ℝ) ^ 2 / (π * z.im * (c : ℝ) ^ 2)) =
          |(n : ℝ)| / |(c : ℝ)| := by
        have : π * z.im * (n : ℝ) ^ 2 / (π * z.im * (c : ℝ) ^ 2) = ((n : ℝ) / c) ^ 2 := by
          field_simp
        rw [this, Real.sqrt_sq_eq_abs, abs_div]
      have e2 : 2 * Real.sqrt (π * z.im * (c : ℝ) ^ 2 * (π * z.im * (n : ℝ) ^ 2)) =
          2 * π * z.im * |(c : ℝ)| * |(n : ℝ)| := by
        have : π * z.im * (c : ℝ) ^ 2 * (π * z.im * (n : ℝ) ^ 2) =
            (π * z.im * |(c : ℝ)| * |(n : ℝ)|) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
          ring
        rw [this, Real.sqrt_sq (by positivity)]
        ring
      have h := mellin_exp_neg_add_div ha hb (s - 1 / 2)
      rw [e1, e2] at h
      simp only [eisFourierFun, eisFourierCoeff, hc, hn, ↓reduceIte]
      rw [integral_const_mul, ← h]
      rfl

/-- **The Fourier expansion as a sum over pairs**: for `Re s > 1`,
`Λ(z, s) = ∑_{(c, n) ∈ ℤ²} eisFourierCoeff z s (c, n)`. -/
theorem hasSum_eisFourierCoeff (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (eisFourierCoeff z s) (completedEisenstein z s) := by
  have h := hasSum_integral_eisFourierFun z hs
  have e : (fun p : ℤ × ℤ => ∫ t in Ioi (0 : ℝ), eisFourierFun z s p t) =
      eisFourierCoeff z s := funext (integral_eisFourierFun z hs)
  rwa [e] at h

end TauTrack
