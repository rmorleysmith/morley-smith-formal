module

public import TauTrack.ExplicitFormula.WeilEquivalence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Positive smooth autocorrelation kernels, `sech` Fourier transform, and Odlyzko–Barner limits

This file develops the pure-analysis ingredients for the unconditional Odlyzko–Poitou and
conditional (ERH) Odlyzko–Serre discriminant bounds (`TauTrack/OdlyzkoPoitou`):

* **Smooth autocorrelation family** (`odlyzkoSeed`, `odlyzkoBump`): starting from a normalized
  even smooth compactly supported bump `odlyzkoBase` with `∫ odlyzkoBase² = 1`, we set
  `odlyzkoSeed T t = T^{-1/2} odlyzkoBase (t / T)` and
  `odlyzkoBump T = realWeilConv (odlyzkoSeed T)`. For `T > 0`, `odlyzkoBump T` is smooth, even,
  compactly supported, `0 ≤ odlyzkoBump T x ≤ 1`, `odlyzkoBump T 0 = 1`, rescales as
  `odlyzkoBump T x = odlyzkoBump 1 (x / T)`, tends pointwise to `1` as `T → ∞` with uniform
  quadratic control `1 - odlyzkoBump T x ≤ C * min (x ^ 2) 1` for `T ≥ 1`, and has nonnegative
  Fourier transform everywhere on `ℝ`.
* **Unconditional critical-strip positive kernel** (`odlyzkoKernel`, `sechWeight`,
  `re_bilatFourier_odlyzkoKernel_nonneg`): via a one-pole Cauchy rectangle integral for
  `e^{i z x} / cosh(π z)` and horizontal contour shift for `|δ| < 1/2`, we prove
  `cosh(δ x) / cosh(x / 2) = ∫ u, sechWeight δ u * cos(u x)` with `sechWeight δ > 0`
  integrable.
  Multiplying `odlyzkoBump T x` by `1 / cosh(x / 2)` yields `odlyzkoKernel T`, whose bilateral
  transform has nonnegative real part throughout the entire open critical strip `0 < Re ρ < 1`
  unconditionally.
* **Exact Odlyzko–Poitou and Odlyzko–Serre archimedean limit integrals**: closed-form evaluation
  of the three limit integrals on `(0, ∞)` (`1`, `-2 log 2`, and `log 2 + π / 2`) together with
  dominated convergence (`Tendsto` as `T → ∞`) of the four Barner archimedean integrals for
  `odlyzkoKernel T` and `odlyzkoBump T`.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate ContDiff Real

/-! ### Part 1: Smooth compactly supported even autocorrelation family -/

/-- The underlying smooth compactly supported even bump on `ℝ`, supported in `[-1/2, 1/2]` and
equal to `1` on `[-1/4, 1/4]`. -/
noncomputable def odlyzkoBaseBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- `L²` norm `√(∫ odlyzkoBaseBump(t)² dt)` used to normalize `odlyzkoBase`. -/
noncomputable def odlyzkoBaseNorm : ℝ :=
  Real.sqrt (∫ t : ℝ, odlyzkoBaseBump t ^ 2)

/-- Normalized smooth compactly supported even nonnegative seed `w : ℝ → ℝ` with
`∫ w² = 1`. -/
noncomputable def odlyzkoBase (t : ℝ) : ℝ :=
  odlyzkoBaseBump t / odlyzkoBaseNorm

/-- Rescaled seed `odlyzkoSeed T t = T^{-1/2} odlyzkoBase (t / T)`. -/
noncomputable def odlyzkoSeed (T : ℝ) (t : ℝ) : ℝ :=
  T ^ (-(1 / 2 : ℝ)) * odlyzkoBase (t / T)

/-- Smooth compactly supported even autocorrelation family
`odlyzkoBump T x = (odlyzkoSeed T ⋆ odlyzkoSeed T⁻)(x)`. -/
noncomputable def odlyzkoBump (T : ℝ) (x : ℝ) : ℝ :=
  realWeilConv (odlyzkoSeed T) x

private lemma integral_odlyzkoBaseBump_sq_pos : 0 < ∫ t : ℝ, odlyzkoBaseBump t ^ 2 := by
  have hc : Continuous fun t : ℝ ↦ odlyzkoBaseBump t ^ 2 := odlyzkoBaseBump.continuous.pow 2
  have hs : HasCompactSupport fun t : ℝ ↦ odlyzkoBaseBump t ^ 2 :=
    odlyzkoBaseBump.hasCompactSupport.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs (fun t ↦ sq_nonneg _) (x := 0) ?_
  have h0 : odlyzkoBaseBump 0 = 1 :=
    odlyzkoBaseBump.one_of_mem_closedBall (Metric.mem_closedBall_self odlyzkoBaseBump.rIn_pos.le)
  simp [h0]

private lemma odlyzkoBaseNorm_pos : 0 < odlyzkoBaseNorm :=
  Real.sqrt_pos.mpr integral_odlyzkoBaseBump_sq_pos

private lemma contDiff_odlyzkoBase : ContDiff ℝ ∞ odlyzkoBase :=
  (odlyzkoBaseBump.contDiff (n := (⊤ : ℕ∞))).div_const odlyzkoBaseNorm

private lemma hasCompactSupport_odlyzkoBase : HasCompactSupport odlyzkoBase :=
  odlyzkoBaseBump.hasCompactSupport.comp_left
    (g := fun y : ℝ ↦ y / odlyzkoBaseNorm) (zero_div _)

private lemma odlyzkoBase_nonneg (t : ℝ) : 0 ≤ odlyzkoBase t :=
  div_nonneg odlyzkoBaseBump.nonneg odlyzkoBaseNorm_pos.le

private lemma odlyzkoBase_neg (t : ℝ) : odlyzkoBase (-t) = odlyzkoBase t := by
  simp only [odlyzkoBase, odlyzkoBaseBump.neg]

private lemma integral_odlyzkoBase_sq : ∫ t : ℝ, odlyzkoBase t ^ 2 = 1 := by
  have hnorm : odlyzkoBaseNorm ^ 2 = ∫ t : ℝ, odlyzkoBaseBump t ^ 2 :=
    Real.sq_sqrt integral_odlyzkoBaseBump_sq_pos.le
  have heq : (fun t : ℝ ↦ odlyzkoBase t ^ 2) =
      fun t : ℝ ↦ (odlyzkoBaseNorm ^ 2)⁻¹ * odlyzkoBaseBump t ^ 2 := by
    ext t
    simp only [odlyzkoBase, div_eq_inv_mul, mul_pow, inv_pow]
  rw [heq, integral_const_mul, ← hnorm, inv_mul_cancel₀ (pow_pos odlyzkoBaseNorm_pos 2).ne']

private lemma odlyzkoSeed_one (t : ℝ) : odlyzkoSeed 1 t = odlyzkoBase t := by
  simp [odlyzkoSeed]

/-- `odlyzkoBump T` rescales cleanly from `T = 1`: `odlyzkoBump T x = odlyzkoBump 1 (x / T)`. -/
theorem odlyzkoBump_eq_rescaled {T : ℝ} (hT : 0 < T) (x : ℝ) :
    odlyzkoBump T x = odlyzkoBump 1 (x / T) := by
  unfold odlyzkoBump realWeilConv
  have h1 : (fun t : ℝ ↦ odlyzkoSeed T t * odlyzkoSeed T (t - x)) =
      fun t : ℝ ↦ (T ^ (-(1 / 2 : ℝ)) * T ^ (-(1 / 2 : ℝ))) *
        (odlyzkoBase (t / T) * odlyzkoBase (t / T - x / T)) := by
    ext t
    simp only [odlyzkoSeed, sub_div]
    ring
  rw [h1, integral_const_mul]
  have hsub := Measure.integral_comp_div
    (fun u : ℝ ↦ odlyzkoBase u * odlyzkoBase (u - x / T)) T
  simp only [smul_eq_mul, abs_of_pos hT] at hsub
  rw [hsub, ← mul_assoc]
  have hpow : T ^ (-(1 / 2 : ℝ)) * T ^ (-(1 / 2 : ℝ)) * T = 1 := by
    rw [← Real.rpow_add hT, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hT.ne']
  rw [hpow, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp [odlyzkoSeed_one]

/-- `odlyzkoSeed T` is `C^∞` for every `T : ℝ`. -/
theorem contDiff_odlyzkoSeed (T : ℝ) : ContDiff ℝ ∞ (odlyzkoSeed T) :=
  contDiff_const.mul (contDiff_odlyzkoBase.comp (contDiff_id.div_const T))

/-- `odlyzkoSeed T` has compact support for every `T > 0`. -/
theorem hasCompactSupport_odlyzkoSeed {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (odlyzkoSeed T) := by
  have hcomp : HasCompactSupport fun t : ℝ ↦ odlyzkoBase (t / T) := by
    have he : (fun t : ℝ ↦ odlyzkoBase (t / T)) =
        odlyzkoBase ∘ Homeomorph.mulRight₀ T⁻¹ (inv_ne_zero hT.ne') := by
      ext t
      simp [div_eq_mul_inv]
    rw [he]
    exact hasCompactSupport_odlyzkoBase.comp_homeomorph _
  exact hcomp.mul_left

private lemma odlyzkoBump_one_eq_convolution :
    odlyzkoBump 1 =
      convolution odlyzkoBase odlyzkoBase (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  simp only [odlyzkoBump, realWeilConv, odlyzkoSeed_one, convolution_def,
    ContinuousLinearMap.mul_apply']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← odlyzkoBase_neg (x - t), neg_sub]

/-- `odlyzkoBump T` is `C^∞` for every `T > 0`. -/
theorem contDiff_odlyzkoBump {T : ℝ} (hT : 0 < T) : ContDiff ℝ ∞ (odlyzkoBump T) := by
  have h1 : ContDiff ℝ ∞ (odlyzkoBump 1) := by
    rw [odlyzkoBump_one_eq_convolution]
    exact hasCompactSupport_odlyzkoBase.contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) contDiff_odlyzkoBase
      contDiff_odlyzkoBase.continuous.locallyIntegrable
  have heq : odlyzkoBump T = fun x ↦ odlyzkoBump 1 (x / T) :=
    funext (odlyzkoBump_eq_rescaled hT)
  rw [heq]
  exact h1.comp (contDiff_id.div_const T)

/-- `odlyzkoBump T` has compact support for every `T > 0`. -/
theorem hasCompactSupport_odlyzkoBump {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (odlyzkoBump T) := by
  have h1 : HasCompactSupport (odlyzkoBump 1) := by
    rw [odlyzkoBump_one_eq_convolution]
    exact hasCompactSupport_odlyzkoBase.convolution
      (ContinuousLinearMap.mul ℝ ℝ) hasCompactSupport_odlyzkoBase
  have heq : odlyzkoBump T =
      odlyzkoBump 1 ∘ Homeomorph.mulRight₀ T⁻¹ (inv_ne_zero hT.ne') := by
    ext x
    rw [odlyzkoBump_eq_rescaled hT]
    simp [div_eq_mul_inv]
  rw [heq]
  exact h1.comp_homeomorph _

/-- `odlyzkoBump T` is even: `odlyzkoBump T (-x) = odlyzkoBump T x`. -/
theorem odlyzkoBump_neg (T : ℝ) (x : ℝ) : odlyzkoBump T (-x) = odlyzkoBump T x := by
  unfold odlyzkoBump realWeilConv
  rw [← integral_sub_right_eq_self (fun t : ℝ ↦ odlyzkoSeed T t * odlyzkoSeed T (t - (-x))) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have : t - x - -x = t := by ring
  rw [this, mul_comm]

/-- `odlyzkoBump T` is everywhere nonnegative for `T > 0`. -/
theorem odlyzkoBump_nonneg {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 ≤ odlyzkoBump T x := by
  rw [odlyzkoBump_eq_rescaled hT]
  unfold odlyzkoBump realWeilConv
  refine integral_nonneg fun t ↦ ?_
  simp only [odlyzkoSeed_one]
  exact mul_nonneg (odlyzkoBase_nonneg t) (odlyzkoBase_nonneg _)

/-- `odlyzkoBump T 0 = 1` for every `T > 0`. -/
theorem odlyzkoBump_zero {T : ℝ} (hT : 0 < T) : odlyzkoBump T 0 = 1 := by
  rw [odlyzkoBump_eq_rescaled hT, zero_div]
  unfold odlyzkoBump realWeilConv
  simp_rw [odlyzkoSeed_one, sub_zero, ← sq]
  exact integral_odlyzkoBase_sq

/-- `odlyzkoBump T x ≤ 1` for every `T > 0` and `x : ℝ`. -/
theorem odlyzkoBump_le_one {T : ℝ} (hT : 0 < T) (x : ℝ) : odlyzkoBump T x ≤ 1 := by
  rw [odlyzkoBump_eq_rescaled hT]
  set y := x / T
  unfold odlyzkoBump realWeilConv
  simp_rw [odlyzkoSeed_one]
  have hint1 : Integrable fun t : ℝ ↦ odlyzkoBase t * odlyzkoBase (t - y) :=
    (contDiff_odlyzkoBase.continuous.mul
      (contDiff_odlyzkoBase.continuous.comp (continuous_id.sub continuous_const)))
      |>.integrable_of_hasCompactSupport hasCompactSupport_odlyzkoBase.mul_right
  have hint_sq : Integrable fun t : ℝ ↦ odlyzkoBase t ^ 2 := by
    have hc : Continuous fun t : ℝ ↦ odlyzkoBase t ^ 2 := contDiff_odlyzkoBase.continuous.pow 2
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_odlyzkoBase.comp_left (g := fun z : ℝ ↦ z ^ 2) (by norm_num))
  have hint_sq_shift : Integrable fun t : ℝ ↦ odlyzkoBase (t - y) ^ 2 :=
    hint_sq.comp_sub_right y
  have hint2 : Integrable fun t : ℝ ↦ (odlyzkoBase t ^ 2 + odlyzkoBase (t - y) ^ 2) / 2 :=
    (hint_sq.add hint_sq_shift).div_const 2
  calc ∫ t : ℝ, odlyzkoBase t * odlyzkoBase (t - y)
      ≤ ∫ t : ℝ, (odlyzkoBase t ^ 2 + odlyzkoBase (t - y) ^ 2) / 2 := by
        refine integral_mono hint1 hint2 fun t ↦ ?_
        nlinarith [sq_nonneg (odlyzkoBase t - odlyzkoBase (t - y))]
    _ = ((∫ t : ℝ, odlyzkoBase t ^ 2) + ∫ t : ℝ, odlyzkoBase (t - y) ^ 2) / 2 := by
        rw [integral_div, integral_add hint_sq hint_sq_shift]
    _ = 1 := by
        rw [integral_sub_right_eq_self (fun t : ℝ ↦ odlyzkoBase t ^ 2) y,
          integral_odlyzkoBase_sq]
        norm_num

/-- Pointwise limit `odlyzkoBump T x → 1` as `T → ∞`. -/
theorem tendsto_odlyzkoBump (x : ℝ) :
    Tendsto (fun T : ℝ ↦ odlyzkoBump T x) atTop (𝓝 1) := by
  have hcont : ContinuousAt (odlyzkoBump 1) 0 :=
    (contDiff_odlyzkoBump one_pos).continuous.continuousAt
  have hdiv : Tendsto (fun T : ℝ ↦ x / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun T : ℝ ↦ odlyzkoBump 1 (x / T)) atTop (𝓝 (odlyzkoBump 1 0)) :=
    hcont.tendsto.comp hdiv
  rw [odlyzkoBump_zero one_pos] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (odlyzkoBump_eq_rescaled hT x).symm

/-- Uniform quadratic control near `0` for `1 - odlyzkoBump T x` across all `T ≥ 1`. -/
theorem one_sub_odlyzkoBump_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ x : ℝ,
      0 ≤ 1 - odlyzkoBump T x ∧ 1 - odlyzkoBump T x ≤ C * min (x ^ 2) 1 := by
  set φ : ℝ → ℝ := odlyzkoBump 1
  have hφ0 : φ 0 = 1 := odlyzkoBump_zero one_pos
  have hφneg : ∀ y : ℝ, φ (-y) = φ y := odlyzkoBump_neg 1
  have hφ_inf : ContDiff ℝ ∞ φ := contDiff_odlyzkoBump one_pos
  have hφ_supp : HasCompactSupport φ := hasCompactSupport_odlyzkoBump one_pos
  have hφ2 : ContDiff ℝ 2 φ := hφ_inf.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ_inf.of_le (by simp)
  have hd1_c1 : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hφ2).2.2
  have hd2_cont : Continuous (deriv (deriv φ)) := hd1_c1.continuous_deriv le_rfl
  have hd2_supp : HasCompactSupport (deriv (deriv φ)) := hφ_supp.deriv.deriv
  obtain ⟨M, hM⟩ := hd2_cont.bounded_above_of_compact_support hd2_supp
  have hM0 : 0 ≤ M := (norm_nonneg (deriv (deriv φ) 0)).trans (hM 0)
  have hd0 : deriv φ 0 = 0 := by
    have h1 : HasDerivAt φ (deriv φ 0) 0 := (hφ1.differentiable one_ne_zero 0).hasDerivAt
    have h1' : HasDerivAt φ (deriv φ 0) (-(0 : ℝ)) := by simpa using h1
    have hneg : HasDerivAt (fun y : ℝ ↦ φ (-y)) (deriv φ 0 * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) h1' (hasDerivAt_neg (0 : ℝ))
    have heq : (fun y : ℝ ↦ φ (-y)) = φ := funext hφneg
    rw [heq] at hneg
    have hu := h1.unique hneg
    linarith
  have hd_bound : ∀ s : ℝ, 0 ≤ s → ‖deriv φ s‖ ≤ M * s := by
    intro s hs
    have hFTC : ∫ u in (0 : ℝ)..s, deriv (deriv φ) u = deriv φ s - deriv φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hd1_c1.differentiable one_ne_zero u).hasDerivAt)
        (hd2_cont.intervalIntegrable 0 s)
    rw [hd0, sub_zero] at hFTC
    rw [← hFTC]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (C := M) fun u _ ↦ hM u
    rwa [sub_zero, abs_of_nonneg hs] at hle
  have hquad_nonneg : ∀ y : ℝ, 0 ≤ y → 1 - φ y ≤ (M / 2) * y ^ 2 := by
    intro y hy
    have hFTC : ∫ s in (0 : ℝ)..y, deriv φ s = φ y - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hφ1.differentiable one_ne_zero s).hasDerivAt)
        (hd1_c1.continuous.intervalIntegrable 0 y)
    have h1sub : 1 - φ y = -(∫ s in (0 : ℝ)..y, deriv φ s) := by
      rw [hFTC, hφ0]
      ring
    have hle_norm : 1 - φ y ≤ ‖∫ s in (0 : ℝ)..y, deriv φ s‖ := by
      rw [h1sub]
      calc -(∫ s in (0 : ℝ)..y, deriv φ s)
          ≤ |-(∫ s in (0 : ℝ)..y, deriv φ s)| := le_abs_self _
        _ = ‖∫ s in (0 : ℝ)..y, deriv φ s‖ := by rw [abs_neg, Real.norm_eq_abs]
    have hint_le : ‖∫ s in (0 : ℝ)..y, deriv φ s‖ ≤ ∫ s in (0 : ℝ)..y, M * s := by
      calc ‖∫ s in (0 : ℝ)..y, deriv φ s‖
          ≤ ∫ s in (0 : ℝ)..y, ‖deriv φ s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hy
        _ ≤ ∫ s in (0 : ℝ)..y, M * s :=
            intervalIntegral.integral_mono_on hy
              (hd1_c1.continuous.norm.intervalIntegrable 0 y)
              ((continuous_const.mul continuous_id).intervalIntegrable 0 y)
              fun s hs ↦ hd_bound s hs.1
    have hcalc : ∫ s in (0 : ℝ)..y, M * s = (M / 2) * y ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    linarith
  have hquad : ∀ y : ℝ, 1 - φ y ≤ (M / 2) * y ^ 2 := by
    intro y
    rcases le_total 0 y with hy | hy
    · exact hquad_nonneg y hy
    · have := hquad_nonneg (-y) (neg_nonneg.mpr hy)
      rwa [hφneg y, neg_sq] at this
  refine ⟨max (M / 2) 1, le_trans zero_le_one (le_max_right _ _), fun {T} hT x ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hnonneg : 0 ≤ 1 - odlyzkoBump T x := sub_nonneg.mpr (odlyzkoBump_le_one hTpos x)
  refine ⟨hnonneg, ?_⟩
  rw [odlyzkoBump_eq_rescaled hTpos]
  have hle1 : 1 - φ (x / T) ≤ 1 := by linarith [odlyzkoBump_nonneg one_pos (x / T)]
  have hle2 : 1 - φ (x / T) ≤ (M / 2) * (x / T) ^ 2 := hquad (x / T)
  have hsq : (x / T) ^ 2 ≤ x ^ 2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg x) (by nlinarith)
  have hle2' : 1 - φ (x / T) ≤ max (M / 2) 1 * x ^ 2 :=
    hle2.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)))
  have hle1' : 1 - φ (x / T) ≤ max (M / 2) 1 * 1 := by
    rw [mul_one]
    exact hle1.trans (le_max_right _ _)
  rw [mul_min_of_nonneg _ _ (le_trans zero_le_one (le_max_right _ _))]
  exact le_min hle2' hle1'

/-- The Fourier transform of `odlyzkoBump T` on `ℝ` is real and nonnegative everywhere. -/
theorem re_integral_odlyzkoBump_mul_exp_nonneg {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    0 ≤ (∫ x : ℝ, (odlyzkoBump T x : ℂ) * cexp (I * ξ * x)).re := by
  let u : ℝ → ℂ := fun t ↦ (odlyzkoSeed T t : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp (contDiff_odlyzkoSeed T).continuous
  have hus : HasCompactSupport u :=
    (hasCompactSupport_odlyzkoSeed hT).comp_left Complex.ofReal_zero
  set s : ℂ := 1 / 2 + I * ξ
  have hs : s.re = 1 / 2 := by simp [s]
  have heq : (∫ x : ℝ, (odlyzkoBump T x : ℂ) * cexp (I * ξ * x)) =
      bilatFourier (weilConv u (weilAdjoint u)) s := by
    unfold bilatFourier
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [odlyzkoBump, ofReal_realWeilConv]
    congr 2
    simp only [s]
    ring
  rw [heq, bilatFourier_weilConv_weilAdjoint hu hus hs, Complex.ofReal_re]
  positivity

/-- The cosine transform of `odlyzkoBump T` is nonnegative for every frequency `ξ : ℝ`. -/
theorem integral_odlyzkoBump_mul_cos_nonneg {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    0 ≤ ∫ x : ℝ, odlyzkoBump T x * Real.cos (ξ * x) := by
  have hint : Integrable fun x : ℝ ↦ (odlyzkoBump T x : ℂ) * cexp (I * ξ * x) :=
    ((Complex.continuous_ofReal.comp (contDiff_odlyzkoBump hT).continuous).mul
      (by fun_prop)).integrable_of_hasCompactSupport
      ((hasCompactSupport_odlyzkoBump hT).comp_left Complex.ofReal_zero).mul_right
  have hre : (∫ x : ℝ, (odlyzkoBump T x : ℂ) * cexp (I * ξ * x)).re =
      ∫ x : ℝ, odlyzkoBump T x * Real.cos (ξ * x) := by
    change Complex.reCLM (∫ x : ℝ, (odlyzkoBump T x : ℂ) * cexp (I * ξ * x)) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have harg : I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, Complex.sin_ofReal_re]
    ring
  rw [← hre]
  exact re_integral_odlyzkoBump_mul_exp_nonneg hT ξ

/-! ### Part 2: `sech` Fourier transform, `sechWeight`, and `odlyzkoKernel` positivity -/

/-- Unconditional critical-strip positive kernel
`odlyzkoKernel T x = odlyzkoBump T x / Real.cosh (x / 2)`. -/
noncomputable def odlyzkoKernel (T : ℝ) (x : ℝ) : ℝ :=
  odlyzkoBump T x / Real.cosh (x / 2)

/-- Positive integrable spectral weight
`sechWeight δ u = cos(π δ) cosh(π u) / (sinh(π u)² + cos(π δ)²)` for `|δ| < 1/2`. -/
noncomputable def sechWeight (δ u : ℝ) : ℝ :=
  Real.cos (Real.pi * δ) * Real.cosh (Real.pi * u) /
    (Real.sinh (Real.pi * u) ^ 2 + Real.cos (Real.pi * δ) ^ 2)

theorem contDiff_odlyzkoKernel {T : ℝ} (hT : 0 < T) : ContDiff ℝ ∞ (odlyzkoKernel T) := by
  have hcosh : ContDiff ℝ ∞ fun x : ℝ ↦ Real.cosh (x / 2) := by
    have heq : (fun x : ℝ ↦ Real.cosh (x / 2)) =
        fun x : ℝ ↦ (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 := by
      ext x; exact Real.cosh_eq (x / 2)
    rw [heq]
    exact ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).add
      (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)).div_const 2
  exact (contDiff_odlyzkoBump hT).div hcosh fun x ↦ (Real.cosh_pos (x / 2)).ne'

theorem hasCompactSupport_odlyzkoKernel {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (odlyzkoKernel T) := by
  have heq : odlyzkoKernel T = fun x ↦ odlyzkoBump T x * (Real.cosh (x / 2))⁻¹ := by
    ext x
    simp [odlyzkoKernel, div_eq_mul_inv]
  rw [heq]
  exact (hasCompactSupport_odlyzkoBump hT).mul_right

theorem odlyzkoKernel_neg (T : ℝ) (x : ℝ) : odlyzkoKernel T (-x) = odlyzkoKernel T x := by
  simp only [odlyzkoKernel, odlyzkoBump_neg, neg_div, Real.cosh_neg]

theorem odlyzkoKernel_nonneg {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 ≤ odlyzkoKernel T x :=
  div_nonneg (odlyzkoBump_nonneg hT x) (Real.cosh_pos _).le

theorem odlyzkoKernel_zero {T : ℝ} (hT : 0 < T) : odlyzkoKernel T 0 = 1 := by
  simp [odlyzkoKernel, odlyzkoBump_zero hT]

theorem odlyzkoKernel_le_inv_cosh {T : ℝ} (hT : 0 < T) (x : ℝ) :
    odlyzkoKernel T x ≤ 1 / Real.cosh (x / 2) :=
  div_le_div_of_nonneg_right (odlyzkoBump_le_one hT x) (Real.cosh_pos _).le

theorem tendsto_odlyzkoKernel (x : ℝ) :
    Tendsto (fun T : ℝ ↦ odlyzkoKernel T x) atTop (𝓝 (1 / Real.cosh (x / 2))) :=
  (tendsto_odlyzkoBump x).div_const (Real.cosh (x / 2))

private lemma abs_sinh_eq_sinh_abs (a : ℝ) : |Real.sinh a| = Real.sinh |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ha)]
  · rw [abs_of_nonpos ha, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr ha)]

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have heq : Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 := by
    ext t; exact Real.sinh_eq t
  rw [heq]
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp t - Real.exp (-t)) atTop atTop := by
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp t + -Real.exp (-t)) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_add
        ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)
    simpa [sub_eq_add_neg] using h2
  exact h1.atTop_div_const two_pos

private lemma complex_cosh_add_mul_I (a b : ℝ) :
    Complex.cosh ((a : ℂ) + (b : ℂ) * I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * I := by
  rw [Complex.cosh, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
    show -((a : ℂ) + (b : ℂ) * I) = ((-a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I by
      push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

private lemma normSq_cosh_add_mul_I (a b : ℝ) :
    Complex.normSq (Complex.cosh ((a : ℂ) + (b : ℂ) * I)) =
      Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  rw [complex_cosh_add_mul_I]
  have hre : ((((Real.cosh a * Real.cos b : ℝ) : ℂ) +
      ((Real.sinh a * Real.sin b : ℝ) : ℂ) * I)).re = Real.cosh a * Real.cos b := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
  have him : ((((Real.cosh a * Real.cos b : ℝ) : ℂ) +
      ((Real.sinh a * Real.sin b : ℝ) : ℂ) * I)).im = Real.sinh a * Real.sin b := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
  rw [Complex.normSq_apply, hre, him]
  have h1 := Real.cosh_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  nlinarith

private lemma abs_sinh_le_norm_cosh (a b : ℝ) :
    |Real.sinh a| ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsq : |Real.sinh a| ^ 2 ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, Complex.sq_norm, normSq_cosh_add_mul_I]
    linarith [sq_nonneg (Real.cos b)]
  nlinarith [abs_nonneg (Real.sinh a), norm_nonneg (Complex.cosh ((a : ℂ) + (b : ℂ) * I))]

private lemma abs_cos_le_norm_cosh (a b : ℝ) :
    |Real.cos b| ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsq : |Real.cos b| ^ 2 ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, Complex.sq_norm, normSq_cosh_add_mul_I]
    linarith [sq_nonneg (Real.sinh a)]
  nlinarith [abs_nonneg (Real.cos b), norm_nonneg (Complex.cosh ((a : ℂ) + (b : ℂ) * I))]

private lemma cos_pi_mul_pos {δ : ℝ} (hδ : |δ| < 1 / 2) : 0 < Real.cos (Real.pi * δ) := by
  refine Real.cos_pos_of_mem_Ioo ?_
  rw [abs_lt] at hδ
  constructor <;> nlinarith [Real.pi_pos]

private lemma cosh_pi_mul_ne_zero_of_abs_im_lt_half {z : ℂ} (hz : |z.im| < 1 / 2) :
    Complex.cosh (Real.pi * z) ≠ 0 := by
  have heq : (Real.pi : ℂ) * z =
      ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [heq]
  have hpos : 0 < ‖Complex.cosh (((Real.pi * z.re : ℝ) : ℂ) +
      ((Real.pi * z.im : ℝ) : ℂ) * I)‖ := by
    have hc : 0 < Real.cos (Real.pi * z.im) := cos_pi_mul_pos hz
    exact lt_of_lt_of_le (by rwa [abs_of_pos hc]) (abs_cos_le_norm_cosh _ _)
  exact norm_pos_iff.mp hpos

private lemma cosh_pi_mul_ne_zero_of_im_Icc_ne {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ 1)
    (hne : z ≠ I / 2) : Complex.cosh (Real.pi * z) ≠ 0 := by
  have heq : (Real.pi : ℂ) * z =
      ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [heq]
  intro hzero
  have hns : Real.sinh (Real.pi * z.re) ^ 2 + Real.cos (Real.pi * z.im) ^ 2 = 0 := by
    rw [← normSq_cosh_add_mul_I, hzero, map_zero]
  have hsinh0 : Real.sinh (Real.pi * z.re) = 0 := by
    nlinarith [sq_nonneg (Real.sinh (Real.pi * z.re)), sq_nonneg (Real.cos (Real.pi * z.im))]
  have hcos0 : Real.cos (Real.pi * z.im) = 0 := by
    nlinarith [sq_nonneg (Real.sinh (Real.pi * z.re)), sq_nonneg (Real.cos (Real.pi * z.im))]
  have hre0 : z.re = 0 := by
    have hexp_eq : Real.exp (Real.pi * z.re) = Real.exp (-(Real.pi * z.re)) := by
      rw [Real.sinh_eq] at hsinh0
      linarith
    have hmul0 : Real.pi * z.re = 0 := by linarith [Real.exp_injective hexp_eq]
    exact (mul_eq_zero.mp hmul0).resolve_left Real.pi_ne_zero
  have him : z.im = 1 / 2 := by
    by_contra hne_half
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · have hpos : 0 < Real.cos (Real.pi * z.im) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      linarith
    · have hneg : Real.cos (Real.pi * z.im) < 0 := by
        have := Real.cos_pos_of_mem_Ioo (x := Real.pi - Real.pi * z.im)
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        rw [Real.cos_pi_sub] at this
        linarith
      linarith
  apply hne
  apply Complex.ext <;> simp [hre0, him]

private lemma integrable_exp_div_cosh_pi_shift {δ : ℝ} (hδ : |δ| < 1 / 2) (x : ℝ) :
    Integrable fun u : ℝ ↦
      cexp (I * (u : ℂ) * (x : ℂ)) /
        Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) := by
  have hc0 : 0 < Real.cos (Real.pi * δ) := cos_pi_mul_pos hδ
  have hcont : Continuous fun u : ℝ ↦
      cexp (I * (u : ℂ) * (x : ℂ)) /
        Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
    have hz : |((u : ℂ) + I * (δ : ℂ)).im| < 1 / 2 := by simpa using hδ
    exact cosh_pi_mul_ne_zero_of_abs_im_lt_half hz
  set M : ℝ := max (2 * Real.exp Real.pi) (1 / Real.cos (Real.pi * δ))
  have hint_exp : Integrable fun u : ℝ ↦ Real.exp (-Real.pi * |u|) := by
    have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.pi * |u|)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) 0).congr_fun
        (fun u hu ↦ by rw [abs_of_pos (mem_Ioi.mp hu)]) measurableSet_Ioi
    have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.pi * |u|)) (Iic 0) :=
      (integrableOn_exp_mul_Iic Real.pi_pos 0).congr_fun
        (fun u hu ↦ by rw [abs_of_nonpos (mem_Iic.mp hu), mul_neg, neg_mul, neg_neg])
        measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  refine (hint_exp.const_mul (M * Real.exp Real.pi)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hnum : ‖cexp (I * (u : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have : (I * (u : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero]
  have harg : (Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ)) =
      ((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [norm_div, hnum, harg]
  by_cases hu : 1 ≤ |u|
  · have hsinh : (Real.exp (Real.pi * |u|) / 4) ≤ |Real.sinh (Real.pi * u)| := by
      have hpos : Real.pi ≤ Real.pi * |u| := by nlinarith [Real.pi_pos]
      have h1 : Real.exp (-(Real.pi * |u|)) ≤ Real.exp (Real.pi * |u|) / 2 := by
        have he2 : 2 ≤ Real.exp (2 * (Real.pi * |u|)) := by
          linarith [Real.add_one_le_exp (2 * (Real.pi * |u|)), Real.pi_gt_three]
        rw [Real.exp_neg]
        have hpos_e : 0 < Real.exp (Real.pi * |u|) := Real.exp_pos _
        rw [le_div_iff₀ two_pos, inv_mul_le_iff₀ hpos_e, ← Real.exp_add,
          show Real.pi * |u| + Real.pi * |u| = 2 * (Real.pi * |u|) by ring]
        exact he2
      have habs : |Real.sinh (Real.pi * u)| = Real.sinh (Real.pi * |u|) := by
        rw [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos Real.pi_pos]
      rw [habs, Real.sinh_eq]
      linarith
    have hden : Real.exp (Real.pi * |u|) / 4 ≤
        ‖Complex.cosh (((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I)‖ :=
      hsinh.trans (abs_sinh_le_norm_cosh _ _)
    have hdiv_le : 1 / ‖Complex.cosh (((Real.pi * u : ℝ) : ℂ) +
        ((Real.pi * δ : ℝ) : ℂ) * I)‖ ≤ 4 * Real.exp (-Real.pi * |u|) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
      calc (1 : ℝ) = 4 * Real.exp (-Real.pi * |u|) * (Real.exp (Real.pi * |u|) / 4) := by
            rw [neg_mul, Real.exp_neg]
            field_simp
        _ ≤ 4 * Real.exp (-Real.pi * |u|) *
            ‖Complex.cosh (((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_left hden (by positivity)
    have hM4 : 4 ≤ M * Real.exp Real.pi := by
      have h2 : 2 * Real.exp Real.pi ≤ M := le_max_left _ _
      have he : 2 ≤ Real.exp Real.pi := by
        linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]
      nlinarith
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right hM4 (Real.exp_pos _).le)
  · push Not at hu
    have hden : Real.cos (Real.pi * δ) ≤
        ‖Complex.cosh (((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I)‖ := by
      simpa [abs_of_pos hc0] using abs_cos_le_norm_cosh (Real.pi * u) (Real.pi * δ)
    have h1 : 1 / ‖Complex.cosh (((Real.pi * u : ℝ) : ℂ) +
        ((Real.pi * δ : ℝ) : ℂ) * I)‖ ≤ 1 / Real.cos (Real.pi * δ) :=
      one_div_le_one_div_of_le hc0 hden
    have h2 : 1 ≤ Real.exp Real.pi * Real.exp (-Real.pi * |u|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc 1 / ‖Complex.cosh (((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I)‖
        ≤ 1 / Real.cos (Real.pi * δ) := h1
      _ ≤ M := le_max_right _ _
      _ ≤ M * (Real.exp Real.pi * Real.exp (-Real.pi * |u|)) :=
        le_mul_of_one_le_right (le_trans (by positivity) (le_max_right _ _)) h2
      _ = M * Real.exp Real.pi * Real.exp (-Real.pi * |u|) := by ring

private lemma tendsto_sinh_sub_id_div_sq :
    Tendsto (fun w : ℂ ↦ (Complex.sinh w - w) / w ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun w : ℂ ↦ (4 / 18 : ℝ) * ‖w‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with w hw hball
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hw0 : w ≠ 0 := hw
    have hb1 := Complex.exp_bound (x := w) hball (n := 3) (by norm_num)
    have hb2 := Complex.exp_bound (x := -w) (by simpa using hball) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hb1 hb2
    norm_num [Nat.factorial] at hb1 hb2
    have hsub : 2 * (Complex.sinh w - w) =
        (cexp w - (1 + w + w ^ 2 / 2)) - (cexp (-w) - (1 + -w + w ^ 2 / 2)) := by
      rw [Complex.sinh]
      ring
    have hnorm : ‖2 * (Complex.sinh w - w)‖ ≤ ‖w‖ ^ 3 * (2 / 9) + ‖w‖ ^ 3 * (2 / 9) :=
      hsub ▸ (norm_sub_le _ _).trans (add_le_add hb1 hb2)
    rw [norm_mul, Complex.norm_ofNat] at hnorm
    have hsw : ‖Complex.sinh w - w‖ ≤ (4 / 18 : ℝ) * ‖w‖ ^ 3 := by linarith
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw0) 2)]
    calc ‖Complex.sinh w - w‖ ≤ (4 / 18 : ℝ) * ‖w‖ ^ 3 := hsw
      _ = (4 / 18 : ℝ) * ‖w‖ * ‖w‖ ^ 2 := by ring
  · simpa using ((continuous_norm.tendsto (0 : ℂ)).const_mul (4 / 18 : ℝ)).mono_left
      nhdsWithin_le_nhds

private lemma tendsto_sinh_div_id :
    Tendsto (fun w : ℂ ↦ Complex.sinh w / w) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Complex.sinh 1 0 := by simpa using Complex.hasDerivAt_sinh 0
  have h := hd.tendsto_slope_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w _
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Elementary `sech` Fourier transform:
`∫ u : ℝ, exp(I * u * x) / cosh(π * u) = 1 / cosh(x / 2)`. -/
theorem integral_exp_div_cosh_pi (x : ℝ) :
    ∫ u : ℝ, cexp (I * (u : ℂ) * (x : ℂ)) / Complex.cosh ((Real.pi : ℂ) * (u : ℂ)) =
      ((1 / Real.cosh (x / 2) : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ cexp (I * z * (x : ℂ)) / Complex.cosh ((Real.pi : ℂ) * z)
  let r : ℂ := -I * cexp (-((x : ℂ) / 2)) / (Real.pi : ℂ)
  let p : ℂ → ℂ := fun z ↦ 1 / (z - I / 2)
  let g : ℂ → ℂ := fun z ↦
    if z = I / 2 then (x : ℂ) * cexp (-((x : ℂ) / 2)) / (Real.pi : ℂ) else f z - r * p z
  -- Step 1: Continuity of `g` at the removable pole `I / 2`.
  have hg_cont_pole : ContinuousAt g (I / 2) := by
    rw [continuousAt_iff_punctured_nhds]
    have hshift : Tendsto (fun h : ℂ ↦ g (I / 2 + h)) (𝓝[≠] 0) (𝓝 (g (I / 2))) := by
      have h1 : Tendsto (fun h : ℂ ↦ (cexp (I * h * (x : ℂ)) - 1) / h)
          (𝓝[≠] 0) (𝓝 (I * (x : ℂ))) := by
        have hd : HasDerivAt (fun h : ℂ ↦ cexp (I * h * (x : ℂ))) (I * (x : ℂ)) 0 := by
          have hlin : HasDerivAt (fun h : ℂ ↦ I * h * (x : ℂ)) (I * (x : ℂ)) 0 := by
            have := ((hasDerivAt_id (0 : ℂ)).const_mul I).mul_const (x : ℂ)
            simpa using this
          simpa using hlin.cexp
        have ht := hd.tendsto_slope_zero
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        simp [smul_eq_mul, div_eq_inv_mul]
      have hpi : Tendsto (fun h : ℂ ↦ (Real.pi : ℂ) * h) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (Real.pi : ℂ)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hh
      have hsinh_inv : Tendsto (fun h : ℂ ↦ ((Real.pi : ℂ) * h) /
          Complex.sinh ((Real.pi : ℂ) * h)) (𝓝[≠] 0) (𝓝 1) := by
        have := (tendsto_sinh_div_id.comp hpi).inv₀ one_ne_zero
        simpa [inv_div] using this
      have hterm1 : Tendsto (fun h : ℂ ↦
          ((cexp (I * h * (x : ℂ)) - 1) / h) *
            (((Real.pi : ℂ) * h) / Complex.sinh ((Real.pi : ℂ) * h)) / (Real.pi : ℂ))
          (𝓝[≠] 0) (𝓝 (I * (x : ℂ) * 1 / (Real.pi : ℂ))) :=
        (h1.mul hsinh_inv).div_const (Real.pi : ℂ)
      have hterm2 : Tendsto (fun h : ℂ ↦
          -((Complex.sinh ((Real.pi : ℂ) * h) - (Real.pi : ℂ) * h) /
              ((Real.pi : ℂ) * h) ^ 2) *
            (((Real.pi : ℂ) * h) / Complex.sinh ((Real.pi : ℂ) * h)))
          (𝓝[≠] 0) (𝓝 (-0 * 1)) :=
        ((tendsto_sinh_sub_id_div_sq.comp hpi).neg).mul hsinh_inv
      have hsum := (hterm1.add hterm2).const_mul (-I * cexp (-((x : ℂ) / 2)))
      have hval : (-I * cexp (-((x : ℂ) / 2))) *
          (I * (x : ℂ) * 1 / (Real.pi : ℂ) + -0 * 1) = g (I / 2) := by
        simp only [g, ↓reduceIte, neg_zero, add_zero, mul_one]
        have hI2 : (-I) * I = (1 : ℂ) := by simp
        calc (-I * cexp (-((x : ℂ) / 2))) * (I * (x : ℂ) / (Real.pi : ℂ))
            = ((-I) * I) * (x : ℂ) * cexp (-((x : ℂ) / 2)) / (Real.pi : ℂ) := by ring
          _ = (x : ℂ) * cexp (-((x : ℂ) / 2)) / (Real.pi : ℂ) := by rw [hI2, one_mul]
      rw [hval] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with h hh hball
      have hh0 : h ≠ 0 := hh
      have hne : I / 2 + h ≠ I / 2 := by intro heq; exact hh0 (by linear_combination heq)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hcosh : Complex.cosh ((Real.pi : ℂ) * (I / 2 + h)) =
          I * Complex.sinh ((Real.pi : ℂ) * h) := by
        have harg : (Real.pi : ℂ) * (I / 2 + h) =
            (Real.pi : ℂ) * h + (Real.pi : ℂ) / 2 * I := by
          ring
        rw [harg, Complex.cosh, Complex.sinh, Complex.exp_add,
          show -((Real.pi : ℂ) * h + (Real.pi : ℂ) / 2 * I) =
            -((Real.pi : ℂ) * h) + -((Real.pi : ℂ) / 2) * I by ring,
          Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I]
        rw [show ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          show -(((Real.pi / 2 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
        push_cast
        ring
      have hsinh_ne : Complex.sinh ((Real.pi : ℂ) * h) ≠ 0 := by
        have hch_ne : Complex.cosh ((Real.pi : ℂ) * (I / 2 + h)) ≠ 0 := by
          rw [Metric.mem_ball, dist_zero_right] at hball
          have him_lt : |h.im| < 1 / 2 := (Complex.abs_im_le_norm h).trans_lt hball
          rw [abs_lt] at him_lt
          refine cosh_pi_mul_ne_zero_of_im_Icc_ne ?_ ?_ hne
          · simp only [add_im, div_ofNat_im, I_im]; linarith
          · simp only [add_im, div_ofNat_im, I_im]; linarith
        intro hs0
        exact hch_ne (by rw [hcosh, hs0, mul_zero])
      have hexp : cexp (I * (I / 2 + h) * (x : ℂ)) =
          cexp (-((x : ℂ) / 2)) * cexp (I * h * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination (x : ℂ) / 2 * hI2
      simp only [g, hne, ↓reduceIte, f, r, p, add_sub_cancel_left, hcosh, hexp]
      have hI_ne : I ≠ 0 := Complex.I_ne_zero
      have hLHS_s : -I * cexp (-((x : ℂ) / 2)) *
          ((cexp (I * h * (x : ℂ)) - 1) / h *
              ((Real.pi : ℂ) * h / Complex.sinh ((Real.pi : ℂ) * h)) / (Real.pi : ℂ) +
            -((Complex.sinh ((Real.pi : ℂ) * h) - (Real.pi : ℂ) * h) /
                ((Real.pi : ℂ) * h) ^ 2) *
              ((Real.pi : ℂ) * h / Complex.sinh ((Real.pi : ℂ) * h))) =
          -I * cexp (-((x : ℂ) / 2)) *
            (cexp (I * h * (x : ℂ)) / Complex.sinh ((Real.pi : ℂ) * h) -
              1 / ((Real.pi : ℂ) * h)) := by
        have hsinh_ne' : Complex.sinh (h * (Real.pi : ℂ)) ≠ 0 := by rwa [mul_comm]
        field_simp [hh0, hpi_ne, hsinh_ne, hsinh_ne']
        ring
      rw [hLHS_s]
      have hinvI : (1 : ℂ) / I = -I := by
        rw [div_eq_iff hI_ne]
        simp
      have hRHS_s : cexp (-((x : ℂ) / 2)) * cexp (I * h * (x : ℂ)) /
          (I * Complex.sinh ((Real.pi : ℂ) * h)) -
          -I * cexp (-((x : ℂ) / 2)) / (Real.pi : ℂ) * (1 / h) =
          -I * cexp (-((x : ℂ) / 2)) *
            (cexp (I * h * (x : ℂ)) / Complex.sinh ((Real.pi : ℂ) * h) -
              1 / ((Real.pi : ℂ) * h)) := by
        calc cexp (-((x : ℂ) / 2)) * cexp (I * h * (x : ℂ)) /
              (I * Complex.sinh ((Real.pi : ℂ) * h)) -
              -I * cexp (-((x : ℂ) / 2)) / (Real.pi : ℂ) * (1 / h)
            = ((1 : ℂ) / I) * (cexp (-((x : ℂ) / 2)) * cexp (I * h * (x : ℂ)) /
                Complex.sinh ((Real.pi : ℂ) * h)) -
              -I * cexp (-((x : ℂ) / 2)) / ((Real.pi : ℂ) * h) := by ring
          _ = -I * cexp (-((x : ℂ) / 2)) *
              (cexp (I * h * (x : ℂ)) / Complex.sinh ((Real.pi : ℂ) * h) -
                1 / ((Real.pi : ℂ) * h)) := by rw [hinvI]; ring
      exact hRHS_s.symm
    have hmap : Tendsto (fun z : ℂ ↦ z - I / 2) (𝓝[≠] (I / 2)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((tendsto_id (x := 𝓝 (I / 2 : ℂ))).sub_const (I / 2)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact sub_ne_zero.mpr hz
    have hcomp := hshift.comp hmap
    simpa [Function.comp_def, add_sub_cancel] using hcomp
  -- Step 2: Cauchy-Goursat on `[-R, R] × [0, 1]` for every `R > 0`.
  have hrect : ∀ R : ℝ, 0 < R →
      ((∫ t in (-R)..R, f (t : ℂ)) - (∫ t in (-R)..R, f ((t : ℂ) + I)) +
        I • (∫ y in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I))) =
      r * ((∫ t in (-R)..R, p (t : ℂ)) - (∫ t in (-R)..R, p ((t : ℂ) + I)) +
        I • (∫ y in (0 : ℝ)..1, p ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..1, p ((-R : ℂ) + (y : ℂ) * I))) := by
    intro R hR
    have hg_diff : ∀ z ∈ (Ioo (-R) R ×ℂ Ioo (0 : ℝ) 1) \ {I / 2},
        DifferentiableAt ℂ g z := by
      intro z ⟨hz_rect, hz_ne⟩
      have hne : z ≠ I / 2 := hz_ne
      have hcosh_ne : Complex.cosh ((Real.pi : ℂ) * z) ≠ 0 :=
        cosh_pi_mul_ne_zero_of_im_Icc_ne hz_rect.2.1.le hz_rect.2.2.le hne
      have hfd : DifferentiableAt ℂ (fun w ↦ f w - r * p w) z := by
        have hcosh_diff : DifferentiableAt ℂ (fun w ↦ Complex.cosh ((Real.pi : ℂ) * w)) z :=
          (Complex.hasDerivAt_cosh _).differentiableAt.comp z
            (differentiableAt_id.const_mul (Real.pi : ℂ))
        have h1 : DifferentiableAt ℂ f z :=
          ((differentiableAt_id.const_mul I).mul_const (x : ℂ)).cexp.div hcosh_diff hcosh_ne
        have h2 : DifferentiableAt ℂ p z :=
          differentiableAt_const _ |>.div (differentiableAt_id.sub (differentiableAt_const _))
            (sub_ne_zero.mpr hne)
        exact h1.sub (h2.const_mul r)
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [g, hw]
    have hg_cont : ContinuousOn g (uIcc (-R) R ×ℂ uIcc (0 : ℝ) 1) := by
      intro z hz
      by_cases hzeq : z = I / 2
      · rw [hzeq]
        exact hg_cont_pole.continuousWithinAt
      · have him : z.im ∈ Icc (0 : ℝ) 1 := by
          simpa [uIcc_of_le zero_le_one] using hz.2
        have hcosh_ne : Complex.cosh ((Real.pi : ℂ) * z) ≠ 0 :=
          cosh_pi_mul_ne_zero_of_im_Icc_ne him.1 him.2 hzeq
        have hfc : ContinuousAt (fun w ↦ f w - r * p w) z := by
          have h1 : ContinuousAt f z :=
            (Continuous.continuousAt (by fun_prop)).div
              (Continuous.continuousAt (by fun_prop)) hcosh_ne
          have h2 : ContinuousAt p z :=
            continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hzeq)
          exact h1.sub (continuousAt_const.mul h2)
        have hga : ContinuousAt g z := by
          refine hfc.congr ?_
          filter_upwards [isOpen_ne.mem_nhds hzeq] with w hw
          simp [g, hw]
        exact hga.continuousWithinAt
    have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g (⟨-R, 0⟩ : ℂ) (⟨R, 1⟩ : ℂ) {I / 2} (Set.countable_singleton _)
      (by simpa [min_eq_left (by linarith : -R ≤ R), max_eq_right (by linarith : -R ≤ R)]
        using hg_cont)
      (by simpa [min_eq_left (by linarith : -R ≤ R), max_eq_right (by linarith : -R ≤ R),
        min_eq_left zero_le_one, max_eq_right zero_le_one] using hg_diff)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
      Complex.ofReal_neg] at hCG
    have hbot : ∫ t in (-R)..R, g (t : ℂ) =
        (∫ t in (-R)..R, f (t : ℂ)) - r * (∫ t in (-R)..R, p (t : ℂ)) := by
      have heq : ∀ t : ℝ, g (t : ℂ) = f (t : ℂ) - r * p (t : ℂ) := fun t ↦ by
        have hne : (t : ℂ) ≠ I / 2 := fun h ↦ by
          have := congrArg Complex.im h; simp at this
        simp [g, hne]
      simp_rw [heq]
      have hf_i : IntervalIntegrable (fun t : ℝ ↦ f (t : ℂ)) volume (-R) R :=
        (Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
          cosh_pi_mul_ne_zero_of_abs_im_lt_half (by simp)) (-R) R)
      have hp_i : IntervalIntegrable (fun t : ℝ ↦ r * p (t : ℂ)) volume (-R) R :=
        (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.div
          (Complex.continuous_ofReal.sub continuous_const) fun t ↦ sub_ne_zero.mpr (fun h ↦ by
            have := congrArg Complex.im h; simp at this))) (-R) R)
      rw [intervalIntegral.integral_sub hf_i hp_i, intervalIntegral.integral_const_mul]
    have htop : ∫ t in (-R)..R, g ((t : ℂ) + I) =
        (∫ t in (-R)..R, f ((t : ℂ) + I)) - r * (∫ t in (-R)..R, p ((t : ℂ) + I)) := by
      have heq : ∀ t : ℝ, g ((t : ℂ) + I) =
          f ((t : ℂ) + I) - r * p ((t : ℂ) + I) := fun t ↦ by
        have hne : (t : ℂ) + I ≠ I / 2 := fun h ↦ by
          have := congrArg Complex.im h; simp at this
        simp [g, hne]
      simp_rw [heq]
      have hf_i : IntervalIntegrable (fun t : ℝ ↦ f ((t : ℂ) + I)) volume (-R) R :=
        (Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
          cosh_pi_mul_ne_zero_of_im_Icc_ne (by simp) (by simp) (fun h ↦ by
            have := congrArg Complex.im h; simp at this)) (-R) R)
      have hp_i : IntervalIntegrable (fun t : ℝ ↦ r * p ((t : ℂ) + I)) volume (-R) R :=
        (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.div
          ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun t ↦
            sub_ne_zero.mpr (fun h ↦ by
              have := congrArg Complex.im h; simp at this))) (-R) R)
      rw [intervalIntegral.integral_sub hf_i hp_i, intervalIntegral.integral_const_mul]
    have hright : ∫ y in (0 : ℝ)..1, g ((R : ℂ) + (y : ℂ) * I) =
        (∫ y in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
          r * (∫ y in (0 : ℝ)..1, p ((R : ℂ) + (y : ℂ) * I)) := by
      have heq : ∀ y : ℝ, g ((R : ℂ) + (y : ℂ) * I) =
          f ((R : ℂ) + (y : ℂ) * I) - r * p ((R : ℂ) + (y : ℂ) * I) := fun y ↦ by
        have hne : (R : ℂ) + (y : ℂ) * I ≠ I / 2 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        simp [g, hne]
      simp_rw [heq]
      have hf_i :
          IntervalIntegrable (fun y : ℝ ↦ f ((R : ℂ) + (y : ℂ) * I)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Continuous.continuousOn (f := fun y : ℝ ↦
            cexp (I * ((R : ℂ) + (y : ℂ) * I) * (x : ℂ))) (by fun_prop)).div
          (Continuous.continuousOn (f := fun y : ℝ ↦
            Complex.cosh ((Real.pi : ℂ) * ((R : ℂ) + (y : ℂ) * I))) (by fun_prop)) ?_
        intro y hy
        rw [uIcc_of_le zero_le_one] at hy
        exact cosh_pi_mul_ne_zero_of_im_Icc_ne (by simp [hy.1]) (by simp [hy.2]) (fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith)
      have hp_i :
          IntervalIntegrable (fun y : ℝ ↦ r * p ((R : ℂ) + (y : ℂ) * I)) volume 0 1 :=
        (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const) fun y ↦ sub_ne_zero.mpr (fun h ↦ by
            have := congrArg Complex.re h; simp at this; linarith))) 0 1)
      rw [intervalIntegral.integral_sub hf_i hp_i, intervalIntegral.integral_const_mul]
    have hleft : ∫ y in (0 : ℝ)..1, g ((-R : ℂ) + (y : ℂ) * I) =
        (∫ y in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)) -
          r * (∫ y in (0 : ℝ)..1, p ((-R : ℂ) + (y : ℂ) * I)) := by
      have heq : ∀ y : ℝ, g ((-R : ℂ) + (y : ℂ) * I) =
          f ((-R : ℂ) + (y : ℂ) * I) - r * p ((-R : ℂ) + (y : ℂ) * I) := fun y ↦ by
        have hne : (-R : ℂ) + (y : ℂ) * I ≠ I / 2 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        simp [g, hne]
      simp_rw [heq]
      have hf_i :
          IntervalIntegrable (fun y : ℝ ↦ f ((-R : ℂ) + (y : ℂ) * I)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Continuous.continuousOn (f := fun y : ℝ ↦
            cexp (I * ((-R : ℂ) + (y : ℂ) * I) * (x : ℂ))) (by fun_prop)).div
          (Continuous.continuousOn (f := fun y : ℝ ↦
            Complex.cosh ((Real.pi : ℂ) * ((-R : ℂ) + (y : ℂ) * I))) (by fun_prop)) ?_
        intro y hy
        rw [uIcc_of_le zero_le_one] at hy
        exact cosh_pi_mul_ne_zero_of_im_Icc_ne (by simp [hy.1]) (by simp [hy.2]) (fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith)
      have hp_i :
          IntervalIntegrable (fun y : ℝ ↦ r * p ((-R : ℂ) + (y : ℂ) * I)) volume 0 1 :=
        (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const) fun y ↦ sub_ne_zero.mpr (fun h ↦ by
            have := congrArg Complex.re h; simp at this; linarith))) 0 1)
      rw [intervalIntegral.integral_sub hf_i hp_i, intervalIntegral.integral_const_mul]
    rw [hbot, htop, hright, hleft] at hCG
    simp only [smul_eq_mul] at hCG ⊢
    linear_combination hCG
  -- Step 3: Limit of LHS as `R → ∞`.
  have hf_int : Integrable fun t : ℝ ↦ f (t : ℂ) := by
    have h0 := integrable_exp_div_cosh_pi_shift (δ := 0) (by norm_num) x
    simpa [f] using h0
  have hf_top : ∀ t : ℝ, f ((t : ℂ) + I) = -cexp (-(x : ℂ)) * f (t : ℂ) := by
    intro t
    have hcosh_shift : Complex.cosh ((Real.pi : ℂ) * ((t : ℂ) + I)) =
        -Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) := by
      have harg : (Real.pi : ℂ) * ((t : ℂ) + I) =
          ((Real.pi * t : ℝ) : ℂ) + ((Real.pi : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, complex_cosh_add_mul_I, Real.cos_pi, Real.sin_pi]
      have harg0 : (Real.pi : ℂ) * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) := by push_cast; ring
      rw [harg0, ← Complex.ofReal_cosh]
      push_cast
      ring
    have hexp_shift : cexp (I * ((t : ℂ) + I) * (x : ℂ)) =
        cexp (-(x : ℂ)) * cexp (I * (t : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination (x : ℂ) * hI2
    simp only [f, hcosh_shift, hexp_shift]
    ring
  have hf_hor : Tendsto (fun R : ℝ ↦
      (∫ t in (-R)..R, f (t : ℂ)) - ∫ t in (-R)..R, f ((t : ℂ) + I))
      atTop (𝓝 ((1 + cexp (-(x : ℂ))) * ∫ t : ℝ, f (t : ℂ))) := by
    have hlim := (MeasureTheory.intervalIntegral_tendsto_integral hf_int
      tendsto_neg_atTop_atBot tendsto_id).const_mul (1 + cexp (-(x : ℂ)))
    refine hlim.congr fun R ↦ ?_
    simp_rw [hf_top, intervalIntegral.integral_const_mul, id_eq]
    ring
  have hf_vert : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..1, f (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ Real.exp |x| / Real.sinh (Real.pi * R)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp |x| /
        Real.sinh (Real.pi * R)) fun y hy ↦ ?_).trans (by simp)
      rw [uIoc_of_le zero_le_one] at hy
      have hnum :
          ‖cexp (I * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) * (x : ℂ))‖ ≤
            Real.exp |x| := by
        rw [Complex.norm_exp]
        have hre : (I * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) * (x : ℂ)).re = -y * x := by
          simp
        rw [hre]
        exact Real.exp_le_exp.mpr (by
          have h1 : -y * x ≤ |-y * x| := le_abs_self _
          have h2 : |-y * x| = y * |x| := by rw [abs_mul, abs_neg, abs_of_pos hy.1]
          have h3 : y * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hy.2 (abs_nonneg x)
          linarith)
      have harg : (Real.pi : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) =
          ((Real.pi * (sgn * R) : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
        push_cast; ring
      have hden : Real.sinh (Real.pi * R) ≤
          ‖Complex.cosh ((Real.pi : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
        rw [harg]
        have habs : |Real.sinh (Real.pi * (sgn * R))| = Real.sinh (Real.pi * R) := by
          rw [abs_sinh_eq_sinh_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, hsgn, one_mul,
            abs_of_pos hR]
        exact habs ▸ abs_sinh_le_norm_cosh _ _
      have hsinh_pos : 0 < Real.sinh (Real.pi * R) :=
        Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hR)
      simp only [f, norm_div]
      exact div_le_div₀ (Real.exp_pos _).le hnum hsinh_pos hden
    · have hsinh_inf : Tendsto (fun R : ℝ ↦ Real.sinh (Real.pi * R)) atTop atTop :=
        tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
      exact tendsto_const_nhds.div_atTop hsinh_inf
  have hLHS : Tendsto (fun R : ℝ ↦
      (∫ t in (-R)..R, f (t : ℂ)) - (∫ t in (-R)..R, f ((t : ℂ) + I)) +
        I • (∫ y in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((1 + cexp (-(x : ℂ))) * ∫ t : ℝ, f (t : ℂ))) := by
    have hr' : Tendsto (fun R : ℝ ↦ I • ∫ y in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using (hf_vert 1 (by norm_num)).const_smul I
    have hl' : Tendsto (fun R : ℝ ↦ I • ∫ y in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using (hf_vert (-1) (by norm_num)).const_smul I
    simpa using (hf_hor.add hr').sub hl'
  -- Step 4: Limit of RHS as `R → ∞`.
  have hp_hor : Tendsto (fun R : ℝ ↦
      (∫ t in (-R)..R, p (t : ℂ)) - ∫ t in (-R)..R, p ((t : ℂ) + I))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I)) := by
    have heq : ∀ R : ℝ, (∫ t in (-R)..R, p (t : ℂ)) - ∫ t in (-R)..R, p ((t : ℂ) + I) =
        ((4 * Real.arctan (2 * R) : ℝ) : ℂ) * I := by
      intro R
      have hp1 : IntervalIntegrable (fun t : ℝ ↦ p (t : ℂ)) volume (-R) R :=
        Continuous.intervalIntegrable (continuous_const.div
          (Complex.continuous_ofReal.sub continuous_const) fun t ↦ sub_ne_zero.mpr (fun h ↦ by
            have := congrArg Complex.im h; simp at this)) (-R) R
      have hp2 : IntervalIntegrable (fun t : ℝ ↦ p ((t : ℂ) + I)) volume (-R) R :=
        Continuous.intervalIntegrable (continuous_const.div
          ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun t ↦
            sub_ne_zero.mpr (fun h ↦ by
              have := congrArg Complex.im h; simp at this)) (-R) R
      rw [← intervalIntegral.integral_sub hp1 hp2]
      have hdiff : ∀ t : ℝ, p (t : ℂ) - p ((t : ℂ) + I) =
          (((1 / (t ^ 2 + 1 / 4) : ℝ) : ℂ)) * I := by
        intro t
        have h1 : (t : ℂ) - I / 2 ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this
        have h2 : (t : ℂ) + I - I / 2 ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; norm_num at this
        have hprod : ((t : ℂ) - I / 2) * ((t : ℂ) + I - I / 2) =
            ((t ^ 2 + 1 / 4 : ℝ) : ℂ) := by
          push_cast
          linear_combination -(1 / 4 : ℂ) * Complex.I_sq
        simp only [p]
        rw [div_sub_div _ _ h1 h2, hprod]
        push_cast
        ring
      simp_rw [hdiff, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      congr 1
      have hFTC : ∫ t in (-R)..R, (1 : ℝ) / (t ^ 2 + 1 / 4) =
          2 * Real.arctan (2 * R) - 2 * Real.arctan (2 * (-R)) := by
        have hci : Continuous fun t : ℝ ↦ (1 : ℝ) / (t ^ 2 + 1 / 4) :=
          continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦ by positivity
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ 2 * Real.arctan (2 * u)) (fun t _ ↦ ?_)
          (hci.intervalIntegrable (-R) R)
        have hd : HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (2 * u))
            (2 * (1 / (1 + (2 * t) ^ 2) * 2)) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
            simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          exact (h1.arctan).const_mul 2
        convert hd using 1
        field_simp
        ring
      rw [hFTC, mul_neg, Real.arctan_neg]
      push_cast
      ring
    simp_rw [heq]
    have harctan :
        Tendsto (fun R : ℝ ↦ 4 * Real.arctan (2 * R)) atTop (𝓝 (4 * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul 4
    have h4 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    rw [h4] at harctan
    have hC := (Complex.continuous_ofReal.tendsto _).comp harctan
    simpa [Function.comp_def] using hC.mul_const I
  have hp_vert : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..1, p (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ (1 : ℝ) / R) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / R)
        fun y _ ↦ ?_).trans (by simp)
      simp only [p, norm_div, norm_one]
      have hre : R ≤ ‖((sgn * R : ℝ) : ℂ) + (y : ℂ) * I - I / 2‖ := by
        have h1 : |(((sgn * R : ℝ) : ℂ) + (y : ℂ) * I - I / 2).re| = R := by
          simp [abs_mul, hsgn, abs_of_pos hR]
        calc R = |(((sgn * R : ℝ) : ℂ) + (y : ℂ) * I - I / 2).re| := h1.symm
          _ ≤ ‖((sgn * R : ℝ) : ℂ) + (y : ℂ) * I - I / 2‖ := Complex.abs_re_le_norm _
      exact one_div_le_one_div_of_le hR hre
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have hRHS : Tendsto (fun R : ℝ ↦
      r * ((∫ t in (-R)..R, p (t : ℂ)) - (∫ t in (-R)..R, p ((t : ℂ) + I)) +
        I • (∫ y in (0 : ℝ)..1, p ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..1, p ((-R : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (r * (2 * (Real.pi : ℂ) * I))) := by
    have hr : Tendsto (fun R : ℝ ↦ I • ∫ y in (0 : ℝ)..1, p ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using (hp_vert 1 (by norm_num)).const_smul I
    have hl : Tendsto (fun R : ℝ ↦ I • ∫ y in (0 : ℝ)..1, p ((-R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using (hp_vert (-1) (by norm_num)).const_smul I
    have htot := (hp_hor.add hr).sub hl
    simpa using htot.const_mul r
  -- Step 5: Equate limits and simplify.
  have hlim_eq :
      (1 + cexp (-(x : ℂ))) * ∫ t : ℝ, f (t : ℂ) = r * (2 * (Real.pi : ℂ) * I) :=
    tendsto_nhds_unique (hLHS.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact hrect R hR)) hRHS
  have hRHS_val : r * (2 * (Real.pi : ℂ) * I) = 2 * cexp (-((x : ℂ) / 2)) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [r]
    rw [div_mul_eq_mul_div]
    have hnum : -I * cexp (-((x : ℂ) / 2)) * (2 * (Real.pi : ℂ) * I) =
        2 * cexp (-((x : ℂ) / 2)) * (Real.pi : ℂ) := by
      linear_combination -(2 * (Real.pi : ℂ) * cexp (-((x : ℂ) / 2))) * Complex.I_sq
    rw [hnum, mul_div_cancel_right₀ _ hpi_ne]
  have hfac : 1 + cexp (-(x : ℂ)) =
      2 * cexp (-((x : ℂ) / 2)) * ((Real.cosh (x / 2) : ℝ) : ℂ) := by
    rw [Real.cosh_eq]
    push_cast
    have h1 : cexp (-((x : ℂ) / 2)) * cexp ((x : ℂ) / 2) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : cexp (-((x : ℂ) / 2)) * cexp (-((x : ℂ) / 2)) = cexp (-(x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -h1 - h2
  rw [hRHS_val, hfac] at hlim_eq
  have hne1 : (2 : ℂ) * cexp (-((x : ℂ) / 2)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have hne2 : ((Real.cosh (x / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hcancel : ((Real.cosh (x / 2) : ℝ) : ℂ) * ∫ t : ℝ, f (t : ℂ) = 1 := by
    apply mul_left_cancel₀ hne1
    linear_combination hlim_eq
  have hfinal : ∫ t : ℝ, f (t : ℂ) = 1 / ((Real.cosh (x / 2) : ℝ) : ℂ) := by
    rw [eq_div_iff hne2, mul_comm]
    exact hcancel
  simpa [f] using hfinal

/-- Horizontal contour shift of the `sech` Fourier transform for `|δ| < 1/2`. -/
theorem integral_exp_div_cosh_pi_shift {δ : ℝ} (hδ : |δ| < 1 / 2) (x : ℝ) :
    ∫ u : ℝ, cexp (I * (u : ℂ) * (x : ℂ)) /
        Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) =
      ((Real.exp (δ * x) / Real.cosh (x / 2) : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ cexp (I * z * (x : ℂ)) / Complex.cosh ((Real.pi : ℂ) * z)
  have hshift_eq : (∫ u : ℝ, cexp (I * (u : ℂ) * (x : ℂ)) /
      Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ)))) =
      ((Real.exp (δ * x) : ℝ) : ℂ) * ∫ u : ℝ, f ((u : ℂ) + I * (δ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [f]
    rw [Complex.ofReal_exp, mul_div_assoc']
    congr 1
    rw [← Complex.exp_add]
    congr 1
    have hI2 : I * I = -1 := Complex.I_mul_I
    push_cast
    linear_combination -(δ : ℂ) * (x : ℂ) * hI2
  rw [hshift_eq]
  have hcontour : ∫ u : ℝ, f ((u : ℂ) + I * (δ : ℂ)) = ∫ u : ℝ, f (u : ℂ) := by
    have hrect : ∀ R : ℝ, 0 < R →
        (∫ t in (-R)..R, f (t : ℂ)) - (∫ t in (-R)..R, f ((t : ℂ) + (δ : ℂ) * I)) +
          I • (∫ y in (0 : ℝ)..δ, f ((R : ℂ) + (y : ℂ) * I)) -
          I • (∫ y in (0 : ℝ)..δ, f ((-R : ℂ) + (y : ℂ) * I)) = 0 := by
      intro R _
      have hd : DifferentiableOn ℂ f (uIcc (-R) R ×ℂ uIcc (0 : ℝ) δ) := by
        intro z hz
        have him : |z.im| < 1 / 2 := by
          have hmem : z.im ∈ uIcc (0 : ℝ) δ := hz.2
          rw [Set.mem_uIcc] at hmem
          rw [abs_lt] at hδ ⊢
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        have hcosh_diff : DifferentiableAt ℂ (fun w ↦ Complex.cosh ((Real.pi : ℂ) * w)) z :=
          (Complex.hasDerivAt_cosh _).differentiableAt.comp z
            (differentiableAt_id.const_mul (Real.pi : ℂ))
        exact (((differentiableAt_id.const_mul I).mul_const (x : ℂ)).cexp.div hcosh_diff
          (cosh_pi_mul_ne_zero_of_abs_im_lt_half him)).differentiableWithinAt
      have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        f (⟨-R, 0⟩ : ℂ) (⟨R, δ⟩ : ℂ) (by simpa using hd)
      simpa using hCG
    have hf0_int : Integrable fun u : ℝ ↦ f (u : ℂ) := by
      simpa [f] using integrable_exp_div_cosh_pi_shift (δ := 0) (by norm_num) x
    have hfδ_int : Integrable fun u : ℝ ↦ f ((u : ℂ) + (δ : ℂ) * I) := by
      have h1 := integrable_exp_div_cosh_pi_shift hδ x
      have heq : (fun u : ℝ ↦ f ((u : ℂ) + (δ : ℂ) * I)) =
          fun u : ℝ ↦ cexp (-(δ * x : ℂ)) * (cexp (I * (u : ℂ) * (x : ℂ)) /
            Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ)))) := by
        ext u
        simp only [f, mul_div_assoc']
        rw [mul_comm (δ : ℂ) I, ← Complex.exp_add]
        congr 2
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination (δ : ℂ) * (x : ℂ) * hI2
      rw [heq]
      exact h1.const_mul _
    have hlim0 := MeasureTheory.intervalIntegral_tendsto_integral hf0_int
      tendsto_neg_atTop_atBot tendsto_id
    have hlimδ := MeasureTheory.intervalIntegral_tendsto_integral hfδ_int
      tendsto_neg_atTop_atBot tendsto_id
    have hvert : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ ↦
            ∫ y in (0 : ℝ)..δ, f (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero_norm'
        (a := fun R : ℝ ↦ (Real.exp (|δ| * |x|) / Real.sinh (Real.pi * R)) * |δ|) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := Real.exp (|δ| * |x|) / Real.sinh (Real.pi * R)) fun y hy ↦ ?_).trans
          (by simp [sub_zero])
        have hy_abs : |y| ≤ |δ| := by
          rw [Set.mem_uIoc] at hy
          rw [abs_le]
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [neg_abs_le δ, abs_nonneg δ], h2.trans (le_abs_self δ)⟩
          · exact ⟨(neg_abs_le δ).trans h1.le, h2.trans (abs_nonneg δ)⟩
        have hnum : ‖cexp (I * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) * (x : ℂ))‖ ≤
            Real.exp (|δ| * |x|) := by
          rw [Complex.norm_exp]
          have hre :
              (I * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) * (x : ℂ)).re = -y * x := by
            simp
          rw [hre]
          exact Real.exp_le_exp.mpr (calc -y * x ≤ |-y * x| := le_abs_self _
            _ = |y| * |x| := by rw [abs_mul, abs_neg]
            _ ≤ |δ| * |x| := mul_le_mul_of_nonneg_right hy_abs (abs_nonneg x))
        have harg : (Real.pi : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) =
            ((Real.pi * (sgn * R) : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
          push_cast; ring
        have hden : Real.sinh (Real.pi * R) ≤
            ‖Complex.cosh ((Real.pi : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
          rw [harg]
          have habs : |Real.sinh (Real.pi * (sgn * R))| = Real.sinh (Real.pi * R) := by
            rw [abs_sinh_eq_sinh_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, hsgn, one_mul,
              abs_of_pos hR]
          exact habs ▸ abs_sinh_le_norm_cosh _ _
        have hsinh_pos : 0 < Real.sinh (Real.pi * R) :=
          Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hR)
        simp only [f, norm_div]
        exact div_le_div₀ (Real.exp_pos _).le hnum hsinh_pos hden
      · have hsinh_inf : Tendsto (fun R : ℝ ↦ Real.sinh (Real.pi * R)) atTop atTop :=
          tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
        simpa using (tendsto_const_nhds.div_atTop hsinh_inf).mul_const |δ|
    have hzero : Tendsto (fun R : ℝ ↦
        (∫ t in (-R)..R, f (t : ℂ)) - (∫ t in (-R)..R, f ((t : ℂ) + (δ : ℂ) * I)) +
          I • (∫ y in (0 : ℝ)..δ, f ((R : ℂ) + (y : ℂ) * I)) -
          I • (∫ y in (0 : ℝ)..δ, f ((-R : ℂ) + (y : ℂ) * I)))
        atTop
          (𝓝 ((∫ u : ℝ, f (u : ℂ)) - ∫ u : ℝ, f ((u : ℂ) + (δ : ℂ) * I))) := by
      have hr :
          Tendsto (fun R : ℝ ↦ I • ∫ y in (0 : ℝ)..δ, f ((R : ℂ) + (y : ℂ) * I))
            atTop (𝓝 0) := by simpa using (hvert 1 (by norm_num)).const_smul I
      have hl :
          Tendsto (fun R : ℝ ↦ I • ∫ y in (0 : ℝ)..δ, f ((-R : ℂ) + (y : ℂ) * I))
            atTop (𝓝 0) := by simpa using (hvert (-1) (by norm_num)).const_smul I
      simpa using ((hlim0.sub hlimδ).add hr).sub hl
    have heq0 : (∫ u : ℝ, f (u : ℂ)) - ∫ u : ℝ, f ((u : ℂ) + (δ : ℂ) * I) = 0 :=
      tendsto_nhds_unique hzero (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact (hrect R hR).symm))
    have hmul_comm : (fun u : ℝ ↦ f ((u : ℂ) + I * (δ : ℂ))) =
        fun u : ℝ ↦ f ((u : ℂ) + (δ : ℂ) * I) := by
      ext u; congr 1; ring
    rw [hmul_comm]
    exact (sub_eq_zero.mp heq0).symm
  rw [hcontour, show (∫ u : ℝ, f (u : ℂ)) = ((1 / Real.cosh (x / 2) : ℝ) : ℂ) from
    integral_exp_div_cosh_pi x]
  rw [← Complex.ofReal_mul]
  congr 1
  ring

/-- `sechWeight δ u > 0` for every `|δ| < 1/2` and `u : ℝ`. -/
theorem sechWeight_pos {δ : ℝ} (hδ : |δ| < 1 / 2) (u : ℝ) : 0 < sechWeight δ u := by
  have hc : 0 < Real.cos (Real.pi * δ) := cos_pi_mul_pos hδ
  have hcosh : 0 < Real.cosh (Real.pi * u) := Real.cosh_pos _
  exact div_pos (mul_pos hc hcosh) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hc))

private lemma inv_cosh_pi_add_inv_cosh_pi_neg {δ : ℝ} (hδ : |δ| < 1 / 2) (u : ℝ) :
    (Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))))⁻¹ +
      (Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * ((-δ : ℝ) : ℂ))))⁻¹ =
      ((2 * sechWeight δ u : ℝ) : ℂ) := by
  set w : ℂ := Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ)))
  have hw_eq : w = ((Real.cosh (Real.pi * u) * Real.cos (Real.pi * δ) : ℝ) : ℂ) +
      ((Real.sinh (Real.pi * u) * Real.sin (Real.pi * δ) : ℝ) : ℂ) * I := by
    have harg : (Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ)) =
        ((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I := by push_cast; ring
    rw [show w = Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) from rfl, harg,
      complex_cosh_add_mul_I]
  have hw_conj :
      Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * ((-δ : ℝ) : ℂ))) = conj w := by
    have harg : (Real.pi : ℂ) * ((u : ℂ) + I * ((-δ : ℝ) : ℂ)) =
        ((Real.pi * u : ℝ) : ℂ) + ((Real.pi * (-δ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, complex_cosh_add_mul_I, hw_eq, mul_neg, Real.cos_neg, Real.sin_neg,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, Complex.ofReal_neg]
    ring
  have hw_ne : w ≠ 0 := cosh_pi_mul_ne_zero_of_abs_im_lt_half (by simpa using hδ)
  have hwc_ne : conj w ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hw_ne
  have hns : ((Real.sinh (Real.pi * u) ^ 2 + Real.cos (Real.pi * δ) ^ 2 : ℝ) : ℂ) =
      w * conj w := by
    rw [Complex.mul_conj]
    have harg : (Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ)) =
        ((Real.pi * u : ℝ) : ℂ) + ((Real.pi * δ : ℝ) : ℂ) * I := by push_cast; ring
    rw [show w = Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) from rfl, harg,
      normSq_cosh_add_mul_I]
  have hsum : w + conj w =
      ((2 * (Real.cos (Real.pi * δ) * Real.cosh (Real.pi * u)) : ℝ) : ℂ) := by
    rw [Complex.add_conj, hw_eq]
    have hre : ((((Real.cosh (Real.pi * u) * Real.cos (Real.pi * δ) : ℝ) : ℂ) +
        ((Real.sinh (Real.pi * u) * Real.sin (Real.pi * δ) : ℝ) : ℂ) * I)).re =
        Real.cosh (Real.pi * u) * Real.cos (Real.pi * δ) := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
    rw [hre]
    push_cast
    ring
  rw [hw_conj, sechWeight, Complex.ofReal_mul, Complex.ofReal_div, hns]
  have hwc_prod : w * conj w ≠ 0 := mul_ne_zero hw_ne hwc_ne
  rw [← mul_div_assoc, ← Complex.ofReal_mul, ← hsum]
  field_simp [hw_ne, hwc_ne, hwc_prod]
  ring

/-- `sechWeight δ` is integrable on `ℝ` for every `|δ| < 1/2`. -/
theorem integrable_sechWeight {δ : ℝ} (hδ : |δ| < 1 / 2) : Integrable (sechWeight δ) := by
  have h1 := integrable_exp_div_cosh_pi_shift hδ 0
  have h2 := integrable_exp_div_cosh_pi_shift (δ := -δ) (by simpa using hδ) 0
  have hadd := ((h1.add h2).div_const (2 : ℂ)).re
  refine hadd.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  have hinv := inv_cosh_pi_add_inv_cosh_pi_neg hδ u
  simp only [Pi.add_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
  rw [hinv]
  norm_cast
  simp

/-- Integral representation of `cosh(δ x) / cosh(x / 2)` as the cosine transform of the positive
integrable weight `sechWeight δ` for `|δ| < 1/2`. -/
theorem cosh_div_cosh_eq_integral {δ : ℝ} (hδ : |δ| < 1 / 2) (x : ℝ) :
    Real.cosh (δ * x) / Real.cosh (x / 2) = ∫ u : ℝ, sechWeight δ u * Real.cos (u * x) := by
  have h1 := integral_exp_div_cosh_pi_shift hδ x
  have h2 := integral_exp_div_cosh_pi_shift (δ := -δ) (by simpa using hδ) x
  have hi1 := integrable_exp_div_cosh_pi_shift hδ x
  have hi2 := integrable_exp_div_cosh_pi_shift (δ := -δ) (by simpa using hδ) x
  have havg : ∫ u : ℝ, ((sechWeight δ u : ℝ) : ℂ) * cexp (I * (u : ℂ) * (x : ℂ)) =
      ((Real.cosh (δ * x) / Real.cosh (x / 2) : ℝ) : ℂ) := by
    have hsum := congrArg (· / (2 : ℂ)) (congrArg₂ (· + ·) h1 h2)
    rw [← integral_add hi1 hi2, ← integral_div] at hsum
    have hpt : (fun u : ℝ ↦
        (cexp (I * (u : ℂ) * (x : ℂ)) /
            Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) +
          cexp (I * (u : ℂ) * (x : ℂ)) /
            Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * ((-δ : ℝ) : ℂ)))) / 2) =
        fun u : ℝ ↦ ((sechWeight δ u : ℝ) : ℂ) * cexp (I * (u : ℂ) * (x : ℂ)) := by
      ext u
      have hinv := inv_cosh_pi_add_inv_cosh_pi_neg hδ u
      calc (cexp (I * (u : ℂ) * (x : ℂ)) /
              Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))) +
            cexp (I * (u : ℂ) * (x : ℂ)) /
              Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * ((-δ : ℝ) : ℂ)))) / 2
          = ((Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * (δ : ℂ))))⁻¹ +
              (Complex.cosh ((Real.pi : ℂ) * ((u : ℂ) + I * ((-δ : ℝ) : ℂ))))⁻¹) / 2 *
              cexp (I * (u : ℂ) * (x : ℂ)) := by ring
        _ = ((2 * sechWeight δ u : ℝ) : ℂ) / 2 * cexp (I * (u : ℂ) * (x : ℂ)) := by
            rw [hinv]
        _ = ((sechWeight δ u : ℝ) : ℂ) * cexp (I * (u : ℂ) * (x : ℂ)) := by push_cast; ring
    rw [hpt] at hsum
    rw [hsum, ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    congr 1
    rw [Real.cosh_eq (δ * x), neg_mul]
    ring
  have hint :
      Integrable fun u : ℝ ↦
        ((sechWeight δ u : ℝ) : ℂ) * cexp (I * (u : ℂ) * (x : ℂ)) := by
    have hcont : Continuous fun u : ℝ ↦
        ((sechWeight δ u : ℝ) : ℂ) * cexp (I * (u : ℂ) * (x : ℂ)) := by
      have hsw : Continuous (sechWeight δ) := by
        unfold sechWeight
        refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
        exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (cos_pi_mul_pos hδ))).ne'
      exact (Complex.continuous_ofReal.comp hsw).mul (by fun_prop)
    refine (integrable_sechWeight hδ).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hexp : ‖cexp (I * (u : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have : (I * (u : ℂ) * (x : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sechWeight_pos hδ u).le, hexp, mul_one]
  have hre := congrArg Complex.re havg
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  change Complex.reCLM
      (∫ u : ℝ, ((sechWeight δ u : ℝ) : ℂ) * cexp (I * (u : ℂ) * (x : ℂ))) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have harg : I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [Complex.reCLM_apply, harg, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, Complex.sin_ofReal_re]
  ring

/-- **Unconditional critical-strip positivity**: for every `T > 0` and every `ρ` in the open
critical strip `0 < Re ρ < 1`, the bilateral transform of `odlyzkoKernel T` has nonnegative real
part. -/
theorem re_bilatFourier_odlyzkoKernel_nonneg {T : ℝ} (hT : 0 < T) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    0 ≤ (bilatFourier (fun x ↦ (odlyzkoKernel T x : ℂ)) ρ).re := by
  set δ : ℝ := ρ.re - 1 / 2
  set t : ℝ := ρ.im
  have hδ : |δ| < 1 / 2 :=
    abs_lt.mpr ⟨by simp only [δ]; linarith, by simp only [δ]; linarith⟩
  have hint_c : Integrable fun x : ℝ ↦ (odlyzkoKernel T x : ℂ) * cexp ((ρ - 1 / 2) * x) :=
    ((Complex.continuous_ofReal.comp (contDiff_odlyzkoKernel hT).continuous).mul
      (by fun_prop)).integrable_of_hasCompactSupport
      ((hasCompactSupport_odlyzkoKernel hT).comp_left Complex.ofReal_zero).mul_right
  have hre : (bilatFourier (fun x ↦ (odlyzkoKernel T x : ℂ)) ρ).re =
      ∫ x : ℝ, odlyzkoKernel T x * Real.exp (δ * x) * Real.cos (t * x) := by
    unfold bilatFourier
    change Complex.reCLM (∫ x : ℝ, (odlyzkoKernel T x : ℂ) * cexp ((ρ - 1 / 2) * x)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_re]
    rw [mul_assoc]
    congr 1
    congr 1
    · congr 1
      simp only [δ, sub_re, div_ofNat_re, one_re]
      ring
    · congr 1
      simp only [t, mul_im, sub_re, div_ofNat_re, one_re, ofReal_im, sub_im, div_ofNat_im,
        one_im, ofReal_re]
      ring
  have heven : ∫ x : ℝ, odlyzkoKernel T x * Real.exp (δ * x) * Real.cos (t * x) =
      ∫ x : ℝ, odlyzkoKernel T x * Real.cosh (δ * x) * Real.cos (t * x) := by
    have hneg : ∫ x : ℝ, odlyzkoKernel T x * Real.exp (-(δ * x)) * Real.cos (t * x) =
        ∫ x : ℝ, odlyzkoKernel T x * Real.exp (δ * x) * Real.cos (t * x) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [odlyzkoKernel_neg, mul_neg, neg_neg, mul_neg, Real.cos_neg]
    have hi_pos : Integrable fun x : ℝ ↦
        odlyzkoKernel T x * Real.exp (δ * x) * Real.cos (t * x) :=
      (((contDiff_odlyzkoKernel hT).continuous.mul (by fun_prop)).mul (by fun_prop))
        |>.integrable_of_hasCompactSupport
          ((hasCompactSupport_odlyzkoKernel hT).mul_right).mul_right
    have hi_neg : Integrable fun x : ℝ ↦
        odlyzkoKernel T x * Real.exp (-(δ * x)) * Real.cos (t * x) :=
      (((contDiff_odlyzkoKernel hT).continuous.mul (by fun_prop)).mul (by fun_prop))
        |>.integrable_of_hasCompactSupport
          ((hasCompactSupport_odlyzkoKernel hT).mul_right).mul_right
    have hsum : (∫ x : ℝ, odlyzkoKernel T x * Real.exp (δ * x) * Real.cos (t * x)) =
        ((∫ x : ℝ, odlyzkoKernel T x * Real.exp (δ * x) * Real.cos (t * x)) +
          ∫ x : ℝ, odlyzkoKernel T x * Real.exp (-(δ * x)) * Real.cos (t * x)) / 2 := by
      linarith
    rw [hsum, ← integral_add hi_pos hi_neg, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.cosh_eq]
    ring
  rw [hre, heven]
  have hrewrite : ∫ x : ℝ, odlyzkoKernel T x * Real.cosh (δ * x) * Real.cos (t * x) =
      ∫ x : ℝ, ∫ u : ℝ,
        odlyzkoBump T x * sechWeight δ u * (Real.cos (u * x) * Real.cos (t * x)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h1 : odlyzkoKernel T x * Real.cosh (δ * x) * Real.cos (t * x) =
        odlyzkoBump T x * Real.cos (t * x) * (Real.cosh (δ * x) / Real.cosh (x / 2)) := by
      simp only [odlyzkoKernel]
      ring
    rw [h1, cosh_div_cosh_eq_integral hδ x, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    ring
  rw [hrewrite]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      odlyzkoBump T p.1 * sechWeight δ p.2 * (Real.cos (p.2 * p.1) * Real.cos (t * p.1)))
      (volume.prod volume) := by
    have hsw_cont : Continuous (sechWeight δ) := by
      unfold sechWeight
      refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (cos_pi_mul_pos hδ))).ne'
    have hcont : Continuous fun p : ℝ × ℝ ↦
        odlyzkoBump T p.1 * sechWeight δ p.2 * (Real.cos (p.2 * p.1) * Real.cos (t * p.1)) :=
      (((contDiff_odlyzkoBump hT).continuous.comp continuous_fst).mul
        (hsw_cont.comp continuous_snd)).mul
        ((Real.continuous_cos.comp (continuous_snd.mul continuous_fst)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
    have hdom_x : Integrable (odlyzkoBump T) :=
      (contDiff_odlyzkoBump hT).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_odlyzkoBump hT)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ odlyzkoBump T p.1 * sechWeight δ p.2)
        (volume.prod volume) :=
      hdom_x.mul_prod (integrable_sechWeight hδ)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (odlyzkoBump_nonneg hT p.1), abs_of_pos (sechWeight_pos hδ p.2)]
    have hcos : |Real.cos (p.2 * p.1)| * |Real.cos (t * p.1)| ≤ 1 := by
      calc |Real.cos (p.2 * p.1)| * |Real.cos (t * p.1)|
          ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_right
      (mul_nonneg (odlyzkoBump_nonneg hT p.1) (sechWeight_pos hδ p.2).le) hcos
  rw [MeasureTheory.integral_integral_swap hprod_int]
  refine integral_nonneg fun u ↦ ?_
  have hfactor : (∫ x : ℝ,
      odlyzkoBump T x * sechWeight δ u * (Real.cos (u * x) * Real.cos (t * x))) =
      sechWeight δ u / 2 *
        ((∫ x : ℝ, odlyzkoBump T x * Real.cos ((u - t) * x)) +
          ∫ x : ℝ, odlyzkoBump T x * Real.cos ((u + t) * x)) := by
    have hi_sub : Integrable fun x : ℝ ↦ odlyzkoBump T x * Real.cos ((u - t) * x) :=
      ((contDiff_odlyzkoBump hT).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        (hasCompactSupport_odlyzkoBump hT).mul_right
    have hi_add : Integrable fun x : ℝ ↦ odlyzkoBump T x * Real.cos ((u + t) * x) :=
      ((contDiff_odlyzkoBump hT).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        (hasCompactSupport_odlyzkoBump hT).mul_right
    rw [← integral_add hi_sub hi_add, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have htrig : Real.cos ((u - t) * x) + Real.cos ((u + t) * x) =
        2 * (Real.cos (u * x) * Real.cos (t * x)) := by
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
      ring
    calc odlyzkoBump T x * sechWeight δ u * (Real.cos (u * x) * Real.cos (t * x))
        = sechWeight δ u / 2 *
            (odlyzkoBump T x * (2 * (Real.cos (u * x) * Real.cos (t * x)))) := by
          ring
      _ = sechWeight δ u / 2 *
          (odlyzkoBump T x * Real.cos ((u - t) * x) +
            odlyzkoBump T x * Real.cos ((u + t) * x)) := by
          rw [← htrig]; ring
  rw [hfactor]
  exact mul_nonneg (div_nonneg (sechWeight_pos hδ u).le zero_le_two)
    (add_nonneg (integral_odlyzkoBump_mul_cos_nonneg hT (u - t))
      (integral_odlyzkoBump_mul_cos_nonneg hT (u + t)))

/-! ### Part 3: Exact Odlyzko–Barner limit integrals and dominated convergence -/

private lemma exp_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < Real.exp t - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

private lemma exp_half_sub_exp_neg_half_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (t / 2) - Real.exp (-(t / 2)) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

private lemma odlyzko_real_uncond_eqOn :
    EqOn
      (fun t : ℝ ↦ (2 * Real.exp (t / 2) / Real.cosh (t / 2) - 2) /
        (Real.exp t - Real.exp (-t)))
      (fun t : ℝ ↦ 2 * Real.exp t / (Real.exp t + 1) ^ 2) (Ioi 0) := by
  intro t ht
  dsimp only
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hEgt1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_nt : Real.exp (-t) = (Real.exp (t / 2))⁻¹ ^ 2 := by
    rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.exp_neg, hexp_t, hexp_nt]
  generalize Real.exp (t / 2) = E at hEpos hEgt1 ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hE2_sub : E ^ 2 - 1 ≠ 0 := by nlinarith
  have hE2_add : E ^ 2 + 1 ≠ 0 := by positivity
  have hc_ne : (E + E⁻¹) / 2 ≠ 0 := by positivity
  rw [show (2 * E / ((E + E⁻¹) / 2) - 2) = 2 * (E ^ 2 - 1) / (E ^ 2 + 1) by
        field_simp [hEne, hc_ne, hE2_add]; ring,
    show E ^ 2 - E⁻¹ ^ 2 = (E ^ 2 - 1) * (E ^ 2 + 1) / E ^ 2 by field_simp [hEne]; ring]
  field_simp [hEne, hE2_sub, hE2_add]

private lemma integrableOn_odlyzko_real_uncond :
    IntegrableOn (fun t : ℝ ↦ 2 * Real.exp t / (Real.exp t + 1) ^ 2) (Ioi 0) := by
  have hc : Continuous fun t : ℝ ↦ 2 * Real.exp t / (Real.exp t + 1) ^ 2 :=
    (continuous_const.mul Real.continuous_exp).div
      ((Real.continuous_exp.add continuous_const).pow 2) fun t ↦ pow_ne_zero 2 (by positivity)
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (by positivity), neg_one_mul, Real.exp_neg]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hle : Real.exp t ^ 2 ≤ (Real.exp t + 1) ^ 2 := by nlinarith
  calc 2 * Real.exp t / (Real.exp t + 1) ^ 2
      ≤ 2 * Real.exp t / Real.exp t ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) hle
    _ = 2 * (Real.exp t)⁻¹ := by field_simp

/-- Exact closed-form real-place limit integral (unconditional):
`∫_0^∞ (2 e^{t/2} / cosh(t/2) - 2) / (e^t - e^{-t}) dt = 1`. -/
theorem integral_odlyzko_real_uncond :
    ∫ t in Ioi (0 : ℝ),
      (2 * Real.exp (t / 2) / Real.cosh (t / 2) - 2) / (Real.exp t - Real.exp (-t)) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi odlyzko_real_uncond_eqOn]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -2 / (Real.exp x + 1))
        (2 * Real.exp t / (Real.exp t + 1) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp x + 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).add_const 1
    have h2 := (hasDerivAt_const t (-2 : ℝ)).div h1 (add_pos (Real.exp_pos t) zero_lt_one).ne'
    convert h2 using 1
    ring
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ -2 / (Real.exp x + 1)) (Ici 0) 0 :=
    (Continuous.continuousAt (continuous_const.div (Real.continuous_exp.add continuous_const)
      fun x ↦ (add_pos (Real.exp_pos x) zero_lt_one).ne')).continuousWithinAt
  have htend : Tendsto (fun x : ℝ ↦ -2 / (Real.exp x + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    integrableOn_odlyzko_real_uncond htend
  simp only [Real.exp_zero, one_add_one_eq_two, zero_sub] at hFTC
  linarith

private lemma odlyzko_complex_uncond_eqOn :
    EqOn
      (fun t : ℝ ↦ (2 / Real.cosh (t / 2) - 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))))
      (fun t : ℝ ↦
        -2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) /
          ((Real.exp (t / 2) + 1) * (Real.exp t + 1))) (Ioi 0) := by
  intro t ht
  dsimp only
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hEgt1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.exp_neg, hexp_t]
  generalize Real.exp (t / 2) = E at hEpos hEgt1 ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hE1 : E - 1 ≠ 0 := by linarith
  have hEadd : E + 1 ≠ 0 := by positivity
  have hE2 : E ^ 2 + 1 ≠ 0 := by positivity
  have hc_ne : (E + E⁻¹) / 2 ≠ 0 := by positivity
  rw [show 2 / ((E + E⁻¹) / 2) - 2 = -2 * (E - 1) ^ 2 / (E ^ 2 + 1) by
        field_simp [hEne, hc_ne, hE2]; ring,
    show E - E⁻¹ = (E - 1) * (E + 1) / E by field_simp [hEne]; ring]
  field_simp [hEne, hE1, hEadd, hE2]

private lemma integrableOn_odlyzko_complex_uncond :
    IntegrableOn (fun t : ℝ ↦
      -2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) /
        ((Real.exp (t / 2) + 1) * (Real.exp t + 1))) (Ioi 0) := by
  have hc : Continuous fun t : ℝ ↦
      -2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) /
        ((Real.exp (t / 2) + 1) * (Real.exp t + 1)) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).mul
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub continuous_const)).div
      (((Real.continuous_exp.comp (continuous_id.div_const 2)).add continuous_const).mul
        (Real.continuous_exp.add continuous_const))
      fun t ↦ mul_ne_zero (by positivity) (by positivity)
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul 2).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hEgt1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_nonpos : -2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) /
      ((Real.exp (t / 2) + 1) * (Real.exp t + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  rw [Real.norm_of_nonpos hg_nonpos]
  simp only [neg_div, neg_mul, neg_neg, hexp_t]
  have hden_ge : Real.exp (t / 2) ^ 3 ≤
      (Real.exp (t / 2) + 1) * (Real.exp (t / 2) ^ 2 + 1) := by nlinarith
  have hnum_le : 2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) ≤ 2 * Real.exp (t / 2) ^ 2 := by
    nlinarith
  calc 2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) /
        ((Real.exp (t / 2) + 1) * (Real.exp (t / 2) ^ 2 + 1))
      ≤ 2 * Real.exp (t / 2) ^ 2 / Real.exp (t / 2) ^ 3 :=
        div_le_div₀ (by positivity) hnum_le (pow_pos hEpos 3) hden_ge
    _ = 2 * Real.exp (-(1 / 2 * t)) := by
        rw [show -(1 / 2 * t) = -(t / 2) by ring, Real.exp_neg]
        field_simp

/-- Exact closed-form complex-place limit integral (unconditional):
`∫_0^∞ (2 / cosh(t/2) - 2) / (e^{t/2} - e^{-t/2}) dt = -2 log 2`. -/
theorem integral_odlyzko_complex_uncond :
    ∫ t in Ioi (0 : ℝ),
      (2 / Real.cosh (t / 2) - 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) =
      -(2 * Real.log 2) := by
  rw [setIntegral_congr_fun measurableSet_Ioi odlyzko_complex_uncond_eqOn]
  set g : ℝ → ℝ := fun t ↦
    -2 * Real.exp (t / 2) * (Real.exp (t / 2) - 1) /
      ((Real.exp (t / 2) + 1) * (Real.exp t + 1))
  set F : ℝ → ℝ := fun x ↦
    4 * Real.log (1 + Real.exp (-(x / 2))) - 2 * Real.log (1 + Real.exp (-x))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (g t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(x / 2)))
        (-(1 / 2 : ℝ) * Real.exp (-(t / 2))) t := by
      have hl : HasDerivAt (fun x : ℝ ↦ -(x / 2)) (-(1 / 2 : ℝ)) t := by
        have h' : (fun x : ℝ ↦ -(x / 2)) = fun x : ℝ ↦ (-(1 / 2 : ℝ)) * x := by
          ext x; ring
        rw [h']
        simpa using (hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))
      simpa [mul_comm] using hl.exp.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp.const_add (1 : ℝ)
    have hF := ((h1.log (by positivity)).const_mul 4).sub ((h2.log (by positivity)).const_mul 2)
    convert hF using 1
    have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
    have hEne : Real.exp (t / 2) ≠ 0 := hEpos.ne'
    have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_nt : Real.exp (-t) = (Real.exp (t / 2))⁻¹ ^ 2 := by
      rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    simp only [g, Real.exp_neg, hexp_t, hexp_nt]
    have h1ne : 1 + (Real.exp (t / 2))⁻¹ ≠ 0 := by positivity
    have h2ne : 1 + (Real.exp (t / 2))⁻¹ ^ 2 ≠ 0 := by positivity
    have h3ne : Real.exp (t / 2) + 1 ≠ 0 := by positivity
    have h4ne : Real.exp (t / 2) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hEne, h1ne, h2ne, h3ne, h4ne]
    ring
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (Continuous.continuousAt ((continuous_const.mul
      (Continuous.log (by fun_prop) fun x ↦ by positivity)).sub
      (continuous_const.mul
        (Continuous.log (by fun_prop) fun x ↦ by positivity)))).continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(x / 2))) atTop (𝓝 1) := by
      have : Tendsto (fun x : ℝ ↦ -(x / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos)
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp this)
    have h2 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hF1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul 4
    have hF2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).const_mul 2
    simpa [F] using hF1.sub hF2
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    integrableOn_odlyzko_complex_uncond htend
  simp only [F, zero_div, neg_zero, Real.exp_zero, one_add_one_eq_two] at hFTC
  linarith

private lemma odlyzko_real_erh_eqOn :
    EqOn
      (fun t : ℝ ↦ (2 * Real.exp (t / 2) - 2) / (Real.exp t - Real.exp (-t)))
      (fun t : ℝ ↦ 2 * Real.exp t / ((Real.exp (t / 2) + 1) * (Real.exp t + 1))) (Ioi 0) := by
  intro t ht
  dsimp only
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hEgt1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_nt : Real.exp (-t) = (Real.exp (t / 2))⁻¹ ^ 2 := by
    rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hexp_t, hexp_nt]
  generalize Real.exp (t / 2) = E at hEpos hEgt1 ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hE1 : E - 1 ≠ 0 := by linarith
  have hEadd : E + 1 ≠ 0 := by positivity
  have hE2 : E ^ 2 + 1 ≠ 0 := by positivity
  rw [show E ^ 2 - E⁻¹ ^ 2 = (E - 1) * (E + 1) * (E ^ 2 + 1) / E ^ 2 by field_simp [hEne]; ring]
  field_simp [hEne, hE1, hEadd, hE2]

private lemma integrableOn_odlyzko_real_erh :
    IntegrableOn (fun t : ℝ ↦
      2 * Real.exp t / ((Real.exp (t / 2) + 1) * (Real.exp t + 1))) (Ioi 0) := by
  have hc : Continuous fun t : ℝ ↦
      2 * Real.exp t / ((Real.exp (t / 2) + 1) * (Real.exp t + 1)) :=
    (continuous_const.mul Real.continuous_exp).div
      (((Real.continuous_exp.comp (continuous_id.div_const 2)).add continuous_const).mul
        (Real.continuous_exp.add continuous_const))
      fun t ↦ mul_ne_zero (by positivity) (by positivity)
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul 2).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity), hexp_t]
  have hden_ge : Real.exp (t / 2) ^ 3 ≤
      (Real.exp (t / 2) + 1) * (Real.exp (t / 2) ^ 2 + 1) := by nlinarith
  calc 2 * Real.exp (t / 2) ^ 2 / ((Real.exp (t / 2) + 1) * (Real.exp (t / 2) ^ 2 + 1))
      ≤ 2 * Real.exp (t / 2) ^ 2 / Real.exp (t / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hEpos 3) hden_ge
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring, Real.exp_neg]
        field_simp

/-- Exact closed-form real-place limit integral (ERH):
`∫_0^∞ (2 e^{t/2} - 2) / (e^t - e^{-t}) dt = log 2 + π / 2`. -/
theorem integral_odlyzko_real_erh :
    ∫ t in Ioi (0 : ℝ), (2 * Real.exp (t / 2) - 2) / (Real.exp t - Real.exp (-t)) =
      Real.log 2 + Real.pi / 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioi odlyzko_real_erh_eqOn]
  set g : ℝ → ℝ := fun t ↦ 2 * Real.exp t / ((Real.exp (t / 2) + 1) * (Real.exp t + 1))
  set F : ℝ → ℝ := fun x ↦
    -2 * Real.log (1 + Real.exp (-(x / 2))) - 2 * Real.arctan (Real.exp (-(x / 2))) +
      Real.log (1 + Real.exp (-x))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (g t) t := by
    intro t _
    have hu : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x / 2)))
        (-(1 / 2 : ℝ) * Real.exp (-(t / 2))) t := by
      have hl : HasDerivAt (fun x : ℝ ↦ -(x / 2)) (-(1 / 2 : ℝ)) t := by
        have h' : (fun x : ℝ ↦ -(x / 2)) = fun x : ℝ ↦ (-(1 / 2 : ℝ)) * x := by
          ext x; ring
        rw [h']
        simpa using (hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))
      simpa [mul_comm] using hl.exp
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(x / 2)))
        (-(1 / 2 : ℝ) * Real.exp (-(t / 2))) t := hu.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp.const_add (1 : ℝ)
    have hF := (((h1.log (by positivity)).const_mul (-2)).sub
      ((hu.arctan).const_mul 2)).add (h2.log (by positivity))
    convert hF using 1
    have hEpos : 0 < Real.exp (t / 2) := Real.exp_pos _
    have hEne : Real.exp (t / 2) ≠ 0 := hEpos.ne'
    have hexp_t : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_nt : Real.exp (-t) = (Real.exp (t / 2))⁻¹ ^ 2 := by
      rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    simp only [g, Real.exp_neg, hexp_t, hexp_nt]
    have h1ne : 1 + (Real.exp (t / 2))⁻¹ ≠ 0 := by positivity
    have h2ne : 1 + (Real.exp (t / 2))⁻¹ ^ 2 ≠ 0 := by positivity
    have h3ne : Real.exp (t / 2) + 1 ≠ 0 := by positivity
    have h4ne : Real.exp (t / 2) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hEne, h1ne, h2ne, h3ne, h4ne]
    ring
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (Continuous.continuousAt (((continuous_const.mul
      (Continuous.log (by fun_prop) fun x ↦ by positivity)).sub
      (continuous_const.mul (Real.continuous_arctan.comp (by fun_prop)))).add
      (Continuous.log (by fun_prop) fun x ↦ by positivity))).continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ ↦ Real.exp (-(x / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos))
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(x / 2))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hu
    have h2 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hF1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (-2)
    have hF2 := (Real.continuous_arctan.continuousAt.tendsto.comp hu).const_mul 2
    have hF3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    simpa [F] using (hF1.sub hF2).add hF3
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    integrableOn_odlyzko_real_erh htend
  simp only [F, zero_div, neg_zero, Real.exp_zero, one_add_one_eq_two, Real.arctan_one] at hFTC
  linarith

private lemma integrableOn_min_sq_one_div_exp_half :
    IntegrableOn (fun t : ℝ ↦ min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))))
      (Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))) (Ioi 0) :=
    ((continuous_id.pow 2).min continuous_const).continuousOn.div
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
        (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).continuousOn
      fun t ht ↦ (exp_half_sub_exp_neg_half_pos (mem_Ioi.mp ht)).ne'
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul
    (2 * Real.exp (1 / 2))).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hden_pos : 0 < Real.exp (t / 2) - Real.exp (-(t / 2)) := exp_half_sub_exp_neg_half_pos ht0
  have hmin_nn : 0 ≤ min (t ^ 2) 1 := le_min (sq_nonneg t) zero_le_one
  rw [Real.norm_of_nonneg (div_nonneg hmin_nn hden_pos.le)]
  by_cases ht1 : t ≤ 1
  · have hden_ge : t / 2 ≤ Real.exp (t / 2) - Real.exp (-(t / 2)) := by
      have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have h2 : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hdiv : min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))) ≤ 2 := by
      calc min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))
          ≤ t ^ 2 / (t / 2) := div_le_div₀ (sq_nonneg t) (min_le_left _ _) (by linarith) hden_ge
        _ = 2 * t := by field_simp
        _ ≤ 2 := by linarith
    have hexp_ge : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))
        ≤ 2 := hdiv
      _ ≤ 2 * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t)) := by nlinarith
      _ = 2 * Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
  · push Not at ht1
    have he1 : Real.exp (-t) ≤ 1 / 2 := by
      have h2 : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
      linarith
    have hden_ge : Real.exp (t / 2) / 2 ≤ Real.exp (t / 2) - Real.exp (-(t / 2)) := by
      have hfac : Real.exp (t / 2) - Real.exp (-(t / 2)) =
          Real.exp (t / 2) * (1 - Real.exp (-t)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [hfac]
      nlinarith [Real.exp_pos (t / 2)]
    have hdiv : min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))) ≤
        2 * Real.exp (-(1 / 2 : ℝ) * t) := by
      calc min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))
          ≤ 1 / (Real.exp (t / 2) / 2) :=
            div_le_div₀ zero_le_one (min_le_right _ _) (by positivity) hden_ge
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
            rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring, Real.exp_neg]
            field_simp
    have h1 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * t)]

private lemma integrableOn_exp_half_mul_min_sq_one_div_exp_sub :
    IntegrableOn (fun t : ℝ ↦
      Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t))) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦
      Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t))) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).mul
      ((continuous_id.pow 2).min continuous_const)).continuousOn.div
      (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      fun t ht ↦ (exp_sub_exp_neg_pos (mem_Ioi.mp ht)).ne'
  refine (integrableOn_min_sq_one_div_exp_half.const_mul 1).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hden_pos : 0 < Real.exp t - Real.exp (-t) := exp_sub_exp_neg_pos ht0
  have hhalf_pos : 0 < Real.exp (t / 2) - Real.exp (-(t / 2)) := exp_half_sub_exp_neg_half_pos ht0
  have hmin_nn : 0 ≤ min (t ^ 2) 1 := le_min (sq_nonneg t) zero_le_one
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hmin_nn) hden_pos.le),
    one_mul]
  have hfac : Real.exp t - Real.exp (-t) =
      (Real.exp (t / 2) - Real.exp (-(t / 2))) * (Real.exp (t / 2) + Real.exp (-(t / 2))) := by
    have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hrew : Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t)) =
      min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))) *
        (Real.exp (t / 2) / (Real.exp (t / 2) + Real.exp (-(t / 2)))) := by
    rw [hfac, div_eq_mul_inv, mul_inv]
    ring
  rw [hrew]
  have hrat : Real.exp (t / 2) / (Real.exp (t / 2) + Real.exp (-(t / 2))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.exp_pos (-(t / 2))]
  calc min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))) *
        (Real.exp (t / 2) / (Real.exp (t / 2) + Real.exp (-(t / 2))))
      ≤ min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))) * 1 :=
        mul_le_mul_of_nonneg_left hrat (div_nonneg hmin_nn hhalf_pos.le)
    _ = min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))) := mul_one _

/-- Dominated convergence for the real-place Barner archimedean integral of `odlyzkoKernel T`. -/
theorem tendsto_barnerReal_integral_odlyzkoKernel :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (Real.exp (t / 2) * (odlyzkoKernel T t + odlyzkoKernel T (-t)) -
          2 * odlyzkoKernel T 0) / (Real.exp t - Real.exp (-t)))
      atTop (𝓝 1) := by
  rw [← integral_odlyzko_real_uncond]
  obtain ⟨C, hC0, hC⟩ := one_sub_odlyzkoBump_le
  set limitFn : ℝ → ℝ := fun t ↦
    (2 * Real.exp (t / 2) / Real.cosh (t / 2) - 2) / (Real.exp t - Real.exp (-t))
  have hlim_int : IntegrableOn limitFn (Ioi 0) :=
    integrableOn_odlyzko_real_uncond.congr_fun
      (fun t ht ↦ (odlyzko_real_uncond_eqOn ht).symm) measurableSet_Ioi
  set bound : ℝ → ℝ := fun t ↦
    ‖limitFn t‖ + 2 * C * (Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t)))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    hlim_int.norm.add (integrableOn_exp_half_mul_min_sq_one_div_exp_sub.const_mul (2 * C))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop) bound
    ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hc : ContinuousOn (fun t : ℝ ↦
        (Real.exp (t / 2) * (odlyzkoKernel T t + odlyzkoKernel T (-t)) -
          2 * odlyzkoKernel T 0) / (Real.exp t - Real.exp (-t))) (Ioi 0) :=
      (((Real.continuous_exp.comp (continuous_id.div_const 2)).mul
        ((contDiff_odlyzkoKernel hTpos).continuous.add
          ((contDiff_odlyzkoKernel hTpos).continuous.comp continuous_neg))).sub
        continuous_const).continuousOn.div
        (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
        fun t ht ↦ (exp_sub_exp_neg_pos (mem_Ioi.mp ht)).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < Real.exp t - Real.exp (-t) := exp_sub_exp_neg_pos ht0
    have hsplit : (Real.exp (t / 2) * (odlyzkoKernel T t + odlyzkoKernel T (-t)) -
        2 * odlyzkoKernel T 0) / (Real.exp t - Real.exp (-t)) =
        limitFn t -
          2 * Real.exp (t / 2) * (1 - odlyzkoBump T t) /
            (Real.cosh (t / 2) * (Real.exp t - Real.exp (-t))) := by
      rw [odlyzkoKernel_neg, odlyzkoKernel_zero hTpos]
      simp only [limitFn, odlyzkoKernel]
      have hcosh : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hden_ne : Real.exp t - Real.exp (-t) ≠ 0 := hden_pos.ne'
      field_simp [hcosh, hden_ne]
      ring
    rw [hsplit]
    have hdiff_le : ‖2 * Real.exp (t / 2) * (1 - odlyzkoBump T t) /
        (Real.cosh (t / 2) * (Real.exp t - Real.exp (-t)))‖ ≤
        2 * C * (Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t))) := by
      have h1sub := hC hT t
      have h1nn : 0 ≤ 1 - odlyzkoBump T t := h1sub.1
      rw [Real.norm_of_nonneg (div_nonneg (by positivity)
        (mul_nonneg (Real.cosh_pos _).le hden_pos.le))]
      have hcosh_ge : 1 ≤ Real.cosh (t / 2) := Real.one_le_cosh _
      calc 2 * Real.exp (t / 2) * (1 - odlyzkoBump T t) /
            (Real.cosh (t / 2) * (Real.exp t - Real.exp (-t)))
          ≤ 2 * Real.exp (t / 2) * (C * min (t ^ 2) 1) / (1 * (Real.exp t - Real.exp (-t))) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left h1sub.2 (by positivity))
              (by linarith) (mul_le_mul_of_nonneg_right hcosh_ge hden_pos.le)
        _ = 2 * C * (Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t))) := by ring
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hdiff_le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 := tendsto_odlyzkoKernel t
    have h2 := tendsto_odlyzkoKernel (-t)
    have h0 : Tendsto (fun T : ℝ ↦ odlyzkoKernel T 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact (odlyzkoKernel_zero hT).symm)
    have hnum := (((h1.add h2).const_mul (Real.exp (t / 2))).sub (h0.const_mul 2)).div_const
      (Real.exp t - Real.exp (-t))
    convert hnum using 2
    rw [neg_div, Real.cosh_neg]
    ring

/-- Dominated convergence for the complex-place Barner archimedean integral of `odlyzkoKernel T`. -/
theorem tendsto_barnerComplex_integral_odlyzkoKernel :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (odlyzkoKernel T t + odlyzkoKernel T (-t) - 2 * odlyzkoKernel T 0) /
          (Real.exp (t / 2) - Real.exp (-(t / 2))))
      atTop (𝓝 (-(2 * Real.log 2))) := by
  rw [← integral_odlyzko_complex_uncond]
  obtain ⟨C, hC0, hC⟩ := one_sub_odlyzkoBump_le
  set limitFn : ℝ → ℝ := fun t ↦
    (2 / Real.cosh (t / 2) - 2) / (Real.exp (t / 2) - Real.exp (-(t / 2)))
  have hlim_int : IntegrableOn limitFn (Ioi 0) :=
    integrableOn_odlyzko_complex_uncond.congr_fun
      (fun t ht ↦ (odlyzko_complex_uncond_eqOn ht).symm) measurableSet_Ioi
  set bound : ℝ → ℝ := fun t ↦
    ‖limitFn t‖ + 2 * C * (min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    hlim_int.norm.add (integrableOn_min_sq_one_div_exp_half.const_mul (2 * C))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop) bound
    ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hc : ContinuousOn (fun t : ℝ ↦
        (odlyzkoKernel T t + odlyzkoKernel T (-t) - 2 * odlyzkoKernel T 0) /
          (Real.exp (t / 2) - Real.exp (-(t / 2)))) (Ioi 0) :=
      (((contDiff_odlyzkoKernel hTpos).continuous.add
        ((contDiff_odlyzkoKernel hTpos).continuous.comp continuous_neg)).sub
        continuous_const).continuousOn.div
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
          (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).continuousOn
        fun t ht ↦ (exp_half_sub_exp_neg_half_pos (mem_Ioi.mp ht)).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < Real.exp (t / 2) - Real.exp (-(t / 2)) :=
      exp_half_sub_exp_neg_half_pos ht0
    have hsplit : (odlyzkoKernel T t + odlyzkoKernel T (-t) - 2 * odlyzkoKernel T 0) /
        (Real.exp (t / 2) - Real.exp (-(t / 2))) =
        limitFn t -
          2 * (1 - odlyzkoBump T t) /
            (Real.cosh (t / 2) * (Real.exp (t / 2) - Real.exp (-(t / 2)))) := by
      rw [odlyzkoKernel_neg, odlyzkoKernel_zero hTpos]
      simp only [limitFn, odlyzkoKernel]
      have hcosh : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hden_ne : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := hden_pos.ne'
      field_simp [hcosh, hden_ne]
      ring
    rw [hsplit]
    have hdiff_le : ‖2 * (1 - odlyzkoBump T t) /
        (Real.cosh (t / 2) * (Real.exp (t / 2) - Real.exp (-(t / 2))))‖ ≤
        2 * C * (min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))) := by
      have h1sub := hC hT t
      have h1nn : 0 ≤ 1 - odlyzkoBump T t := h1sub.1
      rw [Real.norm_of_nonneg (div_nonneg (by positivity)
        (mul_nonneg (Real.cosh_pos _).le hden_pos.le))]
      have hcosh_ge : 1 ≤ Real.cosh (t / 2) := Real.one_le_cosh _
      calc 2 * (1 - odlyzkoBump T t) /
            (Real.cosh (t / 2) * (Real.exp (t / 2) - Real.exp (-(t / 2))))
          ≤ 2 * (C * min (t ^ 2) 1) / (1 * (Real.exp (t / 2) - Real.exp (-(t / 2)))) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left h1sub.2 zero_le_two)
              (by linarith) (mul_le_mul_of_nonneg_right hcosh_ge hden_pos.le)
        _ = 2 * C * (min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))) := by ring
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hdiff_le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 := tendsto_odlyzkoKernel t
    have h2 := tendsto_odlyzkoKernel (-t)
    have h0 : Tendsto (fun T : ℝ ↦ odlyzkoKernel T 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact (odlyzkoKernel_zero hT).symm)
    have hnum := ((h1.add h2).sub (h0.const_mul 2)).div_const
      (Real.exp (t / 2) - Real.exp (-(t / 2)))
    convert hnum using 2
    rw [neg_div, Real.cosh_neg]
    ring

/-- Dominated convergence for the real-place Barner archimedean integral of `odlyzkoBump T`. -/
theorem tendsto_barnerReal_integral_odlyzkoBump :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (Real.exp (t / 2) * (odlyzkoBump T t + odlyzkoBump T (-t)) -
          2 * odlyzkoBump T 0) / (Real.exp t - Real.exp (-t)))
      atTop (𝓝 (Real.log 2 + Real.pi / 2)) := by
  rw [← integral_odlyzko_real_erh]
  obtain ⟨C, hC0, hC⟩ := one_sub_odlyzkoBump_le
  set limitFn : ℝ → ℝ := fun t ↦ (2 * Real.exp (t / 2) - 2) / (Real.exp t - Real.exp (-t))
  have hlim_int : IntegrableOn limitFn (Ioi 0) :=
    integrableOn_odlyzko_real_erh.congr_fun
      (fun t ht ↦ (odlyzko_real_erh_eqOn ht).symm) measurableSet_Ioi
  set bound : ℝ → ℝ := fun t ↦
    ‖limitFn t‖ + 2 * C * (Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t)))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    hlim_int.norm.add (integrableOn_exp_half_mul_min_sq_one_div_exp_sub.const_mul (2 * C))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop) bound
    ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hc : ContinuousOn (fun t : ℝ ↦
        (Real.exp (t / 2) * (odlyzkoBump T t + odlyzkoBump T (-t)) -
          2 * odlyzkoBump T 0) / (Real.exp t - Real.exp (-t))) (Ioi 0) :=
      (((Real.continuous_exp.comp (continuous_id.div_const 2)).mul
        ((contDiff_odlyzkoBump hTpos).continuous.add
          ((contDiff_odlyzkoBump hTpos).continuous.comp continuous_neg))).sub
        continuous_const).continuousOn.div
        (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
        fun t ht ↦ (exp_sub_exp_neg_pos (mem_Ioi.mp ht)).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < Real.exp t - Real.exp (-t) := exp_sub_exp_neg_pos ht0
    have hsplit : (Real.exp (t / 2) * (odlyzkoBump T t + odlyzkoBump T (-t)) -
        2 * odlyzkoBump T 0) / (Real.exp t - Real.exp (-t)) =
        limitFn t -
          2 * Real.exp (t / 2) * (1 - odlyzkoBump T t) / (Real.exp t - Real.exp (-t)) := by
      rw [odlyzkoBump_neg, odlyzkoBump_zero hTpos]
      simp only [limitFn]
      have hden_ne : Real.exp t - Real.exp (-t) ≠ 0 := hden_pos.ne'
      field_simp [hden_ne]
      ring
    rw [hsplit]
    have hdiff_le : ‖2 * Real.exp (t / 2) * (1 - odlyzkoBump T t) /
        (Real.exp t - Real.exp (-t))‖ ≤
        2 * C * (Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t))) := by
      have h1sub := hC hT t
      have h1nn : 0 ≤ 1 - odlyzkoBump T t := h1sub.1
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
      calc 2 * Real.exp (t / 2) * (1 - odlyzkoBump T t) / (Real.exp t - Real.exp (-t))
          ≤ 2 * Real.exp (t / 2) * (C * min (t ^ 2) 1) / (Real.exp t - Real.exp (-t)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1sub.2 (by positivity))
              hden_pos.le
        _ = 2 * C * (Real.exp (t / 2) * min (t ^ 2) 1 / (Real.exp t - Real.exp (-t))) := by ring
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hdiff_le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 := tendsto_odlyzkoBump t
    have h2 := tendsto_odlyzkoBump (-t)
    have h0 : Tendsto (fun T : ℝ ↦ odlyzkoBump T 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact (odlyzkoBump_zero hT).symm)
    have hnum := (((h1.add h2).const_mul (Real.exp (t / 2))).sub (h0.const_mul 2)).div_const
      (Real.exp t - Real.exp (-t))
    convert hnum using 2
    ring

/-- Dominated convergence for the complex-place Barner archimedean integral of `odlyzkoBump T`. -/
theorem tendsto_barnerComplex_integral_odlyzkoBump :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (odlyzkoBump T t + odlyzkoBump T (-t) - 2 * odlyzkoBump T 0) /
          (Real.exp (t / 2) - Real.exp (-(t / 2))))
      atTop (𝓝 0) := by
  have hzero : 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) := by simp
  rw [hzero]
  obtain ⟨C, hC0, hC⟩ := one_sub_odlyzkoBump_le
  set bound : ℝ → ℝ := fun t ↦
    2 * C * (min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2))))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    integrableOn_min_sq_one_div_exp_half.const_mul (2 * C)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop) bound
    ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hc : ContinuousOn (fun t : ℝ ↦
        (odlyzkoBump T t + odlyzkoBump T (-t) - 2 * odlyzkoBump T 0) /
          (Real.exp (t / 2) - Real.exp (-(t / 2)))) (Ioi 0) :=
      (((contDiff_odlyzkoBump hTpos).continuous.add
        ((contDiff_odlyzkoBump hTpos).continuous.comp continuous_neg)).sub
        continuous_const).continuousOn.div
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
          (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).continuousOn
        fun t ht ↦ (exp_half_sub_exp_neg_half_pos (mem_Ioi.mp ht)).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < Real.exp (t / 2) - Real.exp (-(t / 2)) :=
      exp_half_sub_exp_neg_half_pos ht0
    have h1sub := hC hT t
    have h1nn : 0 ≤ 1 - odlyzkoBump T t := h1sub.1
    have hrew : (odlyzkoBump T t + odlyzkoBump T (-t) - 2 * odlyzkoBump T 0) /
        (Real.exp (t / 2) - Real.exp (-(t / 2))) =
        -(2 * (1 - odlyzkoBump T t) / (Real.exp (t / 2) - Real.exp (-(t / 2)))) := by
      rw [odlyzkoBump_neg, odlyzkoBump_zero hTpos]
      ring
    rw [hrew, norm_neg, Real.norm_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
    calc 2 * (1 - odlyzkoBump T t) / (Real.exp (t / 2) - Real.exp (-(t / 2)))
        ≤ 2 * (C * min (t ^ 2) 1) / (Real.exp (t / 2) - Real.exp (-(t / 2))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1sub.2 zero_le_two) hden_pos.le
      _ = 2 * C * (min (t ^ 2) 1 / (Real.exp (t / 2) - Real.exp (-(t / 2)))) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 := tendsto_odlyzkoBump t
    have h2 := tendsto_odlyzkoBump (-t)
    have h0 : Tendsto (fun T : ℝ ↦ odlyzkoBump T 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact (odlyzkoBump_zero hT).symm)
    have hnum := ((h1.add h2).sub (h0.const_mul 2)).div_const
      (Real.exp (t / 2) - Real.exp (-(t / 2)))
    convert hnum using 2
    ring

end TauTrack.ExplicitFormula
