module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
# The Bessel function `K_ν`

For `x > 0` and complex `ν`,

  `K_ν(x) = ½ ∫₀^∞ e^{−(x/2)(t + 1/t)} t^{ν−1} dt`   (`besselK`),

that is, half the Mellin transform at `ν` of the kernel `t ↦ e^{−(x/2)(t + 1/t)}`
(`besselKernel`). With `t = e^u` this is `∫₀^∞ e^{−x cosh u} cosh(νu) du`.

* `mellinConvergent_besselKernel`: the integral converges for every `ν` (the kernel decays
  exponentially at `0` and at `∞`).
* `besselK_neg`: **`K_{−ν} = K_ν`** (substitute `t ↦ 1/t`).
* `mellin_exp_neg_add_div`: **`∫₀^∞ e^{−at − b/t} t^{ν−1} dt = 2 (b/a)^{ν/2} K_ν(2√(ab))`** for
  `a, b > 0` (substitute `t ↦ √(b/a)·t`). This is the form in which `K_ν` enters the Fourier
  expansion of the Eisenstein series.
* `integral_gauss_sub_inv`: `∫₀^∞ e^{−b(w − 1/w)²} dw = ½√(π/b)` (Cauchy–Schlömilch).
* `besselK_one_half`: **`K_{1/2}(x) = √(π/(2x)) e^{−x}`**.

Not proved here: the differential equation `x²K″ + xK′ = (x² + ν²)K`, the recurrences, and
the asymptotics `K_ν(x) ∼ √(π/(2x)) e^{−x}` for general `ν`.

That this integral is the standard `K_ν` is DLMF 10.32.10 after the substitution `t ↦ xt/2`
(reference from memory, recorded in `docs/PROOF-OUTLINES.md`).

Batch S27(b), first part (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Real Set Filter Asymptotics MeasureTheory
open scoped Topology

namespace TauTrack

/-! ## The kernel -/

/-- The kernel `e^{−(x/2)(t + 1/t)}`. -/
noncomputable def besselKernel (x t : ℝ) : ℝ := Real.exp (-(x / 2) * (t + t⁻¹))

theorem besselKernel_pos (x t : ℝ) : 0 < besselKernel x t := Real.exp_pos _

theorem besselKernel_inv (x t : ℝ) : besselKernel x t⁻¹ = besselKernel x t := by
  unfold besselKernel
  rw [inv_inv, add_comm]

theorem continuousOn_besselKernel (x : ℝ) : ContinuousOn (besselKernel x) (Ioi 0) := by
  unfold besselKernel
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (continuousOn_id.add (continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne')))

theorem besselKernel_le_exp {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    besselKernel x t ≤ Real.exp (-(x / 2) * t) := by
  apply Real.exp_le_exp.mpr
  have h : 0 < t⁻¹ := inv_pos.mpr ht
  nlinarith [mul_pos hx h]

theorem isBigO_besselKernel_atTop {x : ℝ} (hx : 0 < x) :
    (fun t : ℝ => (besselKernel x t : ℂ)) =O[atTop] fun t => Real.exp (-(x / 2) * t) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg (besselKernel_pos x t).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact besselKernel_le_exp hx ht

theorem isBigO_besselKernel_zero {x : ℝ} (hx : 0 < x) (b : ℝ) :
    (fun t : ℝ => (besselKernel x t : ℂ)) =O[𝓝[>] 0] (· ^ (-b)) := by
  have h1 := (isBigO_besselKernel_atTop hx).comp_tendsto tendsto_inv_nhdsGT_zero
  have h2 := (isLittleO_exp_neg_mul_rpow_atTop (half_pos hx) b).isBigO.comp_tendsto
    tendsto_inv_nhdsGT_zero
  refine (h1.trans h2).congr' ?_ ?_
  · exact Eventually.of_forall fun t => by simp [besselKernel_inv]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) ≤ t := (mem_Ioi.mp ht).le
    simp only [Function.comp_apply]
    rw [Real.inv_rpow ht0, Real.rpow_neg ht0]

/-- **The integral defining `K_ν(x)` converges for every `ν`.** -/
theorem mellinConvergent_besselKernel {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    MellinConvergent (fun t : ℝ => (besselKernel x t : ℂ)) ν :=
  mellinConvergent_of_isBigO_rpow_exp (half_pos hx)
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_besselKernel x)).locallyIntegrableOn measurableSet_Ioi)
    (isBigO_besselKernel_atTop hx) (isBigO_besselKernel_zero hx (ν.re - 1)) (by linarith)

/-! ## The function `K_ν` -/

/-- **The Bessel function** `K_ν(x) = ½ ∫₀^∞ e^{−(x/2)(t + 1/t)} t^{ν−1} dt`. -/
noncomputable def besselK (ν : ℂ) (x : ℝ) : ℂ :=
  (1 / 2) * mellin (fun t : ℝ => (besselKernel x t : ℂ)) ν

/-- **`K_{−ν} = K_ν`.** -/
theorem besselK_neg (ν : ℂ) (x : ℝ) : besselK (-ν) x = besselK ν x := by
  unfold besselK
  rw [← mellin_comp_inv]
  simp_rw [besselKernel_inv]

/-- **`∫₀^∞ e^{−at − b/t} t^{ν−1} dt = 2 (b/a)^{ν/2} K_ν(2√(ab))`** for `a, b > 0`. -/
theorem mellin_exp_neg_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ν : ℂ) :
    mellin (fun t : ℝ => (Real.exp (-a * t - b / t) : ℂ)) ν =
      2 * ((Real.sqrt (b / a) : ℝ) : ℂ) ^ ν * besselK ν (2 * Real.sqrt (a * b)) := by
  have hα : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hβ : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hαα : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hββ : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  have hc0 : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have e : (fun t : ℝ => (Real.exp (-a * t - b / t) : ℂ)) =
      fun t => (besselKernel (2 * Real.sqrt (a * b)) ((Real.sqrt (b / a))⁻¹ * t) : ℂ) := by
    funext t
    congr 1
    unfold besselKernel
    congr 1
    rw [Real.sqrt_mul ha.le, Real.sqrt_div hb.le]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · nth_rewrite 1 [← hαα]
      nth_rewrite 1 [← hββ]
      field_simp
      ring
  rw [e, mellin_comp_mul_left (fun t : ℝ => (besselKernel (2 * Real.sqrt (a * b)) t : ℂ)) ν
      (inv_pos.mpr hc0), besselK, smul_eq_mul, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hc0.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg, inv_inv]
  ring

/-! ## The value at `ν = 1/2` -/

/-- Cauchy–Schlömilch: `∫₀^∞ e^{−b(w − 1/w)²} dw = ½ √(π/b)`. -/
theorem integral_gauss_sub_inv {b : ℝ} (hb : 0 < b) :
    ∫ w in Ioi (0 : ℝ), Real.exp (-b * (w - w⁻¹) ^ 2) = Real.sqrt (π / b) / 2 := by
  set φ : ℝ → ℝ := fun w => w - w⁻¹ with hφ
  set φ' : ℝ → ℝ := fun w => 1 + (w ^ 2)⁻¹ with hφ'
  set H : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2) with hH
  have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' w) (Ioi 0) w := by
    intro w hw
    have h : HasDerivAt (fun y : ℝ => y - y⁻¹) (1 - -(w ^ 2)⁻¹) w :=
      (hasDerivAt_id' w).sub (hasDerivAt_inv (mem_Ioi.mp hw).ne')
    have e : (1 : ℝ) - -(w ^ 2)⁻¹ = 1 + (w ^ 2)⁻¹ := by ring
    rw [e] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := by
    have hmono : StrictMonoOn φ (Ioi 0) := by
      intro u hu v hv huv
      have h : v⁻¹ < u⁻¹ := (inv_lt_inv₀ (mem_Ioi.mp hv) (mem_Ioi.mp hu)).mpr huv
      simp only [hφ]
      linarith
    exact hmono.injOn
  have himage : φ '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun u => ?_
    have hr : Real.sqrt (u ^ 2 + 4) ^ 2 = u ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have h1 : |u| < Real.sqrt (u ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have h2 := neg_abs_le u
    have hw : 0 < (u + Real.sqrt (u ^ 2 + 4)) / 2 := by linarith
    refine ⟨(u + Real.sqrt (u ^ 2 + 4)) / 2, hw, ?_⟩
    have hmul : (u + Real.sqrt (u ^ 2 + 4)) / 2 * ((u + Real.sqrt (u ^ 2 + 4)) / 2 - u) = 1 := by
      linear_combination (1 / 4 : ℝ) * hr
    have hinv := eq_inv_of_mul_eq_one_right hmul
    simp only [hφ]
    rw [← hinv]
    ring
  have hint : IntegrableOn (fun w => |φ' w| • H (φ w)) (Ioi 0) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      himage]
    exact (integrable_exp_neg_mul_sq hb).integrableOn
  have hφ'pos : ∀ w, 0 < φ' w := fun w => by simp only [hφ']; positivity
  have hsum : ∫ w in Ioi 0, |φ' w| • H (φ w) = Real.sqrt (π / b) := by
    rw [← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, himage,
      setIntegral_univ]
    exact integral_gaussian b
  have hcont : ContinuousOn (fun w => H (φ w)) (Ioi 0) := by
    simp only [hH, hφ]
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_id.sub (continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne')).pow 2))
  have hI1 : IntegrableOn (fun w => H (φ w)) (Ioi 0) := by
    refine Integrable.mono' hint (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w _ => ?_)
    have hH0 : 0 < H (φ w) := Real.exp_pos _
    have h1 : 1 ≤ φ' w := by
      simp only [hφ']
      have : 0 ≤ (w ^ 2)⁻¹ := by positivity
      linarith
    rw [Real.norm_of_nonneg hH0.le, abs_of_pos (hφ'pos w), smul_eq_mul]
    nlinarith
  have hI2 : IntegrableOn (fun w => (w ^ 2)⁻¹ * H (φ w)) (Ioi 0) := by
    refine (hint.sub hI1).congr_fun (fun w _ => ?_) measurableSet_Ioi
    change |φ' w| • H (φ w) - H (φ w) = (w ^ 2)⁻¹ * H (φ w)
    rw [abs_of_pos (hφ'pos w), smul_eq_mul]
    simp only [hφ']
    ring
  have hJ : ∫ w in Ioi (0 : ℝ), (w ^ 2)⁻¹ * H (φ w) = ∫ w in Ioi (0 : ℝ), H (φ w) := by
    rw [← integral_comp_rpow_Ioi (fun w => H (φ w)) (p := -1) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : (0 : ℝ) < w := hw
    have e1 : w ^ ((-1 : ℝ) - 1) = (w ^ 2)⁻¹ := by
      have : ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_neg hw0.le, Real.rpow_natCast]
    have e2 : w ^ (-1 : ℝ) = w⁻¹ := by
      rw [Real.rpow_neg hw0.le, Real.rpow_one]
    simp only [smul_eq_mul, e1, e2, hH, hφ, inv_inv, abs_neg, abs_one, one_mul]
    congr 2
    ring
  have hsplit : ∫ w in Ioi 0, |φ' w| • H (φ w) =
      (∫ w in Ioi (0 : ℝ), H (φ w)) + ∫ w in Ioi (0 : ℝ), (w ^ 2)⁻¹ * H (φ w) := by
    rw [← integral_add hI1 hI2]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    change |φ' w| • H (φ w) = H (φ w) + (w ^ 2)⁻¹ * H (φ w)
    rw [abs_of_pos (hφ'pos w), smul_eq_mul]
    simp only [hφ']
    ring
  rw [hsum, hJ] at hsplit
  change ∫ w in Ioi (0 : ℝ), H (φ w) = _
  linarith

/-- **`K_{1/2}(x) = √(π/(2x)) e^{−x}`.** -/
theorem besselK_one_half {x : ℝ} (hx : 0 < x) :
    besselK (1 / 2) x = ((Real.sqrt (π / (2 * x)) * Real.exp (-x) : ℝ) : ℂ) := by
  have h1 := mellin_comp_rpow (fun t : ℝ => (besselKernel x t : ℂ)) 1 2
  have h2 : besselK (1 / 2) x =
      mellin (fun t : ℝ => (besselKernel x (t ^ (2 : ℝ)) : ℂ)) 1 := by
    rw [h1, besselK]
    norm_num
  have h3 : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • (besselKernel x (t ^ (2 : ℝ)) : ℂ) =
      ((Real.exp (-x) * Real.exp (-(x / 2) * (t - t⁻¹) ^ 2) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    unfold besselKernel
    rw [sub_self, Complex.cpow_zero, one_smul, ← Real.exp_add, Real.rpow_two]
    congr 2
    field_simp
    ring
  have h4 : π / (x / 2) = 2 ^ 2 * (π / (2 * x)) := by
    field_simp
  rw [h2, mellin, setIntegral_congr_fun measurableSet_Ioi h3, integral_complex_ofReal,
    integral_const_mul, integral_gauss_sub_inv (half_pos hx), h4,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  congr 1
  ring

end TauTrack
