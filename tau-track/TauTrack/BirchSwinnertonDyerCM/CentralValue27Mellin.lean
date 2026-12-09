module

public import TauTrack.BirchSwinnertonDyerCM.Curve27
public import TauTrack.BirchSwinnertonDyerCM.CentralValue27Defs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.MellinTransform

/-!
# The central value of `27a3`: the Mellin side

`docs/batches/S56-central-value-27.md`, route F, steps F2, F3 and the substitution `x = e^{−6πy}`.

With `f = η(3z)²η(9z)²` (`eta27Form`), `Lf27 = L(f, ·)` (Mathlib's `ModularForm.L`) and
`G = fermatG`, the sum of `P(x)²·P(x³)²` on the real interval:

* `L_one_eq_two_pi_mellin`: for a cusp form `g` of weight 2 on `Γ₁(N)`,
  `L(g, 1) = 2π·∫₀^∞ g(iy) dy`. (S48 has this for `η(z)²η(11z)²`; the proof is the same: Mathlib's
  `ModularForm.L_apply_of_ne_zero` and `CuspForm.Λ_eq_mellin`.)
* `rep_fermatSeries`, `ofReal_fermatG`: `fermatSeries` represents `∏(1 − qⁿ)²·∏(1 − q³ⁿ)²` on the
  unit disc, and `fermatG x` is its value at a real `x` with `|x| < 1`.
* `eta27Form_I_mul`: `f(iy) = e^{−2πy}·G(e^{−6πy})` for `y > 0`: the form is real on the imaginary
  axis and is the first rung in the variable `x = q³`.
* `integral_fermatG_eq`: the substitution `x = e^{−6πy}`:
  `∫₀¹ x^{−2/3}·G(x) dx = 6π·∫₀^∞ e^{−2πy}·G(e^{−6πy}) dy`
  (Mathlib's `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`; no integrability is needed
  for the statement).
* `mellinSide`: **`L(f, 1) = (1/3)·∫₀¹ x^{−2/3}·G(x) dx`**.

The other half of route F, `FermatSide` (`BirchSwinnertonDyerCM/CentralValue27Defs.lean`), turns this integral into
`∫₀¹ ds/(1 − s³)^{2/3}`.
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open TauCeti ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup PowerSeries
open scoped Real

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack TauTrack.ParityDescent TauTrack.EtaQuotients TauTrack.CMCurves

/-! ### F2: the central value as a Mellin integral -/

/-- **`L(g, 1) = 2π·∫₀^∞ g(iy) dy`** for a cusp form of weight 2 on `Γ₁(N)`. -/
theorem L_one_eq_two_pi_mellin {N : ℕ} [NeZero N]
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (2 : ℤ)) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) g 1 =
      2 * π * ∫ t in Ioi (0 : ℝ), g (ofComplex (I * t)) := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Gammaℂ_one, mellin,
    sub_self]
  have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) • g (ofComplex (I * t)) =
      ∫ t in Ioi (0 : ℝ), g (ofComplex (I * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [cpow_zero, one_smul]
  rw [hcongr]
  field_simp

/-! ### F3: the form on the imaginary axis -/

/-- `fermatSeries` represents `∏(1 − qⁿ)²·∏(1 − q³ⁿ)²` on the unit disc. -/
theorem rep_fermatSeries :
    Rep fermatSeries (fun q ↦ (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2) :=
  (Rep.euler.pow two_ne_zero).mul ((rep_expand Rep.euler 3 (by norm_num)).pow two_ne_zero)

/-- `fermatG` at a real point of the unit interval is the value of the product. -/
theorem ofReal_fermatG {x : ℝ} (hx : |x| < 1) :
    ((fermatG x : ℝ) : ℂ) = (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - ((x : ℂ) ^ 3) ^ (n + 1))) ^ 2 := by
  have hq : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨-, he⟩ := rep_fermatSeries _ hq
  beta_reduce at he
  rw [← he, fermatG, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

theorem qParam_I_mul (t : ℝ) :
    Function.Periodic.qParam 1 (I * (t : ℂ)) = ((Real.exp (-(2 * π * t)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  have : (2 : ℂ) * π * I * (I * t) = -(2 * π * t) := by
    rw [show (2 : ℂ) * π * I * (I * t) = 2 * π * t * (I * I) by ring, I_mul_I]
    ring
  rw [this]
  simp

/-- **`f(iy) = e^{−2πy}·G(e^{−6πy})`** for `y > 0`. -/
theorem eta27Form_I_mul {t : ℝ} (ht : 0 < t) :
    eta27Form (ofComplex (I * t)) =
      ((Real.exp (-(2 * π * t)) * fermatG (Real.exp (-(6 * π * t))) : ℝ) : ℂ) := by
  have him : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hx : |Real.exp (-(6 * π * t))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    have := Real.pi_pos
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hcube : ((Real.exp (-(6 * π * t)) : ℝ) : ℂ) = ((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 3 := by
    rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [ofComplex_apply_of_im_pos him, eta27Form_eq_prod]
  change Function.Periodic.qParam 1 (I * (t : ℂ)) *
      (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (I * (t : ℂ)) ^ 3) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (I * (t : ℂ)) ^ 9) ^ (n + 1))) ^ 2 = _
  rw [qParam_I_mul, Complex.ofReal_mul, ofReal_fermatG hx, hcube]
  have h9 : (((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 3) ^ 3 =
      ((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 9 := by ring
  rw [h9, mul_assoc]

/-- `L(f, 1) = 2π·∫₀^∞ e^{−2πy}·G(e^{−6πy}) dy`, a real integral. -/
theorem Lf27_one_eq_integral :
    Lf27 1 = ((2 * π * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(2 * π * t)) * fermatG (Real.exp (-(6 * π * t))) : ℝ) : ℂ) := by
  rw [Lf27, L_one_eq_two_pi_mellin]
  have hcongr : ∫ t in Ioi (0 : ℝ), eta27Form (ofComplex (I * t)) =
      ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-(2 * π * t)) * fermatG (Real.exp (-(6 * π * t))) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ eta27Form_I_mul ht
  rw [hcongr, integral_complex_ofReal]
  push_cast
  rfl

/-! ### The substitution `x = e^{−6πy}` -/

theorem image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-(6 * π * t))) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.exp_pos _, ?_⟩
    have ht' : (0 : ℝ) < t := ht
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  · rintro ⟨h0, h1⟩
    refine ⟨-Real.log x / (6 * π), ?_, ?_⟩
    · have hl : Real.log x < 0 := Real.log_neg h0 h1
      show (0 : ℝ) < -Real.log x / (6 * π)
      exact div_pos (by linarith) (by positivity)
    · show Real.exp (-(6 * π * (-Real.log x / (6 * π)))) = x
      rw [show -(6 * π * (-Real.log x / (6 * π))) = Real.log x by field_simp]
      exact Real.exp_log h0

/-- `∫₀¹ x^{−2/3}·G(x) dx = 6π·∫₀^∞ e^{−2πy}·G(e^{−6πy}) dy`. -/
theorem integral_fermatG_eq :
    ∫ x in (0 : ℝ)..1, x ^ (-(2 / 3) : ℝ) * fermatG x =
      6 * π * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(2 * π * t)) * fermatG (Real.exp (-(6 * π * t))) := by
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg_Ioi]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun t ↦ -(6 * π) * Real.exp (-(6 * π * t)))]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have habs : |-(6 * π) * Real.exp (-(6 * π * t))| = 6 * π * Real.exp (-(6 * π * t)) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 6 * π),
        abs_of_pos (Real.exp_pos _)]
    have hrpow : Real.exp (-(6 * π * t)) ^ (-(2 / 3) : ℝ) = Real.exp (4 * π * t) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have hmul : Real.exp (-(6 * π * t)) * Real.exp (4 * π * t) = Real.exp (-(2 * π * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [smul_eq_mul]
    rw [habs, hrpow, ← hmul]
    ring
  · intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(6 * π) * t) (-(6 * π)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(6 * π))
    have h2 := h1.exp
    have hfun : (fun t : ℝ ↦ Real.exp (-(6 * π * t))) = fun t ↦ Real.exp (-(6 * π) * t) := by
      funext s
      congr 1
      ring
    have hval : -(6 * π) * Real.exp (-(6 * π * t)) = Real.exp (-(6 * π) * t) * -(6 * π) := by
      rw [mul_comm]
      congr 2
      ring
    rw [hfun, hval]
    exact h2.hasDerivWithinAt
  · intro a _ b _ hab
    have := Real.exp_injective hab
    have h6 : (6 * π) ≠ 0 := by positivity
    have : 6 * π * a = 6 * π * b := by linarith
    exact mul_left_cancel₀ h6 this

/-! ### The Mellin side -/

/-- **`L(f, 1) = (1/3)·∫₀¹ x^{−2/3}·G(x) dx`** for `f = η(3z)²η(9z)²`, `G(x) = P(x)²·P(x³)²`. -/
theorem mellinSide :
    Lf27 1 = (((1 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (-(2 / 3) : ℝ) * fermatG x : ℝ) : ℂ) := by
  rw [Lf27_one_eq_integral, integral_fermatG_eq]
  congr 1
  ring

end TauTrack.BirchSwinnertonDyerCM
