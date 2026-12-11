module

public import TauTrack.ExplicitFormula.ArchByParts
import Mathlib.Tactic

/-!
# The archimedean term of `ζ_K`, by parts (S75, route B′)

Weil's explicit formula for the Dedekind zeta function `ζ_K` of a number field `K`
(`dedekind_rieszWeil`) carries its archimedean term as
`rieszArch E_K u = ∫ e^{−|x|/2} E_K(e^{|x|}) (L u)(x) dx`, with `L = D² − 1/4` and
`E_K(y) = y(1 + γ_K) − y log y − r₁ G(2,2)(y) − r₂ G(1,1)(y) − (c_K + m(1 + log y))`. Here
`r₁`, `r₂` count the real and complex places, `m = r₁ + r₂ − 1` is the unit rank, `γ_K` is the
Euler–Kronecker constant, `c_K` the finite part of `ζ_K'/ζ_K` at `0`, and `G(a,d)` the
gamma correction of the poles `−(a + dn)`. This file evaluates that integral in closed form,
as `ArchByParts` does for `ζ`.

`rieszArch` is linear in `E` (`rieszArch_add`, `rieszArch_sub`, `rieszArch_smul`), so it is
enough to know it on five functions of `y = e^t`. Folding onto `t > 0` pairs `e^{−t/2} E(e^t)`
with `L v`, `v(t) = u(t) + u(−t)`, and integration by parts against `L` gives:

* `y ↦ y` and `y ↦ 1` are `e^{±t/2}`, killed by `L`: they give `u(0)` and `−u(0)`;
* `y ↦ y log y` and `y ↦ log y` are `t e^{±t/2}`, with `L(t e^{±t/2}) = ±e^{±t/2}`: they give
  `2u(0) ± ∫_0^∞ e^{±t/2} v`. The function `t e^{−t/2}` is the derivative in `s` of
  `e^{(s−1/2)t}` at `s = 0`, a Jordan block of `L` at the eigenvalue `s(s − 1) = 0`; it carries
  the zero of `ζ_K` at `s = 0`, of order `m`;
* the gamma correction `G(a,d)` is a sum over the trivial zeros `s = −(a + dn)`, and
  `e^{−t/2} G(a,d)(e^t)` is a series of eigenfunctions `e^{(s−1/2)t}` of `L` with eigenvalue
  `s(s − 1) = (a + dn)(a + dn + 1)`, which cancels the weight of each term
  (`hasSum_neg_rieszArch_rieszGammaCorrection`). The real places give the zeros `−2k` and
  the complex places the zeros `−k`, `k ≥ 1`.

## Main results

* `rieszArch_eq_integral_Ioi`: `rieszArch E u` folded onto the half-line.
* `integral_Ioi_mul_exp_mul_weilLap_even`: `t e^{ct}` against `L v`, by parts.
* `hasSum_neg_rieszArch_rieszGammaCorrection`: `−rieszArch G(a,d) u =
  Σ_n [∫_0^∞ e^{−(a+dn+1/2)t} v − (1/(a + dn) + 1/(a + dn + 1)) u(0)]`.
* `hasSum_rieszArch_dedekindRieszMain`: `rieszArch E_K u = (γ_K − 1 + c_K − m) u(0) −
  ∫_0^∞ e^{t/2} v + m ∫_0^∞ e^{−t/2} v + r₁ Σ_n [∫_0^∞ e^{−(2n+5/2)t} v − (1/(2n + 2) +
  1/(2n + 3)) u(0)] + r₂ Σ_n [∫_0^∞ e^{−(n+3/2)t} v − (1/(n + 1) + 1/(n + 2)) u(0)]`.

For `K = ℚ` (`r₁ = 1`, `r₂ = 0`, `m = 0`, `c_ℚ = log 2π`, `γ_ℚ = γ`) the last statement is
`hasSum_rieszArch_zetaRieszMain`.

Classical: Weil (1952) for the archimedean term of the explicit formula as a distribution;
Hecke (1917) for the functional equation of `ζ_K` with gamma factor `Γ_ℝ^{r₁} Γ_ℂ^{r₂}`, whose
poles at `−2k` (real places) and `−k` (complex places), `k ≥ 1`, are the trivial zeros of `ζ_K`.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology TauCeti TauCeti.LFunctions
open NumberField NumberField.InfinitePlace

/-! ### `rieszArch` is linear in `E` -/

/-- The integrand of `rieszArch E u` is integrable when `E` is continuous on `[1, ∞)`. -/
theorem integrable_rieszArch {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1)) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    Integrable fun x : ℝ ↦ cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|) * weilLap u x := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hasCompactSupport_weilLap hus).mul_left
  refine ((Complex.continuous_exp.comp
    ((continuous_ofReal.comp continuous_abs).neg.div_const 2)).mul ?_).mul (continuous_weilLap hu)
  exact hE.comp_continuous (Real.continuous_exp.comp continuous_abs)
    fun x ↦ Real.one_le_exp (abs_nonneg x)

/-- `rieszArch E u` folded onto the half-line:
`rieszArch E u = ∫_0^∞ e^{−t/2} E(e^t) (L u(t) + L u(−t)) dt`. -/
theorem rieszArch_eq_integral_Ioi {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1)) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rieszArch E u = ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) / 2) * E (Real.exp t) * (weilLap u t + weilLap u (-t)) := by
  rw [rieszArch]
  exact integral_abs_mul_eq_integral_Ioi (w := weilLap u)
    (g := fun t : ℝ ↦ cexp (-(t : ℂ) / 2) * E (Real.exp t)) (integrable_rieszArch hE hu hus)

theorem rieszArch_add {E₁ E₂ : ℝ → ℂ} (h₁ : ContinuousOn E₁ (Ici 1))
    (h₂ : ContinuousOn E₂ (Ici 1)) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rieszArch (E₁ + E₂) u = rieszArch E₁ u + rieszArch E₂ u := by
  rw [rieszArch, rieszArch, rieszArch,
    ← integral_add (integrable_rieszArch h₁ hu hus) (integrable_rieszArch h₂ hu hus)]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

theorem rieszArch_sub {E₁ E₂ : ℝ → ℂ} (h₁ : ContinuousOn E₁ (Ici 1))
    (h₂ : ContinuousOn E₂ (Ici 1)) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rieszArch (E₁ - E₂) u = rieszArch E₁ u - rieszArch E₂ u := by
  rw [rieszArch, rieszArch, rieszArch,
    ← integral_sub (integrable_rieszArch h₁ hu hus) (integrable_rieszArch h₂ hu hus)]
  congr 1
  funext x
  simp only [Pi.sub_apply]
  ring

theorem rieszArch_smul (c : ℂ) (E u : ℝ → ℂ) : rieszArch (c • E) u = c * rieszArch E u := by
  rw [rieszArch, rieszArch, ← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### `t e^{ct}` against `L` -/

/-- `t e^{ct}` against `L v`, by parts: `h = t e^{ct}` has `h'(0) = 1` and
`L h = 2c e^{ct} + (c² − 1/4) t e^{ct}`. At `c = ±1/2` this is a Jordan block of `L`. -/
theorem integral_Ioi_mul_exp_mul_weilLap_even (c : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    ∫ t in Ioi (0 : ℝ), ((t * Real.exp (c * t) : ℝ) : ℂ) * (weilLap u t + weilLap u (-t)) =
      2 * u 0 + 2 * (c : ℂ) * (∫ t in Ioi (0 : ℝ), (Real.exp (c * t) : ℂ) * (u t + u (-t))) +
        ((c : ℂ) ^ 2 - 1 / 4) *
          ∫ t in Ioi (0 : ℝ), ((t * Real.exp (c * t) : ℝ) : ℂ) * (u t + u (-t)) := by
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * t)) t :=
    (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t * Real.exp (c * t))
      ((1 + c * t) * Real.exp (c * t)) t :=
    ((hasDerivAt_id' t).mul (he t)).congr_deriv (by ring)
  have hd' (t : ℝ) : HasDerivAt (fun t ↦ (1 + c * t) * Real.exp (c * t))
      ((2 * c + c ^ 2 * t) * Real.exp (c * t)) t :=
    ((((hasDerivAt_id' t).const_mul c).const_add 1).mul (he t)).congr_deriv (by ring)
  have hv : Continuous fun t ↦ u t + u (-t) :=
    hu.continuous.add (hu.continuous.comp continuous_neg)
  have hvs := hasCompactSupport_add_comp_neg hus
  have hi1 : IntegrableOn (fun t ↦ (Real.exp (c * t) : ℂ) * (u t + u (-t))) (Ioi 0) :=
    (((continuous_ofReal.comp (by fun_prop)).mul hv).integrable_of_hasCompactSupport
      hvs.mul_left).integrableOn
  have hi2 : IntegrableOn (fun t ↦ ((t * Real.exp (c * t) : ℝ) : ℂ) * (u t + u (-t))) (Ioi 0) :=
    (((continuous_ofReal.comp (by fun_prop)).mul hv).integrable_of_hasCompactSupport
      hvs.mul_left).integrableOn
  have hsplit : ∫ t in Ioi (0 : ℝ), (((2 * c + c ^ 2 * t) * Real.exp (c * t) -
        t * Real.exp (c * t) / 4 : ℝ) : ℂ) * (u t + u (-t)) =
      2 * (c : ℂ) * (∫ t in Ioi (0 : ℝ), (Real.exp (c * t) : ℂ) * (u t + u (-t))) +
        ((c : ℂ) ^ 2 - 1 / 4) *
          ∫ t in Ioi (0 : ℝ), ((t * Real.exp (c * t) : ℝ) : ℂ) * (u t + u (-t)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    push_cast
    ring
  rw [integral_Ioi_mul_weilLap_even hd hd' (by fun_prop) hu hus, hsplit]
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one, ofReal_one]
  ring

/-! ### The table: `rieszArch` on `y`, `y log y`, `1`, `log y` -/

theorem cexp_neg_ofReal_div_two (t : ℝ) : cexp (-(t : ℂ) / 2) = (Real.exp (-(t / 2)) : ℂ) := by
  rw [ofReal_exp]
  congr 1
  push_cast
  ring

/-- `E(y) = y` is `e^{t/2}` on the half-line, killed by `L`: `rieszArch y u = u(0)`. -/
theorem rieszArch_ofReal {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rieszArch (fun y ↦ (y : ℂ)) u = u 0 := by
  rw [rieszArch_eq_integral_Ioi continuous_ofReal.continuousOn hu hus]
  have h (t : ℝ) : cexp (-(t : ℂ) / 2) * ((Real.exp t : ℝ) : ℂ) = (Real.exp (1 / 2 * t) : ℂ) := by
    rw [cexp_neg_ofReal_div_two, ← ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_Ioi_exp_mul_weilLap_even (1 / 2) hu hus]
  push_cast
  ring

/-- `E(y) = y log y` is `t e^{t/2}`: `rieszArch (y log y) u = 2u(0) + ∫_0^∞ e^{t/2} v`. -/
theorem rieszArch_mul_log {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rieszArch (fun y ↦ ((y * Real.log y : ℝ) : ℂ)) u =
      2 * u 0 + ∫ t in Ioi (0 : ℝ), (Real.exp (t / 2) : ℂ) * (u t + u (-t)) := by
  have hYL : ContinuousOn (fun y : ℝ ↦ ((y * Real.log y : ℝ) : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (continuousOn_id.mul (Real.continuousOn_log.mono
      fun y hy ↦ (zero_lt_one.trans_le (mem_Ici.mp hy)).ne'))
  rw [rieszArch_eq_integral_Ioi hYL hu hus]
  have h (t : ℝ) : cexp (-(t : ℂ) / 2) * ((Real.exp t * Real.log (Real.exp t) : ℝ) : ℂ) =
      ((t * Real.exp (1 / 2 * t) : ℝ) : ℂ) := by
    rw [Real.log_exp, cexp_neg_ofReal_div_two, ← ofReal_mul]
    congr 1
    rw [show (1 / 2 : ℝ) * t = -(t / 2) + t by ring, Real.exp_add]
    ring
  simp_rw [h]
  rw [integral_Ioi_mul_exp_mul_weilLap_even (1 / 2) hu hus]
  simp_rw [show ∀ t : ℝ, 1 / 2 * t = t / 2 from fun t ↦ by ring]
  push_cast
  ring

/-- `E(y) = 1` is `e^{−t/2}`, killed by `L`: `rieszArch 1 u = −u(0)`. -/
theorem rieszArch_one {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rieszArch 1 u = -u 0 := by
  rw [rieszArch_eq_integral_Ioi (E := 1) continuousOn_const hu hus]
  have h (t : ℝ) : cexp (-(t : ℂ) / 2) * (1 : ℝ → ℂ) (Real.exp t) =
      (Real.exp (-(1 / 2) * t) : ℂ) := by
    rw [Pi.one_apply, mul_one, cexp_neg_ofReal_div_two]
    congr 2
    ring
  simp_rw [h]
  rw [integral_Ioi_exp_mul_weilLap_even (-(1 / 2)) hu hus]
  push_cast
  ring

/-- `E(y) = log y` is `t e^{−t/2}`, a Jordan block of `L` at `0`:
`rieszArch (log y) u = 2u(0) − ∫_0^∞ e^{−t/2} v`. -/
theorem rieszArch_log {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rieszArch (fun y ↦ (Real.log y : ℂ)) u =
      2 * u 0 - ∫ t in Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  rw [rieszArch_eq_integral_Ioi hlog hu hus]
  have h (t : ℝ) : cexp (-(t : ℂ) / 2) * ((Real.log (Real.exp t) : ℝ) : ℂ) =
      ((t * Real.exp (-(1 / 2) * t) : ℝ) : ℂ) := by
    rw [Real.log_exp, cexp_neg_ofReal_div_two, ← ofReal_mul]
    congr 1
    rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring]
    ring
  simp_rw [h]
  rw [integral_Ioi_mul_exp_mul_weilLap_even (-(1 / 2)) hu hus]
  simp_rw [show ∀ t : ℝ, -(1 / 2) * t = -(t / 2) from fun t ↦ by ring]
  push_cast
  ring

/-! ### The gamma correction as a sum of eigenfunctions -/

/-- At `y = e^t`, `−e^{−t/2} G(a,d)(e^t) = Σ_n e^{−(a + dn + 1/2)t} / ((a + dn)(a + dn + 1))`:
the pole `s = −(a + dn)` gives the eigenfunction `e^{(s − 1/2)t}` of `L`, with eigenvalue
`s(s − 1) = (a + dn)(a + dn + 1)`. -/
theorem neg_cexp_mul_rieszGammaCorrection_eq_tsum (a d t : ℝ) :
    -(cexp (-(t : ℂ) / 2) * rieszGammaCorrection a d (Real.exp t)) =
      ∑' n : ℕ, ((Real.exp (-((a + d * n + 1 / 2) * t)) /
        ((a + d * n) * (a + d * n + 1)) : ℝ) : ℂ) := by
  rw [rieszGammaCorrection_def, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have he : cexp (((-((a + d * n + 1 / 2) * t)) : ℝ) : ℂ) =
      cexp (-(t : ℂ) / 2) * cexp (t * -((a + d * n : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ofReal_exp_cpow, ofReal_div, ofReal_exp, he]
  push_cast
  ring

/-- The weights `1/((a + dn)(a + dn + 1))` of the poles of the gamma factor are summable. -/
theorem summable_one_div_add_mul_mul_add_one {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Summable fun n : ℕ ↦ 1 / ((a + d * n) * (a + d * n + 1)) := by
  have h := summable_rieszGammaCorrection ha hd (le_refl 1)
  simp only [ofReal_one, one_cpow] at h
  refine Complex.summable_ofReal.mp ?_
  convert h.neg using 2 with n
  push_cast
  ring

/-- **The gamma correction, termwise.** For `a, d > 0` and `v(t) = u(t) + u(−t)`,
`−rieszArch G(a,d) u = Σ_n [∫_0^∞ e^{−(a+dn+1/2)t} v − (1/(a + dn) + 1/(a + dn + 1)) u(0)]`:
each term is an eigenfunction of `L` whose eigenvalue cancels its weight. -/
theorem hasSum_neg_rieszArch_rieszGammaCorrection {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ (∫ t in Ioi (0 : ℝ),
          (Real.exp (-((a + d * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
        (1 / ((a + d * n : ℝ) : ℂ) + 1 / ((a + d * n + 1 : ℝ) : ℂ)) * u 0)
      (-rieszArch (rieszGammaCorrection a d) u) := by
  have hL := continuous_weilLap hu
  have hLv : Continuous fun t ↦ weilLap u t + weilLap u (-t) := hL.add (hL.comp continuous_neg)
  have hLvs := hasCompactSupport_add_comp_neg (hasCompactSupport_weilLap hus)
  have hLvi : Integrable fun t ↦ weilLap u t + weilLap u (-t) :=
    hLv.integrable_of_hasCompactSupport hLvs
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((Real.exp (-((a + d * n + 1 / 2) * t)) / ((a + d * n) * (a + d * n + 1)) : ℝ) : ℂ) *
      (weilLap u t + weilLap u (-t))
  have hFi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (((continuous_ofReal.comp (by fun_prop)).mul hLv).integrable_of_hasCompactSupport
      hLvs.mul_left).integrableOn
  have hbound (n : ℕ) : ∫ t in Ioi 0, ‖F n t‖ ≤
      1 / ((a + d * n) * (a + d * n + 1)) * ∫ t in Ioi 0, ‖weilLap u t + weilLap u (-t)‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hFi n).norm (hLvi.integrableOn.norm.const_mul _)
      measurableSet_Ioi fun t ht ↦ ?_
    simp only [F, norm_mul, norm_real, Real.norm_eq_abs]
    gcongr
    rw [abs_of_nonneg (by positivity), div_eq_mul_one_div, mul_comm]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (le_of_lt ht)))
  have hsum : Summable fun n ↦ ∫ t in Ioi 0, ‖F n t‖ :=
    ((summable_one_div_add_mul_mul_add_one ha hd).mul_right _).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) hbound
  have hHS := hasSum_integral_of_summable_integral_norm hFi hsum
  have hFn (n : ℕ) : ∫ t in Ioi 0, F n t =
      (∫ t in Ioi (0 : ℝ), (Real.exp (-((a + d * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
        (1 / ((a + d * n : ℝ) : ℂ) + 1 / ((a + d * n + 1 : ℝ) : ℂ)) * u 0 := by
    have hF : ∀ t, F n t = ((1 / ((a + d * n) * (a + d * n + 1)) : ℝ) : ℂ) *
        ((Real.exp (-((a + d * n + 1 / 2) * t)) : ℂ) * (weilLap u t + weilLap u (-t))) :=
      fun t ↦ by
        simp only [F]
        rw [ofReal_div, ofReal_div, ofReal_one]
        ring
    have hE := integral_Ioi_exp_mul_weilLap_even (-(a + d * n + 1 / 2)) hu hus
    simp only [neg_mul] at hE
    simp_rw [hF]
    rw [integral_const_mul, hE]
    have h1 : (a : ℂ) + d * n ≠ 0 := by
      exact_mod_cast (by positivity : a + d * n ≠ 0)
    have h2 : (a : ℂ) + d * n + 1 ≠ 0 := by
      exact_mod_cast (by positivity : a + d * n + 1 ≠ 0)
    push_cast
    field_simp
    ring
  have htot : ∫ t in Ioi 0, ∑' n, F n t = -rieszArch (rieszGammaCorrection a d) u := by
    rw [rieszArch_eq_integral_Ioi (continuousOn_rieszGammaCorrection ha hd) hu hus,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [F]
    rw [tsum_mul_right, ← neg_cexp_mul_rieszGammaCorrection_eq_tsum]
    ring
  rw [htot] at hHS
  convert hHS using 1
  exact funext fun n ↦ (hFn n).symm

/-! ### The archimedean term of `ζ_K` -/

variable (K : Type*) [Field K] [NumberField K]

/-- **The archimedean term of `ζ_K` in closed form.** With `v(t) = u(t) + u(−t)`,
`m = r₁ + r₂ − 1` and `c_K` the finite part of `ζ_K'/ζ_K` at `0`,
`rieszArch E_K u = (γ_K − 1 + c_K − m) u(0) − ∫_0^∞ e^{t/2} v + m ∫_0^∞ e^{−t/2} v +
r₁ Σ_n [∫_0^∞ e^{−(2n+5/2)t} v − (1/(2n + 2) + 1/(2n + 3)) u(0)] +
r₂ Σ_n [∫_0^∞ e^{−(n+3/2)t} v − (1/(n + 1) + 1/(n + 2)) u(0)]`: the real places carry the trivial
zeros `−2k` and the complex places the trivial zeros `−k`, each an eigenfunction of `L`. -/
theorem hasSum_rieszArch_dedekindRieszMain {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦
        (nrRealPlaces K : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((2 * n + 5 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / (2 * (n : ℂ) + 2) + 1 / (2 * (n : ℂ) + 3)) * u 0) +
        (nrComplexPlaces K : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((n + 3 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / ((n : ℂ) + 1) + 1 / ((n : ℂ) + 2)) * u 0))
      (rieszArch (dedekindRieszMain K) u -
        ((eulerKroneckerConstant K : ℂ) - 1 + logDerivFinitePart (dedekindZetaC K) 0 -
          ((nrRealPlaces K : ℂ) + nrComplexPlaces K - 1)) * u 0 +
        (∫ t in Set.Ioi (0 : ℝ), (Real.exp (t / 2) : ℂ) * (u t + u (-t))) -
        ((nrRealPlaces K : ℂ) + nrComplexPlaces K - 1) *
          ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t))) := by
  set r₁ : ℂ := (nrRealPlaces K : ℂ)
  set r₂ : ℂ := (nrComplexPlaces K : ℂ)
  set γK : ℝ := eulerKroneckerConstant K
  set cK : ℂ := logDerivFinitePart (dedekindZetaC K) 0
  set m : ℂ := r₁ + r₂ - 1
  have cY : ContinuousOn (fun y : ℝ ↦ (y : ℂ)) (Ici 1) := continuous_ofReal.continuousOn
  have cYL : ContinuousOn (fun y : ℝ ↦ ((y * Real.log y : ℝ) : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (continuousOn_id.mul (Real.continuousOn_log.mono
      fun y hy ↦ (zero_lt_one.trans_le (mem_Ici.mp hy)).ne'))
  have cL : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have cG₂ := continuousOn_rieszGammaCorrection (zero_lt_two (α := ℝ)) zero_lt_two
  have cG₁ := continuousOn_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_one
  have cA : ContinuousOn ((1 + (γK : ℂ)) • (fun y : ℝ ↦ (y : ℂ)) -
      fun y ↦ ((y * Real.log y : ℝ) : ℂ)) (Ici 1) :=
    (cY.const_smul _).sub cYL
  have cB : ContinuousOn (r₁ • rieszGammaCorrection 2 2 + r₂ • rieszGammaCorrection 1 1) (Ici 1) :=
    (cG₂.const_smul _).add (cG₁.const_smul _)
  have c1 : ContinuousOn ((cK + m) • (1 : ℝ → ℂ)) (Ici 1) := continuousOn_const.const_smul _
  have cC : ContinuousOn ((cK + m) • (1 : ℝ → ℂ) + m • fun y ↦ (Real.log y : ℂ)) (Ici 1) :=
    c1.add (cL.const_smul _)
  have hE : dedekindRieszMain K =
      ((1 + (γK : ℂ)) • (fun y : ℝ ↦ (y : ℂ)) - fun y ↦ ((y * Real.log y : ℝ) : ℂ)) -
        (r₁ • rieszGammaCorrection 2 2 + r₂ • rieszGammaCorrection 1 1) -
        ((cK + m) • (1 : ℝ → ℂ) + m • fun y ↦ (Real.log y : ℂ)) := by
    funext y
    simp only [dedekindRieszMain, dedekindZetaRieszGammaCorrection_def, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    push_cast
    ring
  rw [hE, rieszArch_sub (cA.sub cB) cC hu hus, rieszArch_sub cA cB hu hus,
    rieszArch_sub (cY.const_smul _) cYL hu hus, rieszArch_add (cG₂.const_smul _)
      (cG₁.const_smul _) hu hus,
    rieszArch_add c1 (cL.const_smul _) hu hus,
    rieszArch_smul, rieszArch_smul, rieszArch_smul, rieszArch_smul, rieszArch_smul,
    rieszArch_ofReal hu hus, rieszArch_mul_log hu hus, rieszArch_one hu hus,
    rieszArch_log hu hus]
  have h₁ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_two (α := ℝ)) zero_lt_two hu hus
  have h₂ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_one hu hus
  convert (h₁.mul_left r₁).add (h₂.mul_left r₂) using 1
  · funext n
    congr 2
    · congr 1
      · rw [show (2 : ℝ) + 2 * n + 1 / 2 = 2 * n + 5 / 2 by ring]
      · push_cast
        ring
    · congr 1
      · rw [show (1 : ℝ) + 1 * n + 1 / 2 = n + 3 / 2 by ring]
      · push_cast
        ring
  · ring

end TauTrack.ExplicitFormula
