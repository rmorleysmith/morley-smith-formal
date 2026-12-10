module

public import TauTrack.ExplicitFormula.RieszWeil
public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# The archimedean term of Weil's explicit formula for `ζ` as a series (S75)

PaperLib's archimedean term for `ζ` is `(1/2π) ∫ û(1/2 + ir) K(r) dr` (`zetaArchSide`), with
`K(r) = −log π + Re ψ(1/4 + ir/2)` (`zetaArchKernel`) and `û` the bilateral transform. This file
evaluates it, for a test function `u ∈ C²_c(ℝ, ℂ)`, as a convergent series:
`(1/2π) ∫ û(1/2 + ir) K(r) dr + (log π + γ) u(0)
  = Σ_n (u(0)/(n+1) − ∫_0^∞ e^{−(2n+1/2)t} (u(t) + u(−t)) dt)`.

Write `ĝ(r) = û(1/2 + ir) = ∫ u(x) e^{irx} dx` (`critFourier`). Four steps.

* **Decay.** `e^{irx}` is an eigenfunction of `L = D² − 1/4` with eigenvalue `−(1/4 + r²)`, so
  `(1/4 + r²) |ĝ(r)| ≤ ∫ |L u|` and `ĝ` is integrable.
* **Fourier inversion.** `ĝ(r) = 𝓕u(−r/2π)`, so Mathlib's inversion theorem gives
  `(1/2π) ∫ ĝ(r) e^{−irt} dr = u(t)`.
* **Pairings.** For `a > 0`, `1/(a ± ir) = ∫_0^∞ e^{−(a ± ir)t} dt`; Fubini and inversion give
  `(1/2π) ∫ ĝ(r)/(a + ir) dr = ∫_0^∞ e^{−at} u(t) dt`, and `u(−t)` for `a − ir`.
* **Gauss's series.** `ψ(s) = −γ + Σ_n (1/(n+1) − 1/(s+n))` off the poles (TauCeti's
  `Complex.digamma_eq_gaussSeries`). At `s = 1/4 + ir/2`, `s + n = (b + ir)/2` with
  `b = 2n + 1/2`, so `K(r) = −log π − γ + Σ_n T_n(r)`,
  `T_n(r) = 1/(n+1) − 1/(b + ir) − 1/(b − ir) = (r² − 3b/2)/((n+1)(b² + r²))` (`archTerm`).
  The sum and the integral are swapped by `Σ_n ∫ |ĝ T_n| < ∞`: from `r² |ĝ(r)| ≤ ∫ |L u|`,
  `|ĝ T_n| ≤ (∫ |L u|)/((n+1)(b² + r²)) + 3|ĝ|/(2b(n+1))`, whose integral is
  `O((n+1)^{−2})` because `∫ (b² + r²)^{−1} dr = π/b`.

## Main results

* `norm_critFourier_le`: `|ĝ(r)| ≤ (∫ |L u|)/(1/4 + r²)`; `integrable_critFourier`.
* `integral_critFourier_mul_cexp`: **Fourier inversion**, `∫ ĝ(r) e^{−irt} dr = 2π u(t)`.
* `one_div_two_pi_mul_integral_critFourier_div_add`, `..._div_sub`: the pairings.
* `zetaArchKernel_eq_tsum`: `K(r) = −log π − γ + Σ_n T_n(r)`.
* `integral_critFourier_mul_archTerm`: `∫ ĝ T_n = 2π (u(0)/(n+1) − ∫_0^∞ e^{−bt}(u(t) + u(−t)))`.
* `hasSum_zetaArchSide`: **the archimedean term as a series**.

Classical: Gauss (1812) for the series of `ψ`; Fourier inversion (Fourier 1822, Plancherel
1910); Weil (1952) for the explicit formula and its archimedean distribution; the series form
of the gamma term is as in Barner (1981) and Bombieri (2000).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate FourierTransform

/-- The transform on the critical line, `ĝ(r) = û(1/2 + ir) = ∫ u(x) e^{irx} dx`. -/
noncomputable def critFourier (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  bilatFourier u (1 / 2 + Complex.I * (r : ℂ))

theorem critFourier_eq (u : ℝ → ℂ) (r : ℝ) :
    critFourier u r = ∫ x : ℝ, u x * cexp (I * r * x) := by
  unfold critFourier bilatFourier
  congr 1
  ext x
  congr 2
  ring

/-- `(1/4 + r²) |ĝ(r)| ≤ ∫ |L u|`: pair `L u` with `e^{irx}`, an eigenfunction of `L`. -/
theorem mul_norm_critFourier_le {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u)
    (r : ℝ) : (1 / 4 + r ^ 2) * ‖critFourier u r‖ ≤ ∫ x, ‖weilLap u x‖ := by
  have h := integral_cexp_mul_weilLap hu hus (1 / 2 + I * r)
  have hs : -((1 / 2 + I * r) * (1 - (1 / 2 + I * r))) = -(((1 / 4 + r ^ 2 : ℝ)) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hs] at h
  have hn : ‖∫ x : ℝ, cexp ((1 / 2 + I * r - 1 / 2) * x) * weilLap u x‖ ≤
      ∫ x, ‖weilLap u x‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    ext x
    rw [norm_mul, Complex.norm_exp]
    simp
  rw [h, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  exact hn

/-- **Decay**: `|ĝ(r)| ≤ (∫ |L u|) / (1/4 + r²)`. -/
theorem norm_critFourier_le {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u)
    (r : ℝ) : ‖critFourier u r‖ ≤ (∫ x, ‖weilLap u x‖) / (1 / 4 + r ^ 2) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact mul_norm_critFourier_le hu hus r

theorem continuous_critFourier {u : ℝ → ℂ} (hu : Continuous u) (hus : HasCompactSupport u) :
    Continuous (critFourier u) := by
  have e : critFourier u = fun r : ℝ ↦ ∫ x : ℝ, u x * cexp (I * r * x) :=
    funext (critFourier_eq u)
  rw [e]
  refine continuous_of_dominated (bound := fun x ↦ ‖u x‖) (fun r ↦ ?_)
    (fun r ↦ ae_of_all _ fun x ↦ ?_) (hu.integrable_of_hasCompactSupport hus).norm
    (ae_of_all _ fun x ↦ ?_)
  · exact (by fun_prop : Continuous fun x : ℝ ↦ u x * cexp (I * r * x)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp]
    simp
  · fun_prop

theorem integrable_critFourier {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    Integrable (critFourier u) := by
  have hb : Integrable fun r : ℝ ↦ (∫ x, ‖weilLap u x‖) * 4 * (1 + (2 * r) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' two_ne_zero).const_mul _
  refine hb.mono' (continuous_critFourier hu.continuous hus).aestronglyMeasurable
    (ae_of_all _ fun r ↦ (norm_critFourier_le hu hus r).trans (le_of_eq ?_))
  field_simp
  ring

/-- `𝓕 u (w) = ĝ(−2πw)`. -/
theorem fourier_eq_critFourier (u : ℝ → ℂ) (w : ℝ) :
    𝓕 u w = critFourier u (-(2 * Real.pi) * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, critFourier_eq]
  congr 1
  ext v
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- **Fourier inversion**: `∫ ĝ(r) e^{−irt} dr = 2π u(t)`. -/
theorem integral_critFourier_mul_cexp {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (t : ℝ) :
    ∫ r : ℝ, critFourier u r * cexp (-(I * r * t)) = 2 * Real.pi * u t := by
  have hui : Integrable u := hu.continuous.integrable_of_hasCompactSupport hus
  have hF : 𝓕 u = fun w ↦ critFourier u (-(2 * Real.pi) * w) :=
    funext (fourier_eq_critFourier u)
  have hFi : Integrable (𝓕 u) := by
    rw [hF]
    exact (integrable_critFourier hu hus).comp_mul_left'
      (neg_ne_zero.mpr (by positivity))
  have hinv := hui.fourierInv_fourier_eq hFi hu.continuous.continuousAt (v := t)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hF] at hinv
  have hcv := Measure.integral_comp_mul_left
    (fun r : ℝ ↦ critFourier u r * cexp (-(I * r * t))) (-(2 * Real.pi))
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_inv, abs_neg, abs_of_pos hpi] at hcv
  have e : (∫ x : ℝ, critFourier u (-(2 * Real.pi) * x) *
      cexp (-(I * ((-(2 * Real.pi) * x : ℝ) : ℂ) * t))) = u t := by
    rw [← hinv]
    congr 1
    ext v
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  rw [e] at hcv
  have h2 : (2 * Real.pi : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (by exact_mod_cast hpi.ne')
  rw [hcv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, h2, one_mul]

/-- `(1/2π) ∫ ĝ(r) e^{−irt} dr = u(t)`. -/
theorem one_div_two_pi_mul_integral_critFourier_mul_cexp {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (t : ℝ) :
    1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r * cexp (-(I * r * t)) = u t := by
  rw [integral_critFourier_mul_cexp hu hus]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- `∫ ĝ = 2π u(0)`. -/
theorem integral_critFourier {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∫ r : ℝ, critFourier u r = 2 * Real.pi * u 0 := by
  simpa using integral_critFourier_mul_cexp hu hus 0

/-- `ĝ/φ` is integrable when `Re φ ≥ a > 0`. -/
theorem integrable_critFourier_div {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {a : ℝ} (ha : 0 < a) (hφa : ∀ r, a ≤ (φ r).re) :
    Integrable fun r ↦ critFourier u r / φ r := by
  have hne : ∀ r, φ r ≠ 0 := fun r h ↦ by
    have := hφa r
    rw [h, Complex.zero_re] at this
    linarith
  refine ((integrable_critFourier hu hus).norm.div_const a).mono'
    ((continuous_critFourier hu.continuous hus).div hφ hne).aestronglyMeasurable
    (ae_of_all _ fun r ↦ ?_)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ha
    ((hφa r).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

/-- `1/(a + iσr) = ∫_0^∞ e^{−(a + iσr)t} dt`. -/
theorem one_div_eq_integral_cexp {a : ℝ} (ha : 0 < a) (y : ℝ) :
    1 / ((a : ℂ) + I * y) = ∫ t in Ioi (0 : ℝ), cexp (-((a : ℂ) + I * y) * t) := by
  rw [integral_exp_mul_complex_Ioi (by simp [ha]) 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, neg_div_neg_eq]

/-- `e^{−at}` times a bounded continuous function is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_Ioi_of_bounded {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t ↦ (Real.exp (-(a * t)) : ℂ) * f t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mul_const C).mono'
    ((by fun_prop : Continuous fun t ↦ (Real.exp (-(a * t)) : ℂ) * f t).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le

/-- **The pairing**: `∫ ĝ(r) / (a + iσr) dr = 2π ∫_0^∞ e^{−at} u(σt) dt` for `a > 0`. Expand
`1/(a + iσr)` as a Laplace integral, swap the integrals, and invert. -/
theorem integral_critFourier_div_add_mul {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    ∫ r : ℝ, critFourier u r / ((a : ℂ) + I * ((σ * r : ℝ) : ℂ)) =
      2 * Real.pi * ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * u (σ * t) := by
  set g := critFourier u with hg_def
  have hg := integrable_critFourier hu hus
  have hgc : Continuous g := continuous_critFourier hu.continuous hus
  have hswap : ∫ r : ℝ, ∫ t in Ioi (0 : ℝ),
      g r * cexp (-((a : ℂ) + I * ((σ * r : ℝ) : ℂ)) * t) =
      ∫ t in Ioi (0 : ℝ), ∫ r : ℝ, g r * cexp (-((a : ℂ) + I * ((σ * r : ℝ) : ℂ)) * t) := by
    apply integral_integral_swap
    refine (hg.norm.mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)).mono'
      ?_ (ae_of_all _ fun z ↦ le_of_eq ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × ℝ ↦
        g z.1 * cexp (-((a : ℂ) + I * ((σ * z.1 : ℝ) : ℂ)) * z.2)).aestronglyMeasurable
    · obtain ⟨r, t⟩ := z
      rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp]
      congr 2
      simp
  calc ∫ r : ℝ, g r / ((a : ℂ) + I * ((σ * r : ℝ) : ℂ))
      = ∫ r : ℝ, ∫ t in Ioi (0 : ℝ),
          g r * cexp (-((a : ℂ) + I * ((σ * r : ℝ) : ℂ)) * t) := by
        congr 1
        ext r
        rw [div_eq_mul_one_div, one_div_eq_integral_cexp ha, integral_const_mul]
    _ = ∫ t in Ioi (0 : ℝ), ∫ r : ℝ, g r * cexp (-((a : ℂ) + I * ((σ * r : ℝ) : ℂ)) * t) :=
        hswap
    _ = ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * (2 * Real.pi * u (σ * t)) := by
        congr 1
        ext t
        have e : ∀ r : ℝ, g r * cexp (-((a : ℂ) + I * ((σ * r : ℝ) : ℂ)) * t) =
            (Real.exp (-(a * t)) : ℂ) * (g r * cexp (-(I * r * ((σ * t : ℝ) : ℂ)))) := by
          intro r
          rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        simp_rw [e]
        rw [integral_const_mul, hg_def, integral_critFourier_mul_cexp hu hus]
    _ = 2 * Real.pi * ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * u (σ * t) := by
        rw [← integral_const_mul]
        congr 1
        ext t
        ring

/-- `∫ ĝ(r) / (a + ir) dr = 2π ∫_0^∞ e^{−at} u(t) dt`. -/
theorem integral_critFourier_div_add {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) {a : ℝ} (ha : 0 < a) :
    ∫ r : ℝ, critFourier u r / ((a : ℂ) + I * r) =
      2 * Real.pi * ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * u t := by
  simpa using integral_critFourier_div_add_mul hu hus ha 1

/-- `∫ ĝ(r) / (a − ir) dr = 2π ∫_0^∞ e^{−at} u(−t) dt`. -/
theorem integral_critFourier_div_sub {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) {a : ℝ} (ha : 0 < a) :
    ∫ r : ℝ, critFourier u r / ((a : ℂ) - I * r) =
      2 * Real.pi * ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * u (-t) := by
  have h := integral_critFourier_div_add_mul hu hus ha (-1)
  simp only [neg_one_mul, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg] at h
  exact h

/-- **The pairing with `1/(a + ir)`**: `(1/2π) ∫ ĝ(r)/(a + ir) dr = ∫_0^∞ e^{−at} u(t) dt`. -/
theorem one_div_two_pi_mul_integral_critFourier_div_add {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) {a : ℝ} (ha : 0 < a) :
    1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r / ((a : ℂ) + I * r) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * u t := by
  rw [integral_critFourier_div_add hu hus ha]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **The pairing with `1/(a − ir)`**: `(1/2π) ∫ ĝ(r)/(a − ir) dr = ∫_0^∞ e^{−at} u(−t) dt`. -/
theorem one_div_two_pi_mul_integral_critFourier_div_sub {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) {a : ℝ} (ha : 0 < a) :
    1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r / ((a : ℂ) - I * r) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * u (-t) := by
  rw [integral_critFourier_div_sub hu hus ha]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-! ### Gauss's series for the kernel -/

/-- The `n`-th term of the kernel's series: `1/(n+1) − 1/(b + ir) − 1/(b − ir)`,
`b = 2n + 1/2`. -/
noncomputable def archTerm (n : ℕ) (r : ℝ) : ℂ :=
  1 / ((n : ℂ) + 1) - 1 / (((2 * n + 1 / 2 : ℝ) : ℂ) + I * r) -
    1 / (((2 * n + 1 / 2 : ℝ) : ℂ) - I * r)

/-- `archTerm n r` is the real part of Gauss's `n`-th term at `s = 1/4 + ir/2`. -/
theorem archTerm_eq_gaussTerm (n : ℕ) (r : ℝ) :
    archTerm n r = (1 / 2 : ℂ) * ((1 / ((n : ℂ) + 1) - 1 / ((1 / 4 + I * r / 2) + n)) +
      conj (1 / ((n : ℂ) + 1) - 1 / ((1 / 4 + I * r / 2) + n))) := by
  have e1 : (1 / 4 + I * r / 2 : ℂ) + n = (((2 * n + 1 / 2 : ℝ) : ℂ) + I * r) / 2 := by
    push_cast
    ring
  rw [e1]
  simp only [map_sub, map_div₀, map_one, map_add, map_natCast, Complex.conj_ofReal, map_mul,
    Complex.conj_I, map_ofNat, one_div_div]
  unfold archTerm
  ring

theorem quarter_add_ne_neg_natCast (r : ℝ) : ∀ m : ℕ, (1 / 4 + I * r / 2 : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem summable_archTerm (r : ℝ) : Summable fun n ↦ archTerm n r := by
  have h := summable_gaussSeries (1 / 4 + I * r / 2)
  refine ((h.add (summable_conj.mpr h)).mul_left (1 / 2)).congr fun n ↦ ?_
  rw [archTerm_eq_gaussTerm]

/-- **Gauss's series for the kernel**: `K(r) = −log π − γ + Σ_n archTerm n r`. -/
theorem zetaArchKernel_eq_tsum (r : ℝ) :
    zetaArchKernel r =
      -((Real.log Real.pi : ℂ) + Real.eulerMascheroniConstant) + ∑' n, archTerm n r := by
  have h := summable_gaussSeries (1 / 4 + I * r / 2)
  unfold zetaArchKernel
  rw [Complex.digamma_eq_gaussSeries (quarter_add_ne_neg_natCast r), map_add, map_neg,
    Complex.conj_ofReal, Complex.conj_tsum]
  simp_rw [archTerm_eq_gaussTerm]
  rw [tsum_mul_left, h.tsum_add (summable_conj.mpr h)]
  ring

/-- `archTerm n r = 1/(n+1) − 2b/(b² + r²)`, as a real number. -/
theorem archTerm_eq_ofReal (n : ℕ) (r : ℝ) :
    archTerm n r = (((r ^ 2 - 3 / 2 * (2 * n + 1 / 2)) /
      ((n + 1) * ((2 * n + 1 / 2) ^ 2 + r ^ 2)) : ℝ) : ℂ) := by
  set b : ℝ := 2 * n + 1 / 2 with hb_def
  have hb : 0 < b := by positivity
  have hz : (b : ℂ) + I * r ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz' : (b : ℂ) - I * r ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hD : ((b : ℂ) + I * r) * ((b : ℂ) - I * r) = ((b ^ 2 + r ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hD0 : (b ^ 2 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have hsum : 1 / ((b : ℂ) + I * r) + 1 / ((b : ℂ) - I * r) =
      ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) := by
    rw [div_add_div _ _ hz hz', hD]
    push_cast
    ring
  have hreal : 1 / ((n : ℝ) + 1) - 2 * b / (b ^ 2 + r ^ 2) =
      (r ^ 2 - 3 / 2 * b) / ((n + 1) * (b ^ 2 + r ^ 2)) := by
    rw [hb_def]
    field_simp
    ring
  rw [← hreal]
  unfold archTerm
  rw [sub_sub, hsum]
  push_cast
  ring

theorem norm_archTerm_le (n : ℕ) (r : ℝ) :
    ‖archTerm n r‖ ≤ (r ^ 2 + 3 / 2 * (2 * n + 1 / 2)) /
      ((n + 1) * ((2 * n + 1 / 2) ^ 2 + r ^ 2)) := by
  have hD : 0 < ((n : ℝ) + 1) * ((2 * n + 1 / 2) ^ 2 + r ^ 2) := by positivity
  rw [archTerm_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (le_of_eq ?_)) hD.le
  rw [abs_of_nonneg (sq_nonneg r),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2 * (2 * n + 1 / 2))]

/-! ### Domination -/

theorem integrable_inv_sq_add_sq_of_pos {b : ℝ} (hb : 0 < b) :
    Integrable fun r : ℝ ↦ (b ^ 2 + r ^ 2)⁻¹ := by
  refine ((integrable_inv_one_add_sq.comp_div hb.ne').const_mul (b ^ 2)⁻¹).congr
    (ae_of_all _ fun r ↦ ?_)
  simp only
  field_simp

/-- `∫ (b² + r²)⁻¹ dr = π/b`. -/
theorem integral_univ_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    ∫ r : ℝ, (b ^ 2 + r ^ 2)⁻¹ = Real.pi / b := by
  have e : (fun r : ℝ ↦ (b ^ 2 + r ^ 2)⁻¹) = fun r ↦ (b ^ 2)⁻¹ * (1 + (r / b) ^ 2)⁻¹ := by
    ext r
    field_simp
  rw [e, integral_const_mul, Measure.integral_comp_div (fun x ↦ (1 + x ^ 2)⁻¹) b,
    integral_univ_inv_one_add_sq, abs_of_pos hb, smul_eq_mul]
  field_simp

/-- `|ĝ(r) T_n(r)| ≤ A/(n+1) · (b² + r²)⁻¹ + 3/(2b(n+1)) |ĝ(r)|`, `A = ∫ |L u|`,
`b = 2n + 1/2`. -/
theorem norm_critFourier_mul_archTerm_le {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (n : ℕ) (r : ℝ) :
    ‖critFourier u r * archTerm n r‖ ≤
      (∫ x, ‖weilLap u x‖) / (n + 1) * ((2 * n + 1 / 2) ^ 2 + r ^ 2)⁻¹ +
        3 / (2 * (2 * n + 1 / 2) * (n + 1)) * ‖critFourier u r‖ := by
  set A := ∫ x, ‖weilLap u x‖
  set G := ‖critFourier u r‖
  set b : ℝ := 2 * n + 1 / 2
  have hb : 0 < b := by positivity
  have hG : 0 ≤ G := norm_nonneg _
  have h1 : (1 / 4 + r ^ 2) * G ≤ A := mul_norm_critFourier_le hu hus r
  have h2 := norm_archTerm_le n r
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hD : 0 < b ^ 2 + r ^ 2 := by positivity
  rw [norm_mul]
  calc G * ‖archTerm n r‖ ≤ G * ((r ^ 2 + 3 / 2 * b) / ((n + 1) * (b ^ 2 + r ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 hG
    _ = G * r ^ 2 / ((n + 1) * (b ^ 2 + r ^ 2)) +
          G * (3 / 2 * b) / ((n + 1) * (b ^ 2 + r ^ 2)) := by ring
    _ ≤ A / ((n + 1) * (b ^ 2 + r ^ 2)) + G * (3 / 2 * b) / ((n + 1) * b ^ 2) := by
        gcongr
        · nlinarith
        · nlinarith
    _ = A / (n + 1) * (b ^ 2 + r ^ 2)⁻¹ + 3 / (2 * b * (n + 1)) * G := by
        field_simp

/-- A series of integrable functions with summable `L¹` norms, converging everywhere, has an
integrable sum. -/
theorem integrable_tsum_of_summable_integral_norm {F : ℕ → ℝ → ℂ}
    (hF : ∀ n, Integrable (F n)) (hs : ∀ r, Summable fun n ↦ F n r)
    (hS : Summable fun n ↦ ∫ r, ‖F n r‖) : Integrable fun r ↦ ∑' n, F n r := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N r ↦ ∑ n ∈ Finset.range N, F n r)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hF n).aestronglyMeasurable)
    (ae_of_all _ fun r ↦ (hs r).hasSum.tendsto_sum_nat), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ r, ‖∑' n, F n r‖ₑ ≤ ∫⁻ r, ∑' n, ‖F n r‖ₑ :=
        lintegral_mono fun r ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' n, ∫⁻ r, ‖F n r‖ₑ := lintegral_tsum fun n ↦ (hF n).aestronglyMeasurable.eNorm
    _ = ∑' n, ENNReal.ofReal (∫ r, ‖F n r‖) := by
        congr 1
        ext n
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hF n)]
    _ = ENNReal.ofReal (∑' n, ∫ r, ‖F n r‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun r ↦ norm_nonneg _) hS).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem integrable_critFourier_mul_archTerm {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (n : ℕ) :
    Integrable fun r ↦ critFourier u r * archTerm n r := by
  have hb : (0 : ℝ) < 2 * n + 1 / 2 := by positivity
  refine (((integrable_inv_sq_add_sq_of_pos hb).const_mul _).add
    ((integrable_critFourier hu hus).norm.const_mul _)).mono' ?_
    (ae_of_all _ fun r ↦ norm_critFourier_mul_archTerm_le hu hus n r)
  have e : (fun r ↦ critFourier u r * archTerm n r) = fun r ↦
      critFourier u r * (((r ^ 2 - 3 / 2 * (2 * n + 1 / 2)) /
        ((n + 1) * ((2 * n + 1 / 2) ^ 2 + r ^ 2)) : ℝ) : ℂ) :=
    funext fun r ↦ by rw [archTerm_eq_ofReal]
  rw [e]
  refine ((continuous_critFourier hu.continuous hus).mul
    (Complex.continuous_ofReal.comp ?_)).aestronglyMeasurable
  exact Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity

theorem summable_integral_norm_critFourier_mul_archTerm {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    Summable fun n : ℕ ↦ ∫ r, ‖critFourier u r * archTerm n r‖ := by
  set A := ∫ x, ‖weilLap u x‖
  set G := ∫ r, ‖critFourier u r‖
  have hA : 0 ≤ A := integral_nonneg fun x ↦ norm_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun x ↦ norm_nonneg _
  have hsum : Summable fun n : ℕ ↦ (2 * Real.pi * A + 3 * G) * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast this
  refine hsum.of_nonneg_of_le (fun n ↦ integral_nonneg fun r ↦ norm_nonneg _) fun n ↦ ?_
  have hb : (0 : ℝ) < 2 * n + 1 / 2 := by positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hbn : ((n : ℝ) + 1) / 2 ≤ 2 * n + 1 / 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ∫ r, ‖critFourier u r * archTerm n r‖
      ≤ ∫ r : ℝ, (A / ((n : ℝ) + 1) * ((2 * (n : ℝ) + 1 / 2) ^ 2 + r ^ 2)⁻¹ +
          3 / (2 * (2 * (n : ℝ) + 1 / 2) * (n + 1)) * ‖critFourier u r‖) :=
        integral_mono (integrable_critFourier_mul_archTerm hu hus n).norm
          (((integrable_inv_sq_add_sq_of_pos hb).const_mul _).add
            ((integrable_critFourier hu hus).norm.const_mul _))
          fun r ↦ norm_critFourier_mul_archTerm_le hu hus n r
    _ = A / (n + 1) * (Real.pi / (2 * n + 1 / 2)) + 3 / (2 * (2 * n + 1 / 2) * (n + 1)) * G := by
        rw [integral_add ((integrable_inv_sq_add_sq_of_pos hb).const_mul _)
          ((integrable_critFourier hu hus).norm.const_mul _), integral_const_mul,
          integral_const_mul, integral_univ_inv_sq_add_sq hb]
    _ ≤ (2 * Real.pi * A + 3 * G) * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [div_mul_div_comm, div_mul_eq_mul_div, mul_one_div]
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        have key : 0 ≤ (2 * Real.pi * A + 3 * G) * ((2 * n + 1 / 2) * ((n : ℝ) + 1) ^ 2) *
            (2 * (2 * n + 1 / 2) - (n + 1)) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith [key]

/-! ### The main theorem -/

/-- **The `n`-th term**: `∫ ĝ T_n = 2π (u(0)/(n+1) − ∫_0^∞ e^{−bt} (u(t) + u(−t)) dt)`,
`b = 2n + 1/2`. -/
theorem integral_critFourier_mul_archTerm {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) (n : ℕ) :
    ∫ r : ℝ, critFourier u r * archTerm n r =
      2 * Real.pi * (u 0 / ((n : ℂ) + 1) -
        ∫ t in Ioi (0 : ℝ), (Real.exp (-((2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) := by
  set b : ℝ := 2 * n + 1 / 2 with hb_def
  have hb : 0 < b := by positivity
  have hg := integrable_critFourier hu hus
  have e : ∀ r : ℝ, critFourier u r * archTerm n r = critFourier u r * (1 / ((n : ℂ) + 1)) -
      critFourier u r / ((b : ℂ) + I * r) - critFourier u r / ((b : ℂ) - I * r) := by
    intro r
    unfold archTerm
    ring
  simp_rw [e]
  have i1 : Integrable fun r ↦ critFourier u r * (1 / ((n : ℂ) + 1)) := hg.mul_const _
  have i2 : Integrable fun r : ℝ ↦ critFourier u r / ((b : ℂ) + I * r) :=
    integrable_critFourier_div hu hus (φ := fun r : ℝ ↦ (b : ℂ) + I * r) (by fun_prop) hb
      fun r ↦ by simp
  have i3 : Integrable fun r : ℝ ↦ critFourier u r / ((b : ℂ) - I * r) :=
    integrable_critFourier_div hu hus (φ := fun r : ℝ ↦ (b : ℂ) - I * r) (by fun_prop) hb
      fun r ↦ by simp
  have i12 : Integrable fun r : ℝ ↦
      critFourier u r * (1 / ((n : ℂ) + 1)) - critFourier u r / ((b : ℂ) + I * r) :=
    i1.sub i2
  rw [integral_sub i12 i3, integral_sub i1 i2, integral_mul_const,
    integral_critFourier hu hus, integral_critFourier_div_add hu hus hb,
    integral_critFourier_div_sub hu hus hb]
  obtain ⟨C, hC⟩ := hu.continuous.bounded_above_of_compact_support hus
  have j1 := integrableOn_exp_mul_Ioi_of_bounded hu.continuous hC hb
  have j2 : IntegrableOn (fun t ↦ (Real.exp (-(b * t)) : ℂ) * u (-t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi_of_bounded (f := fun t ↦ u (-t))
      (hu.continuous.comp continuous_neg) (fun x ↦ hC (-x)) hb
  simp_rw [mul_add]
  rw [integral_add j1 j2]
  ring

/-- **The archimedean term of Weil's explicit formula for `ζ` as a series**:
`(1/2π) ∫ û(1/2 + ir) K(r) dr + (log π + γ) u(0)
  = Σ_n (u(0)/(n+1) − ∫_0^∞ e^{−(2n+1/2)t} (u(t) + u(−t)) dt)`. -/
theorem hasSum_zetaArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ u 0 / ((n : ℂ) + 1) -
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-((2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t)))
      (zetaArchSide u + ((Real.log Real.pi : ℂ) + Real.eulerMascheroniConstant) * u 0) := by
  set c : ℂ := (Real.log Real.pi : ℂ) + Real.eulerMascheroniConstant with hc
  have hg := integrable_critFourier hu hus
  have hF := integrable_critFourier_mul_archTerm hu hus
  have hS := summable_integral_norm_critFourier_mul_archTerm hu hus
  have hs : ∀ r, Summable fun n ↦ critFourier u r * archTerm n r :=
    fun r ↦ (summable_archTerm r).mul_left _
  have htsum : ∀ r, ∑' n, critFourier u r * archTerm n r =
      critFourier u r * zetaArchKernel r + c * critFourier u r := by
    intro r
    rw [tsum_mul_left, zetaArchKernel_eq_tsum]
    ring
  have hint := integrable_tsum_of_summable_integral_norm hF hs hS
  simp_rw [htsum] at hint
  have hgK : Integrable fun r ↦ critFourier u r * zetaArchKernel r := by
    refine (hint.sub (hg.const_mul c)).congr (ae_of_all _ fun r ↦ ?_)
    simp
  have hsum := hasSum_integral_of_summable_integral_norm hF hS
  simp_rw [htsum, integral_critFourier_mul_archTerm hu hus] at hsum
  rw [integral_add hgK (hg.const_mul c), integral_const_mul, integral_critFourier hu hus] at hsum
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  rw [← hasSum_mul_left_iff hpi]
  convert hsum using 1
  unfold zetaArchSide critFourier
  field_simp

end TauTrack.ExplicitFormula
