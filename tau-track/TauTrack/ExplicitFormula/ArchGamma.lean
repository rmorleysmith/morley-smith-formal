module

public import TauTrack.ExplicitFormula.ArchFourier
import Mathlib.Tactic

/-!
# One gamma factor of the archimedean term (S75)

An `L`-function with gamma factors `Γ(λ_j s + μ_j)` has PaperLib's archimedean kernel
`2 log Q + Σ_j λ_j (ψ(λ_j(1/2 + ir) + μ_j) + conj ψ(λ_j(1/2 + ir) + μ_j))`. This file treats
one factor, `λ > 0`, `μ ≥ 0`:
`K_{λ,μ}(r) = λ (ψ(s) + conj ψ(s))`, `s = λ(1/2 + ir) + μ` (`gammaArchKernel`).
It generalises `S75/ArchFourier.lean`, which is the factor `λ = 1/2`, `μ = 0` of `ζ`. The
Dedekind zeta function has one factor `λ = 1/2` for each real place and `λ = 1` for each
complex place. For a test function `u ∈ C²_c(ℝ, ℂ)` and `ĝ(r) = û(1/2 + ir)` (`critFourier`):
`(1/2π) ∫ ĝ(r) K_{λ,μ}(r) dr + 2λγ u(0)
  = Σ_n (2λ u(0)/(n+1) − ∫_0^∞ e^{−b_n t} (u(t) + u(−t)) dt)`, `b_n = (n + μ)/λ + 1/2`.

The rate `b_n` (`gammaArchRate`) is the distance from the critical line to the `n`-th pole
`s = −(n + μ)/λ` of `Γ(λs + μ)`, a trivial zero; the `n`-th term is its contribution.

* **Gauss's series.** `ψ(s) = −γ + Σ_n (1/(n+1) − 1/(s+n))` off the poles (TauCeti's
  `Complex.digamma_eq_gaussSeries`); here `Re s = λ/2 + μ > 0`. Since `s + n = λ(b_n + ir)`,
  `K_{λ,μ}(r) = −2λγ + Σ_n T_n(r)` with
  `T_n(r) = 2λ/(n+1) − 1/(b_n + ir) − 1/(b_n − ir)
    = (2λr² + b_n(2μ + λ − 2))/((n+1)(b_n² + r²))` (`gammaArchTerm`), using `λ b_n = n + μ + λ/2`.
* **Pairings.** `(1/2π) ∫ ĝ(r)/(b ± ir) dr = ∫_0^∞ e^{−bt} u(±t) dt` and `∫ ĝ = 2π u(0)`, from
  `S75/ArchFourier.lean`.
* **Domination.** From `r² |ĝ(r)| ≤ ∫ |L u|` and `b_n/(b_n² + r²) ≤ 1/b_n`,
  `|ĝ T_n| ≤ 2λ (∫ |L u|)/((n+1)(b_n² + r²)) + |2μ + λ − 2| |ĝ|/((n+1) b_n)`. Its integral is
  at most `(2λπ ∫ |L u| + |2μ + λ − 2| ∫ |ĝ|)/((n+1) b_n)`, and `n + 1 ≤ (λ + 2) b_n`, so
  `Σ_n ∫ |ĝ T_n| < ∞` and the sum and the integral may be swapped.

## Main results

* `gammaArchKernel_eq_tsum`: `K_{λ,μ}(r) = −2λγ + Σ_n T_n(r)`.
* `integral_critFourier_mul_gammaArchTerm`:
  `∫ ĝ T_n = 2π (2λ u(0)/(n+1) − ∫_0^∞ e^{−b_n t}(u(t) + u(−t)) dt)`.
* `integrable_critFourier_mul_gammaArchKernel`: `ĝ K_{λ,μ}` is integrable.
* `hasSum_gammaArchSide`: **one gamma factor of the archimedean term as a series**.
* `hasSum_gammaArchSide_half`, `hasSum_gammaArchSide_one`: the real (`λ = 1/2`) and complex
  (`λ = 1`) places.
* `zetaArchKernel_eq_gammaArchKernel`: `ζ`'s kernel is `−log π + K_{1/2,0}`.

Classical: Gauss (1812) for the series of `ψ`; Weil (1952) for the explicit formula and its
archimedean distribution; Barner (1981) for the archimedean term as a sum over the trivial
zeros.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate

/-- One gamma factor `Γ(λs + μ)` of PaperLib's archimedean kernel. -/
noncomputable def gammaArchKernel (lam mu : ℝ) (r : ℝ) : ℂ :=
  (lam : ℂ) * (Complex.digamma ((lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + (mu : ℂ)) +
    conj (Complex.digamma ((lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + (mu : ℂ))))

/-! ### Gauss's series for one gamma factor -/

/-- The rate `b_n = (n + μ)/λ + 1/2`: the distance from the critical line to the `n`-th pole
`−(n + μ)/λ` of `Γ(λs + μ)`. -/
noncomputable def gammaArchRate (lam mu : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + mu) / lam + 1 / 2

theorem gammaArchRate_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (n : ℕ) :
    0 < gammaArchRate lam mu n := by
  unfold gammaArchRate
  positivity

/-- `λ b_n = n + μ + λ/2`. -/
theorem mul_gammaArchRate {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) (n : ℕ) :
    lam * gammaArchRate lam mu n = n + mu + lam / 2 := by
  unfold gammaArchRate
  field_simp

/-- `n + 1 ≤ (λ + 2) b_n`: the rates grow linearly. -/
theorem natCast_add_one_le_mul_gammaArchRate {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (n : ℕ) : (n : ℝ) + 1 ≤ (lam + 2) * gammaArchRate lam mu n := by
  unfold gammaArchRate
  have h1 : 0 ≤ 2 * ((n : ℝ) + mu) / lam := by positivity
  have e : (lam + 2) * (((n : ℝ) + mu) / lam + 1 / 2) =
      (n + mu) + 2 * ((n : ℝ) + mu) / lam + lam / 2 + 1 := by
    field_simp
    ring
  rw [e]
  linarith

/-- The `n`-th term of the kernel's series: `2λ/(n+1) − 1/(b_n + ir) − 1/(b_n − ir)`. -/
noncomputable def gammaArchTerm (lam mu : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  2 * (lam : ℂ) / ((n : ℂ) + 1) - 1 / ((gammaArchRate lam mu n : ℂ) + I * r) -
    1 / ((gammaArchRate lam mu n : ℂ) - I * r)

/-- `gammaArchTerm lam mu n r` is `λ` times twice the real part of Gauss's `n`-th term at
`s = λ(1/2 + ir) + μ`. -/
theorem gammaArchTerm_eq_gaussTerm {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) (n : ℕ) (r : ℝ) :
    gammaArchTerm lam mu n r = (lam : ℂ) *
      ((1 / ((n : ℂ) + 1) - 1 / ((lam : ℂ) * (1 / 2 + I * r) + mu + n)) +
        conj (1 / ((n : ℂ) + 1) - 1 / ((lam : ℂ) * (1 / 2 + I * r) + mu + n))) := by
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have hb := mul_gammaArchRate hlam mu n
  have e1 : (lam : ℂ) * (1 / 2 + I * r) + mu + n =
      (lam : ℂ) * ((gammaArchRate lam mu n : ℂ) + I * r) := by
    have hbC : (lam : ℂ) * (gammaArchRate lam mu n : ℂ) = n + mu + lam / 2 := by
      exact_mod_cast hb
    linear_combination -hbC
  have e2 : conj ((lam : ℂ) * (1 / 2 + I * r) + mu + n) =
      (lam : ℂ) * ((gammaArchRate lam mu n : ℂ) - I * r) := by
    rw [e1, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have e3 : conj (1 / ((n : ℂ) + 1)) = 1 / ((n : ℂ) + 1) := by simp
  have key : ∀ X : ℂ, (lam : ℂ) * (1 / ((lam : ℂ) * X)) = 1 / X := fun X ↦ by
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hl, one_mul, one_div]
  rw [map_sub, e3, map_div₀, map_one, e2, e1, mul_add, mul_sub, mul_sub, key, key]
  unfold gammaArchTerm
  ring

theorem gammaArch_ne_neg_natCast {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (r : ℝ) :
    ∀ m : ℕ, (lam : ℂ) * (1 / 2 + I * r) + mu ≠ -(m : ℂ) := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem summable_gammaArchTerm {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) (r : ℝ) :
    Summable fun n ↦ gammaArchTerm lam mu n r := by
  have h := summable_gaussSeries ((lam : ℂ) * (1 / 2 + I * r) + mu)
  refine ((h.add (summable_conj.mpr h)).mul_left (lam : ℂ)).congr fun n ↦ ?_
  rw [gammaArchTerm_eq_gaussTerm hlam]

/-- **Gauss's series for one gamma factor**: `K_{λ,μ}(r) = −2λγ + Σ_n T_n(r)`. -/
theorem gammaArchKernel_eq_tsum {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (r : ℝ) :
    gammaArchKernel lam mu r =
      -(2 * (lam : ℂ) * Real.eulerMascheroniConstant) + ∑' n, gammaArchTerm lam mu n r := by
  have h := summable_gaussSeries ((lam : ℂ) * (1 / 2 + I * r) + mu)
  unfold gammaArchKernel
  rw [Complex.digamma_eq_gaussSeries (gammaArch_ne_neg_natCast hlam hmu r), map_add, map_neg,
    Complex.conj_ofReal, Complex.conj_tsum]
  simp_rw [gammaArchTerm_eq_gaussTerm hlam.ne']
  rw [tsum_mul_left, h.tsum_add (summable_conj.mpr h)]
  ring

/-- `T_n(r) = (2λr² + b_n(2μ + λ − 2))/((n+1)(b_n² + r²))`, a real number. -/
theorem gammaArchTerm_eq_ofReal {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (n : ℕ) (r : ℝ) :
    gammaArchTerm lam mu n r =
      (((2 * lam * r ^ 2 + gammaArchRate lam mu n * (2 * mu + lam - 2)) /
        ((n + 1) * (gammaArchRate lam mu n ^ 2 + r ^ 2)) : ℝ) : ℂ) := by
  have hlb := mul_gammaArchRate hlam.ne' mu n
  have hb : 0 < gammaArchRate lam mu n := gammaArchRate_pos hlam hmu n
  unfold gammaArchTerm
  set b := gammaArchRate lam mu n
  have hz : (b : ℂ) + I * r ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz' : (b : ℂ) - I * r ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hD : ((b : ℂ) + I * r) * ((b : ℂ) - I * r) = ((b ^ 2 + r ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hD0 : (b ^ 2 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have hsum : 1 / ((b : ℂ) + I * r) + 1 / ((b : ℂ) - I * r) =
      ((2 * b / (b ^ 2 + r ^ 2) : ℝ) : ℂ) := by
    rw [div_add_div _ _ hz hz', hD]
    push_cast
    ring
  have hreal : 2 * lam / ((n : ℝ) + 1) - 2 * b / (b ^ 2 + r ^ 2) =
      (2 * lam * r ^ 2 + b * (2 * mu + lam - 2)) / ((n + 1) * (b ^ 2 + r ^ 2)) := by
    rw [div_sub_div _ _ hn hD0]
    congr 1
    linear_combination 2 * b * hlb
  rw [← hreal, sub_sub, hsum]
  push_cast
  ring

theorem norm_gammaArchTerm_le {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (n : ℕ) (r : ℝ) :
    ‖gammaArchTerm lam mu n r‖ ≤
      (2 * lam * r ^ 2 + gammaArchRate lam mu n * |2 * mu + lam - 2|) /
        ((n + 1) * (gammaArchRate lam mu n ^ 2 + r ^ 2)) := by
  have hb := gammaArchRate_pos hlam hmu n
  have hD : 0 < ((n : ℝ) + 1) * (gammaArchRate lam mu n ^ 2 + r ^ 2) := by positivity
  rw [gammaArchTerm_eq_ofReal hlam hmu, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hD]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (le_of_eq ?_)) hD.le
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * lam * r ^ 2), abs_mul, abs_of_pos hb]

/-! ### Domination -/

/-- `|ĝ(r) T_n(r)| ≤ 2λA/(n+1) · (b_n² + r²)⁻¹ + |2μ + λ − 2|/(b_n(n+1)) |ĝ(r)|`,
`A = ∫ |L u|`. -/
theorem norm_critFourier_mul_gammaArchTerm_le {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) (n : ℕ) (r : ℝ) :
    ‖critFourier u r * gammaArchTerm lam mu n r‖ ≤
      2 * lam * (∫ x, ‖weilLap u x‖) / (n + 1) * (gammaArchRate lam mu n ^ 2 + r ^ 2)⁻¹ +
        |2 * mu + lam - 2| / (gammaArchRate lam mu n * (n + 1)) * ‖critFourier u r‖ := by
  have h2 := norm_gammaArchTerm_le hlam hmu n r
  have hb : 0 < gammaArchRate lam mu n := gammaArchRate_pos hlam hmu n
  set A := ∫ x, ‖weilLap u x‖
  set G := ‖critFourier u r‖
  set b := gammaArchRate lam mu n
  set c := |2 * mu + lam - 2|
  have hc : 0 ≤ c := abs_nonneg _
  have hG : 0 ≤ G := norm_nonneg _
  have h1 : (1 / 4 + r ^ 2) * G ≤ A := mul_norm_critFourier_le hu hus r
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hD : 0 < b ^ 2 + r ^ 2 := by positivity
  rw [norm_mul]
  calc G * ‖gammaArchTerm lam mu n r‖
      ≤ G * ((2 * lam * r ^ 2 + b * c) / ((n + 1) * (b ^ 2 + r ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 hG
    _ = 2 * lam * (G * r ^ 2) / ((n + 1) * (b ^ 2 + r ^ 2)) +
          G * (b * c) / ((n + 1) * (b ^ 2 + r ^ 2)) := by ring
    _ ≤ 2 * lam * A / ((n + 1) * (b ^ 2 + r ^ 2)) + G * (b * c) / ((n + 1) * b ^ 2) := by
        gcongr
        · nlinarith
        · nlinarith
    _ = 2 * lam * A / (n + 1) * (b ^ 2 + r ^ 2)⁻¹ + c / (b * (n + 1)) * G := by
        field_simp

theorem continuous_gammaArchTerm {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (n : ℕ) :
    Continuous fun r ↦ gammaArchTerm lam mu n r := by
  have hb := gammaArchRate_pos hlam hmu n
  have e : (fun r ↦ gammaArchTerm lam mu n r) = fun r ↦
      (((2 * lam * r ^ 2 + gammaArchRate lam mu n * (2 * mu + lam - 2)) /
        ((n + 1) * (gammaArchRate lam mu n ^ 2 + r ^ 2)) : ℝ) : ℂ) :=
    funext fun r ↦ gammaArchTerm_eq_ofReal hlam hmu n r
  rw [e]
  exact Complex.continuous_ofReal.comp
    (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity)

theorem integrable_critFourier_mul_gammaArchTerm {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) (n : ℕ) :
    Integrable fun r ↦ critFourier u r * gammaArchTerm lam mu n r := by
  have hb := gammaArchRate_pos hlam hmu n
  refine (((integrable_inv_sq_add_sq_of_pos hb).const_mul _).add
    ((integrable_critFourier hu hus).norm.const_mul _)).mono' ?_
    (ae_of_all _ fun r ↦ norm_critFourier_mul_gammaArchTerm_le hlam hmu hu hus n r)
  exact ((continuous_critFourier hu.continuous hus).mul
    (continuous_gammaArchTerm hlam hmu n)).aestronglyMeasurable

theorem summable_integral_norm_critFourier_mul_gammaArchTerm {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 ≤ mu) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    Summable fun n : ℕ ↦ ∫ r, ‖critFourier u r * gammaArchTerm lam mu n r‖ := by
  set A := ∫ x, ‖weilLap u x‖
  set G := ∫ r, ‖critFourier u r‖
  set c := |2 * mu + lam - 2|
  have hA : 0 ≤ A := integral_nonneg fun x ↦ norm_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun x ↦ norm_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  set P := 2 * lam * Real.pi * A + c * G
  have hP : 0 ≤ P := by positivity
  have hsum : Summable fun n : ℕ ↦ (lam + 2) * P * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast this
  refine hsum.of_nonneg_of_le (fun n ↦ integral_nonneg fun r ↦ norm_nonneg _) fun n ↦ ?_
  have hb := gammaArchRate_pos hlam hmu n
  have hbn := natCast_add_one_le_mul_gammaArchRate hlam hmu n
  have hn : (0 : ℝ) < n + 1 := by positivity
  calc ∫ r, ‖critFourier u r * gammaArchTerm lam mu n r‖
      ≤ ∫ r : ℝ, (2 * lam * A / ((n : ℝ) + 1) * (gammaArchRate lam mu n ^ 2 + r ^ 2)⁻¹ +
          c / (gammaArchRate lam mu n * (n + 1)) * ‖critFourier u r‖) :=
        integral_mono (integrable_critFourier_mul_gammaArchTerm hlam hmu hu hus n).norm
          (((integrable_inv_sq_add_sq_of_pos hb).const_mul _).add
            ((integrable_critFourier hu hus).norm.const_mul _))
          fun r ↦ norm_critFourier_mul_gammaArchTerm_le hlam hmu hu hus n r
    _ = 2 * lam * A / (n + 1) * (Real.pi / gammaArchRate lam mu n) +
          c / (gammaArchRate lam mu n * (n + 1)) * G := by
        rw [integral_add ((integrable_inv_sq_add_sq_of_pos hb).const_mul _)
          ((integrable_critFourier hu hus).norm.const_mul _), integral_const_mul,
          integral_const_mul, integral_univ_inv_sq_add_sq hb]
    _ = P / (gammaArchRate lam mu n * (n + 1)) := by
        field_simp
        ring
    _ ≤ P / ((n + 1) / (lam + 2) * (n + 1)) := by
        refine div_le_div_of_nonneg_left hP (by positivity)
          (mul_le_mul_of_nonneg_right ?_ hn.le)
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = (lam + 2) * P * (1 / ((n : ℝ) + 1) ^ 2) := by
        field_simp

/-! ### The main theorem -/

/-- **The `n`-th term**:
`∫ ĝ T_n = 2π (2λ u(0)/(n+1) − ∫_0^∞ e^{−b_n t} (u(t) + u(−t)) dt)`. -/
theorem integral_critFourier_mul_gammaArchTerm {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) (n : ℕ) :
    ∫ r : ℝ, critFourier u r * gammaArchTerm lam mu n r =
      2 * Real.pi * (2 * (lam : ℂ) * u 0 / ((n : ℂ) + 1) -
        ∫ t in Ioi (0 : ℝ),
          (Real.exp (-(gammaArchRate lam mu n * t)) : ℂ) * (u t + u (-t))) := by
  have hb : 0 < gammaArchRate lam mu n := gammaArchRate_pos hlam hmu n
  unfold gammaArchTerm
  set b := gammaArchRate lam mu n
  have hg := integrable_critFourier hu hus
  have e : ∀ r : ℝ, critFourier u r * (2 * (lam : ℂ) / ((n : ℂ) + 1) -
      1 / ((b : ℂ) + I * r) - 1 / ((b : ℂ) - I * r)) =
      critFourier u r * (2 * (lam : ℂ) / ((n : ℂ) + 1)) -
        critFourier u r / ((b : ℂ) + I * r) - critFourier u r / ((b : ℂ) - I * r) := by
    intro r
    ring
  simp_rw [e]
  have i1 : Integrable fun r ↦ critFourier u r * (2 * (lam : ℂ) / ((n : ℂ) + 1)) :=
    hg.mul_const _
  have i2 : Integrable fun r : ℝ ↦ critFourier u r / ((b : ℂ) + I * r) :=
    integrable_critFourier_div hu hus (φ := fun r : ℝ ↦ (b : ℂ) + I * r) (by fun_prop) hb
      fun r ↦ by simp
  have i3 : Integrable fun r : ℝ ↦ critFourier u r / ((b : ℂ) - I * r) :=
    integrable_critFourier_div hu hus (φ := fun r : ℝ ↦ (b : ℂ) - I * r) (by fun_prop) hb
      fun r ↦ by simp
  have i12 : Integrable fun r : ℝ ↦
      critFourier u r * (2 * (lam : ℂ) / ((n : ℂ) + 1)) - critFourier u r / ((b : ℂ) + I * r) :=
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

/-- `ĝ K_{λ,μ}` is integrable. -/
theorem integrable_critFourier_mul_gammaArchKernel {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 ≤ mu) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    Integrable fun r ↦ critFourier u r * gammaArchKernel lam mu r := by
  have hint := integrable_tsum_of_summable_integral_norm
    (integrable_critFourier_mul_gammaArchTerm hlam hmu hu hus)
    (fun r ↦ (summable_gammaArchTerm hlam.ne' mu r).mul_left (critFourier u r))
    (summable_integral_norm_critFourier_mul_gammaArchTerm hlam hmu hu hus)
  refine (hint.sub ((integrable_critFourier hu hus).const_mul
    (2 * (lam : ℂ) * Real.eulerMascheroniConstant))).congr (ae_of_all _ fun r ↦ ?_)
  simp only [Pi.sub_apply]
  rw [tsum_mul_left, gammaArchKernel_eq_tsum hlam hmu]
  ring

/-- **One gamma factor of the archimedean term as a series**: for `λ > 0`, `μ ≥ 0`,
`(1/2π) ∫ û(1/2 + ir) K_{λ,μ}(r) dr + 2λγ u(0)
  = Σ_n (2λ u(0)/(n+1) − ∫_0^∞ e^{−((n+μ)/λ + 1/2)t} (u(t) + u(−t)) dt)`. -/
theorem hasSum_gammaArchSide {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ 2 * (lam : ℂ) * u 0 / ((n : ℂ) + 1) -
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-((((n : ℝ) + mu) / lam + 1 / 2) * t)) : ℂ) * (u t + u (-t)))
      (1 / (2 * (Real.pi : ℂ)) * (∫ r : ℝ, critFourier u r * gammaArchKernel lam mu r) +
        2 * (lam : ℂ) * Real.eulerMascheroniConstant * u 0) := by
  set c : ℂ := 2 * (lam : ℂ) * Real.eulerMascheroniConstant with hc
  have hg := integrable_critFourier hu hus
  have hF := integrable_critFourier_mul_gammaArchTerm hlam hmu hu hus
  have hS := summable_integral_norm_critFourier_mul_gammaArchTerm hlam hmu hu hus
  have htsum : ∀ r, ∑' n, critFourier u r * gammaArchTerm lam mu n r =
      critFourier u r * gammaArchKernel lam mu r + c * critFourier u r := by
    intro r
    rw [tsum_mul_left, gammaArchKernel_eq_tsum hlam hmu]
    ring
  have hgK := integrable_critFourier_mul_gammaArchKernel hlam hmu hu hus
  have hsum := hasSum_integral_of_summable_integral_norm hF hS
  simp_rw [htsum, integral_critFourier_mul_gammaArchTerm hlam hmu hu hus] at hsum
  rw [integral_add hgK (hg.const_mul c), integral_const_mul, integral_critFourier hu hus] at hsum
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  rw [← hasSum_mul_left_iff hpi]
  convert hsum using 1
  · rfl
  · rw [mul_add, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
    ring

/-- **A real place** (`λ = 1/2`, `μ = 0`):
`(1/2π) ∫ ĝ K_{1/2,0} + γ u(0) = Σ_n (u(0)/(n+1) − ∫_0^∞ e^{−(2n+1/2)t} (u(t) + u(−t)) dt)`. -/
theorem hasSum_gammaArchSide_half {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ u 0 / ((n : ℂ) + 1) -
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-((2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t)))
      (1 / (2 * (Real.pi : ℂ)) * (∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) 0 r) +
        Real.eulerMascheroniConstant * u 0) := by
  have h := hasSum_gammaArchSide (lam := 1 / 2) (mu := 0) (by norm_num) le_rfl hu hus
  have e1 : ∀ n : ℕ, ((n : ℝ) + 0) / (1 / 2) + 1 / 2 = 2 * n + 1 / 2 := fun n ↦ by ring
  have e2 : (2 * ((1 / 2 : ℝ) : ℂ)) = 1 := by
    push_cast
    ring
  simp only [e1, e2, one_mul] at h
  exact h

/-- **A complex place** (`λ = 1`, `μ = 0`):
`(1/2π) ∫ ĝ K_{1,0} + 2γ u(0) = Σ_n (2u(0)/(n+1) − ∫_0^∞ e^{−(n+1/2)t} (u(t) + u(−t)) dt)`. -/
theorem hasSum_gammaArchSide_one {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦ 2 * u 0 / ((n : ℂ) + 1) -
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-((n + 1 / 2) * t)) : ℂ) * (u t + u (-t)))
      (1 / (2 * (Real.pi : ℂ)) * (∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r) +
        2 * Real.eulerMascheroniConstant * u 0) := by
  have h := hasSum_gammaArchSide (lam := 1) (mu := 0) one_pos le_rfl hu hus
  have e1 : ∀ n : ℕ, ((n : ℝ) + 0) / 1 + 1 / 2 = n + 1 / 2 := fun n ↦ by ring
  simp only [e1, Complex.ofReal_one, mul_one] at h
  exact h

/-- `ζ`'s kernel is one gamma factor at a real place: `K(r) = −log π + K_{1/2,0}(r)`. -/
theorem zetaArchKernel_eq_gammaArchKernel (r : ℝ) :
    zetaArchKernel r = -(Real.log Real.pi : ℂ) + gammaArchKernel (1 / 2) 0 r := by
  unfold zetaArchKernel gammaArchKernel
  have e : ((1 / 2 : ℝ) : ℂ) * (1 / 2 + I * (r : ℂ)) + ((0 : ℝ) : ℂ) = 1 / 4 + I * r / 2 := by
    push_cast
    ring
  rw [e]
  push_cast
  ring

end TauTrack.ExplicitFormula
