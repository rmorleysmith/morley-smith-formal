module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
public import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral
public import TauCeti.Analysis.Calculus.Deriv.Fract

/-!
# Lerch's formula from Stirling's remainder

For `a ∈ (0, 1]`, **`∂ₛζ(0, a) = log Γ(a) − ½ log 2π`** (`deriv_hurwitzZeta_zero`), proved from
Tau Ceti's Stieltjes form of Stirling's remainder. The periodic quadratic
`P(t) = (fract t − fract t²)/2` (`0 ≤ P ≤ 1/8`, `fractQuad`) gives the kernel
`J(s) = ∫₀^∞ P(t)(t + a)^{−s−2} dt` (`stirlingKernel`), holomorphic for `Re s > −1`.

* `interval_identity`: on `[n, n + 1]`, where `P(t) = q(t − n)` with `q(u) = (u − u²)/2`, the
  function `q g′ − q′ g` has derivative `q g″ + g` for `g(t) = (t + a)^{−s}` (as `q″ = −1`), so
  `s(s + 1) ∫ₙ^{n+1} P(t)(t + a)^{−s−2} dt = (g(n) + g(n + 1))/2 − ∫ₙ^{n+1} g`, by the
  fundamental theorem of calculus alone.
* `partial_identity`, `hurwitzZeta_eq_of_one_lt_re`: summing over `n < N` and letting `N → ∞`
  in the half-plane `Re s > 1` of the Hurwitz series.
* `hurwitzZeta_eq_stirlingKernel`: **`ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1) J(s)`** for
  `Re s > −1`, `s ≠ 1`, by the identity theorem on the cut half-plane `{Re s > −1} ∖ [1, ∞)`,
  which is star-shaped about `0` (`differentiableOn_stirlingKernel` by Tau Ceti's
  `analyticOnNhd_integral_of_dominated`).
* `stirlingKernel_zero`: `J(0) = ∫₀^∞ P(t)/(t + a)² dt` is Tau Ceti's `stirlingRemainder a`
  `= log Γ(a) − ((a − ½) log a − a + ½ log 2π)` (`TauCeti.stirlingRemainder_eq_integral`).
* `deriv_hurwitzZeta_zero`: at `s = 0` the three terms have derivatives `a log a − a`,
  `−½ log a` and `J(0)`, which add up to `log Γ(a) − ½ log 2π`.

The reading: `∂ₛζ(0, a)` and `log Γ(a)` share the remainder `∫₀^∞ P(t)/(t + a)² dt`, their main
terms are both Stirling's `(a − ½) log a − a`, and they differ by the constant `½ log 2π`. In
zeta-regularised form this is `∏_{n ≥ 0} (n + a) = √(2π)/Γ(a)`.

Classical: Lerch (1894) for `∂ₛζ(0, a)` [memory]; Stieltjes's form `∫₀^∞ P(t)/(t + a)² dt` of
Stirling's remainder [memory]; the second-order Euler–Maclaurin continuation of Hurwitz's zeta
function to `Re s > −1` [memory]. Stirling's remainder in Stieltjes form and the holomorphy of
parametric integrals are Tau Ceti's; Hurwitz's zeta function is Mathlib's.
-/

@[expose] public section

open Complex Filter Set MeasureTheory Topology HurwitzZeta
open scoped Real

namespace TauTrack.Zeros.LerchStirling

/-- The periodic quadratic `P(t) = (fract t − fract t²)/2`, with `0 ≤ P ≤ 1/8`. -/
noncomputable def fractQuad (t : ℝ) : ℝ :=
  (Int.fract t - Int.fract t ^ 2) / 2

/-- The Stirling kernel `J(s) = ∫₀^∞ P(t) (t + a)^{−s−2} dt`. -/
noncomputable def stirlingKernel (a : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)

theorem continuous_fractQuad : Continuous fractQuad :=
  Int.continuous_fract_sub_fract_sq.div_const 2

theorem fractQuad_nonneg (t : ℝ) : 0 ≤ fractQuad t :=
  div_nonneg (Int.fract_sub_fract_sq_nonneg t) zero_le_two

theorem norm_fractQuad_le (t : ℝ) : ‖(fractQuad t : ℂ)‖ ≤ 1 / 8 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractQuad_nonneg t)]
  unfold fractQuad
  linarith [Int.fract_sub_fract_sq_le t]

/-- On `[n, n + 1]`, `P(t) = q(t − n)` with `q(u) = (u − u²)/2`; at `t = n + 1` both sides
vanish. -/
theorem fractQuad_eq_of_mem_Icc {n : ℕ} {t : ℝ} (ht : t ∈ Icc (n : ℝ) (n + 1)) :
    fractQuad t = ((t - n) - (t - n) ^ 2) / 2 := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · have hf : Int.fract t = 0 := by
      rw [h, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
      exact Int.fract_natCast _
    rw [fractQuad, hf, h]
    ring
  · have hfl : ⌊t⌋ = (n : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; exact ht.1, by push_cast; exact h⟩
    rw [fractQuad, ← Int.self_sub_floor, hfl]
    push_cast
    ring

/-- `d/dt (t + a)^w = w (t + a)^{w−1}` for real `t` with `t + a > 0`. -/
theorem hasDerivAt_ofReal_add_cpow {a t : ℝ} (ht : 0 < t + a) (w : ℂ) :
    HasDerivAt (fun u : ℝ => ((u : ℂ) + a) ^ w) (w * ((t : ℂ) + a) ^ (w - 1)) t := by
  have hmem : ((t : ℂ) + a) ∈ slitPlane := by
    rw [← ofReal_add]
    exact ofReal_mem_slitPlane.2 ht
  have h := ((hasDerivAt_id (t : ℂ)).add_const (a : ℂ)).cpow_const (c := w) hmem
  simpa using h.comp_ofReal

theorem continuousOn_ofReal_add_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ContinuousOn (fun t : ℝ => ((t : ℂ) + a) ^ w) (Ici 0) := fun t ht =>
  (hasDerivAt_ofReal_add_cpow (by have : (0 : ℝ) ≤ t := ht; linarith) w).continuousAt
    |>.continuousWithinAt

theorem continuousOn_kernel {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ContinuousOn (fun t : ℝ => (fractQuad t : ℂ) * ((t : ℂ) + a) ^ w) (Ici 0) :=
  (continuous_ofReal.comp continuous_fractQuad).continuousOn.mul (continuousOn_ofReal_add_cpow ha w)

private theorem uIcc_subset_Ici {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : uIcc x y ⊆ Ici 0 := by
  rw [uIcc_of_le hxy]
  exact fun t ht => le_trans hx ht.1

/-- **The unit-interval identity.** For `g(t) = (t + a)^{−s}` and `q(u) = (u − u²)/2`, the
function `q(t − n) g′(t) − q′(t − n) g(t)` has derivative `q(t − n) g″(t) + g(t)`; integrating over
`[n, n + 1]`, where `P(t) = q(t − n)`, gives
`s(s + 1) ∫ₙ^{n+1} P(t)(t + a)^{−s−2} dt = (g(n) + g(n + 1))/2 − ∫ₙ^{n+1} g`. -/
theorem interval_identity {a : ℝ} (ha : 0 < a) (s : ℂ) (n : ℕ) :
    s * (s + 1) * ∫ t in (n : ℝ)..(n + 1), (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2) =
      (((n : ℂ) + a) ^ (-s) + ((n : ℂ) + 1 + a) ^ (-s)) / 2 -
        ∫ t in (n : ℝ)..(n + 1), ((t : ℂ) + a) ^ (-s) := by
  set q : ℝ → ℂ := fun t => (((t : ℂ) - n) - ((t : ℂ) - n) ^ 2) / 2
  set q' : ℝ → ℂ := fun t => (1 - 2 * ((t : ℂ) - n)) / 2
  have hx : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := fun t =>
    (hasDerivAt_id t).ofReal_comp
  have hq : ∀ t : ℝ, HasDerivAt q (q' t) t := by
    intro t
    have := (((hx t).sub_const (n : ℂ)).sub (((hx t).sub_const (n : ℂ)).pow 2)).div_const 2
    convert this using 1
    simp only [q']
    push_cast
    ring
  have hq' : ∀ t : ℝ, HasDerivAt q' (-1) t := by
    intro t
    have := ((((hx t).sub_const (n : ℂ)).const_mul 2).const_sub 1).div_const 2
    convert this using 1
    ring
  have hsub : uIcc (n : ℝ) (n + 1) ⊆ Ici 0 := uIcc_subset_Ici (Nat.cast_nonneg n) (by linarith)
  have hpos : ∀ t ∈ uIcc (n : ℝ) (n + 1), 0 < t + a := fun t ht => by
    have : (0 : ℝ) ≤ t := hsub ht
    linarith
  let F : ℝ → ℂ := fun t =>
    q t * (-s * ((t : ℂ) + a) ^ (-s - 1)) - q' t * ((t : ℂ) + a) ^ (-s)
  let f' : ℝ → ℂ := fun t =>
    q t * (s * (s + 1) * ((t : ℂ) + a) ^ (-s - 2)) + ((t : ℂ) + a) ^ (-s)
  have hderiv : ∀ t ∈ uIcc (n : ℝ) (n + 1), HasDerivAt F (f' t) t := by
    intro t ht
    have h0 := hasDerivAt_ofReal_add_cpow (hpos t ht) (-s)
    have h1 := hasDerivAt_ofReal_add_cpow (hpos t ht) (-s - 1)
    have := ((hq t).mul (h1.const_mul (-s))).sub ((hq' t).mul h0)
    convert this using 1
    simp only [f']
    rw [show -s - 1 - 1 = -s - 2 by ring]
    ring
  have hA : IntervalIntegrable (fun t => q t * (s * (s + 1) * ((t : ℂ) + a) ^ (-s - 2))) volume
      (n : ℝ) (n + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_iff_continuousAt.2 fun t => (hq t).continuousAt).continuousOn.mul
      (continuousOn_const.mul ((continuousOn_ofReal_add_cpow ha _).mono hsub))
  have hB : IntervalIntegrable (fun t : ℝ => ((t : ℂ) + a) ^ (-s)) volume (n : ℝ) (n + 1) :=
    ((continuousOn_ofReal_add_cpow ha _).mono hsub).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hA.add hB)
  have hsplit : ∫ t in (n : ℝ)..(n + 1), f' t =
      s * (s + 1) * (∫ t in (n : ℝ)..(n + 1), (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)) +
        ∫ t in (n : ℝ)..(n + 1), ((t : ℂ) + a) ^ (-s) := by
    rw [intervalIntegral.integral_add hA hB, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [q, fractQuad_eq_of_mem_Icc ht]
    push_cast
    ring
  rw [hsplit] at hFTC
  have hend : F ((n : ℝ) + 1) - F n =
      (((n : ℂ) + a) ^ (-s) + ((n : ℂ) + 1 + a) ^ (-s)) / 2 := by
    simp only [F, q, q']
    push_cast
    ring
  rw [hend] at hFTC
  linear_combination hFTC

/-- **Summing the unit intervals.** For every `N`,
`s(s + 1) ∫₀ᴺ P(t)(t + a)^{−s−2} dt = Σ_{n<N} (g(n) + g(n + 1))/2 − ∫₀ᴺ g` with
`g(t) = (t + a)^{−s}`. -/
theorem partial_identity {a : ℝ} (ha : 0 < a) (s : ℂ) (N : ℕ) :
    s * (s + 1) * ∫ t in (0 : ℝ)..N, (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2) =
      ∑ n ∈ Finset.range N, (((n : ℂ) + a) ^ (-s) + ((n : ℂ) + 1 + a) ^ (-s)) / 2 -
        ∫ t in (0 : ℝ)..N, ((t : ℂ) + a) ^ (-s) := by
  have hsub : ∀ k : ℕ, uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ici 0 := fun k =>
    uIcc_subset_Ici (Nat.cast_nonneg k) (by push_cast; linarith)
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)) (a := fun k : ℕ => (k : ℝ))
    (n := N) fun k _ => ((continuousOn_kernel ha _).mono (hsub k)).intervalIntegrable
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => ((t : ℂ) + a) ^ (-s)) (a := fun k : ℕ => (k : ℝ))
    (n := N) fun k _ => ((continuousOn_ofReal_add_cpow ha _).mono (hsub k)).intervalIntegrable
  simp only [Nat.cast_zero, Nat.cast_succ] at h1 h2
  rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => interval_identity ha s k

/-- `∫₀ᴺ (t + a)^{−s} dt = (a^{1−s} − (N + a)^{1−s})/(s − 1)` for `s ≠ 1`. -/
theorem integral_ofReal_add_cpow {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) {N : ℝ}
    (hN : 0 ≤ N) :
    ∫ t in (0 : ℝ)..N, ((t : ℂ) + a) ^ (-s) =
      ((a : ℂ) ^ (1 - s) - ((N : ℂ) + a) ^ (1 - s)) / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -((t : ℂ) + a) ^ (1 - s) / (s - 1))]
  · simp only [ofReal_zero, zero_add]
    ring
  · intro t ht
    rw [uIcc_of_le hN] at ht
    have := ((hasDerivAt_ofReal_add_cpow (a := a) (t := t) (by linarith [ht.1]) (1 - s)).neg
      ).div_const (s - 1)
    convert this using 1
    rw [show 1 - s - 1 = -s by ring]
    field_simp
    ring
  · exact ((continuousOn_ofReal_add_cpow ha _).mono (uIcc_subset_Ici le_rfl hN)).intervalIntegrable

/-- `(N + a)^w → 0` for `Re w < 0`. -/
theorem tendsto_natCast_add_cpow {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun N : ℕ => ((N : ℂ) + a) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hN : Tendsto (fun N : ℕ => (N : ℝ) + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_neg_atTop (y := -w.re) (by linarith)).comp hN
  refine h.congr fun N => ?_
  have hpos : (0 : ℝ) < N + a := by positivity
  rw [Function.comp_apply, neg_neg, show ((N : ℂ) + a) = (((N : ℝ) + a : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hpos]

/-- The kernel's integrand is integrable on `(0, ∞)` for `Re s > −1` (Tau Ceti's bound for
bounded weights). -/
theorem integrableOn_kernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ => (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)) (Ioi 0) :=
  TauCeti.integrableOn_mul_ofReal_add_cpow_of_norm_le
    (continuous_ofReal.comp continuous_fractQuad).aestronglyMeasurable
    (ae_of_all _ norm_fractQuad_le) (ofReal_mem_slitPlane.2 ha) (by simp; linarith)

/-- **The continuation formula in the half-plane of convergence.** For `a ∈ (0, 1]` and
`Re s > 1`, `ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1) J(s)`. -/
theorem hurwitzZeta_eq_of_one_lt_re {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) {s : ℂ} (hs : 1 < s.re) :
    hurwitzZeta (a : UnitAddCircle) s =
      (a : ℂ) ^ (1 - s) / (s - 1) + (a : ℂ) ^ (-s) / 2 + s * (s + 1) * stirlingKernel a s := by
  have ha0 : 0 < a := ha.1
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  set ζ := hurwitzZeta (a : UnitAddCircle) s with hζ
  have hS : HasSum (fun n : ℕ => ((n : ℂ) + a) ^ (-s)) ζ := by
    have := hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2⟩ hs
    refine this.congr_fun fun n => ?_
    rw [cpow_neg, one_div]
  have hT : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + a) ^ (-s)) atTop (𝓝 ζ) :=
    hS.tendsto_sum_nat
  have hT1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1 + a) ^ (-s)) atTop
      (𝓝 (ζ - (a : ℂ) ^ (-s))) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 hT).sub_const ((a : ℂ) ^ (-s))
    refine this.congr fun N => ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_sub_cancel_right]
  have hI : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..N, ((t : ℂ) + a) ^ (-s)) atTop
      (𝓝 ((a : ℂ) ^ (1 - s) / (s - 1))) := by
    have h0 := tendsto_natCast_add_cpow ha0 (w := 1 - s) (by simp; linarith)
    have := (h0.const_sub ((a : ℂ) ^ (1 - s))).div_const (s - 1)
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [integral_ofReal_add_cpow ha0 hs1 (Nat.cast_nonneg N)]
    push_cast
    rfl
  have hL : Tendsto (fun N : ℕ => s * (s + 1) *
      ∫ t in (0 : ℝ)..N, (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)) atTop
      (𝓝 (s * (s + 1) * stirlingKernel a s)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_kernel ha0 (by linarith))
      tendsto_natCast_atTop_atTop).const_mul _
  have hR : Tendsto (fun N : ℕ => s * (s + 1) *
      ∫ t in (0 : ℝ)..N, (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)) atTop
      (𝓝 ((ζ + (ζ - (a : ℂ) ^ (-s))) / 2 - (a : ℂ) ^ (1 - s) / (s - 1))) := by
    have := ((hT.add hT1).div_const 2).sub hI
    refine this.congr fun N => ?_
    rw [partial_identity ha0 s N, ← Finset.sum_add_distrib, Finset.sum_div]
  have := tendsto_nhds_unique hL hR
  linear_combination -this

/-- `J` is holomorphic on the half-plane `Re s > −1`: on `σ₁ < Re s < σ₂` the integrand is
bounded by `(1/8)((t + a)^{−σ₁−2} + (t + a)^{−σ₂−2})`, and Tau Ceti's
`analyticOnNhd_integral_of_dominated` needs no bound on the derivative. -/
theorem differentiableOn_stirlingKernel {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (stirlingKernel a) {s : ℂ | -1 < s.re} := by
  have hU : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const continuous_re
  refine (TauCeti.analyticOnNhd_integral_of_dominated (μ := volume.restrict (Ioi 0))
    (F := fun s t => (fractQuad t : ℂ) * ((t : ℂ) + a) ^ (-s - 2)) hU
    (fun s hs => (integrableOn_kernel ha hs).aestronglyMeasurable) ?_ ?_).differentiableOn
  · intro s₀ hs₀
    have hs₀' : -1 < s₀.re := hs₀
    set δ := (s₀.re + 1) / 2 with hδ
    refine ⟨{w : ℂ | s₀.re - δ < w.re ∧ w.re < s₀.re + δ}, ?_,
      fun t => 1 / 8 * ((t + a) ^ (-(s₀.re - δ) - 2) + (t + a) ^ (-(s₀.re + δ) - 2)), ?_, ?_⟩
    · exact ((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)).mem_nhds
        (show s₀.re - δ < s₀.re ∧ s₀.re < s₀.re + δ by constructor <;> linarith)
    · refine Integrable.const_mul (Integrable.add ?_ ?_) _
      · exact integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
      · exact integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht0 : (0 : ℝ) < t := ht
      have hta : 0 < t + a := by linarith
      rw [norm_mul, show ((t : ℂ) + a) = ((t + a : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos hta]
      have h2 : (t + a) ^ (-w - 2).re ≤
          (t + a) ^ (-(s₀.re - δ) - 2) + (t + a) ^ (-(s₀.re + δ) - 2) := by
        have hre : (-w - 2).re = -w.re - 2 := by simp
        rw [hre]
        rcases le_total (t + a) 1 with h | h
        · exact (Real.rpow_le_rpow_of_exponent_ge hta h (by linarith [hw.2])).trans
            (le_add_of_nonneg_left (by positivity))
        · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith [hw.1])).trans
            (le_add_of_nonneg_right (by positivity))
      exact mul_le_mul (norm_fractQuad_le t) h2 (by positivity) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hne : ((t : ℂ) + a) ≠ 0 := by
      rw [show ((t : ℂ) + a) = ((t + a : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_ne_zero.2 (by linarith)
    intro s _
    exact (((differentiableAt_id.neg.sub_const 2).const_cpow (Or.inl hne)).const_mul
      _).differentiableWithinAt

/-- At `s = 0` the kernel is Stirling's remainder in Stieltjes form (Tau Ceti):
`J(0) = ∫₀^∞ P(t)/(t + a)² dt = log Γ(a) − ((a − ½) log a − a + ½ log 2π)`. -/
theorem stirlingKernel_zero {a : ℝ} (ha : 0 < a) :
    stirlingKernel a 0 = TauCeti.stirlingRemainder a := by
  rw [TauCeti.stirlingRemainder_eq_integral (ofReal_mem_slitPlane.2 ha), stirlingKernel]
  congr 1
  funext t
  rw [neg_zero, zero_sub, cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast,
    add_comm (t : ℂ), div_eq_mul_inv]
  rfl

/-- The cut half-plane `{Re s > −1} ∖ [1, ∞)`. -/
def cutDomain : Set ℂ := {s | -1 < s.re ∧ (s.im ≠ 0 ∨ s.re < 1)}

theorem isOpen_cutDomain : IsOpen cutDomain := by
  show IsOpen ({s : ℂ | -1 < s.re} ∩ ({s | s.im ≠ 0} ∪ {s | s.re < 1}))
  exact (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_ne_fun continuous_im continuous_const).union
      (isOpen_lt continuous_re continuous_const))

theorem zero_mem_cutDomain : (0 : ℂ) ∈ cutDomain := ⟨by simp, Or.inr (by simp)⟩

theorem ne_one_of_mem_cutDomain {s : ℂ} (hs : s ∈ cutDomain) : s ≠ 1 := by
  rintro rfl
  simp [cutDomain] at hs

/-- The cut half-plane is star-shaped about `0`, hence connected. -/
theorem starConvex_cutDomain : StarConvex ℝ 0 cutDomain := by
  intro y hy b c hb hc hbc
  obtain ⟨h1, h2⟩ := hy
  simp only [smul_zero, zero_add]
  refine ⟨?_, ?_⟩
  · rw [Complex.smul_re, smul_eq_mul]
    rcases le_total 0 y.re with h | h
    · nlinarith [mul_nonneg hc h]
    · nlinarith [mul_nonneg hb (neg_nonneg.2 h)]
  · rcases h2 with h | h
    · rcases eq_or_lt_of_le hc with rfl | hc'
      · right
        simp
      · left
        rw [Complex.smul_im, smul_eq_mul]
        exact mul_ne_zero hc'.ne' h
    · right
      rw [Complex.smul_re, smul_eq_mul]
      rcases le_total y.re 0 with h' | h'
      · nlinarith [mul_nonneg hc (neg_nonneg.2 h')]
      · nlinarith [mul_nonneg hb h']

/-- The identity theorem on the cut half-plane, from the half-plane of convergence. -/
theorem eqOn_cutDomain {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    EqOn (hurwitzZeta (a : UnitAddCircle))
      (fun s => (a : ℂ) ^ (1 - s) / (s - 1) + (a : ℂ) ^ (-s) / 2 +
        s * (s + 1) * stirlingKernel a s) cutDomain := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.1.ne'
  have hf : AnalyticOnNhd ℂ (hurwitzZeta (a : UnitAddCircle)) cutDomain :=
    DifferentiableOn.analyticOnNhd (fun s hs =>
      (differentiableAt_hurwitzZeta _ (ne_one_of_mem_cutDomain hs)).differentiableWithinAt)
      isOpen_cutDomain
  have hg : AnalyticOnNhd ℂ (fun s => (a : ℂ) ^ (1 - s) / (s - 1) + (a : ℂ) ^ (-s) / 2 +
      s * (s + 1) * stirlingKernel a s) cutDomain := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_cutDomain
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (ne_one_of_mem_cutDomain hs)
    have hJ : DifferentiableAt ℂ (stirlingKernel a) s :=
      (differentiableOn_stirlingKernel ha.1 s hs.1).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds hs.1)
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
      (Or.inl ha0)).div (differentiableAt_id.sub_const 1) hs1).add
      ((differentiableAt_id.neg.const_cpow (Or.inl ha0)).div_const 2)).add
      ((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul hJ)
  have hpre : IsPreconnected cutDomain :=
    (starConvex_cutDomain.isPathConnected zero_mem_cutDomain).isConnected.isPreconnected
  have h₀ : (2 + I) ∈ cutDomain := ⟨by norm_num, Or.inl (by norm_num)⟩
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hpre h₀ ?_
  filter_upwards [hopen.mem_nhds (by norm_num : (2 + I) ∈ {s : ℂ | 1 < s.re})]
    with s hs
  exact hurwitzZeta_eq_of_one_lt_re ha hs

/-- **The continuation of Hurwitz's zeta function by the Stirling kernel.** For `a ∈ (0, 1]`,
`Re s > −1` and `s ≠ 1`,
`ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1) ∫₀^∞ P(t)(t + a)^{−s−2} dt`. -/
theorem hurwitzZeta_eq_stirlingKernel {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : -1 < s.re) (hs1 : s ≠ 1) :
    hurwitzZeta (a : UnitAddCircle) s =
      (a : ℂ) ^ (1 - s) / (s - 1) + (a : ℂ) ^ (-s) / 2 + s * (s + 1) * stirlingKernel a s := by
  by_cases hV : s ∈ cutDomain
  · exact eqOn_cutDomain ha hV
  · refine hurwitzZeta_eq_of_one_lt_re ha ?_
    have hV' : s.im = 0 ∧ 1 ≤ s.re := by
      simp only [cutDomain, Set.mem_ofPred_eq, not_and, not_or, not_not, not_lt] at hV
      exact hV hs
    refine lt_of_le_of_ne hV'.2 fun h => hs1 ?_
    exact Complex.ext (by simp [← h]) (by simp [hV'.1])

/-- **Lerch's formula** (1894): for `a ∈ (0, 1]`, `∂ₛζ(0, a) = log Γ(a) − ½ log 2π`. -/
theorem deriv_hurwitzZeta_zero {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    deriv (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma x) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.1.ne'
  have hev : hurwitzZeta (x : UnitAddCircle) =ᶠ[𝓝 0] fun s => (x : ℂ) ^ (1 - s) / (s - 1) +
      (x : ℂ) ^ (-s) / 2 + s * (s + 1) * stirlingKernel x s := by
    filter_upwards [isOpen_cutDomain.mem_nhds zero_mem_cutDomain] with s hs
    exact eqOn_cutDomain hx hs
  rw [hev.deriv_eq]
  have hJ : HasDerivAt (stirlingKernel x) (deriv (stirlingKernel x) 0) 0 :=
    ((differentiableOn_stirlingKernel hx.1 0 (by simp)).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).hasDerivAt
  have h1 := ((hasDerivAt_id' (0 : ℂ)).const_sub 1).const_cpow (c := (x : ℂ)) (Or.inl hx0)
  have h2 := (hasDerivAt_id' (0 : ℂ)).sub_const 1
  have h3 := h1.div h2 (by norm_num)
  have h4 := (hasDerivAt_id' (0 : ℂ)).neg.const_cpow (c := (x : ℂ)) (Or.inl hx0)
  have h5 := (hasDerivAt_id' (0 : ℂ)).mul ((hasDerivAt_id' (0 : ℂ)).add_const 1)
  have h := (h3.add (h4.div_const 2)).add (h5.mul hJ)
  refine h.deriv.trans ?_
  rw [stirlingKernel_zero hx.1, TauCeti.stirlingRemainder_ofReal hx.1, ← ofReal_log hx.1.le]
  simp only [Pi.neg_apply, Pi.mul_apply, sub_zero, neg_zero, cpow_one, cpow_zero, zero_sub,
    zero_add, mul_one, one_mul, zero_mul, add_zero]
  push_cast
  ring

end TauTrack.Zeros.LerchStirling
