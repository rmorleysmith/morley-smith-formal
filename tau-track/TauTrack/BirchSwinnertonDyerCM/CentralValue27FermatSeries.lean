module

public import TauTrack.LatticeLadder.AtRhoRungThree
public import TauTrack.EtaQuotients.PairForm
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Represented series on the real interval, and termwise differentiation

`Rep A F` (`LevelEleven/Integral.lean`) says that the integer power series `A` converges absolutely
on the open unit disc with sum `F`. This file adds what the Fermat-cubic route to the central value
of `27a3` needs (`docs/batches/S56-central-value-27.md`, step F5), for any series:

* `rep_add`, `rep_const`, `rep_eq_of_eq`: sums, constants, and equal series have equal sums.
* `rep_differentiableAt`, **`rep_thetaD`**: the sum is differentiable on the disc and
  `q·F′(q)` is the sum of `thetaD A` (coefficients `n·aₙ`): termwise differentiation, from Mathlib's
  `hasSum_deriv_of_summable_norm`.
* `rev A x = Σ aₙ xⁿ`, the sum at a real point; `rep_ofReal_rev`: it is `F x` for `|x| < 1`;
  `rep_rev_mul`, `rep_rev_add`, `rep_rev_pow`: it is multiplicative and additive on represented series.
* **`rep_hasDerivAt_rev`**: `rev A` has a derivative `d` at every real `x` with `|x| < 1`, and
  `x·d = rev (thetaD A) x`.
-/

@[expose] public section

open PowerSeries Filter Topology

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.LatticeLadder

open TauTrack TauTrack.EtaQuotients

variable {A B : ℤ⟦X⟧} {F G : ℂ → ℂ}

/-! ### Sums, constants, equal series -/

theorem rep_add (hA : Rep A F) (hB : Rep B G) : Rep (A + B) (fun q ↦ F q + G q) := by
  intro q hq
  obtain ⟨sA, eA⟩ := hA q hq
  obtain ⟨sB, eB⟩ := hB q hq
  have key : ∀ n, (((A + B).coeff n : ℤ) : ℂ) * q ^ n =
      (A.coeff n : ℂ) * q ^ n + (B.coeff n : ℂ) * q ^ n := by
    intro n
    rw [map_add]
    push_cast
    ring
  simp only [key]
  refine ⟨?_, ?_⟩
  · exact (sA.add sB).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ norm_add_le _ _
  · rw [Summable.tsum_add sA.of_norm sB.of_norm, eA, eB]

theorem rep_const (c : ℤ) : Rep (C c : ℤ⟦X⟧) (fun _ ↦ (c : ℂ)) := by
  intro q hq
  have h : ∀ n, (((C c : ℤ⟦X⟧).coeff n : ℤ) : ℂ) * q ^ n = if n = 0 then (c : ℂ) else 0 := by
    intro n
    rw [PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]
  simp only [h]
  refine ⟨?_, by simp⟩
  exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn
    simp [hn]

theorem rep_eq_of_eq (hA : Rep A F) (hB : Rep B G) (h : A = B) {q : ℂ} (hq : ‖q‖ < 1) :
    F q = G q := by
  subst h
  rw [← (hA q hq).2, ← (hB q hq).2]

/-! ### Termwise differentiation on the disc -/

private theorem rep_deriv_aux (hA : Rep A F) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ F q ∧
      HasSum (fun n : ℕ ↦ ((n : ℂ) * (A.coeff n : ℂ)) * q ^ n) (q * deriv F q) := by
  set r : ℝ := (‖q‖ + 1) / 2 with hr
  have hr0 : 0 ≤ r := by have := norm_nonneg q; rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hqr : ‖q‖ < r := by rw [hr]; linarith
  have hqU : q ∈ Metric.ball (0 : ℂ) r := by simpa using hqr
  have hu : Summable fun n : ℕ ↦ ‖(A.coeff n : ℂ)‖ * r ^ n := by
    have h := (hA (r : ℂ) (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0])).1
    simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg hr0] using h
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun w : ℂ ↦ (A.coeff n : ℂ) * w ^ n)
      (Metric.ball (0 : ℂ) r) := by fun_prop
  have hle (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) :
      ‖(A.coeff n : ℂ) * w ^ n‖ ≤ ‖(A.coeff n : ℂ)‖ * r ^ n := by
    rw [norm_mul, norm_pow]
    have hw' : ‖w‖ < r := by simpa using hw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le n) (norm_nonneg _)
  have hev : F =ᶠ[𝓝 q] fun w : ℂ ↦ ∑' n : ℕ, (A.coeff n : ℂ) * w ^ n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq)]
      with w hw
    exact ((hA w (by simpa using hw)).2).symm
  have hd := (Complex.differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball
    hle).differentiableAt (Metric.isOpen_ball.mem_nhds hqU)
  refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
  have hs := Complex.hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball hle hqU
  rw [← hev.deriv_eq] at hs
  convert hs.mul_left q using 2 with n
  have hdn : deriv (fun w : ℂ ↦ (A.coeff n : ℂ) * w ^ n) q =
      (A.coeff n : ℂ) * ((n : ℂ) * q ^ (n - 1)) := by
    simp
  rw [hdn]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- The sum of a represented series is differentiable on the open unit disc. -/
theorem rep_differentiableAt (hA : Rep A F) {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ F q :=
  (rep_deriv_aux hA hq).1

/-- **Termwise differentiation**: `q·F′(q)` is the sum of `thetaD A`. -/
theorem rep_thetaD (hA : Rep A F) : Rep (thetaD A) (fun q ↦ q * deriv F q) := by
  intro q hq
  have hs := (rep_deriv_aux hA hq).2
  have key : ∀ n : ℕ, (((thetaD A).coeff n : ℤ) : ℂ) * q ^ n =
      ((n : ℂ) * (A.coeff n : ℂ)) * q ^ n := by
    intro n
    rw [coeff_thetaD]
    push_cast
    rfl
  simp only [key]
  exact ⟨hs.summable.norm, hs.tsum_eq⟩

/-! ### The sum at a real point -/

/-- The sum `Σ aₙ xⁿ` of an integer power series at a real point. -/
noncomputable def rev (A : ℤ⟦X⟧) (x : ℝ) : ℝ := ∑' n : ℕ, ((coeff n A : ℤ) : ℝ) * x ^ n

theorem norm_ofReal_lt_one {x : ℝ} (hx : |x| < 1) : ‖(x : ℂ)‖ < 1 := by
  rwa [Complex.norm_real, Real.norm_eq_abs]

theorem rep_ofReal_rev (hA : Rep A F) {x : ℝ} (hx : |x| < 1) : F x = ((rev A x : ℝ) : ℂ) := by
  obtain ⟨-, he⟩ := hA _ (norm_ofReal_lt_one hx)
  rw [← he, rev, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

theorem rep_summable_rev (hA : Rep A F) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ ((coeff n A : ℤ) : ℝ) * x ^ n := by
  obtain ⟨hs, -⟩ := hA _ (norm_ofReal_lt_one hx)
  refine Summable.of_norm ?_
  convert hs using 2 with n
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real]
  simp

theorem rep_rev_mul (hA : Rep A F) (hB : Rep B G) {x : ℝ} (hx : |x| < 1) :
    rev (A * B) x = rev A x * rev B x := by
  have h := rep_ofReal_rev (hA.mul hB) hx
  simp only [rep_ofReal_rev hA hx, rep_ofReal_rev hB hx] at h
  exact_mod_cast h.symm

theorem rep_rev_add (hA : Rep A F) (hB : Rep B G) {x : ℝ} (hx : |x| < 1) :
    rev (A + B) x = rev A x + rev B x := by
  have h := rep_ofReal_rev (rep_add hA hB) hx
  simp only [rep_ofReal_rev hA hx, rep_ofReal_rev hB hx] at h
  exact_mod_cast h.symm

theorem rep_rev_pow (hA : Rep A F) {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : |x| < 1) :
    rev (A ^ k) x = rev A x ^ k := by
  have h := rep_ofReal_rev (hA.pow hk) hx
  simp only [rep_ofReal_rev hA hx] at h
  exact_mod_cast h.symm

theorem rev_X {x : ℝ} (hx : |x| < 1) : rev (X : ℤ⟦X⟧) x = x := by
  have h := rep_ofReal_rev Rep.var hx
  exact_mod_cast h.symm

theorem rev_C (c : ℤ) {x : ℝ} (hx : |x| < 1) : rev (C c : ℤ⟦X⟧) x = c := by
  have h := rep_ofReal_rev (rep_const c) hx
  exact_mod_cast h.symm

theorem rev_zero (A : ℤ⟦X⟧) : rev A 0 = constantCoeff A := by
  rw [rev, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- **Termwise differentiation on the real interval**: `rev A` has a derivative `d` at `x`, and
`x·d` is the sum of `thetaD A`. -/
theorem rep_hasDerivAt_rev (hA : Rep A F) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (rev A) (deriv F x).re x ∧ x * (deriv F x).re = rev (thetaD A) x := by
  have hq := norm_ofReal_lt_one hx
  refine ⟨?_, ?_⟩
  · have hd := (rep_differentiableAt hA hq).hasDerivAt.real_of_complex
    refine hd.congr_of_eventuallyEq ?_
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [rep_ofReal_rev hA hy, Complex.ofReal_re]
  · have h := rep_ofReal_rev (rep_thetaD hA) hx
    have h2 := congrArg Complex.re h
    simpa using h2

theorem rep_continuousAt_rev (hA : Rep A F) {x : ℝ} (hx : |x| < 1) : ContinuousAt (rev A) x :=
  (rep_hasDerivAt_rev hA hx).1.continuousAt

end TauTrack.BirchSwinnertonDyerCM
