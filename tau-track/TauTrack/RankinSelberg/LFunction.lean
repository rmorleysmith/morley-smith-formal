module

public import TauTrack.RankinSelberg.Continuation
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-!
# The Rankin–Selberg `L`-function for complex `s`

For a level-one cusp form `f = ∑ aₙ qⁿ` of weight `k > 0`, the Dirichlet series
`D(s) = ∑ |aₙ|² n^{−s}` (Mathlib's `LSeries` of `n ↦ |aₙ|²`, `rsL`) converges absolutely for
`Re s > k` (`abscissaOfAbsConv_rsCoeff_le`), and for `Re s > 1`

`Λ_RS(s) = π^{−s} Γ(s) ζ(2s) · 2 Γ(s + k − 1) (4π)^{−(s+k−1)} D(s + k − 1)`   (`rsΛ_eq`),

by the identity theorem from the real case (`rsΛ_ofReal`). With the continuation of `Λ_RS`
(`Continuation.lean`) this continues `D` meromorphically.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg).
-/

@[expose] public section

open Complex Filter Topology Set LSeries
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-- The coefficients `|aₙ|²` of the Rankin–Selberg series. -/
noncomputable def rsCoeff (f : CuspForm 𝒮ℒ k) (n : ℕ) : ℂ := (‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ)

/-- The Rankin–Selberg series `D(s) = ∑ |aₙ|² n^{−s}`. -/
noncomputable def rsL (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ := LSeries (rsCoeff f) s

theorem norm_term_rsCoeff (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ‖term (rsCoeff f) σ n‖ = ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
  rw [norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · simp only [hn, ↓reduceIte, rsCoeff, Complex.norm_real, ofReal_re,
      Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem lseriesSummable_rsCoeff (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : (k : ℝ) < σ) :
    LSeriesSummable (rsCoeff f) σ := by
  have hσ0 : 0 < σ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine Summable.of_norm ?_
  simp_rw [norm_term_rsCoeff f hσ0]
  exact summable_norm_sq_mul_rpow_neg hk f hσ

/-- `D(s)` converges absolutely for `Re s > k`. -/
theorem abscissaOfAbsConv_rsCoeff_le (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    abscissaOfAbsConv (rsCoeff f) ≤ (k : ℝ) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦ lseriesSummable_rsCoeff hk f hy

theorem rsL_ofReal (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : (k : ℝ) < σ) :
    rsL f σ = ((∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  have hσ0 : 0 < σ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [rsL, LSeries, ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · simp only [hn, ↓reduceIte, rsCoeff]
    rw [ofReal_mul, ofReal_cpow (Nat.cast_nonneg n), ofReal_neg, cpow_neg, div_eq_mul_inv,
      ofReal_natCast]

/-- `ζ(x) = ∑ n^{−x}` for real `x > 1`. -/
theorem riemannZeta_ofReal {x : ℝ} (hx : 1 < x) :
    riemannZeta x = ((∑' n : ℕ, (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by rwa [ofReal_re]), ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast, ofReal_neg, cpow_neg, one_div]

/-- The right side of `rsΛ_eq`. -/
noncomputable def rsΛRhs (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ :=
  (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) *
    (2 * (Complex.Gamma (s + k - 1) * (4 * π : ℂ) ^ (-(s + k - 1))) * rsL f (s + k - 1))

theorem differentiableAt_rsΛRhs (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (rsΛRhs f) s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hΓ : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Complex.Gamma w := fun w hw ↦
    Complex.differentiableAt_Gamma w fun m h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h4π : (4 * π : ℂ) ≠ 0 := by
    have : (4 * π : ℂ) = ((4 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact ofReal_ne_zero.mpr (by positivity)
  have hre : (s + k - 1).re = s.re + k - 1 := by simp
  have hD : DifferentiableAt ℂ (fun w ↦ rsL f (w + k - 1)) s := by
    have hab : abscissaOfAbsConv (rsCoeff f) < ((s + k - 1).re : EReal) := by
      refine (abscissaOfAbsConv_rsCoeff_le hk f).trans_lt ?_
      rw [hre]
      exact_mod_cast (by linarith : (k : ℝ) < s.re + k - 1)
    exact (LSeries_hasDerivAt hab).differentiableAt.comp s (by fun_prop)
  unfold rsΛRhs
  refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_)
    (DifferentiableAt.mul (DifferentiableAt.const_mul (DifferentiableAt.mul ?_ ?_) _) hD)
  · exact (differentiableAt_id.neg).const_cpow (Or.inl hπ)
  · exact hΓ s (by linarith)
  · refine (differentiableAt_riemannZeta ?_).comp s (differentiableAt_id.const_mul 2)
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · exact (hΓ (s + k - 1) (by rw [hre]; linarith)).comp s (by fun_prop)
  · exact ((differentiableAt_id.add_const _).sub_const _).neg.const_cpow (Or.inl h4π)

/-- **The Rankin–Selberg `L`-function for `Re s > 1`**:
`Λ_RS(s) = π^{−s}Γ(s)ζ(2s) · 2Γ(s + k − 1)(4π)^{−(s+k−1)} D(s + k − 1)`. -/
theorem rsΛ_eq (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs : 1 < s.re) :
    rsΛ hk f s = rsΛRhs f s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set U : Set ℂ := {s | 1 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ (rsΛ hk f) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUo
    have hw' : 1 < w.re := hw
    refine (differentiableAt_rsΛ hk f (fun h ↦ ?_) (fun h ↦ ?_)).differentiableWithinAt
    · rw [h] at hw'; simp at hw'; linarith
    · rw [h] at hw'; simp at hw'
  have hR : AnalyticOnNhd ℂ (rsΛRhs f) U :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ (differentiableAt_rsΛRhs hk f hw).differentiableWithinAt) hUo
  have hreal : ∀ σ : ℝ, 1 < σ → rsΛ hk f σ = rsΛRhs f σ := by
    intro σ hσ
    rw [rsΛ_ofReal hk f hσ, rsΛRhs,
      show (σ : ℂ) + k - 1 = ((σ + k - 1 : ℝ) : ℂ) by push_cast; ring,
      rsL_ofReal hk f (by linarith),
      show (2 : ℂ) * σ = ((2 * σ : ℝ) : ℂ) by push_cast; ring,
      riemannZeta_ofReal (by linarith), Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      show (4 * π : ℂ) = ((4 * π : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_neg, ← ofReal_neg, ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity),
      gammaFactor]
    push_cast
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), rsΛ hk f z = rsΛRhs f z := by
    have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[≠] 2) (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_ofReal.tendsto 2).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        intro h
        have h2 : σ = 2 := by exact_mod_cast Set.mem_singleton_iff.mp h
        exact hσ h2
    refine hmap.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with σ hσ
    exact hreal σ hσ
  exact hL.eqOn_of_preconnected_of_frequently_eq hR (convex_halfSpace_re_gt 1).isPreconnected
    (show (1 : ℝ) < (2 : ℂ).re by norm_num) hfreq hs

end TauTrack.RankinSelberg
