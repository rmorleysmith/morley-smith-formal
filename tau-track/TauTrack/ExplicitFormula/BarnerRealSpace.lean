module

public import TauTrack.ExplicitFormula.WeilEquivalence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Real-space Barner–Weil functionals and equivalences for Dedekind `ζ_K` and Dirichlet `L(s, χ)`

Generalises the real-space Barner–Weil bridge for `ζ` (`S75/WeilEquivalence.lean`, stage W1) to
all three local archimedean factors — even real `Γ_ℝ(s)`, odd real `Γ_ℝ(s + 1)`, and complex
`Γ_ℂ(s)` — together with the real-space prime-power sums for Dirichlet `L(s, χ)` and Dedekind
`ζ_K`:

* **Odd real place (`λ = 1/2, μ = 1/2`) and Dirichlet archimedean term**:
  `barnerArchimedeanOdd`, `barnerArchimedeanOddReal`, `barnerArchimedeanOdd_eq_neg_gammaArchSide`,
  `barnerDirichletArchimedean`, `barnerDirichletArchimedean_eq_neg_dirichletArchSide`.
* **Complex place (`λ = 1, μ = 0`) and Dedekind archimedean term**:
  `barnerArchimedeanComplex`, `barnerArchimedeanComplexReal`,
  `barnerArchimedeanComplex_eq_neg_gammaArchSide`, `barnerDedekindArchimedean`,
  `barnerDedekindArchimedeanReal`, `barnerDedekindArchimedean_eq_neg_dedekindArchSide`.
* **Non-archimedean prime-power sums**:
  `barnerDirichletNonArchimedean`, `tsum_barnerDirichletNonArchimedean_eq_primeSide`,
  `barnerDedekindNonArchimedean`, `barnerDedekindNonArchimedeanReal`,
  `tsum_barnerDedekindNonArchimedean_eq_primeSide`, together with nonnegativity
  (`barnerDedekindNonArchimedeanReal_nonneg`, `tsum_barnerDedekindNonArchimedeanReal_nonneg`)
  and summability (`summable_barnerDedekindNonArchimedeanReal`).
* **Unconditional Barner–Weil explicit formulas, Odlyzko–Poitou master inequality, and positivity
  equivalences**:
  `dedekind_barnerExplicitFormula`, `dedekind_barnerExplicitFormula_real`,
  `dedekind_odlyzko_master_ineq`, `dirichlet_barnerExplicitFormula`,
  `dedekindERH_iff_barnerWeilPositivity`, `dedekindERH_iff_barnerWeilPositivity_real`,
  `dirichletGRH_iff_barnerWeilPositivity`, `grh_iff_barnerWeilPositivity`.

Classical: Weil (1952), Odlyzko (1975), Poitou (1977), Barner (1981).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace
  IsDedekindDomain TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
open scoped ComplexConjugate ComplexOrder ContDiff nonZeroDivisors NumberField

/-! ### Shared analytic helpers for the Barner real-space integral -/

/-- `2 / (e^{ct} + 1)` is integrable on `(0, ∞)` for `c > 0`. -/
private theorem integrableOn_two_div_exp_mul_add_one {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ (2 : ℝ) / (Real.exp (c * t) + 1)) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ (2 : ℝ) / (Real.exp (c * t) + 1) :=
    continuous_const.div ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
      continuous_const) fun t ↦ by positivity
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul 2).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hpos : 0 < Real.exp (c * t) + 1 := by positivity
  rw [Real.norm_of_nonneg (by positivity), neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos (c * t)) (by linarith)

/-- `∫_0^∞ 2 / (e^{ct} + 1) dt = (2 / c) log 2` for `c > 0`. -/
private theorem integral_two_div_exp_mul_add_one {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (2 : ℝ) / (Real.exp (c * t) + 1) = 2 / c * Real.log 2 := by
  have hint := integrableOn_two_div_exp_mul_add_one hc
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(2 / c) * Real.log (1 + Real.exp (-(c * x))))
        ((2 : ℝ) / (Real.exp (c * t) + 1)) t := by
    intro t _
    have h0 : HasDerivAt (fun x : ℝ ↦ -(c * x)) (-c) t := by
      simpa [neg_mul] using (hasDerivAt_id t).const_mul (-c)
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(c * x))) (-c * Real.exp (-(c * t))) t := by
      simpa [mul_comm] using h0.exp.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (-(c * x))))
        (-c * Real.exp (-(c * t)) / (1 + Real.exp (-(c * t)))) t :=
      h1.log (by positivity)
    convert h2.const_mul (-(2 / c)) using 1
    have hcne : c ≠ 0 := hc.ne'
    have hene : Real.exp (c * t) ≠ 0 := (Real.exp_pos _).ne'
    have h1ne : Real.exp (c * t) + 1 ≠ 0 := by positivity
    have h2ne : 1 + Real.exp (-(c * t)) ≠ 0 := by positivity
    rw [Real.exp_neg]
    field_simp
  have hcont : ContinuousWithinAt
      (fun x : ℝ ↦ -(2 / c) * Real.log (1 + Real.exp (-(c * x)))) (Ici 0) 0 :=
    (Continuous.continuousAt (continuous_const.mul
      (Continuous.log (by fun_prop) fun x ↦ by positivity))).continuousWithinAt
  have htend : Tendsto (fun x : ℝ ↦ -(2 / c) * Real.log (1 + Real.exp (-(c * x))))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ -(c * x)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(c * x))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hmul)
    rw [add_zero] at h1
    have h2 : Tendsto (fun x : ℝ ↦ -(2 / c) * Real.log (1 + Real.exp (-(c * x)))) atTop
        (𝓝 (-(2 / c) * Real.log 1)) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
    simpa using h2
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simp only [mul_zero, neg_zero, Real.exp_zero, one_add_one_eq_two, zero_sub, neg_mul,
    neg_neg] at hFTC
  exact hFTC

/-- Dominated convergence for the geometric Laplace sum `Σ_n ∫_0^∞ e^{-ant} g(t) dt`:
for `a > 0`, `g ∈ C¹(ℝ, ℂ)` with `g(0) = 0` and `‖g(t)‖ ≤ C₂ e^{-t/2}` on `t ≥ 0`,
the partial sums converge to `∫_0^∞ g(t) / (1 - e^{-at}) dt`, and the limit integrand is
integrable on `(0, ∞)`. -/
private theorem tendsto_sum_integral_exp_mul_eq_integral_div {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg_c1 : ContDiff ℝ 1 g) (hg0 : g 0 = 0) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2))) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * (n : ℝ) * t)) : ℂ) * g t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), g t / ((1 - Real.exp (-(a * t)) : ℝ) : ℂ))) ∧
    IntegrableOn (fun t : ℝ ↦ g t / ((1 - Real.exp (-(a * t)) : ℝ) : ℂ)) (Ioi 0) := by
  have hg_cont : Continuous g := hg_c1.continuous
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv g s‖ ≤ C₁ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg_c1.continuous_deriv le_rfl).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s hs).trans (le_max_left _ _)⟩
  have hg_small : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ C₁ * t := by
    intro t ht
    have hFTC : ∫ s in (0 : ℝ)..t, deriv g s = g t - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hg_c1.differentiable one_ne_zero s).hasDerivAt)
        ((hg_c1.continuous_deriv le_rfl).intervalIntegrable 0 t)
    rw [hg0, sub_zero] at hFTC
    rw [← hFTC]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := C₁) fun s hs ↦ by
        rw [Set.uIoc_of_le ht.1.le] at hs
        exact hC₁.2 s ⟨hs.1.le, hs.2.trans ht.2⟩
    rwa [sub_zero, abs_of_pos ht.1] at hle
  have hgeom_inv : ∀ t : ℝ, 0 < t → (1 - Real.exp (-(a * t)))⁻¹ ≤ 1 + 1 / (a * t) := by
    intro t ht
    have h1 : 1 + a * t ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
    have h2 : Real.exp (-(a * t)) ≤ (1 + a * t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 : a * t / (1 + a * t) ≤ 1 - Real.exp (-(a * t)) := by
      have hsub : 1 - (1 + a * t)⁻¹ = a * t / (1 + a * t) := by field_simp; ring
      linarith
    have h4 : (1 - Real.exp (-(a * t)))⁻¹ ≤ (a * t / (1 + a * t))⁻¹ :=
      inv_anti₀ (by positivity) h3
    have h5 : (a * t / (1 + a * t))⁻¹ = 1 + 1 / (a * t) := by field_simp; ring
    linarith
  set bound : ℝ → ℝ := fun t ↦ ‖g t‖ * (1 - Real.exp (-(a * t)))⁻¹
  have hden_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < 1 - Real.exp (-(a * t)) := fun t ht ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha (mem_Ioi.mp ht))))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hcont_on : ContinuousOn bound (Ioi 0) :=
      hg_cont.norm.continuousOn.mul
        ((continuousOn_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn).inv₀
          fun t ht ↦ (hden_pos t ht).ne')
    set M : ℝ := max (C₁ * (1 + 1 / a) * Real.exp (1 / 2)) (C₂ * (1 + 1 / a))
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul M).mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hdp := hden_pos t ht
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hdp.le))]
    by_cases ht1 : t ≤ 1
    · have h1 := hg_small t ⟨ht0, ht1⟩
      have h2 := hgeom_inv t ht0
      have h3 : C₁ * t * (1 + 1 / (a * t)) = C₁ * t + C₁ / a := by field_simp
      have h4 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h5 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by
        have : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h6 : C₁ * t + C₁ / a ≤ C₁ * (1 + 1 / a) := by
        have : C₁ * (1 + 1 / a) = C₁ + C₁ / a := by ring
        nlinarith [hC₁.1]
      calc ‖g t‖ * (1 - Real.exp (-(a * t)))⁻¹
          ≤ (C₁ * t) * (1 + 1 / (a * t)) :=
            mul_le_mul h1 h2 (inv_nonneg.mpr hdp.le) (mul_nonneg hC₁.1 ht0.le)
        _ = C₁ * t + C₁ / a := h3
        _ ≤ C₁ * (1 + 1 / a) := h6
        _ ≤ C₁ * (1 + 1 / a) * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t)) := by
            have hnn : 0 ≤ C₁ * (1 + 1 / a) := mul_nonneg hC₁.1 (by positivity)
            nlinarith
        _ = C₁ * (1 + 1 / a) * Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
        _ ≤ M * Real.exp (-(1 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at ht1
      have h1 := hg_large t ht0.le
      have h2 := hgeom_inv t ht0
      have h3 : 1 + 1 / (a * t) ≤ 1 + 1 / a := by
        gcongr
        nlinarith
      calc ‖g t‖ * (1 - Real.exp (-(a * t)))⁻¹
          ≤ (C₂ * Real.exp (-(t / 2))) * (1 + 1 / a) :=
            mul_le_mul h1 (h2.trans h3) (inv_nonneg.mpr hdp.le)
              (mul_nonneg hC₂ (Real.exp_pos _).le)
        _ = C₂ * (1 + 1 / a) * Real.exp (-(1 / 2 : ℝ) * t) := by ring_nf
        _ ≤ M * Real.exp (-(1 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hterm_int : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-(a * (n : ℝ) * t)) : ℂ) * g t) (Ioi 0) := by
    intro n
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul
      C₂).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he1 : Real.exp (-(a * (n : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc Real.exp (-(a * (n : ℝ) * t)) * ‖g t‖
        ≤ 1 * (C₂ * Real.exp (-(t / 2))) :=
          mul_le_mul he1 (hg_large t ht0.le) (norm_nonneg _) zero_le_one
      _ = C₂ * Real.exp (-(1 / 2 : ℝ) * t) := by ring_nf
  have hlim : Tendsto (fun N : ℕ ↦
      ∫ t in Ioi (0 : ℝ),
        (∑ n ∈ Finset.range N, (Real.exp (-(a * (n : ℝ) * t)) : ℂ) * g t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t / ((1 - Real.exp (-(a * t)) : ℝ) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          (Real.exp (-(a * (n : ℝ) * t)) : ℂ) * g t).aestronglyMeasurable)
      hbound_int (fun N ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hr : Real.exp (-(a * t)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht0))
      have hgeom_sum : ∑ n ∈ Finset.range N, Real.exp (-(a * t)) ^ n ≤
          (1 - Real.exp (-(a * t)))⁻¹ := by
        rw [geom_sum_eq hr.ne]
        have hpos : 0 < 1 - Real.exp (-(a * t)) := sub_pos.mpr hr
        have hnum : 1 - Real.exp (-(a * t)) ^ N ≤ 1 := by
          have : 0 ≤ Real.exp (-(a * t)) ^ N := pow_nonneg (Real.exp_pos _).le N
          linarith
        rw [div_eq_mul_inv, show (Real.exp (-(a * t)) ^ N - 1) * (Real.exp (-(a * t)) - 1)⁻¹ =
          (1 - Real.exp (-(a * t)) ^ N) * (1 - Real.exp (-(a * t)))⁻¹ by
            rw [← neg_sub 1 (Real.exp (-(a * t)) ^ N), ← neg_sub 1 (Real.exp (-(a * t))),
              inv_neg, mul_neg, neg_mul, neg_neg]]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) hnum
      rw [← Finset.sum_mul, norm_mul, ← Complex.ofReal_sum, Complex.norm_real]
      have hpow : ∀ n : ℕ, Real.exp (-(a * (n : ℝ) * t)) = Real.exp (-(a * t)) ^ n := fun n ↦ by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp_rw [hpow]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ pow_nonneg (Real.exp_pos _).le n),
        mul_comm]
      exact mul_le_mul_of_nonneg_left hgeom_sum (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow : ∀ n : ℕ, (Real.exp (-(a * (n : ℝ) * t)) : ℂ) =
          ((Real.exp (-(a * t)) : ℝ) : ℂ) ^ n := fun n ↦ by
        rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]; congr 2; ring
      have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht0)))).tendsto_sum_nat
      have hC := (Complex.continuous_ofReal.tendsto _).comp hgeom
      have hmul := hC.mul_const (g t)
      rw [Complex.ofReal_inv, mul_comm (_⁻¹ : ℂ) (g t), ← div_eq_mul_inv] at hmul
      refine hmul.congr fun N ↦ ?_
      simp only [Function.comp_apply, ← Finset.sum_mul, hpow, Complex.ofReal_sum,
        Complex.ofReal_pow]
  have hInt_all :
      IntegrableOn (fun t : ℝ ↦ g t / ((1 - Real.exp (-(a * t)) : ℝ) : ℂ)) (Ioi 0) := by
    have hcont_on :
        ContinuousOn (fun t : ℝ ↦ g t / ((1 - Real.exp (-(a * t)) : ℝ) : ℂ)) (Ioi 0) :=
      hg_cont.continuousOn.div
        (Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_const.sub (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg).continuousOn) (mapsTo_univ _ _))
        fun t ht ↦ Complex.ofReal_ne_zero.mpr (hden_pos t ht).ne'
    refine hbound_int.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hden_pos t ht).le, div_eq_mul_inv]
  refine ⟨hlim.congr fun N ↦ ?_, hInt_all⟩
  exact integral_finsetSum _ fun n _ ↦ hterm_int n

/-! ### Part 1: Real places (`Γ_ℝ(s)` and `Γ_ℝ(s + 1)`) and Dirichlet archimedean term -/

/-- `barnerArchimedeanReal` embeds as `barnerArchimedean` on real-valued functions. -/
theorem ofReal_barnerArchimedeanReal (f : ℝ → ℝ) :
    (barnerArchimedeanReal f : ℂ) = barnerArchimedean (fun x ↦ (f x : ℂ)) := by
  unfold barnerArchimedean barnerArchimedeanReal
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_ofNat]

/-- Integrability of the even-real Barner integrand on `(0, ∞)` for `u ∈ C¹_c(ℝ, ℂ)`. -/
theorem integrableOn_barnerArchimedean {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) :
    IntegrableOn (fun t : ℝ ↦
      ((Real.exp (t / 2) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
  set g : ℝ → ℂ := fun t ↦
    (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * (Real.exp (-(2 * t)) : ℂ) * u 0
  have hg_c1 : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(t / 2)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(2 * t)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
    exact (h1.mul (hu.add (hu.comp contDiff_neg))).sub
      ((contDiff_const.mul h2).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [g]; ring
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hus
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  set C₂ : ℝ := 2 * B + 2 * ‖u 0‖
  have hC₂ : 0 ≤ C₂ := by positivity
  have hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2)) := by
    intro t ht
    have hexp : Real.exp (-(2 * t)) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith)
    calc ‖g t‖ ≤ ‖(Real.exp (-(t / 2)) : ℂ) * (u t + u (-t))‖ +
            ‖2 * (Real.exp (-(2 * t)) : ℂ) * u 0‖ := norm_sub_le _ _
      _ = Real.exp (-(t / 2)) * ‖u t + u (-t)‖ + 2 * Real.exp (-(2 * t)) * ‖u 0‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_ofNat]
      _ ≤ Real.exp (-(t / 2)) * (‖u t‖ + ‖u (-t)‖) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp (-(t / 2)) * (B + B) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          · exact hB t
          · exact hB (-t)
      _ = C₂ * Real.exp (-(t / 2)) := by ring
  have hInt_all :=
    (tendsto_sum_integral_exp_mul_eq_integral_div (by norm_num : (0 : ℝ) < 2) hg_c1 hg0 hC₂
      hg_large).2
  have hsplit_eq : EqOn
      (fun t : ℝ ↦ g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ))
      (fun t : ℝ ↦
        ((Real.exp (t / 2) : ℂ) * (u t + u (-t)) - 2 * u 0) /
            ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) +
          ((2 / (Real.exp (1 * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden1 : ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hden2 : ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith : -t < t)).ne')
    have hden3 : ((Real.exp (1 * t) + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have he_half : cexp ((t : ℂ) / 2) = cexp (t : ℂ) * cexp (-((t : ℂ) / 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he_neg : cexp (-(t : ℂ)) = (cexp (t : ℂ))⁻¹ := Complex.exp_neg (t : ℂ)
    have he_neg2 : cexp (-(2 * (t : ℂ))) = (cexp (t : ℂ))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, sq, ← Complex.exp_add]; congr 1; ring
    have hcexp_ne : cexp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    simp only [g, one_mul] at hden3 ⊢
    push_cast at hden1 hden2 hden3 ⊢
    rw [he_neg2] at hden1 ⊢
    rw [he_neg] at hden2 ⊢
    rw [he_half]
    generalize cexp (t : ℂ) = E at hden1 hden2 hden3 hcexp_ne ⊢
    have hE2 : E ^ 2 - 1 ≠ 0 := fun h ↦ hden2 (by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h))
    have h1' : 1 - E⁻¹ ^ 2 = (E ^ 2 - 1) / E ^ 2 := by field_simp
    have h2' : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
    rw [h1', h2']
    field_simp
    ring
  have hInt_tail :
      IntegrableOn (fun t : ℝ ↦ ((2 / (Real.exp (1 * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) :=
    ((integrableOn_two_div_exp_mul_add_one one_pos).ofReal (𝕜 := ℂ)).mul_const (u 0)
  refine (hInt_all.sub hInt_tail).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, hsplit_eq ht]
  ring

/-- Integrability of the real even-real Barner integrand on `(0, ∞)` for `f ∈ C¹_c(ℝ, ℝ)`. -/
theorem integrableOn_barnerArchimedeanReal {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    IntegrableOn (fun t : ℝ ↦
      (Real.exp (t / 2) * (f t + f (-t)) - 2 * f 0) / (Real.exp t - Real.exp (-t))) (Ioi 0) := by
  have hC := integrableOn_barnerArchimedean (Complex.ofRealCLM.contDiff.comp hf)
    (hfs.comp_left Complex.ofReal_zero)
  refine (Complex.reCLM.integrable_comp hC).congr (ae_of_all _ fun t ↦ ?_)
  have h : (((Real.exp (t / 2) * (f t + f (-t)) - 2 * f 0) /
      (Real.exp t - Real.exp (-t)) : ℝ) : ℂ) =
      ((Real.exp (t / 2) : ℂ) * ((Complex.ofRealCLM ∘ f) t + (Complex.ofRealCLM ∘ f) (-t)) -
        2 * (Complex.ofRealCLM ∘ f) 0) / ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) := by
    simp [Complex.ofRealCLM_apply]
  dsimp only
  rw [← h, Complex.reCLM_apply, Complex.ofReal_re]

/-- Even real place (`λ = 1/2, μ = 0`): `barnerArchimedean u` in terms of `gammaArchKernel`. -/
theorem barnerArchimedean_eq_neg_gammaArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    barnerArchimedean u =
      (Real.log Real.pi : ℂ) * u 0 -
        1 / (2 * (Real.pi : ℂ)) *
          ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) 0 r := by
  rw [barnerArchimedean_eq_neg_zetaArchSide hu hus]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := integrable_critFourier hu hus
  have hgk := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    hu hus
  have hfun : (fun r : ℝ ↦ bilatFourier u (1 / 2 + I * r) * zetaArchKernel r) =
      fun r : ℝ ↦ -(Real.log Real.pi : ℂ) * critFourier u r +
        critFourier u r * gammaArchKernel (1 / 2) 0 r := by
    ext r
    rw [zetaArchKernel_eq_gammaArchKernel, critFourier]
    ring
  rw [zetaArchSide, hfun, integral_add (hg.const_mul _) hgk, integral_const_mul,
    integral_critFourier hu hus]
  field_simp
  ring

/-- Barner's real-space archimedean functional for an odd real place (`Γ_ℝ(s + 1)`,
`λ = 1/2, μ = 1/2`):
`(log(4π) + γ) u(0) + ∫_0^∞ (e^{-t/2}(u(t) + u(−t)) − 2 u(0)) / (e^t − e^{−t}) dt`. -/
noncomputable def barnerArchimedeanOdd (u : ℝ → ℂ) : ℂ :=
  ((Real.log (4 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * u 0 +
    ∫ t in Ioi (0 : ℝ),
      ((Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)

/-- Real-valued version of `barnerArchimedeanOdd` on `ℝ → ℝ`. -/
noncomputable def barnerArchimedeanOddReal (f : ℝ → ℝ) : ℝ :=
  (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) * f 0 +
    ∫ t in Ioi (0 : ℝ),
      (Real.exp (-(t / 2)) * (f t + f (-t)) - 2 * f 0) / (Real.exp t - Real.exp (-t))

/-- `barnerArchimedeanOddReal` embeds as `barnerArchimedeanOdd` on real-valued functions. -/
theorem ofReal_barnerArchimedeanOddReal (f : ℝ → ℝ) :
    (barnerArchimedeanOddReal f : ℂ) = barnerArchimedeanOdd (fun x ↦ (f x : ℂ)) := by
  unfold barnerArchimedeanOdd barnerArchimedeanOddReal
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_ofNat]

/-- Integrability of the odd-real Barner integrand on `(0, ∞)` for `u ∈ C¹_c(ℝ, ℂ)`. -/
theorem integrableOn_barnerArchimedeanOdd {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) :
    IntegrableOn (fun t : ℝ ↦
      ((Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
  set g : ℝ → ℂ := fun t ↦
    (Real.exp (-(3 / 2 * t)) : ℂ) * (u t + u (-t)) - 2 * (Real.exp (-(2 * t)) : ℂ) * u 0
  have hg_c1 : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(3 / 2 * t)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(2 * t)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
    exact (h1.mul (hu.add (hu.comp contDiff_neg))).sub
      ((contDiff_const.mul h2).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [g]; ring
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hus
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  set C₂ : ℝ := 2 * B + 2 * ‖u 0‖
  have hC₂ : 0 ≤ C₂ := by positivity
  have hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2)) := by
    intro t ht
    have hexp1 : Real.exp (-(3 / 2 * t)) ≤ Real.exp (-(t / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-(2 * t)) ≤ Real.exp (-(t / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ‖g t‖ ≤ ‖(Real.exp (-(3 / 2 * t)) : ℂ) * (u t + u (-t))‖ +
            ‖2 * (Real.exp (-(2 * t)) : ℂ) * u 0‖ := norm_sub_le _ _
      _ = Real.exp (-(3 / 2 * t)) * ‖u t + u (-t)‖ + 2 * Real.exp (-(2 * t)) * ‖u 0‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_ofNat]
      _ ≤ Real.exp (-(t / 2)) * (‖u t‖ + ‖u (-t)‖) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp (-(t / 2)) * (B + B) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          · exact hB t
          · exact hB (-t)
      _ = C₂ * Real.exp (-(t / 2)) := by ring
  have hInt_all :=
    (tendsto_sum_integral_exp_mul_eq_integral_div (by norm_num : (0 : ℝ) < 2) hg_c1 hg0 hC₂
      hg_large).2
  have hsplit_eq : EqOn
      (fun t : ℝ ↦ g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ))
      (fun t : ℝ ↦
        ((Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * u 0) /
            ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) +
          ((2 / (Real.exp (1 * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden1 : ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hden2 : ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith : -t < t)).ne')
    have hden3 : ((Real.exp (1 * t) + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have he_32 : cexp (-(3 / 2 * (t : ℂ))) = cexp (-((t : ℂ) / 2)) * (cexp (t : ℂ))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have he_neg : cexp (-(t : ℂ)) = (cexp (t : ℂ))⁻¹ := Complex.exp_neg (t : ℂ)
    have he_neg2 : cexp (-(2 * (t : ℂ))) = (cexp (t : ℂ))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, sq, ← Complex.exp_add]; congr 1; ring
    have hcexp_ne : cexp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    simp only [g, one_mul] at hden3 ⊢
    push_cast at hden1 hden2 hden3 ⊢
    rw [he_neg2] at hden1 ⊢
    rw [he_neg] at hden2 ⊢
    rw [he_32]
    generalize cexp (t : ℂ) = E at hden1 hden2 hden3 hcexp_ne ⊢
    have hE2 : E ^ 2 - 1 ≠ 0 := fun h ↦ hden2 (by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h))
    have h1' : 1 - E⁻¹ ^ 2 = (E ^ 2 - 1) / E ^ 2 := by field_simp
    have h2' : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
    rw [h1', h2']
    field_simp
    ring
  have hInt_tail :
      IntegrableOn (fun t : ℝ ↦ ((2 / (Real.exp (1 * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) :=
    ((integrableOn_two_div_exp_mul_add_one one_pos).ofReal (𝕜 := ℂ)).mul_const (u 0)
  refine (hInt_all.sub hInt_tail).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, hsplit_eq ht]
  ring

/-- Integrability of the real odd-real Barner integrand on `(0, ∞)` for `f ∈ C¹_c(ℝ, ℝ)`. -/
theorem integrableOn_barnerArchimedeanOddReal {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    IntegrableOn (fun t : ℝ ↦
      (Real.exp (-(t / 2)) * (f t + f (-t)) - 2 * f 0) / (Real.exp t - Real.exp (-t))) (Ioi 0) := by
  have hC := integrableOn_barnerArchimedeanOdd (Complex.ofRealCLM.contDiff.comp hf)
    (hfs.comp_left Complex.ofReal_zero)
  refine (Complex.reCLM.integrable_comp hC).congr (ae_of_all _ fun t ↦ ?_)
  have h : (((Real.exp (-(t / 2)) * (f t + f (-t)) - 2 * f 0) /
      (Real.exp t - Real.exp (-t)) : ℝ) : ℂ) =
      ((Real.exp (-(t / 2)) : ℂ) * ((Complex.ofRealCLM ∘ f) t + (Complex.ofRealCLM ∘ f) (-t)) -
        2 * (Complex.ofRealCLM ∘ f) 0) / ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) := by
    simp [Complex.ofRealCLM_apply]
  dsimp only
  rw [← h, Complex.reCLM_apply, Complex.ofReal_re]

/-- **Odd real place (`λ = 1/2, μ = 1/2`)**: for every `u ∈ C²_c(ℝ, ℂ)`, `barnerArchimedeanOdd u`
equals `(log π) u(0) − (1/2π) ∫ û(1/2 + ir) K_{1/2, 1/2}(r) dr`. -/
theorem barnerArchimedeanOdd_eq_neg_gammaArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    barnerArchimedeanOdd u =
      (Real.log Real.pi : ℂ) * u 0 -
        1 / (2 * (Real.pi : ℂ)) *
          ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) (1 / 2) r := by
  set g : ℝ → ℂ := fun t ↦
    (Real.exp (-(3 / 2 * t)) : ℂ) * (u t + u (-t)) - 2 * (Real.exp (-(2 * t)) : ℂ) * u 0
  have hg_c1 : ContDiff ℝ 1 g := by
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(3 / 2 * t)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(2 * t)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
    exact (h1.mul (hu1.add (hu1.comp contDiff_neg))).sub
      ((contDiff_const.mul h2).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [g]; ring
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hus
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  set C₂ : ℝ := 2 * B + 2 * ‖u 0‖
  have hC₂ : 0 ≤ C₂ := by positivity
  have hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2)) := by
    intro t ht
    have hexp1 : Real.exp (-(3 / 2 * t)) ≤ Real.exp (-(t / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-(2 * t)) ≤ Real.exp (-(t / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ‖g t‖ ≤ ‖(Real.exp (-(3 / 2 * t)) : ℂ) * (u t + u (-t))‖ +
            ‖2 * (Real.exp (-(2 * t)) : ℂ) * u 0‖ := norm_sub_le _ _
      _ = Real.exp (-(3 / 2 * t)) * ‖u t + u (-t)‖ + 2 * Real.exp (-(2 * t)) * ‖u 0‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_ofNat]
      _ ≤ Real.exp (-(t / 2)) * (‖u t‖ + ‖u (-t)‖) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp (-(t / 2)) * (B + B) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          · exact hB t
          · exact hB (-t)
      _ = C₂ * Real.exp (-(t / 2)) := by ring
  obtain ⟨hS_lim2, hInt_all⟩ :=
    tendsto_sum_integral_exp_mul_eq_integral_div (by norm_num : (0 : ℝ) < 2) hg_c1 hg0 hC₂ hg_large
  have hterm_eq : ∀ n : ℕ,
      -(2 * ((1 / 2 : ℝ) : ℂ) * u 0 / ((n : ℂ) + 1) -
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (-((((n : ℝ) + 1 / 2) / (1 / 2) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t := by
    intro n
    have hrate : ((n : ℝ) + 1 / 2) / (1 / 2) + 1 / 2 = 2 * (n : ℝ) + 3 / 2 := by ring
    have h1 : IntegrableOn (fun t : ℝ ↦
        (Real.exp (-((2 * (n : ℝ) + 3 / 2) * t)) : ℂ) * (u t + u (-t))) (Ioi 0) :=
      integrableOn_exp_mul_Ioi_of_bounded (C := 2 * B)
        (hu.continuous.add (hu.continuous.comp continuous_neg))
        (fun x ↦ (norm_add_le _ _).trans (by
          change ‖u x‖ + ‖u (-x)‖ ≤ 2 * B
          linarith [hB x, hB (-x)])) (by positivity)
    have h2 : IntegrableOn (fun t : ℝ ↦
        (Real.exp (-(2 * ((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi_of_bounded continuous_const (fun _ ↦ le_rfl) (by positivity)
    have hpt : ∀ t : ℝ, (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t =
        (Real.exp (-((2 * (n : ℝ) + 3 / 2) * t)) : ℂ) * (u t + u (-t)) -
          (Real.exp (-(2 * ((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0) := by
      intro t
      simp only [g, mul_sub]
      congr 1
      · rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3; ring
      · have : (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * (2 * (Real.exp (-(2 * t)) : ℂ) * u 0) =
            ((Real.exp (-(2 * (n : ℝ) * t)) * Real.exp (-(2 * t)) : ℝ) : ℂ) * (2 * u 0) := by
          push_cast; ring
        rw [this, ← Real.exp_add]
        congr 3; ring
    have hu0 : ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * ((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0) =
        u 0 / ((n : ℂ) + 1) := by
      rw [integral_mul_const, integral_complex_ofReal]
      have hint_exp : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * ((n : ℝ) + 1)) * t) =
          1 / (2 * ((n : ℝ) + 1)) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0]
        simp
      have heq_f : (fun t : ℝ ↦ Real.exp (-(2 * ((n : ℝ) + 1) * t))) =
          fun t : ℝ ↦ Real.exp (-(2 * ((n : ℝ) + 1)) * t) := by ext t; congr 1; ring
      rw [heq_f, hint_exp]
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast
      field_simp
    simp_rw [hpt, hrate]
    rw [integral_sub h1 h2, hu0]
    push_cast
    ring
  have hS_lim1 : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t)
      atTop (𝓝 (-(1 / (2 * (Real.pi : ℂ)) *
        (∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) (1 / 2) r) +
        2 * ((1 / 2 : ℝ) : ℂ) * Real.eulerMascheroniConstant * u 0))) := by
    have h := (hasSum_gammaArchSide (lam := 1 / 2) (mu := 1 / 2) (by norm_num) (by norm_num)
      hu hus).neg.tendsto_sum_nat
    refine h.congr fun N ↦ ?_
    simp_rw [Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, hterm_eq]
  have hmain := tendsto_nhds_unique hS_lim1 hS_lim2
  have hsplit_eq : EqOn
      (fun t : ℝ ↦ g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ))
      (fun t : ℝ ↦
        ((Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * u 0) /
            ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) +
          ((2 / (Real.exp (1 * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden1 : ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hden2 : ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith : -t < t)).ne')
    have hden3 : ((Real.exp (1 * t) + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have he_32 : cexp (-(3 / 2 * (t : ℂ))) = cexp (-((t : ℂ) / 2)) * (cexp (t : ℂ))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have he_neg : cexp (-(t : ℂ)) = (cexp (t : ℂ))⁻¹ := Complex.exp_neg (t : ℂ)
    have he_neg2 : cexp (-(2 * (t : ℂ))) = (cexp (t : ℂ))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, sq, ← Complex.exp_add]; congr 1; ring
    have hcexp_ne : cexp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    simp only [g, one_mul] at hden3 ⊢
    push_cast at hden1 hden2 hden3 ⊢
    rw [he_neg2] at hden1 ⊢
    rw [he_neg] at hden2 ⊢
    rw [he_32]
    generalize cexp (t : ℂ) = E at hden1 hden2 hden3 hcexp_ne ⊢
    have hE2 : E ^ 2 - 1 ≠ 0 := fun h ↦ hden2 (by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h))
    have h1' : 1 - E⁻¹ ^ 2 = (E ^ 2 - 1) / E ^ 2 := by field_simp
    have h2' : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
    rw [h1', h2']
    field_simp
    ring
  have hInt_tail :
      IntegrableOn (fun t : ℝ ↦ ((2 / (Real.exp (1 * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) :=
    ((integrableOn_two_div_exp_mul_add_one one_pos).ofReal (𝕜 := ℂ)).mul_const (u 0)
  have hInt_main : IntegrableOn (fun t : ℝ ↦
      ((Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
    refine (hInt_all.sub hInt_tail).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hsplit_eq ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_eq, integral_add hInt_main hInt_tail,
    integral_mul_const, integral_complex_ofReal, integral_two_div_exp_mul_add_one one_pos] at hmain
  have hlog4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  rw [barnerArchimedeanOdd, hlog4]
  push_cast at hmain ⊢
  linear_combination -hmain

open Classical in
/-- Barner's real-space archimedean functional for a Dirichlet character `χ` of modulus `N`:
`−(log N) u(0) + barnerArchimedean u` when `χ.Even`, and
`−(log N) u(0) + barnerArchimedeanOdd u` when `χ.Odd`. -/
noncomputable def barnerDirichletArchimedean {N : ℕ} (χ : DirichletCharacter ℂ N)
    (u : ℝ → ℂ) : ℂ :=
  -(Real.log (N : ℝ) : ℂ) * u 0 +
    if χ.Even then barnerArchimedean u else barnerArchimedeanOdd u

open Classical in
/-- Real-valued version of `barnerDirichletArchimedean` on `ℝ → ℝ`. -/
noncomputable def barnerDirichletArchimedeanReal {N : ℕ} (χ : DirichletCharacter ℂ N)
    (f : ℝ → ℝ) : ℝ :=
  -Real.log (N : ℝ) * f 0 +
    if χ.Even then barnerArchimedeanReal f else barnerArchimedeanOddReal f

/-- `barnerDirichletArchimedeanReal` embeds as `barnerDirichletArchimedean` on real functions. -/
theorem ofReal_barnerDirichletArchimedeanReal {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℝ → ℝ) :
    (barnerDirichletArchimedeanReal χ f : ℂ) =
      barnerDirichletArchimedean χ (fun x ↦ (f x : ℂ)) := by
  classical
  unfold barnerDirichletArchimedeanReal barnerDirichletArchimedean
  split_ifs
  · simp [ofReal_barnerArchimedeanReal]
  · simp [ofReal_barnerArchimedeanOddReal]

theorem barnerDirichletArchimedean_of_even {N : ℕ} {χ : DirichletCharacter ℂ N} (he : χ.Even)
    (u : ℝ → ℂ) :
    barnerDirichletArchimedean χ u = -(Real.log (N : ℝ) : ℂ) * u 0 + barnerArchimedean u := by
  classical
  simp [barnerDirichletArchimedean, he]

theorem barnerDirichletArchimedean_of_odd {N : ℕ} {χ : DirichletCharacter ℂ N} (ho : χ.Odd)
    (u : ℝ → ℂ) :
    barnerDirichletArchimedean χ u = -(Real.log (N : ℝ) : ℂ) * u 0 + barnerArchimedeanOdd u := by
  classical
  simp [barnerDirichletArchimedean, ho.not_even]

/-- **Dirichlet archimedean match**: for every Dirichlet character `χ` and every `u ∈ C²_c(ℝ, ℂ)`,
`barnerDirichletArchimedean χ u = −dirichletArchSide χ u`. -/
theorem barnerDirichletArchimedean_eq_neg_dirichletArchSide {N : ℕ} (χ : DirichletCharacter ℂ N)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    barnerDirichletArchimedean χ u = -dirichletArchSide χ u := by
  rw [dirichletArchSide_eq_add χ hu hus]
  rcases χ.even_or_odd with he | ho
  · have ha : dirichletParity χ / 2 = 0 := by
      rw [dirichletParity, χ.gammaPoleOffset_of_even he]; norm_num
    rw [barnerDirichletArchimedean_of_even he, ha, barnerArchimedean_eq_neg_gammaArchSide hu hus]
    push_cast
    ring
  · have ha : dirichletParity χ / 2 = 1 / 2 := by
      rw [dirichletParity, χ.gammaPoleOffset_of_odd ho]; norm_num
    rw [barnerDirichletArchimedean_of_odd ho, ha, barnerArchimedeanOdd_eq_neg_gammaArchSide hu hus]
    push_cast
    ring

/-! ### Part 2: Complex place (`Γ_ℂ(s)`) and Dedekind archimedean term -/

/-- Barner's real-space archimedean functional for a complex place (`Γ_ℂ(s)`, `λ = 1, μ = 0`):
`2(log(8π) + γ) u(0) + ∫_0^∞ (u(t) + u(−t) − 2 u(0)) / (e^{t/2} − e^{−t/2}) dt`. -/
noncomputable def barnerArchimedeanComplex (u : ℝ → ℂ) : ℂ :=
  ((2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) : ℝ) : ℂ) * u 0 +
    ∫ t in Ioi (0 : ℝ),
      (u t + u (-t) - 2 * u 0) /
        ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ)

/-- Real-valued version of `barnerArchimedeanComplex` on `ℝ → ℝ`. -/
noncomputable def barnerArchimedeanComplexReal (f : ℝ → ℝ) : ℝ :=
  2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) * f 0 +
    ∫ t in Ioi (0 : ℝ),
      (f t + f (-t) - 2 * f 0) / (Real.exp (t / 2) - Real.exp (-(t / 2)))

/-- `barnerArchimedeanComplexReal` embeds as `barnerArchimedeanComplex` on real functions. -/
theorem ofReal_barnerArchimedeanComplexReal (f : ℝ → ℝ) :
    (barnerArchimedeanComplexReal f : ℂ) = barnerArchimedeanComplex (fun x ↦ (f x : ℂ)) := by
  unfold barnerArchimedeanComplex barnerArchimedeanComplexReal
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_ofNat]

/-- Integrability of the complex-place Barner integrand on `(0, ∞)` for `u ∈ C¹_c(ℝ, ℂ)`. -/
theorem integrableOn_barnerArchimedeanComplex {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (hus : HasCompactSupport u) :
    IntegrableOn (fun t : ℝ ↦
      (u t + u (-t) - 2 * u 0) /
        ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ)) (Ioi 0) := by
  set g : ℝ → ℂ := fun t ↦
    (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * (Real.exp (-t) : ℂ) * u 0
  have hg_c1 : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(t / 2)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)
    exact (h1.mul (hu.add (hu.comp contDiff_neg))).sub
      ((contDiff_const.mul h2).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [g]; ring
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hus
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  set C₂ : ℝ := 2 * B + 2 * ‖u 0‖
  have hC₂ : 0 ≤ C₂ := by positivity
  have hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2)) := by
    intro t ht
    have hexp : Real.exp (-t) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith)
    calc ‖g t‖ ≤ ‖(Real.exp (-(t / 2)) : ℂ) * (u t + u (-t))‖ +
            ‖2 * (Real.exp (-t) : ℂ) * u 0‖ := norm_sub_le _ _
      _ = Real.exp (-(t / 2)) * ‖u t + u (-t)‖ + 2 * Real.exp (-t) * ‖u 0‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_ofNat]
      _ ≤ Real.exp (-(t / 2)) * (‖u t‖ + ‖u (-t)‖) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp (-(t / 2)) * (B + B) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          · exact hB t
          · exact hB (-t)
      _ = C₂ * Real.exp (-(t / 2)) := by ring
  have hInt_all :=
    (tendsto_sum_integral_exp_mul_eq_integral_div one_pos hg_c1 hg0 hC₂ hg_large).2
  have hsplit_eq : EqOn
      (fun t : ℝ ↦ g t / ((1 - Real.exp (-(1 * t)) : ℝ) : ℂ))
      (fun t : ℝ ↦
        (u t + u (-t) - 2 * u 0) / ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ) +
          ((2 / (Real.exp ((1 / 2) * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden1 : ((1 - Real.exp (-(1 * t)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hden2 : ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith : -(t / 2) < t / 2)).ne')
    have hden3 : ((Real.exp ((1 / 2) * t) + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hhalf : (1 / 2 : ℝ) * t = t / 2 := by ring
    have he_neg_half : cexp (-((t : ℂ) / 2)) = (cexp ((t : ℂ) / 2))⁻¹ :=
      Complex.exp_neg ((t : ℂ) / 2)
    have he_neg : cexp (-(t : ℂ)) = (cexp ((t : ℂ) / 2))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, sq, ← Complex.exp_add]; congr 1; ring
    have hcexp_ne : cexp ((t : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    simp only [g, one_mul, hhalf] at hden1 hden3 ⊢
    push_cast at hden1 hden2 hden3 ⊢
    rw [he_neg] at hden1 ⊢
    rw [he_neg_half] at hden2 ⊢
    generalize cexp ((t : ℂ) / 2) = E at hden1 hden2 hden3 hcexp_ne ⊢
    have hE2 : E ^ 2 - 1 ≠ 0 := fun h ↦ hden2 (by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h))
    have h1' : 1 - E⁻¹ ^ 2 = (E ^ 2 - 1) / E ^ 2 := by field_simp
    have h2' : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
    rw [h1', h2']
    field_simp
    ring
  have hInt_tail :
      IntegrableOn (fun t : ℝ ↦ ((2 / (Real.exp ((1 / 2) * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) :=
    ((integrableOn_two_div_exp_mul_add_one (by norm_num : (0 : ℝ) < 1 / 2)).ofReal
      (𝕜 := ℂ)).mul_const (u 0)
  refine (hInt_all.sub hInt_tail).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, hsplit_eq ht]
  ring

/-- Integrability of the real complex-place Barner integrand on `(0, ∞)` for `f ∈ C¹_c(ℝ, ℝ)`. -/
theorem integrableOn_barnerArchimedeanComplexReal {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    IntegrableOn (fun t : ℝ ↦
      (f t + f (-t) - 2 * f 0) / (Real.exp (t / 2) - Real.exp (-(t / 2)))) (Ioi 0) := by
  have hC := integrableOn_barnerArchimedeanComplex (Complex.ofRealCLM.contDiff.comp hf)
    (hfs.comp_left Complex.ofReal_zero)
  refine (Complex.reCLM.integrable_comp hC).congr (ae_of_all _ fun t ↦ ?_)
  have h : (((f t + f (-t) - 2 * f 0) / (Real.exp (t / 2) - Real.exp (-(t / 2))) : ℝ) : ℂ) =
      ((Complex.ofRealCLM ∘ f) t + (Complex.ofRealCLM ∘ f) (-t) -
        2 * (Complex.ofRealCLM ∘ f) 0) / ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ) := by
    simp [Complex.ofRealCLM_apply]
  dsimp only
  rw [← h, Complex.reCLM_apply, Complex.ofReal_re]

/-- **Complex place (`λ = 1, μ = 0`)**: for every `u ∈ C²_c(ℝ, ℂ)`, `barnerArchimedeanComplex u`
equals `2 log(2π) u(0) − (1/2π) ∫ û(1/2 + ir) K_{1, 0}(r) dr`. -/
theorem barnerArchimedeanComplex_eq_neg_gammaArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    barnerArchimedeanComplex u =
      ((2 * Real.log (2 * Real.pi) : ℝ) : ℂ) * u 0 -
        1 / (2 * (Real.pi : ℂ)) *
          ∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r := by
  set g : ℝ → ℂ := fun t ↦
    (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * (Real.exp (-t) : ℂ) * u 0
  have hg_c1 : ContDiff ℝ 1 g := by
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(t / 2)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)
    exact (h1.mul (hu1.add (hu1.comp contDiff_neg))).sub
      ((contDiff_const.mul h2).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [g]; ring
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hus
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  set C₂ : ℝ := 2 * B + 2 * ‖u 0‖
  have hC₂ : 0 ≤ C₂ := by positivity
  have hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2)) := by
    intro t ht
    have hexp : Real.exp (-t) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith)
    calc ‖g t‖ ≤ ‖(Real.exp (-(t / 2)) : ℂ) * (u t + u (-t))‖ +
            ‖2 * (Real.exp (-t) : ℂ) * u 0‖ := norm_sub_le _ _
      _ = Real.exp (-(t / 2)) * ‖u t + u (-t)‖ + 2 * Real.exp (-t) * ‖u 0‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_ofNat]
      _ ≤ Real.exp (-(t / 2)) * (‖u t‖ + ‖u (-t)‖) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp (-(t / 2)) * (B + B) + 2 * Real.exp (-(t / 2)) * ‖u 0‖ := by
          gcongr
          · exact hB t
          · exact hB (-t)
      _ = C₂ * Real.exp (-(t / 2)) := by ring
  obtain ⟨hS_lim2, hInt_all⟩ :=
    tendsto_sum_integral_exp_mul_eq_integral_div one_pos hg_c1 hg0 hC₂ hg_large
  have hterm_eq : ∀ n : ℕ,
      -(2 * u 0 / ((n : ℂ) + 1) -
          ∫ t in Ioi (0 : ℝ), (Real.exp (-(((n : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(1 * (n : ℝ) * t)) : ℂ) * g t := by
    intro n
    have h1 : IntegrableOn (fun t : ℝ ↦
        (Real.exp (-(((n : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) (Ioi 0) :=
      integrableOn_exp_mul_Ioi_of_bounded (C := 2 * B)
        (hu.continuous.add (hu.continuous.comp continuous_neg))
        (fun x ↦ (norm_add_le _ _).trans (by
          change ‖u x‖ + ‖u (-x)‖ ≤ 2 * B
          linarith [hB x, hB (-x)])) (by positivity)
    have h2 : IntegrableOn (fun t : ℝ ↦
        (Real.exp (-(((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi_of_bounded continuous_const (fun _ ↦ le_rfl) (by positivity)
    have hpt : ∀ t : ℝ, (Real.exp (-(1 * (n : ℝ) * t)) : ℂ) * g t =
        (Real.exp (-(((n : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t)) -
          (Real.exp (-(((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0) := by
      intro t
      simp only [g, mul_sub]
      congr 1
      · rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3; ring
      · have : (Real.exp (-(1 * (n : ℝ) * t)) : ℂ) * (2 * (Real.exp (-t) : ℂ) * u 0) =
            ((Real.exp (-(1 * (n : ℝ) * t)) * Real.exp (-t) : ℝ) : ℂ) * (2 * u 0) := by
          push_cast; ring
        rw [this, ← Real.exp_add]
        congr 3; ring
    have hu0 : ∫ t in Ioi (0 : ℝ), (Real.exp (-(((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0) =
        2 * u 0 / ((n : ℂ) + 1) := by
      rw [integral_mul_const, integral_complex_ofReal]
      have hint_exp : ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) = 1 / ((n : ℝ) + 1) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0]
        have hnR : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [mul_zero, Real.exp_zero]
        field_simp
      have heq_f : (fun t : ℝ ↦ Real.exp (-(((n : ℝ) + 1) * t))) =
          fun t : ℝ ↦ Real.exp (-((n : ℝ) + 1) * t) := by ext t; congr 1; ring
      rw [heq_f, hint_exp]
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast
      field_simp
    simp_rw [hpt]
    rw [integral_sub h1 h2, hu0]
    ring
  have hS_lim1 : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, ∫ t in Ioi (0 : ℝ), (Real.exp (-(1 * (n : ℝ) * t)) : ℂ) * g t)
      atTop (𝓝 (-(1 / (2 * (Real.pi : ℂ)) *
        (∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r) +
        2 * Real.eulerMascheroniConstant * u 0))) := by
    have h := (hasSum_gammaArchSide_one hu hus).neg.tendsto_sum_nat
    refine h.congr fun N ↦ ?_
    simp_rw [Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, hterm_eq]
  have hmain := tendsto_nhds_unique hS_lim1 hS_lim2
  have hsplit_eq : EqOn
      (fun t : ℝ ↦ g t / ((1 - Real.exp (-(1 * t)) : ℝ) : ℂ))
      (fun t : ℝ ↦
        (u t + u (-t) - 2 * u 0) / ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ) +
          ((2 / (Real.exp ((1 / 2) * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden1 : ((1 - Real.exp (-(1 * t)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have hden2 : ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith : -(t / 2) < t / 2)).ne')
    have hden3 : ((Real.exp ((1 / 2) * t) + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hhalf : (1 / 2 : ℝ) * t = t / 2 := by ring
    have he_neg_half : cexp (-((t : ℂ) / 2)) = (cexp ((t : ℂ) / 2))⁻¹ :=
      Complex.exp_neg ((t : ℂ) / 2)
    have he_neg : cexp (-(t : ℂ)) = (cexp ((t : ℂ) / 2))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, sq, ← Complex.exp_add]; congr 1; ring
    have hcexp_ne : cexp ((t : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    simp only [g, one_mul, hhalf] at hden1 hden3 ⊢
    push_cast at hden1 hden2 hden3 ⊢
    rw [he_neg] at hden1 ⊢
    rw [he_neg_half] at hden2 ⊢
    generalize cexp ((t : ℂ) / 2) = E at hden1 hden2 hden3 hcexp_ne ⊢
    have hE2 : E ^ 2 - 1 ≠ 0 := fun h ↦ hden2 (by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h))
    have h1' : 1 - E⁻¹ ^ 2 = (E ^ 2 - 1) / E ^ 2 := by field_simp
    have h2' : E - E⁻¹ = (E ^ 2 - 1) / E := by field_simp
    rw [h1', h2']
    field_simp
    ring
  have hInt_tail :
      IntegrableOn (fun t : ℝ ↦ ((2 / (Real.exp ((1 / 2) * t) + 1) : ℝ) : ℂ) * u 0) (Ioi 0) :=
    ((integrableOn_two_div_exp_mul_add_one (by norm_num : (0 : ℝ) < 1 / 2)).ofReal
      (𝕜 := ℂ)).mul_const (u 0)
  have hInt_main : IntegrableOn (fun t : ℝ ↦
      (u t + u (-t) - 2 * u 0) /
        ((Real.exp (t / 2) - Real.exp (-(t / 2)) : ℝ) : ℂ)) (Ioi 0) := by
    refine (hInt_all.sub hInt_tail).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hsplit_eq ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_eq, integral_add hInt_main hInt_tail,
    integral_mul_const, integral_complex_ofReal,
    integral_two_div_exp_mul_add_one (by norm_num : (0 : ℝ) < 1 / 2)] at hmain
  have hlog8 : 2 * Real.log (8 * Real.pi) = 4 * Real.log 2 + 2 * Real.log (2 * Real.pi) := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_mul two_ne_zero Real.pi_ne_zero,
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
    ring
  rw [barnerArchimedeanComplex]
  push_cast at hmain ⊢
  have hlog8C : (2 * Real.log (8 * Real.pi) : ℂ) =
      4 * Real.log 2 + 2 * Real.log (2 * Real.pi) := by exact_mod_cast hlog8
  linear_combination -hmain + u 0 * hlog8C

/-- Barner's real-space archimedean functional for the Dedekind zeta function `ζ_K`:
`−(log |d_K|) u(0) + r₁ barnerArchimedean u + r₂ barnerArchimedeanComplex u`. -/
noncomputable def barnerDedekindArchimedean (K : Type*) [Field K] [NumberField K]
    (u : ℝ → ℂ) : ℂ :=
  -((Real.log |(discr K : ℝ)| : ℝ) : ℂ) * u 0 +
    (nrRealPlaces K : ℂ) * barnerArchimedean u +
    (nrComplexPlaces K : ℂ) * barnerArchimedeanComplex u

/-- Real-valued version of `barnerDedekindArchimedean` on `ℝ → ℝ`. -/
noncomputable def barnerDedekindArchimedeanReal (K : Type*) [Field K] [NumberField K]
    (f : ℝ → ℝ) : ℝ :=
  -Real.log |(discr K : ℝ)| * f 0 +
    (nrRealPlaces K : ℝ) * barnerArchimedeanReal f +
    (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal f

/-- `barnerDedekindArchimedeanReal` embeds as `barnerDedekindArchimedean` on real functions. -/
theorem ofReal_barnerDedekindArchimedeanReal (K : Type*) [Field K] [NumberField K] (f : ℝ → ℝ) :
    (barnerDedekindArchimedeanReal K f : ℂ) = barnerDedekindArchimedean K (fun x ↦ (f x : ℂ)) := by
  unfold barnerDedekindArchimedeanReal barnerDedekindArchimedean
  simp [ofReal_barnerArchimedeanReal, ofReal_barnerArchimedeanComplexReal]

/-- **Dedekind archimedean match**: for every number field `K` and every `u ∈ C²_c(ℝ, ℂ)`,
`barnerDedekindArchimedean K u = −dedekindArchSide K u`. -/
theorem barnerDedekindArchimedean_eq_neg_dedekindArchSide (K : Type*) [Field K] [NumberField K]
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    barnerDedekindArchimedean K u = -dedekindArchSide K u := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := integrable_critFourier hu hus
  have hgR := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    hu hus
  have hgC := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1) le_rfl
    hu hus
  have hsplit : dedekindArchSide K u =
      ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
        2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) * u 0 +
      (nrRealPlaces K : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) 0 r) +
      (nrComplexPlaces K : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r) := by
    have hfun : (fun r ↦ critFourier u r * dedekindArchKernel K r) = fun r ↦
        ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
          2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) * critFourier u r +
        ((nrRealPlaces K : ℂ) * (critFourier u r * gammaArchKernel (1 / 2) 0 r) +
          (nrComplexPlaces K : ℂ) * (critFourier u r * gammaArchKernel 1 0 r)) := by
      ext r
      rw [dedekindArchKernel]
      ring
    rw [dedekindArchSide, hfun, integral_add, integral_add, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_critFourier hu hus]
    · field_simp
      ring
    all_goals first
      | exact hg.const_mul _
      | exact hgR.const_mul _
      | exact hgC.const_mul _
      | exact (hgR.const_mul _).add (hgC.const_mul _)
  rw [barnerDedekindArchimedean, hsplit, barnerArchimedean_eq_neg_gammaArchSide hu hus,
    barnerArchimedeanComplex_eq_neg_gammaArchSide hu hus]
  push_cast
  ring

/-! ### Part 3: Real-space Barner non-archimedean prime-power sums -/

/-- The non-archimedean local Barner functional for a Dirichlet character `χ` at a prime `p`:
`Σ_{k ≥ 1} (log p) p^{−k/2} (χ(p)^k u(k log p) + conj(χ(p)^k) u(−k log p))`. -/
noncomputable def barnerDirichletNonArchimedean {N : ℕ} (χ : DirichletCharacter ℂ N)
    (p : Nat.Primes) (u : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (Real.log (p : ℝ) : ℂ) / ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
    (χ (p : ℕ) ^ (k + 1) * u (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      conj (χ (p : ℕ) ^ (k + 1)) * u (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))

/-- **Dirichlet non-archimedean match**: for compactly supported `u`, the prime-power sum
`Σ_p barnerDirichletNonArchimedean χ p u` equals `primeSide (χ · Λ) (conj (χ · Λ)) u`. -/
theorem tsum_barnerDirichletNonArchimedean_eq_primeSide {N : ℕ} (χ : DirichletCharacter ℂ N)
    {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∑' p : Nat.Primes, barnerDirichletNonArchimedean χ p u =
      primeSide (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
        (fun m ↦ conj (χ m * (ArithmeticFunction.vonMangoldt m : ℂ))) u := by
  let f : ℕ → ℂ := fun m ↦
    (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) *
      (χ m * u (Real.log m) + conj (χ m) * u (-Real.log m))
  let φ : Nat.Primes × ℕ → ℕ := fun pk ↦ (pk.1 : ℕ) ^ (pk.2 + 1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ heq
    dsimp only [φ] at heq
    have hdvd : (p₁ : ℕ) ∣ (p₂ : ℕ) ^ (k₂ + 1) := by
      rw [← heq]
      exact dvd_pow_self (p₁ : ℕ) (Nat.succ_ne_zero k₁)
    have hp_eq : p₁ = p₂ := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p₁.2 p₂.2).mp
      (p₁.2.dvd_of_dvd_pow hdvd))
    subst hp_eq
    have hk_eq : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective p₁.2.two_le heq
    exact Prod.ext rfl (Nat.succ.inj hk_eq)
  have hsupp : Function.support f ⊆ Set.range φ := by
    intro m hm
    rw [Function.mem_support] at hm
    have hΛ : ArithmeticFunction.vonMangoldt m ≠ 0 := fun h ↦ by simp [f, h] at hm
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    exact ⟨⟨⟨p, hp⟩, k - 1⟩, by simp [φ, Nat.sub_add_cancel hk]⟩
  have hprime_eq : primeSide (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
      (fun m ↦ conj (χ m * (ArithmeticFunction.vonMangoldt m : ℂ))) u = ∑' m : ℕ, f m := by
    unfold primeSide
    refine tsum_congr fun m ↦ ?_
    simp only [f, map_mul, Complex.conj_ofReal]
    ring
  have hf_fin : (Function.support f).Finite := by
    obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
    refine (Set.finite_lt_nat (⌈Real.exp R⌉₊ + 1)).subset fun m hm ↦ ?_
    by_contra hge
    have hle : ⌈Real.exp R⌉₊ + 1 ≤ m := not_lt.mp hge
    have hm' : Real.exp R < m :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hle)
    have hlog : R < Real.log m := (Real.lt_log_iff_exp_lt ((Real.exp_pos R).trans hm')).mpr hm'
    have h1 : u (Real.log m) = 0 := hR _ (hlog.trans_le (le_abs_self _))
    have h2 : u (-Real.log m) = 0 := hR _ (by rw [abs_neg]; exact hlog.trans_le (le_abs_self _))
    exact hm (by simp [f, h1, h2])
  have hcomp_fin : (Function.support fun pk : Nat.Primes × ℕ ↦ f (φ pk)).Finite :=
    (hf_fin.preimage hφ_inj.injOn).subset fun x hx ↦ hx
  have hcomp_sum : Summable fun pk : Nat.Primes × ℕ ↦ f (φ pk) :=
    summable_of_ne_finset_zero (s := hcomp_fin.toFinset) fun x hx ↦ by
      by_contra hne
      exact hx (hcomp_fin.mem_toFinset.mpr hne)
  have hrow_sum : ∀ p : Nat.Primes, Summable fun k : ℕ ↦ f (φ (p, k)) := fun p ↦
    hcomp_sum.comp_injective fun k₁ k₂ h ↦ (Prod.mk.inj h).2
  have hval : ∀ (p : Nat.Primes) (k : ℕ),
      f (φ (p, k)) = (Real.log (p : ℝ) : ℂ) / ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
        (χ (p : ℕ) ^ (k + 1) * u (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
          conj (χ (p : ℕ) ^ (k + 1)) * u (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) := by
    intro p k
    have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hΛ : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime p.2]
    have hlog : Real.log (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hpow : ((((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (1 / 2 : ℂ)) =
        ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) := by
      have h1 : ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          ((((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ ((p : ℕ) ^ (k + 1) : ℕ))
          (1 / 2)).symm
      have h2 : (((p : ℕ) : ℝ) : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) =
          (((((p : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow hp0.le (((k + 1 : ℕ) : ℝ) / 2)).symm
      rw [show ((((p : ℕ) ^ (k + 1) : ℕ) : ℂ)) = ((((p : ℕ) ^ (k + 1) : ℕ) : ℝ) : ℂ) by norm_cast,
        h1, show ((p : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by norm_cast, h2]
      congr 1
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1
      ring
    have hχpow : χ (((p : ℕ) ^ (k + 1) : ℕ) : ZMod N) = χ (p : ℕ) ^ (k + 1) := by
      rw [Nat.cast_pow, map_pow]
    simp only [f, φ, hΛ, hlog, hpow, hχpow]
  rw [hprime_eq, ← hφ_inj.tsum_eq hsupp, hcomp_sum.tsum_prod' hrow_sum]
  refine tsum_congr fun p ↦ ?_
  unfold barnerDirichletNonArchimedean
  exact tsum_congr fun k ↦ (hval p k).symm

/-- The non-archimedean local Barner functional for a number field `K` at a nonzero prime ideal `P`:
`Σ_{k ≥ 1} (log N(P)) N(P)^{−k/2} (u(k log N(P)) + u(−k log N(P)))`. -/
noncomputable def barnerDedekindNonArchimedean (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (u : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (Real.log (Ideal.absNorm P.asIdeal : ℝ) : ℂ) /
      ((Ideal.absNorm P.asIdeal : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
    (u (((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)) +
      u (-(((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ))))

/-- Real-valued version of `barnerDedekindNonArchimedean` on `ℝ → ℝ`. -/
noncomputable def barnerDedekindNonArchimedeanReal (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (f : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (Ideal.absNorm P.asIdeal : ℝ) /
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
    (f (((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)) +
      f (-(((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ))))

/-- `barnerDedekindNonArchimedeanReal` embeds as `barnerDedekindNonArchimedean` on real
functions. -/
theorem ofReal_barnerDedekindNonArchimedeanReal (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (f : ℝ → ℝ) :
    (barnerDedekindNonArchimedeanReal K P f : ℂ) =
      barnerDedekindNonArchimedean K P (fun x ↦ (f x : ℂ)) := by
  unfold barnerDedekindNonArchimedeanReal barnerDedekindNonArchimedean
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  have hN0 : (0 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℕ) := Nat.cast_nonneg _
  have hcpow : ((Ideal.absNorm P.asIdeal : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow hN0 (((k + 1 : ℕ) : ℝ) / 2)).symm
  rw [hcpow]
  push_cast
  rfl

/-- Each prime ideal contributes a nonnegative real number when `f ≥ 0`. -/
theorem barnerDedekindNonArchimedeanReal_nonneg (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ barnerDedekindNonArchimedeanReal K P f := by
  unfold barnerDedekindNonArchimedeanReal
  refine tsum_nonneg fun k ↦ ?_
  have hN1 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
    exact_mod_cast P.one_lt_absNorm
  have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) := (Real.log_pos hN1).le
  have hpow : 0 ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by positivity
  exact mul_nonneg (div_nonneg hlog hpow) (add_nonneg (hf _) (hf _))

/-- The total non-archimedean prime-power sum over all prime ideals of `K` is nonnegative
whenever `f ≥ 0`. -/
theorem tsum_barnerDedekindNonArchimedeanReal_nonneg (K : Type*) [Field K] [NumberField K]
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∑' P : HeightOneSpectrum (𝓞 K), barnerDedekindNonArchimedeanReal K P f :=
  tsum_nonneg fun P ↦ barnerDedekindNonArchimedeanReal_nonneg K P hf

/-- For compactly supported `u`, only finitely many prime ideals `P` have
`barnerDedekindNonArchimedean K P u ≠ 0`, so the sum over `P` is summable. -/
theorem summable_barnerDedekindNonArchimedean (K : Type*) [Field K] [NumberField K]
    {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦ barnerDedekindNonArchimedean K P u := by
  obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
  set M : ℕ := ⌈Real.exp R⌉₊ + 1
  have hfin_ideals : ({I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) < M}).Finite := by
    have hsub : {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) < M} =
        ⋃ m ∈ Finset.range M, (Ideal.absNormFiber (𝓞 K) m : Set (Ideal (𝓞 K))⁰) := by
      ext I
      simp [Ideal.mem_absNormFiber]
    rw [hsub]
    exact (Finset.range M).finite_toSet.biUnion fun m _ ↦ (Ideal.absNormFiber (𝓞 K) m).finite_toSet
  let ι : HeightOneSpectrum (𝓞 K) → (Ideal (𝓞 K))⁰ := fun P ↦
    ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have hι_inj : Function.Injective ι := fun P₁ P₂ h ↦
    HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hfin_P : (Function.support fun P : HeightOneSpectrum (𝓞 K) ↦
      barnerDedekindNonArchimedean K P u).Finite := by
    refine (hfin_ideals.preimage hι_inj.injOn).subset fun P hP ↦ ?_
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    by_contra hge
    have hle : M ≤ Ideal.absNorm P.asIdeal := not_lt.mp hge
    have hzero : barnerDedekindNonArchimedean K P u = 0 := by
      unfold barnerDedekindNonArchimedean
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      have hN' : Real.exp R < (Ideal.absNorm P.asIdeal : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hle)
      have hlog : R < Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        (Real.lt_log_iff_exp_lt ((Real.exp_pos R).trans hN')).mpr hN'
      have hlog_pos : 0 < Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        Real.log_pos (by exact_mod_cast P.one_lt_absNorm)
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hklog : R < ((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        hlog.trans_le (le_mul_of_one_le_left hlog_pos.le hk1)
      have h1 : u (((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)) = 0 :=
        hR _ (hklog.trans_le (le_abs_self _))
      have h2 : u (-(((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ))) = 0 :=
        hR _ (by rw [abs_neg]; exact hklog.trans_le (le_abs_self _))
      rw [h1, h2, add_zero, mul_zero]
    exact hP hzero
  exact summable_of_ne_finset_zero (s := hfin_P.toFinset) fun P hP ↦ by
    by_contra hne
    exact hP (hfin_P.mem_toFinset.mpr hne)

/-- Real-valued summability of `barnerDedekindNonArchimedeanReal` for compactly supported `f`. -/
theorem summable_barnerDedekindNonArchimedeanReal (K : Type*) [Field K] [NumberField K]
    {f : ℝ → ℝ} (hfs : HasCompactSupport f) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦ barnerDedekindNonArchimedeanReal K P f := by
  have hC : Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      (barnerDedekindNonArchimedeanReal K P f : ℂ) :=
    (summable_barnerDedekindNonArchimedean K (hfs.comp_left Complex.ofReal_zero)).congr fun P ↦
      (ofReal_barnerDedekindNonArchimedeanReal K P f).symm
  exact Complex.summable_ofReal.mp hC

/-- **Dedekind non-archimedean match**: for compactly supported `u`, the prime-ideal power sum
`Σ_P barnerDedekindNonArchimedean K P u` equals `primeSide Λ_K (conj Λ_K) u`. -/
theorem tsum_barnerDedekindNonArchimedean_eq_primeSide (K : Type*) [Field K] [NumberField K]
    {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∑' P : HeightOneSpectrum (𝓞 K), barnerDedekindNonArchimedean K P u =
      primeSide (normCoeff K IdealArithmeticFunction.vonMangoldt)
        (fun m ↦ conj (normCoeff K IdealArithmeticFunction.vonMangoldt m)) u := by
  let F : (Ideal (𝓞 K))⁰ → ℂ := fun I ↦
    IdealArithmeticFunction.vonMangoldt I /
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 / 2 : ℂ) *
      (u (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) +
        u (-Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)))
  obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
  set M : ℕ := ⌈Real.exp R⌉₊ + 1
  have hF_fin : (Function.support F).Finite := by
    have hfin_lt : ({I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) < M}).Finite := by
      have hsub : {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) < M} =
          ⋃ m ∈ Finset.range M, (Ideal.absNormFiber (𝓞 K) m : Set (Ideal (𝓞 K))⁰) := by
        ext I
        simp [Ideal.mem_absNormFiber]
      rw [hsub]
      exact (Finset.range M).finite_toSet.biUnion fun m _ ↦
        (Ideal.absNormFiber (𝓞 K) m).finite_toSet
    refine hfin_lt.subset fun I hI ↦ ?_
    rw [Set.mem_ofPred_eq]
    by_contra hge
    have hle : M ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := not_lt.mp hge
    have hm' : Real.exp R < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hle)
    have hlog : R < Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos R).trans hm')).mpr hm'
    have h1 : u (Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) = 0 :=
      hR _ (hlog.trans_le (le_abs_self _))
    have h2 : u (-Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)) = 0 :=
      hR _ (by rw [abs_neg]; exact hlog.trans_le (le_abs_self _))
    exact hI (by simp [F, h1, h2])
  have hF_sum : Summable F :=
    summable_of_ne_finset_zero (s := hF_fin.toFinset) fun I hI ↦ by
      by_contra hne
      exact hI (hF_fin.mem_toFinset.mpr hne)
  -- Step 1: regroup `∑' I, F I` by absolute norm into `primeSide`
  have hregroup : ∑' I : (Ideal (𝓞 K))⁰, F I =
      primeSide (normCoeff K IdealArithmeticFunction.vonMangoldt)
        (fun m ↦ conj (normCoeff K IdealArithmeticFunction.vonMangoldt m)) u := by
    have hfib := (hF_sum.hasSum.tsum_fiberwise
      fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))).tsum_eq
    rw [← hfib]
    unfold primeSide
    refine tsum_congr fun m ↦ ?_
    dsimp only
    rw [conj_normCoeff_vonMangoldt K m, normCoeff_eq_sum_absNormFiber]
    have hfiber : (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {m} =
        (Ideal.absNormFiber (𝓞 K) m : Set (Ideal (𝓞 K))⁰) := by
      ext I
      simp [Ideal.mem_absNormFiber]
    rw [hfiber, Finset.tsum_subtype' (Ideal.absNormFiber (𝓞 K) m) F]
    have hsum_eq : ∑ I ∈ Ideal.absNormFiber (𝓞 K) m, F I =
        ∑ I ∈ Ideal.absNormFiber (𝓞 K) m,
          IdealArithmeticFunction.vonMangoldt I / (m : ℂ) ^ (1 / 2 : ℂ) *
            (u (Real.log m) + u (-Real.log m)) := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hmI : Ideal.absNorm (I : Ideal (𝓞 K)) = m := Ideal.mem_absNormFiber.mp hI
      simp only [F, hmI]
    rw [hsum_eq, ← Finset.sum_mul, ← Finset.sum_div]
    ring
  -- Step 2: parametrize the prime-power support of `F` by `HeightOneSpectrum (𝓞 K) × ℕ`
  let φ : HeightOneSpectrum (𝓞 K) × ℕ → (Ideal (𝓞 K))⁰ := fun Pk ↦
    ⟨Pk.1.asIdeal ^ (Pk.2 + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ Pk.1.ne_bot)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨P₁, k₁⟩ ⟨P₂, k₂⟩ heq
    have hideal : P₁.asIdeal ^ (k₁ + 1) = P₂.asIdeal ^ (k₂ + 1) := congrArg Subtype.val heq
    have hP_as : P₁.asIdeal = P₂.asIdeal :=
      eq_of_prime_pow_eq P₁.prime P₂.prime (Nat.succ_pos k₁) hideal
    have hP_eq : P₁ = P₂ := HeightOneSpectrum.ext hP_as
    subst hP_eq
    have hnorm : Ideal.absNorm P₁.asIdeal ^ (k₁ + 1) = Ideal.absNorm P₁.asIdeal ^ (k₂ + 1) := by
      have := congrArg Ideal.absNorm hideal
      simpa only [map_pow] using this
    have hk_eq : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective P₁.one_lt_absNorm hnorm
    exact Prod.ext rfl (Nat.succ.inj hk_eq)
  have hsupp : Function.support F ⊆ Set.range φ := by
    intro I hI
    rw [Function.mem_support] at hI
    have hΛ : (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I ≠ 0 :=
      fun h ↦ by simp [F, h] at hI
    obtain ⟨P₀, n, hP₀, hn, hpow⟩ := IdealArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    let P : HeightOneSpectrum (𝓞 K) := ⟨P₀, Ideal.isPrime_of_prime hP₀, hP₀.ne_zero⟩
    refine ⟨(P, n - 1), Subtype.ext ?_⟩
    simp only [φ, P, Nat.sub_add_cancel hn, hpow]
  have hcomp_fin : (Function.support fun Pk : HeightOneSpectrum (𝓞 K) × ℕ ↦ F (φ Pk)).Finite :=
    (hF_fin.preimage hφ_inj.injOn).subset fun x hx ↦ hx
  have hcomp_sum : Summable fun Pk : HeightOneSpectrum (𝓞 K) × ℕ ↦ F (φ Pk) :=
    summable_of_ne_finset_zero (s := hcomp_fin.toFinset) fun x hx ↦ by
      by_contra hne
      exact hx (hcomp_fin.mem_toFinset.mpr hne)
  have hrow_sum : ∀ P : HeightOneSpectrum (𝓞 K), Summable fun k : ℕ ↦ F (φ (P, k)) := fun P ↦
    hcomp_sum.comp_injective fun k₁ k₂ h ↦ (Prod.mk.inj h).2
  have hval : ∀ (P : HeightOneSpectrum (𝓞 K)) (k : ℕ),
      F (φ (P, k)) =
        (Real.log (Ideal.absNorm P.asIdeal : ℝ) : ℂ) /
          ((Ideal.absNorm P.asIdeal : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
          (u (((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)) +
            u (-(((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ)))) := by
    intro P k
    have hN0 : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℕ) := by
      exact_mod_cast Nat.zero_lt_one.trans P.one_lt_absNorm
    have hΛ : (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) (φ (P, k)) =
        (Real.log (Ideal.absNorm P.asIdeal : ℝ) : ℂ) :=
      IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow P.prime (Nat.succ_pos k) rfl
    have habs : Ideal.absNorm ((φ (P, k) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
        Ideal.absNorm P.asIdeal ^ (k + 1) := by
      simp [φ, map_pow]
    have hlog : Real.log ((Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hpow : (((Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ) : ℂ) ^ (1 / 2 : ℂ)) =
        ((Ideal.absNorm P.asIdeal : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) := by
      have h1 : (((Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          ((((((Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) : ℝ) : ℂ)) := by
        simpa using (Complex.ofReal_cpow
          (by positivity : (0 : ℝ) ≤ (Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ)) (1 / 2)).symm
      have h2 : (((Ideal.absNorm P.asIdeal : ℕ) : ℝ) : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) =
          (((((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow hN0.le (((k + 1 : ℕ) : ℝ) / 2)).symm
      rw [show (((Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ) : ℂ)) =
            (((Ideal.absNorm P.asIdeal ^ (k + 1) : ℕ) : ℝ) : ℂ) by norm_cast,
        h1, show ((Ideal.absNorm P.asIdeal : ℂ)) =
            (((Ideal.absNorm P.asIdeal : ℕ) : ℝ) : ℂ) by norm_cast, h2]
      congr 1
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    simp only [F, hΛ, habs, hlog, hpow]
  rw [← hregroup, ← hφ_inj.tsum_eq hsupp, hcomp_sum.tsum_prod' hrow_sum]
  refine tsum_congr fun P ↦ ?_
  unfold barnerDedekindNonArchimedean
  exact tsum_congr fun k ↦ (hval P k).symm

/-! ### Part 4: Unconditional Barner–Weil explicit formulas and positivity equivalences -/

/-- **Unconditional real-space Barner–Weil explicit formula for `ζ`**, for `u ∈ C²_c(ℝ, ℂ)`. -/
theorem zeta_barnerExplicitFormula {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide zetaEntireCompletion u =
      zetaPoleSide u - barnerArchimedean u - ∑' p : Nat.Primes, barnerNonArchimedean p u := by
  rw [zetaExplicitFormula u hu hus, barnerArchimedean_eq_neg_zetaArchSide hu hus,
    tsum_barnerNonArchimedean_eq_primeSide hus, sub_neg_eq_add]

/-- **Unconditional real-space Barner–Weil explicit formula for Dedekind `ζ_K`**: for every number
field `K` and every `u ∈ C²_c(ℝ, ℂ)`. -/
theorem dedekind_barnerExplicitFormula (K : Type*) [Field K] [NumberField K]
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide (dedekindXi K) u =
      zetaPoleSide u - barnerDedekindArchimedean K u -
        ∑' P : HeightOneSpectrum (𝓞 K), barnerDedekindNonArchimedean K P u := by
  rw [dedekindExplicitFormula K u hu hus,
    barnerDedekindArchimedean_eq_neg_dedekindArchSide K hu hus,
    tsum_barnerDedekindNonArchimedean_eq_primeSide K hus, sub_neg_eq_add]

/-- Real integral formula for the polar term `û(0) + û(1)` of a real-valued `f ∈ C_c(ℝ, ℝ)`. -/
theorem re_zetaPoleSide_ofReal {f : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    (bilatFourier (fun x ↦ (f x : ℂ)) 0 + bilatFourier (fun x ↦ (f x : ℂ)) 1).re =
      ∫ x : ℝ, f x * (Real.exp (-(x / 2)) + Real.exp (x / 2)) := by
  have hi0 : Integrable fun x : ℝ ↦ (f x : ℂ) * cexp ((0 - 1 / 2 : ℂ) * x) :=
    ((Complex.continuous_ofReal.comp hf).mul (by fun_prop)).integrable_of_hasCompactSupport
      (hfs.comp_left Complex.ofReal_zero).mul_right
  have hi1 : Integrable fun x : ℝ ↦ (f x : ℂ) * cexp ((1 - 1 / 2 : ℂ) * x) :=
    ((Complex.continuous_ofReal.comp hf).mul (by fun_prop)).integrable_of_hasCompactSupport
      (hfs.comp_left Complex.ofReal_zero).mul_right
  have heq : bilatFourier (fun x ↦ (f x : ℂ)) 0 + bilatFourier (fun x ↦ (f x : ℂ)) 1 =
      ((∫ x : ℝ, f x * (Real.exp (-(x / 2)) + Real.exp (x / 2)) : ℝ) : ℂ) := by
    rw [bilatFourier, bilatFourier, ← integral_add hi0 hi1, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have e1 : (0 - 1 / 2 : ℂ) * x = ((-(x / 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : (1 - 1 / 2 : ℂ) * x = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
    dsimp only
    rw [e1, e2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [heq, Complex.ofReal_re]

/-- On the critical line `Re s = 1/2`, the bilateral transform of `realWeilConv g` is a nonnegative
real (`‖ĝ(s)‖²`). -/
theorem re_bilatFourier_realWeilConv_nonneg_of_re_eq_half {g : ℝ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) {s : ℂ} (hs : s.re = 1 / 2) :
    0 ≤ (bilatFourier (fun x ↦ (realWeilConv g x : ℂ)) s).re := by
  have hgc : Continuous (fun x ↦ (g x : ℂ)) := Complex.continuous_ofReal.comp hg
  have hgsc : HasCompactSupport (fun x ↦ (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
  simp_rw [ofReal_realWeilConv g]
  rw [bilatFourier_weilConv_weilAdjoint hgc hgsc hs, Complex.ofReal_re]
  positivity

/-- **Real part of the Dedekind Barner–Weil explicit formula** for `f ∈ C²_c(ℝ, ℝ)`. -/
theorem dedekind_barnerExplicitFormula_real (K : Type*) [Field K] [NumberField K]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
    (zeroSide (dedekindXi K) (fun x ↦ (f x : ℂ))).re =
      (bilatFourier (fun x ↦ (f x : ℂ)) 0 + bilatFourier (fun x ↦ (f x : ℂ)) 1).re +
        Real.log |(discr K : ℝ)| * f 0 -
        (nrRealPlaces K : ℝ) * barnerArchimedeanReal f -
        (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal f -
        ∑' P : HeightOneSpectrum (𝓞 K), barnerDedekindNonArchimedeanReal K P f := by
  have hfc : ContDiff ℝ 2 (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfsc : HasCompactSupport (fun x ↦ (f x : ℂ)) := hfs.comp_left Complex.ofReal_zero
  have hEF := dedekind_barnerExplicitFormula K hfc hfsc
  rw [← ofReal_barnerDedekindArchimedeanReal K f] at hEF
  simp_rw [← ofReal_barnerDedekindNonArchimedeanReal K _ f, ← Complex.ofReal_tsum] at hEF
  have hre := congrArg Complex.re hEF
  simp only [zetaPoleSide, Complex.sub_re, Complex.ofReal_re, barnerDedekindArchimedeanReal] at hre
  linarith

/-- **Odlyzko–Poitou master discriminant inequality**: for every number field `K` and every
nonnegative `f ∈ C²_c(ℝ, ℝ)` with `f(0) = 1` whose bilateral transform satisfies
`Re f̂(ρ) ≥ 0` at every nontrivial zero `ρ` of `ξ_K`,
`r₁ · barnerArchimedeanReal f + r₂ · barnerArchimedeanComplexReal f − Re(f̂(0) + f̂(1))` is at most
`log |d_K|`. -/
theorem dedekind_odlyzko_master_ineq (K : Type*) [Field K] [NumberField K]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf0 : f 0 = 1)
    (hzero : ∀ ρ : ℂ, dedekindXi K ρ = 0 → 0 ≤ (bilatFourier (fun x ↦ (f x : ℂ)) ρ).re) :
    (nrRealPlaces K : ℝ) * barnerArchimedeanReal f +
        (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal f -
        (bilatFourier (fun x ↦ (f x : ℂ)) 0 + bilatFourier (fun x ↦ (f x : ℂ)) 1).re ≤
      Real.log |(discr K : ℝ)| := by
  have hfc : ContDiff ℝ 2 (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfsc : HasCompactSupport (fun x ↦ (f x : ℂ)) := hfs.comp_left Complex.ofReal_zero
  have hsum_zero : Summable fun ρ : {ρ : ℂ // dedekindXi K ρ = 0} ↦
      (analyticOrderNatAt (dedekindXi K) ρ.1 : ℂ) * bilatFourier (fun x ↦ (f x : ℂ)) ρ.1 :=
    (summable_norm_zeroSide
      (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ))
      (summable_analyticOrderNatAt_div_one_add_norm_sq
        (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K)
        (differentiable_dedekindXi K) (by norm_num)) hfc hfsc).of_norm
  have hzero_nonneg : 0 ≤ (zeroSide (dedekindXi K) (fun x ↦ (f x : ℂ))).re := by
    rw [zeroSide, Complex.re_tsum hsum_zero]
    refine tsum_nonneg fun ρ ↦ ?_
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hzero ρ.1 ρ.2)
  have hprime_nonneg :
      0 ≤ ∑' P : HeightOneSpectrum (𝓞 K), barnerDedekindNonArchimedeanReal K P f :=
    tsum_barnerDedekindNonArchimedeanReal_nonneg K hf_nonneg
  have hEF := dedekind_barnerExplicitFormula_real K hf hfs
  rw [hf0, mul_one] at hEF
  linarith

/-- **Unconditional real-space Barner–Weil explicit formula for primitive Dirichlet `L(s, χ)`**:
for every primitive Dirichlet character `χ ≠ 1` and every `u ∈ C²_c(ℝ, ℂ)`. -/
theorem dirichlet_barnerExplicitFormula (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide (dirichletData χ.character χ.isPrimitive).entireCompletion u =
      -barnerDirichletArchimedean χ.character u -
        ∑' p : Nat.Primes, barnerDirichletNonArchimedean χ.character p u := by
  have h := dirichletExplicitFormula χ hχ u hu hus
  simp only [zero_add] at h
  rw [h, barnerDirichletArchimedean_eq_neg_dirichletArchSide χ.character hu hus,
    tsum_barnerDirichletNonArchimedean_eq_primeSide χ.character hus, neg_neg]

/-- **Barner–Weil positivity equivalence for Dedekind `ζ_K` (`C²_c(ℝ, ℂ)` form)**: for every
number field `K`, `DedekindERH K` holds if and only if
`barnerDedekindArchimedean K (u ⋆ ũ) + Σ_P barnerDedekindNonArchimedean K P (u ⋆ ũ)` is at most
`zetaPoleSide (u ⋆ ũ)` for all `u ∈ C²_c(ℝ, ℂ)`. -/
theorem dedekindERH_iff_barnerWeilPositivity (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerDedekindArchimedean K (weilConv u (weilAdjoint u)) +
          ∑' P : HeightOneSpectrum (𝓞 K),
            barnerDedekindNonArchimedean K P (weilConv u (weilAdjoint u)) ≤
          zetaPoleSide (weilConv u (weilAdjoint u)) := by
  rw [dedekindERH_iff_weilPositivity K]
  refine forall₃_congr fun u hu hus ↦ ?_
  have hF := contDiff_weilConv_weilAdjoint hu hus
  have hFs := hasCompactSupport_weilConv_weilAdjoint hus
  have hW : dedekindWeilFunctional K (weilConv u (weilAdjoint u)) =
      zetaPoleSide (weilConv u (weilAdjoint u)) -
        (barnerDedekindArchimedean K (weilConv u (weilAdjoint u)) +
          ∑' P : HeightOneSpectrum (𝓞 K),
            barnerDedekindNonArchimedean K P (weilConv u (weilAdjoint u))) := by
    rw [dedekindWeilFunctional, barnerDedekindArchimedean_eq_neg_dedekindArchSide K hF hFs,
      tsum_barnerDedekindNonArchimedean_eq_primeSide K hFs]
    ring
  rw [hW, sub_nonneg]

/-- **Barner–Weil positivity equivalence for Dedekind `ζ_K` (pure real `C^∞_c(ℝ, ℝ)` form)**:
for every number field `K`, `DedekindERH K` holds if and only if
`barnerDedekindArchimedeanReal K (g ⋆ g⁻) + Σ_P barnerDedekindNonArchimedeanReal K P (g ⋆ g⁻) ≤ 0`
in `ℝ` for every real smooth compactly supported `g` with `ĝ(0) = ĝ(1) = 0`. -/
theorem dedekindERH_iff_barnerWeilPositivity_real (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerDedekindArchimedeanReal K (realWeilConv g) +
          ∑' P : HeightOneSpectrum (𝓞 K),
            barnerDedekindNonArchimedeanReal K P (realWeilConv g) ≤ 0 := by
  rw [dedekindERH_iff_weilPositivity_real_pole_zero K]
  refine forall₅_congr fun g hg hgs hg0 hg1 ↦ ?_
  have hgc : ContDiff ℝ 2 (fun x ↦ (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hg.of_le (by simp))
  have hgsc : HasCompactSupport (fun x ↦ (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have hF := contDiff_weilConv_weilAdjoint hgc hgsc
  have hFs := hasCompactSupport_weilConv_weilAdjoint hgsc
  have hpole : zetaPoleSide
      (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) = 0 := by
    rw [zetaPoleSide,
      bilatFourier_weilConv hgc.continuous hgsc (continuous_weilAdjoint hgc.continuous)
        (hasCompactSupport_weilAdjoint hgsc),
      bilatFourier_weilConv hgc.continuous hgsc (continuous_weilAdjoint hgc.continuous)
        (hasCompactSupport_weilAdjoint hgsc),
      hg0, hg1, zero_mul, zero_mul, add_zero]
  have harch : barnerDedekindArchimedean K
      (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) =
      (barnerDedekindArchimedeanReal K (realWeilConv g) : ℂ) := by
    rw [ofReal_barnerDedekindArchimedeanReal]
    congr 1
    ext x
    exact (ofReal_realWeilConv g x).symm
  have hnonarch : ∀ P : HeightOneSpectrum (𝓞 K),
      barnerDedekindNonArchimedean K P
        (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) =
        (barnerDedekindNonArchimedeanReal K P (realWeilConv g) : ℂ) := fun P ↦ by
    rw [ofReal_barnerDedekindNonArchimedeanReal]
    congr 1
    ext x
    exact (ofReal_realWeilConv g x).symm
  have hW : dedekindWeilFunctional K
      (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) =
      -((barnerDedekindArchimedeanReal K (realWeilConv g) +
        ∑' P : HeightOneSpectrum (𝓞 K),
          barnerDedekindNonArchimedeanReal K P (realWeilConv g) : ℝ) : ℂ) := by
    have harch' := barnerDedekindArchimedean_eq_neg_dedekindArchSide K hF hFs
    have hna' := tsum_barnerDedekindNonArchimedean_eq_primeSide K hFs
    rw [dedekindWeilFunctional, hpole, zero_add]
    rw [← hna']
    simp_rw [harch] at harch'
    simp_rw [hnonarch, ← Complex.ofReal_tsum]
    push_cast
    linear_combination harch'
  rw [hW, neg_nonneg, ← Complex.ofReal_zero, Complex.real_le_real]

/-- **Barner–Weil positivity equivalence for primitive Dirichlet `L(s, χ)`**: for every primitive
Dirichlet character `χ ≠ 1`, `DirichletGRH χ.character` holds if and only if
`barnerDirichletArchimedean χ.character (u ⋆ ũ)` plus
`Σ_p barnerDirichletNonArchimedean χ.character p (u ⋆ ũ)` is `≤ 0` for all `u ∈ C²_c(ℝ, ℂ)`. -/
theorem dirichletGRH_iff_barnerWeilPositivity (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    DirichletGRH χ.character ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerDirichletArchimedean χ.character (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes,
            barnerDirichletNonArchimedean χ.character p (weilConv u (weilAdjoint u)) ≤ 0 := by
  rw [dirichletGRH_iff_weilPositivity χ hχ]
  refine forall₃_congr fun u hu hus ↦ ?_
  have hF := contDiff_weilConv_weilAdjoint hu hus
  have hFs := hasCompactSupport_weilConv_weilAdjoint hus
  have hW : dirichletWeilFunctional χ (weilConv u (weilAdjoint u)) =
      -(barnerDirichletArchimedean χ.character (weilConv u (weilAdjoint u)) +
        ∑' p : Nat.Primes,
          barnerDirichletNonArchimedean χ.character p (weilConv u (weilAdjoint u))) := by
    rw [dirichletWeilFunctional,
      barnerDirichletArchimedean_eq_neg_dirichletArchSide χ.character hF hFs,
      tsum_barnerDirichletNonArchimedean_eq_primeSide χ.character hFs]
    ring
  rw [hW, neg_nonneg]

/-- **Global real-space Barner–Weil positivity equivalence for `GRH`**: `TauCeti.GRH` (for all
Dirichlet characters of all moduli) holds if and only if Barner–Weil positivity holds for `ζ` and
for every primitive Dirichlet character `χ ≠ 1`. -/
theorem grh_iff_barnerWeilPositivity :
    TauCeti.GRH ↔
      (∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        barnerArchimedean (weilConv u (weilAdjoint u)) +
          ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u)) ≤
          zetaPoleSide (weilConv u (weilAdjoint u))) ∧
      (∀ χ : PrimitiveDirichletCharacter, χ ≠ 1 →
        ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
          barnerDirichletArchimedean χ.character (weilConv u (weilAdjoint u)) +
            ∑' p : Nat.Primes,
              barnerDirichletNonArchimedean χ.character p (weilConv u (weilAdjoint u)) ≤ 0) := by
  rw [grh_iff_weilPositivity]
  refine and_congr ?_ ?_
  · refine forall₃_congr fun u hu hus ↦ ?_
    have hF := contDiff_weilConv_weilAdjoint hu hus
    have hFs := hasCompactSupport_weilConv_weilAdjoint hus
    have hW : weilFunctional (weilConv u (weilAdjoint u)) =
        zetaPoleSide (weilConv u (weilAdjoint u)) -
          (barnerArchimedean (weilConv u (weilAdjoint u)) +
            ∑' p : Nat.Primes, barnerNonArchimedean p (weilConv u (weilAdjoint u))) := by
      rw [weilFunctional, barnerArchimedean_eq_neg_zetaArchSide hF hFs,
        tsum_barnerNonArchimedean_eq_primeSide hFs]
      ring
    rw [hW, sub_nonneg]
  · refine forall₂_congr fun χ hχ ↦ ?_
    rw [← dirichletGRH_iff_weilPositivity χ hχ, dirichletGRH_iff_barnerWeilPositivity χ hχ]

end TauTrack.ExplicitFormula
