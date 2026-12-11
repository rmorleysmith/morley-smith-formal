module

public import TauTrack.ExplicitFormula.WeilConverse
public import TauTrack.ExplicitFormula.ArchCompareDirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Weil positivity equivalences across the S75 explicit-formula tower (S80, stages W1–W3)

Combining the unconditional Weil explicit formulas of `ExplicitFormula` with the generic converse in
`TauTrack/ExplicitFormula/WeilConverse.lean`, this file establishes unconditional `↔` equivalences
between the Riemann / Extended / Generalized Riemann Hypotheses and Weil positivity across `ζ`,
Dedekind `ζ_K`, and primitive Dirichlet `L(s, χ)` (plus global `GRH`).

* **Riemann `ζ`** (`riemannHypothesis_iff_weilPositivity`,
  `riemannHypothesis_iff_weilPositivity_real_pole_zero`): `RiemannHypothesis` is equivalent both
  to nonnegativity of `weilFunctional (u ⋆ ũ)` on `C²_c(ℝ, ℂ)` and to nonnegativity restricted to
  real-valued pole-annihilated `g ∈ C^∞_c(ℝ, ℝ)` (`ĝ(0) = ĝ(1) = 0`).
* **Real-space Barner–Weil criterion for `ζ`** (stage W1: `barnerArchimedean_eq_neg_zetaArchSide`,
  `tsum_barnerNonArchimedean_eq_primeSide`, `riemannHypothesis_iff_barnerWeilPositivity`,
  `riemannHypothesis_iff_barnerWeilPositivity_real`): matches `−zetaArchSide` to Barner's
  real-space integral
  `(log(4π) + γ) u(0) + ∫_0^∞ (e^{t/2}(u(t) + u(−t)) − 2 u(0)) / (e^t − e^{−t}) dt`
  and `primeSide` to the prime-power sum
  `Σ_p Σ_{k ≥ 1} (log p) p^{−k/2} (u(k log p) + u(−k log p))`.
* **Dedekind `ζ_K`** (`dedekindERH_iff_weilPositivity`,
  `dedekindERH_iff_weilPositivity_real_pole_zero`): `DedekindERH K` for every number field `K`.
* **Dirichlet `L(s, χ)` and global `GRH`** (`dirichletGRH_iff_weilPositivity`,
  `grh_iff_weilPositivity`): `DirichletGRH χ.character` for every primitive `χ ≠ 1` (real or
  complex), and `TauCeti.GRH` across all moduli and all Dirichlet characters.
* **Ideal class & ramified primitive ray class `L(s, ψ)`** (`heckeClassGRH_iff_weilPositivity`,
  `IsRayCompletion.heckeGRH_iff_weilPositivity`, `rayClassGRH_iff_weilPositivity`): `HeckeGRH`
  for every nontrivial primitive ray class character of any number field `K`.
* **Automorphic cusp-form `L`-functions** (`IsCuspCompletion.grh_iff_weilPositivity`,
  `IsCuspCompletion.grh_iff_weilPositivity_real`): for every entire cusp completion with one
  complex gamma factor `Q^{s/2} Γ_ℂ(s + μ) L(s)` (applying in particular to `L(f₂, s)` in
  `S75/LevelTwoExplicit.lean`).

Classical: Weil (1952), Barner (1981), Bombieri (2000).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace
  TauCeti TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder ContDiff

/-! ### Riemann `ζ`: PaperLib digamma form and real pole-annihilated form -/

/-- `RiemannHypothesis` holds if and only if every zero of `zetaEntireCompletion` has
`Re ρ = 1/2`. -/
theorem riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion :
    RiemannHypothesis ↔ ∀ ρ : ℂ, zetaEntireCompletion ρ = 0 → ρ.re = 1 / 2 := by
  rw [riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero]
  simp_rw [zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero]

/-- **Weil positivity equivalence for `ζ` (`C²_c(ℝ, ℂ)` form)**: `RiemannHypothesis` holds if and
only if `0 ≤ weilFunctional (u ⋆ ũ)` for every `u ∈ C²_c(ℝ, ℂ)`. -/
theorem riemannHypothesis_iff_weilPositivity :
    RiemannHypothesis ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        0 ≤ weilFunctional (weilConv u (weilAdjoint u)) := by
  rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
  exact forall_re_eq_half_iff_explicitFormula_weil_positivity zetaExplicitFormula
    orderLE_zetaEntireCompletion differentiable_zetaEntireCompletion (by norm_num)
    fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)

/-- **Weil positivity equivalence for `ζ` (real `C^∞_c(ℝ, ℝ)` pole-annihilated form)**:
`RiemannHypothesis` holds if and only if `0 ≤ weilFunctional (g ⋆ g̃)` for every real smooth
compactly supported `g` with `ĝ(0) = ĝ(1) = 0`. -/
theorem riemannHypothesis_iff_weilPositivity_real_pole_zero :
    RiemannHypothesis ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        0 ≤ weilFunctional (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) := by
  refine ⟨fun hRH g hg hgs _ _ ↦ ?_, fun hpos ↦ ?_⟩
  · exact weil_positivity_of_riemannHypothesis hRH
      (Complex.ofRealCLM.contDiff.comp (hg.of_le (by simp))) (hgs.comp_left Complex.ofReal_zero)
  · rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
    intro ρ hρ
    refine re_eq_half_of_orderLE_real_pole_zero_nonneg orderLE_zetaEntireCompletion
      differentiable_zetaEntireCompletion (by norm_num)
      (fun _ hz ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hz))
      (fun h0 ↦ by simpa using re_mem_Ioo_of_zetaEntireCompletion_eq_zero h0)
      (fun h1 ↦ by simpa using re_mem_Ioo_of_zetaEntireCompletion_eq_zero h1)
      (fun z ↦ by
        rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
          zetaZeroMult_one_sub])
      (fun g hg hgs hg0 hg1 ↦ ?_) hρ
    have hgc : ContDiff ℝ 2 (fun x ↦ (g x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hg.of_le (by simp))
    have hgsc : HasCompactSupport (fun x ↦ (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    rw [zetaExplicitFormula _ (contDiff_weilConv_weilAdjoint hgc hgsc)
      (hasCompactSupport_weilConv_weilAdjoint hgsc)]
    exact hpos g hg hgs hg0 hg1

/-! ### Stage W1: Real-space Barner–Weil functional for `ζ` -/

/-- Barner's real-space archimedean functional for `ζ` (`−zetaArchSide`):
`(log(4π) + γ) u(0) + ∫_0^∞ (e^{t/2}(u(t) + u(−t)) − 2 u(0)) / (e^t − e^{−t}) dt`. -/
noncomputable def barnerArchimedean (u : ℝ → ℂ) : ℂ :=
  ((Real.log (4 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * u 0 +
    ∫ t in Ioi (0 : ℝ),
      ((Real.exp (t / 2) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)

/-- Real-valued version of `barnerArchimedean` on `ℝ → ℝ`. -/
noncomputable def barnerArchimedeanReal (f : ℝ → ℝ) : ℝ :=
  (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) * f 0 +
    ∫ t in Ioi (0 : ℝ),
      (Real.exp (t / 2) * (f t + f (-t)) - 2 * f 0) / (Real.exp t - Real.exp (-t))

/-- The non-archimedean local Weil functional at a prime `p`:
`Σ_{k ≥ 1} (log p) p^{−k/2} (u(k log p) + u(−k log p))`. -/
noncomputable def barnerNonArchimedean (p : Nat.Primes) (u : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (Real.log (p : ℝ) : ℂ) / ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) *
    (u (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) + u (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))

/-- Real-valued version of `barnerNonArchimedean` on `ℝ → ℝ`. -/
noncomputable def barnerNonArchimedeanReal (p : Nat.Primes) (f : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (p : ℝ) / ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) *
    (f (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) + f (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))))

/-- Real convolution `(g ⋆ g⁻)(x) = ∫ g(t) g(t − x) dt` (equals `(g ⋆ g̃)(x)`). -/
noncomputable def realWeilConv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, g t * g (t - x)

theorem ofReal_realWeilConv (g : ℝ → ℝ) (x : ℝ) :
    ((realWeilConv g x : ℝ) : ℂ) =
      weilConv (fun t ↦ (g t : ℂ)) (weilAdjoint (fun t ↦ (g t : ℂ))) x := by
  unfold realWeilConv weilConv weilAdjoint
  rw [convolution_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [ContinuousLinearMap.mul_apply', neg_sub]

/-- `∫_0^∞ 2 / (e^t + 1) dt = 2 log 2`. -/
private theorem integral_two_div_exp_add_one :
    ∫ t in Ioi (0 : ℝ), (2 : ℝ) / (Real.exp t + 1) = 2 * Real.log 2 := by
  have hint : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) / (Real.exp t + 1)) (Ioi 0) := by
    have hc : Continuous fun t : ℝ ↦ (2 : ℝ) / (Real.exp t + 1) :=
      continuous_const.div (Real.continuous_exp.add continuous_const) fun t ↦ by positivity
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hpos : 0 < Real.exp t + 1 := by positivity
    rw [Real.norm_of_nonneg (by positivity), neg_one_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos t) (by linarith)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -2 * Real.log (1 + Real.exp (-x)))
        ((2 : ℝ) / (Real.exp t + 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (-x)))
        (-Real.exp (-t) / (1 + Real.exp (-t))) t :=
      h1.log (by positivity)
    convert h2.const_mul (-2) using 1
    have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h1ne : Real.exp t + 1 ≠ 0 := by positivity
    have h2ne : 1 + Real.exp (-t) ≠ 0 := by positivity
    rw [Real.exp_neg]
    field_simp
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ -2 * Real.log (1 + Real.exp (-x))) (Ici 0) 0 :=
    (Continuous.continuousAt (continuous_const.mul
      (Continuous.log (by fun_prop) fun x ↦ by positivity))).continuousWithinAt
  have htend : Tendsto (fun x : ℝ ↦ -2 * Real.log (1 + Real.exp (-x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rw [add_zero] at h1
    have h2 : Tendsto (fun x : ℝ ↦ -2 * Real.log (1 + Real.exp (-x))) atTop
        (𝓝 (-2 * Real.log 1)) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
    simpa using h2
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simp only [neg_zero, Real.exp_zero, one_add_one_eq_two, zero_sub, neg_mul, neg_neg] at hFTC
  exact hFTC

/-- **Stage W1 (archimedean match)**: for every `u ∈ C²_c(ℝ, ℂ)`, Barner's real-space archimedean
functional equals `−zetaArchSide u`. -/
theorem barnerArchimedean_eq_neg_zetaArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) : barnerArchimedean u = -zetaArchSide u := by
  set g : ℝ → ℂ := fun t ↦
    (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)) - 2 * (Real.exp (-(2 * t)) : ℂ) * u 0 with hg_def
  have hg_cont : Continuous g := by
    have huc := hu.continuous
    fun_prop
  have hg_c1 : ContDiff ℝ 1 g := by
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(t / 2)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.exp (-(2 * t)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
    exact (h1.mul (hu1.add (hu1.comp contDiff_neg))).sub
      ((contDiff_const.mul h2).mul contDiff_const)
  have hg0 : g 0 = 0 := by simp [g]; ring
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
  obtain ⟨B, hB⟩ := hu.continuous.bounded_above_of_compact_support hus
  set C₂ : ℝ := 2 * B + 2 * ‖u 0‖
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  have hg_large : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C₂ * Real.exp (-(t / 2)) := by
    intro t ht
    have hexp : Real.exp (-(2 * t)) ≤ Real.exp (-(t / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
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
  have hgeom_inv : ∀ t : ℝ, 0 < t → (1 - Real.exp (-(2 * t)))⁻¹ ≤ 1 + 1 / (2 * t) := by
    intro t ht
    have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have h2 : Real.exp (-(2 * t)) ≤ (1 + 2 * t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 : 2 * t / (1 + 2 * t) ≤ 1 - Real.exp (-(2 * t)) := by
      have hsub : 1 - (1 + 2 * t)⁻¹ = 2 * t / (1 + 2 * t) := by field_simp; ring
      linarith
    have h4 : (1 - Real.exp (-(2 * t)))⁻¹ ≤ (2 * t / (1 + 2 * t))⁻¹ :=
      inv_anti₀ (by positivity) h3
    have h5 : (2 * t / (1 + 2 * t))⁻¹ = 1 + 1 / (2 * t) := by field_simp; ring
    linarith
  set bound : ℝ → ℝ := fun t ↦ ‖g t‖ * (1 - Real.exp (-(2 * t)))⁻¹
  have hden_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < 1 - Real.exp (-(2 * t)) := fun t ht ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp ht]))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hcont_on : ContinuousOn bound (Ioi 0) :=
      hg_cont.norm.continuousOn.mul
        ((continuousOn_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn).inv₀
          fun t ht ↦ (hden_pos t ht).ne')
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul
      (max (2 * C₁ * Real.exp (1 / 2)) (2 * C₂))).mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hdp := hden_pos t ht
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hdp.le))]
    by_cases ht1 : t ≤ 1
    · have h1 := hg_small t ⟨ht0, ht1⟩
      have h2 := hgeom_inv t ht0
      have h3 : C₁ * t * (1 + 1 / (2 * t)) = C₁ * t + C₁ / 2 := by field_simp
      have h4 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h5 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by
        have : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc ‖g t‖ * (1 - Real.exp (-(2 * t)))⁻¹
          ≤ (C₁ * t) * (1 + 1 / (2 * t)) :=
            mul_le_mul h1 h2 (inv_nonneg.mpr hdp.le) (mul_nonneg hC₁.1 ht0.le)
        _ = C₁ * t + C₁ / 2 := h3
        _ ≤ 2 * C₁ := by nlinarith [hC₁.1]
        _ ≤ 2 * C₁ * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t)) := by nlinarith [hC₁.1]
        _ = 2 * C₁ * Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
        _ ≤ max (2 * C₁ * Real.exp (1 / 2)) (2 * C₂) * Real.exp (-(1 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at ht1
      have h1 := hg_large t ht0.le
      have h2 := hgeom_inv t ht0
      have h3 : 1 + 1 / (2 * t) ≤ 2 := by
        have : 1 / (2 * t) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      calc ‖g t‖ * (1 - Real.exp (-(2 * t)))⁻¹
          ≤ (C₂ * Real.exp (-(t / 2))) * 2 :=
            mul_le_mul h1 (h2.trans h3) (inv_nonneg.mpr hdp.le)
              (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = 2 * C₂ * Real.exp (-(1 / 2 : ℝ) * t) := by ring_nf
        _ ≤ max (2 * C₁ * Real.exp (1 / 2)) (2 * C₂) * Real.exp (-(1 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Rewrite each term of `-(hasSum_zetaArchSide)` as `∫_0^∞ e^{-2nt} g(t) dt`
  have hterm_int : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t) (Ioi 0) := by
    intro n
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul
      C₂).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he1 : Real.exp (-(2 * (n : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc Real.exp (-(2 * (n : ℝ) * t)) * ‖g t‖
        ≤ 1 * (C₂ * Real.exp (-(t / 2))) :=
          mul_le_mul he1 (hg_large t ht0.le) (norm_nonneg _) zero_le_one
      _ = C₂ * Real.exp (-(1 / 2 : ℝ) * t) := by ring_nf
  have hterm_eq : ∀ n : ℕ,
      -(u 0 / ((n : ℂ) + 1) -
          ∫ t in Ioi (0 : ℝ), (Real.exp (-((2 * (n : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t := by
    intro n
    have h1 : IntegrableOn (fun t : ℝ ↦
        (Real.exp (-((2 * (n : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) (Ioi 0) :=
      integrableOn_exp_mul_Ioi_of_bounded (C := 2 * B)
        (hu.continuous.add (hu.continuous.comp continuous_neg))
        (fun x ↦ (norm_add_le _ _).trans (by
          change ‖u x‖ + ‖u (-x)‖ ≤ 2 * B
          linarith [hB x, hB (-x)])) (by positivity)
    have h2 : IntegrableOn (fun t : ℝ ↦
        (Real.exp (-(2 * ((n : ℝ) + 1) * t)) : ℂ) * (2 * u 0)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi_of_bounded continuous_const (fun _ ↦ le_rfl) (by positivity)
    have hpt : ∀ t : ℝ, (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t =
        (Real.exp (-((2 * (n : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t)) -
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
    simp_rw [hpt]
    rw [integral_sub h1 h2, hu0]
    ring
  -- Dominated convergence on the partial sums `∑ n < N, ∫ e^{-2nt} g(t) dt`
  have hS_lim1 : Tendsto (fun N : ℕ ↦
      ∫ t in Ioi (0 : ℝ),
        (∑ n ∈ Finset.range N, (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t)) atTop
      (𝓝 (-(zetaArchSide u + ((Real.log Real.pi : ℂ) + Real.eulerMascheroniConstant) * u 0))) := by
    have h := (hasSum_zetaArchSide hu hus).neg.tendsto_sum_nat
    refine h.congr fun N ↦ ?_
    simp_rw [Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, hterm_eq]
    rw [integral_finsetSum _ fun n _ ↦ hterm_int n]
  have hS_lim2 : Tendsto (fun N : ℕ ↦
      ∫ t in Ioi (0 : ℝ),
        (∑ n ∈ Finset.range N, (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) * g t).aestronglyMeasurable)
      hbound_int (fun N ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hr : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom_sum : ∑ n ∈ Finset.range N, Real.exp (-(2 * t)) ^ n ≤
          (1 - Real.exp (-(2 * t)))⁻¹ := by
        rw [geom_sum_eq hr.ne]
        have hpos : 0 < 1 - Real.exp (-(2 * t)) := sub_pos.mpr hr
        have hnum : 1 - Real.exp (-(2 * t)) ^ N ≤ 1 := by
          have : 0 ≤ Real.exp (-(2 * t)) ^ N := pow_nonneg (Real.exp_pos _).le N
          linarith
        rw [div_eq_mul_inv, show (Real.exp (-(2 * t)) ^ N - 1) * (Real.exp (-(2 * t)) - 1)⁻¹ =
          (1 - Real.exp (-(2 * t)) ^ N) * (1 - Real.exp (-(2 * t)))⁻¹ by
            rw [← neg_sub 1 (Real.exp (-(2 * t)) ^ N), ← neg_sub 1 (Real.exp (-(2 * t))),
              inv_neg, mul_neg, neg_mul, neg_neg]]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) hnum
      rw [← Finset.sum_mul, norm_mul, ← Complex.ofReal_sum, Complex.norm_real]
      have hpow : ∀ n : ℕ, Real.exp (-(2 * (n : ℝ) * t)) = Real.exp (-(2 * t)) ^ n := fun n ↦ by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp_rw [hpow]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ pow_nonneg (Real.exp_pos _).le n),
        mul_comm]
      exact mul_le_mul_of_nonneg_left hgeom_sum (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow : ∀ n : ℕ, (Real.exp (-(2 * (n : ℝ) * t)) : ℂ) =
          ((Real.exp (-(2 * t)) : ℝ) : ℂ) ^ n := fun n ↦ by
        rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]; congr 2; ring
      have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith : -(2 * t) < 0))).tendsto_sum_nat
      have hC := (Complex.continuous_ofReal.tendsto _).comp hgeom
      have hmul := hC.mul_const (g t)
      rw [Complex.ofReal_inv, mul_comm (_⁻¹ : ℂ) (g t), ← div_eq_mul_inv] at hmul
      refine hmul.congr fun N ↦ ?_
      simp only [Function.comp_apply, ← Finset.sum_mul, hpow, Complex.ofReal_sum,
        Complex.ofReal_pow]
  have hmain := tendsto_nhds_unique hS_lim1 hS_lim2
  -- Split `g(t) / (1 - e^{-2t})` into the Barner integrand plus `2 / (e^t + 1) * u(0)`
  have hsplit_eq : EqOn
      (fun t : ℝ ↦ g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ))
      (fun t : ℝ ↦
        ((Real.exp (t / 2) : ℂ) * (u t + u (-t)) - 2 * u 0) /
            ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) +
          ((2 / (Real.exp t + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hepos : 0 < Real.exp t := Real.exp_pos t
    have hden1 : ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_pos t ht).ne'
    have hden2 : ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ?_)
      exact (Real.exp_lt_exp.mpr (by linarith : -t < t)).ne'
    have hden3 : ((Real.exp t + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have he_half : cexp ((t : ℂ) / 2) = cexp (t : ℂ) * cexp (-((t : ℂ) / 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he_neg : cexp (-(t : ℂ)) = (cexp (t : ℂ))⁻¹ := Complex.exp_neg (t : ℂ)
    have he_neg2 : cexp (-(2 * (t : ℂ))) = (cexp (t : ℂ))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, sq, ← Complex.exp_add]; congr 1; ring
    have hcexp_ne : cexp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    simp only [g]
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
  have hInt_all : IntegrableOn (fun t : ℝ ↦ g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ)) (Ioi 0) := by
    have hcont_on : ContinuousOn (fun t : ℝ ↦ g t / ((1 - Real.exp (-(2 * t)) : ℝ) : ℂ)) (Ioi 0) :=
      hg_cont.continuousOn.div
        (Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_const.sub (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg).continuousOn) (mapsTo_univ _ _))
        fun t ht ↦ Complex.ofReal_ne_zero.mpr (hden_pos t ht).ne'
    refine hbound_int.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hden_pos t ht).le, div_eq_mul_inv]
  have hInt_tail : IntegrableOn (fun t : ℝ ↦ ((2 / (Real.exp t + 1) : ℝ) : ℂ) * u 0) (Ioi 0) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) / (Real.exp t + 1)) (Ioi 0) := by
      have hc : Continuous fun t : ℝ ↦ (2 : ℝ) / (Real.exp t + 1) :=
        continuous_const.div (Real.continuous_exp.add continuous_const) fun t ↦ by positivity
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2).mono'
        hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_of_nonneg (by positivity), neg_one_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos t) (by linarith)
    exact (hreal.ofReal (𝕜 := ℂ)).mul_const (u 0)
  have hInt_main : IntegrableOn (fun t : ℝ ↦
      ((Real.exp (t / 2) : ℂ) * (u t + u (-t)) - 2 * u 0) /
        ((Real.exp t - Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
    refine (hInt_all.sub hInt_tail).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hsplit_eq ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_eq, integral_add hInt_main hInt_tail,
    integral_mul_const, integral_complex_ofReal, integral_two_div_exp_add_one] at hmain
  have hlog4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  rw [barnerArchimedean, hlog4]
  push_cast at hmain ⊢
  linear_combination -hmain

/-- **Stage W1 (non-archimedean match)**: for compactly supported `u`, the prime-power sum
`Σ_p barnerNonArchimedean p u` equals `primeSide Λ Λ u`. -/
theorem tsum_barnerNonArchimedean_eq_primeSide {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∑' p : Nat.Primes, barnerNonArchimedean p u =
      primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
        (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ)) u := by
  let f : ℕ → ℂ := fun m ↦
    (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) *
      (u (Real.log m) + u (-Real.log m))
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
    have hΛ : ArithmeticFunction.vonMangoldt m ≠ 0 := fun h ↦ by
      simp [f, h] at hm
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    exact ⟨⟨⟨p, hp⟩, k - 1⟩, by simp [φ, Nat.sub_add_cancel hk]⟩
  have hprime_eq : primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
      (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ)) u = ∑' m : ℕ, f m := by
    unfold primeSide
    refine tsum_congr fun m ↦ ?_
    simp only [f, Complex.conj_ofReal]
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
        (u (((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
          u (-(((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))) := by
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
    simp only [f, φ, hΛ, hlog, hpow]
  rw [hprime_eq, ← hφ_inj.tsum_eq hsupp, hcomp_sum.tsum_prod' hrow_sum]
  refine tsum_congr fun p ↦ ?_
  unfold barnerNonArchimedean
  exact tsum_congr fun k ↦ (hval p k).symm

/-- **Barner–Weil positivity equivalence for `ζ` (complex-order form)**: `RiemannHypothesis` holds
if and only if `barnerArchimedean (g ⋆ g̃) + Σ_p barnerNonArchimedean p (g ⋆ g̃) ≤ 0` for every real
smooth compactly supported `g` with `ĝ(0) = ĝ(1) = 0`. -/
theorem riemannHypothesis_iff_barnerWeilPositivity :
    RiemannHypothesis ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerArchimedean (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) +
          ∑' p : Nat.Primes,
            barnerNonArchimedean p
              (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) ≤ 0 := by
  rw [riemannHypothesis_iff_weilPositivity_real_pole_zero]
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
  rw [barnerArchimedean_eq_neg_zetaArchSide hF hFs, tsum_barnerNonArchimedean_eq_primeSide hFs]
  have hW : weilFunctional (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) =
      -(-zetaArchSide (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) +
        primeSide (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
          (fun m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ))
          (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ))))) := by
    rw [weilFunctional, hpole, zero_add]
    ring
  rw [hW, neg_nonneg]

/-- **Barner–Weil positivity equivalence for `ζ` (pure real `ℝ`-valued form)**:
`RiemannHypothesis` holds if and only if
`barnerArchimedeanReal (g ⋆ g⁻) + Σ_p barnerNonArchimedeanReal p (g ⋆ g⁻) ≤ 0` in `ℝ` for every
real smooth compactly supported `g` with `ĝ(0) = ĝ(1) = 0`. -/
theorem riemannHypothesis_iff_barnerWeilPositivity_real :
    RiemannHypothesis ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        barnerArchimedeanReal (realWeilConv g) +
          ∑' p : Nat.Primes, barnerNonArchimedeanReal p (realWeilConv g) ≤ 0 := by
  rw [riemannHypothesis_iff_barnerWeilPositivity]
  refine forall₅_congr fun g hg hgs _ _ ↦ ?_
  have harch : barnerArchimedean
      (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) =
      (barnerArchimedeanReal (realWeilConv g) : ℂ) := by
    unfold barnerArchimedean barnerArchimedeanReal
    simp_rw [← ofReal_realWeilConv g]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    rw [← integral_complex_ofReal]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat]
  have hnonarch : ∀ p : Nat.Primes,
      barnerNonArchimedean p
        (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) =
        (barnerNonArchimedeanReal p (realWeilConv g) : ℂ) := fun p ↦ by
    unfold barnerNonArchimedean barnerNonArchimedeanReal
    simp_rw [← ofReal_realWeilConv g]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    have hcpow : ((p : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) =
        (((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow hp0 (((k + 1 : ℕ) : ℝ) / 2)).symm
    rw [hcpow]
    push_cast
    rfl
  simp_rw [harch, hnonarch, ← Complex.ofReal_tsum, ← Complex.ofReal_add]
  rw [← Complex.ofReal_zero, Complex.real_le_real]

/-! ### Dedekind `ζ_K` (`DedekindERH K`) -/

section Dedekind

variable (K : Type*) [Field K] [NumberField K]

/-- Weil's functional for the Dedekind zeta function `ζ_K`:
`û(0) + û(1) + (1/2π) ∫ û(1/2 + ir) K_K(r) dr − Σ_n Λ_K(n) n^{−1/2} (u(log n) + u(−log n))`. -/
noncomputable def dedekindWeilFunctional (u : ℝ → ℂ) : ℂ :=
  zetaPoleSide u + dedekindArchSide K u -
    primeSide (normCoeff K IdealArithmeticFunction.vonMangoldt)
      (fun m ↦ conj (normCoeff K IdealArithmeticFunction.vonMangoldt m)) u

/-- `DedekindERH K` holds if and only if every zero of `dedekindXi K` has `Re ρ = 1/2`. -/
theorem dedekindERH_iff_forall_re_eq_half_dedekindXi :
    DedekindERH K ↔ ∀ ρ : ℂ, dedekindXi K ρ = 0 → ρ.re = 1 / 2 := by
  refine ⟨fun hERH _ hρ ↦ re_eq_half_of_dedekindXi_eq_zero K hERH hρ, fun hcrit ↦ ?_⟩
  rw [dedekindERH_def]
  intro ρ hρ hdiv
  have h0 : ρ ≠ 0 := fun h ↦ by
    have := hρ.1.1; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
  have h1 : ρ ≠ 1 := fun h ↦ by
    have := hρ.1.2; rw [h, Complex.one_re] at this; exact lt_irrefl 1 this
  have hre_pos : 0 < ρ.re := hρ.1.1
  have hζ0 : dedekindZetaC K ρ = 0 := by
    have han := analyticAt_dedekindZetaC K h1
    by_contra hne
    have hm := han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
    rw [MeromorphicOn.divisor_apply (meromorphic_dedekindZetaC K).meromorphicOn (mem_univ ρ),
      hm] at hdiv
    simp at hdiv
  rw [dedekindZetaC_eq_mul_completedDedekindZeta K h0 h1] at hζ0
  have hdiscr : ((|discr K| : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr (discr_ne_zero K)
  have hfac : ((|discr K| : ℤ) : ℂ) ^ (-ρ / 2) *
      ρ.Gammaℝ⁻¹ ^ nrRealPlaces K * ρ.Gammaℂ⁻¹ ^ nrComplexPlaces K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hdiscr))
      (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hre_pos))))
      (pow_ne_zero _ (inv_ne_zero (Gammaℂ_ne_zero_of_re_pos hre_pos)))
  have hΛ0 : completedDedekindZeta K ρ = 0 := (mul_eq_zero.mp hζ0).resolve_left hfac
  have hξ0 : dedekindXi K ρ = 0 := by
    rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1, hΛ0, mul_zero]
  exact hcrit ρ hξ0

/-- **Weil positivity equivalence for `ζ_K` (`C²_c(ℝ, ℂ)` form)**: for every number field `K`,
`DedekindERH K` holds if and only if `0 ≤ dedekindWeilFunctional K (u ⋆ ũ)` for all
`u ∈ C²_c(ℝ, ℂ)`. -/
theorem dedekindERH_iff_weilPositivity :
    DedekindERH K ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        0 ≤ dedekindWeilFunctional K (weilConv u (weilAdjoint u)) := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  exact forall_re_eq_half_iff_explicitFormula_weil_positivity (dedekindExplicitFormula K)
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (by norm_num) fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ)

/-- **Weil positivity equivalence for `ζ_K` (real `C^∞_c(ℝ, ℝ)` pole-annihilated form)**: for every
number field `K`, `DedekindERH K` holds if and only if `0 ≤ dedekindWeilFunctional K (g ⋆ g̃)` for
every real smooth compactly supported `g` with `ĝ(0) = ĝ(1) = 0`. -/
theorem dedekindERH_iff_weilPositivity_real_pole_zero :
    DedekindERH K ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        bilatFourier (fun x ↦ (g x : ℂ)) 0 = 0 → bilatFourier (fun x ↦ (g x : ℂ)) 1 = 0 →
        0 ≤ dedekindWeilFunctional K
          (weilConv (fun x ↦ (g x : ℂ)) (weilAdjoint (fun x ↦ (g x : ℂ)))) := by
  refine ⟨fun hERH g hg hgs _ _ ↦ ?_, fun hpos ↦ ?_⟩
  · exact dedekind_weil_positivity_paperLib K hERH
      (Complex.ofRealCLM.contDiff.comp (hg.of_le (by simp))) (hgs.comp_left Complex.ofReal_zero)
  · rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
    intro ρ hρ
    refine re_eq_half_of_orderLE_real_pole_zero_nonneg (ξ := dedekindXi K)
      (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
      (by norm_num) (fun _ hz ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hz))
      (fun h0 ↦ by simpa using re_mem_Ioo_of_dedekindXi_eq_zero K h0)
      (fun h1 ↦ by simpa using re_mem_Ioo_of_dedekindXi_eq_zero K h1)
      (analyticOrderNatAt_dedekindXi_one_sub K) (fun g hg hgs hg0 hg1 ↦ ?_) hρ
    have hgc : ContDiff ℝ 2 (fun x ↦ (g x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hg.of_le (by simp))
    have hgsc : HasCompactSupport (fun x ↦ (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    rw [dedekindExplicitFormula K _ (contDiff_weilConv_weilAdjoint hgc hgsc)
      (hasCompactSupport_weilConv_weilAdjoint hgsc)]
    exact hpos g hg hgs hg0 hg1

end Dedekind

/-! ### Primitive Dirichlet `L(s, χ)` (`DirichletGRH`) and Global `GRH` -/

/-- Weil's functional for a primitive Dirichlet character `χ ≠ 1`:
`(1/2π) ∫ û(1/2 + ir) K_χ(r) dr − Σ n^{−1/2} (χ(n)Λ(n) u(log n) + conj(χ(n)Λ(n)) u(−log n))`. -/
noncomputable def dirichletWeilFunctional (χ : PrimitiveDirichletCharacter) (u : ℝ → ℂ) : ℂ :=
  dirichletArchSide χ.character u -
    primeSide (fun n ↦ χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))
      (fun n ↦ conj (χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))) u

/-- `DirichletGRH χ.character` holds if and only if every zero of the entire completion `ξ_χ` has
`Re ρ = 1/2`. -/
theorem dirichletGRH_iff_forall_re_eq_half_dirichletXi (χ : PrimitiveDirichletCharacter) :
    DirichletGRH χ.character ↔
      ∀ ρ : ℂ, (dirichletData χ.character χ.isPrimitive).entireCompletion ρ = 0 → ρ.re = 1 / 2 := by
  refine ⟨fun hGRH _ hρ ↦ re_eq_half_of_dirichletXi_eq_zero χ hGRH hρ, fun hcrit ↦ ?_⟩
  rw [DirichletCharacter.dirichletGRH_iff_mem_Ioo]
  intro s hs hstrip
  exact hcrit s ((dirichletData_entireCompletion_eq_zero_iff χ.character χ.isPrimitive
    hstrip.1).mpr hs)

/-- **Weil positivity equivalence for `L(s, χ)`**: for every primitive Dirichlet character `χ ≠ 1`
(real or complex), `DirichletGRH χ.character` holds if and only if
`0 ≤ dirichletWeilFunctional χ (u ⋆ ũ)` for all `u ∈ C²_c(ℝ, ℂ)`. -/
theorem dirichletGRH_iff_weilPositivity (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    DirichletGRH χ.character ↔
      ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        0 ≤ dirichletWeilFunctional χ (weilConv u (weilAdjoint u)) := by
  rw [dirichletGRH_iff_forall_re_eq_half_dirichletXi]
  have h := forall_re_eq_half_iff_explicitFormula_weil_positivity (dirichletExplicitFormula χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive)
    (dirichletData_hasMeromorphicContinuation χ.character
      χ.isPrimitive).differentiable_entireCompletion
    (by norm_num) fun _ hρ ↦ Ioo_subset_Icc_self
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
  simpa only [zero_add, dirichletWeilFunctional] using h

/-- **Global Weil positivity equivalence for `GRH`**: `TauCeti.GRH` (for all Dirichlet characters
of all moduli) holds if and only if Weil positivity holds for `ζ` and for every primitive
Dirichlet character `χ ≠ 1`. -/
theorem grh_iff_weilPositivity :
    TauCeti.GRH ↔
      (∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
        0 ≤ weilFunctional (weilConv u (weilAdjoint u))) ∧
      (∀ χ : PrimitiveDirichletCharacter, χ ≠ 1 →
        ∀ u : ℝ → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
          0 ≤ dirichletWeilFunctional χ (weilConv u (weilAdjoint u))) := by
  rw [← riemannHypothesis_iff_weilPositivity]
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun χ hχ ↦
    (dirichletGRH_iff_weilPositivity χ hχ).mp (hGRH.dirichletGRH χ.character)⟩, ?_⟩
  rintro ⟨hRH, hprim⟩
  rw [TauCeti.grh_iff_isPrimitive]
  intro N _ χ hχ
  by_cases h1 : χ = 1
  · subst h1
    exact (TauCeti.dirichletGRH_one_iff).mpr hRH
  · let ψ : PrimitiveDirichletCharacter := ⟨⟨N, NeZero.pos N⟩, χ, hχ⟩
    have hψ : ψ ≠ 1 := fun h ↦ h1 (ψ.character_eq_one_iff.mpr h)
    exact (dirichletGRH_iff_weilPositivity ψ hψ).mpr (hprim ψ hψ)

end TauTrack.ExplicitFormula
