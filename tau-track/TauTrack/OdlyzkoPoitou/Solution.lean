module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Basic
import TauTrack.ExplicitFormula.BarnerRealSpace
import TauTrack.ExplicitFormula.SechPositivity
import TauCeti.NumberTheory.NumberField.Discriminant.Tower
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Solution: Odlyzko–Poitou discriminant lower bounds and finiteness of unramified towers

Proves all thirteen statements in `TauTrack.OdlyzkoPoitou.Challenge` from the unconditional
real-space Barner–Weil explicit formula for Dedekind zeta functions
(`TauTrack.ExplicitFormula.BarnerRealSpace`) and the critical-strip `sech` test family
(`TauTrack.ExplicitFormula.SechPositivity`).
-/

@[expose] public section

namespace OdlyzkoPoitou

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace Real Set
  TauCeti TauCeti.LFunctions TauCeti.NumberField TauTrack.ExplicitFormula IsDedekindDomain
open scoped Topology ContDiff

/-- The root discriminant `|d_K|^{1 / [K : ℚ]}` of a number field `K`. -/
noncomputable def rootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  |(NumberField.discr K : ℝ)| ^ (Module.finrank ℚ K : ℝ)⁻¹

/-- The Extended Riemann Hypothesis for a number field `K`: Mathlib's `NumberField.dedekindZeta K`
admits an analytic continuation to `ℂ \ {1}` whose zeros in `0 < Re s < 1` all lie on `Re s = 1/2`.
-/
def DedekindERH (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, f s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-! ### Internal bridges and constants -/

private theorem rootDiscr_eq_tauCeti (K : Type*) [Field K] [NumberField K] :
    rootDiscr K = NumberField.rootDiscr K := by
  rw [rootDiscr, NumberField.rootDiscr_def, Int.cast_abs]

private theorem log_rootDiscr_eq (K : Type*) [Field K] [NumberField K] :
    Real.log (rootDiscr K) = Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) := by
  have hd_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [rootDiscr, Real.log_rpow hd_pos, div_eq_mul_inv, mul_comm]

private theorem one_le_rootDiscr' (K : Type*) [Field K] [NumberField K] : 1 ≤ rootDiscr K := by
  rw [rootDiscr_eq_tauCeti]
  exact one_le_rootDiscr K

private theorem eq_dedekindZetaC_of_continuation (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ} (hdiff : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s)
    (heq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s)
    {s : ℂ} (hs : s ≠ 1) : f s = dedekindZetaC K s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hdiffOn : DifferentiableOn ℂ f {(1 : ℂ)}ᶜ :=
    fun z hz ↦ (hdiff z hz).differentiableWithinAt
  have hanF : AnalyticOnNhd ℂ f {(1 : ℂ)}ᶜ := hdiffOn.analyticOnNhd hopen
  have hanZ : AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ :=
    fun z hz ↦ analyticAt_dedekindZetaC K hz
  have h2 : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have hev : f =ᶠ[nhds (2 : ℂ)] dedekindZetaC K := by
    have hnhd : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnhd] with z hz
    rw [heq z hz, dedekindZetaC_eq_dedekindZeta K hz]
  exact hanF.eqOn_of_preconnected_of_eventuallyEq hanZ hconn h2 hev hs

private theorem tauCeti_dedekindERH_of_dedekindERH (K : Type*) [Field K] [NumberField K]
    (hERH : DedekindERH K) : TauCeti.DedekindERH K := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  rcases hERH with ⟨f, hdiff, heq, hzeros⟩
  intro ρ hρ
  have hstrip := re_mem_Ioo_of_dedekindXi_eq_zero K hρ
  have h0 : ρ ≠ 0 := fun h ↦ by
    have := hstrip.1; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
  have h1 : ρ ≠ 1 := fun h ↦ by
    have := hstrip.2; rw [h, Complex.one_re] at this; exact lt_irrefl 1 this
  have hΛ0 : completedDedekindZeta K ρ = 0 := by
    have hξ : dedekindXi K ρ = ρ * (ρ - 1) * completedDedekindZeta K ρ := by
      rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1]
    rw [hξ] at hρ
    exact (mul_eq_zero.mp hρ).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have hζ0 : dedekindZetaC K ρ = 0 := by
    rw [dedekindZetaC_eq_mul_completedDedekindZeta K h0 h1, hΛ0, mul_zero]
  rw [← eq_dedekindZetaC_of_continuation K hdiff heq h1] at hζ0
  exact hzeros ρ hζ0 hstrip.1 hstrip.2

private theorem exp_half_gt : (164 / 100 : ℝ) < Real.exp (1 / 2) := by
  have h1 := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

private theorem exp_three_halves_gt : (448 / 100 : ℝ) < Real.exp (3 / 2) := by
  have h1 := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

private theorem twenty_lt_odlyzkoComplex :
    (20 : ℝ) < 4 * Real.pi * Real.exp Real.eulerMascheroniConstant := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp : (164 / 100 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    exp_half_gt.trans (Real.exp_strictMono Real.one_half_lt_eulerMascheroniConstant)
  nlinarith

private theorem fiftysix_lt_odlyzkoReal :
    (56 : ℝ) < 4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1) := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp : (448 / 100 : ℝ) < Real.exp (Real.eulerMascheroniConstant + 1) :=
    exp_three_halves_gt.trans
      (Real.exp_strictMono (by linarith [Real.one_half_lt_eulerMascheroniConstant]))
  nlinarith

private theorem tendsto_barnerReal_odlyzkoKernel :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanReal (odlyzkoKernel T)) atTop
      (𝓝 (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1)) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanReal (odlyzkoKernel T) =
        (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (t / 2) * (odlyzkoKernel T t + odlyzkoKernel T (-t)) -
              2 * odlyzkoKernel T 0) / (Real.exp t - Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanReal
    rw [odlyzkoKernel_zero hT, mul_one]
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  simpa [add_assoc] using
    tendsto_barnerReal_integral_odlyzkoKernel.const_add
      (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant)

private theorem tendsto_barnerComplex_odlyzkoKernel :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanComplexReal (odlyzkoKernel T)) atTop
      (𝓝 (2 * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant))) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanComplexReal (odlyzkoKernel T) =
        2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (odlyzkoKernel T t + odlyzkoKernel T (-t) - 2 * odlyzkoKernel T 0) /
              (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanComplexReal
    rw [odlyzkoKernel_zero hT, mul_one]
  have hlog8 : Real.log (8 * Real.pi) = Real.log 2 + Real.log (4 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 2 * (4 * Real.pi) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  have hlim : 2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) + -(2 * Real.log 2) =
      2 * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) := by
    rw [hlog8]; ring
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  rw [← hlim]
  exact tendsto_barnerComplex_integral_odlyzkoKernel.const_add _

private theorem tendsto_barnerReal_odlyzkoBump :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanReal (odlyzkoBump T)) atTop
      (𝓝 (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2)) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanReal (odlyzkoBump T) =
        (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (t / 2) * (odlyzkoBump T t + odlyzkoBump T (-t)) -
              2 * odlyzkoBump T 0) / (Real.exp t - Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanReal
    rw [odlyzkoBump_zero hT, mul_one]
  have hlog8 : Real.log (8 * Real.pi) = Real.log 2 + Real.log (4 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 2 * (4 * Real.pi) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  have hlim : (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) +
      (Real.log 2 + Real.pi / 2) =
      Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 := by
    rw [hlog8]; ring
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  rw [← hlim]
  exact tendsto_barnerReal_integral_odlyzkoBump.const_add _

private theorem tendsto_barnerComplex_odlyzkoBump :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanComplexReal (odlyzkoBump T)) atTop
      (𝓝 (2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant))) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanComplexReal (odlyzkoBump T) =
        2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (odlyzkoBump T t + odlyzkoBump T (-t) - 2 * odlyzkoBump T 0) /
              (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanComplexReal
    rw [odlyzkoBump_zero hT, mul_one]
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  simpa using tendsto_barnerComplex_integral_odlyzkoBump.const_add
    (2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant))

/-! ### Unconditional Odlyzko–Poitou theorems -/

/-- **Unconditional Odlyzko–Poitou (1975/1977) logarithmic discriminant lower bound**. -/
theorem odlyzko_poitou_log_discr {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K],
      (NumberField.InfinitePlace.nrRealPlaces K : ℝ) *
          (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - ε) +
        2 * (NumberField.InfinitePlace.nrComplexPlaces K : ℝ) *
          (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε) - C ≤
          Real.log |(NumberField.discr K : ℝ)| := by
  have hR := tendsto_barnerReal_odlyzkoKernel.eventually
    (Ioi_mem_nhds (sub_lt_self _ hε))
  have hC := tendsto_barnerComplex_odlyzkoKernel.eventually
    (Ioi_mem_nhds (show 2 * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε) <
      2 * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) by linarith))
  obtain ⟨T, hTpos, hTR, hTC⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hR.and hC)).exists
  refine ⟨(bilatFourier (fun x ↦ (odlyzkoKernel T x : ℂ)) 0 +
      bilatFourier (fun x ↦ (odlyzkoKernel T x : ℂ)) 1).re, fun K _ _ ↦ ?_⟩
  have hmaster := dedekind_odlyzko_master_ineq K
    ((contDiff_odlyzkoKernel hTpos).of_le (by simp))
    (hasCompactSupport_odlyzkoKernel hTpos)
    (odlyzkoKernel_nonneg hTpos)
    (odlyzkoKernel_zero hTpos)
    fun ρ hρ ↦ by
      have hstrip := re_mem_Ioo_of_dedekindXi_eq_zero K hρ
      exact re_bilatFourier_odlyzkoKernel_nonneg hTpos hstrip.1 hstrip.2
  have h1 : (nrRealPlaces K : ℝ) *
      (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - ε) ≤
      (nrRealPlaces K : ℝ) * barnerArchimedeanReal (odlyzkoKernel T) :=
    mul_le_mul_of_nonneg_left hTR.le (Nat.cast_nonneg _)
  have h2 : 2 * (nrComplexPlaces K : ℝ) *
      (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε) ≤
      (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal (odlyzkoKernel T) := by
    have := mul_le_mul_of_nonneg_left hTC.le (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K))
    linarith
  linarith

/-- **Unconditional Odlyzko–Poitou root-discriminant lower bound (signature-weighted)**. -/
theorem odlyzko_poitou_rootDiscr {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K],
      Real.exp (-C / (Module.finrank ℚ K : ℝ)) *
          (4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1) * Real.exp (-ε)) ^
            ((NumberField.InfinitePlace.nrRealPlaces K : ℝ) / (Module.finrank ℚ K : ℝ)) *
          (4 * Real.pi * Real.exp Real.eulerMascheroniConstant * Real.exp (-ε)) ^
            ((2 * NumberField.InfinitePlace.nrComplexPlaces K : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
        rootDiscr K := by
  obtain ⟨C, hC⟩ := odlyzko_poitou_log_discr hε
  refine ⟨C, fun K _ _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hrd_pos : 0 < rootDiscr K := zero_lt_one.trans_le (one_le_rootDiscr' K)
  have hR_pos : 0 < 4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1) * Real.exp (-ε) :=
    by positivity
  have hC_pos : 0 < 4 * Real.pi * Real.exp Real.eulerMascheroniConstant * Real.exp (-ε) :=
    by positivity
  have hlhs_pos : 0 < Real.exp (-C / (finrank ℚ K : ℝ)) *
      (4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1) * Real.exp (-ε)) ^
        ((nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
      (4 * Real.pi * Real.exp Real.eulerMascheroniConstant * Real.exp (-ε)) ^
        ((2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _))
      (Real.rpow_pos_of_pos hC_pos _)
  rw [← Real.log_le_log_iff hlhs_pos hrd_pos, log_rootDiscr_eq,
    Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _)).ne'
      (Real.rpow_pos_of_pos hC_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hR_pos _).ne', Real.log_exp,
    Real.log_rpow hR_pos, Real.log_rpow hC_pos,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp]
  have hbound := hC K
  rw [le_div_iff₀ hn_pos]
  have heq : (-C / (finrank ℚ K : ℝ) +
      (nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ) *
        (Real.log (4 * Real.pi) + (Real.eulerMascheroniConstant + 1) + -ε) +
      (2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ) *
        (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + -ε)) *
      (finrank ℚ K : ℝ) =
      (nrRealPlaces K : ℝ) * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - ε) +
        2 * (nrComplexPlaces K : ℝ) *
          (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε) - C := by
    field_simp
    ring
  linarith

/-- **Unconditional Odlyzko–Poitou degree bound (signature-free, `B < 4π e^γ ≈ 22.38`)**. -/
theorem exists_finrank_le_of_rootDiscr_lt {B : ℝ}
    (hB : B < 4 * Real.pi * Real.exp Real.eulerMascheroniConstant) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K],
      rootDiscr K ≤ B → Module.finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ hle ↦ ?_⟩
    exfalso; linarith [one_le_rootDiscr' K]
  push Not at hBpos
  have hlog : Real.log (4 * Real.pi * Real.exp Real.eulerMascheroniConstant) =
      Real.log (4 * Real.pi) + Real.eulerMascheroniConstant := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hgap : 0 < Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - Real.log B := by
    rw [← hlog, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_poitou_log_discr hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hlogB : Real.log |(NumberField.discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr' K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hsig : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  have hlow := hC K
  have hmono : (finrank ℚ K : ℝ) * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε) -
      C ≤
      (nrRealPlaces K : ℝ) * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - ε) +
        2 * (nrComplexPlaces K : ℝ) *
          (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε) - C := by
    rw [← hsig]
    nlinarith [Nat.cast_nonneg (α := ℝ) (nrRealPlaces K)]
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : Real.log (4 * Real.pi) + Real.eulerMascheroniConstant - ε - Real.log B = ε := by
      dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-- **Unconditional Odlyzko–Poitou degree bound (totally real, `B < 4π e^{1 + γ} ≈ 60.84`)**. -/
theorem exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt {B : ℝ}
    (hB : B < 4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1)) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      rootDiscr K ≤ B → Module.finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ _ hle ↦ ?_⟩
    exfalso; linarith [one_le_rootDiscr' K]
  push Not at hBpos
  have hlog : Real.log (4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1)) =
      Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hgap : 0 < Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - Real.log B := by
    rw [← hlog, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_poitou_log_discr hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ _ hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hlogB : Real.log |(NumberField.discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr' K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hr2 : nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr1 : (nrRealPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    have := card_add_two_mul_card_eq_rank K
    rw [hr2] at this
    exact_mod_cast (by omega : nrRealPlaces K = finrank ℚ K)
  have hlow := hC K
  rw [hr2, hr1] at hlow
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlow
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1 - ε - Real.log B = ε := by
      dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-- **Concrete unconditional degree bound**: every number field with `rootDiscr K ≤ 20` has
uniformly bounded degree over `ℚ`. -/
theorem exists_finrank_le_of_rootDiscr_le_twenty :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K],
      rootDiscr K ≤ 20 → Module.finrank ℚ K ≤ N :=
  exists_finrank_le_of_rootDiscr_lt twenty_lt_odlyzkoComplex

/-- **Concrete unconditional totally-real degree bound**: every totally real number field with
`rootDiscr K ≤ 56` has uniformly bounded degree over `ℚ`. -/
theorem exists_finrank_le_of_isTotallyReal_of_rootDiscr_le_fiftysix :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      rootDiscr K ≤ 56 → Module.finrank ℚ K ≤ N :=
  exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt fiftysix_lt_odlyzkoReal

/-! ### Conditional Odlyzko–Serre theorems under ERH -/

/-- **Conditional Odlyzko–Serre (1975/1977) ERH logarithmic discriminant lower bound**. -/
theorem odlyzko_serre_log_discr_of_erh {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K], DedekindERH K →
      (NumberField.InfinitePlace.nrRealPlaces K : ℝ) *
          (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - ε) +
        2 * (NumberField.InfinitePlace.nrComplexPlaces K : ℝ) *
          (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε) - C ≤
          Real.log |(NumberField.discr K : ℝ)| := by
  have hR := tendsto_barnerReal_odlyzkoBump.eventually
    (Ioi_mem_nhds (sub_lt_self _ hε))
  have hC := tendsto_barnerComplex_odlyzkoBump.eventually
    (Ioi_mem_nhds (show 2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε) <
      2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) by linarith))
  obtain ⟨T, hTpos, hTR, hTC⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hR.and hC)).exists
  refine ⟨(bilatFourier (fun x ↦ (odlyzkoBump T x : ℂ)) 0 +
      bilatFourier (fun x ↦ (odlyzkoBump T x : ℂ)) 1).re, fun K _ _ hERH ↦ ?_⟩
  have hERH' := tauCeti_dedekindERH_of_dedekindERH K hERH
  have hmaster := dedekind_odlyzko_master_ineq K
    ((contDiff_odlyzkoBump hTpos).of_le (by simp))
    (hasCompactSupport_odlyzkoBump hTpos)
    (odlyzkoBump_nonneg hTpos)
    (odlyzkoBump_zero hTpos)
    fun ρ hρ ↦ by
      have hre : ρ.re = 1 / 2 := re_eq_half_of_dedekindXi_eq_zero K hERH' hρ
      exact re_bilatFourier_realWeilConv_nonneg_of_re_eq_half
        (contDiff_odlyzkoSeed T).continuous (hasCompactSupport_odlyzkoSeed hTpos) hre
  have h1 : (nrRealPlaces K : ℝ) *
      (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - ε) ≤
      (nrRealPlaces K : ℝ) * barnerArchimedeanReal (odlyzkoBump T) :=
    mul_le_mul_of_nonneg_left hTR.le (Nat.cast_nonneg _)
  have h2 : 2 * (nrComplexPlaces K : ℝ) *
      (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε) ≤
      (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal (odlyzkoBump T) := by
    have := mul_le_mul_of_nonneg_left hTC.le (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K))
    linarith
  linarith

/-- **Conditional Odlyzko–Serre ERH root-discriminant lower bound (signature-weighted)**. -/
theorem odlyzko_serre_rootDiscr_of_erh {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K], DedekindERH K →
      Real.exp (-C / (Module.finrank ℚ K : ℝ)) *
          (8 * Real.pi * Real.exp (Real.eulerMascheroniConstant + Real.pi / 2) * Real.exp (-ε)) ^
            ((NumberField.InfinitePlace.nrRealPlaces K : ℝ) / (Module.finrank ℚ K : ℝ)) *
          (8 * Real.pi * Real.exp Real.eulerMascheroniConstant * Real.exp (-ε)) ^
            ((2 * NumberField.InfinitePlace.nrComplexPlaces K : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
        rootDiscr K := by
  obtain ⟨C, hC⟩ := odlyzko_serre_log_discr_of_erh hε
  refine ⟨C, fun K _ _ hERH ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hrd_pos : 0 < rootDiscr K := zero_lt_one.trans_le (one_le_rootDiscr' K)
  have hR_pos : 0 < 8 * Real.pi * Real.exp (Real.eulerMascheroniConstant + Real.pi / 2) *
      Real.exp (-ε) := by positivity
  have hC_pos : 0 < 8 * Real.pi * Real.exp Real.eulerMascheroniConstant * Real.exp (-ε) :=
    by positivity
  have hlhs_pos : 0 < Real.exp (-C / (finrank ℚ K : ℝ)) *
      (8 * Real.pi * Real.exp (Real.eulerMascheroniConstant + Real.pi / 2) * Real.exp (-ε)) ^
        ((nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
      (8 * Real.pi * Real.exp Real.eulerMascheroniConstant * Real.exp (-ε)) ^
        ((2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _))
      (Real.rpow_pos_of_pos hC_pos _)
  rw [← Real.log_le_log_iff hlhs_pos hrd_pos, log_rootDiscr_eq,
    Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _)).ne'
      (Real.rpow_pos_of_pos hC_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hR_pos _).ne', Real.log_exp,
    Real.log_rpow hR_pos, Real.log_rpow hC_pos,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp]
  have hbound := hC K hERH
  rw [le_div_iff₀ hn_pos]
  have heq : (-C / (finrank ℚ K : ℝ) +
      (nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ) *
        (Real.log (8 * Real.pi) + (Real.eulerMascheroniConstant + Real.pi / 2) + -ε) +
      (2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ) *
        (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + -ε)) *
      (finrank ℚ K : ℝ) =
      (nrRealPlaces K : ℝ) *
          (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - ε) +
        2 * (nrComplexPlaces K : ℝ) *
          (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε) - C := by
    field_simp
    ring
  linarith

/-- **ERH Odlyzko–Serre degree bound (signature-free, `B < 8π e^γ ≈ 44.76`)**. -/
theorem exists_finrank_le_of_rootDiscr_lt_of_erh {B : ℝ}
    (hB : B < 8 * Real.pi * Real.exp Real.eulerMascheroniConstant) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K],
      DedekindERH K → rootDiscr K ≤ B → Module.finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ _ hle ↦ ?_⟩
    exfalso; linarith [one_le_rootDiscr' K]
  push Not at hBpos
  have hlog : Real.log (8 * Real.pi * Real.exp Real.eulerMascheroniConstant) =
      Real.log (8 * Real.pi) + Real.eulerMascheroniConstant := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hgap : 0 < Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - Real.log B := by
    rw [← hlog, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_serre_log_discr_of_erh hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ hERH hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hlogB : Real.log |(NumberField.discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr' K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hsig : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  have hlow := hC K hERH
  have hmono : (finrank ℚ K : ℝ) * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε) -
      C ≤
      (nrRealPlaces K : ℝ) *
          (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - ε) +
        2 * (nrComplexPlaces K : ℝ) *
          (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε) - C := by
    rw [← hsig]
    nlinarith [Nat.cast_nonneg (α := ℝ) (nrRealPlaces K), Real.pi_pos]
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : Real.log (8 * Real.pi) + Real.eulerMascheroniConstant - ε - Real.log B = ε := by
      dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-- **ERH Odlyzko–Serre degree bound (totally real, `B < 8π e^{γ + π/2} ≈ 215.33`)**. -/
theorem exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt_of_erh {B : ℝ}
    (hB : B < 8 * Real.pi * Real.exp (Real.eulerMascheroniConstant + Real.pi / 2)) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      DedekindERH K → rootDiscr K ≤ B → Module.finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ _ _ hle ↦ ?_⟩
    exfalso; linarith [one_le_rootDiscr' K]
  push Not at hBpos
  have hlog : Real.log (8 * Real.pi * Real.exp (Real.eulerMascheroniConstant + Real.pi / 2)) =
      Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hgap :
      0 < Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - Real.log B := by
    rw [← hlog, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_serre_log_discr_of_erh hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ _ hERH hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hlogB : Real.log |(NumberField.discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr' K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hr2 : nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr1 : (nrRealPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    have := card_add_two_mul_card_eq_rank K
    rw [hr2] at this
    exact_mod_cast (by omega : nrRealPlaces K = finrank ℚ K)
  have hlow := hC K hERH
  rw [hr2, hr1] at hlow
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlow
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2 - ε -
        Real.log B = ε := by
      dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-! ### Unramified extensions and finiteness of unramified towers -/

private theorem differentIdeal_eq_top_of_isUnramifiedAt (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal (differentIdeal (𝓞 K) (𝓞 L)) hne
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPbot : P ≠ ⊥ := by
    intro hbot
    rw [hbot] at hle
    exact differentIdeal_ne_bot (le_bot_iff.mp hle)
  have hdvd : P ∣ differentIdeal (𝓞 K) (𝓞 L) := Ideal.dvd_iff_le.mpr hle
  have hnotdvd : ¬ P ∣ differentIdeal (𝓞 K) (𝓞 L) :=
    (not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L) (P := P)).mpr (hur ⟨P, hPprime, hPbot⟩)
  exact hnotdvd hdvd

/-- **Root-discriminant invariance in unramified extensions**: if every finite prime of `L` is
unramified over `K`, then `rootDiscr L = rootDiscr K`. -/
theorem rootDiscr_eq_of_isUnramifiedAt (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (hur : ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L),
      Algebra.IsUnramifiedAt (NumberField.RingOfIntegers K) w.asIdeal) :
    rootDiscr L = rootDiscr K := by
  rw [rootDiscr_eq_tauCeti L, rootDiscr_eq_tauCeti K,
    rootDiscr_eq_mul_rpow_absNorm_differentIdeal K L,
    differentIdeal_eq_top_of_isUnramifiedAt K L hur, Ideal.absNorm_top]
  simp

private theorem tower_stabilizes_of_finrank_bdd {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (E : ℕ → IntermediateField K Ω) (hmono : Monotone E)
    (hfin : ∀ n : ℕ, FiniteDimensional K (E n))
    {N : ℕ} (hbdd : ∀ n : ℕ, finrank ℚ (E n) ≤ N) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → E n = E n₀ := by
  have hfin_deg : ∀ n : ℕ, finrank K (E n) ≤ N := fun n ↦ by
    have hmul := Module.finrank_mul_finrank ℚ K (E n)
    have hpos : 0 < finrank ℚ K := finrank_pos
    have hb := hbdd n
    nlinarith
  have hdeg_mono : Monotone (fun n ↦ finrank K (E n)) := fun a b hab ↦ by
    have _ := hfin b
    exact Submodule.finrank_mono (show (E a).toSubmodule ≤ (E b).toSubmodule from hmono hab)
  have hrange : (Set.range (fun n ↦ finrank K (E n))).Finite :=
    (Set.finite_Iic N).subset (by rintro _ ⟨n, rfl⟩; exact hfin_deg n)
  obtain ⟨m, ⟨n₀, hn₀⟩, hmax⟩ := hrange.exists_maximal ⟨_, ⟨0, rfl⟩⟩
  dsimp only at hn₀
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hle : E n₀ ≤ E n := hmono hn
  have hfeq : finrank K (E n₀) = finrank K (E n) := by
    have h1 : finrank K (E n₀) ≤ finrank K (E n) := hdeg_mono hn
    have h2 : finrank K (E n) ≤ finrank K (E n₀) := by
      rw [hn₀]
      exact hmax ⟨n, rfl⟩ (hn₀ ▸ h1)
    omega
  apply le_antisymm _ hle
  intro x hx
  have _ := hfin n
  have hsub : (E n₀).toSubmodule ≤ (E n).toSubmodule := hle
  have htop := Submodule.eq_of_le_of_finrank_eq hsub hfeq
  exact (SetLike.ext_iff.mp htop x).mpr hx

/-- **Finiteness of unramified towers (unconditional, signature-free)**: if `rootDiscr K < 4π e^γ`
(`≈ 22.38`), then every ascending chain of finite extensions of `K` unramified at all finite primes
stabilizes in finitely many steps. -/
theorem unramified_tower_stabilizes_of_rootDiscr_lt (K Ω : Type*) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω]
    (hK : rootDiscr K < 4 * Real.pi * Real.exp Real.eulerMascheroniConstant)
    (E : ℕ → IntermediateField K Ω) (hmono : Monotone E)
    (hfin : ∀ n : ℕ, FiniteDimensional K (E n))
    (hur : ∀ n : ℕ,
      letI : NumberField (E n) := NumberField.of_module_finite K (E n)
      ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (E n)),
        Algebra.IsUnramifiedAt (NumberField.RingOfIntegers K) w.asIdeal) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → E n = E n₀ := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_rootDiscr_lt hK
  refine tower_stabilizes_of_finrank_bdd E hmono hfin (N := N) fun n ↦ ?_
  have _ : FiniteDimensional K (E n) := hfin n
  have _ : NumberField (E n) := NumberField.of_module_finite K (E n)
  exact hN (E n) (by rw [rootDiscr_eq_of_isUnramifiedAt K (E n) (hur n)])

/-- **Finiteness of totally real unramified towers (unconditional)**: if `K` is totally real with
`rootDiscr K < 4π e^{1 + γ}` (`≈ 60.84`), then every ascending chain of finite totally real
extensions of `K` unramified at all finite primes stabilizes in finitely many steps. -/
theorem unramified_totallyReal_tower_stabilizes_of_rootDiscr_lt (K Ω : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] [Field Ω] [Algebra K Ω]
    (hK : rootDiscr K < 4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1))
    (E : ℕ → IntermediateField K Ω) (hmono : Monotone E)
    (hfin : ∀ n : ℕ, FiniteDimensional K (E n))
    (hreal : ∀ n : ℕ, NumberField.IsTotallyReal (E n))
    (hur : ∀ n : ℕ,
      letI : NumberField (E n) := NumberField.of_module_finite K (E n)
      ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (E n)),
        Algebra.IsUnramifiedAt (NumberField.RingOfIntegers K) w.asIdeal) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → E n = E n₀ := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt hK
  refine tower_stabilizes_of_finrank_bdd E hmono hfin (N := N) fun n ↦ ?_
  have _ : FiniteDimensional K (E n) := hfin n
  have _ : NumberField (E n) := NumberField.of_module_finite K (E n)
  have _ : NumberField.IsTotallyReal (E n) := hreal n
  exact hN (E n) (by rw [rootDiscr_eq_of_isUnramifiedAt K (E n) (hur n)])

end OdlyzkoPoitou
