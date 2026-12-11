module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Order
import TauTrack.LiCriterionGRH.Derivative
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.GeneralizedRiemannHypothesis
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import Mathlib.Tactic

/-!
# Solution: Xian-Jin Li's 1997 derivative criterion and Li's criterion for RH and GRH

Restates `Challenge.lean` word for word and proves all twelve theorems from
`TauTrack.LiCriterionGRH.Criterion`, `TauTrack.LiCriterionGRH.Derivative`, and TauCeti's Hadamard
and Dirichlet-completion libraries.
-/

@[expose] public section

namespace LiCriterionGRH

open Complex Set Filter Topology TauCeti TauCeti.LFunctions TauTrack.LiCriterionGRH
open scoped ComplexConjugate

/-- Twice Riemann's entire ξ-function: `s(s − 1) Λ₀(s) + 1`, with `ξ(0) = ξ(1) = 1`. -/
noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

/-- Entire completed `L`-function `N^{s/2} Λ(s, χ)` of a primitive Dirichlet character `χ ≠ 1`. -/
noncomputable def xiChi {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * χ.completedLFunction s

/-- **Multiplicity-weighted `n`-th Li coefficient** `Σ_ρ m_ρ · Re(1 − (1 − 1/ρ)^n)`. -/
noncomputable def liCoeff (f : ℂ → ℂ) (n : ℕ) : ℝ :=
  ∑' ρ : {ρ : ℂ // f ρ = 0}, (analyticOrderNatAt f ρ.1 : ℝ) * (1 - (1 - 1 / ρ.1) ^ n).re

/-- **Distinct-zero `n`-th Li coefficient** (Bombieri–Lagarias form)
`Σ_ρ Re(1 − (1 − 1/ρ)^n)`. -/
noncomputable def liCoeffDistinct (f : ℂ → ℂ) (n : ℕ) : ℝ :=
  ∑' ρ : {ρ : ℂ // f ρ = 0}, (1 - (1 - 1 / ρ.1) ^ n).re

/-- The Generalized Riemann Hypothesis for a single Dirichlet character `χ` modulo `N`. -/
def DirichletGRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Global Generalized Riemann Hypothesis across all moduli `N ≥ 1` and all Dirichlet characters. -/
def GlobalGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), DirichletGRH χ

/-! ### Internal bridges and Stage L1 helpers -/

private theorem xi_eq_zetaEntireCompletion : xi = zetaEntireCompletion :=
  funext fun s ↦ (zetaEntireCompletion_def s).symm

private theorem xiChi_eq_entireCompletion {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    xiChi χ = (dirichletData χ hχ).entireCompletion :=
  (dirichletData_entireCompletion_eq χ hχ hne).symm

private theorem liCoeff_eq_internal (f : ℂ → ℂ) (n : ℕ) :
    liCoeff f n = TauTrack.LiCriterionGRH.liCoeff f n := rfl

private theorem liCoeffDistinct_eq_internal (f : ℂ → ℂ) (n : ℕ) :
    liCoeffDistinct f n = TauTrack.LiCriterionGRH.liCoeffDistinct f n :=
  tsum_congr fun _ ↦ (one_mul _).symm

private theorem dirichletGRH_iff_tauCeti {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletGRH χ ↔ TauCeti.DirichletGRH χ := by
  rw [DirichletCharacter.dirichletGRH_iff_mem_Ioo]
  exact ⟨fun h s hs hioo ↦ h s hs hioo.1 hioo.2, fun h s hs h0 h1 ↦ h s hs ⟨h0, h1⟩⟩

private theorem globalGRH_iff_tauCeti : GlobalGRH ↔ TauCeti.GRH := by
  constructor
  · intro h
    rw [TauCeti.grh_iff_isPrimitive]
    intro N _ χ _
    exact (dirichletGRH_iff_tauCeti χ).mp (h N χ)
  · intro h N _ χ
    exact (dirichletGRH_iff_tauCeti χ).mpr (h.dirichletGRH χ)

private theorem re_logDeriv_Gammaℝ_two_mul_add_two_ge {N : ℕ} (hN : 1 ≤ N) :
    (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv Complex.Gammaℝ ((2 * N + 2 : ℕ) : ℂ)).re := by
  have hne : ∀ m : ℕ, ((2 * N + 2 : ℕ) : ℂ) ≠ -(2 * (m : ℂ)) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [natCast_re, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at this
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.logDeriv_Gammaℝ hne]
  have hdiv : (((2 * N + 2 : ℕ) : ℂ) / 2) = (N : ℂ) + (1 : ℝ) := by push_cast; ring
  rw [hdiv]
  have hdig := re_digamma_nat_add_ge (a := 1) one_pos hN
  simp only [sub_re, div_ofNat_re, ofReal_re]
  linarith

private theorem re_logDeriv_Gammaℝ_two_mul_add_three_ge {N : ℕ} (hN : 1 ≤ N) :
    (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv Complex.Gammaℝ (((2 * N + 2 : ℕ) : ℂ) + 1)).re := by
  have hne : ∀ m : ℕ, (((2 * N + 2 : ℕ) : ℂ) + 1) ≠ -(2 * (m : ℂ)) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul,
      sub_zero] at this
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.logDeriv_Gammaℝ hne]
  have hdiv : ((((2 * N + 2 : ℕ) : ℂ) + 1) / 2) = (N : ℂ) + ((3 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiv]
  have hdig := re_digamma_nat_add_ge (a := 3 / 2) (by norm_num) hN
  simp only [sub_re, div_ofNat_re, ofReal_re]
  linarith

private theorem exists_unbounded_logDeriv_of_log_lower {F : ℂ → ℂ} {c C : ℝ} (hc : 0 < c)
    (hFne : ∀ N : ℕ, 1 ≤ N → F ((2 * N + 2 : ℕ) : ℂ) ≠ 0)
    (hge : ∀ N : ℕ, 1 ≤ N →
      c * Real.log ((N : ℝ) + 1) - C ≤ (logDeriv F ((2 * N + 2 : ℕ) : ℂ)).re) :
    ∀ R₀ M : ℝ, ∃ σ : ℝ, R₀ < σ ∧ F σ ≠ 0 ∧ M < ‖logDeriv F σ‖ := by
  intro R₀ M
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt R₀
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.exp ((M + C) / c))
  set N : ℕ := max 1 (max N₁ N₂)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨((2 * N + 2 : ℕ) : ℝ), ?_, ?_, ?_⟩
  · have hN₁' : R₀ < (N : ℝ) := hN₁.trans_le (by exact_mod_cast hNN₁)
    push_cast; linarith
  · simpa only [Complex.ofReal_natCast] using hFne N hN1
  · have hexp_lt : Real.exp ((M + C) / c) < (N : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN₂
      linarith
    have hlog_gt : (M + C) / c < Real.log ((N : ℝ) + 1) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
    have hmul_gt : M + C < c * Real.log ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hc).mp hlog_gt
      linarith
    have hre := hge N hN1
    have hcast : (((2 * N + 2 : ℕ) : ℝ) : ℂ) = ((2 * N + 2 : ℕ) : ℂ) := Complex.ofReal_natCast _
    rw [hcast]
    exact lt_of_lt_of_le (by linarith) (hre.trans (Complex.re_le_norm _))

private theorem riemannHypothesis_iff_forall_re_eq_half_xi :
    RiemannHypothesis ↔ ∀ ρ : ℂ, zetaEntireCompletion ρ = 0 → ρ.re = 1 / 2 := by
  rw [riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero]
  simp_rw [zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero]

private theorem dirichletGRH_iff_forall_re_eq_half_xiChi {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    DirichletGRH χ ↔
      ∀ ρ : ℂ, (dirichletData χ hχ).entireCompletion ρ = 0 → ρ.re = 1 / 2 := by
  refine ⟨fun hGRH ρ hρ ↦ ?_, fun hcrit s hs h0 h1 ↦ ?_⟩
  · have hioo := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ
    have hL : χ.LFunction ρ = 0 :=
      (dirichletData_entireCompletion_eq_zero_iff χ hχ hioo.1).mp hρ
    exact hGRH ρ hL hioo.1 hioo.2
  · exact hcrit s ((dirichletData_entireCompletion_eq_zero_iff χ hχ h0).mpr hs)

/-! ### Challenge theorems proved -/

/-- `ξ` has zeros of arbitrarily large norm (in particular, infinitely many nontrivial zeros). -/
theorem unbounded_zeros_xi : ∀ R : ℝ, ∃ ρ : ℂ, xi ρ = 0 ∧ R < ‖ρ‖ := by
  rw [xi_eq_zetaEntireCompletion]
  set B : ℝ := -(logDeriv riemannZeta (2 : ℝ)).re
  refine unbounded_zeros_of_unbounded_logDeriv orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by simp [zetaEntireCompletion_zero]) ?_
  refine exists_unbounded_logDeriv_of_log_lower (c := 1 / 2)
    (C := (1 + Real.eulerMascheroniConstant + Real.log Real.pi) / 2 + B) (by norm_num)
    (fun N _ ↦ zetaEntireCompletion_ne_zero_of_one_le_re (by norm_cast; omega))
    fun N hN ↦ ?_
  set s : ℂ := ((2 * N + 2 : ℕ) : ℂ)
  have hs_re : 1 < s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hs_re2 : 2 ≤ s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs_re; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hs_re; linarith
  have hΓ : s.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
  have heq : zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ z * (z - 1) * (z.Gammaℝ * riemannZeta z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs_re] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz; linarith
    have hzΓ : z.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    rw [zetaEntireCompletion_eq_mul hz0 hz1, riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hzΓ]
  have hdΓ : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have hfun : Complex.Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
      funext Complex.Gammaℝ_def
    rw [hfun]
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s :=
      (differentiableAt_id.neg.div_const 2).const_cpow
        (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s := by
      refine (Complex.differentiableAt_Gamma _ ?_).comp s (differentiableAt_id.div_const 2)
      intro m hm
      have := congrArg Complex.re hm
      simp only [div_ofNat_re, neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.mul h2
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hlog : logDeriv zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ + logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s := by
    have hsub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by simp [logDeriv_apply]
    rw [(logDeriv_congr_nhds heq).eq_of_nhds,
      logDeriv_fun_mul (f := fun z ↦ z * (z - 1)) (g := fun z ↦ z.Gammaℝ * riemannZeta z) s
        (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓ hζ) (by fun_prop) (hdΓ.mul hdζ),
      logDeriv_fun_mul (f := fun z ↦ z) (g := fun z ↦ z - 1) s hs0 (sub_ne_zero.mpr hs1)
        (by fun_prop) (by fun_prop),
      logDeriv_fun_mul (f := Complex.Gammaℝ) (g := riemannZeta) s hΓ hζ hdΓ hdζ,
      logDeriv_id', one_div, hsub]
    ring
  rw [hlog]
  have hB : ‖logDeriv riemannZeta s‖ ≤ B := by
    have h1 := DirichletCharacter.norm_logDeriv_LFunction_le_of_le_re (1 : DirichletCharacter ℂ 1)
      (s := s) (σ := 2) (by norm_num) hs_re2
    rwa [DirichletCharacter.LFunction_modOne_eq] at h1
  have hre_ζ : -B ≤ (logDeriv riemannZeta s).re := by
    have habs : |(logDeriv riemannZeta s).re| ≤ B := (Complex.abs_re_le_norm _).trans hB
    linarith [(abs_le.mp habs).1]
  have hre_inv1 : 0 ≤ (s⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg (by simp [s]; positivity) (Complex.normSq_nonneg _)
  have hre_inv2 : 0 ≤ ((s - 1)⁻¹).re := by
    rw [Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [sub_re, one_re]; linarith
  have hdig := re_logDeriv_Gammaℝ_two_mul_add_two_ge hN
  simp only [add_re]
  linarith

/-- Absolute convergence of the multiplicity-weighted Li series for `ξ`. -/
theorem summable_liCoeff_xi (n : ℕ) :
    Summable fun ρ : {ρ : ℂ // xi ρ = 0} ↦
      (analyticOrderNatAt xi ρ.1 : ℝ) * (1 - (1 - 1 / ρ.1) ^ n).re := by
  rw [xi_eq_zetaEntireCompletion]
  exact summable_liTerm orderLE_zetaEntireCompletion differentiable_zetaEntireCompletion
    (by norm_num) (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ))
    (by simp [zetaEntireCompletion_zero]) n

/-- **Xian-Jin Li's 1997 derivative identity for `ζ` (pure real-variable form)**:
`λ_n(ξ) = (1 / (n − 1)!) · (d^n / dx^n)|_{x=1} [ x^(n − 1) · Real.log (Re (ξ x)) ]`. -/
theorem liCoeff_xi_eq_iteratedDeriv_real {n : ℕ} (hn : 1 ≤ n) :
    liCoeff xi n =
      iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (xi x).re) 1 /
        ((n - 1).factorial : ℝ) := by
  rw [liCoeff_eq_internal, xi_eq_zetaEntireCompletion]
  refine liCoeff_eq_iteratedDeriv_real_log_of_one_sub orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ))
    (by simp [zetaEntireCompletion_zero]) im_zetaEntireCompletion_ofReal
    (by rw [zetaEntireCompletion_one]; norm_num)
    (re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub differentiable_zetaEntireCompletion
      one_ne_zero fun s ↦ by rw [one_mul, zetaEntireCompletion_one_sub])
    (fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub]) hn

/-- **Li's criterion for `ζ` (multiplicity-weighted strict positivity form)**. -/
theorem riemannHypothesis_iff_li_pos :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff xi n := by
  simp_rw [liCoeff_eq_internal]
  rw [riemannHypothesis_iff_forall_re_eq_half_xi, xi_eq_zetaEntireCompletion]
  have hstrip : ∀ ρ, zetaEntireCompletion ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
  exact forall_re_eq_half_iff_liCoeff_pos orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by norm_num) hstrip (by simp [zetaEntireCompletion_zero])
    (pair_of_analyticOrderNatAt_one_sub differentiable_zetaEntireCompletion hstrip fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub])
    (by simpa only [xi_eq_zetaEntireCompletion] using unbounded_zeros_xi)

/-- **Bombieri–Lagarias distinct-zero Li criterion for `ζ`**. -/
theorem riemannHypothesis_iff_li_distinct_pos :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct xi n := by
  simp_rw [liCoeffDistinct_eq_internal]
  rw [riemannHypothesis_iff_forall_re_eq_half_xi, xi_eq_zetaEntireCompletion]
  have hstrip : ∀ ρ, zetaEntireCompletion ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
  exact forall_re_eq_half_iff_liCoeffDistinct_pos orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by norm_num) hstrip (by simp [zetaEntireCompletion_zero])
    (pair_of_analyticOrderNatAt_one_sub differentiable_zetaEntireCompletion hstrip fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub])
    (by simpa only [xi_eq_zetaEntireCompletion] using unbounded_zeros_xi)

/-- **Xian-Jin Li's 1997 Theorem 1 for `ζ` (pure real-variable derivative form)**. -/
theorem riemannHypothesis_iff_li_derivative_real_pos :
    RiemannHypothesis ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (xi x).re) 1 /
          ((n - 1).factorial : ℝ) := by
  rw [riemannHypothesis_iff_li_pos]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_xi_eq_iteratedDeriv_real hn]

/-- Every primitive Dirichlet completion `ξ_χ` (`χ ≠ 1`) has zeros of arbitrarily large norm. -/
theorem unbounded_zeros_xiChi {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    ∀ R : ℝ, ∃ ρ : ℂ, xiChi χ ρ = 0 ∧ R < ‖ρ‖ := by
  rw [xiChi_eq_entireCompletion hχ hne]
  have hdiff := (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
  have hord := dirichletData_entireCompletion_orderLE_one χ hχ
  set B : ℝ := -(logDeriv riemannZeta (2 : ℝ)).re
  set C : ℝ := -(Real.log (N : ℝ) / 2) +
    (1 + Real.eulerMascheroniConstant + Real.log Real.pi) / 2 + B
  refine unbounded_zeros_of_unbounded_logDeriv hord hdiff
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ (by simp)) ?_
  refine exists_unbounded_logDeriv_of_log_lower (c := 1 / 2) (C := C) (by norm_num)
    (fun k _ ↦ dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ (by norm_cast; omega))
    fun k hk ↦ ?_
  set s : ℂ := ((2 * k + 2 : ℕ) : ℂ)
  have hs_re : 2 ≤ s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hLne : χ.LFunction s ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by linarith)
  rw [logDeriv_dirichletData_entireCompletion χ hχ hne hLne]
  have hB : ‖logDeriv χ.LFunction s‖ ≤ B :=
    DirichletCharacter.norm_logDeriv_LFunction_le_of_le_re χ (σ := 2) (by norm_num) hs_re
  have hre_L : -B ≤ (logDeriv χ.LFunction s).re := by
    have habs : |(logDeriv χ.LFunction s).re| ≤ B := (Complex.abs_re_le_norm _).trans hB
    linarith [(abs_le.mp habs).1]
  have hgam : (Real.log ((k : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv χ.gammaFactor s).re := by
    rcases χ.even_or_odd with he | ho
    · rw [he.logDeriv_gammaFactor]; exact re_logDeriv_Gammaℝ_two_mul_add_two_ge hk
    · rw [ho.logDeriv_gammaFactor]; exact re_logDeriv_Gammaℝ_two_mul_add_three_ge hk
  simp only [add_re, div_ofNat_re, ofReal_re, C]
  linarith

/-- Absolute convergence of the multiplicity-weighted Li series for every primitive `ξ_χ`. -/
theorem summable_liCoeff_xiChi {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (n : ℕ) :
    Summable fun ρ : {ρ : ℂ // xiChi χ ρ = 0} ↦
      (analyticOrderNatAt (xiChi χ) ρ.1 : ℝ) * (1 - (1 - 1 / ρ.1) ^ n).re := by
  rw [xiChi_eq_entireCompletion hχ hne]
  exact summable_liTerm (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion (by norm_num)
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ))
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ (by simp)) n

/-- **Xian-Jin Li's 1997 derivative identity for every primitive Dirichlet `L(s, χ)` (`χ ≠ 1`,
real or complex)**. -/
theorem liCoeff_xiChi_eq_re_iteratedDeriv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    liCoeff (xiChi χ) n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (xiChi χ s / xiChi χ 1)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  rw [liCoeff_eq_internal, xiChi_eq_entireCompletion hχ hne]
  have hdiff := (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
  refine liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub_conj
    (dirichletData_entireCompletion_orderLE_one χ hχ) hdiff
    (fun _ hρ ↦ Ioo_subset_Icc_self
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ))
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ (by simp))
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ (by simp))
    (by
      have h01 := congrArg Complex.re (logDeriv_dirichletData_entireCompletion_one_sub_conj χ hχ 1)
      simp only [map_one, sub_self, neg_re, conj_re] at h01
      linarith)
    (fun ρ ↦ by
      rw [analyticOrderNatAt, analyticOrderNatAt,
        analyticOrderAt_dirichletData_entireCompletion_one_sub_conj]) hn

/-- **Generalized Li's criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, real or complex)**. -/
theorem dirichletGRH_iff_li_pos {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    DirichletGRH χ ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff (xiChi χ) n := by
  simp_rw [liCoeff_eq_internal]
  rw [dirichletGRH_iff_forall_re_eq_half_xiChi hχ, xiChi_eq_entireCompletion hχ hne]
  have hdiff := (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
  have hstrip : ∀ ρ, (dirichletData χ hχ).entireCompletion ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ)
  exact forall_re_eq_half_iff_liCoeff_pos (dirichletData_entireCompletion_orderLE_one χ hχ)
    hdiff (by norm_num) hstrip
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj hdiff hstrip fun ρ ↦ by
      rw [analyticOrderNatAt, analyticOrderNatAt,
        analyticOrderAt_dirichletData_entireCompletion_one_sub_conj])
    (by simpa only [xiChi_eq_entireCompletion hχ hne] using unbounded_zeros_xiChi hχ hne)

/-- **Xian-Jin Li's 1997 derivative criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, real or
complex)**. -/
theorem dirichletGRH_iff_li_derivative_pos {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    DirichletGRH χ ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (xiChi χ s / xiChi χ 1)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  rw [dirichletGRH_iff_li_pos hχ hne]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_xiChi_eq_re_iteratedDeriv hχ hne hn]

/-- **Global Li 1997 derivative criterion for `GlobalGRH`**: GRH across all moduli `N ≥ 1` and all
Dirichlet characters holds iff Li's 1997 derivative positivity holds for `ζ` and for every
primitive Dirichlet character `χ ≠ 1`. -/
theorem globalGRH_iff_li_derivative_pos :
    GlobalGRH ↔
      (∀ n : ℕ, 1 ≤ n →
        0 < iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (xi x).re) 1 /
          ((n - 1).factorial : ℝ)) ∧
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
        ∀ n : ℕ, 1 ≤ n →
          0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (xiChi χ s / xiChi χ 1)) 1 /
            ((n - 1).factorial : ℂ)).re) := by
  rw [globalGRH_iff_tauCeti, ← riemannHypothesis_iff_li_derivative_real_pos]
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun N _ χ hχ hne ↦
    (dirichletGRH_iff_li_derivative_pos hχ hne).mp
      ((dirichletGRH_iff_tauCeti χ).mpr (hGRH.dirichletGRH χ))⟩, ?_⟩
  rintro ⟨hRH, hprim⟩
  rw [TauCeti.grh_iff_isPrimitive]
  intro N _ χ hχ
  by_cases h1 : χ = 1
  · subst h1
    exact (TauCeti.dirichletGRH_one_iff).mpr hRH
  · exact (dirichletGRH_iff_tauCeti χ).mp
      ((dirichletGRH_iff_li_derivative_pos hχ h1).mpr (hprim N χ hχ h1))

end LiCriterionGRH
