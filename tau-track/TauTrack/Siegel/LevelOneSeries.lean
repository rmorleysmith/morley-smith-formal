module

public import TauTrack.Siegel.JacobiUnique
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Level-one `q`-series with an `S`-law are cusp forms

For `b : ℤ → ℂ` vanishing at `n ≤ 0` and absolutely summable against `e^{−2πny}` at every height
`y > 0`, the series `g(τ) = Σ_n b(n) e^{2πinτ}` (`qser`) is holomorphic on `ℍ`, periodic and zero
at `i∞`. If moreover `g(−1/τ) = τ^k g(τ)`, it is a cusp form of weight `k` for `SL(2, ℤ)`
(`cuspFormOfQSeries`, by Mathlib's `slash_action_generators_SL2Z`). Mathlib's dimension formula then
gives:

* `qser_coeff_eq_zero_of_ten`: at weight `10`, `b = 0` (`S₁₀ = 0`).
* `qser_coeff_eq_zero_of_twelve`: at weight `12`, `b(1) = 0` forces `b = 0` (`S₁₂ = ℂΔ`, and the
  coefficient of `q` in `Δ` is `1`).
* `coef_eq_of_hasSum_one`: the coefficients of such a series are unique (from the two-variable
  `coef_eq_of_hasSum_two`, with the series put at `r = 0`).
-/

@[expose] public section

open Complex ModularForm Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-- `Σ_n b(n) e^{2πinτ}`. -/
noncomputable def qser (b : ℤ → ℂ) (τ : ℂ) : ℂ := ∑' n : ℤ, b n * cexp (2 * π * I * (n * τ))

/-- Absolute summability at every height. -/
def QSummable (b : ℤ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → Summable fun n : ℤ ↦ ‖b n‖ * Real.exp (-(2 * π * n * y))

theorem norm_cexp_qn (n : ℤ) (τ : ℂ) :
    ‖cexp (2 * π * I * (n * τ))‖ = Real.exp (-(2 * π * n * τ.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem norm_term_le {b : ℤ → ℂ} (hb0 : ∀ n ≤ 0, b n = 0) {y : ℝ} {τ : ℂ} (hy : y ≤ τ.im) (n : ℤ) :
    ‖b n * cexp (2 * π * I * (n * τ))‖ ≤ ‖b n‖ * Real.exp (-(2 * π * n * y)) := by
  rw [norm_mul, norm_cexp_qn]
  by_cases hn : n ≤ 0
  · rw [hb0 n hn]; simp
  push Not at hn
  gcongr

theorem summable_qser {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {τ : ℂ}
    (hτ : 0 < τ.im) : Summable fun n : ℤ ↦ b n * cexp (2 * π * I * (n * τ)) :=
  Summable.of_norm_bounded (hb τ.im hτ) fun n ↦ norm_term_le hb0 le_rfl n

theorem hasSum_qser {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {τ : ℂ}
    (hτ : 0 < τ.im) : HasSum (fun n : ℤ ↦ b n * cexp (2 * π * I * (n * τ))) (qser b τ) :=
  (summable_qser hb hb0 hτ).hasSum

theorem qser_add_one (b : ℤ → ℂ) (τ : ℂ) : qser b (τ + 1) = qser b τ := by
  unfold qser
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [show 2 * π * I * ((n : ℂ) * (τ + 1)) = 2 * π * I * (n * τ) + n * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem differentiableOn_qser {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) :
    DifferentiableOn ℂ (qser b) {τ | 0 < τ.im} := by
  intro τ₀ hτ₀
  have hy : 0 < τ₀.im / 2 := by simp only [Set.mem_ofPred_eq] at hτ₀; linarith
  have hU : IsOpen {τ : ℂ | τ₀.im / 2 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hD : DifferentiableOn ℂ (qser b) {τ : ℂ | τ₀.im / 2 < τ.im} := by
    refine differentiableOn_tsum_of_summable_norm (hb _ hy) (fun n ↦ ?_) hU
      (fun n τ hτ ↦ norm_term_le hb0 (le_of_lt hτ) n)
    exact (differentiable_const _).mul
      ((differentiable_const _).mul (differentiable_const _ |>.mul differentiable_id)).cexp
      |>.differentiableOn
  have hmem : τ₀ ∈ {τ : ℂ | τ₀.im / 2 < τ.im} := by
    simp only [Set.mem_ofPred_eq] at hτ₀ ⊢; linarith
  exact (hD.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

theorem qser_small {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ τ : ℂ, A ≤ τ.im → ‖qser b τ‖ ≤ ε := by
  set S := ∑' n : ℤ, ‖b n‖ * Real.exp (-(2 * π * n * 1)) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  refine ⟨1 + S / ε, fun τ hτ ↦ ?_⟩
  have hτ1 : 1 ≤ τ.im := le_trans (by have := div_nonneg hS0 hε.le; linarith) hτ
  set t := τ.im - 1 with ht
  have ht0 : 0 ≤ t := by linarith
  have hbound : ∀ n : ℤ, ‖b n * cexp (2 * π * I * (n * τ))‖ ≤
      Real.exp (-(2 * π * t)) * (‖b n‖ * Real.exp (-(2 * π * n * 1))) := by
    intro n
    rw [norm_mul, norm_cexp_qn]
    by_cases hn : n ≤ 0
    · rw [hb0 n hn]; simp
    push Not at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    have hy : τ.im = t + 1 := by rw [ht]; ring
    rw [hy]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn1)) ht0]
  have hsum := hb 1 one_pos
  calc ‖qser b τ‖ ≤ ∑' n : ℤ, Real.exp (-(2 * π * t)) * (‖b n‖ * Real.exp (-(2 * π * n * 1))) :=
        tsum_of_norm_bounded (hsum.mul_left _).hasSum hbound
    _ = Real.exp (-(2 * π * t)) * S := tsum_mul_left
    _ ≤ ε := by
        have h1 : 1 + 2 * π * t ≤ Real.exp (2 * π * t) := by
          have := Real.add_one_le_exp (2 * π * t); linarith
        have h2 : S / ε ≤ t := by linarith
        have h3 : t ≤ 2 * π * t := by nlinarith [Real.pi_gt_three]
        rw [Real.exp_neg]
        rw [inv_mul_le_iff₀ (Real.exp_pos _)]
        have : S ≤ ε * t := by rwa [div_le_iff₀ hε, mul_comm] at h2
        nlinarith

/-- **A level-one `q`-series with the `S`-law is a cusp form.** -/
noncomputable def cuspFormOfQSeries (k : ℤ) (b : ℤ → ℂ) (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → qser b (-1 / τ) = τ ^ k * qser b τ) : CuspForm 𝒮ℒ k :=
  have hSl : ((fun τ : ℍ ↦ qser b τ) ∣[k] ModularGroup.S) = fun τ : ℍ ↦ qser b τ := by
    ext τ
    rw [SlashInvariantForm.slash_S_apply]
    show qser b (-(τ : ℂ))⁻¹ * (τ : ℂ) ^ (-k) = qser b τ
    rw [show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], hS τ τ.im_pos,
      mul_right_comm, ← zpow_add₀ (ne_zero τ), add_neg_cancel, zpow_zero, one_mul]
  have hTl : ((fun τ : ℍ ↦ qser b τ) ∣[k] ModularGroup.T) = fun τ : ℍ ↦ qser b τ := by
    ext τ
    rw [SL_slash_apply, denom, modular_T_smul]
    simp [qser_add_one, add_comm]
  { toFun := fun τ : ℍ ↦ qser b τ
    slash_action_eq' := by
      rintro _ ⟨γ, rfl⟩
      exact SlashInvariantForm.slash_action_generators_SL2Z hSl hTl γ
    holo' := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine (differentiableOn_qser hb hb0).congr fun z hz ↦ ?_
      simp [ofComplex_apply_of_im_pos hz]
    zero_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      rw [SlashInvariantForm.slash_action_generators_SL2Z hSl hTl]
      rw [UpperHalfPlane.isZeroAtImInfty_iff]
      intro ε hε
      obtain ⟨A, hA⟩ := qser_small hb hb0 hε
      exact ⟨A, fun τ hτ ↦ hA τ hτ⟩ }

theorem cuspFormOfQSeries_apply (k : ℤ) (b : ℤ → ℂ) (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → qser b (-1 / τ) = τ ^ k * qser b τ) (τ : ℍ) :
    cuspFormOfQSeries k b hb hb0 hS τ = qser b τ := rfl

/-- A one-variable series, placed at `r = 0`. -/
theorem hasSum_two_of_hasSum_one {β : ℤ → ℂ} {a : ℂ} {τ : ℂ}
    (h : HasSum (fun n : ℤ ↦ β n * cexp (2 * π * I * (n * τ))) a) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦
      (if nr.2 = 0 then β nr.1 else 0) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) a := by
  let e : ℤ → ℤ × ℤ := fun n ↦ (n, 0)
  have he : Function.Injective e := fun a a' h ↦ (Prod.ext_iff.mp h).1
  have hf : ∀ x ∉ Set.range e, (fun nr : ℤ × ℤ ↦
      (if nr.2 = 0 then β nr.1 else 0) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) x = 0 := by
    rintro ⟨n, r⟩ hnr
    have hr : r ≠ 0 := fun hr ↦ hnr ⟨n, by rw [hr]⟩
    simp only [hr, ite_false, zero_mul]
  refine (he.hasSum_iff hf).mp ?_
  have hfun : ((fun nr : ℤ × ℤ ↦
      (if nr.2 = 0 then β nr.1 else 0) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) ∘ e) =
      fun n : ℤ ↦ β n * cexp (2 * π * I * (n * τ)) := by
    funext n
    simp only [Function.comp_apply, e, ite_true, Int.cast_zero, zero_mul, add_zero]
  rw [hfun]
  exact h

/-- **Uniqueness of the coefficients of a `q`-series.** -/
theorem coef_eq_of_hasSum_one {b b' : ℤ → ℂ} {g : ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → HasSum (fun n : ℤ ↦ b n * cexp (2 * π * I * (n * τ))) (g τ))
    (h' : ∀ τ : ℂ, 0 < τ.im → HasSum (fun n : ℤ ↦ b' n * cexp (2 * π * I * (n * τ))) (g τ))
    (n : ℤ) : b n = b' n := by
  have := coef_eq_of_hasSum_two (f := fun τ _ ↦ g τ)
    (c := fun n r ↦ if r = 0 then b n else 0) (c' := fun n r ↦ if r = 0 then b' n else 0)
    (fun τ hτ z ↦ hasSum_two_of_hasSum_one (h τ hτ) z)
    (fun τ hτ z ↦ hasSum_two_of_hasSum_one (h' τ hτ) z) n 0
  simpa using this

theorem qser_coeff_eq_zero_of_eq_zero {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (hz : ∀ τ : ℂ, 0 < τ.im → qser b τ = 0) (n : ℤ) : b n = 0 := by
  have h : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ b n * cexp (2 * π * I * (n * τ))) ((fun _ ↦ (0 : ℂ)) τ) := by
    intro τ hτ
    have := hasSum_qser hb hb0 hτ
    rw [hz τ hτ] at this
    exact this
  have h' : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ (fun _ ↦ (0 : ℂ)) n * cexp (2 * π * I * (n * τ))) ((fun _ ↦ (0 : ℂ)) τ) :=
    fun τ _ ↦ by simpa using hasSum_zero
  exact coef_eq_of_hasSum_one h h' n

/-- **`S₁₀ = 0`**: a level-one `q`-series of weight `10` vanishing at `i∞` is zero. -/
theorem qser_coeff_eq_zero_of_ten {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → qser b (-1 / τ) = τ ^ (10 : ℤ) * qser b τ) (n : ℤ) : b n = 0 := by
  have h0 : cuspFormOfQSeries 10 b hb hb0 hS = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)) _
  refine qser_coeff_eq_zero_of_eq_zero hb hb0 (fun τ hτ ↦ ?_) n
  have := congrArg (fun F : CuspForm 𝒮ℒ 10 ↦ F ⟨τ, hτ⟩) h0
  simpa [cuspFormOfQSeries_apply] using this

/-- **`S₁₂ = ℂΔ`**: a level-one `q`-series of weight `12` with no `q`-term is zero. -/
theorem qser_coeff_eq_zero_of_twelve {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → qser b (-1 / τ) = τ ^ (12 : ℤ) * qser b τ) (hb1 : b 1 = 0)
    (n : ℤ) : b n = 0 := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (cuspFormOfQSeries 12 b hb hb0 hS)
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff m with ha
  let b' : ℤ → ℂ := fun n ↦ if 0 ≤ n then c * a n.toNat else 0
  have hΔ : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ b' n * cexp (2 * π * I * (n * τ))) (qser b τ) := by
    intro τ hτ
    have hq := ModularForm.hasSum_qExpansion (CuspForm.discriminant) (h := 1) one_pos
      one_mem_strictPeriods_SL ⟨τ, hτ⟩
    have hval : qser b τ = c * CuspForm.discriminant ⟨τ, hτ⟩ := by
      have := congrArg (fun F : CuspForm 𝒮ℒ 12 ↦ F ⟨τ, hτ⟩) hc
      simp only [smul_apply, smul_eq_mul] at this
      rw [this, cuspFormOfQSeries_apply]
    rw [hval]
    have hc' := hq.mul_left c
    have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := Nat.cast_injective
    rw [← hinj.hasSum_iff]
    · convert hc' using 1
      funext m
      show (if (0 : ℤ) ≤ (m : ℤ) then c * a (m : ℤ).toNat else 0) *
          cexp (2 * π * I * ((m : ℤ) * τ)) =
        c * (a m * (Function.Periodic.qParam 1 τ) ^ m)
      rw [if_pos (by positivity), Int.toNat_natCast, Function.Periodic.qParam,
        ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    · intro x hx
      have : x < 0 := by
        by_contra h; push Not at h; exact hx ⟨x.toNat, by simp [h]⟩
      simp [b', not_le.mpr this]
  have hu : ∀ n, b n = b' n := coef_eq_of_hasSum_one (fun τ hτ ↦ hasSum_qser hb hb0 hτ) hΔ
  have hc0 : c = 0 := by
    have h1 := hu 1
    simp only [b', zero_le_one, ite_true, hb1] at h1
    have : a (1 : ℤ).toNat = 1 := by
      simp only [ha]; exact discriminant_qExpansion_coeff_one
    rw [this, mul_one] at h1
    exact h1.symm
  rw [hu n]
  simp [b', hc0]

end TauTrack.Siegel
