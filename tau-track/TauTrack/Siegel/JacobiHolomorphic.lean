module

public import TauTrack.Siegel.JacobiModular
public import TauTrack.Siegel.ThetaHolomorphic
import Mathlib.Tactic

/-!
# The Fourier–Jacobi coefficients are holomorphic

`(τ, z) ↦ φ_c(τ, z)` is complex differentiable, as a function of two variables, at every point
with `Im τ > 0` (`differentiableAt_fjCoeff`).

The series `φ_c = ∑_{M₁₁ = c} a(M) e^{πi (M₀₀ τ + (M₀₁ + M₁₀) z)}` is differentiated term by term
(Mathlib `hasFDerivAt_tsum_of_isPreconnected`). Near a point `(τ₀, z₀)` choose `T` so large that
`(τ z; z iT)` stays in a region `Im Z ≥ 2ε·1`; there the terms of the Fourier series of `F` are
bounded by `C ∏ e^{−δ |M_ij|}` (`norm_term_le`), the term of `φ_c` is `e^{π c T}` times that, and
its derivative costs a factor `π ∑ |M_ij|`, absorbed by half of the exponent.

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- The linear form `(τ, z) ↦ M₀₀ τ + (M₀₁ + M₁₀) z`. -/
noncomputable def fjLin (M : Matrix (Fin 2) (Fin 2) ℤ) : ℂ × ℂ →L[ℂ] ℂ :=
  (M 0 0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    ((M 0 1 : ℂ) + (M 1 0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ

theorem fjLin_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ × ℂ) :
    fjLin M p = M 0 0 * p.1 + (M 0 1 + M 1 0) * p.2 := by
  simp [fjLin]

theorem fjTerm_eq (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ × ℂ) :
    fjTerm M p.1 p.2 = cexp (π * I * fjLin M p) := by
  rw [fjTerm, fjLin_apply]

theorem norm_fjLin_le (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ‖fjLin M‖ ≤ ∑ i, ∑ j, |(M i j : ℝ)| := by
  have h1 : ‖fjLin M‖ ≤ ‖(M 0 0 : ℂ)‖ * 1 + ‖(M 0 1 : ℂ) + (M 1 0 : ℂ)‖ * 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ) (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ) (norm_nonneg _)
  have h2 : ‖(M 0 1 : ℂ) + (M 1 0 : ℂ)‖ ≤ |(M 0 1 : ℝ)| + |(M 1 0 : ℝ)| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_intCast, Complex.norm_intCast]
  have h3 : ‖(M 0 0 : ℂ)‖ = |(M 0 0 : ℝ)| := Complex.norm_intCast _
  simp only [Fin.sum_univ_two]
  linarith [abs_nonneg (M 1 1 : ℝ)]

/-- The term of `φ_c` at `M`, as a function of `p = (τ, z)`. -/
noncomputable def fjFun (F : SiegelModularForm (Fin 2) k) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (p : ℂ × ℂ) : ℂ :=
  F.coeff M * cexp (π * I * fjLin M p)

theorem hasFDerivAt_fjFun (F : SiegelModularForm (Fin 2) k) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (p : ℂ × ℂ) :
    HasFDerivAt (fjFun F M)
      (F.coeff M • (cexp (π * I * fjLin M p) • ((π * I : ℂ) • fjLin M))) p :=
  ((((fjLin M).hasFDerivAt (x := p)).const_mul (π * I : ℂ)).cexp).const_mul (F.coeff M)

theorem prod_exp_abs (δ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ∏ i, ∏ j, Real.exp (-(δ * |(M i j : ℝ)|)) =
      Real.exp (-(δ * ∑ i, ∑ j, |(M i j : ℝ)|)) := by
  simp only [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]

/-- The bound for a term of `φ_c` on a region `Im (τ z; z iT) ≥ 2ε·1`. -/
theorem norm_fjFun_le (F : SiegelModularForm (Fin 2) k) {ε C T : ℝ} (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hC : ∀ M, ‖F.coeff M‖ ≤ C * Real.exp (π * ε * rpair M 1)) {p : ℂ × ℂ}
    (hp : ((!![p.1, p.2; p.2, I * T] : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im -
      (2 * ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)
    {M : Matrix (Fin 2) (Fin 2) ℤ} {c : ℤ} (hM : M 1 1 = c) :
    ‖fjFun F M p‖ ≤ C * Real.exp (π * c * T) *
      Real.exp (-(π * ε / ((Fintype.card (Fin 2) : ℝ) ^ 2 + 1) * ∑ i, ∑ j, |(M i j : ℝ)|)) := by
  have h := F.norm_term_le hε hC0 hC hp M
  rw [prod_exp_abs] at h
  have e : F.coeff M * cexp (π * I * fpair M !![p.1, p.2; p.2, I * T]) =
      fjFun F M p * cexp (π * I * (c * (I * T))) := by
    rw [cexp_fpair_two, hM, fjFun, ← fjTerm_eq]
    ring
  have hn : ‖cexp (π * I * (c * (I * T)))‖ = Real.exp (-(π * c * T)) := by
    rw [Complex.norm_exp]
    congr 1
    simp
    ring
  rw [e, norm_mul, hn] at h
  have h2 : ‖fjFun F M p‖ = ‖fjFun F M p‖ * Real.exp (-(π * c * T)) * Real.exp (π * c * T) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h2]
  calc ‖fjFun F M p‖ * Real.exp (-(π * c * T)) * Real.exp (π * c * T)
      ≤ C * Real.exp (-(π * ε / ((Fintype.card (Fin 2) : ℝ) ^ 2 + 1) *
          ∑ i, ∑ j, |(M i j : ℝ)|)) * Real.exp (π * c * T) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by ring

/-- **The Fourier–Jacobi coefficient `φ_c` is holomorphic** in `(τ, z)` on `Im τ > 0`. -/
theorem differentiableAt_fjCoeff (F : SiegelModularForm (Fin 2) k) (c : ℤ) {p₀ : ℂ × ℂ}
    (h₀ : 0 < p₀.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => fjCoeff F c p.1 p.2) p₀ := by
  set a₀ : ℝ := p₀.1.im with ha₀
  set B : ℝ := |p₀.2.im| + 1 with hB
  have hBpos : 0 < B := by positivity
  set T : ℝ := a₀ / 4 + 4 * B ^ 2 / a₀ + 1 with hT
  obtain ⟨C, hC0, hC⟩ := F.exists_coeff_bound (ε := a₀ / 8) (by positivity)
  set δ : ℝ := π * (a₀ / 8) / ((Fintype.card (Fin 2) : ℝ) ^ 2 + 1) with hδ
  have hδpos : 0 < δ := by positivity
  -- the region
  have hreg : ∀ p ∈ Metric.ball p₀ (min (a₀ / 2) 1),
      ((!![p.1, p.2; p.2, I * T] : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im -
        (2 * (a₀ / 8)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    intro p hp
    have hd : dist p p₀ < min (a₀ / 2) 1 := hp
    have h1 : ‖p.1 - p₀.1‖ < a₀ / 2 := by
      have := (norm_fst_le (p - p₀)).trans_lt (by rw [← dist_eq_norm]; exact hd)
      exact this.trans_le (min_le_left _ _)
    have h2 : ‖p.2 - p₀.2‖ < 1 := by
      have := (norm_snd_le (p - p₀)).trans_lt (by rw [← dist_eq_norm]; exact hd)
      exact this.trans_le (min_le_right _ _)
    have h1' : |p.1.im - a₀| < a₀ / 2 := by
      have := Complex.abs_im_le_norm (p.1 - p₀.1)
      rw [Complex.sub_im] at this
      exact this.trans_lt h1
    have h2' : |p.2.im - p₀.2.im| < 1 := by
      have := Complex.abs_im_le_norm (p.2 - p₀.2)
      rw [Complex.sub_im] at this
      exact this.trans_lt h2
    have hb : |p.2.im| < B := by
      have := abs_sub_abs_le_abs_sub p.2.im p₀.2.im
      rw [hB]
      linarith
    have e : (!![p.1, p.2; p.2, I * T] : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im -
        (2 * (a₀ / 8)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        !![p.1.im - a₀ / 4, p.2.im; p.2.im, T - a₀ / 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [e]
    refine (posDef_two ?_ ?_).posSemidef
    · have := abs_lt.mp h1'
      linarith
    · have hd' : a₀ / 4 * (T - a₀ / 4) = B ^ 2 + a₀ / 4 := by
        rw [hT]
        field_simp
        ring
      have ha' : a₀ / 4 ≤ p.1.im - a₀ / 4 := by
        have := abs_lt.mp h1'
        linarith
      have hTpos : 0 ≤ T - a₀ / 4 := by
        have : T - a₀ / 4 = 4 * B ^ 2 / a₀ + 1 := by
          rw [hT]
          ring
        rw [this]
        positivity
      have hb2 : p.2.im ^ 2 < B ^ 2 := by
        have := abs_nonneg p.2.im
        rw [← sq_abs p.2.im]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right ha' hTpos]
  -- the series
  have hfun : (fun p : ℂ × ℂ => fjCoeff F c p.1 p.2) = fun p =>
      ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}, fjFun F M.1 p := by
    funext p
    unfold fjCoeff fjFun
    exact tsum_congr fun M => by rw [fjTerm_eq]
  rw [hfun]
  have hf0 : Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} => fjFun F M.1 p₀ := by
    refine (summable_fjCoeff F c h₀ p₀.2).congr fun M => ?_
    rw [fjFun, fjTerm_eq]
  have hu : Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      C * Real.exp (π * c * T) * π * (δ / 2)⁻¹ *
        ∏ i, ∏ j, Real.exp (-(δ / 2 * |(M.1 i j : ℝ)|)) :=
    ((summable_matrix_majorant (n := Fin 2) (half_pos hδpos)).mul_left _).comp_injective
      Subtype.val_injective
  have hr : 0 < min (a₀ / 2) 1 := lt_min (by positivity) one_pos
  refine (hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball p₀ _).isPreconnected (fun M p _ => hasFDerivAt_fjFun F M.1 p)
    (fun M p hp => ?_) (Metric.mem_ball_self hr) hf0 (Metric.mem_ball_self hr)).differentiableAt
  -- the bound for the derivative
  have hb := norm_fjFun_le F (by positivity) hC0 hC (hreg p hp) M.2
  rw [← hδ] at hb
  set S : ℝ := ∑ i, ∑ j, |(M.1 i j : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hl : ‖fjLin M.1‖ ≤ S := norm_fjLin_le M.1
  have hnorm : ‖F.coeff M.1 • (cexp (π * I * fjLin M.1 p) • ((π * I : ℂ) • fjLin M.1))‖ =
      ‖fjFun F M.1 p‖ * (π * ‖fjLin M.1‖) := by
    rw [norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, fjFun, norm_mul]
    ring
  have h3 := mul_exp_neg_le (b := δ / 2) (half_pos hδpos) S
  have h4 : -(2 * (δ / 2)) * S = -(δ * S) := by ring
  have h5 : -(δ / 2) * S = -(δ / 2 * S) := by ring
  rw [h4, h5] at h3
  rw [hnorm, prod_exp_abs]
  have hK : 0 ≤ C * Real.exp (π * c * T) := mul_nonneg hC0 (Real.exp_pos _).le
  calc ‖fjFun F M.1 p‖ * (π * ‖fjLin M.1‖)
      ≤ C * Real.exp (π * c * T) * Real.exp (-(δ * S)) * (π * S) :=
        mul_le_mul hb (mul_le_mul_of_nonneg_left hl Real.pi_pos.le) (by positivity)
          (mul_nonneg hK (Real.exp_pos _).le)
    _ = C * Real.exp (π * c * T) * π * (S * Real.exp (-(δ * S))) := by ring
    _ ≤ C * Real.exp (π * c * T) * π * ((δ / 2)⁻¹ * Real.exp (-(δ / 2 * S))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hK Real.pi_pos.le)
    _ = _ := by ring

end TauTrack.Siegel
