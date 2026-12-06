module

public import TauTrack.Siegel.JacobiForm
public import TauTrack.Siegel.DegreeOne
import Mathlib.Tactic

/-!
# Siegel's `Φ` operator in degree two

The constant Fourier–Jacobi coefficient `φ_0(τ, z)` of a Siegel modular form `F` of degree two and
weight `k` does not depend on `z` (`fjCoeff_zero_eq`). As a function of `τ` it is a modular form
of level one and weight `k` in Mathlib's sense:

* `SiegelModularForm.siegelPhi F : ModularForm 𝒮ℒ k`, with `siegelPhi_apply`:
  `(Φ F)(τ) = φ_0(τ, 0)`.
* `SiegelModularForm.hasSum_siegelPhi`: `(Φ F)(τ) = ∑_{n ≥ 0} a(2n 0; 0 0) e^{2πi n τ}`.

The modular law is the case `c = 0`, `z = 0` of `fjCoeff_modular`; holomorphy is
`differentiableAt_fjCoeff`; boundedness for `Im τ ≥ 1` comes from the series, whose terms only
get smaller as `Im τ` grows.

The operator is Siegel's; `docs/batches/S46-package.md` §11 records the classical sources as Siegel and
Klingen's book. The operator in every degree is `SiegelModularForm.phi` (`SiegelPhiNForm.lean`).

Batch S5 (the operator `Φ` of roadmap stage S6, in degree two; Siegel track, `docs/ROADMAP.md`;
outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm
open scoped Real MatrixGroups Manifold

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- The function `τ ↦ φ_0(τ, 0)` on the upper half-plane. -/
noncomputable def phiFun (F : SiegelModularForm (Fin 2) k) (z : ℍ) : ℂ := fjCoeff F 0 (z : ℂ) 0

theorem phiFun_slash (F : SiegelModularForm (Fin 2) k) (γ : SL(2, ℤ)) :
    phiFun F ∣[k] γ = phiFun F := by
  funext z
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [det_fin_two] at this
    linarith
  have h := F.fjCoeff_modular 0 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet z.im_pos 0
  have hden : denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := ModularGroup.denom_apply γ z
  have hpt : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
    rw [coe_specialLinearGroup_apply]
    simp
  rw [SL_slash_apply, phiFun, phiFun, hpt, hden]
  simp only [zero_div, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h, mul_right_comm, ← zpow_add₀ (by rw [← hden]; exact denom_ne_zero γ z)]
  simp

/-- The size of the term of `φ_0(τ, 0)` at `M`. -/
theorem norm_fjTerm_zero (M : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℂ) :
    ‖fjTerm M τ 0‖ = Real.exp (-(π * M 0 0 * τ.im)) := by
  rw [fjTerm, Complex.norm_exp]
  congr 1
  simp
  ring

/-- `φ_0(τ, 0)` is bounded on `Im τ ≥ 1`. -/
theorem norm_phiFun_le (F : SiegelModularForm (Fin 2) k) {z : ℍ} (hz : 1 ≤ z.im) :
    ‖phiFun F z‖ ≤ ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 0},
      ‖F.coeff M.1 * fjTerm M.1 Complex.I 0‖ := by
  have h1 : Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 0} =>
      ‖F.coeff M.1 * fjTerm M.1 (z : ℂ) 0‖ :=
    summable_norm_iff.mpr (summable_fjCoeff F 0 z.im_pos 0)
  have h2 : Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = 0} =>
      ‖F.coeff M.1 * fjTerm M.1 Complex.I 0‖ :=
    summable_norm_iff.mpr (summable_fjCoeff F 0 (by simp) 0)
  refine (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun M => ?_) h2)
  by_cases ha : F.coeff M.1 = 0
  · rw [ha, zero_mul, zero_mul]
  · have h00 : (0 : ℝ) ≤ (M.1 0 0 : ℝ) := by
      have := (F.posSemidef_of_coeff_ne_zero ha).diag_nonneg (i := 0)
      simpa using this
    rw [norm_mul, norm_mul, norm_fjTerm_zero, norm_fjTerm_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hI : (Complex.I : ℂ).im = 1 := Complex.I_im
    rw [hI]
    have hz' : (1 : ℝ) ≤ (z : ℂ).im := hz
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h00]

/-- **Siegel's `Φ` operator in degree two**: the constant Fourier–Jacobi coefficient as a modular
form of level one and the same weight. -/
noncomputable def SiegelModularForm.siegelPhi (F : SiegelModularForm (Fin 2) k) :
    ModularForm 𝒮ℒ k where
  toFun := phiFun F
  slash_action_eq' := by
    rintro g ⟨γ, rfl⟩
    exact phiFun_slash F γ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro w hw
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => fjCoeff F 0 p.1 p.2) ((w, 0) : ℂ × ℂ) :=
      differentiableAt_fjCoeff F 0 (p₀ := (w, 0)) hw
    have h2 : DifferentiableAt ℂ (fun w : ℂ => ((w, 0) : ℂ × ℂ)) w := by fun_prop
    have h3 : DifferentiableAt ℂ
        ((fun p : ℂ × ℂ => fjCoeff F 0 p.1 p.2) ∘ fun w : ℂ => ((w, 0) : ℂ × ℂ)) w :=
      h1.comp w h2
    refine h3.differentiableWithinAt.congr (fun v hv => ?_) ?_
    · simp only [Function.comp_apply]
      rw [ofComplex_apply_of_im_pos hv]
      rfl
    · simp only [Function.comp_apply]
      rw [ofComplex_apply_of_im_pos hw]
      rfl
  bdd_at_cusps' := by
    intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [phiFun_slash F γ, isBoundedAtImInfty_iff]
    exact ⟨_, 1, fun z hz => norm_phiFun_le F hz⟩

theorem SiegelModularForm.siegelPhi_apply (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    F.siegelPhi z = fjCoeff F 0 (z : ℂ) 0 := rfl

/-- The coefficient `a(2n r; r 0)` vanishes unless `r = 0` and `n ≥ 0`. -/
theorem coeff_fjMatrix_zero_eq_zero (F : SiegelModularForm (Fin 2) k) {n r : ℤ}
    (h : r ≠ 0 ∨ n < 0) : F.coeff (fjMatrix 0 n r) = 0 := by
  by_contra hne
  rcases h with hr | hn
  · have := sq_le_of_coeff_fjMatrix_ne_zero F hne
    have hpos : 0 < r ^ 2 := by positivity
    linarith
  · have := (F.posSemidef_of_coeff_ne_zero hne).diag_nonneg (i := 0)
    simp only [fjMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero] at this
    have hn' : ((2 * n : ℤ) : ℝ) < 0 := by exact_mod_cast (by linarith : 2 * n < 0)
    linarith

/-- **The `q`-expansion of `Φ F`**: `(Φ F)(τ) = ∑_{n ≥ 0} a(2n 0; 0 0) e^{2πi n τ}`. -/
theorem SiegelModularForm.hasSum_siegelPhi (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    HasSum (fun n : ℕ => F.coeff (fjMatrix 0 n 0) * cexp (2 * π * Complex.I * (n * (z : ℂ))))
      (F.siegelPhi z) := by
  have h := hasSum_fjCoeff F 0 z.im_pos 0
  rw [mul_zero] at h
  let ι : ℕ → ℤ × ℤ := fun n => ((n : ℤ), 0)
  have hι : Function.Injective ι := fun a b hab => by
    have : (a : ℤ) = b := congrArg Prod.fst hab
    exact_mod_cast this
  have hzero : ∀ nr : ℤ × ℤ, nr ∉ Set.range ι →
      F.coeff (fjMatrix 0 nr.1 nr.2) * cexp (2 * π * Complex.I * (nr.1 * (z : ℂ) + nr.2 * 0)) = 0 := by
    rintro ⟨n, r⟩ hnr
    have : r ≠ 0 ∨ n < 0 := by
      by_contra hcon
      push Not at hcon
      apply hnr
      refine ⟨n.toNat, ?_⟩
      simp only [ι]
      rw [Int.toNat_of_nonneg hcon.2, hcon.1]
    rw [coeff_fjMatrix_zero_eq_zero F this, zero_mul]
  have h' := (hι.hasSum_iff hzero).mpr h
  rw [F.siegelPhi_apply]
  convert h' using 1
  funext n
  simp [ι]

end TauTrack.Siegel
