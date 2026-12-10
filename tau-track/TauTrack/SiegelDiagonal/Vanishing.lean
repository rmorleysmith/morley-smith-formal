module

public import TauTrack.Siegel.SiegelPhiCusp
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# A Siegel cusp form of degree two and weight below 12 vanishes on the diagonal

The restriction of a Siegel modular form to block-diagonal matrices is again a Siegel modular
form (`TauTrack/Siegel/BlockRestriction.lean`). In degree two the diagonal `z = 0` of
`Z = (τ z; z τ′)` is the locus of products `E_τ × E_τ′`, and the restriction can be read off from
the Fourier–Jacobi expansion `F(τ, z, τ′) = Σ_c φ_c(τ, z)·e^{πi c τ′}` at `z = 0`.

* `fjZeroFun F c`: the function `τ ↦ φ_c(τ, 0)`. `fjZeroFun_slash`: it has weight `k` for
  `SL₂(ℤ)` (the Jacobi transformation law at `z = 0`).
* `norm_fjZeroFun_le`: for a cusp form `F`, `|φ_c(τ, 0)| ≤ e^{−π(Im τ − 1)}·S` for `Im τ ≥ 1`:
  every term has a positive definite index, so `M₀₀ ≥ 1`.
* `fjZeroCusp F hF c`: for a cusp form `F`, `τ ↦ φ_c(τ, 0)` is a cusp form of weight `k` and
  level one.
* `fjCoeff_zero_right_eq_zero`: for `k < 12` it is 0 (there are no cusp forms of level one
  below weight 12: Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`).
* `apply_diag_eq_zero`: **a Siegel cusp form of degree two and weight `k < 12` vanishes at every
  `diag(τ, τ′)`.** For weight 10 this is the vanishing of Igusa's cusp form on the diagonal.

S52 step 7(e) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Matrix Complex UpperHalfPlane ModularForm Filter Topology
open scoped Real MatrixGroups

namespace TauTrack.SiegelDiagonal

open TauTrack.Siegel

variable {k : ℤ}

/-- The function `τ ↦ φ_c(τ, 0)` on the upper half-plane. -/
noncomputable def fjZeroFun (F : SiegelModularForm (Fin 2) k) (c : ℤ) (z : ℍ) : ℂ :=
  fjCoeff F c (z : ℂ) 0

/-- `τ ↦ φ_c(τ, 0)` has weight `k` for `SL₂(ℤ)`. -/
theorem fjZeroFun_slash (F : SiegelModularForm (Fin 2) k) (c : ℤ) (γ : SL(2, ℤ)) :
    fjZeroFun F c ∣[k] γ = fjZeroFun F c := by
  funext z
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [det_fin_two] at this
    linarith
  have h := F.fjCoeff_modular c (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet z.im_pos 0
  have hden : denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := ModularGroup.denom_apply γ z
  have hpt : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
    rw [coe_specialLinearGroup_apply]
    simp
  rw [SL_slash_apply, fjZeroFun, fjZeroFun, hpt, hden]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.exp_zero, mul_one] at h
  rw [h, mul_right_comm, ← zpow_add₀ (by rw [← hden]; exact denom_ne_zero γ z)]
  simp

/-- **Decay of `φ_c(τ, 0)` for a cusp form**: every term has `M₀₀ ≥ 1`. -/
theorem norm_fjZeroFun_le (F : SiegelModularForm (Fin 2) k) (hF : F.IsCusp) (c : ℤ) {z : ℍ}
    (hz : 1 ≤ z.im) :
    ‖fjZeroFun F c z‖ ≤ Real.exp (-(π * (z.im - 1))) *
      ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}, ‖F.coeff M.1 * fjTerm M.1 Complex.I 0‖ := by
  have h1 : Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      ‖F.coeff M.1 * fjTerm M.1 (z : ℂ) 0‖ :=
    summable_norm_iff.mpr (summable_fjCoeff F c z.im_pos 0)
  have h2 : Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      ‖F.coeff M.1 * fjTerm M.1 Complex.I 0‖ :=
    summable_norm_iff.mpr (summable_fjCoeff F c (by simp) 0)
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun M => ?_) (h2.mul_left _))
  by_cases ha : F.coeff M.1 = 0
  · rw [ha, zero_mul, zero_mul, norm_zero, mul_zero]
  · have hpos : (M.1.map (Int.cast : ℤ → ℝ)).PosDef := by
      by_contra hn
      exact ha (hF M.1 hn)
    have h00 : (1 : ℝ) ≤ (M.1 0 0 : ℝ) := by
      have h := hpos.diag_pos (i := 0)
      simp only [Matrix.map_apply] at h
      have hi : (0 : ℤ) < M.1 0 0 := by exact_mod_cast h
      exact_mod_cast hi
    rw [norm_mul, norm_mul, norm_fjTerm_zero, norm_fjTerm_zero, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hI : (Complex.I : ℂ).im = 1 := Complex.I_im
    rw [hI]
    have hz' : (1 : ℝ) ≤ (z : ℂ).im := hz
    have hzc : ((z : ℂ)).im = z.im := rfl
    rw [hzc] at hz' ⊢
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr h00) (sub_nonneg.mpr hz')]

/-- For a cusp form, `τ ↦ φ_c(τ, 0)` tends to 0 at `i∞`. -/
theorem isZeroAtImInfty_fjZeroFun (F : SiegelModularForm (Fin 2) k) (hF : F.IsCusp) (c : ℤ) :
    IsZeroAtImInfty (fjZeroFun F c) := by
  set S := ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c},
    ‖F.coeff M.1 * fjTerm M.1 Complex.I 0‖ with hS
  have hlim : Tendsto (fun z : ℍ ↦ Real.exp (-(π * (z.im - 1))) * S) atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(π * (t - 1))) * S) atTop (𝓝 (0 * S)) := by
      refine Tendsto.mul_const S (Real.tendsto_exp_atBot.comp ?_)
      have h2 : Tendsto (fun t : ℝ ↦ π * (t - 1)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop Real.pi_pos
      exact tendsto_neg_atTop_atBot.comp h2
    rw [zero_mul] at h1
    exact h1.comp tendsto_comap
  have hev : ∀ᶠ z : ℍ in atImInfty, ‖fjZeroFun F c z‖ ≤ Real.exp (-(π * (z.im - 1))) * S :=
    (tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))).mono fun z hz ↦
      norm_fjZeroFun_le F hF c hz
  exact squeeze_zero_norm' hev hlim

/-- **For a cusp form `F`, `τ ↦ φ_c(τ, 0)` is a cusp form of weight `k` and level one.** -/
noncomputable def fjZeroCusp (F : SiegelModularForm (Fin 2) k) (hF : F.IsCusp) (c : ℤ) :
    CuspForm 𝒮ℒ k where
  toFun := fjZeroFun F c
  slash_action_eq' := by
    rintro g ⟨γ, rfl⟩
    exact fjZeroFun_slash F c γ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro w hw
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => fjCoeff F c p.1 p.2) ((w, 0) : ℂ × ℂ) :=
      differentiableAt_fjCoeff F c (p₀ := (w, 0)) hw
    have h2 : DifferentiableAt ℂ (fun w : ℂ => ((w, 0) : ℂ × ℂ)) w := by fun_prop
    have h3 : DifferentiableAt ℂ
        ((fun p : ℂ × ℂ => fjCoeff F c p.1 p.2) ∘ fun w : ℂ => ((w, 0) : ℂ × ℂ)) w :=
      h1.comp w h2
    refine h3.differentiableWithinAt.congr (fun v hv => ?_) ?_
    · simp only [Function.comp_apply]
      rw [ofComplex_apply_of_im_pos hv]
      rfl
    · simp only [Function.comp_apply]
      rw [ofComplex_apply_of_im_pos hw]
      rfl
  zero_at_cusps' := by
    intro cc hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [fjZeroFun_slash F c γ]
    exact isZeroAtImInfty_fjZeroFun F hF c

/-- For a cusp form of weight `k < 12`, every Fourier–Jacobi coefficient vanishes on `z = 0`. -/
theorem fjCoeff_zero_right_eq_zero (F : SiegelModularForm (Fin 2) k) (hF : F.IsCusp) (hk : k < 12)
    (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im) : fjCoeff F c τ 0 = 0 := by
  have h0 : fjZeroCusp F hF c = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  have h := congrArg (fun f : CuspForm 𝒮ℒ k ↦ f ⟨τ, hτ⟩) h0
  exact h

/-- **A Siegel cusp form of degree two and weight `k < 12` vanishes on the diagonal**: at every
point `diag(τ, τ′)` of the Siegel upper half-space. -/
theorem apply_diag_eq_zero (F : SiegelModularForm (Fin 2) k) (hF : F.IsCusp) (hk : k < 12)
    {τ τ' : ℂ} (hZ : IsSiegel (!![τ, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    F ⟨_, hZ⟩ = 0 := by
  have h := F.hasSum_fourierJacobi hZ
  have hτ := im_pos_of_isSiegel_two hZ
  have hz : (fun c : ℤ => fjCoeff F c τ 0 * cexp (π * Complex.I * (c * τ'))) = fun _ ↦ 0 := by
    funext c
    rw [fjCoeff_zero_right_eq_zero F hF hk c hτ, zero_mul]
  rw [hz] at h
  exact h.unique hasSum_zero

end TauTrack.SiegelDiagonal
