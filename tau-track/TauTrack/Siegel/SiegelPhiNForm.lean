module

public import TauTrack.Siegel.SiegelPhiN
public import TauTrack.Siegel.ThetaHolomorphic
import Mathlib.Tactic

/-!
# Siegel's `Φ` operator in every degree: `ΦF` is a Siegel modular form

`SiegelPhiN.lean` defines `phiSum F Z = ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` for `F` of degree `n + 1`, proves that it is
the limit of `F(diag(Z, it))`, that it is bounded on `Im Z ≥ c·1` and that it has the transformation law. The missing
analytic condition is holomorphy, proved here by differentiating the series term by term, as for theta series
(`ThetaHolomorphic.lean`).

* `two_mul_abs_le_of_posSemidef`: **`2|A_ij| ≤ A_ii + A_jj`** for a positive semidefinite real matrix (its `2 × 2`
  principal minors at `(1, ±1)`); `sum_abs_le_of_posSemidef`: `∑_{i,j} |A_ij| ≤ |n|·tr A`.
* `le_rpair_of_posSemidef`: `⟨M, Y⟩ ≥ c·tr M` for `M` positive semidefinite and `Y − c·1` positive semidefinite.
* `fpair_symPart`: `⟨M, (X + Xᵀ)/2⟩ = ⟨M, X⟩` for symmetric `M`.
* `fpL M`: `X ↦ ⟨M, X⟩` as a continuous linear form, with `‖fpL M‖ ≤ ∑ |M_ij|`.
* `norm_fderiv_phiTerm_le`: the derivative of the term of index `M` is at most a constant times the norm of the
  Fourier term of `F` of index `diag(M, 0)` at the point `i·diag((c/2)·1, 1)`, which is summable.
* `differentiableOn_phiSum`, `isHolomorphic_phiSum`: **`ΦF` is holomorphic.**
* `SiegelModularForm.phi F : SiegelModularForm n k`: **Siegel's `Φ` in every degree**, with `phi_apply` and
  `tendsto_phi` (the limit formula).

`docs/batches/S46-package.md` §11 records the classical sources for `Φ` as Siegel and Klingen's book.

S46 stage 1(b) (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Complex Filter Topology
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

/-! ## Positive semidefinite matrices -/

/-- **`2|A_ij| ≤ A_ii + A_jj`** for a positive semidefinite real matrix. -/
theorem two_mul_abs_le_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) (i j : n) :
    2 * |A i j| ≤ A i i + A j j := by
  have hs : A j i = A i j := by
    have := hA.isHermitian.apply i j
    simpa using this
  have hB := hA.submatrix ![i, j]
  have key : ∀ s : ℝ, 0 ≤ A i i + 2 * s * A i j + s ^ 2 * A j j := fun s => by
    have := hB.dotProduct_mulVec_nonneg ![1, s]
    simp [dotProduct, mulVec, Fin.sum_univ_two, hs] at this
    nlinarith [this]
  have h1 := key 1
  have h2 := key (-1)
  norm_num at h1 h2
  rcases abs_cases (A i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- `∑_{i,j} |A_ij| ≤ |n|·tr A` for a positive semidefinite real matrix. -/
theorem sum_abs_le_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∑ i, ∑ j, |A i j| ≤ Fintype.card n * A.trace := by
  have h : ∀ i j, |A i j| ≤ (A i i + A j j) / 2 := fun i j => by
    have := two_mul_abs_le_of_posSemidef hA i j
    linarith
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans (le_of_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
  ring

/-- `⟨M, Y⟩ ≥ c·tr M` for `M` positive semidefinite and `Y − c·1` positive semidefinite. -/
theorem le_rpair_of_posSemidef {M : Matrix n n ℤ} (hM : (M.map (Int.cast : ℤ → ℝ)).PosSemidef)
    {Y : Matrix n n ℝ} {c : ℝ} (hY : (Y - c • (1 : Matrix n n ℝ)).PosSemidef) :
    c * (M.trace : ℝ) ≤ rpair M Y := by
  have h1 : rpair M Y = rpair M (Y - c • 1) + c * rpair M 1 := by
    rw [← rpair_smul, ← rpair_add, sub_add_cancel]
  have h2 : 0 ≤ rpair M (Y - c • 1) := by
    rw [rpair_eq_trace]
    have hT : ((M.map (Int.cast : ℤ → ℝ))ᵀ).PosSemidef := hM.transpose
    exact trace_mul_nonneg_of_posSemidef hT hY
  rw [h1, rpair_one]
  linarith

/-! ## The pairing and the symmetric part -/

theorem fpair_transpose_of_isSymm {M : Matrix n n ℤ} (hM : M.IsSymm) (X : Matrix n n ℂ) :
    fpair M Xᵀ = fpair M X := by
  simp only [fpair, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM.apply i j]

/-- `⟨M, (X + Xᵀ)/2⟩ = ⟨M, X⟩` for symmetric `M`. -/
theorem fpair_symPart {M : Matrix n n ℤ} (hM : M.IsSymm) (X : Matrix n n ℂ) :
    fpair M (symPart X) = fpair M X := by
  rw [symPart, fpair_smul, fpair_add, fpair_transpose_of_isSymm hM]
  ring

theorem isSymm_of_padZero {M : Matrix n n ℤ} (h : (padZero M).IsSymm) : M.IsSymm := by
  ext i j
  have := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  simpa [padZero] using this

theorem posSemidef_of_padZero {M : Matrix n n ℤ}
    (h : ((padZero M).map (Int.cast : ℤ → ℝ)).PosSemidef) : (M.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  have := h.submatrix Sum.inl
  convert this using 1
  ext i j
  simp [padZero]

/-! ## The pairing as a continuous linear form -/

/-- `X ↦ ⟨M, X⟩ = ∑_{i,j} M_ij X_ij` on `n → n → ℂ`. -/
noncomputable def fpL (M : Matrix n n ℤ) : (n → n → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (M i j : ℂ) •
    ((ContinuousLinearMap.proj j : (n → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i : (n → n → ℂ) →L[ℂ] (n → ℂ)))

theorem fpL_apply (M : Matrix n n ℤ) (X : n → n → ℂ) : fpL M X = fpair M (Matrix.of X) := by
  simp [fpL, fpair]

theorem norm_fpL_le (M : Matrix n n ℤ) : ‖fpL M‖ ≤ ∑ i, ∑ j, |(M i j : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) fun X => ?_
  rw [fpL_apply, fpair, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i))
    (abs_nonneg _)

/-! ## The terms and their derivatives -/

/-- The term of index `M` of `ΦF`, as a function on `n → n → ℂ`. -/
noncomputable def phiTerm (F : SiegelModularForm (n ⊕ Fin 1) k) (M : Matrix n n ℤ) (X : n → n → ℂ) : ℂ :=
  F.coeff (padZero M) * cexp (π * I * fpL M X)

theorem hasFDerivAt_phiTerm (F : SiegelModularForm (n ⊕ Fin 1) k) (M : Matrix n n ℤ) (X : n → n → ℂ) :
    HasFDerivAt (phiTerm F M)
      (F.coeff (padZero M) • (cexp (π * I * fpL M X) • ((π * I : ℂ) • fpL M))) X :=
  (((fpL M).hasFDerivAt.const_mul (π * I : ℂ)).cexp).const_mul (F.coeff (padZero M))

/-- The comparison point `i·(c/2)·1` of `ℍ_{n+1}`. -/
noncomputable def cmpPt (c : ℝ) : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ :=
  (I : ℂ) • cx ((c / 2) • (1 : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ))

theorem isSiegel_cmpPt {c : ℝ} (hc : 0 < c) : IsSiegel (cmpPt (n := n) c) :=
  isSiegel_I_smul_cx (PosDef.one.smul (by positivity))

theorem norm_cexp_padZero_cmpPt (M : Matrix n n ℤ) (c : ℝ) :
    ‖cexp (π * I * fpair (padZero M) (cmpPt c))‖ = Real.exp (-(π * (c / 2) * (M.trace : ℝ))) := by
  rw [norm_cexp_fpair, cmpPt, map_im_I_smul_cx, rpair_smul, rpair_one]
  congr 1
  simp [padZero, Matrix.trace_fromBlocks]
  ring

/-- The size of a term on the region `Im (symPart X) ≥ c·1`. -/
theorem norm_cexp_fpL_le (F : SiegelModularForm (n ⊕ Fin 1) k) {M : Matrix n n ℤ}
    (hM : F.coeff (padZero M) ≠ 0) {X : n → n → ℂ} {c : ℝ}
    (hX : ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ‖cexp (π * I * fpL M X)‖ ≤ Real.exp (-(π * c * (M.trace : ℝ))) := by
  have hs : M.IsSymm := isSymm_of_padZero (by
    by_contra h
    exact hM (F.coeff_eq_zero_of_not_isSymm h))
  have hP := posSemidef_of_padZero (F.posSemidef_of_coeff_ne_zero hM)
  rw [fpL_apply, ← fpair_symPart hs, norm_cexp_fpair]
  refine Real.exp_le_exp.2 ?_
  have := le_rpair_of_posSemidef hP hX
  nlinarith [Real.pi_pos]

/-- The majorant of the derivatives on the region `Im (symPart X) ≥ c·1`. -/
theorem norm_fderiv_phiTerm_le (F : SiegelModularForm (n ⊕ Fin 1) k) (M : Matrix n n ℤ)
    {X : n → n → ℂ} {c : ℝ} (hc : 0 < c)
    (hX : ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ‖F.coeff (padZero M) • (cexp (π * I * fpL M X) • ((π * I : ℂ) • fpL M))‖ ≤
      (π * Fintype.card n * (π * (c / 2))⁻¹) *
        ‖F.coeff (padZero M) * cexp (π * I * fpair (padZero M) (cmpPt c))‖ := by
  by_cases hM : F.coeff (padZero M) = 0
  · rw [hM, norm_smul, norm_zero, zero_mul, zero_mul, norm_zero, mul_zero]
  have hP := posSemidef_of_padZero (F.posSemidef_of_coeff_ne_zero hM)
  set t : ℝ := (M.trace : ℝ) with ht
  have ht0 : 0 ≤ t := by
    have := hP.trace_nonneg
    simpa [Matrix.trace, ht] using this
  have h1 := norm_cexp_fpL_le F hM hX
  have h2 : ‖fpL M‖ ≤ Fintype.card n * t := by
    refine (norm_fpL_le M).trans ?_
    have := sum_abs_le_of_posSemidef hP
    simpa [Matrix.trace, ht] using this
  have h3 := mul_exp_neg_le (b := π * (c / 2)) (by positivity) t
  have h4 : -(2 * (π * (c / 2))) * t = -(π * c * t) := by ring
  rw [h4] at h3
  have hL : ‖F.coeff (padZero M) • (cexp (π * I * fpL M X) • ((π * I : ℂ) • fpL M))‖ =
      ‖F.coeff (padZero M)‖ * (‖cexp (π * I * fpL M X)‖ * (π * ‖fpL M‖)) := by
    rw [norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hR : ‖F.coeff (padZero M) * cexp (π * I * fpair (padZero M) (cmpPt c))‖ =
      ‖F.coeff (padZero M)‖ * Real.exp (-(π * (c / 2)) * t) := by
    rw [norm_mul, norm_cexp_padZero_cmpPt, ht]
    ring_nf
  rw [hL, hR]
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hcM := norm_nonneg (F.coeff (padZero M))
  calc ‖F.coeff (padZero M)‖ * (‖cexp (π * I * fpL M X)‖ * (π * ‖fpL M‖))
      ≤ ‖F.coeff (padZero M)‖ * (Real.exp (-(π * c * t)) * (π * (Fintype.card n * t))) := by
        gcongr
    _ = ‖F.coeff (padZero M)‖ * (π * Fintype.card n * (t * Real.exp (-(π * c * t)))) := by ring
    _ ≤ ‖F.coeff (padZero M)‖ * (π * Fintype.card n * ((π * (c / 2))⁻¹ * Real.exp (-(π * (c / 2)) * t))) := by
        gcongr
    _ = _ := by ring

/-- The terms themselves are bounded by the same majorant, without the constant. -/
theorem norm_phiTerm_le (F : SiegelModularForm (n ⊕ Fin 1) k) (M : Matrix n n ℤ)
    {X : n → n → ℂ} {c : ℝ} (hc : 0 < c)
    (hX : ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ‖phiTerm F M X‖ ≤ ‖F.coeff (padZero M) * cexp (π * I * fpair (padZero M) (cmpPt c))‖ := by
  by_cases hM : F.coeff (padZero M) = 0
  · simp [phiTerm, hM]
  have hP := posSemidef_of_padZero (F.posSemidef_of_coeff_ne_zero hM)
  have ht0 : 0 ≤ (M.trace : ℝ) := by
    have := hP.trace_nonneg
    simpa [Matrix.trace] using this
  rw [phiTerm, norm_mul, norm_mul, norm_cexp_padZero_cmpPt]
  refine mul_le_mul_of_nonneg_left ((norm_cexp_fpL_le F hM hX).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hc.le) ht0]

/-! ## Holomorphy -/

theorem phiSum_eq_tsum_phiTerm (F : SiegelModularForm (n ⊕ Fin 1) k) (X : n → n → ℂ) :
    phiSum F (Matrix.of X) = ∑' M, phiTerm F M X := by
  refine tsum_congr fun M => ?_
  rw [phiTerm, fpL_apply]

/-- **`ΦF` is complex differentiable** on the matrices whose symmetric part lies in `ℍ_n`. -/
theorem differentiableOn_phiSum (F : SiegelModularForm (n ⊕ Fin 1) k) :
    DifferentiableOn ℂ (fun X : n → n → ℂ => phiSum F (Matrix.of X)) (domain n) := by
  intro X₀ hX₀
  obtain ⟨c, hc, hP⟩ := exists_pos_posDef_sub hX₀.2
  let g : (n → n → ℂ) → selfAdjoint (Matrix n n ℝ) := fun X => imSym X - c • 1
  have hg : Continuous g := continuous_imSym.sub continuous_const
  have ho : IsOpen (g ⁻¹' {A : selfAdjoint (Matrix n n ℝ) | (A : Matrix n n ℝ).PosDef}) :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hg
  have hmem : ∀ X, X ∈ g ⁻¹' {A : selfAdjoint (Matrix n n ℝ) | (A : Matrix n n ℝ).PosDef} ↔
      ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix n n ℝ)).PosDef := fun X => by
    simp [g, imSym]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho X₀ ((hmem X₀).mpr hP)
  have hfun : (fun X : n → n → ℂ => phiSum F (Matrix.of X)) = fun X => ∑' M, phiTerm F M X := by
    funext X
    exact phiSum_eq_tsum_phiTerm F X
  rw [hfun]
  have hmaj := ((F.summable_norm_fourier (isSiegel_cmpPt (n := n) hc)).comp_injective padZero_injective)
  have hf0 : Summable fun M => phiTerm F M X₀ :=
    Summable.of_norm_bounded hmaj fun M => norm_phiTerm_le F M hc hP.posSemidef
  exact (hasFDerivAt_tsum_of_isPreconnected (hmaj.mul_left (π * Fintype.card n * (π * (c / 2))⁻¹))
    Metric.isOpen_ball (convex_ball X₀ r).isPreconnected
    (fun M X _ => hasFDerivAt_phiTerm F M X)
    (fun M X hX => norm_fderiv_phiTerm_le F M hc ((hmem X).mp (hball hX)).posSemidef)
    (Metric.mem_ball_self hr) hf0 (Metric.mem_ball_self hr)).differentiableAt.differentiableWithinAt

theorem phiSum_symPart (F : SiegelModularForm (n ⊕ Fin 1) k) (X : Matrix n n ℂ) :
    phiSum F (symPart X) = phiSum F X := by
  refine tsum_congr fun M => ?_
  by_cases hM : F.coeff (padZero M) = 0
  · simp [hM]
  have hs : M.IsSymm := isSymm_of_padZero (by
    by_contra h
    exact hM (F.coeff_eq_zero_of_not_isSymm h))
  rw [fpair_symPart hs]

/-- **`ΦF` is holomorphic on `ℍ_n`.** -/
theorem isHolomorphic_phiSum (F : SiegelModularForm (n ⊕ Fin 1) k) :
    IsHolomorphic fun Z : SiegelUpperHalfSpace n => phiSum F Z.1 := by
  refine (differentiableOn_phiSum F).congr fun X hX => ?_
  rw [extend_apply hX]
  exact phiSum_symPart F _

/-! ## Siegel's `Φ` -/

/-- **Siegel's `Φ` operator in every degree**: a form of degree `n + 1` gives a form of degree `n`. -/
noncomputable def SiegelModularForm.phi (F : SiegelModularForm (n ⊕ Fin 1) k) : SiegelModularForm n k where
  toFun Z := phiSum F Z.1
  holo := isHolomorphic_phiSum F
  slash_eq γ := by
    funext Z
    have h := phiSum_smul F γ Z
    have hj := j_ne_zero (ofInt γ).2 Z.2
    rw [slash_apply]
    change j (ofInt γ).1 Z.1 ^ (-k) * phiSum F (ofInt γ • Z).1 = phiSum F Z.1
    rw [h, ← mul_assoc, ← zpow_add₀ hj, neg_add_cancel, zpow_zero, one_mul]
  bdd := by
    obtain ⟨B, hB⟩ := norm_phiSum_le F one_pos
    exact ⟨1, B, fun Z hZ => hB Z hZ⟩

theorem SiegelModularForm.phi_apply (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : SiegelUpperHalfSpace n) :
    F.phi Z = ∑' M : Matrix n n ℤ, F.coeff (padZero M) * cexp (π * I * fpair M Z.1) := rfl

/-- **The limit formula**: `(ΦF)(Z) = lim_{t→∞} F(diag(Z, it))`. -/
theorem SiegelModularForm.tendsto_phi (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ => F (pinch Z t)) atTop (𝓝 (F.phi Z)) :=
  tendsto_phiSum F Z

end TauTrack.Siegel
