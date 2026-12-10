module

public import TauTrack.Hub.K12Theta
public import TauTrack.Hub.ThetaPoisson

/-!
# The Coxeter–Todd theta constants

The signed frame sums of `TauTrack.Hub.K12Theta` are theta constants. Write the Coxeter–Todd frame
as `G = (A, B; Bᵀ, D)` (`k12Frame`, with `G J G = 3J`) and put

  `Y = √3 D⁻¹`, `X = −D⁻¹ Bᵀ`, `Z = X + iY` (`k12Period`).

The relations `D Y = √3`, `D X = −Bᵀ` and `√3 Y + Xᵀ D X = A` say that the matrix `S_Z` of the
Poisson identity is `G/√3` (`poissonForm_frame`, `k12_poissonForm`). With the genus-`g` identity of
`TauTrack.Hub.ThetaPoisson` this gives

  `|θ[m](Z)|² = (2⁶ det Y)^{−1/2} · frameCharSum m` (`k12_thetaNull_mul_conj`),

and `k12_theta_ratios` turns it into **`|θ[0](Z)|² : |θ[m₄](Z)|² : |θ[m₈](Z)|² = 1 : 1/3 : 1/9`**,
with `|θ[0](Z)|² = (2⁶ det Y)^{−1/2} (16/3) Θ(2i/√3)⁶` for the theta series `Θ` of `ℤ[ω]`
(`k12_thetaNull_ratios`).

## Certificates

All integer facts are checked by `decide`: `12 D⁻¹` is integral (`k12Dinv`), `144 A = 36 (12 D⁻¹) +
(12 D⁻¹ Bᵀ) D (12 D⁻¹ Bᵀ)`, and `X` is symmetric. `Y` is positive definite because
`6 (12 D⁻¹) = (N · 12 D⁻¹)ᵀ (N · 12 D⁻¹)`, where the columns of `N` (`k12Root`) are vectors of `ℤ⁸`
with Gram matrix `D/2`, and `12 D⁻¹` is invertible.

## Not formalised

That `k12Char4` and `k12Char8` represent the orbits of sizes `378` and `1701` of even characteristics
(`scripts/numerics/frames_eisenstein.py`).

## Classical background

The Coxeter–Todd lattice is due to Coxeter and Todd (1953); with its Eisenstein structure it gives
Grushevsky's Coxeter–Todd abelian sixfold (arXiv:2611.02013), whose period point is `Z`. The matrix
`S_Z` is Siegel's majorant of the symplectic form. Account in `docs/CS-FRAMES.md` §11.19.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.K12ThetaConst

open Complex Matrix
open TauTrack.Hub.SiegelCayley (k12Frame)
open TauTrack.Hub.K12Theta
open TauTrack.Hub.ThetaPoisson
open scoped Real ComplexConjugate

/-! ## Integer matrices as real matrices -/

/-- An integer matrix read as a real matrix. -/
abbrev castR {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℝ := M.map (Int.castRingHom ℝ)

theorem castR_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℤ) (N : Matrix m n ℤ) :
    castR (M * N) = castR M * castR N := Matrix.map_mul

theorem castR_transpose {m n : Type*} (M : Matrix m n ℤ) : castR Mᵀ = (castR M)ᵀ :=
  transpose_map

theorem castR_zsmul {m n : Type*} (k : ℤ) (M : Matrix m n ℤ) :
    castR (k • M) = (k : ℝ) • castR M := by
  ext; simp

theorem castR_add {m n : Type*} (M N : Matrix m n ℤ) : castR (M + N) = castR M + castR N := by
  ext; simp

theorem castR_one {n : Type*} [DecidableEq n] : castR (1 : Matrix n n ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem castR_dot_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℤ) (l : n → ℤ) :
    (fun j => (l j : ℝ)) ⬝ᵥ (castR M *ᵥ fun j => (l j : ℝ)) = ((l ⬝ᵥ (M *ᵥ l) : ℤ) : ℝ) := by
  simp [dotProduct, mulVec]

/-! ## The blocks of the Coxeter–Todd frame -/

/-- The upper left block of `k12Frame`. -/
def k12A : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 2, -2, 2, 2, 0;
    2, 4, 0, 0, 0, -2;
    -2, 0, 4, -2, -2, -2;
    2, 0, -2, 4, 2, 2;
    2, 0, -2, 2, 4, 2;
    0, -2, -2, 2, 2, 4]

/-- The upper right block of `k12Frame`. -/
def k12B : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 2, -2, 2, 2, 0;
    0, 1, 0, 2, 2, 0;
    -2, 0, 1, -2, -2, 2;
    2, 2, -2, 1, 0, 0;
    2, 2, -2, 0, 1, 0;
    2, 0, 0, 0, 0, -1]

/-- The lower right block of `k12Frame`. -/
def k12D : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 0, 0, 0, 0, 0;
    0, 4, -2, 0, 0, 2;
    0, -2, 4, 0, 0, 0;
    0, 0, 0, 4, 2, -2;
    0, 0, 0, 2, 4, -2;
    0, 2, 0, -2, -2, 4]

/-- `12 D⁻¹`. -/
def k12Dinv : Matrix (Fin 6) (Fin 6) ℤ :=
  !![3, 0, 0, 0, 0, 0;
    0, 8, 4, -2, -2, -6;
    0, 4, 5, -1, -1, -3;
    0, -2, -1, 5, -1, 3;
    0, -2, -1, -1, 5, 3;
    0, -6, -3, 3, 3, 9]

/-- Root vectors in `ℤ⁸` with Gram matrix `D / 2`. -/
def k12Root : Matrix (Fin 8) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0;
    0, 1, -1, 0, 0, 0;
    0, 1, 0, 0, 0, 1;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 1, -1;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0]

theorem k12Frame_eq_fromBlocks : k12Frame = fromBlocks k12A k12B k12Bᵀ k12D := by decide

theorem k12D_transpose : k12Dᵀ = k12D := by decide

theorem k12Dinv_mul_D : k12Dinv * k12D = (12 : ℤ) • 1 := by decide

theorem k12D_mul_Dinv_Bt : k12D * (k12Dinv * k12Bᵀ) = (12 : ℤ) • k12Bᵀ := by decide

theorem k12DinvBt_transpose : (k12Dinv * k12Bᵀ)ᵀ = k12Dinv * k12Bᵀ := by decide

theorem k12A_cert :
    (144 : ℤ) • k12A = (36 : ℤ) • k12Dinv + k12Dinv * k12Bᵀ * k12D * (k12Dinv * k12Bᵀ) := by
  decide

theorem k12Dinv_gram : (6 : ℤ) • k12Dinv = (k12Root * k12Dinv)ᵀ * (k12Root * k12Dinv) := by
  decide

/-! ## The period point -/

/-- `Y = √3 D⁻¹`. -/
noncomputable def k12Y : Matrix (Fin 6) (Fin 6) ℝ := (√3 / 12) • castR k12Dinv

/-- `X = −D⁻¹ Bᵀ`. -/
noncomputable def k12X : Matrix (Fin 6) (Fin 6) ℝ := (-(1 / 12) : ℝ) • castR (k12Dinv * k12Bᵀ)

/-- **The period point of the Coxeter–Todd frame**, `Z = X + iY`. -/
noncomputable def k12Period : Matrix (Fin 6) (Fin 6) ℂ := periodOf k12X k12Y

theorem k12X_transpose : k12Xᵀ = k12X := by
  rw [k12X, transpose_smul, ← castR_transpose, k12DinvBt_transpose]

theorem k12Y_posDef : k12Y.PosDef := by
  have hpsd : (castR k12Dinv).PosSemidef := by
    have h : castR k12Dinv =
        (1 / 6 : ℝ) • ((castR (k12Root * k12Dinv))ᴴ * castR (k12Root * k12Dinv)) := by
      rw [conjTranspose_eq_transpose_of_trivial, ← castR_transpose, ← castR_mul, ← k12Dinv_gram,
        castR_zsmul, smul_smul]
      norm_num
    rw [h]
    exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have hunit : IsUnit (castR k12Dinv) := by
    have h : castR k12Dinv * ((1 / 12 : ℝ) • castR k12D) = 1 := by
      rw [Matrix.mul_smul, ← castR_mul, k12Dinv_mul_D, castR_zsmul, castR_one, smul_smul]
      norm_num
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse h)
  exact ((hpsd.posDef_iff_isUnit).mpr hunit).smul (by positivity)

theorem k12_poissonForm (l : Fin 6 ⊕ Fin 6 → ℤ) :
    poissonForm k12X k12Y k12Y⁻¹ l = (√3)⁻¹ * ((l ⬝ᵥ (k12Frame *ᵥ l) : ℤ) : ℝ) := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hD : (castR k12D)ᵀ = castR k12D := by rw [← castR_transpose, k12D_transpose]
  have hYD : k12Y * ((√3)⁻¹ • castR k12D) = 1 := by
    rw [k12Y, Matrix.smul_mul, Matrix.mul_smul, ← castR_mul, k12Dinv_mul_D, castR_zsmul,
      castR_one, smul_smul, smul_smul]
    convert one_smul ℝ (1 : Matrix (Fin 6) (Fin 6) ℝ) using 2
    push_cast
    field_simp
  have hDX : castR k12D * k12X = -(castR k12B)ᵀ := by
    rw [k12X, Matrix.mul_smul, ← castR_mul, k12D_mul_Dinv_Bt, castR_zsmul, castR_transpose,
      smul_smul]
    norm_num
  have hA : √3 • k12Y + k12Xᵀ * castR k12D * k12X = castR k12A := by
    rw [k12X_transpose, k12Y, k12X]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← castR_mul, ← castR_mul]
    have h := congrArg castR k12A_cert
    rw [castR_zsmul, castR_add, castR_zsmul] at h
    rw [eq_sub_of_add_eq' h.symm, show √3 * (√3 / 12) = (1 / 4 : ℝ) by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num]
    push_cast
    module
  rw [poissonForm_frame h3.ne' hD hYD hDX hA l, k12Frame_eq_fromBlocks, ← castR_dot_mulVec]
  simp only [castR, fromBlocks_map, transpose_map]

/-- The characteristic exponent of `K12Theta` is the sign of the Poisson identity. -/
theorem charExp_eq_poissonSign (m l : Fin 6 ⊕ Fin 6 → ℤ) :
    charExp m l = poissonSign (fun i => m (.inl i)) (fun i => m (.inr i)) l := by
  simp [charExp, poissonSign, charJ, charSwap, fromBlocks_mulVec, dotProduct,
    Fintype.sum_sum_type]
  ring

/-! ## The theta constants -/

/-- The Poisson constant `(2^g det Y)^{-1/2}` does not vanish. -/
theorem poissonConst_inv_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.PosDef) (g : ℕ) : (((√2) ^ g * √Y.det : ℝ) : ℂ)⁻¹ ≠ 0 := by
  have : 0 < (√2) ^ g * √Y.det := mul_pos (by positivity) (Real.sqrt_pos.mpr hY.det_pos)
  exact inv_ne_zero (ofReal_ne_zero.mpr this.ne')

theorem k12_exp_arg (n : ℤ) :
    -((π / 2 : ℝ) : ℂ) * (((√3)⁻¹ * (n : ℝ) : ℝ) : ℂ) = -((π / (2 * √3) : ℝ) : ℂ) * (n : ℂ) := by
  push_cast
  ring

/-- **`|θ[m](Z)|²` at the Coxeter–Todd period point is the signed frame sum.** -/
theorem k12_thetaNull_mul_conj (m : Fin 6 ⊕ Fin 6 → ℤ) :
    thetaNullChar k12Period (fun i => m (.inl i)) (fun i => m (.inr i)) *
        conj (thetaNullChar k12Period (fun i => m (.inl i)) (fun i => m (.inr i))) =
      (((√2) ^ 6 * √k12Y.det : ℝ) : ℂ)⁻¹ * frameCharSum m := by
  rw [k12Period, thetaNullChar_mul_conj k12X_transpose k12Y_posDef, Fintype.card_fin,
    frameCharSum]
  refine congrArg _ (tsum_congr fun l => ?_)
  rw [frameTerm, charExp_eq_poissonSign, k12_poissonForm, k12_exp_arg]

/-- The theta constant `θ[m](Z)` at the Coxeter–Todd period point, `m = (m', m'')`. -/
noncomputable def k12ThetaNull (m : Fin 6 ⊕ Fin 6 → ℤ) : ℂ :=
  thetaNullChar k12Period (fun i => m (.inl i)) (fun i => m (.inr i))

theorem k12_normSq_thetaNull (m : Fin 6 ⊕ Fin 6 → ℤ) :
    ((normSq (k12ThetaNull m) : ℝ) : ℂ) = (((√2) ^ 6 * √k12Y.det : ℝ) : ℂ)⁻¹ * frameCharSum m := by
  rw [← mul_conj]
  exact k12_thetaNull_mul_conj m

/-- **The Coxeter–Todd theta constants.** At the period point of Grushevsky's Coxeter–Todd
sixfold, `|θ[m]|²` takes the values `1 : 1/3 : 1/9` at the characteristics `0`, `k12Char4`,
`k12Char8` (representatives of the three orbits of even characteristics), and `θ[0] ≠ 0`. -/
theorem k12_thetaNull_ratios :
    3 * normSq (k12ThetaNull k12Char4) = normSq (k12ThetaNull 0) ∧
      9 * normSq (k12ThetaNull k12Char8) = normSq (k12ThetaNull 0) ∧
      ((normSq (k12ThetaNull 0) : ℝ) : ℂ) =
        (((√2) ^ 6 * √k12Y.det : ℝ) : ℂ)⁻¹ * (16 / 3 * eisTheta tOne ^ 6) ∧
      normSq (k12ThetaNull 0) ≠ 0 := by
  obtain ⟨h4, h8, hv, h0⟩ := k12_theta_ratios
  have hC := poissonConst_inv_ne_zero k12Y_posDef 6
  refine ⟨?_, ?_, by rw [k12_normSq_thetaNull, hv], fun h => ?_⟩
  · apply ofReal_injective
    push_cast
    rw [k12_normSq_thetaNull, k12_normSq_thetaNull, ← h4]
    ring
  · apply ofReal_injective
    push_cast
    rw [k12_normSq_thetaNull, k12_normSq_thetaNull, ← h8]
    ring
  · have h' := k12_normSq_thetaNull 0
    rw [h, ofReal_zero] at h'
    exact h0 ((mul_eq_zero.mp h'.symm).resolve_left hC)

end TauTrack.Hub.K12ThetaConst
