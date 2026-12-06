module

public import TauTrack.Siegel.Reduction
public import TauCeti.LinearAlgebra.Matrix.Compound
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Every orbit meets Siegel's fundamental domain

`exists_smul_mem_siegelFD`: **for every `Z ∈ ℍ_n` some `γ ∈ Sp(2n, ℤ)` has `γZ ∈ F_n`**
(Siegel 1939).

## The height has a maximum on every orbit

For `γ = (A B; C D)` write `Z = X + iY`, `P = CX + D` and `G = (C D)`.

* `den_mul_mul_conjTranspose`: because `C Dᵀ = D Cᵀ` (the rows of `γ` span a Lagrangian),
  `(CZ + D) Y⁻¹ (CZ + D)ᴴ` is the real matrix `P Y⁻¹ Pᵀ + C Y Cᵀ`. The imaginary part
  `C Pᵀ − P Cᵀ = C Dᵀ − D Cᵀ` vanishes.
* Factor `Y = Rᵀ R` (`exists_factor`, from the spectral theorem). Then
  `P Y⁻¹ Pᵀ + C Y Cᵀ = H Hᵀ` with `H = (C Rᵀ, P R⁻¹) = G K`, where `K = (Rᵀ X R⁻¹; 0 R⁻¹)` is
  invertible and depends only on `Z`. So
  **`|det(CZ + D)|² = det Y · det(H Hᵀ)`** (`normSq_j_eq`), and
  `det Im(γZ) = 1 / det(H Hᵀ)` (`height_smul_eq_inv`).
* Cauchy–Binet (TauCeti's `Matrix.compound_mul`) turns `det(H Hᵀ)` into the quadratic form
  `p ↦ |p K_n|²` in the Plücker vector `p` of `G`. Here `p` is the vector of `n × n` minors of
  the bottom half of `γ`, an integral vector, and `K_n` is the `n`-th compound of `K`. That form
  is positive definite because `K_n` is invertible (`det_HHt_eq_qInt`, `posDef_plucker`).
* An ellipsoid holds finitely many integral points (`finite_qInt_le`). So the values
  `det(H Hᵀ)` have a least element, and **`det Im(γZ)` has a greatest one** (`exists_height_max`).

## Assembly

Move `Z` to a point of greatest height. Then reduce its imaginary part by
`(U 0; 0 U⁻ᵀ)`, using Minkowski's theorem over `ℝ` (`exists_minkowskiReduced`). Then shear its
real part into the cube. The last two steps keep `det Im` (`|det U| = 1`, and translations
do not touch `Y`), so the height condition survives (`heightReduced_smul_of_height_eq`).

## Status (29 Nov 2026)

Complete, with nothing open in this file. The maximum need not be unique. Points where it is
not unique lie on the walls of `F_n`, and those walls are described in `FundamentalDomain.lean`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-! ## Factoring a positive definite matrix -/

/-- **`Y = Rᵀ R` with `R` invertible**, from the spectral theorem. -/
theorem exists_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι ℝ}
    (hY : Y.PosDef) : ∃ R : Matrix ι ι ℝ, IsUnit R ∧ Y = Rᵀ * R := by
  have hs := hY.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix ι ι ℝ := (hY.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hY.1.eigenvalues
  have hev : ∀ i, 0 < ev i := hY.eigenvalues_pos
  let s : ι → ℝ := fun i ↦ √(ev i)
  have hss : ∀ i, s i * s i = ev i := fun i ↦ Real.mul_self_sqrt (hev i).le
  refine ⟨diagonal s * star U, ?_, ?_⟩
  · refine (isUnit_diagonal.mpr ?_).mul ?_
    · exact Pi.isUnit_iff.mpr fun i ↦ (Real.sqrt_pos.mpr (hev i)).ne'.isUnit
    · exact (Unitary.isUnit_coe (U := hY.1.eigenvectorUnitary)).star
  · rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      diagonal_mul_diagonal]
    have hU : (star U)ᵀ = U := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [hU]
    conv_lhs => rw [hs]
    have hd : (RCLike.ofReal ∘ ev : ι → ℝ) = fun i ↦ s i * s i := by
      ext i; simp [hss]
    rw [hd, ← Matrix.mul_assoc]

/-! ## The real form of `(CZ + D) Y⁻¹ (CZ + D)ᴴ` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem eq_re_add_im (Z : Matrix n n ℂ) : Z = cx (Z.map Complex.re) + I • cx (Z.map Complex.im) := by
  ext i j
  apply Complex.ext <;> simp [cx]

theorem conjTranspose_cx (A : Matrix n n ℝ) : (cx A)ᴴ = cx Aᵀ := by
  rw [cx_conjTranspose, cx_transpose]

/-- `(P + iQ) W (P + iQ)ᴴ = P W Pᴴ + Q W Qᴴ + i (Q W Pᴴ − P W Qᴴ)`. -/
theorem add_I_smul_mul_mul (P Q W : Matrix n n ℂ) :
    (P + I • Q) * W * (P + I • Q)ᴴ = P * W * Pᴴ + Q * W * Qᴴ + I • (Q * W * Pᴴ - P * W * Qᴴ) := by
  rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_sub, smul_smul, neg_smul, Complex.I_mul_I, one_smul, mul_neg]
  abel

theorem rows_lagrangian {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ) :
    M.toBlocks₂₁ * M.toBlocks₂₂ᵀ = M.toBlocks₂₂ * M.toBlocks₂₁ᵀ := by
  have hT := SymplecticGroup.transpose_mem hM
  have h : fromBlocks Mᵀ.toBlocks₁₁ Mᵀ.toBlocks₁₂ Mᵀ.toBlocks₂₁ Mᵀ.toBlocks₂₂ ∈
      symplecticGroup n ℝ := by rw [fromBlocks_toBlocks]; exact hT
  obtain ⟨-, r2, -⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  have e1 : Mᵀ.toBlocks₁₂ = M.toBlocks₂₁ᵀ := by ext i j; rfl
  have e2 : Mᵀ.toBlocks₂₂ = M.toBlocks₂₂ᵀ := by ext i j; rfl
  rw [e1, e2, transpose_transpose, transpose_transpose] at r2
  exact r2

/-- For `M = (A B; C D)` real symplectic and `Z = X + iY`:
`(CZ + D) Y⁻¹ (CZ + D)ᴴ = (CX + D) Y⁻¹ (CX + D)ᵀ + C Y Cᵀ`. -/
theorem den_mul_mul_conjTranspose {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    den M Z * cx (Z.map Complex.im)⁻¹ * (den M Z)ᴴ =
      cx ((M.toBlocks₂₁ * Z.map Complex.re + M.toBlocks₂₂) * (Z.map Complex.im)⁻¹ *
          (M.toBlocks₂₁ * Z.map Complex.re + M.toBlocks₂₂)ᵀ +
        M.toBlocks₂₁ * Z.map Complex.im * M.toBlocks₂₁ᵀ) := by
  set X := Z.map Complex.re
  set Y := Z.map Complex.im
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  have hXs : Xᵀ = X := by
    ext i j; simp only [X, transpose_apply, map_apply]; rw [← transpose_apply Z, hZ.1.eq]
  have hYs : Yᵀ = Y := by
    ext i j; simp only [Y, transpose_apply, map_apply]; rw [← transpose_apply Z, hZ.1.eq]
  have hYdet : IsUnit Y.det := hZ.2.det_pos.ne'.isUnit
  have hYY : Y * Y⁻¹ = 1 := mul_nonsing_inv _ hYdet
  have hYY' : Y⁻¹ * Y = 1 := nonsing_inv_mul _ hYdet
  have hden : den M Z = cx (C * X + D) + I • cx (C * Y) := by
    rw [den]
    conv_lhs => rw [eq_re_add_im Z]
    simp only [Matrix.mul_add, Matrix.mul_smul, cx_mul, cx_add, X, Y, C, D]
    abel
  rw [hden, add_I_smul_mul_mul, conjTranspose_cx, conjTranspose_cx, ← cx_mul, ← cx_mul, ← cx_mul,
    ← cx_mul, ← cx_mul, ← cx_mul, ← cx_sub]
  have him : C * Y * Y⁻¹ * (C * X + D)ᵀ - (C * X + D) * Y⁻¹ * (C * Y)ᵀ = 0 := by
    have hL := rows_lagrangian hM
    rw [transpose_mul, hYs, Matrix.mul_assoc C Y, hYY, Matrix.mul_one, Matrix.mul_assoc _ Y⁻¹,
      ← Matrix.mul_assoc Y⁻¹, hYY', Matrix.one_mul, transpose_add, transpose_mul, hXs]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hL]
    abel
  have hre : C * Y * Y⁻¹ * (C * Y)ᵀ = C * Y * Cᵀ := by
    rw [transpose_mul, hYs, Matrix.mul_assoc C Y, hYY, Matrix.mul_one, Matrix.mul_assoc]
  rw [him, cx_zero, smul_zero, add_zero, hre, ← cx_add]

/-! ## `|det(CZ + D)|² = det Y · det(H Hᵀ)` -/

/-- The matrix `K = (Rᵀ  X R⁻¹; 0  R⁻¹)` for `Y = Rᵀ R`. -/
noncomputable def kMat (X R : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks Rᵀ (X * R⁻¹) 0 R⁻¹

/-- `G = (C D)`, the bottom half of `M`. -/
def gMat {R : Type*} (M : Matrix (n ⊕ n) (n ⊕ n) R) : Matrix n (n ⊕ n) R :=
  fromCols M.toBlocks₂₁ M.toBlocks₂₂

theorem det_kMat {X R : Matrix n n ℝ} (hR : IsUnit R) : (kMat X R).det ≠ 0 := by
  rw [kMat, det_fromBlocks_zero₂₁, det_transpose, det_nonsing_inv,
    Ring.inverse_eq_inv']
  have : R.det ≠ 0 := ((isUnit_iff_isUnit_det R).mp hR).ne_zero
  rw [mul_inv_cancel₀ this]
  exact one_ne_zero

theorem gk_mul_transpose {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} {X Y R : Matrix n n ℝ} (hR : IsUnit R)
    (hYR : Y = Rᵀ * R) :
    gMat M * kMat X R * (gMat M * kMat X R)ᵀ =
      (M.toBlocks₂₁ * X + M.toBlocks₂₂) * Y⁻¹ * (M.toBlocks₂₁ * X + M.toBlocks₂₂)ᵀ +
        M.toBlocks₂₁ * Y * M.toBlocks₂₁ᵀ := by
  have hdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hinv : Y⁻¹ = R⁻¹ * R⁻¹ᵀ := by
    rw [hYR, Matrix.mul_inv_rev, transpose_nonsing_inv]
  rw [gMat, kMat, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, hinv, hYR]
  simp only [Matrix.mul_zero, add_zero, transpose_add, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add]
  abel

/-- **`|det(CZ + D)|² = det Y · det(H Hᵀ)`**, `H = G K`. -/
theorem normSq_j_eq {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) {R : Matrix n n ℝ} (hR : IsUnit R)
    (hYR : Z.map Complex.im = Rᵀ * R) :
    Complex.normSq (j M Z) = (Z.map Complex.im).det *
      (gMat M * kMat (Z.map Complex.re) R * (gMat M * kMat (Z.map Complex.re) R)ᵀ).det := by
  have h := congrArg det (den_mul_mul_conjTranspose hM hZ)
  rw [← gk_mul_transpose hR hYR, det_mul, det_mul, det_conjTranspose, det_cx_real, det_cx_real,
    det_nonsing_inv, Ring.inverse_eq_inv'] at h
  have hY0 : ((Z.map Complex.im).det : ℂ) ≠ 0 := by
    exact_mod_cast hZ.2.det_pos.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← h, ← Complex.mul_conj, j, Complex.star_def]
  push_cast
  field_simp

/-- **`det Im(MZ) = 1 / det(H Hᵀ)`.** -/
theorem height_smul_eq_inv (M : symplecticGroup n ℝ) (Z : SiegelUpperHalfSpace n)
    {R : Matrix n n ℝ} (hR : IsUnit R) (hYR : Z.1.map Complex.im = Rᵀ * R) :
    height (M • Z) =
      1 / (gMat M.1 * kMat (Z.1.map Complex.re) R * (gMat M.1 * kMat (Z.1.map Complex.re) R)ᵀ).det := by
  rw [height_smul, normSq_j_eq M.2 Z.2 hR hYR, height]
  have hY : 0 < (Z.1.map Complex.im).det := Z.2.2.det_pos
  field_simp

theorem det_HHt_pos (M : symplecticGroup n ℝ) (Z : SiegelUpperHalfSpace n)
    {R : Matrix n n ℝ} (hR : IsUnit R) (hYR : Z.1.map Complex.im = Rᵀ * R) :
    0 < (gMat M.1 * kMat (Z.1.map Complex.re) R * (gMat M.1 * kMat (Z.1.map Complex.re) R)ᵀ).det := by
  have h := normSq_j_eq M.2 Z.2 hR hYR
  have hj : 0 < Complex.normSq (j M.1 Z.1) := Complex.normSq_pos.mpr (j_ne_zero M.2 Z.2)
  have hY : 0 < (Z.1.map Complex.im).det := Z.2.2.det_pos
  rw [h] at hj
  exact pos_of_mul_pos_right hj hY.le

/-! ## Cauchy–Binet: the Plücker form -/

section Plucker

variable {m : ℕ}

/-- `Fin (m + m) ≃ Fin m ⊕ Fin m`, to give the columns a linear order. -/
abbrev eSum (m : ℕ) : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm

/-- The only `m`-element subset of `Fin m`. -/
def univCard (m : ℕ) : Set.powersetCard (Fin m) m := ⟨Finset.univ, by simp⟩

/-- **The Plücker vector** of the bottom half `G = (C D)` of an integral matrix: its `m × m`
minors. -/
noncomputable def plucker (γ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    Set.powersetCard (Fin (m + m)) m → ℤ :=
  fun J ↦ ((gMat γ).submatrix id (eSum m)).compound m (univCard m) J

/-- The `m`-th compound of `K`. -/
noncomputable def kComp (X R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Set.powersetCard (Fin (m + m)) m) (Set.powersetCard (Fin (m + m)) m) ℝ :=
  ((kMat X R).submatrix (eSum m) (eSum m)).compound m

/-- The Plücker form `K_m K_mᵀ`. -/
noncomputable def pluckerForm (X R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Set.powersetCard (Fin (m + m)) m) (Set.powersetCard (Fin (m + m)) m) ℝ :=
  kComp X R * (kComp X R)ᵀ

theorem gMat_map (γ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    gMat (γ.map (Int.cast : ℤ → ℝ)) = (gMat γ).map (Int.cast : ℤ → ℝ) := by
  ext i (k | k) <;> rfl

/-- **Cauchy–Binet**: `det(H Hᵀ) = q(p)`, the Plücker form at the Plücker vector. -/
theorem det_HHt_eq_qInt (γ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ)
    (X R : Matrix (Fin m) (Fin m) ℝ) :
    (gMat (γ.map (Int.cast : ℤ → ℝ)) * kMat X R *
        (gMat (γ.map (Int.cast : ℤ → ℝ)) * kMat X R)ᵀ).det =
      qInt (pluckerForm X R) (plucker γ) := by
  set e := eSum m
  set G' := (gMat (γ.map (Int.cast : ℤ → ℝ))).submatrix id e
  set K' := (kMat X R).submatrix e e
  have hH : (gMat (γ.map (Int.cast : ℤ → ℝ)) * kMat X R) = (G' * K').submatrix id e.symm := by
    rw [submatrix_mul_equiv]; ext i k; simp
  have hHH : gMat (γ.map (Int.cast : ℤ → ℝ)) * kMat X R *
      (gMat (γ.map (Int.cast : ℤ → ℝ)) * kMat X R)ᵀ = (G' * K') * (G' * K')ᵀ := by
    rw [hH, transpose_submatrix, submatrix_mul_equiv]; simp
  have hG : G'.compound m =
      (((gMat γ).submatrix id e).compound m).map (Int.castRingHom ℝ) := by
    rw [← compound_map]
    congr 1
    ext i k
    simp [G', gMat_map]
  set w : Set.powersetCard (Fin (m + m)) m → ℝ := castv (plucker γ) ᵥ* kComp X R
  have hrow : ∀ J, (G'.compound m * K'.compound m) (univCard m) J = w J := fun J ↦ by
    rw [Matrix.mul_apply, hG]
    simp only [w, vecMul, dotProduct, Matrix.map_apply, castv, plucker, kComp, K', e,
      eq_intCast]
  have rhs : qInt (pluckerForm X R) (plucker γ) = w ⬝ᵥ w := by
    rw [qInt, pluckerForm, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [hHH, ← compound_self_fin_apply _ (univCard m) (univCard m), compound_mul,
    ← compound_transpose, compound_mul, rhs, Matrix.mul_apply, dotProduct]
  simp only [transpose_apply, hrow]

theorem isUnit_kComp {X R : Matrix (Fin m) (Fin m) ℝ} (hR : IsUnit R) : IsUnit (kComp X R) := by
  set K' := (kMat X R).submatrix (eSum m) (eSum m)
  have hdet : IsUnit K'.det := by
    rw [det_submatrix_equiv_self]; exact (det_kMat hR).isUnit
  have h1 : kComp X R * (K'⁻¹).compound m = 1 := by
    rw [kComp, ← compound_mul, mul_nonsing_inv _ hdet, compound_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)

/-- **The Plücker form is positive definite.** -/
theorem posDef_pluckerForm {X R : Matrix (Fin m) (Fin m) ℝ} (hR : IsUnit R) :
    (pluckerForm X R).PosDef := by
  have hinj : Function.Injective (kComp X R).vecMul :=
    vecMul_injective_iff_isUnit.mpr (isUnit_kComp hR)
  have := PosDef.mul_conjTranspose_self _ hinj
  rwa [conjTranspose_eq_transpose_of_trivial] at this

end Plucker

/-! ## The maximum of the height -/

/-- **`det Im` has a greatest value on every orbit of `Sp(2m, ℤ)`.** -/
theorem exists_height_max {m : ℕ} (Z : SiegelUpperHalfSpace (Fin m)) :
    ∃ γ₀ : symplecticGroup (Fin m) ℤ, ∀ γ : symplecticGroup (Fin m) ℤ,
      height (ofInt γ • Z) ≤ height (ofInt γ₀ • Z) := by
  obtain ⟨R, hR, hYR⟩ := exists_factor Z.2.2
  set X := Z.1.map Complex.re
  have key : ∀ γ : symplecticGroup (Fin m) ℤ,
      height (ofInt γ • Z) = 1 / qInt (pluckerForm X R) (plucker γ.1) := fun γ ↦ by
    rw [height_smul_eq_inv _ Z hR hYR, ofInt_val, det_HHt_eq_qInt]
  have hpos : ∀ γ : symplecticGroup (Fin m) ℤ, 0 < qInt (pluckerForm X R) (plucker γ.1) :=
    fun γ ↦ by
      have := det_HHt_pos (ofInt γ) Z hR hYR
      rwa [ofInt_val, det_HHt_eq_qInt] at this
  obtain ⟨γ₀, -, hmin⟩ := exists_min_of_finite_sublevel (qInt (pluckerForm X R))
    (finite_qInt_le (posDef_pluckerForm hR)) (fun γ : symplecticGroup (Fin m) ℤ ↦ plucker γ.1)
    (fun _ ↦ True) ⟨1, trivial⟩
  refine ⟨γ₀, fun γ ↦ ?_⟩
  rw [key, key]
  exact one_div_le_one_div_of_le (hpos γ₀) (hmin γ trivial)

/-! ## Every orbit meets `F_n` -/

theorem heightReduced_smul_of_height_eq {W : SiegelUpperHalfSpace n} (hW : HeightReduced W)
    (δ : symplecticGroup n ℤ) (h : height (ofInt δ • W) = height W) :
    HeightReduced (ofInt δ • W) := by
  rw [heightReduced_iff] at hW ⊢
  intro γ
  rw [← mul_smul, ← map_mul, h]
  exact hW (γ * δ)

theorem im_smul_gT (S : Matrix n n ℤ) (hS : S.IsSymm) (Z : SiegelUpperHalfSpace n) :
    (ofInt (gT S hS) • Z).1.map Complex.im = Z.1.map Complex.im := by
  rw [smul_gT_val]; ext i k; simp

theorem height_smul_gT (S : Matrix n n ℤ) (hS : S.IsSymm) (Z : SiegelUpperHalfSpace n) :
    height (ofInt (gT S hS) • Z) = height Z := by
  rw [height, im_smul_gT]; rfl

theorem height_smul_gU (U : (Matrix n n ℤ)ˣ) (Z : SiegelUpperHalfSpace n) :
    height (ofInt (gU U.1 (U⁻¹).1 (Units.inv_mul U)) • Z) = height Z := by
  have hu : U.1.det = 1 ∨ U.1.det = -1 := Int.isUnit_iff.mp (U.isUnit.map detMonoidHom)
  have hd : (U.1.map (Int.cast : ℤ → ℝ)).det = ((U.1.det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det U.1).symm
  rw [height, height, im_smul_gU, det_mul, det_mul, Matrix.transpose_map, det_transpose, hd]
  rcases hu with h | h <;> simp [h]

/-- **Every orbit of `Sp(2m, ℤ)` on `ℍ_m` meets Siegel's fundamental domain** (Siegel 1939). -/
theorem exists_smul_mem_siegelFD {m : ℕ} (Z : SiegelUpperHalfSpace (Fin m)) :
    ∃ γ : symplecticGroup (Fin m) ℤ, ofInt γ • Z ∈ siegelFD m := by
  obtain ⟨γ₀, hγ₀⟩ := exists_height_max Z
  set W := ofInt γ₀ • Z
  have hW : HeightReduced W := by
    rw [heightReduced_iff]
    intro γ
    rw [← mul_smul, ← map_mul]
    exact hγ₀ (γ * γ₀)
  obtain ⟨U, hU⟩ := exists_minkowskiReduced W.2.2
  set δ := gU U.1 (U⁻¹).1 (Units.inv_mul U)
  set W' := ofInt δ • W
  have hW' : HeightReduced W' := heightReduced_smul_of_height_eq hW δ (height_smul_gU U W)
  have hImW' : W'.1.map Complex.im = transform (W.1.map Complex.im) U.1 := by
    rw [im_smul_gU, transform, Matrix.transpose_map]; rfl
  obtain ⟨S, hS, hshear⟩ := exists_shearReduced W'
  refine ⟨gT S hS * δ * γ₀, ?_⟩
  rw [map_mul, map_mul, mul_smul, mul_smul]
  refine ⟨heightReduced_smul_of_height_eq hW' _ (height_smul_gT S hS W'), ?_, hshear⟩
  rw [im_smul_gT, hImW']
  exact hU

end TauTrack.Siegel
