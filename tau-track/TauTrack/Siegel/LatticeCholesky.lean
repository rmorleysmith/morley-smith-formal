module

public import TauTrack.Siegel.ThetaCoeff
public import TauTrack.Siegel.ThetaInversionLattice
public import TauTrack.Siegel.DegreeOne
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
import Mathlib.Tactic

/-!
# Rational-Cholesky Euclidean Lattice Engine (Ranks 3 and 4)

Embeds positive-definite symmetric integer Gram matrices of ranks `3` and `4` into
`EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 4)` via rational triangular square
completion (Cholesky factorization):

1. **Rank-4 Even Quaternary Engine (`PosDefEvenQuaternary`, `evenQuaternaryLattice`)**:
   - `PosDefEvenQuaternary G`: symmetric even `4 × 4` integer matrix admitting a rational
     Cholesky decomposition `G = Uᵀ · diag(d) · U` with `d_k > 0` and unit upper-triangular `U`.
   - `PosDefEvenQuaternary.ofSquares`: constructs the witness from explicit rational parameters.
   - `PosDefEvenQuaternary.ofPosDef`: automatically constructs the rational Cholesky witness via
     exact Schur complements from positivity `∀ x ≠ 0, xᵀ G x > 0` over `ℚ`.
   - `quatCholeskyVec`, `quatCholeskyBasis`, `evenQuaternaryLattice`, `quatCoordEquiv`,
     `isEven_evenQuaternaryLattice`, `repNumber_evenQuaternaryLattice`,
     `hasSum_siegelTheta_evenQuaternaryLattice`, `summable_norm_fourier_evenQuaternaryLattice`,
     `covolume_evenQuaternaryLattice`, `siegelTheta_fricke_evenQuaternaryLattice`,
     `siegelTheta_m1_eq_thetaSeries_realModel`, and `coord_sq_le_of_mul_diag`.

2. **Rank-3 Even Ternary Engine (`PosDefTernary`, `evenTernaryLattice`)**:
   - `PosDefTernary S`: Sylvester positivity witness (`S₀₀ > 0`, `S₀₀ S₁₁ - S₀₁² > 0`, `det S > 0`)
     for a symmetric `3 × 3` integer matrix `S` representing the even Gram matrix `2 • S`.
   - `ternaryCholeskyVec`, `ternaryCholeskyBasis`, `ternaryLatticeVec`, `evenTernaryLattice`,
     `ternaryLatticeEquiv`, `isEven_evenTernaryLattice`, and
     `representationNumber_evenTernaryLattice`.
-/

@[expose] public section

open Matrix Complex Filter Topology Module
open UpperHalfPlane hiding I
open scoped Real RealInnerProductSpace MatrixGroups BigOperators

namespace TauTrack.Siegel

open TauCeti TauCeti.IntegralLattice

/-! ## Section 1: Rank-4 Even Quaternary Euclidean Lattice Engine -/

/-- Rational Cholesky positivity and evenness witness for a `4 × 4` integer Gram matrix `G`:
`G` is symmetric with even diagonal and has a rational triangular completion of squares
`G = Uᵀ · diag(d) · U` with `d_k > 0` and `U` unit upper-triangular. -/
class PosDefEvenQuaternary (G : Matrix (Fin 4) (Fin 4) ℤ) : Prop where
  symm : G.IsSymm
  even_diag : ∀ i : Fin 4, Even (G i i)
  exists_cholesky :
    ∃ (d : Fin 4 → ℚ) (U : Matrix (Fin 4) (Fin 4) ℚ),
      (∀ k : Fin 4, 0 < d k) ∧
      (∀ i : Fin 4, U i i = 1) ∧
      (∀ i j : Fin 4, j < i → U i j = 0) ∧
      G.map (Int.cast : ℤ → ℚ) = Uᵀ * Matrix.diagonal d * U

/-- Unit upper-triangular `4 × 4` rational matrix from its six above-diagonal entries. -/
def upperUnit4 (l01 l02 l03 l12 l13 l23 : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, l01, l02, l03; 0, 1, l12, l13; 0, 0, 1, l23; 0, 0, 0, 1]

/-- Constructor building `PosDefEvenQuaternary G` from rational square-completion parameters. -/
theorem PosDefEvenQuaternary.ofSquares {G : Matrix (Fin 4) (Fin 4) ℤ}
    (hsymm : G.IsSymm) (heven : ∀ i : Fin 4, Even (G i i))
    {d0 d1 d2 d3 : ℚ} (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (l01 l02 l03 l12 l13 l23 : ℚ)
    (hG : G.map (Int.cast : ℤ → ℚ) =
      (upperUnit4 l01 l02 l03 l12 l13 l23)ᵀ * Matrix.diagonal ![d0, d1, d2, d3] *
        upperUnit4 l01 l02 l03 l12 l13 l23) :
    PosDefEvenQuaternary G where
  symm := hsymm
  even_diag := heven
  exists_cholesky :=
    ⟨![d0, d1, d2, d3], upperUnit4 l01 l02 l03 l12 l13 l23,
      fun k ↦ by fin_cases k <;> assumption,
      fun i ↦ by fin_cases i <;> rfl,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [upperUnit4] at hij ⊢,
      hG⟩

private theorem upperUnit4_mul_diag_mul_self (d0 d1 d2 d3 l01 l02 l03 l12 l13 l23 : ℚ) :
    (upperUnit4 l01 l02 l03 l12 l13 l23)ᵀ * Matrix.diagonal ![d0, d1, d2, d3] *
        upperUnit4 l01 l02 l03 l12 l13 l23 =
      !![d0, d0 * l01, d0 * l02, d0 * l03;
         d0 * l01, d0 * l01 ^ 2 + d1, d0 * l01 * l02 + d1 * l12, d0 * l01 * l03 + d1 * l13;
         d0 * l02, d0 * l01 * l02 + d1 * l12, d0 * l02 ^ 2 + d1 * l12 ^ 2 + d2,
           d0 * l02 * l03 + d1 * l12 * l13 + d2 * l23;
         d0 * l03, d0 * l01 * l03 + d1 * l13, d0 * l02 * l03 + d1 * l12 * l13 + d2 * l23,
           d0 * l03 ^ 2 + d1 * l13 ^ 2 + d2 * l23 ^ 2 + d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperUnit4, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
      -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring

private theorem quad_upperUnit4_diag (d0 d1 d2 d3 l01 l02 l03 l12 l13 l23 : ℚ) (x : Fin 4 → ℚ) :
    ∑ i, x i * ∑ j, ((upperUnit4 l01 l02 l03 l12 l13 l23)ᵀ * Matrix.diagonal ![d0, d1, d2, d3] *
        upperUnit4 l01 l02 l03 l12 l13 l23) i j * x j =
      d0 * (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3) ^ 2 +
      d1 * (x 1 + l12 * x 2 + l13 * x 3) ^ 2 +
      d2 * (x 2 + l23 * x 3) ^ 2 +
      d3 * x 3 ^ 2 := by
  rw [upperUnit4_mul_diag_mul_self]
  simp [Fin.sum_univ_four]
  ring

/-- Automatic rational Cholesky constructor via exact Schur complements: any symmetric even
`4 × 4` integer matrix that is positive definite on `ℚ⁴ \ {0}` satisfies
`PosDefEvenQuaternary G`. -/
theorem PosDefEvenQuaternary.ofPosDef {G : Matrix (Fin 4) (Fin 4) ℤ}
    (hsymm : G.IsSymm) (heven : ∀ i : Fin 4, Even (G i i))
    (hpos : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * x j) :
    PosDefEvenQuaternary G := by
  set M : Fin 4 → Fin 4 → ℚ := fun i j ↦ (G i j : ℚ)
  have h10 : M 1 0 = M 0 1 := by simp [M, hsymm.apply 0 1]
  have h20 : M 2 0 = M 0 2 := by simp [M, hsymm.apply 0 2]
  have h30 : M 3 0 = M 0 3 := by simp [M, hsymm.apply 0 3]
  have h21 : M 2 1 = M 1 2 := by simp [M, hsymm.apply 1 2]
  have h31 : M 3 1 = M 1 3 := by simp [M, hsymm.apply 1 3]
  have h32 : M 3 2 = M 2 3 := by simp [M, hsymm.apply 2 3]
  have hq : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, M i j * x j := hpos
  set d0 : ℚ := M 0 0 with hd0_def
  have hd0 : 0 < d0 := by
    have h := hq ![1, 0, 0, 0] (by intro h0; have := congrFun h0 0; norm_num at this)
    simpa [hd0_def, Fin.sum_univ_four] using h
  set l01 : ℚ := M 0 1 / d0
  set l02 : ℚ := M 0 2 / d0
  set l03 : ℚ := M 0 3 / d0
  have h01 : d0 * l01 = M 0 1 := mul_div_cancel₀ _ hd0.ne'
  have h02 : d0 * l02 = M 0 2 := mul_div_cancel₀ _ hd0.ne'
  have h03 : d0 * l03 = M 0 3 := mul_div_cancel₀ _ hd0.ne'
  set d1 : ℚ := M 1 1 - d0 * l01 ^ 2 with hd1_def
  set s12 : ℚ := M 1 2 - d0 * l01 * l02 with hs12
  set s13 : ℚ := M 1 3 - d0 * l01 * l03 with hs13
  set s22 : ℚ := M 2 2 - d0 * l02 ^ 2 with hs22
  set s23 : ℚ := M 2 3 - d0 * l02 * l03 with hs23
  set s33 : ℚ := M 3 3 - d0 * l03 ^ 2 with hs33
  have hd1 : 0 < d1 := by
    have h := hq ![-l01, 1, 0, 0] (by intro h0; have := congrFun h0 1; norm_num at this)
    refine lt_of_lt_of_eq h ?_
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, mul_one, one_mul, h10]
    linear_combination -hd0_def * l01 ^ 2 + 2 * l01 * h01 - hd1_def
  set l12 : ℚ := s12 / d1
  set l13 : ℚ := s13 / d1
  have h12 : d1 * l12 = s12 := mul_div_cancel₀ _ hd1.ne'
  have h13 : d1 * l13 = s13 := mul_div_cancel₀ _ hd1.ne'
  set d2 : ℚ := s22 - d1 * l12 ^ 2 with hd2_def
  set t23 : ℚ := s23 - d1 * l12 * l13 with ht23
  set t33 : ℚ := s33 - d1 * l13 ^ 2 with ht33
  have hd2 : 0 < d2 := by
    have h := hq ![l01 * l12 - l02, -l12, 1, 0]
      (by intro h0; have := congrFun h0 2; norm_num at this)
    refine lt_of_lt_of_eq h ?_
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, mul_one, one_mul, h10, h20, h21]
    linear_combination
      -(l01 * l12 - l02) ^ 2 * hd0_def +
      2 * (l01 * l12 - l02) * l12 * h01 -
      2 * (l01 * l12 - l02) * h02 -
      l12 ^ 2 * hd1_def +
      2 * l12 * (h12 + hs12) -
      (hd2_def + hs22)
  set l23 : ℚ := t23 / d2
  have h23 : d2 * l23 = t23 := mul_div_cancel₀ _ hd2.ne'
  set d3 : ℚ := t33 - d2 * l23 ^ 2 with hd3_def
  have hfact : G.map (Int.cast : ℤ → ℚ) =
      (upperUnit4 l01 l02 l03 l12 l13 l23)ᵀ * Matrix.diagonal ![d0, d1, d2, d3] *
        upperUnit4 l01 l02 l03 l12 l13 l23 := by
    rw [upperUnit4_mul_diag_mul_self]
    ext i j
    fin_cases i <;> fin_cases j
    · change M 0 0 = d0; exact hd0_def.symm
    · change M 0 1 = d0 * l01; exact h01.symm
    · change M 0 2 = d0 * l02; exact h02.symm
    · change M 0 3 = d0 * l03; exact h03.symm
    · change M 1 0 = d0 * l01; rw [h10]; exact h01.symm
    · change M 1 1 = d0 * l01 ^ 2 + d1; linear_combination -hd1_def
    · change M 1 2 = d0 * l01 * l02 + d1 * l12; linear_combination -h12 - hs12
    · change M 1 3 = d0 * l01 * l03 + d1 * l13; linear_combination -h13 - hs13
    · change M 2 0 = d0 * l02; rw [h20]; exact h02.symm
    · change M 2 1 = d0 * l01 * l02 + d1 * l12; rw [h21]; linear_combination -h12 - hs12
    · change M 2 2 = d0 * l02 ^ 2 + d1 * l12 ^ 2 + d2; linear_combination -hd2_def - hs22
    · change M 2 3 = d0 * l02 * l03 + d1 * l12 * l13 + d2 * l23
      linear_combination -h23 - ht23 - hs23
    · change M 3 0 = d0 * l03; rw [h30]; exact h03.symm
    · change M 3 1 = d0 * l01 * l03 + d1 * l13; rw [h31]; linear_combination -h13 - hs13
    · change M 3 2 = d0 * l02 * l03 + d1 * l12 * l13 + d2 * l23
      rw [h32]; linear_combination -h23 - ht23 - hs23
    · change M 3 3 = d0 * l03 ^ 2 + d1 * l13 ^ 2 + d2 * l23 ^ 2 + d3
      linear_combination -hd3_def - ht33 - hs33
  have hd3 : 0 < d3 := by
    let v : Fin 4 → ℚ :=
      ![-l01 * (l12 * l23 - l13) + l02 * l23 - l03, l12 * l23 - l13, -l23, 1]
    have hv : v ≠ 0 := by intro h0; have := congrFun h0 3; norm_num [v] at this
    have h := hq v hv
    have hentry : ∀ i j : Fin 4, M i j =
        ((upperUnit4 l01 l02 l03 l12 l13 l23)ᵀ * Matrix.diagonal ![d0, d1, d2, d3] *
          upperUnit4 l01 l02 l03 l12 l13 l23) i j := fun i j ↦ congrFun (congrFun hfact i) j
    have hMv : ∑ i, v i * ∑ j, M i j * v j = d3 := by
      simp_rw [hentry]
      rw [quad_upperUnit4_diag]
      simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    linarith
  exact PosDefEvenQuaternary.ofSquares hsymm heven hd0 hd1 hd2 hd3 l01 l02 l03 l12 l13 l23 hfact

section QuaternaryEngine

noncomputable def choleskyD (G : Matrix (Fin 4) (Fin 4) ℤ)
    [h : PosDefEvenQuaternary G] : Fin 4 → ℚ :=
  h.exists_cholesky.choose

noncomputable def choleskyU (G : Matrix (Fin 4) (Fin 4) ℤ)
    [h : PosDefEvenQuaternary G] : Matrix (Fin 4) (Fin 4) ℚ :=
  h.exists_cholesky.choose_spec.choose

private theorem choleskyD_pos (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    ∀ k : Fin 4, 0 < choleskyD G k :=
  h.exists_cholesky.choose_spec.choose_spec.1

private theorem choleskyU_diag (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    ∀ i : Fin 4, choleskyU G i i = 1 :=
  h.exists_cholesky.choose_spec.choose_spec.2.1

private theorem choleskyU_lower (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    ∀ i j : Fin 4, j < i → choleskyU G i j = 0 :=
  h.exists_cholesky.choose_spec.choose_spec.2.2.1

private theorem cholesky_eq (G : Matrix (Fin 4) (Fin 4) ℤ) [h : PosDefEvenQuaternary G] :
    G.map (Int.cast : ℤ → ℚ) = (choleskyU G)ᵀ * Matrix.diagonal (choleskyD G) * choleskyU G :=
  h.exists_cholesky.choose_spec.choose_spec.2.2.2

/-- The four Cholesky generators in `EuclideanSpace ℝ (Fin 4)` realizing Gram matrix `G`. -/
noncomputable def quatCholeskyVec (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ↦ √(choleskyD G k : ℝ) * (choleskyU G k j : ℝ)

/-- Exact Euclidean inner product of the Cholesky generators:
`⟪quatCholeskyVec G i, quatCholeskyVec G j⟫ = G i j`. -/
theorem inner_quatCholeskyVec (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (i j : Fin 4) :
    ⟪quatCholeskyVec G i, quatCholeskyVec G j⟫ = (G i j : ℝ) := by
  have hrat : (G i j : ℚ) = ∑ k : Fin 4, choleskyU G k i * choleskyD G k * choleskyU G k j := by
    have h := congrFun (congrFun (cholesky_eq G) i) j
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using h
  have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
  rw [Rat.cast_intCast, Rat.cast_sum] at hcast
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, quatCholeskyVec]
  rw [hcast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdk : (0 : ℝ) ≤ (choleskyD G k : ℝ) :=
    Rat.cast_nonneg.mpr (choleskyD_pos G k).le
  push_cast
  calc
    (√(choleskyD G k : ℝ) * (choleskyU G k j : ℝ)) *
        (√(choleskyD G k : ℝ) * (choleskyU G k i : ℝ)) =
      (√(choleskyD G k : ℝ) * √(choleskyD G k : ℝ)) *
        (choleskyU G k i : ℝ) * (choleskyU G k j : ℝ) := by ring
    _ = (choleskyU G k i : ℝ) * (choleskyD G k : ℝ) * (choleskyU G k j : ℝ) := by
      rw [Real.mul_self_sqrt hdk]; ring

/-- Real linear independence of the triangular Cholesky vectors `quatCholeskyVec G`. -/
theorem linearIndependent_quatCholeskyVec (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    LinearIndependent ℝ (quatCholeskyVec G) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrow (k : Fin 4) : ∑ j : Fin 4, c j * (choleskyU G k j : ℝ) = 0 := by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v k) hc
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      quatCholeskyVec] at hk
    have hpull :
        c 0 * (√(choleskyD G k : ℝ) * (choleskyU G k 0 : ℝ)) +
          c 1 * (√(choleskyD G k : ℝ) * (choleskyU G k 1 : ℝ)) +
          c 2 * (√(choleskyD G k : ℝ) * (choleskyU G k 2 : ℝ)) +
          c 3 * (√(choleskyD G k : ℝ) * (choleskyU G k 3 : ℝ)) =
        √(choleskyD G k : ℝ) * ∑ j : Fin 4, c j * (choleskyU G k j : ℝ) := by
      rw [Fin.sum_univ_four]; ring
    rw [hpull] at hk
    have hsqrt : √(choleskyD G k : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr (choleskyD_pos G k))
    exact (mul_eq_zero.mp hk).resolve_left hsqrt
  have hUdiag (i : Fin 4) : (choleskyU G i i : ℝ) = 1 := by
    rw [choleskyU_diag G i]; norm_num
  have hUlow (i j : Fin 4) (h : j < i) : (choleskyU G i j : ℝ) = 0 := by
    rw [choleskyU_lower G i j h]; norm_num
  have hc3 : c 3 = 0 := by
    have h3 := hrow 3
    rw [Fin.sum_univ_four, hUlow 3 0 (by decide), hUlow 3 1 (by decide),
      hUlow 3 2 (by decide), hUdiag 3] at h3
    linarith
  have hc2 : c 2 = 0 := by
    have h2 := hrow 2
    rw [Fin.sum_univ_four, hUlow 2 0 (by decide), hUlow 2 1 (by decide),
      hUdiag 2, hc3] at h2
    linarith
  have hc1 : c 1 = 0 := by
    have h1 := hrow 1
    rw [Fin.sum_univ_four, hUlow 1 0 (by decide), hUdiag 1, hc2, hc3] at h1
    linarith
  have hc0 : c 0 = 0 := by
    have h0 := hrow 0
    rw [Fin.sum_univ_four, hUdiag 0, hc1, hc2, hc3] at h0
    linarith
  intro i
  fin_cases i
  exacts [hc0, hc1, hc2, hc3]

/-- `quatCholeskyVec G` as an `ℝ`-basis of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def quatCholeskyBasis (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_quatCholeskyVec G) (by simp)

/-- The rank-4 even Euclidean lattice `L(G) ⊂ ℝ⁴` spanned over `ℤ` by `quatCholeskyVec G`. -/
noncomputable def evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℤ (Set.range (quatCholeskyVec G))

/-- The ambient `ℤ`-linear coordinate map `(Fin 4 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def quatLatticeLinearMap (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    (Fin 4 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 4) where
  toFun x := ∑ j : Fin 4, x j • quatCholeskyVec G j
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' m x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem quatLatticeLinearMap_injective (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    Function.Injective (quatLatticeLinearMap G) := by
  intro x y hxy
  have hsub : ∑ j : Fin 4, ((x j - y j : ℤ) : ℝ) • quatCholeskyVec G j = 0 := by
    have h0 : quatLatticeLinearMap G (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    simpa only [quatLatticeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Int.cast_smul_eq_zsmul] using h0
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_quatCholeskyVec G)
    (fun j ↦ ((x j - y j : ℤ) : ℝ)) hsub
  ext j
  have hj : (x j - y j : ℤ) = 0 := by exact_mod_cast hlin j
  exact sub_eq_zero.mp hj

theorem range_quatLatticeLinearMap (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    LinearMap.range (quatLatticeLinearMap G) = evenQuaternaryLattice G := by
  ext v
  rw [LinearMap.mem_range, evenQuaternaryLattice, Submodule.mem_span_range_iff_exists_fun]
  rfl

/-- Coordinate `ℤ`-linear equivalence `(Fin 4 → ℤ) ≃ₗ[ℤ] evenQuaternaryLattice G`. -/
noncomputable def quatCoordEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    (Fin 4 → ℤ) ≃ₗ[ℤ] evenQuaternaryLattice G :=
  (LinearEquiv.ofInjective (quatLatticeLinearMap G) (quatLatticeLinearMap_injective G)).trans
    (LinearEquiv.ofEq _ _ (range_quatLatticeLinearMap G))

@[simp]
theorem coe_quatCoordEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (x : Fin 4 → ℤ) :
    (quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)) =
      ∑ j : Fin 4, x j • quatCholeskyVec G j :=
  rfl

/-- Bilinear inner product formula on `evenQuaternaryLattice G` in integer coordinates. -/
theorem inner_quatCoordEquiv (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    (x y : Fin 4 → ℤ) :
    ⟪(quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)),
      (quatCoordEquiv G y : EuclideanSpace ℝ (Fin 4))⟫ =
      ∑ i : Fin 4, ∑ j : Fin 4, (G i j : ℝ) * (x i : ℝ) * (y j : ℝ) := by
  have hz (m : ℤ) (v : EuclideanSpace ℝ (Fin 4)) : m • v = (m : ℝ) • v :=
    (Int.cast_smul_eq_zsmul ℝ m v).symm
  rw [coe_quatCoordEquiv, coe_quatCoordEquiv, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hz, hz, real_inner_smul_left, real_inner_smul_right, inner_quatCholeskyVec]
  ring

/-- Integer dot-product form of `inner_quatCoordEquiv`. -/
theorem inner_quatCoordEquiv_eq_dotProduct (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] (x y : Fin 4 → ℤ) :
    ⟪(quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)),
      (quatCoordEquiv G y : EuclideanSpace ℝ (Fin 4))⟫ =
      ((dotProduct x (G.mulVec y) : ℤ) : ℝ) := by
  rw [inner_quatCoordEquiv]
  simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **`evenQuaternaryLattice G` is an even `ℤ`-lattice (`‖v‖² ∈ 2ℤ`).** -/
theorem isEven_evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [hG : PosDefEvenQuaternary G] :
    ZLattice.IsEven (evenQuaternaryLattice G) := by
  rw [ZLattice.isEven_iff]
  intro v hv
  set x : Fin 4 → ℤ := (quatCoordEquiv G).symm ⟨v, hv⟩
  have hvx : v = (quatCoordEquiv G x : EuclideanSpace ℝ (Fin 4)) := by
    exact congrArg Subtype.val ((quatCoordEquiv G).apply_symm_apply ⟨v, hv⟩).symm
  rw [hvx, ← real_inner_self_eq_norm_sq, inner_quatCoordEquiv_eq_dotProduct]
  obtain ⟨r0, hr0⟩ := hG.even_diag 0
  obtain ⟨r1, hr1⟩ := hG.even_diag 1
  obtain ⟨r2, hr2⟩ := hG.even_diag 2
  obtain ⟨r3, hr3⟩ := hG.even_diag 3
  have hs10 : G 1 0 = G 0 1 := hG.symm.apply 0 1
  have hs20 : G 2 0 = G 0 2 := hG.symm.apply 0 2
  have hs30 : G 3 0 = G 0 3 := hG.symm.apply 0 3
  have hs21 : G 2 1 = G 1 2 := hG.symm.apply 1 2
  have hs31 : G 3 1 = G 1 3 := hG.symm.apply 1 3
  have hs32 : G 3 2 = G 2 3 := hG.symm.apply 2 3
  refine ⟨r0 * x 0 * x 0 + r1 * x 1 * x 1 + r2 * x 2 * x 2 + r3 * x 3 * x 3 +
    G 0 1 * x 0 * x 1 + G 0 2 * x 0 * x 2 + G 0 3 * x 0 * x 3 +
    G 1 2 * x 1 * x 2 + G 1 3 * x 1 * x 3 + G 2 3 * x 2 * x 3, ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    hr0, hr1, hr2, hr3, hs10, hs20, hs30, hs21, hs31, hs32]
  push_cast
  ring

noncomputable instance instDiscreteTopologyEvenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    DiscreteTopology (evenQuaternaryLattice G) :=
  (isEven_evenQuaternaryLattice G).discreteTopology

instance instIsZLatticeEvenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ)
    [PosDefEvenQuaternary G] :
    IsZLattice ℝ (evenQuaternaryLattice G) where
  span_top := by
    rw [evenQuaternaryLattice, Submodule.span_span_of_tower]
    have hrange : Set.range (quatCholeskyVec G) = Set.range (quatCholeskyBasis G) := by
      simp [quatCholeskyBasis]
    rw [hrange]
    exact (quatCholeskyBasis G).span_eq

/-- **All-genera Gram matrix representation numbers**: for every finite index type `n` and integral
matrix `T : Matrix n n ℤ`, `repNumber (evenQuaternaryLattice G) T` counts `n`-tuples `X` in `ℤ⁴`
with `(X i)ᵀ G (X j) = T i j`. -/
theorem repNumber_evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℤ) :
    Siegel.repNumber (evenQuaternaryLattice G) (T.map (Int.cast : ℤ → ℝ)) =
      Nat.card {X : n → (Fin 4 → ℤ) // ∀ i j : n, dotProduct (X i) (G.mulVec (X j)) = T i j} := by
  rw [Siegel.repNumber]
  let e : (n → (Fin 4 → ℤ)) ≃ (n → evenQuaternaryLattice G) :=
    Equiv.piCongrRight fun _ ↦ (quatCoordEquiv G).toEquiv
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm fun x ↦ ?_)
  constructor
  · intro hx i j
    have hij := congrFun (congrFun hx i) j
    rw [Siegel.gramL_apply, Matrix.map_apply] at hij
    have he : ∀ k : n, quatCoordEquiv G (e.symm x k) = x k :=
      fun k ↦ (quatCoordEquiv G).apply_symm_apply (x k)
    rw [← he i, ← he j, inner_quatCoordEquiv_eq_dotProduct] at hij
    exact Int.cast_injective hij
  · intro hX
    ext i j
    rw [Siegel.gramL_apply, Matrix.map_apply]
    have he : ∀ k : n, quatCoordEquiv G (e.symm x k) = x k :=
      fun k ↦ (quatCoordEquiv G).apply_symm_apply (x k)
    rw [← he i, ← he j, inner_quatCoordEquiv_eq_dotProduct, hX i j]

/-- **All-genera Fourier expansion of `siegelTheta (evenQuaternaryLattice G)`** whenever
`(Z.map Complex.im).PosDef`. -/
theorem hasSum_siegelTheta_evenQuaternaryLattice
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : (Z.map Complex.im).PosDef) :
    HasSum
      (fun T : Matrix n n ℤ ↦
        (Nat.card {X : n → (Fin 4 → ℤ) //
          ∀ i j : n, dotProduct (X i) (G.mulVec (X j)) = T i j} : ℂ) *
          cexp (π * I * Siegel.fpair T Z))
      (Siegel.siegelTheta (evenQuaternaryLattice G) Z) := by
  have h := Siegel.hasSum_repNumber (isEven_evenQuaternaryLattice G)
    (fun T : Matrix n n ℤ ↦ cexp (π * I * Siegel.fpair T Z))
    (fun x : n → evenQuaternaryLattice G ↦ Siegel.thetaTerm x Z)
    (fun x T hx ↦ Siegel.thetaTerm_eq_of_gramL hx Z)
    (Siegel.summable_thetaTerm (evenQuaternaryLattice G) hZ).hasSum
  rw [Siegel.siegelTheta]
  refine h.congr_fun fun T ↦ ?_
  rw [nsmul_eq_mul, repNumber_evenQuaternaryLattice G T]

/-- Absolute summability of the grouped Gram-matrix Fourier series of `evenQuaternaryLattice G`. -/
theorem summable_norm_fourier_evenQuaternaryLattice
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : (Z.map Complex.im).PosDef) :
    Summable fun T : Matrix n n ℤ ↦
      ‖(Siegel.repNumber (evenQuaternaryLattice G) (T.map (Int.cast : ℤ → ℝ)) : ℂ) *
        cexp (π * I * Siegel.fpair T Z)‖ := by
  have h := Siegel.hasSum_repNumber (isEven_evenQuaternaryLattice G)
    (fun T : Matrix n n ℤ ↦ ‖cexp (π * I * Siegel.fpair T Z)‖)
    (fun x : n → evenQuaternaryLattice G ↦ ‖Siegel.thetaTerm x Z‖)
    (fun x T hx ↦ by rw [Siegel.thetaTerm_eq_of_gramL hx])
    (Siegel.summable_norm_thetaTerm (evenQuaternaryLattice G) hZ).hasSum
  refine h.summable.congr fun T ↦ ?_
  rw [norm_mul, Complex.norm_natCast, nsmul_eq_mul]

/-- The covolume of `evenQuaternaryLattice G` is `√(det G)`. -/
theorem covolume_evenQuaternaryLattice (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    ZLattice.covolume (evenQuaternaryLattice G) = √(G.det : ℝ) := by
  let b : Module.Basis (Fin 4) ℤ (evenQuaternaryLattice G) :=
    (Pi.basisFun ℤ (Fin 4)).map (quatCoordEquiv G)
  have hsq : ZLattice.covolume (evenQuaternaryLattice G) ^ 2 = (G.det : ℝ) := by
    rw [ZLattice.covolume_sq_eq_det_gram (evenQuaternaryLattice G) b]
    have hgram : (Matrix.gram ℝ fun i : Fin 4 ↦ (b i : EuclideanSpace ℝ (Fin 4))) =
        G.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp only [Matrix.gram_apply, b, Module.Basis.map_apply, Matrix.map_apply,
        inner_quatCoordEquiv_eq_dotProduct]
      simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hgram]
    simpa using (RingHom.map_det (Int.castRingHom ℝ) G).symm
  have hnn : 0 ≤ ZLattice.covolume (evenQuaternaryLattice G) :=
    (ZLattice.covolume_pos (evenQuaternaryLattice G) MeasureTheory.volume).le
  rw [← hsq, Real.sqrt_sq hnn]

/-- **All-genera Fricke / Poisson inversion for `evenQuaternaryLattice G`** (rank `4 = 2 * 2`,
weight `k = 2`). -/
theorem siegelTheta_fricke_evenQuaternaryLattice
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : Siegel.IsSiegel Z) {N : ℝ} (hN : 0 < N) :
    Siegel.siegelTheta (evenQuaternaryLattice G) (-((N : ℂ) • Z)⁻¹) =
      ((ZLattice.covolume (evenQuaternaryLattice G) : ℂ) ^ Fintype.card n)⁻¹ *
        (-I) ^ (Fintype.card n * 2) * (N : ℂ) ^ (Fintype.card n * 2) * Z.det ^ 2 *
        Siegel.siegelTheta (ZLattice.dual (evenQuaternaryLattice G)) ((N : ℂ) • Z) :=
  Siegel.siegelTheta_fricke (evenQuaternaryLattice G)
    (k := 2) (by rw [finrank_euclideanSpace_fin]) hZ hN

/-- Bridge from `siegelTheta (evenQuaternaryLattice G) (DegreeOne.m1 τ)` to `ZLattice.thetaSeries`
of the rational `IntegralLattice` real model. -/
theorem siegelTheta_m1_eq_thetaSeries_realModel
    (G : Matrix (Fin 4) (Fin 4) ℤ) [hG : PosDefEvenQuaternary G]
    (hPos : (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG.symm).IsPosDef) (τ : ℍ) :
    Siegel.siegelTheta (evenQuaternaryLattice G) (Siegel.DegreeOne.m1 (τ : ℂ)) =
      ZLattice.thetaSeries
        ((ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG.symm).realModel hPos) τ := by
  let L₀ := ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG.symm
  let e1 : (Fin 4 → ℤ) ≃ₗ[ℤ] evenQuaternaryLattice G := quatCoordEquiv G
  let e2 : (Fin 4 → ℤ) ≃ₗ[ℤ] L₀.realModel hPos :=
    (ofGramMatrixBasisFunEquiv G hG.symm).trans (L₀.realModelCarrierEquiv hPos)
  rw [Siegel.siegelTheta_m1, ZLattice.thetaSeries_apply, ZLattice.thetaSeries_apply,
    ← e1.toEquiv.tsum_eq, ← e2.toEquiv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [LinearEquiv.coe_toEquiv]
  have h1 : ‖(e1 x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ((dotProduct x (G.mulVec x) : ℤ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_quatCoordEquiv_eq_dotProduct]
  have h2 : ‖(e2 x : L₀.RealModelSpace hPos)‖ ^ 2 = ((dotProduct x (G.mulVec x) : ℤ) : ℝ) := by
    dsimp only [e2, LinearEquiv.trans_apply]
    rw [L₀.coe_realModelCarrierEquiv, L₀.norm_sq_realModelMap, norm_apply,
      coe_ofGramMatrixBasisFunEquiv_apply, form_ofGramMatrix_basisFun_apply]
    simp only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [h1, h2]

/-- Cauchy–Schwarz coordinate box bound for any `PosDefEvenQuaternary G` with integer scaled
inverse `G * A = diag(N)` (`N > 0`): `N * x_i² ≤ (xᵀ G x) * A_{ii}`. -/
theorem coord_sq_le_of_mul_diag (G A : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G]
    {N : ℕ} (hN : 0 < N) (hGA : G * A = Matrix.diagonal fun _ ↦ (N : ℤ))
    (x : Fin 4 → ℤ) (i : Fin 4) :
    (N : ℤ) * (x i) ^ 2 ≤ dotProduct x (G.mulVec x) * A i i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let u : EuclideanSpace ℝ (Fin 4) := quatCoordEquiv G x
  let w : EuclideanSpace ℝ (Fin 4) := quatCoordEquiv G (fun j ↦ A j i)
  have hrow : ∀ k : Fin 4, ∑ j : Fin 4, G k j * A j i = if k = i then (N : ℤ) else 0 := by
    intro k
    have hk := congrFun (congrFun hGA k) i
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hk
  have huw : ⟪u, w⟫ = (N : ℝ) * (x i : ℝ) := by
    rw [inner_quatCoordEquiv_eq_dotProduct]
    have hdot : dotProduct x (G.mulVec fun j ↦ A j i) = (N : ℤ) * x i := by
      simp only [dotProduct, Matrix.mulVec, hrow, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hdot]
    push_cast
    ring
  have hww : ⟪w, w⟫ = (A i i : ℝ) * (N : ℝ) := by
    rw [inner_quatCoordEquiv_eq_dotProduct]
    have hdot : dotProduct (fun j ↦ A j i) (G.mulVec fun j ↦ A j i) = A i i * (N : ℤ) := by
      simp only [dotProduct, Matrix.mulVec, hrow, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hdot]
    push_cast
    ring
  have huu : ⟪u, u⟫ = ((dotProduct x (G.mulVec x) : ℤ) : ℝ) :=
    inner_quatCoordEquiv_eq_dotProduct G x x
  have hcs := real_inner_mul_inner_self_le u w
  rw [huw, huu, hww] at hcs
  have hreal : (N : ℝ) * (x i : ℝ) ^ 2 ≤ ((dotProduct x (G.mulVec x) : ℤ) : ℝ) * (A i i : ℝ) := by
    nlinarith
  exact_mod_cast hreal

end QuaternaryEngine

/-! ## Section 2: Rank-3 Even Ternary Euclidean Lattice Engine -/

/-- Sylvester positivity class for a symmetric `3 × 3` integer matrix `S` representing a
positive-definite ternary quadratic form (whose even lattice has Gram matrix `2 • S`). -/
class PosDefTernary (S : Matrix (Fin 3) (Fin 3) ℤ) : Prop where
  symm : S.IsSymm
  pos₁ : 0 < S 0 0
  pos₂ : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2
  pos₃ : 0 < S.det

/-- Explicit Cholesky basis vectors in `EuclideanSpace ℝ (Fin 3)` realizing the even Gram matrix
`2 • S` (`⟪b_i, b_j⟫ = 2 S_{ij}`). -/
noncomputable def ternaryCholeskyVec (S : Matrix (Fin 3) (Fin 3) ℤ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![√(2 * (S 0 0 : ℝ)), 0, 0]
  | 1 => WithLp.toLp 2
      ![√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ),
        √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)), 0]
  | 2 => WithLp.toLp 2
      ![√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ),
        √2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)),
        √(2 * (S.det : ℝ) / ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))]

/-- **Gram matrix identity of the ternary Cholesky embedding**:
`⟪ternaryCholeskyVec S i, ternaryCholeskyVec S j⟫ = 2 * S i j`. -/
theorem inner_ternaryCholeskyVec {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (i j : Fin 3) :
    ⟪ternaryCholeskyVec S i, ternaryCholeskyVec S j⟫ = 2 * (S i j : ℝ) := by
  have hm₁ : (0 : ℝ) < (S 0 0 : ℝ) := Int.cast_pos.mpr hS.pos₁
  have hm₂ : (0 : ℝ) < ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) := Int.cast_pos.mpr hS.pos₂
  have hm₂_ne : (S 0 0 : ℝ) * (S 1 1 : ℝ) - (S 0 1 : ℝ) ^ 2 ≠ 0 := by
    exact_mod_cast hS.pos₂.ne'
  have hm₃ : (0 : ℝ) < (S.det : ℝ) := Int.cast_pos.mpr hS.pos₃
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  have hsqrt₁ : √(S 0 0 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₁
  have hdet_eq : (S.det : ℝ) =
      (S 0 0 : ℝ) * ((S 1 1 : ℝ) * (S 2 2 : ℝ) - (S 1 2 : ℝ) ^ 2) -
        (S 0 1 : ℝ) * ((S 0 1 : ℝ) * (S 2 2 : ℝ) - (S 1 2 : ℝ) * (S 0 2 : ℝ)) +
        (S 0 2 : ℝ) * ((S 0 1 : ℝ) * (S 1 2 : ℝ) - (S 1 1 : ℝ) * (S 0 2 : ℝ)) := by
    rw [Matrix.det_fin_three, hs10, hs20, hs21]
    push_cast
    ring
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  fin_cases i <;> fin_cases j <;>
    simp only [ternaryCholeskyVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, Fin.zero_eta,
      Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
  · exact Real.mul_self_sqrt (by positivity)
  · rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 1 : ℝ) * hsq2
  · rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 2 : ℝ) * hsq2
  · rw [hs10, Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 1 : ℝ) * hsq2
  · have h1 : (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) ^ 2 / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) ^ 2 * hsq2
    rw [h1, Real.mul_self_sqrt (by positivity)]
    push_cast
    field_simp [hm₁.ne']
    ring
  · have h1 : (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) * (S 0 2 : ℝ) / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) * (S 0 2 : ℝ) * hsq2
    have h2 : (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) *
        √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) / (S 0 0 : ℝ) := by
      rw [Real.sqrt_mul hm₁.le, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have hm2_sqrt : √((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₂
      have hsq1 : √(S 0 0 : ℝ) ^ 2 = (S 0 0 : ℝ) := Real.sq_sqrt hm₁.le
      have hsq2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      field_simp [hsqrt₁, hm2_sqrt]
      rw [hsq2', hsq1]
      ring
    rw [h1, h2]
    push_cast
    field_simp [hm₁.ne']
    ring
  · rw [hs20, Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 2 : ℝ) * hsq2
  · rw [hs21]
    have h1 : (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) * (S 0 2 : ℝ) / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) * (S 0 2 : ℝ) * hsq2
    have h2 : √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) *
        (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) / (S 0 0 : ℝ) := by
      rw [Real.sqrt_mul hm₁.le, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have hm2_sqrt : √((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₂
      have hsq1 : √(S 0 0 : ℝ) ^ 2 = (S 0 0 : ℝ) := Real.sq_sqrt hm₁.le
      have hsq2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      field_simp [hsqrt₁, hm2_sqrt]
      rw [hsq2', hsq1]
      ring
    rw [h1, h2]
    push_cast
    field_simp [hm₁.ne']
    ring
  · have h1 : (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 2 : ℝ) ^ 2 / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 2 : ℝ) ^ 2 * hsq2
    have h2 : (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) *
        (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) ^ 2 /
          ((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (mul_pos hm₁ hm₂).le]
      congr 1
      linear_combination ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) ^ 2 * hsq2
    rw [h1, h2, Real.mul_self_sqrt (by positivity), hdet_eq]
    push_cast
    field_simp [hm₁.ne', hm₂_ne]
    ring

/-- The `ℤ`-linear combination `a • b₀ + b • b₁ + c • b₂` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ternaryLatticeVec (S : Matrix (Fin 3) (Fin 3) ℤ) (v : ℤ × ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  v.1 • ternaryCholeskyVec S 0 + v.2.1 • ternaryCholeskyVec S 1 +
    v.2.2 • ternaryCholeskyVec S 2

/-- **Norm-square formula**: `‖ternaryLatticeVec S (a, b, c)‖² = 2 · (vᵀ S v)`. -/
theorem norm_sq_ternaryLatticeVec_dotProduct {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (v : ℤ × ℤ × ℤ) :
    ‖ternaryLatticeVec S v‖ ^ 2 =
      2 * ((dotProduct ![v.1, v.2.1, v.2.2] (S.mulVec ![v.1, v.2.1, v.2.2]) : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  have hz (m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : m • x = (m : ℝ) • x :=
    (Int.cast_smul_eq_zsmul ℝ m x).symm
  simp only [ternaryLatticeVec, hz, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_ternaryCholeskyVec]
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hs10, hs20, hs21]
  push_cast
  ring

/-- The even rank-3 Euclidean lattice `L(2S) ⊂ ℝ³` spanned over `ℤ` by `ternaryCholeskyVec S`. -/
noncomputable def evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range (ternaryCholeskyVec S))

theorem ternaryLatticeVec_mem (S : Matrix (Fin 3) (Fin 3) ℤ) (v : ℤ × ℤ × ℤ) :
    ternaryLatticeVec S v ∈ evenTernaryLattice S := by
  refine add_mem (add_mem ?_ ?_) ?_ <;>
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _

theorem mem_evenTernaryLattice_iff (S : Matrix (Fin 3) (Fin 3) ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ evenTernaryLattice S ↔ ∃ v : ℤ × ℤ × ℤ, ternaryLatticeVec S v = x := by
  rw [evenTernaryLattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(c 0, c 1, c 2), ?_⟩
    simp [ternaryLatticeVec, Fin.sum_univ_three]
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨![a, b, c], ?_⟩
    simp [ternaryLatticeVec, Fin.sum_univ_three]

/-- **`evenTernaryLattice S` is an even `ℤ`-lattice (`‖x‖² ∈ 2ℤ`).** -/
theorem isEven_evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    ZLattice.IsEven (evenTernaryLattice S) := by
  rw [ZLattice.isEven_iff]
  intro x hx
  obtain ⟨v, rfl⟩ := (mem_evenTernaryLattice_iff S x).mp hx
  exact ⟨dotProduct ![v.1, v.2.1, v.2.2] (S.mulVec ![v.1, v.2.1, v.2.2]),
    norm_sq_ternaryLatticeVec_dotProduct v⟩

noncomputable instance instDiscreteTopologyEvenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] : DiscreteTopology (evenTernaryLattice S) :=
  (isEven_evenTernaryLattice S).discreteTopology

/-- Real linear independence of the triangular Cholesky vectors `ternaryCholeskyVec S`. -/
theorem linearIndependent_ternaryCholeskyVec (S : Matrix (Fin 3) (Fin 3) ℤ)
    [hS : PosDefTernary S] :
    LinearIndependent ℝ (ternaryCholeskyVec S) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm₁ : (0 : ℝ) < (S 0 0 : ℝ) := Int.cast_pos.mpr hS.pos₁
  have hm₂ : (0 : ℝ) < ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) := Int.cast_pos.mpr hS.pos₂
  have hm₃ : (0 : ℝ) < (S.det : ℝ) := Int.cast_pos.mpr hS.pos₃
  have hd₀ : √(2 * (S 0 0 : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hd₁ : √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hd₂ : √(2 * (S.det : ℝ) / ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    ternaryCholeskyVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add] at h0 h1 h2
  have hc2 : c 2 = 0 := (mul_eq_zero.mp h2).resolve_right hd₂
  rw [hc2, zero_mul, add_zero] at h1 h0
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hd₁
  rw [hc1, zero_mul, add_zero] at h0
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hd₀
  intro i
  fin_cases i
  exacts [hc0, hc1, hc2]

/-- `ternaryCholeskyVec S` forms an `ℝ`-basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ternaryCholeskyBasis (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_ternaryCholeskyVec S) (by simp)

theorem ternaryLatticeVec_injective (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    Function.Injective (ternaryLatticeVec S) := by
  intro v w h
  have hz (m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : m • x = (m : ℝ) • x :=
    (Int.cast_smul_eq_zsmul ℝ m x).symm
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_ternaryCholeskyVec S)
    ![((v.1 - w.1 : ℤ) : ℝ), ((v.2.1 - w.2.1 : ℤ) : ℝ), ((v.2.2 - w.2.2 : ℤ) : ℝ)] <| by
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) (sub_eq_zero.mpr h)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ternaryLatticeVec, hz,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        Int.cast_sub] at hj ⊢
      linarith
  have h0' : ((v.1 - w.1 : ℤ) : ℝ) = 0 := by simpa using hlin 0
  have h1' : ((v.2.1 - w.2.1 : ℤ) : ℝ) = 0 := by simpa using hlin 1
  have h2' : ((v.2.2 - w.2.2 : ℤ) : ℝ) = 0 := by simpa using hlin 2
  have h0 : v.1 = w.1 := sub_eq_zero.mp (by exact_mod_cast h0')
  have h1 : v.2.1 = w.2.1 := sub_eq_zero.mp (by exact_mod_cast h1')
  have h2 : v.2.2 = w.2.2 := sub_eq_zero.mp (by exact_mod_cast h2')
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- `ℤ³ ≃ evenTernaryLattice S` via `ternaryLatticeVec S`. -/
noncomputable def ternaryLatticeEquiv (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    ℤ × ℤ × ℤ ≃ evenTernaryLattice S :=
  Equiv.ofBijective (fun v ↦ ⟨ternaryLatticeVec S v, ternaryLatticeVec_mem S v⟩)
    ⟨fun v w h ↦ ternaryLatticeVec_injective S (Subtype.ext_iff.mp h),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨v, rfl⟩ := (mem_evenTernaryLattice_iff S x).mp hx
        exact ⟨v, rfl⟩⟩

/-- `evenTernaryLattice S` spans `EuclideanSpace ℝ (Fin 3)` over `ℝ`, hence is a full
`ℤ`-lattice. -/
instance instIsZLatticeEvenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    IsZLattice ℝ (evenTernaryLattice S) where
  span_top := by
    rw [evenTernaryLattice, Submodule.span_span_of_tower]
    have hrange : Set.range (ternaryCholeskyVec S) = Set.range (ternaryCholeskyBasis S) := by
      simp [ternaryCholeskyBasis]
    rw [hrange]
    exact (ternaryCholeskyBasis S).span_eq

/-- Genus-1 shell representation count of `evenTernaryLattice S` at norm `2m`:
`#{x ∈ evenTernaryLattice S | ‖x‖² = 2m} = #{v ∈ ℤ³ | vᵀ S v = m}`. -/
theorem representationNumber_evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S]
    (m : ℤ) :
    Nat.card {x : evenTernaryLattice S // ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2 * (m : ℝ)} =
      Nat.card {v : ℤ × ℤ × ℤ //
        dotProduct ![v.1, v.2.1, v.2.2] (S.mulVec ![v.1, v.2.1, v.2.2]) = m} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (ternaryLatticeEquiv S).symm fun x ↦ ?_)
  have hx : (x : EuclideanSpace ℝ (Fin 3)) = ternaryLatticeVec S ((ternaryLatticeEquiv S).symm x) := by
    have heq := congrArg Subtype.val ((ternaryLatticeEquiv S).apply_symm_apply x).symm
    exact heq
  rw [hx, norm_sq_ternaryLatticeVec_dotProduct]
  constructor
  · intro h
    have h' : ((dotProduct ![(ternaryLatticeEquiv S).symm x |>.1,
        (ternaryLatticeEquiv S).symm x |>.2.1,
        (ternaryLatticeEquiv S).symm x |>.2.2]
        (S.mulVec ![(ternaryLatticeEquiv S).symm x |>.1,
          (ternaryLatticeEquiv S).symm x |>.2.1,
          (ternaryLatticeEquiv S).symm x |>.2.2]) : ℤ) : ℝ) = (m : ℝ) := by
      linarith
    exact Int.cast_injective h'
  · intro h
    rw [h]

end TauTrack.Siegel
