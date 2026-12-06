module

public import TauTrack.CauchyDirichlet.Matrices
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Redheffer's matrix: the Mertens function as a determinant

The Redheffer matrix of size `N` has entry `1` at `(i, j)` when `j = 1` or `i ∣ j`, and `0`
otherwise (Redheffer 1977). It is the transposed divisor matrix of `ζ` (`dirichletMatrix`,
`CauchyDirichlet/Matrices.lean`) with its first column replaced by ones, and its determinant is the
Mertens function `M(N) = ∑_{n ≤ N} μ(n)`.

The proof works for every arithmetic function with a Dirichlet inverse:

* `det_dirichletMatrix`: the divisor matrix of `g` is lower triangular with diagonal `g(1)`, so
  its determinant is `g(1)^N`.
* `det_updateCol_transpose_dirichletMatrix`: **the generalised Redheffer determinant.** If
  `g * h = 1`, replacing the first column of `D(g)ᵀ` by ones gives a matrix of determinant
  `∑_{n ≤ N} h(n)`, the summatory function of the Dirichlet inverse. By Cramer's rule the
  determinant is the first coordinate of `(D(g)ᵀ)⁻¹ 𝟙 = D(h)ᵀ 𝟙`.
* `redheffer`, `redheffer_eq`: Redheffer's matrix, and that it is `D(ζ)ᵀ` with first column `𝟙`.
* `det_redheffer`: **`det R_N = M(N)`** for `N ≥ 1`.

The Riemann hypothesis is equivalent to `M(N) = O(N^{1/2+ε})` (Littlewood). So it is equivalent to
a growth bound on the determinants of these 0–1 matrices. This file is a modelling object for the
Dirichlet-side linear algebra, not an attack on that bound.
-/

@[expose] public section

open Matrix ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TauTrack.CauchyDirichlet

variable {R : Type*} [CommRing R]

theorem dirichletMatrix_isLowerTriangular (N : ℕ) (g : ArithmeticFunction R) :
    (dirichletMatrix N g).IsLowerTriangular := by
  intro i j hij
  simp only [dirichletMatrix]
  rw [ite_eq_right]
  intro h
  have := Nat.le_of_dvd (Nat.succ_pos _) h
  have hij' : i < j := hij
  omega

/-- The divisor matrix of `g` has determinant `g(1)^N`. -/
theorem det_dirichletMatrix (N : ℕ) (g : ArithmeticFunction R) :
    (dirichletMatrix N g).det = g 1 ^ N := by
  rw [det_of_isLowerTriangular _ (dirichletMatrix_isLowerTriangular N g)]
  simp [dirichletMatrix, Nat.div_self (Nat.succ_pos _)]

/-- **The generalised Redheffer determinant.** If `g(1) = 1` and `g * h = 1`, then `D(g)ᵀ` with its
first column replaced by ones has determinant `∑_{n=1}^{N+1} h(n)`. -/
theorem det_updateCol_transpose_dirichletMatrix (N : ℕ) {g h : ArithmeticFunction R}
    (hg1 : g 1 = 1) (hgh : g * h = 1) :
    ((dirichletMatrix (N + 1) g)ᵀ.updateCol 0 (fun _ => 1)).det =
      ∑ n ∈ Icc 1 (N + 1), h n := by
  set D := (dirichletMatrix (N + 1) g)ᵀ
  set Dh := (dirichletMatrix (N + 1) h)ᵀ
  have hinv : Dh * D = 1 := by
    rw [← transpose_mul, ← dirichletMatrix_mul, hgh, dirichletMatrix_one,
      transpose_one]
  have hdet : D.det = 1 := by rw [det_transpose, det_dirichletMatrix, hg1, one_pow]
  have hcr : cramer D (fun _ => 1) = Dh *ᵥ (fun _ => 1) := by
    have := congrArg (Dh *ᵥ ·) (mulVec_cramer D (fun _ => 1))
    simp only [mulVec_mulVec, hinv, one_mulVec, hdet, one_smul] at this
    exact this
  rw [← cramer_apply, hcr]
  simp only [mulVec, dotProduct, mul_one, Dh, transpose_apply, dirichletMatrix, Fin.val_zero,
    zero_add, one_dvd, ite_true, Nat.div_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => h (j + 1)), Finset.range_eq_Ico,
    Finset.sum_Ico_add' h 0 (N + 1) 1, zero_add]
  rfl

/-! ## Redheffer's matrix and the Mertens function -/

/-- **Redheffer's matrix**: `R(i, j) = 1` if `j = 1` or `i ∣ j`, indices `1, …, N`. -/
def redheffer (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if j.1 = 0 ∨ (i.1 + 1) ∣ (j.1 + 1) then 1 else 0

/-- The Mertens function `M(N) = ∑_{n ≤ N} μ(n)`. -/
def mertens (N : ℕ) : ℤ := ∑ n ∈ Icc 1 N, μ n

/-- Redheffer's matrix is `D(ζ)ᵀ` with its first column replaced by ones. -/
theorem redheffer_eq (N : ℕ) :
    redheffer (N + 1) =
      (dirichletMatrix (N + 1) ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℤ))ᵀ.updateCol 0
        (fun _ => 1) := by
  ext i j
  simp only [redheffer, updateCol_apply, transpose_apply, dirichletMatrix]
  by_cases hj : j = 0
  · subst hj
    simp
  · have hj' : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    rw [ite_eq_right hj]
    simp only [hj', false_or]
    split_ifs with h
    · rw [natCoe_apply, zeta_apply, ite_eq_right]
      · simp
      · exact (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) h) (Nat.succ_pos _)).ne'
    · rfl

/-- **Redheffer's theorem**: `det R_N = M(N)` for `N ≥ 1`. -/
theorem det_redheffer {N : ℕ} (hN : N ≠ 0) : (redheffer N).det = mertens N := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [redheffer_eq, det_updateCol_transpose_dirichletMatrix N (h := (μ : ArithmeticFunction ℤ))
    (by simp) coe_zeta_mul_moebius, mertens]

end TauTrack.CauchyDirichlet
