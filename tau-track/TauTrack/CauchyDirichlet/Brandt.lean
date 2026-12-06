module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Brandt matrix systems on quaternion ideal-class lattices

A finite Brandt system at prime level `N` consists of the half unit counts `wᵢ = |O_R(Iᵢ)^×| / 2`
of the `h` left ideal classes of a maximal order `O₀ ⊂ B_{N,∞}`, together with the integer Brandt
matrices `B(k)` counting norm-`p` subideals, satisfying:

* `row_sum`: `∑ j, B k i j = deg k` (for `T_p`, `deg = p + 1`);
* `detailed_balance`: `w_j · B k i j = w_i · B k j i`;
* `comm`: `B k₁ * B k₂ = B k₂ * B k₁`.

From these three axioms alone we deduce in complete generality:
1. `isHermitian_symmetrize`: `S(k) = W^{-1/2} B(k) W^{1/2}` is real symmetric, so every Brandt
   eigenvalue is real (`symmetrize_mul_eq`).
2. `eisenstein_right_eigenvector` & `mass_left_eigenvector`: `1` is the right Eisenstein vector
   and `(1 / wᵢ)` is the left Eisenstein vector, whose sum is the Eichler–Deuring mass `∑ 1 / wᵢ`.
3. `cusp_orthogonality` & `cusp_subspace_invariant`: every non-Eisenstein eigenvector lies in the
   invariant cusp hyperplane `∑ vᵢ / wᵢ = 0`.
4. `conjugate_pair_vanishing`: if an involution `σ` preserves `w` and a ternary theta assignment
   `Θ`, then any `σ`-anti-invariant vector `v` satisfies `∑ (vᵢ / wᵢ) • Θᵢ = 0`. This is the
   algebraic step behind the vanishing of Gross's weight-3/2 form for `37a1` (`brandt37`) and
   `43a1` (`brandt43`); the input that conjugate classes have the same ternary theta series is a
   hypothesis here, not proved.

The concrete systems `brandt11`, `brandt19`, `brandt23`, `brandt37`, `brandt43` (for `p ∈ {2, 3}`)
are data tables computed by script (`scripts/numerics/cauchy_dirichlet_linear_algebra.py`, from maximal
orders of `B_{N,∞}`). Lean checks the three axioms, the masses `(N − 1)/12` and the Hecke
eigenvalues of `11a1`, `19a1`, `37a1`, `37b1`, `43a1` and of the `ℚ(√5)` and `ℚ(√2)` pairs at 23 and
43; that the tables are the Brandt matrices of those orders is not proved here.

Brandt matrices are Brandt's and Eichler's; the mass formula `∑ 1/wᵢ = (N − 1)/12` is Eichler's;
the weight-3/2 forms and their link to central values are Gross's (*Heights and special values of
L-series*, 1987). No novelty is claimed.
-/

@[expose] public section

open Matrix Finset

namespace TauTrack.CauchyDirichlet

/-- Abstract Brandt matrix system indexed by ideal classes `ι` and operator labels `κ`. -/
structure BrandtSystem (ι : Type*) [Fintype ι] [DecidableEq ι] (κ : Type*) where
  w : ι → ℕ
  w_pos : ∀ i, 0 < w i
  deg : κ → ℤ
  B : κ → Matrix ι ι ℤ
  row_sum : ∀ k i, ∑ j : ι, B k i j = deg k
  detailed_balance : ∀ k i j, (w j : ℤ) * B k i j = (w i : ℤ) * B k j i
  comm : ∀ k₁ k₂, B k₁ * B k₂ = B k₂ * B k₁

namespace BrandtSystem

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} (S : BrandtSystem ι κ)

/-- The Eichler–Deuring mass `∑ i, 1 / wᵢ`. -/
def mass : ℚ := ∑ i : ι, (1 : ℚ) / (S.w i : ℚ)

/-- The symmetrised matrix `S(k)ᵢⱼ = √(wⱼ / wᵢ) · B(k)ᵢⱼ`. -/
noncomputable def symmetrize (k : κ) : Matrix ι ι ℝ :=
  fun i j => Real.sqrt (S.w j : ℝ) / Real.sqrt (S.w i : ℝ) * (S.B k i j : ℝ)

theorem w_cast_pos (i : ι) : (0 : ℝ) < (S.w i : ℝ) := by
  exact_mod_cast S.w_pos i

theorem sqrt_w_pos (i : ι) : 0 < Real.sqrt (S.w i : ℝ) :=
  Real.sqrt_pos.mpr (S.w_cast_pos i)

/-- **Detailed balance makes `W^{-1/2} B(k) W^{1/2}` real symmetric.** -/
theorem isHermitian_symmetrize (k : κ) : (S.symmetrize k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symmetrize]
  have hbal : (S.w j : ℝ) * (S.B k i j : ℝ) = (S.w i : ℝ) * (S.B k j i : ℝ) := by
    exact_mod_cast S.detailed_balance k i j
  have hi : Real.sqrt (S.w i : ℝ) ≠ 0 := (S.sqrt_w_pos i).ne'
  have hj : Real.sqrt (S.w j : ℝ) ≠ 0 := (S.sqrt_w_pos j).ne'
  have hsq_i : Real.sqrt (S.w i : ℝ) * Real.sqrt (S.w i : ℝ) = (S.w i : ℝ) :=
    Real.mul_self_sqrt (S.w_cast_pos i).le
  have hsq_j : Real.sqrt (S.w j : ℝ) * Real.sqrt (S.w j : ℝ) = (S.w j : ℝ) :=
    Real.mul_self_sqrt (S.w_cast_pos j).le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hj hi]
  calc Real.sqrt (S.w i : ℝ) * (S.B k j i : ℝ) * Real.sqrt (S.w i : ℝ)
      = (Real.sqrt (S.w i : ℝ) * Real.sqrt (S.w i : ℝ)) * (S.B k j i : ℝ) := by ring
    _ = (S.w i : ℝ) * (S.B k j i : ℝ) := by rw [hsq_i]
    _ = (S.w j : ℝ) * (S.B k i j : ℝ) := hbal.symm
    _ = (Real.sqrt (S.w j : ℝ) * Real.sqrt (S.w j : ℝ)) * (S.B k i j : ℝ) := by rw [hsq_j]
    _ = Real.sqrt (S.w j : ℝ) * (S.B k i j : ℝ) * Real.sqrt (S.w j : ℝ) := by ring

/-- Explicit similarity `S(k) = W^{-1/2} B(k) W^{1/2}`. -/
theorem symmetrize_mul_eq (k : κ) :
    S.symmetrize k =
      Matrix.diagonal (fun i => (Real.sqrt (S.w i : ℝ))⁻¹) *
        (S.B k).map (Int.cast : ℤ → ℝ) *
        Matrix.diagonal (fun i => Real.sqrt (S.w i : ℝ)) := by
  ext i j
  simp only [symmetrize, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
  ring

/-- The all-ones vector is the right Eisenstein eigenvector with eigenvalue `deg k`. -/
theorem eisenstein_right_eigenvector (k : κ) :
    (S.B k).mulVec (fun _ => (1 : ℤ)) = S.deg k • (fun _ => (1 : ℤ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, S.row_sum k i]

/-- The mass weight `(1 / wᵢ)` is the left Eisenstein eigenvector with eigenvalue `deg k`. -/
theorem mass_left_eigenvector (k : κ) :
    Matrix.vecMul (fun i => (1 : ℚ) / (S.w i : ℚ)) ((S.B k).map (Int.cast : ℤ → ℚ)) =
      (S.deg k : ℚ) • (fun i => (1 : ℚ) / (S.w i : ℚ)) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  have hbal : ∀ i : ι, (1 : ℚ) / (S.w i : ℚ) * (S.B k i j : ℚ) =
      (1 : ℚ) / (S.w j : ℚ) * (S.B k j i : ℚ) := by
    intro i
    have hq : (S.w j : ℚ) * (S.B k i j : ℚ) = (S.w i : ℚ) * (S.B k j i : ℚ) := by
      exact_mod_cast S.detailed_balance k i j
    have hi : (S.w i : ℚ) ≠ 0 := by exact_mod_cast (S.w_pos i).ne'
    have hj : (S.w j : ℚ) ≠ 0 := by exact_mod_cast (S.w_pos j).ne'
    field_simp [hi, hj]
    linarith [hq]
  rw [Finset.sum_congr rfl fun i _ => hbal i, ← Finset.mul_sum]
  have hr : ∑ i : ι, (S.B k j i : ℚ) = (S.deg k : ℚ) := by exact_mod_cast S.row_sum k j
  rw [hr]
  ring

/-- Any eigenvector with eigenvalue `λ ≠ deg k` lies in the cusp hyperplane `∑ vᵢ / wᵢ = 0`. -/
theorem cusp_orthogonality (k : κ) (v : ι → ℚ) (lam : ℚ)
    (hv : ((S.B k).map (Int.cast : ℤ → ℚ)).mulVec v = lam • v) (hlam : lam ≠ (S.deg k : ℚ)) :
    ∑ i : ι, v i / (S.w i : ℚ) = 0 := by
  let u : ι → ℚ := fun i => (1 : ℚ) / (S.w i : ℚ)
  have hdot : dotProduct u (((S.B k).map (Int.cast : ℤ → ℚ)).mulVec v) =
      dotProduct (Matrix.vecMul u ((S.B k).map (Int.cast : ℤ → ℚ))) v := by
    rw [Matrix.dotProduct_mulVec]
  rw [hv, S.mass_left_eigenvector k, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at hdot
  have hdiff : (lam - (S.deg k : ℚ)) * dotProduct u v = 0 := by linarith
  have hzero : dotProduct u v = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam)
  simpa [u, dotProduct, div_eq_mul_inv, mul_comm] using hzero

/-- The cusp hyperplane `∑ vᵢ / wᵢ = 0` is invariant under every Brandt operator `B(k)`. -/
theorem cusp_subspace_invariant (k : κ) (v : ι → ℚ) (hv : ∑ i : ι, v i / (S.w i : ℚ) = 0) :
    ∑ i : ι, (((S.B k).map (Int.cast : ℤ → ℚ)).mulVec v) i / (S.w i : ℚ) = 0 := by
  let u : ι → ℚ := fun i => (1 : ℚ) / (S.w i : ℚ)
  have hsum : ∑ i : ι, (((S.B k).map (Int.cast : ℤ → ℚ)).mulVec v) i / (S.w i : ℚ) =
      dotProduct u (((S.B k).map (Int.cast : ℤ → ℚ)).mulVec v) := by
    simp [u, dotProduct, div_eq_mul_inv, mul_comm]
  have hdot : dotProduct u (((S.B k).map (Int.cast : ℤ → ℚ)).mulVec v) =
      dotProduct (Matrix.vecMul u ((S.B k).map (Int.cast : ℤ → ℚ))) v := by
    rw [Matrix.dotProduct_mulVec]
  rw [hsum, hdot, S.mass_left_eigenvector k, smul_dotProduct, smul_eq_mul]
  have huv : dotProduct u v = 0 := by simpa [u, dotProduct, div_eq_mul_inv, mul_comm] using hv
  rw [huv, mul_zero]

/-- **Conjugate-order vanishing theorem.** If an involution `σ` preserves `w` and the ternary
theta map `Θ : ι → M`, then any `σ`-anti-invariant vector `v` gives `∑ (vᵢ / wᵢ) • Θᵢ = 0`. -/
theorem conjugate_pair_vanishing {M : Type*} [AddCommGroup M] [Module ℚ M]
    (σ : ι ≃ ι) (hw : ∀ i, S.w (σ i) = S.w i)
    (Θ : ι → M) (hΘ : ∀ i, Θ (σ i) = Θ i)
    (v : ι → ℚ) (hv : ∀ i, v (σ i) = -v i) :
    ∑ i : ι, (v i / (S.w i : ℚ)) • Θ i = 0 := by
  set T : M := ∑ i : ι, (v i / (S.w i : ℚ)) • Θ i
  have hneg : T = -T := by
    calc T = ∑ i : ι, (v (σ i) / (S.w (σ i) : ℚ)) • Θ (σ i) :=
          (Equiv.sum_comp σ (fun i => (v i / (S.w i : ℚ)) • Θ i)).symm
      _ = ∑ i : ι, ((-v i) / (S.w i : ℚ)) • Θ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hw i, hΘ i, hv i]
      _ = ∑ i : ι, -((v i / (S.w i : ℚ)) • Θ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [neg_div, neg_smul]
      _ = -∑ i : ι, (v i / (S.w i : ℚ)) • Θ i := Finset.sum_neg_distrib _
      _ = -T := rfl
  have h2 : (2 : ℚ) • T = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel T
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end General

/-! ## Concrete verified prime-level Brandt systems (`p ∈ {2, 3}`) -/

section Concrete

def p23Deg : Bool → ℤ
  | false => 3
  | true => 4

/-- Level 11 (`h = 2`, weights `[2, 3]`, mass `5/6`, cusp `11a1`). -/
def brandt11 : BrandtSystem (Fin 2) Bool where
  w := ![2, 3]
  w_pos i := by fin_cases i <;> decide
  deg := p23Deg
  B := fun b => if b then !![2, 2; 3, 1] else !![1, 2; 3, 0]
  row_sum k i := by cases k <;> fin_cases i <;> decide
  detailed_balance k i j := by cases k <;> fin_cases i <;> fin_cases j <;> decide
  comm k₁ k₂ := by cases k₁ <;> cases k₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem brandt11_mass : brandt11.mass = 5 / 6 := by
  simp [BrandtSystem.mass, brandt11, Fin.sum_univ_two]
  norm_num

theorem brandt11_cusp_a2 :
    (brandt11.B false).mulVec ![2, -3] = (-2 : ℤ) • ![2, -3] := by
  ext i; fin_cases i <;> decide

theorem brandt11_cusp_a3 :
    (brandt11.B true).mulVec ![2, -3] = (-1 : ℤ) • ![2, -3] := by
  ext i; fin_cases i <;> decide

/-- Level 19 (`h = 2`, weights `[2, 1]`, mass `3/2`, cusp `19a1`). -/
def brandt19 : BrandtSystem (Fin 2) Bool where
  w := ![2, 1]
  w_pos i := by fin_cases i <;> decide
  deg := p23Deg
  B := fun b => if b then !![0, 4; 2, 2] else !![1, 2; 1, 2]
  row_sum k i := by cases k <;> fin_cases i <;> decide
  detailed_balance k i j := by cases k <;> fin_cases i <;> fin_cases j <;> decide
  comm k₁ k₂ := by cases k₁ <;> cases k₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem brandt19_mass : brandt19.mass = 3 / 2 := by
  simp [BrandtSystem.mass, brandt19, Fin.sum_univ_two]
  norm_num

theorem brandt19_cusp_a2 :
    (brandt19.B false).mulVec ![2, -1] = (0 : ℤ) • ![2, -1] := by
  ext i; fin_cases i <;> decide

theorem brandt19_cusp_a3 :
    (brandt19.B true).mulVec ![2, -1] = (-2 : ℤ) • ![2, -1] := by
  ext i; fin_cases i <;> decide

/-- Level 23 (`h = 3`, weights `[2, 1, 3]`, mass `11/6`, 2D `ℚ(√5)` cusp space). -/
def brandt23 : BrandtSystem (Fin 3) Bool where
  w := ![2, 1, 3]
  w_pos i := by fin_cases i <;> decide
  deg := p23Deg
  B := fun b => if b then !![0, 2, 2; 1, 3, 0; 3, 0, 1] else !![1, 2, 0; 1, 1, 1; 0, 3, 0]
  row_sum k i := by cases k <;> fin_cases i <;> decide
  detailed_balance k i j := by cases k <;> fin_cases i <;> fin_cases j <;> decide
  comm k₁ k₂ := by cases k₁ <;> cases k₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem brandt23_mass : brandt23.mass = 11 / 6 := by
  simp [BrandtSystem.mass, brandt23, Fin.sum_univ_three]
  norm_num

/-- **Irrational `ℚ(√5)` Hecke polynomial at level 23:** on the cusp hyperplane `∑ vᵢ / wᵢ = 0`,
`(B(2)² + B(2) - 1) v = 0`. -/
theorem brandt23_cusp_charpoly (v : Fin 3 → ℚ)
    (hv : ∑ i : Fin 3, v i / (brandt23.w i : ℚ) = 0) :
    (((brandt23.B false * brandt23.B false + brandt23.B false - 1).map (Int.cast : ℤ → ℚ))).mulVec v = 0 := by
  rw [Fin.sum_univ_three] at hv
  change v 0 / 2 + v 1 / 1 + v 2 / 3 = 0 at hv
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, brandt23,
      Matrix.one_apply] <;>
    linarith

/-- Level 37 (`h = 3`, weights `[1, 1, 1]`, mass `3`, rank-1 `37a1` and rank-0 `37b1`). -/
def brandt37 : BrandtSystem (Fin 3) Bool where
  w := ![1, 1, 1]
  w_pos i := by fin_cases i <;> decide
  deg := p23Deg
  B := fun b => if b then !![2, 1, 1; 1, 0, 3; 1, 3, 0] else !![1, 1, 1; 1, 0, 2; 1, 2, 0]
  row_sum k i := by cases k <;> fin_cases i <;> decide
  detailed_balance k i j := by cases k <;> fin_cases i <;> fin_cases j <;> decide
  comm k₁ k₂ := by cases k₁ <;> cases k₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem brandt37_mass : brandt37.mass = 3 := by
  simp [BrandtSystem.mass, brandt37, Fin.sum_univ_three]
  norm_num

theorem brandt37a1_a2 :
    (brandt37.B false).mulVec ![0, 1, -1] = (-2 : ℤ) • ![0, 1, -1] := by
  ext i; fin_cases i <;> decide

theorem brandt37a1_a3 :
    (brandt37.B true).mulVec ![0, 1, -1] = (-3 : ℤ) • ![0, 1, -1] := by
  ext i; fin_cases i <;> decide

theorem brandt37b1_a2 :
    (brandt37.B false).mulVec ![-2, 1, 1] = (0 : ℤ) • ![-2, 1, 1] := by
  ext i; fin_cases i <;> decide

theorem brandt37b1_a3 :
    (brandt37.B true).mulVec ![-2, 1, 1] = (1 : ℤ) • ![-2, 1, 1] := by
  ext i; fin_cases i <;> decide

/-- **Why `37a1` vanishes on conjugate-order ternary theta series**: `![0, 1, -1]` is
anti-invariant under swapping classes `1 ↔ 2`. -/
theorem brandt37a1_ternary_vanishes {M : Type*} [AddCommGroup M] [Module ℚ M]
    (Θ : Fin 3 → M) (h12 : Θ 1 = Θ 2) :
    ∑ i : Fin 3, ((![(0 : ℚ), 1, -1] i) / (brandt37.w i : ℚ)) • Θ i = 0 := by
  refine brandt37.conjugate_pair_vanishing (Equiv.swap 1 2)
    (fun i => by fin_cases i <;> rfl)
    Θ (fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h12])
    ![0, 1, -1] (fun i => by fin_cases i <;> decide)

/-- Level 43 (`h = 4`, weights `[2, 1, 1, 1]`, mass `7/2`, rank-1 `43a1` + `ℚ(√2)` Galois pair). -/
def brandt43 : BrandtSystem (Fin 4) Bool where
  w := ![2, 1, 1, 1]
  w_pos i := by fin_cases i <;> decide
  deg := p23Deg
  B := fun b => if b then
    !![0, 0, 2, 2; 0, 2, 1, 1; 1, 1, 0, 2; 1, 1, 2, 0]
  else
    !![1, 2, 0, 0; 1, 0, 1, 1; 0, 1, 0, 2; 0, 1, 2, 0]
  row_sum k i := by cases k <;> fin_cases i <;> decide
  detailed_balance k i j := by cases k <;> fin_cases i <;> fin_cases j <;> decide
  comm k₁ k₂ := by cases k₁ <;> cases k₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem brandt43_mass : brandt43.mass = 7 / 2 := by
  simp [BrandtSystem.mass, brandt43, Fin.sum_univ_four]
  norm_num

theorem brandt43a1_a2 :
    (brandt43.B false).mulVec ![0, 0, -1, 1] = (-2 : ℤ) • ![0, 0, -1, 1] := by
  ext i; fin_cases i <;> decide

theorem brandt43a1_a3 :
    (brandt43.B true).mulVec ![0, 0, -1, 1] = (-2 : ℤ) • ![0, 0, -1, 1] := by
  ext i; fin_cases i <;> decide

/-- **Why `43a1` vanishes on conjugate-order ternary theta series.** -/
theorem brandt43a1_ternary_vanishes {M : Type*} [AddCommGroup M] [Module ℚ M]
    (Θ : Fin 4 → M) (h23 : Θ 2 = Θ 3) :
    ∑ i : Fin 4, ((![(0 : ℚ), 0, -1, 1] i) / (brandt43.w i : ℚ)) • Θ i = 0 := by
  refine brandt43.conjugate_pair_vanishing (Equiv.swap 2 3)
    (fun i => by fin_cases i <;> rfl)
    Θ (fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h23])
    ![0, 0, -1, 1] (fun i => by fin_cases i <;> decide)

/-- **Irrational `ℚ(√2)` Hecke polynomial at level 43:** on the conjugation-symmetric cusp
subspace (`v 2 = v 3` and `∑ vᵢ / wᵢ = 0`), `(B(2)² - 2) v = 0`. -/
theorem brandt43_sym_cusp_charpoly (v : Fin 4 → ℚ)
    (hv_cusp : ∑ i : Fin 4, v i / (brandt43.w i : ℚ) = 0) (hsym : v 2 = v 3) :
    ((brandt43.B false * brandt43.B false).map (Int.cast : ℤ → ℚ)).mulVec v = (2 : ℚ) • v := by
  rw [Fin.sum_univ_four] at hv_cusp
  change v 0 / 2 + v 1 / 1 + v 2 / 1 + v 3 / 1 = 0 at hv_cusp
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, brandt43] <;>
    linarith

end Concrete

end BrandtSystem

end TauTrack.CauchyDirichlet
