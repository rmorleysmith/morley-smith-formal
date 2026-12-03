module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Stationarity and symmetry of modular-invariant functions at elliptic points

Proofs of the eight statements in `EllipticStationarity.Challenge`.
-/

@[expose] public section

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace MorleySmithFormal.EllipticStationarity

def S : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by decide⟩

def ST : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by decide⟩

noncomputable def rhoC : ℂ := ⟨-1 / 2, √3 / 2⟩

noncomputable def rho : ℍ := ⟨rhoC, by simp [rhoC]⟩

noncomputable def rot120 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, -(√3 / 2); √3 / 2, -1 / 2]

def reflX : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]

noncomputable def normForm (z : ℍ) (m n : ℤ) : ℝ :=
  ((m : ℝ) * z.re + n) ^ 2 / z.im + (m : ℝ) ^ 2 * z.im

theorem S_smul_I : S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [S]

theorem ST_smul_rho : ST • rho = rho := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : (rhoC + 1 : ℂ) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp [rhoC] at this
    norm_num at this
  simp only [ST, rho, UpperHalfPlane.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  simp only [zero_mul, one_mul, zero_add]
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp [rhoC, Complex.mul_re, Complex.add_re]
    nlinarith [hsq]
  · simp [rhoC, Complex.mul_im, Complex.add_im]
    ring

private theorem normForm_eq_normSq_div (z : ℍ) (m n : ℤ) :
    normForm z m n = Complex.normSq ((m : ℂ) * z + n) / z.im := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  have hz : (z : ℂ) = ⟨z.re, z.im⟩ := by apply Complex.ext <;> simp
  rw [normForm, hz]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
  field_simp

theorem normForm_smul (γ : SL(2, ℤ)) (z : ℍ) (m n : ℤ) :
    normForm (γ • z) m n =
      normForm z (m * γ 0 0 + n * γ 1 0) (m * γ 0 1 + n * γ 1 1) := by
  rw [normForm_eq_normSq_div, normForm_eq_normSq_div]
  set a : ℂ := ((γ 0 0 : ℤ) : ℂ)
  set b : ℂ := ((γ 0 1 : ℤ) : ℂ)
  set c : ℂ := ((γ 1 0 : ℤ) : ℂ)
  set d : ℂ := ((γ 1 1 : ℤ) : ℂ)
  set D : ℂ := c * z + d
  have hD0 : D ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    have h2 : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = D := by
      simp [UpperHalfPlane.denom, D, c, d]
    rwa [h2] at h
  have hcoe : ((γ • z : ℍ) : ℂ) = (a * z + b) / D := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [a, b, D, c, d]
  have him : (γ • z).im = z.im / Complex.normSq D := by
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  have hlin : (m : ℂ) * ((γ • z : ℍ) : ℂ) + n =
      (((m * γ 0 0 + n * γ 1 0 : ℤ) : ℂ) * z + ((m * γ 0 1 + n * γ 1 1 : ℤ) : ℂ)) / D := by
    rw [hcoe]
    push_cast
    field_simp
    dsimp [D, a, b, c, d]
    ring
  rw [hlin, him, Complex.normSq_div]
  have hns : Complex.normSq D ≠ 0 := (Complex.normSq_pos.mpr hD0).ne'
  have hy : z.im ≠ 0 := z.im_pos.ne'
  field_simp

theorem fderiv_eq_zero_of_mobius_inv {f : ℂ → ℝ} {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℝ} {z₀ α : ℂ}
    (hf : HasFDerivAt f L z₀) (hg : HasDerivAt g α z₀) (hfix : g z₀ = z₀) (hα : α ≠ 1)
    (hinv : ∀ᶠ z in nhds z₀, f (g z) = f z) : L = 0 := by
  have hgF := hg.hasFDerivAt.restrictScalars ℝ
  have hf_at : HasFDerivAt f L (g z₀) := by rwa [hfix]
  have hcomp := hf_at.comp z₀ hgF
  have hf_eq : HasFDerivAt (fun z => f (g z)) L z₀ := hf.congr_of_eventuallyEq hinv
  have hL := hcomp.unique hf_eq
  ext w
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hw' := DFunLike.congr_fun hL ((α - 1)⁻¹ * w)
  change L (((α - 1)⁻¹ * w) • α) = L ((α - 1)⁻¹ * w) at hw'
  rw [smul_eq_mul] at hw'
  have hsub : ((α - 1)⁻¹ * w) * α - (α - 1)⁻¹ * w = w := by
    field_simp
  have hlin : L (((α - 1)⁻¹ * w) * α - (α - 1)⁻¹ * w) =
      L (((α - 1)⁻¹ * w) * α) - L ((α - 1)⁻¹ * w) := L.map_sub _ _
  rw [hsub, hw', sub_self] at hlin
  exact hlin

theorem fderiv_eq_zero_at_I {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L Complex.I) (hinv : ∀ z : ℂ, 0 < z.im → f (-1 / z) = f z) :
    L = 0 := by
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hg0 : HasDerivAt (fun z : ℂ => (-1 : ℂ) / z)
      ((0 * Complex.I - (-1) * 1) / Complex.I ^ 2) Complex.I :=
    (hasDerivAt_const Complex.I (-1 : ℂ)).div (hasDerivAt_id Complex.I) hI0
  have hderiv : (0 * Complex.I - (-1) * 1) / Complex.I ^ 2 = (-1 : ℂ) := by
    simp [Complex.I_sq]
  rw [hderiv] at hg0
  have hfix : (-1 : ℂ) / Complex.I = Complex.I := by
    rw [div_eq_iff hI0]
    simp [Complex.I_mul_I]
  have hnhds : ∀ᶠ z in nhds Complex.I, f (-1 / z) = f z := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : Complex.I ∈ {z : ℂ | 0 < z.im} := by simp
    exact Filter.Eventually.mono (hopen.mem_nhds hmem) hinv
  exact fderiv_eq_zero_of_mobius_inv hf hg0 hfix (by norm_num) hnhds

theorem fderiv_eq_zero_at_rho {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L rhoC) (hinv : ∀ z : ℂ, 0 < z.im → f (-1 / (z + 1)) = f z) :
    L = 0 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : rhoC + 1 ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp [rhoC] at this
    norm_num at this
  have hg1 : HasDerivAt (fun z : ℂ => z + 1) 1 rhoC := (hasDerivAt_id rhoC).add_const 1
  have hg2 : HasDerivAt (fun z : ℂ => (-1 : ℂ) / (z + 1))
      ((0 * (rhoC + 1) - (-1) * 1) / (rhoC + 1) ^ 2) rhoC :=
    (hasDerivAt_const rhoC (-1 : ℂ)).div hg1 hden
  have hderiv : (0 * (rhoC + 1) - (-1) * 1) / (rhoC + 1) ^ 2 = 1 / (rhoC + 1) ^ 2 := by ring
  rw [hderiv] at hg2
  have hfix : -1 / (rhoC + 1) = rhoC := by
    rw [div_eq_iff hden]
    apply Complex.ext
    · simp [rhoC, Complex.mul_re, Complex.add_re]
      nlinarith [hsq]
    · simp [rhoC, Complex.mul_im, Complex.add_im]
      ring
  have hα : (1 : ℂ) / (rhoC + 1) ^ 2 ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hden)] at h
    have him := congr_arg Complex.im h
    simp [rhoC, sq, Complex.mul_im, Complex.add_im] at him
    have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hnhds : ∀ᶠ z in nhds rhoC, f (-1 / (z + 1)) = f z := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : rhoC ∈ {z : ℂ | 0 < z.im} := by simp [rhoC]
    exact Filter.Eventually.mono (hopen.mem_nhds hmem) hinv
  exact fderiv_eq_zero_of_mobius_inv hf hg2 hfix hα hnhds

theorem hessian_isotropic_of_rot120_inv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : A 0 1 = A 1 0) (hinv : rot120ᵀ * A * rot120 = A) :
    A 0 0 = A 1 1 ∧ A 0 1 = 0 := by
  have h00 := congr_fun (congr_fun hinv 0) 0
  have h01 := congr_fun (congr_fun hinv 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    rot120, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at h00 h01
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have heq1 : 3 * (A 1 1 - A 0 0) - 2 * √3 * A 1 0 = 0 := by
    linear_combination 4 * h00 - A 1 1 * hsq
  have heq2 : √3 * (A 0 0 - A 1 1) - 6 * A 1 0 = 0 := by
    linear_combination 4 * h01 + A 1 0 * hsq
  have had : A 0 0 = A 1 1 := by
    linear_combination (-3 * heq1 + √3 * heq2 + (A 1 1 - A 0 0) * hsq) / 12
  rw [had, sub_self, mul_zero, zero_sub] at heq2
  have hb : A 1 0 = 0 := by linarith
  exact ⟨had, by rw [hsym, hb]⟩

theorem hessian_diagonal_invariant_at_I (a d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, d]
    (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * (-1) = A ∧ reflXᵀ * A * reflX = A := by
  intro A
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, reflX, Matrix.mul_apply, Fin.sum_univ_two]

end MorleySmithFormal.EllipticStationarity
