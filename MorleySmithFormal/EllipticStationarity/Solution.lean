module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MorleySmithFormal.EllipticStationarity.Basic

/-!
# Solution: stationarity and symmetry of modular-invariant functions at elliptic points

Restates `EllipticStationarity.Challenge` and discharges every theorem from
`MorleySmithFormal.EllipticStationarity`.
-/

@[expose] public section

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace EllipticStationarity

/-- The modular generator `S = (0 -1; 1 0)`. -/
def S : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by decide⟩

/-- The elliptic element `ST = (0 -1; 1 1)` fixing `ρ`. -/
def ST : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by decide⟩

/-- The Eisenstein point `ρ = -1/2 + i√3/2` in `ℂ`. -/
noncomputable def rhoC : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- The Eisenstein point `ρ` in the upper half-plane. -/
noncomputable def rho : ℍ := ⟨rhoC, by simp [rhoC]⟩

/-- Counterclockwise rotation by `2π/3`. -/
noncomputable def rot120 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, -(√3 / 2); √3 / 2, -1 / 2]

/-- Reflection across the vertical axis. -/
def reflX : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]

/-- The normalised quadratic form `|mz + n|² / Im z` of the unit-area lattice `ℤ + ℤz`. -/
noncomputable def normForm (z : ℍ) (m n : ℤ) : ℝ :=
  ((m : ℝ) * z.re + n) ^ 2 / z.im + (m : ℝ) ^ 2 * z.im

theorem S_smul_I : S • UpperHalfPlane.I = UpperHalfPlane.I :=
  MorleySmithFormal.EllipticStationarity.S_smul_I

theorem ST_smul_rho : ST • rho = rho :=
  MorleySmithFormal.EllipticStationarity.ST_smul_rho

theorem normForm_smul (γ : SL(2, ℤ)) (z : ℍ) (m n : ℤ) :
    normForm (γ • z) m n =
      normForm z (m * γ 0 0 + n * γ 1 0) (m * γ 0 1 + n * γ 1 1) :=
  MorleySmithFormal.EllipticStationarity.normForm_smul γ z m n

theorem fderiv_eq_zero_of_mobius_inv {f : ℂ → ℝ} {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℝ} {z₀ α : ℂ}
    (hf : HasFDerivAt f L z₀) (hg : HasDerivAt g α z₀) (hfix : g z₀ = z₀) (hα : α ≠ 1)
    (hinv : ∀ᶠ z in nhds z₀, f (g z) = f z) : L = 0 :=
  MorleySmithFormal.EllipticStationarity.fderiv_eq_zero_of_mobius_inv hf hg hfix hα hinv

theorem fderiv_eq_zero_at_I {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L Complex.I) (hinv : ∀ z : ℂ, 0 < z.im → f (-1 / z) = f z) :
    L = 0 :=
  MorleySmithFormal.EllipticStationarity.fderiv_eq_zero_at_I hf hinv

theorem fderiv_eq_zero_at_rho {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L rhoC) (hinv : ∀ z : ℂ, 0 < z.im → f (-1 / (z + 1)) = f z) :
    L = 0 :=
  MorleySmithFormal.EllipticStationarity.fderiv_eq_zero_at_rho hf hinv

theorem hessian_isotropic_of_rot120_inv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : A 0 1 = A 1 0) (hinv : rot120ᵀ * A * rot120 = A) :
    A 0 0 = A 1 1 ∧ A 0 1 = 0 :=
  MorleySmithFormal.EllipticStationarity.hessian_isotropic_of_rot120_inv A hsym hinv

theorem hessian_diagonal_invariant_at_I (a d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, d]
    (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * (-1) = A ∧ reflXᵀ * A * reflX = A :=
  MorleySmithFormal.EllipticStationarity.hessian_diagonal_invariant_at_I a d

end EllipticStationarity
