module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Challenge: stationarity and symmetry of modular-invariant functions at elliptic points

An `SL(2, ℤ)`-invariant function on the upper half-plane (such as the Epstein zeta function
`Z(z, s)` or the heat trace `Θ_z(t)` of the unit-area lattice `ℤ + ℤz`) is constrained by the
stabilisers of the two elliptic points `i` and `ρ = -1/2 + i√3/2`:

1. `S_smul_I`, `ST_smul_rho`: `S = (0 -1; 1 0)` fixes `i` and `ST = (0 -1; 1 1)` fixes `ρ`.
2. `normForm_smul`: the normalised quadratic form `normForm z m n = |mz + n|² / Im z` of the
   unit-area lattice `ℤ + ℤz` transforms under `γ ∈ SL(2, ℤ)` by the linear change of summation
   indices `(m, n) ↦ (m a + n c, m b + n d)`.
3. `fderiv_eq_zero_of_mobius_inv`, `fderiv_eq_zero_at_I`, `fderiv_eq_zero_at_rho`: any real-valued
   function differentiable at `i` (resp. `ρ`) and invariant under `z ↦ -1/z` (resp. `z ↦ -1/(z+1)`)
   has vanishing Fréchet derivative there.
4. `hessian_isotropic_of_rot120_inv`: a symmetric `2 × 2` matrix invariant under a rotation by
   `2π/3` is a scalar multiple of the identity (`A₀₀ = A₁₁` and `A₀₁ = 0`).
5. `hessian_diagonal_invariant_at_I`: a diagonal matrix is invariant under the order-2 reflection
   and inversion symmetry at `i` (so invariance at `i` permits a saddle point).

The file imports only Mathlib and states the results only; the proofs are in `Solution.lean`.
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

theorem S_smul_I : S • UpperHalfPlane.I = UpperHalfPlane.I := by
  sorry

theorem ST_smul_rho : ST • rho = rho := by
  sorry

theorem normForm_smul (γ : SL(2, ℤ)) (z : ℍ) (m n : ℤ) :
    normForm (γ • z) m n =
      normForm z (m * γ 0 0 + n * γ 1 0) (m * γ 0 1 + n * γ 1 1) := by
  sorry

theorem fderiv_eq_zero_of_mobius_inv {f : ℂ → ℝ} {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℝ} {z₀ α : ℂ}
    (hf : HasFDerivAt f L z₀) (hg : HasDerivAt g α z₀) (hfix : g z₀ = z₀) (hα : α ≠ 1)
    (hinv : ∀ᶠ z in nhds z₀, f (g z) = f z) : L = 0 := by
  sorry

theorem fderiv_eq_zero_at_I {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L Complex.I) (hinv : ∀ z : ℂ, 0 < z.im → f (-1 / z) = f z) :
    L = 0 := by
  sorry

theorem fderiv_eq_zero_at_rho {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L rhoC) (hinv : ∀ z : ℂ, 0 < z.im → f (-1 / (z + 1)) = f z) :
    L = 0 := by
  sorry

theorem hessian_isotropic_of_rot120_inv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : A 0 1 = A 1 0) (hinv : rot120ᵀ * A * rot120 = A) :
    A 0 0 = A 1 1 ∧ A 0 1 = 0 := by
  sorry

theorem hessian_diagonal_invariant_at_I (a d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, d]
    (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * (-1) = A ∧ reflXᵀ * A * reflX = A := by
  sorry

end EllipticStationarity
