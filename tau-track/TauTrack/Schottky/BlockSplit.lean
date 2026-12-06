module

public import TauTrack.Schottky.ProductPrinciple
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import Mathlib.Tactic

/-!
# The split: on a block sum the Schottky form sees only the blocks

The split (25 Nov 2026; `docs/batches/S43-progress.md`, `docs/batches/S44-progress.md`): theta series of
a direct sum factor over the blocks (`siegelTheta_fromBlocks`). For the Schottky-type form
`J_{A,B} = Θ_A² − Θ_B` this gives, whenever `J` vanishes on the second block,

* `schottkyForm_fromBlocks_of_eq_zero_right`: **`J(diag(Z₁, Z₂)) = J(Z₁) · Θ_B(Z₂)`**;
* `schottkyForm_div_fromBlocks`: **`J/Θ_A²` is unchanged by gluing on `Z₂`** (when `Θ_A(Z₂) ≠ 0`).

For `A = E₈`, `B = D₁₆⁺` (TauCeti's real models), `J` vanishes identically in degree 1, so for every Siegel
`Z₁` of any degree and every `τ ∈ ℍ`:

* `schottkyForm_E8_D16_fromBlocks_one`: `J(diag(Z₁, τ)) = J(Z₁) · E₄(τ)²` (`Θ_{D₁₆⁺} = E₄²` in degree 1);
* `schottkyForm_E8_D16_div_fromBlocks_one`: `J/f₄²` is unchanged when `E₄(τ) ≠ 0`;
* `schottkyForm_E8_D16_fromBlocks_rho`, `siegelTheta_E8_fromBlocks_rho`: **at the hexagonal torus both vanish**:
  `J(diag(Z₁, ρ)) = 0` and `f₄(diag(Z₁, ρ)) = Θ_{E₈}(diag(Z₁, ρ)) = 0`, whatever `Z₁` is, because `E₄` has its
  forced zero at the orbifold point `ρ` (TauCeti's `E₄_ρ`). So every product `A × E_ρ` lies in the zero set of
  the Schottky form, and there the ratio `J/f₄²` is `0/0`.

S45 stage 5(b) (`docs/batches/S45-progress.md`): block sums are where the separating pinch lands.
-/

@[expose] public section

namespace TauTrack.Schottky

open TauTrack.Siegel Matrix UpperHalfPlane TauCeti.IntegralLattice ModularForm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **The split**: if `J` vanishes at `Z₂`, then `J(diag(Z₁, Z₂)) = J(Z₁) · Θ_B(Z₂)`. -/
theorem schottkyForm_fromBlocks_of_eq_zero_right (A : Submodule ℤ E) [DiscreteTopology A]
    (B : Submodule ℤ F) [DiscreteTopology B] {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁)
    (h₂ : IsSiegel Z₂) (e₂ : schottkyForm A B Z₂ = 0) :
    schottkyForm A B (fromBlocks Z₁ 0 0 Z₂) = schottkyForm A B Z₁ * siegelTheta B Z₂ := by
  rw [schottkyForm, sub_eq_zero] at e₂
  rw [schottkyForm, schottkyForm, siegelTheta_fromBlocks A h₁.2 h₂.2, siegelTheta_fromBlocks B h₁.2 h₂.2,
    mul_pow, e₂]
  ring

/-- The same with the vanishing block first: `J(diag(Z₁, Z₂)) = Θ_B(Z₁) · J(Z₂)`. -/
theorem schottkyForm_fromBlocks_of_eq_zero_left (A : Submodule ℤ E) [DiscreteTopology A]
    (B : Submodule ℤ F) [DiscreteTopology B] {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁)
    (h₂ : IsSiegel Z₂) (e₁ : schottkyForm A B Z₁ = 0) :
    schottkyForm A B (fromBlocks Z₁ 0 0 Z₂) = siegelTheta B Z₁ * schottkyForm A B Z₂ := by
  rw [schottkyForm, sub_eq_zero] at e₁
  rw [schottkyForm, schottkyForm, siegelTheta_fromBlocks A h₁.2 h₂.2, siegelTheta_fromBlocks B h₁.2 h₂.2,
    mul_pow, e₁]
  ring

/-- **The ratio `J/Θ_A²` is unchanged by gluing on a block where `J` vanishes** (and `Θ_A ≠ 0`). -/
theorem schottkyForm_div_fromBlocks (A : Submodule ℤ E) [DiscreteTopology A]
    (B : Submodule ℤ F) [DiscreteTopology B] {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁)
    (h₂ : IsSiegel Z₂) (e₂ : schottkyForm A B Z₂ = 0) (hne : siegelTheta A Z₂ ≠ 0) :
    schottkyForm A B (fromBlocks Z₁ 0 0 Z₂) / siegelTheta A (fromBlocks Z₁ 0 0 Z₂) ^ 2 =
      schottkyForm A B Z₁ / siegelTheta A Z₁ ^ 2 := by
  have e₂' : siegelTheta B Z₂ = siegelTheta A Z₂ ^ 2 := by
    rw [schottkyForm, sub_eq_zero] at e₂
    exact e₂.symm
  rw [schottkyForm_fromBlocks_of_eq_zero_right A B h₁ h₂ e₂, siegelTheta_fromBlocks A h₁.2 h₂.2, mul_pow,
    e₂']
  exact mul_div_mul_right _ _ (pow_ne_zero 2 hne)

/-! ## `E₈ ⊕ E₈` against `D₁₆⁺` -/

/-- The real model of the `E₈` root lattice (TauCeti). -/
local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
/-- The real model of `D₁₆⁺` (TauCeti). -/
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

/-- **Gluing on an elliptic curve**: `J(diag(Z₁, τ)) = J(Z₁) · E₄(τ)²`, for `Z₁` of any degree. -/
theorem schottkyForm_E8_D16_fromBlocks_one {Z₁ : Matrix n n ℂ} (h₁ : IsSiegel Z₁) (τ : ℍ) :
    schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₁ 0 0 (DegreeOne.m1 (τ : ℂ))) =
      schottkyForm ΛE₈ ΛD₁₆ Z₁ * E₄ τ ^ 2 := by
  rw [schottkyForm_fromBlocks_of_eq_zero_right _ _ h₁ (isSiegel_m1 τ)
    (schottkyVanishes_E8_D16_one _ (isSiegel_m1 τ)), siegelTheta_m1,
    thetaSeries_realModel_checkerboardPlusLattice_sixteen]
  simp

/-- `J/f₄²` is unchanged by gluing on an elliptic curve `E_τ` with `E₄(τ) ≠ 0`. -/
theorem schottkyForm_E8_D16_div_fromBlocks_one {Z₁ : Matrix n n ℂ} (h₁ : IsSiegel Z₁) {τ : ℍ}
    (hτ : E₄ τ ≠ 0) :
    schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₁ 0 0 (DegreeOne.m1 (τ : ℂ))) /
        siegelTheta ΛE₈ (fromBlocks Z₁ 0 0 (DegreeOne.m1 (τ : ℂ))) ^ 2 =
      schottkyForm ΛE₈ ΛD₁₆ Z₁ / siegelTheta ΛE₈ Z₁ ^ 2 := by
  refine schottkyForm_div_fromBlocks _ _ h₁ (isSiegel_m1 τ)
    (schottkyVanishes_E8_D16_one _ (isSiegel_m1 τ)) ?_
  rw [siegelTheta_m1, thetaSeries_realModel_typeE₈RootLattice]
  exact hτ

/-- **The hexagonal torus kills the Schottky form**: `J(diag(Z₁, ρ)) = 0` for every Siegel `Z₁`. -/
theorem schottkyForm_E8_D16_fromBlocks_rho {Z₁ : Matrix n n ℂ} (h₁ : IsSiegel Z₁) :
    schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₁ 0 0 (DegreeOne.m1 (ρ : ℂ))) = 0 := by
  rw [schottkyForm_E8_D16_fromBlocks_one h₁ ρ, TauCeti.ModularForm.E₄_ρ]
  simp

/-- ... and `f₄ = Θ_{E₈}` vanishes there too, so `J/f₄²` is `0/0` on `A × E_ρ`. -/
theorem siegelTheta_E8_fromBlocks_rho {Z₁ : Matrix n n ℂ} (h₁ : IsSiegel Z₁) :
    siegelTheta ΛE₈ (fromBlocks Z₁ 0 0 (DegreeOne.m1 (ρ : ℂ))) = 0 := by
  rw [siegelTheta_fromBlocks _ h₁.2 (isSiegel_m1 ρ).2, siegelTheta_m1,
    thetaSeries_realModel_typeE₈RootLattice, TauCeti.ModularForm.E₄_ρ, mul_zero]

end TauTrack.Schottky
