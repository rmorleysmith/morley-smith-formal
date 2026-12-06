module

public import TauTrack.Siegel.Examples
public import TauTrack.Siegel.BlockDiagonal
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankSixteen
import Mathlib.Tactic

/-!
# The product principle: the Schottky form vanishes on products

For lattices `A` and `B` write `J_{A,B}(Z) = Θ_A(Z)² − Θ_B(Z)` (`schottkyForm`); since `Θ_{A⊕A} = Θ_A²`
(`siegelTheta_orthSum`), it is `Θ_{A⊕A} − Θ_B` (`schottkyForm_eq_orthSum`). For `A = E₈`, `B = D₁₆⁺` in degree 4 it
is the Schottky form.

* `siegelTheta_fromBlocks_congr`: **if two lattices have equal theta series in degrees `n` and `m`, their
  degree-`(n + m)` series agree on `diag(Z₁, Z₂)`** (from `siegelTheta_fromBlocks`, the direct-sum rule in the
  period matrix).
* `schottkyForm_fromBlocks_of_eq_zero`: **pointwise**: if `J` vanishes at `Z₁` and at `Z₂`, it vanishes at
  `diag(Z₁, Z₂)`; `schottkyForm_fromBlocks` is the version for forms vanishing identically.
* `schottkyVanishes_E8_D16_one`: in degree 1, `Θ_{E₈}² = E₄² = Θ_{D₁₆⁺}` (TauCeti's `RankSixteen.lean` and
  `ThetaSeries/E8.lean`, through `siegelTheta_m1`): **the degree-1 Schottky form is zero, unconditionally**.
* `schottkyForm_E8_D16_diag4`: **the genus-4 Schottky form vanishes at every product of four elliptic curves
  `diag(τ₁, τ₂, τ₃, τ₄)`, with no hypothesis**; `schottkyForm_E8_D16_Ei4`: in particular at `E_i⁴ = i·1₄` (the four
  curves of S43 on pairs of factors).
* `schottkyForm_E8_D16_one_three`, `schottkyForm_E8_D16_two_two`: with the equalities of `Θ_{E₈⊕E₈}` and `Θ_{D₁₆⁺}`
  in degrees 3 and 2 as named hypotheses (Witt, Igusa; stated with sources in `docs/batches/S44-progress.md`), it vanishes on
  `diag(Z₁, Z₃)` and `diag(Z₂, Z₂′)`: on all products in genus 4.

S44 stage 3 (`docs/batches/S44-progress.md`).
-/

@[expose] public section

namespace TauTrack.Schottky

open TauTrack.Siegel Matrix UpperHalfPlane TauCeti.IntegralLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Two lattices have the same theta series of degree `n` on the Siegel upper half-space. -/
def ThetaAgree (L : Submodule ℤ E) (M : Submodule ℤ F) (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ Z : Matrix n n ℂ, IsSiegel Z → siegelTheta L Z = siegelTheta M Z

/-- **The product principle.** Equal theta series in degrees `n` and `m` give equal theta series of degree
`n + m` on block-diagonal matrices. -/
theorem siegelTheta_fromBlocks_congr (L : Submodule ℤ E) [DiscreteTopology L] (M : Submodule ℤ F)
    [DiscreteTopology M] (hn : ThetaAgree L M n) (hm : ThetaAgree L M m) {Z₁ : Matrix n n ℂ}
    {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁) (h₂ : IsSiegel Z₂) :
    siegelTheta L (fromBlocks Z₁ 0 0 Z₂) = siegelTheta M (fromBlocks Z₁ 0 0 Z₂) := by
  rw [siegelTheta_fromBlocks L h₁.2 h₂.2, siegelTheta_fromBlocks M h₁.2 h₂.2, hn Z₁ h₁, hm Z₂ h₂]

/-- The Schottky-type form `Θ_A(Z)² − Θ_B(Z)`. -/
noncomputable def schottkyForm (A : Submodule ℤ E) (B : Submodule ℤ F) (Z : Matrix n n ℂ) : ℂ :=
  siegelTheta A Z ^ 2 - siegelTheta B Z

omit [FiniteDimensional ℝ F] in
/-- `J_{A,B} = Θ_{A⊕A} − Θ_B`. -/
theorem schottkyForm_eq_orthSum (A : Submodule ℤ E) [DiscreteTopology A] (B : Submodule ℤ F)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    schottkyForm A B Z = siegelTheta (ZLattice.orthSum A A) Z - siegelTheta B Z := by
  rw [schottkyForm, siegelTheta_orthSum A A hZ.2, sq]

/-- **Pointwise product principle**: `J` vanishes at `diag(Z₁, Z₂)` when it vanishes at `Z₁` and at `Z₂`. -/
theorem schottkyForm_fromBlocks_of_eq_zero (A : Submodule ℤ E) [DiscreteTopology A] (B : Submodule ℤ F)
    [DiscreteTopology B] {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁) (h₂ : IsSiegel Z₂)
    (e₁ : schottkyForm A B Z₁ = 0) (e₂ : schottkyForm A B Z₂ = 0) :
    schottkyForm A B (fromBlocks Z₁ 0 0 Z₂) = 0 := by
  rw [schottkyForm, sub_eq_zero] at e₁ e₂ ⊢
  rw [siegelTheta_fromBlocks A h₁.2 h₂.2, siegelTheta_fromBlocks B h₁.2 h₂.2, mul_pow, e₁, e₂]

/-- The Schottky-type form vanishes identically in degree `n`. -/
def SchottkyVanishes (A : Submodule ℤ E) (B : Submodule ℤ F) (n : Type*) [Fintype n] [DecidableEq n] :
    Prop :=
  ∀ Z : Matrix n n ℂ, IsSiegel Z → schottkyForm A B Z = 0

/-- If `J` vanishes identically in degrees `n` and `m`, it vanishes on all of `diag(ℍ_n, ℍ_m)`. -/
theorem schottkyForm_fromBlocks (A : Submodule ℤ E) [DiscreteTopology A] (B : Submodule ℤ F)
    [DiscreteTopology B] (hn : SchottkyVanishes A B n) (hm : SchottkyVanishes A B m) {Z₁ : Matrix n n ℂ}
    {Z₂ : Matrix m m ℂ} (h₁ : IsSiegel Z₁) (h₂ : IsSiegel Z₂) :
    schottkyForm A B (fromBlocks Z₁ 0 0 Z₂) = 0 :=
  schottkyForm_fromBlocks_of_eq_zero A B h₁ h₂ (hn Z₁ h₁) (hm Z₂ h₂)

/-! ## `E₈` and `D₁₆⁺` -/

/-- The real model of the `E₈` root lattice (TauCeti). -/
local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
/-- The real model of `D₁₆⁺` (TauCeti). -/
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

/-- **In degree 1 the Schottky form is zero**: `Θ_{E₈}(τ)² = E₄(τ)² = Θ_{D₁₆⁺}(τ)`. -/
theorem schottkyVanishes_E8_D16_one : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 1) := by
  intro Z hZ
  have hpos : 0 < (Z 0 0).im := by
    have h := hZ.2
    rw [DegreeOne.eq_m1 Z, DegreeOne.m1_map] at h
    exact DegreeOne.posDef_m1.mp h
  have hZτ : Z = DegreeOne.m1 ((⟨Z 0 0, hpos⟩ : ℍ) : ℂ) := DegreeOne.eq_m1 Z
  rw [schottkyForm, hZτ, siegelTheta_m1, siegelTheta_m1, thetaSeries_realModel_typeE₈RootLattice,
    thetaSeries_realModel_checkerboardPlusLattice_sixteen]
  simp

/-- `diag(τ₁, τ₂, τ₃, τ₄)`, a product of four elliptic curves, as nested blocks. -/
noncomputable def diag4 (τ₁ τ₂ τ₃ τ₄ : ℍ) :
    Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ :=
  fromBlocks (fromBlocks (DegreeOne.m1 (τ₁ : ℂ)) 0 0 (DegreeOne.m1 (τ₂ : ℂ))) 0 0
    (fromBlocks (DegreeOne.m1 (τ₃ : ℂ)) 0 0 (DegreeOne.m1 (τ₄ : ℂ)))

theorem isSiegel_m1 (τ : ℍ) : IsSiegel (DegreeOne.m1 (τ : ℂ)) := (DegreeOne.toSiegel τ).2

theorem isSiegel_diag4 (τ₁ τ₂ τ₃ τ₄ : ℍ) : IsSiegel (diag4 τ₁ τ₂ τ₃ τ₄) :=
  isSiegel_fromBlocks (isSiegel_fromBlocks (isSiegel_m1 τ₁) (isSiegel_m1 τ₂))
    (isSiegel_fromBlocks (isSiegel_m1 τ₃) (isSiegel_m1 τ₄))

/-- **The genus-4 Schottky form vanishes at every product of four elliptic curves**, with no hypothesis. -/
theorem schottkyForm_E8_D16_diag4 (τ₁ τ₂ τ₃ τ₄ : ℍ) : schottkyForm ΛE₈ ΛD₁₆ (diag4 τ₁ τ₂ τ₃ τ₄) = 0 := by
  have h1 := schottkyVanishes_E8_D16_one
  exact schottkyForm_fromBlocks_of_eq_zero _ _
    (isSiegel_fromBlocks (isSiegel_m1 τ₁) (isSiegel_m1 τ₂))
    (isSiegel_fromBlocks (isSiegel_m1 τ₃) (isSiegel_m1 τ₄))
    (schottkyForm_fromBlocks_of_eq_zero _ _ (isSiegel_m1 τ₁) (isSiegel_m1 τ₂)
      (h1 _ (isSiegel_m1 τ₁)) (h1 _ (isSiegel_m1 τ₂)))
    (schottkyForm_fromBlocks_of_eq_zero _ _ (isSiegel_m1 τ₃) (isSiegel_m1 τ₄)
      (h1 _ (isSiegel_m1 τ₃)) (h1 _ (isSiegel_m1 τ₄)))

/-- `diag(i, i, i, i) = i·1₄`. -/
theorem diag4_I : diag4 I I I I = (Complex.I : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext (a | a) (b | b) <;> rcases a with a | a <;> rcases b with b | b <;>
    simp [diag4, DegreeOne.m1_apply, Subsingleton.elim a b]

/-- **At `E_i⁴ = i·1₄`** (the four curves of S43 placed on pairs of factors) the Schottky form vanishes. -/
theorem schottkyForm_E8_D16_Ei4 :
    schottkyForm ΛE₈ ΛD₁₆ ((Complex.I : ℂ) • (1 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ)) = 0 := by
  rw [← diag4_I]
  exact schottkyForm_E8_D16_diag4 I I I I

/-- **Genus 4, `diag(Z₁, Z₃)`**: with the degree-3 equality `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}` as a named hypothesis
(Igusa; `docs/batches/S44-progress.md`). -/
theorem schottkyForm_E8_D16_one_three (h3 : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 3)) {Z₁ : Matrix (Fin 1) (Fin 1) ℂ}
    {Z₃ : Matrix (Fin 3) (Fin 3) ℂ} (h₁ : IsSiegel Z₁) (h₃ : IsSiegel Z₃) :
    schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₁ 0 0 Z₃) = 0 :=
  schottkyForm_fromBlocks _ _ schottkyVanishes_E8_D16_one h3 h₁ h₃

/-- **Genus 4, `diag(Z₂, Z₂′)`**: with the degree-2 equality as a named hypothesis (Witt; Riemann's relations). -/
theorem schottkyForm_E8_D16_two_two (h2 : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 2)) {Z₂ Z₂' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsSiegel Z₂) (h' : IsSiegel Z₂') :
    schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₂ 0 0 Z₂') = 0 :=
  schottkyForm_fromBlocks _ _ h2 h2 h h'

end TauTrack.Schottky
