module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.NumberTheory.Modular
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic

/-!
# The modular orbifold as a triangle: three reflections and the `(2, 3, ∞)` Coxeter group

The triangle in the upper half-plane with vertices `i`, `ρ = e^{2πi/3}` and the cusp `∞` has the
sides `Re z = 0`, `|z| = 1`, `Re z = −1/2` and the angles `π/2`, `π/3`, `0`. Two copies of it
make the standard fundamental domain of `SL(2, ℤ)`. The reflections in its sides are

  `σ₁(z) = −z̄`,   `σ₂(z) = 1/z̄`,   `σ₃(z) = −1 − z̄`.

* `refl₁_eq_self_iff`, `refl₂_eq_self_iff`, `refl₃_eq_self_iff`: the mirrors are the three sides.
* `refl₁_refl₂`, `refl₁_refl₃`, `refl₂_refl₃`: `σ₁σ₂ = S`, `σ₁σ₃ = T`, `σ₂σ₃ = ST` as maps of
  `ℍ`: **the modular group acts through products of two reflections**.
* `triangleCoxeterMatrix`: the Coxeter matrix with `m₁₂ = 2`, `m₂₃ = 3`, `m₁₃ = ∞` (written `0`,
  Mathlib's convention).
* `isLiftable_reflections`: the reflections satisfy the Coxeter relations
  `σᵢ² = 1`, `(σ₁σ₂)² = 1`, `(σ₂σ₃)³ = 1`.
* `triangleAction`: **the resulting action of the `(2, 3, ∞)` Coxeter group on `ℍ`**, sending
  the `i`-th generator to `σᵢ` (`triangleAction_simple`).
* `exists_triangleAction_eq_smul`: **every element of `SL(2, ℤ)` acts on `ℍ` as an element of
  the Coxeter group**.

Not proved: that the action of the Coxeter group is faithful and that the triangle is a
fundamental domain for it (so that the Coxeter group is `PGL(2, ℤ)`).

The action is obtained from the universal property of a Coxeter group (Mathlib's
`CoxeterSystem.lift`), and the last statement from the generation of `SL(2, ℤ)` by `S` and `T`
(Mathlib's `SpecialLinearGroup.SL2Z_generators`).

Batch S30(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.Orbifold

/-! ## The three reflections -/

/-- Reflection in the line `Re z = 0`: `z ↦ −z̄`. -/
noncomputable def refl₁ (z : ℍ) : ℍ :=
  UpperHalfPlane.mk (-conj (z : ℂ)) (by simpa using z.im_pos)

/-- Reflection in the circle `|z| = 1`: `z ↦ 1/z̄`. -/
noncomputable def refl₂ (z : ℍ) : ℍ :=
  UpperHalfPlane.mk (conj (z : ℂ))⁻¹ (by
    have h : 0 < (z : ℂ).im := z.im_pos
    rw [Complex.inv_im, Complex.conj_im, neg_neg, Complex.normSq_conj]
    exact div_pos h (Complex.normSq_pos.mpr z.ne_zero))

/-- Reflection in the line `Re z = −1/2`: `z ↦ −1 − z̄`. -/
noncomputable def refl₃ (z : ℍ) : ℍ :=
  UpperHalfPlane.mk (-1 - conj (z : ℂ)) (by simpa using z.im_pos)

@[simp] theorem coe_refl₁ (z : ℍ) : (refl₁ z : ℂ) = -conj (z : ℂ) := rfl
@[simp] theorem coe_refl₂ (z : ℍ) : (refl₂ z : ℂ) = (conj (z : ℂ))⁻¹ := rfl
@[simp] theorem coe_refl₃ (z : ℍ) : (refl₃ z : ℂ) = -1 - conj (z : ℂ) := rfl

theorem refl₁_involutive : Function.Involutive refl₁ := fun z => by
  apply UpperHalfPlane.ext
  simp

theorem refl₂_involutive : Function.Involutive refl₂ := fun z => by
  apply UpperHalfPlane.ext
  simp

theorem refl₃_involutive : Function.Involutive refl₃ := fun z => by
  apply UpperHalfPlane.ext
  simp

/-! ## The mirrors -/

/-- The mirror of `σ₁` is the line `Re z = 0`. -/
theorem refl₁_eq_self_iff (z : ℍ) : refl₁ z = z ↔ z.re = 0 := by
  rw [UpperHalfPlane.ext_iff, coe_refl₁, Complex.ext_iff]
  simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, and_true]
  constructor <;> intro h <;> linarith

/-- The mirror of `σ₃` is the line `Re z = −1/2`. -/
theorem refl₃_eq_self_iff (z : ℍ) : refl₃ z = z ↔ z.re = -1 / 2 := by
  rw [UpperHalfPlane.ext_iff, coe_refl₃, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.conj_re, Complex.sub_im,
    Complex.neg_im, Complex.one_im, Complex.conj_im, neg_zero, zero_sub, neg_neg,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, and_true]
  constructor <;> intro h <;> linarith

/-- The mirror of `σ₂` is the circle `|z| = 1`. -/
theorem refl₂_eq_self_iff (z : ℍ) : refl₂ z = z ↔ Complex.normSq (z : ℂ) = 1 := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hc : conj (z : ℂ) ≠ 0 := (map_ne_zero _).mpr hz
  have hmul : (z : ℂ) * conj (z : ℂ) = (Complex.normSq (z : ℂ) : ℂ) := Complex.mul_conj _
  rw [UpperHalfPlane.ext_iff, coe_refl₂]
  constructor
  · intro h
    have h1 : (z : ℂ) * conj (z : ℂ) = 1 := by
      nth_rewrite 1 [← h]
      exact inv_mul_cancel₀ hc
    rw [hmul] at h1
    exact_mod_cast h1
  · intro h
    refine inv_eq_of_mul_eq_one_left ?_
    rw [hmul, h, Complex.ofReal_one]

/-! ## Products of two reflections -/

/-- `σ₁σ₂ = S`. -/
theorem refl₁_refl₂ (z : ℍ) : refl₁ (refl₂ z) = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  show -conj ((conj (z : ℂ))⁻¹) = (-(z : ℂ))⁻¹
  rw [map_inv₀, Complex.conj_conj, inv_neg]

/-- `σ₁σ₃ = T`. -/
theorem refl₁_refl₃ (z : ℍ) : refl₁ (refl₃ z) = ModularGroup.T • z := by
  apply UpperHalfPlane.ext
  rw [modular_T_smul]
  simp
  ring

/-- `σ₂σ₃ = ST`. -/
theorem refl₂_refl₃ (z : ℍ) : refl₂ (refl₃ z) = ModularGroup.S • ModularGroup.T • z := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul, modular_T_smul]
  simp only [coe_refl₂, coe_refl₃, UpperHalfPlane.coe_vadd, map_sub,
    map_neg, map_one, Complex.conj_conj, Complex.ofReal_one]
  congr 1
  ring

theorem neg_one_sub_ne_zero (w : ℍ) : (-1 - (w : ℂ)) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  exact w.im_pos.ne' h1

theorem coe_refl₂_refl₃ (z : ℍ) : (refl₂ (refl₃ z) : ℂ) = (-1 - (z : ℂ))⁻¹ := by
  simp

/-- `(σ₂σ₃)³ = 1`: the rotation about `ρ` has order three. -/
theorem refl₂_refl₃_cube (z : ℍ) :
    refl₂ (refl₃ (refl₂ (refl₃ (refl₂ (refl₃ z))))) = z := by
  apply UpperHalfPlane.ext
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 := neg_one_sub_ne_zero z
  have h2 := neg_one_sub_ne_zero (refl₂ (refl₃ z))
  rw [coe_refl₂_refl₃] at h2
  have h3 := neg_one_sub_ne_zero (refl₂ (refl₃ (refl₂ (refl₃ z))))
  rw [coe_refl₂_refl₃, coe_refl₂_refl₃] at h3
  rw [coe_refl₂_refl₃, coe_refl₂_refl₃, coe_refl₂_refl₃]
  have e1 : -1 - (-1 - (z : ℂ))⁻¹ = (z : ℂ) / (-1 - (z : ℂ)) := by
    field_simp
    ring
  rw [e1, inv_div]
  have e2 : -1 - (-1 - (z : ℂ)) / (z : ℂ) = (z : ℂ)⁻¹ := by
    field_simp
    ring
  rw [e2, inv_inv]

/-! ## The Coxeter group -/

/-- The reflections as permutations of `ℍ`. -/
noncomputable def σ₁ : Equiv.Perm ℍ := refl₁_involutive.toPerm refl₁
/-- The reflections as permutations of `ℍ`. -/
noncomputable def σ₂ : Equiv.Perm ℍ := refl₂_involutive.toPerm refl₂
/-- The reflections as permutations of `ℍ`. -/
noncomputable def σ₃ : Equiv.Perm ℍ := refl₃_involutive.toPerm refl₃

@[simp] theorem σ₁_apply (z : ℍ) : σ₁ z = refl₁ z := rfl
@[simp] theorem σ₂_apply (z : ℍ) : σ₂ z = refl₂ z := rfl
@[simp] theorem σ₃_apply (z : ℍ) : σ₃ z = refl₃ z := rfl

theorem σ₁_mul_self : σ₁ * σ₁ = 1 := Equiv.ext fun z => refl₁_involutive z
theorem σ₂_mul_self : σ₂ * σ₂ = 1 := Equiv.ext fun z => refl₂_involutive z
theorem σ₃_mul_self : σ₃ * σ₃ = 1 := Equiv.ext fun z => refl₃_involutive z

theorem σ₁_mul_σ₂_apply (z : ℍ) : (σ₁ * σ₂) z = ModularGroup.S • z := refl₁_refl₂ z
theorem σ₁_mul_σ₃_apply (z : ℍ) : (σ₁ * σ₃) z = ModularGroup.T • z := refl₁_refl₃ z

theorem σ₁_mul_σ₂_sq : (σ₁ * σ₂) ^ 2 = 1 := by
  refine Equiv.ext fun z => ?_
  rw [pow_two, Equiv.Perm.mul_apply, σ₁_mul_σ₂_apply, σ₁_mul_σ₂_apply]
  apply UpperHalfPlane.ext
  rw [modular_S_smul, modular_S_smul]
  simp

theorem σ₂_mul_σ₃_cube : (σ₂ * σ₃) ^ 3 = 1 := by
  refine Equiv.ext fun z => ?_
  exact refl₂_refl₃_cube z

theorem pow_rev {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1) {n : ℕ}
    (h : (a * b) ^ n = 1) : (b * a) ^ n = 1 := by
  have e : b * a = (a * b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [mul_assoc, ← mul_assoc b, hb, one_mul, ha])
  rw [e, inv_pow, h, inv_one]

/-- The Coxeter matrix of the `(2, 3, ∞)` triangle; `∞` is written `0`. -/
def triangleCoxeterMatrix : CoxeterMatrix (Fin 3) where
  M := !![1, 2, 0; 2, 1, 3; 0, 3, 1]
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal := by
    intro i
    fin_cases i <;> rfl
  off_diagonal := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp at h ⊢

/-- **The three reflections satisfy the Coxeter relations of the `(2, 3, ∞)` triangle.** -/
theorem isLiftable_reflections : triangleCoxeterMatrix.IsLiftable ![σ₁, σ₂, σ₃] := by
  intro i i'
  fin_cases i <;> fin_cases i'
  · simpa [triangleCoxeterMatrix] using σ₁_mul_self
  · simpa [triangleCoxeterMatrix] using σ₁_mul_σ₂_sq
  · simp [triangleCoxeterMatrix]
  · simpa [triangleCoxeterMatrix] using pow_rev σ₁_mul_self σ₂_mul_self σ₁_mul_σ₂_sq
  · simpa [triangleCoxeterMatrix] using σ₂_mul_self
  · simpa [triangleCoxeterMatrix] using σ₂_mul_σ₃_cube
  · simp [triangleCoxeterMatrix]
  · simpa [triangleCoxeterMatrix] using pow_rev σ₂_mul_self σ₃_mul_self σ₂_mul_σ₃_cube
  · simpa [triangleCoxeterMatrix] using σ₃_mul_self

/-- **The action of the `(2, 3, ∞)` Coxeter group on the upper half-plane** by the reflections
in the sides of the triangle `i, ρ, ∞`. -/
noncomputable def triangleAction : triangleCoxeterMatrix.Group →* Equiv.Perm ℍ :=
  triangleCoxeterMatrix.toCoxeterSystem.lift ⟨![σ₁, σ₂, σ₃], isLiftable_reflections⟩

theorem triangleAction_simple (i : Fin 3) :
    triangleAction (triangleCoxeterMatrix.simple i) = ![σ₁, σ₂, σ₃] i :=
  triangleCoxeterMatrix.toCoxeterSystem.lift_apply_simple isLiftable_reflections i

/-- **Every element of `SL(2, ℤ)` acts on `ℍ` as an element of the `(2, 3, ∞)` Coxeter
group.** -/
theorem exists_triangleAction_eq_smul (γ : SL(2, ℤ)) :
    ∃ w : triangleCoxeterMatrix.Group, ∀ z : ℍ, triangleAction w z = γ • z := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨triangleCoxeterMatrix.simple 0 * triangleCoxeterMatrix.simple 1, fun z => ?_⟩
      rw [map_mul, triangleAction_simple, triangleAction_simple]
      exact σ₁_mul_σ₂_apply z
    · refine ⟨triangleCoxeterMatrix.simple 0 * triangleCoxeterMatrix.simple 2, fun z => ?_⟩
      rw [map_mul, triangleAction_simple, triangleAction_simple]
      exact σ₁_mul_σ₃_apply z
  | one => exact ⟨1, fun z => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, hw⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨w * v, fun z => ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hv, hw, mul_smul]
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    refine ⟨w⁻¹, fun z => ?_⟩
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hw, smul_inv_smul]

end TauTrack.Orbifold
