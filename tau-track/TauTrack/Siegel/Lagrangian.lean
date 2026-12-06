module

public import TauTrack.Siegel.Basic
import Mathlib.Tactic

/-!
# `ℍ_n` inside the Lagrangian Grassmannian

For a complex `n × n` matrix `Z` let `L_Z ⊆ ℂ^{2n}` be the column space of `(Z; 1)`, that is, the
set of vectors `(Z v, v)` (`lagrangian Z`); it has dimension `n` (`frame_injective`). Let
`ω(x, y) = xᵀ J y` be the symplectic form (`omega`).

* `isotropic_iff_isSymm`: `L_Z` is isotropic for `ω` if and only if `Z` is symmetric. So the
  symmetric matrices are a chart of the Lagrangian Grassmannian of `ℂ^{2n}`, and `ℍ_n` is an open
  subset of it.
* `map_lagrangian`: **the action of `Sp(2n, ℝ)` on `ℍ_n` is the linear action on subspaces**:
  `M · L_Z = L_{M·Z}`. In coordinates (`mulVec_frame`): `M (Z v, v) = ((M·Z) w, w)` with
  `w = (C Z + D) v`. This is where `(A Z + B)(C Z + D)⁻¹` comes from, and `C Z + D` is the change
  of frame.

Batch S19(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The frame `v ↦ (Z v, v)` of the subspace `L_Z`. -/
def frame (Z : Matrix n n ℂ) : (n → ℂ) →ₗ[ℂ] (n ⊕ n → ℂ) where
  toFun v := Sum.elim (Z *ᵥ v) v
  map_add' v w := by
    ext (i | i) <;> simp [mulVec_add]
  map_smul' c v := by
    ext (i | i) <;> simp [mulVec_smul]

theorem frame_apply (Z : Matrix n n ℂ) (v : n → ℂ) : frame Z v = Sum.elim (Z *ᵥ v) v := rfl

/-- `L_Z`, the column space of `(Z; 1)`. -/
def lagrangian (Z : Matrix n n ℂ) : Submodule ℂ (n ⊕ n → ℂ) := LinearMap.range (frame Z)

theorem frame_injective (Z : Matrix n n ℂ) : Function.Injective (frame Z) := by
  intro v w h
  funext i
  have := congrFun h (Sum.inr i)
  simpa [frame_apply] using this

/-- The symplectic form `ω(x, y) = xᵀ J y` on `ℂ^{2n}`. -/
def omega (x y : n ⊕ n → ℂ) : ℂ := x ⬝ᵥ (J n ℂ *ᵥ y)

theorem omega_frame (Z : Matrix n n ℂ) (v w : n → ℂ) :
    omega (frame Z v) (frame Z w) = v ⬝ᵥ ((Z - Zᵀ) *ᵥ w) := by
  have h1 : J n ℂ *ᵥ Sum.elim (Z *ᵥ w) w = Sum.elim (-w) (Z *ᵥ w) := by
    rw [J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have h2 : (Z *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Zᵀ *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [omega, frame_apply, frame_apply, h1, sub_mulVec, dotProduct_sub, ← h2]
  simp [dotProduct, Fintype.sum_sum_type]
  ring

/-- **`L_Z` is isotropic if and only if `Z` is symmetric.** -/
theorem isotropic_iff_isSymm (Z : Matrix n n ℂ) :
    (∀ x ∈ lagrangian Z, ∀ y ∈ lagrangian Z, omega x y = 0) ↔ Z.IsSymm := by
  constructor
  · intro h
    have h0 : Z - Zᵀ = 0 := by
      ext i j
      have := h _ ⟨Pi.single i 1, rfl⟩ _ ⟨Pi.single j 1, rfl⟩
      rw [omega_frame] at this
      simpa using this
    exact (sub_eq_zero.mp h0).symm
  · rintro hZ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [omega_frame, hZ.eq, sub_self, zero_mulVec, dotProduct_zero]

/-- `M (Z v, v) = ((M·Z) w, w)` with `w = (C Z + D) v`. -/
theorem mulVec_frame {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) (v : n → ℂ) :
    (M.map Complex.ofReal) *ᵥ frame Z v = frame (act M Z) (den M Z *ᵥ v) := by
  have hdet : IsUnit (den M Z).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  have hM' : M.map Complex.ofReal = fromBlocks (cx M.toBlocks₁₁) (cx M.toBlocks₁₂)
      (cx M.toBlocks₂₁) (cx M.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_map]
    rfl
  rw [hM', frame_apply, frame_apply, fromBlocks_mulVec]
  have e : act M Z *ᵥ (den M Z *ᵥ v) = num M Z *ᵥ v := by
    rw [mulVec_mulVec, act, Matrix.nonsing_inv_mul_cancel_right _ _ hdet]
  rw [e, num, den, add_mulVec, add_mulVec]
  simp [mulVec_mulVec]

/-- **The action of `Sp(2n, ℝ)` on `ℍ_n` is the linear action on subspaces of `ℂ^{2n}`**:
`M · L_Z = L_{M·Z}`. -/
theorem map_lagrangian {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ)
    {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    (lagrangian Z).map (Matrix.toLin' (M.map Complex.ofReal)) = lagrangian (act M Z) := by
  have hdet : IsUnit (den M Z).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  ext x
  simp only [lagrangian, Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and,
    Matrix.toLin'_apply]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨den M Z *ᵥ v, (mulVec_frame hM hZ v).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(den M Z)⁻¹ *ᵥ w, ?_⟩
    rw [mulVec_frame hM hZ, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

end TauTrack.Siegel
