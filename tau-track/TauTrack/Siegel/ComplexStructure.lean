module

public import TauTrack.Siegel.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# The complex structure on `ℝ^{2n}` attached to a point of the Siegel upper half-space

For `Z = X + iY` in `ℍ_n`, the map `(x, y) ↦ x + Z y` identifies `ℝⁿ ⊕ ℝⁿ` with `ℂⁿ`, and the
lattice `ℤⁿ ⊕ ℤⁿ` with the period lattice `ℤⁿ + Z ℤⁿ` of the complex torus `ℂⁿ / (ℤⁿ + Z ℤⁿ)`.
Multiplication by `i` on `ℂⁿ` becomes the real matrix

  `J_Z = (−X Y⁻¹, −Y − X Y⁻¹ X; Y⁻¹, Y⁻¹ X)`.

* `complexStructure X Y`: the matrix `J_Z`.
* `complexStructure_mul_self`: `J_Z² = −1`.
* `transpose_mul_J_mul_complexStructure`: `J_Zᵀ J J_Z = J`, so `J_Z` is symplectic.
* `complexStructure_pos`: `(J_Z v) · (J v) > 0` for `v ≠ 0`; the symmetric matrix `J_Zᵀ J` is
  `(Y⁻¹, Y⁻¹X; XY⁻¹, Y + XY⁻¹X)`, positive definite.
* `period_complexStructure_re`, `period_complexStructure_im`: `J_Z` is multiplication by `i`
  under `(x, y) ↦ x + Z y`.
* `complexStructure_zero_one`: at `Z = i·1` it is Mathlib's `Matrix.J`.

The three properties are the Riemann bilinear relations for the standard symplectic form.

Batch S11(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex structure `J_Z` on `ℝⁿ ⊕ ℝⁿ` attached to `Z = X + iY`. -/
noncomputable def complexStructure (X Y : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (-(X * Y⁻¹)) (-Y - X * Y⁻¹ * X) Y⁻¹ (Y⁻¹ * X)

/-- The symmetric matrix `G_Z = (Y⁻¹, Y⁻¹X; XY⁻¹, Y + XY⁻¹X)`. -/
noncomputable def metricMatrix (X Y : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks Y⁻¹ (Y⁻¹ * X) (X * Y⁻¹) (Y + X * Y⁻¹ * X)

theorem complexStructure_mul_self {X Y : Matrix n n ℝ} (hY : IsUnit Y.det) :
    complexStructure X Y * complexStructure X Y = -1 := by
  have hPY : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hY
  have hYP : Y * Y⁻¹ = 1 := mul_nonsing_inv Y hY
  rw [complexStructure]
  generalize Y⁻¹ = P at hPY hYP ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  have h11 : -(X * P) * -(X * P) + (-Y - X * P * X) * P = -1 := by
    have : -(X * P) * -(X * P) + (-Y - X * P * X) * P = -(Y * P) := by noncomm_ring
    rw [this, hYP]
  have h12 : -(X * P) * (-Y - X * P * X) + (-Y - X * P * X) * (P * X) = -0 := by
    have : -(X * P) * (-Y - X * P * X) + (-Y - X * P * X) * (P * X) =
        X * (P * Y) - Y * P * X := by noncomm_ring
    rw [this, hPY, hYP]; simp
  have h21 : P * -(X * P) + P * X * P = -0 := by noncomm_ring
  have h22 : P * (-Y - X * P * X) + P * X * (P * X) = -1 := by
    have : P * (-Y - X * P * X) + P * X * (P * X) = -(P * Y) := by noncomm_ring
    rw [this, hPY]
  rw [h11, h12, h21, h22]

theorem transpose_complexStructure_mul_J {X Y : Matrix n n ℝ} (hX : X.IsSymm) (hY : Y.IsSymm) :
    (complexStructure X Y)ᵀ * J n ℝ = metricMatrix X Y := by
  have hP : (Y⁻¹)ᵀ = Y⁻¹ := by rw [transpose_nonsing_inv, hY.eq]
  rw [complexStructure, metricMatrix, J, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_neg, transpose_mul, transpose_sub, hX.eq, hY.eq, hP, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_neg, neg_sub, Matrix.mul_assoc]
  congr 1
  abel

theorem metricMatrix_mul_complexStructure {X Y : Matrix n n ℝ} (hY : IsUnit Y.det) :
    metricMatrix X Y * complexStructure X Y = J n ℝ := by
  have hPY : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hY
  have hYP : Y * Y⁻¹ = 1 := mul_nonsing_inv Y hY
  rw [complexStructure, metricMatrix, J]
  generalize Y⁻¹ = P at hPY hYP ⊢
  rw [fromBlocks_multiply]
  have h11 : P * -(X * P) + P * X * P = 0 := by noncomm_ring
  have h12 : P * (-Y - X * P * X) + P * X * (P * X) = -1 := by
    have : P * (-Y - X * P * X) + P * X * (P * X) = -(P * Y) := by noncomm_ring
    rw [this, hPY]
  have h21 : X * P * -(X * P) + (Y + X * P * X) * P = 1 := by
    have : X * P * -(X * P) + (Y + X * P * X) * P = Y * P := by noncomm_ring
    rw [this, hYP]
  have h22 : X * P * (-Y - X * P * X) + (Y + X * P * X) * (P * X) = 0 := by
    have : X * P * (-Y - X * P * X) + (Y + X * P * X) * (P * X) =
        Y * P * X - X * (P * Y) := by noncomm_ring
    rw [this, hPY, hYP]; simp
  rw [h11, h12, h21, h22]

/-- `J_Zᵀ J J_Z = J`: the complex structure preserves the symplectic form. -/
theorem transpose_mul_J_mul_complexStructure {X Y : Matrix n n ℝ} (hX : X.IsSymm)
    (hY : Y.IsSymm) (hYu : IsUnit Y.det) :
    (complexStructure X Y)ᵀ * J n ℝ * complexStructure X Y = J n ℝ := by
  rw [transpose_complexStructure_mul_J hX hY, metricMatrix_mul_complexStructure hYu]

/-- The matrix `G_Z` is positive definite when `Y` is. -/
theorem posDef_metricMatrix {X Y : Matrix n n ℝ} (hX : X.IsSymm) (hY : Y.PosDef) :
    (metricMatrix X Y).PosDef := by
  have hYs : Y.IsSymm := by
    have h := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hP : Y⁻¹.PosDef := hY.inv
  have hPs : (Y⁻¹)ᵀ = Y⁻¹ := by rw [transpose_nonsing_inv, hYs.eq]
  -- the block diagonal matrix `diag(Y⁻¹, Y)` is positive definite
  have hD : (fromBlocks Y⁻¹ 0 0 Y).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
      simp [hPs, hYs.eq]
    · obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y :=
        ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
      rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      by_cases hx : x = 0
      · have hy : y ≠ 0 := by
          rintro rfl; apply hv; subst hx; ext (i | i) <;> rfl
        subst hx
        have := hY.dotProduct_mulVec_pos hy
        simpa using this
      · have h1 := hP.dotProduct_mulVec_pos hx
        have h2 := hY.posSemidef.dotProduct_mulVec_nonneg y
        simp only [star_trivial] at h1 h2
        linarith
  -- and `G_Z = Tᵀ diag(Y⁻¹, Y) T` with `T = (1 X; 0 1)` invertible
  have hT : Function.Injective (fromBlocks (1 : Matrix n n ℝ) X 0 (1 : Matrix n n ℝ)).mulVec := by
    have hinv : fromBlocks (1 : Matrix n n ℝ) (-X) 0 (1 : Matrix n n ℝ) *
        fromBlocks (1 : Matrix n n ℝ) X 0 (1 : Matrix n n ℝ) = 1 := by
      rw [fromBlocks_multiply, ← fromBlocks_one]; simp
    intro u v huv
    have := congrArg (fromBlocks (1 : Matrix n n ℝ) (-X) 0 (1 : Matrix n n ℝ)).mulVec huv
    simpa only [mulVec_mulVec, hinv, one_mulVec] using this
  have h := hD.conjTranspose_mul_mul_same hT
  have he : (fromBlocks (1 : Matrix n n ℝ) X 0 (1 : Matrix n n ℝ))ᴴ * fromBlocks Y⁻¹ 0 0 Y *
      fromBlocks (1 : Matrix n n ℝ) X 0 (1 : Matrix n n ℝ) = metricMatrix X Y := by
    rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply, metricMatrix]
    simp [hX.eq, add_comm]
  rwa [he] at h

/-- The second Riemann relation: `(J_Z v) · (J v) > 0` for `v ≠ 0`. -/
theorem complexStructure_pos {X Y : Matrix n n ℝ} (hX : X.IsSymm) (hY : Y.PosDef)
    {v : n ⊕ n → ℝ} (hv : v ≠ 0) :
    0 < (complexStructure X Y *ᵥ v) ⬝ᵥ (J n ℝ *ᵥ v) := by
  have hYs : Y.IsSymm := by
    have h := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h := (posDef_metricMatrix hX hY).dotProduct_mulVec_pos hv
  rw [star_trivial, ← transpose_complexStructure_mul_J hX hYs, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm] at h
  rwa [dotProduct_comm]

/-- Under `(x, y) ↦ x + Z y` the matrix `J_Z` is multiplication by `i`, real part: if
`(x', y') = J_Z (x, y)` then `x' + X y' = −Y y`. Together with `period_complexStructure_im` this
says `x' + Z y' = i · (x + Z y)` for `Z = X + iY`. -/
theorem period_complexStructure_re {X Y : Matrix n n ℝ} (v : n ⊕ n → ℝ) :
    (complexStructure X Y *ᵥ v) ∘ Sum.inl + X *ᵥ ((complexStructure X Y *ᵥ v) ∘ Sum.inr) =
      -(Y *ᵥ (v ∘ Sum.inr)) := by
  rw [complexStructure, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_add, mulVec_mulVec, neg_mulVec,
    sub_mulVec, Matrix.mul_assoc]
  abel

/-- Under `(x, y) ↦ x + Z y` the matrix `J_Z` is multiplication by `i`, imaginary part: if
`(x', y') = J_Z (x, y)` then `Y y' = x + X y`. -/
theorem period_complexStructure_im {X Y : Matrix n n ℝ} (hY : IsUnit Y.det) (v : n ⊕ n → ℝ) :
    Y *ᵥ ((complexStructure X Y *ᵥ v) ∘ Sum.inr) = v ∘ Sum.inl + X *ᵥ (v ∘ Sum.inr) := by
  rw [complexStructure, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inr, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv Y hY, Matrix.one_mul, one_mulVec]

/-- At `Z = i·1` the complex structure is Mathlib's standard symplectic matrix `J`. -/
theorem complexStructure_zero_one : complexStructure (0 : Matrix n n ℝ) 1 = J n ℝ := by
  simp [complexStructure, J]

end TauTrack.Siegel
