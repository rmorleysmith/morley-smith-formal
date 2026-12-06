module

public import TauTrack.Siegel.ComplexStructure
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Quadratic Hamiltonians and the symplectic group

Phase space is `ℝⁿ ⊕ ℝⁿ` with coordinates `z = (q, p)`. A symmetric matrix `K` gives the quadratic
Hamiltonian `H_K(z) = ½ zᵀ K z`, with gradient `K z`. Hamilton's equations `q' = ∂H/∂p`,
`p' = −∂H/∂q` read `z' = −J K z`, where `J = (0, −1; 1, 0)` is Mathlib's `Matrix.J`.

* `hamiltonianField K = −J K`: the matrix of the linear vector field of `H_K`.
* `mem_sp_iff_isSymm`, `mem_sp_iff_exists`: the symplectic Lie algebra `sp(2n, ℝ)` is exactly the
  set of the matrices `hamiltonianField K` with `K` symmetric.
* `lie_hamiltonianField`: the commutator of two such fields is the field of the Poisson bracket,
  `poissonBracket K L = L J K − K J L`.
* `dotProduct_poissonBracket`: `½ zᵀ {K, L} z = ∇H_K(z) · X_L(z)`, the derivative of `H_K` along
  the field of `H_L`.
* `exp_mem_symplecticGroup`: the flow `exp(t A)` of a quadratic Hamiltonian lies in `Sp(2n, ℝ)`.
* `exp_add_smul`: the flow is a one-parameter group.
* `hamiltonianField_metricMatrix`, `exp_smul_hamiltonianField_metricMatrix`: for `Z = X + iY` in
  the Siegel upper half-space, the Hamiltonian `½ zᵀ G_Z z` is a harmonic oscillator: its field is
  `−J_Z` and
  its flow is `cos t − sin t · J_Z`, rotation in the complex structure of `Z`.

The statement `∇H_K(z) = K z` is the only piece of calculus involved and is not formalised here;
everything else is linear algebra.

Batch S15(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix NormedSpace

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The Lie algebra `sp(2n, ℝ)` -/

theorem mem_sp_iff (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    A ∈ LieAlgebra.Symplectic.sp n ℝ ↔ Aᵀ * J n ℝ = -(J n ℝ * A) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

/-- `A` lies in `sp(2n, ℝ)` exactly when `J A` is symmetric. -/
theorem mem_sp_iff_isSymm (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    A ∈ LieAlgebra.Symplectic.sp n ℝ ↔ (J n ℝ * A).IsSymm := by
  rw [mem_sp_iff, IsSymm, transpose_mul, J_transpose, Matrix.mul_neg]
  exact neg_eq_iff_eq_neg.symm

/-- The matrix `−J K` of the Hamiltonian vector field of `H_K(z) = ½ zᵀ K z`. -/
def hamiltonianField (K : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  -(J n ℝ * K)

theorem J_mul_hamiltonianField (K : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    J n ℝ * hamiltonianField K = K := by
  rw [hamiltonianField, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared]
  simp

theorem hamiltonianField_J_mul (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    hamiltonianField (J n ℝ * A) = A := by
  rw [hamiltonianField, ← Matrix.mul_assoc, J_squared]
  simp

theorem hamiltonianField_mem_sp {K : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hK : K.IsSymm) :
    hamiltonianField K ∈ LieAlgebra.Symplectic.sp n ℝ := by
  rw [mem_sp_iff_isSymm, J_mul_hamiltonianField]
  exact hK

/-- **`sp(2n, ℝ)` is the set of the vector fields of quadratic Hamiltonians.** -/
theorem mem_sp_iff_exists (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    A ∈ LieAlgebra.Symplectic.sp n ℝ ↔ ∃ K : Matrix (n ⊕ n) (n ⊕ n) ℝ, K.IsSymm ∧
      A = hamiltonianField K := by
  constructor
  · intro hA
    exact ⟨J n ℝ * A, (mem_sp_iff_isSymm A).mp hA, (hamiltonianField_J_mul A).symm⟩
  · rintro ⟨K, hK, rfl⟩
    exact hamiltonianField_mem_sp hK

/-! ## The Poisson bracket -/

/-- The Poisson bracket of the quadratic Hamiltonians of `K` and `L`, as a symmetric matrix:
`{H_K, H_L} = H_{L J K − K J L}`. -/
def poissonBracket (K L : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  L * J n ℝ * K - K * J n ℝ * L

theorem poissonBracket_isSymm {K L : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hK : K.IsSymm) (hL : L.IsSymm) :
    (poissonBracket K L).IsSymm := by
  rw [IsSymm, poissonBracket, transpose_sub, transpose_mul, transpose_mul, transpose_mul,
    transpose_mul, J_transpose, hK.eq, hL.eq]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

theorem poissonBracket_antisymm (K L : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    poissonBracket L K = -poissonBracket K L := by
  simp [poissonBracket]

/-- **The commutator of Hamiltonian fields is the field of the Poisson bracket.** -/
theorem lie_hamiltonianField (K L : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    ⁅hamiltonianField K, hamiltonianField L⁆ = hamiltonianField (poissonBracket K L) := by
  rw [Ring.lie_def, hamiltonianField, hamiltonianField, hamiltonianField, poissonBracket]
  noncomm_ring

/-- `½ zᵀ {K, L} z = (K z) · (X_L z)`: the Poisson bracket is the derivative of `H_K` along the
Hamiltonian field of `H_L`. -/
theorem dotProduct_poissonBracket {K L : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hK : K.IsSymm)
    (hL : L.IsSymm) (z : n ⊕ n → ℝ) :
    z ⬝ᵥ (poissonBracket K L *ᵥ z) = 2 * ((K *ᵥ z) ⬝ᵥ (hamiltonianField L *ᵥ z)) := by
  have key : ∀ S : Matrix (n ⊕ n) (n ⊕ n) ℝ, S.IsSymm → ∀ v w : n ⊕ n → ℝ,
      v ⬝ᵥ (S *ᵥ w) = (S *ᵥ v) ⬝ᵥ w := by
    intro S hS v w
    rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]
  have hJ : ∀ v w : n ⊕ n → ℝ, v ⬝ᵥ (J n ℝ *ᵥ w) = -(w ⬝ᵥ (J n ℝ *ᵥ v)) := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  rw [poissonBracket, hamiltonianField, sub_mulVec, dotProduct_sub, neg_mulVec, dotProduct_neg]
  simp only [← mulVec_mulVec]
  rw [key L hL, key K hK, hJ (L *ᵥ z)]
  ring

/-- Energy is conserved: `H_K` is constant along its own field, `(K z) · (X_K z) = 0`. -/
theorem dotProduct_hamiltonianField_self {K : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hK : K.IsSymm)
    (z : n ⊕ n → ℝ) : (K *ᵥ z) ⬝ᵥ (hamiltonianField K *ᵥ z) = 0 := by
  have h := dotProduct_poissonBracket hK hK z
  have h0 : poissonBracket K K = 0 := by simp [poissonBracket]
  rw [h0, zero_mulVec, dotProduct_zero] at h
  linarith

/-! ## The flow -/

/-- **The flow of a quadratic Hamiltonian is symplectic**: `exp A ∈ Sp(2n, ℝ)` for
`A ∈ sp(2n, ℝ)`. -/
theorem exp_mem_symplecticGroup {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hA : A ∈ LieAlgebra.Symplectic.sp n ℝ) : exp A ∈ symplecticGroup n ℝ := by
  rw [mem_sp_iff] at hA
  have hdet : IsUnit (J n ℝ).det := isUnit_det_J n ℝ
  have hJu : IsUnit (J n ℝ) := (isUnit_iff_isUnit_det _).mpr hdet
  have h1 : J n ℝ * Aᵀ * (J n ℝ)⁻¹ = -A := by
    rw [J_inv, Matrix.mul_neg, Matrix.mul_assoc, hA, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
      J_squared]
    simp
  have h2 : J n ℝ * exp Aᵀ = exp (-A) * J n ℝ := by
    have h := Matrix.exp_conj (J n ℝ) Aᵀ hJu
    rw [h1] at h
    rw [h, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [SymplecticGroup.mem_iff, ← Matrix.exp_transpose, Matrix.mul_assoc, h2, ← Matrix.mul_assoc,
    Matrix.exp_neg, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)),
    Matrix.one_mul]

theorem exp_smul_mem_symplecticGroup {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hA : A ∈ LieAlgebra.Symplectic.sp n ℝ) (t : ℝ) : exp (t • A) ∈ symplecticGroup n ℝ := by
  apply exp_mem_symplecticGroup
  rw [mem_sp_iff] at hA ⊢
  rw [transpose_smul, Matrix.smul_mul, hA, Matrix.mul_smul, smul_neg]

/-- The flow is a one-parameter group. -/
theorem exp_add_smul (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

/-! ## The harmonic oscillator of a point of the Siegel upper half-space -/

/-- The Hamiltonian field of `½ zᵀ G_Z z` is `−J_Z`. -/
theorem hamiltonianField_metricMatrix {X Y : Matrix n n ℝ} (hY : IsUnit Y.det) :
    hamiltonianField (metricMatrix X Y) = -complexStructure X Y := by
  have h1 := metricMatrix_mul_complexStructure (X := X) hY
  have h2 := complexStructure_mul_self (X := X) hY
  have hG : metricMatrix X Y = -(J n ℝ * complexStructure X Y) := by
    calc metricMatrix X Y
        = -(metricMatrix X Y * (complexStructure X Y * complexStructure X Y)) := by
          rw [h2]; simp
      _ = -(J n ℝ * complexStructure X Y) := by rw [← Matrix.mul_assoc, h1]
  rw [hamiltonianField, hG, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, J_squared]
  simp

open scoped Matrix.Norms.Operator in
/-- For a real matrix with `M² = −1`, `exp(t M) = cos t + sin t · M`. -/
theorem exp_smul_of_mul_self_eq_neg_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M * M = -1) (t : ℝ) :
    exp (t • M) = Real.cos t • (1 : Matrix m m ℝ) + Real.sin t • M := by
  let f : ℂ →ₐ[ℝ] Matrix m m ℝ := Complex.liftAux M hM
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have h := map_exp f hf ((t : ℂ) * Complex.I)
  have e1 : f ((t : ℂ) * Complex.I) = t • M := by
    change Complex.liftAux M hM _ = _
    rw [Complex.liftAux_apply]
    simp
  have e2 : f (exp ((t : ℂ) * Complex.I)) = Real.cos t • (1 : Matrix m m ℝ) + Real.sin t • M := by
    rw [← Complex.exp_eq_exp_ℂ]
    change Complex.liftAux M hM _ = _
    rw [Complex.liftAux_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Algebra.algebraMap_eq_smul_one]
  rw [← e1]
  exact h.symm.trans e2

/-- **The flow of the harmonic oscillator of `Z`** is rotation in the complex structure `J_Z`:
`exp(t · X_{G_Z}) = cos t − sin t · J_Z`. -/
theorem exp_smul_hamiltonianField_metricMatrix {X Y : Matrix n n ℝ} (hY : IsUnit Y.det)
    (t : ℝ) :
    exp (t • hamiltonianField (metricMatrix X Y)) =
      Real.cos t • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - Real.sin t • complexStructure X Y := by
  have hM : (-complexStructure X Y) * (-complexStructure X Y) = -1 := by
    rw [neg_mul_neg, complexStructure_mul_self hY]
  rw [hamiltonianField_metricMatrix hY, exp_smul_of_mul_self_eq_neg_one hM, smul_neg,
    sub_eq_add_neg]

/-- The oscillator of `Z` has period `2π`. -/
theorem exp_two_pi_smul_hamiltonianField_metricMatrix {X Y : Matrix n n ℝ}
    (hY : IsUnit Y.det) :
    exp ((2 * Real.pi) • hamiltonianField (metricMatrix X Y)) = 1 := by
  rw [exp_smul_hamiltonianField_metricMatrix hY]
  simp

end TauTrack.Siegel
