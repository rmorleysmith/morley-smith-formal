module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# The pair of an orthogonal group and a symplectic group

Let `S` be a symmetric `m × m` matrix (the Gram matrix of a quadratic space `V`) and `J` the
standard symplectic matrix on `W = ℝ^{2n}`. On the tensor product `V ⊗ W`, of dimension `2nm`, the
matrix `S ⊗ J` is alternating. If `g` preserves `S` (`gᵀ S g = S`) and `γ` preserves `J`, then
`g ⊗ γ` preserves `S ⊗ J`. The two families `g ⊗ 1` and `1 ⊗ γ` commute.

So the orthogonal group of `S` and `Sp(2n)` sit inside the symplectic group of `S ⊗ J` as a pair
of commuting subgroups. For `S` the Gram matrix of a lattice `L` of rank `m`, the lattice
`L ⊗ ℤⁿ = Lⁿ` of the theta series is half of the lattice `L ⊗ ℤ^{2n}`.

* `transpose_kronecker_J`: `(S ⊗ J)ᵀ = −(S ⊗ J)` for `S` symmetric.
* `kronecker_preserves`: `(g ⊗ γ)ᵀ (S ⊗ J) (g ⊗ γ) = S ⊗ J`.
* `kronecker_one_commute`: `(g ⊗ 1)(1 ⊗ γ) = (1 ⊗ γ)(g ⊗ 1) = g ⊗ γ`.
* `isUnit_det_kronecker_J`: `S ⊗ J` is nondegenerate when `S` is.

Batch S15(c) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {R : Type*} [CommRing R]

/-- `S ⊗ J` is alternating when `S` is symmetric. -/
theorem transpose_kronecker_J {S : Matrix m m R} (hS : S.IsSymm) :
    (S ⊗ₖ J n R)ᵀ = -(S ⊗ₖ J n R) := by
  rw [← kroneckerMap_transpose, hS.eq, J_transpose]
  ext i j
  simp [kroneckerMap_apply]

/-- **The pair `(O(S), Sp(2n))`.** If `g` preserves the symmetric form `S` and `γ` is symplectic,
then `g ⊗ γ` preserves the alternating form `S ⊗ J`. -/
theorem kronecker_preserves {S g : Matrix m m R} (hg : gᵀ * S * g = S)
    {γ : Matrix (n ⊕ n) (n ⊕ n) R} (hγ : γ ∈ symplecticGroup n R) :
    (g ⊗ₖ γ)ᵀ * (S ⊗ₖ J n R) * (g ⊗ₖ γ) = S ⊗ₖ J n R := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, hg,
    SymplecticGroup.mem_iff'.mp hγ]

/-- The two factors commute, with product `g ⊗ γ`. -/
theorem kronecker_one_commute (g : Matrix m m R) (γ : Matrix (n ⊕ n) (n ⊕ n) R) :
    (g ⊗ₖ (1 : Matrix (n ⊕ n) (n ⊕ n) R)) * ((1 : Matrix m m R) ⊗ₖ γ) = g ⊗ₖ γ ∧
      ((1 : Matrix m m R) ⊗ₖ γ) * (g ⊗ₖ (1 : Matrix (n ⊕ n) (n ⊕ n) R)) = g ⊗ₖ γ := by
  constructor
  · rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `S ⊗ J` is nondegenerate when `S` is. -/
theorem isUnit_det_kronecker_J {S : Matrix m m R} (hS : IsUnit S.det) :
    IsUnit (S ⊗ₖ J n R).det := by
  rw [det_kronecker]
  exact (hS.pow _).mul ((isUnit_det_J n R).pow _)

end TauTrack.Siegel
