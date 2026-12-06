module

public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-!
# Euler factors of a tensor square

For an endomorphism `g` of a 2-dimensional space with trace `a` and determinant `d`, the
eigenvalues of `g ⊗ g` are `α², β², αβ, αβ` (`α + β = a`, `αβ = d`), so

  `det(1 − X (g ⊗ g)) = (1 − (a² − 2d) X + d² X²) (1 − d X)²`.

* `tensorCharPoly a d`: the right-hand side, in terms of `a` and `d` only.
* `tensorCharPoly_eq_prod`: **`tensorCharPoly (α + β) (αβ) = (1 − α²X)(1 − β²X)(1 − αβX)²`**.

With `g ⊗ g = Sym²(g) ⊕ Λ²(g)`, the eigenvalue `αβ` occurs once in each: `Λ²(g) = det g`, and in
`Sym²(g)` alongside `α², β²`. For a Frobenius with `det = χ(p) p^w`, the first gives an Euler factor
of `L(χ, s − w)`, and the second is where a trivial character, hence a pole, can appear.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open Polynomial

namespace TauTrack.TatePoles

variable {R : Type*} [CommRing R]

/-- `det(1 − X (g ⊗ g))` for `g` of trace `a` and determinant `d` on a 2-dimensional space. -/
noncomputable def tensorCharPoly (a d : R) : R[X] :=
  (1 - C (a ^ 2 - 2 * d) * X + C (d ^ 2) * X ^ 2) * (1 - C d * X) ^ 2

/-- **The eigenvalues of `g ⊗ g` are `α², β², αβ, αβ`.** -/
theorem tensorCharPoly_eq_prod (α β : R) :
    tensorCharPoly (α + β) (α * β) =
      (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) * (1 - C (α * β) * X) ^ 2 := by
  unfold tensorCharPoly
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

end TauTrack.TatePoles
