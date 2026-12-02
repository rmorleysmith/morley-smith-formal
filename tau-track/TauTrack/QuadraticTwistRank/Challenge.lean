module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Challenge: rank over a quadratic extension, and rank 0 over `ℚ(ζ₁₂)`

Let `L/K` be a separable extension of fields of degree 2, `L = K(z)` with `z² = d ∈ K`, and `2 ≠ 0`
in `K`. The statements say:

1. `rank_short_twist`: for the curve `E : y² = x³ + ax + b` over `K` and its quadratic twist
   `E_d : y² = x³ + d²ax + d³b`,

     `rank E(L) = rank E(K) + rank E_d(K)`,

   as cardinals, with no finiteness hypothesis (the rank of the group of points, as a `ℤ`-module);
2. `finrank_curve32a`, `finrank_curve27a3`: the elliptic curves `y² = x³ − x` (LMFDB 32.a3) and
   `y² + y = x³` (LMFDB 27.a3) have only finitely many points over the cyclotomic field `ℚ(ζ₁₂)`:
   their Mordell–Weil groups have rank 0 there.

Only Mathlib definitions are used. This file states the results only; the proofs are in
`Solution.lean`.
-/

@[expose] public section

open WeierstrassCurve Module

universe u

namespace QuadraticTwistRank

theorem rank_short_twist {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [DecidableEq K] [DecidableEq L] (hL : Module.finrank K L = 2)
    (h2 : (2 : K) ≠ 0) (a b d : K) {z : L} (hz : z ∉ Set.range (algebraMap K L))
    (hz2 : z ^ 2 = algebraMap K L d) :
    Module.rank ℤ ((⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).baseChange L).toAffine.Point =
      Module.rank ℤ (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).toAffine.Point +
        Module.rank ℤ (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve K).toAffine.Point := by
  sorry

open Classical in
theorem finrank_curve32a :
    finrank ℤ ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).baseChange
      (CyclotomicField 12 ℚ)).toAffine.Point = 0 := by
  sorry

open Classical in
theorem finrank_curve27a3 :
    finrank ℤ ((⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve ℚ).baseChange
      (CyclotomicField 12 ℚ)).toAffine.Point = 0 := by
  sorry

end QuadraticTwistRank
