module

public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Challenge: degree-two Gram determinants, simplex areas, and Ramanujan `τ²` Euler factors

1. `gram_det_eq_sq_area`: for any pair `(u, v)` in `ℤ[i]`, the Gram determinant
   `‖u‖² ‖v‖² − ⟨u, v⟩²` equals `(2 · Area(0, u, v))²` (`(u₁ v₂ − u₂ v₁)²`).
2. `conjMul_eq_inner_area`, `normSq_gaussMul`: multiplication of `conj(u)` by `v` in `ℤ[i]`
   records `(⟨u, v⟩, 2 · Area(0, u, v))` simultaneously, and `normSq` is multiplicative.
3. `conj_dvd_imp_gram`: any solution `g · q = (b, d)` in `ℤ[i]` with `N(g) = a > 0` and
   `a * c − b² = d²` yields a pair `(conj(g), q)` of Gram matrix `[[a, b], [b, c]]` and
   signed area `d/2` (Gauss's divisor characterisation of the degree-two theta series of `ℤ[i]`).
4. `hecke_sq_euler_cancel`, `hecke_sq_recurrence`: algebraic identities behind Ramanujan's
   `∑ τ(p^r)² X^r = (1 + p¹¹ X) / ((1 − p¹¹ X)(1 − (τ(p)² − 2p¹¹)X + p²² X²))`, explaining
   the `ζ(2s − 22)` denominator and `ζ(s − 11) L(s, Sym² Δ)` numerator.

This file imports only Mathlib and states the results only; the proofs are in `Solution.lean`.
-/

@[expose] public section

namespace SiegelSimplexArea

/-- Multiplication in `ℤ[i]` represented on `ℤ × ℤ`. -/
def gaussMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Conjugation in `ℤ[i]`. -/
def gaussConj (u : ℤ × ℤ) : ℤ × ℤ :=
  (u.1, -u.2)

/-- Norm squared `u₁² + u₂²` in `ℤ[i]`. -/
def normSq (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Euclidean inner product `u₁ v₁ + u₂ v₂` in `ℤ[i]`. -/
def innerProd (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

/-- Signed double area `u₁ v₂ − u₂ v₁` of the lattice triangle `(0, u, v)`. -/
def signedDoubleArea (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

theorem gram_det_eq_sq_area (u v : ℤ × ℤ) :
    normSq u * normSq v - (innerProd u v) ^ 2 = (signedDoubleArea u v) ^ 2 := by
  sorry

theorem conjMul_eq_inner_area (u v : ℤ × ℤ) :
    gaussMul (gaussConj u) v = (innerProd u v, signedDoubleArea u v) := by
  sorry

theorem normSq_gaussMul (u v : ℤ × ℤ) :
    normSq (gaussMul u v) = normSq u * normSq v := by
  sorry

theorem conj_dvd_imp_gram (g q : ℤ × ℤ) (a b c d : ℤ)
    (ha : normSq g = a) (ha0 : a ≠ 0) (hdet : a * c - b ^ 2 = d ^ 2)
    (hmul : gaussMul g q = (b, d)) :
    normSq (gaussConj g) = a ∧ innerProd (gaussConj g) q = b ∧
      signedDoubleArea (gaussConj g) q = d ∧ normSq q = c := by
  sorry

theorem hecke_sq_euler_cancel {R : Type*} [CommRing R] (w X : R) :
    (1 - w * X) * (1 + w * X) = 1 - w ^ 2 * X ^ 2 := by
  sorry

theorem hecke_sq_recurrence {R : Type*} [CommRing R] (t w : R) :
    t ^ 2 - (w + (t ^ 2 - 2 * w)) = w ∧
      (t ^ 2 - w) ^ 2 - (w + (t ^ 2 - 2 * w)) * t ^ 2 +
          (w * (t ^ 2 - 2 * w) + w ^ 2) = 0 ∧
      (t * (t ^ 2 - w) - w * t) ^ 2 - (w + (t ^ 2 - 2 * w)) * (t ^ 2 - w) ^ 2 +
          (w * (t ^ 2 - 2 * w) + w ^ 2) * t ^ 2 - w ^ 3 = 0 := by
  sorry

end SiegelSimplexArea
