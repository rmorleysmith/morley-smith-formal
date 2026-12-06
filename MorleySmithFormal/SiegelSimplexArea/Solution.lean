module

public import Mathlib.Algebra.Ring.Int.Defs
public import MorleySmithFormal.SiegelSimplexArea.Basic

/-!
# Solution: degree-two Gram determinants, simplex areas, and Ramanujan `τ²` Euler factors
-/

@[expose] public section

namespace SiegelSimplexArea

def gaussMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def gaussConj (u : ℤ × ℤ) : ℤ × ℤ :=
  (u.1, -u.2)

def normSq (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 + u.2 ^ 2

def innerProd (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

def signedDoubleArea (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

theorem gram_det_eq_sq_area (u v : ℤ × ℤ) :
    normSq u * normSq v - (innerProd u v) ^ 2 = (signedDoubleArea u v) ^ 2 :=
  MorleySmithFormal.SiegelSimplexArea.gram_det_eq_sq_area u v

theorem conjMul_eq_inner_area (u v : ℤ × ℤ) :
    gaussMul (gaussConj u) v = (innerProd u v, signedDoubleArea u v) :=
  MorleySmithFormal.SiegelSimplexArea.conjMul_eq_inner_area u v

theorem normSq_gaussMul (u v : ℤ × ℤ) :
    normSq (gaussMul u v) = normSq u * normSq v :=
  MorleySmithFormal.SiegelSimplexArea.normSq_gaussMul u v

theorem conj_dvd_imp_gram (g q : ℤ × ℤ) (a b c d : ℤ)
    (ha : normSq g = a) (ha0 : a ≠ 0) (hdet : a * c - b ^ 2 = d ^ 2)
    (hmul : gaussMul g q = (b, d)) :
    normSq (gaussConj g) = a ∧ innerProd (gaussConj g) q = b ∧
      signedDoubleArea (gaussConj g) q = d ∧ normSq q = c :=
  MorleySmithFormal.SiegelSimplexArea.conj_dvd_imp_gram g q a b c d ha ha0 hdet hmul

theorem hecke_sq_euler_cancel {R : Type*} [CommRing R] (w X : R) :
    (1 - w * X) * (1 + w * X) = 1 - w ^ 2 * X ^ 2 :=
  MorleySmithFormal.SiegelSimplexArea.hecke_sq_euler_cancel w X

theorem hecke_sq_recurrence {R : Type*} [CommRing R] (t w : R) :
    t ^ 2 - (w + (t ^ 2 - 2 * w)) = w ∧
      (t ^ 2 - w) ^ 2 - (w + (t ^ 2 - 2 * w)) * t ^ 2 +
          (w * (t ^ 2 - 2 * w) + w ^ 2) = 0 ∧
      (t * (t ^ 2 - w) - w * t) ^ 2 - (w + (t ^ 2 - 2 * w)) * (t ^ 2 - w) ^ 2 +
          (w * (t ^ 2 - 2 * w) + w ^ 2) * t ^ 2 - w ^ 3 = 0 :=
  MorleySmithFormal.SiegelSimplexArea.hecke_sq_recurrence t w

end SiegelSimplexArea
