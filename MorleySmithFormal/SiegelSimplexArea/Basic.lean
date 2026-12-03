module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Degree-two Gram determinants, simplex areas, and Ramanujan `τ²` Euler factors

Implementation module for `SiegelSimplexArea.Challenge`.
-/

@[expose] public section

namespace MorleySmithFormal.SiegelSimplexArea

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
    normSq u * normSq v - (innerProd u v) ^ 2 = (signedDoubleArea u v) ^ 2 := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  dsimp [normSq, innerProd, signedDoubleArea]
  ring

theorem conjMul_eq_inner_area (u v : ℤ × ℤ) :
    gaussMul (gaussConj u) v = (innerProd u v, signedDoubleArea u v) := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  dsimp [gaussMul, gaussConj, innerProd, signedDoubleArea]
  ext <;> dsimp <;> ring

theorem normSq_gaussMul (u v : ℤ × ℤ) :
    normSq (gaussMul u v) = normSq u * normSq v := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  dsimp [normSq, gaussMul]
  ring

theorem conj_dvd_imp_gram (g q : ℤ × ℤ) (a b c d : ℤ)
    (ha : normSq g = a) (ha0 : a ≠ 0) (hdet : a * c - b ^ 2 = d ^ 2)
    (hmul : gaussMul g q = (b, d)) :
    normSq (gaussConj g) = a ∧ innerProd (gaussConj g) q = b ∧
      signedDoubleArea (gaussConj g) q = d ∧ normSq q = c := by
  rcases g with ⟨g1, g2⟩
  rcases q with ⟨q1, q2⟩
  dsimp [gaussConj, normSq, innerProd, signedDoubleArea, gaussMul] at ha hmul ⊢
  have h1 : g1 * q1 - g2 * q2 = b := congrArg Prod.fst hmul
  have h2 : g1 * q2 + g2 * q1 = d := congrArg Prod.snd hmul
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha]; ring
  · rw [← h1]; ring
  · rw [← h2]; ring
  · have hsq : a * (q1 ^ 2 + q2 ^ 2) = b ^ 2 + d ^ 2 := by
      rw [← ha, ← h1, ← h2]
      ring
    have hbd : b ^ 2 + d ^ 2 = a * c := by
      rw [← hdet]
      ring
    exact mul_left_cancel₀ ha0 (hsq.trans hbd)

theorem hecke_sq_euler_cancel {R : Type*} [CommRing R] (w X : R) :
    (1 - w * X) * (1 + w * X) = 1 - w ^ 2 * X ^ 2 := by
  ring

theorem hecke_sq_recurrence {R : Type*} [CommRing R] (t w : R) :
    t ^ 2 - (w + (t ^ 2 - 2 * w)) = w ∧
      (t ^ 2 - w) ^ 2 - (w + (t ^ 2 - 2 * w)) * t ^ 2 +
          (w * (t ^ 2 - 2 * w) + w ^ 2) = 0 ∧
      (t * (t ^ 2 - w) - w * t) ^ 2 - (w + (t ^ 2 - 2 * w)) * (t ^ 2 - w) ^ 2 +
          (w * (t ^ 2 - 2 * w) + w ^ 2) * t ^ 2 - w ^ 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

end MorleySmithFormal.SiegelSimplexArea
