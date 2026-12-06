module

public import Mathlib.Analysis.Complex.Basic

/-!
# Challenge: the Hecke Grössencharakter of `ℚ(i)` behind `η(4z)⁶` and harmonic lattice multipoles

For a Gaussian integer `α = a + bi` (represented as `(a, b) : ℤ × ℤ`), define

`psi (a, b) = (-1)^b * (a + bi)²` if `a + b` is odd, and `0` if `a + b` is even.

Equivalently `ψ((α)) = α²` on the canonical generator `α ≡ 1 (mod 2)` of an odd ideal of `ℤ[i]`.

1. `psi_one`: `psi (1, 0) = 1`.
2. `psi_mul_I`, `psi_mul_neg_one`: `psi` is invariant under the unit group `{±1, ±i}` of `ℤ[i]`,
   so it depends only on the ideal `(α)`.
3. `psi_mul`: `psi` is completely multiplicative on `ℤ[i]`.
4. `psi_add_conj`: `psi (a, b) + psi (a, -b) = ±2(a² − b²)` for odd `a + b`.
5. `split_prime_trace_bound`: `|2(a² − b²)| ≤ 2(a² + b²)`, the weight-3 Ramanujan–Petersson bound
   `|a_p| ≤ 2p` at split primes `p = a² + b²`.
6. `hexadecapole_eq_re_pow_four`: `x⁴ + y⁴ − (3/4)(x² + y²)² = Re((x + iy)⁴) / 4`, identifying
   the 2D cubic harmonic `K₄(x, y)` of Note 10 with the degree-4 Grössencharakter twist.

This file imports only Mathlib and states the results only; the proofs are in `Solution.lean`.
-/

@[expose] public section

namespace GaussianHeckeChar

/-- Multiplication in `ℤ[i]` represented on `ℤ × ℤ`. -/
def gaussMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The Hecke Grössencharakter `ψ(a + bi)` of weight 3 and modulus `(2)` on `ℤ[i]`. -/
noncomputable def psi (x : ℤ × ℤ) : ℂ :=
  if (2 : ℤ) ∣ x.1 + x.2 then 0
  else (if (2 : ℤ) ∣ x.2 then (1 : ℂ) else -1) * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) ^ 2

theorem psi_one : psi (1, 0) = 1 := by
  sorry

theorem psi_mul_I (x : ℤ × ℤ) : psi (gaussMul (0, 1) x) = psi x := by
  sorry

theorem psi_mul_neg_one (x : ℤ × ℤ) : psi (gaussMul (-1, 0) x) = psi x := by
  sorry

theorem psi_mul (x y : ℤ × ℤ) : psi (gaussMul x y) = psi x * psi y := by
  sorry

theorem psi_add_conj (a b : ℤ) (hodd : ¬ (2 : ℤ) ∣ a + b) :
    psi (a, b) + psi (a, -b) =
      (if (2 : ℤ) ∣ b then (2 : ℂ) else -2) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
  sorry

theorem split_prime_trace_bound (a b : ℝ) :
    |2 * (a ^ 2 - b ^ 2)| ≤ 2 * (a ^ 2 + b ^ 2) := by
  sorry

theorem hexadecapole_eq_re_pow_four (x y : ℝ) :
    x ^ 4 + y ^ 4 - 3 / 4 * (x ^ 2 + y ^ 2) ^ 2 =
      (((x : ℂ) + (y : ℂ) * Complex.I) ^ 4).re / 4 := by
  sorry

end GaussianHeckeChar
