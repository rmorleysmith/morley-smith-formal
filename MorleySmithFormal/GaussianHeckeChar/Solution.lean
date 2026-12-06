module

public import Mathlib.Analysis.Complex.Basic
public import MorleySmithFormal.GaussianHeckeChar.Basic

/-!
# Solution: the Hecke Grössencharakter of `ℚ(i)` behind `η(4z)⁶` and harmonic lattice multipoles

Restates `GaussianHeckeChar.Challenge` and discharges every theorem from
`MorleySmithFormal.GaussianHeckeChar`.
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

theorem psi_one : psi (1, 0) = 1 :=
  MorleySmithFormal.GaussianHeckeChar.psi_one

theorem psi_mul_I (x : ℤ × ℤ) : psi (gaussMul (0, 1) x) = psi x :=
  MorleySmithFormal.GaussianHeckeChar.psi_mul_I x

theorem psi_mul_neg_one (x : ℤ × ℤ) : psi (gaussMul (-1, 0) x) = psi x :=
  MorleySmithFormal.GaussianHeckeChar.psi_mul_neg_one x

theorem psi_mul (x y : ℤ × ℤ) : psi (gaussMul x y) = psi x * psi y :=
  MorleySmithFormal.GaussianHeckeChar.psi_mul x y

theorem psi_add_conj (a b : ℤ) (hodd : ¬ (2 : ℤ) ∣ a + b) :
    psi (a, b) + psi (a, -b) =
      (if (2 : ℤ) ∣ b then (2 : ℂ) else -2) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) :=
  MorleySmithFormal.GaussianHeckeChar.psi_add_conj a b hodd

theorem split_prime_trace_bound (a b : ℝ) :
    |2 * (a ^ 2 - b ^ 2)| ≤ 2 * (a ^ 2 + b ^ 2) :=
  MorleySmithFormal.GaussianHeckeChar.split_prime_trace_bound a b

theorem hexadecapole_eq_re_pow_four (x y : ℝ) :
    x ^ 4 + y ^ 4 - 3 / 4 * (x ^ 2 + y ^ 2) ^ 2 =
      (((x : ℂ) + (y : ℂ) * Complex.I) ^ 4).re / 4 :=
  MorleySmithFormal.GaussianHeckeChar.hexadecapole_eq_re_pow_four x y

end GaussianHeckeChar
