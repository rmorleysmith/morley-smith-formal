module

public import Mathlib

/-!
# The local Rankin–Selberg identity

S69 stage 1 (`docs/S69-RANKIN-SELBERG-P.md`). Let `a_k`, `b_k` be the coefficients at `p^k` of two
Hecke eigenforms at a good prime:
- `a_{k+2} = s a_{k+1} − P a_k` with `a₀ = 1`, `a₁ = s`;
- `b_{k+2} = σ b_{k+1} − Q b_k` with `b₀ = 1`, `b₁ = σ`.

Here `s = x₁ + x₂`, `P = x₁x₂` and `σ = u₁ + u₂`, `Q = u₁u₂` in terms of the Satake roots. Then the
products `c_k = a_k b_k` satisfy

  `(1 − e₁T + e₂T² − e₃T³ + e₄T⁴) · ∑ c_k T^k = 1 − PQ T²`   (`rankin_local`),

where `∏_{i,j} (1 − x_i u_j T) = 1 − e₁T + e₂T² − e₃T³ + e₄T⁴`, with `e₁ = sσ`,
`e₂ = s²Q + σ²P − 2PQ`, `e₃ = sσPQ` and `e₄ = P²Q²` (`satake_product`).

Since `PQ = ε_f(p) ε_g(p) p^{k₁ + k₂ − 2}`, this gives, prime by prime,
`L(f ⊗ g, s) = L(2s − (k₁ + k₂ − 2), ε_f ε_g) · ∑ a_n b_n n^{−s}`. A prime inert in the CM field
of `g` is the case `σ = 0`, `Q = −Φ((p))`. For `L(P, s)` the identity reads
`L(ψ, s) = (1 + 27·9^{−s}) L(2s − 3, χ₋₄) ∑ a_n b_n n^{−s}`, with `f₁` the Gaussian theta series
and `f₂ = η(2z)³η(6z)³` (`scripts/numerics/zeta12_rankin_selberg_p.py`). The proof needs no roots:
the recurrence of order 4 is a polynomial identity in `a_n, a_{n+1}, b_n, b_{n+1}`.
-/

@[expose] public section

namespace TauTrack.PsiRankinSelberg

variable {R : Type*} [CommRing R]

/-- A sequence with `a₀ = 1`, `a₁ = s` and `a_{k+2} = s a_{k+1} − P a_k`: the coefficients at
`p^k` of a Hecke eigenform at a good prime. -/
def heckeSeq (s P : R) : ℕ → R
  | 0 => 1
  | 1 => s
  | k + 2 => s * heckeSeq s P (k + 1) - P * heckeSeq s P k

theorem heckeSeq_add_two (s P : R) (k : ℕ) :
    heckeSeq s P (k + 2) = s * heckeSeq s P (k + 1) - P * heckeSeq s P k := rfl

/-- The Satake product `∏_{i,j} (1 − xᵢuⱼT)`, from the elementary symmetric functions. -/
theorem satake_product (x₁ x₂ u₁ u₂ T : R) :
    (1 - x₁ * u₁ * T) * (1 - x₁ * u₂ * T) * (1 - x₂ * u₁ * T) * (1 - x₂ * u₂ * T) =
      1 - (x₁ + x₂) * (u₁ + u₂) * T +
        ((x₁ + x₂) ^ 2 * (u₁ * u₂) + (u₁ + u₂) ^ 2 * (x₁ * x₂) - 2 * (x₁ * x₂) * (u₁ * u₂)) * T ^ 2 -
        (x₁ + x₂) * (u₁ + u₂) * (x₁ * x₂) * (u₁ * u₂) * T ^ 3 +
        (x₁ * x₂) ^ 2 * (u₁ * u₂) ^ 2 * T ^ 4 := by
  ring

variable (s P σ Q : R)

/-- The four coefficients of the Satake product. -/
def e₁ : R := s * σ
def e₂ : R := s ^ 2 * Q + σ ^ 2 * P - 2 * P * Q
def e₃ : R := s * σ * P * Q
def e₄ : R := P ^ 2 * Q ^ 2

/-- `c_k = a_k b_k`. -/
def rsSeq (k : ℕ) : R := heckeSeq s P k * heckeSeq σ Q k

/-- **The recurrence of order 4.** -/
theorem rsSeq_rec (n : ℕ) :
    rsSeq s P σ Q (n + 4) - e₁ s σ * rsSeq s P σ Q (n + 3) + e₂ s P σ Q * rsSeq s P σ Q (n + 2) -
      e₃ s P σ Q * rsSeq s P σ Q (n + 1) + e₄ P Q * rsSeq s P σ Q n = 0 := by
  simp only [rsSeq, e₁, e₂, e₃, e₄, heckeSeq_add_two]
  ring

/-- The initial terms: the product of `1 − e₁T + ⋯` with `∑ c_k T^k` is `1 + 0T − PQT² + 0T³`
up to `T³`. -/
theorem rsSeq_init :
    rsSeq s P σ Q 0 = 1 ∧ rsSeq s P σ Q 1 - e₁ s σ = 0 ∧
      rsSeq s P σ Q 2 - e₁ s σ * rsSeq s P σ Q 1 + e₂ s P σ Q = -(P * Q) ∧
      rsSeq s P σ Q 3 - e₁ s σ * rsSeq s P σ Q 2 + e₂ s P σ Q * rsSeq s P σ Q 1 -
        e₃ s P σ Q = 0 := by
  simp only [rsSeq, e₁, e₂, e₃, heckeSeq]
  refine ⟨by ring, by ring, by ring, by ring⟩

open PowerSeries in
/-- **The local Rankin–Selberg identity** as formal power series:
`(1 − e₁T + e₂T² − e₃T³ + e₄T⁴) · ∑ a_k b_k T^k = 1 − PQT²`. -/
theorem rankin_local :
    (1 - C (e₁ s σ) * X + C (e₂ s P σ Q) * X ^ 2 - C (e₃ s P σ Q) * X ^ 3 +
        C (e₄ P Q) * X ^ 4) * mk (rsSeq s P σ Q) =
      (1 - C (P * Q) * X ^ 2 : PowerSeries R) := by
  ext n
  obtain ⟨h0, h1, h2, h3⟩ := rsSeq_init s P σ Q
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_one]
  rw [show (X : PowerSeries R) * mk (rsSeq s P σ Q) = X ^ 1 * mk (rsSeq s P σ Q) by rw [pow_one],
    coeff_X_pow_mul']
  rcases n with _ | _ | _ | _ | n
  · simp [h0]
  · simp; linear_combination h1 - e₁ s σ * h0
  · simp; linear_combination h2 + e₂ s P σ Q * h0
  · simp; linear_combination h3 - e₃ s P σ Q * h0
  · have := rsSeq_rec s P σ Q n
    simp only [show n + 1 + 1 + 1 + 1 = n + 4 by ring, le_add_iff_nonneg_left, zero_le, ite_true,
      Nat.add_sub_cancel, coeff_X_pow]
    simp
    exact this

end TauTrack.PsiRankinSelberg
