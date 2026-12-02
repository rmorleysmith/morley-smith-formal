module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Challenge: the local factors of the singular series of the genus-two Siegel Eisenstein series

For `T = (n, r, m) ∈ ℤ³`, the index of the Fourier coefficient at `e(nz + rτ + mw)` of a Siegel
modular form of degree two, and `a ≥ 1`, let

  `S_T(a) = Σ e((mb + nc + rx)/a)`,

the sum over the residues `(b, c, x)` modulo `a` with `a ∣ bc − x²` and, for every prime `ℓ ∣ a`,
not all of `ℓ ∣ b`, `ℓ ∣ c`, `ℓ ∣ x`, `aℓ ∣ bc − x²` (`plCond`, `plSum`). These are the residues of
the bottom rows `(C, D)` of `Sp₄(ℤ)` with `det C = a`, read through their Plücker coordinates, and
`S_T(a)` is the exponential sum of the singular series of the Siegel Eisenstein series `E⁽²⁾_k`
(Siegel 1939; Maass 1971). The statements say:

1. `plSum_mul`: `S_T(aa') = S_T(a) S_T(a')` for coprime `a, a'`, so the singular series is an
   Euler product;
2. `plSum_prime`: for an odd prime `p` and `T ≢ 0` modulo `p`,
   `S_T(p) = χ_p(r² − 4nm) p − 1`, with `χ_p` the Legendre symbol;
3. `kaufhold`: for an odd prime `p`, `T₀ = (n, r, m)` not divisible by `p`, its discriminant
   `r² − 4nm = p^{2β} Δ₁` with `p² ∤ Δ₁`, `χ = (Δ₁/p)` (so `χ = 0` when `p ∣ Δ₁`), and every `α`,
   the local series `L_p(T, X) = Σ_j S_T(p^j) X^j` of `T = p^α T₀` satisfies

     `(1 − χpX) L_p(T, X) = (1 − X)(1 − p²X²) F_{α, β+α}(X)`,

   with `F_{α, B} = Σ_{i ≤ α} (p²X)^i G_{B−i}`, `G_0 = 1`, `G_{b+1} = 1 − χpX + p³X² G_b`
   (`kaufG`, `kaufF`): Kaufhold's polynomials (1959);
4. `kaufG_eq`: `G_b = Σ_{j ≤ b} (p³X²)^j − χpX Σ_{j < b} (p³X²)^j`;
5. `cohen_G`, `cohen_F`: at `X = p^{−k}`, `k = k' + 2`,
   `p^{(2k−3)b} G_b(p^{−k}) = σ_{2k−3}(p^b) − χ p^{k−2} σ_{2k−3}(p^{b−1})`, the `p`-part of the
   divisor sum in Cohen's function `H(k − 1, N)` (1975), and `F_{α, B}(p^{−k})` is the
   corresponding local form of Maass's divisor sum over the content of `T`
   (here `σ_s(p^b)` is written `sigP (p^s) (b + 1)`).

Only Mathlib definitions are used. This file states the results only; the proofs are in
`Solution.lean`.
-/

@[expose] public section

open Complex PowerSeries
open scoped Real

namespace SiegelSingularSeries

/-- `e(t/a) = exp(2πi t/a)`. -/
noncomputable def ePh (a : ℕ) (t : ℤ) : ℂ := Complex.exp (2 * π * I * t / a)

/-- The residues `(b, c, x)` modulo `a` of the Plücker points with `det C = a`: `a ∣ bc − x²` and,
at every prime `ℓ ∣ a`, not all of `ℓ ∣ b, c, x` and `aℓ ∣ bc − x²`. -/
def plCond (a : ℕ) (b c x : ℤ) : Prop :=
  (a : ℤ) ∣ b * c - x ^ 2 ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a →
    ¬((ℓ : ℤ) ∣ b ∧ (ℓ : ℤ) ∣ c ∧ (ℓ : ℤ) ∣ x ∧ ((a : ℤ) * ℓ) ∣ b * c - x ^ 2)

open Classical in
/-- `S_T(a) = Σ_{(b, c, x) mod a, plCond} e((mb + nc + rx)/a)` for `T = (n, r, m)`. -/
noncomputable def plSum (T : ℤ × ℤ × ℤ) (a : ℕ) [NeZero a] : ℂ :=
  ∑ v : ZMod a × ZMod a × ZMod a,
    if plCond a v.1.val v.2.1.val v.2.2.val then
      ePh a (T.2.2 * v.1.val + T.1 * v.2.1.val + T.2.1 * v.2.2.val)
    else 0

/-- Kaufhold's polynomials: `G_0 = 1`, `G_{b+1} = 1 − χpX + p³X² G_b`. -/
noncomputable def kaufG (p : ℕ) (χ : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | b + 1 => 1 - Polynomial.C (χ * p) * Polynomial.X +
      Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2 * kaufG p χ b

/-- `F_{α, B} = Σ_{i ≤ α} (p²X)^i G_{B−i}`. -/
noncomputable def kaufF (p : ℕ) (χ : ℂ) (α B : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (α + 1), (Polynomial.C ((p : ℂ) ^ 2) * Polynomial.X) ^ i * kaufG p χ (B - i)

/-- `1 + P + ⋯ + P^{n−1}`; at `P = p^s` this is `σ_s(p^{n−1})`. -/
noncomputable def sigP (P : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, P ^ i

theorem plSum_mul (T : ℤ × ℤ × ℤ) {a a' : ℕ} [NeZero a] [NeZero a'] (h : Nat.Coprime a a') :
    plSum T (a * a') = plSum T a * plSum T a' := by
  sorry

theorem plSum_prime (p : ℕ) [Fact p.Prime] (T : ℤ × ℤ × ℤ) (hp2 : p ≠ 2)
    (hT : ¬((T.1 : ZMod p) = 0 ∧ (T.2.1 : ZMod p) = 0 ∧ (T.2.2 : ZMod p) = 0)) :
    plSum T p = (quadraticChar (ZMod p) ((T.2.1 : ZMod p) ^ 2 - 4 * T.1 * T.2.2) : ℂ) * p - 1 := by
  sorry

theorem kaufhold (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n r m : ℤ)
    (hT : ¬((p : ℤ) ∣ m ∧ (p : ℤ) ∣ n ∧ (p : ℤ) ∣ r)) (Δ₁ : ℤ) (β : ℕ)
    (hΔ : r ^ 2 - 4 * n * m = (p : ℤ) ^ (2 * β) * Δ₁) (hΔ1 : ¬ (p : ℤ) ^ 2 ∣ Δ₁) (α : ℕ) :
    (1 - C ((quadraticChar (ZMod p) (Δ₁ : ZMod p) : ℂ) * p) * X) *
      mk (fun j ↦ plSum ((p : ℤ) ^ α * n, (p : ℤ) ^ α * r, (p : ℤ) ^ α * m) (p ^ j)) =
    (1 - X) * (1 - C ((p : ℂ) ^ 2) * X ^ 2) *
      (kaufF p (quadraticChar (ZMod p) (Δ₁ : ZMod p) : ℂ) α (β + α) : PowerSeries ℂ) := by
  sorry

theorem kaufG_eq (p : ℕ) (χ : ℂ) (b : ℕ) :
    kaufG p χ b = ∑ j ∈ Finset.range (b + 1), (Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2) ^ j -
      Polynomial.C (χ * p) * Polynomial.X *
        ∑ j ∈ Finset.range b, (Polynomial.C ((p : ℂ) ^ 3) * Polynomial.X ^ 2) ^ j := by
  sorry

theorem cohen_G (p : ℕ) (χ : ℂ) (k' : ℕ) (x : ℂ) (hx : (p : ℂ) ^ (k' + 2) * x = 1) (b : ℕ) :
    ((p : ℂ) ^ (2 * k' + 1)) ^ b * (kaufG p χ b).eval x =
      sigP ((p : ℂ) ^ (2 * k' + 1)) (b + 1) -
        χ * (p : ℂ) ^ k' * sigP ((p : ℂ) ^ (2 * k' + 1)) b := by
  sorry

theorem cohen_F (p : ℕ) (χ : ℂ) (k' : ℕ) (x : ℂ) (hx : (p : ℂ) ^ (k' + 2) * x = 1) (α B : ℕ)
    (hαB : α ≤ B) :
    ((p : ℂ) ^ (2 * k' + 1)) ^ B * (kaufF p χ α B).eval x =
      ∑ i ∈ Finset.range (α + 1), ((p : ℂ) ^ (k' + 1)) ^ i *
        (sigP ((p : ℂ) ^ (2 * k' + 1)) (B - i + 1) -
          χ * (p : ℂ) ^ k' * sigP ((p : ℂ) ^ (2 * k' + 1)) (B - i)) := by
  sorry

end SiegelSingularSeries
