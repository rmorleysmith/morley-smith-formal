module

public import Mathlib

/-!
# The Picard test: the symmetry pieces of `H³(Jac C₀)`, `C₀ : y³ = x⁴ + 1`

S68, construction sheet `docs/CS-GKS-TRIPLE.md`. The curve `C₀` has the automorphism
`σ (x, y) = (i x, ρ y)` of order 12. Its holomorphic differentials `x^m dx / y^n`
(`(m, n) = (0, 2), (1, 2), (0, 1)`) are eigenvectors with character `i^(m+1) ρ^(-n)`, recorded
here as `(m + 1, -n) ∈ ZMod 4 × ZMod 3`. Adding the complex conjugates, `H¹(C₀) ⊗ ℂ` is the sum
of the six characters `(a, b)` with `a ≠ 0`, `b ≠ 0`.

`H³(Jac C₀) = ∧³H¹` has the wedge monomials of three distinct characters as an eigenbasis, so the
invariants of `σ^k` are spanned by the triples whose character sum is killed by `k`. We count them:

* `invUnder_one`: no triple is `σ`-invariant, so `(∧³H¹)^{μ₁₂} = 0`.
* `invUnder_two`: exactly two triples are `σ²`-invariant (`σ²` generates the `μ₆` that acts on the
  whole family `y³ = x⁴ + 2t x² + 1`); their Hodge types are `(2,1)` and `(1,2)`
  (`hodge_invUnder_two`), and `σ` acts on both by `i⁶ = -1` (`sum_invUnder_two`).
* `h1_invUnder_two`: `H¹` has no `σ²`-invariants, so `θ ∧ H¹` contributes nothing and both counts
  hold for the primitive part `H³_prim` as well.
* `card_tensor_invariants`: in the full cube `H¹^{⊗3}` there are 12 invariant monomials, so the
  vanishing is a property of the alternating cube, which is where the Ceresa class lives.

Read with Laga–Shnidman's criterion (*Vanishing criteria for Ceresa cycles*, Compositio 2025:
`H³_prim(J)^{Aut C} = 0` implies the Ceresa class vanishes in `CH₁(J) ⊗ ℚ`), the first count is
the torsion of the Ceresa cycle of `C₀`, the case `t = 0` of their bielliptic Picard family; their
criterion is classical input here, not formalised. The two-dimensional `μ₆` piece is
`h¹(E)(-1)` with `E : y² = x³ + 1` (36a1) at `t = 0`; `scripts/numerics/zeta12_picard_ceresa.py`
checks that Frobenius identification exactly (`p < 110`) and that 36a1 has root number `+1`,
rank 0, so no zero is forced.
-/

@[expose] public section

namespace TauTrack.Zeta12.PicardInvariants

/-- `σ (x, y) = (i x, ρ y)` preserves `y³ = x⁴ + 1` whenever `i⁴ = 1`, `ρ³ = 1`. -/
theorem sigma_preserves {R : Type*} [CommRing R] {i ρ x y : R} (hi : i ^ 4 = 1) (hρ : ρ ^ 3 = 1)
    (h : y ^ 3 = x ^ 4 + 1) : (ρ * y) ^ 3 = (i * x) ^ 4 + 1 := by
  rw [mul_pow, mul_pow, hi, hρ, one_mul, one_mul, h]

/-- The family symmetry `(x, y) ↦ (-x, ρ y)` preserves `y³ = x⁴ + a x² + b`. -/
theorem tau_preserves {R : Type*} [CommRing R] {ρ a b x y : R} (hρ : ρ ^ 3 = 1)
    (h : y ^ 3 = x ^ 4 + a * x ^ 2 + b) : (ρ * y) ^ 3 = (-x) ^ 4 + a * (-x) ^ 2 + b := by
  rw [mul_pow, hρ, one_mul, h]; ring

/-- The character of `σ` on `x^m dx / y^n`: `σ^*` multiplies it by `i^(m+1) ρ^(-n)`. -/
def diffChar (m n : ℕ) : ZMod 4 × ZMod 3 := ((m + 1 : ℕ), -(n : ZMod 3))

/-- The characters of the genus-three basis `dx/y², x dx/y², dx/y` (the `(1,0)` part). -/
def holChars : Finset (ZMod 4 × ZMod 3) := {diffChar 0 2, diffChar 1 2, diffChar 0 1}

/-- The characters of `H¹(C₀) ⊗ ℂ`: holomorphic ones and their conjugates. -/
def h1Chars : Finset (ZMod 4 × ZMod 3) := holChars ∪ holChars.image Neg.neg

theorem h1Chars_eq : h1Chars = Finset.univ.filter (fun c => c.1 ≠ 0 ∧ c.2 ≠ 0) := by decide

theorem card_h1Chars : h1Chars.card = 6 := by decide

theorem disjoint_holChars : Disjoint holChars (holChars.image Neg.neg) := by decide

/-- The wedge monomials of `∧³H¹` (three distinct characters) fixed by `σ^k`. -/
def invUnder (k : ℕ) : Finset (Finset (ZMod 4 × ZMod 3)) :=
  (h1Chars.powersetCard 3).filter (fun t => k • t.sum id = 0)

theorem card_wedge_three : (h1Chars.powersetCard 3).card = 20 := by decide

/-- **`(∧³H¹(C₀))^{μ₁₂} = 0`.** -/
theorem invUnder_one : invUnder 1 = ∅ := by decide

/-- The `μ₆ = ⟨σ²⟩` invariants: the two lines `det V₁`, `det V₂`. -/
theorem invUnder_two :
    invUnder 2 = {{(1, 1), (2, 1), (3, 1)}, {(1, 2), (2, 2), (3, 2)}} := by decide

theorem card_invUnder_two : (invUnder 2).card = 2 := by decide

/-- Hodge types of the `μ₆` piece: `(2,1)` and `(1,2)` (number of holomorphic factors). -/
theorem hodge_invUnder_two :
    ((({(1, 1), (2, 1), (3, 1)} : Finset (ZMod 4 × ZMod 3)) ∩ holChars).card = 2) ∧
    ((({(1, 2), (2, 2), (3, 2)} : Finset (ZMod 4 × ZMod 3)) ∩ holChars).card = 1) := by decide

/-- `σ` acts on the `μ₆` piece by `i² ρ⁰ = -1`. -/
theorem sum_invUnder_two : ∀ t ∈ invUnder 2, t.sum id = (2, 0) := by
  rw [invUnder_two]
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> rfl

/-- `H¹` itself has no `σ²`-invariant character, so `θ ∧ H¹` has no invariants. -/
theorem h1_invUnder_two : h1Chars.filter (fun c => 2 • c = 0) = ∅ := by decide

/-- In the full cube `H¹^{⊗3}` there are 12 `σ`-invariant monomials. -/
theorem card_tensor_invariants :
    ((Fintype.piFinset fun _ : Fin 3 => h1Chars).filter (fun v => ∑ j, v j = 0)).card = 12 := by
  decide +kernel

end TauTrack.Zeta12.PicardInvariants
