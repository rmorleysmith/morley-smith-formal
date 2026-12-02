module

public import Mathlib

/-!
# Challenge: the functional equation of `L(ψ, s)` for a Hecke character of `ℚ(ζ₁₂)`

Let `K = ℚ(ζ₁₂)` (Mathlib's `CyclotomicField 12 ℚ`), `ζ` the primitive twelfth root of unity of
Mathlib's `IsCyclotomicExtension.zeta`, and `w = e^{2πi/24}`. Every element of `𝓞 K` is
`c₀ + c₁ζ + c₂ζ² + c₃ζ³` with `c ∈ ℤ⁴` (`coordOf`). For such `π` put

* `N₁π = a + bi`, `a, b` the integer quadratic forms `normI c`: the relative norm to `ℚ(i)`;
* `N₂π = c' + d'ρ`, the integer quadratic forms `normRho c`: the relative norm to `ℚ(ρ)`;
* `Φ₁(a + bi) = (−1)^b ω₁(a + bi) (a − bi)`, with `ω₁` the character of `(ℤ[i]/3)ˣ ≅ ℤ/8`
  sending `1 + i` to `e^{2πi/8}` (`logF9` is the discrete logarithm);
* `Φ₂(c' + d'ρ) = ω₂(c' + d'ρ) (c' + d'ρ)²`, with `ω₂` the character of `(ℤ[ρ]/2)ˣ ≅ ℤ/3`
  sending `ρ` to `ρ` (`logF4`);
* `ψ(π) = Φ₁(N₁π) Φ₂(N₂π)` when the absolute norm `N(π) = a² + b²` is prime to `6`, and `0`
  otherwise (`psiC`).

`ψ` is a function of the ideal `(π)`, and every ideal of `𝓞 K` is principal; `psi 𝔞` is `ψ` of a
generator. It is a Hecke character of `K` of infinity type `σ₁²σ₇³σ₁₁` and conductor dividing
`12`, with `|ψ(𝔞)| ≤ N𝔞^{3/2}`. The statements say:

1. `psi_mul`, `psi_top`: `ψ` is completely multiplicative on ideals;
2. `summable_psi`: `Σ_𝔞 ψ(𝔞) N𝔞^{−t}` over the nonzero ideals converges absolutely for `Re t > 5/2`;
3. `functional_equation`: there is an entire function `Λ`, not identically zero, equal to
   `2 · 144^{t−1} π^{1−t} (4π)^{−t} Γ(t − 1) Γ(t) Σ_𝔞 ψ(𝔞) N𝔞^{−t}` for `Re t > 7/2`, with
   `Λ(4 − t) = −Λ(t)` for every `t`; in particular `Λ(2) = 0`.

So the completed L-function of `ψ` continues to the whole plane, satisfies Hecke's functional
equation with root number `−1`, and vanishes at the centre `t = 2`. Only Mathlib definitions are
used. This file states the results only; the proofs are in `Solution.lean`.
-/

@[expose] public section

open NumberField Complex
open scoped nonZeroDivisors

namespace HeckeZeta12

instance instNeZeroTwelve : NeZero ((12 : ℕ) : ℚ) := ⟨by norm_num⟩

instance instIsCyclotomicExtensionTwelve : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

/-- `ζ₁₂` as an element of the ring of integers of `ℚ(ζ₁₂)`. -/
noncomputable def zeta : 𝓞 (CyclotomicField 12 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 12 ℚ (CyclotomicField 12 ℚ)).toInteger

/-- `c₀ + c₁ζ + c₂ζ² + c₃ζ³`. -/
noncomputable def coordOf (c : Fin 4 → ℤ) : 𝓞 (CyclotomicField 12 ℚ) :=
  (c 0 : 𝓞 (CyclotomicField 12 ℚ)) + c 1 * zeta + c 2 * zeta ^ 2 + c 3 * zeta ^ 3

/-- The relative norm to `ℚ(i)`, `a + bi`, in coordinates. -/
def normI (c : Fin 4 → ℤ) : ℤ × ℤ :=
  (c 0 ^ 2 + c 0 * c 2 - c 1 ^ 2 - c 1 * c 3 + c 2 ^ 2 - c 3 ^ 2,
    c 0 * c 1 + 2 * c 0 * c 3 - c 1 * c 2 + c 2 * c 3)

/-- The relative norm to `ℚ(ρ)`, `c' + d'ρ`, in coordinates. -/
def normRho (c : Fin 4 → ℤ) : ℤ × ℤ :=
  (c 0 ^ 2 + 2 * c 1 * c 3 - c 2 ^ 2 + c 3 ^ 2 + (2 * c 0 * c 2 - c 1 ^ 2 - 2 * c 1 * c 3 + c 2 ^ 2),
    2 * c 0 * c 2 - c 1 ^ 2 - 2 * c 1 * c 3 + c 2 ^ 2)

/-- The absolute norm `a² + b²`. -/
def normC (c : Fin 4 → ℤ) : ℤ := (normI c).1 ^ 2 + (normI c).2 ^ 2

/-- `log₉`: the `k` with `a + bi ≡ (1 + i)^k mod 3`, indexed by `a + 3b` (value `0` at `0`). -/
def logF9 (x : ZMod 3 × ZMod 3) : ℕ := [0, 0, 4, 6, 1, 7, 2, 3, 5].getD (x.1.val + 3 * x.2.val) 0

/-- `log₄`: the `k` with `c + dρ ≡ ρ^k mod 2`, indexed by `c + 2d` (value `0` at `0`). -/
def logF4 (x : ZMod 2 × ZMod 2) : ℕ := [0, 0, 1, 2].getD (x.1.val + 2 * x.2.val) 0

/-- `Φ₁(a + bi) = (−1)^b ω₁(a + bi) (a − bi)`, with `w = e^{2πi/24}`, `i = w⁶`. -/
def Phi1 (w : ℂ) (α : ℤ × ℤ) : ℂ :=
  w ^ (12 * (α.2 : ZMod 2).val + 3 * logF9 ((α.1 : ZMod 3), (α.2 : ZMod 3))) * (α.1 - α.2 * w ^ 6)

/-- `Φ₂(c + dρ) = ω₂(c + dρ) (c + dρ)²`, with `ρ = w⁸`. -/
def Phi2 (w : ℂ) (β : ℤ × ℤ) : ℂ :=
  w ^ (8 * logF4 ((β.1 : ZMod 2), (β.2 : ZMod 2))) * (β.1 + β.2 * w ^ 8) ^ 2

/-- `ψ(c₀ + c₁ζ + c₂ζ² + c₃ζ³)`. -/
noncomputable def psiC (c : Fin 4 → ℤ) : ℂ :=
  if IsCoprime (normC c) 6 then
    Phi1 (cexp (2 * Real.pi * I / 24)) (normI c) * Phi2 (cexp (2 * Real.pi * I / 24)) (normRho c)
  else 0

open Classical in
/-- `ψ` on the ideals of `𝓞 K`: its value at a generator. -/
noncomputable def psi (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : ℂ :=
  if h : ∃ c : Fin 4 → ℤ, 𝔞 = Ideal.span {coordOf c} then psiC (Classical.choose h) else 0

theorem psi_mul (𝔞 𝔟 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : psi (𝔞 * 𝔟) = psi 𝔞 * psi 𝔟 := by
  sorry

theorem psi_top : psi ⊤ = 1 := by
  sorry

theorem summable_psi {t : ℂ} (ht : 5 / 2 < t.re) :
    Summable fun 𝔞 : (Ideal (𝓞 (CyclotomicField 12 ℚ)))⁰ ↦
      psi 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : ℂ) ^ t := by
  sorry

theorem functional_equation :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∃ t, Λ t ≠ 0) ∧
      (∀ t : ℂ, 7 / 2 < t.re → Λ t = 2 * (144 : ℂ) ^ (t - 1) * (Real.pi : ℂ) ^ (1 - t) *
        ((4 * Real.pi : ℝ) : ℂ) ^ (-t) * Gamma (t - 1) * Gamma t *
          ∑' 𝔞 : (Ideal (𝓞 (CyclotomicField 12 ℚ)))⁰,
            psi 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 (CyclotomicField 12 ℚ))) : ℂ) ^ t) ∧
      (∀ t, Λ (4 - t) = -Λ t) ∧ Λ 2 = 0 := by
  sorry

end HeckeZeta12
