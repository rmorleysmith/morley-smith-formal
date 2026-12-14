module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# Challenge: Birch–Stephens Functional Equation, Analytic Rank Parity, and Congruent Numbers

For `n : ℕ`, `n` is a **congruent number** (`IsCongruentNumber n`) if `n = a b / 2` is the area of a
right triangle with rational sides `a, b, c ∈ ℚ` satisfying `a² + b² = c²`. Associated to `n` is
the rational elliptic curve

  `E_n : y² = x³ − n² x`   (`congruentCurve n : WeierstrassCurve ℚ`),

with Hasse–Weil `L`-series `(congruentCurve n).LSeries` (`Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`).

For squarefree `n ≥ 1`, let

* `congruentConductor n = 32 n²` if `n` is odd, and `16 n²` if `n` is even;
* `birchStephensSign n = −1` if `n ≡ 5, 6, 7 (mod 8)`, and `+1` if `n ≡ 1, 2, 3 (mod 8)`.

Write `IsEntireContinuation W F` when `F : ℂ → ℂ` is entire and agrees with `W.LSeries` on
`Re s > 2`, and `BSDRankClause W` for the rank clause of the Birch and Swinnerton-Dyer conjecture
(`W.LSeries` extends to an entire function `F`, and every entire continuation vanishes at `s = 1`
to order `Module.finrank ℤ W.toAffine.Point`).

The seven statements establish:

1. **Explicit level-32 and level-64 Dedekind eta cusp forms (`eta32_eta64_cuspforms_fricke_and_central_values`)**:
   there exist cusp forms `f₃₂` on `Γ₀(32)` and `f₆₄` on `Γ₀(64)` of weight `2` given explicitly by
   `f₃₂(z) = η(4z)² η(8z)²` and
   `f₆₄(z) = η(8z)⁸ / (η(4z)² η(16z)²) = e^{-πi/4} f₃₂(z + 1/8)` whose Mathlib `ModularForm.L`
   functions are entire continuations of `(congruentCurve 1).LSeries` and
   `(congruentCurve 2).LSeries`, satisfy the functional equations
   `Λ(f₃₂, 2 − s) = 32^{s−1} Λ(f₃₂, s)` and `Λ(f₆₄, 2 − s) = 64^{s−1} Λ(f₆₄, s)`, have strictly
   positive real central values `L(f₃₂, 1) > 0` and `L(f₆₄, 1) > 0`, and have real completed values
   on the critical line `Re s = 1`.
2. **All-squarefree Birch–Stephens (1966) functional equation (`birch_stephens_functional_equation`)**:
   for **every** squarefree `n ≥ 1` (all six squarefree residue classes modulo `8`),
   `(congruentCurve n).LSeries` admits an entire continuation `F` (with `analyticOrderAt F 1 ≠ ⊤`)
   and an entire completion `Λ` satisfying
   `Λ(s) = (congruentConductor n)^{s/2} (2π)^{-s} Γ(s) F(s)` away from non-positive integers,
   `Λ(2 − s) = birchStephensSign n · Λ(s)`, `Λ(s̄) = conj (Λ s)` for all `s ∈ ℂ`, and critical-line
   reality (`Im Λ(1 + it) = 0` for `n ≡ 1, 2, 3 mod 8`) or pure imaginarity
   (`Re Λ(1 + it) = 0` for `n ≡ 5, 6, 7 mod 8`).
3. **Unconditional analytic rank parity and central vanishing (`birch_stephens_analytic_rank_parity_and_central_vanishing`)**:
   for every squarefree `n` and every entire continuation `F` of `(congruentCurve n).LSeries`,
   `analyticOrderAt F 1 ≠ ⊤` and `(-1)^(analyticOrderNatAt F 1) = birchStephensSign n`; in
   particular, `Odd (analyticOrderNatAt F 1)` and `F(1) = 0` whenever `n ≡ 5, 6, 7 (mod 8)`, while
   `Even (analyticOrderNatAt F 1)` whenever `n ≡ 1, 2, 3 (mod 8)`.
4. **Unconditional classification for `n ∈ {1, 2, 3, 5, 6, 7}` and rank-0 BSD for `E₁, E₂, E₃` (`small_congruent_numbers_and_unconditional_bsd_rank_zero`)**:
   `1, 2, 3` are non-congruent with Mordell–Weil rank `0` and satisfy `BSDRankClause` unconditionally
   (with strictly positive real `F(1)` for `E₁, E₂` and `F(1) ≠ 0` for `E₃`), while `5, 6, 7` are
   congruent with positive Mordell–Weil rank, odd analytic rank, and `F(1) = 0`.
5. **Birch–Stephens congruence and parity under the BSD rank clause (`birch_stephens_congruent_and_parity_of_bsd`)**:
   for every squarefree `n` satisfying `BSDRankClause (congruentCurve n)`, if `n ≡ 5, 6, 7 (mod 8)`
   then `E_n(ℚ)` has odd Mordell–Weil rank and `IsCongruentNumber n`, while if `n ≡ 1, 2, 3 (mod 8)`
   then `E_n(ℚ)` has even Mordell–Weil rank.
6. **Central vanishing against Tunnell's ternary quadratic forms for `n ≡ 3, 5, 6, 7 (mod 8)` (`tunnell_central_vanishing_mod8_3_5_6_7`)**:
   `F(1) = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}` for squarefree `n ≡ 3 (mod 8)`;
   for squarefree `n ≡ 5, 7 (mod 8)` both counts are `0` and `F(1) = 0`; for squarefree
   `2 m ≡ 6 (mod 8)` both counts `#{x² + 4y² + 8z² = m}` and `#{x² + 4y² + 32z² = m}` are `0` and
   `F(1) = 0`. The classes `5, 6, 7` are thus the degenerate cases of Tunnell's identity.
7. **Tunnell's (1983) congruent-number criterion for `n ≡ 3, 5, 6, 7 (mod 8)` from the BSD rank clause (`tunnell_congruent_number_mod8_3_5_6_7_of_bsd`)**:
   for squarefree `n ≡ 3, 5, 7 (mod 8)` and squarefree `2 m ≡ 6 (mod 8)`, `BSDRankClause` alone
   implies the corresponding Tunnell ternary quadratic-form equivalence for `IsCongruentNumber`.
   The classes `n ≡ 1, 2 (mod 8)` are not treated.

The statements use Mathlib definitions only. This file states the results only; the proofs are in
`Solution.lean` and use the Tau Ceti library (in particular the Mordell–Weil theorem, through which
`Module.finrank ℤ W.toAffine.Point` is the Mordell–Weil rank).
-/

@[expose] public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace BirchStephensCongruent

/-- A natural number `n` is a congruent number if `n = a b / 2` is the area of a right triangle
with rational sides `a, b, c : ℚ` satisfying `a² + b² = c²`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- The congruent-number elliptic curve `E_n : y² = x³ − n² x` over `ℚ`. -/
noncomputable def congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  (⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- `F : ℂ → ℂ` is an entire analytic continuation of the Hasse–Weil `L`-series `W.LSeries` of
`W / ℚ` if `F` is differentiable on all of `ℂ` and agrees with `W.LSeries` for `Re s > 2`. -/
def IsEntireContinuation (W : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 2 < s.re → F s = W.LSeries s

/-- The rank clause of the Birch and Swinnerton-Dyer conjecture for `W / ℚ`: `W.LSeries` admits an
entire continuation to `ℂ`, and every entire continuation `F` has `ord_{s=1} F = rank W(ℚ)`. -/
def BSDRankClause (W : WeierstrassCurve ℚ) : Prop :=
  (∃ F : ℂ → ℂ, IsEntireContinuation W F) ∧
    ∀ F : ℂ → ℂ, IsEntireContinuation W F →
      analyticOrderAt F 1 = Module.finrank ℤ W.toAffine.Point

/-- Conductor factor appearing in the functional equation of `E_n : y² = x³ − n² x` for squarefree
`n ≥ 1`: `32 n²` for odd `n`, `16 n²` for even `n`. This is the classical conductor of `E_n`; the
results here use it only as the level in the functional equation and do not compare it with a
conductor defined from the reduction of `E_n`. -/
def congruentConductor (n : ℕ) : ℕ :=
  if n % 2 = 1 then 32 * n ^ 2 else 16 * n ^ 2

/-- Functional-equation sign factor for `E_n` (squarefree `n ≥ 1`), equal to the Birch–Stephens
(1966) global root number: `−1` when `n ≡ 5, 6, 7 (mod 8)` and `+1` when `n ≡ 1, 2, 3 (mod 8)`. -/
def birchStephensSign (n : ℕ) : ℂ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

/-- Number of integer solutions to `x² + 2 y² + c z² = n`. -/
noncomputable def oddTernaryCount (c n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (n : ℤ)}.ncard

/-- Number of integer solutions to `x² + 4 y² + c z² = m`. -/
noncomputable def evenTernaryCount (c m : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = (m : ℤ)}.ncard

/-- **1. Explicit level-32 and level-64 Dedekind eta cusp forms for `E₁` and `E₂`**:
`f₃₂(z) = η(4z)² η(8z)²` on `Γ₀(32)` and
`f₆₄(z) = η(8z)⁸ / (η(4z)² η(16z)²) = e^{-πi/4} f₃₂(z + 1/8)` on `Γ₀(64)`, with their functional
equations, Mathlib `ModularForm.L` functions continuing `(congruentCurve 1).LSeries` and
`(congruentCurve 2).LSeries`, strictly positive real central values `L(f₃₂, 1) > 0` and
`L(f₆₄, 1) > 0`, and real completed values on the critical line `Re s = 1`. -/
theorem eta32_eta64_cuspforms_fricke_and_central_values (hk : (0 : ℤ) < 2) :
    (∃ f₃₂ : CuspForm ((Gamma0 32).map (mapGL ℝ)) 2,
      (∀ z : ℍ, f₃₂ z = ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (8 * (z : ℂ)) ^ 2) ∧
      (∀ s : ℂ, ModularForm.Λ hk f₃₂ (2 - s) = (32 : ℂ) ^ (s - 1) * ModularForm.Λ hk f₃₂ s) ∧
      IsEntireContinuation (congruentCurve 1) (ModularForm.L hk f₃₂) ∧
      (∃ r : ℝ, 0 < r ∧ ModularForm.L hk f₃₂ 1 = r) ∧
      (∀ t : ℝ, ((32 : ℂ) ^ ((1 + t * Complex.I) / 2) *
        ModularForm.Λ hk f₃₂ (1 + t * Complex.I)).im = 0)) ∧
    (∃ f₆₄ : CuspForm ((Gamma0 64).map (mapGL ℝ)) 2,
      (∀ z : ℍ, f₆₄ z = ModularForm.eta (8 * (z : ℂ)) ^ 8 /
        (ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (16 * (z : ℂ)) ^ 2)) ∧
      (∀ z : ℍ, f₆₄ z = Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) *
        (ModularForm.eta (4 * ((z : ℂ) + (1 / 8 : ℝ))) ^ 2 *
          ModularForm.eta (8 * ((z : ℂ) + (1 / 8 : ℝ))) ^ 2)) ∧
      (∀ s : ℂ, ModularForm.Λ hk f₆₄ (2 - s) = (64 : ℂ) ^ (s - 1) * ModularForm.Λ hk f₆₄ s) ∧
      IsEntireContinuation (congruentCurve 2) (ModularForm.L hk f₆₄) ∧
      (∃ r : ℝ, 0 < r ∧ ModularForm.L hk f₆₄ 1 = r) ∧
      (∀ t : ℝ, ((64 : ℂ) ^ ((1 + t * Complex.I) / 2) *
        ModularForm.Λ hk f₆₄ (1 + t * Complex.I)).im = 0)) := by
  sorry

/-- **2. All-squarefree Birch–Stephens (1966) functional equation**:
for **every** squarefree `n ≥ 1`, `(congruentCurve n).LSeries` extends to an entire function `F`
(with `analyticOrderAt F 1 ≠ ⊤`) whose completion `Λ(s) = N^{s/2} (2π)^{-s} Γ(s) F(s)` at
`N = congruentConductor n` is entire, satisfies `Λ(2 − s) = birchStephensSign n · Λ(s)` and
`Λ(s̄) = conj (Λ s)` for all `s ∈ ℂ`, and is real on `Re s = 1` when `n ≡ 1, 2, 3 (mod 8)` and
purely imaginary on `Re s = 1` when `n ≡ 5, 6, 7 (mod 8)`. -/
theorem birch_stephens_functional_equation {n : ℕ} (hsq : Squarefree n) :
    ∃ F Λ : ℂ → ℂ,
      IsEntireContinuation (congruentCurve n) F ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, (∀ k : ℕ, s ≠ -(k : ℂ)) →
        Λ s = (congruentConductor n : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
          Complex.Gamma s * F s) ∧
      (∀ s : ℂ, Λ (2 - s) = birchStephensSign n * Λ s) ∧
      (∀ s : ℂ, Λ (starRingEnd ℂ s) = starRingEnd ℂ (Λ s)) ∧
      analyticOrderAt F 1 ≠ ⊤ ∧
      (∀ t : ℝ, (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) → (Λ (1 + t * Complex.I)).im = 0) ∧
      (∀ t : ℝ, (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → (Λ (1 + t * Complex.I)).re = 0) := by
  sorry

/-- **3. Unconditional analytic rank parity and central vanishing**:
for every squarefree `n` and every entire continuation `F` of `(congruentCurve n).LSeries`,
`analyticOrderAt F 1 ≠ ⊤` and `(-1)^(analyticOrderNatAt F 1) = birchStephensSign n`; in particular
`Odd (analyticOrderNatAt F 1) ∧ F 1 = 0` for `n ≡ 5, 6, 7 (mod 8)`, and
`Even (analyticOrderNatAt F 1)` for `n ≡ 1, 2, 3 (mod 8)`. -/
theorem birch_stephens_analytic_rank_parity_and_central_vanishing {n : ℕ} (hsq : Squarefree n)
    {F : ℂ → ℂ} (hF : IsEntireContinuation (congruentCurve n) F) :
    analyticOrderAt F 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ analyticOrderNatAt F 1 = birchStephensSign n ∧
      ((n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) ∧
      ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) → Even (analyticOrderNatAt F 1)) := by
  sorry

/-- **4. Unconditional classification for `n ∈ {1, 2, 3, 5, 6, 7}` and rank-0 BSD for `E₁, E₂, E₃`**:
* `1, 2, 3` are non-congruent, `E₁(ℚ), E₂(ℚ), E₃(ℚ)` have Mordell–Weil rank `0`, and
  `BSDRankClause` holds unconditionally for `E₁, E₂, E₃` (with `F(1) ∈ ℝ_{>0}` for `E₁, E₂` and
  `F(1) ≠ 0` for `E₃`);
* `5, 6, 7` are congruent, `E₅(ℚ), E₆(ℚ), E₇(ℚ)` have positive Mordell–Weil rank, and every entire
  continuation `F` of `E₅, E₆, E₇` satisfies `Odd (analyticOrderNatAt F 1) ∧ F 1 = 0`. -/
theorem small_congruent_numbers_and_unconditional_bsd_rank_zero :
    (¬ IsCongruentNumber 1 ∧ Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 1) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F → ∃ r : ℝ, 0 < r ∧ F 1 = r) ∧
    (¬ IsCongruentNumber 2 ∧ Module.finrank ℤ (congruentCurve 2).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 2) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 2) F → ∃ r : ℝ, 0 < r ∧ F 1 = r) ∧
    (¬ IsCongruentNumber 3 ∧ Module.finrank ℤ (congruentCurve 3).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 3) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 3) F → F 1 ≠ 0) ∧
    (IsCongruentNumber 5 ∧ Module.finrank ℤ (congruentCurve 5).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 5) F →
        Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) ∧
    (IsCongruentNumber 6 ∧ Module.finrank ℤ (congruentCurve 6).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 6) F →
        Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) ∧
    (IsCongruentNumber 7 ∧ Module.finrank ℤ (congruentCurve 7).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 7) F →
        Odd (analyticOrderNatAt F 1) ∧ F 1 = 0) := by
  sorry

/-- **5. Birch–Stephens congruence and parity from the BSD rank clause**:
for every squarefree `n` satisfying `BSDRankClause (congruentCurve n)`,
* if `n ≡ 5, 6, 7 (mod 8)`, then `E_n(ℚ)` has odd Mordell–Weil rank and `IsCongruentNumber n`;
* if `n ≡ 1, 2, 3 (mod 8)`, then `E_n(ℚ)` has even Mordell–Weil rank. -/
theorem birch_stephens_congruent_and_parity_of_bsd {n : ℕ} (hsq : Squarefree n)
    (hBSD : BSDRankClause (congruentCurve n)) :
    ((n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) →
      Odd (Module.finrank ℤ (congruentCurve n).toAffine.Point) ∧ IsCongruentNumber n) ∧
    ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) →
      Even (Module.finrank ℤ (congruentCurve n).toAffine.Point)) := by
  sorry

/-- **6. Central vanishing against Tunnell's ternary counts (`n ≡ 3, 5, 6, 7 mod 8`)**:
* for every squarefree `n ≡ 3 (mod 8)` and entire continuation `F` of `E_n`,
  `F(1) = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`; this is the class in which the
  criterion has arithmetic content, since both counts are in general non-zero;
* for every squarefree `n ≡ 5, 7 (mod 8)`, neither `x² + 2y² + 8z²` nor `x² + 2y² + 32z²`
  represents `n` (a congruence modulo `8`), and every entire continuation `F` of `E_n` has
  `F(1) = 0` (root number `−1`); Tunnell's identity then reads `0 = 2 · 0`;
* for every squarefree `2 m ≡ 6 (mod 8)`, neither `x² + 4y² + 8z²` nor `x² + 4y² + 32z²`
  represents `m` (a congruence modulo `4`), and every entire continuation `F` of `E_{2m}` has
  `F(1) = 0`.

In particular `F(1) = 0 ↔ (first count) = 2 · (second count)` holds in all four classes. -/
theorem tunnell_central_vanishing_mod8_3_5_6_7 :
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve n) F →
        (F 1 = 0 ↔ oddTernaryCount 8 n = 2 * oddTernaryCount 32 n)) ∧
    (∀ {n : ℕ}, Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
      oddTernaryCount 8 n = 0 ∧ oddTernaryCount 32 n = 0 ∧
        ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve n) F → F 1 = 0) ∧
    (∀ {m : ℕ}, Squarefree (2 * m) → (2 * m) % 8 = 6 →
      evenTernaryCount 8 m = 0 ∧ evenTernaryCount 32 m = 0 ∧
        ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve (2 * m)) F → F 1 = 0) := by
  sorry

/-- **7. Tunnell's (1983) congruent-number criterion for `n ≡ 3, 5, 6, 7 (mod 8)` from the BSD rank
clause alone** (by statement 6, in the classes `5, 6, 7` both counts vanish, so there the criterion
says that `n` is congruent, which is statement 5):
* for every squarefree `n ≡ 3, 5, 7 (mod 8)`,
  `BSDRankClause (congruentCurve n) → (IsCongruentNumber n ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n})`;
* for every squarefree `2 m ≡ 6 (mod 8)`,
  `BSDRankClause (congruentCurve (2 * m)) → (IsCongruentNumber (2 * m) ↔ #{x² + 4y² + 8z² = m} = 2 · #{x² + 4y² + 32z² = m})`. -/
theorem tunnell_congruent_number_mod8_3_5_6_7_of_bsd :
    (∀ {n : ℕ}, Squarefree n → (n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) →
      BSDRankClause (congruentCurve n) →
        (IsCongruentNumber n ↔ oddTernaryCount 8 n = 2 * oddTernaryCount 32 n)) ∧
    (∀ {m : ℕ}, Squarefree (2 * m) → (2 * m) % 8 = 6 →
      BSDRankClause (congruentCurve (2 * m)) →
        (IsCongruentNumber (2 * m) ↔ evenTernaryCount 8 m = 2 * evenTernaryCount 32 m)) := by
  sorry

end BirchStephensCongruent
