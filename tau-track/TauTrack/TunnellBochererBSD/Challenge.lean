module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Challenge: Tunnell's Congruent-Number Criterion (`n ≡ 3 mod 8`) and Explicit Quaternary Theta and Gram-Count Identities at Levels 32 and 37

For `n : ℕ`, `n` is a **congruent number** (`IsCongruentNumber n`) if `n = a b / 2` is the area of a
right triangle with rational sides `a, b, c ∈ ℚ` satisfying `a² + b² = c²`. Associated to `n` is
the rational elliptic curve

  `E_n : y² = x³ − n² x`   (`congruentCurve n : WeierstrassCurve ℚ`),

with Hasse–Weil `L`-series `(congruentCurve n).LSeries` (`Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`).

Write `IsEntireContinuation W F` when `F : ℂ → ℂ` is entire and agrees with `W.LSeries` on
`Re s > 2`, and `BSDRankClause W` for the rank clause of the Birch and Swinnerton-Dyer conjecture
(`W.LSeries` extends to an entire function `F`, and every entire continuation vanishes at `s = 1`
to order `Module.finrank ℤ W.toAffine.Point`).

On the quaternary lattice and theta-series side (motivated by Yoshida's 1980 construction and
Böcherer's 1986 conjecture as mathematical background; the declarations below state identities for
the explicit theta combination and Gram counts directly, without asserting Siegel modular
transformation laws or automorphic lift identifications):

* At level `32`, `gram32R1`, `gram32R2`, `gram32I12` are the `4 × 4` integer Gram matrices (with
  respect to `2 · nrd`) of the two Pizer orders `R₁, R₂` of reduced discriminant `32` (index `16`
  in the Hurwitz maximal order `𝒪_H`) in `B_{2,∞} = (−1, −1 / ℚ)` and their connecting ideal `I₁₂`.
  Their explicit all-genera quaternary theta combination

    `yoshida32(Z) = (1/6) (Θ_{R₁}^{(g)}(Z) − 3 Θ_{R₂}^{(g)}(Z) + 2 Θ_{I₁₂}^{(g)}(Z))`

  has explicit genus-2 Gram-count coefficients `yoshidaCoeff32(T)` at `2 × 2` integer matrices `T`.
* At level `37`, `gram37C` and `gram37D` are explicit `4 × 4` integer Gram matrices (arising in the
  background from `2 · nrd` on the maximal order `R₂` and connecting ideal `I₂₃` in
  `B_{37,∞} = (−2, −37 / ℚ)`), and `yoshidaCoeff37a(T) = (r_C^{(2)}(T) − r_D^{(2)}(T)) / 2` is
  their explicit genus-2 Gram-count difference.

The nine statements establish:

1. **Torsion and Mordell–Weil rank equivalence (`torsion_and_congruentNumber_iff_finrank`)**:
   for every `n ≥ 1`, every torsion point `P` on `E_n(ℚ)` satisfies `2 • P = 0`, and `n` is a
   congruent number iff `E_n(ℚ)` has positive Mordell–Weil rank.
2. **Fermat's descent and the unconditional BSD rank clause for `E₁ : y² = x³ − x`
   (`fermat_and_bsd_rank_clause_congruentCurve_one`)**:
   no integers `u, v, w > 0` satisfy `u⁴ − v⁴ = w²`; `1` is not a congruent number;
   `finrank ℤ E₁(ℚ) = 0`; `BSDRankClause E₁` holds unconditionally; and `F(1) ≠ 0` for every entire
   continuation `F`.
3. **Entire analytic continuation and central non-vanishing at `n = 3, 11, 19`
   (`exists_entire_continuation_congruentCurve`)**:
   for every squarefree `n ≡ 3 (mod 8)`, `(congruentCurve n).LSeries` admits an entire analytic
   continuation to `ℂ`, and for `n ∈ {3, 11, 19}` every entire continuation satisfies `F(1) ≠ 0`
   (modular-form identification is used internally as a proof ingredient, and exact algebraic ranks
   of `E₃, E₁₁, E₁₉` are not stated here).
4. **Unconditional central `L`-value ratio (`tunnell_waldspurger_central_L_ratio`)**:
   for every squarefree `n ≡ 3 (mod 8)` and entire continuations `F_n` of `E_n` and `F_3` of `E_3`,

     `(√n · F_n(1)) / (√3 · F_3(1)) = (2 · #{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n})² / 16`.

5. **Unconditional central vanishing criterion (`L_congruentCurve_one_eq_zero_iff_ternary`)**:
   for every squarefree `n ≡ 3 (mod 8)` and entire continuation `F` of `E_n`,
   `F(1) = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`.
6. **Tunnell's 1983 congruent-number theorem for `n ≡ 3 (mod 8)` from the BSD rank clause alone
   (`tunnell_congruent_number_iff`)**:
   for every squarefree `n ≡ 3 (mod 8)` satisfying `BSDRankClause (congruentCurve n)` (no
   finiteness of `Ш` or leading-term formula required), `n` is a congruent number iff
   `#{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`.
7. **Congruence, positive Mordell–Weil rank, and central vanishing for `E_{219}`
   (`congruent_number_219_central_zero`)**:
   `219` is a congruent number, `E_{219}(ℚ)` has positive Mordell–Weil rank, and every entire
   continuation `F` of `E_{219}` satisfies `F(1) = 0` unconditionally (exact rank `2`, minimality
   among congruent numbers `n ≡ 3 mod 8`, and root number `+1` are cited background not established
   by this statement).
8. **All-genera vanishing, boundary pinch limit, genus-2 non-vanishing, and level-32 central-value
   ratio for the explicit theta combination `yoshida32` and Gram count `yoshidaCoeff32`
   (`yoshida_genus_two_birth_and_bocherer_32`)**:
   `yoshida32` vanishes identically in genus `0` and genus `1`, satisfies the boundary pinch limit
   `yoshida32(diag(Z, i t)) → yoshida32(Z)` as `t → +∞` in every degree (hence vanishes in the
   genus-2 pinch limit), is non-zero on `ℍ₂`, and for every squarefree `n ≡ 3 (mod 8)` its
   principal genus-2 Gram count satisfies
   `(√n · F_n(1)) / (√3 · F_3(1)) = yoshidaCoeff32(principalMatRed(−n))² / 4` and
   `F_n(1) = 0 ↔ yoshidaCoeff32(principalMatRed(−n)) = 0`.
9. **Universal all-`D` weighted cancellation, singleton reduced-set principal vanishing, nine
   Heegner cases, and character-weighted evaluations for the explicit Gram-count difference
   `yoshidaCoeff37a` (`orbital_bocherer_dichotomy_37a`)**:
   for **every** `D < 0`, the automorphism-weighted sum of `yoshidaCoeff37a` over the set
   `{T | IsGaussReducedEvenMat2 D T}` of all Gauss-reduced positive-definite even `2 × 2` matrices
   of discriminant `D` (counting imprimitive as well as primitive forms) vanishes; consequently
   `yoshidaCoeff37a(principalMatRed D) = 0` whenever `D < 0`, `4 ∣ D² − D`, and this full reduced
   set is a **singleton** (`ncard = 1`); separately, `yoshidaCoeff37a(principalMatRed D) = 0` is
   proved for each of the nine Heegner discriminants `{-3, -4, -7, -8, -11, -19, -43, -67, -163}`;
   and at `D = -15` and `D = -23` the explicit character-weighted sums evaluate to `2` and `3/2`.

Only Mathlib definitions are used. This file states the results only; the proofs are in
`Solution.lean`.
-/

@[expose] public section

namespace TunnellBochererBSD

open scoped Matrix MatrixGroups BigOperators Classical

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

/-- `4 × 4` Gram matrix of `2 · nrd` on the first Pizer order `R₁ ⊂ B_{2,∞}` of reduced
discriminant `32` (index `16` in the Hurwitz maximal order `𝒪_H`). -/
def gram32R1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 1, 1; -1, 2, -1, -1; 1, -1, 22, -10; 1, -1, -10, 22]

/-- `4 × 4` Gram matrix of `2 · nrd` on the second Pizer order `R₂ ⊂ B_{2,∞}` of reduced
discriminant `32` (index `16` in the Hurwitz maximal order `𝒪_H`). -/
def gram32R2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, -1, 0; -1, 6, 1, 1; -1, 1, 18, 3; 0, 1, 3, 6]

/-- `4 × 4` Gram matrix of `2 · nrd` on the connecting ideal lattice `I₁₂ ⊂ B_{2,∞}` between the
Pizer orders `R₁` and `R₂` of reduced discriminant `32`. -/
def gram32I12 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6, 3, 0, -2; 3, 6, -2, 0; 0, -2, 8, -4; -2, 0, -4, 8]

/-- Explicit `4 × 4` positive-definite even integer Gram matrix (in the background, `2 · nrd` on a
maximal order `R₂ ⊂ B_{37,∞}`). -/
def gram37C : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 1, 0, 1; 1, 8, 1, 4; 0, 1, 10, -2; 1, 4, -2, 12]

/-- Explicit `4 × 4` positive-definite even integer Gram matrix (in the background, `2 · nrd` on a
connecting ideal lattice `I₂₃ ⊂ B_{37,∞}`). -/
def gram37D : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, -1, -1, 0; -1, 4, 2, 1; -1, 2, 6, -2; 0, 1, -2, 20]

/-- Genus-2 integer Gram representation number `r_G^{(2)}(T) = #{X ∈ (ℤ⁴)² : X_iᵀ G X_j = T_{ij}}`. -/
noncomputable def quatRep2 (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  {X : Fin 2 → (Fin 4 → ℤ) | ∀ i j : Fin 2, dotProduct (X i) (G.mulVec (X j)) = T i j}.ncard

/-- Degree-`n` Siegel theta series of a `4 × 4` integer Gram matrix `G`:
`Θ_G^{(n)}(Z) = ∑_{X ∈ (ℤ⁴)ⁿ} exp(π i · tr(G(X) Z))`. -/
noncomputable def quatSiegelTheta {n : Type*} [Fintype n]
    (G : Matrix (Fin 4) (Fin 4) ℤ) (Z : Matrix n n ℂ) : ℂ :=
  ∑' X : n → (Fin 4 → ℤ),
    Complex.exp (Real.pi * Complex.I *
      ∑ i : n, ∑ j : n, ((dotProduct (X i) (G.mulVec (X j)) : ℤ) : ℂ) * Z j i)

/-- The Gauss-reduced principal even `2 × 2` matrix `!![2, b; b, (|D| + b²)/2]` (`b = |D| mod 2`)
of discriminant `D < 0`. -/
def principalMatRed (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let b := D.natAbs % 2
  !![2, (b : ℤ); (b : ℤ), ((D.natAbs : ℤ) + (b : ℤ) ^ 2) / 2]

/-- Explicit genus-2 Gram-count combination built from `gram32R1`, `gram32R2`, `gram32I12`:
`(r_{R₁}^{(2)}(T) − 3 r_{R₂}^{(2)}(T) + 2 r_{I₁₂}^{(2)}(T)) / 6`. -/
noncomputable def yoshidaCoeff32 (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gram32R1 T : ℤ) - 3 * (quatRep2 gram32R2 T : ℤ) +
    2 * (quatRep2 gram32I12 T : ℤ) : ℤ) : ℚ) / 6

/-- Explicit all-genera quaternary theta combination built from `gram32R1`, `gram32R2`, `gram32I12`:
`(1/6) (Θ_{R₁} − 3 Θ_{R₂} + 2 Θ_{I₁₂})`. -/
noncomputable def yoshida32 {n : Type*} [Fintype n] (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 6) *
    (quatSiegelTheta gram32R1 Z -
      3 * quatSiegelTheta gram32R2 Z +
      2 * quatSiegelTheta gram32I12 Z)

/-- Explicit genus-2 Gram-count difference built from `gram37C` and `gram37D`:
`(r_C^{(2)}(T) − r_D^{(2)}(T)) / 2`. -/
noncomputable def yoshidaCoeff37a (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gram37C T : ℤ) - (quatRep2 gram37D T : ℤ) : ℤ) : ℚ) / 2

/-- Positive-definite even `2 × 2` integer matrix of discriminant `D = T_{01}² − T_{00} T_{11}`
(including both primitive and imprimitive forms). -/
def IsPosDefEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  T 0 1 = T 1 0 ∧ Even (T 0 0) ∧ Even (T 1 1) ∧ 0 < T 0 0 ∧ (T 0 1) ^ 2 - T 0 0 * T 1 1 = D

/-- Gauss-reduced positive-definite even `2 × 2` integer matrix of discriminant `D` (counting both
primitive and imprimitive forms). -/
def IsGaussReducedEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsPosDefEvenMat2 D T ∧ |2 * T 0 1| ≤ T 0 0 ∧ T 0 0 ≤ T 1 1 ∧
    ((2 * T 0 1 = -T 0 0 → False) ∧ (T 0 0 = T 1 1 → 0 ≤ T 0 1))

/-- Proper `SL(2, ℤ)`-automorphism group `{γ ∈ SL(2, ℤ) : γᵀ T γ = T}` of a `2 × 2` matrix `T`. -/
def autSL2 (T : Matrix (Fin 2) (Fin 2) ℤ) : Set SL(2, ℤ) :=
  {γ : SL(2, ℤ) | (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (γ : Matrix (Fin 2) (Fin 2) ℤ) = T}

/-- Cardinality `#autSL2(T)` of the proper `SL(2, ℤ)`-automorphism group of `T`. -/
noncomputable def autSL2Card (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Nat.card (autSL2 T)

/-- **1. Torsion and Mordell–Weil rank equivalence on `E_n : y² = x³ − n² x`**:
for every `n ≥ 1`, every torsion point `P` of `E_n(ℚ)` is `2`-torsion (`2 • P = 0`), and `n` is a
congruent number iff `E_n(ℚ)` has non-zero Mordell–Weil rank. -/
theorem torsion_and_congruentNumber_iff_finrank {n : ℕ} (hn : 0 < n) :
    (∀ P : (congruentCurve n).toAffine.Point, IsOfFinAddOrder P → 2 • P = 0) ∧
      (IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0) := by
  sorry

/-- **2. Fermat's fourth-power descent, `¬ IsCongruentNumber 1`, and the unconditional BSD rank
clause for `E₁ : y² = x³ − x`**: no positive integers satisfy `u⁴ − v⁴ = w²`, `1` is not a
congruent number, `E₁(ℚ)` has Mordell–Weil rank `0`, and `BSDRankClause (congruentCurve 1)` holds
unconditionally with `F(1) ≠ 0` for every entire continuation `F`. -/
theorem fermat_and_bsd_rank_clause_congruentCurve_one :
    (¬ ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u ^ 4 - v ^ 4 = w ^ 2) ∧
      ¬ IsCongruentNumber 1 ∧
      Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 1) ∧
      (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F → F 1 ≠ 0) := by
  sorry

/-- **3. Entire analytic continuation of `(congruentCurve n).LSeries` for squarefree `n ≡ 3 (mod 8)`**,
together with unconditional central non-vanishing `F(1) ≠ 0` at `n = 3, 11, 19`. -/
theorem exists_entire_continuation_congruentCurve :
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      ∃ F : ℂ → ℂ, IsEntireContinuation (congruentCurve n) F) ∧
    (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 3) F → F 1 ≠ 0) ∧
    (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 11) F → F 1 ≠ 0) ∧
    (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 19) F → F 1 ≠ 0) := by
  sorry

/-- **4. Unconditional Tunnell–Waldspurger central `L`-value ratio (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)` and entire continuations `F_n` of `E_n` and `F_3` of `E_3`,
`(√n · F_n(1)) / (√3 · F_3(1)) = (2 · #{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n})² / 16`. -/
theorem tunnell_waldspurger_central_L_ratio {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {Fn F3 : ℂ → ℂ} (hFn : IsEntireContinuation (congruentCurve n) Fn)
    (hF3 : IsEntireContinuation (congruentCurve 3) F3) :
    ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / ((Real.sqrt (3 : ℝ) : ℂ) * F3 1) =
      ((((2 * ({v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard : ℤ) -
        ({v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard : ℤ)) : ℤ) : ℂ) ^ 2) /
        16 := by
  sorry

/-- **5. Unconditional central `L`-value vanishing criterion (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)` and entire continuation `F` of `E_n`,
`F(1) = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`. -/
theorem L_congruentCurve_one_eq_zero_iff_ternary {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {F : ℂ → ℂ} (hF : IsEntireContinuation (congruentCurve n) F) :
    F 1 = 0 ↔
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
        2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard := by
  sorry

/-- **6. Tunnell's (1983) congruent-number criterion for `n ≡ 3 (mod 8)`** from the BSD rank
clause alone: for every squarefree `n ≡ 3 (mod 8)` satisfying `BSDRankClause (congruentCurve n)`,
`n` is a congruent number iff `#{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`. -/
theorem tunnell_congruent_number_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hBSD : BSDRankClause (congruentCurve n)) :
    IsCongruentNumber n ↔
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
        2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard := by
  sorry

/-- **7. Unconditional congruence, positive Mordell–Weil rank, and central vanishing for `E_{219}`**:
`219` is a congruent number, `E_{219}(ℚ)` has positive Mordell–Weil rank, and every entire
continuation `F` of `E_{219}` satisfies `F(1) = 0` unconditionally. -/
theorem congruent_number_219_central_zero :
    IsCongruentNumber 219 ∧
      Module.finrank ℤ (congruentCurve 219).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 219) F → F 1 = 0 := by
  sorry

/-- **8. Explicit all-genera quaternary theta combination `yoshida32` and level-`32` central-value
identity for `yoshidaCoeff32`**:
* `yoshida32` vanishes identically in genus `0` and on the genus-1 upper half-plane;
* for every finite index type `m` and `Z ∈ ℍ_m`, `yoshida32(diag(Z, i t)) → yoshida32(Z)` as
  `t → +∞` (so the genus-2 boundary pinch limit is `0`);
* `yoshida32` does not vanish identically on the genus-2 Siegel upper half-space `ℍ₂`;
* for every squarefree `n ≡ 3 (mod 8)` and entire continuations `F_n, F_3`,
  `(√n · F_n(1)) / (√3 · F_3(1)) = yoshidaCoeff32(principalMatRed(−n))² / 4` and
  `F_n(1) = 0 ↔ yoshidaCoeff32(principalMatRed(−n)) = 0`. -/
theorem yoshida_genus_two_birth_and_bocherer_32 :
    (∀ Z : Matrix (Fin 0) (Fin 0) ℂ, yoshida32 Z = 0) ∧
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ, 0 < (Z 0 0).im → yoshida32 Z = 0) ∧
    (∀ (m : Type) [Fintype m] [DecidableEq m] (Z : Matrix m m ℂ),
      Z.IsSymm → (Z.map Complex.im).PosDef →
      Filter.Tendsto
        (fun t : ℝ ↦
          yoshida32 (Matrix.fromBlocks Z 0 0 (Matrix.of fun _ _ : Fin 1 ↦ Complex.I * (t : ℂ))))
        Filter.atTop (nhds (yoshida32 Z))) ∧
    (∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z.IsSymm ∧ (Z.map Complex.im).PosDef ∧ yoshida32 Z ≠ 0) ∧
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      ∀ {Fn F3 : ℂ → ℂ},
        IsEntireContinuation (congruentCurve n) Fn →
        IsEntireContinuation (congruentCurve 3) F3 →
        ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / ((Real.sqrt (3 : ℝ) : ℂ) * F3 1) =
          (yoshidaCoeff32 (principalMatRed (-(n : ℤ))) : ℂ) ^ 2 / 4 ∧
        (Fn 1 = 0 ↔ yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0)) := by
  sorry

/-- **9. Universal all-`D` weighted cancellation, singleton reduced-set principal vanishing, nine
Heegner evaluations, and character-weighted evaluations for the explicit Gram-count difference
`yoshidaCoeff37a`**:
* for **every** negative integer `D < 0`, the automorphism-weighted sum of `yoshidaCoeff37a` over
  the set `{T | IsGaussReducedEvenMat2 D T}` of all Gauss-reduced positive-definite even `2 × 2`
  matrices of discriminant `D` (counting imprimitive as well as primitive forms) vanishes;
* whenever `D < 0`, `4 ∣ D² − D`, and this full reduced set `{T | IsGaussReducedEvenMat2 D T}` is
  a singleton (`ncard = 1`), `yoshidaCoeff37a(principalMatRed D) = 0`;
* separately, `yoshidaCoeff37a(principalMatRed D) = 0` for each of the nine Heegner discriminants
  `{-3, -4, -7, -8, -11, -19, -43, -67, -163}`;
* at `D = -15`, `{T | IsGaussReducedEvenMat2 (-15) T} = {!![2, 1; 1, 8], !![4, 1; 1, 4]}` and the
  `(+1, -1)`-weighted sum equals `2`;
* at `D = -23`, `{T | IsGaussReducedEvenMat2 (-23) T} = {!![2, 1; 1, 12], !![4, 1; 1, 6],
  !![4, -1; -1, 6]}` and the `(1, ω, ω²)`-weighted sum equals `3 / 2` for every `ω : ℂ` with
  `1 + ω + ω² = 0`. -/
theorem orbital_bocherer_dichotomy_37a :
    (∀ {D : ℤ}, D < 0 →
      (∑ᶠ T ∈ {T | IsGaussReducedEvenMat2 D T},
        yoshidaCoeff37a T / (autSL2Card T : ℚ)) = 0) ∧
    (∀ {D : ℤ}, D < 0 → 4 ∣ D ^ 2 - D →
      {T | IsGaussReducedEvenMat2 D T}.ncard = 1 →
      yoshidaCoeff37a (principalMatRed D) = 0) ∧
    (∀ D ∈ ({-3, -4, -7, -8, -11, -19, -43, -67, -163} : Set ℤ),
      yoshidaCoeff37a (principalMatRed D) = 0) ∧
    ({T | IsGaussReducedEvenMat2 (-15) T} = {!![2, 1; 1, 8], !![4, 1; 1, 4]} ∧
      yoshidaCoeff37a !![2, 1; 1, 8] / (autSL2Card !![2, 1; 1, 8] : ℚ) -
        yoshidaCoeff37a !![4, 1; 1, 4] / (autSL2Card !![4, 1; 1, 4] : ℚ) = 2) ∧
    ({T | IsGaussReducedEvenMat2 (-23) T} =
        {!![2, 1; 1, 12], !![4, 1; 1, 6], !![4, -1; -1, 6]} ∧
      ∀ {ω : ℂ}, 1 + ω + ω ^ 2 = 0 →
        (yoshidaCoeff37a !![2, 1; 1, 12] : ℂ) / (autSL2Card !![2, 1; 1, 12] : ℂ) +
          ω * ((yoshidaCoeff37a !![4, 1; 1, 6] : ℂ) / (autSL2Card !![4, 1; 1, 6] : ℂ)) +
          ω ^ 2 *
            ((yoshidaCoeff37a !![4, -1; -1, 6] : ℂ) /
              (autSL2Card !![4, -1; -1, 6] : ℂ)) =
            3 / 2) := by
  sorry

end TunnellBochererBSD
