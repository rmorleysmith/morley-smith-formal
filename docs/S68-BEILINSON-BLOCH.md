# S68: Beilinson–Bloch for `E_i^a × E_ρ^b`

1 December 2026. Option C of an unpublished working note, chosen by the author. Script:
`scripts/numerics/zeta12_beilinson_bloch.py` (with `zeta12_beilinson_bloch.gp`); the single-piece
central values are `scripts/numerics/zeta12_psi_central.py`.

**Conjecture (Beilinson–Bloch).** For a smooth projective `X/F` and `n = 2c − 1`,
`rank CH^c(X/F)_hom = ord_{s=c} L(H^n(X)/F, s)`. For `n = 1` this is BSD.

By `OddRows.lean`, odd cohomology of `E_i^a × E_ρ^b` over ℚ is a sum of three kinds of piece:

| piece | Galois representation | weight | appears when |
|---|---|---|---|
| single, `E_i` | `f_{ψ_i^j} ⊗ χ`, `χ ∈ {1, χ₋₃}` | `j + 1` | `j` odd |
| single, `E_ρ` | `f_{ψ_ρ^l} ⊗ χ`, `χ ∈ {1, χ₋₄}` | `l + 1` | `l` odd |
| mixed | `f_{ψ_i^j} ⊗ f_{ψ_ρ^l}` (Rankin–Selberg, degree 4) | `j + l + 1` | `j + l` odd, `j, l ≥ 1` |

The own-CM twist is absorbed (`f_{ψ_i^j} ⊗ χ₋₄ = f_{ψ_i^j}`), so a mixed piece is the same on all
four rows `1, χ₋₄, χ₋₃, χ₁₂`. In odd degree `j + l` is odd, so **exactly one of `j, l` is even**:
every mixed piece pairs a weight-even form with trivial character and a weight-odd form whose
character is the other curve's CM character.

The CM forms (exact `a_p` matching, script §1):

| `j` | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| `f_{ψ_i^j}`: level, character | 32, 1 | 16, `χ₋₄` | 32, 1 | 4, `χ₋₄` | 32, 1 | 16, `χ₋₄` |
| `f_{ψ_ρ^j}`: level, character | 27, 1 | 27, `χ₋₃` | 9, 1 | 27, `χ₋₃` | 27, 1 | 3, `χ₋₃` |

The levels are `|d_K|·N(𝔣_j)`. The conductor `𝔣_j` of `ψ^j` depends only on `j mod |μ_K|`, because
`ψ(α) = u·α` with `u` the unit making `uα ≡ 1` mod the conductor, and `u^j` only sees `j mod 4`
(resp. `mod 6`).

## 1. The period of the root numbers, explained

The observed law (an unpublished working note) has period 8 for `E_i` and 12 for `E_ρ`, that is,
`2·|μ_K|`. The reason:

**Lemma 1 (the unramified power).** `ψ_i⁴` is the character `(α) ↦ α⁴` of `ℚ(i)`, defined on every
ideal, so it is unramified at every finite place. Likewise `ψ_ρ⁶ = ((α) ↦ α⁶)` on `ℚ(√−3)`. The
reason is that the unit `u` dies in the fourth (sixth) power.

**Lemma 2 (Tate's rule for an unramified twist).** If `λ_v` is unramified, then
`ε_v(χ_v λ_v) = λ_v(ϖ_v)^{a(χ_v) + n(ψ_v)} ε_v(χ_v)`, where `a` is the conductor exponent and `n`
the exponent of the different. At the complex place, the character `z ↦ (z/|z|)^{−m}` has
`ε_∞ = i^{|m|}`.

Apply Lemma 2 to `λ = ψ⁴` (resp. `ψ⁶`), unitarised. The value at the uniformiser comes from the
principal idele: `λ_v(ϖ) = λ_∞(ϖ)^{−1}` when `λ` is unramified at every other finite place where
`ϖ` is not a unit.

- **`E_i`**, `ϖ = 1 + i`.
  - The local value is `λ_2(1 + i) = ((1+i)/√2)^{∓4} = −1`.
  - For odd `j`, `a_2 = 3` and `n = 2`, so the 2-adic factor is `(−1)^5 = −1`.
  - At infinity, `i^{j+4}/i^j = 1`.
  - **Hence `w(ψ_i^{j+4} ⊗ χ) = −w(ψ_i^j ⊗ χ)` for odd `j`, on every row.**
  - At 3 (the row `χ₋₃`), `λ_3(3) = 1`, since 3 is real and positive.
- **`E_ρ`**, `ϖ = √−3`.
  - The local value is `λ_3(√−3) = (√−3/√3)^{∓6} = −1`, and `n = 1`.
  - For odd `j`: if `3 ∤ j` then `a_3 = 2`, so the factor is `(−1)^3 = −1`. If `3 | j` then
    `a_3 = 1` (the character `u^{−j}` is trivial on `μ_3`), so the factor is `(−1)^2 = +1`.
  - At infinity, `i^{j+6}/i^j = −1`.
  - **Hence `w(ψ_ρ^{j+6} ⊗ χ) = +w(ψ_ρ^j ⊗ χ)` if `3 ∤ j`, and `−w` if `3 | j`.**

**The rows (coprime twists).**
- For characters `χ, μ` with coprime conductors:
  `W(χμ) = W(χ)·W(μ)·χ(𝔣_μ)·μ(𝔣_χ)` (unitarised values).
- `E_ρ`, `μ = χ₋₄ ∘ N`:
  - `𝔣_μ = (4)`, and `ψ_ρ^j((4)) = (+1)`.
  - `μ(𝔣_χ) = χ₋₄(3^{a_3}) = (−1)^{a_3}`, with `W(μ) = 1`.
  - So the rows `χ₋₄, χ₁₂` differ from `1, χ₋₃` **exactly when `3 | j`**.
- `E_i`, `μ = χ₋₃ ∘ N`:
  - `ψ_i^j((3)) = (−3)^j` gives the factor `−1`.
  - `χ₋₃(N(1+i)³) = χ₋₃(8) = −1`.
  - So **all rows agree**.

**Theorem (the law, for all odd `j`).** The recursions plus the exact base cases (`j = 1, 3` for
`E_i`; `j = 1, 3, 5` for `E_ρ`, from Atkin–Lehner eigenvalues) give:
- `E_i`: `w = +1` iff `j ≡ 1, 3 (mod 8)`, on all four rows.
- `E_ρ`, rows `1, χ₋₃`: `w = +1` iff `j ≡ 1, 3, 7 (mod 12)`.
- `E_ρ`, rows `χ₋₄, χ₁₂`: `w = +1` iff `j ≡ 1, 7, 9 (mod 12)`.

Checked exactly for all four rows to `j = 17` (`zeta12_psi_central.py`), and on row 1 for `j = 19, …, 29` (the same `central` routine restricted to `χ = 1`; 12 of 12 as predicted).

**General quadratic twists.** For a fundamental `D` coprime to 6,
`w(f ⊗ χ_D) = w(f)·χ_D(−N_f)`, since `f` has trivial character. So the sign of `ψ^j ⊗ χ_D` is the
law above times:
- `χ_D(−2)` for `E_i` (level 32);
- `χ_D(−3)` for `E_ρ` with `3 ∤ j` (level 27);
- `χ_D(−1)` for `E_ρ` with `3 | j` (level 9).

**Credit.**
- Local constants and the unramified-twist rule are Tate's (Corvallis 1979); root numbers of
  Hecke characters go back to Hecke.
- Martin–Watkins (ANTS VII, 2006) observed, experimentally, a mod 8 dependence at 2 and mod 12
  tables at 3 for the local root numbers of `Sym^m` of elliptic curves (`Sym^m` of a CM curve
  factors into the `ψ^{m−2i}`).
- **The link we name**: the periods are `2·|μ_K|` because `ψ^{|μ_K|}` is the unramified character
  `α ↦ α^{|μ_K|}`. Each step by `|μ_K|` multiplies the sign by the value of that character at the
  ramified uniformiser and at infinity. This is a one-line consequence of Tate's rule, not a new
  theorem.

**Coxeter reading of the periods.** The lattices `ℤ[i]` and `ℤ[ρ]` are the root lattices of `B₂`
and of `A₂`/`G₂`. Their full automorphism groups are the units `μ_K` (rotations) extended by complex
conjugation (a reflection): the dihedral Coxeter groups `I₂(4) = W(B₂)` of order 8 and
`I₂(6) = W(G₂)` of order 12. The Coxeter numbers are `h = 4` and `h = 6`, which is `|μ_K|`. So the step
`j ↦ j + |μ_K|` of Tate's rule is a step of `h`, and the period `2|μ_K| = 2h` is the order of the
Weyl group. The conjugation that doubles `h` to `|W|` is the same symmetry that identifies
`f_{ψ^j}` with `f_{ψ̄^j}`. This is a restatement in Cartan–Coxeter terms, not a new proof. It does
suggest a question for products: whether the sign laws of the mixed pieces are governed by
`W(B₂) × W(G₂)`, or by a larger Weyl group containing it.

## 2. The mixed pieces

**Proposition (sign of `f_{ψ_i^j} ⊗ f_{ψ_ρ^l}`).** Put `k₁ = j + 1`, `k₂ = l + 1`. Then:
- `j` odd, `l` even: `w = (−1)^{max(k₁,k₂)}`;
- `j` even, `l` odd: `w = −(−1)^{max(k₁,k₂)}·(−1)^{v₃(N_g)}`, with `v₃(N_g) = 3` if `3 ∤ l` and
  2 if `3 | l`.

Proof sketch. The conductors are coprime (powers of 2 and 3), so at `p = 2` the form `g` is
unramified with Satake parameters `μ, μ'`, `μμ' = ω_g`. Then
`ε_2(f ⊗ g) = ε_2(f⊗μ)ε_2(f⊗μ') = ε_2(f)²·ω_g(2)^{a_2(f)}`, and symmetrically at 3.
- With trivial character, `ε_p(f)² = 1`.
- With character `χ_K`, the self-twist `f ⊗ χ_K = f` makes `w(f) = ±1`, so
  `ε_p(f)² = (w/i^{k})² = (−1)^k = −1` for odd `k`.
- At infinity, `D_{k₁} ⊗ D_{k₂} = D_{k₁+k₂−1} ⊕ D_{|k₁−k₂|+1}`, so `ε_∞ = i^{2 max(k₁,k₂)}`.

Checked on ten pieces (script §2: `lfunrootres`, functional equation to `2^{−100}` or better; the
Euler factors are exact). All ten agree:

| `(j, l)` | (1,2) | (2,1) | (1,4) | (4,1) | (3,2) | (2,3) | (3,4) | (4,3) | (5,2) | (2,5) |
|---|---|---|---|---|---|---|---|---|---|---|
| `w` | − | − | − | − | + | − | − | + | + | + |
| `L′` or `L` at centre | `L′` 5.686 | `L′` 4.796 | `L′` 4.582 | `L′` 3.523 | `L` 2.112 | `L′` 3.430 | `L′` 8.846 | `L` 1.186 | `L` 0.375 | `L` 2.499 |

Every forced zero here is simple, and every `+` piece is non-zero (numerically; printed). So the
prediction is rank exactly 1 for each `−` piece and rank 0 for each `+` piece.

**The first mixed forced zero is over ℚ itself.** `(j, l) = (1, 2)` sits in `H³(E_i × E_ρ × E_ρ)`,
with multiplicity 1 (`R = {1}`; `U = {1,2}`; and the swaps). `(2, 1)` sits in `H³(E_i² × E_ρ)`.
- `L′(f_{ψ_i} ⊗ f_{ψ_ρ²}, 2) ≈ 5.6857 ≠ 0`, so the order is exactly 1, and Beilinson–Bloch
  predicts **a null-homologous codimension-2 cycle of infinite order on `E_i × E_ρ × E_ρ` over ℚ**.
- **Triple-product reading.** `E_ρ ⊗ E_ρ = f_{ψ_ρ²} ⊕ χ₋₃(−1) ⊕ ℚ(−1)`, so
  `L(E_i ⊗ E_ρ ⊗ E_ρ, s) = L(f_{ψ_i} ⊗ f_{ψ_ρ²}, s)·L(E_i, s−1)·L(E_i ⊗ χ₋₃, s−1)`.
  - The last two factors do not vanish at `s = 2` (rank 0, exact).
  - So this is a triple product of weight-2 forms with sign −1.
  - The local signs at 2 and 3 come out `+1` from the same local formulas: we derived them, but
    did not check them separately.
- Then the predicted cycle is the **Gross–Kudla–Schoen cycle**: the modified diagonal of
  `X₀(864)³`, pushed to `E_i × E_ρ × E_ρ` by the modular parametrisations. Yuan–Zhang–Zhang's
  theorem (the Gross–Kudla conjecture) relates its height to `L′(2)` (up to a test-vector constant).
  - This is the classical construction for this piece.
  - Our part is the observation that the all-genera decomposition puts a triple product with sign
    −1 inside `H³(E_i × E_ρ²)`.

## 3. Schoen's family: `ψ_ρ³` and weight 5/2

- **`η(3z)⁸ = f_{ψ_ρ³}`** (exact: `S_4(Γ₀(9))` is one-dimensional, and `a_p = a_p(E_ρ)³ − 3p·a_p(E_ρ)`).
- `η(3z)⁸` is the form behind Schoen's threefold `W̃`, the fibre square of the Hesse pencil
  `u₀(x₀³ + x₁³ + x₂³) + u₁x₀x₁x₂ = 0`. There `H^{3,0}` is spanned by `η(τ)⁸ dτ dz₁ dz₂` (Schoen 1986).
- So **Schoen's test of Beilinson–Bloch (TAMS 1993) is the `ψ_ρ³` piece of our table**. It is
  `H³(E_ρ³)` with multiplicity `C(3,3)C(3,0) = 1`, on a different variety with the same motive.

Over a quadratic field `F = ℚ(√D)`, `3 ∤ D`, we have `L_F = L(f)·L(f ⊗ χ_D)` and
`w(f ⊗ χ_D) = χ_D(−1)`:
- **Every imaginary quadratic field unramified at 3 forces a zero.**
  - Our first forced zero, `ℚ(i)`, is the first of them.
  - `L′(η(3z)⁸ ⊗ χ₋₄, 2) ≈ 2.2224`, so the predicted rank is 1.
  - Schoen constructs infinitely many CM cycles over `ℚ(i)`. His ~50 Abel–Jacobi computations are
    all multiples of one cycle, as rank 1 predicts.
- **Real quadratic fields: the sign is +**, and Schoen proves `rank CH²(W̃_F)_CM = 0` there.
  - The central values are squares of coefficients of weight 5/2.
  - Here the Kohnen plus space `S^+_{5/2}(36)` is two-dimensional (level 9 is not squarefree):
    `g₁` is supported on `D ≡ 1 (3)`, `g₂` on `D ≡ 2 (3)`, and both Shimura-lift to `η(3z)⁸`
    (exact).
  - Waldspurger's proportionality `c(D)² ∝ L(f ⊗ χ_D, 2)·D^{3/2}` holds with one constant per class
    (printed).
- **Accidental zeros** (exact `c(D) = 0`, fundamental `D < 4000`, `3 ∤ D`):
  **D = 172, 524, 1292, 1564, 1793, 3016.**
  - Numerically `L″(2) ≠ 0`, so the order is 2, and Beilinson–Bloch predicts rank 2 over `ℚ(√D)`.
  - By Schoen's theorem these cycles are **not** CM cycles of `W̃`. They are a sharp test case.
  - This is the weight-5/2 (Tunnell-type) side of option D, for `j = 3`: options C and D meet here.

## 4. The all-genera statement to formalise

For `X = E_i^a × E_ρ^b` and `n = 2c − 1`, the predicted lower bound is
`rank CH^c(X/ℚ)_hom ≥ Σ_{pieces P ⊂ H^n, w(P) = −1} mult(P)`, with:
- the multiplicities from `OddRows` (products of binomials: `C(a,r)C(a,s)·C(b,u)C(b,v)`, grouped by
  `j = |r − s|`, `l = |u − v|`, with the Hodge-row characters of `AllGenera` when `j` or `l` is 0);
- the signs from §1–§2, closed formulas in `j mod 8`, `l mod 12`, `max(k₁, k₂)` and `3 | l`.

Over ℚ(ζ₁₂) and its subfields the rows add as in `RankTwistSum`.

**In Lean (`TauTrack/Zeta12/ForcedZeros.lean`, 1 Dec 2026; standard axioms, no `sorry`).**
- The signs are definitions by Tate's recursion from the base cases. The periodic laws are
  theorems: `bbSignI_eq` (mod 8), `bbSignRho_eq` (mod 12, both rows), `bbSignRho_rows` (the rows
  differ iff `3 ∣ j`), `bbSignI_period`, `bbSignRho_period`.
- `forcedZeros a b n t4` counts the root-number-`−1` pieces of `H^n(E_i^a × E_ρ^b) ⊗ χ`.
- **`forcedZeros_three`**: in `H³` over ℚ, **`a·C(b,2) + C(a,2)·b`** for every `a, b`.
  `forcedZeros_three_four`: the `χ₋₄` row adds `C(b,3)`, so over `ℚ(i)` the count is
  `2a·C(b,2) + 2C(a,2)·b + C(b,3)`.
- `forcedZeros_schoen`: `E_ρ³` has 0 forced zeros in `H³` over ℚ and 1 over `ℚ(i)`.
  `forcedZeros_triple`: `E_i × E_ρ²` has 1 over ℚ.
- **`forcedZeros_five`**: in `H⁵` over ℚ the count is
  `C(a,5) + C(b,5) + 2C(a,2)C(b,3) + ab·C(b,3) + ab·C(a,3) + (a+b)C(a,2)C(b,2) + a·C(b,4) + b·C(a,4)`.
- `card_blocks_sum` and **`blocks_split`**: `C(2a+2b, n) = 4·#mixed + 2·#E_i-single + 2·#E_ρ-single`
  for odd `n`, so the three kinds of piece exhaust odd cohomology.
- Read with Beilinson–Bloch, these give
  `rank CH²(E_i^a × E_ρ^b / ℚ)_hom ≥ a·C(b,2) + C(a,2)·b`, and the `H⁵` formula for `CH³`. They
  are lower bounds, since a `+` piece can still vanish (Schoen's `D = 172, …`). The root numbers
  are the only inputs not formalised.

**The closed formula over all odd degrees (`TauTrack/Zeta12/ForcedTotal.lean`, e52c561).**
Per degree there is no short closed form, because the sign of `f_{ψ^j}` depends on `|j|`
(`f_{ψ^j} = f_{ψ̄^j}`), which is not periodic on `ℤ`. Summed over all odd `n`, the degree drops
out. Within a factor the blocks `(r, s)` with `r − s = j` add up by Vandermonde,
`Σ_s C(a, s + j)·C(a, s) = C(2a, a + j)` (`bb_sum_choose_shift`, `bb_pair_collapse`), and
**`forcedTotal_eq`** reads

  `Σ_{n odd} forcedZeros(a, b, n, χ) = C(2b, b)·A_i(a) + T₊(a)·A_ρ(b, χ) + T₋(a)·A_ρ(b, χ·χ₋₄) + M(a, b)`,

where:
- `A_i(a) = Σ_{j odd, w(ψ_i^j) = −1} C(2a, a + j)` and `A_ρ(b, χ) = Σ_{l odd, w(ψ_ρ^l ⊗ χ) = −1} C(2b, b + l)`;
- `M(a, b) = Σ_{j + l odd, w(j, l) = −1} C(2a, a + j)·C(2b, b + l)`;
- `T₊(a) = Σ_r C(C(a,r) + 1, 2)` and `T₋(a) = Σ_r C(C(a,r), 2)`, with `2T₊ = C(2a, a) + 2^a` and
  `2T₋ + 2^a = C(2a, a)` (`two_mul_sum_tPlus`, `two_mul_sum_tMinus`).

So the total is a short sum of central-binomial terms, with the signs entering only through the sets
`{j : w = −1}`. Values: `E_i⁵` gives 1 and `E_i⁶` gives 12 (`forcedTotal_Ei`); `(E_i × E_ρ)³` gives 192 (row 1) and 200
(`χ₋₄` row); `(E_i × E_ρ)⁴` gives 3696 and 3824; `E_ρ³` gives 0 and 1 (`forcedTotal_values`). For
`a = b = 0, …, 7` the totals over ℚ are `0, 0, 8, 192, 3696, 65904, 1130648, 18960916`.
`scripts/numerics/zeta12_forced_zeros.py` recomputes the count degree by degree, in exact integers,
and asserts that it equals the closed formula for `a, b ≤ 7` on both rows.

## 4a. What is unconditional, what is input, what is conjecture

- **Unconditional (Lean, standard axioms):** everything about the counts as combinatorics. That
  covers the closed periodic laws of the recursions, `forcedZeros` in `H³` and `H⁵` for every
  genus, the closed formula over all degrees, the exhaustion `blocks_split`, and the ranks over
  `ℚ`, `ℚ(√d)` and `ℚ(ζ₁₂)` of the Rank files. The Rank files use Mordell–Weil from TauCeti, and
  the quadratic-extension rank formula now needs no hypothesis over number fields
  (`finrank_point_eq_add_finrank_quadraticTwist_of_numberField`).
- **Input (stated, checked, not formalised):** that the definitions are root numbers.
  - The single-piece laws are derived from Tate's local constants (§1) and checked exactly to
    `j = 29`.
  - The mixed law `bbSignMixed` is **derived** (`Zeta12/MixedSignLocal.lean`, 8fd5633).
    `w = ε_∞ ε₂ ε₃` with `ε_∞ = (−1)^{max(k₁,k₂)}`, `ε₂ = χ_f(−1)χ_g(2)^{a₂}` and
    `ε₃ = χ_g(−1)χ_f(3)^{a₃}`. Closed form: `w = (−1)^{min(k₁,k₂)} χ_g(2)^{a₂} χ_f(3)^{a₃}`.
    - The conductor exponents `a₂ = 2 + c(ψ_i^j) ∈ {5, 4, 2}` and `a₃ = 1 + c(ψ_ρ^l) ∈ {3, 2, 1}`
      are proved from the unit filtrations of `ℤ[i]` at `1 + i` and `ℤ[ρ]` at `√−3`.
    - What remains input is the standard properties of `GL₂` local constants: the unramified twist
      rule, `ε(π)ε(π̃) = ω(−1)`, the archimedean value, and the Rankin–Selberg product. These are
      textbook theorems, but TauCeti does not have them.
    - Earlier it was checked numerically on every pair with `j + l ≤ 9` (`zeta12_forced_zeros.py --signs`: all 20 pairs agree, functional equation to `2^{−92}` or better, 1 Dec 2026).
    Deriving it from local constants at 2 and 3 would remove it.
- **Conjecture:** that each root number `−1` gives a cycle (Beilinson–Bloch). So the counts are
  conditional lower bounds for `rank CH^c(X)_hom`. They are not cycles.

## 4b. Audit of the Zeta12 files (1 Dec 2026, c38b8e9)

A cold read of every `Zeta12/*.lean` file looked for vacuous statements: hypotheses that cannot
hold, conjunctions true by definition and passed off as content, and conclusions smuggled into
inputs. **None was found.** Every main theorem has a non-empty domain, and its hypotheses are
satisfiable.

The fixes were of two kinds.

New lemmas that close gaps:
- `quadraticChar_neg_one_eq`, `quadraticChar_neg_three_eq` and `quadraticChar_three_eq` identify
  the Legendre symbols in the twist theorems with `χ₋₄`, `χ₋₃` and `χ₁₂`. This is quadratic
  reciprocity for `−1`, `−3` and `3`; the converse for `−3` comes from the cube root of unity
  `(s − 1)/2`.
- `frobeniusTrace_twistFermat_eq_curve27`: the Fermat cubic has the traces of `E_ρ`. RankFermat
  had cited this theorem before it existed.
- `finrank_point_eq_add_finrank_quadraticTwist_of_numberField`.
- `zeta12_table_eq_rows`: the lattice model of `Table` and the permutation model of `AllGenera`
  agree entry by entry.
- `mem_split_thirteen`: no "fixed at every split prime" condition is empty.
- `forcedZeros_three_mixed_only`: all `H³` forced zeros over ℚ are mixed.
- `coeff_one_h2Mixed`: the trace on `H²(E_i × E_ρ)` is `2p + ab`.

Wording:
- Defined products (`LH2Rho`, `LH2Eis`) and modelled Frobenius maps (`frobClassRho`,
  `frobClassMixed`, the permutation model) are marked as definitions.
- Pole-order and rank conjunctions are stated to be independent facts that agree.
- `no_tate_class_off_chi12` is renamed `no_eigenvalue_pm_p_off_chi12`, since it covers `𝔽_p` and
  `𝔽_{p²}` only.
- The label 32a2 is used, and the classical congruent-number equivalences are marked as not
  formalised.
- `psiRhoIdeal` is a function on ideals; its multiplicativity is not proved, and nothing uses it.

Open from the audit:
- the Dirichlet-series identity behind `LH2Rho`;
- the multiplicativity of `psiRhoIdeal`;
- the index-2 remark in GaloisRho;
- the mixed sign law from local constants.

## References

- J. Tate, *Number theoretic background*, Corvallis (1979): local constants, unramified twists.
- P. Martin, M. Watkins, *Symmetric powers of elliptic curve L-functions*, ANTS VII (2006).
- C. Schoen, *Complex multiplication cycles on elliptic modular threefolds*, Duke 53 (1986);
  *Complex multiplication cycles and a conjecture of Beĭlinson and Bloch*, TAMS 339 (1993).
  Summary used: S. Sankaran, Montreal–Toronto workshop slides on Schoen's CM cycles.
- B. Gross, S. Kudla, *Heights and the central critical values of triple product L-functions*,
  Compositio 81 (1992); B. Gross, C. Schoen, Ann. Inst. Fourier 45 (1995).
- X. Yuan, S. Zhang, W. Zhang, *Triple product L-series and Gross–Kudla–Schoen cycles* (preprint).
- W. Kohnen, D. Zagier, *Values of L-series of modular forms at the center of the critical strip*,
  Invent. Math. 64 (1981); J.-L. Waldspurger, J. Math. Pures Appl. 60 (1981).
