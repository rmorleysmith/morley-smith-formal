# S48 sources (stage 0(b), 26 Nov 2026)

Grades: `[P]` the source's own text was read (arXiv HTML fetched by a tool and reported word for word, or a PDF whose
text was extracted locally and read); `[P, OCR]` the same from a scanned PDF, with garbled formulas possible;
`[S]` a later source states it; "summary" a machine summary of an unread part, not to be relied on; `[not found]`.
Markman's two papers were first read in S47 stage 0(b) (`docs/batches/S47-sources.md`, item 2).

## 1. Markman

**E. Markman, "Secant sheaves and Weil classes on abelian varieties", arXiv:2509.23403v2 (ICM 2026 contribution).**
Read in full: abstract, §§1–7, start of §8. Sections 9–12 are summary only.
- **Pure spinors** (§5, eq. 5.1) `[P]`. For a maximal isotropic `W ⊂ V`, `ℓ_W = {λ ∈ S : m_v(λ) = 0 for all v ∈ W}` is a
  line, and its non-zero elements are the pure spinors. `W ↦ ℓ_W` embeds the isotropic Grassmannian in `ℙ(S^±)`,
  equivariantly for `Spin(V)`. Examples: `ℓ_{H¹(X̂)} = H⁰(X)` and `ℓ_{H¹(X)} = H^{2n}(X)`.
- **The pure spinors of the `K`-structure** (Example 5.1, eq. 5.2) `[P]`. For `K = ℚ(√−q)` and a non-degenerate
  2-form `Θ`: `exp(√−q·Θ) = α + √−q·β` is an even pure spinor, with `α = Σ (−q)^j Θ^{2j}/(2j)!` and
  `β = Σ (−q)^j Θ^{2j+1}/(2j+1)!`. Its isotropic subspace is given in eq. 5.4.
- **The secant sheaf** (§1.2) `[P]`: "the ideal sheaf of `q + 1` translates of the Abel–Jacobi curve on `X` is a
  secant sheaf", `X` the Jacobian of a genus-3 curve.
- **Split** (§1.1) `[P]`: of split Weil type if the hermitian form "has an isotropic subspace of half the dimension".
  That split is equivalent to discriminant `(−1)ⁿ` (§11.5, citing Deligne–Milne) was read in S47.
- **Scope and hopes** `[P]`: the strategy is implemented "fully only for dimension ≤ 6 and `K` imaginary quadratic"
  (§1.1). Section 12 "express[es] the hope that a speculative stronger version of the Semi-regularity theorem would
  lead to the proof of algebraicity of Weil classes on some abelian varieties of dimension ≥ 8" (§1.2).
- Not found in the part read in full: anything on `n = 1`; non-split sixfolds named as an open problem.

**E. Markman, "Cycles on abelian 2n-folds of Weil type from secant sheaves on abelian n-folds", arXiv:2502.03415v2.**
Read in full: abstract, §§1.1–1.7, start of §2. The rest is summary only.
- **The mechanism** (Prop. 1.2.1) `[P]`: for a pure spinor `ℓ̃_i` with isotropic subspace `W_i`, the image of
  `ℓ̃_i ⊗ τ(ℓ̃_i)` under Orlov's isomorphism has projection to `H^{2n}(X × X̂, K)` equal to `∧^{2n}W_i`.
- **The class that stays Hodge** (§1.3, Cor. 1.3.2) `[P]`: `κ(E) = exp(−c₁(E)/r)·ch(E)` is invariant under the
  stabiliser of the secant plane in `Spin(V)`, and so "remains of Hodge-type" under every deformation of
  `(X × X̂, η, h)`.
- **The sheaves for genus 3** (§1.4) `[P]`: `X = Pic²(C)`, `C` non-hyperelliptic of genus 3.
  `F₁ = I_{∪C_i}(Θ)` with `d + 1` generic translates `C_i` of the Abel–Jacobi curve; `F₂` the same with translates of
  `−AJ(C)`. Thm 1.4.1(1): the line through `ch(F₁^∨)` and `ch(F₂)` meets the spinor variety in `exp(u)` and its
  conjugate, `u = √−d·Θ`, `K = ℚ(√−d)`.
  - §1.4 requires `d ≥ 3`; §1.7 says the sheaf is constructed "for every positive integer `d`". Both quoted exactly; the
    discrepancy is not resolved here. For `ℚ(i)` one can take `d = 4`.
  - An equivariant version uses cyclic groups of order `d + 1` (§1.5).
- **Semiregularity** (§1.5) `[P]`: "Buchweitz and Flenner proved that when `E` is semiregular the pair `(Y, E)` deforms
  locally in the sublocus … where `ch(E)` remains of Hodge-type [BF1, Th. 5.1]". For the higher-genus analogues, "the
  proof of their semiregularity is special to genus 3".
- **From sixfolds to fourfolds** (proof of Cor. 1.6.1) `[P]`: "by degenerating abelian sixfolds of Weil type of
  discriminant −1 to products of abelian fourfolds of Weil type of arbitrary discriminant and abelian surfaces of
  Weil type [S2, Prop. 10]". Schoen's proposition itself was not read.

## 2. Schoen, van Geemen

**B. van Geemen, "An introduction to the Hodge conjecture for abelian varieties" (1994; the author's PDF, 20 pp.).**
`[P]`
- 4.11 (Weil): on a general `2n`-dimensional abelian variety of Weil type (`n > 1`), `B¹ = ℚ` and `Bⁿ = ℚ³`: the
  divisor part plus the Weil–Hodge classes.
- 4.14: `det H ∈ ℚ*/Nm(K*)`; for every `x` with `(−1)ⁿx > 0` there is an `n²`-dimensional family of Weil type with
  `det H = x`.
- 4.15 (Schoen): the Hodge `(2, 2)`-conjecture holds for the general fourfold of Weil type with `K = ℚ(√−3)` or
  `ℚ(i)` and `det H = 1`. 4.16: van Geemen gave another proof for `ℚ(i)` with theta functions.
- **Schoen's method** (7.1–7.2).
  - A genus-3 curve `C₃` and a subgroup of order 3 of its Jacobian give an unramified cyclic cover `C₇ → C₃`.
    The Prym variety `P` (the connected kernel of the norm `J(C₇) → J(C₃)`) has dimension 4; the covering
    automorphism gives `ℚ(√−3) ⊂ End(P) ⊗ ℚ`; `P` is of Weil type `(2, 2)` with `det H = 1`. These Pryms are dense in
    the 4-dimensional family.
  - The cycles: the canonical linear system `|K| ≅ ℙ²` lies in the symmetric product `S⁴C₃`. The map `S⁴C₇ → S⁴C₃`
    factors through an unramified cyclic 3:1 cover `T → S⁴C₃`. Since `ℙ²` is simply connected, its preimage in `T`
    splits into three components `S₁ + S₂ + S₃`. Their lifts to `S⁴C₇`, pushed forward to `P`, have classes whose
    linear combinations span the Weil–Hodge classes.
- 7.4: for `ℚ(i)`, a cyclic subgroup of order 4 of `J(C_{h+1})` gives a tower of unramified double covers
  `C_{4h+1} → C_{2h+1} → C_{h+1}`; the Prym of the top one has dimension `2h`, Weil type for `ℚ(i)`, `det H = 1`.
- Not found: a statement on quaternion algebras for surfaces of Weil type.

**C. Schoen, "Hodge classes on self-products of a variety with an automorphism", Compositio Math. 65 (1988) 3–32**
(numdam PDF). `[P]` Thm 3.2: for `K = ℚ(μ₃)` and a fourfold with each embedding of multiplicity two, Weil's Hodge
substructure is generated by classes of algebraic cycles. Proof idea, in his words: "dominate `A` by a fourfold
self-product of a genus seven curve with a fixed point free, order three, automorphism".

## 3. Milne

**J. S. Milne, "Lefschetz classes on abelian varieties", Duke Math. J. 96 (1999)** (the author's PDF). `[P]`
- §5: pull-backs of Lefschetz classes are Lefschetz. In general a push-forward is not: for a subvariety `Z ⊂ X` whose
  class is not Lefschetz, the inclusion sends `1 ∈ H⁰(Z)` to the class of `Z`.
- "Direct images of Lefschetz classes are Lefschetz" for regular maps of abelian varieties (Prop. 5.4: `φ_*` commutes
  with the action of the Lefschetz group of `A × B`).
- The Fourier transform correspondence `exp(c₁(Poincaré bundle))` is Lefschetz.

## 4. Heegner points

**D. Zagier, "Modular points, modular curves, modular surfaces and modular forms" (Bonn 1984, LNM 1111).**
`[P, OCR]`
- For the curve of conductor 37 and `d > 0` with `−d` a discriminant in which 37 splits or ramifies: the Heegner
  point `P_d ∈ E(ℚ)` is defined by `u·P_d = Σ_j φ(τ_j)` over the `h(−d)` classes, `φ` the modular parametrisation.
- `P_d = b(d)·P₀`. Examples: `b(67) = 6`, `b(83) = −1`, `b(148) = −3`.
- Theorem 3 (Gross–Zagier) gives the height of `P_d` as a multiple of `L′_E(1)·L_{E,d}(1)`; the constant is garbled
  in the OCR and is to be re-read for stage 8.
- **Theorem 4: `b(d) = c(d)` for all `d`**, where `g = Σ c(d)q^d` is the form of weight 3/2 with `g/θ³` invariant
  under `Γ₀(148)`, normalised by `c(3) = 1`.

**B. Gross, W. Kohnen, D. Zagier, "Heegner points and derivatives of L-series. II", Math. Ann. 278 (1987).**
`[P, OCR]` Theorem C: for a normalised newform `f` of weight 2, the `f`-components of all Heegner divisors with
`(D, 2N) = 1` span a space of dimension 1 if `L′(f, 1) ≠ 0` and 0 otherwise; they are `c(n, r)·y_f` with `c(n, r)` the
coefficients of a Jacobi form of weight 2 and index `N`.

**Not obtained** `[not found]`: the Gross–Zagier constant from a clean source (Wikipedia has no formula; at stage
8(a) the identity `L(E, 1)·L′(E_D, 1)·√|D| = 4π²(f, f)·ĥ(R_D)` was checked to 25 digits on four points of 11a1, which
fits `L′(E/K, 1) = 8π²(f, f)·ĥ_K(P_K)/(u²√|D|)` with `ĥ_K = 2ĥ`, as remembered);
Bertolini–Darmon–Prasanna (link dead); Zhang 1997 (paywall).

## 5. Data and standard statements

- LMFDB (pages fetched by a tool; values from its summary) `[S]`:
  - 11.a2 = Cremona 11a1: `y² + y = x³ − x² − 10x − 20`; torsion `ℤ/5`; rank 0; **Manin constant 1**; optimal;
    `Ω ≈ 1.26920930428`; `c₁₁ = 5`; analytic order of Ш 1.
  - 37.a1: `y² + y = x³ − x`; rank 1; generator `(0, 0)`, height `0.0511114082…`; Manin constant 1.
  - 389.a1: `y² + y = x³ + x² − 2x`; rank 2; generators `(0, 0)` and `(1, 0)`; trivial torsion.
- Heegner numbers (Wikipedia, quoted exactly) `[S]`: `1, 2, 3, 7, 11, 19, 43, 67, 163`.
- Buchweitz–Flenner, arXiv:math/9912245, abstract `[P]`: a semiregularity map "for perfect complexes on arbitrary
  complex spaces", with "consequences … for the variational Hodge conjecture".
- `[not found]`, so still `[memory]`: Carlson's theorem on extensions (an nLab page cites Peters–Steenbrink §7.1.2;
  not read; a second search at stage 5(a) found no readable statement, and the stage proves its case directly); the Beilinson–Bloch conjecture; Poincaré's formula `[W_d] = θ^{g−d}/(g−d)!`.

## 5b. Geodesic periods (stage 8(c)); all `[memory]`, none read

- Waldspurger (1985): central values of `L`-functions as squares of toric periods.
- Popa (2006): the case of real quadratic fields, with closed geodesics; the law `P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)`
  is tested in `geodesic_periods_11a.py` in this normalisation, which was found from the numbers.
- Shintani (1975), Kohnen (1985), Kohnen–Zagier: cycle integrals as coefficients of forms of half-integral weight.
- Duke–Imamoḡlu–Tóth (2011): cycle integrals of `j` and mock modular forms. Bruinier–Ono (2010): Heegner divisors,
  `L(E_D, 1)` and `L′(E_D, 1)` through harmonic Maass forms.
- Lalín–Rodrigue–Rogers (2014), Berndt–Straub (2016): the secant Dirichlet series at quadratic irrationals.

## 6. Regrading of the plan (the unpublished plan of S48)

| Plan item | Was | Now | Note |
|---|---|---|---|
| §2.2 pure spinors ↔ maximal isotropic subspaces; `exp(B)` | `[memory]` | `[P]` | survey §5 |
| §2.3 step 3, `ℓ ⊗ ℓ ↦` the top exterior power | `[memory]` | `[P]` | Prop. 1.2.1 (with a twist `τ` on the second factor) |
| §2.3 step 4, Buchweitz–Flenner | summary | `[P]` | as quoted by Markman |
| §2.3 step 5, semiregularity special to genus 3 | summary | `[P]` | |
| §2.4 the count `m = d + 1`, twist `Θ` | `[hand]` | `[P]` for the sheaf, `[hand]` for our arithmetic | **correction**: Markman states `d ≥ 3`; for `ℚ(i)` take `d = 4` (five translates), not `d = 1` |
| §2.5 discriminant `(−1)ⁿ` | `[P]` + `[hand]` | unchanged | "split" defined by an isotropic half-dimensional subspace `[P]` |
| §2.5 `n = 1` returns the four curves | `[hand]` | `[hand]` | not in the sources read |
| CS1, Lefschetz classes closed under push-forward by homomorphisms | `[memory]` | `[P]` | Milne Prop. 5.4 |
| CS1, Schoen's method | `[memory]` | `[P]`, **corrected** | explicit cycles on Pryms; our earlier description was wrong |
| CS2, sixfolds → fourfolds by degeneration | `[hand]` by analogy | `[P]` for the sixfold case; the eightfold analogue stays `[hand]` | |
| CS2, dimension `≥ 8` | summary | `[P]` | a "speculative stronger" semiregularity theorem is hoped for |
| CS2, the quaternion algebra `(−1, 3)` | `[hand]` | `[hand]` | not in van Geemen |
| CS3, 389a1 | `[memory]` | `[S]` | generators `(0, 0)`, `(1, 0)` |
| A2, Zagier's `b(d) = c(d)` on 37a1 | `[memory]` | `[P, OCR]` | |
| A2, Gross–Kohnen–Zagier | `[memory]` | `[P, OCR]` | Theorem C |
| A1, Manin constant 1 | `[source, S]` | `[S]` (LMFDB) | |
| §1 Beilinson–Bloch; C1 Carlson; B1 Poincaré; A4 BDP, Zhang | `[memory]` | `[memory]` | not obtained |
