# S68 wrap-up: Beilinson–Bloch for `P` and `M`, and the cycle/height side

2 Dec 2026. The author asked for two things: wrap up Beilinson–Bloch where we can, and do due
diligence on the algebraic side (cycles and height formulas), to see whether our machinery helps or
opens another trajectory.

This document collects what is proved, what is certified and what is only numerical. It sets out a
literature scan, dated and marked *read* or *recalled*, and ranks the trajectories. Background is in
`S68-BEILINSON-BLOCH.md`, an unpublished working note and `CS-GKS-TRIPLE.md`.

## 1. The motive `P` of `C₁₂ : y¹² = x(1 − x)²`: where Beilinson–Bloch stands

`P = (∧³H¹(C₁₂))^{μ₁₂} = Ind_K^ℚ ψ`, with `K = ℚ(ζ₁₂)`. It is 4-dimensional, of Hodge types
`(3,0) + (2,1) + (1,2) + (0,3)`, and has root number `−1`.

| Claim | Status | Where |
|---|---|---|
| `L(ψ, s) = L(f₁ ⊗ η(2z)³η(6z)³, s)` | **Lean** | S69 `PsiLSeries` (ideal sum equals the Rankin–Selberg sum) |
| `L(P, s) = L(ψ, s)` | Weil (1952), Jacobi sums: named input; checked at the 12 split primes below 300 (`JacobiHecke`) and, numerically, at 78 more prime ideals by PARI | `TateGlobal.lean` header; `zeta12_do_matching.py` |
| `Λ` entire, `Λ(4 − s) = −Λ(s)`, Tate's sign | **Lean** | S69 `RankinL.completedRS_four_sub`, `RankinTate` |
| `Λ(ψ, 2) = 0` | **Lean** | `PsiLSeries.completedRS_two_eq_zero` |
| `Λ′(P, 2) = 34.99385967511 ± 3·10⁻¹²`, so `L′(P, 2) = 2.630185233583 ± 5·10⁻¹³` | **certified** (Arb; named input: Mellin inversion of `Γ(s)Γ(s − 1)`) | `scripts/numerics/zeta12_P_derivative_certified.py` |
| **Analytic rank of `P` is exactly 1** | Lean + certified, with Weil's `L(P) = L(ψ)` as named input | the rows above |
| The Gross–Kudla–Schoen cycle `Δ_e` of `C₁₂` is homologically trivial | Lean (Künneth model) + Gross–Schoen | `GKSCycle`, `GKSKunneth` |
| Its Abel–Jacobi point in `J(P)` is not torsion of order `≤ 1000`, so `Δ_e` is not algebraically equivalent to zero | **certified** (named input: the iterated-integral formula for AJ) | CS-GKS-TRIPLE §C3b |
| The point is non-torsion | numerical (PSLQ: not in `ℚ(√3)`, coefficients `≤ 10¹⁵`, 80 digits) | CS-GKS-TRIPLE §C3 |

**Where it stands.**
- *Analytic rank:* exactly 1.
- *Algebraic rank:* the `P`-part of `CH²(C₁₂³)_hom ⊗ ℚ` has rank `≥ 1`, provided the AJ point is
  non-torsion. That is certified up to order 1000 and numerical beyond.
- Beilinson–Bloch predicts rank exactly 1. Three things remain open:
  - **Full non-torsion.** This is the irrationality of a `₃F₂(1)` ratio, or a nonzero height, or an
    ℓ-adic certificate.
  - **Rank `≤ 1`.** This needs an Euler system or Bloch–Kato bound (§3.1).
  - **The height formula `⟨Δ_e, Δ_e⟩ ~ L′(P, 2)`.** No theorem covers `C₁₂` (§2.1, §2.2).

## 2. Due diligence: the cycle and height literature

The scan was run on 2 Dec 2026. Tags: [read] means the abstract or theorem text was read; [rec]
means recalled and not verified.

### 2.1 `C₁₂` is not a Shimura curve in either natural uniformisation
- **The triangle group `(4, 6, 12)` is not arithmetic** [read: Nugent–Voight, *On the arithmetic
  dimension of triangle groups*, arXiv:1510.04637, §6.1.2].
  - Its arithmetic dimension is 2 and its invariant trace field is `ℚ(√3)`.
  - Takeuchi's list does not contain it.
  - Yuan–Zhang–Zhang's height formula therefore does not apply to `C₁₂`'s own cycle.
- **As a quotient of `F₁₂`, the group `Γ = ker(Γ(2) → ℤ/12)` is noncongruence.** This was checked
  by word reduction in a side computation: an explicit element of `Γ(24)` lies outside `Γ`. Scratch
  code only, not committed.
- **Clark–Voight** (arXiv:1506.01371) [read abstract]: their congruence curves have Galois group
  `PSL₂(q)` or `PGL₂(q)`. They do not cover this cyclic cover.
- **Maximality of `(4, 6, 12)`** (Singerman 1972) [rec]. If it holds, `Aut(C₁₂) = μ₁₂`.
- Not excluded: `C₁₂ ≅ X_{Γ′}` for some other arithmetic `Γ′`.

### 2.2 A height formula that does apply: S.-W. Zhang 2010
S.-W. Zhang, *Gross–Schoen cycles and dualising sheaves*, Invent. Math. 179 (2010),
arXiv:0812.0371, Thm 1.3.1 [read]:
`⟨Δ_e, Δ_e⟩ = (2g+1)/(2g−2) · ω_a² + 6(g − 1)⟨x_e, x_e⟩ − Σ_v φ(X_v) log Nv`, with
`x_e = e − K/(2g − 2)`.
- `φ` vanishes at primes of good reduction.
- At the archimedean place, `φ` is a spectral sum over the eigenfunctions of the Arakelov
  Laplacian.

**For `C₁₂` (by hand):**
- The base point is `μ₁₂`-fixed, and `H¹` has no `μ₁₂`-invariants, so `x_e` is torsion.
- So `⟨Δ_e, Δ_e⟩ = (3/2)·ω_a² − φ(C₁₂/ℂ) − φ₂ log 2 − φ₃ log 3`. **This is exactly the height of
  the `P`-component**: nothing needs projecting away.
- Bloch–Kato's leading-term conjecture then predicts `L′(P, 2) = (period) · ⟨Δ_e, Δ_e⟩ · (rational)`.

The scan found explicit Gross–Schoen heights for some curves (de Jong, arXiv:1207.6502,
1711.02990; R. Wang, Leiden thesis 2022). It found **no numerical comparison of such a height with
`L′`**.

### 2.3 Generalized Heegner cycles: the S71 split picks the geometric side
`L(P)` has two Rankin–Selberg presentations (S69/S71).
- **`(f₁, ℚ(ω), Φ₂)`**, with `Φ₂` of type `(2, 0)`. This is in Bertolini–Darmon–Prasanna's range
  `Σ⁽²⁾`, where `ε_∞ = +1`. The sign `−1` sits at a finite place, so there is no Heegner-type
  cycle.
- **`(f₂, ℚ(i), Φ₁·N)`**, with type `(2, 1)`. This is in `Σ⁽¹⁾`, where `ε_∞ = −1`. By
  Saito–Tunnell at 2 and 3 (side computation, unverified) the sign set is `{∞}`, so the coherent
  algebra is `M₂(ℚ)`.
  - **Generalized Heegner cycles on `W₁ × A_{ℤ[i]}` over a modular curve are the natural second
    cycle for `P`.**
  - BDP's Heegner hypothesis fails literally: 2 is ramified and 3 is inert in `ℚ(i)`, at level 12.
  - BDP's formula is `p`-adic: the `p`-adic Rankin `L`-function equals `AJ_p²`.
  - The scan found no complex Gross–Zagier formula for generalized Heegner cycles with characters of
    nonzero infinity type, nor for odd weight. That covers S.-W. Zhang 1997, Shnidman
    (arXiv:1407.0785), Qiu (arXiv:2105.12561), and Du–Peng (arXiv:2603.15795).

### 2.4 Euler systems: a 2026 paper over exactly `ℚ(ζ₁₂)`
K. T. Do, *Euler systems for self-dual Hecke characters over biquadratic fields with applications*,
arXiv:2610.28196 (20 Oct 2026). The abstract was confirmed by a fetch; the introduction and §6.8
were read in the scan.
- It builds an anticyclotomic Euler system, in the Jetchev–Nekovář–Skinner sense, from big diagonal
  classes, for self-dual `χ` over an imaginary biquadratic `K₀ = K₁K₂`.
- It proves Bloch–Kato in analytic ranks 0, 1 and 2, and the Iwasawa–Greenberg main conjecture.
- **Its worked example is `K₀ = ℚ(ζ₁₂)`**, with forms 36.2.a.a, 189.3.d.b and 1568.1.c.a.
- Its characters have the shape `χ⁻¹ = ψ₁ · ψ̃₁′^c · ψ̃₂ · N^{…}`. These are products of pullbacks
  from `ℚ(√−3)` (two of them) and `ℚ(i)` (one): **exactly the factorised shape that S71.3 makes
  precise.**
- The rank-1 statement (Thm 6.8.1 and Rem. 6.8.2) gives `dim Sel_BK = 1` once a diagonal class is
  non-torsion. Its hypotheses: `p` splits completely in `K₀`, `p ∤ 6h`, `p ≥ 5`, and a conductor
  condition.
- A second Euler system, for the unconjugated product `ψ₁ψ₁′`, is constructed but not applied. In
  the triple `E_i × E_ρ × E_ρ`, **`M = f_{ψ_i} ⊗ f_{ψ_ρ²}` looks like that unconjugated side**,
  since `ψ_ρ · ψ_ρ = ψ_ρ²`.
- **Matched 2 Dec 2026 (`CS-DO-MATCHING.md`).** `M` is the unconjugated side of
  `(27a3, 27a3, 32a2)`. `P` is the conjugated side of the balanced triple
  `(y² = x³ + 2x, θ_{νψ̄_E²λ}, η(2z)³η(6z)³)`, weights `(2, 3, 3)`, with `λ` a ring class character
  of `ℚ(i)` of conductor 8. Its sign sits at `∞` alone, and its only central vanishing is `P`'s.

### 2.5 Other results checked
- **Kerr–Li–Qiu–Yang** (arXiv:2407.20998) [read]: non-vanishing of Ceresa and GKS cycles for
  `Γ₁(2N) ∩ Γ(2)` curves, via Chow–Heegner divisors and Gross–Zagier.
  - It does not apply here: `P` has `h^{3,0} ≠ 0`, so every Chow–Heegner projection of `Δ_e`
    vanishes.
- **Lupoian–Rawson** (arXiv:2501.14060): the Ceresa cycle of non-hyperelliptic `X₀(p)` is
  non-torsion.
- **Eskandari–Nemoto** (arXiv:2508.06008): Asakura–Otsubo families. They have no `N = 12` case.
- **Ellenberg–Logan–Srinivasan** (arXiv:2412.02015): an algorithm certifying a non-torsion ℓ-adic
  Ceresa class. It is guaranteed to terminate only for `GSp` image; our image is CM.
- **Sweeting** (arXiv:2503.19226): `GSp₄` at lowest weight, with Hodge types exactly `P`'s. `P` is
  CM and endoscopic, so it is probably excluded (unverified).
- **Yuan–Zhang–Zhang**, triple product (2023 version, Thm 1.3.3) [read]: parallel weight 2 over a
  totally real field. It is exact only for everywhere-unramified `π`, and otherwise holds up to
  `Σ c_p log p` at ramified `p`.
- **Nothing found on `y¹² = x(1 − x)²` or on `(4, 6, 12)`** beyond Lilienfeldt–Shnidman's genus and
  non-isomorphism remarks.

## 3. Trajectories: what our machinery offers (ranked; none agreed)

1. **Do's `ℚ(ζ₁₂)` Euler system.**
   - Match `P` and `M` to his `χ` and `ψ` sides and weights, and check his hypotheses at primes
     `p ≡ 1 (mod 12)` (class number 1).
   - Our S71 factorisation is the dictionary. `ψ = Φ₁∘N₁ · Φ₂∘N₂` is in his shape, with `Φ₂` of
     weight 3 standing for a product of two `ℚ(√−3)` characters.
   - Possible outcome: `dim Sel_BK(P) = 1`. That is Bloch–Kato's half of the rank equality, the
     upper bound we cannot reach otherwise.
   - Cost: read §§1–6 properly and match conventions.
   - **Done 2 Dec 2026, up to the PDF checks:** `CS-DO-MATCHING.md`. Without a twist, `P`'s triple
     has finite sign `−1`. A 2-adic ring class twist moves the sign to `∞` and makes every weight
     `≥ 2`. Open: Do's §6.2 conditions for even levels, and non-torsion of the diagonal class.
2. **A numerical Gross–Zagier test for `C₁₂` via Zhang's formula.**
   - Compute `ω_a²`, `φ` at `∞`, and `φ` at 2 and 3. The finite ones need the stable reduction of
     `C₁₂`; TauCeti has a `StableReduction` folder, and Fermat quotients have known models. The
     archimedean one uses Wilms-type formulas.
   - Compare the result with `L′(P, 2) = 2.630185…`.
   - That would be the first such comparison we know of (§2.2). Hard, but the corpus has the
     ingredients: periods `B(a, b)` and the harmonic volume.
3. **A second cycle for `P`: generalized Heegner cycles for `(f₂, ℚ(i))`.** Beilinson–Bloch in
   rank 1 predicts that its AJ point and our GKS point are `ℚ`-proportional in `J(P)`. The complex
   AJ of a generalized Heegner cycle is a period integral of `f₂` against a CM differential, which
   our harmonic-volume machinery can evaluate. A proportionality test is a concrete, falsifiable
   check of Beilinson–Bloch in rank 1.
4. **The modular embedding over `ℚ(√3)`.**
   - `(4, 6, 12)` has arithmetic dimension 2 over `ℚ(√3)`, the third quadratic subfield of `K`
     (S71.3).
   - By Cohen–Wolfart [rec], `C₁₂` should embed modularly in a quaternionic or Hilbert modular
     surface over `ℚ(√3)`.
   - If so, `Δ_e` may be a restriction of a cycle on that surface, where Hilbert-modular height
     formulas live.
   - Speculative; recorded in `STRUCTURES.md`.
5. **Full non-torsion by an ℓ-adic certificate** (Ellenberg–Logan–Srinivasan). CM image may block
   termination.

## 4. `M = f_{ψ_i} ⊗ f_{ψ_ρ²} ⊂ H³(E_i × E_ρ²)`
- **Sign `−1`:** Lean, from local constants (`MixedSignLocal`).
- **`L′(M, 2)`:** certified non-zero, `5.68566690522 ± 2·10⁻¹²` (§4.1).
- **No cycle on hand.** No cyclic quotient of `F₁₂`, `F₂₄` or `F₃₆` carries `M` (Lean + exact
  traces). Its canonical relative on a curve is `P` (§1).
- **Yuan–Zhang–Zhang on `X₀(864)`** would give a cycle, up to `log 2, log 3` terms (§2.5).

### 4.1 Certificate for `M` (2 Dec 2026)
- `zeta12_P_derivative_certified.py M`:
  - `ψ_M = ψ_i∘N₁ · ψ_ρ²∘N₂`, with `ψ_i` and `ψ_ρ` the primary characters of 32a2 and 27a3, matched
    to `ellap`;
  - conductor `864²`;
  - `n ≤ 16000`.
- The theta check `Θ(1/y) = −y⁴Θ(y)` holds to `10⁻¹⁶` at `y = 1.1, 1.25`. This confirms the
  conductor, the gamma factor and the sign numerically.
- **`Λ′(M, 2) = 2723.261990376 ± 7·10⁻¹⁰`, so `L′(M, 2) = 5.68566690522 ± 2·10⁻¹²`**, certified.
- **Analytic rank of `M` is exactly 1**, given its functional equation with sign `−1`.
  - The sign is in Lean (`MixedSignLocal`).
  - The functional equation itself is classical (Hecke; Rankin–Selberg). For `M` it is a named
    input, not a Lean theorem as it is for `P`.
