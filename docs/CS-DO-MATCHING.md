# CS-DO-MATCHING: `P` and `M` in Do's Euler-system setup over `ℚ(ζ₁₂)`

Construction sheet, 2 Dec 2026. Trajectory 1 of `S68-BB-WRAP-UP.md` §3.
Script: `scripts/numerics/zeta12_do_matching.py`. It asserts every number quoted here; the run takes
about 4 minutes.

Status tags follow `STRUCTURES.md`:
- *exact*: integer or exact identity in the script;
- *PARI*: conductor, root number and order at the centre from PARI's generalised Hecke characters
  (`gcharinit`/`gcharidentify`, PARI 2.19), with `lfuncheckfeq ≤ −124` in every case;
- *by hand*: an argument not checked against the paper.

## 0. Do's setup (from the scan of arXiv:2610.28196; conventions to recheck in the PDF)
- `K₀ = K₁K₂` is imaginary biquadratic. There are characters `ψ₁, ψ₁′` of `K₁` and `ψ₂` of `K₂`.
- The **conjugated side** is `χ⁻¹ = (ψ₁ψ₁′^c)~ ψ̃₂ N^t`.
- The **unconjugated side** is `ψ⁻¹ = (ψ₁ψ₁′)~ ψ̃₂ N^t`. Here `~` is pullback by the norm to `K₀`.
- Mackey gives `L(θ_{ψ₁′} ⊗ θ_{ψ₁} ⊗ θ_{ψ₂}, s) = L(χ, s) · L(ψ, s)`: a Garrett triple product
  splits into the two sides.
- **Self-duality** (Assumption 6.2(4)): `neb θ_{ψ₁′} = 1` and `neb θ_{ψ₁} · neb θ_{ψ₂} = 1`.
- **Sign.** The finite local signs of the triple must multiply to `+1`. Where the levels are not
  coprime, this is the condition that the scan recorded in place of the gcd condition.
- The rank-1 theorem gives `Sel_BK` of dimension 1 once a diagonal class is non-torsion.
  - Hypotheses: `p` splits completely in `K₀` (that is, `p ≡ 1 mod 12`), `p ∤ 6h`, `p ≥ 5`, and a
    conductor condition.
  - Theorems B and D need the weights `≥ 2`. The worked example (36.2.a.a, 189.3.d.b, 1568.1.c.a)
    nevertheless contains a weight-one form; recheck.

## 1. Our characters in Do's alphabet
- `ψ_E`: the character of `32a2` on `ℚ(i)` (primary generator).
- `Φ₁(α) = w^{e(α)} ᾱ` and `Φ₂(β) = w^{8 log₄ β} β²` (S69), where `w = e(1/24)`.
- `P = Φ₁∘N₁ · Φ₂∘N₂`, from S69 `PsiLSeries`.
- `M = ψ_E∘N₁ · ψ_ρ²∘N₂`, from S68.
- **`ν := Φ₁ / ψ̄_E` is a finite-order character of `ℚ(i)`.**
  - Its values are `ν(α) = w^{e(α) + 6k}`, where `iᵏα` is primary. They lie in `μ₈`.
  - `ν|_ℤ = χ₁₂`, and `ν ≠ ν^c`. *(exact)*
  - So `θ_ν` is a weight-one dihedral form with nebentypus `χ₋₄χ₁₂ = χ₋₃`, and
    `Φ₁ = ν · ψ̄_E`.

## 2. `M`: the unconjugated side of `(27a3, 27a3, 32a2)`
- Take `K₁ = ℚ(ω)`, `ψ₁ = ψ₁′ = ψ_ρ`, `K₂ = ℚ(i)` and `ψ₂ = ψ_E`, with weights `(2, 2, 2)`.
  - The unconjugated side `(ψ_ρψ_ρ)~ψ̃_E` is `M`.
  - The conjugated side `(ψ_ρψ̄_ρ)~ψ̃_E = N·ψ̃_E` has
    `L = L(32a2, s−1) · L(32a2 ⊗ χ₋₃, s−1)`. Both curves have analytic rank 0 (conductors 32 and
    288). *(PARI)*
- `M` has conductor `864²`, root number `−1` and order 1 at the centre. *(PARI)*
  - **This upgrades `M`'s functional equation from a named input (§4.1 of the wrap-up) to a PARI
    check.**
  - The Arb certificate `L′(M, 2) = 5.68566690522 ± 2·10⁻¹²` used exactly this conductor.
- **Signs.**
  - The weights are balanced, so `ε_∞ = −1 = ε(M) · (+1)(+1)`, and the finite signs multiply to
    `+1`.
  - By Prasad (1990), `ε₂ = +1` because `27a3` has good reduction at 2, and `ε₃ = +1` because `32a2`
    has good reduction at 3.
  - So `Σ = {∞}`: the cycle is the classical Gross–Kudla–Schoen cycle on modular curves, as in
    CS-GKS-TRIPLE C2.
- **What Do adds for `M`.** `M` is the *unconjugated* side. Per the scan, Do constructs that Euler
  system but applies only the conjugated one, and the Selmer group it controls is the
  anticyclotomic `Sel_{∅,0,0,∅}`, not Bloch–Kato's. A comparison is needed. *(by hand; recheck)*

## 3. `P`: four presentations as a conjugated side
Every presentation keeps `ψ₂ = Φ₂` (so `θ_{ψ₂} = f₂ = η(2z)³η(6z)³`, weight 3, nebentypus `χ₋₃`)
and `K₁ = ℚ(i)`. The choice is how to write `Φ₁ = ψ₁ · ψ₁′^c`.

The trace identities at all `p ≡ 1 (12)` below 700 are asserted (25 and 27 primes):
- `a_p(32a2) a_p(θ_ν) a_p(f₂) = tr_P + tr_Q`;
- `a_p(32a2) a_p(θ_{νψ̄_E²}) a_p(f₂) = p·tr_P + tr_{Q₃}`.

| Triple `(θ_{ψ₁′}, θ_{ψ₁}, f₂)` | Weights | `ε_∞` | Partner (unconjugated side) | `ε(partner)`, order | Finite signs |
|---|---|---|---|---|---|
| `(32a2, θ_ν, f₂)` | (2,1,3) | +1 | `Q = (νψ_E)~Φ̃₂`, cond `72²` | `+1`, 0 | **−1** |
| `(32a2⊗λ, θ_{νλ}, f₂)` | (2,1,3) | +1 | `Q_λ = Q·λ̃²`, cond `2¹²3⁴` | `−1`, 1 | +1 |
| `(32a2, θ_{νψ̄_E²}, f₂)` | (2,3,3) | −1 | `Q₃ = (νψ̄_E³)~Φ̃₂`, cond `72²` | `−1`, 1 | **−1** |
| **`(y² = x³ + 2x, θ_{νψ̄_E²λ}, f₂)`** | **(2,3,3)** | **−1** | `Q₃λ̃²`, cond `2¹²3⁴` | **`+1`, 0** | **+1** |

Notes on the table:
- `ε(P) = −1` with order 1 throughout. *(PARI, calibrated: conductor `144²`, as in S69 Lean.)*
- `λ` is a ring class character of `ℚ(i)` of conductor 8, of order 4: component `(1, 0)` of the ray
  class group `[4, 2]`. It is trivial on `ℤ`.
- **The twist `ψ₁′ ↦ ψ₁′λ`, `ψ₁ ↦ ψ₁λ` keeps `P` and both nebentypus conditions, and multiplies the
  partner by `λ²∘N₁`.**
- `θ_{ψ̄_Eλ}` has rational coefficients, and it is the curve `y² = x³ + 2x`. That curve has
  conductor 256 and rank 0, and is a quartic twist of `32a2`. *(PARI; scratch check, `aₚ` for
  `p < 400`)*
- Twists by ring class characters of odd conductor (5, 7, 9, 11, 13, 15) never change the partner's
  sign. Those of 2-power conductor (8, 16) always do. *(PARI, scratch search)*

### 3.1 The balanced triple `T_λ`
- **Definition.** `T_λ = (E₂₅₆ : y² = x³ + 2x, g₃ = θ_{νψ̄_E²λ}, f₂ = η(2z)³η(6z)³)`.
- **Weights** `(2, 3, 3)` are balanced, since `3 < 2 + 3`. So `ε_∞ = −1`.
- **Self-duality.** `neb E₂₅₆ = 1`, and `neb g₃ · neb f₂ = χ₋₃ · χ₋₃ = 1`. *(by hand: `λ|_ℤ = 1`,
  `ν|_ℤ = χ₁₂`)*
- **Local signs.**
  - `E₂₅₆` is unramified at 3, so by Prasad `ε₃ = +1`.
  - The finite product is `+1`, so `ε₂ = +1`.
  - Hence `Σ = {∞}`, and the coherent algebra is `M₂(ℚ)`.
- **`L(T_λ, s) = L(P, s − 1) · L(Q₃λ̃², s)`.** It vanishes to order exactly 1 at the centre, and all
  of that order is `P`'s:
  - `Λ(P, 2) = 0` in Lean;
  - `L′(P, 2) ≠ 0` is certified by Arb;
  - `L(Q₃λ̃², 3) ≠ 0` comes from PARI.
- **So `P` is the conjugated side of a balanced triple whose only vanishing is `P`'s.**
  - The sign sits at `∞` alone.
  - All weights are `≥ 2`, which removes the weight-one obstruction of the first presentation.
  - The finite local signs are `+1`.
  - This is the situation in which Do's diagonal classes (Darmon–Rotger, balanced region) live on
    Kuga–Sato varieties over modular curves: `W₀ × W₁ × W₁`, the generalized Gross–Kudla–Schoen
    cycle.

### 3.2 What this gives, and what it does not yet
- **If Do's remaining hypotheses hold for `T_λ`** (to check: §0 list, the conductor condition at 2,
  big image, and the Selmer local conditions):
  - a non-torsion diagonal class gives `dim Sel_BK(P) = 1`;
  - that is the upper-bound half of Beilinson–Bloch/Bloch–Kato for `P`.
- **Non-torsion** of that class is the open step.
  - Darmon–Rotger's `p`-adic Gross–Zagier formula expresses its `p`-adic Abel–Jacobi image as a
    Garrett–Rankin `p`-adic `L`-value outside the interpolation range.
  - Over `ℂ`, a height formula in weights `(2, 3, 3)` is conjectural: Gross–Kudla in higher weight;
    Yuan–Zhang–Zhang is parallel weight 2.
- **Two cycles for one motive.** `T_λ` gives a modular-curve cycle for `P`. `C₁₂`'s own
  Gross–Kudla–Schoen cycle (CS-GKS-TRIPLE) is another, on a non-Shimura curve. In rank 1,
  Beilinson–Bloch predicts their Abel–Jacobi images in `J(P)` are `ℚ`-proportional. This is a third
  route to the comparison of trajectory 3, after the generalized Heegner cycle of `(f₂, ℚ(i))`.
- **Caveat (review F3).** `L(P) = L(ψ)` is Weil's Jacobi-sum theorem, used here as a named input.
  Lean has `L(ψ) = L_RS`. The PARI identification checks `ψ` against PARI's character at 78 further
  prime ideals, numerically.

## 4. Against Do's Theorem 6.8.1 (PDF §§6.5–6.8 read, 2 Dec 2026)

**What the theorem says.**
- Theorem 6.8.1: take `χ` as in Assumption 6.2, with:
  - (1) `∏_{p | N} ε_p = 1`;
  - (2) `p > k₁′`;
  - (3) `p ∤ 6h_{K₀}`;
  - (4) "the sign of the functional equation of `χ` is `+1`".
- If `(k₁′, k₁, k₂)` are the sides of a triangle, then `dim Sel_BK(K₀, V_χ) ≥ 1`.
- **This is a lower bound.**
- Remark 6.8.2: if the *bottom* class `ᶜz_χ ∈ Sel_BK(K₀, V_χ)` is non-torsion, the dimension is
  exactly 1.

**How the proof gets non-torsion.**
- It uses the reciprocity law of Thm 6.1.1, after Bertolini–Seveso–Venerucci 2022.
- It uses the factorisation of Prop. 6.6.6:
  `(𝓛_p^g(f, g, h))² = w · 𝓛^{K₀}_{Katz}(ψ-branch) · 𝓛^{K₀}_{Katz}(χ-branch)`.
- **The ψ-branch is made a unit** by the twist `(ψ₁, ψ₁′) ↦ (ψ₁φ, ψ₁′φ)` with `φ` a ring class
  character, via Burungale–He–Tian–Ye (Thm 1.4). This is the same move as our `λ` (§3).
- **The χ-branch must be non-zero in the Iwasawa algebra.** For that, the χ-family needs sign `+1`
  at its classical points in the g-unbalanced range `k₁ ≥ k₁′ + k₂`. That is the content of
  condition (4) as the proof uses it.

**Our `T_λ` against the hypotheses.**

| Hypothesis | `T_λ`, weights `(k₁′, k₁, k₂) = (2, 3, 3)`, `p ≡ 1 (12)`, `p ≥ 13` | Status |
|---|---|---|
| 6.2(1)–(3): shapes and types | `ψ₁′ = ψ̄_Eλ`, `ψ₁ = νψ̄_E²λ` on `ℚ(i)`; `ψ₂ = Φ₂` on `ℚ(ω)` | exact |
| 6.2(4): self-duality | both nebentypus conditions | by hand (§3.1) |
| 6.2(5): `ψ₁(𝔭₁) ≢ ψ₁(𝔭̄₁) mod 𝔓` | `ψ₁(𝔭̄₁) ≡ 0` and `ψ₁(𝔭₁) ≢ 0 mod 𝔭₁`, since the weight is `≥ 2` (ordinary CM) | by hand |
| Triangle | `3 < 2 + 3` | exact |
| (1) `∏ε_p = 1` | `+1`, with `ε₃ = +1` (Prasad) and `ε₂ = +1` | PARI + Prasad |
| (2), (3) | `p > 2`; `h_{K₀} = 1`, `p ≥ 13` | exact |
| (4) χ-branch sign | the χ-member at `k₁` is `(νψ̄_E^{k₁−2})~Φ̃₂` (`λ` cancels). Its sign is `+1` with `L ≠ 0` for `k₁ ≡ 3 (4)`, `k₁ ≥ 7` (checked at 7, 11, 15), and `−1` for `k₁ ≡ 1 (4)`. The family's classical points have `k₁ ≡ 3 (mod p − 1)` and `4 | p − 1`, so they all lie on the `+1` side | PARI (script, last section) |
| Lemma 6.6.2 (congruence ideal of `θ_{ξ₁}(S₁)`) | (i) `ξ̄₁⁻` conductor at split primes only: the conductor of `ψ₁` is `(1+i)¹²·3`, with 2 ramified and 3 inert in `ℚ(i)`. Do's own example 6.5.1(2) has the same feature at a ramified prime | **open** |
| Intro: `p ∤ N(𝔣₁′𝔣₁)·disc·N(𝔣₂)·disc` | conductors are supported at 2 and 3 | exact |

Here `g₃ = θ_{νψ̄_E²λ}` has level `2304 = 2⁸3²` and nebentypus `χ₋₃`, and `E₂₅₆` has level 256
(PARI, from the gchar conductors; `θ_{Φ₁}` comes out at level 144 as a check).

**Conclusion.**
- If the Lemma 6.6.2 condition holds or is not needed, Do's Theorem 6.8.1 gives
  **`dim Sel_BK(K₀, V_P) ≥ 1`**. By Shapiro, this is the Bloch–Kato Selmer group of `P` over `ℚ`.
- That is the Selmer-group form of the lower bound we have so far only on the cycle side (`C₁₂`'s
  Gross–Kudla–Schoen point, certified to order 1000).

**The non-torsion class that is still needed (the upper bound).**
- `dim Sel_BK = 1` needs the bottom class `ᶜz_χ`, the class of the generalized Gross–Kudla–Schoen
  cycle of `T_λ`, to be non-torsion.
- By the balanced reciprocity law, `log_BK res_{𝒫₃}(ᶜz_χ)` equals the value of the g-unbalanced
  Garrett–Rankin `p`-adic `L`-function at the balanced point:
  `𝓛_p^g(E₂₅₆, g₃, f₂)(2, 3, 3) ≠ 0 ⟹ ᶜz_χ` non-torsion.
- That value is a `p`-adic iterated integral (Darmon–Rotger):
  `⟨η_{g₃}, e_ord(d⁻¹ E₂₅₆^{[p]} × f₂)⟩` at `t = 0`.
  - It can be computed with Lauder's overconvergent algorithm, at level 2304 and weight 3
    (`dim S₃(2304, χ₋₃)` is several hundred), for one `p ≡ 1 (12)`, say `p = 13`.
  - This is a substantial but finite computation. It is the next stage, not done here.
- **Done at `p = 13` (2 Dec 2026), see `CS-PADIC.md`.** The two Katz branches at `l = p + 2 = 15`
  are 13-adic units (`N_χ = 1/2835`, `N_ψ = 289/430080`), so `𝓛_p^g(2,3,3) ≠ 0` under `CS-PADIC` §5.
- **A cheaper route through CM.** Prop. 6.6.6 writes the same value as a product of two Katz
  `p`-adic `L`-values of `K₀` (of `ψ`- and `χ`-type). The `χ` value sits at `P`'s own point, outside
  the interpolation range. It is a `p`-adic analogue of `L′(P, 2)`, and `P` is a Jacobi-sum
  character of `ℚ(ζ₁₂)`. Gross–Koblitz and Coleman's work on Fermat curves give `p`-adic periods
  there.
  - Whether a closed form exists is a question for the next stage. It is the `p`-adic twin of our
    `₃F₂(1)` harmonic-volume formula, and the natural tool is Asakura's `p`-adic hypergeometric
    functions.

## 5. To check in the PDF (Do, arXiv:2610.28196) — items 2–3 now answered in §4
1. The labelling `(ψ₁′, ψ₁, ψ₂)` and which side is `χ`, including the `N^t` shift for `(2,3,3)`.
2. The exact sign/conductor hypothesis of §6.2: is "finite local signs `+1`" enough when all three
   levels are even (`256`, level of `g₃`, `12`)?
3. Whether Theorems B and D, and the rank-1 Theorem 6.8.1, cover the weights `(2, 3, 3)` with
   `ψ₂ = Φ₂` of weight 3.
4. The Selmer local conditions (`{∅,0,∅,0}` against Bloch–Kato) on the conjugated side.
5. The big-image and non-Eisenstein conditions at a prime `p ≡ 1 (12)`, `p ≥ 13`.
