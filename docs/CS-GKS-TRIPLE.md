# Construction sheet: a cycle for the first forced zero, `H³(E_i × E_ρ²)` over ℚ

1 Dec 2026. S68, step C2 (`docs/S68-BEILINSON-BLOCH.md` §5). This sheet comes after the mixed sign law
was derived (`Zeta12/MixedSignLocal.lean`, 8fd5633). Purpose: say what the cycle is, what the libraries
have, and what would have to be brought up to speed.

## Objects

- `E_i : y² = x³ − x` (32a2) and `E_ρ : y² + y = x³` (27a3). Over ℚ both have rank 0 (Lean:
  `finrank_point_curve32a`, S52 `Rank27`).
- `X = E_i × E_ρ × E_ρ`. The forced zero is the mixed piece `(j,l) = (1,2)`:
  `M = f_{ψ_i} ⊗ f_{ψ_ρ²} ⊂ H¹(E_i) ⊗ Sym²H¹(E_ρ) ⊂ H³(X)`, with `w(M) = −1`
  (`forcedZeros_triple`, derived in `rootNumberLocal_eq_bbSignMixed`). Numerically `L′(M, 2) ≈ 5.6857`.
- Triple-product factorisation. For a CM curve, `Sym²H¹(E_ρ) = Ind ψ_ρ² ⊕ χ₋₃(−1)`, so
  `H¹(E_i) ⊗ H¹(E_ρ) ⊗ H¹(E_ρ) = M ⊕ (E_i ⊗ χ₋₃)(−1) ⊕ E_i(−1)` and

  `L(E_i ⊗ E_ρ ⊗ E_ρ, s) = L(M, s) · L(E_i ⊗ χ₋₃, s − 1) · L(E_i, s − 1)`.

  The two other factors are the curves `y² = x³ − 9x` (288) and 32a2 at their centres. Both have
  rank 0 in Lean (`Rank288`, `Rank32`), and root number `+1`. So the global triple-product sign is
  `−1`, carried entirely by `M`, and `L′(triple, 2) = L′(M, 2) · L(288, 1) · L(32a2, 1)`.
- **The cycle: Gross–Kudla–Schoen.** The local triple-product signs at 2 and 3 are `+1`: at 2 the
  `E_ρ` components are unramified principal series, and at 3 the `E_i` component is. In each case
  Prasad's dichotomy (1990) gives `+1` when one of the three representations is a principal series.
  So the set of places with local sign `−1` is `{∞}`, and Gross–Kudla place the cycle on a product
  of modular curves.

  Construction: take `C = X₀(864)`, `864 = lcm(32, 27)`, with base point the cusp `∞`, and the
  modular parametrisations `φ_i : C → E_i`, `φ_ρ : C → E_ρ`. The modified diagonal is

  `Δ_GKS = Δ₁₂₃ − Δ₁₂ − Δ₁₃ − Δ₂₃ + Δ₁ + Δ₂ + Δ₃ ∈ Z₁(C³)`,

  where `Δ₁₂ = {(x, x, ∞)}` and `Δ₁ = {(x, ∞, ∞)}`. The cycle on `X` is
  `Z = (φ_i × φ_ρ × φ_ρ)_* Δ_GKS ∈ CH²(X)`, projected to the `M`-isotypic part.
- **The expectations, as theorems of others:**
  - `Δ_GKS` is homologically trivial (Gross–Schoen 1995).
  - Its height is `L′(1/2)` times local factors: Gross–Kudla (1992) formulated this, and
    Yuan–Zhang–Zhang proved it ("Triple product L-series and Gross–Kudla–Schoen cycles"). So
    `L′(M, 2) ≠ 0` would make `Z` non-torsion modulo rational equivalence.

## The Picard test: `C₀ : y³ = x⁴ + 1` (done 1 Dec 2026)

`scripts/numerics/zeta12_picard_curve.py` (exact point counts, every prime `5 ≤ p < 200`) shows that
`Jac(C₀)`, with `C₀ : y³ = x⁴ + 1`, is a twist of `E_ρ` (`y² = x³ − 1`) times a surface with the traces
of two copies of a quartic twist of `E_i`. Geometrically, `Jac(C₀) ~ E_ρ × E_i²`.

`C₀` is the case `t = 0` of Laga–Shnidman's bielliptic Picard family `C_t : y³ = x⁴ + 2tx² + 1`
(arXiv:2312.12965). They prove:

- `κ(C_t)` is torsion in `CH₁(J_t)` exactly when `Q_t` is torsion, where `Q_t = (4(t² − 1), 8t(t² − 1))`
  lies on `E_t : y² = x³ + 64(t² − 1)²` (Thm 1.1, Cor 1.2).
- `h³(J_t)^{μ₆} ≅ h¹(E_t)(−1)`.

The point and curve are in the form of their general `(a, b)` formula, which we checked by algebra. At
`t = 0`, `Q₀ = (−4, 0)` is 2-torsion, so `κ(C₀)` is torsion.

**What we did with our own machinery.**

1. **Symmetry kills the class.**
   - `σ(x, y) = (ix, ρy)` acts on `x^m dx/y^n` by `i^{m+1}ρ^{−n}`. So `H¹(C₀) ⊗ ℂ` is the sum of the
     six characters `(a, b) ∈ ℤ/4 × ℤ/3` with `a, b ≠ 0`.
   - In `∧³H¹ = H³(Jac)` no triple of distinct characters sums to zero, so `(∧³H¹)^{μ₁₂} = 0`.
   - Under the family symmetry `μ₆ = ⟨σ²⟩` exactly two triples survive, `{(1,b), (2,b), (3,b)}`
     for `b = 1, 2`. These are the lines `det V_b`, of Hodge types `(2,1)` and `(1,2)`, and `σ`
     acts on them by `i⁶ = −1`.
   - `H¹` has no invariants, so the counts hold for `H³_prim` too.
   - The full cube `H¹^{⊗3}` has 12 invariant monomials: the vanishing is a property of the
     alternating cube.
   - Laga–Shnidman's criterion (*Vanishing criteria for Ceresa cycles*, Compositio 2025) says that
     `H³_prim(J)^{Aut} = 0` makes the Ceresa class vanish in `CH ⊗ ℚ`. With it, the first count
     gives torsion at `t = 0`.
   - Lean: `Zeta12/PicardInvariants.lean` (`invUnder_one`, `invUnder_two`, `hodge_invUnder_two`,
     `sum_invUnder_two`, `h1_invUnder_two`, `card_tensor_invariants`, `sigma_preserves`,
     `tau_preserves`).
2. **The `μ₆` piece is `h¹(36a1)(−1)`, checked exactly.**
   - For `p ≡ 1 (mod 3)`, `det(Frob | V_b)` comes in `ℤ[ρ]` from character sums over `𝔽_p, 𝔽_{p²},
     𝔽_{p³}` and Newton's identities. It satisfies `det V₁ + det V₂ = p · a_p(y² = x³ + 1)`, with
     `det V₁ = p·π`, `N(π) = p`, for every prime `p < 110`.
   - For `p ≡ 2 (mod 3)` Frobenius swaps `V₁, V₂` and `a_p = 0`.
   - 36a1 has root number `+1`, rank 0 (2-descent) and torsion `ℤ/6`, all exact in PARI. So **no
     zero is forced in the piece the Ceresa class sees**, matching the torsion theorem.
   - Script: `scripts/numerics/zeta12_picard_ceresa.py`.
3. **The family, the same identification for `t = 2, …, 5`** (exact Frobenius check at
   `p ≡ 1 mod 3`, `p < 62`):

   | `t` | `E_t` | root number | rank | `Q_t` |
   |---|---|---|---|---|
   | 2 | `y² = x³ + 576` | `−1` | 1 | infinite order |
   | 3 | `y² = x³ + 4096 ≅ x³ + 1` | `+1` | 0 | order 6 |
   | 4 | `y² = x³ + 14400` | `+1` | 2 | infinite order |
   | 5 | `y² = x³ + 36864` | `−1` | 1 | infinite order |

   The sign forces a zero at `t = 2, 5`, and there `κ(C_t)` has infinite order. At `t = 4` the sign
   is `+1` yet the rank is 2 and `κ` has infinite order. **Signs detect zeros of odd order only**: a
   framework built on root numbers predicts cycles where the sign is `−1` and is silent at even
   order. This is the standard limitation, now seen in our own family.

**Conclusion of the test.** The framework, meaning our symmetry counts plus the local-sign
machinery, agrees with the proved theorem at every point we checked. The one classical input is
Laga–Shnidman's criterion turning `(∧³H¹)^{Aut} = 0` into torsion, a statement about Chow motives
with group actions.

Related, for orientation:
- Qiu–Zhang (Tunisian J. Math. 2024): vanishing of the Gross–Schoen cycle from invariant counts of
  the same kind.
- Lilienfeldt–Shnidman, "Experiments with Ceresa classes of cyclic Fermat quotients": a
  computational study consistent with Beilinson–Bloch.
- Bloch (Crelle 350, 1984): the Ceresa cycle of the Fermat quartic, where Beilinson–Bloch began.

## C2d: the cyclic quotients of `F₁₂` (done 1 Dec 2026)

Which curves can carry a cycle for `M`? A cycle canonically attached to a curve sees only the part of
`∧³H¹` that is invariant under the automorphisms. For a curve `y¹² = xᵃ(1 − x)ᵇ` with a base point
fixed by `μ₁₂`, that part is spanned by the triples of characters `{u₁, u₂, u₃}` with
`u₁ + u₂ + u₃ ≡ 0 (mod 12)`. Each triple carries the Hecke character `∏ −J(χ^{uᵢa}, χ^{uᵢb})` of
`ℚ(ζ₁₂)`, whose infinity type is its vector of Hodge counts over the four embeddings. `M` has the
Galois orbit of `(3, 1, 2, 0)`.

- **The six curves.** Up to isomorphism there are six curves `C^12_{a,b}` (Lean `classification`):
  `(1,1)` (genus 5, hyperelliptic), `(1,2)` (genus 4), `(1,3)` (the Picard curve), `(1,4)` (genus 4),
  `(1,5)` (genus 3) and `(1,11)` (genus 0).
- **Only `(1,2)` has `M`'s infinity type.** Its invariant triples are exactly one Galois orbit of
  four, `{1,2,9}, {2,3,7}, {3,10,11}, {5,9,10}`, all of `M`'s infinity type, and no other curve has
  one (Lean `inv3_one_two`, `hlist_one_two`, `no_other_M_type`).
  - Geometrically `Jac(C^12_{1,2}) ~ E_i × E_ρ × A` with `A ~ E_ρ²`: `u = 3, 9` give `E_i`,
    `u = 2, 10` give `E_ρ`, and `u = 1, 5, 7, 11` (CM type `{1, 7}`) give `A`. The triple
    `{1, 2, 9}` takes one character from each.
  - So the invariant part lies in `H¹(A) ⊗ H¹(E_ρ) ⊗ H¹(E_i)`: three factors, as a triple product
    must have.
  - The quotient maps `y ↦ y³` and `y ↦ y²` are `C → (y⁴ = x(1 − x)²)` (genus 1, CM by `ℚ(i)`) and
    `C → (y⁶ = x(1 − x)²)` (genus 1, CM by `ℚ(ρ)`).
- **The `(1,2)` piece is a relative of `M`, not `M`.** Its Frobenius traces at `p ≡ 1 (mod 12)`
  differ from `a_p(32a2)(a_p(27a3)² − 2p)` (at `p = 13`: `−88` against `−6`). They match no product
  of quartic and sextic twists of `E_i`, `E_ρ` either. The factor from `A` is a `ψ_ρ`-type character
  of `ℚ(ζ₁₂)` twisted by a finite character that does not descend. No cyclic quotient of `F₁₂`
  carries `M` itself. The same holds for `F₂₄` and `F₃₆`: their only orbits of `M`'s infinity type
  are `P` pulled back (`zeta12_fermat_quotients_n.py`).
- **Its sign is `−1`.**
  - PARI identifies the Hecke character of the piece (`gcharidentify` from 40 primes, checked on 46
    more). Its conductor is `𝔭₂²𝔭₃` (norm 144).
  - The functional equation holds to `2⁻¹³¹` with **root number `−1`**, `L(P, 2) = 0` and
    `L′ ≈ 2.630` (unitary normalisation, centre `1/2`).
  - These are floating-point values, printed by `zeta12_fermat_quotients.py --signs` and not
    asserted.
  - Cross-check: the same pipeline gives `L(1/2) = 0.7239`, conductor norm 4, sign `+1` for a piece
    on `C^12_{1,1}`. That matches Lilienfeldt–Shnidman's `L(M^{12}, 2) ≈ 0.724` (Prop. 4.2).
  - **Derived exactly (1 Dec 2026, `zeta12_root_number_local.py`), replacing PARI's value.**
    - The Hecke character `ψ` of `P` is read off our own Jacobi sums
      `ψ(𝔭) = α₁α₂α₉`, `α_u = −J(χ^u, χ^{2u})`, at every `p ≡ 1 (mod 12)` below 1200.
      - Its infinity type is `(m₁, m₅, m₇, m₁₁) = (2, 0, 3, 1)`: the valuations of `ψ(𝔭)` at the
        conjugates of `𝔭`.
      - Its finite part `χ_f(π) = ψ(𝔭)/∏σ_t(π)^{m_t}` is the unique character of `(O/12)^×`
        matching all the primes and the units `ζ`, `ζ − 1`. Its conductor is `𝔣 = 𝔭₂²𝔭₃ = (2)𝔭₃`.
    - Tate's global constant (`K = ℚ(ζ₁₂)` has class number 1) is
      `W = W_∞ · χ_u(γ) · τ/√N𝔣`, with `(γ) = 𝔣𝔡` and `τ = Σ_{x ∈ (O/𝔣)^×} χ_f(x) e(Tr(x/γ))`.
      - Here `𝔡 = 𝔭₂²𝔭₃`, so `𝔣𝔡 = (12)` and `γ = 12`. Since `12` is rational and positive, the
        unitary infinity part gives `χ_u(12) = 1`.
      - `τ = −12` exactly in `ℤ[ζ₂₄]`.
      - The unitary weights at the two complex places are `ℓ = 1, −3`, so `W_∞ = i^{±4} = 1`.
      - So `W(P) = −1`, and the value does not depend on the convention (`χ` or `χ̄`, `±i`).
      - `W(Ind_K^ℚ ψ) = W(ψ)`, because the λ-factor of `K/ℚ` is 1.
    - **Local factors.** The idempotents `3, −2` split `O/𝔣` and give `τ = τ₂τ₃`.
      - At 2, `τ₂ = 4`: `χ_f` is wild there, of order 6 on `(O/2)^×`, so `W₂ = +1`.
      - At 3, `τ₃ = −3`: `χ_f` is tame there, quartic on `𝔽₉^×` and trivial on `𝔽₃^×`, so
        `W₃ = −1`. This is a pure Gauss sum: Stickelberger's evaluation (Berndt–Evans–Williams,
        Thm 11.6.3, with `3 ≡ −1 mod 4`) gives `(−1)^{(3+1)/4}·3 = −3`.
      - **The sign of `P` lives at 3**, for these additive characters.
    - Checks:
      - the `γ`-independence `τ(12ε) = χ_f(ε)τ(12)` holds for `ε = ζ, ζ − 1, −1`;
      - six further Jacobi-sum characters agree with `lfunrootres` (`--pari`, printed): the `(3,0)`
        triple of `C₁₂` (`−1`, also with `γ = 12`), `α₁`, `α₂`, `α₃`, `C^12_{1,1}` `(1,3,8)` (`+1`),
        and the `ψ_ρ³` orbit of `C^12_{1,4}` (`−1`, conductor `𝔭₃`, `τ = 3`).
    - **In Lean** (`TauTrack/Zeta12/RootNumberLocal.lean`, standard axioms):
      - `O/2 = 𝔽₂[t]/(t⁴ + t² + 1)` and `O/𝔭₃ = 𝔽₉` are written as explicit finite rings, with
        `χ₂`, `χ₃` as tables. The script checks that `χ₂ ⊗ χ₃` is the fitted `χ_f` on all of
        `(O/12)^×`.
      - `chi_unique`: a character of `(O/2)^× × 𝔽₉^×` with the unit values forced by the infinity
        type, `χ(ζ) = ζ₁₂²` and `χ(ζ − 1) = ζ₁₂` (`unit_zeta`, `unit_zeta_sub_one` in `ℤ[ζ₁₂]`),
        that is non-trivial on `1 + 𝔭₂` is `χ₂ ⊗ χ₃`.
        - The units generate a subgroup of index 2. The other extension has order 3 at 2, so its
          conductor is only `𝔭₂𝔭₃`.
        - **So `W(P)` depends only on the infinity type `(2, 0, 3, 1)` and the conductor `𝔭₂²𝔭₃`.**
      - `gauss2_eq` (`τ₂ = 4`), `gauss3_eq` (`τ₃ = −3`), `gauss_eq_mul`, `gauss_eq` (`τ = −12`):
        these hold in any commutative ring with `z⁸ − z⁴ + 1 = 0`, and also for `χ̄`
        (`gauss2_bar_eq`, `gauss3_bar_eq`).
    - **Connected up in Lean (1 Dec 2026)**: `TauTrack/Zeta12/JacobiHecke.lean`, `TateGlobal.lean`,
      standard axioms. Data from `scripts/numerics/zeta12_jacobi_hecke.py`.
      - **Jacobi sums = Hecke character.**
        - `resChar` is the 12th power residue symbol at `𝔭 = (p, ζ − r)`, as a Mathlib
          `MulChar (ZMod p) R`.
        - `alpha` is built from Mathlib's `jacobiSum`.
        - `psi13`, …, `psi277`: at all twelve split primes `p < 300`,
          `α₁α₂α₉ = χ_f(π)·σ₁(π)²σ₇(π)³σ₁₁(π)`, with `χ_f` from the `RootNumberLocal` tables. Also
          `(π) = 𝔭`, by `π(r) = 0` and `N(π) = p`.
        - The general statement is Weil's theorem; it is not formalised.
      - **`chi_unique_jacobi`.** The unit values and the Jacobi sum at `13` determine `χ_f`.
        - `π₁₃ = 1 + ζ² + ζ³` lies outside the index-2 subgroup that the units reach.
        - So the conductor `𝔭₂²𝔭₃` is now a consequence and no longer an input.
      - **The product formula on units.** `χ_f(ε)·∏σ_t(ε)^{m_t} = 1` for `ε = ζ, ζ − 1`. This is
        `ψ` being trivial on `K^×`, and it is why `W` does not depend on `γ`.
      - **The additive character.**
        - `Tr = 4c₀ + 2c₂`.
        - `e(Tr(x/12))` is trivial on `𝔣 = 2(1 + ζ²)O` and non-trivial on `(2)` and on `𝔭₂𝔭₃`.
        - Here `𝔭₂ = (1 + ζ + ζ²)` and `𝔭₃ = (1 + ζ²)`, with norms `4` and `9`.
        - So `γ = 12` is admissible at 2 and 3.
      - **The global Gauss sum.** `τ = ∑_{(O/𝔣)^×} χ_f(x)e(Tr(x/12)) = −12` over the CRT lifts
        `3x̃₂ − 2x̃₃`, also for `χ̄`.
      - **Tate's formula** (`tateW_eq`). Over `ℂ` with `w = e^{2πi/24}`:
        `W = W_∞χ_u(12)τ/√144 = −1` for `s = ±i` and for `χ`, `χ̄`.
      - Not in Lean:
        - that this `W` is the sign of `Λ(ψ, s) = WΛ(ψ̄, 4 − s)`. Hecke and Tate prove this; Mathlib
          has `NumberField.HeckeCharacter.LFunction` as an Euler product (2026), but no functional
          equation;
        - Weil's theorem at every prime;
        - `L(P, s) = L(ψ, s)`.
    - **The split: Gaussian × Eisenstein (1 Dec 2026)** (`scripts/numerics/zeta12_rankin_split.py`,
      exact in `ℤ[ζ₂₄]`). This follows the author's pointer to counting ideals by eta quotients and
      Eisenstein lattice norms.
      - `K = ℚ(i)ℚ(ρ)`, and the infinity type splits:
        `π^T = σ₁(π)²σ₇(π)³σ₁₁(π) = \overline{N₁π}·(N₂π)²`, with `N₁ = N_{K/ℚ(i)}` and
        `N₂ = N_{K/ℚ(ρ)}`.
      - The finite part splits too: `ψ(𝔭) = Φ₁(N₁𝔭)·Φ₂(N₂𝔭)` at all 49 split primes below 1300. Here:
        - `Φ₁((α)) = ω₁(α)ᾱ`, with `α ≡ 1 mod (2 + 2i)` and `ω₁((1 + i)ᵏ mod 3) = ζ₈ᵏ`. This is a
          character of `𝔽₉^×` of order 8, and the level is `288`.
        - `Φ₂((β)) = ω₂(β)β²`, with `ω₂` the character of `(ℤ[ρ]/2)^× = 𝔽₄^×` with `ω₂(ρ) = ρ`. No
          normalisation is needed, since `ω₂(u)u² = 1` on units, and the level is `12`.
        - `ω₁ζ₈^{4k}`, the twist by `χ₋₃∘N`, also works; it gives the same L-function.
      - By Mackey, `Ind_K^ℚ ψ = Ind Φ₁ ⊗ Ind Φ₂`. So **`L(P, s) = L(f₁ ⊗ f₂, s)`, a Rankin–Selberg
        L-function of two CM theta series** with harmonic weights `ᾱ` and `β²`, whose unit groups
        are finite.
      - **`f₂ = η(2z)³η(6z)³`**, Dedekind's eta quotient in `S₃(Γ₀(12), χ₋₃)`, checked to `q³⁰⁰`.
        Its Sturm bound is `6`.
      - `f₁` has weight 2 and coefficients in `ℚ(√−2)`: `a₁₃ = 4`, `a₃₇ = 2`, `a₅ = 3√−2`,
        `a₁₇ = −3√−2`.
      - **This gives a route to the functional equation that avoids the infinite unit group of `K`.**
        Extend the corpus's `RankinSelberg/` (unfolding and kernels, `Λ(1 − s) = Λ(s)` at levels 1
        and 11) to the pair (`f₁`, level 288, weight 2; `f₂`, level 12, weight 3). This needs a
        weight-one non-holomorphic Eisenstein series, a lattice sum in the sense of S41/S42
        `EpsteinFE`, `PlanarEpstein`.
      - Not in Lean: the fit of `ψ` from the Jacobi sums, the conductor, and Tate's global formula
        itself.
- **Automorphisms.**
  - No permutation of `(1, 2, 9)` is a unit multiple of it, so no Möbius map of the branch points
    lifts.
  - The branching signature is `(12, 6, 4)`. If, as I recall Singerman's 1972 list, the triangle
    group `(4, 6, 12)` is maximal, then `Aut(C^12_{1,2}) = μ₁₂`. The list has not been checked
    against the source.
  - Granting that, the piece is the whole of `(∧³H¹)^{Aut}`, and the Gross–Kudla–Schoen cycle at
    `e = (0, 0)` is the canonical cycle there. Beilinson–Bloch then predicts a non-torsion class in
    the `P`-part of `CH²`.
  - That this class is the Gross–Kudla–Schoen cycle itself is the natural expectation. It is not
    implied by Beilinson–Bloch alone.
- **The other pieces.**
  - `C^12_{1,1}` has a mirror-type orbit (sign `+1`) but is hyperelliptic, so its cycle is torsion
    anyway.
  - `C^12_{1,4}` has a `ψ_ρ³`-type pair `{1,4,7}, {5,8,11}`, a relative of Schoen's `η(3z)⁸`. Its
    base change to `ℚ(ζ₁₂)` has sign `−1`, so exactly one of the two descents to `ℚ` carries a
    forced zero. Two things are open: which descent is the piece, and how the extra automorphism
    (unit 7 swapping `0` and `∞`) acts on it.

## C3: the harmonic volume of `C₁₂ : y¹² = x(1 − x)²` (done 1 Dec 2026)

The question is whether the Gross–Kudla–Schoen (equivalently, Ceresa) cycle of `C₁₂` has a non-torsion
image in the intermediate Jacobian of `P`. That would make it non-torsion **modulo algebraic
equivalence**: `P` is irreducible with a `(3,0)` part, because its four Hodge lines have distinct
weights and form one Galois orbit, so algebraically trivial cycles map to `0` in `J(P)`.

**The reduction.**
- Take the base point over `x = 0` (fixed by `μ₁₂`) and the holomorphic eigenforms
  `η_u = x^{⟨u/12⟩−1}(1 − x)^{⟨2u/12⟩−1} dx` for `u ∈ {1, 2, 3, 7}`.
- Let `κ` be a lift of `[0, 1]` on sheet `0` followed by the lift on sheet `2` backwards. Sheets `0`
  and `2` meet over `x = 1`. The `σ^k κ` generate `H₁` (they span the cycles of the dessin).
- For holomorphic `u, v`, the iterated integral `∫ η_u η_v` is a homomorphism `π₁ → ℂ/(periods)`
  (Chen) that multiplies by `ζ^{u+v}` under `σ`. If `w = −(u + v)` is a new character of `H¹`, it is
  the coordinate of the cycle on the triple `{u, v, w}` (Harris–Pulte; Darmon–Rotger–Sols). If `w`
  is not a character, its value is forced into `ℚ(ζ₁₂)`.
- By Chen's formulas everything is decided by one real number:
  `R_{uv} = ∫∫_{0<s<t<1} f_u(s) f_v(t) / (B_u B_v)`.
  - Here `f_u` is the integrand of `η_u` on `[0, 1]` and `B_u = ∫₀¹ f_u` is a Beta value.
  - The numerator is Tadokoro's `₃F₂(1)`.
- If `R_{uv} ∉ ℚ(√3)` for a `P` pair, the cycle is non-torsion modulo algebraic equivalence. This
  has the shape of Otsubo's criterion for the Fermat curves themselves.
- Lean (`HarmonicPalindrome`): the pairs are `{1,2}` (type `(2,1)`) and `{2,3}, {2,7}, {3,7}` (type
  `(3,0)`). The forced pairs are `{1,3}, {1,7}`. The Picard curve has no `P` pair.

**The numbers** (`zeta12_harmonic_volume.py`, 60–80 digits, printed and not asserted).

| Curve | Pairs | `R` | Over `ℚ(ζ_N)⁺` |
|---|---|---|---|
| `C₁₂`, forced | `{1,3}`, `{1,7}` | `1/√3`, `(3 + √3)/6` | in, as forced |
| `C₁₂`, `(3,0)` | `{2,3}`, `{2,7}`, `{3,7}` | `0.52929…`, `0.82150…`, `0.83487…` | none with coefficients ≤ 10¹⁵ |
| `C₁₂`, `(2,1)` | `{1,2}` | `0.55251…` | none with coefficients ≤ 10¹⁵ |
| `C^12_{1,1}` (hyperelliptic) | all ten | `1/2` | in: the palindrome |
| Picard `C^12_{1,3}` | forced, and the repeat `{2,5,5}` | `1/√3`, `(3 + √3)/6` | in (Laga–Shnidman: torsion) |
| Klein quartic `C^7_{1,2}` | `{1,2}`, `{1,4}`, `{2,4}` | `0.549…`, `0.831…`, `0.854…` | none (Kimura: non-torsion) |
| `C^12_{1,4}` (Schoen's `ψ_ρ³` type) | `{1,4}`, `{1,7}`, `{4,7}` | `0.775…`, `0.838…`, `0.604…` | none; its three forced pairs are in |

- **Symmetry check.** The three `(3,0)` pairs of `C₁₂` must compute one coordinate, since the cycle
  is symmetric. They do:
  - `R₃₇ = (1 + 1/√3) R₂₃`;
  - `(2 + 2√3) R₂₇ + (2 + √3) R₂₃ = 3 + 2√3`.
  - Both were found by PSLQ and are now proved exactly by Stokes on the faces of the dessin (§C3c).
- The `(2,1)` value `R₁₂` has no such relation to `R₂₃`: it is the other coordinate.

**Conclusion (numerical).** The `P`-coordinates of the cycle of `C₁₂` are not in `ℚ(ζ₁₂)` to 80
digits with coefficients up to `10¹⁵`. This is evidence that the Gross–Kudla–Schoen and Ceresa
cycles of `C₁₂` are non-torsion modulo algebraic equivalence. It is the cycle that Beilinson–Bloch
asks for at the sign `−1` of `P`. It is not a proof:
- irrationality of a `₃F₂(1)` ratio is out of reach;
- the weaker statement, not torsion of small order, is now certified with ball arithmetic (§C3b).

Published results that do not reach this curve:
- Nemoto (2024) needs a prime `p > 7` dividing `N`.
- Otsubo (2012) treats `F_N` itself.
- Kimura and Tadokoro treat the Klein quartic and `F₆`.

`C^12_{1,4}` behaves the same way.

**The palindrome.**
- **The area picture.** Write `X(t) = ∫₀ᵗ f_u` and `Y(t) = ∫₀ᵗ f_v`. Then `R_{uv} − 1/2` is the signed
  area between the path `t ↦ (X, Y)` and the diagonal of the rectangle `[0, B_u] × [0, B_v]` (the
  Lévy area), divided by `B_u B_v`.
- **Reading backwards.** Reading the path backwards swaps the order of the two forms (`iter_reverse`).
  The two orders add up to the product (`shuffle`).
- **Torsion from symmetry.** When the Möbius map `x ↦ 1 − x` lifts, as on the hyperelliptic
  `C^12_{1,1}`, every path is symmetric under the half-turn of its rectangle. Its area is then zero and
  `R = 1/2` (`iter_palindrome`). This is the hyperelliptic reason the cycle is torsion, seen in one
  line.
- **Where symmetry fails.** On `C₁₂` no Möbius map lifts (`no_moebius_one_two`): the palindrome is
  broken, and the broken part is the cycle.
- **Hopf-algebra reading.** Iterated integrals form the shuffle Hopf algebra, whose antipode reverses
  words, `S(uv) = vu`. The coordinate of the cycle is the non-palindromic part `uv − vu`, the first Lie
  bracket of the path signature.

**The twelve-tone reading.**
- Characters are pitch classes. `H¹(C₁₂)` misses `{0, 4, 6, 8}`, and the holomorphic set is
  `{1, 2, 3, 7}`.
- The invariant triples are the trichords that sum to `0 mod 12`: `{1,2,9}`, `{2,3,7}`, `{3,10,11}`,
  `{5,9,10}`. All four are the set class `(015)`. The Galois group `(ℤ/12)^×` acts as the identity,
  `M₅`, `M₇` and inversion.
- The pair-plus-note splittings of `{2,3,7}` are the three readings `(2,3 | 7)`, `(2,7 | 3)`,
  `(3,7 | 2)`. They give one coordinate, which is the symmetry relation above.
- The interval cycles `(1,7,4)` and `(1,4,7)` of `{1,2,9}` and its inversion are retrogrades of each
  other. On this curve, retrograde is not prime: `R₂₃ ≠ R₃₂ = 1 − R₂₃`.

**The ribbon reading.**
- The loop `κ` goes out along one sheet ("one oscillation"). At `x = 1` it turns round the branch
  point, where sheets `0` and `2` meet with local monodromy `ζ²` (the twist). It then comes back along
  the other sheet ("another oscillation").
- The phases `1 − ζ^{2u}` in the periods and `1 − ζ^{2(u+v)}` in the iterated integral record the
  twist.
- These are readings, not claims. The precise statement is the antipode/palindrome mechanism above.

## C3b: the point in `J(P)`, certified (done 1 Dec 2026)

**The right lift is the logarithm.**
- The iterated integral `∫ η_a η_b` is a homomorphism on `H₁` only modulo periods. To evaluate it
  on the non-integral class `PD(ξ)` it must be extended linearly from a ℤ-basis of loops. We use
  `σᵐκ`, `m = 0..7`, a ℤ-basis because `H₁ = ℤ[x]/(Φ₁₂Φ₆Φ₄)`.
- Lifting `γ ↦ γ − 1` gives values that are not consistent across the three readings of the
  `(3,0)` triple.
- Lifting by `γ ↦ log γ` (the Lie element of the group-like element: Hain, Darmon–Rotger–Sols)
  replaces `∫ η_aη_b` by its antisymmetric part `ẑ_ab = ½(∫_κ η_aη_b − ∫_κ η_bη_a)`. This is the
  Lévy area of `κ`, the non-palindromic part.
- With it, the readings `(3,7 | 2)` and `(7,2 | 3)` agree exactly to 40 digits. The reading
  `(2,3 | 7)` differs by exactly `3·X`, which is a lattice-type shift: it belongs to a differently
  ordered sub-Hodge structure.

**Hopf language.** Iterated integrals are a character of the shuffle Hopf algebra:
- the shuffle product is `shuffle`;
- path composition is the deconcatenation coproduct;
- path reversal is the antipode (`iter_reverse`).

The Abel–Jacobi coordinate is the value on the primitive (Lie) part, and the logarithm is the
projection onto it. That is why the log lift is the coherent one. This is roadmap S25's Hopf
algebras, in the form the cycle needs: the Dirichlet coalgebra of S25(b) is the multiplicative
analogue of the deconcatenation coproduct.

**The point.**
- Use the rational sub-Hodge structure spanned by the ordered triples `(3,7,2)·g`, `g ∈ (ℤ/12)^×`,
  whose first slot is the `E_i` factor. Its `(3,0)` line is `η₃⊗η₇⊗η₂` and its `(2,1)` line is
  `η̄₃⊗η₁⊗η₂` (the image under `×7`). The coordinates are:
  - `A = ẑ₇₂ · S₃ · p₃`;
  - `B = −ẑ₁₂ · S₃ · p̄₃`;
  - here `S_c = −24i J_c/|p_c|²`, and the complex Beta integral
    `J_c = π γ(A_c)γ(B_c)γ(1 − A_c − B_c)` gives
    `S_c = −24i sin(πA_c) sin(πB_c)/(sin(πC_c)|1 − ζ^{2c}|²)`. So `S₃ = −6i` exactly.
- The lattice is `{(φ₁(t)X, φ₇(t)Y) : t ∈ ℤ[ζ₁₂]}`, with `X = p₃p₇p₂` and `Y = p̄₃p₁p₂`. The
  products `σⁱκ × σʲκ × σᵏκ` span `H₃(C³, ℤ)` on this piece.
- Writing `A/X = φ₁(t)` and `B/Y = φ₇(t)` with `t = Σ n_m ζᵐ`, the point is zero (respectively
  torsion) iff `n ∈ ℤ⁴` (respectively `ℚ⁴`).

**Certified** (`zeta12_harmonic_volume_rigorous.py`, Arb via python-flint).
- `R₇₂` and `R₁₂` are computed as certified integrals with analytic integrands, after the
  substitutions `t = r¹²` and `1 − t = r¹²`: `R₇₂ = 0.17849742116439007067…`,
  `R₁₂ = 0.55251047084098038840…` (radii `< 10⁻³⁰`).
- The coordinates are `n = (−1.2956192094672737605…, 0.9240315680214818363…, 0,
  −0.4620157840107409181…)`, with radii `< 10⁻²⁴`.
- Two coordinates are structural: `n₂ = 0` and `n₃ = −n₁/2`. So `t` is real, as complex conjugation
  requires of a cycle defined over `ℝ`.
- **For every `k ≤ 1000`, `k·n ∉ ℤ⁴`.** So the point is not torsion of order `≤ 1000`, and this
  absorbs every convention factor (`±1`, `2`, the Ceresa/GKS factor).

**Statement.**
- The Gross–Kudla–Schoen cycle of `C₁₂` at the point over `0` is **not algebraically equivalent to
  zero**. No multiple of it by `k ≤ 1000` is.
- What this rests on:
  - the classical iterated-integral formula for the Abel–Jacobi map (Harris, Pulte, Hain,
    Darmon–Rotger–Sols) in the log normalisation above, which is named here as input, not proved
    in Lean;
  - the irreducibility of `P` (one Galois orbit with distinct Hodge weights), which makes the
    algebraic part of the intermediate Jacobian vanish on `J(P)`.
- Full non-torsion needs `n ∉ ℚ⁴`, i.e. `R₇₂` or `R₁₂ ∉ ℚ(√3)`. That is numerical (PSLQ, §C3).
- By S.-W. Zhang's comparison of the Gross–Schoen and Ceresa cycles, the Ceresa cycle is then
  non-torsion in the Chow group as well. Zhang's comparison is recalled, not re-read.

## C3c: the symmetry relations, proved by Stokes on the dessin (done 1 Dec 2026)

**The faces.**
- The complement of the dessin is three discs, one around each point over `∞`.
- Going round the slit (monodromy `+1` at `x = 0`, `+2` at `x = 1`), the boundary of a face is the
  loop `path_k · path_{k−2}⁻¹ · path_{k−3} · path_{k−5}⁻¹ · …`, four turns long (ramification `4` at
  `∞`).
- This is a null-homotopic loop at `e`, so the iterated integral of every word in holomorphic forms
  vanishes on it. Chen's deconcatenation expands it into segment integrals.

**The results** (`zeta12_harmonic_stokes.py`, exact over `ℚ(ζ₁₂)`, asserted).
- **Length 2: the forced pairs, evaluated.** `R₁₃ = 1/√3` and `R₁₇ = 1/2 + √3/6`, exactly. On the
  `P` pairs there is no constraint.
- **Length 3 on `{2, 3, 7}`.**
  - The three faces give the same six identities: the phases cancel on an invariant triple.
  - The shuffle relations `Bₓ I_yz = T_xyz + T_yxz + T_yzx` eliminate the six triple integrals.
  - Exactly two relations remain:
    - `(1 + √3) B₇ I₂₃ − 4 B₃ I₇₂ = (√3 − 1) B₂B₃B₇`;
    - `√3 B₂ I₃₇ − 4 B₃ I₇₂ = (√3 − 1) B₂B₃B₇`.
  - Hence `R₃₇ = (1 + 1/√3) R₂₃` and `R₇₂ = (1 + √3)(R₂₃ − 2 + √3)/4`, the relations PSLQ found.
- **The mechanism.** By the shuffles, the cyclic sum of the triple integrals minus the anticyclic
  sum is `2ΣBᵢIⱼₖ − 3B₂B₃B₇`.
  So the third-order Riemann bilinear relation collapses to second-order data.
- **Lean** (`HarmonicStokes`): `relation_one` and `relation_two` are derived from the six face
  identities and nine shuffles by a generated `linear_combination` certificate, in any field of
  characteristic zero with `z⁴ − z² + 1 = 0` and `√3 = 2z − z³`. The face identities are the
  analytic inputs: Chen expansion of a null-homotopic loop.

**The palindrome again.** The `(3,0)` coordinate has one real degree of freedom (`t` is real).
The three readings `(2,3 | 7)`, `(3,7 | 2)`, `(7,2 | 3)` of the trichord `{2,3,7}` are
`ℚ(√3)`-affinely tied together by the faces. What survives is the one Lévy area that no face, no
Möbius map and no shuffle can force to be a palindrome.

## The cycle in Lean (C2a, done 1 Dec 2026)

- **`Zeta12/GKSCycle.lean`** works on TauCeti's Chow groups. Setting: `C` separated, quasi-compact,
  locally of finite type over a field `k`, with a `k`-point `e`.
  - `C³ = C ×_k (C ×_k C)` as Mathlib pullbacks; the seven maps `d₁₂₃, …, d₃` as `pullback.lift`s;
    `gks α` for any `n`-cycle `α` (for a curve, `α = [C]`), built with `Chow.cyclesMap`.
  - Proved: every projection `C³ → C` and `C³ → C²` sends `Δ_GKS` to zero **as a cycle**
    (`cyclesMap_pr₁_gks`, …, `cyclesMap_pr₂₃_gks`), because maps through `Spec k` kill `n`-cycles
    for `n ≠ 0` (`cyclesOfDimension_spec_eq_bot`).
- **`Zeta12/GKSKunneth.lean`** handles the remaining `H¹ ⊗ H¹ ⊗ H¹` component, which needs a cycle
  class map, in a Künneth model.
  - The class of a cycle pairs with `a ⊗ b ⊗ c` by `∫` of the pulled-back classes, so `Δ_GKS` gives
    `∫(a − a(e))(b − b(e))(c − c(e))` (`gksPairing_eq`). This vanishes because `H^{≥3}` of a curve is
    zero (`gksPairing_eq_zero`): Gross–Schoen's homological triviality.
  - Witness at every genus: `curveModel ω`, the ring `K ⊕ V ⊕ K` with cup product `ω`
    (`curveModel_gksPairing_eq_zero`, `curveModel_integral_mul`).

## Ledger: what is ours, what is classical input, and where it could come from

| Step | Status | Source |
|---|---|---|
| Sign of `M` (`w = −1`) | Lean, from local constants | ours (`MixedSignLocal`); GL₂ local-constant properties are input |
| Symmetry counts on `∧³H¹` | Lean | ours (`PicardInvariants`), the same style as S42 `FermatQuarticChars` |
| Frobenius on the `μ₆` piece | exact script | ours |
| Invariants vanish ⇒ cycle torsion | classical input | Laga–Shnidman (2025), Qiu–Zhang (2024); needs Chow motives with group action, not in any library |
| `Δ_GKS` as a cycle, projections kill it | Lean | TauCeti `Chow.cyclesMap`, Mathlib pullbacks |
| Class of `Δ_GKS` vanishes | Lean in the Künneth model | ours; the cycle class map itself is absent from the libraries |
| Curve with maps to `E_i`, `E_ρ` | `M`: not on any cyclic quotient of `F₁₂` (Lean + exact traces) | `X₀(864)` needs modular parametrisations (absent) |
| Relative `P` of `M` on `y¹² = x(1 − x)²` | invariant count in Lean; sign `−1` by PARI | ours; `Aut = μ₁₂` rests on the maximality of the triangle group `(4,6,12)` |
| Height of `Z` = `L′(M, 2)` × local factors | classical input | Gross–Kudla, Yuan–Zhang–Zhang |
| `L′(M, 2) ≠ 0` | float only (`5.6857`) | rigorous by interval arithmetic: C2c |

## What the libraries have (listed 1 Dec 2026: `ls -R` of `TauCeti/AlgebraicGeometry/{Chow,AlgebraicCycle,IntersectionNumber,ModularCurve,AbelianVariety}`, `mathlib/Mathlib/AlgebraicGeometry/AlgebraicCycle`; grep of both trees for the names below; octo, scope `everything`)

| Needed | Status |
|---|---|
| Algebraic cycles, `div`, pushforward along quasi-compact maps | Mathlib `AlgebraicCycle`; TauCeti `AlgebraicCycle/Basic` |
| Chow groups `CH_k`, rational equivalence, functorial pushforward over a field, degree | TauCeti `Chow/Basic`, `Chow/Pushforward` |
| Closed immersions transport cycles; diagonals | TauCeti `AlgebraicCycle/Basic`; Mathlib diagonal |
| Intersection numbers on surfaces, numerical equivalence | TauCeti `Chow/SurfaceIntersection`, `IntersectionNumber` |
| Exterior product of cycles, flat pullback, intersection in dimension ≥ 3 | **absent** (only open-immersion restriction) |
| Cycle class map, homological equivalence, Künneth in a Weil cohomology | **absent** |
| Abel–Jacobi map, intermediate Jacobian, ℓ-adic Abel–Jacobi | **absent** |
| Heights of cycles (Beilinson–Bloch, Gillet–Soulé) | **absent** (TauCeti has heights of points: `Height/`, `TateLimit`) |
| `X₀(N)` as a curve and modular parametrisations `X₀(N) → E` | **absent** (TauCeti `ModularCurve` has moduli problems, no parametrisation) |
| Local constants of `GL₂`, triple-product signs (Prasad) | **absent** (TauCeti has character conductors, Gauss sums of Grössencharacters) |

## What would need bringing up to speed

1. **Not near-term in Lean: non-triviality of `Z`.** It needs either heights of cycles or an
   Abel–Jacobi map, and both are research-scale library projects. The realistic route keeps
   Yuan–Zhang–Zhang as a named input and certifies the two analytic facts outside Lean:
   - `L′(M, 2) ≠ 0`, by interval arithmetic on the series (we have `5.6857` as a float);
   - `L(288, 1) ≠ 0` and `L(32a2, 1) ≠ 0`, exactly by modular symbols (the eigenform-testing route).
2. **The curve.** The construction uses `X₀(864)` and its parametrisations, which nobody has in Lean.
   Alternative curves with maps to both `E_i` and `E_ρ` avoid modular curves:
   - Fermat curves `F₁₂ → F₃, F₄`;
   - Picard-type curves.

   The Picard test shows the constraint: a cycle canonically attached to the curve and its base
   point is invariant under the automorphisms fixing `e`. So its `M`-component can be non-zero only
   if `M` meets the invariants. A candidate curve must be chosen so that it does (an invariant
   count of the `PicardInvariants` kind), and the height formula of Yuan–Zhang–Zhang does not apply
   to it as stated.

## Recommendation (not agreed)

- ~~**C2a**~~ (done: `GKSCycle`, `GKSKunneth`).
- ~~**C2b**~~ (done: the Picard test passes; see the section above).
- **C2c:** rigorous `L′(M, 2) ≠ 0` by interval arithmetic, with Yuan–Zhang–Zhang as the named input.
- ~~**C2d**~~ (done: only `y¹² = x(1 − x)²` has `M`'s infinity type, as a twisted relative with
  sign `−1`; see the section above and an unpublished working note).
- **C2e (new, small):** rank 0 of 36a1 (`y² = x³ + 1`) in Lean by our 2-descent (the `Rank288`
  pattern), so that both sides of the Picard test are formal apart from the Laga–Shnidman criterion.

## Sources
- N. Otsubo, *On the Abel–Jacobi maps of Fermat Jacobians*, Math. Z. 270 (2012), arXiv:1003.0357
  (first part read 1 Dec 2026): Thm 1.1, `₃F₂(1)` criterion for `F_N`.
- Y. Tadokoro, *A nontrivial algebraic cycle in the Jacobian variety of the Fermat sextic*,
  arXiv:0710.5209 (read 1 Dec 2026): Prop. 3.7 (the `₃F₂` for iterated integrals), Thm 2.2.
- Y. Nemoto, *Non-torsion algebraic cycles on the Jacobians of Fermat quotients*, Canad. Math. Bull.
  (2024), arXiv:2404.11873 (first part read 1 Dec 2026): Thm 1.1 needs a prime `p > 7` dividing `N`.
- P. Eskandari, V. K. Murty, *On the harmonic volume of Fermat curves*, Proc. AMS 149 (2021) (abstract
  only).
- H. Darmon, V. Rotger, I. Sols, *Iterated integrals, diagonal cycles and rational points on elliptic
  curves* (2012) (recalled, not re-read): the Abel–Jacobi image of `Δ_GKS` as an iterated integral.

- J. Laga, A. Shnidman, *Ceresa cycles of bielliptic Picard curves*, arXiv:2312.12965 (read 1 Dec
  2026: abstract and §1 in full; later sections from a summary only).
- J. Laga, A. Shnidman, *Vanishing criteria for Ceresa cycles*, Compositio Math. 161 (2025),
  arXiv:2406.03891 (abstract read).
- C. Qiu, W. Zhang, *Vanishing results in Chow groups for the modified diagonal cycles*, Tunis. J. Math.
  6 (2024), arXiv:2209.09736.
- A. Beauville, C. Schoen, *A non-hyperelliptic curve with torsion Ceresa cycle modulo algebraic
  equivalence*, arXiv:2106.08390.
- D. Lilienfeldt, A. Shnidman, *Experiments with Ceresa classes of cyclic Fermat quotients*,
  arXiv:2112.00520.
- S. Bloch, *Algebraic cycles and values of L-functions*, J. reine angew. Math. 350 (1984), 94–108.
- B. Gross, S. Kudla, Compositio 81 (1992); B. Gross, C. Schoen, Ann. Inst. Fourier 45 (1995);
  X. Yuan, S. Zhang, W. Zhang (preprint); D. Prasad, Compositio 75 (1990).
- D. Lilienfeldt, A. Shnidman, *Experiments with Ceresa classes of cyclic Fermat quotients*,
  arXiv:2112.00520 v2 (read in full 1 Dec 2026): Beauville's eigenvalue criterion; the curves
  `C^9_{1,2}`, `C^12_{1,3}`, `C^15_{1,5}`; Jacobi-sum characters identified in Magma; `L(M^{12}, 2) ≈ 0.724`.
- D. Singerman, *Finitely maximal Fuchsian groups*, J. London Math. Soc. (2) 6 (1972) (recalled, not
  re-read).
- *Non-vanishing of Ceresa and Gross–Kudla–Schoen cycles associated to modular curves*,
  arXiv:2407.20998 (not yet read).
