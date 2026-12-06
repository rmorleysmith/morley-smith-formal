# S71: Hecke over `K`, the construction pushed to its general form

The author's choice (2 Dec 2026), after the recap an unpublished working note: push the S69
construction, its links and its implications as far as they go, by way of Hecke's own route, and
look for the observations that generalise.

## 0. Where things stand

**S69 gave one character.**
- The character is `ψ` of `K = ℚ(ζ₁₂) = ℚ(i)·ℚ(ω)`, with infinity type `(2, 0, 3, 1)` and
  conductor `𝔭₂²𝔭₃`.
- `L(ψ, s)` was proved in two readings. As an ideal sum it is `GL(1)` over `K`. As
  `L(f₁ ⊗ f₂, s)` it is `GL(2) × GL(2)` over `ℚ`.
- The functional equation, Tate's sign and the central zero `Λ(ψ, 2) = 0` are proved through the
  second reading only. That reading needs `ψ = Φ₁∘N₁ · Φ₂∘N₂`.

**TauCeti supplies the first reading** (tag `main-2026-12-01`, roadmap `LFunctions`, listing of
2 Dec 2026).
- **Characters.** Algebraic Hecke characters (`Grossencharacter K 𝔪`) as idele class characters
  with presentations, conductors, finite character, Gauss sums and harmonic polynomials.
- **Hecke's method.** Hecke's twisted theta series and its Mellin kernel. For the untwisted case
  they have the theta transformation with one parameter per place, the unit fundamental domain,
  and the completed Dedekind zeta function with its functional equation.
- **Interface.** An `L`-function data interface (`HasFunctionalEquation`, `rootNumber`).
- **Still to come.** The functional equation of a Grössencharacter `L`-function is roadmap Layer 6
  (§§6.9–6.10). It is not yet stated at the tag.
- **Missing direction.** TauCeti goes from an idele character to an ideal character
  (`HeckeCharacter.idealCharacter`). The converse is missing: from Hecke's classical data on
  ideals to an idele class character.

So the plan works on our own objects and the missing converse, and takes the general
functional equation from upstream when it lands. Our own route remains as the check.

## 1. Stages

**S71.0. The pin.** Bump TauCeti from `522d48f` (untagged) to the tag `main-2026-12-01`.
- The toolchain and the Mathlib commit are the same on both sides.
- Fix what breaks, merge, push. This also makes our pin a tagged one, which Palomar requires.

**S71.1. Hecke's data gives a Hecke character** (the missing converse).
- Input: a multiplicative function on the ideals prime to `𝔪` with
  `χ((a)) = χ_f(a) ∏_τ τ(a)^{−n_τ}` for `a` prime to `𝔪`, where `χ_f` is a character of
  `(𝓞/𝔪)ˣ`.
- Output: the unique idele class character inducing it, and its `Grossencharacter` presentation.
- Neukirch VII (6.13) states it. This is foundational; offer it upstream.

**S71.2. Our characters as TauCeti objects.**
- Instances: `ψ` itself, the CM characters of `E_i` and `E_ρ` over `ℚ(i)` and `ℚ(ω)`, and every
  power `ψ_i^j`, `ψ_ρ^l` and product in the S67/S68 table.
- Identify their `lFunctionC` with our ideal sums (`psiHom`, `IdealSum`, `IdealSumRho`).
- Identify their Gauss sums with ours (`RootNumberLocal`, `TateGlobal`).

**S71.3. The split as a theorem about characters** (the generalisation test).
- For a biquadratic CM field `K = K₁K₂` with `K₁`, `K₂` imaginary quadratic:
  - **(a) At infinity every algebraic Hecke character of `K` factors.** Index the four
    embeddings by pairs `(a, b)`. Complex conjugation is `(a, b) ↦ (ā, b̄)`, so purity gives
    `n₁₁ + n₂₂ = n₁₂ + n₂₁ = w`, and every such type is `m_a + m′_b`, a sum of a type from `K₁`
    and a type from `K₂`. (Checked by hand. To be proved in Lean, with the integrality of
    `m`, `m′`.)
  - **(b) The obstruction is finite.** The obstruction to `ψ = ψ₁∘N₁ · ψ₂∘N₂` is a finite-order
    character of `K` modulo norm pullbacks. Dually it lives in the kernel of the norm map
    `Cl_𝔪(K) → Cl_{𝔪₁}(K₁) × Cl_{𝔪₂}(K₂)`.
  - **(c) Mackey.** When it vanishes, `Ind_K^ℚ ψ = Ind_{K₁}^ℚ ψ₁ ⊗ Ind_{K₂}^ℚ ψ₂`, and
    `L(ψ, s) = L(f_{ψ₁} ⊗ f_{ψ₂}, s)`. S69 is the case `ψ`.
- Test: for every character in the `ℚ(ζ₁₂)` table and every Fermat-quotient Jacobi-sum
  character of `F₁₂`, `F₂₄`, `F₃₆`, decide whether the obstruction vanishes.
- Exact arithmetic first, then Lean for the infinity-type half and the finite cases.
- The classical content is Mackey's formula for induced representations and Hecke's theta
  series. What we are looking for is how far "every Hecke character of a biquadratic CM field
  is a Rankin–Selberg product" holds, and what measures the failure.

**S71.3, worked out (2 Dec 2026).** Lean parts are in `TauTrack/HeckeCharacters/SquareSplit.lean` (688f9ea).
The idelic parts are elementary arguments done by hand, still to be checked against the
literature.

*Notation.* `K = ℚ(ζ₁₂)`, `G = Gal(K/ℚ) = {1, σ₅, σ₇, σ₁₁}`, the Klein four-group. Its three
quadratic subfields are `K₁ = ℚ(i)` (fixed by `σ₅`), `K₂ = ℚ(ω)` (fixed by `σ₇`) and
`K₃ = ℚ(√3)` (fixed by `σ₁₁ = c`, complex conjugation), with `√3 = 2ζ − ζ³`. For a Hecke
character `χ` of `K` write `χ|_{Kⱼ} = χ∘ι` for its restriction to the ideles (or ideals) of `Kⱼ`.
Then `χ · χ^{σⱼ} = χ|_{Kⱼ} ∘ N_{K/Kⱼ}`, because `x · σⱼx = N_{K/Kⱼ}x`.

- **1. The square of every `χ` splits (`sq_mul_restrQ_eq`, in Lean, no hypothesis).**
  - `χ² · (χ|_ℚ ∘ N_{K/ℚ}) = (χ|_{K₁} ∘ N₁) · (χ|_{K₂} ∘ N₂) · (χ|_{K₃} ∘ N₃)`.
  - Proof: in the group ring `ℤ[G]`, `2 + Σ_g g = (1 + σ₅) + (1 + σ₇) + (1 + σ₁₁)`.
  - **Classical link.** This is the relation in `ℤ[V₄]` behind Kuroda's
    `ζ_K ζ_ℚ² = ζ_{K₁} ζ_{K₂} ζ_{K₃}` for biquadratic fields (and Brauer's relations). Here it is
    read on characters, not on permutation representations.
- **2. When `χ` itself is a product of pullbacks from all three subfields.**
  - The kernel of `C_K → C_{K₁} × C_{K₂} × C_{K₃}`, `x ↦ (Nⱼx)`, is `C_ℚ[2]`. Indeed
    `x σⱼx = 1` for all `j` gives `x² · N_{K/ℚ}x = 1` and `N_{K/ℚ}x = 1`, so `x² = 1` and `x` is
    `G`-fixed, so `x ∈ C_K^G = C_ℚ`.
  - `C_ℚ[2]` is the group of sign vectors `(±1)_v`, over all places of `ℚ`, modulo the diagonal.
  - So **`χ = ∏ χⱼ ∘ Nⱼ` if and only if every local component of `χ|_ℚ` is even**,
    i.e. `(χ|_ℚ)_v(−1) = 1` at every place `v`.
  - The obstruction is a vector of signs with product `1`. At places unramified in `χ` it is
    trivial. At `∞` it is `(−1)^{Σ n_τ} = (−1)^{2w} = 1` for an algebraic `χ`.
  - Example: a `χ` with `χ|_ℚ = χ₁₂` (one exists, since restriction `Ĉ_K → Ĉ_ℚ` is onto) has
    odd components at `2` and `3`, so it is not a product of pullbacks. Its square is.
- **3. When `χ` is a product of pullbacks from `K₁` and `K₂` alone** (the Rankin–Selberg case
  of S69).
  - The kernel of `x ↦ (N₁x, N₂x)` is `ker(N_{K₃/ℚ} : C_{K₃} → C_ℚ)`. For such `x`,
    `σ₅x = σ₇x = x⁻¹`, so `σ₁₁x = x`.
  - So **`χ = χ₁∘N₁ · χ₂∘N₂` (up to a power of the norm) if and only if `χ|_{K₃}` is invariant
    under `Gal(K₃/ℚ)`**. Equivalently, **`χ · χ^c = θ ∘ N_{K/ℚ}` for a Hecke character `θ` of
    `ℚ`**. The two conditions differ by a power of `χ_{K/K₃} = χ₋₄ ∘ N_{K₃/ℚ}`, which is itself a
    pullback.
  - **Correction to the first draft.** The first draft assumed `χ∘c = χ̄`. That fails for `ψ`,
    because `f₁` has coefficients in `ℚ(√−2)`. The right condition is `χ · (χ∘c) = θ∘N`, and
    under it there is no 2-torsion residue: `χ` factors outright.
  - **For `ψ`, `θ = N³`** (`psiHom_mul_gal11`, in Lean). It reduces to two facts about the finite
    characters:
    - in `𝔽₉ˣ`, `log₉ x̄ = 3 log₉ x`, and norms from `K` are `≡ 1 (mod 3)`;
    - in `𝔽₄ˣ`, `log₄ x̄ = 2 log₄ x`.
  - With such a `θ` the square identity takes the two-factor form
    `χ² · N^w = χ|_{K₁}∘N₁ · χ|_{K₂}∘N₂` (`sq_mul_pow_eq`, in Lean).
- **4. `L`-functions.**
  - Case 3: `L(χ, s) = L(f_{χ₁} ⊗ f_{χ₂}, s)`. This is Mackey's formula, and S69 is the case
    `χ = ψ`.
  - Case 2: Mackey twice gives
    `Ind χ₁ ⊗ Ind χ₂ ⊗ Ind χ₃ = Ind_K^ℚ(χ₁χ₂χ₃) ⊕ Ind_K^ℚ(χ₁χ₂χ₃^τ)`, so
    **`L(f_{χ₁} ⊗ f_{χ₂} ⊗ f_{χ₃}, s) = L(χ, s) · L(χ^♯, s)`**, a Garrett triple product. Here
    `χ^♯ = χ₁∘N₁ · χ₂∘N₂ · χ₃^τ∘N₃`.
    - `f_{χ₃}` comes from a Hecke character of the real quadratic field `ℚ(√3)`. It is a
      weight-one form or a Maass form (Hecke, Maass 1949), according to the signs of `χ₃` at the
      two real places.
    - This links S71 to S62's Garrett pullback.
  - Every `χ` (fact 1): `χ² · (χ|_ℚ∘N)` is always in case 2, so its `L`-function always sits
    inside a triple product.
- **5. The generalisation (elementary; to be checked against the literature).**
  - Fact 1 is an identity in `ℤ[G]`, so it extends to any Galois `K/F`. Some power `χ^m` is a
    product of (conjugated) norm pullbacks from proper subfields `K^H`, `H ≠ 1`, whenever
    `m · 1` lies in the left ideal of `ℤ[G]` generated by the `N_H`, `H ≠ 1`.
  - Over `ℚ` that happens exactly when no irreducible representation of `G` is fixed-point-free,
    i.e. has `ρ^H = 0` for every `H ≠ 1`.
  - **Abelian `G`: exactly when `G` is not cyclic.** A cyclic group has a faithful character,
    and that character kills every `N_H` with `H ≠ 1`.
  - **Elementary abelian `G = (ℤ/2)^r`, by counting hyperplanes:**
    `Σ_{[G:H] = 2} N_H = 2^{r−1} + (2^{r−1} − 1) N_G`. Hence
    `χ^{2^{r−1}} · (χ|_ℚ∘N)^{2^{r−1}−1} = ∏ χ|_{Kⱼ}∘N_{K/Kⱼ}` over the `2^r − 1` quadratic
    subfields. For `ℚ(ζ₂₄)`, `r = 3`, this gives `χ⁴`. That answers question (e)(ii) of the first
    draft.
  - Non-abelian groups with fixed-point-free representations (all Sylow subgroups cyclic or
    generalised quaternion: Burnside, Zassenhaus, Wolf) are the exceptions. `Q₈` is one.
  - **Classical links:** Artin's induction theorem and Brauer relations, read dually on
    characters. Which groups have fixed-point-free representations is Wolf's classification
    (*Spaces of constant curvature*).

*Lean steps, on our own objects (no upstream functional equation needed):*
- (a) **Generic local Mackey identity.** For multiplicative `a` on the ideals of `ℤ[i]` and `b` on
  those of `ℤ[ω]`, and `p ≥ 5`:
  `∏_{𝔓 ∣ p}(1 − a(N₁𝔓)b(N₂𝔓)T^{f}) = ∏_{α, β}(1 − αβT)` over the Satake roots of `a` and `b`
  at `p`. This generalises `PsiPrimes.localIdentity` from `(Φ₁, Φ₂)` to every pair.
- (b) `normCoeff(a∘N₁ · b∘N₂) = ` the Rankin–Selberg convolution of the coefficients, at every
  `n` coprime to 6 (and at 2, 3 by the conductor). This generalises `normCoeff_psi_eq`.
- (c) **Done** (688f9ea): fact 1 for every `χ`; the two-factor form under `χ·χ^c = N^w`; and `ψ`
  satisfies it with `w = 3`.
- (d) Fact 1 for any Galois `K/F` on ideals, `∏_{g ∈ H} g𝔞 = (N_{K/K^H}𝔞) 𝓞_K`, on Mathlib's
  `Ideal.relNorm` / `spanNorm`. Then the group-ring identities of item 5 for `(ℤ/2)^r`.
- (e) Test cases: a `χ` of `ℚ(ζ₁₂)` with odd local signs (case 2 fails), and the Jacobi-sum
  characters of `F₁₂`: decide which satisfy the condition of case 3.

**S71.4. Hecke's twisted theta inversion for imaginary quadratic and biquadratic `K`.**
- Our `TwistTheta` (S69 stage 2) is the rank-2 lattice case with the linear harmonic factor
  `cz̄ + d`.
- Generalise it to harmonic factors `z^k` at each complex place and to lattices in `ℂ²`. Hecke's
  lemma: `z^k e^{−π|z|²}` is a Fourier eigenfunction with eigenvalue `(−i)^k`.
- Feed it to TauCeti's Mellin kernel. If upstream Layer 6 lands first, use it and keep ours as
  the check. Our route covers the two cases we need, upstream's covers all `K`.

**S71.5. Every row of the table.**
- With the functional equation for each `ψ_i^j ψ_ρ^l`, S68's closed formula for forced zeros
  becomes Lean theorems `Λ = 0` at the centre, in every odd degree of `E_i^a × E_ρ^b`. At present
  it only counts signs.

**S71.6. The BSD families** (`BSD-ALL-GENERA` §5, option D).
- The congruent-number curves `y² = x³ − n²x` are `L(ψ_i ⊗ χ_n)` over `ℚ(i)`. The cube-sum curves
  `x³ + y³ = n` are `L(ψ_ρ ⊗ ·)` over `ℚ(ω)`.
- One functional equation and Tate's local constants give the root number uniformly in `n`.
- Target: `n ≡ 5, 6, 7 (mod 8) ⇒ Λ(E_n, 1) = 0`. This is the classical sign computation behind
  the conjecture that such `n` are congruent numbers.
- Then the cube-sum analogue: Sylvester's primes, `p ≡ 4, 7, 8 (mod 9)`.

**S71.7. The `L`-function data interface.**
- Register `L(P, s)` and the table's `L`-functions in TauCeti's interface
  (`HasFunctionalEquation`).
- Their general lemmas then apply: order at the centre from the sign, log-derivatives, and the
  explicit formula, which is the home of `WEIL-POSITIVITY-NOTES`.

## 2. What would count as pivotal

- **S71.3.** A clean criterion, in Lean, for when a Hecke `L`-function of a biquadratic CM field
  is a Rankin–Selberg product, with the obstruction named as a class group. That is the split
  (the corpus's key fact) as a theorem about characters.
- **S71.5 and S71.6.** Forced central zeros proved uniformly over infinite families (the table
  in every degree, and the congruent-number and cube-sum twists) rather than one motive at a
  time.
- **The comparison of two proofs.** For `ψ`, two independent proofs of the same functional
  equation: Hecke over `K`, and Rankin–Selberg over `ℚ`. That is the formal instance of a
  transfer of functional equations along automorphic induction.

## 3. What stays classical, and what is ours

- **Classical:** Hecke (1918–20), Weil (1952) for Jacobi sums, Tate (1950), Mackey, Rankin–Selberg
  and Shimura, Tunnell (1983), and the root numbers of the congruent-number and cube-sum families.
- **Ours:** the explicit objects; the obstruction computation for the table and the Fermat
  quotients; the uniform Lean statements; the two-route comparison.
