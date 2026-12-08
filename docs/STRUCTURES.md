# Structures register: pivotal, novel and helpful observations

Started 2 Dec 2026 at the author's request. Every observation that is pivotal, or just novel or
helpful, is recorded here as soon as it appears, whether or not it has been formalised yet.
Further down the line, especially at higher levels of abstraction, we may find that one of these
is exactly the structure we need to draw a parallel.

**What an entry records**
- **Status**, one of:
  - *Lean* (with names);
  - *exact* (an asserting script);
  - *certified* (ball arithmetic);
  - *by hand* (an argument not yet checked against the literature);
  - *numerical*;
  - *noted* (an idea only).
- **Classical link**: no novelty claims, but if a link of ours reached a classical result, the
  entry names that result.
- **Could parallel**: where else the same shape might appear. This is speculation, kept so that it
  can be checked later.

Older key facts live in `DICTIONARY.md` and the stage documents; section 2 indexes them.

## 1. Entries

### 1.1 The square of every Hecke character of a biquadratic field splits (2 Dec 2026)
- **Statement.**
  - Setting: `K/F` with group `V₄`, quadratic subfields `K₁, K₂, K₃`.
  - For every Hecke character `χ` of `K`:
    `χ² · (χ|_F ∘ N_{K/F}) = ∏ⱼ χ|_{Kⱼ} ∘ N_{K/Kⱼ}`.
  - Proof: one identity in the group ring, `2 + Σ_g g = Σⱼ (1 + σⱼ)`.
- **Status.** Lean for `ℚ(ζ₁₂)`, on ideals, for every completely multiplicative `χ`:
  `HeckeCharacters/SquareSplit.lean`, `sq_mul_restrQ_eq`.
- **Classical link.** The same relation in `ℤ[V₄]` gives Kuroda's
  `ζ_K ζ_F² = ζ_{K₁} ζ_{K₂} ζ_{K₃}` (Brauer relations).
- **Could parallel.**
  - Any place where a Klein four-group acts: the three readings of the trichord `{2,3,7}`
    (CS-GKS-TRIPLE §C3c).
  - The three involutions of `E_i × E_ρ`.
  - The Fock-space parity `(−1)^F` with two commuting gradings (S49, S53).

### 1.2 When a character of `ℚ(i)ℚ(ω)` is a Rankin–Selberg product (2 Dec 2026)
- **Statement.**
  - **Two subfields.** `χ = χ₁∘N₁ · χ₂∘N₂` (up to a power of the norm) if and only if
    `χ · χ^c` is a pullback `θ∘N_{K/ℚ}`.
  - **Three subfields.** `χ = ∏ χⱼ∘Nⱼ` if and only if every local component of `χ|_ℚ` is even.
    The obstruction is a vector of signs with product 1, coming from the kernel `C_ℚ[2]`.
- **Status.**
  - By hand: `S71-HECKE-OVER-K.md`, S71.3 items 2–3.
  - Lean has the two-subfield square form, `sq_mul_pow_eq`, and `ψψ^c = N³`
    (`psiHom_mul_gal11`).
- **Classical link.** Mackey's formula. `Ĥ⁻¹(G, C_K) = 0` for cyclic `G` (class field theory).
- **Could parallel.** "The split": theta sees the diagonal blocks, Hodge lives in the cross terms.
  This is the same dichotomy at the level of characters.

### 1.3 Every square sits inside a triple product (2 Dec 2026)
- **Statement.** In the three-subfield case,
  `L(f_{χ₁} ⊗ f_{χ₂} ⊗ f_{χ₃}, s) = L(χ, s) · L(χ^♯, s)`.
  - This is a Garrett triple product.
  - `f_{χ₃}` comes from the real quadratic field `ℚ(√3)`, so it is a weight-one form or a Maass
    form.
- **Status.** By hand (Mackey twice).
- **Classical link.** Garrett; Hecke and Maass (1949) for real quadratic fields.
- **Could parallel.** S62's Garrett pullback; Gross–Kudla–Schoen cycles, which live on triple
  products.

### 1.4 Some power of every character is a product of pullbacks, unless the group is "fixed-point-free" (2 Dec 2026)
- **Statement.**
  - Some power `χ^m` is a product of norm pullbacks from proper subfields if and only if no
    irreducible representation of `G` is fixed-point-free.
  - For abelian `G`, this means `G` is not cyclic.
  - For `(ℤ/2)^r`, the power is `m = 2^{r−1}`.
- **Status.** By hand; to be checked against the literature.
- **Classical link.** Artin's induction theorem and Brauer relations, read dually.
  Fixed-point-free representations: Wolf's classification.
- **Could parallel.**
  - Space forms: fixed-point-free groups are the fundamental groups of spherical space forms.
  - The orbifold points of the lattice.

### 1.5 Analytic rank of `P` is exactly 1 (2 Dec 2026)
- **Statement.** `Λ(P, 2) = 0` and `Λ′(P, 2) = 34.99385967511… > 0`, so
  `L′(P, 2) = 2.630185233583 ± 5·10⁻¹³`.
- **Status.**
  - `Λ(ψ, 2) = 0`: Lean, `completedRS_two_eq_zero`. `L(P) = L(ψ)` is Weil's theorem (1952), a named input
    (checked at twelve split primes in `JacobiHecke`). Corrected 4 Dec 2026 (`REVIEW-2026-12-04` §3.3).
  - The derivative: certified,
    `scripts/numerics/zeta12_P_derivative_certified.py` (Arb; Mellin inversion is the named
    input).
- **Also for `M`.** `L′(M, 2) = 5.68566690522 ± 2·10⁻¹²` is certified with the same script (mode
  `M`, conductor `864²`). Its functional equation is a named input.
- **Could parallel.** Every rank-one Hecke character in the `ℚ(ζ₁₂)` table: the script takes any
  `ψ` given in coordinates.

### 1.6 The Gross–Schoen height of `C₁₂` is the height of `P` alone (2 Dec 2026)
- **Statement.**
  - The base point over `x = 0` is `μ₁₂`-fixed, and `H¹(C₁₂)` has no `μ₁₂`-invariants. So
    `x_e = e − K/(2g−2)` is torsion.
  - In Zhang's formula,
    `⟨Δ_e, Δ_e⟩ = (3/2)ω_a² − Σ_v φ(X_v) log Nv`.
  - This is the height of the `P`-component, with nothing projected away.
- **Status.** By hand, from S.-W. Zhang, Invent. Math. 179 (2010), Thm 1.3.1.
- **Could parallel.** Any curve with a large cyclic automorphism group and a fixed point. The
  symmetry that isolates `P` in cohomology also isolates it in the height.

### 1.7 The third subfield `ℚ(√3)` reappears as the trace field of `C₁₂`'s triangle group (2 Dec 2026)
- **Statement.**
  - `C₁₂` is uniformised by the triangle group `(4, 6, 12)`.
  - That group is not arithmetic: its arithmetic dimension is 2 and its invariant trace field is
    `ℚ(√3)`.
  - `ℚ(√3)` is the third quadratic subfield of `ℚ(ζ₁₂)`. It is the field whose characters give the
    weight-one or Maass factor in 1.3.
- **Status.** Arithmetic dimension: read, Nugent–Voight arXiv:1510.04637. The link to S71 is
  noted.
- **Could parallel.** A modular embedding of `C₁₂` into a Hilbert or quaternionic modular surface
  over `ℚ(√3)` (Cohen–Wolfart). The triple-product factor `f_{χ₃}`.

### 1.8 The S71 factorised shape is the input of a 2026 Euler system over `ℚ(ζ₁₂)` (2 Dec 2026)
- **Statement.**
  - Do (arXiv:2610.28196) builds anticyclotomic Euler systems for characters of a biquadratic
    `K₁K₂`.
  - Those characters have the shape `ψ₁ · ψ̃₁′^c · ψ̃₂ · N^{…}`: products of pullbacks.
  - His worked example is `ℚ(ζ₁₂)`.
  - Our `M` and `P` look like his "unconjugated" side, which is constructed there but not applied.
- **Status.** Matched up to PDF checks: `CS-DO-MATCHING.md` (PARI and exact). `M` is the
  unconjugated side; `P` is the conjugated side of a twisted balanced triple (1.10).
- **Could parallel.** Bloch–Kato upper bounds for every factorising row of the `ℚ(ζ₁₂)` table.

### 1.9 The split picks the geometric presentation (2 Dec 2026)
- **Statement.** `L(P)` has two Rankin–Selberg readings.
  - `(f₁, ℚ(ω), Φ₂)` has `ε_∞ = +1`, so the sign sits at a finite place and there is no
    Heegner-type cycle.
  - `(f₂, ℚ(i), Φ₁N)` has sign set `{∞}`, so the coherent algebra is `M₂(ℚ)` and generalized
    Heegner cycles exist.
  - The two quadratic subfields play different geometric roles for the same `L`-function.
- **Status.** By hand (Saito–Tunnell at 2 and 3; unverified).
- **Could parallel.** A second cycle for `P`. In rank 1, its AJ point should be proportional to the
  GKS point.

### 1.10 Ring class twists move a triple's sign without moving the motive (2 Dec 2026)
- **Statement.**
  - Write a character as a conjugated side, `χ = ψ₁ψ₁′^c · ψ₂` (pullbacks to `K₁K₂`).
  - For a ring class character `λ` of `K₁` (`λ|_ℚ = 1`), the substitution `(ψ₁′, ψ₁) ↦ (ψ₁′λ, ψ₁λ)`
    fixes `χ` and every nebentypus. It multiplies the partner `ψ = ψ₁ψ₁′ψ₂` by `λ²`.
  - The triple's root number is `ε(χ)ε(ψλ²)`. So the twist moves the sign between the finite places
    and `∞` while the motive `χ` stays put.
  - For `P`, conductor-8 `λ` does this, and odd conductors never do. The winning triple is
    `(y² = x³ + 2x, θ_{νψ̄_E²λ}, η(2z)³η(6z)³)`, weights `(2, 3, 3)`, with sign set `{∞}`.
  - Also: `Φ₁/ψ̄_E = ν` has finite order (in `μ₈`, `ν|_ℤ = χ₁₂`). So the S69 character `Φ₁` is
    "`32a2` twisted by a weight-one dihedral character".
- **Status.** PARI and exact: `scripts/numerics/zeta12_do_matching.py`; `CS-DO-MATCHING.md`.
- **Classical link.**
  - The choice of an auxiliary imaginary quadratic field satisfying the Heegner hypothesis in
    Gross–Zagier, where `L(E/K) = L(E)L(Eᴷ)` and `L(Eᴷ, 1) ≠ 0` is the partner.
  - Here the partner `L(ψλ², centre) ≠ 0` plays `L(Eᴷ, 1)`'s role.
  - Prasad's dichotomy decides which quaternion algebra carries the cycle.
- **Could parallel.**
  - Every row of the `ℚ(ζ₁₂)` table with a factorisation (1.2): search `λ` until the sign set is
    `{∞}`.
  - The anticyclotomic `λ`-family is the variable of Do's Euler system itself: the twist that fixes
    the sign is a point of the family that the Euler system interpolates.

### 1.11 The twist `λ` is Gauss's biquadratic character of 2, a choice among lattices (2 Dec 2026)
- **Statement.**
  - The conductor-8 ring class character `λ` of `ℚ(i)` satisfies `λ(π) = conj (2/π)₄`, and
    `λ(π) = 1` exactly when `p = x² + 64y²`.
  - So `32a2 ⊗ λ` (the curve `y² = x³ + 2x`, conductor 256) is the CM theta series re-weighted by
    `μ₄` over the four binary forms of discriminant `−256`.
  - Twisting a triple product by a ring class character is a weighting inside the monoid
    (lattices, `⊕`) → (theta series, `×`).
- **Status.** Exact, at all 211 primes `p ≡ 1 (4)` below 3000: `zeta12_do_matching.py`.
- **Classical link.** Gauss's criterion for 2 to be a biquadratic residue (1828); the quartic twists
  `y² = x³ + Dx`.
- **Could parallel.**
  - Böcherer's sums `Σ_{T ∈ Cl_K} Λ(T) a(T)` for Siegel forms (an unpublished working note).
  - The lattice-point path (S56): Gauss's forms as the dial.

### 1.12 The χ-branch sign alternates with the weight mod 4, and the Hida family picks `+1` (2 Dec 2026)
- **Statement.**
  - Along the g-family of `T_λ`, the χ-member `(νψ̄_E^{k₁−2})~Φ̃₂` has sign `−1` for `k₁ ≡ 1 (4)`.
  - It has sign `+1`, with `L ≠ 0`, for `k₁ ≡ 3 (4)` and `k₁ ≥ 7`. At `k₁ = 3` (`P`, balanced) the
    sign is `−1`.
  - Since `4 | p − 1` for `p ≡ 1 (12)`, every classical unbalanced point of the family through
    `P` has sign `+1`. That is Do's condition (4), so his Theorem 6.8.1 lower bound applies, modulo
    Lemma 6.6.2.
- **Status.** PARI, at `k₁ = 5, 7, 9, 11, 15` (and 17 in scratch): `zeta12_do_matching.py`;
  `CS-DO-MATCHING.md` §4.
- **Classical link.** Root numbers of `ψ^k` for a CM character: the archimedean factor `i^{k−1}`
  (Rohrlich-type sign alternation).
- **Could parallel.** The parity `(−1)^F` (S49, S53): the sign is a weight parity, and the balanced
  point is where it flips relative to the family.

### 1.13 One formula, two completions: `P`'s Jacobi sums are beta values at ∞ and `Γ_p`-quotients at `p` (2 Dec 2026)
- **Statement.**
  - `P`'s Frobenius at `𝔭 | p`, `p ≡ 1 (12)`, is `α₁α₂α₉` with `α_u = −J(χ^u, χ^{2u})`.
  - At the complex place, the matching periods are the beta integrals
    `B(u/12, 2u/12) = Γ(u/12)Γ(2u/12)/Γ(3u/12)` on `y¹² = x(1−x)²`.
  - At `p`, embed `ζ ↦ Teich(r)`. Then each `α_u = (−p)^e Γ_p(f₁)Γ_p(f₂)/Γ_p(f₃)`, with
    `f_i = {−iu/12}`, `e = f₁ + f₂ − f₃ ∈ {0, 1}`, and `Γ_p` Morita's `p`-adic Gamma.
  - The four conjugates have valuations `(2, 0, 3, 1)`, equal to the infinity type. So Newton = Hodge,
    and `P` is ordinary at every `p ≡ 1 (12)`.
  - The unit root is `u_p(P) = ∏_{u ∈ {5, 10, 9}} Γ_p({−u/12})Γ_p({−2u/12})/Γ_p({−3u/12})`.
- **Status.** Asserted exactly mod `p⁸` at `p = 13, 37, 61, 73, 97, 109`:
  `scripts/numerics/zeta12_P_gross_koblitz.py` (b950066).
- **Classical link.**
  - Stickelberger (1890) gives the slopes.
  - Gross–Koblitz (1979) gives the `Γ_p` formula.
  - The parallel between `B(a, b)` at `∞` and `Γ_p`-quotients at `p` is Coleman's and Ogus's
    `p`-adic Chowla–Selberg picture `[rec]`.
  - **Link of ours:** the same `(u, 2u, 3u)` triples feed S68's harmonic volume
    `R = ₃F₂/(B·B)`.
- **Could parallel.**
  - The unit root is the `p`-adic period of `P`. Do's `p`-adic `L`-function is normalised by
    `Ω_p/Ω_∞` (his (6.27)). So this is the `p`-adic factor of the non-torsion test in
    `CS-DO-MATCHING.md` §4.

### 1.14 The balanced point is congruent to `l = p + 2`, where two small rationals decide non-torsion (2 Dec 2026)
- **Statement.**
  - Do's factorisation writes `(𝓛_p^g)²` for `T_λ` as `w ·` (Katz `ψ`-branch) `·` (Katz `χ`-branch).
  - Each branch is integral in the weight variable, so its value at `l = 3` (`P`, balanced, outside
    the range) is `≡` its value at `l = p + 2` (inside the range) mod `p`.
  - At `p = 13`, normalised by the CM period of the dominant form's adjoint, the branch values are
    `N_χ(15) = 1/2835` and `N_ψ(15) = 289/430080`. Both are 13-adic units.
  - The Γ-factors are units, and no Euler factor at 13 is exceptional.
  - At `l = 27`, both `N`'s gain exactly one 13 in the denominator, cancelled by `Γ(14)`, resp.
    `Γ(15)`. The step ratio is `≡ 10 (mod 13)` on both branches.
- **Status.** PARI at 150 digits (fits to `10⁻¹²⁰`) plus exact Euler data:
  `scripts/numerics/zeta12_padic_branches.py`; `CS-PADIC.md`.
  - The conclusion `dim Sel_BK(P) = 1` rests on the items in `CS-PADIC` §5: Lemma 6.6.2(i), and the
    2,3-local constant being a 13-unit.
- **Classical link.**
  - Kummer congruences for Katz's measure; Shimura's Rankin–Selberg algebraicity; Damerell; Hida's
    adjoint formula.
  - **Link of ours:** the large primes of the Rankin–Selberg ratios cancel exactly against those of
    the adjoint chain.
- **Could parallel.**
  - Bertolini–Darmon–Prasanna: the out-of-range `χ`-value at `l = 3` as a `p`-adic Abel–Jacobi image
    of a cycle. That would be a `p`-adic twin of `C₁₂`'s Gross–Kudla–Schoen point.

### 1.15 Branch values are squares up to `l`-smooth factors (2 Dec 2026)
- **Statement.** The normalised Katz-branch values `N_χ(l)` and `N_ψ(l)` of `T_λ`, for
  `l = 7, 11, …, 31`, all have the form (an `l`-smooth rational) × (a square integer). Examples are
  `70793²` and `947²·121787²`.
- **Status.** PARI at 150 digits, rational fits to `10⁻¹²⁰`. `CS-PADIC.md` §3.
- **Classical link.** Waldspurger's formula: central values are squares of toric periods.
  Tunnell's congruent-number theorem is the classical instance.
- **Could parallel.** The square roots would be `p`-adically interpolable, giving a "square-root
  `p`-adic `L`-function" in the style of Bertolini–Darmon. Compare the `C₁₂` cycle, whose height is
  also a square-root object (S68).

### 1.16 The square roots are CM-point sums of `η(2z)³η(6z)³` over `Pic(ℤ[6i])` (2 Dec 2026)
- **Statement.** `L(χ_l, ½) = c_l π^{l−1} |S(l)|²`, where `S(l)` is the `φ`-weighted sum of
  `δ^{(l−5)/2}(η(2z)³η(6z)³)` over the four Γ₁(12) CM points of conductor 6. Here `c_l` is
  `l`-smooth. `S(l) = 0` exactly at sign `−1`. `|S(l)|²·(π/ϖ)^{2l−4}·κ⁻¹` is `5·2^a3^b·A(l)²`, with
  `A(l)` = 1, 1, 1, 7, 187, 11, 39937, … (`l = 7, 11, …`).
- **Status.** Numerical, asserted at 90 digits; `c_l` asserted at `l = 7, 15`.
  `scripts/numerics/zeta12_cm_square_roots.py`, `CS-PADIC.md` §8a.
- **Classical link.** Waldspurger; Bertolini–Darmon–Prasanna (toric periods of `δ^j f` at CM
  points); Rodriguez-Villegas–Zagier (integer square roots of central values).
- **Could parallel.** An exact Ramanujan-system recursion for `A(l)` (the rationals side), and
  `p`-adic interpolation of `S(l)` in `l` (the square root of §1.14's branch).

### 1.17 Square frame count: SL₂(ℤ) around `i` counted by two Eisenstein coefficients (2 Dec 2026)
- **Statement.** `#{γ ∈ SL₂(ℤ) : (a−d)² + (b+c)² = n}` is `16·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n+4)` for even
  `n ≥ 2`, half that for `n ≡ 1 (mod 4)`, and 0 for `n ≡ 3 (mod 4)`. The map
  `(a, b, c, d) ↦ (a−d, b+c, a+d, b−c)` is a bijection onto pairs of representations of `n` and
  `n + 4` with matched parities. Since `a²+b²+c²+d² = n + 2 = 2 cosh d(i, γi)`, this sorts the
  hyperbolic lattice count around `i` by distance.
- **Status.** Lean, `TauTrack/Hub/FrameCount.lean` (`card_framesSL`); standard axioms. It extends
  the public `SquareFrameEnergies.exists_iff`, which is the existence statement only.
- **Classical link.** Jacobi's two-square theorem (`TauTrack.LatticeCounts.Lattice.card_two_squares`). Hyperbolic
  lattice-point counting (Selberg, Patterson). Shifted convolution sums `Σ r₂(n) r₂(n+h)` of the
  weight-one Eisenstein series of `ℚ(i)`.
- **Could parallel.** On the spectral side the weights are `|u_j(i)|²`, toric periods of Maass forms
  at the CM point `i`. These are the trivial-character, maximal-order relatives of §1.16. The
  divisor-sum (σ-type) side and the period side are the two ends of the same expansion.

### 1.18 The square roots are coefficients on a line in a quartic field (2 Dec 2026)
- **Statement.**
  - On `X₀(12)`, take `θ₁ = η(2z)η(12z)⁶/(η(4z)²η(6z)³)` and the Hauptmodul
    `t = η(4z)⁴η(6z)²/(η(2z)²η(12z)⁴)`. Then `D t = −η(2z)³η(6z)³/θ₁`.
  - At the four CM points of §1.16, `t⁴ − 6t² − 24t − 3 = 0`, and the period factor `u` has `u² = 1/(16t)`.
  - The sum becomes `Π(X_l)` with `X_l ∈ ℚ(t)` built by a polynomial recursion over `ℚ`. `X_l` lies on
    `ℚ(t² + 2t − 3)` or `ℚ(t² − 6t − 3)` according to `l mod 4`, and `Π(t² − 6t − 3) = 0`.
  - So `√L(χ_l, ½)` is the rational number `κ_l`, up to the period `π^{(l−1)/2}(ϖ/π)^{l−2}`, a fixed
    constant and an `l`-smooth factor.
- **Status.**
  - Exact over `ℚ` for `l ≤ 231`; the CM-orbit identities numerically at 400 digits.
  - `scripts/numerics/zeta12_cm_exact.py`; `CS-PADIC.md` §8b.
  - The line for all `l` is open. The expected route is the Atkin–Lehner `W₄: t ↦ (3−t)/(1+t)`, the only
    Möbius map preserving the orbit.
- **Classical link.** Rodriguez-Villegas–Zagier: the differential equation of a Hauptmodul gives
  Taylor coefficients at CM points. Zagier's modified derivatives. Shimura reciprocity.
- **Could parallel.**
  - A Lean proof of the recursion and of the line for each fixed `l`.
  - Kummer-type congruences of `κ_l` at `p = 13` (no `A(l)` up to 231 is divisible by 13), as a
    hands-on `p`-adic `L`-function on the rationals side.

### 1.19 The frame count is the Bergman kernel at `i`: frames → Eisenstein × CM → central values (2 Dec 2026)
- **Statement.**
  - Under the Cayley transform the frame coordinates of `γ ∈ SL₂(ℤ)` are `2β̄` and `2α`.
  - `Σ_γ ᾱ^{−k}` is the shifted convolution of `θ²` (σ-type) against the CM form
    `θ_k = ¼Σ α^k q^{Nα}`.
  - It equals `(8π/(k−1)) Σ_f |f(i)|²/⟨f,f⟩`.
  - `f(i) ∈ ℚ·(ϖ/π)^k`, and `L(f × θ_k, k) = 2^{2k−2}π^{k+1}|f(i)|²/(k−1)!`.
  - Both sides vanish for `k ≡ 2 (4)`.
- **Status.**
  - Lean: the count, the even-energy weighted sum and the vanishing of moments
    (`Hub/FrameCount.lean`).
  - Numerical at `k = 12, 16, 20`: the kernel identity, the Chowla–Selberg values and the central-value
    formula (`scripts/numerics/frame_bergman_at_i.py`).
  - Write-up: `CS-FRAMES.md`.
- **Classical link.** Petersson's kernel; Zagier 1977; Chowla–Selberg; BDP.
- **Could parallel.** The same chain at conductor 6 is CS-PADIC §8a–8b. The Maass version with
  `|u_j(i)|²` is a third case of the sign pattern.

### 1.20 `SL₂(ℤ)` as Gaussian pairs, and the level-12 Hauptmodul as a σ-series (2 Dec 2026)
- **Statement.**
  - `γ ↦ (A, B) = (2α, 2β)` is a group-law-preserving bijection from `SL₂(ℤ)` onto
    `{(A, B) ∈ ℤ[i]² : N(A) − N(B) = 4, A ≡ B̄ mod 2}`.
  - The frame energy is `N(B) = 2 cosh d(i, γi) − 2`.
  - Separately, `D log t = −φ(−q²)²φ(−q⁶)²` for the `X₀(12)` Hauptmodul `t`. Its σ-expansion is
    Liouville's formula for `x² + y² + 3z² + 3w²`.
- **Status.**
  - Lean: `Hub/CayleyFrame.lean` (bijection, product law, inverse, stabiliser, cosh) and
    `Hub/FrameCount.lean` (`frame_moment_one_mod_four`).
  - The `t` identity is asserted to `q^400` (`scripts/numerics/hauptmodul12_sigma.py`); it is not in Lean.
  - Write-up: `CS-FRAMES.md` §2 and §7.
- **Classical link.** The Cayley transform and `SU(1, 1)`; Liouville's eight-term formulas for quaternary
  forms; Fine's theta identities.
- **Could parallel.** The level-3 analogue `θ log(c³/b³) = a²` (S56 CubicSystem) is already in Lean. The
  same Cayley coordinates over `ℤ[ρ]` would give the hexagonal frame at `ρ`.

### 1.21 The hexagonal frame at `ρ`, and Liouville's formula through `ℤ[ρ]/2` (2 Dec 2026)
- **Statement.**
  - At `ρ` the Cayley coordinates times `√−3` lie in `ℤ[ρ]`, with `N(A) − N(B) = 3`. The frame count is
    `36/18/0·(1⋆χ₋₃)(n)(1⋆χ₋₃)(n + 3)`.
  - The moments vanish unless `6 ∣ k`, and `cosh d(ρ, γρ) = 1 + 2n/3`.
  - The Bergman kernel at `ρ` has the same constant as at `i`. The central values over `ℚ(√−3)` are
    `2^{2k+1}π^{k+1}y₀^k|f(ρ)|²/(3^{5/2}(k − 1)!)`.
  - Separately, `3φ(q)φ(q³) = a(q) + 2a(q⁴)` by `ρ` cycling `𝔽₄ˣ`. This is the weight-one half of
    Liouville's formula for `x² + y² + 3z² + 3w²`.
- **Status.**
  - Lean: `Hub/HexCayley.lean`, `Hub/HexFrameCount.lean`, `Hub/HexSublattice.lean`.
  - Lean (later, 99e9010): the whole of Liouville's formula, `Hub/LiouvilleTwelve.lean`
    (`three_mul_ncard_Q`: classes in `𝔽₄²` plus the norm-doubling similitude `(u, v) ↦ (u + v, u − v)`) and
    `Hub/LiouvilleSigma.lean` (`liouville_twelve`, via S56 `thetaHex_sq`). (IIa), (IIb) were bypassed.
  - Asserted: the spectral side (`scripts/numerics/frame_bergman_at_rho.py`).
  - Write-up: `CS-FRAMES.md` §8–§10.
- **Classical link.** The Cayley transform at a CM point; Chowla–Selberg; Waldspurger and BDP;
  Liouville; the Borweins' cubic theta functions.
- **Could parallel.** Every class-number-one discriminant. With class groups, CS-PADIC §8. The genus-2
  frame at `iI₂` (CS-FRAMES §9).

### 1.22 `Sp(2g, ℤ)` as Gaussian matrix pairs; the energy matrix as Cartan projection (2 Dec 2026)
- **Statement.**
  - `M ↦ (P̃, Q̃) = ((A + D) + i(B − C), (A − D) − i(B + C))` is a bijection from `Sp(2g, ℤ)` onto
    `{P̃P̃ᴴ − Q̃Q̃ᴴ = 4, P̃Q̃ᵀ = Q̃P̃ᵀ, P̃ ≡ Q̄̃ mod 2}`, with a group law.
  - `tr(Q̃Q̃ᴴ) = ‖M‖² − 2g`.
  - On `SL₂(ℤ)^g`, `E = Q̃Q̃ᴴ` is diagonal.
  - (Asserted, exact) `charpoly(MMᵀ)(x) = x^g·charpoly(E)(x + 1/x − 2)`: `E` is the Cartan projection
    of `M`.
  - The stabiliser of `iI₂` has order 32 (`μ₄ ≀ S₂`).
- **Status.**
  - Lean: `Hub/SiegelCayley.lean` (3630fb6).
  - Asserted: `scripts/numerics/siegel_frame_genus2.py` (brute force over `Sp(4, ℤ)` to trace 6, and the
    Cartan identity).
  - Write-up: CS-FRAMES §11.
- **Classical link.** The Cayley transform of Siegel's half space onto the generalised disc; the
  Cartan (`KAK`) decomposition; `Aut(E_i × E_i)`; Hermitian modular forms over `ℚ(i)` (Braun, Krieg).
- **Could parallel.**
  - Done 2 Dec night, CS-FRAMES §11.3:
    - S62's `x` (`det G = (d − a) − i(b + c)`, `x = Im(Ḡ₀₀G₁₀)`, independent of `E₀₁`);
    - multiplier `m`;
    - the `ρ` version (`HexSiegel`);
    - Gram/Cartan as theorems;
    - stabiliser = 32.
  - Open: `N(E)` through S65's local densities.

### 1.23 Liouville's step is the prime `1 + i` of `ℤ[ζ₁₂]` (2 Dec 2026, night)
- **Statement.**
  - `ℤ[ρ]² = ℤ[ζ₁₂]` as a `ℤ[i]`-module, with `N((a + bi)p) = (a² + b²)N(p)`.
  - The ideal `(1 + i)` is the isotropic line `{z₁ ≡ z₂ mod 2}`, and `(1 + i)² = (2)`.
  - Liouville's lattice identity reads `3·#Q(n) = #T(n) − 2·#(𝔭 ∩ T(n)) + 4·#(𝔭² ∩ T(n))`.
  - In genus-one Cayley terms, Liouville's map is the multiplier-2, energy-0 frame `P̃ = 2(1 − i)`.
- **Status.** Lean: `Hub/LiouvilleZeta12.lean`, `SiegelLinks.liouville_frame` (90e7b76, a898c73).
- **Classical link.** `2 = −i(1 + i)²` ramifies in `ℚ(i)` and is inert in `ℚ(√−3)`, so in `ℚ(ζ₁₂)`,
  `2 = 𝔭²` with residue degree 2. It is the unique prime above 2 of `ℤ[ζ₁₂]`, the ring over whose ideals S69 writes `L(ψ)`.
- **Could parallel.**
  - The other quaternary forms of level 12 (`x² + 3y² + 3z² + 9w²`, …) through the primes above 3.
  - Hecke operators at inert primes for `U(2)` over `ℚ(√−3)`.

### 1.24 The genus-2 count is a symmetric square root of `E(E + 4)` (2 Dec 2026, late)
- **Statement.**
  - For `M ∈ Sp(2g, ℤ)` put `𝒱 = P̃Q̃ᵀ`. Then `𝒱` is symmetric, `𝒱𝒱ᴴ = E(E + 4)`, `E𝒱 = 𝒱Ē`, and
    `𝒱 ≡ Ē (mod 2)`.
  - `(E + 2, 𝒱)` is the Cayley frame of the Gram matrix `S = MMᵀ`, i.e. of the point `M(iI_g)`.
  - Each fibre of `M ↦ (E, 𝒱)` is a coset of `U_g(ℤ[i])`, which has 32 elements in genus two.
  - So `N(E) = 32·#Sym(E)`, where `Sym(E)` is the set of symmetric Gaussian `𝒱` with the three
    properties. Genus one: `#{γ : N(B) = n} = 4·#{v : |v|² = n(n + 4), v ≡ n (2)}`.
- **Status.**
  - Lean: `Hub/SiegelCount.lean`, all statements except `Sym(E) ⊆ image`.
  - That inclusion uses the classical fact that positive unimodular forms of rank 4 are sums of four
    squares; the equality is asserted for `tr E ≤ 11` (`scripts/numerics/siegel_count_genus2.py`).
- **Classical link.**
  - `E ∈ Herm₂(ℤ[i]) = NS(E_i × E_i)`, with `tr E = E·θ` and `2 det E = E²` (Néron–Severi of a CM
    square).
  - The genus-one form is the hyperbolic lattice-point count at `i` as a representation number.
- **Could parallel.**
  - For distinct eigenvalues, a relative norm equation in `ℚ(√D, i)` summed over ideal classes of
    `ℤ[i][E]`: the Hilbert-modular (real multiplication) side. Matched in class-number-one cases only.
  - Scalar `E`: Siegel/Hermitian local densities (S65).
  - The hexagonal frame at `ρI_g` (`HexSiegel`) should give the same with `ℤ[√−3]` and `E(E + 12)`.

### 1.25 Genus-two counts at `iI₂` are ideal counts in `ℚ(√D, i)` (2 Dec 2026, night)
- **Statement.**
  - For `E` with irrational eigenvalue `e ∈ F = ℚ(√D)` and `K = F(i)`:
    `N(E)/32 = ½|μ_K|·#{𝔫 ⊂ O_K : 𝔫·c(𝔫) = (e(e + 4)), 𝔫 ∈ [𝔟_E]⁻¹}`, with
    `𝔟_E = 𝔞/c(𝔞)` for the ideal `𝔞` that `ℤ[i]²` becomes under `E`.
  - The number of `E` with a given spectrum is `8·h(K)/h(F)`.
- **Status.**
  - The bijection `𝒱 ↔ w ∈ 𝔟_E` with `N_{K/F}(w) = e(e + 4)` is argued in CS-FRAMES §11.5.
  - Asserted: the identity for 344 energies (`tr ≤ 11`), and the count of `E` for 2122 spectra, both
    for `D ≡ 1 (4)` squarefree (`scripts/numerics/siegel_count_norms.py`).
  - The parity halving is observed only. `D` even, non-squarefree `D` and square `D` are open.
- **Classical link.**
  - Latimer–MacDuffee (matrices with given characteristic polynomial ↔ ideal classes).
  - CM theta series of `K/F` and Hilbert modular forms of weight one.
  - The relative class number `h⁻(K)`.
  - Genus one is `r₂(n(n + 4))`, the theta series of `ℤ[i]`.
- **Could parallel.**
  - The hexagonal frame at `ρI₂` with `ℚ(√D, √−3)` and `e(e + 12)`.
  - `ℚ(√3)` gives `K = ℚ(ζ₁₂)`, the S67/S69 field (CS-FRAMES §11.6, asserted).
    - The energies with spectral field `ℚ(√3)` count generators of ideals of `ℤ[ζ₁₂]` of relative
      norm `e(e + 4)`. The weight at `𝔭 = (1 + i)` is fixed by `v₂(det E)` (1.26).
    - Ideals prime to `𝔭` never contribute, so `D = 12` itself is empty.
    - `𝔭` is the prime of Liouville's step (1.23).

### 1.26 The parity condition is `𝒱 ≡ E (mod 2)`, and at 2 it carries no character (2–3 Dec 2026)
- **Statement.**
  - For every `M ∈ Sp(2g, ℤ)`, `𝒱 ≡ E (mod 2)`. If `E = 2E'`, then `𝒱 = 2𝒱'` with
    `𝒱'𝒱'ᴴ = E'(E' + 2)`.
  - In genus two, with `E = (a b; b̄ c)`, a parity-compatible frame needs `c·Im b ∈ (b, b̄, c − a)`.
  - When this criterion holds and the conductor of `ℤ[i][e]` is a power of 2:
    `N(E) = 32·w(E)·#{𝔫 : 𝔫c(𝔫) = (m), 𝔫𝔟_E has an exact-norm generator}`. The weight `w(E)` is
    the stabiliser of the parity coset in `μ_K`, and `4 | w(E)` exactly when `E ≡ 0 (mod 1 + i)`.
  - Over `ℚ(ζ₁₂)`: `N(E) > 0` forces `v₂(det E)` even and at least 2. The criterion fails exactly
    when `v₂(det E) = 0`.
- **Status.**
  - Lean: `Vt_sub_energy`, `Vt_halve`, `parity_criterion_two` (`Hub/SiegelCount.lean`).
  - Proved by an exhaustive search mod 8: the case `v₂(det E) = 0`.
  - The rest is asserted for `ℚ(ζ₈)`, `ℚ(ζ₁₂)` and `D ≡ 1 (4)` squarefree
    (`scripts/numerics/siegel_count_two_adic.py`, CS-FRAMES §11.7–11.8).
- **Classical link.**
  - Genus one: `v ≡ n (mod 2)` in `#{γ : N(B) = n} = 4·#{v : |v|² = n(n + 4), v ≡ n (2)}`.
  - Anticyclotomic (ring class) characters of CM extensions.
  - Gauss and Dedekind on orders and conductors.
- **Could parallel.**
  - At odd `p | f/2`, the weights vary between ideals: ring class characters of `ℤ[i][e]`, whose
    theta series are CM forms of `K/F`.
  - At 2, `μ_K` absorbs the anticyclotomic group in every family tested.

### 1.27 Frame counts at the centre are Dedekind-zeta coefficients (3 Dec 2026)
- **Statement.**
  - Genus one: `#{γ ∈ SL₂(ℤ) : Σ γ_{kl}² = n + 2}` is `8·(1 ⋆ χ₄)(n(n + 4))` for `n` odd and
    `16·(1 ⋆ χ₄)(n'(n' + 2))` for `n = 2n'`.
  - Genus two: `N(E)` is `32·w(E)` times a coefficient of `ζ_K/ζ_F` on one ideal class (1.25, 1.26).
- **Status.**
  - Genus one: asserted for `n ≤ 60` (`siegel_count_genus2.py`). The proof is the substitution
    `u = (a + d) + i(b − c)`, `v = (a − d) + i(b + c)`.
  - Split energies `N(diag(n₁, n₂)) = 2N₁(n₁)N₁(n₂)` (`n₁ ≠ n₂`): asserted for `tr ≤ 11`.
  - `E𝒱 − 𝒱E = −2i·𝒱·Im E` in Lean (`energy_Vt_commutator`). CS-FRAMES §11.0.
- **Classical link.**
  - Jacobi's `r₂ = 4(1 ⋆ χ₄)`.
  - Hyperbolic lattice-point counting at the point `i` (the energy is `2cosh d − 2`).
  - Dedekind zeta quotients of CM extensions.
- **Could parallel.**
  - The June identity "`ζ ⋆ χ` counts lattice points", one rung up (`ℚ → F`, `ℚ(i) → K`).
  - Additive clock (shells `n`) against multiplicative clock (the count on a shell), the Cauchy and
    Dirichlet algebras of S25, with the Mellin transform between them.
  - Scalar energies `nI` give quaternion-type counts (open).

### 1.28 Every ideal counts at 2; genus characters wait for genus three (3 Dec 2026)
- **Statement.**
  - Genus two, `ℤ[i][e]` maximal at 2 (all odd `D`), criterion holding: every candidate ideal
    contributes, all with the same weight.
  - For odd `D`, parity keeps exactly half of the integral `𝒱`: `N(E) = 16·#{𝒱 integral}`. This
    proves the halving of 1.25.
  - In genus `g`, with `disc(charpoly E)` odd, the same holds when `e` is a unit at no more than one
    prime of `F` above 2.
  - When it is a unit at two or more such primes (possible from `g = 3`), a genus character of `K/F`
    at the ramified primes over 2 decides which ideals count.
- **Status.**
  - Lean (every genus): `parity_class_relations` (the linear criterion) and `norm_mod_four`
    (parity forces `𝒱𝒱ᴴ ≡ E(E + 4) (mod 4)`).
  - By hand: Hensel and Hilbert 90 at 2 (CS-FRAMES §11.9). Finite checks of the local lemmas, of the
    genus-two `D`-odd case mod 4, and of the ramified maximal case `ℚ₂(ζ₈)`, `ℚ₂(ζ₁₂)`
    (`siegel_count_two_adic.py` (e)–(h)).
  - Open: non-maximal orders at 2, and the genus-three prediction.
- **Classical link.**
  - Hensel's lemma; Hilbert 90; `(1 + i)/(1 − i) = i`.
  - Gauss's genus theory, for the predicted character.
  - Latimer–MacDuffee and Taussky–Zassenhaus for the field picture in every genus.
  - Positive unimodular lattices of rank `≤ 7` are `ℤⁿ`: every parity solution comes from some `M`
    for `g ≤ 3`, but not always from `g = 4` (`E₈`).
- **Could parallel.**
  - Genus one's `v ≡ n (2)` keeps half of `{v : |v|² = n(n + 4)}` for `n` odd, by the same proof.
  - The determinant sends a genus-`g` frame to a genus-one frame for `(det E, det(E + 4))`.

### 1.29 Genus two sits inside genus three; genus three adds a class-group character at 2 (3 Dec 2026)
- **Statement.**
  - For disjoint spectra `N₃(E₂ ⊕ n) = 3·N₂(E₂)·N₁(n)`; in general `N_{a+b} = C(a + b, a)·N_a·N_b`.
  - On indecomposable genus-three energies whose characteristic polynomial is `≡ x³ + 1 (mod 2)`,
    the candidate ideals of `K = F(i)` split by a character `ψ` of `Cl(K)/i(Cl(F))` with
    `ψ(𝔓₁) = −1`. `N₃(E)` can then vanish while integral solutions exist.
- **Status.**
  - Asserted (`siegel_count_genus3.py`, `tr E ≤ 9` and shifted families).
  - The class rule is proved by hand (Hilbert 90, ambiguous classes; CS-FRAMES §11.11).
  - The block part is in Lean for every split `a + b` (1.30); the class rule is not.
- **Classical link.**
  - Sylvester's equation; Hilbert 90.
  - Genus theory and Chevalley's ambiguous classes.
  - For `disc F = 229`, `ψ` is the genus character of `K(√ε)/K`, with `ε` a unit of the cubic field.
- **Could parallel.**
  - Genus one, two and three as a tower: each genus adds the 2-adic structure the previous one cannot
    see:
    - genus one: `v ≡ n (2)`;
    - genus two: the criterion and the stabiliser;
    - genus three: an unramified class character.
  - The sign is set by a unit of `F`, as the S68 root numbers are set by local constants.

### 1.30 Frames as module maps: blocks split in every genus (3 Dec 2026)
- **Statement.**
  - An energy `E` makes `ℤ[i]^g` a module `M_E` over `R = ℤ[i][x]`, and a frame is a symmetric
    `R`-linear map `M_E^∨ → M_E` with a norm equation and a parity condition.
  - Sylvester: if `E_a` and `E_b` share no eigenvalue, `Hom_R` between their modules vanishes. Every
    frame of `E_a ⊕ E_b` is then a product of frames, and `#𝒱(E_a ⊕ E_b) = #𝒱(E_a)·#𝒱(E_b)`.
  - `#U_g(ℤ[i]) = 4^g·g!` in every genus, so every fibre of `M ↦ (E, 𝒱)` has `4^g·g!` elements, and
    `#U_{a+b} = C(a + b, a)·#U_a·#U_b`.
  - The block embedding `Sp(2a, ℤ) × Sp(2b, ℤ) → Sp(2(a + b), ℤ)` carries energies and frames to block
    sums.
  - If `𝒱` and `i𝒱` both satisfy the parity, then `E ≡ 0 (mod 1 + i)`.
- **Status.**
  - Lean, every genus and every split: `Hub/FrameBlocks.lean`, `Hub/UnitaryCount.lean` (CS-FRAMES
    §11.12).
  - By hand: Eichler's unique decomposition gives "every frame of each block is realised" in every genus,
    hence `N_{a+b}(E_a ⊕ E_b) = C(a + b, a)·N_a·N_b`. The rank `≤ 7` classification already gives it for
    `g ≤ 3`.
- **Classical link.**
  - Sylvester's equation (1884), via Cayley–Hamilton; `det χ_A(B) = ±Res(χ_A, χ_B)`.
  - Hilbert's syzygy theorem: `M_E` has the free resolution `x − E` (the characteristic matrix).
  - Krull–Remak–Schmidt: block energies are direct-sum decompositions, unique over the 2-adic completion.
    Krull's intersection theorem and Artin–Rees make the 2-adic completion faithful.
  - Steinitz and Latimer–MacDuffee: globally the pieces are known only up to ideal class, which is where
    the genus-three character `ψ` (1.29) lives.
  - Eichler (1952): unique decomposition of positive definite lattices.
  - Witt's restriction and Garrett's pullback (S62) on the modular-forms side. The diagonal of `ℍ₂` is
    the zero locus of `χ₁₀` (Igusa), seen in `φ₁₀,₁ = η¹⁸ϑ₁²` (S66).
- **Could parallel.**
  - Hilbert's basis theorem for the ring of Siegel modular forms (Igusa's generators; `χ₃₅²` as the
    syzygy) beside the module `M_E` of one energy. Both are finitely generated over a Noetherian ring.
  - Artin–Rees is Hilbert's basis theorem for the Rees algebra. So the basis theorem, the syzygy theorem,
    Krull and Artin–Rees are one engine, and class groups mark where local decomposition stops being
    global.

### 1.31 The class number formula is BSD for `𝔾_m` (3 Dec 2026)
- **Statement.** Dedekind's formula and BSD are the weight-0 and weight-1 cases of the Bloch–Kato
  Tamagawa number conjecture: `h ↔ #Ш` (locally trivial torsors, `H¹`), `R_K ↔ R_A`, `w ↔ torsion of A
  and Â`, `r₁ + r₂ − 1 ↔ rank`. The `1/w` is a `1/#Aut` weight; in genus `g` it becomes
  `#U_g(O_K) = w^g·g!`.
- **Status.** Classical; dictionary in docs/TAMAGAWA-DICTIONARY.md. In Lean (3 Dec 2026): `#U_g = w^g·g!`
  for every ring with natural norms (`ncard_unitary_of_norm`), with `ℤ` (`2^g·g!`), `ℤ[i]` (`4^g·g!`,
  `ncard_unitary`) and `ℤ[ρ]` (`6^g·g!`, `ncard_unitary_eisenstein`); `S₂(SL₂(ℤ)) = 0`
  (`cuspForm_two_levelOne_eq_zero`, from Mathlib); `φ`'s degree-one Bell factor beside `τ`'s degree-two
  one (`euler_factors_totient_tau`); the cusp as `𝔾_m` (`qParam_eq_qParam_iff`, `exists_qParam_eq`,
  `qParam_image_halfPlane`); Tate's rule for 11a1, `c₁₁ = 5 = −v₁₁(j)` (`tate_rule_curve11a2`).
  Already present before: Mathlib's dimension formula, TauCeti's `LSeries_totient`, the corpus's
  `bellSeries_tauAF` and `tamagawaNumberAt_curve11a2_primeEleven` (S48).
- **Classical link.** Weil and Ono (Tamagawa numbers, tori); Bloch 1980; Bloch–Kato 1990; Siegel's mass
  formula.
- **Could parallel.** Frame counts weighted by `μ_K` and classes (`ψ`) as a mass formula for `U_g`.

### 1.32 Glued energies: the glue is a ring class group (3 Dec 2026)
- **Statement.**
  - A glued energy, with characteristic polynomial `(x − n)q(x)` and not a block sum, is genus one and a
    rank-two piece glued along `ℤ[i]/c`, where `c = uᴴu` for the eigenvector `u`.
  - Every frame restricts on the eigenline to a genus-one frame (`|α|² = n(n + 4)`, every genus).
  - The glue removes the units `(i, 1)`: scalars on the pieces agree modulo `c`.
  - The parity of frame orbits is then a character of `Pic` of the fibre-product order. Its new part is
    `Pic(ℤ[ci])`, the forms `x² + c²y²`, and the prime over 2 flips the parity.
- **Status.** Asserted for `tr E ≤ 15` (`scripts/numerics/siegel_count_glued.py`). In Lean:
  - `IsFrame.eigen_norm`;
  - `frame_eigen_dotProduct`;
  - `glue_dvd_sub`, `glued_unit_scalar`;
  - `one_add_I_not_glued` (`Hub/GluedFrames.lean`).

  The rule is proved by hand in CS-FRAMES §11.13.
- **Classical link.**
  - Lattice gluing (Nikulin, Conway–Sloane).
  - Milnor squares for `Pic`.
  - Ring class groups (Gauss, Cox).
  - Quartic residue symbols: for `c = 7` the flip is `(d/7)₄`, since `(2/7) = +1`.
- **Could parallel.**
  - Iterated glues in higher genus (chains of eigenlines).
  - The 2-part of `h(ℤ[ci])` (Rédei-type questions) as the order of the parity character.

### 1.33 The full count `N(E)`: Eichler's step on `ℤ^{2g}` (3 Dec 2026)
- **Statement.**
  - In every genus, `N(E) = 4^g·g!·#realFrames(E)`. Finitely many `M` and finitely many frames have a
    given energy.
  - A realised block frame `𝒱_a ⊕ 𝒱_b` of `E_a ⊕ E_b` has realised blocks. Hence, for disjoint spectra,
    `N(E_a ⊕ E_b) = C(a + b, a)·N(E_a)·N(E_b)`.
  - Mechanism:
    - The Gram matrix `MMᵀ` splits.
    - Each unit vector of `ℤ^{2g}` lies wholly in one of the two orthogonal row spans, so the columns
      split.
    - `MᵀJM = J` keeps each column pair `(x_j, y_j)` on one side.
    - A rank count fixes the sizes.
    - A permutation in the stabiliser makes `M` a block sum.
- **Status.** In Lean, standard axioms:
  - `ncard_energyFibre`, `frames_finite` (`Hub/EnergyCount.lean`);
  - `mem_realFrames_of_fromBlocks`, `realFrames_fromBlocks`, `ncard_energyFibre_fromBlocks`
    (`Hub/BlockRealise.lean`).

  Account in CS-FRAMES §11.14.
- **Classical link.**
  - Eichler (1952): positive definite lattices decompose uniquely, and for `ℤⁿ` the indecomposables
    are the coordinate lines. The binomial is `#U_{a+b}/(#U_a·#U_b)`.
- **Could parallel.**
  - For `ℤ[ρ]` (hexagonal frames), the same argument with `μ₆` should give `6^g·g!` in place of
    `4^g·g!`.
  - For glued energies, the realised frames are not products. The fibre-product order of 1.32 then
    replaces the binomial.

### 1.34 Frames are principal polarizations on `E_i^g`; the Gaussian `E₈` (3 Dec 2026)
- **Statement.**
  - A frame `(E, 𝒱)` with `E ≥ 0` is a unimodular positive definite Hermitian `ℤ[i]`-lattice of rank
    `g` with a symplectic basis. Equivalently, it is a principal polarization on `E_i^g`.
    - Gram matrix: `S = frameGram E 𝒱`.
    - Complex structure: `K = S⁻¹J`.
  - It is realised by `Sp(2g, ℤ)` exactly when the lattice is the standard one: the product
    polarization.
  - Every frame is realised for `g ≤ 3`, but not from `g = 4` on. The first exception is the Gaussian
    `E₈` at `E = 2·I₄`, `𝒱 = 2·(0 A; Aᵀ 0)` with `AAᴴ = 3`.
  - In genus four, a frame is realised exactly when its Gram matrix has an odd diagonal entry.
- **Status.**
  - In Lean (`Hub/GaussianE8.lean`, standard axioms):
    - the parity obstruction in every genus;
    - the `E₈` frame, with a certificate against `CartanMatrix.E 8`;
    - unrealised frames in every genus `≥ 4`, via Eichler's step;
    - `frameGram = MMᵀ`.
  - By hand: `g ≤ 3`. TauCeti has the rank `≤ 7` classification; the bridge is not written.
  - Asserted: the census of `2·I_g` (`scripts/numerics/frames_gaussian_e8.py`).

  Account in CS-FRAMES §11.15.
- **Classical link.**
  - Principal polarizations on `E^g` and unimodular Hermitian forms (Hayashida–Nishi 1965).
  - Mordell's `E₈`.
  - Elliptic fixed points of `Sp(2g, ℤ)` (Gottschling 1961 for `g = 2`).
- **Could parallel.**
  - Over `ℤ[ρ]` (the hexagonal frames), the same question is about principal polarizations on `E_ρ^g`.
    The prediction made here, that the Eisenstein `E₈` would give the first exception in genus four, was
    wrong. The Eisenstein `E₈` carries a `(1, 1, 3, 3)` polarization, not a principal one. The first
    exception at `ρ` is the Coxeter–Todd lattice in genus six (1.36).
  - The Schottky form (S44) at the `E₈` point decides whether that polarized `E_i⁴` is a Jacobian.
    Done in 1.35: it is Varley's fourfold, not a Jacobian.

### 1.35 Realised frames are the Jacobian points; the `E₈` frame is Varley's fourfold (3 Dec 2026)
- **Statement.**
  - A frame is Beauville's Gaussian lattice (`ℤ^{2g}`, `S`, `i = K = J·S`) with a chosen symplectic
    basis.
  - It is realised exactly when `K` is `Sp(2g, ℤ)`-conjugate to `J`.
  - Equivalently, its principally polarized abelian variety lies in the closure of the Jacobian locus.
    In genus four, that is exactly when Schottky's form vanishes at its period point.
  - The `E₈` frame is Varley's fourfold.
    - Its automorphism group is `G₃₁`, the centraliser of Springer's regular element of order 4 in
      `W(E₈)`.
    - Its even theta constants have `θ⁸ = (0, c, c/16)` on the orbits of sizes `(10, 6, 120)`.
    - So `J/f₄² = 35/81` there. This is proved (CS-FRAMES §11.17): `|θ|²` is a signed theta series of
      `E₈` at `τ = i/2`, the `E₄` values at `2i`, `i/2` and `(1+i)/2` give the magnitudes, and
      Riemann's quartic relation fixes the phase.
- **Status.**
  - In Lean (`Hub/FrameComplex.lean`, standard axioms):
    - `K² = −1`, `KᵀSK = S` and `K ∈ Sp`;
    - `frameGram_inj`;
    - `mem_realFrames_iff_conj`;
    - the `E₈` frame's `K` on the simple roots (`e8Gauss`).
  - By hand: realised ⟺ on the Jacobian locus (Beauville §4.2 with unique decomposition).
  - Asserted (`scripts/numerics/frames_schottky.py`): the group of order 46080 generated by 60 complex
    reflections, the exact period point in `ℚ(i)`, and the orbit pattern. Schottky values are printed.
  - Code route (4 Dec 2026, script (h), CS-FRAMES §11.20): `√2·E₈` as Construction A over `ℤ[i]` with
    `P·K = i·P`. The characteristic signs factor over `ℤ[i]⁴` with eighth roots of unity (asserted). The
    enumerators are `2θ₃⁴θ₄⁴ : 0 : 2θ₃⁸` (printed). The ratio 2 is `θ₃(i)⁴/θ₄(i)⁴ = |1 + i|²`. Not in Lean.

  Account in CS-FRAMES §11.16 and §11.20.
- **Classical link.**
  - Beauville, *Abelian varieties associated to Gaussian lattices* (arXiv:1112.2843).
  - Varley (1986); Debarre (1987).
  - Igusa (1981), Schottky's form.
  - Carter (1972), uniqueness of `i` on `E₈`.
  - Springer (1974), regular elements: `d = 30` is the Coxeter (Petrie) plane of the June atlas, and
    `d = 4` is our tangent space `ℂ⁴`.
  - Shephard–Todd, `G₃₁` and `G₃₂`.
- **Could parallel.**
  - The Eisenstein `E₈` at `ρ`: a fourfold with automorphism group `G₃₂`, but `(1, 1, 3, 3)`-polarized.
    The principal analogue at `ρ` is the Coxeter–Todd sixfold (1.36).
  - The Leech lattice with its `i` (Beauville, Example 2): a Gaussian polarization on `E_i^{12}`; its
    theta constants are in 1.37.
  - Step 1 of CS-FRAMES §11.17 (`|θ_m|²` as a signed lattice theta series at `i/2`) works for every
    frame. It should give the thetanulls of the Eisenstein `E₈` and of the genus-six frames the same
    way.

### 1.36 Frames at `ρ`: the Eisenstein `E₈` is not principal; the Coxeter–Todd sixfold (3 Dec 2026)
- **Statement.**
  - A hexagonal frame is an integral symmetric `G` with `G J G = 3J` and `G ≡ J (mod 2)`.
    - Equivalently, it is a principal polarization on `E_ρ^g`: a unimodular Hermitian `ℤ[ω]`-lattice
      with a symplectic basis.
    - The real Gram matrix is `S = G/√3`.
    - The realised frames are `M G₀ Mᵀ` with `G₀ = (2 −1; −1 2)`, the base point `ρ·1`.
  - A realised frame has a vector of norm `2`. A unimodular `G` is never a frame, since a frame has
    `det G = ±3^g`.
  - The Eisenstein `E₈` (`E₈` with a fixed-point-free `ω`) is a `(1, 1, 3, 3)`-polarized `E_ρ⁴`, with
    automorphism group `G₃₂`. Its principal neighbours are all `ℤ[ω]⁴`.
  - Every frame at `ρ` is realised for `g ≤ 5`: for `g ≤ 4` by Hermite's constants, for `g = 5` by
    Feit.
  - The first unrealised frame is the Coxeter–Todd lattice `K₁₂` in genus six.
    - Its automorphism group is `G₃₄` (order 39191040).
    - The period point lies in `M₆(ℚ(√−3))`.
    - No thetanull vanishes there. `|θ|² = 1 : 1/3 : 1/9` on the orbits of sizes 1, 378 and 1701 of
      the even characteristics: proved (4 Dec 2026) from the hexacode and one CM value of the cubic
      theta function, `T(τ₀) = (1 + √−3)·T(2i/√3)`.
  - `E₈ ⊗ ℤ[ω]` is an unrealised frame in genus eight.
- **Status.**
  - In Lean (`Hub/HexFrames.lean`, standard axioms):
    - the definitions, and the action of `Sp(2g, ℤ)`;
    - the norm-2 vector of realised frames;
    - the unimodular obstruction and `E₈`;
    - the certificate for `(1, 1, 3, 3)`;
    - `k12Frame` as a frame, and its non-realisation.
  - Asserted (`scripts/numerics/frames_eisenstein.py`):
    - the group orders;
    - `Z` exact;
    - the orbits;
    - the class sums of `K₁₂/2K₁₂`;
    - the Hadamard relation `T₀ = 6T₄ + 32T₆ + 27T₈`;
    - `Θ_{K₁₂} = a⁶ − (4/3)a³c³ + (4/3)c⁶`.
  - Printed only: the theta constants and `Θ(τ₀)/Θ(4τ*) = 1024/79`.
  - In Lean (`Hub/K12Theta.lean`, 4 Dec 2026, standard axioms): `k12_theta_ratios`, the ratios
    `3F₄ = F₀`, `9F₈ = F₀`, `F₀ = (16/3)A⁶ ≠ 0` for the signed lattice sums `F_m`.
  - In Lean (`Hub/ThetaPoisson.lean`, `Hub/K12ThetaConst.lean`, 4 Dec 2026, standard axioms): the
    Poisson identity for `|θ[a, b](Z)|²` in every genus, the period point of a frame
    (`S_Z = G/c`), and `k12_thetaNull_ratios`: `3|θ[m₄]|² = |θ[0]|²`, `9|θ[m₈]|² = |θ[0]|²`,
    `θ[0] ≠ 0` at the Coxeter–Todd point. Not in Lean: the orbit decomposition.

  Account in CS-FRAMES §11.18 and §11.19.
- **Classical link.**
  - Grushevsky, *The Coxeter–Todd abelian sixfold, `Γ₀₀`, and big Schottky* (arXiv:2611.02013,
    1 Nov 2026): this sixfold, not a Jacobian, no even thetanull vanishing.
  - Feit (1978): unimodular Hermitian `ℤ[ω]`-lattices up to rank 12, where this lattice is `U₆`.
  - Coxeter–Todd (1953).
  - Mitchell (1914); Conway–Sloane (1983), `6·PSU₄(3)·2`.
  - Shephard–Todd, `G₃₂` and `G₃₄`.
  - Hermite's constants up to dimension 8 (Blichfeldt).
- **Could parallel.**
  - The prime `2`, not the isogeny of degree `3⁶`, proved `1 : 1/3 : 1/9`: the hexacode turns the
    genus-six sums into weight enumerators in two coset sums `A`, `B`, and `A/B = ±√−3`. The same
    move should work for any Construction-A frame (`E₈` at `i` from the Hamming code). It does not
    reach the Leech lattice over `ℤ[ω]`, which is not principal (1.37).
  - The pair Varley (`i`, genus 4, `G₃₁`) and Coxeter–Todd (`ρ`, genus 6, `G₃₄`) as the first
    unrealised frames of the two CM points.
  - The step between orbits of `|θ|²` is the norm of the ramified prime: `|√−3|² = 3` at `ρ` and
    `|1 + i|² = 2` at `i` (CS-FRAMES §11.20).
  - Why the code proof is cleaner at `ρ`: hexagonal frames have `G ≡ J (mod 2)`, an `Sp(2g, ℤ)`-invariant
    condition. Gaussian frames have `G ≡ J·K`, so at `i` the signs need eighth roots of unity and
    two-variable coset sums.
  - ~~The Leech lattice over `ℤ[ω]` (rank 12) as a frame in genus 12.~~ Corrected 4 Dec 2026 (1.37): it
    is unimodular, so it is `(1⁶, 3⁶)`-polarized, like the Eisenstein `E₈`. The genus-12 Leech frame lives
    at `i`.

### 1.37 The Leech lattice: `(1⁶, 3⁶)` at `ρ`, principal at `i` (4 Dec 2026)
- **Statement.**
  - At `ρ`, the complex Leech lattice `Λ` (built from the ternary Golay code, automorphism group `6·Suz`)
    has Riemann form of type `(1⁶, 3⁶)`. The obstruction is `det G = 1 ≠ 3¹²`, the same as for the
    Eisenstein `E₈`.
    - Its principal neighbours are `θΛ + C` with `C` a Lagrangian of `Λ/θΛ ≅ 𝔽₃¹²`. None has a vector of
      norm 2, so none is realised.
    - One of them is `K₁₂ ⊕ K₁₂`: the Leech lattice is two Coxeter–Todd lattices glued along `𝔽₃⁶`.
    - The Golay coordinates give an indecomposable one, with 1188 vectors of norm 4.
  - The 196560 minimal vectors fill 65520 classes of `Λ/θΛ`, three to a class.
  - `Θ_Λ(τ₀) = 15·Θ_{K₁₂}(τ₀)²` at the Coxeter–Todd frame point `τ₀ = 1/2 + i/(2√3)`. This follows from
    the Borweins' `E₄ = a⁴ + 8ac³`, `Δ = b⁹c³/27` and `a(τ₀) = 0`.
  - At `i`, the Leech lattice with `i = ε_S·π` is a principal frame in genus 12 (Beauville).
    - `π` is a fixed-point-free involution in `M₂₄`, and `S` a dodecad swapped with its complement.
    - `|U(Λ, i)| = 2012774400 = 8|G₂(4)|`.
    - The 8390656 even theta constants fall into six orbits, of sizes 262080, 1965600, 2016, 4193280,
      1965600 and 2080. On them `|θ|²` is in the ratio `2 : 1 : 1 : 1/2 : 0 : 0` (numerics).
    - So 1967680 even thetanulls vanish, and the steps are again `|1 + i|² = 2`.
- **Status.** Script `scripts/numerics/frames_leech.py`: all of the above is asserted exactly except the
  `|θ|²` ratios, which are printed. Account in CS-FRAMES §11.21.
  - Lean at `i`, parked 4 Dec 2026: `Hub/LeechFrame.lean` (integer certificates) and
    `Hub/LeechGolay.lean` (the 4096 Golay words give `128 : 64 : 32 : 0` at four characteristics) are
    built. The analytic step to `|θ|² = 4 : 2 : 1 : 0` is a draft in `tau-track/parked/LeechTheta.lean`.
- **Classical link.**
  - Complex Leech lattice: Conway–Sloane, *SPLAG*; Wilson (1983), `6·Suz`.
  - Beauville (arXiv:1112.2843), Example 2.
  - The Borweins' cubic theta functions (Borwein–Borwein–Garvan); `Θ_Λ = E₄³ − 720Δ`.
  - No unimodular Hermitian `ℤ[ω]`-lattice of rank 12 has trace minimum 6: Feit (1978), as cited by Nebe
    (arXiv:1910.06587, §8).
- **Could parallel.**
  - The ladder by codes: hexacode → `K₁₂` at `ρ`; Hamming → `E₈` (Varley) at `i`; Golay → Leech at `i`.
  - The `i`-fixed characteristics: 4096 = 2080 + 2016, the split of genus-6 characteristics. There the
    theta constants are 0 and 1.
  - `Θ_Λ/Δ = j − 720` gives `−720` at `ρ` and `1008` at `i`. The `τ`-side constants of the Leech lattice
    (65520, 691) are what the frame points see.

### 1.38 Quaternions on `E₈` and `E₈ ⊕ E₈`; the Leech lattice only Lipschitz (4 Dec 2026)

- **Status.** PARI checks with exact integer matrices (CS-FRAMES §11.22). In Lean 4 Dec 2026
  (`Hub/E8Hurwitz.lean`): the Hurwitz action `e8Hurwitz`, the similitude law, `E₈ = 𝒪e₁ ⊕ 𝒪e₂`, a
  commuting `c` with `c² = −1`, and the swap on `E₈ ⊕ E₈`. The commutant counts are asserted by
  `scripts/numerics/e8_hurwitz.py`, not in Lean.
- **Statement.**
  - `E₈` carries Hurwitz quaternions. Their commutant has order 1920. It contains 140 commuting
    square roots of `−1`, which give `ℍ ⊗ ℂ`, and 10 commuting square roots of `+1`.
  - On `E₈ ⊕ E₈` the commutant is the commutant on `E₈`, squared, extended by the swap of the summands. The
    swap gives the split-biquaternion algebra `ℍ ⊕ ℍ`.
  - On the Leech lattice with Beauville's `i`, only the Lipschitz order is found. The commutant has order
    24 192 = 2·|G₂(2)|. It has no commuting square root of `−1`.
- **Classical link.** The Hurwitz order and `E₈` (Coxeter; Conway–Sloane, *SPLAG*). Wilson's quaternionic
  Leech lattice, with group `2·G₂(4)`. `G₂` is the automorphism group of the octonions.
- **Could parallel.**
  - Left and right quaternion multiplication generate `ℍ ⊗ ℍ^op ≅ M₄(ℝ)`, which corresponds to
    `SO(4) = SU(2) × SU(2)`.
  - The same splitting gives self-dual and anti-self-dual 2-forms. TauCeti has `Riemannian/SelfDual/`.
  - `G₂` manifolds: `G₂` is the stabiliser of a spinor of `Spin(7)`, and of the 3-form `φ` and its dual
    4-form `∗φ`.
  - `E₈ ⊕ E₈` versus `D₁₆⁺`: the two lattices are first separated in genus 4, by Schottky's `J` (S44).

### 1.39 The Serre point: Siegel theta series are thetanulls of tensor products (4 Dec 2026)

- **Status.** In Lean, 4 Dec 2026 (`Hub/SerrePoint.lean`, steps B3 and B4 of `REVIEW-2026-12-04` §4.2):
  `siegelTheta_eq_thetaNullChar` (`Θ_L(Z) = θ(Z ⊗ G)` for any basis of `L`), `siegelTheta_e8`
  (`Θ_{E₈}(Z) = θ(Z ⊗ C₈)` in the simple-root basis), `schottky_eq_serrePoint`
  (`J⁽ⁿ⁾(Z) = θ(Z ⊗ (C₈ ⊕ C₈)) − θ(Z ⊗ G_{D₁₆⁺})`). Lattice isometries to `Sp(2rh, ℤ)`: by hand.
  Step B5, same day: `J⁽⁴⁾ ≠ 0` with no input (`Hub/SchottkyCount.lean`, `schottky_four_ne_zero`), so the two
  tensor products `A ⊗ (E₈ ⊕ E₈)` and `A ⊗ D₁₆⁺` have different thetanulls for some fourfold `A`. The witness
  is the `D₄` coefficient, by kernel counts of root configurations (`Hub/D4Count.lean`).
  Step B7, same day (REVIEW-2026-12-04 G2, G5):
  - `Hub/CodeTheta.lean`: in genus 1 the theta series of binary Construction A is the weight enumerator in
    `θ₃(2τ)`, `θ₂(2τ)` (`thetaSeries_constructionA`), so `E₄ = W_{H₈}` (`E₄_eq_hamming8_enum`); `⊕` of codes is
    `⊕` of lattices and the product of enumerators, the monoidal law at the level of codes. Classical:
    Broué–Enguehard (1972); the genus-`g` version (Runge 1996) is not formalised.
  - `Siegel/JacobiDimBound.lean`, `Siegel/PhiFourteen.lean`: `dim J^cusp_{k,1} ≤ dim S_k + dim S_{k+2}` in every
    weight; a line lifts to a Hecke eigenform; `χ₁₄` (Eichler–Zagier 1985, Maass 1979, Kohnen 1980).
- **Statement.**
  - Let `L` have Gram matrix `G` (rank `r`) and let `Z ∈ ℍ_h`. Then `Z ⊗ G ∈ ℍ_{rh}`, and
    `Θ_L^{(h)}(Z) = θ(Z ⊗ G)`: the degree-`h` Siegel theta series of `L` is the Riemann thetanull at the
    period matrix of `A_Z ⊗ L` (Serre's tensor construction).
    - Write `x ∈ Lʰ` as an integer `r × h` matrix `N`. Then `tr(NᵀGN·Z) = vec(N)ᵀ(Z ⊗ G)vec(N)`.
  - `⊕` of lattices goes to block sums, so `Θ_{L⊕M} = Θ_L Θ_M` (`siegelTheta_orthSum`) is the product rule
    for thetanulls at block-diagonal points. Lattice isometries go to `Sp(2rh, ℤ)`.
  - Schottky's `J⁽⁴⁾(Z) = θ(Z ⊗ G_{E₈⊕E₈}) − θ(Z ⊗ G_{D₁₆⁺})`: the two tensor products `A ⊗ (E₈ ⊕ E₈)` and
    `A ⊗ D₁₆⁺` of a fourfold `A` have the same thetanull up to genus 3 and differ at genus 4.
- **Reading for Hodge** (source-checked 4 Dec 2026; `REVIEW-2026-12-04` §4.3 has the sources).
  - `E ⊗ E₈` is `E⁸` as a variety, so at the point every Hodge class is a product of divisors, for every `E`.
  - The fourfold `E ⊗ 𝒪_Hur` is **not** on a type III family. Its form has square discriminant, which is
    Shimura's exceptional case `m = 2`. Its PEL curve is `{E′ ⊗ 𝒪 ≅ E′⁴}`.
  - The eightfold `E ⊗ E₈` (`m = 4`) is on a 6-dimensional type III family, whose generic member is simple
    with `End⁰ = D`. That member carries Murty's exceptional classes in `H⁸` (S47-SOURCES, "Type III
    failure"), and at `E ⊗ E₈` they are intersections of divisors.
  - The discriminant is again a square: Abdulali's `m = 4` case, `Spin(6,2)` by triality.
  - `E₈ ≅ 𝒪²` holds as modules only. As a Hermitian lattice, `E₈` is the `P`-modular one (Bachoc–Nebe), not
    `𝒪 ⊥ 𝒪 = D₄ ⊕ D₄`.
- **Classical link.** Serre's tensor construction; the theta series of a lattice as a thetanull (Igusa;
  Freitag); Schottky (1888) and Igusa (1981) for `J`; Albert's classification; Shimura (1963) for the
  exceptional cases; Murty (1984), Milne (1999); Abdulali (2002); Bachoc–Nebe (1997).
  - Our link reaching a classical result: B1's commutant of order 1920 (`e8_hurwitz.py`) is the Hermitian
    automorphism group `2^{1+4}_−.Alt₅` of `E₈` over the Hurwitz order (Nebe's catalogue, E8H).
- **Could parallel.**
  - The monoidal functor lattices → Siegel points, under the frames of CS-FRAMES (a frame is the case `h = 1`).
  - Siegel–Weil: `Θ_{E₈}^{(g)}` as an Eisenstein series, since `E₈` is alone in its genus.

### 1.40 The discriminant along the product locus: `χ₁₀ = z²·(Δ ⊠ Δ) + O(z⁴)`, and the parity that fixes it (4 Dec 2026)

- **Status.**
  - Lean (`SiegelDiagonal/OrderTwo.lean`, 43d390a): the index-one Fourier–Jacobi slice of `χ₁₀` vanishes on
    `z = 0` to order exactly two, `∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)` (`orderTwo_chiTen`); `χ₁₀` vanishes on the
    block-diagonal locus (`SiegelDiagonal/Vanishing`, `apply_diag_eq_zero`). The whole form,
    `∂_z²χ₁₀(diag(τ, τ′)) = −8π²Δ(τ)Δ(τ′)`, is proved in a batch not yet published.
  - The same in G5's language (`Siegel/JacobiDimBound.lean`, 9621d36): the Taylor map
    `d ↦ (χ₀, χ₂) = (φ(·, 0), ∂_z²φ(·, 0)) ∈ S_k × S_{k+2}` is the 2-jet of the index-one slice across `z = 0`,
    and it is injective in every weight. Vanishing on `z = 0` is forced exactly when `S_k = 0`; among the
    weights where the jet space is a line (`k = 10, 12, 14`) that is `k = 10, 14`. By hand: `φ_{14,1} = φ_{10,1}E₄`
    gives the transverse coefficient `−8π²ΔE₄` at weight 14, while `φ_{12,1}(τ, 0) = 12Δ ≠ 0`
    (`JacobiDimTwelve`), so `χ₁₂` does not vanish there.
- **Statement.**
  - Genus 1: `Δ` has a simple zero at the cusp, the non-separating node (the Tate curve, DICTIONARY §9 "the
    node"): `12λ = δ₀` on `M̄_{1,1}`.
  - Genus 2: `χ₁₀` vanishes to order 1 along `δ₀` and to order 2 along `δ₁`, whose image in `A₂` is the
    product locus `H₁ = {E_τ × E_τ′}` (the separating node, the composition of the modular operad, §9):
    Mumford's `10λ = δ₀ + 2δ₁` on `M̄₂`. The leading transverse coefficient is `Δ(τ)Δ(τ′)`: the discriminant
    is multiplicative across the composition, up to the square of the normal coordinate `z`.
  - The square root: `χ₅`, weight 5 with the non-trivial character of `Sp(4, ℤ)` (through
    `Sp(4, 𝔽₂) ≅ S₆`, the sign), `χ₅² = χ₁₀`, vanishing to order 1 on `H₁`. Under
    `ι = diag(1, −1, 1, −1)`, `z ↦ −z`, a form of weight `k` with trivial character is multiplied by
    `det(D)^k = (−1)^k`, and `ι ≡ 1 (mod 2)` is in the kernel of the character, so `χ₅` is odd in `z` and every
    even-weight form is even (`deriv_fjCoeff_zero`, `SiegelDiagonal/OrderTwo.lean`). Index-½ slice of `χ₅`: `η⁹ϑ₁`, and
    `φ_{10,1} = −(η⁹ϑ₁)²` in the corpus's normalisation (`phiTen`).
  - `ι` acts on `H¹(E × E′) = H¹(E) ⊕ H¹(E′)` as `(+1, −1)`, so on `H²` as `+1` on the diagonal blocks and `−1`
    on the cross term `H¹(E) ⊗ H¹(E′)`: its eigenspaces are the split (key fact, 25 Nov 2026), and the
    coordinate `z` is the cross term's. On `ΛH¹(E × E′) = ΛH¹(E) ⊗̂ ΛH¹(E′)` it is the partial parity
    `(−1)^{F_{E′}}`, and `(−1)^F = (−1)^{F_E}(−1)^{F_{E′}}` (the Koszul sign: the parity is monoidal). The
    product locus is where a partial parity is realised by a symmetry of the period point.
- **Classical link.**
  - Igusa (1962, 1964): `χ₁₀`, `χ₅` as products of the ten even theta constants, vanishing on the reducible
    locus. Mumford (1983): `10λ = δ₀ + 2δ₁`. Gritsenko–Nikulin (1997): `χ₅` as a Borcherds product with first
    Fourier–Jacobi coefficient `η⁹ϑ₁` (`[memory]`).
  - Our link reaching a classical result: the constant `−8π²` of `orderTwo_chiTen` comes from `S₁₂ = ℂΔ` and `A(1, ±1, 1) = 1`
    only. With `φ_{10,1} = −η¹⁸ϑ²` (`ϑ = thetaOne`) and `ϑ(τ, 0) = 0` it gives `−2η¹⁸ϑ′(0)² = −8π²η²⁴`,
    that is `ϑ′(0)² = 4π²η⁶`: Jacobi's derivative formula (1829), squared, from a dimension count. The sign
    is read off at the cusp: **`ϑ′(τ, 0) = −2πη(τ)³`**. Since `ϑ = −θ₁` for the classical
    `θ₁(τ, z) = 2q^{1/8} sin πz − ⋯`, this is `θ₁′(0) = 2πη³`. In Lean, standard axioms
    (`Siegel/ThetaOneDerivative.lean`, 4 Dec 2026: `fjCoeff_chiTen_two_eq_phiTen`,
    `deriv_thetaOne_zero_sq`, `deriv_thetaOne_zero`; PROOF-OUTLINES 32). No product formula is used:
    the square comes from `S₁₂ = ℂΔ` and `A(1, ±1, 1) = 1`, the sign from the leading terms at `i∞`.
- **Could parallel.**
  - A ladder of theta-constant products, each detecting a special locus: `Δ` (three even characteristics,
    genus 1, the node), `χ₁₀` (ten, genus 2, products), `χ₁₈` (thirty-six, genus 3, the hyperelliptic locus,
    `[memory]`), Schottky's `J⁽⁴⁾` (genus 4, the Jacobian locus; S72 B5 in Lean).
  - Values on the divisor: the CM products of the corpus (`E_i × E_i`, `E_i × E_ρ` over `ℚ(ζ₁₂)`, S67) lie on
    `H₁`, so `χ₁₀` is zero there and its transverse coefficient `Δ(i)Δ(ρ)` is what remains: products of
    Chowla–Selberg periods, with `log|Δ|` given by the Kronecker limit formula (S54 K1). This is where the
    divisor meets L-functions: `L′/L(0, χ_{−4})`, `L′/L(0, χ_{−3})`, not the spinor L-function of `χ₁₀`
    (which is `ζ(s − 9)ζ(s − 8)L(f₁₈, s)` and is not seen on `H₁`).

### 1.41 The parity as a reflection, and the parity ladder (4 Dec 2026)

- **Status.**
  - Lean: genus one, `ϑ′(τ, 0) = −2πη(τ)³` (`Siegel/ThetaOneDerivative.lean`, `deriv_thetaOne_zero`). Genus two, the index-one slice:
    `∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)` (`SiegelDiagonal/OrderTwo.lean`, `orderTwo_chiTen`).
  - Lean (`Siegel/ParityGenusTwo.lean`, P1): `ι` acts as `−s_v` on `ω^⊥` (`act_iota_eq_neg_reflect`); `ω^⊥ = ℤv ⊕
    cross`, cross term of signature `(2, 2)`; the 2-plane of a symmetric `Z` is orthogonal to `v` iff `Z` is
    block-diagonal (`plane_perp_parityVec_iff`); 10 even and 6 odd characteristics, parity = Arf invariant
    (`card_charForm_zero`); `∂_z(η⁹ϑ)(τ, 0) = −2πη¹²` (`deriv_eta_nine_thetaOne_zero`).
  - Classical, not in Lean: `χ₅` and its slice `η⁹ϑ`.
- **Statement.**
  - For `V = H¹(E) ⊕ H¹(E′)` with `ω = ω₁ + ω₂`, `ω^⊥ = ℤv ⊕ (H¹(E) ⊗ H¹(E′)) ≅ ⟨−2⟩ ⊕ 2U`, where
    `v = ω₁ − ω₂`.
  - `ι = diag(1, −1, 1, −1)` acts there as `−s_v`: `+1` on `v` (the diagonal blocks, where theta lives) and `−1`
    on the cross term (where `Hom(E, E′)` lives).
  - The product locus `H₁` is the mirror of `v`, the symmetric space of `O(2, 2) = Stab(v)`. The split
    (25 Nov 2026) is the eigenspace decomposition of one reflection.
  - Ladder: the normal derivative of the odd form across the parity's fixed locus is an eta power.
    - Genus 1: `[−1]` on `E_τ`; `ϑ′(τ, 0) = −2πη³`.
    - Genus 2: `ι` on `ℍ₂`, which is `[−1]` on the elliptic variable of the Fourier–Jacobi coefficients;
      `∂_z(η⁹ϑ)(τ, 0) = −2πη¹²`, so `∂_zχ₅|_{H₁} ∝ η(τ)¹²η(τ′)¹²`. Its square is the transverse coefficient `−8π²Δ(τ)Δ(τ′)` of 1.40.
- **Classical link.** Gritsenko–Nikulin (1997): `2U ⊕ ⟨−2⟩` and `χ₅` as the reflective Borcherds product with
  divisor `H₁` (`[memory]`, to be source-checked). Humbert (1899): `H₁` as the discriminant-1 Humbert surface.
  Our link reaching a classical result: the genus-one rung is Jacobi's derivative formula, obtained here from
  the genus-two rung (`S₁₂ = ℂΔ`), not the other way round.
- **Could parallel.**
  - The 16 genus-two characteristics, 10 even and 6 odd, as the two parity sectors (the unpublished notes on physical parallels A25).
  - Other Humbert surfaces `H_Δ` as Hodge loci of `A₂`, divisors of other Borcherds products; CM products sit
    on their intersections.
  - Genus 3: the hyperelliptic involution and `χ₁₈`, as the next rung (not checked).
  - Account: an unpublished working note

### 1.42 Half-integral weight carried by `θ` alone: `h·θ = φ(4τ, 0) + q·φ(4τ, 2τ)` (4 Dec 2026)

- **Status.** Lean, `Siegel/PlusSpace.lean` (GENUS-TWO-GOALS P2 stage 1), standard axioms: `plusP_modular`,
  `qser_discPart_mul_theta`, `differentiableOn_qser_discPart`, `qser_discPart_smul`, `qser_phiC0_smul`.
  Stage 2 (`Siegel/PlusSpaceCusps.lean`): the structure `PlusCuspForm k` for `S⁺_{k−½}(Γ₀(4))`, with vanishing
  at every cusp in the norm form `‖h(γz)‖²/|cz + d|^{2k−1} → 0`; Jacobi cusp forms of weight `k = 2m ≥ 4` land
  there (`toPlusCuspForm`), injectively. Stage 3 (`Siegel/PlusSpaceConverse.lean`): the converse
  `h ↦ h₀θ_{1,0} + h₁θ_{1,1}` (`PlusCuspForm.toJacobiForm`), with both round trips the identity, so
  `J^cusp_{k,1} ≅ S⁺_{k−½}(Γ₀(4))` for even `k ≥ 4`. Kohnen's isomorphism and the non-cusp `M⁺` are not done.
  Stage 4 (`Siegel/PlusSpaceLevel.lean`): level `4N` for every index `N`, with `P_N = Σ_{j mod 2N} e(j²τ)φ(4Nτ, 2jτ)`
  and `h·θ = P_N` (1.43).
- **Statement.**
  - For `φ ∈ J_{k,1}` with coefficients `c(4n − r²)`, let `h = Σ_{N ≡ 0, 3 (4)} c(N)q^N` and `θ = Σ q^{s²}`.
  - `P(τ) = φ(4τ, 0) + q·φ(4τ, 2τ)` has integral weight `k` on `Γ₀(4)`: the values of `φ` at `z = 0` and at
    the 2-torsion point `z = τ′/2` of `τ′ = 4τ`, moved by the modular and elliptic laws.
  - `hθ = P`: the pairs `(N, s)` with `N ≡ −s² (mod 4)` come from the first term, those with
    `N ≡ −(s − 1)²` from the second.
  - So the half-integral weight sits entirely in `θ`: `h = P/θ`, and the square law `j² = χ₋₄(d)(cz + d)`
    gives `h(γz) = j^{2k−1}h(z)` for even `k`.
- **Classical link.** Eichler–Zagier (1985), Theorem 5.4 and §5 (the theta decomposition and
  `J_{k,1} ≅ M⁺_{k−1/2}`); Kohnen (1980) for the plus space. The theta multiplier and its square law are
  Tau Ceti's (Shimura 1973, (1.9)–(1.11)). Our link reaching the classical transformation law: it comes from
  `φ` at two points and the square law only, with no square-root branch and no generators of `Γ₀(4)`.
- **Could parallel.**
  - Level `4N` (done, stage 4): the evaluations at the `2N` points `z = jτ′/2N`, `j mod 2N`, of `E_{τ′}` give
    weight `k − ½` on `Γ₀(4N)`; see 1.43.
  - The parity: `z = 0` and `z = τ′/2` are two of the four points of `E_{τ′}` fixed by `[−1]`; the other two,
    `1/2` and `(τ′ + 1)/2`, may give the other theta characteristics (1.41's ladder; not checked).
  - The cusp condition without square roots: `|h|γ|²` is `‖h(γz)‖²/|cz + d|^{2k−1}`, and `|j(γ′, w)|² = |c′w + d′|`
    on `Γ₀(4)` makes it 4-periodic for every `γ`. The same device should handle any multiplier of modulus 1.
  - The converse runs on two elements of `Γ₀(4)` only: `(1 0; 4 1)` and `(3 2; 4 3)` carry `(τ − d)/4` to
    `−1/(4τ) + d/4`, and the plus condition turns the two laws into the `2 × 2` `S`-matrix
    `√τ^{2k−1}·(1 + i)/2·(1 1; 1 −1)` of `(h₀, h₁)`. The thetas carry `√τ·(1 − i)/2·(1 1; 1 −1)`, the
    conjugate matrix. These are the Weil representation of the discriminant group `ℤ/2` of the index-one
    lattice `⟨2⟩` and its dual (Eichler–Zagier §5; normalisations from memory, not source-checked). The same
    two-element argument should work at level `4N` with the discriminant group `ℤ/2N` (stage 4).
  - Account: an unpublished working note, P2.

### 1.43 Laws of half-integral weight form a graded monoid: theta, eta and Jacobi data together (4 Dec 2026)

- **Status.** Lean, standard axioms. `Siegel/PlusSpaceLevel.lean`: `plusPN_modular`, `qser_cStar_mul_theta`,
  `qser_cStar_smul`, `cStar_eq_zero`, `qser_cStar_fourierJacobi_smul`. `Siegel/HalfIntegralLaw.lean`:
  `HalfIntegralLaw` and its monoid laws, `thetaScaled_smul`, `halfIntegralLaw_of_integral`,
  `halfIntegralLaw_etaQuotient`, `halfIntegralLaw_chiTen`, Tunnell's four forms (GENUS-TWO-GOALS P2 stage 4).
  `Siegel/TunnellSeries.lean` (5 Dec 2026): `eta_eight_mul_eta_sixteen`, `tunnell_eq_theta`,
  `two_mul_coeff_tunnellSeries`, `coeff_tunnellSeries_eq_zero_iff`. `Siegel/TunnellCusps.lean` (5 Dec 2026):
  `tendsto_normSlashSq_tunnellEta₂`, `_₄`, `exists_normSlashSq_tunnellTheta₈_le`, `_₃₂_le`.
  `Siegel/PlusSpaceLevelConverse.lean` (5 Dec 2026): `cStar_eq_rootCount_mul`, `hasSum_cStar_div`,
  `toFun_eq_of_cStar_eq`, `coeff_fjMatrix_eq_cStar_div`.
  `Siegel/JacobiBoundIndex.lean`, `Siegel/PlusSpaceLevelCusps.lean` (5 Dec 2026): `norm_coef_le_index`,
  `tendsto_normSlashSq_cStar`, `tendsto_normSlashSq_fourierJacobi`.
  `Siegel/PlusSpaceLevelRank.lean`, `Siegel/PlusSpaceLevelImage.lean` (5 Dec 2026): `eq_zero_of_sum_phase4N`,
  `cpow_eq_gauss4N_mul_thetaAutomorphy`, `sum_phase4N_sDefect`, `hComp_two_S_add`, `cpow_half_mul_cpow_half_two`,
  `hComp_S`, `toJacobiForm`, `exists_jacobiForm_of_plusCuspFormLevel`, `toPlusCuspFormLevel_toJacobiForm_coeff`,
  `toJacobiForm_toPlusCuspFormLevel`. `Siegel/PlusSpaceLevelSqfree.lean` (5 Dec 2026): `eq_zero_of_sum_exp_coprime`,
  `exists_sq_one_of_sq_eq`, `eq_zero_of_sum_phase4N_sqfree`; with `rootCount_of_prime`,
  `toFun_eq_of_cStar_eq_of_disc`, `sDefect_congr`, `jcLevel_disc`, `toJacobiForm_toPlusCuspFormLevel_of_disc`.
  Even squarefree `N` (5 Dec 2026): `exists_sq_one_of_sq_eq_sqfree`, `rank_two_mul`, `gauss4N_one`,
  `cpow_half_mul_cpow_half_level`, `sDefect_add_shift_eq_zero`, `sDefect_eq_zero_two_mul`.
  Index four (5 Dec 2026): `Siegel/PlusSpaceComponents.lean` (`CompData`, `toJacobiForm`, `sDefectOf_neg_inv`,
  `sDefectOf_eq_zero`, `SepProperty`, `toFun_eq_of_cStar_eq_of_sep`), `Siegel/PlusSpaceFricke.lean` (`frickeComp`,
  `frickeComp_add_one`, `hasSum_frickeFamily`, `frickeComp_eq_qser`), `Siegel/PlusSpaceLevelFour.lean`
  (`sepProperty_four`, `exists_jacobiForm_of_plusCuspFormLevel_four`, `toJacobiForm_toPlusCuspFormLevel_four`).
  Kohnen's count (5 Dec 2026): `Siegel/JacobiDimEq.lean` (`jmul`, `hasSum_jmul`, `jmul_mem`, `jacobiPair`,
  `jacobiPair_injective`, `jacobiPair_bijective`, `finrank_jacobiCuspCoeffs`, `finrank_jacobiCuspCoeffs_eq_cuspForm`),
  `Siegel/KohnenPlusDimension.lean` (`discComp`, `discComp_sLaw`, `exists_jacobiForm_of_mem`,
  `mem_jacobiCuspCoeffs_iff_plus`, `finrank_plusCuspCoeffs`).
- **Statement.**
  - `HalfIntegralLaw L n χ f`: `f(γz) = χ(d) j(γ, z)^n f(z)` on `Γ₀(L)`, with `j` the theta multiplier. Weight is
    `n/2`. Exponents add and characters multiply; sums with the same `(L, n, χ)` stay; `L ∣ L′` passes to `Γ₀(L′)`.
  - Generators: `θ(mz)` is `(4m, 1, (m/·))`. An integral weight `k` form with character `χ` on `4 ∣ L` is
    `(L, 2k, χ·(−1/·)^k)`, since `j² = (−1/d)(cz + d)`. So every eta quotient of level `4 ∣ N` is a member,
    with character `∏_δ (δ/·)^{r_δ}`.
  - From Jacobi forms: for `φ ∈ J_{k,N}`, `k` even, `h = Σ c*(D)q^D` is `(4N, 2k − 1, 1)`. The torsion values
    `e(j²τ)φ(4Nτ, 2jτ)` are permuted by `Γ₀(4N)` through `j ↦ ja`, so their sum `P_N = hθ` has weight `k`.
  - Tunnell's forms: `θ(z)θ(2z)θ(8z)` is `(32, 3, 1)`, `θ(z)θ(2z)θ(32z)` is `(128, 3, 1)`, `η(8z)η(16z)θ(2z)` is
    `(128, 3, 1)` and `η(8z)η(16z)θ(4z)` is `(128, 3, (2/·))`. In the third, the eta part `(128, 2, (8/·)(16/·))`
    and `θ(2z)` combine: `(2·8·16/d) = (2⁸/d) = 1`.
- **Classical link.** Shimura (1973) for forms of weight `k/2` with character; Eichler–Zagier (1985) §5 for the
  theta decomposition at index `N`; Tunnell (1983) for the four forms at level 128 (in Koblitz's book, Ch. IV
  `[memory]`). Our links reaching classical results:
  - the level-`4N` law from `2N` torsion values of `φ` and the square law, with no Weil representation;
  - Tunnell's laws from the eta-quotient monoid (S69 `EtaCharMul`, `docs/ETA-MONOID.md`) and the theta monoid, joined by
    `j² = (−1/d)(cz + d)`.
  - Tunnell's forms are theta products, with no Sturm bound (Lean, 5 Dec 2026): `η(8τ)η(16τ) =
    (θ(τ) − θ(4τ))(θ(32τ) − θ(8τ)/2)` is Gauss's `ψ(x)P(x) = P(x²)²` times Gauss's `P(x)² = P(x²)φ(−x)`, at
    `x = q⁸`. The weight-one form of level 128 is then the signed binary theta series
    `½Σ_{x odd, y} (−1)^y q^{x² + 8y²}`. Tunnell's counts follow: for odd `n`, `2cₙ = 2·#{x² + 2my² + 32z² = n} −
    #{x² + 2my² + 8z² = n}`.
  - Calibration (exact integers): the Shimura lift (`t = 1`) of `η(8z)η(16z)θ(2z)` is `η(4z)²η(8z)²` for `n < 40`.
    That is S54's form of `E_i: y² = x³ − x`, so Tunnell's form sits over our level-32 CM triangle. The lift
    formula is from memory.
  - Tunnell's cusp conditions from the eta monoid (Lean, 5 Dec 2026). The square of each form is an eta quotient of
    weight 3, by `θ(mz) = η(2mz)⁵/(η(mz)²η(4mz)²)`. The two forms with `η(8z)η(16z)` square to cusp forms on `Γ₁(128)`,
    and the ternary thetas square to holomorphic forms. Since `‖g(γz)‖²/|cz + d|³ = |(g²|₃γ)(z)|`, the conditions in
    weight `3/2` need no square root of `cz + d`.
  - `h` determines `φ` at prime index (Lean, 5 Dec 2026). For `N = 1` or prime, the square roots of a residue mod
    `4N` are `±μ` mod `2N`, and `c(n, −r) = c(n, r)` in even weight. So `c*(4Nn − r²) = m(r)c(n, r)` with
    `m(r) ∈ {1, 2}`, and `φ` is rebuilt from `h` by dividing. This reaches Eichler–Zagier's injectivity at prime
    index (§5 `[memory]`) with no Weil representation.
  - `h` vanishes at every cusp of `Γ₀(4N)` (Lean, 5 Dec 2026), for every `N ≥ 1`. Hecke's bound at index `N` is
    index one's with `N` in the exponent: `4N(n + rα + Nα²) = (2Nα + r)² + (4Nn − r²)`. Then `c*(D)` is a sum of `2N`
    coefficients of discriminant `D`, and stage 2's strip argument runs with period `4N`. This reaches
    Eichler–Zagier's Theorem 5.4 for cusp forms at every index, the image's cusp condition `[memory]`.
  - The image at prime index (Lean, 5 Dec 2026): `J^cusp_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))` for every prime `N` and even
    `k ≥ 4`. This reaches Eichler–Zagier's Theorem 5.6 there, proved in the book by dimension formulas; the
    `Γ₀(4N)` argument for odd `N` is C. H. Kim (2006) and Cho–Choie (arXiv:1002.1528, §3, Lemma 4 with Ramanujan
    sums). Our route: the Gauss-sum constant is read off from `θ` (its index-`N` decomposition, Poisson, and
    `θ ≠ 0`), so no Gauss sum is evaluated; the rank lemma counts square classes mod `N` with one missing relation
    supplied by a nonsquare. At `N = 2` the rank lemma is false and the `T`-laws supply the missing `S`-law of
    `h₀ + h₂`, through `TST⁻¹ ∈ Γ⁰(2)` and a branch identity for `(−4iτ)^{1/2}`. We have not checked whether Kim or
    Cho–Choie treat `N = 2`.
  - The image at squarefree index (Lean, 5 Dec 2026; odd `N` first, then even): `J^{W,cusp}_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))`, `W` the forms with
    discriminant-only coefficients (for squarefree `N`, the forms fixed by the involutions `W_d`, `d ‖ N`, of
    Eichler–Zagier §5 and Skoruppa–Zagier (1988) `[memory]`). We have not located this exact statement in the
    literature; it sits beside Skoruppa–Zagier's `J_{k,m} ≅ M⁻_{2k−2}(m)` and Kohnen's plus space at level `4N`
    (1982), whose plus condition is only at `2` `[memory, not source-checked]`. Our links: the rank lemma at
    squarefree `N` is the prime case over each prime factor, done by induction with the same missing-relation
    trick (no tensor products, no Ramanujan sums); the defect is a class function because square roots mod `4N`
    differ by a unit `ε` with `ε² ≡ 1`, which is the Atkin–Lehner involution `W_a`, `a = gcd(μ' − μ, N)`. At
    `N = 2M` the relations leave the `N = 2` gap, `X(μ + N) = X(μ)` on even `μ`, and the `N = 2` `T`-trick closes
    it with the Gauss sum over odd residues as the only new input. Exact numerics show the isomorphism also at
    `N = 4, 8, 9, 12` (not squarefree; `N = 4` now in Lean, below).
  - The image at index four (Lean, 5 Dec 2026): `J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))`, the first non-squarefree case
    of Eichler–Zagier's Theorem 5.6 `[memory]`. The class `{0, 4}` of `μ² mod 16` holds two `±`-orbits, and `h`
    sees only `F₀ + F₄`. Our links: `F₀` is read off from `h` through the Fricke involution `τ ↦ −1/4Nτ` of
    `Γ₀(4N)` (classical as an operator on half-integral weight forms, Kohnen 1982 `[memory, not source-checked]`),
    as `F₀(σ) = h(−1/4Nσ)/(2N·C(σ))`; and the `S`-law is proved by an `S²` argument: the defect of any even family
    satisfies `X(−1/σ) = −C(−1/σ)·SX(σ)`, so vanishing class sums of `X` at `σ` and `−1/σ` force vanishing class
    sums of `SX`, and a finite separation property of `ℤ/2N` (`SepProperty N`, proved at `N = 4`; by scratch float checks
    true at the prime powers `8, 9, 16, 25, 27`, false at `36` even on `W`-invariant vectors) gives `X = 0`. Under `SepProperty N`, `φ ↦ h` is injective on all of `J^cusp_{k,N}`.
  - The quadratic Gauss sum (Lean, 5 Dec 2026): `Σ_{μ mod 2N} e(μ²/4N) = (1 + i)√N`, which is Gauss's
    `Σ_{n mod c} e(n²/c) = (1 + i)√c` for `4 ∣ c` (Gauss 1805, the sign included) `[memory]`. Our link: it is read
    off from Shimura's theta multiplier `ε_d⁻¹(c/d)√(cz + d)` (TauCeti, from eta quotients) at
    `γ = (−1 0; 4N −1)` and `τ = i`, through our identity `(−2Niτ)^{1/2} = gauss(−a)·j` from `θ`'s index-`N`
    decomposition. Theta-function proofs of the sign go back to Cauchy and Kronecker `[memory, not source-checked]`;
    here the sign comes from the multiplier's `ε_{−1} = i` and `√i = e(1/8)`.
  - Kohnen's count (Lean, 5 Dec 2026): `dim S⁺_{k−½}(Γ₀(4)) = dim J^cusp_{k,1} = dim S_{2k−2}(SL₂(ℤ))` for even `k`,
    and `J^cusp_{k,1} = M_{k−12}φ_{12,1} ⊕ M_{k−10}φ_{10,1}`. These are Eichler–Zagier's Theorem 3.5 and §9, and the
    dimension part of Kohnen (1980), `M⁺_{k+½}(Γ₀(4)) ≅ M_{2k}` as Hecke modules `[memory]`. Our links: injectivity
    of `(g, g′) ↦ gφ₁₂ + g′φ₁₀` by the Taylor coefficients `χ₀`, `χ₂` at `z = 0` with a leading-term induction
    (`χ₀(φ₁₀) = 0` because `ϑ(τ, 0) = 0`); the upper bound from our own coefficient argument (`JacobiDimBound`); the
    plus space reached through theta components. The Hecke equivariance and Shimura's correspondence of eigenvalues
    are not formalised (GENUS-TWO-GOALS stage 5 (b), (c)).
- **Could parallel.**
  - The monoid is the half-integral analogue of the eta monoid (key fact, 1 Dec 2026). Integral weight is the
    sub-monoid of even `n`. The square law is the map `n ↦ n + 2` given by multiplying by `θ²`, which is
    `(4, 2, (−1/·))`.
  - `η(4z)η(8z)` is the weight-one form at `z/2`, so S54's `η(4z)²η(8z)²` is its square: the sign-weighted
    quaternary theta series `¼Σ (−1)^{y+y′} q^{(x² + x′² + 8y² + 8y′²)/2}`, `x, x′` odd. This follows from the Lean
    identity by `τ ↦ τ/2`; it is not stated in Lean, and not checked against the literature.
  - Gross's ternary forms for level 37 (HODGE-STATUS J) are `(148, 3, 1)` members once a general ternary theta law
    is proved (Poisson in three variables; `K12ThetaConst` has genus-`g` Poisson). The `h` of a Jacobi form of
    weight 2 and index 37 would be a member too (Gross–Kohnen–Zagier).
  - The `2N` torsion points `jτ′/2N` are the `ℤ/2N` of the index-`N` lattice `⟨2N⟩`. Injectivity at prime `N` needed
    only `±μ`. At odd prime `N` the image is the Weil representation of `ℤ/2N`, as `ℤ/2` was at index 1 (1.42): the
    `S`-matrix `(−2Niτ)^{−1/2}·e(μν/2N)` of `(h_μ)` is dual to the twisted `S`-law of `(θ_μ)`. We never built the
    representation; `Γ₀(4N)` and the rank lemma forced the `S`-matrix. At `N = 2` the relations from `Γ₀(8)` leave
    `μ = 0` and `μ = 2` unseparated, and the `T`-matrix `diag(e(−μ²/8))` separates them: this is the representation
    used once, through `TST⁻¹ ∈ Γ⁰(2)`. The 2-part of the discriminant group needs `T` as well as `Γ₀`. At
    `N = 2M` the same single use of `T` suffices: the odd part rides along inside one Gauss sum.
  - Account: an unpublished working note, P2 stage 4.

### 1.44 Stable lattices as approximate common fixed points: the defect quadratic (5 Dec 2026)

- **Status.** Lean, standard axioms. `LatticeWalks/RibetWalk.lean`: `defect`, `defect_eq_zero_iff`, `Good`,
  `walkRep`, `good_succ`, `pow_dvd_of_good`, `ribet_lemma`, `ribet_lemma_swap`, `ribet_lemma_both`,
  `ribet_lemma_of_span_eq_top`, `exists_triangular`, `ribet_lemma_of_stable_line`, `resSplit_iff`,
  `principal_ribet` (`docs/LATTICE-WALKS.md` §4).
- **Statement.**
  - For `M = (a b; c d)`, `Q_M(Y) = b + Y(a − d) − cY²` vanishes iff `(Y, 1)` is an eigenvector, iff
    `Y` is a fixed point of `Y ↦ (aY + b)/(cY + d)`. It is linear in `M`, and `Q_{E₀₁} = 1`.
  - The lattice spanned by `ϖⁿe₀` and `Ye₀ + e₁` is `ρ(G)`-stable iff `ϖⁿ ∣ Q_g(Y)` for every `g`. So the
    stable lattices along a ray of the tree are the common fixed points of `ρ(G)` on `ℙ¹`, known to
    precision `ϖⁿ`.
  - A split reduction lets the approximation go one step deeper. A nonzero `b` with `b·E₀₁` in the span
    bounds the depth by `v(b)`, because `Q` vanishes to order `n` on the whole span. Ribet's lemma
    follows, with no condition on the residual characters.
- **Classical link.** Ribet, Invent. Math. 34 (1976), Prop. 2.1 (distinct characters; in TauCeti).
  Bellaïche, Rend. Sem. Mat. Univ. Padova 109 (2003), 45–62 (any `n`, via the Bruhat–Tits building).
  Serre, *Trees*, for the tree. Our link reaching the classical result: the walk is carried by one
  quadratic per group element, and the bound comes from linearity of `Q` in the matrix, not from
  compactness or completeness.
- **Could parallel.**
  - `Q_g` is the Möbius fixed-point equation. The same equation over `ℍ` gives the fixed points of
    elliptic and hyperbolic elements (S30, S56 orbifold points). Over `ℚ_p` its approximate roots are
    the tree's ends.
  - In genus two (`Sp(4)`, S41/S42), the analogue for Lagrangian lattices uses the fixed-point
    equation of `Z ↦ (AZ + B)(CZ + D)⁻¹`. Done in Lean: 1.45.

### 1.45 The matrix Riccati defect: Ribet's walk for the Siegel parabolic (5 Dec 2026)

- **Status.** Lean, standard axioms. `LatticeWalks/SiegelWalk.lean`: `riccati`, `riccati_eq_zero_iff`,
  `block_ribet`, `latMat_symplectic`, `symplectic_of_conj`, `transpose_solves`, `symplectic_step`,
  `siegel_ribet`, `siegel_ribet_of_span_eq_top`, `siegel_ribet_witness` (`docs/LATTICE-WALKS.md` §5).
- **Statement.**
  - For `M = (A B; C D)`, `R_M(Y) = B + AY − YD − YCY` vanishes iff the graph of `Y` is `M`-stable,
    iff `Y` is a fixed point of Siegel's `Z ↦ (AZ + B)(CZ + D)⁻¹`. It is linear in `M`, and
    `R_{(0 E; 0 0)} = E`. This is 1.44's defect quadratic with matrices in place of numbers.
  - The lattice of `(ϖᵉ Y; 0 1)` is stable iff `ϖᵉ` divides every `R_g(Y)`. A split reduction (a
    Sylvester equation) lets the approximation go one step deeper. A nonzero `b` with
    `b·(0 E; 0 0)` in the span bounds the depth.
  - In `GSp₂ₗ` the lattice is self-dual up to `ϖᵉ` iff `Y` is symmetric. Transposition of the
    Sylvester equation is the symplectic orthogonal of a complement. With `2 ≠ 0` a complement can
    be averaged to a Lagrangian one, so the walk stays among symmetric `Y`. It stops at a non-split
    extension with the same Lagrangian sub and the same similitude factor.
- **Classical link.**
  - Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943): Lagrangian graphs and the Möbius
    action.
  - Bellaïche (2003): `GLₙ` through the building.
  - Sudarshan, arXiv:2610.19434 (abstract read): `GSp₂ₙ(ℤ_p)`, `p` odd, extension graphs through the
    building of `GSp₂ₙ(ℚ_p)`.
  - Our link reaching the classical result: one matrix Riccati equation per group element carries
    the walk. The symplectic condition enters only through `Yᵀ = Y` and the transpose symmetry of
    the residual Sylvester equation.
- **Could parallel.**
  - Over `ℍ₂` the same equation gives the fixed points of `Sp₄(ℤ)` elements, and so the orbifold
    points of the Siegel threefold (S41, S58). Over `ℚ_p` its approximate solutions are the ends of
    the building seen from one apartment.
  - The Klingen parabolic (`1 + 2 + 1`, Saito–Kurokawa shape): done in 1.46. It needs no third
    block: the walk for the line is the two-block walk, and its lattices are paramodular.
  - The Lagrangian Plücker points of the key fact "genus two is orthogonal" (S41
    `SymplecticOrthogonal`, S42 `WeightTwoPlucker`) are, on the open cell, the graphs with `Y = Yᵀ`.

### 1.46 Ribet's walk for an isotropic line runs through paramodular lattices (5 Dec 2026)

- **Status.** Lean, standard axioms. `LatticeWalks/KlingenWalk.lean`: `latMat_gram`, `corr_gram`,
  `paraLat_gram`, `para_shape`, `resSplit_iff_decouple`, `klingen_ribet`,
  `klingen_ribet_of_span_eq_top`, `klingen_ribet_witness_genusTwo` (`docs/LATTICE-WALKS.md` §6).
- **Statement.**
  - For a symplectic form `(0 E; −Eᵀ J₁)` adapted to an isotropic line `L`, the walk lattice
    `(ϖᵉ Y; 0 1)` of 1.45 has Gram matrix `(0 ϖᵉE; −ϖᵉEᵀ J₁ + YᵀE − EᵀY)`.
  - For a line, a unipotent change of basis fixing `E` removes `YᵀE − EᵀY`, for **every** `Y`. So the
    lattice is `ϖᵉL ⊕ M₀ ⊕ L′`, paramodular of level `ϖᵉ`. Here `L′` is the orthogonal of the
    approximate complement, always isotropic since it is a line.
  - So Ribet's lemma for the Klingen parabolic holds with no `2 ≠ 0` and no condition on `Y`. It
    ends at a paramodular lattice with the same multiplier and non-split reduction.
  - For `e ≥ 1` the reduced form is degenerate with stable radical `⟨e₀, e_∞⟩`. The reduction is then
    `(χ₁ a b; 0 ρ₂ 0; 0 0 χ₃)`, and **`a` or `b` is non-split** (the Sylvester equation decouples).
- **Classical link.**
  - Paramodular groups: Roberts–Schmidt, LNM 1918 (2007). The entry pattern was compared, the book
    not re-read.
  - Saito–Kurokawa congruences and Bloch–Kato classes: Brown, Compositio 143 (2007) (abstract read).
  - Klingen–Eisenstein congruences and adjoint Selmer groups: Urban, Duke 106 (2001) (abstract read).
  - The dual group swaps the Siegel and Klingen parabolics. So the automorphic Klingen family meets
    the Galois Siegel shape (1.45), and Saito–Kurokawa lifts meet the Galois Klingen shape (this
    entry).
  - Our link reaching the classical result: the walk of 1.45, read for a line, already is the
    Klingen walk. The symplectic structure only identifies its lattices: a hyperplane's orthogonal
    is a line, and every line is isotropic.
- **Could parallel.**
  - DPRT's Harder-type congruences of `docs/LATTICE-WALKS.md` §1–§2 (`λ_F(p) ≡ a_p(g) + p + p⁴ (mod 13)` for a
    paramodular `F`) have the Galois Klingen shape `ε ⊕ ρ_g ⊕ ε⁴`. The corner class `b` is then of
    the rank-one type of 1.44 (twisted `1 ⊕ χ̄³`), and `a` is the Harder/Bloch–Kato class.
  - The automorphic paramodular level of `F` and the Galois-side paramodular lattice are different
    objects; their relation is not claimed.
  - A general isotropic `r`-plane interpolates between 1.46 (`r = 1`) and 1.45 (`r = l`): done in
    1.47. The condition on `Y` is `z − zᵀ = xJ₀⁻¹xᵀ`, and averaging and `2 ≠ 0` return.

### 1.47 Ribet's walk for an isotropic plane: the coisotropy defect (5 Dec 2026)

- **Status.** Lean, standard axioms. `LatticeWalks/IsotropicWalk.lean`: `paraLat_gram_iff`, `coiso_step`,
  `para_rel`, `corner_solves`, `iso_step`, `isotropic_ribet`, `isotropic_ribet_of_span_eq_top`,
  `isotropic_ribet_witness_genusThree` (`docs/LATTICE-WALKS.md` §7).
- **Statement.**
  - For the parabolic of an isotropic plane `L` of rank `r`, the walk lattice of 1.45, corrected
    as in 1.46, has Gram matrix `(0 ϖᵉE; −ϖᵉEᵀ (J₀ 0; 0 −coiso Y))`. The **coisotropy defect**
    `coiso Y = z − zᵀ − xJ₀⁻¹xᵀ` is one `r × r` alternating matrix. The lattice has polarisation
    type `(1, …, 1, ϖᵉ, …, ϖᵉ)` iff the defect vanishes.
  - One rule covers all three cases: the defect is identically `0` for a line (1.46), and is
    `z − zᵀ` when `W = ∅` (1.45).
  - A step moves the defect by `ϖᵉ(ζ − ζᵀ − ϖᵉξJ₀⁻¹ξᵀ)`, and a corner lemma (the plane form of
    `transpose_solves`) lets averaging keep it at `0`. So Ribet's lemma holds for every isotropic
    plane when `2 ≠ 0`, with the same multiplier and non-split reduction.
  - For `e ≥ 1` the middle does not reach `L′`, the corner extension obeys the Siegel relation
    `b̄ᵀδ̄ = δ̄ᵀb̄`, and the non-split class decouples into middle or corner.
- **Classical link.**
  - For `e = 1` the lattices are the vertex lattices `ϖΛ^∨ ⊂ Λ ⊂ Λ^∨` of the building of `Sp₂ₗ`,
    and `r` is the vertex type (standard; not re-read).
  - Sudarshan, arXiv:2610.19434 (abstract read): paths in the building for `GSp₂ₙ(ℤ_p)`,
    residually multiplicity-free. Bellaïche–Chenevier, Astérisque 324 (2009): generalized matrix
    algebras, including the polarised setting (not re-read).
  - Our link reaching the classical result: the defect `coiso` unifies the self-duality condition
    of 1.45 (symmetric `Y`) and the automatic paramodularity of 1.46 as one alternating `r × r`
    matrix.
- **Could parallel.**
  - Tate modules of abelian varieties with a stable isotropic subspace modulo `p`. In that reading
    the lattice is an isogenous abelian variety with polarisation of `p`-type
    `(1^{l−r}, (pᵉ)^r)`. Not formalised.
  - For `l ≥ 3`, Siegel forms give `GSpin₂ₗ₊₁`-valued representations, so the symplectic shape
    belongs to abelian varieties and to `SO₂ₗ₊₁`-forms, not to Siegel forms.

### 1.48 Ribet's walk for an isotropic plane in characteristic 2: coisotropic splitting (5 Dec 2026)

- **Status.** Lean, standard axioms. `LatticeWalks/CoisoWalk.lean`: `inv_diag_of_alt`,
  `upperPart_sub_transpose`, `co_step`, `exists_good_not`, `isotropic_ribet_co`,
  `isotropic_ribet_co_witness_genusThree` (`docs/LATTICE-WALKS.md` §9); `LatticeWalks/SiegelCharTwo.lean`:
  `exFun_symplectic`, `exRep_not_symSplit`, `exRep_symSplit`, `siegel_charTwo_padic`;
  `LatticeWalks/OddOrder.lean`: `exists_equivariant_sub_transpose`, `resSplitCo_of_resSplit`,
  `isotropic_ribet_of_card`, `isotropic_ribet_of_odd`, `isotropic_ribet_of_card_witness_genusThree`
  (`docs/LATTICE-WALKS.md` §10). The walk also keeps the reductions on the plane, the middle and the dual plane
  (`isotropic_ribet_keeps`, `docs/LATTICE-WALKS.md` §8).
- **Statement.**
  - The walk of 1.47 needs `½` only to make a residual stable complement coisotropic. The lift
    needs none: the alternating defect, which is `0` modulo `ϖ`, is `U − Uᵀ` for its strictly
    upper part `U`.
  - In every residue characteristic the walk ends at a lattice of the same type with **no
    coisotropic stable complement** to the plane. For `e ≥ 1`, the middle link is non-split or
    the corner has **no symmetric splitting**.
  - In characteristic 2 this is weaker than "non-split", and the walk cannot give more. In Lean
    (`LatticeWalks/SiegelCharTwo.lean`), a representation of `GL₂(O)` in `GSp₄(O)` with multiplier `det`,
    `σ(A) = (A, E₁₂adj(A)ᵀ − AE₁₂; 0, adj(A)ᵀ)`, splits in every characteristic. It has a
    symmetric splitting iff `2 ≠ 0` in `k` (`exRep_not_symSplit`, `exRep_symSplit`, over `ℤ₂`:
    `siegel_charTwo_padic`).
  - **The odd-order criterion.** If the residual action on the plane, with the multiplier,
    factors through a finite group `Γ` of order invertible in `k` (odd order when `2 = 0`), the
    final lattice is **non-split** (`isotropic_ribet_of_card`). The two stable complements
    `(ξ ζ)` and `(ξ ζᵀ + ϖ̄ᵉq)` differ by an alternating `Δ` with `ᾱΔᾱᵀ = ν̄Δ`. Averaging the
    strictly upper part of `Δ` over `Γ`, twisted by `μ⁻¹`, gives `Y` with `Y − Yᵀ = Δ`, and
    `(ξ ζ − Y)` is coisotropic. Only the plane and the multiplier enter `Γ`. For a line,
    `Δ` is `1 × 1` and so `0`, which is why the Klingen walk needs no condition on `2`.
  - **Corollaries (`docs/LATTICE-WALKS.md` §11).** Galois form (`isotropic_ribet_galois`: finite `k`,
    `p ∤ |image of plane and multiplier|`); a diagonal plane (`isotropic_ribet_diagonal`) or a
    plane that is a line over a finite field `k'` (`isotropic_ribet_field`, a nonsplit Cartan)
    needs no condition at all. Tori have order prime to `p`.
  - **Link with the `ℚ(ζ₁₂)` table.** `χ₋₄(ℓ)`, `χ₋₃(ℓ)` decide split / inert / ramified, hence
    whether a CM plane action is a torus. At `ℓ = 2`, `E_ρ[2]` has image `GL₂(𝔽₂) ≅ S₃` over `ℚ`
    (the `docs/LATTICE-WALKS.md` §9 group), and `𝔽₄ˣ ≅ C₃` over the `χ₋₃` field `ℚ(√−3)`, where the full conclusion
    returns. In Lean (`LatticeWalks/RhoTwoTorsion.lean`, `docs/LATTICE-WALKS.md` §12): `card_gal_twoCubic` (`6`),
    `card_gal_twoCubic_K3` (`3`), `gal_K3_root` (Galois acts by one cube root of unity), `add_cm`
    (`[η]` has matrix `c = [[0, 1], [1, 1]]` on `E_ρ[2]`), and `isotropic_ribet_cm_two`: a plane
    action commuting with `c` in characteristic `2` gives non-split, since the commutant `k[c]`
    and `kˣ` have no involutions. The sign character of `S₃` is `χ₋₃` (discriminant `−27/16`),
    so the obstruction at `2` is the table's own row.
- **Classical link.** The obstruction is the cokernel of `Δ ↦ Δ − Δᵀ` on equivariant tensors. The
  docstring of TauCeti's
  `finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible` states that
  this map is onto when `|G|` is invertible in `k`, in every characteristic, by averaging (TauCeti's
  `Representation.exists_mem_invariantForms_sub_flip_eq`, Maschke's argument). So the obstruction
  needs an image of even order. Our link reaching the classical fact: the walk's continuation
  condition is that surjectivity, applied to the corner extension. `LatticeWalks/OddOrder.lean` proves the
  version twisted by the multiplier, for matrices, without `½`.
- **Could parallel.** Polarised `2`-adic Galois representations (abelian varieties at `p = 2`),
  where symmetric versus alternating is the usual characteristic-2 subtlety of quadratic and
  symplectic forms. Not formalised.

### 1.50 The Ribet class: a non-split lattice is a cocycle, cut out by `ρ` modulo `ϖ · det P` (5 Dec 2026)

- **Status.** Lean, standard axioms (S74, `docs/S74-GALOIS-SELMER.md`).
  - `GaloisSelmer/RibetClass.lean`: `charRep`, `extChar`, `extCharSwap`, `extFun`, `extFun_mem_cocycles₁`,
    `extFun_mem_coboundaries₁_iff`, `H1π_extCocycle_eq_zero_iff`, `ribet_class`, `ribet_class_swap`, `ribet_class_both`,
    `dvd_sub_of_conj`, `extFun_eq_of_dvd`, `conj_eq_one`, `extFun_mul_of_eq_one`, `congrSubgroup`,
    `extFun_mul_of_mem_congrSubgroup`, `isLocallyConstant_extFun`.
  - `GaloisSelmer/RibetUnramified.lean`: `descend`, `galRepS`, `ribet_class_unramifiedOutside`,
    `trivial_on_inertiaOutside_of_local`.
  - At `q ∣ N` (5 Dec 2026): `GaloisSelmer/RibetLocal.lean` (`law_conj`, `law_eq_zero_of_frob`,
    `res_diag_eq_one_of_unipotent`, `ribet_class_unramified_at`) and `GaloisSelmer/RibetLocalGalois.lean`
    (`map_frob_conj_eq_pow`, `ribet_class_unramified_at_place`, `examples_at_level`, `ribet_class_unramified_outside_and_at`).
  - Locally trivial iff unramified (5 Dec 2026): `GaloisSelmer/RibetLocalTrivial.lean` (`lawKernel`,
    `law_vanish_inertia_iff_coboundary`, `resCocycle`, `ribet_class_res_eq_zero_iff_unramified`,
    `ribet_class_res_eq_zero_at_place`, `not_dvd_bernoulli_four_num`).
  - At `ℓ` (5 Dec 2026): `GaloisSelmer/RibetOrdinary.lean` (`exists_eq_pow_smul_primitive`, `resSplit_of_eigenvector`,
    `ribet_class_res_eq_zero_of_eigenline`), `GaloisSelmer/OrdinaryExamples.lean` (`five_four_ordinary`,
    `eleven_four_ordinary`), `GaloisSelmer/FLSplit.lean` (`exists_comp_eq_id_of_ker_le_fil`, `not_exists_comp_eq_id_peu`).
  - The FL functor in rank one (5 Dec 2026): `GaloisSelmer/FLRankOne.lean` (`flPeriod`, `flPeriodHom`, `homRankOneEquiv`,
    `IsTamePeriod.mem_rankOne_iff`, `hom_rankOne_inertia`, `hom_rankOne_frob`, `hom_rankOne_eq_smul`,
    `isTamePeriod_adjoinRoot`, `flRankOne_adjoinRoot`, `exists_hom_rankOne_zmod`).
  - Continuous cohomology (5 Dec 2026): `GaloisSelmer/RibetContinuous.lean` (`CharMod`, `continuousSMul_charMod`,
    `extFun_mem_Z1`, `H1pi_contExtCocycle_eq_zero_iff`, `isOpen_congrSubgroup_galRepS`, `ribet_class_continuous`,
    `ribet_class_continuous_inflation`, `finite_H1_charMod`, `ribet_class_continuous_finite`).
  - The Selmer subgroup (5 Dec 2026): `GaloisSelmer/Selmer.lean` (`charLocalRes`, `selmerH1`, `unramifiedH1_charMod_eq_bot`,
    `charLocalRes_mem_unramifiedH1_of_not_mem`, `HasOrdinaryLine`, `FrobCriterion`, `resSplit_comp_of_hasOrdinaryLine`,
    `resSplit_comp_of_frobCriterion`, `ribet_class_selmer`, `ribet_class_mem_selmerH1`, `finite_selmerH1_galoisGroupS`).
  - Exact Selmer orders (5 Dec 2026): `GaloisSelmer/Herbrand.lean` (`stickelbergerScalar`,
    `eq_zero_of_stickelbergerScalar_ne_zero`, `cyclotomic13_eigen_eq_zero`, `cyclotomic61_eigen_eq_zero`),
    `GaloisSelmer/ClassArtin.lean` (`classArtin`, `classArtin_mk0_smul`, `cocycle_eq_zero_of_classGroup_eigen`),
    `GaloisSelmer/HerbrandSelmer.lean` (`cocycleField`, `isAdmissibleModulus_one_of_locallyTrivial`,
    `H1_eq_zero_of_locallyTrivial`, `natCard_selmerH1_le_of_herbrand`, `natCard_selmerH1_le_cycloPow`,
    `natCard_selmerH1_five_four_three`, `_five_four_nine`, `_eleven_four_three`, `_eleven_four_fiftySeven`).
  - The join (5 Dec 2026): `GaloisSelmer/RibetSelmerOrder.lean` (`diag_eq_or_eq_of_trace_det`, `ribet_natCard_H1_eq`,
    `ribet_natCard_selmerH1_eq`, `natCard_H1_five_four_three_le`, `natCard_H1_five_four_nine_le`, `ribet_five_four`,
    `ribet_eleven_four` and siblings; cab2f7c, 896ed30).
- **Statement.**
  - For `σ` with reduction `(ā b̄; 0 d̄)`, `b̄(gh) = ā(g)b̄(h) + b̄(g)d̄(h)`, so `c = b̄/d̄` is a 1-cocycle of `k(ā/d̄)`. It is a
    coboundary `ψx − x` exactly when `b̄ = −x(d̄ − ā)`, which is `ResSplit` (1.44).
  - So Ribet's walk produces a nonzero class in `H¹(G, k(ā/d̄))`, and the swapped walk one in `H¹(G, k(d̄/ā))`.
  - The class of the lattice `P O²` depends on `ρ` only modulo `ϖ · det P`. From `det P·σ = adj P·ρ·P`, a congruence of `ρ`
    modulo `ϖ det P` is a congruence of `σ` modulo `ϖ`.
  - Hence three conditions come from one lemma: it vanishes where `ρ` is trivial (unramified outside `S`); it lives on `G_{K,S}`
    (TauCeti's `inertiaOutsideSubgroup` is the kernel of `G_K → G_{K,S}`); it is locally constant when the congruence
    subgroup is open.
  - So the class is a continuous class of `G_{K,S}` with values in the discrete `k(ā/d̄)`, nonzero. Continuity changes
    neither cocycles nor coboundaries in degree one, only which functions are allowed. It therefore sits in a finite group
    when `S` and `k` are finite (TauCeti's `finite_H1_galoisGroupS`, Hermite).
  - At a prime of the level where `ρ` is tame and unipotent on inertia, the cocycle restricted to inertia is additive, and
    Frobenius acts on it by `ψ(F)` (cocycle identity) and by `q` (tame relation). So it vanishes unless `ψ(Frob_q) = q`.
    For `1 ⊕ χ̄^{k−1}` at prime level `q`, with `ψ = χ̄^{−(k−1)}`, the exceptional case `q^{−(k−1)} = q` is `q^k ≡ 1`. That is
    Billerey–Menares' condition for the congruence to exist at level `q`.
  - When `ψ(Frob_q) ≠ 1`, `H¹_ur(G_q, k(ψ)) = 0`: a cocycle vanishing on inertia is `d x` with `x = c(F)/(ψ(F) − 1)` on
    `⟨F⟩ ⊔ I`, hence on its closure, which is `G_q`. So the restriction to `G_q` is zero iff the class is unramified at `q`.
  - With Fontaine–Laffaille at `ℓ` and Herbrand's theorem (cited), the `χ̄^{1−k}` class unramified at `q` would give
    `A(ω^{1−k}) ≠ 0`, so `ℓ ∣ B_k`. Hence: if `q^k ≢ 1` then `ℓ ∣ B_k`. With local matching at `q` this is the necessity half
    of Billerey–Menares' theorem, by Ribet's 1976 argument at prime level (`docs/S74-GALOIS-SELMER.md` §3a). For `k = 4`,
    `ℓ ∤ B₄`, so the `χ̄⁻³` class of `5.4.a.a` mod 13 and `11.4.a.a` mod 61 is ramified at `q`.
  - At `ℓ`, two eigenlines split the reduction: an eigenvector of `σ̄ = (ā b̄; 0 d̄)` off the sub line forces
    `b̄ = x(d̄ − ā)`. The ordinary line of `ρ` (inertia by `χ^{k−1}`) is carried to the walk's lattice by `adj P`. On the
    Fontaine–Laffaille side the same asymmetry is a jump count: an extension whose kernel has all jumps above the quotient's
    splits (the defect lands where `φ^b = ϖφ^{b+1}` vanishes), and the other orientation carries the peu ramifié line.
  - The period object of that functor, mod `p`, is ring theory: on an `𝔽_p`-algebra with `π^{p−1} = 0`, `Fil^i = π^i R`
    and `φ_i(π^i y) = (−1)^i π^i y^p` (that is `p^{−i}φ` read through `π^{p−1} = −p`). On the rank-one object of jump `j`
    with `φ^j = u`, `Hom` is `{c π^j : c^p = (−1)^j u c}`, a line over `𝔽_p`. Inertia `π ↦ ζπ` acts by `ζ^j` and Frobenius
    by `(−1)^j u`. So the rule "jump `j` ↔ `ω^j`" used in the previous bullet is a theorem on the tame period
    `k[π]/(π^{p−1})`; its comparison with `A_cris` and with `O_{K̄}/p` is cited.
  - The local conditions are properties of `ρ`, not of the lattice. An ordinary line, or unipotent inertia with
    `ψ(Frob) ∉ {1, q}`, splits the reduction of every lattice `P⁻¹ρP` with the same diagonal reduction. So the walk's one
    lattice, chosen before any place, satisfies all of them at once, and the class lies in the Selmer group
    `⋂_v res_v⁻¹(L_v)` of `H¹(G_{K,S}, k(ψ))`. At `q` with `ψ|_{G_q} ≠ 1`, "unramified" and "strict" coincide, since
    `#H¹_ur = #H⁰ = 1`.
  - The local groups have order `#k^{[ψ = 1] + [ψ = ω] + [p = ℓ][K_v : ℚ_p]}` (Tate's local Euler characteristic and
    duality, TauCeti's). For `ψ = ω^{a+1}` at `v ∤ ℓ` the brackets are `q^{a+1} ≡ 1` and `q^a ≡ 1`, since the kernel of
    `ω^j` is closed and contains `⟨Frob⟩ ⊔ I`. For the examples `H¹(ℚ_q, ω³) = 0` (the condition at `q` is empty) and
    `H¹(ℚ_q, ω⁻³)` is a line of ramified classes, because `q⁴ ≡ 1 (mod ℓ)`. The exponent `4 = k` that makes `q^k ≡ 1`
    (Billerey–Menares' level condition) is also the exponent that makes the dual `ω⁴` trivial at `q`, so `H²(ℚ_q, ω⁻³) ≠ 0`.
    The congruence condition and the local Euler characteristic count the same thing. Relaxing one place multiplies a Selmer
    group by at most the local order (S74 §3f).
  - A class locally trivial at every place of `S` cuts out, on `Gal(ℚˢ/ℚ(μ_ℓ))`, an abelian extension of `ℚ(μ_ℓ)`
    unramified everywhere, on which `Gal(ℚ(μ_ℓ)/ℚ)` acts through `ψ`. The Artin map is Galois-equivariant, so the class
    becomes a `ψ`-eigenvector of `Cl(ℚ(μ_ℓ)) ⊗ 𝔽_ℓ`, which Stickelberger kills when its scalar `∑ ⌊2c(σ)/ℓ⌋ψ(σ)⁻¹` is
    nonzero. So the strict Selmer group is zero, and relaxing one place gives `#Sel ≤ #H¹(ℚ_{v₀}) = ℓ`. For both examples
    and both twists the Selmer group of the Ribet class is a line (S74 §3g). The order of the full `H¹(G_{ℚ,S})` is not
    needed for this.
  - Trace and determinant alone fix the twist: `(ā − 1)(d̄ − 1) = 0` pointwise, and a group is not a union of two proper
    subgroups. So `ψ = ā/d̄` is `χ` or `χ⁻¹`, with no reducibility argument. For `ψ = ω³` the local `H¹` at `q` vanishes,
    so relaxing everywhere loses nothing, and the same bound gives the whole `H¹(G_{ℚ,S}, k(ω³))`: a line, the value from
    Tate's global Euler characteristic, here without it. For `ω⁻³` one more relaxed place gives `≤ ℓ²`, the upper half
    of the expected plane (S74 §3h).
  - The lower half comes from units. An `S`-unit `W` of `ℚ(μ_ℓ)` in the `ω^a` eigenspace modulo `ℓ`-th powers gives a
    Kummer homomorphism `n ↦ dlog_ζ(n W^{1/ℓ} / W^{1/ℓ})` on `ker ω` that transforms by `ω^{ℓ−a}`. An equivariant,
    `ℓ`-torsion homomorphism on a normal subgroup with cyclic quotient extends to a cocycle along the powers of one
    element, `g₀^ℓ` with `ω(g₀)` a generator; no splitting of `1 → ker ω → G → (ℤ/ℓ)ˣ → 1` is needed. The `ω⁴`
    projections of `1 + ζ` and of a unit above `q` are independent modulo `ℓ`-th powers, as two test primes show by
    reduction. So `H¹(G_{ℚ,S}, k(ω⁻³))` is a plane for both examples: one dimension from the cyclotomic units, one from
    the prime `q` (S74 §3i). The `ω³` side is a line and the `ω⁻³` side a plane, and the difference is the one prime `q`
    with `q⁴ ≡ 1`.
  - Inside the plane the strict condition at `ℓ` picks one line, and it can be named: `[x c₁ + c₂]` with `W₂ W₁ˣ`
    congruent to an `ℓ`-th power modulo `ℓ λ²`, `x = 3` for 13 and `x = 31` for 61. Its local triviality is a statement
    about norms: an automorphism that fixes `ζ` and keeps distances cannot move an `ℓ`-th root of a unit that lies within
    `‖1 − ζ‖ˡ` of `1`. So the plane is the strict line plus the direction of the cyclotomic unit `1 + ζ`, which is what
    relaxing the condition at `ℓ` adds (S74 §3j).
  - The two constructions meet on that line. Ribet's lattice walk gives a class from the modular form (`ρ` reduced
    modulo `ϖ`); Kummer theory gives one from units of `ℚ(μ_ℓ)`. Both lie in the strict line of order `ℓ`, so the walk's
    class is `n • [x c₁ + c₂]` with `0 < n < ℓ`: the extension class of the Eisenstein congruence is, up to a unit of
    `𝔽_ℓ`, the Kummer class of the `ω⁴` part of `π (1 + ζ)ˣ` (S74 §3j (L7), in Lean given §3h's inputs on `ρ`).
- **The bridge to `ρ_f` (6 Dec 2026).** §3h's inputs on `ρ` now come from named classical inputs on Deligne's `ρ_f`
  (`NewformRep`, S74 §3k). Under the congruence `ā_q = 1 + q^{w−1}`, Eichler–Shimura modulo `ϖ` at finite level is
  equivalent to `ρ̄^{ss} ≅ 1 ⊕ ω^{w−1}` on all of `G_ℚ` (Chebotarev in both directions, `residualFrob_iff`). Brauer–Nesbitt
  gives a stable line, the walk gives a lattice with diagonal `(1, ω^{w−1})` in either order, and its swapped half fixes
  the order (`exists_lattice`). Every hypothesis (open congruence subgroups, unramified, span, ordinary line) moves along
  a change of lattice. Both orders come from `ρ_f`: the class of `(1 *; 0 ω³)` spans the strict Selmer line of `ω⁻³`,
  and the class of `(ω³ *; 0 1)` spans all of `H¹(ω³)`.
- **The ζ(−3) loop (6 Dec 2026).** The `ω⁻³` Selmer orders are `ℓ^{v_ℓ(ζ(−3))} = 1` (zero on `S`) and
  `ℓ^{v_ℓ((q⁴ − 1)ζ(−3))} = ℓ` (free at `q`). The `ρ_f` class is ramified at `q` from `NewformRep` alone (S74 §3l;
  the framing with Tate classes is 1.75).
- **Classical link.** The passage from a non-split extension to `H¹` and the unramified condition away from `ℓN` are
  Ribet (1976) and standard (`[memory]`); see Bellaïche–Chenevier (2009) for higher rank. A link that reached a
  classical result: the Frobenius criterion plus FL and Herbrand gives the necessity half of Billerey–Menares' Theorem 1
  (their proof uses a constant term instead; whether this route is in the literature is not known to us). Our link: the walk's lattice
  (1.44) gives the class with an explicit depth `n = v(det P)`. So the field cut out by the class sits inside the field of
  `ρ mod ϖ^{n+1}`, a finite level read off from the walk rather than from compactness. The rank-one value of the
  Fontaine–Laffaille functor is theirs (1982); `ω` through `(−p)^{1/(p−1)}` is Serre's fundamental character of level 1
  (1972). Our link reaches it on TauCeti's category through the tame period alone, with no `A_cris`. The Eisenstein
  lattice of `ρ_f` with the non-split extension in a prescribed order is Ribet's (1976) choice of lattice; our link
  reaches it from the walk's two orders (1.44) and Chebotarev with TauCeti's Brauer–Nesbitt. Selmer structures
  are Bloch–Kato's and Mazur–Rubin's; `#H¹_ur = #H⁰` is classical (Serre, *Galois cohomology* II.5.5 `[memory]`) and is
  TauCeti's theorem here. The step from a vanishing eigenspace to a vanishing Selmer group is Herbrand's half of Herbrand–Ribet read
  cohomologically (Washington §6.3 `[memory]`); the Selmer lines are the Greenberg–Wiles prediction. Our link reaches the
  exact order with one relaxed place and no Poitou–Tate. It also reaches the global value `dim H¹(G_{ℚ,S}, k(ω³)) = 1`
  (Tate's global Euler characteristic with `H² = 0`) this way. The plane is Kummer theory over `ℚ(μ_ℓ)` with the
  `ω`-eigenspace decomposition of the `S`-units mod `ℓ`-th powers (Washington §6, §10 `[memory]`); Tate's global Euler
  characteristic predicts `dim H¹(G_{ℚ,S}, k(ω⁻³)) = 1 + dim H²`, and our link reaches the value `2` from explicit units and
  the local count, with no Poitou–Tate. The strict line is Kummer's and Hilbert's condition for a unit of `ℚ(μ_ℓ)` to be
  a local `ℓ`-th power at `λ`: congruent to an `ℓ`-th power modulo `λ^{ℓ+1}` (Hilbert's *Zahlbericht*, on primary and
  hyperprimary numbers `[memory]`), with `x` read off Kummer's logarithmic derivatives (`φ₄(1 + T) = (2⁴ − 1)B₄/4`). Our
  link reaches the sufficiency half of that criterion by a norm argument on TauCeti's spectral norm, with no Hensel
  lemma.
- **Could parallel.**
  - The same reading for the `GSp₄` walks (1.45–1.48): the off-diagonal block of a non-split Klingen or Siegel lattice
    should be a cocycle with values in `Hom` between the Levi blocks. That is the shape of the genus-two Selmer classes of
    Urban and Skinner–Urban. Not checked in Lean.
  - The depth bound `n ≤ v(b)` (1.44) bounds the level `ϖ^{n+1}` of the class's field by the congruence modulus, an
    effective version of the usual statement.

### 1.75 Poles and values: Tate classes in `H⁰`, Selmer classes in `H¹` (6 Dec 2026)

- **Status.** Both instances are in Lean with standard axioms; the framing that joins them is a reading.
  - `H¹` side: `GaloisSelmer/ZetaLoop.lean` (S74 §3l; 33bc45a, bd5b5df, 07499ea): `zetaLoop_five_four_nine`,
    `zetaLoop_eleven_four_fiftySeven`, `charLocalRes_ne_zero_of_mem_strict_five_four_nine`,
    `NewformRep.ribet_class_ramified_five_four_nine` and their `61` siblings.
  - `H⁰` side: `GaussianSurface/GaloisTate.lean`, `tate_EiEi_rat` (with the modelled Frobenius action; the
    `ℓ`-adic realisation is in a batch not yet published).
- **Statement.**
  - (`H¹`) Take `r = ζ(−3) = 1/120` and `ψ = ω^{1−k} = ω⁻³` (`k = 4`), for `5.4.a.a` mod 13 and `11.4.a.a` mod 61.
    The Selmer group of `κ(ψ)` that is zero at every place of `S` has `ℓ^{v_ℓ(r)} = 1` element. The one strict at `ℓ`
    and free at `q` has `ℓ^{v_ℓ((q⁴ − 1) r)} = ℓ`. Every nonzero class of the second restricts nonzero to `q`, so the
    Ribet class of `ρ_f` is ramified at its level.
  - (`H¹`, primitive part nonzero; S74 §3m, `RibetDelta.lean`, 2405d8b) For `Δ` mod 691, with `ζ(−11) = 691/32760`, the
    Ribet class of `ρ_Δ` is a nonzero class of `H¹(G_{ℚ,{691}}, k(ω⁻¹¹))` that is zero at 691. So `#Sel ≥ 691^{v₆₉₁}`.
    Read backwards, Herbrand's step gives a nonzero `ω⁻¹¹`-part of `Hom(Cl(ℚ(μ₆₉₁)), k)`. That is Ribet's theorem at
    691, given `NewformRep` (Deligne's `ρ_Δ`, cited), and the Stickelberger scalar vanishes there.
  - (`H⁰`) For `E_i × E_i` over `ℚ`, the classes of `NS` fixed by every Frobenius have rank 3. That is the order
    of the pole of `L(H², s)` at `s = 2` (S62, `tate_EiEi_rat`).
- **The reading.** These are one conjecture read in two degrees. For a Galois representation `V`:
  - `H⁰(ℚ, V) = Hom(1, V)` counts invariants, and Tate matches its rank with the order of a pole;
  - `H¹_f(ℚ, V) = Ext¹_f(1, V)` counts extensions, and Bloch–Kato match its size with a special value.

  Relaxing a place `q` adds `#H⁰(ℚ_q, κ(ψ⁻¹ω))` by local duality. That is the residual form of the dual Euler factor
  (here `1 − q⁴`). In both examples it carries the whole `ℓ`, because `ℓ ∤ B₄`.
- **Classical link.**
  - Poles and cycles: Tate (1965).
  - The order formula: Bloch–Kato (1990, Tamagawa numbers); Mazur–Wiles (1984): the `ω^{1−k}`-part of the class
    group of `ℚ(μ_ℓ)` and the `ℓ`-part of `ζ(1 − k)`.
  - Its two directions: Herbrand (1932) and Ribet (1976); `Δ` mod 691 is Ribet's example, from Ramanujan's (1916)
    congruence.
  - Euler factors at relaxed places: Greenberg's imprimitive Selmer groups `[memory]`.
  - The congruence `q^k ≡ 1`: Billerey–Menares.

  Our links reach this formula in two instances, primitive and imprimitive. The Selmer groups are computed from units,
  Herbrand is applied through Stickelberger, one place is relaxed (an auxiliary place over `2` for the primitive group),
  and neither Poitou–Tate nor Iwasawa theory is used. They also reach the ramification of Ribet's class at the level
  (Ribet 1976, prime level) from `NewformRep`, without Fontaine–Laffaille.
- **Could parallel.**
  - *Weight `k`*: the same template for even `k`, `ℓ > k + 1`, a prime `q` with `q^k ≡ 1` and `ℓ ∤ B_k`, once a
    Kummer line exists. Where `ℓ ∣ B_k` the primitive group is nonzero and Ribet's converse enters. Done for
    `k = 12`, `ℓ = 691` (lower bound). Next in line: `k = 16`, `ℓ = 3617` (`B₁₆ = −3617/510`), and `k = 18`,
    `ℓ = 43867` (`B₁₈ = 43867/798`). They need the congruences of the level-one cusp forms `ΔE₄` and `ΔE₆` with
    `E₁₆` and `E₁₈`.
  - *The upper bound*: `#Sel ≤ 691` needs Mazur–Wiles or an Euler system (cyclotomic units, Thaine–Kolyvagin–Rubin).
    Neither is in the libraries.
  - *Degree two*: Bloch–Kato at the edge `s = 2` for `H²(E_i × E_i)`, where `H⁰ ≠ 0`, puts the Tate classes into the
    leading term through a regulator. S62's pole and an `ℓ`-adic realisation of `NS` would be the inputs; `E_ρ × E_ρ` likewise.
  - *The split*: in both degrees the arithmetic sits in a cross term. For the Tate classes it is `Γ_i` in `End(E)`; for
    the Selmer classes it is the off-diagonal entry `*` of the lattice `(1 *; 0 ω³)`.

## 2. Index of earlier key facts

| Key fact | Date | Where |
|---|---|---|
| Four curves give everything: `E×0, 0×E, Δ, Γ_i` span Hodge on `E_i × E_i` | 25 Nov 2026 | S43 docs; `HodgeOnPowers/ProductIntersection.lean` |
| The split: theta sees diagonal blocks, Hodge lives in cross terms | 25 Nov 2026 | `DICTIONARY.md` |
| Eta, eta quotients and Dedekind zeta form one ladder | 27 Nov 2026 | `batches/S54-progress.md` |
| The central object: `L(H²(E_i × E_i)/ℚ(i))` by ideals | 29 Nov 2026 | `GaussianSurface/IdealSum.lean` |
| Genus two is orthogonal: `Sp(4) ≅ Spin(3,2)`, Plücker null vectors | 29 Nov 2026 | S41 `SymplecticOrthogonal`, S42 `WeightTwoPlucker` |
| Derivations of the Dirichlet algebra: `D_log = −d/ds`, `D_{v_p} = θ` under Bell | 30 Nov 2026 | `DICTIONARY.md` §14 |
| Eta quotients form a graded monoid (exponents, orders, characters add) | 1 Dec 2026 | `ETA-MONOID.md`; `PsiRankinSelberg/EtaCharMul` |
| The palindrome: torsion from symmetry; the cycle is the non-palindromic Lévy area | 1 Dec 2026 | `CS-GKS-TRIPLE.md` §C3; `HarmonicPalindrome` |
| `ψ = Φ₁∘N₁ · Φ₂∘N₂`, so `L(ψ) = L(f₁ ⊗ η(2z)³η(6z)³)`; `L(P) = L(ψ)` by Weil (named input) | 1 Dec 2026 | S69, `PsiLSeries` |
