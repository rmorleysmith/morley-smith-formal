# The central object: a null cone, a linear form, and their local factors

30 November 2026. This note follows the review (the unpublished review of 2026-11-30) and the author's request for
consolidation: one central object and one geometric picture under the strands of the tree. The strands
covered are:
- the Siegel Eisenstein series and its coefficients;
- eta quotients and Ramanujan's `τ`;
- the packaged zeta functions;
- the Hodge structures of `E × E`;
- elliptic curves and BSD.

Grades:
- **[L]** in Lean;
- **[S]** script-checked;
- **[C]** conjecture.

Classical results are credited, and where we reach one, the link that reached it is named.

## 1. The object

**A quadratic lattice, its null cone, and a linear form that looks at it**, counted modulo `p^K`. The
counts, prime by prime, are local factors. Local factors live in one algebra: power series with
constant term `1`, which are the big Witt vectors.

There are two layers, each with a Lean hub:

| layer | hub | what it says |
|---|---|---|
| geometry | `Hub/NullCone.lean`, `Hub/FrobeniusPencil.lean` | Lagrangians, rank-one forms and the four curves are null vectors; a Siegel index is a linear form on them |
| bookkeeping | `Hub/LocalFactors.lean` | every local factor proved in the tree is a Witt vector, mostly a short sum of Teichmüller vectors `[a] = 1 − aX` |

## 2. The geometric layer

| strand | lattice | null vectors | linear form |
|---|---|---|---|
| Siegel Eisenstein, genus two (S41, S62) | `ω^⊥ ⊂ Λ²ℤ⁴`, signature `(3, 2)` | Lagrangian planes [L] | `det(CZ + D)` |
| Fourier coefficient (S65) | `(b, c, x)` with `bc − x²` | rank-one forms `(s², r², rs)` [L] | the index `T` |
| Hodge on `E × E` (S43, S51) | `NS(E × E)`, signature `(1, 3)` | `E × 0`, `0 × E`, `Δ`, `Γ_α` [L] | intersection with them |
| elliptic curves over `𝔽_q` (TauCeti) | the Frobenius pencil `rπ − s` | | the degree |
| the lattice `ℤ⁴` | the spinor of `ω^⊥` (`Sp(4) ≅ Spin(3, 2)`) [L] | | |

The links that make it one picture:

**G1. The four curves of `α` have the discriminant of the Siegel index `(1, tr α, N α)`** [L,
`det_gram_four`, `det_gram_four_eq_discT`]. The Gram determinant of `E × 0`, `0 × E`, `Δ`, `Γ_α` is
`t² − 4n`, the discriminant of `X² − tX + n`.
- It is `−4` at `α = i` and `−3` at `α = ρ`.
- At the Frobenius `−1 + 2i` of `y² = x³ − x` over `𝔽₅` it is `−16 = a₅² − 4·5` (`det_gram_frob5`).
- The degree form on `Hom` is positive (Hodge index, S51 `degree_pos`). Evaluated at `t − 2α` it gives
  `t² < 4n` (`trace_sq_lt`). That is Hasse's bound, by Weil's argument, in our coordinates.

**G2. On the Frobenius pencil, the degree is the Siegel index on the Veronese null cone** [L,
`degree_frobPencil_eq_linT`, built on TauCeti]:
- `deg(rπ − s) = ℓ_{T_E}(s², r², rs)` with `T_E = (q, −a_q, 1)`, and `(s², r², rs)` is a null vector
  of `bc − x²`.
- TauCeti's Hasse bound becomes `Δ(T_E) ≤ 0` (`discT_frobIndex_nonpos`): the Frobenius pencil of
  every elliptic curve over a finite field is a positive semi-definite Siegel index.

**G3. Cohen's function at `k = 2` counts the curves of the pencil** [S, V3–V5 of
`scripts/numerics/frobenius_pencil_volcano.py`; the local factor `cohen_G` is L].
- The genus-two coefficient at `T = (1, a, p)` is proportional to `H(k − 1, 4p − a²)`.
- At `k = 2`, `H(4p − a²)` is computed from our Cohen factor `σ₁(p^b) − χσ₁(p^{b−1})`. The number of
  `(a, b)` with `y² = x³ + ax + b` of trace `a` is `(p − 1)/2·H(4p − a²)` (Deuring 1941; 101 cases at
  `p ≤ 23`). Summed over `a` it gives `2p` (Kronecker–Hurwitz).
- Garrett's restriction at `(n, m) = (1, p)`, summed over `r`, is therefore a sum over all elliptic
  curves over `𝔽_p` by trace. That is the shape of the Eichler–Selberg trace formula.

**G4. The root count is the volcano** [S, V1–V2].
- For `p ∤ n`, S65's `N_T(p^K) = #{t mod p^K : nt² + rt + m ≡ 0}` is the number of cyclic
  `p^K`-isogenies out of `E_T` (`τ` a root of `T`) whose kernel is stable under `End(E_T)`. Those are
  the isogenies that do not descend the `p`-isogeny volcano (156 cases).
- At index `p` the volcano has the expected shape (52 cases):
  - surface: `1 + χ` horizontal, `p − χ` down;
  - depth `b > 0`: one up, `p` down.
- So the local factor `L_p(T, X) = (1 − X)(1 − pX)Σ_K N_T(p^K)(pX)^K` (`plSum_rootCount`, L) is a
  generating function for the non-descending walks out of `E_T`.
- Kaufhold's `β` is the depth of `E_T` in the volcano, and his recursion `G_{b+1} = 1 − χpX + p³X²G_b`
  climbs it one level at a time.
- *Terminology.* A volcano is a graph, not an algebraic structure. Its vertices are curves with CM by
  orders of a fixed field, its edges are `p`-isogenies, and its levels are the `p`-part of the
  conductor. It has a cycle (the crater) on the top level, with trees below where each vertex has `p`
  children (Kohel 1996). The correspondence "`O`-stable sublattice ↔ root of the norm form" is
  Dedekind's correspondence between primitive ideals and roots. The volcano is the modern name for the
  picture.

**G5. Hasse in genus `g` is a Siegel index of degree `2g`** [S, `scripts/numerics/higher_frobenius_pencil.py`; C
for the count].
- For a curve of genus `g` over `𝔽_q`, put `T_C = ½[Tr(π^i (q/π)^j)]_{i, j < 2g}`, with `q/π` the
  Rosati dual. It is a half-integral `2g × 2g` matrix, computed from the zeta function alone.
- `g = 1` gives `T_E = (1, a, q)`.
- For genus two (24 curves, `p ≤ 13`), `T_C ≥ 0` and `det 2T_C = |disc P_C|`.
- Polynomials with roots off `|α| = √q` give indefinite `T_C`. So the Riemann hypothesis for `C` reads:
  **the higher Frobenius pencil is a Siegel index**. This is Weil's positivity of the Rosati form
  (1948), placed in Siegel's coordinates.
- **RH as an iff** [L, `Hub/RHPencil.lean`, `rh_iff_pencil_nonneg`]. With `σ(z) = q/z̄` the inversion in
  the circle `|z| = √q`, the pencil form `H(f) = Σ_α f(α)·conj f(σα)` has matrix `2T_C`. For any finite
  `σ`-stable multiset of non-zero roots, `H ≥ 0` on polynomials of degree below `#R` **if and only if**
  every root has `|α|² = q`. The converse direction uses one Lagrange interpolant: `+1` at `α`, `−1` at
  `σα ≠ α`, `0` elsewhere, which makes `H` negative. Genus one: `rh_genus_one_iff`, and `frobenius_rh` from
  TauCeti's Hasse bound.

**G7. Genus two is genus one over `K⁺`, and the count is Deuring's over `K⁺`** [L for the RH reading;
S for the count, `scripts/numerics/genus_two_count.py`].
- *The pencil.* For `P(X) = X⁴ − s₁X³ + s₂X² − ps₁X + p²` put `β = π + p/π`. Then
  `P(α) = α²·P⁺(α + p/α)` with `P⁺(Y) = Y² − s₁Y + (s₂ − 2p)` (`weil2_eq`), and `π` is a root of
  `X² − βX + p` over `K⁺ = ℚ(β)`. So the genus-two pencil is the genus-one index `(1, β, p)` over the
  real quadratic field `K⁺`. RH for the curve is Hasse's bound `β² ≤ 4p` at both real places of `K⁺`
  (`rh_genus_two_iff`, L).
- *The count.* Take all genus-two curves over `𝔽_p`, `p = 3, 5, 7`, each counted with weight
  `1/#Aut`; the total is `p³`. For `P` irreducible and ordinary with `ℤ[π, p/π] = O_K` (132 polynomials)
  the count is exactly

  `W(P) = e·h⁻(K)/(Q·w) − [s₁ = 0]·H(4p² − s₂²)/4 = (e/4)·L_{K⁺}(0, χ_{K/K⁺}) − [s₁ = 0]·…`

  Here `h⁻ = h(K)/h(K⁺)`, `Q` is the unit index, `w = #μ_K`, and `e = 2` when `K/K⁺` is unramified at
  every finite prime (else `1`).
  - The first term is the mass of the Shimura class group, which counts principally polarised surfaces
    with CM by `O_K` (Shimura–Taniyama). Deligne (1969) makes ordinary abelian varieties over `𝔽_p`
    modules over `ℤ[π, p/π]`.
  - The second term removes the Weil restrictions of elliptic curves over `𝔽_{p²}`. These are
    principally polarised but are not Jacobians, and they occur only when `s₁ = 0`. Their count is
    Deuring's `H` over `𝔽_{p²}`.
- *Deuring generalised.* Genus one reads `h(K)/w = L(0, χ_K)/2`. Genus two reads
  `e·L_{K⁺}(0, χ_{K/K⁺})/4`. In both, the count is the `L(0)` of the quadratic character of the CM
  field over its real subfield, divided by `2^g` (`e = 1` in genus one), taken over the field where the
  pencil becomes genus one.
  - When `K` is biquadratic (`s₁ = 0`), `h⁻ = Q·h(k₁)h(k₂)/2` with `k₁ = ℚ(√(−s₂ − 2p))` and
    `k₂ = ℚ(√(s₂² − 4p²))`: a product of two genus-one class numbers (12 cases).
- *Answer to the G5 question: no, not at `T_C`.* The polynomials `x⁴ ± s₂x² + p²` (`π ↦ iπ`) have
  `GL₄(ℤ)`-equivalent `2T_C` (PARI `qfisom`, 11 pairs) but different counts. For example, at `p = 5` the
  counts are `1` and `3`, and `1/6` and `3/2`. A Siegel modular form's coefficient is a class function
  of `T`, so **no degree-4 Siegel form, Eisenstein or cusp, has the count as its coefficient at `T_C`**.
  - The reason is in the `L`-value. `L_{K⁺}(s, χ_{K/K⁺}) = L(s, Ind_{K⁺}^ℚ χ)` is a two-dimensional
    Artin `L`-function, irreducible (dihedral) when `K` is not Galois. A Siegel Eisenstein coefficient
    carries only the one-dimensional character of `ℚ(√det 2T)`.
  - Genus one escapes because `Ind` from `ℚ` is one-dimensional. This is the `g = 1` coincidence behind
    G3.
  - The natural home of the count is instead **Cohen's Eisenstein series over `K⁺`** (Cohen 1975 defined
    `H` over totally real fields), at the relative index `(1, β, p)`. That identification is [C]: the
    normalisation is checked here only through the `L(0)` values.
- Credits: Weil (1948); Deligne (1969); Shimura–Taniyama (1961); Deuring (1941); Cohen (1975); Herglotz
  and Kubota for biquadratic class numbers. Gekeler (2003) wrote Deuring's count as an Euler product of
  local matrix counts. Achter and Williams (2015) did the same for principally polarised abelian
  surfaces with a given Weil polynomial (arXiv:1403.3037), and our formula is a class-number form of
  that count. Our links: the pencil `(1, β, p)` over `K⁺` as the carrier, `rh_genus_two_iff` in Lean,
  and the class test that separates the count from `T_C`.

**G8. The count in every case is Deuring–Cohen over the real orders** [S,
`scripts/numerics/genus_two_cohen.py`, `scripts/numerics/genus_two_orders.py`; L for the local factor and
for every genus, `Hub/RelativePencil.lean`].
- *Every genus is genus one over `K⁺`* [L]. A Weil polynomial of genus `g` is `X^g·P⁺(X + q/X)`
  (`weilOf`, `weilOf_eval`). All its roots lie on `|α|² = q` **if and only if** every root of `P⁺` is
  real with `β² ≤ 4q` (`rh_weilOf_iff`, and `rh_relative_iff` for any function). That is Hasse's bound at
  every real place of `K⁺`, and `weilOf_two` recovers genus two.
- *Cohen over `K⁺`* [S]. Take `ℤ[β] = O_{K⁺}` and `w_K = 2`, so that the orders above
  `R = O_{K⁺}[π]` are `O_{K⁺} + 𝔤O_K`. Write `(β² − 4p) = 𝔡_{K/K⁺}𝔣²`. Then for every such `P` at
  `p ≤ 7` (141 polynomials, 17 of them with `𝔣 ≠ 1`)

  `W(P) = (e/4)·H_{K⁺}(β² − 4p) − [s₁ = 0]·H(4p² − s₂²)/4`,
  `H_{K⁺}(Δ) = L_{K⁺}(0, χ_{K/K⁺})·Σ_{𝔡 ∣ 𝔣} μ(𝔡)χ(𝔡)σ₁(𝔣/𝔡)`.

  This is **Cohen's `H(1, ·)` over the totally real field `K⁺`**, with factor `e/2^g`. Genus one is
  `W = H(4p − a²)/2`, so the normalisation is the same in both genera. The local factor at `𝔩^a ∥ 𝔣`
  is our S65 `cohen_G` at `k = 2` with `p` replaced by `N𝔩` (`cohen_kplus_local`, L). As a sum over
  orders it is `Σ_{j ≤ a} N𝔩^j(1 − χ(𝔩)/N𝔩)` (`cohen_local_orders`, L).
- *When `ℤ[β]` is not maximal* [S]. Then orders with non-maximal real part `O₊ = O ∩ K⁺` appear.
  Enumerating all conjugation-stable orders `R ⊆ O ⊆ O_K` gives, for **every** `w_K = 2` polynomial at
  `p ≤ 7` (97 up to twist, maximal or not):

  `W(P) + split = mass(O_K)·Σ_O [O_{K⁺} : O₊]·u(O)/u(O₊)`.

  The sum runs over the orders that are **relative quadratic**, meaning `O/O₊` is locally free over
  `O₊` (locally `O = O₊[x]`). Here `u` is the local unit index `[Ô_K^× : Ô^×]`, and `R = ℤ[β][π]` is
  always one of these orders. This is Hurwitz's sum over orders done twice: once over the real orders
  of `K⁺`, once over the relative orders above each. `R` is Gorenstein in all 121 ordinary cases.
- *Roots of unity* [S]. When `w_K > 2` (`K ⊇ ℚ(i)` or `ℚ(√−3)`), the count is in many cases a
  sub-sum of the same weights (`K1'`), and in a few it differs (O3, 24 cases listed). This fits
  Howe's obstruction to principal polarisations (Howe 1995), which can empty an order's class of
  principally polarised varieties. It is not yet a formula.
- Credits: Cohen (1975) for `H` over totally real fields; Deligne (1969); Howe (1995) for principally
  polarised ordinary varieties and the obstruction; Marseglia (2021) for computing polarised abelian
  varieties over finite fields by orders; Achter–Williams (2015). Our links: the pencil over `K⁺`
  carries the count, the local factor is our genus-one `cohen_G` at `N𝔩`, and orders with non-maximal
  real part enter with the real-order weight `[O_{K⁺} : O₊]/u(O₊)`.

**G9. Genus three: the twist splits the count, and the even part is Cohen over the cubic `K⁺`** [S,
`scripts/numerics/genus_three_count.py`, `genus_three_twist.py`, `cm_orders.py`; L for the twist,
`Hub/TwistSplit.lean`].
- *Enumeration* [S]. All genus-three curves over `𝔽₃` are counted, each weighted by `1/#Aut`:
  hyperelliptic `y² = f` (mass `3⁵ = 243`) and smooth plane quartics (mass `3⁶ + 1 = 730`). Each is
  grouped by its Frobenius polynomial, computed from `#C(𝔽₃)`, `#C(𝔽₉)` and `#C(𝔽₂₇)`.
- *The twist* [L]. The quadratic twist `π ↦ −π` is `T ↦ −T` on local factors, which is multiplication
  by the Teichmüller vector `[−1]` (`twist_witt`), an involution (`twist_twist`). On `P⁺` it is
  `β ↦ −β` (`weilOf_twist`), and RH is twist-invariant (`rh_twist_iff`). Any count splits uniquely as
  `W = W⁺ + W⁻`, even plus odd (`even_add_odd`, `split_unique`).
- *Why the twist is needed.* A non-hyperelliptic Jacobian over `𝔽̄_q` comes down to `𝔽_q` either as
  itself or as its twist (Serre's obstruction), and `Aut(Jac C) = Aut(C) × {±1}`. Hyperelliptic counts
  are twist-even (checked). So:
  - the **even part** `W⁺(P) = W_h(P) + ½(W_q(P) + W_q(P(−x)))` is the mass of principally polarised
    threefolds with Frobenius `P`;
  - the **odd part** `W⁻(P) = ½(W_q(P) − W_q(P(−x)))` is the obstruction.
- *Even part = Cohen over `K⁺`* [S]. For all 113 ordinary irreducible twist pairs (all have `w_K = 2`):

  `W⁺(P) = mass(O_K)·Σ_O [O_{K⁺} : O₊]·u(O)/u(O₊) − [s₁ = s₂ = 0]·H(4q³ − s₃²)/6`.

  Here `mass(O_K) = e·h⁻/(Qw) = (e/8)·L_{K⁺}(0, χ_{K/K⁺})`, and the sum runs over the relative quadratic
  orders, as in G8. In the 96 cases with `ℤ[β] = O_{K⁺}`, this is `(e/8)·H_{K⁺}(β² − 4q)`, Cohen's
  function over the cubic field. The last term removes the Weil restrictions of elliptic curves from
  `𝔽₂₇`.
- *Odd part* [S]. `W⁻ ≠ 0` for 96 of the 113 pairs, and `|W⁻| ≤ ½(W_q(P) + W_q(P(−x)))` always. In 63
  pairs every non-hyperelliptic class lies on one side. The odd part is not a class number: Lachaud,
  Ritzenthaler and Zykin (2010) detect the obstruction by whether Klein's form `χ₁₈` takes a square
  value.
- *All genera.* The pattern through `g = 1, 2, 3` is the following.
  - The real Weil polynomial puts every genus in genus one over `K⁺` [L, `rh_weilOf_iff`].
  - The twist-even mass of principally polarised varieties with Frobenius `P` (`w_K = 2`) is
    `(e/2^g)·L_{K⁺}(0, χ_{K/K⁺})·Σ_O [O_{K⁺} : O₊]·u(O)/u(O₊)` [S at `g ≤ 3`, C beyond]. That is
    Cohen's `H` over the totally real field `K⁺` when `ℤ[β]` is maximal.
  - From `g = 4` on, Jacobians are a thin subset of the principally polarised varieties, so the
    statement is about polarised varieties, not curves.
  - Achter, Altuğ, Garcia and Gordon (2023) count principally polarised varieties in an isogeny
    class, in every genus, by Frobenius densities on `GSp_{2g}`. Our order sum is a class-number reading
    of the same mass.
- Credits:
  - Serre for the obstruction, and Lauter's appendix (2001);
  - Lachaud–Ritzenthaler–Zykin (2010);
  - Bergström for point counts on moduli of genus three (the totals `q⁵` and `q⁶ + 1`);
  - Achter–Altuğ–Garcia–Gordon (2023, [Algebra & Number Theory 17:7](https://msp.org/ant/2023/17-7/p01.xhtml));
  - Cohen (1975).
  Our links: the twist as the Teichmüller vector `[−1]`, the even/odd split as the mechanism, and
  Cohen over the real cubic `K⁺` as the even part.

**G10. All genera: the order sum is the bad-prime part of the local densities, and the odd moments are
the odd part** [S, `scripts/numerics/order_sum_local_densities.py`; L, `Hub/OddMoments.lean`; C for the
dictionary].
- *Two formulas for one mass.* Achter, Altuğ, Garcia and Gordon (Theorem A) count principally polarised
  varieties with Frobenius `P` (ordinary, or `q = p`) as `q^{g(g+1)/4}·τ_T·ν_∞·∏_ℓ ν_ℓ`. Here
  `ν_ℓ` is a volume of a Frobenius conjugacy class in `GSp_{2g}(ℤ_ℓ)`, and `τ_T` is the Tamagawa number of
  the CM torus. By their Lemma 6.2, `ν_ℓ = ζ_{K,ℓ}(1)/ζ_{K⁺,ℓ}(1)` away from `2p·disc P`. Ours is
  `mass(O_K)·Σ_O w(O)`, with `mass(O_K) = (e/2^g)·L_{K⁺}(0, χ)`. The analytic class number formula turns
  `L(0, χ)` into `L(1, χ)·√(d_K/d_{K⁺})/(2π)^g`, and `ν_∞` is `|D(π)|^{1/2}/(2π)^g`. So the two agree
  prime by prime if

  `τ_T = e`  and  `ν_ℓ = L_ℓ(1, χ)·Σ_ℓ·[O_{K⁺} : ℤ[β]]_ℓ / [O_K : ℤ[π, q/π]]_ℓ`  for `ℓ ≠ p`.  (∗)

  Here `Σ_ℓ` is the `ℓ`-part of the order sum. So the order sum is the class-number form of the bad-prime
  densities, and `e` is the global factor.
- *The order sum is an Euler product* [S, D1]. `Σ_O w(O) = ∏_ℓ Σ_ℓ`, where `Σ_ℓ` sums over the orders that
  differ from `O_K` only at `ℓ`. This holds on all counted data and on the 9 genus-two polynomials with
  `p ≤ 17` whose index involves two primes.
- *Genus one is Gekeler's theorem* [S, D2]. `ν_ℓ` is counted directly in `M₂(ℤ/ℓⁿ)`. It equals
  `L_ℓ(1, χ)·(σ₁(ℓ^c) − χ(ℓ)σ₁(ℓ^{c−1}))/ℓ^c`, which is (∗) with Cohen's local factor
  (`cohen_local_orders`), in 28 cases with `ℓ = 2, 3, 5`.
- *`e` against `τ_T`* [S, D3–D4]. In genus one, `τ_T = 1 = e`. AAGG's genus-four example has
  `τ_T = 2`; its field is `ℚ(ζ₂₀)`, which is unramified over its real subfield at every finite prime
  (`d_K = 2000²`), so `e = 2`. In genus two, `e = 1` whenever `P` is ordinary, irreducible and
  `w_K = 2`. The reason: an unramified `K/K⁺` lies in the genus field, so `K` is biquadratic, and then
  the twist argument forces `π² = ±p`. The search with `p ≤ 43` finds `e = 2` only with
  `w_K ∈ {4, 6, 12}`. So `τ_T = e` agrees with every known value, but our counts have not tested `e = 2`.
  That first becomes possible in genus three.
- *The Siegel reading of the even mass* [L for the local factor]. When `ℤ[β] = O_{K⁺}` the even mass is
  `(e/2^g)·H_{K⁺}(β² − 4q)`. That is Cohen's function over `K⁺`, whose local factor at `𝔩` is S65's
  Kaufhold–Cohen `G` at `N𝔩` (`cohen_kplus_local`). Over `ℚ`, `H(4q − a²)` is the Fourier coefficient
  of Zagier's weight-3/2 Eisenstein series. So in every genus the even mass is the genus-one Siegel
  factor read over `K⁺`, and the order sum carries the conductor.
- *The odd side* [L, `Hub/OddMoments.lean`; S]. For any involution `σ` that preserves the support,
  `Σ W·f = Σ W⁻·f` when `f ∘ σ = −f` (`moment_odd`), and the even part has no odd moments
  (`twistEven_moment_odd`). With `σ = twist3 : (s₁, s₂, s₃) ↦ (−s₁, s₂, −s₃)`, `s₁^a s₂^b s₃^c` is odd
  exactly when `a + c` is odd (`monomial_twist3`). Over `𝔽₃` (`#M₃ = 973`):

  | moment | `Σ W·f` | hyperelliptic | quartic |
  |---|---|---|---|
  | `s₁` | 0 | 0 | 0 |
  | `s₁³` | −752 | 0 | −752 |
  | `s₃` | −2192 | 0 | −2192 |
  | `s₁s₂` | −1472 | 0 | −1472 |
  | `s₁⁵` | −18500 | 0 | −18500 |
  | `s₁³s₂` | −16544 | 0 | −16544 |
  | `s₁s₂²` | −13664 | 0 | −13664 |
  | `s₂s₃` | −8616 | 0 | −8616 |
  | `s₁²s₃` | −10916 | 0 | −10916 |
  | `s₁²` (even) | 2676 | 728 | 1948 |

  Every odd moment comes from the plane quartics, through the obstruction. The count of principally
  polarised threefolds has no odd moments at all, so the odd moments are exactly what `M₃` has and `A₃`
  does not. The checks `Σ N₁ = #M₃,₁ = 3892 = 4·973`, `Σ N₂ = 12406` and `Σ N₃ = 30156` hold.
- *A spinor needs two full turns.* `−1` is an automorphism of every principally polarised `(A, λ)`, and
  it acts on Siegel forms of weight `k` by `(−1)^k`. So odd weight dies on `A₃`, and this is
  `twistEven_moment_odd`. A non-hyperelliptic curve does not have `−1`, so `M₃ → A₃` behaves like a
  double cover, `Spin → SO`. On the cover, Teichmüller's form `χ₉ = √χ₁₈` (Ichikawa) lives in odd
  weight. Lachaud–Ritzenthaler–Zykin read the obstruction sign off whether `χ₁₈` is a square in `𝔽_q`, that
  is, whether `χ₉ = √χ₁₈` is defined over `𝔽_q`. The twist `[−1]` turns every Frobenius angle by `π`, so it is a half-turn on each
  eigenvalue. It flips the obstruction sign, and the twist taken twice is the identity (`twist_twist`).
  That is the double cover seen in Frobenius angles: one turn reverses the spinor, two restore it.
- *`τ` from the genus-one count* [L, `Hub/TauFromCurves.lean`; S, `genus_one_tau_moment.py`]. Since
  `S₁₂ = ℂΔ`, TauCeti's Eichler–Selberg formula (Popa–Zagier's proof) gives, for every `n ≥ 1`,
  `τ(n) = −½Σ_{t² ≤ 4n} H(4n − t²)·P₁₂(t, n) − ½Σ_{dd′ = n} min(d, d′)¹¹`, with `H(0) = −1/12`
  (`ramanujanTau_eq_classNumber_sum`). At a prime the divisor term is `1`, so
  `Σ_t H(4p − t²)·P₁₂(t, p) = −2τ(p) − 2` (`ramanujanTau_prime_classNumber_sum`). By Deuring,
  `H(4p − t²)/2` is the weighted count of curves with trace `t` (S, ten primes), so
  `Σ_{E/𝔽_p} P₁₂(a_E, p)/#Aut(E) = −τ(p) − 1`. This is Birch's theorem (1968). The moments
  `S_R(p) = Σ_E a_E^{2R}/#Aut` are polynomials in `p` for `R ≤ 4`, with Catalan leading coefficients
  `1, 2, 5, 14, 42` (Sato–Tate), and
  `S₅(p) = 42p⁶ − 90p⁴ − 75p³ − 35p² − 9p − 1 − τ(p)` (S, ten primes). The odd moments vanish because
  `−1 ∈ Aut(E)` for every `E`. So `τ` enters genus one through an even moment.
- *Ramanujan's 691 in the count* [L, `classNumber_sum_mod_691`]. At a prime, the class-number sum is
  `−2σ₁₁(p) − 2` modulo `691`. In the trace formula the cusp part `τ(p)` meets the Eisenstein part
  `σ₁₁(p)` modulo the numerator of `ζ(−11) = 691/32760`. This is Ramanujan's congruence (1916), the
  same one as S47 9(c) and S55, now read in the curve count. In our language: the tenth moment of the
  count is its Eisenstein polynomial modulo `691`. This is a parallel; the congruence is Ramanujan's.
- *Higher genus, from the sources* (checked 30 Nov 2026; Bergström–Faber–van der Geer 2014,
  Cléry–Faber–van der Geer 2019, Faber 2013).
  - In genus two the first non-Tate piece is again `τ`. It is the motive `S[12]` in `V_{9,1}`,
    `|λ| = 10`, at the same threshold as Birch. `χ₁₀` (Saito–Kurokawa, `S[18]`) first appears at
    `V_{7,7}`, `|λ| = 14`. The first form that is not a lift, `χ_{6,8}`, is at `V_{11,5}`, `|λ| = 16`.
    These come from BFvdG's formula, their Conj. 6.3.
  - In genus three, the local systems with `|λ|` odd have no cohomology on `A₃`. This is
    `twistEven_moment_odd` in Lean, for the counts. On `M₃` they do, through Teichmüller forms, which are
    divisible by `χ₉`. New motives first appear at `|λ| = 17` (Faber; CFvdG §12.1 lists three systems
    there, two matching `SO(7)` forms of Chenevier–Renard).
  - So our odd moments over `𝔽₃` (weights 3 and 5) are the first data that `M₃` has and `A₃` lacks, but
    they should still be Tate-type, polynomial in `q`. The genus-three counterpart of Birch's `τ` in
    odd weight comes at `|λ| = 17`. One prime cannot test the polynomiality.
- *The conductor tower: orders, Picard groups and the Bell series* [L, `Hub/ConductorTower.lean`].
  TauCeti's class number formula for orders (Cox 7.24) gives
  `#Pic(O_{ℓ^j})·[O_K^× : O^×] = h_K·ℓ^{j−1}(ℓ − χ(ℓ))` (`picWeight_prime_pow`). The tower `j ≤ a` therefore
  sums to `h_K·(σ₁(ℓ^a) − χσ₁(ℓ^{a−1}))` (`sum_picWeight_eq_cohen`). So the genus-one order sum is a sum
  of Picard groups, and its local factor is Cohen's (`cohen_local_orders`, S65 `cohen_G`). Its Bell
  series is `(1 − χX)/((1 − X)(1 − NX))` (`cohen_bellSeries`), the factor of `ζ(s)ζ(s − 1)/L(s, χ)`, the
  Dirichlet series of `μχ ⋆ σ₁`. The statement holds for any `N`, so over `K⁺` with `ℤ[β]` maximal the
  factor at `𝔩` is that of `ζ_{K⁺}(s)ζ_{K⁺}(s − 1)/L_{K⁺}(s, χ)`.
- *`τ(p)` term by term* [L, `Hub/TauTermByTerm.lean`; S, T4]. For every imaginary quadratic `K` of
  discriminant `−n₀` and every `f ≥ 1`, `H(n₀f²) = (2h_K/w_K)·((μχ) ⋆ σ₁)(f)`
  (`hurwitz_eq_cohenAF_of_imagQuadratic`, `Hub/HurwitzGeneral.lean`). Only the divisors `g ∣ f` contribute
  (`dvd_of_sq_mul_eq`), and the roots of unity of `ℚ(i)`, `ℚ(√−3)` cancel against the unit index
  (`weight_mul_index`, from TauCeti's `index_range_unitsMap_intAddMulOrder_mul_two`). With no field in
  the statement, `H(n₀f²) = H(n₀)·((μχ_{−n₀}) ⋆ σ₁)(f)` (`hurwitz_eq_hurwitz_mul_cohenAF`), through
  TauCeti's model `ℚ(√−n₀)`. So, with `4p − t² = n₀(t)c(t)²` (`exists_fundamental_decomposition`),
  `Σ_t H(n₀(t))·((μχ_{−n₀(t)}) ⋆ σ₁)(c(t))·P₁₂(t, p) = −2τ(p) − 2` (`ramanujanTau_term_by_term`).
  Every term is Eisenstein-type: the `L`-value `H(n₀) = L(0, χ_{−n₀})`, a Bell coefficient of
  `ζ(s)ζ(s − 1)/L(s, χ)` and a polynomial. `τ` is what their sum leaves. Cohen's `H(r, N)` at `r = 1`
  is this formula. At `r = k − 1` it gives the Siegel Eisenstein coefficients (Maass), which is how
  S65 and `siegel_spinor_pencil.py` compute them.
- *Euler's primes* [L, `Hub/EulerPrimes.lean`; S]. `4(n² + n + 41) − (2n + 1)² = 163`, so for a prime
  `p = n² + n + 41` the `t = 2n + 1` term of `τ(p)` has `H(163) = 1` (`euler_term`, from TauCeti's class
  number one). By Deuring that term is a single curve, the CM curve with `j = −640320³`. This is checked
  for `n ≤ 6`, where it is the only `j` with `|a_p| = 2n + 1` (`harder_41_euler_163.py`, H3).
  `euler_prime`: `n² + n + 41` is prime for `n ≤ 39`, because no prime below `41` divides it (each is
  inert in `ℚ(√−163)`, Rabinowitsch's criterion for `h = 1`). At `n = 40` the value is `41²`.
- *Framing.* The order sum, its Euler product and its Bell series are on the Eisenstein side: `ζ`,
  `L`, `σ` and the Siegel–Eisenstein local factors. The cusp forms are what the weighted moments leave
  after that side is taken out: `τ` at `|λ| = 10`, `χ₁₀` at `14`, `χ_{6,8}` at `16`, and the `χ₉`-type
  motives at `|λ| = 17` in genus three. The order sum does not give `τ`'s own Euler product, which
  comes from Hecke (S57 `Bell.lean`, `heckePoly`).
- *The zeta ratio and the volume* [C; S58 in Lean]. AAGG's `ν_ℓ` are volumes normalised by
  `#GSp_{2g}(ℤ/ℓⁿ)`. Away from `2p·disc P` they are the local factors of `ζ_K/ζ_{K⁺}`. The group orders
  multiply to S58's Tamagawa form: `∏_ℓ #Sp(2g, 𝔽_ℓ)/ℓ^{g(2g+1)} = ∏_j ζ(2j)^{−1}`
  (`siegelVolume_eq_tamagawa_group`), so `V_g = 2∏π^{−j}Γ(j)ζ(2j)` (Siegel). In the orbifold
  normalisation the same volume is Harder's `χ(Sp_{2g}(ℤ)) = ∏_{j ≤ g} ζ(1 − 2j)`: `−1/12` and
  `−1/1440`. So `vol(F_g)` (S58, open as `V_n = vol(F_n)`) is the total mass behind the order sums, and
  each isogeny class contributes `ζ_K/ζ_{K⁺}` at the good primes.
- Credits:
  - Achter–Altuğ–Garcia–Gordon (2023) for the densities; Gekeler (2003) in genus one;
  - Zagier (1975) and Cohen (1975) for `H`;
  - Ichikawa (1995) for `χ₉`; Lachaud–Ritzenthaler–Zykin (2010);
  - Bergström–Faber–van der Geer (2014) for odd local systems on `M₃` and Teichmüller forms;
  - Serre for the obstruction;
  - Eichler (1955), Selberg (1956), Zagier, Popa–Zagier (2020; formalised in TauCeti), Deuring (1941),
    Birch (1968), Ramanujan (1916), Faber (2013), Cléry–Faber–van der Geer (2019), Siegel (1943),
    Harder (1971).
  Our links: the order sum as the class-number form of the bad-prime `ν_ℓ` (∗), the Euler product, the
  guess `τ_T = e` with the genus-two `e = 1` lemma, and odd moments as the odd part of the twist split.

**G11. All genera together: one pencil, two sides, one grading** [L where marked; S; C].

Every genus reduces to genus one over `K⁺` in three ways: through the Euler factor, through the
count, and through the local factors. The twist adds a `ℤ/2` grading. The cusp forms are what is left
after the Eisenstein side is taken out.

| layer | `g = 1` | `g = 2` | `g = 3` | every `g` |
|---|---|---|---|---|
| Euler factor = pencil over `K⁺`; local RH ⇔ Hasse at each real place | `rh_genus_one_iff` [L] | `rh_genus_two_iff` [L] | `rh_weilOf_iff` [L] | `rh_weilOf_iff` [L] |
| inside the interval = tempered; a real pair outside = Eisenstein/CAP | `eisenstein_genus_one` [L] | `rh_fails_of_real_pair` [L]; every Saito–Kurokawa lift at every `p`: `saitoKurokawa_not_rh` [L]; `χ₁₀` at 2, `χ₁₂` at 3 [L, factors from S] | — | `pencil_root_outside` [L] |
| count = `mass(O_K)` × order sum (Eisenstein side) | `H(n₀f²) = (2h_K/w_K)·((μχ) ⋆ σ₁)(f)`, every `K`, every `f` (`hurwitz_eq_cohenAF_of_imagQuadratic`) [L] | Cohen over `K⁺` and the order sum [S, 238 cases] | even part, 113 pairs [S] | AAGG with `τ_T = e` [C] |
| order sum = Euler product; Bell series | `(1 − χX)/((1 − X)(1 − NX))`, `(μχ) ⋆ σ₁` (`cohen_bellSeries`, `cohenAF_prime_pow`) [L] | Euler product [S]; over `K⁺` with `ℤ[β]` maximal, `ζ_{K⁺}ζ_{K⁺}(s−1)/L_{K⁺}` [C] | Euler product [S] | [C] |
| total mass | `π/3`, `ζ(−1) = −1/12` | `ζ(−1)ζ(−3)` | `ζ(−1)ζ(−3)ζ(−5)` | `V_g = 2∏π^{−j}Γ(j)ζ(2j)` [L, S58]; Harder's `∏ζ(1 − 2j)` [source] |
| twist `[−1]`: even and odd parts | odd part 0 (`−1 ∈ Aut E`) | odd part 0 (all hyperelliptic) | odd = Serre's obstruction [S] | split, `twist_twist`; odd moments see only `W⁻`, and `A_g` has none [L] |
| cusp remainder in the moments | `τ` at the tenth moment (`ramanujanTau_eq_classNumber_sum` [L]; Birch [S]) | `τ` again at `|λ| = 10`; `χ₁₀` at 14; `χ_{6,8}` at 16 [source] | odd: `χ₉`-type at `|λ| = 17` [source] | — |
| Ramanujan–Petersson for cusp forms | `ramanujan_iff_local_rh` [L]; true by Deligne [not in Lean]; `p = 2, 3` [L] | Weissauer, non-lifts [not in Lean]; the weight-20 non-lift at `p = 2, 3`: `nonLift20_rh_two`, `nonLift20_rh_three` [L, eigenvalues from S] | — | open in general |
| where Eisenstein meets cusp | `691 ∣ ζ(−11)`: `classNumber_sum_mod_691` [L]; S47, S55 | Harder's congruence modulo 41: `41 ∣ Λ(ΔE₁₀, 14)` [S]; the congruence is Harder's [source] | — | — |

*Siegel spinors* [S, `scripts/numerics/siegel_spinor_pencil.py`]. The genus-two spinor factor
`Q_p(X) = 1 − λ(p)X + (λ(p)² − λ(p²) − p^{2k−4})X² − p^{2k−3}λ(p)X³ + p^{4k−6}X⁴` is a pencil of weight
`q = p^{2k−3}` over the two roots `β` of `P⁺`. Everything here is built from scratch:
- Siegel Eisenstein coefficients from Maass's formula through Cohen's `H(k − 1, N)`;
- Igusa's `χ₁₀ ∝ E₄E₆ − E₁₀` and `χ₁₂ ∝ 441E₄³ + 250E₆² − 691E₁₂`;
- `T(p)` on Fourier coefficients;
- Andrianov's rationality `Σ_d a(p^dT)X^d = a(T)(1 − p^{k−2}X)(1 − χ(p)p^{k−2}X)/Q_p(X)` at `h = 1`
  forms `T`. Its numerator was read off from `χ₁₀` at four forms and checked on `χ₁₂` and on the
  non-lift.

The results:
- `χ₁₀` and `χ₁₂` are the Saito–Kurokawa lifts of `ΔE₆` and `ΔE₁₀`: `λ(2) = 240` and `2784`. Their
  factors have `|α|²/q = ½, 1, 1, 2`, and one `β` at `β²/4q = (p + 1)²/4p` lies outside
  (`pencil_root_outside`).
- `S₂₀ = ⟨χ₁₀², E₄²χ₁₂, E₄E₆χ₁₀⟩` has `T(2)` characteristic polynomial
  `(x + 840960)(x² − 1378464x + 328189501440)`. The quadratic is `T₂` on `S₃₈` shifted by `2¹⁹ + 2¹⁸`
  (the lifts). The linear factor is the non-lift, with `λ(2) = −840960` and `λ(3) = 346935960`
  (Kurokawa's values). All four roots lie on `|α|² = p³⁷` at `p = 2, 3`, and both `β` lie inside
  (`β²/4q = 0.054, 0.81` and `0.44, 0.16`).

So the pencil does sort lifts from non-lifts at level one, prime by prime. In Lean
(`Hub/SpinorFactor.lean`):
- the spinor factor is the reverse of `weil2 q λ(p) c₂` (`spinorEuler_eq`), and Ramanujan–Petersson at
  `p` is Hasse's bound over `K⁺` (`rh_spinor_iff`);
- the Saito–Kurokawa factor splits as `(α − p^{k−1})(α − p^{k−2})(α² − aα + p^{2k−3})`
  (`spinor_saitoKurokawa`), so every lift fails at every prime (`saitoKurokawa_not_rh`), while its cusp
  part is tempered exactly when Ramanujan holds for `f` (`saitoKurokawa_rh_cusp`);
- `hasse_of_quadratic` turns Hasse's bound into three integer inequalities on the coefficients. With it,
  the non-lift's factors at `2` and `3` are certified tempered (`nonLift20_rh_two`,
  `nonLift20_rh_three`). The eigenvalues are inputs from the script; the form itself is not in Lean.
- Maass's eigenvalue theorem on coefficients (`Siegel/MaassHecke.lean`, `hecke_eq_smul_of_maass`): if
  `A(n, r, m) = Σ_{d ∣ (n,r,m)} d^{k−1}c((4nm − r²)/d²)` and `c` is a `T(p²)`-eigenvector with
  eigenvalue `a`, then `T(p)F = (a + p^{k−1} + p^{k−2})F`, at every `p`. The local input is the root
  count `1 + (−D/p)` of the binary form on `P¹(𝔽_p)` (`rootNum_eq`), the same count as the Plücker
  roots of S65 — the splitting of `p` in `ℚ(√−D)`. So the `p^{k−1}, p^{k−2}` part of `λ(p)` (the
  `ζ(s − k + 1)ζ(s − k + 2)` of the spinor factor) comes from the shear `T(p)` and the quadratic field
  of each coefficient.

*Three primes from `L`-values* [S, `harder_41_euler_163.py`]. For `f = ΔE₁₀` with
`Λ(s) = Γ(s)L(f, s)/(2π)^s`:
- `Λ(14)/Λ(20) = 41/13680`. This `41` is Harder's prime at `s = j + k = 14`, `(j, k) = (4, 10)`. Faber
  and van der Geer checked the congruence `λ_F(p) ≡ p⁸ + a_f(p) + p¹³ (mod 41)` for `F ∈ S_{4,10}` for
  `p ≤ 37`. Atobe–Chida–Ibukiyama–Katsurada–Yamauchi prove a stronger congruence under conditions that
  can be checked in examples; whether this case was checked there was not confirmed.
- The odd ratios all carry `131·593`, the primes of `B₂₂ = 11·131·593/138`. This is the weight-22
  analogue of Ramanujan's `691`: `a_f(n) ≡ σ₂₁(n) (mod 131·593)`, checked for `n ≤ 50`. It is also the
  constant in Igusa's normalisation of `χ₁₂`.
- Euler's `41 = (163 + 1)/4` comes from `h(−163) = L(0, χ_{−163}) = 1`. Both `41`s come from
  `L`-values, an Eisenstein-type class number in Euler's case and a cusp-form critical value in
  Harder's. No relation between them is known, so the shared `41` is a coincidence of small primes.

*What this says about RH.*
- **The local statement is the pencil.** For each Euler factor, the Riemann hypothesis (Weil for
  curves, Ramanujan–Petersson for eigenforms) is Hasse's inequality `β² ≤ 4q` at every real place of
  `K⁺`. For curves, positivity proves it (G7: `rh_iff_pencil_nonneg`, Weil's argument). For `τ` it is
  `ramanujan_iff_local_rh`, and the proof is Deligne's.
- **Our counts restate Ramanujan; they do not prove it.** Eichler–Selberg and Deuring give
  `−τ(p) − 1 = Σ_{E/𝔽_p} p⁵·U₁₀(cos θ_E)/#Aut(E)`. Hasse alone gives `|τ(p) + 1| ≤ 11p⁶`. Ramanujan's
  `2p^{11/2}` is exactly square-root cancellation over the `p` curves. That is the vertical Sato–Tate
  law (Birch, Katz), whose source is Deligne's theorem.
- **The Euler product does not reach the global RH of `L(Δ, s)`.** Mordell's Euler product
  (`tau_eq_eulerProduct`, in Lean) and local RH at every `p` give absolute convergence for
  `Re s > 13/2`. The zeros on `Re s = 6` are a global statement. The recent Lean proof covers `ζ` and
  Dirichlet `L`-functions, and `L(Δ, s)` is outside it. Weil's positivity criterion is the global
  form of the pencil (`docs/WEIL-POSITIVITY-NOTES.md`).
- **The pencil sorts the spectrum.** Eisenstein series, Saito–Kurokawa lifts and the trivial factors
  in the counts have a real root outside the interval. Tempered cusp forms have all roots inside.
  The order sums, being Eisenstein, carry the outside part. The cusp forms are the remainder, and the
  conjectures of Ramanujan type say the remainder stays inside.

*Credits.* Weil, Hasse, Ramanujan, Petersson, Mordell, Deligne, Eichler, Selberg, Deuring, Birch,
Katz, Cohen, Hurwitz, Kronecker, Cox (Theorem 7.24), Saito–Kurokawa, Weissauer, Harder, Siegel, and
Achter–Altuğ–Garcia–Gordon. TauCeti formalised Eichler–Selberg (Popa–Zagier), the class numbers of
orders and the forms-to-Picard bridge. Our links: the pencil as the common form of local RH; the
order sum as the Eisenstein side, with its Euler product and Bell series; and the twist grading, with
the cusp remainder read off in the moments.

## 3. The bookkeeping layer: local factors are Witt vectors

`Hub/LocalFactors.lean` [L] places every local factor of the tree in the big Witt ring
(`E([a]) = 1 − aX`, Witt sum = product of factors):

| strand | Witt vector |
|---|---|
| Hecke eigenform, Satake `α, β` | `[α] + [β]` |
| `τ` mod 691 | `[1] + [p^{11}]` |
| level 11 mod 5 | `[1] + [p]` |
| Siegel genus two, good `p` | `[1] + [−χp]` |
| Siegel genus two, every `T`, odd `p` | `E([χp])·L = E([1] + [p] + [−p])·F` (Kaufhold) |
| Siegel degree `2k + 1`, `2k + 2`, good `p` | `[1] + Σ([pⁱ] + [−pⁱ])`, and `+ [−εp^{k+1}]` |

**G6. Two towers, two algebras** [L].
- **Genus tower.** Adding a hyperbolic plane is affine on the Witt ring: `w ↦ [1] + [−p] + [p]·w`
  (`hyperbolic_witt`).
- **Conductor tower.** Descending the volcano is affine on the Cauchy algebra:
  `G ↦ 1 − χpX + p³X²G` (`kaufG`).

In both cases each step is one index-`p` move.

## 4. The simple configuration

In genus one everything above is **a line meeting a conic**:
- the conic is the rank-one forms `bc = x²`, the null cone of the Fourier space;
- the line is a Siegel index `T`, which is the norm form of an order `ℤ[α]`;
- over `𝔽_p` they meet in `1 + χ(Δ)` points (`line_meets_conic`, L): secant, tangent or missing;
- over `ℤ/p^K` the meeting points are the non-descending isogenies (G4), and the depth of the tangency
  is the conductor;
- on the four curves of `α` the same discriminant is the Gram determinant (G1);
- for the Frobenius of a curve over `𝔽_q`, Hasse's bound says the line does not cut the conic over
  `ℝ` (G2).

In genus two the conic becomes the Lagrangian quadric in `ℙ⁴`, with `ℤ⁴` its spinor. In genus `g` the
line becomes a `2g × 2g` index, and Weil's theorem says it is positive (G5).

## 5. Open threads

- **[S → L, G8]** The genus-two count as Cohen's `H` over `K⁺`: exact for `w_K = 2`. Open: the `w_K > 2`
  correction via Howe's obstruction, and a proof of the order sum (Deligne's modules plus Shimura's
  class groups of relative quadratic orders).
- **[open, G9]** The odd part `W⁻` in genus three: a formula through `χ₁₈` or through the Shimura class
  group's action on the obstruction sign; `𝔽₅` would need about `3·10¹⁰` quartics, so a sampled or
  orbit-wise count.
- **[C, G10]** `τ_T = e` for the CM torus, and the local identity (∗) for `g ≥ 2`. Test it with a
  genus-three `P` that has `e = 2` and `w_K = 2`, if one exists, or with Li–Rüd's appendix to AAGG
  (not yet read). In genus two, test it by counting `ν_ℓ` in `GSp₄(ℤ/ℓⁿ)` at `ℓ = 2, 3`.
- **[L, G10–G11, done 30 Nov 2026]** `H(n₀f²) = (2h_K/w_K)·((μχ) ⋆ σ₁)(f)` for every imaginary
  quadratic field and every `f`, and `τ(p)` term by term (`Hub/HurwitzGeneral.lean`,
  `Hub/TauTermByTerm.lean`). Next: Kronecker–Hurwitz `Σ_t H(4p − t²) = 2p` with Popa–Zagier's
  augmentation, so that the Deuring weights sum to `p` in Lean.
- **[L, G11, done 30 Nov 2026]** The genus-two spinor factor in Lean (`Hub/SpinorFactor.lean`).
  Still open: the Siegel forms themselves in Lean (TauCeti has `SiegelModularForm`, and S62 has
  `E⁽²⁾_k`), which would turn the eigenvalue inputs into theorems. Done 30 Nov 2026: stage A
  (`coeff₂_mul_eq_sum`), D′ (`hecke_eq_smul_of_maass`) and B1, the Maass lift as a
  `SiegelModularForm` (`maassLift`, `hecke_maassLift`), needing no growth hypothesis after Hecke's
  bound for Jacobi cusp forms (`maassLiftOfCusp`, `Siegel/JacobiBound.lean`); `φ_{10,1} = η¹⁸ϑ₁²` and
  `χ₁₀` are built (`Siegel/PhiTenForm.lean`), and `χ₁₀` is a Hecke eigenform at every prime,
  `T(p)χ₁₀ = (c₀(3p²) + (−3/p)p⁸ + p⁸ + p⁹)χ₁₀`, by `J^cusp_{10,1} = ℂφ_{10,1}`
  (`Siegel/JacobiDimOne.lean`, `Siegel/KohnenTen.lean`; `λ(2) = 240` as above). The same for
  weight 12: `φ_{12,1}` from the three even thetas, `J^cusp_{12,1} = ℂφ_{12,1}` and
  `T(p)χ₁₂ = (c₀(3p²) + (−3/p)p¹⁰ + p¹⁰ + p¹¹)χ₁₂` (`Siegel/PhiTwelveForm.lean`,
  `Siegel/KohnenTwelve.lean`; `λ(2) = 2784`). The vector-valued `χ_{6,8}`, and
  Harder's `S_{4,10}`, need Taïbi's or Cléry–van der Geer's tables, or covariants.
- **[S → C, G10]** The Bell series over `K⁺` when `ℤ[β]` is not maximal. There the local order sum
  depends on the lattice of orders at `𝔩`, not only on `N𝔩` and the exponent, so the local factor may
  be a new rational function. This needs the local sums `Σ_𝔩` from `order_sum_local_densities.py`,
  tabulated over families.
- **[open, G10]** The odd moments of `M₃` against the traces of Bergström–Faber–van der Geer on the
  local systems `V_λ` with `|λ|` odd, and the sign of `χ₉` on each quartic over `𝔽₃` against `W⁻`.
  In genus one, `τ` enters through an even moment because `−1` acts on every elliptic curve. In genus
  three, the odd moments are the part that `−1` does not reach. Their first non-Tate piece should
  appear at `|λ| = 17` (Faber), through `χ₉`. Testing this needs counts over `𝔽₅` or more primes.
- **[L target, G4]** `N_T(p^K)` equals the number of `End`-stable cyclic subgroups of order `p^K`, in
  Lean, through TauCeti's `cyclicIsogenyPolynomial` (primitive matrices of determinant `p^K`).
- **[L target, G3]** The count of curves by trace (Deuring), via TauCeti's point counts, against our
  `cohen_G` at `k' = 0`.
- **[L target, G5]** `T_C ≥ 0` from TauCeti's degree form in genus one (done as G2), then Rosati in
  genus two when the library has it.
- Toy models: the unpublished notes on physical parallels A25–A27 (singletons, Talbot revivals, `su(3)` level one).

Credits:
- Hasse (1933) and Weil (1948) for the bound and its proof by positivity;
- Deuring (1941) and Kronecker–Hurwitz for the counts;
- Kohel (1996) for volcanoes, and Dedekind for ideals and roots;
- Kaufhold (1959), Cohen (1975) and Katsurada (1999) for the Siegel factors;
- Witt (1937) and Cartier for the Witt model;
- Shioda–Mitani (1974) for binary forms as transcendental lattices;
- Deligne (1969), Shimura–Taniyama, Gekeler (2003) and Achter–Williams (2015) for G7;
- Cohen (1975, totally real fields), Howe (1995) and Marseglia (2021) for G8;
- Serre, Lauter (2001), Lachaud–Ritzenthaler–Zykin (2010), Bergström and Achter–Altuğ–Garcia–Gordon (2023) for G9;
- Achter–Altuğ–Garcia–Gordon (2023), Gekeler (2003), Zagier (1975), Ichikawa (1995) and Bergström–Faber–van der Geer (2014) for G10;
- Deligne (1974), Saito–Kurokawa, Weissauer (2009), Mordell (1917) and Katz for G11;
- TauCeti for the degree form and the Hasse bound in Lean.

No novelty is claimed. The links named G1–G11 are the routes by which our constructions reach these
results.
