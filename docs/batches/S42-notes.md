# S42 notes: from Dirichlet to Hecke, Artin and Deligne, through the Epstein zeta function

Written 25 Nov 2026, after S41. These notes answer the author's questions of that day, state the
working assumption precisely, list what was checked, and grade the speculation. The brief of S42 acts on
them.

## 1. Answers

### 1.1 What we have on the Epstein zeta function

| Where | Result |
|---|---|
| S22 (16 Nov), `Zeros/TwoSquares.lean`, `EisensteinLattice.lean`, `IdealCount.lean` | `∑′(c² + d²)^{−s} = 4ζ(s)L(s, χ₋₄) = 4ζ_{ℚ(i)}(s)`; the same at `ρ` with `χ₋₃`; `E*(i, 2) = (2π²/3)·G` |
| S27, `Zeros/EisensteinFE.lean`, `EisensteinValues.lean` | `E*(i, s)` continued to `ℂ`, residue `π` |
| S41 stage 2, `EpsteinZeta/FunctionalEquation.lean` | **any full lattice** `L` of the mixed space of a number field: continuation, `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`, residue `π^{n/2}/(Γ(n/2) covol L)`; scaling `Z_{aL} = (a²)^{−s} Z_L` |
| S41 stage 2, `EpsteinZeta/GaussianIntegers.lean` | the instance `ℤ[i]` and the flux lattice `√c·ℤ[i]`, residue `π/c` |

Not yet done: lattices other than `ℤ[i]` and `ℤ[ρ]` as instances; harmonic polynomials; special values;
the Tauberian count.

### 1.2 Can we use it? Yes, in four ways

The Epstein zeta function is the place where Dirichlet L-functions turn into Hecke L-functions.

1. **Ideal classes (finite-order Hecke characters).** An ideal `𝔞` of an imaginary quadratic field `K`
   is a lattice in `ℂ` with `‖α‖² = N(α)` (`mixedInner_self_eq_norm`). Its Epstein zeta function is the
   partial zeta function of one ideal class. Summing over the class group `Cl(K)` gives `ζ_K`. Summing
   against a character `χ` of `Cl(K)` gives the Hecke L-function `L(s, χ)`. So `EpsteinFE` already
   contains the continuation and functional equation of every class-group L-function, by a finite sum.
   - `D = −4, −3` (class number 1): one lattice, `Z = w·ζ(s)L(s, χ_D)`. This is where we were.
   - `D = −20` (class number 2): `Z_{x²+5y²} ± Z_{2x²+2xy+3y²} = 2ζ(s)L(s, χ₋₂₀)` and
     `2L(s, χ₋₄)L(s, χ₅)`. The class character is a genus character, so everything is still Dirichlet.
   - `D = −23` (class number 3): `Z_{Q₀} − Z_{Q₁} = 2L(s, η(z)η(23z))`. This L-function is not a product
     of Dirichlet L-functions. It is one function with three names: the Hecke L-function of a cubic
     class character of `ℚ(√−23)`, the Artin L-function of the 2-dimensional representation of `S₃`
     (the field of `x³ − x − 1`, S40(d)), and the L-function of a modular form of weight 1.
2. **Harmonic polynomials (Hecke characters of infinite order).** Weight the lattice sum by a harmonic
   polynomial `P(x, y) = (x + iy)^k`. On `ℤ[i]` this gives `L(ψ^k, s)` for Grössencharaktere, the `ψ`
   of S41 stage 3 among them. Hecke's proof of the functional equation is theta inversion with `P`
   inserted. That would give the continuation of `L(ψ², s)` from our own machinery.
3. **Special values (Deligne's periods).** At integers the lattice sums are periods:
   `∑′(a + bi)^{−4} = ϖ⁴/15` (Hurwitz), with `ϖ = Γ(1/4)²/(2√(2π)) = 2.62205…` the lemniscate constant,
   the period of the elliptic curve `ℂ/ℤ[i]`. Checked today: `L(η(4z)⁶, 2) = ϖ²/8` and
   `L(η(4z)⁶, 1) = ϖ²/(4π)` to 12 digits. Deligne's conjecture says a critical value is a rational
   multiple of a period read from the Hodge structure. Here the Hodge structure is `T` of the Fermat
   quartic, and `ϖ²` should be the integral of the holomorphic 2-form over a transcendental cycle.
4. **Counting (the flux count).** The residue is the density of lattice points; S41 stage 2c.

### 1.3 Gluing: not yet, and it means three things

- **Surfaces.** A genus-two surface is two one-holed tori glued (note of 15 Nov; S17's coupling `Z₁₂`).
  Only the remark exists.
- **Lattices (Nikulin).** `NS ⊕ T` has finite index in the unimodular lattice `H²(X, ℤ)`. The quotient is
  the glue group, and `disc(NS) = −disc(T)`. This is what we need next: the integral Hodge classes in
  `T ⊗ T`, hence the constant `c` of the flux lattice, depend on the glue. Not done.
- **Sheaves.** Local sections that agree on overlaps glue. The nerve of an open cover is a simplicial
  complex and Čech cohomology is its cohomology. This is where gluing and the simplicial side meet.
  Not done.

### 1.4 Motivic concepts: we have realisations, not motives

A pure motive (Grothendieck) is a triple `(X, p, n)`: a variety, an idempotent correspondence `p`
(an algebraic cycle on `X × X` with `p ∘ p = p`), and a twist. A realisation is what `p` cuts out of
one cohomology theory.

| Object | Betti | Hodge | ℓ-adic (Frobenius) | Projector (the motive itself) |
|---|---|---|---|---|
| `Δ` (weight 12) | `H¹_par`, `Cohomology/` | types `(11,0), (0,11)`, `HodgeHecke.lean` | `τ(p)`, statement (S31) | not constructed |
| `T` of the Fermat quartic | rank 2 | types `(2,0), (0,2)` | `ψ(π) + ψ(π̄)`, numerics | **`Δ_T`**, S41 stage 5 |

`Δ_T` is a Chow–Künneth projector. `(X, Δ_T, 0)` is the transcendental motive of `X`, and S41's
decomposition of the diagonal into point, `NS`, `T` and point parts is a decomposition of the motive of
`X`. So S41 reached the motivic level once, without the name.

### 1.5 Simplicial side: what exists and what to add

Exists: `PSL(2, ℤ) = ℤ/2 ∗ ℤ/3` and group cohomology (`Cohomology/Presentation.lean`, S13); the triangle
`i, ρ, ∞` and the orbifold Euler characteristic (`Orbifold/`, S30).

To add, on the Fermat quartic itself:
- **Characters.** `μ₄⁴` acts on `X`. `H²_prim` splits into 21 lines indexed by `a ∈ {1,2,3}⁴` with
  `∑aᵢ ≡ 0 mod 4`. The Hodge type is read from `⟨a⟩ = ∑aᵢ/4`: one `(2,0)`, nineteen `(1,1)`, one `(0,2)`.
  `T` is the pair `(1,1,1,1), (3,3,3,3)`. Frobenius acts on the line `a` by a Jacobi sum (Weil 1949),
  and Jacobi sums are Hecke characters (Weil 1952). This is the historical bridge from Fermat varieties
  to Hecke L-functions, and `ψ` should be the Jacobi-sum character of `(1,1,1,1)`.
- **Pham's polyhedron.** The affine Fermat surface retracts onto the join `μ₄ ∗ μ₄ ∗ μ₄`, a simplicial
  complex with 12 vertices, 48 edges and 64 triangles (Pham 1965; from memory). Its `H₂` has rank 27 and
  is cyclic over the group ring. Integrating the 2-form over one triangle is a Beta integral.
  This is the triangulated model that grounds `H²`, the periods and the lattice.

### 1.6 Language: old and new names for things we already have

| We said | Modern name | Our example |
|---|---|---|
| Dirichlet character mod `n` | 1-dimensional Galois representation of `Gal(ℚ(ζ_n)/ℚ)`; Hecke character of `ℚ` of finite order; automorphic representation of `GL₁` | `χ₋₄`, `χ₈` |
| "convolution of characters gives the field" | `ζ_K = ∏_χ L(s, χ)`: Artin factorisation of the regular representation | `ℚ(ζ₁₂)`, `ℚ(ζ₈)` |
| Epstein zeta of a form class | partial zeta function of an ideal class | `x² + 5y²` |
| `ψ(a + bi) = ±(a + bi)²` | algebraic Hecke character (Grössencharakter) of infinity type `z²`; CM motive | `η(4z)⁶` |
| CM modular form | automorphic induction from `GL₁(K)` to `GL₂(ℚ)` | 32a, 27a, `η(4z)⁶` |
| coefficient `a_p` | trace of Frobenius on a 2-dimensional ℓ-adic representation | `T` |
| "the L-function of `X`" | Hasse–Weil L-function of `H^i(X)`; L-function of a motive | `L(H⁴(X × X), s)` |
| gamma factor | the Euler factor at the infinite place, read from Hodge numbers | S40(g) |
| critical value `= π^a ×` period | Deligne's conjecture | `L(η(4z)⁶, 2) = ϖ²/8` |
| pole order = number of cycles | Tate's conjecture | 109 / 212 / 404 |
| rational class orthogonal to `Ω` | Hodge class | 404 |
| Siegel theta of a lattice, all degrees | theta correspondence for the dual pair `(O(n), Sp(2g))`; Rallis tower | `Siegel/DualPair.lean` |

## 2. The working assumption, stated precisely

The author's working assumption, 25 Nov 2026: the convolutions of Dirichlet characters that produce the
primes are a novel construction, and the Siegel theta series of the corresponding arithmetic functions,
taken in increasing rank, are a powerful tool for analysing them, the more so because the work can be
done under GRH.

Read as three parts:

1. **The convolution lattice.** `1 ∗ χ_D = r_Q/w`: a convolution of characters is the representation
   count of a lattice (`ℤ[i]`, `ℤ[ρ]`, an ideal class), and `ζ_K = ∏_χ L(s, χ)`.
   *Status: classical* (Dirichlet, Dedekind, Artin). It is not novel, and that is useful: the whole
   modern apparatus applies to it.
2. **The tower.** For the same lattice `L` of rank `n`, the Siegel theta series of degree
   `g = 1, 2, 3, …`. The coefficient at a `g × g` matrix `T` counts `g`-tuples of lattice vectors with
   Gram matrix `T`. *Terminology:* the growing index is the **degree** (genus) `g`; the **rank** `n`
   belongs to the lattice. Both directions exist; the dual pair `(O(n), Sp(2g))` ties them.
   *Status: classical objects* (Siegel, Weil, Rallis, Kudla). Checked today for `ℤ[i]`: the degree-two
   coefficient counts Gaussian divisors, `r(T) = #{α : Nα = a, α ∣ b ± i√det T}`. So raising the degree
   by one turns convolution over `ℤ` into arithmetic in `𝒪_K`. That is the same step as Dirichlet to
   Hecke, made by the tower.
3. **GRH.** *Status: a theorem for ζ and Dirichlet L-functions* since 21 Nov 2026 (formal proof,
   certified; not yet understood by humans). It therefore holds for `ζ_K` of every abelian field, and
   for the Epstein zeta functions of `ℤ[i]` and `ℤ[ρ]`. It is still a hypothesis for Hecke characters
   that are not Dirichlet (`D = −23`, `ψ`) and for `GL₂`.

What could be ours is the combination, and the computations on our examples. The first stage of
S42 is a prior-art check on exactly this.

**Symmetry is not stability.** A functional equation alone does not put zeros on the line. For
`D = −20`, `Z_{x²+5y²} = ζ(s)L(s, χ₋₂₀) + L(s, χ₋₄)L(s, χ₅)`: two terms, each satisfying GRH (now a
theorem), with the same functional equation. Their sum has infinitely many zeros off the line, even in
`Re s > 1` (Davenport–Heilbronn 1936). The Euler product is the extra ingredient. This is a clean
place to study "stability between L-functions": one lattice, two Euler products, an explicit
interference.

## 3. Checked today

Asserted by `scripts/numerics/s42_evidence.py`; the full record, with the links between the results
and the sources, is `docs/batches/S42-evidence.md`.

| Claim | Check |
|---|---|
| Degree-two theta of `ℤ[i]` = Gaussian divisor counts | 14,667 matrices `T` with entries ≤ 25, exact |
| `L(η(4z)⁶, 2) = ϖ²/8`, `L(η(4z)⁶, 1) = ϖ²/(4π)`, `E₄(i) = 3ϖ⁴/π⁴` | 45 digits |
| `D = −20`: `r₀ ± r₁ = 2(1 ∗ χ₋₂₀)`, `2(χ₋₄ ∗ χ₅)` | `n ≤ 300`, exact |
| `D = −23`: `θ_{Q₀} − θ_{Q₁} = 2η(z)η(23z)` | `n ≤ 300`, exact |
| Characters by Hodge type: surface; fourfold `Y ⊂ ℙ⁵` | 1, 19, 1; 21, 141, 21 |
| The 960 planes on `Y` (`P² = 7`, `−2` along a line, `1` at a point) | rank 142, positive definite, `∑P = 240·h²` |
| Galois character on the plane lattice | `(142, 0, 42, 0)`: 46 / 92 / 142 classes over ℚ / ℚ(i) / ℚ(ζ₈) |
| `#Y(𝔽_p) = 1 + p + … + p⁴ + p²(t(p) − 1) + s(p)·p·a_p(η(4z)⁶)`, `s = 21, 0, 9, 0` | exact at the 45 odd primes below 200 |

The last three lines are the Hodge conjecture and the Tate conjecture on a fourfold that is not a
product: 142 = 1 + 141 Hodge classes from the characters, a plane lattice of that rank, and point
counts that match. The theorem is Shioda's and Ran's (degree prime or 4). The transcendental part of
`H⁴(Y)` is 21 copies of `T(−1)`, the same `ψ` as on the surface.

## 5. Sources

Checked by search on 25 Nov 2026: Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245
(1979) 175–198, and Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980) 121–142 (degree
prime or 4, through a secondary source); Davenport–Heilbronn 1936 (through Lee, arXiv:1204.6297);
Weil, *Jacobi sums as "Grössencharaktere"*, Trans. AMS 73 (1952) 487–495; the Rallis tower and stable
range (arXiv:1207.4709); Aspinwall–Kallosh hep-th/0506014; Moore hep-th/9807087; Buskin
arXiv:1510.02852; the Lean FRO and Mathlib Initiative statement of 21 Nov 2026.

The items that were from memory when these notes were written (Pham, Hurwitz, Damerell,
Chowla–Selberg, Deligne, Bombieri–Hejhal, the tower of theta lifts, the Schottky form, the
transcendental lattice `⟨8⟩ ⊕ ⟨8⟩`) were checked in stage 0 of S42: see `docs/batches/S42-progress.md`,
"Sources", with the corrections in its §0.4 (Pham does not say "join"; Bombieri–Hejhal assume a
spacing hypothesis, not pair correlation; Ran's theorem is for prime degree). Koecher–Maass series for
theta series of binary forms is still from memory.
