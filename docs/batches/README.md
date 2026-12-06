# The batches

The library was written in batches, numbered `S41` to `S56`: each is a stretch of work on one question. Every batch
has a progress log; most have a plan, and several have a package (the account of the finished batch), a list of
sources, or notes. The roadmap (`ROADMAP.md`) has one row per batch, and the proof
outlines (`PROOF-OUTLINES.md`) give the proofs at a glance. The Lean file names in the logs are those of the time; `NAMING-MAP.md` gives the present paths. Grades are written `Lean`, `script` and `hand`, as in
the documents.

Curves carry Cremona's labels; the declarations follow TauCeti, whose names use the LMFDB labels: TauCeti's
`curve11a2` is Cremona's 11a1 and `curve27a4` is Cremona's 27a3. A construction sheet (`CS1`, `CS-R1`, …) is the
record written when a result stops: the objects, what is missing and what to read (`DICTIONARY.md`).

## Before S41

The earlier work, rows C1–C4 and S1–S40 of the roadmap, has no documents of its own; it is recorded in those rows and
in the proof outlines. The congruence track C1–C4 carries a congruence between Hecke eigenforms from the primes to
every coefficient through the Hecke recursion (C1) and proves Ramanujan's family `c(n) ≡ σ_{k−1}(n)` modulo 691, 3617,
43867, … at level one (C2); C3 and C4 (the form 11.4.a.a) are not done. The Siegel track S1–S19 has `ℍ_n` with the
action of `Sp(2n, ℝ)`, Siegel modular forms, the theta series of an even unimodular lattice in every degree, Fourier
and Fourier–Jacobi expansions, the weight-one Hodge structure of a point `Z`, period polynomials with parabolic
cohomology, and Hecke operators in degree two. Rows S20–S27 treat Laplace operators, the zeros of `E₄` and `E₆` on
the orbits of `ρ` and `i`, the modular Hessian, the field `ℚ(ζ₁₂)` with its Dedekind zeta function, and the
Eisenstein series `E(z, s)` with its continuation and functional equation. Rows S30–S36 treat the orbifold
`SL(2, ℤ)\ℍ` as a Coxeter triangle, the Hodge structure on parabolic cohomology, Haberland's formula, the
Rankin–Selberg method, and at level 11 the curve 11a1, its eigenform and Manin's relation. Row S38 lists the
mathematical counterparts of a programme in physics (numerics only), row S39 the twelve characters of `SL(2, ℤ)`,
and row S40, proposed with its staging not agreed, the passage from Dirichlet `L`-functions to Artin `L`-functions
of Galois representations.

## S41: Flux quanta as poles: the Fermat quartic

Documents: [progress](S41-progress.md)

The question was whether, for the Fermat quartic surface `X`, the order of the pole of `L(H⁴(X × X), s)` at `s = 3`
equals the number of explicit algebraic classes; the lattice of fluxes `√c·ℤ[i]` in `T ⊗ T` is the parallel from
physics. The orders are 109, 212, 404 over `ℚ`, `ℚ(i)`, `ℚ(ζ₈)`, equal to the ranks of the classes `pt × X`,
`X × pt`, the Galois-averaged products of the 48 lines, `Δ_T`, and `Γ_{σ,T}` over `ℚ(i)` (`script`). In `Lean`: the
Epstein zeta function of any lattice with continuation, functional equation, residue and scaling; for `ℤ[i]` it is
`4ζ(s)L(s, χ₋₄)` with residue `π`, and for the flux lattice the residue is `π/c`; Hecke characters on the generators
of a principal ideal domain and the character `ψ` of `η(4z)⁶`; the count of poles of a product of Dirichlet
`L`-functions (order 106 for `NS ⊗ NS`); the Euler factors `T ⊗ T = L(ψ², s)ζ(s − 2)L(χ₋₄, s − 2)`; `Sp(4)` acting
on `Λ²` with signature `(2, 3)` on `ω^⊥`; and the local Rankin–Selberg identity. The Tauberian count of fluxes and
the Rankin–Selberg continuation and residue are not formalised. Lean: `EpsteinZeta/`, `HeckeCharacters/`,
`TatePoles/`, `HodgeStructures/`.

## S42: From Dirichlet to Hecke, Artin and Deligne

Documents: [progress](S42-progress.md), [notes](S42-notes.md), [evidence](S42-evidence.md)

The direction was to pass from Dirichlet `L`-functions to those of Hecke, Artin and Deligne through the Epstein
zeta function of one lattice. In `Lean`: every lattice of the plane is similar to its dual, with
`Λ_L(1 − s) = covol(L)^{2s−1}Λ_L(s)`; the partial zeta function of an ideal class is the Epstein zeta function of
the ideal lattice, and `ζ_K` and the class-group `L(s, χ)` are sums over classes, with functional equation and
residue; theta inversion on `ℤ[i]` with the harmonic polynomial `αⁿ` gives `Λ_n` entire with
`Λ_n(n + 1 − s) = (−i)ⁿΛ_n(s)`; `L(ψ², s)` is continued, `Λ_ψ(3 − s) = Λ_ψ(s)` for the character of `η(4z)⁶`, and
`L(ψ², 3) ≠ 0` by positivity of the theta series on the real axis. Also in `Lean`: the degree-two representation
numbers of `ℤ[i]` by Gaussian divisors; the 21 and 183 characters of the Fermat quartic surface and fourfold (by
`decide`); Hodge classes on TauCeti's `HodgeStructure`; and the count `2 + 400 + 2 = 404` for `X × X` from Künneth
pieces, with Künneth a named hypothesis. By `script`: 42 critical values of Hecke `L`-functions of `ℚ(i)` as
rational multiples of `πᵐ(ϖ/π)^{k−1}`; 13 certified zeros of `Z_{x²+5y²}` off the critical line; `L(H⁴(Y), s)` of
the fourfold as a product of Dirichlet and Hecke `L`-functions with 142 plane classes. Deligne's conjecture for `T`
is checked by `hand` through Pham's polyhedron. Lean: `EpsteinZeta/`, `HeckeCharacters/`, `FermatVarieties/`,
`HodgeStructures/`, `SiegelDiagonal/`.

## S43: The Hodge conjecture: objects and test-beds

Documents: [progress](S43-progress.md), [notes](S43-notes.md)

The batch set the Hodge conjecture against the objects of the library: which Hodge structures and cycles can be
written down, and where each known strategy of proof stops. In `Lean`: on `E_i × E_i` the classes of `E × 0`,
`0 × E`, the diagonal `Δ` and the graph `Γ_i` of multiplication by `i` span the Hodge classes of degree 2 over `ℤ`
(`span_fourCurves_eq_hodgeClasses_hodgeI`; the Lefschetz `(1,1)` theorem on one example, with explicit cycles); the
statement `HodgeConjectureFor` on a Hodge structure, with the algebraic classes as an input, and its instances
`X × X` (404) and `Y` (142) from named geometric inputs; subtori as Plücker vectors; Shioda's criterion on Fermat
characters by `decide`; `T(E_i × E_{Ni}) = diag(2N, 2N)`; and the Weil classes on a surface. By `script`: on `E_i⁴`
the same curves on pairs of factors span the integral Hodge classes of `H₂` and `H₄`; the cycle classes of the 48
lines and 960 planes by periods; the invariants of the Weil family; the Hodge locus of a plane on `Y`. A cycle class
map, Künneth as a functor and `Λ⁴` of the Siegel Hodge structure are not formalised. Lean: `CyclesOnTori/`,
`FermatVarieties/`, `HodgeStructures/`.

## S44: After three: the Schottky form and Weil-type Jacobians

Documents: [progress](S44-progress.md), [notes](S44-notes.md)

The question was what changes after genus 3, where Jacobians stop filling the Siegel space. In `Lean`: the count
`dim ℍ_g = g(g + 1)/2` against `3g − 3`, with defect `(g − 2)(g − 3)/2`, zero exactly at `g = 2, 3`; and the product
principle from `siegelTheta_fromBlocks`: the Schottky form `J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` vanishes at every product of
four elliptic curves, through TauCeti's theorem on lattices of rank 16. By `script`: `J` through theta constants is
zero up to genus 3 and of size `10⁻²` at genus 4; on genus-4 hyperelliptic Jacobians
`J = 5·10⁻¹⁶`, vanishing to second order; on the Weil-type Jacobians `y² = x·h(x²)` of signature `(2, 2)` `J = 0`;
every class built from the curve lies in `ℚθ∨ᵏ`; in genus 5 `J⁽⁵⁾ = 0` on hyperelliptic Jacobians. The equalities in
degrees 2 and 3 are named hypotheses; theta constants with characteristics and period matrices of curves are not
formalised. Lean: `Schottky/`.

## S45: The systole of a torus as a Morse function

Documents: [progress](S45-progress.md)

The question was whether a Hessian exhibits the singular points of a moduli space; the batch treats genus 1, with
the systole of the flat torus as the function. In `Lean`: `sys = 1/Im τ` on the fundamental domain, invariant under
`SL(2, ℤ)`; the maximum `2/√3` exactly on the orbit of `ρ` (Hermite's constant `γ₂`); a saddle at `i`, with 4
shortest vectors there and 6 at `ρ`; no local minimum; `sys → 0` at the cusp as `2π/log(1/|q|)`; the block formula
`J(diag(Z₁, Z₂)) = J(Z₁)·Θ_{D₁₆⁺}(Z₂)` when `J(Z₂) = 0`, in every degree, and `J = 0` on every `A × E_ρ`, since
`E₄(ρ) = 0`. The Epstein zeta function is
the smooth form of the systole: `E*(τ, s) = Σ ℓ_p(τ)^{−s}`, `E*^{−1/s} → sys`, and `DE* = 0` at `i` and `ρ` for every
`s > 1`, forced by the stabilisers. By `script`: `Hess ℓ = ℓ·g`; the Hessian at `ρ` is `½s(s − 1)E*·g`; the node of
the Tate curve found by its Hessian. Genus 2 and above are statements with sources. Lean: `Systole/`,
`Schottky/BlockSplit.lean`.

## S46: The boundary map: Siegel's Φ, and the package

Documents: [progress](S46-progress.md), [package](S46-package.md), [notes](S46-phi-notes.md)

The request was one account of S43–S46 organised around the boundary of the moduli space `A_g`, with Siegel's `Φ`
operator at its centre. In `Lean`: `Φ` in every degree, with `ker Φ` the cusp forms; `ΦΘ = Θ`, the inverse limit of
`Φ` and the theta maps as a cone over it; the degree at which two lattices have different theta series; `J⁽⁴⁾` a
cusp form, given `J⁽³⁾ = 0`; the Fourier duality between restriction to a block-diagonal point and the limit at a
cusp; the minimal class `θ^{g−1}/(g−1)!` on products, from `(Σ x_i)^m = m!·e_m`; the reflection lines of `E*`;
vanishing of forms of odd weight on `H₁ ∪ H₄`; and that `Φ` does not see the matroid of a degeneration. By
`script`: `J` differs from zero from degree 4, with order `2r` in the coupling; the limiting mixed Hodge structures
of the four curves; the Weil classes at the boundary; the Siegel–Weil weights `286/691`, `405/691`. The agreement of
the general `Φ` with the degree-two `siegelPhi` and `J⁽³⁾ = 0` are not in Lean. Lean: `Siegel/`, `Schottky/`,
`CyclesOnTori/`.

## S47: Cycles, the walls of the frontier, and the 691 thread

Documents: [progress](S47-progress.md), [sources](S47-sources.md), [limits](S47-limits.md)

The direction was to build the linear side of a cycle class map for abelian varieties and to record, in the
coordinates of the library, where it stops. In `Lean`: the Hodge classes of a complex torus in every dimension as
the fixed points of the Deligne circle `cos θ + sin θ·J`, closed under cup product; classes of subtori as Plücker
vectors, with images, graphs and Pontryagin products, and `AbCycles ⊆ Hodge`; the divisor algebra `⊆ Hodge`
(Riemann's condition `E(Jx, Jy) = E(x, y)`); `γ^{g−1} = (g−1)!·[Θ]` on `E_i^g`; the Weil classes are Hodge on every
member of their family if and only if the signature is `(p, p)`; a monodromy `1 + N` fixes a subtorus class if and
only if `N` preserves the subtorus; `Δ · Γ_φ = deg(1 − φ)` and the Hodge index theorem on graphs; every even
unimodular lattice of rank 24 gives `τ ≡ σ₁₁ (mod 691)`; and `S₈ = 0` in degrees `2, …, g` implies `J⁽ᵍ⁾ = 0`. By
`script`: the divisor algebra equals the Lefschetz invariants on nine test-beds; the six coefficients of `J` from
`Δ` through Kohnen's lift; `691E₈^{(4)} ≡ −405J`, Ramanujan's congruence carried to degree 4. The seven walls W1–W7
are in the limits file; the status of the Hodge side is an unpublished working note. Lean: `CyclesOnTori/`,
`HodgeStructures/`, `WeilClasses/`, `Schottky/`, `FermatVarieties/`.

## S48: Hodge and Birch–Swinnerton-Dyer in tandem

Documents: plan, [progress](S48-progress.md), [package](S48-package.md), [sources](S48-sources.md)

The batch set the conjecture of Birch and Swinnerton-Dyer beside the Hodge conjecture and built explicit cycles on
both sides, starting from the curve 11a1 with `f = η(z)²η(11z)²` and from `E_i × E_i`. On the side of points, in
`Lean`: four Heegner points on 11a1 (`D = −7, −8, −19, −43`) and their twist points of infinite order; a point of a
torus as an extension class, the cusp class of order exactly 5; `τ(n) ≡ a_n(f) (mod 11)`; `(η(z)/η(11z))¹²` on
`X₀(11)` with divisor `5(0) − 5(∞)`; `#E(ℚ)_tors = 5` and `∏c_p = 5`; and TauCeti's statement
`BirchSwinnertonDyer` for 11a1 from four named inputs (modularity, `Ω = 5·L(f, 1)`, rank 0, `#Ш = 1`; the second is the
leading-coefficient clause, finding F2), none of them proved in S48 (S52 proves rank 0 and replaces the second by
Manin's statement on the period lattice). On the Hodge side, in `Lean`: the class `γ = Σ a_k ∧ b_k` and every `γ^d/d!` are Hodge at every
`Z ∈ ℍ_g`; `θ^c/c!` is a primitive integral vector; `Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`; the Weil classes of `X × X̂` are the
two parts of `(B − dA + √−d·π)ⁿ/n!` and are Hodge at every `Z`; and, for signature `(n, n)`, the shape of Markman's
theorem with the seed and semiregular transport as named inputs. By `script`: Gross–Zagier on the four points to
25 digits; `X₀(23) ⊂ J₀(23)` with `NS = ℤθ ⊕ ℤθ₂`. Five construction sheets CS1–CS5 are open. Lean:
`BirchSwinnertonDyer/`, `MixedHodge/`, `CyclesOnTori/`, `WeilClasses/`, `WeilSeed/`, `EtaQuotients/`,
`HodgeStructures/`.

## S51: Two rank ladders, points and cycles, with the eta quotient

Documents: plan, [progress](S51-progress.md), [package](S51-package.md), [sources](S51-sources.md),
[inputs](S51-inputs.md)

The direction was to carry both sides of S48 to higher rank, with the eta quotient at every prime level. Points, in
`Lean`: `E(ℚ) ≅ ℤ, ℤ², ℤ³` for 37a1, 389a1, 5077a1 by 2-descent through the class groups of cubic fields, with
`#Sel₂ = 2, 4, 8` and `Ш[2] = 0` on the short models; for 37a1, odd analytic order and rank at most the order,
under the named input `Modularity37`; and the centre clause of the generalised conjecture as a statement
(`CentreClause`). Cycles, in `Lean`: the Hodge classes of `E × E′` are `ℤ² ⊕ Hom(E, E′)`, spanned over `ℤ` by fibres
and graphs, with Picard numbers `ρ = 2, 3, 4`; products of divisors span the Hodge classes of codimension 2 on `E²`
and `E³`; the seed `X × X̂` is the member `seedP Z` of the Weil family of S47. Eta, in `Lean`:
`logDeriv (η(z)/η(Nz)) = (πi/12)(E₂(z) − N·E₂(Nz))` for every `N`, and `(η(τ)/η(Nτ))^{r_N}` invariant under `Γ₀(N)`
with divisor `n_p((0) − (∞))` at a prime. By `script`: the two sides of the formula of Birch and Swinnerton-Dyer
agree to `10⁻³⁵` at ranks 0 to 3; codimension 2 on `Eⁿ` for `n ≤ 6`; the Eisenstein part of the modular symbols at
11, 23, 37, 389 and the exact values of `L(E, 1)/Ω`. Rank 0 for 11a1 and rank two were left as construction sheets.
Lean: `Descent/`, `HodgeOnPowers/`, `BirchSwinnertonDyer/`, `WeilSeed/`, `EtaQuotients/`, `CyclesOnTori/`.

## S52: Our own constructions in Lean

Documents: [progress](S52-progress.md), [package](S52-package.md)

The direction was to take the constructions of S51 one at a time and prove each in Lean until done or stopped, with
a construction sheet at each stop; scripts serve as calibration only. Points, in `Lean`: rank 0 and five rational
points for 11a3 by a descent on the parity of valuations; a 5-isogeny to 11a1, hence rank 0 for 11a1 and its
statement of Birch and Swinnerton-Dyer from three named inputs; rank 0 and three points for `y² + y = x³`, and
from that descent Fermat's theorem for exponent 3; `∫₀^{i∞} f = 0` for a cusp form on `Γ₀(37)` or `Γ₀(389)` with
`T₂ f = −2f`, by certificates on Manin symbols; a cusp form of level 37 built from four quaternary lattices, with
`T₂ = −2` and `L(f, 1) = 0`. Cycles, in `Lean`: on `E_i⁴` the rational classes of type `(1, 1)` and `(2, 2)` have
dimensions 16 and 36, and on `E⁴` without complex multiplication the `sl₂`-invariants have dimensions 10 and 20,
the classes of degree 4 being spanned by products in both cases; at the seed `X × X̂` of a fourfold the invariants
of `sp₄` are spanned by `A`, `B`, `π` and their products; a connected family of Weil type polarised by one form.
These are stated on Mathlib's exterior powers and TauCeti's `lieMap`, `wedge` and `typeSubmodule`. Also in `Lean`:
the distribution relation of Siegel functions on the `N × N` grid; `τ(n) ≡ c_n(η(z)ᵃη(pz)ᵃ) (mod p)` for the six
primes with `p + 1 ∣ 24`, these products being Hecke eigenforms; a Siegel cusp form of degree 2 vanishes on the
diagonal below weight 12. Open, with sheets: CS-L37, CS-Lef, CS-Integral. Lean: `ParityDescent/`,
`ExteriorBridge/`, `LevelThirtySeven/`, `ManinSymbols/`, `EtaQuotients/`, `WeilSeed/`, `BirchSwinnertonDyer/`,
`HodgeOnPowers/`, `SiegelDiagonal/`.

## S54: One ladder, from eta to the curves at the CM levels

Documents: plan, [progress](S54-progress.md)

The direction was Dedekind's work (eta, zeta, ideal classes, Dedekind sums) read on the tori `ℂ/Λ`, and at the CM
levels 27 and 32 the triangle of a curve, an eta quotient and a Hecke character, closed with no modularity input.
In `Lean`: `a_p(y² = x³ − x) = c_p(η(4z)²η(8z)²)` and `a_p(y² + y = x³) = c_p(η(3z)²η(9z)²)` at every prime
(`modularity_curve32`, `modularity_curve27`). The curve side is by quartic and cubic Jacobi sums (Gauss's forms);
the eta side is Jacobi's triple product in a finite, formal form, with identities between series proved as
bijections of lattice points. On `H²(E × E)`: `2p + a_p² = 3p + χ₋₄(p)·p + c_p(η(4z)⁶)` at `i`, and the same at `ρ`
with `χ₋₃` and `η(3z)²η(9z)²·Θ_hex(3z)`; the term `3p + χ(p)·p` is that of the four curves of S43. Also in `Lean`:
Kronecker's limit formula at `s = 1`, by rows of the lattice against their integrals, with its values at `i` and
`ρ` (`L(1, χ₋₄) = π/4`, `3√3·L(1, χ₋₃) = π`, and `|η|` there against `L′(1, χ)`); Rademacher's `Φ` as an integer
with its composition law modulo 12; the counts `6Σχ₋₃(d)` and `4Σχ₋₄(d)` of lattice points. Strands T (the three
tori of discriminant `−23`) and K2, and the package, are not started. Lean: `CMCurves/`, `KroneckerLimit/`,
`LatticeCounts/`, `EtaQuotients/`.

## S55: Hecke on the boundary

Documents: plan, [progress](S55-progress.md)

The question was how the Hecke recursion of the eigenform of level 11 sits with the cusps (the boundary) and the
zeros in the half-plane (the bulk). In `Lean`: `a_p(11a1) ≡ a_p(η(z)²η(11z)²) (mod 5)` for every prime `p ≠ 11`
with no modularity input, each side being `1 + p`; `X² − a_pX + p ≡ (X − 1)(X − p) (mod 5)`; the same modulo 4 at
level 32 and modulo 3 at level 27; `c_p(η(4z)⁶) ≡ 2p (mod 16)` at `p ≡ 1 (mod 4)`; the recursion
`σ*(p^{r+2}) = (1 + p)σ*(p^{r+1}) − p·σ*(p^r)` beside that of the eigenform; and
`u′/u = πi·(E₂(z) − 11·E₂(11z))` for `u = (η(z)/η(11z))¹²`. At level one, in `Lean`: `691·E₁₂ = 441·E₄³ + 250·E₆²`
and the table of `E₈` to `E₂₄` in `E₄`, `E₆`, by three `q`-coefficients and the Sturm bound; Garvan's identity; the
`j`-values of the zeros of `E_k`; the reductions of the zeros of `E_{p−1}` at `p = 13, 17, 19, 23`, which are
supersingular `j`-invariants (by `decide`);
and, from TauCeti's valence formula, zeros in the bulk plus order at the cusp equal to 1 on the line
`E₄³ − λE₆²`. Nothing is conditional on a named input. Open: the comparison of the modulus 16 with the gluing
index of S48, and Hecke operators on cusp divisors. Lean: `HeckeBoundary/`, `EisensteinLine/`.

## S56: The lattice-point path

Documents: plan, [progress](S56-progress.md), [pictures](S56-pictures.md)

The log of this batch is still being added to; this is its state now. The question was what more the method of S54
gives: for each `k` the series `F_k = Σ αᵏ q^{N(α)}` over the lattice points of a CM curve, called the `k`-th rung.
In `Lean`, at `ρ`: `[q^p]F_k = 2(πᵏ + π̄ᵏ)` at primes `p ≡ 1 (mod 3)`, for
every `k` (`rung_frobenius`), the expansion of `a_pᵏ` in the rungs
(`pow_eq_rungs`), `F₃ = η(3z)⁸` (`rung_three`, from the Wronskian identity `φψ + 4(φ·θψ − θφ·ψ) = 2P⁶`),
`F₄ = η(3z)²η(9z)²·Θ_hex(3z)³` (`rung_four`), and the cubic system `a³ = b³ + c³`, `E₄ = a(9a³ − 8b³)` of the
Borweins, Garvan and Ramanujan. At `i`: `F₁ = η(4z)²η(8z)²` and `F₂ = η(4z)⁶` at every `N`, `F₃` as the curve times
an Eisenstein series of level 2, `F₄ = η(4z)¹⁴/η(8z)⁴`, and Jacobi's four- and eight-square theorems as formal
identities; Ramanujan's identity `6θS = S − 12S² + 5S₃` is read off Mathlib's analytic theorem. The sixth entry
adds: cusp forms whose `q`-expansions are the rungs, with their `L`-functions entire and a functional equation
through the Fricke involution; the Euler product of every rung at `i` from the lattice; the traces
`[tᵏ](1 + At + Nt²)ⁿ` against the Hodge ranks 16 and 36 of S52; `E₄` in terms of the theta series of `A₂` on the
half-plane; vanishing of `E_{p−1}` at the CM points beside `a_p = 0` at inert primes; the modularity of 27a3 with no
input; `L(f, 1) = Ω/9` (`centralValue27`); and the statement of Birch and Swinnerton-Dyer for 27a3 given `#Ш = 1`
alone (`birchSwinnertonDyer_27a3_of_sha`). By `script`: the closed forms of rungs 5 and 6 at `ρ` and of
rungs 5 to 8 at `i`. Stages 4(b), 4(f), 4(g), 5 and 7 are open. Lean: `LatticeLadder/`, `EisensteinLine/`,
`BirchSwinnertonDyerCM/`.
