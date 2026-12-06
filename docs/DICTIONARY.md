# Dictionary: old names and modern names, on our examples

Written 25 Nov 2026, S42 stage 10. Each entry gives the modern name, the older or informal name we
used (in brackets, quoted when it is our own phrase), a definition in one or two lines, and our example. Tags as in
`docs/batches/S42-progress.md`: `[Lean]` proved in Lean, `[script]` asserted by a script that has been run
(scripts in `scripts/numerics/`, listed in `docs/NUMERICS.md`), `[source]` read in a source listed in
the progress file, `[memory]` not yet checked against a source. The numbers in the examples that are
not covered by an earlier stage are asserted by `dictionary_examples.py`.

Throughout: `X` is the Fermat quartic surface `x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴ = 0`, `Y` the Fermat quartic
fourfold, `K = ℚ(i)`, `ψ` the Hecke character of `η(4z)⁶`, `ϖ = Γ(1/4)²/(2√(2π))` the lemniscate
constant.

## 1. Characters and L-functions

**Hecke character of `ℚ` of finite order** (old: "Dirichlet character mod `n`"). A homomorphism
`(ℤ/n)ˣ → ℂˣ`; equivalently a one-dimensional representation of `Gal(ℚ(ζₙ)/ℚ)`, or an automorphic
representation of `GL₁`. *Example:* `χ₋₄`, `χ₈`, `χ₋₈` are the factors of `L(H⁴(Y), s)` beyond `ζ`
`[script: fermat_fourfold.py]`.

**Artin factorisation** (old: "convolution of characters gives the field"). For an abelian field
`K/ℚ`, `ζ_K(s) = ∏_χ L(s, χ)` over the characters of `Gal(K/ℚ)`: the regular representation is the sum
of its characters. *Example:* `ζ_{ℚ(i)} = ζ·L(χ₋₄)`, i.e. the number of ideals of norm `n` is
`(1 ∗ χ₋₄)(n) = r₂(n)/4` for `n ≤ 400` `[script: dictionary_examples.py, D]`; `ζ_{ℚ(√−5)} = ζ·L(χ₋₂₀)`
`[script: epstein_class_group.py]`.

**Partial zeta function of an ideal class** (old: "Epstein zeta function of a form class").
`ζ_A(s) = ∑_{𝔞 ∈ A} N𝔞^{−s}` over the integral ideals in the class `A`; it equals `N(J)^s/w` times the
Epstein zeta function of the ideal lattice `J` of `A⁻¹`. *Example:* `x² + 5y²` is the principal class of
`ℚ(√−5)` `[Lean: EpsteinZeta/ClassZeta.lean]`.

**Class-group character; genus character** (old: "the sign that turns the sum into a difference"). A
character `χ` of the class group `Cl(K)`, with `L(s, χ) = ∑_A χ(A)ζ_A(s)`; a genus character is one of
order 2, and its `L`-function is a product of two Dirichlet `L`-functions. *Example:* for `D = −20`,
`r_{x²+5y²} − r_{2x²+2xy+3y²} = 2(χ₋₄ ∗ χ₅)`, so `L(s, χ_genus) = L(s, χ₋₄)L(s, χ₅)`
`[script: s42_evidence.py, epstein_class_group.py]`.

**Algebraic Hecke character (Grössencharakter)** (old: "`ψ(a + bi) = ±(a + bi)²`"). A character `ψ` of
the ideals of `K` prime to a modulus `𝔣` with `ψ((α)) = α^{m}ᾱ^{n}` whenever `α ≡ 1 mod 𝔣`. *Example:* for
`ψ`, `ψ((α)) = α²` for `α ≡ 1 mod 2`; at `p = 5` with the primary prime `π = −1 + 2i`, `ψ(π) = −3 − 4i`
`[script: dictionary_examples.py, B]`.

**Infinity type** (old: "the exponent in `α²`"). The pair `(m, n)` in `ψ((α)) = α^{m}ᾱ^{n}`. It fixes the
Hodge type `(m, n) + (n, m)` and the weight `m + n` of the attached motive. *Example:* `ψ` has infinity
type `(2, 0)`; `T` has Hodge type `(2, 0) + (0, 2)` and `|ψ(π)| = p` `[script: dictionary_examples.py, B]`.

**Conductor; level** (old: "the modulus" and "the level"). The conductor of a Hecke character is the
smallest `𝔣` that works in the definition above; the attached modular form has level `|d_K|·N𝔣`.
*Example:* `ψ` is defined modulo `(2)` (the units `≡ 1 mod 2` are `±1`, and `(−α)² = α²`) but not modulo
`(1 + i)` (`(iα)² = −α²`); level `4·4 = 16` `[script: dictionary_examples.py, C]`, which is the level of the
Fricke sign `+1` `[script: s42_evidence.py]`. The formula `level = |d_K|·N𝔣` is `[memory]`.

**Automorphic induction from `GL₁(K)` to `GL₂(ℚ)`; theta series of a Hecke character** (old: "CM
modular form"). For `ψ` of infinity type `(m, 0)`, `θ_ψ = ∑_𝔞 ψ(𝔞)q^{N𝔞}` is a newform of weight `m + 1`
`[memory]`. *Example:*
`η(4z)⁶ = ½∑_{α ≡ 1 mod 2} α² q^{Nα}`, coefficients `1, −6, 9, 10` at `n = 1, 5, 9, 13`, checked to
`n = 400` `[script: dictionary_examples.py, A]`.

**Frobenius; trace of Frobenius** (old: "the coefficient `a_p`"). For a prime `p` of good reduction, the
geometric Frobenius `Frob_p` acts on `H^i_ét(X_ℚ̄, ℚ_ℓ)`; the Lefschetz trace formula gives
`#X(𝔽_p) = ∑(−1)^i tr(Frob_p | H^i)`. *Example:* on `T` at `p = 5` the eigenvalues are `ψ(π), ψ(π̄) = −3 ∓ 4i`,
trace `−6 = a_5`, determinant `25 = p²` `[script: dictionary_examples.py, B]`; `#X(𝔽_p)` from 21 Jacobi
sums `[script: fermat_jacobi.py]`.

**Weight** (old: "the size of the eigenvalues" and "`p + q`"). `H^i` of a smooth projective variety is
pure of weight `i`: every Frobenius eigenvalue has absolute value `p^{i/2}` (Deligne 1974 `[memory]`),
and the Hodge types satisfy `p + q = i`. *Example:* `|a_p| ≤ 2p` for all `p < 1000`, as weight 2 requires
of two eigenvalues `[script: dictionary_examples.py, B]`.

**Hasse–Weil L-function; L-function of a motive** (old: "the L-function of `X`"). `L(H^i(X), s) =
∏_p det(1 − Frob_p p^{−s} | H^i)^{−1}` (good primes). *Example:* `L(H⁴(Y), s) = ζ(s−2)^{46}L(s−2,χ₋₄)^{46}
L(s−2,χ₈)^{25}L(s−2,χ₋₈)^{25}L(η(4z)⁶, s−1)^{15}L(η(4z)⁶⊗χ₈, s−1)⁶` as Euler factors at all odd `p < 1000`
`[script: fermat_fourfold.py]`.

**Gamma factor** (old: "the `Γ` in front"). The Euler factor at the infinite place: each pair
`H^{p,q} ⊕ H^{q,p}` with `p < q` contributes `Γ_ℂ(s − p) = 2(2π)^{−(s−p)}Γ(s − p)` (Deligne 1979, Table 5.3
`[source]`). *Example:* `T` contributes `Γ_ℂ(s)`; the critical integers of `L(T, s)` are `1, 2` (S42 stage 4).

**Hecke character from a Jacobi sum** (old: "the Jacobi sum of `(1,1,1,1)`"). Weil (1952): the Jacobi
sums of a Fermat variety, as functions of the prime, are algebraic Hecke characters. *Example:*
`j(1,1,1,1) = J(χ, χ)² = π² = ψ(π)` for `p ≡ 1 mod 4` `[script: fermat_jacobi.py]`.

## 2. Lattices and theta series

**Genus (three meanings)** (added 25 Nov 2026, night). (1) *Of a curve or surface*: the number of holes. The
sphere has genus 0, a torus such as `E_i = ℂ/ℤ[i]` genus 1, and a plane curve of degree `d` genus `(d − 1)(d − 2)/2`
(the Fermat quartic curve `x⁴ + y⁴ = z⁴` has genus 3). (2) *Of a Siegel modular form or theta series*: the same
as **degree**, the size `g` of the matrix `Z ∈ ℍ_g`. Our docs and Lean say "degree"; "genus" is the reason for
the name: a curve with `g` holes has `g` holomorphic 1-forms and `2g` loops, and integrating one against the
other gives a `g × g` period matrix `Z`. A block-diagonal `Z` is a product, e.g. `Z = i·1₂` is `E_i × E_i`, two
one-holed tori `[Lean: Siegel/Theta.lean, siegelTheta_fromBlocks]`. Up to `g = 3` a general point of `ℍ_g` comes
from a curve (`3g − 3 = g(g + 1)/2` for `g = 2, 3`); at `g = 4` the Jacobians form a hypersurface, cut out by the
Schottky form `Θ⁽⁴⁾_{E₈⊕E₈} − Θ⁽⁴⁾_{D₁₆⁺}` `[source, S: S42 stage 5(c)]`. (3) *Of a lattice or quadratic form*
(Gauss): the lattices that look alike modulo every prime power. `E₈ ⊕ E₈` and `D₁₆⁺` share a genus, and `ℤ³` is
alone in its genus. Siegel–Weil averages theta series over a genus (S43 stage 8). This meaning has nothing to
do with holes.

**Néron–Severi group; Picard number** (old: "the lattice of the lines"). `NS(X)` is the group of divisors
modulo algebraic equivalence, a lattice under the intersection form; `ρ = rank NS`. *Example:* the 48 lines
span `NS(X)`, rank 20, discriminant `−64`, discriminant group `(ℤ/8)²` `[script: fermat_glue.py]`.

**Transcendental lattice** (old: "what is left of `H²`"). `T = NS^⊥` in `H²(X, ℤ)`. *Example:*
`T = diag(8, 8)` `[script: fermat_glue.py]`, with Hodge structure `hodgeT` `[Lean: HodgeStructures/IsotropicLine.lean]`.

**Primitive overlattice; gluing along discriminant forms** (old: "gluing `NS` and `T`"). An even
unimodular lattice containing `L ⊕ M` with both primitive exists if and only if the discriminant forms of
`L` and `M` are anti-isometric (Nikulin 1979 `[memory]`; TauCeti `main`, `Overlattice/Embedding.lean`).
*Example:* `NS ⊕ T` glues to the K3 lattice, of index 64 `[script: fermat_glue.py]`.

**Theta series with a harmonic polynomial** (old: "theta with `(x + iy)ⁿ`"). `θ_P(z) = ∑_v P(v)q^{Q(v)}`
for `P` harmonic of degree `n`: modular of weight `rank/2 + n`. *Example:* `θ_n(t) = (−i)ⁿt^{−(n+1)}θ_n(1/t)`
on `ℤ[i]` `[Lean: HeckeCharacters/GaussTheta.lean]`.

**Theta correspondence for the dual pair `(O(n), Sp(2g))`; Rallis tower** (old: "the Siegel theta series
of a lattice in all degrees"). The Siegel theta series of degree `g` counts `g`-tuples of lattice vectors
with given Gram matrix; as `g` grows these are the theta lifts of a tower (Rallis 1984, Kudla 1986
`[source]`). *Example:* in degree two, `r(a b; b c)` for `ℤ[i]` is a count of Gaussian divisors
`[Lean: SiegelDiagonal/GaussianTheta.lean]`.

## 3. Hodge theory and motives

**Hodge structure** (old: "the decomposition of `H²` into `(2,0)`, `(1,1)`, `(0,2)`"). A lattice `V` of weight
`n` with `V_ℂ = ⊕_{p+q=n} H^{p,q}`, `H^{q,p} = conj H^{p,q}`; equivalently a filtration `F^p` opposed to its
conjugate. *Example:* TauCeti's `HodgeStructure`; `hodgeT`, `hodgeTT`, `kunnethModel`
`[Lean: HodgeStructures/IsotropicLine.lean, FermatVarieties/KunnethCount.lean]`.

**Hodge class** (old: "a rational class orthogonal to `Ω`"). A lattice vector in `H^{k,k}` of a structure
of weight `2k`. *Example:* the Künneth model of `H⁴(X × X)` has Hodge classes of rank `2 + 400 + 0 + 2 = 404`
`[Lean: FermatVarieties/KunnethCount.lean]`, and `h^{2,2}(X × X) = 404` `[script: kunneth_count.py]`.

**Tate twist** (old: "the shift by `p`"). `ℚ(1)` is the Hodge structure of rank 1, type `(−1,−1)`, weight
`−2`; `M(n) = M ⊗ ℚ(1)^{⊗n}`; geometric Frobenius acts on `ℚ_ℓ(−1) = H²(ℙ¹)` by `p`, and
`L(M(n), s) = L(M, s + n)`. *Example:* `#ℙᵐ(𝔽_p) = 1 + p + ⋯ + pᵐ` `[script: dictionary_examples.py, E]`;
`H⁰ ⊗ H⁴ ≅ ℚ(−2)`, the pure `(2,2)` piece `[Lean: FermatVarieties/KunnethCount.lean]`; `L(T, m) = L(T(m), 0)` (stage 4).

**Correspondence** (old: "a cycle on `X × X` acting on cohomology"). An algebraic cycle `Γ` on `X × Y`,
acting by `Γ_*(x) = pr_{2*}(pr_1^* x ∪ [Γ])`; composition by intersecting on `X × Y × Z`. *Example:* the graph
of `σ : x₀ ↦ ix₀` acts on `T` as the complex multiplication `ι`, `ι(ω) = −iω` `[Lean: HodgeStructures/IsotropicLine.lean,
iotaT_omega; script: fermat_glue.py]`; the diagonal acts as the identity.

**Chow–Künneth projector** (old: "the `T`-part of the diagonal"). Idempotent correspondences `π_i` with
`Δ = ∑π_i` acting as the projections onto the pieces of cohomology; for a surface the middle one splits
as `π_NS + π_T` (Kahn–Murre–Pedrini 2008 `[memory]`). *Example:* `Δ_T`, built in S41 stage 5; its class in `T ⊗ T` is
`id_T`, and the `T`-part of the graph of `σ` is the second Hodge class `ι` `[script: fermat_quartic_table.py]`.

**Pure motive** (old: "the piece of `X` that `T` comes from"). A triple `(X, p, n)`: a smooth projective
variety, an idempotent correspondence, a twist; morphisms are correspondences (Grothendieck `[memory]`).
*Example:* the transcendental motive `t(X) = (X, Δ_T, 0)`; `h(X) = 𝟙 ⊕ 𝕃^{⊕20} ⊕ t(X) ⊕ 𝕃²` with `𝕃 = ℚ(−1)`
`[memory]`.

**Realisation** (old: "the same object seen as a lattice, a form, a Galois representation"). A functor
from motives to linear data: Betti (a `ℚ`-space with the involution `F_∞`), de Rham (a `ℚ`-space with the
Hodge filtration), `ℓ`-adic (a Galois representation), Hodge (a Hodge structure), with comparison
isomorphisms. *Example:* `t(X)` realises as `T` of rank 2 (Betti), `F² = ℂω` (de Rham), the trace `a_p` of
`η(4z)⁶` (`ℓ`-adic), type `(2,0) + (0,2)` (Hodge).

**Mumford–Tate group; Hodge group** (old: "the symmetry that decides which classes are Hodge"). The
smallest `ℚ`-algebraic subgroup of `GL(V)` whose real points contain the image of the Deligne torus
`𝕊 = Res_{ℂ/ℝ}𝔾_m`. The Hodge group is its part in `SL(V)`; the Hodge classes in the tensor spaces
`V^{⊗m} ⊗ (V^∨)^{⊗n}` are exactly the invariants of the Hodge group `[memory]`. *Example:* for `T` with complex multiplication by `ℚ(i)` the Hodge group is the norm-one
torus `SO(T_ℚ) ≅ U(1)_{ℚ(i)}` (Zarhin 1983 `[memory]`), acting on `ω, ω̄` by `z, z⁻¹`; its invariants on
`H⁴(X × X)` number `2 + 400 + 0 + 2 = 404` `[script: dictionary_examples.py, F]`, the count of
`kunnethModel` `[Lean]`.

## 4. Periods and special values

**Period** (old: "the transcendental number in the value"). An integral of an algebraic differential form
over a rational cycle; Deligne's `c^±(M)` is the determinant of the comparison between Betti and de Rham
realisations (Deligne 1979, Def. 1.3 `[source]`). *Example:* Pham's cycle on `X` has period `−ζ₈ϖ²`
`[script: pham_polyhedron.py]`; `ϖ` is a period of the lemniscatic curve, with CM by `ℤ[i]`
(TauCeti's `lemniscateConstant` `[Lean, TauCeti]`).

**Deligne's conjecture** (old: "critical value `= πᵃ ×` period"). For `M` critical at `0`,
`L(M, 0) ∈ c^+(M)·ℚˣ` (Deligne 1979, Conj. 1.8 `[source]`); a theorem for Hecke characters of CM fields
(Blasius 1986 `[memory]`). *Example:* `L(η(4z)⁶, 2) = ϖ²/8`, `L(η(4z)⁶, 1) = ϖ²/(4π)` to 45 digits
`[script: s42_evidence.py]`.

**Tate's conjecture with poles** (old: "pole order = number of cycles"). Over a number field `F`,
`−ord_{s=k+1} L(H^{2k}(X), s)` equals the rank of the algebraic cycles of codimension `k` defined over `F`
`[memory]`. *Example:* `H⁴(X × X)`: 109 / 212 / 404 over `ℚ / ℚ(i) / ℚ(ζ₈)` `[script:
fermat_quartic_table.py]`; `H⁴(Y)`: 46 / 92 / 142 `[script: fermat_fourfold.py]`.

**Join of finite sets; vanishing cycles** (old: "Pham's polyhedron"). The affine Fermat surface
retracts onto the join `μ₄ ∗ μ₄ ∗ μ₄` (Pham 1965 `[source]`). *Example:* 12, 48, 64 cells, `H₂ = ℤ²⁷`,
`27 = 21 + 6` characters `[script: pham_polyhedron.py]`.

## 5. Cycles and the Hodge conjecture (S43 stage 10, 25 Nov 2026)

Tags as in `docs/batches/S43-progress.md`: `[source, P]` the paper's own text or abstract was read, `[source, S]` a
later source states it, `[hand]` computed by hand in the progress file. Throughout, `E_i = ℂ/ℤ[i]`.

**Cycle class map** (old: "the class of a curve in `H²`"; for subtori, "the Plücker vector"). The map
`cl: CH^k(X) → H^{2k}(X, ℤ)` sending a codimension-`k` subvariety to the Poincaré dual of its fundamental
class; its image consists of Hodge classes. *Example:* a complex subtorus `span(u, Ju)` of `E_i × E_i` has class
`u ∧ Ju`, a Hodge class `[Lean: CyclesOnTori/Subtori.lean, pluckerZ_Jz_mem]`.
`HodgeConjectureFor` takes the algebraic classes as an input `[Lean: HodgeStructures/HodgeConjectureFor.lean]`.

**Algebraic class** (old: "a class that comes from a curve, a plane, a graph"). A rational combination of
cycle classes. The Hodge conjecture says that in `H^{2k}(X, ℚ)` the algebraic classes are exactly the Hodge
classes. *Example:* the 960 planes on `Y` span 142 dimensions, the number of Hodge classes `[script:
s42_evidence.py, linear_cycle_periods.py]`; on `E_i × E_i` four curves span the Hodge lattice over `ℤ`
`[Lean: span_fourCurves_eq_hodgeClasses_hodgeI]`.

**Hodge locus** (old: "where the class stays Hodge"). In a family `X_t`, the set of `t` at which the flat
continuation of a class `λ` stays of type `(k,k)`; it is algebraic (Cattani–Deligne–Kaplan `[source, S]`). At a
hypersurface its tangent space is `{G ∈ R_d : c_λ(GQ) = 0 for all Q}` in the Jacobian ring. *Example:* a plane
`P` on `Y` imposes 21 conditions of rank 6, and `T_P` equals the 84-dimensional tangent space of fourfolds
containing a plane `[script: hodge_locus_plane.py]`.

**Noether–Lefschetz locus** (old: "the quartics with an extra curve"). The Hodge locus for `H²` of surfaces:
where the Picard number jumps. On the moduli of quartic surfaces the components are divisors labelled by
`(h·β, β²)`. *Example:* the quartics containing a line form a divisor (codimension 1 at `X`) `[script:
hodge_locus_plane.py, A]`, and `X` lies on 48 of its branches, on 656 branches of the conic divisor
`[script: special_cycles_theta.py]`.

**Absolute Hodge class** (old: "Hodge for every Galois conjugate"). A class that stays Hodge on every conjugate
variety `X^σ`, `σ ∈ Aut(ℂ)` (Deligne). Every Hodge class on an abelian variety is absolutely Hodge (Deligne 1982
`[source, S]`). *Example:* Shioda's criterion `|tα| = dℓ/2` for every unit `t` asks a Fermat character to be Hodge
for every Galois conjugate `ζ_d ↦ ζ_d^t` `[script: fermat_hodge_characters.py]`.

**Motivated cycle** (old: "a cycle with the inverse Lefschetz operator allowed"). André (1996): classes of the
form `pr_*(α ∪ ∗β)` with `α, β` algebraic on `X × Y` and `∗` the Lefschetz involution of `Y`. They sit between
algebraic and absolutely Hodge, and every Hodge class on an abelian variety is motivated `[source, P, record]`.
*Example:* the Weil classes of stage 6 are motivated by André's theorem, before any cycle is known.

**Weil class** (old: "the extra classes on a fourfold with `ℚ(i)`"). For `ℚ(i)` acting on an abelian fourfold
with signature `(2, 2)`, the real and imaginary parts of the `ℚ(i)`-determinant `Λ⁴W₊` of the `i`-eigenspace. They
are Hodge, and on a very general member no product of divisors reaches them (Weil `[source, S]`). *Example:*
`SU(H)` fixes 1, 3, 1 classes in `Λ², Λ⁴, Λ⁶`, and products of divisors give one of the three in `Λ⁴` `[script:
weil_classes.py]`. On a surface the same construction gives `e₁₂ + e₃₄ = [E × 0] + [0 × E] − [Γ_i]` `[Lean:
CyclesOnTori/WeilClassesOnSurface.lean]`.

**Kuga–Satake construction** (old: "the abelian variety behind a K3"). To a Hodge structure of K3 type `T`, the
even Clifford algebra `C⁺(T)` gets a weight-one Hodge structure, hence an abelian variety `KS(T)` with
`T ⊂ H¹(KS) ⊗ H¹(KS)` `[source, S]`. *Example* `[hand]`: for `T(X) = diag(8, 8)`, `C⁺(T) = ℚ ⊕ ℚ·t₁t₂` with
`(t₁t₂)² = −64`, so `C⁺(T) ≅ ℚ(i)`. The Kuga–Satake variety of `T(X)` is, up to isogeny, built from `E_i`, as in
the Shioda–Inose picture of stage 5.

**Shioda–Inose structure** (old: "the K3 that is secretly a product of elliptic curves"). A K3 surface with an
involution whose quotient resolves to a Kummer surface `Km(A)`, with `T(X) ≅ T(A)` (Morrison `[source, S]`).
*Example:* `X` with `A = E_i × E_{4i}`: `T(E_i × E_{Ni}) = diag(2N, 2N)` `[Lean: CyclesOnTori/NeronSeveriProduct.lean, wedgeZ_tN]`,
`diag(8, 8)` at `N = 4`; and `X = Km(E_i × E_{2i})` (Schütt, Ex. 7 `[source, P]`).

**Special cycle** (old: "the curves a theta series counts"). On an orthogonal or unitary Shimura variety, the
sub-Shimura variety where given lattice vectors become Hodge classes; in codimension `r` they are labelled by
Gram matrices `T`, and their generating series is modular (Kudla–Millson `[memory]`). *Example:* the CM points of
discriminant `−64` are `4i, 2i, i, −1/2 + i`, of total weight `H(64) = 7/2`, and `r₃(n) = 12(H(4n) − 2H(n))` for
`n ≤ 1000` `[script: special_cycles_theta.py]`.

**Lefschetz standard conjecture** (old: "the inverse of hard Lefschetz is algebraic"). Grothendieck: the
inverse of the hard Lefschetz isomorphism `L^{n−k}: H^k → H^{2n−k}` is induced by an algebraic correspondence.
The Hodge conjecture implies it in characteristic 0 (that inverse is a Hodge class on `X × X`) `[source, S]`.
*Example* `[hand]`: on `X`, `L: H⁰ → H⁴` sends `1` to `h² = 4[pt]`, and its inverse is the correspondence
`(1/4)[pt × X]`.

**Integral Hodge conjecture** (old: "the four curves span over `ℤ`"). Every integral class whose image is of type
`(k,k)` is an integral combination of cycle classes. It is false in general (Atiyah–Hirzebruch, Kollár, very
general abelian varieties `[source, S]`) and true in degree 2 (Lefschetz). *Example:*
`IntegralHodgeConjectureFor hodgeI 1` `[Lean: CyclesOnTori/Subtori.lean]`; on `E_i⁴` the four curves on pairs of factors span
all integral Hodge classes of `H₂` and `H₄` (elementary divisors all 1) `[script: shioda_inose.py]`.

## 6. Curves, Jacobians and the Schottky problem (S44 stage 9, 25 Nov 2026)

Tags as in `docs/batches/S44-progress.md`.

**Jacobian** (old: "the torus of the periods"). For a curve `C` of genus `g`, `J(C) = ℂ^g/(ℤ^g + Zℤ^g)` with `Z` its period
matrix: a principally polarised abelian variety of dimension `g`, and `H₁(J(C)) = H₁(C)`. *Example:* the hyperelliptic
curve `y² = x·h(x²)` of S44 stage 5 has a Jacobian carrying `ℚ(i)` with signature `(2, 2)` and `det H = 1`
`[script: weil_jacobian.py]`.

**Period matrix** (Riemann; old: "the periods of the abelian integrals"). Choose loops `a₁, …, a_g, b₁, …, b_g` with
`a_k·b_l = δ_{kl}` and holomorphic forms with `∫_{a_k}ω_j = δ_{jk}`; then `Z_{jk} = ∫_{b_k}ω_j` is symmetric with `Im Z > 0`
(Riemann's bilinear relations), a point of `ℍ_g`. *Example:* for a genus-4 hyperelliptic curve the intersection signs
are fixed by the first relation (only 2 of 128 sign patterns pass) and `Z = Zᵀ` to `10⁻¹²` `[script:
genus4_jacobian.py]`; `dim ℍ_g = g(g + 1)/2` `[Lean: Schottky/DimensionCount.lean]`.

**Torelli theorem** (old: "the curve is its periods"). A curve is determined by its Jacobian with its polarisation
`[memory]`; the Torelli map `M_g → A_g` is injective on points, and an immersion away from the hyperelliptic curves
(Oort–Steenbrink `[memory]`). *Example:* the Torelli criterion for automorphisms of order 4 (Howe, citing Milne)
`[source, P]`, used in S44 stage 5; the second-order vanishing of the Schottky form at hyperelliptic Jacobians
`[script: genus4_jacobian.py]` is consistent with the failure of immersion there (source open).

**Schottky problem** (old: "which periods come from curves?"). Describe the image of the Torelli map. Up to genus 3
Jacobians fill `A_g`: the defect `(g − 2)(g − 3)/2` is `0` `[Lean: schottkyDefect_eq_zero_iff]`. In genus 4 they form a
hypersurface, cut out by the Schottky form (Igusa `[source, S]`). In general the problem was solved by Shiota (KP
equation) and Krichever (trisecants) `[memory]`.

**Schottky form** (old: "Schottky's invariant"). `J = Θ⁽⁴⁾_{E₈⊕E₈} − Θ⁽⁴⁾_{D₁₆⁺}`, a cusp form of weight 8 in degree 4,
equal up to a factor to Igusa's polynomial in theta constants. *Example:* `|J|/|f₄²| ≤ 2.8·10⁻¹⁴` in genus `≤ 3`, `10⁻²`
at coupled genus-4 points, `5·10⁻¹⁶` on Jacobians `[script: schottky_theta.py, genus4_jacobian.py]`; `J = 0` at every
product of four elliptic curves, in particular `E_i⁴` `[Lean: Schottky/ProductPrinciple.lean]`; its genus-5 analogue
vanishes on the curves only along the trigonal divisor (Grushevsky–Salvati Manni `[source, P]`).

**Theta constant with characteristic** (old: "theta-null"). `θ[a, b](Z) = Σ_n exp(πi(n + a/2)ᵀZ(n + a/2) + πi(n + a/2)·b)`,
`a, b ∈ {0, 1}^g`; even when `a·b` is even (`2^{g−1}(2^g + 1)` of them: 3, 10, 36, 136, 528). *Example:*
`Θ_{E₈} = 2^{−g}Σθ⁸` and `Θ_{D₁₆⁺} = 2^{−g}Σθ¹⁶` (checked exactly in genus 1 and against the lattice in genus 2)
`[script: schottky_theta.py]`.

**Hyperelliptic curve** (old: "a curve `y² = f(x)`"). A double cover of the line; genus `g` when `f` has degree `2g + 1`
or `2g + 2`. On its Jacobian exactly `2^{g−1}(2^g + 1) − C(2g + 1, g)` even theta constants vanish (Thomae `[memory]`).
*Example:* 10 of 136 in genus 4, 66 of 528 in genus 5 `[script: genus4_jacobian.py, genus5_after_four.py]`.

**Trigonal curve** (old: "a curve with a `g¹₃`"). A curve with a map of degree 3 to the line. In genus 5 the trigonal
curves form a divisor of `M₅` (the Brill–Noether divisor), and **it is exactly where the genus-5 Schottky-type form
vanishes among curves** (Grushevsky–Salvati Manni, Cor. 17 `[source, P]`). *Example:* hyperelliptic curves are in its
closure, and `J⁽⁵⁾ = 1.6·10⁻¹⁵` on one `[script: genus5_after_four.py]`.

**Even unimodular lattice** (old: "a positive form of determinant 1 with even norms"). A lattice with `L = L∨` and
`v·v ∈ 2ℤ`; positive definite ones exist exactly in ranks divisible by 8. In rank 16 there are two, `E₈ ⊕ E₈` and `D₁₆⁺`,
with equal theta series in degrees 1–3 and different ones in degree 4. *Example:* TauCeti proves both have degree-1
theta series `E₄²` and are not isometric `[Lean, TauCeti: RankSixteen.lean]`; S42 5(c) counts their root tuples
`[script: e8e8_d16.py]`; adding a hyperbolic plane makes them isomorphic (`E₈ ⊕ E₈ ⊕ U ≅ D₁₆⁺ ⊕ U`) `[memory]`.

**Mumford's fourfolds** (old: "abelian fourfolds not of Weil type with exceptional Hodge group"). Simple abelian
fourfolds with `End = ℤ` whose Hodge group is a form of `SL₂³` instead of `Sp₈` (Mumford 1969 `[memory]`). Their
symmetry is not detected by endomorphisms, but in dimension `≤ 5` every Hodge ring is generated by divisors and Weil
classes on quotients (Moonen–Zarhin `[source, P]`), so they have no exceptional classes in their own cohomology. *Our
objects:* the contrast with S43 stage 6, where the Hodge group `SU(H)` is smaller than the Lefschetz group `U(H)` and
the Weil classes fill the gap.

## 7. Systoles, Morse functions and the boundary of moduli (S45 stage 7, 25 Nov 2026)

Tags as in `docs/batches/S45-progress.md`. The Lean files are in `tau-track/TauTrack/Systole/`.

**Systole** (old: "the shortest loop"; "the squeeze"). The length of the shortest closed geodesic of a surface; for a
flat torus `ℂ/(ℤ + ℤτ)` rescaled to area 1, `sys(τ) = min_{(m,n) ≠ 0} |m + nτ|²/Im τ` (squared), a function on the modular
curve. Not to be confused with the systole *of* the modular surface, one number (`4 log φ`, `ModularSystole`).
*Example:* `sys = 1/Im τ` on the fundamental domain, `sys(2i) = 1/2`, `sys ≤ 2/√3` with equality only at the hexagonal
torus `[Lean: Basic.lean, Systole/Maximum.lean]`; `sys = 2π/log(1/|q|)` `[Lean: Systole/Squeeze.lean]`.

**Topological Morse function** (old: "a Morse function with corners"). A continuous `f` on a manifold that, near every
point, is either a coordinate in some continuous chart (a regular point) or `x₁² + ⋯ + x_r² − x_{r+1}² − ⋯ − x_n²` in some
continuous chart (a non-degenerate critical point, of index `n − r`) (Morse 1959 `[source, S]`). The systole of a surface
is one, in every genus (Akrout 2003 `[source, S]`). *Example:* on the upper half-plane the systole has a saddle at i
(index 1) and a maximum at ρ (index 2), and is regular elsewhere (sign changes 4, 0, 2 on small circles)
`[Lean: Systole/Saddle.lean, Systole/Extrema.lean; script: systole_critical.py]`.

**Eutactic point** (old: "a point where the shortest curves balance"). A point where 0 lies inside the convex hull of the
gradients of the tying shortest lengths; its rank is the dimension of their span. Akrout: the critical points of the
systole are exactly the eutactic points, and the index is the rank `[source, S]`. *Example:* at i the gradients
`(0, −1)`, `(0, 1)` (rank 1); at ρ `(0, −4/3)`, `(∓2/√3, 2/3)` (rank 2) `[script: systole_saddle.py]`.

**Hermite constant** (old: "the best packing constant"). `γₙ`: the least `γ` such that every positive definite form in
`n` variables takes a value `≤ γ·det^{1/n}` at a nonzero integer vector; equivalently the largest systole of a flat
`n`-torus of volume 1. `γ₂ = 2/√3`, attained only by the hexagonal lattice. *Example:* `hermite_two` (real binary forms)
and `hexagonal_form_sharp` (`m² − mn + n²`) `[Lean: Systole/Maximum.lean]`; TauCeti proves the integral version in every rank
`[Lean, TauCeti: BilinearForm/Hermite.lean]`.

**Perfect and eutactic form** (old: Voronoi's "formes parfaites, eutactiques"). A positive form is *perfect* if its
minimal vectors determine it, and *eutactic* if it is a positive combination of the squares `⟨v, ·⟩²` over its minimal
vectors. Voronoi: a form is a local maximum of Hermite's invariant iff it is perfect and eutactic (1908 `[source, S]`).
*Example:* `m² − mn + n²` has the six minimal vectors `±1, ±ρ, ±(1 + ρ)` `[Lean: Systole/Saddle.lean, lengthSq_rho_eq_iff]`; they
determine it (three equations for its three coefficients, `[hand]`) and their gradients sum to 0
`[script: systole_saddle.py]`: it is perfect and eutactic, the maximum.

**Orbifold point** (old: "elliptic point"; the author's "singularities of moduli"). A point of the moduli space fixed by
a nontrivial symmetry: a curve with extra automorphisms. Singular for the orbifold structure, though the coarse space
may be smooth there. *Example:* i (the square torus, stabiliser of order 2 in `PSL(2, ℤ)`) and ρ (the hexagonal torus,
order 3). Upstairs the systole has a saddle at i, but on the modular curve i is a regular point
`[script: systole_critical.py]`. A convex orbit sum of lengths finds both points as its unique minima
`[Lean: Systole/Convexity.lean]`. `E₄(ρ) = 0` makes every product `A × E_ρ` a zero of the Schottky form
`[Lean: Schottky/BlockSplit.lean]`.

**Nodal curve** (old: "a pinched curve"; "a squeeze point"). A curve whose only singularities are nodes, points where it
looks like `uv = 0`: two smooth branches crossing with distinct tangents. A singular point is a node exactly when
the Hessian of the local equation is non-degenerate there
`[Lean, TauCeti: RingTheory/Node/Hessian.lean, CriticalChart.lean]`. *Example:* `y² + xy = x³` has one singular
point, `(0, 0)`, with Hessian `[[0, 1], [1, 2]]` of determinant `−1`, and branches `y = 0` and `y = −x`
`[script: systole_squeeze.py]`.

**Deligne–Mumford compactification** (old: "moduli of curves with the pinched curves added"). `M̄_g`: the moduli space of
*stable* curves, connected nodal curves with finitely many automorphisms (Deligne–Mumford 1969 `[source, S]`). It is a
proper smooth Deligne–Mumford stack, whose boundary (the nodal curves) is a normal-crossings divisor. A separating
node gives a product of lower-genus pieces; a non-separating one lowers the genus and adds two glued points. *Example:*
`M̄₁` is the modular curve plus one cusp, the nodal cubic `[script: systole_squeeze.py]`; Chen's `sys_T` is a C²-Morse
function on `M̄_{g,n}` `[source, S]`.

**Tate curve** (old: "the curve in the variable q"). The family `E_q : y² + xy = x³ + a₄(q)x + a₆(q)`, `q = e^{2πiτ}`,
smooth for `0 < |q| < 1` and the nodal cubic at `q = 0`: the formal neighbourhood of the cusp of `M̄₁` (Silverman
Ch. V, Tate `[source, S]`). *Example:* its discriminant is `Δ(q) = q∏(1 − qⁿ)²⁴` (60 digits) and vanishes to order 1
at `q = 0` `[script: systole_squeeze.py]`.

**Φ operator** (Siegel's; old: "restriction to the cusp"). `(ΦF)(Z′) = lim_{t→∞} F([[Z′, 0], [0, it]])`, from genus `g`
to `g − 1`; `ΦΘ_L^{(g)} = Θ_L^{(g−1)}`. A *cusp form* has `ΦF = 0`. *Example:* the Schottky form has `ΦJ⁽⁴⁾ = J⁽³⁾ = 0`,
and along `Z₄₄ = it` it dies like `e^{−2πt}` `[script: systole_split.py]`, the genus-4 counterpart of `Δ(q) ≈ q`.

**Vanishing cycle** (old: "the loop that shrinks"; Picard–Lefschetz). The loop on the nearby smooth fibres that
collapses into a node. Going once round the singular fibre acts on loops by the Dehn twist about it, on `H₁` the
transvection `x ↦ x + ⟨δ, x⟩δ` (Picard–Simart 1897, Lefschetz 1924 `[source, S]`). *Example:* for the Tate curve the
vanishing cycle is `[1]`, the loop the systole measures, and the monodromy `τ ↦ τ + 1` is the transvection about it
`[script: systole_squeeze.py]`.

**Epstein zeta function** (old: "the zeta function of a quadratic form"). For a lattice `L ⊂ ℝⁿ`,
`Z_L(s) = ∑_{v ∈ L ∖ 0} |v|^{−2s}`, convergent for `Re s > n/2` (Epstein 1903 `[memory]`; TauCeti `epsteinZeta`). For the
flat torus `ℂ/(ℤ + ℤτ)` of area 1 it is the power sum of the squared lengths of the closed geodesics,
`Z(τ, s) = ∑_{p ≠ 0} ℓ_p(τ)^{−s}`, a smooth ("soft") minimum: `Z^{−1/s} → sys` as `s → ∞`, and `sys^s Z →` the number
of shortest vectors `[Lean: Systole/Epstein.lean]`. *Example:* `Z(i, s) = 4ζ(s)L(s, χ₋₄)` `[Lean: S27 realEisenstein_I]`;
over lattices of area 1, `Z(·, s)` is minimal exactly at the hexagonal lattice for every `s > 0` (Rankin 1953; Cassels
1959, corrected 1963; Ennola, Diananda 1964 `[source, P]`).

**Real-analytic Eisenstein series** (old: "non-holomorphic Eisenstein series"; Maass). `E*(τ, s) =
∑_{(c, d) ≠ 0} y^s/|cτ + d|^{2s}`: invariant under `SL(2, ℤ)`, with `y²ΔE* = s(s − 1)E*` and the functional equation
`Λ(τ, 1 − s) = Λ(τ, s)`, `Λ = π^{−s}Γ(s)E*` `[Lean: S27, Zeros/]`. It is the Epstein zeta function of the torus, term by
term `[Lean: realEisenstein_eq_tsum_lengthSq]`. *Example:* its derivative vanishes at i and ρ for every `s > 1`, forced
by the stabilisers `[Lean: fderiv_realEisenstein_I, fderiv_realEisenstein_rho]`; at ρ the order-3 rotation makes the
Hessian scalar, `½s(s − 1)E*(ρ, s)·g`, a strict minimum `[script: systole_epstein.py]`.

**Kronecker limit formula** (the first; old: "Kronecker's formula for the constant term"). At the pole `s = 1`,
`E*(τ, s) = π/(s − 1) + 2π(γ − log 2) − (π/6) log(y⁶|Δ(τ)|) + O(s − 1)` (Kronecker; Lang, *Elliptic Functions*, ch. 20
`[source, S]`; `[script: systole_epstein.py]` at 5 points). For the flat torus of area 1, `y⁶|Δ| = (det′Δ_τ)⁶`, the
sixth power of the determinant of its Laplacian (Osgood–Phillips–Sarnak 1988 `[source, S]`). *Example:* `det′Δ` is
`0.3557527628` at ρ (its maximum) and `η(i)⁴ = 0.3483009824` at i (a saddle), and `y⁶|Δ| → 0` like `|q|` at the node
`[script]`.

## 8. The boundary of `A_g`: Φ, cusp forms, the minimal class and matroids (S46 stage 9, 26 Nov 2026)

Tags as in `docs/batches/S46-progress.md`. The Lean files are in `tau-track/TauTrack/Siegel/` (Φ) and the S46 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`).
The account is `docs/batches/S46-package.md`.

**Satake compactification** (old: "the Satake–Baily–Borel compactification"; "adding the cusps"). The compactification
`A_g^* = A_g ⊔ A_{g−1} ⊔ ⋯ ⊔ A₀` of the moduli space of ppavs, in which a degenerating family lands on the stratum of its
abelian part. Siegel's operator `Φ` is restriction of a modular form to the stratum `A_{g−1}` (van der Geer §5, §11;
Ghitza–Mullane `[source, P]`). It forgets the toric part of a degeneration. *Example:* `A₁^* = A₁ ⊔ {∞}`, the `j`-line
with its cusp; along every maximal degeneration `Z + itB`, `B > 0`, a form tends to `a(0)`, the value at the point
`A₀` `[Lean: tendsto_degen]`.

**Cusp form** (old: "Spitzenform"). A Siegel modular form in the kernel of `Φ`; equivalently its Fourier coefficients
vanish at every index that is not positive definite. `0 → S_k^{(g)} → M_k^{(g)} →Φ M_k^{(g−1)}` is exact
`[Lean: phi_eq_zero_iff_isCusp', ker_phiₗ]`. *Example:* `Δ` in degree 1; the Schottky form `J⁽⁴⁾` in degree 4
`[Lean: isCusp_schottky_four, given J⁽³⁾ = 0]`; the difference of two theta series at their first degree of difference
`[Lean: isCusp_thetaLimit_sub_succ]`.

**Klingen Eisenstein series** (old: "Eisenstein series attached to a cusp form"). For a cusp form `f` of degree `r` and
even weight `k > g + r + 1`, a form `E_{g,r,k}(f)` of degree `g` with `Φ^{g−r}E_{g,r,k}(f) = f` (Klingen; van der Geer
Thm 5.4 `[source, P]`). For `r = 0`, `f = 1`, it is the Siegel Eisenstein series, with `ΦE_k^{(g)} = E_k^{(g−1)}`
`[source, S]`. *Example:* `E₈^{(g)} = (286/691)Θ_{E₈⊕E₈} + (405/691)Θ_{D₁₆⁺}` for `g ≤ 6` (Siegel–Weil, `[source, S]`;
weights `[script: siegel_weil_mass.py]`).

**Ikeda lift** (old: "the Duke–Imamoḡlu conjecture"; Saito–Kurokawa in degree 2). For a normalised Hecke eigenform
`f ∈ S_{2k}(SL(2, ℤ))` and `n ≡ k (mod 2)`, a Siegel cusp form of degree `2n` and weight `k + n` whose standard
`L`-function is built from that of `f` (Ikeda 2001, `[memory]` for the `L`-function). *Example:* `Δ ∈ S₁₂` (`k = 6`)
lifts to degree 4 and weight 8, and the lift is the Schottky form `J` (van der Geer, Ex. 21.2 `[source, P]`).

**Minimal class** (old: "the class of the Abel–Jacobi curve"; "Poincaré's class"). On a ppav `(A, θ)` of dimension `g`, the
integral curve class `γ_θ = θ^{g−1}/(g−1)!`, of degree `θ·γ_θ = g`; the Abel–Jacobi curve of a Jacobian has this class
(Poincaré's formula `[source, S]`). *Example:* on `E₁ × ⋯ × E_g` it is the sum of the `g` axis curves `[Lean:
pow_sum_eq_factorial_mul_esymm]`; on `E_i × E_i` it is `θ = [E × 0] + [0 × E]` `[Lean: thetaEiEi_eq]`.

**Matsusaka–Ran criterion** (old: "Matsusaka's criterion"). A ppav contains an effective one-cycle of class `γ_θ` iff it
is a Jacobian or a product of Jacobians (Matsusaka 1959; Ran 1981; Collino 1984 `[source, S]`). *Example:* in `A₄`, read
with Igusa, `J(Z) = 0` iff the minimal class of `A_Z` is effective (`[hand]` assembly, S46 stage 5).

**Integral Hodge conjecture** (old: "the Hodge conjecture with integer coefficients"). The question whether every integral
Hodge class is the class of an integral algebraic cycle. It fails in general (Atiyah–Hirzebruch, `[memory]`); for
one-cycles on a ppav it is equivalent to the algebraicity of `γ_θ` (Beckmann–de Gaay Fortman, Thm 1.1 `[source, P]`).
*Example:* it holds on `E_i × E_i` in `H²`, given by the four curves `[Lean: span_fourCurves_eq_hodgeClasses_hodgeI]`; claimed to
fail on a very general ppav of dimension `≥ 4` (Engel–de Gaay Fortman–Schreieder, unrefereed `[source, P]`).

**Regular and cographic matroid** (old: "unimodular matroid"; "bond matroid"). A matroid is *regular* if it is represented
by a totally unimodular matrix, *graphic* if it is the cycle matroid `M(G)` of a graph, *cographic* if it is the dual
`M*(G)`. A regular matroid is cographic iff it has no minor `M(K₅)` or `M(K₃,₃)` (Tutte `[source, S]`); a graphic `M(G)` is
cographic iff `G` is planar (Whitney `[source, S]`). Degenerations of curves give the cographic matroids of their dual
graphs (claimed paper, §1.3 `[source, P]`). *Example:* `M(K₅)`, the ten vectors `e_i − e_j` in `ℤ⁴`, is regular of rank 4
and not cographic; every regular matroid of rank `≤ 3` is cographic (`[script: matroid_obstruction.py]` with Tutte; our
inference).

**Limiting mixed Hodge structure** (old: "the limit Hodge structure"; Schmid, Steenbrink). For a degeneration with
unipotent monodromy `T = e^N`, the weight filtration `W(N)` (`W₀ = Im N ⊆ W₁ = ker N ⊆ W₂` on `H¹` of an abelian variety)
together with the limit Hodge filtration; a mixed Hodge structure (Schmid 1973; Cattani–Kaplan–Schmid `[source, S]`).
Invariant classes come from the total space (Deligne's fixed part, `[source, S]`). *Example:* pinching one factor of
`E × E` (Φ) keeps the two block classes and drops the cross classes to weight 1 `[script: pinch_four_curves.py]`; a
`ℚ(i)`-line pinch of S43's Weil family turns its Weil classes into a Tate class times S43's surface Weil classes
`[script: weil_boundary.py]`.

**Hodge locus** (old: "Noether–Lefschetz locus" for surfaces). In the base of a variation of Hodge structure, the locus where
a given flat class is of Hodge type; its components are algebraic (Cattani–Deligne–Kaplan 1995 `[source, P]`).
*Example:* the product locus `Z₁₂ = 0` in `ℍ₂`, where `[E × 0]` is a Hodge class (`[hand]`); it is the fixed set of
`Z ↦ DZD`, and forms of odd weight vanish on it `[Lean: apply_eq_zero_of_odd]`; S43's Weil family, the locus where the Weil
classes are Hodge.

**Inverse limit and cone** (old: "projective limit"; "compatible family"). For an inverse system `⋯ → X_{m+1} → X_m → ⋯`,
the inverse limit is the set of compatible sequences, with projections; a cone from `V` is a family of maps `V → X_m`
compatible with the system, and the universal property identifies cones with maps into the limit. *Example:* Φ makes the
spaces `M_k^{(m)}` an inverse system; its limit `towerLimit k` and the theta cone `thetaLimit` (one element per even
unimodular lattice) `[Lean: Siegel/SiegelPhiTower.lean]`; with `Θ_{L⊕M} = Θ_LΘ_M`, the theta maps form a cone from the
monoid of lattices.

## 9. A categorical dictionary (written at the author's direction, 26 Nov 2026)

Six entries that restate the corpus's constructions in categorical language. Each one names what is in a library and
what is a reading. Tags as in §8. Attributions marked `[memory]` were not re-read for this section.

**Groupoid cardinality = orbifold Euler characteristic** (old: "the mass"; "counting with weights `1/|Aut|`"). The
*cardinality* (*mass*) of a groupoid with finitely many isomorphism classes of objects, each with finite automorphism group,
is `∑_{[x]} 1/|Aut x|` (Baez–Dolan 2001). In Lean: `TauCeti.groupoidMass`, which is multiplicative on products,
additive on finite disjoint unions, and gives `#Y/#G` for the action groupoid of a finite group
`[Lean: TauCeti/CategoryTheory/Groupoid/Mass.lean]`. For a quotient orbifold `[X/G]` with `G` finite, the orbifold Euler
characteristic `χ(X)/|G|` is the same kind of weighted count, and for a point it is the mass `[hand]`.
*Examples:*
- the groupoid of rank-16 even unimodular lattices and their isometries has mass `691/277667181515243520000`, which is
  Siegel's mass formula `[script: siegel_weil_mass.py]`;
- the Morse count on the modular curve weights each critical point by `1/|Stab|`:
  `1/3 − 1/2 + 1 = 5/6 = χ^{orb}(PSL(2, ℤ)\ℍ) + 1` `[script: cusp_flow.py]`;
- `χ^{orb}(M_{1,1}) = ζ(−1) = −1/12` (Harer–Zagier, `[memory]`), with `SL(2, ℤ)` acting through `−1` as well.

**Theta as a monoidal functor; Hodge in `Hom`** (old: "the theta map is multiplicative"). Even unimodular lattices and
their isometries form a symmetric monoidal groupoid under `⊕`. For each degree `g`, `L ↦ Θ_L^{(g)}` is a monoidal functor
from it to the commutative ring of Siegel modular forms, viewed as a discrete monoidal category: isometric lattices have
the same theta series, and `Θ_{L⊕M} = Θ_LΘ_M` `[Lean: siegelTheta_orthSum]`. By `ΦΘ = Θ` these functors form a cone over
the inverse system of Φ `[Lean: thetaLimit]`. The Hodge classes of a product are the other half of the split:
`H²(A × B) = H²(A) ⊕ H²(B) ⊕ (H¹(A) ⊗ H¹(B))`, and the Hodge classes in the cross term are `Hom(A, B^∨) ⊗ ℚ`, the
morphisms of the category of abelian varieties (`[source, S]`, standard). In short, theta sees the monoidal structure
(objects and `⊕`), and Hodge sees the morphisms (`Hom`).
*Example:* on `E_i × E_i` the cross parts of `Δ` and `Γ_i` span `Hom(E_i, E_i) = ℤ[i]` `[Lean: crossPart_four_curves,
cross_independent]`, and the theta series at `diag(i, i)` is `Θ(i)²`, which does not see them.

**The Cauchy and Dirichlet rings as two Day convolutions; Mellin between them** (old: "power series and Dirichlet series").
For a monoidal category `C`, the *Day convolution* of functors `F, G : C → V` is
`(F ⊛ G)(c) = ∫^{a,b} C(a ⊗ b, c) × F(a) × G(b)` (Day 1970, `[memory]`; in Lean, `CategoryTheory.Monoidal.DayConvolution`,
`[Lean: Mathlib]`). On the discrete category `(ℕ, +)` it is the Cauchy product, `(F ⊛ G)(n) = ⊔_{a+b=n} F(a) × G(b)`,
which on cardinalities is the product of power series. On `(ℕ_{>0}, ×)` it is the Dirichlet product,
`⊔_{ab=n} F(a) × G(b)`, the product of Dirichlet series. (These are ordinary and Dirichlet species, Joyal and
Baez–Dolan, `[memory]`.) **Precision:** the Mellin transform carries the additive generating function of a sequence to
its multiplicative one with the same coefficients, `∑ aₙe^{−2πnt} ↦ (2π)^{−s}Γ(s)∑ aₙn^{−s}`. It is a linear bridge
between the two, not a ring map: it does not carry Cauchy products to Dirichlet products. (S45 recorded the same caution:
Mellin is an integral transform, not a Möbius map.) What Mellin does multiply is convolution on the multiplicative group
`ℝ_{>0}`.
*Example:* the Mellin transform of Jacobi's theta, split at `t = 1` (Riemann), gives
`ξ(s) = π^{−s/2}Γ(s/2)ζ(s)` and its functional equation `[script: systole_epstein.py, Riemann's split]`.

**`M̄_{g,n}` as a modular operad: the two nodes are the split and Φ** (old: "gluing curves at marked points"). The spaces
`M̄_{g,n}` with the gluing maps form a *modular operad* (Getzler–Kapranov 1998, `[memory]`):
- *composition* `M̄_{g₁,n₁+1} × M̄_{g₂,n₂+1} → M̄_{g₁+g₂,n₁+n₂}` glues points on two curves, creating a separating node;
- *contraction* `M̄_{g,n+2} → M̄_{g+1,n}` glues two points on one curve, creating a non-separating node.

Under the Torelli map to the Satake compactification (`[memory]` for its extension to the boundary), a separating node
gives the product of the Jacobians of the two sides, a point of the product locus (the split, an interior point of
`A_g`). A non-separating node drops the toric rank by one and lands on `A_{g−1}`, where Φ restricts (the pinch). So the
operad's two operations are the corpus's two boundary operations `[hand]`.
*Example:* the stable curve `E ∪ E` with both components pinched has one separating node (a composition: the bridge,
invisible to the Jacobian) and two non-separating nodes (contractions: the loops, the two vanishing cycles)
`[script: matroid_obstruction.py]`.

**The node `uv = h` as the versal deformation** (old: "the local equation of a node"; "the `A₁` singularity"). Every
deformation of the node `uv = 0` is pulled back, étale-locally, from the family `uv = h` over the line with parameter `h`
(*versal*: everything is induced from it). Over a discrete valuation ring the local model is `uv = πⁿ`. In Lean: a
critical point with non-degenerate Hessian is étale-locally `uv = h`, and over a DVR `uv` or `uv − πⁿ`
`[Lean: TauCeti RingTheory/Node/, exists_etale_nodeAlgebra_hom_of_critical,
exists_etale_nodeAlgebra_hom_of_isDiscreteValuationRing]`.
*Example:* the Tate curve near the cusp, `y² + xy = x³ + ⋯` with `h = q`; the discriminant is `Δ(q)`, with a simple zero
at the node `[script: systole_squeeze.py]`.

**Picard–Lefschetz as the action of the fundamental groupoid** (old: "monodromy around a singular fibre"). A family of
curves or abelian varieties over a base `B` with discriminant `D` gives a local system: a functor from the fundamental
groupoid `Π₁(B ∖ D)` to lattices, sending a path to transport of `H₁` along it. A small loop around a point of `D` where
a cycle `δ` vanishes acts by the transvection `x ↦ x + ⟨x, δ⟩δ` (Picard–Lefschetz, `[source, S]`). Using the groupoid
rather than a group means no base point is chosen.
*Example:* the monodromy `N_B` of a degeneration `Z + τB` (`b ↦ b + Ba`) and the weight filtrations of the four curves
`[script: pinch_four_curves.py]`; the Tate curve's monodromy, the transvection about the pinched cycle `[script]`.

## 10. Cycles on abelian varieties, torsion and the landscape of `τ` (S47 stage 10, 26 Nov 2026)

Tags as in `docs/batches/S47-progress.md`. The Lean files are in the S47 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`); the walls are in
`docs/batches/S47-limits.md`. Every number in the examples is asserted by the script named, or proved in the Lean named.

**Complex torus** (old: "`ℂ^g` modulo a lattice"; "abelian manifold"). `A = V/Λ` with `V ≅ ℂ^g` and `Λ ≅ ℤ^{2g}` a
lattice; the complex structure is a real map `J` with `J² = −1` on `V = Λ ⊗ ℝ`. Its cohomology is the exterior algebra
`H^k = Λ^k H¹`. It is an abelian variety (projective) exactly when it carries a polarisation, a positive Riemann form.
*Example:* `E_i = ℂ/ℤ[i]` and `E_i^g`, with `J` the multiplication by `i` `[Lean: Jg]`.

**Plücker class** (old: "the class of a subtorus"; "Plücker coordinates"). For a `J`-stable subspace `W ⊆ V` of real
dimension `2d` with basis `w₁, …, w_{2d}`, the vector `w₁ ∧ ⋯ ∧ w_{2d} ∈ Λ^{2d}V`, determined by `W` up to a scalar; it
is the homology class of the subtorus `W/(W ∩ Λ)`. It is Hodge, and so are its images, graphs and Pontryagin products
`[Lean: subtorusClass_mem, abCycles_le_hodge]`. *Example:* the four curves `E × 0`, `0 × E`, `Δ`, `Γ_i` on `E_i × E_i`
are the complex lines `u ∧ Ju` `[Lean: fourCurves_mem]`, with intersection matrix
`[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]` `[Lean: fourCurves_gram]`.

**Néron–Severi group** (old: "divisors modulo algebraic equivalence"; "the lattice of the Picard number"). `NS(A)`, the
image of the line bundles in `H²(A, ℤ)`: the integral classes of type `(1, 1)`. Its rank is the Picard number.
*Example:* `NS(E_i × E_i)` has rank 4, spanned by the four curves (S43, `[Lean]`); `NS(E_i × E_{Ni}) ≅ U ⊕ ⟨−2N⟩²` for
`N = 1, …, 8` `[script: isogeny_classes.py]`.

**Appell–Humbert theorem** (old: "line bundles on a torus are theta functions"). Line bundles on `V/Λ` correspond to
pairs `(H, α)`: a hermitian form `H` on `V` whose imaginary part `E = Im H` is integral on `Λ`, and a semicharacter `α`.
The first Chern class is `E`. So `NS(A)` is the group of integral alternating forms with `E(Jx, Jy) = E(x, y)`
(Birkenhake–Lange, `[source, S]`). *Example:* in degree 2, invariance under the Deligne circle is exactly this Riemann
condition `[Lean: isRiemannType_iff_circle]`; the product polarisation of `E_i^g` satisfies it
`[Lean: isRiemannType_stdForm]`.

**Lefschetz group** (old: "the centraliser of the endomorphisms"; Murty's `L(A)`). The connected centraliser of
`End⁰(A)` in the symplectic group `Sp(H₁, E)`. Its invariants in `H*` are exactly the classes generated by divisors
(Murty; Milne 1999, `[source, S]`). *Example:* on the Weil fourfold of signature `(2, 2)` its Lie algebra is `u(H)`, and
its invariants in `H⁴` are one-dimensional, spanned by `θ²` `[script: lefschetz_hodge.py]`.

**Hodge group** (old: "special Mumford–Tate group"; `Hdg(A)`). The smallest algebraic subgroup of `SL(H₁)` defined over
`ℚ` whose real points contain the Deligne circle `cos θ + sin θ·J`. Its invariants in `H^{2p}` are the Hodge classes.
It is contained in the Lefschetz group. *Example:* on the same Weil fourfold its Lie algebra is `su(H)`, and its
invariants in `H⁴` are three-dimensional: `θ²`, `Re w`, `Im w` `[script: lefschetz_hodge.py]`.

**Exceptional Hodge class** (old: "exotic class"; "a Hodge class that is not a product of divisors"). A Hodge class
outside the algebra generated by divisors: fixed by the Hodge group, not by the Lefschetz group. None exist on abelian
varieties of dimension `≤ 3` (`[source, S]`). *Example:* the Weil classes `Re w`, `Im w`; they are Hodge on every member
of the Weil family iff the signature is `(p, p)` `[Lean: weilClasses_circle_iff]`.

**Eisenstein congruence** (old: "a Ramanujan-type congruence"). A congruence modulo `ℓ` between the Hecke eigenvalues
of a cusp form and those of an Eisenstein series; equivalently, the mod-`ℓ` Galois representation of the cusp form is
reducible, `1 ⊕ χ^{k−1}` (`[source, S]`). *Example:* `τ(p) ≡ 1 + p¹¹ (mod 691)`, so `τ(2) = −24 ≡ 2049`
(`2049 + 24 = 3·691`), forced by every even unimodular lattice of rank 24 `[Lean: ramanujanTau_modEq_of_lattice]`; for
11a1, `a_p ≡ 1 + p (mod 5)` `[script: torsion_tamagawa.py]`; in degree 4, `691E₈^{(4)} ≡ −405J`
`[script: eisenstein_691.py]`.

**Exceptional prime** (old: "the primes of Ramanujan's congruences"). A prime `ℓ` at which the mod-`ℓ` image of the
Galois representation of `Δ` is smaller than the generic one. For `Δ` these are `2, 3, 5, 7, 23, 691` (Serre,
Swinnerton-Dyer, `[source, S]`): 691 from `B₁₂`, the others from small images. *Example:* `τ(n) ≡ nσ₃(n) (mod 7)`, e.g.
`τ(2) = −24 ≡ 2·9 (mod 7)` `[script: landscape_tau.py]`.

**Ribet's theorem** (old: "the converse of Herbrand's theorem"; "Herbrand–Ribet"). If an odd prime `ℓ` divides the
numerator of `B_k` for an even `k` with `2 ≤ k ≤ ℓ − 3`, then the `ω^{1−k}`-part of the `ℓ`-part of the class group of
`ℚ(ζ_ℓ)` is non-zero (Ribet 1976, `[source, S]`). The proof builds the unramified extension from an Eisenstein
congruence. *Example:* `B₁₂ = −691/2730` `[script: landscape_tau.py]`, so the class group of `ℚ(ζ₆₉₁)` has a non-zero
`ω^{−11}`-part.

**Eta product** (old: "eta quotient"). A product `∏ η(δz)^{r_δ}` of Dedekind eta functions at multiples of `z`. The
family `η(z)^a η(Nz)^a` with `a = 24/(N + 1)` gives newforms of weight `a` and level `N` for
`N = 1, 2, 3, 5, 7, 11, 23` (`[source, P]` via LMFDB). *Example:* `η(z)²η(11z)²` is the form of the curve 11a1
(`LevelEleven`, `[Lean]`), and `η(z)^a η(Nz)^a ≡ Δ (mod N)` `[script: landscape_tau.py]`.

**Torsion point** (old: "a point of finite order"). A point `P` with `nP = 0` for some `n ≥ 1`. Over `ℂ`,
`E[n] ≅ (ℤ/n)²`; over `ℚ` the torsion subgroup `E(ℚ)_tors` is finite. *Example:* on 11a1,
`y² + y = x³ − x² − 10x − 20`, the point `(5, 5)` has order 5, and `E(ℚ)_tors = ℤ/5` `[script: torsion_tamagawa.py]`.

**Isogeny** (old: "a homomorphism with finite kernel"). A surjective homomorphism of abelian varieties with finite
kernel; its degree is the order of the kernel. On `H₁` it is an inclusion of lattices of index equal to the degree.
*Example:* `E_i × E_{Ni} → E_i × E_i` of degree `N` `[Lean: det_isogN]`; through it, S43's gap is `64 = 4·4²`
`[Lean: eight_mul_eight_eq_sixty_four]`.

**Tate curve** (old: "the `q`-curve"; "`ℂ^×/q^ℤ`"). The curve `ℂ^×/q^ℤ`, and over `ℚ_p` the curve `ℚ_p^×/q^ℤ`, which
uniformises an elliptic curve with split multiplicative reduction; `j = 1/q + 744 + ⋯`. Its `n`-torsion is generated by
`ζ_n` and `q^{1/n}`, and the monodromy around the cusp fixes exactly `μ_n`. *Example:* the monodromy on `(ℤ/n)²` and
its fixed part `[script: torsion_tamagawa.py]`; TauCeti `AlgebraicGeometry/EllipticCurve/TateCurve/` `[Lean]`.

**Tamagawa number** (old: "the local index"; "the number of components"). `c_p = [E(ℚ_p) : E⁰(ℚ_p)]`, the number of
rational components of the special fibre of the Néron model at `p`. At split multiplicative reduction
`c_p = v_p(Δ_min)`. *Example:* `c₁₁ = 5` for 11a1 (type `I₅`) `[script: torsion_tamagawa.py]`; in the BSD check
`L(E, 1)/Ω = 1/5 = 1·5/5²` (LMFDB, `[source, P]`).

**Quadratic twist** (old: "a twist"; "`E ⊗ χ_D`"). For a fundamental discriminant `D` with character `χ_D`: for a form,
`f ⊗ χ_D = Σ χ_D(n)a(n)qⁿ`; for a curve `y² = f(x)`, the curve `Dy² = f(x)`, isomorphic to it over `ℚ(√D)`, with
`a_p(E_D) = χ_D(p)a_p(E)`. For `ζ` itself the twist is `L(s, χ_D)`. *Example:* Cohen's `H(6, 5) = L(−5, χ₅) = −134/5`
`[script: eisenstein_691.py]`; `J`'s coefficient at `A₄` is `c(5) = 120` `[script: ikeda_ratios.py]`, whose square
measures the central value of the twist `Δ ⊗ χ₅` (Kohnen–Zagier, `[source, S]`). The author's "twists in the orbifold"
are different: the torsion elements `S` (order 4) and `ST` (order 6) of `SL₂(ℤ)` (S47 stage 1).

## 11. Explicit cycles on both sides: Hodge and Birch–Swinnerton-Dyer (S48 stage 14, 26 Nov 2026)

Tags as in `docs/batches/S48-progress.md`. The Lean files are in the S48 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`); the account is
`docs/batches/S48-package.md`. Every number in the examples is asserted by the script named, or proved in the Lean named.

**Heegner point** (old: "the CM point carried to the curve"; "Heegner numbers" in the old wording are the discriminants).
The image on an elliptic curve `E` of a point `τ_D` of the upper half-plane with complex multiplication by an order
of discriminant `D`, under the modular parametrisation; it is defined over the class field of `ℚ(√D)`.
*Example:* for `D = −7, −8, −19, −43` (class number 1, 11 split) the points lie on 11a1 over `ℚ(√D)`
`[Lean: equation_heegner_neg7]`, their trace is `(16, −61)`, and their minus parts are rational points of
infinite order on the twists `[Lean: not_isOfFinAddOrder_twistPoint_neg7]`.

**Modular parametrisation** (old: "the Weil curve"; "uniformisation by `X₀(N)`"). The map `φ : X₀(N) → E`,
`τ ↦ 2πi∫_{i∞}^{τ} f(z)dz = Σ (a_n/n)qⁿ` modulo the lattice of periods of `f`, for the form `f` of `E`.
*Example:* at level 11 the map has degree 1; `φ(0) = L(f, 1) = Ω/5`, the point `(16, −61)` `[script:
heegner_points_11a.py]`. As a map to the curve it needs `ℂ/Λ ≅ E(ℂ)`.

**Abel–Jacobi map** (old: "the integral, up to periods"). For a curve `X` with base point: `X → J(X)`,
`x ↦ ∫_{x₀}^{x}` on the differentials, modulo `H₁(X, ℤ)`. Its image is a copy of the curve in the Jacobian, of
class `γ = Σ a_k ∧ b_k`. *Example:* `γ` and every `γ^d/d!` are Hodge at every `Z ∈ ℍ_g`
`[Lean: curveClass_mem_siegel, esymmClass_mem_siegel]`; `X₀(23)` in `J₀(23)` has `θ·θ = 2` `[script: x0_23_exact.py]`.

**Canonical height** (old: "Néron–Tate height"). `ĥ(P) = lim h(x(2ⁿP))/4ⁿ`, with `h(a/b) = log max(|a|, |b|)`: a
quadratic form on `E(ℚ)`, zero exactly on torsion. *Example:* `ĥ(R₋₇) = 0.44454458856795…` on the twist of 11a1,
and `ĥ(P₀) = 0.0511114082399688…` on 37a1 `[script: gross_zagier_11a.py, heegner_37a.py]`.

**Hecke correspondence** (old: "the correspondence `T_n`"; our "isogeny cycles"). The cycle of pairs joined by an
isogeny of degree `n`; on `E × E` it is `T_n = Σ_{deg φ = n} Γ_φ`. *Example:* on `E_i × E_i`,
`[T_n] = r₂(n)([E × 0] + n[0 × E])` and `Δ · T_n = (n + 1)r₂(n)` `[Lean: isogenyCycle_eq, diag_mul_isogenyCycle]`; on
`J₀(23)`, `T₂² + T₂ − 1 = 0` `[script: x0_23_exact.py]`.

**Clifford module** (old: "spinor module"; "wedge and contraction"). A module over the Clifford algebra of a
quadratic space. For `V = M* ⊕ M` with the pairing, `ΛM` is one: `(δ, v)` acts by `v ∧ · + δ ⌟ ·`.
*Example:* `c(p)² = δ(v)` `[Lean: spinorGen_sq, spinorRep]`.

**Pure spinor** (old: "simple spinor", Cartan). A spinor whose annihilator in `V` is a maximal isotropic subspace.
*Example:* `1` (annihilator `M*`) and `exp(tΘ)` (annihilator the graph of `−t·Θ`) `[Lean: spinorGen_one_eq_zero_iff,
spinorGen_expTheta]`; with `t² = −d` the two conjugate spinors give the action `η` of `ℚ(√−d)`, `η² = −d`
`[Lean: etaMap_etaMap]`.

**Secant sheaf** (Markman's "`K`-secant sheaf"). A coherent sheaf on `X` whose Chern character lies on the line
through two conjugate pure spinors `ℓ, ℓ̄` defined over `K`. *Example:* on a Jacobian of genus 3, the ideal sheaf of
`m` translates of the curve twisted by `kΘ` is secant iff `k = 1`, `m = d + 1` `[script: secant_sheaf.py]`
(Markman, `[source, P]`).

**Fourier–Mukai transform** (old: "Mukai's transform"; here Orlov's equivalence). An equivalence of derived
categories given by a kernel; Orlov's `D^b(X × X) → D^b(X × X̂)` acts on cohomology as the isomorphism
"spinors ⊗ spinors = forms" (`[source, P]`). *Example:* the square of `ℓ = exp(√−d·Θ)` is `4ⁿΩⁿ/n!`,
`Ω = B − dA + √−d·π`, for `n ≤ 3` `[script: markman_spinors.py]`; `Ωⁿ = n!·Λ^{2n}W` for every `n` `[Lean: weil_top]`.

**Semiregularity** (Bloch; Buchweitz and Flenner). A sheaf `E` is semiregular when the map
`Ext²(E, E) → ⊕ H^{q+2}(Ω^q)` is injective; then `E` deforms wherever its class stays a Hodge class (`[source, S]`).
*Example:* as a named input, `SemiregularTransport`; with it and a seed (the Weil classes algebraic at one member) they
are algebraic on the whole connected family of signature `(n, n)` `[Lean: weil_algebraic_of_semiregularTransport]`,
conditional.

**Extension of mixed Hodge structures** (old: "a point as an extension"; Carlson). A mixed Hodge structure `E`
with a substructure `A` and quotient `B`; the classes form a group `Ext¹(B, A)`. For `B = ℤ`, `A = H₁` of a torus
they are the points of the torus. *Example:* `E_z ≅ E_{z′}` iff `z′ − z` is a period `[Lean: exists_isExtIso_iff]`;
the cusp class at level 11 has order 5 `[Lean: addOrderOf_extClass_cusp]`; `Ext¹(ℤ, ℤ(1)) = ℂ^×`, the class being
the Tate parameter `q` `[Lean: exists_isExtIso_tate_iff]`.

**Selmer group** (old: "the group of locally soluble coverings"). For an isogeny or for multiplication by `n`: the
classes in `H¹(G_ℚ, E[n])` that come from points over `ℝ` and over every `ℚ_p`. It contains `E(ℚ)/nE(ℚ)`, and the
quotient is `Ш[n]`. *Example:* defined in TauCeti (`GaloisCohomology/Selmer/`); nothing is computed for 11a1 here.

**Shafarevich–Tate group `Ш`** (old: "the curves of genus 1 with points everywhere locally and none globally").
The classes in `H¹(G_ℚ, E)` that vanish over `ℝ` and over every `ℚ_p`. Conjecturally finite.
*Example:* for 11a1 it is trivial (`[memory]`); here it is the input `Nat.card Ш = 1` of `BSDInputs11`.

**Regulator** (old: "the determinant of the heights"). The absolute determinant of the height pairing on a basis of
`E(ℚ)` modulo torsion; 1 in rank 0. *Example:* 1 for 11a1 under the rank input
`[Lean: bsdQuotient_eq, with TauCeti's regulator_eq_one_of_finrank_eq_zero]`; on 37a1 it is `ĥ(P₀)`, and
`L′(E, 1) = 2ω₁ĥ(P₀)` `[script: heegner_37a.py]`.

**Real period** (old: "`Ω`"; "the real half-period, doubled"). `Ω = ∫_{E(ℝ)} |ω|` for the invariant differential of
the minimal equation. *Example:* for 11a1, `Ω = 1.26920930427955… = 5·L(f, 1)` `[script: geodesic_periods_11a.py]`;
that `5·L(f, 1)` is `−2πi` times a period of `f` is `[Lean: five_mul_L_eq]`.

**Manin constant** (old: "the constant `c` in `φ*ω = c·2πi f dz`"). The rational number comparing the invariant
differential of `E`, pulled back by the modular parametrisation, with the differential of the form. Conjecturally
`±1` for the optimal curve. *Example:* for 11a1 it is 1 (`[memory]`); here it is the input `Ω(E) = 5·L(f, 1)` of
`BSDInputs11`.

**Shimura curve** (old: "the modular curve of a quaternion algebra"). The quotient of the upper half-plane by the
units of norm 1 of a maximal order in an indefinite quaternion algebra over `ℚ`; it parametrises abelian surfaces
with multiplication by that order. *Example:* the surface `B` of construction sheet CS2, with multiplication by
the algebra `(−1, 3)`, lies on the Shimura curve of discriminant 6 (`[hand]`); nothing is computed on it here.

## 12. Two rank ladders: points and cycles, with the eta quotient (S51 stage 16, 27 Nov 2026)

Tags as in `docs/batches/S51-progress.md`. The Lean files are in the S51 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`); the account is
`docs/batches/S51-package.md`. Every number in the examples is asserted by the script named, or proved in the Lean named.

**Mordell–Weil group** (old: "the group of rational points"; "Mordell's theorem"). The group `E(K)` of points of an
elliptic curve over a number field `K`, under the chord-and-tangent law; it is finitely generated (Mordell 1922, Weil
1928), so `E(K) ≅ ℤ^r ⊕ T` with `T` finite. *Example:* `E(ℚ) ≅ ℤ³` for 5077a1
`[Lean: nonempty_addEquiv_point_curve5077a1]`; finite generation is TauCeti's `fg_point_of_numberField`.

**Rank** (old: "the number of independent generators"). The `r` in `E(K) ≅ ℤ^r ⊕ T`: `Module.finrank ℤ E(K)`.
*Example:* ranks 1, 2, 3 for 37a1, 389a1, 5077a1 `[Lean: finrank_point_curve37a1, finrank_point_curve389a1,
finrank_point_curve5077a1]`; rank 0 for 11a1 `[script: descent_11a.py]`, an input in Lean.

**2-descent** (old: "descent by bisection"; Fermat's infinite descent, made exact). For `E : y² = f(x)` with `f` cubic,
the injective homomorphism `E(ℚ)/2E(ℚ) → A^×/(A^×)²`, `P ↦ x(P) − T`, with `A = ℚ[T]/(f)`. A class that comes from
a point must be unramified away from the bad primes and of square norm, and must come from a local point at every
place. *Example:* for 37a1, `θ = 2x` gives `θ³ − 4θ + 2 = 0` and `A = ℚ(θ)`, of polynomial discriminant 148. The norm
makes the valuation at the one prime above 2 even `[Lean: two_dvd_toAdd_valuationOfNeZero_of_isSquare]`, so every
Selmer class is unramified: 8 classes. The norm class and the sign at the smallest real root cut them to 2, the image of
`⟨(0, 0)⟩` `[Lean: card_selmerGroup₂_curve37Model_eq_two]`.

**Selmer group** (old: "the group of everywhere locally soluble descent classes"). `Sel₂(E/K)`: the classes in
`A^×/(A^×)²` that lie in the image of `E(K_v)` at every place `v`. It contains `E(K)/2E(K)` and is finite and
computable. *Example:* `#Sel₂ = 2, 4, 8` for 37a1, 389a1, 5077a1 `[Lean: card_selmerGroup₂_curve37Model_eq_two,
card_selmerGroup₂_curve389Model_eq_four, card_selmerGroup₂_curve5077Model_eq_eight]`, equal to `2^r·#E[2]`.

**Shafarevich–Tate group** (old: "Tate–Shafarevich group"; "the obstruction to the local–global principle").
`Ш(E/K)`: the classes of `H¹(K, E)` that are trivial at every place, the curves of genus one that have a point
everywhere locally but not over `K`. Its 2-torsion is `Sel₂/(E(K)/2E(K))`: `#Sel₂ = 2^r·#E(K)[2]·#Ш[2]`
`[Lean: card_selmerGroup₂_eq]`. *Example:* `Ш[2] = 0` for the short models of 37a1, 389a1, 5077a1
`[Lean: sha_torsionBy_two_curve37Model, …389Model, …5077Model]`; `Ш(11a1)` is trivial `[source, P]` (Miller).

**Brauer group** (old: "Grothendieck's Brauer group of the surface"). For a surface `X` over a finite field, the
function-field twin of `Ш`: for `X = E × E` over `𝔽_p`, `Br(X)` is the `Ш` of `E` over `𝔽_p(E)` (Tate,
`[source, P]`). The Kummer sequence `0 → NS(X)/2 → H²(X, μ₂) → Br(X)[2] → 0` is the twin of
`0 → E/2E → Sel₂ → Ш[2] → 0`. *Example:* `#Br(E_i × E_i) = 4, 4, 16, 4, 36` over `𝔽_p`, `p = 5, 13, 17, 29, 37`,
from the leading coefficient of the pole (Artin–Tate) `[script: artin_tate_products.py]`.

**Saturation** (old: "checking that the points generate"). A subgroup of `E(ℚ)` is saturated if it has no finite
index greater than 1 in a larger subgroup; for the span of `r` independent points this says they generate
`E(ℚ)` modulo torsion. A height bound reduces it to a finite search. *Example:* each basis on the ladder is saturated,
and the points `(−3, 0)`, `(−2, 3)`, `(−1, 3)` of 5077a1 span a subgroup of index 2: regulator `4R` to `10⁻²⁴`
`[script: rank_ladder_heights.py]`.

**Regulator** (old: "the height determinant"). `R = det(⟨P_i, P_j⟩)` for a basis of `E(ℚ)` modulo torsion, with
`⟨P, Q⟩ = (ĥ(P + Q) − ĥ(P) − ĥ(Q))/2` the canonical height pairing: the volume of the unit cell of the lattice
`E(ℚ)/T` in the metric `ĥ`. *Example:* `R = 0.0511114082…, 0.1524601779…, 0.4171435587…` for 37a1, 389a1, 5077a1
`[script: rank_ladder_heights.py]`.

**Root number** (old: "the sign of the functional equation"; `w` or `ε`). The sign `w = ±1` in
`Λ(s) = w·Λ(2 − s)`, for `Λ(s) = N^{s/2}(2π)^{−s}Γ(s)L(E, s)`; it fixes the parity of the analytic rank,
`(−1)^r = w`. For prime level `p` and weight 2, `w = a_p`. *Example:* `a₃₇ = −1` (non-split multiplicative reduction)
`[script: a37_nonsplit.py]`, so `w = −1` and the order at 37 is odd `[Lean: coeff_prime_mul_neg_one_pow_analyticRank,
odd_analyticRank_of_coeff_prime_eq_neg_one]`.

**Analytic rank** (old: "the order of vanishing at the centre"). `ord_{s=1} L(E, s)`, the order of the zero at the
centre of the functional equation. *Example:* 0, 1, 2, 3 for the four rungs, with `L^{(r)}(1)/r!` matching
`Ω·R·∏c_p·#Ш/#T²` to `10⁻³⁵` `[script: rank_ladder_heights.py]`; odd for 37a1 under modularity, and at least the
rank `[Lean: finrank_le_analyticOrder_37a1]`.

**Rankin–Selberg `L`-function** (old: "the convolution of two `L`-series"; `Σ a_n b_n n^{−s}`). `L(f ⊗ g, s)`, the
`L`-function whose Euler factor at `p` is built from all products `α_iβ_j` of the Satake roots of `f` and `g`. For
`E × E′` its order of pole at the edge is the rank of `Hom(E, E′)`, the part of the Néron–Severi group beyond the
fibres. *Example:* the means of `a_p(E)a_p(E′)/p` for `p < 10⁵` are `−0.006, 0.991, 0.998, 2.001` for
11a1 × 37a1, 11a1 × 11a1, 11a3 × 11a1, `E_i × E_i`, against `0, 1, 1, 2` `[script: poles_count_cycles.py]`.

**Néron–Severi group** (old: "the group of divisors modulo algebraic equivalence"; "the Picard lattice"). `NS(X)`:
the classes of divisors in `H²(X, ℤ)`; by Lefschetz `(1,1)` it is `H²(X, ℤ) ∩ H^{1,1}`, with the intersection form.
*Example:* `NS(E × E′) = ℤ[E × 0] ⊕ ℤ[0 × E′] ⊕ Hom(E, E′)` `[Lean: hodgeClassesProdEquiv]`, with form
`U ⊕ (Hom, −2·deg)` `[Lean: inter_decomp]`.

**Picard number** (old: "`ρ`, the number of independent curves"). `ρ(X) = rank NS(X)`. *Example:*
`ρ(E × E′) = 2 + rank Hom(E, E′)` `[Lean: finrank_hodgeClasses_prod]`, and the ladder `ρ = 2, 3, 4`
`[Lean: finrank_hodgeClasses_two, finrank_hodgeClasses_three, finrank_hodgeClasses_four]`; `ρ(E × E) = 4` iff `τ` is
quadratic `[Lean: finrank_hodgeClasses_self_eq_four_iff]`.

**Tate conjecture** (old: "Tate's conjecture on algebraic cycles", 1963). Over a finitely generated field, the
algebraic classes of codimension `k` span the Galois-invariant part of `H^{2k}(X, ℚ_ℓ(k))`, and their rank is the
order of the pole of `L(H^{2k}(X), s)` at `s = k + 1`. For divisors on `E × E′` over a number field it follows from
Faltings' isogeny theorem (1983, `[source, P]`). *Example:* over `𝔽_p`, `E × E` has a pole of order exactly 4 at
`s = 1`, its `ρ` `[script: artin_tate_products.py]`.

**Eta quotient** (old: "eta product"; "Dedekind eta quotient"). `Π_{δ ∣ N} η(δz)^{r_δ}`, with
`η(z) = q^{1/24}Π(1 − qⁿ)`. *Example:* `(η(z)/η(11z))¹²` is a function on `X₀(11)` with divisor `5(0) − 5(∞)`
`[Lean: etaQuotient_rootExponents_eleven, etaQuot11_smul_of_criterion]`; its log-derivative is
`(πi/12)·12·(E₂(z) − 11E₂(11z))` `[Lean: logDeriv_eta_div_eta_mul]`.

**Cuspidal group** (old: "the group generated by the cusps", Ogg). The subgroup of the Jacobian `J₀(N)` generated by
differences of cusps. At a prime `p` it is cyclic, generated by `(0) − (∞)`, of order `n_p = numerator((p − 1)/12)`
(Ogg 1973, `[source, S]`; TauCeti's `cuspidalIndex`). *Example:* `n_p = 5, 11, 3, 97, 423` at 11, 23, 37, 389, 5077;
the divisor of `(η(z)/η(pz))^{r_p}` is `n_p((0) − (∞))` `[Lean: etaQuotientOrder_etaRoot_zero,
natCast_mul_etaQuotientOrder_etaRoot_one]`.

**Eisenstein ideal** (old: "Mazur's ideal"). In the Hecke algebra `T` of `S₂(Γ₀(p))`, the ideal generated by
`T_ℓ − (1 + ℓ)` for `ℓ ≠ p` and `1 + w_p`; `T/I ≅ ℤ/n_p` (Mazur 1977, `[source, S]`). Forms congruent to the Eisenstein
series modulo `n_p` sit over it. *Example:* `det(3 − T₂)` on the cusp forms is divisible by `n_p`; the curve's factor
`3 − a₂` is 5 at 11a1 and 3 at 37b1 (the Eisenstein curves), and a unit modulo 3 and 97 at 37a1 and 389a1
`[script: eisenstein_split.py]`.

**Modular symbol** (old: "the period `{α, β}`"; Birch, Manin). The class of the path from `α` to `β` in
`H₁(X₀(N), cusps, ℤ)`. Integrating `f(z)dz` along it gives the periods of `f`, and `{0, i∞}` gives `L(f, 1)`; Manin's
trick reduces every symbol to finitely many. *Example:* `L(E, 1)/Ω = 1/5, 0, 1/3, 0` for 11a1, 37a1, 37b1, 389a1, as
rational numbers `[script: eisenstein_split.py]`.

**Gross–Kudla–Schoen cycle** (old: "the modified diagonal"). On a triple product `X³` with base point `e`, the
codimension-2 cycle `Δ₁₂₃ − Δ₁₂ − Δ₁₃ − Δ₂₃ + Δ₁ + Δ₂ + Δ₃`, null-homologous (Gross–Schoen 1995, `[source, P]`). Its
height is the derivative of the triple-product `L`-function at the centre (Gross–Kudla 1992, `[source, P]`, on Shimura
curves of squarefree level). *Example:* the local factor of `f ⊗ f ⊗ f` at a good prime is `Sym³` times the square of
the factor of `f` at `s − 1` `[Lean: tripleProduct_local]`; the cycle itself is construction sheet CS-R2.

## 13. Our own constructions in Lean: parity descents, the bridge to the exterior algebra, eta eigenforms (S52 step 8, 27 Nov 2026)

Tags as in `docs/batches/S52-progress.md`. The Lean files are in the S52 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`); the account is
`docs/batches/S52-package.md`. Every example is proved in the Lean named.

**Parity descent** (old: "infinite descent at 2"; the argument that `√2` is irrational, on a pair of quadrics). In
a 2-descent with cubic field `K = ℚ(β)`, a class `η` is excluded for rational points by writing
`x − T = η·s²` with `s = U + Vβ + Wβ²`, comparing the coefficients of `1, β, β²`, clearing denominators, and
showing that the resulting equations force every unknown to be even modulo a power of 2; halving gives the same
equations, so there is no solution. It replaces the computation of the image of `E(ℚ₂)`. *Example:* 11a3, modulo 4
`[Lean: no_rat_point, eta_mul_sq_ne_point, finrank_point_curve11a3]`; `y² + y = x³`, modulo 4
`[Lean: no_rat_cube_point, cubeEta_mul_sq_ne_point]`.

**Second check** (old: "the unit is not a square"). In the same descent, that the surviving unit `η` is a non-trivial
class. It is detected at a prime where `η` reduces to a non-residue, which need not be 2. *Example:* in `ℚ(∛2)`,
`η = −(1 + β)` reduces to 2 modulo the prime `(β − 2)` above 5, a non-residue
`[Lean: zero_of_cube_one_mod_five, cubeEta_mul_sq_ne_one]`.

**Removing a prime by the norm** (old: "the class is unramified at `p` because its norm is a square"). If there is
one prime `(θ)` above `p`, of norm `p`, then the valuation of a class at `(θ)` is the `p`-adic valuation of its
norm; a square norm gives an even valuation, so `p` leaves the bad set. *Example:* 2 and 3 for `y² + y = x³`
`[Lean: two_dvd_toAdd_valuationOfNeZero_of_isSquare (S52, for a prime p), Cubic108.eq_span_one_sub_of_three_mem]`.

**Isogeny from Vélu's formulas** (old: "quotient by a finite subgroup"). For a finite subgroup `Φ` of `E`, the
quotient map `E → E/Φ` in coordinates: `X′` is `x` plus the sum of the translates of `x` by the non-zero points of
`Φ`, minus constants. *Example:* the 5-isogeny `X₁(11) → X₀(11)` (11a3 → 11a1), one identity of rational functions
`[Lean: equation_veluX11_veluY11, isogeny11]`; isogenous curves have the same rank
`[Lean: finrank_point_curve11a2]`.

**Fermat for cubes from a curve** (old: "Euler's theorem by descent on a curve of conductor 27"). A solution of
`r³ + s³ = t³` gives the point `(rt/s², r³/s³)` of `y² + y = x³`; the curve has rank 0 and three rational points,
all with `x = 0`. *Example:* `[Lean: card_point_curve27a3, fermatLastTheoremFor_three_of_descent]`. Mathlib's proof
of the same theorem (`fermatLastTheoremThree`) is a descent in `ℤ[ζ₃]` and is not used.

**Checked certificate** (old: "a witness"; "certifying linear algebra"). An object found by a script whose
correctness Lean verifies by a finite computation, so that the theorem does not depend on the script. Two kinds are
used. For a kernel: integer matrices with `M·B = 0`, `C·B = d`, `d − B·C = X·M`, which squeeze `ker M` to the span
of the columns of `B` over `ℚ` `[Lean: eq_span_sel_of_cert (S51), cert_noCM, cert_CM, lef_cert]`. For a linear
consequence: an integer combination of given relations that isolates one unknown
`[Lean: cuspIntegral_eq_zero_of_certificate, cert37_sum, cert389_sum]`.

**Manin symbol** (old: "modular symbol attached to a coset"). For a cusp form `f` of weight 2 on `Γ₀(N)` and
`g ∈ SL₂(ℤ)`, the integral of `f` from `g·0` to `g·∞`; it depends only on the bottom row of `g` modulo `N`, so on a
point of the projective line over `ℤ/N` `[Lean: sym_eq_of_bottom_row]`. The Hecke operator `T₂` acts on symbols by
four terms `[Lean: hecke_two_rowSym]`. *Example:* at `N = 37` and `N = 389`, `T₂ f = −2f` forces `∫₀^{i∞} f = 0`
`[Lean: cuspIntegral_eq_zero_level37, cuspIntegral_eq_zero_level389]`.

**Theta series of a lattice in a genus** (old: "the generating function of representation numbers"). For an even
positive lattice `L` of rank 4 and level `N`, `θ_L = Σ_m r_L(2m)qᵐ` is a modular form of weight 2 on `Γ₀(N)`;
lattices of one genus have theta series that differ by cusp forms. *Example:* four lattices `A, B, C, D` of level 37;
`(θ_C − θ_D)/2` is a cusp form with the first twelve coefficients of 37a1
`[Lean: cusp37a, qExpansion_form37a_coeff_eq]`; `θ_A + θ_B = θ_C + θ_D` `[Lean: thetaForm_add_eq]`.

**Sturm bound, as a tool** (old: "a modular form is determined by finitely many coefficients"). A modular form of
weight `k` on a group of index `μ` whose `q`-expansion vanishes beyond order `kμ/12` is zero. It turns a finite
count into an identity. *Example:* at level 37 and weight 2 the bound is 6: seven vanishing coefficients give
`T₂ f = −2f` `[Lean: heckeT_two_cusp37a]` and `r_A + r_B = r_C + r_D` for every norm
`[Lean: representationNumber_add_eq]`.

**Creation and contraction** (old: "exterior and interior multiplication"; in physics, creation and annihilation
operators). On the exterior algebra `⋀ M` with basis `e_S`: creation by `b_p` sends `e_S` to `±e_{S ∪ p}` (or `0` if
`p ∈ S`), contraction by the coordinate `b_s*` sends `e_S` to `±e_{S∖s}` (or `0` if `s ∉ S`); the sign is `(−1)` to
the number of elements of `S` below. *Example:* TauCeti's `ι_mul_basis`, `contractLeft_coord_basis`.

**Derivation induced by an endomorphism** (old: "the action of the Lie algebra `gl(M)` on forms"). `D_f(v₁ ∧ … ∧ v_k)
= Σ_j v₁ ∧ … f(v_j) … ∧ v_k`; TauCeti's `ExteriorAlgebra.derivationOfEnd`, and `exteriorPower.lieMap k f` on
`⋀ᵏ M`. It is a sum of creations after contractions: `D_f = Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ ·)`
`[Lean: derivationOfEnd_eq_sum]`. *Example:* for `f(b_s) = c(s)·b_{π s}`, the coefficient of `e_T` in `D_f e_S`
carries the sign `(−1)` to the number of elements strictly between `s` and `π s`
`[Lean: derivationOfEnd_basis_of_monomial, neg_one_pow_card_lt_add_card_lt]`.

**Inversions** (old: "the sign of a shuffle"). For finite sets `S`, `T` of positions, the number of pairs `s ∈ S`,
`t ∈ T` with `t < s`. `e_S · e_T = (−1)^{inversions}·e_{S ∪ T}` if `S`, `T` are disjoint, and `0` if not
`[Lean: basis_mul_basis]`. *Example:* `S = {1, 2}`, `T = {0, 3}`: two inversions, sign `+`.

**Mask dictionary** (old: "subsets as binary numbers"). A subset of `{0, …, d − 1}` written as the integer with
those binary digits. Removing an element is subtracting a power of 2, adding one is adding a power of 2, disjointness
is "bitwise and is zero", union is "bitwise or". With it the coordinate model of S51 and S52 is Mathlib's exterior
power `[Lean: maskSet, maskCoordsEquiv, maskCoords_lieMap, maskCoords_wedge]`. *Example:* the mask `5 = 0101₂` is
`{0, 2}`.

**Type `(p, p)`, for a rational class** (old: "Hodge class", in linear algebra). For a complex structure `J` on a
real vector space, a complexified `k`-vector has type `(p, q)` if the derivation of `J` multiplies it by `(p − q)i`
(TauCeti's `exteriorPower.typeSubmodule`). A rational class of degree `2p` has type `(p, p)` exactly when the
derivation of `J` kills it `[Lean: complexClass_mem_typeSubmodule_iff, rationalHodge_eq_ker]`. *Example:* on `E_i²`
the rational classes of type `(1, 1)` have dimension 4, the author's "four curves"
`[Lean: finrank_rationalHodge_Ei_two_one]`; on `E_i⁴`, 16 and 36 in degrees 2 and 4.

**Extension of scalars for an action** (old: "base change"). `⋀[A]^n (A ⊗ M) ≃ A ⊗ ⋀[R]^n M` (TauCeti's
`equivBaseChange`), under which the derivation of `f ⊗ A` is the extension of the derivation of `f`
`[Lean: equivBaseChange_symm_lieMap]`.

**Lefschetz classes at the seed** (old: "invariants of the symplectic group"; Milne's Lefschetz classes). On
`V = M* ⊕ M`, the classes killed by the symplectic Lie algebra of `M` acting by `(−Xᵀ, X)`. In degree 2 they are
spanned by `A` (the form of `M`), `B` (its dual) and `π` (the pairing); in degree 4, for `dim M = 4`, by their
products `[Lean: spInvariants_two_eq_span, spInvariants_four_eq_span]`.

**The three pairings** (old: "the first Bianchi identity", in the physics reading). On `E⁴`, with
`ω_{jk} = x_j ∧ y_k + x_k ∧ y_j`: `ω₀₁ ∧ ω₂₃ + ω₀₂ ∧ ω₁₃ + ω₀₃ ∧ ω₁₂ = 0` `[Lean: bianchi]`.

**Weil family** (old: "abelian varieties of Weil type in a period domain"). The period matrices
`[[−Wᴴ, −W], [1, 1]]` with `−i(W − Wᴴ)` positive definite: connected, of dimension `k²`, polarised by one form with
entries in `ℚ(√−d)` `[Lean: weilFamily, isPolarisedBy_weilP, isPreconnected_weilFamily]`.

**Eta pair** (old: "multiplicative eta product of two factors"). `η(z)ᵃη(pz)ᵃ` with `a(p + 1) = 24`:
`(p, a) = (2, 8), (3, 6), (5, 4), (7, 3), (11, 2), (23, 1)`. It is a cusp form of weight `a` on `Γ₁(p)`, the only
one up to scalars, hence a Hecke eigenform with multiplicative coefficients, and `τ(n)` is congruent to its `n`-th
coefficient modulo `p` `[Lean: etaPairCuspForm, finrank_cuspForm_etaPair, heckeT_prime_etaPairCuspForm,
ramanujanTau_modEq_etaPair]`. *Example:* `(11, 2)` is the form of 11a1.

**Distribution relation** (old: "Kubert–Lang relation for Siegel units"). The product of the Siegel functions `g_s`
over the `N²` points `s` with `N·s ≡ r` is a root of unity times `g_r`
`[Lean: siegelFunction_prod_grid']`, the constant being `(−1)^{N+1}e^{πi(N−1)(r₀ − r₁ − (N+1)/2)/2}`.

**Restriction to the diagonal** (old: "the Witt operator" on Siegel forms of degree 2). `F ↦ F(diag(τ, τ′))`, the
restriction to products of two elliptic curves. For a cusp form it vanishes below weight 12 and is `c·Δ(τ)Δ(τ′)` at
weight 12 `[Lean: apply_diag_eq_zero, exists_apply_diag_eq]`.

**Named input** (old: "hypothesis"; "conditional on"). A hypothesis stated as a Lean structure, so that a
conditional theorem shows what it assumes. The project's three checks: it does not contain the conclusion; it is
true as stated; it has witness lemmas. *Example:* `BSDInputs11Three`, with the Manin input in lattice form
`[Lean: bsdInputs11Three_iff]`; the earlier form of that input failed the first check and was corrected.

**Construction sheet** (old: "notes on where we are stuck"). The record written when a result stops: the objects in
our coordinates, how they interact, what was tried, what failed and why, what works nearby, what is missing, what
to read. *Example:* CS-L37, CS-Lef, CS-Integral in `docs/batches/S52-progress.md`; CS-Cubes and CS-Bridge are closed sheets,
kept as the plans that were followed.

## 14. Key fact: the derivations of the Dirichlet algebra (30 Nov 2026)

Lean: `tau-track/TauTrack/CauchyDirichlet/LogDerivation.lean` (commit `056996a`).

- **Every completely additive function gives a derivation.** If `ℓ(mn) = ℓ(m) + ℓ(n)`, then
  `D_ℓ f(n) = ℓ(n)f(n)` satisfies Leibniz for Dirichlet convolution: `D_ℓ(f ⋆ g) = D_ℓ f ⋆ g + f ⋆ D_ℓ g`
  (`ellDerivation`). The reason is that `ℓ(n) = ℓ(a) + ℓ(b)` on every factorisation `n = ab`.
- **`ℓ = log` is `−d/ds`.** `L(D_log f, s) = −L′(f, s)` (`LSeries_logDerivation`). It is the
  Dirichlet-side partner of `θ = q d/dq` on the Cauchy algebra.
- **`ℓ = v_p` is `θ` at one prime.** Under the Bell map at `p`, `D_{v_p}` is `θ = X d/dX`, and its Bell
  series at every other prime is `0` (`bellSeries_valDerivation`, `bellSeries_valDerivation_of_ne`). So the Bell
  isomorphism (Dirichlet algebra = ∏_p power series) turns `D_{v_p}` into the Euler operator on the `p`-th
  factor.
- **`D_log = Σ_p log p · D_{v_p}`** (`logDerivation_apply_eq_sum`). The log-derivation is a weighted sum
  of one Euler operator per prime, with weights `log p`.
- **`Λ = μ ⋆ D_log ζ`** (`vonMangoldt_eq_logDeriv_zeta`). Von Mangoldt's function is the logarithmic
  derivative of `ζ` inside the algebra (`−ζ′/ζ = L(Λ)`, coefficient by coefficient). More generally,
  `u ↦ u⁻¹ D u` turns products of units into sums (`logDeriv_mul`), so for any Euler product the
  logarithmic derivative is a sum over primes.
- `ℓ = Ω` (prime factors with multiplicity) gives a third derivation (`omegaDerivation`).

Not the same object: Barbeau's arithmetic derivative `n′` (`p′ = 1`) is a derivation of multiplication
on `ℕ`, not of the Dirichlet algebra. Mathlib, TauCeti and TauTrack had no derivation of the Dirichlet
algebra before this: no Mathlib file mentions both `Derivation` and `ArithmeticFunction` (listing,
30 Nov 2026).

Classical: Dirichlet, von Mangoldt (`Λ = μ ⋆ log`), Cashwell–Everett (1959) for the power-series
picture. The link stated here is the reading through the Bell map: `D_{v_p} = θ` at `p`.

## 15. Two corrections from the June re-check (1 Dec 2026)

Source: an unpublished working note §§3–4. Both concern statements in the June 2026 Fugue
files and the October audit, not the Lean corpus.

**Rankin–Selberg is the pointwise product, not Dirichlet convolution** (old: "the multiplicative
locus is closed under `∗`, which is the Rankin–Selberg product"; ledger C11, composition §2.5).
Dirichlet convolution `f ∗ g` gives the product `L(f, s)L(g, s)`; its Bell series at `p` is the
product of the two Bell series (`bellSeries_mul`). The Rankin–Selberg series has the pointwise
coefficients `aₙbₙ`. These are multiplicative too, but the Bell series at a good prime is
`(1 − PQT²)/∏_{i,j}(1 − αᵢβⱼT)`: degree 4 below and a numerator that completes to the factor
`L(2s − k₁ − k₂ + 2, χ₁χ₂)`. *Example:* `Σ σ_a(n)σ_b(n)n^{−s} = ζ(s)ζ(s−a)ζ(s−b)ζ(s−a−b)/ζ(2s−a−b)`
(Ramanujan 1916) `[Lean: Fugue.LSeries_sigma_mul_sigma]`; the generic local identity
`[Lean: satake_product, rankin_local]`; for `f₁ ⊗ f₂` the numerator `1 − χ₋₄(p)p³T²`
`[Lean: rankin_local_P]`, which is the `L(2s − 3, χ₋₄)` in S69's identity. Classical: Rankin (1939),
Selberg (1940), Shimura (1976) with nebentypus.

**An admissible eta quotient has a nebentypus** (old: "a modular form on `Γ₀(N)` provided Newman's
two congruences and Ligozat's orders hold"; `math-connections.md` §1, ledger C14). With
`Σ r_δ = 2k`, `Σ δr_δ ≡ 0` and `Σ (N/δ)r_δ ≡ 0 (mod 24)`, `∏ η(δz)^{r_δ}` is a form of weight `k` on
`Γ₁(N)` with character `χ_r(d) = ((−1)^k ∏ δ^{r_δ} / d)`; it is on `Γ₀(N)` with trivial character only
when `(−1)^k ∏ δ^{r_δ}` is a square (Newman 1957/59, Gordon–Hughes 1993, Ligozat 1975; Ono, *Web of
Modularity*, Thm 1.64) `[Lean: TauCeti etaQuotientCuspForm_mem_cuspFormCharSpace]`. *Examples:*
`η(2z)³η(6z)³` has `χ₋₃` `[Lean: eta26Char_eq]`; the blocks of `f₁` have `χ₁₂` `[Lean: charF_eq]`.
**What survives of "admissibility is linear":** the character is multiplicative in the exponent
vector, `χ_{r+s} = χ_r χ_s` with weights adding `[Lean: etaQuotientChar_add]`, so admissible vectors
of level `N` form a monoid graded by the character, and the trivial-character ones a submonoid.
