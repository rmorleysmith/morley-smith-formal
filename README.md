# morley-smith-formal

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24966373.svg)](https://doi.org/10.5281/zenodo.24966373)

Lean-verified results by Richard Morley-Smith. Each result is stated in a short `Challenge.lean`
that imports only Mathlib (any auxiliary definition is written out in the file), proved in
`Solution.lean`, and checked by Lean's [Comparator](https://github.com/leanprover/comparator), the
same way the [Palomar registry](https://palomar-registry.org/) checks submissions. Each result has its own
`formalization.yaml`, recording its sources, its scope and how AI was used.

Lean `v4.35.0`, Mathlib `v4.35.0` in `MorleySmithFormal/` (14 results), and Lean `v4.37.0-rc1`
with TauCeti + Mathlib in `tau-track/` (20 packaged results across an 847-module library; 34
Comparator-verified entries in total). Every file uses the Lean module system; no `sorry` outside
the `Challenge.lean` statements, which are stated with `sorry` by design and proved in
`Solution.lean`; only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Registered entries appear on the [Palomar Registry](https://palomar-registry.org/).

## How the library fits together

Rather than isolated formalisations, most of the repository is organised around three linked ideas:

1. **Arithmetic convolutions and modular forms.** Comparing multiplicative Euler products (Dirichlet
   series and Hecke recursions) with additive `q`-series (theta series, eta quotients, and Ramanujan
   differential equations) turns congruences and critical `L`-values into explicit finite checks.
2. **Quadratic and definite-quaternion lattices across the Siegel `Φ`-tower.** Counting single
   vectors on lattices gives genus-1 modular forms; counting `g`-tuples by their `g × g` Gram
   matrix builds Siegel theta series across all degrees `g ≥ 0`, linked by Siegel's boundary
   pinch `Φ` and by Plücker / Klein-quadric (`Λ² ℤ⁴`) geometry in genus `2`.
3. **Explicit formulas and special values.** Rankin–Selberg unfolding, Barner's real-space form of
   Weil's explicit formula, and Hadamard zero-sum factorisations connect analytic properties of
   `ζ(s)`, Dirichlet `L(s, χ)`, Dedekind `ζ_K(s)`, and elliptic-curve `L`-functions directly to
   positivity criteria, discriminant bounds, and discrete lattice counts.

## Results (Mathlib only)

| Result | Statement | Read first |
|---|---|---|
| [Congruences are decided at the primes](MorleySmithFormal/HeckePropagation) | Two multiplicative sequences in a commutative ring, each obeying a Hecke recursion `c(p^{r+2}) = c(p) c(p^{r+1}) − w(p) c(p^r)` with weights congruent mod an ideal `I`, that agree mod `I` at every prime agree mod `I` at every `n`. The divisor sums `σ_k` obey the recursion with `w(p) = p^k`. | [`Challenge.lean`](MorleySmithFormal/HeckePropagation/Challenge.lean) |
| [Ramanujan's congruences](MorleySmithFormal/RamanujanCongruences) | For `k = 12 + 4a + 6b`: if `M_{k−12}` has rank one and `2k / B_k = D / ℓ` in lowest terms, the coefficients of `Δ · E₄^a · E₆^b` are integers congruent to `σ_{k−1}(n)` modulo `ℓ`. So for `k = 12, 16, 18, 20, 22, 26`, the coefficients of the level-one cusp form `Δ · E₄^a · E₆^b` of weight `k` are integers congruent to `σ_{k−1}(n)` modulo 691, 3617, 43867, 283·617, 131·593 and 657931, the numerators of `B_k / 2k`. | [`Challenge.lean`](MorleySmithFormal/RamanujanCongruences/Challenge.lean) |
| [The least displacement of a hyperbolic element of `SL(2, ℤ)`](MorleySmithFormal/ModularSystole) | For `γ = (a b; c d)` in `SL(2, ℤ)` with trace `t`, and `z = x + iy` in the upper half-plane: `cosh d(z, γz) = t²/2 − 1 + (c(x² + y²) + (d − a)x − b)²/(2y²)`. Every element with `\|t\| > 2` moves every point at least `4 log φ`, with `φ` the golden ratio; `(2 1; 1 1)` moves `i` exactly that far; each such element has translation length `arcosh(t²/2 − 1)`. (This is the length `4 log φ` of the shortest closed geodesic of the modular surface; the surface and its geodesics are not formalised.) The elliptic points `i` and `ρ` are at distance `(log 3)/2`, so `tanh d(i, ρ) = 1/2`. | [`Challenge.lean`](MorleySmithFormal/ModularSystole/Challenge.lean) |
| [The hypercharges of a generation of the Standard Model](MorleySmithFormal/Hypercharge) | For rational hypercharges `q, u, d, l, e` of `Q, uᶜ, dᶜ, L, eᶜ`, the gauge anomaly conditions `2q + u + d = 0`, `3q + l = 0`, `6q³ + 3u³ + 3d³ + 2l³ + e³ = 0` hold exactly when `q = l = e = 0, d = −u`, or `(u, d, l, e) = (2q, −4q, −3q, 6q)`, or `(−4q, 2q, −3q, 6q)`: the Standard Model's hypercharges up to scale and `u ↔ d`. They imply the gravitational condition. The cubic condition is Fermat's `e³ + (u − 2q)³ = (u + 4q)³`, and the proof is Mathlib's Fermat's last theorem for exponent 3. The same is proved for `N ≥ 1` colours: the cubic is `e³ + (u + (1 − N)q)³ = (u + (N + 1)q)³` and the solutions with `q ≠ 0` are `{u, d} = {(N − 1)q, −(N + 1)q}`, `l = −Nq`, `e = 2Nq`. Rational hypercharges (quantised hypercharge), one generation, no right-handed neutrino. | [`Challenge.lean`](MorleySmithFormal/Hypercharge/Challenge.lean) |
| [The silent shells of the cubic lattice](MorleySmithFormal/SilentShells) | No integer `4^a (8b + 7)` is a sum of three squares of integers: the sphere of that squared radius about the origin contains no point of `ℤ³`. This is the elementary direction of the three-square theorem of Legendre and Gauss, by descent modulo 8 and 4. | [`Challenge.lean`](MorleySmithFormal/SilentShells/Challenge.lean) |
| [The Fermat cubic modulo a prime `p ≡ 2 (mod 3)`](MorleySmithFormal/FermatCubicModP) | For a prime `p ≡ 2 (mod 3)`, cubing is a bijection of `ℤ/p`, and `x³ + y³ ≡ z³ (mod p)` has exactly `p²` solutions. So the projective cubic has `p + 1` points and its `L`-function has `a(p) = 0` at these primes. The cubic is the one to which the hypercharge conditions above reduce. | [`Challenge.lean`](MorleySmithFormal/FermatCubicModP/Challenge.lean) |
| [The log-determinant divergence of two lattice metrics](MorleySmithFormal/LatticeMetricDivergence) | For `z` in the upper half-plane let `M(z) = (1/y)[[x² + y², x], [x, 1]]`, the Gram matrix of the basis `(z, 1)` of `ℤ + ℤz` divided by the covolume. For `G = M(z)M(w)⁻¹`: `det G = 1`, `tr G = 2 cosh d(z, w)` with `d` the hyperbolic distance, so the divergence `tr G − 2 − log det G` is `2 cosh d − 2`. For `γ = (a b; c d) ∈ SL(2, ℤ)` of trace `t` it is `t² − 4 + (c(x² + y²) + (d − a)x − b)²/y²`: at least `t² − 4`, with equality exactly when the square vanishes; for `|t| > 2` at least `5`, and `(2 1; 1 1)` attains `5` at `i`. The expression `tr(G − 1 − log G)` has the form of the emergent cosmological term of Bianconi's gravity from entropy. | [`Challenge.lean`](MorleySmithFormal/LatticeMetricDivergence/Challenge.lean) |
| [The energies of the square frame](MorleySmithFormal/SquareFrameEnergies) | For an integer matrix `(a b; c d)` of determinant one, `a² + b² + c² + d² − 2 = (a − d)² + (b + c)²` and `(a − d)² + (b + c)² + 4 = (a + d)² + (b − c)²`; an integer `n` is a value of `(a − d)² + (b + c)²` exactly when `n` and `n + 4` are both sums of two squares. Read as special relativity in `2 + 1` dimensions, `(a − d)² + (b + c)²` is twice the kinetic energy, in units of the rest energy, of the square lattice frame moved by the matrix. | [`Challenge.lean`](MorleySmithFormal/SquareFrameEnergies/Challenge.lean) |
| [Stationarity and symmetry at the elliptic points](MorleySmithFormal/EllipticStationarity) | `S` fixes `i`, `ST` fixes `ρ = −1/2 + i√3/2`, and the normalised quadratic form `|mz + n|² / Im z` transforms under `SL(2, ℤ)` by the linear action on `(m, n)`. Any differentiable real function invariant under `z ↦ −1/z` or `z ↦ −1/(z + 1)` has vanishing Fréchet derivative at `i` or `ρ` respectively; invariance under rotation by `2π/3` forces any symmetric `2 × 2` Hessian to be scalar (`A₀₀ = A₁₁`, `A₀₁ = 0`), whereas diagonal Hessians remain invariant under the order-2 symmetries at `i`. | [`Challenge.lean`](MorleySmithFormal/EllipticStationarity/Challenge.lean) |
| [Neutral sublattices and ramified-prime cosets](MorleySmithFormal/NeutralSublattices) | In `ℤ[i]`, `2 ∣ x² + y² ↔ 2 ∣ x + y`; in `ℤ[ω]`, `3 ∣ a² − ab + b² ↔ 3 ∣ a + b` and inversion preserves `a² − ab + b²`. Any neutral charge assignment on the two cosets mod `(1 + i)` or the three cosets mod `(1 − ω)` collapses algebraically to a single multiple of `2 S₀ − S_all` or `3 S₀ − (S₀ + S₁ + S₂)`. At `p = 7` an explicit pair of neutral charge vectors shows that the reduction is not universal there. | [`Challenge.lean`](MorleySmithFormal/NeutralSublattices/Challenge.lean) |
| [Genus splitting and composition at discriminants −20 and −23](MorleySmithFormal/GenusSplitting) | For discriminant `−20`, `Q₀(x, y) = x² + 5y²` and `Q₁(x, y) = 2x² + 2xy + 3y²` separate coprime integers modulo `20` into `{1, 9}` and `{3, 7}`, and satisfy the Brahmagupta–Gauss composition identities of `Cl(−20) ≅ ℤ/2`; for `−23`, conjugate class symmetry `Z₁ = Z₂` collapses `Z₀ + ω Z₁ + ω² Z₂` to `Z₀ − Z₁`. | [`Challenge.lean`](MorleySmithFormal/GenusSplitting/Challenge.lean) |
| [Hecke Grössencharakter of `ℚ(i)` and harmonic multipoles](MorleySmithFormal/GaussianHeckeChar) | `ψ(a + bi) = (−1)^b (a + bi)²` (for `a + b` odd) is invariant under the four units `{±1, ±i}`, completely multiplicative on `ℤ[i]`, satisfies `|ψ(π) + ψ(π̄)| ≤ 2 N(π)` at split primes, and links the 2D hexadecapole harmonic `x⁴ + y⁴ − ¾(x² + y²)²` to `Re((x + iy)⁴)/4`. | [`Challenge.lean`](MorleySmithFormal/GaussianHeckeChar/Challenge.lean) |
| [Degree-two Gram determinants, simplex areas, and Ramanujan `τ²` Euler factors](MorleySmithFormal/SiegelSimplexArea) | For `(u, v)` in `ℤ[i]`, `‖u‖²‖v‖² − ⟨u, v⟩² = (u₁v₂ − u₂v₁)²` (twice signed triangle area squared), `conj(u) · v = (⟨u, v⟩, 2 Area)`, any `g · q = (b, d)` with `N(g) = a > 0` and `ac − b² = d²` reconstructs `N(q) = c`, plus the polynomial recurrence identities behind Ramanujan's `∑ τ(p^r)² X^r`. | [`Challenge.lean`](MorleySmithFormal/SiegelSimplexArea/Challenge.lean) |
| [Pham's simplicial join, Fermat quartic Hodge counts, and K3 Frobenius traces](MorleySmithFormal/FermatSimplices) | Alternating simplex count `Σ (−1)^k C(m, k) d^k = (1 − d)^m` for `m`-fold joins (for the quartic K3 surface, `d = 4`, `m = 3`: `1 − 12 + 48 − 64 = −27`, so `dim H̃₂ = 12 − 48 + 64 − 1 = 27 = (d − 1)^m`), exact Hodge-type character counts `(1, 19, 1)` on the Fermat quartic surface and `(21, 141, 21)` on the fourfold, and the three K3 Néron–Severi trace values `{20, 2, −4}`. | [`Challenge.lean`](MorleySmithFormal/FermatSimplices/Challenge.lean) |

The first seven are known mathematics. The first is a standard step in the theory of congruences between
modular forms, and the second goes back to Ramanujan (1916, the case `k = 12`) and
Swinnerton-Dyer (1973); the author's earlier Lean proof of the case `k = 12` is in
[fugue-formal](https://github.com/rmorleysmith/fugue-formal) (Lean v4.34.1), and the proof here
covers all six weights (the general statement has exactly these six instances). The third is the classical computation of translation lengths
in the modular group. The fourth is a theorem of Lohitsiri and Tong (2020);
[Physlib](https://github.com/leanprover-community/physlib) proves its gravitational consequence
within its own definitions of the anomaly conditions, and the statement here is the explicit list
of solutions. The fifth is the elementary half of the three-square theorem of Legendre and Gauss. The sixth is a standard exercise. The seventh is the classical point-pair invariant of the upper half-plane, read as the log-determinant divergence of binary forms. The eighth has the short elementary proof given in note 13 of [l-functions-and-physics](https://github.com/rmorleysmith/l-functions-and-physics). The ninth records the classical differential-calculus constraints imposed by the stabilisers of `i` and `ρ` (note 14). The tenth records the algebraic coset reductions for neutral sublattices modulo the ramified primes `(1 + i)` and `(1 − ω)` (note 15). The eleventh and twelfth record genus separation and composition at discriminant `−20` (with cubic character collapse for `−23`, note 16), and the Hecke Grössencharakter `ψ` of `ℚ(i)` behind `η(4z)⁶` and the 2D hexadecapole harmonic (note 17). The thirteenth and fourteenth record degree-two Gram determinants, signed triangle areas, and Ramanujan `τ²` Euler-factor identities (note 18), and Pham's simplicial join, Fermat quartic Hodge counts, and K3 Frobenius trace values (note 19).
Each is given a complete, checked Lean proof of the statement as given.

## Results that use TauCeti

The folder [`tau-track/`](tau-track) is a separate Lake package: Lean `v4.37.0-rc1`, with
[TauCeti](https://github.com/TauCetiProject/TauCeti) pinned at tag `main-2026-12-01` (commit
`0ebf08e`) and the Mathlib commit that TauCeti uses. TauCeti is a library written with AI. The
statements still import only Mathlib; the proofs use
TauCeti's Hecke operators, Sturm bound, lattices, one-variable theta series, period polynomials,
Eichler–Shimura isomorphism, Fricke operator with its functional equation, newforms, sums over
the ideals of a number field, quadratic twists of elliptic curves, Galois descent of points, and
the Mordell–Weil theorem. Each `Challenge.lean` imports only the Mathlib modules its statement
needs. Every file in `tau-track/` uses the Lean module system. Their comments refer to documents in `docs/` and numerical scripts in `scripts/numerics/`.

| Result | Statement | Read first |
|---|---|---|
| [The newform of weight 2 and level 11](tau-track/TauTrack/LevelEleven) | `η(z)²η(11z)²` is a cusp form of weight 2 for `Γ₀(11)` with integer coefficients `a(n)`, `a(1) = 1`, `a(2) = −2`. It spans `S₂(Γ₀(11))`; a modular form of that weight and level agreeing with it up to `q²` equals it; and `a(m)a(n) = ∑ d·a(mn/d²)` over `d ∣ (m, n)`, `11 ∤ d`. | [`Challenge.lean`](tau-track/TauTrack/LevelEleven/Challenge.lean) |
| [The Eisenstein congruence modulo 5 at level 11](tau-track/TauTrack/ElevenFive) | For `η(z)²η(11z)² = ∑ a(n) qⁿ`: `a(n) ≡ ∑_{d ∣ n, 11 ∤ d} d` mod 5 for every `n ≥ 1`, so `a(p) ≡ 1 + p` mod 5 for every prime `p ≠ 11`, the level-11 analogue of `τ(n) ≡ σ₁₁(n)` mod 691. The proof writes the theta series of two copies of `x² + xy + 3y²` as `Ẽ + c·f`, with `Ẽ = 1 + (12/5)∑ σ*(n) qⁿ` the Eisenstein series of level 11. | [`Challenge.lean`](tau-track/TauTrack/ElevenFive/Challenge.lean) |
| [The functional equation at level 11](tau-track/TauTrack/ElevenFunctionalEquation) | For `f = η(z)²η(11z)²` and `Λ(s) = (2π)^{−s}Γ(s)L(f, s)`: the Fricke relation `f(−1/(11z)) = −11z²f(z)`; the functional equation `Λ(2 − s) = 11^{s−1}Λ(s)`, so `11^{s/2}Λ(s)` is invariant under `s ↦ 2 − s` (root number `+1`); `L(f, 1)` is a positive real number; and `11^{s/2}Λ(s)` is real on the critical line `s = 1 + it`. The functional equation of a Fricke eigenvector is TauCeti's; the eigenvalue `−1` comes from `η(−1/τ)² = −iτη(τ)²`. | [`Challenge.lean`](tau-track/TauTrack/ElevenFunctionalEquation/Challenge.lean) |
| [Ramanujan's tau function](tau-track/TauTrack/RamanujanTau) | The coefficients of `Δ` are the values of one multiplicative `τ : ℕ → ℤ` with `τ(p^(r+2)) = τ(p)τ(p^(r+1)) − p¹¹τ(p^r)`, the product formula, and `τ(n) ≡ σ₁₁(n)` mod 691. Multiplicativity and the recursion are TauCeti's. | [`Challenge.lean`](tau-track/TauTrack/RamanujanTau/Challenge.lean) |
| [Theta series are Siegel modular forms](tau-track/TauTrack/SiegelTheta) | For an even unimodular lattice `L` of rank `2k` and every degree `n`, `Θ_L(Z) = ∑_{x ∈ Lⁿ} exp(πi·tr(G(x)Z))` converges absolutely, is holomorphic, is bounded on `Im Z ≥ c·1`, and satisfies `Θ_L((AZ + B)(CZ + D)⁻¹) = det(CZ + D)^k Θ_L(Z)` for every `(A B; C D)` in `Sp(2n, ℤ)`: the four defining properties of a Siegel modular form of weight `k`. The proofs (in [`Siegel/`](tau-track/TauTrack/Siegel)) define Siegel modular forms, show they are Mathlib's modular forms in degree one, and exhibit the theta series of `E₈`. | [`Challenge.lean`](tau-track/TauTrack/SiegelTheta/Challenge.lean) |
| [Generators of `Sp(2n, ℤ)`](tau-track/TauTrack/SymplecticGeneration) | `Sp(2n, ℤ)` is generated by `J = (0 −1; 1 0)`, the translations `(1 S; 0 1)` with `S` symmetric, and the matrices `(U 0; 0 U⁻ᵀ)` with `U` in `GL(n, ℤ)`. The proof imports only Mathlib. | [`Challenge.lean`](tau-track/TauTrack/SymplecticGeneration/Challenge.lean) |
| [Relations between critical values of Ramanujan's `L`-function](tau-track/TauTrack/RamanujanLValues) | For `L(Δ, s)`, Mathlib's `L`-function of `Δ` (equal to `∑ τ(n) n^{−s}` for `Re s > 7`, and entire): `L(Δ, 4) = (25π²/72)·L(Δ, 2)`, `L(Δ, 6) = (π⁴/18)·L(Δ, 2)` and `L(Δ, 5) = (3π²/14)·L(Δ, 3)`. That `L(Δ, 2)` and `L(Δ, 3)` are non-zero is not proved here. The proofs (in [`Cohomology/`](tau-track/TauTrack/Cohomology)) go through the period polynomial of `Δ`: modulo `X¹⁰ − Y¹⁰` it is a combination of `X²Y²(X² − Y²)³` and `4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹`. | [`Challenge.lean`](tau-track/TauTrack/RamanujanLValues/Challenge.lean) |
| [The symplectic group acts on the Siegel upper half-space](tau-track/TauTrack/Siegel) | For `M = (A B; C D)` real symplectic and `Z` symmetric with `Im Z` positive definite: `CZ + D` is invertible, `(AZ + B)(CZ + D)⁻¹` is again such a matrix, and this is a group action. A foundation for the theta-series result. | [`Challenge.lean`](tau-track/TauTrack/Siegel/Challenge.lean) |
| [The twelve characters of the modular group](tau-track/TauTrack/Tones) | Every homomorphism `χ` from `SL(2, ℤ)` to a commutative group has `χ(S) = χ(T)⁻³` and `χ(T)¹² = 1`. There is an additive map `p : SL(2, ℤ) → ℤ/12` with `p(T) = 1`, `p(S) = 9`, `p(−1) = 6`, given by an explicit formula in the entries modulo 12, such that `χ(γ) = χ(T)^{p(γ)}` for every such `χ` (so `p` is the abelianisation), `η(γτ)² = e^{2πi p(γ)/12}(cτ + d)η(τ)²`, and every character `SL(2, ℤ) → ℂˣ` is `γ ↦ e^{2πi k p(γ)/12}` for exactly one `k` in `ℤ/12`. | [`Challenge.lean`](tau-track/TauTrack/Tones/Challenge.lean) |
| [A Hecke `L`-function of `ℚ(ζ₁₂)`: functional equation, sign `−1`, central zero](tau-track/TauTrack/HeckeZeta12) | Let `ψ` be the function on the ideals of `ℤ[ζ₁₂]` given on a generator `π` by `ψ(π) = Φ₁(N₁π)Φ₂(N₂π)`, with `N₁`, `N₂` the relative norms to `ℚ(i)` and `ℚ(ρ)`, `Φ₁(a + bi) = (−1)^b ω₁(a + bi)(a − bi)`, `Φ₂(β) = ω₂(β)β²` for explicit characters `ω₁` of `(ℤ[i]/3)ˣ` and `ω₂` of `(ℤ[ρ]/2)ˣ`, and `ψ = 0` on ideals of norm not prime to 6. Then `ψ` is completely multiplicative on ideals, `Σ ψ(𝔞) N𝔞^{−t}` converges absolutely for `Re t > 5/2`, and there is an entire function `Λ`, not identically zero, equal to `2 · 144^{t−1} π^{1−t} (4π)^{−t} Γ(t − 1) Γ(t) Σ ψ(𝔞) N𝔞^{−t}` for `Re t > 7/2`, with `Λ(4 − t) = −Λ(t)`; so `Λ(2) = 0`. The proof identifies the ideal sum, prime by prime, with the Rankin–Selberg convolution of `f₁ = ¼ Σ_{α ∈ ℤ[i]} Φ₁(α) q^{N(α)}` in `S₂(Γ₀(144), χ₁₂)` and `f₂ = η(2z)³η(6z)³`, unfolds the Rankin–Selberg integral at `Γ₀(144)`, and computes the sign cusp by cusp. | [`Challenge.lean`](tau-track/TauTrack/HeckeZeta12/Challenge.lean) |
| [The local factors of the genus-two Siegel series](tau-track/TauTrack/SiegelSingularSeries) | For `T = (n, r, m)` and `a ≥ 1`, `S_T(a)` is the exponential sum of the singular series of the Siegel Eisenstein series of degree two, written as a sum over the Plücker coordinates of the bottom rows of `Sp₄(ℤ)` with `det C = a`. It is multiplicative in `a`; `S_T(p) = χ_p(r² − 4nm)p − 1` for an odd prime `p` and `T ≢ 0` mod `p`; for `T = p^α T₀` with `r² − 4nm = p^{2β}Δ₁`, `p² ∤ Δ₁`, `χ = (Δ₁/p)`, the local series satisfies `(1 − χpX) Σ_j S_T(p^j)X^j = (1 − X)(1 − p²X²)F_{α, β+α}(X)` with Kaufhold's polynomials `F`, `G`; `G_b` has a closed form; and at `X = p^{−k}` they give the `p`-parts of Cohen's divisor sum and of Maass's sum over the content of `T`. | [`Challenge.lean`](tau-track/TauTrack/SiegelSingularSeries/Challenge.lean) |
| [Rank over a quadratic extension; rank 0 over `ℚ(ζ₁₂)` for `32a` and `27a`](tau-track/TauTrack/QuadraticTwistRank) | For a separable quadratic extension `L = K(z)`, `z² = d ∈ K`, `2 ≠ 0` in `K`, and `E : y² = x³ + ax + b` over `K` with twist `E_d : y² = x³ + d²ax + d³b`: `rank E(L) = rank E(K) + rank E_d(K)`. The curves `y² = x³ − x` and `y² + y = x³` have rank 0 over `ℚ(ζ₁₂) = ℚ(i)(√−3)`: the formula, applied twice, reduces this to rank 0 over `ℚ` of six curves, each proved by a complete 2-descent. | [`Challenge.lean`](tau-track/TauTrack/QuadraticTwistRank/Challenge.lean) |
| [The hexagonal lattice is the minimum of theta and Epstein](tau-track/TauTrack/HexagonalMinimum) | For `τ ∈ ℍ` and `Q_τ(c, d) = \|cτ + d\|²/Im τ`, the norm form of a lattice of covolume one, and `ρ = −1/2 + i√3/2`: the theta function `Θ_τ(t) = Σ exp(−πt Q_τ(c, d))` over `ℤ²` satisfies `Θ_ρ(t) ≤ Θ_τ(t)` for every `t > 0` (Montgomery 1988); the Epstein zeta function `Σ Q_τ(c, d)^{−s}` is smallest at `ρ` for every real `s > 1` (Rankin, Cassels, Ennola, Diananda); and `(Im τ)⁶\|Δ(τ)\| ≤ (Im ρ)⁶\|Δ(ρ)\|`. The proof keeps Montgomery's reduction to the fundamental domain and replaces his two monotonicity lemmas by a lattice inequality at `ρ`, in which the six units of `ℤ[ρ]` cancel the linear terms, Conway's topograph relation near `ρ + 1`, and a cover of the rest by 85 boxes, each one rational inequality. The last statement follows by TauCeti's form of Kronecker's limit formula. | [`Challenge.lean`](tau-track/TauTrack/HexagonalMinimum/Challenge.lean) |
| [Lerch's formula](tau-track/TauTrack/LerchFormula) | For `a ∈ (0, 1]`, Mathlib's Hurwitz zeta function satisfies `∂ₛζ(0, a) = log Γ(a) − ½ log 2π`. The proof writes `ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1)∫₀^∞ P(t)(t + a)^{−s−2} dt` for `Re s > −1`, with `P(t) = (fract t − fract t²)/2`, by the fundamental theorem of calculus on each `[n, n + 1]`; at `s = 0` the integral is Stieltjes's form of Stirling's remainder for `log Γ(a)` (TauCeti). | [`Challenge.lean`](tau-track/TauTrack/LerchFormula/Challenge.lean) |
| [Li's 1997 derivative criterion and generalized Li's criterion for RH and GRH](tau-track/TauTrack/LiCriterionGRH) | For `ξ(s) = s(s − 1)Λ₀(s) + 1` and `ξ_χ(s) = N^{s/2}Λ(s, χ)` of every primitive Dirichlet character `χ ≠ 1` (real or complex): the nontrivial zeros are unbounded, the multiplicity-weighted Li series `λ_n(f) = Σ_ρ m_ρ Re(1 − (1 − 1/ρ)^n)` converges for every `n ≥ 0`, and equals Xian-Jin Li's 1997 derivative formula `(1/(n − 1)!) (d^n/dx^n)|_{x=1} [x^{n−1} log Re(ξ(x))]` for `ζ` and `Re((1/(n − 1)!) (d^n/ds^n)|_{s=1} [s^{n−1} log(ξ_χ(s)/ξ_χ(1))])` for primitive `χ ≠ 1`. `RiemannHypothesis` holds iff `λ_n(ξ) > 0` for all `n ≥ 1`, iff the distinct-zero sums are positive, iff the real derivative formula is positive; `DirichletGRH χ` holds iff `λ_n(ξ_χ) > 0` iff the complex derivative formula is positive; and global GRH holds iff the derivative positivity holds for `ζ` and every primitive `χ ≠ 1`. | [`Challenge.lean`](tau-track/TauTrack/LiCriterionGRH/Challenge.lean) |
| [Barner–Weil positivity for RH, Dirichlet GRH, and Dedekind ERH](tau-track/TauTrack/WeilPositivityGRH) | Unconditional equivalence between the Riemann Hypothesis (for `ζ`), the Generalized Riemann Hypothesis (for every primitive Dirichlet character `χ ≠ 1` mod `N`, and globally across all moduli and characters), and the Extended Riemann Hypothesis (for the Dedekind zeta function `ζ_K` of every number field `K`), and positivity of Weil's explicit-formula quadratic functional written in Barner's real-space form. Also establishes unconditional analytic continuation of Mathlib's `NumberField.dedekindZeta K` to `ℂ \ {1}`, and includes pure `ℝ`-valued pole-annihilated criteria for `ζ` and `ζ_K`. The proofs (in [`ExplicitFormula/`](tau-track/TauTrack/ExplicitFormula)) derive Weil's explicit formulas from TauCeti's first Riesz formulas by integration by parts with `D² − 1/4`, match the archimedean terms to Barner's real-space integrals via Gauss's digamma series, and prove the converse by annihilating off-line zeros of maximal distance from `Re s = 1/2`. | [`Challenge.lean`](tau-track/TauTrack/WeilPositivityGRH/Challenge.lean) |
| [Odlyzko–Poitou discriminant lower bounds and unramified towers](tau-track/TauTrack/OdlyzkoPoitou) | For every `ε > 0`, there is a universal constant `C` such that every number field `K` of signature `(r₁, r₂)` satisfies unconditionally `r₁(log(4π) + γ + 1 − ε) + 2r₂(log(4π) + γ − ε) − C ≤ log \|d_K\|`, giving asymptotic root-discriminant lower bounds `4π e^{1+γ} ≈ 60.84` (totally real) and `4π e^γ ≈ 22.38` (general), with uniform degree bounds below those thresholds (including concrete thresholds `20` and `56`). Under `DedekindERH K`, the constants sharpen to `8π e^{γ+π/2} ≈ 215.33` and `8π e^γ ≈ 44.76`. Root discriminant is invariant in extensions unramified at all finite primes, so any ascending chain of finite unramified extensions over a field with `\|d_K\|^{1/n} < 4π e^γ` (or totally real with `< 4π e^{1+γ}`) terminates in finitely many steps. The proofs apply Barner's real-space explicit formula for `ζ_K` to a smooth compactly supported autocorrelation family divided by `cosh(x/2)`, proved unconditionally nonnegative on the open critical strip via a one-pole contour shift for `sech`. | [`Challenge.lean`](tau-track/TauTrack/OdlyzkoPoitou/Challenge.lean) |
| [The Serre derivative of `Δ`, and `D` as a Lie derivative on `ℂ[E₂, E₄, E₆]`](tau-track/TauTrack/SerreDerivative) | With `D = (2πi)⁻¹ d/dz` and `∂_k = D − (k/12)E₂`: `∂₁₂ Δ = 0`, `D Δ = E₂ · Δ`, and on any polynomial `P(E₂, E₄, E₆)` the operator `D` coincides with the derivation `X₀ ↦ (X₀² − X₁)/12`, `X₁ ↦ (X₀X₁ − X₂)/3`, `X₂ ↦ (X₀X₂ − X₁²)/2` (Ramanujan's vector field on `ℂ³`). | [`Challenge.lean`](tau-track/TauTrack/SerreDerivative/Challenge.lean) |
| [Tunnell's congruent-number criterion (`n ≡ 3 mod 8`) and explicit quaternary theta and Gram-count identities at levels 32 and 37](tau-track/TauTrack/TunnellBochererBSD) | For `E_n : y² = x³ − n² x` (`n ≥ 1`), every torsion point of `E_n(ℚ)` is 2-torsion and `n` is a congruent number iff `rank E_n(ℚ) ≠ 0`; Fermat's `u⁴ − v⁴ ≠ w²`, `¬ IsCongruentNumber 1`, `rank E₁(ℚ) = 0`, `L(E₁, 1) ≠ 0`, and the BSD rank clause for `E₁ : y² = x³ − x` hold unconditionally. For every squarefree `n ≡ 3 (mod 8)`, `(congruentCurve n).LSeries` extends to an entire function `F_n` satisfying `(√n · F_n(1))/(√3 · F_3(1)) = (2 · #{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n})²/16`, so `F_n(1) = 0 ↔ #{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}` unconditionally (`F_n(1) ≠ 0` at `n = 3, 11, 19`; `219` is a congruent number with positive Mordell–Weil rank and `F_{219}(1) = 0`), and `IsCongruentNumber n` is equivalent to that ternary equality assuming only the BSD rank clause on `E_n`. For the explicit all-genera quaternary theta combination `yoshida32 = (Θ_{R₁} − 3Θ_{R₂} + 2Θ_{I₁₂})/6` built from the Pizer orders `R₁, R₂` of reduced discriminant `32` (index `16` in the Hurwitz maximal order) and their connecting ideal `I₁₂`: `yoshida32` vanishes in genera `0` and `1`, satisfies the boundary pinch limit in every degree (giving `0` in genus `2`), is non-zero on `ℍ₂`, and its principal genus-2 Gram count satisfies `(√n · F_n(1))/(√3 · F_3(1)) = yoshidaCoeff32(principalMatRed(−n))²/4`; for the explicit level-`37` Gram-count difference `yoshidaCoeff37a`, the automorphism-weighted sum over all Gauss-reduced positive-definite even `2 × 2` matrices (counting imprimitive as well as primitive forms) vanishes for every `D < 0` (forcing principal vanishing whenever that full reduced set is a singleton, plus nine separately proved Heegner discriminants), while explicit character-weighted sums evaluate to `2` at `D = −15` and `3/2` at `D = −23`. | [`Challenge.lean`](tau-track/TauTrack/TunnellBochererBSD/Challenge.lean) |
| [Birch–Stephens functional equation, analytic rank parity, and congruent numbers across all squarefree twists](tau-track/TauTrack/BirchStephensCongruent) | Constructs explicit weight-2 Dedekind eta cusp forms `f₃₂(z) = η(4z)²η(8z)²` on `Γ₀(32)` and `f₆₄(z) = η(8z)⁸/(η(4z)²η(16z)²) = e^{-πi/4} f₃₂(z + 1/8)` on `Γ₀(64)` whose Mathlib `ModularForm.L` functions continue `E₁` and `E₂`, satisfy `Λ(f_N, 2 − s) = N^{s−1} Λ(f_N, s)`, have strictly positive real central values `L(f₃₂, 1), L(f₆₄, 1) > 0`, and are real on `Re s = 1`. Proves for **every** squarefree `n ≥ 1` across all six squarefree residue classes mod `8` that `E_n : y² = x³ − n² x` admits an entire continuation `F` and entire completion `Λ(s) = N_n^{s/2} (2π)^{-s} Γ(s) F(s)` (`N_n = 32 n²` odd, `16 n²` even) satisfying `Λ(2 − s) = birchStephensSign n · Λ(s)` (`−1` for `n ≡ 5, 6, 7 mod 8`, `+1` for `n ≡ 1, 2, 3 mod 8`) and `Λ(s̄) = conj(Λ s)`, giving unconditional analytic rank parity `(-1)^{ord_{s=1} F} = birchStephensSign n` (forcing odd analytic rank and `F(1) = 0` for `n ≡ 5, 6, 7 mod 8`, and even analytic rank for `n ≡ 1, 2, 3 mod 8`). Classifies `n ∈ {1, 2, 3, 5, 6, 7}` unconditionally — including `¬ IsCongruentNumber n`, Mordell–Weil rank `0`, and unconditional `BSDRankClause` for `E₁, E₂, E₃` — deduces odd Mordell–Weil rank and congruence for all squarefree `n ≡ 5, 6, 7 (mod 8)` (and even rank for `n ≡ 1, 2, 3 mod 8`) from `BSDRankClause` alone, and establishes Tunnell's ternary quadratic-form criterion unconditionally for central vanishing and under `BSDRankClause` for congruence across all squarefree `n ≡ 3, 5, 6, 7 (mod 8)`. | [`Challenge.lean`](tau-track/TauTrack/BirchStephensCongruent/Challenge.lean) |

### Classical provenance, proof routes, and explicit identities

Each result's `formalization.yaml` records its sources and whether each source was consulted
directly or cited from memory. Across the twenty `tau-track/` entries:

- **Classical and established literature results (the first eighteen entries, `BirchStephensCongruent`,
  and the classical core of `TunnellBochererBSD`).**
  - The level-11 newform, Ramanujan's `τ` and Serre derivative / Ramanujan vector field (Ramanujan
    1916), Siegel theta series and symplectic generation (Siegel 1939), Ramanujan's critical
    `L`-value ratios, and the twelve characters of `SL(2, ℤ)` are classical modular-form theory.
  - For the early December 2026 entries: analytic continuation and functional equations of Hecke
    characters are Hecke's (1918, 1920) with root numbers from Tate's thesis (1950), proved here
    through Shimura's Rankin–Selberg unfolding (1976) of a CM theta series against an eta quotient
    (Newman 1957, 1959; Ligozat 1975). The local factors of the genus-2 singular series are
    Kaufhold's (1959), Maass's (1971), and Cohen's (1975), re-derived here by counting points on
    the Plücker cone `bc = x²` via the Veronese map modulo `p` and two lattice moves with Hensel
    lifting. The quadratic-twist rank formula is classical (Silverman, *The Arithmetic of Elliptic
    Curves*, Ch. X), with rank 0 of `y² = x³ − x` (Fermat) and `y² = x³ − 432` (Euler) proved by
    complete 2-descents written for this work.
  - For the 8 December 2026 entries: Montgomery's minimum of theta (1988) and the Epstein zeta
    minimum (Rankin 1953, Cassels 1959, Ennola and Diananda 1964) are proved here by keeping
    Montgomery's fundamental-domain reduction and replacing his two triple-product monotonicity
    lemmas with a lattice inequality at `ρ`, Conway's topograph near `ρ + 1`, and an 85-box rational
    cover. Lerch's formula (1894) is proved here via the periodic kernel of Stirling's remainder
    shared by `ζ(s, a)` and `log Γ(a)`.
  - For the 10 December 2026 entries: Li's criterion and derivative formula are Xian-Jin Li's
    (1997), extended by Bombieri–Lagarias (1999) and Lagarias (2007), proved here via Hadamard
    partial-fraction factorization, simultaneous Dirichlet approximation on the maximizing zero
    set, and the Leibniz rule. Weil's explicit formula and positivity criterion are Weil's (1952) in
    Barner's real-space form (1981), established here uniformly across `ζ`, primitive Dirichlet
    `L`-functions, and Dedekind `ζ_K`; the analytic discriminant lower bounds and unramified-tower
    finiteness are Odlyzko's (1975, 1976) and Poitou's (1977) (with Serre's ERH constants), derived
    from that same Barner real-space explicit formula via a contour-shifted `sech` kernel.
  - Within **`TunnellBochererBSD`** (12–13 December 2026), the classical results are: the 2-torsion
    and Mordell–Weil rank equivalence for `E_n`, Fermat's fourth-power descent and unconditional
    rank-0 BSD for `E₁`, entire analytic continuation of `L(E_n, s)`, Waldspurger's (1981) and
    Tunnell's (1983) unconditional central `L`-value ratio and congruent-number criterion for
    squarefree `n ≡ 3 (mod 8)`, and the evaluations at `n = 3, 11, 19, 219`. Rather than going
    through half-integral weight Shimura–Waldspurger lifts, the proof here adapts Gross's
    definite-quaternion height-pairing and Rankin–Selberg trace method (1987) from prime levels to
    composite level `N = 32` across all negative fundamental discriminants `D = −n` (using the two
    Pizer orders `R₁, R₂` of reduced discriminant `32` and index `16` in the Hurwitz maximal order,
    together with a self-contained Dirichlet–Gauss–Seeber `3 × 3` unimodular reduction for
    `r₃(n) ≠ 0` at `n ≡ 3 mod 8`).
  - Within **`BirchStephensCongruent`** (13–14 December 2026), all results are classical: the
    Birch–Stephens (1966) functional-equation sign and BSD parity consequences on `E_n`, the
    Atkin–Li (1978) Fricke twist sign, Fermat's descents for `n = 1, 2` and 2-descent for `n = 3`,
    and Tunnell's (1983) criterion across `n ≡ 3, 5, 6, 7 (mod 8)`. Rather than Hecke
    Grössencharacter Gauss sums, the proof constructs the explicit weight-2 eta cusp forms `f₃₂`
    and `f₆₄ = e^{-πi/4} f₃₂(z + 1/8)` and twists them by a general level-`N` weight-`2` Atkin–Li
    Fricke theorem (`GrossZagier/AtkinLiTwist.lean`), combined with 2-adic additive-reduction
    modularity for `E_{2m}` and the composite-level `N = 32` Gross central-value input at
    `n ≡ 3 (mod 8)`.
- **Explicit quaternary identities in `TunnellBochererBSD` (Yoshida 1980 and Böcherer 1986 as
  background; prior published status unknown).**
  - **Level-32 explicit theta combination and principal Gram-count identity (`yoshida32`,
    `yoshidaCoeff32`):** motivated by Yoshida's (1980) genus-2 quaternion theta construction and
    Böcherer's (1986) central-value conjecture as background, the selected declaration proves
    vanishing in genera `0` and `1`, the boundary pinch limit in every degree, non-vanishing on
    `ℍ₂`, and the exact identity
    `(√n · F_n(1)) / (√3 · F_3(1)) = yoshidaCoeff32(principalMatRed(−n))² / 4` for the explicit
    Gram matrices `gram32R1`, `gram32R2`, `gram32I12` across all squarefree `n ≡ 3 (mod 8)`. While
    the general Yoshida–Böcherer correspondence is classical background, we do not know of a prior
    published statement of this specific explicit Gram-matrix identity.
  - **Level-37 explicit Gram-count cancellation and character-weighted evaluations
    (`yoshidaCoeff37a`):** motivated by Yoshida (1980) and Böcherer (1986) as background, the
    selected declaration proves universal vanishing of the automorphism-weighted sum of
    `(r_C^{(2)} − r_D^{(2)})/2` over all Gauss-reduced positive-definite even `2 × 2` matrices
    (counting imprimitive as well as primitive forms) for every `D < 0` via an explicit signed
    permutation on the six-dimensional Klein quadric (`Λ² ℤ⁴`), together with the singleton
    reduced-set implication, nine separately proved Heegner cases, and the exact evaluations `2`
    (`D = −15`) and `3/2` (`D = −23`). Whether this explicit Klein-quadric cancellation proof or
    these exact closed-form identities for `gram37C` and `gram37D` have been stated previously in
    the literature is unknown to the author.

Check them with `cd tau-track && lake exe cache get && ./check.sh`.
`check.sh` skips the comparator for a result that carries a `CI-SKIP` file, because its kernel
replay needs more memory than a CI runner has; the file says why. The Ramanujan `L`-values result
is such a result: check it locally with `lake comparator --config=TauTrack/RamanujanLValues/comparator.json`.

## The library behind them

`tau-track/TauTrack/` holds 847 modules in 73 folders named by subject
(268,908 lines). The twenty results above are the entries that carry a
`Challenge.lean`; the rest is stated and proved in the same package without that packaging. Each module's
docstring says what it proves, its sources and the batch of work it came from.

- [`docs/README.md`](docs/README.md): the front page of the documentation.
- [`docs/overview/index.html`](docs/overview/index.html): one page with diagrams: the themes and how they
  connect, every result with its grade, which folder imports which, a timeline, and what is recorded as open.
- [`docs/RESULTS.md`](docs/RESULTS.md): every headline statement in words, with its Lean name, its file and its
  grade (proved in Lean; proved in Lean from a named input; checked by a script; argued by hand).
- [`docs/INPUTS.md`](docs/INPUTS.md): the named inputs of the conditional theorems.
  [`docs/AXIOMS.md`](docs/AXIOMS.md): the axioms every declaration depends on.
- [`docs/batches/`](docs/batches/README.md): the progress logs, packages and sources of the batches of work, and [`docs/ROADMAP.md`](docs/ROADMAP.md).
- [`scripts/README.md`](scripts/README.md): the numerical scripts, with what each checks.

Build it with `cd tau-track && lake exe cache get && lake build`; `lake env lean TauTrack.lean` checks the root
file, which imports every module. A few modules need 8 to 10 GB of memory and the root file about 16 GB;
`scripts/build_tau_track.sh` builds under a memory limit.

## Check it

```bash
lake exe cache get
scripts/check.sh      # build, Comparator on every result (needs bubblewrap), metadata check
```

The same check runs on GitHub on every push. A result passes when its `Solution.lean` proves
exactly the statements in its `Challenge.lean` using only the three standard axioms, and its
`formalization.yaml` matches the v0.4 schema and Palomar's rules for sources.

## Layout

```
MorleySmithFormal/<Result>/Challenge.lean      the statement only (with sorry)
MorleySmithFormal/<Result>/Solution.lean       the statement again, proved
MorleySmithFormal/<Result>/Basic.lean          definitions and proofs
MorleySmithFormal/<Result>/comparator.json     which theorems the Comparator checks
MorleySmithFormal/<Result>/formalization.yaml  sources, scope, AI use
scripts/check.sh                               build + Comparator + metadata check
tau-track/                                     a second Lake package, same layout, with TauCeti
```

## How AI was used

The questions, architectural choices, and research direction in this work are Richard Morley-Smith's:
the links between areas of mathematics to look for, and the choices of what to pursue. AI assistants
— **Claude** (Anthropic, through Claude Code) and **Gemini** (Google DeepMind, through Antigravity)
— helped locate relevant theorems in the literature, design formal statements, and author Lean
proofs and documentation under the author's direction. Each result's `formalization.yaml` records
which models were used, what they did for that result, and which sources were consulted directly
versus cited from memory.

Checking the results does not rely on trusting the AI. Every proof is verified by the Lean
kernel against Mathlib, and the Comparator checks that each proof establishes exactly the
statement in its `Challenge.lean` using only Lean's three standard axioms. One result,
the relations between values of Ramanujan's `L`-function, needs more memory for this check than a CI
runner has and is checked locally (see above). A check of statement fidelity (does each formal
statement say what its description says) was made in November 2026; its findings are in the commit
history.

## Cite and licence

Cite with the metadata in [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button). Every
release is archived on Zenodo: [10.5281/zenodo.24966373](https://doi.org/10.5281/zenodo.24966373) (all versions;
`v1.0.0` is [10.5281/zenodo.24966374](https://doi.org/10.5281/zenodo.24966374)). Apache-2.0: see [`LICENSE`](LICENSE).
