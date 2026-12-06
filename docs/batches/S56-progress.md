# S56 progress: the lattice-point path

Plan: the unpublished plan of S56. Lean: the S56 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`).

## The author's directions

27 Nov 2026 (evening, after S54's level-27 results), in order:

- Whether the results will soon be ready for a Palomar entry.
- Whether such an entry would hold the interest of the community.
- The aim is a result to lead with in any exchange with the community. What more can the method show, it being a
  different path that may lead to different places?
- The list given in answer (the four directions and the limit, the unpublished plan of S56) is to be recorded as stated, as
  the roadmap and target, and written as a brief for the work that follows.

27 Nov 2026 (evening), after the blackboard pictures of the lattice points (`α + ᾱ = a_p` on the
circle of radius `√p`; the six eigenvalues on `H²(E × E)` with the four curves at 1):

- What the picture becomes when all four curves are included.
- To draw it as a spiral, with the four curves intertwining; and, since each lattice point corresponds to a Fourier
  coefficient, to draw it as a vector field.
- Since the picture is a circle carrying a vector field, to expand it in moments, each lattice point contributing;
  and to twist the picture, placing it under a relative action given by the lattice.

Readings of these directions (to be checked against the author's meaning):

- **Spiral.** Multiplication by `α` is a rotation by `θ` and a scaling by `√p`; its orbit `1, α, α², …` is a
  logarithmic spiral, and `ᾱ` gives the mirror spiral. Ring `n` carries the products `αʲᾱⁿ⁻ʲ`, the eigenvalues on
  `H¹(E)^{⊗n}`; the two families of strands cross on the positive real axis exactly at `j = n/2`, with multiplicity
  `C(n, n/2)`: the Hodge classes. The ladder of S56 is this spiral.
- **Vector field and moments.** The weight `αᵏ` is the vector field `z ↦ zᵏ` sampled on the lattice. Summed over
  the circle of radius `√N` it is `N^{k/2}·Σ e^{ikθ}`: the `k`-th Fourier coefficient (trigonometric moment) of the
  angles of the lattice points on that circle. So the ladder of forms is the Fourier expansion, in the angle, of the
  lattice's points; the `q`-expansion is the expansion in the radius. Term corrected: a lattice point is a term of a
  Fourier coefficient; the coefficient at `N` is the sum over the circle.
- **Twisting by the lattice.** Read as: the lattice acts on itself by multiplication (complex multiplication). The
  six units rotate by 60°, and `1 + 3ℤ[ω]` is one representative per orbit of that rotation
  (`(ℤ[ω]/3)^× ≅ μ₆`): that choice is the twist (Hecke's Grössencharacter). Multiplication by `α` is Frobenius
  itself. "Relative action" is not a standard term; the meaning intended is to be confirmed.
- **Lead.** Equidistribution of the angles is the vanishing of every non-zero moment on average (Weyl), which is
  non-vanishing of `L(ψᵏ, s)` on `Re s = 1`; the corpus has Hecke non-vanishing on `Re s ≥ 1`. Candidate rung for
  stage 1 or a new stage: the two-variable object `Σ_α q^{N(α)}e^{ik·arg α}` (radius and angle together).

27 Nov 2026 (evening), on whether the relative action is the lattice multiplying itself: the action meant is a
shear (a shear force), or a transformation of that kind. The pictures are to be saved, with the equations of the
curves written out, so that they can be kept and recalled exactly.

Done: `docs/figures/s56_lattice_blackboard.html` (the three pictures, standalone) and `docs/batches/S56-pictures.md` (the
equations, graded). The shear is read as `τ ↦ τ + b`: a fractional shear multiplies the term of a point of norm
`N` by `e^{2πi·bN}`, a twist by a character (`S56-pictures.md` §5, `[hand]`). This replaces the reading "the
lattice multiplying itself" above, which was a guess.

27 Nov 2026 (evening): the picture has a continuation, and the argument rests on it. What comes next; where
Riemann's zeta function, which is proved to encode where the primes are, fits in this picture; and whether the
symmetry of the four curves, which is the right one, implies a continuation.

Answer (grades as marked):

- **Where zeta is.** A point pinned at 1 at every prime is an Euler factor `(1 − p·p^{−s})^{−1}`, a factor
  `ζ(s − 1)`. So `L(H²(E_ρ × E_ρ), s) = ζ(s − 1)³·L(s − 1, χ₋₃)·L(ψ², s)`: the four curves are three zetas and one
  Dirichlet `L`-function. `[script]` at `i` (`s54_cm_ladder.py`); `[hand]` at `ρ`; the prime-by-prime statement is
  `[Lean]` (`kunnethTrace_curve27`). Tate's conjecture reads: the order of the pole at `s = 2` is the number of curves.
- **Zeta is also ring 0.** The moment `k = 0` (count of lattice points) has Dirichlet series `6ζ(s)L(s, χ₋₃)`, the
  zeta function of `ℚ(ω)` (S56 stage 4).
- **Continuation.** Each rung `k` has `L(ψᵏ, s) = Σ M_k(N)N^{−s}`. Hecke (1918–20): it continues to the plane with
  `s ↔ k + 1 − s`. In the picture, locally: `α ↦ p/α = ᾱ`, inversion in the circle of radius `√p`, which swaps the
  two families of strands. Globally: the inversion `τ ↦ −1/τ` of the theta series (Poisson summation on the
  lattice). With the author's shear `τ ↦ τ + b` these generate the modular group.
- **What it would say about primes.** `ζ` locates the primes; `L(ψᵏ, s)` locates the angles of the lattice points
  above them. No zero on `Re s = 1 + k/2` gives equidistribution of the angles (Hecke); the Riemann hypothesis for
  `L(ψᵏ)` would give the square-root error. The certified proof of 20 Nov 2026 covers Dirichlet `L`-functions, not
  these.
- **Next, proposed:** stage 4 (ring 0 = Dedekind zeta), then a new stage "the `L`-function of a rung":
  `L(ψᵏ, s)` as the Mellin transform of `F_k`, the functional equation from the inversion, search TauCeti first.

28 Nov 2026 (just after midnight), on the proposal to add "the `L`-function of a rung": it is to be added; the
author reads it as the same picture seen from one level further out.

Added as stage 4(c)–(g) in the unpublished plan of S56 and the steps table (numbered inside stage 4 so that
no existing row changes number).

28 Nov 2026, after `rung_four` and `rungI_two`, on the choice between rungs 5, 6 at `ρ` and rung 4 at `i`: rung 4
at `i` first, then rungs 5 and 6 at `ρ` to be attempted; after that, an account of all six rungs and the methods
behind them, of the identities obtained on the way and how they link to the other batches and their aims, and of
what the ladder makes reachable.

28 Nov 2026 (later): the identities of the ladder are wanted as links, stated generally enough to be
carried into the Siegel and Hodge work. The cubic system at `ρ` and the eight-square form at `i` are to be
completed; then the work done since the last public push is to be tidied, named, documented and staged for the
public formal repository, with a visual overview page (the brief of the tidying).

Recorded with the directions of 27 Nov 2026: the two closing edges are classical (the CM case of modularity);
an entry needs a Mathlib-only challenge statement, checked sources, a review by an independent reader and a timed
comparator; Palomar's render stage was failing for every `tau-track` entry as of 18 Nov 2026 and has not been
rechecked.

## Steps

| stage | what | status |
|---|---|---|
| 0 | calibration script: `F_k` for `k ≤ 6` at both tori, product formulas, `Hᵏ(Eᵏ)` traces | done `[script]` at `ρ` and at `i` (`s56_ladder.py`); product formulas at `i` searched 28 Nov (`s56_rung_four.py`, check (i)) |
| 1(a) | `α³` at `ρ` | done `[Lean]` as the case `k = 3` of 1(b); `F₃ = η(3z)⁸` is `[script]` |
| 1(b) | every `k` at `ρ`: `c_k(p) = πᵏ + π̄ᵏ`, recurrence | done `[Lean]` (`LatticeLadder/AtRho.lean`: `rung_prime`, `rung_frobenius`, `pow_eq_rungs`) |
| 1(c) | product formulas for the rungs at `ρ` | `k = 2, 3, 4` `[Lean]` (`rung_three`: `F₃ = η(3z)⁸`; `rung_four`: `F₄ = F₁·a³`); `k = 5`: reduced to an explicit second bracket `[Lean]` (`coeff_quinticSeries`), closed form `[script]`; `k = 6` `[script]`; missing lemmas listed in the entry of 28 Nov, fourth |
| 2 | the ladder at `i` in the lattice-series language | done `[Lean]` (`LatticeLadder/AtI.lean`: `rungI_one`, `rungI_two` at every `N`, `rungI_frobenius` for every `k`); `rungI_three`, `rungI_four_eq` at every `N` `[Lean]` (Eisenstein forms; `LatticeLadder/AtIRungsThreeFour.lean`, `LatticeLadder/AtIRungFour.lean`); eta-quotient forms for `k = 4, …, 8` `[script]` |
| 3 | the Hodge reading on `Eⁿ` against the S51/S52 counts | open |
| 4(a) | lattice counts `6Σχ₋₃(d)`, `4Σχ₋₄(d)` | done `[Lean]` (`card_hex`, `card_hex_kronecker`, `card_two_squares`, `card_two_squares_chi`; `docs/batches/S54-progress.md`) |
| 4(b) | `Σ r(N)N^{−s} = 6ζ(s)L(s, χ₋₃)` | open |
| 4(c) | Euler factors of `L(H²(E × E))`: three zetas, one Dirichlet `L`, and `L(ψ²)`, at `ρ` and `i` | open |
| 4(d) | `L(ψᵏ, s)` as the Dirichlet series of the moments; Euler product | open |
| 4(e) | continuation and functional equation `s ↔ k + 1 − s` from the inversion | open |
| 4(f) | the local symmetry `α ↦ p/α`; the shear `τ ↦ τ + b` as a twist | open |
| 4(g) | equidistribution of the angles: statement and lead | open |
| 5 | levels 36, 64, 144; the uniform statement | open |
| 6(a) | BSD for 27a3 stated, modularity and rank discharged | open |
| 6(b) | `L(E, 1)/Ω` from the lattice sum (sheet, then attempt) | open |
| 6(c) | torsion, Tamagawa numbers, period; inputs remaining | open |
| 7 | package, Palomar entry prepared (not submitted), dictionary, roadmap | open |

## Ledger (implications of each result, with status)

Empty.

## Entries

### 28 Nov 2026, first entry: stage 4(a) recorded, the rungs at `ρ` for every `k`, product formulas to `k = 6` by script

**Stage 4(a), done 27 Nov** at the author's direction: the hexagonal count to be proved by our bijections, then
linked to the Kronecker symbol, then the count at `i`. Account: `docs/batches/S54-progress.md`, sections "The
hexagonal count by the pentagonal numbers" and "The count at `i`". Lean in the S54 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`): `LatticeCounts/HexagonalCount.lean`,
`LatticeCounts/LambertChi3.lean`, `LatticeCounts/HexagonalKronecker.lean`, `LatticeCounts/LambertChi4.lean`, `LatticeCounts/TwoSquares.lean`.

**Stages 0 (at `ρ`), 1(a), 1(b).** `[Lean]` `tau-track/TauTrack/LatticeLadder/AtRho.lean`, standard axioms, no named input.
`[script]` `scripts/numerics/s56_ladder.py`.

- **The rung.** A lattice point `α = (A + B√−27)/2 ∈ 1 + 3ℤ[ω]` has trace `A` and norm `N`. `tr k A N` is
  `αᵏ + ᾱᵏ` as an integer polynomial in `A` and `N`: `t₀ = 2`, `t₁ = A`, `t_{k+2} = A·t_{k+1} − N·t_k`
  (`tr_eq_pow`). `rung k N = Σ t_k(A, N)` over the points of norm `N`, which is `2·[q^N]F_k` for
  `F_k = Σ_α αᵏ q^{N(α)}`.
- **`rung_one`, `rung_two`**: `F₁` is the curve `η(3z)²η(9z)²` and `F₂` is the surface form
  `η(3z)²η(9z)²·Θ_hex(3z)` (S54).
- **`rung_prime`**: at a prime `p` with `4p = a² + 27d²`, `a ≡ 2 (mod 3)`: `rung k p = 2·t_k(a, p)`, for every `k`.
  `rung_of_mod_three`: every rung vanishes off `N ≡ 1 (mod 3)`.
- **`rung_frobenius`**: for a prime `p ≡ 1 (mod 3)` there is `π ∈ ℂ` with `π + π̄ = a_p(E_ρ)`, `π·π̄ = p`, and
  `[q^p]F_k = πᵏ + π̄ᵏ` for every `k`. The lattice point is the Frobenius eigenvalue; the `k`-th rung reads its
  `k`-th power.
- **`pow_eq_rungs`** (the Hodge reading in integers): for any trace `a` and norm `p`,
  `aᵏ = Σ_{2j < k} C(k, j)·pʲ·t_{k−2j}(a, p) + [k even]·C(k, k/2)·p^{k/2}`.
  The left side is the trace of Frobenius on `H¹(E)^{⊗k}` (Künneth, `[hand]`). On the right, the last term is
  `C(k, k/2)` classes with eigenvalue `p^{k/2}` (the classes of Hodge type `(k/2, k/2)` in the tensor power), and
  the rest is the rungs `k − 2j`, each `C(k, j)` times, Tate-twisted by `pʲ`. At `k = 2`: `a² = t₂ + 2p`, the
  S54 statement. This is the author's spiral: the strands `αʲᾱ^{k−j}` meet on the real axis exactly at `2j = k`.

**Stage 1(c), found by script, not proved** (`s56_ladder.py`, check (4), to `q⁴⁰⁰`). With `x = q³`,
`a = Θ_hex(x)`, `b = P(x)³/P(x³)` (the Borweins' cubic theta functions `a`, `b`), `F₁ = q·P(x)²P(x³)²`:

| `k` | `F_k` |
|---|---|
| 2 | `F₁·a` `[Lean]` |
| 3 | `F₁·b² = q·P(x)⁸ = η(3z)⁸` |
| 4 | `F₁·a³` |
| 5 | `F₁·a·(2b³ − a³)` |
| 6 | `F₁·b²·(3a³ − 2b³)` |

Every rung up to 6 is the curve times a polynomial in `a` and `b`. `F₃ = η(3z)⁸` is the theta series of the
hexagonal lattice with a cubic weight (Macdonald's identity for `A₂` is the classical name for `η⁸` as such a sum;
not checked against a source). No proof here: the product `P⁸` is not a product of two plane series with linear
weights, so the method of S54 does not apply as it stands.

### 28 Nov 2026, second entry: `F₃ = η(3z)⁸` at `ρ`, the ladder at `i`

Direction (paraphrase): the ladder at `i`, and the proof for `F₃`, either by rewriting it in terms of the other
curves or by an eta-function identity.

**`F₃ = η(3z)⁸`, proved.** `[Lean]` `tau-track/TauTrack/LatticeLadder/AtRhoRungThree.lean`, standard axioms, no named input.
`rung_three`: `rung 3 N = 2·[q^N] q·P(q³)⁸` for every `N`, that is
**`Σ_{α ∈ 1 + 3ℤ[ω]} α³·q^{N(α)} = η(3z)⁸`**. The route is the second of the author's two: an eta identity.

1. **`θ = x·d/dx`** (`thetaD`). On a lattice series it multiplies the weight of a point by its exponent
   (`thetaD_ser`), and it obeys the Leibniz rule (`thetaD_mul`).
2. **The eta identity** (`wronskian`): **`φ·ψ + 4(φ·θψ − θφ·ψ) = 2P⁶`.** The Wronskian of the two theta series of
   weight `1/2` is `η⁶`. Proof by lattice points: on the plane `(t, u)` the left weight is
   `(2u + 1)² − (2t)² = (2u + 1 − 2t)(2u + 1 + 2t)`, a product of two linear forms in the coordinates turned by
   45°; the right side is `2J²`, Jacobi's series squared, the plane `(a, b)` with weight `(−1)^{a+b}ab`. The two
   parity classes of `a + b` are two copies of the plane `(t, u)`, and what is left over, `Σ (2u + 1 − 2t)`,
   cancels under `(t, u) ↦ (−t, −1 − u)`.
3. **The cubic weight** (`twelve_mul_rung_three`, `three_mul_rung_three`). `α³` is the same for `α`, `ωα`, `ω²α`,
   so three times the rung is the sum over the three cosets together: the points `(X + Y√−3)/2` with
   `X ≡ 2 (mod 3)` and `Y` free. There `α³ + ᾱ³ = X(X² − 9Y²)/4 = (X³ − 9XY²)/4`: a cube on one axis, and a
   linear weight on one axis times a square on the other. A square or a cube of the coordinate is `θ` applied to
   the one-variable series. So for the two parity classes
   `3·rung₃ = 2[(3θ + 1)A₁·φ − 9A₁·θφ] − [3θA₂·ψ − 9A₂·θψ − 2A₂·ψ]` coefficient by coefficient.
4. **Leibniz** (`cubic_combination`). With `2A₁ = P²ψ`, `A₂ = P²φ` the terms in `θP` cancel and the right side is
   `3P²·[φψ + 4(φθψ − θφψ)] = 6P⁸`.

So the cubic rung is `P²` (the factor common to `A₁`, `A₂`) times `P⁶` (the Wronskian): `η⁸ = η²·η⁶`, where `η²`
carries the lattice and `η⁶` is what differentiating the two theta series produces. Whether the rungs 4, 5, 6 go
the same way (higher brackets of the same series) is not tried.

**Stage 2, the ladder at `i`.** `[Lean]` `tau-track/TauTrack/LatticeLadder/AtI.lean`, standard axioms.

- Lattice points `α = −m + 2k·i`, `m ≡ 2k − 1 (mod 4)` (the normalisation of `gauss32`), trace `−2m`, norm
  `m² + 4k²`; `gaussFibre`, `rungI k N = Σ t_k(−2m, N)`.
- **`rungI_one`: `F₁ = η(4z)²η(8z)²` at every `N`.** This restates the curve at `i` as a lattice series over
  `ℤ[i]` (S54 had it at the primes and as a finite sum): Jacobi's series times Gauss's
  (`eta32Series_eq_theta`), sorted by the parity of `a + t`, each class one copy of the fibre.
- `rungI_prime`, `rungI_of_mod_four`; **`rungI_frobenius`: for `p ≡ 1 (mod 4)` there is `π` with
  `π + π̄ = a_p(E_i)`, `π·π̄ = p` and `[q^p]F_k = πᵏ + π̄ᵏ` for every `k`.**
- `rungI_two_prime`: `F₂ = η(4z)⁶` at the primes (from S54's `coeff_eta16Series_prime`). At every `N` it is
  `[script]` only.
- `pow_eq_rungs` (the sorting of `a_pᵏ` by rung) is a statement about any trace and norm and applies unchanged.

### 28 Nov 2026, third entry: `F₄ = F₁·a³` at `ρ`, `F₂ = η(4z)⁶` at `i` at every `N`, closed forms at `i` by script

**`F₄ = F₁·a³`, proved.** `[Lean]` `tau-track/TauTrack/LatticeLadder/AtRhoRungFour.lean`, with `LatticeLadder/EulerSigma.lean` and
`LatticeLadder/LambertChi3Square.lean`; standard axioms, no named input. `rung_four`: `rung 4 N = 2·[q^N] eta27CubeSeries`, that is
**`Σ_{α ∈ 1 + 3ℤ[ω]} α⁴·q^{N(α)} = η(3z)²η(9z)²·Θ_hex(3z)³`**. Notation: `x = q³`, `P₃ = P(x³)`, `a = Θ_hex(x)`,
`θ = x·d/dx`, `B(f, g) = f·θg − θf·g`, `A′ = A(x³)`.

1. **The quartic weight** (`rung_four_planes`). For `α = (A + 3B√−3)/2` put `ωα = (X′ + Y′√−3)/2`, so
   `X′ = (A + 9B)/2`, `Y′ = (A − 3B)/2` (the coordinates in which S54 wrote the second rung as `X′Y′`). Then
   `α⁴ + ᾱ⁴ = −X′Y′(X′² − 3Y′²) + (3/2)·AB(A² − 27B²)`, and the last term cancels under `B ↦ −B`. The weight is
   odd in both coordinates of two orthogonal axes: a cube on one axis times a linear weight on the other. So
   **the fourth rung is the bracket of the two series whose product is the second rung**:
   `F₂/q = A₂A₂′ + 4x·A₁A₁′` (S54) and `F₄/q = A₂A₂′ + 6·B(A₂, A₂′) + x·(16·A₁A₁′ + 24·B(A₁, A₁′))`.
2. **The rotation by `ω`** (`hex_rot`, `hex_harmonic`). The sum of `X² − 3Y²` over the points of norm `N` of
   the hexagonal lattice is `0`: the three rotations of a point add to zero. As series:
   `2·B(φ, φ₃) + x·(2·B(ψ, ψ₃) + ψψ₃) = 0`.
3. **The eta identity** (`pent_hex_sq`): **`P·P₃·a² = P·P₃ + 12·(P·θP₃ − P₃·θP)`**, that is
   `a² = 1 + 12·θ log(P(x³)/P(x))`: the Eisenstein series of weight 2 and level 3 is the logarithmic derivative
   of `η(3z)/η(z)`, and it is the square of the hexagonal theta series. It is the count of the lattice
   `ℤ[ω]²` (`12·Σ_{d ∣ N, 3 ∤ d} d` points of norm `N`; the reading as a count is `[hand]`). Proof here:
   - **Euler** (`thetaD_pent`): `θP = −P·Σσ(N)x^N`, from the finite products and Mathlib's pentagonal number
     theorem (`coeff_prod_one_sub_X_pow_eventually_eq`).
   - **The second derivative in `z`** of the finite triple product (`logDeriv2_Q`, `lambert2_finite`,
     `pent_mul_lamSq`): `P·(L² − Σ_{3 ∤ n} xⁿ/(1 − xⁿ)²) = Σ_k (−1)^k k² x^{k(3k−1)/2}`, `L` the Lambert series
     of `χ₋₃`. The first derivative gave `P·L` (27 Nov, the hexagonal count).
   - **The heat equation** (`three_mul_pentD2`): `3k² = 2·k(3k − 1)/2 + k`, so two derivatives in `z` are one
     in `x`: the right side is `(2θP + D)/3`.
   - `Σ_{3 ∤ n} xⁿ/(1 − xⁿ)² = Σσ(N)x^N − Σσ(N)x^{3N}` (`lamTwo_eq`), and `a = 1 + 6L`.
4. **Leibniz** (`quartic_combination`). With `A₂ = P²φ`, `2A₁ = P²ψ`:
   `F₄/q = P²P₃²·a + 12·P·P₃·B(P, P₃)·a = P·P₃·a·(P·P₃ + 12·B(P, P₃)) = P²P₃²·a³`.

So `F₄ = F₂·a²`: the fourth rung is the second times the Eisenstein series of weight 2.

**`F₂ = η(4z)⁶` at `i`, at every `N`.** `[Lean]` `rungI_two` in `LatticeLadder/AtI.lean`. `η(4z)⁶ = q·J(q⁴)²`,
Jacobi's series squared: the plane `(a, b)` with weight `(−1)^{a+b}ab`. The four parity classes of `(a, b)` are
four copies of the lattice points (`(a + b − 1, (a − b)/2)` and its mirror for `a + b` even,
`(±(a − b), (a + b − 1)/2)` for `a + b` odd); the weights add to `m² − 4k² − 2k`, and `Σ k = 0`.

**Closed forms at `i`, found by script, not proved** (`s56_rung_four.py`, check (i), to `y⁶⁰`). With `y = q⁴`,
`F_k = q·G_k(y)`, `U = φ(y)⁴`, `v = φ(−y)²`, and `G₁ = P(y)²P(y²)² = ψ(y)²φ(−y)²`:

| `k` | `G_k/G₁` |
|---|---|
| 2 | `v` `[Lean]` |
| 3 | `2U − v²` |
| 4 | `v³` |
| 5 | `v⁴ + 4Uv² − 4U²` |
| 6 | `v⁵ − 16Uv³ + 16U²v` |
| 7 | `−v⁶ − 2Uv⁴ + 12U²v² − 8U³` |
| 8 | `v⁷ + 64Uv⁵ − 64U²v³` |

`v = φ(−y)²` plays at `i` the part of `a` at `ρ`: `G₂ = G₁·v`, `G₄ = G₁·v³`, as `F₂ = F₁·a`, `F₄ = F₁·a³`.
The proof of `F₄` at `ρ` should carry over line by line (second derivative of the triple product at the
specialisation of `LatticeCounts/LambertChi4.lean`; the rotation is by `i`): not done.

**Rungs 5 and 6 at `ρ`: the route, not walked.** With `c′ = P₃³/P` (`F₀/q`; `F₀ = c(q³)/3` in the Borweins'
notation) every rung so far is `c′` times a polynomial in `a` and `b = P³/P₃`:
`1, b, ab, b³, a³b, ab(2b³ − a³), b³(3a³ − 2b³)` for `k = 0, …, 6`. Two relations by script that the table
implies: `F₅F₀ = 2F₂F₃ − F₁F₄` and `F₆F₀² = 3F₂³ − 2F₃²F₀`. The weights for `k = 5, 6` need brackets of order
2 and 3, which bring the weight-3 and weight-4 Lambert series of level 3. The same machine gives them: the
third and fourth derivatives in `z` of the finite triple product (`logDeriv2_Q` is the second). The third
derivative should give `b³` and `c³` as Lambert series and the Borweins' `a³ = b³ + c³`. Mathlib has the
analytic Ramanujan formula for `E₄` (`Derivative.serreDerivative_E₄`,
`Mathlib/NumberTheory/ModularForms/RamanujanFormula.lean`), not used here.

**Library record (28 Nov 2026).** Octo, two queries ("logarithmic derivative of Euler product … sum of divisors
power series"; "square of theta series of hexagonal lattice equals Eisenstein series weight 2 level 3"), scope
everything (Mathlib database): nearest hits `ModularForm.tsum_logDeriv_eta_q`
(`Mathlib/NumberTheory/ModularForms/DedekindEta.lean:137`, the analytic logarithmic derivative of `η`) and the
level-one `E₄`, `E₆` files; no formal power-series statement of `θP = −P·Σσ(N)x^N` and no level-3 statement.
`grep -rl "logDeriv_eta\|sigma.*pentagonal\|pentagonal.*sigma"` over `.lake/packages/TauCeti`: no file. So
`thetaD_pent` and `pent_hex_sq` are built here on Mathlib's `pentagonalSeries`.

### 28 Nov 2026, fourth entry: Ramanujan's `σ` identity, rungs 3 and 4 at `i`, rung 5 at `ρ` reduced to a bracket

Direction: that of 28 Nov 2026 under "The author's directions" (rung 4 at `i`, then rungs 5 and 6 at `ρ`). The
work was done in three parts in parallel on separate files; each result was checked (forbidden terms,
build, `#print axioms`, script) and committed.

**Ramanujan's identity in the formal ring** (`LatticeLadder/RamanujanSigma.lean`, statement in `LatticeLadder/SigmaThree.lean`).
`ramanujan_sigma : 6·θS = S − 12S² + 5S₃` for `S = Σσ(n)xⁿ`, `S₃ = Σσ₃(n)xⁿ`: Ramanujan's `D E₂ = (E₂² − E₄)/12`
on coefficients. It is Mathlib's analytic theorem (`Derivative.normalizedDerivOfComplex_E₂`, S. Lee) read off through
the q-expansions of `E₂` and `E₄` (`EisensteinSeries.hasSum_qExpansion_E2`, `E_qExpansion_coeff`), termwise
differentiation (`Complex.hasSum_deriv_of_summable_norm`), the Cauchy product and uniqueness of coefficients
(`ModularFormClass.qExpansion_coeff_unique`). Absence of a ready `ℤ`-statement of the convolution
`Σσ(j)σ(n−j)`: grep of Mathlib and TauCeti on 28 Nov 2026 (`sigma 1 … sigma 1`, `sigma_convolution`,
`ramanujan.*sigma`), no hit; octo was not run for this one.

**Why Ramanujan's identity is needed.** A rung is a bracket of one-variable theta series. A first-order bracket
uses `θ` once, so Euler's `θP = −P·S` suffices. A second-order bracket uses `θ²`, hence `θS`, which is Ramanujan's
identity. The quasi-modular terms cancel because the weight `αᵏ` is harmonic.

**Rung 3 at `i`** (`rungI_three`). `F₃ = η(4z)²η(8z)²·𝓔(4z)`, `𝓔 = 1 + 24Σ(σ(n) − 2σ(n/2))xⁿ`, the weight-2
Eisenstein series of level 2. With `f = Σχ(m)m q^{m²} = q·P(q⁸)³` and `g = Σ(−1)^t q^{4t²}` the curve is `f·g`, and
`α³ + ᾱ³ = 2(−m³ + 12mk²)` is the first bracket `θ(fg) − 4f·θg`. By script `𝓔 = 2φ(x)⁴ − φ(−x)⁴`.

**Rung 4 at `i`** (`rungI_four_bracket`, `rungI_four_eq`). The first bracket of `η(4z)³` with itself is zero, so
rung 4 is a second-order bracket: in the coordinates `β = (1 + i)α = a + bi` (`a`, `b` odd), `α⁴ = −β⁴/4`, and with
`Ψ = Σ_{n ≥ 0} x^{n(n+1)/2} = Σ_{k ∈ ℤ} x^{k(2k−1)}`,

`F₄ = q·[Ψ² + 16Ψ·θΨ + 96(θΨ)² − 32Ψ·θ²Ψ](q⁴)`, one bijection `(k, l) ↦ (2k + 2l − 1, k − l)`, no parity classes.

With `Ψ·P = P(x²)²` (`psiT_mul_pent`, from `gaussT_mul_expand` at `−x` and `P(−x)P(x)P(x⁴) = P(x²)³`,
`pent_neg_mul`) and Ramanujan's identity at `x` and `x²`:

`9·F₄ = q·[Ψ²·(2𝓔² + 8E₄(x²) − E₄(x))](q⁴)`, `E₄ = 1 + 240S₃`.

The eta-quotient form of 28 Nov (third), `F₄ = η(4z)¹⁴/η(8z)⁴`, is equivalent to
`2𝓔² + 8E₄(x²) − E₄(x) = 9·P(x)¹⁶/P(x²)⁸`, which is Jacobi's eight-square theorem; `[script]` (J8), not in Lean.

**Rung 5 at `ρ`: reduced, not closed** (`LatticeLadder/AtRhoRungFive.lean`). `hecke_planes` sorts any sum over the fibre onto
the two planes behind `rung_one`; `rung_five_planes` and `coeff_quinticSeries` give
`[xⁿ] quinticSeries = rung 5 (3n + 1)` with `quinticSeries` an explicit combination of `θ^i A₁·θ^j φ(x⁹)` and
`x²·θ^i A₂·θ^j ψ(x⁹)`, `i + j ≤ 2`. By script (`s56_rung_56.py`) `F₅ = F₁·(1 − 30S₃(x) + 270S₃(x³))` with `x = q³`,
that is `F₁·(9E₄(9z) − E₄(3z))/8`, and `a(2b³ − a³) = (9E₄(x³) − E₄(x))/8`. Missing for the closed form:
1. weighted versions of `fibre_three` (the points with `3 ∣ U` no longer cancel; they leave the Wronskian of
   `RungThree` at `x⁹`, the source of terms `x²P₉⁶`);
2. the Leibniz step (a `linear_combination` after 1);
3. one weight-4 identity of level 9, equivalent to the cubic system `a³ = b³ + c³`, `E₄ = a(9a³ − 8b³)`,
   `a(x) = a(x³) + 2c(x³)`; it does not follow from Ramanujan's identity alone (`S₄(Γ₀(9)) ≠ 0`);
4. `a(x) = a(x³) + 2c(x³)` is rung 0, `Σ_{α ≡ 1 (3)} q^{N(α)} = η(9z)³/η(3z)`: not attempted.

**Added in Lean on the way**: `pent_cube_dissect : P³ = P(x³)·a(x³) − 3x·P(x⁹)³`, that is `b(x) = a(x³) − c(x³)`
(Jacobi's series sorted by `k mod 3`, with `pent_mul_thetaHex`). The Borweins' relation, in our lattice language.

**Rung 6 at `ρ`: nothing in Lean.** `α⁶` is fixed by all six units and even in both coordinates, so it is a
third-order bracket of weight-½ series: it needs `θ³`, hence `D E₄ = (E₂E₄ − E₆)/3` in the formal ring (Mathlib has
it analytically, `normalizedDerivOfComplex_E₄`; the transfer is the one done for `E₂`). By script
`F₆ = η(3z)⁸·(b³ + 3c³)`, `b³ = 1 − 9Σ(Σ_{d ∣ N}χ(d)d²)x^N`, `c³ = 27Σ(Σ_{d ∣ N}χ(N/d)d²)x^N`; also
`Σ_{β ∈ ℤ[ω]} β⁶q^{N(β)} = 6q·a(q)·P(q)⁶P(q³)⁶ =: T` and `6F₆(q) = T(q) + 27T(q³)`.

**The pattern** (script at `ρ` for 5, 6; Lean elsewhere): every rung is a lower rung times an Eisenstein series.
At `ρ`: `F₂ = F₁·a`, `F₄ = F₁·a³ = F₂·a²`, `F₅ = F₁·(9E₄(9z) − E₄(3z))/8`, `F₆ = F₃·(b³ + 3c³)`. At `i`:
`F₃ = F₁·𝓔`, `9F₄ = qΨ²·(2𝓔² + 8E₄(2·) − E₄)`. The reason: in product coordinates the moments of a theta series
are polynomials in its logarithmic `z`-derivatives (Lambert series), and a harmonic weight keeps only the modular
combinations.

**Route for what is open** (no wall declared): the eta-quotient forms need "Eisenstein series = eta quotient"
identities of weight 3 and 4: eight squares at `i`; `a³ = b³ + c³` and `E₄ = a(9a³ − 8b³)` at `ρ`. Two routes:
the third and fourth `z`-derivatives of the finite triple product at a point where the first moment is a product;
or the division argument on modular forms (TauCeti `orderAtInfty_etaQuotient_slash`, Mathlib
`ModularForm.eq_const_of_weight_zero`), as in `EtaQuotients/PairEigenform.lean`, then the transfer to coefficients as done
for `E₂`.

### 28 Nov 2026, fifth entry: the cubic system at `ρ`, the eta form of rung 4 at `i`, sums of squares

Direction (paraphrase): complete the cubic system and the eight squares; look for general results that can be
carried into the Siegel and Hodge work. Three proofs were written in parallel on separate files and checked
(forbidden terms, build, `#print axioms`, script) before each commit.

**Three methods that recur** (each is stated generally in the Lean):
1. *One lattice, two coordinate systems.* A harmonic weight summed over the lattice points can be sorted onto two
   planes that differ by a rotation (45° at `i`: `x` odd, `y` even against `a`, `b` odd). Each plane gives a bracket
   of one-variable theta series. Equating them gives a differential identity between theta series with no
   Eisenstein series in the proof. (`LatticeLadder/AtIEtaForm.lean`.)
2. *The norm over the roots of unity.* If `p³ = U − V` with `U` a series in `x³` and `V = x·(series in x³)`, then
   `(p(x)p(ωx)p(ω²x))³ = U³ − V³` (`cube_norm`), and `P(x)P(ωx)P(ω²x)P(x⁹) = P(x³)⁴` (`pent_norm`, any commutative
   ring with `w² + w + 1 = 0`). (`LatticeLadder/CubicSystemNorm.lean`.)
3. *A series fixed by `G(x) = p²·G(xᵖ)` is zero.* Ramanujan's identity gives only differences
   `E₄(x) − p²E₄(xᵖ)`; the dissection relations turn the candidate identity into this functional equation, which
   pins `E₄` itself. (`eq_zero_of_eq_nine_expand`; the same at `p = 2` in `LatticeLadder/EightSquares.lean`.)

**The cubic system at `ρ`** (`LatticeLadder/CubicSystem.lean`; `a = Θ_hex`, `b = P³/P₃`, `c³ = 27x·P₃⁹/P³`; the cubic theta
functions and these identities are the Borweins', Garvan's and Ramanujan's; the route is ours):
- `cubic_identity`: `a³ = b³ + c³`, from `pent_cube_dissect` (`b(x) = a(x³) − c(x³)`) by method 2.
- `hex_dissect`: `a(x) = a(x³) + 2c(x³)`, from the cubic identity at `x` and `x³` and uniqueness of cube roots.
  `two_b`: `2b = 3a(x³) − a(x)`. This is also rung 0: `Σ_{α ≡ 1 (3)} q^{N(α)} = η(9z)³/η(3z)`.
- `thetaD_thetaHex`: `12·θa = a·E₂ + 3a³ − 4b³`.
- `eisFour_sub`: `E₄(x) − 9E₄(x³) = 8a(a³ − 2b³)` (Ramanujan's identity at `x`, `x³`).
- `eisFour_cubic`: **`E₄ = a(9a³ − 8b³)`** (method 3); `eisFour_eq`: `E₄ = 9a⁴ − a·(3a(x³) − a)³`, in `Θ_hex` alone.
- `eis_rung_five`: `(9E₄(x³) − E₄(x))/8 = a(2b³ − a³)`, the Eisenstein factor of rung 5 equals its `a`, `b` form.
- `logDeriv_c_div_b`: `θ log(c³/b³) = a²`.

**Rung 4 at `i` as an eta quotient** (`LatticeLadder/AtIEtaForm.lean`), by method 1, without Ramanujan's identity:
- `gauss_plane`: the plane `2k(2k−1) + t² = n` maps onto the fibre of `4n + 1`, once each.
- `rungI_zero`, `rungI_two_plane`, `rungI_four_plane`: rungs 0, 2, 4 as brackets of `ψ(x²)` and `φ(x)`.
- **`rungI_four_eta`: `Σα⁴q^{N(α)} = η(4z)²η(8z)²·φ(−q⁴)⁶ = η(4z)¹⁴/η(8z)⁴`** at every `N`.
- **`rungI_mul`: `F₄·F₀ = F₂²`.**
- `thetaD_sigma_level_four`: `θ(S − 4S(x²)) = (S − 5S(x²) + 4S(x⁴))(1 + 8S(x²) − 32S(x⁴))`, from the lattice and
  Euler's formula only.
- `rungI_three_eta`: `F₃ = F₁·(2φ(q⁴)⁴ − φ(−q⁴)⁴)`; `eisTwo_eq`: `𝓔 = 2φ⁴ − φ(−x)⁴`.

**Sums of squares** (Jacobi's theorems, as formal identities):
- `thetaS_pow_four`: `φ(−x)⁴ = 1 − 8S + 48S(x²) − 64S(x⁴)`; `phi_pow_four`: `φ(x)⁴ = 1 + 8S − 32S(x⁴)`.
- `thetaS_pow_eight`: `9φ(−x)⁸ = 2𝓔² + 8E₄(x²) − E₄(x)`.
- `eisTwo_sq`: `5𝓔² = 4E₄(x²) + E₄(x)` (method 3 at `p = 2`: `G = 4·G(x²)` is `eisFour_sub_sixteen`,
  `E₄(x) − 16E₄(x⁴) = 5(𝓔² − 4𝓔(x²)²)`, which is `phi_pow_four` differentiated two ways).
- **`thetaS_pow_eight_classical`: `φ(−x)⁸ = 1 − 16S₃ + 256S₃(x²)`**; `coeff_thetaS_pow_eight`:
  `[xⁿ]φ(−x)⁸ = 16Σ_{d ∣ n}(−1)^d d³`; `phi_pow_eight`: `φ⁸ = 1 + 16S₃ − 32S₃(x²) + 256S₃(x⁴)` (`LatticeLadder/EightSquares.lean`).
Library check, 28 Nov 2026: octo on Mathlib (two queries on the four- and eight-square counts) returned
`Nat.sum_four_squares` (Lagrange, existence) and `sum_eight_sq_mul_sum_eight_sq` (Degen) as nearest; grep of
TauCeti and `TauTrack` for `four_squares`, `sum_four_sq`, `eight_squares`, `jacobi … four/eight` found no count.

**Rungs 5 and 6 at `ρ` after this.** The Eisenstein form and the `a`, `b` form of rung 5 are now equal in Lean
(`eis_rung_five`). What is still missing for `rung 5 = 2[q^N] F₁·a(2b³ − a³)`: the weighted versions of
`fibre_three` and the Leibniz step (sorting, listed in the fourth entry). Rung 6 needs `θ³`, hence
`D E₄ = (E₂E₄ − E₆)/3` in the formal ring (the transfer from Mathlib done for `E₂` applies).

**Bridges** (notes passed on by the author, 28 Nov 2026; each checked against the
repository here, none started):
1. *BSD for 27a3 with modularity discharged* (plan stage 6). In Lean already: rank 0 and the Mordell–Weil group
   (`ParityDescent/Rank27.lean`), modularity (`modularity_curve27`, `CMCurves/Eta27Form.lean`), Kronecker's limit formula at `ρ`
   (`KroneckerLimit/AtRho.lean`). Still to prove before only `Ш` remains: `L(E, 1)/Ω` exactly as a lattice
   (Eisenstein–Kronecker) value, the Tamagawa number at 3, the period. The CM route replaces the Manin-lattice input
   of `11a1` by that lattice value; it is an input until proved.
2. *The ladder against the Hodge counts* (plan stage 3). `pow_eq_rungs` expands `a_pᵏ`, the trace on the tensor
   power; `H^{2p}(Eⁿ)` is the exterior power `Λ^{2p}(H¹(E)^{⊕n})`. At a split prime the eigenvalue `p^p` has
   multiplicity `C(n, p)²` there: 16 and 36 for `n = 4`, the values of `finrank_rationalHodge_Ei_four_one`,
   `_two` (`ExteriorBridge/TypePP.lean`). At an inert prime Frobenius acts on the 16 classes of `p = 1` by `+p` on 10
   (defined over `ℚ`) and `−p` on 6 (defined over `ℚ(i)` only); on all of `Λ²` the eigenvalue `+p` has multiplicity
   16 and `−p` 12, the extra `+p` being classes of the supersingular reduction that do not lift (`[hand]`; on
   `H⁴` the earlier 20/16 is corrected to 21/15 by the script of the sixth entry). A prime-by-prime statement of this kind would join S51, S52,
   S54 and S56.
3. *Back to the Siegel–eta sheet* (`docs/batches/S54-progress.md`, "Missing"). Item 2 there, the unsigned theta
   `Σq^{m²} = η(2τ)⁵/(η(τ)²η(4τ)²)`, is `phi_mul_pent` as a series; item 3, Jacobi's `P³`, is in use as a series
   (`pentagonalSeries_pow_three`); item 4, a route for `E₈` not through `Δ`: `eisFour_cubic` gives
   `E₄ = a(a³ + 8c³)` as a series, the theta series of `E₈` over its sublattice `A₂⁴`. All three are series
   statements; the statements on the half-plane are not done. `F₃ = η(3z)⁸` is Macdonald's identity for `A₂`.
4. *The rungs as cusp forms.* TauCeti's `etaQuotientCuspForm` (`DedekindEta/Nebentypus.lean`) and our
   `thetaA2Three` (`CMCurves/KunnethTrace27Form.lean`) exist; `η(3z)⁸`, `F₁a³`, `η(4z)⁶`, `η(4z)¹⁴/η(8z)⁴` are series only.
   Mathlib's `ModularForms/LFunction.lean` gives the Dirichlet series and its continuation for a form; the Euler
   product needs multiplicativity of the rung on coprime norms (from the lattice), and the functional equation
   `s ↔ k + 1 − s` needs the action of the Fricke involution. Which levels Mathlib's file covers is to be checked
   before any estimate of length. This is plan stage 4(c)–(e).
5. *Supersingular `j = 0` and `j = 1728`.* S55 has the zeros of `E_{p−1}` reducing to supersingular `j`
   (`EisensteinLine/Supersingular.lean`, `p = 13, 17, 19, 23`); S54 has `a_p(E_ρ) = 0` for `p ≡ 2 (mod 3)` and
   `a_p(E_i) = 0` for `p ≡ 3 (mod 4)`. A statement joining them (the CM point is a zero of `E₄`, resp. `E₆`, and
   the curve has `a_p = 0` at the inert primes) is not written.

### 28 Nov 2026, sixth entry: the bridges, as each is reached

**Bridge 5, CM zeros and inert primes** (`EisensteinLine/CMZeros.lean`). `cm_zero_rho`: for a prime `p ≥ 5`, `p ≡ 2 (mod 3)`:
`j(ρ) = 0`, `E_{p−1}(ρ) = 0`, the Frobenius trace of `y² + y = x³` over `𝔽_p` is 0, and the `p`-th coefficient of
`η(3z)²η(9z)²` is 0. `cm_zero_I`: the same at `i` for `p ≡ 3 (mod 4)` with `j(i) = 1728`, `y² = x³ − x`,
`η(4z)²η(8z)²`. Tables at 13, 17, 19, 23 against S55 (`table_thirteen` … `table_twentyThree`). The vanishing at the
elliptic points is TauCeti's (`TauCeti.ModularForm.apply_ρ_eq_zero_of_not_dvd`, `apply_I_eq_zero_of_not_dvd`,
`EllipticPoints.lean`); the traces are S54's; the tables S55's. Not in Lean: a definition of supersingularity or of
the Hasse invariant (Deuring's theorem and the reduction of `E_{p−1}` are cited, by hand); the isomorphism over
`𝔽_p` of the two models of each curve (`y² = x³ + 1` in S55 against `y² + y = x³` in S54; `y² = x³ + x` against
`y² = x³ − x`); the converse for `p ≡ 1` beyond `p = 13`. Search record, 28 Nov 2026: octo on Mathlib (one query on
vanishing at `ρ`) returned `ModularForm.levelOne_odd_weight_eq_zero`, `sturm_bound_levelOne` as nearest.

**Bridge 4, the rungs as cusp forms and their L-functions** (`LatticeLadder/RungForms.lean`; plan stage 4(c)–(e)).
- Cusp forms with q-expansion twice-equal to the rungs (`two_mul_qExpansion_*_coeff`): `eta9Form` = `η(3z)⁸`
  (weight 4, `Γ₁(9)`, rung 3 at `ρ`); `eta27CubeForm` = `η(3z)²η(9z)²Θ_{A₂}(3z)³` (weight 5, `Γ₁(27)`, rung 4 at
  `ρ`); `eta16Form` = `η(4z)⁶` (weight 3, `Γ₁(16)`, rung 2 at `i`); `eta32FourForm` = `η(4z)¹⁴/η(8z)⁴` (weight 5,
  `Γ₁(32)`, rung 4 at `i`); rungs 1, 2 at `ρ` and 1 at `i` restated against the S54 forms.
- `hasSum_L_rung_three` and its three siblings: `Σ rung(n)·n^{−s} = 2·L(f, s)` on `Re s > k/2 + 1`;
  `differentiable_L_*`: `L` is entire; `functional_equation_*`: `Λ_N(k − s, f) = iᵏ·Λ_N(s, W_N f)`.
- From the libraries: the eta-quotient constructor `etaQuotientCuspForm` (TauCeti, negative exponents allowed);
  Mathlib's `ModularForms/LFunction.lean` (D. Loeffler: every arithmetic subgroup, `CuspForm.hasSum_L`,
  `CuspForm.differentiable_L`); TauCeti's `LFunction/FunctionalEquation.lean`
  (`frickeCompletedL_functional_equation_gamma1`).
- Not done: the functional equation of `F_k` with itself needs `W_N F = c·F` (a computation with `η(−1/z)`, then
  TauCeti's `frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`); the Euler product needs either the
  form as a TauCeti `Eigenform` or multiplicativity of the rung on coprime norms from the lattice (a bijection
  fibre(M) × fibre(N) → fibre(MN); Mathlib's `GaussianInt` is Euclidean, so nearer at `i`).

**Bridge 2, the traces on `Hᵏ(Eⁿ)` against the Hodge counts** (`LatticeLadder/PlanePowers.lean`, `s56_kunneth.py`; plan
stage 3). Definition: `planePowerCoeff n k A N := [tᵏ](1 + A·t + N·t²)ⁿ`. Nothing in the file is étale cohomology; that
this is the trace of Frobenius on `Hᵏ(Eⁿ) = Λᵏ(H¹(E)^{⊕n})` is Künneth, by hand.
- `planePowerCoeff_even`, `planePowerCoeff_odd` (every `n`, `k`): the coefficient in the rungs, e.g.
  `[t^{2q}] = C(n,q)²·N^q + Σ_{d ≥ 1} C(n,q−d)·C(n,q+d)·N^{q−d}·tr(2d)`.
- `n = 4`: `[t²] = 16N + 6·tr 2`, `[t⁴] = 36N² + 16N·tr 2 + tr 4`, and the 16, 36 are the S52 ranks:
  `planePowerCoeff_four_two_hodge`, `planePowerCoeff_four_four_hodge` (with `finrank ℚ (rationalHodge (complexJ 4) p)`).
- At a split prime, with the ladder: `two_planePowerCoeff_four_four_split32`:
  `2·tr(H⁴(E_i⁴)) = 72p² + 16p·rungI 2 p + rungI 4 p`, and the general `two_planePowerCoeff_even_split32`; the same at `ρ`
  (`…_split27`). Off the split primes: `a_p = 0` and the trace is `C(n,q)·p^q` (`planePowerCoeff_curve32_inert`,
  `…27_inert`). `sum_planePowerCoeff_curve32`: the alternating sum is `#E(𝔽_p)ⁿ`.
- The split over `ℚ`: `hodge_four_one_eq` (16 = 10 + 6) and `hodge_four_two_eq` (36 = (20 + 1) + 15) set the
  S52 counts of classes killed by `sl₂` (10 and 20) beside the CM counts, as arithmetic. That an inert Frobenius
  acts by `+p` on 10 and `−p` on 6, and by `+p²` on 21 and `−p²` on 15, is `[script]` (a model: `√(−p)·R` with `R` a
  reflection anticommuting with `J`, ranks computed exactly on `Λ²`, `Λ⁴` of `ℚ⁸`). The 20 classes killed by `sl₂`
  lie inside the 21. No Frobenius or reflection acts on `rationalHodge` in Lean; no Hodge count for `E_ρ⁴` is in
  Lean (`rationalHodge` is instantiated at the lattice of `E_i` only).

**The Euler-product step at `i`, from the lattice, for every rung** (`LatticeLadder/AtIMultiplicative.lean`,
`s56_multiplicative.py`). `mem_gaussFibre_iff`, `primary_iff`: the fibre of `N` is the set of Gaussian integers of
norm `N` that are `≡ 1 (mod 2 + 2i)`. `rungI_cast`: `rungI j N = 2·c_j(N)`, `c_j(N) = Σ αʲ` over the fibre.
**`rungI_mul_coprime`: `2·rungI j (MN) = rungI j M · rungI j N` for coprime `M`, `N` and every `j`** (`cG_mul`:
`c_j` is multiplicative). Multiplication is a bijection fibre(M) × fibre(N) → fibre(MN): injective because the only
primary unit is 1 (`eq_of_mul_eq`), surjective by `gcd(γ, M)` and Bézout (`exists_split`, no valuations), on
Mathlib's `GaussianInt` as a Euclidean domain. Not in Lean, `[script]`: the prime powers
(`c_j(p^{e+1}) = c_j(p)c_j(p^e) − pʲc_j(p^{e−1})` at a split prime; `c_j(p^{2e}) = (−p)^{je}`, odd powers 0, at an
inert prime; `c_j(2^e) = 0`), which need the fibre of `p^e`. At `ρ` the same proof needs `ℤ[ω]` as a Euclidean
domain (not searched for) and the six units.

**Bridge 3, the Siegel–eta sheet on the half-plane** (`LatticeLadder/HalfPlaneLifts.lean`; the "Missing" list of
`docs/batches/S54-progress.md`). The tool: two modular forms of one weight and level with equal q-expansions are equal
(Mathlib `ModularForm.qExpansion_eq_zero_iff`), so a series identity between q-expansions gives the identity of
functions; for weight ½ the corpus's `Rep` (a series evaluated on the disc) does the same.
- Item 4, a route for `E₈` not through `Δ`: **`E₄_eq_thetaA2`: `E₄(z) = 9Θ(z)⁴ − Θ(z)·(3Θ(3z) − Θ(z))³`** for every
  `z`, `Θ` = TauCeti's `thetaFormRealModelTypeARootLatticeTwo`, all on `Γ₁(9)`, from `eisFour_eq`.
  **`thetaE8_eq_thetaA2`**: the theta series of the root lattice `E₈` in terms of that of `A₂`, with TauCeti's
  `thetaSeries_realModel_typeE₈RootLattice` (`Θ_{E₈} = E₄`).
- Item 2, the unsigned theta: **`jacobiTheta_eq_eta_quotient`: `ϑ(2τ) = η(2τ)⁵/(η(τ)²η(4τ)²)`** with Mathlib's
  `jacobiTheta` and `ModularForm.eta`, from `phi_mul_pent`.
- Item 1, for `jacobiTheta`: `jacobiTheta_add_one_mul_eta`: `ϑ(2τ + 1)·η(2τ) = η(τ)²` (Gauss), from
  `pent_sq_eq_thetaS`. Not written: the same with `siegelTheta` of the lattice `ℤ` (needs `ℤ` as a `Submodule` of a
  one-dimensional Euclidean space and its `ZLattice.thetaSeries` identified with `jacobiTheta`; then
  `siegelTheta_m1` of `Siegel/Theta.lean`). No `siegelTheta` statement for items 2, 4 either.

**Bridge 1, BSD for 27a3 with the inputs counted** (`BirchSwinnertonDyerCM/Curve27.lean`, `BirchSwinnertonDyerCM/Curve27Local.lean`, `s56_bsd27.py`; plan
stage 6). `birchSwinnertonDyer_27a3 (h : BSDInputs27) : E27Q.BirchSwinnertonDyer`, TauCeti's form.
- Discharged: rank 0 (S52); `card_torsion_curve27`: `#E(ℚ)_tors = 3` (reduction at 5 and 7, the point `(0,0)`,
  rank 0); `tamagawaProduct_curve27 = 1` (`c_p = 1` away from 3; at 3 Tate's algorithm stops at Kodaira symbol II,
  `isTateTerminal_curve27_integer`, so `c₃ = 1`); the traces at the primes (S54).
- **Five inputs remain** (`BSDInputs27`), so the theorem is not yet "only `Ш`":
  1. `eulerFactors`: the coefficients at prime powers of Mathlib's Euler product `E.LFunction` (no library lemma
     evaluates a coefficient of `ArithmeticFunction.eulerProduct`; listing in the file header, 28 Nov 2026);
  2. `hecke`: `η(3z)²η(9z)²` is multiplicative with the recurrence at `p ≠ 3` (the `ρ`-twin of
     `rungI_mul_coprime` at `j = 1`; needs `ℤ[ω]` as a Euclidean domain);
  3. `realPeriod`: `Ω = √3·Γ(1/3)³/(2π)` (`[script]`, 18 digits);
  4. `centralValue`: `L(f, 1) = √3·Γ(1/3)³/(18π)` (`[script]`, 30 digits), an Eisenstein–Kronecker value;
  5. `sha`: `#Ш = 1` (Rubin's theorem for CM curves is the source to read; not read).
  With 3 and 4, `L(E, 1)/Ω = 1/9`. `LFunction_eq_coeff` derives modularity in TauCeti's sense from 1 and 2 and
  S54's traces; `eulerFactors27_of_modularity` shows 1 asks no more than the `modularity` input of S48.
- To do before this is cited: witness lemmas for the five inputs to the standard of `docs/batches/S51-inputs.md` (the file
  shows 1 follows from S48-style modularity plus 2, but has no separate witnesses).
- Construction sheet for `L(E, 1)/Ω`: (i) `realPeriod` from TauCeti's `realPeriod_eq_integral_of_one_real_root`
  on `4x³ + 1`, a beta integral `B(1/6, 1/3)`, reflection and duplication for `Γ`; (ii) `centralValue` either by
  `L(f, 1) = 2π∫₀^∞ f(iy)dy` (S48's proof generalised to `Γ₁(N)`) or by the lattice sum
  `Σ_{α ≡ 1 (3)} ᾱ/N(α)^s` at `s = 1`, which is conditionally convergent and needs Hecke's regularisation;
  `kronecker_at_rho` is the weight-0 limit formula, not this weight-1 value; (iii) `hecke` at `ρ`;
  (iv) `eulerFactors` from TauCeti's `localPolynomial_eq_of_hasGoodReduction`.

**The Euler factors and the Euler product at `i`, for every rung, from the lattice** (`LatticeLadder/AtIEulerFactors.lean`,
`LatticeLadder/AtIEulerProduct.lean`, `s56_euler.py`).
- The fibre of a prime power: at a split prime `p = ππ̄` the `e + 1` points `πᵃπ̄^{e−a}` (`cG_split`); at an inert
  prime the one point `(−p)ᵉ` in degree `2e`, none in odd degree (Mathlib's
  `GaussianInt.prime_of_nat_prime_of_mod_four_eq_three`); none at `2ᵉ`.
- `rungI_split_pow`: `2·rungI j p^{e+2} = rungI j p · rungI j p^{e+1} − 2pʲ·rungI j pᵉ`; `rungI_inert_even`:
  `rungI j p^{2e} = 2(−p)^{ej}`; `rungI_inert_odd`, `rungI_two_pow`: 0.
- `rungIFun j`, an integer-valued `ArithmeticFunction` with `2·rungIFun j n = rungI j n`, is multiplicative
  (`rungFun_isMultiplicative`) with those local values.
- **`rungI_eulerProduct_of_re`: `Σ rungIFun j (n)·n^{−s} = ∏_p Σ_e rungIFun j (pᵉ)·p^{−es}` for every `j`, on
  `Re s > j/2 + 3`**, with no modular form in the proof (Mathlib's `EulerProduct`). The half-plane is the crude one
  from `|α|ʲ = n^{j/2}` and at most `(2n+1)²` points; `eulerProduct_of_hasSum` gives the product wherever the
  Dirichlet series is known to converge.
- Not in the tree: the closed local factor `1/(1 − c_j(p)p^{−s} + p^{j−2s})` as the value of the local sum
  (`[script]`; the recurrences that determine it are in Lean); the three corollaries for the cusp forms
  (`η(4z)²η(8z)²` on `Re s > 2`, `η(4z)⁶` on `Re s > 5/2`, `η(4z)¹⁴/η(8z)⁴` on `Re s > 7/2`). The corollaries
  compile with `lake env lean` but **a module importing both `RungForms` and `AtIEulerFactors` (at the time `RungEuler`) makes `lake build` abort
  with a stack overflow**: the import graph under `RungForms` is too redundant. This is a build problem to fix in
  the tidy-up (fewer redundant imports, or module headers), not a mathematical one.
  (Fixed in the tidy-up, 28 Nov 2026: Lake was replaying the "module system" warnings of every import for every
  dependent module; `allowNonModules = true` in the lakefile removes them, and the three corollaries are
  `LatticeLadder/AtIEulerProductForms.lean`.)

**Open at the end of the entry.** (i) BSD for 27a3: five inputs remain. (ii) The functional equation of a rung
with itself: the Fricke eigenvalue is not computed. (iii) Multiplicativity at `ρ`: `ℤ[ω]` as a Euclidean domain
is not in hand. (iv) Rungs 5, 6 at `ρ`: sorting lemmas and `D E₄`. (v) The lake stack overflow above.

### 28 Nov 2026, seventh entry: towards BSD for 27a3, and one theorem per rung

Direction (paraphrase): discharge the inputs of BSD for 27a3 in the order A (the Euler factors of the curve's
`L`-function), B (multiplicativity at `ρ`), C (the real period); state the results in the lattice framework of the
ladder, and aim at a uniform theorem per rung, the same statement at both tori and for every power.

**C, the real period** (`BirchSwinnertonDyerCM/Period27.lean`, `BirchSwinnertonDyerCM/Period27Lattice.lean`, `s56_period27.py`).
**`realPeriod27 : E27Q.minimalRealPeriod = √3·Γ(1/3)³/(2π)`**, the `realPeriod` field of `BSDInputs27` literally.
- The curve: `isGlobalMinimal_E27Q` (`Δ = −27` is not divisible by a twelfth power), so the period of this equation
  is the minimal one (TauCeti's `IsGlobalMinimal.minimalRealPeriod_eq`); the two-torsion polynomial is `4x³ + 1`,
  with one real root `−c`, `c = 2^{−2/3}`, and TauCeti's `realPeriod_eq_integral_of_one_real_root` gives
  `Ω = 2∫_{−c}^∞ dx/√(4x³ + 1)`.
- The integral (`two_mul_integral_cubic`): split at 0; the left piece is `c·B(1/3, 1/2)/3`, the right piece
  `c·B(1/3, 1/6)/3` (Euler's two beta integrals, TauCeti's `integral_one_sub_rpow_rpow`,
  `integral_rpow_mul_one_add_rpow`).
- The gamma identity (`beta_sum_eq`): duplication at `1/3` and `1/6`, reflection at `1/3` (Mathlib).
- In the lattice framework: `periodLattice_E27C_smul`: the complex period lattice of the curve is fixed by
  multiplication by every sixth root of unity (`j = 0`). Not proved: that `Ω` is the positive generator of the real
  points of that lattice, so that the lattice is `(Ω/√−3)·ℤ[ω]` (hexagonal with least positive real element `Ω`; `g₃ = −1` for
  `y² = 4x³ + 1`; an earlier wording here said `Ω·ℤ[ω]`, corrected by `docs/batches/S56-central-value-27.md`); nothing in the libraries joins `realPeriod` (a real
  integral) to `periodLattice` (grep of TauCeti's elliptic-function files for `realPeriod`, 28 Nov 2026: no hit).
- For the central value: TauCeti has Weierstrass `ζ`, `σ`, the Legendre relation, the addition theorem, torsion
  and the uniformisation (`Analysis/SpecialFunctions/Elliptic/`), and `EisensteinSeries/DivisionValues.lean`,
  `WeightOne/Weighted.lean`; listed by grep, statements not yet read.

**A, the Euler factors of the curve's `L`-function** (`BirchSwinnertonDyerCM/EulerCoeffLocal.lean`, `BirchSwinnertonDyerCM/EulerCoeffCurve.lean`,
`BirchSwinnertonDyerCM/EulerCoeff.lean`).
- The general lemma (`BirchSwinnertonDyerCM/EulerCoeffLocal.lean`, Mathlib only):
  `ArithmeticFunction.eulerProduct_ofPowerSeries_apply_prime_pow`: for local factors given by power series with
  constant term 1 at distinct primes, the value of the Euler product at `pᵉ` is the `e`-th coefficient of the
  factor at `p`. Listing, 28 Nov 2026: Mathlib's Euler-product section has `tendsTo_eulerProduct_of_tendsTo`,
  `isMultiplicative_eulerProduct`, `tendsTo_eulerProduct_ofPowerSeries` only; grep of Mathlib and TauCeti for
  `eulerProduct_apply`, `LFunction.*prime_pow`, `localPolynomial_baseChange` found no evaluation at an `n`
  (octo run earlier for `BirchSwinnertonDyerCM/Curve27.lean`, not again).
- Any `E : WeierstrassCurve ℤ` (`BirchSwinnertonDyerCM/EulerCoeffCurve.lean`): `LFunction_baseChange_prime`: at `p ∤ Δ` the `p`-th
  coefficient of `(E/ℚ).LFunction` is the Frobenius trace of the reduction;
  `LFunction_baseChange_prime_pow_add_two`: the recurrence; `…_succ_of_additive`: 0 at additive reduction
  (`p ∣ Δ`, `p ∣ c₄`, `p¹² ∤ Δ`). The library's local polynomial is read off its chosen minimal equation; TauCeti's
  comparison of minimal models and the invariance of the point count under a change of variables carry it to ours.
- `eulerFactors27 : EulerFactors27`, so **`birchSwinnertonDyer_27a3_of_four`: BSD for 27a3 from four inputs**
  (`hecke`, `realPeriod`, `centralValue`, `sha`). The same Euler factors for `y² = x³ − x` (`E32Q`, every prime)
  and for 11a1 (TauCeti's `curve11a2`) at `p ≠ 11` (the split multiplicative factor at 11 not attempted).

**B, one theorem per rung for both tori** (`LatticeLadder/Multiplicative.lean`, `LatticeLadder/AtRhoMultiplicative.lean`, `LatticeLadder/AtIMultiplicativeInstance.lean`,
`BirchSwinnertonDyerCM/Hecke27.lean`, `s56_multiplicative_rho.py`).
- The abstract core: `LadderRing R`, a commutative domain with a conjugation, an integer norm
  (`a·ā = nrm a`), Bézout, a conductor element `c` with "primary" meaning `a ≡ 1 (mod c)`, the only primary unit
  being 1, and a primary associate for every element of norm prime to the conductor. With
  `cS j N = Σ αʲ` over the primary elements of norm `N`:
  `cS_mul` (multiplicative on coprime norms), `cS_split_rec`
  (`c_j(p^{e+2}) = c_j(p)c_j(p^{e+1}) − pʲc_j(pᵉ)` at `p = ππ̄`), `cS_inert_even`, `cS_inert_odd`,
  `cS_of_not_coprime` (0 at the conductor). This is the Euler factor of every rung, proved once.
- At `ρ`: `ladderRho : LadderRing (QuadraticAlgebra ℤ (-1) (-1))` (`c = 3`), with division with remainder for
  `ℤ[ω]` proved directly (`exists_div`). The fibre point `(A, B)` is `(A + 3B)/2 + 3B·ω`. **`rung_mul_coprime`:
  `2·rung j (MN) = rung j M · rung j N`**; `rung_split_pow` (`p ≡ 1 mod 3`), `rung_inert_even`
  (`rung j p^{2e} = 2(−p)^{ej}`, `p ≡ 2 mod 3`), `rung_inert_odd`, `rung_three_pow`.
- At `i`: `ladderGauss : LadderRing ℤ[i]` (`c = 2 + 2i`), `cG_eq_cS`, and the statements of
  `RungMultiplicative`/`RungEuler` again through the abstract theorem.
- `hecke27 : Hecke27`: `η(3z)²η(9z)²` is multiplicative with the recurrence at `p ≠ 3`, from `j = 1`.
- Library listing for `ℤ[ω]`, 28 Nov 2026 (grep; octo not run): Mathlib `IsCyclotomicExtension.Rat.three_pid`
  (the ring of integers of `ℚ(ζ₃)` is a PID); TauCeti `NumberField/Cyclotomic/Three/Basic.lean`, `Primary.lean`
  (norm, units, primary associates for that ring of integers); Mathlib `Algebra/QuadraticAlgebra` (the concrete
  ring, no Euclidean or domain instance for `ℤ` coefficients found). The concrete ring was used because the fibre
  is given in coordinates.
- Not written: the Euler product at `ρ` as a `HasProd` (a port of `LatticeLadder/AtIEulerProduct.lean`).

**Assembled** (`BirchSwinnertonDyerCM/Curve27TwoInputs.lean`).
- **`modularity_27a3 (n) : E27Q.LFunction n = [qⁿ]η(3z)²η(9z)²`** for every `n`, with no input: S54's traces at
  the primes, A's Euler factors, B's Hecke relations.
- **`birchSwinnertonDyer_27a3_of_two`**: TauCeti's BSD statement for `y² + y = x³` from two inputs:
  `centralValue : L(f, 1) = Ω/9` and `sha : #Ш = 1`. Rank 0, torsion 3, Tamagawa product 1, the Euler factors, the
  Hecke relations and `Ω = √3·Γ(1/3)³/(2π)` are proved. The central value is `[script]` (30 digits); `Ш` rests on
  Rubin's theorem (not read). Witness lemmas for the two inputs are still to be written.

**D, the central value: construction sheet and a third route** (`docs/batches/S56-central-value-27.md`,
`BirchSwinnertonDyerCM/CentralValue27.lean`, `BirchSwinnertonDyerCM/CentralValue27Defs.lean`, `s56_central27.py`).
- Route F (the Fermat cubic), found while writing the sheet: with `X = b/a`, `Y = c/a` the cubic identity is
  `X³ + Y³ = 1`, and `x·dX/dx = −Y²·η(z)²η(3z)²` (`[script]`; it follows from `logDeriv_c_div_b` and
  `cubic_identity`). So the first rung is the invariant differential of the Fermat cubic, and
  `L(f, 1) = 2π∫₀^∞ f(iy)dy = (1/3)∫₀¹ dX/(1 − X³)^{2/3} = B(1/3, 1/3)/9 = Ω/9`. No `ζ`-function, no regularised
  sum, no period lattice, no modular transformation.
- In Lean already: `beta_third_third_eq_period : B(1/3, 1/3) = E27Q.minimalRealPeriod`;
  `fermat_integral_eq_period : (1/3)∫₀¹ ds/(1 − s³)^{2/3} = Ω/9`. Not yet: that `L(f, 1)` equals that integral
  (steps F2–F9 of the sheet: the Mellin integral; the functions `a`, `b` on `(0, 1)`; termwise differentiation
  under `Rep`; the change of variables). `BirchSwinnertonDyerCM/CentralValue27Defs.lean` fixes the shared objects: `fermatSeries`,
  `fermatG`, `FermatSide`.
- Route K (Eisenstein–Kronecker) stays as the lattice statement: `L(f, 1) = L(1, χ₋₃)·Θ_hex(ρ)` (`[script]`), and
  with route F, `Θ_hex(ρ) = Γ(1/3)³/(2π²)`. Its long steps are the regularised sum at `s = 1` and
  `Ω⁶ = 27·g₃(ℤ[ω])`. Route M (modular symbols, as at 11) is longer here and keeps the Manin constant as an input.
- The twin at `i`, `[script]`: `L(η(4z)²η(8z)², 1) = B(1/4, 1/2)/8`.

### 28 Nov 2026, eighth entry: the central value of 27a3; BSD for 27a3 from `#Ш = 1`

**`centralValue27 : Lf27 1 = Ω/9`** and **`birchSwinnertonDyer_27a3_of_sha`**: TauCeti's BSD statement for
`y² + y = x³` holds if `#Ш = 1` (`BirchSwinnertonDyerCM/Curve27OneInput.lean`; standard axioms). Route F of
`docs/batches/S56-central-value-27.md`, all nine steps in Lean.

- The Mellin side (`BirchSwinnertonDyerCM/CentralValue27Mellin.lean`): `L(f, 1) = 2π∫₀^∞ f(iy) dy` for any weight-2 cusp form on `Γ₁(N)`
  (`L_one_eq_two_pi_mellin`), and with `x = e^{−6πy}`, `L(f, 1) = (1/3)∫₀¹ x^{−2/3}·P(x)²P(x³)² dx` (`mellinSide`).
- Series on the interval (`BirchSwinnertonDyerCM/CentralValue27FermatSeries.lean`), for any integer series represented on the disc:
  termwise differentiation, `q·F′(q)` is the sum of `θA` (`rep_thetaD`, from Mathlib's
  `hasSum_deriv_of_summable_norm`); the real sum `rev A` is differentiable with `x·(rev A)′ = rev (θA)`
  (`rep_hasDerivAt_rev`); `rev` is additive and multiplicative. Reusable for every rung.
- The Fermat side (`BirchSwinnertonDyerCM/CentralValue27Fermat.lean`). `X = b/a = P³/(P₃·a)` on `(0, 1)`:
  - the derivative is `X′ = −9P₃⁸/a²`, from the series identity `θ(b)·a − b·θ(a) = −9x·P₃⁸` (times `P₃²`;
    `fermat_deriv_series`), which is a linear combination of (Da), (C1) and `a² = 1 + 12S − 36S(x³)`;
  - `1 − X³ = 27x·P₃⁹/(P³a³) = (3x^{1/3}P₃³/(P·a))³` from (C1), so `Y = c/a` is the positive real cube root and
    `|X′|·(1 − X³)^{−2/3} = x^{−2/3}·P²P₃²` (`integrand_eq`);
  - `X(0) = 1`, `X ≤ (1 − x)²` (termwise `(1 − t)³ ≤ 1 − t³`, `a ≥ 1`), `X` strictly decreasing, so `X` maps
    `(0, 1)` onto `(0, 1)` (`fermatX_image`, by the intermediate value theorem); no modular transformation is used;
  - Mathlib's change of variables `integral_image_eq_integral_abs_deriv_smul` gives
    `∫₀¹ x^{−2/3}·P²P₃² dx = ∫₀¹ dX/(1 − X³)^{2/3}` (`fermatSide`).
- With `(1/3)∫₀¹ dX/(1 − X³)^{2/3} = B(1/3, 1/3)/9 = Ω/9` (`fermat_integral_eq_period`), `L(f, 1) = Ω/9`.

So the inputs of BSD for 27a3 are down to one: `#Ш(E/ℚ) = 1` (Rubin's theorem for CM curves with `L(E, 1) ≠ 0`,
with descents at 2 and 3; not proved here).

Build note. A module importing both `CentralValue27Mellin` and `CentralValue27Fermat` made Lake abort with
"Stack overflow detected" before Lean ran (Lean itself checks the file). Lake builds it with
`LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152` in the environment. The earlier overflow for modules importing both `RungForms` and
`RungEuler` had another cause, fixed in the tidy-up (`allowNonModules` in the lakefile; see the note above).

### 28 Nov 2026, ninth entry: `Ш(27a3)[2] = 0` by 2-descent

The author asked for the descents first, toward the last BSD input `#Ш = 1`. **`sha_torsionBy_two_curve27a3Model`**:
`Ш(W/ℚ)[2] = 0` for the model `W : y² = x³ + 1/4` of 27a3 (`ParityDescent/Sha27Two.lean`; standard axioms).

- S52 (`ParityDescent/Rank27.lean`) had every 2-Selmer class in `A(∅, 2)` of order 4 (`ℚ(∛2)`: class number 1, unit rank 1,
  one prime above each of 2 and 3), and a class there of square norm equal to `1` or `[η]`, `η = −(1 + 2T) = ∛2 − 1`
  (`eq_one_or_eq_cubeEta`). It excluded `[η]` from the image of `E(ℚ)` by global descents at 5 and 2; that gives
  rank 0, not `Sel₂ = 1`.
- New: `[η]` fails the **local condition at `ℚ₂`** (`cubeEta_notMem_localCondition`, `ParityDescent/Descent27Local.lean`),
  over any field `L ⊇ ℚ` with a valuation `v(2) = exp(−1)`. With `t = −2T` (`t³ = 2`) and `w = A + Bt + Ct²`, both
  `η·w² = x − T` (the image of `(x, y)`) and `η·w² = 1` (the image of `O`) reduce to two quadratic equations in
  `(a, b, c) = (A, −2B, 4C)`: `c² = 2b² + 4ac + 8ab` and `4a² − 2ac − 2bc − b² = 2` (resp. `= 0`). A valuation
  argument rules both out (`ParityDescent/Descent27Valuation.lean`): from the first, `v(c), v(b) ≤ π²·v(a)` with
  `π = exp(−1)`, so the second has valuation `π²·v(a)²`, an even power, against `v(2) = π`; and `x³ + 1/4 ≠ 0`
  over `L` because `3·v(x)` is never `2`. The local condition at 3 and the real place do not exclude `[η]`
  (`scripts/numerics/s56_descent27.py` checks the 2-adic statement modulo `2⁴`, `2⁵` and the arithmetic of
  `ℚ(∛2)`).
- So **`Sel₂(W/ℚ) = 1`** (`selmerGroup₂_curve27a3Model_eq_bot`, any auxiliary local conditions); with
  `2^rank·#E(ℚ)[2] = 1` (from S52's `range_μ_curve27a3Model_eq_bot`) the 2-descent identity of S51
  (`ShaTwo.sha_torsionBy_two_eq_bot`) gives `Ш[2] = 0`.

**Transfer to the curve itself** (`BirchSwinnertonDyerCM/ShaTransfer.lean`, standard axioms). A change of variables is an isogeny of
degree one (TauCeti's `variableChangeIsogeny`) whose inverse is the isogeny of `C⁻¹`, so the induced maps on Ш
(TauCeti's `shafarevichTateMap`) are inverse: `shaEquivOfVariableChange : Ш(W₁) ≃+ Ш(W₂)`. Hence
**`sha_torsionBy_two_E27Q : Ш(E/ℚ)[2] = 0`** for `E27Q`, the curve of `birchSwinnertonDyer_27a3_of_sha`, and
`natCard_sha_E27Q : #Ш(E27Q) = #Ш(model)`.

Still open for `#Ш = 1`: `Ш[3]` (3-isogeny descent; TauCeti has the isogeny Selmer structure in
`GaloisCohomology/Selmer/Isogeny/`), and the other primes and finiteness (Rubin). The 3-isogeny
descent is set out in `docs/batches/S56-sha3-27.md`: `E' : y² + y = x³ − 7`, targets `#Sel_φ ≤ 3`, `#Sel_φ̂ ≤ 1`, and four
bridges between TauCeti's Galois cohomology and explicit arithmetic.

### 28 Nov 2026, tenth entry: `Ш(27a3)[3] = 0` by 3-isogeny descent

The author asked for Ш[3] as its own batch (plan in `docs/batches/S56-sha3-27.md`). **`sha_torsionBy_three_E27Q :
AddSubgroup.torsionBy E27Q.sha 3 = ⊥`** (`ShaThreeDescent/Sha27ThreeSha.lean`; standard axioms), for `E : y² + y = x³` as
TauCeti's BSD statement reads it. Twenty-six files `S56/Sha27Three*.lean`, about 3,300 lines.

Objects. `T = (0, 0)` of order 3 and `Φ = {O, T, −T}`; Vélu's isogeny for `Φ` lands on
`E' : y² + y = x³ − 7` (27a1) with `X = x + 1/x²` (`veluCurve_curve27`), and `φ = phi27 : E → E'` has degree 3
(`degree_phi27`); `φ̂` is TauCeti's dual. `E[φ] = Φ` is a trivial Galois module and `E'[φ̂] ≅ μ₃` by the Weil
pairing on kernels (`weilDualAt_bijective`). The argument follows Silverman X.4 and Cassels (1965), with
TauCeti's isogeny Selmer groups, descent sequences and orthogonality bound.

- **`Sel_φ̂ = 0`** (stages B, C, D). Under `ε : E'[φ̂] ≅ μ₃` and Kummer, a `φ̂`-Selmer class is the class of some
  `a ∈ ℚ^×` unramified outside 3, so `a ∈ {1, 3, 9}` modulo cubes (`exists_eq_three_pow_mul_cube_of_mem_selmerGroup`).
  At `ℚ₃` the local image of `φ̂` is trivial: the Kummer ratio is `c₃(E')/c₃(E) = 3/1` (Tate's algorithm,
  `tamagawaNumberAt_curve27a1_primeThree`, type IV*), `E'(ℚ₃)[φ̂] = 0` because `μ₃(ℚ₃) = 1`, and TauCeti's local
  product formula gives `#H¹_φ̂(ℚ₃) = 1`, `#H¹_φ(ℚ₃) = 9` (`natCard_localKummerCondition_dual_phi27_placeThree`).
  Since 3 and 9 are not cubes in `ℚ₃`, `Sel_φ̂ = 0` and `Ш(E')[φ̂] = 0` (`selmerGroup_dual_phi27_eq_bot`,
  `shafarevichTateGroupKer_dual_phi27_eq_bot`).
- **`#Sel_φ̂^{3} = 3`** (B2). Relaxed at 3, the group contains `x₃ = ε_*⁻¹κ(3)`: at primes `v ≠ 3` both curves have
  good reduction and `κ(3)` is unramified; at the real place 3 is a cube (`natCard_relaxedSelmerDual`).
- **`Sel_φ,{3} = 0`** (E). A class strict at 3 is unramified at every prime (E1); `G_ℚ` acts trivially on `E[φ]`,
  so it is a continuous character `χ : G_ℚ → ℤ/3` killing every local inertia group (E2, `strictChar_apply_inertia`).
  The fixed field of `ker χ` is finite and Galois (Mathlib's Krull correspondence), unramified at every prime (E3:
  local inertia fixing `E` gives one `w | v` with `e = 1`, `ramificationIndex_adicCompletion`, and all `w | v`
  share `e`, `Ideal.ramificationIdx_eq_of_isGaloisGroup`), hence `ℚ` by Minkowski's theorem (TauCeti's
  `finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`, after Mathlib's `exists_not_isUnramifiedAt_int`); so
  `χ = 1` (`eq_one_of_forall_inertia`, `strictSelmer_eq_bot`).
- **`#Sel_φ ≤ 3`** (F). TauCeti's orthogonality bound for `φ̂` at `{3}`:
  `[Sel_φ̂^{3} : Sel_φ̂]·[Sel_φ : Sel_φ,{3}] ≤ [H¹(ℚ₃, E'[φ̂]) : H¹_φ̂(ℚ₃)]`, i.e. `3·#Sel_φ ≤ 9`
  (`natCard_selmerGroup_phi27_le`).
- **`Ш(E)[φ] = 0`** (G). `#E(ℚ) = 3` (rank 0 from S52, torsion 3), so `φ` kills `E(ℚ)`; `E'(ℚ)` contains
  `O, (3, 4), (3, −5)`; TauCeti's `card_selmerGroup` gives `#E'(ℚ)·#Ш(E)[φ] = #Sel_φ ≤ 3`
  (`shafarevichTateGroupKer_phi27_eq_bot`). Hence also `#Sel_φ = 3` and `#E'(ℚ) = 3`.
- **`Ш(E)[3] = 0`** (H). For `3c = 0`: `φ̂_*φ_*c = 3c = 0`, so `φ_*c ∈ Ш(E')[φ̂] = 0` and `c ∈ Ш(E)[φ] = 0`
  (`torsionBy_shafarevichTateGroup_three_E27Q`).

Worked example: the cyclic cubic field `ℚ(ζ₉)⁺` (discriminant 81) gives a character unramified outside 3; it is
not in `Sel_φ,{3}` because it ramifies at 3, and the bound of stage F leaves room in `Sel_φ` for exactly the three
classes coming from `E'(ℚ) = {O, (3, 4), (3, −5)}`.

**BSD for 27a3 restated.** `natCard_sha_E27Q_eq_one` (Cauchy's theorem, with Ш[2] = Ш[3] = 0) and
**`birchSwinnertonDyer_27a3_of_sha_primes`**: BSD for 27a3 holds if `Ш(E/ℚ)` is finite and has no `p`-torsion for
primes `p ≥ 5` (`[Lean | input]`). Both inputs are true (Rubin's theorem for CM curves with `L(E, 1) ≠ 0`); they
are not proved here.

Lean notes worth keeping: Lake's trace logs duplicated a module-system import warning along every import path and
filled the RAM-backed `/tmp` (`allowNonModules = true` in `tau-track/lakefile.toml` stops the warning); chained
rewrites that blow up the kernel go through when split into separate theorems; `AddSubgroup.torsionBy` takes an
integer, so `torsionBy.nsmul_iff` does not match a literal `3`.

## Ledger additions

- `rung_frobenius` ⟹ the Dirichlet series of the `k`-th rung has Euler factor `(1 − πᵏp^{−s})^{−1}(1 − π̄ᵏp^{−s})^{−1}`
  at split `p`, once multiplicativity of the rung is known (`[hand]`; multiplicativity is not in Lean).
- `pow_eq_rungs` ⟹ the number of Frobenius-fixed directions (after twist) in `H¹(E)^{⊗k}` is `C(k, k/2)` whenever
  no `t_m(a, p)`, `m > 0`, is `2p^{m/2}`, i.e. `π/π̄` is not a root of unity. To compare with the S51/S52 counts of
  Hodge classes on `Eⁿ` (stage 3): not done.
- `rung_four` ⟹ `F₄ = F₂·a²`: on `H⁴(E⁴)` the new piece at a split prime is `π⁴ + π̄⁴`, and its generating
  series is the second rung times the weight-2 Eisenstein series of level 3 (`[Lean]` for the series; the reading
  on `H⁴(E⁴)` is `[hand]`, Künneth).
- `pent_hex_sq` ⟹ the number of points of norm `N` of `ℤ[ω]²` is `12·Σ_{d ∣ N, 3 ∤ d} d` (`[hand]` from the
  identity and Euler's formula; the coefficient statement is not in Lean).
- `rungI_three`, `rungI_four_eq` ⟹ at `i` the third and fourth rungs are the curve, resp. `qΨ(q⁴)²`, times
  Eisenstein series of level 2 (`[Lean]`); the eta-quotient form of rung 4 ⟺ Jacobi's eight-square theorem
  (`[script]`).
- `ramanujan_sigma` ⟹ `12·Σ_{j=1}^{n−1}σ(j)σ(n−j) = 5σ₃(n) − (6n − 1)σ(n)` in `ℤ⟦X⟧` (`[Lean]`, from Mathlib's
  analytic theorem).
- `pent_cube_dissect` ⟹ `b(x) = a(x³) − c(x³)` (`[Lean]`).
- `rungI_four_eta` ⟹ the fourth rung at `i` is the CM form `η(4z)¹⁴/η(8z)⁴` (`[Lean]`, series);
  `rungI_mul` ⟹ `F₄F₀ = F₂²` (`[Lean]`).
- `eisFour_cubic` ⟹ `Θ_{E₈} = E₄ = a⁴ + 8ac³` as a series in `Θ_hex` and eta quotients (`[Lean]` for the series
  `1 + 240Σσ₃(n)xⁿ`; its identification with the theta series of `E₈` in the corpus is `[hand]` here).
- `thetaS_pow_four`, `phi_pow_four` ⟹ Jacobi's four-square count (`[Lean]`, as series identities).
- `thetaE8_eq_thetaA2` ⟹ `Θ_{E₈}(z) = 9Θ_{A₂}(z)⁴ − Θ_{A₂}(z)(3Θ_{A₂}(3z) − Θ_{A₂}(z))³` on the half-plane
  (`[Lean]`; replaces the `[hand]` identification in the entry above).
- `rungI_mul_coprime`, `hasSum_L_rungI_*` ⟹ the Dirichlet series of the rungs at `i` are multiplicative on coprime
  norms for every power, and for `j = 2, 4` equal `2·L` of a cusp form (`[Lean]`); the Euler factors are `[script]`.
- `planePowerCoeff_four_*_hodge` ⟹ the multiplicity of `p^q` in the trace on `H^{2q}(E_i⁴)` is the S52 Hodge rank
  (`[Lean]` for the polynomial; `[hand]` for Künneth).
- `LadderRing.cS_mul`, `cS_split_rec`, `cS_inert_*` ⟹ every rung at both tori has the Euler factor of `L(ψʲ, s)`
  (`[Lean]`, one proof, instances `ladderRho`, `ladderGauss`).
- `modularity_27a3` ⟹ the library's `L`-function of `y² + y = x³` is the Dirichlet series of `η(3z)²η(9z)²`
  (`[Lean]`, every coefficient).
- `birchSwinnertonDyer_27a3_of_two` ⟹ BSD for 27a3 given `L(f,1) = Ω/9` and `#Ш = 1` (`[Lean]` given the two).
- `centralValue27` ⟹ `L(η(3z)²η(9z)², 1) = B(1/3, 1/3)/9 = Ω/9`: the first rung at `ρ` is the invariant differential of
  the Fermat cubic in the theta coordinates `X = b/a`, `Y = c/a` (`[Lean]`); BSD for 27a3 rests on `#Ш = 1` alone
  (`birchSwinnertonDyer_27a3_of_sha`, `[Lean]` given that input).
- `sha_torsionBy_two_curve27a3Model` ⟹ `Ш(27a3)[2] = 0` for the model `y² = x³ + 1/4`: `Sel₂ = 1`, the class of
  `∛2 − 1` failing the local condition at `ℚ₂` (`[Lean]`).
- `sha_torsionBy_two_E27Q` ⟹ `Ш(E/ℚ)[2] = 0` for 27a3 as TauCeti's BSD statement reads it, through
  `shaEquivOfVariableChange` (`[Lean]`).
- `sha_torsionBy_three_E27Q` ⟹ `Ш(E/ℚ)[3] = 0` for 27a3 by 3-isogeny descent: `Sel_φ̂ = 0`, `#Sel_φ ≤ 3` by the
  orthogonality bound at 3 and Minkowski's theorem, `Ш(E)[φ] = 0` (`[Lean]`).
- `birchSwinnertonDyer_27a3_of_sha_primes` ⟹ BSD for 27a3 given that `Ш` is finite with no `p`-torsion for primes
  `p ≥ 5` (`[Lean]` given those two inputs).
- `eq_one_of_forall_inertia` ⟹ every continuous character of `G_ℚ` into a discrete group that kills all local
  inertia groups is trivial (`[Lean]`; reusable for other descents over `ℚ`).
