# S52 progress: our own constructions in Lean, each pushed until blocked or done

Started 27 November 2026, straight after S51 (`docs/batches/S51-package.md`, §10 has the proposal). Step 1 was done directly;
from step 1(b) on the work ran one step at a time (the brief of S52), each step
verified and committed. **Complete, 27 November 2026**: every row of the queue is done or has a stated status with
a sheet; the account for readers outside the project is `docs/batches/S52-package.md`.

## The author's directions

The author's directions, questions and remarks during S52, dated and in paraphrase. They are recorded at his request
(27 Nov 2026): the work and the thinking behind it are to be open to the community, and the record should show how
the conclusions were reached and which concepts led to them.

- **27 Nov 2026** (the concern that set the direction): the work had been reproducing other people's results. That
  confirms that our machinery agrees with theirs, but the time should go to formally verifying our own
  constructions and pushing them further by our own reasoning and approach.
- **27 Nov 2026** (accepting the direction "own constructions in Lean, pushed until blocked or done"): the aim is to
  reach conclusions within our own framework; once the work is blocked, or has run through without a block, it is
  packaged so that it can be shared and input requested.
- **27 Nov 2026** (on Euler systems): the Euler-system leads were passed to this batch at the author's direction. The
  mathematics is in `docs/batches/S51-progress.md`, Leads.
- **27 Nov 2026** (the direction for S52): to continue, and to push into what is not yet known, to see where our
  constructions lead; without long script runs, so that a conclusion is reached with the present reach before the
  repository is opened to the community and feedback and collaboration are asked for. The author is to be asked
  when a construction, a link or a concept is needed. The record of progress, of the mathematics and of the
  author's input is to be kept as it has been, so that sharing and exposition are easier and the way of working, a
  human and an AI together, is shown openly.
- **27 Nov 2026** (on the step-1 worked example): the count of 256 quadruples reads as a perfect power
  (`256 = 4⁴`). At the root, the pattern of the corpus develops and shows itself among squares and cubes.
  `1728 = 12³`, next to Ramanujan's taxicab numbers, is where the cubes among the twelve "tones" run out and
  numbers become sums of two cubes; at some later point sums of two cubes run out and sums of three cubes begin,
  and so on. The thought goes back to the sum-of-divisors functions and their relation with Eisenstein series, the
  lattice and Ramanujan's `τ`.
- **27 Nov 2026** (after `256 = 4⁴` was settled): the remark is to be recorded for whatever use it has, and the work
  is to continue, step by step and without waiting for input where none is needed. What stands out to the author is
  raised as it is seen and woven in; and the record is to step back often, to where the work came from and where it
  is going.
- **27 Nov 2026, after step 4** (recorded in entry A23 of the unpublished notes on physical parallels): the author observed that the
  dimensions 10 and 16 of step 4 are dimensions that string theory requires, in line with the earlier reading of
  Ramanujan's `τ` and the fermionic side of the zeta function; and, at `𝒩 = 4`, asked whether super-Yang–Mills
  theory has something to teach here or suggests experiments, to be written down and not pursued now.
  `𝒩 = 4` Yang–Mills was raised before (27 Oct 2026). Entry A23 gives the terms (the bosonic string needs 26
  dimensions, the superstring 10, and `26 = 10 + 16` is the heterotic string) and writes down five experiments. Two
  of them touch this batch: the relation among the three pairings `ω₀₁ω₂₃`, `ω₀₂ω₁₃`, `ω₀₃ω₁₂` of step 4 read as the
  first Bianchi identity (Leads), and step 7(e).

- **27 Nov 2026** (a reminder of where three earlier ideas sit; a suggestion, not a change of direction): the
  method needs a derivative of `L` at the centre, and the author asked whether that is where the moments, the
  Jacobian and the Hessian of the earlier work find a use, whether the Serre derivative work can be pushed further,
  and where these stand in the picture; the connections are to be stated here in case they are needed.
  The moments were given before (16 and 19 Nov 2026), the second Lie derivative and the Hessian too (16 Nov 2026,
  roadmap S23), and the Serre derivative (13 Nov 2026, roadmap S10). The mathematics is under Leads ("Moments and
  the derivative at the centre").
- **27 Nov 2026** (on the three open items of the sheet CS-L37): the author asked which ingredients exist for them,
  what prevents the necessary pieces from being written in Lean, and whether links already in hand can be used to
  get past the need for modularity and Galois representations; and asked for a search of our own corpus for
  objects or morphisms that can be adapted or used. The findings are on the sheet CS-L37 ("Ingredients found").
- **27 Nov 2026** (with the plan of S53): the directions of S53 are offered to this batch as suggestions, not as a
  change of direction; the roadmap after S52 is to be settled by how the work goes; everything may be committed and
  pushed. the plan of S53 (not published) was committed and `origin/main` pushed to `2219b8e`, so everything through step 6 is
  on `origin/main`. Nothing more was pushed from this batch until the direction given during queue row 8(b), below.
- **27 Nov 2026** (with an external reviewer's notes): the notes are to be assessed, the gaps they show closed and
  their implications followed up. The first priority is to tie our statements to TauCeti's verified definitions of
  the exterior algebra and of Hodge structures. Two rows went into the queue from it: the BSD input (row 7) and the
  bridge to TauCeti's exterior powers (row 8).
- **27 Nov 2026** (on ledger rows marked "open, small"): the author asked why statements within reach were being
  left unproved, and gave the rule: a statement that is easy to show, or somewhat harder but with a consequence
  worth investigating, is proved when it is seen, and is not deferred in order to keep to the list of steps; with so
  much ground covered a deferred lemma is easily forgotten, and a lemma left unfilled can block later work.
  Taken as a rule from here on: an "open, small" row is closed in the working step that writes it, and the rows
  already written are swept before the package (queue row 10).

- **27 Nov 2026** (during queue row 8(b)): a reminder of where the work came from and of its bridges was announced,
  and the work is to be committed and pushed as it goes; the tidying of the repository for other readers comes
  later.
  Acted on at once: the nine local commits were pushed (`origin/main` `2219b8e → e49d405`), and each commit is
  pushed from here on. The reminder had not arrived when this entry was written.

- **27 Nov 2026** (after the eta products were shown to be cusp forms; received after the queue had closed): the
  author asked that the eta product be shown to be a Hecke eigenform, and whether eta quotients give ways to
  compose Hecke eigenforms; the result is to be reported here, for closing open ends and for a firmer argument.
  The monoid of eta-quotient exponent vectors and the levels `η(z)^{24/(N+1)}η(Nz)^{24/(N+1)}` with `(N + 1) ∣ 24`
  were given before. The proof is `EtaQuotients/PairEigenform.lean` (queue row 9).
- **27 Nov 2026** (the reminder announced during queue row 8(b); it arrived after the queue closed): there may be
  shorter routes through the work, not all visible yet, since much work of others remains to be tied in. The
  anchors the author works from are Ramanujan's `τ`, the Dedekind eta quotients, Hecke eigenforms and cusp forms,
  and the eta quotients and `τ` may carry most of the links between the concepts. He asked which parts of the
  construction do the bridging and connecting, and that any motif not used to its full capacity be reported here.
  Eta quotients as a corpus object were given before. The answer, in one line: the spine is `Δ = η²⁴` with six bridges (`Δ = (E₄³ − E₆²)/1728`; `Δ ≡ η^aη_p^a (mod p)`; Hecke operators on
  paths giving `L(f, 1)/Ω`; eigenform = curve, owned only at 11; restriction to the diagonal; theta series where
  eta stops). The three motifs found under-used are under Leads ("Three motifs from the anchors"); the second
  is proved (`EtaQuotients/EulerTheta12.lean`).
- **27 Nov 2026** (on eta quotients, eta and Dedekind's zeta function): the author asked how the eta quotients
  relate to the Dedekind eta function and to Dedekind's zeta function, recalling from the original corpus the
  multiplicativity of eta and its Euler product. He then asked that this relation be taken as a fact on
  which to build a higher view, how it relates to the present work on elliptic curves and Hodge structures, and how
  eta, zeta and the eta quotients appear there; and asked for a plan of the next step.
  The Euler product and multiplicativity were given on 10 Nov 2026 for `τ`, the coefficients of `Δ = η²⁴`. `ζ` of
  `ℚ(ζ₁₂)` as a convolution of characters was given on 16 Nov 2026. Stated precisely: the Euler product belongs to the Dirichlet series of eta's coefficients, `L(s, χ₁₂) = Σ χ₁₂(n) n^{−s}`, not to
  `η(z)`, which is a product over `n` of `(1 − qⁿ)` (a `q`-product, not an Euler product over primes). The synthesis
  is recorded below under "Key fact: one ladder". The plan it asked for is the unpublished plan of S54, proposed and not
  agreed.
- **27 Nov 2026** (on the lead "Sums of two cubes, one curve for each `n`"): the author asked what use the lead has
  for the project.
  On 16 Nov 2026 he gave taxicab numbers and sums of cubes, with the reading
  `x³ + y³ = (x + y)(x + ρy)(x + ρ²y)`. The answer is recorded under the lead (Leads, "Sums of two cubes, one curve
  for each `n`").

## The steps

| Step | What | Status | Where |
|---|---|---|---|
| 1 | CS-R1, the bottom rung: rank 0 on the level-11 curves | **done** (27 Nov 2026): for 11a3 the descent image is trivial, rank 0, `#E(ℚ) = 5`; for 11a1 rank 0 by the 5-isogeny (1(b)); BSD for 11a1 from three inputs. `Sel₂(11a3) = 1` and `Ш(11a3)[2] = 0` (1(c)); the parity route replaces the real cut on 37a1 (1(d)). Step 1 complete | `TauTrack/ParityDescent/Cubic44.lean`, `ParityDescent/ParityObstruction11.lean`, `ParityDescent/Rank11.lean`, `ParityDescent/Isogeny11.lean`, `BirchSwinnertonDyer/Curve11ThreeInputs.lean`, `ParityDescent/Selmer11.lean`, `ParityDescent/CubicCoords.lean`, `ParityDescent/Parity37.lean` |
| 2 | Stage 7's modular symbols in Lean. At 11 the value `1/5` is S36's (`Manin/Level11*.lean`); the target is levels 37 and 389: `T₂` on Manin symbols, then `∫₀^{i∞} f = 0` for the rank-2 form from a certificate | **in progress**: 2(a) done (the Hecke relation on every path; symbols as functions of the bottom row); 2(b) done (`T₂` on symbols, `hecke_two_rowSym`); 2(c) done (the certificate theorem; at level 37, `∫₀^{i∞} f = 0` for `a₂ = −2`); 2(d) done (**level 389: `∫₀^{i∞} f = 0` for `a₂ = −2`**); 2(e) done (**under `Modularity389`, order of vanishing at least 2, and `rank ≤ order` for 389a1**). Step 2 complete | `TauTrack/ManinSymbols/HeckeRelation.lean`, `ManinSymbols/HeckeTwo.lean`, `ManinSymbols/LinearSystem.lean`, `ManinSymbols/Level37.lean`, `ManinSymbols/Level389.lean`, `BirchSwinnertonDyer/AnalyticRank389.lean` |
| 3 | CS-L37: the level-37 newform (planned from eta quotients at level `37m`; done instead from theta series of quaternion lattices at level 37) | **done as far as we reach** (27 Nov 2026): 3(a) four lattices of level 37 and their theta series; 3(b) the shells counted in Lean, coefficients to `q¹²`; 3(c) `cusp37a` is a cusp form; 3(d) `T₂ cusp37a = −2·cusp37a`; 3(e) **`∫₀^{i∞} cusp37a = 0` and `L(cusp37a, 1) = 0` with no named input**. Open, on the sheet: a `Newform` structure and the identification with the curve (`Modularity37` stays an input) | `LevelThirtySeven/Theta.lean`, `LevelThirtySeven/Shells.lean`, `LevelThirtySeven/Cusp.lean`, `LevelThirtySeven/HeckeTwo.lean`; `genus37.py`; sheet CS-L37 |
| 4 | Codimension 2 on `E⁴` in Lean | **done** (27 Nov 2026): `hodgeNoCM_four_four` (dimension 20) and `hodgeCM_four_four` (dimension 36): the Hodge classes of degree 4 are spanned by products of divisor classes; degree 2 as well (10, 16). S51's definitions, sparse certificates | `HodgeOnPowers/CodimTwoFour.lean`, `HodgeOnPowers/CodimTwoFourData.lean`; `codim2_sparse_certs.py` |
| 5 | The family `Fam`, with `IsPolarisedBy H (seedP Z)` | **done** (27 Nov 2026): `weilFamily k`, the members `[[−Wᴴ, −W], [1, 1]]` with `−i(W − Wᴴ) > 0`: connected, invertible, containing every seed, and polarised by the one form `−i√d·Ω` with entries in `ℚ(√−d)`; `weil_algebraic_on_weilFamily` fires S48's transport theorem on it | `WeilSeed/Family.lean` |
| 6 | Stage 13's Lefschetz step in Lean | **done for fourfolds** (27 Nov 2026): at `k = 2` the invariants of `sp₄` on `Λ(M* ⊕ M)` are spanned by `A`, `B`, `π` in degree 2 (dimension 3) and by their six products in degree 4 (dimension 6), where the Weil classes live. General `k` is open, with the sheet CS-Lef | `WeilSeed/Lefschetz.lean`, `WeilSeed/LefschetzData.lean`; `lefschetz_seed_certs.py`; sheet CS-Lef |
| 7 | Euler-system pieces (cyclotomic norm relation; `(σ − 1)D = m − N`; Siegel distribution relation; `Δ ≡ η^aη_p^a (mod p)`; block-diagonal restriction) | **in progress**: 7(a), 7(b) done: both are already in TauCeti (found by the search); stated over `ℚ` in the lead's form, and the derivative on a character added. 7(c) done: **the distribution relation of Siegel functions** `∏_{N·s ≡ r} g_s = c·g_r` on the `N × N` grid, in two halves. 7(d) done: `τ(n) ≡ c_n(η(z)ᵃη(pz)ᵃ) (mod p)` for the six primes `p = 2, 3, 5, 7, 11, 23`. 7(e) done: the restriction was already in `Siegel/BlockRestriction.lean`; added: a Siegel cusp form of degree 2 and weight `< 12` vanishes on the diagonal. **Step 7 (a)–(e) complete.** The cubes lead (queue row 6) is done as far as two finite checks reach: `ParityDescent/Cubes.lean`, `ParityDescent/ParityCube.lean`; queue row 6b done: **rank 0 and `#E(ℚ) = 3` for `y² + y = x³`, and Fermat's theorem for exponent 3 from the descent** (`ParityDescent/Cubic108.lean`, `ParityDescent/ParityAtPrime.lean`, `ParityDescent/Rank27.lean`, `ParityDescent/FermatCubes.lean`) | `BirchSwinnertonDyer/EulerSystemPieces.lean`, `EtaQuotients/SiegelDistribution.lean`, `EtaQuotients/TauCongruence.lean`, `SiegelDiagonal/Vanishing.lean`, `ParityDescent/Cubes.lean`, `ParityDescent/ParityCube.lean` |
| 8 | The shareable package | **done** (27 Nov 2026): `docs/batches/S52-package.md`, `docs/DICTIONARY.md` §13, ROADMAP row S52 | `docs/batches/S52-package.md` |

## Step 1: 11a3 has rank 0, and the image at 2 was not needed (27 Nov 2026)

`tau-track/TauTrack/ParityDescent/Cubic44.lean`, `ParityDescent/ParityObstruction11.lean`, `ParityDescent/Rank11.lean`: `[Lean]`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `native_decide`; `lake build` passes. Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1". Commits `ff9194e` and the next.

**Objects and morphisms.**
- **The curve.** `E : y² + y = x³ − x²`, Cremona's 11a3 (LMFDB 11.a3; TauCeti's `curve11a3`). It is the modular curve
  `X₁(11)`: its points classify elliptic curves with a point of order 11. Completing the square gives the model
  `W : y² = f(x) = x³ − x² + 1/4`.
- **The cubic field.** `A = ℚ[T]/(f)`. Put `β = 2T`; then `β³ − 2β² + 2 = 0`, and `A = K = ℚ(β)`, of polynomial
  discriminant `−44`. It has one real and one complex place, class number 1 (Minkowski's bound is
  `(4/π)(2/9)√44 ≈ 1.88 < 2`, so there is no ideal to check), and unit rank 1. The cubic is Eisenstein at 2, so `(β)`
  is the only prime above 2 and has norm 2.
- **The descent map** (old: "the `x − T` map"). `μ : E(ℚ) → K^×/(K^×)²`, `P = (x, y) ↦ x − T`, and `μ(∞) = 1`. It is
  a homomorphism with kernel `2E(ℚ)`. So `E(ℚ)/2E(ℚ)` sits inside the square classes of `K`: each rational point
  casts a shadow in `K`, and doubling a point makes its shadow a square.
- **The box.** A shadow is unramified at every prime (away from 2 by TauCeti's general lemma; at 2 because the norm
  of `x − T` is `f(x) = y²`, a square, and `(β)` is the only prime above 2, of norm 2, so the valuation at `(β)` is
  the 2-adic valuation of the norm). The unramified classes form the group
  `A(∅, 2)`, of order `2^{rank of units + 1} = 4`: they are `1`, `−1`, `η`, `−η`, with **`η = 1 − β`**, a unit of
  norm 1 (inverse `β² − β − 1`).
- **The norm.** `N : K^×/□ → ℚ^×/□`. A shadow has norm `y²`, a square; `N(−1) = −1` is not a square. So a shadow is
  `1` or `[η]`.
- **Coordinates.** Every `s ∈ K` is `(U + Vβ + Wβ²)/4` with rational `U, V, W`. In these coordinates
  `16·(1 − β)·s² = iii − ii·β − i·β²` (`eta_mul_sq_coords`), with three quadratic forms:
  - `i = V² + 2UV + 2UW + 4VW + 2W²`,
  - `ii = U² − 2UV − 4VW − 2W²`,
  - `iii = U² + 2V² + 4W² + 4UW + 4VW`.

**Result** `[Lean]`.
- `Cubic44.isPrincipalIdealRing`, `Cubic44.units_rank_eq_one`, `Cubic44.eq_span_generator_of_two_mem`: the field.
- `card_selmerGroupA_empty_curve11a3Model`: `#A(∅, 2) = 4`.
- `no_rat_point`: the system `i = 0`, `ii = 2` has no rational solution. `no_rat_one`: the system `i = 0`, `ii = 0`,
  `iii = 1` has none.
- `eta_mul_sq_ne_point`: **`x − T ≠ η·s²` for every rational `x` and every `s ∈ K`.** `eta_mul_sq_ne_one`: `η` is not
  a square.
- `range_μ_curve11a3Model_eq_bot`: **the image of the descent map is trivial**, that is, `E(ℚ) = 2E(ℚ)`.
- `finrank_point_curve11a3`: **the rank of 11a3 over `ℚ` is 0.**
- `card_point_curve11a3`: **`#E(ℚ) = 5`** (with TauCeti's `card_torsion_curve11a3`): `∞`, `(0, 0)`, `(0, −1)`,
  `(1, 0)`, `(1, −1)`.

**What was thought to be needed, and was not.** The construction sheet CS-R1 (`docs/batches/S51-progress.md`) recorded: "the
last cut, `η ∉ μ(E(ℚ₂))`, still needs the image at 2", a piece of 2-adic analysis (the totally ramified extension
`ℚ₂(β)`, its squares, a case analysis on `x`). The cut can be made without leaving `ℚ`. The
statement "`x − T = η·s²`" is, in the coordinates of `s`, the pair `i = 0`, `ii = 1/2` (scaled: `ii = 2`), and `x` does
not appear in it. Clearing denominators gives integers `(a, b, c, d)` with `i(a, b, c) = 0` and
`ii(a, b, c) = 2d²`. Modulo 4 these force `a`, `b`, `c`, `d` all even; dividing by 2 gives a smaller solution; so
`d = 0`. That is an infinite descent at the prime 2, done on four integers.

**Worked example.**
- *A shadow that is a square.* The point `(0, 0)` has shadow `0 − T = −β/2`. With `s = (β² − 2)/2`:
  `s² = (β⁴ − 4β² + 4)/4`, and `β⁴ = 4β² − 2β − 4`, so `s² = −2β/4 = −β/2`. The shadow is a square, as it must be:
  `(0, 0)` has order 5, so it is twice the point `3·(0, 0)`.
- *Why `η` cannot be a shadow.* Suppose `i(a, b, c) = 0` and `ii(a, b, c) = 2d²` in integers.
  - `i = b² + 2(ab + ac + 2bc + c²)`, so `b` is even.
  - `ii = a² − 2ab − 4bc − 2c² = 2d²`, so `a` is even.
  - Then `i ≡ 2c² (mod 4)`, so `c` is even; and `ii ≡ 0 ≡ 2d² (mod 4)`, so `d` is even.
  - All four are even. In Lean this is one `decide` over the 256 quadruples of `ℤ/4`.

**The picture.** The two equations `i = 0`, `ii = 2d²` cut out a curve `C_η` in projective 3-space: an intersection of
two quadrics, of genus 1. It is the **2-covering** of `E` belonging to the class `η` (old: "principal homogeneous
space"; a curve that becomes `E` once it has a point, and maps to `E` by a map of degree 4 that "halves" points). A
rational point of `E` with shadow `η` would be the image of a rational point of `C_η`. The parity argument says
`C_η` has no point over `ℚ`, because it has none modulo 4 in lowest terms; it has no point over `ℚ₂` either. The box
of four classes is four such curves; `−1` and `−η` are thrown out by the norm, `η` by parity, and the one left, the
class `1`, is `E` itself.

**Analogy** (analogy only). A selection rule. The square classes are the possible "charges" of a point; the norm is
one conserved quantity and kills two of the four; the parity of the coordinates modulo 4 is a second, and kills the
third. Only the neutral state is allowed, so nothing new can be made by halving: `E(ℚ) = 2E(ℚ)`.

**Sources.** That `X₁(11)` has only its five rational cusps is Billing and Mahler
(1940, `[source, S]`: `docs/batches/S51-sources.md` §2), and it is the statement that no elliptic curve over `ℚ` has a
rational point of order 11 (the moduli reading is `[source, S]`, not formalised). Descent by intersections of two
quadrics is classical (Cassels, *Lectures on Elliptic Curves*, `[memory]`). Done here: the formal proof, and the
route, in which the local condition at 2 is replaced by a descent on the coordinates.

**Ladder line.**
- **Rung.** Rank 0, the bottom rung of the point ladder, now in Lean for 11a3, with no named input. S51 had ranks
  1, 2, 3 in Lean and rank 0 only by script.
- **Twin.** On the cycle ladder the bottom rung is `ρ = 2` for a product of non-isogenous curves
  (`finrank_hodgeClasses_two`): no extra class, as here no extra point.
- **The eta quotient.** `E = X₁(11)`, and its five rational points are cusps (`[source, S]`). On the quotient
  `X₀(11)` (11a1) the cuspidal group has order `n₁₁ = 5` and carries the divisor `5(0) − 5(∞)` of
  `(η(z)/η(11z))¹²` (S48 7(b)).
- **Landscape.** The field of discriminant `−44` belongs to the level 11: `−44 = −4·11`.

**Ledger rows** (S52).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1: the descent image of 11a3 is trivial | `E(ℚ) = 2E(ℚ)`, rank 0, `#E(ℚ) = 5` | pursued: `finrank_point_curve11a3`, `card_point_curve11a3` | `ParityDescent/Rank11.lean` |
| Step 1: rank 0 for 11a3 | rank 0 for 11a1 (Cremona; TauCeti's `curve11a2`), the curve of S48's `BSDInputs11`, by the 5-isogeny `X₁(11) → X₀(11)` | pursued, step 1(b): `isogeny11`, `finrank_point_curve11a2`, `birchSwinnertonDyer_11a1_of_three` | `ParityDescent/Isogeny11.lean`, `BirchSwinnertonDyer/Curve11ThreeInputs.lean` |
| Step 1: `Sel₂` | `range μ = ⊥` is proved, not `Sel₂ = 1`: the Selmer group of TauCeti is defined by completions, and the parity lemma is about rational coordinates. `Sel₂(11a3) = 1` needs the same lemma over `ℚ₂` (the forms have no primitive zero modulo 4, so none over `ℤ₂`) | pursued, step 1(c): `selmerGroup₂_curve11a3Model_eq_bot` | `ParityDescent/Selmer11.lean` |
| Step 1: the method | the same coordinates give `C_m` for every unramified class `m` of a curve `y² + y = cubic`; a class is excluded when its pair of quadrics has no primitive zero modulo a power of 2. For 37a1 the real place did this job; the parity route may do it too | pursued, step 1(d): it does (`card_selmerGroup₂_curve37Model_le_two_anyLoc`) | `ParityDescent/Parity37.lean` |
| Step 1: `X₁(11)(ℚ)` has five points | no elliptic curve over `ℚ` has a rational point of order 11 (Billing–Mahler), given the moduli interpretation | out of scope: the moduli interpretation of `X₁(11)` is not formalised here | — |
| Step 1: `Descent/ShaTwo.lean`'s identity `#Sel₂ = 2^r·#E[2]·#Ш[2]` | with `Sel₂(11a3) = 1` it would give `Ш(11a3)[2] = 0` | pursued, step 1(c): `sha_torsionBy_two_curve11a3Model` | `ParityDescent/Selmer11.lean` |

## Step 1(b): the 5-isogeny `X₁(11) → X₀(11)`, rank 0 for 11a1, and BSD from three inputs (27 Nov 2026)

`tau-track/TauTrack/ParityDescent/Isogeny11.lean`, `BirchSwinnertonDyer/Curve11ThreeInputs.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build`
passes. Named inputs of the last theorem: three (below). Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1(b)". The
cofactor was found by a short script (polynomial division, a certificate search); Lean checks it.

**Where we came from, where we are going.** The level 11 has been with the project since the June corpus: the form
`η(z)²η(11z)²`, the 5 of S35–S36 (`ElevenFive/`), the congruence `τ(n) ≡ a_n (mod 11)` (S48 7(a)), and S48's BSD
theorem for 11a1 from four named inputs. One of the four was the rank. S51 checked it by script and recorded a wall
(CS-R1). Step 1 removed the wall for the neighbouring curve 11a3; this step carries the result across to 11a1 along
the map that forgets a point of order 11 down to its subgroup. Three inputs are left, and steps 2 and 3 (modular
symbols, the newform) are aimed at them.

**Objects and morphisms.**
- `E₃ : y² + y = x³ − x²` (11a3, `X₁(11)`), and `E₁ : y² + y = x³ − x² − 10x − 20` (Cremona's 11a1, `X₀(11)`;
  TauCeti's `curve11a2` and S48's `E11Q`, because TauCeti uses LMFDB labels).
- `Φ = {∞, (0, 0), (0, −1), (1, 0), (1, −1)} ⊂ E₃(ℚ)`, the subgroup of order 5 (all of `E₃(ℚ)`, by step 1).
- **The function field** `ℚ(E₃)` (old: "the field of rational functions on the curve"): fractions of polynomials in
  `x` and `y`, with `y² + y = x³ − x²`.
- **An isogeny** `E₃ → E₁` (old: "a rational map that is a homomorphism"), in TauCeti's form: a homomorphism of
  fields `ℚ(E₁) → ℚ(E₃)` going the other way (the *pullback*: a function on `E₁` becomes a function on `E₃` by
  composing with the map), which sends the point at infinity to the point at infinity.
- **Vélu's formulas** (1971): for a finite subgroup `Φ`, add up a function over its translates. Here
  - `X′ = x + 1/x² + 2/(x − 1) + 1/(x − 1)²`,
  - `Y′ = y − (2y + 1)·(1/x³ + 1/(x − 1)³ + 1/(x − 1)²)`.
  The poles of `X′` are at `x = 0`, `x = 1` and infinity: the five points of `Φ`, each a double pole, so the map has
  degree `10/2 = 5` `[hand]`.

**Result** `[Lean]`.
- `equation_veluX11_veluY11`: **`Y′² + Y′ = X′³ − X′² − 10X′ − 20` in `ℚ(E₃)`.** Over the common denominator
  `D = x(x − 1)`, with `X′ = N_X/D²` and `Y′ = N_Y/D³`, it is
  `N_Y² + N_Y·D³ − N_X³ + N_X²D² + 10N_XD⁴ + 20D⁶ = c(x)·(y² + y − x³ + x²)` (`velu11_cleared`), with
  `c(x) = x¹² − 6x¹¹ + 11x¹⁰ − 12x⁹ + 31x⁸ − 54x⁷ + 61x⁶ − 60x⁵ + 76x⁴ − 84x³ + 60x² − 24x + 4`.
- `infinityPlace_veluX11`: `X′` has a double pole at infinity; `transcendental_veluX11`.
- `isogeny11 : Isogeny W3 W1`: the isogeny `E₃ → E₁`.
- `finrank_point_curve11a2`: **the rank of 11a1 over `ℚ` is 0**, by TauCeti's `finrank_pointModTorsion_eq`
  (isogenous curves have the same rank) and step 1.
- `birchSwinnertonDyer_11a1_of_three`: **BSD for 11a1 in TauCeti's form from three named inputs**
  (`BSDInputs11Three`): modularity, Manin's statement on the period lattice (`maninLattice`, row 7′), `Ш` trivial.
  S48 needed four.
  *Correction, 27 Nov 2026 (queue row 7).* As first committed, the Lean field was S48's older equation
  `maninConstant : Ω = 5·L(f, 1)` (row 7, which S51's finding F2 had shown to be half of the conclusion), while this
  entry said row 7′. An external reviewer found the mismatch. The structure now carries `maninLattice`, and the
  equation is derived (`BSDInputs11Three.realPeriod_eq`). See "Queue row 7" below.

**The three inputs** (unchanged from S48 and S51; `docs/batches/S51-inputs.md`, rows 6, 7′, 9). None contains the
conclusion: each is a statement about one object (the `L`-series, a period, `Ш`), and the conclusion needs all
three with the proved rank, torsion and Tamagawa number. None is proved here.

**Worked example.** Take `x = 2` on `E₃`: `y² + y = 4`, so `2y + 1 = ±√17`.
- `X′ = 2 + 1/4 + 2 + 1 = 21/4`.
- `2Y′ + 1 = (2y + 1)(1 − 2/8 − 2 − 2) = −(13/4)(2y + 1)`, so `(2Y′ + 1)² = 169·17/16 = 2873/16`.
- On `E₁`: `4(X′³ − X′² − 10X′ − 20) + 1 = 4·2857/64 + 1 = 2873/16`. The two agree.
- The five rational points of `E₃` all go to infinity (they are the poles). So the five rational points of `E₁`
  are not images of rational points of `E₃`: the map on rational points is zero, and both groups are `ℤ/5`.

**The picture.** `X₁(11)` is a five-sheeted cover of `X₀(11)`: over a point "an elliptic curve with a subgroup of
order 11" lie the five ways (up to sign) of choosing a generator. `Φ` permutes the sheets, and `X′`, `Y′` are the
simplest functions that do not see the permutation, since they are sums over it. A homomorphism between curves
cannot change the rank, because composing with the map back (the dual isogeny) is multiplication by 5, which loses
only torsion.

**Analogy** (analogy only). Averaging over a symmetry group to get an invariant: `X′` is `x` averaged over the five
translations, as a crystal's density is an average over lattice translations. The quotient curve is the unit cell.

**Ladder line.**
- **Rung.** Rank 0 for 11a1, in Lean, and BSD at the bottom rung now rests on three inputs.
- **Twin.** On the cycle side the graph of an isogeny is itself a cycle on `E₃ × E₁`: `ρ(E₃ × E₁) = 3`, from
  `finrank_hodgeClasses_three` once `Hom(E₃, E₁) = ℤ` is known. The isogeny built here is that class's source.
- **The eta quotient.** `(η(z)/η(11z))¹²` is a function on `X₀(11) = E₁` with divisor `5(0) − 5(∞)` (S48 7(b)). Its
  pullback to `E₃` along `isogeny11` is a function on `X₁(11)`: not computed.
- **Landscape.** The 5 of level 11 appears a third time: `n₁₁ = 5`, `#E(ℚ) = 5`, and the degree of this map.

**Ledger rows** (S52, step 1(b)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1(b): `isogeny11` | rank 0 for 11a1; `BSDInputs11.rank` is a theorem | pursued: `finrank_point_curve11a2`, `birchSwinnertonDyer_11a1_of_three` | `ParityDescent/Isogeny11.lean`, `BirchSwinnertonDyer/Curve11ThreeInputs.lean` |
| Step 1(b): rank 0 and S48's `card_torsion_curve11a2` | `#E₁(ℚ) = 5` | pursued, step 1(c): `card_point_curve11a2` | `BirchSwinnertonDyer/Curve11ThreeInputs.lean` |
| Step 1(b): the isogeny has degree 5 and kernel `Φ` | TauCeti's `degree_veluIsogeny` and `ker_veluIsogeny` hold for `veluIsogeny`; for `isogeny11` they need the identification with it (`eq_veluCurve_of_equation`, with Vélu's sums evaluated) | out of scope for S52: the rank needs only that the map is not zero | — |
| Step 1(b): the graph of `isogeny11` | a divisor class on `E₃ × E₁`, the third class of `ρ = 3` (S51 5(a) on complex tori) | recorded; joining TauCeti's algebraic isogenies to S51's lattice model is CS5-type work | — |
| Step 1(b): the pullback of `(η(z)/η(11z))¹²` to `X₁(11)` | its divisor is supported on the cusps of `X₁(11)`, among them the five rational points | recorded as a lead | Leads |
| Step 1(b): three inputs left | modularity and the Manin constant are statements about modular symbols and the newform: steps 2 and 3 | later steps | 2, 3 |

## Step 1(c): the 2-Selmer group of 11a3 is trivial, and `Ш(11a3)[2] = 0` (27 Nov 2026)

`tau-track/TauTrack/ParityDescent/Selmer11.lean` (with new lemmas in `ParityDescent/ParityObstruction11.lean`, and `eq_one_or_eq_unitEta`
split out in `ParityDescent/Rank11.lean`): `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24629 jobs). Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1(c)".

**Where we came from, where we are going.** Step 1 showed that the class `η` is not the shadow of a *rational*
point. That gives the rank. The Selmer group and `Ш` ask a finer question, the one S51's stage 9(e) answered for
37a1, 389a1 and 5077a1: is `η` the shadow of a point over every completion of `ℚ`? If it were, `η` would be an
element of `Ш`: a curve with points everywhere locally and none globally. This step shows it already fails at 2.
With it the level-11 rung has everything the higher rungs have (rank, torsion, `Sel₂`, `Ш[2]`). Next is 1(d): the
same method on 37a1, where S51 used the real numbers.

**Objects and morphisms.**
- **The completion `ℚ₂`** (the 2-adic numbers; in Lean `v.adicCompletion ℚ` for the place `v = 2`) and its
  **valuation ring** `ℤ₂` (old: "the 2-adic integers"): the elements of size at most 1. Every element of `ℚ₂` is in
  `ℤ₂` or has its inverse there.
- **Reduction** `ρ : ℤ₂ → ℤ/4`, a ring homomorphism (Mathlib's `PadicInt.toZModPow 2`, carried to the completion by
  `PadicInt.adicCompletionIntegersEquiv`).
- **The local condition at a field `L ⊇ ℚ`** (TauCeti's `localCondition L`): the square classes of `K` whose image
  over `L` is the shadow of a point of `E(L)`.
- **The 2-Selmer group** `Sel₂`: the classes of square norm that satisfy the local condition at every completion.
  It contains the shadows of rational points. **`Ш[2]`** is what is left over:
  `#Sel₂ = 2^rank·#E(ℚ)[2]·#Ш[2]` (S51 `Descent/ShaTwo.lean`).

**Result** `[Lean]`.
- `exists_scaling`: four elements of `L`, not all zero, can be divided by one of them so that all lie in the
  valuation ring and one of them is `1`.
- `no_point_of_valuationSubring`, `no_one_of_valuationSubring`: the two systems of step 1 have no solution over a
  field with a valuation ring `O` and a homomorphism `O → ℤ/4`. `cubic44_ne_zero_of_valuationSubring`: the cubic
  `β³ − 2β² + 2` has no root there.
- `unitEta_notMem_localCondition`: `[η]` fails the local condition at such a field.
- `selmerGroup₂_curve11a3Model_eq_bot`: **`Sel₂ = 1`** for the model of 11a3, for every auxiliary family of local
  conditions.
- `sha_torsionBy_two_curve11a3Model`: **`Ш[2] = 0`** for TauCeti's `Ш` of the model.
- `card_point_curve11a2`: `#E(ℚ) = 5` for 11a1 (rank 0 from step 1(b), torsion from S48).

**Worked example: the descent in one step.** Over `ℚ` step 1 halved a solution again and again. Over `ℚ₂` one
normalises first. Take `(U, V, W, D) = (1/2, 3, 5/4, 1)`. The 2-adic sizes are `2, 1, 4, 1`; the largest belongs to
`W = 5/4`. Divide by it: `(2/5, 12/5, 1, 4/5)`. All four are now 2-adic integers and one of them is `1`. Their
reductions modulo 4 are `(2, 0, 1, 0)` (since `1/5 ≡ 1`). The equations are homogeneous, so they still hold; modulo 4
they would force all four reductions to be even; `1` is odd. So no solution, whatever the equations' right sides.

**The picture.** The curve `C_η` (two quadrics in projective 3-space) has no point over `ℚ₂`. Projective space over
`ℚ₂` is compact: every point has coordinates in `ℤ₂` with one coordinate equal to 1. So "no point modulo 4 with a
unit coordinate" is the whole story, and the infinite descent of step 1 is this compactness unrolled.

**Analogy** (analogy only). Normal ordering before taking a limit: divide by the largest scale so that nothing
blows up, then read off the leading behaviour. The 2-adic numbers make the "largest scale" well defined.

**Ladder line.**
- **Rung.** The bottom rung now has `Sel₂` and `Ш[2]` in Lean, as the rungs 1, 2, 3 have from S51.
- **Twin.** `Ш` for points is the Brauer group for cycles (S51 5(d), 12(D)): a class that is everywhere locally
  trivial. Here it is 2-torsion-free; over `𝔽_p(E)` the twin statement was `#Br` odd.
- **The eta quotient.** Not used.
- **Landscape.** The obstruction lives at the prime 2 because the descent is by 2; the level 11 enters only
  through the field of discriminant `−44`.

**Ledger rows** (S52, step 1(c)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1(c): `Sel₂(11a3) = 1` | `Ш(11a3)[2] = 0` | pursued: `sha_torsionBy_two_curve11a3Model` | `ParityDescent/Selmer11.lean` |
| Step 1(c): `Ш[2] = 0` for 11a3 | `Ш[2] = 0` for 11a1: `Ш[2]` is not an isogeny invariant in general, but the isogeny has odd degree 5, so the 2-parts agree `[hand]` | open: needs the map on `Ш` along `isogeny11` (TauCeti has `Ш` and isogenies) | step 1(e), not started |
| Step 1(c): `BSDInputs11Three.sha` asks `#Ш(11a1) = 1` | the 2-part would follow from the row above; the odd part needs Euler systems and the Eisenstein ideal (S51 Leads) | recorded | S51 Leads |
| Step 1(c): the lemmas are stated for any field with a valuation ring reducing modulo 4 | they apply to every finite extension of `ℚ₂` in which 2 is unramified; a base field other than `ℚ` | recorded, no use yet | — |
| Step 1(c): `exists_scaling` | the same normalisation gives "no primitive zero modulo `p^k` implies no zero over `ℚ_p`" for any homogeneous system: the tool for 1(d) and for the cubes lead (modulo 9) | later steps | 1(d), queue row 6 |

## Step 1(d): on 37a1 the cut at the real place is replaced by parity at 2 (27 Nov 2026)

`tau-track/TauTrack/ParityDescent/Parity37.lean`, `ParityDescent/CubicCoords.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build`
passes (24633 jobs). Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1(d)". The forms and the
answer were found by two short searches (certificate searches, seconds); Lean proves the statements.

**Where we came from, where we are going.** S51 stage 9(c) proved rank 1 for 37a1. Its last cut used the real
numbers: among the four unramified classes of square norm, two are negative at the smallest real root of the cubic,
and a point's shadow cannot be. For 11a3 the real numbers could cut nothing, which is what made S51 record a wall,
and step 1 found the cut at 2 instead. The question of this step was whether the cut at 2 is a special feature of
level 11 or the general mechanism. It is the mechanism: at 37 it removes exactly the classes the real place
removed. So one method, norm plus parity at 2, now gives the Selmer group on both rungs, and `Sel₂` of 37a1 no
longer depends on which auxiliary places are supplied. Step 1 is complete; step 2 (modular symbols) is next.

**Objects and morphisms.**
- `W : y² = x³ − x + 1/4` (37a1), `θ = 2T` with `θ³ − 4θ + 2 = 0`, `K = ℚ(θ)` totally real of discriminant 148,
  unit rank 2. The unramified classes `A(∅, 2)` number `2³ = 8`.
- Of square norm: four, `1`, `t`, `p`, `tp`, with **`t = θ − 1`** (a unit of norm 1) and `p = μ(0, 0)`, the shadow
  of the point `(0, 0)`.
- **The local condition at `ℚ₂`** is a subgroup of the square classes (TauCeti's `localCondition`), and it contains
  the shadow of every rational point.
- **Coordinates** `4s = U + Vθ + Wθ²` in `L[T]/(f)` for any field `L ⊇ ℚ` (`exists_coords_cubic`, now stated for
  every monic cubic), in which `16(θ − 1)s² = r₀ + r₁θ + r₂θ²` with
  - `r₀ = −U² − 2V² − 8W² − 4UW + 4VW`,
  - `r₁ = U² + 4V² + 18W² − 2UV + 8UW − 12VW`,
  - `r₂ = −V² − 6W² + 2UV − 2UW + 8VW`.

**Result** `[Lean]`.
- `no_point37_of_valuationSubring`: the system `r₂ = 0`, `2r₁ + D² = 0` (that is, "`x − T = t·s²`") has no solution
  over a field with a valuation ring reducing modulo 4. `no_one37_of_valuationSubring`: `t` is not a square there.
- `unitT37_notMem_localCondition`: **`[t]` fails the local condition at 2.**
- `two_mul_card_le_of_notMem`: a subgroup that misses an element of a larger one has at most half its size.
- `card_selmerGroup₂_curve37Model_le_two_anyLoc`: **`#Sel₂ ≤ 2` for every family of auxiliary local conditions**:
  `8 → 4` by the norm (it misses `−1`), `4 → 2` by parity at 2 (it misses `t`).
- `card_selmerGroup₂_curve37Model_eq_two_anyLoc`: `#Sel₂ = 2`, for every such family.

**The cog that saves a computation.** Two classes had to go, `t` and `tp`. For `tp` the search found that the
obstruction only appears modulo 16, which would have been a check over `16⁴ = 65536` cases. It is not needed. The
local condition is a *group* and contains `p` (a rational point is a 2-adic point). If it contained `tp` it would
contain `tp·p⁻¹ = t`. So excluding `t` excludes `tp`, and in the count this is the step `4 → 2`: a subgroup of the
four that misses one element has at most two.

**Worked example.** The system modulo 4, in lowest terms `(a, b, c, d)`:
- `r₂ ≡ −b² − 2c² + 2ab − 2ac (mod 4)`, so `b` is even; then `r₂ ≡ −2c² − 2ac`, so `c(a + c)` is even.
- `2r₁ + d² ≡ 2a² + 4(…) + d² (mod 4)` with `b` even: `2a² + d² ≡ 0`, so `d` is even and then `a` is even.
- With `a` even, `c(a + c)` even gives `c` even. All four are even: not lowest terms.

**The picture.** Each of the four classes is a curve of genus 1 in space, cut out by two quadrics. The real place
asks whether the curve has real points with the right sign; the prime 2 asks whether it has points modulo 4. For
`t` both answers are no. They are different tests of the same curve, and a curve with a rational point passes
every test: this is the local–global principle read backwards. At level 11 only the second test was available.

**Analogy** (analogy only). Two detectors on one beam line. The real place is a detector that reads a sign; the
prime 2 is one that reads a parity. An event that either detector vetoes is not a rational point.

**Ladder line.**
- **Rung.** Rank 1 (S51) is unchanged. `Sel₂` of 37a1 is now 2 with no real condition, by the method of rung 0.
- **Twin.** On the cycle ladder the Hodge classes were cut by one condition (type `(k, k)`); here two different
  local conditions cut the same class, and either suffices.
- **The eta quotient.** Not used.
- **Landscape.** Both curves are `y² + y = cubic`, for which `θ = 2x` is Eisenstein at 2: one prime above 2, where
  the parity lives.

**Ledger rows** (S52, step 1(d)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1(d): `#Sel₂(37a1) = 2` for every auxiliary family | `Ш(37a1)[2] = 0` without the tower `ℚ → ℚ_∞ → ℝ` of S51 9(e)(ii) | recorded: S51's theorem stands; a second proof would be three lines with `ShaTwo.sha_torsionBy_two_eq_bot` | — |
| Step 1(d): the method works at 11 and at 37 | a general statement for `y² + y = x³ + a₂x² + a₄x + a₆`: the classes of square norm in `A(∅, 2)`, each tested by a pair of quadrics modulo a power of 2 | lead: at 389a1 and 5077a1 no class is excluded (S51: `Sel₂` is filled by points), so the test must pass there | Leads |
| Step 1(d): for `tp` the obstruction first appears modulo 16 | the level of the obstruction is not bounded by 4 in general; the group structure avoided it here | recorded | this entry |
| Step 1(d): `exists_coords_cubic` is generic | `ParityDescent/Selmer11.lean`'s copies for 11a3 could be replaced by it | out of scope: tidying | — |

## Step 2(a): the Hecke relation on every path between cusps (27 Nov 2026)

`tau-track/TauTrack/ManinSymbols/HeckeRelation.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes. Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 2(a)". Search first: TauCeti has abstract modular symbols with
Hecke operators (`ModularSymbols/Hecke/`) and period maps; our S36 files (`Manin/LevelN.lean`) have the integrals
`∫_a^b f` of a cusp form, Manin's relation along the path `0 → i∞`, and the symbols with their two relations. Neither
has the Hecke operator acting on the integral symbols.
*Correction, 27 Nov 2026 (audit, `docs/batches/S55-progress.md`).* Wrong for TauCeti. `ModularSymbols/Period/Hecke.lean` has
`TauCeti.ModularSymbols.periodMap_heckeTCuspNat`: at level `Γ₁(N)` the period map intertwines `T_n` on cusp forms with
the transpose of `T_n` on symbols (the double-coset form is `periodMap_heckeSlashCuspFormEnd`). With `periodMap_symbol`
and `heckeSymbol_symbol_eq_sum_of_rightCosets` (any coset representatives), in weight 2 this is the Hecke relation
on every path between cusps. Our `ManinSymbols/HeckeRelation.lean` is the case with explicit representatives on S36's integrals.

**Where we came from, where we are going.** S35–S36 found the 5 of level 11 as a statement about paths: five times
the path from `0` to `i∞` is a closed path on `X₀(11)`, because `1 + 2 − a₂ = 5`. That used the Hecke operator `T₂`
along one path. S51 stage 7 computed by script, for levels 11, 23, 37, 389, the exact rational numbers
`L(E, 1)/Ω`, among them `0` for 389a1, the curve of rank 2. That zero is not forced by a sign: the sign of 389a1 is
`+1`. It comes from linear algebra on Manin symbols with `T₂`. To have it in Lean we need `T₂` on every symbol, and
for that the Hecke relation along every path. This step proves it. Steps 2(b)–(d) turn it into the formula on symbols
and then into the vanishing at 37 and at 389.

**Objects and morphisms.**
- A **cusp** is a point of `ℚ ∪ {∞}`; a **path** `{a, b}` between cusps carries the number `∫_a^b f(z) dz`
  (`cuspIntegral f a b`), for a weight-2 cusp form `f` on `Γ₀(N)`. Paths add (`{a, b} + {b, c} = {a, c}`) and are
  unchanged by `Γ₀(N)`.
- The **Hecke operator** `T_p` on forms, `p ∤ N`: `T_p f = f|diag(p, 1) + Σ_{j<p} f|(1 j; 0 p)`. On points of the
  upper half-plane the `p + 1` matrices are `z ↦ pz` and `z ↦ (z + j)/p`.
- A **Manin symbol** (S36 `sym f g`): the path `{g0, g∞}` for `g ∈ SL₂(ℤ)`. With `g = (a b; c d)` it runs from
  `b/d` to `a/c`.
- The **projective line over `ℤ/N`**: the bottom rows `(c : d)` up to scaling. For `N` prime it has `N + 1` points:
  `(1 : t)` for `t` modulo `N`, and `(0 : 1)`.

**Result** `[Lean]`.
- `hecke_cuspIntegral`: if `T_p f = λ f` with `p ∤ N`, then for all cusps `a`, `b`:
  **`λ·∫_a^b f = ∫_{pa}^{pb} f + Σ_{j<p} ∫_{(a+j)/p}^{(b+j)/p} f`.**
- `sym_eq_of_bottom_row`: the symbol of `g` depends only on `(c : d)` modulo `N`.
- `sym_eq_rowMat`, `sym_eq_one`, `sym_rowMat_congr`: every symbol equals the standard symbol of `(0 −1; 1 t)`
  (bottom row `(1 : t)`, `t` modulo `N`) or of the identity (bottom row `(0 : 1)`), and `sym_one`: the latter is
  `∫₀^{i∞} f`.

**Worked example.** `p = 2`, the path `{0, ∞}`. The three matrices send it to `{0, ∞}` (doubling), `{0, ∞}`
(halving) and `{1/2, ∞}` (halving after a shift). So `λ·I = 2I + ∫_{1/2}^{∞} f = 3I − ∫_0^{1/2} f`, with
`I = ∫₀^{i∞} f`: `(3 − λ)·I = ∫₀^{1/2} f`, S36's `manin_relation`. With `λ = −2` (levels 11, 37, 389) this is
`5I = ∫₀^{1/2} f`, and `{0, 1/2}` is a closed path. For another path, `{0, 1/3}` goes to `{0, 2/3}`, `{0, 1/6}` and
`{1/2, 2/3}`.

**The picture.** `T₂` is a correspondence: each point `z` is sent to three points, `2z`, `z/2` and `(z + 1)/2`
(the three lattices of index 2). A path is sent to three paths. An eigenform is a way of weighing paths for which
the three images together weigh `λ` times the original. S36 used this for one path; now it holds for every path, so
it can be iterated and combined.

**Analogy** (analogy only). A transfer matrix: `T₂` moves weight from a path to its three images, and an eigenform
is a stationary weighing up to the factor `λ`.

**Ladder line.**
- **Rung.** Aimed at rung 2 of the point ladder: the analytic side `L(E, 1) = 0` for 389a1, to stand beside the
  rank 2 proved in S51.
- **Twin.** On the cycle side the Hecke operators are themselves cycles (S48 stage 4, the isogeny cycles `T_n` on
  `E × E`); here the same correspondences act on paths.
- **The eta quotient.** S51 stage 7: the Eisenstein part of the symbols is the winding of the eta quotient
  (`Φ_N`); the eigenvalue `1 + p` belongs to it, and `1 + p − λ` measures the distance from it.
- **Landscape.** For `Δ` the same relation with `λ = τ(p)` holds in weight 12.

**Ledger rows** (S52, step 2(a)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 2(a): `hecke_cuspIntegral` at `p = 2` on the path `{g0, g∞}` | the three images are one or two unimodular paths each, four in all: `T₂` on symbols | later step | 2(b) |
| Step 2(a): symbols depend on `(c : d)` | at a prime level the symbols are `N + 1` complex numbers with the 2-term and 3-term relations and the `T₂` relation: a finite linear system | later step | 2(b), 2(c) |
| Step 2(a): the relation holds for every prime `p ∤ N` | `T₃` on symbols, to separate eigenforms where `T₂` does not | recorded: not needed at 37 and 389, where `a₂ = −2` is a simple root (S51 stage 7, by script) | — |
| Step 2(a): the statement is for integrals of one form | the same for TauCeti's abstract modular symbols and their period pairing | in TauCeti already (`periodMap_heckeTCuspNat`; corrected 27 Nov 2026, audit) | — |

## Step 2(b): `T₂` on Manin symbols (27 Nov 2026)

`tau-track/TauTrack/ManinSymbols/HeckeTwo.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24637 jobs).
Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 2(b)". The formula is Merel's (the four
"Heilbronn matrices" at 2; `[memory]` for the attribution: Merel 1994, and Stein's book §8.3); the proof here was
worked out by hand from step 2(a) and is not copied from a source.

**Where we came from, where we are going.** Step 2(a) gave the Hecke relation along any path. A Manin symbol is a
special path, the image `{g0, g∞}` of the edge from `0` to `∞` under a matrix of determinant 1. Its three images
under `T₂` are paths of matrices of determinant 2, which are not symbols. This step cuts each of them back into
symbols. The result is a closed rule on the finite set of symbols: at a prime level `N` there are `N + 1` unknowns,
and `T₂` acts on them by a formula with four terms. Step 2(c) will solve the resulting linear system at level 37,
and 2(d) at level 389.

**Objects and morphisms.**
- `R(c : d)` (`rowSym f c d`): the symbol of a point `(c : d)` of the projective line over `ℤ/N`, `N` an odd
  prime; it is `∫_{g0}^{g∞} f` for any `g ∈ SL₂(ℤ)` with bottom row `(c, d)` (`sym_eq_rowSym`), and `R(kc : kd) =
  R(c : d)` (`rowSym_mul`).
- An **integer matrix of determinant 2**, `M = (p q; r s)`. Modulo 2 it has rank 1, so exactly one of three things
  happens: the first column is even; the second column is even; the two columns are congruent and odd.
- The **path of `M`**: from `M·0 = q/s` to `M·∞ = p/r`. The ends depend only on the columns up to scaling
  (`smul_zero_eq_of_col`, `smul_infty_eq_of_col`).

**Result** `[Lean]`.
- `path_of_col_one_even`: if `p = 2p′`, `r = 2r′`, the path of `M` is the symbol of `(p′ q; r′ s)`.
- `path_of_col_two_even`: if `q = 2q′`, `s = 2s′`, it is the symbol of `(p q′; r s′)`.
- `path_of_cols_congr`: if `p + q = 2u`, `r + s = 2v`, the path passes through the cusp `u/v` and is the sum of the
  symbols of `(u q; v s)` and `(p u; r v)`.
- `hecke_two_rowSym`: **for `T₂ f = λ f` and every `g ∈ SL₂(ℤ)` with bottom row `(c, d)`:
  `λ·R(c : d) = R(c : 2d) + R(2c : d) + R(2c : c + d) + R(c + d : 2d)`.**

**Worked example.** `g = 1`, the symbol `R(0 : 1) = ∫₀^{i∞} f = I`. The formula gives
`λ·I = R(0 : 2) + R(0 : 1) + R(0 : 1) + R(1 : 2) = 3I + R(1 : 2)`, so `(λ − 3)·I = R(1 : 2)`. And `R(1 : 2)` is
the symbol of `(0 −1; 1 2)`, the path from `−1/2` to `0`. Compare step 2(a): `(3 − λ)·I = ∫₀^{1/2} f`. The two
agree because the path `{−1/2, 0}` is the path `{1/2, 1}` shifted by 1, and `{0, 1}` weighs nothing.
For the three matrices behind it: `diag(2, 1)` has first column even (`c = 0`), `(1 0; 0 2)` has second column even
(`b = 0`), and `(1 1; 0 2)` has both columns odd in the top row and splits at the cusp `1/1`.

**The picture.** A symbol is an edge of the tessellation of the upper half-plane by ideal triangles (the Farey
tessellation). A matrix of determinant 2 sends the edge `{0, ∞}` to a geodesic that is either an edge again (two
cases) or the diagonal of an ideal quadrilateral made of two triangles (the third case). The diagonal is replaced
by two sides of the quadrilateral, passing through the cusp `u/v`. Three images, one of which is a diagonal: four
edges.

**Analogy** (analogy only). Coarse-graining on a lattice: the doubled or halved path is redrawn on the original
grid, and where it cuts a cell diagonally it is replaced by two edges of the cell.

**Ladder line.**
- **Rung.** Towards rung 2: the linear system whose solution gives `L(E, 1) = 0` for 389a1.
- **Twin.** The same four-term formula acts on the homology of the modular curve, where the Hodge classes of
  `E × E′` come from Hecke correspondences (S48 stage 4).
- **The eta quotient.** The constant function `R ≡ 1` is not a solution (it fails the 2-term relation), but the
  Eisenstein symbol of S51 stage 7 satisfies the formula with `λ = 3 = 1 + 2`.
- **Landscape.** `2` plays the part it played in step 1: the cases are the three non-zero vectors of `𝔽₂²`.

**Ledger rows** (S52, step 2(b)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 2(b): `hecke_two_rowSym` | with the 2-term and 3-term relations in terms of `R`, a finite linear system on `N + 1` unknowns for each eigenvalue `λ` | later step | 2(c) |
| Step 2(b): the formula is stated for bottom rows of matrices | every point `(c : d)` of the projective line is such a row (`rowMat`, or the identity), so it holds at every point | later step: one line in 2(c) | 2(c) |
| Step 2(b): the three determinant-2 cases | the same analysis at an odd prime `p` has `p + 1` matrices and continued-fraction splittings of length up to `log p` | out of scope for S52: `T₂` suffices at 37 and 389 | — |
| Step 2(b): `N` is assumed prime | for composite `N` the projective line over `ℤ/N` needs its own model | out of scope for S52: the ladder has prime levels | — |

## Step 2(c): a checked certificate, and level 37 (27 Nov 2026)

`tau-track/TauTrack/ManinSymbols/LinearSystem.lean`, `ManinSymbols/Level37.lean`: `[Lean]`, standard axioms, no `sorry`, no
`native_decide` (the certificate is checked by the kernel, `decide +kernel`); `lake build` passes (24641 jobs).
Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 2(c)". Certificate search:
`scripts/numerics/manin_certificate.py` (`docs/NUMERICS.md`).

**Where we came from, where we are going.** Steps 2(a) and 2(b) gave three kinds of linear relation among the
symbols of an eigenform. At a prime level `N` the unknowns are `N + 1` complex numbers, and one of them is the
integral `∫₀^{i∞} f`, which is `L(f, 1)` up to `2π`. If that unknown is a combination of the relations, it is zero.
Finding the combination is a computation; checking it is arithmetic. This step builds the checker once, for every
prime level, and runs it at level 37, where the answer is known another way (S51 stage 11: the sign of the
functional equation is `−1`). Level 389 is next: there the sign is `+1` and nothing but the relations gives the zero.

**Objects and morphisms.**
- **The unknowns** `Y₀, …, Y_N` (`stdSym f j`): `Y_j = R(1 : j)` for `j < N`, and `Y_N = R(0 : 1) = ∫₀^{i∞} f`.
- **A relation at a standard point** `(c, d)` (`(1, p)` or `(0, 1)`), with integer entries:
  - S: `R(d : −c) + R(c : d) = 0` (`two_term_rowSym`);
  - T: `R(c : d) + R(−d : c + d) + R(c + d : −c) = 0` (`three_term_rowSym`);
  - H: `R(c : 2d) + R(2c : d) + R(2c : c + d) + R(c + d : 2d) − e·R(c : d) = 0` (`hecke_intSym`).
- **A certificate line** (`Line`): a relation, a point, an integer multiplier `m`, and for each term the claimed
  index `j` of the unknown it equals. The claim "`R(u : v) = Y_j`" is checked by `valid`: `j = N` if `u ≡ 0`,
  and otherwise `j < N` with `u·j ≡ v (mod N)` (`intSym_eq_stdSym`).
- **A certificate**: a list of lines whose linear forms add up to `D·Y_N`, `D ≠ 0`.

**Result** `[Lean]`.
- `Line.evalForm_eq_zero`: a line with correct indices vanishes on the symbols of an eigenform.
- `cuspIntegral_eq_zero_of_certificate`: **if every line is correct and the lines add up to `D·Y_N` with `D ≠ 0`,
  then `∫₀^{i∞} f = 0`**, for every weight-2 cusp form `f` on `Γ₀(N)` with `T₂ f = e f`, `N` an odd prime.
- `cuspIntegral_eq_zero_level37`: **at level 37, `∫₀^{i∞} f = 0` for every `f` with `T₂ f = −2f`.** The
  certificate `cert37` has 16 lines and `D = 60` (28 lines with the first search; the search of step 2(d) is
  shorter).

**Worked example.** Three of the 16 lines, at the point `(1 : 0)`:
- `S 0 78 37 0`: the relation `R(0 : −1) + R(1 : 0) = 0`, that is `Y₃₇ + Y₀ = 0`, with multiplier 78.
- `T 0 (−18) 0 37 36`: `R(1 : 0) + R(0 : 1) + R(1 : −1) = 0`, that is `Y₀ + Y₃₇ + Y₃₆ = 0`, with multiplier `−18`.
- `H 0 (−12) 0 0 19 0 0`: `R(1 : 0) + R(2 : 0) + R(2 : 1) + R(1 : 0) + 2R(1 : 0) = 0`, that is
  `4Y₀ + Y₁₉ + Y₀ = 0` (`2·19 = 38 ≡ 1`), with multiplier `−12`.
Adding all 16 with their multipliers, every unknown cancels except `Y₃₇`, which is left with coefficient 60
(`78 − 18 = 60` from the two lines above; the other lines cancel `Y₀`, `Y₃₆`, `Y₁₉` and the rest).

**The picture.** The 38 symbols are the edges of the tessellation, folded up by `Γ₀(37)`: 38 edges on the surface
`X₀(37)`. The S relations say an edge reversed is its negative; the T relations say the three sides of a triangle
add to zero; the H relations say how a `−2`-eigenform weighs the images of an edge. Together they leave a
two-dimensional space of ways to weigh edges (the form's real and imaginary periods), and on that whole space the
edge from `0` to `∞` weighs nothing.

**Analogy** (analogy only). Kirchhoff's laws: the relations are loop and node laws on a network, and the
certificate is a combination of them that isolates one branch and shows that no current flows in it.

**What the theorem does not say.** It is about forms with `T₂ f = −2f`; that such a form exists at level 37 and
is the form of 37a1 is not proved in Lean (CS-L37, step 3). The certificate would not exist if the `−2`-eigenspace
contained a form with `L(f, 1) ≠ 0`.

**Ladder line.**
- **Rung.** Rung 1, the analytic side, by a second route: S51 used the sign, this uses the symbols. It is the
  rehearsal for rung 2.
- **Twin.** A certificate is to the vanishing of a period what an explicit cycle is to a Hodge class: a finite
  witness.
- **The eta quotient.** For `e = 3 = 1 + 2` (the Eisenstein eigenvalue) no certificate exists: the winding of the
  eta quotient is a solution with `Y_N ≠ 0` (S51 stage 7).
- **Landscape.** At level 11 the same system with `e = −2` leaves `Y_N ≠ 0`, and S36 found `5Y_N` in the period
  lattice.

**Ledger rows** (S52, step 2(c)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 2(c): the certificate theorem holds at every odd prime level and integer eigenvalue | level 389, `e = −2`: `∫₀^{i∞} f = 0` for the form of the rank-2 curve, where the sign is `+1` | later step | 2(d) |
| Step 2(c): `cuspIntegral_eq_zero_level37` | with a newform of level 37 in Lean it gives `L(37a1, 1) = 0` without the functional equation | done for the explicit form `cusp37a` (steps 3(d), 3(e): `L_cusp37a_one`, no input); the identification of `cusp37a` with the curve stays `Modularity37` | 3 |
| Step 2(c): `∫₀^{i∞} f = 0` | the order of vanishing is at least 1; order at least 2 at 389 needs the sign `+1` as well (S51 stage 11's parity) | later step | 2(d) |
| Step 2(c): the same checker with target `Y_N − q·(a closed-path combination)` | exact non-zero values such as `1/3` for 37b1 (`e = 0`) | recorded: needs the real period as a symbol combination; S36 did it at 11 | — |
| Step 2(c): the plain search does not finish at 389 in two minutes | a faster search: eliminate with S and T first, or solve modulo a prime and lift | later step | 2(d) |

## Step 2(d): level 389, the central value of the rank-2 form vanishes (27 Nov 2026)

`tau-track/TauTrack/ManinSymbols/Level389.lean`: `[Lean]`, standard axioms, no `sorry`; the certificate is checked by the
kernel in 36 seconds; `lake build` passes (24643 jobs). Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`,
"S52 step 2(d)". Certificate search: `scripts/numerics/manin_certificate.py 389 -2 cert389`, 0.45 seconds
(`docs/NUMERICS.md`).

**Where we came from, where we are going.** The June corpus found, from values of `L`-functions, that 389a1 looks
like a curve of rank 2. The Fugue audit and S51 made the two sides precise: S51 proved in Lean that `E(ℚ) ≅ ℤ²`
(stage 9(d)(ii)), and checked by script that `L(E, 1)/Ω = 0` exactly (stage 7) and that the leading coefficient
matches (stage 2). What was missing in Lean was any statement on the analytic side at rank 2. For 37a1 the zero of
`L` is forced by the sign `−1`. For 389a1 the sign is `+1` and no symmetry forces anything: the zero is a fact
about the periods. This step proves that fact from the relations among the Manin symbols, by the certificate
theorem of step 2(c). Next (2(e)): combine it with the even sign to get order at least 2 for a newform with the
coefficients of the curve.

**Objects and morphisms.** As in step 2(c), at `N = 389`: 390 unknowns `Y₀, …, Y₃₈₉`, with `Y₃₈₉ = ∫₀^{i∞} f`;
1170 relations (390 each of S, T, H with `e = −2`); a certificate is a list of relations with integer multipliers.

**Result** `[Lean]`.
- `cert389_ok`, `cert389_idx`, `cert389_sum`: the certificate `cert389` (370 lines, multipliers of at most three
  digits) has correct indices and adds up to `290·Y₃₈₉`.
- `cuspIntegral_eq_zero_level389`: **for every weight-2 cusp form `f` on `Γ₀(389)` with `T₂ f = −2f`,
  `∫₀^{i∞} f(z) dz = 0`.**

**Worked example.** The first three lines, at the point `(1 : 0)`: `S 0 320 389 0` (`Y₃₈₉ + Y₀ = 0`, multiplier
320), `T 0 (−30) 0 389 388` (`Y₀ + Y₃₈₉ + Y₃₈₈ = 0`, multiplier `−30`), `H 0 (−58) 0 0 195 0 0`
(`5Y₀ + Y₁₉₅ = 0`, since `2·195 = 390 ≡ 1`, multiplier `−58`). The coefficient of `Y₃₈₉` is `320 − 30 = 290`, and
no other line contains `Y₃₈₉`.

**The search, and why it is fast.** The first search eliminated all 1170 relations at once with exact fractions and
did not finish in two minutes. The second does it in two stages, as one would by hand: first the S and T relations,
which only say "reverse an edge" and "go round a triangle" and have coefficients 1, 2, 3; they leave 65 free
unknowns (`2g + 1` with `g = 32`, the rank of the homology of `X₀(389)` relative to its two cusps). Then the `T₂`
relations are read on those 65. Half a second.

**Witnesses that the theorem is not empty** (calibration, the same script): no certificate exists at level 11 with
`e = −2` (there `L(f, 1) ≠ 0`; S36 has `5·∫₀^{i∞} f` in the period lattice), at level 37 with `e = 0` (the form of
37b1, `L(f, 1) ≠ 0`), or at level 389 with `e = 3` (the Eisenstein eigenvalue). In each case the script reports
that `Y_N` is not in the span of the relations.

**The picture.** On the surface `X₀(389)`, of genus 32, the edge from `0` to `∞` is a path between the two cusps.
The form of the rank-2 curve gives every path a complex number. That this path gets `0` means: on the elliptic
curve, the image of the path from one cusp to the other closes up to a period that is zero, where for 11a1 it was
one fifth of a period. In BSD's dictionary a zero value at the centre is what makes room for points of infinite
order; S51 found two of them.

**Analogy** (analogy only). A resonance that is not required by any symmetry: an accidental degeneracy in a
spectrum is the sign that a hidden conserved quantity exists. Here the hidden quantity is the rank.

**What the theorem does not say.** It does not mention the curve: it is about cusp forms with `T₂ f = −2f`. That
the form of 389a1 is such a form needs modularity as an input (step 2(e)). It gives `L(f, 1) = 0`, not the order
of vanishing; and it is not a statement about BSD.

**Ladder line.**
- **Rung.** Rung 2, the analytic side: the central value vanishes with even sign. Beside S51's `E(ℚ) ≅ ℤ²`.
- **Twin.** On the cycle side a pole of order `ρ − 2` at the edge counted extra divisor classes; here a zero of
  order (at least) 2 at the centre goes with two independent points.
- **The eta quotient.** `n₃₈₉ = 97`, and 97 does not divide `3 − a₂ = 5`: the curve's form is not congruent to the
  Eisenstein series modulo 97 (S51 stage 7), so the vanishing owes nothing to the cuspidal group.
- **Landscape.** Level 11: `5Y_N` is a period. Level 37 (`a₂ = −2`) and 389: `Y_N = 0`. The same five,
  `1 + 2 − a₂`, multiplies `Y_N` in S36's relation at all three levels.

**Ledger rows** (S52, step 2(d)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 2(d): `∫₀^{i∞} f = 0` at level 389 for `T₂ f = −2f` | for a newform with the coefficients of 389a1: `L(f, 1) = 0`, and with the even sign the order of vanishing is at least 2 | later step | 2(e) |
| Step 2(d): order at least 2, and S51's rank 2 | "rank ≤ analytic order" for 389a1 would need the order to be exactly 2: `L″(E, 1) ≠ 0`, a non-vanishing statement (a numerical lower bound for a second derivative) | open; no route in sight without analysis of `L″` | Leads |
| Step 2(d): the two-stage search | the same at 5077 (rank 3, `N + 1 = 5078` unknowns) did not finish in 100 seconds; the sign there is `−1`, so `L(f, 1) = 0` is forced anyway, and the question at rank 3 is `L′(E, 1) = 0` (Gross–Zagier) | out of scope for S52 | — |
| Step 2(d): no certificate where the value is not zero | exact non-zero values (`1/5`, `1/3`) need a second unknown, the real period, as a symbol combination | recorded (S36 has `1/5`) | — |
| Step 2(d): the certificate has small multipliers (at most three digits, `D = 290 = 2·5·29`) | `5 = 1 + 2 − a₂`; the factors 2 and 29 are unexplained | lead | Leads |

## Step 2(e): under modularity, the `L`-function of 389a1 vanishes to order at least 2 (27 Nov 2026)

`tau-track/TauTrack/BirchSwinnertonDyer/AnalyticRank389.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24645
jobs). Named input: `Modularity389` (`docs/batches/S51-inputs.md`, row 13). Outline: `docs/PROOF-OUTLINES.md`, "S52 step
2(e)".

**Where we came from, where we are going.** S51 stage 11 proved, for 37a1 under a modularity input, that the order
of vanishing is odd and so at least the rank 1. Its only tool was the sign of the functional equation, which sees
the order modulo 2. At rank 2 the sign says "even", which allows 0. Step 2(d) supplied what the sign cannot: the
value at the centre is 0. This step joins the two for 389a1: even and not zero, so at least 2, which is the rank
S51 proved. With it the rank-2 rung has both sides in Lean, the algebraic one outright and the analytic one under
a named input. Step 2 is complete. Next is step 3 (the level-37 newform).

**Objects and morphisms.**
- A **newform** `f` of level 389, weight 2, trivial nebentypus (TauCeti's `Newform 389 2` with `f.χ = 1`): a
  normalised cusp form that is an eigenform of every Hecke operator, with `T_p f = a_p f`
  (`heckeTCuspNat_eq_qExpansion_coeff_smul`).
- **Re-reading on `Γ₀(389)`**: a trivial-nebentypus form on `Γ₁(389)` is a form on `Γ₀(389)` with the same values
  (TauCeti's `cuspFormCharSpaceOneEquiv`).
- **The period is the `L`-value**: `∫₀^{i∞} f(z) dz = L(f, 1)/(−2πi)` (TauCeti's
  `cuspIntegral_mul_pow_zero_infty_eq_L`, `n = 0`).
- **The analytic rank** `r` of `f`: the order of vanishing of `L(f, s)` at `s = 1`; for prime level and weight 2,
  `(−1)^r = a_p` (S51 stage 11).
- **The input** `Modularity389`: a newform whose coefficients are the Dirichlet coefficients of `L(E, s)` for
  `E = 389a1`, with the two local values `a₂(E) = −2` and `a₃₈₉(E) = 1`.

**Result** `[Lean]`.
- `L_one_eq_zero_of_coeff_two`: **a newform of level 389 with `a₂ = −2` has `L(f, 1) = 0`.** No input.
- `two_le_analyticRank`: if also `a₃₈₉ = 1`, the analytic rank is at least 2. No input.
- `Modularity389.two_le_analyticOrder_389a1`: under the input, every continuation of `L(E, s)` to a connected
  open set containing 1 vanishes to order at least 2 at `s = 1`.
- `Modularity389.finrank_le_analyticOrder_389a1`: **`rank E(ℚ) ≤ ord_{s=1} L(E, s)` for 389a1**, with the rank 2
  of S51.

**Worked example: the two local values** (calibration, a few lines of arithmetic).
- `a₂`: over `𝔽₂` the curve `y² + y = x³ + x² − 2x` has the points `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)` and the
  point at infinity: five. `a₂ = 2 + 1 − 5 = −2`.
- `a₃₈₉`: the reduction is multiplicative (a node), and it is split when `−c₆` is a square modulo 389. Here
  `c₆ = −856`, `856 ≡ 78`, and `78^{194} ≡ 1`: a square. So `a₃₈₉ = +1`, and the count of points on the nodal
  cubic agrees: 389, so `389 + 1 − 389 = 1`.

**The picture.** The functional equation is a mirror at `s = 1`: it tells whether the graph of `L` is even or
odd about the centre. An even function can sit above zero at the centre or touch it; the mirror cannot tell which.
The certificate of step 2(d) says it touches. An even function that vanishes at the centre vanishes there twice.

**Analogy** (analogy only). A selection rule that allows a transition and a matrix element that happens to
vanish: symmetry (the sign) permits a non-zero central value, the dynamics (the periods) make it zero, and parity
then forces the next term to vanish too.

**What the theorem does not say.** It is conditional on `Modularity389`. It does not say the order is exactly 2:
that needs `L″(E, 1) ≠ 0` (Leads). And "rank ≤ order" at one curve is not the Birch–Swinnerton-Dyer conjecture.

**Ladder line.**
- **Rung.** Rung 2: `rank E(ℚ) = 2` (S51, no input) and `ord ≥ 2` (here, under modularity). Rung 1 had the same
  shape with 1 (S51 stage 11).
- **Twin.** On the cycle ladder the rank of the classes equals the order of a pole (S51 5(d), over `𝔽_p`, by
  script). Here "rank ≤ order of a zero" is in Lean at ranks 1 and 2.
- **The eta quotient.** Not used.
- **Landscape.** The step from rung 1 to rung 2 replaces one bit (a sign) by a linear system (the symbols); what
  rung 3 would need is the derivative `L′` at the centre (Gross–Zagier), a different object again.

**Ledger rows** (S52, step 2(e)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 2(e): `rank ≤ order` at 389a1 under modularity | equality needs `L″(E, 1) ≠ 0` | open, recorded as a lead | Leads |
| Step 2(e): the two local values are inputs | evaluating Mathlib's `LFunction` at a prime of good reduction (`a₂`) and of multiplicative reduction (`a₃₈₉`) in Lean | open: S51 F6 recorded the same gap at 37 | S51-INPUTS row 13 |
| Step 2(e): `L_one_eq_zero_of_coeff_two` holds for every newform of level 389 with `a₂ = −2` | the newform is unique (multiplicity one: `a₂ = −2` is a simple root of the characteristic polynomial of `T₂`, S51 stage 7 by script) | recorded; uniqueness is not needed for the theorem | — |
| Step 2(e): the same argument at 37 | `Modularity37` and `cuspIntegral_eq_zero_level37` give `L(37a1, 1) = 0` a second way | recorded; S51 has it from the sign | — |
| Step 2(e): rung 3 (5077a1, sign `−1`) | order odd and at least 1 from the sign; order at least 3 needs `L′(E, 1) = 0`, which is a height (Gross–Zagier), not a period | out of scope for S52 | — |

## Step 3(a): four lattices of level 37, and the rank-1 form as half a difference of theta series (27 Nov 2026)

`tau-track/TauTrack/LevelThirtySeven/Theta.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24663 jobs).
No named input. Certificate search: `scripts/numerics/genus37.py` (0.2 seconds, asserting). Outline:
`docs/PROOF-OUTLINES.md`, "S52 step 3(a)". The rest of step 3 is on the sheet CS-L37 below.

**Where we came from, where we are going.** The corpus began with a lattice and its theta series (the count of
lattice points on each sphere). S51 stage 14 found that the eta quotients, which gave the form of level 11, give
nothing at level 37: no eta quotient of weight 2 lives on `Γ₀(37)`. Step 2(c) proved that a cusp form of level 37
with `T₂ f = −2f` has `∫₀^{i∞} f = 0`, for any such `f`; no such `f` was in Lean. This step goes back to the
lattice. Four lattices of rank 4 are written down by their Gram matrices, each is shown in Lean to have level 37,
and TauCeti's theorem turns each theta series into a modular form of weight 2 on `Γ₀(37)`. Half the difference of
two of them is a form whose `q`-expansion begins `q − 2q² − 3q³ + …`: the form of the rank-1 curve 37a1 (by
script, to order 14). Next: the coefficients in Lean (3(b)), then cuspidality, the eigen-equation, and step 2(c)
applied to it with no input (CS-L37).

**Objects and morphisms.**
- A **lattice** `L` here is `ℤ⁴` with a positive definite quadratic form `Q(x) = xᵀGx`, `G` a symmetric integer
  matrix (the **Gram matrix**). It is **even** when the diagonal of `G` is even, so that `Q` takes even values.
- Its **theta series** `θ_L(τ) = Σ_{x ∈ ℤ⁴} q^{Q(x)/2}`, `q = e^{2πiτ}`. The coefficient of `q^m` is the
  **representation number** `r_L(2m)`: how many lattice points have `Q = 2m` (the population of a shell).
- The **level** of `L`: the least `N` with `N·G⁻¹` integral and even on the diagonal. The theta series of an even
  lattice of rank `2k` and level `N` is a modular form of weight `k` on `Γ₀(N)` with a quadratic character, which
  is trivial when `(−1)^k det G` is a square (TauCeti's `ZLattice.thetaFormGamma0` and
  `nebentypus_eq_one_iff_isSquare`).
- The **genus** of `L`: the lattices that are isometric to `L` over the real numbers and over the `p`-adic integers
  for every `p`. Lattices of one genus have the same determinant and level; their shells can differ.
- **Neighbours at 2** (Kneser): from `L` and a vector `v` with `Q(v) ≡ 0 (mod 8)`, the lattice of the
  `x ∈ L` whose pairing with `v` is even, together with `v/2`. Neighbours stay in the genus.
- The **quaternion algebra** `(−2, −37)` over `ℚ` (old: "Hamilton's quaternions with `i² = −2`, `j² = −37`"). It
  is a division algebra at 37 and over `ℝ`, and a matrix algebra at every other prime. A **maximal order** in it is
  a rank-4 lattice closed under multiplication; with `Q = 2·(reduced norm)` it is even of determinant `37²`.

**Result** `[Lean]`.
- `Gram37`: the data of one lattice: `G`, the matrix `A` with `G·A = 37` and even diagonal, `det G = 37²`, and
  positivity.
- `Gram37.level_lattice`: **the level is exactly 37.** It divides 37 by TauCeti's `level_dvd_iff_gramMatrix`
  with the witness `A`; it is not 1 because level 1 means unimodular and the determinant is `37²`.
- `Gram37.thetaForm : ModularForm (Γ₀(37)) 2`, and `Gram37.qExpansion_thetaForm_coeff`: **its `m`-th coefficient
  is `r_L(2m)`.**
- `gramA`, `gramB`, `gramC`, `gramD`: the four lattices.

  | | `G` | shells `r(2m)`, `m = 0, …, 8` `[script]` |
  |---|---|---|
  | `A` | `[[2,0,1,1],[0,4,−1,−2],[1,−1,10,1],[1,−2,1,20]]` | 1, 2, 2, 4, 2, 4, 8, 4, 10 |
  | `B` | `[[4,1,−1,−1],[1,6,−3,2],[−1,−3,8,4],[−1,2,4,14]]` | 1, 0, 2, 2, 6, 4, 8, 6, 10 |
  | `C` | `[[2,1,0,1],[1,8,1,4],[0,1,10,−2],[1,4,−2,12]]` | 1, 2, 0, 0, 6, 2, 14, 4, 10 |
  | `D` | `[[4,−1,−1,0],[−1,4,2,1],[−1,2,6,−2],[0,1,−2,20]]` | 1, 0, 4, 6, 2, 6, 2, 6, 10 |

- `form37a = (θ_C − θ_D)/2` and `form37b = (θ_A − θ_B)/2`, modular forms of weight 2 on `Γ₀(37)`.
  `qExpansion_form37a_coeff`: the `m`-th coefficient of `form37a` is `(r_C(2m) − r_D(2m))/2`.
  `qExpansion_form37a_coeff_zero`: **its constant term is 0** (each lattice has exactly one vector with `Q = 0`,
  `Gram37.representationNumber_lattice_zero`).

**Result** `[script]` (`genus37.py`, exact integer arithmetic, asserting).
- The neighbours at 2 of `A`, and their neighbours, fall into exactly four isometry classes, `A`, `B`, `C`, `D`.
- `(θ_C − θ_D)/2 = q − 2q² − 3q³ + 2q⁴ − 2q⁵ + 6q⁶ − q⁷ + 6q⁹ + 4q¹⁰ − 5q¹¹ − 6q¹² − 2q¹³ + 2q¹⁴ + …`, and
  `(θ_A − θ_B)/2 = q + q³ − 2q⁴ − q⁷ − 2q⁹ + 3q¹¹ − 2q¹² − 4q¹³ + …`.
- `θ_A + θ_B = θ_C + θ_D` to order 14. The four theta series span a space of dimension 3.
- `T₂` acts on the two forms as `−2` and `0`, on the coefficients to order 7 (`a_n(T₂ f) = a_{2n} + 2a_{n/2}`).
- *Calibration*: the coefficients at `p ≤ 13` are `p + 1 − #E(𝔽_p)` for 37a1 (`y² + y = x³ − x`) and for 37b1.

**Worked example: lattice `A`.** Completing the square,
`Q = 2(a + c/2 + d/2)² + 4(b − c/4 − d/2)² + (37/4)c² + (37/2)d²`: four positive squares, so `Q > 0` away from 0
(`pos_of_squares`), and the prime 37 sits on the last two. `Q = 2` forces `c = d = 0` (each would cost at least
`37/4`), then `2a² + 4b² = 2`, so `b = 0`, `a = ±1`: the shell `Q = 2` has two points, `±(1, 0, 0, 0)` `[hand]`,
as in the table. The level: `37·G⁻¹ = [[20,−1,−2,−1],[−1,10,1,1],[−2,1,4,0],[−1,1,0,2]]`, integral, diagonal
`20, 10, 4, 2` even. It is the matrix of `A` again with the basis in reverse order: the lattice is isometric to
its own dual rescaled by 37.

**The picture.** Draw the lattice in 4-space and the spheres `Q = 2, 4, 6, …` around the origin. The theta series
is the list of how many lattice points lie on each sphere. Two lattices of one genus have the same volume per
point and look the same at every prime; far from the origin their shells fill at the same average rate. The cusp
form is what is left when the two lists are subtracted: the part of the shell counts that does not average out.
The four lattices come in two kinds. `A` and `C` have two points on the first shell (the units `±1` of an order);
`B` and `D` have none. The rank-1 form is the difference of one of each kind, `C − D`.

**The four lattices as `Hom` lattices** `[memory]` (Deuring, Eichler; not checked here). The maximal orders of
the quaternion algebra ramified at 37 and infinity are the endomorphism rings of the supersingular elliptic curves
over `𝔽̄₃₇`, and the lattices of the genus are `Hom(E_i, E_j)` with `Q = 2·deg`. There are three such curves at
37 (one with `j ∈ 𝔽₃₇`, and a conjugate pair), which gives four lattices up to isometry: two of the kind
`End(E_i)`, with the identity on the first shell, and two of the kind `Hom(E_i, E_j)`, `i ≠ j`, with no map of
degree 1. The count four and the first shells agree with the script. This is "the split" of S45 again: the diagonal blocks `End` alone give `θ_A − θ_C = form37b − form37a`
`[script]`, one combination; the two forms are separated only with the cross terms `Hom`. S51 12(D) met the same
quaternion orders as the rank-4 rung over `𝔽_{p²}(E)`.

**Analogy** (analogy only). A powder diffraction pattern records how many lattice planes sit at each spacing, with
no directions: it is the list of shell populations. Two crystals of the same density and the same local structure
can have different patterns; the difference between the two patterns is the analogue of the cusp form.

**What is not proved.** In Lean, `form37a` is a modular form with constant term 0 at infinity. That its
`q`-expansion begins `q − 2q² − …` is by script; that it vanishes at the cusp 0, that `T₂ form37a = −2 form37a`,
and that it is the form of 37a1 for every coefficient are not proved (the last is the modularity theorem and
stays the input `Modularity37`). The sheet CS-L37 lists what each needs.

**Search record.** TauCeti: `ZLattice.thetaFormGamma0` (general level), `IntegralLattice.ofGramMatrix` with
`isEven_ofGramMatrix_iff`, `determinant_ofGramMatrix`, `level_dvd_iff_gramMatrix`, `level_eq_one_iff`,
`signedDiscr_realModel`, `level_realModel`; `ThetaSeries/D4.lean` is the model for the construction; Kneser
neighbours exist for unimodular lattices only (`IntegralLattice/Neighbor/`); `StoredGenusCertificate` (LMFDB
records) stores theta prefixes as representation numbers. Not found in TauCeti or Mathlib in this search: Brandt matrices, orders of
quaternion algebras. The neighbour search is therefore the script's, and Lean checks each lattice it returns.

**Ladder line.**
- **Rung.** Rung 1 (37a1): the form whose central value step 2(c) proves to be 0 now has a candidate in Lean,
  with no eta quotient.
- **Twin.** On the cycle ladder the classes on `E_i × E_j` live in `Hom(E_i, E_j)` (S43, "four curves give
  everything"); here the forms of level 37 are read from the same `Hom` lattices, in characteristic 37.
- **The eta quotient.** At 11 the form is `η(z)²η(11z)²`. At 37 there is none; the theta series of the quaternion
  lattices take its place.
- **Landscape.** The genus has four classes because 37 is the first prime where the modular curve has genus 2 and
  two of the three supersingular `j`-invariants are not rational.

**Ledger rows** (S52, step 3(a)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 3(a): `form37a` in Lean with coefficients `(r_C(2m) − r_D(2m))/2` | its first coefficients `1, −2, −3, 2, −2, 6, …` in Lean need the shell counts `r_C(2m)`, `r_D(2m)` for small `m`: a count over a box, with the bound from the squares | next sub-step, 3(b) | CS-L37 |
| Step 3(a): constant term 0 at infinity | cuspidality needs the cusp 0 as well: theta inversion (TauCeti's `thetaSeries_slash_S`) sends `θ_L` to the theta series of the dual lattice divided by `√det`, and the four determinants are equal | open, 3(c) | CS-L37 |
| Step 3(a): `T₂ = −2` on `form37a` to order 7 `[script]` | the Sturm bound on `Γ₀(37)` in weight 2 is `⌊2·38/12⌋ = 6`, so the coefficients to order 12 prove `T₂ form37a = −2 form37a`; then `cuspIntegral_eq_zero_level37` gives `∫₀^{i∞} form37a = 0` with no named input | open, 3(d) and 3(e) | CS-L37 |
| Step 3(a): `θ_A + θ_B = θ_C + θ_D` to order 14 `[script]` | an identity of modular forms by the same Sturm bound once seven coefficients of each are in Lean; it says the four theta series span dimension 3 = `dim M₂(Γ₀(37))` | recorded; follows from 3(b) | CS-L37 |
| Step 3(a): `θ_A − θ_C = form37b − form37a` `[script]` | the theta series of the two maximal orders alone do not separate the two cusp forms; the `Hom` lattices do. The cross terms carry the information, as in "the split" | recorded, `[script]`; the reading as `End` and `Hom` is `[memory]` | this entry |
| Step 3(a): four classes in the genus | which of `A`, `C` is `End` of the curve with `j ∈ 𝔽₃₇`, and the class number 3 of the algebra, are not computed | open, not needed for the forms | — |
| Step 3(a): a witness for `Modularity37` | needs a `Newform` (an eigenform of every `T_n`, new at 37) and `a_n(f) = a_n(E)` for every `n`. The second is the modularity theorem for 37a1 | stays an input; see the sheet | CS-L37 |
| Step 3(a): the same construction at 389 | the genus of the maximal order of the algebra ramified at 389 has many classes (the class number is `g + 1 = 33`); the rank-2 form is a combination of their theta series | not attempted: a larger certificate, same Lean template (`Gram37` with 389 for 37) | — |

## Step 3(b): the shells in Lean, and the first twelve coefficients of the form (27 Nov 2026)

`tau-track/TauTrack/LevelThirtySeven/Shells.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24665 jobs).
No named input and no script: the counts are evaluated by the kernel. Outline: `docs/PROOF-OUTLINES.md`, "S52
step 3(b)".

**Where we came from, where we are going.** Step 3(a) put `form37a = (θ_C − θ_D)/2` in Lean with coefficients
`(r_C(2m) − r_D(2m))/2`, the shell counts themselves known only by script. This step counts the shells in Lean,
so the expansion `q − 2q² − 3q³ + …` is now a theorem up to `q¹²`. Twelve is the number the eigen-equation needs:
the Sturm bound on `Γ₀(37)` is 6, and `T₂` reads the coefficient `2n` (CS-L37, 3(d)). Next: the cusp 0 (3(c)).

**Objects and morphisms.**
- The **shell** of a lattice `L` at `n`: the set of `x ∈ L` with `Q(x) = n` (TauCeti's `vectorsOfNorm`); its size
  is the representation number `r_L(n)`.
- **Integer coordinates**: the isomorphism `ℤ⁴ → L` (`Gram37.coordEquiv`), under which `Q` becomes the polynomial
  `qf G a b c d = xᵀGx` (`Gram37.norm_point`).
- The **box** `|xᵢ| ≤ bᵢ` in `ℤ⁴`, and `shellCount G b₀ b₁ b₂ b₃ n`: the number of its points with `xᵀGx = n`, a
  function on integers that the kernel evaluates.
- The **columns of `G⁻¹`**: the vector `yᵢ` with `G·yᵢ = eᵢ`. Pairing with it reads off a coordinate,
  `⟨x, yᵢ⟩ = xᵢ`, and `Q(yᵢ) = (G⁻¹)ᵢᵢ = Aᵢᵢ/37`.

**Result** `[Lean]`.
- `Gram37.coord_sq_le`: **`37·xᵢ² ≤ Q(x)·Aᵢᵢ`** for every `x`. It is the Cauchy–Schwarz inequality
  `⟨x, yᵢ⟩² ≤ Q(x)·Q(yᵢ)` (Mathlib's `apply_mul_apply_le_of_forall_zero_le`).
- `Gram37.representationNumber_eq_shellCount`: if `n·Aᵢᵢ < 37·(bᵢ + 1)²` for each `i`, then
  `r_L(n) = shellCount G b₀ b₁ b₂ b₃ n`.
- `shells_gramA`, `shells_gramB`, `shells_gramC`, `shells_gramD`: the shells `Q = 2m`, `m ≤ 12`:

  | | box | `r(2m)`, `m = 0, …, 12` |
  |---|---|---|
  | `A` | `3, 2, 1, 1` | 1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16 |
  | `B` | `2, 2, 2, 1` | 1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20 |
  | `C` | `3, 1, 1, 1` | 1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12 |
  | `D` | `2, 2, 2, 1` | 1, 0, 4, 6, 2, 6, 2, 6, 10, 2, 8, 14, 24 |

- `qExpansion_form37a_coeff_eq`: **the coefficients of `form37a` up to `q¹²` are
  `0, 1, −2, −3, 2, −2, 6, −1, 0, 6, 4, −5, −6`.**
- `qExpansion_form37b_coeff_eq`: those of `form37b` are `0, 1, 0, 1, −2, 0, 0, −1, 0, −2, 0, 3, −2`.
- `shells_add_eq`: `r_A(2m) + r_B(2m) = r_C(2m) + r_D(2m)` for `m ≤ 12`.

**Worked example: lattice `C`, shells up to `Q = 24`.** Here `37·G⁻¹` has diagonal `20, 6, 4, 4`. The bound
`37·xᵢ² ≤ 24·Aᵢᵢ` gives `x₀² ≤ 12.97`, `x₁² ≤ 3.89`, `x₂² ≤ 2.59`, `x₃² ≤ 2.59`, so `|x₀| ≤ 3` and the others are
at most 1: a box of `7·3·3·3 = 189` points holds every shell up to 24. (The second bound is tight: `24·6 = 144`
against `37·4 = 148`.) The kernel evaluates `Q` on the 189 points thirteen times. First shells: `Q = 2` at
`±(1, 0, 0, 0)` only; nothing at `Q = 4` or `6`. For `D` the box has 375 points and the first shells hold 0, 4, 6.
So `a₁ = (2 − 0)/2 = 1`, `a₂ = (0 − 4)/2 = −2`, `a₃ = (0 − 6)/2 = −3`.

**The picture.** The points with `Q ≤ n` fill an ellipsoid. The smallest box around it touches it on each face at
one point, and that point is a multiple of the corresponding column of `G⁻¹`; the half-width of the box in the
direction `i` is `√(n·(G⁻¹)ᵢᵢ)`. Cauchy–Schwarz is the statement that the ellipsoid lies between the two parallel
faces. Counting a shell is then finite: walk the integer points of the box and keep those on the ellipsoid of
level exactly `n`.

**Analogy** (analogy only). For a Gaussian with precision matrix `G` the variance of one coordinate alone is
`(G⁻¹)ᵢᵢ`, not `1/Gᵢᵢ`: the other coordinates can conspire to carry the point further out. The box of the
ellipsoid is the same statement.

**What is not proved.** Nothing beyond `q¹²` is counted, and nothing here says the coefficients continue as those
of the curve. Cuspidality and the eigen-equation are 3(c) and 3(d).

**Search record.** TauCeti: `representationNumber` is `Set.ncard` of `vectorsOfNorm`; `ofGramMatrixBasisFunEquiv`
with `coe_ofGramMatrixBasisFunEquiv_apply` gives the integer coordinates; the root-lattice files count shells by
classifying the vectors by hand, and `StoredGenusCertificate` states shell counts as fields to be supplied. No
general "count over a box" lemma was found, so `coord_sq_le` and `representationNumber_eq_shellCount` are proved here.
Mathlib: `LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le` (Cauchy–Schwarz for semidefinite forms).

**Ladder line.**
- **Rung.** Rung 1: the candidate form of 37a1 has its first twelve coefficients in Lean.
- **Twin.** S51 10(a) counted classes of cycles; here the count is of lattice points, with a box as the
  certificate.
- **The eta quotient.** Not used.
- **Landscape.** The same two lemmas count any shell of any lattice given with `N·G⁻¹`; the cost is the volume of
  the box.

**Ledger rows** (S52, step 3(b)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 3(b): `a₁, …, a₁₂` of `form37a` | enough for `T₂ form37a = −2 form37a` by the Sturm bound: `a_{2n} + 2a_{n/2} = −2a_n` for `n ≤ 6` holds on the list (`−2 = −2·1`; `2 + 2 = −2·(−2)`; `6 = −2·(−3)`; `0 − 4 = −2·2`; `4 = −2·(−2)`; `−6 − 6 = −2·6`) `[hand]` | open in Lean, 3(d) | CS-L37 |
| Step 3(b): `a₁ = 1` | `form37a ≠ 0`, so its `L`-function is not identically zero once it is a cusp form | recorded; used in 3(e) | CS-L37 |
| Step 3(b): `shells_add_eq` | with the Sturm bound (6) it gives `θ_A + θ_B = θ_C + θ_D` as modular forms | recorded; a corollary once the Sturm bound is set up in 3(d) | CS-L37 |
| Step 3(b): the box lemma is general | shells of the level-389 lattices by the same lemmas (`Gram37` with 389) | not attempted; see step 3(a)'s row on 389 | — |
| Step 3(b): the script's shell counts | the script (3(a)) and the kernel agree on all 52 counts | checked: the lists in `LevelThirtySeven/Shells.lean` are the script's output | `genus37.py` |

## Step 3(c): the form is a cusp form (27 Nov 2026)

`tau-track/TauTrack/LevelThirtySeven/Cusp.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24667 jobs). No
named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 3(c)".

**Where we came from, where we are going.** Step 2(c)'s theorem is about a `CuspForm`: the integral from 0 to
`i∞` only converges when the form vanishes at both ends. Steps 3(a) and 3(b) gave `form37a` as a modular form with
constant term 0 at `∞`. This step proves it vanishes at the other cusp, 0, and bundles it as
`cusp37a : CuspForm (Γ₀(37)) 2`. What carries the proof is the oldest tool of the corpus, Poisson summation: at the
cusp 0 a theta series turns into the theta series of the dual lattice. Next: the eigen-equation `T₂ = −2` (3(d)).

**Objects and morphisms.**
- A **cusp** of `Γ₀(37)`: a point of `ℚ ∪ {∞}` up to the action of the group. There are two, `∞` and `0`. A form
  **vanishes at the cusp `γ·∞`** when `f|γ` tends to 0 as `Im τ → ∞` (Mathlib's `OnePoint.IsZeroAt`); a **cusp
  form** vanishes at every cusp.
- `S : τ ↦ −1/τ`, which exchanges `∞` and `0`; `U_j : τ ↦ τ + j`.
- The **dual lattice** `L^∨`: the vectors whose pairing with every vector of `L` is an integer. The **covolume**
  of `L` is `√det G`, here `√(37²) = 37`.
- **Inversion** (Jacobi; Poisson summation): `θ_L(−1/τ) = (covol L)⁻¹·(−i)^k·τ^k·θ_{L^∨}(τ)` in rank `2k`
  (TauCeti's `ZLattice.thetaSeries_S_smul`).

**Result** `[Lean]`.
- `Gram37.thetaForm_S_smul`: **`θ_L(−1/τ) = −(1/37)·τ²·θ_{L^∨}(τ)`** for each lattice of the genus.
- `Gram37.tendsto_thetaForm`, `Gram37.tendsto_dualTheta`: `θ_L → 1` and `θ_{L^∨} → 1` at `i∞`.
- `Gram37.isZeroAtImInfty_halfDiff`, `Gram37.isZeroAtImInfty_halfDiff_slash_S`: the half-difference vanishes at
  `∞` and at `0`.
- `exists_row`, `rowMat_eq`: every `γ ∈ SL₂(ℤ)` outside `Γ₀(37)` is `δ·S·U_j` with `δ ∈ Γ₀(37)`.
- `Gram37.isZeroAtImInfty_halfDiff_slash`: the half-difference vanishes at `γ·∞` for every `γ ∈ SL₂(ℤ)`.
- `Gram37.halfDiffCusp`, and **`cusp37a`, `cusp37b : CuspForm (Γ₀(37)) 2`**, with the same values as `form37a`,
  `form37b` (`coe_cusp37a`) and the coefficients of step 3(b) (`qExpansion_cusp37a_coeff_eq`).

**Worked example: the two constant terms.** At `∞` each theta series begins with 1 (the zero vector), so
`(θ_C − θ_D)/2` begins with `(1 − 1)/2 = 0`. At `0`, inversion gives `θ_L|S = −(1/37)·θ_{L^∨}`, and `θ_{L^∨}` also
begins with 1, so the constant term of each `θ_L|S` is `−1/37` and the half-difference begins with
`(−1/37 + 1/37)/2 = 0`. The two lattices cancel because they have the same covolume, 37; that is what belonging to
one genus buys. For the cosets: `γ = (1 0; 5 1)` has bottom row `(5, 1)`; `5·15 = 75 ≡ 1 (mod 37)`, so `j = 15`,
and `γ·(S·U₁₅)⁻¹` has lower-left entry `5·15 − 1 = 74 = 2·37`. The cosets of `Γ₀(37)` are the identity and the 37
classes `S·U_j`: `1 + 37 = 38`, the index; the cusp `∞` has width 1 and the cusp `0` has width 37.

**The picture.** The quotient of the upper half-plane by `Γ₀(37)` is a surface with two punctures. Near the
puncture `∞` the form is a power series in `q`; near the puncture `0`, after the flip `S`, it is a power series
again. A cusp form has no constant term at either puncture, which is the condition for `f(τ)dτ` to be a
differential without poles on the closed surface. The surface `X₀(37)` has genus 2 `[memory]`, so two independent
such differentials: `cusp37a` and `cusp37b`. In the lattice picture, going to the puncture `0` replaces the
lattice by its dual, as a diffraction pattern replaces a crystal by its reciprocal lattice; the first term at that
end is one over the volume of a cell.

**Analogy** (analogy only). The reciprocal lattice of crystallography: the Fourier transform of a sum of delta
functions on `L` is a sum of delta functions on `L^∨` divided by the cell volume. Poisson summation is that
sentence, and inversion of theta series is Poisson summation applied to a Gaussian.

**What is not proved.** `T₂ cusp37a = −2·cusp37a` (3(d)), and so the vanishing of the integral (3(e)). That
`cusp37a` and `cusp37b` span the cusp forms needs the dimension 2, which is not in Lean.

**Search record.** TauCeti: `ZLattice.thetaSeries_S_smul` (`ThetaSeries/Inversion.lean`),
`ZLattice.tendsto_thetaSeries_atImInfty` (`ThetaSeries/Cusp.lean`, which also proves that a single theta series is
never a cusp form), `IsIntegral.covolume_eq_sqrt_card_discriminantGroup`, `natCard_discriminantGroup_realModel`;
`etaQuotientCuspForm` is the model for building a `CuspForm` through `OnePoint.isZeroAt_iff_forall_SL2Z`. Mathlib:
`IsZeroAtImInfty.slash` (upper-triangular matrices keep vanishing at `i∞`). No statement that a difference of
theta series of one genus is a cusp form was found. From S52 step 2(a): `rowMat`.

**Ladder line.**
- **Rung.** Rung 1: the candidate of 3(a) is a cusp form, so `∫₀^{i∞}` and the `L`-function of it are defined.
- **Twin.** On the cycle ladder a class had to be of type `(k, k)` to count; here the form has to vanish at both
  punctures. Each is the condition that the object lives on the closed variety.
- **The eta quotient.** At 11 cuspidality came from the orders of `η` at the cusps (Ligozat). Here it comes from
  two lattices having the same volume.
- **Landscape.** The proof is for any two lattices of the genus: every half-difference of the four theta series
  is a cusp form.

**Ledger rows** (S52, step 3(c)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 3(c): `cusp37a : CuspForm (Γ₀(37)) 2` with `a₁ = 1`, `a₂ = −2` | step 2(c) applies once `T₂ cusp37a = −2·cusp37a` is proved | open, 3(d) | CS-L37 |
| Step 3(c): the proof uses only equal covolumes | a difference of theta series of two even lattices of rank 4 with the same level and determinant is a cusp form when both have trivial character; lattices of different determinant do not cancel at 0 | recorded; stated in Lean for the genus at 37 only | — |
| Step 3(c): `cusp37a`, `cusp37b` have `a₂ = −2`, `0` | they are linearly independent, so `dim S₂(Γ₀(37)) ≥ 2`; equality is the genus of `X₀(37)` `[memory]` | recorded; the upper bound is not in Lean | CS-L37 |
| Step 3(c): the cosets `1`, `S·U_j` | the same decomposition gives the 38 Manin symbols of step 2(b): the symbol of `(0 : 1)` and the 37 symbols of `(1 : j)` | recorded; it is `exists_bottom` of step 2(c) seen from the cusps | — |

## Steps 3(d), 3(e): `T₂ = −2` on the form, and its central value is 0 with no input (27 Nov 2026)

`tau-track/TauTrack/LevelThirtySeven/HeckeTwo.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24669 jobs).
**No named input.** Outline: `docs/PROOF-OUTLINES.md`, "S52 steps 3(d), 3(e)".

**Where we came from, where we are going.** Step 2(c) proved, by a certificate of sixteen relations among Manin
symbols, that every cusp form `f` of level 37 with `T₂ f = −2f` has `∫₀^{i∞} f = 0`. The theorem had no example:
no such `f` existed in Lean, and the ledger row waited on step 3. Steps 3(a)–(c) built `cusp37a` from two
lattices. This step proves the hypothesis for it, so the two halves of S52 meet: the lattice side supplies the
form, the symbol side supplies the vanishing. S51 stage 11 had `L(37a1, 1) = 0` from the sign of the functional
equation under the input `Modularity37`; here the statement is about an explicit form and uses no input. Step 3
is complete as far as we reach; what stays an input is on the sheet. Next: step 4.

**Objects and morphisms.**
- The **Hecke operator** `T₂` on cusp forms of level 37 (TauCeti's `heckeTCuspNat 2 2`, defined on `Γ₁(37)`; a form
  on `Γ₀(37)` is restricted first, `res`). On `q`-expansions, for trivial character, weight 2 and `2 ∤ 37`:
  `a_m(T₂ f) = a_{2m}(f) + 2·a_{m/2}(f)`, the second term only for even `m` (TauCeti's recurrence).
- The **trivial-character space**: the forms on `Γ₁(37)` that are already invariant under `Γ₀(37)`. `T₂` preserves
  it (`heckeTCuspNat_mem_cuspFormCharSpace`), and it is `S₂(Γ₀(37))` re-read (`cuspFormCharSpaceOneEquiv`).
- The **Sturm bound**: a modular form of weight `k` on a group of index `μ` whose `q`-expansion vanishes beyond
  order `kμ/12` is 0 (TauCeti's `sturm_bound_finiteIndex_SL2Z`). For `Γ₀(37)`: `μ = 38`, `k = 2`, bound 6.
- The **period** `∫₀^{i∞} f(τ)dτ = L(f, 1)/(−2πi)` (TauCeti's `cuspIntegral_mul_pow_zero_infty_eq_L`).

**Result** `[Lean]`.
- `cuspForm37_eq_zero_of_coeff`: a cusp form of weight 2 on `Γ₀(37)` with `a₀ = … = a₆ = 0` is 0.
- `heckeT_two_cusp37a`: **`T₂ cusp37a = −2·cusp37a`.**
- `cuspIntegral_cusp37a`: **`∫₀^{i∞} cusp37a = 0`.**
- `L_cusp37a_one`: **`L(cusp37a, 1) = 0`.**
- `cusp37a_ne_zero`: `cusp37a ≠ 0`.

**Worked example: the seven checks.** The form `g = T₂ f + 2f` has `a_m(g) = a_{2m} + 2a_{m/2} + 2a_m`. With
`a₀, …, a₁₂ = 0, 1, −2, −3, 2, −2, 6, −1, 0, 6, 4, −5, −6`:

| `m` | `a_{2m}` | `2a_{m/2}` | `2a_m` | sum |
|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 |
| 1 | −2 | | 2 | 0 |
| 2 | 2 | 2 | −4 | 0 |
| 3 | 6 | | −6 | 0 |
| 4 | 0 | −4 | 4 | 0 |
| 5 | 4 | | −4 | 0 |
| 6 | −6 | −6 | 12 | 0 |

Seven zeros, and the bound is 6: `g = 0`.

**The picture.** A form of weight 2 on `Γ₀(37)` has a fixed number of zeros on the closed surface, counted with
the right weights: `2·38/12 = 6⅓` (the valence formula). A form that vanishes to order 7 at the single point `∞`
has too many, so it is the zero form. That is the whole content of the Sturm bound, and it is why twelve
coefficients of `cusp37a` decide an identity between functions. `T₂` itself: a point of the surface is a lattice
with a marked subgroup of order 37; `T₂` sums a function over the three sublattices of index 2. On `q`-expansions
this reads "keep every second coefficient, and add twice the series stretched by 2".

**Analogy** (analogy only). A polynomial of degree at most 6 with seven roots is zero. The space of forms is
finite-dimensional for the same reason a space of polynomials of bounded degree is, and an identity between two
forms is checked on finitely many coefficients as an identity between two polynomials is checked at finitely many
points.

**What is not proved.** That the coefficients of `cusp37a` are those of the curve 37a1 for every `n` (this is the
modularity theorem; `Modularity37` stays a named input). That `cusp37a` is an eigenform of the other `T_p` (it is,
on paper, because `T_p` commutes with `T₂` and the `−2`-eigenspace is a line; the line needs
`dim S₂(Γ₀(37)) = 2`, not in Lean). That the order of vanishing at `s = 1` is exactly 1.

**Due diligence.** The hypothesis of `cuspIntegral_eq_zero_level37` (step 2(c)) now has a witness, `cusp37a`, which
is not zero: the theorem was not vacuous. `cuspIntegral_cusp37a` and `L_cusp37a_one` have no hypotheses.

**Search record.** TauCeti: `ModularForm.sturm_bound_finiteIndex_SL2Z`, `Gamma0_prime_index`,
`strictWidthInfty_Gamma0`; `qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace`
(`HeckeSlash/Recurrence.lean`); `heckeTCuspNat_mem_cuspFormCharSpace`; `restrict_mem_cuspFormCharSpace_one`,
`cuspFormCharSpaceOneEquiv`; `cuspIntegral_mul_pow_zero_infty_eq_L`. Mathlib: `CuspForm.toModularFormₗ_injective`.

**Ladder line.**
- **Rung.** Rung 1 (37a1): the algebraic side is `rank = 1` (S51, no input). The analytic side now has, with no
  input, an explicit form with `a₂ = −2` whose `L`-function vanishes at 1; the identification of that form with
  the curve is the one remaining input.
- **Twin.** On the cycle ladder the seed of S47 was an explicit member of a family at which the general theorem
  fires; `cusp37a` plays that part for step 2(c).
- **The eta quotient.** At 11, `η(z)²η(11z)²`. At 37, `(θ_C − θ_D)/2`.
- **Landscape.** Both rank-1 statements at 37 are now in Lean without input on their own side; the bridge between
  the sides is modularity.

**Ledger rows** (S52, steps 3(d), 3(e)).

| From | Implication | Status | Where |
|---|---|---|---|
| `L_cusp37a_one` | with `a_n(cusp37a) = a_n(37a1)` for all `n` it is `L(37a1, 1) = 0` without the functional equation | the identification is the modularity theorem; stays the input `Modularity37` | CS-L37 |
| `heckeT_two_cusp37a` by seven coefficients | the same method gives `T_p cusp37a = a_p·cusp37a` for any one prime `p ∤ 37`, from the coefficients up to `q^{6p}` (shells up to `Q = 12p`) | not done; each prime is a larger box, same lemmas | — |
| `cuspForm37_eq_zero_of_coeff` | `θ_A + θ_B = θ_C + θ_D` as modular forms (step 3(b)'s `shells_add_eq` gives the coefficients to 12; the Sturm bound for modular forms needs 0 to 6) | recorded, not stated in Lean: one application of the same bound to a `ModularForm` | — |
| The rescaled dual `37·G⁻¹` of `C` has the shells of `D`, and of `D` those of `C`; `A` and `B` are fixed `[script]` (calibration, shells to `Q = 16`) | by inversion (step 3(c)) the Fricke involution `W₃₇` sends `θ_C` to `−θ_D`: so `W₃₇ cusp37a = +cusp37a` (sign of the functional equation `−1`, odd order) and `W₃₇ cusp37b = −cusp37b` (sign `+1`). The involution swaps the `End` lattice with the `Hom` lattice exactly on the rank-1 form `[hand]` | **lead**, not in Lean: needs the isometries `37·C⁻¹ ≅ D` as integer matrices and TauCeti's `ThetaSeries/Fricke.lean` | Leads |
| `L(cusp37a, 1) = 0` and `cusp37a ≠ 0` | the order of vanishing at 1 is finite and at least 1; "exactly 1" is `L′ ≠ 0` (Gross–Zagier's side) | open, out of scope (as S51 stage 11) | — |
| Step 2(c)'s certificate had no witness | it has one now (`cusp37a`) | closed | this entry |

## Step 4: codimension 2 on `E⁴` in Lean (27 Nov 2026)

`tau-track/TauTrack/HodgeOnPowers/CodimTwoFour.lean` with the generated `HodgeOnPowers/CodimTwoFourData.lean`: `[Lean]`, standard axioms,
no `sorry`; `lake build` passes (24673 jobs; the two files build in 20 seconds). No named input. Certificates:
`scripts/numerics/codim2_sparse_certs.py` (0.8 seconds, asserting). Outline: `docs/PROOF-OUTLINES.md`, "S52 step 4".

**Where we came from, where we are going.** S43 began with "four curves give everything": on `E_i × E_i` the classes
`E × 0`, `0 × E`, `Δ`, `Γ_i` span the Hodge classes. S51 stage 10 carried this to codimension 2 on `Eⁿ`: in a
coordinate model, the Hodge classes of degree 4 are spanned by products of divisor classes, proved in Lean for
`n = 2, 3` and by script for `n = 4`, where the kernel ran out of memory at 42 GB. `n = 4` is the case that
matters for the rest of the corpus: `E_i⁴` is the fourfold of S43 and S48 6(c), and S43 left "`Λ⁴` in Lean" open.
This step proves `n = 4` with S51's definitions unchanged. Next: step 5 (the family at the seed).

**Objects and morphisms.**
- `Λ⁴ℚ⁸` in S51's coordinates: `H⁴(E⁴, ℚ)`, with basis the 70 four-element subsets of
  `{x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃}`, written as bitmasks; `Λ²ℚ⁸` has 28.
- The derivations `e : y_j ↦ x_j`, `f : x_j ↦ y_j` (the Lie algebra of the Hodge group `SL₂` of a curve without CM,
  acting on all four factors at once) and `J : x_j ↦ y_j, y_j ↦ −x_j` (that of `U(1)` for `E_i`). The **Hodge
  classes** in the model are the common kernel (`hodgeNoCM`, `hodgeCM`).
- The **divisor classes** `x_j ∧ y_j`, `x_j ∧ y_k + x_k ∧ y_j`, and for `E_i` also `x_j ∧ x_k + y_j ∧ y_k`: 10 and
  16 of them. Their products in `Λ⁴` (`prodNoCM`, `prodCM`).
- The **squeeze** (S51's `eq_span_sel_of_cert`): integer matrices `B` (the chosen products as columns), `C`, `X`
  and `d ≠ 0` with `M·B = 0`, `C·B = d`, `d − B·C = X·M`. The first says the columns are killed by `M`; the third
  says anything killed by `M` is `B` of something. So `ker M = range B`, of dimension the number of columns.
- Added here: a matrix as a **list of sparse rows** (`toMatR`), each row a list of `(column, value)`; the product on
  lists (`mulR`); the literal lists of masks `L2`, `L4`; the **support** of a divisor class (its one or two
  non-zero coordinates).

**Result** `[Lean]`.
- `toMatR_mul`: the product of sparse matrices is the matrix product.
- `wedge_support`: a product of two vectors with supports `s`, `t` is a sum over `s × t`.
- `cert_noCM`, `cert_CM`: the squeeze, with every hypothesis a statement the kernel evaluates on lists.
- `hodgeNoCM_four_two`, `hodgeCM_four_two`: in degree 2 on `E⁴` the Hodge classes are spanned by the divisor
  classes, of dimension **10** and **16**.
- `hodgeNoCM_four_four`: **in degree 4 on `E⁴`, without CM, the Hodge classes are spanned by 20 products of two
  divisor classes, and have dimension 20** `= 4²(4² − 1)/12`.
- `hodgeCM_four_four`: **on `E_i⁴` they are spanned by 36 products, and have dimension 36** `= C(4, 2)²`.

**Worked example: where 20 and 36 come from** `[script]` (calibration, asserted). Sort the 70 basis vectors by
how many of `x_j, y_j` they contain for each `j`, the multidegree. The derivations act inside each factor, so they
keep the multidegree, and the kernel splits:

| multidegree | pieces | size of each | Hodge, no CM | Hodge, `E_i` |
|---|---|---|---|---|
| `(2, 2, 0, 0)` | 6 | 1 | 1 | 1 |
| `(2, 1, 1, 0)` | 12 | 4 | 1 | 2 |
| `(1, 1, 1, 1)` | 1 | 16 | 2 | 6 |
| total | | 70 | `6 + 12 + 2 = 20` | `6 + 24 + 6 = 36` |

The piece `(2, 2, 0, 0)` for the factors 0 and 1 is the single vector `x₀y₀x₁y₁`, the product of two fibres. The
certificates are small: without CM, `B` has 38 non-zero entries, `C` 20 and `X` 77, with `d = 2`; for `E_i`, 78,
39 and 60.

**The picture.** A 4-form on `E⁴` picks four of the eight real directions. The Hodge group turns every factor in
the same way, so it can mix `x_j` with `y_j` but cannot move a direction from one factor to another: the
multidegree is conserved, and the question falls into small pieces. The interesting piece takes one direction
from each factor. There a Hodge class has to pair the four factors off: `(01)(23)`, `(02)(13)` or `(03)(12)`,
each pairing a product of two diagonal classes `ω_jk = x_j ∧ y_k + x_k ∧ y_j`. The three pairings satisfy one
linear relation, which leaves 2. For `E_i` the group is only a circle, the condition is only that two factors
carry `z` and two carry `z̄`, and there are `C(4, 2) = 6` ways.

**Analogy** (analogy only; the unpublished notes on physical parallels A19). Four spins ½ have two independent singlet states. The
three ways of pairing them into two singlet bonds are linearly dependent; any two form a basis (the valence-bond
basis). That is the piece `(1, 1, 1, 1)` without CM.

**What changed against S51.** Not the mathematics and not the statement. S51's `decide` asked the kernel to
multiply dense `70 × 70` matrices whose entries were recomputed from the definitions at each use (each look-up
of a mask filtered all 256 subsets). Here (1) the masks are checked once and then read from a literal list;
(2) each matrix is a list of sparse rows and the products are taken on the lists, with one lemma saying this is
the matrix product; (3) a product of two divisors is a sum of at most four terms. The plan of this step proposed decomposing
the certificate by weight; the weights explain the count (the table above) but were not needed for the proof.

**What is not proved.** As in S51: that the coordinate model is Mathlib's exterior algebra, and that these kernels
are the Hodge classes (the Hodge group of `E`, `[source, S]`). The theorem names 20 (or 36) products that span;
it does not state that each of the 100 (or 256) products lies in the kernel. The result is a known theorem
(Tankeev, Murasaki, Murty) checked at `n = 4`.

**Search record.** S51 `HodgeOnPowers/CodimTwo.lean`: `eq_span_sel_of_cert`, `ker_fromRows_map`, the model. Mathlib:
`Matrix.fromRows_mul`, `Matrix.fromCols_mul_fromRows`. No sparse matrices with a product lemma were found in Mathlib or
TauCeti (two Mathlib files mention sparse matrices in prose only), so `toMatR`, `mulR` and `toMatR_mul` are defined here.
*Correction, 27 Nov 2026 (queue row 8(a)).* This record did not look for the action itself: TauCeti has it as
`exteriorPower.lieMap` (`Algebra/Lie/ExteriorPower.lean`), with `lieMap_wedge`. The model's tie to it is row 8.

**Ladder line.**
- **Rung.** Codimension 2 on the cycle ladder is in Lean for `n ≤ 4`; `n = 4` is the first with two independent
  classes in the top multidegree.
- **Twin.** Step 2(d)'s certificate at level 389 and this one are the same kind of object: a sparse linear
  certificate found by script and checked by the kernel.
- **The eta quotient.** Not used.
- **Landscape.** On `E_i⁴`, all 36 Hodge classes of degree 4 are products of divisors. The Weil classes of
  S48 6(c) on this fourfold are therefore among them: for a product of elliptic curves nothing exotic remains,
  which is the reason the Weil classes are a question only on other members of the family.

**Ledger rows** (S52, step 4).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 4: `n = 4` in Lean | S51's table (10(b)) is complete for `n ≤ 4`; S51's ledger row "`n = 4` dropped from Lean" is closed | done; the S51 row is annotated | S51-PROGRESS |
| Step 4: 36 Hodge classes on `E_i⁴`, all products of divisors | S48 6(c)'s Weil classes on `E_i⁴` (`Re, Im` of the `Λ⁴` form) lie in the span of products of divisors; S43's open item "`Λ⁴` in Lean" has its dimension count, in the coordinate model | recorded; expressing S48's two classes in the 36 products is not done | — |
| Step 4: only the selected products are stated | "every product of two divisor classes is killed by `M`" (the easy inclusion) for all 100 and 256 products: the same `wedge_support` evaluation, on more pairs | **closed** (queue row 8(c)): a product of killed classes is killed, by TauCeti's Leibniz rule (`wedge_mem_ker_lieMap`), with no evaluation | row 8(c) |
| Step 4: `d = 2` | S51 10(c) `[script]`: the integral index is 1, so `d = 2` is an artefact of the left inverse. A certificate with `d = 1` would give the integral statement in Lean | open; needs a unimodular completion of `B` instead of a left inverse on pivot rows | — |
| Step 4: sparse rows and `toMatR_mul` | the same lemmas would take `n = 5, 6` (`C(10, 4) = 210` and `C(12, 4) = 495` coordinates in degree 4) and codimension 3 on `E⁶` (S51 10(c)), at the cost of longer lists | not attempted | — |
| Step 4: the bridge to `ExteriorAlgebra` | unchanged from S51 (CS5): the statements are about the coordinate model | open, S51's sheet | S51-PROGRESS |

## Step 5: a connected family of Weil type through the seeds, polarised by one form (27 Nov 2026)

`tau-track/TauTrack/WeilSeed/Family.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24675 jobs).
No script. Named input of the final theorem: `SemiregularTransport` (S48; `docs/batches/S51-inputs.md` row 10), and the
seed. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 5".

**Where we came from, where we are going.** S47 built the family of complex structures `J = P·J₀·P⁻¹` of
signature `(k, k)` and proved the Weil classes are Hodge classes on all of it. S48 13(a) wrote the shape of
Markman's theorem: on a connected family polarised by one hermitian form with entries in `K = ℚ(√−d)`, if the Weil
classes are algebraic at one member and transport, they are algebraic everywhere. S51 13 found the seed in S47's
coordinates, `seedP Z = [[−Z̄, −Z], [1, 1]]`, the member `X × X̂`. But the theorem was stated for a family `Fam`
with four properties, and no family with these properties was in Lean: its hypotheses had no witness. S51 15(b)
had made the polarisation a hypothesis after finding that without it the input was false. This step builds the
family and proves the four properties. Next: step 6 (the Lefschetz step at the seed).

**Objects and morphisms.**
- The space `ℂ^{2k} = ℂ^k ⊕ ℂ^k`, on which `K ⊗ ℝ = ℂ` acts by scalars. A **member** is a complex structure
  `J = Jfam k k P = P·J₀·P⁻¹` commuting with that action, with `J₀ = diag(i, …, i, −i, …, −i)`: the first `k`
  columns of `P` span the `+i` eigenspace of `J`, the last `k` the `−i` eigenspace.
- A **polarisation** by a hermitian matrix `H` (`IsPolarisedBy H P`, S48): `JᴴHJ = H` and `−i·H·J` positive
  definite. For `E = Im H` these are Riemann's two relations, `E(Jx, Jy) = E(x, y)` and `E(x, Jx) > 0`: the
  conditions for the torus to be an abelian variety. `H` is **`K`-rational** when its entries lie in `ℚ(√−d)`.
- `Ω = [[0, −1], [1, 0]]`, the standard alternating matrix, and **the form** `seedForm d k = −i√d·Ω`.
- **The parameter space** `WeilHalfSpace k`: the `k × k` complex matrices `W` with `−i(W − Wᴴ)` positive definite
  (the hermitian imaginary part `(W − Wᴴ)/2i` is positive). It is convex, of complex dimension `k²`. Its symmetric
  matrices are the Siegel upper half-space `ℍ_k` (old: "the generalised upper half-plane").
- **The member** `weilP W = [[−Wᴴ, −W], [1, 1]]`. For `W = Z` symmetric, `Wᴴ = Z̄` and `weilP Z = seedP Z`.

**Result** `[Lean]`.
- `isKRational_seedForm`: the entries of `−i√d·Ω` are `0` and `±√−d`.
- `seedP_eq_weilP`, `seedFamily_subset_weilFamily`: the seeds are the members with symmetric parameter.
- `isUnit_det_weilP`: `det (weilP W) = det(W − Wᴴ) ≠ 0`.
- `isPolarisedBy_of_eigen`: **a polarisation read in eigen-coordinates.** With `K = PᴴHP`, the member `P` is
  polarised by `H` when `J₀ᴴKJ₀ = K` and `−i·K·J₀` is positive definite.
- `conjTranspose_mul_J_mul_weilP`: `PᴴΩP = diag(W − Wᴴ, Wᴴ − W)` for `P = weilP W`.
- `isPolarisedBy_weilP`: **every member `weilP W` is polarised by `−i√d·Ω`**, for every `d > 0`.
- `isPreconnected_weilFamily`: **the family is connected.**
- `weil_algebraic_on_weilFamily`: **on this family the transport theorem has no structural hypothesis left**: if
  the two Weil classes are algebraic at one seed `seedP Z₀` and have semiregular transport along the family, they
  are algebraic at every member.
- Also, by a second route: `isPolarisedBy_seedForm` (each seed is polarised, from the Riemann relations of
  `ℂ^k/(ℤ^k + Zℤ^k)` proved in `Siegel/ComplexStructure.lean`), `isPreconnected_seedFamily`,
  `weil_algebraic_on_seedFamily`, `transport_antecedents`.

**Worked example: `k = 1`.** `W = τ` is one complex number and the condition `−i(τ − τ̄) = 2·Im τ > 0` is the upper
half-plane. `P = [[−τ̄, −τ], [1, 1]]`, `det P = τ − τ̄ = 2i·Im τ`. In the eigen-basis, `PᴴΩP = diag(τ − τ̄, τ̄ − τ)`,
so `K = −i√d·diag(2i·Im τ, −2i·Im τ) = diag(2√d·Im τ, −2√d·Im τ)`: positive on the `+i` line and negative on the
`−i` line, signature `(1, 1)`. Then `−i·K·J₀ = diag(2√d·Im τ, 2√d·Im τ)`, positive. For `k = 1` every `W` is
symmetric, so the family is the family of seeds, `E_τ × E_τ` with `K` acting. For `k = 2` the seeds are the
3-dimensional `ℍ₂` inside the 4-dimensional parameter space: the fourfolds `X × X̂` inside all fourfolds of Weil
type with this polarisation.

**The picture.** A member is a way of splitting `ℂ^{2k}` into two `k`-planes, the `+i` and `−i` eigenspaces of
`J`. The form `H` has signature `(k, k)`. The member is polarised when the two planes are perpendicular for `H`,
`H` is positive on the first and negative on the second. So a polarised member is a choice of a **positive
`k`-plane**, and the second plane is its perpendicular. The positive `k`-planes are the graphs
`{(−Wᴴw, w)}`, and positivity of the plane is positivity of `−i(W − Wᴴ)`: an open convex set, hence connected. The
seeds are the planes whose `W` is symmetric. Moving `W` off the symmetric matrices leaves the products `X × X̂`
while keeping the `K`-action and the polarisation: this is the direction in which Markman's theorem says
something.

**Analogy** (analogy only). In special relativity a time-like line in a space of signature `(1, 3)` is a choice of
observer; the set of observers (the mass shell) is connected and every observer sees the same metric. Here the
signature is `(k, k)`, an "observer" is a positive `k`-plane, and the family of observers is the parameter space.

**What is not proved.** The seed hypothesis and the transport are still assumed: `Alg` is abstract, and nothing
here makes a class algebraic. That every member polarised by `−i√d·Ω` is `weilP W` up to a change of basis inside
the two eigenspaces is `[hand]` (the planes are graphs), not Lean. That the family is the family of abelian
varieties of Weil type with a fixed discriminant, and which discriminant, is not stated: `det H = (−d)^k`
`[hand]`.

**Due diligence.** The antecedents of `SemiregularTransport d (seedForm d k) (weilFamily k) Alg φ` other than the
seed are now theorems for the two Weil classes (`isKRational_seedForm`, `isPreconnected_weilFamily`,
`isPolarisedBy_weilP`, and S47's Hodge statement), so the input is used non-vacuously. S48's
`semiregularTransport_empty` still shows that it gives nothing without the seed.

**Search record.** TauTrack: `Siegel/ComplexStructure.lean` (`transpose_mul_J_mul_complexStructure`,
`metricMatrix_mul_complexStructure`, `posDef_metricMatrix`), `Siegel/Basic.lean` (`posDef_cx_iff`),
`WeilSeed/Member.lean` (`jfam_seedP`, `J0_eq_fromBlocks`, `isUnit_det_seedP`). Mathlib:
`PosDef.conjTranspose_mul_mul_same`, `PosDef.of_dotProduct_mulVec_pos`, `det_fromBlocks_one₂₂`,
`Convex.isPreconnected`, `Continuous.matrix_fromBlocks`. Mathlib has `PosSemidef.fromBlocks₁₁` (Schur complement);
no block-diagonal `PosDef` lemma was found; `posDef_fromBlocks_diag` is proved here.

**Ladder line.**
- **Rung.** The Weil-class rung: the transport statement of S48 now has a family in Lean satisfying its
  structural hypotheses, of the right dimension `k²`.
- **Twin.** On the point ladder, `Modularity37` is the named input and `cusp37a` the explicit object it would
  apply to (step 3). Here `SemiregularTransport` is the named input and `weilFamily` the explicit family.
- **The eta quotient.** Not used.
- **Landscape.** For `k = 2` this is the family of Markman's theorem `[memory]`; for `k ≥ 4` the transport is
  open, and the family is the same construction.

**Ledger rows** (S52, step 5).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 5: `weil_algebraic_on_weilFamily` | S48's shape of Markman's theorem is conditional on exactly two things: the seed (the Weil classes are algebraic at `X × X̂`) and the transport | done; the seed is step 6's subject | step 6 |
| Step 5: the seed hypothesis `hseed` | at `X × X̂` the Weil classes are polynomials in divisor classes (S48 `weil_mem`, with the identification `[script]`); with an `Alg` that contains products of divisor classes, `hseed` would be a theorem | open: needs `Alg` instantiated and the two declarations of `weilRe` reconciled (S51 13's note) | step 6; CS5 |
| Step 5: every polarised member is some `weilP W` up to the centraliser `GL_k × GL_k` of `J₀` `[hand]` | the full set `{P : IsPolarisedBy (seedForm d k) P}` is the family times that centraliser, also connected | open, not needed: the transport is stated for a `Fam`, and `weilFamily` meets every isomorphism class | — |
| Step 5: `det (seedForm d k) = (−d)^k` `[hand]` | the discriminant of the Weil-type structure is fixed along the family; for `k = 2` it is trivial, the case of `X × X̂` | recorded, not in Lean | — |
| Step 5: `WeilHalfSpace k` | it is the unbounded realisation of the hermitian symmetric domain of `U(k, k)`, on which `U(k, k)` acts by `W ↦ (AW + B)(CW + D)⁻¹`; the Siegel space is the fixed locus of `W ↦ Wᵀ` | recorded `[memory]`; the action is not in Lean | — |
| Step 5: `isPolarisedBy_of_eigen` | any explicit family given by eigenvectors can be checked the same way (for instance the Prym or Schoen families of S43) | recorded; not attempted | — |

## Step 6: the Lefschetz step at the seed, for fourfolds (27 Nov 2026)

`tau-track/TauTrack/WeilSeed/Lefschetz.lean` with the generated `WeilSeed/LefschetzData.lean`: `[Lean]`, standard axioms,
no `sorry`; `lake build` passes (24679 jobs; the file builds in 33 seconds). No named input. Certificates:
`scripts/numerics/lefschetz_seed_certs.py` (0.3 seconds, asserting). Outline: `docs/PROOF-OUTLINES.md`, "S52 step
6". General `k`: the sheet CS-Lef below.

**Where we came from, where we are going.** S51 stage 13 identified the seed `X × X̂` inside S47's family and
proved that the symplectic group `Sp(M)` fixes its Weil classes (`lefAct_kLinear_det_one`). The next sentence of
that stage was quoted, not proved: "by Milne's theorem the invariants of this group are the classes spanned by
products of divisor classes". That sentence is what makes the seed hypothesis `hseed` of step 5 true. Here it is
proved for `k = 2`, the fourfold `X × X̂` with `X` an abelian surface, in degrees 2 and 4, where the Weil classes
live. The tool is step 4's: a sparse certificate checked by the kernel. For general `k` the statement is the first
fundamental theorem of invariant theory for `Sp`; the sheet says what that needs. Next: step 7.

**Objects and morphisms.**
- `M = ℚ⁴` with its alternating form, basis `p₁, p₂, q₁, q₂`; `V = M* ⊕ M = H₁(X × X̂, ℚ)`, eight coordinates.
- `Sp(M)` acts on `V` by `(g⁻ᵀ, g)`. Its Lie algebra `sp₄` (old: "infinitesimal symplectic transformations") is
  the matrices `X = [[A, B], [C, −Aᵀ]]` with `B`, `C` symmetric; it has dimension 10 and acts on `V` by
  `(−Xᵀ, X)`. The group is connected, so its invariants are the classes killed by the Lie algebra.
- `Λ^k ℚ⁸` in S51's coordinates (bitmasks), with the derivation induced by each generator (`derMat`).
  `spInv k N`: the common kernel of the ten derivations.
- **The three invariant classes of degree 2** (`lefDiv`): `A = p₁*∧q₁* + p₂*∧q₂*` in `Λ²M*`, `B = p₁∧q₁ + p₂∧q₂`
  in `Λ²M`, and `π = Σ_j e_j*∧e_j`, the pairing of `M*` with `M`. On `X × X̂` they are the classes of the
  polarisation of `X̂`, the polarisation of `X` and the Poincaré bundle `[hand]` (S48).

**Result** `[Lean]`.
- `spE_mem`: each of the ten generators satisfies `XᵀJ + JX = 0`. `tables_spec`: the tables used for the
  derivations are the action `(−Xᵀ, X)`.
- `iInf_ker_eq_span_sel`: S51's squeeze for a family of matrices (`M_t·B = 0`, `C·B = d`, `d − B·C = Σ X_t·M_t`).
- `spInv_two`: **the invariants of degree 2 are spanned by `A`, `B`, `π`**; dimension 3.
- `spInv_four`: **the invariants of degree 4 are spanned by the six products `A², AB, Aπ, B², Bπ, π²`**;
  dimension 6.
- `weilRe_model_mem`, `weilIm_model_mem`: `(B − dA)² − dπ²` and `(B − dA)·π` are invariants. (Letters of this entry: `A ∈ Λ²M*`, `B ∈ Λ²M`, the reverse of
  `WeilClasses/HodgeOnProduct.lean`; in those letters the classes are `(A − dB)² − dπ²` and `(A − dB)·π`, the Weil
  classes for `d⁻¹`, of the same field. Corrected in the docstring, 28 Nov 2026.)

**Worked example: the count `1, 3, 6, 3, 1`** `[script]` (calibration). The invariants of `sp₄` in degrees
`0, 2, 4, 6, 8` have dimensions `1, 3, 6, 3, 1`, fourteen in all. In degree 2 the three are `A`, `B`, `π`, one in
each of `Λ²M*`, `Λ²M`, `M* ⊗ M`. In degree 4 the six monomials of degree 2 in three letters are independent: no
relation yet. In degree 6 there are ten cubic monomials for a space of dimension 3, so seven relations appear;
the first is `A³ = 0`, because `A` lives on the four-dimensional `M*`. For `k = 1` the same count is `1, 3, 1`
(S51's `hodgeNoCM_two_two`, `_two_four`), five in all, and there already `A² = 0`. The Weil classes for
`K = ℚ(√−d)` are the real and imaginary parts of `(B − dA + √−d·π)²` (S48 6(a)):
`(B − dA)² − dπ² = d²A² − 2dAB + B² − dπ²` and `2√d·(B − dA)π`: two points of the six-dimensional space.

**The picture.** `V` is a phase space twice over: `M` and its dual. The group moves `M` and moves `M*` by the
inverse transpose, so the only things it cannot disturb are the three pairings one can write without choosing
anything: the form on `M`, the form on `M*`, and the evaluation of `M*` on `M`. The theorem says that in degree 4
every invariant is built from these three by multiplication: there is no invariant 4-form that is not a product
of invariant 2-forms. At the seed, an invariant of the group is a Hodge class that must be there for every `Z`,
and the three pairings are divisors: so the Weil classes at the seed are algebraic for the plainest reason.
Off the seed the group shrinks to a unitary group, `π` alone survives in degree 2, and the two Weil classes are
no longer products (S47 5(a)).

**Analogy** (analogy only; A19). The invariants of the rotation group in tensors are built from the dot product
and the determinant, and nothing else: that is the first fundamental theorem for rotations. Here the group is
symplectic, the "dot product" is the alternating form, and the theorem is checked in the one case the fourfold
needs.

**What is not proved.** General `k` (sheet CS-Lef). Degrees 6 and 8 for `k = 2` (the counts are by script).
That the model is Mathlib's exterior algebra and that `weilRe_model_mem`'s combination is S48's `weilClassRe`
(`[script]`, S48 6(a); the two files declaring `weilRe` cannot be imported together). That `A`, `B`, `π` are
divisor classes (`[hand]`). That the ten matrices span `sp₄` is checked by the script (rank 10), not in Lean; it
is not needed for the inclusion "invariants ⊆ span", which uses that they lie in `sp₄`. So `hseed` is not yet a
Lean theorem: `Alg` is abstract.

**Search record.** S51: `WeilSeed/Coordinates.lean` (`lefAct_kLinear_det_one`), `HodgeOnPowers/CodimTwo.lean`
(`eq_span_sel_of_cert`). S52 step 4: `toMatR_mul`, `wedge_support`, `derMat_eq_toMatR`. Mathlib has
`Matrix.symplecticGroup` and `SymplecticGroup.det_eq_one` but no symplectic Lie algebra acting on exterior
powers and no invariant theory (no first fundamental theorem for any classical group); TauCeti has none.
*Correction, 27 Nov 2026 (queue row 8(a)).* Wrong on two counts. TauCeti has the Lie-algebra action on exterior
powers (`exteriorPower.lieMap`, `ExteriorAlgebra.derivationOfEnd`), and it has invariant tensors of the
orthogonal group (`RepresentationTheory/ClassicalGroups/BrauerGenerators/Orthogonal/`, a first fundamental
theorem). No symplectic counterpart was found.
*Correction, 27 Nov 2026 (audit, `docs/batches/S55-progress.md`).* This correction was itself wrong twice. The symplectic counterpart is there:
`TauCeti.range_brauerActionSymp_two_eq_centralizer` (`BrauerGenerators/Symplectic/TwoStrands.lean`) and
`TauCeti.invariantForms_stdSymplecticRep_eq_span_stdSymplecticBilinForm` (`ClassicalGroups/Symplectic.lean`). And
for the orthogonal group TauCeti has the two-strand case (`range_brauerActionOrth_two_eq_centralizer`,
`invariants_eq_span_matchingTensor_two`) and the reduction `range_brauerActionOrth_eq_centralizer_iff`, not a first
fundamental theorem for every number of strands; for `O` and `Sp` alike that is absent at the pin and on `main`. For
`GL`, Schur–Weyl duality is there (`centralizer_span_range_map_const_eq_range_permTensorActionAlgHom`).

**Ladder line.**
- **Rung.** The Weil rung at its seed: for fourfolds, "invariant ⇒ product of divisors" is in Lean in the degree
  of the Weil classes.
- **Twin.** Step 4 was the same statement for the Hodge group of `E⁴` (`SL₂` or `U(1)`); here the group is
  `Sp₄`. Both are instances of "the invariants of the Lefschetz group are generated by divisors" (Milne).
- **The eta quotient.** Not used.
- **Landscape.** The fourteen invariants are one irreducible module for a second `sp₄` acting on degrees
  (`[memory]`, skew Howe duality): the Lefschetz algebra of the seed.

**Ledger rows** (S52, step 6).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 6: `spInv_four` at `k = 2` | with `Alg P` := "combinations of products of divisor classes" and the bridge to S48's classes, `hseed` of `weil_algebraic_on_weilFamily` would be a theorem for fourfolds | open: the bridge (CS5) and the reconciliation of the two `weilRe` | CS-Lef; CS5 |
| Step 6: general `k` | the first fundamental theorem for `Sp(M)` acting on `Λ(M* ⊕ M)` | open, construction sheet | CS-Lef |
| Step 6: `k = 3` (sixfolds; `Λ⁶ℚ¹²`, 924 coordinates, 21 generators) | the same certificate method; needs triple products (`wedge` twice) | not attempted | CS-Lef |
| Step 6: degrees 6 and 8 at `k = 2` have dimensions 3 and 1 `[script]` | the relations among cubic monomials (`A³ = 0` and six more), and Poincaré duality `Λ^k ≅ Λ^{8−k}` on invariants | recorded; not in Lean | — |
| Step 6: the fourteen invariants | one irreducible module of the dual `sp₄` (the Lefschetz algebra of the seed, generated by `A`, `B`, `π` and their adjoints) `[memory]` | recorded; a lead for S49's spinor road | — |
| Step 6: the lead on the Bianchi identity | here the six products are independent: no Bianchi-type relation in degree 4 at the seed, unlike step 4's top block | recorded | Leads |

## Steps 7(a), 7(b): the cyclotomic norm relation and Kolyvagin's derivative are in TauCeti; the derivative on a character (27 Nov 2026)

`tau-track/TauTrack/BirchSwinnertonDyer/EulerSystemPieces.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24701 jobs).
No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 steps 7(a), 7(b)".

**Where we came from, where we are going.** S51's stage 12 met the rank-2 wall, which was then read
as a question about Euler systems (Leads, 27 Nov 2026). Two pieces of pure algebra were listed as reachable in
Lean: the norm relation of cyclotomic units, and Kolyvagin's derivative identity. The lead also recorded "no
Euler-system or Kolyvagin code in Mathlib or TauCeti". The search this step made first shows that this was
incomplete: at our pin (`522d48f`, 25 Nov 2026) TauCeti has both pieces, more generally than the lead asked. So
for (a) and (b) this step states TauCeti's theorems in the lead's form, and adds one statement not found
there, the value of the derivative on a character. Next: 7(c), the distribution relation of
Siegel functions, which TauCeti does not have. (Checked again 27 Nov 2026: TauCeti has only the level-2 product
`siegelFunction_zero_half_mul_half_zero_mul_half_half`, `g₀g₁g₂ = 2ζ₈`, not the general relation.)

**Objects and morphisms.**
- `μ_m`: the `m`-th roots of unity; `ℚ(μ_m)`, the cyclotomic field. For a prime `ℓ ∤ m`, `ℚ(μ_m) ⊂ ℚ(μ_{mℓ})` has
  degree `ℓ − 1`. The **norm** `N` of an element is the product of its conjugates over the smaller field.
- `ζ` a primitive `mℓ`-th root of unity and `η = ζ^ℓ`, a primitive `m`-th root. `Frob_ℓ` on `ℚ(μ_m)` is `η ↦ η^ℓ`;
  its inverse is `η ↦ η^{ℓ'}` with `ℓℓ' ≡ 1 (mod m)`.
- **Cyclotomic units** (old: "circular units"): the numbers `1 − ζ`.
- A group `G`, an element `σ` with `σ^m = 1`, the group ring `ℤ[G]`. **Kolyvagin's derivative**
  `D = Σ_{i<m} i·σ^i` and the **norm** `N = Σ_{i<m} σ^{i+1}`.
- A **character**: a ring homomorphism `ℤ[G] → R` sending `σ` to `ω`, with `ω^m = 1`.

**Result** `[Lean]`.
- `cyclotomic_norm_relation` (TauCeti's `IsPrimitiveRoot.norm_one_sub_mul_one_sub_pow_of_not_dvd`, over `ℚ`):
  **`N_{ℚ(μ_{mℓ})/ℚ(μ_m)}(1 − ζ)·(1 − η^{ℓ'}) = 1 − η`**: the norm of the unit one level up is the unit below
  divided by its image under `Frob_ℓ⁻¹`.
- `cyclotomic_norm_relation_ten`: the case `m = 5`, `ℓ = 2`, `ℓ' = 3`.
- `kolyvagin_identity` (TauCeti's `sub_one_mul_kolyvaginDerivative_of_pow_eq_one`): **`(σ − 1)·D = m − N`**.
- `sub_one_mul_sum_natCast_mul_pow` (proved here): **for `ω ≠ 1`, `ω^m = 1` in a domain,
  `(ω − 1)·Σ_{i<m} i·ω^i = m`.** `sum_natCast_mul_pow_eq_div`: in a field the sum is `m/(ω − 1)`.

**Worked example.** `m = 5`, `ℓ = 2`: `ℚ(μ₁₀) = ℚ(μ₅)`, the extension has degree `ℓ − 1 = 1` and the norm is the
identity. With `ζ₁₀ = −ζ₅³` (so that `ζ₁₀² = ζ₅⁶ = ζ₅`): `1 − ζ₁₀ = 1 + ζ₅³`, and
`(1 + ζ₅³)(1 − ζ₅³) = 1 − ζ₅⁶ = 1 − ζ₅`: the relation, with `ℓ' = 3`. For the derivative: `m = 3`, `ω` a primitive
cube root of unity, `Σ i·ω^i = ω + 2ω²`, and `(ω − 1)(ω + 2ω²) = ω² + 2ω³ − ω − 2ω² = 2 − ω − ω² = 3`.

**The picture.** The `ℓ` solutions of `x^ℓ = η` are `ℓ` points on the unit circle, equally spaced. The product of
`1 − x` over all of them is `1 − η` (the polynomial `X^ℓ − η` at 1). One of the `ℓ` points is itself an `m`-th root
of unity, the old point `Frob_ℓ⁻¹(η)`; the other `ℓ − 1` are new, and they are exactly the conjugates of `ζ`. So
the norm is "all of them" divided by "the old one". The factor `1 − Frob_ℓ⁻¹` is the Euler factor at `ℓ`: an Euler
system is a family of classes whose norms differ by Euler factors. Kolyvagin's `D` is a discrete derivative: where
the norm `N` adds the translates with weights `1, 1, …, 1`, `D` adds them with weights `0, 1, …, m − 1`, and
`(σ − 1)D = m − N` says its failure to be invariant is the norm.

**Analogy** (analogy only; the unpublished notes on physical parallels A20–A22). `N` is a projector onto the invariant states and `D`
the corresponding "position" operator on a ring of `m` sites: `[σ, D]` is the identity up to the projector, the
discrete form of `[p, x] = 1`. On a state of momentum `ω ≠ 1` it gives `D = m/(ω − 1)`.

**What is not proved.** Nothing about Euler systems beyond these identities: no Galois cohomology classes, no
derived classes, no bound on a Selmer group.

**Search record.** TauCeti: `NumberTheory/Cyclotomic/DistributionRelation.lean` (the minimal polynomial of
`ζ_{mℓ}` over `F(μ_m)`, the norms of `1 − ζ`), `NormRelation.lean` (Rubin's `p`-extended cyclotomic numbers and
their norm relations, citing *Euler Systems* III §2.1), `Algebra/MonoidAlgebra/KolyvaginDerivative.lean`
(`kolyvaginDerivative`, `liftedNorm`, change of generator, products). No statement there evaluates `D` on a
character. Mathlib: `cyclotomic.irreducible_rat`, `mul_geom_sum`, `MonoidAlgebra.lift`.

**Ladder line.**
- **Rung.** Rank 2 (CS-R2): the algebra that every Euler-system argument starts from is available in Lean; the
  arithmetic input is not.
- **Twin.** S48 8(b)'s relation among Heegner points and the relation here have the same shape: a trace or norm
  equals an Euler factor applied to the class below.
- **The eta quotient.** The norm relation for Siegel units (7(c)) is the modular analogue, with `η`-quotients as
  the units.
- **Landscape.** The smallest Euler system (cyclotomic units, for `𝔾_m`) is in the library with its norm
  relations and derivative operators.

**Ledger rows** (S52, steps 7(a), 7(b)).

| From | Implication | Status | Where |
|---|---|---|---|
| 7(a), 7(b) are in TauCeti | S51's lead "no Euler-system or Kolyvagin code in Mathlib or TauCeti" is corrected: the cyclotomic norm relations and the derivative operators are there | done; the S51 Leads entry is annotated | S51-PROGRESS |
| `sub_one_mul_sum_natCast_mul_pow` | on the `ω`-eigenspace of a cyclic group of order `m`, `D` is `m/(ω − 1)`: Kolyvagin's derived class is the original class divided by `ω − 1`, up to `m` | recorded; it is the statement used with S51 12(E)'s `κ₅` | S51 12(E) |
| The norm relation over `ℚ` for every `m`, `ℓ` | with TauCeti's `NormRelation.lean` the whole system `{1 − ζ_m}` satisfies Rubin's axioms for the norms; the Galois-cohomological Euler system (Kummer classes) is not built | open, out of scope: needs Kummer theory in Galois cohomology | — |
| 7(c) | TauCeti's `SiegelFunction/` has the Siegel functions and no distribution relation | next sub-step | queue |
| 7(e) | `TauTrack/Siegel/BlockDiagonal.lean` (an earlier stage) already has the transformation law of the restriction to block-diagonal matrices; boundedness (Koecher) is recorded there as open | to be assessed in its own sub-step | queue |

## Step 7(c)(i): the distribution relation of Siegel functions, vertical half (27 Nov 2026)

`tau-track/TauTrack/EtaQuotients/SiegelDistribution.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes
(24705 jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 7(c)(i)".

**Where we came from, where we are going.** Steps 7(a) and 7(b) found the cyclotomic norm relation in the
library: the product of `1 − x` over the `ℓ` solutions of `x^ℓ = η` is `1 − η`. Kato's Euler system for modular
forms starts from the same statement one dimension up: the units `1 − ζ` on the circle become the Siegel
functions `g_r` on the modular curve, indexed by a point `r` of the torus `(ℝ/ℤ)²`, and the relation becomes
"the product of `g_s` over the `N²` points `s` with `N·s = r` is `g_r`" (Kubert–Lang). TauCeti has the functions
and their transformation under `SL₂(ℤ)`, but not this relation (search record below). The `N²` points form an `N × N` grid; this step
proves the relation along one side of the grid. Next: the other side, 7(c)(ii), and then the two together.

**Objects and morphisms.**
- The **Siegel function** (TauCeti's `siegelFunction`) of `r = (r₁, r₂) ∈ ℝ²`:
  `g_r(τ) = −e^{πiB₂(r₁)τ}·e^{πi r₂(r₁ − 1)}·(1 − w)·∏_{n ≥ 1}(1 − qⁿw)(1 − qⁿw⁻¹)`, with `q = e^{2πiτ}`,
  `w = e^{2πi(r₁τ + r₂)}` and `B₂(x) = x² − x + 1/6`. Here `w` is the point `r₁τ + r₂` of the elliptic curve
  `ℂ/(ℤτ + ℤ)` written multiplicatively, and `g_r` is, up to the elementary factor, the theta function of the
  curve at that point.
- **Dividing the second coordinate**: the `N` points `(r₁, (r₂ + b)/N)`, `b = 0, …, N − 1`. Their `w` are
  `w₀·ζᵇ`, with `ζ = e^{2πi/N}` and `w₀^N` the `w` of `r` on the curve with `τ` replaced by `Nτ`.

**Result** `[Lean]`.
- `prod_one_sub_pow_mul`: `∏_{b<N}(1 − ζᵇy) = 1 − y^N` for a primitive `N`-th root of unity `ζ` in a domain.
- `prod_tprod_one_sub_pow_mul`: `∏_{b<N} ∏_{n≥1}(1 − qⁿζᵇv) = ∏_{n≥1}(1 − q^{Nn}v^N)` for `|q| < 1`.
- `siegelFunction_prod_vertical`: **`∏_{b<N} g_{(r₁, (r₂+b)/N)}(τ) = (−1)^{N+1}·e^{πi(r₁ − 1)(N − 1)/2}·g_{(r₁, r₂)}(Nτ)`**
  for every real `r₁, r₂`, every `N ≥ 1` and every `τ` in the upper half-plane.

**Worked example: `N = 2`.** At an integer point the relation is empty: for `r = (0, 1)` the points are
`(0, 1/2)` and `(0, 1)`, and `g_{(0,1)}` has the factor `1 − w = 1 − e^{2πi} = 0` on both sides. A case with
content is `r = (1/2, 0)`. The points are `(1/2, 0)` and `(1/2, 1/2)`, whose functions are TauCeti's `g₁` and `g₂`
(Weber's `𝔣₁²` and `𝔣²` up to constants). The constant is `(−1)³·e^{πi(−1/2)(1/2)} = −e^{−πi/4}`, so
`g₁(τ)·g₂(τ) = −e^{−πi/4}·g₁(2τ)`. On the product side `w = ±q^{1/2}`, and
`(1 − qⁿ·q^{1/2})(1 + qⁿ·q^{1/2}) = 1 − q^{2n+1}`, which is the factor of `g₁` at `2τ`.

**The picture.** On the elliptic curve `ℂ/(ℤτ + ℤ)`, the `N` points `r₁τ + (r₂ + b)/N` are one point and its
translates by the `N`-torsion points `b/N` in the real direction. The quotient by that subgroup of translations
is the curve `ℂ/(ℤ·Nτ + ℤ)`, after rescaling by `N`: the `N` points become one point there. A function on the big
curve multiplied over a fibre of the quotient map is a function on the small curve: this is a norm, and the
theorem says the norm of the theta function at these points is the theta function downstairs. In the product
formula it is the cyclotomic identity `∏(1 − ζᵇy) = 1 − y^N` applied to every factor at once. The other half
divides in the direction of `τ` and leads back from `Nτ` to `τ`.

**Analogy** (analogy only). For a crystal with `N` atoms per cell at equal spacing, the product of the single-atom
amplitudes over the cell depends only on the cell: the short-wavelength structure cancels and what is left is the
same function on the coarser lattice.

**What is not proved.** The horizontal half and the full relation over the `N × N` grid (next sub-step). Nothing
about Kato's elements, which are built from these functions in `K₂`.

**Search record.** TauCeti: `ModularForms/SiegelFunction/Basic.lean` (`siegelFunction`,
`siegelFunction_eq_mul_tprod_mul_tprod`), `Transform.lean`, `ModularUnit.lean` (Siegel units under Kubert–Lang's
conditions); `Analysis/SpecialFunctions/QPochhammer.lean` (`multipliable_one_sub_pow_mul`). No distribution
relation for Siegel functions was found there. Mathlib: `X_pow_sub_C_eq_prod` (`FieldTheory/KummerExtension.lean`),
`Complex.isPrimitiveRoot_exp`, `Multipliable.tprod_finsetProd`.

**Ladder line.**
- **Rung.** Rank 2 (CS-R2), the Euler-system side: the first norm-type relation for modular units in the corpus.
- **Twin.** Step 7(a) for `𝔾_m`; here for the universal elliptic curve.
- **The eta quotient.** `g_r` is an eta-type product with a point inserted; at `N = 2` the three functions are
  Weber's, quotients of `η(τ/2)`, `η(2τ)`, `η(τ)`.
- **Landscape.** Cyclotomic units, then Siegel units: the two Euler systems whose norm relations are identities
  between infinite products.

**Ledger rows** (S52, step 7(c)(i)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 7(c)(i): the vertical half | the horizontal half `∏_{a<N} g_{((r₁+a)/N, r₂)}(Nτ) = c′·g_r(τ)` `[hand]`: regroup `∏_{m≥0}(1 − q^m w)` by `m mod N`, and `Σ_a N·B₂((r₁+a)/N) = B₂(r₁)` | next sub-step, 7(c)(ii) | queue |
| Both halves | the full relation `∏_{N·s ≡ r} g_s = c·g_r` on the `N × N` grid | after 7(c)(ii) | queue |
| Step 7(c)(i): the constant `(−1)^{N+1}e^{πi(r₁−1)(N−1)/2}` | for rational `r₁` it is a root of unity; in the 12th power of a Siegel unit it disappears, as in Kubert–Lang | recorded | — |
| Step 7(c)(i) at `N = 2`, `r = (1/2, 0)` | `g₁(τ)g₂(τ) = −e^{−πi/4}g₁(2τ)`, a relation among Weber functions; with TauCeti's `g₀g₁g₂ = 2ζ₈` it gives `g₀(τ)·g₁(2τ) = −2i` | recorded `[hand]` from the two Lean identities; the instance is not stated in Lean | — |

## Step 7(c)(ii): the horizontal half, and the distribution relation of Siegel functions (27 Nov 2026)

`tau-track/TauTrack/EtaQuotients/SiegelDistribution.lean` (extended): `[Lean]`, standard axioms, no `sorry`; `lake build`
passes (24705 jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 7(c)(ii)".

**Where we came from, where we are going.** Step 7(c)(i) multiplied the Siegel functions along one side of the
`N × N` grid of points dividing `r`, and landed on the curve with `τ` replaced by `Nτ`. This step multiplies along
the other side, which comes back from `Nτ` to `τ`, and puts the two together: the distribution relation of
Kubert and Lang, the modular analogue of step 7(a)'s norm relation. Step 7(c) is complete. Next: 7(d).

**Objects and morphisms.**
- As in 7(c)(i): `g_r(τ)`, `q = e^{2πiτ}`, `w = e^{2πi(r₁τ + r₂)}`.
- **Dividing the first coordinate**: the `N` points `((r₁ + a)/N, r₂)`, taken on the curve at `Nτ`. Their `w` are
  `qᵃ·w`: the point is moved by `a` steps of `τ`, a translate by `N`-torsion in the `τ`-direction of the curve
  `ℂ/(ℤ·Nτ + ℤ)`.
- **Regrouping** (`tprod_one_sub_regroup`): the bijection `ℕ ≅ {0, …, N − 1} × ℕ`, `m = nN + a` (Mathlib's
  `Nat.divModEquiv`), applied to an absolutely convergent product.
- The **second Bernoulli polynomial** `B₂(x) = x² − x + 1/6`, which carries the exponent of `q` in front of the
  product.

**Result** `[Lean]`.
- `tprod_one_sub_regroup`: `∏_m (1 − g_m) = ∏_{a<N} ∏_n (1 − g_{nN+a})` when `Σ|g_m|` converges.
- `sum_bernoulliFun_two`: **`Σ_{a<N} N·B₂((x + a)/N) = B₂(x)`.**
- `siegelFunction_prod_horizontal`:
  **`∏_{a<N} g_{((r₁+a)/N, r₂)}(Nτ) = (−1)^{N+1}·e^{−πi r₂(N − 1)/2}·g_{(r₁, r₂)}(τ)`.**
- `siegelFunction_prod_grid`: **the distribution relation**:
  `∏_{a<N} ∏_{b<N} g_{((r₁+a)/N, (r₂+b)/N)}(τ) = c·g_{(r₁, r₂)}(τ)`, for every real `r₁, r₂`, every `N ≥ 1` and
  every `τ` in the upper half-plane, with `c` the product of the constants of the two halves (in closed form
  `c = (−1)^{N+1}·e^{πi(N−1)(r₁ − r₂ − (N+1)/2)/2}` `[hand]`; a root of unity when `r₁, r₂` are rational).

**Worked example: `N = 2`.** The four points dividing `r = (0, 0)` by 2 are `(0, 0)`, `(0, 1/2)`, `(1/2, 0)`,
`(1/2, 1/2)`. `g_{(0,0)} = 0` (the factor `1 − w` vanishes), and the relation reads `0 = 0`: the origin has to be
left out, which is why TauCeti's `g₀g₁g₂ = 2ζ₈` for the three non-zero points is a separate statement (it is the
relation with the vanishing factor divided out, the analogue of `∏_{ζ^N = 1, ζ ≠ 1}(1 − ζ) = N`). For
`r = (1/2, 0)`: the points are `(1/4, 0)`, `(1/4, 1/2)`, `(3/4, 0)`, `(3/4, 1/2)`, and the product of their four
Siegel functions is a constant times `g₁`. For the Bernoulli relation at `N = 2`, `x = 0`:
`2·B₂(0) + 2·B₂(1/2) = 2/6 + 2·(1/4 − 1/2 + 1/6) = 1/3 − 1/6 = 1/6 = B₂(0)`.

**The picture.** The `N²` points `s` with `N·s = r` are a grid on the elliptic curve: the fibre of
multiplication by `N`. Multiplying a function over the fibre is the norm for that map, and the relation says the
norm of the theta function at `s` is the theta function at `N·s = r`. Multiplication by `N` factors as two
quotient maps, each by a cyclic group of order `N`: first by the torsion in the real direction (the roots of
unity `ζᵇ`, step 7(c)(i)), then by the torsion in the `τ`-direction (the shifts `qᵃ`, this step). The first is
the cyclotomic identity in every factor; the second is no identity at all in each factor, only a re-reading of
which factor belongs to which point: the factors `1 − q^m w` are dealt out to the `N` points according to
`m mod N`. The exponent of `q` in front has to be dealt out too, and that is exactly what
`Σ N·B₂((x + a)/N) = B₂(x)` does: `B₂` is the polynomial whose values distribute.

**Analogy** (analogy only). Dealing a deck into `N` hands and collecting it again: nothing is computed, but the
bookkeeping must close. `B₂` is the weight for which it does.

**What is not proved.** The closed form of the constant, and that it is a root of unity for rational `r`. The
relation with the origin removed for `r = 0` (the analogue of `g₀g₁g₂ = 2ζ₈` for general `N`). Nothing about
Kato's elements or their norm relations in `K₂`.

**Search record.** As 7(c)(i). Mathlib: `Nat.divModEquiv`, `Multipliable.tprod_prod'`, `tprod_eq_zero_mul'`,
`multipliable_one_sub_of_summable`, `Finset.prod_range_reflect`, `bernoulliFun_two`. TauCeti:
`summable_norm_pow_succ_mul`. No lemma regrouping a product over `ℕ` by residues was found (TauCeti has the
analogue for sums over `ℤ`, `Topology/Algebra/InfiniteSum/NatInt.lean`).

**Ladder line.**
- **Rung.** The Euler-system side of rank 2: the distribution relation behind the norm relations of Siegel units.
- **Twin.** 7(a): `N(1 − ζ_{mℓ})·(1 − Frob⁻¹η) = 1 − η`. Here the same shape with no Euler factor, because every
  point of the fibre is kept.
- **The eta quotient.** At `r = 0` with the origin removed the relation becomes a statement about `η`: the
  product of the `N² − 1` functions is a constant (for `N = 2`, `2ζ₈`).
- **Landscape.** `B₂` and its distribution property are the first Bernoulli-type identity of the corpus proved in
  Lean; the same property for `B_k` underlies the `p`-adic `L`-functions of S51 12(C).

**Ledger rows** (S52, step 7(c)(ii)).

| From | Implication | Status | Where |
|---|---|---|---|
| `siegelFunction_prod_grid` | for `r` rational with denominator `M`, the functions `g_s` of level `NM` multiply to those of level `M`: the distribution relation on `(ℚ/ℤ)²` | done in the form stated; the reduction modulo `ℤ²` uses TauCeti's `siegelFunction_add_intCast` and is not written out | — |
| The constant | closed form `(−1)^{N+1}e^{πi(N−1)(r₁ − r₂ − (N+1)/2)/2}` `[hand]`; a 12th power removes it for rational `r` | **closed** (queue row 10(b)): `siegelFunction_prod_grid'` | row 10(b) |
| `r = 0` | the relation with the origin removed, `∏_{s ≠ 0, N·s = 0} g_s = const`, generalising TauCeti's `g₀g₁g₂ = 2ζ₈` | open: needs the limit `g_r/(1 − w)` as `r → 0`, or a direct product computation with `η` | — |
| `sum_bernoulliFun_two` | the general `Σ_{a<N} N^{k−1}B_k((x + a)/N) = B_k(x)` (Raabe) | recorded; only `k = 2` is needed here | — |
| The two halves as norms for two isogenies | Kato's norm relations are these relations for the Siegel units on `Y(N)`, pushed to `K₂`; with step 7(a) the pattern "norm = Euler factor applied below" has both its cyclotomic and its modular instance of the distribution half | recorded; the `K₂` side is out of reach | CS-R2 |

## Step 7(d): `Δ ≡ η(z)ᵃη(pz)ᵃ (mod p)` for the six primes with `p + 1 ∣ 24` (27 Nov 2026)

`tau-track/TauTrack/EtaQuotients/TauCongruence.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24707
jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 7(d)".

**Where we came from, where we are going.** Ramanujan's `τ` is where the corpus started: `Δ = q∏(1 − qⁿ)²⁴`, with
the 24 of the lattice. S47 stage 1 recorded the congruences `Δ ≡ η(z)ᵃη(pz)ᵃ (mod p)` for the primes with
`p + 1 ∣ 24`; S48 7(a) proved the one at 11 in Lean (`τ(n) ≡ a_n(11a1) (mod 11)`); S51 stage 14 met the same six
products as the eta products of the cycle shapes `1ᵃpᵃ` of `M₂₄`. This step proves all six at once, by the
argument of S48 with the prime as a variable. Next: 7(e).

**Objects and morphisms.**
- `P = ∏_{n ≥ 1}(1 − qⁿ)` as an integer power series (Mathlib's `pentagonalSeries`); `Δ = q·P²⁴`
  (`deltaSeries`, S48), whose coefficients are `τ(n)`.
- **The eta product** `η(z)ᵃη(pz)ᵃ = q·P(q)ᵃ·P(q^p)ᵃ` (`etaPairSeries p a`): the leading power is `q` exactly when
  `a(1 + p) = 24`. It has weight `a` and level `p`.
- **Reduction modulo `p`**: the ring map `ℤ⟦q⟧ → 𝔽_p⟦q⟧`. **Frobenius**: in `𝔽_p⟦q⟧`, `f(q)^p = f(q^p)`.

**Result** `[Lean]`.
- `map_deltaSeries_eq_etaPair`: **for a prime `p` and `a` with `a(p + 1) = 24`,
  `q∏(1 − qⁿ)²⁴ = q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ` in `𝔽_p⟦q⟧`.**
- `ramanujanTau_modEq_etaPair`: **`τ(n) ≡ c_n (mod p)` for every `n`**, `c_n` the coefficients of `η(z)ᵃη(pz)ᵃ`.
- `prime_of_add_one_dvd`: the primes with `p + 1 ∣ 24` are `2, 3, 5, 7, 11, 23`.
- The six cases by name:

  | `p` | `a` | the form `η(z)ᵃη(pz)ᵃ` | Lean |
  |---|---|---|---|
  | 2 | 8 | weight 8, level 2 | `ramanujanTau_modEq_two` |
  | 3 | 6 | weight 6, level 3 | `ramanujanTau_modEq_three` |
  | 5 | 4 | weight 4, level 5 | `ramanujanTau_modEq_five` |
  | 7 | 3 | weight 3, level 7 | `ramanujanTau_modEq_seven` |
  | 11 | 2 | weight 2, level 11: the form of 11a1 | `ramanujanTau_modEq_eleven` |
  | 23 | 1 | weight 1, level 23 | `ramanujanTau_modEq_twentyThree` |

- `etaPairSeries_eleven`: at `p = 11` the series is S48's `eta11Series`.

**Worked example: `p = 23`** `[hand]`. `η(z)η(23z) = q·P(q)·P(q²³)`, and below `q²⁴` only `P(q)` matters:
`P = 1 − q − q² + q⁵ + q⁷ − …` (Euler's pentagonal numbers), so `c₁, …, c₈ = 1, −1, −1, 0, 0, 1, 0, 1`. Against
`τ`: `τ(2) = −24 ≡ −1`; `τ(3) = 252 = 11·23 − 1 ≡ −1`; `τ(4) = −1472 = −64·23 ≡ 0`; `τ(5) = 4830 = 210·23 ≡ 0`;
`τ(6) = −6048 = −263·23 + 1 ≡ 1`; `τ(7) = −16744 = −728·23 ≡ 0`; `τ(8) = 84480 = 3673·23 + 1 ≡ 1`. And `p = 5`:
`η(z)⁴η(5z)⁴ = q − 4q² + 2q³ + 8q⁴ − 5q⁵ + …`, with `τ(2) = −24 ≡ −4`, `τ(3) = 252 ≡ 2`, `τ(4) = −1472 ≡ 8`,
`τ(5) = 4830 ≡ 0 (mod 5)`.

**The picture.** `Δ` is the 24th power of one infinite product. Reducing modulo `p` lets `p` copies of a factor
`1 − qⁿ` be traded for one copy of `1 − q^{pn}`: Frobenius stretches the variable. Out of 24 copies, `a` stay as
they are and the other `pa` are traded for `a` stretched ones. This works without remainder exactly when
`a + pa = 24`. Geometrically the stretched product lives at level `p`: `Δ`, a form on the whole modular curve,
becomes modulo `p` indistinguishable from a form of lower weight `a` on the curve of level `p`. The six primes are
the divisors of 24 shifted by one; they are also the primes dividing the order of `M₂₄`, and `1ᵃpᵃ` is how an
element of order `p` permutes the 24 points `[memory]`.

**Analogy** (analogy only). Twenty-four identical oscillators; modulo `p`, a bundle of `p` of them is the same as
one oscillator at `p` times the frequency. The count closes for `p + 1 ∣ 24`.

**What is not proved.** That `η(z)ᵃη(pz)ᵃ` is a modular form of weight `a` and level `p` (TauCeti's eta-quotient
criterion gives it; not applied here); that it is a Hecke eigenform; any statement about Galois representations
(for `p = 23` the form of weight 1 is dihedral, and this congruence is the classical description of `τ(n)` modulo
23, `[memory]`).

**Search record.** S48 `EtaQuotients/Congruence11.lean` (`deltaSeries`, `ramanujanTau_eq_coeff`, `map_pentagonalSeries`);
Mathlib `FiniteField.PowerSeries.expand_card`. TauCeti has `Δ` as an eigenform
(`LevelOne/DiscriminantEigenform.lean`); no congruence for `τ` modulo these primes was found there.

**Ladder line.**
- **Rung.** The bottom rung of the point ladder (11a1) is the case `p = 11`; the other five primes have no
  elliptic curve (the weight is not 2).
- **Twin.** S47 9(c), `691·E₈⁽⁴⁾ ≡ −405·J`: a congruence between forms of different kinds; here between forms of
  different weights and levels.
- **The eta quotient.** This is the eta quotient of the ladder, at the six primes where it is a pure product.
- **Landscape.** Six congruences, one proof; the prime 691 (Eisenstein) is the seventh classical modulus and is
  of a different nature.

**Ledger rows** (S52, step 7(d)).

| From | Implication | Status | Where |
|---|---|---|---|
| `ramanujanTau_modEq_etaPair` | S47 stage 1's six congruences are in Lean; S48 7(a) is the case `p = 11` | done | this entry |
| `p = 23`, `a = 1` | `τ(n) (mod 23)` is given by the coefficients of `η(z)η(23z)`, which are 0, 1, 2 or −1 according to how `x³ − x − 1` splits modulo `n` prime `[memory]` | recorded; the splitting statement needs the dihedral form, not in Lean | S51 stage 14 |
| The six forms | each `η(z)ᵃη(pz)ᵃ` is a cusp form of weight `a` on `Γ₀(p)` with a character, by TauCeti's `etaQuotientCuspForm` | **closed** (queue row 9, a parallel line of work): `etaPairCuspForm`, on `Γ₁(p)`; and the space is a line, the form a Hecke eigenform | row 9 |
| `p = 2, 3, 5, 7` | `τ(n)` modulo 2, 3, 5, 7 also has closed forms in divisor sums (Ramanujan) `[memory]`; they follow from congruences between these eta products and Eisenstein series | recorded; not attempted | — |
| The cycle shapes `1ᵃpᵃ` of `M₂₄` | the other 15 shapes of S51 stage 14 are not pure powers of one prime and have no congruence of this kind with `Δ` | recorded | S51 stage 14 |

## Step 7(e): on the diagonal, a Siegel cusp form of degree 2 and weight below 12 vanishes (27 Nov 2026)

`tau-track/TauTrack/SiegelDiagonal/Vanishing.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24709
jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 7(e)".

**Where we came from, where we are going.** The lead asked for "the block-diagonal restriction of Siegel forms".
The search found it already in our own files, from the Siegel stages: `Siegel/BlockDiagonal.lean` (the
transformation law) and `Siegel/BlockRestriction.lean` (`SiegelModularForm.restrictLeft`: the restriction of a
form of degree `n + m` to `diag(Z₁, Z₂)` is a Siegel modular form of degree `n`). So the piece itself was done. Entry
A23 of the unpublished notes on physical parallels (experiment 5) names what it is for: the dyon partition function `1/Φ₁₀` has its pole on
the diagonal `z = 0`, because Igusa's cusp form of weight 10 vanishes there. This step proves that vanishing as a
theorem about every cusp form of weight below 12, from the Fourier–Jacobi expansion of the Siegel stages and
Mathlib's dimension formula. Step 7 is complete except for the author's lead on cubes, which is next.

**Objects and morphisms.**
- The Siegel upper half-space of degree 2: `Z = (τ z; z τ′)`. The point `Z` is the period matrix of an abelian
  surface; on the **diagonal** `z = 0` the surface is the product `E_τ × E_τ′` of two elliptic curves.
- A **Siegel modular form** `F` of degree 2 and weight `k`, with Fourier coefficients `a(M)` at symmetric integer
  matrices `M`; a **cusp form** has `a(M) = 0` unless `M` is positive definite (`IsCusp`).
- The **Fourier–Jacobi expansion** `F(τ, z, τ′) = Σ_c φ_c(τ, z)·e^{πi c τ′}` (`hasSum_fourierJacobi`), and the
  functions `τ ↦ φ_c(τ, 0)` (`fjZeroFun`).
- Cusp forms of level one, `CuspForm 𝒮ℒ k`, and Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`: there are
  none below weight 12 (the first is `Δ`).

**Result** `[Lean]`.
- `fjZeroFun_slash`: `τ ↦ φ_c(τ, 0)` transforms with weight `k` under `SL₂(ℤ)`.
- `norm_fjZeroFun_le`: for a cusp form, `|φ_c(τ, 0)| ≤ e^{−π(Im τ − 1)}·S` when `Im τ ≥ 1`.
- `fjZeroCusp`: **for a cusp form `F`, each `τ ↦ φ_c(τ, 0)` is a cusp form of weight `k` and level one.**
- `fjCoeff_zero_right_eq_zero`: for `k < 12`, `φ_c(τ, 0) = 0`.
- `apply_diag_eq_zero`: **a Siegel cusp form of degree 2 and weight `k < 12` vanishes at every `diag(τ, τ′)`.**

**Worked example: weight 10** `[memory]`. The cusp forms of degree 2 begin at weight 10, with Igusa's `χ₁₀`
(also written `Φ₁₀`), one-dimensional. The theorem says `χ₁₀(τ, 0, τ′) = 0`. Near the diagonal
`χ₁₀ ≈ c·z²·Δ(τ)Δ(τ′)`: the first term that survives is the second derivative in `z`, and it has weight
`10 + 2 = 12` in each variable, where `Δ` is waiting. At weight 12 the bound is sharp: `χ₁₂` restricts to a
non-zero multiple of `Δ(τ)Δ(τ′)`. Neither `χ₁₀` nor `χ₁₂` is constructed in our files, so in Lean the theorem has
no example yet beyond the zero form.

**The picture.** Fix `τ′` and move `τ`: the surface is `E_τ × E_τ′`, and `F` restricted to this family is a
function of the first curve alone. The symmetries of the first curve (`SL₂(ℤ)` acting on `τ`) are symmetries of
the product, so the restriction is a modular form of the same weight in `τ`. If `F` is a cusp form the restriction
dies as `E_τ` degenerates, so it is a cusp form in `τ`. Below weight 12 there is no such thing. The vanishing
is forced by a shortage of forms on the factor, not by any computation with `F`. Expanding in `τ′` first
(`Σ_c φ_c(τ, 0)·e^{πi c τ′}`) lets one variable be treated at a time.

**Analogy** (analogy only; A23). A wavefunction of two particles restricted to the configurations where they do
not interact is a combination of products of one-particle states of the same energy; if there are no
one-particle states at that energy, it vanishes there, and the first non-zero term measures the interaction
(here `z²`).

**What is not proved.** The order of vanishing (2 for `χ₁₀`), the coefficient `Δ(τ)Δ(τ′)`, and anything at weight
12 or above. A cusp form in Lean to apply it to: `χ₁₀` is not constructed. The statement for degree `n + m` with
`restrictLeft` (the index types of the degree-2 files, `Fin 2`, and of `BlockRestriction.lean`, `n ⊕ m`, differ).

**Due diligence.** The hypothesis "cusp form of weight `k < 12`" is satisfied in Lean only by the zero form; by
`[memory]` it is satisfied by the multiples of `χ₁₀`, and by nothing else non-zero (there are no cusp forms of
degree 2 below weight 10). So the theorem's content is exactly the statement about `χ₁₀`, conditional on its
existence.

**Search record.** TauTrack: `Siegel/BlockDiagonal.lean`, `Siegel/BlockRestriction.lean` (the restriction, already
done), `Siegel/FourierJacobi.lean` (`fjCoeff`, `hasSum_fourierJacobi`, `summable_fjCoeff`),
`Siegel/JacobiModular.lean` (`fjCoeff_modular`), `Siegel/JacobiHolomorphic.lean` (`differentiableAt_fjCoeff`),
`Siegel/SiegelPhi.lean` (the case `c = 0`, which this file follows), `Siegel/CuspForm.lean` (`IsCusp`). Mathlib:
`CuspForm.rank_eq_zero_of_weight_lt_twelve`, `OnePoint.isZeroAt_iff_forall_SL2Z`.

**Ladder line.**
- **Rung.** The Siegel side of the corpus: the first vanishing theorem on the locus of products.
- **Twin.** S44's product principle: on products, forms factor through the factors. Here the factor has no room.
- **The eta quotient.** `Δ = η²⁴` is the reason for the number 12.
- **Landscape.** The diagonal is the Humbert surface `H₁`; `χ₁₀` vanishes exactly there, to order 2, which is why
  `1/χ₁₀` has a double pole on it (`[memory]`).

**Ledger rows** (S52, step 7(e)).

| From | Implication | Status | Where |
|---|---|---|---|
| 7(e) as listed | the restriction of Siegel forms to block-diagonal matrices is `SiegelModularForm.restrictLeft`, already in `Siegel/BlockRestriction.lean` | done before S52; found by the search | — |
| `apply_diag_eq_zero` | Igusa's `χ₁₀` vanishes on the diagonal; `1/χ₁₀` has its pole there (A23, experiment 5) | done as a statement about every cusp form of weight `< 12`; `χ₁₀` itself is not in Lean | the unpublished notes on physical parallels A23 |
| `fjZeroCusp` at weight 12 | each `φ_c(τ, 0)` is a multiple of `Δ(τ)` (the space is one-dimensional, Mathlib's `rank_eq_one_of_weight_eq_twelve`), so `F(τ, 0, τ′) = Δ(τ)·g(τ′)`, and by the swap symmetry `g` is a multiple of `Δ`: `F(diag) = c·Δ(τ)Δ(τ′)` | **closed** (queue row 10(b)): `exists_apply_diag_eq` | row 10(b) |
| The order of vanishing | `∂²F/∂z²` at `z = 0` has weight `k + 2` in each variable; for `χ₁₀` it is `c·Δ(τ)Δ(τ′)` | open: needs the Taylor expansion of a Jacobi form in `z` (`Siegel/JacobiHolomorphic.lean` has the holomorphy) | — |
| A cusp form of degree 2 in Lean | `χ₁₀` as a product of the ten even theta constants, or as a Maass lift | open; `Siegel/Maass.lean` and `Siegel/ThetaForm.lean` are the starting points | — |

## Queue row 6: cubes modulo 9, 1728 and 1729, and the parity method on a curve of `j = 0` (27 Nov 2026)

`tau-track/TauTrack/ParityDescent/Cubes.lean`, `ParityDescent/ParityCube.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build`
passes (24715 jobs). No named input. One calibration script of a few seconds (run in line, not kept): it checked
the three quadratic forms below against a direct multiplication and counted solutions modulo 4, 5, 8, 16. Outline:
`docs/PROOF-OUTLINES.md`, "S52 queue row 6".

**Where we came from, where we are going.** Step 1 excluded the one non-trivial class of the descent on 11a3 by
reading two quadratic forms modulo 4, and the author, seeing `256 = 4⁴`, pointed at squares, cubes, `1728 = 12³` and
the taxicab number (Leads, "Squares, cubes and 1728"). That lead offered two things: the congruence of cubes
modulo 9, and the method of step 1 on a curve of `j = 0`. Both are done here. The first is short. The second
went further than the lead asked: on `y² + y = x³`, the curve of `j = 0` behind Fermat's cubic `x³ + y³ = 1`, the
same two checks exist and both are finite, one modulo 4 and one modulo 5. What remains for "rank 0" is the count
of classes in the field `ℚ(∛2)` and the port of step 1's bookkeeping: queue row 6b, sheet CS-Cubes. After this
row comes the BSD input the external review found (row 7), then the bridge to TauCeti's exterior powers (row 8).

**Objects and morphisms.**
- The ring `ℤ/9`. Cubing maps it onto `{0, 1, −1}`.
- The curve `E : y² + y = x³` (Cremona's 27a3), with `j = 0`; the model `y² = f(x) = x³ + 1/4` after
  `y ↦ y − 1/2` (`curve27a3Model`). It is 3-isogenous to the Fermat cubic `x³ + y³ = 1` (27a1) `[memory]`.
- The algebra of the 2-descent, `A = ℚ[T]/(f)`: with `β = 2T`, `β³ = −2`, so `A = ℚ(∛2)`
  (`root_A_curve27a3Model_eq`: `4T³ + 1 = 0`). Every element is `U + Vβ + Wβ²` (`exists_cube_coords`,
  `cube_coords_eq_zero`).
- The **descent map** (2-descent, the "`x − T` map" of S51): a rational point `(x, y)` goes to the class of
  `x − T` in `A^×` modulo squares.
- The unit `η = −(1 + β)` (`cubeEta`, with inverse `1 − β + β²`), of norm 1.
- The three forms: for `s = U + Vβ + Wβ²`, `η·s² = iii − ii·β − i·β²` (`cubeEta_mul_sq_coords`), with
  `i = V² + 2UV + 2UW − 2W²`, `ii = U² + 2UV − 4VW − 2W²`, `iii = 2V² + 4UW − U² + 4VW`.

**Result** `[Lean]`.
- `cube_zmod_nine`, `sum_two_cubes_zmod_nine`, `sum_three_cubes_zmod_nine`, and for integers
  `int_sum_two_cubes_emod_nine`, `int_sum_three_cubes_emod_nine`: a cube is `0, ±1` modulo 9; two cubes never sum
  to `3, 4, 5, 6` modulo 9; three cubes never to `4` or `5`.
- `thirteen_eq_sum_two_rat_cubes`, `thirteen_ne_sum_two_int_cubes`, `thirteen_ne_sum_three_int_cubes`:
  `13 = (7/3)³ + (2/3)³`, and 13 is not a sum of two, or of three, integer cubes.
- `rat_sum_two_cubes_ne_cube`, `rat_sum_two_cubes_ne_1728`: **a cube, and `1728 = 12³` in particular, is not a sum
  of two non-zero rational cubes.** This is Mathlib's `fermatLastTheoremThree` (Euler's case of Fermat's theorem)
  moved to `ℚ` by Mathlib's `fermatLastTheoremFor_iff_rat`; nothing of ours is in the proof.
- `taxicab_1729`, `sum_two_cubes_eq_1729`, `sum_two_cubes_unique_of_lt_1729`: **`1729 = 1³ + 12³ = 9³ + 10³`,
  these are its only representations, and below 1729 a sum of two cubes of natural numbers has one
  representation** (`0` allowed as a cube).
- `even_of_cube_point_mod_four`, `int_cube_point_descent`, `no_rat_cube_point`: `i = 0`, `ii = 1/2` has no
  rational solution (descent at 2).
- `zero_of_cube_one_mod_five`, `int_cube_one_descent`, `no_rat_cube_one`: `i = 0`, `ii = 0`, `iii = 1` has no
  rational solution (descent at 5).
- `cubeEta_mul_sq_ne_point`: **for every rational `x` and every `s` in `A`, `x − T ≠ η·s²`**: no rational point of
  `y² + y = x³` has the class `[η]`.
- `cubeEta_mul_sq_ne_one`: **`η` is not a square in `ℚ(∛2)`.**

**Worked example 1: 12, 13 and the congruence.** Modulo 9 the cubes of `0, 1, …, 8` are `0, 1, 8, 0, 1, 8, 0, 1, 8`.
So two cubes sum to one of `0, 1, 2, 7, 8` and three cubes to one of `0, 1, 2, 3, 6, 7, 8`. `13 ≡ 4`: no three
integer cubes sum to 13. With denominators the obstruction is gone: `7³ + 2³ = 343 + 8 = 351 = 13·27`, so
`13 = (7/3)³ + (2/3)³`. Dividing by 3 leaves the ring where 9 means anything. `1728 = 12³ ≡ 0` passes the
congruence and is still not a sum of two cubes, even with denominators; that needs Fermat's theorem for exponent
3, not a congruence. `1729 ≡ 1` and it is a sum of two cubes twice.

**Worked example 2: the check modulo 4.** Take integers `a, b, c, d` with `i(a, b, c) = 0` and
`2·ii(a, b, c) = d²` (the point system with denominators cleared). Modulo 2: `d² ≡ 0`, so `d` is even, `d² ≡ 0`
modulo 4, so `ii` is even; `ii ≡ a²`, so `a` is even. `i ≡ b²`, so `b` is even. With `a`, `b` even,
`i ≡ −2c²` modulo 4, so `c` is even. All four are even; divide by 2 and the same equations hold; repeat. Only
`d = 0` survives, and `d` was a denominator. Lean checks the `4⁴ = 256` quadruples (`decide`).
The torsion points pass, as they must: at `x = 0`, `x − T = −β/2 = (β²/2)²`, because `β⁴ = −2β`. The class is
trivial.

**Worked example 3: the check modulo 5.** Modulo 5, `X³ + 2 = (X − 2)(X² + 2X + 4)`, so `β ↦ 2` is a reduction
`ℤ[β] → 𝔽₅`. It sends `η = −(1 + β)` to `−3 = 2`, and 2 is not a square modulo 5 (the squares are `0, 1, 4`). So
`η·s² = d²` forces `d ≡ 0` and `s(2) ≡ 0`; the other factor `𝔽₂₅` then forces `s ≡ 0`. Lean checks the `5⁴ = 625`
quadruples. Modulo every power of 2 the same system has solutions (512 primitive ones modulo 16 `[script]`): the
prime that sees the obstruction is 5, not the prime of the descent.

**The picture.** `ℚ(∛2)` is a three-dimensional space over `ℚ` with axes `1`, `β`, `β²`. A rational point of the
curve gives the vector `x − β/2`: it lies on a line, with `β²`-coordinate 0 and `β`-coordinate `−1/2`. The
vectors `η·s²` sweep out a cone. "A point has class `[η]`" says the cone meets the line: the quadric `i = 0`
(no `β²`-coordinate) and the quadric `ii = 1/2`. Looking at the two quadrics through the 2-adic lens, coarsely,
modulo 4, they do not meet in any point with a non-zero denominator. The second check is the statement that the
cone `η·s²` does not pass through the vector `1`, and the lens for that is the prime 5.

**Analogy** (analogy only). Both descents are the proof that `√2` is irrational: an equation `d² = 2·(…)` forces
every unknown to be even, then the halves satisfy the same equation. In step 1 and here the "2" is the prime of
the descent; in the second check the role of 2 is played by 5.

**The author's remark, placed.** That `1728 = 12³` is where numbers pass to being sums of
two cubes: `1728` is one cube and cannot be split into two (`rat_sum_two_cubes_ne_1728`); the next integer is the
first to be a sum of two cubes in two ways (`sum_two_cubes_unique_of_lt_1729`). That at some point sums
of two cubes run out and sums of three cubes begin: modulo 9 two cubes miss `3, 4, 5, 6`, three cubes miss only
`4, 5`, and four cubes miss nothing (`4 = 1 + 1 + 1 + 1`). The three statements are different in kind: the first
is Fermat's theorem (a curve of rank 0), the second a finite search, the third a congruence.

**What is not proved** (as of this row; the rank was proved in row 6b, next). That `y² + y = x³` has rank 0: the two theorems exclude the class `[η]` and show it is
not trivial, and the missing half is that `1` and `[η]` are the only classes of square norm unramified outside
the bad primes (sheet CS-Cubes; queue row 6b). The 3-descent coordinates of the lead (classes in `ℚ(ρ)^×` modulo
cubes) were not built: Mathlib's proof of the case `n = 3` is that descent, in `ℤ[ζ₃]` on the multiplicity of
`λ = ζ₃ − 1` (`[source, P]`: the header of `Mathlib/NumberTheory/FLT/Three.lean`, which also uses the
congruence modulo 9 for its first case). Whether `x³ + y³ = 1729` has rank 2 stays `[memory]`, unchecked.
Nothing on which integers are sums of three cubes beyond the congruence.

**Due diligence.** No named input. `rat_sum_two_cubes_ne_cube` is Mathlib's theorem restated, and is recorded as
such. The two `ParityCube` theorems are statements about the algebra `A` of the model `y² = x³ + 1/4`; that this
model is 27a3 after `y ↦ y − 1/2` is not a Lean statement here (no `VariableChange` lemma, as `ParityDescent/Rank11.lean` has
for 11a3): it belongs to row 6b. The 1729 statements are for natural numbers; with negative cubes allowed the
first number with two representations is smaller (`91 = 3³ + 4³ = 6³ − 5³`, `[hand]`).

**Search record.** Mathlib: `Mathlib/NumberTheory/FLT/Three.lean` (`fermatLastTheoremThree`,
`cube_of_castHom_ne_zero`: cubes modulo 9 for its case 1), `FLT/Basic.lean` (`fermatLastTheoremFor_iff_rat`);
no statement on 1729, taxicab numbers, or sums of three cubes was found. TauCeti: nothing found on sums of cubes, and no file
on the field `ℚ(∛2)` (wrong, corrected 27 Nov 2026 in the audit: TauCeti has `ℚ(∛2)` in
`NumberField/Global/Orders/CubeRootTwo.lean`, `cubeRootTwoOrder`, and `FieldTheory/GaloisGroups/Cubic.lean`,
`discr_X_pow_three_sub_two`, `irreducible_X_pow_three_sub_two`, `natCard_gal_X_pow_three_sub_two`; neither gives the
class number or the units, which `Cubic108` proves) (corrected in row 6b: the two files first named here,
`LocalField/WorkedExamples/NonGaloisCubic.lean` and `SiegelFunction/ClassNumberOne.lean`, are about `∛5` over
`ℚ₅` and about Siegel functions). Ours: `ParityDescent/ParityObstruction11.lean`
(`exists_common_denominator`, reused), `ParityDescent/Rank11.lean` (the template).

**Ladder line.**
- **Rung.** The point ladder at `j = 0`, conductor 27: the third curve on which the parity method runs (11a3,
  37a1, 27a3).
- **Twin.** `j = 1728`, the curve `E_i` of the Hodge side; `12 = lcm(4, 6)` of the two automorphism groups.
- **The eta quotient.** `η(3z)²η(9z)²` is the form of level 27 `[memory]`; `27 = 3³` is not prime, so it is off
  stage 14's prime ladder.
- **Landscape.** The Fermat cubic and Euler's theorem; the prime 5 entering a descent at 2.

**Ledger rows** (S52, queue row 6).

| From | Implication | Status | Where |
|---|---|---|---|
| `cubeEta_mul_sq_ne_point`, `cubeEta_mul_sq_ne_one` | the image of the descent map of 27a3 is trivial; rank 0; Euler's theorem by our route | **done in queue row 6b**: `finrank_point_curve27a3`, `fermatLastTheoremFor_three_of_descent` (by a substitution, with no isogeny) | row 6b |
| Three curves done by hand (11a3, 37a1, 27a3) | the lead "a general parity test for `y² + y = cubic`": the forms `i`, `ii`, `iii` as functions of `a₂, a₄, a₆` | open: lead (Leads, step 1(d)); now three data points, and one case (27a3) where the second check needs an odd prime | Leads |
| `zero_of_cube_one_mod_five` | the unit `η` is a non-square at the prime `(β − 2)` above 5: the "second check" is a reduction of the unit, so for any curve it is a search over small primes for one where `η` is a non-residue | done here; the general statement is one line with a ring map `𝓞 → 𝔽_p` and is used in row 6b | row 6b |
| `sum_three_cubes_zmod_nine` | the only known obstruction for sums of three cubes `[memory]` | done as stated | — |
| 1729 | the curve `x³ + y³ = 1729` has two independent points `[memory]` | not attempted: it needs a descent on `y² = x³ − 432·1729²`, a different field for each `n` | — |

## Queue row 7: the Manin input of the three-input theorem, corrected (27 Nov 2026)

`tau-track/TauTrack/BirchSwinnertonDyer/Curve11ThreeInputs.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes. No script.
This is a correction found by an external reviewer.

**Where we came from, where we are going.** S48 proved BSD for 11a1 from four named inputs, one of them the equation
`Ω = 5·L(f, 1)`. S51's audit (finding F2) saw that, with the torsion order 5 and the Tamagawa number 5 proved, this
equation is the leading-coefficient half of the statement being proved, and replaced it with Manin's statement
about periods (`BirchSwinnertonDyer/ManinLattice11.lean`). S52 step 1(b) proved the rank and dropped that input, but its structure was
built on S48's, so the old equation came back in, while the entry and `S51-inputs.md` row 13 said "row 7′". The
record and the Lean now agree. Next is row 6b (rank 0 for the `j = 0` curve), then row 8.

**Objects and morphisms.**
- `Λ_f` (`periodLattice11`, S36): the lattice of integrals of `f(z)dz` over closed paths on `X₀(11)`,
  `f = η(z)²η(11z)²`. `omegaLattice11 = 2πi·Λ_f`.
- `κ = Im ∫₀^{i∞} f(z)dz`, a positive real number.
- `IsRealPeriod Λ t`: `t > 0`, `t ∈ Λ`, and every real point of `Λ` is an integer multiple of `t`.
- `Ω = E11Q.minimalRealPeriod`: TauCeti's real period of the minimal model of 11a1.
- The chain of structures: `BSDInputs11Three` (S52, three fields) `→ ManinBSDInputs11` (S51, four fields; the rank
  filled in by `finrank_point_curve11a2`) `→ BSDInputs11` (S48, four fields; the equation derived by
  `realPeriod_eq_five_mul_Lf_one`) `→` TauCeti's `BirchSwinnertonDyer`.

**Result** `[Lean]`.
- `BSDInputs11Three`: fields `modularity`, `maninLattice : IsRealPeriod omegaLattice11 Ω`, `sha`.
- `bsdInputs11Three_iff`: the three inputs hold exactly when the coefficients agree, `Ω = 10πκ`, and `#Ш = 1`.
- `BSDInputs11Three.toManinBSDInputs11`, `.toBSDInputs11`, and `.realPeriod_eq`: **`Ω = 5·L(f, 1)` is a consequence
  of the inputs, not one of them.**
- `birchSwinnertonDyer_11a1_of_three`: unchanged statement, now through `birchSwinnertonDyer_11a1_of_lattice`.

**Worked example: where the 5 comes from.** The input says `Ω = 10πκ`. The 10 is `2·5`: the path from `0` to `i∞`
is one fifth of a closed path on `X₀(11)` (`Λ_f ∩ iℝ = ℤ·5iκ`, S36; the 5 is the order of the class of
`(0) − (∞)`), and multiplying by `2πi` turns `5iκ` into `−10πκ`. Separately `L(f, 1) = 2πκ` (`Lf_one_eq`). So
`Ω = 10πκ = 5·(2πκ) = 5·L(f, 1)`. In the old form the 5 was assumed; in this form it is counted.

**The picture.** `Λ_f` is a lattice in the plane; the input says only where the curve's real period sits on it: at
the first point of `2πi·Λ_f` on the positive real axis. Nothing in that sentence knows about `L`-values.

**Due diligence.** The input does not contain the conclusion as stated: no `L`-value, torsion order or Tamagawa
number appears in it. It is true as Lean states it only if `Ω = 10πκ`, by `bsdInputs11Three_iff`; that equation is
checked numerically to `10⁻³⁵` (`S51-inputs.md`, row 7′) and is not proved. Witnesses: the lattice has a real period
and only one (`isRealPeriod_omegaLattice11`, `IsRealPeriod.unique`). As S51's recheck (15(b)) said and still holds:
given the proved lemmas, the new input is equivalent to the old equation, as any true sufficient input about one
real number must be. What changed is which side is assumed and which is proved.

**How the slip happened.** `BirchSwinnertonDyer/Curve11ThreeInputs.lean` was written by copying S48's structure and deleting the `rank` field;
the entry was written from `S51-inputs.md`. Neither was checked against the other. The rule "a named input must
not contain its conclusion" was applied to the document and not to the file.

**Ledger rows** (S52, queue row 7).

| From | Implication | Status | Where |
|---|---|---|---|
| The slip | every other `structure … : Prop` of S52 should be read against its row in `S51-inputs.md` | done in this step: `Modularity389` (`BirchSwinnertonDyer/AnalyticRank389.lean`) matches row 13 field by field; S52 has no other input structure (`grep "^structure" TauTrack/S52/`) | — |
| `bsdInputs11Three_iff` | the Manin input is one real equation `Ω = 10πκ`; a proof needs the period lattice of the Weierstrass curve (TauCeti has the real period only) and the pullback of the Néron differential | open: not attempted, it is the content of "Manin constant 1" for `X₀(11) = E`; S36 has `Λ_f` | `S51-inputs.md` row 7′ |

## Queue row 6b: `y² + y = x³` has rank 0 and three rational points; Fermat's theorem for cubes from the descent (27 Nov 2026)

`tau-track/TauTrack/ParityDescent/ParityAtPrime.lean`, `ParityDescent/Cubic108.lean`, `ParityDescent/Rank27.lean`, `ParityDescent/FermatCubes.lean`: `[Lean]`, standard
axioms, no `sorry`; `lake build` passes (24725 jobs). No named input, no script. Outline:
`docs/PROOF-OUTLINES.md`, "S52 queue row 6b".

**Where we came from, where we are going.** Step 1 proved rank 0 for 11a3 by a descent in a cubic field, with one
class left over and excluded by parity. Row 6 found the same two checks on the `j = 0` curve `y² + y = x³` and left
the bookkeeping on the sheet CS-Cubes. This row does the bookkeeping. It went through as the sheet predicted, with
one change from step 1: two primes are removed from the bad set, 2 and 3. Then the torsion is a finite search, and
the three rational points give Fermat's theorem for exponent 3 by a substitution of one line. That theorem is
Euler's and is in Mathlib; this is a second route to it, through our own method. The author's lead on cubes
(27 Nov 2026) is closed by it. Next in the queue: the bridge to TauCeti's exterior powers (row 8).

**Objects and morphisms.**
- `E : y² + y = x³` over `ℚ` (`curve27a3`, an integral model; Cremona's 27a3), discriminant `−27`, `j = 0`.
- The model `W : y² = x³ + 1/4` (`curve27a3Model`) and the isomorphism `y ↦ y − 1/2` (`variableChange27`,
  `pointEquiv27`).
- `K = ℚ(β)`, `β³ = −2`, the algebra of the 2-descent. Its ring of integers `𝓞`, the primes `(β)` above 2 and
  `(1 − β)` above 3, the units `±(1 + β)ᵏ`.
- The **descent map** `μ : E(ℚ) → K^×/K^{×2}`, `(x, y) ↦ x − T`, whose kernel is `2E(ℚ)`; its image lies in the
  **Selmer group** (the classes that are locally in the image at every place).
- `A(S, 2)`: the classes whose valuation is even at every prime of `K` not above `S`. `A(∅, 2)`: even everywhere.
- The norm `N : K^× → ℚ^×`. The image of `μ` has square norm.
- The substitution `(r, s, t) ↦ (x, y) = (rt/s², r³/s³)` from solutions of `r³ + s³ = t³` to points of `E`.

**Result** `[Lean]`.
- `ParityDescent/ParityAtPrime.lean`: `not_dvd_norm_of_notMem`, `two_dvd_toAdd_valuationOfNeZero_of_isSquare`: S51's "parity at
  2" for any prime `p`: if `(θ)` is the only prime above `p` and `v_p(N θ) = 1`, a class of square norm has even
  valuation at `(θ)`.
- `ParityDescent/Cubic108.lean`: for `K` generated by a root `θ` of `X³ + 2`: `discr_neg_and_ge` (`−108 ≤ d_K < 0`),
  `norm_generator` (`N θ = −2`), `norm_one_sub_generator` (`N(1 − θ) = 3`), `eq_span_generator_of_two_mem`,
  `eq_span_one_sub_of_three_mem`, **`classNumber_eq_one`**, `units_rank_eq_one`.
- `ParityDescent/Rank27.lean`: `selmerGroup₂_curve27a3Model_le_selmerGroupA_empty` (every Selmer class is unramified, at 2 and 3
  too), `card_selmerGroupA_empty_curve27a3Model` (`#A(∅, 2) = 4`), `eq_one_or_eq_cubeEta` (square norm leaves `1`
  and `[η]`), `cubeEta_notMem_range_μ`, **`range_μ_curve27a3Model_eq_bot`**,
  **`finrank_point_curve27a3 : rank E(ℚ) = 0`**.
- `ParityDescent/FermatCubes.lean`: `x_eq_zero_of_curve27a3` (**a rational solution of `y² + y = x³` has `x = 0`**),
  `rat_points_curve27a3`, **`card_point_curve27a3 : #E(ℚ) = 3`**,
  **`fermatLastTheoremWith_rat_three_of_descent`**, **`fermatLastTheoremFor_three_of_descent :
  FermatLastTheoremFor 3`** (Mathlib's statement), `rat_sum_two_cubes_ne_1728_of_descent`.

**Every cog, in order.**
1. A Fermat triple gives a point. If `r³ + s³ = t³` with `rst ≠ 0`, put `y = r³/s³`. Then
   `y(y + 1) = r³(r³ + s³)/s⁶ = r³t³/s⁶ = (rt/s²)³`. So `(rt/s², r³/s³)` is on `E`, with `x ≠ 0`.
2. A point gives a class. `x − T` in `K^×` modulo squares, `T = β/2`.
3. The class is unramified away from 2 and 3 (TauCeti's bound: the discriminant of `x³ + 1/4` is `−27/16`).
4. It is unramified at 2 and 3 as well. Its norm is a square (it is `y²`). Above 2 there is one prime, `(β)`, of
   norm 2; above 3 one prime, `(1 − β)`, of norm 3. So the valuation of the class at that prime is the 2-adic,
   respectively 3-adic, valuation of a square: even.
5. Unramified classes are units modulo squares, because every ideal is principal: `{±1}·(1 + β)^ℤ` modulo squares,
   four classes: `1`, `−1`, `1 + β`, `−(1 + β)`.
6. Their norms are `1, −1, −1, 1`. Square norm leaves `1` and `η = −(1 + β)`.
7. `η` is not a square (row 6: descent at 5), so these are two classes; and no point has the class `η` (row 6:
   parity modulo 4).
8. So every point has trivial class: `E(ℚ) = 2E(ℚ)`. A finitely generated group with that property and no
   2-torsion has rank 0.
9. Rank 0 means every point is torsion. Torsion points have integer coordinates with `(2y + 1)² ∣ 4·27`
   (Nagell–Lutz, TauCeti), or have order 2.
10. The search: `x = 0`. This contradicts step 1.

**Worked example: the numbers.**
- The norm in `ℤ[β]`: `N(a + bβ + cβ²) = a³ − 2b³ + 4c³ + 6abc` `[hand]`. `N(β) = −2`, `N(1 − β) = 1 + 2 = 3`,
  `N(1 + β) = 1 − 2 = −1`.
- `(1 − β)³ = 1 − 3β + 3β² − β³ = 3(1 − β + β²)`, and `1 − β + β²` is the inverse of `−(1 + β)`: 3 is a unit times
  the cube of `1 − β`.
- Minkowski's bound: `(4/π)·(3!/3³)·√108 ≈ 1.2732 × 0.2222 × 10.392 ≈ 2.94`. Every ideal class contains an ideal
  of norm at most 2; the only prime ideal of norm 2 is `(β)`.
- Torsion: `(2y + 1)²` divides 108 and is odd, so it is 1 or 9: `y ∈ {0, −1}` or `y ∈ {1, −2}`. Then
  `x³ = y² + y` is `0` or `2`, and 2 is not a cube. Order 2 would need `y = −1/2`, `x³ = −1/4`, `(4x)³ = −16`.
- The near miss `9³ + 10³ = 12³ + 1`: with `r = 9`, `s = 10`, `y = 729/1000` and
  `y(y + 1) = 729·1729/10⁶ = (9/100)³·1729`. It is a cube exactly if 1729 is, and `1729 = 12³ + 1`.

**The picture.** Draw `y(y + 1) = x³` in the plane: one branch through `(0, 0)` and `(0, −1)`, both on the line
`x = 0`. The two points are inflection points, each of order 3, and with the point at infinity they are the whole
group `ℤ/3`. A Fermat triple would be a rational point off that line. The
descent says: to each rational point attach the "square class" of `x − T` in `ℚ(∛2)`; the arithmetic of that
field (one prime over 2, one over 3, all ideals principal, one fundamental unit) leaves two possible labels, and
the second label fails a parity test. So every point is a double, and a rational point that is a double of a
double of a double … without end must be torsion.

**Analogy** (analogy only). A lock with four tumblers, two settings each. The field cuts the sixteen settings to
four (units modulo squares), the norm cuts four to two, and the parity test modulo 4 cuts two to one.

**What is not proved.** Nothing about `x³ + y³ = n` for `n ≠ 1`. The rank of the Fermat cubic itself (27a1,
3-isogenous to this curve) is not stated: the substitution avoids the isogeny. That the three points form `ℤ/3`
as a group (it has three elements, so it is, but no `AddEquiv` with `ZMod 3` is written). That the case `n = 3`
follows from the rank of a curve of conductor 27 is classical
`[memory]`.

**Due diligence.** No named input. `fermatLastTheoremFor_three_of_descent` has Mathlib's statement
`FermatLastTheoremFor 3`. Independence from Mathlib's proof was checked in Lean: `fermatLastTheoremThree` is not in
the import closure of `ParityDescent/FermatCubes.lean`, and a traversal of the 84325 constants the theorem depends on does not
meet it. `ParityDescent/Cubes.lean` (row 6) does import Mathlib's proof, for `rat_sum_two_cubes_ne_cube`; the same statement at
1728 is now also `rat_sum_two_cubes_ne_1728_of_descent`, without it. The slip in row 6's search record is
corrected there: TauCeti has no file on `ℚ(∛2)`. (Wrong too: see the correction at row 6, 27 Nov 2026. TauCeti has
`CubeRootTwo.lean` and `GaloisGroups/Cubic.lean`; not the class number or the units.)

**Search record.** TauCeti: `RingTheory/Norm/Basic.lean` (`PowerBasis.norm_algebraMap_sub_gen`, used for
`N(1 − θ)`), `NumberField/Index/Discriminant.lean`, `EllipticCurve/DivisionPolynomial/NagellLutz.lean`
(`isInteger_or_order_two_of_torsion_rat`), `Torsion/Discriminant.lean`
(`evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat`), `Torsion/WorkedExamples.lean` (the template for the search),
`MordellWeil/XSubT.lean`. Mathlib: `NumberField/ClassNumber.lean`
(`isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime`), `FLT/Basic.lean` (`fermatLastTheoremFor_iff_rat`).
Ours: `Descent/ParityAtTwo.lean`, `ParityDescent/Cubic44.lean`, `ParityDescent/Rank11.lean`.

**Ladder line.**
- **Rung.** The point ladder at conductor 27, `j = 0`: rank 0, three points. Third curve with the rank proved by
  the parity method (11a3, 37a1 as a replacement for the real cut, 27a3).
- **Twin.** `E_i` (`j = 1728`) on the Hodge side; this curve has complex multiplication by `ℤ[ρ]`, the hexagonal
  lattice, which the author's remark of 16 Nov 2026 tied to sums of two cubes.
- **The eta quotient.** `η(3z)²η(9z)²` at level 27 `[memory]`.
- **Landscape.** Euler's theorem; the family `y² + ny = x³` for "`n` is a sum of two rational cubes".

**Ledger rows** (S52, queue row 6b).

| From | Implication | Status | Where |
|---|---|---|---|
| `fermatLastTheoremFor_three_of_descent` | Fermat's theorem for exponent 3 by a 2-descent | done; a second proof of a theorem Mathlib has | — |
| The substitution `y = r³/s³` | `r³ + s³ = n·t³` gives a point of `y² + y = n·x³`, that is of `Y² + nY = X³`: "`n` is a sum of two rational cubes" is a question about one curve for each `n`, with descent field `ℚ(∛(2n²))` | open: lead (Leads, "Sums of two cubes, one curve for each `n`"); `n = 13` and `n = 1729` have points of infinite order `[memory]`, so there the method can only bound | Leads |
| `finrank_point_curve27a3` | rank 0 for the Fermat cubic 27a1 by the 3-isogeny | open, not needed for the theorem; would need a 3-isogeny in TauCeti's `Hom`, as step 1(b) built the 5-isogeny | — |
| `ParityDescent/ParityAtPrime.lean` | S51's `Descent/ParityAtTwo.lean` is its case `p = 2`; the removal of a prime from `S` works whenever there is one prime above `p` of residue degree 1 and `v_p(disc)` is the only obstruction | done as a separate file; S51's file is left as it is | — |
| `card_point_curve27a3` | the left side of BSD for 27a3 at rank 0: torsion 3, and the `L`-function is that of a Hecke character of `ℚ(ρ)` (S42) `[memory]` | not attempted: lead for a later batch (it joins S42's Hecke `L`-functions to the point ladder) | — |
| Three curves by the parity method | the general parity test for `y² + y = cubic` (Leads, step 1(d)) | open: lead; 27a3 adds a case with two primes removed and the second check at an odd prime | Leads |

## Queue row 8(a): a derivation of the exterior algebra is a sum of creations after contractions (27 Nov 2026)

`tau-track/TauTrack/ExteriorBridge/FockDerivation.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24763
jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 queue row 8(a)".

**Where we came from, where we are going.** Steps 4 and 6, and S51 stage 10, prove their statements in a coordinate
model: basis `k`-vectors are bitmasks, and the action of an endomorphism is a matrix `derMat` whose signs are
"`(−1)` to the number of bits strictly between". An external reviewer asked how that model is tied to the
verified exterior algebra, and the author made it the first priority (27 Nov 2026): to tie our statements to TauCeti's verified
definitions of the exterior algebra and of Hodge structures. TauCeti
has the action as a definition (`exteriorPower.lieMap`, the restriction of `ExteriorAlgebra.derivationOfEnd`) and
has the two elementary operators in coordinates (wedge with a basis vector; contraction with a coordinate). No
statement joining them was found there (search record below). This entry proves that sentence, in general, and reads off the
matrix of `lieMap k f` in Mathlib's basis, with the model's sign. It is also the first statement of S53's
picture (the cohomology of `Eⁿ` as a fermionic Fock space) to be proved. What remains for row 8 is on the sheet
CS-Bridge: the dictionary between bitmasks and subsets, then the Hodge classes as TauCeti's types.

**Objects and morphisms.**
- `M`, a module with a finite basis `b` indexed by a linearly ordered set `I`; `⋀ M`, the exterior algebra
  (Mathlib's `ExteriorAlgebra R M`), with basis `e_S = b_{s₁} ∧ … ∧ b_{s_k}` for finite sets
  `S = {s₁ < … < s_k}` (`b.ExteriorAlgebra`); `⋀ᵏ M`, the span of the `e_S` with `#S = k` (`b.exteriorPower k`).
- **Creation** (exterior multiplication) by a vector `m`: `x ↦ m ∧ x`. **Contraction** (interior product) by a
  linear form `d`: `d ⌟ (v₁ ∧ … ∧ v_k) = Σ (−1)^{j−1} d(v_j)·v₁ ∧ … v̂_j … ∧ v_k` (`contractLeft`).
- The **derivation** `D_f` of `⋀ M` induced by an endomorphism `f`: `D_f(v₁ ∧ … ∧ v_k) = Σ v₁ ∧ … f(v_j) … ∧ v_k`
  (`ExteriorAlgebra.derivationOfEnd`; on `⋀ᵏ M` it is `exteriorPower.lieMap k f`).
- A **monomial** endomorphism: `f(b_s) = c(s)·b_{π(s)}` for a map `π : I → I` and scalars `c`. Every operator of
  S51 stage 10 and of steps 4 and 6 (`e`, `f`, `J`, the ten generators of `sp₄`) is of this kind.

**Result** `[Lean]`.
- `createContract_mem_derivationLieAlgebra`: `x ↦ m ∧ (d ⌟ x)` is a derivation of `⋀ M`.
- `derivationOfEnd_smulRight`: it is `D_f` for the rank-one map `f(v) = d(v)·m`.
- `derivationOfEnd_eq_sum`: **`D_f x = Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ x)`** for every `x` in `⋀ M`.
- `derivationOfEnd_basis_of_monomial`: **for a monomial `f`,
  `D_f e_S = Σ c(s)·(−1)^{#{u ∈ S : u < s} + #{u ∈ S∖{s} : u < π s}}·e_{S∖{s} ∪ {π s}}`**, the sum over `s ∈ S`
  with `π s ∉ S∖{s}`.
- `coe_lieMap_basis_of_monomial`: the same for `exteriorPower.lieMap k f` on Mathlib's basis vector
  `b.exteriorPower k S` (`coe_basis_exteriorPower` identifies the two bases).
- `neg_one_pow_card_lt_add_card_lt`: for `s, p ∉ T`, `(−1)^{#{u ∈ T : u < s} + #{u ∈ T : u < p}}` is `(−1)` to
  the number of elements of `T` strictly between `s` and `p`. With `T = S∖{s}`, `p = π s`, this is the sign of
  `CodimTwo.derEntry`.

**Worked example.** `M = ℚ⁴` with basis `x₀, y₀, x₁, y₁` in positions `0, 1, 2, 3`, and `J : x_j ↦ y_j`,
`y_j ↦ −x_j` (so `π = (0 1)(2 3)`, `c = (1, −1, 1, −1)`). Take `S = {0, 2}`, the vector `x₀ ∧ x₁`.
- `s = 0`: `π s = 1 ∉ {2}`. Below `0` in `S`: none. Below `1` in `{2}`: none. Term `+e_{{1, 2}} = y₀ ∧ x₁`.
- `s = 2`: `π s = 3 ∉ {0}`. Below `2` in `S`: one. Below `3` in `{0}`: one. Sign `(−1)² = +`. Term
  `+e_{{0, 3}} = x₀ ∧ y₁`.
So `J(x₀ ∧ x₁) = y₀ ∧ x₁ + x₀ ∧ y₁`, which is the Leibniz rule done by hand. A case with a sign: `S = {1, 2}`
(`y₀ ∧ x₁`), `s = 2`, `π s = 3`: no element of `{1}` lies strictly between 2 and 3, sign `+`, term
`y₀ ∧ y₁`; and `s = 1`, `π s = 0`: none between, `c = −1`, term `−x₀ ∧ x₁`. For `S = {0, 3}`, `s = 0`,
`π s = 1`: none between, `+y₀ ∧ y₁`. For `J` the count never gives a sign, because `π` swaps neighbours. It does
for an operator that carries a vector across another: with `b₀ ↦ b₂` and `S = {0, 1}`, one element of `{1}` lies
below 2, and the formula gives `−e_{{1, 2}}`; by hand, `b₂ ∧ b₁ = −b₁ ∧ b₂`.

**The picture.** Think of the positions `0, …, d − 1` as boxes in a row, and `e_S` as the row with the boxes of
`S` occupied. Contraction by `b_s*` empties box `s`; to do it the vector in box `s` is first carried to the front
of the row, and each occupied box it passes costs a sign. Creation by `b_p` fills box `p`, carrying the new
vector from the front to its place, again a sign for each occupied box passed. Empty `s`, then fill `p`: the
boxes passed twice cancel, and what is left is the boxes strictly between `s` and `p`. A derivation does this for
each occupied box in turn and adds the results. A basis vector is killed by the move if box `p` is already
occupied by something other than what was just removed.

**Analogy** (S53's reading; the unpublished notes on physical parallels A23). In a fermionic Fock space the boxes are one-particle
states, `e_S` is the state with those states occupied, creation and contraction are `a†_p` and `a_s`, and the
statement is "a one-body operator is `Σ f_{ps}·a†_p a_s`". The exclusion principle is `b_p ∧ b_p = 0`.

**What is not proved.** That `derMat` (the bitmask matrix of `HodgeOnPowers/CodimTwo.lean`) is the matrix of `lieMap k f`: the
formula is now the same on both sides, but the dictionary between a bitmask and a `Finset (Fin d)` is not
written. Nothing yet about the wedge of the model, or about Hodge types. These are the sheet CS-Bridge.

**Due diligence.** No named input. The statements are about TauCeti's `ExteriorAlgebra.derivationOfEnd` and
`exteriorPower.lieMap` and Mathlib's `Module.Basis.ExteriorAlgebra` and `Module.Basis.exteriorPower`, with no
definition of ours in the conclusions except `createContract`, which unfolds to TauCeti's two operators.

**Search record, and corrections to earlier ones.** TauCeti (pin `522d48f`):
`LinearAlgebra/ExteriorAlgebra/Derivation/OfEnd.lean` (`derivationOfEnd`, `eq_derivationOfEnd`: uniqueness),
`Algebra/Lie/ExteriorPower.lean` (`lieMap`, `lieMap_apply_ιMulti`, `lieMap_wedge`),
`LinearAlgebra/ExteriorAlgebra/Contraction.lean` (`ι_mul_basis`, `contractLeft_coord_basis`, `basisEraseSign`,
`ι_mul_eq_involute_mul`), `ExteriorAlgebra/Coordinates.lean` (creation and contraction on coordinate vectors,
anticommutation relations), `LinearAlgebra/CliffordAlgebra/Contraction.lean` (`contractLeft_mul`),
`CliffordAlgebra/Derivation.lean` (`derivation_contractLeft`), `ExteriorPower/NumberOperator.lean`
(`Σ εᵢιᵢ = p` on degree `p`: the case `f = 1` of this entry's theorem). No statement expressing
`derivationOfEnd f` through creations and contractions was found.
The records of step 4, step 6, the sheet CS-Lef and S51's sheet CS5 said that TauCeti had no Lie-algebra action on
exterior powers and nothing on types `(p, q)`. That was wrong: they were found on 27 Nov 2026 after
the external review. The three records are annotated.

**Ladder line.**
- **Rung.** The cycle ladder: the bookkeeping under S51 stage 10, step 4 and step 6 now has one general theorem
  on the library's side.
- **Twin.** S47's `hodgeSubalgebra` (circle-fixed classes) and S48 13(b) (fixed by the circle = type `(k, k)`):
  the same action, on `ℝ`-coordinates.
- **The eta quotient.** None here.
- **Landscape.** The Fock space of S53; the Clifford action of TauCeti (`c(v) = ε(v) − ι(v)`), where spinors
  (the author's S49 road) live on the same space.

**Ledger rows** (S52, queue row 8(a)).

| From | Implication | Status | Where |
|---|---|---|---|
| `coe_lieMap_basis_of_monomial` | `derMat d k N π c` is the matrix of `lieMap k f` in the basis of masks | open, next: queue row 8(b), sheet CS-Bridge item 1 | CS-Bridge |
| `derivationOfEnd_eq_sum` | S53 stage 1 ("`H^•(Eⁿ)` is a Fock space; one-body operators are bilinears") has its first theorem | done as stated; S53 is not started; its scheduling is to be decided by the author | the plan of S53 (not published) |
| `derivationOfEnd_eq_sum` at `f = 1` | TauCeti's number operator `Σ εᵢιᵢ = p` on degree `p` | already in TauCeti (`NumberOperator.lean`); consistent | — |
| The Lie bracket | `[a†_p a_s, a†_q a_t] = δ_{sq} a†_p a_t − δ_{tp} a†_q a_s` is `derivationOfEnd` being a Lie homomorphism (TauCeti) read through this entry | not written out: no use for it yet | — |
| Search-record errors | steps 4 and 6, CS-Lef, S51 CS5 said TauCeti lacked these pieces | corrected in place, with the date | this entry |

## Queue row 8(b): the bitmask model is Mathlib's exterior power, and `derMat` is the matrix of `lieMap` (27 Nov 2026)

`tau-track/TauTrack/ExteriorBridge/MaskBridge.lean`, `ExteriorBridge/HodgeExteriorPower.lean`: `[Lean]`, standard axioms, no `sorry`;
`lake build` passes (24767 jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 queue row
8(b)".

**Where we came from, where we are going.** Row 8(a) proved, on the library's side, what the derivation of an
operator does to a basis vector `e_S`, with the sign "number of elements strictly between". S51 stage 10, step 4
and step 6 compute with the same rule on bitmasks. This entry writes the dictionary between a bitmask and a
subset, proves that the two rules are the same rule, and so identifies the model with `⋀[ℚ]^k (Fin d → ℚ)` and
its matrices `derMat` with TauCeti's `exteriorPower.lieMap`. The dimension theorems of step 4 are restated about
the library's objects. This answers the first half of the author's first priority (27 Nov 2026): the link to
the verified exterior algebra. The second half, Hodge types, is row 8(d). Next: 8(c), the wedge.

**Objects and morphisms.**
- A **mask** `m < 2^d`, and its subset `maskSet d m = {u : Fin d | bit u of m is set}`.
- The model's list `masks d k` of the masks with `k` bits, in increasing order; `mk d k i` its `i`-th entry;
  `maskSub d k N i = maskSet d (mk d k i)`.
- `derEntry d π c T S` (S51): the model's coefficient of `e_T` in `D(e_S)`, a fold over the bits of `S`.
- `lieCoef π c T S`: the same coefficient written with subsets: the sum over `u ∈ S` with `π u ∉ S∖{u}` and
  `T = S∖{u} ∪ {π u}` of `c(u)·(−1)^{#{v ∈ S∖{u} strictly between u and π u}}`.
- `monomialEnd π c`: the endomorphism `e_u ↦ c(u)·e_{π u}` of `ℚ^d`; `complexJ n`, `raiseE n`, `lowerF n`: the
  operators `J`, `e`, `f` of S51 as endomorphisms of `ℚ^{2n}`.
- `maskCoords d k N : ⋀[ℚ]^k (Fin d → ℚ) → (Fin N → ℚ)`: the coordinate of `x` at the basis vector of the `i`-th
  mask, read in Mathlib's basis.

**Result** `[Lean]`.
- `BitFacts d`, with `bitFacts_four`, `bitFacts_six`, `bitFacts_eight`: five facts about bits below `2^d`,
  checked by the kernel for the three values of `d` in use.
- `derEntry_eq_lieCoef`: **`derEntry` on two masks is `lieCoef` on their subsets.**
- `repr_derivationOfEnd_basis`: the coordinate of `D_f e_S` at `e_T`, for TauCeti's derivation in Mathlib's basis,
  is `lieCoef π c T S`.
- `maskSub_injective`, `exists_maskSub_eq`: the masks of the model list the `k`-subsets of `Fin d`, each once.
- `maskCoords_injective`, `maskCoords_surjective`, `maskCoordsEquiv`: **the coordinates are an isomorphism
  `⋀[ℚ]^k (Fin d → ℚ) ≃ ℚ^N`.**
- `maskCoords_lieMap`: **`maskCoords (lieMap k f x) = derMat ·ᵥ maskCoords x`**, for every degree `k`, every
  monomial operator, `d ∈ {4, 6, 8}`.
- `lieMap_eq_zero_iff`: kernels correspond.
- `maskCoords_mem_hodgeCM_iff`, `maskCoords_mem_hodgeNoCM_iff`: **`hodgeCM n k N` is the kernel of
  `lieMap k (complexJ n)`, and `hodgeNoCM n k N` the common kernel of `lieMap k (raiseE n)` and
  `lieMap k (lowerF n)`**, read in coordinates.
- `finrank_hodge_Ei_four_degree_two`, `finrank_hodge_Ei_four_degree_four`, `finrank_hodge_E_four_two`,
  `finrank_hodge_E_four_four`: **in `⋀² ℚ⁸` and `⋀⁴ ℚ⁸`, the kernel of the derivation of `J` has dimension 16 and
  36, and the common kernel of `e` and `f` has dimension 10 and 20.** These are step 4's numbers, now statements
  with no definition of the model in them.

**Worked example: one mask.** `d = 4`, the mask `5 = 0101₂`: bits 0 and 2, the subset `{0, 2}`, the vector
`x₀ ∧ x₁`. Apply `J` (`0 ↦ 1`, `2 ↦ 3`, coefficients `+1`).
- In the model: bit `s = 0`: `S − 2⁰ = 4`, bit 1 of 4 is clear, target `4 + 2¹ = 6 = 0110₂`; the "between" mask
  is `2^{max(0,1)} − 2^{min(0,1)+1} = 2 − 2 = 0`, no bits, sign `+`. Bit `s = 2`: `S − 4 = 1`, bit 3 clear,
  target `1 + 8 = 9 = 1001₂`; between mask `2³ − 2³ = 0`, sign `+`.
- In subsets: `{0, 2} → {1, 2}` and `{0, 2} → {0, 3}`, signs `+`.
- `6 ↔ {1, 2}` and `9 ↔ {0, 3}`: the same two terms, `y₀ ∧ x₁ + x₀ ∧ y₁`.
A between mask that is not empty: positions 0 and 3 give `2³ − 2¹ = 6 = 0110₂`, the positions 1 and 2.

**The picture.** A mask is the row of boxes of row 8(a) written as a binary number, box `u` being the digit of
`2^u`. Emptying box `s` is subtracting `2^s`, filling box `p` is adding `2^p`, "is box `p` occupied" is one bit
test, and the occupied boxes strictly between are the bits of `S` under a window of ones from position
`min + 1` to `max − 1`. The model does with arithmetic on one integer what the library does with finite sets.
The list of masks in increasing order is the list of `k`-subsets in the order that compares largest elements
first (colexicographic), and the coordinates are numbered along it.

**Analogy** (analogy only). Two ledgers of the same accounts, one kept in words and one in a code. Row 8(a) wrote
the rule in words; this row checks the code book and then reads every entry of one ledger off the other.

**What is not proved.** The five bit facts for every `d` (they are finite checks at `d = 4, 6, 8`; the general
statements are lemmas on `Nat.testBit`, not written). The wedge of the model (row 8(c)). That the kernel of
`lieMap k J` is the space of rational classes of type `(p, p)` in TauCeti's sense, and the same for step 6's ten
generators (row 8(d)). The spanning halves of step 4's theorems ("spanned by products of divisor classes") are
not restated: they need the wedge.

**Due diligence.** No named input. The four dimension theorems mention only Mathlib's `⋀[ℚ]^k (Fin 8 → ℚ)`,
TauCeti's `exteriorPower.lieMap`, and our `monomialEnd`, which is `Basis.constr` on the standard basis
(`monomialEnd_apply_basis`). That the kernels are "the Hodge classes" is S51's reading (the Hodge group of `E_i`
is generated by `J`; without CM it is `SL₂`), `[source, S]` there, and is not a Lean statement.

**Search record.** Lean core: `Nat.testBit` lemmas (`eq_of_testBit_eq`, `testBit_lt_two_pow`). Mathlib:
`Combinatorics/Colex.lean` (`Finset.equivBitIndices : ℕ ≃ Finset ℕ`, which is the same dictionary for subsets of
`ℕ`; not used, because the model's operations are `−2^s`, `+2^p` and `&&&`, for which it has no lemmas),
`ExteriorAlgebra/Basis.lean` (`basis_apply_powersetCard`), `ExteriorPower/Basis.lean`. TauCeti:
`ExteriorPower/Coordinates.lean` (`piEquiv`: coordinates through `finChooseEquiv`, whose order was not compared
with ours; `maskCoordsEquiv` is built on our own index map).

**Ladder line.**
- **Rung.** The cycle ladder at `E⁴`: step 4's dimensions are statements about the library's exterior powers.
- **Twin.** S47's `hodgeSubalgebra`: the same kernel over `ℝ`.
- **The eta quotient.** None.
- **Landscape.** The numbers 10, 16, 20, 36 that the author read as string-theory dimensions
  (the unpublished notes on physical parallels A23) are now dimensions of kernels of TauCeti's `lieMap`.

**Ledger rows** (S52, queue row 8(b)).

| From | Implication | Status | Where |
|---|---|---|---|
| `maskCoords_lieMap` | S51 stage 10(b)'s theorems for `n = 2, 3` (`d = 4, 6`) transfer in the same way | not restated: one line each with `bitFacts_four`, `bitFacts_six`; left for the sweep (row 10) | row 10 |
| `maskCoords_lieMap` | step 6's `spInv` (ten generators given by tables) is the common kernel of ten `lieMap`s | open: row 8(d) | CS-Bridge |
| `BitFacts d` by a finite check | the statement for every `d` | open, recorded on the sheet CS-Bridge: five lemmas on `Nat.testBit`; not needed for any result in the corpus (all use `d ≤ 8`) | CS-Bridge |
| `maskCoordsEquiv` vs TauCeti's `piEquiv` | the two coordinate systems differ by a permutation of `Fin N`, or are equal | not checked; nothing depends on it | — |
| The kernel of `lieMap k J` | rational classes of type `(p, p)` (`typeSubmodule`) | open: row 8(d) | CS-Bridge |

## Queue row 8(c): the wedge of the model is the product of the exterior algebra; step 4 with no model in its statement (27 Nov 2026)

`tau-track/TauTrack/ExteriorBridge/MaskWedge.lean`, `ExteriorBridge/HodgeExteriorPower.lean`: `[Lean]`, standard axioms, no `sorry`;
`lake build` passes (24769 jobs). No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 queue row
8(c)".

**Where we came from, where we are going.** Row 8(b) identified the model's coordinates with Mathlib's exterior
power and its matrices with TauCeti's `lieMap`, and restated the dimensions of step 4. The other half of step 4
says the classes of degree 4 are *spanned by products of divisor classes*, and a product in the model is its
`wedge`, with its own sign rule. This entry proves that sign rule in the exterior algebra, identifies the two
products, and restates step 4 in full: the statement now mentions only `⋀[ℚ]^k (Fin 8 → ℚ)`, TauCeti's `lieMap`
and TauCeti's `wedge`. With this, the first half of the author's request (the link to the verified exterior
algebra) is complete for step 4. Next: 8(d), the Hodge types and step 6.

**Objects and morphisms.**
- `e_S`, `e_T`: basis vectors of the exterior algebra for finite sets `S`, `T` of positions.
- `inversions S T`: the number of pairs `s ∈ S`, `t ∈ T` with `t < s`.
- The model's `wedge` on coordinate vectors and its sign `wsign d S T` (S51): a fold over the bits of `S` of the
  number of bits of `T` below.
- TauCeti's `exteriorPower.wedge : ⋀ᵏ × ⋀ˡ → ⋀^{k+l}`, the product of the exterior algebra restricted to degrees.
- For an operator `f`: `ker (lieMap k f)`, the classes of degree `k` it kills.

**Result** `[Lean]`.
- `basis_mul_basis`: **`e_S · e_T = (−1)^{inversions S T}·e_{S ∪ T}` if `S` and `T` are disjoint, and `0` if
  not**, for any commutative ring and any basis indexed by a linear order.
- `and_eq_zero_iff_disjoint`, `maskSet_or`: on masks, "`&&&` is zero" is disjointness and `|||` is union
  (general).
- `wsign_eq`: the model's sign is `(−1)^{inversions}` (`BelowFact d`, checked by the kernel for `d = 4, 6, 8`).
- `maskCoords_wedge`: **if `x`, `y` have integer coordinates `u`, `v`, then `x ∧ y` has the coordinates
  `wedge … u v`.**
- `eq_span_wedge_of_model`: the transfer of a spanning theorem.
- `ker_lieMap_complexJ_four_eq_span`: **on `E_i⁴`, the classes of `⋀⁴ ℚ⁸` killed by `J` are spanned by the wedges
  `p ∧ q` of two classes of `⋀² ℚ⁸` killed by `J`.**
- `ker_lieMap_sl2_four_eq_span`: **the same for the classes killed by `e` and `f`** (`E⁴` without CM).
With row 8(b)'s dimensions (16 and 36; 10 and 20) these are step 4's four theorems.

**Worked example: the sign.** `S = {1, 2}`, `T = {0, 3}`. Pairs `(s, t)` with `t < s`: `(1, 0)` and `(2, 0)`.
Two inversions, sign `+`: `e_{{1,2}} · e_{{0,3}} = e_{{0,1,2,3}}`. By hand: `b₁ ∧ b₂ ∧ b₀ ∧ b₃`; moving `b₀` to
the front passes two vectors, `(−1)² = +`. In the model: masks `6 = 0110₂` and `9 = 1001₂`, `6 & 9 = 0`,
`6 | 9 = 15`; for bit 1 of `S`, the bits of 9 below position 1: one (bit 0); for bit 2: one; total 2.
A sign `−`: `S = {1}`, `T = {0}`: one inversion, `b₁ ∧ b₀ = −b₀ ∧ b₁`.
A divisor product on `E_i²`: `(x₀ ∧ y₀) ∧ (x₁ ∧ y₁) = e_{{0,1}} · e_{{2,3}}`, no inversions, `= e_{{0,1,2,3}}`,
the class of a point.

**The picture.** Two rows of occupied boxes, laid one after the other, have to be merged into one sorted row.
Each time a vector of the second row must pass a vector of the first, the sign flips; the number of passes is
the number of pairs out of order. If a box is occupied in both rows, the product is zero (two copies of the
same vector). On masks: no common bit, the union of the bits, and a count of bits below.
For the theorems: a class killed by `J` in degree 2 is a divisor class of `E_i⁴` (S51's reading); the Leibniz
rule says the product of two such classes is again killed by `J`; and the model's certificate says there is
nothing else in degree 4.

**Analogy** (analogy only). Merging two sorted hands of cards and counting how many times a card from the second
hand has to be slid past a card from the first.

**What is not proved.** That "killed by `J`" means "of type `(p, p)`" in TauCeti's `typeSubmodule`, and the same
bridge for step 6's ten generators (row 8(d)). The explicit list of the sixteen classes of degree 2
(`x_j ∧ y_j`, `x_j ∧ y_k + x_k ∧ y_j`, `x_j ∧ x_k + y_j ∧ y_k`) as elements of `⋀² ℚ⁸` is not written: the
theorems speak of "the classes of degree 2 killed by `J`", whose dimension is 16 by row 8(b). That a class
killed by `J` in degree 2 is the class of a divisor is Lefschetz's theorem on `(1, 1)`-classes, not a Lean
statement here.

**Due diligence.** No named input. The two spanning theorems contain `complexJ`, `raiseE`, `lowerF`
(`monomialEnd`, `Basis.constr` on the standard basis), Mathlib's exterior powers, TauCeti's `lieMap` and `wedge`,
and nothing else. The inclusion "products are killed" is TauCeti's Leibniz rule, with no certificate; the other
inclusion is step 4's certificate carried through `maskCoords_wedge`.

**Search record.** Mathlib: `ExteriorAlgebra/Basis.lean` (`basis_mul_of_disjoint`, with the sign as
`(permOfDisjoint …).sign`; `basis_mul_of_not_disjoint`). TauCeti: `ExteriorAlgebra/Contraction.lean`
(`ι_mul_basis`, `basisEraseSign_eq_neg_one_pow_card_filter_lt`: the case where `S` is one element, from which
`basis_mul_basis` is built by induction on the least element), `ExteriorPower/WedgePairing.lean` (`wedge`,
`coe_wedge`), `Algebra/Lie/ExteriorPower.lean` (`lieMap_wedge`). No statement of the product of two basis
vectors with the sign as a count of inversions was found.

**Ladder line.**
- **Rung.** The cycle ladder at `E⁴`: step 4 is complete in the library's terms.
- **Twin.** S43's base case, the author's "four curves give everything" on `E_i × E_i`: the same statement one
  degree down and two factors fewer.
- **The eta quotient.** None.
- **Landscape.** The Hodge ring of a power of an elliptic curve is generated in degree 2 (Murasaki; Tankeev),
  `[source, S]` in S51: here it is a Lean statement for `n = 4`, degree 4, about kernels.

**Ledger rows** (S52, queue row 8(c)).

| From | Implication | Status | Where |
|---|---|---|---|
| `ker_lieMap_complexJ_four_eq_span` | step 4's sweep row "all products of two divisor classes are killed by `M`" (16² and 10² checks in the model) | **closed with no computation**: it is `wedge_mem_ker_lieMap`, the Leibniz rule | row 10 |
| `basis_mul_basis` | the three pairings `ω₀₁ω₂₃`, `ω₀₂ω₁₃`, `ω₀₃ω₁₂` and the Bianchi relation (Leads) can be computed in the exterior algebra directly | open: sweep (row 10) | row 10 |
| `maskCoords_wedge` | S51 stage 10's `n = 2, 3` theorems restate in the same way (`bitFacts_four`, `bitFacts_six`, `belowFact_*`) | not restated: sweep (row 10) | row 10 |
| `eq_span_wedge_of_model` at step 6 | `spInv 4 70` is spanned by products of the three invariants of degree 2 | open: row 8(d), after the ten generators are tied to `lieMap` | CS-Bridge |
| "generated in degree 2" for degree 6 and 8 on `E⁴` | by Poincaré duality `[hand]`, or two more certificates | not attempted: not part of step 4 | — |

## Queue row 8(d), first part: "killed by `J`" is "rational of type `(p, p)`" in TauCeti's sense (27 Nov 2026)

`tau-track/TauTrack/ExteriorBridge/TypePP.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24777 jobs).
No named input, no script. Outline: `docs/PROOF-OUTLINES.md`, "S52 queue row 8(d)(i)".

**Where we came from, where we are going.** Rows 8(a)–(c) moved step 4 from the bitmask model to the library's
exterior powers: the classes of `E_i⁴` are "the classes of `⋀ᵏ ℚ⁸` killed by the derivation of `J`". The author's
request has a second half, TauCeti's definitions for Hodge structures (27 Nov 2026). TauCeti's definition of
the type of a class is `exteriorPower.typeSubmodule`, over `ℝ` and `ℂ`. This entry proves that a rational class
is killed by `J` exactly when its complexification has type `(p, p)` there, and restates step 4 for `E_i⁴` as a
statement about rational classes of type `(1, 1)` and `(2, 2)`. This is as far as TauCeti's definitions go (no
Hodge structure on an exterior power was found: search record below). What is left of row 8 is step 6's ten generators (8(d), second
part).

**Objects and morphisms.**
- `M`, a rational vector space (here `ℚ^{2n} = H¹(Eⁿ, ℚ)`), and `J : M → M`.
- **Extension of scalars** (base change): `ℝ ⊗[ℚ] M`, a real vector space, with `J ⊗ ℝ`; and
  `ℂ ⊗[ℝ] ⋀[ℝ]^k (ℝ ⊗[ℚ] M)`, the complexified real exterior power.
- TauCeti's comparison `equivBaseChange : ⋀[A]^n (A ⊗[R] M) ≃ A ⊗[R] ⋀[R]^n M`: "the exterior power of the
  extension is the extension of the exterior power".
- `complexClass k x = 1 ⊗ x_ℝ`: the image of a rational `k`-vector `x`.
- **Type `(p, q)`** (TauCeti's `typeSubmodule k J p q`, `p + q = k`): the complexified `k`-vectors on which the
  derivation of `J` acts as multiplication by `(p − q)i`. A wedge of `p` vectors with `Jv = iv` and `q` vectors
  with `Jv = −iv` is of this type.
- `rationalHodge J p`: the rational classes `x` of degree `2p` with `complexClass x` of type `(p, p)`.

**Result** `[Lean]`.
- `equivBaseChange_symm_lieMap`: **`lieMap` commutes with extension of scalars**, for any commutative rings
  `R → A`.
- `complexClass_mem_typeSubmodule_iff`: **`complexClass (2p) x ∈ typeSubmodule (2p) (J ⊗ ℝ) p p` ⟺
  `lieMap (2p) J x = 0`.**
- `rationalHodge_eq_ker`: `rationalHodge J p = ker (lieMap (2p) J)`.
- `complexJ_mul_self`: `J² = −1` for the operator of `E_iⁿ` (it is a complex structure, for every `n`).
- `finrank_rationalHodge_Ei_four_one`, `finrank_rationalHodge_Ei_four_two`: **on `E_i⁴`, the rational classes of
  type `(1, 1)` have dimension 16 and those of type `(2, 2)` dimension 36.**
- `rationalHodge_Ei_four_two_eq_span`: **those of type `(2, 2)` are spanned by the products of two rational
  classes of type `(1, 1)`.**

**Worked example.** `E_i`, one curve: `M = ℚ²`, `Jx = y`, `Jy = −x`. Over `ℂ`: `ω = x − iy` has
`Jω = y + ix = i(x − iy) = iω`, type `(1, 0)`; `ω̄ = x + iy` has `Jω̄ = −iω̄`, type `(0, 1)`. In degree 2:
`ω ∧ ω̄ = (x − iy) ∧ (x + iy) = 2i·x ∧ y`. The derivation gives `Jω ∧ ω̄ + ω ∧ Jω̄ = (i − i)ω ∧ ω̄ = 0`:
type `(1, 1)`, eigenvalue `(1 − 1)i = 0`. And directly on the rational class:
`J(x ∧ y) = y ∧ y + x ∧ (−x) = 0`. So `x ∧ y`, the class of a point of `E_i`, is rational of type `(1, 1)`.
On `E_i²`, `x₀ ∧ x₁` is rational and not of type `(1, 1)`: `J(x₀ ∧ x₁) = y₀ ∧ x₁ + x₀ ∧ y₁ ≠ 0`; but
`x₀ ∧ x₁ + y₀ ∧ y₁` is, since `J(y₀ ∧ y₁) = −x₀ ∧ y₁ − y₀ ∧ x₁`. That class is the graph of multiplication by
`i`, one of the four curves of S43.

**The picture.** `J` turns each plane `(x_j, y_j)` by a quarter turn. Its derivation on `k`-vectors is the
velocity of that rotation: how a `k`-vector starts to move when every plane begins to turn at once. Over `ℂ`
the motion splits into pure rotations, and a vector of type `(p, q)` rotates at speed `p − q`. Type `(p, p)` is
speed zero: the vectors that do not move. A rational vector is real, so it can only be still or not; "of type
`(p, p)`" and "killed by the derivation" are the same condition, and the theorem says the passage
`ℚ → ℝ → ℂ` loses nothing.

**Analogy** (analogy only). A rigid body spinning about an axis: the points that stay still are those on the
axis, and one finds them by asking where the velocity field vanishes.

**What is not proved.** That the rational classes of type `(p, p)` on `ℚ^{2n}` with this `J` are the Hodge
classes of the variety `E_iⁿ`: that needs `H^k(E_iⁿ, ℚ) = ⋀ᵏ H¹` with its Hodge structure, which was not found in TauCeti
as a `HodgeStructureOn` (it has `torusExteriorPowerEquiv` for homology of a torus, and Hodge structures of
weight one; search record below). The case without CM: `hodgeNoCM` is the space of `sl₂`-invariants (row 8(b)); that these are the
classes of type `(p, p)` for the complex structure of a curve without CM is the statement that its Hodge group
is `SL₂`, `[source, S]` in S51, not in Lean. Types `(p, q)` with `p ≠ q` for complex classes.

**Due diligence.** No named input. `complexJ_mul_self` is there so that `typeSubmodule` is applied to a
complex structure and not to an arbitrary endomorphism. The three theorems on `E_i⁴` mention TauCeti's
`typeSubmodule` (through `rationalHodge`, whose membership is that by definition: `mem_rationalHodge` is `Iff.rfl`),
TauCeti's `wedge`, and Mathlib's exterior powers.

**Search record.** TauCeti: `ExteriorPower/AlmostComplexType.lean` (`typeSubmodule`, `mem_typeSubmodule`),
`ExteriorPower/BaseChange.lean` (`equivBaseChange`, `equivBaseChange_symm_tmul_ιMulti`, `equivBaseChange_map`
for `exteriorPower.map`; nothing for `lieMap`), `Geometry/Hodge/` (no exterior powers). Mathlib:
`Module.FaithfullyFlat.one_tmul_eq_zero_iff` (`1 ⊗ m = 0 ⟺ m = 0`), `exteriorPower.ιMulti_span`.

**Ladder line.**
- **Rung.** The cycle ladder at `E_i⁴`, in TauCeti's vocabulary of types.
- **Twin.** S48 13(b): "fixed by the circle = type `(k, k)`" on TauCeti's Hodge structures of weight one; this is
  the same sentence one level up, on exterior powers, in infinitesimal form.
- **The eta quotient.** None.
- **Landscape.** The Hodge conjecture for `E_i⁴` in codimension 2 is classical (products of divisors); the Lean
  statement here is the linear-algebra half: the classes of type `(2, 2)` are products of classes of type
  `(1, 1)`. That classes of type `(1, 1)` are divisors is Lefschetz's theorem, not in Lean.

**Ledger rows** (S52, queue row 8(d), first part).

| From | Implication | Status | Where |
|---|---|---|---|
| `equivBaseChange_symm_lieMap` | a general lemma not found in TauCeti's `ExteriorPower/BaseChange.lean` (it has the `exteriorPower.map` version) | done; a candidate to offer upstream, to be decided by the author | — |
| `rationalHodge_eq_ker` | S47's `hodgeSubalgebra` and S48 13(b) can be compared with `typeSubmodule` the same way | not done: those files work over `ℝ` with their own coordinates; recorded for a later batch | — |
| The limit of TauCeti's definitions | a `HodgeStructureOn` for `⋀ᵏ` of a weight-one structure, with `typeSubmodule` as its pieces | open: it is S51's sheet CS5 item (1) in its remaining form; not attempted in S52 | S51 CS5 |
| Without CM | `hodgeNoCM` as "type `(p, p)` for a generic `J_τ`" | open: needs the Hodge group; stated as a limit in the package | — |
| Step 6 | `spInv` as the common kernel of ten `lieMap`s, and its spanning theorem | open, next: row 8(d), second part | CS-Bridge |

## Queue row 8(d), second part: the Lefschetz step at the seed, in the library's terms (27 Nov 2026)

`tau-track/TauTrack/WeilSeed/LefschetzExteriorPower.lean` (and `pairVec`, `maskCoords_pairVec` in `ExteriorBridge/MaskBridge.lean`):
`[Lean]`, standard axioms, no `sorry`; `lake build` passes (24779 jobs). No named input, no script. Outline:
`docs/PROOF-OUTLINES.md`, "S52 queue row 8(d)(ii)".

**Where we came from, where we are going.** Step 6 proved the Lefschetz step of S51 stage 13 for fourfolds in
the bitmask model: the classes killed by ten generators of `sp₄` are spanned by `A`, `B`, `π` in degree 2 and by
their six products in degree 4. Rows 8(a)–(c) built the bridge from the model to Mathlib's exterior powers and
TauCeti's `lieMap` and `wedge`. This entry carries step 6 across. With it every theorem of steps 4 and 6 is a
statement about the library's objects, and queue row 8 is complete. The sheet CS-Bridge is closed. Next: the
sweep of small rows (row 10), then the package.

**Objects and morphisms.**
- `M = ℚ⁴` with its alternating form `J` (basis `p₁, p₂, q₁, q₂`), and `V = M* ⊕ M = ℚ⁸`: coordinates
  `0, …, 3` for `M*`, `4, …, 7` for `M`. At the seed of S51 stage 13, `V = H₁(X × X̂)` for an abelian surface `X`.
- `sp₄ = {X : XᵀJ + JX = 0}`, the Lie algebra of the symplectic group of `M`; an element acts on `V` by
  `(−Xᵀ, X)`: by `X` on `M` and by minus its transpose on `M*`.
- `spGen t`, `t = 0, …, 9`: ten elements of `sp₄` in this action, as endomorphisms of `ℚ⁸`.
- `spInvariants k`: the classes of `⋀ᵏ ℚ⁸` killed by `lieMap k (spGen t)` for all ten `t`.
- `e_a ∧ e_b` (`pairVec a b`): the basis vector of `⋀² ℚ⁸` for `a < b`.
- `A = e₀∧e₂ + e₁∧e₃` (the form of `M`, in `⋀² M*`), `B = e₄∧e₆ + e₅∧e₇` (its dual, in `⋀² M`),
  `π = e₀∧e₄ + e₁∧e₅ + e₂∧e₆ + e₃∧e₇` (the pairing of `M*` with `M`).

**Result** `[Lean]`.
- `spGen_eq_toLin'`: `spGen t` is the linear map of the `8 × 8` matrix `(−Xᵀ, X)` of the `t`-th generator.
- `maskCoords_mem_spInv_iff`: the model's `spInv k N` is `spInvariants k`, read in coordinates.
- `finrank_spInvariants_two`, `finrank_spInvariants_four`: dimensions 3 and 6.
- `maskCoords_pairVec`: the coordinates of `e_a ∧ e_b` are the model's `basisVec2`.
- `spInvariants_two_eq_span`: **the invariants of degree 2 are spanned by `A`, `B`, `π`.**
- `spInvariants_four_eq_span`: **the invariants of degree 4 are spanned by the products `p ∧ q` of two
  invariants of degree 2.**

**Worked example: why `π` is invariant.** Take the generator `X = E₁₂` on `M` (it sends `p₂` to `p₁`), together
with what the symplectic condition forces on `q`. On the pair of coordinates it touches, `X` moves
`e₅ ↦ e₄` in `M` and `−Xᵀ` moves `e₀ ↦ −e₁` in `M*`. The derivation on `π`:
- `e₁ ∧ e₅ ↦ e₁ ∧ e₄` (from `e₅ ↦ e₄`),
- `e₀ ∧ e₄ ↦ −e₁ ∧ e₄` (from `e₀ ↦ −e₁`),
and the two cancel. The same cancellation, term by term, is the statement that the pairing
`M* × M → ℚ` does not change when `M` is moved by `g` and `M*` by `g⁻ᵀ`.
The count in degree 4: three invariants give `3·4/2 = 6` products `A², AB, Aπ, B², Bπ, π²`, and they are
independent: the dimension is 6.

**The picture.** `V` is two copies of the same four-dimensional space, one written with lower indices and one
with upper. The symplectic group moves the two copies in opposite senses, so that three things stay fixed: the
area form on the lower copy (`A`), the area form on the upper copy (`B`), and the pairing between the copies
(`π`). The theorem says that in degrees 2 and 4 nothing else stays fixed, beyond what can be built from these
three by multiplication. On `X × X̂` the three are the classes of the polarisation of `X̂`, the polarisation of
`X`, and the Poincaré bundle (`[hand]`, S48): three divisors. So "the Weil classes of the seed are invariants"
(S51) becomes "they are polynomials in three divisor classes".

**Analogy** (analogy only; the unpublished notes on physical parallels A23). Index contraction: with a metric-like form and its inverse
available, the only scalars one can write are complete contractions. `A`, `B` and `π` are the three ways of
contracting two indices.

**What is not proved.** That the ten generators span `sp₄` (each lies in it: `spE_mem`; `sp₄` has dimension 10,
so it is a statement of independence, not written). That invariants of the Lie algebra are the invariants of
the group `Sp(M)` (true for a connected group, `[memory]`; not in Lean). Degrees 6 and 8, and every `k > 2`
(sheet CS-Lef). The identification of `A`, `B`, `π` with classes of divisors on `X × X̂`, and of the Weil classes
with S48's `weilClassRe` (S48 has two definitions named `weilRe` in files that cannot be imported together;
CS-Bridge item 4, left for the tidy-up).

**Due diligence.** No named input. `spInvariants_two_eq_span` and `spInvariants_four_eq_span` contain `spGen`
(tied to explicit matrices by `spGen_eq_toLin'` and to `sp₄` by `spE_mem`), `pairVec` (a vector of Mathlib's
basis), TauCeti's `lieMap` and `wedge`.

**Search record.** As rows 8(a)–(c). Mathlib: `Matrix.toLin'`, `Matrix.mulVec_single_one`. TauCeti: nothing found on
symplectic invariants (its first fundamental theorem is for the orthogonal group,
`RepresentationTheory/ClassicalGroups/BrauerGenerators/Orthogonal/`).

**Ladder line.**
- **Rung.** The cycle ladder at the seed `X × X̂`, `k = 2`: stage 13's Lefschetz step in the library's terms.
- **Twin.** Step 4 (`E⁴`): the same two-line shape, "dimension" and "spanned by products of degree 2".
- **The eta quotient.** None.
- **Landscape.** Milne's theorem on Lefschetz classes; the first fundamental theorem for `Sp`; S53's `sp(2n)`
  acting on the Fock space.

**Ledger rows** (S52, queue row 8(d), second part).

| From | Implication | Status | Where |
|---|---|---|---|
| Rows 8(a)–(d) | every theorem of steps 4 and 6 is restated about Mathlib's exterior powers and TauCeti's `lieMap`, `wedge`, `typeSubmodule` | done; CS-Bridge closed | CS-Bridge |
| `spGen_eq_toLin'`, `spE_mem` | the ten generators span `sp₄`, so `spInvariants` is the space of invariants of the Lie algebra | **closed** (queue row 10(a)): `eq_zero_of_sum_smul_spE_eq_zero`; `dim sp₄ = 10` is `[hand]` | row 10(a) |
| `spInvariants_two_eq_span` | `weilRe_model_mem`, `weilIm_model_mem` (step 6) as statements about elements of `⋀⁴ ℚ⁸` | not restated: they are polynomials in `A`, `B`, `π`, hence invariant by `wedge_mem_ker_lieMap`; the tie to S48's Weil classes is the open part | CS-Bridge item 4 |
| Lie algebra versus group | invariants of `Sp(M)` | not in Lean; stated as a limit in the package | CS-Lef |

## Queue row 10, first part: four small rows closed (27 Nov 2026)

`tau-track/TauTrack/LevelThirtySeven/ThetaRelation.lean`, `ExteriorBridge/Bianchi.lean`, `ExteriorBridge/SmallPowers.lean`, and `eq_zero_of_sum_smul_spE_eq_zero` in
`WeilSeed/LefschetzExteriorPower.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24785 jobs). No named
input. One calibration script of a second (in line, not kept): the signs of the relation among the three
pairings. Outline: `docs/PROOF-OUTLINES.md`, "S52 queue row 10(a)".

**Where we came from, where we are going.** The author asked (27 Nov 2026) that rows marked "open, small"
be proved and not left, so that no later step is blocked by a lemma that was left unfilled. Eight such rows were collected in queue row 10. One was closed for free by the bridge (row 8(c)).
This entry closes four more. Each uses a tool built earlier in S52, and two of them turn a finite check into a
statement for all cases. Three rows remain for the second part of the sweep, then the package.

**Objects and morphisms.** As in the steps they complete: the four lattices `A, B, C, D` of level 37 and their
theta series `θ_L = Σ_m r_L(2m)qᵐ` (step 3); the classes `ω_{jk} = x_j ∧ y_k + x_k ∧ y_j` on `E⁴` (step 4); the
ten generators of `sp₄` (step 6); the kernels of `J`, and of `e` and `f`, on `⋀ᵏ ℚ^{2n}` (row 8).

**Result** `[Lean]`.
1. **`θ_A + θ_B = θ_C + θ_D`** (`thetaForm_add_eq`), and **`r_A(2m) + r_B(2m) = r_C(2m) + r_D(2m)` for every
   `m`** (`representationNumber_add_eq`). Step 3(b) had this for `m ≤ 12` by counting; the cusp form
   `thetaRel37 = (θ_A − θ_C)/2 + (θ_B − θ_D)/2` has its first seven coefficients zero, and the Sturm bound at
   level 37 is 6 (`thetaRel37_eq_zero`).
2. **`ω₀₁ ∧ ω₂₃ + ω₀₂ ∧ ω₁₃ + ω₀₃ ∧ ω₁₂ = 0`** in `⋀⁴ ℚ⁸` (`bianchi`; `bianchi_algebra` in the exterior algebra).
3. **`E²`, `E³`, `E_i²`, `E_i³` through the bridge** (`ExteriorBridge/SmallPowers.lean`): dimensions 3, 1 and 6, 6 without CM;
   rational classes of type `(1, 1)` and `(2, 2)`: 4, 1 on `E_i²` and 9, 9 on `E_i³`; in each case degree 4 is
   spanned by products of degree 2 (`rationalHodge_Ei_two_two_eq_span`, `rationalHodge_Ei_three_two_eq_span`,
   `ker_lieMap_sl2_two_eq_span`, `ker_lieMap_sl2_three_eq_span`).
4. **The ten generators of `sp₄` are linearly independent** (`eq_zero_of_sum_smul_spE_eq_zero`): each has entry 1 at a
   position where the other nine have 0 (`spE_spPos`).

**Worked example 1: a finite count becomes an infinite statement.** The shells: `r_A(2) = 2`, `r_B(2) = 0`,
`r_C(2) = 2`, `r_D(2) = 0`: `2 + 0 = 2 + 0`. At norm 4: `2 + 2 = 0 + 4`. At norm 24: `16 + 20 = 12 + 24`
(`shellsA`, …, `shellsD` in `LevelThirtySeven/Shells.lean`). Step 3(b) checked 13 such equalities. A modular form of weight 2 on `Γ₀(37)` has at most `2·38/12 = 6` zeros at the cusp `∞` unless it
is zero; a form whose expansion begins at `q⁷` has 7. So the thirteen equalities force all of them: for every
norm, the lattices `A` and `B` together represent it as often as `C` and `D` together.

**Worked example 2: the relation by hand.** One of the six monomials of degree 4: `x₀ ∧ y₁ ∧ x₂ ∧ y₃`
(positions `0, 3, 4, 7`). It occurs in `ω₀₁ω₂₃` as `(x₀y₁)(x₂y₃)`, sign `+`; in `ω₀₃ω₁₂` as
`(x₀y₃)(x₂y₁)`, which is `e_{{0,7}}·e_{{4,3}}` after sorting, and bringing it to order costs a sign `−`; and
not in `ω₀₂ω₁₃`. `+1 − 1 = 0`. Each of the six monomials occurs in exactly two of the three products, with
opposite signs.

**The picture.** Four points can be paired off in three ways: `(01)(23)`, `(02)(13)`, `(03)(12)`. Each pairing
gives a class on `E⁴`, the product of two reduced diagonals. The three classes add up to zero. For a tensor
with the symmetries of a curvature tensor the same three pairings of four indices satisfy
`R_{0123} + R_{0231} + R_{0312} = 0`, the first Bianchi identity; the connection was made
through the count `20 = 4²(4² − 1)/12` (A23). So of the three pairings two are independent, and the space of
`sl₂`-invariants of degree 4 has dimension `20` and not `21`.

**Analogy** (analogy only; A23). Three ways to play a doubles tournament round with four players; the "sum
over the three rounds" of an antisymmetric quantity vanishes.

**What is not proved.** That the first two pairings are independent (it is visible from the monomials; not
written). That `sp₄` has dimension 10, so that the ten generators are a basis (`[hand]`: `X = [[a, b], [c, −aᵀ]]`
with `b`, `c` symmetric, `4 + 3 + 3`). Anything connecting the relation to an actual curvature tensor: that is
S53's question.

**Due diligence.** No named input. `representationNumber_add_eq` rests on `shells_add_eq` (kernel counts over
boxes, step 3(b)) and TauCeti's Sturm bound. `bianchi` is stated with TauCeti's `wedge`; its twelve products are
each checked by `decide` (disjointness, union, number of inversions).

**Search record.** TauCeti: `ModularForm.sturm_bound_finiteIndex_SL2Z` (used through step 3(d)'s
`cuspForm37_eq_zero_of_coeff`), `AlgebraicCurvature/ExteriorSquare.lean` (algebraic curvature tensors with
`finrank = n²(n² − 1)/12`: the same count, on the symmetric square of `⋀²`; no map from our invariants to it is
written).

**Ladder line.**
- **Rung.** Point ladder at 37 (the theta identity) and cycle ladder at `E²`, `E³`, `E⁴`.
- **Twin.** `finrank_rationalHodge_Ei_two_one = 4` is the author's base case "four curves give everything" (S43),
  now in TauCeti's vocabulary of types.
- **The eta quotient.** None.
- **Landscape.** The genus of a quaternion order: `θ_A + θ_B = θ_C + θ_D` says the two pairs have the same
  Eisenstein part, so the differences are cusp forms; the Fricke lead (Leads) is about how the classes pair up.

**Ledger rows** (S52, queue row 10, first part).

| From | Implication | Status | Where |
|---|---|---|---|
| `representationNumber_add_eq` | step 3(b)'s row "`θ_A + θ_B = θ_C + θ_D` as modular forms" | closed | — |
| `bianchi` | the lead "the three pairings and the Bianchi identity" | closed as a statement; independence of two of the three not written | Leads |
| `bianchi` | a linear map from the `sl₂`-invariants of degree 4 to TauCeti's algebraic curvature tensors | open: S53 stage 5 (not started; to be scheduled by the author) | the plan of S53 (not published) |
| `ExteriorBridge/SmallPowers.lean` | S51 stage 10(b)'s ledger row "the theorems are about the model" | closed for `n = 2, 3, 4` | S51-PROGRESS |
| `eq_zero_of_sum_smul_spE_eq_zero` | `spInvariants` is the space of invariants of all of `sp₄` | closed up to `dim sp₄ = 10` (`[hand]`) and linearity of `lieMap` in the operator (TauCeti) | — |
| Remaining sweep rows | the constant of `siegelFunction_prod_grid`; `F(diag) = c·Δ(τ)Δ(τ′)` at weight 12; a `d = 1` certificate on `E⁴` | open: second part of row 10 | row 10 |

## Queue rows 10(b) and 9: the last small rows, and the eta products as Hecke eigenforms (27 Nov 2026)

`tau-track/TauTrack/EtaQuotients/SiegelDistribution.lean` (two theorems added), `SiegelDiagonal/WeightTwelve.lean`, and
`EtaQuotients/PairForm.lean`, `EtaQuotients/PairEigenform.lean` (written in parallel): `[Lean]`, standard axioms, no `sorry`; `lake build` passes
(24787 jobs). No named input. One calibration script of a few seconds (in line, not kept): the lattice of
products of divisor classes on `E⁴`. Outline: `docs/PROOF-OUTLINES.md`, "S52 queue rows 10(b), 9".

**Where we came from, where we are going.** These are the remaining rows of the sweep the author asked for
(27 Nov 2026), and row 9, which was taken up in parallel after his question why statements within reach were
being left unproved. With them every row of the queue is done or has a stated status with its reason, and what
is left is the package (step 8).

**Objects and morphisms.**
- The Siegel function `g_r(τ)` for `r ∈ ℝ²` (TauCeti), and the `N²` points `s = ((r₀ + a)/N, (r₁ + b)/N)` over
  `r` (step 7(c)).
- A Siegel cusp form `F` of degree 2 and weight 12, the diagonal points `diag(τ, τ′)`, and `Δ`, the cusp form of
  weight 12 and level one (step 7(e)).
- `η(z)ᵃη(pz)ᵃ` for the six pairs `(p, a)` with `a(p + 1) = 24`, its series `q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ` with
  coefficients `c(n)` (step 7(d)), the space of cusp forms of weight `a` on `Γ₁(p)`, and the Hecke operators
  `T_n` on it.

**Result** `[Lean]`.
1. `siegelFunction_prod_grid_const`, `siegelFunction_prod_grid'`: **the distribution relation with its
   constant: `∏_{N·s ≡ r} g_s(τ) = (−1)^{N+1}·e^{πi(N−1)(r₀ − r₁ − (N+1)/2)/2}·g_r(τ)`.**
2. `apply_diag_mul_discriminant` (`SiegelDiagonal/WeightTwelve.lean`): **for a Siegel cusp form `F` of degree 2 and weight
   12, `F(diag(τ, τ′))·Δ(τ₀) = F(diag(τ₀, τ′))·Δ(τ)`**: on the diagonal, `F` is `Δ(τ)` times a function of `τ′`.
3. Row 9, written in parallel (`EtaQuotients/PairForm.lean`, `EtaQuotients/PairEigenform.lean`), checked here by the full build and the
   axiom list:
   - `etaPairCuspForm p a h`: `η(z)ᵃη(pz)ᵃ` is a cusp form of weight `a` on `Γ₁(p)`;
     `qExpansion_etaPairCuspForm_coeff`: its `q`-expansion is the series of step 7(d);
     `ramanujanTau_modEq_etaPairCuspForm`: `τ(n)` is congruent modulo `p` to the `n`-th coefficient of a cusp
     form of weight `a` and level `p`.
   - `cuspForm_eq_smul_etaPairCuspForm`, `finrank_cuspForm_etaPair`: **the cusp forms of weight `a` on `Γ₁(p)`
     form a line.**
   - `heckeT_prime_etaPairCuspForm`: **`T_ℓ f = c(ℓ)·f` for every prime `ℓ`.**
   - `etaPairSeries_coeff_level_mul`, `etaPairSeries_coeff_prime_mul`: **`c(pm) = c(p)c(m)`, and
     `c(ℓm) + χ(ℓ)ℓ^{a−1}c(m/ℓ) = c(ℓ)c(m)` for a prime `ℓ ≠ p`.**

**Worked example: the constant at `N = 2`.** `(−1)³·e^{πi·(1/2)(r₀ − r₁ − 3/2)}`. At `r = (0, 0)`:
`−e^{−3πi/4}`, an eighth root of unity. For odd `N` the factor `(−1)^{N+1}` is `1` and the exponent is
`πi(N − 1)/2` times `r₀ − r₁ − (N + 1)/2`, with `(N − 1)/2` an integer: the constant is a root of unity whose
order is fixed by the denominators of `r₀ − r₁`.

**Worked example: the eta product at 11.** `(p, a) = (11, 2)`: `f = η(z)²η(11z)² = q − 2q² − q³ + 2q⁴ + q⁵ + …`,
the form of 11a1. The space of cusp forms of weight 2 on `Γ₁(11)` is a line (genus 1), so every `T_ℓ` multiplies
`f` by a number, read off the coefficient of `q`: `c(2) = −2`, `c(3) = −1`. The relation at `ℓ = 2`, `m = 2`:
`c(4) + 2·c(1) = c(2)²`, that is `2 + 2 = 4`.

**The picture.** For the eta product: `f` has no zero in the upper half-plane, and at each of the two cusps it
vanishes exactly one step. Any other cusp form `g` vanishes at least one step at each cusp. So `g/f` has no pole
anywhere: a function on a compact curve with no pole is constant. The equation `a(p + 1) = 24` is what gives
`f` exactly as many zeros as a form of that weight may have, all of them spent on the cusps.
For the diagonal: fix `τ′`; the restriction of `F` in `τ` is a cusp form of weight 12 and level one, and that
space is the line of `Δ`.

**Analogy** (analogy only). A polynomial of degree 2 that vanishes at two given points is determined up to a
constant; here "degree" is the weight and the two points are the cusps.

**What is not proved, with reasons.**
- `F(diag(τ, τ′)) = c·Δ(τ)Δ(τ′)`: **proved in the next step** (`apply_diag_swap`, `exists_apply_diag_eq` in
  `SiegelDiagonal/WeightTwelve.lean`). The invariance of `F` under the unimodular matrix that exchanges the two coordinates was
  already in our Siegel files as a statement about values (`SiegelModularForm.map_gU`, `smul_gU_val`); the entry
  as first written had looked only at the coefficient form (`coeff_conj`).
- A certificate with scale `d = 1` in degree 4 on `E⁴`. Calibration `[script]`: the lattice spanned by **all**
  products of two divisor classes is saturated in `ℤ⁷⁰` (elementary divisors all 1; rank 20 without CM from 55
  products, rank 36 with CM from 136). So integrally the products span. Step 4's certificates select 20 and 36
  products and have `d = 2`: those selections span a sublattice of index a power of 2. A Lean statement over
  `ℤ` needs either a selection that is a `ℤ`-basis or a squeeze lemma for a rectangular `B`; neither was built.
- The six eta products as `Newform`s, and their Dirichlet series as Euler products: the Hecke relations are
  proved for coefficients; the packaging into TauCeti's `Newform` is not done.

**Due diligence.** No named input. The theorems of row 9 were written separately; they were read
(statements and module docstrings), built in the full build, and checked for the standard axioms here. Their
docstring notes that the multiplicativity of these six products is in Dummit–Kisilevsky–McKay (1985), and that
the Lean proofs are from the library, not from that paper.

**Search record.** As steps 7(c), 7(d), 7(e). Mathlib: `CuspForm.exists_smul_discriminant_of_weight_eq_twelve`,
`ModularForm.eq_const_of_weight_zero`. TauCeti: `etaQuotientCuspForm`, `orderAtInfty_etaQuotient_slash`,
`heckeTCuspNat`, `qExpansion_coeff_heckeTCuspNat_of_primeFactors_subset`.

**Ladder line.**
- **Rung.** The eta ladder of S51 stage 14: at the six primes with `p + 1 ∣ 24` the eta product is the whole
  space of cusp forms of its weight, an eigenform, with `τ ≡ c (mod p)`.
- **Twin.** The author's `τ` thread (bosons and fermions, `Δ = η²⁴`): six shadows of `Δ` at lower weight.
- **The eta quotient.** This is it.
- **Landscape.** The 30 multiplicative eta products; `M₂₄` (S51 stage 14 noted the weight-2 shapes).

**Ledger rows** (S52, queue rows 10(b) and 9).

| From | Implication | Status | Where |
|---|---|---|---|
| `siegelFunction_prod_grid'` | step 7(c)'s row "the closed form of the constant" | closed | — |
| `apply_diag_mul_discriminant`, `exists_apply_diag_eq` | step 7(e)'s row "`F(diag) = c·Δ(τ)Δ(τ′)` at weight 12" | closed: `F(diag(τ, τ′)) = c·Δ(τ)Δ(τ′)` with `c = F(diag(i, i))/Δ(i)²` | `SiegelDiagonal/WeightTwelve.lean` |
| Calibration: all products saturated | step 4's row "a `d = 1` certificate" | open, with the sheet CS-Integral: integrally true by `[script]`; a Lean statement needs a `ℤ`-basis among the products or a rectangular squeeze | CS-Integral |
| `finrank_cuspForm_etaPair` | row 9 (`η(z)ᵃη(pz)ᵃ` as a cusp form with the series of 7(d)) | done in parallel, and more: the space is a line, `f` is a Hecke eigenform, the Hecke relations hold for `c(n)` | `EtaQuotients/PairForm.lean`, `EtaQuotients/PairEigenform.lean` |
| `heckeT_prime_etaPairCuspForm` at `(11, 2)` | S48's `eta11Form` is a Hecke eigenform with the coefficients of 11a1 as eigenvalues | consequence; not restated for `eta11Form` (the two forms have the same `q`-expansion: `qExpansion_etaPairCuspForm_eleven`) | — |
| The six as `Newform`s | TauCeti's `Newform` structure at levels 2, 3, 5, 7, 11, 23 | open: not attempted | — |

### CS-Integral: the integral form of step 4 (sheet written with queue row 10(b), 27 Nov 2026)

**Target.** Over `ℤ`: the classes of `Λ⁴ ℤ⁸` killed by `J` (or by `e` and `f`) are the `ℤ`-span of the products of
two divisor classes. Step 4 proves the rational statement.

**Objects in our coordinates.** `M`, the integer matrix of the derivation(s) on `ℤ⁷⁰`; the products
`P_{ij} = D_i ∧ D_j` of the 10 (or 16) divisor classes: 55 (or 136) vectors of `ℤ⁷⁰`, of rank 20 (or 36); the
squeeze certificate `M·B = 0`, `C·B = d·1`, `d·1 − B·C = X·M`, with `B` made of 20 (or 36) selected products.

**What was tried.** The certificates of step 4 have `d = 2` in degree 4 (`dNo4`, `dCM4`) and `d = 1` in degree 2
(`dNo2`, `dCM2`). So in degree 2 the integral statement is already what Lean checks: with `d = 1`,
`1 − B·C = X·M` shows every integer vector killed by `M` is an integer combination of the columns of `B`. In
degree 4, calibration `[script]` (in line, a few seconds): the lattice spanned by **all** 55 (or 136) products has
every elementary divisor equal to 1, so it is saturated: the integral statement is true.

**What failed, and why.** No certificate with `d = 1` was produced. The squeeze needs `B` square over the kernel
(`C·B = d·1`), that is, a choice of 20 (or 36) products that is a `ℤ`-basis of the saturated lattice. A lattice
can be spanned by a set none of whose subsets is a basis (as `ℤ` is spanned by `{2, 3}`), so such a choice is not
guaranteed, and the selections of step 4 are not one (their index is a power of 2).

**What works nearby.** S51 stage 10(c) found integral index 1 on `E⁶` in codimension 3 by the same kind of
script. `basis_mul_basis` (row 8(c)) gives the products exactly in the exterior algebra over `ℤ`, so the statement
can be posed there with no model.

**What is missing.** Either a search over selections of products for one of index 1, or a squeeze lemma for a
rectangular `B` (`M·B = 0` and `1 − B·C = X·M` with `C` an integer left factor: no `C·B = 1` is needed for the
inclusion `ker M ⊆ range B` over `ℤ`). The second is the cleaner route: it is `ker_eq_range_of_cert` without its
injectivity half, and the certificate is a matrix `C` with `B·C ≡ 1` modulo the rows of `M`.

**What to read.** `TauTrack/HodgeOnPowers/CodimTwo.lean` (`ker_eq_range_of_cert`); `scripts/numerics/codim2_sparse_certs.py`
(`certificate`).

### CS-Bridge: from the bitmask model to TauCeti's exterior powers and Hodge types (sheet for queue row 8, 27 Nov 2026)

**Closed, 27 Nov 2026**, except item 4 (the two `weilRe` of S48) and the general-`d` bit lemmas: items 1–3 were done in rows 8(a)–(d) (`ExteriorBridge/FockDerivation.lean`, `ExteriorBridge/MaskBridge.lean`, `ExteriorBridge/MaskWedge.lean`, `ExteriorBridge/HodgeExteriorPower.lean`, `ExteriorBridge/TypePP.lean`, `WeilSeed/LefschetzExteriorPower.lean`).

**Target.** Each theorem of `HodgeOnPowers/CodimTwo.lean`, `HodgeOnPowers/CodimTwoFour.lean` and `WeilSeed/Lefschetz.lean` restated
about `⋀[ℚ]^k (Fin d → ℚ)`, `exteriorPower.lieMap` and, for the Hodge classes of `E_iⁿ`, TauCeti's
`exteriorPower.typeSubmodule`.

**Objects in our coordinates.** `mk d k i`: the `i`-th `k`-bit mask below `2^d`. `derMat d k N π c`: entries
`derEntry d π c T S`, a sum over the bits `s` of `S` of `c(s)·(−1)^{popc((S − 2^s) & (2^{max} − 2^{min+1}))}` when
`T = S − 2^s + 2^{π s}`. `wedge`, with `wsign` = `(−1)` to the number of inversions. `hodgeNoCM`, `hodgeCM`,
`spInv`: common kernels of `derMat`s.

**What was done.** Row 8(a): the library-side formula for the matrix of `lieMap k f` (`ExteriorBridge/FockDerivation.lean`). Row 8(b): item 1 below, for `d = 4, 6, 8` (`ExteriorBridge/MaskBridge.lean`), by five kernel-checked bit facts per `d` and a general proof for every `k` and every monomial operator; `hodgeCM` and `hodgeNoCM` identified with kernels of `lieMap`; step 4's four dimensions restated (`ExteriorBridge/HodgeExteriorPower.lean`). Row 8(c): item 2 below (`ExteriorBridge/MaskWedge.lean`: `basis_mul_basis`, `maskCoords_wedge`), and step 4's spanning theorems with no model in their statements (`ker_lieMap_complexJ_four_eq_span`, `ker_lieMap_sl2_four_eq_span`). Row 8(d), first part: item 3 below for `hodgeCM` (`ExteriorBridge/TypePP.lean`: `complexClass_mem_typeSubmodule_iff`, `rationalHodge`), with `lieMap` commuting with extension of scalars proved in general.

**What is missing, in order.**
1. **The dictionary** (row 8(b)). For `(d, k, N)`: the map `i ↦ {u : Fin d | (mk d k i).testBit u}` from
   `Fin N` to `Set.powersetCard (Fin d) k` is a bijection (injective by a check, onto by counting), giving the
   basis `maskBasis` of `⋀[ℚ]^k (Fin d → ℚ)` and the coordinates `⋀[ℚ]^k (Fin d → ℚ) ≃ₗ (Fin N → ℚ)`. Then
   `derEntry` on masks = the Finset formula of 8(a). Either three general lemmas on bits (`testBit` of
   `S − 2^s`; equality of masks; `popc` of the "between" mask), or a finite check for each `(d, k)` in use:
   `(4, 2)`, `(4, 4)`, `(6, 2)`, `(6, 4)`, `(8, 2)`, `(8, 4)`. The general lemmas are preferred: they are short
   and the check at `(8, 4)` is 4900 entries.
2. **The wedge** (row 8(c)). `wedge` in coordinates = TauCeti's `exteriorPower.wedge`: Mathlib's
   `ExteriorAlgebra.basis_mul_of_disjoint` has the sign as `permOfDisjoint`; it has to be matched with `wsign`
   (inversions). Then `lieMap_wedge` gives "a product of invariants is invariant" without a certificate.
3. **The Hodge classes** (row 8(d)). `hodgeCM n k N` = the rational points of
   `typeSubmodule k J p p` (`mem_typeSubmodule`: type `(p, q)` iff `lieMap k J` acts by `(p − q)i`), for `J` the
   complex structure of `E_iⁿ`; `hodgeNoCM` = the classes of type `(p, p)` for every `J_τ`, which is the common
   kernel of `e` and `f` because `J_τ` spans `sl₂` as `τ` varies (`[hand]`; to be proved or stated as the
   definition's justification); `spInv` = the common kernel of `lieMap` of the ten generators.
4. **Naming.** S48 has two definitions called `weilRe`; one has to be renamed before both files can be imported
   together, then `weilClassRe` is tied to the model.

**What is not in TauCeti** (checked at pin `522d48f`): a Hodge structure on an exterior power as a
`HodgeStructureOn`, and a predicate `IsHodgeClass`. `typeSubmodule` is a submodule of `ℂ ⊗ ⋀ᵏV`, defined from
an almost complex structure. So after item 3 our statements will be about `typeSubmodule`, and not about a
TauCeti Hodge structure; this limit is recorded for the package.

**What to read.** `TauCeti/LinearAlgebra/ExteriorPower/AlmostComplexType.lean`,
`ExteriorPower/Coordinates.lean` (`piEquiv`; its order of subsets is `finChooseEquiv`'s, which item 1 avoids by
building its own index map), `Geometry/Hodge/WeightOne/Basic.lean`, Mathlib's `ExteriorAlgebra/Basis.lean`
(`basis_mul_of_disjoint`).

### CS-Cubes: rank 0 for `y² + y = x³` (sheet written with queue row 6, 27 Nov 2026)

**Closed, 27 Nov 2026**: every item below was done in queue row 6b (`ParityDescent/Cubic108.lean`, `ParityDescent/ParityAtPrime.lean`,
`ParityDescent/Rank27.lean`, `ParityDescent/FermatCubes.lean`). The sheet is kept as the plan that was followed.

**Target.** `rank E(ℚ) = 0` for `E : y² + y = x³` in Lean, by the route of `ParityDescent/Rank11.lean`. With the 3-isogeny to
`x³ + y³ = 1` it would give Euler's theorem from our descent; Mathlib already has that theorem, so the gain is the
method on a `j = 0` curve, not the statement.

**Objects in our coordinates.**
- The model `W : y² = x³ + 1/4` (`curve27a3Model`), `Δ(W) = −27`, `disc f = −27/16`.
- `K = ℚ(β)`, `β³ = −2`. `X³ + 2` is Eisenstein at 2, and `(Y + 1)³ + 2 = Y³ + 3Y² + 3Y + 3` is Eisenstein at 3,
  so `𝓞_K = ℤ[β]` and `d_K = −108` `[hand]`. Norm: `N(a + bβ + cβ²) = a³ − 2b³ + 4c³ + 6abc` `[hand]`.
- Primes: `(β)` above 2, of norm 2, `2 = −β³`; `(1 − β)` above 3, of norm 3, totally ramified `[hand]`.
- Units: one real and one complex place, rank 1; `1 + β` has norm `−1`.
- Minkowski's bound: `(4/π)·(2/9)·√108 ≈ 2.94 < 3`. Only prime ideals of norm 2 need checking; the only one is
  `(β)`, principal. So the class number is 1 `[hand]`.
- The classes unramified everywhere: `𝓞^×/𝓞^{×2}`, of order 4, generated by `−1` and `1 + β`; of square norm:
  `1` and `η = −(1 + β)`.

**Interactions.** TauCeti's `selmerGroup₂_le_selmerGroupA` puts the Selmer group in `A(S, 2)` when the
coefficients are integral outside `S` and `disc f` has valuation at most 1 outside `S`. For 11a3, `S` was the
places above 2 (`disc f = −11/16`, and 11 is squarefree). Here `disc f = −27/16`, so `S` must hold the places
above 2 **and 3**. Then S51's `two_dvd_toAdd_valuationOfNeZero_of_isSquare` removes each place from `S`: a class
of square norm has even valuation at a prime `(θ)` when `N(θ)` has valuation 1 and elements outside `(θ)` have
norm prime to it. At 2 this is `θ = β`, as in `Cubic44`. At 3 it is `θ = 1 − β`.

**What was done.** The two obstructions (`cubeEta_mul_sq_ne_point`, `cubeEta_mul_sq_ne_one`), the unit `cubeEta`,
the coordinates on `A`.

**What failed.** Nothing was tried and failed. The rest was not started in this step.

**What is missing, in order.**
1. `ParityDescent/Cubic108.lean`, after `ParityDescent/Cubic44.lean`: degree 3, `−108 ≤ d_K < 0`, one real and one complex place, `N(β) = −2`,
   `(β)` the only prime above 2. New compared with `Cubic44`: Minkowski's bound is below 3, not below 2, so the
   principal-ideal argument needs "a prime ideal of norm 2 contains 2, hence is `(β)`". And: `N(1 − β) = 3`,
   `(1 − β)` the only prime above 3 (a prime containing 3 contains `(1 − β)³` times a unit:
   `(1 − β)³ = 3(1 − β + β²)` `[hand]`).
2. S51's parity lemma is stated for the prime 2 (`padicValRat 2`). It has to be restated for a prime `p`
   (the proof does not use `p = 2`), with a `placesAbove p` in place of `placesAboveTwo` and
   `odd_norm_of_notMem` in the form "norm prime to `p`".
3. The model: `variableChange` from 27a3, `IsElliptic`, irreducibility of `f` (no root of `X³ + 2` modulo 7),
   the single field factor.
4. `#A(∅, 2) = 4`, the classes of square norm are `1` and `[η]`, then `range μ = ⊥` from the two theorems of
   `ParityDescent/ParityCube.lean`, and the rank, as in `ParityDescent/Rank11.lean` lines 292 to 650.

**What works nearby.** `ParityDescent/Cubic44.lean` (175 lines), `ParityDescent/Rank11.lean` (665 lines), `Descent/ParityAtTwo.lean`; TauCeti's
`Cubic148`.

**What to read.** Cassels, *Lectures on Elliptic Curves*, the chapters on 2-descent; for the 3-isogeny between
27a1 and 27a3, Silverman, *The Arithmetic of Elliptic Curves*, X.4 (descent by isogeny); TauCeti's
`FieldTheory/GaloisGroups/Cubic.lean` and `NumberField/Global/Orders/CubeRootTwo.lean` for what it already proves
about `ℚ(∛2)`. (First written as `LocalField/WorkedExamples/NonGaloisCubic.lean`, which is about `ℚ₅(∛5)`; a stale
line left after row 6b, corrected 27 Nov 2026.)

### CS-Lef: the Lefschetz step at the seed for every `k` (sheet written after step 6, 27 Nov 2026)

**Target.** For every `k`: the invariants of `Sp(M)`, `M = ℚ^{2k}`, in `Λ^•(M* ⊕ M)` are the subalgebra generated
by `A`, `B`, `π`. With step 5 it would make the seed hypothesis a theorem for every `k`, in the model.

**Objects in our coordinates.** `V = M* ⊕ M`, `4k` coordinates; the `k(2k + 1)` generators
`[[A, B], [C, −Aᵀ]]` of `sp_{2k}` acting by `(−Xᵀ, X)`; `A`, `B`, `π` as in step 6.

**What was done.** `k = 1` is S51's `hodgeNoCM_two_two` and `_two_four` (the group is `SL₂`; dimensions
`1, 3, 1`). `k = 2`, degrees 2 and 4, is step 6 (dimensions 3 and 6), by a sparse certificate.

**What fails for general `k`, and why.** A certificate is a finite object for one `k`. The size is not the
obstacle for small `k`: at `k = 3` the space is `Λ⁶ℚ¹²` with 924 coordinates and 21 generators, within reach of
step 4's lemmas. The obstacle is the quantifier over `k`: no finite check gives it.

**What works nearby.**
- The invariant theory statement, `[memory]`: the first fundamental theorem for `Sp(M)` says the invariants of
  any tensor power of `M` are spanned by complete contractions with the form; on `Λ(M ⊗ ℚ²)` this gives
  generation in degree 2.
- Skew Howe duality, `[memory]`: `Λ(M ⊗ ℚ²)` is multiplicity-free under `Sp(M) × sp₄`, and the `Sp(M)`-invariants
  form one irreducible `sp₄`-module, generated from the vacuum by the three raising operators `A`, `B`, `π`. This
  is the cleanest route: the raising operators are multiplication by the divisor classes.
- An induction on `k` is plausible: `M = M' ⊕ H` with `H` a hyperbolic plane, and the invariants of
  `Sp(M') × SL₂ ⊂ Sp(M)` are known from the smaller cases; the extra root vectors cut them down.

**What is missing** (corrected 27 Nov 2026: the action of a Lie algebra on an exterior algebra by derivations is
in TauCeti, `ExteriorAlgebra.derivationOfEnd` and `ExteriorAlgebra.LieAction`; and the orthogonal group has a
first fundamental theorem there, the symplectic group does not). In Mathlib and TauCeti: highest-weight theory for `sp₄` beyond what Mathlib's `sl₂` triples
give, and any fundamental theorem of invariant theory.
*Correction, 27 Nov 2026 (audit, `docs/batches/S55-progress.md`).* Two parts of this were wrong. Highest-weight theory is in TauCeti
(`Algebra/Lie/HighestWeight/`: `exists_isHighestWeightVector`,
`existsUnique_isDominantIntegral_highestWeight_of_finiteDimensional_irreducible`, Verma, Weyl and Freudenthal files;
it applies to `sp` through the instance `TauCeti.hasTrivialRadical_sp`, `Algebra/Lie/Symplectic/Killing.lean`; the
existence theorem assumes an algebraically closed field). Invariant theory: both `O` and `Sp` have the two-strand
case and `GL` has Schur–Weyl duality (see the correction at the step-4 search record); the theorem for every number
of strands is absent for both. Skew Howe duality is in neither library: that part stands. In our own files: the bridge from the bitmask model to
`ExteriorAlgebra` (CS5) — **done for `k = 2`**, queue row 8 (`WeilSeed/LefschetzExteriorPower.lean`).

**What to read.** H. Weyl, *The Classical Groups*, ch. VI; R. Howe, *Remarks on classical invariant theory*
(1989), §§2–4; Goodman and Wallach, *Symmetry, Representations, and Invariants*, ch. 5; J. S. Milne, *Lefschetz
classes on abelian varieties* (1999); F. Hazama and V. K. Murty on abelian varieties whose Hodge ring is
generated by divisors.

### CS-L37: the form of level 37 in Lean (sheet written after step 3(a), 27 Nov 2026)

**Target.** A cusp form `f` of weight 2 on `Γ₀(37)` in Lean with `a₁ = 1` and `T₂ f = −2f`, built from our
lattices, so that step 2(c) gives `∫₀^{i∞} f = 0` with no named input. Beyond it: a witness for `Modularity37`.

**Objects in our coordinates.** `form37a = (θ_C − θ_D)/2` (`LevelThirtySeven/Theta.lean`), a `ModularForm (Γ₀(37)) 2` with
`a_m = (r_C(2m) − r_D(2m))/2` and `a₀ = 0`. The squares:
`Q_C = 2(a + b/2 + d/2)² + (15/2)(b + 2c/15 + 7d/15)² + (148/15)(c − d/4)² + (37/4)d²`,
`Q_D = 4(a − b/4 − c/4)² + (15/4)(b + 7c/15 + 4d/15)² + (74/15)(c − d/2)² + (37/2)d²`.

**What was tried.** The eta route of S51 stage 14 (a level `37m` whose `S₂` is spanned by eta quotients) was not
taken: the theta route stays at level 37 and every lattice is checked by a short Lean term. 3(a) is done.

**What is missing, in order.**
- **3(b) The shell counts in Lean. Done** (step 3(b), `LevelThirtySeven/Shells.lean`): the box comes from Cauchy–Schwarz against
  the columns of `G⁻¹`, not from the squares. As planned: `r_L(2m)` is `Set.ncard` of a shell of `IntegralLattice.vectorsOfNorm`. Needed:
  a bijection of the shell with the integer vectors in a box with `xᵀGx = 2m` (the box from the squares: for `C`,
  `|d| ≤ √(8m/37)`, and so on), then a count by `decide +kernel`. For `m ≤ 12` the boxes hold about a thousand
  points. TauCeti's `StoredGenusCertificate` has to certify the same kind of statement; read how it does it first.
- **3(c) Cuspidality. Done** (step 3(c), `LevelThirtySeven/Cusp.lean`: `cusp37a`). As planned: `CuspForm` asks for vanishing at every cusp. `Γ₀(37)` has two, `∞` and 0. At `∞`: `a₀ = 0`
  (done). At 0: `θ_L|S` is `θ` of the dual lattice over `√det L` (TauCeti's `thetaSeries_slash_S`,
  `ThetaSeries/Inversion.lean`), with constant term `1/37` for each of the four; the difference vanishes. Every
  other `γ ∈ SL₂(ℤ)` is `δ·S·Tʲ` with `δ ∈ Γ₀(37)` (the bottom-row argument of step 2(a), `sym_eq_of_bottom_row`).
- **3(d), 3(e). Done** (`LevelThirtySeven/HeckeTwo.lean`: `heckeT_two_cusp37a`, `cuspIntegral_cusp37a`, `L_cusp37a_one`). The target of this sheet is reached; what follows under "What stays an input" is what remains open. As planned:
- **3(d) The eigen-equation.** `T₂ f = −2f` from TauCeti's Sturm bound (`ModularForm.eq_of_sturm_bound`; the index
  of `Γ₀(37)` is 38 and the bound is 6) and the `q`-expansion of `T_p`
  (`HeckeSlash/Recurrence.lean`, `qExpansion_coeff_heckeSlash…_of_prime`, stated on `Γ₁`; step 2(e)'s
  `cuspFormCharSpaceOneEquiv` moves between `Γ₀` and `Γ₁` with trivial character). Needs `a₁, …, a₁₂` from 3(b).
- **3(e) The conclusion.** `cuspIntegral_eq_zero_level37` applied to the cusp form of 3(c) with 3(d).

**What stays an input.** A `Newform 37 2` needs the eigen-equation for every `T_n` and newness. For every `n` at
once this needs `dim S₂(Γ₀(37)) = 2`, or that the `−2`-eigenspace of `T₂` is a line; neither dimension formula is
in Lean. And `a_n(f) = a_n(E)` for every `n` is the modularity theorem for 37a1 (Wiles; here the curve is a
quotient of `J₀(37)` by its own construction, Mazur–Swinnerton-Dyer, `[memory]`). `Modularity37` remains the
named input; what 3(b)–(e) add is that its analytic consequence at the centre holds for an explicit form.

**What to read.** Eichler's basis problem and Pizer's algorithm for the theta series of quaternion orders; Gross,
*Heights and the special values of L-series* (the Brandt module at prime level); Hijikata–Pizer–Shemanske on
which newforms theta series reach.

**Ingredients found** (a search of our corpus and TauCeti, 27 Nov 2026, made at the author's
request; none of it is done, all of it is `[hand]` unless a Lean name is given).
- **(A) The `Newform` gap is one bound, `dim S₂(Γ₀(37)) ≤ 2`.** TauCeti has
  `exists_peterssonOrthonormalBasis_eigenformAwayFromLevel`, `finrank_cuspFormsNewEigenspace_le_one`,
  `cuspFormsNew`, `dimension_level_one`. Ours: S36's `TauTrack/Manin/PeterssonSymbols.lean` (`peterssonInnerCosets_eq`),
  `Manin/RiemannBilinear.lean` (`riemannBilinear_first`, `peterssonInnerCosets_eq_intersection`), and the templates
  `Manin/Level11EichlerShimura.lean`, `LevelEleven/Dimension.lean`. The argument: the symbol vector of a cusp form
  lies in the 5-dimensional solution space of the `S`, `T` relations at level 37; the space of such vectors is
  isotropic for the intersection form and the Petersson form is positive, so `2·dim ≤ 5`. New work: the bridge
  from `Bilinear`'s coset symbols to step 2's `stdSym`/`rowSym`, and a certificate that the relations leave 5
  unknowns.
- **(B) Order exactly 1.** TauCeti's `ThetaSeries/Fricke.lean`
  (`frickeOperator_thetaFormOfLevel…sqrt_level_smul_dual`) for the sign (the Fricke lead). `L′(f, 1) ≠ 0` by the
  series `2Σ aₙ/n·E₁(2πn/√37)` with the tail bounded through `Gram37.coord_sq_le`; templates
  `ElevenFunctionalEquation/Fricke.lean`, `Zeros/CatalanDerivative.lean`, `Zeros/BesselK.lean`.
- **(C) Modularity without Galois representations.** Honda's theorem and the Atkin–Swinnerton-Dyer congruences
  identify the formal group of the curve with the one built from the Dirichlet series
  (`[memory + hand]`; the source has to be checked before any use). TauCeti tools: `RingTheory/FormalGroup/`,
  `EllipticCurve/FormalGroup/`, `HasseBound.lean`, `Isogeny/Frobenius/EndomorphismField.lean`, `PointCount.lean`.
- **(D) Other links in our tree.** `EtaQuotients/Congruence11.lean`, `ElevenFive/Congruence.lean` with
  `ElevenFive/Torsion.lean`, `CyclesOnTori/IsogenyCycles.lean`, `HeckeCharacters/GaussTheta.lean`, `TatePoles/FermatQuartic.lean`.

Of these, (A) is the nearest to a step of this batch; it is not in the queue, and is listed in the package's
"proposed next" with the Fricke lead.

### CS-R1b: from 11a3 to 11a1 (the curve of `BSDInputs11`)

**Closed in step 1(b)** (below): the identification did not need TauCeti's `veluCurve`. Vélu's two functions were written down, their equation proved with an explicit cofactor, and the `Isogeny` built directly. The sheet is kept as written.

- **Objects.** `E₃ = ` 11a3, `E₁ = ` Cremona 11a1 `: y² + y = x³ − x² − 10x − 20` (TauCeti's `curve11a2`, S48's
  `E11Q`). The subgroup `Φ = ⟨(0, 0)⟩ ⊂ E₃(ℚ)` of order 5. The quotient map `E₃ → E₃/Φ = E₁`, an isogeny of degree 5:
  it is the forgetful map `X₁(11) → X₀(11)`.
- **How they interact.** TauCeti: `Hom W₁ W₂` (a map from the coordinate ring of `W₂` to the function field of `W₁`);
  `finrank_pointModTorsion_eq`: a non-zero `Hom` gives equal ranks modulo torsion. So one non-zero `Hom` between
  the two curves, in either direction, moves rank 0 from `E₃` to `E₁`.
- **What exists.** `veluIsogeny W Φ : W → veluCurve W Φ` for any finite subgroup, and `eq_veluCurve_of_equation` to
  identify the quotient: a curve whose equation Vélu's coordinates satisfy is the quotient.
- **What is missing.** The identification: that Vélu's two functions `X′`, `Y′` in the function field of `E₃`
  (sums of translates by the four non-zero points of `Φ`) satisfy the equation of `E₁`. It is one identity of
  rational functions of degree 5 on `E₃`. Also the bridge from `finrank ℤ (PointModTorsion W)` to
  `finrank ℤ W.Point`, if TauCeti does not state it.
- **What works nearby.** Stage 3 of S51 has the quotient by script.
- **To read.** TauCeti `Isogeny/Velu/Coordinates.lean`, `Equation.lean`, `Isogeny/Hom/Basic.lean`,
  `MordellWeil/PointModTorsion/Isogeny.lean`; Vélu 1971.
- **Why it matters.** With it, `BSDInputs11.rank` is a theorem, and BSD for 11a1 in TauCeti's form rests on three
  inputs: modularity, the Manin constant, and `Ш` trivial.

## Key fact: one ladder (eta, eta quotients, Dedekind zeta; 27 Nov 2026, after the queue closed)

Recorded at the author's request (27 Nov 2026, "The author's directions" above): the relation is to be taken as a
fact on which to build a higher view. The pieces are in the tree. Before this entry the synthesis was not written down
in the project's documents. Labels: `[Lean]` with the file; `[hand]` derived by hand and not checked; `[memory]` classical,
attributed from memory, not checked against a source here.

**The ladder, by the degree of the Euler product.** Each rung is a family of `q`-series whose coefficients are
multiplicative with an Euler product of degree `d`.

| degree | object | where |
|---|---|---|
| 1 | `η(z) = Σ χ₁₂(n)·q^{n²/24}` over `n ≡ ±1 (mod 6)`: a theta series of the rank-one lattice with the character modulo 12; `n ↦ χ₁₂(n)` is completely multiplicative, with `L(s, χ₁₂)` | `[Lean]` `EtaQuotients/EulerTheta12.lean` |
| 1 | `L(s, χ₁₂)` is one of the four factors of `ζ` of `ℚ(ζ₁₂) = ℚ(i, √−3)`: `ζ·L(χ₋₄)·L(χ₋₃)·L(χ₁₂)` | `[Lean]` `Dedekind/Twelve.lean` |
| 1 | `η(24z) = Σ χ₁₂(n) q^{n²}` is a Hecke eigenform of weight ½ (for the operators `T(p²)`) | `[memory]`; no half-integral weight in Lean (S15) |
| 2 | the eta quotients that are eigenforms: `Δ = η²⁴` (weight 12) and the six eta pairs `η(z)ᵃη(pz)ᵃ`, `a(p + 1) = 24`; at weight 2 (`p = 11`) the eigenform is the curve 11a1 | `[Lean]` `EtaQuotients/PairEigenform.lean`, `LevelEleven/` |
| 2 | the eta pair at 23 (weight 1) is the two-dimensional Artin representation of the `S₃`-field of `x³ − x − 1`, and `ζ_K = ζ·L(η(z)η(23z), s)` for its cubic field `K` of discriminant `−23` | `[script]` `artin_s3_level23.py` (traces); the `ζ_K` identity `[memory]` |
| 3, 4 | `Sym²`, products: `E × E`, `E⁴`, the Hodge side | S43–S52 |

**Dedekind zeta is a row multiplied back together**: the factors of one abelian field (degree 1), or `ζ` times an
eta-quotient `L`-function (the cubic field at 23).

**Where the three appear among the curves.**
- `Δ = η²⁴` is the discriminant of the lattice `ℤ + ℤτ`, the curve `ℂ/⟨1, τ⟩` (TauCeti
  `Elliptic/Uniformization.lean`: `g₂³ − 27g₃² = (2π)¹²Δ`).
- A weight-2 eta quotient is the curve: 11a1 is `η(z)²η(11z)²`. Only rank 0 occurs among eta quotients (S51 stage
  14).
- A weight-0 eta quotient is a torsion point: `(η(z)/η(11z))¹²` has divisor `5(0) − 5(∞)` on `X₀(11)`, the cusp
  class of order 5 (S48 stage 7(b), `[Lean]`).
- The Dedekind zeta of the descent field is the Selmer bound: its class number and units, `Cubic44`, `Cubic108`,
  `Cubic1556`, `Cubic20308` (`[Lean]`).
- At a CM curve (27a3 over `ℤ[ρ]`, `E_i` over `ℤ[i]`) `L(E, s)` is a Hecke `L`-function of `ℚ(ρ)` or `ℚ(i)`, and the
  period is `|η|` at the CM point (Chowla–Selberg; Kronecker's limit formula) `[memory]`; S42 tested the `η(4z)⁶`
  case numerically.

**Where they appear in the Hodge work.**
- The Hodge classes of `E × E` are counted by the poles of `ζ(s − 1)` in the `L`-function of `H²`. For `E_i × E_i`
  the hand computation gives `L(H², s) = ζ(s − 1)²·ζ_{ℚ(i)}(s − 1)·L(ψ², s)`: three classes defined over `ℚ`, and the
  fourth, the graph of `i`, defined over `ℚ(i)`, entering through the Dedekind zeta of `ℚ(i)` `[hand]`. S51 10(a)
  has the pole orders by script, not this factorisation.
- `End(E_i) ⊗ ℚ = ℚ(i)` is the field whose zeta appears: "the split" (the diagonal blocks are theta; the Hodge
  classes are in `Hom`).
- On the diagonal of `ℍ₂` a Siegel cusp form of weight 12 is `c·η(τ)²⁴η(τ′)²⁴` (`exists_apply_diag_eq`, `[Lean]`
  `SiegelDiagonal/WeightTwelve.lean`).

**The one-line version.** Eta is the degree-1 seed; an eta quotient that is an eigenform is a curve; Dedekind's zeta
does the bookkeeping for how many independent classes there are: points through the descent, cycles through poles.
The three meet at the CM levels 27 and 32 (lead C below). The plan built on this is the unpublished plan of S54, proposed
and not agreed.

## Queue

| Order | Result | Step | Status |
|---|---|---|---|
| 1 | Rank 0 for 11a3 by the parity descent | 1 | done |
| 2 | The 5-isogeny `E₃ → E₁` as a `Hom`; rank 0 for 11a1; `BSDInputs11.rank` discharged | 1(b) | done |
| 3 | `Sel₂(11a3) = 1` and `Ш(11a3)[2] = 0` | 1(c) | done |
| 4 | The parity route on 37a1, replacing the real cut | 1(d) | done: yes, it does |
| 5 | Step 2(a): the Hecke relation on every path between cusps; symbols depend on the bottom row | 2(a) | done |
| 5b | Step 2(b): `T₂` on Manin symbols (the four terms `(c : 2d)`, `(2c : d)`, `(2c : c + d)`, `(c + d : 2d)`), the symbols as a function on the projective line over `ℤ/N` | 2(b) | done |
| 5c | Step 2(c): a checked linear certificate; at level 37, `∫₀^{i∞} f = 0` for the form with `a₂ = −2` | 2(c) | done |
| 5d | Step 2(d): at level 389, `∫₀^{i∞} f = 0` for the form with `a₂ = −2`: the central value of the rank-2 curve vanishes, with even sign | 2(d) | done |
| 5d′ | Step 2(e): for a newform of level 389 with the coefficients of 389a1 (a modularity input, as `Modularity37`), the analytic order at `s = 1` is at least 2: `L(f, 1) = 0` from 2(d), and the order is even (S51 stage 11, `a₃₈₉ = +1`) | 2(e) | done |
| 5e | Step 3(a): four quaternary lattices of level 37 and their theta series on `Γ₀(37)`; `form37a = (θ_C − θ_D)/2` | 3(a) | done |
| 5f | Step 3(b): the shell counts `r_C(2m)`, `r_D(2m)` in Lean for `m ≤ 12`, hence `a₁, …, a₁₂` of `form37a` | 3(b) | done (and the same for `A`, `B`, `form37b`) |
| 5g | Step 3(c): `form37a` is a cusp form (the cusp 0 by theta inversion) | 3(c) | done (`cusp37a`, `cusp37b`) |
| 5h | Step 3(d), 3(e): `T₂ form37a = −2 form37a` by the Sturm bound; then `∫₀^{i∞} form37a = 0` from step 2(c), no input | 3(d), 3(e) | done (`heckeT_two_cusp37a`, `L_cusp37a_one`); the `Newform` and the identification with 37a1 are open on the sheet CS-L37 |
| 5i | Step 4: codimension 2 on `E⁴` in Lean | 4 | done |
| 5j | Step 5: a connected family of Weil type through the seeds, polarised by one `K`-rational form | 5 | done |
| 5k | Step 6: the Lefschetz step at the seed | 6 | done for `k = 2` (degrees 2 and 4); general `k` open with the sheet CS-Lef |
| 5l | Step 7(a), 7(b): the cyclotomic norm relation and `(σ − 1)D = m − N` | 7(a), 7(b) | done: found in TauCeti, instantiated; `(ω − 1)·Σ i·ω^i = m` added |
| 5m | Step 7(c)(i): the distribution relation of Siegel functions, vertical half | 7(c)(i) | done |
| 5m′ | Step 7(c)(ii): the horizontal half, and the full relation on the `N × N` grid | 7(c)(ii) | done (`siegelFunction_prod_grid`) |
| 5n | Step 7(d): `Δ ≡ η(z)^aη(pz)^a (mod p)` for `p + 1 ∣ 24` | 7(d) | done (all six primes) |
| 5o | Step 7(e): the block-diagonal restriction of Siegel forms | 7(e) | done: the restriction was in `Siegel/BlockRestriction.lean`; `apply_diag_eq_zero` added |
| 6 | The parity method on a `j = 0` curve (`x³ + y³ = n` modulo 9, or 3-descent coordinates) | lead | done: cubes modulo 9, 1728, 1729 (`ParityDescent/Cubes.lean`); on `y² + y = x³` the class `[η]` is excluded modulo 4 and `η` is not a square modulo 5 (`ParityDescent/ParityCube.lean`) |
| 6b | Rank 0 for `y² + y = x³` (27a3): the field `ℚ(∛2)` (class number 1, units), the classes unramified at 2 and at 3, and the port of `ParityDescent/Rank11.lean` | lead | done: `finrank_point_curve27a3`, `card_point_curve27a3` (`#E(ℚ) = 3`), and `fermatLastTheoremFor_three_of_descent` (Fermat's theorem for exponent 3 from the descent) |
| 7 | The BSD input (external review, item A): `BirchSwinnertonDyer/Curve11ThreeInputs.lean` is to take S51's `maninLattice` (row 7′ of `S51-inputs.md`) and not the older `maninConstant`; then the step 1(b) entry, the ROADMAP row and `S51-inputs.md` made consistent | 1(b) | done: `BSDInputs11Three.maninLattice`, `bsdInputs11Three_iff`, `BSDInputs11Three.realPeriod_eq`; records aligned |
| 8 | The bridge to TauCeti's verified definitions (external review, item B; the author's first priority). Sheet CS-Bridge | 4, 6 | done, in the parts below |
| 8(a) | The library side: `D_f = Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ ·)`, and the matrix of `lieMap k f` for a monomial `f` in Mathlib's basis, with the model's sign | 4, 6 | done (`ExteriorBridge/FockDerivation.lean`); the search records of step 4, step 6, CS-Lef and S51 CS5 corrected |
| 8(b) | The dictionary bitmask ↔ subset; `derMat` = the matrix of `lieMap k f` | 4, 6 | done (`ExteriorBridge/MaskBridge.lean`: `maskCoordsEquiv`, `maskCoords_lieMap`; `ExteriorBridge/HodgeExteriorPower.lean`: the dimensions 10, 16, 20, 36 on `⋀ᵏ ℚ⁸`) |
| 8(c) | `wedge` of the model = TauCeti's `exteriorPower.wedge` | 4, 6 | done (`ExteriorBridge/MaskWedge.lean`); step 4 restated in full about `⋀ᵏ ℚ⁸`, `lieMap` and `wedge` (`ExteriorBridge/HodgeExteriorPower.lean`) |
| 8(d)(i) | `hodgeCM` as the rational classes of `typeSubmodule k J p p` | 4 | done (`ExteriorBridge/TypePP.lean`: `rationalHodge_eq_ker`; on `E_i⁴`, types `(1, 1)` and `(2, 2)`: dimensions 16, 36, and `(2, 2)` spanned by products) |
| 8(d)(ii) | `spInv` as the common kernel of `lieMap` of the ten generators; step 6 restated | 6 | done (`WeilSeed/LefschetzExteriorPower.lean`: `spInvariants_two_eq_span`, `spInvariants_four_eq_span`). **Row 8 complete** |
| 9 | `η(z)ᵃη(pz)ᵃ` as a cusp form (`EtaQuotients/PairForm.lean`), its `q`-expansion equal to `etaPairSeries` | 7(d) | done in parallel, and more (`EtaQuotients/PairEigenform.lean`: the space of cusp forms is a line; Hecke eigenform; Hecke relations for `c(n)`); verified and committed here on 27 Nov 2026 |
| 10(a) | Sweep, first part: `θ_A + θ_B = θ_C + θ_D` by the Sturm bound; the Bianchi relation among the three pairings; S51's `n = 2, 3` through the bridge; the ten generators of `sp₄` independent; (products of divisor classes killed: closed in row 8(c)) | 3, 4, 6 | done (`LevelThirtySeven/ThetaRelation.lean`, `ExteriorBridge/Bianchi.lean`, `ExteriorBridge/SmallPowers.lean`, `eq_zero_of_sum_smul_spE_eq_zero`) |
| 10(b) | Sweep, second part: the closed constant of `siegelFunction_prod_grid` (7(c)); `F(diag) = c·Δ(τ)Δ(τ′)` at weight 12 (7(e)); a `d = 1` certificate on `E⁴` (4) | 4, 7 | done as far as stated: the constant is closed (`siegelFunction_prod_grid'`); at weight 12, `F(diag(τ, τ′)) = c·Δ(τ)Δ(τ′)` (`exists_apply_diag_eq`); the `d = 1` certificate open with the sheet CS-Integral (integrally true by `[script]`) |
| 11 | Step 8: the package | 8 | done (27 Nov 2026): `docs/batches/S52-package.md`, `docs/DICTIONARY.md` §13, ROADMAP row S52 |
| 12 | After the queue closed (27 Nov 2026): two further directions of the author recorded; three motifs under Leads; motif (B), eta as a theta series for `χ₁₂` | 7(d) | done (`EtaQuotients/EulerTheta12.lean`); (A) and (C) are leads |
