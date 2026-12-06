# Our own constructions in Lean, each pushed until blocked or done (S52)

27 November 2026. A self-contained account of roadmap row S52, written for a reader outside the project. Records:
`docs/batches/S52-progress.md` (every step: objects and maps first, a worked example, the picture, the live implications
ledger, the construction sheets, and the author's directions); proof outlines: `docs/PROOF-OUTLINES.md`
("S52 …"); named inputs: `docs/batches/S51-inputs.md`; terms: `docs/DICTIONARY.md` §13; the account of the batch before:
`docs/batches/S51-package.md`. Lean: the S52 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`) (46 files, about 11,400 lines, of which about 1,600 are
generated certificate data), on Mathlib and the TauCeti library at pin `522d48f`.

**Grades.** `[Lean]` proved in Lean with no `sorry` and the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `[script]` asserted by a short script; `[source, P]` read in the source itself; `[source, S]` stated
in a secondary account; `[memory]` not checked; `[hand]` our own argument, not formalised. Everything here is
known mathematics, formalised.

**What S52 is.** S51 climbed two ladders (rational points on elliptic curves; algebraic cycles on abelian
varieties), mostly by checking our machinery against published values with scripts. The author then set the
direction for this batch (27 Nov 2026): the work had been reproducing other people's results without formally
verifying our own constructions and pushing them further, and should now do that. S52 takes the constructions of S51 one at a
time and proves each in Lean until it is done or stopped, with a sheet written at each stop.

## 1. The results at a glance

Unconditional `[Lean]` results first. The names are Lean declarations of batch S52 (now in the folders listed in `docs/NAMING-MAP.md`).

| Result | Lean | File |
|---|---|---|
| The curve 11a3 (`y² + y = x³ − x²`) has rank 0 and five rational points | `finrank_point_curve11a3`, `card_point_curve11a3` | `ParityDescent/Rank11.lean` |
| A 5-isogeny from 11a3 to 11a1; 11a1 has rank 0 and five points | `isogeny11`, `finrank_point_curve11a2`, `card_point_curve11a2` | `ParityDescent/Isogeny11.lean`, `BirchSwinnertonDyer/Curve11ThreeInputs.lean` |
| `Sel₂(11a3)` is trivial and `Ш(11a3)[2] = 0` | `selmerGroup₂_curve11a3Model_eq_bot`, `sha_torsionBy_two_curve11a3Model` | `ParityDescent/Selmer11.lean` |
| On 37a1 the cut at the real place is replaced by a parity check at 2: `#Sel₂ = 2` | `card_selmerGroup₂_curve37Model_eq_two_anyLoc` | `ParityDescent/Parity37.lean` |
| `y² + y = x³` has rank 0 and three rational points | `finrank_point_curve27a3`, `card_point_curve27a3` | `ParityDescent/Rank27.lean`, `ParityDescent/FermatCubes.lean` |
| Fermat's theorem for exponent 3, from that descent | `fermatLastTheoremFor_three_of_descent` | `ParityDescent/FermatCubes.lean` |
| `ℚ(∛2)` has class number 1 | `Cubic108.classNumber_eq_one` | `ParityDescent/Cubic108.lean` |
| For a cusp form of weight 2 on `Γ₀(37)` or `Γ₀(389)` with `T₂ f = −2f`: `∫₀^{i∞} f = 0` | `cuspIntegral_eq_zero_level37`, `cuspIntegral_eq_zero_level389` | `ManinSymbols/Level37.lean`, `ManinSymbols/Level389.lean` |
| An explicit cusp form of level 37 from four quaternary lattices, with `T₂ = −2` and `L(f, 1) = 0` | `cusp37a`, `heckeT_two_cusp37a`, `L_cusp37a_one` | `LevelThirtySeven/Theta.lean`, `LevelThirtySeven/Shells.lean`, `LevelThirtySeven/Cusp.lean`, `LevelThirtySeven/HeckeTwo.lean` |
| `r_A(2m) + r_B(2m) = r_C(2m) + r_D(2m)` for every `m`, for those four lattices | `representationNumber_add_eq` | `LevelThirtySeven/ThetaRelation.lean` |
| On `E_i⁴`: the rational classes of type `(1, 1)` and `(2, 2)` have dimensions 16 and 36, and those of type `(2, 2)` are spanned by products of two of type `(1, 1)` | `finrank_rationalHodge_Ei_four_one`, `_four_two`, `rationalHodge_Ei_four_two_eq_span` | `ExteriorBridge/TypePP.lean` |
| On `E⁴` without CM: the `sl₂`-invariants of degree 2 and 4 have dimensions 10 and 20, and degree 4 is spanned by products of degree 2 | `finrank_hodge_E_four_two`, `_four_four`, `ker_lieMap_sl2_four_eq_span` | `ExteriorBridge/HodgeExteriorPower.lean` |
| The first Bianchi identity among the three pairings on `E⁴` | `bianchi` | `ExteriorBridge/Bianchi.lean` |
| At the seed `X × X̂` of a fourfold: the invariants of `sp₄` of degree 2 are spanned by `A`, `B`, `π`, and those of degree 4 by products | `spInvariants_two_eq_span`, `spInvariants_four_eq_span` | `WeilSeed/LefschetzExteriorPower.lean` |
| A connected family of Weil type, of dimension `k²`, polarised by one form | `weilFamily`, `isPolarisedBy_weilP`, `isPreconnected_weilFamily` | `WeilSeed/Family.lean` |
| A derivation of the exterior algebra is `Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ ·)` | `derivationOfEnd_eq_sum` | `ExteriorBridge/FockDerivation.lean` |
| `e_S · e_T = (−1)^{inversions}·e_{S∪T}` in the exterior algebra | `basis_mul_basis` | `ExteriorBridge/MaskWedge.lean` |
| The distribution relation of Siegel functions on the `N × N` grid, with its constant | `siegelFunction_prod_grid'` | `EtaQuotients/SiegelDistribution.lean` |
| `τ(n) ≡ c(n) (mod p)` for the coefficients `c(n)` of `η(z)ᵃη(pz)ᵃ`, `p = 2, 3, 5, 7, 11, 23` | `ramanujanTau_modEq_etaPair` | `EtaQuotients/TauCongruence.lean` |
| For those six `p`: `η(z)ᵃη(pz)ᵃ` spans the cusp forms of its weight on `Γ₁(p)`, is a Hecke eigenform, and `c(n)` satisfies the Hecke relations | `finrank_cuspForm_etaPair`, `heckeT_prime_etaPairCuspForm`, `etaPairSeries_coeff_prime_mul` | `EtaQuotients/PairForm.lean`, `EtaQuotients/PairEigenform.lean` |
| A Siegel cusp form of degree 2 vanishes on the diagonal below weight 12, and is `c·Δ(τ)Δ(τ′)` there at weight 12 | `apply_diag_eq_zero`, `exists_apply_diag_eq` | `SiegelDiagonal/Vanishing.lean`, `SiegelDiagonal/WeightTwelve.lean` |
| Cubes modulo 9; 1729 is the least number that is a sum of two cubes in two ways | `sum_three_cubes_zmod_nine`, `sum_two_cubes_unique_of_lt_1729` | `ParityDescent/Cubes.lean` |

Conditional `[Lean]` results, each from named inputs that are stated in the theorem:

| Result | Lean | Inputs |
|---|---|---|
| BSD for 11a1 in TauCeti's form | `birchSwinnertonDyer_11a1_of_three` | modularity; Manin's statement on the period lattice; `Ш` trivial (`BSDInputs11Three`) |
| For 389a1: analytic order at least 2, and rank at most the order | `two_le_analyticOrder_389a1`, `finrank_le_analyticOrder_389a1` | `Modularity389` |
| The Weil classes are algebraic on every member of `weilFamily` | `weil_algebraic_on_weilFamily` | the seed hypothesis and S48's `SemiregularTransport` |

## 2. The point side: a descent done by parity

**The method.** For an elliptic curve `y² = f(x)` with `f` an irreducible cubic, the 2-descent sends a rational
point to the class of `x − T` in `K^×` modulo squares, `K = ℚ[T]/(f)`. The image is a finite group of size
`2^{rank}` (when there is no 2-torsion), contained in the Selmer group. The textbook route computes the Selmer
group by local conditions at every bad place, including the image of `E(ℚ₂)`. S51 stopped at that image for the
curve 11a3 (sheet CS-R1).

The descents below are built on TauCeti's elliptic-curve library: its Mordell–Weil theorem and rank bound
(`MordellWeil/`), the Selmer and Shafarevich–Tate groups, isogenies with Vélu's formulas (`Isogeny/Velu/`) and the
invariance of the rank along an isogeny (`MordellWeil/PointModTorsion/Isogeny.lean`). What is ours is the parity
argument that replaces the local condition at 2, and its application to the curves named.

Step 1 avoids it. The classes that survive the easy conditions are `1` and one unit `η`. "A point has class `η`"
says `x − T = η·s²` for some `s = U + Vβ + Wβ²` in the cubic field. Expanding in the basis `1, β, β²` turns this
into two quadratic equations in `U, V, W`. Clearing denominators and reading the equations modulo 4 forces all
four unknowns to be even; halving gives the same equations; so there is no solution. It is the proof that `√2`
is irrational, run on a pair of quadrics. Lean checks the `4⁴ = 256` cases.

**The picture.** The cubic field is a three-dimensional space over `ℚ`. A rational point gives a vector on a
line (no `β²`-coordinate, `β`-coordinate `−1/2`). The vectors `η·s²` sweep out a cone. The check modulo 4 says the
cone does not meet the line.

**What it gives.**
- 11a3 has rank 0 (`ParityDescent/Rank11.lean`). With an explicit 5-isogeny `X₁(11) → X₀(11)` built from Vélu's formulas
  (`ParityDescent/Isogeny11.lean`: one identity of rational functions of degree 5), 11a1 has rank 0. That removes one of the four
  inputs of S48's conditional BSD theorem for 11a1.
- Over `ℤ₂` the same parity lemma gives the whole 2-Selmer group of 11a3 and `Ш[2] = 0` (`ParityDescent/Selmer11.lean`).
- On 37a1 it replaces the condition at the real place (`ParityDescent/Parity37.lean`).
- On `y² + y = x³`, a curve of `j = 0` with descent field `ℚ(∛2)`, the same check modulo 4 excludes the class,
  and a second descent at the prime 5 shows the unit is not a square (`ParityDescent/ParityCube.lean`). Two primes, 2 and 3, are
  removed from the bad set by a norm argument (`ParityDescent/ParityAtPrime.lean`). The curve has rank 0 and three rational
  points.
- **Fermat for cubes.** If `r³ + s³ = t³` with `rst ≠ 0`, then `y = r³/s³`, `x = rt/s²` satisfy
  `y(y + 1) = x³` with `x ≠ 0`; the three rational points all have `x = 0`. So the case `n = 3` of Fermat's
  theorem follows (`fermatLastTheoremFor_three_of_descent`). Mathlib has this theorem by descent in `ℤ[ζ₃]`; the
  proof here is a 2-descent and does not import Mathlib's (checked: `fermatLastTheoremThree` is not in the
  import closure). This came from the author's remark on 1728 and taxicab numbers (§7).

**Modular symbols as checked certificates.** For a cusp form `f` of weight 2 on `Γ₀(N)` with `T₂ f = −2f`, the
integral `∫₀^{i∞} f` is a combination of Manin symbols subject to linear relations. A script finds an integer
combination of the relations that isolates the integral; Lean checks the combination (`ManinSymbols/LinearSystem.lean`). At
levels 37 and 389 this gives `∫₀^{i∞} f = 0`, the vanishing of the central value for the forms of the rank-1 and
rank-2 curves. Under `Modularity389` it gives analytic order at least 2 for 389a1.

**A form of level 37 with no input.** The norm form of a maximal order of the quaternion algebra `(−2, −37)` lies
in a genus with four classes of quaternary lattices `A, B, C, D`, of level 37 (`LevelThirtySeven/Theta.lean`; the genus was
found by a script, and each lattice is checked in Lean). Half the difference of two
theta series, `(θ_C − θ_D)/2`, is a cusp form (`LevelThirtySeven/Cusp.lean`: the cusp 0 is handled by theta inversion). Its first
twelve coefficients are counted in Lean by a bound on lattice points (`LevelThirtySeven/Shells.lean`), and the Sturm bound (6 at
this level) turns twelve coefficients into the identity `T₂ f = −2f` (`LevelThirtySeven/HeckeTwo.lean`). The certificate then gives
`L(f, 1) = 0` for an explicit form with no named input. The same bound proves
`r_A + r_B = r_C + r_D` for every norm from thirteen counted cases.

## 3. The cycle side: step 4, step 6, and the bridge to the library

**Step 4: `E⁴`.** `H^k(E⁴, ℚ) = ⋀ᵏ ℚ⁸`. For `E_i` (complex multiplication by `i`) the Hodge classes are the
classes killed by the derivation of the complex structure `J`; without CM they are the invariants of `sl₂`
(`[source, S]` for these descriptions, S51). Step 4 proves the dimensions in degree 2 and 4 (16, 36 and 10, 20) and
that degree 4 is spanned by products of two classes of degree 2. The proof is a certificate: integer matrices
`B, C, X` with `M·B = 0`, `C·B = d`, `d − B·C = X·M`, found by a script and checked in Lean with sparse rows.

**Step 6: the Lefschetz step at the seed.** On `V = M* ⊕ M` with `M = ℚ⁴` symplectic, the classes of degree 2
killed by `sp₄` (acting by `(−Xᵀ, X)`) are spanned by three: `A` (the form of `M`), `B` (its dual), `π` (the
pairing). In degree 4 they are spanned by the six products. On `X × X̂` these are the classes of two polarisations
and of the Poincaré bundle `[hand]`, so the Weil classes of the seed are polynomials in divisor classes.

**Step 5: a family.** `weilFamily k`: period matrices `[[−Wᴴ, −W], [1, 1]]` with `−i(W − Wᴴ) > 0`. It is connected,
of dimension `k²`, contains the seeds, and is polarised by one form with entries in `ℚ(√−d)`.

**The bridge.** Steps 4 and 6, and S51 before them, computed in a coordinate model: a basis `k`-vector is a
bitmask, the action of an operator is an integer matrix with signs "`(−1)` to the number of bits strictly
between". An external reviewer asked how the model is tied to the verified exterior algebra, and the author made it
the priority. Four results answer it.
1. `derivationOfEnd_eq_sum` (`ExteriorBridge/FockDerivation.lean`): the derivation of the exterior algebra induced by `f` is
   `Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ ·)`: contract by a coordinate, then wedge with a vector. *Picture*: a row of boxes; empty box
   `s`, fill box `p`; the sign counts the occupied boxes strictly between.
2. `maskCoordsEquiv`, `maskCoords_lieMap` (`ExteriorBridge/MaskBridge.lean`): the model is `⋀[ℚ]^k (Fin d → ℚ)` and its matrices
   are those of TauCeti's `exteriorPower.lieMap`. Five facts about bits are checked by the kernel for
   `d = 4, 6, 8`; the rest is general.
3. `basis_mul_basis`, `maskCoords_wedge` (`ExteriorBridge/MaskWedge.lean`): the model's product is the product of the exterior
   algebra.
4. `equivBaseChange_symm_lieMap`, `complexClass_mem_typeSubmodule_iff` (`ExteriorBridge/TypePP.lean`): a rational class of
   degree `2p` is killed by `J` exactly when its complexification has type `(p, p)` in TauCeti's
   `exteriorPower.typeSubmodule`.

With these, every theorem of steps 4 and 6 is restated with no definition of the model in it (§1). One half of
"degree 4 is spanned by products" is then free: a product of classes killed by a derivation is killed by it
(TauCeti's Leibniz rule). The other half is the certificate.

## 4. The `τ`, eta and Siegel pieces

- `Δ ≡ η(z)ᵃη(pz)ᵃ (mod p)` when `a(p + 1) = 24`, so `τ(n) ≡ c(n) (mod p)` for six primes
  (`EtaQuotients/TauCongruence.lean`).
- On the author's question (§7), it was proved that `f = η(z)ᵃη(pz)ᵃ` is a cusp form with those
  coefficients, that every cusp form of its weight on `Γ₁(p)` is a multiple of it, and hence that it is a Hecke
  eigenform with multiplicative coefficients (`EtaQuotients/PairForm.lean`, `EtaQuotients/PairEigenform.lean`). *Picture*: `f` has no zero
  in the upper half-plane and vanishes one step at each cusp; any other cusp form vanishes at least that much; the
  quotient has no pole and is constant.
- The distribution relation of Siegel functions on the grid of `N`-division points, with its constant
  (`EtaQuotients/SiegelDistribution.lean`). The cyclotomic norm relation and Kolyvagin's derivative, which S51 listed as leads,
  were found already in TauCeti by the search (`BirchSwinnertonDyer/EulerSystemPieces.lean` instantiates them).
- A Siegel cusp form of degree 2 restricted to the diagonal: each Fourier–Jacobi coefficient at `z = 0` is a cusp
  form of level one, so the restriction vanishes below weight 12 and is `c·Δ(τ)Δ(τ′)` at weight 12
  (`SiegelDiagonal/Vanishing.lean`, `SiegelDiagonal/WeightTwelve.lean`).
- Eta as a theta series, from Euler's pentagonal number theorem (Mathlib's `pentagonalSeries`): the coefficient of `q^{k(3k−1)/2}` in `∏(1 − qⁿ)` is `χ₁₂(6k − 1)`, with
  `24·k(3k−1)/2 + 1 = (6k − 1)²`, so `η(z) = Σ_k χ₁₂(6k − 1)q^{(6k−1)²/24}` (`EtaQuotients/EulerTheta12.lean`,
  `coeff_pentagonalSeries_eq_chiTwelve`; added after the batch closed, from a lead of a side study).
- Cubes: residues modulo 9, `13 = (7/3)³ + (2/3)³`, 1728 and 1729 (`ParityDescent/Cubes.lean`).

## 5. The named inputs

A named input is a hypothesis stated as a structure, so that a conditional theorem says what it assumes. The rule
of the project: an input must not contain the conclusion, must be true as Lean states it, and gets witness lemmas.
- `BSDInputs11Three` (`BirchSwinnertonDyer/Curve11ThreeInputs.lean`): modularity of 11a1, Manin's statement that the real period is the real
  period of the lattice `2πi·Λ_f`, and `Ш` trivial. `bsdInputs11Three_iff` writes the Manin input as the single
  equation `Ω = 10πκ`. None is proved here.
- `Modularity389` (`BirchSwinnertonDyer/AnalyticRank389.lean`): a newform of level 389 with the coefficients of 389a1 and two local
  factors.
- `SemiregularTransport` and the seed hypothesis (S48), for the Weil family.

**A correction.** As first committed, `BSDInputs11Three` carried S48's older Manin input, the
equation `Ω = 5·L(f, 1)`, which S51's own audit had shown to be half of the conclusion; the written record said
the lattice form was in use. An external reviewer found the mismatch. It was corrected (queue row 7), with the
equation now derived (`BSDInputs11Three.realPeriod_eq`), and the cause recorded: the structure had been copied
from the older file while the text was written from the input table.

## 6. What is open

Each open item has a construction sheet in `docs/batches/S52-progress.md`: the objects in our coordinates, what was tried,
what failed and why, what works nearby, what is missing, what to read.

- **CS-L37.** `cusp37a` is not a `Newform` in TauCeti's sense: that needs `dim S₂(Γ₀(37)) = 2` (or a bound).
  That it is the form of the curve 37a1 is modularity and stays an input. Order of vanishing exactly 1 needs
  `L′(f, 1) ≠ 0`. The sheet lists ingredients found in our files and TauCeti.
- **CS-Lef.** The Lefschetz step for every `k`: a certificate is a finite object for one `k`. Routes: skew Howe
  duality, or induction on `k`.
- **CS-Integral.** The integral form of step 4 in degree 4: true by a short script (the lattice of all products
  is saturated); the Lean certificates select a subset and have scale 2.
- **Limits of the restatements.**
  - TauCeti has the type `(p, q)` of a class in an exterior power as a submodule; a Hodge structure on
    an exterior power was not found in it (pin `522d48f`, 27 Nov 2026; search record in `docs/batches/S52-progress.md`,
    queue row 8(d) and sheet CS-Bridge). Our theorems are about `typeSubmodule`, on `ℚ^{2n}` with the operator `J`; they are not
    statements about the cohomology of a variety as a TauCeti Hodge structure.
  - Without CM the classes are the `sl₂`-invariants; that these are the Hodge classes is a source statement.
  - The bit facts behind the bridge are finite checks for `d = 4, 6, 8`.
  - Step 6 is about a Lie algebra; that its invariants are those of the group `Sp(M)` is not in Lean. The ten
    generators are independent (`eq_zero_of_sum_smul_spE_eq_zero`); `dim sp₄ = 10` is `[hand]`.
- **Leads** (in the record, not attempted): the Fricke involution on the four lattices (sign of the functional
  equation from two lattices being dual); moments of `h(t) = eᵗf(ieᵗ)` as derivatives of `Λ` at the centre (the
  author's question); "`n` is a sum of two rational cubes" as a point on `Y² + nY = X³`, with descent field
  `ℚ(∛(2n²))`; a general parity test for `y² + y = cubic`.

## 7. Directions, by date

The Lean and the record are written by an AI model, directed by the author. His directions, paraphrased, and what
each led to (the record of each is in `docs/batches/S52-progress.md` under its date):

- **27 Nov 2026.** Push into what is not yet known and see where our constructions lead; reach a conclusion
  before sharing, without long runs of scripts. → The batch itself (§1).
- **27 Nov 2026.** A remark at the count `256` of step 1: squares, cubes, `1728 = 12³` and sums of two cubes.
  → The cubes lead, then the descent on `y² + y = x³`, then Fermat for exponent 3 (§2).
- **27 Nov 2026.** Prove the small statements marked "open, small" in the ledger when they are found, rather than
  leaving them. → Such rows were closed in the step that wrote them, and the old ones were swept (queue row 10).
- **27 Nov 2026.** Link the work to TauCeti's verified definitions of the exterior algebra and of Hodge
  structures (after an external reviewer's notes). → §3's bridge.
- **27 Nov 2026.** The anchors: Ramanujan's `τ`, the Dedekind eta quotients, Hecke eigenforms and cusp forms;
  which parts of the construction do the bridging; and that the eta products be shown to be Hecke eigenforms.
  → §4; the eigenform statement was proved the same day.

**Corrections, as recorded.** Search records four times said a piece was missing from TauCeti when it was there
(the norm relation, Kolyvagin's derivative, the Lie action on exterior powers, the type submodule); each is
corrected in place with its date. The audit of 27 Nov 2026 (`docs/batches/S55-progress.md`) found four more: the Hecke
operator on modular symbols through the period map (`periodMap_heckeTCuspNat`), the field `ℚ(∛2)`, the symplectic
two-strand invariant theory (a correction that was itself wrong), and highest-weight theory for `sp`. A worked
example quoted shell counts from memory and got one wrong; it was checked against the Lean tables and fixed. The
BSD input slip is §5.

**Method.** The work ran in steps: read the state, do one step, build, commit, record. Each step's entry has the
same shape (objects and maps; result with Lean names; a worked example with numbers; a picture; an analogy,
marked).

## 9. Verification

- Build: in `tau-track`, `lake build` (run here as
  `systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 lake build`); 24789 jobs, no errors.
- No `sorry`, no added axiom, and no native evaluation in the S52 files of `TauTrack/` (present paths in `docs/NAMING-MAP.md`) (checked by a text search); `#print
  axioms` on each theorem named in §1 shows the standard three.
- Finite checks are done by the kernel (`decide`, `decide +kernel`): the congruence tables, the lattice-point
  counts, the bit facts, the certificates.
- Scripts: `scripts/numerics/genus37.py`, `codim2_sparse_certs.py`, `lefschetz_seed_certs.py`,
  `manin_certificate.py` find certificates that Lean then checks; nothing in a `[Lean]` statement rests on a
  script's output being right.

## 10. Pointers

- The record, step by step: `docs/batches/S52-progress.md`. Its queue table lists every row with its status.
- Outlines of every proof: `docs/PROOF-OUTLINES.md`, entries "S52 …".
- Terms: `docs/DICTIONARY.md` §13.
- The batch before: `docs/batches/S51-package.md`; the roadmap: `docs/ROADMAP.md`, row S52.
