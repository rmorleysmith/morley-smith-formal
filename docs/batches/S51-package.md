# Two rank ladders, points and cycles, with the eta quotient at every prime level (S51)

27 November 2026. A self-contained account of roadmap row S51. Records: `docs/batches/S51-progress.md` (every stage, objects
and maps first, with the live implications ledger), the unpublished plan of S51 (the plan), `docs/batches/S51-sources.md` (sources,
graded), `docs/batches/S51-inputs.md` (every named input, three checks each, and the independent review's findings); numerics:
`docs/NUMERICS.md`; proof outlines: `docs/PROOF-OUTLINES.md`; terms: `docs/DICTIONARY.md` §12.

**Grades.** `[Lean]` proved in Lean in the S51 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`) (or the S48 file named) with no `sorry` and the
standard axioms; `[script]` asserted by a script in `scripts/numerics/` that exits 0; `[source, P]` read in the source
itself; `[source, S]` stated in a secondary account; `[memory]` not checked; `[hand]` our own argument, not
formalised. Unrefereed claims are cited as
*claimed*.

**Three tiers.** Following the author's direction (27 Nov 2026), the results come in three kinds: conclusions reached
in our own framework, script recomputations of published results, which are calibration of our machinery, and open
targets.
1. *Our constructions, in Lean.* Formal proofs, on our definitions or TauCeti's, of statements whose values are
   known:
   - the exact ranks 1, 2, 3, with `#Sel₂ = 2, 4, 8` and `Ш[2] = 0` (stages 8, 9(b)–(e));
   - BSD for 11a1 from four named inputs (S48 stage 12, with stage 4(b)'s lattice form of the Manin input);
   - the analytic half for 37a1 under `Modularity37`, and the generalised conjecture's statements (stage 11);
   - `NS(E × E′) = ℤ² ⊕ Hom(E, E′)`, the form `U ⊕ (Hom, −2·deg)`, and `ρ = 2, 3, 4` (5(a)–(c));
   - codimension 2 on `E²` and `E³` (10(b));
   - the eta quotient's log-derivative, and `(η(z)/η(pz))^{r_p}` with divisor `n_p((0) − (∞))` (stages 1, 6);
   - the seed `X × X̂` as S47's member `seedP Z`, with its Weil classes Lefschetz (13);
   - the named inputs made true as stated, with witnesses (15).
2. *Calibration, by script.* Our machinery checked against published results:
   - the heights and the BSD quotient at ranks 0–3 (2);
   - the Rankin–Selberg means (3);
   - `Sel₂(11a3)` (4(a));
   - Artin–Tate over `𝔽_p` (5(d));
   - the Eisenstein split and `L(E, 1)/Ω` (7);
   - the descents by script (9(a), 9(d)(i));
   - the counts on `Eⁿ` (10(a), 10(c));
   - the rank-2 wall from five sides (12(A)–(F));
   - the Rouse–Webb and `M₂₄` checks (14). Stage 14's chain lemma is ours (`[hand]`, asserted by enumeration).
3. *Open targets*: CS-R1 (rank 0 for 11a1 in Lean), CS-L37 (the level-37 newform), CS-R2 (rank 2), CS1, CS2 and CS5
   (§9). §10 proposes how to attack them in Lean.

---

## 1. The idea, and where it came from

Both conjectures say that a rank equals the order of an `L`-function at a point.

- **Birch–Swinnerton-Dyer.** The rank of the Mordell–Weil group `E(ℚ)` equals the order of the zero of `L(E, s)` at
  the centre `s = 1`. The leading coefficient is `Ω·R·∏c_p·#Ш/#E(ℚ)_tors²`.
- **Tate (and Hodge).** The rank of the algebraic classes in `H^{2k}` equals the order of the pole of `L(H^{2k}, s)`
  at the edge `s = k + 1`.

In Deligne's diagram the two are the columns `Ext¹` (points: extensions of `ℤ` by `H₁`) and `Hom` (cycles: maps
`ℤ(−k) → H^{2k}`). S48 built both at the bottom rung. S51 climbs both.

- **The point ladder:** 11a1, 37a1, 389a1, 5077a1, of ranks 0, 1, 2, 3, all of prime conductor.
- **The cycle ladder:** `ρ = 2, 3, 4` on products of two elliptic curves, then codimension 2 and 3 on `Eⁿ`, then the
  Weil classes.
- **The eta track:** the eta quotient `(η(z)/η(pz))^{r_p}` at every prime rung. Its log-derivative is an Eisenstein
  series and its divisor is the cuspidal group; it governs the torsion and the Eisenstein part, and the rank lives
  off it.

**Provenance.** The June 2026 files (the author's computations, archived in
[hsln-archive](https://github.com/rmorleysmith/hsln-archive)) found the ranks of these curves from `L`-values. The leading coefficients come
from the Fugue audit of those files ([fugue](https://github.com/rmorleysmith/fugue)). The `Ω·R` side of the formula is new to the corpus in S51: stage 2 computes it to 25 digits and
more (`rank_ladder_probe.py`, `rank_ladder_heights.py`).

## 2. The two ladders, rung by rung

### The point ladder

| Rung | Curve | Rank | Rank in Lean | `E(ℚ)` in Lean | `Ш[2]` | The analytic side |
|---|---|---|---|---|---|---|
| 0 | 11a1, `y² + y = x³ − x² − 10x − 20` | 0 | input `rank` (script: `Sel₂ = 1`, `descent_11a.py`; Lean route CS-R1) | torsion `ℤ/5` (S48) | script | `L(E, 1)/Ω = 1/5` exact (stage 7); BSD for 11a1 from four inputs, `birchSwinnertonDyer_11a1_of_lattice` |
| 1 | 37a1, `y² + y = x³ − x` | 1 | `finrank_point_curve37a1` | `nonempty_addEquiv_int_point_curve37a1`: `ℤ` | `sha_torsionBy_two_curve37Model` (short model) | odd order under modularity: `finrank_le_analyticOrder_37a1` |
| 2 | 389a1, `y² + y = x³ + x² − 2x` | 2 | `finrank_point_curve389a1` | `nonempty_addEquiv_point_curve389a1`: `ℤ²` | `sha_torsionBy_two_curve389Model` (short model) | `L(E, 1)/Ω = 0` exact, not forced by the sign (stage 7) |
| 3 | 5077a1, `y² + y = x³ − 7x + 6` | 3 | `finrank_point_curve5077a1` | `nonempty_addEquiv_point_curve5077a1`: `ℤ³` | `sha_torsionBy_two_curve5077Model` (short model) | order 3 numerically |

The two sides of the formula at the four rungs `[script]` (`rank_ladder_heights.py`, `mpmath`, asserted to `10⁻³⁵`):

| | 11a1 | 37a1 | 389a1 | 5077a1 |
|---|---|---|---|---|
| `Ω` | 1.2692093042795534… | 5.9869172924639192… | 4.9804251217101101… | 4.1516879830869330… |
| `R` | 1 | 0.0511114082399688… | 0.1524601779431437… | 0.4171435587583839… |
| `L^{(r)}(1)/r!` | 0.2538418608559106… | 0.3059997738340523… | 0.7593165002884267… | 1.7318499001193006… |
| relative difference | `2·10⁻³⁷` | `3·10⁻³⁸` | `9·10⁻⁴¹` | `4·10⁻⁴³` |

Each basis is saturated (index 1) by a height search `[script]`.

### The cycle ladder

| Rung | Variety | Algebraic classes | In Lean | By script |
|---|---|---|---|---|
| `ρ = 2` | `E_i × E_{√2 i}` | the two fibres | `finrank_hodgeClasses_two`; Gram determinant `−1` | Frobenius at two primes (stage 3) |
| `ρ = 3` | `E × E`, `E` without CM; `E × E′` with a 5-isogeny | fibres and one graph | `finrank_hodgeClasses_three`, `det_gram_five` (10) | `poles_count_cycles.py` |
| `ρ = 4` | `E_i × E_i` | S43's four curves | `finrank_hodgeClasses_four`, `det_gram_fourCurves` (`−4`) | Rankin–Selberg mean `2.001` against 2 |
| all `E × E′` | — | `ρ = 2 + rank Hom(E, E′)`, spanned over `ℤ` by fibres and graphs | `finrank_hodgeClasses_prod`, `integralHodgeConjectureFor_prod` (Lefschetz `(1,1)`, classical) | — |
| codim 2 | `E²`, `E³`, with and without CM | products of divisors span `Hdg⁴` | `hodgeNoCM_three_four`, `hodgeCM_three_four` and the `two` cases | `n ≤ 6` (`codim2_powers.py`); `n = 4` script only |
| codim 3 | `E⁶` | products of divisors span `Hdg⁶` (175 and 400) | — | `codim3_index.py`; integral index 1 for `n ≤ 4` |
| Weil | `X × X̂` of Weil type | the two Weil classes | the seed is S47's member: `seed_member`, `jfam_seedP` | S48 6(a) |

Each rung of the cycle ladder is classical; what is ours is the coordinates and the Lean.

## 3. The point ladder in detail

**Rank 0, 11a1.**
- `[script]` A complete 2-descent on 11a3 (stage 4(a)): `Sel₂` is trivial, so rank 0 and `Ш[2] = 0`, and the same for
  11a1 by the 5-isogeny.
- In Lean it is an input. The norm and the real place leave one class, and only the image of `E(ℚ₂)` removes it. A
  computation of that image was not found in TauCeti, at the pin or on `main` (`gh search code`, 26 Nov 2026:
  `docs/batches/S51-progress.md`, the scan as corrected in stage 4(c); construction sheet CS-R1, one local statement).
- `[Lean]` BSD for 11a1 from four inputs (`ManinBSDInputs11`: modularity, `maninLattice`, rank, `Ш`):
  `birchSwinnertonDyer_11a1_of_lattice`. The Manin input is a statement about periods: the real period of `E` is the
  real period of `2πi·Λ_f`. `Ω = 5·L(f, 1)` follows from it with the 5 proved (`Λ_f ∩ iℝ = ℤ·5I₀`, S36). Given the
  proved lemmas the input is equivalent to the old `Ω = 5·L(f, 1)`; the gain is which side is proved.

**Rank 1, 37a1.** `[Lean]`, no inputs:
- `torsion_curve37a1_eq_bot` (counts 5 and 7);
- `card_selmerGroup₂_curve37Model_eq_two`, by a Lean 2-descent that needs no image at 2. The cubic `θ³ − 4θ + 2` is
  Eisenstein at 2, so a unit of square norm has even valuation at the one prime above 2 (`Descent/ParityAtTwo.lean`). The real
  place cuts by `θ − 1`.
- `finrank_point_curve37a1`, `nonempty_addEquiv_int_point_curve37a1`;
- `sha_torsionBy_two_curve37Model`, through the tower `ℚ → ℚ_∞ → ℝ`.

Under `Modularity37` `[Lean]`: every continuation of `L(E, s)` vanishes to odd order at 1, so `rank ≤ ord`
(`finrank_le_analyticOrder_37a1`). The parity comes from TauCeti's Atkin–Lehner and Fricke theorems; at weight 2
`(−1)^r = a_p`. The input `a₃₇ = −1` is a local computation that carries the parity.

**Rank 2, 389a1.** `[Lean]`, no inputs:
- `two_le_finrank_point_curve389a1`: parity functionals modulo 3 and 17 make `(0, 0)` and `(−1, 1)` independent;
- `Descent/Cubic1556.lean`: class number 1, by Minkowski and the residue fields of norm `≤ 8`;
- `finrank_point_curve389a1`, `nonempty_addEquiv_point_curve389a1`, `#Sel₂ = 4`.

**Rank 3, 5077a1.** `[Lean]`, no inputs:
- `three_le_finrank_point_curve5077a1`;
- `Descent/Cubic20308.lean`: at most two ideal classes;
- `finrank_point_curve5077a1`, `nonempty_addEquiv_point_curve5077a1`;
- `classNumber_factor_curve5077Model`: the class number is 2, read off the descent (`16 = 2·#Sel₂ ≤ 8·#Cl[2]`).

**The 2-descent identity** `[Lean]`: `#Sel₂ = 2^r·#E(K)[2]·#Ш(E/K)[2]` for TauCeti's `Ш` over any number field
(`card_selmerGroup₂_eq`).

**The rank-2 wall** (stage 12, an attempt at the author's direction; CS-R2). Every item is graded and none crosses the
wall over `ℚ`:
- (A) `[script]` At 389 the Heegner traces vanish for all 19 fundamental `−d ≥ −120` with 389 split; Gross–Zagier
  forces it.
- (B) `[script]` The Mazur–Tate elements `θ_ℓ` lie in `I^r` at ranks 0, 1, 2.
- (C) `[script]` The `p`-adic `L`-function of 389a1 has order 2 at `p = 3, 5, 7, 11, 13`, so `Ш[p^∞]` is finite there
  by Kato `[source, P]`; the `p`-adic BSD formula at ranks 1 and 2, with the regulator from scratch.
- (D) `[script]` Over `𝔽_q(E)` the formula at ranks 0, 2, 4 from the Euler product: Tate's and Milne's theorem,
  reproduced.
- (E) `[script]` Kolyvagin's derived class `κ₅` at 389a1 is non-zero.
- (F) `[script]` The class sums of closed-geodesic periods vanish exactly at 37 and 389.

The wall itself, `[source, P]`: no construction of two independent points (or of a cycle of height `L″(E, 1)`) over
`ℚ` is known for a curve of rank 2.

## 4. The cycle ladder in detail

**Products of two elliptic curves** `[Lean]` (`HodgeOnPowers/ProductPicard.lean`, `HodgeOnPowers/ProductIntersection.lean`,
`HodgeOnPowers/ProductEndomorphisms.lean`):
- The Hodge classes of `E_τ × E_τ′` are `ℤ[E × 0] ⊕ ℤ[0 × E′] ⊕ Hom(E, E′)`; `ρ = 2 + rank Hom`.
- The intersection form is `U ⊕ (Hom, −2·deg)` (`inter_decomp`), with `Γ_α·Γ_β = deg(α − β)`. It is negative
  definite on `Hom`, so the signature is `(1, ρ − 1)`, Hodge's index theorem (`[hand]` for the signature statement).
- `ρ(E × E) = 4` iff `τ` is quadratic (`finrank_hodgeClasses_self_eq_four_iff`). The Gram determinant of the fibres
  with `D₁` and `D_{(0, A, −C, −B)}` is `B² − 4AC` (`det_gram_quadratic`). That these classes form a basis for a
  primitive equation is `[hand]`.

**Over finite fields** `[script]` (`artin_tate_products.py`): for `E × E` over `𝔽_p` the pole at `s = 1` has order
exactly 4 with leading coefficient `(4p − a²)/p`. The Artin–Tate formula then reads `#Br(E × E) = n²`, with `n` the
index of `ℤ[π]` in the endomorphism ring: Milne's corollary (1968), `[source, P]`.

**Codimension 2** `[Lean]` for `n = 2, 3` (`HodgeOnPowers/CodimTwo.lean`), `[script]` to `n = 6`: products of divisors span
`Hdg⁴(Eⁿ)`, of dimension `n²(n² − 1)/12` without CM and `C(n, 2)²` for `E_i` (classical: Murasaki, Tankeev, Murty).
`[script]` The Frobenius traces on `H⁴(Eⁿ)` give the pole at `s = 3` of the predicted order.

**The seed** `[Lean]` (`WeilSeed/Member.lean`, `WeilSeed/Coordinates.lean`): for `d > 0`, `X × X̂` with its `ℚ(√−d)`-action is
S47's member `seedP Z = [[−Z̄, −Z], [1, 1]]` (`seed_member`, `jfam_seedP`). `Sp(M)` acts on it `K`-linearly with
`K`-determinant 1 (`lefAct_kLinear_det_one`), so its Weil classes are Lefschetz classes for every `Z`: `[hand]` for
the invariance and the containment, Milne 1999 `[memory]`.

**The transport** `[Lean]` (S48 `WeilSeed/MarkmanShape.lean`, after the review): `SemiregularTransport d H Fam Alg φ` now asks
for one `K`-rational hermitian form `H` polarising every member (`IsKRational`, `IsPolarisedBy`). For the Weil
classes it is then the Lefschetz `(1,1)` theorem at `n = 1`, Markman's theorem at `n = 2`, and Markman's at `n = 3` for
discriminant `−1`; it is open otherwise. `weil_algebraic_of_seed` is the conditional statement with the seed named.

As in S43, `Alg` (the algebraic classes) is a parameter in Lean throughout.

## 5. The eta track

- **Stage 1** `[Lean]` (`EtaQuotients/LogDerivative.lean`): `logDeriv (η(z)/η(Nz)) = (πi/12)(E₂(z) − N·E₂(Nz))` for every `N ≥ 1`
  (`logDeriv_eta_div_eta_mul`). At 11, `logDeriv u = πi·correctedE2 11` for `u = (η(z)/η(11z))¹²`. `eta_arrow_eleven`
  sets side by side: the divisor `5(0) − 5(∞)`, the constant term `−5`, and the congruence `a(n) ≡ σ*(n) (mod 5)`.
- **Stage 6** `[Lean]` (`EtaQuotients/RootFunction.lean`): `(η(τ)/η(Nτ))^{r_N}` and `Δ(τ)/Δ(Nτ)` are invariant under `Γ₀(N)`
  for every `N > 1`, with no zero on `ℍ`. The orders at the cusps are `−n_N` at `∞` and `n_N` at `0`, so at a prime the
  divisor is `n_p((0) − (∞))`. S48's level-11 statement is an instance (`etaQuot11_smul_of_criterion`).
- **Stage 7** `[script]` (`eisenstein_split.py`, exact): at 11, 23, 37, 389 the Eisenstein vector of the modular
  symbols has denominator exactly `n_p = 5, 11, 3, 97`. The curves of positive rank are off the Eisenstein part.
  `L(E, 1)/Ω = 1/5, 0, 1/3, 0` for 11a1, 37a1, 37b1, 389a1.
- **Stage 14** `[script]` (`eta_span.py`): at a prime the eta quotients of one weight form one chain, with orders at
  `∞` spaced by `n_p`. So they span `M_k(Γ₀(p))` (in every weight where they exist) exactly at the genus-0 primes
  2, 3, 5, 7, 13, and a non-zero `S_k` exactly there and at `(11, 2)`.
- **`M₂₄`** (stage 14, record): the 21 cycle-shape eta products are Hecke-multiplicative. The six of weight 2 are the
  newforms of 11a1, 14a1, 15a1, 20a1, 24a1 and 36a1, all of rank 0.

On the ladder the eta quotient reaches the newform only at rank 0 (11a1). At 37, 389 and 5077 no weight-2 eta
quotient exists, and the chain's spacing is the order of the cuspidal group (3, 97, 423).

## 6. Statements of the generalised conjecture

`[Lean]` (`BirchSwinnertonDyer/GeneralisedStatements.lean`):
- The centre clause of Beilinson–Bloch–Kato as a Lean `Prop`: `CH` finitely generated and `ord = rank`
  (`CentreClause`). BSD's rank clause is that clause in codimension 1 with `CH¹ = Cl(ℚ[E])`, through TauCeti's
  `E(ℚ) ≃+ Cl(ℚ[E])` (`centreClause_classGroup_iff`). The identification with `CH¹(E)_hom` is `[source, S]`.
- At every level and weight, with trivial nebentypus, root number `−1` makes the clause predict a cycle of infinite
  order (`exists_not_isTorsion_of_rootNumber_eq_neg_one`).
- Euler factors: `tripleProduct_local` and `lambdaFourLocal_three`.
- `ζ(s − 2)^d·G` has a pole of order exactly `d` at 3 when `G(3) ≠ 0` (`hasPoleOfOrder_zeta_pow_mul`). For `H⁴(Eⁿ)`
  that hypothesis is Shahidi and Kim–Shahidi, `[source, P]`, not formalised.

## 7. The named inputs after the independent review

Twelve inputs are audited in `docs/batches/S51-inputs.md`, each with three checks: not the conclusion, true as stated, and
witnesses. Four independent readers (stage 15(b)) read the Lean without the plan's conclusions.

- **Fixed in Lean:**
  - `PoincareFormula` is tied to a locus (F1, 15(a)).
  - `SemiregularTransport` is polarised by a `K`-rational form (F5). Without it the input was false for natural
    `Alg`: S47's family contains non-algebraic tori (Voisin 2002).
  - `CentreClause` requires finite generation (F7). `Module.finrank` reads an infinite rank as 0.
- **Recorded:**
  - `maninLattice` is equivalent to the old Manin input; the gain is that the 5 is proved (F2).
  - 11a1's `rank` stays an input (F3, F8: CS-R1).
  - `a₃₇ = −1` carries the parity under modularity (F6).
  - `hseed` is the conclusion at the seed by design (F9).
- **Wording and scripts:** one sign error (`(−1)^r = a_p` at weight 2), one false congruence line, and overclaims
  corrected. Three scripts now assert what the docs claim.

## 8. The queue

| # | Result | Stage | State |
|---|---|---|---|
| 1 | `logDeriv (η(z)/η(Nz))`; `logDeriv u = πi·Ẽ₂` at 11 | 1 | done `[Lean]` |
| 2 | The ladder to 25 digits; root numbers; saturation | 2 | done `[script]` |
| 3 | Poles count cycles (Rankin–Selberg means; `ρ` by Frobenius) | 3 | done `[script]` |
| 4 | Rank 0 for 11a1; BSD for 11a1 from inputs | 4 | rank `[script]`, Lean open (CS-R1; done in S52); BSD `[Lean]` from four inputs |
| 5 | `ρ(E × E′) = 2 + rank Hom`; the ladder `ρ = 2, 3, 4` | 5 | done `[Lean]`, with `[script]` over `𝔽_p` |
| 6 | `Δ(z)/Δ(Nz)` and its roots on `Γ₀(N)` | 6 | done `[Lean]`, every `N > 1` |
| 7 | The Eisenstein split; exact `L(E, 1)/Ω` | 7 | done `[script]` |
| 8 | `r ≤ rank` at 37, 389, 5077 | 8 | done `[Lean]` |
| 9 | Exact ranks by 2-descent | 9 | done `[Lean]`: ranks 1, 2, 3, `E(ℚ) ≅ ℤ^r`, `Ш[2] = 0` |
| 10 | Codimension 2 on `Eⁿ` | 10 | `[Lean]` `n = 2, 3`; `[script]` `n ≤ 6`, codim 3 on `E⁶` |
| 11 | The analytic half for 37a1 | 11 | done `[Lean]` under `Modularity37` |
| 12 | Rank two by special cycles | 12 | attempted (A)–(F) `[script]`; the wall recorded (CS-R2) |
| 13 | The seed `P₀`; beyond products of divisors | 13 | the seed `[Lean]`; CS1, CS2 unchanged; CS5 open |
| 14 | Exterior powers of Hodge structures | 13 | CS5 open |
| 15 | Eta quotients spanning cusp forms | 14 | done `[script]` |
| 16 | The inputs and the independent review | 15 | done |
| 17 | The package | 16 | this file |

## 9. The construction sheets

Full text in `docs/batches/S51-progress.md`, "Construction sheets".

- **CS-R1** (rank 0 for 11a1 in Lean): open. Exactly one local statement is missing: the image of `E(ℚ₂)` in
  `K₂^×/(K₂^×)²` for the totally ramified cubic `ℚ₂(β)`, `β³ − 2β² + 2 = 0`. It is `{1, [5 − θ]}` by script.
- **CS-E** (the eta multiplier at prime level): closed in stage 6, from TauCeti's criterion.
- **CS-L37** (the newform of level 37 in Lean): open; the witness for `Modularity37` waits on it.
- **CS-R2** (rank two): the wall, reached from five sides; the open and computable items are listed there (Darmon's
  1992 prediction against `κ₅`, the Mazur–Tate leading term).
- **CS1** (Schoen's surfaces): unchanged. It needs the Prym of the triple cover in coordinates; the target is a member
  `Jfam 2 2 Q`, to be compared with `seedP Z`.
- **CS2** (the non-split sixfold): unchanged. It needs semiregularity at `n = 4`.
- **CS5** (exterior powers of Hodge structures): open. TauCeti's `Geometry/Hodge/` has tensor products with Tate
  structures, duals, products and internal Hom, but not `⋀^k` (the directory was listed in full on 26 Nov 2026:
  `docs/batches/S51-progress.md`, stages 0(a) and 5(a)).

## 11. Verification

- `lake build` in `tau-track` passes (24521 jobs); the S51 files of `TauTrack/` (present paths in `docs/NAMING-MAP.md`) has no `sorry`, `axiom` or `native_decide`. The
  theorems changed in the review use only `propext`, `Classical.choice` and `Quot.sound`.
- All 21 S51 scripts rerun in stage 15(b) and exit 0 (`docs/NUMERICS.md` lists each).
- The implications ledger has no blank row, and no row left at "later stage" (checked by script at stage 16).
  Appendix A copies it.

## 12. Pointers

- Lean: the S51 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`) (23 files); S48 `WeilSeed/MarkmanShape.lean`, `CyclesOnTori/AbelJacobiClass.lean` (changed in stage 15).
- Scripts: `scripts/numerics/` (the S51 entries of `docs/NUMERICS.md`).
- Inputs: `docs/batches/S51-inputs.md`. Sources: `docs/batches/S51-sources.md`. Terms: `docs/DICTIONARY.md` §12. Status of the Hodge
  side: an unpublished working note

## Appendix A. The implications ledger

Copied from `docs/batches/S51-progress.md` (the live copy) at stage 16, 27 November 2026: 192 rows, none blank, none left
at "later stage". Status is one of: pursued (where), a construction sheet, or out of scope with the reason; the
rows marked "S52 candidate" are listed in §10.

| From | Implication | Status | Where |
|---|---|---|---|
| S48 `SemiregularTransport` fix | the seed `P₀ = X × X̂` must be a member of S47's family | pursued, stage 13: `seed_member`, `jfam_seedP`, `weil_algebraic_of_seed` | 13 |
| S48 `BSDInputs11` | rank 0 is provable by descent; `Ш[2]` from the same Selmer group | construction sheet, then stage | CS-R1, 4 |
| S48 Eisenstein congruence mod 5 | the eta quotient's log-derivative is the Eisenstein series | pursued (`eta_arrow_eleven`) | stage 1 |
| S48 cusp class of order 11 at 23 | the root `(η(z)/η(pz))^{r_p}` at every prime, divisor `cuspidalIndex p` | pursued (`etaRoot_smul`, `orderAtInfty_etaRoot`, `natCast_mul_etaQuotientOrder_etaRoot_one`) | stage 6 |
| Probe: index 2 at 5077a1 | saturation must be checked at every rung | pursued (each basis saturated, `[script]`) | stage 2 |
| Probe: genuine zeros at 389, 5077 | exact vanishing by modular symbols at 389 | pursued: the eigenvector of 389a1 vanishes on the path from 0 to `i∞`, so `L(E, 1)/Ω = 0` as a rational number, with sign `+1` (`eisenstein_split.py`, E). At 5077 the zero of `L` is forced by the sign; the zero of `L′` is a statement about a Heegner point (Gross–Zagier), not about this path | stage 7; 12 |
| `τ ≡ a_n (mod 11)` (M₂₄ twining) | eta products of cycle shapes at other levels | pursued, stage 14 (E, F: all 21 shapes; the congruences `Δ ≡ η(z)^aη(pz)^a (mod p)` for `p + 1 ∣ 24` are S47 stage 1's); the moonshine side is S50's | 14, S50 |
| S41, S48 stage 10 | poles count cycles at every rung of T | pursued (`ρ = 2, 3, 4` against the means `0, 1, 2`, `[script]`) | stage 3 |
| June scan (a side study, 26 Nov 2026) | June carried only `L`-values from point counts and `η(z)²η(11z)²`; S48's machinery is new to the corpus | pursued in the package: provenance (June's analytic ranks, the Fugue audit's coefficients, the `Ω·R` side new) in `docs/batches/S51-package.md` §1 | 16 |
| S43 `span_fourCurves_eq_hodgeClasses_hodgeI` | the integral statement at every rung of T, not only over `ℚ` | pursued: `integralHodgeConjectureFor_prod`, for every product of two elliptic curves | stage 5(a) |
| Proposal: rank 0 from `L(E, 1) ≠ 0` and Kolyvagin | out of scope: it hides modularity and the Heegner-point inputs behind one citation, for no gain over 2-descent | out of scope (reason given) | — |
| Proposal: prove `η(z)²η(11z)²` is the newform | already done (`LevelEleven.exists_newform`) | done earlier | — |
| Scan: TauCeti's eta-quotient criterion | S48's hand proof of `etaQuot11_smul` is an instance; the invariance at every prime level is a corollary | pursued (`etaQuot11_smul_of_criterion`, `etaRoot_smul`) | stage 6 |
| Scan: TauCeti's Fricke functional equation at level `N` | `w = −1 ⇒ L(f, 1) = 0` is a corollary at every level; S36's `ElevenFunctionalEquation` is an instance | pursued: `BirchSwinnertonDyer/AnalyticRank37.lean` uses TauCeti's Fricke sign and parity theorems | 11 |
| Scan: the descent bound needs `v(disc f) ≤ 1` | it fails at 11 for 11a1, and at 2 for every curve with good reduction at 2 (all four rungs); local images at bad primes are needed | construction sheet. Corrected in 9(a): at 2 the norm condition does the work of the unramified part for every curve `y² + y = …` (the cubic is Eisenstein at 2), so only the final cut needs a local image, and at 37a1 the real place makes it | CS-R1, 4, 9 |
| Scan (stage 0(a), 26 Nov 2026): no Néron–Severi group or Picard number found in Mathlib, TauCeti (pin and `main`) or AxiomMath | T0–T2 rest on our own classes (S43, S47 `endoGraph`, S48 stage 10) | pursued in our coordinates: `hodgeClasses` of `E × E′` is the Néron–Severi lattice, `ρ` its rank (stages 3, 5); the scan's result unchanged at stage 5(a) | 3, 5 |
| 0(c) F2: `maninConstant` is the leading half of the conclusion | restate as Manin's statement on `Λ_f`; prove `Ω = 5·L(f, 1)` from S36; the S48 account of "four inputs" is corrected | pursued: fixed (`BirchSwinnertonDyer/ManinLattice11.lean`; `docs/batches/S48-package.md` §10) | stage 4(b) |
| 0(c) F3: `rank` is the order half | acceptable for an input about `E(ℚ)`; removed if the descent goes through | pursued: stays an input, said in every summary; the Lean descent is construction sheet CS-R1 | 4; CS-R1 |
| 0(c) F1: `PoincareFormula` not tied to `Z` | tie to the Jacobian locus or restate; the integral minimal class off that locus is claimed non-algebraic (Engel–de Gaay Fortman–Schreieder, claimed) | pursued: fixed in 15(a) (`PoincareFormula g Jac Alg`) | 15(a) |
| 0(c) F4: S43's `Alg` is abstract | wording in every summary: the cycle side is a script fact | pursued: wording in `docs/batches/S51-package.md` §5 (`Alg` is a parameter) | 16 |
| 0(c): missing witnesses (Künneth model, `NoCuspForms` in degree 1, `PoincareFormula g ⊥` false) | add the lemmas | pursued in 15(a): witnesses for items 1 and 5; item 4's degree-1 witness waits on a bridge from `SiegelModularForm (Fin 1)` to Mathlib's `CuspForm` (recorded in `docs/batches/S51-inputs.md`) | 15(a) |
| 0(c): TauCeti's `sha` must be the classical group | read its definition before using the `sha` input again | pursued: it is (stage 4(c)) | stage 4(c) |
| Stage 6: `u_p` is a function on `X₀(p)` with divisor `n_p((0) − (∞))` | the class of `(0) − (∞)` in the Jacobian is killed by `n_p` at every prime. That its order is exactly `n_p` (Ogg) needs that no smaller power of `η(τ)/η(pτ)` is a function with trivial character; S48 has "exactly 5" at 11 through periods | pursued: the Eisenstein vector of the modular symbols has denominator exactly `n_p` at 11, 23, 37, 389 (`eisenstein_split.py`, C); that this denominator is the order of the class is the reading through Abel–Jacobi and Manin–Drinfeld (`[hand]`), and it agrees with Ogg | stage 7 |
| Stage 6 with stage 1: `u_N` is invariant and `dlog u_N = 2πi·(r_N/24)·Ẽ_N dτ` | the integral of `(r_N/24)·Ẽ_N` from `τ` to `γτ` is an integer for `γ ∈ Γ₀(N)`: the homomorphism of the stage 1 row now has its hypothesis in Lean | pursued: `Φ_N` by Dedekind's formula is an integer on 60 elements of `Γ₀(N)` at each of the four levels, additive, `−n_N` on `T` and `+n_N` round the cusp 0, onto `ℤ`, and equal to `r_N(log η(τ) − log η(Nτ))` along three elements at each level (`eisenstein_split.py`, G) | stage 7 |
| Stage 6: the invariance needs `r` even | for odd `r` with `24 ∣ r(N − 1)` the quotient transforms by the quadratic character `(N/d)`: at `N ≡ 1 (mod 24)` the function `η(τ)/η(Nτ)` lives on a double cover of `X₀(N)` | out of scope: no curve of the ladder has `N ≡ 1 (mod 24)` (11, 37, 389, 5077 are `11, 13, 5, 13 mod 24`); recorded | — |
| Stage 6: the statement holds at every `N > 1` | at composite `N` there are more cusps, with orders from TauCeti's `etaQuotientOrder` at each divisor of `N` | out of scope: the ladder has prime conductors | — |
| Stage 6: `Δ(τ)/Δ(Nτ) = u_N^{gcd(N − 1, 12)}` | the root is extracted exactly as far as the cuspidal index allows: `gcd(N − 1, 12)` is the denominator of `(N − 1)/12`'s complement, the same arithmetic as stage 1 | pursued (both functions are in the file; `etaRootExponent_eq_two_mul_den`) | stage 6 |
| Stage 5(d): `E` over `K = 𝔽_p(E)` has rank 2, with the points `1` and `(π − m)/n` | over a function field the rank-2 rung of the point ladder is a theorem with explicit independent points, and they are cycles (graphs) on `E × E`: the two ladders are one ladder there. Yun–Zhang's higher derivatives live in the same world | pursued in 12(D): BSD at ranks 0, 2, 4 over `𝔽_q(E)` from the Euler product (Tate and Milne's theorem, reproduced) | 12(D) |
| Stage 5(d): `#Br = [End : ℤ[π]]²` | the twin of `Ш` is computable here and is a square for a visible reason; over `ℚ` no such description of `Ш` exists. At 11a1 the index is 1 at the seven primes tried: the reduction has the smallest endomorphism ring | out of scope: a statement about reductions of 11a1, not about the ladder; recorded | — |
| Stage 5(d): the leading coefficient is `(4p − a²)/p = #Br·|disc NS|/p` | the regulator of the constant curve over `𝔽_p(E)` is `|disc End|` up to powers of `log p`: on this rung the regulator of points is the discriminant of cycles, literally | pursued (stated in the entry); the source's exact normalisation when the source is read | stage 5(d) |
| Stage 5(c): `ρ(E × E) = 4` iff `τ` is quadratic | the top rung is a countable set of points of the upper half-plane (the CM points); the generic point has `ρ = 3`. On the point ladder nothing like it is known: no description of where the rank jumps | pursued (recorded; a contrast for the package) | stage 5(c); 16 |
| Stage 5(c): the discriminant at `ρ = 4` is `B² − 4AC` | the cycle ladder's top "volume" is the discriminant of the CM order; class numbers of imaginary quadratic fields count the curves with a given lattice (S48's Heegner points are those curves' images) | out of scope: the Heegner side is S48's; nothing new here | — |
| Stage 5(c): conjugation is `Γ_α ↦ Γ_ᾱ` | the classes fixed by conjugation are the fibres and `D_α` with `α` real (`b = 0`): on `E_i × E_i`, rank 3. The Lean statement is about the real structure; that the action of `Gal(ℚ(i)/ℚ)` on divisor classes is this involution is the classical fact (`[hand]`) | pursued (stated in the entry) | stage 5(c) |
| Stage 5(c): the sign on `e₁₂, e₃₄` is minus the push-forward | conjugation reverses the orientation of complex curves, and the Tate twist restores it: the first place in S51 where the twist `ℤ(1)` is visible in coordinates | pursued (explained in the entry; `docs/DICTIONARY.md` §12 in stage 16) | stage 5(c); 16 |
| Stage 5(b): `deg α·Im τ′ = |α|²·Im τ` | `(Hom(E, E′), deg)` is a positive definite lattice of rank `≤ 2` in `ℂ`; its theta series `Σ q^{deg α}` is the generating series of the graph classes (S48 stage 4 at `E_i`: `θ·[E × 0] + θ′·[0 × E]`) | out of scope: S48 has the series at `E_i`; the general statement adds nothing on the ladder | — |
| Stage 5(b): signature `(1, ρ − 1)` | on the point side the height pairing is positive definite, so the regulator is positive; here the determinant has sign `(−1)^{ρ−1}`. The two "volumes" of the ladders have fixed signs for the same reason, positivity of a degree | pursued (stated in the entry and the ladder line) | stage 5(b) |
| Stage 5(b): the determinant at `ρ = 3` is `2·deg α₀` | at `ρ = 4` it is minus the discriminant of the order `End`, `−4` for `ℤ[i]`; for a general pair with complex multiplication it is the discriminant of the norm form on `Hom` | pursued for `E × E` (`det_gram_quadratic`: `B² − 4AC` on `ℤ·1 ⊕ ℤ·Aτ`, which is all of `End` when `gcd(A, B, C) = 1`, not proved) | stage 5(c) |
| Stage 5(a): the Hodge classes are `ℤ² ⊕ Hom(E, E′)` over `ℤ`, by `α ↦ D_α` | the intersection form is `U ⊕ (Hom, −2·deg)`; the Gram determinants of the ladder | pursued (`inter_decomp`, `det_gram_fibres`, `det_gram_graph`, `det_gram_fourCurves`) | stage 5(b) |
| Stage 5(a): `rank Hom ≤ 2` by `α ↦ (a, b)` | `Hom(E, E′)` is a lattice in `ℂ` (the numbers `α = a + bτ′`): `ρ = 4` iff the two curves are isogenous with complex multiplication. For `E = E′`, TauCeti's `ellipticHodgeEndomorphisms` says `End ⊗ ℚ` is `ℚ` unless `τ` is quadratic: so `ρ(E × E) = 4` iff `τ` is imaginary quadratic, for every `τ` | pursued (`finrank_hodgeClasses_self_eq_four_iff`; the bridge `mem_ellipticHodgeEndomorphisms_of_mem_homLattice`) | stage 5(c) |
| Stage 5(a): the model is `Λ²ℤ⁴` with one `(2,0)`-line | the same structure for any abelian surface (S42's `k3HodgeStructure`), so `ρ ≤ 4` and the Hodge classes are `Ω^⊥ ∩ Λ²ℤ⁴`: for a simple abelian surface the count is by the endomorphism algebra, not by `Hom` of factors | out of scope: the ladder is products of elliptic curves; S48 stage 10 has `J₀(23)` (`ρ = 2`) by script | — |
| Stage 5(a): `D_α` is linear in `α` and `Γ_α = [E × 0] + deg α·[0 × E′] + D_α` | the Hecke cycles `T_n = Σ_{deg α = n} Γ_α` of S48 stage 4 make sense on any `E × E′`; their classes are `r(n)·([E × 0] + n·[0 × E′])` whenever `α ↦ −α` preserves the set | out of scope: S48 has it at `E_i`; nothing on the ladder needs it | — |
| Stage 5(a): the lattices are `ℤ + τℤ`, with `τ` explicit | the curves of the point ladder (11a1, 37a1) have no closed-form `τ`; the Lean ladder is on pairs with the same `Hom` ranks (`E_i`, `E_{√2 i}`, `t² = √2`), and stage 3's script has the ranks for the curves themselves | pursued (stated in the entry); the package says which pairs are which | stage 5(a); 16 |
| Stage 4(c): TauCeti has `0 → E/2 → Sel₂ → Ш[2] → 0` and the comparison with the explicit `Sel₂` | a Lean theorem "explicit `Sel₂` trivial ⇒ rank 0 and `Ш[2] = 0`" is a composition of TauCeti's results; the script's `Sel₂ = 1` would then become Lean given the one local statement at 2 | pursued: the composition is in Lean as `ShaTwo.sha_torsionBy_two_eq_bot`, with the identity `card_selmerGroup₂_eq` (9(e)(i)); done at 389a1 and 5077a1. Done at 37a1 too, through the tower `ℚ → ℚ_∞ → ℝ` (9(e)(ii)). At 11a1 it is the last mile of CS-R1, whose open piece is the explicit bound | CS-R1, 9(c), 9(e)(i), 9(e)(ii) |
| Stage 4(c): TauCeti has Vélu's quotient and rank invariance along a map | `rank 11a1 = rank 11a3` in Lean needs only the instance "the quotient of 11a3 by `⟨(0, 0)⟩` is 11a1" (`eq_veluCurve_of_equation`) | construction sheet CS-R1: for 11a1 an isogeny would only move the same missing local image at 2; the ranks at 37, 389, 5077 were proved directly | CS-R1 |
| Stage 4(c): TauCeti states the quotient `Ω·R·#Ш·∏c_p/#T²` along an isogeny | at level 11 the three curves 11a1, 11a2, 11a3 have different `Ω`, `c₁₁`, `#T` and the same quotient: the point-side twin of stage 3's "same `L`-function, different lattice" | pursued: `Ω(11a3) = 5·Ω(11a1) = 25·Ω(11a2)` to `10⁻²⁵`; `Δ = −11⁵, −11, −11` with split reduction, so `c₁₁ = 5, 1, 1`; points of order 5 on 11a1 and 11a3. `Ω·c₁₁/#T² = 0.25384…` three times, equal to `L(E, 1)` (`eisenstein_split.py`, F). That 11a2 has no point of order 5 is LMFDB's value (`[memory]`) | stage 7 |
| Stage 4(c): Miller's theorem covers 37a1 and stops at rank 1 | at rung 1 the formula is a theorem of the literature; at rungs 2 and 3 not even the rationality of the analytic `Ш` is known. The package says so, and a `sha` input for 37a1 can cite Miller | pursued: stage 11 gives the analytic half for 37a1 under modularity; beyond rank 1 Miller's method does not apply (package §3) | 11, 16 |
| Stage 4(c): Miller treats 11a at `p = 5` through Mazur's Eisenstein ideal | 5 is the prime where `E[p]` is reducible: the prime of the eta quotient is the one the general method cannot reach | pursued: modulo 5 the eigenvectors of 11a1 are the boundary and the two Eisenstein classes (`φ⁺ ≡ 2δ`, `(φ⁺ − 2δ)/5 ≡ 3·log`, `φ⁻ ≡ Φ₁₁`; `eisenstein_split.py`, I). `H¹(X₀(11), ℤ/5)`, which is `E[5]` up to duality (`[hand]`), is spanned by the cuspidal and the Shimura class: reducible, with both pieces explicit | stage 7 |
| Stage 4(c): the scan of 0(a) missed a whole directory | searching by name is not a scan; later stages list the directories of `EllipticCurve/`, `ModularForms/`, `Geometry/Hodge/` before any Lean | pursued (done here for `EllipticCurve/`); the others at stages 5 and 6 | stage 4(c); 5, 6 |
| Stage 4(b): the 5 in `Ω = 5·L(f, 1)` is the index of the path `0 → i∞` among closed paths | at a prime level `p` and rank 0, `L(E, 1)/Ω` has denominator dividing `n_p` for the same reason (Manin–Drinfeld); the exact values by modular symbols | pursued: `L(E, 1)/Ω = 1/5` at 11a1 and `1/3` at 37b1, denominators `n_p`; 0 at 37a1 and 389a1 (`eisenstein_split.py`, E, with the numerical check F). The mechanism: on the Eisenstein curve `φ⁺ ≡ φ⁺(∞)·δ (mod n_p)`, so `n_p` divides every closed real period and not the path from 0 to `i∞` (I) | stage 7 |
| Stage 4(b): the input compares one real number with a lattice | the full statement is an equality of lattices; it needs the period lattice of a Weierstrass curve | out of scope: TauCeti has `realPeriod`, and at 11a1, with one real component, the real period is all the formula uses | — |
| Stage 4(b): with two real components `Ω` is twice the least positive real period | the lattice form of the Manin input at 37a1, 389a1, 5077a1 (`Δ > 0`) needs the factor 2 (stage 2: `Ω = 2π/AGM` over both components) | out of scope for S51: no Manin input was stated at 37 (stage 11 uses modularity only); the `Δ < 0` restriction is now in `BirchSwinnertonDyer/ManinLattice11.lean`'s header (15(b)) | 15(b) |
| Stage 4(b): the new input is equivalent, given the proved lemmas, to the old equation | any true sufficient input about one real number is; the independent review should judge whether the statement is now Manin's | pursued in 15(b): rechecked and recorded (`BirchSwinnertonDyer/ManinLattice11.lean` header; `docs/batches/S51-inputs.md` row 7′) | 15(b) |
| Stage 4(a): `Sel₂ = 1` for 11a3 | `Ш[2] = 0` for 11a3 and, the isogeny having odd degree, for 11a1: the 2-part of the `sha` input of S48 is checked by an exact script | pursued (recorded in `docs/batches/S51-inputs.md`, input 9) | stage 4(a); 4(c) |
| Stage 4(a): the three levels 8, 2, 1 | TauCeti's bound uses the first level only; the norm condition is in its definition of `Sel₂` but not in its count. A count of the norm kernel of `A(S, 2)` would give rank `≤ 1` in Lean for 11a3 with no local analysis | out of scope: rank `≤ 1` does not remove the `rank` input, and it needs the `S ≠ ∅` count and the field of discriminant `−44` for no gain here; recorded in CS-R1 as the first half of the Lean route | CS-R1 |
| Stage 4(a): the local statement at 2 is the one missing piece | the same for 37a1, 389a1, 5077a1 (all have good reduction at 2, so `2 ∈ S`); for the totally real cubic fields (37a1: discriminant 148) the real places help as well | pursued: at 37a1 no local statement at 2 is needed (9(a)). The norm removes 2 from `S`, and the real place makes the last cut. For 389a1 and 5077a1 the same question is 9(d) | 9(a); 9(d) |
| Stage 4(a): the image of `E(ℚ₂)` is `{1, [5 − θ]}`, generated by a point of the kernel of reduction | the local image at a good prime above 2 comes from the formal group: `E₁(ℚ₂)/2E₁(ℚ₂)` has order 2; a proof for every curve with good reduction at 2 would settle the local statement once | construction sheet CS-R1 ("what to read": Schaefer–Stoll §5; Silverman IV, VII) | CS-R1 |
| Stage 3: `det Gram(h, v, Γ_f) = 2·deg f` | isogenous curves have the same `L`-function and different lattices (2 for 11a1 × 11a1, 10 for 11a3 × 11a1). The pole sees the rank; the lattice sees the degree. On the point side the same happens: `Ω`, `c_p`, `#T` change under isogeny and `L(E, 1)` does not | pursued (`det_gram_graph`: `2·deg α` for every graph; `det_gram_five = 10`) | stage 5(b) |
| Stage 3: a leading coefficient at the pole | the twin of the Birch–Swinnerton-Dyer formula on the cycle side is the Artin–Tate formula: over `𝔽_p`, the leading coefficient of the zeta function of `E × E` at the pole is `#Br·|disc NS|/p`, and here `(4p − a_p²) = #Br·|disc End|`, so `#Br = [End : ℤ[π]]²` (`[hand]`; the formula's statement is `[memory]`). `Br` is the twin of `Ш`. Over `ℚ` the residue is a Petersson norm (S48 8(a)) | pursued over `𝔽_p` (`artin_tate_products.py`, stage 5(d)); over `ℚ` the residue as a Petersson norm is not pursued (out of scope: S48 8(a) has `(f, f)` to 25 digits, and no leading-coefficient formula at the pole over `ℚ` is on the ladder) | stage 5(d) |
| Stage 3: conjugation acts on the four curves by `Γ_i ↦ 2h + 2v − Γ_i` | `NS(E_i × E_i) = 1³ ⊕ χ_{−4}` as a Galois module, so `L(NS, s) = ζ(s)³·L(χ_{−4}, s)`: an Artin `L`-function of S42's kind counts the cycles field by field | pursued: `[script]` in stage 3, `[Lean]` in 5(c) (`conjClass_classGraphI`, `finrank_fixedHodge`, `fixedHodge_eq_span`) | stage 3; 5(c) |
| Stage 3: the means converge like `1/√π(X)` | they are statistical shadows of the pole. An exact statement needs the `L`-function itself (S41's pole counts), not a mean | out of scope: S41 has the pole orders in Lean for `ζ` and Dirichlet factors; `L(E ⊗ E′, s)` for two modular curves is not in any library (scan 0(a)) | — |
| Stage 3: the kernel of 11a3 → 11a1 is the rational 5-torsion `⟨(0, 0)⟩` | the fives of level 11 again (S48: three fives); on `X₁(11) → X₀(11)` the kernel should be cuspidal (`[memory]`) | pursued on `X₀(11)`: the class of `(0) − (∞)` has order exactly 5 (`eisenstein_split.py`, C) and `#E(ℚ)_tors = 5` (S48, `[Lean]`), so the rational torsion of 11a1 is the cuspidal group. On `X₁(11)` = 11a3, that `⟨(0, 0)⟩` is the group of rational cusps stays `[memory]`; `(0, 0)` has order 5 (F) | stage 7 |
| Stage 2: each basis is saturated | with `rank E(ℚ) = r` it is a basis of `E(ℚ)`; the rank is the missing half (lower bound by independence, upper bound by descent) | lower bound: pursued for 389a1 (`linearIndependent_points389`, `[Lean]`, stage 8(a)), 37a1 is TauCeti's, 5077a1 in 8(b) (`linearIndependent_points5077`, for LMFDB's generators `(−2, 3), (−1, 3), (0, 2)`; stage 2's saturated basis is `(−3, 0), (−1, 3), (0, 2)`, and `(−2, 3) = (−3, 0) − 2(−1, 3) − 2(0, 2)`, so the two triples generate the same group, `[script]`). The basis of stage 2 for 389a1 was `(−1, 1), (0, 0)`: the same two points. Upper bound: stage 9 | stage 8(a), 8(b); 9 |
| Stage 2: for `|Δ| = N` prime the height is `h` plus a real series | explicit bounds `m/3 ≤ ĥ − h ≤ M/3` on each curve: a point with `h > −m/3` is not torsion. Compare with TauCeti's proof that `(0, 0)` on 37a1 has infinite order | compared, and not pursued in Lean: TauCeti's proof and ours use reduction at two primes, with no heights (`torsion_curve37a1_eq_bot`, `torsion_curve389a1_eq_bot`, `torsion_curve5077a1_eq_bot`: every non-zero point has infinite order). The height bounds stay `[script]` (stage 2); in Lean they would need TauCeti's `CanonicalHeight/` at these curves, and nothing in S51 needs them | stage 8(b) |
| Stage 2: the least height of a non-zero point is `0.0511`, `0.3270`, `0.6682` | "no points of small height" is the ingredient that, with Gross–Zagier, forces `L′(E, 1) = 0` at 5077 (Buhler–Gross–Zagier); it is certified here, the Gross–Zagier half is a named input if used | pursued: recorded in stage 2's entry and the package's rung table | 2, 16 |
| Stage 2: the two sides agree to `10⁻³⁷` | the analytic order of `Ш` is 1 to that precision at every rung; at rank `≥ 2` this is consistency only (plan §5), and no theorem here takes `R` as an input | pursued (recorded); the package says so | stage 2, 16 |
| Stage 2: `w = a_N` at prime level | the sign statement of CS-R2 (Gross–Kudla for three equal forms) rests on it; now `[script]` | construction sheet | CS-R2, 12 |
| Stage 2: at 11a1 the height has a term at 11 (`Δ = −11⁵`, `c₁₁ = 5`) | the series of stage 2 does not apply; the term at 11 is the Tate-parameter height of S48 stage 9 | out of scope: rank 0, no height enters the formula at 11a1; the twists of S48 8(a) used Gross–Zagier's own heights | — |
| Stage 2: `Ω = 2π/AGM(√(e₁ − e₃), √(e₁ − e₂))` when `Δ > 0` | the real period is a theta constant (Gauss); a bridge to the theta side of the corpus | out of scope for S51: no curve with `Δ > 0` needed a period in Lean; recorded under Leads | Leads |
| 0(b): Tate's conjecture counts classes over the base field | every rung of T names its field: `E_i × E_i` has `ρ = 3` and a simple pole over `ℚ`, `ρ = 4` and a double pole over `ℚ(i)` | pursued in stage 3 (`[script]`: 3 over `ℚ`, 4 over `ℚ(i)`, with the Galois action on the four curves); Lean in stage 5 | stage 3; 5 |
| 0(b): Rouse–Webb: no prime level has `M₂` spanned by eta quotients | E5 is answered by the source: only `S₂(Γ₀(11))` on the ladder; at 37, 389, 5077 no weight-2 eta quotient exists. The rank-`≥ 1` newforms are not eta quotients, which is why CS-L37 needs theta series or modular symbols | pursued, stage 14 (`eta_span.py` B, D: asserted by enumeration) | 14; CS-L37, 11 |
| 0(b): the Gross–Kudla sign for `f = g = h` at prime level is the root number | the cycle case is the odd rungs (37, 5077) and its conjectured height is 0; the diagonal cycle with three equal forms does not see rank 2 | construction sheet | CS-R2, 12 |
| 0(b): Cremona's series for `L^{(r)}(1)` assumes order `≥ r` | the series proves nothing about the lower derivatives: exact vanishing at 389 by modular symbols; at 5077, `L′(1) = 0` is Gross–Zagier with a torsion trace, a named input if used | pursued: exact `L(E, 1)/Ω` by modular symbols (7), odd order at 37 under modularity (11) | 7, 11 |
| 0(b): local images have sizes `#E(ℚ_ℓ)[2]`, `2·#E(ℚ₂)[2]`, `#E(ℝ)[2]/2` | the script of stage 4 can check its computed images against these sizes at 2, 11 and `∞` | pursued in 4(a): the image of `E(ℚ₂)` for 11a3 computed by script; its Lean form is CS-R1 | 4(a); CS-R1 |
| 0(b): rank = analytic rank and `Ш` finite at rank `≤ 1` needs three theorems | the `sha` input of S48 names one fact about one curve; its source for the exact order is still `[memory]` | pursued: `[source, P]`, Miller Thm 1.2 (stage 4(c)) | stage 4(c) |
| 0(b): "exactly 3" at 5077a1 is numerical | the package says so wherever the analytic rank of 5077a1 is quoted | pursued: the algebraic rank is exactly 3 in Lean (9(d)(iii)); the analytic order 3 stays numerical (`rank_ladder_heights.py`) | 9(d)(iii) |
| 0(b): the CM count `C(n, k)²` and the value 2 of the mean over `ℚ(i)` are `[hand]` | assert both by script | the mean: pursued (2.001 over the split primes below `10⁵`, `[script]`); the count: pursued in 10(a) (`C(n, k)²` for `E_i`, `n ≤ 12`, `codim2_powers.py`, `[script]`) | stage 3; 10(a) |
| Stage 1: the constant term of `θ log u_N` is `−n_N` at every `N` | it is the order of `u_p` at `∞` once `u_p` is a function on `X₀(p)`; the Fricke involution moves it to the cusp 0; the divisor is `n_p((0) − (∞))` | pursued: the order at `∞` is `−n_N` by the criterion too (`orderAtInfty_etaRoot`), and `n_N` at the cusp 0 | stage 6 |
| Stage 1: `dlog u_N` has integer residues | its periods over `Γ₀(N)` lie in `2πi·ℤ`: `γ ↦ (r_N/24)·∫_z^{γz} Ẽ_N dz` is a homomorphism `Γ₀(N) → ℤ` (Dedekind–Rademacher, `[memory]`); modulo `n_p` it is the Eisenstein class | pursued: the homomorphism (G); modulo `n_p`, on the closed Manin symbols, it satisfies the Manin relations, is odd, and `T_q = q + 1` for `q = 2, 3, 5, 7` at 11, 23, 37, 389 (`eisenstein_split.py`, H). It is one of two Eisenstein classes; the other is the discrete logarithm | stage 7 |
| Stage 1: the coefficients of `θ log u_p` are `−r_p·σ*_p(n)` | the Eisenstein congruence at every rung: a newform of level `p` congruent to `σ*_p` modulo a prime over `n_p` (Mazur, `[memory]`); S35 proved it at 11, where `dim S₂ = 1` | pursued: `det(3 − T₂)` on `S₂(Γ₀(p))` is 5, 11, 15, 1135540588000 at 11, 23, 37, 389, each divisible by `n_p` (`eisenstein_split.py`, D). The congruent form is 11a1 at 11; a form over `ℚ(√5)` at 23; 37b1 at 37 (`a₂ = 0 ≡ 3`); at 389 a form off the curve (`3 − a₂(389a1) = 5`, and 97 divides the cofactor) | stage 7 |
| Stage 1 with TauCeti's `isCompl_span_correctedE2_cuspFormSubmodule` | at every prime level, `M₂(Γ₀(p)) = ℂ·dlog u_p ⊕ S₂(Γ₀(p))`: the one form that is not a cusp form is the `dlog` of the eta quotient | pursued (stated in the stage 1 entry; both halves `[Lean]`) | stage 1 |
| Stage 1 holds at every `N`, not only primes | composite levels have more cusps and more units; the orders are TauCeti's `etaQuotientOrder` | out of scope: every curve on the ladder has prime conductor | — |
| Stage 1: `r_N` is twice the denominator of `(N − 1)/12`, `n_N` its numerator | as 691 is the numerator of `B₁₂/24`, `n_N` is the numerator of the constant term of the Eisenstein series normalised to integer higher coefficients: the modulus of the congruence is read off the constant term | pursued at 11 (`eta_arrow_eleven`, with S35); at the other rungs it is the congruence row above | stage 1, 7 |
| Stage 7: `T_q v_log = (q + 1)·v_log + (q − 1)·log q·δ (mod n_p)` | on the even symbols modulo `n_p` the Eisenstein eigenvalue has a Jordan block, so an even eigenvector congruent to Eisenstein is congruent to the boundary: the reason for the `n_p` in the denominator of `L(E, 1)/Ω` on the Eisenstein curve. `(q − 1)·log q` is Mazur's invariant of `T_q − q − 1` in the Eisenstein ideal modulo its square, and `q` is a good prime when it is not zero (`[memory]`; `t₇ = 0` at 37) | pursued: asserted at `q = 2, 3, 5, 7` and four levels; the general statement is Mazur's and is not proved here | stage 7 |
| Stage 7: two Eisenstein classes modulo `n_p`, the cuspidal one (odd) and the Shimura one (even) | they pair: the Weil pairing of the cuspidal and the Shimura subgroups of `J₀(p)` (Merel 1996, `[memory]`); on the symbols it is the cup product modulo `n_p` | out of scope for S51: S48's cup product on symbols carries a factor 6, not a unit at `n₃₇ = 3`, and no later stage uses the pairing; recorded | Leads |
| Stage 7: at 37 the Eisenstein curve is 37b1, with `L(E, 1)/Ω = 1/3` | the class of order 3 that stage 6 placed elsewhere in the Jacobian is on 37b1; the rung 37a1 is the factor of `J₀(37)` without the cusp. For 37b1 the formula reads `1/3 = c₃₇·#Ш/#T²` with `#T = c₃₇ = 3` (`[memory]`, LMFDB) | pursued: `[script]` for `L/Ω` and the two congruences (I); the torsion and Tamagawa number of 37b1 are not computed here | stage 7 |
| Stage 7: `L(389a1, 1)/Ω = 0` exactly, with sign `+1` | the order of vanishing is even and at least 2; that it is exactly 2 is numerical (stage 2). At rank 2 the path from 0 to `i∞` pairs to zero with the curve and carries no information about it: CS-R2 asks what replaces it | construction sheet | CS-R2, 12 |
| Stage 7: `Φ_N` modulo `r_N` is the multiplier of `η(τ)/η(Nτ)` on `Γ₀(N)` | TauCeti has the multiplier of `η` by Dedekind sums (`etaMultiplier_of_c_pos`), so `Φ_N` modulo `r_N` is within reach of Lean; the integer itself needs a continuous logarithm of `η` | out of scope for S51: no later stage uses it; recorded | Leads |
| Stage 7: the Eisenstein prime 97 at 389 lies off the curve | which simple factor of `J₀(389)` carries it (dimensions 1, 2, 3, 6, 20, `[memory]`) needs the factorisation of a polynomial of degree 32 | out of scope for S51: the ladder needs only that it is not on 389a1, which is asserted; recorded | Leads |
| Stage 8(a): relations among integral points reduce modulo every good prime (`sum_zsmul_some_zmod_eq_zero`) | the lemma is general (any curve over `ℤ`, any finite family of integral points): it gives 5077a1 with three functionals, and any further rung | pursued (`linearIndependent_points5077`) | stage 8(b) |
| Stage 8(a): the parity functional is the map `E(𝔽_p) → E(𝔽_p)/2E(𝔽_p)` | this is the local condition of the 2-descent at a good odd prime, read from below: stage 8 shows the image of `E(ℚ)/2E(ℚ)` in `∏E(𝔽_p)/2` has dimension at least `r`; the descent bounds the Selmer group from above. The two meet when the Selmer group has dimension `r` (no 2-torsion, `Ш[2] = 0`) | pursued: they meet at 37a1, where `Sel₂` has dimension 1 = `r`: by script in 9(a), in Lean in 9(c) (`card_selmerGroup₂_curve37Model_eq_two`); 389a1 and 5077a1 in 9(d) | 9(a); 9(c); 9(d) |
| Stage 8(a) with stage 7: at 389 both sides of the rank statement are bounded below by 2 | `2 ≤ rank E(ℚ)` is `[Lean]`; `L(E, 1) = 0` exactly with sign `+1`, so order of vanishing `≥ 2`, is `[script]`. Neither equality is proved: rank `≤ 2` needs descent (stage 9), order `≤ 2` needs `L″(E, 1) ≠ 0`, which is numerical (stage 2) | recorded; the two upper bounds are stage 9 and stage 11 | 9, 11 |
| Stage 8(a): `E(ℚ)` torsion-free for 389a1, by counts modulo 2 and 7 | with rank exactly 2 this is `E(ℚ) ≅ ℤ²`; and it is the Lean form of stage 7's statement that the cusp class of order 97 does not land on the curve | pursued in 9(d)(ii): `E(ℚ) ≅ ℤ²` | 9(d)(ii) |
| Stage 8(b): three parity functionals of full rank for `(−2, 3), (−1, 3), (0, 2)`, each the map to `E(𝔽_p)/2` | the three points are independent in `E(ℚ)/2E(ℚ)`, so the group they generate has odd index in `E(ℚ)`: saturation at 2, from below. For the triple of index 2 the functionals span a plane, and `(−3, 0) + (−2, 3) = 2·(1, −1)` | pursued by script (`rank_lower_certificates.py`, E; 20 primes below 200). In Lean only independence over `ℤ` is stated; index 1 (stage 2, by heights) is `[script]` | stage 8(b) |
| Stage 8(b): `#T = 1` at the three rungs of positive rank, in Lean | the torsion factor of the formula at 37a1, 389a1, 5077a1 was a `[script]` value in stage 2 and is now a theorem; with stage 7, the cusp classes of order 3, 97 (and 423 at 5077, not computed) are not on these curves | recorded; for the package | 16 |
| Stage 8(b): 37a1 torsion-free with rank at least 1 | with the upper bound, `E(ℚ) ≅ ℤ`, generated by `(0, 0)` once saturation is known | pursued: `E(ℚ) ≅ ℤ` in Lean (9(c), `nonempty_addEquiv_int_point_curve37a1`). By script `Sel₂ = μ(⟨(0, 0)⟩)` (9(a)); in Lean, `(0, 1/2) ∉ 2E(ℚ)` and `E(ℚ)/2E(ℚ) = {0, [(0, 1/2)]}` on the model (9(e)(ii)), so the index of `⟨(0, 0)⟩` in `E(ℚ) ≅ ℤ` is odd. That `(0, 0)` generates `E(ℚ)`, not only `E(ℚ)/2E(ℚ)`, needs saturation at odd primes, hence heights (stage 2) | 9(a); 9(c); 9(e) |
| Stage 9(a): `v₂(N α) = v_𝔭(α)` when `𝔭` is the only prime above 2 and has degree 1 | a class of square norm is even at `𝔭`, so 2 leaves `S` with no local analysis, for every curve `y² + y = x³ + a₂x² + a₄x + a₆` (the cubic in `θ = 2x` is Eisenstein at 2). In Lean it is one lemma about the ideals of `𝓞_K` | pursued: `padicValRat_norm_eq_neg_toAdd_valuationOfNeZero` and `two_dvd_toAdd_valuationOfNeZero_of_isSquare` (`[Lean]`, any Dedekind domain), with the field of 148 in `Cubic148.two_dvd_toAdd_valuationOfNeZero_of_isSquare` | 9(b) |
| Stage 9(a): the levels 16, 8, 4, 2 at 37a1 | TauCeti's count reaches `2·#Sel₂ ≤ #A(∅, 2) = 8`, rank `≤ 2`. The cut by `θ − 1` (norm 1, negative at the smallest root) halves it again. Only two classes are named, `−1` and `θ − 1`: `#A(∅, 2)` comes from Dirichlet and the class number, with no fundamental units | pursued: exactly this in Lean (9(c), `card_selmerGroup₂_curve37Model_le_two`); the units `θ − 1` and its inverse `θ² + θ − 3` are the only explicit elements | 9(c) |
| Stage 9(a): the real place cuts at 37a1 and not at 11a3 | with three real roots `E(ℝ)` has two components, and the sign at the smallest root is a condition beyond the norm. With one real root the norm implies it, so at rank 0 with `Δ < 0` the last cut must come from a finite place | pursued (CS-R1 updated) | CS-R1 |
| Stage 9(a): the signs of `−1`, `θ − 1`, `θ² − 3` are independent over `𝔽₂` | `U/U² → {±1}³` is an isomorphism: `K` has units of every signature, so its narrow class number is 1 (`[hand]`). The three real conditions of the descent see the whole unit group | pursued (asserted, E); the Lean route of 9(c) needs only the sign of `θ − 1` | 9(a) |
| Stage 9(a): `Sel₂(37a1) = μ(⟨(0, 0)⟩)` | `Ш(37a1)[2] = 0`. With Miller's theorem (`[source, P]`, stage 4(c)) all of `Ш` is trivial. In Lean, `Ш[2] = 0` follows from TauCeti's exact sequence once `#Sel₂ ≤ 2` | `#Sel₂ = 2` is in Lean (9(c)); the sequence is assembled in Lean (9(e)(i)); `Ш(37a1)[2] = 0` in Lean (9(e)(ii)). The rest of `Ш(37a1)` is the Gross–Zagier–Kolyvagin bound (`[source, P]`), out of Lean's reach in S51 (CS-L37 records the analytic side) | 9(c); 9(e)(i); 9(e)(ii); CS-L37 |
| Stage 9(a): the image of `E(ℚ₂)` is `{1, [θ² − 3]}` | consistency only: the global class satisfies the condition at 2 because it is the image of a global point. The bound never uses the condition at 2 | pursued (asserted, I) | 9(a) |
| Stage 9(a): `(θ)` is the prime above 2, and `Cubic148` has `eq_span_generator_of_absNorm_eq_two` | "every prime containing 2 is `(θ)`" follows from `θ³ = 4θ − 2 ∈ (2)` and the maximality of `(θ)`. The parity lemma of 9(b) needs exactly this and `absNorm (θ) = 2` | pursued: `Cubic148.eq_span_generator_of_two_mem`, `absNorm_span_generator` (`[Lean]`) | 9(b) |
| Stage 9(b): the parity lemma is stated for any Dedekind domain `B` with fraction field finite over `ℚ` | it applies to TauCeti's factor ring `integralClosure (𝓞 ℚ) (𝕃 p)` once `w = (θ)` and the oddness of norms are carried from `𝓞 K` along `IsIntegralClosure.equiv` | pursued (9(c), `two_dvd_of_mem_primesAbove_curve37Model`). The isomorphism is taken over `ℤ`: over `𝓞 ℚ` the two `𝓞 ℚ`-algebra structures on `𝕃 p` (TauCeti's, through `AdjoinRoot`, and Mathlib's, through `𝓞 K`) are equal but not reducibly so, and instance search fails. TauCeti's `tower_bot` makes the factor ring an integral closure of `ℤ` | 9(c) |
| Stage 9(b): the hypotheses are `w = (θ)` with `v₂(N θ) = 1` and odd norms outside `w` | at 389a1 the cubic `θ³ + 2θ² − 8θ + 2` has `N(θ) = −2`, so `θ` is the generator; at 5077a1, `θ³ − 28θ + 50` has `N(θ) = −50`, so `(θ)` is not prime, but `N(θ − 2) = −f(2) = −2` and `θ − 2` generates the prime above 2 (`[hand]`; asserted in 9(d)). At 11a3, `N(β) = −2` | pursued: asserted in 9(d)(i), block C (`2 = η·π³` with `η` a unit, `v_{𝔭₂} = v₂ ∘ N` on a box); the Lean use is 9(d)(ii); 11a3 is CS-R1 | 9(d); CS-R1 |
| Stage 9(b): `odd_norm_of_notMem` uses only that every maximal ideal containing 2 is `𝔭` | the same proof gives: outside the primes above any `p`, norms are prime to `p`. With several primes above 2 the parity needs the residue degrees (`v₂(N α) = Σ f_w v_w(α)`), and then it is a statement about a sum, not about one valuation | out of scope: the four rungs have a single prime above 2 of degree 1 (Eisenstein); recorded | — |
| Stage 9(c): `rank 37a1 = 1` and `E(ℚ) ≅ ℤ` in Lean | the algebraic half of the rank-1 rung. With `L′(E, 1) ≠ 0` (stage 11, CS-L37) it would be the rank statement of BSD for 37a1; Gross–Zagier and Kolyvagin give it in the literature (`[source, P]`) | pursued in 11: `finrank_le_analyticOrder_37a1` under `Modularity37`; the newform in Lean is CS-L37 | 11; CS-L37 |
| Stage 9(c): the bound is `2·#Sel₂ ≤ #A(∅, 2) = 2^{r+1}·#Cl[2]` once 2 leaves `S` by the norm, so `2^{rank+1} ≤ 2^{r+1}·#Cl[2]` with `r = 2` for a totally real cubic | 389a1 (field discriminant 1556, totally real): if `Cl` has odd order, `rank ≤ 2`, and with stage 8(a) (`rank ≥ 2`, `[Lean]`) **`rank 389a1 = 2` exactly**, with no cut at the real place. 5077a1 (field discriminant 20308, totally real; Eisenstein at 2, so the index is odd): `rank = 3` forces `#Cl[2] ≥ 2`, **so the class number of that field is even** (`[hand]`, both). The rank is read off the 2-rank of a class group | pursued: by script in 9(d)(i). `h(K₁₅₅₆) = 1` (Minkowski `8.77`), so rank 389a1 = 2. `h(K₂₀₃₀₈) = 2` exactly: at most 2 from 804 relations, and even because of the eight point classes. So `#Sel₂(5077a1) ≤ 8` and rank 5077a1 = 3. The Lean half needs the class number and unit rank of these two fields, which TauCeti does not have | 9(d)(i); 9(d)(ii) |
| Stage 9(c): the archimedean cut uses only the smallest root `e` | at 37a1 one sign suffices because `#Sel₂` already meets the lower bound. In general the three real places cut `ker N` by the image of `U/U² → {±1}³`; at 37a1 that image is all of `{±1}³` (stage 9(a)), the narrow class number is 1 | pursued (9(a), asserted) | 9(a) |
| Stage 9(d)(i): `h(K₁₅₅₆) = 1`, `h(K₂₀₃₀₈) = 2`; `rank 389a1 = 2`, `rank 5077a1 = 3`, `Ш[2] = 0` for both (`[script]`, with TauCeti's `selmerGroup₂_le_selmerGroupA` and the parity of 9(b) for `Sel₂ ≤ A(∅, 2) ∩ ker N`) | the algebraic halves of rungs 2 and 3, by the same three cuts as rung 1 less the real one. At rank `≥ 2` there is no Kolyvagin, and these ranks are known by descent, not from `L`. Buhler–Gross–Zagier (1985) prove that the order of vanishing at 5077a1 is 3 and test BSD numerically (`[memory]`, not checked here) | pursued: `rank 389a1 = 2`, `E(ℚ) ≅ ℤ²`, `#Sel₂ = 4` in Lean (9(d)(ii)); `rank 5077a1 = 3`, `E(ℚ) ≅ ℤ³`, `#Sel₂ = 8` in Lean (9(d)(iii)); `Ш[2] = 0` as a statement about TauCeti's `Ш`, done for both in 9(e)(i) (`sha_torsionBy_two_curve389Model`, `sha_torsionBy_two_curve5077Model`); the analytic side for rank `≥ 2` is CS-R2 | 9(d)(ii); 9(d)(iii); 9(e)(i); 12 |
| Stage 9(d)(i): in both fields the units have sign image `±(+,+,+), ±(+,−,−)`, so `h⁺ = 2h` | the real cut fails at rungs 2 and 3. Every norm-one unit class already has the signs that `E(ℝ)` allows, so the real place removes nothing. At rung 1 it removes half. The real place sees the narrow class group, and the narrow class group is where the Selmer rank sits | pursued (asserted, G) | 9(d)(i) |
| Stage 9(d)(i): `dim Sel₂ = 1 + rk₂ Cl⁺(K)` at 37a1, 389a1, 5077a1 (1, 2, 3; `Cl⁺ = 1, ℤ/2, (ℤ/2)²`) | for curves `y² + y = x³ + a₂x² + a₄x + a₆` with prime `Δ` and three real roots, the Selmer rank may be read off the narrow class group of the cubic field. Brumer–Kramer (1977) bound `dim Sel₂` by the 2-rank of the class group of this cubic field (`[source, S]`, from secondary accounts; the exact hypotheses are not checked) | out of scope for S51: stage 12 went to the rank-2 wall by special cycles, not to Selmer statistics; the observation is printed, not asserted (`descent_389_5077.py`). S52 candidate: next batch, not staged | S52 |
| Stage 9(d)(i): the class of `(0, 2)` on 5077a1 is `−2θ`, with `(−2θ) = (𝔭₂²𝔭₅)²` and `[𝔭₅]` of order 2 | the third independent point is invisible to the units. It enters only through the class group, so any Lean proof of rank 5077a1 `≤ 3` must name `𝔭₅`, show `𝔭₅² = (25 − 2θ − θ²)`, and bound `h ≤ 2` (13 primes up to Minkowski's `31.67`) | pursued: `h ≤ 2` in Lean in 9(d)(iii), by ten residue rows rather than the 13-prime closure. `[Q]² = 1` comes from `(θ) = (θ − 2)Q²` instead of `25 − 2θ − θ²`. The class of `(0, 2)` itself is not named in Lean, because the count does not need it | 9(d)(iii) |
| Stage 9(d)(i): all five generators have signs `(+, −, −)` | every integral generator used lies on the bounded component of `E(ℝ)` (`e₁ < x < e₂`). Their sums reach the other component | out of scope: a remark about these generators, with no use in the bound | — |
| Stage 9(d)(ii): `rank 389a1 = 2` and `E(ℚ) ≅ ℤ²` in Lean (`finrank_point_curve389a1`, `nonempty_addEquiv_point_curve389a1`) | the algebraic half of rung 2, in Lean. Rungs 1 and 2 are now exact in Lean. Rung 0 (rank 0 for 11a1) is still open in Lean (CS-R1). That `(0, 0)` and `(−1, 1)` generate `E(ℚ)`, and not a subgroup of odd index, is saturation (stage 2, `[script]`), not Lean | out of scope for S51: that the named points generate needs a Lean lower bound for `ĥ − h` (saturation is `[script]`, stage 2). S52 candidate: next batch, not staged | S52 |
| Stage 9(d)(ii): `nonempty_quotient_ringEquiv_zmod` and `isPrimePow_absNorm` | a Minkowski check in Lean becomes a finite residue computation. A prime of norm `p` is read off a root of the cubic in `ZMod p` by `decide`, and a composite norm that is not a prime power is ruled out by `decide`. The same pattern serves every field on the ladder whose bound is small | pursued: used in 9(d)(iii) (bound 31). Odd composite norms (15, 21) need `decide +kernel`, because `Nat.minFac` is well-founded | 9(d)(iii) |
| Stage 9(d)(ii): at rank 2 the Lean proof needs **one** cut, the norm class of `−1` | the bound `#Sel₂ ≤ #A(∅, 2)/2 = 4` is the whole argument once `h = 1`, with no real place and no place at 2. At rank 1 (37a1) the real place was needed, and at rank 3 the class group is | pursued (the shape of `card_selmerGroup₂_curve389Model_le_four`) | 9(d)(ii) |
| Stage 9(d)(ii): for 5077a1 only `h(K₂₀₃₀₈) ≤ 2` is needed in Lean | TauCeti's `card_selmerGroupA` counts `#ker(x ↦ x²)` on `Cl`, which is at most `#Cl`. The evenness of `h` (from the points) is not needed for the bound, only for knowing that `h = 2` | pursued: `card_classGroup_le_two` in 9(d)(iii). The evenness then came for free in Lean: `classNumber_factor_curve5077Model` | 9(d)(iii) |
| Stage 9(d)(iii): `rank 5077a1 = 3` and `E(ℚ) ≅ ℤ³` in Lean (`finrank_point_curve5077a1`, `nonempty_addEquiv_point_curve5077a1`) | the algebraic half of rung 3, in Lean. Rungs 1, 2 and 3 are exact in Lean, and rung 0 (rank 0 for 11a1) is still open in Lean (CS-R1). `#Sel₂ = 2^{rank}` at all three, so `Ш[2] = 0` at all three once the sequence `0 → E/2E → Sel₂ → Ш[2] → 0` is assembled (9(e)) | pursued: `Ш[2] = 0` at 389a1 and 5077a1 in Lean (9(e)(i)), at 37a1 in Lean (9(e)(ii)); saturation as in 9(d)(ii) | 9(e)(i); 9(e)(ii); 12 |
| Stage 9(d)(iii): `classNumber_factor_curve5077Model`, **`h(K₂₀₃₀₈) = 2` read off from the descent** | the usual direction runs from class group to rank bound. Here it is reversed: three independent points (`rank ≥ 3`, stage 8(b)) and the Selmer bound `2·#Sel₂ ≤ 8·#Cl[2]` force a nontrivial class group. Lean thus has a class number 2 for a cubic field without exhibiting a non-principal ideal. In general, `rank E(ℚ) > r_K` (units) forces `2 ∣ h(K)` for every curve of this shape | out of scope for S51: the three curves were done one by one and need no general form. S52 candidate: next batch, not staged | S52 |
| Stage 9(d)(iii): Dedekind's cofactor with linear elements (`isSmall_of_mem`, `norm_add_mul`) | a class-group bound in Lean reduces to a table `(p, z, a, b, N(J))` of linear elements, checked by `decide` in `ZMod p` and by `norm_num` on `a³ − 28ab² − 50b³`. The table is found by a two-line search (block J of `descent_389_5077.py` asserts it). Degree-2 residue fields are never needed when `(p) = P·J` has a cofactor of known class | out of scope for S51: no further field is needed on the four rungs. Recorded as the template for any cubic field on a later ladder | — |
| Stage 9(e)(i): `card_selmerGroup₂_eq`, **`#Sel₂ = 2^r·#E(K)[2]·#Ш(E/K)[2]`** for TauCeti's `Ш`, over any number field | the explicit count now decides `Ш[2]` in both directions. If `#Sel₂ = 2^r·#E[2]`, then `Ш[2] = 0`. If the rank is known and `#Sel₂` is larger, then `Ш[2] ≠ 0` in Lean. At 11a1 (`r = 0`, `E[2] = 0`), an explicit `Sel₂ = 1` gives rank 0 and `Ш[2] = 0` at once | pursued: `Ш[2] = 0` at 389a1 and 5077a1 (9(e)(i)) and at 37a1 (9(e)(ii)), all in Lean; at 11a1 this is CS-R1's last mile. The other direction, a curve with `Ш[2] ≠ 0` (571a1, whose `Ш` has order 4 in Cremona's tables, `[memory]`, not checked here), is a later stage: 12, where it would test the identity against a nontrivial `Ш` | 9(e)(ii); CS-R1; 12 |
| Stage 9(e)(i): `Place.Completion (.inr w)` and `w.Completion` carry instance paths that Lean cannot match quickly (a `whnf` timeout at 200000 heartbeats) | every statement that uses TauCeti's `Ш` together with explicit data at the infinite places should name the family once (`InfCompletion`, with its instances fixed as those of `Place.Completion`). The finite places need no such step: `v.adicCompletion K` unifies at once | pursued: used in 9(e)(i) and in 9(e)(ii), where `InfCompletion ℚ_∞ → ℝ` is Mathlib's `extensionEmbeddingOfIsReal` and the instances unify at once | 9(e)(i); 9(e)(ii) |
| Stage 9(e)(i): at ranks 2 and 3, `Ш[2] = 0` is in Lean | the Ш term of BSD at 389a1 and 5077a1 has its 2-part settled. Finiteness of `Ш` is not known for any curve of analytic rank `≥ 2` (`[memory]`): the Gross–Zagier–Kolyvagin method stops at analytic rank 1. So `Ш[2] = 0` is the strongest unconditional statement about `Ш` on these two rungs | construction sheet: CS-R2 (the rank-2 wall, stage 12) | 12; CS-R2 |
| Stage 9(e)(i): `Ш[2] = 0` is proved for the short models `curve389Model`, `curve5077Model`, not for `curve389a1`, `curve5077a1` | TauCeti's `sha` is a subgroup of `H¹(G_K, E(Kˢ))` for a given equation; an admissible change of variables `C` gives an isomorphism of Galois modules `E(Kˢ) ≅ (C • E)(Kˢ)`, hence of `H¹` and of `Ш`. With it, every statement of 9(e) holds for the minimal models | pursued in 15(b): the statements now say "on the short models"; moving `Ш` along the change of variables to the Cremona models is open. S52 candidate: next batch, not staged | 15(b); S52 |
| Stage 9(e)(ii): `selmerGroup_le_of_tower`, `card_selmerGroup₂_le_of_tower` | an explicit count made at `ℝ`, or at any field over a completion, bounds the count that TauCeti's `Ш` sees. No explicit local condition has to be transported, and the cohomology does the transport. The same holds at the finite places: a count made over an extension of `ℚ_p` bounds the count at `ℚ_p` | pursued: used for 37a1 (9(e)(ii)). At 11a1 it lets CS-R1 make its real cut at `ℝ` | 9(e)(ii); CS-R1 |
| Stage 9(e)(ii): `Ш(37a1)[2] = 0` and `E(ℚ)/2E(ℚ) = {0, [(0, 1/2)]}` in Lean | with `#Sel₂ = 2` and the Kummer map bijective, `Sel₂(37a1) = {1, μ(0, 1/2)} = μ(⟨(0, 0)⟩)`, the conclusion of the script 9(a), is a corollary in Lean. The index of `⟨(0, 0)⟩` in `E(ℚ) ≅ ℤ` is odd. That it is 1 is saturation at odd primes, which needs heights | pursued: the corollary is the composition of `eq_zero_or_eq_point37` with the bijection of 9(e)(i), recorded with no new Lean. Saturation is a later stage: 12, with 9(d)(ii)'s row (canonical heights, TauCeti's `CanonicalHeight/`) | 9(a); 12 |
| Stage 9(e)(i), twin: the Kummer sequence `0 → Pic(X)/2 → H²(X, μ₂) → Br(X)[2] → 0` on a variety has the shape of `0 → E/2E → Sel₂ → Ш[2] → 0` | on the cycle ladder, `Br` plays the part of `Ш`. For a surface over `𝔽_q`, the Tate conjecture holds iff `Br` is finite, and then `#Br` enters the leading term at the pole, as `#Ш` enters BSD (Artin–Tate, `[memory]`). Stage 5(d) computed that leading coefficient for `E × E` over `𝔽_p` without `Br` | pursued: DICTIONARY §12 (`Ш` and `Br`, with the Kummer sequence); stage 5(d)'s `#Br = n²` is there as the example | 16 |
| Stage 10(a): products of divisors span `Hdg⁴(Eⁿ)` for `n ≤ 6`, without CM and for `E_i` (squeeze over `𝔽_p` and `ℚ`) | the Hodge conjecture in codimension 2 for these varieties, checked at `n ≤ 6`. For all `n` it is a theorem (Tankeev; Murasaki 1969; Murty 1990; `[source, S]` through Gordon's survey). In Lean the statement is finite-dimensional linear algebra over `ℤ` for each fixed `n`: the kernel of `e, f` (or of `J`) on `Λ⁴ℤ^{2n}` is spanned rationally by wedge products of kernel vectors on `Λ²` | pursued in 10(b) (`n = 2, 3` in Lean) | 10(b) |
| Stage 10(a): the counts in every even degree are Narayana numbers, `N(n + 1, k + 1)`, with total the Catalan number `C_{n+1}` (no CM), and `C(n, k)²` with total `C(2n, n)` (`E_i`) | above the middle degree every count mirrors one below it (the symmetry `k ↦ n − k`, asserted; hard Lefschetz). The first degree not reached from codimension 2 or its dual is codimension 3 on `E⁶`: `dim Hdg⁶(E⁶) = 175` without CM, `400` for `E_i`. Whether triple products of divisors span there is the next rung of the same question | pursued: 10(c) `[script]`. Triple products of divisors span `Hdg⁶(E⁶)` (175 and 400), and products of `k` divisors span `Hdg^{2k}(Eⁿ)` for every `2k ≤ n ≤ 6` | 10(c) |
| Stage 10(a): `L(H⁴(Eⁿ), s) = ζ(s − 2)^{d₀}·L(Sym²E, s − 1)^{d₂}·L(Sym⁴E, s)^{d₄}` up to finitely many factors, with `(d₀, d₂, d₄) = (m₀ − m₂, m₂ − m₄, m₄)` | the order of the pole at `s = 3` is `d₀` exactly when `L(Sym²E, 2)` and `L(Sym⁴E, 3)` are finite and nonzero: the edge of the critical strip, by Gelbart–Jacquet and Kim–Shahidi (`[source, S]`). `Sym⁴` first enters at `n = 4` (`d₄ = 1`), so `E⁴` is the first power whose Tate count uses the automorphy of `Sym⁴` | pursued: the trace identity is asserted exactly in 10(a), block C; the non-vanishing is cited, not checked | 10(a) |
| Stage 10(a): for `E_i` over `ℚ` the mean over all primes is `(C(n, 2)² + C(n, 2))/2`: at inert primes `a_p = 0` and `tr/p² = C(n, 2)` | complex conjugation acts on the `C(n, 2)²` Hodge classes with trace `C(n, 2)`. So over `ℚ` they are `1^{(C² + C)/2} ⊕ χ₋₄^{(C² − C)/2}` as a Galois module (`C = C(n, 2)`; `[hand]`). At `n = 2` in degree 2 the same count gives stage 3's three classes over `ℚ` and four over `ℚ(i)` | pursued: the means in 10(a), block D; the Galois module is `[hand]` here, the same mechanism as stage 5(c)'s conjugation in Lean | 10(a); 5(c) |
| Stage 10(a): the squeeze `rank_p ≤ rank_ℚ ≤ dim_ℚ ker ≤ dim_p ker` | a computation over `𝔽_p` proves a dimension over `ℚ` when the two ends meet. When they do not meet, as for products of divisors on a Weil-type fourfold, it gives only bounds, and the defect has to be computed over `ℚ` | pursued, stage 13: the defect over `ℚ` is S47 5(a)'s (0 on `E_i⁴`, 2 for generic Weil `(2, 2)`, exact); at every seed `X × X̂` it is 0 (`lefAct_kLinear_det_one` with Milne) | 13 |
| Stage 10(b): `HodgeOnPowers/CodimTwo.lean` works in a coordinate model (bitmasks, signs by inversion count), not in Mathlib's `ExteriorAlgebra` | the theorems are about the model. The bridge is `Basis.ExteriorAlgebra` with `basis_mul_of_disjoint` (sign `permOfDisjoint`) for the wedge, and `ExteriorAlgebra.map (1 + e)` = `exp` of our derivation for the group action; with it the statements transfer to S47's `hodgeSubalgebra` framework (for `J`, over `ℝ`) | construction sheet CS5 (stage 13 sheet, what is missing 1) | CS5 |
| Stage 10(b): `n = 4` (`70 × 70` certificates, entries `≤ 2`, `d = 2`) exhausted 42 GB in the kernel and was dropped from Lean | the cost is recomputation of definitional entries and `O(i)` access into literal vectors, not arithmetic. A kernel-friendly encoding (one packed `Nat` per row, or `Array` with `Nat` indices) would bring `n = 4` within reach | out of scope for S51: `n = 4` stands at `[script]` (10(a), and the certificates are asserted by `codim2_lean_certs.py`); recorded for whoever next needs a larger `decide`. *27 Nov 2026:* done in S52 step 4 (`TauTrack/HodgeOnPowers/CodimTwoFour.lean`): sparse rows, literal masks, supports; 20 seconds | S52 step 4 |
| Stage 10(b): the certificate for `n = 4` needs `d = 2` | whether products of divisors span the **integral** Hodge classes of `H⁴(E⁴, ℤ)` (index of the `ℤ`-span in its saturation) is a separate question; `d = 2` here comes from the chosen left inverse and decides nothing | pursued: 10(c) `[script]`. The index is 1 for `n = 2, 3, 4`, both cases: products of divisors span `Hdg⁴(Eⁿ, ℤ)` over `ℤ`; `d = 2` was an artefact of the left inverse | 10(c) |
| Stage 10(c): products of divisors span `Hdg⁴(Eⁿ, ℤ)` over `ℤ` for `n ≤ 4` | this is the integral Hodge conjecture for these classes, over `ℤ`, by products of divisors. The 10(b) certificates for `n ≤ 3` have `d = 1`, and `C·B = 1`, `1 − B·C = X·M` over `ℤ` already give `ker_ℤ M = range_ℤ B`: the Lean statement over `ℤ` needs only an integer version of `ker_eq_range_of_cert` | out of scope for S51: a short Lean lemma with no new mathematics; recorded here for whoever needs the integral form (the certificates are already in `HodgeOnPowers/CodimTwo.lean`) | — |
| Stage 10(c): the integral index in codimension 3 on `E⁶` | the same Smith normal form on `924`-dimensional `Λ⁶`, with `2625` and `14040` generators | out of scope for S51: the rational span is the rung, and the integral question in codimension 2 is answered (`n ≤ 4`); the generator counts make it a long exact computation with nothing new expected at the ladder | — |
| Stage 11: `rank ≤ ord` for 37a1 under `Modularity37` | the reverse inequality `ord ≤ 1` is Gross–Zagier with Kolyvagin (`L′(E, 1) ≠ 0` via the Heegner point of S48 8(b)); numerically `L′(E, 1) = 0.3059997738…` (stage 2) | out of scope for S51: `L′(E, 1) ≠ 0` needs the derivative of `ModularForm.L` at 1 bounded away from 0, a rigorous numerical integral; Gross–Zagier is not formalised (CS-L37) | CS-L37 |
| Stage 11: the same corollary at 389 and 5077 | `a_389(389a1) = +1`, `a_5077(5077a1) = −1` give even and odd parity, so `ord ≥ 2` and `ord ≥ 3` need more than the sign: for 389a1 the sign gives only `ord` even, i.e. `ord ≥ 2` once `L(E, 1) = 0` is known (stage 7: `L(E, 1)/Ω = 0` by modular symbols, `[script]`) | pursued in 12(A): `L(E, 1) = 0` at 389 is the starting point (`[script]`, exact by modular symbols); a Lean `L(E, 1) = 0` needs the modular-symbol identity in Lean: CS-R2 | 12(A); CS-R2 |
| Stage 11: `Modularity37` has no Lean witness | the input is satisfiable only through an explicit newform of level 37 in Lean (theta series of quaternary forms, or `η`-free constructions; plan CS-L37) | construction sheet CS-L37, unchanged | CS-L37 |
| Stage 12(A): the Heegner traces of 389a1 vanish | the individual Heegner points `φ(τ_j) ∈ E(H)` (ring class field) are not torsion; only their trace to `K` dies. So the rank-2 information, if any, sits in the Galois structure of the points over `H` (the `χ`-components `Σ χ(σ) φ(τ_σ)` for nontrivial class-group characters `χ`, whose heights are `L′(E/K, χ, 1)` by Gross–Zagier) | pursued next as a script check within 12 (the `χ`-components are non-zero, and they see `L(E, χ)`, not `L(E)`, so they carry no rank-2 information over `ℚ`); recorded in CS-R2 | 12; CS-R2 |
| Stage 12(A): the same check at 5077 (rank 3, odd sign) | over `K` the sign is `−1` and `ord L(E/K) ≥ 3 + 0`; the traces vanish there too, and the Heegner method is blind to every rank `≥ 2` | out of scope: the 389 case already shows the wall; at 5077 the `q`-series at level 5077 needs `~3·10⁵` terms per point | — |
| Stage 11, extended at the author's request (27 Nov 2026): parity at every weight | `coeff_prime_mul_neg_one_pow_analyticRank` `[Lean]`: at prime level, `a_p·(−1)^r = −i^k·p^{(k−2)/2}`. In Beilinson–Bloch–Kato's form (`M = H^{2k−1}(X)(k)`: order at the centre = rank of `CH^k(X)_hom`; `k = 1`, `X = E` is BSD), an odd `r` at weight 4 predicts a non-torsion Heegner cycle in `CH²` of a Kuga–Sato variety (Nekovář, S.-W. Zhang, `[source, P]`, not yet regraded). The two ladders are the two columns of that conjecture (`Ext¹`: `CH_hom`; `Hom`: algebraic classes, stage 10) | pursued (Lean, this row); the cycle side: (a) Zhang's higher-weight Gross–Zagier by script, with Beilinson–Bloch heights: out of scope for S51 (a new script track, no Kuga–Sato machinery in the corpus), recorded for the review; (b) Gross–Kudla–Schoen: CS-R2; (c) Bloch–Kato Selmer groups in general, abelian varieties beyond products, Euler systems: out of scope for S51 | 11; CS-R2 |
| Stage 11+(b): `CentreClause` and `Cl(ℚ[E])` | in codimension 1 a Chow group exists in Lean (TauCeti's `toClassEquiv`, genus-one Riemann–Roch). The step `Cl(ℚ[E]) = CH¹(E ∖ O) = CH¹(E)_hom` is `[source, S]` (Pic of a Dedekind domain; removing `O` kills `ℤ·[O]`) | out of scope for S51: Chow groups in Lean are a library project; recorded for the review, with the class group as the template | — |
| Stage 11+(b): the triple-product factorisation | at 37 (rank 1) the factor `L(f, s − 1)²` gives `ord_{s=2} L(f ⊗ f ⊗ f) ≥ 2`, so `L′(f ⊗ f ⊗ f, 2) = 0` and the Gross–Kudla height of the diagonal cycle on `X₀(37)³` is `0` (Gross–Kudla 1992, Conjecture 13.2; Yuan–Zhang–Zhang 2012 prove the formula, `[source, P]`, not yet regraded). At 389 the sign `a_389 = +1` is even and the cycle is not the object (CS-R2). The bad-prime factor (Steinberg at `p ∥ N`) is not in Lean | CS-R2 (this sharpens its first bullet: the local identity is now `[Lean]`); the global order needs `L(Sym³ f, s)` entire (Kim–Shahidi), not found in Mathlib or TauCeti at the pin (grep for `Sym` and `tripleProduct`, recorded in the stage entry, 27 Nov 2026) | CS-R2 |
| Stage 11+(b): the edge factor of `H⁴(Eⁿ)` | with `hasPoleOfOrder_zeta_pow_mul`, Tate's clause for `H⁴(E³)` (pole order 6 = rank of the algebraic classes, all products of divisors by 10(b)) reduces to two inputs: the Euler product of the local identity, and `L(Sym² E, 2) ≠ 0` (Shimura 1975, Gelbart–Jacquet 1978, `[source, P]`); for `E⁴` also `L(Sym⁴ E, 3) ≠ 0` (Kim–Shahidi 2002). No `L(Sym^m E, s)` was found in Mathlib or TauCeti at the pin (grep for `Sym`, recorded in the stage entry, 27 Nov 2026) | out of scope for S51: symmetric-power `L`-functions were not found (the same grep); the local half and the pole lemma are in Lean | — |
| Stage 11+(b): CM | for `E_i` the `Sym^{2j}` factors split into Hecke characters and the edge exponent becomes `d₀ + d₄` over `ℚ` (stage 10(a)); S41's `hasPoleOfOrder_prod_LFunction` is the Dirichlet-character case of that count | out of scope for S51: Hecke `L`-functions of `ℚ(i)` with infinity type are S42's road | — |
| Stage 12(B): `θ_ℓ(389a1) ∈ I²` everywhere tested, and not in `I³` at 96 of 108 pairs | Mazur–Tate's refined conjecture gives the image of `θ_ℓ` in `I²/I³` as `#Ш·∏c_v/#E(ℚ)_tors²` times a `G`-valued regulator, the determinant of their height pairing of the two generators with values in `(ℤ/ℓ)^× ⊗ (ℤ/ℓ)^×` (`[memory]` for the exact shape). The 12 pairs where `θ_ℓ ∈ I³` are then the `(ℓ, p)` where that determinant vanishes modulo `p` | construction sheet CS-R2: stage 12 continued with (C)–(F); the leading-term check of Mazur–Tate is listed there as computable and open | CS-R2 |
| Stage 12(B): the same at 5077a1 (rank 3, `θ_ℓ ∈ I³`) | the exact modular symbols at level 5077 need the plus quotient of dimension `≈ 423` over `ℚ`; the stage-7 code (rational elimination) does not reach it in reasonable time | out of scope for S51: a sparse modular-symbol solver over `𝔽_p` with rational reconstruction is a new tool; recorded for the review | — |
| Stage 12(B): the order of `θ_ℓ` is a rank read off the group ring, with no `L`-value and no analytic continuation | it is the `p`-adic and "mod `ℓ`" shadow of the centre clause (`BirchSwinnertonDyer/GeneralisedStatements.lean`); in Lean, `ℤ[G]`, the augmentation ideal and its powers exist (Mathlib `MonoidAlgebra`, `Ideal.pow`), and the Manin-symbol values are finite data | out of scope for S51: the six integers rest on the stage-7 script, so a `decide` statement would only restate it; recorded in CS-R2 | CS-R2 |
| Stage 12(C)(i): `ord_T L_p(389a1) = 2` at `p = 3, 5, 7, 11, 13` | with Kato 17.4(2), Mazur's control and the Lean rank: `Ш(389a1)[p^∞]` finite and Schneider's `p`-adic height non-degenerate at these primes (Stein–Wuthrich Thm 6.1) | pursued: this entry (`[script]` + `[Lean]` + `[source]`); Stein–Wuthrich Thm 12.3 already has `Ш[p] = 0` for all good ordinary `p < 48 859` but 16 231 | 12(C)(i) |
| Stage 12(C)(i): `a₂` is a `p`-adic unit at all five primes | `p`-adic BSD (Mazur–Tate–Teitelbaum, as quoted by Stein–Wuthrich Conj 5.1) predicts `a₂ = (1 − 1/α)²·Reg_γ` (`Ш`, `c_v`, torsion all 1), `Reg_γ = Reg_p/log_p(γ)²`. So `v_p(Reg_γ) = −2v_p(1 − 1/α)`: 0 at 5, 7, 11, 13 and `−2` at 3 (anomalous, `α ≡ 1 mod 3`). With Kato's integral divisibility this would give `Ш[p^∞] = 0` | pursued: 12(C)(ii). In Stein–Wuthrich's normalisation (no `1/p` in the height) both sides have valuation 2 at every tested `p`, and they are equal; the valuations predicted here assumed the `1/p` and are superseded | 12(C)(ii) |
| Stage 12(C)(i): `a₁ ≡ 0` at 389 to the precision | forced by the functional equation `L_p(E, 2 − s) = w⟨N⟩^{s−1}L_p(E, s)` with `w = +1` (Greenberg, `[source, S]`); a check of the symbols at `p`-power denominators, not an independent fact | recorded; no further action | — |
| Stage 12(C)(i): the same chain at 5077a1 | `ord_T L_p = 3` would give `Ш(5077a1)[p^∞]` finite, rung 3 | out of scope for S51: the level-5077 symbols (12(B) row) | — |
| Stage 12(C)(i): the chain in Lean | TauCeti has `Λ ≅ ℤ_p[[T]]` (`powerSeriesCoordinate`) and Mathlib has abstract `p`-adic measures (`Padics/Measure`); the chain needs Selmer groups over `ℚ_∞`, the structure theorem for `Λ`-modules, the control theorem, and Kato's Euler system | out of scope for S51: a named-input version (Kato's inequality as input) would hide the content; recorded for the review | — |
| Stage 12(C)(ii): `a₂·log_p(γ)² = (1 − 1/α)²Reg_p` for 389a1 at five primes, `Reg_p` from Kedlaya's matrix | with Kato 17.4(3) and Schneider–Perrin-Riou: `Ш(389a1)[p^∞] = 0` at `p = 5, 7, 11, 13` | pursued: this entry (`[script]` + `[Lean]` + `[source]`); all `p` at once is the wall (CS-R2) | 12(C)(ii); CS-R2 |
| Stage 12(C)(ii): at `p = 3` the formula holds, but Kato's integral hypothesis needs `ρ_{E,3}` onto `GL₂(ℤ₃)` | `Ш(389a1)[3^∞] = 0` would follow; surjectivity modulo 3 does not by itself lift to `ℤ₃` | out of scope for S51: a check of the image modulo 9 by Frobenius traces is a script, recorded for the review; `Ш[3^∞]` finite stands (12(C)(i)) | — |
| Stage 12(C)(ii): the constant is exactly 1 in Stein–Wuthrich's normalisation (no `1/p`, factor 2) and in no other we tried | numerical confirmation of their footnote that this normalisation makes the conjecture hold unmodified; Mazur–Stein–Tate's `h` is `ĥ_p/(2p)` up to sign | recorded (`docs/batches/S51-sources.md` §9) | — |
| Stage 12(C)(ii): the unit-root constant `c` is Katz's `E₂(E, ω)`, `E₂ = b₂ − 12c` | the `p`-adic `E₂` at a single curve, the evaluation counterpart of stage 1's `E₂(z) − pE₂(pz)` | recorded; no further implication within S51 | — |
| Stage 12(C)(ii): 37a1 at 13 has `v₁₃(Reg) = 2` and `v₁₃(a₁) = 1` | the formula is consistent with the extra divisibility (`Ш(37a1)` trivial, Gross–Zagier–Kolyvagin) | recorded | — |
| Stage 12(C)(ii): the method in Lean | the method needs Monsky–Washnitzer cohomology, `p`-adic sigma functions and `p`-adic heights | out of scope for S51; recorded for the review | — |
| Stage 12(D): BSD at rank 2 over `𝔽_q(E)` from the Euler product, with explicit generators `1`, `(π − m)/n` | over a function field the rank-2 rung is a theorem because Frobenius supplies the second point; over `ℚ` no endomorphism does (`End_ℚ(E) = ℤ` for 389a1). The analogue "E over `ℚ(E)`" has rank `r + 1` (the identity map), not `2r` | recorded in CS-R2 (what `ℚ` lacks) | CS-R2 |
| Stage 12(D): `#Ш(E/𝔽_{p^k}(E)) = (n·v_k)²` grows along the tower `𝔽_{p^k}` (`v_k` the index of `ℤ[π^k]` in `ℤ[π]`) | the function-field shadow of Iwasawa's growth of `Ш` along `ℚ_n` (12(C)); here the growth is the conductor of `ℤ[π^k]` | recorded under Leads as `[speculation]`; no further stage | — |
| Stage 12(D): `a_p = 0` gives rank 4 over `𝔽_{p²}(E)` | the rank of `E(K)` is the rank of `End_K`, 4 for a quaternion order: the top rung of the point ladder over function fields, twin of `ρ(E × E) = 6` for supersingular `E` over `𝔽_{p²}` | recorded; the regulator (reduced norm form) and `Ш` not computed | — |
| Stage 12(D): the supersingular rows over `𝔽_p` | `#Ш = n²` follows from Milne's Theorem 3 (`#Ш·|det| = 4q − a²`, `Hom_k = End_{𝔽_p}`, commutative of rank 2 over a prime field), not from his Corollary, which assumes ordinary | recorded (`[hand]` from `[source, P]`) | — |
| Stage 12(D): in Lean | the identity is algebra once the Euler product is rational: `∏(1 − α_iα_jT)` with `α + β = a`, `αβ = q` and the degree-form determinant are ring identities; the content is Milne's theorem, `E(K) = E(k) ⊕ End` | out of scope for S51: a ring-identity file would add no content; recorded for the review | — |
| Stage 12(E): `κ₅ = ±δ(1, 0)` if `Ш(389a1)[3] = 0` | the derived class lands on a definite rational point. Darmon's refined conjecture of Mazur–Tate type for Heegner points (1992, `[memory]`) predicts the image of the Heegner element in `I/I² ⊗ E` as a regulator, so `(1, 0)` is a test of that prediction | recorded; Darmon's formula not read, so the comparison is not made in S51 | CS-R2 |
| Stage 12(E): `Ш(389a1)[3] = 0` | would make `κ₅ = ±δ(1, 0)` unconditional. Stein–Wuthrich Thm 12.3 as summarised in `S51-sources.md` §9 covers good ordinary `p < 48 859` but 16 231; whether `p = 3` is within their hypotheses is not re-read (row "at `p = 3` … Kato's integral hypothesis") | recorded for the review | — |
| Stage 12(E): `κ₅ ≠ 0` with `κ₁ = 0` | Kolyvagin's structure theorem (1991, `[memory]`) reads the coranks of `Sel_{3^∞}(E/K)^±` off the least number of Kolyvagin primes with a non-zero class; with analytic rank 2 this is Jetchev–Lauter–Stein's route to "corank `≥ 2`" | recorded `[memory]`; the theorem is not read or checked in S51 | CS-R2 |
| Stage 12(E): the derived point is the image of the Heegner element `θ = Σ σ^i ⊗ y_i` in `I/I² ⊗ E` | the Heegner-point twin of 12(B)'s `θ_ℓ ∈ I^r` | recorded in the entry (`[hand]`) | — |
| Stage 12(E): other Kolyvagin primes `ℓ` and other `p` | which `κ_ℓ` vanish; the conjecture needs only one non-zero class | out of scope for S51 | — |
| Stage 12(F): the geodesic class sums vanish at ranks 1 and 2, genus twists survive | Popa's formula with genus characters checked numerically against `L(f ⊗ χ_{D₁}, 1)·L(f ⊗ χ_{D₂}, 1)` at 37 and 389 (the constant should be the same at every `D`) | out of scope for S51: a first attempt was too slow; recorded for the review | — |
| Stage 12(F): norm `+1` units hide the twisted sums in the minus part | the genus characters with `D₁, D₂ < 0` need minus symbols, which stage 7 does not have | out of scope for S51 (stage 7's symbols are plus symbols) | — |
| Stage 12(F): Darmon's points at 389 | twins of `y₅` over real fields; computable by `389`-adic integration (Darmon–Pollack); their trace vanishes | construction sheet CS-R2 (what is missing, 2) | CS-R2 |
| Stage 12(F): generalised Kato classes for 389a1 | the proposed canonical rank-2 classes; the elliptic Stark conjecture as a `2 × 2` determinant of `p`-adic logs | construction sheet CS-R2 (what is missing, 2) | CS-R2 |
| Stage 13: `jfam_seedP`, `seed_member` | `X × X̂` with its `√−d`-action sits in S47's family at `seedP Z`, so Markman's transport (S48's named input) starts from a point of the family | pursued here: `weil_algebraic_of_seed` | 13 |
| Stage 13: `lefAct_kLinear_det_one` | the Weil classes of `X × X̂` are fixed by its Lefschetz group for every `Z`; with Milne's theorem they are products of divisor classes, so `hseed` holds with `Alg` = algebraic classes | pursued here (`[hand]` for the invariance and the Lefschetz group, `[memory]` for Milne; not Lean); in Lean it needs the Lefschetz group and Milne's theorem | CS5 |
| Stage 13: off the seed the `K`-determinant is a non-trivial character on the Lefschetz group (`U(H)`, not `SU(H)`) | the Weil classes stop being Lefschetz classes there; this is all that the transport has to carry | recorded (S47 5(a) A–D: 2 exceptional classes in `H⁴` for generic Weil `(2, 2)`) | — |
| Stage 13: CS1, CS2 | unchanged: Schoen's surfaces need the Prym of the triple cover in coordinates; the sixfold needs semiregularity of a secant sheaf on a fourfold | construction sheets CS1, CS2 (updated in this stage) | CS1, CS2 |
| Stage 13: CS5 | the exterior power of a Hodge structure, so that `Λ^k` of a torus is a TauCeti object and S47's `hodgeSubalgebra`, S48 13(b) and `HodgeOnPowers/CodimTwo.lean` speak about it | construction sheet CS5 (updated in this stage) | CS5 |
| Stage 14: the chain, spaced by `n_p` | eta quotients of prime level see one order at `∞` in every `n_p`, so the order of the cuspidal group measures how far they are from spanning; at the rank-`≥ 1` rungs `n_p = 3, 97, 423` | pursued here (C, D) | 14 |
| Stage 14: `n_p = 1` iff `X₀(p)` has genus 0 | `u^{r_p}` is then a Hauptmodul (a function of degree 1), and eta quotients span every `M_k` in which they exist | pursued here (D, by enumeration for `p < 1000`) | 14 |
| Stage 14: the rank-1 newform at 37 lies in `S₂(Γ₀(37m))` as an oldform | if some level `37m` has `S₂` spanned by eta quotients (Rouse–Webb list 121 levels `≤ 500` whose ring is generated by them), the level-37 newform becomes a finite combination of eta quotients, each modular by TauCeti's Newman–Gordon–Hughes criterion: a route to CS-L37 in Lean | construction sheet CS-L37 (lead, `[speculation]` until the list is checked) | CS-L37 |
| Stage 14: the six weight-2 `M₂₄` shapes are rank-0 curves | no cycle shape reaches rank `≥ 1`; the eta products stay on the bottom rung, as the eta quotient does at the prime rungs | recorded (F) | — |
| Stage 14: `[1·23]`, `[3·21]`, `[12²]` have weight 1 | weight-1 eta products are theta series of class-group characters (`h(−23) = 3` asserted for 23), i.e. Artin `L`-functions of dihedral representations | out of scope for S51 (the Galois track, S40/S42); record for S50 | S42, S50 |
| Stage 15(a): `PoincareFormula` on the Jacobian locus | `poincare_span_le` says nothing off `Jac`, where the integral class of degree 2 is claimed not algebraic (Engel–de Gaay Fortman–Schreieder, claimed); `Jac` is abstract in Lean | pursued (the statement); the locus itself is out of scope | — |
| Stage 15(b): `IsKRational` and `IsPolarisedBy` cut S47's family down to abelian varieties | the members of signature `(n, n)` polarised by a fixed `K`-rational `H` form the symmetric domain of `U(n, n)`, connected; S47's Hodge theorems hold on all invertible `P`, the transport only on this part. To fire `weil_algebraic_of_seed` at `X × X̂` one needs `seedP Z` polarised by the `H` of `X × X̂` | out of scope for S51 (the batch ends at stage 16). S52 candidate: next batch, not staged: `IsPolarisedBy H (seedP Z)` for the Weil-type form of `X × X̂` | S52 |
| Stage 15(b): `a₃₇ = −1` is a local computation kept as an input | TauCeti's `LocalPolynomial.lean` gives the local factor from the reduction type; with the coefficient of an Euler product at a prime it would evaluate `E.LFunction p` at bad primes, remove `LFunction37_apply_37`, and check modularity inputs coefficient by coefficient | out of scope for S51 (route recorded in `BirchSwinnertonDyer/AnalyticRank37.lean`). S52 candidate: next batch, not staged: evaluate `E.LFunction p` at a bad prime from TauCeti's `LocalPolynomial.lean` | S52 |
| Stage 15(b): the two `weilRe` | S48's `WeilHodge.weilRe` and `MarkmanShape.weilRe` share a name, so the identification under `Φ` (stage 6(a), `[script]`) cannot be stated in Lean; renaming one would let `hseed` be derived from `weil_mem` | out of scope for S51 (a rename touches S48 files). S52 candidate: next batch, not staged: rename one `weilRe`, then derive `hseed` from `weil_mem` | S52; CS5 |
| Stage 15(b): `CentreClause` needs finiteness | in codimension 1 the finiteness is Mordell–Weil (TauCeti); in higher codimension finite generation of `CH^k(X)_hom` is itself conjectural (Bloch–Beilinson), so the clause now carries that conjecture explicitly | pursued: the definition says so | 16 |
| Stage 12 complete: the wall reached from five sides | the review (stage 15) should check that no entry claims progress on rank 2 beyond these graded statements | pursued in 15(b): one overreach found, 12(F)'s "crosses it over `𝔽_p(E)`"; reworded (Tate's and Milne's theorem reproduced by script) | 15 |
| Stage 10(a), twin: the Hodge classes of `Eⁿ` are the spin singlets of `2k` fermions on `n` orbitals (Weyl–Paldus at `S = 0`), and CM breaks `SU(2)` to `U(1)` | a physical reading of the counts and of the span by products of divisors (singlet pairs) | pursued: the unpublished notes on physical parallels A19 | — |
| Euler-system direction (the author, 27 Nov 2026), Lean piece (a): `N(1 − ζ_{nℓ}) = (1 − ζ_n)^{1 − Frob_ℓ^{−1}}` for a prime `ℓ ∤ n` | the smallest Euler system, in reach of Mathlib's cyclotomic fields | S52 candidate: proposed step 7(a) | Leads; package §10 |
| Euler-system direction, Lean piece (b): `(σ − 1)D = m − N` in `ℤ[C_m]`, `D = Σ_{i<m} iσ^i` | the algebra of Kolyvagin's derived classes, provable on Mathlib's group rings | S52 candidate: proposed step 7(b) | Leads; package §10 |
| Euler-system direction, Lean piece (c): the distribution relation of Siegel functions (Kubert–Lang ch. 2) | the norm relations of Kato's Euler system, on TauCeti's `SiegelFunction/` (which has the Siegel units, not the relation) | S52 candidate: proposed step 7(c) | Leads; package §10 |
| Euler-system direction: S48 8(b)'s relation `b(ℓ²d) = (a_ℓ − χ_{−d}(ℓ))b(d) − ℓb(d/ℓ²)` | it is Kolyvagin's first norm relation summed over the class group `[hand]`: the Heegner Euler system is already in our record, at 37a1 | recorded | Leads; CS-R2 |
| Euler-system direction: stage 12(A) is the bottom class vanishing | the derived classes carry rank 2 (Kolyvagin's conjecture; W. Zhang 2014 under hypotheses, `[memory]`) | pursued: 12(E), `κ₅ ≠ 0` at 389a1 | 12(E) |
| Euler-system direction: Euler-system bounds need `E[p]` irreducible, and `E[5]` of 11a1 is reducible | the bound fails at the prime the eta quotient governs; Mazur's Eisenstein ideal takes over there (Miller) | recorded | S51-INPUTS row 9; stage 7 |
| Euler-system direction: `D = (y d/dy)Σ_{i<m} yⁱ` at `y = σ` | Mazur–Tate's `θ ∈ I^r` and Darmon's refined conjecture (Invent. Math. 110, 1992) as the counterpart of a fugacity-refined index | analogy recorded; `θ ∈ I^r` pursued in 12(B) | the unpublished notes on physical parallels A21; 12(B) |
| Euler-system direction: the Gan–Gross–Prasad tower `SO(n) ⊂ SO(n + 1)` | Heegner points (`n = 2`), Gross–Kudla–Schoen cycles (`n = 3`) and the `GSp₄` Euler system (`Spin(3, 2) ≅ Sp(4, ℝ)`) on one spin road | out of scope for S51 (no spin groups in the S51 Lean); S49 row (f), CS-R2 | the unpublished notes on physical parallels A22; S49 |
| Euler-system direction: block-diagonal pullback of Siegel Eisenstein series (Garrett 1987: `ℍ³ ⊂ ℍ₃` gives `L(f ⊗ g ⊗ h, s)`) | the `L`-function of CS-R2's cycle from our own Siegel machinery, where `Θ(diag(Z₁, Z₂)) = Θ(Z₁)Θ(Z₂)` is the theta case | S52 candidate: proposed step 7(e) | Leads; package §10 |
| Euler-system direction: S47 9(c), `691E₈⁽⁴⁾ ≡ −405J` with `J` the Ikeda lift of `Δ` | an Eisenstein congruence, hence a lower bound on a Bloch–Kato Selmer group (Brown 2007 for Saito–Kurokawa lifts; Brown–Keaton for Ikeda lifts, to check) | out of scope for S51: sources to check first | Leads |
| Euler-system direction: `Δ ≡ η(z)^aη(pz)^a (mod p)`, `a = 24/(p + 1)`, `p = 5, 7, 11, 23` `[hand]` | S48 7(a) at every `p` with `p + 1 ∣ 24`; at 23 a weight-1 dihedral form, the input type of generalised Kato classes | S52 candidate: proposed step 7(d); the fit to 389a1 `[speculation]` | Leads; 12(F) |
| Euler-system direction: `τ(11) ≡ a₁₁(11a1) = 1 (mod 11)`, both forms ordinary at 11 | `Δ` and 11a1 in one 11-adic Hida family; the exceptional zero's `L`-invariant from S48 9's Tate parameter (Greenberg–Stevens) | out of scope for S51: sources to check; a calibration script at most | Leads |
| Euler-system direction: Kato's Euler system for `Δ`, away from 2, 3, 5, 7, 23, 691 (Swinnerton-Dyer) | the exceptional primes are where our eta and Eisenstein congruences live | recorded | Leads |
