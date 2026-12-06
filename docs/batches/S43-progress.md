# S43 progress

Started 25 Nov 2026, on TauCeti `main` (`522d48f`, Lean v4.37.0-rc1; the pin moved the same day,
commit `1830547`). Notes: `docs/batches/S43-notes.md` (the objects, how they relate, the literature survey of
25 Nov, shapes of a proof).

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been
run. `[source, P]` the paper's own text or abstract was read; `[source, S]` a later source states it.
`[memory]` from memory, not yet checked. `[hand]` computed by hand in the notes, to be asserted.

## Key fact: the split (theta sees the blocks, Hodge lives off the diagonal)
Flagged by the author, 25 Nov 2026 (late), alongside "Four curves give everything". On a direct sum
`A ⊕ B` (a block-diagonal period matrix `diag(Z₁, Z₂)`, a product of abelian varieties):
- **Theta sees only the blocks.** `Θ_{A⊕B} = Θ_A Θ_B` (`siegelTheta_fromBlocks`, `[Lean]`), so the Schottky form
  obeys `J(A ⊕ B) = J(A)·Θ_{D₁₆⁺}(B)` whenever `B` has genus `≤ 3` (`[hand]`; checked numerically to relative
  error `1.6·10⁻¹³`, `[script, scratch]`). `J` vanishes on a sum iff every block has genus `≤ 3`, and a block of
  genus `≥ 4` carries its own `J/f₄²` unchanged up the ladder (`9.667·10⁻³` at genus 4, again at 4+1, 4+2,
  4+1+1; `[script, scratch]`, 25 Nov 2026).
- **Hodge lives in the cross terms.** `H(A × B) = H(A) ⊗ H(B)` (Künneth); the exotic Hodge classes of a product
  come from correlations between blocks, `Hom(A, B)`: the diagonal `Δ` and graph `Γ_i` of the four-curve fact
  are exactly such cross-term classes.
- **The coupling joins them.** The off-diagonal block `Z₁₂` is the period-matrix form of `Hom(A, B)`; the order
  to which `J` switches on in `Z₁₂` at a product point is the open test (expected second order, `[hand]`, untested;
  a candidate source for S44's second-order vanishing at hyperelliptic Jacobians).
- **The two rings** (June corpus, `hsln_two_rings.py`; the author's note of 13 Nov): the Cauchy ring (q-series products)
  is the theta side, multiplying over blocks; the Dirichlet/Hecke ring acts by `V_d`, `T_n`, whose
  correspondences are graphs of isogenies, i.e. cross-term Hodge classes. "`T_n` is not `M_*`-linear" is the
  split seen on modular forms (`[hand]`, a parallel).
Strings: (1) order of `J` in `Z₁₂` at products; (2) `E_i⁴` as the crossing of the Jacobian closure, the Weil
family and the product stratum; (3) genus 6, 3+3: `J = 0` on products of threefolds, Hodge on the sixfolds via
`Hom(H³(A), H³(B))` (literature to check).

## Key fact: four curves give everything
On `E_i × E_i` the classes of four elliptic curves, **`E × 0`, `0 × E`, the diagonal `Δ` and the graph `Γ_i`
of multiplication by `i`**, span the whole rank-4 lattice of Hodge classes in degree 2 **over `ℤ`** (stage 2,
`span_fourCurves_eq_hodgeClasses_hodgeI`, `[Lean]`). For a Hodge class with `(v₁₂, v₁₃, v₂₄, v₁₄) = (p, q, r, s)`:

`x = (q + p − s)[E × 0] + (r + p − s)[0 × E] + s[Δ] − p[Γ_i]`.

This is the Lefschetz `(1,1)` theorem on one example, with explicit cycles, and it is the base case the
later arguments come back to:
- **Products of `E_i`** (stage 5, `[script]`): on `E_i⁴` the same four curves, placed on each of the six
  pairs of factors (16 distinct curves: 4 axes, 6 diagonals, 6 graphs of `i`), span **all integral Hodge
  classes in `H₂`**, and the 120 abelian surfaces they sum to span **all integral Hodge classes in `H₄`**.
- **The Fermat quartic `X`** (stage 5, `[hand]` on `[Lean]` and `[script]` inputs): the two Hodge classes of
  `T ⊗ T` on `X × X` come from the diagonal of `X` and the graph of the order-4 symmetry `x₀ ↦ ix₀`: the
  same two cycles, `Δ` and the graph of "multiplication by `i`", one level up.
- **Shioda–Inose** (stage 5, `[source, S]` with `[Lean]` lattices): `T(X) = T(E_i × E_{4i})`, and
  `(E_i × E_{4i})²` is isogenous to `E_i⁴`, where the four curves give everything.
- **Weil classes** (stage 6, `[Lean]` + `[script]`): on a surface the construction gives exactly two
  combinations of the four curves (`weilRe_eq`, `weilIm_eq`). On `E_i⁴` with `ℚ(i)` of signature `(2, 2)` the
  Weil classes are products of four-curve classes; along the Weil family the curve classes stop being Hodge,
  while the Weil classes stay Hodge on every member and no product of divisors reaches them. **This is where the
  curves stop: not at a point, but under deformation.**

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 0(a). Library scan: what exists in Lean for cycles, cycle classes, the conjecture, Mumford–Tate, Weil classes, Kuga–Satake | **done 25 Nov 2026** | this file | see git log |
| 0(b). Literature re-check: Shioda's definitions, Kang (resolved: all Fermat fourfolds), Markman's assembly, Ramón-Marí for `X × X` (applies), the 2026 claims, the reductions | **done 25 Nov 2026** | this file | see git log |
| 1. The conjecture as a statement on our objects: `HodgeConjectureFor`, the integral form, the rank criterion; instances for `X × X` (404) and `Y` (142) with named geometric inputs | **done 25 Nov 2026** (Künneth not yet functorial: see below) | tau-track/TauTrack/HodgeStructures/HodgeConjectureFor.lean, FermatVarieties/HodgeConjectureInstances.lean | see git log |
| 2. Cycle classes of subtori: Plücker vectors; a `J`-stable plane gives a Hodge class; `E × 0`, `0 × E`, `Δ`, `Γ_i` span the Hodge classes of `E_i × E_i` over `ℤ` | **done 25 Nov 2026** | tau-track/TauTrack/CyclesOnTori/Subtori.lean | see git log |
| 3. Hodge characters of Fermat varieties: Shioda's criterion; linear, join-decomposable, indecomposable, quasi-decomposable, `d ≤ 24`, `n = 2, 4`; first failure of quasi-decomposability at `d = 25` (Aoki's standard characters); the exceptional tuples `ξ₃₃, ξ₄₄, ξ₅₁, ξ₅₂` | **done 25 Nov 2026** | scripts/numerics/fermat_hodge_characters.py; tau-track/TauTrack/FermatVarieties/SexticSurface.lean | see git log |
| 4. Cycle classes of linear subspaces by periods: lines and planes in character coordinates; ranks 19/141 (20/142 with `h`); S41's 48 × 48 and S42's 960 × 960 intersection matrices recovered from periods, entry by entry | **done 25 Nov 2026** | scripts/numerics/linear_cycle_periods.py | see git log |
| 5. Shioda–Inose: `T(X) = T(E_i × E_{4i})` | **done 25 Nov 2026** | `CyclesOnTori/NeronSeveriProduct.lean`, `shioda_inose.py` | see git log |
| 6. Weil classes on an abelian fourfold | **done 25 Nov 2026** | `CyclesOnTori/WeilClassesOnSurface.lean`, `weil_classes.py` | see git log |
| 7. Hodge loci at the Fermat point | **done 25 Nov 2026** | `hodge_locus_plane.py` | see git log |
| 8. Special cycles and theta series | **done 25 Nov 2026** | `special_cycles_theta.py` | see git log |
| 9. The shape of a proof | **done 25 Nov 2026** | this file | see git log |
| 10. Dictionary additions | **done 25 Nov 2026** | `docs/DICTIONARY.md` §5 (12 entries) | see git log |

**S43 complete, 25 Nov 2026.** Stages 0–8 verified (6 Lean files in the S43 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`), no `sorry`;
the full `lake build` passes, 22,331 jobs, with `sorry` only in the existing `Challenge.lean` statement files;
6 asserting scripts), stages 9–10 done, nothing parked. ROADMAP row S43.

## Stage 0(a): what exists in Lean (25 Nov 2026)

### Definitions
- A **cycle class map** sends a subvariety `Z ⊂ M` of codimension `k` to a class `[Z] ∈ H^{2k}(M)` (or
  `H_{2(d−k)}(M)` by Poincaré duality). The Hodge conjecture compares its image with the Hodge classes, so
  a formal statement needs both: cohomology carrying a Hodge structure, and the map.
- The **Mumford–Tate group** `MT(V)` of a rational Hodge structure `V` is the smallest `ℚ`-algebraic
  subgroup of `GL(V)` whose real points contain the image of the Deligne torus `𝕊 = Res_{ℂ/ℝ}𝔾_m` acting
  through the Hodge decomposition. Its invariants in tensor spaces of `V` are the Hodge classes
  `[memory, standard]`.

### Search (25 Nov 2026)
Local, full file counts (no truncation), TauCeti `main` `522d48f` and its Mathlib `31ce06e`:

| Term | TauCeti files | Mathlib files | What the hits are |
|---|---|---|---|
| `MumfordTate`, `mumfordTate` | 7 | 0 | `Geometry/Hodge/MumfordTate.lean`, `Algebra/AlgebraicGroup/DeligneTorus/MumfordTate/` (6 files) |
| `HodgeConjecture`, `hodgeConjecture` | 0 | 0 | — |
| `cycleClass` | 32 | 0 | classes in Chow groups and in Galois cohomology; none into Hodge or Betti cohomology |
| `weilClass`, "Weil class" | 1 | 0 | Weil divisor classes (`CartierDivisor/Factorial.lean`), not Weil Hodge classes |
| `Kuga`, `KugaSatake`, `Shioda`, `ShiodaInose` | 0 | 0 | — |
| `NeronSeveri`, `picardNumber`, "transcendental lattice" | 0 | 0 | — |
| "Noether–Lefschetz", "special cycle", "absolutely Hodge", "Lefschetz (1,1)" | 0 | 0 | — |
| `Kudla` | 7 | 0 | Kudla's local splitting and Schwartz-space dilations, not Kudla–Millson |
| `Plücker`, `plucker` | 47 | 0 | `Topology/Grassmannian/Plucker.lean` (`pluckerMap`, injective, continuous), exterior powers, Arakelov heights of subspaces |
| `HodgeStructure` | 61 | 0 | `Geometry/Hodge/` (36 entries at `main`) |
| `AlgebraicCycle` | (Chow) | 1 | Mathlib `AlgebraicGeometry/AlgebraicCycle/Basic.lean`; TauCeti `AlgebraicGeometry/AlgebraicCycle/` (4) and `Chow/` (11): `CH_k(X)` by rational equivalence (Stacks 42.19, Fulton §1.3) |
| singular cohomology; Künneth; cup product | 166; 69; 249 | 0 | TauCeti `AlgebraicTopology/` |

`ls` of TauCeti `AlgebraicGeometry/` also shows `K3Surface/` (4 files: basic, symplectic, base change,
cyclic orbits), `AbelianVariety/` (16: Albanese, isogeny, endomorphisms, products), `IntersectionNumber/`
(16: Néron–Severi-type numerical classes, nef, exceptional curves), `Cohomology/` (coherent cohomology,
~90 files).

Remote (GitHub API, 25 Nov 2026):
- **`Paul-Lez/HodgeConjecture`** (Apache-2.0, last push 16 Oct 2026, Lean v4.35.0-rc4, Mathlib only, 461
  files). `HodgeConjecture/Statement.lean` defines `HodgeConjecture : Prop := ∀ (X : Over (Spec ℂ))
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ), Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p`,
  where the algebraic span comes from a genuine fundamental class `Cycle.FundamentalClass` built through
  cohomology with supports and local homology, and `Hdg^p` from the Hodge filtration of holomorphic de Rham
  cohomology. `[source, P]`
- **`google-deepmind/formal-conjectures`:** the port is open, not merged: #5538 "state the Hodge
  conjecture" (11 Sep), #5585 "re-port HodgeConjecture at 18ff3a1" and #5609 "add lemmas from the Hodge
  conjecture project" (8 Oct); #5607 closed. `[source, P]`
- **`AxiomMath/MMP`** (Lean v4.35.0): `MMP/AlgebraicGeometry/Chow/CycleClass.lean`, a cycle class map
  `MMP.Chow.cycleClass : Z_k(X) →+ H_{2k}(X)` into singular homology for complex schemes (push-forward of
  fundamental classes, Fulton §19.1). `[source, P]`
- **`AxiomMath/Stacks`** (Lean v4.35.0; `StacksFrontier` is AI-written and unreviewed): cycle classes for
  an abstract Weil cohomology (`WeilCohomology/Concrete/CycleClass*.lean`) and in algebraic de Rham
  cohomology (`WeilDeRham/`), the Hodge filtration and Hodge cohomology with cup products and Gysin maps
  (`DeRham/HodgeFiltration/`, `DeRham/HodgeCohomology/`, `DeRham/Gysin/`). No `HodgeStructure` found by code
  search. `[source, P]`

### Results
1. **The statement of the Hodge conjecture exists in Lean** (Paul-Lez), with a real cycle class map; and a
   second, independent cycle class map exists (AxiomMath MMP, into homology). Neither is in Mathlib or
   TauCeti, and neither is merged into formal-conjectures.
2. **Neither can be imported into `tau-track`:** both are on Lean v4.35.x with their own Mathlib, `tau-track`
   is on v4.37.0-rc1 with TauCeti's Mathlib. Neither connects to TauCeti's abstract `HodgeStructure`, which
   is what our S42 Lean uses.
3. **So stage 1 takes the algebraic classes as an input** (a sublattice), as planned: the bridge from a
   scheme's cycles to a TauCeti Hodge structure is the missing piece in the whole ecosystem, not only here.
4. **TauCeti now gives us the Mumford–Tate group** (as a Hopf ideal of `O(GL_V)`, with minimality
   `le_mumfordTateHopfIdeal_iff`, closed subgroups, conjugation), but not the theorem "Hodge classes are its
   invariants"; and Chow groups `CH_k(X)` of schemes. Stage 6 may use the first; nothing in S43 needs the
   second yet.
5. **Not found anywhere:** Néron–Severi groups and Picard numbers of surfaces, transcendental lattices,
   Kuga–Satake, Shioda–Inose, Weil (Hodge) classes, absolutely Hodge classes, Noether–Lefschetz loci,
   Kudla–Millson special cycles. These stay script-level or statements in S43.
6. **Reusable for stage 2:** TauCeti's Plücker map on Grassmannians and exterior powers; our own
   `HodgeStructures/WeightTwoPlucker.lean` (S42 9(b)) already computes in Plücker coordinates on `Λ²ℤ⁴`.

### Worked example: one statement, two libraries
For `M = E_i × E_i` and `k = 1`, Paul-Lez's statement reads `Hdg^1(M; ℚ) ≤ algebraicCycleClassSpan M 1`,
with `M` a scheme over `ℂ`; proving it there would need the analytic Hodge decomposition of that scheme.
Ours (stage 2) reads `rank(span of four Plücker vectors) = rank(hodgeClasses) = 4` on the lattice `Λ²ℤ⁴`
with the Hodge structure of `Z = i·1₂`, where the cycle classes are computed, not derived from the scheme.
The two meet exactly at the missing bridge of result 3.

## Stage 0(b): the literature, re-checked (25 Nov 2026)

Read directly, 25 Nov 2026: Kang 2016 (full text, the publisher's PDF); Miranda–Movasati–Rufino–Villaflor
arXiv:2609.27301v2 (full text); Markman arXiv:2502.03415v2 (§1.5–1.6); Schütt arXiv:0808.1061 (Ex. 7);
Ramón-Marí's arXiv abstract math/0505357; da Silva arXiv:2105.04695 (§2); the OpenAI repository
(`openai/math`: `README.md`, `CONTENTS.md`, `history.md`, commits, the Comparator challenge file). Everything
else in S43-NOTES §3 keeps the grade the survey gave it.

### Definitions
- **Characters of a Fermat variety.** `X_d^n : x₀^d + ⋯ + x_{n+1}^d = 0`, `n` even. A character is
  `α = (a₀, …, a_{n+1})`, `aᵢ ∈ {1, …, d−1}`, `∑aᵢ ≡ 0 mod d`; it indexes a line of `H^n_prim`. It is a **Hodge
  character** (the line is spanned by a Hodge class over `ℚ(ζ_d)`) iff `∑⟨taᵢ⟩ = d(n/2 + 1)` for every `t`
  prime to `d` (Shioda), `⟨x⟩` the representative in `{1, …, d−1}`. MMRV write `B_d^n` for the Hodge
  characters and `C_d^n ⊆ B_d^n` for the algebraic ones; the conjecture for `X_d^n` is `B_d^n = C_d^n`.
- **Linear (decomposable) characters** (Ran, Shioda; MMRV Def. 3.6): `α` whose entries can be paired,
  `⟨a_{σ(2i)}⟩ + ⟨a_{σ(2i+1)}⟩ = d` for some permutation `σ`. Each is carried by a linear subspace
  `L = {x₀ − ζ_{2d}x₁ = x₂ − ζ_{2d}x₃ = ⋯ = 0}` of dimension `n/2` (MMRV Prop. 3.6, with the explicit class
  `[L]` from Villaflor Loyola 2022, Cor. 8.3). This is exactly the "pair-split" count of the scratch table.
- **Standard characters** (Aoki 1987, MMRV Def. 3.7): further algebraic characters for `d = p^k`, from the
  Aoki–Shioda varieties.
- **The inductive structure** (Shioda–Katsura 1979; as stated by Kang, diagram (2.1)): for `r + s = n` a rational
  map `φ : X_d^r × X_d^s ⇢ X_d^n` of degree `d`, `φ(x, y) = [y_{s+1}x₀ : ⋯ : y_{s+1}x_r : x_{r+1}y₀ : ⋯ : x_{r+1}y_s]`,
  resolved by blowing up `Y ≅ X_d^{r−1} × X_d^{s−1}`, followed by a quotient by `μ_d`. On characters it is the
  **join** `α ∗ β`.
- **Quasi-decomposable** (Shioda; MMRV §4.3): an indecomposable Hodge character `α` is quasi-decomposable if,
  for some linear `δ`, `α ∗ δ` is a join of non-linear Hodge characters of smaller length. Shioda's induction
  needs every indecomposable Hodge character to be quasi-decomposable.
- **The generalised Hodge conjecture** (Grothendieck's corrected form, as in Kang §2): the coniveau filtration
  (classes supported on subvarieties of codimension `≥ p`) equals the largest sub-Hodge structure of level
  `≤ i − 2p`. For `H^{2p}` and coniveau `p` it is the Hodge conjecture.

### Results (graded)
| Claim | Grade | Note |
|---|---|---|
| The conjecture holds for `X_d^n` with `d` prime or `d ≤ 20`, all `n` | `[source, P]` Kang, Remark 4.4; MMRV §4.3 | Shioda 1979, Ran 1980 |
| **The conjecture holds for every Fermat fourfold `X_d^4`, any `d`** | `[source, P]` Kang 2016, **Corollary 3.2** ("dimension three or four and any positive integer degree m"); MMRV Remark 3.9 | **The discrepancy is resolved.** Route: the generalised conjecture in codimension one for every `d` (Kang Thm 3.1, induction on `n` through the inductive structure with `r = 1`, starting from Lefschetz `(1,1)`), then Steenbrink's lemma (Kang Lemma 2.1: coniveau `p − 1` implies coniveau `p` in `H^{2p}`). Statement read; proof not audited. da Silva 2021 and Jumagulov 2026 treat some fourfolds as open; they do not engage with Kang |
| All `d < 65` except `44, 51, 52`, all `n`; smallest open case the sixfold `X_{44}^6`; sixfolds reduce to the exceptional tuples `ξ₄₄, ξ₅₁, ξ₅₂, ξ₆₈` (conjecturally) | `[source, P]` MMRV abstract, §1, Thm 4.4 | the Fermat frontier |
| Shioda's criterion first fails at `d = 33` | `[source, S]` (survey); not found in MMRV, which lists `ξ₃₃ = (1, 4, 16, 22, 25, 31)` and says Thm 1.1 settles `d = 28, 33, 35, 39, 55, 56, 57` | stage 3 checks it |
| The conjecture for all abelian fourfolds | `[source, P]` Markman Cor. 1.6.1 | Assembly: Thm 1.5.1 (Hodge–Weil classes on abelian sixfolds of Weil type with discriminant −1 are algebraic, every `K = ℚ(√−d)`); Schoen's degeneration (sixfolds → products of Weil fourfolds of any discriminant × abelian surfaces); Moonen–Zarhin (a simple fourfold's `H^{2,2}` is spanned by divisor products and Weil classes); isogeny invariance; Ramón-Marí for products of two abelian surfaces; Moonen–Zarhin for `B × E`. Method of Thm 1.5.1: Chern characters of sheaves (`K`-secant sheaves, Orlov's derived equivalence) that stay Hodge and deform with the Weil-type structure |
| The conjecture for every self-product of a K3 surface whose `End_Hdg(T)` is a CM field | `[source, P]` Ramón-Marí, abstract | **applies to `X × X` and all `Xⁿ`:** `End_Hdg(T_ℚ) = ℚ(i)`, a CM field, since `T ⊗ T` has Hodge classes of rank exactly 2 (`finrank_hodgeClasses_TT`, `[Lean]`) spanned by `id_T` and `ι` with `ι² = −1` (`iotaT_omega`, `[Lean]`) |
| `T(S) = diag(8, 8)`; Shioda–Inose model through `E_i, E_{4i}`; Kummer model `Km(E_i × E_{2i})`, defined over `ℚ` | `[source, P]` Schütt Ex. 7 (citing Inose for the 4-divisibility of `T`) | stage 5 |
| Hodge classes on products of elliptic curves are generated in degree 2 (divisors) | `[source, S]` Kahn arXiv:2303.06690 (as cited; Imai 1976, Tate, Murasaki); Kahn's abstract does not state it | stage 5 |
| "CM abelian ⇒ Fermat varieties" | **not found in a source read**; da Silva Thm 2.30 (Shioda) gives the converse direction (Fermat ⇒ abelian varieties of Fermat type). A route from sourced ingredients: products of Fermat curves ⇐ products of their (CM) Jacobians; the inductive structure; Kang Lemma 2.3 (surjective morphisms transfer the conjecture, Lewis 13.6) `[hand]` | not used as a fact |
| "CM abelian ⇒ `X × X`" | not needed: Ramón-Marí proves `X × X` directly. Via `X = Km(E_i × E_{2i})` it would also follow `[hand]` | — |
| The 2026 claim for CM abelian varieties | **recorded, not checked.** `openai/math` (README, `CONTENTS.md`, `history.md`): manuscript 30 Sep, revised 6 Oct; "A Lean formalization was added" (26 Oct); the Comparator challenge's namespaces aligned with "the Lean solution" (29 Oct). The challenge states `Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p` for every smooth projective integral `X` over `ℂ` with a group structure and complex multiplication on `H¹`, in the Paul-Lez style. Withdrawn 6–7 Oct: Kuga–Satake algebraicity for K3 surfaces, the conjecture for products of K3 surfaces. We have not built it; no independent verification found | `[source, P]` for what the repository says |
| Voisin's post (12 Sep 2026): Markman's work "a big recent progress"; the conjecture open | `[source, P via survey]` | — |

### Worked example: Kang's route on the fourfold `Y = X_4^4`
`n = 4`, `r = 1`, `s = 3`: the inductive structure maps a blow-up of `X_4^1 × X_4^3` onto `Y`. Codimension one
(Kang Thm 3.1): every class in `H⁴(Y)` of level `≤ 2` is supported on a divisor, by induction from Lefschetz
`(1,1)` on surfaces. The Hodge classes of `H⁴(Y)` have level 0 (type `(2,2)`), so they are supported on a
divisor `D ⊂ Y`; Steenbrink's lemma then puts them on surfaces in `D`: algebraic. Our numbers agree: the 142
Hodge classes of `Y` `[Lean decide, S42 8(e)]` are spanned by the 960 planes `[script]`, explicit surfaces
that this abstract argument does not name.

## Stage 1: the conjecture as a statement on our objects (Lean, 25 Nov 2026)

`tau-track/TauTrack/HodgeStructures/HodgeConjectureFor.lean` (general), `FermatVarieties/HodgeConjectureInstances.lean` (instances). Builds,
no `sorry`, axioms `propext, Classical.choice, Quot.sound`. All `[Lean]`.

Search (25 Nov 2026): stage 0(a) for the conjecture and cycle class maps (none importable). Mathlib:
`rank_quotient_add_rank_of_isDomain` (rank–nullity over a domain), `rank_eq_zero_iff` (rank zero ⇔ every
element is killed by a nonzero scalar), `Submodule.comapSubtypeEquivOfLe`. TauCeti `main`:
`HodgeStructure.tensorProduct` on lattice Hodge structures, with `tensorProduct_F`, `tensorProduct_piece`
(`Geometry/Hodge/TensorProduct/Basic.lean`).

### Definitions
- **Algebraic classes as an input.** For a Hodge structure `hs` of weight `n` on a lattice `V` (think
  `V = H^{2k}(M, ℤ)/torsion`), a submodule `Alg ⊆ V` stands for the span of the classes of subvarieties.
  Nothing in our libraries computes it from `M` (stage 0(a)), so it is an argument.
- `HodgeConjectureFor hs k Alg`: `Alg ⊆ hodgeClasses hs k` and **every Hodge class has a nonzero integer
  multiple in `Alg`**. This is "`Alg` spans the Hodge classes over `ℚ`" with no `ℚ` in sight: `m·x ∈ Alg`
  means `x = (1/m)·(m·x)` is a rational combination of algebraic classes.
- `IntegralHodgeConjectureFor hs k Alg`: `Alg = hodgeClasses hs k` (span over `ℤ`).

### Results
1. `IntegralHodgeConjectureFor.hodgeConjectureFor`: the integral form implies the rational one (take
   `m = 1`).
2. `hodgeConjectureFor_iff_finrank`: **for a finite lattice the rational form is an equality of ranks**:
   if `Alg ⊆ hodgeClasses hs k`, then `HodgeConjectureFor hs k Alg ↔ rank Alg = rank (hodgeClasses hs k)`.
   Rank–nullity over `ℤ` gives `rank(Hdg/Alg) + rank Alg = rank Hdg`, and `rank(Hdg/Alg) = 0` exactly when
   every element of the quotient is torsion, which is the multiple condition. This is the precise form of
   what S41 and S42 checked: "404 = 404" and "142 = 142" are this criterion.
3. `hodgeConjectureFor_of_equiv`: the conjecture transfers along any isomorphism of the Hodge classes with
   those of a model; only the rank enters.
4. `hodgeConjectureFor_of_equiv_kunnethModel`: **the Hodge conjecture for `H⁴(X × X)`** from three named inputs: `hKunneth`
   (Künneth and the Hodge types, the S42 9(d) model), `hAlgHodge` (cycle classes are Hodge classes, a
   theorem in geometry not available here), `hAlg` (rank 404 of the explicit cycles, `[script]`
   `fermat_quartic_table.py`).
5. `yModel`, `finrank_hodgeClasses_yModel`: **a model of `H⁴(Y)` with 142 Hodge classes**: a pure `(2,2)`
   piece of rank 142 and a `(3,1) + (1,3)` piece of rank 42 (Hodge numbers `(0, 21, 142, 21, 0)`, `b₄ = 184`;
   the 21/141/21 primitive counts and the Galois stability of the middle level are `[Lean decide]`, S42
   8(e)). `hodgeConjectureFor_of_equiv_yModel`: the conjecture for `H⁴(Y)` from `hY`, `hAlgHodge` and `hAlg` (rank 142 of
   the 960 planes, `[script]` `s42_evidence.py`, `fermat_fourfold.py`).

**Not done: Künneth as a functor.** TauCeti `main` has `HodgeStructure.tensorProduct` for lattice Hodge
structures, so `H⁴(X × X) = ⊕ Hᵃ(X) ⊗ H^{4−a}(X)` could be built from Hodge structures on `H²(X)` rather than
from typed pieces. That needs an explicit identification of TauCeti's `hodgeT ⊗ hodgeT` (on the tensor
lattice) with our `hodgeTT` (on `ℤ⁴`, S42 9(c)), compatible with conjugation. Listed under open problems as
optional; nothing later in S43 depends on it.

### Worked example: rational but not integral
On `T ⊗ T` (S42 9(c)) the Hodge classes are `ℤ(e₁₁ + e₂₂) ⊕ ℤ(e₁₂ − e₂₁)`, rank 2. Suppose the cycles only
reached `Alg = 8·Hdg`, the lattice `8ℤ[ι]` that S42 stage 7 found for the integral Hodge classes lying in
`T ⊗ T` with the true form `diag(8, 8)` `[script]`. Then every Hodge class `x` has `8x ∈ Alg`, the ranks are
`2 = 2`, and `HodgeConjectureFor` holds; but `Alg ≠ Hdg` (index `8² = 64`), so `IntegralHodgeConjectureFor`
fails for this `Alg`. The two forms separate exactly by a finite index, here `64 = |A_T|`.

## Stage 2: cycle classes of subtori; the integral Hodge conjecture for `E_i × E_i` (Lean, 25 Nov 2026)

`tau-track/TauTrack/CyclesOnTori/Subtori.lean`. Builds, no `sorry`, axioms `propext, Classical.choice, Quot.sound`.
All `[Lean]`.

Search (25 Nov 2026): TauCeti `Topology/Grassmannian/Plucker.lean` (`pluckerMap` on Grassmannians over a
field) and exterior-power Plücker coordinates exist (stage 0(a)); our S42 9(b) file already works in the six
Plücker coordinates of `Λ²ℤ⁴` with the Hodge structure `hodgeI` of `Z = i·1₂`, so this stage builds on that
directly. No subtorus or cycle-class statement in Mathlib or TauCeti.

### Definitions
- **The abelian surface** `A = ℂ²/(ℤ² + iℤ²) = E_i × E_i`. Its first homology `H₁(A, ℤ) = ℤ⁴` has basis
  `e₁, e₂` (the real directions of the two factors) and `e₃ = Je₁`, `e₄ = Je₂` (the imaginary ones); `J` is
  multiplication by `i`, the matrix `Matrix.J` of S42 (`mulVec_J_eq_Jz`), with `J² = −1` (`Jz_Jz`).
- **The class of a 2-torus.** A rank-2 sublattice `span(u, v) ⊂ ℤ⁴` spans a real plane in `ℝ⁴`; its image in
  `A` is a 2-dimensional real torus. Its class in `H₂(A, ℤ) = Λ²ℤ⁴` is the **Plücker vector** `u ∧ v`, with
  coordinates `v_{ab} = u_a v_b − u_b v_a` (`pluckerZ`). Changing the basis of the sublattice multiplies it by
  the determinant, `±1`.
- **Complex subtorus.** The torus is a complex curve in `A` (an elliptic curve, hence an algebraic cycle)
  exactly when its plane is `J`-stable: `J` maps `span(u, v)` to itself.
- **Hodge classes of `A` in degree 2** (S42 9(b)): `v₁₂ = v₃₄` and `v₁₄ = v₂₃`, a lattice of rank 4.

### Results
1. `pluckerZ_Jz_mem`: **`u ∧ Ju` is a Hodge class for every `u`**: for `u = (a, b, c, d)`,
   `v₁₂ = v₃₄ = bc − ad` and `v₁₄ = v₂₃ = ab + cd`.
2. `pluckerZ_mem_of_Jz_mem_span`: **a `J`-stable plane gives a Hodge class**: if `u ≠ 0` and
   `Ju = αu + βv`, then `u ∧ v` is a Hodge class. Indeed `u ∧ Ju = β(u ∧ v)`, and `β ≠ 0` (otherwise
   `J²u = α²u`, but `J²u = −u`, so `(α² + 1)u = 0`); the Hodge classes are saturated (S42 9(a)), so `u ∧ v` is
   one. This is "complex subtori are algebraic and their classes are Hodge" on `A`.
3. `pluckerZ_e₁_e₂_not_mem`: **a real torus that is not complex is not Hodge**: `span(e₁, e₂)` has
   `v₁₂ = 1 ≠ 0 = v₃₄`.
4. `span_fourCurves_eq_hodgeClasses_hodgeI`: **the classes of `E × 0`, `0 × E`, the diagonal `Δ` and the graph `Γ_i` of
   multiplication by `i` span the Hodge classes over `ℤ`**: with `(p, q, r, s) = (v₁₂, v₁₃, v₂₄, v₁₄)`, a Hodge
   class is `x = (q + p − s)[E × 0] + (r + p − s)[0 × E] + s[Δ] − p[Γ_i]`. So `IntegralHodgeConjectureFor` holds
   for `hodgeI` in degree 2 with explicit cycles, and with it the rational form (`span_fourCurves_rational_hodgeClasses_hodgeI`).

This is the Lefschetz `(1,1)` theorem on one abelian surface, made explicit: every Hodge class is an integer
combination of four elliptic curves. On a general abelian surface the Hodge classes have rank 1 (the
polarisation only); on `E_i × E_i` the extra symmetry `i` raises it to 4, and the graph of `i` is the cycle
that the symmetry provides. **Four curves give everything**: see the key fact at the top of this file for
where the later stages use it.

### Worked example
The graph of `i` is `{(z, iz)}`; in `H₁` it is spanned by `u = e₁ + e₄` and `Ju = e₃ − e₂`. Its Plücker
vector (`classGraphI_eq`) is `e₁₃ − e₁₂ − e₃₄ + e₂₄`: `v₁₂ = −1 = v₃₄`, `v₁₄ = 0 = v₂₃`, a Hodge class. In the
coordinates `(p, q, r, s)` the four cycles are `(0,1,0,0)`, `(0,0,1,0)`, `(0,1,1,1)`, `(−1,1,1,0)`; the
coefficients `−1` on `Γ_i` (for `p`) and `1` on `Δ` (for `s`) make the matrix unimodular. The real torus
`span(e₁, e₂)`, by contrast, has `v₁₂ = 1`, `v₃₄ = 0`: it carries flux of type `(2,0) + (0,2)`.

## Stage 3: Hodge characters of Fermat varieties (script and Lean `decide`, 25 Nov 2026)

`scripts/numerics/fermat_hodge_characters.py` (standard library, exact, under a second, exits 0) and
`tau-track/TauTrack/FermatVarieties/SexticSurface.lean` (`decide`; axioms `propext, Classical.choice, Quot.sound`).

Search (25 Nov 2026): S42 `FermatVarieties/Characters.lean` (`fermatChars`, `charLevel`); no Hodge-character or
decomposability code in Mathlib or TauCeti (stage 0(a)). Definitions from MMRV arXiv:2609.27301 §3–4 (read in
stage 0(b)).

### Definitions
- A **tuple** of degree `d` and length `ℓ` is `α = (a₁, …, a_ℓ)`, `aᵢ ∈ {1, …, d−1}`. For `ℓ = n + 2` with
  `∑aᵢ ≡ 0 mod d` it is a **character** of the Fermat variety `X_d^n`, indexing one line of `H^n_prim` (the
  `μ_d`-actions on the coordinates split the cohomology into such lines).
- **Hodge** (Shioda; MMRV Def. 3.9): `|tα| := ∑⟨taᵢ⟩ = dℓ/2` for every `t` prime to `d` (`⟨x⟩` the
  representative in `{1, …, d−1}`). For `t = 1` this says the line has type `(n/2, n/2)`; for the other `t`,
  that its Galois conjugates do too, so the line is spanned by a **rational** Hodge class. Odd `ℓ` is allowed
  when `d` is even (then `∑aᵢ ≡ d/2`); `ε_d = (d/2)` is the Hodge tuple of length 1.
- **Linear** (Ran, Shioda; MMRV Def. 3.6, Remark 4.6): the entries split into pairs `a + b ≡ 0` and singletons
  `d/2`. A linear character is carried by a linear subspace of `X_d^n` (the classes of S42's 48 lines and 960
  planes are of this kind).
- **Join** (MMRV Def. 3.4): concatenation `α ∗ β`; geometrically the inductive structure
  `X^r × X^s ⇢ X^{r+s}` (Shioda–Katsura). Deleting a Hodge sub-tuple from a Hodge tuple leaves a Hodge tuple.
  **Join-decomposable**: some proper sub-multiset is Hodge. **Indecomposable**: none is.
- **Quasi-decomposable** (Shioda; MMRV §4.3): an indecomposable `α` such that, for some pair `(b, d−b)`, the
  tuple `α ∗ (b, d−b)` splits into Hodge tuples none of which is linear. Shioda's induction (from `n ≥ 4`)
  needs every indecomposable Hodge character to be quasi-decomposable.
- **Standard characters** (Aoki; MMRV Def. 3.7): for `d = pk`, `p` prime, `k ≥ 3`,
  `s_{p,i} = (i, k+i, 2k+i, …, (p−1)k+i, d − pi)`; algebraic by Aoki's construction.

### Results `[script]` (the counts are of characters, i.e. dimensions of eigenspaces)
| `d` | `X_d^2`: Hodge / linear / join-dec. / indec. (quasi-dec.) | `X_d^4`: Hodge / linear / join-dec. / indec. (quasi-dec.) |
|---|---|---|
| 4 | 19 / 19 / 0 / 0 | 141 / 141 / 0 / 0 |
| 5 | 36 / 36 / 0 / 0 | 400 / 400 / 0 / 0 |
| 6 | 85 / 61 / 24 / 0 | 1751 / 1001 / 750 / 0 |
| 8 | 175 / 127 / 48 / 0 | 5881 / 3301 / 2580 / 0 |
| 9 | 216 / 168 / 0 / 48 (0) | 8000 / 5120 / 2880 / 0 |
| 12 | 643 / 331 / 168 / 144 (144) | 52991 / 15101 / 37890 / 0 |
| 15 | 834 / 546 / 0 / 288 (0) | 78260 / 32900 / 43200 / 2160 (2160) |
| 18 | 1657 / 817 / 312 / 528 (480) | 264671 / 61601 / 196590 / 6480 (6480) |
| 24 | 3079 / 1519 / 504 / 1056 (1056) | 745211 / 159941 / 557550 / 27720 (27720) |

(full table for `3 ≤ d ≤ 24` in the script output.)
1. **All Hodge characters are linear exactly when `d = 4`, `d` is prime, or `gcd(d, (n+2)!) = 1`**, for
   `n = 2, 4`, `d ≤ 24`: Aoki's theorem (MMRV Thm 3.1) `[source, P]`, reproduced. The scratch observation of
   the S43 notes ("prime or 4") is this theorem in our range.
2. **Lean** `[Lean decide]`: the Fermat sextic surface has 85 Hodge characters (`card_hodge_sextic_surface`),
   24 not linear (`card_nonlinear_hodge_sextic_surface`).
3. **Degree 6 needs no new cycles beyond joins**: on `X_6^4`, all 750 non-linear Hodge characters are joins of
   shorter Hodge tuples (no indecomposable ones). Indecomposable characters of fourfolds first appear at
   `d = 15`.
4. **Consistent with Shioda's theorem**: for every `d ≤ 24`, every indecomposable Hodge character of a Fermat
   fourfold is quasi-decomposable (asserted). (On surfaces some are not, e.g. 48 at `d = 9`; they are
   algebraic by Lefschetz `(1,1)`, and Shioda's induction does not need them.)
5. **The first failure of quasi-decomposability on fourfolds is at `d = 25`**, on exactly four characters:
   Aoki's standard characters `s_{5,i} = (i, 5+i, 10+i, 15+i, 20+i, 25−5i)`, `i = 1, …, 4`. They are algebraic
   (Aoki 1987; `d = 5²` is a prime power, MMRV Cor. 4.3). The survey's "Shioda's criterion fails first at
   `m = 33`" is **not confirmed**: under MMRV's restatement it fails at 25, where Aoki's standard cycles take
   over. (33 is the first degree in MMRV Table 2 whose exceptional tuple has length 6.)
6. **The exceptional tuples** `ξ₃₃ = (1, 4, 16, 22, 25, 31)₃₃`, `ξ₄₄ = (8, 11, 15, 19, 27, 31, 43)₄₄` (and its
   lift to degree 132), `ξ₅₁`, `ξ₅₂` (lifted, degrees 102 and 156): each is a Hodge tuple, indecomposable, and
   not quasi-decomposable. These are what remains of the conjecture for Fermat varieties after linear,
   standard and join constructions (Aoki); `ξ₄₄, ξ₅₁, ξ₅₂, ξ₆₈` are the open ones (MMRV), and the sixfold
   `X_{44}^6` is the smallest open Fermat case. (`ξ₆₈` has no printed representative.)

Proved and open, plainly: every entry of the table (`d ≤ 24`, `n = 2, 4`) is a **proved** case (surfaces:
Lefschetz; fourfolds: Kang 2016 for all `d`, Shioda for `d ≤ 20`); the open cases begin in dimension 6, degree
44.

### Worked example
`(1, 3, 4, 4)` mod 6 on the sextic surface: `|α| = 12 = 6·4/2`, and `5·α = (5, 3, 2, 2)`, `|5α| = 12`: Hodge.
It is not linear: `3 = d/2` may stand alone, but then `1, 4, 4` cannot be paired into sums `≡ 0`. It is a join: `ε₆ ∗ (1, 4, 4)`, where
`(1, 4, 4)` has `|·| = 9 = 6·3/2` and `5·(1, 4, 4) = (5, 2, 2)`, `|·| = 9`: a Hodge tuple of odd length. So the
class lives on the join of a point-like piece and a "curve-like" piece of the inductive structure, not on a
line. At `d = 25` the standard character `(1, 6, 11, 16, 21, 20)` has no Hodge sub-tuple at all, and adding any
pair `(b, 25 − b)` does not split it into non-linear pieces: Shioda's induction stops, and Aoki's explicit
cycle is what carries it.

## Stage 4: cycle classes of lines and planes, by periods (script, 25 Nov 2026)

`scripts/numerics/linear_cycle_periods.py`, standard library, about 5 s, exits 0. `[script]` unless tagged.

### Definitions
- **Primitive part.** For `X_d^n ⊂ ℙ^{n+1}` with hyperplane class `h`, a class `[Z] ∈ H^n` splits as
  `[Z] = ((Z·h^{n/2})/d)·h^{n/2} + [Z]₀`, where `[Z]₀` is orthogonal to `h^{n/2}` (`d = h^n`).
- **Character coordinates.** `H^n_prim(X_d^n, ℂ)` has a basis `ω_α` of eigenvectors of `μ_d^{n+2}`, one per
  character `α` (Griffiths' basis of residues of the Fermat form). Writing `[Z]₀ = ∑ c_Z(α) ω_α`, the
  coordinates `c_Z(α)` are, up to normalisation, the **periods** of `Z` against the forms dual to `ω_α`: how
  much of each eigenline the cycle carries. A class is Hodge exactly when it has no component on characters
  of other Hodge types.
- **Linear subspaces.** For a perfect matching of the coordinates into pairs `(p_j, q_j)` and odd `c_j`,
  `L = {x_{p_j} = ζ₈^{c_j} x_{q_j}}` (`(ζ₈^c)⁴ = −1`): 3·4² = 48 lines on `X = X_4^2`, 15·4³ = 960 planes on
  `Y = X_4^4`.
- **The coefficient rule** (Villaflor Loyola 2022, Cor. 8.3, as quoted in MMRV Prop. 3.6 `[source, P via
  MMRV]`, moved by the symmetries): `c_L(α) = ε_M ∏_j ζ₈^{c_j α_{q_j}}` if `α_{p_j} + α_{q_j} = 4` for every pair,
  and `0` otherwise; `ε_M` is the sign of the permutation `(p₀ q₀ p₁ q₁ …)` (found in C below).

### Results
A. **Supports**: each line's class lies on exactly 9 characters and each plane's on 27, all of them Hodge
   characters (the paired ones); together they cover all 19 (resp. 141) Hodge characters. The primitive
   parts of all the subspaces sum to zero.
B. **Ranks**: the coefficient matrices (48 × 19 and 960 × 141) have full rank **19** and **141** (modulo the
   prime `p = 2³² + 81 ≡ 1 mod 8`, with `ζ₈` sent to an element of order 8; reduction cannot raise the rank, so
   this is the rank over `ℚ(ζ₈)`). With `h` (each subspace has `h`-component `h^{n/2}/4`, and the primitive
   parts sum to zero, so `h` is in the span) the subspaces span **20** and **142** dimensions: `NS(X)` and the
   plane lattice of S42, recovered from periods instead of intersection numbers.
C. **The intersection form in character coordinates**: one weight `W(α) = −1/4` for every Hodge character
   and the permutation signs reproduce S41's whole intersection matrix of the 48 lines (residual `2·10⁻¹⁶`):
   `L·L′ = 1/4 − (1/4) ∑_α ε ε′ ζ₈^{e_L(α) − e_{L′}(α)}`.
D. **The planes, entry by entry**: the same formula with the sign of the middle dimension flipped,
   `P·P′ = 1/4 + (1/4) ∑_α ε ε′ ζ₈^{e_P(α) − e_{P′}(α)}`, equals the geometric intersection number (`7, −2, 1, 0`
   for the same plane, meeting in a line, in a point, disjoint) for all 460,320 pairs; every row sums to 240.
   Each plane meets 33 others in a line, 299 in a point, and misses 627.

So the algebraic side of the conjecture for `X` and `Y` is now written in the same coordinates as the Hodge
side: a cycle is a vector of periods on the character lines, the Hodge condition is "supported on Hodge
characters", and the conjecture is "these vectors span the Hodge lines". For `d = 4` the lines and planes do
it alone (stage 3: all Hodge characters are linear).

### Worked example
`L = {x₀ = ζ₈x₁, x₂ = ζ₈x₃}` and `L′ = {x₀ = ζ₈x₁, x₂ = ζ₈³x₃}` (same pairing, `ε = ε′`). Both are supported on the 9
characters `(4−i, i, 4−j, j)`, `i, j ∈ {1, 2, 3}`, with `c_L = ζ₈^{i+j}` and `c_{L′} = ζ₈^{i+3j}`.
- `L·L = 1/4 − 9/4 = −2`: a smooth rational curve on a K3 surface.
- `L·L′ = 1/4 − (1/4)·∑_{i,j} ζ₈^{−2j} = 1/4 − (1/4)·3·(ζ₈^{−2} + ζ₈^{−4} + ζ₈^{−6}) = 1/4 − (1/4)·3·(−1) = 1`: they meet in
  one point (`x₀ = ζ₈x₁`, `x₂ = x₃ = 0`).
Nine roots of unity per line encode its whole position in `H²`.

## Stage 5: the bridge to abelian surfaces: `E_i × E_{Ni}`, Shioda–Inose and Kummer (Lean + script, 25 Nov 2026)

`tau-track/TauTrack/CyclesOnTori/NeronSeveriProduct.lean`: builds, no `sorry`, axioms `propext, Classical.choice, Quot.sound`.
`scripts/numerics/shioda_inose.py`: standard library, exact over `ℚ(i)`, under a second, exits 0.

Search (25 Nov 2026, with stage 0(a)): no Kummer surface, Shioda–Inose structure or Kuga–Satake construction in
Mathlib or TauCeti (TauCeti's "Kummer" files are Kummer theory of fields). What exists and is reused: TauCeti's
weight-one Hodge structure of a complex structure, our `siegelHodgeStructure` and S42's `mem_F_one_siegel_iff`
(9(b)), S42's `k3HodgeStructure`, `plucker`, `omega1`.

### Definitions
- **The Siegel point** `Z_N = diag(i, Ni)` (`siegelPointN`) and the abelian surface `A_N = E_i × E_{Ni}`,
  `E_τ = ℂ/(ℤ + τℤ)`. Its lattice `ℤ⁴` has `e₁, e₂` (the real periods) and `e₃, e₄` (the periods `i`, `Ni`);
  `H^{1,0}` is the `i`-eigenspace of the complex structure `J_Z` (S42 9(b)).
- **Néron–Severi lattice** `NS(A)`: the Hodge classes in `H²(A, ℤ) = Λ²ℤ⁴` (all algebraic, by Lefschetz
  `(1,1)`). **Transcendental lattice** `T(A) = NS(A)^⊥`, a lattice with a Hodge structure of its own.
- **Intersection form.** In these coordinates it is `−wedgeZ`, where `wedgeZ(x, y)` is the coefficient of
  `e₁ ∧ e₂ ∧ e₃ ∧ e₄` in `x ∧ y` (the sign: three independent checks in script A).
- **Kummer surface** `Km(A)`: resolve the 16 singular points of `A/±1`; a K3 surface with
  `T(Km A) = T(A)(2)` (form multiplied by 2) `[source, S]` (Morrison 1984; Schütt Ex. 7).
- **Shioda–Inose structure** `[source, S]` (Morrison 1984): a K3 surface `X` with an involution whose quotient
  resolves to `Km(A)`, so that `T(X) ≅ T(A)` by an algebraic correspondence. **Singular K3 surfaces** (`ρ = 20`)
  correspond to positive definite even binary forms `T` (Shioda–Inose 1977) `[source, S]`.

### Results
1. **`Λ²` of the Siegel Hodge structure at `diag(i, Ni)`** `[Lean]`: `omegaN_mem_F_one`: `ω₁ = e₁ − ie₃` and
   `ω₂ = Ne₂ − ie₄` lie in `H^{1,0}(siegelHodgeStructure Z_N)`; `plucker_omegaN`:
   `ω₁ ∧ ω₂ = Ω_N = Ne₁₂ − ie₁₄ + Nie₂₃ − e₃₄`; `omegaN_one`: at `N = 1` this is S42's `Ω₀`; `hodgeN`: the
   weight-two Hodge structure with `(2,0)`-line `ℂΩ_N`.
2. **`NS(E_i × E_{Ni})`** `[Lean]`: `mem_hodgeClasses_N`: the Hodge classes are the `x` with `x₁₂ = Nx₃₄` and
   `x₂₃ = Nx₁₄`; `finrank_hodgeClasses_N`: rank 4, free coordinates `(x₃₄, x₁₃, x₂₄, x₁₄)`. `[script]`: on the
   basis `f₁ = Ne₁₂ + e₃₄`, `e₁₃`, `e₂₄`, `f₂ = e₁₄ + Ne₂₃` the intersection form is `U ⊕ ⟨−2N⟩ ⊕ ⟨−2N⟩`, of
   signature `(1, 3)` (the Hodge index theorem).
3. **`T(E_i × E_{Ni})`** `[Lean]`: `perp_hodgeClasses_iff`: `T = ℤt₁ ⊕ ℤt₂` with `t₁ = e₃₄ − Ne₁₂`,
   `t₂ = e₁₄ − Ne₂₃`; `wedgeZ_tN`: Gram `diag(−2N, −2N)` for `wedgeZ`, so **`T ≅ diag(2N, 2N)`**;
   `omegaN_eq_T`: **`Ω_N = −(t₁ + it₂)`**, the period of `T` is `[1 : i]`, fixed by the rotation
   `t₁ ↦ t₂ ↦ −t₁` (complex multiplication by `ℤ[i]`). `[script]`: `[Λ²ℤ⁴ : NS ⊕ T] = 4N²`, glued by
   `e₁₂ = (f₁ − t₁)/2N`, `e₂₃ = (f₂ − t₂)/2N`; `q_NS = −q_T` on the discriminant groups `(ℤ/2N)²`.
4. **The Fermat quartic** `[Lean]` + `[script]` + `[source]`: `wedgeZ_tN_four`: `T(E_i × E_{4i}) = diag(8, 8)`,
   which is `T(X)` (S42 stage 7, `fermat_glue.py`); Schütt's formula `τ = (−b + √D)/2a`, `τ′ = (b + √D)/2` for
   `T = (2a b; b 2c)` gives back `τ = i`, `τ′ = Ni` for every `N` (script B). `wedgeZ_tN_two`:
   `T(E_i × E_{2i}) = diag(4, 4)`, and the Kummer construction doubles it to `diag(8, 8)`. By the Shioda–Inose
   classification (`[source, S]`), **`X ≅ Km(E_i × E_{2i})`, and `X` has a Shioda–Inose structure with
   `E_i × E_{4i}`** (Schütt Ex. 7 `[source, P]`). Only `N = 4` (Shioda–Inose) and `N = 2` (Kummer) give
   `diag(8, 8)` (script B).
5. **Products of `E_i`: the character count** `[script]`: at `Z = diag(i, i, i, i)` (`E_i⁴`) and at
   `Z = diag(i, 4i, i, 4i)` (`(E_i × E_{4i})²`), the rational Hodge classes in `H², H⁴, H⁶` have dimensions
   **16, 36, 16 = C(4, p)²**: the number of characters `w_S ∧ w̄_T` with `|S| = |T| = p`, where `w_k` spans
   the `χ`-eigenline of `ℤ[i]` on the `k`-th factor. **Products of two classes of `H²` span all 36 classes of
   `H⁴`** (divisors generate, as Imai and Tate show in general for products of elliptic curves, `[source, S]`).
6. **Four curves give everything, on `E_i⁴`** `[script]`: `E × 0`, `0 × E`, `Δ`, `Γ_i` placed on each of the six
   pairs of factors are 16 distinct elliptic curves (4 axes, 6 diagonals `Δ_{jk}`, 6 graphs `{z_k = iz_j}`). Their
   classes `u ∧ Ju` span the **integral** Hodge classes of `Λ²ℤ⁸ = H₂(E_i⁴, ℤ)` (rank 16, every elementary
   divisor 1), and the 120 classes `u ∧ Ju ∧ v ∧ Jv` (the abelian surfaces `E_u + E_v`, with multiplicity) span
   the **integral** Hodge classes of `Λ⁴ℤ⁸ = H₄(E_i⁴, ℤ)` (rank 36, every elementary divisor 1). So the integral
   Hodge conjecture holds for curves and for surfaces on `E_i⁴`, with cycles built from the four curves alone.
7. **`X × X` by characters** `[script]`: of the 21 primitive characters of `X = X_4^2`, 19 are Hodge; the Hodge
   classes of `H⁴(X × X)` number `2 + 20·20 + 2 = 404`, matching S42 9(d) (`finrank_hodgeClasses_of_equiv_kunnethModel`, `[Lean]`,
   conditional on Künneth). The two transcendental ones, `(1111) ∗ (3333)` and `(3333) ∗ (1111)`, are Hodge and
   **linear** characters of length 8 (pairs `1 + 3 = 4`): Shioda's inductive structure carries them to linear
   cycles on `X_4^6`. The symmetry `σ: x₀ ↦ ix₀` acts on `(1111)` and `(3333)` by `i` and `−i`.

### The Hodge conjecture for `X × X` in degree 4, three ways
`H⁴(X × X)` has Hodge classes `(H⁰ ⊗ H⁴ ⊕ H⁴ ⊗ H⁰) ⊕ (NS ⊗ NS) ⊕ (T ⊗ T)` of ranks `2 + 400 + 2` (S42 9(d)).
The first two pieces are points and products of divisors, so algebraic. Everything rests on the rank-2 piece
`T ⊗ T`, spanned by `id_T` and the complex multiplication `ι` (S42 9(c), `finrank_hodgeClasses_TT`, `[Lean]`).
- **Directly, by the symmetry** `[hand]`: the diagonal `Δ_X` has `T ⊗ T`-component `id_T`; the graph `Γ_σ` of
  `σ` has `T ⊗ T`-component `σ*|_T`, which acts by `i`, `−i` on the two eigenlines (result 7), so it is `±ι`.
  The other Künneth components of `Δ_X` and `Γ_σ` lie in the first two pieces (`σ*` preserves `NS` and `T`, so
  there is no `NS ⊗ T` part), which are algebraic; subtracting them, `id_T` and `ι` are algebraic. **This is
  the four-curve pattern one level up**: on `E_i × E_i` the new classes came from `Δ` and the graph of `i`; on
  `X × X` they come from `Δ_X` and the graph of the symmetry that acts on `T` as `i`. It works for `X` because
  `ℤ[i]` is realised by automorphisms.
- **Through `E_i × E_{4i}`** (`[source, S]` + `[script]`): the Shioda–Inose correspondence is algebraic and
  gives a Hodge isometry `T(X)_ℚ ≅ T(A)_ℚ`, `A = E_i × E_{4i}`; it carries the Hodge classes of
  `T(A) ⊗ T(A) ⊂ H⁴(A × A)` onto those of `T(X) ⊗ T(X)`. On `A × A` every Hodge class in `H⁴` is a sum of
  products of divisors (result 5), and on the isogenous `E_i⁴` they come from the four curves (result 6).
- **Ramón-Marí's theorem** (`[source, P]`, abstract): the conjecture for all self-products of a K3 surface
  whose `End_Hdg(T)` is a CM field; it covers every `Xⁿ`, and does not need the CM to come from
  automorphisms.

### Worked example (`N = 4`)
`Ω₄ = 4e₁₂ − ie₁₄ + 4ie₂₃ − e₃₄`. `NS`: `f₁ = 4e₁₂ + e₃₄` with `f₁² = −wedgeZ(f₁, f₁) = −2·4 = −8`, `e₁₃·e₂₄ = 1`,
`f₂ = e₁₄ + 4e₂₃` with `f₂² = −8`. `T`: `t₁ = e₃₄ − 4e₁₂`, `t₁² = −wedgeZ(t₁, t₁) = −2·(1)(−4) = 8`, `t₂ = e₁₄ − 4e₂₃`, `t₂² = 8`,
`t₁·t₂ = 0`: `diag(8, 8)`. Check `Ω₄ = −(t₁ + it₂) = 4e₁₂ − e₃₄ − ie₁₄ + 4ie₂₃`. Glue: `e₁₂ = (f₁ − t₁)/8`.
Schütt: `T = (8 0; 0 8)`, `a = c = 4`, `b = 0`, `D = −64`, `√D = 8i`: `τ = 8i/8 = i`, `τ′ = 8i/2 = 4i`. Kummer
(`N = 2`): `t₁ = e₃₄ − 2e₁₂`, `t₁² = 4`, doubled to 8. Character count on `E_i⁴`: `H⁴` has the 70 basis vectors
`w_S ∧ w̄_T` with `|S| + |T| = 4`, and the Hodge ones are the `6·6 = 36` with `|S| = |T| = 2`.

## Stage 6: Weil classes, the first Hodge classes that divisors do not explain (Lean + script, 25 Nov 2026)

`tau-track/TauTrack/CyclesOnTori/WeilClassesOnSurface.lean`: builds, no `sorry`, axioms `propext, Classical.choice, Quot.sound`.
`scripts/numerics/weil_classes.py`: standard library, exact, about 3 s, exits 0 (it imports the exterior-algebra
helpers of `shioda_inose.py`, whose Hodge conditions were factored out as `hodge_rows`).

Search (with stage 0(a)): "Weil class" in Mathlib means Weil divisors (`CartierDivisor/Factorial.lean`); no
Weil Hodge classes, unitary groups of hermitian forms on lattices, or Hodge groups computed anywhere. TauCeti's
Mumford–Tate group (a Hopf ideal) is not used: the script computes Lie-algebra invariants directly. Lean for
the fourfold rank count is not cheap to reach (our Lean has `Λ²` of the Siegel Hodge structure in Plücker
coordinates, built by hand in S42, but no `Λ⁴`); the surface version of the construction is in Lean.

### Definitions
- **Complex multiplication by `ℚ(i)`.** A map `M` on the lattice `H₁(A, ℤ)` with `M² = −1` that commutes with
  the complex structure `J` is an endomorphism "multiplication by `i`" of `A`. Example: on `E_i⁴` (Siegel
  coordinates of stage 5, `J e_k = e_{4+k}`), pick signs `ε ∈ {±1}⁴` and set `M e_k = ε_k e_{4+k}`,
  `M e_{4+k} = −ε_k e_k`: multiplication by `i` on factor `k` when `ε_k = 1`, by `−i` when `ε_k = −1`.
- **Signature.** `M` splits `H₁ ⊗ ℂ` into its eigenspaces `W₊` (eigenvalue `i`) and `W₋`. The signature is
  `(p, q) = (dim W₊ ∩ H^{1,0}, dim W₊ ∩ H^{0,1})`. In the example `W₊` is spanned by `w_k = e_k − iε_k e_{4+k}`,
  which is `ω_k ∈ H^{1,0}` when `ε_k = 1` and `ω̄_k ∈ H^{0,1}` when `ε_k = −1`: `p` counts the `+1`s.
- **Hermitian form.** `H(x, y) = E(x, My) + iE(x, y)` (`E` the symplectic form, `E(e_k, e_{4+k}) = 1`); in the
  example `H = diag(ε)` on the `ℚ(i)`-basis `e₁, …, e₄`, of signature `(p, q)` as a hermitian form.
- **Weil class** (Weil 1977 `[source, S]`): the `ℚ(i)`-determinant `w = w₁ ∧ w₂ ∧ w₃ ∧ w₄`, a line `Λ⁴W₊` inside
  `Λ⁴(H₁ ⊗ ℂ)` defined over `ℚ(i)`; its real and imaginary parts are rational classes. Its Hodge type is `(p, q)`
  (two `ω`'s and two `ω̄`'s when `p = q = 2`), so it is a Hodge class exactly when the signature is `(2, 2)`.
- **Abelian fourfold of Weil type**: `ℚ(i)` acting with signature `(2, 2)`. **The Weil family**: all complex
  structures `gJg⁻¹` with `g` in the unitary group `U(H)` (the maps commuting with `M` and preserving `E`); it
  is 4-dimensional, the hermitian symmetric domain of `U(2, 2)` (type `I_{2,2}`) `[memory]`.
- **Hodge group** (special Mumford–Tate group): the smallest group defined over `ℚ` containing the circle
  `cos θ + J sin θ`. **The Hodge classes are exactly the classes it fixes** `[source, S]` (standard; Deligne,
  van Geemen). For a connected group, "fixed by the group" is "killed by its Lie algebra", a linear condition.
  Lattice example: on `Λ²ℚ⁸` the class `θ = Σ_k e_k ∧ e_{4+k}` (the sum of the four axis curves: the
  polarisation) is killed by every `R` with `RᵀE + ER = 0`.
- **`𝔲(H)`, `𝔰𝔲(H)`**: the rational `8 × 8` matrices `R` with `RM = MR` and `RᵀE + ER = 0` (dimension 16), and
  those with also `tr(MR) = 0` (complex trace zero; dimension 15).

### Results
1. **The surface version** `[Lean]` (`CyclesOnTori/WeilClassesOnSurface.lean`, on `E_i × E_i` with `M = (i, −i)`, signature `(1, 1)`):
   `Mc_omega1`, `Mc_omegaBar2`: `W₊ = ℂω₁ ⊕ ℂω̄₂`; `plucker_weil`: `ω₁ ∧ ω̄₂ = (e₁₂ + e₃₄) + i(e₁₄ + e₂₃)`;
   `weilRe_mem`, `weilIm_mem`: both parts are Hodge; **`weilRe_eq`, `weilIm_eq`: the four curves give them**,
   `e₁₂ + e₃₄ = [E × 0] + [0 × E] − [Γ_i]`, `e₁₄ + e₂₃ = [Δ] − [E × 0] − [0 × E]`. With `M = (i, i)`
   (signature `(2, 0)`) the determinant is `Ω₀`, and `omegaI_re_not_mem`, `omegaI_im_not_mem`: its parts are not
   Hodge. On a surface the Weil classes are divisors, as Lefschetz `(1,1)` requires.
2. **The signature is where the Hodge circle sits** `[script A]`: `tr(MJ) = −2(p − q)`, so `J ∈ 𝔰𝔲(H)` exactly
   for `(2, 2)`. Consequence `[hand]`: for signature `(2, 2)` the Hodge group of every member of the family lies
   in `SU(H)`, so **every `SU(H)`-invariant class is Hodge on every member**.
3. **The invariants** `[script B]`: `SU(H)`-invariants in `Λ²`, `Λ⁴`, `Λ⁶` have dimensions **1, 3, 1**: `θ`; `θ²`,
   `Re w`, `Im w`; `θ³`. `U(H)`-invariants: 1, 1, 1. The centre `M` acts on `w` by `4i`: the Weil classes are
   fixed by `SU(H)` and not by `U(H)`.
4. **The classes Hodge on every member** `[script C]`: intersecting the Hodge conditions at `J` and at three
   rational points `g = (1 − X)⁻¹(1 + X)` of `U(H)` (Cayley transforms of `X ∈ 𝔲(H)`), the common Hodge classes go
   **16 → 6 → 1 → 1** in `H²` and **36 → 11 → 3 → 3** in `H⁴`, and equal the `SU(H)`-invariants. With result 2
   this is exact: the classes that are Hodge on every member are `ℚθ` in `H²` and `ℚθ² ⊕ ℚRe w ⊕ ℚIm w` in `H⁴`.
5. **Divisors cannot** `[script D]`: products of the `H²` classes Hodge on every member span `ℚθ²`, one dimension;
   **the Weil classes are the two dimensions that no product of divisors reaches.** (A very general member has
   only the classes of result 4 `[source, S]`, since its Hodge group is all of `SU(H)` (Weil; van Geemen).)
6. **At the CM point the four curves give them** `[script E]`: at `J` itself (`E_i⁴`, `ε = (1, 1, −1, −1)`) the
   Weil classes are Hodge, lie in the span of products of the 16 four-curve classes of stage 5, and factor
   explicitly: `w = −(a + ib) ∧ (a′ + ib′)`, where `a + ib`, `a′ + ib′` are the surface Weil classes of result 1
   on the factor pairs `(1, 3)` and `(2, 4)`.
7. **Only signature `(2, 2)`** `[script F]`: at `J`, the determinant `w` is Hodge for `(2, 2)` and not for
   `(4, 0)`, `(3, 1)`, `(1, 3)`, `(0, 4)`.

**The point of the stage, against the key fact.** At the CM point `E_i⁴` the four curves give everything,
the Weil classes included. Move along the Weil family and the curve classes stop being Hodge (`H²` drops from
16 to the polarisation alone), but the Weil classes stay Hodge at every point. So a proof must supply cycles
that **deform with the family**; the four-curve cycles of the special point do not. This is the first place
where "the curves give everything" stops, and it stops by deformation, not at any single point.

### What the proofs constructed
- **Weil** (1977) `[source, S]`: defined the classes, showed they are Hodge and, for a very general member, not
  products of divisors (results 4–5 are the computation behind this).
- **Schoen** (Compositio 65, 1988) `[source, S]`: algebraicity for `ℚ(i)` with one discriminant (Markman's
  2025 introduction states "discriminant −1"), and for `ℚ(√−3)` with every discriminant. The title, "Hodge
  classes on self-products of a variety with an automorphism", names the mechanism `[source, title]`: cycles on
  a self-product built from an automorphism of order 4 or 3, the same pattern as `Δ_X` and the graph of `σ` on
  `X × X` in stage 5; the construction itself is not read here.
- **Markman** (JEMS 2023; arXiv:2112.12815) `[source, S via search summary]`: Weil classes on fourfolds of Weil
  type with trivial discriminant, every `K`; **Markman 2025** (arXiv:2502.03415, Cor. 1.6.1, `[source, P]`, stage
  0(b)): all abelian fourfolds, through `K`-secant sheaves on sixfolds whose Chern characters stay Hodge as the
  sixfold deforms, and Schoen's degeneration. Sheaves are the cycles that deform, which is what result 6 says
  the curves cannot do.
- **Which discriminant is ours** (open bookkeeping): `det H = 1`, and signature `(2, 2)` forces `det H > 0`, so in
  the convention "discriminant = `det H` modulo norms" ours is the trivial class; families containing a product
  `A × A` have discriminant `(−1)ⁿ = 1` in van Geemen–Rapagnetta's convention (arXiv:2607.18341, `[source, S via
  search summary]`); Debarre's notes use `(−1)ⁿ det`. So this family is Markman's trivial-discriminant case.
  **Whether it is also Schoen's "`ℚ(i)`, discriminant −1" case depends on conventions not checked here**; the
  description "Schoen's case" in the S43 notes (§3.1) is not confirmed. Markman 2025 covers every discriminant, so the
  algebraicity is not in doubt.

### Worked example
Surface (`E_i × E_i`, `M = (i, −i)`): `ω₁ ∧ ω̄₂ = (e₁ − ie₃) ∧ (e₂ + ie₄) = e₁₂ + ie₁₄ − ie₃₂ + e₃₄
= (e₁₂ + e₃₄) + i(e₁₄ + e₂₃)`. In the four-curve coordinates `(v₁₂, v₁₃, v₂₄, v₁₄) = (p, q, r, s)`: `e₁₂ + e₃₄` is
`(1, 0, 0, 0)`, so `x = (0 + 1 − 0)[E × 0] + (0 + 1 − 0)[0 × E] + 0[Δ] − 1[Γ_i]`; `e₁₄ + e₂₃` is `(0, 0, 0, 1)`, so
`x = −[E × 0] − [0 × E] + [Δ]`.
Fourfold (`E_i⁴`, `ε = (1, 1, −1, −1)`, 1-based labels): `a = e₁∧e₃ + e₅∧e₇`, `b = e₁∧e₇ + e₃∧e₅` (pair 1, 3),
`a′ = e₂∧e₄ + e₆∧e₈`, `b′ = e₂∧e₈ + e₄∧e₆` (pair 2, 4); `Re w = −(a∧a′ − b∧b′)`, `Im w = −(a∧b′ + b∧a′)`, against
`θ² = 2Σ_{k<l} e_k∧e_{4+k}∧e_l∧e_{4+l}`. The Lie algebra kills all three; the centre `M` kills `θ²` and multiplies
`w` by `4i`.

## Stage 7: the Hodge locus of a plane on `Y`, at the Fermat point (script, 25 Nov 2026)

`scripts/numerics/hodge_locus_plane.py`: standard library, exact over `ℚ`, under a second, exits 0. No Lean this
stage (the stage is planned as a script; Mathlib has graded rings and Jacobian ideals of polynomials).

### Definitions
- **Deforming a hypersurface.** A quartic fourfold is `{F = 0} ⊂ ℙ⁵`, `F` a quartic form (126 coefficients).
  First-order deformations are `F + tG`. Moving coordinates changes `F` by `Σ c_{ki} x_k ∂F/∂x_i`; these
  directions span the degree-4 part `J₄` of the **Jacobian ideal** `J = (∂F/∂x₀, …, ∂F/∂x₅)`. The **Jacobian ring**
  `R = ℂ[x]/J` therefore has `R₄` = the tangent space to the moduli of quartic fourfolds at `F`.
- **Lattice example: Fermat.** For `F = Σ ±x_i⁴`, `J = (x_i³)` is generated by monomials, and `R` has the
  monomials with every exponent `≤ 2` as a basis: its dimensions are the coefficients of `(1 + t + t²)⁶`,
  `1, 6, 21, 50, 90, 126, 141, …`. So the moduli near `Y` have dimension `90 = 126 − 36`.
- **Griffiths' residues** (old name: the adjoint, or residue, description of the Hodge filtration) `[memory]`:
  a polynomial `P` of degree `4(q+1) − 6` gives a form `Res(PΩ/F^{q+1})` on `Y`, and
  `H^{4−q,q}_prim ≅ R_{4(q+1)−6}`: `H^{4,0} = R_{−2} = 0`, `H^{3,1} ≅ R₂` (21), `H^{2,2}_prim ≅ R₆` (141),
  `H^{1,3} ≅ R₁₀` (21).
- **Periods of a cycle.** For a class `λ ∈ H⁴`, `c_λ(P) = ∫_λ Res(PΩ/F³)` on `R₆`: the coordinates of `λ` against
  the `(2,2)`-forms. Stage 4 wrote the class itself in the character basis; the periods pair it with the
  complementary character (`β + 1 ↔ 4 − α`), and both are supported on the paired characters.
- **Hodge locus** (old: Noether–Lefschetz locus, for surfaces): the set of nearby fourfolds on which `λ` stays
  a Hodge class, i.e. `∫_λ ω = 0` for every `ω ∈ F³ = H^{4,0} ⊕ H^{3,1}`: 21 equations, one for each `Q ∈ R₂`.
  **Its tangent space** (Carlson–Griffiths; Villaflor Loyola `[memory]`): differentiate `∫_λ Res(QΩ/F_t²)` in
  `t` to get `−2c_λ(GQ)`, so `T_λ = {G ∈ R₄ : c_λ(GQ) = 0 for all Q ∈ R₂}`.
- **Containing a plane.** If `F = Σ_j ℓ_j A_j` with `P = {ℓ₁ = ℓ₂ = ℓ₃ = 0}`, then `F + tG` contains a moving plane
  `{ℓ_j + tm_j = 0}` to first order iff `G = Σ m_j A_j + Σ ℓ_j B_j` `[hand]`: `T_cont` is the image of
  `I(P)₄ + S₁A₁ + S₁A₂ + S₁A₃` in `R₄`.
- **Variational Hodge conjecture** (Grothendieck) `[memory]`: if a class is algebraic on one member of a family
  and stays Hodge along it, it stays algebraic. At one point, its first-order shadow is `T_λ = T_cont`.
- **A rational model.** `y_q = ζ₈x_q` (on the second coordinate of each pair) takes `Σx_i⁴` and the plane
  `{x_p = ζ₈x_q}` to `F = Σ_j(x_{p_j}⁴ − x_{q_j}⁴)` and `P = {x_p = x_q}`, with `ℓ_j = x_p − x_q` and
  `A_j = x_p³ + x_p²x_q + x_px_q² + x_q³`. Everything below is then over `ℚ`.

### Results `[script]`
A. **Warm-up, the surface `X` and a line** (`n = 2`): moduli `R₄` of dimension 19, `H^{2,0} ≅ R₀`; `T_cont` has
   dimension `18 = 4 + 30 − 16` (lines, quartics through a line, coordinate changes); the period functional of
   the line is the indicator of the 9 monomials with pair sums `(2, 2)`, and `T_L = T_cont`: the
   Noether–Lefschetz locus of a line is, to first order, the divisor of quartic surfaces containing a line.
B. `Y`: moduli 90, `h^{3,1} = 21`, `h^{2,2}_prim = 141`, and `21 + 141 + 21 + 1 = 184 = b₄(Y)`.
C. `T_cont` has dimension **84** `= 9 + 111 − 36` (the Grassmannian of planes, quartics through a plane,
   coordinate changes).
D. **The periods of `P` from geometry alone**: the products `T_cont · R₂` span 140 of the 141 dimensions of `R₆`.
   A plane that deforms keeps its class Hodge, so `c_P` vanishes on them; `[P]_prim ≠ 0` (stage 4), so `c_P` is
   the unique functional (up to scale) with that kernel. It is **the indicator of the 27 monomials with pair
   sums `(2, 2, 2)`**: in the rational model the period formula has no phases at all, and the 27 match stage 4's
   27 characters.
E. **The Hodge locus**: the 21 conditions `c_P(G·Q) = 0` have rank **6**, one for each pair-sum class of `Q`;
   `dim T_P = 90 − 6 = 84 = dim T_cont`, and `T_cont ⊂ T_P`. So **`T_P = T_cont`**: to first order, the Hodge locus
   of `[P]` at the Fermat point is the locus of quartic fourfolds containing a plane.

Reading `[hand]`: the containment locus is the image of a smooth incidence variety whose differential has rank
84 at `(Y, P)`, so near `Y` it is smooth of dimension 84; it lies in the Hodge locus, whose Zariski tangent space
has dimension 84. So near `Y` the Hodge locus of `[P]` is smooth, reduced, and equal to the locus of fourfolds
containing a plane, and the variational Hodge conjecture holds for `[P]` there. This is known: Movasati and
Villaflor Loyola prove such statements for linear cycles on Fermat varieties `[memory]`. The symmetries of `Y`
(permuting coordinates and scaling them by fourth roots of unity) move any of the 960 planes to any other,
so one plane stands for all `[hand]`.

**Against the key fact.** Stage 6 showed the four curves stop under deformation: their classes stop being Hodge
while the Weil classes stay Hodge. Here the opposite happens. The Hodge locus of `[P]` is exactly as large as
the family along which the plane survives, so the cycle deforms with the class. The variational form of the
conjecture is the statement that this always happens.

### Worked example
Take `Q = x₀²`, pair sums `(2, 0, 0)`. Then `c_P(GQ) = Σ g_γ` over the 9 monomials `γ` with pair sums `(0, 2, 2)`:
`γ ∈ {x₂², x₂x₃, x₃²} × {x₄², x₄x₅, x₅²}`. The deformation `G = x₂²x₄² − x₂x₃x₄x₅ = x₂x₄(x₂x₄ − x₃x₅)` vanishes on
`P` (`x₂ = x₃`, `x₄ = x₅`), so it lies in `I(P)₄ ⊂ T_cont`, and indeed its coefficient sum is `1 − 1 = 0`.
`G = x₂²x₄²` alone has sum 1: along `F + tx₂²x₄²` the class `[P]` stops being Hodge at first order, and no plane
survives. The six pair-sum classes of `Q`, namely `(2,0,0)`, `(0,2,0)`, `(0,0,2)`, `(1,1,0)`, `(1,0,1)`, `(0,1,1)`,
give the six independent conditions; all 21 `Q`s in a class give the same row.

## Stage 8: special cycles and theta series (script + statements, 25 Nov 2026)

`scripts/numerics/special_cycles_theta.py`: standard library, exact (the lattice enumeration uses floating
Cholesky bounds with an exact check of every vector found), about 12 s, exits 0. No Lean this stage.

### Definitions
- **CM points** (old: singular moduli). A positive definite binary form `ax² + bxy + cy²` of discriminant
  `b² − 4ac = −N` gives the point `τ = (−b + √−N)/2a` of the upper half-plane, and the elliptic curve
  `E_τ = ℂ/(ℤ + τℤ)` has extra endomorphisms (complex multiplication). Reduced forms (`|b| ≤ a ≤ c`) give one
  point each in the fundamental domain. Example: discriminant −64 gives `[1, 0, 16]`, `[2, 0, 8]`, `[4, 0, 4]`,
  `[4, 4, 5]`, i.e. `τ = 4i, 2i, i, −1/2 + i`.
- **Hurwitz class number** `H(N)`: the number of these points, with `i` counted `1/2` and `ρ = e^{2πi/3}` counted
  `1/3` (one over the number of extra automorphisms). It is the **degree of a special cycle**: the 0-cycle of
  CM points of discriminant `−N` on the modular curve.
- **Theta series** of a lattice: `Σ_v q^{Q(v)}`, the generating function of the number of lattice vectors of
  each length. For `ℤ³`: `θ(τ)³ = Σ r₃(n)qⁿ`.
- **Siegel–Weil** `[memory]`: averaged over a genus, theta series equal Eisenstein series, whose coefficients
  are local densities, here class numbers. `ℤ³` is alone in its genus, so its theta series is the class-number
  series itself (Zagier's weight-3/2 series, which needs a non-holomorphic correction to be modular
  `[memory]`).
- **The moduli of quartic surfaces** (quasi-polarised K3 surfaces of degree 4): a period domain for the lattice
  `h^⊥` (signature `(2, 19)`) in the K3 lattice, modulo an arithmetic group: an **orthogonal Shimura variety**.
  **Noether–Lefschetz (NL) divisors**: the loci where `NS` contains a class `β` with given `h·β = d`,
  `β² = s`. These are the Hodge loci of stage 7 (the divisor of quartics containing a line is `(d, s) = (1, −2)`).
  NL divisors are the **special divisors** of this Shimura variety; intersections of `r` of them are special
  cycles of codimension `r`.
- **Local theta series of a point.** A K3 surface `X` lies on the NL divisor `(d, s)` once for each `β ∈ NS(X)`
  with `h·β = d`, `β² = s`. Writing `v = β − (d/4)h ∈ h^⊥ ⊗ ℚ`, these are the vectors of length `−v²/2 = d²/8 − s/2`
  in the definite lattice `π(NS(X))`, graded by `d mod 4`: `Θ_X = Σ_v q^{−v²/2} e_{d mod 4}`.
- **Theta lift.** A construction that takes a modular form on one group and produces cohomology classes (or
  forms) on a Shimura variety of another, by integrating against a theta kernel; the Kudla–Millson kernel
  produces exactly the classes of special cycles.

### Results `[script]`
A. **Gauss**: `r₃(n) = 12(H(4n) − 2H(n))` for every `n ≤ 1000`; for `n ≡ 1, 2 mod 4`, `H(n) = 0` and
   `r₃(n) = 12H(4n)`; `r₃(n) = 0` exactly when `n = 4^a(8b + 7)` (Legendre). A theta series counts CM points.
B. **CM points of discriminant −4, −16, −64**: `H = 1/2, 3/2, 7/2`, with points `{i}`, `{2i, i}`,
   `{4i, 2i, i, −1/2 + i}`. The curves `E_i`, `E_{2i}`, `E_{4i}` of stage 5's Kummer and Shioda–Inose models of `X` are
   all CM points of discriminant −64.
C. **`NS(X)` from the lines**: the 48 lines span a lattice of rank 20 and determinant −64 = −det T(X), so they
   span `NS(X)`; the hyperplane class `h` (the 4 coplanar lines of `{x₀ = ζ₈x₁}`) has `h² = 4` and `h·L = 1` for
   every line; each line meets 14 others.
D. **`X` on the Noether–Lefschetz divisors**: `N(d, s) = #{β ∈ NS(X) : h·β = d, β² = s}`, by enumeration in
   `h^⊥ ∩ NS(X)` (rank 19, negative definite):

| `(d, s)` | `−v²/2` | `N` | meaning `[hand]` |
|---|---|---|---|
| `(1, 0)`, `(2, 0)` | `1/8`, `1/2` | 0, 0 | no curve of degree 1 or 2 with square 0 |
| `(0, −2)` | `1` | 0 | `h` is ample: no `(−2)`-class of degree 0 (the quartic is smooth) |
| `(1, −2)` | `9/8` | **48** | the lines: 48 branches of the line divisor through `X` |
| `(3, 0)` | `9/8` | 48 | `h − L`, the plane cubics residual to a line (an elliptic pencil); `v(h − L) = −v(L)` |
| `(2, −2)` | `3/2` | **656** | conics: `336` pairs of meeting lines and `320` irreducible conics |
| `(0, −4)` | `2` | 7554 | |
| `(1, −4)`, `(3, −2)` | `17/8` | 12144, 12144 | paired by `β ↦ h − β` |

   So **`Θ_X = 1 + 48q^{9/8}(e₁ + e₃) + 656q^{3/2}e₂ + 7554q²e₀ + 12144q^{17/8}(e₁ + e₃) + …`**, a theta series of a
   definite lattice of rank 19 (weight 19/2, vector-valued `[hand]`). The 320 is read as follows `[hand]`: on a K3
   surface a class with `β² = −2` and `h·β = 2 > 0` is effective, and an effective curve of degree 2 is either a
   conic or two lines (a pair `L + L′` has square −2 exactly when the lines meet); an irreducible conic is
   rigid, and no conic class equals a pair of lines (it would meet `L` negatively). So `656 − 336 = 320` irreducible
   conics lie on the Fermat quartic. The literature value is not checked here.

### The theorems, as statements
- **Kudla–Millson** (Publ. Math. IHÉS 71, 1990) `[memory]`: on an orthogonal Shimura variety of signature
  `(p, 2)`, the generating series `Σ_T [Z(T)] q^T` of special cycles of codimension `r` is a Siegel modular form
  of degree `r` and weight `(p + 2)/2` with values in cohomology. For `r = 1` and the K3 moduli this is the
  modularity of the NL generating series (Borcherds; used by Maulik–Pandharipande `[memory]`), weight `21/2`.
- **Bergeron–Millson–Moeglin** (arXiv:1110.3049) `[source, P]` (stage 0): on `SO(p, 2)` Shimura varieties every
  cohomology class of the right Hodge type in degree `2r`, `r < (p + 1)/3`, is a theta lift, hence a combination
  of special cycles; the Hodge conjecture holds there. It uses Arthur's classification.
- **Bergeron–Li–Millson–Moeglin** (Invent. Math. 208, 2017) `[source, P]` (stage 0): `H^{2r}` of the moduli of
  quasi-polarised K3 surfaces is spanned by NL cycles for `r ≤ 4`; `r = 1` is the Noether–Lefschetz conjecture
  of Maulik–Pandharipande.

### Where our Siegel tower sits, and where the argument stops
- **The generating-series side.** S42 stage 5 built the Siegel tower of `ℤ[i]`: degree-`n` theta series that
  count `n`-tuples of vectors with a given Gram matrix. Kudla–Millson replaces each count by the class of a
  special cycle. At a point, the count comes back: `Θ_X` (degree 1) counts the NL divisors through `X`, the
  degree-`n` series of `π(NS(X))` counts the codimension-`n` NL cycles through it, and at `n = 19` the special
  cycle is `X` itself, a CM point of the K3 moduli (`ρ = 20`). Gauss's identity (A) is the smallest case of the
  same pattern, with CM points of the modular curve in place of K3 surfaces `[hand]`.
- **What a "Hodge classes are theta lifts" argument proves**: the conjecture for the cohomology of the Shimura
  variety itself, in low degree (BMM, BLMM).
- **Where it stops** `[hand]`, on our test-beds:
  1. **The degree bound.** Above roughly a third of the dimension, other Arthur parameters contribute classes
     that are not theta lifts.
  2. **The wrong space.** The theorems are about the moduli space, not about one variety. Our `X` is a point of
     the K3 moduli, and the theta machinery counts the special cycles through it (D), but it does not see the
     Hodge classes of `X × X` or of `Y`.
  3. **Nothing new on our test-beds.** For our test-beds the conjecture is already settled by other means
     (Lefschetz `(1,1)`, stage 5). The theta picture adds the global structure: the NL divisor of lines is the
     Hodge locus of stage 7, `X` lies on 48 of its branches, and its class is a coefficient of a modular form of
     weight `21/2`.

  **Against the key fact:** the special cycles through `X` are built from the same curves, the lines and conics
  (the four-curve pattern on a K3: rigid rational curves cut out the special divisors).

### Worked example
`r₃(5) = 24` (`5 = 0² + 1² + 2²`: `3!` orders times `2²` signs). Discriminant `−20` has reduced forms `[1, 0, 5]` and
`[2, 2, 3]` (`τ = i√5` and `(−1 + i√5)/2`), so `H(20) = 2` and `12H(20) = 24`. On `X`, a line `L` has `h·L = 1`,
`L² = −2`, so `v = L − h/4` has `v² = −2 − 1/4 = −9/4`, exponent `9/8`. A meeting pair `L + L′` has `h·β = 2`,
`β² = −2 − 2 + 2 = −2`, so `v² = −2 − 1 = −3`, exponent `3/2`.

## Stage 8 addendum: the local theta series of the four-curve surface (script, 25 Nov 2026, night)

`scripts/numerics/four_curves_hermitian.py`: standard library, exact, about 1 s, exits 0 (imports helpers
from `shioda_inose.py` and `special_cycles_theta.py`). The author's question: does Gauss's `r₃` of stage 8 meet
the four curves?

### Definitions
- **Hermitian matrix over `ℤ[i]`**: `M = (q w; w̄ r)` with `q, r ∈ ℤ`, `w ∈ ℤ[i]`. **Pauli matrices**:
  `σ_x = (0 1; 1 0)`, `σ_y = (0 −i; i 0)`, `σ_z = (1 0; 0 −1)`; every traceless hermitian matrix is
  `xσ_x + yσ_y + zσ_z`, with determinant `−(x² + y² + z²)`.
- For `v = (a, b) ∈ ℤ[i]²`, `vv† = (N(a) āb; ab̄ N(b))`: a hermitian matrix of rank one (determinant 0).
- **Local theta series** of a polarised abelian surface `(A, θ)`: as in stage 8 for `X`, it counts the classes
  `β ∈ NS(A)` by `θ·β` and `β²`. The classes with `θ·β = 0` label the special surfaces (Humbert surfaces, the
  Noether–Lefschetz loci of abelian surfaces) through the point `[memory, for the name]`.

### Results `[script]`
A. **`NS(E_i × E_i)` is the lattice of hermitian 2×2 matrices over `ℤ[i]`**: with `β = pf₁ + qe₁₃ + re₂₄ + sf₂`
   and `M(β) = (q, s − ip; s + ip, r)`, the intersection form is `β·β′ = tr M tr M′ − tr(MM′)`, so `β² = 2 det M`;
   the polarisation `θ = [E × 0] + [0 × E]` is the identity matrix (`θ² = 2`, `θ·β = tr M`). (For an abelian
   variety, divisor classes are the symmetric endomorphisms, here hermitian matrices over `End(E_i) = ℤ[i]`
   `[memory: Mumford §21]`.)
B. **The four curves are rank-one matrices `vv†`**: `E × 0 ← v = (1, 0)`, `0 × E ← (0, 1)`, `Δ ← (1, 1)`,
   `Γ_i ← (1, i)`.
C. **The classes orthogonal to `θ` are the Pauli matrices**: `σ_z = [E × 0] − [0 × E]`, `σ_x = [Δ] − [E × 0] − [0 × E]`,
   `σ_y = [E × 0] + [0 × E] − [Γ_i]`. The last two are stage 6's surface Weil classes (`weilIm`, `weilRe`,
   `[Lean]`). Gram `diag(−2, −2, −2)`; `ℤθ + ℤσ_x + ℤσ_y + ℤσ_z` has index 2 in `NS`, glued by
   `[E × 0] = (θ + σ_z)/2`.
D. **The local theta series is Gauss's**: the number of `β` with `θ·β = 0`, `β² = −2n` is `r₃(n)`
   `= 12(H(4n) − 2H(n))` for every `n ≤ 300` (`6, 12, 8, 6, 24, 24, 0, 12, …`; `r₃(7) = 0`, Legendre).
E. **Elliptic curves are the rank-one matrices**: the primitive classes with `β² = 0`, `θ·β = d` are exactly
   the `vv†`, `v ∈ ℤ[i]²` primitive, up to the 4 units (`d ≤ 30`). `d = 1`: the two axes; `d = 2`: the graphs of
   `1, −1, i, −i`. `[hand]`: the curve is the image of `z ↦ (az, bz)`, and `θ·β = N(a) + N(b)`.
F. **`E_i × E_{Ni}`** (stage 5): the classes orthogonal to `θ` have Gram `diag(−2, −2N, −2N)`, so the local
   theta series counts `x² + N(y² + z²) = n` (`N = 1, 2, 4` by enumeration). At `N = 4`, the Shioda–Inose partner
   of the Fermat quartic, it is `x² + 4y² + 4z²`.

**Reading** `[hand]`.
- **The "3" in `r₃`** is the three Pauli matrices: `ρ(E_i × E_i) − 1 = 4 − 1`.
- **The four curves generate everything**, in the language of matrices: the identity (`θ`) and three
  directions, each a combination of the four rank-one matrices `vv†`.
- **The off-diagonal entry** `āb` of `vv†` is S42 stage 5(a)'s `γ = αβ̄`, the quantity behind the degree-two
  Siegel theta series of `ℤ[i]`. The elliptic curves on `E_i × E_i` are the pairs of Gaussian integers
  counted by that series, remembered with the imaginary part of `āb` as well.

## Stage 9: the shape of a proof (synthesis, 25 Nov 2026)

### Definitions
- **A strategy** is a source of cycles: a way to produce algebraic cycles whose classes fill out the Hodge
  classes. **Where it stops** means the first class on our test-beds that the strategy cannot reach.
- **Absolutely Hodge class** (Deligne): a class that stays Hodge under every automorphism `σ` of `ℂ`, i.e. on
  every conjugate variety `X^σ`, compared through algebraic de Rham cohomology. Lattice example: stage 3's
  criterion. A Fermat character `α` is Hodge when `|α| = dℓ/2`, and stays Hodge under the Galois automorphisms
  `ζ_d ↦ ζ_d^t` when `|tα| = dℓ/2` for every unit `t`. That "for every `t`" is the character-level shadow of
  "absolutely".
- **Motivated cycle** (André): a class built from algebraic cycles and the inverse of the Lefschetz operator.
  It sits between algebraic and absolutely Hodge.
- **Deligne's Principle B** `[memory]` (LNM 900): if a class is absolutely Hodge on one member of a family and
  its flat continuation stays Hodge, it is absolutely Hodge on every member. **The variational Hodge
  conjecture** is the same sentence with "algebraic" in place of "absolutely Hodge", and it is open.
- **Tate class**: an ℓ-adic class fixed (up to a twist) by Galois; it shows up as a pole of an L-function
  (S41–S42).

### The strategies
| # | Strategy | What it proves | Where it works here | Where it stops, exactly |
|---|---|---|---|---|
| 1 | **Divisors and hard Lefschetz** (Lefschetz `(1,1)` 1924 `[S]`) | every `(1,1)` class; all varieties of dimension ≤ 3 | `E_i × E_i`: four curves, integrally (stage 2, `[Lean]`); `NS(X)` = the 48 lines (stage 8, `[script]`); `H²` of `E_i⁴` (stage 5, `[script]`) | `H⁴` of a fourfold: on the Weil family, products of divisors give `θ²` only and miss the two Weil classes (stage 6, `[script]`) |
| 2 | **Linear subspaces, Shioda's inductive structure, Aoki's cycles** | Fermat varieties of degree ≤ 20 or prime; all Fermat fourfolds (Kang, Cor. 3.2, `[source, P]`) | `X`, `Y`: every Hodge character is linear for `d = 4`, the lines give 20 and the planes 142 (stages 3–4, `[script]`); the `T ⊗ T` characters of `X × X` are linear of length 8 (stage 5) | characters that no construction reaches: under our reading of quasi-decomposability, first at `d = 25` (Aoki's standard characters, which his cycles do reach), then MMRV's exceptional tuples; **the first open Fermat case is the sixfold `X^6_{44}`** (`[source, P]`) |
| 3 | **Motives of abelian type; absolute Hodge** (Deligne 1982 `[S]`; André 1996 `[P, record]`) | every Hodge class on an abelian variety is absolutely Hodge (and motivated) | `X` reduced to `E_i × E_{4i}` (stage 5: `T(X) ≅ T(E_i × E_{4i})`, `[Lean]` lattices, `[source, S]` correspondence) | absolutely Hodge is not algebraic: on our test-beds the gap sits exactly on the Weil classes (stage 6), absolutely Hodge by Deligne and algebraic only by Schoen and Markman |
| 4 | **Explicit constructions for exceptional classes** (Schoen 1988 `[S]`; Markman 2025 `[P]`) | Weil classes for `ℚ(i)` and `ℚ(√−3)` (Schoen); all abelian fourfolds (Markman, Cor. 1.6.1) | the Weil family over `ℚ(i)` (stage 6) | each construction is built for one kind of family (automorphisms of order 3 or 4; secant sheaves on sixfolds) |
| 5 | **Hodge loci and families** (Cattani–Deligne–Kaplan 1995 `[S]`; Bakker–Klingler–Tsimerman 2020 `[P]`; Baldi–Klingler–Ullmo `[P]`) | Hodge loci are algebraic; at level ≥ 3 their positive-dimensional part is a finite union of special subvarieties | the Hodge locus of a plane on `Y` is, near the Fermat point, the locus of fourfolds containing a plane (stage 7, `[script]` + `[hand]`) | a cycle must be found at one point of each component *and* must deform; stage 6 shows the CM-point cycles (four-curve products) do not deform along the Weil family |
| 6 | **Theta lifts and special cycles** (Kudla–Millson 1990 `[memory]`; BMM `[P]`; BLMM 2017 `[P]`) | the conjecture on orthogonal Shimura varieties in degree `< (p + 1)/3`; NL cycles span `H^{2r}` of the K3 moduli for `r ≤ 4` | `X` is a CM point of the K3 moduli on 48 line branches, 656 conic branches, … (stage 8, `[script]`) | low degree; only the Shimura variety itself; it does not see `X × X` or `Y` |
| 7 | **The ℓ-adic shadow** (Tate; S41–S42) | pole orders count Tate classes | the pole of `L(H⁴(X × X), s)` at `s = 3` has order 109 / 212 / 404 over `ℚ / ℚ(i) / ℚ(ζ₈)`, equal to the explicit cycle counts (S41, `[script]`) | a pole predicts a cycle but builds none; Tate's conjecture is itself open |

### The 2026 status (claims recorded as claims)
- **Proved**: all abelian fourfolds (Markman, arXiv:2502.03415, Cor. 1.6.1 `[source, P]`); all Fermat
  fourfolds (Kang 2016 `[source, P]`; the proof was not audited here).
- **Status**: Voisin's guest post (12 Sep 2026): Markman's work is "a big recent progress", and the conjecture
  is open `[source, P]`.
- **Open frontier on Fermat varieties**: the sixfold `X^6_{44}` (MMRV, arXiv:2609.27301 `[source, P]`).
- **Unrefereed claim**: the rational Hodge conjecture for all CM abelian varieties (OpenAI, `openai/math`,
  30 Sep 2026, revised 6 Oct; companion claims withdrawn 6–7 Oct; a Lean Comparator challenge added 26 Oct)
  `[source, P for what the repository says]`. **Recorded, not checked, and not used.** Every test-bed of S43 is
  of CM type, so it would reach them all if correct; nothing here depends on it.

## Reusable components
`tau-track/TauTrack/HodgeStructures/HodgeConjectureFor.lean` (stage 1): `HodgeConjectureFor`, `IntegralHodgeConjectureFor`,
`IntegralHodgeConjectureFor.hodgeConjectureFor`, `hodgeConjectureFor_iff_finrank`, `hodgeConjectureFor_of_equiv`.
`FermatVarieties/HodgeConjectureInstances.lean`: `hodgeConjectureFor_of_equiv_kunnethModel`, `yModel`, `yModelEquiv`, `finrank_hodgeClasses_yModel`,
`hodgeConjectureFor_of_equiv_yModel`.
`CyclesOnTori/Subtori.lean` (stage 2): `Jz`, `mulVec_J_eq_Jz`, `Jz_Jz`, `pluckerZ`, `pluckerZ_comb`, `pluckerZ_Jz_mem`,
`pluckerZ_mem_of_Jz_mem_span`, `pluckerZ_e₁_e₂_not_mem`, `e₁`–`e₄`, `classEx0`, `class0xE`, `classDiag`,
`classGraphI` (with `_mem`, `classGraphI_eq`), `algEiEi`, `span_fourCurves_eq_hodgeClasses_hodgeI`,
`span_fourCurves_rational_hodgeClasses_hodgeI`.
`FermatVarieties/SexticSurface.lean` (stage 3): `IsHodge6`, `IsLinear4`, `card_hodge_sextic_surface`,
`card_nonlinear_hodge_sextic_surface`. Script `fermat_hodge_characters.py`: `is_hodge`, `is_linear`,
`is_decomposable`, `is_quasi_decomposable`, `hodge_multisets`, `table`.
Script `linear_cycle_periods.py` (stage 4): `subspaces`, `coeff_exp` (the coefficient rule), `rank_mod_p`,
the intersection formula in character coordinates.
`CyclesOnTori/NeronSeveriProduct.lean` (stage 5): `siegelPointN`, `complexStructure_siegelPointN`, `omegaN₂`, `omegaN_mem_F_one`,
`omegaN`, `plucker_omegaN`, `omegaN_one`, `wedge_omegaN_self`, `wedge_omegaN_star`, `hodgeN`,
`mem_hodgeClasses_N`, `hodgeClassesNEquiv`, `finrank_hodgeClasses_N`, `wedgeZ`, `tN₁`, `tN₂`, `wedgeZ_tN`,
`perp_hodgeClasses_iff`, `omegaN_eq_T`, `wedgeZ_tN_four`, `wedgeZ_tN_two`. Script `shioda_inose.py`: class `G`
(exact `ℚ(i)`), `wedge` on multivectors, `hodge_classes(omegas, k)` (rational Hodge classes of `Λ^k` at a
diagonal Siegel point, any `n`), `hodge_rows` (the conditions themselves), `signature`, `diagonal_product`
(saturation test over `ℤ`).
`CyclesOnTori/WeilClassesOnSurface.lean` (stage 6): `Mz`, `Mz_Mz`, `Mz_Jz`, `Mc`, `omegaBar2`, `omegaBar2_eq_star`, `Mc_omega1`,
`Mc_omegaBar2`, `weilRe`, `weilIm`, `plucker_weil`, `weilRe_mem`, `weilIm_mem`, `weilRe_eq`, `weilIm_eq`,
`omegaI_re_not_mem`, `omegaI_im_not_mem`, `omegaI_re_im`. Script `weil_classes.py`: `M_eps`, `lie_algebra`
(`𝔲(H)`, `𝔰𝔲(H)` from linear conditions), `act` (a matrix as a derivation of `Λ^k`), `invariants`, `weil_class`,
Cayley points of `U(H)`, `inverse`.
Script `hodge_locus_plane.py` (stage 7): `Setup(n)` (Jacobian ring of the rational Fermat model, degrees
`d`, `(n/2)d − n − 2`, `(n/2 + 1)d − n − 2`), `spanning_cont` (`I(P)_d + S₁A_j`, with `F = Σℓ_jA_j` checked),
`tangent_rows`, `indicator`, `basis_rows`, `rref_rank` (with kernel).
Script `special_cycles_theta.py` (stage 8): `hurwitz`, `reduced_points`, `r3`; the ℤ-basis of `NS(X)` from the
48 lines (`hnf_rows`, `solve_rational`), the integer kernel of `h·`, exact `lll` for a rational positive form,
and a Fincke–Pohst `count(d, s)` of lattice vectors in a slice (reusable for any definite lattice).

## Open problems
- (stage 1, optional) Künneth as a functor: identify TauCeti's `HodgeStructure.tensorProduct hodgeT hodgeT`
  with `hodgeTT`, and build the model of `H⁴(X × X)` from `H²(X)`.
- (stage 6, bookkeeping) Read the discriminant conventions in Schoen (1988) and Markman (arXiv:2502.03415 §1)
  and decide whether the family `H = diag(1, 1, −1, −1)` over `ℚ(i)` is Schoen's case.
- (stage 6, optional Lean) `Λ⁴` of the Siegel Hodge structure in Lean, for the rank count 3 of result 4.

## Sources
See `docs/batches/S43-notes.md` §3 (survey of 25 Nov 2026) and the graded table of stage 0(b) above.
