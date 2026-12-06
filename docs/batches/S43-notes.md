# S43 notes: the Hodge conjecture against our framework

Written 25 Nov 2026, after S42, at the author's request: review what we have, what the objects are and
how they relate in our framework, how that compares with the present literature, and what a proof might
look like. Tags as in the
progress files: `[Lean]`, `[script]`, `[source, P]` (the paper's own abstract or text was read),
`[source, S]` (a later source states it), `[memory]` (not yet checked), `[hand]` (computed by hand in these
notes, to be asserted in S43). The literature in §3 comes from a sourced survey made on 25 Nov 2026;
stage 0 of S43 re-checks it.

The author first raised Hodge on 27 Oct 2026 (the Hodge decomposition read as a decomposition of the
spacetime manifold, with motives feeding into Hodge theory), named it with étale cohomology as the fruitful
direction on 17 Nov, and on 21 Nov asked what Dirichlet and Hodge were each reaching for. This batch is the
first that aims at the conjecture itself.

## 1. The conjecture, in our objects

Let `M` be a smooth projective complex variety of dimension `d`, and `0 ≤ k ≤ d`.

- **The Hodge structure.** `V = H^{2k}(M, ℤ)/torsion` is a lattice, and `V ⊗ ℂ = ⊕_{p+q=2k} H^{p,q}` with
  `H^{q,p} = conj H^{p,q}` (Hodge's theorem). In Lean this is TauCeti's `HodgeStructure hℂ (2k)`: a filtration
  `F^p` of `V ⊗ ℂ` opposed to its conjugate, with pieces `H^{p,q} = F^p ∩ conj F^q`.
- **Hodge classes.** The lattice vectors in `H^{k,k}`: `hodgeClasses hs k` `[Lean, S42 9(a)]`.
  Equivalently, the classes whose integrals against every form in `F^{k+1}` vanish (periods).
- **Algebraic classes.** A subvariety `Z ⊂ M` of codimension `k` has a fundamental class `[Z] ∈ H^{2k}(M, ℤ)`
  (Poincaré dual of its homology class). It is always a Hodge class: integrating a form of type `(p, q)`
  over a complex subvariety of dimension `d − k` gives `0` unless `(p, q) = (d−k, d−k)`. The algebraic
  classes are the `ℚ`-span of the `[Z]`.
- **The Hodge conjecture.** The algebraic classes span the Hodge classes over `ℚ`. The integral version
  (span over `ℤ`) is false in general: torsion classes (Atiyah–Hirzebruch 1962), very general hypersurfaces
  in `ℙ⁴` (Kollár), and very general principally polarised abelian varieties of dimension ≥ 4
  (Engel–de Gaay Fortman–Schreieder, arXiv:2507.15704) `[source, S / S / P]`.

Three equivalent readings, each of which our framework can host:
1. **Lattices.** Two sublattices of `V`, `Alg ⊆ Hdg`; the conjecture says they have the same rank. This
   is what S41 and S42 checked on `X × X` (404 = 404) and `Y` (142 = 142).
2. **Characters (Fermat varieties, CM abelian varieties).** The group `μ_m^{n+2}` acts on the Fermat
   variety `X_m^n`, `H^n_prim` splits into lines indexed by characters `a = (a₀, …, a_{n+1})`, `aᵢ ≠ 0`,
   `∑aᵢ ≡ 0 mod m`, and `a` is a Hodge class iff `∑⟨taᵢ/m⟩ = n/2 + 1` for every `t` prime to `m` (Shioda)
   `[source, P via survey]`. The conjecture asks for a cycle with a nonzero component on each such line.
3. **Symmetry.** The Hodge classes in all tensor spaces `V^{⊗a} ⊗ (V^∨)^{⊗b}` are the invariants of the
   Hodge group `Hg ⊆ GL(V)` (the smallest `ℚ`-group containing the circle that rotates `H^{p,q}` by
   `z^{p−q}`) `[memory]`. The conjecture is a statement about which invariants of a symmetry group are
   realised by geometry.

## 2. What we have, and how the objects relate now

| Object | Where | Status | Role |
|---|---|---|---|
| Hodge structures on lattices: weight 1 (`siegelHodgeStructure Z`), weight 2 of K3 type (`k3HodgeStructure` from `Ω`), weight `2w` with `h^{2w,0} = 1` (`isoHodgeStructure`), `T`, `T ⊗ T`, direct sums, pure and off-middle pieces | the S42 files of `TauTrack/` (present paths in `docs/NAMING-MAP.md`) | `[Lean]` | the Hodge side |
| `hodgeClasses` and their ranks: 4 (`E_i × E_i`), 0 (`T`), 2 (`T ⊗ T`), 404 (Künneth model of `X × X`) | `HodgeStructures/HodgeClasses`, `WeightTwoPlucker`, `IsotropicHodge`, `KunnethCount` | `[Lean]` | the Hodge side, counted |
| TauCeti at our pin: polarisations, period domains, Tate twists, tensor products, rational substructures, semisimplicity, mixed Hodge structures. TauCeti `main` adds the Mumford–Tate group and Chow groups (no cycle class map; S43 stage 0(a)) | `TauCeti/Geometry/Hodge/` | `[Lean, TauCeti]` | largely unused so far |
| Characters of `μ₄⁴`, `μ₄⁶` with Hodge types 1/19/1, 21/141/21 and Galois stability | `FermatVarieties/Characters`, `FermatFourfoldChars` | `[Lean, decide]` | the character reading |
| Cycles: 48 lines on `X`, 960 planes on `Y`, the diagonal and the graph of `σ : x₀ ↦ ix₀`, products | `fermat_quartic_ns.py`, `fermat_quartic_table.py`, `fermat_fourfold.py` | `[script]` | the algebraic side, as intersection numbers |
| Ranks of algebraic classes: 20 (`NS(X)`), 404 (`X × X`), 142 (`Y`) | same | `[script]` | algebraic = Hodge, numerically |
| Tate classes as poles: 109 / 212 / 404 and 46 / 92 / 142 over `ℚ / ℚ(i) / ℚ(ζ₈)` | S41 stage 5, S42 stage 8 | `[script]` | the ℓ-adic shadow |
| Periods: `ϖ`, Pham's polyhedron, the period `−ζ₈ϖ²` of a cycle on `X` | `pham_polyhedron.py`, `lemniscate_periods.py` | `[script]` | the bridge (periods test Hodge-ness) |
| Lattices `NS`, `T = diag(8,8)`, the glue to the K3 lattice, integral Hodge classes in `T ⊗ T` | `fermat_glue.py` | `[script]` | the integral question |
| Siegel tower (degree-`g` theta series count `g`-tuples of vectors); Kudla–Millson as a statement | S41, S42 stage 5 | `[Lean]`, `[script]`, statement | special cycles |
| Motives: `Δ_T` as a Chow–Künneth projector, the dictionary | S41 stage 5, `DICTIONARY.md` | `[script]`, words | the organising language |

**How they relate today.** The Hodge side is formal and the algebraic side is numerical. They meet only
through equal ranks: S41 computed the rank of the span of explicit cycles from their intersection matrix,
S42 computed the rank of the Hodge classes in Lean (with Künneth as a hypothesis), and the numbers agree.
Nothing in our libraries knows that a line is a Hodge class: there is no cycle class map in Mathlib or in
TauCeti (pin or `main`) `[source, P via survey; stage 0]`. The bridges we already own are the ones that make
the comparison sound:
- **periods** (Pham's polyhedron computes integrals over actual cycles),
- **characters** (both sides decompose under `μ_m^{n+2}`, so the comparison is line by line),
- **Plücker vectors** (the class of a subtorus of an abelian variety is the wedge of its lattice basis,
  which our 9(b) machinery can test for Hodge-ness directly).

**Worked example `[hand]`: the Lefschetz `(1,1)` theorem on `E_i × E_i`.** With `J e₁ = e₃`, `J e₂ = e₄` (the
complex structure of `Z = i·1₂`), the Hodge classes in `Λ²ℤ⁴` are `(v₁₂, v₁₃, v₁₄, v₂₃, v₂₄, v₃₄) = (a, c, b, b, d, a)`
(S42 9(b)). Four complex subtori and their Plücker vectors:
- `E × 0 = span(e₁, e₃)`: `e₁₃`, so `c = 1`;
- `0 × E = span(e₂, e₄)`: `e₂₄`, so `d = 1`;
- the diagonal `span(e₁ + e₂, e₃ + e₄)`: `e₁₃ + e₁₄ + e₂₃ + e₂₄`, so `(b, c, d) = (1, 1, 1)`;
- the graph of `i`, `span(e₁ + e₄, e₃ − e₂)`: `e₁₃ − e₁₂ − e₃₄ + e₂₄`, so `(a, c, d) = (−1, 1, 1)`.
In the coordinates `(a, b, c, d)` the matrix of these four is unimodular. So the four subtori span the
Hodge classes over `ℤ`: the integral Hodge conjecture for this surface, by hand. Stage 2 proves it in Lean.

**Worked example `[hand]`: the 404 through characters.** On `X × X`, a pair `(a, b)` of primitive characters
is a Hodge class iff `⟨a⟩ + ⟨b⟩ = 4` (the condition for `t = 3` then holds automatically, since
`⟨3a⟩ = 4 − ⟨a⟩`). That gives `19·19 + 1 + 1 = 363`. Add `h ⊗ h`, `h ⊗ (19)`, `(19) ⊗ h` (39) and
`H⁰ ⊗ H⁴`, `H⁴ ⊗ H⁰` (2): `404`, the Lean count of S42 9(d) read a third way (after the Künneth pieces and the
Hodge-group invariants of `dictionary_examples.py`).

**Scratch result `[script, scratch; stage 3 asserts it]`: where linear cycles stop on Fermat varieties.** By
Shioda's criterion, the Hodge characters of `X_m^n` for `n = 2, 4`, `m ≤ 24` all split into pairs
`aᵢ + aⱼ ≡ 0 mod m` (the characters that linear subspaces carry) when `m` is prime or `m = 4`. The first
degree where some do not is `m = 6`:

| `m` | Hodge characters on `X_m^2` | not pair-split | on `X_m^4` | not pair-split |
|---|---|---|---|---|
| 4 | 19 | 0 | 141 | 0 |
| 5 | 36 | 0 | 400 | 0 |
| 6 | 85 | 24 | 1751 | 750 |
| 8 | 175 | 48 | 5881 | 2580 |
| 12 | 643 | 312 | 52991 | 37890 |

These are not open cases: Shioda proved the conjecture for every Fermat variety of degree `m ≤ 20`, using
cycles beyond linear subspaces (his inductive structure `X^r × X^s ⇢ X^{r+s}` and "quasi-decomposable"
characters) `[source, P via survey]`. The table shows where the *simplest* cycles stop, which is where a
proof has to start inventing.

## 3. The present literature (survey of 25 Nov 2026)

### 3.1 Known cases, and where our test-beds sit

| Case | Result | Our test-bed |
|---|---|---|
| Divisors; all varieties of dimension ≤ 3 | Lefschetz `(1,1)` (1924) and hard Lefschetz `[S]` | `E_i × E_i`, `X` |
| Uniruled fourfolds, hence quartic and quintic fourfolds | Conte–Murre, Math. Ann. 238 (1978) `[S]` | `Y` (also by Shioda/Ran) |
| Cubic fourfolds | Zucker, Compositio 34 (1977) `[P, record]` | — |
| Fermat varieties of degree `≤ 20`, all dimensions | Shioda, Math. Ann. 245 (1979) `[P via survey]` | `X`, `Y` (degree 4) |
| Fermat, degree prime or 4: linear subspaces generate | Ran, Compositio 42 (1980), with Shioda `[P via survey]` | `X`, `Y` |
| Fermat, further degrees | Aoki, Math. Ann. 266 (1983), J. Math. Soc. Japan 39 (1987) `[S]`; da Silva, Exp. Results 2 (2021): fourfolds, `d ≤ 100` prime to 6 `[P]`; Jumagulov, arXiv:2608.18134 (2026): fourfolds, odd `d ≤ 199`, computer-assisted with certificates `[P]`; Miranda–Movasati–Rufino–Villaflor, arXiv:2609.27301 (Sep 2026): all dimensions for `d < 65` except `44, 51, 52`; **smallest open case `X^6_{44}`**; sixfolds conjecturally reduce to four exceptional tuples `ξ₄₄, ξ₅₁, ξ₅₂, ξ₆₈` `[P]` | the frontier beyond our degree-6 table |
| **All Fermat fourfolds** (and threefolds), any degree | Kang, Bull. Aust. Math. Soc. 93 (2016), **Cor. 3.2**: the generalised Hodge conjecture for `X_m^n`, `n = 3, 4`, every `m` (checked in the full text by S43 stage 0(b); the abstract alone says "certain Fermat varieties") `[P]` | `Y` and every Fermat fourfold |
| Weil classes on abelian fourfolds | Weil (Collected Papers III); Schoen, Compositio 65 (1988): `K = ℚ(i)`, discriminant −1; Schoen 1998: `ℚ(√−3)`; van Geemen 1994/96; Moonen–Zarhin (simple fourfolds: `H^{2,2}` = divisor products + Weil classes) `[S]` | stage 6 (exactly Schoen's `ℚ(i)` case) |
| **All abelian fourfolds** | Markman, JEMS 25 (2023) (generic Weil fourfold of discriminant 1) `[P]`; Markman, arXiv:2502.03415 (2025): Hodge–Weil classes on abelian sixfolds of Weil type with discriminant −1 are algebraic, and Cor. 1.6.1: the conjecture holds for all abelian fourfolds `[P]`; other proofs for Weil fourfolds: Floccari–Fu, J. Math. Pures Appl. 210 (2026); van Geemen–Rapagnetta, arXiv:2607.18341 `[P]`; dimension ≤ 5 "known to follow" (Markman's ICM 2026 survey, arXiv:2509.23403) `[P]` | stage 6 |
| Products of K3 surfaces | Ramón-Marí, Collect. Math. 59 (2008): self-products of a K3 whose `End_Hdg(T)` is a CM field `[P]`; Buskin, J. reine angew. Math. 755 (2019): every rational Hodge isometry between K3 surfaces is algebraic `[P]`; Huybrechts, CMH 94 (2019); Markman, Compositio 160 (2024): `K3^{[n]}` type `[P]` | `X × X` (CM by `ℚ(i)`: Ramón-Marí applies) |
| Hyper-Kähler varieties of generalised Kummer type, dimension divisible by 4 | Floccari–Fu, arXiv:2610.31740 (v2 23 Nov 2026), with Foster arXiv:2512.04114 `[P]` | — |
| Shioda–Inose | Morrison, Invent. Math. 75 (1984): structure for `ρ = 19, 20` `[S]`. **The Fermat quartic: `T(X) = T(E_i × E_{4i})`, and `X = Km(E_i × E_{2i})`** (Schütt, arXiv:0808.1061, Ex. 7) `[P]` | stage 5 |

### 3.2 Structural results
- **Absolute Hodge.** Every Hodge class on an abelian variety is absolutely Hodge (Deligne 1982, LNM 900)
  `[S]`. **Motivated cycles** (André, Publ. IHÉS 83, 1996) `[P, record]`.
- **Hodge loci.** Algebraic (Cattani–Deligne–Kaplan, JAMS 8, 1995) `[S]`; reproved by o-minimal
  definability of period maps (Bakker–Klingler–Tsimerman, JAMS 33, 2020) `[P]`. Distribution
  (Baldi–Klingler–Ullmo, Invent. Math., arXiv:2107.08838): at level ≥ 3 the positive-dimensional Hodge locus
  is a finite union of special subvarieties; at levels 1–2 it is dense once it contains one typical special
  subvariety `[P]`.
- **Theta lifts.** Bergeron–Millson–Moeglin (arXiv:1110.3049; venue unconfirmed): on `O(p, 2)` Shimura
  varieties the conjecture holds in degree `< (p+1)/3`, using Arthur's classification `[P]`.
  Bergeron–Li–Millson–Moeglin (Invent. Math. 208, 2017): `H^{2r}` of the moduli of quasi-polarised K3
  surfaces is spanned by Noether–Lefschetz cycles for `r ≤ 4` (`r = 1` is the Noether–Lefschetz
  conjecture), and Hodge classes in `H^{2r}`, `r < (p+1)/3`, on `SO(p, 2)` Shimura varieties are special
  cycles; the Kudla–Millson lift produces the special-cycle classes `[P]`.
- **Periods of linear cycles.** Movasati–Villaflor Loyola, PAMQ 14 (2018), arXiv:1705.00084; their book
  *A Course in Hodge Theory: Periods of Algebraic Cycles* (IMPA 2021) `[P / S]`.
- **Limits.** On compact Kähler manifolds Hodge classes need not come from coherent sheaves (Voisin,
  IMRN 2002) `[P]`; the integral failures of §1.
- **Standard conjectures.** The Hodge conjecture implies the Lefschetz standard conjecture in
  characteristic 0 (the inverse Lefschetz operator is a Hodge class on `M × M`) `[S]`; the Hodge conjecture
  for CM abelian varieties implies the Hodge standard conjecture for abelian varieties in all
  characteristics (Milne, Ann. Math. 155, 2002) `[P]`.

### 3.3 Status and claims in 2026
- **Status.** Voisin, guest post on Tao's blog, 12 Sep 2026 ("The status of the Hodge conjecture"): Markman's
  work is "a big recent progress"; the conjecture remains open `[P]`.
- **An unrefereed claim to track.** OpenAI, "The rational Hodge conjecture for CM abelian varieties"
  (github.com/openai/math, 30 Sep 2026, revised 6 Oct): Thm 1.1 claims `CH^p(A)_ℚ → Hdg^{2p}(A)` is surjective
  for every complex abelian variety with complex multiplication, every `p`, with claimed corollaries (Tate
  for abelian varieties over finite fields; the Hodge standard conjecture via Milne). Not peer reviewed;
  companion claims (split abelian eightfolds, Kuga–Satake for K3 surfaces, products of K3 surfaces) were
  withdrawn on 6–7 Oct for a sign error; a Lean Comparator challenge was added on 26 Oct 2026, built on the
  `Paul-Lez/HodgeConjecture` definitions; no independent verification found `[P]`. **Why it matters here:**
  every test-bed of ours is of CM type (Fermat varieties through Fermat curves, whose Jacobians have CM;
  `X × X` through `E_i × E_{4i}`). If the claim stands, the standard reductions would cover all of them,
  including the open Fermat cases above `[memory, the reductions; stage 0]`. We record it and do not try
  to check it.
- **Unrefereed proofs of the full conjecture** (PhilArchive, Zenodo): titles only, not credible.

### 3.4 Formalisation
- `Paul-Lez/HodgeConjecture` (Sep 2026, Imperial Formal Conjectures workshop, work in progress; Apache-2.0
  per our S42 9(a) record): `HodgeConjecture : Prop := ∀ X smooth integral projective over ℂ, p,
  Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p` `[P]`.
- `google-deepmind/formal-conjectures`: not merged; open pull requests #5538, #5585, #5609 `[P]`.
- TauCeti `main`: about 57 files in `Geometry/Hodge`, with the Mumford–Tate group, period domains, the Weil
  operator; Chow groups elsewhere; no cycle class map and no statement of the conjecture `[P]`.

**Where we sit.** Every test-bed of ours is inside the proved range: divisors, quartic fourfolds, Fermat
degree 4, products of a CM K3, abelian fourfolds. That is what makes them good for learning: each has a
known proof we can take apart. The frontier is close in two directions: Fermat varieties of higher degree
(the first open case is a sixfold of degree 44), and the 2026 claim for CM abelian varieties, which would
reach all CM test-beds at once.

## 5. What is needed to begin

- **Lean.** A statement of the conjecture for a Hodge structure with a given sublattice of algebraic
  classes (no cycle class map exists, S43 stage 0(a), so the sublattice is an input; `Paul-Lez/HodgeConjecture` has the
  scheme-level statement); cycle classes of subtori as Plücker vectors, with "complex subtorus ⇒ Hodge class";
  TauCeti's `TensorProduct` and `Semisimple` to make Künneth and the decomposition into simple pieces
  functorial; Shioda's criterion by `decide` for small `m`.
- **The TauCeti pin.** `main` has the Mumford–Tate group and Chow groups, which stages 1 and 6 could use.
  The pin was moved from `83769e4` to `main` (`522d48f`, Lean v4.37.0-rc1) on 25 Nov 2026, before S43.
- **Scripts.** Hodge characters and decomposability for `m ≤ 24`; periods of linear cycles; the Weil-type
  Hodge structure on an abelian fourfold; the Jacobian ring at the Fermat point; `r₃(n) = 12H(4n)`.
- **Reading, in order.** Voisin's 2026 post (the status, for a general reader); Lewis, *A Survey of the
  Hodge Conjecture*; Voisin, *Hodge Theory and Complex Algebraic Geometry* I–II; Huybrechts, *Lectures on K3
  Surfaces* (Kuga–Satake, Shioda–Inose); Schütt, arXiv:0808.1061 (the Fermat quartic); Movasati and Villaflor
  Loyola's book; van Geemen on Weil classes; Markman's ICM survey arXiv:2509.23403; Miranda–Movasati–
  Rufino–Villaflor arXiv:2609.27301 (the Fermat frontier).
- **Teaching.** Each notion is introduced on an explicit lattice first. The Plücker example of §2 is the
  model.
