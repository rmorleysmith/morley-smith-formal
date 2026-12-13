# The tau-track library: documentation

This folder documents `tau-track/`, a Lean 4 library built on [Mathlib](https://github.com/leanprover-community/mathlib4)
and [TauCeti](https://github.com/TauCetiProject/TauCeti). The library studies a connected family of
explicit arithmetic objects (CM elliptic curves, newforms of levels 11, 32, and 37, quadratic and
definite-quaternion lattices across all Siegel genera, complex tori and their Hodge classes, and
zeta / `L`-function explicit formulas) and proves both classical theorems and concrete explicit
identities attached to them. Its statements are checked by the Lean kernel; the documents here say
what was proved, what was only computed, what was assumed, and how each part was reached.

## Where to start

| If you want | Read |
|---|---|
| a picture of the whole: themes, links, dependencies, timeline, open directions | [`overview/index.html`](overview/index.html) (one page, opens offline), or [`OVERVIEW.md`](OVERVIEW.md) |
| the twelve master identities, five structural bridges, and redundancy notes | [`KEY-IDENTITIES.md`](KEY-IDENTITIES.md) |
| every result in words, with its Lean name, file and grade | [`RESULTS.md`](RESULTS.md) |
| what a conditional theorem assumes | [`INPUTS.md`](INPUTS.md) |
| which axioms the theorems depend on | [`AXIOMS.md`](AXIOMS.md) |
| every module, document and script, with counts | [`INVENTORY.md`](INVENTORY.md) |
| how a result was reached, step by step | [`batches/`](batches/README.md): plans, progress logs, packages, sources |
| proofs at a glance, before opening the Lean | [`PROOF-OUTLINES.md`](PROOF-OUTLINES.md) |
| the plan and its history | [`ROADMAP.md`](ROADMAP.md) |
| the vocabulary, old and new | [`DICTIONARY.md`](DICTIONARY.md) |
| the state of the Hodge-side work | an unpublished working note |
| the numerical checks | [`NUMERICS.md`](NUMERICS.md), [`../scripts/README.md`](../scripts/README.md) |
| physical parallels, kept apart from the mathematics | the unpublished notes on physical parallels |
| an old file name from a log | [`NAMING-MAP.md`](NAMING-MAP.md) |

## The map

The Lean files are in `tau-track/TauTrack/`, in folders named by subject (`836` modules in `72`
folders, `264,139` lines). The overview page groups the foundational folders into nine themes
(themes 1–9 below), extended in December 2026 by two additional wings (themes 10–11):

1. **The two CM tori and their lattice points.** `y² + y = x³` and `y² = x³ − x`, with complex multiplication by
   `ℤ[ρ]` and `ℤ[i]`: point counts, eta quotients, modularity, Kronecker's limit formula, the zeros of `E₄` and `E₆`.
2. **The ladder of rungs and the Eisenstein factors.** The series `Σ αᵏ q^{N(α)}` over the lattice points, rung by
   rung, and the Eisenstein-type series that appear as factors.
3. **Eta quotients and the Dedekind ladder.** Eta quotients as forms and as functions on `X₀(N)`; the newform of
   level 11 and a cusp form of level 37 with `L(f, 1) = 0`; Ramanujan's `τ`; Dedekind zeta functions of cyclotomic fields.
4. **Hecke on the boundary.** Manin symbols, the cuspidal class of `X₀(11)`, central values from linear
   certificates.
5. **Siegel theta series and the work in genus 2 and 3.** The Siegel upper half-space, theta series in every
   degree, Siegel's `Φ` operator, the Schottky form.
6. **Hodge classes on `Eⁿ` and Weil classes.** Hodge structures on lattices, classes of explicit cycles, Weil
   classes on their family.
7. **The Birch and Swinnerton-Dyer ladders, ranks 0 to 3.** Descents for 11a3, 27a3, 37a1, 389a1, 5077a1; the
   formula for 11a1 from named inputs and for 27a3 given `#Ш = 1` (in both, given what is proved, the inputs
   together are the leading-coefficient clause: `INPUTS.md`).
8. **The L-functions.** Epstein zeta functions, Hecke `L`-functions of `ℚ(i)`, Rankin–Selberg, period polynomials
   and the critical values of Ramanujan's `L`-function.
9. **The Galois strand.** The newforms 5.4.a.a and 11.4.a.a congruent to `E₄` modulo 13 and modulo a prime
   above 61; Ribet's lemma by walks through stable lattices; the Ribet class in Galois cohomology and exact Selmer
   orders (`LATTICE-WALKS.md`, `S74-GALOIS-SELMER.md`).
10. **Explicit formulas, RH/GRH/ERH equivalences, and discriminant bounds** (`ExplicitFormula/`,
    `LiCriterionGRH/`, `WeilPositivityGRH/`, `OdlyzkoPoitou/`). Unconditional Barner–Weil real-space
    positivity equivalences for `ζ`, primitive Dirichlet `L`-functions, global GRH, and Dedekind
    `ζ_K`; Xian-Jin Li's 1997 derivative criterion; and Odlyzko–Poitou discriminant lower bounds
    and unramified-tower finiteness.
11. **Definite-quaternion heights, Tunnell's congruent-number theorem, and quaternary genus-2
    identities** (`GrossZagier/`, `HurwitzQuaternions/`, `TunnellBochererBSD/`). Composite-level
    `N = 32` Gross height-pairing and Rankin–Selberg trace factorization on the Pizer orders
    `R₁, R₂` of reduced discriminant `32` (index `16` in the Hurwitz maximal order); unconditional
    Tunnell–Waldspurger central `L`-value ratio (`n ≡ 3 mod 8`) and Tunnell's congruent-number
    criterion under the BSD rank clause; Fermat's rank-0 BSD for `E₁` and the `n = 219` central
    zero; explicit all-genera quaternary theta combination `yoshida32` and principal Gram-count
    identity; and universal all-`D` weighted cancellation for `yoshidaCoeff37a` via a 6D
    Klein-quadric (`Λ² ℤ⁴`) signed-permutation isometry.

The work was done in batches, numbered `S1`, `S2`, … in the roadmap. For the batches `S41` to `S56` the
documents that were kept (a progress log for each, and for most a plan, a package or a list of sources; none for
`S49`, `S50` and `S53`) are in [`batches/`](batches/README.md). The
batch number of a file is in its module docstring. The files of those batches were first kept in folders named
by batch and later regrouped by subject; [`NAMING-MAP.md`](NAMING-MAP.md) is the concordance, so that a file
name read in a log can be found.

## Grades

Every statement in the documents carries one of these grades.

- **Lean**: proved in Lean, with no `sorry`, no added axiom and no `native_decide`. The only axioms are
  `propext`, `Classical.choice` and `Quot.sound` ([`AXIOMS.md`](AXIOMS.md)).
- **Lean, given a named input**: proved in Lean from a hypothesis that stands for a theorem of the literature
  not formalised here (for example the modularity of a curve). [`INPUTS.md`](INPUTS.md) lists each input, the
  theorem it stands for, the check that it does not contain the conclusion, and its witness lemmas.
- **script**: checked by an exact or high-precision computation in `scripts/`; not a proof.
- **hand**: an argument written out in a document; not in Lean.
- In the logs and docstrings, for statements taken from the literature: **`[source, P]`**, read in the paper
  itself; **`[source, S]`**, stated only in a later or secondary source that was read; **`[memory]`**, cited from
  memory and not checked; **`[not found]`**, could not be confirmed.

Curve labels. The documents use Cremona's labels (11a1, 27a3, 37a1, …). TauCeti's names of curves follow LMFDB
(its `curve11a2` is Cremona's 11a1, its `curve27a4` is Cremona's 27a3); the library's own names (`curve27a3`,
`E27Q`) follow Cremona. Where the two differ, the row of `RESULTS.md` says which is meant.

Conjectures are called conjectures. Physical readings are called parallels or toy models and are kept in
the unpublished notes on physical parallels and in paragraphs marked as such.

## Building and checking

```bash
cd tau-track
lake exe cache get                      # Mathlib's compiled files
lake build                              # the library
lake env lean TauTrack.lean             # the root file: every module imported together
```

Every file in `tau-track/` uses the Lean module system (`module` header, no `allowNonModules`).

The toolchain is in `tau-track/lean-toolchain`, the TauCeti commit in `tau-track/lakefile.toml`. A few modules
need 8 to 10 GB of memory while they are elaborated, and the root file about 16 GB; `scripts/build_tau_track.sh`
builds under a memory limit and retries with fewer parallel jobs when the limit is reached.

```bash
python3 scripts/inventory.py            # docs/INVENTORY.md, docs/inventory.json
python3 scripts/print_axioms.py         # docs/AXIOMS.md
python3 scripts/build_results.py        # docs/RESULTS.md, checks every Lean name in it
python3 scripts/build_overview.py       # docs/OVERVIEW.md, docs/overview/index.html
scripts/run_all.sh                      # the numerical scripts
```

The nineteen results in `tau-track/` with a `Challenge.lean` (plus fourteen Mathlib-only results in
`MorleySmithFormal/`; see the README at the root) are also checked by Lean's Comparator.

## How AI was used

The questions, architectural choices, and research direction are the author's. The Lean statements
and proofs, the scripts, and these documents were written with AI assistants — **Claude** (Anthropic,
through Claude Code) and **Gemini** (Google DeepMind, through Antigravity) — under the author's
direction, in working sessions recorded in the progress logs and in each result's
`formalization.yaml`. Where several proofs or searches were made in parallel and then checked
together, the logs say so. The author's directions are given in the logs in paraphrase.

Checking the results does not rely on trusting the AI: every proof is verified by the Lean kernel against
Mathlib and TauCeti. Two further checks were made on the library as a whole. When the files were regrouped by
subject, the type of every declaration (and the value of every definition) was fingerprinted before and after;
the two lists are identical (`scripts/dump_types.py`). Independent readings of the statements and of the named
inputs were made at the end of the batches S51 and S52 and before publication; their findings are in the logs.

Sources are graded in the `-sources.md` files: read, read in part, or cited from memory. A sentence saying that
something is absent from Mathlib or TauCeti is kept only with the record of the search behind it.

## Credits

- **Mathlib** (the Lean community) and **TauCeti** (the TauCeti project; written with AI from roadmaps written
  and reviewed by people): the library rests on both. Where a proof here uses a named theorem of either, the
  module docstring says so. TauCeti provides, among much else, Hecke operators at every level, the Sturm bound,
  period polynomials and the Eichler–Shimura isomorphism, Hodge structures, Mordell–Weil and Selmer groups of
  elliptic curves, and the worked examples of curves and cubic fields that the descents start from.
- **The mathematics** combines classical and recent theorems of others — attributed in each module
  docstring, `formalization.yaml`, and the sources files (among them Jacobi, Gauss, Dedekind,
  Kronecker, Ramanujan, Hecke, Siegel, Eichler, Shimura, Manin, Deligne, Schottky, Igusa, Weil,
  Barner, Li, Odlyzko, Poitou, Tunnell, Waldspurger, Yoshida, Böcherer, Shioda, Zagier, Gross,
  Kolyvagin, Kato, Markman, and the Borweins and Garvan) — together with distinct formal proof
  routes and explicit quaternary identities (see the provenance note in the root `README.md` for
  which identities are classical and which have unknown prior status in the literature).
- No code was taken from repositories without a licence; statements of theorems proved elsewhere in Lean are
  cited, not copied.

## Licence

Apache-2.0; see `LICENSE` at the root.
