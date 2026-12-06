# S44 progress

Started 25 Nov 2026, night, on TauCeti `main` (`522d48f`, Lean v4.37.0-rc1, Mathlib `31ce06e`). Notes:
`docs/batches/S44-notes.md`.

The motif (chosen by the author): a new phenomenon begins after 3, and its formula is already in hand.

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been run.
`[source, P]` the paper's own text or abstract was read; `[source, S]` a later source states it.
`[memory]` not yet checked. `[hand]` computed by hand here, to be asserted.

## The split (theta sees the blocks, Hodge lives off the diagonal)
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
- **The two rings** (June corpus, `hsln_two_rings.py`): the Cauchy ring (q-series products)
  is the theta side, multiplying over blocks; the Dirichlet/Hecke ring acts by `V_d`, `T_n`, whose
  correspondences are graphs of isogenies, i.e. cross-term Hodge classes. "`T_n` is not `M_*`-linear" is the
  split seen on modular forms (`[hand]`, a parallel).
Strings: (1) order of `J` in `Z₁₂` at products; (2) `E_i⁴` as the crossing of the Jacobian closure, the Weil
family and the product stratum; (3) genus 6, 3+3: `J = 0` on products of threefolds, Hodge on the sixfolds via
`Hom(H³(A), H³(B))` (literature to check).

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 0(a). Library scan: theta constants with characteristics, Riemann theta, Jacobians, Torelli, Schottky, rank-16 lattices, dimension formulas, hyperelliptic curves | **done 25 Nov 2026** | this file | see git log |
| 0(b). Sources: Igusa, Poor–Yuen, Grushevsky–Salvati Manni (genus 5), the Torelli criterion, van Geemen on Weil type, arXiv:1209.5997, Mumford 1969, heterotic references; a curve-theoretic construction for `y² = x·h(x²)`? | **done 25 Nov 2026** | this file | see git log |
| 1. The count: `dim ℍ_g = g(g + 1)/2`, `3g − 3`, defect `(g − 2)(g − 3)/2` | **done 25 Nov 2026** | `Schottky/DimensionCount.lean` | see git log |
| 2. The formula evaluated: theta constants, `J⁽ᵍ⁾` for `g ≤ 5` | **done 25 Nov 2026** | `schottky_theta.py` | see git log |
| 3. The product principle in Lean | **done 25 Nov 2026** | `Schottky/ProductPrinciple.lean` | see git log |
| 4. A genus-4 Jacobian, numerically | **done 25 Nov 2026** | `genus4_jacobian.py` | see git log |
| 5. Weil-type Jacobians `y² = x·h(x²)` | **done 25 Nov 2026** | `weil_jacobian.py` | see git log |
| 6. What the curve gives | **done 25 Nov 2026** | `curve_classes.py` | see git log |
| 7. After four | **done 25 Nov 2026** | `genus5_after_four.py`, this file | see git log |
| 8. Physical reading and synthesis | **done 25 Nov 2026** | this file | see git log |
| 9. Dictionary additions | **done 25 Nov 2026** | `docs/DICTIONARY.md` §6 (10 entries) | see git log |

**S44 complete, 25 Nov 2026.** Stages 0–7 verified (2 Lean files in the S44 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`), no `sorry`, standard
axioms; the full `lake build` passes, 22,479 jobs; 7 asserting scripts), stages 8–9 done, nothing parked. ROADMAP row S44.

## Stage 0(a): what exists in Lean (25 Nov 2026)

### Definitions
- **Riemann surface of genus `g`**: a compact connected complex curve; topologically a surface with `g` holes
  (`docs/DICTIONARY.md`, "Genus"). It has a `g`-dimensional space of holomorphic 1-forms (differentials) and
  `2g` independent loops. Example: the elliptic curve `E_i` (`g = 1`) has the one form `dz` and the loops `1`, `i`.
- **Period matrix** (Riemann): choose loops `a₁, …, a_g, b₁, …, b_g` meeting like the standard symplectic basis,
  and normalise the 1-forms `ω_j` so that `∫_{a_k} ω_j = δ_{jk}`; then `Z_{jk} = ∫_{b_k} ω_j` is a symmetric `g × g`
  matrix with `Im Z > 0`, a point of `ℍ_g`, defined up to `Sp(2g, ℤ)`. Example: for `E_τ`, `Z = (τ)`.
- **Jacobian** `J(C) = ℂ^g/(ℤ^g + Zℤ^g)`, a principally polarised abelian variety of dimension `g`. **Torelli's
  theorem** `[memory]`: `C` is determined by `J(C)` with its polarisation. The **Torelli map** `M_g → A_g` sends a
  curve to its Jacobian; the **Schottky problem** asks for its image.
- **Theta constants with characteristics**: for `ε = (a, b) ∈ {0, 1}^{2g}`,
  `θ[ε](Z) = Σ_{n ∈ ℤ^g} exp(πi (n + a/2)ᵀ Z (n + a/2) + πi (n + a/2)ᵀ b)`, even when `a·b` is even. In genus 1 the
  three even ones are the classical `θ₃ = θ[00]`, `θ₄ = θ[01]`, `θ₂ = θ[10]`.

### Search (25 Nov 2026)
Local, full file counts (no truncation), TauCeti `main` `522d48f` and its Mathlib `31ce06e`:

| Term | TauCeti files | Mathlib files | What the hits are |
|---|---|---|---|
| `jacobiTheta₂` | 7 | 5 | genus-1 theta functions `θ(z, τ)` only |
| Riemann theta in genus `g` (`RiemannTheta`) | 0 | 0 | — |
| theta constants, characteristics | 5 | 0 | genus 1 only (`JacobiTheta/Basic.lean`, `ModularLambda/Basic.lean`, Grössencharacter theta) |
| `Schottky` | 14 | 0 | **the Schottky double of a bordered Riemann surface** (`Complex/BorderedHolomorphic/SchottkyDouble/`), a different Schottky; nothing on the Schottky problem or form |
| `Torelli` | 0 | 0 | — |
| period matrix | 5 | 0 | period matrices of lattices and quadratic orders (`ZLattice/PeriodMatrix.lean`), not of curves |
| Riemann surface | 325 | 0 | complex manifolds, holomorphic 1-forms (`CauchyRiemann/HolomorphicOneForm.lean`), symmetric powers (`Manifold/SymmetricPower/`), J-holomorphic curves; no period map |
| Jacobian variety | 3 | 0 | `WeilDivisor/AbelJacobi/`: the Abel–Jacobi map at the level of divisor classes (`Pic⁰`), "without line bundles, the Picard scheme or the Jacobian variety" |
| hyperelliptic | 29 | 0 | `FieldTheory/FunctionField/Hyperelliptic/` (13 files): **regular differentials `ω₀, xω₀, …, x^{g−1}ω₀` with `ω₀ = dx/y` for `y² = f(x)`** (`RegularDifferential.lean`), automorphisms preserve `k(x)` and the hyperelliptic involution generates the kernel (`Automorphism.lean`), genus, Weierstrass gaps |
| `E₈` | 151 | 2 | `IntegralLattice/` (genus, mass of even unimodular lattices), `ThetaSeries/E8.lean`, Niemeier lattices |
| `D₁₆` | 17 | 0 | **`D₁₆⁺` = `checkerboardPlusLattice (8 * 2)`** (`RootLattice/TypeD/Plus.lean`: `Dₙ ∪ (s + Dₙ)`, even unimodular for `8 ∣ n`) |
| unimodular | 344 | 5 | even unimodular lattices, genus and mass |
| Weil type, abelian fourfold, trigonal | 0 (2 unrelated) | 0 | Hecke characters, trigonalizable groups |

The two finds that change the plan:
- **`TauCeti/NumberTheory/ModularForms/ThetaSeries/RankSixteen.lean`**: every even unimodular lattice of rank 16
  has theta series `E₄²` (`thetaSeries_realModel_eq_E₄_sq`); `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺} = E₄²`
  (`thetaSeries_realModel_e8PowLattice_two`, `thetaSeries_realModel_checkerboardPlusLattice_sixteen`); and the two
  lattices are not isometric (`not_forall_exists_map_eq_of_thetaSeries_eq`). **This is degree 1 of the motif,
  already proved** `[Lean, TauCeti]`.
- **Mathlib `NumberTheory/ModularForms/LevelOne/DimensionFormula.lean`**: `ModularForm.rank_eq_one_add_rank_cuspForm`
  (even `k ≥ 3`) and `CuspForm.rank_eq_zero_of_weight_lt_twelve` give `dim M₈(SL₂(ℤ)) = 1`, the degree-1 reason
  for the equality.

Remote (GitHub code search, 25 Nov 2026; control searches return 30 and 365 hits, so the zeros are real):
`google-deepmind/formal-conjectures`: 0 for `Schottky`, `Torelli`, Jacobian with genus, theta characteristic.
`Paul-Lez/HodgeConjecture`: 0 for `Schottky` and `theta`; 1 for `Jacobian`, the Jacobian criterion of commutative
algebra (`Cycle/Component/LocalGenerator.lean`), not the Jacobian of a curve.

Ours (`tau-track/TauTrack/Siegel/`): `siegelTheta` in every degree, `siegelTheta_orthSum`, `siegelTheta_fromBlocks`,
`siegelTheta_m1` (degree 1 = `ZLattice.thetaSeries`, the bridge to TauCeti's `RankSixteen`), `thetaModularForm`,
`thetaE8 n`, `Equivariance.lean` (`g_γ J_{γZ} = J_Z g_γ`).

### What this means for the stages
- **Stage 3** can discharge its degree-1 hypothesis from TauCeti (`RankSixteen.lean` through `siegelTheta_m1`, if the
  real-model lattices fit our `Submodule ℤ E` interface; to check). `D₁₆⁺` exists, so the optional Lean lattice is
  available. Degrees 2 and 3 stay named hypotheses with sources.
- **Stage 2** must build theta constants with characteristics itself (script); the search above (25 Nov 2026)
  found nothing for genus `g ≥ 2`.
- **Stage 4**: the search above (25 Nov 2026) found no period matrices of curves; it stays a script.
- **Stage 5** may use TauCeti's hyperelliptic regular differentials for the signature `(2, 2)` in Lean (the basis
  `xᵏ dx/y` is there; the action of `σ: x ↦ −x, y ↦ iy` would have to be added).
- The searches above (25 Nov 2026) found the Schottky problem, the Torelli map and Weil-type Jacobians in none of
  the libraries listed.

### Worked example `[hand]`, to be asserted in stage 2
The numbers of even characteristics are `2^{g−1}(2^g + 1)`: 3, 10, 36, 136, 528 for `g = 1, …, 5`. In genus 1 the
formula `Θ_{E₈} = ½(θ₂⁸ + θ₃⁸ + θ₄⁸)` is the sum over the 3, and TauCeti's `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺} = E₄²` says
`¼(θ₂⁸ + θ₃⁸ + θ₄⁸)² = ½(θ₂¹⁶ + θ₃¹⁶ + θ₄¹⁶)`, i.e. `J⁽¹⁾ = 0`. The dimension count of stage 1 at `g = 1, …, 5`:
`dim ℍ_g = 1, 3, 6, 10, 15`; `3g − 3 = 0, 3, 6, 9, 12` (for `g = 1` the curves have one modulus, `τ`); defect
`(g − 2)(g − 3)/2 = 1, 0, 0, 1, 3`, the value at `g = 1` being the formula's, not the geometry's.

**Motif line**: degree 1 of "up to 3" is in the library already; the rest of "up to 3" (degrees 2, 3) and all of
"at 4" are ours to build.

## Stage 0(b): the sources, read and graded (25 Nov 2026)

Read directly (arXiv API abstracts; full text through ar5iv where a statement had to be checked):
Grushevsky–Salvati Manni arXiv:0809.1391 (full text); Howe arXiv:1108.5393 (full text, §§3–4); abstracts of
Oura–Poor–Salvati Manni–Yuen 0811.2259, Dalla Piazza–Girola–Cacciatori 1009.4133, Henriksson–Kakkar–McPeak
2112.05168, Dunin-Barkowski–Sleptsov–Stern 1208.2324, Lombardo–Peters–Schütt 1209.5997, van Geemen math/9903146 and
2108.02087, Koike math/0211304, Moonen–Zarhin math/9901113.

### Definitions
- A curve is **hyperelliptic** if it is a double cover of the line (`y² = f(x)`), **trigonal** if it has a map of
  degree 3 to the line. In genus 5 the trigonal curves form a divisor (dimension 11 in `M₅`, dimension 12), the
  **Brill–Noether divisor**; hyperelliptic curves lie in it (a `g¹₂` plus a base point is a `g¹₃`) `[hand]`.
- The **Prym variety** of a double cover `C̃ → C` is the part of `J(C̃)` on which the involution acts by `−1`. Pryms of
  genus-5 double covers are 4-dimensional (the Prym map `R₅ → A₄`).

### Results
| Statement | Grade | Where | Used in |
|---|---|---|---|
| Schottky built a modular form vanishing on the genus-4 Jacobians; **Igusa proved it irreducible, so it defines `M₄ ⊂ A₄`**, and showed it equals a weight-8 form in theta constants | `[source, S]` (Grushevsky–Salvati Manni §1, citing Igusa 1981) | 0809.1391 | 2, 3, 4 |
| **`F_g` vanishes identically on `A_g` for `g ≤ 3`**: by Riemann's bilinear relations for `g = 1, 2`; for `g = 3` it is the only relation among second-order theta constants | `[source, S]` (GSM §1) | 0809.1391 | 2 ("up to 3") |
| **Igusa's identity in every genus**: `(f₄⁽ᵍ⁾)² − f₈⁽ᵍ⁾ = 2^{−2g}((1 − 2^g) S_{0,16} + 2 S_{1,8})`, where `f₄, f₈` are the theta series of `E₈` and `D₁₆⁺` and `S_{a,b}` are symmetric sums of theta constants (`S_{0,16} = Σθ_m¹⁶`) | `[source, S]` (GSM eq. (2), citing Igusa) | 0809.1391 | 2 (normalisation of `J`) |
| **Genus 5: `F₅` does not vanish identically on the Jacobians (`M₅`) (Thm 15), and its zero locus in `M₅` is the Brill–Noether divisor, i.e. the trigonal curves (Cor. 17)**; `F_g` is known to vanish on hyperelliptic Jacobians in every genus | `[source, P]` | 0809.1391 | 7 |
| The cosmological constant of the original genus-5 superstring ansatz is `Ξ⁽⁵⁾ = −(51/217)((f₄⁽⁵⁾)² − f₈⁽⁵⁾)` (Thm 13), hence non-zero; a modified ansatz vanishes | `[source, P]` | 0809.1391 | 8 |
| **Torelli criterion**: if a polarised Jacobian has automorphism group of order divisible by 4, then `C` has an involution with quotient of positive genus, or `C` is hyperelliptic with an automorphism of order 4 squaring to the hyperelliptic involution | `[source, P]` (Howe §3, citing Milne, *Jacobian varieties*, Thm 12.1) | 1108.5393 | 5 |
| Every order-4 automorphism of a genus-4 hyperelliptic curve squares to the hyperelliptic involution | `[source, S]` (Howe §4.2, citing his ref. [5], Thm 1.1) | 1108.5393 | 5 |
| Theta series of the rank-16 self-dual lattices: their linear relations classified in each genus; `dim [Γ₄(1,2), 8]₀ = 2` | `[source, P]` abstract | 0811.2259 | 2 |
| Classical theta constants and lattice theta series agree for the superstring proposals up to genus 4; in genus 5, up to the Schottky form | `[source, P]` abstract | 1009.4133 | 8 |
| Higher-genus partition functions of code CFTs as enumerator polynomials, with `Sp(2g, ℤ)` acting linearly on `2^g` variables | `[source, P]` abstract | 2112.05168 | 8 |
| The two genus-5 superstring ansätze (Grushevsky, OPSMY) differ; a combined one gives a vanishing genus-4 two-point function | `[source, P]` abstract | 1208.2324 | 8 |
| K3 double planes branched in 6 lines and abelian fourfolds of Weil type: two moduli interpretations compared; Kuga–Satake on special divisors | `[source, P]` abstract | 1209.5997 | 7, 9 |
| `k ↦ (k, k, k̄, k̄)` on `E⁴` (`End_ℚ(E) = K`) gives a fourfold of Weil type; which Hodge classes on `J × J` deform to Weil type | `[source, P]` abstract; the `(k, k, k̄, k̄)` sentence `[source, S via search summary]` | 2108.02087 | 5 (our CM point is this) |
| Kuga–Satake varieties and a connection between the Hodge conjecture for abelian fourfolds and Kuga–Satake | `[source, P]` abstract | math/9903146 | 7 |
| **Hodge rings of all abelian varieties of dimension ≤ 5 are generated by divisor classes and Weil classes on (quotients of) them** | `[source, P]` abstract | Moonen–Zarhin math/9901113 | 6, 7 |
| Weil classes on Weil-type **sixfolds** over `ℚ(i)`, discriminant 1, are algebraic (a Prym map is dominant, then Schoen); inside, fourfolds over `ℚ(i)` through Schoen's Prop. 10 | `[source, P]` abstract for sixfolds; `[source, S via search summary]` for fourfolds | math/0211304 | 6 |
| Shiota (KP equation), Krichever (trisecants): the general Schottky problem | `[memory]` | not read | 7 |
| Poor–Yuen: weight-8 cusp forms in degree 4 spanned by `J` | `[source, S]` (S42 5(c)) | — | 2 |

**Corrections to `docs/batches/S44-notes.md` (kept here, the notes stay as written):**
1. *Mumford's fourfolds*: the notes say "extra Hodge classes with `End = ℤ`". By Moonen–Zarhin, the Hodge ring of
   any abelian variety of dimension ≤ 5 is generated by divisors and Weil classes on quotients; with `End = ℤ` there
   are no Weil classes, so **a Mumford fourfold has no exceptional classes in its own cohomology ring**. What
   Mumford showed is that its Hodge group is smaller than `Sp₈` although `End = ℤ` `[memory]`: the symmetry is not
   detected by endomorphisms. Exceptional classes then appear on powers `A^k` `[memory]`. Stage 7 must say this.
2. *Koike* is about sixfolds; its fourfold statement is a quoted remark, graded `[source, S]`.
3. *Normalisation*: GSM print `F_g := (2^g − 1)Σθ_m¹⁶ − 2(Σθ_m⁸)²` in §1 next to eq. (2), which has
   `2 S_{1,8}`; the two agree only if `S_{1,8}` is the sum over unordered pairs `m ≠ n` of `θ_m⁸θ_n⁸`. Stage 2 uses
   the lattice definition `J⁽ᵍ⁾ = (f₄⁽ᵍ⁾)² − f₈⁽ᵍ⁾` with `f₄ = 2^{−g}Σθ_m⁸`, `f₈ = 2^{−g}Σθ_m¹⁶`, which gives
   `2^{−2g}((Σθ_m⁸)² − 2^gΣθ_m¹⁶) = 2^{−2g}((1 − 2^g)Σθ_m¹⁶ + 2Σ_{m<n}θ_m⁸θ_n⁸)`, matching eq. (2) `[hand]`, and checks
   it numerically.

**A curve-theoretic construction of Weil classes on `J(C)`, `C: y² = x·h(x²)`**: not found in anything read.
Algebraicity on these Jacobians follows from Markman (all abelian fourfolds) and, by the quoted remark, from
Schoen and Koike's route for `ℚ(i)`; van Geemen 2108.02087 obtains Weil-type families by deforming classes from
`J × J`. Stage 6 records this as the state of the sources.

### Worked example (genus 5)
`dim M₅ = 3·5 − 3 = 12` inside `dim A₅ = 15`; the trigonal divisor has dimension 11, and the hyperelliptic locus
dimension `2·5 − 1 = 9` `[memory]`. `F₅` vanishes on the 9- and 11-dimensional loci and on no other curves: the
formula that cut out all of `M₄` in genus 4 sees only one divisor of `M₅`.

**Motif line**: the sources confirm "up to 3" (`F_g ≡ 0`), "at 4" (`F₄` cuts out `M₄`, Igusa) and "after 4" (`F₅`
vanishes on `M₅` only along the trigonal divisor); and they correct the Hodge side of "after 4": exceptional classes
in dimension ≤ 5 are all Weil classes.

## Stage 1: the count (Lean, 25 Nov 2026)

`tau-track/TauTrack/Schottky/DimensionCount.lean`: builds, no `sorry`, axioms `propext, Classical.choice, Quot.sound`
(`siegelDim_table` uses none).

Search: Mathlib has `Sym2.card` (`card (Sym2 α) = (card α + 1).choose 2`, `Data/Sym/Card.lean`) and the `IsSymm` API
(`IsSymm.add`, `.smul`, `.apply`, `.ext`, `isSymm_zero`);
our `Siegel/Basic.lean` has `IsSiegel` (symmetric with positive definite imaginary part) and no
dimension statement.

### Definitions
- A **symmetric matrix** has `A i j = A j i`. Example (`g = 2`): `Z = (τ z; z τ′)` has three free entries; that is
  why S17 called `ℍ₂` "two fields `Z₁₁`, `Z₂₂` and their coupling `Z₁₂`".
- An **unordered pair** `{i, j}` (`Sym2`) is a pair with `{i, j} = {j, i}`; for `g` indices there are
  `g(g + 1)/2 = (g + 1 choose 2)` of them (the `g` pairs `{i, i}` and the `g(g − 1)/2` pairs with `i ≠ j`).
- **Moduli** (old: "the number of parameters"): the dimension of the space of objects up to isomorphism. Riemann
  counted `3g − 3` for curves of genus `g ≥ 2` `[memory, standard: Harris–Morrison Ch. 1]`.

### Results `[Lean]`
1. `symMatricesEquiv`: **a symmetric matrix is a function on unordered pairs**; `finrank_symMatrices`: the symmetric
   `n × n` matrices have dimension `(card n + 1).choose 2`; `finrank_symMatrices_fin`: `g(g + 1)/2` (`siegelDim`).
2. `siegel_mem_symMatrices`, `siegel_nonempty`: `ℍ_g` sits in that space and contains `i·1`. (That it is open there
   is not formalised.)
3. `two_mul_schottkyDefect`: **`2·(g(g + 1)/2 − (3g − 3)) = (g − 2)(g − 3)`** for `g ≥ 1`.
4. `schottkyDefect_eq_zero_iff`: among `g ≥ 2` the defect vanishes **exactly at `g = 2, 3`**; `schottkyDefect_pos`:
   positive from 4; `schottkyDefect_four = 1`, `schottkyDefect_five = 3`; `siegelDim_table`.

### Worked example
| `g` | `dim ℍ_g` | `3g − 3` | defect `(g − 2)(g − 3)/2` | meaning |
|---|---|---|---|---|
| 1 | 1 | 0 (really 1: `τ`) | (1, from the formula) | every `ℍ₁` point is an elliptic curve |
| 2 | 3 | 3 | 0 | Jacobians fill `ℍ₂` (up to products) |
| 3 | 6 | 6 | 0 | Jacobians fill `ℍ₃` |
| 4 | 10 | 9 | **1** | Jacobians form a hypersurface: one equation, the Schottky form |
| 5 | 15 | 12 | 3 | codimension 3; one formula is no longer enough |

**Motif line**: this stage *is* "up to 3, then at 4": the defect is the formula, zero at 2 and 3, one at 4. The four
curves sit in the `g = 2` row: `E_i × E_i` is a point of `ℍ₂` (`i·1₂`) on the boundary of the Jacobian locus (a
product, not a Jacobian of a smooth curve).

## Stage 2: the formula, evaluated (script, 25 Nov 2026)

`scripts/numerics/schottky_theta.py`: standard library (`cmath`, double precision), about 15 s, exits 0.

### Definitions
- **Theta constant with characteristic** `θ[a, b](Z)`, `a, b ∈ {0, 1}^g`: the theta series of the shifted lattice
  `ℤ^g + a/2`, twisted by the signs `exp(πi (n + a/2)·b)` (formula in stage 0(a)). Even (`a·b` even) ones are the
  values at `0` of even functions; odd ones vanish identically at `0`. Genus 1: `θ₃, θ₄, θ₂` are `θ[00], θ[01], θ[10]`.
- **The two rank-16 theta series in theta constants** `[memory; checked here in degrees 1 and 2]`:
  `f₄ = Θ_{E₈} = 2^{−g} Σ_{even} θ[ε]⁸`, `f₈ = Θ_{D₁₆⁺} = 2^{−g} Σ_{even} θ[ε]¹⁶`. **The Schottky form**
  `J⁽ᵍ⁾ = f₄² − f₈ = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` (`Θ_{E₈⊕E₈} = Θ_{E₈}²` by `siegelTheta_orthSum`), Igusa's form up to the
  factor `2^{−2g}` (stage 0(b), eq. (2)).
- **Computing them**: `exp(πi(n + a/2)·b) = i^{a·b}(−1)^{n·b}`, so one pass over `n ∈ [−R, R]^g` per `a`, sorted by
  `n mod 2`, gives `θ[a, b]` for all `b`. The tail beyond `R` is below `e^{−40}` relative (`πλ(R − ½)² > 40`, `λ` the
  smallest eigenvalue of `Im Z`).

### Results `[script]`
A. **Genus 1, exactly** (integer `q`-series): `½(θ₂⁸ + θ₃⁸ + θ₄⁸) = E₄ = 1 + 240Q + 2160Q² + 6720Q³` and
   `½(θ₂¹⁶ + θ₃¹⁶ + θ₄¹⁶) = E₄² = 1 + 480Q + 61920Q² + 1050240Q³` (`Q = e^{2πiτ}`): S42 5(c)'s numbers, and TauCeti's
   `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺} = E₄²` (stage 0(a)) seen in theta constants.
B. Even characteristics: **3, 10, 36, 136, 528** `= 2^{g−1}(2^g + 1)`.
C. **Degree 2 against the lattice**: at `Z = (0.1 + 1.5i, 0.15 + 0.3i; ·, −0.2 + 1.6i)` the theta-constant `f₄` agrees
   with the direct sum over pairs of `E₈` vectors of norm `≤ 4` (one representative `u` per norm, the Weyl group being
   transitive on each norm) to `3.7·10⁻⁹`, the size of the omitted norm-6 terms. So the normalisation `2^{−g}Σθ⁸` is
   right in genus 2.
D. **Up to 3**: `|J|/|f₄²| ≤ 2.8·10⁻¹⁴` at nine random points of genus 1, 2, 3: zero to double precision (Riemann's
   relations in genus 1, 2 and Igusa's genus-3 relation, stage 0(b)).
E. **At 4**: `|J|/|f₄²| = 1.0·10⁻², 1.7·10⁻², 2.8·10⁻¹` at three points with `Im Z = 0.9·1 + 0.15(ones − 1)`, unchanged to
   `10⁻⁶` when `R → R + 1`; and **`6.5·10⁻¹⁶`, `3.9·10⁻¹⁵`, `1.4·10⁻¹⁵` at `diag(Z₁, Z₃)`, `diag(Z₂, Z₂′)` and at `i·1₄`
   (`E_i⁴`)**. The gap between "zero" and "non-zero" is eleven orders of magnitude.
F. **After 4 (genus 5)**: `|J|/|f₄²| = 3.3·10⁻⁵` at a coupled point; `3.2·10⁻¹⁶` on `diag(Z₂, Z₃)`; and
   `J(diag(τ, Z₄)) = E₈(τ)·J(Z₄)` with `|J|/|f₄²| = 2.0·10⁻⁶`. A product vanishes when all its pieces have genus `≤ 3`;
   a genus-4 piece carries its own `J` along.

**Precision**: double precision; the residuals of D, E, F are `10⁻¹⁴–10⁻¹⁶` relative (rounding in sums of
136 or 528 terms of size up to `|θ|¹⁶`), the truncation below `e^{−40}`, and every "non-zero" is at least `2·10⁻⁶`, so
no claim sits within four orders of magnitude of the noise. Following the second opinion, the points keep
`Im Z` near `0.9` with off-diagonal coupling (in genus 5, `1.2`), where `J` is large enough.

### Worked example
At `i·1₄` (the four-curve point `E_i⁴`): `f₄(i·1₄) = f₄(i)⁴` and `f₈(i·1₄) = f₈(i)⁴` (products), and `f₄(i)² = f₈(i)` (genus
1), so `J = f₄(i)⁸ − f₈(i)⁴ = 0`: the script gets `1.4·10⁻¹⁵`. Moving `Im Z` off the diagonal by `0.15` and adding a real
part gives `|J|/|f₄²| ≈ 10⁻²`: the formula sees the coupling, and only the coupling.

## Stage 3: the product principle (Lean, 25 Nov 2026)

`tau-track/TauTrack/Schottky/ProductPrinciple.lean`: builds with no warnings, no `sorry`, axioms
`propext, Classical.choice, Quot.sound` for every theorem, including those that go through TauCeti's
`RankSixteen.lean`.

Search: ours `siegelTheta_fromBlocks`, `siegelTheta_orthSum`, `siegelTheta_m1`, `isSiegel_fromBlocks`,
`DegreeOne.toSiegel`, `DegreeOne.eq_m1`; TauCeti `thetaSeries_realModel_typeE₈RootLattice` (`Θ_{E₈} = E₄`) and
`thetaSeries_realModel_checkerboardPlusLattice_sixteen` (`Θ_{D₁₆⁺} = E₄²`); both lattices as TauCeti's real models.

### Definitions
- **Block-diagonal period matrix** `diag(Z₁, Z₂) = fromBlocks Z₁ 0 0 Z₂`: the period matrix of a product of two
  principally polarised abelian varieties (S43 stage 5: `diag(i, Ni)` is `E_i × E_{Ni}`).
- `ThetaAgree L M n`: the degree-`n` theta series of `L` and `M` agree on `ℍ_n`.
- `schottkyForm A B Z = Θ_A(Z)² − Θ_B(Z)`, equal to `Θ_{A⊕A}(Z) − Θ_B(Z)` (`schottkyForm_eq_orthSum`); for
  `A = E₈`, `B = D₁₆⁺` in degree 4 it is the Schottky form `J`. `SchottkyVanishes A B n`: it vanishes on `ℍ_n`.

### Results `[Lean]`
1. `siegelTheta_fromBlocks_congr`: **equal theta series in degrees `n` and `m` give equal degree-`(n + m)` series on
   `diag(Z₁, Z₂)`**: the direct-sum rule for the period matrix, used twice.
2. `schottkyForm_fromBlocks_of_eq_zero`: **pointwise**: `J(Z₁) = 0` and `J(Z₂) = 0` give `J(diag(Z₁, Z₂)) = 0`;
   `schottkyForm_fromBlocks`: the version for forms vanishing identically.
3. `schottkyVanishes_E8_D16_one`: **in degree 1, `Θ_{E₈}² = E₄² = Θ_{D₁₆⁺}`: the Schottky form is zero, with no
   hypothesis** (TauCeti's two theorems through `siegelTheta_m1`).
4. `schottkyForm_E8_D16_diag4`: **`J(diag(τ₁, τ₂, τ₃, τ₄)) = 0` for every product of four elliptic curves, with no
   hypothesis**; `diag4_I`, `schottkyForm_E8_D16_Ei4`: in particular **at `E_i⁴ = i·1₄`**.
5. `schottkyForm_E8_D16_one_three`, `schottkyForm_E8_D16_two_two`: with the degree-3 and degree-2 equalities as named
   hypotheses (`SchottkyVanishes … (Fin 3)`, `(Fin 2)`; Igusa's and Riemann's relations, stage 0(b)), `J` vanishes on
   `diag(Z₁, Z₃)` and `diag(Z₂, Z₂′)`, i.e. on every product in genus 4.

What is not in Lean: the degree-2 and degree-3 equalities themselves (stage 2 checks them numerically,
`|J| ≤ 2.8·10⁻¹⁴`); that `J` vanishes on Jacobians of smooth curves (Schottky, Igusa; stage 4 checks one numerically).
The index type of `diag4` is `(Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)`, a four-element type, not `Fin 4`; a reindexing lemma
would move the statement to `Fin 4` (not needed for the content).

### Worked example
At `E_i⁴`: `Θ⁽⁴⁾_{E₈}(i·1₄) = Θ_{E₈}(i)⁴ = E₄(i)⁴` and `Θ⁽⁴⁾_{D₁₆⁺}(i·1₄) = Θ_{D₁₆⁺}(i)⁴ = (E₄(i)²)⁴`, so
`J = E₄(i)⁸ − E₄(i)⁸ = 0`. Stage 2's script found `1.4·10⁻¹⁵` there; Lean says exactly `0`. Off the products the
argument has nothing to say, and stage 2 shows `J ≈ 10⁻²`.

## Stage 4: a genus-4 Jacobian, numerically (script, 25 Nov 2026)

`scripts/numerics/genus4_jacobian.py`: standard library, about 23 s, exits 0 (imports `schottky_theta.py`).

### Definitions
- **Hyperelliptic curve of genus 4**: `y² = (x − e₁)⋯(x − e₉)`; over each `x` two values `±y`, joined at the 10 branch
  points `e₁, …, e₉, ∞`. Holomorphic 1-forms: `ω_k = xᵏ dx/y`, `k = 0, …, 3` (four of them: genus 4).
- **Segment cycles** `γ_j`: go from `e_j` to `e_{j+1}` on one sheet and back on the other. Their periods are
  `2∫_{e_j}^{e_{j+1}} ω_k`. The substitution `x = mid + half·sin t` cancels the two `1/√` singularities exactly, leaving
  a smooth integrand (Gauss–Legendre, 160 nodes). Adjacent segments meet once, others not at all, so the
  intersection matrix is tridiagonal with entries `±1`.
- **Riemann's bilinear relations** `[memory, standard]`: (1) for a symplectic basis `Ω J_symp Ωᵀ = 0`, i.e. `Z` is
  symmetric; (2) `Im Z` is positive definite. In a general basis with intersection matrix `K`, (1) reads
  `P K⁻¹ Pᵀ = 0`.
- **Vanishing theta constants** `[memory: Thomae; Mumford, Tata Lectures II]`: on a hyperelliptic Jacobian of genus 4,
  exactly `136 − C(9, 4) = 10` even theta constants vanish; on other Jacobians at most one does.

### Results `[script]` (two curves, branch points `−3.1, −2.2, −1.4, −0.3, 0.5, 1.2, 2.6, 3.3, 4.7` and
`−2.7, −1.9, −0.8, 0.1, 0.9, 1.7, 2.4, 3.6, 5.2`)
A. **The intersection signs, decided by Riemann**: of the 128 sign patterns of the tridiagonal `K`, exactly the two
   uniform ones satisfy the first bilinear relation (residual `≤ 10⁻¹²`; the next best `0.36` and `0.21`). The predicted
   form is confirmed, not assumed.
B. Integer symplectic reduction of `K` gives `A_k·B_l = δ_{kl}`; **the guard `Ω J_symp Ωᵀ = 0` holds to `10⁻¹²` before `Z`
   is formed** (the second opinion's check); `Z = Zᵀ` to `10⁻¹²`; `Im Z > 0` for exactly one orientation. `Z` is purely
   imaginary (real branch points), with `λ_min(Im Z) ≈ 0.35` and off-diagonal coupling up to `0.65`.
C. **Exactly 10 of the 136 even theta constants vanish** (`< 10⁻¹²` of the largest); the eleventh is `0.07` and `0.08`.
   The computed `Z` is a hyperelliptic Jacobian.
D. **The Schottky form vanishes on it**: `|J|/|f₄²| = 4.7·10⁻¹⁶` and `5.0·10⁻¹⁶`.
E. **Off the locus it does not, and it switches on quadratically**: at `Z + dX`, `d = 10⁻²`, `|J|/|f₄²|` is `6·10⁻⁸` to
   `2·10⁻⁶` for a real, an imaginary and two random complex symmetric directions, and `J(2d)/J(d) = 3.7–4.2` in every
   one (a simple zero would give 2). **At these hyperelliptic Jacobians the gradient of `J` vanishes.**

**A failure, recorded**: the first version of the script asserted a linear switch-on (`J(2d)/J(d) ≈ 2`) and failed
with ratio `4.0`. Testing ten directions on both curves (real, imaginary, complex) found no linear one. The
assertion now tests order `≥ 2`. Reading `[memory, not checked]`: the Torelli map is an immersion exactly away from
the hyperelliptic locus (Oort–Steenbrink); at a hyperelliptic curve the multiplication `Sym²H⁰(K) → H⁰(K²)` has
rank `2g − 1 = 7` instead of `3g − 3 = 9` (Max Noether's theorem fails). So near a hyperelliptic Jacobian the
hypersurface `J = 0` would be singular, which forces `dJ = 0` there. A source for "the Schottky locus is singular
along the hyperelliptic locus" is an open item.

### Worked example (curve 1)
`Z ≈ i·(1.198 −0.356 −0.107 −0.061; · 1.242 −0.525 −0.110; · · 1.533 −0.650; · · · 1.167)` (symmetric). It is not
block-diagonal (the couplings are up to `0.65`), so `J = 0` here is not the product principle of stage 3: it is
Schottky–Igusa on an indecomposable Jacobian. Moving `Z` by `0.01` in a random direction gives
`|J|/|f₄²| ≈ 5·10⁻⁷`, and by `0.02` about four times that.

## Stage 5: Weil-type Jacobians (script, 25 Nov 2026)

`scripts/numerics/weil_jacobian.py`: standard library, about 7 s, exits 0 (imports `genus4_jacobian.py`,
`schottky_theta.py`, `weil_classes.py`). No Lean: TauCeti has the basis `xᵏ dx/y` of regular differentials of a
hyperelliptic function field, but the stage 0(a) search (25 Nov 2026, `FieldTheory/FunctionField/Hyperelliptic/`)
found no action of an automorphism on differentials; the signature count is kept as a
script (and is a one-line computation by hand).

### Definitions
- **The curve** `C: y² = x·h(x²)`, `h(t) = (t − a₁²)⋯(t − a₄²)`, here `a = (0.6, 1.3, 2.1, 3.2)`: branch points `0, ±a_j, ∞`,
  genus 4. **The automorphism** `σ(x, y) = (−x, iy)` (it maps the curve to itself since `(iy)² = −x·h(x²)`).
  `σ²(x, y) = (x, −y)` is the hyperelliptic involution, which acts by `−1` on `H₁`. On differentials
  `σ*(xᵏ dx/y) = (−x)ᵏ(−dx)/(iy) = (−1)ᵏ i·xᵏ dx/y`: eigenvalues `i, −i, i, −i` `[hand]`.
- **Weil type**: `M = σ_*` makes `H₁(C, ℤ) = ℤ⁸` a `ℤ[i]`-module; `H(x, y) = E(x, My) + iE(x, y)` (`E` the intersection
  form) is hermitian (conjugate-linear in `x`, linear in `y`). Signature `(p, q)`: `p = dim{M = i} ∩ H^{1,0}`.
- **The meeting** `[hand]`: the curves `y² = x·h(x²)` form a 3-dimensional family (4 coefficients of `h`, minus the
  scaling `x ↦ λx`). The Weil family has dimension 4 and the Jacobians are a hypersurface (9 in 10), so `4 + 9 − 10 = 3`
  is the expected dimension of their meeting. By the Torelli criterion (stage 0(b)) the Jacobians in a Weil family
  with `ℚ(i)` acting through automorphisms are of this kind.

### Results `[script]`
A. **`σ` on cycles, from the periods**: `σ_*γ_j = (−1)^{j+1}γ_{7−j}`. For each `j` the four ratios
   `(−1)ᵏi·P_k(γ_j)/P_k(γ_{7−j})` agree and equal `(−1)^{j+1}` to `10⁻¹²`; no cycle bookkeeping by hand.
B. In the symplectic basis `σ_*` is an **integral matrix `M` with `MᵀJ_symp M = J_symp`, `M² = −1`, and `MJ_Z = J_ZM`** to
   `1.1·10⁻¹⁵`: `J(C)` carries `ℚ(i)`.
C. **Signature `(2, 2)`**: the joint eigenspaces `{M = i, J_Z = i}` and `{M = i, J_Z = −i}` each have dimension 2.
D. **The hermitian form**: `Re H = E(x, My)` is integral symmetric of signature `(4, 4)`; `A₁, …, A₄` is a `ℤ[i]`-basis;
   **`det H = 1`**, a norm from `ℚ(i)`: the same discriminant class as S43 stage 6's `H = diag(1, 1, −1, −1)`. Over
   `ℚ(i)` a hermitian space is fixed by its dimension, signature and discriminant (Landherr `[memory]`), so **this
   Jacobian lies in the same Weil family as S43 stage 6** (up to the choice of lattice), Markman's trivial
   discriminant case (stage 0(b)).
E. The Jacobian is hyperelliptic (10 of 136 even theta constants vanish) and **`|J|/|f₄²| = 2.3·10⁻¹⁶`**.
F. **`J` along the Weil family of S43 stage 6**: `J = 1.4·10⁻¹⁵` at the CM point `i·1₄` (`E_i⁴`, a product). At the three
   Cayley points the period matrix `Z′ = C⁻¹D + iC⁻¹` of `gJ₀g⁻¹` is symmetric with `Im Z′ > 0` and `J_{Z′} = gJ₀g⁻¹`;
   after Siegel reduction (`λ_min(Im Z′)` from `0.20, 0.07, 0.10` to `0.93, 0.40, 0.64`; the ratio is unchanged, checked at
   the first point against the unreduced `Z′` to `10⁻⁶`), **`|J|/|f₄²| = 5.7·10⁻⁷, 7.3·10⁻³, 2.3·10⁻³`**: these Weil-type
   fourfolds are neither Jacobians nor products. Two even theta constants vanish at each Cayley point (observed,
   not analysed).

**The picture** `[hand]`: on the 4-dimensional Weil family over `ℚ(i)` with discriminant 1, the Schottky form is a
function that vanishes on the hyperelliptic Weil Jacobians `y² = x·h(x²)` (3 dimensions) and at the product `E_i⁴`, and
not at the Cayley points. The two phenomena of "at 4", the Schottky hypersurface and the Weil classes, meet in a
divisor of the Weil family made of Jacobians of curves with the automorphism `σ`.

### Worked example
For `k = 0`: `σ*(dx/y) = d(−x)/(iy) = −dx/(iy) = i·dx/y`. For `k = 1`: `σ*(x dx/y) = (−x)(−dx)/(iy) = x dx/(iy) = −i·x dx/y`.
So `H^{1,0} = ⟨dx/y, x² dx/y⟩ ⊕ ⟨x dx/y, x³ dx/y⟩` splits 2 + 2 under `σ`, exactly the signature `(2, 2)` that makes the Weil
classes Hodge (S43 stage 6: `J ∈ 𝔰𝔲(H)` iff `p = q`). In homology, `M` is the integer matrix of result B; its square is
`−1` because `σ²` is `y ↦ −y`.

## Stage 6: what the curve gives (script + statement, 25 Nov 2026)

`scripts/numerics/curve_classes.py`: standard library, exact (Gaussian rationals) except part D, about 1.4 s,
exits 0 (imports `shioda_inose.py`, `weil_classes.py`, `weil_jacobian.py`, which now exposes `curve_data()`).

### Definitions
- **Homology picture** (as in S43 stage 5): the lattice is `H₁(J(C)) = H₁(C) = ℤ⁸`, a curve or surface in `J(C)` has a
  class in `Λ²` or `Λ⁴` of it, and the **Pontryagin product** (adding points: the image of `X × Y` under `(x, y) ↦ x + y`)
  is the wedge product. For an endomorphism `φ`, `φ(X)` has class `Λᵏφ([X])`.
- **The curve's class and its symmetric powers** `[memory: Poincaré's formula]`: `[C] = θ∨ = Σ_k A_k ∧ B_k`, and the
  image `W_d` of the `d`-th symmetric power `C^{(d)}` is `θ∨^d/d!`.
- **Natural constructions**: those that use only `(J(C), θ, ℤ[i])`: images of `C` and of `W_d` under `φ = a + bσ`, sums of
  such (surfaces `φ(C) + ψ(C)`), and products. They commute with every automorphism of that structure, so their classes
  are fixed by the group `U(H)` (lattice example: `U(H)` contains the rotations of each `ℤ[i]`-line, and the
  Lie-algebra test is a linear condition).

### Results
A. `[script]` **Every curve-built class lies in `ℚθ∨ᵏ`**: for all `φ = a + bσ` with `|a|, |b| ≤ 2`,
   `φ_*[C] = N(φ)[C]` and `φ_*W₂ = N(φ)²W₂` (`N(φ) = a² + b²`); the surface `C + φ(C)` has class `N(φ)θ∨²`, and
   `φ(C) + ψ(C)` has class `N(φ)N(ψ)θ∨²` (exact). The reason `[hand]`: `φ` multiplies the intersection form by `N(φ)`
   (`φᵀEφ = N(φ)E`), so it multiplies the bivector `θ∨ = E⁻¹` by `N(φ)`.
B. `[script]` On the curve's own lattice and `ℤ[i]`-structure: **`U(H)`-invariants in `Λ⁴` are `ℚθ∨²` (dimension 1),
   `SU(H)`-invariants have dimension 3** (as in S43 stage 6, there for `E_i⁴` with `(i, i, −i, −i)`); all 17 curve-built
   classes of A are killed by all of `𝔲(H)`.
C. `[script]` **The Weil classes** `w = w₁ ∧ ⋯ ∧ w₄`, `w_k = A_k − iMA_k`: `Re w`, `Im w` are `SU(H)`-invariant and independent
   of `θ∨²`, and **the centre `M` rotates them**: `M·Re w = −4 Im w`, `M·Im w = 4 Re w`.
D. `[script]` **They are Hodge on this Jacobian**: the derivation of `J_Z` (the curve's own complex structure) kills
   `θ∨²`, `Re w`, `Im w` to `10⁻¹⁵` and moves the control class `A₁∧A₂∧A₃∧A₄` by `3.3`.

**Plainly** `[hand]`: every class the curve gives through its polarisation and its symmetry `σ` is fixed by the full
unitary group `U(H)`, and the `U(H)`-fixed classes in `Λ⁴` are the multiples of `θ∨²`. The Weil classes are fixed only by
`SU(H)`: the scalar circle of `U(H)` turns them. So **no natural construction from `(J(C), θ, ℤ[i])` reaches them**. A
construction must break `U(H)` down to `SU(H)`: it must use data that the scalar circle moves. Markman's `K`-secant
sheaves do this (stage 0(b), `[source, P]` for the theorem). For this family, Schoen's and Koike's Prym route covers
`ℚ(i)` by the quoted remark (`[source, S]`). **No curve-theoretic construction on `y² = x·h(x²)` was found in the
sources read** (stage 0(b)).

### Worked example
`φ = 1 + σ`, `N(φ) = 2`: the curve `(1 + σ)(C) = {p + σ(p)}` has class `2[C]` (exact), and the surface
`C + (1 + σ)(C)` has class `2θ∨²`, which is `4W₂`. And `w` itself: `M` multiplies each of `w₁, …, w₄` by `i`, so as a
group element it multiplies `w` by `i⁴ = 1` (`σ` fixes `w`), but the circle `e^{tM}` multiplies it by `e^{4it}`. That
circle is the part of `U(H)` that `SU(H)` removes.

## Stage 7: after four (statements + script, 25 Nov 2026)

`scripts/numerics/genus5_after_four.py`: standard library, about 2.5 min (genus-5 theta sums, `R = 8`), exits 0.

### Definitions
- **Brill–Noether divisor / trigonal locus** (stage 0(b)): the genus-5 curves with a map of degree 3 to the line,
  a divisor (dimension 11) in `M₅` (dimension 12), containing the hyperelliptic curves (dimension 9).
- **The Schottky problem in general**: describe the Jacobian locus in `A_g` (dimension `3g − 3` in `g(g + 1)/2`) by
  equations. **Schottky–Jung relations**: equations among theta constants that hold on Jacobians, obtained through
  Prym varieties of double covers `[memory]`.
- **Mumford's fourfolds** `[memory, corrected in stage 0(b)]`: simple abelian fourfolds with `End = ℤ` whose Hodge
  group is not the full `Sp₈` (it is a form of `SL₂³`, acting on `ℚ⁸ = 2 ⊗ 2 ⊗ 2`): extra symmetry not detected by
  endomorphisms.

### Results
1. **Genus 5, the formula runs out** `[source, P]` (Grushevsky–Salvati Manni, stage 0(b)): `J⁽⁵⁾ = Θ_{E₈}² − Θ_{D₁₆⁺}`
   does not vanish identically on the Jacobians (Thm 15); among curves its zero locus is the trigonal divisor
   (Cor. 17). The dimension count `[Lean, stage 1]`: the Jacobians have codimension `3` in `A₅` (`12` in `15`), so one
   equation could never be enough; `J⁽⁵⁾` cuts a hypersurface of `A₅` that meets `M₅` in a divisor.
2. **Numerically** `[script]`, on a hyperelliptic genus-5 curve (branch points `−4.2, −3.3, −2.5, −1.6, −0.8, 0.1, 0.9,
   1.8, 2.6, 3.5, 4.4`): Riemann's first relation holds to `2.5·10⁻¹⁵` and every single sign flip breaks it
   (`≥ 0.71`); **66 of the 528 even theta constants vanish** (`528 − C(11, 5) = 66`, hyperelliptic); and
   **`|J⁽⁵⁾|/|f₄²| = 1.6·10⁻¹⁵`**: the form vanishes on this hyperelliptic Jacobian, as GSM state for all genera.
3. **Products after four** `[script]`: `J⁽⁵⁾(diag(τ, Z₄)) = E₈(τ)·J⁽⁴⁾(Z₄)` is `1.5·10⁻¹⁵` when `Z₄` is stage 4's genus-4
   Jacobian and `1.0·10⁻²` when `Z₄` is a coupled non-Jacobian point. In genus 5 the product principle needs the
   genus-4 factor to be a Jacobian; the formula sees exactly the genus-4 Schottky condition on that factor.
4. **The general Schottky problem** `[memory]`: solved by Shiota (1986, through the KP equation, Novikov's conjecture)
   and Krichever (2010, the trisecant conjecture), with characterisations that are not a finite list of
   theta-constant equations like `J`. The Schottky–Jung locus contains the Jacobians as a component, with extra
   components from genus 5 on (Donagi) `[memory]`.
5. **The Hodge side after four**:
   - `[source, P]` Moonen–Zarhin (math/9901113, abstract): in every dimension `≤ 5`, the Hodge ring is generated by
     divisors and Weil classes on quotients.
   - `[source, P]` Markman 2025: the conjecture holds for all abelian fourfolds, through Weil classes on sixfolds.
   - `[source, P]` Markman's ICM survey (S43 stage 0(b)): dimension `≤ 5` is known to follow.
   - Corrected from S44-NOTES: Mumford's fourfolds add no exceptional classes in their own cohomology. Their lesson
     is that the Hodge group can be smaller than the endomorphisms predict `[memory]`.
   - **After five**, general abelian varieties are open, apart from the unrefereed CM claim (recorded, not used).

### The scorecard
| Phenomenon | Up to 3 | At 4 | The formula | After 4 |
|---|---|---|---|---|
| Weight-8 theta series of `E₈ ⊕ E₈`, `D₁₆⁺` | equal: `J⁽ᵍ⁾ = 0` (`[Lean]` degree 1 from TauCeti; `[script]` `g ≤ 3`, `≤ 2.8·10⁻¹⁴`) | differ: `J⁽⁴⁾ ≠ 0` (`10⁻²`) | `J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` | `J⁽ᵍ⁾` defined in every degree, non-zero |
| Jacobians in `ℍ_g` | fill it (defect `0` at `g = 2, 3`, `[Lean]`) | a hypersurface (defect 1, `[Lean]`) | `J = 0` (Igusa `[source, S]`; on a Jacobian `5·10⁻¹⁶`, vanishing to order 2 at hyperelliptic ones `[script]`) | codim 3 at `g = 5`; `J⁽⁵⁾ = 0` only on the trigonal divisor of `M₅` (GSM `[source, P]`), and on hyperelliptic Jacobians (`1.6·10⁻¹⁵` `[script]`) |
| Products | `J = 0` on all products of pieces of genus `≤ 3` (`[Lean]` for four elliptic curves, unconditionally) | `J(E_i⁴) = 0` (`[Lean]`) | `siegelTheta_fromBlocks` | in genus 5 a genus-4 factor carries its own `J⁽⁴⁾` (`[script]`) |
| Hodge classes | dimension `≤ 3`: all algebraic (Lefschetz) | Weil classes on abelian fourfolds (S43 stage 6) | the `ℚ(i)`-determinant `w` | dimension `≤ 5`: divisors + Weil classes (Moonen–Zarhin); all fourfolds algebraic (Markman); beyond 5 open |
| Where they meet | — | Weil-type Jacobians `y² = x·h(x²)`: `J = 0` (`2·10⁻¹⁶`), `det H = 1`, `w` Hodge but not curve-built (`[script]`) | `w` against `θ∨²` | — |

### Worked example
At genus 5 the hyperelliptic curve has `C(11, 5) = 462` non-vanishing even theta constants out of `528`, leaving the 66
zeros; the formula `J⁽⁵⁾` still vanishes there (`1.6·10⁻¹⁵`). But a general genus-5 curve is not trigonal, and there
`J⁽⁵⁾ ≠ 0` (GSM Thm 15): the same formula that cut out every genus-4 curve now misses most genus-5 curves.

## Notes for later stages (second opinion, relayed by the author, 25 Nov 2026)
- **Stage 2, cancellation.** `f₄²` and `f₈` both start `1 + …` and first differ at the quartic root
  configurations, so `J⁽⁴⁾(Z)` is a small difference of numbers near 1. With `Im Z` large it drowns in double
  precision. Keep `Im Z ≈ 0.7–1.0·1₄` with off-diagonal coupling, report `|J|` relative to `|f₄²|`, and if needed use
  extended precision (`decimal`).
- **Stages 4–5, the homology basis.** The branch points of `y² = x·h(x²)` (`0`, `∞`, `±α_j`) are symmetric, and
  hand-built `a`- and `b`-cycles are easy to get wrong by a sign. Assert Riemann's first bilinear relation
  `Ω J_symp Ωᵀ = 0` on the `4 × 8` period matrix before forming `Z = A⁻¹B`; a wrong sign breaks it at once.
- **S43's 320 conics**: the second opinion says the number agrees with the literature (Degtyarev, Bauer). Not read
  here; the S43 open item stays open until a source is.

## Reusable components
`Schottky/DimensionCount.lean` (stage 1): `symMatrices`, `mem_symMatrices`, `symMatricesEquiv`, `finrank_symMatrices`,
`siegelDim`, `finrank_symMatrices_fin`, `siegel_mem_symMatrices`, `siegel_nonempty`, `curveModuli`,
`schottkyDefect`, `two_mul_siegelDim`, `two_mul_schottkyDefect`, `schottkyDefect_eq_zero_iff`, `schottkyDefect_pos`,
`schottkyDefect_four`, `schottkyDefect_five`, `siegelDim_table`.
Script `schottky_theta.py` (stage 2): `even_chars`, `theta_consts(Z, R)` (all even theta constants, one pass per `a`),
`f4_f8`, `schottky`, `point` (a test point with prescribed `Im Z`), `R_for` (truncation), `blockdiag`, `e8_vectors`.
`Schottky/ProductPrinciple.lean` (stage 3): `ThetaAgree`, `siegelTheta_fromBlocks_congr`, `schottkyForm`,
`schottkyForm_eq_orthSum`, `schottkyForm_fromBlocks_of_eq_zero`, `SchottkyVanishes`, `schottkyForm_fromBlocks`,
`schottkyVanishes_E8_D16_one`, `diag4`, `isSiegel_m1`, `isSiegel_diag4`, `schottkyForm_E8_D16_diag4`, `diag4_I`,
`schottkyForm_E8_D16_Ei4`, `schottkyForm_E8_D16_one_three`, `schottkyForm_E8_D16_two_two`.
Script `genus4_jacobian.py` (stage 4): `gauss_legendre`, `seg_period` (singularity-free segment periods),
`tridiag`, `bilinear_residual`, `symplectic_basis` (integer symplectic reduction), `period_matrix` (signs decided by
Riemann's relations), `lam_min`, `check_curve`.
Script `weil_jacobian.py` (stage 5): `J_of_Z` (Siegel complex structure), `crank`, `int_signature`,
`sum_two_squares`, `lll_gram`, `reduce_siegel` (LLL, `Re` mod 1, `Z₁₁ ↦ −1/Z₁₁`), `ratio_and_vanishing`, `curve_data`.
Script `curve_classes.py` (stage 6): `push` (`Λᵏφ` on multivectors), the curve-built classes, the Hodge test by the
derivation of `J_Z`.

## Open problems
- (stage 4) A source for the observation that `J` vanishes to order `≥ 2` at hyperelliptic Jacobians (the Schottky
  locus singular along the hyperelliptic locus; Oort–Steenbrink on the Torelli map). And a non-hyperelliptic genus-4
  Jacobian (e.g. from a plane model), to see `J` switch on linearly there.

## Sources
See `docs/batches/S44-notes.md` §3; graded in stage 0(b).

## Addendum: S45
The systole of a torus as a Morse function on M₁ (the author's decision, 25 Nov 2026) continues this round in genus 1: see `docs/batches/S45-progress.md`.
