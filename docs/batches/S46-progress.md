# S46 progress: the boundary map, Siegel's Φ in every degree, and the package

Notes, primer and the source check made before the batch: `docs/batches/S46-phi-notes.md`. Begun
26 Nov 2026 at the author's direction, to proceed ambitiously.

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been run.
`[source, P]` the paper's own text or abstract was read; `[source, S]` a later source states it. `[memory]` not yet
checked. `[hand]` computed by hand here, to be asserted. Unrefereed claims are cited as "claimed".

**Fact (S43, the author's emphasis): four curves give everything.** On `E_i × E_i` the classes of `E×0`, `0×E`,
the diagonal `Δ` and the graph `Γ_i` span the integral Hodge classes (`span_fourCurves_eq_hodgeClasses_hodgeI`, `[Lean]`).
In S46: `[E×0] + [0×E] = θ` is the minimal class (two block curves); `Δ`, `Γ_i` are the cross terms `Hom(E, E)`.

**Fact (S44/S45, the author's emphasis): the split.** Theta sees the diagonal blocks (`Θ_{A⊕B} = Θ_AΘ_B`), Hodge
classes of a product live in the cross terms `Hom(A, B)`, the coupling `Z₁₂` joins them. In S46 the split and Φ
are the two boundary operations, Fourier dual to each other.

**Motif.** "Up to 3 / at 4": `J` is born in `ker Φ` in degree 4; the minimal class stops being automatically
effective at 4, and on a very general ppav of dimension `≥ 4` stops being algebraic (claimed, Engel–de Gaay
Fortman–Schreieder); the first non-cographic regular matroid has rank 4 (`[hand]`, stage 7(a)).

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (corpus `Siegel/`, Mathlib, TauCeti) | done 26 Nov 2026 | see git log |
| 0(b) | Sources: the check made before the batch (`S46-phi-notes.md`) plus the gaps the brief of S46 lists | done 26 Nov 2026 | see git log |
| 1(a) | Φ in every degree (Lean): the limit formula, boundedness, the transformation law (`Siegel/SiegelPhiN.lean`) | done 26 Nov 2026 | see git log |
| 1(b) | Holomorphy of `ΦF`; `ΦF` as a `SiegelModularForm` (`Siegel/SiegelPhiNForm.lean`) | done 26 Nov 2026 | see git log |
| 1(c) | Linear, multiplicative, `Φ(c) = c`; `a_{ΦF}(M) = a_F(diag(M, 0))`; cusp ⇒ `ΦF = 0`; `ΦF = 0` ⇒ cusp given `CornerCompletion` (`Siegel/SiegelPhiNHom.lean`) | done 26 Nov 2026 | see git log |
| 1(c′) | `CornerCompletion` in every degree; **`ker Φ = cusp forms` unconditionally** (`Siegel/CornerCompletion.lean`) | done 26 Nov 2026 | see git log |
| 1(d) | Agreement with the degree-two `siegelPhi` | deferred 26 Nov 2026: needs forms transported along `Fin 2 ≃ Fin 1 ⊕ Fin 1`, which the corpus lacks (see open problems); the worked example `ΦΘ⁽²⁾ = Θ⁽¹⁾` is stage 2's `phi_thetaModularForm` | |
| 2 | **`ΦΘ_L^{(n+1)} = Θ_L^{(n)}` in every degree**; the cone (`Siegel/SiegelPhiTheta.lean`) | done 26 Nov 2026 | see git log |
| 3 | The Schottky form as a cusp form: `J⁽ⁿ⁺¹⁾` cusp iff `J⁽ⁿ⁾ = 0`; `J⁽²⁾` cusp; `J⁽⁴⁾` cusp under the degree-3 hypothesis (`Schottky/CuspForm.lean`); genus of birth 4 (`schottky_birth.py`) | done 26 Nov 2026 | see git log |
| 4 | The Fourier dictionary of the split and the pinch (`Schottky/FourierDictionary.lean`); **`J` switches on at order `2r` in the coupling at a product of `r` blocks**, `κ(det C₁₂)²ε⁴` at 2 + 2 (`split_dictionary.py`) | done 26 Nov 2026 | see git log |
| 5 | The minimal class `θ^{g−1}/(g−1)! = ∑` axis curves on a product of elliptic curves; the four curves split as block + cross (`CyclesOnTori/MinimalClass.lean`); the ladder effective ⊂ algebraic ⊂ Hodge; `J = 0` iff effective in `A₄` | done 26 Nov 2026 | see git log |
| 6(a) | What a pinch does to the four curves: Φ keeps the blocks and erases the cross terms; a simultaneous pinch keeps one graph (`pinch_four_curves.py`) | done 26 Nov 2026 | see git log |
| 6(b) | From the cusp: the reflection lines are gradient lines of `E*` (`Schottky/ReflectionLines.lean`); the Morse–Smale picture of `det′Δ` and `E*(·, 2)` (`cusp_flow.py`); the product locus as a reflection locus, odd-weight forms vanish on `H₁ ∪ H₄` (`Schottky/ProductLocusReflection.lean`) | done 26 Nov 2026 | see git log |
| 7(a) | The obstruction at 4: `M(K₅)` regular of rank 4, not cographic; every regular matroid of rank `≤ 3` cographic (with Tutte); Φ does not see the matroid, `F(Z + itB) → a(0)` (`Schottky/MatroidBlindness.lean`); `E ∪ E` (`matroid_obstruction.py`) | done 26 Nov 2026 | see git log |
| 7(b) | Weil classes at the boundary: invariant of weight 4 under every `K`-stable pinch; at a `K`-line cusp they become a Tate class times S43's surface Weil classes (the four curves); at a `K`-plane cusp purely Tate (`weil_boundary.py`); open: the degenerating family, the polarisation, Brosnan's statement | done 26 Nov 2026 (investigation; three items open) | see git log |
| 8 | The categorical package: the inverse limit of Φ along `tower`, its universal property, the theta cone, `ker Φ = S_k` as an exact sequence, the genus of birth for any two lattices (`Siegel/SiegelPhiTower.lean`); mass `691/…`, Siegel–Weil weights `286/691`, `405/691` (`siegel_weil_mass.py`); the categorical entries proposed in a parallel line of work not written (to be decided by the author) | done 26 Nov 2026 | see git log |
| 9 | The package `docs/batches/S46-package.md`, dictionary §8 (eleven terms), outlines (every Lean stage), ROADMAP row S46 done | done 26 Nov 2026 | see git log |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| The pinch `diag(Z, i·max(t, 1))`; `⟨M, diag(Z, W)⟩ = ⟨M₁₁, Z⟩ + ⟨M₂₂, W⟩` | `pinch`, `fpair_fromBlocks`, `term_pinch` | `tau-track/TauTrack/Siegel/SiegelPhiN.lean` | `[Lean]` |
| A non-zero coefficient with zero corner sits on `diag(M₁₁, 0)`; corners of non-zero coefficients are `≥ 0` | `eq_padZero_of_coeff_ne_zero`, `corner_nonneg_of_coeff_ne_zero` | same | `[Lean]` |
| **The limit formula in every degree**: `F(diag(Z, it)) → ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` | `phiSum`, `tendsto_phiSum` | same | `[Lean]` |
| `ΦF` bounded on `Im Z ≥ c·1`; `ΦF(γZ) = det(CZ + D)^k ΦF(Z)` | `norm_phiSum_le`, `phiSum_smul` | same | `[Lean]` |
| `2|A_ij| ≤ A_ii + A_jj`, `∑|A_ij| ≤ |n| tr A` for positive semidefinite `A`; `⟨M, Y⟩ ≥ c·tr M` | `two_mul_abs_le_of_posSemidef`, `sum_abs_le_of_posSemidef`, `le_rpair_of_posSemidef` | `tau-track/TauTrack/Siegel/SiegelPhiNForm.lean` | `[Lean]` |
| **`ΦF` is holomorphic; Siegel's Φ in every degree**, `SiegelModularForm (n ⊕ Fin 1) k → SiegelModularForm n k`, with the limit formula | `isHolomorphic_phiSum`, `SiegelModularForm.phi`, `phi_apply`, `tendsto_phi` | same | `[Lean]` |
| `Φ` linear (`phiₗ`), multiplicative, `Φ(c) = c` | `phi_add`, `phi_smul`, `phi_zero`, `phiₗ`, `phi_mul`, `phi_const` | `tau-track/TauTrack/Siegel/SiegelPhiNHom.lean` | `[Lean]` |
| **`a_{ΦF}(M) = a_F(diag(M, 0))`** | `coeff_phi` | same | `[Lean]` |
| Cusp forms are killed by Φ; `ΦF = 0` kills every coefficient with zero corner; **`ker Φ = cusp forms` given `CornerCompletion`** | `phi_eq_zero_of_isCusp`, `coeff_eq_zero_of_phi_eq_zero`, `isCusp_of_phi_eq_zero`, `phi_eq_zero_iff_isCusp` | same | `[Lean]` (conditional on `CornerCompletion n`) |
| An integral `M` with `det M = 0` kills a column of some unimodular `V`; **`CornerCompletion` in every degree; `ker Φ = cusp forms` with no hypothesis** | `exists_unimodular_col_mem_ker`, `transpose_mul_mul_apply_self`, `cornerCompletion`, `phi_eq_zero_iff_isCusp'` | `tau-track/TauTrack/Siegel/CornerCompletion.lean` | `[Lean]` |
| `Θ_L(it) → 1`; **`ΦΘ_L^{(n+1)} = Θ_L^{(n)}` in every degree** | `thetaTerm_itPt`, `tendsto_siegelTheta_itPt`, `phi_thetaModularForm` | `tau-track/TauTrack/Siegel/SiegelPhiTheta.lean` | `[Lean]` |
| The Schottky form as a Siegel form `J⁽ⁿ⁾ = Θ_{E₈}² − Θ_{D₁₆⁺}`; `ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`; `J⁽¹⁾ = 0`; **`J⁽ⁿ⁺¹⁾` is a cusp form iff `J⁽ⁿ⁾ = 0`**; `J⁽²⁾` cusp; **`J⁽⁴⁾` cusp** given `J⁽³⁾ = 0` | `thetaD16`, `schottky`, `schottky_apply`, `phi_schottky`, `schottky_one`, `schottky_eq_zero_iff`, `isCusp_schottky_iff`, `isCusp_schottky_two`, `isCusp_schottky_four` | `tau-track/TauTrack/Schottky/CuspForm.lean` | `[Lean]` (degree 4 conditional on S44's named hypothesis) |
| Representation numbers agree for `E₈ ⊕ E₈` and `D₁₆⁺` at all root Gram matrices of degree `≤ 3`, differ in degree 4 (at D₄ by `5160960`) | `schottky_birth.py` | `scripts/numerics/` | `[script]` |
| The split in Fourier coefficients: at `diag(Z₁, Z₂)` the exponent is `⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩` (the coupling index is invisible); the pinch keeps `a(diag(M, 0))` | `fpair_fromBlocks_diag`, `hasSum_fromBlocks`, `cexp_fromBlocks_eq`, `coeff_phi_eq` | `tau-track/TauTrack/Schottky/FourierDictionary.lean` | `[Lean]` |
| `(∑ x_i)^m = m!·e_m(x)` for commuting `x_i` with `x_i² = 0`; `(∑ x_i)^g = g!∏ x_i`: the minimal class on a product of elliptic curves is `e_{g−1}(ω)`, the sum of the axis curves | `esymmF`, `esymmF_insert`, `add_pow_succ_of_sq_eq_zero`, `pow_sum_eq_factorial_mul_esymm`, `pow_sum_eq_factorial_mul_prod` | `tau-track/TauTrack/CyclesOnTori/MinimalClass.lean` | `[Lean]` (the identification `ω_i = pr_i^*[pt]` is `[hand]`) |
| On `E_i × E_i` (S43's coordinates): `θ = [E × 0] + [0 × E]`; `[Δ] = θ + δ_Δ`, `[Γ_i] = θ + δ_Γ` with independent cross parts; block parts and cross parts of the four curves | `thetaEiEi_eq`, `thetaEiEi_mem`, `classDiag_eq`, `classGraphI_eq'`, `blockPart_four_curves`, `crossPart_four_curves`, `cross_independent` | same | `[Lean]` |
| The chain rule at a fixed point; derivatives kill the `(−1)`-eigenvectors; **`E*(−τ̄) = E*(τ)`** and the two other reflections; **the normal derivative of `E*(·, s)` vanishes on `x = 0`, `x = −1/2`, `|τ| = 1`** | `comp_fderiv_eq_of_eventuallyEq`, `apply_eq_zero_of_comp_eq_of_neg`, `reflect`, `realEisenstein_reflect`, `realEisenstein_reflectHalf`, `realEisenstein_reflectArc`, `fderiv_realEisenstein_re_zero`, `fderiv_realEisenstein_re_neg_half`, `fderiv_realEisenstein_arc` | `tau-track/TauTrack/Schottky/ReflectionLines.lean` | `[Lean]` |
| `Z ↦ DZD` negates the coupling, fixes exactly the product locus; `F(DZD) = (−1)^{k|m|}F(Z)`; **odd weight ⇒ `F = 0` on the product locus, and in genus 2 on `Z₁₁ = Z₂₂`**; **even case: the coupling derivative vanishes on the product locus** | `flipD`, `flip_fromBlocks`, `flip_eq_self_iff`, `apply_flip`, `apply_eq_zero_of_odd`, `apply_eq_zero_of_odd_of_fixed`, `apply_eq_zero_of_odd_of_diag_eq`, `extend_flipL`, `fderiv_extend_flip`, `fderiv_extend_coupling` | `tau-track/TauTrack/Schottky/ProductLocusReflection.lean` | `[Lean]` |
| Flow lines of `det′Δ` and `E*(·, 2)`: all end at ρ or the cusp; separatrices `x = 0` and the arc; Hessians at i, ρ; Morse counts `2 = χ(S²)`, `5/6 = χ^{orb} + 1`; genus-2 coupling derivative and `diag(i, i)` | `cusp_flow.py` | `scripts/numerics/` | `[script]` |
| `⟨M, B⟩ > 0` for `M ≥ 0`, `M ≠ 0`, `B > 0`; **along every maximal degeneration `Z + itB`, `F → a(0)`** (Φ does not see the matroid) | `fpair_cx`, `isSiegel_add_I_smul_cx`, `degen`, `term_degen`, `rpair_one_pos`, `rpair_pos`, `tendsto_degen` | `tau-track/TauTrack/Schottky/MatroidBlindness.lean` | `[Lean]` |
| `M(K₅)` regular, rank 4, circuits = cycles, 125 bases, monodromy form `5·Gram(A₄^*)`; Euler bounds for `K₅`, `K₃,₃`; ranks 4, 5; `E ∪ E` dual graph and its survivors | `matroid_obstruction.py` | `scripts/numerics/` | `[script]` (exact) |
| Weil classes of S43's fourfold family under `K`-stable pinches: invariant, weight 4; `Gr₁ = H₁(E_i × E_i)` with `(i, −i)`; factorisation through S43's surface Weil classes; `K`-plane pinch purely Tate; a non-`K`-linear pinch moves them | `weil_boundary.py` | `scripts/numerics/` | `[script]` (exact) |
| **The inverse limit `lim_m M_k^{(m)}` of Φ** and its universal property; **the theta cone**; `0 → S → M →Φ M` exact; **the genus of birth for any two lattices** (difference cusp iff agreement one degree down; agreement on an initial segment) | `tower`, `towerLimit`, `towerLimit.proj`, `towerLimit.lift`, `towerLimit.proj_lift`, `towerLimit.lift_unique`, `thetaLimit`, `ker_phiₗ`, `phi_thetaDiff`, `isCusp_thetaDiff_iff`, `theta_eq_of_theta_eq_succ`, `thetaLimit_eq_of_le`, `isCusp_thetaLimit_sub_succ` | `tau-track/TauTrack/Siegel/SiegelPhiTower.lean` | `[Lean]` |
| Mass of the rank-16 genus `691/277667181515243520000`; Siegel–Weil weights `286/691`, `405/691`; Eisenstein coefficients with denominator 691 | `siegel_weil_mass.py` | `scripts/numerics/` | `[script]` (exact; mass formula and Siegel–Weil `[source, S]`) |
| Limiting mixed Hodge structures of `H₂(E_i × E_i)` under four pinches: which of the four curves (and θ) are invariant and of weight 2 | `pinch_four_curves.py` | `scripts/numerics/` | `[script]` (exact) |
| `E₈` pairs by norms and inner product: summing out the inner product gives the product (split), `v = 0` gives Φ; the order of `J` in the coupling: 4 (3 + 1), 4 (2 + 2, coefficient `κ(det C₁₂)²`), 6 (2 + 1 + 1), 8 (1 + 1 + 1 + 1, also at `E_i⁴`) | `split_dictionary.py` | `scripts/numerics/` | `[script]` |

## Open problems

- (`CornerCompletion`, open at stage 1(c), was proved in stage 1(c′) through the Smith normal form.)
- **Stage 7(b)** (Weil classes at the boundary): the existence of a Mumford degeneration of S43's family with the
  computed monodromy; the polarisation of the limit mixed Hodge structure; Brosnan's statement that Weil fourfold families
  meet the boundary (not re-read). Recorded, not pursued.
- **Transport of forms along an index equivalence** `n ≃ m` (`SiegelModularForm.reindex`): not in the corpus. It blocks the
  agreement of the general Φ with the degree-two `siegelPhi` (stage 1(d)) and the identification of `tower m` with
  `Fin m`. (The ℕ-indexed inverse limit, which it was also thought to block, is built in stage 8 along `tower`,
  `Siegel/SiegelPhiTower.lean`.) Estimated at about
  150 lines (holomorphy, the reindexed symplectic group, the automorphy factor); deferred, low priority.

## Stage 0(a): library scan (26 Nov 2026)

**Corpus, `tau-track/TauTrack/Siegel/`** (rows S2–S5, S10, S18; read 26 Nov 2026):
- `Form.lean`: `SiegelModularForm n k` for any finite index type `n` (fields `holo : IsHolomorphic`, `slash_eq`,
  `bdd : IsBoundedAtInfinity`; the docstring notes that Koecher's principle is not proved, so boundedness is an
  axiom of the definition); `IsHolomorphic F` = complex differentiability of the extension through
  `X ↦ (X + Xᵀ)/2` on the open set `domain n`.
- `Basic.lean`: `IsSiegel`, `SiegelUpperHalfSpace`.
- `FourierCoeff.lean`, `FourierExpansion.lean`, `FourierUnique.lean`: `SiegelModularForm.coeff` (`a(M)`),
  `hasSum_fourier` (`F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`, absolutely convergent), `posSemidef_of_coeff_ne_zero`,
  `coeff_eq_zero_of_odd`, `exists_bound_of_pos` (bounded on every `Im Z ≥ c·1`, `c > 0`); uniqueness of the
  expansion (the q-expansion principle in degree `n`).
- `BlockDiagonal.lean`, `BlockRestriction.lean`: `isSiegel_fromBlocks`, `blockEmbed` (`Sp(2n) ↪ Sp(2(n + m))`),
  `act_blockEmbed`, `j_blockEmbed`, `restrict_smul`, `isHolomorphic_restrictLeft`, and
  `SiegelModularForm.restrictLeft F Z₂ : SiegelModularForm n k` for `F` of degree `n ⊕ m`.
- `DegreeOne.lean`: degree one = Mathlib's level-one modular forms (`toSiegel`, `ofSiegel`, `exists_modularForm`).
- `GradedRing.lean`: `M_* = ⨁ M_k` as a graded commutative `ℂ`-algebra; `SiegelModularForm.mul`, `const`.
- `CuspForm.lean`: `SiegelModularForm.IsCusp` (`a(M) = 0` unless `M` is positive definite), `cuspSubmodule`,
  `coeffₗ`.
- `ThetaModular.lean`, `Theta.lean`, `ThetaCoupled.lean`: `thetaModularForm hL hU hk : SiegelModularForm n k` for an
  even unimodular `L` of rank `2k`, in every degree; `thetaE8 n`; `siegelTheta`, `siegelTheta_fromBlocks`,
  `siegelTheta_orthSum`, `siegelTheta_two` (the coupling `z` carries `⟪u, v⟫`).
- **Φ in degree two only:** `SiegelPhi.lean` (`siegelPhi F : ModularForm 𝒮ℒ k` via the constant Fourier–Jacobi
  coefficient), `SiegelPhiCusp.lean` (`isCusp_iff_siegelPhi_eq_zero`), `SiegelPhiHom.lean` (`tendsto_siegelPhi`,
  `siegelPhiₗ`, `ker_siegelPhiₗ`, `siegelPhi_mul`, `siegelPhi_const`, `siegelPhi_thetaModularForm_eq`),
  `HeckePhi.lean` (`siegelPhi_hecke`). They rest on the degree-two Fourier–Jacobi expansion (`FourierJacobi.lean`,
  `fjCoeff`), which does not exist in degree `n`.
- `Hodge.lean`: `siegelHodgeStructure Z` (the weight-one Hodge structure of `Z ∈ ℍ_n`, in TauCeti's sense).
- S44 `Schottky/ProductPrinciple.lean`: `schottkyForm A B Z = Θ_A(Z)² − Θ_B(Z)` as a function of a matrix (not yet a
  `SiegelModularForm`), `SchottkyVanishes`, `schottkyVanishes_E8_D16_one` (degree 1, TauCeti), the lattices `ΛE₈`,
  `ΛD₁₆` from TauCeti's `ThetaSeries/RankSixteen.lean`.
- S45 `Systole/Epstein.lean`: `fderiv_eq_zero_of_comp_eq` (holomorphic version; stage 6(b) needs a real-linear one).
- S43 `HodgeStructures/HodgeConjectureFor.lean`: `HodgeConjectureFor hs k Alg`, `IntegralHodgeConjectureFor` (the algebraic
  sublattice `Alg` is an input).

**Mathlib** (pin of tau-track): `Combinatorics/Matroid/` (basic theory: independence, circuits, closure, duals,
minors, rank, sums; graphic matroids only mentioned in docstrings; no graphic, cographic or regular matroids, no
representability over `ℤ`); `Data/Nat/Choose/Multinomial.lean` (`Finset.sum_pow`, the multinomial theorem);
`RingTheory/MvPolynomial/Symmetric/Defs.lean` (`Multiset.esymm`, `MvPolynomial.esymm`); `Analysis/Normed/Group/Tannery.lean`
(`tendsto_tsum_of_dominated_convergence`); `Analysis/Calculus/SmoothSeries.lean`. No Siegel modular forms, no Satake
compactification.

**TauCeti** (pin `522d48f`): no Siegel modular forms (its `SiegelFunction/` is about Siegel units, and
`Newforms/Satake.lean` about Satake parameters, both unrelated); `Geometry/Hodge/` (Hodge structures, polarisations,
period domain, Mumford–Tate group, `Mixed/`: mixed Hodge structures with Deligne splitting, kernels, quotients,
strictness); no weight filtration of a nilpotent operator, no limiting mixed Hodge structure, no nilpotent orbits,
no matroids, no exterior-power Hodge classes of abelian varieties.

**Consequences for the plan.** Stage 1 cannot copy the degree-two route (it uses the Fourier–Jacobi expansion);
it goes through the degree-`n` Fourier expansion and dominated convergence, as the brief of S46 says, with `restrictLeft`
for the transformation law. Stage 3 must build `J` as a `SiegelModularForm n 8` from `thetaModularForm` of
`ΛE₈ ⊕ ΛE₈` (or `(thetaE8 n)²`) and of `ΛD₁₆`. Stage 5's exterior-algebra identity can use `Finset.sum_pow` or a direct
induction. Stage 6(a), 7 are scripts (no mixed Hodge structures of degenerations in any library). Matroids in 7(a)
by script.

## Stage 0(b): sources

The check of 26 Nov 2026, made before the batch, is in `docs/batches/S46-phi-notes.md`, "Sources checked 26 Nov 2026" (nine items, with
grades and five corrections); it is part of this record. Gaps closed in stage 0:
(closed in a separate source check, 26 Nov 2026; `[source, P]` = the paper itself, `[source, S]` = a secondary account.)

1. **Engel–de Gaay Fortman–Schreieder**, arXiv:2507.15704 (v3, 27 Mar 2026), full text read `[source, P]`, not
   published as far as found (cite as "claimed"):
   - **Thm 1.1.** For a very general ppav `(X, Θ)` of dimension `g ≥ 4` and `Z ∈ CH^c(X)`, `2 ≤ c ≤ g − 1`:
     `[Z] = m·[Θ]^c/c!` with `m` even. (`[Θ]^c/c!` is the primitive generator of the integral Hodge classes, the
     Mumford–Tate group being maximal.) For a curve, `C·Θ` is divisible by `2g`.
   - **Cor 1.2.** For `g ∈ {4, 5}` the image of the cycle class map in codimension `2 ≤ c ≤ g − 1` is exactly
     `2ℤ[Θ]^c/c!`. So in dimension 4 the minimal algebraic multiple of the minimal class is 2 at a very general point
     (this confirms the `[hand]` reading in the brief of S46).
   - **Thm 1.6 and the matroid.** For a regular matroid of rank `g` that is not cographic, `m` is even. **`g = 4` uses
     the graphic matroid `M(K₅)`** (10 elements, rank 4, not cographic since `K₅` is not planar; §1.3, §8.3); `R₁₀` is
     used only for the cubic threefold; `g ≥ 5` follows by specialising to `Y × E`. They cite Tutte (cographic iff no
     `M(K₅)` or `M(K₃,₃)` minor) and give ranks 4 and 5. They do **not** state that regular matroids of rank `≤ 3` are
     cographic: that is our inference (stage 7(a)), to be marked as ours.
   - **Jacobians are cographic** (§1.3): "Cographic matroids are precisely those that appear as the vanishing cycles
     of a degeneration of curves"; `gr₀^W H₁(C_t, ℤ) ≅ H₁(Γ(C₀), ℤ)`, `Γ` the dual graph, with monodromy form `∑_e x_e²`.
2. **`ΦE_k^{(g)} = E_k^{(g−1)}`** `[source, S]`: Amersi–Beyerl–Brown–Proffer–Rolen, arXiv:1009.0308, §2, property (2)
   (Klingen's Eisenstein series, `r = 0`, `f = 1`), citing Klingen, *Introductory Lectures on Siegel Modular Forms*
   (CUP 1990); Pitale's notes, Thm 2.3 (Klingen §5; Maass LNM 216, pp. 199–200); van der Geer Thm 5.4 `[source, P]`.
3. **Poincaré's formula** `[source, S]`: `[W_d] = θ^{g−d}/(g−d)!`, in particular the Abel–Jacobi curve has class
   `θ^{g−1}/(g−1)!` (Gross–Shokrieh, arXiv:1910.07165, §1, citing Arbarello–Cornalba–Griffiths–Harris I, Ch. I §5,
   and Birkenhake–Lange, 2nd ed., 11.2.1).
4. **Discriminants; S43's open item resolved.** The convention is the plain one, `disc = det H ∈ ℚ^×/Nm K^×`
   (Markman 2025 §1.1 and JEMS 2023 Def. 12.10; van Geemen, SIGMA 18 (2022) §7.1; Brosnan §4; all `[source, P]`).
   Signature `(n, n)` forces the sign `(−1)^n`; `disc = (−1)^n` iff the hermitian space is split (Brosnan, Lemma 9).
   **S43's family (`K = ℚ(i)`, signature `(2, 2)`, `det H = 1`) has discriminant 1, the split case: the case of
   Schoen and van Geemen 1996** (Gordon, alg-geom/9709030, Thm 4.12; Markman JEMS §1.3; Floccari–Fu, arXiv:2504.13607
   §1). Markman 2025 §1.1 lists Schoen's `ℚ(i)` case with "discriminant −1"; for S43's family the value computed
   here under the definition of the same section (`det H`) is 1, the value in Markman's JEMS paper (§1.3). Two
   conventions are in use, `det H` and `(−1)ⁿ·det H` (`docs/batches/S47-sources.md` §2). Koike (CMB 47, 2004) normalises the split form to `δ = 1`. Schoen 1988
   itself (Thm 3.2) treats `K = ℚ(μ₃)` and sets no discriminant convention.
5. **Unitary boundary components** `[source, S]`: Horinaga–Maeda, arXiv:2609.18146, §6.1 (citing Kasparian–Sankaran
   2021 and Ash–Mumford–Rapoport–Tai): rational boundary components are indexed by totally isotropic `K`-subspaces of
   dimension `s`, with boundary component of type `U(p − s, q − s)`. The image in `A_g` is derived here, not from a
   source (`[hand]`): `K`-isotropy is `E`-isotropy, so `K`-dimension `r` is `ℚ`-dimension `2r` and the stratum lands in
   `A_{g−2r}`; for S43's split family (`V ≅ H²`) the strata are `U(1, 1)` in `A₂` and points in `A₀`, and `A₃`, `A₁` are
   never met; for discriminant `≠ 1` only `r = 1` occurs.

## Stage 1(a): the limit formula for Φ in every degree (26 Nov 2026)

**Definitions.** A *Siegel modular form* `F` of degree `g` and weight `k` (S2, `Siegel/Form.lean`) has a *Fourier
expansion* `F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`, `⟨M, Z⟩ = ∑_{i,j} M_ij Z_ij`, summed over integral `g × g` matrices `M`, with
`a(M) = 0` unless `M` is symmetric, even on the diagonal and positive semidefinite (`Siegel/FourierExpansion.lean`). Write
degree `g = n + 1` with index type `n ⊕ Fin 1`, so that the last row and column are the new elliptic factor, and call
`M_{∗∗}` the *corner* entry. The **pinch** is the point `diag(Z, it)` (`Z ∈ ℍ_n`, `t → ∞`): the abelian variety
`A_Z × E_{it}` with the elliptic curve going to the nodal cubic. **Siegel's operator** is
`(ΦF)(Z) = lim_{t→∞} F(diag(Z, it))` (old: "the restriction of `F` to the boundary").

**Result** `[Lean]`, `Siegel/SiegelPhiN.lean`:
- `tendsto_phiSum`: `F(diag(Z, it)) → ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` as `t → ∞`, for every degree.
- `eq_padZero_of_coeff_ne_zero`: if `a(M) ≠ 0` and `M_{∗∗} = 0`, then `M = diag(M₁₁, 0)`. Proof: `M` is positive
  semidefinite, `eᵀMe = M_{∗∗} = 0` for the last basis vector `e`, so `Me = 0` (Mathlib's
  `PosSemidef.dotProduct_mulVec_zero_iff`): the last column is 0, and by symmetry the last row.
- `norm_phiSum_le`, `phiSum_smul`: `ΦF` is bounded on `Im Z ≥ c·1` and satisfies the transformation law of weight `k`
  (pass to the limit in `restrict_smul`, which is the split's transformation law).

**Proof in one line.** At the pinch the term of index `M` is `a(M) e^{πi⟨M₁₁, Z⟩} e^{−π M_{∗∗} t}`; terms with
`M_{∗∗} ≥ 2` tend to 0, terms with `M_{∗∗} = 0` do not move and sit on `diag(M₁₁, 0)`, and for `t ≥ 1` each term is at most
its value at `t = 1`, which is summable (dominated convergence for series).

**Worked example.** `F = Θ_{E₈}⁽²⁾`, the theta series of the `E₈` lattice in degree 2. Its coefficient `a(M)` counts
pairs of lattice vectors `(u, v)` with Gram matrix `M`. The corner is `‖v‖²`. Terms with `v ≠ 0` have `‖v‖² ≥ 2` and are
damped by `e^{−2πt}`: at `t = 2` by `e^{−4π} = 3.5·10⁻⁶`. The surviving terms have `v = 0`, Gram matrix `diag(‖u‖², 0)`,
and give `∑_u e^{πi‖u‖²τ} = Θ_{E₈}(τ) = E₄(τ) = 1 + 240q + ⋯` (240 roots of norm 2). This is `ΦΘ⁽²⁾ = Θ⁽¹⁾`, which
stage 2 proves in every degree.

*Physical reading (an analogy).* Pinching a handle of a genus-`g` worldsheet to a node: the string amplitude
factorises onto genus `g − 1`, and only the states that do not wind the pinched cycle survive.

**Motif.** Boundary row: this is the pinch (the non-separating degeneration) in every degree. Four curves: on
`E_i × E_i = diag(i, i)`, the pinch of the second factor is `diag(i, it)`, `t → ∞`.

**Search recorded.** The degree-two route (Fourier–Jacobi, `FourierJacobi.lean`) does not exist in degree `n`; the
proof uses `hasSum_fourier`, `summable_norm_fourier`, `exists_bound_of_pos`, `restrict_smul` and Mathlib's
`tendsto_tsum_of_dominated_convergence`.

## Stage 1(b): `ΦF` is holomorphic, and Siegel's Φ in every degree (26 Nov 2026)

**Definitions.** A function on `ℍ_n` is *holomorphic* (`IsHolomorphic`, `Siegel/Form.lean`) when its extension
`X ↦ F((X + Xᵀ)/2)` is complex differentiable on the open set of square matrices whose symmetric part lies in `ℍ_n`. A
matrix `A` is *positive semidefinite* when `vᵀAv ≥ 0` for every `v`.

**Result** `[Lean]`, `Siegel/SiegelPhiNForm.lean`: **`SiegelModularForm.phi : SiegelModularForm (n ⊕ Fin 1) k →
SiegelModularForm n k`**, Siegel's operator in every degree, with `phi_apply` (the Fourier series) and `tendsto_phi`
(the limit formula). Holomorphy is the new point (`isHolomorphic_phiSum`): the series is differentiated term by term
(Mathlib's `hasFDerivAt_tsum_of_isPreconnected`), with three facts about a positive semidefinite index `M`:
- `2|M_ij| ≤ M_ii + M_jj` (`two_mul_abs_le_of_posSemidef`: the `2 × 2` principal minor at `v = (1, ±1)`), so
  `∑|M_ij| ≤ |n|·tr M`;
- `⟨M, Im X⟩ ≥ c·tr M` when `Im X − c·1` is positive semidefinite (`le_rpair_of_posSemidef`);
- `t e^{−πct} ≤ (πc/2)⁻¹ e^{−πct/2}` (`mul_exp_neg_le`, from the theta file).
So the derivative of the term of index `M` is at most a constant times `|a(diag(M, 0))| e^{−π(c/2) tr M}`, which is the
size of the Fourier term of `F` at the point `i(c/2)·1`, summable (`summable_norm_fourier`).

**Worked example.** For `M = (2 1; 1 2)` (the Gram matrix of two roots of `A₂` at angle `60°`), `2|M₁₂| = 2 ≤ 4 =
M₁₁ + M₂₂`, and `∑|M_ij| = 6 ≤ 2·tr M = 8`. At `Im X = 1` (`c = 1`) the term's derivative carries `π·6·e^{−4π} ≈ 6.6·10⁻⁵`.

**Motif.** Boundary row: Φ is now a map of Siegel modular forms in every degree, the precondition for `ΦJ⁽⁴⁾ = J⁽³⁾`
(stage 3). Four curves: `Φ(F)` at `E_i = i` is `lim F(diag(i, it))`, the pinch of the second factor of `E_i × E_i`.

## Stage 1(c): Φ is a ring homomorphism; its coefficients; its kernel (26 Nov 2026)

**Definitions.** A *cusp form* (`IsCusp`, `Siegel/CuspForm.lean`) is a form whose Fourier coefficients `a(M)` vanish
unless `M` is positive definite. A *ring homomorphism of graded rings* sends sums to sums, products to products, `1`
to `1`, and weight `k` to weight `k`.

**Result** `[Lean]`, `Siegel/SiegelPhiNHom.lean`:
- `phi_add`, `phi_smul`, `phi_mul`, `phi_const`, `phiₗ`: **Φ is linear and multiplicative, `Φ(c) = c`**. Each proof is
  one line about limits (`tendsto_phi`): limits of sums and products are sums and products of limits.
- `coeff_phi`: **`a_{ΦF}(M) = a_F(diag(M, 0))`**, by uniqueness of the Fourier expansion (`coeff_eq_of_hasSum`), the
  summability coming from `F`'s expansion at the pinch `diag(Z, i)`.
- `phi_eq_zero_of_isCusp`: cusp forms are killed: `diag(M, 0)` is never positive definite (`eᵀ diag(M, 0) e = 0` for the
  last basis vector).
- `isCusp_of_phi_eq_zero`, `phi_eq_zero_iff_isCusp`: **`ker Φ = cusp forms`**, under `CornerCompletion n`: every
  positive semidefinite, non-definite `M` is carried by some `V ∈ GL(n + 1, ℤ)` to `VᵀMV` with zero corner. Then
  `a(VᵀMV) = 0` (zero corner, `ΦF = 0`) and `a(VᵀMV) = det(V)^k a(M)` (`coeff_conj`), so `a(M) = 0`.
  `CornerCompletion` is the statement that a primitive integral vector in the kernel of `M` is the last column of a
  unimodular matrix; it is proved in degree two by Bézout (`SiegelPhiCusp.lean`) and is stage 1(c′) in general.

**Worked example.** `M = (2 2; 2 2)` (two equal roots `u = v` of `A₁`): positive semidefinite, singular, with kernel
vector `(1, −1)`. `V = (1 1; 0 −1)` has last column `(1, −1)`, `det V = −1`, and `VᵀMV = (2 0; 0 0)`: zero corner. So for a
form with `ΦF = 0`, `a(2 2; 2 2) = ±a(2 0; 0 0) = 0`.

**Motif.** Boundary row: the exact sequence `0 → S_k → M_k →Φ M_k` of stage 8 is now Lean in every degree, conditional on
`CornerCompletion`. Four curves: the coefficients `a(diag(M, 0))` that Φ keeps are those of pairs `(u, 0)`; the cross
inner products, which carry `Hom`, are exactly what a zero last row forbids.

## Stage 1(c′): the corner completion property, and `ker Φ = cusp forms` in every degree (26 Nov 2026)

**Definitions.** A matrix `V` with integer entries is *unimodular* when it has an integral inverse (`det V = ±1`). The
*Smith normal form* (old: "elementary divisors") of a submodule `N ⊆ ℤ^m` is a basis `b₁, …, b_m` of `ℤ^m` and non-zero
integers `a₁, …, a_r` such that `a₁b_{f(1)}, …, a_r b_{f(r)}` is a basis of `N`.

**Result** `[Lean]`, `Siegel/CornerCompletion.lean`: `exists_unimodular_col_mem_ker`: an integral matrix `M` with
`det M = 0` kills some column of some unimodular matrix, in any prescribed position. Hence `cornerCompletion` (every
singular positive semidefinite `M` is `GL(n + 1, ℤ)`-equivalent to one with zero corner) and
**`phi_eq_zero_iff_isCusp'`: `ΦF = 0` iff `F` is a cusp form, in every degree, with no hypothesis.**

**Proof.** The kernel `N` of `M` in `ℤ^m` is non-zero (`det M = 0`, Mathlib's `exists_mulVec_eq_zero_iff`). Its Smith
normal form (`Submodule.smithNormalForm`) gives a basis vector `u = b_{f(1)}` of `ℤ^m` with `a₁u ∈ N`, `a₁ ≠ 0`; no torsion
gives `Mu = 0`. The change-of-basis matrix to `b`, reindexed so that `u` is the last column, is unimodular
(`Basis.toMatrix_mul_toMatrix_flip`), and the corner of `VᵀMV` is `uᵀMu = 0`. A positive semidefinite, non-definite `M`
has `det M = 0` (`PosSemidef.posDef_iff_det_ne_zero`). This replaces the degree-two Bézout argument and needs no gcd.

**Worked example.** `M = (2 2 0; 2 2 0; 0 0 2)` (two equal roots and an orthogonal one): `det M = 0`, kernel spanned by
`u = (1, −1, 0)`, which is primitive and a basis vector of `(1, −1, 0), (0, 1, 0), (0, 0, 1)`. Putting `u` last,
`V = (0 0 1; 1 0 −1; 0 1 0)` has `det V = 1` and `VᵀMV = (2 0 0; 0 2 0; 0 0 0)`.

**Motif.** Boundary row: with stage 1 complete, the exact sequence `0 → S_k^{(n+1)} → M_k^{(n+1)} →Φ M_k^{(n)}` is Lean in
every degree. Four curves: the vector `u` killed by `M` is a direction in which the Gram matrix of the lattice vectors
degenerates; Φ is the pinch along it.

## Stage 2: Φ on theta series in every degree, and the cone (26 Nov 2026)

**Definitions.** The *theta series* of a lattice `L` in degree `g` is `Θ_L^{(g)}(Z) = ∑_{x ∈ L^g} e^{πi tr(G(x)Z)}`, `G(x)`
the Gram matrix of the `g`-tuple `x` (`Siegel/Theta.lean`); for `L` even unimodular of rank `2k` it is a Siegel modular
form of weight `k` (`thetaModularForm`). A *cone* over a tower of maps `⋯ → A₂ → A₁ → A₀` is a family of maps
`X → A_g` compatible with the tower.

**Result** `[Lean]`, `Siegel/SiegelPhiTheta.lean`:
- `tendsto_siegelTheta_itPt`: **`Θ_L(it) → 1`** as `t → ∞`: the term of `v` is `e^{−πt‖v‖²}` (`thetaTerm_itPt`), which
  tends to `1` for `v = 0` and to `0` otherwise (`L` is positive definite), dominated by its value at `t = 1`.
- `phi_thetaModularForm`: **`ΦΘ_L^{(n+1)} = Θ_L^{(n)}` in every degree** `n`: by the split,
  `Θ_L(diag(Z, it)) = Θ_L(Z)·Θ_L(it)` (`siegelTheta_fromBlocks`), and the limit above.
- **The cone** (statement from the Lean pieces): for every index type `n`, `Φ ∘ Θ^{(n ⊕ 1)} = Θ^{(n)}` on even unimodular
  lattices, each `Θ^{(n)}` turns orthogonal sums into products (`siegelTheta_orthSum`), and Φ is a homomorphism of
  graded rings (`phi_mul`, `phi_const`). So the theta maps form a cone over the tower
  `⋯ → M_*^{(n ⊕ 1 ⊕ 1)} →Φ M_*^{(n ⊕ 1)} →Φ M_*^{(n)}`. The ℕ-indexed inverse limit needs `reindex` (open problems).

**Worked example.** `L = E₈`, degree 2 → 1: `Θ_{E₈}⁽²⁾(diag(τ, it)) = E₄(τ)·Θ_{E₈}(it)`, and
`Θ_{E₈}(it) = 1 + 240e^{−2πt} + 2160e^{−4πt} + ⋯`, which is `1 + 8.4·10⁻⁴` at `t = 2` (and `1 + 1.9·10⁻²` at `t = 1.5`). So `ΦΘ_{E₈}⁽²⁾ = E₄`.

*Physical reading (an analogy).* In the lattice part of a string amplitude, pinching a handle leaves the lattice
partition function of the lower genus times the zero-winding sector of the pinched circle, which is `1`.

**Motif.** Boundary row: the split and the pinch combine in one line (`Θ(diag(Z, it)) = Θ(Z)Θ(it)`, then `Θ(it) → 1`).
"Up to 3 / at 4": with the cone, `J⁽ⁿ⁺¹⁾ = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` maps to `J⁽ⁿ⁾` under Φ (stage 3). Four curves: on `E_i × E_i`,
`Θ⁽²⁾(diag(i, it)) = Θ(i)Θ(it) → Θ(i)`: the pinched factor contributes only its zero-winding sector.

## Stage 3: the Schottky form as a cusp form, and its genus of birth (26 Nov 2026)

**Definitions.** The *Schottky form* (old: "Schottky's invariant") is `J⁽ⁿ⁾ = Θ_{E₈⊕E₈}^{(n)} − Θ_{D₁₆⁺}^{(n)}`, the
difference of the theta series of the two even unimodular lattices of rank 16; it has weight 8 in every degree `n`.
The *genus of birth* of a pair of lattices `(A, B)` is the least degree `g` with `Θ_A^{(g)} ≠ Θ_B^{(g)}`. The Fourier
coefficient of `Θ_L^{(g)}` at a Gram matrix `G` is the *representation number* `r_L(G)`, the number of `g`-tuples of
lattice vectors with Gram matrix `G`.

**Result** `[Lean]`, `Schottky/CuspForm.lean`:
- `schottky n : SiegelModularForm n 8`, with S44's `schottkyForm` as its values (`schottky_apply`).
- `phi_schottky`: **`ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`** (stage 2).
- `schottky_one`: **`J⁽¹⁾ = 0`** (TauCeti: both theta series are `E₄²`).
- `isCusp_schottky_iff`: **`J⁽ⁿ⁺¹⁾` is a cusp form if and only if `J⁽ⁿ⁾ = 0`** (stage 1(c′)).
- `isCusp_schottky_two`: `J⁽²⁾` is a cusp form, unconditionally. `isCusp_schottky_four`: **`J⁽⁴⁾` is a cusp form**,
  given S44's named degree-3 hypothesis `SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 3)` (Igusa, Kneser 1967, `[source, S]`).

**Result** `[script]`, `scripts/numerics/schottky_birth.py` (2 seconds, exact counts): the representation numbers of
`E₈ ⊕ E₈` and `D₁₆⁺` agree at every Gram matrix of a root lattice of rank `≤ 3` (`A₁`: 480; `A₂`: 26880; `A₁²`: 175680; `A₃`:
725760; `A₂ + A₁`: 8386560; `A₁³`: 47174400), and differ in degree 4:

| `G` | `r_{E₈⊕E₈}(G)` | `r_{D₁₆⁺}(G)` | difference | ÷ 5160960 |
|---|---|---|---|---|
| D₄ | 7257600 | 2096640 | 5160960 | 1 |
| A₄ | 11612160 | 16773120 | −5160960 | −1 |
| A₃ + A₁ | 203212800 | 192890880 | 10321920 | 2 |
| A₂ + A₂ | 399974400 | 369008640 | 30965760 | 6 |
| A₂ + A₁² | 1799884800 | 1861816320 | −61931520 | −12 |
| A₁⁴ | 9064742400 | 8858304000 | 206438400 | 40 |

So `J⁽⁴⁾ ≠ 0` (its coefficient at D₄ is `5160960`): the pair is **born in degree 4**, as a cusp form. The differences are
the Fourier coefficients of `J⁽⁴⁾` at these six matrices, and they are integer multiples of the D₄ one (`1, −1, 2, 6, −12,
40`): an observation `[script]`, not a consequence of `dim S₈(Γ₄) = 1` (which concerns multiples of `J`, not ratios of its
coefficients); a formula for the coefficients of the Ikeda lift in terms of those of `Δ` would explain it `[memory]`, not
checked. (Computed with the first
root fixed: the Weyl groups act transitively on the 480 roots. A first version without that symmetry did not finish in
ten minutes; it was stopped and rewritten.)

**Worked example.** D₄ needs a root `v₂` with three neighbours `v₁, v₃, v₄` (inner product `−1`) that are mutually
orthogonal. In `E₈` there are `3628800 = 10!` such ordered quadruples, so `7257600` in `E₈ ⊕ E₈`; in `D₁₆` there are `2096640`.

**Motif.** "Up to 3 / at 4", now as a theorem shape: `J` vanishes up to degree 3 (degree 1 in Lean, 2 and 3 by the
counts above and the sources), and the Lean equivalence `J⁽ⁿ⁺¹⁾ cusp ⟺ J⁽ⁿ⁾ = 0` turns that into "born in `ker Φ` in
degree 4". Four curves: `J` vanishes at `E_i⁴` (S44 `Schottky/ProductPrinciple.lean`), a product point where the minimal class
is the sum of the four axis curves (stage 5).

## Stage 4: the Fourier dictionary of the two boundary operations, and how `J` switches on in the coupling (26 Nov 2026)

**Definitions.** Write an index matrix in blocks, `M = (M₁₁ M₁₂; M₂₁ M₂₂)`. The *coupling* of `Z = (Z₁ Z₁₂; Z₂₁ Z₂)` is the
off-diagonal block `Z₁₂`; the *product locus* is `Z₁₂ = 0`. For a theta series, `M` is the Gram matrix of a tuple of lattice
vectors split into two blocks `u`, `v`, so `M₁₂` is the matrix of cross inner products `⟨uᵢ, vⱼ⟩`. The *order* to which a
function switches on in a direction `C` at a point `P` is the least `k` with a non-zero `ε^k` term in `f(P + εC)`.

**Result** `[Lean]`, `Schottky/FourierDictionary.lean`: `fpair_fromBlocks_diag`, `hasSum_fromBlocks`: at `diag(Z₁, Z₂)` the exponent of
the term `M` is `⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩`: the coupling index `M₁₂` is invisible on the product locus, so the split sums over it.
The pinch (`coeff_phi`) keeps `a(diag(M, 0))`. The split forgets the cross inner products; the pinch forgets the vectors of
the pinched block.

**Result** `[script]`, `scripts/numerics/split_dictionary.py` (34 s):
- A (exact, `E₈` in degree 2): the pairs `(u, v)` with `|u|² = a`, `|v|² = b` have inner product distribution, e.g. for
  `a = b = 2`: `r = ±2: 240, ±1: 13440, 0: 30240`, which sums to `240 × 240` (the split: `Θ⁽²⁾(diag(τ, τ′)) = Θ(τ)Θ(τ′)`); `b = 0`
  forces `v = 0` (the pinch).
- B (the open string of S44's split, `[script]`): at a product point `P` (`J(P) = 0`) and a coupling direction `C`,
  `J(P + εC)` switches on at order **4** at a genus 3 + 1 product, **4** at 2 + 2, **6** at 2 + 1 + 1, and **8** at a product of
  four elliptic curves (also at `E_i⁴`): **order `2r` for a product of `r` blocks**, for couplings that join the blocks
  non-degenerately. At 3 + 1 and 2 + 2, `J` is even in `ε` (the reflection `diag(1, −1)` of the blocks fixes `P` and reverses
  `C`); with three or more blocks there is an odd part, of order `2r + 1`. At 2 + 2 the `ε⁴` coefficient is
  **`κ·(det C₁₂)²`** (`κ = 1.0661` relative to `Θ_{E₈}(P)²` at the tested point, constant to `0.03%` over four directions), and
  a singular coupling block gives order 6. A control (only factors 1 and 2 of `E_i⁴` coupled) stays a block sum of pieces of
  genus `≤ 2`, so `J = 0` for every `ε`.

**Reading** `[hand]`, a heuristic, not a proof. The `ε^k` term of a theta series is a sum, over tuples of lattice vectors, of
the `k`-th power of the cross inner products. The Schottky form only sees data that involve four lattice vectors jointly,
because `E₈ ⊕ E₈` and `D₁₆⁺` agree on all data of degree `≤ 3` (stage 3). Pairing two blocks through `(uᵢ · vⱼ)²`, with the
determinant condition at 2 + 2, is the cheapest way to make four vectors interact; each block must be reached at least twice.

**Failures, recorded.** The first run asserted that `J` is even at `E_i⁴` with all six couplings; it is not (no sign
change `diag(±1)` reverses all six couplings at once), and the odd part has order 9. The first random 2 + 2 direction gave
order 6 because its coupling block was nearly singular (`det = 0.037`); that led to the `(det C₁₂)²` law. The hand
prediction "order 4 at `E_i⁴`" was wrong: the order-4 and order-6 terms only involve pairs and triples of roots, whose
statistics agree (both root systems have inner-product distribution `1, 56, 366, 56, 1` from a fixed root).

**Worked example.** `P = diag(Z₂, Z₂′)`, `C₁₂ = (0.6 −0.3; 0.4 0.5)`, `det C₁₂ = 0.42`: `J(P + εC)/Θ_{E₈}(P)² ≈ 1.066 × 0.42² × ε⁴
= 0.188 ε⁴`, so `4.8·10⁻⁷` at `ε = 0.04`.

**Motif.** S44's open string, "the order to which `J` switches on in `Z₁₂` at a product point", is answered numerically: order
`2r`. "Up to 3 / at 4" reappears as "four vectors jointly". Four curves: at `E_i⁴`, the product of four copies of the four-curve
surface's factor, `J` switches on only at order 8, the slowest of all products of four blocks.

## Stage 5: the minimal class and the four curves (26 Nov 2026)

**Definitions.** For a principally polarised abelian variety `(A, θ)` of dimension `g`, the **minimal class** is
`γ_θ = θ^{g−1}/(g−1)!`, an integral Hodge class of codimension `g − 1` (a curve class), with `θ·γ_θ = θ^g/(g−1)! = g`. A class
is *effective* if it is the class of an actual curve (a non-negative combination of irreducible curves), *algebraic* if it
is an integer combination of classes of curves, and *Hodge* if it is integral of type `(g−1, g−1)`. The **integral Hodge
conjecture for one-cycles** on `A` asks that every integral Hodge class of curve type be algebraic.

**Result** `[Lean]`, `CyclesOnTori/MinimalClass.lean`:
- `pow_sum_eq_factorial_mul_esymm`: **for commuting `x_i` with `x_i² = 0`, `(∑ x_i)^m = m!·e_m(x)`** (induction: adding a
  square-zero `y`, `(S + y)^{m+1} = S^{m+1} + (m + 1)S^m y`, and `e_{m+1}(s ∪ {a}) = e_{m+1}(s) + x_a e_m(s)`).
- `pow_sum_eq_factorial_mul_prod`: `(∑ x_i)^g = g!·∏ x_i`.
- On `E₁ × ⋯ × E_g` with the product polarisation, `θ = ∑ ω_i`, `ω_i = pr_i^*[pt]`, `ω_i² = 0` `[hand]` (in homology form
  `[Lean]` since S47 stage 3(b): `sum_axisClass_pow_pred`, with the axis curves as explicit subtorus classes), so
  **`γ_θ = e_{g−1}(ω) = ∑_i ∏_{j≠i} ω_j`, the sum of the `g` axis curves `0 × ⋯ × E_i × ⋯ × 0`**: effective.
- In S43's coordinates on `E_i × E_i` (`H₂ = Λ²ℤ⁴`, `e₁, e₃` in the first factor, `e₂, e₄` in the second): **`θ = [E × 0] +
  [0 × E]`** (`thetaEiEi_eq`), so for `g = 2` the minimal class is the sum of the two block curves; **`[Δ] = θ + (e₁₄ + e₂₃)`**
  and **`[Γ_i] = θ − (e₁₂ + e₃₄)`** (`classDiag_eq`, `classGraphI_eq'`); the block parts of all four curves are `θ` or a block
  curve, and the cross parts of `Δ` and `Γ_i` are independent (`crossPart_four_curves`, `cross_independent`). **The four
  curves split two and two**: theta's side (the blocks, carrying `θ`) and Hodge's side (the cross terms, carrying `Hom`).

**Statements, graded.**
1. Poincaré's formula: for a curve `C` of genus `g`, the Abel–Jacobi curve in `J(C)` has class `γ_θ` `[source, S]`
   (Arbarello–Cornalba–Griffiths–Harris I, Ch. I §5; Birkenhake–Lange 11.2.1).
2. Matsusaka–Ran: `(A, θ)` contains an effective one-cycle of class `γ_θ` iff `(A, θ)` is a Jacobian or a product of
   Jacobians (Matsusaka 1959; Ran 1981; Collino 1984) `[source, S]`.
3. Igusa: in `A₄`, `J = 0` exactly on the closure of the Jacobian locus `[source, P]` (van der Geer §15; Igusa 1981), and
   that closure consists of the Jacobians of stable curves of compact type, i.e. Jacobians and products of Jacobians
   `[memory]`.
4. **Assembly** `[hand]` from 1–3: **in `A₄`, `J(Z) = 0` iff the minimal class of `A_Z` is effective.** (Read carefully: the
   closure statement in 3 is the input that turns "closure of the Jacobian locus" into "Jacobian or product of Jacobians".)
5. Every ppav of dimension `≤ 3` is a Jacobian or a product of Jacobians `[memory]` (the classical dimension count
   `3g − 3 = g(g + 1)/2` for `g ≤ 3` and Torelli), so the minimal class is effective there; this is the geometric face of
   `ΦJ⁽⁴⁾ = J⁽³⁾ = 0` (stage 3) `[hand]`.
6. **The ladder** effective ⊂ algebraic ⊂ Hodge for `γ_θ`: algebraicity of `γ_θ` is equivalent to the integral Hodge
   conjecture for one-cycles on `A × Â` (Beckmann–de Gaay Fortman, Thm 1.1 `[source, P]`); it holds for products of
   Jacobians (Thm 1.2); on Pryms `2γ_θ` is algebraic. Claimed (Engel–de Gaay Fortman–Schreieder, unrefereed, Thm 1.1 and
   Cor. 1.2 `[source, P]`): on a very general ppav of dimension `g ≥ 4` no odd multiple of `γ_θ` is algebraic, and for
   `g ∈ {4, 5}` the algebraic classes in codimension `2 ≤ c ≤ g − 1` are exactly `2ℤ[Θ]^c/c!`.
7. **So in dimension 4**: on the zero set of `J` the minimal class is effective (multiple 1); at a very general point it is
   not algebraic and its double is (claimed); in between (Pryms that are not Jacobians, special loci) the answer depends on
   the point. "Up to 3 / at 4" for the minimal class: always effective in dimension `≤ 3`; in dimension 4, `J` switches on
   exactly where effectivity fails, and generically algebraicity fails too.

**Worked example.** `E_i⁴ = i·1₄` (the four-curve point in dimension 4): `γ_θ = θ³/3! = ∑_{i=1}^4 ∏_{j≠i} ω_j`, the four axis
curves, of total degree `θ·γ_θ = 4!/3! = 4`. It lies on the zero set of `J` (S44 `schottkyForm_E8_D16_Ei4`), consistent with 4.

**Motif.** "Up to 3 / at 4" in its Hodge form (items 5–7). Boundary row: Matsusaka–Ran's "products of Jacobians" are the
separating-pinch boundary of the Jacobian locus, where `J`'s zero set and the product locus meet. Four curves: they are the
`g = 2` case, `θ = [E × 0] + [0 × E]` on theta's side and `Δ`, `Γ_i` on Hodge's side.

## Stage 6(a): what a pinch does to the four curves (26 Nov 2026)

**Definitions.** A *degeneration* to the cusp is a family `Z + τB`, `B` symmetric integral, `Im τ → ∞`. Going once round
`τ ↦ τ + 1` acts on `H₁` by the *monodromy* `T`: `aⱼ ↦ aⱼ`, `bⱼ ↦ bⱼ + ∑ₖ Bⱼₖaₖ` (the Picard–Lefschetz transvections), and
`N = T − 1` has `N² = 0`. The *monodromy weight filtration* on `H₁` (weight 1) is `W₀ = Im N ⊆ W₁ = ker N ⊆ W₂ = H₁`, and on
`H₂ = Λ²H₁` (weight 2) the induced one, `W_k = ∑_{i+j≤k} Wᵢ ∧ Wⱼ`. The *limiting mixed Hodge structure* is `H` with this weight
filtration and the limit of the Hodge filtrations (Schmid 1973 `[source, S]`). A class of the nearby fibres *survives* as a
Hodge class of the limit when it is monodromy invariant (the theorem of the fixed part, Deligne, *Théorie de Hodge II*,
4.1.1, `[source, S]`: invariant classes come from the total space) and has weight 2.

**Result** `[script]`, `scripts/numerics/pinch_four_curves.py` (exact over `ℚ`, 0.2 s; checks `N W_k ⊆ W_{k−2}` and
`N^j : Gr_{w+j} ≅ Gr_{w−j}`, the defining property of the weight filtration):

| degeneration | `dim Gr^W H₁` | survive (invariant, weight 2) | do not survive |
|---|---|---|---|
| (a) `B = diag(0, 1)`: the second factor pinched (Φ) | `1, 2, 1` | `[E × 0]`, `[0 × E]`, θ | `Δ`, `Γ_i` (not invariant) |
| (b) `B = 1`: both factors pinched together | `2, 0, 2` (maximal) | `[E × 0]`, `[0 × E]`, `Δ`, θ | `Γ_i` |
| (c) `B = (1 1; 1 1)`: the diagonal cycle `a₁ + a₂` pinched | `1, 2, 1` | `Δ`, θ | the two block classes separately, `Γ_i` |
| (d) `B = (1 1; 1 2)`: a rank-2 coupled degeneration | `2, 0, 2` | θ | all four curves |

In (a) the invariant cross classes `e₁ ∧ e₂`, `e₃ ∧ e₂` have weight 1 (a class of `H¹(E)` times the vanishing cycle, `Gr₀`), so
no cross class survives: **Φ keeps exactly the blocks and erases the cross terms**, the algebraic face of `Hom(E, 𝔾_m) = 0`.
θ survives every pinch (the polarisation is always monodromy invariant).

**`Γ_i` and the transported pinch.** In S43's basis `Γ_i` is invariant under `N_B` for no `B ≠ 0` (the images of the three
basis matrices are independent: exact). But the automorphism `g = 1 × [i]` of `E_i × E_i` (`e₂ ↦ e₄`, `e₄ ↦ −e₂`) carries `Δ`
to `Γ_i`, and under the pinch (b) transported by `g` (monodromy `gNg⁻¹`), `Γ_i` survives and `Δ` does not. So a simultaneous
pinch keeps one graph, and which one depends on which cycles are pinched. **Correction to the opening paragraph of the brief of S46**,
which says `Γ_i` "lives only at the CM point, which no pinch reaches": the graph of `i` survives a suitably chosen pinch; what
no pinch keeps is both graphs at once.

**Worked example.** (a): `Δ = (e₁ + e₂) ∧ (e₃ + e₄)` goes to `(e₁ + e₂) ∧ (e₃ + e₄ + e₂) = Δ + e₁ ∧ e₂` under one turn, not
invariant; `[0 × E] = e₂ ∧ e₄` goes to `e₂ ∧ (e₄ + e₂) = e₂ ∧ e₄`, invariant, with `e₂ ∈ W₀` and `e₄ ∈ W₂`, weight 2.

*Physical reading (an analogy).* In the pinch the vanishing cycle `e₂` becomes a circle of zero length; a class that winds
once along it and once along the other factor (a cross class) loses a dimension of weight, as a winding mode on a shrinking
circle stops being a light state.

**Motif.** Boundary row: the pinch acts on the four curves exactly as Φ acts on theta (it keeps the blocks), and the split's
cross terms are what it erases. Four curves: they split two (blocks, surviving every single pinch) and two (graphs, of which
at most one survives any pinch).

## Stage 6(b): from the cusp, critical points at the boundary and the flow lines to the others (26 Nov 2026)

The author's approach (26 Nov 2026): an analysis of the cusps should be sufficient, since from any critical point at a
cusp the geodesics to the other points can be calculated. This entry makes the first half precise for the forms and the second half
precise for flow lines, and says where it stops.

**Definitions.**
- *Gradient flow line* of a smooth function `f` on a Riemannian manifold: a curve `γ` with `γ′ = ∇f(γ)` (ascending) or
  `−∇f` (descending). On the upper half-plane with `ds² = (dx² + dy²)/y²` the gradient is `y²(∂_x f, ∂_y f)`, a positive
  multiple of the Euclidean one, so the flow lines are the same curves for both metrics.
- A critical point `p` is *non-degenerate* if the Hessian there is invertible; its *index* is the number of negative
  eigenvalues (0 a minimum, 1 a saddle, 2 a maximum, on a surface). Its *stable manifold* is the set of points whose
  ascending flow line ends at `p`, its *unstable manifold* the set whose descending line ends at `p` (equivalently, the
  points reached from `p` by ascending). A *separatrix* is a flow line in the stable or unstable manifold of a saddle.
- The *Morse–Smale complex* (Morse complex): a chain complex with one generator per critical point, in degree its index,
  and differential `∂p = ∑ n(p, q) q` over the critical points `q` of index one lower, `n(p, q)` the signed count of flow
  lines from `q` up to `p` (when stable and unstable manifolds meet transversally). Its homology is the homology of the
  manifold. *Witten's complex* (E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. 17 (1982) 661–692,
  `[source, S]`): the same complex obtained from the deformed Laplacian `Δ_t` of `d_t = e^{−tf} d e^{tf}`; as `t → ∞` its
  low eigenforms concentrate at the critical points, and tunnelling between them along flow lines gives `n(p, q)`. In the
  physics this is supersymmetric quantum mechanics with superpotential `f`: the ground states are the cohomology. This is
  the precise sense in which supersymmetry enters (the author's term in setting this batch): through Morse theory, not
  through the cusp.
- *Reflection*: an orientation-reversing isometry of the upper half-plane of order 2. The three relevant here are
  `τ ↦ −τ̄`, `τ ↦ −1 − τ̄` and `τ ↦ 1/τ̄`; they normalise `SL(2, ℤ)` (with it they generate `PGL(2, ℤ)`). Their fixed lines
  are the three sides of the standard fundamental domain, each a hyperbolic geodesic.

**Result 1: the reflection lines are gradient lines** `[Lean]`, `tau-track/TauTrack/Schottky/ReflectionLines.lean`.
`comp_fderiv_eq_of_eventuallyEq` (the chain rule at a fixed point, in any normed space: `DF ∘ Dm = DF` when `F ∘ m = F`
and `m z₀ = z₀`) generalises S45's `fderiv_eq_zero_of_comp_eq` from a complex multiplier to any linear derivative, and
`apply_eq_zero_of_comp_eq_of_neg` reads off `DF(v) = 0` for `Dm(v) = −v`. With `realEisenstein_reflect`
(**`E*(−τ̄, s) = E*(τ, s)`**: the term of `(c, d)` goes to the term of `(−c, d)`) and `realEisenstein_smul`:
- `fderiv_realEisenstein_re_zero`: **`∂E*/∂x = 0` on `x = 0`** (the side from `i` to the cusp);
- `fderiv_realEisenstein_re_neg_half`: **`∂E*/∂x = 0` on `x = −1/2`** (the side from `ρ` to the cusp);
- `fderiv_realEisenstein_arc`: **the radial derivative vanishes on `|τ| = 1`** (the side from `i` to `ρ`);
for every `s > 1`. So the gradient of `E*(·, s)` is tangent to each side, and each side is a union of flow lines. The same
holds for every smooth `PGL(2, ℤ)`-invariant function, in particular `det′Δ = (y⁶|Δ|²)^{1/12}` (`Δ(−τ̄) = conj Δ(τ)` since
its `q`-coefficients are real; `[hand]`) and the systole (invariant but only piecewise smooth: on the open sides where it is
smooth; `[hand]`).

**Result 2: the Morse–Smale picture** `[script]`, `scripts/numerics/cusp_flow.py` (1.6 s, exit 0). For `u = log(y⁶|Δ|)` (a
monotone function of `det′Δ`) and `E*(·, 2)`:

| critical point | `u` | `E*(·, 2)` | stabiliser in `PSL(2, ℤ)` |
|---|---|---|---|
| ρ | maximum, `Hess = −4·1` | minimum, `Hess = 7.711·1` | order 3 |
| i | saddle, `(−7.789, 1.789)` | saddle, `(−3.427, 15.480)` | order 2 |
| the cusp | `u → −∞` (minimum on `M̄₁`) | `E* → +∞` (maximum on `M̄₁`) | — |

(Euclidean Hessians; `Hess u` has trace `−6/y²` exactly, since `log|Δ|` is harmonic and `Δ_hyp log y⁶ = −6`.) From 200
random starts every ascending line of `u` ends at ρ and every descending one reaches the cusp; for `E*` the other way
round. The separatrices are `x = 0` above i (the stable manifold of the saddle) and the arc from i to ρ (its unstable
manifold); a start `10⁻⁶` off `x = 0` passes within `1.6·10⁻³` of i and then follows the arc. **Correction to the brief of S46**,
which expected "the separatrices are the three reflection lines": `x = −1/2` is a flow line from the cusp to ρ, forced by
symmetry, but not a separatrix (a start `10⁻⁶` off it stays 0.50 from i and ends at ρ like its neighbours).

**Morse counts** `[script]` (exact). On the compactified coarse curve `M̄₁ ≅ ℙ¹` the critical points of `u` are ρ (maximum)
and the cusp (minimum), and i is regular there: upstairs `u = u(i) + a·Re(v²) + …` in a coordinate `v` at i on which the
stabiliser acts by `−1`, and `w = v²` is the coarse coordinate, in which `u` is linear (`[hand]`). So `1 + 1 = 2 = χ(S²)`, and
the Morse complex is `ℤ` in degrees 0 and 2 with zero differential (no index difference 1): the homology of the sphere. On
the orbifold, weighting each critical point by `1/|Stab|`: `1/3 − 1/2 + 1 = 5/6`, which is `χ^{orb}(PSL(2, ℤ)\ℍ) + 1` with
`χ^{orb} = −area/(2π) = −(π/3)/(2π) = −1/6` (Gauss–Bonnet, curvature `−1`) and `+1` for the cusp.

**What the cusp determines** (graded).
- *Forms: everything.* A Siegel modular form is determined by its Fourier coefficients at the cusp (the uniqueness
  theorem `coeff_eq_of_hasSum`, `Siegel/FourierUnique.lean`, `[Lean]`; the q-expansion principle). In degree 1, Φ is the
  value at the cusp, `ΦF = a(0)`; in degree `g`, Φ is the first layer of the expansion (stage 1, `[Lean]`).
- *Hodge structures: the nilpotent orbit.* Near a cusp the period map is approximated by `z ↦ exp(zN)·F_∞`, with `N` the
  log of the monodromy and `F_∞` the limit Hodge filtration, up to an error `O(e^{−2π Im z})` (Schmid's nilpotent orbit
  theorem, Invent. Math. 22 (1973), `[source, S]`). In genus 1 the approximation is exact (`[hand]`): with `N e₂ = e₁`,
  `exp(τN) e₂ = e₂ + τ e₁`, and the line `ℂ(e₂ + τe₁)` is the Hodge line `F¹` of `ℂ/(ℤ + ℤτ)`. Stage 6(a) is the weight
  filtration of `N` for the four curves.
- *Critical points: those joined to the cusp by flow lines.* In genus 1 every interior critical point is: ρ by a 2-cell of
  flow lines (among them the geodesic `x = −1/2`), i by exactly one (the geodesic `x = 0`). These two, and the arc from i
  to ρ, are geodesics because they are reflection lines (Result 1); a generic flow line is not one (from `0.2 + 3i` to
  `ρ + 1` it leaves the geodesic through its ends by 0.27, `[script]`). So "the geodesics from the cusp to the critical
  points" exist here because of the reflections, not because flow lines are geodesics in general.
- *Cycles: not by themselves.* The cusp sees the limiting mixed Hodge structure and can show an obstruction (stage 7(a)),
  but an algebraic cycle is not determined by boundary data: the Hodge conjecture asks exactly whether Hodge classes,
  which the limit does see, come from cycles.

**Result 3: genus 2, the product locus as a reflection locus** `[Lean]`, `tau-track/TauTrack/Schottky/ProductLocusReflection.lean`.
For `D = diag(1_n, −1_m)` the symplectic matrix `(D 0; 0 D)` acts by `Z ↦ DZD`, which negates the coupling
(`flip_fromBlocks`); its fixed set is exactly the product locus `Z₁₂ = 0` (`flip_eq_self_iff`), the split.
- `apply_flip`: `F(DZD) = (−1)^{k|m|}F(Z)`;
- `apply_eq_zero_of_odd`: **for `k` and `|m|` odd, `F` vanishes on the product locus**; in genus 2, every form of odd weight
  vanishes on `ℍ₁ × ℍ₁`. `apply_eq_zero_of_odd_of_fixed` (any involutive `U`, `det U = −1`) and
  `apply_eq_zero_of_odd_of_diag_eq` (the swap): **and on `Z₁₁ = Z₂₂`**. These are the Humbert surfaces `H₁` and `H₄`; the
  divisor of Igusa's cusp form `χ₃₅` is `H₁ + H₄` (`[memory]`, van der Geer's survey, not re-read): both components are
  forced by a reflection.
- `fderiv_extend_coupling`: **for `k|m|` even, the derivative of `F` at `diag(Z₁, Z₂)` vanishes in every coupling direction
  `(0 B; C 0)`.** So the product locus is critical in its normal directions for every such form, and (`[hand]`, the same
  argument applied to `Im Z`, which `Z ↦ DZD` preserves) for every `Sp(2g, ℤ)`-invariant function such as
  `det(Y)^k|F|²`.
`[script]`, `cusp_flow.py` G: for `f = det(Y)⁴|Θ_{E₈}|²` the coupling derivative at `diag(0.17 + 1.1i, −0.29 + 0.93i)` is
`3·10⁻¹³ f` while the diagonal ones are `7.6 f`; at the four-curve point `diag(i, i)` all six real derivatives vanish
(`< 1.2·10⁻¹⁰ f`): its stabiliser (`S × 1`, `1 × S`, the swap, `D`) fixes no tangent vector, so it is a forced critical
point of every invariant function, as i and ρ are in genus 1 (S45 stage 8).

*Higher genus* (`[source, S]`, S45 stage 0(b)). Chen's smoothed systole `sys_T` on `M̄_{g,n}` has its critical points on a
boundary stratum `∏ M_i` exactly where each factor is critical, with the indices adding, and its gradient flow keeps to
the strata. The product locus of Result 3 is the image in `A_g` of such a stratum (separating nodes give products of
Jacobians), and Φ's stratum `A_{g−1}` is the image of a non-separating node; on both the critical points are read off
from the lower-genus pieces.

**Worked example** (`cusp_flow.py` functions, double precision). On the imaginary axis `q = e^{−2πy}` is real, so `E₂` is
real and `∂_x u = Re(2πi Ê₂) = 0` exactly. At `τ = 2i`, `q = e^{−4π} = 3.49·10⁻⁶` and
`∂_y u = 6/y − 2πE₂(2i) = 3 − 2π(1 − 24q − …) = −3.28266`: the gradient points straight down the line, so the ascending flow
runs down `x = 0` into i, where `∂_y u = 6 − 2πE₂(i) = 0` (`E₂(i) = 3/π`). Off the line, at `0.2 + 2i`,
`∂_x u = −2π Im E₂ = 48π e^{−4π} sin(0.4π) = 5.00·10⁻⁴ > 0`: the flow drifts towards `x = 1/2` and ends at `ρ + 1 = T(ρ)`.

*Physical reading (an analogy).* `u` as a superpotential on the moduli of a torus: Witten's ground states sit at ρ (the
hexagonal torus) and at the cusp (the infinitely long torus), one each, the cohomology of the sphere; the square torus is
an instanton's turning point, invisible on the coarse curve because its symmetry folds the saddle flat.

**Motif.** Boundary row: the cusp is a critical point of every invariant function on `M̄₁` and is joined to every interior
critical point by flow lines; in genus 2 the split (the product locus) is itself a reflection locus, critical in the
coupling directions, and the four-curve point `diag(i, i)` is forced critical. Four curves: the cross terms `Δ`, `Γ_i` live
in the coupling `Z₁₂`, which is exactly the direction the reflection reverses.

## Stage 7(a): what the boundary proves, the obstruction at 4 and its matroids (26 Nov 2026)

**Definitions.**
- A *matroid* on a finite set `E` is a non-empty family of *independent* subsets, closed under taking subsets, with the
  exchange property (if `|I| < |J|` are independent, some `j ∈ J ∖ I` makes `I ∪ {j}` independent). The model: vectors
  `x_e` in a vector space, a set independent when its vectors are linearly independent (a *represented* matroid). *Bases*
  are maximal independent sets, all of one size, the *rank*; *circuits* are minimal dependent sets. The *dual* `M*` has as
  bases the complements of the bases of `M`. A *minor* is obtained by *deleting* elements (forgetting vectors) and
  *contracting* them (projecting the others along them); a minor never has larger rank.
- *Graphic* `M(G)`: elements the edges of a graph `G`, represented by the signed incidence vectors `e_i − e_j`; circuits
  are the cycles of `G`, bases the spanning trees (forests). *Cographic* `M*(G)`: its dual, represented by the coordinates
  of the edges on the cycle space `H₁(G)`. *Regular*: represented by a totally unimodular matrix (every square minor in
  `{−1, 0, 1}`); equivalently representable over every field (Tutte, `[source, S]`). Graphic and cographic matroids are
  regular.
- A *Mumford degeneration* (multivariable): a family of ppavs over a punctured polydisc whose period matrices are
  `Z + ∑_e τ_e x_e x_eᵀ` near the boundary, `Im τ_e → ∞`, for integral vectors `x_e ∈ ℤ^g`; the monodromy around
  `τ_e ↦ τ_e + 1` is the transvection by `x_e x_eᵀ`, and the *monodromy form* is `B = ∑_e t_e x_e x_eᵀ`. Its *matroid* is
  the matroid of the vectors `x_e`. For a degeneration of curves, the `x_e` are the vanishing cycles at the nodes, and
  the matroid is the cographic matroid of the dual graph (Engel–de Gaay Fortman–Schreieder, claimed, §1.3, `[source, P]`:
  "cographic matroids are precisely those that appear as the vanishing cycles of a degeneration of curves").

**What is claimed, and where Φ stands** (stage 0(b), item 1, `[source, P]`, unrefereed). Engel–de Gaay Fortman–Schreieder
claim (Thm 1.1) that on a very general ppav of dimension `g ≥ 4` every algebraic cycle of codimension `2 ≤ c ≤ g − 1` has
class `m·θ^c/c!` with `m` even, so the minimal class `θ^{g−1}/(g−1)!` is not algebraic; the proof degenerates to the
boundary along a Mumford degeneration whose matroid is regular but not cographic (Thm 1.6), and for `g = 4` the matroid is
`M(K₅)`. Φ cannot see this, and now in Lean:

- `tendsto_degen` `[Lean]`, `tau-track/TauTrack/Schottky/MatroidBlindness.lean`: **for every positive definite `B`,
  `F(Z + itB) → a(0)` as `t → ∞`**, the constant term (the iterated `Φ^g F`), for every Siegel modular form `F`. The
  terms with `M ≠ 0` carry `e^{−πt⟨M, B⟩}` and `⟨M, B⟩ > 0` (`rpair_pos`: a non-zero positive semidefinite integral `M` has
  positive trace, and `B ≥ c·1`); dominated convergence. So along a maximal degeneration every form has the same limit
  whatever the cone of `B`, whatever the matroid: the Satake boundary (where Φ lives) keeps only the toric rank, and the
  obstruction lives in the toroidal boundary, which keeps the cone. The proof of the claimed theorem uses the toroidal
  boundary, not Φ.

**Results** `[script]`, `scripts/numerics/matroid_obstruction.py` (exact, 0.05 s, exit 0), with `[source, S]` theorems:
1. **`M(K₅)` is regular of rank 4.** Its ten vectors `e_i − e_j` (`0 ≤ i < j ≤ 4`, `e₀ = 0`) span `ℚ⁴`; all 1000 square
   minors lie in `{−1, 0, 1}`; its circuits are exactly the 37 cycles of `K₅`; it has `125 = 5³` bases (Cayley's count of
   spanning trees).
2. **`M(K₅)` is not cographic.** `K₅` has `10 > 3·5 − 6` edges, so it is not planar (Euler's bound for simple planar graphs,
   `[source, S]`), and `M(G)` is cographic iff `G` is planar (Whitney, `[source, S]`). Likewise `K₃,₃` (`9 > 2·6 − 4`).
3. **Every regular matroid of rank `≤ 3` is cographic** (`[hand]` from Tutte's theorem, `[source, S]`: a regular matroid is
   cographic iff it has no minor `M(K₅)` or `M(K₃,₃)`; their ranks are 4 and 5, `[script]`; minors do not raise the rank).
   This inference is ours: the paper does not state it. In rank 4 a regular matroid is non-cographic exactly when `M(K₅)`
   sits in it as a restriction (a rank-4 minor of a rank-4 matroid deletes elements and contracts only loops; `[hand]`).
   **So the first non-cographic regular matroid has rank 4: the motif in its third form.** Read with the claimed
   theorem: in dimension `≤ 3` every matroid a degeneration can carry is cographic, the matroid of some curve's dual
   graph, matching the fact that every ppav of dimension `≤ 3` is a Jacobian or a product of Jacobians `[source, S]`; in
   dimension 4 `M(K₅)` is the first matroid that no curve produces, and it is where the claimed obstruction is found (a
   parallel we record, `[hand]`; the paper's argument is its Thm 1.6, not this count).
4. **The monodromy form of `M(K₅)`** (`B = ∑ x_e x_eᵀ`, all `t_e = 1`) is the reduced Laplacian of `K₅` (4 on the diagonal,
   −1 off it), with `det B = 125`, the number of bases (Cauchy–Binet with total unimodularity, `[hand]`; Kirchhoff's
   matrix-tree theorem). In the basis `f_k = e₁ + ⋯ + e_k` it is `min(i, j)(5 − max(i, j)) = 5·C_{A₄}^{−1}`: **five times the
   Gram matrix of the dual root lattice `A₄^*`** `[script]`. A juxtaposition we record without claiming a connection: among the
   Gram matrices of four roots at which `J⁽⁴⁾` has a non-zero coefficient (stage 3's table) is `C_{A₄}` itself (the
   coefficient `−5160960`), the other side of the same root system.

**The four curves** `[script]`. The minimal-class curve of `E × E` is `E ∪ E` (two elliptic curves meeting in a point,
stage 5). Pinching both components gives a stable curve whose dual graph is two loops `l₁, l₂` joined by a bridge `b`.
Its cographic matroid has the single basis `{l₁, l₂}` (the complement of the only spanning tree `{b}`); the bridge is a loop
of the matroid (a separating node does not degenerate the Jacobian: `J(E ∪ E) = E × E`); rank 2 = `g`. It is cographic by
construction and also graphic. The monodromy form is `diag(t₁, t₂)`: the cone of stage 6(a)'s pinches (a) and (b). Under
the two monodromies together (weight filtration of `N₁ + N₂`, Cattani–Kaplan `[source, S]`) the surviving classes are
`[E × 0]`, `[0 × E]` and θ: the components of the minimal-class curve survive its own degeneration, and the cross terms
`Δ`, `Γ_i` do not.

**Worked example.** The ten vectors of `M(K₅)` in `ℤ⁴` are `e₁, e₂, e₃, e₄` (the edges `0j`) and `e_i − e_j`, `1 ≤ i < j ≤ 4`.
The triangle `{01, 02, 12}` is a circuit: `e₁ − e₂ − (e₁ − e₂) = 0`. The sum of their squares is
`B = (4 −1 −1 −1; −1 4 −1 −1; −1 −1 4 −1; −1 −1 −1 4)`, `det B = 125`, and `F(Z + itB) → a(0)`: for `F = Θ_{E₈}^{(4)}`, the
limit is 1, the term of the zero vector.

*Physical reading (an analogy).* `B = ∑ t_e x_e x_eᵀ` is Kirchhoff's form of an electrical network with conductances
`t_e`: for a graphic matroid it is written in node potentials, for a cographic one in loop currents. Planar duality swaps
the two (a planar network's node form is its dual network's loop form). A degenerating curve always presents its
monodromy in loop currents; `K₅` is a network whose node form is no network's loop form, because it has no planar dual.

**Motif.** "Up to 3 / at 4" in its third form, checked: the first non-cographic regular matroid has rank 4 (`[script]` with
Tutte, `[source, S]`). Boundary row: Φ (Satake) sees the toric rank only (`tendsto_degen`); the matroid lives in the
toroidal boundary. Four curves: the minimal-class curve `E ∪ E` degenerates with a cographic matroid, and its two
components are the survivors.

## Stage 7(b): Weil classes at the boundary (26 Nov 2026)

**Definitions.**
- An abelian fourfold `A` is *of Weil type* for `K = ℚ(i)` if `K` acts on `H₁(A, ℚ) = V ≅ ℚ⁸` (by `M`, `M² = −1`) through
  endomorphisms preserving the polarisation `E`, with signature `(2, 2)`: `M` has eigenvalue `i` on two dimensions of
  `H^{1,0}` and `−i` on the other two. Then `H(x, y) = E(x, My) + iE(x, y)` is a hermitian form on the `K`-space `V`
  (`K`-dimension 4) of signature `(2, 2)`, and its *discriminant* is `det H ∈ ℚ^×/Nm K^×` (stage 0(b), item 4). The
  *Weil classes* are the rational classes in `Λ⁴_K V ⊂ H⁴(A, ℚ)`: the real and imaginary parts of the `K`-determinant
  `w = w₁ ∧ w₂ ∧ w₃ ∧ w₄` of the `i`-eigenspace of `M` (S43 stage 6, `weil_classes.py`). They are Hodge classes on every
  member of the family and, for a general member, not products of divisor classes (S43, `[script]`).
- A degeneration is *`K`-stable* if its monodromy commutes with `M`, so that the degenerating family stays inside the
  Weil family. Its logarithm `N` is then `K`-linear and skew for `H`, and `Im N` is a totally `H`-isotropic
  `K`-subspace (here `N x = ∑_j a_j H(v_j, x) v_j` with the `v_j` spanning it and `a_j ∈ iℚ`). An isotropic `K`-line is
  a `ℚ`-plane, so such a pinch drops the dimension by 2: the Satake boundary stratum is `A₂` for a `K`-line, `A₀` for a
  `K`-plane; for the unitary group the boundary component is of type `U(1, 1)` for a line and a point for a plane
  (Horinaga–Maeda, `[source, S]`, stage 0(b) item 5).
- *Limiting mixed Hodge structure* of a nilpotent orbit `exp(zN)F`: the pair `(W(N), F)`, a mixed Hodge structure
  (Schmid; Cattani–Kaplan–Schmid, `[source, S]`), as in stage 6(a). A class of weight 4 in `H⁴` whose image in `Gr₄` is
  built from `Gr₀` and `Gr₂` only is of *Tate type* (Hodge type `(p, p)` and no continuous moduli).

**Result** `[script]`, `scripts/numerics/weil_boundary.py` (exact over `ℚ(i)`, 10 s, exit 0), for S43's family
(`H = diag(1, 1, −1, −1)`, signature `(2, 2)`, discriminant 1, the split case of Schoen and van Geemen):
1. **The `K`-line pinch** (`v = e₁ + e₃`, `H(v, v) = 0`; `N x = −i·H(v, x)v`): `N` is `K`-linear, lies in `su(H)`, `N² = 0`,
   rank 2, `E(N·, ·) ≥ 0`. **The Weil classes are monodromy invariant and of weight exactly 4.** (Invariance is
   forced, `[hand]`: `T = 1 + N` is `K`-linear and unipotent, so it acts on the `K`-determinant by `det_K T = 1`.)
   `Gr₁ = ker N / Im N` is the `K`-plane `⟨e₂, e₄⟩` with `H = diag(1, −1)`: signature `(1, 1)`, determinant `−1`, the
   split form of a `U(1, 1)` boundary component. The nilpotent orbit from the base point (`E_i⁴`, `Z = i·1₄`) stays in the
   Weil domain (`N` commutes with `M`), and its limit `(W, F_J)` passes the mixed-Hodge dimension checks, with
   **`Gr₁ = H₁(E_i × E_i)` and `K` acting by `(i, −i)`: exactly S43's surface of `CyclesOnTori/WeilClassesOnSurface.lean`.** In the adapted
   `K`-basis `(v, e₂, e₄, e₁)` the Weil class factors as `w = v⁺ ∧ (e₂⁺ ∧ e₄⁺) ∧ e₁⁺` (`x⁺ = x − iMx`; weights 0, 1, 1, 2),
   and the middle factor is the surface Weil class `(e₂ − ie₆) ∧ (e₄ + ie₈) = (e₂₄ + e₆₈) + i(e₂₈ + e₄₆)`, S43's
   `weilRe + i·weilIm` (`plucker_weil`). S43 proves (`weilRe_eq`, `weilIm_eq`, `[Lean]`):
   **`weilRe = [E × 0] + [0 × E] − [Γ_i]` and `weilIm = [Δ] − [E × 0] − [0 × E]`**. So at this boundary point the limit
   of the fourfold's Weil classes is a Tate class (`v⁺ ∧ e₁⁺`, from `Gr₀` and `Gr₂`) times the four curves' Weil classes
   on the boundary surface.
2. **The `K`-plane pinch** (`v₁ = e₁ + e₃`, `v₂ = e₂ + e₄`, totally isotropic; maximal): `Im N = ker N`, `Gr₁ = 0`
   (stratum `A₀`); the Weil classes are invariant of weight 4, and `Gr₄ = Λ²Gr₀ ⊗ Λ²Gr₂` is purely of Tate type.
3. **Control:** the Siegel pinch of the last factor (`N e₈ = e₄`, the degeneration behind Φ for a general ppav) is not
   `K`-linear and moves the Weil classes. θ survives all three.

Away from the base point (`[hand]`, `[source, S]`): at any `K`-line boundary point the limit is a Tate class times a Weil
class of a Weil-type abelian surface; on a surface the Weil classes are of type `(1, 1)` and hence divisor classes
(Lefschetz (1, 1)). So on the boundary the Weil classes become algebraic "for free", by Lefschetz in dimension 2.

**What this does not do; what is open.**
- **It proves nothing about the interior.** Algebraic classes specialise to the boundary; boundary algebraicity does not
  lift. The Hodge conjecture for abelian fourfolds, the Weil classes of this family included, is **Markman's theorem**
  (arXiv:2502.03415, Cor. 1.6.1, `[source, P]`, stage 0(b)), by secant sheaves on abelian surfaces and a degeneration
  that stays inside the Weil locus of `A₆` (`[source, P]`, the source check made before the batch), not the boundary. For this discriminant-1
  family it was known earlier: Schoen (1988, `K = ℚ(μ₃)`; 1998) and van Geemen (1996, theta functions, `K = ℚ(i)`)
  (`[source, S]`, stage 0(b) item 4). This stage only places the classes on the boundary picture.
- **Open (not checked here):** (i) that a Mumford degeneration of S43's family with exactly this monodromy exists (we
  work with nilpotent orbits, which model the limit; the degenerating family itself is not constructed);
  (ii) the polarisation of the limit MHS (only the mixed-Hodge dimension conditions are checked);
  (iii) Brosnan's statement that families of Weil fourfolds always meet the boundary (arXiv:2609.14169; carried from
  the brief of S46, `[memory]`, not re-read).

**Worked example.** `N` sends `e_j` to `−i·H(v, e_j)·v`. With `H(v, e₁) = H(e₁, e₁) = 1` and `H(v, e₃) = −1`:
`N e₁ = −iv = −M(e₁ + e₃) = −(e₅ − e₇)` and `N e₃ = iv = e₅ − e₇`. `N` kills `e₂, e₄` and their `M`-images. On `Λ⁴` the
weights run 2 to 6 with dimensions `6, 16, 26, 16, 6`. The Weil class sits in `Gr₄` as
`v⁺ ∧ (e₂⁺ ∧ e₄⁺) ∧ e₁⁺`: one vanishing cycle `v`, one dual cycle `e₁`, and the surface `⟨e₂, e₄⟩` in between.

*Physical reading (an analogy).* The Weil class is a `K`-determinant, a charge of the `U(1)` that `K^×` generates:
`K`-stable degenerations conserve it, as a symmetry-preserving deformation conserves a charge. At a `K`-line cusp the
charge is carried by the surviving surface, and at the deepest cusp by the torus alone.

**Motif.** Boundary row: the Weil classes survive exactly the `K`-stable pinches, landing on `A₂` (a `U(1, 1)` locus),
where they become the four curves' Weil classes times a Tate class, and on `A₀`, where they are purely Tate.
"Up to 3 / at 4": the Weil classes live in dimension 4 (signature `(2, 2)`), and their boundary shadow lives in
dimension 2, on the four curves. Four curves: `[E × 0] + [0 × E] − [Γ_i]` and `[Δ] − [E × 0] − [0 × E]`, the S43 Weil
classes, are what a fourfold Weil class becomes at the boundary.

## Stage 8: the categorical package (26 Nov 2026)

**Definitions.**
- A *monoid* is a set with an associative operation and a unit; a *monoid morphism* preserves both. Even unimodular
  lattices up to isometry form a commutative monoid under the orthogonal sum `⊕` (unit: the zero lattice).
- An *inverse system* is a sequence of objects with maps going down, `⋯ → X_{m+1} → X_m → ⋯ → X_0`. Its *inverse
  limit* `lim X_m` is the set of compatible sequences `(x_m)` (each `x_{m+1}` maps to `x_m`), with projections to each
  `X_m`. A *cone* over the system from an object `V` is a family of maps `V → X_m` compatible with the maps down; the
  *universal property* says a cone is the same thing as one map `V → lim X_m`.
- An *exact sequence* `0 → A → B → C` says `A → B` is injective with image the kernel of `B → C`.
- The *Siegel Eisenstein series* `E_k^{(g)}` (weight `k`, degree `g`, level 1; convergent for `k > g + 1`) has constant
  term 1 and satisfies `ΦE_k^{(g)} = E_k^{(g−1)}` (stage 0(b) item 2, `[source, S]`). The *mass* of a genus of lattices
  is `∑ 1/|Aut L|` over its classes. *Siegel–Weil* (Siegel's Hauptsatz, `[source, S]`): for `k > g + 1` the mass-weighted
  average of the theta series of a genus is the Eisenstein series.

**Result 1: the inverse limit and the theta cone** `[Lean]`, `tau-track/TauTrack/Siegel/SiegelPhiTower.lean`.
- `tower`: degree `m` realised by a type family with `tower (m + 1) = tower m ⊕ Fin 1` *by definition*, so Φ applies to
  degree `m + 1` directly. This removes the obstacle recorded in stage 2 (no transport along `Fin (m + 1) ≃ Fin m ⊕ Fin 1`
  is needed for the limit).
- `towerLimit k`: **the inverse limit `lim_m M_k^{(m)}` of Φ**, as the submodule of families `(F_m)` with
  `ΦF_{m+1} = F_m`; `towerLimit.proj`, `towerLimit.lift`, `towerLimit.proj_lift`, `towerLimit.lift_unique`: **its
  universal property** (a compatible family of linear maps `V → M_k^{(m)}` is exactly one linear map
  `V → lim M_k^{(m)}`).
- `thetaLimit`: **the theta cone**. An even unimodular lattice of rank `2w` gives one element `(Θ_L^{(m)})_m` of
  `towerLimit w`. Together with `siegelTheta_orthSum` (`Θ_{L⊕M} = Θ_L Θ_M` in every degree, `[Lean]`) this is the
  categorical statement: **the theta maps form a cone from the monoid of lattices to the inverse system of graded rings
  of Siegel modular forms**, equivalently one multiplicative map into the inverse limit, degree by degree.
- `ker_phiₗ`: **`0 → S_k^{(n+1)} → M_k^{(n+1)} →Φ M_k^{(n)}` is exact.**
- **The genus of birth, for any two lattices of the same rank**: `phi_thetaDiff`; `isCusp_thetaDiff_iff` (the
  difference in degree `n + 1` is a cusp form iff the theta series agree in degree `n`); `theta_eq_of_theta_eq_succ`
  and `thetaLimit_eq_of_le` (agreement passes down the tower, so the degrees of agreement are an initial segment
  `{0, …, g − 1}`); `isCusp_thetaLimit_sub_succ` (at the first degree of difference the difference is a non-zero cusp
  form). Stage 3's theorems for `J` are the instance `(E₈ ⊕ E₈, D₁₆⁺)`, with genus of birth 4 (`[script]`, stage 3).

**Result 2: the Siegel–Weil split** `[script]`, `scripts/numerics/siegel_weil_mass.py` (exact, 2 s, exit 0), with the
mass formula and Siegel–Weil as `[source, S]`:
- The genus of rank-16 even unimodular lattices has two classes, `E₈ ⊕ E₈` (`|Aut| = 2|W(E₈)|²`) and `D₁₆⁺`
  (`|Aut| = 2¹⁵·16!`), and its mass is **`691/277667181515243520000`**: the mass formula's product of Bernoulli numbers
  equals the sum of the two reciprocals exactly, and the numerator is Ramanujan's prime, from `B₁₂ = −691/2730`.
- The Siegel–Weil weights are **`w₁ = 286/691`** (for `E₈ ⊕ E₈`) and **`w₂ = 405/691`** (for `D₁₆⁺`). For `g ≤ 6` (weight
  `8 > g + 1`), `E₈^{(g)} = w₁Θ_{E₈⊕E₈} + w₂Θ_{D₁₆⁺}`, so
  **`Θ_{E₈⊕E₈} = E₈^{(g)} + (405/691)·J`, `Θ_{D₁₆⁺} = E₈^{(g)} − (286/691)·J`**: each theta series is its Eisenstein part
  plus a multiple of the Schottky form, its cuspidal part. In degrees `≤ 3`, `J = 0` and both theta series *are* the
  Eisenstein series; in degree 4 the cuspidal part is born. The split is compatible with Φ (`ΦE = E` `[source, S]`,
  `ΦΘ = Θ` `[Lean]`, `ΦJ = J` one degree down `[Lean]`), so it is a split of cones: an Eisenstein cone and a cusp
  form born at 4.
- At the six degree-4 root Gram matrices of stage 3 the Eisenstein coefficients have **denominator exactly 691**, for
  example `a_E(D₄) = 2924812800/691`, while the theta coefficients are integers and `a_J ∈ 5160960ℤ`, `5160960 = 2¹⁰·7!`.
  So `691·E₈^{(4)} ≡ −405·J (mod 691)` coefficientwise: a congruence between an Eisenstein series and the Ikeda lift of
  `Δ`, of the shape of Ramanujan's `τ(n) ≡ σ₁₁(n) (mod 691)` (`[hand]` from the identity; congruences of this kind for
  Ikeda lifts are studied by Katsurada and Mizumoto, `[memory]`, not checked).

**The categorical entries from a parallel line of work** (proposed on 26 Nov 2026, held back until the
author agreed): written at the author's direction (26 Nov 2026, after the batch) as `docs/DICTIONARY.md` §9, six entries, with one
precision added: Mellin is a linear bridge between the Cauchy and Dirichlet rings, not a ring map.

**Worked example.** For `(E₈ ⊕ E₈, D₁₆⁺)`: `thetaLimit_eq_of_le` turns `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}` (Witt, Igusa, Kneser) into
agreement in degrees 0, 1, 2, 3; `isCusp_thetaLimit_sub_succ` makes the degree-4 difference `J⁽⁴⁾` a cusp form; its
coefficient at the `D₄` Gram matrix is `5160960`. Siegel–Weil: `a_E(D₄) = (286·7257600 + 405·2096640)/691 =
2924812800/691`, and `a_E + (405/691)·5160960 = 5015001600/691 = 7257600`, the count for `E₈ ⊕ E₈`.

*Physical reading (an analogy).* The theta series of a lattice is the partition function of a free boson compactified on
the torus `ℝ¹⁶/L` (S44). Siegel–Weil is an ensemble average: averaging the two partition functions with weights
`1/|Aut|` gives the Eisenstein series, the "universal" part. This is the reading used in averaged holography (Maloney–
Witten; Afkhami-Jeddi–Cohn–Hartman–Tajdini, 2020, `[memory]`). The Schottky form is what distinguishes the two members of
the ensemble, and it is first seen at genus 4.

**Motif.** "Up to 3 / at 4" in the categorical form: the theta cones of `E₈ ⊕ E₈` and `D₁₆⁺` agree on the initial segment
`{0, 1, 2, 3}` of the tower and separate at 4, where the difference is the cuspidal part of the Siegel–Weil split.
Boundary row: Φ is the map of the inverse system, its kernel the cusp forms. Four curves: the cone sees the block side
(`Θ(diag(Z₁, Z₂)) = Θ(Z₁)Θ(Z₂)`, the split); the cross terms `Δ`, `Γ_i` are invisible to every theta series.

## Stage 9: the package (26 Nov 2026)

- `docs/batches/S46-package.md`: the self-contained account of S43–S46 around the boundary of `A_g`, every claim graded, theorem
  and date first: the setting and the two facts; the split and the pinch and their Fourier duality; genus 1 (the
  cusp, the node, Kronecker's constant `−π log det′Δ`, the reflection lines, the Morse–Smale picture); Φ as an inverse
  system and theta as a cone; `J` as the first cusp form of the tower, one Ikeda lift from `Δ`, with its Siegel–Weil
  split; the minimal class and the ladder; the four curves under pinches and the split as a reflection locus; the
  obstruction at 4 and the blindness of Φ; Weil classes at the boundary; the motif table; what is proved by whom; open
  items; pointers to S41, S42.
- `docs/DICTIONARY.md` §8: Satake compactification, cusp form, Klingen Eisenstein series, Ikeda lift, minimal class,
  Matsusaka–Ran criterion, integral Hodge conjecture, regular and cographic matroid, limiting mixed Hodge structure,
  Hodge locus, inverse limit and cone.
- `docs/PROOF-OUTLINES.md`: outlines for every Lean stage (1(a), 1(b), 1(c), 1(c′), 2, 3, 4, 5, 6(b) twice, 7(a), 8).
- `docs/ROADMAP.md` row S46: done, with the summary and pointers.
- Verification at the close: `lake build` passes (only the Palomar `Challenge.lean` files carry `sorry`, by design); the
  seven S46 scripts rerun and exit 0.
- To be decided by the author: the categorical entries from the parallel line of work (not written).
