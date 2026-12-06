# S45 progress: the systole of a torus as a Morse function on M₁ (S44 addendum)

Started 25 Nov 2026 at the author's direction. The author's idea: the Hessian can be used to exhibit
singularities, both as nodes of curves and as orbifold points.

**Carried from S43 (the author's emphasis): "Four curves give everything."** In S45 it sits on the boundary:
a *separating* pinch of a genus-g curve lands on a product of lower-genus Jacobians, and products of elliptic
curves are the deepest such points, where S44 stage 3 proved the Schottky form vanishes. Genus 1 has only the
*non-separating* pinch, which runs to the cusp; S45 studies that case completely.

**The split** (the author, 25 Nov 2026, late; full text at the top of `S43-progress.md` and
`S44-progress.md`). On a direct sum `A ⊕ B`:
- theta sees only the diagonal blocks;
- Hodge classes live in the cross terms `Hom(A, B)`;
- the coupling `Z₁₂` joins the two.

**Its S45 face is Chen's product rule.** On a boundary stratum `∏ M_i`, reached through separating nodes, a point
is `sys_T`-critical iff each factor is critical, and the indices add (stage 0(b), `[source, S]`). The smoothed
systole, like theta, sees only the blocks.

Stage 5 relates the separating pinch to it. Block sums are where separating nodes land, and
`J(A ⊕ B) = J(A)·Θ_{D₁₆⁺}(B)` when `B` has genus `≤ 3`: `[hand]`, Lean planned for 5(b). The converse, that a
block of genus `≥ 4` keeps `J ≠ 0`, is numerical at random points only. The non-separating pinch runs to the
cusp (the Φ operator).

**Motif line.** "Up to 3 / at 4" does not apply in genus 1. S45 fills the "boundary" row of S44's table: the
pinching that produces products and the cusp, seen in its simplest case.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib, TauCeti) | done 25 Nov 2026 | `bee0fea` |
| 0(b) | Sources read and graded | done 25 Nov 2026 | `a0deb10` |
| 1 | `sys = 1/Im τ` on the fundamental domain; invariance (Lean) | done 25 Nov 2026 | `f0a0289` |
| 2 | The maximum at ρ, `γ₂ = 2/√3` (Lean) | done 25 Nov 2026 | `db0caf4` |
| 3 | The saddle at i (Lean + script) | done 25 Nov 2026 | `ab8606c` |
| 4 | No other critical points (Lean + script) | done 25 Nov 2026 | `780cf98` |
| 5(a) | The squeeze in genus 1: `sys → 0`, the q-formula, the Tate curve's node (Lean + script) | done 25 Nov 2026 | `1bfd57f` |
| 5(b) | Higher genus: block sums (the split), the hexagonal torus, the Φ operator (Lean + script) | done 25 Nov 2026 | `e866cac` |
| 6 | Genus 2 and beyond (statements; genus-1 Nielsen realisation in Lean) | done 25 Nov 2026 | `ef7e60c` |
| 7 | Dictionary (11 entries, `DICTIONARY.md` §7) and outlines; ROADMAP row S45 done | done 25 Nov 2026 | `2d29daf` |
| 8 | The Epstein zeta function as the smooth systole: 8(a) sources and library, 8(b) Lean (`Systole/Epstein.lean`), 8(c) script (`systole_epstein.py`), 8(d) synthesis | done 25 Nov 2026 (at the author's direction) | see git log |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| The systole `sys τ = inf_{(m,n) ≠ 0} |m + nτ|²/Im τ` | `sys`, `lengthSq` | `TauTrack/Systole/Basic.lean` | definition |
| Invariance under `SL(2, ℤ)` (a function on `M₁`) | `lengthSq_smul`, `sys_smul` | same | `[Lean]` |
| `|m + nτ|² ≥ 1` on `𝒟` for `(m, n) ≠ 0` | `one_le_sq_sub_abs_mul_add_sq`, `one_le_normSq_of_mem_fd` | same | `[Lean]` |
| `sys τ = 1/Im τ` on `𝒟`; `sys τ = 1/Im (g • τ)` with `g • τ ∈ 𝒟`; `sys > 0` | `sys_eq_inv_im_of_mem_fd`, `sys_eq_inv_im_smul`, `sys_pos` | same | `[Lean]` |
| `sys (t i) = 1/t` for `t ≥ 1`; `sys (2i) = 1/2` | `sys_mkI`, `sys_two_I` | same | `[Lean]` |
| `sys ≤ 2/√3`, equality exactly on the orbit of ρ | `sys_le_two_div_sqrt_three`, `sys_rho`, `sys_eq_two_div_sqrt_three_iff` | `TauTrack/Systole/Maximum.lean` | `[Lean]` |
| The systole is attained, by `(d, c)` | `exists_lengthSq_eq_sys` | same | `[Lean]` |
| Hermite's `γ₂ = 2/√3` for real binary forms, sharp at `m² − mn + n²` | `hermite_two`, `hexagonal_form_sharp` | same | `[Lean]` |
| `sys ρ = 1/covolume` of TauCeti's hexagonal lattice | `sys_rho_eq_inv_covolume_hexagonal` | same | `[Lean]` |
| `sys (t i) = min t (1/t)`; `sys (i eˢ) = e^{−|s|}`; `sys (tanh s + i sech s) = cosh s` in `𝒟` | `sys_mkI_eq_min`, `sys_up`, `sys_arc` | `TauTrack/Systole/Saddle.lean` | `[Lean]` |
| i is neither a local maximum nor a local minimum; ρ is a local maximum | `not_isLocalMax_sys_I`, `not_isLocalMin_sys_I`, `isLocalMax_sys_rho` | same | `[Lean]` |
| Ties: `±1, ±i` at i; `±1, ±ρ, ±(1 + ρ)` at ρ; `±1` in the interior of `𝒟`; `±1, ±τ` on the open arc | `lengthSq_I_eq_one_iff`, `lengthSq_rho_eq_iff`, `normSq_eq_one_of_mem_fdo`, `normSq_eq_one_of_arc` | same | `[Lean]` |
| `Hess ℓ = ℓ·g`; tying gradients, rank 1 at i and 2 at ρ; both geodesics at distance `|s|` from i | `systole_saddle.py` | `scripts/numerics/` | `[script]` |
| No local minimum anywhere; local maximum exactly on the orbit of ρ; extrema are `SL(2, ℤ)`-invariant | `not_isLocalMin_sys`, `isLocalMax_sys_iff`, `frequently_lt_sys`, `isLocalMax_smul_iff`, `isLocalMin_smul_iff` | `TauTrack/Systole/Extrema.lean` | `[Lean]` |
| Regular everywhere except i (saddle) and ρ (max) upstairs; on the modular curve i is regular; orbifold count `5/6`, coarse count `2` | `systole_critical.py` | `scripts/numerics/` | `[script]` |
| `sys ≤ 1/Im`; `sys → 0` at the cusp (`atImInfty`) and along `i eˢ`; small systole iff near the cusp; `sys = 2π/log(1/|q|)` on `𝒟` | `sys_le_inv_im`, `tendsto_sys_atImInfty`, `tendsto_sys_up`, `sys_lt_iff`, `sys_eq_neg_two_pi_div_log_norm_q` | `TauTrack/Systole/Squeeze.lean` | `[Lean]` |
| Tate curve: discriminant `= Δ(q)`, order 1 at `q = 0`; the `q = 0` fibre `y² + xy = x³` has one node, found by its Hessian; monodromy = transvection about the pinched cycle | `systole_squeeze.py` | `scripts/numerics/` | `[script]` |
| The split: `J(diag(Z₁, Z₂)) = J(Z₁)·Θ_B(Z₂)` when `J(Z₂) = 0`; `J/Θ_A²` unchanged; `J(diag(Z₁, τ)) = J(Z₁)·E₄(τ)²` in every genus | `schottkyForm_fromBlocks_of_eq_zero_right`, `_left`, `schottkyForm_div_fromBlocks`, `schottkyForm_E8_D16_fromBlocks_one`, `schottkyForm_E8_D16_div_fromBlocks_one` | `TauTrack/Schottky/BlockSplit.lean` | `[Lean]` |
| The hexagonal torus kills it: `J(diag(Z₁, ρ)) = 0 = Θ_{E₈}(diag(Z₁, ρ))` for every Siegel `Z₁` | `schottkyForm_E8_D16_fromBlocks_rho`, `siegelTheta_E8_fromBlocks_rho` | same | `[Lean]` |
| Block sums in genus 4, 5; `A × E_ρ`; the Φ pinch: `J/f₄² ∼ e^{−2πt}`, `f₄ →` its genus-3 value | `systole_split.py` | `scripts/numerics/` | `[script]` |
| Nielsen realisation in genus 1: `ℓ₁ + ℓ_τ ≥ 2` with equality only at i; `ℓ₁ + ℓ_τ + ℓ_{1+τ} ≥ 2√3` with equality only at ρ | `sumS_eq_two_iff`, `two_le_sumS`, `sumST_eq_iff`, `two_sqrt_three_le_sumST` | `TauTrack/Systole/Convexity.lean` | `[Lean]` |
| Jenni's value; Bolza octagon area; 48 automorphisms of `y² = x⁵ − x`; orbit sums convex, invariant, minimised at i and ρ | `systole_genus2.py` | `scripts/numerics/` | `[script]` |
| The Epstein zeta function of the torus is the corpus's `E*`: `E*(τ, s) = ∑_p ℓ_p(τ)^{−s}` | `epsteinTerm_eq_lengthSq_rpow`, `realEisenstein_eq_tsum_lengthSq` | `TauTrack/Systole/Epstein.lean` | `[Lean]` |
| The soft minimum: `sys^{−s} ≤ E*(s) ≤ sys^{2−s}E*(2)` (`s ≥ 2`), so `E*(τ, s)^{−1/s} → sys(τ)` | `sys_rpow_neg_le_realEisenstein`, `realEisenstein_le`, `tendsto_realEisenstein_rpow_neg_inv` | same | `[Lean]` |
| The tie count: `sys^s E*(s) →` the number of shortest vectors; 6 at ρ, 4 at i | `tendsto_sys_rpow_mul_realEisenstein`, `_rho`, `_I` | same | `[Lean]` |
| Forced critical points: `E*(·, s)` has zero derivative at i and ρ for every `s > 1` (stabilisers act by `−1` and by a rotation of order 3) | `fderiv_eq_zero_of_comp_eq`, `exists_hasFDerivAt_realEisenstein`, `fderiv_realEisenstein_I`, `fderiv_realEisenstein_rho` | same | `[Lean]` |
| `|∇ℓ|² = ℓ²`, `Δℓ = 2ℓ`, `Δℓ^{−s} = s(s − 1)ℓ^{−s}` exactly; Hessian of `Z` at ρ scalar `= ½s(s − 1)Z·g`, a saddle at i, no other critical point on a grid; Kronecker's limit formula; `y⁶|Δ|` maximal at ρ; `Δ_zΘ = ∂_t(t²∂_tΘ)`; Riemann's split | `systole_epstein.py` | `scripts/numerics/` | `[script]` |

## Open problems

- **Not formalised** (graded `[script]` or `[source]` in the stages): topological regularity away from i and ρ (the
  sign-change counts of stage 4 are numerical; Lean proves the extremum classification only); Akrout's theorem; the
  Tate curve and its node; the Φ operator and `ΦJ = 0`; the Hessian `Hess ℓ = ℓ·g`.
- **Numerical only:** the converse of the split (a block of genus `≥ 4` keeps `J ≠ 0`), at random period matrices;
  genus-6 block sums (from a parallel line of work, unasserted).
- **Open in the literature:** the maximal systole in genus 3 (Schmutz Schaller's conjecture `cosh(sys/2) ≤ 2 + √3`,
  Parlier `[source, S]`), and in every genus `≥ 3`.
- **From the split** (flagged by the author, strings recorded in `S43-progress.md`): the order to which `J` switches on in
  the coupling `Z₁₂` at a product point, a candidate source for S44's second-order vanishing at hyperelliptic Jacobians.
- **Stage 8, not formalised:** the Hessian of `E*` at ρ (scalar by the order-3 symmetry; needs the second-order chain
  rule, with the bounds on `P`, `R` of `EisensteinLaplace.lean` as input); Rankin's theorem (global minimum at ρ);
  Kronecker's limit formula (S27(d), not started; `[script]` and `[source, S]` here); the term-wise identity in
  TauCeti's convention for complex `s` (S27 has it for real `s` and for the whole series, so it was not repeated).
- **Stage 8, open in the sources found:** that ρ and i are the only critical points of `Z(·, s)` for `0 < s ≤ 1`
  (Bétermin 2018 covers `s > 1`; no source found below).

## Stage 0(a): library scan (25 Nov 2026)

**Definitions used in this stage.**
- *Lattice of a torus.* For `τ` in the upper half-plane ℍ (`Im τ > 0`), `Λ_τ = ℤ + ℤτ ⊂ ℂ`. The torus
  `ℂ/Λ_τ` has area `Im τ` (the area of the parallelogram on `1` and `τ`).
- *Systole function.* `sys(τ) = min_{(m, n) ≠ (0, 0)} |m + nτ|² / Im τ`: the squared length of the shortest
  closed geodesic on `ℂ/Λ_τ` rescaled to area 1. Equivalently, the minimum of the binary quadratic form
  `Q_τ(m, n) = (m² + 2mn Re τ + n²|τ|²)/Im τ`, whose Gram matrix `[[1, Re τ], [Re τ, |τ|²]]/Im τ` has
  determinant `(|τ|² − (Re τ)²)/(Im τ)² = 1`. So `sys` is the minimum of a determinant-1 form, and its largest
  value is Hermite's constant `γ₂`.
- *Hessian.* At a critical point of a twice-differentiable `f`, the matrix of second partial derivatives.
  *Non-degenerate*: its determinant is non-zero. *Morse index*: the number of negative eigenvalues.
- *Node* (ordinary double point). A point where a curve looks locally like `xy = 0`: two smooth branches crossing
  transversally.

**Library versions.** TauCeti `522d48f5c`; Mathlib `31ce06eaad` (toolchain `v4.37.0-rc1`).

**Found** (each statement read in the source; `ls` before every grep; no truncated greps).

| Need | Declaration(s) | File | Use |
|---|---|---|---|
| Fundamental domain | `ModularGroup.fd` (`𝒟 = {1 ≤ |z|², |Re z| ≤ 1/2}`), `fdo`, `exists_smul_mem_fd`, `ρ_mem_fd`, `I_mem_fd`, `eq_smul_self_of_mem_fdo_mem_fdo`, `im_smul_eq_div_normSq` | Mathlib `NumberTheory/Modular.lean` | stage 1 |
| The height bound on `𝒟` | `three_le_four_mul_im_sq_of_mem_fd` (`3 ≤ 4 (Im τ)²`), `three_lt_four_mul_im_sq_of_mem_fdo`, `abs_two_mul_re_lt_one_of_mem_fdo` | same | stage 2 |
| Half-open domain with the corners | `ModularGroup.fdHalfOpen` (one of each boundary pair identified by `T` or `S`; keeps i and ρ), `isFundamentalDomain_fdo`, `volume_fd = π/3` | TauCeti `NumberTheory/Modular.lean` | stages 1, 4 |
| The orbifold points | `S` fixes i, `ST` fixes ρ, automorphy factors i and `ρ + 1` (primitive 4th and 6th roots of unity); `apply_I_eq_zero_of_not_dvd`, `apply_ρ_eq_zero_of_not_dvd` | TauCeti `NumberTheory/ModularForms/EllipticPoints.lean` | stage 3, dictionary |
| Shortest vectors, ties | `ZLattice.IsShortestPair`, `IsShortestPair.span_eq` (in the plane every shortest pair is a ℤ-basis: Lagrange–Gauss reduction), `finite_setOf_isShortestPair` (all ties kept, finitely many), `successiveMin_zero`, `successiveMin_one` | TauCeti `Algebra/Module/ZLattice/ShortestPair.lean` | stages 1, 3 |
| Area of a lattice in ℂ | `ZLattice.covolume_eq_abs_im` (basis `a, b`: `|Im(ā b)|`), `covolume_complex_smul` | TauCeti `Algebra/Module/ZLattice/Complex.lean` | stage 1 (normalisation) |
| Hexagonal lattice | `Hexagonal.lattice`, `covolume_lattice = √3/2`, `four_div_three_le_norm_sq`, `isLeast_norm_sq_dual` (dual minimum `4/3`) | TauCeti `Algebra/Module/ZLattice/Hexagonal.lean` | stage 2 |
| Hermite's inequality | `LinearMap.BilinForm.exists_ne_zero_three_pow_mul_pow_le_four_pow_mul_det` (**integral** symmetric positive definite forms only: some `x ≠ 0` with `3^C(n,2) B(x,x)ⁿ ≤ 4^C(n,2) det B`); `IsPosDef.minimum_le_rpow_mul_determinant_rpow`; `minimum_typeARootLattice_two_eq_rpow_mul_determinant_rpow` (`A₂` is sharp in rank 2) | TauCeti `LinearAlgebra/BilinearForm/Hermite.lean`, `IntegralLattice/PosDef/Hermite.lean`, `RootLattice/TypeA/Hermite.lean` | stage 2 (link, not the proof: `Q_τ` is real) |
| Reduced bases | `IsMinkowskiReduced`, `two_mul_abs_integralForm_le` (`2|β(bᵢ, bⱼ)| ≤ β(bᵢ, bᵢ)`), `monotone_integralNorm` | TauCeti `IntegralLattice/PosDef/Reduction.lean` | the integral form of `|Re τ| ≤ 1/2`, `|τ| ≥ 1` |
| Smooth Morse theory | `IsNondegenerateCriticalPoint.exists_morse_chart_of_contDiffOn` (Morse lemma), `morseIndex`; the chart-independent critical Hessian on a manifold; `morseIndex_le_complexFinrank_of_add_comp_posDef` | TauCeti `Analysis/Calculus/Morse/` (≈70 files), `Geometry/Manifold/Morse/` (≈60 files, `Hessian.lean`, `ComplexIndex.lean`) | stage 6, the contrast in stage 3 |
| **Hessian criterion for nodes** | `mem_maximalIdeal_sq_and_isUnit_det_hessian_of_formallyUnramified` (at a node `f ∈ 𝔪²` and `det Hess f` is a unit), `isUnit_det_hessian_iff_isUnit_discrim` (`f = as² + bst + ct²`: `b² − 4ac` a unit), `exists_etale_nodeAlgebra_hom_of_critical` (critical with non-degenerate Hessian ⇒ étale locally `uv = h`), `exists_etale_nodeAlgebra_hom_of_isDiscreteValuationRing` (over a DVR: `uv` or `uv − πⁿ`), `NodeAlgebra.flat_spec` | TauCeti `RingTheory/Node/Hessian.lean`, `CriticalChart.lean`, `PlaneCurve.lean`, `LocalNormalForm.lean`; `AlgebraicGeometry/Curves/Node/Basic.lean` (Stacks Tag 0C58) | stage 5, dictionary |
| Nodal curves, more | `NodalGluing`, `DualGraph`, `StableReduction`, `Normalization`, `Blowup` | TauCeti `AlgebraicGeometry/Curves/` | stage 5, 6 (statements) |
| Systole *of a surface* | `exists_pos_le_dist_smul_of_two_lt_abs_trace` (cofinite Γ: positive systole), elliptic separation, finitely many elliptic orbits; Γ(N): `four_mul_log_div_two_le_dist_smul_of_mem_Gamma` | TauCeti `Analysis/Complex/Fuchsian/Systole.lean`, `Elliptic/`, `CongruenceSubgroups/Systole.lean` | the "other systole" of the brief of S45 |
| Klein quartic | (genus 3, 168 automorphisms) | TauCeti `FieldTheory/FunctionField/PlaneCurve/KleinQuartic.lean` | stage 6 (statement) |
| Morse polynomials | Galois group `Sₙ` for polynomials whose roots collide at most once modulo each maximal ideal | Mathlib `RingTheory/Polynomial/Morse.lean` | a parallel, see below |

**Absent** (searched, none found):
- topological Morse theory, which is needed for a minimum of smooth functions such as `sys` (no "topologically
  Morse", no Clarke-type generalised gradients);
- eutactic and perfect forms, Voronoi's reduction theory, and Hermite's constant as a named real constant;
- Teichmüller space (all 97 "Teichm" hits are Teichmüller *lifts* in Witt vectors and perfectoid rings), the
  Weil–Petersson metric, Nielsen realisation (the "Nielsen" hits are Nielsen–Schreier and Nielsen
  transformations of free groups);
- the Deligne–Mumford compactification as a moduli space, the Bolza surface (Mathlib's "Bolza" hits are
  Bolzano–Weierstrass), and the j-function on ℍ (Mathlib's j is the algebraic j-invariant of a Weierstrass
  curve);
- a formal Picard–Lefschetz formula (TauCeti cites Seidel and Pham in docstrings only).

**What this means for the plan.**
- *Stages 1–3* need no new infrastructure. Mathlib's `fd` lemmas plus `nlinarith` give stage 1's inequality.
  `three_le_four_mul_im_sq_of_mem_fd` is stage 2's bound on `𝒟`. Equality forces `|τ| = 1` and
  `|Re τ| = 1/2`, so the equality cases are ρ and `ρ + 1`.
- *Stage 2, second route closed.* Hermite's inequality in TauCeti is for integral forms, and `Q_τ` has real
  coefficients, so the `𝒟` route is the proof. The link to TauCeti's `A₂` and hexagonal lattices is the
  example. `Q_ρ(m, n) = (2/√3)(m² − mn + n²)`, so multiplying by `√3/2` gives the integral form `m² − mn + n²`;
  doubling that gives Gram matrix `[[2, −1], [−1, 2]]`, the root lattice `A₂` (minimum 2, determinant 3).
- *Stage 3* uses explicit vectors for the ties. `IsShortestPair` explains why a tie of two shortest vectors at
  i is a ℤ-basis.
- *Stage 5* now has a formal anchor for the author's idea. The algebraic statement "a critical point with
  non-degenerate Hessian is a node" is in TauCeti, and over a discrete valuation ring the local model is
  `uv = πⁿ`: smooth curves pinching to a node as `π → 0`. For the torus that parameter is `q = e^{2πiτ} → 0`
  at the cusp, the Tate curve [memory, to source in 0(b)].
- *Stage 6* stays statements only: none of Teichmüller space, Weil–Petersson or DM is in the libraries
  (searches below).

**A parallel found in passing** [memory, to source in 0(b)]. Mathlib's "Morse polynomial" is the
zero-dimensional case of the same picture. For `f(x) − t` over `ℂ(t)`, each critical value of `f` where only
two roots collide (a node of the zero-dimensional fibre) contributes a *transposition* to the monodromy: the
two colliding roots swap, which is Picard–Lefschetz in dimension 0. Transpositions that generate a transitive
group generate `Sₙ`. Mathlib's arithmetic definition ("at most one collision modulo each maximal ideal") is the
same condition read prime by prime.

**Searches** (from `tau-track/.lake/packages`).
- `grep -rli` across `mathlib/Mathlib` and `TauCeti/TauCeti` for each of: hermite; `exists_ne_zero_three_pow…`;
  Morse; eutactic; perfect form; systole; Teichm; Weil–Petersson; Deligne–Mumford / stable curve / nodal;
  Nielsen; vanishing cycle / Picard–Lefschetz; Morse lemma; binary quadratic / reduced form; elliptic point /
  stabilizer of ρ; Bolza / Klein quartic; j-invariant; topological Morse / Clarke.
- `ls` of `ZLattice/`, `IntegralLattice/PosDef/`, `RootLattice/TypeA/`, `Analysis/Calculus/Morse/`,
  `Geometry/Manifold/Morse/`, `RingTheory/Node/`, `AlgebraicGeometry/Curves/Node/`.
- Hits grouped by directory and read through module docstrings and declaration lists.

## Stage 0(b): sources read and graded (25 Nov 2026)

**Definitions used in this stage.**
- *Grades.* `[source, P]`: the statement was read in the source itself. `[source, S]`: read in a paper or
  reference that cites the source (named), not in the source. `[memory]`: not yet checked. `[hand]`: a
  computation done here, to be checked by Lean or a script in a later stage.
- *Topological Morse function* (Morse 1959). Let `f : M → ℝ` be continuous on an n-manifold. A point is
  *regular* if, in some continuous chart around it, `f` is a coordinate function, and *critical* otherwise. A
  critical point is *non-degenerate* if, in some continuous chart, `f − f(x) = x₁² + ⋯ + x_r² − x_{r+1}² − ⋯ − x_n²`.
  Its *index* is `n − r`, the number of directions in which `f` decreases. `f` is *topologically Morse* if every
  critical point is non-degenerate. This is the smooth definition with "smooth chart" weakened to "continuous
  chart", so corners are allowed.
- *Eutactic point.* At `X`, let `S(X)` be the set of shortest curves and `∇ℓ_γ` the gradients of their lengths.
  `X` is eutactic if 0 lies in the interior of the convex hull of `{∇ℓ_γ : γ ∈ S(X)}`, taken inside their span.
  Its *rank* is the dimension of that span.
- *Perfect, eutactic, extreme* (for lattices). A lattice is *perfect* if its minimal vectors determine its
  quadratic form (one form only takes value `min` on all of them). It is *eutactic* if the form is a positive
  combination of the squares `⟨v, ·⟩²` over its minimal vectors `v`. It is *extreme* if it is a local maximum
  of Hermite's invariant `min/det^{1/n}`.

**The sources.**

| Claim used in S45 | Source | Grade |
|---|---|---|
| Definition of a topologically non-degenerate function | M. Morse, *Topologically non-degenerate functions on a compact n-manifold M*, J. Analyse Math. 7 (1959) 189–208 | `[source, S]` (Chen 2309.05801, Def. 2.3 and ref. [14]) |
| The systole is topologically Morse on Teichmüller space and on every `M_{g,n}`. `X` is critical iff eutactic, and then its index is `rank{∇ℓ_γ : γ ∈ S(X)}` | H. Akrout, *Singularités topologiques des systoles généralisées*, Topology 42(2) (2003) 291–308 | `[source, S]` (Chen, Thm 2.4; Parlier 0912.1540, Thm 4.1) |
| **Akrout's hypothesis: a minimum of finitely many functions with positive definite Hessians.** A Morse point of index r is a eutactic point of rank r. The systole qualifies because length functions have positive definite Weil–Petersson Hessians | Akrout 2003; S. Wolpert, *Geodesic length functions and the Nielsen problem*, J. Differential Geom. 25(2) (1987) 275–296 | `[source, S]` (Parlier §4.1) |
| Length functions are strictly convex along Weil–Petersson geodesics; convexity and properness of a filling sum of lengths solves the Nielsen realisation problem | Wolpert 1987 | `[source, S]` (search summaries of citing papers; Parlier's ref. [72]) |
| Kerckhoff solved the Nielsen realisation problem (every finite subgroup of the mapping class group fixes a point of Teichmüller space) using convexity of length along earthquake paths, with Thurston's earthquake theorem | S. Kerckhoff, *The Nielsen realization problem*, Ann. of Math. (1983) | `[source, S]` (citing papers; Thurston retrospective arXiv 2009.06344). Volume 117, pages 235–265: `[memory]` |
| Schmutz Schaller began the systematic study of systoles on hyperbolic surfaces and drew the parallel with sphere packings. Local maxima: GAFA 3(6) (1993) 564–631. Topological Morse functions: J. Differential Geom. 52(3) (1999) 407–452, which builds a critical point of index `2g − 1` in every `M_g` and conjectures that index is the lowest (disproved by Fortier Bourque, Comment. Math. Helv. 95(3) (2020)). The critical points in the exceptional cases `(1,1)`, `(0,4)` are due to him | Schmutz Schaller 1993, 1999 | `[source, S]` (Parlier §4.1 and refs. [58], [65]; Chen §1, §7 and ref. [18]) |
| Bavard generalised Hermite invariants to systolic problems on manifolds, giving the framework for extremal points of systole-type functions (keywords: Busemann function, perfection, eutaxy) | C. Bavard, *Systole et invariant d'Hermite*, J. reine angew. Math. 482 (1997) 93–120 | `[source, S]` (Parlier §4.1; mathdoc record). Its theorems: unread |
| Genus 2: `cosh(sys/2) ≤ 1 + √2`, with equality for a unique surface, the Bolza curve (48 conformal self-maps). So the maximal genus-2 systole is `2 arcosh(1 + √2) ≈ 3.057` | F. Jenni, *Über den ersten Eigenwert des Laplace-Operators auf ausgewählten Beispielen kompakter Riemannscher Flächen*, Comment. Math. Helv. 59(2) (1984) 193–203 | `[source, S]` (Parlier Thm 4.2 and ref. [33]; Dey, arXiv 2610.40750). The value matches Fortier Bourque–Rafi's `L₁ ≈ 3.057` (arXiv 1807.08367, abstract, `[source, P]`) |
| A lattice is extreme iff it is perfect and eutactic | G. Voronoi, *Nouvelles applications des paramètres continus à la théorie des formes quadratiques. Premier mémoire*, J. reine angew. Math. 133 (1908) 97–178 | `[source, S]` (Ash 1977; Pahe 0804.0173; reference entries). That the theorem is in the first memoir: `[memory]` |
| Eutactic forms, reproofs of Voronoi | A. Ash, *On eutactic forms*, Canad. J. Math. 29(5) (1977) 1040–1054 | `[source, S]` (Parlier ref. [4]) |
| Hermite's inequality `min ≤ (4/3)^{(n−1)/2} det^{1/n}`; sharp in rank 2 at `A₂` | C. Hermite, letters to Jacobi (1850) | `[source, S]` (TauCeti docstring); the integral statements `[Lean]` (TauCeti) |
| Lagrange–Gauss reduction: in a plane lattice every shortest pair is a basis | Lagrange (1773), Gauss (1801) | `[source, S]` (TauCeti `ShortestPair.lean` docstring); `[Lean]` (TauCeti, `IsShortestPair.span_eq`) |
| Smoothed systole `sys_T = −T log Σ_γ e^{−ℓ_γ/T}` (`0 < T < 1`), defined on nodal surfaces too. For small `T` it is a C²-Morse function on the Deligne–Mumford compactification `M̄_{g,n}`. Its critical points pair with the eutactic points, with equal index, and converge to them as `T → 0`. On a boundary stratum `∏ M_i`, a point is critical iff each factor is critical, and the indices add. Its Weil–Petersson gradient flow keeps to strata | C. Chen, *Morse theory on moduli of curves*, arXiv 2307.16119 (2023) | `[source, S]` (Chen 2309.05801, Thm 2.5) |
| Index gap: every critical point in `M_{g,n}` has index `≥ C log log(g + n)`. So the low-degree rational homology of `M̄_{g,n}` comes from its boundary | C. Chen, *Index gap of the systole function*, arXiv 2309.05801 | `[source, P]` (abstract, Thm 1.1; read in the HTML) |
| **`M_{1,1}` (hyperbolic once-punctured torus).** The index-1 critical points have two shortest curves meeting at `π/2` (Fig. 4; §4: the "Euclidean punctured square torus", `∇ℓ_α + ∇ℓ_β = 0` by symmetry). The index-2 critical point has three (Fig. 6). `(1,1)` and `(0,4)` are the exceptions to Lemma 7.1 (two shortest curves have independent gradients) | Chen 2309.05801, §4, §7 | `[source, P]` |
| The modular torus (cusped one-holed torus) is conformally the hexagonal torus, and is the unique one with isometry group of order 12 | Parlier 0912.1540, Rk 4.4, §3.2 | `[source, P]` |
| Stable curves (nodes only, finite automorphisms); stable reduction over a DVR; the moduli stack of stable curves is a proper smooth Deligne–Mumford stack, with boundary a normal-crossings divisor | P. Deligne, D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969) 75–109 | `[source, S]` (Numdam record; stable-curve references) |
| Tate curve: over `ℤ((q))`, `q = e^{2πiτ}`, the curve `y² + xy = x³ + B(q)x + C(q)` is smooth and degenerates at `q = 0` to a nodal cubic (the sphere with 0 and ∞ glued: a torus with one cycle pinched). It is the formal neighbourhood of the nodal curve in `M̄_{1,1}` | J. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V; J. Tate (1995) | `[source, S]` (arXiv 2208.06338; nLab, nodal cubic) |
| Picard–Lefschetz: going round a critical value of a Lefschetz fibration acts on the fibre by the Dehn twist about the vanishing cycle `δ`, and on `H₁` by `a ↦ a + ⟨a, δ⟩δ`. Picard and Simart (1897) for surfaces, Lefschetz (1924) in general | Picard–Simart 1897; Lefschetz 1924 | `[source, S]` (Seidel, arXiv math/0309012; reference entries) |
| A critical point with non-degenerate Hessian is a node: algebraically, étale locally `uv = h` | TauCeti `exists_etale_nodeAlgebra_hom_of_critical` | `[Lean]` (TauCeti). The holomorphic form `z₁² + z₂² = (z₁ + iz₂)(z₁ − iz₂) = uv`: `[hand]` |
| Morse polynomials have Galois group `Sₙ` | J.-P. Serre, *Topics in Galois Theory*, §4.4 | `[source, S]` (Mathlib docstring); the theorem `[Lean]` (Mathlib) |

**Regrading of the brief's `[memory]` tags.** Akrout, Wolpert, Schmutz Schaller and Jenni are now
`[source, S]`. Kerckhoff's attribution is `[source, S]`, its volume and pages `[memory]`. Bavard's role is
`[source, S]` but his theorems are unread. Picard–Lefschetz is `[source, S]`. The brief's stage 3 sentence
"the index is the rank of the gradients of the tying lengths (Akrout)" is now `[source, S]` (Chen, Thm 2.4).

**One correction to the brief.** Bavard 1997 does not appear in Chen's bibliography, and Parlier credits Bavard
with the framework (Hermite invariants for systoles) rather than with a Voronoi-type theorem by name. The brief's
"Bavard (Voronoi theory for the systole)" stays as a description of the framework, with his exact statements
unread.

**Where the Hessian enters in genus 1** `[hand]`; a throwaway finite-difference check (step `10⁻⁴`, the lengths
`(1,0)`, `(1,1)`, `(2,−3)`, `(0,1)` at four points) gave `Hess ℓ/(ℓ g) = 1, 1, 0` to six decimals; the asserting
script comes in stage 3. Give ℍ the hyperbolic
metric `g = (dx² + dy²)/y²`. Its Christoffel symbols are `Γ^x_{xy} = −1/y`, `Γ^y_{xx} = 1/y` and
`Γ^y_{yy} = −1/y`. For `h = 1/y` the Riemannian Hessian `∂_i∂_j h − Γ^k_{ij} ∂_k h` is:
- `Hess_xx = 0 − (1/y)(−1/y²) = 1/y³`;
- `Hess_yy = 2/y³ − (−1/y)(−1/y²) = 1/y³`;
- `Hess_xy = 0`.

So `Hess h = (1/y³)(dx² + dy²) = h·g`, which is positive definite. Every other length function is a translate:
`ℓ_{m,n}(τ) = |m + nτ|²/Im τ = 1/Im(γτ)` for an isometry `γ` sending the cusp `−m/n` to ∞. So every
`ℓ_{m,n}` has `Hess ℓ = ℓ·g`. (Equivalently `ℓ = e^{b}` for the Busemann function `b` of that cusp, which
matches Bavard's keyword.)

This is the genus-1 case of Wolpert's positivity and exactly Akrout's hypothesis. So the Hessian of the author's idea is
present at every point, including i and ρ, *inside each length function*. What fails at the corners is
smoothness of their minimum, and there Akrout's tie rank replaces the Hessian of the minimum.

**For later stages.**
- *Stage 3*: check `Hess ℓ = ℓ·g` numerically at i and ρ for the tying lengths, and state the index through
  Chen's Thm 2.4.
- *Stage 5*: Chen's product rule (III) is the Morse-theory counterpart of S44's product principle
  (`siegelTheta_fromBlocks`). It places the four-curve fact. Products of four elliptic curves are Jacobians
  of compact-type stable curves with four elliptic tails. On such a boundary stratum, `sys_T`-critical points
  are tuples of critical points (square or hexagonal tails), with indices adding.
- *Stage 6*: the flat torus and the hyperbolic once-punctured torus have the same Morse picture on `M_{1,1}`
  (saddle with two ties at right angles, maximum with three ties at the hexagonal point). Add Jenni's value
  `2 arcosh(1 + √2)` to a script.

## Stage 1: the systole on the fundamental domain (25 Nov 2026)

**Definitions.**
- *Flat torus.* For `τ ∈ ℍ`, the torus `ℂ/(ℤ + ℤτ)` is the parallelogram on `1` and `τ` with opposite sides glued.
  Its area is `Im τ`.
- *Closed geodesic in the class `(m, n)`.* The straight segment from `0` to `m + nτ` closes up on the torus (it
  wraps `m` times one way and `n` times the other). After rescaling to area 1 its squared length is
  `lengthSq τ (m, n) = |m + nτ|²/Im τ`.
- *Systole.* `sys τ`, the least of these over `(m, n) ≠ (0, 0)`: the squared length of the shortest closed
  geodesic.
- *Fundamental domain* `𝒟 = {τ : |τ| ≥ 1, |Re τ| ≤ 1/2}` (Mathlib's `ModularGroup.fd`). Every `τ` can be moved
  into it by some `g ∈ SL(2, ℤ)` (`exists_smul_mem_fd`).

**Result** `[Lean]` (`TauTrack/Systole/Basic.lean`, no `sorry`, standard axioms only).
- `sys_smul`: `sys (g • τ) = sys τ`. Moving `τ` by `g = (a b; c d)` is a change of basis of the same lattice, up to
  rotation and scaling. The vector `(am − bn, −cm + dn)` for `g • τ` has the same rescaled length as `(m, n)`
  for `τ`. So the systole depends only on the torus, not on the chosen `τ`: it is a function on `M₁`.
- `one_le_normSq_of_mem_fd`: on `𝒟`, every nonzero lattice vector has `|m + nτ|² ≥ 1`. The proof is two
  inequalities, `|m + nτ|² = m² + 2mn Re τ + n²|τ|² ≥ m² − |mn| + n²`, then `m² − |mn| + n² ≥ 1` for integers
  not both zero.
- `sys_eq_inv_im_of_mem_fd`: **on `𝒟` the shortest vector is `1`, and `sys τ = 1/Im τ`.** For every `τ`,
  `sys τ = 1/Im (g • τ)` once `g • τ ∈ 𝒟` (`sys_eq_inv_im_smul`), and `sys > 0`.

**Worked example.** At `τ = 2i` the torus is a `1 × 2` rectangle. Rescaled to area 1, the sides have lengths
`1/√2` and `√2`, so the shortest closed geodesic is the short side, with squared length `1/2`. In Lean this is
`sys_two_I : sys (2i) = 1/2`. The same holds at `τ = ti` for every `t ≥ 1`: `sys = 1/t` (`sys_mkI`), so going up
the imaginary axis the torus gets longer and thinner and the systole falls.

**Reading** (an analogy). The fundamental domain is a map of all flat tori of area 1, one point each
(boundary points glued). On that map the systole is simply the reciprocal of height: the higher the point, the
thinner the torus. Height `Im τ` measures how far a torus is from being pinched.

**Motif line.** Boundary row of S44's table: `sys = 1/Im τ` is the coordinate in which the pinch (stage 5)
happens, `Im τ → ∞`. **Four-curve fact:** at `τ = i` all four curves `E_i × 0`, `0 × E_i`, `Δ`, `Γ_i` of S43
live on `E_i × E_i`, and `sys(i) = 1`, the value at the saddle (stage 3).

**Search record (Lean).** No existing `|m + nτ| ≥ 1` on `𝒟` in Mathlib or TauCeti (grep of theorems on `𝒟` /
`mem_fd` with norm bounds; Mathlib proves `abs_c_le_one` and the `𝒟ᵒ` uniqueness lemmas, not the lattice
minimum). Used: `ModularGroup.fd`, `exists_smul_mem_fd`, `ModularGroup.im_smul_eq_div_normSq`, `denom_apply`,
`coe_specialLinearGroup_apply`, `div_le_div_of_nonneg_right`, `Int.one_le_abs`. Full `lake build` passes
(22 481 jobs; the only `sorry` warnings are the Palomar challenge statements in `SerreDerivative/Challenge.lean`).

## Stage 2: the maximum at ρ, and Hermite's constant (25 Nov 2026)

**Definitions.**
- *ρ = e^{2πi/3} = −1/2 + i√3/2*, the lower-left corner of the fundamental domain. The lattice `ℤ + ℤρ` is the
  *hexagonal* (triangular) lattice: every point has six nearest neighbours at distance 1, in a regular hexagon.
- *Binary quadratic form* `Q(m, n) = am² + 2bmn + cn²` with real coefficients, *positive definite* if `a > 0`
  and `ac − b² > 0`. Its *determinant* is `ac − b²`, the squared area of the lattice it measures.
- *Hermite's constant* `γ₂`: the least `γ` such that every positive definite binary form takes a value
  `≤ γ √det` at some nonzero integer vector. Equivalently, the largest systole of a flat torus of area 1.

**Result** `[Lean]` (`TauTrack/Systole/Maximum.lean`, no `sorry`, standard axioms only).
- `sys_le_two_div_sqrt_three`: **`sys τ ≤ 2/√3` for every torus.** On the fundamental domain `Im τ ≥ √3/2`
  (Mathlib), so `1/Im τ ≤ 2/√3`.
- `sys_eq_two_div_sqrt_three_iff`: **equality exactly at the hexagonal torus** (the `SL(2, ℤ)`-orbit of ρ). The
  height `√3/2` is reached only at the two corners ρ and `ρ + 1`, which are glued by `T`.
- `exists_lengthSq_eq_sys`: the systole is attained, by `(d, c)` for any `(a b; c d)` moving `τ` into `𝒟`.
- `hermite_two`, `hexagonal_form_sharp`: **`γ₂ = 2/√3`**. Every positive definite real form is `√det` times the
  systole function at `τ = (b + i√(ac − b²))/a`, so it takes a value `≤ (2/√3)√det`. The form `m² − mn + n²`
  (determinant `3/4`, minimum 1) shows the bound cannot be lowered. This extends TauCeti's integral Hermite
  inequality to real forms, in rank 2.
- `sys_rho_eq_inv_covolume_hexagonal`: `sys ρ = 1/covolume` of TauCeti's hexagonal lattice: shortest vectors of
  length 1, area `√3/2`.

**Worked examples.**
- The hexagonal torus is a rhombus with angle 60° and sides 1, of area `√3/2 ≈ 0.866`. Rescaled to area 1, its
  sides have squared length `1/0.866 = 2/√3 ≈ 1.1547`, the largest possible.
- The square torus (`τ = i`) gives only `1`; the `1 × 2` rectangle (`2i`) gives `1/2`.
- Hermite on a form: `Q = 2m² + 2mn + 3n²` (`a = 2`, `b = 1`, `c = 3`, determinant 5). The bound is
  `(2/√3)√5 ≈ 2.582`, and `Q(1, 0) = 2` is below it.

**Reading** (an analogy) `[memory]`. Hermite's invariant is disc packing: discs of diameter equal to the
shortest vector, one per lattice point, cover the fraction `(π/4)·(min/area)` of the plane. So `γ₂ = 2/√3` gives
the densest lattice packing of discs, `π/(2√3) ≈ 0.9069`, the honeycomb arrangement (Lagrange; Thue for all
packings). The same triangular lattice appears as the lowest-energy arrangement of vortices in a type-II
superconductor (Abrikosov's lattice), where the systole function's maximum is an energy minimum.

**Motif line.** Boundary row: the maximum is the point of `M₁` farthest from the pinch. ρ is the lowest point of
the fundamental domain (height `√3/2`), as far as possible from the cusp at `Im τ = ∞`. **Four-curve fact:**
ρ is the other orbifold point. `E_ρ × E_ρ` (complex multiplication by `ℤ[ρ]`) is the hexagonal counterpart of
S43's `E_i × E_i`, also with Néron–Severi rank 4 `[memory]`.

**Search record (Lean).** Mathlib: `UpperHalfPlane.ρ` (defined by its coordinates, so `rho_re`, `rho_im` are
`rfl`), `ρ_mem_fd`, `three_le_four_mul_im_sq_of_mem_fd`, `re_T_zpow_smul`, `im_T_zpow_smul`, `Real.sqrt_le_iff`.
TauCeti: `HexagonalLattice.covolume_lattice`. No real-form Hermite inequality in either library (stage 0(a)).
Full `lake build` passes (22 485 jobs).

## Stage 3: the saddle at i (25 Nov 2026)

**Definitions.**
- *Local maximum / minimum.* `f` has a local maximum at `a` if `f(τ) ≤ f(a)` for all `τ` near `a`, and a local
  minimum if `f(τ) ≥ f(a)` for all `τ` near `a`. A *saddle* is neither: every neighbourhood holds larger and
  smaller values. For a smooth function a non-degenerate saddle has a Hessian with one negative and one positive
  eigenvalue (index 1 in two dimensions).
- *Hyperbolic geodesic, unit speed.* The upper half-plane carries the metric `(dx² + dy²)/y²`. Its straightest
  lines are vertical half-lines and semicircles centred on the real axis. Two of them pass through `i`:
  - `up s = i eˢ`, the imaginary axis;
  - `arc s = tanh s + i sech s`, the unit circle.

  Both are parametrised so that `arc s` and `up s` lie at hyperbolic distance `|s|` from `i` `[script]`.
- *Ties.* The shortest vectors at a point. Where only one pair `±v` is shortest, `sys` equals one smooth length
  function nearby. Where several tie, `sys` is the minimum of several and has a corner.
- *Eutactic point, rank, index* (stage 0(b), Akrout): `X` is eutactic if 0 is inside the convex hull of the
  gradients of the tying lengths. Its index is the rank of those gradients.

**Result** `[Lean]` (`TauTrack/Systole/Saddle.lean`, no `sorry`, standard axioms only), `[script]`
(`systole_saddle.py`).
- `sys_up`, `sys_arc`: **`sys (i eˢ) = e^{−|s|}` and `sys (tanh s + i sech s) = cosh s`.** On the axis the
  systole is largest at `i`; on the arc it is smallest at `i`.
- `not_isLocalMax_sys_I`, `not_isLocalMin_sys_I`: **the square torus is a saddle**, neither a local maximum nor a
  local minimum. `isLocalMax_sys_rho`: the hexagonal torus is a local maximum.
- The ties:
  - **exactly `±1, ±i` at `i`** (two pairs);
  - **exactly `±1, ±ρ, ±(1 + ρ)` at `ρ`** (three pairs);
  - only `±1` in the interior of `𝒟` (one pair);
  - exactly `±1, ±τ` on the open arc (two pairs).

  So `sys` has corners exactly along the arc, which is where two lengths cross. It is smooth with nonzero
  gradient everywhere else in the interior of `𝒟`.
- **The Hessian is there, inside each length** `[script]`: `Hess ℓ = ℓ·g`, exactly (rational arithmetic) and by
  finite differences. At the two corners the tying gradients are:
  - at `i`: `(0, −1)` and `(0, 1)`, which sum to 0 with rank 1, so the index is 1 (a saddle);
  - at `ρ`: `(0, −4/3)` and `(∓2/√3, 2/3)`, which sum to 0 with rank 2, so the index is 2 (a maximum).

  This is Akrout's theorem (Chen, Thm 2.4, `[source, S]`) in its first case, checked by hand and script. The
  Lean statements give the saddle and maximum directly, without using Akrout.

**Worked example.** Start at the square torus `i` (`sys = 1`) and move a hyperbolic distance `s = 0.3`:
- *up* to `i e^{0.3} ≈ 1.35 i`: a `1 × 1.35` rectangle, `sys = e^{−0.3} ≈ 0.741`, smaller;
- *along the arc* to `tanh 0.3 + i sech 0.3 ≈ 0.291 + 0.957 i`: a rhombus with sides of length 1, leaning over,
  `sys = cosh 0.3 ≈ 1.045`, larger.

So `i` is a mountain pass. Keep going along the arc, to `s* = (log 3)/2 ≈ 0.549`: there the rhombus has angle
60°, the point is `ρ + 1` (glued to `ρ`), and `sys = cosh s* = 2/√3`, the summit `[script]`. This also recovers
`tanh d(i, ρ) = 1/2` from ModularSystole.

**Reading** (an analogy). On a landscape whose height is the systole, the hexagonal torus is the single peak, the
square torus is the pass, and the cusp is the valley floor, height 0 (stage 5). Euler's count for the modular
orbifold (with the cusp as the floor) is peak − pass + floor = 1 − 1 + 1 = 1. In Morse theory the corresponding
count of critical points gives the Euler characteristic of the compactified j-line, a sphere with χ = 2. That
count needs the orbifold weights (`1/2` at i, `1/3` at ρ), so it is left to stage 4 `[memory]`.

**Motif line.** Boundary row: the saddle is the gateway to the pinch. From `i`, the descending direction
(up the axis) is the only route to the cusp, where the torus degenerates. **Four-curve fact:** `i` is the
point `E_i`. Its two tying shortest vectors `1` and `i` are the two factors' directions. On `E_i × E_i`, S43's four
curves are built from the lines of slope `0, ∞, 1, i` through these vectors.

**Search record (Lean).** Mathlib: `Continuous.upperHalfPlaneMk` (`fun_prop`), `ContinuousAt.eventually_lt`,
`Real.one_lt_cosh` (needs `Trigonometric.DerivHyp`), `Real.cosh_sq_sub_sinh_sq`, `abs_two_mul_re_lt_one_of_mem_fdo`,
`UpperHalfPlane.I_re`, `I_im`, `coe_I`. Failures fixed on the way: `I` was ambiguous with both `Complex` and
`UpperHalfPlane` open; `simp` turned the real casts in `arc` into complex `sinh`/`cosh` (`arc` is now built with
`Complex.mk`); one `linear_combination` coefficient. Full `lake build` passes (22 487 jobs).

## Stage 4: no other critical points, and what happens on the quotient (25 Nov 2026)

**Definitions.**
- *Topologically regular point* (Morse 1959, stage 0(b)). `f` is regular at `p` if near `p` it is a coordinate
  function in some continuous chart. On a surface this can be seen on small circles around `p`: `f − f(p)`
  changes sign exactly twice. At a non-degenerate saddle it changes sign four times (`+ − + −`), and at a local
  maximum or minimum it never does.
- *Orbifold point, stabiliser.* A point fixed by a nontrivial element of `PSL(2, ℤ)`. At i the stabiliser is
  `{1, S}`, of order 2, and acts as a half-turn `z ↦ −z` about i. At ρ it is `{1, ST, (ST)²}`, of order 3, and acts
  as a third of a turn.
- *Coarse modular curve.* The quotient `ℍ/PSL(2, ℤ)` as a plain surface (the j-line), compactified by one point for
  the cusp. Near i its coordinate is `w = z²`; near ρ it is `z³`.
- *Orbifold Euler characteristic.* The Euler characteristic with each orbifold point counted with weight
  `1/(order of its stabiliser)`.

**Result.**
- `[Lean]` (`TauTrack/Systole/Extrema.lean`, no `sorry`, standard axioms only):
  - `not_isLocalMin_sys`: **the systole has no local minimum anywhere in ℍ.** Moving straight up from any point
    of `𝒟` stays in `𝒟` and lowers `sys = 1/Im`.
  - `isLocalMax_sys_iff`: **its local maxima are exactly the orbit of ρ.** From any other point of `𝒟`, a short
    path `t ↦ (Re τ ± t) + i Im τ e^{−t²/(2 Im²)}` stays in `𝒟` and raises `sys`: sideways away from the centre,
    or inward from the vertical sides, while dipping slightly.
  - With stage 3, i is the only other point where `sys` is neither increasing nor decreasing in a monotone way.
- `[script]` (`systole_critical.py`), **upstairs on ℍ**: the sign-change count is 4 at i (a saddle), 0 at ρ (a
  maximum), and 2 at 400 random points of `𝒟`, on the arc, the vertical sides and the interior (all regular). So
  the systole is a topological Morse function on ℍ with critical points exactly the orbits of i (index 1) and ρ
  (index 2), as Akrout's theorem says for every genus (`[source, S]`).
- `[script]`, **downstairs on the modular curve**: in the quotient coordinate `w = z²` at i, the four sign changes
  pair up under `z ↦ −z` into two. **On the coarse modular curve the square torus is a regular point**, and only
  the hexagonal torus (maximum) and the cusp (minimum, stage 5) remain:
  - coarse count `1 + 1 = 2 = χ(sphere)`;
  - orbifold count `1 − 1/2 + 1/3 = 5/6`. This equals both `2 − (1 − 1/2) − (1 − 1/3)` (a sphere with cone
    points of orders 2 and 3) and `1 − area/2π` with `area(𝒟) = π/3` (Gauss–Bonnet, TauCeti's `volume_fd`).

  This settles the count left open in stage 3's reading.

**Worked example.** At `p = 0.3 + 1.5i`, an interior point with only one shortest pair `±1`, `sys = 1/Im τ` near
`p`. On a small circle around `p` this is above `sys(p) = 2/3` on the lower half and below it on the upper half:
two sign changes, so `p` is regular.

At i, the circle shows four sign changes:
- above, `sys` drops (`1/y < 1`);
- below, it drops too (`τ` is shortest, `|τ|²/y < 1`);
- left and right along the arc it rises (`cosh s > 1`).

Now fold the circle in half by `z ↦ −z`, as the moduli space does: "above" and "below" become one arc, and "left"
and "right" become another. That leaves two sign changes, so i is regular on the fold.

**Reading.** This is the orbifold-point half of the author's idea, made precise in genus 1. The Hessian sees i as a saddle only
on the cover ℍ, where the square torus is counted with its extra symmetry. On the moduli space itself, the
symmetry `S` folds the saddle into a regular point. In Morse-theory terms the saddle at i is an artefact of the
orbifold chart. What it records is the stabiliser `{1, S}`, which is the `1/2` in the orbifold Euler
characteristic. Only ρ and the cusp are critical "for real".

**Motif line.** Boundary row: with no local minimum anywhere, every downward path ends at the cusp. The pinch
(stage 5) is the only place the systole can go to its infimum. **Four-curve fact:** the extra symmetry of
`E_i` (stabiliser `{1, S}`, the automorphism `i`) is the symmetry that gives the graph `Γ_i`, the fourth of S43's
four curves. It is also what folds i from a saddle into a regular point downstairs.

**Search record (Lean).** Mathlib: `IsLocalMax.comp_continuous`, `IsLocalMin.comp_continuous`,
`continuous_const_smul` (`instContinuousGLSMul`), `sl_moeb`, `Real.add_one_le_exp`, `Real.one_le_exp`,
`Real.exp_lt_exp`, `Frequently.and_eventually`, `Tendsto.frequently`. Failures fixed on the way:
- a looping `simp` in `bend_zero`;
- names that do not exist in this Mathlib: `Real.one_lt_exp`, `Real.exp_lt_one`, `mem_Ioi` (it is
  `Set.mem_Ioi`);
- the deprecations `Real.exp_nat_mul`, `if_pos` and `if_true`;
- combining the local-max filter with the "frequently larger" statement.

Full `lake build` passes (22 489 jobs).

**Planned for stage 5** (from a parallel line of work by the author, 25 Nov 2026). The Schottky form on block
sums. With `E = E₈ ⊕ E₈` and `D = D₁₆⁺`, `siegelTheta_fromBlocks` gives `J(diag(Z_A, Z_B)) = J(Z_A) · Θ_D(Z_B)`
whenever `Z_B` has genus `≤ 3`. So `J/f₄²` is unchanged by gluing on a block of genus `≤ 3`. Its
throwaway runs (random period matrices, not Jacobians) showed this at genus 4, 5, 6, to relative error
`1.6·10⁻¹³`. Block sums are the separating-pinch boundary: this is S45 stage 5's "separating pinch gives product
Jacobians" in its exact form, and the theta-series counterpart of Chen's product rule for `sys_T`.

## Stage 5(a): the squeeze in genus 1 (25 Nov 2026)

**Definitions.**
- *The cusp.* The one point added to the modular curve at `Im τ = ∞` (Mathlib's filter `atImInfty`). Every
  downward path of the systole ends there (stage 4).
- *Tate parameter* (the nome) `q = e^{2πiτ}`. It is invariant under `τ ↦ τ + 1`, and `|q| = e^{−2π Im τ} → 0` at
  the cusp. Near the cusp, `q` is the coordinate on the compactified modular curve, and the cusp is `q = 0`.
- *Tate curve.* The family `E_q : y² + xy = x³ + a₄(q)x + a₆(q)` with
  - `a₄ = −5 s₃`, `a₆ = −(5 s₃ + 7 s₅)/12`, where `s_k = Σ nᵏqⁿ/(1 − qⁿ)`.

  For `0 < |q| < 1` it is the elliptic curve `ℂ/(ℤ + ℤτ)`, written algebraically. At `q = 0` it becomes
  `y² + xy = x³`, a cubic with a *node* (stage 0(b), Silverman Ch. V, `[source, S]`).
- *Node* (ordinary double point). A singular point where the curve looks like `uv = 0`: two smooth branches
  crossing with distinct tangents. By the Hessian criterion (TauCeti's `RingTheory/Node/Hessian.lean`, `[Lean]`
  in TauCeti), a singular point of `F = 0` is a node exactly when the Hessian of `F` there is non-degenerate.
- *Vanishing cycle.* The loop on the smooth curves that shrinks to the node as `q → 0`. *Monodromy*: the effect on
  loops of going once round `q = 0`.

**Result.**
- `[Lean]` (`TauTrack/Systole/Squeeze.lean`, no `sorry`, standard axioms only):
  - `tendsto_sys_atImInfty`: **`sys → 0` at the cusp.**
  - `sys_lt_iff`: **small systole means close to the cusp, and only that.** `sys τ < ε` iff the representative
    in `𝒟` has `Im > 1/ε`, and the infimum `0` is never attained (`sys_pos`).
  - `sys_eq_neg_two_pi_div_log_norm_q`: on `𝒟`, **`sys = 2π / log(1/|q|)`**.
- `[script]` (`systole_squeeze.py`):
  - The Tate curve's discriminant is `Δ(q) = q∏(1 − qⁿ)²⁴` (60-digit agreement). It vanishes to order exactly 1
    at `q = 0`, a single node.
  - At `q = 0` the only singular point of `y² + xy = x³` is `(0, 0)`, where the **Hessian is `[[0, 1], [1, 2]]`,
    determinant `−1`**: non-degenerate, so a node, with branches `y = 0` and `y = −x`.
  - The monodromy `τ ↦ τ + 1` acts on loops as the transvection about the cycle `[1]` (Picard–Lefschetz, in one
    sign convention). That cycle is exactly the one the systole measures, the one being pinched.

**Worked example.** At `τ = 10i`:
- the torus is a `1 × 10` rectangle;
- rescaled to area 1, its short circle has squared length `sys = 1/10`;
- `|q| = e^{−20π} ≈ 2·10⁻²⁸`, and `2π/log(1/|q|) = 2π/(20π) = 1/10` ✓.

At `τ = 1000i`, `sys = 0.001` while `|q| = e^{−2000π}`, far below anything a double can hold. The torus is
already, to every practical precision, the nodal cubic, yet its systole is still `10⁻³`. Pinching in `q` is
exponentially faster than pinching in length.

**Reading.** This is the author's idea in its genus-1 form: *the Hessian shows the singularity as a nodal
curve.* The degenerate member of the family has a singular point. The Hessian of its equation there is
non-degenerate, which is what makes the singular point a node (two branches, tangents `y = 0` and `y = −x`).
The loop that collapses into it is the shortest closed geodesic of the torus, whose length is the systole. The
analytic description (systole `→ 0`, a short geodesic pinched) and the algebraic one (Hessian non-degenerate at
the singular point) describe the same degeneration.

*Physical reading* (an analogy) `[memory]`: in string theory a torus worldsheet pinching along a cycle is the
infrared limit of the one-loop amplitude, a particle running round a long thin tube. The parameter `q` is the
Boltzmann-like weight `e^{−2π t}` of that long propagation.

**Motif line.** Boundary row: this is the non-separating pinch, the only kind in genus 1. In genus `g` the same
pinch sends one diagonal entry `Z_gg → i∞`, the Φ operator (stage 5(b)). **Four-curve fact / the split:** a
separating pinch does not occur in genus 1. In genus 2 and up it produces block sums, the products where
theta sees only the blocks (stage 5(b)).

**Search record (Lean).** Mathlib: `UpperHalfPlane.atImInfty` (`comap im atTop`), `tendsto_comap`,
`tendsto_inv_atTop_zero`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `Real.tendsto_exp_neg_atTop_nhds_zero`,
`inv_lt_comm₀`, `Complex.norm_exp`, `Real.log_exp`. Built first time. Script failures fixed and recorded in the
script's docstring and in `docs/NUMERICS.md`:
- a floating-point cancellation in the discriminant at `q = 0.2`;
- a wrong tolerance on `jq`.

Full `lake build` passes (22 491 jobs).

## Stage 5(b): the two pinches in higher genus (25 Nov 2026)

**Definitions.**
- *Separating and non-separating pinch.* Pinch a simple closed loop on a genus-`g` surface to a point (a node).
  - If the loop cuts the surface in two (*separating*), the result is two surfaces of genera `g₁ + g₂ = g` joined at
    a point. Its period matrix is block-diagonal, `diag(Z₁, Z₂)`, and its Jacobian is the product
    `J(C₁) × J(C₂)`.
  - If the loop does not separate (*non-separating*), the result is one surface of genus `g − 1` with two points
    glued. Its period matrix has one diagonal entry `Z_gg → i∞`.
- *Siegel's Φ operator.* `(ΦF)(Z') = lim_{t→∞} F([[Z', 0], [0, it]])`. It sends Siegel modular forms of genus `g`
  to genus `g − 1`. For theta series, `ΦΘ_L^{(g)} = Θ_L^{(g−1)}` (the terms with `n_g ≠ 0` die). A *cusp form* is
  one with `ΦF = 0`.
- *The split* (flagged by the author; top of this file): on a block sum, theta sees only the blocks.

**Result.**
- `[Lean]` (`TauTrack/Schottky/BlockSplit.lean`, no `sorry`, standard axioms only):
  - `schottkyForm_fromBlocks_of_eq_zero_right`: **the split for the Schottky form.** If `J(Z₂) = 0` then
    `J(diag(Z₁, Z₂)) = J(Z₁)·Θ_{D₁₆⁺}(Z₂)`.
  - `schottkyForm_div_fromBlocks`: `J/f₄²` is unchanged by such a gluing, when `f₄(Z₂) ≠ 0`.
  - `schottkyForm_E8_D16_fromBlocks_one`: in every genus, **`J(diag(Z₁, τ)) = J(Z₁)·E₄(τ)²`**, with no hypothesis.
  - `schottkyForm_E8_D16_fromBlocks_rho`, `siegelTheta_E8_fromBlocks_rho`: **gluing on the hexagonal torus kills
    both `J` and `f₄`.** `J(diag(Z₁, ρ)) = 0 = f₄(diag(Z₁, ρ))` for every `Z₁`, because `E₄(ρ) = 0` (TauCeti's
    `E₄_ρ`: a weight-4 form must vanish at the order-3 orbifold point).
  - The converse direction of the split (a block of genus `≥ 4` keeps `J ≠ 0`) is *not* proved. It holds at the
    random points tested.
- `[script]` (`systole_split.py`):
  - block sums with all blocks of genus `≤ 3` give `|J|/|f₄²| ≤ 2·10⁻¹⁵` (1+1+1+1, 1+3, 2+2, 3+2, 2+2+1);
  - generic points give `4.33·10⁻³` (genus 4) and `1.19` (genus 5), all at `Im Z = 0.9·1 + 0.25·(ones − 1)`;
  - 4+1 keeps the genus-4 value to `10⁻⁹`, and `J(Z₄ ⊕ τ) = J(Z₄)·E₄(τ)²`;
  - at ρ, `E₄(ρ) ≈ 0`, and `J(Z₄ ⊕ ρ)` is `< 10⁻¹⁰` of `J(Z₄ ⊕ i)`;
  - along `Z₄₄ = it` the Schottky form dies like **`e^{−2πt}`** (`J/f₄² = 6.7·10⁻⁷, 2.9·10⁻⁸, 1.3·10⁻⁹, 5.4·10⁻¹¹` at `t = 2, 2.5, 3, 3.5`; ratio per half-step `0.043 = e^{−π}`) while `f₄` tends to its genus-3 value:
    `ΦJ⁽⁴⁾ = J⁽³⁾ = 0`, so **`J` is a cusp form** `[hand + script]`.

**Worked example.** Take the generic genus-4 point `Z₄` of the script, with `J/f₄² = 4.33·10⁻³`, and glue on an elliptic curve:
- glued to `E_i` (`E₄(i) = 1.4558`): the ratio is still `4.33·10⁻³`, and `J` itself is multiplied by `E₄(i)² ≈ 2.12` (`|J| = 0.48`);
- glued to `E_ρ`: `|J| = 8.5·10⁻¹⁴`, zero to working precision, and `f₄` vanishes with it.

The same genus-4 period matrix, glued to two different elliptic curves, gives a non-zero and a zero Schottky
form. The difference is only the orbifold point.

**Reading.** The two pinches are the two forms of the author's question about the points at which a surface is
squeezed from one genus to another.
- *Separating:* genus `g` splits into `g₁ + g₂`, and the Schottky form factors over the pieces. Pieces of genus
  `≤ 3` are invisible to it. Gluing on the hexagonal torus erases it altogether.
- *Non-separating:* genus `g` drops to `g − 1` at the cusp, and the Schottky form, a cusp form, dies there like
  `e^{−2πt}`. This is the same rate as `Δ(q) ≈ q = e^{2πiτ}` in stage 5(a): both are cusp forms, whose
  expansion at the cusp starts with the first power of the nome.

In genus 1 the systole measured the pinch (`sys → 0`). In genus 4 the Schottky form measures it, and it vanishes
on both kinds of boundary: exactly on separating ones made of small blocks, and asymptotically at the cusp.

**Motif line.** Boundary row, now complete: separating pinches land on block sums (the split, `[Lean]`), the
non-separating pinch lands at the cusp (Φ, `[script]`). **Four-curve fact:** `E_i⁴` is the block sum
1+1+1+1 of four copies of the square torus, where `J = 0` (S44 stage 3). Gluing on `E_i` keeps `J/f₄²`; gluing on
`E_ρ` kills `J`. The two orbifold points of genus 1, the saddle and the peak of the systole, behave in opposite
ways under gluing.

**A parallel line of work by the author** (25 Nov 2026, scratch scripts, not asserted here). Genus-6 block
sums: 3+3 zero (`9.2·10⁻¹⁶`); 4+2 and 4+1+1 carry the genus-4 value; 5+1 carries the genus-5 value; generic
`1.08·10⁻¹`. These are consistent with the Lean theorems, which hold in every genus. The asserting script stops
at genus 5, because a genus-6 point with a low block costs about 20 minutes with one uniform truncation radius
(a first run was stopped; recorded).

**Script failures, recorded** (in `systole_split.py`'s docstring):
- generic points placed high (`Im ≈ 1.5`) gave `J/f₄² = 5·10⁻⁷` at genus 5. That is the cusp-form decay itself, so
  the points were lowered.
- A genus-6 run with a low block was stopped after 10 minutes (about `64·11⁶` Gaussian terms per point with one
  truncation radius). Genus 6 is left to the Lean theorems and to the unasserted values above.
- The Φ decay was expected to be `e^{−πt}`, from the half-integer periods of individual theta constants. The run
  showed `e^{−2πt}`: `J` is periodic in `Z₄₄` with period 1. From `t = 1` to `1.5` the ratio is still `0.093`, since
  the higher Fourier–Jacobi terms still count, so the check starts at `t = 2`.

**Search record (Lean).** S44's `Schottky/ProductPrinciple.lean` (`schottkyForm`, `schottkyVanishes_E8_D16_one`,
`isSiegel_m1`), `siegelTheta_fromBlocks`, `siegelTheta_m1`. TauCeti: `thetaSeries_realModel_typeE₈RootLattice`,
`thetaSeries_realModel_checkerboardPlusLattice_sixteen`, and `TauCeti.ModularForm.E₄_ρ`
(`Analysis/Complex/ModularForms/LevelOne/JInputs.lean`, found by grep for `E₄ ρ`). Built first time. Full
`lake build` passes with this file (22 493 jobs).

## Stage 6: genus 2 and beyond (25 Nov 2026)

**Definitions.**
- *Hyperbolic surface of genus `g ≥ 2`.* A closed surface with `g` holes and a metric of constant curvature `−1`.
  It is the higher-genus counterpart of a flat torus, and its area is `2π(2g − 2)` (Gauss–Bonnet). Its *systole*
  is the length of its shortest closed geodesic, a function on the moduli space `M_g`.
- *Teichmüller space* `T_g` and the *mapping class group*. `T_g` is the space of marked surfaces, the
  higher-genus `ℍ`. The mapping class group acts on it as `SL(2, ℤ)` acts on `ℍ`, and `M_g` is the quotient. A
  curve with extra symmetries is a point fixed by a finite subgroup: an orbifold point.
- *Weil–Petersson metric.* A natural Riemannian metric on `T_g`. *Convex* along its geodesics means a positive
  semi-definite Hessian.
- *Nielsen realisation.* Every finite group of mapping classes is the symmetry group of some surface, that is,
  fixes a point of `T_g`.

**Statements, graded.** Where a question is open it is marked open.

1. **Jenni (1984)** `[source, S]` (Parlier 0912.1540, Thm 4.2): in genus 2, `cosh(sys/2) ≤ 1 + √2`, with
   equality only for the Bolza surface. The maximal genus-2 systole is `2 arcosh(1 + √2) = 3.0571`
   `[script]`, matching Fortier Bourque–Rafi's `L₁ ≈ 3.057` `[source, P]`, abstract. The Bolza surface is the
   regular octagon with angles `π/4` and opposite sides glued (area `4π` `[script]`). As an algebraic curve it
   is `y² = x⁵ − x`, whose 48 automorphisms are the most possible in genus 2: 24 Möbius maps of its six branch
   points (an octahedron) times `y ↦ −y` `[script]`.
2. **The systole is topologically Morse in every genus** (Akrout 2003, Thm 2.4 of Chen `[source, S]`):
   critical points are the eutactic points, of index the rank of the tying gradients. Stage 4 checked this in
   genus 1 `[Lean + script]`.
3. **Schmutz Schaller** `[source, S]` (Chen §1, §7; Parlier §4.1):
   - local maxima of the systole (GAFA 1993), the Bolza surface among them;
   - a critical point of index `2g − 1` in every `M_g` (JDG 1999), with the conjecture that this index is the
     lowest. Fortier Bourque disproved that conjecture (Comment. Math. Helv. 2020).
   - In genus 3 he conjectured the maximum `cosh(sys/2) ≤ 2 + √3`, attained by a surface `M(3)`, a local
     maximum. **Open** as a global statement (Parlier).
4. **Many maxima** (Fortier Bourque–Rafi, arXiv 1807.08367, `[source, P]` abstract): infinitely many local
   maxima. For each `n ≥ 3` the number at height `L_n` grows super-exponentially along an arithmetic sequence of
   genera, and level sets of the systole can have arbitrarily many components.
5. **A C²-Morse function on the compactification** (Chen 2023, `[source, S]` via 2309.05801, Thm 2.5): the
   smoothed systole `sys_T` is C²-Morse on `M̄_{g,n}`, with the product rule on boundary strata (the split's S45
   face). **Index gap** (Chen 2309.05801, Thm 1.1, `[source, P]`): every critical point in `M_{g,n}` has index
   `≥ C log log(g + n)`, so the low-degree rational homology of `M̄_{g,n}` comes from its boundary, the
   nodal curves.
6. **The smooth Hessian that finds orbifold points** (Kerckhoff 1983, Wolpert 1987, `[source, S]`):
   - length functions are strictly convex along earthquake paths (Kerckhoff) or along Weil–Petersson
     geodesics (Wolpert), and a filling sum of them is proper;
   - so a sum over the orbit of a finite group has a unique minimum, which the group must fix. This proves
     Nielsen realisation.

   **Its genus-1 case is now in Lean** (`Systole/Convexity.lean`, no `sorry`):
   - `ℓ₁ + ℓ_τ ≥ 2`, with equality **only at i**: the `S`-orbit `{1, τ}`;
   - `ℓ₁ + ℓ_τ + ℓ_{1+τ} ≥ 2√3`, with equality **only at ρ**: the `ST`-orbit.

   The script adds that both sums have Hessian `L·g`, are strictly convex along geodesics, and are invariant
   under `S` and `ST`.

**Worked example.** At `τ = 0.3 + 1.2i`:
- `ℓ₁ = 1/1.2 = 0.833` and `ℓ_τ = (0.09 + 1.44)/1.2 = 1.275`, so `ℓ₁ + ℓ_τ = 2.108`, above 2.
- Moving to `i` lowers the sum to exactly 2, the only point where it equals 2.
- `S` sends `τ` to `−1/τ = −0.196 + 0.784i`, which swaps the two lengths. Their sum is unchanged at `2.108`.

A symmetric convex bowl has its bottom on the axis of symmetry. Here the bowl's bottom is the square torus, the
curve that `S` fixes.

**Reading.** This addresses the orbifold-point half of the author's idea from the smooth side, complementing stage 4. The
systole has corners at the orbifold points and finds them through ties. A sum of lengths over a symmetry orbit
is smooth with a positive definite Hessian and finds the same points as its unique minima. In genus 1 both
methods land on i and ρ. In genus `g` the second is Kerckhoff's and Wolpert's proof that every finite symmetry
group is realised, which is why the orbifold points of `M_g` are exactly the curves with extra automorphisms.

**Motif line.** Boundary row, and the interior: the orbifold points are the interior features (peak, pass), the
pinches are the boundary. **Four-curve fact:** `E_i` is the bottom of the `S`-bowl. Its symmetry `i` gives
`Γ_i`, the fourth of the four curves on `E_i × E_i`.

**Search record (Lean).** Only stage 1 to 3 lemmas (`lengthSq`, `normSq_add_mul`, `eq_rho_of`, `rho_re`, `rho_im`)
and Mathlib's `UpperHalfPlane.I_re`, `I_im`, `coe_I`. Built first time. No Teichmüller space, Weil–Petersson
metric or Nielsen realisation in the libraries (stage 0(a)), so genus `≥ 2` stays as statements. Full
`lake build` passes (22 495 jobs).

## Stage 7: dictionary, outlines, and the synthesis (25 Nov 2026)

`docs/DICTIONARY.md` §7 adds 11 entries (64 in all): systole, topological Morse function, eutactic point, Hermite
constant, perfect and eutactic form, orbifold point, nodal curve, Deligne–Mumford compactification, Tate curve, Φ
operator, vanishing cycle; each with an example from S45 and its grade. `docs/PROOF-OUTLINES.md` has an outline for every
S45 theorem (stages 1, 2, 3, 4, 5(a), 5(b), 6). ROADMAP row S45 is marked done.

**Synthesis: the author's idea, in genus 1 and beyond.** The Hessian can be used to exhibit singularities, both as
nodes of curves and as orbifold points.

| Meaning of "singular" | Where it is | What finds it | Grade |
|---|---|---|---|
| Nodal curve (boundary) | the cusp `q = 0`; separating pinches = block sums | the Hessian of the curve's equation at the singular point is non-degenerate (`y² + xy = x³`: det `−1`); the systole `→ 0` as `2π/log(1/|q|)`; the Schottky form factors over blocks (the split) and dies at the cusp (`ΦJ = 0`) | TauCeti `[Lean]` (Hessian criterion), `[Lean]` (squeeze, split), `[script]` (Tate, Φ) |
| Orbifold point (interior) | i (order 2), ρ (order 3) | ties of shortest vectors (saddle, maximum) upstairs; a strictly convex orbit sum of lengths (Hessian `L·g`) has its unique minimum there | `[Lean]` (saddle, maximum, Nielsen in genus 1), `[script]` (Hessian, crossing counts) |
| Critical point of the systole | i and ρ upstairs; ρ only on the coarse curve | the tie rank replaces the missing Hessian (Akrout); on the quotient the saddle at i folds into a regular point, leaving the orbifold weight `1/2` in `χ_orb = 5/6` | `[Lean]` (extrema), `[script]` (regularity), `[source, S]` (Akrout) |

The systole has no Hessian at its interesting points, but each length function has one (`ℓ·g`, positive definite),
and the two classical ways of using it, the tie rank (Akrout) and convex orbit sums (Kerckhoff, Wolpert), find the
same two orbifold points. At the boundary the Hessian reappears in the curve itself, as the non-degeneracy that
makes the singular fibre nodal. And the split ties the boundary to S44: on separating pinches the Schottky
form sees only the blocks, so small blocks are invisible to it, the square torus preserves its ratio, and the
hexagonal torus erases it.

**S45 stages 0–7 complete** (25 Nov 2026).

## Stage 8: the Epstein zeta function as the smooth systole (25 Nov 2026)

Added at the author's direction after stages 0–7 ("S45 stage 8"); plan in the brief of S45 (stage 8). The idea
came from a parallel line of work.

**Definitions.** For `τ = x + iy ∈ ℍ` and `p = (m, n) ∈ ℤ² ∖ 0`, the *length function* `ℓ_p(τ) = |m + nτ|²/y` is the
squared length of the closed geodesic of class `p` on the flat torus `ℂ/(ℤ + ℤτ)` scaled to area 1 (stage 1). The
**Epstein zeta function** of the torus (Epstein 1903 `[memory]`) is the power sum of these lengths,

  `Z(τ, s) = ∑_{p ≠ 0} ℓ_p(τ)^{−s}`,  convergent for `Re s > 1`,

and as a function of `τ` it is the **real-analytic Eisenstein series** `E*(τ, s) = ∑_{(c, d) ≠ 0} y^s/|cτ + d|^{2s}`
(non-holomorphic Eisenstein series; Maass 1949 `[memory]`), the corpus's `realEisenstein` (S27). The Laplacian here is
`Δ = y²(∂ₓ² + ∂ᵧ²)`; TauCeti's `hyperbolicLaplacian` is `−Δ`.

**Motif line.** "Boundary" row of S44's table: at `s = 1` the constant term of `Z` is `−(π/6) log(y⁶|Δ|)`, and
`Δ(q) = q + ⋯` has a simple zero at the node `q = 0`, the same order-1 vanishing as the Tate discriminant (stage
5(a)). Four curves: at the square torus `E_i`, `Z(i, s) = 4ζ(s)L(s, χ₋₄)`, the Dedekind zeta function of `ℚ(i)`
(S27 `realEisenstein_I`), so the product `E_i × E_i` of the four-curve fact has its own zeta function in the corpus.

### 8(a): sources and library

**Library (searched 25 Nov 2026).** The corpus already had almost everything about `E*` as a function of `s`
(S27, 17 Nov 2026, `tau-track/TauTrack/Zeros/`):
- `RealEisenstein.lean`: `realEisenstein`, `summable_epsteinTerm` (`s > 1`), `realEisenstein_smul`,
  `realEisenstein_I`, `realEisenstein_ρ`;
- `EisensteinTerm.lean`, `EisensteinLaplace.lean`: each term, and the whole series, satisfy
  `y²ΔE* = s(s − 1)E*` (`im_sq_mul_laplacian_realEisenstein`, real `s > 1`), with the derivative bounds
  `‖DT‖ ≤ (s/y)T` (`exists_epsteinFun_deriv`);
- `EisensteinFE.lean`: continuation, `Λ(z, 1 − s) = Λ(z, s)`, residue `π`, `E*(z, 0) = −1`;
- `EisensteinFourierSeries.lean`, `BesselK.lean`: the Fourier expansion with `K_{s−1/2}`.

So the "if reachable" clause of 8(b), the eigenvalue equation for the whole series, was done in S27. TauCeti:
`Analysis/Complex/UpperHalfPlane/Laplacian.lean` (`hyperbolicLaplacian_im_cpow`: `Δ y^s = s(1 − s)y^s` for complex
`s`, TauCeti's sign; `hyperbolicLaplacian_comp_smul`), `NumberTheory/LFunctions/Theta/Epstein.lean`
(`epsteinZeta`, `radialMellin_eq_epsteinZeta`). Not found in Mathlib, TauCeti or the corpus: Kronecker's limit
formula (S42 §0.5; the riemann-hypothesis repository has only a `Prop`), Rankin's theorem, determinants of
Laplacians on tori. Decision: no new proof of the term-wise identity in TauCeti's convention (S27 has it for real
`s`); the new Lean is the bridge from `E*` to the systole.

**Sources** (checked 25 Nov 2026 in a separate source check; `[source, P]` where the pages were read, `[source, S]` where
only a secondary account was):
1. R. A. Rankin, *A minimum problem for the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **1** (1953), 149–158:
   the hexagonal form minimises `Z(·, s)` among forms of determinant 1 for every `s ≥ 1.035`, uniquely; conjectured
   for all `s > 1` `[source, P]`.
2. J. W. S. Cassels, *On a problem of Rankin about the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **4**
   (1959), 73–80: claims all `s ≥ 0` (proof for `0 ≤ s ≤ 3`); **Corrigendum**, same journal **6** (1963), 116: an
   error found by Ennola "vitiates the entire argument" `[source, P]`. Cassels 1959 alone is not a proof (this
   corrects the plan's `[memory]` list).
3. P. Ennola, *A lemma about the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **6** (1964), 198–201: re-proves
   Cassels's key lemma (`∂ₓZ < 0` for `0 < s ≤ 3`, `y ≥ 3/5`, `0 < x < 1/2`) `[source, P]` (first page). His paper in
   Proc. Cambridge Philos. Soc. **60** (1964) is about dimension 3 and is not cited here.
4. P. H. Diananda, *Notes on two lemmas concerning the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **6**
   (1964), 202–204: a simpler repair; final form `Γ(s)(Z_h(s) − Z_Q(s)) ≥ 0` for real `s ≠ 0, −1, −2, …`, equality
   iff `h ∼ Q` (at `s = 0` every `Z` is `−1`) `[source, P]` (first page). **So, for every real `s > 0`,
   `Z(τ, s) ≥ Z(ρ, s)` with equality exactly on the `SL(2, ℤ)`-orbit of ρ** (Rankin; Cassels, repaired by Ennola
   and Diananda), the continued function for `0 < s < 1` and the regular difference at `s = 1`.
5. H. L. Montgomery, *Minimal theta functions*, Glasgow Math. J. **30** (1988), 75–85: for every `α > 0` the theta
   function `∑_{v ∈ L} e^{−πα|v|²}` over lattices of area 1 is minimal at the hexagonal lattice; equality at one `α`
   forces it; the Epstein statement follows by the Mellin transform `[source, P]`.
6. Kronecker's first limit formula: `E*(τ, s) = π/(s − 1) + 2π(γ − log 2 − log(√y|η(τ)|²)) + O(s − 1)`
   for the full sum over `(m, n) ≠ 0` `[source, S]` (Wikipedia, citing Lang, *Elliptic Functions*, ch. 20, and
   Siegel's Tata lectures); derived below from the corpus's Fourier expansion `[hand]` and asserted `[script]`.
   Since `y⁶|Δ| = (√y|η|²)¹²`, the constant term is `2π(γ − log 2) − (π/6) log(y⁶|Δ(τ)|)`.
7. B. Osgood, R. Phillips, P. Sarnak, *Extremals of determinants of Laplacians*, J. Funct. Anal. **80** (1988),
   148–211, Cor. 1.3(b): for flat tori of area 1, `det′Δ_τ = y|η(τ)|⁴` (eigenvalues `(2π|λ|)²`, `λ` in the dual
   lattice), maximal exactly at the hexagonal torus `[source, S]` (through Faulhuber, arXiv 1709.06006). The sign:
   `log det′Δ = +log(y|η|⁴)`. So Kronecker's constant term is `2π(γ − log 2) − π log det′Δ_τ`.
8. L. Bétermin, *Local variational study of 2d lattice energies and application to Lennard-Jones type
   interactions*, Nonlinearity **31** (2018), 3973–4005, Prop. 3.5 and Ex. 3.6: for `s > 1` (in this
   normalisation), `∂ₓZ < 0` and `∂ᵧZ > 0` on `0 < x < 1/2`, `y > √3/2`; the hexagonal lattice is the only minimiser,
   the square lattice a saddle, and there is no other critical point `[source, P]` (read through the arXiv HTML).
   Sarnak (*Extremal geometries*, 1997) attributes the same picture for `det′Δ` to Karnaukh `[source, S]`; not
   confirmed.

**S42's constant, reconciled.** S42 stage 4 (`NUMERICS.md`) writes `E*(i, s) = 1/(s − 1) + C`,
`C = γ − log(4π|η(i)|⁴) = −0.89912…`. Its theta integral has `−1/s` and residue 1, so that object is the completed
`Λ(i, s) = π^{−s}Γ(s)E*(i, s)`, not `E*`. With `π^{−s}Γ(s) = π^{−1}(1 − (log π + γ)(s − 1) + ⋯)` the two forms agree:
`C = γ − log π + c_E/π` with `c_E` Kronecker's constant above. Script G asserts S42's number from the Fourier
expansion. S42's record is left as it is.

### 8(b): Lean (`tau-track/TauTrack/Systole/Epstein.lean`)

- `epsteinTerm_eq_lengthSq_rpow`, `realEisenstein_eq_tsum_lengthSq`: **`E*(τ, s) = ∑_{p ∈ ℤ²} ℓ_p(τ)^{−s}`**. The
  term of `(c, d)` is the length of the vector `d + cτ`: `y^s|cτ + d|^{−2s} = (|d + cτ|²/y)^{−s}`. The corpus's
  Eisenstein series is the Epstein zeta function of the S45 torus, term by term.
- `sys_rpow_neg_le_realEisenstein`, `realEisenstein_le`, `tendsto_realEisenstein_rpow_neg_inv`: **the soft
  minimum.** One term gives `sys^{−s} ≤ E*(s)`; every length is at least `sys`, so
  `ℓ^{−s} = ℓ^{−2}ℓ^{2−s} ≤ ℓ^{−2}sys^{2−s}` and `E*(s) ≤ sys^{2−s}E*(2)` for `s ≥ 2`. Hence
  `sys^{1−2/s}E*(2)^{−1/s} ≤ E*(s)^{−1/s} ≤ sys`, and both bounds tend to `sys`.
- `tendsto_sys_rpow_mul_realEisenstein` (dominated convergence, Mathlib's `tendsto_tsum_of_dominated_convergence`),
  `_rho`, `_I`: **`sys^s E*(s) →` the number of shortest vectors**: each term is `(sys/ℓ_p)^s`, which is `1` for a
  shortest vector and tends to 0 otherwise, dominated by `(sys/ℓ_p)²`. With stage 3's ties the limit is **6 at ρ**
  and **4 at i**.
- `fderiv_eq_zero_of_comp_eq`: if `F ∘ m = F` near `z₀`, `m(z₀) = z₀` and `m′(z₀) = a ≠ 1` (`m` holomorphic), then
  `DF(z₀) = 0`: the chain rule gives `DF(z₀)(av) = DF(z₀)(v)`, so `DF(z₀)((a − 1)w) = 0` for every `w`.
- `exists_hasFDerivAt_realEisenstein`: `E*(·, s)` is differentiable on `ℍ` (Mathlib's
  `hasFDerivAt_tsum_of_isPreconnected` on a disc of radius `y/2`, with S27's bounds).
- `fderiv_realEisenstein_I`, `fderiv_realEisenstein_rho`: **`DE*(·, s) = 0` at i and at ρ for every `s > 1`.**

**Worked example.** At ρ the stabiliser is `ST : τ ↦ −1/(τ + 1)`, with derivative `1/(τ + 1)²`. Since
`ρ² + ρ + 1 = 0`, `(ρ + 1)² = ρ² + 2ρ + 1 = ρ`, so the derivative at ρ is `1/ρ = ρ² = e^{4πi/3}`: a rotation of the
tangent plane by `240°`, of order 3. At i, `S : τ ↦ −1/τ` has derivative `1/i² = −1`, the rotation by `180°`. Neither
is `1`, so both points are critical for `E*`. At `s = 80` the soft minimum at i is `E*^{−1/80} ≈ 4^{−1/80}·sys =
0.98282…` (four shortest vectors, `sys(i) = 1`), and at ρ it is `≈ 6^{−1/80}·(2/√3) = 0.97785…·(2/√3)`; the ratios
`E*^{−1/80}/sys` match `4^{−1/80}`, `6^{−1/80}` to `10⁻⁸` (script D).

### 8(c): script (`scripts/numerics/systole_epstein.py`, under a second, exit 0)

- A (exact, hyper-dual numbers over `ℚ`, 288 cases): `|∇ℓ|² = y²(ℓₓ² + ℓᵧ²) = ℓ²`, `Δℓ = 2ℓ`, and
  `Δ(ℓ^{−s}) = s(s − 1)ℓ^{−s}` for `s = 1, …, 4`.
- B: `ζ` by Euler–Maclaurin (`ζ(2)`, `ζ(4)`, `ζ(1/2)`, the Laurent coefficients `γ₀`, `γ₁` at 1); `K_ν` by the
  trapezoid rule (`K_{1/2}` exact, `K₀(1)`, `K₁(1)`).
- C: the Fourier expansion (S27's `completedEisenstein_fourier`, divided by `π^{−s}Γ(s)`) agrees with the lattice sum
  (box 200; `s = 3, 4`; 4 points) to `10⁻⁸` (observed `1.3·10⁻¹⁰`).
- D: `Z^{−1/s} < sys`, `Z^{−1/s} → sys`, `sys^s Z → 2` (interior), `4` (i), `6` (ρ), `4` (open arc), `2` (line
  `x = −1/2`), at `s = 80` to `10⁻⁶`.
- E: `ΔZ = s(s − 1)Z` by fourth-order differences (`s = 1.5, 2, 3`; 8 points; `10⁻⁷`).
- F: `∇Z = 0` at i and ρ; `y²Hess Z(ρ) = ½s(s − 1)Z(ρ)·id` = `3.334779` (`s = 1.5`), `5.783359` (2), `12.423770` (3),
  `38.030854` (6); at i, `Z_xy = 0` and `Z_xx < 0 < Z_yy`; on 4031 grid points of the half fundamental domain
  (`y ≤ 2.5`) `Z ≥ Z(ρ)`, and the relative hyperbolic gradient `y|∇Z|/Z` is at least `0.0131`, `0.0340`, `0.0936`,
  `0.3252` outside discs of radius `0.06` about i and ρ.
- G: Kronecker's formula at 5 points (Richardson extrapolation in `s − 1`, `10⁻⁷`); S42's `−0.8991203011` for
  `Λ(i, s)`; `Δ log(y⁶|Δ|) = −6`; `y²Hess log(y⁶|Δ|)(ρ) = −3·id`, a saddle at i; `det′Δ = (y⁶|Δ|)^{1/6}` is
  `0.3557527628` at ρ and `0.3483009824 = η(i)⁴` at i (S42's value), maximal at ρ on the grid (`y ≤ 4`);
  `|Δ(q)/q − 1| ≤ 25|q|` towards the node.
- H: `Δ_zΘ_z(t) = ∂_t(t²∂_tΘ_z(t))`; `Θ_z(1/t) = tΘ_z(t)`; `Λ(z, 0.3) = Λ(z, 0.7)` through the Fourier expansion;
  Riemann's split at `t = 1` reproduces `ξ(s)` (`s = 0.3, 0.75, 2.5`, `10⁻¹⁰`); `Θ_ℤ² = Θ_{ℤ²}` but
  `Z_{ℤ²}(2) = 4ζ(2)G = 6.0268120397 ≠ (2ζ(4))² = 4.6856943289`.

Failures, recorded: (1) the first test of `ζ(1 + d) − 1/d → γ` failed at `d = 10⁻⁶` by `8·10⁻⁵`, because `1 + d` is
rounded and `1/d ≠ 1/((1 + d) − 1)`; the test now uses `1/(σ − 1)`, and so do the Kronecker checks. (2) Its tolerance
then ignored the next Laurent term `−γ₁(σ − 1)`, `γ₁ = −0.0728…`; included. (3) Riemann's split by the trapezoid rule
missed by `5·10⁻⁶` (its endpoint error is `O(h²)` on a non-periodic interval); replaced by Simpson's rule.

### 8(d): synthesis

**1. The Hessian at the orbifold points, smooth version.** `E*(·, s)` is smooth and `SL(2, ℤ)`-invariant, so its
derivative vanishes at every point whose stabiliser acts on the tangent plane by a non-trivial rotation `[Lean]`.
The Hessian at such a point is a symmetric form invariant under that rotation. Split it into its trace part (a
multiple of `g`) and its trace-free part: a rotation by `θ` turns the trace-free part by `2θ` `[hand]`.
- At ρ, `θ = 240°` and `2θ ≢ 0`, so the trace-free part vanishes: **the Hessian is scalar**. Its trace is the
  Laplacian, which the eigenvalue equation fixes: `y² tr Hess = s(s − 1)E*(ρ, s) > 0`. So
  `y²Hess E*(ρ) = ½s(s − 1)E*(ρ, s)·id`, positive definite: **ρ is a strict local minimum for every `s > 1`**, from
  local data alone `[hand]`, `[script]`. Rankin–Cassels–Ennola–Diananda make it global `[source, P]`.
- At i, `θ = 180°` and `2θ ≡ 0`: the symmetry gives no constraint on the trace-free part. The trace is still
  `s(s − 1)E*(i, s) > 0`, but the sign of each eigenvalue needs global information; numerically, and by Bétermin, i
  is a saddle.

This is the smooth counterpart of stages 2–3: the systole has no Hessian at ρ, but six shortest vectors whose
gradients span the plane (rank 2, a maximum), and at i four whose gradients are antiparallel (rank 1, a saddle).
An orbifold point of order 3 forces an isotropic Hessian; one of order 2 forces only a critical point. And
`E*` is a decreasing function of the lengths, so the roles flip: the systole's maximum is `E*`'s minimum.

**2. The node in the same function.** At `s = 1`: `E*(τ, s) = π/(s − 1) + C(τ) + O(s − 1)` with
`C(τ) = 2π(γ − log 2) − (π/6) log(y⁶|Δ(τ)|) = 2π(γ − log 2) − π log det′Δ_τ`. The derivation from the corpus's
Fourier expansion `[hand]`: the constant term `2ζ(2s)y^s → π²y/3`; the second term
`2√πΓ(s − 1/2)ζ(2s − 1)y^{1−s}/Γ(s) = π/(s − 1) + 2πγ − 2π log 2 − π log y + O(s − 1)` (with
`Γ′(1/2)/Γ(1/2) = −γ − 2 log 2`); the Bessel terms at `s = 1` (`K_{1/2}` is elementary) sum to
`−4π ∑ log|1 − qᵏ| = −4π log|η| − π²y/3`. The eigenvalue equation at order `(s − 1)⁰` gives `ΔC = π`, that is
`Δ log(y⁶|Δ|) = −6`, and the same symmetry argument makes `y²Hess C(ρ) = (π/2)·id`. So `y⁶|Δ|` (equivalently the
determinant of the Laplacian of the flat torus) has a strict local maximum at ρ, a saddle at i, and, towards the
cusp, `y⁶|Δ| ∼ y⁶|q| → 0`: `Δ(q) = q + ⋯` has a simple zero at the node, the Tate discriminant of stage 5(a).

| Point | What `E*(·, s)` sees | What `C = −(π/6) log(y⁶|Δ|) + const` sees | Grade |
|---|---|---|---|
| ρ (orbifold, order 3) | critical; Hessian `½s(s − 1)E*·g`, minimum | Hessian `(π/2)g`, minimum (maximum of `det′Δ`) | `[Lean]` (critical), `[hand]`, `[script]`, `[source, P]` (global) |
| i (orbifold, order 2) | critical; saddle | saddle | `[Lean]` (critical), `[script]`, `[source, P]` (Bétermin) |
| `q = 0` (the node) | `E* ∼ 2ζ(2s)y^s → ∞` | `C ∼ (π/6)·2πy → ∞`; `Δ` has a simple zero | `[Lean]` (`sys → 0`, stage 5(a)), `[script]` |

*Physical reading (an analogy).* `det′Δ_τ` is the one-loop partition function of a free boson on the torus (Ray–Singer
torsion; Polchinski, vol. 1, §7.2 `[memory]`). Kronecker's formula says that the Epstein zeta function at its pole
remembers this determinant, and the hexagonal torus extremises it.

**3. The author's question: whether the Mellin transform that passes between the theta function and the zeta
function is also a Möbius transformation.** The
Mellin transform is an integral transform, not a Möbius map. But it is the change of
variables in which the Möbius involution `S` becomes the reflection `s ↦ 1 − s`, and the Laplacian on moduli becomes
multiplication by `s(s − 1)`. Three steps:
- (i) For the theta function of the torus, `Θ_z(t) = ∑_p e^{−πtℓ_p(z)}`, the identities `|∇ℓ|² = ℓ²` and `Δℓ = 2ℓ`
  give `Δ(φ ∘ ℓ) = φ″(ℓ)ℓ² + 2φ′(ℓ)ℓ`. With `φ = e^{−πtℓ}` this is **`Δ_zΘ_z(t) = ∂_t(t²∂_tΘ_z(t))`**: on theta
  functions the Laplacian of the moduli space acts as a scaling operator in the heat time `t` `[hand]`, `[script]`.
- (ii) The Mellin transform diagonalises scaling: `t∂_t ↦ −s`, so `∂_t t²∂_t = (t∂_t)(t∂_t + 1) ↦ s(s − 1)`. This
  is why `ΔE* = s(s − 1)E*`: the eigenvalue is the Mellin symbol of the scaling operator.
- (iii) Poisson summation gives `Θ_z(1/t) = tΘ_z(t)` (S27, `[Lean]`): the inversion `t ↦ 1/t` of the scaling line
  with a weight. Under Mellin it becomes `s ↦ 1 − s`, which preserves the symbol: `(1 − s)(−s) = s(s − 1)`.
  The functional equation and the eigenvalue equation are compatible for this reason.

Riemann's split of the Mellin integral at `t = 1` is a split at a fixed point. For Jacobi's `ϑ(τ) = ∑ e^{πin²τ}`,
`t ↦ 1/t` on the imaginary axis `τ = it` is the Möbius map `S` itself, and `t = 1` is its fixed point i, the square
torus, the orbifold point that is S45's saddle. Script H reproduces `ξ(s)` from the split. For the torus's theta
function `t` is a scale, not a point of ℍ, but the inversion has the same fixed point `t = 1` for every `z`, because
in the plane every lattice of area 1 is congruent to its dual (S42 `EpsteinZeta/PlanarLattice.lean`).

**4. Direct sums: theta factors, Epstein zeta does not.** `Θ_{L⊕M} = Θ_LΘ_M` (S44 `siegelTheta_orthSum`; the
split in every genus). The Mellin transform of a product is a convolution, not a product, so
`Z_{L⊕M} ≠ Z_LZ_M`. Example: `Z_{ℤ²}(2) = 6.0268…` but `Z_ℤ(2)² = (2ζ(4))² = 4.6857…` `[script]`. The factorisation
`Z_{ℤ²}(s) = 4ζ(s)L(s, χ₋₄)` (S27 `realEisenstein_I`) does exist, but it comes from unique factorisation in `ℤ[i]`,
not from `ℤ² = ℤ ⊕ ℤ`. For Siegel Eisenstein series, the restriction to block-diagonal matrices is Garrett's pullback
formula, a sum over eigenforms rather than one product `[memory]`. The split belongs to theta; the Epstein zeta
function sees a sum of blocks only through a convolution.

**S45 stage 8 complete** (25 Nov 2026).
