# S42 progress

Started 25 Nov 2026. Notes: `docs/batches/S42-notes.md`. Evidence: `docs/batches/S42-evidence.md`,
`scripts/numerics/s42_evidence.py` (run at the start of stage 0: exits 0).

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been
run. `[source]` read in a source named in "Sources" (PRIMARY = the paper or its abstract; SECONDARY = a
survey or later paper). `[memory]` from memory, not yet checked.

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 0. Prior art and library scan | **done 25 Nov 2026** | this file | see git log |
| 1(a). Ideal classes as lattices: reduced forms, class numbers, `ζ_K` as a sum over classes, genus characters, `D = −23, −31, −59` | **done 25 Nov 2026** | scripts/numerics/epstein_class_group.py | see git log |
| 1(b). Lean: every lattice of the plane is similar to its dual; `Λ_L(1 − s) = covol(L)^{2s−1}Λ_L(s)`; ideal lattices | **done 25 Nov 2026** | tau-track/TauTrack/EpsteinZeta/PlanarLattice.lean | see git log |
| 1(c). Lean: the partial zeta function of a class = `N(J)^s/w ·` Epstein zeta of the ideal lattice; `ζ_K` and `L(s, χ)` as sums over classes; functional equation and residue of `L(s, χ)` | **done 25 Nov 2026** (the `D = −20` instance is script only) | tau-track/TauTrack/EpsteinZeta/ClassZeta.lean; part F of scripts/numerics/epstein_class_group.py | see git log |
| 2. Symmetry is not stability: zeros of `Z_{x²+5y²}` off the line | **done 25 Nov 2026** | scripts/numerics/epstein_offline_zeros.py | see git log |
| 2(b). Certified enclosures: the 13 zeros of `Z_{x²+5y²}` with `Re s > 1/2`, `Im s ≤ 100`, each the unique zero in a disc of radius `10⁻⁶` (ball arithmetic in correctly rounded decimal, Euler–Maclaurin with remainder bound, Rouché with Cauchy estimates) | **done 25 Nov 2026** | scripts/numerics/epstein_certified_zero.py | see git log |
| 3(a). Harmonic twists of the Epstein zeta function of `ℤ[i]` are Hecke L-functions; Hurwitz numbers; `L(ψ², 3) = ϖ⁴/(16π)` numerically | **done 25 Nov 2026** | scripts/numerics/harmonic_twists.py | see git log |
| 3(b1). Lean: theta inversion with the harmonic polynomial `αⁿ` on `ℤ[i]`: `θ_n(t) = (−i)ⁿ t^{−(n+1)} θ_n(1/t)`; `θ_n = 0` unless `4 ∣ n` | **done 25 Nov 2026** | tau-track/TauTrack/HeckeCharacters/GaussTheta.lean | see git log |
| 3(b2). Lean: the Mellin transform of `θ_n`: `Λ_n` entire, `Λ_n(n + 1 − s) = (−i)ⁿΛ_n(s)`, `Λ_n = π^{−s}Γ(s)Z_n` for `Re s > n/2 + 1`; `Λ₄(5 − s) = Λ₄(s)` | **done 25 Nov 2026** | tau-track/TauTrack/HeckeCharacters/GaussPowerL.lean | see git log |
| 3(b3). Lean: `∑ψ(α)²/|α|^{2s} = (1 + 4·2^{−s})·Z₄(s)` for `Re s > 3`; `(1 + 4·2^{−s})Λ₄(s)` entire: the continuation of `L(ψ², s)` | **done 25 Nov 2026** (`L(ψ, s)` itself: stage 3(b4)) | tau-track/TauTrack/HeckeCharacters/GaussPsiSquared.lean | see git log |
| 3(b4). Lean: theta inversion for `ψ` (`S(t) = 8(4t)^{−3}S(1/(4t))`, Poisson summation shifted by `½`); `Λ_ψ` entire, **`Λ_ψ(3 − s) = Λ_ψ(s)`**, `Λ_ψ(s) = 2^sπ^{−s}Γ(s)Z_ψ(s)` for `Re s > 2`: the continuation and functional equation of `L(ψ, s)` (`η(4z)⁶`) | **done 25 Nov 2026** | tau-track/TauTrack/HeckeCharacters/GaussPsiL.lean; scripts/numerics/psi_theta_inversion.py | see git log |
| 3(c). Lean: `Re θ₄(t) > 0` for all `t > 0`, so `Λ₄(σ) > 0` at real `σ`; **`L(ψ², 3) ≠ 0`** (by positivity on the real axis, not by the `3–4–1` inequality) | **done 25 Nov 2026** (the line `Re s = 3` off the real axis is not covered) | tau-track/TauTrack/HeckeCharacters/GaussNonvanishingReal.lean; scripts/numerics/gauss_theta_positivity.py | see git log |
| 4. Periods: 42 critical values of six Hecke L-functions of `ℚ(i)` as `r·πᵐ(ϖ/π)^{k−1}`, `r ∈ ℚ`; Kronecker's limit formula and Chowla–Selberg at `z = i`; Deligne's conjecture for `T` stated; gamma factors from Hodge numbers | **done 25 Nov 2026** (script only; no Lean in this stage) | scripts/numerics/lemniscate_periods.py | see git log |
| 5(a). The Siegel tower of `ℤ[i]` and `ℤ[ρ]`: the degree-two identity, `Φ`, degree three, the Koecher–Maass series `= ζ(2s)ζ(2s − 1)` split by conductor into `ψ_K(f)f^{−2s}ζ_K(2s)` | **done 25 Nov 2026** | scripts/numerics/siegel_tower_gauss.py | see git log |
| 5(b). Lean: the bijection `(α, β) ↦ (α, αβ̄)`; `r_2(a b; b c) = #{α : Nα = a, α ∣ b + di} + #{α ∣ b − di}`; `Φ`; the link to `Siegel.repNumber` of `gaussLat` | **done 25 Nov 2026** | tau-track/TauTrack/SiegelDiagonal/GaussianTheta.lean | see git log |
| 5(c). `E₈ ⊕ E₈` and `D₁₆⁺`: equal in degree ≤ 3, differ in degree 4 by the Schottky form (stated with sources); root-tuple counts in degrees 1–4 | **done 25 Nov 2026** | scripts/numerics/e8e8_d16.py | see git log |
| 6(a). Lean (`decide`): the 21 characters of the Fermat quartic, levels 1/19/1, the action of `(ℤ/4)ˣ`, `T = {(1,1,1,1), (3,3,3,3)}`; in general `⟨−a⟩ = m − ⟨a⟩` | **done 25 Nov 2026** | tau-track/TauTrack/FermatVarieties/Characters.lean, FermatVarieties/QuarticSurface.lean | see git log |
| 6(b). Script: `#X(𝔽_p)` from 21 exact Jacobi-sum terms; `j(1,1,1,1) = J(χ,χ)² = π² = ψ(π)`; the NS and `T` traces | **done 25 Nov 2026** | scripts/numerics/fermat_jacobi.py | see git log |
| 6(c). Script: Pham's polyhedron `μ₄ ∗ μ₄ ∗ μ₄` (12, 48, 64), `H₂ = ℤ²⁷` by Smith normal form, `27 = 21 + 6` characters; `∫_Δ ω = ϖ²/(2√2)`, Pham's cycle `−ζ₈ϖ²`; Deligne for `T` by hand, up to `ℚ̄^×` | **done 25 Nov 2026** | scripts/numerics/pham_polyhedron.py | see git log |
| 7. Gluing: `NS` (disc −64, `(ℤ/8)²`) `⊕ T = diag(8,8)` `⊂ H²` (the K3 lattice), `σ` glues; Hodge classes in `T ⊗ T`: `c = 64` (in `T ⊗ T`), `c = 1` (`T ⊗ T`-parts); 69 / 0 classes with `½G·G ≤ 24` | **done 25 Nov 2026** | scripts/numerics/fermat_glue.py | see git log |
| 8(a)(b). The fourfold: `P·P = 7`, `P·P′ = −2` from Chern classes and from `H² = ` four planes; the Galois character `(142, 0, 42, 0)` from level-3 characters (`j(a) = p²(2/p)^{n₁(a)}`) | **done 25 Nov 2026** | scripts/numerics/fermat_fourfold.py (parts A, B) | see git log |
| 8(c)(d). Type `(3,1)`: `j(a) = pπ²(2/p)^{n₁(a)}`, so 15 characters carry `ψ`, 6 carry `ψχ₈`, `s = 15 + 6(2/p)`; `L(H⁴(Y), s) = ζ(s−2)^{46}L(s−2,χ₋₄)^{46}L(s−2,χ₈)^{25}L(s−2,χ₋₈)^{25}L(η(4z)⁶, s−1)^{15}L(η(4z)⁶⊗χ₈, s−1)⁶` at all odd `p < 1000`; poles 46/92/142 | **done 25 Nov 2026** | scripts/numerics/fermat_fourfold.py (parts C, D) | see git log |
| 8(e). Plane lattice `1¹⁰⁰2²4⁴8³⁰16⁴32²`, `det = 2¹²⁶` (2-adic Smith form + coprime minors); Lean `decide`: 183 characters, 21/141/21, 91/50 by parity of 1s, middle level Galois-stable (general `m = 2k`); Shioda and Ran stated | **done 25 Nov 2026** | scripts/numerics/fermat_fourfold.py (part E); tau-track/TauTrack/FermatVarieties/QuarticFourfold.lean | see git log |
| 9(a). Lean: `hodgeClasses hs k` on TauCeti's `HodgeStructure`; `F^k` criterion at `n = 2k`; none off the middle or in odd weight; saturated; none for `siegelHodgeStructure Z` | **done 25 Nov 2026** | tau-track/TauTrack/HodgeStructures/HodgeClasses.lean, HodgeStructures/WeightOneNoClasses.lean | see git log |
| 9(b). Lean: weight-two K3-type structure on `Λ²ℤ⁴` from `Ω`; Hodge classes `= {x ∧ Ω = 0}`; at `Z = i·1₂`, `Ω₀ = ω₁∧ω₂` with `ω₁, ω₂ ∈ H^{1,0}(siegelHodgeStructure)`, Hodge classes `v₁₂ = v₃₄`, `v₁₄ = v₂₃`, rank 4 | **done 25 Nov 2026** (the structure on `Λ²` is built from `Ω`, not as a functorial exterior power) | tau-track/TauTrack/HodgeStructures/WeightTwoPlucker.lean, HodgeStructures/SiegelHOneZero.lean | see git log |
| 9(c). Lean: weight-`2w` structures with `h^{2w,0} = 1` from an isotropic `Ω`; `T` (no Hodge classes, CM by `i`); `T ⊗ T` with `Ω = ω ⊗ ω`: Hodge classes `x₁₁ = x₂₂`, `x₂₁ = −x₁₂`, rank 2 | **done 25 Nov 2026** (`T ⊗ T` built from `ω ⊗ ω`, not via TauCeti's tensor product) | tau-track/TauTrack/HodgeStructures/IsotropicLine.lean | see git log |
| 9(d). Lean: `2 + 400 + 2 = 404` from Künneth pieces | **done 25 Nov 2026** (direct sums of TauCeti Hodge structures; pure `(k,k)` and `(k+1,k−1)+(k−1,k+1)` pieces; the model has 404 Hodge classes; the geometric input is the named hypothesis `hKunneth`) | tau-track/TauTrack/FermatVarieties/KunnethCount.lean, scripts/numerics/kunneth_count.py | see git log |
| 10. Dictionary: 30 entries in four sections (characters and L-functions; lattices and theta series; Hodge theory and motives; periods), each with definition, our example and a tag | **done 25 Nov 2026** | docs/DICTIONARY.md, scripts/numerics/dictionary_examples.py | see git log |

## Stage 0: prior art and library scan

### 0.1 What the scan changes in the plan

The local TauCeti pin (83769e4) already has much of the algebraic frame for stages 1, 4, 6, 7 and 9.
What is missing is each bridge to our analytic results. Per stage:

| Stage | Already in Mathlib / TauCeti (local pin) | Still to do |
|---|---|---|
| 1 | Mathlib `mixedEmbedding.idealLattice` (a full lattice; `covolume_idealLattice`). TauCeti: `rayClassCoeff (Modulus.one K) c` and its Dirichlet series (the partial zeta function of an ideal class, `LFunctions/DedekindZeta/PartialZeta.lean`); `LSeries_rayClassCoeff_one_eq_tsum_idealSet` (partial zeta `= N(J)^s/w · ∑_{x ∈ σ(J) ∩ cone} N(x)^{−s}`, `UnitQuotient.lean`); `L(s, χ) = ∑_c χ(c) ζ(s, c)` and its inverse on `Re s > 1` (`Hecke/Orthogonality.lean`); `mixedDual_idealLattice` and `covolume_idealLattice_dual` (the Euclidean dual of an ideal lattice is the lattice of the trace-dual ideal, `CanonicalEmbedding/TraceDual.lean`); positive definite form classes ≃ Picard group (`BinaryQuadraticForm/Ideal/PicEquivalence.lean`, after Cox, Thm 7.7). | For `K` imaginary quadratic: the cone is all of the lattice minus 0, and `N(x) = ‖x‖²` (our `mixedInner_self_eq_norm`), so the partial zeta function is `N(J)^s/w · epsteinZeta(σ(J))`. Then continuation and functional equation from our `epsteinFEPair`. No continuation or functional equation of a partial zeta function or of a Hecke L-function was found in the local pin (the files `Hecke/Basic.lean`, `Hecke/Primitive.lean` define `heckeLFunctionC` as a canonical continuation "whether or not a continuation to the plane exists"). |
| 2 | Mathlib `hardyZ`, Dirichlet L-functions. | Numerics only. |
| 3 | TauCeti: harmonic polynomials as algebra (`RingTheory/MvPolynomial/Harmonic.lean`, `Harmonic/Orthogonal.lean`, `Analysis/MvPolynomial/Laplacian.lean`, `Sphere.lean`); `LFunctions.Grossencharacter K 𝔪` (algebraic Hecke character presented at a modulus, with `unitaryWeight` and `infinityType`). | Theta inversion with a harmonic polynomial: not found (no hit for "harmonic" under `NumberTheory/ModularForms/` or `LFunctions/Theta/`). `ψ` as a `Grossencharacter`: the S41 open problem, now with a target structure. |
| 4 | TauCeti `Analysis/SpecialFunctions/EllipticIntegral/Lemniscate.lean`: `lemniscateConstant`, `lemniscateConstant_eq_beta`, `lemniscateConstant_eq_Gamma` (`ϖ = Γ(1/4)²/(2√(2π))`), `lemniscateConstant_eq_pi_div_agm`; `Gauss.lean` (`K(k) = π/(2·agm 1 √(1 − k²))`). Mathlib `Analysis/SpecialFunctions/ArithmeticGeometricMean.lean`. | No Kronecker limit formula, no Chowla–Selberg, no link from `ϖ` to an L-value or to `E₄(i)`. |
| 5 | Nothing on Siegel theta series or Koecher–Maass series outside our own `TauTrack/Siegel/`. | All of it. |
| 6 | Mathlib `NumberTheory/JacobiSum/Basic.lean` (`jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum`, `gaussSum_pow_eq_prod_jacobiSum`); TauCeti `JacobiSum/Quartic.lean` (`−χ(−1)J(χ, χ)` is primary modulo `(1 + i)³`), `GaussSum/Stickelberger.lean`. TauCeti simplicial complexes: `AlgebraicTopology/SimplicialComplex/` with `Join/`, `ChainComplex.lean` (ordered simplicial chains), `Collapse/`. | No Fermat or diagonal hypersurface, no point counts by Jacobi sums. Pham's polyhedron as a join of finite sets is within reach of `SimplicialComplex/Join`. |
| 7 | TauCeti `LinearAlgebra/IntegralLattice/Discriminant/` (discriminant group, bilinear and quadratic forms, `Smith.lean`), `Overlattice/` (intermediate lattices `L ≤ M ≤ L^∨` ≃ subgroups of the discriminant group; isotropic subgroups; `Graph.lean`), `LinearAlgebra/Matrix/SmithNormalForm/`. | The instance: `NS` and `T` of the Fermat quartic. |
| 8 | TauCeti `AlgebraicGeometry/IntersectionNumber/` (curves on arithmetic surfaces: special fibres), `LowDimTopology/Plumbing/IntersectionForm.lean`. | Nothing for planes in a fourfold; no Chern classes of normal bundles. Stays numeric plus `decide`. |
| 9 | TauCeti `Geometry/Hodge/`: `HodgeStructureOn`, `HodgeStructure`, `piece`, `IsHodgeDecomposition`, `tensorProduct`, `internalHom`, `tate`, `IsPolarization`, `isMorphism_iff_mem_internalHom_piece` (morphisms = real `(0,0)` classes of the internal Hom), `WeightOne/` (complex structures ↔ weight-one structures). Ours: `Siegel/Hodge.lean` (`siegelHodgeStructure Z`). | No predicate "Hodge class of type `(p, p)`"; no exterior or symmetric power of a Hodge structure (no hit under `Geometry/Hodge/`). `Λ²` must be built, or taken as a sub-structure of the tensor square. |

### 0.2 Library searches (local, 25 Nov 2026)

Method: `ls` of `Mathlib/NumberTheory`, `Mathlib/NumberTheory/NumberField`, `TauCeti/NumberTheory`,
`TauCeti/NumberTheory/LFunctions`, `TauCeti/Geometry/Hodge` and the directories named below; then
`grep -rliE` over each library with the full list of hits (or a count by directory where the list was
long); then the module docstrings of the files named in 0.1.

| Term | Mathlib | TauCeti (local pin) |
|---|---|---|
| `idealLattice` | 5 files (`CanonicalEmbedding/Basic.lean`, `ConvexBody.lean`, `FundamentalCone.lean`, `Ideal/Asymptotics.lean`, `Discriminant/Basic.lean`) | 7 files (`CanonicalEmbedding/IdealLattice.lean`, `TraceDual.lean`, `PoissonSummation.lean`, `UnitAction.lean`, `Global/Counting/CongruenceLattice.lean`, `LFunctions/Theta/Gaussian.lean`, `MellinKernel.lean`) |
| harmonic / spherical polynomial, Hecke–Bochner | none | 8 files, none on theta series (see 0.1, stage 3) |
| Epstein | none | `LFunctions/Theta/Epstein.lean` only (plus three unrelated hits on the name) |
| Kronecker limit, Chowla, lemniscate, AGM | `ArithmeticGeometricMean.lean` | `EllipticIntegral/` (19 files incl. `Lemniscate.lean`, `Gauss.lean`, `AGM/`, `BrentSalamin.lean`); no Kronecker limit, no Chowla–Selberg |
| Hodge class | none | the phrase only, in `Geometry/Hodge/InternalHom/Basic.lean` |
| Koecher, Siegel–Weil, Siegel theta, Siegel modular | none (one unrelated hit, `HardyZ.lean`) | none (one unrelated hit, `SiegelFunction/Asymptotics.lean`) |
| Fermat curve / hypersurface / quartic, diagonal hypersurface | none | none |
| intersection number / pairing | none | 55 files, all on curves, arithmetic surfaces and low-dimensional topology (`AlgebraicGeometry/IntersectionNumber/`, `Curves/StableReduction/`, `LowDimTopology/`) |
| discriminant group / form | none | `LinearAlgebra/IntegralLattice/Discriminant/` (11 files), `Overlattice/` (10), `FiniteBilinearModule/`, `NumberTheory/ModularForms/ThetaSeries/DiscriminantGroup.lean`, `Milgram.lean` |
| Smith normal form | 5 files (`LinearAlgebra/FreeModule/PID.lean` and neighbours) | 19 files (`LinearAlgebra/Matrix/SmithNormalForm/`, `IntegralLattice/Discriminant/Smith.lean`) |
| simplicial complex | `AlgebraicTopology/SimplicialComplex/Basic.lean`, `Analysis/Convex/SimplicialComplex/` | 186 files (`AlgebraicTopology/SimplicialComplex/` with `Join/`, `ChainComplex.lean`, `Realization/`, `Subdivision/`, `Collapse/`) |
| theta series of lattices as modular forms | — | `NumberTheory/ModularForms/ThetaSeries/` (29 files): `GeneralLevel.lean` is the Hecke–Schoeneberg theorem (`ZLattice.thetaFormOfLevel`: an even lattice of rank `2k` and level `N` gives a form of weight `k` on `Γ₁(N)` with nebentypus), `Nebentypus.lean`, `Fricke.lean`, `E8.lean`, `RankSixteen.lean`, `Leech.lean` |
| binary quadratic forms | `NumberTheory/Zsqrtd/`, `SumTwoSquares.lean` | `NumberTheory/BinaryQuadraticForm/` (reduction, finiteness of classes, composition, `Ideal/ClassNumber.lean`, `Ideal/PicEquivalence.lean`, `HilbertClassPolynomial.lean`), `ClassNumberOne/HeegnerNumbers.lean` |

A search for "glue" was too broad to be useful (837 TauCeti files, mostly topology); the lattice
meaning is covered by "discriminant group" and `Overlattice/`.

Consequence worth acting on: `ZLattice.thetaFormOfLevel` in rank 2 makes the theta series of
`x² + xy + 6y²` and `2x² + xy + 3y²` modular forms of weight 1 on `Γ₁(23)` in Lean, so the identity
`θ_{Q₀} − θ_{Q₁} = 2η(z)η(23z)` could be proved by a Sturm bound (TauCeti has Sturm for finite index)
once `η(z)η(23z)` is a form at that level. Recorded as an option for stage 1; not attempted.

### 0.3 Prior art: what is in print and what was not found

The working assumption of `S42-notes.md` §2 was tested against the literature (search of 25 Nov 2026;
"not found" means not found in that search, nothing more).

| Our result | In print? |
|---|---|
| Fermat quartic fourfold: 960 planes; rank 142; `P·P′ = 7, −2, 1, 0` | **Yes.** Degtyarev–Shimada 2016 count `(2d+1)!!·m^{d+1}` standard subspaces (960). Aljovin–Movasati–Villaflor, arXiv:1711.02628, eq. (6): `P_i·P_j = (1 − (1 − d)^{m+1})/d` with `m = dim(P_i ∩ P_j)` (gives 7, −2, 1, 0 for `d = 4`); Table 1: for `(n, d) = (4, 4)` rank 142, elementary divisors `1¹⁰⁰·2²·4⁴·8³⁰·16⁴·32²`, and the planes generate the full lattice of Hodge cycles (the **integral** Hodge conjecture, by computer). `[source: PRIMARY, read 25 Nov]` |
| The same table for the surface | `(n, d) = (2, 4)`: rank 20, elementary divisors `1¹⁸·8²`, so discriminant −64 and discriminant group `(ℤ/8)²`. Agrees with S41 stage 1 and fixes the glue group for stage 7. `[source: PRIMARY]` |
| Galois character `(142, 0, 42, 0)`; 46 / 92 / 142 classes over ℚ / ℚ(i) / ℚ(ζ₈) | Not found. |
| `#Y(𝔽_p) = 1 + p + p² + p³ + p⁴ + p²(t − 1) + s·p·a_p(η(4z)⁶)`, `s = 21, 9` | Not found. The surface analogue is in print: Schütt, arXiv:1202.1066, Ex. 30: `#X(𝔽_p) = 1 + b_p + h·p + p²`, `h = 5 + 3χ₋₁(p) + 6(χ₂(p) + χ₋₂(p))`, which is S41 stage 1. `[source: SECONDARY]` |
| `L(η(4z)⁶, 2) = ϖ²/8` | **Yes.** Rogers–Wan–Zucker, arXiv:1303.2259, Thm 5 and eq. (24): `L(η⁶(4τ), 2) = Γ(1/4)⁴/(64π)`. Their Example 2 prints `L(f, 1) = Γ(1/4)⁴/(16π²)`; the value computed here is `ϖ²/(4π) = Γ(1/4)⁴/(32π²)`, half of it, and it is the value that satisfies the functional equation with their `L(f, 2)` and agrees with the 45-digit evaluation (arXiv v2 read; the published version not checked). Yang, arXiv:2004.00820, checks Deligne's conjecture for the Fermat quartic numerically. `[source: PRIMARY for L(f, 2)]` |
| `θ_{x²+xy+6y²} − θ_{2x²+xy+3y²} = 2η(z)η(23z)` and its Artin reading | **Yes.** Serre, *On a theorem of Jordan*, Bull. AMS 40 (2003) 429–440, §5.3; van der Blij 1952. `[source: PRIMARY]` |
| Degree-two theta of `ℤ[i]` counts Gaussian divisors | The statement was not found. The frame is classical: the coefficient is the number of representations of the binary form `T` by the lattice (Raum–Ryan–Skoruppa–Tornaría, arXiv:1205.6255, eq. (9)); forms of degree 2 and weight 1 are all theta series (Weissauer, Math. Z. 210 (1992)); the square-determinant condition is `det T = (det X)²·det S`. Gauss, *Disquisitiones*, arts. 157 ff. treat representation of forms by forms (text not read). |

Reading: the convolution and the tower are classical, as S42-NOTES §2 says. On the fourfold, the lattice
side (planes, intersection numbers, rank, even the integral statement) is published; the arithmetic side
(Galois character, fields of definition, point counts, the factorisation of `L(H⁴(Y), s)`) was not
found. Not finding something in one search is weak evidence; a specialist may know it.

A Lean repository exists: `github.com/BenFrohman/FermatPlanes` (Apache-2.0, created 21 Sep 2026, "planes
on the Fermat quartic fourfold with ζ⁴ = −1. Not the Hodge conjecture."). Not read beyond its description.

### 0.4 Corrections to the plan and the notes, from the source check

1. **Pham** proves that the complex of translates of one real simplex is an equivariant deformation
   retract and that the homology is the cyclic module `J/I` generated by
   `e = (1 − ω₁)⋯(1 − ω_{n+1})·(simplex)` (Théorème 1). The word "join" is Milnor's (*Singular points of
   complex hypersurfaces*, §9; not checked). Stage 6 should cite both.
2. **Hurwitz** writes `E_n` for the numbers now called Hurwitz numbers: `∑′(r + is)^{−4n} =
   (2ω)^{4n}E_n/(4n)!`, `E₁ = 1/10`, `E₂ = 3/10`, `E₃ = 567/130` (eq. (D) and Table II). These give
   stage 3(a) three values to assert, not one.
3. **Bombieri–Hejhal**: the hypotheses are GRH for each constituent and "a modest spacing hypothesis"
   on its zeros (few abnormally small gaps), with Euler products, a common functional equation,
   Ramanujan on average and Selberg orthogonality. It is not a pair-correlation hypothesis.
4. **Shioda–Ran**: Ran's Theorem 4.9 is stated for prime degree; the degree-4 case is quoted from
   Shioda (Math. Ann. 245 (1979) 175–184; one search result gave the pages as 175–198) through
   da Silva's notes, arXiv:2101.04739 Thm 2.6 and arXiv:2105.04695 Thm 2.26. For `(n, d) = (4, 4)` the
   stronger integral statement is Aljovin–Movasati–Villaflor's.
5. **The Hodge-type rule** `⟨a⟩ = ∑aᵢ/m` was not found in Shioda–Katsura §3 (which has the zeta
   function as a product over characters of `1 − j(a)T`); da Silva attributes it to Ran and Shioda.
6. **Stage 8(e)** has a target: the plane lattice of `Y` should have discriminant
   `2²·4⁴·8³⁰·16⁴·32² = 2¹²⁶`.
7. **Stage 7** can start from published data: `disc NS = −64`, glue group `(ℤ/8)²`, `T = diag(8, 8)`.

### 0.5 Remote scan (25 Nov 2026): what exists outside our pin

Scope: TauCeti `main` (55ade22, 25 Nov; Lean v4.37.0-rc1; tau-track is on v4.36.0-rc2 with the pin
83769e4; about 13,000 Lean files are newer than the pin), AxiomMath (Stacks, Weil, MMP, CFSG,
DedekindZetaZeroFree, TernaryPoly), PNT+, `leanprover-community/riemann-hypothesis`,
`Paul-Lez/HodgeConjecture`, open Mathlib and TauCeti pull requests. Path listings were complete for
every repository; declarations were read in about 110 files, the rest is by path name. GitHub code
search does not index the riemann-hypothesis repository. The four TauCeti statements marked ✓ were
re-read on `main`.

| Stage | Upstream or elsewhere (not at our pin) |
|---|---|
| 1 | **TauCeti `main`, `LFunctions/DedekindZeta/CompletedPartialZeta.lean`** ✓: `completedPartialZeta I`, `completedPartialZeta_one_sub : completedPartialZeta I (1 − s) = completedPartialZeta (FractionalIdeal.dualEquiv ℤ ℚ I) s`, `completedDedekindZeta_eq_sum_completedPartialZeta`, `analyticAt_completedPartialZeta_iff`, the residue. This is the continuation and functional equation of the partial zeta function of every ideal class of every number field. Also new: `BinaryQuadraticForm/GenusCharacter`, `Ideal/ComplexLattice.lean` (`complexOrderIdeal f D ⊂ ℂ`). DedekindZetaZeroFree (Apache-2.0, Lean v4.35.0-rc3): `partialDedekindZeta`, `hasMellin_classTheta`, `topRayClassEquivClassGroup`. Open Mathlib PRs #45713, #46355, #46387, #46389, #46394 move covolume from `ZLattice` to `Submodule.covolume`. |
| 3 | **TauCeti `main`, `LFunctions/Theta/Harmonic.lean`** ✓: `tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual` (theta inversion with weight `z^k` or `z̄^k` at the complex places, any full lattice of the mixed space, shifted) and `mixedFourier_harmonicFactor_mul_archGaussian`. At our pin: `Analysis/SpecialFunctions/Gaussian/Harmonic.lean` (`fourier_complexHarmonicMonomial_mul_cexp_neg_mul_norm_sq`, on `ℂ`). New upstream: `Grossencharacter/{Harmonic, Theta, GaussSum, Conductor}.lean`, `Hecke/LogDeriv.lean` (`threeFourOne_re_neg_logDeriv_LSeries_nonneg`). On `main` there is still no continuation, functional equation or non-vanishing theorem for `heckeLFunctionC`; open TauCeti PRs #43130 (`Hecke/Nonvanishing.lean`), #43188, #42121, and **#42178 (Grössencharaktere of `ℚ(i)`)**. DedekindZetaZeroFree: `heckeFunctionalEquation`, `heckeL_ne_zero` (ray class characters, so finite order: non-vanishing for `Re s > 31/32`). riemann-hypothesis (no licence): `continuation_ne_zero_of_one_le_re` for every unitary idele-class character, the only place that covers `ψ²`. |
| 4 | No Kronecker limit formula or Chowla–Selberg in TauCeti. riemann-hypothesis has `KroneckerLimit : Prop` (a statement) and a file on Chowla–Selberg mean log periods (names only). |
| 5 | Nothing on Siegel theta series of degree `g` in TauCeti. riemann-hypothesis has a directory `SiegelThetaTransformation/` (247 files, hermitian setting; names only). |
| 6, 8 | **TauCeti `main`, `NumberTheory/JacobiSum/Diagonal.lean`** ✓: `card_sum_mul_pow_eq`, the number of solutions of `∑ aᵢxᵢ^{dᵢ} = b` over a finite field as `q^{n−1}` plus a sum of multiple Jacobi sums (Weil 1949 in Lean), with `JacobiSum/Multiple.lean` (`multiJacobiSum`). AxiomMath Stacks: `ProjectiveSpace/FermatQuartic/` (`fermatQuartic k` is smooth with trivial dualizing module; no point counts). `BenFrohman/FermatPlanes` (Apache-2.0): the planes lie on the fourfold. Intersection theory: Stacks has a Chow ring, Chern classes and an excess intersection formula (`Chow/BivariantLemmas/ExcessIntersectionFormula.lean`); MMP has the Hodge index theorem on surfaces; nothing specific to fourfolds. |
| 7 | **TauCeti `main`, `LinearAlgebra/IntegralLattice/Overlattice/Embedding.lean`** ✓: `nonempty_discriminant_neg_isometry_iff_exists_primitive_overlattice` (Nikulin: an even unimodular overlattice of `L ⊕ M` in which both are primitive exists iff the discriminant forms are anti-isometric), with `FiniteBilinearModule/NikulinDecomposition.lean` and `IntegralLattice/PrimitiveEmbedding.lean`. |
| 9 | No Hodge-class predicate and no exterior powers of Hodge structures on TauCeti `main`. New there: `Geometry/Hodge/MumfordTate.lean`, `DeligneTorus.lean`, `NumberField/CMType/`. `Paul-Lez/HodgeConjecture` is **Apache-2.0** (NOTICE: "Copyright 2026 The Formal Conjectures Authors"); its abstract definition is `HodgeStructure.Pure.hodgeClasses p H := Submodule.comap (ofBase ℚ V) ((H.piece p p).restrictScalars ℚ)` (`Lemmas/LinearAlgebra/HodgeStructure.lean`). It may be used as a model with attribution. |
| 2 | TauCeti `main`: `LFunctions/Zeros/` (`zeroCountingFunction`, `AllOnCriticalLine`, `HeckeGRH` as a statement). PNT+: `RectangleArgumentPrinciple.lean`. Nothing anywhere on zeros of linear combinations of L-functions. |

### 0.6 Plan adjustments and one decision for the author

- **Stage 1(b) is no longer a new Lean result in general.** TauCeti `main` has the functional equation
  of every partial zeta function. On our pin the stage still does something that is not upstream: it
  identifies the partial zeta function of a class of an imaginary quadratic field with the Epstein zeta
  function of the ideal lattice (`N(J)^s/w · Z_{σ(J)}(s)`) and gets the functional equation from
  `epsteinFEPair`. It is to be written and described as the Epstein route to a result TauCeti has.
- **Stage 3(b)** on our pin starts from `fourier_complexHarmonicMonomial_mul_cexp_neg_mul_norm_sq`;
  the lattice statement is upstream. Same wording rule.
- **Stage 3(c)**: `ψ²` has infinite order, so DedekindZetaZeroFree's `heckeL_ne_zero` does not apply;
  only the riemann-hypothesis corpus covers it, and it has no licence.
- **Stage 9(a)** may follow `Pure.hodgeClasses`, with the Apache-2.0 attribution in the file header.
- **Decision for the author (not taken during S42):** moving the TauCeti pin from 83769e4 to `main`
  would bring `CompletedPartialZeta`, `Theta/Harmonic`, `JacobiSum/Diagonal`, the Nikulin overlattice
  theorem, `CMType` and `MumfordTate`. The cost is a toolchain change (v4.36.0-rc2 → v4.37.0-rc1) and a
  rebuild and repair of all of tau-track against about 18,000 changed upstream files. S42 stays
  on the present pin. **Taken by the author, 25 Nov 2026 (after S42):** the pin moved to TauCeti `main`
  at `522d48f` (Lean v4.37.0-rc1); the S42 entries below describe the work as done on `83769e4`.

## Stage 1(a): ideal classes as lattices (script, 25 Nov 2026)

`scripts/numerics/epstein_class_group.py`, standard library, under a second, exits 0. Everything in
this section is `[script]` unless tagged otherwise.

### Definitions

- A **binary quadratic form** is `Q(x, y) = ax² + bxy + cy²` with integers `a, b, c`, written
  `(a, b, c)`. Its **discriminant** is `D = b² − 4ac`. It is **positive definite** when `D < 0` and
  `a > 0`, and **primitive** when `gcd(a, b, c) = 1`.
- A positive definite form is the same thing as a lattice in the plane with a chosen basis `v₁, v₂`:
  `Q(x, y) = ‖xv₁ + yv₂‖²`, with Gram matrix `(a, b/2; b/2, c)` and covolume `√|D|/2`.
- Two forms are **properly equivalent** when one is the other after a change of basis in `SL(2, ℤ)`
  (the same lattice with another oriented basis). Each class has exactly one **reduced** form:
  `|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`.
- The **class number** `h(D)` is the number of classes of primitive forms of discriminant `D`. A
  discriminant is **fundamental** when it is the discriminant of a quadratic field `K = ℚ(√D)`; then
  the classes of forms correspond to the ideal classes of `K` and form the same finite abelian group,
  the **class group** `Cl(K)` (Gauss composition; in TauCeti, `PicEquivalence.lean`). `[source]`
- `r_Q(n)` is the number of `(x, y) ∈ ℤ²` with `Q(x, y) = n`. The **Epstein zeta function** of `Q` is
  `Z_Q(s) = ∑′ Q(x, y)^{−s} = ∑_n r_Q(n) n^{−s}`.
- `χ_D` is the **Kronecker symbol** `(D/·)`, the quadratic Dirichlet character of `K`. `w` is the
  number of units of `K`: 6, 4, 2 for `D = −3`, `−4`, other.
- The **partial zeta function** of an ideal class `A` is `ζ(s, A) = ∑_{𝔞 ∈ A} N(𝔞)^{−s}`. For the
  form `Q` matching the class, `Z_Q(s) = w·ζ(s, A)`: an ideal of norm `n` in the class is a value
  `n` of `Q`, counted once for each unit.
- A **class group character** is a homomorphism `χ : Cl(K) → ℂˣ`. Its L-function is
  `L(s, χ) = ∑_A χ(A) ζ(s, A)`. In modern terms `χ` is an unramified Hecke character of finite order
  [a character of the ideal class group], and by class field theory a one-dimensional representation
  of `Gal(H/K)`, `H` the Hilbert class field.

### Results

A. **Reduced forms and class numbers** for all 50 discriminants `−100 ≤ D < 0` (132 reduced forms).
   The counts equal Dirichlet's class number formula `h = −(w/2|D|) ∑_{n<|D|} n·χ_D(n)` at the 31
   fundamental discriminants, and `h(D_K f²) = h(D_K)·f·∏_{p∣f}(1 − χ_{D_K}(p)/p)/[𝒪_K^× : 𝒪^×]` at the
   others.
B. **`ζ_K` is the sum over the classes**: `∑_Q r_Q(n) = w·(1 ∗ χ_D)(n)` for the 31 fundamental `D`,
   `n ≤ 400`. As Dirichlet series: `∑_Q Z_Q(s) = w·ζ(s)L(s, χ_D) = w·ζ_K(s)`.
C. **Genus characters (Kronecker).** For `D = D₁D₂` with `D₁, D₂` coprime fundamental discriminants,
   `χ(Q) = χ_{D₁}(m)` for any `m` represented by `Q` and prime to `2D` is a well-defined class
   character, and `∑_Q χ(Q) r_Q(n) = w·(χ_{D₁} ∗ χ_{D₂})(n)`: 18 pairs `(D; D₁, D₂)` with `|D| ≤ 100`,
   `n ≤ 400`. As L-functions: `L(s, χ) = L(s, χ_{D₁})L(s, χ_{D₂})`. A class character of order 2 is
   still built from Dirichlet characters.
D. **Class number 3: the first L-functions that are not Dirichlet.** For `D = −23, −31, −59` there
   are three classes `Q₀` (principal), `Q₁`, `Q₂`, with `r_{Q₁} = r_{Q₂}` (mirror images). The cubic
   class character has `L(s, χ) = ½(Z_{Q₀} − Z_{Q₁})`, with coefficients `a_n = (r_{Q₀}(n) − r_{Q₁}(n))/2`.
   Asserted for `n, p ≤ 400`: `a_n` is multiplicative, and for `p ∤ D`,
   `a_p = #{roots of f mod p} − 1`, where `f = x³ − x − 1`, `x³ + x + 1`, `x³ + 2x + 1` has
   discriminant `D`. So `a_p ∈ {2, 0, −1}` is the trace of Frobenius in the 2-dimensional
   representation of `S₃ = Gal(H/ℚ)`: `L(s, χ)` is at once a Hecke L-function of `K` and an Artin
   L-function of `ℚ` of dimension 2. For `D = −23`, `a_n` is the coefficient of `qⁿ` in `η(z)η(23z)`
   (Serre 2003, §5.3 `[source]`).
E. **Each class is its own dual.** With `Q̃ = (2/√|D|)·Q` (covolume 1), `θ_{Q̃}(1/t) = t·θ_{Q̃}(t)` for
   all 132 reduced forms, relative error below `2·10⁻¹⁵` (floating point). Reason: the dual lattice of
   `(a, b, c)` has form `(4/|D|)·(c, −b, a)`, and `(c, −b, a)` is `(a, b, c)` after `(x, y) ↦ (y, −x)`.
   Hence each `Z_Q` has its own functional equation: `Λ_Q(s) = (√|D|/2π)^s Γ(s) Z_Q(s)` satisfies
   `Λ_Q(1 − s) = Λ_Q(s)`. This is the statement stage 1(b) proves in Lean from `epsteinFEPair`.

### Worked example: `D = −20`

Two classes: `Q₀ = x² + 5y²` (principal) and `Q₁ = 2x² + 2xy + 3y²`. `−20 = (−4)(5)`, and the genus
character is `+1` on `Q₀`, `−1` on `Q₁`.

| `n` | `r_{Q₀}(n)` | `r_{Q₁}(n)` | `2(1 ∗ χ₋₂₀)(n)` | `2(χ₋₄ ∗ χ₅)(n)` |
|---|---|---|---|---|
| 3 | 0 | 4 | 4 | −4 |
| 7 | 0 | 4 | 4 | −4 |
| 21 | 8 | 0 | 8 | 8 |

The primes 3 and 7 are values of `Q₁` only (`3 = Q₁(0, 1)`, `7 = Q₁(1, 1)`); their product 21 is a
value of `Q₀` only (`21 = 1² + 5·2² = 4² + 5·1²`). That is the group law of `Cl = ℤ/2`: non-principal
times non-principal is principal. In ideals: `(3) = 𝔭₃𝔭₃′` and `(7) = 𝔭₇𝔭₇′` with all four primes
non-principal, and `𝔭₃𝔭₇ = (1 + 2√−5)` is principal.

`D = −23`, for comparison: `a_p` for `p = 2, 3, 5, …, 61` is
`−1, −1, 0, 0, 0, −1, 0, 0, 1, −1, −1, 0, −1, 0, −1, 0, 2, 0`. The first prime with `a_p = 2` is 59:
it is the first prime modulo which `x³ − x − 1` has three roots, and the first prime other than the
ramified 23 that is a value of the principal form `x² + xy + 6y²` (`59 = Q₀(5, 2)`).

### Not done in 1(a)
Lean (1(b), 1(c)). The identity `θ_{Q₀} − θ_{Q₁} = 2η(z)η(23z)` is asserted to `n = 400`, not proved;
§0.2 records a route through `ZLattice.thetaFormOfLevel` and a Sturm bound.

## Stage 1(b): each lattice of the plane has its own functional equation (Lean, 25 Nov 2026)

`tau-track/TauTrack/EpsteinZeta/PlanarLattice.lean`. Builds (`lake build`, 21,141 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. Everything in "Results" is `[Lean]`.

### Definitions

- `K` is an **imaginary quadratic field** (in Lean: `[IsTotallyComplex K]` and `finrank ℚ K = 2`).
  Its **mixed space** [Minkowski space] is `ℝ^{r₁} × ℂ^{r₂}` with `r₁ = 0`, `r₂ = 1`: one copy of `ℂ`.
  The **Euclidean pairing** is `⟨x, y⟩ = Re(x·ȳ)` (TauCeti's `mixedInner`), and `⟨x, x⟩ = N(x)`.
- A **full lattice** `L` is a discrete subgroup that spans the plane; `covol(L)` is the area of a
  fundamental parallelogram.
- The **dual lattice** is `L^∨ = {y : ⟨x, y⟩ ∈ ℤ for all x ∈ L}` (TauCeti's `mixedDual`).
- The **quarter turn** `rot` is multiplication by `i` (`rotLin`); `rot⁻¹(L) = {y : rot y ∈ L}`
  (`rotLattice`); `a·L` is S41's `scaleLattice`.
- `Z_L(s) = ∑′ ⟨x, x⟩^{−s}` is the Epstein zeta function, continued to `ℂ ∖ {1}` (`epsteinCont`), and
  `Λ_L(s) = π^{−s}Γ(s)Z_L(s)` is its completion (`completedEpstein`), both from S41.
- For a fractional ideal `I` of `K`, the **ideal lattice** is the image of `I` in the mixed space
  (Mathlib's `mixedEmbedding.idealLattice`).

### Results

1. `exists_mixedDual_eq`: **`L^∨ = d⁻¹·rot⁻¹(L)`** for some real `d ≠ 0`. A lattice of the plane is
   similar to its dual.
2. `epsteinCont_mixedDual`: **`Z_{L^∨}(s) = covol(L)^{2s}·Z_L(s)`** for `s ≠ 1`.
3. `completedEpstein_one_sub`: **`Λ_L(1 − s) = covol(L)^{2s−1}·Λ_L(s)`** for `s ≠ 1` and
   `s ∉ {0, −1, −2, …}`. Equivalently `covol(L)^s·Λ_L(s)` is invariant under `s ↦ 1 − s`.
   `completedEpstein_one_sub_of_covolume_eq_one`: `Λ_L(1 − s) = Λ_L(s)` when `covol(L) = 1`.
4. `epsteinZeta_idealLattice`, `covolume_idealLattice_imagQuad`,
   `completedEpstein_idealLattice_one_sub`: for a fractional ideal `I`, `Z(s) = ∑ N(x)^{−s}` over
   its non-zero elements, `covol = N(I)·√|d_K|/2`, and the functional equation of item 3. So the
   Epstein zeta function of every ideal class has its own functional equation `s ↔ 1 − s`.

How the constant is found: the similarity gives `Z_{L^∨}(s) = c^{−s}Z_L(s)` with `c = d⁻²`. Comparing
residues at `s = 1` (`π·covol(L)` on the left, `c⁻¹·π/covol(L)` on the right) gives `c = covol(L)⁻²`.
No determinant or area computation is needed. Outline: `docs/PROOF-OUTLINES.md`, "S42 stage 1(b)".

Relation to what exists (§0.5): TauCeti `main` has `completedPartialZeta_one_sub`, the functional
equation of the partial zeta function of every ideal class of every number field, relating `I` to its
trace dual. The result here is for every lattice of the plane (ideals or not) and uses S41's Epstein
functional equation; for ideals of an imaginary quadratic field it is the same theorem by another
route. It is not at the pin.

### Worked example: `x² + 5y²`

`L = ℤ + ℤ√−5`, basis `b₀ = 1`, `b₁ = i√5`. Then `rot b₁ = −√5`, `d = ⟨b₀, rot b₁⟩ = −√5`, and
`covol(L) = √5 = |d|`. The dual lattice is `d⁻¹·rot⁻¹(L) = ℤ·(i/√5) + ℤ`, with form
`x²/5 + y² = (x² + 5y²)/5 = covol⁻²·Q`. The functional equation reads
`Λ_L(1 − s) = 5^{s − 1/2}·Λ_L(s)`, that is, `(√5/π)^s Γ(s) Z_{x²+5y²}(s)` is symmetric under
`s ↦ 1 − s`. The residue of `Z_L` at `s = 1` is `π/√5 ≈ 1.405`. The other class `2x² + 2xy + 3y²` has
the same covolume, the same residue and its own equation of the same shape; the two residues add to
`2π/√5 = w·Res ζ_K`, in agreement with the class number formula for `h = 2` (stage 1(a), result A).

### Not done in 1(b)
The identification of the partial zeta function of an ideal class (TauCeti's `rayClassCoeff`) with
`N(J)^s/w·Z` of the ideal lattice, and the sums over the class group: stage 1(c). The functional
equation at `s = 0, −1, −2, …`.

## Stage 1(c): partial zeta functions are Epstein zeta functions; class group L-functions (Lean, 25 Nov 2026)

`tau-track/TauTrack/EpsteinZeta/ClassZeta.lean`. Builds (`lake build`, 21,311 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. "Results" 1–6 are `[Lean]`; the worked example is `[script]`.

### Definitions

- `K` imaginary quadratic, `w` the number of roots of unity in `K` (Mathlib's `torsionOrder K`), `d_K`
  the discriminant.
- The **ideal class group** `Cl(K)` is, in TauCeti, the ray class group of the trivial modulus
  [`RayClassGroup (Modulus.one K)`]; `idealClass` sends a non-zero integral ideal to its class.
- For a class `c`, the **partial zeta function** is `ζ(s, c) = ∑_{𝔟 ∈ c} N(𝔟)^{−s}` (`Re s > 1`). In
  TauCeti it is the Dirichlet series `LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c))`: the
  coefficient of `n^{−s}` is the number of integral ideals of norm `n` in the class `c`.
- A **class group character** is a homomorphism `χ : Cl(K) → ℂˣ` [`RayClassCharacter (Modulus.one K)`];
  its L-series is `L(s, χ) = ∑_𝔞 χ(𝔞) N(𝔞)^{−s}`. In modern terms: an everywhere unramified Hecke
  character of finite order, or a one-dimensional representation of `Gal(H/K)`.
- The **fundamental cone** (Mathlib) is a set of representatives of the mixed space modulo the units
  of infinite order. TauCeti writes `ζ(s, c)` as a sum over the lattice points of `J` in that cone.
- Defined here: `partialZeta J s = N(J)^s / w · Z_J(s)`, with `Z_J` the continued Epstein zeta function
  (`epsteinCont`) of the ideal lattice of `J`; `completedPartialZeta J s = covol(J)^s / w · Λ_J(s)`;
  `classL rep χ s = ∑_c χ(c)·partialZeta (rep c) s` and `completedClassL`, for a choice `rep` of an
  integral ideal in the inverse of each class (`exists_classRep`).

### Results

1. `fundamentalCone_eq`: for imaginary quadratic `K` the fundamental cone is the whole mixed space
   minus the points of norm zero. There are no units of infinite order, so nothing is divided out.
2. `partialZeta_eq_LSeries`: **`ζ(s, c) = N(J)^s / w · Z_J(s)`** for `Re s > 1`, where `c` is the
   class of `J⁻¹`. The right side is defined for all `s` and holomorphic off `s = 1`
   (`differentiableAt_partialZeta`): it is the continuation of the partial zeta function.
3. `tendsto_partialZeta_residue`: the residue at `s = 1` is **`2π / (w √|d_K|)`**, the same for
   every class. (Ideals are equidistributed among the classes.)
4. `completedPartialZeta_one_sub`: **`ξ(1 − s, c) = ξ(s, c)`**, with
   `ξ(s, c) = (√|d_K| / 2π)^s Γ(s) ζ(s, c)` (`completedPartialZeta_eq`). Each class has its own
   functional equation.
5. `dedekindZeta_eq_sum_partialZeta`: **`ζ_K(s) = ∑_c ζ(s, c)`** for `Re s > 1`: the Dedekind zeta
   function is a sum of `h` Epstein zeta functions.
6. `classL_eq_LSeries`, `differentiableAt_classL`, `completedClassL_one_sub`,
   `tendsto_classL_residue`, `tendsto_classL_residue_of_ne_one`: for every class group character `χ`,
   **`L(s, χ) = ∑_c χ(c) ζ(s, c)`** for `Re s > 1`; the right side continues `L(s, χ)` to `ℂ ∖ {1}`;
   its completion satisfies **`ξ(1 − s, χ) = ξ(s, χ)`**; and for `χ ≠ 1`, `(s − 1)L(s, χ) → 0` at
   `s = 1` (the poles of the classes cancel, because `∑_c χ(c) = 0`).

Hypotheses in the functional equations: `s ≠ 1` and `s ∉ {0, −1, −2, …}`.

Relation to what exists: items 2 and 5 rest on TauCeti's `LSeries_rayClassCoeff_one_eq_tsum_idealSet`
and `sum_LSeries_rayClassCoeff_one`, item 6 on `sum_mul_LSeries_rayClassCoeff`, all at our pin. The
continuation and functional equation come from S41 and stage 1(b). TauCeti `main` has
`completedPartialZeta_one_sub` and `completedDedekindZeta_eq_sum_completedPartialZeta` for every number
field, from which item 6 follows by the same finite sum. No theorem stating a functional equation for
`heckeLFunctionC` was found on `main` on 25 Nov 2026 (§0.5); several open pull requests there are
about it.

### Worked example: `K = ℚ(√−5)`, `d_K = −20`, `w = 2`, `h = 2`

- Each of the two partial zeta functions has residue `2π/(2√20) = 0.702481` at `s = 1`.
- `ζ_K` has residue `2 × 0.702481 = π/√5 = 1.404963`: the class number formula `2πh/(w√|d_K|)`.
- The genus character `χ` (`+1` on the class of `x² + 5y²`, `−1` on the other) has
  `L(s, χ) = ζ(s, c₀) − ζ(s, c₁) = ½(Z_{x²+5y²} − Z_{2x²+2xy+3y²})`. Its two poles cancel
  (`tendsto_classL_residue_of_ne_one`), and its value at `s = 1` is
  `L(1, χ₋₄)·L(1, χ₅) = (π/4)·(2 log φ/√5) = π log φ/(2√5) = 0.338042`, with `φ` the golden ratio.
  The factorisation `L(s, χ) = L(s, χ₋₄)L(s, χ₅)` is asserted on coefficients (stage 1(a), C); the two
  values at 1 are asserted numerically to `10⁻⁶` (script, part F). `[script]`

So the difference of the Epstein zeta functions of the two forms of discriminant `−20`, at `s = 1`,
is `π log φ/√5`: the regulator of the real field `ℚ(√5)` appears in a statement about two positive
definite lattices.

### Not done in 1(c)
The `D = −20` instance in Lean: it needs the field `ℚ(√−5)`, its class group of order 2 and Kronecker's
genus theorem; TauCeti `main` has `BinaryQuadraticForm/GenusCharacter`, not at our pin. It is asserted by
script. That the continuation of `L(s, χ)`, `χ ≠ 1`, extends holomorphically across `s = 1` (only the
vanishing of the residue is proved). Non-vanishing of `L(1, χ)`.

## Stage 2: symmetry is not stability (script, 25 Nov 2026)

`scripts/numerics/epstein_offline_zeros.py`, standard library, double precision, about 27 seconds,
exits 0. Everything in "Results" is `[script]`: floating point with stated margins, not interval
arithmetic.

### Definitions

- `Z(s) = ∑′(x² + 5y²)^{−s}` is the Epstein zeta function of the principal form of discriminant
  `−20`, continued to `ℂ ∖ {1}` (stage 1). By stage 1(a), result C,
  **`Z = A + B`** with `A(s) = ζ(s)L(s, χ₋₂₀) = ζ_{ℚ(√−5)}(s)` and `B(s) = L(s, χ₋₄)L(s, χ₅)`.
  The other form gives `A − B`.
- An **Euler product** is a factorisation `∏_p (local factor at p)`, the analytic form of a
  multiplicative coefficient sequence. `A` and `B` have one. `Z` does not: `r_{x²+5y²}` is not
  multiplicative (`r(3)·r(7) = 0 ≠ 8 = r(21)`, stage 1(a)).
- **Symmetry**: the functional equation. For `F ∈ {A, B, Z}`, `ξ_F(s) = (√5/π)^s Γ(s)F(s)` satisfies
  `ξ_F(1 − s) = ξ_F(s)`. All three have the same one. (Stages 1(b), 1(c) prove it `[Lean]` for the
  lattice of any ideal and for any class group character of any imaginary quadratic field; the field
  `ℚ(√−5)` itself is not instantiated in Lean. The script checks it numerically for `Z`.)
- **Stability**, in the sense used here: all zeros in the strip `0 < Re s < 1` lie on the
  **critical line** `Re s = 1/2`.
- The **Hardy function** of `F` is `H_F(t) = e^{iθ(t)}F(1/2 + it)`, `θ(t) = Im log Γ(1/2 + it) +
  t·log(√5/π)`. The functional equation makes it real, so zeros on the line are sign changes.
- The **argument principle**: the number of zeros of `F` inside a closed curve (no poles inside) is
  the number of times `F` winds around 0 along the curve.

### Results (box `−1 ≤ Re s ≤ 2`, `0.05 ≤ Im s ≤ 100`)

| Function | Zeros in the box (argument principle) | Sign changes on the line | Off the line |
|---|---|---|---|
| `A = ζ·L(χ₋₂₀)` | 105 | 105 | 0 |
| `B = L(χ₋₄)·L(χ₅)` | 104 | 104 | 0 |
| `Z = A + B` | 105 | 79 | **26** |

1. Both summands have every zero on the line; their sum has 26 of 105 off it: 13 zeros with
   `Re s > 1/2` and their mirror images `1 − s̄`. The proportion on the line up to height 100 is
   `79/105 = 0.752`.
2. Each of the 13 is enclosed by a circle (radius ≤ 0.02, and at most a quarter of its distance to
   the line) on which `Z` winds once around 0, with the smallest `|Z|` on 48 sample points at least
   6.9 times the largest jump between neighbours.
3. The 13 zeros with `Re s > 1/2`:
   `0.932970 + 15.668250i`, `0.937667 + 29.983395i`, `0.696927 + 36.374064i`, `0.823187 + 44.000113i`,
   `0.634908 + 46.758409i`, `0.597437 + 52.743266i`, `0.811172 + 58.507737i`, `0.799778 + 61.140256i`,
   `0.724850 + 64.991945i`, `0.845467 + 75.340005i`, `0.807718 + 79.419545i`, `0.907993 + 89.559828i`,
   `0.850281 + 96.107171i`.
4. No zero of `Z` with `Re s ≥ 1` in this range; the largest real part is `0.937667`.

Checks of the evaluator (Euler–Maclaurin for the twenty series `∑(20m + r)^{−s}`): `ζ(2)`, Catalan's
constant, the first zero of `ζ`, the Dirichlet series of `Z` at `Re s = 4`, and the functional
equation of `Z` at five points of the strip to `6·10⁻¹³`. Independent check, outside the script
(mpmath 1.3.0, 30 digits): the first zero is `0.93296969748541410476 + 15.668249531278472362i`.

### Statements from the literature

- **The summands.** The Riemann hypothesis for `ζ` and for Dirichlet L-functions: formal proof by
  Alpöge, certified by the Lean FRO and the Mathlib Initiative on 21 Nov 2026 (statement and proof;
  no human-readable account yet). It covers `ζ`, `χ₋₄`, `χ₅`, `χ₋₂₀`, hence `A` and `B`. `[source,
  PRIMARY]` The table above agrees with it up to height 100.
- **Davenport–Heilbronn (1936)**: the Epstein zeta function of a positive definite binary form of
  fundamental discriminant with class number > 1 has infinitely many zeros in `Re s > 1`.
  `[source, SECONDARY]` None of them lies below height 100 for `x² + 5y²` (result 4).
- **Bombieri–Hejhal (1995)**: for a real linear combination of L-functions with Euler products and a
  common functional equation, assuming GRH for each and a spacing hypothesis on their zeros,
  asymptotically all zeros lie on the critical line. `[source, SECONDARY]` At height 100 the
  proportion is 0.752; the script does not test the asymptotic statement.

### Worked example: the first zero off the line

At `s₀ = 0.932970 + 15.668250i`: `A(s₀) = 0.151124 + 0.921092i` and `B(s₀) = −0.151124 − 0.921092i`.
Neither factor is near zero (`|A| = |B| = 0.933`); they are equal and opposite. A zero of `Z` off the
line is a point of exact cancellation between the two Euler products, and `1 − s̄₀ =
0.067030 + 15.668250i` is another.

### Not done in stage 2
Interval arithmetic (done in stage 2(b): the 13 zeros are certified). Heights above 100, where the Davenport–Heilbronn zeros with `Re s > 1` and the
Bombieri–Hejhal proportion would be seen. The same experiment for `D = −23`, where the summands are
not Dirichlet L-functions and GRH is a hypothesis.

## Stage 2(b): certified zeros off the line (script, 25 Nov 2026)

`scripts/numerics/epstein_certified_zero.py`, standard library (`decimal`, 45 digits), about 45 seconds,
exits 0. A computer-assisted proof: every number is a ball that contains the true value. `[script]`

### Definitions
- A **ball** `(c, r)` is a complex centre `c` and a radius `r ≥ 0`; it *contains* `x` if `|x − c| ≤ r`.
  Arithmetic on balls returns a ball containing every result of the operation on contained values;
  the rounding of each operation is added to the radius. Python's `decimal` `+, −, ×, ÷, exp, ln` are
  correctly rounded (documented: "the result is correctly rounded"), so one unit in the last place
  bounds each rounding; radii are computed rounding towards `+∞`. `e^{iθ}` is a Taylor series at
  `θ/2^k` with its remainder, squared `k` times.
- **Euler–Maclaurin** (DLMF 2.10.1 `[source, PRIMARY]`): for `f(x) = (20x + r)^{−s}` and `X = 20N + r`,
  `∑_{m≥0} f(m) = ∑_{m<N} f(m) + X^{1−s}/(20(s−1)) + X^{−s}/2 + ∑_{k=1}^{K−1} B_{2k}/(2k)!·20^{2k−1}(s)_{2k−1}X^{−s−2k+1} + R`,
  `R = ∫_N^∞ (B_{2K} − B̃_{2K}(x))/(2K)!·f^{(2K)}(x)dx`, valid for `Re s > 1 − 2K` by analytic continuation.
  From the Fourier series of `B̃_{2K}` (DLMF 24.8.1 `[memory]`), `|B̃_{2K}(x)| ≤ |B_{2K}|`, so
  `|R| ≤ 2|B_{2K}|/(2K)!·20^{2K}|(s)_{2K}|X^{1−σ−2K}/(20(σ + 2K − 1))`.
- **Rouché's theorem**: if `|f − g| < |g|` on a circle, `f` and `g` have the same number of zeros inside.
  **Cauchy's estimates**: if `|f| ≤ M_F` on `|w − s₀| ≤ R₀`, then `|f''(s)| ≤ 2R₀M_F/(R₀ − ρ)³` for
  `|s − s₀| ≤ ρ`, and the central difference `D_h = (f(s₀+h) − f(s₀−h))/2h` satisfies
  `|f'(s₀) − D_h| ≤ h²·6R₀M_F/(R₀ − h)⁴/6`.

### Results
1. Checks of the evaluator: the balls for `ζ(2)` and `L(3, χ₋₄)` contain `π²/6` and `π³/32` (`π` by
   Machin's formula); at `0.7 + 20.5i` the balls for `(N, K) = (50, 16), (70, 20), (50, 12)` overlap (radii
   `1.5·10⁻³⁰`, `3.7·10⁻³⁶`, `6.7·10⁻²⁴`; the coarse centre is within `3·10⁻²⁸` of the fine one).
2. **Each of the 13 zeros of `Z = ζL(χ₋₂₀) + L(χ₋₄)L(χ₅)` with `Re s > 1/2` and `Im s ≤ 100` found in stage 2
   is certified**: with `ρ = 10⁻⁶`, `h = 10⁻⁴`, `R₀ = 0.1`, the inequality
   `|Z(s₀)| + M₂ρ²/2 < (|D_h| − h²M₃/6)ρ` holds with a margin of at least 3 (at most `8·10⁻⁷ < 2.8·10⁻⁶`),
   so `Z` has exactly one zero in `|s − s₀| < 10⁻⁶`, and `Re s₀ − 10⁻⁶ > 1/2`. With the functional
   equation their mirror images `1 − s̄₀` are zeros too: 26 certified zeros of `Z` off the critical line.

The target of this stage, at least one zero off the line with a certified enclosure, is met, 13 times over. The
first centre agrees with the independent mpmath value of stage 2 to all 20 printed digits.

### Worked example: the first zero
`s₀ = 0.93296969748541410476 + 15.66824953127847236i`. The ball for `Z(s₀)` has `|Z(s₀)| ≤ 4.2·10⁻³⁰`;
`|Z'(s₀)| ≥ 3.829`; on the disc `|w − s₀| ≤ 0.1`, `|Z(w)| ≤ 381` (every Euler–Maclaurin term at
`Re w ≥ 0.833`, squared and doubled for the two products); so `|Z''| ≤ 2·0.1·381/0.1³ ≈ 7.6·10⁴` near `s₀`,
and `4.2·10⁻³⁰ + 7.6·10⁴·10⁻¹²/2 = 3.8·10⁻⁸ < 3.83·10⁻⁶ = 3.829·10⁻⁶`. One zero within `10⁻⁶` of `s₀`, at
distance `0.43` from the critical line.

## Stage 3(a): harmonic twists are Hecke L-functions (script, 25 Nov 2026)

`scripts/numerics/harmonic_twists.py`, standard library, well under a second, exits 0. Results A–C are
exact integer arithmetic; D and E hold to 45 digits; F is statistical. All `[script]`.

### Definitions

- A polynomial `P` on `ℝ²` is **harmonic** when `ΔP = 0`. In the complex coordinate `α = x + iy` the
  harmonic polynomials of degree `k` are spanned by `α^k` and `ᾱ^k`.
- The **harmonic twist** of the Epstein zeta function of `ℤ[i]` is
  `Z_k(s) = ∑′ α^k N(α)^{−s}`, the sum over non-zero Gaussian integers. `Z_0` is the Epstein zeta
  function `4ζ(s)L(s, χ₋₄)`.
- A **Hecke character** [Grössencharakter] of `ℚ(i)` assigns to each ideal a complex number,
  multiplicatively. It has **infinity type** `z^k` when its value on a principal ideal `(α)` (with `α`
  suitably normalised) is `α^k`, and it is **unramified** when it is defined and non-zero on every
  ideal. For `4 ∣ k`, `χ_k((α)) = α^k` is well defined, because `u^k = 1` for the four units `u`; it is
  unramified of infinity type `z^k`. Its L-function is `L(χ_k, s) = ∑_𝔞 χ_k(𝔞)N(𝔞)^{−s} = ∑ a_n n^{−s}`
  with `a_n = ¼∑_{Nα=n} α^k`.
- `ψ(α) = λ(α)α²` is the character of S41 stage 3 (`λ = 1, −1, 0` for `α` of type (odd, even),
  (even, odd), same parity): infinity type `z²`, ramified at `1 + i`.
- A **CM newform** is a Hecke eigenform whose L-function is that of a Hecke character of an imaginary
  quadratic field; `∑ a_n qⁿ` above has weight `k + 1`, level 4 and character `χ₋₄`.
- The **critical points** of `L(χ_k, s)` are the integers `1 ≤ s ≤ k`; the series converges absolutely
  for `Re s > k/2 + 1`.
- `ϖ = π/AGM(1, √2) = 2.62205755…` is the **lemniscate constant**: the period of the elliptic curve
  `ℂ/ℤ[i]` (`y² = x³ − x`) is `ϖ`, up to rational factors. In TauCeti: `lemniscateConstant`.
- The **Hurwitz numbers** `E_n` are defined by `∑′ α^{−4n} = (2ϖ)^{4n}E_n/(4n)!` (Hurwitz 1899,
  `[source, PRIMARY]`): the analogue for `ℤ[i]` of the Bernoulli numbers in `ζ(2n)`.

### Results

A. `∑_{Nα=n} α^k = 0` unless `4 ∣ k` (`k ≤ 12`, `n ≤ 400`). So `Z_k = 0` unless `4 ∣ k`, and then
   **`Z_k(s) = 4·L(χ_k, s)`**: a harmonic twist of the Epstein zeta function is a Hecke L-function.
B. For `k = 4, 8, 12` the `a_n` are integers and multiplicative, with `a_2 = (−4)^{k/4}`, `a_p = 0` for
   `p ≡ 3 mod 4`, `a_p = π^k + π̄^k` for `p = ππ̄`, and `a_{p²} = a_p² − χ₋₄(p)p^k` (`n ≤ 400`). These
   are the Hecke relations of a newform of weight `k + 1`. For `k = 4`:
   `a_1, a_2, … = 1, −4, 0, 16, −14, 0, 0, −64, 81, 56`.
C. `¼∑_{Nα=n}ψ(α)` is the coefficient of `qⁿ` in `η(4z)⁶` (as in S41). The even powers of `ψ` are the
   unramified characters with the Euler factor at `1 + i` removed:
   **`L(ψ², s) = (1 + 4·2^{−s})·L(χ₄, s)`** and `L(ψ⁴, s) = (1 − 16·2^{−s})·L(χ₈, s)`.
D. **Hurwitz's values**, 45 digits: `∑′α^{−4} = ϖ⁴/15`, `∑′α^{−8} = (2ϖ)⁸·(3/10)/8!`,
   `∑′α^{−12} = (2ϖ)¹²·(567/130)/12!`, that is `E₁, E₂, E₃ = 1/10, 3/10, 567/130`. The left sides are
   computed as `2ζ(4n)E_{4n}(i)` and, at lower precision, as direct lattice sums. In our terms
   `∑′α^{−k} = Z_k(k) = 4L(χ_k, k)`: Hurwitz's sum is the value of the twisted Epstein zeta function
   at the right-hand critical point.
E. **The critical values of `L(χ₄, s)`**, 45 digits:

   | `s` | 1 | 2 | 3 | 4 |
   |---|---|---|---|---|
   | `L(χ₄, s)` | `ϖ⁴/(10π³)` | `ϖ⁴/(12π²)` | `ϖ⁴/(24π)` | `ϖ⁴/60` |

   Hence, with C, **`L(ψ², 3) = (3/2)·L(χ₄, 3) = ϖ⁴/(16π) = 0.94037056288743960926…`**, which is not
   zero. This is the value S41 stage 4(b) needed non-zero for the pole of `L(T ⊗ T, s)` at `s = 3` to
   have order exactly 1. It is a numerical identity to 45 digits, not a proof.
F. **Rankin's mean square.** S41 stage 7 gave the residue of `∑a_n(η(4z)⁶)² n^{−s}` at `s = 3` as
   `L(ψ², 3)/π`. With E it is `ϖ⁴/(16π²)`, so `∑_{n≤x}a_n² ~ ϖ⁴/(48π²)·x³`. Observed ratio to that
   prediction: `1.0017` at `x = 20000`, `1.0032` at `x = 60000`.

The method for E: `f = ∑a_n qⁿ` satisfies `f(−1/(4z)) = (−2iz)⁵f(z)` (checked numerically; it is the
theta inversion with a harmonic polynomial that stage 3(b) is to prove), which gives a rapidly
convergent series for `L(f, s)`. The value at `s = 4` agrees with Hurwitz's independent `ϖ⁴/60`.

In print (§0.3 and "Sources"): Hurwitz's formula; algebraicity of such values divided by periods
(Damerell, `[source, SECONDARY]`). The table in E was computed here and not looked up.

### Worked example: the prime 5

`5 = (2 + i)(2 − i)`. `(2 + i)⁴ = −7 + 24i` and `(2 − i)⁴ = −7 − 24i`, so `a_5 = −14` (result B).
`ψ(2 + i)`: `2 + i` is (even, odd), `λ = −1`, `ψ = −(2 + i)² = −3 − 4i`, and `ψ(2 − i) = −3 + 4i`;
their sum `−6` is the coefficient of `q⁵` in `η(4z)⁶`, and their squares `−7 ± 24i` sum to
`−14 = a_5` again (result C: `ψ² = χ₄` on ideals prime to 2). The Euler factor of `L(χ₄, s)` at 5 is
`(1 + 14·5^{−s} + 5⁴·5^{−2s})⁻¹`, and `|−7 ± 24i| = 25 = 5²`.

### Not done in 3(a)
Proofs. The rational multiples for `k = 8, 12` and for the critical values of `L(ψ, s)` (stage 4). The
continuation and functional equation in Lean (stage 3(b)).

## Stage 3(b1): theta inversion with a harmonic polynomial on `ℤ[i]` (Lean, 25 Nov 2026)

`tau-track/TauTrack/HeckeCharacters/GaussTheta.lean`. Builds (`lake build`, 21,339 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. Everything in "Results" is `[Lean]`.

### Definitions

- `ℂ` is taken as a real inner product space, `⟨z, w⟩ = Re(z̄w)`, with orthonormal basis `1, i`
  (Mathlib's `Complex.orthonormalBasisOneI`).
- `gaussLat` is the lattice `ℤ[i] = ℤ·1 + ℤ·i ⊂ ℂ`, the `ℤ`-span of that basis. It has covolume 1 and is
  its own dual lattice (TauCeti's `dual_span_orthonormalBasis`).
- The **theta series with the harmonic polynomial `αⁿ`** is
  `θ_n(t) = ∑_{α ∈ ℤ[i]} αⁿ e^{−πt|α|²}`, `t > 0` (`gaussTheta n t`). For `n = 0` it is the theta
  series of the lattice, `θ(t)²` with `θ` Jacobi's.
- A **Schwartz function** is a smooth function that decays, with all derivatives, faster than any
  power; **Poisson summation** says the sum of a Schwartz function over a lattice equals the sum of its
  Fourier transform over the dual lattice, divided by the covolume.

### Results

1. `mem_gaussLat`: `z ∈ ℤ[i] ⟺ z = a + bi` with integers `a, b`.
2. `gaussTheta_inv`: **`θ_n(t) = (−i)ⁿ·t^{−(n+1)}·θ_n(1/t)`** for every `n` and `t > 0`. This is
   Hecke's theta inversion with a harmonic polynomial, for the lattice `ℤ[i]`.
3. `gaussTheta_eq_zero`: **`θ_n = 0` unless `4 ∣ n`** (the fourfold symmetry `α ↦ iα`; this is
   stage 3(a), result A, for the theta series).
4. `gaussTheta_four_inv`: **`θ₄(1/t) = t⁵·θ₄(t)`**. With `t = 2y` this is the transformation
   `f(−1/(4z)) = (−2iz)⁵f(z)` at `z = iy` that stage 3(a) checked numerically, for
   `f = ¼∑α⁴q^{N(α)}`, the form with `L(f, s) = L(χ₄, s)`.

The proof is two citations and a computation. TauCeti (at our pin) has the Fourier transform of
`zⁿe^{−b|z|²}` on `ℂ` (`fourier_pow_mul_cexp_neg_mul_norm_sq`: it is
`(π/b)^{n+1}(−i)ⁿξⁿe^{−π²|ξ|²/b}`) and Poisson summation over the span of an orthonormal basis
(`SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis`). At `b = πt` the transform is
`t^{−(n+1)}(−i)ⁿξⁿe^{−π|ξ|²/t}`. Outline: `docs/PROOF-OUTLINES.md`, "S42 stage 3(b1)".

Relation to what exists (§0.5): TauCeti `main` has
`tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual`, the same inversion for any lattice of the
mixed space of any number field, with a shift. This file is the case `ℤ[i] ⊂ ℂ` at our pin.

### Worked example: `n = 4`, `t = 1`

`θ₄(1) = ∑ α⁴e^{−π|α|²}`. The four units give `4e^{−π}`; the four `±1 ± i` give
`4·(−4)e^{−2π}`; the four of norm 4 give `4·16e^{−4π}`; the eight of norm 5 give
`4·(−14)e^{−5π}`. So `θ₄(1) = 4(e^{−π} − 4e^{−2π} + 16e^{−4π} − 14e^{−5π} + …) = 0.143191…`, with the
coefficients `1, −4, 16, −14` of stage 3(a), result B. Result 4 at `t = 1` reads `θ₄(1) = θ₄(1)`:
`t = 1` is the fixed point of `t ↦ 1/t`, the point `z = i/2` of the upper half-plane.
For `n = 2` the units already cancel, `1² + (−1)² + i² + (−i)² = 0`, and so does every orbit:
`α²` changes sign under `α ↦ iα`. (Numerically, `θ₄(1/t)/(t⁵θ₄(t)) = 1` to 15 digits at `t = 0.6`.)

### Not done in 3(b1)
The Mellin transform (stage 3(b2)): continuity and decay of `θ₄`, the pair `(θ₄, θ₄)` as a Mathlib
`StrongFEPair` of weight 5, and `mellin θ₄ = π^{−s}Γ(s)·4L(χ₄, s)`. The character `ψ` itself needs the
lattice `2ℤ[i]` with a shift (Poisson with `v ≠ 0`).

## Stage 3(b2): continuation and functional equation of `L(χ_n, s)` on `ℤ[i]` (Lean, 25 Nov 2026)

`tau-track/TauTrack/HeckeCharacters/GaussPowerL.lean`. Builds (`lake build`, 21,341 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. "Results" 1–5 are `[Lean]`.

### Definitions

- `Z_n(s) = ∑_{α ∈ ℤ[i]} αⁿ/|α|^{2s}` (`gaussL n s`, `n ≥ 1`; the term `α = 0` is `0`). It converges
  absolutely for `Re s > n/2 + 1`. For `4 ∣ n` it is `4L(χ_n, s)` with `χ_n((α)) = αⁿ` (stage 3(a));
  for `4 ∤ n` it is `0`.
- The **Mellin transform** of `f` is `∫₀^∞ f(t) t^{s−1} dt`. It turns `e^{−πqt}` into
  `π^{−s}Γ(s)q^{−s}`, so a theta series becomes a Dirichlet series with a gamma factor.
- A **functional-equation pair** (Mathlib's `WeakFEPair`) is a pair `f, g` on `(0, ∞)` with
  `f(1/x) = ε·x^k·g(x)` and rapid decay at infinity after subtracting constants `f₀, g₀`; it is
  **strong** when `f₀ = g₀ = 0`. Mathlib then gives: the Mellin transform `Λ` of `f` is entire and
  `Λ(k − s) = ε·Λ_g(s)`.
- `Λ_n(s)` (`completedGaussL n hn s`) is the Mellin transform of `θ_n` of stage 3(b1): the
  **completed L-function**.

### Results

1. `norm_gaussTheta_le`, `isBigO_gaussTheta`: for `n ≥ 1`, `θ_n(t) = O(e^{−πt})` as `t → ∞`. Two
   facts are used: there is no constant term (`0ⁿ = 0`), and `|α| ≥ 1` for `α ≠ 0`
   (`one_le_norm_of_ne_zero`).
2. `continuousOn_gaussTheta`: `θ_n` is continuous on `(0, ∞)`.
3. `gaussFEPair`, `isStrong_gaussFEPair`: `(θ_n, θ_n)` is a strong pair of weight `n + 1` and root
   number `(−i)ⁿ`, by the inversion of stage 3(b1).
4. `differentiable_completedGaussL`: **`Λ_n` is entire.** `completedGaussL_sub`:
   **`Λ_n(n + 1 − s) = (−i)ⁿ·Λ_n(s)`**. `completedGaussL_four_sub`: **`Λ₄(5 − s) = Λ₄(s)`**.
5. `hasSum_mellin_gaussTheta`, `completedGaussL_eq`: **`Λ_n(s) = π^{−s}Γ(s)·Z_n(s)`** for
   `Re s > n/2 + 1`.

Together: `Z₄(s) = 4L(χ₄, s)` has a continuation to `ℂ` such that `π^{−s}Γ(s)Z₄(s)` is entire and
invariant under `s ↦ 5 − s`. This is the functional equation that stage 3(a) used numerically (in
the form `f(−1/(4z)) = (−2iz)⁵f(z)`) to compute the critical values. Outline:
`docs/PROOF-OUTLINES.md`, "S42 stage 3(b2)".

Relation to what exists (§0.5): the general machine is Mathlib's (`WeakFEPair`,
`hasSum_mellin_pi_mul`, `ZLattice.summable_norm_rpow`). TauCeti `main` has the theta inversion for
all lattices and open pull requests on Hecke L-functions of Grössencharaktere, one of them on `ℚ(i)`;
no continuation theorem for such L-functions was found there on 25 Nov 2026.

### Worked example: `n = 4`

`Λ₄(s) = π^{−s}Γ(s)·4L(χ₄, s)`. With the values of stage 3(a) (`[script]`):

| `s` | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| `Λ₄(s)` | `2ϖ⁴/(5π⁴) = 0.194102` | `ϖ⁴/(3π⁴) = 0.161751` | `ϖ⁴/(3π⁴) = 0.161751` | `2ϖ⁴/(5π⁴) = 0.194102` |

The symmetry `Λ₄(1) = Λ₄(4)`, `Λ₄(2) = Λ₄(3)` is result 4 `[Lean]`; it is what ties
`L(χ₄, 1) = ϖ⁴/(10π³)` to Hurwitz's `L(χ₄, 4) = ϖ⁴/60`. Only `s = 4` lies in the region `Re s > 3`
where the series converges; the other three values are values of the continuation.

### Not done in 3(b2)
The identification of `Z₄/4` with the Dirichlet series `∑a_n n^{−s}`, `a_n = ¼∑_{Nα=n}α⁴` (a
regrouping by norm). `L(ψ², s)` and `L(ψ, s)` (stage 3(b3)). Non-vanishing on `Re s = 3`
(stage 3(c)).

## Stage 3(b3): `L(ψ², s)` is `L(χ₄, s)` without its Euler factor at `1 + i` (Lean, 25 Nov 2026)

`tau-track/TauTrack/HeckeCharacters/GaussPsiSquared.lean`. Builds (`lake build`, 21,343 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. All `[Lean]`.

Definitions. `ψ(α) = λ(α)α²` is S41's `psiGauss` on Mathlib's Gaussian integers; `psiSqL s =
∑_α ψ(α)²/|α|^{2s}` is `4L(ψ², s)`; `Z₄` and `Λ₄` are those of stage 3(b2).

Results.
1. `gaussIntEquiv`: Mathlib's `GaussianInt` is the lattice `gaussLat ⊂ ℂ`.
2. `range_mulOnePlusI`: the multiples of `1 + i` are the `a + bi` with `a + b` even.
   `psiGauss_sq`: `ψ(α)² = α⁴` when `a + b` is odd and `0` when it is even.
3. `gaussLTerm_mulOnePlusI`: `((1 + i)α)⁴/|(1 + i)α|^{2s} = −4·2^{−s}·α⁴/|α|^{2s}`.
4. `psiSqL_eq`: **`∑ψ(α)²/|α|^{2s} = (1 + 4·2^{−s})·Z₄(s)`** for `Re s > 3`, that is
   `L(ψ², s) = (1 + 4·2^{−s})L(χ₄, s)` (stage 3(a), result C, was the script form).
5. `completedPsiSqL`, `differentiable_completedPsiSqL`, `completedPsiSqL_eq`:
   **`(1 + 4·2^{−s})Λ₄(s)` is entire and equals `π^{−s}Γ(s)∑ψ(α)²/|α|^{2s}` for `Re s > 3`**. So
   `L(ψ², s)` continues to the whole plane. `completedPsiSqL_sub`: its functional equation under
   `s ↦ 5 − s`, with both Euler factors (`ψ²` is not primitive).

Worked example. At `s = 3`: `1 + 4·2^{−3} = 3/2`, so `L(ψ², 3) = (3/2)L(χ₄, 3)`, the relation behind
`L(ψ², 3) = ϖ⁴/(16π)` of stage 3(a) `[script]`. The value at `s = 3` is a value of the continuation
(the series needs `Re s > 3`).

Not done: `L(ψ, s)` itself. `∑ψ(α)e^{−πt|α|²} = 2∑_{β ∈ 2ℤ[i]}(1 + β)²e^{−πt|1+β|²}` is a shifted
lattice sum; its inversion needs Poisson summation with a shift on `2ℤ[i]` (TauCeti's
`tsum_eq_tsum_dual_fourier` at `v = 1`) and a regrouping of the dual sum by parity. Listed under
"Open problems". The regrouping of `Z₄/4` by norm into `∑a_n n^{−s}`. (`L(ψ, s)`: done in stage 3(b4).)

## Stage 3(b4): continuation and functional equation of `L(ψ, s)` (Lean, 25 Nov 2026)

`tau-track/TauTrack/HeckeCharacters/GaussPsiL.lean`. Builds (`lake build`, 21,381 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. Lean results `[Lean]`; the numerical cross-check is
`scripts/numerics/psi_theta_inversion.py` `[script]`.

Search (25 Nov 2026): TauCeti at the pin has Poisson summation over the span of an orthonormal basis
with a shift `v` (`SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis`, used at `v = 0` in 3(b1))
and the Fourier transform of `zⁿe^{−b|z|²}` (`fourier_pow_mul_cexp_neg_mul_norm_sq`). No theta series
with characteristics, no coset sums and no Hecke L-function of a ramified character in Mathlib or at the
TauCeti pin (`grep -rn "characteristic\|coset\|shift" TauCeti/NumberTheory/LFunctions/Theta/`: none);
TauCeti `main` has the general mixed-space inversion (stage 0), not at the pin. Mathlib's
`Function.Injective.tsum_eq` moves a sum over `ℤ[i]` to a sum over the coset without summability.

### Definitions
- `ψ((α)) = α²` for `α ≡ 1 mod 2` (`a` odd, `b` even): the Hecke character of conductor `(2)` and infinity
  type `z²` (Grössencharakter) whose theta series is `η(4z)⁶` (stage 10, `[script: dictionary_examples.py, A]`).
- The **weight of the coset** `1 + 2ℤ[i]`: `w(a + bi) = ((1 − (−1)^a)/2)((1 + (−1)^b)/2)`, with `(−1)^x`
  written `e^{πix}` (`psiWeight`, `sgnPi`); `w'` is the weight of `i + 2ℤ[i]`.
- `S(t) = ∑_{α ∈ ℤ[i]} w(α)α²e^{−πt|α|²}` (`psiTheta`), the **theta series of `ψ`** (twice it);
  the **twisted sum** `A(u) = ∑(−1)^{Re α}α²e^{−πu|α|²}` (`altTheta`).
- `Z_ψ(s) = ∑ w(α)α²/|α|^{2s}` (`psiZ`), absolutely convergent for `Re s > 2`. Each ideal prime to 2
  has exactly two generators `±α` in the coset, so `Z_ψ = 2L(ψ, s)`; with S41's `psiGauss`,
  `∑ψ(α)|α|^{−2s} = 4L(ψ, s)` `[script: dictionary_examples.py, A, coefficientwise]`.

### Results
1. `psiTheta_eq_coset`: `S(t)/4 = ∑_{ℓ ∈ ℤ[i]} (½ + ℓ)²e^{−4πt|½+ℓ|²}`, the sum over `½ + ℤ[i]`.
2. `altTheta_eq`: **`A(u) = −2S(u)`**. Rotation by `i` gives `A = −B` (`B` with `(−1)^{Im α}`) and
   `S = −S'` (`S'` with `w'`); the identity `(−1)^a − (−1)^b = −2w + 2w'` (pure algebra, `sgnPi_sub_sgnPi`)
   gives `A − B = −2S + 2S'`; so `2A = −4S`.
3. `psiTheta_inv`: **`S(t) = 8(4t)^{−3}S(1/(4t))`**. Poisson summation over `ℤ[i]` shifted by `½`
   turns the coset sum of 1 into `−(4t)^{−3}A(1/(4t))`; then 2. This is the Fricke involution of level
   16 with sign `+1` (stated as known input, `[script: s42_evidence.py]`).
4. `psiFEPair`: `f(t) = S(t/2)` has `f(1/x) = x³f(x)`: a strong functional-equation pair, weight 3,
   root number 1. `completedPsiL`, `differentiable_completedPsiL`, `completedPsiL_sub`:
   **`Λ_ψ` is entire and `Λ_ψ(3 − s) = Λ_ψ(s)`**. `completedPsiL_eq`: **`Λ_ψ(s) = 2^sπ^{−s}Γ(s)Z_ψ(s)`**
   for `Re s > 2`, i.e. `Λ_ψ = 2(2/π)^sΓ(s)L(ψ, s) = 2(√16/2π)^sΓ(s)L(ψ, s)`, the completion with
   `N = 16` and the gamma factor `Γ_ℂ(s)` of stage 4.

So stage 3(b) is complete: `L(ψ, s)` and `L(ψ², s)` both continue to entire completed
functions with functional equations, from theta inversion with a harmonic polynomial. Outline:
`docs/PROOF-OUTLINES.md`, "S42 stage 3(b4)".

### Worked example
`t = 1/2` is the fixed point of `t ↦ 1/(4t)`, and `8(4·½)^{−3} = 1`: the identity is `S(½) = S(½)`,
`S(½) = 0.4111137902…`. At `t = 1`: `S(1) = 8·4^{−3}S(¼) = S(¼)/8 = 0.0864260281…` `[script:
psi_theta_inversion.py]`. The functional equation pairs `s = 1` with `s = 2`:
`2(2/π)Γ(1)L(ψ, 1) = 2(2/π)²Γ(2)L(ψ, 2)`, so **`L(ψ, 1) = (2/π)L(ψ, 2)`**; with `L(ψ, 2) = ϖ²/8` this is
`L(ψ, 1) = ϖ²/(4π)`, the second known value of the stage-0 input, now a consequence of the first. Both
completed values equal `ϖ²/π² = 0.6966019648…` `[script: psi_theta_inversion.py, s42_evidence.py]`.

## Stage 3(c): `L(ψ², 3) ≠ 0` from the positivity of a theta function (Lean, 25 Nov 2026)

`tau-track/TauTrack/HeckeCharacters/GaussNonvanishingReal.lean`. Builds (`lake build`, 21,345 jobs), no `sorry`,
axioms `propext, Classical.choice, Quot.sound`; no hypothesis left (the numeric inequality is proved
in the file). Script: `scripts/numerics/gauss_theta_positivity.py` (exits 0, under 2 seconds).
"Results" 1–6 are `[Lean]`; the numbers in the worked example are `[script]`.

### Definitions

- `θ₄(t) = ∑_{α ∈ ℤ[i]} α⁴e^{−πt|α|²}` (`gaussTheta 4 t`, stage 3(b1)). Grouped by norm it is
  `∑_n A(n)e^{−πnt}` with `A(n) = ∑_{Nα=n} α⁴ = 4a_n(χ₄)`, a **real integer**:
  `A(1), A(2), A(4), A(5) = 4, −16, 64, −56`.
- `N₄(t) = ∑_{α ∈ ℤ[i]} |α|⁴e^{−πt|α|²}` (`gaussAbs t`): the same sum with absolute values. It
  bounds `|θ₄(t)|`.
- `Λ₄(s) = ∫₀^∞ t^{s−1}θ₄(t) dt` (`completedGaussL 4`, stage 3(b2)): entire, `Λ₄(5 − s) = Λ₄(s)`,
  `Λ₄(s) = π^{−s}Γ(s)·4L(χ₄, s)`.
- The **critical strip** of `L(χ₄, s)` (weight 5) is `2 < Re s < 3`: the series converges absolutely
  for `Re s > 3`, and `s ↦ 5 − s` reflects across the **central point** `s = 5/2`. The point
  `s = 3` is on the right **edge**. `L(ψ², s) = (1 + 4·2^{−s})L(χ₄, s)` (stage 3(b3)) has the same
  strip.
- The **`3–4–1` inequality** (Mertens): `3 + 4cos θ + cos 2θ ≥ 0`. It is the classical route to
  `L(1 + iτ) ≠ 0` for every real `τ`. The route here is different and only covers `τ = 0`.

### Results

1. `gaussAbs_one_lt`: **`N₄(1) < 8e^{−π}`** (`0.2029881 < 0.3457113`). Proof inside Lean, by three
   elementary facts: `n² ≤ 4^{n−1}` for integers `n ≥ 1` (`succ_sq_le_four_pow`); `e^π ≥ 20`
   (`twenty_le_exp_pi`, from Mathlib's `e > 2.7182818283` and `π > 3`); so the term at
   `a + bi ≠ 0`, with `n = a² + b² ≥ |a| + |b|`, is at most `5e^{−π}·5^{−|a|−|b|}`
   (`gaussAbs_term_le`). Summing over `ℤ²` (`hasSum_fifthPow_mul`, `∑_a 5^{−|a|} = 3/2`):
   `N₄(1) ≤ 5e^{−π}(9/4 − 1) = (25/4)e^{−π}` (`gaussAbs_one_le`).
2. `eight_mul_exp_le`: **`8e^{−πt} ≤ Re θ₄(t) + N₄(t)`** for `t > 0`. The summands
   `(Re α⁴ + |α|⁴)e^{−πt|α|²}` are `≥ 0` everywhere and equal `2e^{−πt}` at each of the four units.
3. `gaussAbs_le`: `N₄(t) ≤ e^{−π(t−1)}N₄(1)` for `t ≥ 1`.
4. `re_gaussTheta_four_pos`: **`Re θ₄(t) > 0` for every `t > 0`.** For `t ≥ 1`, 1–3 give
   `Re θ₄(t) ≥ e^{−π(t−1)}(8e^{−π} − N₄(1)) > 0`. For `t < 1`, `θ₄(t) = t^{−5}θ₄(1/t)` (stage 3(b1)).
5. `re_completedGaussL_four_pos`, `completedGaussL_four_ne_zero`: **`Re Λ₄(σ) > 0` for every real
   `σ`**, since `Re Λ₄(σ) = ∫₀^∞ t^{σ−1}Re θ₄(t) dt` is the integral of a positive function over a set
   of infinite measure. So `L(χ₄, s) = π^sΛ₄(s)/(4Γ(s))` has no real zero except the trivial zeros
   `s = 0, −1, −2, …` (the poles of `Γ`); in particular the central value is not `0`
   (`completedGaussL_four_central_ne_zero`).
6. `completedPsiSqL_ofReal_ne_zero`, `completedPsiSqL_three_ne_zero`: `(1 + 4·2^{−σ})Λ₄(σ) ≠ 0` at
   real `σ` (the Euler factor at `1 + i` is a positive real number there). In particular
   **`L(ψ², 3) ≠ 0`**.

Why this closes the item. S41 stage 7 showed that Rankin's mean square
`∑_{n≤x}a_n(η(4z)⁶)²` has leading constant `L(ψ², 3)/(3π)` (stage 3(a) checked it numerically). Result 6
makes that constant non-zero in Lean, with the continuation of stage 3(b3). The plan proposed the
`3–4–1` inequality; for the single real point `s = 3` it is not needed.

What is not covered. `L(ψ², 3 + iτ) ≠ 0` for `τ ≠ 0` (the whole edge of the strip). That is the
prime number theorem for this Hecke character. At our pin there is no tool for it. Upstream (§0.5):
TauCeti `main` has `threeFourOne_re_neg_logDeriv_LSeries_nonneg` (the inequality for Hecke
L-series) but no continuation; `leanprover-community/riemann-hypothesis` (no licence; statement
only, no code copied) has `continuation_ne_zero_of_one_le_re` for unitary idele-class characters,
which would give the whole line once `ψ²/|·|²` is presented as such a character. Listed under "Open
problems".

The method (positivity of a theta function on the imaginary axis, used through the Mellin
transform) is classical `[memory]`. Outline: `docs/PROOF-OUTLINES.md`,
"S42 stage 3(c)".

### Worked example: `t = 1` and `s = 3`

| quantity | value | |
|---|---|---|
| `e^{−π}` | `0.0432139` | |
| `θ₄(1) = 4e^{−π} − 16e^{−2π} + 64e^{−4π} − 56e^{−5π} + …` | `0.1431913` | `0.17286 − 0.02988 + 0.00022 − 0.00001` |
| `N₄(1) = 4e^{−π} + 16e^{−2π} + 64e^{−4π} + 200e^{−5π} + …` | `0.2029881` | |
| proved lower bound `8e^{−π} − N₄(1)` for `θ₄(1)` | `0.1427232` | `0.33%` below the true value |
| `(25/4)e^{−π}`, the proved upper bound for `N₄(1)` | `0.2700870` | |
| `Λ₄(3) = ϖ⁴/(3π⁴)` | `0.1617514` | 45 digits, from `∫₁^∞(t² + t)θ₄(t) dt` |
| `(1 + 4·2^{−3})Λ₄(3) = ϖ⁴/(2π⁴)` | `0.2426271` | completed `L(ψ², 3)` |
| `L(ψ², 3) = ϖ⁴/(16π)` | `0.9403706` | stage 3(a) |
| `Λ₄(5/2)`, the minimum of `Λ₄` on the real axis | `0.1580837` | grid `σ = −6, …, 11` |

The bound is nearly sharp at `t = 1`. `8e^{−π} − N₄(1)` is `4e^{−π}` (the units) minus the absolute
value of every other shell: it treats each shell as if its sign were negative. The norm-2 shell is
negative (`(1 + i)⁴ = −4`), so nothing is lost there; the first shell that is lost is the positive
norm-4 shell (`2⁴ = 16`, four points), counted as `−64e^{−4π}` instead of `+64e^{−4π}`. That costs
`128e^{−4π} = 0.00045` of the gap `θ₄(1) − (8e^{−π} − N₄(1)) = 0.00047`.

### Not done in 3(c)
`L(ψ², 3 + iτ) ≠ 0` for `τ ≠ 0`. The same statement for `L(ψ, s)` (whose continuation is itself open).

## Stage 4: periods (script, 25 Nov 2026)

`scripts/numerics/lemniscate_periods.py`: standard library, under a second, exits 0, every value to
60 digits (`Decimal`, 80-digit working precision). All "Results" are `[script]` unless tagged.

### Definitions

- A **period** (Kontsevich–Zagier) is a complex number whose real and imaginary parts are absolutely
  convergent integrals of rational functions with rational coefficients over domains in `ℝⁿ` cut out
  by polynomial inequalities with rational coefficients `[memory]`. `π = ∫_{x²+y²≤1}dx dy` is one.
- The **lemniscate constant** `ϖ = 2∫₀¹dx/√(1 − x⁴) = π/AGM(1, √2) = Γ(1/4)²/(2√(2π)) = 2.62205755…`
  is a period. The three expressions are equal by TauCeti's `lemniscateConstant_eq_beta`,
  `lemniscateConstant_eq_pi_div_agm` and `lemniscateConstant_eq_Gamma` `[Lean, TauCeti]`. It is the
  real period, up to a factor 2, of the lemniscatic curve `y² = 1 − x⁴`, which has complex
  multiplication by `ℤ[i]` `[memory]`.
- **Gamma factors.** `Γ_ℝ(s) = π^{−s/2}Γ(s/2)`, `Γ_ℂ(s) = 2(2π)^{−s}Γ(s)`. For a pure Hodge
  structure of weight `w`, each pair `H^{p,q} ⊕ H^{q,p}` with `p < q` contributes `Γ_ℂ(s − p)`
  (S40(g); Deligne 1979, Table 5.3 `[source]`). A **critical integer** `m` of `L(M, s)` is one where
  the gamma factors of both sides of the functional equation are finite: neither `Γ_∞(M, s)` at
  `s = m` nor `Γ_∞(M^∨, w + 1 − s)` at `s = m` has a pole.
- **The six forms.** All are Hecke characters of `ℚ(i)` of infinity type `z^{2j}` `[script, stage 3(a)]`:
  `ψ^j(α) = λ(α)α^{2j}` for odd `j` (`λ = +1, −1, 0` on `(odd, even)`, `(even, odd)`, same parity):
  weight `k = 2j + 1`, level 16, `ψ` = `η(4z)⁶`; `χ_{4j}((α)) = α^{4j}`: weight `k = 4j + 1`, level 4.
  Each has Hodge type `(k − 1, 0) + (0, k − 1)`, so its gamma factor is `Γ_ℂ(s)` and
  `Λ(s) = N^{s/2}Γ_ℂ(s)L(s)`; up to the constant 2 this is `(√N/2π)^sΓ(s)L(s)`, and the critical
  integers are `1 ≤ m ≤ k − 1`.
- **Eisenstein series and the Dedekind eta function.** For `z = x + iy`, `y > 0`:
  `E(z, s) = ∑′_{(m,n)} y^s/|mz + n|^{2s}`, `E*(z, s) = π^{−s}Γ(s)E(z, s)`,
  `η(z) = e^{πiz/12}∏_{n≥1}(1 − e^{2πinz})`, `Δ = η²⁴`, `E₄ = 1 + 240∑σ₃(n)qⁿ`.
  At `z = i`, `E(i, s) = ∑′(m² + n²)^{−s} = 4ζ(s)L(s, χ₋₄)`, the Epstein zeta function of `ℤ[i]`
  (stage 1).
- **Deligne's periods** (Deligne 1979, Def. 1.3 `[source]`). A motive `M` over `ℚ` has a Betti
  realisation `H_B` (a `ℚ`-space with an involution `F_∞` from complex conjugation; `H_B^±` its
  eigenspaces, of dimensions `d^±`) and a de Rham realisation `H_dR` (a `ℚ`-space with the Hodge
  filtration `F^p`), and an isomorphism `H_B ⊗ ℂ ≅ H_dR ⊗ ℂ`. `F^±` is the step of the Hodge
  filtration of dimension `d^±`. The period `c^±(M)` is the determinant of
  `H_B^± ⊗ ℂ → (H_dR/F^∓) ⊗ ℂ`, computed in `ℚ`-bases: well defined up to `ℚ^×`.

### Results

1. **Constants.** `ϖ` by the AGM; `Γ(1/4)` by Stirling's series (independent of the AGM) with
   `Γ(1/4)² = 2ϖ√(2π)` to 60 digits; Euler's `γ` by Euler–Maclaurin.
2. **Root numbers.** All six forms satisfy `f(i/(Ny)) = (√N·y)^k f(iy)`: root number `+1` (tested at
   `y = 0.37, 0.61` to `10⁻⁴⁰`).
3. **42 critical values.** For every critical integer `m`:

   `L(f, m) = r_m · ϖ^{k−1}/π^{k−1−m} = r_m · πᵐ · (ϖ/π)^{k−1}`, `r_m ∈ ℚ`:

   | form | `N` | `k` | `r_1, …, r_{k−1}` |
   |---|---|---|---|
   | `ψ = η(4z)⁶` | 16 | 3 | `1/4, 1/8` |
   | `ψ³` | 16 | 7 | `12, 2, 1/4, 1/24, 1/96, 1/320` |
   | `ψ⁵` | 16 | 11 | `12096, 1056, 52, 2, 1/12, 1/120, 1/480, 13/20160, 11/53760, 1/15360` |
   | `χ₄` | 4 | 5 | `1/10, 1/12, 1/24, 1/60` |
   | `χ₈` | 4 | 9 | `12/5, 8/7, 1/3, 1/12, 1/48, 1/180, 1/630, 1/2100` |
   | `χ₁₂` | 4 | 13 | `24192/65, 1152/11, 16, 16/9, 1/6, 1/60, 1/360, 1/1260, 1/3780, 1/11340, 1/34650, 1/107250` |

   The rationals were found by continued fractions and then asserted to 60 digits; their
   denominators are at most `107250`. In particular **`L(η(4z)⁶, 1) = ϖ²/(4π)`** and
   **`L(η(4z)⁶, 2) = ϖ²/8`** (the two values of `docs/batches/S42-evidence.md`, C1 and C2; Rogers–Wan–Zucker for the second
   `[source]`, §0.3). Two exact checks on the table, in `Fraction` arithmetic:
   - the functional equation with gamma factor `Γ_ℂ(s)`: `(√N/2)ᵐ(m − 1)!·r_m` is symmetric under
     `m ↦ k − m` (for `ψ³`, `m = 1` against `m = 6`: `2¹·0!·12 = 24 = 2⁶·5!·(1/320)`);
   - the right edge `m = 4j` of `χ_{4j}` is Hurwitz's value `2^{4j}E_j/(4·(4j)!)` with
     `E₁, E₂, E₃ = 1/10, 3/10, 567/130` (stage 3(a)): `4L(χ_{4j}, 4j) = ∑′α^{−4j}`.
4. **Even powers of `ψ`** through the Euler factor at `1 + i`, `L(ψ^{2j}, s) = (1 − (−4)^j2^{−s})L(χ_{4j}, s)`:
   `ψ²`: `3/10, 1/6, 1/16, 1/48` (so `L(ψ², 3) = ϖ⁴/(16π)`, stage 3(c));
   `ψ⁴`: `−84/5, −24/7, −1/3, 0, 1/96, 1/240, 1/720, 1/2240`. The zero `L(ψ⁴, 4) = 0` is the Euler factor:
   `χ₈((1 + i)) = (1 + i)⁸ = 16 = N(1 + i)⁴`, so `1 − 16·2^{−s}` vanishes at `s = 4`. The primitive
   value `L(χ₈, 4) = ϖ⁸/(12π⁴)` is not zero.
5. **Chowla–Selberg at `z = i`.** `η(i) = e^{−π/12}∏(1 − e^{−2πn}) = Γ(1/4)/(2π^{3/4}) = 0.76822542…`;
   equivalently **`η(i)⁴ = ϖ²/(2π²)`**. Also `Δ(i) = ϖ¹²/(64π¹²)`, `E₄(i) = 3ϖ⁴/π⁴`,
   `E₄(i)³ = 1728Δ(i)` (`j(i) = 1728`).
6. **A link between 3 and 5.** The completed critical values of `η(4z)⁶` are
   **`Λ(1) = Λ(2) = η(i)⁴ = ϖ²/(2π²) = 0.3483009824…`**, where `Λ(m) = (2/π)ᵐΓ(m)L(η(4z)⁶, m)`. It
   follows from 3 and 5 and is asserted directly.
7. **Kronecker's first limit formula at `z = i`.** From the theta integral
   `E*(i, s) = 1/(s − 1) − 1/s + ∫₁^∞(θ(t) − 1)(t^{s−1} + t^{−s})dt`, `θ(t) = ∑_{ℤ[i]}e^{−πt|α|²}`, the
   constant term at `s = 1` is `C = ∫₁^∞(θ(t) − 1)(1 + 1/t)dt − 1 = ∑r₂(n)(e^{−πn}/(πn) + E₁(πn)) − 1`
   (`E₁` the exponential integral, by its continued fraction, checked against its power series). Then

   **`E*(i, s) = 1/(s − 1) + C + O(s − 1)`, `C = γ − log(4π·|η(i)|⁴) = γ − log(2ϖ²/π) = −0.89912030107…`**,

   which is Kronecker's formula `C(z) = γ − log(4π·y|η(z)|⁴)` at `z = i` (the general formula
   `[memory]`), and, with 5, its Chowla–Selberg form.

**Deligne's conjecture for `T`.** `T = H²_tr(X, ℚ)` is the rank-2 transcendental part of `H²` of the
Fermat quartic, Hodge type `(2, 0) + (0, 2)`, `L(T, s) = L(η(4z)⁶, s)` (S41 stage 3 `[script]`).
- Gamma factor (S40(g)): `Γ_ℂ(s)`. Critical integers: `m = 1, 2`. `d^+ = d^− = 1` `[memory]`.
- Deligne 1979, Conj. 1.8 `[source]`: for a critical motive `M`, `L(M, 0) ∈ c^+(M)·ℚ^×` (if the value
  is not zero). With `L(T, m) = L(T(m), 0)` and `c^+(T(m)) = (2πi)^{m·d^{±}}c^{±}(T)`,
  `± = (−1)ᵐ` (Deligne (5.1.8) `[memory]`):

  **`L(T, 1) ∈ 2πi·c^−(T)·ℚ^×`, `L(T, 2) ∈ (2πi)²·c^+(T)·ℚ^×`.**
- What result 3 says: `L(T, m)/πᵐ ∈ ℚ·(ϖ/π)²` for `m = 1, 2`. So the conjecture holds for `T` if and
  only if `c^+(T)` and `c^−(T)` are both in `ℚ̄^×·(ϖ/π)²` with the algebraic factors matching. The
  `π^{−2}` is the normalisation of the de Rham trace (`1/2πi` per degree; `[memory]`); the `ϖ²` should
  be the integral of the algebraic 2-form of `X` over a rational 2-cycle. Stage 6(c) computes that
  integral over a cell of Pham's polyhedron, a Beta value, and closes the comparison by hand.
- For Hecke characters of CM fields, Deligne's conjecture is a theorem (Blasius 1986) `[memory]`; the
  six forms of result 3 are of this kind, and their uniform shape `r·πᵐ(ϖ/π)^{k−1}` is what the theorem
  predicts with `c^± ∈ ℚ̄^×(ϖ/π)^{k−1}`.

The values in result 3 are classical in kind (Hurwitz 1899, Damerell 1970 for algebraicity
`[memory]`). Several are in Rogers–Wan–Zucker `[source]`.

### Worked example: `L(η(4z)⁶, 2)` from four coefficients, and the constant at `z = i`

`Λ(s) = (2/π)ˢΓ(s)L(s)` with `a_1, a_5, a_9, a_13 = 1, −6, 9, 10`. At `s = 2` the split Mellin integral
gives `L(2) = (π/2)²∑a_n[(2/(πn))²Γ(2, πn/2) + (2/(πn))Γ(1, πn/2)]`:

| `n` | `a_n` | contribution to `L(2)` |
|---|---|---|
| 1 | 1 | `0.8609525262` |
| 5 | −6 | `−0.0015566604` |
| 9 | 9 | `0.0000023580` |
| 13 | 10 | `0.0000000034` |
| sum | | `0.8593982272 = ϖ²/8` |

Then `Λ(2) = (2/π)²·ϖ²/8 = ϖ²/(2π²) = 0.3483009824 = η(i)⁴` (result 6).

For the constant at `z = i`: the shells `n = 1, 2, 4, 5` contribute `0.0986469, 0.0022305, 0.0000021,
0.0000001` to `∫₁^∞(θ − 1)(1 + 1/t)dt = 0.1008797`, so `C = −0.8991203`; and
`γ − log(2ϖ²/π) = 0.5772157 − 1.4763360 = −0.8991203`.

### Not done in stage 4
No Lean (TauCeti has `ϖ` and the AGM; it has no Kronecker limit formula, §0.5). The edge values
`L(ψ^j, 2j) = (1/8, 1/320, 1/15360)·ϖ^{2j}` for odd `j` are lattice sums `¼∑′λ(α)ᾱ^{−2j}`; a closed
form in the style of Hurwitz (values of `℘` at 2-torsion points) was not looked for. `c^±(T)` itself:
stage 6(c).

## Stage 5(a): the Siegel tower of `ℤ[i]` and `ℤ[ρ]` (script, 25 Nov 2026)

`scripts/numerics/siegel_tower_gauss.py`: standard library, under a second, exact integer
arithmetic, exits 0. "Results" are `[script]`; the derivations under them are elementary and written
out here (Lean for A: stage 5(b)).

### Definitions

- `L = ℤ[i]` (`D = −4`, `w = 4` units) or `L = ℤ[ρ]`, `ρ = e^{2πi/3}` (`D = −3`, `w = 6`), as lattices
  in `ℂ` with the inner product `⟨u, v⟩ = Re(uv̄)`. `N` is the norm, `tr = 2Re`.
- For a `g`-tuple `x = (x_1, …, x_g) ∈ L^g`, the **Gram matrix** is `T(x) = (⟨x_i, x_j⟩)`; the script uses
  `G = 2T`, which is integral. The **Siegel theta series of degree `g`** (genus `g`) is
  `θ_L^{(g)}(Z) = ∑_{x ∈ L^g} e^{πi tr(T(x)Z)}` on the Siegel upper half space
  `{Z = Zᵗ ∈ M_g(ℂ) : Im Z > 0}`. Its Fourier coefficients are the **representation numbers**
  `r_g(T) = #{x ∈ L^g : T(x) = T}` (our `Siegel/ThetaCoeff.lean`, `coeff_thetaModularForm`, for even
  unimodular `L` `[Lean]`). Degree 1 is the ordinary theta series `∑ r_L(n)qⁿ`.
- **Siegel's `Φ` operator** takes a form of degree `g` to one of degree `g − 1` by
  `Z ↦ lim_{t→∞} F(diag(Z, it))`; on coefficients it keeps the `T` of block shape `(T′ 0; 0 0)`.
- `GL₂(ℤ)` acts on Gram matrices by `T ↦ UᵗTU` (change of basis); `[T]` is the class and
  `ε(T) = #{U ∈ GL₂(ℤ) : UᵗTU = T}` the **automorphism number**. Each class has one **reduced**
  representative `0 ≤ 2b ≤ a ≤ c` (Lagrange–Gauss reduction).
- The **Koecher–Maass series** of a degree-two form with coefficients `a(T)` is
  `∑_{[T] > 0} a(T)/(ε(T) det(T)^s)`.
- An **order** of `K = ℚ(√D)` is a subring of finite index in `𝒪_K`; they are `O_f = ℤ + f𝒪_K`,
  `f ≥ 1` the **conductor**. The **multiplier ring** (ring of multipliers) of a lattice `M ⊂ K` is
  `O(M) = {λ ∈ K : λM ⊂ M}`; it is always an order, and `M` is a proper (invertible) ideal of it
  (Cox, *Primes of the form x² + ny²*, §7 `[memory]`). `O(M) = 𝒪_K` exactly when `M` is an ideal of `𝒪_K`.
- `a_K(m)` = number of ideals of `𝒪_K` of norm `m` `= r_L(m)/w`; `ζ_K(s) = ∑a_K(m)m^{−s}`;
  `ψ_K(f) = f∏_{p∣f}(1 − χ_D(p)/p)`, the index `[(𝒪_K/f)^× : (ℤ/f)^×]`.

### Results

A. **The degree-two identity** (both rings). For `T = (a b; b c)`:

   `r_2(T) = ∑_γ #{α ∈ L : Nα = a, α ∣ γ}`, the sum over the (at most two) `γ ∈ L` with `Nγ = ac`,
   `tr γ = 2b`.

   Derivation: for a pair `(α, β)` with Gram matrix `T` put `γ = αβ̄`. Then `Nγ = NαNβ = ac`,
   `tr γ = 2Re(αβ̄) = 2b`, and `β = conj(γ/α)`. So the pairs are the `(α, γ)` with `α ∣ γ`. Since
   `(Im γ)² = ac − b² = det T`, `γ = b ± i√det T`; `γ ∈ L` forces `det T = m²` for `ℤ[i]` and
   `det T = 3m²/4` for `ℤ[ρ]`, the covolume squared times the square of an index. For `ℤ[i]` this is
   the known input `#{α : Nα = a, α ∣ b + id} + #{α ∣ b − id}` (up to `α ↦ ᾱ`). Checked against direct
   enumeration for all `T` with `a, c ≤ 25`: 29,296 matrices per ring.
B. **`Φ` returns degree one.** `r_2(diag(a, 0)) = r_L(a)`, and `r_L(a) = 4∑_{d∣a}χ₋₄(d)` for `ℤ[i]`,
   `6∑_{d∣a}χ₋₃(d)` for `ℤ[ρ]` (`r_hex`), `a ≤ 400`.
C. **Degree three is supported on singular `T`.** Every triple of elements of norm `≤ 5` has a Gram
   matrix of determinant 0 (9,261 and 6,859 triples): three vectors in a plane are dependent. On
   singular `T` it is degree two again: the Gram matrix of `(α, β, α + β)` forces the third vector, and
   `r_3 = r_2` there (all `T` with `a, c ≤ 10`). The same holds for every `g ≥ 3`: **for a lattice of
   rank 2 the tower is exhausted at degree 2.**
D. **The Koecher–Maass series, split by conductor.** For every `n ≤ 40` and both rings:
   - `∑_{[T], det T = covol²·n²} r_2(T)/ε(T) = σ(n)`;
   - the classes whose sublattice has multiplier ring `O_f` contribute exactly `ψ_K(f)·a_K(n/f)`, where
     `f = n/gcd(a, 2b, c)` is read off `T`.

   As Dirichlet series (`covol² = 1` for `ℤ[i]`, `3/4` for `ℤ[ρ]`):

   **`∑_{[T]>0} r_2(T)/(ε(T)det(T)^s) = covol^{−2s}·ζ(2s)ζ(2s − 1) = covol^{−2s}·ζ_K(2s)·ζ(2s − 1)/L(2s, χ_D)`,**

   **the layer of conductor `f` being `covol^{−2s}·ψ_K(f)f^{−2s}·ζ_K(2s)`.**

   The coefficient identity `σ(n) = ∑_{f∣n}ψ_K(f)a_K(n/f)` is asserted for `n ≤ 2000`. `ε(T)` takes the
   values 2, 4, 8 on `ℤ[i]` and 2, 4, 12 on `ℤ[ρ]`.

   Derivation. A pair `(α, β)` with `T > 0` is a basis of a sublattice `M ⊂ L` of index `n`,
   `det T = covol²n²`. A sublattice whose Gram class is `[T]` has exactly `ε(T)` bases with Gram matrix
   `T`, so `∑_{[T]} r_2(T)/ε(T)` counts sublattices of index `n`: `σ(n)`, the coefficient of
   `ζ(2s)ζ(2s − 1)` (Hermite normal form). Split by `O(M) = O_f`: `𝒪_K M` is an ideal `𝔄` of index `f`
   over `M`, and locally `M` is `x·O_{f,p}`, so the `M` over a given `𝔄` are counted by
   `∏_p[𝒪_{K,p}^× : O_{f,p}^×] = ψ_K(f)`; hence the layer `ψ_K(f)f^{−s}ζ_K(s)` in the index variable. The
   sum over `f` is the Euler product `∏_p(1 − χ_D(p)p^{−s})/(1 − p^{1−s}) = ζ(s − 1)/L(s, χ_D)`. The local
   count is the one behind the class number formula for orders,
   `h(O_f) = h_K ψ_K(f)/[𝒪_K^× : O_f^×]` (Cox, Thm 7.24 `[memory]`).

**What this says about the working assumption** (S42-NOTES §2). The degree-two coefficients of `ℤ[i]`
are divisor counts in `ℤ[i]` (A), and their Koecher–Maass series sees every order of `ℚ(i)` with its
class-number factor `ψ_K(f)` (D). Two cautions, both found here: the **total** series
`ζ(2s)ζ(2s − 1)` is the same for every lattice of rank 2 and given covolume, so it does not see `K` at
all; the arithmetic sits in the split by class and conductor. And for a lattice of rank 2 the tower
stops at degree 2 (C); to climb higher the lattice has to grow (`𝒪_K^m`, or rank-16 lattices in
5(c)). Sublattice counting and the formula for `h(O_f)` are classical; the layer identity in this form
was not looked up in print (`[memory]` that it is standard).

### Worked example: index 2 and index 5

| ring | `n` | reduced `T` | `r_2(T)` | `ε(T)` | `r_2/ε` | `f` | prediction |
|---|---|---|---|---|---|---|---|
| `ℤ[i]` | 2 | `(2 0; 0 2)` | 8 | 8 | 1 | 1 | `a_K(2) = 1`: the ideal `(1 + i)` |
| | | `(1 0; 0 4)` | 8 | 4 | 2 | 2 | `ψ_K(2)a_K(1) = 2`: `2ℤ + iℤ` and `ℤ + 2iℤ` |
| `ℤ[i]` | 5 | `(5 0; 0 5)` | 16 | 8 | 2 | 1 | `a_K(5) = 2`: `(2 + i)`, `(2 − i)` |
| | | `(1 0; 0 25)`, `(2 1; 1 13)` | 8, 8 | 4, 4 | 2, 2 | 5 | `ψ_K(5) = 5·(4/5) = 4` |
| `ℤ[ρ]` | 2 | `(1 ½; ½ 1)·2` | 0 | 12 | 0 | 1 | `a_K(2) = 0`: 2 is inert in `ℤ[ρ]` |
| | | `(1 0; 0 3)` | 12 | 4 | 3 | 2 | `ψ_K(2) = 2·(1 + 1/2) = 3` |

The totals are `σ(2) = 3` and `σ(5) = 6`. For `ℤ[ρ]`, `n = 2`: the class of the hexagonal lattice
scaled by `√2` is not represented (no element of norm 2), and the three sublattices of index 2 are
rotations of each other by `ρ`, all with multiplier ring `ℤ[2ρ]`.

### Not done in 5(a)
Lean (stage 5(b)). Lattices of higher rank (`𝒪_K^m` with a Hermitian form), where degree three is
not degenerate. The Koecher–Maass series with the functional equation of the theta series (only its
Dirichlet series was used).

## Stage 5(b): the degree-two identity for `ℤ[i]` in Lean (25 Nov 2026)

`tau-track/TauTrack/SiegelDiagonal/GaussianTheta.lean`. Builds (`lake build`, 21,347 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. All results `[Lean]`.

Search (25 Nov 2026). Mathlib's `GaussianInt` (`ℤ√−1`) supplies `Zsqrtd.norm_mul`, `norm_conj`,
`re_star`, `im_star`, `GaussianInt.norm_eq_zero`, `toComplex_mul`, `toComplex_star`, `intCast_re`;
`Complex.inner` gives `⟪w, z⟫ = Re(z·w̄)`; `Set.BijOn`, `Set.InjOn.ncard_image`,
`Set.ncard_union_eq`. No representation-number results for binary forms by binary forms exist in
Mathlib or TauCeti (§0.2). Our `Siegel/ThetaFourier.lean` defines `repNumber L T = #{x ∈ Lⁿ : gram(x) = T}`
for any lattice in a real inner product space; `Siegel/ThetaCoeff.lean` identifies it with the Fourier
coefficient for even unimodular `L`. `ℤ[i]` is unimodular but odd, so the link below is to `repNumber`.

### Definitions
- `pairSet a b c = {(α, β) ∈ ℤ[i]² : Nα = a, Re(αβ̄) = b, Nβ = c}`: the pairs with Gram matrix
  `T = (a b; b c)`.
- `divSet a b c = {(α, γ) : Nα = a, Re γ = b, Nγ = ac, α ∣ γ}`.
- `divisorsOfNorm a γ = {α : Nα = a, α ∣ γ}`.
- `pairDiv (α, β) = (α, αβ̄)`.

### Results
1. `bijOn_pairDiv`: for `a > 0`, **`(α, β) ↦ (α, αβ̄)` is a bijection `pairSet a b c → divSet a b c`.**
   The inverse is `(α, γ) ↦ (α, conj(γ/α))`.
2. `mem_gamma_iff`, `divSet_eq_empty`, `pairSet_eq_empty`: if `ac − b² = d²` then `Re γ = b`,
   `Nγ = ac` holds exactly for `γ = b ± di`; if `ac − b²` is not a square there are no pairs.
3. `ncard_pairSet`: **for `a > 0` and `ac − b² = d²` with `d > 0`,
   `#pairSet a b c = #{α : Nα = a, α ∣ b + di} + #{α : Nα = a, α ∣ b − di}`**;
   `ncard_pairSet_of_eq`: for `ac = b²`, one term with `γ = b`.
4. `ncard_pairSet_zero`: Siegel's `Φ`: `#pairSet 0 0 c = #{β : Nβ = c}`, the coefficient `r_L(c)` of the
   degree-one theta series.
5. `repNumber_gaussLat`: **`Siegel.repNumber gaussLat (a b; b c) = #pairSet a b c`**: the count above is
   the representation number of our Siegel library for the lattice `gaussLat ⊂ ℂ` of stage 3(b1).

Together, 3 and 5 are the known input of S42 ("degree-two theta of `ℤ[i]` = Gaussian divisor counts"),
now proved; until this stage it was asserted by script only (`s42_evidence.py`, part A, and stage 5(a))
and listed as an open problem. The argument is elementary: it is the
classical correspondence between pairs of vectors and their Hermitian product (§0.3 lists what was
and was not found in print). Outline: `docs/PROOF-OUTLINES.md`, "S42 stage 5(b)".

### Worked example: `T = (5 3; 3 5)`
`ac − b² = 25 − 9 = 16 = 4²`, so `γ = 3 ± 4i`. The Gaussian integers of norm 5 are
`±(2 ± i)`, `±(1 ± 2i)` (8 of them). `3 + 4i = (2 + i)²`; its divisors of norm 5 are the
associates of `2 + i`: `2 + i, −1 + 2i, −2 − i, 1 − 2i` (4). Likewise `3 − 4i = (2 − i)²` has the 4
associates of `2 − i`. So `r_2(5 3; 3 5) = 4 + 4 = 8`: the pairs are `(α, β)` with `β = conj(γ/α)`, for
instance `α = 2 + i`, `γ = 3 + 4i`, `γ/α = 2 + i`, `β = 2 − i`: indeed `N(2 − i) = 5` and
`Re((2 + i)(2 + i)) = Re(3 + 4i) = 3`. `[script]` agrees (`siegel_tower_gauss.py`, part A, checks every
`T` with entries `≤ 25`).

## Stage 5(c): `E₈ ⊕ E₈` and `D₁₆⁺` part in degree 4 (statement and script, 25 Nov 2026)

`scripts/numerics/e8e8_d16.py`: standard library, under a second, exact, exits 0. Results 1–4 are
`[script]`; the statement is graded source by source.

### Definitions
- A lattice `L ⊂ ℝⁿ` is **even** if every `x·x` is even and **unimodular** (self-dual) if `L = L^∨`
  (covolume 1). In rank 16 there are exactly two even unimodular lattices `[memory]`:
  `E₈ ⊕ E₈`, and `D₁₆⁺ = D₁₆ ∪ (D₁₆ + (½, …, ½))` with `D₁₆ = {x ∈ ℤ¹⁶ : ∑xᵢ even}`.
- A **root** is a lattice vector of norm 2. Both lattices have 480 roots; those of `D₁₆⁺` are the
  `±eᵢ ± eⱼ`, since its glue vectors `(±½)¹⁶` have norm 4.
- `θ_L^{(g)}` is the Siegel theta series of degree `g` (stage 5(a)); for even unimodular `L` of rank `2k`
  it is a Siegel modular form of weight `k` for `Sp_{2g}(ℤ)` (our `Siegel/ThetaModular.lean` `[Lean]`).
  Here `k = 8`. Its coefficient at `T` is `r_g(T)`, the number of ordered `g`-tuples with Gram matrix `T`
  (`Siegel/ThetaCoeff.lean` `[Lean]`).
- A **cusp form** is a modular form killed by Siegel's `Φ`. The **Schottky form** `J` is a cusp form of
  degree 4 and weight 8 that vanishes on the locus of Jacobians of curves of genus 4 (Schottky 1888;
  the solution of the Schottky problem in genus 4).

### Statement and its sources
**The degree-`g` theta series of `E₈ ⊕ E₈` and `D₁₆⁺` are equal for `g ≤ 3`; for `g = 4` their difference
is a non-zero multiple of the Schottky form `J`.**
- Degree 4: `J = θ⁽⁴⁾_{E₈⊕E₈} − θ⁽⁴⁾_{D₁₆⁺}` up to a non-zero constant (Igusa 1981). `[source]`, SECONDARY:
  Oura–Poor–Salvati Manni–Yuen, arXiv:0811.2259 (Math. Ann.), read in full, define
  `J^{(g)} = θ^{(g)}_{E₈⊕E₈} − θ^{(g)}_{D₁₆⁺}` and say that at `g = 4` it is the Schottky form; Wikipedia
  ("Schottky form") attributes the identity to Igusa, *Schottky's invariant and quadratic forms*,
  Christoffel Symposium, Birkhäuser 1981, 352–362 (not read).
- The cusp forms of degree 4 and weight 8 form a space of dimension 1, spanned by `J` (Poor–Yuen,
  Bull. Austral. Math. Soc. 54 (1996) 309–315). `[source]`, SECONDARY (Wikipedia; paper not read).
- Degrees `≤ 3`: equality, with the work of Witt (1941) and Kneser (1967) and Igusa's degree-3 case
  `[memory]` for the attributions; Oura et al. state it in a part of the text that was not read in full.
  The structural reason `[memory]`: the space of Siegel modular forms of weight 8 for `Sp_{2g}(ℤ)` has
  dimension 1 for `g ≤ 3` (the Eisenstein series), and two theta series with constant term 1 in a
  one-dimensional space are equal. In degree 4 the space has dimension 2 (Eisenstein series and `J`);
  the difference has `Φ`-image the degree-3 difference, which is 0, so it is a cusp form, hence a
  multiple of `J`.

### Results (`[script]`)
1. **Degree 1**: `θ_{E₈⊕E₈} = θ_{D₁₆⁺} = E₄² = 1 + 480q + 61920q² + 1050240q³ + …`, up to norm 20, from
   `θ_{E₈} = (θ₂⁸ + θ₃⁸ + θ₄⁸)/2`, `θ_{D₁₆⁺} = (θ₂¹⁶ + θ₃¹⁶ + θ₄¹⁶)/2`.
2. **Degree 2 on roots**: pairs of roots with inner product `−2, −1, 0, 1, 2`: `480, 26880, 175680, 26880, 480`
   in both.
3. **Degree 3 on roots**: all 49 Gram matrices of root triples have the same number of triples in both
   lattices (`480³` triples in all; the count with the first root fixed is the same for five choices of
   that root, as transitivity of the automorphism groups on roots requires).
4. **Degree 4 on roots**: `r_4(T)` for `T` the Cartan matrices of the rank-4 root systems:

   | `T` | `E₈ ⊕ E₈` | `D₁₆⁺` | difference | difference / 5160960 |
   |---|---|---|---|---|
   | `A₁⁴` | 9,064,742,400 | 8,858,304,000 | 206,438,400 | 40 |
   | `A₂A₁²` | 1,799,884,800 | 1,861,816,320 | −61,931,520 | −12 |
   | `A₂²` | 399,974,400 | 369,008,640 | 30,965,760 | 6 |
   | `A₃A₁` | 203,212,800 | 192,890,880 | 10,321,920 | 2 |
   | `A₄` | 11,612,160 | 16,773,120 | −5,160,960 | −1 |
   | `D₄` | 7,257,600 | 2,096,640 | 5,160,960 | 1 |

   The `A₁⁴` row reproduces Table 1 of Dalla Piazza–Girola–Cacciatori (arXiv:1009.4133, JHEP 11 (2010)
   082; column `(2,2,2,2,0)`) exactly `[source]` (read through the HTML version). Every difference is a
   multiple of `5160960 = 2¹⁰·7!`, in the ratios `40 : −12 : 6 : 2 : −1 : 1`. By the statement, these are
   ratios of Fourier coefficients of `J`; the smallest determinant among the six is that of `D₄`
   (`det = 4`), where the difference is `±1` unit.

### Worked example: four orthogonal roots
In `E₈ ⊕ E₈`, fix a root `x₁` in the first `E₈`. The roots orthogonal to it are the 126 roots of an `E₇`
in the same `E₈` and all 240 roots of the other: 366. In `D₁₆⁺`, take `x₁ = e₁ + e₂`: the roots
orthogonal to it are `±(e₁ − e₂)` and the `±eᵢ ± eⱼ` with `i, j ≥ 3`, `2 + 364 = 366`. Same number: this is
degree 2. Going on, `E₈ ⊕ E₈` has `9064742400/480 = 18884880` ordered triples of further mutually
orthogonal roots, `D₁₆⁺` has `18454800`; the counts first part at four vectors.

### Not done in 5(c)
Lean (the counts are too large for `decide`; a Lean proof of equality in degree `≤ 3` needs the
dimension of `M_8(Sp_{2g}(ℤ))`). The coefficient of `J` itself in Igusa's normalisation. Vectors of norm
`> 2` in degrees 3 and 4.

## Stage 6(a): the characters of the Fermat quartic in Lean (25 Nov 2026)

`tau-track/TauTrack/FermatVarieties/Characters.lean` (general `d`, `m`) and `FermatVarieties/QuarticSurface.lean`
(`d = m = 4`, by `decide`). Builds (`lake build`, 21,351 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. All results `[Lean]`.

Search (25 Nov 2026). Mathlib has `ZMod`, `ZMod.val_neg_of_ne_zero`, `ZMod.natCast_eq_zero_iff`; TauCeti
at the pin has quartic Jacobi sums (`NumberTheory/JacobiSum/Quartic.lean`,
`NumberField/Cyclotomic/Four/JacobiSum.lean`, for stage 6(b)). Neither has the characters of a Fermat
variety or their Hodge levels. S41's `TatePoles/FermatQuartic.lean` works with the Dirichlet characters mod 8
that act on `NS(X)`, a different object.

### Definitions
- The group `μ_d^m/μ_d` (diagonal scalars removed) acts on `X_d^{m−2} : x₁^d + ⋯ + x_m^d = 0` by
  `xᵢ ↦ ζᵢxᵢ`. Its **characters** (eigenvalue labels) that occur in the primitive middle cohomology
  are the `a = (a₁, …, a_m) ∈ (ℤ/d)^m` with every `aᵢ ≠ 0` and `∑aᵢ = 0` (`fermatChars d m`), each with
  multiplicity one (Weil 1949; Shioda `[memory]`).
- The **level** `⟨a⟩ = (∑aᵢ)/d` with `aᵢ` read in `{1, …, d − 1}` (`charLevel`). The eigenline of `a`
  lies in `H^{p,q}` with `q = ⟨a⟩ − 1` (one of the two standard conventions `[memory]`).
- The **Galois action**: `u ∈ (ℤ/d)ˣ = Gal(ℚ(μ_d)/ℚ)` sends `a` to `ua` (`unitAct`). An eigenline is a
  **Hodge class** if its whole orbit has level `m/2` (type `(p, p)`); the others span the
  **transcendental** part.

### Results
1. General (`FermatVarieties/Characters.lean`): `dvd_sum_val` (`d ∣ ∑aᵢ`, so `⟨a⟩` is an exact quotient);
   `one_le_charLevel`, `charLevel_lt` (`1 ≤ ⟨a⟩ ≤ m − 1`); `neg_mem_fermatChars` and
   **`charLevel_neg`: `⟨−a⟩ = m − ⟨a⟩`**, the Hodge symmetry `H^{p,q} ↔ H^{q,p}` read on characters;
   `unitAct_mem_fermatChars`.
2. Quartic surface (`FermatVarieties/QuarticSurface.lean`, `decide`): **21 characters**
   (`card_fermatChars_four`), **levels 1, 2, 3 occurring 1, 19, 1 times**
   (`card_level_one/two/three`); level 1 is `(1,1,1,1)` and level 3 is `(3,3,3,3)`.
3. `units_zmod_four`, `unitAct_three`: `(ℤ/4)ˣ = {1, 3}` and `3` acts as `a ↦ −a`.
   **`level_two_stable`**: a character of level 2 keeps level 2 under the Galois group (from
   `charLevel_neg`, `4 − 2 = 2`), so all 19 level-2 eigenlines are Hodge classes; with the hyperplane
   class, 20 = the Picard number of `X` (S41).
4. **`transcendental_chars`**: the characters whose orbit leaves level 2 are exactly
   `T = {(1,1,1,1), (3,3,3,3)}`, one orbit (`orbit_one`): `rank T = 2`.
5. `level_two_selfConjugate`: `(2,2,2,2)` is the only level-2 character with `−a = a`, so the 19 fall
   into 10 Galois orbits (`1 + 9·2`).

Note for stage 8: the fourfold count `(fermatChars 4 6).card = 183` (4096 tuples) exceeds the default
recursion depth of `decide`; stage 8 will raise `maxRecDepth` or count by shapes.

Outline: `docs/PROOF-OUTLINES.md`, "S42 stage 6(a)". The counts are classical (Shioda's description of
the Picard number of Fermat surfaces `[memory]`; asserted by `s42_evidence.py`, part D, `[script]`).

### Worked example: the 19 characters of level 2
They have three shapes. Permutations of `(1,1,3,3)`: `4!/(2!2!) = 6`, sum `8`, level 2. Permutations of
`(1,3,2,2)`: `4!/2! = 12`, sum `8`. And `(2,2,2,2)`: 1. Total `6 + 12 + 1 = 19`. Conjugation swaps
`1 ↔ 3`: `(1,1,3,3) ↦ (3,3,1,1)` and `(1,3,2,2) ↦ (3,1,2,2)` stay in their shapes, `(2,2,2,2)` is fixed.
By contrast `(1,1,1,1)` (sum 4, level 1) goes to `(3,3,3,3)` (sum 12, level 3 = 4 − 1).

## Stage 6(b): Jacobi sums count the points of `X` and give `ψ` (script, 25 Nov 2026)

`scripts/numerics/fermat_jacobi.py`: standard library, exact arithmetic in `ℤ[i]`, well under a second,
exits 0, all odd `p < 200`. Results are `[script]` except where tagged.

### Definitions
- For `p ≡ 1 mod 4` fix a primitive root `g` mod `p` and the **quartic character** `χ` of `𝔽_p^×` with
  `χ(g) = i`; its values lie in `ℤ[i]`. `χ^r` for `r ∈ ℤ/4`.
- **Gauss sum** `g(χ^r) = ∑_t χ^r(t)e^{2πit/p}`; **Jacobi sum** `J(χ^r, χ^s) = ∑_{x+y=1} χ^r(x)χ^s(y)`.
  They satisfy `g(χ^r)g(χ^s) = J(χ^r, χ^s)g(χ^{r+s})` if `r + s ≠ 0` and `g(χ^r)g(χ^{−r}) = χ^r(−1)p`
  (Ireland–Rosen, ch. 8 `[memory]`).
- A Gaussian integer `π` is **primary** if `π ≡ 1 mod (1 + i)³`; each prime `p ≡ 1 mod 4` has exactly
  one primary prime factor in each conjugate pair. The **quartic residue symbol** `(x/π)₄` is the power
  of `i` congruent to `x^{(p−1)/4}` mod `π`.
- `ψ(α) = λ(α)α²` is the Hecke character (Grössencharakter) of `η(4z)⁶` (S41 stage 3; stage 3(a)).

### Results
A. **Weil's formula** (Weil 1949 `[memory]`): for `p ≡ 1 mod 4`

   `#X(𝔽_p) = 1 + p + p² + ∑_{a ∈ A} j(a)`, `j(a) = g(χ^{a₁})g(χ^{a₂})g(χ^{a₃})g(χ^{a₄})/p`,

   over the 21 characters `A` of stage 6(a). By the two Gauss-sum identities each `j(a)` is the exact
   Gaussian integer `J(χ^{a₁}, χ^{a₂})J(χ^{a₃}, χ^{a₄})χ^{a₁+a₂}(−1)` (or `χ^{a₁}(−1)χ^{a₃}(−1)p` when
   `a₁ + a₂ ≡ 0`). The formula equals the point count for every `p ≡ 1 mod 4` below 200, and
   `|j(a)| = p` for all 21 `a`: the Riemann hypothesis for `X` (Deligne), term by term. For `p ≡ 3 mod 4`,
   `x⁴` and `x²` take the same values, `X(𝔽_p)` is the split quadric and `#X(𝔽_p) = (p + 1)²`.
B. **The transcendental part is `ψ`.** `π = −χ(−1)J(χ, χ)` has norm `p` and is primary, and `χ = (·/π)₄`
   (checked: `g^{(p−1)/4} ≡ i mod π`). This is TauCeti's `isPrimaryGaussian_neg_apply_neg_one_mul_jacobiSum`
   and `norm_jacobiSum_eq_card_of_orderOf_eq_four` `[Lean, TauCeti]` (at our pin). Then

   **`j(1,1,1,1) = J(χ, χ)² = π² = ψ(π)`**, `j(3,3,3,3) = π̄² = ψ(π̄)`,

   so `j(1,1,1,1) + j(3,3,3,3) = a_p(η(4z)⁶)` (against the coefficients of `q∏(1 − q^{4n})⁶`). The two
   characters of `T` (stage 6(a)) carry Frobenius eigenvalues `ψ(π), ψ(π̄)`.
C. **The algebraic part.** For the 19 characters of level 2, `j(a) = p·u` with `u ∈ {1, i, −1, −i}`, and
   their sum is `p(4 + 3χ₋₄(p) + 6χ₈(p) + 6χ₋₈(p))`: the Galois character of `NS(X)` from S41 (multiplicities
   `5, 3, 6, 6` of `1, χ₋₄, χ₈, χ₋₈`), less the hyperplane. Hence for every odd `p < 200`:

   **`#X(𝔽_p) = 1 + p² + p(5 + 3χ₋₄(p) + 6χ₈(p) + 6χ₋₈(p)) + a_p(η(4z)⁶)`.**

The formulas are classical (Weil; the identification of the Jacobi sum with a primary prime goes back
to Gauss and Jacobi, and TauCeti formalises it).

### Worked example: `p = 13`
`g = 2`, `χ(2) = i`. `J(χ, χ) = 3 − 2i`, `χ(−1) = i⁶ = −1`, so `π = 3 − 2i`: norm 13, primary
(`3 ≡ 3`, `−2 ≡ 2 mod 4`). Check `χ = (·/π)₄`: `2³ = 8` and `(8 − i)/(3 − 2i) = 2 + i`, so `8 ≡ i mod π`.
`j(1,1,1,1) = π² = 5 − 12i`, `j(3,3,3,3) = 5 + 12i`, sum `10 = a₁₃(η(4z)⁶)`. The 19 level-2 terms are
`+13` seven times and `−13` twelve times: `13·(7 − 12) = −65 = 13(4 + 3 − 6 − 6)` (`13 ≡ 5 mod 8`). So
`#X(𝔽₁₃) = 1 + 13 + 169 + 10 − 65 = 128`, which is the direct count.

## Stage 6(c): Pham's polyhedron and the period of the 2-form (script, 25 Nov 2026)

`scripts/numerics/pham_polyhedron.py`: standard library, under a second, exits 0. Results are
`[script]` unless tagged.

### Definitions
- `U = {u⁴ + v⁴ + t⁴ = 1} ⊂ ℂ³` is the affine part of `X : u⁴ + v⁴ + t⁴ = w⁴`, which is isomorphic to
  `x⁴ + y⁴ + z⁴ + w⁴ = 0` over `ℚ(ζ₈)`. Its complement in `X` is the curve at infinity
  `C : u⁴ + v⁴ + t⁴ = 0`, a smooth plane quartic of genus 3.
- The **join** `A ∗ B ∗ C` of three finite sets is the simplicial complex with vertex set `A ⊔ B ⊔ C` and a
  triangle for each triple `(a, b, c)` (edges for each pair from different sets). **Pham's polyhedron**
  is `μ₄ ∗ μ₄ ∗ μ₄`: the vertex `ζʲ` of the first factor is the point `(ζʲ, 0, 0)` of `U`, and the triangle
  `(ζ^{j₁}, ζ^{j₂}, ζ^{j₃})` is the cell `{(ζ^{j₁}s₁^{1/4}, ζ^{j₂}s₂^{1/4}, ζ^{j₃}s₃^{1/4}) : s ≥ 0, ∑sᵢ = 1}`.
  `U` retracts onto it (Pham 1965 `[memory]`; "join" is Milnor's word, §0.4). `Δ` is the real cell
  (`j = 0`).
- `g = (g₁, g₂, g₃) ∈ μ₄³` acts by `u ↦ i^{g₁}u`, etc. The **Smith normal form** of an integer matrix is
  its diagonal form under invertible integer row and column operations; its entries give the ranks and
  torsion of homology.
- `ω = du ∧ dv/t³` is the holomorphic 2-form (the residue of `du dv dt/(u⁴ + v⁴ + t⁴ − 1)`); it is defined
  over `ℚ`.

### Results
A. **The complex**: 12 vertices, 48 edges, 64 triangles. The boundary matrices have Smith normal forms
   with all elementary divisors 1 (ranks 11 and 37), so **`H₀ = ℤ`, `H₁ = 0`, `H₂ = ℤ²⁷`**, no torsion;
   Euler characteristic `12 − 48 + 64 = 28 = 1 + 27`.
B. **The symmetry.** By the Hopf trace formula, the character of `μ₄³` on `H₂` is
   `∑(−1)^k tr(g | C_k) − 1`; decomposing it, **each character `a ∈ {1,2,3}³` occurs exactly once** and none
   with some `aᵢ = 0` (as `H₂ = H̃₀(μ₄)^{⊗3}` predicts). The 21 with `a₁ + a₂ + a₃ ≢ 0 mod 4` extend to the
   characters `(a₁, a₂, a₃, −∑aᵢ)` of `H²_prim(X)` (exactly the 21 of stage 6(a)); the 6 with sum `≡ 0`
   belong to `H¹(C)`, `2g = 6`. So **`27 = 21 + 6`**, the exact sequence of `X ⊃ C` read on characters.
C. **The period.** `ω` has character `(1,1,1)`: `u ↦ iu`, `v ↦ iv`, `t ↦ it` multiply it by `i·i·i⁻³ = i`;
   with `a₄ = 1` this is `(1,1,1,1)`, the type-`(2,0)` character of `T`. Over the real cell,

   **`∫_Δ du dv/t³ = Γ(1/4)³/(16Γ(3/4)) = ϖ²/(2√2) = 2.4307452569198932583…`**

   (50 digits from Stirling and the AGM; and, without the Gamma function, by quadrature: the substitution
   `v = (1 − u⁴)^{1/4}w` factorises it as `∫₀¹(1 − u⁴)^{−1/2}du · ∫₀¹(1 − w⁴)^{−3/4}dw = (ϖ/2)·(ϖ/√2)`, each
   factor to `10⁻¹²`). **Pham's cycle** `γ = (1 − g₁)(1 − g₂)(1 − g₃)Δ` is closed (its boundary in the
   simplicial model is 0), and

   **`∫_γ ω = (1 − i)³·ϖ²/(2√2) = −ζ₈ϖ²`**, `ζ₈ = (1 + i)/√2`.

**Deligne's conjecture for `T`, by hand** (stage 4 stated it). `ω` is defined over `ℝ`, so the period over
the conjugate cycle `F_∞γ` is the complex conjugate: `−ζ̄₈ϖ²`. The `F_∞`-eigencycles `γ^± = γ ± F_∞γ` have
periods `P^+ = −√2ϖ²` and `P^− = −√2·iϖ²`. With stage 4:

| | value | ratio |
|---|---|---|
| `L(T, 2)` | `ϖ²/8` | `L(T, 2)/P^+ = −1/(8√2)` |
| `L(T, 1)` | `ϖ²/(4π)` | `π·L(T, 1)/P^− = i/(4√2)` |

Both ratios are algebraic. This is Deligne's prediction `L(T, m) ∈ (2πi)^m c^{±}(T)·ℚ^×` with
`c^±(T) = P^±/(2πi)²` up to `ℚ̄^×` (the `(2πi)^{−2}` is the de Rham trace normalisation of stage 4,
`[memory]`). The `√2` is there because `γ^±` are not the `ℚ`-rational `F_∞`-eigenvectors of `T`; the
statement with `ℚ^×` needs the rational cycles of `T` and was not attempted. For CM motives the
conjecture is a theorem (Blasius 1986 `[memory]`); this is a check by hand, not a proof.

### Worked example: the Gamma values
`Γ(1/4) = 3.6256099082…`, `Γ(3/4) = π√2/Γ(1/4) = 1.2254167024…`. `Γ(1/4)³/(16Γ(3/4)) = 47.6588…/(16·1.22542) =
2.43075`, and `ϖ²/(2√2) = 6.87519/2.82843 = 2.43075`. The identity is `Γ(1/4)⁴ = 8πϖ²` (TauCeti's
`lemniscateConstant_eq_Gamma` `[Lean, TauCeti]`) with the reflection formula
`Γ(1/4)Γ(3/4) = π/sin(π/4)`.

### Not done in 6(c)
The `ℚ`-rational version of Deligne's conjecture for `T` (rational eigencycles, exact `ℚ^×` ratio). The
image of `H₂(U)` in `H₂(X)` and the intersection form on Pham's cycles (stage 7 uses lines instead).
Lean.

## Stage 7: gluing `NS` and `T`, and the flux constant (script, 25 Nov 2026)

`scripts/numerics/fermat_glue.py`: standard library, exact, about 3.5 s (it imports S41's
`fermat_quartic_ns.py`, which re-checks the 48 lines), exits 0. Results are `[script]` unless tagged.

### Definitions
- A **lattice** is a free ℤ-module `L` with a symmetric integral form; **even** if all `x·x` are even;
  `L^∨ = {x ∈ L ⊗ ℚ : x·L ⊂ ℤ}` is its **dual**. The **discriminant group** `A_L = L^∨/L` is finite of order
  `|det L|`; for even `L` it carries the **discriminant quadratic form** `q_L(x) = x·x mod 2ℤ`.
- **Gluing** (Nikulin 1979 `[memory]`; TauCeti `main`'s `Overlattice/Embedding.lean` `[Lean, TauCeti main]`,
  §0.5): if `L ⊕ M ⊂ H` with `H` unimodular and `L, M` mutually orthogonal and primitive, then
  `H/(L ⊕ M)` is the graph of an **anti-isometry** `γ : (A_M, q_M) → (A_L, −q_L)`; conversely every
  anti-isometry gives such an `H`. The elements `(γ(t), t)` are the **glue vectors**.
- `NS(X)` (Néron–Severi lattice) = the algebraic classes in `H²(X, ℤ)`; `T(X) = NS^⊥` the
  **transcendental lattice**. For a K3 surface `H²(X, ℤ)` is the **K3 lattice**, even unimodular of rank
  22 and signature `(3, 19)`.
- `H⁴(X × X, ℤ) ⊇ H² ⊗ H²` (Künneth; the cohomology of a K3 is torsion-free with `H¹ = H³ = 0`
  `[memory]`), and `H² ⊗ H² ≅ End(H²)` by `a ⊗ b ↦ (v ↦ (b·v)a)`, with intersection form `tr(φψ*)`. A class is
  a **Hodge class** if it lies in `H^{2,2}`; in `End(H²)` these are the endomorphisms preserving the Hodge
  decomposition.

### Results
A. **`NS` = the ℤ-span of the 48 lines**: rank 20, even, signature `(1, 19)`, `det = −64`, elementary
   divisors `1¹⁸·8²`, so `A_NS = (ℤ/8)²` (agrees with Aljovin–Movasati–Villaflor, §0.3 `[source]`). That the
   48 lines span all of `NS(X)`, of discriminant −64, is Schütt–Shioda–van Luijk, Prop. 6.2 (`[source]`,
   PRIMARY, stage 0 sources table; Mizukami earlier `[memory]`); it is consistent with B and C.
B. **`T` from the gluing condition**: of the 4 reduced even positive definite binary forms of
   determinant 64, exactly one has discriminant form `≅ −q_NS`: **`T = diag(8, 8)`** (classical for the
   Fermat quartic, Pjateckii-Shapiro–Shafarevich, Shioda–Inose `[memory]`). There are 16 anti-isometries
   `A_T → A_NS` (on a fixed basis of `A_T`).
C. **The glue**: `H = NS ⊕ T + {(γ(t), t)}` is even, unimodular (`det = −1`) of rank 22 and signature
   `(3, 19)`: the K3 lattice. **The Fermat automorphism `σ : x₀ ↦ ix₀`** permutes the 48 lines (`(P, a, b) ↦
   (P, a + 2, b)`), is an isometry of `NS`, and acts on `A_NS` as `γιγ⁻¹` for the rotation `ι : e₁ ↦ e₂ ↦ −e₁` of
   `T` (for all 16 choices of `γ`); `σ_NS ⊕ ι` maps `H` to `H`. So `σ` acts on `T` by complex multiplication
   by `i`, and the glue is what lets an automorphism of `NS` and one of `T` be one automorphism of `H²`.
D. **Hodge classes in `T ⊗ T`.** The Hodge endomorphisms of `T_ℚ` are `m + nι`, `m, n ∈ ℚ`
   (`End_Hdg(T_ℚ) = ℚ(i)`; stage 9(c) will prove the rank 2 in Lean). The projection of `H` to `T_ℚ` is
   `T^∨ = T/8` (asserted). Two lattices:
   - (i) **integral Hodge classes lying in `T ⊗ T`**: `φ = 0 ⊕ φ_T` is integral on `H` iff `φ_T(T^∨) ⊂ T`, iff
     `8 ∣ m, n` (asserted over all `(m, n) mod 8`). So the lattice is `8ℤ[ι]`, with
     **`½G·G = 64(m′² + n′²)`: flux constant `c = 64`**. These classes are algebraic with integer
     coefficients: `8·id_T = 8[Δ]₂₂ − 8·id_NS` (and `8 id_NS ∈ NS ⊗ NS` because `8NS^∨ ⊂ NS`), and `8ι` likewise
     from the graph of `σ`.
   - (ii) **the `T ⊗ T`-parts of integral Hodge classes of `H ⊗ H`**: `ℤ[ι]`. `id_T` is the `T ⊗ T`-part of
     the diagonal `Δ`, `ι` that of the graph of `σ` (C), and no more is possible since `φ_T(T) ⊂ T`. Here
     **`½G·G = m² + n²`: `c = 1`**.

   The index of (i) in (ii) is `64 = |A_T|`: the glue group. **Classes with `½G·G ≤ 24`**: in (i) only
   `G = 0`; in (ii) `∑_{k≤24} r₂(k) = 69` vectors, with `½G·G ∈ {0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20}`.

So S41 stage 2c's flux lattice `√c·ℤ[i]` has `c = 64` if a flux must lie in `T ⊗ T`, and `c = 1` for the
`T ⊗ T`-component of a flux that also has an `NS ⊗ NS`-component. The integral structure of `T ⊗ T` in
`H⁴(X × X, ℤ)` is therefore settled, given the two `[memory]` inputs of A and the
Künneth statement.

### Worked example: one glue vector
`A_T = (ℤ/8)²` is generated by `g₁ = (0, 1/8)`, `g₂ = (1/8, 0)` with `q_T(gᵢ) = 8/64 = 1/8` and
`b_T(g₁, g₂) = 0`. An anti-isometry sends `g₁` to an element `h₁` of order 8 in `A_NS` with
`q_NS(h₁) = 15/8 ≡ −1/8 mod 2` (48 of the 64 elements of `A_NS` have order 8). The glue vector `(h₁, g₁)` has
norm `15/8 + 1/8 ≡ 0 mod 2`; the representative found has norm 6, even, as unimodularity of an even lattice
requires.

### Not done in 7
The full list of primitive `(2,2)` fluxes `G = G_NS + G_T` with `½G·G ≤ 24` (needs a Kähler class and the
`NS ⊗ NS` part). The integral Hodge conjecture for `X × X` (only the rational one is known, S41).

## Stage 8(a)(b): the fourfold's intersection numbers and Galois character, explained (script, 25 Nov 2026)

`scripts/numerics/fermat_fourfold.py`, parts A and B: standard library, exact, about 7 s (it imports
`s42_evidence.py`, whose part E builds the 960 planes and re-checks the known input), exits 0. Results
are `[script]` unless tagged.

### Definitions
- `Y : x₀⁴ + ⋯ + x₅⁴ = 0` in `ℙ⁵`, a smooth quartic fourfold. Its **planes** (linear `ℙ²`s): for a matching
  of `{0, …, 5}` into three pairs `{a,b}, {c,d}, {e,f}` and `z₁, z₂, z₃` with `zᵢ⁴ = −1`, the plane
  `x_a = z₁x_b, x_c = z₂x_d, x_e = z₃x_f`: `15 · 4³ = 960` of them.
- The **intersection number** `P·P′` of two surfaces in a fourfold is the degree of their product in
  `H⁸`. For transverse surfaces it counts intersection points; for `P = P′` it is `c₂` of the **normal
  bundle** `N_{P/Y}`; for surfaces meeting along a curve it is the degree of the **excess normal bundle**
  (Fulton, *Intersection theory*, ch. 6 `[memory]`).
- `h = c₁(O(1))`; `H²` is the class of a codimension-2 linear section (a surface of degree 4).
- The **characters** of `μ₄⁶/μ₄` for `Y` are `a ∈ {1,2,3}⁶` with `∑aᵢ ≡ 0 mod 4`, as in stage 6(a); level
  `⟨a⟩ = ∑aᵢ/4`; level 3 is Hodge type `(2,2)`. `n₁(a)` is the number of entries equal to 1.

### Results
A. **Intersection numbers, two ways.**
   1. *Chern classes.* From `0 → N_{P/Y} → N_{P/ℙ⁵} = O(1)³ → N_{Y/ℙ⁵}|_P = O(d) → 0`:
      `c(N_{P/Y}) = (1 + h)³/(1 + dh) = 1 + (3 − d)h + (d² − 3d + 3)h²`, so **`P·P = d² − 3d + 3 = 7`** for `d = 4`.
      For planes meeting along a line `ℓ` (their span is a `ℙ³`), the excess bundle is
      `T_Y|_ℓ/T_{ℙ³}|_ℓ`, of degree `(6 − d) − 4`, so **`P·P′ = 2 − d = −2`**. For cubic fourfolds (`d = 3`) the same
      formulas give the familiar 3 and −1 `[memory]` for the cubic values.
   2. *From the planes alone.* `Y ∩ {x_a = z₁x_b, x_c = z₂x_d}` is the union of the four planes with
      `x_e = zx_f`, `z⁴ = −1`; so **`H² = P₁ + P₂ + P₃ + P₄`**, and there are 720 such groups (each plane in 3).
      Every plane meets every group in one of three patterns of common dimensions,
      `(0,0,0,1)`, `(1,1,1,2)`, `(2,2,2,3)`, and `H²·P = deg P = 1` gives `v₁ + 3v₀ = 1`, `3v₁ + v₂ = 1`, `3v₂ + v₃ = 1`
      for the unknown values `v_k` of an intersection of common dimension `k`. With `v₀ = 0` (disjoint
      planes), **`(v₁, v₂, v₃) = (1, −2, 7)`**: the intersection numbers of the known input follow from
      degree alone. Also `H²·H² = 4·7 + 12·(−2) = 4 = deg Y`, and, since for each choice of the free pair the
      240 groups partition the 960 planes, **`∑_P P = 240H²`**: the row sums 240 of the known input.
B. **The Galois character from characters.** The 183 characters have levels 2, 3, 4 with counts
   21, 141, 21. Weil's formula with all 183 exact Jacobi-sum terms reproduces `#Y(𝔽_p)` for the 21
   primes `p ≡ 1 mod 4` below 200. For the 141 characters of level 3:

   **`j(a) = p²·(2/p)^{n₁(a)}`**,

   so Frobenius at `p ≡ 5 mod 8`, which acts on `ℚ(ζ₈)` as `ζ₈ ↦ ζ₈⁵` (fixing `i`), acts on the class of `a` by
   `(−1)^{n₁(a)}`: the class is defined over `ℚ(i)` when `n₁(a)` is even, and needs `ℚ(ζ₈) = ℚ(i, √2)` when it
   is odd (the identification of Frobenius on a Tate class with the Galois action on its field of
   definition is `[memory]`). By shape: `(2⁶)` 1 and `(1²2²3²)` 90 are over `ℚ(i)` (91); `(1 2⁴ 3)` 30 and
   `(1³3³)` 20 need `√2` (50). For `p ≡ 3 mod 4`, `x⁴` and `x²` take the same values, `Y(𝔽_p)` is a non-split
   quadric, `#Y = 1 + p + p³ + p⁴`, and the one Frobenius-fixed character `(2,2,2,2,2,2)` has eigenvalue `−p²`
   (the rest are swapped in pairs `a ↔ −a`). With the class `h²`:

   **`t(k) = 1 + χ₋₄(k) + [k ≡ 1 mod 4]·∑_{a ≠ (2⁶)} χ₈(k)^{n₁(a)} = (142, 0, 42, 0)`**,

   the character computed geometrically from the planes in `s42_evidence.py`, part E. Hence the table:
   `46 = (142 + 42)/4` classes over `ℚ`, `92 = 1 + 91` over `ℚ(i)`, `142` over `ℚ(ζ₈)`.

That the planes span all Hodge classes and the integral Hodge conjecture for Fermat varieties are in
Aljovin–Movasati–Villaflor (§0.3, `[source]`); the derivations here are by standard tools.
(§0.3 found no published statement of `(142, 0, 42, 0)` or the 46/92/142 table.)

### Worked example: one group and one character
The four planes `{x₀ = ζ₈x₁, x₂ = ζ₈x₃, x₄ = zx₅}`, `z ∈ {ζ₈, ζ₈³, ζ₈⁵, ζ₈⁷}`, pairwise share the line
`{x₀ = ζ₈x₁, x₂ = ζ₈x₃, x₄ = x₅ = 0}`. Their sum is `H²`: `(P₁ + ⋯ + P₄)·P₁ = 7 − 2 − 2 − 2 = 1 = deg P₁`.
For the character `a = (1,1,2,2,3,3)` (level 3, `n₁ = 2`), `j(a) = +p²` at every `p ≡ 1 mod 4`: its class is
defined over `ℚ(i)`. For `a = (1,2,2,2,2,3)` (`n₁ = 1`), `j(a) = (2/p)·p²`: at `p = 5`, `−25`; the class
needs `√2`.

## Stage 8(c)(d): the transcendental part and the L-function of `H⁴(Y)` (script, 25 Nov 2026)

`scripts/numerics/fermat_fourfold.py`, parts C and D: standard library, exact, about 13 s in all
(parts A–D), exits 0. Results are `[script]` unless tagged.

### Definitions
- For `p ≡ 1 mod 4`, `χ`, `J(χ, χ)` and the primary prime `π = −χ(−1)J(χ, χ)` are those of stage 6(b);
  `ψ(π) = π²` for primary `π` (λ(π) = 1). `n₁(a)`, `n₃(a)` count the entries 1 and 3 of a character `a`.
- The **Euler factor** of a Galois representation `V` at a good prime `p` is `det(1 − Frob_p·X | V)`, with
  `X = p^{−s}`; two L-functions agree at `p` when their Euler factors agree, that is when the multisets of
  Frobenius eigenvalues agree.
- `H⁴(Y)` has rank 184: the class `h²`, 141 characters of level 3 (type `(2,2)`), 21 of level 2 (type
  `(3,1)`) and 21 of level 4 (type `(1,3)`).
- For `p ≡ 3 mod 4`, Frobenius sends the eigenline of `a` to that of `pa = −a` (it acts on `μ₄` by
  `ζ ↦ ζ^p` `[memory]`), so on `V_a ⊕ V_{−a}` its characteristic polynomial is `1 − c_aX²`, with `c_a` the
  eigenvalue of `Frob_p²`, the Jacobi-sum term of `a` over `𝔽_{p²}`.

### Results
C. **The signs `s(p)`.** For the 21 characters of type `(3,1)`:

   **`j(a) = p·π²·(2/p)^{n₁(a)}`**, and for type `(1,3)` the conjugate `p·π̄²·(2/p)^{n₃(a)}`

   (all 21 primes `p ≡ 1 mod 4` below 200). So **the 15 characters of shape `(1⁴2²)` carry `ψ`** (their
   eigenvalues are `pψ(π), pψ(π̄)`) and **the 6 of shape `(1⁵3)` carry `ψχ₈`**; the transcendental part of
   `H⁴(Y)` is `15·T(−1) ⊕ 6·(T ⊗ χ₈)(−1)`, and `s(p) = 15 + 6(2/p) = 21, 9` for `p ≡ 1, 5 mod 8`: the signs of the
   known input, derived. The rule `(2/p)^{n₁}` is the same as for level 3 (stage 8(b)).
D. **The L-function.**

   **`L(H⁴(Y), s) = ζ(s−2)⁴⁶ L(s−2, χ₋₄)⁴⁶ L(s−2, χ₈)²⁵ L(s−2, χ₋₈)²⁵ · L(η(4z)⁶, s−1)¹⁵ L(η(4z)⁶ ⊗ χ₈, s−1)⁶`**

   as an identity of Euler factors of degree 184 at **all 167 odd primes `p < 1000`**:
   - `p ≡ 1 mod 4`: the left side is `{p²} ∪ {j(a)}` from exact Jacobi sums; the right side is built from
     `p = a² + b²` alone (`ψ(π) = π²`, `π` primary), with no Jacobi sums;
   - `p ≡ 3 mod 4` (87 primes): one pass over `𝔽_{p²}` (`t² = −1`) gives all Jacobi sums there; **`Frob_p²` acts
     by `p⁴` on all 183 eigenlines**; the fixed line `(2,…,2)` has eigenvalue `g(η)⁶/p = (η(−1)p)³/p = −p²`
     (Gauss's `g(η)² = η(−1)p` `[memory]`, and the `𝔽_p` count of part B for `p < 200`); so the left side is
     `(1 − p⁴X²)⁹²`, as is the right side (`a_p = 0`, `det = −p²` at inert `p`).

   **Pole order at `s = 3`**: only `ζ(s − 2)` has a pole there (`L(1, χ) ≠ 0` for the three non-trivial
   characters; `L(η(4z)⁶, 2) = ϖ²/8 ≠ 0`, stage 4; `L(η(4z)⁶ ⊗ χ₈, 2) ≠ 0` `[memory]`, the edge of the strip).
   Over a field `K ⊂ ℚ(ζ₈)` the pole order is the number of characters trivial on `Gal(ℚ(ζ₈)/K)`, weighted:
   **46 over `ℚ`, 92 over `ℚ(i)`, 142 over `ℚ(ζ₈)`**, equal to the ranks of the algebraic classes defined over
   those fields (stage 8(b)): the Tate conjecture for `Y`, which holds here because the planes span
   (`[source]`, Aljovin–Movasati–Villaflor, §0.3).

The factorisation is the shape the Weil–Shioda theory of Fermat varieties predicts.
§0.3 found no published statement of these exponents.

### Worked example: `p = 5` and `p = 3`
`p = 5 = 1² + 2²`. The primary prime (`a` odd, `b` even, `a + b ≡ 1 mod 4`) is `π = −1 + 2i`;
`ψ(π) = π² = −3 − 4i`, `a₅ = ψ(π) + ψ(π̄) = −6`, `(2/5) = −1`. Eigenvalues on `H⁴`:
`25` (×92), `−25` (×50), `5ψ(π) = −15 − 20i` and its conjugate (×15 each), `−5ψ(π)` and its conjugate
(×6 each). Trace: `25·92 − 25·50 + 15·5·(−6) − 6·5·(−6) = 2300 − 1250 − 450 + 180 = 780`, and
`#Y(𝔽₅) = 1 + 5 + 5³ + 5⁴ + 780 = 1536`.
At `p = 3`: all 184 eigenvalues are `±9` (92 each), the trace is 0, and `#Y(𝔽₃) = 1 + 3 + 9 + 27 + 81 − 9 = 112`
(the non-split quadric).

## Stage 8(e): the plane lattice, the characters in Lean, and the theorems of Shioda and Ran (25 Nov 2026)

`scripts/numerics/fermat_fourfold.py`, part E (the whole script: exact, about 17 s, exits 0) and
`tau-track/TauTrack/FermatVarieties/QuarticFourfold.lean` (`decide`, about 33 s to build; `lake build` 21,353 jobs,
no `sorry`, axioms `propext, Classical.choice, Quot.sound`).

### Definitions
- The **plane lattice** `L` is the ℤ-span of the 960 plane classes in `H⁴(Y, ℤ)`: rank 142, positive definite
  (part E of `s42_evidence.py`). Its **elementary divisors** are the diagonal entries of the Smith normal form
  of its Gram matrix; their product is `det L = |L^∨/L|`.
- If `A : ℤ⁹⁶⁰ → L` sends the standard basis to the planes and `M` is the Gram matrix of a basis of `L`, then
  the 960 × 960 plane Gram matrix is `G = AᵀMA`; `A` is onto and `Aᵀ` is split injective, so **the non-zero
  elementary divisors of `G` are those of `M`**. For any 142 planes `B` independent over `ℚ`,
  `det G[B,B] = det(A_B)²·det M`, so `det L` divides every such minor.

### Results
1. **`det L = 2¹²⁶`, with elementary divisors `1¹⁰⁰·2²·4⁴·8³⁰·16⁴·32²`** `[script]`, as in
   Aljovin–Movasati–Villaflor, Table 1 (`[source]`, PRIMARY, §0.3). The 2-adic part: a Smith normal form of
   `G` over `ℤ/2⁸`, with each row packed into one Python integer (17-bit fields) so that a row operation is
   three integer operations; 142 pivots with valuations `0¹⁰⁰1²2⁴3³⁰4⁴5²` (sum 126) and the rest `≡ 0 mod 2⁸`.
   The odd part: the first greedy rank-142 principal minor has determinant `2¹²⁸`, a power of 2, so `det L`
   has no odd factor; that basis has index 2 in `L`.
2. **Lean, by `decide`** (`FermatVarieties/QuarticFourfold.lean`): `card_fermatChars_four_six` (**183 characters**),
   levels 1–5 occurring **0, 21, 141, 21, 0** times (`card_six_level_*`); the level-3 characters with an even
   number of 1s number **91**, with an odd number **50** (`card_six_level_three_even_ones/odd_ones`), the
   two classes of stage 8(b) (over `ℚ(i)`, needing `√2`). `[Lean]`
3. **Galois stability of the middle type**, in general: `middle_level_stable`: on a quartic Fermat
   hypersurface in `2k` variables, a character of level `k` keeps level `k` under `(ℤ/4)ˣ` (from
   `charLevel_neg`: `2k − k = k`), and `six_level_three_stable` is the case `k = 3`. So every one of the 141
   type-`(2,2)` eigenlines of `Y` is a Hodge class: with `h²`, 142. `[Lean]`

### The theorems of Shioda and Ran
- **Ran** (Z. Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980) 121–142, Thm 4.9;
  `[source]`, PRIMARY, stage 0): for a Fermat hypersurface of **prime** degree, every Hodge class is a
  rational combination of classes of algebraic cycles built inductively from linear subspaces.
- **Shioda** (T. Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 (1979) 175–184;
  `[source]`, SECONDARY, through da Silva, arXiv:2101.04739 Thm 2.6): the Hodge conjecture holds for Fermat
  varieties of degree `m` when `m` is prime or `m = 4` (and under a combinatorial condition on `m` in
  general).
- **For `Y`** (degree 4, dimension 4) the Hodge classes have dimension 142 (result 3), and the 960 planes
  already span them (rank 142, `s42_evidence.py`, part E `[script]`; AMV prove the integral version for
  these cases `[source]`). So the Hodge conjecture for `Y` is visible here directly: every Hodge class is
  a rational combination of planes.

### Worked example: the 2-adic elimination
Before any pivot, all 960 × 960 entries are `7, −2, 1, 0` mod `2⁸`; 100 pivots have odd value (valuation 0).
After them every remaining entry is even; the next two pivots have valuation 1, then four of valuation 2,
thirty of valuation 3, four of 4, two of 5: `2² · 4⁴ · 8³⁰ · 16⁴ · 32² = 2^{2 + 8 + 90 + 16 + 10} = 2¹²⁶`. The
discriminant group `L^∨/L` is therefore `(ℤ/2)² × (ℤ/4)⁴ × (ℤ/8)³⁰ × (ℤ/16)⁴ × (ℤ/32)²`, of order `2¹²⁶`.

## Stage 9(a): Hodge classes in Lean (25 Nov 2026)

`tau-track/TauTrack/HodgeStructures/HodgeClasses.lean` (general) and `HodgeStructures/WeightOneNoClasses.lean` (instance). Builds
(`lake build`, 21,357 jobs), no `sorry`, axioms `propext, Classical.choice, Quot.sound`. All results
`[Lean]`.

Search (25 Nov 2026). TauCeti at the pin has `Geometry/Hodge/` (35 files): `HodgeStructureOn W ω n` (a
bounded decreasing filtration `F` on a complex space with conjugation `ω`, `n`-opposed to its conjugate),
`HodgeStructure hℂ n` (the case of the conjugation induced by a lattice `ιℂ : V → Vℂ`), the Hodge
components `piece p = F^p ∩ conj F^{n−p}`, `mem_piece_iff_of_conj_eq`, `conj_mem_piece`,
`piece_iSupIndep`, `latticeConj_ι`, and weight-one structures (`WeightOne/`). It has no Hodge-class
predicate (§0.5: none on `main` either). `Paul-Lez/HodgeConjecture` is Apache-2.0; its
`HodgeStructure.Pure.hodgeClasses` (on a rational structure) is the model, credited in the file header;
no code is copied.

### Definitions
- A **pure Hodge structure of weight `n`** on a lattice `V` (TauCeti): a decreasing filtration
  `F^p ⊂ Vℂ = ℂ ⊗ V` such that `F^p ⊕ conj(F^{n+1−p}) = Vℂ` for every `p`. Its **Hodge components** are
  `H^{p,n−p} = F^p ∩ conj(F^{n−p})`, and `Vℂ = ⊕_p H^{p,n−p}` (TauCeti's `isInternal_piece`).
- The **Hodge classes of type `(k, n−k)`**: `hodgeClasses hs k = {x ∈ V : ιℂ x ∈ H^{k,n−k}}`, a subgroup of
  `V`. The interesting case is `n = 2k`: classes of type `(k, k)`.

### Results
1. `mem_hodgeClasses_iff_F`: **for `n = 2k`, `x ∈ V` is a Hodge class iff `ιℂ x ∈ F^k`**. A lattice vector is
   fixed by conjugation (`latticeConjugation_ι`), so it lies in `F^k ∩ conj F^k = H^{k,k}` as soon as it
   lies in `F^k`.
2. `iota_eq_zero_of_mem_hodgeClasses`, `hodgeClasses_eq_bot`: **off the middle (`n ≠ 2k`) there are no
   non-zero Hodge classes**: such an `x` would lie in `H^{k,n−k}` and, by conjugation, in `H^{n−k,k}`, and
   distinct Hodge components meet only in 0 (`piece_iSupIndep`).
3. `hodgeClasses_eq_bot_of_odd`: **a Hodge structure of odd weight has no Hodge classes.**
   `iota_injective_of_flat`: a flat lattice embeds in its complexification (so the hypotheses apply to
   every free lattice).
4. `mem_hodgeClasses_of_smul`: **the Hodge classes are saturated**: `m • x` Hodge with `m ≠ 0` implies `x`
   Hodge. So the lattice of integral Hodge classes is always primitive in `V`, the fact used for `NS(X)`
   in stage 7 and for the plane lattice of `Y` in stage 8(e).
5. `hodgeClasses_siegel_eq_bot`: **for every `Z` in the Siegel upper half-space, `siegelHodgeStructure Z`
   (weight one, our `Siegel/Hodge.lean`) has no Hodge classes**: the first cohomology of an abelian
   variety carries none. They first appear in `Λ²` (stage 9(b)).

Outline: `docs/PROOF-OUTLINES.md`, "S42 stage 9(a)".

### Worked example: the Fermat quartic, by hand
For `X` (stage 6–7) `H²` has weight 2, so Hodge classes have type `(1,1)`: by result 1 they are the integral
classes in `F¹ = H^{2,0} ⊕ H^{1,1}`, i.e. the classes orthogonal to the holomorphic 2-form `ω`. In `T`
(`diag(8,8)`, `ω = e₁ + ie₂`, stage 7) an integral `x = ae₁ + be₂` has `x·ω = 8(a + ib)`, which vanishes only for
`x = 0`: `T` contains no Hodge class, as the definition of `T` requires; the 20 independent Hodge classes
are those of `NS`. (This instance is not in Lean; 9(c) does the analogous computation for `T ⊗ T`.)

## Stage 9(b): `Λ²` of the Siegel Hodge structure at `Z = i·1₂` (Lean, 25 Nov 2026)

`tau-track/TauTrack/HodgeStructures/WeightTwoPlucker.lean` (general, and the instance) and `HodgeStructures/SiegelHOneZero.lean` (the
link to `siegelHodgeStructure`). Builds (`lake build`, 21,361 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. All results `[Lean]` unless tagged.

Search (25 Nov 2026). TauCeti at the pin has tensor products of Hodge structures
(`Geometry/Hodge/TensorProduct/`) but no exterior powers (none on `main` either, §0.5). It has
`latticeHodgeStructure_F` (`F¹` of a weight-one structure is the `i`-eigenspace of the transported `J`),
`latticeComplexification_realificationComplexEquiv_one_tmul`, `realificationComplexEquiv_tmul_tmul`, and
the standard lattice `ℤ^{l ⊕ l} → ℂ^{l ⊕ l}` with coordinatewise conjugation (`latticeConj_apply`). Our
`Siegel/ComplexStructure.lean` has `complexStructure_zero_one` (`J` at `Z = i·1`), and
`Siegel/FourierExpansion.lean` has `isSiegel_basePoint`. Mathlib supplies
`isCompl_span_singleton_of_isCoatom_of_notMem` and `LinearMap.isCoatom_ker_of_surjective`.

### Definitions
- `Λ²ℤ⁴` in **Plücker coordinates** `v₁₂, v₁₃, v₁₄, v₂₃, v₂₄, v₃₄`, indexed as TauCeti's `ℤ^{Fin 3 ⊕ Fin 3}`
  with each index paired with its complement (`inl 0, 1, 2 = 12, 13, 14`; `inr 0, 1, 2 = 34, 24, 23`). The
  **wedge pairing** `x ∧ y = x₁₂y₃₄ + x₃₄y₁₂ − x₁₃y₂₄ − x₂₄y₁₃ + x₁₄y₂₃ + x₂₃y₁₄` (`wedgeWith`).
- A **Hodge structure of weight 2 of K3 type** (`h^{2,0} = 1`): given `Ω ∈ Λ²ℂ⁴` with `Ω ∧ Ω = 0` and
  `Ω ∧ Ω̄ ≠ 0`, `F² = ℂΩ = H^{2,0}`, `F¹ = Ω^⊥` (`k3HodgeStructure`). Since `H^{2,0} ∧ H^{p,q} ≠ 0` only for
  `(p,q) = (0,2)`, `Ω^⊥ = H^{2,0} ⊕ H^{1,1}`: this is the usual `F¹` (by hand).
- For `Z ∈ ℍ₂`, `H^{1,0}` of `siegelHodgeStructure Z` is the `i`-eigenspace of its complex structure
  (TauCeti); `Λ²H^{1,0}` is the `(2,0)`-line of `Λ²H¹`.

### Results
1. `k3HodgeStructure`: a TauCeti `HodgeStructure` of weight 2 on `Λ²ℤ⁴` for every such `Ω`. The opposedness
   at `p = 1, 2` is `isCompl_ker_span`: the kernel of a non-zero functional and a line it does not contain
   are complementary; conjugation maps `ℂΩ` to `ℂΩ̄` and `Ω^⊥` to `Ω̄^⊥` (`map_conj_span`, `map_conj_ker`).
2. `mem_hodgeClasses_k3`: **its Hodge classes are the `x ∈ Λ²ℤ⁴` with `x ∧ Ω = 0`** (from stage 9(a)'s `F^k`
   criterion).
3. `latticeComplexification_siegel`: **the transported complex structure of `Z` acts on `ℂ^{n ⊕ n}` by the
   matrix `complexStructure (Re Z, Im Z)`** (two ℂ-linear maps agreeing on the lattice); so
   `mem_F_one_siegel_iff`: `v ∈ H^{1,0}` iff that matrix sends `v` to `iv`.
4. `omega_mem_F_one`: at `Z = i·1₂` (`basePointTwo`; the matrix is `J`), **`ω₁ = e₁ − ie₃` and `ω₂ = e₂ − ie₄`
   lie in `H^{1,0}(siegelHodgeStructure (i·1₂))`**, and `plucker_omega`: **`ω₁ ∧ ω₂ = Ω₀ = e₁₂ − ie₁₄ + ie₂₃ − e₃₄`**.
5. `mem_hodgeClasses_omegaI`: **for `Ω₀` the Hodge classes are `v₁₂ = v₃₄`, `v₁₄ = v₂₃`**, and
   `finrank_hodgeClasses_omegaI`: **they form a lattice of rank 4**, through an explicit isomorphism with
   `ℤ⁴` (`hodgeClassesEquiv`). This is the Picard number of `E_i × E_i` (`2 + rank End(E_i) = 4` `[memory]`).

Scope: the weight-two structure on `Λ²` is built directly from `Ω₀ = Λ²` of `H^{1,0}` (results 3–4), not
as a functorial exterior power of `siegelHodgeStructure`, which TauCeti does not provide. Outline:
`docs/PROOF-OUTLINES.md`, "S42 stage 9(b)".

### Worked example: the wedge with `Ω₀`
For `x = Σv_{ab}e_a ∧ e_b`, `x ∧ Ω₀ = (v₃₄ − v₁₂) + i(v₁₄ − v₂₃)`. So `e₁₂ + e₃₄` (the class `dx₁dx₂ + dy₁dy₂`,
`v₁₂ = v₃₄ = 1`) is a Hodge class, `e₁₂` alone is not (`x ∧ Ω₀ = −1`), and `e₁₃` is (`v₁₃` does not appear):
in `E_i × E_i` with coordinates `(x₁ + iy₁, x₂ + iy₂)`, `e₁ ∧ e₃ = dx₁ ∧ dy₁` is the class of a fibre
`{pt} × E_i`'s dual, a divisor. A basis of the rank-4 lattice: `e₁₂ + e₃₄`, `e₁₃`, `e₂₄`, `e₁₄ + e₂₃`.
`Ω₀ ∧ Ω₀ = 2(1·(−1) + (−i)(i)) = 0` and `Ω₀ ∧ Ω̄₀ = −4`.

## Stage 9(c): the Hodge classes of `T ⊗ T` have rank 2 (Lean, 25 Nov 2026)

`tau-track/TauTrack/HodgeStructures/IsotropicLine.lean`. Builds (`lake build`, 21,363 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. All results `[Lean]`.

Search (25 Nov 2026): as for 9(b); TauCeti's `TensorProduct/Basic.lean` (tensor products of Hodge
structures) is not used: `T ⊗ T` is built directly from `ω ⊗ ω`, as `Λ²` was in 9(b).

### Definitions
- On the standard lattice `ℤ^{l ⊕ l}` with an integral symmetric matrix `G`, the pairing
  `⟨u, v⟩ = ∑ uᵢGᵢⱼvⱼ` (`pairWith`). For `Ω` with `⟨Ω, Ω⟩ = 0` and `⟨Ω, Ω̄⟩ ≠ 0` and `w ≥ 1`, the **Hodge
  structure of weight `2w` with `H^{2w,0} = ℂΩ`** (`isoHodgeStructure`): `F^p = ⊤` (`p ≤ 0`), `Ω^⊥`
  (`1 ≤ p ≤ w`), `ℂΩ` (`w < p ≤ 2w`), `0` (`p > 2w`). Its Hodge numbers are `h^{2w,0} = h^{0,2w} = 1` and
  `h^{w,w} = rank − 2`; nothing else.
- `T = ℤe₁ ⊕ ℤe₂` with `ω = e₁ + ie₂`: the transcendental lattice of the Fermat quartic (stage 7), whose form
  `diag(8,8)` is replaced by the identity (proportional, so the same orthogonals and the same Hodge
  structure). **Complex multiplication by `i`** is the rotation `ι : e₁ ↦ e₂ ↦ −e₁`.
- `T ⊗ T` with basis `eₐ ⊗ e_b` and the product form; `H^{4,0} = ℂ(ω ⊗ ω)`.

### Results
1. `isoHodgeStructure`: a TauCeti `HodgeStructure` of weight `2w`, for every such `Ω` (same complement
   argument as 9(b), now for any `w ≥ 1` and any symmetric `G`).
2. `mem_hodgeClasses_iso`: **its Hodge classes of type `(w,w)` are the lattice vectors orthogonal to `Ω`.**
3. `hodgeT`, `hodgeClasses_T_eq_bot`: **`T` (weight 2, type `(2,0) + (0,2)`) has no Hodge classes**; and
   `iotaT_omega`: **`ι(ω) = −iω`**, so `ι` preserves the Hodge decomposition: `T` has complex multiplication by
   `ℤ[i]`.
4. `kron_omegaT`, `hodgeTT`: `T ⊗ T` with `Ω = ω ⊗ ω = e₁₁ + ie₁₂ + ie₂₁ − e₂₂`, weight 4.
   `mem_hodgeClasses_TT`: **its Hodge classes are the `x` with `x₁₁ = x₂₂` and `x₂₁ = −x₁₂`**, and
   `finrank_hodgeClasses_TT`: **they have rank 2** (`hodgeClassesTTEquiv`: `m(e₁⊗e₁ + e₂⊗e₂) + n(e₁⊗e₂ − e₂⊗e₁)`).
   Under `T ⊗ T ≅ End(T)` these are `id_T` and the complex multiplication `ι`, the two classes of stage 7;
   there, with the true form `diag(8,8)`, the integral ones have `½G·G = 64(m² + n²)` (`c = 64`).

So the rational statement of stage 7(D) (the Hodge classes of `T ⊗ T` form `ℚ(ι)`, rank 2) is now in Lean,
for the rank-2 structure with CM by `i`. Outline: `docs/PROOF-OUTLINES.md`, "S42 stage 9(c)".

### Worked example
`⟨ω ⊗ ω, x⟩ = x₁₁ + ix₁₂ + ix₂₁ − x₂₂ = (x₁₁ − x₂₂) + i(x₁₂ + x₂₁)`. For `x = e₁⊗e₁ + e₂⊗e₂` it is `1 − 1 = 0`: a
Hodge class (the identity). For `x = e₁⊗e₂ − e₂⊗e₁`: `i(1 − 1) = 0`: a Hodge class (`ι`). For `x = e₁⊗e₁`: `1 ≠ 0`. For
`x = e₁⊗e₂ + e₂⊗e₁` (the symmetric partner of `ι`): `2i ≠ 0`. `⟨Ω, Ω⟩ = 1 − 1 − 1 + 1 = 0`, `⟨Ω, Ω̄⟩ = 4`.

## Stage 9(d): the 404 Hodge classes of `X × X` from Künneth pieces (Lean, 25 Nov 2026)

`tau-track/TauTrack/FermatVarieties/KunnethCount.lean`. Builds (`lake build`, 21,379 jobs), no `sorry`, axioms
`propext, Classical.choice, Quot.sound`. Lean results `[Lean]`; the Hodge-number bookkeeping is
`scripts/numerics/kunneth_count.py` `[script]`.

Search (25 Nov 2026): TauCeti `Geometry/Hodge/Prod.lean` has the direct sum `HodgeStructureOn.prod` with
`prod_F` and `prod_piece`; with Mathlib's `IsBaseChange.prodMap` (`RingTheory/TensorProduct/IsBaseChangePi.lean`)
and TauCeti's `latticeConjugation_prodMap_toEquiv_apply` it is a direct sum of Hodge structures on lattices.
`grep -rn "hodgeClasses\|Kunneth\|Künneth"` in Mathlib and TauCeti: no Hodge classes and no Künneth
decomposition of Hodge structures. TauCeti's tensor product of Hodge structures is again not used.

### Definitions
- The **direct sum** `V ⊕ V'` of two Hodge structures of weight `n` (`hsProd`): `F^p(V ⊕ V') = F^pV × F^pV'`.
- A Hodge structure of weight `2k` is **pure of type `(k,k)`** (`pureHodgeStructure l k`) when
  `H^{k,k}` is everything: `F^p = ⊤` for `p ≤ k`, `0` for `p > k`. Example: `NS(X) ⊗ NS(X)`, or
  `H⁰ ⊗ H⁴` (the Tate structure `ℤ(−2)` [Tate twist]).
- A Hodge structure of weight `2k` of **type `(k+1,k−1) + (k−1,k+1)`** (`offHodgeStructure l k`): on
  `ℂ^{l ⊕ l}`, `H^{k+1,k−1} = A = {v : v_{inr j} = i v_{inl j}}` and `H^{k−1,k+1} = conj A`; the filtration is
  `⊤ / A / 0` with breaks at `k − 1` and `k + 1`. Example: `NS ⊗ T ⊕ T ⊗ NS` (`(1,1) ⊗ ((2,0) + (0,2))`).
- The **Künneth model** of `H⁴(X × X)` (`kunnethModel`): `pure(Fin 1, 2) ⊕ pure(Fin 200, 2) ⊕ off(Fin 40, 2) ⊕
  hodgeTT` of ranks `2 + 400 + 80 + 4 = 486 = b₄(X × X)`.

### Results
1. `mem_hodgeClasses_prod`, `hodgeClassesProdEquiv`: **the Hodge classes of a direct sum are the pairs of
   Hodge classes** (from `prod_piece`).
2. `hodgeClasses_pure_eq_top`, `pureEquiv`: **in a pure `(k,k)` structure every lattice vector is a Hodge
   class.**
3. `isCompl_kerA_kerB`, `offHodgeStructure`: `A` and `conj A` are complementary (`map_conj_kerA`), so the
   filtration is a TauCeti `HodgeStructure`. `mem_hodgeClasses_off`, `subsingleton_hodgeClasses_off`:
   **it has no Hodge classes.**
4. `finrank_hodgeClasses_kunnethModel`: **the Künneth model has Hodge classes of rank `2 + 400 + 0 + 2 = 404`.**
5. `finrank_hodgeClasses_of_equiv_kunnethModel`: **any Hodge structure `H` with `hKunneth : hodgeClasses H 2 ≃ₗ[ℤ]
   hodgeClasses kunnethModel 2` has 404.** The named hypothesis carries the geometric input: Künneth,
   `H¹(X) = H³(X) = 0`, `H²(X, ℚ) = NS ⊕ T`, `NS` of rank 20 and type `(1,1)` (`ρ = 20`, stage 7 `[script]`),
   `T` the structure `hodgeT` of 9(c) up to the form `diag(8,8)` versus `1` (same Hodge structure).
6. `[script]` `kunneth_count.py`: the Hodge numbers of `H⁴(X × X)` are `1, 40, 404, 40, 1`, so the 404 Hodge
   classes span `H^{2,2}` over `ℂ`; the pieces reproduce these numbers type by type. For a K3 of Picard
   number `ρ` with `End_Hdg(T_ℚ)` a field of degree `d` (Zarhin 1983 `[memory]`) the same count gives
   `2 + ρ² + d`: 404 for Fermat, 4 for a generic projective K3.

This matches stage 5 of S41 (`fermat_quartic_table.py` `[script]`): 404 explicit algebraic classes over
`ℚ(ζ₈)` and a pole of order 404 at `s = 3` of `L(H⁴(X × X), s)`. Outline: `docs/PROOF-OUTLINES.md`, "S42 stage
9(d)".

### Worked example
In `off(Fin 1, k)` take the lattice vector `x = (1, 0)` (`x_{inl} = 1`, `x_{inr} = 0`). Then
`φ_A(x) = x_{inr} − i x_{inl} = −i ≠ 0`, so `x ∉ F^k = A`: not a Hodge class. Its decomposition is
`x = a + conj(a)` with `a = (½, i/2) ∈ A` (`a_{inr} = i·a_{inl}`) and `conj(a) = (½, −i/2) ∈ conj A`: half
`(k+1,k−1)`, half `(k−1,k+1)`, nothing in `(k,k)`. In the model: `2` (points) `+ 20·20` (products of lines)
`+ 0` (the 80 mixed directions, each split like `x`) `+ 2` (`id_T`, `ι`) `= 404` of the `486` directions.

## Stage 10: the dictionary (25 Nov 2026)

`docs/DICTIONARY.md`; the numbers it quotes that no earlier stage asserts are in
`scripts/numerics/dictionary_examples.py` (standard library, exact, under a second, exits 0). No Lean in
this stage; no search needed beyond the stage-0 list.

### Definitions
An entry has four parts: the **modern name**; the older or informal name we used, in brackets; a
definition in one or two lines; one example from S41–S42 with its tag. Started from S42-NOTES §1.6 (12
rows) and extended by the planned list: motive, realisation, correspondence, Chow–Künneth projector, Tate
twist, weight, conductor, infinity type, Frobenius, Mumford–Tate group.

### Results
1. 30 entries: characters and L-functions (13), lattices and theta series (5), Hodge theory and motives
   (8), periods and special values (4). Every example is
   tagged; the statements of Deligne 1974 (weight), Nikulin 1979, Kahn–Murre–Pedrini 2008, Zarhin 1983,
   Blasius 1986, Tate's conjecture with poles and the level formula `|d_K|·N𝔣` are `[memory]`.
2. `[script]` `dictionary_examples.py`: (A) `η(4z)⁶ = ½∑_{α ≡ 1 mod 2} α²q^{Nα}` to `n = 400`; (B) at `p = 5`,
   `π = −1 + 2i` primary, `ψ(π) = −3 − 4i`, trace `−6`, determinant `25`, and `|a_p| ≤ 2p`, `a_p = 0` for
   `p ≡ 3 mod 4`, all `p < 1000`; (C) `ψ` has conductor `(2)`, level 16; (D) `r₂(n) = 4(1 ∗ χ₋₄)(n)`,
   `n ≤ 400`; (E) `#ℙᵐ(𝔽_p)`; (F) the Hodge group `U(1)` of `T` has `2 + 400 + 0 + 2 = 404` invariants on
   `H⁴(X × X)`, the Lean count of stage 9(d) obtained a second way.

### Worked example: one object through four realisations
The transcendental motive `t(X) = (X, Δ_T, 0)` of the Fermat quartic. **Betti**: `T = diag(8, 8)`, rank 2
`[script: fermat_glue.py]`. **Hodge**: type `(2,0) + (0,2)`, `ω = e₁ + ie₂` `[Lean: hodgeT]`. **ℓ-adic**: at
`p = 5`, Frobenius eigenvalues `ψ(π) = −3 − 4i` and `−3 + 4i`, trace `a_5 = −6` `[script]`. **Periods**:
`L(t(X), 2) = ϖ²/8` `[script]`. The infinity type `(2, 0)` of `ψ` is the Hodge type; the weight 2 is
`|−3 − 4i| = 5 = p^{2/2}`; the Hodge group `U(1)` explains why `T ⊗ T` has exactly 2 Hodge classes.

## Reusable components
`tau-track/TauTrack/HeckeCharacters/GaussPsiL.lean` (stage 3(b4)): `sgnPi`, `norm_sgnPi`, `sgnPi_two_mul`,
`sgnPi_two_mul_add_one`, `sgnPi_int_of_even`, `sgnPi_int_of_odd`, `sgnPi_neg_int`, `psiWeight`, `psiWeight'`,
`norm_psiWeight_le`, `sgnPi_sub_sgnPi`, `psiWeight_I_mul`, `psiTheta`, `altTheta`, `summable_mul_gaussTerm`,
`altTheta_eq`, `cosetMap`, `cosetMap_injective`, `mem_range_cosetMap`, `psiTheta_eq_coset`, `psiTheta_inv`,
`psiFE`, `psiFEPair`, `completedPsiL`, `differentiable_completedPsiL`, `completedPsiL_sub`, `psiZ`,
`completedPsiL_eq`, `tsum_norm_gaussTerm_two_le`.

`tau-track/TauTrack/FermatVarieties/KunnethCount.lean` (stage 9(d)): `hsProd`, `mem_hodgeClasses_prod`,
`hodgeClassesProdEquiv`, `pureF`, `pureHodgeStructure`, `hodgeClasses_pure_eq_top`, `pureEquiv`, `phiA`,
`phiB`, `mem_ker_phiA`, `mem_ker_phiB`, `map_conj_kerA`, `isCompl_kerA_kerB`, `offF`, `offHodgeStructure`,
`mem_hodgeClasses_off`, `subsingleton_hodgeClasses_off`, `kunnethModel`, `kunnethEquiv`,
`finrank_hodgeClasses_kunnethModel`, `finrank_hodgeClasses_of_equiv_kunnethModel`.

`tau-track/TauTrack/HodgeStructures/IsotropicLine.lean` (stage 9(c)): `pairWith`, `pairWith_star`, `pairWith_symm`,
`map_conj_span'`, `map_conj_ker'`, `map_conj_top'`, `isoF` (with `isoF_top/ker/span/bot`),
`isoHodgeStructure`, `mem_hodgeClasses_iso`; `omegaT`, `hodgeT`, `hodgeClasses_T_eq_bot`, `iotaT`,
`iotaT_omega`; `kron`, `omegaTT`, `kron_omegaT`, `hodgeTT`, `mem_hodgeClasses_TT`, `hodgeClassesTTEquiv`,
`finrank_hodgeClasses_TT`.

`tau-track/TauTrack/HodgeStructures/WeightTwoPlucker.lean` (stage 9(b)): `pluckerSign`, `dualVec`, `wedgeWith`,
`wedgeWith_star`, `isCompl_ker_span`, `k3F`, `latticeConjugation_std_apply`, `map_conj_span`,
`map_conj_ker`, `map_conj_top`, `k3HodgeStructure`, `mem_hodgeClasses_k3`, `omegaI`, `hodgeI`,
`mem_hodgeClasses_omegaI`, `hodgeClassesEquiv`, `finrank_hodgeClasses_omegaI`, `omega1`, `omega2`,
`J_mulVec_omega`, `plucker`, `plucker_omega`. `HodgeStructures/SiegelHOneZero.lean`:
`realificationComplexEquiv_one_tmul_std`, `latticeComplexification_siegel`, `mem_F_one_siegel_iff`,
`basePointTwo`, `complexStructure_basePointTwo`, `omega_mem_F_one`.

`tau-track/TauTrack/HodgeStructures/HodgeClasses.lean` (stage 9(a)): `hodgeClasses`, `mem_hodgeClasses`,
`latticeConjugation_ι`, `mem_hodgeClasses_iff_F`, `iota_eq_zero_of_mem_hodgeClasses`,
`iota_injective_of_flat`, `hodgeClasses_eq_bot`, `hodgeClasses_eq_bot_of_odd`, `mem_hodgeClasses_of_smul`.
`HodgeStructures/WeightOneNoClasses.lean`: `hodgeClasses_siegel_eq_bot`.

`tau-track/TauTrack/FermatVarieties/QuarticFourfold.lean` (stage 8(e)): `card_fermatChars_four_six`,
`card_six_level_one` … `card_six_level_five`, `onesCount`, `card_six_level_three_even_ones/odd_ones`,
`unitAct_three'`, `unitAct_one'` (any number of variables), `six_level_three_stable`,
`middle_level_stable` (quartic Fermat in `2k` variables).

`scripts/numerics/fermat_fourfold.py` (stage 8): `chern_planes(d)` (self- and line-intersection of
planes in a degree-`d` fourfold), the 720 groups of four planes summing to `H²`, `weil_terms(p)` (all 183
exact Jacobi-sum terms of the fourfold), the level-3 rule `j(a) = p²(2/p)^{n₁(a)}`; `jacobi_fp2(p)` (all
Jacobi sums of a quartic character over `𝔽_{p²}` in one pass, `p ≡ 3 mod 4`), `weil_terms_q`, `primary_pi`,
the Euler-factor comparison as multisets of eigenvalues.

`scripts/numerics/fermat_glue.py` (stage 7): exact rational linear algebra (`inverse`, `det`, `inertia`
(Sylvester), `rat_lattice_basis`, `int_lattice_basis`, `smith_divisors`), `disc_group` and `qform`/`bform`
(discriminant quadratic forms), the search for anti-isometries, `overlattice` (gluing), the action of
`σ` on the 48 lines and on `NS`.

`scripts/numerics/pham_polyhedron.py` (stage 6(c)): the join complex `μ₄ ∗ μ₄ ∗ μ₄`, boundary matrices,
`smith_diagonal` (elementary divisors of an integer matrix), `kunnethTrace` (Hopf trace formula),
`tanh_sinh` (double-exponential quadrature with accurate endpoint distances), `log_gamma`.

`scripts/numerics/fermat_jacobi.py` (stage 6(b)): Gaussian-integer arithmetic as pairs (`gmul`,
`gadd`, `gconj`, `gnorm`, `gdiv_exact`, `is_primary`), `count_points` (sparse convolution of the law of
`x⁴`), `primitive_root`, exact Jacobi sums of a quartic character and the Weil terms `j(a)`.

`tau-track/TauTrack/FermatVarieties/Characters.lean` (stage 6(a)): `fermatChars d m`, `charLevel`,
`mem_fermatChars`, `dvd_sum_val`, `val_pos_of_mem`, `one_le_charLevel`, `charLevel_lt`,
`neg_mem_fermatChars`, `charLevel_neg`, `unitAct`, `unitAct_mem_fermatChars`.
`FermatVarieties/QuarticSurface.lean`: `card_fermatChars_four`, `card_level_one/two/three`, `level_one_chars`,
`level_three_chars`, `units_zmod_four`, `unitAct_three`, `unitAct_one`, `level_two_stable`,
`transcendental_chars`, `orbit_one`, `level_two_selfConjugate`.

`scripts/numerics/e8e8_d16.py` (stage 5(c)): `e8_roots`, the roots of `E₈ ⊕ E₈` and `D₁₆⁺` in doubled
coordinates, `masks` (bitsets of roots by inner product), `triples_from`, `count4` (ordered root
4-tuples with a given Gram matrix), `theta_series`, `power` (theta functions `θ₂, θ₃, θ₄` as
`q^{1/4}`-series).

`tau-track/TauTrack/SiegelDiagonal/GaussianTheta.lean` (stage 5(b)): `gaussInt_norm_eq`, `re_mul_star`,
`finite_norm_eq` (finitely many Gaussian integers of a given norm), `pairSet`, `divSet`, `pairDiv`,
`ne_zero_of_norm_pos`, `bijOn_pairDiv`, `mem_gamma_iff`, `divSet_eq_empty`, `pairSet_eq_empty`,
`divisorsOfNorm`, `finite_divisorsOfNorm`, `divSet_eq_union`, `ncard_pairSet_eq_divSet`,
`ncard_pairSet`, `ncard_pairSet_of_eq`, `pairSet_zero`, `ncard_pairSet_zero`, `coe_gaussIntEquiv`,
`inner_gaussInt`, `repNumber_gaussLat`.

`scripts/numerics/siegel_tower_gauss.py` (stage 5(a)): arithmetic in `ℤ[i]` and `ℤ[ρ]` as integer pairs
(`mul`, `conj`, `norm`, `tr`, `bil`, `of_norm`, `divides`, `gammas`); `r2_formula` (degree-two
coefficients by the divisor identity), `r2_brute`; `reduced(det)` (reduced binary forms), `eps`
(automorphism numbers in `GL₂(ℤ)`), `psi_K`.

`scripts/numerics/lemniscate_periods.py` (stage 4): `log_gamma` (Stirling, `Decimal`), `euler_gamma`,
`coefficients(kind, j)` (the six forms), `L_value(a, N, k, m)` (critical values of a form with root
number 1 from the split Mellin integral), `e1_cf`, `e1_series` (the exponential integral two ways),
`RATIONALS` (the table of result 3).

`tau-track/TauTrack/HeckeCharacters/GaussNonvanishingReal.lean` (stage 3(c)): `gaussUnit` (the units as lattice
points), `gaussUnit_injective`, `norm_gaussUnit`, `gaussUnit_pow_four`; `gaussAbs`, `hasSum_gaussAbs`,
`gaussAbs_le`; `twenty_le_exp_pi`, `exp_neg_pi_le`, `succ_sq_le_four_pow`, `sq_mul_exp_le`;
`gaussPairEquiv : ℤ × ℤ ≃ gaussLat`, `norm_sq_gaussPair`; `fifthPow`, `hasSum_fifthPow`,
`hasSum_fifthPow_mul` (a geometric series over `ℤ²`); `gaussAbs_term_le`, `gaussAbs_one_le`,
`gaussAbs_one_lt`; `re_pow_four_add_nonneg`, `eight_mul_exp_le`; `re_gaussTheta_four_pos`;
`re_completedGaussL_four_pos` (the template: positivity of a Mellin transform at real points from a
positive integrand, via `reCLM.integral_comp_comm` and `setIntegral_pos_iff_support_of_nonneg_ae`);
`completedGaussL_four_ne_zero`, `completedPsiSqL_ofReal_ne_zero`, `completedPsiSqL_three_ne_zero`.

`scripts/numerics/gauss_theta_positivity.py` (stage 3(c)): `N4(t)`, `theta4(t)` (by shells),
`tail_integral(k, c)` (`∫₁^∞t^ke^{−ct}dt`, `Decimal`), `Lambda4(σ)` (Simpson on the split Mellin
integral).

`tau-track/TauTrack/HeckeCharacters/GaussPsiSquared.lean` (stage 3(b3)): `gaussIntEquiv`, `gaussLTerm`,
`gaussL_eq_tsum_gaussInt`, `summable_gaussLTerm`, `mulOnePlusI`, `evenSet`, `range_mulOnePlusI`,
`psiGauss_sq`, `gaussLTerm_mulOnePlusI`, `psiSqL`, `psiSqL_eq`, `completedPsiSqL`,
`differentiable_completedPsiSqL`, `completedPsiSqL_eq`, `completedPsiSqL_sub`.

`tau-track/TauTrack/HeckeCharacters/GaussPowerL.lean` (stage 3(b2)): `gaussTerm_eq`, `norm_gaussTerm`,
`summable_gaussTerm`, `summable_norm_gaussTerm`, `hasSum_gaussTheta`, `one_le_norm_of_ne_zero`,
`norm_gaussTheta_le`, `isBigO_gaussTheta`, `continuousOn_gaussTheta`, `gaussTheta_feq`,
`gaussFEPair`, `isStrong_gaussFEPair`, `completedGaussL`, `completedGaussL_eq_mellin`,
`differentiable_completedGaussL`, `completedGaussL_sub`, `gaussL`, `pow_div_sq_rpow`,
`finrank_gaussLat`, `hasSum_mellin_gaussTheta`, `completedGaussL_eq`, `completedGaussL_four_sub`.

`tau-track/TauTrack/HeckeCharacters/GaussTheta.lean` (stage 3(b1)): `gaussLat`, `mem_gaussLat`,
`I_mul_mem_gaussLat`, `gaussTheta`, `gaussTheta_inv`, `mulI`, `gaussTheta_eq_I_pow_mul`,
`gaussTheta_eq_zero`, `gaussTheta_four_inv`.

`scripts/numerics/harmonic_twists.py` (stage 3(a)): `gpow` (exact powers of Gaussian integers),
`harmonic_sum(k)`, `psi_power_coeff(j)`, `compute_pi`, `agm`, `bernoulli`, `gamma_inc` (`Γ(n, x)` for
integer `n`, `Decimal`), `L_chi4(s)` (critical values from the functional equation), `lattice_sum`.

`scripts/numerics/epstein_offline_zeros.py` (stage 2): `classes(s)` (Euler–Maclaurin for
`∑(20m + r)^{−s}`, complex `s`), `parts(s)` (`ζ`, `L(χ₋₂₀)`, `L(χ₋₄)`, `L(χ₅)`), `loggamma` (complex),
`rectangle`, `windings` (argument principle for several functions along one polygon), `newton`.

`tau-track/TauTrack/EpsteinZeta/ClassZeta.lean` (stage 1(c)): `card_infinitePlace`, `norm_ne_zero_iff`,
`fundamentalCone_eq`, `idealSetEquivNonzero`, `tsum_idealSet_eq_epsteinZeta`; `partialZeta`,
`partialZeta_eq_LSeries`, `differentiableAt_partialZeta`, `covolume_idealLattice_mk0`,
`tendsto_partialZeta_residue`; `completedPartialZeta`, `completedPartialZeta_one_sub`,
`completedPartialZeta_eq`; `exists_classRep`, `dedekindZeta_eq_sum_partialZeta`; `classL`,
`classL_eq_LSeries`, `differentiableAt_classL`, `completedClassL`, `completedClassL_one_sub`,
`tendsto_classL_residue`, `tendsto_classL_residue_of_ne_one`.

`tau-track/TauTrack/EpsteinZeta/PlanarLattice.lean` (stage 1(b)): `mixedInner_add_left`, `_smul_left`,
`_add_right`, `_smul_right`, `_neg_right`, `_zero_right` (bilinearity of TauCeti's `mixedInner`);
`rotLin`, `mixedInner_rot_rot`, `mixedInner_rot_left`, `mixedInner_self_rot`, `rot_rot`,
`mixedInner_rot_comb`; `rotLattice`, `epsteinZeta_rot`, `epsteinCont_rot`; `mem_scaleLattice`;
`epsteinCont_congr`; `completedEpstein_eq_cont` (`Λ = π^{−s}Γ(s)Z` off the poles of `Γ`);
`halfRank_eq_one`; `exists_mixedDual_eq`, `epsteinCont_mixedDual`, `completedEpstein_one_sub`;
`epsteinZeta_idealLattice`, `covolume_idealLattice_imagQuad`.

`scripts/numerics/epstein_class_group.py` (stage 1(a)): `reduced_forms(D)`, `kron(D, n)` (Kronecker
symbol), `is_fundamental`, `class_number_formula`, `rep(Q, D)` (representation numbers),
`fundamental_divisors(D)` (splittings `D = D₁D₂`), `roots_mod`.

S41's components are listed in `docs/batches/S41-progress.md`. `scripts/numerics/s42_evidence.py` has
`count_points` (points of a diagonal hypersurface by convolving the law of `x⁴`), `common_dim` (the
dimension of the intersection of two standard linear subspaces of a Fermat variety, by monodromy
around the cycles of two matchings) and an exact rank / inverse modulo `2⁶¹ − 1`.

## Statements kept as statements (Mumford–Tate, Kudla–Millson, the Hodge conjecture for `X × X`)

**Mumford–Tate group.** For a rational Hodge structure `V` with `h : 𝕊 = Res_{ℂ/ℝ}𝔾_m → GL(V_ℝ)`, the
Mumford–Tate group `MT(V)` is the smallest `ℚ`-algebraic subgroup of `GL(V)` whose real points contain
`h(𝕊(ℝ))`; the Hodge group `Hg(V)` is the smallest one containing `h(U(1))`. The Hodge classes in the
tensor spaces `V^{⊗m} ⊗ (V^∨)^{⊗n}` are exactly the invariants of `Hg(V)` `[memory]`. For `T` of the
Fermat quartic, `End_Hdg(T_ℚ) = ℚ(i)` (complex multiplication, `iotaT_omega` `[Lean]`) and
`Hg(T) = SO(T_ℚ)`, the norm-one torus of `ℚ(i)` (Zarhin 1983 `[memory]`); its invariants on `H⁴(X × X)`
number `2 + 400 + 0 + 2 = 404` `[script: dictionary_examples.py, F]`, the count of `kunnethModel` `[Lean]`.

**Kudla–Millson.** For an even lattice `L` of signature `(p, q)`, an arithmetic quotient `M = Γ∖D` of the
symmetric space of `SO(p, q)` and `n ≤ p`, the special cycles `C_T` of codimension `nq` (cut out by
`n`-tuples of lattice vectors with Gram matrix `T`, with a correction for singular `T`) have a generating
series `∑_T [C_T] q^T` that is a Siegel modular form of degree `n` and weight `(p + q)/2` with values in
`H^{nq}(M)` (Kudla–Millson, Publ. Math. IHÉS 71 (1990) `[memory]`). It is the cohomological form of the
Siegel tower of stage 5: the degree-`n` theta series counts `n`-tuples with Gram matrix `T`, and
Kudla–Millson replaces the count by the class of the cycle. As in S41, a statement only.

**The Hodge conjecture for `X × X`.** Every class in `H^{2k}(X × X, ℚ) ∩ H^{k,k}` is a `ℚ`-combination of
classes of algebraic cycles. For `k = 0, 4` this is trivial and for `k = 1, 3` it is the Lefschetz
`(1,1)` theorem with hard Lefschetz `[memory]`. For `k = 2`: the Hodge classes have rank `404 = h^{2,2}`
(`[Lean]` for the Künneth model, with the geometric input as the hypothesis `hKunneth`;
`[script: kunneth_count.py]` for `h^{2,2}`), and S41 exhibits 404 linearly independent algebraic classes
(`pt × X`, `X × pt`, 400 products of lines, `Δ_T`, the `T`-part of the graph of `σ`)
`[script: fermat_quartic_table.py]`. Algebraic classes are Hodge classes, so these span: the rational Hodge
conjecture for this `X × X` follows from the counts, in agreement with the literature (Buskin; Ramón-Marí
`[source, SECONDARY]`). Not formalised. The integral Hodge conjecture for `X × X` is not settled here
(stage 7 computes the integral Hodge classes in `T ⊗ T`, not their algebraicity).

## Open problems
- (stage 3(c)) `L(ψ², 3 + iτ) ≠ 0` for `τ ≠ 0`: needs the `3–4–1` inequality and a zero-free
  region argument for Hecke L-functions, or upstream (TauCeti `main`,
  `threeFourOne_re_neg_logDeriv_LSeries_nonneg`; riemann-hypothesis, `continuation_ne_zero_of_one_le_re`,
  statement only). The real point `s = 3` is done.
- The Gaussian-divisor formula for the degree-two theta series of `ℤ[i]`: proved in Lean in stage 5(b);
  a published statement was not found (§0.3).
- The Galois character `(142, 0, 42, 0)` and the point-count formula for `Y` are asserted by script
  only; no source found. Stage 8 derives them.
- Rogers–Wan–Zucker's printed `L(η(4z)⁶, 1)` differs from ours by a factor 2; the published version
  of their paper has not been checked.

## Sources (stage 0, 25 Nov 2026)

PRIMARY = the paper's own text or abstract was read. SECONDARY = stated by a later source that was read.

| Topic | Citation | Grade |
|---|---|---|
| Fermat varieties, linear cycles, integral Hodge | E. Aljovin, H. Movasati, R. Villaflor Loyola, *Integral Hodge conjecture for Fermat varieties*, arXiv:1711.02628 (eq. (6), Table 1; journal reference not verified) | PRIMARY |
| Linear subspaces of Fermat varieties | A. Degtyarev, I. Shimada, *On the topology of projective subspaces in complex Fermat varieties*, J. Math. Soc. Japan 68 (2016) 975–996, arXiv:1405.4683 | PRIMARY |
| Hodge conjecture, prime degree | Z. Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980) 121–142, Thm 4.9, numdam.org/item/CM_1980__42_1_121_0/ | PRIMARY |
| Hodge conjecture, degree 4 | T. Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 (1979) 175–184; G. da Silva Jr., arXiv:2101.04739 Thm 2.6, arXiv:2105.04695 Thm 2.26 | SECONDARY |
| Zeta function of a Fermat variety by Jacobi sums | T. Shioda, T. Katsura, *On Fermat varieties*, Tohoku Math. J. 31 (1979) 97–115, §3 | PRIMARY |
| Point counts, Jacobi sums as Hecke characters | A. Weil, Bull. AMS 55 (1949) 497–508; Trans. AMS 73 (1952) 487–495 | SECONDARY |
| The polyhedron of a Fermat variety | F. Pham, *Formules de Picard–Lefschetz généralisées et ramification des intégrales*, Bull. SMF 93 (1965) 333–367, Théorème 1, numdam.org/item/BSMF_1965__93__333_0/ | PRIMARY |
| Lemniscate sums | A. Hurwitz, *Ueber die Entwickelungscoefficienten der lemniscatischen Functionen*, Math. Ann. 51 (1899) 196–226, eq. (D), Table II, zenodo.org/records/1739284 | PRIMARY |
| Critical values of Hecke L-functions of imaginary quadratic fields | R. M. Damerell, *L-functions of elliptic curves with complex multiplication* I, II, Acta Arith. 17 (1970) 287–301; 19 (1971) 311–317 (normalisation not confirmed) | SECONDARY |
| Chowla–Selberg; `η(i) = Γ(1/4)/(2π^{3/4})` | S. Chowla, A. Selberg, *On Epstein's zeta-function*, J. reine angew. Math. 227 (1967) 86–110 (paper not read) | SECONDARY |
| Deligne's conjecture; gamma factors from Hodge numbers | P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. 33(2) (1979) 313–346: Def. 1.3, Conj. 1.8, Table 5.3 (English translation by Ghate–Beineke read) | PRIMARY |
| Zeros of Epstein zeta functions off the line | H. Davenport, H. Heilbronn, *On the zeros of certain Dirichlet series* I, II, J. London Math. Soc. 11 (1936) 181–185, 307–312; through Y. Lee, arXiv:1204.6297 | SECONDARY |
| Zeros of linear combinations of Euler products | E. Bombieri, D. Hejhal, Duke Math. J. 80 (1995) 821–862; through Hejhal, C. R. Acad. Sci. Paris 338 (2004), and Lamzouri–Lee, arXiv:2010.10490 | SECONDARY |
| Towers of theta lifts | S. Rallis, Compositio Math. 51 (1984) 333–399; S. Kudla, Invent. Math. 83 (1986) 229–255; through W. T. Gan, arXiv:2303.14918, Props 2.3, 3.2 | SECONDARY |
| `E₈ ⊕ E₈` and `D₁₆⁺` in degree ≤ 3 and 4 | Witt 1941; Igusa 1967; Kneser 1967; Igusa 1981; through Chenevier–Lannes, arXiv:1409.7616, ch. V §2 | SECONDARY |
| `NS` of the Fermat quartic: 48 lines, discriminant −64 | M. Schütt, T. Shioda, R. van Luijk, *Lines on Fermat surfaces*, J. Number Theory 130 (2010) 1939–1963, arXiv:0812.2377, Prop. 6.2 | PRIMARY |
| `T = diag(8, 8)`; the form `η(4τ)⁶`; point counts of `X` | M. Schütt, *Two lectures on the arithmetic of K3 surfaces*, arXiv:1202.1066, Ex. 17, 19, 30, Thm 29 (Livné 1995); LMFDB 16.3.c.a | SECONDARY |
| `L(η(4z)⁶, 2) = Γ(1/4)⁴/(64π)` | M. Rogers, J. Wan, I. Zucker, *Moments of elliptic integrals and critical L-values*, Ramanujan J., arXiv:1303.2259, Thm 5, eq. (24) | PRIMARY |
| Deligne's conjecture for the Fermat quartic, numerically | W. Yang, arXiv:2004.00820 | SECONDARY (abstract level) |
| `η(z)η(23z)` and `x³ − x − 1` | J.-P. Serre, *On a theorem of Jordan*, Bull. AMS 40 (2003) 429–440, §5.3 | PRIMARY |
| Degree 2, weight 1 Siegel forms are theta series | R. Weissauer, Math. Z. 210 (1992) 91–96; Raum–Ryan–Skoruppa–Tornaría, arXiv:1205.6255, eq. (9); Ibukiyama–Skoruppa, Abh. Math. Sem. Hamburg 77 (2007) 229–235 | SECONDARY |
| Hodge conjecture for `X × X` (S41) | N. Buskin, arXiv:1510.02852; Ramón-Marí (through Buskin's abstract) | SECONDARY |
| RH and Dirichlet GRH, formal proof | Lean FRO and Mathlib Initiative, statement of 21 Nov 2026, leanprover-community.github.io/blog/posts/riemann-hypothesis/ | PRIMARY |
| Schottky form `= θ⁽⁴⁾_{E₈⊕E₈} − θ⁽⁴⁾_{D₁₆⁺}` (stage 5(c)) | Oura–Poor–Salvati Manni–Yuen, *Modular forms of weight 8 for Γ_g(1,2)*, arXiv:0811.2259 (Math. Ann.); J.-I. Igusa, *Schottky's invariant and quadratic forms*, Christoffel Symposium, Birkhäuser 1981, 352–362 (not read); Wikipedia, "Schottky form" | SECONDARY |
| `dim S_8(Sp_8(ℤ)) = 1` | C. Poor, D. S. Yuen, Bull. Austral. Math. Soc. 54 (1996) 309–315 (through Wikipedia) | SECONDARY |
| `r_4(A₁⁴)` of `E₈ ⊕ E₈` and `D₁₆⁺` | Dalla Piazza, Girola, Cacciatori, arXiv:1009.4133, JHEP 11 (2010) 082, Table 1 (HTML version read) | PRIMARY (and reproduced by script) |

Still `[memory]`: Milnor's "join" description; Koecher–Maass series for theta series of binary forms;
Gauss's articles on representation of forms by forms (headings seen, text not read).
