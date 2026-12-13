# Key Identities, Structural Bridges, and Redundancy Notes

A concise index of the twelve master identities across all 33 Comparator-verified packages
(`14` in `MorleySmithFormal/`, `19` in `tau-track/`), the five structural bridges connecting them
across the 836-module `tau-track/` library, and five engineering/refactoring notes spotted during
the December 2026 audit.

---

## 1. Twelve Key Master Identities

| # | Identity / Equivalence | Lean Name & File | Provenance |
|---|---|---|---|
| **I1** | **Hecke recursion propagation & Ramanujan congruences** (`k ∈ {12, 16, 18, 20, 22, 26}`): `Δ · E₄^a · E₆^b ≡ σ_{k-1} (mod ℓ)` | `congr_of_prime` ([`HeckePropagation`](../MorleySmithFormal/HeckePropagation/Challenge.lean)), `congr_12`..`congr_26` ([`RamanujanCongruences`](../MorleySmithFormal/RamanujanCongruences/Challenge.lean)) | Classical (Ramanujan 1916, Swinnerton-Dyer 1973) |
| **I2** | **Serre derivative & Ramanujan vector field on `ℂ[E₂, E₄, E₆]`**: `∂₁₂ Δ = 0`, `D Δ = E₂ · Δ`, `D(P(E₂, E₄, E₆)) = (LP)(E₂, E₄, E₆)` | `serreDerivative_discriminant`, `D_aeval` ([`SerreDerivative`](../tau-track/TauTrack/SerreDerivative/Challenge.lean)) | Classical (Ramanujan 1916) |
| **I3** | **Level-11 Eisenstein congruence & functional equation**: `a_n(η(z)²η(11z)²) ≡ σ₁*(n) (mod 5)`; `Λ(2 − s) = 11^{s−1} Λ(s)`, `L(f₁₁, 1) > 0` | `eisenstein_congruence_mod_five` ([`ElevenFive`](../tau-track/TauTrack/ElevenFive/Challenge.lean)), `exists_newform_functional_equation` ([`ElevenFunctionalEquation`](../tau-track/TauTrack/ElevenFunctionalEquation/Challenge.lean)) | Classical (Palomar registered: `ElevenFive`) |
| **I4** | **All-genera Siegel theta modularity & `Sp(2n, ℤ)` generation**: `Θ_L((AZ + B)(CZ + D)⁻¹) = det(CZ + D)^k Θ_L(Z)` in every degree `n` | `map_symplectic` ([`SiegelTheta`](../tau-track/TauTrack/SiegelTheta/Challenge.lean)), `closure_eq_top` ([`SymplecticGeneration`](../tau-track/TauTrack/SymplecticGeneration/Challenge.lean)) | Classical (Siegel 1939) |
| **I5** | **Kaufhold–Maass–Cohen genus-2 singular series via Plücker cone `bc = x²`**: `(1 − χpX) Σ S_T(p^j) X^j = (1 − X)(1 − p²X²) F_{α, β+α}(X)` | `kaufhold`, `kaufG_eq` ([`SiegelSingularSeries`](../tau-track/TauTrack/SiegelSingularSeries/Challenge.lean)) | Classical (Kaufhold 1959, Maass 1971, Cohen 1975); Plücker-cone/Hensel proof |
| **I6** | **Hecke `L`-function of `ℚ(ζ₁₂)` with sign `−1` and central zero**: `Λ(4 − t) = −Λ(t)`, `Λ(2) = 0` via Rankin–Selberg unfolding at `Γ₀(144)` | `functional_equation` ([`HeckeZeta12`](../tau-track/TauTrack/HeckeZeta12/Challenge.lean)) | Classical (Hecke 1918, Tate 1950); Shimura–Rankin–Selberg proof |
| **I7** | **Montgomery hexagonal minimum & Lerch's formula**: `Θ_ρ(t) ≤ Θ_τ(t)`, `E_ρ(s) ≤ E_τ(s)`, `(Im τ)⁶|Δ(τ)| ≤ (Im ρ)⁶|Δ(ρ)|`; `∂_s ζ(0, a) = log Γ(a) − ½ log 2π` | `theta_minimal`, `epstein_minimal` ([`HexagonalMinimum`](../tau-track/TauTrack/HexagonalMinimum/Challenge.lean)), `deriv_hurwitzZeta_zero` ([`LerchFormula`](../tau-track/TauTrack/LerchFormula/Challenge.lean)) | Classical (Palomar registered: `HexagonalMinimum`); Conway-topograph/85-box & Stirling-kernel proofs |
| **I8** | **Li's 1997 derivative criterion for RH & GRH**: `RH ↔ λ_n(ξ) > 0 ↔ (1/(n−1)!) d^n/dx^n|_{x=1}[x^{n−1} log Re ξ(x)] > 0`, plus primitive `χ ≠ 1` and global GRH | `riemannHypothesis_iff_li_pos`, `liCoeff_xi_eq_iteratedDeriv_real`, `globalGRH_iff_li_deriv_pos` ([`LiCriterionGRH`](../tau-track/TauTrack/LiCriterionGRH/Challenge.lean)) | Classical (Li 1997, Bombieri–Lagarias 1999, Lagarias 2007) |
| **I9** | **Barner–Weil real-space positivity across `ζ`, Dirichlet `L(s, χ)`, and Dedekind `ζ_K`**: full two-way `↔` equivalences for RH, Dirichlet GRH, global GRH, and Dedekind ERH | `riemannHypothesis_iff_barnerWeilPositivity`, `globalGRH_iff_barnerWeilPositivity`, `dedekindERH_iff_barnerWeilPositivity` ([`WeilPositivityGRH`](../tau-track/TauTrack/WeilPositivityGRH/Challenge.lean)) | Classical (Weil 1952, Barner 1981); unified real-space pipeline |
| **I10** | **Odlyzko–Poitou discriminant lower bounds & finite unramified towers**: unconditional `4π e^γ ≈ 22.38` (general) / `4π e^{1+γ} ≈ 60.84` (totally real), sharpened under ERH to `44.76` / `215.33` | `odlyzko_poitou_rootDiscr`, `unramified_tower_finite` ([`OdlyzkoPoitou`](../tau-track/TauTrack/OdlyzkoPoitou/Challenge.lean)) | Classical (Odlyzko 1975–76, Poitou 1977) via contour-shifted `sech` kernel |
| **I11** | **Unconditional Tunnell–Waldspurger central `L`-value ratio (`n ≡ 3 mod 8`) & explicit level-32 quaternary theta / principal Gram-count identity**: `(√n · F_n(1)) / (√3 · F_3(1)) = (2B(n) − A(n))² / 16 = yoshidaCoeff32(principalMatRed(−n))² / 4`, plus Fermat rank-0 BSD on `E₁`, `n = 219` congruence/positive-rank/central-zero, and `yoshida32` on Pizer orders `R₁, R₂` of reduced discriminant `32` (index `16` in `𝒪_H`) | `tunnell_waldspurger_central_L_ratio`, `tunnell_congruent_number_iff`, `yoshida_genus_two_birth_and_bocherer_32` ([`TunnellBochererBSD`](../tau-track/TauTrack/TunnellBochererBSD/Challenge.lean)) | Palomar registered; Tunnell/Waldspurger/Gross classical (composite-level `N = 32` Gross proof + Gauss–Seeber 3-squares); **explicit level-32 Gram-matrix identity: prior status unknown** |
| **I12** | **Explicit level-37 Gram-count difference & Klein-quadric (`Λ² ℤ⁴`) all-`D` weighted cancellation**: `∑_{T ∈ Red_even(D)} yoshidaCoeff37a(T) / w(T) = 0` (`∀ D < 0`, counting imprimitive forms), singleton reduced-set vanishing + 9 separately proved Heegner cases, and character-weighted evaluations `2` (`D = −15`) and `3/2` (`D = −23`) | `orbital_bocherer_dichotomy_37a` ([`TunnellBochererBSD`](../tau-track/TauTrack/TunnellBochererBSD/Challenge.lean), [`OrbitalBocherer37.lean`](../tau-track/TauTrack/GrossZagier/OrbitalBocherer37.lean)) | Palomar registered; Yoshida/Böcherer as background; **explicit Klein-quadric signed-permutation cancellation proof & exact closed-form evaluations: prior status unknown** |

---

## 2. Five Unifying Structural Bridges

1. **The Klein Quadric / Cauchy–Binet Exterior Map `Λ² ℤ⁴ ≅ ℤ⁶`.**
   - `MorleySmithFormal/SiegelSimplexArea`: the 2D Gram determinant identity `‖u‖²‖v‖² − ⟨u, v⟩² = (u₁v₂ − u₂v₁)²`.
   - `CyclesOnTori/Subtori.lean` (`pluckerZ`): maps pairs of vectors in `ℤ⁴` to `Λ² ℤ⁴` to detect `J`-invariant planes as Hodge classes.
   - `HodgeStructures/SymplecticOrthogonal.lean`, `WeightTwoPlucker.lean`, and `SingularSeries/PluckerSingularSeries.lean` (`plucker`): maps Lagrangians of `ℤ⁴` onto the Plücker cone `bc = x²` (`Sp(4) ≅ Spin(3, 2)`) to prove Garrett's pullback and the Kaufhold–Maass–Cohen singular series.
   - `GrossZagier/OrbitalBocherer37.lean` (`pluckerInt`, `wedge2Gram`, `kleinIso37`): uses the same 6D Plücker coordinates and Pfaffian `p₀₁p₂₃ − p₀₂p₁₃ + p₀₃p₁₂ = 0` to prove universal all-`D` weighted cancellation at level `37`.
2. **The All-Genera Siegel `Φ`-Tower & Genus-of-Birth Ladder.**
   - `Siegel/SiegelPhiTower.lean` + `Siegel/CornerCompletion.lean` (`ker Φ = cusp forms` in every degree) → `Schottky/` (birth at genus `4` for `Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}`) → `GrossZagier/YoshidaGenusTwo.lean` and `TunnellBochererBSD` (birth at genus `2` for `yoshida32`).
3. **The Explicit-Formula & Contour Spine (`ζ → L(s, χ) → ζ_K`).**
   - One shared `ExplicitFormula/` foundation (`ExplicitFormula.lean`, `BarnerRealSpace.lean`, `WeilEquivalence.lean`, `SechPositivity.lean`) powers three independent Palomar packages: `LiCriterionGRH`, `WeilPositivityGRH`, and `OdlyzkoPoitou`.
4. **The `ℚ(ζ₁₂)` / CM Torus Spine (`E_i : y² = x³ − x` and `E_ρ : y² + y = x³`).**
   - Connects `HexagonalMinimum`, `EllipticStationarity`, `NeutralSublattices`, `QuadraticTwistRank`, `HeckeZeta12`, `TunnellBochererBSD`, and `HodgeOnPowers` / `Zeta12/AllGenera.lean`.
5. **The Definite-Quaternion Brandt & Cholesky Lattice Spine (`N = 11, 32, 37`).**
   - Shared Gram/theta machinery across `GrossZagier/Brandt11.lean`, `TunnellQuaternions.lean`, `LevelThirtySeven/Theta.lean`, `GrossTraceLocal.lean`, `GrossTraceAllD.lean`, and `BochererBridge.lean`.

---

## 3. Redundancies & Refactoring Shortcuts Noted in the Audit

1. **Duplicate rank-4 Cholesky/Gram embeddings (`thetaForm`, `coordEquiv`, `lattice`, `point`)**: `GrossZagier/GramPrime.lean`, `GrossZagier/TunnellQuaternions.lean`, `LevelThirtySeven/Theta.lean`, and `LevelThirtySeven/Shells.lean` each build ad-hoc rank-4 Euclidean embeddings. `GrossZagier/YoshidaGenusTwo.lean` (`evenQuaternaryLattice G` + `quatCoordEquiv G`) now provides a single generic constructor for any `[PosDefEvenQuaternary G]`.
2. **Kernel-replay weight trap (`LegendreThreeSquares.lean` vs `ThreeSquaresMod8.lean`)**: `HurwitzQuaternions/LegendreThreeSquares.lean` has zero downstream imports (keep it out of Comparator targets!), because importing it pulls `1.17 GB` of Hasse–Minkowski / CFT (`>33 GiB` RAM in `leanchecker`). `ThreeSquaresMod8.lean` (elementary Dirichlet + quadratic reciprocity + Gauss–Seeber `3 × 3` unimodular reduction) replays in `2.71 GiB` peak RSS.
3. **Three separate `Λ² ℤ⁴` Plücker implementations (`pluckerZ`, `plucker`, `pluckerInt`)**: `CyclesOnTori/Subtori.lean`, `HodgeStructures/SymplecticOrthogonal.lean`, and `GrossZagier/OrbitalBocherer37.lean` define compatible 6-tuples independently; a small shared `ExteriorTwoInt` helper would unify all three.
4. **Parallel Rankin–Selberg convolutions (`rsCoeff`)**: `RankinSelberg/LFunction.lean`, `RankinSelberg/TwoForms.lean`, and `PsiRankinSelberg/RankinL.lean` define parallel `rsCoeff` helpers.
5. **Intentional `Challenge.lean` restatements (not a redundancy bug)**: `GlobalGRH`, `DirichletGRH`, `DedekindERH`, `yoshidaCoeff32`, `quatRep2`, `plSum`, and `liCoeff` are intentionally restated inside `Challenge.lean` so each `Challenge.lean` imports only `Mathlib` for Comparator isolation.
