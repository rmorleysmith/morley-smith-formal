# Naming map: from batch folders to folders named by subject

Generated from `docs/naming-map.tsv` by `scripts/apply_naming_map.py --markdown`. The table is the concordance between the progress logs, which speak of batches (`S41` … `S56`) and of the file names used at the time, and the code as it is now laid out.

## The rule

- The folders `S41` … `S56` of `tau-track/TauTrack` held the files of one batch of work each. Every file in them moves to a folder named by its subject. The batch number stays in the module docstring and in the documents.
- A file's declarations move with it: the namespace `TauTrack.Sxx` becomes `TauTrack.<Folder>`. Declaration names are unchanged by the move; the few renamed afterwards, because their names said more or other than their statements, are listed under *Renames after the move* below.
- The folders that already had descriptive names (`Cohomology`, `Dedekind`, `ElevenFive`, `ElevenFunctionalEquation`, `Haberland`, `Laplace`, `LevelEleven`, `Manin`, `Orbifold`, `Puncture`, `RamanujanLValues`, `RamanujanTau`, `RankinSelberg`, `SerreDerivative`, `Siegel`, `SiegelTheta`, `SymplecticGeneration`, `Tones`, `TwoRings`, `Zeros`) are unchanged; ten of them are in the public repository under these names.
- File names that carry a level keep it: `27` and `32` are the conductors of `y² + y = x³` (CM by `ℤ[ρ]`) and `y² = x³ − x` (CM by `ℤ[i]`); `11`, `37`, `389`, `5077` are the conductors of the curves 11a1, 37a1, 389a1, 5077a1. In `LatticeLadder` the two CM points are written out: `AtRho`, `AtI`.

## New folders

| folder | subject | files |
|---|---|---|
| `BirchSwinnertonDyer` | the Birch and Swinnerton-Dyer formula for 11a1 from named inputs; torsion, Tamagawa numbers, Heegner points, a geodesic period; under modularity, rank at most the order of vanishing at 37 and 389 | 12 |
| `BirchSwinnertonDyerCM` | the Birch and Swinnerton-Dyer formula for the CM curve 27a3 (`y² + y = x³`) given `#Ш = 1`, with its torsion, Tamagawa product, period and central value | 16 |
| `CMCurves` | the two CM curves `y² + y = x³` (level 27, `ℤ[ρ]`) and `y² = x³ − x` (level 32, `ℤ[i]`): point counts, Gauss's theorems, their eta quotients as lattice series (Jacobi's triple product), modularity at every prime, Frobenius on `H²` of `E × E` | 19 |
| `CyclesOnTori` | classes of subtori, graphs, divisors and isogeny cycles on complex tori and on `E_i × E_i`; intersections, integral classes, the Abel–Jacobi curve | 15 |
| `Descent` | 2-descents: the ranks of 37a1, 389a1, 5077a1, the cubic fields they use, parity of valuations at 2, Selmer groups and `Ш[2]` | 10 |
| `EisensteinCongruences` |  | 6 |
| `EisensteinLine` | level-one Eisenstein series in `E₄`, `E₆`; the line `E₄³ − λE₆²`; supersingular zeros | 5 |
| `EpsteinZeta` | Epstein zeta functions of lattices: functional equation, the Gaussian integers, class zeta functions, planar lattices | 4 |
| `EtaQuotients` | eta quotients as modular forms and as functions on `X₀(N)`; congruences with `Δ`; Rademacher's `Φ`; Siegel functions | 10 |
| `ExteriorBridge` | the bitmask model of the exterior algebra identified with Mathlib's exterior powers; the Hodge classes of `Eⁿ` restated there; type `(p, p)`; the Bianchi relation | 7 |
| `FermatVarieties` | characters and Hodge counts of Fermat hypersurfaces; the instances of the Hodge conjecture from named inputs | 7 |
| `GaussianSurface` |  | 6 |
| `HeckeBoundary` | Hecke eigenvalues at the cusps of `X₀(11)`: the recursion, `a_p ≡ 1 + p` modulo the torsion, the Eisenstein series as a logarithmic derivative | 3 |
| `HeckeCharacters` | Hecke characters of `ℚ(i)` and their L-functions (`ψ`, `ψ²`, `αⁿ`): continuation, functional equation, non-vanishing | 8 |
| `HodgeOnPowers` | Hodge classes of `E × E′` and of `Eⁿ` in codimension 2; Picard numbers | 6 |
| `HodgeStructures` | Hodge classes of a Hodge structure on a lattice; weight two on `Λ²`; the Deligne circle; the statement of the Hodge conjecture for a sublattice | 9 |
| `KroneckerLimit` | Kronecker's first limit formula and its values at `i` and `ρ` | 7 |
| `LatticeCounts` | counts of lattice points as Lambert series: `r₂(N) = 4Σχ₋₄(d)`, the hexagonal lattice and `χ₋₃`, the pentagonal numbers | 5 |
| `LatticeLadder` | the ladder of lattice-point series `Σ αᵏ q^{N(α)}` at `ρ` and at `i`, rung by rung, with the Eisenstein factors: the cubic system at `ρ`, Ramanujan's identity for `Σσ(n)xⁿ`, four and eight squares | 25 |
| `LatticeWalks` |  | 8 |
| `LevelThirtySeven` | four lattices of level 37, their theta series, and the cusp form of 37a1 | 5 |
| `ManinSymbols` | Manin symbols at prime level: the linear system, `T₂`, certificates at 37 and 389 | 5 |
| `MixedHodge` | extensions of `ℤ(m)` by a Hodge structure: points of a torus, the Tate parameter | 3 |
| `ParityDescent` | 2-descents by the parity of valuations at any prime: rank 0 for 11a3, 11a1, 27a3; Fermat's theorem for cubes; the cubic fields used | 16 |
| `PsiRankinSelberg` |  | 43 |
| `Schottky` | the Schottky form: vanishing on products and block sums, the cusp property, the count behind genus 4, the boundary operator `Φ`, reflection loci | 10 |
| `ShaThreeDescent` |  | 26 |
| `SiegelDiagonal` | Siegel modular forms of degree two restricted to the diagonal; the theta series of the Gaussian integers in degree two | 4 |
| `SiegelEisenstein` |  | 25 |
| `SingularSeries` |  | 12 |
| `Systole` | the systole of a flat torus on the modular curve: maximum, saddle, cusp, the Epstein zeta function as its smooth form | 7 |
| `TatePoles` | orders of poles of products of L-functions, Euler factors of tensor squares | 4 |
| `WeilClasses` | Weil classes on abelian varieties of Weil type: Hodge on the whole family and on `X × X̂`, the discriminant, spinors, integral classes `θ^c/c!` | 6 |
| `WeilSeed` | the seed `X × X̂` as a member of the Weil family, the Lefschetz step at the seed, and the shape of Markman's theorem with semiregular transport as a named input | 8 |

## File by file, by batch

### S41

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S41/EpsteinFE.lean` | `EpsteinZeta/FunctionalEquation.lean` | `TauTrack.S41` → `TauTrack.EpsteinZeta` |
| `S41/GaussianFlux.lean` | `EpsteinZeta/GaussianIntegers.lean` | `TauTrack.S41` → `TauTrack.EpsteinZeta` |
| `S41/GaussianHecke.lean` | `HeckeCharacters/GaussianPsi.lean` | `TauTrack.S41` → `TauTrack.HeckeCharacters` |
| `S41/HeckePID.lean` | `HeckeCharacters/PrincipalIdealDomain.lean` | `TauTrack.S41` → `TauTrack.HeckeCharacters`; `TauTrack.S41.HeckeCharacterPID` → `TauTrack.HeckeCharacters.HeckeCharacterPID` |
| `S41/PoleCount.lean` | `TatePoles/PoleCount.lean` | `TauTrack.S41` → `TauTrack.TatePoles` |
| `S41/RankinSelberg.lean` | `TatePoles/LocalRankinSelberg.lean` | `TauTrack.S41` → `TauTrack.TatePoles` |
| `S41/SymplecticOrthogonal.lean` | `HodgeStructures/SymplecticOrthogonal.lean` | `TauTrack.S41.Wedge` → `TauTrack.HodgeStructures.Wedge` |
| `S41/TensorEuler.lean` | `TatePoles/TensorEuler.lean` | `TauTrack.S41` → `TauTrack.TatePoles` |
| `S41/FermatQuartic.lean` | `TatePoles/FermatQuartic.lean` | `TauTrack.S41.FermatQuartic` → `TauTrack.TatePoles.FermatQuartic` |

### S42

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S42/ClassZeta.lean` | `EpsteinZeta/ClassZeta.lean` | `TauTrack.S42` → `TauTrack.EpsteinZeta` |
| `S42/PlanarEpstein.lean` | `EpsteinZeta/PlanarLattice.lean` | `TauTrack.S42` → `TauTrack.EpsteinZeta` |
| `S42/FermatChars.lean` | `FermatVarieties/Characters.lean` | `TauTrack.S42` → `TauTrack.FermatVarieties` |
| `S42/FermatFourfoldChars.lean` | `FermatVarieties/QuarticFourfold.lean` | `TauTrack.S42` → `TauTrack.FermatVarieties` |
| `S42/FermatQuarticChars.lean` | `FermatVarieties/QuarticSurface.lean` | `TauTrack.S42` → `TauTrack.FermatVarieties` |
| `S42/GaussL.lean` | `HeckeCharacters/GaussPowerL.lean` | `TauTrack.S42` → `TauTrack.HeckeCharacters` |
| `S42/GaussNonvanishing.lean` | `HeckeCharacters/GaussNonvanishingReal.lean` | `TauTrack.S42` → `TauTrack.HeckeCharacters` |
| `S42/GaussPsi.lean` | `HeckeCharacters/GaussPsiSquared.lean` | `TauTrack.S42` → `TauTrack.HeckeCharacters` |
| `S42/GaussPsiL.lean` | `HeckeCharacters/GaussPsiL.lean` | `TauTrack.S42` → `TauTrack.HeckeCharacters` |
| `S42/GaussTheta.lean` | `HeckeCharacters/GaussTheta.lean` | `TauTrack.S42` → `TauTrack.HeckeCharacters` |
| `S42/HodgeClasses.lean` | `HodgeStructures/HodgeClasses.lean` | `TauTrack.S42` → `TauTrack.HodgeStructures` |
| `S42/HodgeClassesSiegel.lean` | `HodgeStructures/WeightOneNoClasses.lean` | `TauTrack.S42` → `TauTrack.HodgeStructures` |
| `S42/IsotropicHodge.lean` | `HodgeStructures/IsotropicLine.lean` | `TauTrack.S42` → `TauTrack.HodgeStructures` |
| `S42/KunnethCount.lean` | `FermatVarieties/KunnethCount.lean` | `TauTrack.S42` → `TauTrack.FermatVarieties` |
| `S42/SiegelGauss.lean` | `SiegelDiagonal/GaussianTheta.lean` | `TauTrack.S42` → `TauTrack.SiegelDiagonal` |
| `S42/SiegelLambdaTwo.lean` | `HodgeStructures/SiegelHOneZero.lean` | `TauTrack.S42` → `TauTrack.HodgeStructures` |
| `S42/WeightTwoPlucker.lean` | `HodgeStructures/WeightTwoPlucker.lean` | `TauTrack.S42` → `TauTrack.HodgeStructures` |

### S43

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S43/FermatHodgeChars.lean` | `FermatVarieties/SexticSurface.lean` | `TauTrack.S43` → `TauTrack.FermatVarieties` |
| `S43/FermatInstances.lean` | `FermatVarieties/HodgeConjectureInstances.lean` | `TauTrack.S43` → `TauTrack.FermatVarieties` |
| `S43/HodgeConjectureFor.lean` | `HodgeStructures/HodgeConjectureFor.lean` | `TauTrack.S43` → `TauTrack.HodgeStructures` |
| `S43/ShiodaInose.lean` | `CyclesOnTori/NeronSeveriProduct.lean` | `TauTrack.S43` → `TauTrack.CyclesOnTori` |
| `S43/Subtori.lean` | `CyclesOnTori/Subtori.lean` | `TauTrack.S43` → `TauTrack.CyclesOnTori` |
| `S43/WeilClasses.lean` | `CyclesOnTori/WeilClassesOnSurface.lean` | `TauTrack.S43` → `TauTrack.CyclesOnTori` |

### S44

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S44/DimensionCount.lean` | `Schottky/DimensionCount.lean` | `TauTrack.S44` → `TauTrack.Schottky` |
| `S44/ProductPrinciple.lean` | `Schottky/ProductPrinciple.lean` | `TauTrack.S44` → `TauTrack.Schottky` |
| `S44/Systole/Basic.lean` | `Systole/Basic.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |
| `S44/Systole/Convexity.lean` | `Systole/Convexity.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |
| `S44/Systole/Epstein.lean` | `Systole/Epstein.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |
| `S44/Systole/Extrema.lean` | `Systole/Extrema.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |
| `S44/Systole/Maximum.lean` | `Systole/Maximum.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |
| `S44/Systole/Saddle.lean` | `Systole/Saddle.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |
| `S44/Systole/Split.lean` | `Schottky/BlockSplit.lean` | `TauTrack.S44.Systole` → `TauTrack.Schottky` |
| `S44/Systole/Squeeze.lean` | `Systole/Squeeze.lean` | `TauTrack.S44.Systole` → `TauTrack.Systole` |

### S46

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S46/Blindness.lean` | `Schottky/MatroidBlindness.lean` | `TauTrack.S46` → `TauTrack.Schottky` |
| `S46/Dictionary.lean` | `Schottky/FourierDictionary.lean` | `TauTrack.S46` → `TauTrack.Schottky` |
| `S46/MinimalClass.lean` | `CyclesOnTori/MinimalClass.lean` | `TauTrack.S46` → `TauTrack.CyclesOnTori` |
| `S46/Reflections.lean` | `Schottky/ReflectionLines.lean` | `TauTrack.S46` → `TauTrack.Schottky` |
| `S46/Schottky.lean` | `Schottky/CuspForm.lean` | `TauTrack.S46` → `TauTrack.Schottky` |
| `S46/SplitReflection.lean` | `Schottky/ProductLocusReflection.lean` | `TauTrack.S46` → `TauTrack.Schottky` |

### S47

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S47/Degenerations.lean` | `CyclesOnTori/Degenerations.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/DeligneCircle.lean` | `HodgeStructures/DeligneCircle.lean` | `TauTrack.S47` → `TauTrack.HodgeStructures` |
| `S47/Discriminant.lean` | `WeilClasses/Discriminant.lean` | `TauTrack.S47` → `TauTrack.WeilClasses` |
| `S47/Divisors.lean` | `CyclesOnTori/Divisors.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/FermatSixfold.lean` | `FermatVarieties/Sixfold44.lean` | `TauTrack.S47` → `TauTrack.FermatVarieties` |
| `S47/IntegralWall.lean` | `CyclesOnTori/DividedPowers.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/Intersections.lean` | `CyclesOnTori/Intersections.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/Isogenies.lean` | `CyclesOnTori/Isogenies.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/LatticeCongruence.lean` | `Schottky/LatticeCongruence24.lean` | `TauTrack.S47` → `TauTrack.Schottky` |
| `S47/MinimalClassHomology.lean` | `CyclesOnTori/MinimalClassHomology.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/SchottkyCusp.lean` | `Schottky/NoCuspForms.lean` | `TauTrack.S47` → `TauTrack.Schottky` |
| `S47/Subvarieties.lean` | `CyclesOnTori/Subvarieties.lean` | `TauTrack.S47` → `TauTrack.CyclesOnTori` |
| `S47/WeilFamily.lean` | `WeilClasses/Family.lean` | `TauTrack.S47` → `TauTrack.WeilClasses` |

### S48

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S48/AbelJacobiClass.lean` | `CyclesOnTori/AbelJacobiClass.lean` | `TauTrack.S48` → `TauTrack.CyclesOnTori` |
| `S48/BSD11.lean` | `BirchSwinnertonDyer/Curve11.lean` | `TauTrack.S48` → `TauTrack.BirchSwinnertonDyer` |
| `S48/CircleType.lean` | `HodgeStructures/CircleType.lean` | `TauTrack.S48` → `TauTrack.HodgeStructures` |
| `S48/EtaCongruence.lean` | `EtaQuotients/Congruence11.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S48/EtaQuotient.lean` | `EtaQuotients/Level11Function.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S48/GeodesicFive.lean` | `BirchSwinnertonDyer/GeodesicFive.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S48/GlueIndex.lean` | `CyclesOnTori/GlueIndex.lean` | `TauTrack.S48` → `TauTrack.CyclesOnTori` |
| `S48/HeckeCycles.lean` | `CyclesOnTori/IsogenyCycles.lean` | `TauTrack.S48` → `TauTrack.CyclesOnTori` |
| `S48/HeegnerInfiniteOrder.lean` | `BirchSwinnertonDyer/HeegnerInfiniteOrder.lean` | `TauTrack.S48` → `TauTrack.BirchSwinnertonDyer` |
| `S48/HeegnerPoints.lean` | `BirchSwinnertonDyer/HeegnerPoints.lean` | `TauTrack.S48` → `TauTrack.BirchSwinnertonDyer` |
| `S48/IntegralClasses.lean` | `WeilClasses/IntegralClasses.lean` | `TauTrack.S48` → `TauTrack.WeilClasses` |
| `S48/MarkmanShape.lean` | `WeilSeed/MarkmanShape.lean` | `TauTrack.S48` → `TauTrack.WeilSeed` |
| `S48/MixedExtension.lean` | `MixedHodge/Extension.lean` | `TauTrack.S48` → `TauTrack.MixedHodge`; `TauTrack.S48.ActsTriviallyOnGraded` → `TauTrack.MixedHodge.ActsTriviallyOnGraded` |
| `S48/PointExtension.lean` | `MixedHodge/PointExtension.lean` | `TauTrack.S48` → `TauTrack.MixedHodge` |
| `S48/SecantSpinor.lean` | `WeilClasses/PureSpinor.lean` | `TauTrack.S48` → `TauTrack.WeilClasses` |
| `S48/SpinorModule.lean` | `WeilClasses/SpinorModule.lean` | `TauTrack.S48` → `TauTrack.WeilClasses` |
| `S48/Tamagawa11.lean` | `BirchSwinnertonDyer/Tamagawa11.lean` | `TauTrack.S48` → `TauTrack.BirchSwinnertonDyer` |
| `S48/TateExtension.lean` | `MixedHodge/TateParameter.lean` | `TauTrack.S48` → `TauTrack.MixedHodge` |
| `S48/Torsion11.lean` | `BirchSwinnertonDyer/Torsion11.lean` | `TauTrack.S48` → `TauTrack.BirchSwinnertonDyer` |
| `S48/WeilHodge.lean` | `WeilClasses/HodgeOnProduct.lean` | `TauTrack.S48` → `TauTrack.WeilClasses` |

### S51

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S51/AnalyticHalf37.lean` | `BirchSwinnertonDyer/AnalyticRank37.lean` | `TauTrack.S51` → `TauTrack.BirchSwinnertonDyer`; `TauTrack.S51.Modularity37` → `TauTrack.BirchSwinnertonDyer.Modularity37` |
| `S51/CodimTwo.lean` | `HodgeOnPowers/CodimTwo.lean` | `TauTrack.S51.CodimTwo` → `TauTrack.HodgeOnPowers.CodimTwo` |
| `S51/Cubic1556.lean` | `Descent/Cubic1556.lean` | `TauTrack.S51` → `TauTrack.Descent`; `TauTrack.S51.Cubic1556` → `TauTrack.Descent.Cubic1556` |
| `S51/Cubic20308.lean` | `Descent/Cubic20308.lean` | `TauTrack.S51` → `TauTrack.Descent`; `TauTrack.S51.Cubic20308` → `TauTrack.Descent.Cubic20308` |
| `S51/EtaLogDeriv.lean` | `EtaQuotients/LogDerivative.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S51/EtaQuotientPrime.lean` | `EtaQuotients/RootFunction.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S51/GeneralisedBSD.lean` | `BirchSwinnertonDyer/GeneralisedStatements.lean` | `TauTrack.S51` → `TauTrack.BirchSwinnertonDyer` |
| `S51/InputWitnesses.lean` | `CyclesOnTori/InputWitnesses.lean` | `TauTrack.S51` → `TauTrack.CyclesOnTori` |
| `S51/ManinInput.lean` | `BirchSwinnertonDyer/ManinLattice11.lean` | `TauTrack.S51` → `TauTrack.BirchSwinnertonDyer` |
| `S51/ParityAtTwo.lean` | `Descent/ParityAtTwo.lean` | `TauTrack.S51` → `TauTrack.Descent`; `TauTrack.S51.Cubic148` → `TauTrack.Descent.Cubic148` |
| `S51/ProductEndomorphisms.lean` | `HodgeOnPowers/ProductEndomorphisms.lean` | `TauTrack.S51` → `TauTrack.HodgeOnPowers` |
| `S51/ProductIntersection.lean` | `HodgeOnPowers/ProductIntersection.lean` | `TauTrack.S51` → `TauTrack.HodgeOnPowers` |
| `S51/ProductPicard.lean` | `HodgeOnPowers/ProductPicard.lean` | `TauTrack.S51` → `TauTrack.HodgeOnPowers` |
| `S51/Rank37.lean` | `Descent/Rank37.lean` | `TauTrack.S51` → `TauTrack.Descent` |
| `S51/Rank389.lean` | `Descent/RankLower389.lean` | `TauTrack.S51` → `TauTrack.Descent` |
| `S51/Rank389Exact.lean` | `Descent/Rank389.lean` | `TauTrack.S51` → `TauTrack.Descent` |
| `S51/Rank5077.lean` | `Descent/RankLower5077.lean` | `TauTrack.S51` → `TauTrack.Descent` |
| `S51/Rank5077Exact.lean` | `Descent/Rank5077.lean` | `TauTrack.S51` → `TauTrack.Descent` |
| `S51/RankLower.lean` | `Descent/RankLower.lean` | `TauTrack.S51` → `TauTrack.Descent` |
| `S51/SeedCoordinates.lean` | `WeilSeed/Coordinates.lean` | `TauTrack.S51` → `TauTrack.WeilSeed` |
| `S51/SeedMember.lean` | `WeilSeed/Member.lean` | `TauTrack.S51` → `TauTrack.WeilSeed` |
| `S51/SeedTransport.lean` | `WeilSeed/Transport.lean` | `TauTrack.S51` → `TauTrack.WeilSeed` |
| `S51/ShaTwo.lean` | `Descent/ShaTwo.lean` | `TauTrack.S51` → `TauTrack.Descent`; `TauTrack.S51.ShaTwo` → `TauTrack.Descent.ShaTwo` |

### S52

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S52/Analytic389.lean` | `BirchSwinnertonDyer/AnalyticRank389.lean` | `TauTrack.S52` → `TauTrack.BirchSwinnertonDyer`; `TauTrack.S52.Modularity389` → `TauTrack.BirchSwinnertonDyer.Modularity389` |
| `S52/BSD11Three.lean` | `BirchSwinnertonDyer/Curve11ThreeInputs.lean` | `TauTrack.S52` → `TauTrack.BirchSwinnertonDyer` |
| `S52/Bianchi.lean` | `ExteriorBridge/Bianchi.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/CodimTwoFour.lean` | `HodgeOnPowers/CodimTwoFour.lean` | `TauTrack.S52.CodimTwoFour` → `TauTrack.HodgeOnPowers.CodimTwoFour` |
| `S52/CodimTwoFourData.lean` | `HodgeOnPowers/CodimTwoFourData.lean` | `TauTrack.S52.CodimTwoFour` → `TauTrack.HodgeOnPowers.CodimTwoFour` |
| `S52/CubeFermat.lean` | `ParityDescent/FermatCubes.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/Cubes.lean` | `ParityDescent/Cubes.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/Cubic108.lean` | `ParityDescent/Cubic108.lean` | `TauTrack.S52.Cubic108` → `TauTrack.ParityDescent.Cubic108` |
| `S52/Cubic44.lean` | `ParityDescent/Cubic44.lean` | `TauTrack.S52.Cubic44` → `TauTrack.ParityDescent.Cubic44` |
| `S52/CubicCoords.lean` | `ParityDescent/CubicCoords.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/Cusp37.lean` | `LevelThirtySeven/Cusp.lean` | `TauTrack.S52` → `TauTrack.LevelThirtySeven`; `TauTrack.S52.Gram37` → `TauTrack.LevelThirtySeven.Gram37` |
| `S52/DiagonalTwelve.lean` | `SiegelDiagonal/WeightTwelve.lean` | `TauTrack.S52` → `TauTrack.SiegelDiagonal` |
| `S52/DiagonalVanishing.lean` | `SiegelDiagonal/Vanishing.lean` | `TauTrack.S52` → `TauTrack.SiegelDiagonal` |
| `S52/EtaPairEigen.lean` | `EtaQuotients/PairEigenform.lean` | `TauTrack.S52` → `TauTrack.EtaQuotients` |
| `S52/EtaPairForm.lean` | `EtaQuotients/PairForm.lean` | `TauTrack.S52` → `TauTrack.EtaQuotients` |
| `S52/EtaTwelve.lean` | `EtaQuotients/EulerTheta12.lean` | `TauTrack.S52` → `TauTrack.EtaQuotients` |
| `S52/EulerPieces.lean` | `BirchSwinnertonDyer/EulerSystemPieces.lean` | `TauTrack.S52` → `TauTrack.BirchSwinnertonDyer` |
| `S52/FockDerivation.lean` | `ExteriorBridge/FockDerivation.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/Hecke37.lean` | `LevelThirtySeven/HeckeTwo.lean` | `TauTrack.S52` → `TauTrack.LevelThirtySeven` |
| `S52/HodgeExteriorPower.lean` | `ExteriorBridge/HodgeExteriorPower.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/HodgeSmall.lean` | `ExteriorBridge/SmallPowers.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/HodgeType.lean` | `ExteriorBridge/TypePP.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/Isogeny11.lean` | `ParityDescent/Isogeny11.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/LefschetzExteriorPower.lean` | `WeilSeed/LefschetzExteriorPower.lean` | `TauTrack.S52` → `TauTrack.WeilSeed` |
| `S52/LefschetzSeed.lean` | `WeilSeed/Lefschetz.lean` | `TauTrack.S52.LefschetzSeed` → `TauTrack.WeilSeed.LefschetzSeed` |
| `S52/LefschetzSeedData.lean` | `WeilSeed/LefschetzData.lean` | `TauTrack.S52.LefschetzSeed` → `TauTrack.WeilSeed.LefschetzSeed` |
| `S52/Level37.lean` | `ManinSymbols/Level37.lean` | `TauTrack.S52` → `TauTrack.ManinSymbols` |
| `S52/Level389.lean` | `ManinSymbols/Level389.lean` | `TauTrack.S52` → `TauTrack.ManinSymbols` |
| `S52/ManinHecke.lean` | `ManinSymbols/HeckeRelation.lean` | `TauTrack.S52` → `TauTrack.ManinSymbols` |
| `S52/ManinSystem.lean` | `ManinSymbols/LinearSystem.lean` | `TauTrack.S52` → `TauTrack.ManinSymbols` |
| `S52/ManinT2.lean` | `ManinSymbols/HeckeTwo.lean` | `TauTrack.S52` → `TauTrack.ManinSymbols` |
| `S52/MaskBridge.lean` | `ExteriorBridge/MaskBridge.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/MaskWedge.lean` | `ExteriorBridge/MaskWedge.lean` | `TauTrack.S52` → `TauTrack.ExteriorBridge` |
| `S52/Parity37.lean` | `ParityDescent/Parity37.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/ParityAtPrime.lean` | `ParityDescent/ParityAtPrime.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/ParityCube.lean` | `ParityDescent/ParityCube.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/ParityObstruction.lean` | `ParityDescent/ParityObstruction11.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/Rank11.lean` | `ParityDescent/Rank11.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/Rank27.lean` | `ParityDescent/Rank27.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/SeedFamily.lean` | `WeilSeed/Family.lean` | `TauTrack.S52` → `TauTrack.WeilSeed` |
| `S52/Selmer11.lean` | `ParityDescent/Selmer11.lean` | `TauTrack.S52` → `TauTrack.ParityDescent` |
| `S52/Shells37.lean` | `LevelThirtySeven/Shells.lean` | `TauTrack.S52` → `TauTrack.LevelThirtySeven`; `TauTrack.S52.Gram37` → `TauTrack.LevelThirtySeven.Gram37` |
| `S52/SiegelDistribution.lean` | `EtaQuotients/SiegelDistribution.lean` | `TauTrack.S52` → `TauTrack.EtaQuotients` |
| `S52/TauEtaCongruence.lean` | `EtaQuotients/TauCongruence.lean` | `TauTrack.S52` → `TauTrack.EtaQuotients` |
| `S52/Theta37.lean` | `LevelThirtySeven/Theta.lean` | `TauTrack.S52` → `TauTrack.LevelThirtySeven`; `TauTrack.S52.Gram37` → `TauTrack.LevelThirtySeven.Gram37` |
| `S52/ThetaRelation37.lean` | `LevelThirtySeven/ThetaRelation.lean` | `TauTrack.S52` → `TauTrack.LevelThirtySeven` |

### S54

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S54/CubicCount.lean` | `CMCurves/CubicCount.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/QuarticCount.lean` | `CMCurves/QuarticCount.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Eta16Series.lean` | `CMCurves/Eta16Series.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Eta27Form.lean` | `CMCurves/Eta27Form.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Eta32Form.lean` | `CMCurves/Eta32Form.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Eta32Series.lean` | `CMCurves/Eta32Series.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Gauss27.lean` | `CMCurves/Gauss27.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Gauss32.lean` | `CMCurves/Gauss32.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Hodge16.lean` | `CMCurves/KunnethTrace16.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Hodge27.lean` | `CMCurves/KunnethTrace27.lean` | `TauTrack.S54` → `TauTrack.CMCurves`; `TauTrack.S54.Lattice` → `TauTrack.CMCurves.Lattice` |
| `S54/Hodge27Form.lean` | `CMCurves/KunnethTrace27Form.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/Level27Series.lean` | `CMCurves/Level27Series.lean` | `TauTrack.S54.Lattice` → `TauTrack.CMCurves.Lattice` |
| `S54/Modularity27.lean` | `CMCurves/Modularity27.lean` | `TauTrack.S54` → `TauTrack.CMCurves`; `TauTrack.S54.Lattice` → `TauTrack.CMCurves.Lattice` |
| `S54/Modularity32.lean` | `CMCurves/Modularity32.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/GaussCount.lean` | `LatticeCounts/TwoSquares.lean` | `TauTrack.S54.Lattice` → `TauTrack.LatticeCounts.Lattice` |
| `S54/GaussSeries.lean` | `CMCurves/GaussIdentity.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |
| `S54/HexCount.lean` | `LatticeCounts/HexagonalCount.lean` | `TauTrack.S54.Lattice` → `TauTrack.LatticeCounts.Lattice` |
| `S54/HexCountKronecker.lean` | `LatticeCounts/HexagonalKronecker.lean` | `TauTrack.S54.Lattice` → `TauTrack.LatticeCounts.Lattice` |
| `S54/LambertGauss.lean` | `LatticeCounts/LambertChi4.lean` | `TauTrack.S54.Lattice` → `TauTrack.LatticeCounts.Lattice` |
| `S54/LambertHex.lean` | `LatticeCounts/LambertChi3.lean` | `TauTrack.S54.Lattice` → `TauTrack.LatticeCounts.Lattice` |
| `S54/LatticeSeries.lean` | `CMCurves/LatticeSeries.lean` | `TauTrack.S54.Lattice` → `TauTrack.CMCurves.Lattice` |
| `S54/TripleFinite.lean` | `CMCurves/JacobiTripleFinite.lean` | `TauTrack.S54.Triple` → `TauTrack.CMCurves.Triple` |
| `S54/TripleSpecial.lean` | `CMCurves/JacobiTripleSpecial.lean` | `TauTrack.S54.Triple` → `TauTrack.CMCurves.Triple` |
| `S54/KroneckerCM.lean` | `KroneckerLimit/AtI.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/KroneckerCot.lean` | `KroneckerLimit/CotangentRow.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/KroneckerEta.lean` | `KroneckerLimit/EtaRows.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/KroneckerLimit.lean` | `KroneckerLimit/Formula.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/KroneckerRho.lean` | `KroneckerLimit/AtRho.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/KroneckerRowBound.lean` | `KroneckerLimit/RowBound.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/KroneckerRows.lean` | `KroneckerLimit/RowSum.lean` | `TauTrack.S54` → `TauTrack.KroneckerLimit` |
| `S54/Rademacher.lean` | `EtaQuotients/RademacherPhi.lean` | `TauTrack.S54` → `TauTrack.EtaQuotients` |
| `S54/TauModTwo.lean` | `CMCurves/TauModTwo.lean` | `TauTrack.S54` → `TauTrack.CMCurves` |

### S55

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S55/BoundaryRecursion.lean` | `HeckeBoundary/Recursion.lean` | `TauTrack.S55` → `TauTrack.HeckeBoundary` |
| `S55/EisensteinDlog.lean` | `HeckeBoundary/EisensteinDlog.lean` | `TauTrack.S55` → `TauTrack.HeckeBoundary` |
| `S55/TorsionCongruence.lean` | `HeckeBoundary/TorsionCongruence.lean` | `TauTrack.S55` → `TauTrack.HeckeBoundary` |
| `S55/EisensteinSupersingular.lean` | `EisensteinLine/Supersingular.lean` | `TauTrack.S55` → `TauTrack.EisensteinLine` |
| `S55/EisensteinTable.lean` | `EisensteinLine/Table.lean` | `TauTrack.S55` → `TauTrack.EisensteinLine` |
| `S55/LambdaLine.lean` | `EisensteinLine/LambdaLine.lean` | `TauTrack.S55` → `TauTrack.EisensteinLine` |
| `S55/ValenceLine.lean` | `EisensteinLine/Valence.lean` | `TauTrack.S55` → `TauTrack.EisensteinLine` |

### S56

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S56/CubicSystem.lean` | `LatticeLadder/CubicSystem.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/CubicSystemNorm.lean` | `LatticeLadder/CubicSystemNorm.lean` | `TauTrack.S56.Cubic` → `TauTrack.LatticeLadder.Cubic` |
| `S56/EightSquares.lean` | `LatticeLadder/EightSquares.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/EulerSigma.lean` | `LatticeLadder/EulerSigma.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/LambertSquare.lean` | `LatticeLadder/LambertChi3Square.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RamanujanSigma.lean` | `LatticeLadder/RamanujanSigma.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/SigmaThree.lean` | `LatticeLadder/SigmaThree.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/Ladder27.lean` | `LatticeLadder/AtRho.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/Ladder32.lean` | `LatticeLadder/AtI.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/Ladder32Eta.lean` | `LatticeLadder/AtIEtaForm.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/Ladder32Four.lean` | `LatticeLadder/AtIRungFour.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/Ladder32High.lean` | `LatticeLadder/AtIRungsThreeFour.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungThree.lean` | `LatticeLadder/AtRhoRungThree.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungFour.lean` | `LatticeLadder/AtRhoRungFour.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungFiveSix.lean` | `LatticeLadder/AtRhoRungFive.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/CMZeros.lean` | `EisensteinLine/CMZeros.lean` | `TauTrack.S56` → `TauTrack.EisensteinLine` |
| `S56/HalfPlaneLifts.lean` | `LatticeLadder/HalfPlaneLifts.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/KunnethTrace.lean` | `LatticeLadder/PlanePowers.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungForms.lean` | `LatticeLadder/RungForms.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungMultiplicative.lean` | `LatticeLadder/AtIMultiplicative.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/BSD27.lean` | `BirchSwinnertonDyerCM/Curve27.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/BSD27Local.lean` | `BirchSwinnertonDyerCM/Curve27Local.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/RungEuler.lean` | `LatticeLadder/AtIEulerFactors.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungEulerProduct.lean` | `LatticeLadder/AtIEulerProduct.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/BSD27Two.lean` | `BirchSwinnertonDyerCM/Curve27TwoInputs.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/CentralValue27Defs.lean` | `BirchSwinnertonDyerCM/CentralValue27Defs.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/CentralValue27.lean` | `BirchSwinnertonDyerCM/CentralValue27.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/EulerCoeffLocal.lean` | `BirchSwinnertonDyerCM/EulerCoeffLocal.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S56/EulerCoeffCurve.lean` | `BirchSwinnertonDyerCM/EulerCoeffCurve.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S56/EulerCoeff.lean` | `BirchSwinnertonDyerCM/EulerCoeff.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/Hecke27.lean` | `BirchSwinnertonDyerCM/Hecke27.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/Period27.lean` | `BirchSwinnertonDyerCM/Period27.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/Period27Lattice.lean` | `BirchSwinnertonDyerCM/Period27Lattice.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/LadderMul.lean` | `LatticeLadder/Multiplicative.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder`; `TauTrack.S56.LadderRing` → `TauTrack.LatticeLadder.LadderRing` |
| `S56/LadderGauss.lean` | `LatticeLadder/AtIMultiplicativeInstance.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/RungMultiplicativeRho.lean` | `LatticeLadder/AtRhoMultiplicative.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/CentralValue27Mellin.lean` | `BirchSwinnertonDyerCM/CentralValue27Mellin.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/CentralValue27FermatSeries.lean` | `BirchSwinnertonDyerCM/CentralValue27FermatSeries.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/CentralValue27Fermat.lean` | `BirchSwinnertonDyerCM/CentralValue27Fermat.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/CentralValue27Final.lean` | `BirchSwinnertonDyerCM/Curve27OneInput.lean` | `TauTrack.S56` → `TauTrack.BirchSwinnertonDyerCM` |
| `S56/Descent27Valuation.lean` | `ParityDescent/Descent27Valuation.lean` | `TauTrack.S56.Descent27` → `TauTrack.ParityDescent.Descent27` |
| `S56/Descent27Local.lean` | `ParityDescent/Descent27Local.lean` | `TauTrack.S56.Descent27` → `TauTrack.ParityDescent.Descent27` |
| `S56/Sha27Two.lean` | `ParityDescent/Sha27Two.lean` | `TauTrack.S56.Descent27` → `TauTrack.ParityDescent.Descent27` |
| `S56/ShaTransfer.lean` | `BirchSwinnertonDyerCM/ShaTransfer.lean` | `TauTrack.S56.ShaTransfer` → `TauTrack.BirchSwinnertonDyerCM.ShaTransfer` |
| `S56/RungBell.lean` | `LatticeLadder/RungBell.lean` | `TauTrack.S56` → `TauTrack.LatticeLadder` |
| `S56/Sha27ThreeAdic.lean` | `ShaThreeDescent/Sha27ThreeAdic.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeDualKernel.lean` | `ShaThreeDescent/Sha27ThreeDualKernel.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeInertiaGalois.lean` | `ShaThreeDescent/Sha27ThreeInertiaGalois.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeInertiaLocal.lean` | `ShaThreeDescent/Sha27ThreeInertiaLocal.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeKernel.lean` | `ShaThreeDescent/Sha27ThreeKernel.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeKummerGroup.lean` | `ShaThreeDescent/Sha27ThreeKummerGroup.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeLocal.lean` | `ShaThreeDescent/Sha27ThreeLocal.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeLocalDual.lean` | `ShaThreeDescent/Sha27ThreeLocalDual.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeLocalPlace.lean` | `ShaThreeDescent/Sha27ThreeLocalPlace.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeMu.lean` | `ShaThreeDescent/Sha27ThreeMu.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeMuEquiv.lean` | `ShaThreeDescent/Sha27ThreeMuEquiv.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeMuLocal.lean` | `ShaThreeDescent/Sha27ThreeMuLocal.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeRelaxed.lean` | `ShaThreeDescent/Sha27ThreeRelaxed.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeRelaxedClass.lean` | `ShaThreeDescent/Sha27ThreeRelaxedClass.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeRelaxedReal.lean` | `ShaThreeDescent/Sha27ThreeRelaxedReal.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeSelmerBound.lean` | `ShaThreeDescent/Sha27ThreeSelmerBound.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeSelmerDual.lean` | `ShaThreeDescent/Sha27ThreeSelmerDual.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeSelmerKummer.lean` | `ShaThreeDescent/Sha27ThreeSelmerKummer.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeSha.lean` | `ShaThreeDescent/Sha27ThreeSha.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeShaPhi.lean` | `ShaThreeDescent/Sha27ThreeShaPhi.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeStrict.lean` | `ShaThreeDescent/Sha27ThreeStrict.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeStrictChar.lean` | `ShaThreeDescent/Sha27ThreeStrictChar.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeStrictZero.lean` | `ShaThreeDescent/Sha27ThreeStrictZero.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeTamagawa.lean` | `ShaThreeDescent/Sha27ThreeTamagawa.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeTamagawaPlace.lean` | `ShaThreeDescent/Sha27ThreeTamagawaPlace.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |
| `S56/Sha27ThreeVelu.lean` | `ShaThreeDescent/Sha27ThreeVelu.lean` | `TauTrack.S56.Sha27Three` → `TauTrack.ShaThreeDescent.Sha27Three` |

### S62

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S62/GaloisTate.lean` | `GaussianSurface/GaloisTate.lean` | `TauTrack.S62` → `TauTrack.GaussianSurface` |
| `S62/GarrettPullback.lean` | `SiegelEisenstein/GarrettPullback.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/H2Package.lean` | `GaussianSurface/H2Package.lean` | `TauTrack.S62` → `TauTrack.GaussianSurface` |
| `S62/HeatPositivity.lean` | `SiegelEisenstein/HeatPositivity.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/HeckeBridge.lean` | `GaussianSurface/HeckeBridge.lean` | `TauTrack.S62` → `TauTrack.GaussianSurface` |
| `S62/HeckeKernelTwelve.lean` | `SiegelEisenstein/HeckeKernelTwelve.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/HeckeSpectral.lean` | `SiegelEisenstein/HeckeSpectral.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/IdealSum.lean` | `GaussianSurface/IdealSum.lean` | `TauTrack.S62` → `TauTrack.GaussianSurface` |
| `S62/LagrangianCusp.lean` | `SiegelEisenstein/LagrangianCusp.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianEpstein.lean` | `SiegelEisenstein/LagrangianEpstein.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianGenusOne.lean` | `SiegelEisenstein/LagrangianGenusOne.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianHecke.lean` | `SiegelEisenstein/LagrangianHecke.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianHeckeSum.lean` | `SiegelEisenstein/LagrangianHeckeSum.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianNonSplit.lean` | `SiegelEisenstein/LagrangianNonSplit.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianNonSplitSum.lean` | `SiegelEisenstein/LagrangianNonSplitSum.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianPetersson.lean` | `SiegelEisenstein/LagrangianPetersson.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianPoints.lean` | `SiegelEisenstein/LagrangianPoints.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianSeed.lean` | `SiegelEisenstein/LagrangianSeed.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianSpectral.lean` | `SiegelEisenstein/LagrangianSpectral.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianSplit.lean` | `SiegelEisenstein/LagrangianSplit.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianStrip.lean` | `SiegelEisenstein/LagrangianStrip.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianSymSq.lean` | `SiegelEisenstein/LagrangianSymSq.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/LagrangianUnfold.lean` | `SiegelEisenstein/LagrangianUnfold.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/PeterssonHecke.lean` | `SiegelEisenstein/PeterssonHecke.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/SiegelEisenstein.lean` | `SiegelEisenstein/SiegelEisenstein.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/SpectralPositivity.lean` | `SiegelEisenstein/SpectralPositivity.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/StripParseval.lean` | `SiegelEisenstein/StripParseval.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S62/TatePole.lean` | `GaussianSurface/TatePole.lean` | `TauTrack.S62` → `TauTrack.GaussianSurface` |
| `S62/WeilFrobenius.lean` | `GaussianSurface/WeilFrobenius.lean` | `TauTrack.S62.Weil` → `TauTrack.GaussianSurface.Weil` |

### S65

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S65/GarrettSumRule.lean` | `SiegelEisenstein/GarrettSumRule.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/GenusClimb.lean` | `SingularSeries/GenusClimb.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/GenusDiscriminant.lean` | `SingularSeries/GenusDiscriminant.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/GenusHyperbolic.lean` | `SingularSeries/GenusHyperbolic.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/GenusNormalForm.lean` | `SingularSeries/GenusNormalForm.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/GenusVeronese.lean` | `SingularSeries/GenusVeronese.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/KaufholdCohen.lean` | `SingularSeries/KaufholdCohen.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/PluckerContent.lean` | `SingularSeries/PluckerContent.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/PluckerPrimePowers.lean` | `SingularSeries/PluckerPrimePowers.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/PluckerRankTwo.lean` | `SingularSeries/PluckerRankTwo.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/PluckerRootCount.lean` | `SingularSeries/PluckerRootCount.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/PluckerSingularSeries.lean` | `SingularSeries/PluckerSingularSeries.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/PluckerSublattice.lean` | `SingularSeries/PluckerSublattice.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |
| `S65/SiegelEisensteinCoeff.lean` | `SiegelEisenstein/SiegelEisensteinCoeff.lean` | (declares in `TauTrack` or a namespace of its own; unchanged) |

### S69

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S69/CosetPairs.lean` | `PsiRankinSelberg/CosetPairs.lean` | `TauTrack.S69.CosetPairs` → `TauTrack.PsiRankinSelberg.CosetPairs` |
| `S69/CycloTwelve.lean` | `PsiRankinSelberg/CycloTwelve.lean` | `TauTrack.S69.CycloTwelve` → `TauTrack.PsiRankinSelberg.CycloTwelve` |
| `S69/DualDropH.lean` | `PsiRankinSelberg/DualDropH.lean` | `TauTrack.S69.DualDropH` → `TauTrack.PsiRankinSelberg.DualDropH` |
| `S69/DualEtaIds.lean` | `PsiRankinSelberg/DualEtaIds.lean` | `TauTrack.S69.DualEtaIds` → `TauTrack.PsiRankinSelberg.DualEtaIds` |
| `S69/DualOrbits.lean` | `PsiRankinSelberg/DualOrbits.lean` | `TauTrack.S69.DualOrbits` → `TauTrack.PsiRankinSelberg.DualOrbits` |
| `S69/DualSeries.lean` | `PsiRankinSelberg/DualSeries.lean` | `TauTrack.S69.DualSeries` → `TauTrack.PsiRankinSelberg.DualSeries` |
| `S69/DualSign.lean` | `PsiRankinSelberg/DualSign.lean` | `TauTrack.S69.DualSign` → `TauTrack.PsiRankinSelberg.DualSign` |
| `S69/DualUnfold.lean` | `PsiRankinSelberg/DualUnfold.lean` | `TauTrack.S69.DualUnfold` → `TauTrack.PsiRankinSelberg.DualUnfold` |
| `S69/DualWeight.lean` | `PsiRankinSelberg/DualWeight.lean` | `TauTrack.S69.DualWeight` → `TauTrack.PsiRankinSelberg.DualWeight` |
| `S69/EisensteinDual.lean` | `PsiRankinSelberg/EisensteinDual.lean` | `TauTrack.S69.EisensteinDual` → `TauTrack.PsiRankinSelberg.EisensteinDual` |
| `S69/Eta26Form.lean` | `PsiRankinSelberg/Eta26Form.lean` | `TauTrack.S69.Eta26Form` → `TauTrack.PsiRankinSelberg.Eta26Form` |
| `S69/Eta26Hecke.lean` | `PsiRankinSelberg/Eta26Hecke.lean` | `TauTrack.S69.Eta26Hecke` → `TauTrack.PsiRankinSelberg.Eta26Hecke` |
| `S69/Eta26Series.lean` | `PsiRankinSelberg/Eta26Series.lean` | `TauTrack.S69` → `TauTrack.PsiRankinSelberg` |
| `S69/EtaCharMul.lean` | `PsiRankinSelberg/EtaCharMul.lean` | `TauTrack.S69.EtaCharMul` → `TauTrack.PsiRankinSelberg.EtaCharMul` |
| `S69/EtaDirichlet.lean` | `PsiRankinSelberg/EtaDirichlet.lean` | `TauTrack.S69.EtaDirichlet` → `TauTrack.PsiRankinSelberg.EtaDirichlet` |
| `S69/EtaFricke.lean` | `PsiRankinSelberg/EtaFricke.lean` | `TauTrack.S69.EtaFricke` → `TauTrack.PsiRankinSelberg.EtaFricke` |
| `S69/EtaLattice.lean` | `PsiRankinSelberg/EtaLattice.lean` | `TauTrack.S69` → `TauTrack.PsiRankinSelberg` |
| `S69/F1Form.lean` | `PsiRankinSelberg/F1Form.lean` | `TauTrack.S69.F1Form` → `TauTrack.PsiRankinSelberg.F1Form` |
| `S69/F1Lattice.lean` | `PsiRankinSelberg/F1Lattice.lean` | `TauTrack.S69.F1Lattice` → `TauTrack.PsiRankinSelberg.F1Lattice` |
| `S69/F1Shifts.lean` | `PsiRankinSelberg/F1Shifts.lean` | `TauTrack.S69.F1Shifts` → `TauTrack.PsiRankinSelberg.F1Shifts` |
| `S69/HeckeLadder.lean` | `PsiRankinSelberg/HeckeLadder.lean` | `TauTrack.S69` → `TauTrack.PsiRankinSelberg`; `TauTrack.S69.HeckeLadder` → `TauTrack.PsiRankinSelberg.HeckeLadder` |
| `S69/HeckeSplit.lean` | `PsiRankinSelberg/HeckeSplit.lean` | `TauTrack.S69.HeckeSplit` → `TauTrack.PsiRankinSelberg.HeckeSplit` |
| `S69/LocalRankin.lean` | `PsiRankinSelberg/LocalRankin.lean` | `TauTrack.S69` → `TauTrack.PsiRankinSelberg` |
| `S69/NormalizerSubst.lean` | `PsiRankinSelberg/NormalizerSubst.lean` | `TauTrack.S69.NormalizerSubst` → `TauTrack.PsiRankinSelberg.NormalizerSubst` |
| `S69/PairingWeight.lean` | `PsiRankinSelberg/PairingWeight.lean` | `TauTrack.S69.PairingWeight` → `TauTrack.PsiRankinSelberg.PairingWeight` |
| `S69/PrimitiveSplit.lean` | `PsiRankinSelberg/PrimitiveSplit.lean` | `TauTrack.S69.PrimitiveSplit` → `TauTrack.PsiRankinSelberg.PrimitiveSplit` |
| `S69/PsiIdeal.lean` | `PsiRankinSelberg/PsiIdeal.lean` | `TauTrack.S69.PsiIdeal` → `TauTrack.PsiRankinSelberg.PsiIdeal` |
| `S69/PsiLSeries.lean` | `PsiRankinSelberg/PsiLSeries.lean` | `TauTrack.S69.PsiLSeries` → `TauTrack.PsiRankinSelberg.PsiLSeries` |
| `S69/PsiPrimes.lean` | `PsiRankinSelberg/PsiPrimes.lean` | `TauTrack.S69.PsiPrimes` → `TauTrack.PsiRankinSelberg.PsiPrimes` |
| `S69/RankinEuler.lean` | `PsiRankinSelberg/RankinEuler.lean` | `TauTrack.S69.RankinEuler` → `TauTrack.PsiRankinSelberg.RankinEuler` |
| `S69/RankinHecke.lean` | `PsiRankinSelberg/RankinHecke.lean` | `TauTrack.S69.RankinHecke` → `TauTrack.PsiRankinSelberg.RankinHecke` |
| `S69/RankinL.lean` | `PsiRankinSelberg/RankinL.lean` | `TauTrack.S69.RankinL` → `TauTrack.PsiRankinSelberg.RankinL` |
| `S69/RankinTate.lean` | `PsiRankinSelberg/RankinTate.lean` | `TauTrack.S69.RankinTate` → `TauTrack.PsiRankinSelberg.RankinTate` |
| `S69/ShimuraContinuation.lean` | `PsiRankinSelberg/ShimuraContinuation.lean` | `TauTrack.S69.ShimuraContinuation` → `TauTrack.PsiRankinSelberg.ShimuraContinuation` |
| `S69/ShimuraInputs.lean` | `PsiRankinSelberg/ShimuraInputs.lean` | `TauTrack.S69.ShimuraInputs` → `TauTrack.PsiRankinSelberg.ShimuraInputs` |
| `S69/ShimuraKernel.lean` | `PsiRankinSelberg/ShimuraKernel.lean` | `TauTrack.S69.ShimuraKernel` → `TauTrack.PsiRankinSelberg.ShimuraKernel` |
| `S69/ShimuraLink.lean` | `PsiRankinSelberg/ShimuraLink.lean` | `TauTrack.S69.ShimuraLink` → `TauTrack.PsiRankinSelberg.ShimuraLink` |
| `S69/ShimuraUnfold.lean` | `PsiRankinSelberg/ShimuraUnfold.lean` | `TauTrack.S69.ShimuraUnfold` → `TauTrack.PsiRankinSelberg.ShimuraUnfold` |
| `S69/StripPair.lean` | `PsiRankinSelberg/StripPair.lean` | `TauTrack.S69.StripPair` → `TauTrack.PsiRankinSelberg.StripPair` |
| `S69/ThetaCoeffs.lean` | `PsiRankinSelberg/ThetaCoeffs.lean` | `TauTrack.S69.ThetaCoeffs` → `TauTrack.PsiRankinSelberg.ThetaCoeffs` |
| `S69/TwistFE.lean` | `PsiRankinSelberg/TwistFE.lean` | `TauTrack.S69.TwistFE` → `TauTrack.PsiRankinSelberg.TwistFE` |
| `S69/TwistTheta.lean` | `PsiRankinSelberg/TwistTheta.lean` | `TauTrack.S69.TwistTheta` → `TauTrack.PsiRankinSelberg.TwistTheta` |
| `S69/UnfoldGamma0.lean` | `PsiRankinSelberg/UnfoldGamma0.lean` | `TauTrack.S69.UnfoldGamma0` → `TauTrack.PsiRankinSelberg.UnfoldGamma0` |

### S71

| old path | new path | old namespace → new namespace |
|---|---|---|
| `S71/SquareSplit.lean` | `HeckeCharacters/SquareSplit.lean` | `TauTrack.S71.SquareSplit` → `TauTrack.HeckeCharacters.SquareSplit` |

## Renames after the move

Generated from `docs/renames.tsv` (applied by `scripts/apply_renames.py`). The paths in the tables above are already the new ones. A family row renames every declaration whose name has the old word as a segment (`kunnethTr_even` → `planePowerCoeff_even`). Renaming `Manin/Bilinear.lean` also moved its namespace, shared with `Manin/Bilinear2.lean`: `TauTrack.Manin.Bilinear` → `TauTrack.Manin.PeterssonSymbols`.

| kind | old | new | why |
|---|---|---|---|
| file | `Manin/Bilinear2.lean` | `Manin/RiemannBilinear.lean` | the file proves the first of Riemann's bilinear relations for Manin symbols |
| file | `Manin/Bilinear.lean` | `Manin/PeterssonSymbols.lean` | the Petersson product in terms of Manin symbols |
| file | `LatticeLadder/AtRhoRungsFiveSix.lean` | `LatticeLadder/AtRhoRungFive.lean` | nothing on rung 6 is in the file |
| file | `LatticeLadder/KunnethTrace.lean` | `LatticeLadder/PlanePowers.lean` | the coefficients of `(1 + At + Nt²)ⁿ`; no cohomology is defined |
| file | `RankinSelberg/SturmZagier.lean` | `RankinSelberg/SymSquarePeriods.lean` | the Sturm–Zagier rationality theorem is not proved there |
| file | `CyclesOnTori/ShiodaInose.lean` | `CyclesOnTori/NeronSeveriProduct.lean` | it computes `NS` and `T` of `E_i × E_{Ni}`; the Shioda–Inose link is quoted, not proved |
| file | `EtaQuotients/PrimeLevelFunction.lean` | `EtaQuotients/RootFunction.lean` | the theorems hold at every level `N > 1`, not only at primes |
| file | `CMCurves/Hodge27Form.lean` | `CMCurves/KunnethTrace27Form.lean` | identities for the integer `2p + a_p²`; no Hodge structure in the file |
| file | `CMCurves/Hodge27.lean` | `CMCurves/KunnethTrace27.lean` | as above |
| file | `CMCurves/Hodge16.lean` | `CMCurves/KunnethTrace16.lean` | as above |
| declaration | `intersection_eq_zero` | `riemannBilinear_first` | an equality of two sums, not a vanishing |
| declaration | `addOrderOf_dvd` | `addOrderOf_cuspIntegral_zero_infty_dvd` | the order of the class of `∫₀^{i∞} f` divides `1 + p − n` |
| declaration | `four_dvd_card_curve32` | `four_dvd_sub_frobeniusTrace_curve32` | the statement is about `p + 1 − a_p`, no cardinality |
| declaration | `eight_dvd_card_curve32` | `eight_dvd_sub_frobeniusTrace_curve32` | as above |
| declaration | `three_dvd_card_curve27` | `three_dvd_sub_frobeniusTrace_curve27` | as above |
| declaration | `nine_dvd_card_curve27` | `nine_dvd_sub_frobeniusTrace_curve27` | as above |
| declaration | `BirchSwinnertonDyer.centreClause_classGroup` | `centreClause_classGroup` | the full name repeated `BirchSwinnertonDyer` twice |
| family | `kunnethPoly` | `planePowerPoly` | the polynomial `(1 + At + Nt²)ⁿ`; no Künneth formula is proved |
| family | `kunnethTr` | `planePowerCoeff` | its coefficients (every declaration whose name contains `kunnethTr`) |
| family | `trace_H2` | `kunnethTrace` | identities for `2p + a_p²` (the trace on `H²` by Künneth is `[hand]`) |
| family | `supersingular` | `jZero_pointCount` | congruences for `j` and point counts; supersingularity is not defined in Lean |
| declaration | `E_pred_prime_ρ` | `E_pred_ρ_of_mod_three` | no primality hypothesis: `5 ≤ p`, `p ≡ 2 (mod 3)` |
| declaration | `E_pred_prime_I` | `E_pred_I_of_mod_four` | no primality hypothesis: `5 ≤ p`, `p ≡ 3 (mod 4)` |
| family | `rung4` | `rungI` | the `4` marked the CM point `i` (level 32), and clashed with the index `k = 4` of a rung |
| declaration | `rungFun` | `rungIFun` | the rungs at `i` |
| declaration | `rungCoeff` | `rungICoeff` | as above |
| declaration | `rung_eulerProduct` | `rungI_eulerProduct` | as above |
| declaration | `rung_eulerProduct_of_re` | `rungI_eulerProduct_of_re` | as above |
| declaration | `eisensteinCocycle` | `yPowCoboundary` | the coboundary of `Y^w` |
| declaration | `ParabolicLattice` | `PeriodPolyLattice` | it is `W_w(ℤ)/ℤ(X^w − Y^w)`; its relation to integral cohomology is not addressed |
| family | `deltaEven` | `tenEven` | period polynomials of degree 10, not of `Δ` until the comparison is made |
| family | `deltaOdd` | `tenOddScaled` | as above; it carries the factor 43545600 |
| family | `deltaEvenClass` | `tenEvenClass` | the classes and integral forms of the same period polynomials |
| family | `deltaEvenInt` | `tenEvenInt` | the classes and integral forms of the same period polynomials |
| family | `deltaEvenLattice` | `tenEvenLattice` | the classes and integral forms of the same period polynomials |
| family | `deltaOddClass` | `tenOddClass` | the classes and integral forms of the same period polynomials |
| family | `deltaOddInt` | `tenOddInt` | the classes and integral forms of the same period polynomials |
| family | `deltaOddLattice` | `tenOddLattice` | the classes and integral forms of the same period polynomials |
| family | `deltaOddPrimLattice` | `tenOddPrimLattice` | the classes and integral forms of the same period polynomials |
| family | `deltaOddPrim` | `tenOddPrim` | the classes and integral forms of the same period polynomials |
| declaration | `three_mul_pairing_of_fixed_W` | `three_mul_pairing_of_stabRho` | the hypothesis is invariance under the stabiliser of `ρ` |
| declaration | `parabolicPairing_ten_nondegenerate` | `parabolicPairing_ten_leftSeparating` | only left separation is stated |
| declaration | `hasPoleOfOrder_nsTensor` | `hasPoleOfOrder_prod_nsChar` | a product over characters with hard-coded multiplicities |
| declaration | `hasPoleOfOrder_nsTensor_shift` | `hasPoleOfOrder_prod_nsChar_shift` | as above |
| declaration | `tensorCharPoly_inert` | `tensorCharPoly_of_odd` | it holds for every odd integer |
| declaration | `tensorCharPoly_split` | `tensorCharPoly_of_gaussSign_ne_zero` | its hypothesis is `gaussSign π ≠ 0` |
| declaration | `gap_sixty_four` | `eight_mul_eight_eq_sixty_four` | an arithmetic identity |
| declaration | `integralHodgeConjectureFor_EiEi` | `span_fourCurves_eq_hodgeClasses_hodgeI` | the ℤ-span of four Plücker vectors is the type-(1,1) lattice of `hodgeI`; no cycle class map |
| declaration | `hodgeConjectureFor_EiEi` | `span_fourCurves_rational_hodgeClasses_hodgeI` | its rational form |
| declaration | `spE_linearIndependent` | `eq_zero_of_sum_smul_spE_eq_zero` | not stated with `LinearIndependent` |
| family | `heckeCycle` | `isogenyCycle` | sums of graphs of isogenies of `E_i`; the Hecke correspondence is a reading |
| family | `bell` | `bellSeries` | Mathlib's `bell` is the Bell numbers |
| declaration | `rademacherPhi_mul_modEq` | `rademacherPhi_mul_cocycle_mod_twelve` | an existence of `k` with `… + 12k`, not an `Int.ModEq` |
| declaration | `finrank_hodgeClasses_five` | `finrank_hodgeClasses_fiveIsogeny` | the value is 3, for the 5-isogenous pair |
| declaration | `finrank_hodgeClasses_XxX` | `finrank_hodgeClasses_of_equiv_kunnethModel` | no `X × X` in the statement: a transfer along an assumed isomorphism |
| declaration | `hodgeConjectureFor_XxX` | `hodgeConjectureFor_of_equiv_kunnethModel` | as above |
| declaration | `hodgeConjectureFor_Y` | `hodgeConjectureFor_of_equiv_yModel` | as above |
| declaration | `siegelTheta_inversion_even` | `siegelTheta_act_J` | it states `Θ_L(J·Z)` with `act J Z` |
| file | `HodgeStructures/SiegelLambdaTwo.lean` | `HodgeStructures/SiegelHOneZero.lean` | it computes `H^{1,0}` of `siegelHodgeStructure Z` and a vector spanning the `(2,0)`-line at `i·1₂`; no structure on `Λ²` is built |
| file | `HeckeCharacters/GaussNonvanishing.lean` | `HeckeCharacters/GaussNonvanishingReal.lean` | the non-vanishing is proved at real `σ` only |
| declaration | `gcd_jacobian` | `gcd_sub_factorial_factorial_eq_one` | a fact about `Nat.gcd` of factorials (used for the Jacobian) |
| declaration | `gcd_jacobian_four` | `gcd_two_factorial_two_factorial_eq_two` | as above |
| declaration | `gcd_prym` | `gcd_sub_factorial_two_pow_mul_factorial_eq_two` | as above (used for the Prym variety) |
| declaration | `gcd_prym_six` | `gcd_three_factorial_eight_mul_three_factorial_eq_six` | as above |
| family | `fluxLattice` | `scaledGaussLattice` | the lattice `√c·ℤ[i]`; "flux" is a physical reading |
| declaration | `finrank_hodge_Ei_four_two` | `finrank_hodge_Ei_four_degree_two` | the last index is the degree, while in `finrank_rationalHodge_Ei_four_two` it is `p` of type `(p, p)` |
| declaration | `finrank_hodge_Ei_four_four` | `finrank_hodge_Ei_four_degree_four` | as above |
| declaration | `card_selmerGroup₂_curve37Model_le_two_of_two` | `card_selmerGroup₂_curve37Model_le_two_anyLoc` | `≤ 2` for every family of auxiliary local conditions; nothing in it is "of two" |
| declaration | `card_selmerGroup₂_curve37Model_eq_two'` | `card_selmerGroup₂_curve37Model_eq_two_anyLoc` | `= 2` for every such family (`Descent/Rank37.lean` has the unprimed name for TauCeti's places) |

## By new path

| new path | old path |
|---|---|
| `BirchSwinnertonDyer/AnalyticRank37.lean` | `S51/AnalyticHalf37.lean` |
| `BirchSwinnertonDyer/AnalyticRank389.lean` | `S52/Analytic389.lean` |
| `BirchSwinnertonDyer/Curve11.lean` | `S48/BSD11.lean` |
| `BirchSwinnertonDyer/Curve11ThreeInputs.lean` | `S52/BSD11Three.lean` |
| `BirchSwinnertonDyer/EulerSystemPieces.lean` | `S52/EulerPieces.lean` |
| `BirchSwinnertonDyer/GeneralisedStatements.lean` | `S51/GeneralisedBSD.lean` |
| `BirchSwinnertonDyer/GeodesicFive.lean` | `S48/GeodesicFive.lean` |
| `BirchSwinnertonDyer/HeegnerInfiniteOrder.lean` | `S48/HeegnerInfiniteOrder.lean` |
| `BirchSwinnertonDyer/HeegnerPoints.lean` | `S48/HeegnerPoints.lean` |
| `BirchSwinnertonDyer/ManinLattice11.lean` | `S51/ManinInput.lean` |
| `BirchSwinnertonDyer/Tamagawa11.lean` | `S48/Tamagawa11.lean` |
| `BirchSwinnertonDyer/Torsion11.lean` | `S48/Torsion11.lean` |
| `BirchSwinnertonDyerCM/CentralValue27.lean` | `S56/CentralValue27.lean` |
| `BirchSwinnertonDyerCM/CentralValue27Defs.lean` | `S56/CentralValue27Defs.lean` |
| `BirchSwinnertonDyerCM/CentralValue27Fermat.lean` | `S56/CentralValue27Fermat.lean` |
| `BirchSwinnertonDyerCM/CentralValue27FermatSeries.lean` | `S56/CentralValue27FermatSeries.lean` |
| `BirchSwinnertonDyerCM/CentralValue27Mellin.lean` | `S56/CentralValue27Mellin.lean` |
| `BirchSwinnertonDyerCM/Curve27.lean` | `S56/BSD27.lean` |
| `BirchSwinnertonDyerCM/Curve27Local.lean` | `S56/BSD27Local.lean` |
| `BirchSwinnertonDyerCM/Curve27OneInput.lean` | `S56/CentralValue27Final.lean` |
| `BirchSwinnertonDyerCM/Curve27TwoInputs.lean` | `S56/BSD27Two.lean` |
| `BirchSwinnertonDyerCM/EulerCoeff.lean` | `S56/EulerCoeff.lean` |
| `BirchSwinnertonDyerCM/EulerCoeffCurve.lean` | `S56/EulerCoeffCurve.lean` |
| `BirchSwinnertonDyerCM/EulerCoeffLocal.lean` | `S56/EulerCoeffLocal.lean` |
| `BirchSwinnertonDyerCM/Hecke27.lean` | `S56/Hecke27.lean` |
| `BirchSwinnertonDyerCM/Period27.lean` | `S56/Period27.lean` |
| `BirchSwinnertonDyerCM/Period27Lattice.lean` | `S56/Period27Lattice.lean` |
| `BirchSwinnertonDyerCM/ShaTransfer.lean` | `S56/ShaTransfer.lean` |
| `CMCurves/CubicCount.lean` | `S54/CubicCount.lean` |
| `CMCurves/Eta16Series.lean` | `S54/Eta16Series.lean` |
| `CMCurves/Eta27Form.lean` | `S54/Eta27Form.lean` |
| `CMCurves/Eta32Form.lean` | `S54/Eta32Form.lean` |
| `CMCurves/Eta32Series.lean` | `S54/Eta32Series.lean` |
| `CMCurves/Gauss27.lean` | `S54/Gauss27.lean` |
| `CMCurves/Gauss32.lean` | `S54/Gauss32.lean` |
| `CMCurves/GaussIdentity.lean` | `S54/GaussSeries.lean` |
| `CMCurves/JacobiTripleFinite.lean` | `S54/TripleFinite.lean` |
| `CMCurves/JacobiTripleSpecial.lean` | `S54/TripleSpecial.lean` |
| `CMCurves/KunnethTrace16.lean` | `S54/Hodge16.lean` |
| `CMCurves/KunnethTrace27.lean` | `S54/Hodge27.lean` |
| `CMCurves/KunnethTrace27Form.lean` | `S54/Hodge27Form.lean` |
| `CMCurves/LatticeSeries.lean` | `S54/LatticeSeries.lean` |
| `CMCurves/Level27Series.lean` | `S54/Level27Series.lean` |
| `CMCurves/Modularity27.lean` | `S54/Modularity27.lean` |
| `CMCurves/Modularity32.lean` | `S54/Modularity32.lean` |
| `CMCurves/QuarticCount.lean` | `S54/QuarticCount.lean` |
| `CMCurves/TauModTwo.lean` | `S54/TauModTwo.lean` |
| `CyclesOnTori/AbelJacobiClass.lean` | `S48/AbelJacobiClass.lean` |
| `CyclesOnTori/Degenerations.lean` | `S47/Degenerations.lean` |
| `CyclesOnTori/DividedPowers.lean` | `S47/IntegralWall.lean` |
| `CyclesOnTori/Divisors.lean` | `S47/Divisors.lean` |
| `CyclesOnTori/GlueIndex.lean` | `S48/GlueIndex.lean` |
| `CyclesOnTori/InputWitnesses.lean` | `S51/InputWitnesses.lean` |
| `CyclesOnTori/Intersections.lean` | `S47/Intersections.lean` |
| `CyclesOnTori/Isogenies.lean` | `S47/Isogenies.lean` |
| `CyclesOnTori/IsogenyCycles.lean` | `S48/HeckeCycles.lean` |
| `CyclesOnTori/MinimalClass.lean` | `S46/MinimalClass.lean` |
| `CyclesOnTori/MinimalClassHomology.lean` | `S47/MinimalClassHomology.lean` |
| `CyclesOnTori/NeronSeveriProduct.lean` | `S43/ShiodaInose.lean` |
| `CyclesOnTori/Subtori.lean` | `S43/Subtori.lean` |
| `CyclesOnTori/Subvarieties.lean` | `S47/Subvarieties.lean` |
| `CyclesOnTori/WeilClassesOnSurface.lean` | `S43/WeilClasses.lean` |
| `Descent/Cubic1556.lean` | `S51/Cubic1556.lean` |
| `Descent/Cubic20308.lean` | `S51/Cubic20308.lean` |
| `Descent/ParityAtTwo.lean` | `S51/ParityAtTwo.lean` |
| `Descent/Rank37.lean` | `S51/Rank37.lean` |
| `Descent/Rank389.lean` | `S51/Rank389Exact.lean` |
| `Descent/Rank5077.lean` | `S51/Rank5077Exact.lean` |
| `Descent/RankLower.lean` | `S51/RankLower.lean` |
| `Descent/RankLower389.lean` | `S51/Rank389.lean` |
| `Descent/RankLower5077.lean` | `S51/Rank5077.lean` |
| `Descent/ShaTwo.lean` | `S51/ShaTwo.lean` |
| `EisensteinCongruences/EisensteinGalois.lean` | `S73/EisensteinGalois.lean` |
| `EisensteinCongruences/ElevenFourCongruence.lean` | `S73/ElevenFourCongruence.lean` |
| `EisensteinCongruences/ElevenFourEigen.lean` | `S73/ElevenFourEigen.lean` |
| `EisensteinCongruences/ElevenFourFricke.lean` | `S73/ElevenFourFricke.lean` |
| `EisensteinCongruences/FiveFourCongruence.lean` | `S73/FiveFourCongruence.lean` |
| `EisensteinCongruences/FiveFourFricke.lean` | `S73/FiveFourFricke.lean` |
| `EisensteinLine/CMZeros.lean` | `S56/CMZeros.lean` |
| `EisensteinLine/LambdaLine.lean` | `S55/LambdaLine.lean` |
| `EisensteinLine/Supersingular.lean` | `S55/EisensteinSupersingular.lean` |
| `EisensteinLine/Table.lean` | `S55/EisensteinTable.lean` |
| `EisensteinLine/Valence.lean` | `S55/ValenceLine.lean` |
| `EpsteinZeta/ClassZeta.lean` | `S42/ClassZeta.lean` |
| `EpsteinZeta/FunctionalEquation.lean` | `S41/EpsteinFE.lean` |
| `EpsteinZeta/GaussianIntegers.lean` | `S41/GaussianFlux.lean` |
| `EpsteinZeta/PlanarLattice.lean` | `S42/PlanarEpstein.lean` |
| `EtaQuotients/Congruence11.lean` | `S48/EtaCongruence.lean` |
| `EtaQuotients/EulerTheta12.lean` | `S52/EtaTwelve.lean` |
| `EtaQuotients/Level11Function.lean` | `S48/EtaQuotient.lean` |
| `EtaQuotients/LogDerivative.lean` | `S51/EtaLogDeriv.lean` |
| `EtaQuotients/PairEigenform.lean` | `S52/EtaPairEigen.lean` |
| `EtaQuotients/PairForm.lean` | `S52/EtaPairForm.lean` |
| `EtaQuotients/RademacherPhi.lean` | `S54/Rademacher.lean` |
| `EtaQuotients/RootFunction.lean` | `S51/EtaQuotientPrime.lean` |
| `EtaQuotients/SiegelDistribution.lean` | `S52/SiegelDistribution.lean` |
| `EtaQuotients/TauCongruence.lean` | `S52/TauEtaCongruence.lean` |
| `ExteriorBridge/Bianchi.lean` | `S52/Bianchi.lean` |
| `ExteriorBridge/FockDerivation.lean` | `S52/FockDerivation.lean` |
| `ExteriorBridge/HodgeExteriorPower.lean` | `S52/HodgeExteriorPower.lean` |
| `ExteriorBridge/MaskBridge.lean` | `S52/MaskBridge.lean` |
| `ExteriorBridge/MaskWedge.lean` | `S52/MaskWedge.lean` |
| `ExteriorBridge/SmallPowers.lean` | `S52/HodgeSmall.lean` |
| `ExteriorBridge/TypePP.lean` | `S52/HodgeType.lean` |
| `FermatVarieties/Characters.lean` | `S42/FermatChars.lean` |
| `FermatVarieties/HodgeConjectureInstances.lean` | `S43/FermatInstances.lean` |
| `FermatVarieties/KunnethCount.lean` | `S42/KunnethCount.lean` |
| `FermatVarieties/QuarticFourfold.lean` | `S42/FermatFourfoldChars.lean` |
| `FermatVarieties/QuarticSurface.lean` | `S42/FermatQuarticChars.lean` |
| `FermatVarieties/SexticSurface.lean` | `S43/FermatHodgeChars.lean` |
| `FermatVarieties/Sixfold44.lean` | `S47/FermatSixfold.lean` |
| `GaussianSurface/GaloisTate.lean` | `S62/GaloisTate.lean` |
| `GaussianSurface/H2Package.lean` | `S62/H2Package.lean` |
| `GaussianSurface/HeckeBridge.lean` | `S62/HeckeBridge.lean` |
| `GaussianSurface/IdealSum.lean` | `S62/IdealSum.lean` |
| `GaussianSurface/TatePole.lean` | `S62/TatePole.lean` |
| `GaussianSurface/WeilFrobenius.lean` | `S62/WeilFrobenius.lean` |
| `HeckeBoundary/EisensteinDlog.lean` | `S55/EisensteinDlog.lean` |
| `HeckeBoundary/Recursion.lean` | `S55/BoundaryRecursion.lean` |
| `HeckeBoundary/TorsionCongruence.lean` | `S55/TorsionCongruence.lean` |
| `HeckeCharacters/GaussNonvanishingReal.lean` | `S42/GaussNonvanishing.lean` |
| `HeckeCharacters/GaussPowerL.lean` | `S42/GaussL.lean` |
| `HeckeCharacters/GaussPsiL.lean` | `S42/GaussPsiL.lean` |
| `HeckeCharacters/GaussPsiSquared.lean` | `S42/GaussPsi.lean` |
| `HeckeCharacters/GaussTheta.lean` | `S42/GaussTheta.lean` |
| `HeckeCharacters/GaussianPsi.lean` | `S41/GaussianHecke.lean` |
| `HeckeCharacters/PrincipalIdealDomain.lean` | `S41/HeckePID.lean` |
| `HeckeCharacters/SquareSplit.lean` | `S71/SquareSplit.lean` |
| `HodgeOnPowers/CodimTwo.lean` | `S51/CodimTwo.lean` |
| `HodgeOnPowers/CodimTwoFour.lean` | `S52/CodimTwoFour.lean` |
| `HodgeOnPowers/CodimTwoFourData.lean` | `S52/CodimTwoFourData.lean` |
| `HodgeOnPowers/ProductEndomorphisms.lean` | `S51/ProductEndomorphisms.lean` |
| `HodgeOnPowers/ProductIntersection.lean` | `S51/ProductIntersection.lean` |
| `HodgeOnPowers/ProductPicard.lean` | `S51/ProductPicard.lean` |
| `HodgeStructures/CircleType.lean` | `S48/CircleType.lean` |
| `HodgeStructures/DeligneCircle.lean` | `S47/DeligneCircle.lean` |
| `HodgeStructures/HodgeClasses.lean` | `S42/HodgeClasses.lean` |
| `HodgeStructures/HodgeConjectureFor.lean` | `S43/HodgeConjectureFor.lean` |
| `HodgeStructures/IsotropicLine.lean` | `S42/IsotropicHodge.lean` |
| `HodgeStructures/SiegelHOneZero.lean` | `S42/SiegelLambdaTwo.lean` |
| `HodgeStructures/SymplecticOrthogonal.lean` | `S41/SymplecticOrthogonal.lean` |
| `HodgeStructures/WeightOneNoClasses.lean` | `S42/HodgeClassesSiegel.lean` |
| `HodgeStructures/WeightTwoPlucker.lean` | `S42/WeightTwoPlucker.lean` |
| `KroneckerLimit/AtI.lean` | `S54/KroneckerCM.lean` |
| `KroneckerLimit/AtRho.lean` | `S54/KroneckerRho.lean` |
| `KroneckerLimit/CotangentRow.lean` | `S54/KroneckerCot.lean` |
| `KroneckerLimit/EtaRows.lean` | `S54/KroneckerEta.lean` |
| `KroneckerLimit/Formula.lean` | `S54/KroneckerLimit.lean` |
| `KroneckerLimit/RowBound.lean` | `S54/KroneckerRowBound.lean` |
| `KroneckerLimit/RowSum.lean` | `S54/KroneckerRows.lean` |
| `LatticeCounts/HexagonalCount.lean` | `S54/HexCount.lean` |
| `LatticeCounts/HexagonalKronecker.lean` | `S54/HexCountKronecker.lean` |
| `LatticeCounts/LambertChi3.lean` | `S54/LambertHex.lean` |
| `LatticeCounts/LambertChi4.lean` | `S54/LambertGauss.lean` |
| `LatticeCounts/TwoSquares.lean` | `S54/GaussCount.lean` |
| `LatticeLadder/AtI.lean` | `S56/Ladder32.lean` |
| `LatticeLadder/AtIEtaForm.lean` | `S56/Ladder32Eta.lean` |
| `LatticeLadder/AtIEulerFactors.lean` | `S56/RungEuler.lean` |
| `LatticeLadder/AtIEulerProduct.lean` | `S56/RungEulerProduct.lean` |
| `LatticeLadder/AtIMultiplicative.lean` | `S56/RungMultiplicative.lean` |
| `LatticeLadder/AtIMultiplicativeInstance.lean` | `S56/LadderGauss.lean` |
| `LatticeLadder/AtIRungFour.lean` | `S56/Ladder32Four.lean` |
| `LatticeLadder/AtIRungsThreeFour.lean` | `S56/Ladder32High.lean` |
| `LatticeLadder/AtRho.lean` | `S56/Ladder27.lean` |
| `LatticeLadder/AtRhoMultiplicative.lean` | `S56/RungMultiplicativeRho.lean` |
| `LatticeLadder/AtRhoRungFive.lean` | `S56/RungFiveSix.lean` |
| `LatticeLadder/AtRhoRungFour.lean` | `S56/RungFour.lean` |
| `LatticeLadder/AtRhoRungThree.lean` | `S56/RungThree.lean` |
| `LatticeLadder/CubicSystem.lean` | `S56/CubicSystem.lean` |
| `LatticeLadder/CubicSystemNorm.lean` | `S56/CubicSystemNorm.lean` |
| `LatticeLadder/EightSquares.lean` | `S56/EightSquares.lean` |
| `LatticeLadder/EulerSigma.lean` | `S56/EulerSigma.lean` |
| `LatticeLadder/HalfPlaneLifts.lean` | `S56/HalfPlaneLifts.lean` |
| `LatticeLadder/LambertChi3Square.lean` | `S56/LambertSquare.lean` |
| `LatticeLadder/Multiplicative.lean` | `S56/LadderMul.lean` |
| `LatticeLadder/PlanePowers.lean` | `S56/KunnethTrace.lean` |
| `LatticeLadder/RamanujanSigma.lean` | `S56/RamanujanSigma.lean` |
| `LatticeLadder/RungBell.lean` | `S56/RungBell.lean` |
| `LatticeLadder/RungForms.lean` | `S56/RungForms.lean` |
| `LatticeLadder/SigmaThree.lean` | `S56/SigmaThree.lean` |
| `LatticeWalks/CoisoWalk.lean` | `S73/CoisoWalk.lean` |
| `LatticeWalks/IsotropicWalk.lean` | `S73/IsotropicWalk.lean` |
| `LatticeWalks/KlingenWalk.lean` | `S73/KlingenWalk.lean` |
| `LatticeWalks/OddOrder.lean` | `S73/OddOrder.lean` |
| `LatticeWalks/RhoTwoTorsion.lean` | `S73/RhoTwoTorsion.lean` |
| `LatticeWalks/RibetWalk.lean` | `S73/RibetWalk.lean` |
| `LatticeWalks/SiegelCharTwo.lean` | `S73/SiegelCharTwo.lean` |
| `LatticeWalks/SiegelWalk.lean` | `S73/SiegelWalk.lean` |
| `LevelThirtySeven/Cusp.lean` | `S52/Cusp37.lean` |
| `LevelThirtySeven/HeckeTwo.lean` | `S52/Hecke37.lean` |
| `LevelThirtySeven/Shells.lean` | `S52/Shells37.lean` |
| `LevelThirtySeven/Theta.lean` | `S52/Theta37.lean` |
| `LevelThirtySeven/ThetaRelation.lean` | `S52/ThetaRelation37.lean` |
| `ManinSymbols/HeckeRelation.lean` | `S52/ManinHecke.lean` |
| `ManinSymbols/HeckeTwo.lean` | `S52/ManinT2.lean` |
| `ManinSymbols/Level37.lean` | `S52/Level37.lean` |
| `ManinSymbols/Level389.lean` | `S52/Level389.lean` |
| `ManinSymbols/LinearSystem.lean` | `S52/ManinSystem.lean` |
| `MixedHodge/Extension.lean` | `S48/MixedExtension.lean` |
| `MixedHodge/PointExtension.lean` | `S48/PointExtension.lean` |
| `MixedHodge/TateParameter.lean` | `S48/TateExtension.lean` |
| `ParityDescent/Cubes.lean` | `S52/Cubes.lean` |
| `ParityDescent/Cubic108.lean` | `S52/Cubic108.lean` |
| `ParityDescent/Cubic44.lean` | `S52/Cubic44.lean` |
| `ParityDescent/CubicCoords.lean` | `S52/CubicCoords.lean` |
| `ParityDescent/Descent27Local.lean` | `S56/Descent27Local.lean` |
| `ParityDescent/Descent27Valuation.lean` | `S56/Descent27Valuation.lean` |
| `ParityDescent/FermatCubes.lean` | `S52/CubeFermat.lean` |
| `ParityDescent/Isogeny11.lean` | `S52/Isogeny11.lean` |
| `ParityDescent/Parity37.lean` | `S52/Parity37.lean` |
| `ParityDescent/ParityAtPrime.lean` | `S52/ParityAtPrime.lean` |
| `ParityDescent/ParityCube.lean` | `S52/ParityCube.lean` |
| `ParityDescent/ParityObstruction11.lean` | `S52/ParityObstruction.lean` |
| `ParityDescent/Rank11.lean` | `S52/Rank11.lean` |
| `ParityDescent/Rank27.lean` | `S52/Rank27.lean` |
| `ParityDescent/Selmer11.lean` | `S52/Selmer11.lean` |
| `ParityDescent/Sha27Two.lean` | `S56/Sha27Two.lean` |
| `PsiRankinSelberg/CosetPairs.lean` | `S69/CosetPairs.lean` |
| `PsiRankinSelberg/CycloTwelve.lean` | `S69/CycloTwelve.lean` |
| `PsiRankinSelberg/DualDropH.lean` | `S69/DualDropH.lean` |
| `PsiRankinSelberg/DualEtaIds.lean` | `S69/DualEtaIds.lean` |
| `PsiRankinSelberg/DualOrbits.lean` | `S69/DualOrbits.lean` |
| `PsiRankinSelberg/DualSeries.lean` | `S69/DualSeries.lean` |
| `PsiRankinSelberg/DualSign.lean` | `S69/DualSign.lean` |
| `PsiRankinSelberg/DualUnfold.lean` | `S69/DualUnfold.lean` |
| `PsiRankinSelberg/DualWeight.lean` | `S69/DualWeight.lean` |
| `PsiRankinSelberg/EisensteinDual.lean` | `S69/EisensteinDual.lean` |
| `PsiRankinSelberg/Eta26Form.lean` | `S69/Eta26Form.lean` |
| `PsiRankinSelberg/Eta26Hecke.lean` | `S69/Eta26Hecke.lean` |
| `PsiRankinSelberg/Eta26Series.lean` | `S69/Eta26Series.lean` |
| `PsiRankinSelberg/EtaCharMul.lean` | `S69/EtaCharMul.lean` |
| `PsiRankinSelberg/EtaDirichlet.lean` | `S69/EtaDirichlet.lean` |
| `PsiRankinSelberg/EtaFricke.lean` | `S69/EtaFricke.lean` |
| `PsiRankinSelberg/EtaLattice.lean` | `S69/EtaLattice.lean` |
| `PsiRankinSelberg/F1Form.lean` | `S69/F1Form.lean` |
| `PsiRankinSelberg/F1Lattice.lean` | `S69/F1Lattice.lean` |
| `PsiRankinSelberg/F1Shifts.lean` | `S69/F1Shifts.lean` |
| `PsiRankinSelberg/HeckeLadder.lean` | `S69/HeckeLadder.lean` |
| `PsiRankinSelberg/HeckeSplit.lean` | `S69/HeckeSplit.lean` |
| `PsiRankinSelberg/LocalRankin.lean` | `S69/LocalRankin.lean` |
| `PsiRankinSelberg/NormalizerSubst.lean` | `S69/NormalizerSubst.lean` |
| `PsiRankinSelberg/PairingWeight.lean` | `S69/PairingWeight.lean` |
| `PsiRankinSelberg/PrimitiveSplit.lean` | `S69/PrimitiveSplit.lean` |
| `PsiRankinSelberg/PsiIdeal.lean` | `S69/PsiIdeal.lean` |
| `PsiRankinSelberg/PsiLSeries.lean` | `S69/PsiLSeries.lean` |
| `PsiRankinSelberg/PsiPrimes.lean` | `S69/PsiPrimes.lean` |
| `PsiRankinSelberg/RankinEuler.lean` | `S69/RankinEuler.lean` |
| `PsiRankinSelberg/RankinHecke.lean` | `S69/RankinHecke.lean` |
| `PsiRankinSelberg/RankinL.lean` | `S69/RankinL.lean` |
| `PsiRankinSelberg/RankinTate.lean` | `S69/RankinTate.lean` |
| `PsiRankinSelberg/ShimuraContinuation.lean` | `S69/ShimuraContinuation.lean` |
| `PsiRankinSelberg/ShimuraInputs.lean` | `S69/ShimuraInputs.lean` |
| `PsiRankinSelberg/ShimuraKernel.lean` | `S69/ShimuraKernel.lean` |
| `PsiRankinSelberg/ShimuraLink.lean` | `S69/ShimuraLink.lean` |
| `PsiRankinSelberg/ShimuraUnfold.lean` | `S69/ShimuraUnfold.lean` |
| `PsiRankinSelberg/StripPair.lean` | `S69/StripPair.lean` |
| `PsiRankinSelberg/ThetaCoeffs.lean` | `S69/ThetaCoeffs.lean` |
| `PsiRankinSelberg/TwistFE.lean` | `S69/TwistFE.lean` |
| `PsiRankinSelberg/TwistTheta.lean` | `S69/TwistTheta.lean` |
| `PsiRankinSelberg/UnfoldGamma0.lean` | `S69/UnfoldGamma0.lean` |
| `Schottky/BlockSplit.lean` | `S44/Systole/Split.lean` |
| `Schottky/CuspForm.lean` | `S46/Schottky.lean` |
| `Schottky/DimensionCount.lean` | `S44/DimensionCount.lean` |
| `Schottky/FourierDictionary.lean` | `S46/Dictionary.lean` |
| `Schottky/LatticeCongruence24.lean` | `S47/LatticeCongruence.lean` |
| `Schottky/MatroidBlindness.lean` | `S46/Blindness.lean` |
| `Schottky/NoCuspForms.lean` | `S47/SchottkyCusp.lean` |
| `Schottky/ProductLocusReflection.lean` | `S46/SplitReflection.lean` |
| `Schottky/ProductPrinciple.lean` | `S44/ProductPrinciple.lean` |
| `Schottky/ReflectionLines.lean` | `S46/Reflections.lean` |
| `ShaThreeDescent/Sha27ThreeAdic.lean` | `S56/Sha27ThreeAdic.lean` |
| `ShaThreeDescent/Sha27ThreeDualKernel.lean` | `S56/Sha27ThreeDualKernel.lean` |
| `ShaThreeDescent/Sha27ThreeInertiaGalois.lean` | `S56/Sha27ThreeInertiaGalois.lean` |
| `ShaThreeDescent/Sha27ThreeInertiaLocal.lean` | `S56/Sha27ThreeInertiaLocal.lean` |
| `ShaThreeDescent/Sha27ThreeKernel.lean` | `S56/Sha27ThreeKernel.lean` |
| `ShaThreeDescent/Sha27ThreeKummerGroup.lean` | `S56/Sha27ThreeKummerGroup.lean` |
| `ShaThreeDescent/Sha27ThreeLocal.lean` | `S56/Sha27ThreeLocal.lean` |
| `ShaThreeDescent/Sha27ThreeLocalDual.lean` | `S56/Sha27ThreeLocalDual.lean` |
| `ShaThreeDescent/Sha27ThreeLocalPlace.lean` | `S56/Sha27ThreeLocalPlace.lean` |
| `ShaThreeDescent/Sha27ThreeMu.lean` | `S56/Sha27ThreeMu.lean` |
| `ShaThreeDescent/Sha27ThreeMuEquiv.lean` | `S56/Sha27ThreeMuEquiv.lean` |
| `ShaThreeDescent/Sha27ThreeMuLocal.lean` | `S56/Sha27ThreeMuLocal.lean` |
| `ShaThreeDescent/Sha27ThreeRelaxed.lean` | `S56/Sha27ThreeRelaxed.lean` |
| `ShaThreeDescent/Sha27ThreeRelaxedClass.lean` | `S56/Sha27ThreeRelaxedClass.lean` |
| `ShaThreeDescent/Sha27ThreeRelaxedReal.lean` | `S56/Sha27ThreeRelaxedReal.lean` |
| `ShaThreeDescent/Sha27ThreeSelmerBound.lean` | `S56/Sha27ThreeSelmerBound.lean` |
| `ShaThreeDescent/Sha27ThreeSelmerDual.lean` | `S56/Sha27ThreeSelmerDual.lean` |
| `ShaThreeDescent/Sha27ThreeSelmerKummer.lean` | `S56/Sha27ThreeSelmerKummer.lean` |
| `ShaThreeDescent/Sha27ThreeSha.lean` | `S56/Sha27ThreeSha.lean` |
| `ShaThreeDescent/Sha27ThreeShaPhi.lean` | `S56/Sha27ThreeShaPhi.lean` |
| `ShaThreeDescent/Sha27ThreeStrict.lean` | `S56/Sha27ThreeStrict.lean` |
| `ShaThreeDescent/Sha27ThreeStrictChar.lean` | `S56/Sha27ThreeStrictChar.lean` |
| `ShaThreeDescent/Sha27ThreeStrictZero.lean` | `S56/Sha27ThreeStrictZero.lean` |
| `ShaThreeDescent/Sha27ThreeTamagawa.lean` | `S56/Sha27ThreeTamagawa.lean` |
| `ShaThreeDescent/Sha27ThreeTamagawaPlace.lean` | `S56/Sha27ThreeTamagawaPlace.lean` |
| `ShaThreeDescent/Sha27ThreeVelu.lean` | `S56/Sha27ThreeVelu.lean` |
| `SiegelDiagonal/GaussianTheta.lean` | `S42/SiegelGauss.lean` |
| `SiegelDiagonal/OrderTwo.lean` | `S73/DiagonalOrderTwo.lean` |
| `SiegelDiagonal/Vanishing.lean` | `S52/DiagonalVanishing.lean` |
| `SiegelDiagonal/WeightTwelve.lean` | `S52/DiagonalTwelve.lean` |
| `SiegelEisenstein/GarrettPullback.lean` | `S62/GarrettPullback.lean` |
| `SiegelEisenstein/GarrettSumRule.lean` | `S65/GarrettSumRule.lean` |
| `SiegelEisenstein/HeatPositivity.lean` | `S62/HeatPositivity.lean` |
| `SiegelEisenstein/HeckeKernelTwelve.lean` | `S62/HeckeKernelTwelve.lean` |
| `SiegelEisenstein/HeckeSpectral.lean` | `S62/HeckeSpectral.lean` |
| `SiegelEisenstein/LagrangianCusp.lean` | `S62/LagrangianCusp.lean` |
| `SiegelEisenstein/LagrangianEpstein.lean` | `S62/LagrangianEpstein.lean` |
| `SiegelEisenstein/LagrangianGenusOne.lean` | `S62/LagrangianGenusOne.lean` |
| `SiegelEisenstein/LagrangianHecke.lean` | `S62/LagrangianHecke.lean` |
| `SiegelEisenstein/LagrangianHeckeSum.lean` | `S62/LagrangianHeckeSum.lean` |
| `SiegelEisenstein/LagrangianNonSplit.lean` | `S62/LagrangianNonSplit.lean` |
| `SiegelEisenstein/LagrangianNonSplitSum.lean` | `S62/LagrangianNonSplitSum.lean` |
| `SiegelEisenstein/LagrangianPetersson.lean` | `S62/LagrangianPetersson.lean` |
| `SiegelEisenstein/LagrangianPoints.lean` | `S62/LagrangianPoints.lean` |
| `SiegelEisenstein/LagrangianSeed.lean` | `S62/LagrangianSeed.lean` |
| `SiegelEisenstein/LagrangianSpectral.lean` | `S62/LagrangianSpectral.lean` |
| `SiegelEisenstein/LagrangianSplit.lean` | `S62/LagrangianSplit.lean` |
| `SiegelEisenstein/LagrangianStrip.lean` | `S62/LagrangianStrip.lean` |
| `SiegelEisenstein/LagrangianSymSq.lean` | `S62/LagrangianSymSq.lean` |
| `SiegelEisenstein/LagrangianUnfold.lean` | `S62/LagrangianUnfold.lean` |
| `SiegelEisenstein/PeterssonHecke.lean` | `S62/PeterssonHecke.lean` |
| `SiegelEisenstein/SiegelEisenstein.lean` | `S62/SiegelEisenstein.lean` |
| `SiegelEisenstein/SiegelEisensteinCoeff.lean` | `S65/SiegelEisensteinCoeff.lean` |
| `SiegelEisenstein/SpectralPositivity.lean` | `S62/SpectralPositivity.lean` |
| `SiegelEisenstein/StripParseval.lean` | `S62/StripParseval.lean` |
| `SingularSeries/GenusClimb.lean` | `S65/GenusClimb.lean` |
| `SingularSeries/GenusDiscriminant.lean` | `S65/GenusDiscriminant.lean` |
| `SingularSeries/GenusHyperbolic.lean` | `S65/GenusHyperbolic.lean` |
| `SingularSeries/GenusNormalForm.lean` | `S65/GenusNormalForm.lean` |
| `SingularSeries/GenusVeronese.lean` | `S65/GenusVeronese.lean` |
| `SingularSeries/KaufholdCohen.lean` | `S65/KaufholdCohen.lean` |
| `SingularSeries/PluckerContent.lean` | `S65/PluckerContent.lean` |
| `SingularSeries/PluckerPrimePowers.lean` | `S65/PluckerPrimePowers.lean` |
| `SingularSeries/PluckerRankTwo.lean` | `S65/PluckerRankTwo.lean` |
| `SingularSeries/PluckerRootCount.lean` | `S65/PluckerRootCount.lean` |
| `SingularSeries/PluckerSingularSeries.lean` | `S65/PluckerSingularSeries.lean` |
| `SingularSeries/PluckerSublattice.lean` | `S65/PluckerSublattice.lean` |
| `Systole/Basic.lean` | `S44/Systole/Basic.lean` |
| `Systole/Convexity.lean` | `S44/Systole/Convexity.lean` |
| `Systole/Epstein.lean` | `S44/Systole/Epstein.lean` |
| `Systole/Extrema.lean` | `S44/Systole/Extrema.lean` |
| `Systole/Maximum.lean` | `S44/Systole/Maximum.lean` |
| `Systole/Saddle.lean` | `S44/Systole/Saddle.lean` |
| `Systole/Squeeze.lean` | `S44/Systole/Squeeze.lean` |
| `TatePoles/FermatQuartic.lean` | `S41/FermatQuartic.lean` |
| `TatePoles/LocalRankinSelberg.lean` | `S41/RankinSelberg.lean` |
| `TatePoles/PoleCount.lean` | `S41/PoleCount.lean` |
| `TatePoles/TensorEuler.lean` | `S41/TensorEuler.lean` |
| `WeilClasses/Discriminant.lean` | `S47/Discriminant.lean` |
| `WeilClasses/Family.lean` | `S47/WeilFamily.lean` |
| `WeilClasses/HodgeOnProduct.lean` | `S48/WeilHodge.lean` |
| `WeilClasses/IntegralClasses.lean` | `S48/IntegralClasses.lean` |
| `WeilClasses/PureSpinor.lean` | `S48/SecantSpinor.lean` |
| `WeilClasses/SpinorModule.lean` | `S48/SpinorModule.lean` |
| `WeilSeed/Coordinates.lean` | `S51/SeedCoordinates.lean` |
| `WeilSeed/Family.lean` | `S52/SeedFamily.lean` |
| `WeilSeed/Lefschetz.lean` | `S52/LefschetzSeed.lean` |
| `WeilSeed/LefschetzData.lean` | `S52/LefschetzSeedData.lean` |
| `WeilSeed/LefschetzExteriorPower.lean` | `S52/LefschetzExteriorPower.lean` |
| `WeilSeed/MarkmanShape.lean` | `S48/MarkmanShape.lean` |
| `WeilSeed/Member.lean` | `S51/SeedMember.lean` |
| `WeilSeed/Transport.lean` | `S51/SeedTransport.lean` |
