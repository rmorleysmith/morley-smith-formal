# Construction sheet: the central value of 27a3

Prepared 28 Nov 2026 (S56, step D). A construction sheet: the objects, how they interact, what is missing, what to
read; then theorems one at a time. Numerical statements are checked by `scripts/numerics/s56_central27.py`
(mpmath, 30 digits; three quadratures with endpoint singularities to 15), which prints the values quoted here.
Grades: `[Lean]` proved in the repository, `[lib]` in Mathlib or TauCeti (name given), `[script]` checked
numerically only, `[to prove]`.

## 1. The statement

`BSDInputs27Two.centralValue` (`BirchSwinnertonDyerCM/Curve27TwoInputs.lean`):

`L(f, 1) = Ω/9`, `f = η(3z)²η(9z)²` (`eta27Form`, `Lf27 s = ModularForm.L _ eta27Form s`),
`Ω = E27Q.minimalRealPeriod`, `E27Q : y² + y = x³`.

With this and `#Ш = 1`, `birchSwinnertonDyer_27a3_of_two` gives TauCeti's BSD statement for 27a3. Rank 0, torsion 3,
Tamagawa product 1, the Euler factors, the Hecke relations and `Ω = √3·Γ(1/3)³/(2π)` (`realPeriod27`) are `[Lean]`.

Values (`[script]`): `Ω = 5.29991625085634987194106849895`, `L(f, 1) = 0.588879583428483319104563166549 = Ω/9`.

**Equivalent forms**, each `[script]`:

| | form | where it comes from |
|---|---|---|
| (L) | `L(f, 1) = 2·Σ c(n)/n·e^{−2πn/√27}` | the Mellin integral folded at the Fricke point; used only to compute |
| (LAT) | `c(N) = Σ α` over `α ≡ 1 (mod 3)` of norm `N` in `ℤ[ω]`, so `L(f, s) = Σ_{α ≡ 1 (3)} α·N(α)^{−s}` | `rung_one` (`[Lean]`: `rung 1 N = 2·c(N)`) |
| (KR) | `L(f, 1) = (1/3)·(ζ(1/3; ℤ[ω]) − η(1)/3)`, `η(1) = 2π/√3` | the sum `Σ 1/α` over the coset `1 + 3ℤ[ω]`, in Hecke's regularisation: a weight-one Eisenstein–Kronecker value at a 3-division point |
| (ROW) | `L(f, 1) = π/(3√3) + (4π/3)·Σ_{n ≥ 1} qⁿ·sin(2πn/3)/(1 − qⁿ)`, `q = e^{2πiρ} = −e^{−π√3}` | (KR) with `ζ` summed by rows of cotangents |
| (TH) | `L(f, 1) = L(1, χ₋₃)·Θ_hex(ρ)`, `L(1, χ₋₃) = π/(3√3)` | (ROW) and `Θ_hex = 1 + 6·Σχ₋₃(n)qⁿ/(1 − qⁿ)` (`thetaHex_eq`, `[Lean]` as series) |
| (DIV) | `L(f, 1) = −℘(1/3)²/(3℘′(1/3)) = g₃(ℤ[ω])^{1/6}/(3√3)` | (KR), the duplication formula for `ζ`, `℘(1/3)³ = g₃`, `℘′(1/3)² = 3g₃` (`g₂(ℤ[ω]) = 0`) |
| (G3) | `Ω⁶ = 27·g₃(ℤ[ω])` | the period lattice of `y² = 4x³ + 1` is `(Ω/√−3)·ℤ[ω]` |
| (FER) | `L(f, 1) = (1/3)·∫₀¹ dX/(1 − X³)^{2/3} = B(1/3, 1/3)/9` | the substitution `X = b/a` in the Mellin integral (section 3) |

Also `[script]`: `E₂(ρ) = 2√3/π` (the corrected `G₂` of the hexagonal lattice is zero), `E₄(ρ) = 0`,
`Θ_hex(ρ) = Γ(1/3)³/(2π²) = 0.973998990804212238772582078564`.

Two corrections to earlier wording in the record:
- The period lattice of the curve is **`(Ω/√−3)·ℤ[ω]`**, not `Ω·ℤ[ω]`. Both lattices are hexagonal with least
  positive real element `Ω`; they differ by the rotation by 30° and the factor `√3`, and by the sign of `g₃`
  (`g₃ = −1` for `y² = 4x³ + 1`, while `g₃(Ω·ℤ[ω]) > 0`). `periodLattice_E27C_smul` (`[Lean]`) holds for both.
- `B(1/3, 1/3) = Ω` exactly (`beta_third_third_eq_period`, `[Lean]`), so (FER) is `L(f, 1) = Ω/9` literally.

## 2. The objects

| object | declaration | status |
|---|---|---|
| the cusp form `f`, its series | `eta27Form`, `eta27Series`, `rep_eta27Series`, `eta27Form_apply` (`CMCurves/Eta27Form.lean`) | `[Lean]` |
| `L(f, s)`, entire, Dirichlet series | `ModularForm.L`, `CuspForm.differentiable_L`, `CuspForm.hasSum_L` (Mathlib `ModularForms/LFunction.lean`) | `[lib]` |
| `L(f, 1)` as an integral over the imaginary axis | Mathlib `ModularForm.L_apply_of_ne_zero`, `CuspForm.Λ_eq_mellin`; TauCeti `cuspIntegral_mul_pow_zero_infty_eq_L` (`LFunction/Period.lean`); for `eta11Form` only: `L_one_eq_two_pi_integral` (`ElevenFunctionalEquation/CentralValue.lean`) | `[lib]`; the instance at 27 `[Lean]` (`L_one_eq_two_pi_mellin`, route F2 below) |
| the lattice form of the coefficients | `rung_one`, `rung_mul_coprime`, `hecke27` | `[Lean]` |
| the cubic theta functions as series | `thetaHex` (`a`), `P³/P₃` (`b`), `cubic_identity`, `hex_dissect`, `logDeriv_c_div_b`, `thetaD_thetaHex` (`LatticeLadder/CubicSystem.lean`) | `[Lean]` |
| a series evaluated on the disc | `Rep`, `Rep.mul`, `Rep.pow`, `Rep.expand`, `Rep.euler` (`LevelEleven/Integral.lean`, `S48`, `S52`) | `[Lean]`; `Rep thetaHex` and the rule for `thetaD` added on 28 Nov 2026 (`rep_thetaHex`, `rep_thetaD`; route F4 below) |
| Euler's beta integral | TauCeti `integral_one_sub_rpow_rpow`; `integral_fermat_cubic`, `beta_third_third`, `fermat_integral_eq_period` (`BirchSwinnertonDyerCM/CentralValue27.lean`) | `[lib]`, `[Lean]` |
| the real period | `realPeriod27`, TauCeti `WeierstrassCurve.realPeriod`, `minimalRealPeriod` | `[Lean]`, `[lib]` |
| Weierstrass `℘`, `℘′`, addition theorem, torsion | Mathlib `weierstrassP`; TauCeti `weierstrassP_add`, `weierstrassPointHom`, `ker_weierstrassPointHom`, `nsmul_weierstrassPoint_eq_zero_iff`, `torsionEquivLatticeQuotient` (`Elliptic/AdditionTheorem.lean`, `Torsion.lean`) | `[lib]` |
| Weierstrass `ζ`, quasi-periods, Legendre | TauCeti `PeriodPair.weierstrassZeta`, `quasiPeriod`, `weierstrassZeta_add_coe`, `quasiPeriod_legendre`, `weierstrassZeta_smul`, `quasiPeriod_smul` | `[lib]` |
| a duplication or addition formula for `ζ` | grep of TauCeti for `weierstrassZeta_add `, `weierstrassZeta_two`, 28 Nov 2026: no hit (octo not run) | missing |
| the weight-one Eisenstein series as `ζ` at division points, corrected by quasi-periods | TauCeti `EisensteinSeries.weightedE1`, `weightedE1SIF`, `weightedE1_mdifferentiable`, `qExpansion_charE1MF_coeff` (`WeightOne/Weighted.lean`, `QExpansion.lean`) | `[lib]` |
| `℘′` at division points as a weight-three Eisenstein series | TauCeti `derivWeierstrassP_periodPair_div_eq_weightedEisensteinSeries` (`DivisionValues.lean`) | `[lib]` |
| the lattice of a curve | TauCeti `WeierstrassCurve.periodLattice`, `periodLattice_eq_iff`, `PeriodPair.weierstrassCurve`, `g₂_periodPair`, `g₃_periodPair` | `[lib]` |
| a link between `realPeriod` (an integral over the real points) and `periodLattice` | grep of TauCeti's elliptic files for `realPeriod`, 28 Nov 2026: no hit | missing |
| the regularised lattice sum `Σ ᾱ·|α|^{−2s}` continued to `s = 1` as a `ζ`-value | not found (not searched beyond the files above) | missing |
| row sums of cotangents | `KroneckerLimit/RowSum.lean`, `KroneckerLimit/CotangentRow.lean` (for the weight-0 limit formula `kronecker_at_rho`) | `[Lean]`, for another sum |

## 3. Three routes

### Route F (the Fermat cubic): recommended first

The cubic theta functions parametrise the Fermat cubic, and the first rung is its invariant differential.

With `x = e^{2πiz}`, `a = Θ_hex`, `b = P(x)³/P(x³)`, `c = 3x^{1/3}P(x³)³/P(x)`, put `X = b/a`, `Y = c/a`. Then

- `X³ + Y³ = 1` (`cubic_identity`), and
- `x·dX/dx = −Y²·η(z)²η(3z)²` (`[script]` (PAR); it follows from `logDeriv_c_div_b`, `θ log(c³/b³) = a²`, and the
  cubic identity: `3X²·θX = θ(1/(1 + c³/b³))`).

So `η(z)²η(3z)²·dx/x = −dX/Y²`. On the imaginary axis `z = it`: `x` runs from 1 to 0 and `X` from 0 to 1, and with
`f(z) = η(3z)²η(9z)²`:

`L(f, 1) = 2π∫₀^∞ f(iy)dy = (1/3)∫₀¹ η(z)²η(3z)²·dx/x = (1/3)∫₀¹ dX/(1 − X³)^{2/3} = B(1/3, 1/3)/9 = Ω/9`.

Chain, in the order proved (all `[Lean]`, standard axioms, 28 Nov 2026; `birchSwinnertonDyer_27a3_of_sha` gives
TauCeti's BSD statement for 27a3 from `#Ш = 1` alone):

| | lemma | status |
|---|---|---|
| F1 | `B(1/3, 1/3) = Ω`; `(1/3)∫₀¹ dX/(1 − X³)^{2/3} = Ω/9` | `[Lean]` (`beta_third_third_eq_period`, `fermat_integral_eq_period`) |
| F2 | `Lf27 1 = 2π∫₀^∞ f(iy)dy` | `[Lean]` (28 Nov 2026): `L_one_eq_two_pi_mellin` (any weight-2 cusp form on `Γ₁(N)`), `BirchSwinnertonDyerCM/CentralValue27Mellin.lean` |
| F3 | `f(iy) = F(e^{−6πy})` with `F` the function represented by `X·P²·P₃²` on the disc, real on `(0, 1)` | `[Lean]` (28 Nov 2026): `mellinSide`, `BirchSwinnertonDyerCM/CentralValue27Mellin.lean` |
| F4 | the functions `a, b` on `(0, 1)`: `Rep thetaHex A`, `Rep (P³/P₃ …) B`, with `A ≥ 1`, `0 < B`, and the identities of `LatticeLadder/CubicSystem.lean` as identities of functions | `[Lean]` (28 Nov 2026): `rep_thetaHex`, `one_le_rev_thetaHex`, `rev_P_pos`, `rev_P3_pos`, `cubic_real`, `BirchSwinnertonDyerCM/CentralValue27Fermat.lean` |
| F5 | termwise differentiation: if `Rep A F` then `Rep (thetaD A) (q ↦ q·F′(q))` on the disc | `[Lean]` (28 Nov 2026): `rep_thetaD`, `rep_hasDerivAt_rev`, `BirchSwinnertonDyerCM/CentralValue27FermatSeries.lean` |
| F6 | `x·(B/A)′ = −(C/A)²·x^{1/3}P²P₃²` on `(0, 1)` | `[Lean]` (28 Nov 2026): `fermat_deriv_series` (the series form `θ(b)·a − b·θ(a) = −9x·P₃⁸`, times `P₃²`), `hasDerivAt_fermatX` |
| F7 | the end values: `B/A → 1` as `x → 0⁺`; `B/A → 0` as `x → 1⁻` | `[Lean]` (28 Nov 2026): `fermatX_zero`, `fermatX_le` (`X ≤ (1 − x)²`), `fermatX_image` (`X` maps `(0, 1)` onto `(0, 1)`) |
| F8 | change of variables in the improper integral: `∫₀¹ F(x)·dx/x = ∫₀¹ dX/(1 − X³)^{2/3}` | `[Lean]` (28 Nov 2026): `fermatSide`, by Mathlib `integral_image_eq_integral_abs_deriv_smul` and `integrand_eq` |
| F9 | `Lf27 1 = Ω/9` | `[Lean]` (28 Nov 2026): `centralValue27`, `BirchSwinnertonDyerCM/Curve27OneInput.lean` |

What it uses that is ours: `cubic_identity`, `logDeriv_c_div_b`, `rung_one`'s form, `realPeriod27`. What it does not
use: `ζ`, quasi-periods, regularised sums, the period lattice, any modular transformation.

### Route K (Eisenstein–Kronecker): the lattice statement

`L(f, 1)` is the value at `s = 1` of `Σ_{α ∈ 1 + 3ℤ[ω]} α·N(α)^{−s}`, that is the regularised `Σ 1/α` over a coset.

| | lemma | status |
|---|---|---|
| K1 | `L(f, s) = Σ_{α ≡ 1 (3)} α·N(α)^{−s}` for `Re s > 3/2` | `[to prove]` from `CuspForm.hasSum_L`, `rung_one`, `rung_cast`. Short. |
| K2 | the value at `s = 1` of the continued sum is `(1/3)·(ζ(1/3; ℤ[ω]) − η(1)/3)`, i.e. `(1/3)·F_a(ρ)` in the notation of TauCeti's `weightedE1` (`N = 3`, `a = (0, 1)`) | `[to prove]`, long. This is the theorem of Hecke and Kronecker that the regularised weight-one sum is the `ζ`-division value corrected by the quasi-period and by `(π/A)·z̄`, the last term cancelling against the corrected `G₂`, which is zero for the hexagonal lattice. It needs either the Mellin transform of the theta function with a linear weight and its inversion formula, or a comparison of the continued Dirichlet series with the row-ordered sum. Neither was found in the library files listed in section 2 (not searched beyond them). |
| K3 | `F_a(τ) = (π/√3)·Θ_hex(τ)` for `a = (0, 1)`, `N = 3`: the weight-one Eisenstein series of `χ₋₃` (`[script]` at `τ = ρ`) | `[to prove]` from TauCeti's `qExpansion_charE1MF_coeff` and `thetaHex_eq`, or directly from the cotangent rows (`KroneckerLimit/CotangentRow.lean`). Moderate. Gives (TH): `L(f, 1) = L(1, χ₋₃)·Θ_hex(ρ)`. |
| K4 | `3ζ(z₀) = η(3z₀) − ℘″(z₀)/(2℘′(z₀))` at a 3-division point | `[to prove]`: from `ζ(2z) = 2ζ(z) + ℘″(z)/(2℘′(z))`, which is not in TauCeti (the grep of 28 Nov 2026 recorded in section 2); derive it from `weierstrassP_add` by integrating, or from `σ`. Moderate. |
| K5 | hexagonal symmetry: `ζ(ωz) = ω⁻¹ζ(z)`, `η(ωl) = ω⁻¹η(l)`, so with `quasiPeriod_legendre`, `η(1) = 2π/√3` | `[to prove]` from `weierstrassZeta_smul`, `quasiPeriod_smul`. Short. |
| K6 | `℘(1/3)³ = g₃`, `℘′(1/3)² = 3g₃`, `℘′(1/3) < 0` for `ℤ[ω]` (`g₂ = 0`: TauCeti `g₂_periodPair` with `E₄(ρ) = 0`, `E₄_ρ`) | `[to prove]` from the addition theorem at a 3-torsion point (`nsmul_weierstrassPoint_eq_zero_iff`). Moderate. |
| K7 | `Ω⁶ = 27·g₃(ℤ[ω])` | `[to prove]`: needs the bridge of section 5. Long. |

K2 and K7 are the long steps. Route K gives more than the value: (TH), the central value as the hexagonal theta
series at the hexagonal point, and with Route F the evaluation `Θ_hex(ρ) = Γ(1/3)³/(2π²)`.

### Route M (modular symbols), as at 11

`L(f, 1) = −2πi∫₀^{i∞} f(z)dz`, and for a prime `p ∤ 27` the Hecke relation gives
`(1 + p − a_p)·L(f, 1)` as a sum of integrals of `f` between cusps `k/p` and `0`, each a period of `f`. Then one needs
the period lattice of `f` (the Manin constant, the input `maninLattice` of `BirchSwinnertonDyer/ManinLattice11.lean`) and its comparison
with the lattice of the curve. At 27 the first step is F2; the Hecke relation on integrals is in
`BirchSwinnertonDyer/ManinLattice11.lean` for 11 only; the lattice of periods of `f` is not determined in Lean for any level. Route F
replaces all of this by one explicit change of variables, because the parametrisation `X₀(27) → {X³ + Y³ = 1}` is
written down by `b/a`, `c/a`. Route M is the general method for a curve with no such explicit parametrisation.

### Comparison

- Shortest to the input `centralValue`: Route F. Its two general lemmas (F2 for any `Γ₁(N)`, F5 termwise
  differentiation under `Rep`) are reusable; F8 is the one step with analytic care.
- Route K states the result in the lattice language of the ladder and gives (TH); its step K2 is a theorem of
  analytic number theory to be built, and K7 needs the period bridge.
- Route M is longer at 27 and leaves the Manin constant as an input.

## 4. The twin at `i` and a uniform statement

`[script]` (I32): `L(η(4z)²η(8z)², 1) = B(1/4, 1/2)/8 = 0.655514388573029952616209897473`.

The same route at `i`: Jacobi's `φ(x)⁴ = φ(−x)⁴ + 16x·ψ(x²)⁴` is a Fermat quartic relation between theta
quotients, and the quotient curve `v² = 1 − u⁴` lies in the isogeny class of `y² = x³ − x`. In Lean are the Lambert
forms of `φ⁴` and `φ(−x)⁴` (`phi_pow_four`, `thetaS_pow_four`) and `eisTwo_eq`; Jacobi's identity with
`16x·ψ(x²)⁴` is not. The expected chain: the first rung at `i` is the invariant
differential in the theta quotients, and the Mellin integral becomes a beta integral in `1/4` and `1/2` (the
lemniscate integral). The parametrisation and the derivative identity at `i` have not been checked by script; only
the value has. Steps F2, F3, F5, F7, F8 carry over unchanged; F4 and F6 need `φ`, `ψ`, `θ` as functions (partly in
`LatticeLadder/HalfPlaneLifts.lean`: `phiFun`, `rep_phi`, `rep_thetaS_neg`) and the level-4 derivative identity
(`thetaD_sigma_level_four` or `thetaD_phi`).

A uniform statement in the language of `LadderRing` (`LatticeLadder/Multiplicative.lean`), for the two instances in hand:

For `L = ladderRho` or `ladderGauss`, with `c_1(N) = Σ α` over the primary elements of norm `N`, the Dirichlet
series `Σ c_1(N)·N^{−s}` continues to an entire function whose value at `s = 1` is a beta value divided by an
integer: `B(1/3, 1/3)/9` at `ρ`, `B(1/4, 1/2)/8` at `i` (`[script]` for both values), the beta value being the
real period of the curve (`[Lean]` at `ρ`; at `i` `B(1/4, 1/2)` is the real period of `y² = x³ − x`, `[script]`
not run here).

The parts that are uniform already: the Euler factors (`cS_mul`, `cS_split_rec`, `cS_inert_*`), the cusp forms
(`LatticeLadder/RungForms.lean`), the Euler factors of the curves (`BirchSwinnertonDyerCM/EulerCoeff.lean`). The parts that are done per torus: the
theta identities (cubic at `ρ`, quartic at `i`) and the beta integral. A statement for a general CM field of class
number one would need the theta parametrisation in general, which is not available in this form; the two tori are
the cases with unit groups larger than `±1`.

## 5. The bridge between the real period and the period lattice

Needed for K7 and for the sentence "the lattice of the curve is `(Ω/√−3)·ℤ[ω]`"; not needed for Route F.

1. For a period pair `L` with `L.lattice` stable under complex conjugation, `℘` and `℘′` are real on the real axis,
   and `z ↦ (℘(z), ℘′(z)/2)` maps `(0, ω)` (`ω` the least positive real period) bijectively onto the real points of
   the unbounded component of `Y² = 4X³ − g₂X − g₃`. From TauCeti's `weierstrassPointHom`,
   `ker_weierstrassPointHom` and real-analyticity; `[to prove]`, moderate.
2. On that arc `dX/Y = dz` (`hasDerivAt_weierstrassP`), so `∫ dX/|Y| = ω`: a change of variables as in F8;
   `[to prove]`, moderate.
3. TauCeti's `realPeriod` is defined as an integral over the real points (`RealPeriod/Basic.lean`,
   `realPeriodLIntegral`); identify it with the integral in 2 (`realPeriod_eq_integral_of_one_real_root` already
   gives `2∫_{x₀}^∞ dx/√(4x³ + 1)` at 27). `[lib]` for the right side; the identification with 2 `[to prove]`.
4. Conclude `Ω ∈ periodLattice`, least positive real element; with `periodLattice_E27C_smul` and `g₃ = −1 < 0` the
   lattice is `(Ω/√−3)·ℤ[ω]`. `[to prove]`, short after 1–3.

## 7. Sources and questions

Sources, stated only as far as they are relied on here: the cubic theta functions `a, b, c` and `a³ = b³ + c³` are
J. M. and P. B. Borwein's, with Garvan (the Lean proofs are in `LatticeLadder/CubicSystem.lean`); the regularised lattice sums
and their values at division points go back to Eisenstein, Kronecker and Hecke (Weil, *Elliptic Functions according
to Eisenstein and Kronecker*, is the reference to read for K2 and K4); the algebraicity of such values divided by
the period is Damerell's theorem; the evaluation of `η` and theta constants at CM points in gamma values is the
Chowla–Selberg formula; Birch and Swinnerton-Dyer computed `L(E, 1)/Ω` for CM curves of this kind in their original
papers; the triviality of `Ш` for CM curves with `L(E, 1) ≠ 0`, outside the primes dividing the number of units, is
Rubin's theorem. None of these has been read for this sheet beyond what is stated; page references are to be added
when they are.

Questions for the author:
1. Route F first, as proposed, or the lattice statement (Route K) first?
2. For `Ш`: state BSD for 27a3 with `#Ш = 1` as the single remaining input and Rubin's theorem as its source, and
   prove `Ш[2] = Ш[3] = 0` by the descents already in the repository as supporting evidence?
3. The record says "the period lattice is `Ω·ℤ[ω]`" in the seventh entry of `docs/batches/S56-progress.md` (under C); it
   should read `(Ω/√−3)·ℤ[ω]`. This sheet does not edit that file.
