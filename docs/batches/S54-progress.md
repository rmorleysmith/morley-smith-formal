# S54 progress: Dedekind's work on the tori

Plan: the unpublished plan of S54. The fact behind it: `docs/batches/S52-progress.md`, the section on "one ladder".

## The author's direction

- **27 Nov 2026** (choosing between S53 and S54): take whichever of the two leads further beyond what is already
  known, with a preference for Dedekind's work, since it underlies many of the corpus's constructions.
- **27 Nov 2026** (straight after): Dedekind's work is meant; it is classical, and the aim is to bring out more
  about its results and to find links between them and the tori of the corpus.

- **27 Nov 2026** (the choice of strand): Kronecker's limit formula, to be carried through to the end.
- **27 Nov 2026** (after the limit formula was proved): continue with the whole plan until something is met that
  the corpus's own machinery cannot do. The target stays to shed more light on Hodge and BSD, so every lead found
  through their relation with eta quotients or with the tau function is to be pursued: these are the constructions
  that have done most to make the details precise at a more fundamental level.

- **27 Nov 2026, from a parallel line of work**, three messages:
  1. Questions. Where the Catalan numbers come in. An elaboration of the statement that at level 32 the eta
     quotient factors into two one-variable theta series, each a triple product. With the original corpus in mind,
     and its picture of the Siegel modular form on the Poincaré disc (through a Cayley construction), which shows
     a pattern that keeps splitting at points identified there as "knots" or "roots", the points of the lattice:
     an account in plain language of the factoring and the splitting so far, and whether the links between the
     Siegel work and the eta function are filled in.
  2. The direction: bring the eta machinery level with the Siegel machinery, so that the objects passed to the
     Siegel modular form, and the space of cusp forms, can be reasoned about in more detail. Questions: how the
     eta quotient behaves together with the Eisenstein integers, and with the other four curves; the statement of
     the Wallis product for `π`; and what can be deduced from that formula, its relation to the Basel problem,
     and the corpus's observations on reciprocals of squares, given that `π` enters through the definition of the
     nome and is transcendental.
  3. A clarification: in message 2, `π` itself was meant, not the nome. This is what the earlier questions were
     aiming at; the understanding and the architecture for it were not yet there. The direction: move up one more
     level and look for a higher-level pattern, and keep referring back to the Hodge and BSD work and all the
     adjacent work, so that connections and routes through are not missed.

  Corrections given there: the map to the disc is the Cayley *transform*; Gauss's and Jacobi's series are two
  special cases of the one triple product, not each a triple product. Given before: Catalan's constant
  `L(2, χ₋₄)` (16 Nov 2026); knots (17 and 19 Nov); the Cayley transform, in the June caption of
  figure `02_e4_disk.png` (the `fugue` repository); the "higher view" (27 Nov). Added here: the Wallis
  product, the question of how the eta quotient sits beside the Siegel machinery and the four curves, and the
  request to zoom out one level.

- **27 Nov 2026, from the same parallel line of work**:
  4. The expectation that eta is the link to what happens at the boundary. Questions: whether contour integrals
     are needed, and how the boundary changes when some "energy" is added to the bulk.
  5. The hope that this allows the effect of torsion on the system to be analysed from the boundary, which may
     be a more complete or better approach.
- **27 Nov 2026** (replying to the Eisenstein-part / cusp-part map): the map is accepted; taken together with the
  eta quotients, it also underlies the arguments about zeta.

- **27 Nov 2026** (on the bulk/boundary figure): the question how the picture matches the Hecke recursion of the
  level-11 newform, with the implications to be planned at a high level and reviewed before the formalisation.
  The plan is the unpublished plan of S55 (for review, not agreed). The corpus already had the two
  congruences it rests on (`ElevenFive/`, S35(b)).

  Given before: "the bulk" (11 Nov 2026; the Siegel theta series of `E₈ ⊕ E₈` as a way to analyse
  it); the valence formula (16 Nov); boundaries (AdS) (12–13 Nov). Added here: eta as the boundary
  object, reading torsion from the boundary, and watching the boundary as the bulk is changed.

Given before: Dedekind zeta (10, 11 and 16 Nov 2026); Dedekind cuts, eta and sums as three different things by
the same person (16 Nov). Added here: Dedekind's work as a whole, read on the tori.

## Stage 0(a): the CM triangle and `H²(E × E)` by script (27 Nov 2026)

`scripts/numerics/s54_cm_ladder.py` (exact integer arithmetic, a few seconds). *Calibration*: these are classical
facts, checked so that the Lean stages state them correctly.

At level 27 (`y² + y = x³`, `η(3z)²η(9z)²`, `ℤ[ρ]`) and level 32 (`y² = x³ − x`, `η(4z)²η(8z)²`, `ℤ[i]`), at
every good prime below 3000 (429 at each level):
1. `a_p(E)` = the coefficient `c(p)` of the eta quotient.
2. **The eta quotient is Hecke's theta series** `Σ_{α ≡ 1 (mod m)} α·q^{N(α)}`, with `m = 3` in `ℤ[ρ]` and
   `m = 2 + 2i` in `ℤ[i]`. This holds coefficient by coefficient to `q³⁰⁰⁰`, with no factor `½`: only one associate
   of each `α` is `≡ 1 (mod m)`.
3. `a_p = π + π̄` at split `p`, with `π ≡ 1 (mod m)`, and `a_p = 0` at inert `p`. At 27 TauCeti's primary
   generator (`J(χ, χ) ≡ 2 (mod 3)`) is `−π` in this convention, so `a_p(27a3) = −(J + J̄)`.
4. **`L(H²(E × E), s) = ζ(s − 1)²·ζ_K(s − 1)·L(ψ², s)`** local factor by local factor (`K = ℚ(ρ)`, `ℚ(i)`). The
   `[hand]` line of the one-ladder fact is now `[script]`.
5. The mean of `tr(Frob_p | H²)/p` is 2.96 ± 0.07 (27) and 2.95 ± 0.07 (32) over all primes, and 3.99 ± 0.10 and
   3.93 ± 0.10 over split primes. That is three Hodge classes over `ℚ` and four over `K`: the fourth comes from
   `ζ_K`.

Source search (stage 0(b), first pass): LMFDB lists 27.2.a.a as `η(3z)²η(9z)²` with CM by `ℚ(√−3)`
(https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/27/2/a/a/). No source was found stating identity 2 in exactly
this form. The script is the check.

## Strand R, R1 and R2 (first part): Rademacher's `Φ` from Dedekind's sums (27 Nov 2026)

`[Lean]` `tau-track/TauTrack/EtaQuotients/RademacherPhi.lean`. Standard axioms. No `sorry`, `axiom` or `native_decide`.

- `exists_rademacherPhi_eq_intCast`: **`Φ(γ) = (a + d)/c − 12·sgn(c)·s(d, |c|)` is an integer** for every
  `γ ∈ SL(2, ℤ)` (and `b/d` at `c = 0`). Dedekind's sum is a fraction, and `12·s(d, c)` differs from `(a + d)/c` by an
  integer. The proof reads this off TauCeti's eta multiplier: `ε(γ) = exp(πi(Φ(γ) − 3·sgn(c))/12)`
  (`etaMultiplier_eq_exp_rademacherPhi`) is a 24th root of unity.
- `etaMultiplier_mul_sq`, `etaCharSq`: **`ε²` is a character of `SL(2, ℤ)`**, with twelfth roots of unity as values,
  and `ε(T)² = e^{2πi/12}`. The square removes the sign of the principal root through the cocycle of `cτ + d`.
- `rademacherPhi_mul_cocycle_mod_twelve`: **`Φ(γ) − 3·sgn(c)` is additive modulo 12.** It is the abelianisation
  `SL(2, ℤ) → ℤ/12`, written with Dedekind sums.

`[script]` `scripts/numerics/s54_rademacher_phi.py` (exact fractions, 3000 random products of `S` and `T`):
- the exact law `Φ(AB) = Φ(A) + Φ(B) − 3·sgn(c_A c_B c_{AB})` holds every time;
- **correction to the plan**: `Φ` is not a class function. It moved under conjugation in 808 of 3000 cases.
  `Ψ(γ) = Φ(γ) − 3·sgn(c(a + d))` is a class function in all 3000. `Ψ` is the invariant attached to the mapping
  torus of `γ` `[memory: Rademacher; Atiyah 1987]`. The plan's R2 is corrected;
- on hyperbolic `γ`, `Ψ(γⁿ) = n·Ψ(γ)` for `n ≤ 8`. Arnold's cat map `(2 1; 1 1)`, a map of the torus to itself, has
  `Ψ = 0`, and `(3 1; 2 1)` has `Ψ = −1`.

On the tori: an element of `SL(2, ℤ)` is a linear automorphism of the torus `ℝ²/ℤ²`, and gluing the ends of
`torus × [0, 1]` by it gives a torus bundle over the circle. Through Dedekind's sums, `Ψ` assigns that 3-manifold an
integer. For hyperbolic `γ` (the cat map and its kin) the next check, R3, compares `Ψ` with the continued fraction
of the fixed point of `γ` (Hirzebruch's formula `[memory]`) and with the partial zeta values at `s = 0` of the real
quadratic field of the eigenvalue of `γ` (Meyer `[memory]`).

## Strand K: Kronecker's limit formula (started 27 Nov 2026, the author's choice)

The author's choice of strand (27 Nov 2026): Kronecker's limit formula.

**The statement**, in the corpus's normalisation (`realEisenstein`, residue `π` at `s = 1`):

`E*(z, s) = π/(s − 1) + 2π(γ − log 2 − log(√y·|η(z)|²)) + O(s − 1)`.

`[script]` `scripts/numerics/s54_kronecker.py`: checked at `z = i`, `ρ`, `0.3 + 0.8i` and `0.1 + 2.5i` to 8–9 digits
(at `s = 1 + 10⁻⁸`, from the Fourier expansion). The `s = 1` row identity below is checked to 12 digits.

### CS-K: construction sheet for the limit formula

**Objects.** The torus `ℂ/(ℤ + ℤz)`. Its lattice splits into rows `{cz + d : d ∈ ℤ}`, one for each `c`. The
Epstein zeta `E*(z, s) = Σ_c Σ_d y^s/|cz + d|^{2s}`. Dedekind's `η(z) = q^{1/24}∏(1 − qⁿ)`.

**Route** (rows, then `s → 1⁺` along the reals):
1. `E*(z, s) = 2ζ(2s)y^s + 2Σ_{c ≥ 1} y^s·S_c(s)`, with `S_c(s) = Σ_d |cz + d|^{−2s}` (the row `c = 0` gives `2ζ(2s)y^s`).
2. Each row minus its integral: `S_c(s) = (cy)^{1−2s}·B(½, s − ½) + R_c(s)`, with `|R_c(s)| ≤ 2(cy)^{−2s}`. The
   bound holds because the row is unimodal: a sum minus an integral is at most the total variation.
3. The integrals sum to `2y^{1−s}B(½, s − ½)ζ(2s − 1)`. Its Laurent expansion at `s = 1` is `π/(s − 1) +
   2πγ − π log y − 2π log 2 + O(s − 1)`. Ingredients: Mathlib's `tendsto_riemannZeta_sub_one_div` (the
   constant `γ`), `digamma_one_half`, `digamma_one`; TauCeti's `integral_one_add_sq_rpow`.
4. `Σ_c y^s R_c(s) → Σ_c y R_c(1)` by Tannery's theorem (`tendsto_tsum_of_dominated_convergence`), with the
   bound of step 2.
5. **At `s = 1` each row is closed** (K1(a), done): `y·S_c(1) − π/c = (2π/c)·Re Σ_{n ≥ 1} q^{cn}`.
6. **Summed over the rows it is eta** (K1(b), done): `Σ_{c ≥ 1}(1/c) Re Σ_{n ≥ 1} q^{cn} = −log|η(z)| − πy/12`.
7. Assemble: `π²y/3 + (2πγ − π log y − 2π log 2) + 2·2π(−log|η| − πy/12)
   = 2π(γ − log 2 − log(√y|η|²))`.

**Upstream, found in the audit of 27 Nov 2026 (`docs/batches/S55-progress.md`, "Audit").** TauCeti `main` has had Kronecker's first limit formula since
26 Nov 2026 (PR #46034): `UpperHalfPlane.tendsto_epsteinZeta_sub` in
`NumberTheory/ModularForms/DedekindEta/LimitFormula.lean`, by the same route (each row against Euler's beta integral,
the cotangent partial fractions at `s = 1`), adapted from grh-lean (`lsernau/grh-lean`, `src/Lib/CM/KroneckerLimit.lean`).
The same PR proves the Chowla–Selberg class mean `TauCeti.NumberField.chowlaSelberg_classMean` and the class number
formula `w·L(1, χ) = 2πh/√D`; `kronecker_at_I` and `kronecker_at_rho` are its cases `D = 4` and `D = 3`. None of it is
at our pin `522d48f`, so K1 was proved again here. `main` was not checked before K1 was written, contrary to the standing rule.

**What is missing.** Nothing for K1 at `s = 1`: all seven steps are in Lean (27 Nov 2026). Not yet stated: the
`s = 0` form `∂_s E*(z, 0) = −2 log(√y·|η(z)|²) + c₀`, which follows from the functional equation
(`Zeros/EisensteinFE.lean`).

**Done** `[Lean]`, standard axioms:
- `TauTrack/KroneckerLimit/CotangentRow.lean`, `hasSum_inv_sq_add_sq`: **`Σ_{d ∈ ℤ} 1/((d − u)² + a²) =
  (π/a)(1 + 2·Re Σ_{n ≥ 1} qⁿ)`** for `z = u + ia ∈ ℍ`. It is the imaginary part of Euler's partial fractions
  for `π cot(πx)` at `x = −z`, with Mathlib's `q`-expansion of `π cot(πz)`.
- `TauTrack/KroneckerLimit/EtaRows.lean`, `log_norm_eta`: **`log|η(z)| = −πy/12 − Σ_{c ≥ 1}(1/c)·Re Σ_{n ≥ 1}(q^c)ⁿ`**.
  One factor `1 − qⁿ` for each `n` becomes one row `c` of the lattice for each `c`, by `−log(1 − w) = Σ w^c/c` and
  a swap of the double sum.

- `TauTrack/KroneckerLimit/RowSum.lean`, `tsum_row_excess`: **`Σ_{c ≥ 1}(y·Σ_d 1/|cz + d|² − π/c) = −2π log|η(z)| − π²y/6`**,
  steps 5 and 6 assembled. The row `c` of the torus at `s = 1` is computed by `hasSum_row` at the point `cz`.

- `TauTrack/KroneckerLimit/RowBound.lean`, `abs_tsum_rowFun_sub_integral_le`: **`|Σ_d ((d + u)² + a²)^{−s} −
  ∫ ((t + u)² + a²)^{−s} dt| ≤ 2a^{−2s}`** for `a > 0`, `s > 1/2` (step 2), with `integral_rowFun`:
  **`∫ ((t + u)² + a²)^{−s} dt = a^{1−2s}·B(½, s − ½)`** (TauCeti's `integral_one_add_sq_div_rpow`). A row is a single
  bump; the integer part of the offset is moved into the summation index, and Mathlib's integral test
  (`AntitoneOn.integral_le_tsum`, `AntitoneOn.tsum_le_integral`) is applied to the two sides of the peak.
- `TauTrack/KroneckerLimit/Formula.lean`, **Kronecker's first limit formula** (`tendsto_realEisenstein_sub_pole`):

  `Tendsto (fun s ↦ realEisenstein s z − π/(s − 1)) (𝓝[>] 1) (𝓝 (2π(γ − log 2 − log(√y·‖η(z)‖²))))`.

  The steps: `realEisenstein_eq_rows` (step 1, `E* = 2y^sζ(2s) + 2Σ_{c ≥ 1} y^s S_c(s)` for `s > 1`); `tsum_rows_eq`
  (step 3, the integrals add up to `y^{1−s}B(½, s − ½)ζ(2s − 1)`); `hasDerivAt_betaHalf` (`B(½, s − ½)` has value `π`
  and derivative `−2π log 2` at `1`, from Mathlib's `Γ′(1) = −γ` and `Γ′(½) = −√π(γ + 2 log 2)`) and
  `tendsto_mainTerm_slope` (the Laurent constant `−π log y − 2π log 2`); `tendsto_zetaR_sub_one_div` (Mathlib's
  `ζ(σ) − 1/(σ − 1) → γ`, for the real series); `tendsto_tsum_rowRem` (step 4, Tannery's theorem with the bound
  `2(y⁻¹ + y⁻²)/c²` on `(1, 2]`, and the value `−2π log|η| − π²y/6` from `tsum_row_excess`); the assembly (step 7).
  Standard axioms; no `sorry`, `axiom` or `native_decide`.

On the tori: the theorems say that **at `s = 1`, the row `c` of the torus `ℂ/(ℤ + ℤz)` contributes, beyond
its smooth average `π/c`, exactly the `c`-th term of `−2π log|q^{−1/24}η(z)|`**. Dedekind's product over `n` and
the sum over the rows of the lattice are the same double sum, read in the two orders.

The full formula adds what happens before the limit. Each row of the torus is a bump in the column variable. Its
integral is `(cy)^{1−2s}·B(½, s − ½)`, and the rows' integrals add up to `y^{1−s}B(½, s − ½)ζ(2s − 1)`. That term
carries the whole pole, `π/(s − 1)`, together with a constant `2πγ − π log y − 2π log 2` that depends on the torus
only through `y`. The row `c = 0` (the real line, `Σ |d|^{−2s}`) gives `2y·ζ(2) = π²y/3 = −4π log|q^{1/24}|`: it
supplies the factor `q^{1/24}` of eta. The rest of the shape of the torus, its `x` and the finer dependence on `y`,
sits in the excesses of the rows `c ≥ 1` over their integrals, which add up to `−2π log|∏(1 − qⁿ)|`. The two together
make `−4π log|η|`.

## Strand C, stage 3 at level 27: the points of `y² + y = x³` by cubic characters (27 Nov 2026)

`[Lean]` `TauTrack/CMCurves/CubicCount.lean`, `TauTrack/CMCurves/Gauss27.lean`. Standard axioms; no `sorry`, `axiom` or
`native_decide`. No modular form is used.

- `card_cubic27`: over every finite field with `q` elements, **`#{(x, y) : y² + y = x³} = q + Σ J(χ, χ)`**, the sum
  over the non-trivial characters with `χ³ = 1`. The equation is `y(y + 1) = x³`; the number of cube roots of `c` is
  `1 + Σ χ(c)` (TauCeti), and `Σ_y χ(y)χ(y + 1) = J(χ, χ)`.
- `frobeniusTrace_curve27_of_not_dvd`: **`a_q = 0` when `3 ∤ q − 1`** (TauCeti's `frobeniusTrace` of the model
  `curve27`). Half of the primes, with no input.
- `frobeniusTrace_curve27_of_orderOf`: **`a_q = −(J + J̄)`** with `J = J(χ, χ)` for a cubic character `χ`.
- `gauss27`: **`4q = a_q² + 27d²` and `a_q ≡ 2 (mod 3)`** when `q ≡ 1 (mod 3)` (Gauss's theorem for this cubic). The
  Jacobi sum is `m + nω` in the Eisenstein integers, with norm `q` (Mathlib) and `≡ −1 (mod 3)` (TauCeti).
- `gauss27_unique`, `frobeniusTrace_curve27_eq`: for a prime `p ≡ 1 (mod 3)` the two conditions determine `a_p`.
  Worked: `a₇ = −1`, `a₁₃ = 5`, `a₁₉ = −7` (they agree with stage 0(a)'s script and with LMFDB 27.a).

What it says for BSD: the `L`-function of 27a3 is now written down from the primes alone. At `p ≡ 2 (mod 3)` the
local factor is `1 + p^{1−2s}`. At `p ≡ 1 (mod 3)` it is `(1 − Jp^{−s})(1 − J̄p^{−s})`-shaped, with `−J` the primary
generator `π ≡ 1 (mod 3)` of a prime of `ℤ[ω]` above `p`. That is the `L`-function of a Hecke character of `ℚ(ω)`.
With `ParityDescent/Rank27.lean` (rank 0, three rational points), what a BSD statement at 27a3 still needs is the value `L(E, 1)`,
and it can come from the lattice `ℤ[ω]` (as `HeckeCharacters/GaussPsiL.lean` does at `ℤ[i]`), not from modularity.

What it says for the eta quotient: stage 4 (the wall) is now a statement about `η(3z)²η(9z)²` alone. Its coefficient
`c(p)` equals `a_p` for every prime `p ≡ 1 (mod 3)` if and only if `c(p) ≡ 2 (mod 3)` and `4p − c(p)²` is `27` times
a square.

## Strand C, stages 3 and 6 at level 32: `y² = x³ − x`, and Frobenius on `H²(E_i × E_i)` (27 Nov 2026)

`[Lean]` `TauTrack/CMCurves/QuarticCount.lean`, `TauTrack/CMCurves/Gauss32.lean`. Standard axioms. No modular form is used.

- `card_quartic32`: with a character `χ` of order 4, **`#{(x, y) : y² = x³ − x} = q + J(χ, χ²) + conj J(χ, χ²)`**. The
  number of square roots of `c` is `1 + χ²(c)` and `χ²(x) = χ(x²)`, so the count is a sum over `t = x²`.
- `jacobiSum_sq_eq`: **`J(χ, χ²) = χ(−1)·J(χ, χ)`**, by the substitution `t = (1 + u)/2` and `−4 = (1 + j)⁴`.
- `gauss32`: **`a_q = −2m` with `q = m² + 4k²` and `m ≡ 2k − 1 (mod 4)`** for `q ≡ 1 (mod 4)`. The Jacobi sum
  `χ(−1)J(χ, χ) = m + 2ki` has norm `q` (Mathlib) and is `≡ −1 (mod (1 + i)³)` (TauCeti).
- `gauss32_unique`, `frobeniusTrace_curve32_eq`: at a prime `p ≡ 1 (mod 4)` these conditions determine `a_p`. Worked:
  `a₅ = −2`, `a₁₃ = 6`, `a₁₇ = 2` (they agree with stage 0(a) and LMFDB 32.a). For `q ≡ 3 (mod 4)`, `a_q = 0` is
  TauCeti's.

**The Hodge rung (stage 6)**, `kunnethTrace_split` and `kunnethTrace_inert`. The trace of Frobenius on `H²(E_i × E_i)` is
`2q + a_q²` by Künneth `[hand]`. In Lean:
- `q ≡ 1 (mod 4)`: `2q + a_q² = 4q + (π² + π̄²)`, with `π = −(m + 2ki)`. Four eigenvalues `q`.
- `q ≡ 3 (mod 4)`: `2q + a_q² = 3q − q`. Three eigenvalues `q` and one `−q`.

On S43's four curves (`E × 0`, `0 × E`, `Δ`, `Γ_i`, the base case of the Hodge work): the first three are defined over
`ℚ`, so Frobenius fixes their classes at every prime: the `3q`. The graph `Γ_i` of the complex multiplication is
defined over `ℚ(i)`. At a split prime Frobenius fixes it: the fourth `q`. At an inert prime Frobenius exchanges
`Γ_i` and `Γ_{−i}`, and since `[Γ_i] + [Γ_{−i}]` is a combination of the first three, the remaining direction has
eigenvalue `−q`. So the fourth Hodge class is counted by `χ₋₄(p)·q`, the local factor of
`L(χ₋₄, s − 1) = ζ_{ℚ(i)}(s − 1)/ζ(s − 1)`. This is Tate's conjecture for `E_i × E_i` seen prime by prime: the
order of the pole of `L(H², s)` at `s = 2` is 3 over `ℚ` and 4 over `ℚ(i)`, the ranks of the two Néron–Severi groups
(stage 0(a) measured 2.95 and 3.93). The remaining factor `π² + π̄²` is the transcendental part `T(E_i × E_i)`, of
rank 2 and Hodge type `(2, 0) + (0, 2)`: the Hecke character `ψ²`.

The same algebra holds at level 27: `a = −(J + J̄)` and `JJ̄ = q` give `2q + a² = 4q + J² + J̄²` at split primes.

## Stage 4 at level 32: an elementary route to the closing edge (found and closed 27 Nov 2026)

**CS-C4-32 (construction sheet).** Objects: `f = η(4z)²η(8z)² = q∏(1 − q^{4n})²(1 − q^{8n})²`; the curve
`E_i : y² = x³ − x` with `a_p` known from `gauss32`. With `P(x) = ∏(1 − xⁿ)` (Mathlib's `pentagonalSeries`):

- (G) Gauss: `P(x)² = P(x²)·Σ_{m ∈ ℤ} (−1)^m x^{m²}`.
- (J) Jacobi: `P(x)³ = Σ_{m ≥ 0} (−1)^m (2m + 1) x^{m(m+1)/2}`.

Then `f = q·P(q⁴)²·P(q⁸)² = q·[P(q⁸)·G(q⁴)]·P(q⁸)² = q·J(q⁸)·G(q⁴)`, so

`c(N) = Σ (−4/a)·a·(−1)^m` over `a > 0` odd, `m ∈ ℤ` with `a² + 4m² = N`.

At a prime `p ≡ 1 (mod 4)` there is one `a` and two `m = ±k`, so `c(p) = 2(−4/a)·a·(−1)^k`. `gauss32` gives
`a_p = −2M` with `p = M² + 4k²`, `M ≡ 2k − 1 (mod 4)`, which is the same number `[hand]`. At `p ≡ 3 (mod 4)`,
`c(p) = 0 = a_p`. So **`c(p) = a_p(E_i)` at every odd prime, with no modular-forms input beyond the product**.

What is missing: (G) and (J). Both follow from Jacobi's triple product. It was first written here that it was in neither Mathlib
nor TauCeti. **That was wrong** (the audit of 27 Nov 2026 (`docs/batches/S55-progress.md`, "Audit")): TauCeti has it at our pin,
`TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow` (`Analysis/SpecialFunctions/JacobiTripleProduct.lean`, Andrews' proof,
`‖q‖ < 1` in a complete normed field, every `w ≠ 0`), with the product evaluations behind Gauss's and Jacobi's
specialisations in `Analysis/SpecialFunctions/QPochhammer.lean` (`qTheta_sq_self`, `qTheta_neg_one`,
`hasDerivAt_qTheta_one`). What follows is a finite, formal version over any commutative ring, which the coefficient
identities in `ℤ⟦X⟧` use; whether they could have been read off the analytic statement was not examined before it was
written. Route for the triple product, formal in `ℤ⟦x⟧[z]`:
1. `Q_M(z) = ∏_{k < M}(1 + x^{2k+1}z)(z + x^{2k+1})`; functional equation
   `Q_M(x²z)·(z + x^{2M−1}) = x^{2M−1}(1 + x^{2M+1}z)·Q_M(z)`.
2. Coefficients: `b_j x^{2j}(1 − x^{4M−2j}) = b_{j+1} x^{2M−1}(1 − x^{2j+2})`, with `b_{2M} = x^{M²}`. So
   `b_{2M−i}·∏_{k ≤ i}(1 − x^{2k}) = x^{(M−i)²}·∏_{k ≤ i}(1 − x^{2(2M−k+1)})`.
3. (G) is `z = −1`; (J) is the derivative at the root `z = −x`. Then `M → ∞`, coefficient by coefficient.

The level 27 edge does not fall to this: `η(3z)²η(9z)²` has no factorisation into one-variable theta products
(no eta quotient `η(z)^a η(3z)^b` of weight `1/2` is holomorphic at both cusps). It needs the two-variable cubic theta
functions (the Borweins' `b`, `c`) or Hecke's theta series on all of `ℍ`.

### Closed (27 Nov 2026): `a_p(E_i) = c_p(η(4z)²η(8z)²)` at every prime, with no input

`[Lean]`, standard axioms, no `sorry`, `axiom` or `native_decide`. Five files:

- `CMCurves/JacobiTripleFinite.lean`: **Jacobi's triple product in finite form.** For `Q_M(z) = ∏_{k<M}(1 + x^{2k+1}z)(z + x^{2k+1})`
  over any commutative ring: the functional equation `Q_comp`, the recursion `coeff_rec`, and in a domain the closed
  form `coeff_closed`: `b_j·∏_{k<i}(1 − x^{2(k+1)}) = x^{(j−M−1)²}·∏_{k<i}(1 − x^{2(j+1+k)})`. (An earlier version said that neither
  Mathlib nor TauCeti had the triple product; TauCeti has the analytic identity, see above. This is its finite,
  formal form.)
- `CMCurves/JacobiTripleSpecial.lean`: `gauss_finite` (the value at `z = −1`) and `jacobi_finite` (the derivative at the root
  `z = −x`), exact identities at every `M`.
- `CMCurves/Eta32Series.lean`: `eta32Series = q·P(q⁴)²·P(q⁸)²` with Mathlib's `pentagonalSeries`, and
  `coeff_eta32Series`: **`c(n) = Σ_{4m² + (2m′+1)² = n} (−1)^{m+m′}·m′`**. The eta quotient is a theta series of `ℤ[i]`
  with the weight `m′`: Hecke's theta series, obtained here from products and not from Poisson summation.
- `CMCurves/Modularity32.lean`: `two_squares_unique` (a prime is `A² + 4B²` in one way up to signs),
  `coeff_eta32Series_prime` (`c(p) = −2m₀`), and

  **`frobeniusTrace_curve32_eq_coeff : (curve32 (ZMod p)).frobeniusTrace = coeff p eta32Series`** for every prime `p`.

  At `p = 2` and `p ≡ 3 (mod 4)` both sides are `0`.

The three corners of the triangle at level 32 are now joined in Lean: the curve `y² = x³ − x` (point counts), the
Hecke character of `ℚ(i)` (the Jacobi sum `m₀ + 2ki`, primary), and the eta quotient `η(4z)²η(8z)²` (its
coefficients). The meeting point is the representation `p = m₀² + 4k²` and its uniqueness.

What it gives for BSD: for `E_i` (32a2) the equality of `a_p` with the coefficients of a modular form is a theorem of
the corpus, not a named input. What it does not yet give: `eta32Series` as the `q`-expansion of TauCeti's
`etaQuotientCuspForm` on `Γ₀(32)` (stage 2(a), the pattern of `EtaQuotients/PairForm.lean`), the coefficients at composite
`n` (multiplicativity), and the value `L(E_i, 1)`.

By-products, reusable: Jacobi's `∏(1 − xⁿ)³ = Σ(−1)^m(2m + 1)x^{m(m+1)/2}` in finite form is the identity behind
Ramanujan's proofs of the partition congruences and it writes `Δ = (η³)⁸` as an eight-fold sum; Gauss's
`∏(1 − xⁿ)²/(1 − x^{2n}) = Σ(−1)^m x^{m²}` is the theta function of the lattice `ℤ`.

### Stage 2(a) at level 32, and the statement on the cusp form (27 Nov 2026)

`[Lean]` `CMCurves/Eta32Form.lean`, standard axioms.
- `eta32Form`: **`η(4z)²η(8z)²` is a cusp form of weight 2 on `Γ₁(32)`**, from TauCeti's `etaQuotientCuspForm`. Its
  orders at `c = 1, 2, 4, 8, 16, 32` are `1/32, 1/8, 1/2, 1, 1, 1`.
- `qExpansion_eta32Form_coeff`: its `q`-expansion is `eta32Series` (the pattern of `EtaQuotients/PairForm.lean`).
- **`modularity_curve32`: for every prime `p`, `(qExpansion 1 eta32Form).coeff p = a_p(y² = x³ − x)`.**

This is the modularity of `E_i` (32a2) at every prime, with no named input. In S52 the three-input BSD statement at
11a1 carries `Modularity` as an input that we could not remove; at level 32 the corresponding statement is now a
theorem. Not yet proved: the coefficients at composite `n` (the Hecke relations for `eta32Series`, from the lattice
formula), and the nebentypus of `eta32Form` being trivial on `Γ₀(32)`.

## The Hodge rung on the eta side: Frobenius on `H²(E_i × E_i)` and `η(4z)⁶` (27 Nov 2026)

`[Lean]` `CMCurves/Eta16Series.lean`, `CMCurves/KunnethTrace16.lean`. Standard axioms.

- `coeff_eta16Series`: the coefficients of `η(4z)⁶ = q·P(q⁴)⁶ = q·(P(q⁴)³)²`, from Jacobi's identity squared:
  **`c(n) = Σ_{A² + B² = 2n, A, B odd} (−1)^{(A−1)/2 + (B−1)/2}·((A − 1)/2)·((B − 1)/2)`**.
- `coeff_eta16Series_prime`: at a prime `p = m₀² + 4k²`, **`c(p) = 2(m₀² − 4k²) = π² + π̄²`** with `π = m₀ + 2ki`.
- **`kunnethTrace_eq_eta`: for every odd prime `p`,**

  **`2p + a_p(E_i)² = 3p + χ₋₄(p)·p + c_p(η(4z)⁶)`.**

Reading. The left side is the trace of Frobenius on `H²(E_i × E_i)` (Künneth `[hand]`; the identity itself is a
Lean theorem about point counts and coefficients). The right side has one term for each piece of the Hodge
decomposition of S43:
- `3p`: the classes of `E × 0`, `0 × E` and the diagonal, algebraic over `ℚ`;
- `χ₋₄(p)·p`: the class of the graph of multiplication by `i`, algebraic over `ℚ(i)`;
- `c_p(η(4z)⁶)`: the transcendental lattice `T(E_i × E_i)`, of rank 2 and type `(2, 0) + (0, 2)`.

So the four Hodge classes (the author's base case, "four curves give everything") account for exactly the part of
`H²` whose Frobenius eigenvalues are `±p`, and what is left over is an eta power. In the ladder: `E_i` is
`η(4z)²η(8z)²` (weight 2), and the part of `E_i × E_i` that is not algebraic is `η(4z)⁶` (weight 3). Both come from
the one identity `P³ = Σ(−1)^m(2m + 1)x^{m(m+1)/2}` of Jacobi: once with Gauss's theta function, once squared.
`η(4z)⁶` is the form of the Hecke character `ψ²` of S41/S42 (`psiGauss`, `completedPsiL`, entire with
`Λ(3 − s) = Λ(s)`); the identification of `eta16Series` with S41's `psiCoeff` at all `n` is not yet in Lean (at
primes both are `π² + π̄²`).

This is Tate's conjecture for `E_i × E_i` in its local form, with the eta power as the witness that nothing else
in `H²` has eigenvalue `±p`: the order of the pole of `L(H², s)` at `s = 2` is 3 over `ℚ` and 4 over `ℚ(i)` exactly
because the remaining factor is the `L`-function of a cusp form.

## `τ` modulo 2 (27 Nov 2026)

`[Lean]` `CMCurves/TauModTwo.lean`, standard axioms. Modulo 2, `P(x)² = P(x²)`, so `P(q)²⁴`, `P(q⁴)²P(q⁸)²` and `P(q⁴)⁶`
are all `P(q⁸)³`. Hence **`τ(n) ≡ c_n(η(4z)²η(8z)²) ≡ c_n(η(4z)⁶) (mod 2)` for every `n`**
(`ramanujanTau_modEq_eta32`, `ramanujanTau_modEq_eta16`). The common reduction is `q·P(q⁸)³ = Σ q^{(2m+1)²}`
(Jacobi): `Δ`, the curve `E_i` and the transcendental part of `E_i × E_i` are one theta series modulo 2. It is the
case `p = 2` that S52's `Δ ≡ η(z)ᵃη(pz)ᵃ (mod p)` pattern did not see: at `p = 2` the reduction of `Δ` is also the
reduction of the CM forms of level 32 and 16.

## CS-C4-27: the closing edge at level 27 (closed 27 Nov 2026; first recorded as a wall)

**Target.** `c_p(η(3z)²η(9z)²) = a_p(y² + y = x³)` at every prime. By `gauss27` and `gauss27_unique` this is:
`c(p) ≡ 2 (mod 3)` and `4p = c(p)² + 27d²` for `p ≡ 1 (mod 3)`, and `c(p) = 0` for `p ≡ 2 (mod 3)`.

**Why the level-32 route stops.** At 32 the eta quotient factors as (Gauss's theta) × (Jacobi's), two one-variable
series, each a specialisation of the triple product. At 27, `η(3z)²η(9z)² = b(q³)·c(q³)/3` with the Borweins' cubic
theta functions `b = η(z)³/η(3z)`, `c = 3η(3z)³/η(z)`, and no eta quotient `η(z)^a η(3z)^b` of weight `1/2` is
holomorphic at both cusps. The theta side lives on the hexagonal lattice with a linear weight:
`Σ_{α ≡ 1 (mod 3)} α·q^{N(α)}`.

**What would be needed** (one of):
1. The triple product at a general `z` as an identity of series (`CMCurves/JacobiTripleFinite.lean` has it at every finite level
   for every `z`; the limit was taken only at `z = −1` and at the root), then the quintuple product, then an
   identity between `η(3z)²η(9z)²` and products of one-variable thetas with characters modulo 3 and 12, by
   splitting the hexagonal sum along `m² + mn + n² = (3s² + d²)/4`. `[hand]`, not checked.
2. Hecke's theta series with the harmonic polynomial `α ↦ α` as a modular form on all of `ℍ` (TauCeti has it on the
   imaginary axis), and the line `S₂(Γ₀(27))` (stage 2(b)).

Neither is in the present machinery. The curve side at 27 is complete, so the statement is fixed and checkable by
script (stage 0(a): 429 primes).

**Corrected in the audit of 27 Nov 2026 (`docs/batches/S55-progress.md`, "Audit"): this is not a wall.** Route 1's first step is in TauCeti at our pin: the
triple product at a general `w`, as an identity of convergent series (`TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow`),
and two cubic evaluations of the theta product, `qTheta_mul_tprod_of_sq_add_add_one_eq_zero`
(`θ_q(ω)·P(q) = (1 − ω)·P(q³)` at a primitive cube root of unity `ω`) and `qTheta_pow_three_self_mul`
(`θ_{s³}(s)·P(s³) = P(s)`), both in `Analysis/SpecialFunctions/QPochhammer.lean`. A third route was not considered:
TauCeti's Hecke–Schoeneberg theorem (`ZLattice.thetaFormOfLevel`, `NumberTheory/ModularForms/ThetaSeries/GeneralLevel.lean`)
and the theta series of `A₂` as a form in `M₁(Γ₀(3), χ₋₃)` with coefficients `6Σ_{d∣m} χ₋₃(d)` (`ThetaSeries/A2.lean`)
give forms of weight 2 and level 27 such as `Θ_{A₂}(z)·Θ_{A₂}(9z)` `[hand]`, to be compared with `η(3z)²η(9z)²` by
TauCeti's Sturm bound. Route 2's premise stands: Hecke's twisted theta series is in TauCeti only on the imaginary axis
(`NumberTheory/LFunctions/Grossencharacter/Theta.lean`). So C4 at 27 is open, with library routes to attempt.

### Closed (27 Nov 2026, evening)

`[Lean]`, standard axioms, no named input: `CMCurves/LatticeSeries.lean`, `CMCurves/Level27Series.lean`,
`CMCurves/Modularity27.lean`, `CMCurves/Eta27Form.lean`. `[script]` `scripts/numerics/s54_level27.py`: every identity to
`x⁵⁰⁰`, every map used in the proofs, and `a_p = c_p` at the 78 primes below 400, in exact arithmetic.

**`modularity_curve27`: for every prime `p`, the `p`-th `q`-expansion coefficient of the cusp form `η(3z)²η(9z)²`
of weight 2 on `Γ₁(27)` is the trace of Frobenius of `y² + y = x³` over `𝔽_p`.** No modularity theorem is used.

That `η(3z)²η(9z)²` is the form of this curve, and that it is Hecke's theta series of `ℤ[ω]`, is classical. The
route here is none of the three listed above: it is built from the corpus's finite triple product
(`CMCurves/JacobiTripleSpecial.lean`, `jacobi_finite`), by counting lattice points.

**The objects.** `P = ∏(1 − xⁿ) = Σ_c (−1)^c x^{c(3c−1)/2}` (Euler; Mathlib's `pentagonalSeries`). Four theta series
of the line `ℤ`:

| series | sum | weight on the point |
|---|---|---|
| `φ` | `Σ_{t ∈ ℤ} x^{t²}` | 1 |
| `ψ` | `Σ_{u ∈ ℤ} x^{u(u+1)}` | 1 |
| `A₁` | `Σ_{m ∈ ℤ} (3m + 1) x^{3m² + 2m}` | linear |
| `A₂` | `Σ_{m ∈ ℤ} (6m + 1) x^{3m² + m}` | linear |

**Step 0. Lattice series** (`CMCurves/LatticeSeries.lean`). For an exponent `e` on a lattice with finite fibres and a
weight `w`, `ser e w = Σ_v w(v) X^{e(v)}`. The product of two lattice series is the lattice series of the product
lattice (`ser_mul`: exponents add, weights multiply); `X ↦ X^d` multiplies the exponent by `d` (`expand_ser`). So an
identity between products of theta series is, coefficient by coefficient, an identity between weighted counts of
lattice points on a fibre `{e = N}`, and it is proved by a bijection of fibres or by an involution that reverses
the sign (`finsum_mem_bij`, `finsum_mem_involution`).

**Step 1. Jacobi** (`pentagonalSeries_pow_three`). `P³ = −Σ_{a ∈ ℤ} (−1)^a a x^{a(a−1)/2}`, the limit `M → ∞` of the
corpus's `jacobi_finite` together with Euler's theorem, as for Gauss's identity in `CMCurves/GaussIdentity.lean`. (TauCeti has
the analytic ingredients, the triple product and `hasDerivAt_qTheta_one`: `θ_q′(1) = −P²`.)

**Step 2. `P²·φ = A₂` and `P²·ψ = 2A₁`** (`pent_sq_mul_phi`, `pent_sq_mul_psi`). Multiply Jacobi's series by `φ`:
the result is the theta series of the plane `ℤ²` with exponent `a(a−1)/2 + b²` and weight `(−1)^a a`. On one fibre:

1. write the weight as `a = (a + b) − b`. The part `(−1)^a b` cancels under the reflection `a ↦ 1 − a`, which keeps
   `a(a−1)/2` and flips the sign.
2. sort the points by `a + b (mod 3)`.
   - class 0 is the image of `ℤ²` under `(c, m) ↦ (c − 2m, −m − c)`;
   - class 1 is the image of `ℤ²` under `(c, m) ↦ (2m + 1 − c, m + c)`;
   - both maps carry the exponent `c(3c−1)/2 + 3m² + m` of `P·A₂` to `a(a−1)/2 + b²`, with weights
     `−3m(−1)^c` and `−(3m + 1)(−1)^c`, which add to `−(6m + 1)(−1)^c`;
   - on class 2 the map `(a, b) ↦ ((a + 4b + 1)/3, (2a − b − 1)/3)` is an involution that keeps the exponent and
     `a + b` and changes the parity of `a`: the class sums to zero.

So `J·φ = −P·A₂` with `J = −P³`, and `P` cancels. For `ψ` the exponent is `a(a−1)/2 + b(b+1)`; classes 1 and 2 are
images of `ℤ²` (each with weight `−(3m + 1)(−1)^c`) and class 0 carries the involution
`((a + 4b + 3)/3, (2a − b − 3)/3)`, which gives the factor 2.

With Gauss's products for `φ` and `ψ` these two identities are `η(z)⁵/η(2z)² = Σ (6m + 1) q^{(6m+1)²/24}` and
`η(z)²η(4z)²/η(2z) = Σ (3m + 1) q^{(3m+1)²/3}` (`[script]`), the two classical companions of Jacobi's `η³` in weight
`3/2`, usually obtained from the quintuple product. Here they come from Jacobi's identity alone.

**Step 3. `2·P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)`** (`two_mul_pent_three_sq`). The left side is the theta series of `ℤ²`
with exponent `3·pen(n) + 3·pen(m)` and sign `(−1)^{n+m}`. The points with `n + m` even are `(j + t, j − t)`: the
sublattice of index 2, the square lattice turned by 45°. In these coordinates the exponent is `u(u+1) + 9t²` with
`u = 3j − 1` or `u = −3j`. The points with `n + m` odd are `(i + w + 1, i − w)`, and the exponent is
`2 + s² + 9w(w+1)` with `s = ±(3i + 1)`. The points of the two right-hand lattices that are not reached,
`u ≡ 1` and `s ≡ 0 (mod 3)`, match each other by `(s, w) ↦ (3w + 1, s/3)`. Five bijections.

**Step 4. The form.** Multiplying, `2·P²·P(x³)² = 2·A₁·φ(x⁹) − x²·A₂·ψ(x⁹)` (`pent_sq_mul_pent_three_sq`). With
`x = q³` and the factor `q`, the left side is `2η(3z)²η(9z)²`, and the right side is a difference of two theta
series of the plane with a linear weight (`two_mul_coeff_eta27Series`):

`2c(N) = 2·Σ_{(3n+1)² + 27t² = N} (3n + 1) − Σ_{(6n+1)² + 27(2w+1)² = 4N} (6n + 1)`.

The two sums are the even and the odd part of one sum (`two_mul_coeff_eta27Series_hecke`):

**`2c(N) = Σ A` over the integer pairs `(A, B)` with `A² + 27B² = 4N` and `A ≡ 2 (mod 3)`.**

The numbers `α = (A + B√−27)/2` are exactly the elements of `1 + 3ℤ[ω]` (`α = 1 + 3(x + yω)` has `B = y`,
`A = 2 + 6x − 3y`), with norm `N` and trace `A`. So `η(3z)²η(9z)² = Σ_{α ≡ 1 (mod 3)} α·q^{N(α)}`: Hecke's theta
series of the hexagonal lattice with the weight "the point itself", the series this sheet asked for. It is reached
without the quintuple product and without the modularity of the theta series; the modularity is that of the eta
quotient (`eta27Form`, TauCeti's criterion).

**Step 5. At a prime.** `gauss27_unique`: `4p = A² + 27B²` with `A ≡ 2 (mod 3)` determines `A`. So the fibre is the
two points `(A, ±B)`, `2c(p) = 2A`, and `A = a_p` by `gauss27` (cubic Jacobi sums, `CMCurves/Gauss27.lean`). For
`p ≢ 1 (mod 3)` the fibre is empty and `a_p = 0` (`frobeniusTrace_curve27_of_not_dvd`). Hence
`frobeniusTrace_curve27_eq_coeff`, and `coeff_eta27Series_small`: `c₇ = −1`, `c₁₃ = 5`, `c₁₉ = −7`.

**What it says.** The two tori of the corpus now each have their closing edge, in the same shape:

| torus | curve | eta quotient | lattice sum | `a_p` |
|---|---|---|---|---|
| `ℂ/ℤ[i]` | `y² = x³ − x`, level 32 | `η(4z)²η(8z)²` | over `ℤ[i]`: `p = m² + 4k²`, `m ≡ 2k − 1 (mod 4)` | `−2m` |
| `ℂ/ℤ[ω]` | `y² + y = x³`, level 27 | `η(3z)²η(9z)²` | over `1 + 3ℤ[ω]`: `4p = A² + 27B²`, `A ≡ 2 (mod 3)` | `A` |

In both, the trace of Frobenius at `p` is the trace `α + ᾱ` of a lattice point `α` of norm `p` of the torus's own
lattice (`α = −m + 2ki`, `α = (A + B√−27)/2`), fixed by a congruence, and the cusp form is the theta series of that
lattice with the point as its weight.

**Library record** (27 Nov 2026; TauCeti at `522d48f`, Mathlib at TauCeti's manifest). Listed:
`TauCeti/NumberTheory/ModularForms/{DedekindEta, JacobiTheta, ThetaSeries}`, `TauCeti/Analysis/SpecialFunctions`,
`Mathlib/NumberTheory/ModularForms`, `Mathlib/Combinatorics/Enumerative/Pentagonal`. Searched in both libraries:
`quintuple` (three files, none the quintuple product identity), the Euler product to the power 3,
`pentagonalSeries` (Mathlib's two Pentagonal files only), `(6 * n + 1) *` and `(3 * n + 1) *`, `Gamma1 27` and
`Gamma0 27`. Found and cited above: the triple product, `hasDerivAt_qTheta_one`, `Θ_{A₂}` (`ThetaSeries/A2.lean`).
Not found by these searches: Jacobi's identity for `P³` as a stated theorem, the two weight-`3/2` identities, the
form `η(3z)²η(9z)²`.

**Re-checked with `octo`** (27 Nov 2026, night; database: Mathlib `v4.37.0-rc1`,
324594 declarations; TauCeti is not in the database). Queries: Jacobi's identity for the cube of the Euler product;
quintuple product identity; `η(z)⁵/η(2z)²` as a theta series; the `q`-expansion of the hexagonal theta series;
representations by `x² + xy + y²`. Nearest hits: `jacobiTheta`, `eulerFunction`, `ModularForm.eta`,
`ModularForm.discriminant_eq_q_prod`, none of them the identities. Exact-term greps of those names and of
`cube`/`pow_three` next to `eta`/`eulerFunction`/`tprod_one_sub` in TauCeti: no statement of them either. The record
above stands.

## The Hodge rung at `ρ`: Frobenius on `H²(E_ρ × E_ρ)` and `η(3z)²η(9z)²·Θ_hex(3z)` (27 Nov 2026, evening)

`[Lean]`, standard axioms, no named input: `CMCurves/KunnethTrace27.lean`. `[script]` `scripts/numerics/s54_level27.py`, checks
(W) and (7).

**`kunnethTrace_curve27`: for `E_ρ : y² + y = x³` and every prime `p ≠ 3`,
`2p + a_p² = 3p + (p/3)·p + c_p(F)`, with `F = η(3z)²η(9z)²·Θ_hex(3z)`.**

Here `Θ_hex(x) = Σ_{β ∈ ℤ[ω]} x^{N(β)} = 1 + 6x + 6x³ + 6x⁴ + 12x⁷ + …` is the theta series of the hexagonal
lattice (`thetaHex`; `coeff_thetaHex`: its `N`-th coefficient counts the pairs `X² + 3Y² = 4N`), and `(p/3)` is the
Legendre symbol, the character `χ₋₃`.

- **The left side** is the trace of Frobenius on `H²(E_ρ × E_ρ)` (Künneth, `[hand]`).
- **On the right**, `3p` is the three Hodge classes over `ℚ` (`E × 0`, `0 × E`, `Δ`), `(p/3)·p` is the fourth (the
  graph of multiplication by `ω`, defined over `ℚ(ω)`), and `c_p(F)` is the transcendental part.
- **The form.** `F = q + 4q⁴ − 13q⁷ − q¹³ + 16q¹⁶ + 11q¹⁹ + …` has weight 3. Its coefficients
  (`four_mul_coeff_eta27HexSeries`): **`4c_F(N) = Σ (A² − 27B²)` over `A² + 27B² = 4N`, `A ≡ 2 (mod 3)`**. These are
  the same lattice points `α = (A + B√−27)/2 ∈ 1 + 3ℤ[ω]` as for the curve, now with the weight `α²`:
  `F = Σ_{α ≡ 1 (mod 3)} α²·q^{N(α)}`, against `η(3z)²η(9z)² = Σ α·q^{N(α)}`.
- **At a prime** `4p = a² + 27d²`: `c_F(p) = a² − 2p = π² + π̄²` (`coeff_eta27HexSeries_prime`), and `c_F(p) = 0` for
  `p ≡ 2 (mod 3)`.

**How it is proved.** No new identity is needed beyond `P²φ = A₂` and `P²ψ = 2A₁`:

1. `Θ_hex = φ·φ(x³) + x·ψ·ψ(x³)`: the points `(X + Y√−3)/2` of `ℤ[ω]` with `X, Y` both even, and both odd.
2. Multiply by `P²P(x³)²` and use the two identities in each variable:
   `F = q·A₂(q³)·A₂(q⁹) + 4q⁴·A₁(q³)·A₁(q⁹)` (`eta27HexSeries_eq`). Each term is a theta series of the plane whose
   weight is a product of two linear forms, `(6m + 1)(6n + 1)` and `(3m + 1)(3n + 1)`.
3. The change of basis `(A, B) = (3m + 9n + 2, m − n)`, respectively `(−3m − 9n − 4, n − m)`, carries the two
   planes onto the two classes of the fibre `A² + 27B² = 4N`, `A ≡ 2 (mod 3)`, and the weights to
   `(A + 9B)(A − 3B)/4`. The cross term `AB` cancels under `B ↦ −B`.

**The same shape at `i`** (`eta16Series_eq_eta32Series_mul`): `η(4z)⁶ = η(4z)²η(8z)²·θ(4z)²`, with
`θ(x)² = Σ_{(m,n) ∈ ℤ²} (−1)^{m+n} x^{m²+n²}` the signed theta series of `ℤ[i]` (Gauss's identity). So at both
tori:

| torus | curve (weight 2) | lattice theta (weight 1) | `H²` transcendental part (weight 3) |
|---|---|---|---|
| `ℂ/ℤ[i]` | `η(4z)²η(8z)²` | `θ(4z)²`, signed, over `ℤ[i]` | `η(4z)⁶` |
| `ℂ/ℤ[ω]` | `η(3z)²η(9z)²` | `Θ_hex(3z)`, over `ℤ[ω]` | `η(3z)²η(9z)²·Θ_hex(3z)` |

**The transcendental lattice of `E × E` is the form of the curve multiplied by the theta series of the lattice of
the curve.** In lattice points, at `ρ`: the curve is `Σ α·q^{N(α)}` and the surface is `Σ α²·q^{N(α)}`, both over
`α ∈ 1 + 3ℤ[ω]`, and the factor between them is `Θ_hex(3z) = Σ q^{N(γ)}` over `γ ∈ √−3·ℤ[ω]`. The weights `1, α, α²`
are the harmonic polynomials of degree 0, 1, 2 on the plane. This is the split
of 25 Nov on the form side: the Hodge classes are the terms `3p + χ(p)·p` (Eisenstein, poles), and what is not
algebraic is the theta series with the weight `α²`.

**`F` is a cusp form** (27 Nov 2026, night; `CMCurves/KunnethTrace27Form.lean`, `[Lean]`, standard axioms). `eta27HexForm`, the
cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)` of weight 3 on `Γ₁(27)`, is built from three library pieces: TauCeti's theta form
of the root lattice `A₂` (Hecke–Schoeneberg, `ThetaSeries/A2.lean`), TauCeti's level-raising operator
(`ModularForm.levelRaise`, `Degeneracy.lean`) and Mathlib's `CuspForm.mulModularForm`. Our part is the comparison
`repNumber_A2`: the number of vectors of norm `2m` in `A₂` is the number of pairs `X² + 3Y² = 4m`, by the change of
basis `(u, v) ↦ (2u − v, v)` from the simple roots. Hence `qExpansion_thetaA2_coeff` (the `q`-expansion of `Θ_{A₂}` is
`thetaHex`), `qExpansion_eta27HexForm_coeff` (that of the cusp form is `eta27HexSeries`) and
**`kunnethTrace_curve27_form`: for every prime `p ≠ 3`, `2p + a_p² = 3p + (p/3)·p + c_p(η(3z)²η(9z)²·Θ_{A₂}(3z))`**, the
coefficient being that of the cusp form.

Also `coeff_thetaHex_eq_divisor_sum`: for `m ≥ 1` the `m`-th coefficient of `Θ_hex` is `6·Σ_{d ∣ m} (−3/d)`, the
coefficients of `6·ζ(s)L(s, χ₋₃)`. This uses TauCeti's count for `A₂` (a Sturm-bound comparison with an Eisenstein
series), not a bijection of ours. The proof by our own method is `card_hex`, in the section below.

**Not done.** The character of the form (`χ₋₃` on `Γ₀(27)`) is not stated; it is a cusp form on `Γ₁(27)`. No cycle
class map; the Künneth step is `[hand]`.

## The hexagonal count by the pentagonal numbers (27 Nov 2026, night; at the author's direction: prove the hexagonal count by the corpus's own bijections)

`[Lean]`, standard axioms, no named input, no modular form: `LatticeCounts/HexagonalCount.lean`, `LatticeCounts/LambertChi3.lean`. `[script]`
`scripts/numerics/s56_hex_count.py`. This is S56 direction 4.

**`card_hex`: for `N ≥ 1`, the number of pairs `(X, Y)` with `X² + 3Y² = 4N`, that is the number of points of norm `N`
of the hexagonal lattice `ℤ[ω]`, is `6·Σ_{d ∣ N} χ₋₃(d)`.** As series, `thetaHex_eq`: **`Θ_hex = 1 + 6L`** with
`L = Σ_N (Σ_{d ∣ N} χ₋₃(d)) x^N` the Lambert series of `χ₋₃`, the coefficients of `ζ(s)·L(s, χ₋₃) = ζ_{ℚ(ω)}(s)`.

The count is classical (the class number one of `ℤ[ω]`). The proof here uses neither the arithmetic of `ℤ[ω]` nor a
Sturm bound: the lattice and the divisor sum are each compared with one series on the pentagonal numbers,
`D = Σ_k (−1)^k k x^{k(3k−1)/2}`.

1. **`P·Θ_hex = P − 6D = Σ_k (−1)^k (1 − 6k) x^{k(3k−1)/2}`** (`pent_mul_thetaHex`). Lattice points. Multiply by `P`:
   the left side is `A₂·φ(x³) + 2x·A₁·ψ(x³)` (by `P²φ = A₂`, `P²ψ = 2A₁`), two planes with a linear weight; the
   right side is the plane `(c, k)` with exponent `pen c + pen k` and weight `(−1)^{c+k}(1 − 6k)`. The part
   `3(c − k)` of the weight cancels under `c ↔ k`; the points with `c + k` even and odd are the two planes on the
   left turned by 45°. Cancel `P`.
2. **`P·L = −D`** (`pent_mul_lamHex`). Euler's product with a marker `z`,
   `∏(1 − z x^{3n−2})(1 − z⁻¹ x^{3n−1})(1 − x^{3n}) = Σ_k (−1)^k z^k x^{k(3k−1)/2}`, has logarithmic derivative `−L` in
   `z` at `z = 1` on the left and `Σ (−1)^k k x^{pen k}` over `P` on the right. This is done on the corpus's finite
   triple product `Q_M` (`CMCurves/JacobiTripleFinite.lean`), which is a polynomial in `z`: the product rule (`logDeriv_Q`) gives
   the truncated Lambert series, the closed form of the coefficients (`coeff_mul_E`) gives the two sums
   (`lambert_finite`), and `M → ∞` is taken coefficient by coefficient. No analysis.
3. `P·(Θ_hex − 1 − 6L) = 0`, and `P ≠ 0`.

**Reading.** The weight-1 rung of the ladder at `ρ` is Dedekind's zeta function of `ℚ(ω)`, now by the same lattice
method as the weight-2 and weight-3 rungs: `1 ↦ ζ_{ℚ(ω)}`, `α ↦` the curve, `α² ↦` the surface. The pentagonal
numbers (Euler's `η`) are the common ground on which the lattice and the divisors are compared. `χ₋₃` is the Lean
function `chi3`, identified with `kroneckerSym (−3)` in `LatticeCounts/HexagonalKronecker.lean` (next section).

## The count at `i`: sums of two squares, and the Kronecker symbol at `ρ` (27 Nov 2026, late night; at the author's direction: link in `kroneckerSym`, then the count at `i`)

`[Lean]`, standard axioms, no named input: `LatticeCounts/HexagonalKronecker.lean`, `LatticeCounts/LambertChi4.lean`,
`LatticeCounts/TwoSquares.lean`. `[script]` `scripts/numerics/s56_hex_count.py`, checks (4)–(9).

**The Kronecker symbol.** `chi3_eq_kroneckerSym`: the function `chi3` is TauCeti's `kroneckerSym (−3)` on `ℕ`
(periodicity `kroneckerSym_mod_right`, then the three residues). So `card_hex_kronecker`:
`#{X² + 3Y² = 4N} = 6·Σ_{d ∣ N} (−3/d)`, the statement TauCeti reaches by a Sturm bound
(`coeff_thetaHex_eq_divisor_sum`), now also by the pentagonal numbers.

**`card_two_squares`: for `N ≥ 1`, the number of `(a, b) ∈ ℤ²` with `a² + b² = N` is `4·Σ_{d ∣ N} χ₋₄(d)`** (Jacobi's
two-square theorem); `card_two_squares_chi` with Mathlib's `ZMod.χ₄`. As series, `phi_sq_eq`: **`φ² = 1 + 4L₄`**,
the theta series of `ℤ[i]` against the Lambert series of `χ₋₄`: the coefficients of `ζ_{ℚ(i)}(s) = ζ(s)L(s, χ₋₄)`.

The common ground is `T = Σ_k (−1)^k x^{k(2k−1)} = ∏(1 − x^{2n−1})(1 − x^{4n})`, with `D₄ = Σ_k (−1)^k k x^{k(2k−1)}`:

1. **Divisor side**, `gaussT_mul_lamGauss`: `T·L₄ = −D₄`. The same `z`-derivative of the finite triple product as at
   `ρ`, at `y = X²`, `z = −X` (at `ρ`: `y = X³`). The same evaluation without the derivative gives
   `gaussT_mul_expand`: `T·P(x²) = P(x⁴)·P(x)`.
2. **Lattice side**, `gaussT_mul_phi_sq`: `T·φ² = P(−x)³`, and `pent_neg_cube`: `P(−x)³ = T − 4D₄` (Jacobi's identity
   at `−x`, re-indexed by `a = 2k` and `a = 1 − 2k`).
3. Cancel `T`.

**Where `i` differs from `ρ`.** At `ρ` the lattice side was a bijection of planes: the forms `pen c + pen k` and
`3m² + m + 3t²` are the same plane turned by 45°. At `i` the corresponding planes (`k(2k−1) + pen c` against
`2·pen e + 2·pen f`) have different discriminants, `−12` and `−16`, so no linear map matches them; the identity
holds through cancellation of signs. The proof goes through products instead:

- `pent_sq_eq` (Gauss, `P² = P(x²)·θ`) at `x` and at `−x`: `P(−x)² = P(x²)·φ`;
- `thetaS_mul_phi`: `θ·φ = θ(x²)²`. This one is a plane bijection: the points `(m, n)` with `m + n` even are the
  plane turned by 45°, the others cancel under `m ↔ n`;
- hence `(P(−x)·P(x)·P(x⁴))² = (P(x²)³)²`, and `pentNeg_mul`: `P(−x)·P(x)·P(x⁴) = P(x²)³` by the constant term;
- with `T·P(x²) = P(x⁴)·P(x)`: `T·φ²·P(x²)³ = P(−x)³·P(x²)³`.

**The weight-1 rung at both tori**, by one method:

| torus | lattice count | Lean | common ground |
|---|---|---|---|
| `ℂ/ℤ[ω]` | `6·Σ_{d ∣ N} χ₋₃(d)` | `card_hex`, `card_hex_kronecker` | `P`, `D = Σ (−1)^k k x^{k(3k−1)/2}` |
| `ℂ/ℤ[i]` | `4·Σ_{d ∣ N} χ₋₄(d)` | `card_two_squares`, `card_two_squares_chi` | `T`, `D₄ = Σ (−1)^k k x^{k(2k−1)}` |

The factors `6` and `4` are the numbers of units of the two rings. In both, the count of the torus's lattice is the
Dirichlet convolution `1 * χ`, the coefficients of the Dedekind zeta function of the field.

**Library record** (27 Nov 2026). `octo` (Mathlib): "number of representations as a sum of two squares…" returns
`Nat.eq_sq_add_sq_iff` (which numbers are sums of two squares), not the count. Exact-term greps in Mathlib and
TauCeti for `two.square theorem`, `χ₄ d`, and `card`/`ncard`/`representationNumber` next to `sq_add_sq` or
`two_squares`: one file, `ClassFieldTheory/Global/Cyclotomic/Gaussian/Norm.lean`, which cites the rational two-square
theorem as a criterion. The count `r₂(N) = 4Σχ₋₄(d)` was not found by these searches.

## Where S54 stands (27 Nov 2026, end of the day)

| piece | status |
|---|---|
| K1 Kronecker's limit formula at `s = 1` | done `[Lean]` |
| R1, R2 (mod 12) Rademacher's `Φ` | done `[Lean]`; `Ψ` class function `[script]` |
| C3 at 27: `a_p` by cubic Jacobi sums, Gauss's form | done `[Lean]` |
| C3 at 32: `a_p` by quartic Jacobi sums, Gauss's form | done `[Lean]` |
| C2(a), C4 at 32: `η(4z)²η(8z)²` cusp form, `a_p = c_p` at every prime | done `[Lean]` (`modularity_curve32`) |
| C6: Frobenius on `H²(E_i × E_i)`, with `η(4z)⁶` | done `[Lean]` (`kunnethTrace_eq_eta`) |
| C6 at 27: Frobenius on `H²(E_ρ × E_ρ)`, with the cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)` | done `[Lean]` (`kunnethTrace_curve27_form`) |
| `τ` modulo 2 against both forms | done `[Lean]` |
| C2(a), C4 at 27: `η(3z)²η(9z)²` cusp form, `a_p = c_p` at every prime | done `[Lean]` (`modularity_curve27`; CS-C4-27 closed 27 Nov 2026, first recorded as a wall) |
| C1, C2(b), C2(c) | not started (small) |
| T1, T2 (three tori at `−23`), K2, K3, R3 | not started |
| package (S54-PACKAGE, DICTIONARY §14, ROADMAP row) | not written |

## The Siegel–eta sheet, and one level up (27 Nov 2026, at the author's direction)

### Proved today `[Lean]`, standard axioms

- `CMCurves/GaussIdentity.lean`, **`pent_sq_eq`: `P(x)² = P(x²)·Σ_{m ∈ ℤ}(−1)^m x^{m²}`** as an identity of power series (the
  limit of `gauss_finite`). In eta terms: `η(τ)²/η(2τ)` is the theta series of the lattice `ℤ` with the sign
  `(−1)^m`, i.e. the theta series of `ℤ` at `τ + 1`.
- `eta32Series_eq_theta`: **`η(4z)²η(8z)² = η(8z)³·θ(4z)`**, the product of the theta series of `ℤ` with a linear
  weight (Jacobi) and the signed theta series of `ℤ` (Gauss). So the form of the curve `E_i` is a weighted theta
  series of `ℤ ⊕ ℤ`, the Gaussian integers, and it is a product because the lattice is an orthogonal sum. That is the
  product rule `Θ_{L ⊕ M} = Θ_L·Θ_M` of `Siegel/Theta.lean` (`siegelTheta_orthSum`), with a weight on one summand.
- `KroneckerLimit/AtI.lean`, Kronecker's limit formula at the CM point `i`, where the corpus has
  `E*(i, s) = 4ζ(s)L(s, χ₋₄)` (`Zeros/TwoSquares.lean`):
  - **`LFunction_chiFour_one`: `L(1, χ₋₄) = π/4`.** The pole of the Epstein zeta of a torus has residue `π` for every
    torus; for the square torus it is `4L(1, χ₋₄)`. This is the class number formula of `ℚ(i)`, read off the torus.
    The value itself is in TauCeti at our pin (`DirichletCharacter.LFunction_one_eq_pi_div_four`, from the cotangent
    formula, `DirichletCharacter/LFunction/Cotangent.lean`; also `LFunction_one_eq_pi_div_three_mul_sqrt_three` for
    `χ₋₃`). Ours is a second proof, from the torus. Not cited when written; added in the audit of 27 Nov 2026.
  - **`kronecker_at_I`: `2π(γ − log 2 − log|η(i)|²) = πγ + 4L′(1, χ₋₄)`.** The value of eta at the point `i` is the
    derivative of the Dirichlet `L`-function at `1` (K3 of the plan, at `i`, now in Lean and not only by script).
  - `laurent_of_mul_zeta`: the general step (`F = A·ζ`, limit `K` ⟹ `A(1) = π`, `K = γA(1) + A′(1)`).
- `KroneckerLimit/AtRho.lean`, the same at `ρ`, the knot of the June figures, with the corpus's
  `E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)` (`Zeros/EisensteinLattice.lean`):
  - **`LFunction_chiThree_one`: `3√3·L(1, χ₋₃) = π`**, the class number formula of `ℚ(ρ)`.
  - **`kronecker_at_rho`: `2π(γ − log 2 − log(√(√3/2)·|η(ρ)|²)) = πγ + π log(√3/2) + 3√3·L′(1, χ₋₃)`.**
  So at both knots, `i` and `ρ`, the value of eta is the derivative of the Dirichlet `L`-function of the torus's
  field. For the author's question on the Eisenstein integers: on the torus `ℂ/ℤ[ρ]` eta is tied to `L(s, χ₋₃)`
  exactly as on `ℂ/ℤ[i]` it is tied to `L(s, χ₋₄)`. The eta quotient of the curve at `ρ` is now done as well
  (`modularity_curve27`, CS-C4-27).

### The sheet (objects, what joins them, what is missing)

**The knots.** The June figures 01 and 02 show `E₄ = Θ_{E₈}` on the half-plane and, under the Cayley transform, on
the disc; the caption marks its one zero at `ρ` `[June caption, checked]`. The images of `ρ` under the modular group
are the "knots". `ρ` is the torus `ℂ/ℤ[ρ]`, the curve `y² + y = x³` of level 27. The other form of level 1, `E₆`,
has its zero at `i` (TauCeti `E₆_I`, with `E₄_ρ` and both orders of vanishing, in
`Analysis/Complex/ModularForms/LevelOne/JInputs.lean`; first marked `[memory]`), the torus `ℂ/ℤ[i]`, the curve `E_i`
of level 32. So the two knots of the level-1
picture are the two curves of the CM triangle.

**Interior and boundary.** An eta quotient has no zero in the half-plane (`etaQuotient_ne_zero`, TauCeti; used in
S52): all its zeros are at the cusps, the boundary circle of the disc. `E₄` and `E₆` have their zeros inside, at the
knots. The bridge is `Δ = η²⁴ = (E₄³ − E₆²)/1728`: the interior zeros cancel. Both are in Mathlib: `Δ = η²⁴` is the
definition of `ModularForm.discriminant` (`NumberTheory/ModularForms/Discriminant.lean`), and
`ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq` (`LevelOne/GradedRing.lean`); TauCeti has the `q`-expansion form
(`LevelOne/QExpansion.lean`). First marked "`[memory; to be located in Mathlib]`"; corrected in
the audit of 27 Nov 2026 (`docs/batches/S55-progress.md`, "Audit").

**What is fed to the Siegel form.** `Siegel/Theta.lean` has `Θ_{L ⊕ M} = Θ_L·Θ_M` and the block formula. S52 has
the cusp forms of degree 2 on the diagonal (zero below weight 12, a multiple of `Δ ⊗ Δ` at 12). With `pent_sq_eq`
the theta series of `ℤ` is an eta quotient, so for a lattice built from copies of `ℤ` the input of the Siegel theta
series is a product of eta quotients.

**Missing** (each a definite next step):
1. `pent_sq_eq` as an identity of functions on the half-plane: `siegelTheta` of the lattice `ℤ` in degree 1 at
   `2τ + 1` equals `η(τ)²/η(2τ)` (the series is done; the `Rep` step and the lattice `ℤ` as a `Submodule` are not).
2. The unsigned theta `Σ q^{m²} = η(2τ)⁵/(η(τ)²η(4τ)²)` `[memory]`.
3. Jacobi's identity as a series identity (`P³`), the limit of `jacobi_finite`. At present it is used through
   congruences only. (TauCeti has the analytic triple product and `hasDerivAt_qTheta_one`, from which it follows.)
4. A route for `E₈`: its theta series `E₄` is not an eta quotient (it has an interior zero). It must go through `Δ`.
5. `eta32Form` and `η(4z)⁶` against the degree-2 diagonal theorem.

### Wallis, Basel and the `1/24` (answer to the author's question)

In Mathlib: Wallis `Real.tendsto_prod_pi_div_two` (`Analysis/Real/Pi/Wallis.lean`), Basel `hasSum_zeta_two`
(`NumberTheory/ZetaValues.lean`), the sine product `Complex.tendsto_euler_sin_prod`
(`Analysis/SpecialFunctions/Trigonometric/EulerSineProd.lean`); the triple product is TauCeti's. First written as
`[memory]`; sources added in the audit of 27 Nov 2026.

Wallis: `π/2 = ∏ 4n²/(4n² − 1)`. Basel: `ζ(2) = π²/6`. Both are Euler's product `sin(πx) = πx·∏(1 − x²/n²)`: Wallis
is its value at `x = 1/2`, Basel is its `x²` coefficient. Jacobi's triple product is the `q`-version of the same
product. In our proof of Kronecker's formula `[Lean]`: the row `c = 0` of the torus contributes `2y·ζ(2) = π²y/3`,
which is exactly `−4π log|q^{1/24}|`, the leading factor of eta; the rows `c ≥ 1` were summed by the cotangent
series, the logarithmic derivative of the sine product. So Basel's `π²/6` is the `1/24` of eta, and the sine product
is what turns each row of the torus into a factor `(1 − qⁿ)`.

## Bulk and boundary (27 Nov 2026, at the author's direction; the map above is agreed)

"Bulk" is the upper half-plane (the inside of the disc), "boundary" is the cusps (the circle). The words are a
parallel with physics.

### A zero leaving through the cusp `[script]`

`scripts/numerics/s54_bulk_boundary.py` (mpmath, asserting; figure `docs/figures/s54_bulk_boundary.svg`). The family
`F_λ = E₄³ − λE₆²` of weight 12:
- `λ = 0`: `E₄³`, a triple zero at the knot `ρ`, order 0 at the cusp;
- `0 < λ < 1`: one simple zero on the line `Re τ = 1/2`, at the point with `j = 1728λ/(λ − 1)`. It climbs from `ρ`
  towards the cusp as `λ` grows (`Im τ` = 0.94, 1.24, 1.54, 2.29 at `λ` = 0.01, 0.5, 0.9, 0.999);
- `λ = 1`: `1728Δ = 1728η²⁴`. No zero inside; order 1 at the cusp.

The valence formula as a contour integral, checked at `λ = 0.5, 0.9, 1`: around the fundamental domain
`(1/2πi)∮F′/F` splits as (two arcs) + (two sides) + (top edge). The arcs always give `k/12 = 1`, the sides cancel,
and the top edge gives `−(order at the cusp)`. So **(zeros in the bulk) + (order at the cusp) = 1** throughout, and
at `λ = 1` the whole weight has moved to the boundary. An eta quotient is a form with everything on the boundary.

The valence formula is in TauCeti at our pin: `TauCeti.ModularForm.valence_formula` and `valence_formula_weighted`
(`NumberTheory/ModularForms/LevelOne/ValenceFormula.lean`, proved by the contour around the fundamental domain in
`LevelOne/FundamentalDomainBoundary/`), and at every finite-index level through the norm map
(`NumberTheory/ModularForms/Norm/Valence.lean`). It was first written here that it was not in Mathlib or TauCeti under that name.
That was wrong: the file is named for it, and the directory had not been listed. Corrected in the audit of 27 Nov 2026 (`docs/batches/S55-progress.md`, "Audit").
The law (zeros in the bulk) + (order at the cusp) = `k/12` is now proved on the line in Lean:
`EisensteinLine/Valence.lean` (`bulk_add_boundary_lineForm`, `bulk_lineForm_of_ne_one`, `bulk_lineForm_one`).

### The two contour integrals, and where each already sits in the corpus

1. *Around the fundamental domain* (`f′/f`): the valence formula, a conservation law between bulk and boundary.
2. *From cusp to cusp*: for eta, the integral of `η′/η` gives Dedekind's sums, i.e. Rademacher's `Φ`
   (`EtaQuotients/RademacherPhi.lean`, `[Lean]`: integrality and the law modulo 12). For a cusp form `f`, the integral from `0`
   to `∞` is `L(f, 1)`: the central value of BSD is a boundary-to-boundary integral, the modular symbols of S51 and
   S52 (`[Lean]` at levels 37 and 389: `L(f, 1) = 0`).

### Torsion read from the boundary `[script]`, with the Lean results it matches

`scripts/numerics/s54_cusp_torsion.py` (exact integers, asserting). A weight-0 eta quotient on `X₀(N)` has all its
zeros and poles at the cusps, so its divisor is a relation between cusps. The quotient of the degree-0 divisors on
the cusp classes by these relations:

| `N` | cusps | group cut out by eta quotients | the curve | its rational torsion |
|---|---|---|---|---|
| 11 | 2 | `ℤ/5`, from `(η(z)/η(11z))¹²`, divisor `5(0) − 5(∞)` | 11a1 `= X₀(11)` | `ℤ/5` `[Lean]` S48 5(a), 7(b), 12(b) |
| 23 | 2 | `ℤ/11` | `J₀(23)`, genus 2 | cusp class of order 11 `[script]` S48 stage 10 |
| 27 | 6 | `ℤ/3` | `X₀(27)` (27a1 `[memory]`); ours, 27a3 `y² + y = x³` | 3 rational points on 27a3 `[Lean]` S52 `Rank27` |
| 32 | 8 | `ℤ/4` | `X₀(32)` (32a1 `[memory]`); ours, 32a2 `y² = x³ − x` | `ℤ/2 × ℤ/2` on 32a2 `[memory]`: order 4 |

At 11 and 23 the script reproduces S48 (asserted). TauCeti has Mazur's index at prime level,
`TauCeti.cuspidalIndex P = (P − 1)/gcd(P − 1, 12)` (`NumberTheory/ModularForms/EisensteinIdeal/CuspidalIndex.lean`;
5 at 11, 11 at 23), with Mazur's theorem that it is the order of the cusp class named in its header and not proved.
The rows at 11 and 23 agree with it (cited in the audit of 27 Nov 2026). At 27 and 32 the group has the order of the rational torsion of
our curve. At 32 the group is `ℤ/4` and the torsion of 32a2 is `ℤ/2 × ℤ/2`: `X₀(32)` and 32a2 are isogenous, not
equal `[memory]`, and an isogeny preserves the `L`-function but not the torsion group.

**Reading** (a proposal; `[hand]` where not marked). On these curves the rational torsion is exactly what is
visible from the boundary: relations between cusps, each one an eta quotient. Points of infinite order come from
the bulk: S48's Heegner points are the images of CM points, the knots, and they have infinite order on the twists
(`[Lean]` S48 stage 1; Gross–Zagier `[script]` stage 8). So in the BSD formula the torsion term is a boundary
quantity and the rank and regulator are bulk quantities, and the central value `L(f, 1)` is the cusp-to-cusp
integral that links them. This is the same split as the map above: boundary = cusp part = eta quotients; bulk
knots = CM points = Eisenstein side.

### Next (not started; the order is to be decided by the author)

1. In Lean, the cusp relation at 27 and 32 in the style of S48 7(b): e.g. at 32, `η(z)⁴η(4z)²/η(2z)⁶` has orders
   `2, −2` at the cusp classes `1, 2` and `0` elsewhere `[script]`.
2. The valence formula for level 1 in Lean (construction sheet first; contour integration is the cost).
3. K2: `ζ_K` as the sum of the Epstein zetas of the class tori, with eta at each torus (the author's remark that this,
   taken together with the eta quotients, underlies the arguments about zeta); at one class it is done
   (`LFunction_chiFour_one`, `kronecker_at_I`, `kronecker_at_rho`).
4. How the torsion moves when the bulk is changed (the author's question of 27 Nov): not addressed yet.
