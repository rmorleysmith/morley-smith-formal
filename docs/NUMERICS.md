# Numerical checks

Computations that are **not proofs**. They are here to check formulas before formalising them
and to answer "what does it give numerically". Scripts are in `scripts/numerics/` (plain Python;
`ramanujan_L.py` needs `mpmath`).

## Ramanujan's `L`-function `L(Δ, s) = ∑ τ(n) n^{−s}` (`ramanujan_L.py`, 18 Nov 2026)

Method: `Λ(s) = (2π)^{−s} Γ(s) L(Δ, s) = ∑ τ(n) [(2πn)^{−s} Γ(s, 2πn) + (2πn)^{s−12} Γ(12 − s, 2πn)]`
(split the Mellin integral of `Δ(it)` at `t = 1` and use `Δ(i/t) = t¹² Δ(it)`), 40 terms, 40 digits.
Check: the direct Dirichlet series at `s = 12` agrees to 16 digits.

| `s` | `L(Δ, s)` |
|---|---|
| 1 | 0.037441281268515542 |
| 2 | 0.146374542091265989 |
| 3 | 0.315241565880993084 |
| 4 | 0.501617647510902215 |
| 5 | 0.666709188434003644 |
| 6 (centre) | 0.792122838646030569 |
| 7 | 0.877354125388660916 |
| 8 | 0.930707030298126094 |
| 9 | 0.962126459694425863 |
| 10 | 0.979809088251220516 |
| 11 | 0.989432913100337600 |
| 12 | 0.994543692918443749 |

Zeros `6 + iγ` on the critical line, `γ < 40`:
9.22237939992, 13.9075498614, 17.4427769782, 19.656513142, 22.3361036372, 25.2746365481,
26.8043911584, 28.8316826242, 31.1782094984, 32.7748753822, 35.1969958412, 36.7414629767,
37.7539159756.

Periods `r_n = ∫₀^∞ Δ(it) tⁿ dt = n! (2π)^{−n−1} L(Δ, n + 1)`, `0 ≤ n ≤ 10`; `r_n = r_{10−n}`.
To 40 digits:

- even: `r₀ : r₂ : r₄ = 1620/691 : 1 : 9/14`;
- odd: `r₁ : r₃ : r₅ = 1 : 25/48 : 5/12`.

Multiplying by the binomial coefficients `C(10, n)`: even `36/691 : 1 : 3`, odd `4 : 25 : 42`.
These are the coefficients of the classical period polynomials of `Δ`,

- `r⁺ ∝ (36/691)(X¹⁰ − Y¹⁰) − X²Y²(X² − Y²)³`,
- `r⁻ ∝ 4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹`.

So `L(Δ, s)` at `s = 1, …, 11` is two real numbers (`r₁ = 0.00370771046494806529…` and
`r₂ = 0.00254175605419664343…`) times rational numbers, and the prime `691` appears in the even
ones. The rationality of these ratios is Manin's theorem. Proved in `Cohomology/DeltaLValues.lean`
(18 Nov 2026): the ratios among `s = 2, 4, 6, 8, 10` and among `s = 3, 5, 7, 9`. Not proved: the
ratio `1620/691` involving `s = 1, 11`.

## The pairing (`pairing_check.py`, `delta_pairing.py`, 18 Nov 2026)

Exact rational arithmetic, `w = 2, 4, 10, 12, 16, 22`: the invariant pairing is `SL₂`-invariant
and symmetric, `⟨P∣M, Q⟩ = ⟨P, Q∣adj M⟩`, the bracket `{P, Q} = ⟨P∣T − P∣T⁻¹, Q⟩` is antisymmetric
on `W_w` with radical exactly the line of `X^w − Y^w` (rank of the form: 0, 0, 2, 0, 2, 4).

For `w = 10`: `P⁺ = X²Y²(X² − Y²)³` and `P⁻ = 4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹` are integral
period polynomials, and `{P⁺, P⁻} = −6`, `{P⁺, P⁺} = {P⁻, P⁻} = 0`. `lattice_basis.py`: the `3 × 3` minors of
`[P⁺, P⁻, X¹⁰ − Y¹⁰]` have gcd 1, so the three are a `ℤ`-basis of `W₁₀(ℤ)` and the Gram matrix of
the bracket on `L₁₀` is `[[0, −6], [6, 0]]` (determinant 36). `delta_linear_powers.py`: `43545600 P⁻`
as an integer combination of tenth powers of linear forms, used in `Cohomology/DeltaLattice.lean`
(where `{P⁺, 43545600 P⁻} = −261273600` is proved).

## Hecke self-adjointness of the bracket (`hecke_adjoint.py`, 18 Nov 2026)

Popa–Zagier's explicit element `T̃_n` (their eq. (15), implemented from TauCeti's
`PopaZagier.weight`), acting on period polynomials. Exact arithmetic.

| `w` | `n` | preserves `W_w` | `(X^w − Y^w) ∣ T̃_n = σ_{w+1}(n)(X^w − Y^w)` | `{P ∣ T̃_n, Q} = {P, Q ∣ T̃_n}` on `W_w` | note |
|---|---|---|---|---|---|
| 10 | 2 | yes | yes | yes | acts as `τ(2) = −24` modulo `X¹⁰ − Y¹⁰` |
| 10 | 3 | yes | yes | yes | acts as `τ(3) = 252` modulo `X¹⁰ − Y¹⁰` |
| 22 | 2 | yes | yes | yes | trace on `W₂₂` is `8390769 = σ₂₃(2) + 2 · 1080`, and `1080 = Tr(T₂ ∣ S₂₄)` |

So self-adjointness holds in a case where `Tₙ` is not a scalar (weight 24, rank 4). The general
statement is a theorem of Paşol and Popa (arXiv 1207.5766, Theorem 1): for every `T̃_n` satisfying
the period relation, `T̃_n (T − T⁻¹) + (T⁻¹ − T) T̃_n^∨ ∈ I + I^∨`, where `I = (1 + S)R_n +
(1 + U + U²)R_n` and `∨` is the adjugate; their proof is algebraic (matrix bookkeeping with a
four-term relation). Their conventions for left and right actions differ from TauCeti's.

## Haberland's formula for Δ (19 Nov 2026, `scripts/numerics/haberland.py`)

Computed, not proved. 30 digits, `q`-series to 60 terms.
- Petersson norm `(Δ, Δ) = ∫_𝒟 |Δ|² y¹² dx dy / y² = 1.03536205680432092234781681223·10⁻⁶`.
- `6 C₁₂ (Δ, Δ) = 0.0127225289540114954938099729886 i` (`C_k = −(2i)^{k−1}`), equal to
  `⟨ρ_Δ ∣ (T − T⁻¹), ρ̄_Δ⟩` (Paşol–Popa's pairing) to all digits shown.
- The one-cusp derivation: `−∫_ρ^i ρ_Δ(τ̄) Δ̄(τ) dτ̄ = C₁₂ (Δ, Δ)` to all digits shown.

## S51 probe: the rank ladder 11a1, 37a1, 389a1, 5077a1 (26 Nov 2026, `scripts/numerics/rank_ladder_probe.py`)

mpmath, 30 digits for the `L`-series and periods; exact rationals and integers for the points; about 9 seconds;
asserting (A–F). Record: the unpublished plan of S51 June's `L`-values (fugue `bsd.py`) and the Fugue audit's leading
coefficients repeated, with the other side of the Birch–Swinnerton-Dyer formula checked (June had no heights).
- `a_n` from point counts (the singular point counted, so `a_p = p + 1 − #E(𝔽_p)` at the bad prime too); Hasse's
  bound at every good prime.
- The analytic ranks, from `L^{(k)}(E, 1) = 2k!·Σ(a_n/n)G_k(2πn/√N)` (Cremona §2.13): `L(1) = −2·10⁻²⁷` for 389a1
  and `L′(1) = 9·10⁻²⁸` for 5077a1, the zeros that the sign does not force; the next derivative is not small.
- `Ω` from TauCeti's definition over both real components when `Δ > 0`; canonical heights `lim h_x(2ⁿP)/4ⁿ` at
  `n = 9`, by integer doubling (common factors are powers of `N`, since the resultant is `Δ² = N²`).
- `L^{(r)}(1)/r! = Ω·R·∏c_p·|Ш|/|T|²` to relative `2·10⁻³¹` (11a1), `1.7·10⁻⁹` (37a1), `5·10⁻⁶` (389a1),
  `1.3·10⁻⁶` (5077a1); the last two are limited by the `4⁻⁹` error of the heights.
- The points `(−3, 0), (−2, 3), (−1, 3)` of 5077a1 have regulator `4.0000032` times that of the basis
  `(−3, 0), (−1, 3), (0, 2)`: they span a subgroup of index 2.

## S48 stage 12, the inputs: are they true as stated? (26 Nov 2026, `scripts/numerics/bsd_inputs_11a.py`)

mpmath, 60 digits, 0.2 seconds, asserting (A–E). Record: `docs/batches/S48-progress.md`, stage 12. A false input would make
`birchSwinnertonDyer_11a1` empty; this checks the two inputs that a computation can reach, in the form Lean states.
- `modularity`, at primes: Mathlib's `LFunction` coefficient (`p + 1 − #E(𝔽_p)` at good `p`; `1` at `p = 11`) equals
  the coefficient of `η(z)²η(11z)²` for all 78 primes `p < 400`; `a₀ = 0` on both sides.
- The reduction at 11: one singular point, `(5, 5)`, a node with tangent slopes `±5` in `𝔽₁₁` (`3·5 − 1 = 14 ≡ 5²`):
  split multiplicative, so Mathlib's local factor is `1 − T`.
- `maninConstant`: `Ω` from TauCeti's definition, `2∫_{Ψ₂² > 0} dx/√Ψ₂²` with `Ψ₂² = 4x³ − 4x² − 40x − 79`, is
  `1.269209304279553421688795…`, and `5·L(f, 1) = 5 × 0.2538418608559106843377589…` agrees to `10⁻⁴⁰`. (In
  `gross_zagier_11a.py`, `Ω` is defined as `5·L(f, 1)`; this is the independent check.)
- The Eisenstein congruence `a_p ≡ 1 + p (mod 5)`, equivalently `5 | #E(𝔽_p)`, for every prime `p < 400`, `p ≠ 11`.
- `τ(n) ≡ a_n (mod 11)` for `n < 400`.
The other two inputs, rank 0 and `Ш` trivial, are not computations of this kind.

## S48 stage 12(b): the torsion of 11a1 modulo 3 (26 Nov 2026, `scripts/numerics/torsion_11a_mod3.py`)

Standard library, exact, asserting (A–C). Record: `docs/batches/S48-progress.md`, stage 12(b). The theorem `#E(ℚ)_tors = 5`
is `[Lean]` (`BirchSwinnertonDyer/Torsion11.lean`); the script records the numbers.
- `E(𝔽₃) = {O, (1, 0), (1, 2), (2, 0), (2, 2)}`; `a₃ = −1`.
- `O, (5, 5), (16, −61), (16, 60), (5, −6)`: on the curve, `5·(5, 5) = O` by the chord and tangent law in exact
  rationals; reductions modulo 3: `(2, 2), (1, 2), (1, 0), (2, 0)`, a bijection onto `E(𝔽₃)`.
- `#E(𝔽_p) = 5, 5, 5, 10, 10, 20, 20, 25` for `p = 2, 3, 5, 7, 13, 17, 19, 23`; `p + 1 − #E(𝔽_p)` equals the
  coefficient `a_p` of `η(z)²η(11z)²`.
- (Stage 12(c), block D.) `Δ = −11⁵ = −161051` and `c₄ = 496 = 2⁴·31` from the `b`-invariants; `Δ` is prime to
  `2, 3, 5, 7, 13, 17, 19, 23`; `c₄` is prime to 11; `5² ≡ 14 (mod 11)`.
- (Stage 12(d), block E.) `x = x′ + 5`, `y = y′ + 5` gives `y² + 11y = x³ + 14x² + 55x` (checked as a polynomial
  identity on a grid); `11 | 11, 55`, `a₆ = 0`, `b₂ = 56 ≡ 1 (mod 11)`; `5² ≡ 14 ≡ 3 (mod 11)`.

## S48 stage 10: `X₀(23)` inside its Jacobian (26 Nov 2026, `scripts/numerics/x0_23_exact.py`)

Standard library, integers only, 0.1 seconds, asserting (A–J). Record: `docs/batches/S48-progress.md`, stage 10.
- Manin symbols at level 23: `M*` of rank 5; `δ ∈ M*`, in the radical of `P`; `P/6` integral and unimodular on
  `H¹ = M*/ℤδ` (rank 4).
- Merel's `T_p` (`p = 2, 3, 5, 7`): preserve `M*`, `T_pδ = (p + 1)δ`, commute, self-adjoint for `P`.
- `S₂(Γ₀(23)) = ⟨f₁, f₂⟩`, `f₁ = q² − 2q³ − q⁴ + 2q⁵ + ⋯`, `f₂ = q + q² − 3q³ − 2q⁴ + 2q⁵ + ⋯`, Hecke stable on 60
  coefficients; `(t_p, n_p) = (−1, −1), (0, −5), (−2, −4), (2, −4)`; `T_p² − t_pT_p + n_p = 0` on `H¹`.
- `(T₂² + T₂ − 1)v = n_vδ`: `n_v = 1, 0, 3, −1` on a basis of a complement of `δ`, and 11 on `δ`: the cusp class has
  order 11.
- Intersection numbers: `θ·θ = 2`, `θ·θ_p = t_p`, `θ_p·θ_p = 2n_p` (`p = 2, 3, 5`); Gram of `(θ, θ₂)`:
  `[[2, −1], [−1, −2]]`, determinant `−5`; `θ(T₂·, T₂·) = θ − θ₂`; Gram of the curve and its image under `T₂`:
  `[[2, 3], [3, 2]]`.
- `x⁴ − t_px³ + (2p + n_p)x² − pt_px + p²` irreducible over `ℚ` for `p = 2, 3, 5, 7`.
- `α^m + ᾱ^m ∉ ℚ` for `1 ≤ m ≤ 30` at `p = 2, 5, 7` (in `ℤ[a_p]`, exact); rational for every even `m` at `p = 3`.
- `Nm(p + 1 − a_p) = P_p(1) = 11, 11, 44, 44`; gcd over `p = 3, 5, 7` is 11.
- `τ(n) ≡ c(n) (mod 23)` for `n ≤ 400`, `η(z)η(23z) = Σ c(n)qⁿ = q − q² − q³ + ⋯`.
- `y² = (x³ − x + 1)(x³ − 8x² + 3x − 7)`: `4, 8, 6, 18, 8, 12, 24, 36, 32, 36` points over `𝔽_p`,
  `p = 3, 5, 7, 11, 13, 17, 19, 29, 31, 37`, equal to `p + 1 − t_p`.

## S48 stage 8(c): geodesic periods on `X₀(11)` (26 Nov 2026, `scripts/numerics/geodesic_periods_11a.py`)

mpmath, 30 digits, 2 seconds, asserting. Written in a parallel line of work; recorded in stage 8(c)(i). Record:
`docs/batches/S48-progress.md`, stage 8(c)(i).
- `Σ_n sech(πn) = θ(e^{−π})² = √2ϖ/π = 1.180340599016096226` (to `10⁻²⁵`; also at `t = 7/5`).
- `Σ sec(πn√r)/n²`, partial sums to 200000: `−3.289881` (`r = 2`; `−π²/3 = −3.289868`), `6.579732` (`r = 6`;
  `2π²/3 = 6.579736`); margin `10⁻⁴`.
- For `D = 5, 12, 37, 53, 56, 69, 92, 93, 133, 141, 152, 188, 213`: `p(Q) ∈ ℤΩ + ℤω₂` (to `10⁻¹⁰`);
  `P_D/Ω = 1, 1, 1, 2, −2, 3, 1, −1, 2, −2, 2, 2, 1`; `L(f ⊗ χ_D, 1)√D/Ω = 5(P_D/Ω)²` to `10⁻¹¹` (observed errors
  below `1.1 × 10⁻¹²`, below `10⁻²⁸` for `D ≤ 93`).
- `D = 5`: `L(f ⊗ χ₅, 1) = 2.838038282044296`; `√5·L(f ⊗ χ₅, 1) = 25·L(f, 1) = 6.346046521397767` (to `10⁻²⁵`); proved in
  Lean (`geodesicFive_law`).

## S48 stage 8(b): Heegner points on 37a1 (26 Nov 2026, `scripts/numerics/heegner_37a.py`)

mpmath, 34 digits, 3 seconds, asserting. Record: `docs/batches/S48-progress.md`, stage 8(b).
- `ω₁ = 2.9934586462319596298`, `ω₂ = 2.4513893819867900609·i`; the periods of `f` along eight elements of `Γ₀(37)`
  generate `ℤω₁ + ℤω₂`.
- `b(d)` for the 38 values `d ≤ 150` (table in the record); points identified to `10⁻¹⁸`; `b(67) = 6`, `b(83) = −1`,
  `b(148) = −3`; the Hecke relation for `p = 2, 3`, 15 cases.
- `ĥ(P₀) = 0.05111140823996884023589`, `L′(E, 1) = 0.3059997738340523018205 = 2ω₁ĥ(P₀)` to `10⁻²⁰`.
- `L′(E, 1)·L(E_{−d}, 1)·√d = 4ω₁|ω₂|·b(d)²·ĥ(P₀)` for the 20 fundamental `−d` prime to 37, to `10⁻¹⁵` relative;
  `L(E_{−d}, 1) = 0` to `10⁻¹⁸` for `d = 95, 104, 107, 139`.

## S48 stage 8(a): Gross–Zagier on four Heegner points of 11a1 (26 Nov 2026, `scripts/numerics/gross_zagier_11a.py`)

mpmath, 45 digits, 2 seconds, asserting. Record: `docs/batches/S48-progress.md`, stage 8(a).
- `L(f, 1) = 0.2538418608559106843377589`, `Ω = 1.269209304279553421688795`, `Im ω₂ = 1.45881661693849522933089`,
  `(f, f) = Ω·Im ω₂/(4π²) = 0.04690014787349518782296863`.
- `ĥ(R_D)` for `D = −7, −8, −19, −43`: `0.4445445885679520786569729`, `0.7320763726003724277793794`,
  `4.490270066908921008771512`, `10.68151463756728330151698`. `ĥ(2R) = 4ĥ(R)` to `10⁻²⁸`; agreement with exact
  doubling (`n = 6`) within `12·4⁻⁶`.
- `L′(f_D, 1)`: `1.22556687406888163007198`, `1.8879135472039337751259`, `7.513916556674513813392144`,
  `11.88144653556898546282931`.
- `L(f, 1)·L′(f_D, 1)·√|D| = 4π²(f, f)·ĥ(R_D)` and `L′(f_D, 1) = (5/2)·(2 Im ω₂/√|D|)·ĥ(R_D)`, to `10⁻²⁵` relative.

## S48 stage 7(b): the function `(η(z)/η(11z))¹²` (26 Nov 2026, `scripts/numerics/eta_quotient_11.py`)

Standard library, instant, asserting. Record: `docs/batches/S48-progress.md`, stage 7(b). The theorems are Lean
(`EtaQuotients/Level11Function.lean`); the script records the numbers.
- Exact: `q⁵u = 1 − 12q + 54q² − 88q³ − 99q⁴ + 540q⁵ − 418q⁶ − 648q⁷ + 594q⁸ + 836q⁹ + 1056q¹⁰ − 4092q¹¹ + ⋯`; equal to
  `∏(1 − qⁿ)¹²` up to `q¹⁰`, different by 12 at `q¹¹`.
- Double precision, relative error below `10⁻⁹`: `u(γz) = u(z)` for four elements of `Γ₀(11)` at three points;
  `u(−1/(11z))u(z) = 11⁶ = 1771561`; `u(i/√11) = 1331`.

## S48 stage 7(a): `τ(n) ≡ a_n (mod 11)` (26 Nov 2026, `scripts/numerics/eta_congruence_11.py`)

Standard library, exact, 5 seconds, asserting. Record: `docs/batches/S48-progress.md`, stage 7(a). The theorem is Lean
(`ramanujanTau_modEq_newform11`); the script records the numbers.
- `τ(1..12) = 1, −24, 252, −1472, 4830, −6048, −16744, 84480, −113643, −115920, 534612, −370944`;
  `a_1..a_12 = 1, −2, −1, 2, 1, 2, −2, 0, −2, −2, 1, −2`.
- `τ(n) ≡ a_n (mod 11)` for `n ≤ 3000`; `(τ(p) − a_p)/11 = −2, 23, 439, −1522, 48601` for `p = 2, 3, 5, 7, 11`.
- `τ(2) − a_2 = −22`: not modulo 121.

## S48 stage 6(c): two actions of `ℚ(i)` on `E_i⁴` (26 Nov 2026, `scripts/numerics/markman_ei4.py`)

Standard library (imports `weil_classes.py`, `shioda_inose.py`), exact, under a second, asserting. Record:
`docs/batches/S48-progress.md`, stage 6(c).
- `M = (i, i, −i, −i)` and the swap `N`: squares `−1`, commute with `J`, preserve the form; `Nc = cM`, `c*E = 2E`,
  `det c = 16`.
- `w_N = Ω²/2`, `Ω = B − A + iπ`; `Λ⁴(c)w_M = 4w_N`; `Λ²(c)θ = 2θ`.
- `⟨θ², Re w_N, Im w_N⟩` = the `SU(H_N)`-invariants in `Λ⁴` (dimension 3) = `Λ⁴(c)⟨θ², Re w_M, Im w_M⟩`.
- Products of axis curves and diagonals span 20 dimensions; they contain `Re w_N`, `Im w_N`; with `Re w_M`,
  `Im w_M` the rank is 22.

## S48 stage 6(a): Markman's spinor square (26 Nov 2026, `scripts/numerics/markman_spinors.py`)

Standard library, exact, 2 seconds, asserting. Record: `docs/batches/S48-progress.md`, stage 6(a). `n = 1, 2, 3`;
`d = 1, 2, 3, 4, 7`; `t² = −d`.
- `ℓ = exp(tΘ)` is killed by `w_j = ∂_j − t(∂_j ⌟ Θ)`; `W` isotropic; `η² = −d`, `(ηu, ηv) = d(u, v)`, `ηw_j = tw_j`.
- `Ω = B − dA + tπ = Σ w_{2i−1} ∧ w_{2i}`; `Λ^{2n}W = Ωⁿ/n!`.
- `T_k(ℓ, ℓ) = 0` for `k ≠ 2n`; `T_{2n}(ℓ, ℓ) = 4ⁿΩⁿ/n!`. The Weil classes `Re, Im Ωⁿ/n!` are integral and primitive;
  `η*` multiplies them by `(−d)ⁿ`.
- `Re T_{2n}(ℓ, ℓ̄) = 4ⁿ(B + dA)ⁿ/n!`; `η*(B + dA) = d(B + dA)`; the image of `P ⊗ P` in degree `2n` has dimension 3.
- `n = 1` on `E × E`: `[Δ] = [pt × E] + [E × pt] + (x₂ ∧ y₁ − x₁ ∧ y₂)`; `π = [Δ] − [E × pt] − [pt × E]`; `B = [E × pt]`.

## S48 stage 5(a): extension classes on 11a1 (26 Nov 2026, `scripts/numerics/point_extensions_11a.py`)

mpmath, 50 digits, under a second, asserting. Record: `docs/batches/S48-progress.md`, stage 5(a).
- `φ(0) = 2φ(i/√11) = L(f, 1) = Ω/5`; in coordinates `z = aΩ + bω₂` the cusp class is `(1/5, 0)`; `n·z` is a period iff
  `5 ∣ n`, `n ≤ 25`.
- Heegner classes `(a, b)` mod 1: `D = −7`: `(0.739026742568681, 0.721946514862638)`; `−8`:
  `(0.283737833842228, 0.632524332315545)`; `−19`: `(0.191692276503389, 0.816615446993222)`; `−43`:
  `(0.110244440232974, 0.979511119534051)`. `5(2a + b) ∈ ℤ` in each; no multiple `n ≤ 2000` is a period.
- `point(z₋₇ + z₋₈) = P₋₇ + P₋₈` (chord) and `point(2z₋₇) = 2P₋₇` (tangent), to `10⁻⁴⁰`.

## S48 stage 4: isogeny cycles on `E_i × E_i` (26 Nov 2026, `scripts/numerics/isogeny_cycles.py`)

Standard library, exact, under a second, asserting. Record: `docs/batches/S48-progress.md`, stage 4.
- `r₂(n)` = coefficient of `θ²` = `4(d₁(n) − d₃(n))`, `n ≤ 200`.
- `Σ_{N(φ) = n} N(1 − φ) = (n + 1)r₂(n)`; `Σ N(φ − ψ) = (m + n)r₂(m)r₂(n)` for `m, n ≤ 40`.
- `Σ φ = 0`, `Σ a² = n·r₂(n)/2`, `Σ ab = 0`.
- The sum of `φ²` over primary `φ` of norm `n` is the coefficient of `η(4z)⁶ = q − 6q⁵ + 9q⁹ + 10q¹³ − 30q¹⁷ − ⋯`.

## S48 stage 3(a): secant sheaves in `ℚ[Θ]` (26 Nov 2026, `scripts/numerics/secant_sheaf.py`)

Standard library, exact, 4 seconds, asserting. Record: `docs/batches/S48-progress.md`, stage 3(a).
- `n = 3`: `ch(I(kΘ)) = (1, k, (k² − m)/2, k³/6 − km/2 + m/3)`; secant iff `k = 1`, `m = d + 1` (`d ≤ 60`); `d = 4`:
  `cos 2Θ + ½ sin 2Θ`; `χ(I(Θ)) = 1 − m`.
- The secant line meets `t ↦ exp(tΘ)` only at `t² = −d`.
- `n = 2`: `m` points twisted by `kΘ` are secant iff `m = k² + d`; the ideal sheaf of `d` points has `ch = α`.
- Genus 4–8: curve-ideal sheaves are never secant.

## S48 stage 2: the curve class off the product locus (26 Nov 2026, `scripts/numerics/curve_class_hodge.py`)

Standard library, exact, instant, asserting. Record: `docs/batches/S48-progress.md`, stage 2.
- At `Z = [[i, 1/2], [1/2, i]]`: `J² = −1`, `JᵀΩJ = Ω`; `Ja₁ = b₁ − a₂/2`, `Jb₁ = −(5/4)a₁ + b₂/2`.
- `J_*(a₁ ∧ b₁) = (a₁ ∧ b₂ − a₂ ∧ b₁)/2 ≠ 0`; `J_*(γ) = 0`. At `Z = diag(i, i)` each axis class is killed.
- `g = 1`, `τ = 1/2 + i`: `J = [[−1/2, −5/4], [1, 1/2]]`, determinant 1, trace 0.

## S48 stage 1(a): Heegner points on 11a1, exactly (26 Nov 2026, `scripts/numerics/heegner_twists_11a.py`)

Standard library, exact, 0.04 seconds, asserting. Record: `docs/batches/S48-progress.md`, stage 1(a).
- 11 splits for the Heegner numbers `2, 7, 19, 43` only. The fourth point: `P_{−43} = (53 + 4√−43, −347 − 44√−43)`
  (identified to 60 digits by `heegner_points_11a.py`, which now covers all four).
- Trace `(16, −61) = 2·(5, 5)` for all four; minus parts as rational points on the twists
  `V² = U³ − 4DU² − 160D²U − 1264D³`: `(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`, `(769209/16, 675794317/64)`.
- Two-prime certificates of infinite order (orders of reductions): twist points `(3, 3; 5, 7)`, `(3, 5; 23, 23)`,
  `(3, 3; 5, 5)`, `(3, 3; 5, 7)`.
- `11² ∣ V`, and each twist point reduces to the node mod 11.
- Added in stage 1(c): `#W_D(𝔽_p) = p + 1 − χ_D(p)a_p` for `p = 3, 5, 7, 13`, `a_p` from `η(z)²η(11z)²`.

## S48 probe: Heegner points on 11a1 (26 Nov 2026, `scripts/numerics/heegner_points_11a.py`)

Needs mpmath (70 digits; run with a Python with numpy and mpmath, `scripts/requirements.txt`), 20 seconds, asserting; the last check is
exact. Record: the unpublished plan of S48
- Periods of seven elements of `Γ₀(11)` lie in `ℤΩ + ℤω₂`, `Ω = 5L(f, 1) = 1.26920930427955…`,
  `ω₂ = Ω/2 + 1.45881661693850…i`; `z = Ω/5` uniformises to `(16, −61) = 2·(5, 5)`.
- `φ(τ) = Σ(a_n/n)qⁿ` at `τ = (−9 + √−7)/22`, `(−6 + √−8)/22`, `(−5 + √−19)/22` gives, to 60 digits,
  `((1 − √−7)/2, −2 − 2√−7)`, `(−3 + √−2, 3 + 3√−2)`, `(−7 + 2√−19, 37 + 2√−19)`.
- Each satisfies `y² + y = x³ − x² − 10x − 20` exactly in `ℤ[√D]`; `2 Re z` is a multiple of `Ω/5`.
- Not asserted: infinite order; heights. Uses Manin constant 1 (`Λ_E = Λ_f`), a source statement.

## S47 stage 9(c): the 691 congruence in degree 4 (26 Nov 2026, `scripts/numerics/eisenstein_691.py`)

Standard library, exact, 2.7 seconds (the root counts of S46), asserting. Record: `docs/batches/S47-progress.md`, stage 9(c).
- Cohen's `H(6, N)` from generalised Bernoulli numbers: `H(6, 0) = ζ(−11) = 691/32760`, `H(6, 1) = −1/252`,
  `H(6, 4) = −2017/252`, `H(6, 5) = −134/5`; 84 Hecke relations with eigenvalue `1 + p¹¹`.
- `H_{13/2} = (691/32760)·E₆(4z)θ − (3/65)·g` coefficientwise to `q⁴⁰⁰`.
- Kohnen's Thm 21 checked in degree 2 (`E₄^{(2)} = θ_{E₈}`: 13440, 30240; `E₈^{(2)}`: 26880, 175680) and in degree 4
  (all six of S46's `a_E`, e.g. `2924812800/691` at `D₄`). The factor is `2ⁿ`.
- Mod 691: `H(6, N) ≡ −c(N)/252` to `q⁴⁰⁰`; `τ(p) ≡ 1 + p¹¹` for the 78 primes below 400.
- **`θ_{E₈⊕E₈}(T) = −11520·L_e(T)`** at all six `T`, and `E₈^{(4)} = θ_{E₈⊕E₈} − (405/691)J` from the lift side.

## S47 stage 9(b): `J`'s Fourier coefficients from `Δ` (26 Nov 2026, `scripts/numerics/ikeda_ratios.py`)

Standard library, exact, 0.1 seconds, asserting. Record: `docs/batches/S47-progress.md`, stage 9(b).
- `g = [E₄(4z), θ]₁` normalised: `q − 56q⁴ + 120q⁵ − 240q⁸ + 9q⁹ + 1440q¹² − ⋯`, integral, plus space to `q⁴⁰⁰`; 84
  Shimura relations with `τ(p)`, `p = 2, 3, 5, 7`.
- `det G = 4, 5, 8, 9, 12, 16` at `D₄, A₄, A₃+A₁, 2A₂, A₂+2A₁, 4A₁`; Kohnen's `φ(a; T)` from its definition:
  `φ(2; D₄) = −2`, `φ(3; 2A₂) = −3`, `φ(2; 1₄) = 0`, `φ(4; 1₄) = −4`.
- Kohnen's formula gives `−120 × (1, −1, 2, 6, −12, 40)`: J's six ratios (S46 stage 3).

## S47 stage 8(c): the integral wall (26 Nov 2026, `scripts/numerics/integral_wall.py`)

Standard library, exact, built on S43's `shioda_inose.py` and stage 5(a)'s `lefschetz_hodge.py`, 0.3 seconds,
asserting. Record: `docs/batches/S47-progress.md`, stage 8(c).
- `E_i⁴`: the 16 curves and their Pontryagin products span the integral Hodge lattice of `Λ^{2d}ℤ⁸`, `d = 1..4`:
  ranks 16, 36, 16, 1, all elementary divisors 1.
- Generic `E₁ × ⋯ × E₄`: `sl₂⁴`-invariants of dimension `C(4, d)`, spanned by coordinate subtori, saturated.
- Very general ppav: `sp_{2g}`-invariants `ℚγ^d` (`g ≤ 4`); coefficients of `γ^d` all `±d!` (`g ≤ 8`), so the integral
  Hodge lattice is `ℤγ^d/d!`.
- Closure under both products: from `θ`, index `c!` (`g ≤ 9`); from `γ`, all 1 iff `g ≤ 3`; from `2γ`, all `≤ 2` iff
  `g ≤ 5`, and `(2, 6, 8, 2)` at `g = 6`; thresholds `g ≤ 2m + 1` checked to `g = 12`.
- Dimension counts `3g − 3`, `3g`, `g(g + 1)/2`; the wall-height table for `g ≤ 8` (lower bound claimed).

## S47 stage 8(b): the Fermat sixfold `X^6_{44}` (26 Nov 2026, `scripts/numerics/fermat_sixfold_44.py`)

Standard library, exact integers, built on S43's `fermat_hodge_characters.py`, 10 seconds, asserting.
Record: `docs/batches/S47-progress.md`, stage 8(b).
- Hodge tuples of degree 44, lengths 1–8: `1, 22, 42, 293, 743, 3164, 8814, 29610` multisets (pruned by the exact
  `t = 1` sum; agrees with S43's enumeration at `l = 2, 4`).
- Atoms: `1, 21, 20, 20, 30, 50, 100, 220`; linear only in lengths 1, 2.
- Not quasi-decomposable: the 20 standard `(i, i + 22, −2i)` and the 20 conjugates `tξ₄₄`; none in lengths 4, 5, 6, 8.
- **Unreached characters of `X^6_{44}`: exactly the 20 multisets `tξ₄₄ ⊔ (22)`** (only decomposition `ξ ∗ ε`),
  `20 · 8! = 806400` of 822,935,947 Hodge characters (311,839,627 linear); lengths 4 and 6 all reached.
- `dim H⁶_prim = (43⁸ + 43)/44 = 265640915401`; level 4 under all units; MMRV's set `Q` up to 70.

## S47 stage 8(a): the frontier atlas and the first open case (26 Nov 2026, `scripts/numerics/frontier_atlas.py`)

Standard library, exact over `ℚ` and `ℚ(i)`, built on `lefschetz_hodge.py`, 0.5 seconds, asserting.
Record: `docs/batches/S47-progress.md`, stage 8(a).
- The atlas by dimension (printed, graded from `docs/batches/S47-sources.md`).
- Three Weil sixfolds in stage 5(a)'s coordinates, polarisation weights `w = (1,…,1)`, `(2,1,…,1)`, `(1,1,3,1,1,1)`
  (`det h = −1, −2, −3`):
  - `dim u(h) = 36`, `dim su(h) = 35`; `E_i⁶` (`J = M_ε`) lies on all three families; each family has complex
    dimension 9;
  - **identical** Hodge `(1,1,1,3,1,1,1)` and Lefschetz = divisor `(1,…,1)` dimensions; the same Weil plane; only `γ`
    differs.
- `det(P* h P) = N(det P) det h` for random Gaussian-integer `P`.
- Witt indices 3, 3, 2, by gluing slot pairs with graphs of `φ = 1`, `1 + i`; for the third pair of the non-split form
  `|φ|² = 3` has no rational solution (`(3, −1)₃ = −1`; none with `z ≤ 300`).
- Discriminant classes of signature `(3, 3)` for `ℚ(i)` and `ℚ(√−3)`, squarefree `d ≤ 30`: Hilbert symbols, box
  search and integral norms agree; first non-split `[−3]` and `[−2]`.
- At `E_i⁶`: `w = −(w₀∧w₃)(w₁∧w₄)(w₂∧w₅)`, each factor's real and imaginary parts `J`-invariant cross terms.

## S47 stage 7(c): isogenies on cycle classes (26 Nov 2026, `scripts/numerics/isogeny_classes.py`)

Standard library, exact integer lattices (unimodular column reduction for integer kernels), 0.05 seconds, asserting.
Record: `docs/batches/S47-progress.md`, stage 7(c).
- `B = E_i × E_i` and `A = E_i × E_{Ni}`, `N = 1..8`:
  - `NS`, `T` recomputed: `U ⊕ ⟨−2N⟩²`, `diag(2N, 2N)`, `[Λ² : NS ⊕ T] = 4N²`.
- The isogeny `f : A → B` of degree `N`:
  - `f_*f^* = f^*f_* = N`, and the projection formula;
  - **`f^*T(B) = T(A)`**, `f_*T(A) = N·T(B)`, `[NS(A) : f^*NS(B)] = N`, `[NS(B) : f_*NS(A)] = N³`;
  - ten curves with `deg(f|C) ∣ N`, `f_*[C] = deg·[C′]`, `f^*[C′] = (N/deg)·[C]`.
- The gap: `|A_T| = 4N²`, so 64 at `N = 4`, and `16 · 2² = 64` by the Kummer route.
- Contrasts:
  - `[1+i] × 1`, `[2]`, `1 × (E_{4i} → E_i)`: `(deg, [T : f^*T]) = (2, 2), (16, 16), (4, 1)`;
  - `[T(A) : f^*T(B)]² · disc T(A) = deg² · disc T(B)` in each case.
- `Hom(T^∨, T) ∩ ℤ[ι] = nℤ[ι]`, of index `n²`, for `n = 2, 4, 8`.

## S47 stage 7: torsion, the Tate curve and Tamagawa numbers (26 Nov 2026, `scripts/numerics/torsion_tamagawa.py`)

Standard library, exact (fractions, integers mod `p`), primes below `N = 500` by default (also run at 1500), 0.3 seconds,
asserting. Record: `docs/batches/S47-progress.md`, stage 7.
- (a) 11a1:
  - `(b₂, b₄, b₆, b₈) = (−4, −20, −79, −21)`, `Δ = −11⁵`, `c₄ = 496`, `1728Δ = c₄³ − c₆²`;
  - `P = (5, 5)` of order 5 over `ℚ`, multiples `(16, −61)`, `(16, 60)`, `(5, −6)`;
  - `a_p` from point counts = the coefficients of `η(z)²η(11z)²` at 94 good primes; `5 ∣ #E(𝔽_p)`, gcd 5; torsion
    reduces injectively;
  - `|E(𝔽_p)[5]| = 25` iff `p ≡ 1 (mod 5)`, else 5 (`p < 160`).
- (b):
  - the Tate monodromy `[[1, v], [0, 1]]` on `(ℤ/n)²`, `n ≤ 30`: fixed group of order `n·gcd(n, v)` (`μ_n` for `v = 1`),
    order `n/gcd(n, v)`; trivial on `E[5]` for 11a1 (`v = 5`);
  - Mazur's `num((N − 1)/12)` for primes `N < 60`, equal to Ogg's eta-quotient order `r(N − 1)/24` (level 11: `r = 12`,
    order 5).
- (d):
  - `Γ_φ · Γ_ψ = |φ − ψ|²` as 4×4 determinants in the complex orientation; the four-curve Gram, det `−4`, and
    `U ⊕ ⟨−2⟩ ⊕ ⟨−2⟩`;
  - `E_i`: `#E(𝔽_p) = |1 − π|²` (44 primes `p ≡ 1 mod 4`), `8 ∣ #E(𝔽_p)`, `a_p = 0` for `p ≡ 3 mod 4`, `[i]` has 2
    fixed points;
  - Hasse as Hodge index: Gram of `(E × 0, 0 × E, Δ, Γ_π)` has det `a_p² − 4p < 0` (11a1 and `E_i`, every good `p`).
- (e) at 11: 10 affine points including the node `(5, 5)`, `a₁₁ = 1`, tangent cone `v² − 3u²` (split), `−c₆` a square,
  `|Ẽ_ns(𝔽₁₁)| = 10`, all non-zero torsion on the node, `c₁₁ = v₁₁(Δ) = 5`, `c₁₁/|tors|² = 1/5`.

## S47 stage 1: the landscape of `τ`, `σ`, `Δ`, `φ`, `η` and 691 (26 Nov 2026, `scripts/numerics/landscape_tau.py`)

Standard library, exact over `ℤ` and `ℚ`, `q`-expansions to `q^600`, 0.4 seconds, asserting. Record: `docs/batches/S47-progress.md`,
stage 1.
- (a):
  - `∏(1 − qⁿ) = exp(−∑σ₁(n)qⁿ/n)`;
  - `E₄² = E₈`, `E₄³ − E₆² = 1728Δ`;
  - `τ = (65σ₁₁ + 691σ₅)/756 − (691/3)∑σ₅σ₅`;
  - multiplicativity, the Hecke recursion, `τ(p)² ≤ 4p¹¹`.
- (b):
  - the fifteen congruences of `batches/S47-sources.md` item 7 with their `n`-ranges (691, 7, 49, 5, 25, 125, 27, 81, `3⁶`, `3⁷`,
    `2⁸`, `2¹¹`–`2¹⁴`);
  - Wilton mod 23: `a_p(η(z)η(23z)) = 0, 2, −1` exactly, as `x³ − x − 1` has 1, 3, 0 roots, with `τ(p) ≡ a_p (23)` and
    `≡ σ₁₁(p) (23²)` at `p = u² + 23v²`;
  - the partition congruences mod 5, 7, 11.
- (c):
  - Eisenstein shapes `τ(p) ≡ p^a + p^{11−a}` for `(ℓ, a) = (2,0), (3,2), (5,1), (7,1), (691,0)`;
  - `φ = id ∗ μ`, `σ_k = id_k ∗ 1`, `σ = φ ∗ d`;
  - `B₁₂ = −691/2730`, and the numerators of `B_k/2k` (`k = 12, …, 26`) are C2's six moduli;
  - 11a1: `a_p = p + 1 − #E(F_p)` (`p < 200`), `a_p ≡ 1 + p (5)`.
- (d):
  - `Θ_Leech = E₁₂ − (65520/691)Δ = E₄³ − 720Δ`, coefficients `1, 0, 196560, 16773120, 398034000`, all non-zero ones
    divisible by 65520;
  - `τ(m) < σ₁₁(m)` for `2 ≤ m ≤ 600`;
  - `E₁₂ + (r₁ − 65520/691)Δ` is integral for `r₁ ∈ 24ℤ`;
  - `(N + 1) ∣ 24` ⇔ `N ∈ {1, 2, 3, 5, 7, 11, 23}`, and `η(z)^a η(Nz)^a ≡ Δ (mod N)` for all `n ≤ 600`, with eigenform
    checks.

## S47 stage 5(a): the Lefschetz group against the Hodge group (26 Nov 2026, `scripts/numerics/lefschetz_hodge.py`)

Standard library, exact over `ℚ`, 0.4 seconds, asserting. Record: `docs/batches/S47-progress.md`, stage 5(a).
- A: `dim 𝔥 = 1, 1, 6, 3, 2, 2, 15, 16, 35`, `dim 𝔩 = 1, 1, 6, 3, 2, 2, 16, 16, 36` (`𝔩` computed as the centraliser of `End⁰` in
  `sp(E)`), `𝔥 ⊆ 𝔩`, for `E_i × E_i`, `E_i⁴`, `E × E′`, `E × E`, `E_i × E_ρ`, the `ℚ(ζ₅)` surface, Weil `(2,2)`, Weil-type `(3,1)`,
  Weil `(3,3)`.
- B: on every test-bed and in every even degree, the divisor algebra **equals** the `𝔩`-invariants as a subspace (Murty–Milne
  `D^* = H^{*L}`), inside the `𝔥`-invariants.
- C: Hodge dimensions `(1,4,1)`, `(1,16,36,16,1)`, `(1,2,1)`, `(1,3,1)`, `(1,2,1)`, `(1,2,1)`, `(1,1,3,1,1)`, `(1,1,1,1,1)`,
  `(1,1,1,3,1,1,1)`; Lefschetz = divisor equal to Hodge except Weil `(2,2)` (`(1,1,1,1,1)`: 2 exceptional in `H⁴`) and Weil
  `(3,3)` (all 1: 2 exceptional in `H⁶`).
- D: `Re w`, `Im w` are `su(H)`-invariant for every signature; the centre `M` acts on `w` by `n i`; `J ∈ su(H)` iff `p = q`
  (`tr(MJ) = −2(p − q)`); for `p = q`, Hodge in `H^n` `= ⟨γ^{n/2}, Re w, Im w⟩`.
- E: on `E_i⁴` the `(2,2)` Weil classes lie in the 36-dimensional span of products of the 16 divisor classes.
- F: the torus route equals the direct route (all of `Λ^k`) for `𝔥` and `𝔩` in every degree.

## S46 stage 8: the mass and the Siegel–Weil split (26 Nov 2026, `scripts/numerics/siegel_weil_mass.py`)

Standard library, exact, 2 seconds, asserting (imports `schottky_birth.py`). Record: `docs/batches/S46-progress.md`, stage 8.
- A: Bernoulli numbers; `mass(8) = 1/696729600 = 1/|W(E₈)|`; `mass(16) = 691/277667181515243520000 = 1/(2|W(E₈)|²) + 1/(2¹⁵·16!)`,
  numerator 691 (`B₁₂ = −691/2730`).
- B: degree 1: `r(2) = 480`, `r(4) = 61920` for both lattices, `= 480σ₇(1), 480σ₇(2)`.
- C: weights `w₁ = 286/691`, `w₂ = 405/691`; at the six degree-4 root Gram matrices `a_E = w₁r₁ + w₂r₂` has denominator exactly 691
  (e.g. `a_E(D₄) = 2924812800/691`), `r₁ = a_E + w₂a_J`, `r₂ = a_E − w₁a_J`; `a_J ∈ 5160960ℤ`, `5160960 = 2¹⁰·7!`; degrees 1–3:
  `a_E = r₁ = r₂`.

## S46 stage 7(b): Weil classes at the boundary (26 Nov 2026, `scripts/numerics/weil_boundary.py`)

Standard library, exact over `ℚ` and `ℚ(i)`, 10 seconds, asserting (imports `weil_classes.py`, `shioda_inose.py`). Record:
`docs/batches/S46-progress.md`, stage 7(b).
- A: the `ℚ(i)`-line pinch `N x = −i·H(v, x)v`, `v = e₁ + e₃`: `ℚ(i)`-linear, in `su(H)`, `N² = 0`, rank 2, `E(N·, ·) ≥ 0`; on `Λ⁴` the
  induced filtration has `Gr` dimensions `0, 0, 6, 16, 26, 16, 6, 0, 0` with `N^j : Gr_{4+j} ≅ Gr_{4−j}`; `Re w`, `Im w` invariant
  and of weight 4; `Gr₁ = ⟨e₂, e₄⟩_{ℚ(i)}`, `H = diag(1, −1)`; `(W, F_J)` passes the mixed-Hodge dimension checks with
  `Gr₁ = H₁(E_i × E_i)`, `ℚ(i)` by `(i, −i)`; `w = v⁺ ∧ (e₂⁺ ∧ e₄⁺) ∧ e₁⁺` (`det P = 1`), middle factor
  `(e₂₄ + e₆₈) + i(e₂₈ + e₄₆)`.
- B: the `ℚ(i)`-plane pinch (`v₁ = e₁ + e₃`, `v₂ = e₂ + e₄`): `Im N = ker N`; `Gr` dimensions `1, 0, 16, 0, 36, 0, 16, 0, 1`; `Re w`,
  `Im w` invariant of weight 4.
- C: control, `N e₈ = e₄` (not `ℚ(i)`-linear) moves the Weil classes; θ is invariant under all three.

## S46 stage 7(a): the obstruction at 4 and its matroids (26 Nov 2026, `scripts/numerics/matroid_obstruction.py`)

Standard library, exact over `ℚ`, 0.05 seconds, asserting (imports `pinch_four_curves.py`). Record: `docs/batches/S46-progress.md`,
stage 7(a).
- A: `M(K₅)` as the ten vectors `e_i − e_j` in `ℤ⁴`: rank 4; all 1000 square minors in `{−1, 0, 1}`; circuits = the 37 cycles of
  `K₅` (10 + 15 + 12); 125 bases; `det ∑ x xᵀ = 125`; `∑ x xᵀ` (the reduced Laplacian) `= 5·Gram(A₄^*)` (`C_{A₄}·UᵀLU = 5·1`).
- B: `K₅`: `10 > 3·5 − 6`; `K₃,₃`: `9 > 2·6 − 4`; `r(M(K₅)) = 4`, `r(M(K₃,₃)) = 5`, `r(M*(K₃,₃)) = 4`.
- C: each contraction `M(K₅)/e` has rank 3 (a check of the minor operations).
- D: `E ∪ E` pinched: dual graph two loops and a bridge; cographic matroid with unique basis `{l₁, l₂}`, the bridge a loop, rank 2;
  monodromy form `diag(t₁, t₂)`; under both monodromies the survivors are `[E × 0]`, `[0 × E]`, θ.

## S46 stage 6(b): from the cusp, gradient flows and reflection lines (26 Nov 2026, `scripts/numerics/cusp_flow.py`)

Standard library, double precision, 1.6 seconds, asserting (imports `systole_epstein.py` and `schottky_theta.py`). Record:
`docs/batches/S46-progress.md`, stage 6(b).
- A: `E*(·, 2)` in closed form (`K_{3/2}` elementary) against the general Fourier expansion (`1e-12`) and the lattice sum, box 400
  (`1e-4`, the tail); gradients of `u = log(y⁶|Δ|)` (through `2πi Ê₂`) and of `E*(·, 2)` against central differences (`1e-7`).
- B: the normal derivative vanishes on `x = 0`, `x = −1/2`, `|τ| = 1` (worst `2.4·10⁻¹⁴` of `|∇f|`, 72 points); off the lines it
  does not.
- C: `∇ = 0` at i and ρ; `Hess u(ρ) = −4·1` (maximum; `Δ_hyp u = −6` exactly), `Hess u(i) = (−7.789, 1.789)` (saddle);
  `Hess E*(ρ) = 7.711·1` (minimum), `Hess E*(i) = (−3.427, 15.480)` (saddle).
- D: 200 random starts, RK4 at unit hyperbolic speed (step 0.01): ascending `u` → ρ (200), descending `u` → cusp (200);
  descending `E*` → ρ (200), ascending `E*` → cusp (200).
- E: separatrices `x = 0` (into the saddle i) and the arc (from i to ρ; off the circle `4·10⁻⁷` outside the 0.01-disc about ρ);
  `x = −1/2` is a flow line from the cusp to ρ but not a separatrix (a start `10⁻⁶` off it stays 0.50 from i). A generic flow
  line is not a geodesic: from `0.2 + 3i` to `ρ + 1` it leaves the geodesic through its ends by 0.27.
- F: `2 = χ(S²)` on the coarse sphere; `1/3 − 1/2 + 1 = 5/6 = −(π/3)/(2π) + 1` on the orbifold (exact).
- G: genus 2, `f = det(Y)⁴|Θ_{E₈}|²`: the coupling derivative at `diag(τ₁, τ₂)` is `3·10⁻¹³` of `f` (diagonal ones `7.6 f`); at
  `diag(i, i)` all six real derivatives are below `1.2·10⁻¹⁰ f` (fourth-order differences, `h = 10⁻³`).
- Failures recorded: the arc and the line `x = −1/2` were first asserted exactly to the end point; within `10⁻²` of ρ the unit-speed
  field is singular and the integrator dithers (`10⁻⁴`), so the checks exclude that disc. A second-order difference at `diag(i, i)`
  left `3·10⁻⁷` (truncation); replaced by fourth order.

## S46 stage 6(a): what a pinch does to the four curves (26 Nov 2026, `scripts/numerics/pinch_four_curves.py`)

Standard library, exact over `ℚ`, 0.2 seconds, asserting. Record: `docs/batches/S46-progress.md`, stage 6(a).
- Monodromy `N_B` for `B = diag(0, 1)`, `1`, `(1 1; 1 1)`, `(1 1; 1 2)`; weight filtrations on `H₁` and `Λ²H₁`, with `N W_k ⊆ W_{k−2}` and
  `N^j: Gr_{w+j} ≅ Gr_{w−j}` checked; survivors (invariant, weight 2): `{blocks, θ}`, `{blocks, Δ, θ}`, `{Δ, θ}`, `{θ}`.
- `Γ_i` is `N_B`-invariant for no `B ≠ 0` (rank 3); `(1 × [i])Δ = Γ_i`, and `Γ_i` survives the transported simultaneous pinch.
- Failure recorded: a printed line first said "Γ_i never survives"; checked against the transported pinch and corrected.

## S46 stage 4: the Fourier dictionary and the order of `J` in the coupling (26 Nov 2026, `scripts/numerics/split_dictionary.py`)

Standard library, 34 seconds, asserting; A exact, B double precision (S44's `schottky_theta.py`). Record: `docs/batches/S46-progress.md`,
stage 4.
- A: pairs of `E₈` vectors of norms `a, b ∈ {2, 4}` by inner product; the sums are `N(a)N(b)` (240, 2160); `b = 0` forces `v = 0`.
- B: order of `J(P + εC)/Θ_{E₈}(P)²` in `ε` at product points (orders from halvings `ε = 0.32 … 0.04`, tolerance 0.25): 3 + 1: 4;
  2 + 2: 4; 2 + 1 + 1: 6 (odd part 7); 1 + 1 + 1 + 1 and `E_i⁴`: 8 (odd part 9). At 2 + 2 the `ε⁴` coefficient is `κ(det C₁₂)²`,
  `κ = 1.0661`, constant to `0.03%` over four directions; `det C₁₂ = 0` gives order 6. Control: a coupling inside a genus-2 block
  of `E_i⁴` keeps `|J|/Θ² < 10⁻¹²`.
- Failures recorded: evenness wrongly asserted at `E_i⁴`; a nearly singular random 2 + 2 direction (`det = 0.037`).

## S46 stage 3: the genus of birth of the Schottky form (26 Nov 2026, `scripts/numerics/schottky_birth.py`)

Standard library, 2 seconds, exact integer counts, asserting. Record: `docs/batches/S46-progress.md`, stage 3.
- `E₈ ⊕ E₈` and `D₁₆⁺` have 480 roots each; their representation numbers agree at `A₁`, `A₂`, `A₁²`, `A₃`, `A₂ + A₁`, `A₁³`
  (480, 26880, 175680, 725760, 8386560, 47174400).
- Degree 4: they differ at D₄ (7257600 vs 2096640, difference 5160960), A₄, A₃ + A₁, A₂ + A₂, A₂ + A₁², A₁⁴; the differences are
  `1, −1, 2, 6, −12, 40` times 5160960.
- Failure recorded: the first version (no symmetry reduction) did not finish in ten minutes; rewritten with the first
  root fixed (transitive Weyl group) and the last vector counted by an intersection.

## S45 stage 8: the Epstein zeta function as the smooth systole (25 Nov 2026, `scripts/numerics/systole_epstein.py`)

Standard library, under a second, asserting. Laplacian `Δ = y²(∂ₓ² + ∂ᵧ²)`. Record: `docs/batches/S45-progress.md`, stage 8.
- Exact (hyper-dual numbers over `ℚ`, 288 cases): `|∇ℓ|² = ℓ²`, `Δℓ = 2ℓ`, `Δ(ℓ^{−s}) = s(s − 1)ℓ^{−s}`, `s = 1, …, 4`.
- `ζ` by Euler–Maclaurin (`ζ(2)`, `ζ(4)` to `10⁻¹⁴`; `ζ(1/2)`; `γ₀`, `γ₁` at the pole, `10⁻⁹`); `K_ν` by the trapezoid rule
  (`K_{1/2}` exact, `K₀(1)`, `K₁(1)`, `10⁻¹⁵`).
- The Fourier expansion of `E*` (S27) against the lattice sum (box 200, `s = 3, 4`, 4 points): `10⁻⁸` (observed
  `1.3·10⁻¹⁰`).
- Soft minimum: `Z^{−1/s} < sys`, `→ sys`; `sys^s Z → 2, 4, 6, 4, 2` (interior, i, ρ, arc, `x = −1/2`) at `s = 80`, `10⁻⁶`.
- `ΔZ = s(s − 1)Z` (`s = 1.5, 2, 3`, 8 points, fourth-order differences, `10⁻⁷`).
- `∇Z = 0` at i and ρ; `y²Hess Z(ρ) = ½s(s − 1)Z(ρ)·id` (`3.334779`, `5.783359`, `12.423770`, `38.030854` at
  `s = 1.5, 2, 3, 6`); a saddle at i; on 4031 grid points `Z ≥ Z(ρ)` and `y|∇Z|/Z ≥ 0.0131, 0.0340, 0.0936, 0.3252`
  outside discs of radius `0.06` about i and ρ.
- Kronecker's limit formula at 5 points (`10⁻⁷`); `Λ(i, s) − 1/(s − 1) → −0.8991203011` (S42's constant, which is that
  of `Λ`); `Δ log(y⁶|Δ|) = −6`; Hessian `−3·id` at ρ, a saddle at i; `det′Δ = (y⁶|Δ|)^{1/6}`: `0.3557527628` (ρ, maximal
  on the grid), `0.3483009824 = η(i)⁴` (i); `|Δ(q)/q − 1| ≤ 25|q|`.
- `Δ_zΘ_z(t) = ∂_t(t²∂_tΘ_z(t))`; `Θ_z(1/t) = tΘ_z(t)` (`10⁻¹²`); `Λ(z, 0.3) = Λ(z, 0.7)` (`10⁻¹⁰`); Riemann's split at
  `t = 1` gives `ξ(0.3)`, `ξ(0.75)`, `ξ(2.5)` (`10⁻¹⁰`, Simpson); `Z_{ℤ²}(2) = 4ζ(2)G = 6.0268120397 ≠ (2ζ(4))²`.
- Failures recorded in the progress file: a rounding artefact in the first `ζ(1 + d)` test (`1/d` against
  `1/((1 + d) − 1)`, `8·10⁻⁵`), a missing `γ₁` term in its tolerance, and the trapezoid rule's endpoint error
  (`5·10⁻⁶`) in Riemann's split.

## S45 stage 6: genus 2 and beyond; Nielsen realisation in genus 1 (25 Nov 2026, `scripts/numerics/systole_genus2.py`)

Standard library, 0.2 seconds, asserting.
- Jenni's maximal genus-2 systole `2 arcosh(1 + √2) = 3.057142`, matching Fortier Bourque–Rafi's `L₁ ≈ 3.057`; the
  Bolza octagon (angles `π/4`) has area `4π = 2π(2g − 2)`.
- Exactly 24 Möbius maps permute the branch points `{0, ∞, ±1, ±i}` of `y² = x⁵ − x` (exact, Gaussian rationals); with
  `y ↦ −y`, the 48 automorphisms of the Bolza curve.
- Genus-1 orbit sums `ℓ₁ + ℓ_τ` and `ℓ₁ + ℓ_τ + ℓ_{1+τ}`: Hessian `L·g` (exact), strictly convex along 200 random
  geodesics, invariant under `S` and `ST` (`10⁻¹²`), minimised exactly at i (value 2) and ρ (value `2√3`), `10⁻⁴`.

## S45 stage 5(b): the two pinches in higher genus (25 Nov 2026, `scripts/numerics/systole_split.py`)

Standard library (imports S44's `schottky_theta.py`), about 80 seconds, asserting. Random period matrices, not
Jacobians.
- Block sums with all blocks of genus `≤ 3`: `|J|/|f₄²| ≤ 2·10⁻¹⁵` (1+1+1+1, 1+3, 2+2, 3+2, 2+2+1); generic
  `4.33·10⁻³` (genus 4), `1.19` (genus 5); 4+1 keeps `4.332538·10⁻³` to `10⁻⁹`; `J(Z₄ ⊕ τ) = J(Z₄)E₄(τ)²` to `10⁻⁹`.
- The hexagonal torus: `E₄(ρ) = 4·10⁻¹⁶`, `|J(Z₄ ⊕ ρ)| = 8.5·10⁻¹⁴` against `|J(Z₄ ⊕ i)| = 0.48`; `E₄(i) = 1.455763`.
- Φ: along `Z₄₄ = it`, `J/f₄² = 6.7·10⁻⁷, 2.9·10⁻⁸, 1.3·10⁻⁹, 5.4·10⁻¹¹` at `t = 2, 2.5, 3, 3.5` (`e^{−2πt}`), and
  `f₄ →` its genus-3 value to `10⁻⁶`.
- Failures recorded in the docstring: generic points too high (cusp-form decay); a genus-6 run stopped (one uniform
  truncation radius); the Φ rate first expected as `e^{−πt}`.

## S45 stage 5(a): the squeeze in genus 1, the Tate curve (25 Nov 2026, `scripts/numerics/systole_squeeze.py`)

Standard library (`decimal` for 60-digit checks), 0.1 seconds, asserting.
- `sys = 2π/log(1/|q|)` on the fundamental domain (300 points, `10⁻¹²`); `sys(iy) = 1/y` for `y = 10, 100, 1000`.
- Tate curve `y² + xy = x³ + a₄x + a₆`: discriminant `= q∏(1 − qⁿ)²⁴`, to `10⁻⁴⁰` (60 digits, 6 real `q`) and, in
  floats, to `10⁻¹³` times the size of the cancelling terms (12 real and complex `q`). A first run with a plain
  relative tolerance `10⁻¹²` failed at `q = 0.2` (relative error `10⁻⁸`, cancellation). `Δ/q → 1`: one node.
  `(j − 1/q − 744)/q = 196884` to within 1 at `q = 10⁻⁸` (a first, wrong tolerance on `jq` failed and is corrected).
- At `q = 0`: `y² + xy = x³` has exactly one singular point, `(0, 0)`, with Hessian `[[0, 1], [1, 2]]`, determinant
  `−1`: a node, tangents `y = 0`, `y = −x` (exact).
- Monodromy `τ ↦ τ + 1` = the transvection about the pinched cycle `[1]`; other primitive cycles have squared
  length `≥ y`.

## S45 stage 4: the critical points, upstairs and on the modular curve (25 Nov 2026, `scripts/numerics/systole_critical.py`)

Standard library, about 90 seconds, asserting. Sign changes of `sys − sys(p)` on small hyperbolic circles about `p`
(2 at a regular point, 4 at a saddle, 0 at an extremum):
- upstairs: 4 at i, 0 at ρ (all lower), 2 at 400 random points of the fundamental domain (interior, open arc,
  vertical sides). Off the arc the radius is `min(0.05, (|τ| − 1)/(4 Im τ))`; a first run with a fixed radius
  failed 0.03 from the arc, where the circle crossed the corner line;
- on the modular curve (quotient chart): S acts as `z ↦ −z` at i (exact), ST as a rotation by `2π/3` at ρ; on the
  quotient circle the count is 2 at i (regular) and 0 at ρ (maximum);
- orbifold count `1 − 1/2 + 1/3 = 5/6 = 1 − area/2π`, with the area `π/3` re-computed by quadrature (`10⁻⁹`);
  coarse count `1 + 1 = 2 = χ(S²)`;
- grid (step 0.01, 21 208 points): no local minimum; larger neighbours everywhere except at the two corners.

## S45 stage 3: the saddle at i (25 Nov 2026, `scripts/numerics/systole_saddle.py`)

Standard library, 0.3 seconds, asserting. Lengths `ℓ_(m,n) = |m + nτ|²/Im τ`, hyperbolic metric `g`.
- `Hess ℓ = ℓ·g` for every length function: exact in rational arithmetic (480 cases), and by central differences
  (step `10⁻⁴`, relative error `< 10⁻⁶`, 30 cases).
- Tying gradients: at i `(0, −1)`, `(0, 1)` (sum 0, rank 1); at ρ `(0, −4/3)`, `(∓2/√3, 2/3)` (sum 0, rank 2).
- Ties by brute force (`|m|, |n| ≤ 6`): 4 at i, 6 at ρ, 2 at 200 interior points, 4 at 50 points of the open arc.
- `sys(i eˢ) = e^{−|s|}` and `sys(tanh s + i sech s) = cosh s` (401 values each, `10⁻¹²`), both curves at hyperbolic
  distance `|s|` from i (`10⁻⁹`); the arc reaches `ρ + 1` at `s* = (log 3)/2`, where `sys = 2/√3`.

## S44 stage 7: after four, genus 5 (25 Nov 2026, `scripts/numerics/genus5_after_four.py`)

Standard library, about 2.5 min, asserting; imports `genus4_jacobian.py`, `schottky_theta.py`, `weil_jacobian.py`. Record: `docs/batches/S44-progress.md`, "Stage 7".
- Hyperelliptic genus-5 curve: Riemann residual `2.5·10⁻¹⁵`, single sign flips `≥ 0.71`; 66 of 528 even theta constants vanish.
- `|J⁽⁵⁾|/|f₄²| = 1.6·10⁻¹⁵` on it; on `diag(τ, Z₄)`: `1.5·10⁻¹⁵` with `Z₄` a genus-4 Jacobian, `1.0·10⁻²` with `Z₄` not.

## S44 stage 6: what the curve gives (25 Nov 2026, `scripts/numerics/curve_classes.py`)

Standard library, exact except the Hodge test, about 1.4 s, asserting; imports `shioda_inose.py`, `weil_classes.py`, `weil_jacobian.py`. Record: `docs/batches/S44-progress.md`, "Stage 6".
- `φ_*[C] = N(φ)[C]`, `φ_*W₂ = N(φ)²W₂`, `[C + φ(C)] = N(φ)θ∨²` for `φ = a + bσ`, `|a|, |b| ≤ 2`.
- On the curve's lattice: `U(H)`-invariants in `Λ⁴`: 1; `SU(H)`: 3; all 17 curve-built classes `U(H)`-invariant.
- Weil classes: `SU(H)`-invariant, `M·Re w = −4 Im w`; Hodge on `J(C)` (`|J_Z·x|/|x| ≤ 1.1·10⁻¹⁵`, control 3.3).

## S44 stage 5: Weil-type Jacobians `y² = x·h(x²)` (25 Nov 2026, `scripts/numerics/weil_jacobian.py`)

Standard library, about 7 s, asserting; imports `genus4_jacobian.py`, `schottky_theta.py`, `weil_classes.py`. Record: `docs/batches/S44-progress.md`, "Stage 5".
- `σ_*γ_j = (−1)^{j+1}γ_{7−j}` from period ratios (`10⁻¹²`); `M` integral symplectic, `M² = −1`, `[M, J_Z] = 10⁻¹⁵`; signature `(2, 2)`.
- `Re H` of signature `(4, 4)`; `det H = 1` (a norm): same discriminant class as S43 stage 6's family.
- Hyperelliptic (10 vanishing thetas), `|J|/|f₄²| = 2.3·10⁻¹⁶`; at `E_i⁴` `1.4·10⁻¹⁵`; at three Cayley points `5.7·10⁻⁷, 7.3·10⁻³, 2.3·10⁻³` (reduction-invariant).

## S44 stage 4: a genus-4 hyperelliptic Jacobian, numerically (25 Nov 2026, `scripts/numerics/genus4_jacobian.py`)

Standard library, about 23 s, asserting; imports `schottky_theta.py`. Record: `docs/batches/S44-progress.md`, "Stage 4".
- Of 128 intersection-sign patterns only the uniform ones satisfy Riemann's first relation (`≤ 10⁻¹²`; next `0.36`, `0.21`).
- `Ω J Ωᵀ = 0`, `Z = Zᵀ` to `10⁻¹²`; `Im Z > 0` for one orientation; exactly 10 of 136 even theta constants vanish.
- `|J|/|f₄²| ≈ 5·10⁻¹⁶` at both curves; off the locus `10⁻⁸–10⁻⁶` at `d = 10⁻²`, with `J(2d)/J(d) = 3.7–4.2`: order `≥ 2`.

## S44 stage 2: the Schottky form in theta constants, genus 1–5 (25 Nov 2026, `scripts/numerics/schottky_theta.py`)

Standard library, double precision, about 15 s, asserting. Record: `docs/batches/S44-progress.md`, "Stage 2".
- Genus 1 exactly: `½Σθ⁸ = E₄`, `½Σθ¹⁶ = E₄² = 1 + 480Q + 61920Q² + 1050240Q³`. Even characteristics 3, 10, 36, 136, 528.
- Genus 2: theta-constant `Θ_{E₈}` = direct sum over pairs of `E₈` vectors, to `3.7·10⁻⁹`.
- `|J|/|f₄²|`: `≤ 2.8·10⁻¹⁴` for `g ≤ 3`; `10⁻²–0.28` at coupled genus-4 points; `≤ 4·10⁻¹⁵` at genus-4 products and `i·1₄`.
- Genus 5: `3.3·10⁻⁵` coupled; `3·10⁻¹⁶` on `diag(Z₂, Z₃)`; `J(diag(τ, Z₄)) = E₈(τ)J(Z₄) ≠ 0`.

## S43 stage 8 addendum: the four-curve surface as hermitian matrices (25 Nov 2026, `scripts/numerics/four_curves_hermitian.py`)

Standard library, exact, about 1 s, asserting; imports helpers from `shioda_inose.py`, `special_cycles_theta.py`. Record: `docs/batches/S43-progress.md`, "Stage 8 addendum".
- `NS(E_i × E_i)` = hermitian 2×2 matrices over `ℤ[i]` (`β² = 2 det`, `θ` = identity); the four curves are `vv†` for `v = (1,0), (0,1), (1,1), (1,i)`.
- `θ^⊥` = the Pauli matrices (`σ_z = [E×0] − [0×E]`, `σ_x`, `σ_y` = the surface Weil classes), Gram `diag(−2,−2,−2)`, index 2.
- `#{θ·β = 0, β² = −2n} = r₃(n) = 12(H(4n) − 2H(n))`, `n ≤ 300`; elliptic curves = `vv†`, `v` primitive, `d ≤ 30`.
- `E_i × E_{Ni}`: `x² + N(y² + z²)` for `N = 1, 2, 4`.

## S43 stage 8: special cycles and theta series (25 Nov 2026, `scripts/numerics/special_cycles_theta.py`)

Standard library, exact (enumeration bounds in floating point, every vector checked exactly), about 12 s, asserting. Record: `docs/batches/S43-progress.md`, "Stage 8".
- `r₃(n) = 12(H(4n) − 2H(n))` for `n ≤ 1000`; `= 12H(4n)` for `n ≡ 1, 2 mod 4`; zero iff `n = 4^a(8b + 7)`.
- CM points of discriminant −4, −16, −64: `H = 1/2, 3/2, 7/2`; `{4i, 2i, i, −1/2 + i}` at −64.
- The 48 lines span `NS(X)` (rank 20, det −64); `h² = 4`, `h·L = 1`; each line meets 14 others.
- `N(d, s)`: `(0, −2)`: 0; `(1, −2)`: 48; `(2, −2)`: 656 = 336 + 320; `(0, −4)`: 7554; `(1, −4) = (3, −2)`: 12144; `(1, 0) = (2, 0)`: 0.

## S43 stage 7: the Hodge locus of a plane on the Fermat quartic fourfold (25 Nov 2026, `scripts/numerics/hodge_locus_plane.py`)

Standard library, exact over `ℚ` (rational model `Σ(x_p⁴ − x_q⁴)`, `P = {x_p = x_q}`), under a second, asserting. Record: `docs/batches/S43-progress.md`, "Stage 7".
- Surface and line: moduli 19, `T_cont` 18, period functional = indicator of 9 monomials, `T_L = T_cont`.
- `Y`: Jacobian ring `1, 6, 21, 50, 90, 126, 141, …`; `21 + 141 + 21 + 1 = 184`.
- `T_cont` has dimension 84; `T_cont · R₂` spans 140 of 141 in `R₆`; the period functional is the indicator of the 27 monomials with pair sums `(2,2,2)`.
- The 21 Hodge-locus conditions have rank 6; `T_P = T_cont`, dimension 84.

## S43 stage 6: Weil classes on abelian fourfolds with `ℚ(i)` of signature `(2, 2)` (25 Nov 2026, `scripts/numerics/weil_classes.py`)

Standard library, exact, about 3 s, asserting; imports helpers from `shioda_inose.py`. Record: `docs/batches/S43-progress.md`, "Stage 6".
- `dim 𝔲(H) = 16`, `dim 𝔰𝔲(H) = 15`; `tr(MJ) = −2(p − q)`, so `J ∈ 𝔰𝔲(H)` only for signature `(2, 2)`.
- `SU(H)`-invariants in `Λ², Λ⁴, Λ⁶`: 1, 3, 1 (`θ`; `θ², Re w, Im w`; `θ³`); `U(H)`-invariants 1, 1, 1; `M` acts on `w` by `4i`.
- Common Hodge classes at `J` and three Cayley points of `U(H)`: `H²` 16, 6, 1, 1; `H⁴` 36, 11, 3, 3; equal to the `SU(H)`-invariants.
- Products of `H²` classes common to all members span 1 (`θ²`): the Weil classes are the other 2.
- At `E_i⁴` (`ε = (1, 1, −1, −1)`): `w = −(a + ib) ∧ (a′ + ib′)`, surface Weil classes from the four curves; `w` Hodge only for `(2, 2)`.

## S43 stage 5: `E_i × E_{Ni}`, Shioda–Inose, Kummer, and four curves on `E_i⁴` (25 Nov 2026, `scripts/numerics/shioda_inose.py`)

Standard library, exact over `ℚ(i)`, under a second, asserting. Record: `docs/batches/S43-progress.md`, "Stage 5".
- `Z = diag(i, Ni)`, `N ≤ 8`: `ω₁ ∧ ω₂ = Ne₁₂ − ie₁₄ + Nie₂₃ − e₃₄`; Hodge classes `x₁₂ = Nx₃₄`, `x₂₃ = Nx₁₄` (rank 4).
- Intersection form `= −wedge` (orientation, Hodge index `(1, 3)`, `Ω·Ω̄ = 4N > 0`); `NS = U ⊕ ⟨−2N⟩²`, `T = diag(2N, 2N)`, `Ω = −(t₁ + it₂)`, index `4N²`, `q_NS = −q_T`.
- Schütt's formula gives `τ = i`, `τ′ = Ni`; `diag(8, 8)` only for `N = 4` (Shioda–Inose) and, doubled, `N = 2` (Kummer).
- `E_i⁴`, `(E_i × E_{4i})²`: Hodge classes in `H², H⁴, H⁶` = 16, 36, 16 = `C(4,p)²`; products of `H²` classes span `H⁴`.
- Four curves on the six pairs of factors of `E_i⁴`: 16 curves span the integral Hodge classes of `H₂` and their 120 sums those of `H₄` (elementary divisors all 1).
- `X × X`: 19 of 21 characters Hodge; `2 + 400 + 2 = 404`; `T ⊗ T` characters `(1111)∗(3333)`, `(3333)∗(1111)` linear of length 8.

## S43 stage 4: cycle classes of lines and planes by periods (25 Nov 2026, `scripts/numerics/linear_cycle_periods.py`)

Standard library, about 5 s, asserting. Record: `docs/batches/S43-progress.md`, "Stage 4".
- 48 lines (9 characters each), 960 planes (27 each), supported on Hodge characters and covering all 19 / 141.
- Coefficient matrices of rank 19 and 141 (mod `2³² + 81`), so 20 and 142 with `h`.
- `L·L′ = 1/4 − (1/4)∑ εε′ζ₈^{e−e′}` reproduces S41's 48 × 48 matrix (residual `2·10⁻¹⁶`, `W = −1/4`, `ε` = permutation sign).
- `P·P′ = 1/4 + (1/4)∑ εε′ζ₈^{e−e′}` equals the geometric intersection number for all 460,320 pairs; 33 / 299 / 627 per plane.

## S43 stage 3: Hodge characters of Fermat varieties (25 Nov 2026, `scripts/numerics/fermat_hodge_characters.py`)

Standard library, exact, under a second, asserting. Record: `docs/batches/S43-progress.md`, "Stage 3".
- `X_4^2`, `X_4^4`: 19, 141 Hodge characters, all linear. `X_6^2`, `X_6^4`: 85 and 1751, of which 24 and 750 not linear, all joins.
- For `n = 2, 4`, `d ≤ 24`: all Hodge characters linear iff `d = 4`, `d` prime or `gcd(d, (n+2)!) = 1` (Aoki).
- Fourfolds, `d ≤ 24`: every indecomposable Hodge character is quasi-decomposable (Shioda); first failure `d = 25`, exactly the standard characters `s_{5,i}`.
- `ξ₃₃`, `ξ₄₄` (and lift), `ξ₅₁`, `ξ₅₂` (lifted): Hodge, indecomposable, not quasi-decomposable.

## S42 stage 2(b): certified zeros off the line (25 Nov 2026, `scripts/numerics/epstein_certified_zero.py`)

Standard library (`decimal`, 45 digits, ball arithmetic), about 45 s, asserting. Record:
`docs/batches/S42-progress.md`, "Stage 2(b)".
- Evaluator: balls for `ζ(2)`, `L(3, χ₋₄)` contain `π²/6`, `π³/32`; three Euler–Maclaurin choices overlap at `0.7 + 20.5i`.
- The 13 zeros of `Z = ζL(χ₋₂₀) + L(χ₋₄)L(χ₅)` with `Re s > 1/2`, `Im s ≤ 100`: each the unique zero in a disc of
  radius `10⁻⁶` (Rouché, Cauchy estimates, `R₀ = 0.1`); first `0.93296969748541410476 + 15.66824953127847236i`.

## S42 stage 3(b4): theta inversion for `ψ` (25 Nov 2026, `scripts/numerics/psi_theta_inversion.py`)

Standard library, floating point, under a second, asserting. Record: `docs/batches/S42-progress.md`, "Stage 3(b4)".
- `S(t) = 8(4t)^{−3}S(1/(4t))` at `t = 0.2, 0.35, 0.5, 1, 1.7, 3` (relative `10⁻¹²`); `S(1) = S(¼)/8 = 0.086426028116274`.
- `f(1/x) = x³f(x)` for `f(t) = S(t/2)`.
- `Λ_ψ(1) = Λ_ψ(2) = ϖ²/π² = 0.696601964842838` (incomplete gamma series); `L(ψ, 1) = ϖ²/(4π)`, `L(ψ, 2) = ϖ²/8`.

## S42 stage 10: dictionary examples (25 Nov 2026, `scripts/numerics/dictionary_examples.py`)

Standard library, exact, under a second, asserting. Record: `docs/batches/S42-progress.md`, "Stage 10";
`docs/DICTIONARY.md`.
- `η(4z)⁶ = ½∑_{α ≡ 1 mod 2} α²q^{Nα}` to `n = 400` (coefficients `1, −6, 9, 10` at `1, 5, 9, 13`).
- `p = 5`: `π = −1 + 2i` primary, `ψ(π) = −3 − 4i`, trace `−6`, det `25`; `|a_p| ≤ 2p`, `a_p = 0` for `p ≡ 3 mod 4`, `p < 1000`.
- Conductor `(2)` of `ψ`, level 16; `r₂(n) = 4(1 ∗ χ₋₄)(n)`, `n ≤ 400`; `#ℙᵐ(𝔽_p) = 1 + ⋯ + pᵐ`.
- Hodge group `U(1)` of `T`: invariants `2 + 400 + 0 + 2 = 404` of `486` on `H⁴(X × X)`.

## S42 stage 9(d): Künneth bookkeeping for `H⁴(X × X)` (25 Nov 2026, `scripts/numerics/kunneth_count.py`)

Standard library, exact, instant, asserting. Record: `docs/batches/S42-progress.md`, "Stage 9(d)".
- Hodge numbers of `H⁴(X × X)`: `1, 40, 404, 40, 1`; `b₄ = 1 + 22² + 1 = 486`.
- Pieces `H⁰⊗H⁴ + H⁴⊗H⁰`, `NS⊗NS`, `NS⊗T + T⊗NS`, `T⊗T`: ranks `2, 400, 80, 4`, types matching type by type.
- Hodge classes `2 + 400 + 0 + 2 = 404 = h^{2,2}`; `2 + ρ² + d`: Fermat `(20, 2)` 404, generic `(1, 1)` 4.
- Worked example: `(1, 0) = (½, i/2) + (½, −i/2)`, `φ_A(1, 0) = −i`.

## S42 stage 8: the Fermat quartic fourfold (25 Nov 2026, `scripts/numerics/fermat_fourfold.py`)

Standard library, exact, about 17 s (imports `s42_evidence.py`), asserting. Record:
`docs/batches/S42-progress.md`, "Stage 8".
- (a) `P·P = d² − 3d + 3`, `P·P′ = 2 − d` from Chern classes (`7, −2` at `d = 4`; `3, −1` at `d = 3`); the 720
  groups of four planes summing to `H²` and `H²·P = 1` force `(v₀..v₃) = (0, 1, −2, 7)`; `∑P = 240H²`.
- (b) 183 characters (21/141/21); Weil's formula exact at the 21 primes `p ≡ 1 mod 4 < 200`; level 3:
  `j(a) = p²(2/p)^{n₁(a)}`; `#Y = 1 + p + p³ + p⁴` at `p ≡ 3 mod 4`; `t = (142, 0, 42, 0)` from characters equals
  the plane-lattice character; 46/92/142.
- (c) type `(3,1)`: `j(a) = pπ²(2/p)^{n₁(a)}`, type `(1,3)` the conjugate; `s = 15 + 6(2/p)`.
- (d) Euler factors of `L(H⁴(Y), s)` against `ζ(s−2)⁴⁶L(s−2,χ₋₄)⁴⁶L(s−2,χ₈)²⁵L(s−2,χ₋₈)²⁵L(η(4z)⁶, s−1)¹⁵
  L(η(4z)⁶⊗χ₈, s−1)⁶`, degree 184, all 167 odd `p < 1000` (87 via exact Jacobi sums over `𝔽_{p²}`, where
  `Frob_p²` is `p⁴` on all 183 eigenlines); pole orders 46/92/142.
- (e) plane lattice: Smith normal form of the 960 × 960 Gram matrix over `ℤ/2⁸` (packed rows): valuations
  `0¹⁰⁰1²2⁴3³⁰4⁴5²`; a rank-142 principal minor of determinant `2¹²⁸`; so `det L = 2¹²⁶`. Runtime of the whole
  script about 17 s.

## S42 stage 7: gluing on the Fermat quartic (25 Nov 2026, `scripts/numerics/fermat_glue.py`)

Standard library, exact, about 3.5 s (imports `fermat_quartic_ns.py`), asserting. Record:
`docs/batches/S42-progress.md`, "Stage 7".
- Span of the 48 lines: rank 20, even, signature `(1, 19)`, `det −64`, `1¹⁸·8²`, `A_NS = (ℤ/8)²`.
- Of 4 reduced even binary forms of det 64 only `diag(8, 8)` has discriminant form `−q_NS`; 16
  anti-isometries.
- `NS ⊕ T + glue`: even, `det −1`, signature `(3, 19)`; `σ : x₀ ↦ ix₀` glued with `ι` preserves it.
- Hodge classes in `T ⊗ T`: pure integral `8ℤ[ι]` (`c = 64`); `T ⊗ T`-parts `ℤ[ι]` (`c = 1`); with `½G·G ≤ 24`:
  0 and 69 classes.

## S42 stage 6(c): Pham's polyhedron (25 Nov 2026, `scripts/numerics/pham_polyhedron.py`)

Standard library, under a second, asserting. Record: `docs/batches/S42-progress.md`, "Stage 6(c)".
- `μ₄ ∗ μ₄ ∗ μ₄`: 12, 48, 64 cells; Smith normal forms all 1; `H₀ = ℤ`, `H₁ = 0`, `H₂ = ℤ²⁷`.
- `μ₄³` on `H₂` (Hopf trace formula): each character in `{1,2,3}³` once; `27 = 21 + 6`.
- `∫_Δ du dv/t³ = Γ(1/4)³/(16Γ(3/4)) = ϖ²/(2√2) = 2.43074525691989325830…` (50 digits); by Gamma-free
  quadrature `(ϖ/2)(ϖ/√2)` to `10⁻¹²`; Pham's cycle closed, period `(1 − i)³ϖ²/(2√2) = −ζ₈ϖ²`.

## S42 stage 6(b): Jacobi sums and the Fermat quartic (25 Nov 2026, `scripts/numerics/fermat_jacobi.py`)

Standard library, exact in `ℤ[i]`, under a second, asserting, all odd `p < 200`. Record:
`docs/batches/S42-progress.md`, "Stage 6(b)".
- `#X(𝔽_p) = 1 + p + p² + ∑_{21 a} j(a)` with exact Jacobi-sum terms, `|j(a)| = p` (`p ≡ 1 mod 4`);
  `#X(𝔽_p) = (p + 1)²` (`p ≡ 3 mod 4`); against the point count.
- `π = −χ(−1)J(χ, χ)` primary of norm `p`, `χ = (·/π)₄`; `j(1,1,1,1) = J(χ,χ)² = π² = ψ(π)`;
  `j(1,1,1,1) + j(3,3,3,3) = a_p(η(4z)⁶)`.
- Level 2: `j(a) ∈ p·{±1, ±i}`, sum `p(4 + 3χ₋₄ + 6χ₈ + 6χ₋₈)(p)`;
  `#X(𝔽_p) = 1 + p² + p(5 + 3χ₋₄ + 6χ₈ + 6χ₋₈)(p) + a_p(η(4z)⁶)`. Example `#X(𝔽₁₃) = 128`.

## S42 stage 5(c): `E₈ ⊕ E₈` against `D₁₆⁺` (25 Nov 2026, `scripts/numerics/e8e8_d16.py`)

Standard library, under a second, exact, asserting. Record: `docs/batches/S42-progress.md`, "Stage 5(c)".
- Degree 1: both theta series are `E₄² = 1 + 480q + 61920q² + 1050240q³ + …` (norms `≤ 20`).
- Degree 2 on roots: inner products `−2..2` occur `480, 26880, 175680, 26880, 480` times in both.
- Degree 3 on roots: all 49 Gram matrices of root triples have equal counts.
- Degree 4 on roots, `r_4` at the Cartan matrices `A₁⁴, A₂A₁², A₂², A₃A₁, A₄, D₄`: `E₈ ⊕ E₈`
  `9064742400, 1799884800, 399974400, 203212800, 11612160, 7257600`; `D₁₆⁺` `8858304000, 1861816320,
  369008640, 192890880, 16773120, 2096640`; differences `5160960·(40, −12, 6, 2, −1, 1)`. The `A₁⁴`
  values are those of Dalla Piazza–Girola–Cacciatori, Table 1.

## S42 stage 5(a): the Siegel tower of `ℤ[i]` and `ℤ[ρ]` (25 Nov 2026, `scripts/numerics/siegel_tower_gauss.py`)

Standard library, under a second, exact, asserting. Record: `docs/batches/S42-progress.md`, "Stage 5(a)".
- Degree two: `r_2(T) = ∑_γ #{α : Nα = a, α ∣ γ}` (`Nγ = ac`, `tr γ = 2b`) against direct enumeration,
  `a, c ≤ 25`, 29,296 matrices per ring; support on `det T = m²` (`ℤ[i]`), `3m²/4` (`ℤ[ρ]`).
- `Φ`: `r_2(diag(a, 0)) = r_L(a) = 4∑χ₋₄(d)`, `6∑χ₋₃(d)`, `a ≤ 400`.
- Degree three: all Gram matrices of triples of norm `≤ 5` are singular; `r_3(Gram(α, β, α + β)) =
  r_2(Gram(α, β))`, `a, c ≤ 10`.
- Koecher–Maass, `n ≤ 40`: `∑_{[T]} r_2/ε = σ(n)`; the conductor-`f` layer is `ψ_K(f)a_K(n/f)`;
  `σ(n) = ∑_{f∣n}ψ_K(f)a_K(n/f)` for `n ≤ 2000`.

## S42 stage 4: periods (25 Nov 2026, `scripts/numerics/lemniscate_periods.py`)

Standard library, under a second, asserting to `10⁻⁶⁰`. Record: `docs/batches/S42-progress.md`, "Stage 4".
- `ϖ = π/AGM(1, √2) = 2.622057554292119810464839589891…`; `Γ(1/4) = 3.625609908221908311930685155867…`
  (Stirling) with `Γ(1/4)² = 2ϖ√(2π)`; `γ = 0.5772156649015328606…` (Euler–Maclaurin).
- Root number `+1` for `ψ, ψ³, ψ⁵` (level 16) and `χ₄, χ₈, χ₁₂` (level 4).
- 42 critical values `L(f, m) = r·ϖ^{k−1}/π^{k−1−m}`, `r ∈ ℚ`: `ψ`: `1/4, 1/8`; `ψ³`: `12, 2, 1/4, 1/24,
  1/96, 1/320`; `ψ⁵`: `12096, 1056, 52, 2, 1/12, 1/120, 1/480, 13/20160, 11/53760, 1/15360`; `χ₄`: `1/10,
  1/12, 1/24, 1/60`; `χ₈`: `12/5, 8/7, 1/3, 1/12, 1/48, 1/180, 1/630, 1/2100`; `χ₁₂`: `24192/65, 1152/11,
  16, 16/9, 1/6, 1/60, 1/360, 1/1260, 1/3780, 1/11340, 1/34650, 1/107250`. Exact: the functional
  equation on the rationals; the edges are Hurwitz's numbers.
- `L(ψ², m)`: `3/10, 1/6, 1/16, 1/48`; `L(ψ⁴, m)`: `−84/5, −24/7, −1/3, 0, 1/96, 1/240, 1/720, 1/2240`
  (same normalisation).
- `η(i) = Γ(1/4)/(2π^{3/4}) = 0.76822542232605665900…`, `η(i)⁴ = ϖ²/(2π²) = Λ(η(4z)⁶, 1) =
  Λ(η(4z)⁶, 2) = 0.3483009824…`; `Δ(i) = ϖ¹²/(64π¹²)`; `E₄(i) = 3ϖ⁴/π⁴`; `E₄(i)³ = 1728Δ(i)`.
- Kronecker at `z = i`: `E*(i, s) = 1/(s − 1) + C + O(s − 1)`, `C = γ − log(4π|η(i)|⁴) =
  γ − log(2ϖ²/π) = −0.8991203010720860017…` (theta integral with `E₁` by continued fraction and by
  series).

## S42 stage 3(c): positivity of `θ₄` and `L(ψ², 3) ≠ 0` (25 Nov 2026, `scripts/numerics/gauss_theta_positivity.py`)

Standard library, under two seconds, asserting. Record: `docs/batches/S42-progress.md`, "Stage 3(c)"; the Lean
proof is `tau-track/TauTrack/HeckeCharacters/GaussNonvanishingReal.lean`.
- `N₄(1) = ∑|α|⁴e^{−π|α|²} = 0.2029880903 ≤ (25/4)e^{−π} = 0.2700870 < 8e^{−π} = 0.3457113`.
- The steps of the Lean proof: `n² ≤ 4^{n−1}` (`n ≤ 200`), `e^π ≥ 20`, `n²e^{−πn} ≤ e^{−π}5^{−(n−1)}` at
  integers (false at `n = 3/2`), the term bound at `a + bi` for `|a|, |b| ≤ 30`, `∑5^{−|a|} = 3/2`
  (exact partial sums).
- `θ₄(t) > 0` at 400 points of `[0.05, 20]`; `θ₄(1) = 0.143191`; the bounds of results 2–4 hold on the
  grid; `θ₄(1/t) = t⁵θ₄(t)` for `1/4 ≤ t ≤ 4` (relative `10⁻⁸`).
- 45 digits: `Λ₄(3) = ϖ⁴/(3π⁴) = 0.16175143247430103582…` (exact termwise integrals); completed
  `L(ψ², 3) = ϖ⁴/(2π⁴) = 0.2426271487…`.
- `Λ₄(σ) > 0` for `σ = −6, −5.5, …, 11` (Simpson), symmetric under `σ ↦ 5 − σ`, minimum
  `Λ₄(5/2) = 0.1580836819`.

## S42 stage 3(a): harmonic twists and Hurwitz numbers (25 Nov 2026, `scripts/numerics/harmonic_twists.py`)

Standard library, under a second, asserting. Record: `docs/batches/S42-progress.md`, "Stage 3(a)".
- `∑_{Nα=n} α^k = 0` unless `4 ∣ k`; for `k = 4, 8, 12`, `a_n = ¼∑α^k` is multiplicative with the Hecke
  relations of weight `k + 1` (`n ≤ 400`, exact).
- `L(ψ², s) = (1 + 4·2^{−s})L(χ₄, s)`, `L(ψ⁴, s) = (1 − 16·2^{−s})L(χ₈, s)` (coefficients, exact).
- Hurwitz, 45 digits: `∑′α^{−4} = ϖ⁴/15 = 3.151212002153897538…`, `E₁, E₂, E₃ = 1/10, 3/10, 567/130`.
- `L(χ₄, s)`, `s = 1, 2, 3, 4`: `ϖ⁴/(10π³)`, `ϖ⁴/(12π²)`, `ϖ⁴/(24π)`, `ϖ⁴/60` (45 digits).
  `L(ψ², 3) = ϖ⁴/(16π) = 0.9403705628874396092620230817…`.
- Rankin: `∑_{n≤x} a_n(η(4z)⁶)²/x³` over `ϖ⁴/(48π²) = 0.099776`: `1.0017` (`x = 20000`), `1.0032`
  (`x = 60000`).
- The values of `L(χ₈, s)` and `L(χ₁₂, s)` seen here in exploration are asserted in stage 4
  (`lemniscate_periods.py`).

## S42 stage 2: zeros of the Epstein zeta function of `x² + 5y²` (25 Nov 2026, `scripts/numerics/epstein_offline_zeros.py`)

Standard library, double precision, about 27 seconds, asserting. Record: `docs/batches/S42-progress.md`,
"Stage 2". `Z = A + B`, `A = ζ·L(χ₋₂₀)`, `B = L(χ₋₄)·L(χ₅)`. Method: Euler–Maclaurin for
`∑(20m + r)^{−s}`; Hardy functions on the line (step 0.005); argument principle on
`[−1, 2] × [0.05, 100]` (step 0.004, largest phase step 0.08); Newton's method and circles of winding
number 1 for the zeros off the line.
- Zeros in the box: `A` 105, `B` 104, `Z` 105. On the line: 105, 104, 79.
- `Z` has 26 zeros off the line (13 pairs `s`, `1 − s̄`), none with `Re s ≥ 1`. First:
  `0.9329696975 + 15.6682495313i` (mpmath, 30 digits: `0.93296969748541410476 + 15.668249531278472362i`),
  where `A = −B = 0.151124 + 0.921092i`.
- Functional equation of `Z` checked to `6·10⁻¹³` at five points.

## S42 stage 1(a): class groups of forms (25 Nov 2026, `scripts/numerics/epstein_class_group.py`)

Standard library, under a second, asserting. Record: `docs/batches/S42-progress.md`, "Stage 1(a)".
- Reduced forms for the 50 discriminants `−100 ≤ D < 0` (132 forms); class numbers equal Dirichlet's
  formula (fundamental `D`) and the formula for orders. `h(D)` for fundamental `D`: `−3:1 −4:1 −7:1
  −8:1 −11:1 −15:2 −19:1 −20:2 −23:3 −24:2 −31:3 −35:2 −39:4 −40:2 −43:1 −47:5 −51:2 −52:2 −55:4 −56:4
  −59:3 −67:1 −68:4 −71:7 −79:5 −83:3 −84:4 −87:6 −88:2 −91:2 −95:8`.
- `∑_Q r_Q(n) = w(1 ∗ χ_D)(n)` (31 fundamental `D`, `n ≤ 400`); genus characters
  `∑_Q χ(Q)r_Q(n) = w(χ_{D₁} ∗ χ_{D₂})(n)` (18 pairs).
- `D = −23, −31, −59`: `(r_{Q₀} − r_{Q₁})/2` multiplicative, `a_p = #roots(f mod p) − 1`
  (`f = x³ − x − 1`, `x³ + x + 1`, `x³ + 2x + 1`), `p ≤ 400`; for `−23` equal to `η(z)η(23z)`.
- `θ_{Q̃}(1/t) = t·θ_{Q̃}(t)` for every reduced form (floating point, `10⁻¹⁵`).
- Part F (stage 1(c)), `D = −20`: residue of each partial zeta function `2π/(w√20) = 0.702481`, of
  `ζ_K` `π/√5 = 1.404963`; `L(1, χ₋₄) = π/4`, `L(1, χ₅) = 2 log φ/√5`, product
  `π log φ/(2√5) = 0.338042` (sums over `2·10⁵` periods, tolerance `10⁻⁶`).

## S42 evidence (25 Nov 2026, `scripts/numerics/s42_evidence.py`)

Standard library, about 6 seconds, asserting. The full record is `docs/batches/S42-evidence.md`.
- Degree-two theta series of `ℤ[i]`: `r(a b; b c) = #{α : Nα = a, α ∣ b ± i√det}` (0 unless the
  determinant is a square); 14,667 matrices, exact.
- `D = −20`: `r_{x²+5y²} ± r_{2x²+2xy+3y²} = 2(1 ∗ χ₋₂₀)`, `2(χ₋₄ ∗ χ₅)`; `D = −23`:
  `θ_{x²+xy+6y²} − θ_{2x²+xy+3y²} = 2η(z)η(23z)`; `n ≤ 300`, exact.
- `ϖ = π/AGM(1, √2) = 2.62205755429211981046…`; `L(η(4z)⁶, 2) = ϖ²/8 = 0.85939822725254660343…`,
  `L(η(4z)⁶, 1) = ϖ²/(4π)`, `E₄(i) = 3ϖ⁴/π⁴`; 45 digits. Method: the Mellin integral split at
  `y = 1/4` with `f(−1/(16z)) = i(4z)³f(z)`.
- Fermat quartic fourfold `Y ⊂ ℙ⁵`: 960 planes, Gram matrix (`7`, `−2`, `1`, `0`) of rank 142, positive
  definite, row sums 240; Galois character `(142, 0, 42, 0)`; 46 / 92 / 142 classes over ℚ / ℚ(i) /
  ℚ(ζ₈); `#Y(𝔽_p) = 1 + p + p² + p³ + p⁴ + p²(t(p) − 1) + s(p)·p·a_p(η(4z)⁶)` with `s = 21, 0, 9, 0`
  for `p ≡ 1, 3, 5, 7 mod 8`, exact at the 45 odd primes below 200.

## S51 stage 2: the rank ladder to 25 digits; root numbers; saturation (26 Nov 2026, `scripts/numerics/rank_ladder_heights.py`)

mpmath at 50 digits (heights at 90, with a rerun at 130); exact rationals for the points, the resultants, the bound
on `φ` and the search; about 7 seconds; asserting (A–I). Record: `docs/batches/S51-progress.md`, stage 2.
- Exact: `Δ = −11⁵, 37, 389, 5077`; the resultant of the doubling forms is `Δ²`; the gcd of `#E(𝔽_p)` over odd good
  `p < 60` is `5, 1, 1, 1`.
- Root numbers: `F(1/(t√N)) = w·t²·F(t/√N)` at `t = 5/4` to `6·10⁻⁴⁵`, `2·10⁻³⁷`, `9·10⁻³³`, `2·10⁻³⁰` with
  `w = (−1)^r`; the other sign fails; `w = a_N`.
- `G_r` by its series (from the Mellin transform `Γ(s)/s^r`), against the integral to `10⁻³⁰` (`r = 1, 2, 3`) and
  against `E₁` to `10⁻⁴⁰`. The series at `k < r` of the right parity: `−5·10⁻³⁷` (389a1), `−1·10⁻³⁸` (5077a1).
- `Ω` by quadrature on each real component; equal periods on the two components and `Ω = 2π/AGM` for `Δ > 0`, to
  `10⁻³⁵`.
- Heights by `ĥ = h + Σ 4^{−(n+1)}φ(x(2ⁿP))` (70 terms; stable to `10⁻⁴⁰` at 90 terms and 130 digits); coprimality of
  the doubling forms for eight exact doublings; the first eight terms equal `h(2⁸P)/4⁸` to `10⁻⁴⁵`.
- `L^{(r)}(1)/r! = Ω·R·∏c_p/#T²` to relative `2·10⁻³⁷`, `3·10⁻³⁸`, `9·10⁻⁴¹`, `4·10⁻⁴³`; LMFDB to `10⁻¹⁵`;
  Buhler–Gross–Zagier (5077a1) to `10⁻²⁵`.
- Saturation: bounds on `φ` over the real points on 20000 intervals per chart, exact; search to `H = 2, 2, 16`;
  every point with `ĥ ≤ B` in the span; least heights `0.0511`, `0.3270`, `0.6682`.
- `R((−3, 0), (−2, 3), (−1, 3)) = 4R` on 5077a1 to `10⁻²⁴`.

## S51 stage 3: poles count cycles on products of two elliptic curves (26 Nov 2026, `scripts/numerics/poles_count_cycles.py`)

Integers and rationals for A–D; numpy point counts for E; 27 seconds; asserting (A–E). Record:
`docs/batches/S51-progress.md`, stage 3.
- `a_p(11a1) = a_p(11a3)` for `p < 200`, `p ≠ 11`; the vectorised count agrees with the direct count below 200.
- Vélu: `11a3/⟨(0, 0)⟩ = [0, −1, 1, −10, −20]`, kernel of order 5.
- Frobenius: at `p = 3` the polynomial of `α_iβ_j/p` for 11a1 × 37a1 has no cyclotomic factor; for 11a1 the fields
  are `ℚ(√−11)` (`p = 3`) and `ℚ(√−19)` (`p = 5`), and at every ordinary `p < 30` the only cyclotomic factor for
  `E × E` is `(T − 1)²`; for `E_i`, `ℚ(√−3)` at 3 and `ℚ(i)` at every split `p < 200`, `a_p = 0` at every inert one.
- Gram determinants `−1`, `2·deg f` (checked for degrees below 30), `−4`; `Δ·Γ_i = 2` by counting fixed points
  over `𝔽₅, 𝔽₁₃, 𝔽₁₇`; conjugation `Γ_i ↦ 2h + 2v − Γ_i` is an isometry with invariants of rank 3.
- Means of `a_p a′_p/p` over the primes below `10⁵`: `−0.0062` (11a1 × 37a1), `0.9914` (11a1 × 11a1), `0.9982`
  (`E_i × E_i`), `2.0013` (`E_i × E_i`, `p ≡ 1 mod 4`); tolerances `0.051, 0.051, 0.072, 0.102` (five standard
  errors). Statistical.

## S51 stage 4(a): a complete 2-descent at conductor 11 (26 Nov 2026, `scripts/numerics/descent_11a.py`)

Standard library, integers and rationals only, 0.1 seconds, asserting (A–G). Record: `docs/batches/S51-progress.md`,
stage 4(a).
- The field `ℚ(β)`, `β³ − 2β² + 2 = 0`: discriminant `−44`; `f = X³ − 4X² + 16` (11a3) has the root `2β` and
  discriminant `−2⁸·11`; Minkowski's bound below 2.
- `N(β − 1) = −1`, `N(β + 1) = 1`, `N(β) = −2`, `β³ = 2(β − 1)(β + 1)`; `β − 1` is a non-residue at `(13, β − 7)`
  and `1 − β` at `(7, β − 5)`; the classes of square norm among the 8 are `1` and `1 − β`.
- Modulo `β⁷`: 64 units, 4 squares, 16 classes.
- `f(X)` is a square in `ℚ₂` for `X ≡ 0 (mod 4)` and `X ≡ 5 (mod 8)` (96 residues modulo `2⁸`), and for
  `X = u/4^k`, `u ≡ 1 (mod 8)`; the classes of `X − θ` are `1` and that of `5 − θ`; the torsion points `X = 0, 4`
  have trivial class.
- `1 − β` is not a square in `ℚ₂(β)` and not in the class of `5 − θ`.
- The cubic of 11a1, `X³ − 4X² − 160X − 1264`, has the root `−14β + 8β²`.

## S51 stage 5(d): the leading coefficient at the pole for `E × E` over `𝔽_p` (26 Nov 2026, `scripts/numerics/artin_tate_products.py`)

Standard library, integers and rationals only, under a second, asserting (A–E). Record: `docs/batches/S51-progress.md`,
stage 5(d).
- `a_p` by point counts for `E_i : y² = x³ − x` (`p = 5, 13, 17, 29, 37`) and 11a1 (`p = 3, 5, 7, 13, 17, 19, 23`);
  `#E(𝔽_{p²}) = p² + 1 − (a² − 2p)` by a direct count over `𝔽_{p²}` for `p ≤ 13`.
- The trace formula for `E × E` at `k = 1, …, 4`, with the eigenvalues `p, p, p, p, α², ᾱ²` on `H²`.
- `P₂(T)/(1 − pT)⁴` at `T = 1/p` is `(4p − a²)/p`, not zero: a pole of order exactly 4.
- The index `n = [End_{𝔽_p}(E) : ℤ[π]]` by the torsion test (`E[n] ⊂ E(𝔽_p)` when `π ≡ 1`, the same for the twist
  when `π ≡ −1`): `2, 2, 4, 2, 6` for `E_i` (`n = |d|` for `p = c² + d²`, `|disc End| = 4`), and `1` at all seven
  primes for 11a1 (`|disc End| = 11, 19, 24, 36, 64, 76, 91`).
- So `(4p − a²) = n²·|disc End|`, and the Artin–Tate formula gives `#Br(E × E) = n²`: `4, 4, 16, 4, 36` for `E_i`,
  `1` for 11a1 at those primes.
- Added with stage 6 (block F): for `E_i × 11a1`, not isogenous at `p = 3, 5, 7, 13, 17`, the polynomial of the
  four products `α_iβ_j` at `T = 1/p` is `(a − a′)²/p`, so `#Br = (a − a′)² = 1, 9, 4, 4, 16` (Milne's corollary).

## S51 stage 7: the Eisenstein split by modular symbols (26 Nov 2026, `scripts/numerics/eisenstein_split.py`)

Integers and rationals; mpmath (30 digits) for the cross-checks F and G only. 13 seconds, asserting (A–I).
Record: `docs/batches/S51-progress.md`, stage 7.
- Manin symbols on `P¹(𝔽_N)` at `N = 11, 23, 37, 389`: rank `M* = 2g + 1 = 3, 5, 5, 65`; `T_q δ = (q + 1)δ`;
  `T₂`, `T₃`, `ι` commute. The characteristic polynomial of `T₂` on `H¹` is `P²`: `x + 2`; `x² + x − 1`; `x(x + 2)`;
  degree 32 with `x + 2` a simple factor.
- The Eisenstein functional (the Hecke-equivariant projection onto `ℚδ`) has denominator exactly
  `n_N = 5, 11, 3, 97`; `P(3) = 5, 11, 15, 1135540588000` is divisible by `n_N`; at 389, `P(3) = 5·227108117600`
  and 97 divides the second factor.
- `L(E, 1)/Ω = |φ⁺(∞)|/(2·gcd on closed symbols)`: `1/5` (11a1), `0` (37a1), `1/3` (37b1), `0` (389a1), exactly;
  `0.2` and `0.3333…` numerically to `10⁻²⁵`.
- The isogeny class 11a: `Ω(11a3) = 5·Ω(11a1) = 25·Ω(11a2)` to `10⁻²⁵`; `Δ = −11⁵, −11, −11`, `a₁₁ = 1`;
  `#E(𝔽₃) = 5`; `(5, 5)` on 11a1 and `(0, 0)` on 11a3 have order 5; `Ω·c₁₁/#T² = 0.25384186085591068434` for the
  three.
- `Φ_N` (Dedekind–Rademacher, by Dedekind sums through the reciprocity law): integral on 60 elements, additive on
  30 products, odd, onto `ℤ`, `Φ_N(T) = −n_N`, `Φ_N(1 0; −N 1) = n_N`; equal to
  `r_N(log η(γτ) − log η(Nγτ) − log η(τ) + log η(Nτ))/(2πi)` to `10⁻²⁰` on three elements per level.
- Modulo `n_N`, on Manin symbols: `v_Φ` (odd) and `v_log` (even) satisfy the relations;
  `T_q v_Φ = (q + 1)v_Φ` and `T_q v_log = (q + 1)v_log + (q − 1)·log q·δ` for `q = 2, 3, 5, 7`; `Φ_N` modulo `n_N`
  is not a function of `±d` modulo `N`.
- 11a1 modulo 5 and 37b1 modulo 3: `φ⁺ ≡ 2δ`; `(φ⁺ − 2δ)/n ≡ κ·v_log` (`κ = 3, 1`); `φ⁻ ≡ v_Φ`.

## S51 stage 8: certificates of independence (26 Nov 2026, `scripts/numerics/rank_lower_certificates.py`)

Standard library, integers only, under a second, asserting (A–D). Record: `docs/batches/S51-progress.md`, stage 8(a). The
Lean files check each number again in the kernel.
- Discriminants 37, 389, 5077; the points `(0, 0)`; `(0, 0), (−1, 1)`; `(−2, 3), (−1, 3), (0, 2)` lie on the curves.
- Torsion: `#E(𝔽_p)` = 5, 7 at `p = 2, 3` for 37a1; 5, 13 at `p = 2, 7` for 389a1; 5, 7 at `p = 2, 3` for 5077a1;
  `p·#E(𝔽_p)` and `q·#E(𝔽_q)` coprime in each case.
- Parity certificates `(p, m, T, e)` with `T` of order 2 and `m·P̄_i = e_i·T`: for 389a1, `(3, 3, (2, 1), (0, 1))`
  and `(17, 6, (5, 8), (1, 1))`; for 5077a1, `(5, 5, (0, 2), (1, 0, 1))`, `(11, 9, (5, 5), (0, 0, 1))`,
  `(13, 9, (4, 6), (1, 1, 0))`. The vectors `e` are independent modulo 2.
- The search over good primes below 60 (least `m` for each `T` of order 2), printed.
- Block E (stage 8(b)): for 5077a1 and the 20 primes below 200 at which `E(𝔽_p)` has even order and cyclic
  2-part, the functional `R ↦ (#E/2)·R` gives vectors of rank 3 modulo 2 for `(−2, 3), (−1, 3), (0, 2)` and of
  rank 2 for `(−3, 0), (−2, 3), (−1, 3)`, all killing `(1, 1, 0)`; `(−3, 0) + (−2, 3) = 2·(1, −1)` over `ℚ`; and
  `(−2, 3) = (−3, 0) − 2(−1, 3) − 2(0, 2)`, so the Lean triple and stage 2's basis generate the same group.

## S51 stage 9(a): a complete 2-descent for 37a1 (26 Nov 2026, `scripts/numerics/descent_37a.py`)

Run with a Python with numpy and mpmath (`scripts/requirements.txt`); mpmath at 60 digits for the real roots and to
propose square roots; every square root is checked by exact multiplication in `ℤ[θ]`. Under a second, asserting (A–K). Record:
`docs/batches/S51-progress.md`, stage 9(a).
- Models: `Δ = 37`; `y′² = x³ − x + 1/4` (disc `37/16`); `θ = 2x` satisfies `θ³ − 4θ + 2` (disc 148);
  `Y² = X³ − 16X + 16` (disc `2⁸·37`).
- The field: `𝓞_K = ℤ[θ]`, three real roots `−2.2143, 0.5392, 1.6751`; Minkowski's bound `2.7035 < 3`;
  `N(θ) = −2`, `2 = ηθ³` with `η = 15 − 2θ − 4θ²` of norm `−1`.
- `v_𝔭(α) = v₂(N α)` for all 2196 nonzero `α` in `[−6, 6]³`.
- Units `θ − 1`, `θ² − 3` of norm 1; signs of `−1, θ − 1, θ² − 3`: `(−,−,−), (−,−,+), (+,−,−)`, independent over
  `𝔽₂`; regulator of `⟨θ − 1, θ² − 3⟩` is `1.66233652077`.
- Levels 16, 8, 4, 2 (unramified outside 2; even at `𝔭`; square norm; positive at the smallest root); the 16
  representatives are distinct square classes.
- `E(ℝ)`: signs `(+, −, −)` on the bounded component, `(+, +, +)` on the other.
- `μ(nP)`, `P = (0, 0)`, `n = 1..8`: `[θ² − 3]` for odd `n`, trivial for even `n`; `(−2θ)(θ² − 3) = (θ² − 2)²`.
- Modulo `θ⁷ = (8, 4θ, 4θ²)`: 64 units, 4 square residues, 16 classes; `θ² − 3` is not a 2-adic square.
- Block K (stage 9(e)(ii), the Lean certificate): `f(1/4) = 1/64`, `f(3/8) = −37/512` exactly; the roots of
  `f = x³ − x + 1/4` are `−1.1071599, 0.26959444, 0.83756544` (60 digits; the middle one is `0.0196` above `1/4`);
  `0 − T` has signs `(+, −, −)` there.

## S51 stage 9(d)(i): complete 2-descents for 389a1 and 5077a1 (27 Nov 2026, `scripts/numerics/descent_389_5077.py`)

Run with a Python with numpy and mpmath (`scripts/requirements.txt`). mpmath, at 50 digits, is used only to propose square roots,
and each one is checked by exact multiplication in `ℤ[θ]`. Real roots are bracketed in rationals to width
`2⁻¹³³`, and signs are exact. Non-squares are certified by a degree-one prime at which the element is a quadratic
non-residue. Under a second, asserting (A–I). Record: `docs/batches/S51-progress.md`, stage 9(d).
- Models: `Δ = 389` and `5077` (prime). `y′² = f(x)` has disc `q/16`, and `θ = 2x` satisfies
  `θ³ + 2θ² − 8θ + 2` (disc `1556 = 4·389`) and `θ³ − 28θ + 50` (disc `20308 = 4·5077`). Both are Eisenstein
  at 2, so `𝓞_K = ℤ[θ]`.
- Real roots: `−4.0806, 0.2708, 1.8098` and `−6.0249, 2.1316, 3.8932`. Minkowski's bound: `8.7658` and
  `31.668`.
- `(2) = 𝔭₂³`, with `𝔭₂ = (θ)` and `(θ − 2)` respectively (norm `−2`). `v_{𝔭₂} = v₂ ∘ N` on `[−4, 4]³`.
- `K₁₅₅₆`: 5 and 7 are inert and `(3) = 𝔭₃𝔮₉`; `𝔭₂` and `𝔭₃` are principal, so `h = 1`.
- `K₂₀₃₀₈`: `(5) = 𝔭₅𝔮₂₅` with `𝔭₅ = (5, θ)`, and `𝔭₅² = (25 − 2θ − θ²) = (θ/(θ − 2))`. 804 smooth elements of
  `[−10, 10]³` place all 13 primes of norm `≤ 31` in `⟨[𝔭₅]⟩`, nine of them in the class of `𝔭₅`. For example,
  `−5 + θ + θ²` ties in `𝔭₁₇` and `−5 + 4θ` ties in `𝔭₃₁`. So `h ≤ 2`. The class number is even because the eight
  point classes outnumber the at most four norm-one unit classes. So `h = 2`.
- Point classes: `α_P = 2(2x − θ)` has norm `16(2y + 1)²` (`144, 16` and `784, 784, 400`). Every exponent in
  `(α_P)` is even, and every `α_P` has signs `(+, −, −)`: all five points lie on the bounded component. The
  4 and 8 product classes are distinct.
- Units:
  - `K₁₅₅₆`: `1 − 4θ ∓ θ²`.
  - `K₂₀₃₀₈`: `13 − 4θ − θ²` and `33 − 24θ + 4θ²`, found as quotients of elements with the same ideal.
  - With `−1`, each pair spans `U/U²`. In both fields the sign image is `±(+,+,+), ±(+,−,−)`, so `h⁺ = 2h`.
  - `Cl⁺ = ℤ/2` and `(ℤ/2)²` respectively, because `25 − 2θ − θ²` is totally positive.
- The class of `(0, 2)` on 5077a1 is `−2θ`, and `(−2θ) = (𝔭₂²𝔭₅)²`: this point gives the nontrivial class of
  `Cl[2]`. On 389a1 both point classes are unit classes.
- Conclusion: `#Sel₂ ≤ 4·#Cl[2] = 4` and `8`, and the point classes fill these groups. So the ranks are 2 and 3,
  and `Ш[2] = 0` for both curves. Across the three rungs, `dim Sel₂ = 1 + rk₂ Cl⁺(K)`.
- Block J (stage 9(d)(iii)): the Lean certificate for `h(K₂₀₃₀₈) ≤ 2`, asserted. It has ten rows
  `(p, z, a + bθ, N(J))`, one for each root of `g` modulo a prime `p ≤ 31` other than 5, with `a + bz ≡ 0 (mod p)` and
  `|N(a + bθ)| = p·N(J)`. The norm is `N(a, b) = a³ − 28ab² − 50b³`, checked against `g` at `b = −1`, and each
  `N(J) ∈ {1, 5, 7, 11}`. Also asserted: 3 and 19 are inert; `N(5 − θ) = 35` is not divisible by 25;
  `N(θ) = −50` and `N(θ − 2) = −2`; Minkowski `< 32`.

## S51 stage 10(a): codimension 2 on `Eⁿ` (27 Nov 2026, `scripts/numerics/codim2_powers.py`)

Integers for A–C (linear algebra over `ℤ`, `ℚ` and `𝔽_p` with `p = 2³¹ − 1`, numpy `int64` without overflow); numpy
point counts for C and D; 10 seconds; asserting (A–D). Record: `docs/batches/S51-progress.md`, stage 10(a).
- Counts from weights, `n ≤ 12`: `dim Hdg⁴(Eⁿ) = C(n, 2)² − n·C(n, 3) = n²(n² − 1)/12` without CM, `C(n, 2)²` for
  `E_i`. Divisors: `n(n + 1)/2` and `n²`. In degree `2k`: Narayana `C(n + 1, k)·C(n + 1, k + 1)/(n + 1)` and
  `C(n, k)²`, with totals Catalan `C_{n+1}` and `C(2n, n)`; odd degrees 0; the symmetry `k ↦ n − k`.
- Span, `n ≤ 6`, both cases: the divisor classes (an exact kernel basis over `ℚ`, scaled to `ℤ`) have the expected
  dimension; their products are killed by the derivations exactly; `rank_p(products) = dim_p(kernel)` = the count.
  Hence the span over `ℚ`, by `rank_p ≤ rank_ℚ`.
- Frobenius: `[u⁴](1 + a_pu + pu²)ⁿ = d₀p² + d₂p(a_p² − p) + d₄(a_p⁴ − 3a_p²p + p²)` exactly at every good
  `p < 10⁵`, for 11a1 and `E_i`, `n ≤ 6`; Hasse at every `p`; `a_p(E_i) = 0` at every `p ≡ 3 (mod 4)`.
- Means of `tr_p/p²` over `2 < p < 10⁵`, `n = 3, 4, 5`: 11a1 `5.974, 19.863, 49.576` (expected `6, 20, 50`); `E_i`
  at `p ≡ 1 (mod 4)` `9.004, 36.014, 100.032` (`9, 36, 100`); `E_i` at all `p` `5.994, 20.968, 54.899`
  (`6, 21, 55`). Tolerances: five standard errors from the limiting distributions (`0.153`–`5.138`). Statistical.

## S51 stage 10(b): Lean certificates for codimension 2 (27 Nov 2026, `scripts/numerics/codim2_lean_certs.py`)

Standard library, integers and rationals, 2 seconds, asserting. Record: `docs/batches/S51-progress.md`, stage 10(b).
Mirrors the Lean definitions (`popc`, `masks`, `derEntry`, `wsign`, `wedge`, `basisVec2`). For `n = 2, 3, 4`, both
cases, degrees 2 and 4: all given vectors lie in the kernel exactly; `dim ker = r` exactly over `ℚ`
(`3, 1, 4, 1, 6, 6, 9, 9, 10, 20, 16, 36`); integer `sel, d, C, X` with `C·B = d·1` and `d·1 − B·C = X·M`
(`d = 1` except `n = 4` degree 4, `d = 2`; entries `≤ 2`). `--lean OUT` writes the certificates and theorems for
`n ≤ 3`.

## S51 stage 10(c): codimension 3 on `E⁶` and the integral index (27 Nov 2026, `scripts/numerics/codim3_index.py`)

numpy; run with a Python with numpy and mpmath (`scripts/requirements.txt`); 20 seconds; asserting. Record: `docs/batches/S51-progress.md`,
stage 10(c). A: for every `2k ≤ n ≤ 6`, both cases, products of `k` divisors are Hodge (exact over `ℤ`) and their rank
over `𝔽_p` (`p = 2³¹ − 1`, random projection) equals the kernel dimension over `𝔽_p`, which equals the Narayana /
`C(n, k)²` count; `E⁶`: 175 and 400. B: exact Smith normal form (self-tested); NS basis saturated; index of products in
`Hdg⁴(Eⁿ, ℤ)` is 1 for `n = 2, 3, 4`, both cases, with and without `D²/2`.

## S51 stage 11: `a_37(37a1) = −1` (27 Nov 2026, `scripts/numerics/a37_nonsplit.py`)

Standard library, exact, instant, asserting. Record: `docs/batches/S51-progress.md`, stage 11; witness for
`Modularity37.LFunction37_apply_37` (`docs/batches/S51-inputs.md`, row 11). `Δ = 37`, `c₄ = 48` a unit mod 37
(multiplicative); one singular point `(5, 18)`; tangent discriminant 23, a non-square mod 37 (non-split);
`#Ẽ(𝔽₃₇) = 39`, so `a₃₇ = 37 + 1 − 39 = −1`.

## S51 stage 12(A): the Heegner traces of 389a1 vanish (27 Nov 2026, `scripts/numerics/heegner_389a.py`)

mpmath, 34 digits; run with a Python with numpy and mpmath (`scripts/requirements.txt`); 7 seconds; asserting. Record:
`docs/batches/S51-progress.md`, stage 12(A). `a_n` by point counts to `n = 20000`; A: the periods of `f` along ten elements
of `Γ₀(389)` are integer combinations of the AGM periods `w₁ = 2.49021256085505507…`, `w₂ = 1.97173770155164820…·i`
(to `10⁻²⁰`) and generate the lattice; B: for the 19 fundamental `−d ≥ −120` with 389 split, `Σ_j φ(τ_j) ∈ Λ_E` to
`10⁻²⁰`; for `h ≥ 2` one point is at distance `> 10⁻⁶` (smallest `6.0·10⁻⁵`) from the torsion of order `≤ 1000`.

## S51 stage 12(B): Mazur–Tate elements of 11a1, 37a1, 389a1 (27 Nov 2026, `scripts/numerics/mazur_tate.py`)

Run with a Python with numpy and mpmath (`scripts/requirements.txt`; it loads `eisenstein_split.py`, which needs mpmath); 13 seconds;
exact integers; asserting. Record: `docs/batches/S51-progress.md`, stage 12(B). For every prime `ℓ < 400` off the level:
`[a/ℓ] = φ⁺({∞, a/ℓ})` by Manin's trick; `[−r] = [r]`; `Σ_{a=1}^{ℓ−1}[a/ℓ] = (a_ℓ − 2)[0]` with `a_ℓ` from point counts.
11a1: `θ_ℓ ∉ I` iff `a_ℓ ≠ 2`. 37a1: `θ_ℓ ∈ I` always; not in `I²` at some odd `p | ℓ − 1` (96 of 108 pairs).
389a1: `θ_ℓ ∈ I² ⊗ ℤ_(p)` at all 108 pairs; not in `I³` at 96. Membership decided in `ℤ[T]/((1 + T)^n − 1)`.

## S51 stage 12(C)(i): the p-adic L-functions of 11a1, 37a1, 389a1 and their order at T = 0 (27 Nov 2026, `scripts/numerics/padic_L.py`)

Run with a Python with numpy and mpmath (`scripts/requirements.txt`; it loads `mazur_tate.py`, which loads `eisenstein_split.py`);
14 seconds; exact integers modulo `p^M`; asserting. Record: `docs/batches/S51-progress.md`, stage 12(C)(i). At every good
ordinary odd `p < 14`: the unit root `α` of `x² − a_p x + p` to `p^M`; the Mazur–Swinnerton-Dyer measure
`μ(a + p^n) = α^{−n}[a/p^n] − α^{−n−1}[a/p^{n−1}]`, its distribution relation checked at every level below `n`; the
Riemann sum `Σ_j c_j (1 + T)^j` equal to `L_p(E, T)` modulo `(1 + T)^{p^{n−1}} − 1`, so `a₀, a₁, a₂` exact modulo
`p^{n−1}` (`n = 7, 5, 4, 3, 3` at `p = 3, 5, 7, 11, 13`); `a₀ = (1 − 1/α)²[0]`. 11a1: order 0 at 3, 5, 7, 13.
37a1: order exactly 1 at 5, 7, 11, 13 (3 is supersingular). 389a1: `a₀ = a₁ = 0` and `a₂` a `p`-adic unit at
3, 5, 7, 11, 13 (`a₂ ≡ 704, 277, 130, 37, 7` modulo `3⁶, 5⁴, 7³, 11², 13²`): order exactly 2. For each tested `p` a
prime `ℓ` with `a_ℓ ≢ 1 + ℓ (mod p)` (residual irreducibility), except 11a1 at 5.

## S51 stage 12(C)(ii): the p-adic BSD formula at ranks 1 and 2 (27 Nov 2026, `scripts/numerics/padic_regulator.py`)

Run with a Python with numpy and mpmath (`scripts/requirements.txt`; it loads `padic_L.py`); 38 seconds; exact rationals rounded
`p`-adically, plus one mpmath calibration at 30 digits (margin `10⁻²⁰`); asserting. Record: `docs/batches/S51-progress.md`,
stage 12(C)(ii). Kedlaya's Frobenius matrix on `dx/Y, x dx/Y` (trace `a_p`, determinant `p`); the unit-root constant
`c`; the Mazur–Tate `σ` integral for `c` and not for `c + 1`; Stein–Wuthrich's height `ĥ_p = 2 log_p(d/σ)`, quadratic
and with the parallelogram law; Mazur–Stein–Tate's regulators of 389a1 at 5 and 7 reproduced; the calibration
`√5·L(E, χ₅, 1)/ω₁ = 8, 4` against `Σχ₅(a)φ⁺(a/5) = −8, 4`. Then `a_r·log_p(1 + p)^r = (1 − 1/α)²Reg_p` modulo
`p^{n−1+r}` for 389a1 (`r = 2`, `p = 3, 5, 7, 11, 13`) and 37a1 (`r = 1`, `p = 5, 7, 11, 13`).

## S51 stage 12(D): BSD over F_q(C) from the Euler product (27 Nov 2026, `scripts/numerics/function_field_bsd.py`)

Standard library (it loads `artin_tate_products.py`); under a second; integers and rationals; asserting. Record:
`docs/batches/S51-progress.md`, stage 12(D). `log L(E/K, T) = Σ_j #C(𝔽_{q^j})a_{q^j}(E)T^j/j` to degree 12; times
`(1 − a_qT + qT²)(1 − qa_qT + q³T²)` it is a polynomial of degree 4. Rank 2 (`E = C`: E_i, 11a1, 37a1, 389a1, odd
good `p ≤ 23`): order 2 at `T = 1/q`, `L* = (4q − a²)/#E(𝔽_q)² = n²·((4q − b²)/n²)/#E(𝔽_q)²` with
`b = #E^tw(𝔽_q) − 1 − q = a` and `n` by the torsion test. Over `𝔽_{p²}` (ordinary): `#Ш = (n·a)²`. `a_p = 0`: order 4
over `𝔽_{p²}`. Rank 0 (non-isogenous pairs): `L(1/q) = (a − a′)²/#E′(𝔽_q)²`.

## S51 stage 12(E): Kolyvagin's derived class at 389a1 (27 Nov 2026, `scripts/numerics/kolyvagin_389a.py`)

Needs mpmath; about 13 seconds; 60 digits, then exact arithmetic modulo primes; asserting. Record:
`docs/batches/S51-progress.md`, stage 12(E). `K = ℚ(√−7)`, `ℓ = 5`, `p = 3`. The six Heegner points of conductor 5 by the
`q`-expansion of `φ`, and `(x, Y)` by the `q`-expansion of `℘`. `y_K = 0`, `Tr y₅ = 0`, and `τy_i = −y_{2−i}`. The
polynomials of `x_i`, `x_ix_{i+1}` and `Y_iY_{i+1}` are rational (denominators `5^a7^b`). Modulo split primes
`q < 2300`: 24 labellings, `E(K₅)` torsion-free (179, 191), and `P₅ = Σ iσ^iy₅ ∉ 3E(K₅)` (659). `P₅ ≡ ±(1, 0)`
modulo 3 at every tested prime.

## S51 stage 12(F): closed-geodesic periods at 11, 37, 389 (27 Nov 2026, `scripts/numerics/geodesic_wall.py`)

Needs mpmath (loads `mazur_tate.py`); about 13 seconds; exact (integer plus modular symbols); asserting. Record:
`docs/batches/S51-progress.md`, stage 12(F). For fundamental `D < 220` with `N` split: narrow classes by cycles of reduced
forms, a form with `N ∣ A`, `B ≡ β (mod 2N)` in each, automorph in `Γ₀(N)`, plus period `[(t − Bu)/(2Au)]`. 11a1:
class sums `= −10·(S48's P_D/Ω)` at the 13 discriminants of S48 8(c), non-zero throughout. 37a1 (29 discriminants),
389a1 (31): every class sum is 0; at `h = 2`, norm `−1` (40, 65, 85, 104 at 37; 65, 85 at 389) the periods are
`±2`, `±4`.

## S51 stage 14: eta quotients at prime level, and the `M₂₄` eta products (27 Nov 2026, `scripts/numerics/eta_span.py`)

Standard library; exact (integers, fractions) except part F (double precision, margins stated); 2.4 seconds;
asserting. Record: `docs/batches/S51-progress.md`, stage 14.
- A: `dim M_k`, `dim S_k(Γ₀(p))` by the genus formula; `S₂` at 11, 23, 37, 389, 5077 = `1, 2, 2, 32, 422`.
- B: level-`p` eta quotients with trivial character exist in weight `k ≤ 48`: every even `k` at 11, 23; `12 ∣ k` at
  37, 5077; `4 ∣ k` at 389 (Rouse–Webb, Lemma 12).
- C: in each weight they form one chain `f₀u^{j r_p}`, orders at `∞` spaced by `n_p`, at most
  `⌊(p + 1)k/(12n_p)⌋ + 1` of them (primes `< 1000` and 5077, `k ≤ 48`).
- D: weight 2: `η(z)²η(11z)²` spans `S₂(Γ₀(11))`; `η(z)²η(23z)²` is 1 of 2 at 23; none at 37, 389, 5077; no
  `M₂(Γ₀(p))` spanned (`p < 1000`); `n_p = 1` ⇔ `p − 1 ∣ 12` ⇔ genus 0; `M_k` spanned exactly at `p = 2, 3, 5, 7, 13`
  (every weight where eta quotients exist), `S_k ≠ 0` spanned exactly there and at `(11, 2)`.
- E: the 21 `M₂₄` cycle shapes: cusp forms on `Γ₀(N)`, `N` = least × largest cycle, balanced, Hecke-multiplicative
  to `n ≤ 400`.
- F: the six of weight 2 = newforms of 11a1, 14a1, 15a1, 20a1, 24a1, 36a1 (point counts, `p < 400`); root number
  `+1` (`F(1/t) = t²F(t)`, `10⁻¹⁰`); `L(f, 1) = 0.2538…0.7011` (margin `> 0.1`); `[1·23] = (θ_{[1,1,6]} − θ_{[2,1,3]})/2`
  to `n ≤ 400`.

## S52 step 2(c): a certificate search for Manin symbols (27 Nov 2026, `scripts/numerics/manin_certificate.py`)

`python3 scripts/numerics/manin_certificate.py 37 -2 cert37`, standard library, exact rationals, 0.03 seconds. Not a
numerical claim: it searches for integer multipliers of the 2-term, 3-term and `T₂` relations among the `N + 1`
standard Manin symbols that add up to `D` times the symbol of `(0 : 1)`, asserts the sum, and prints the result as
Lean `Line`s. The Lean kernel checks the certificate (`TauTrack/ManinSymbols/Level37.lean`). At level 37 with eigenvalue
`−2`: 16 lines, `D = 60`. Record: `docs/batches/S52-progress.md`, step 2(c).

Step 2(d) (the same script, searching in two stages: S and T relations first, then `T₂` on the free unknowns):
`python3 scripts/numerics/manin_certificate.py 389 -2 cert389`, 0.45 seconds: 370 lines, `D = 290`, multipliers of
at most three digits; checked by the Lean kernel in `TauTrack/ManinSymbols/Level389.lean`. Calibration: the script reports
"no certificate" for `(N, e) = (11, −2)`, `(37, 0)`, `(389, 3)`, where the central value is not zero.

## S52 step 3(a): the genus of the level-37 quaternary lattice (27 Nov 2026, `scripts/numerics/genus37.py`)

`python3 scripts/numerics/genus37.py`, standard library, exact integers and rationals, 0.2 seconds, asserting. A
certificate search: it starts from the Gram matrix of a maximal order of the quaternion algebra `(−2, −37)` with
twice the reduced norm, takes Kneser neighbours at 2 until no new isometry class appears (four classes), and prints
each Gram matrix `G` with `37·G⁻¹` and the theta coefficients to `q¹⁴`. Lean checks each lattice
(`tau-track/TauTrack/LevelThirtySeven/Theta.lean`). Asserted: determinant `37²` and `37·G⁻¹` integral with even diagonal for
each; `θ_A + θ_B = θ_C + θ_D`; `(θ_C − θ_D)/2` and `(θ_A − θ_B)/2` begin as the forms of 37a1 and 37b1; `T₂` acts
on them as `−2` and `0` to order 7. *Calibration*: `a_p` for `p ≤ 13` against point counts on the two curves.
Record: `docs/batches/S52-progress.md`, step 3(a).

## S52 step 4: sparse certificates for codimension 2 on `E⁴` (27 Nov 2026, `scripts/numerics/codim2_sparse_certs.py`)

`python3 scripts/numerics/codim2_sparse_certs.py --lean tau-track/TauTrack/HodgeOnPowers/CodimTwoFourData.lean`, standard
library, exact rationals, 0.8 seconds, asserting. A certificate search: it mirrors the coordinate model of S51's
`HodgeOnPowers/CodimTwo.lean` at `n = 4`, selects independent divisor classes (degree 2) and products (degree 4), finds integer
`C`, `X`, `d` with `C·B = d` and `d − B·C = X·M`, and writes the masks, the derivations, the supports and the
certificates as sparse rows. Lean checks every identity (`TauTrack/HodgeOnPowers/CodimTwoFour.lean`). Asserted: the three
identities; the dimensions 10, 16, 20, 36. *Calibration*: the derivations preserve the multidegree, and the Hodge
classes count `6 + 12 + 2 = 20` without CM and `6 + 24 + 6 = 36` for `E_i` by multidegree. Record:
`docs/batches/S52-progress.md`, step 4.

## S52 step 6: certificates for the Lefschetz step at the seed (27 Nov 2026, `scripts/numerics/lefschetz_seed_certs.py`)

`cd scripts/numerics && python3 lefschetz_seed_certs.py --lean ../../tau-track/TauTrack/WeilSeed/LefschetzData.lean`,
standard library (it imports `codim2_sparse_certs.py`), 0.3 seconds, asserting. A certificate search: the ten
generators of `sp₄` (asserted: `XᵀJ + JX = 0`, rank 10), their action `(−Xᵀ, X)` on `M* ⊕ M` as tables, the three
classes `A`, `B`, `π`, and sparse certificates that the common kernel of the ten derivations is spanned by them in
degree 2 (dimension 3) and by their six products in degree 4 (dimension 6). Lean checks every identity
(`TauTrack/WeilSeed/Lefschetz.lean`). *Calibration*: the invariants in degrees `0, 2, 4, 6, 8` have dimensions
`1, 3, 6, 3, 1`. Record: `docs/batches/S52-progress.md`, step 6.

