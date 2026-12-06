# S51 progress: two rank ladders (points and cycles), with the eta quotient at every prime level

Plan: the unpublished plan of S51. Begun 26 Nov 2026 at the author's direction: for BSD, to push to a higher rank; for
Hodge, the same goal; to include the eta quotient; and to leave no implication unpursued.

**Facts carried forward.**
- **Two columns of one diagram.** Points are extensions (`Ext¹`), cycles are Hodge classes (`Hom`); BSD counts the
  first by a zero at the centre, Tate counts the second by a pole at the edge.
- **The ladders.** BSD: 11a1, 37a1, 389a1, 5077a1 (ranks 0–3, prime conductors). Tate and Hodge: `ρ = 2, 3, 4` on
  products of elliptic curves, codimension 2 on `Eⁿ`, Weil classes.
- **The eta quotient** `(η(z)/η(pz))^{r_p}`, `r_p = 24/gcd(12, p − 1)`: divisor `cuspidalIndex p·((0) − (∞))`,
  log-derivative `(πi·r_p/12)(E₂(z) − p·E₂(pz))`.
- **Provenance** (plan §2): June gave `L`-values and analytic ranks; the Fugue audit gave the leading coefficients;
  the `Ω·R` side is not from June.
- **No circular inputs**: at rank `≥ 1`, no leading-term theorem takes the regulator as an input.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib and TauCeti at the pin, TauCeti `main` and AxiomMath by code search); this file | done 26 Nov 2026 | see git log |
| 0(b) | Sources graded in `docs/batches/S51-sources.md` (§1 TauCeti's Lean statements; §2 the BSD ladder; §3 Tate and Hodge; §4 special cycles, eta, M₂₄; §5 the regrading). **Every `[memory]` of the plan regraded**, and the plan corrected: Tate counts classes over the base field; the eta criterion is Newman's and Gordon–Hughes's; Ogg 1973; Rouse–Webb answers E5 (only `S₂(Γ₀(11))` on the ladder is spanned by eta quotients); Gross–Kudla's setting; Yuan–Zhang–Zhang's status; the rank-2 wall reworded; Kolyvagin's three ingredients; "exactly 3" at 5077 is numerical. What stays `[memory]` is listed in §5 | done 26 Nov 2026 | see git log |
| 0(c) | `docs/batches/S51-inputs.md`: **ten named inputs** of S42–S48 (S41 has none), three checks each. Findings: **F2**, the input `maninConstant` (`Ω = 5·L(f, 1)`) is the leading-coefficient half of BSD for 11a1 restated, not Manin's statement (fix in stage 4, from S36's `Λ_f`); **F1**, `PoincareFormula` is not tied to the Jacobian locus (stage 15); F3 (rank is the order half, acceptable, stage 4); F4 (S43's `Alg` is abstract; wording); three missing witnesses (stage 15). Correction recorded in `docs/batches/S48-package.md` §10 | done 26 Nov 2026 | see git log |
| 1 | E1: `logDeriv (η(z)/η(Nz)) = (πi/12)(E₂(z) − N·E₂(Nz))` for every `N ≥ 1` `[Lean]`; `θ log (η(z)/η(Nz))^{r_N} = −n_N − r_N·Σσ*_N(n)qⁿ` with `r_N = 24/gcd(N − 1, 12)` and `n_N` TauCeti's `cuspidalIndex N` `[Lean]`; at 11, `logDeriv u = πi·correctedE2 11` and `eta_arrow_eleven` (`TauTrack/EtaQuotients/LogDerivative.lean`) | done 26 Nov 2026 | see git log |
| 2 | R0: canonical heights, regulators, `Ω` and `L^{(r)}(1)/r!` to 25 digits and more; the two sides of the formula agree to `10⁻³⁷` at all four rungs (asserted to `10⁻³⁵` since 15(b)); root numbers from the functional equation, `w = a_N = (−1)^r`; each basis saturated, with the least height of a non-zero point (`rank_ladder_heights.py`) | done 26 Nov 2026 | see git log |
| 3 | T0: `ρ = 2, 3, 3, 3, 4` for 11a1 × 37a1, 11a1 × 11a1, 11a3 × 11a1, `E_i × E_i` over `ℚ` and over `ℚ(i)`, each by explicit curves (Gram determinants `−1, 2, 10, 2, −4`) and by Frobenius at two primes; the 5-isogeny by Vélu; the means of `a_p a′_p/p` below `10⁵` are `−0.006, 0.991, 0.998, 2.001` against `0, 1, 1, 2` (`poles_count_cycles.py`) | done 26 Nov 2026 | see git log |
| 4(a) | R1 by script: a complete 2-descent for 11a3 (`descent_11a.py`, exact). Classes unramified outside 2: 8 (TauCeti's bound: rank `≤ 2`); of square norm: 2 (rank `≤ 1`); in the image of `E(ℚ₂)`: 1. **The 2-Selmer group is trivial: rank 0 and `Ш[2] = 0`** for 11a3, and for 11a1 by the 5-isogeny. Decision: the Lean route needs the image of `E(ℚ₂)`; **CS-R1 recorded as open**, with the one missing local statement | done 26 Nov 2026 | see git log |
| 4(b) | **F2 fixed** `[Lean]` (`TauTrack/BirchSwinnertonDyer/ManinLattice11.lean`): the Manin input is `maninLattice`, "the real period of `E` is the real period of `2πi·Λ_f`"; the real period of `2πi·Λ_f` is `10πκ` and `L(f, 1) = 2πκ`, so **`Ω = 5·L(f, 1)` follows from `maninLattice`**, a statement about periods that is equivalent to the old input given the proved lemmas `isRealPeriod_omegaLattice11_iff` and `Lf_one_eq` (15(b)): the 5 is now proved, the input is not removed; `birchSwinnertonDyer_11a1_of_lattice` from `ManinBSDInputs11` | done 26 Nov 2026 | see git log |
| 4(c) | TauCeti's `sha` read: it is the classical group. **Scan corrected**: TauCeti has isogenies, Vélu quotients, rank invariance along a map, the sequence `0 → E/m → Sel_m → Ш[m] → 0` and the comparison of the two 2-Selmer groups; it has no local images at bad primes. Inputs regraded: `Ш(11a1)` trivial is `[source, P]` (Miller, Thm 1.2), which also gives the full formula for 11a1 and 37a1. Stage 4 closes with four inputs, the rank in Lean open (CS-R1) | done 26 Nov 2026 | see git log |
| 5(a) | T1 `[Lean]` (`TauTrack/HodgeOnPowers/ProductPicard.lean`): for every `τ, τ′` off the real line, the Hodge classes of `E_τ × E_τ′` are `ℤ[E × 0] ⊕ ℤ[0 × E′] ⊕ Hom(E, E′)`, so **`ρ = 2 + rank Hom(E, E′)`** and `2 ≤ ρ ≤ 4`; **the fibres and the graphs span the Hodge classes over `ℤ`** (`integralHodgeConjectureFor_prod`, generalising S43); the ladder `ρ = 2, 3, 4` on explicit pairs; a pair with `Hom = ℤ·α`, `deg α = 5` | done 26 Nov 2026 | see git log |
| 5(b) | `[Lean]` (`TauTrack/HodgeOnPowers/ProductIntersection.lean`): the intersection form on the Hodge classes of `E × E′` is **`U ⊕ (Hom, −2·deg)`** (`inter_decomp`); `Γ_α·Γ_β = deg(α − β)`; `deg α·Im τ′ = |α|²·Im τ`, so the form is negative definite on `Hom` (signature `(1, ρ − 1)`); the Gram determinants **`−1`, `2·deg α`, `−4`** (10 for the 5-isogeny; the four curves of S43) | done 26 Nov 2026 | see git log |
| 5(c) | `[Lean]` (`TauTrack/HodgeOnPowers/ProductEndomorphisms.lean`): **`ρ(E × E) = 4` iff `τ` is quadratic**, otherwise 3; at `ρ = 4` the Gram determinant of the fibres, `D₁` and `D_{Aτ}` is `B² − 4AC` (`det_gram_quadratic`, an identity in `A, B, C`), the discriminant of the Hodge lattice when the equation of `τ` is primitive (that these four classes form a basis is `[hand]`); the lattice sits in TauCeti's `ellipticHodgeEndomorphisms`. Conjugation on the classes of `E_{ti} × E_{si}`: an isometry, `Γ_α ↦ Γ_ᾱ`; on `E_i × E_i` **the fixed Hodge classes have rank 3** (the fibres and the diagonal), and `Γ_i ↦ 2[E × 0] + 2[0 × E] − Γ_i` | done 26 Nov 2026 | see git log |
| 5(d) | `[script]` (`artin_tate_products.py`): for `E × E` over `𝔽_p` the pole at `s = 1` has order exactly 4 and leading coefficient `(4p − a²)/p`; `4p − a² = n²·|disc End|` with `n = [End_{𝔽_p}(E) : ℤ[π]]` computed by a torsion test; so the Artin–Tate formula reads **`#Br(E × E) = n²`**: `4, 4, 16, 4, 36` for `E_i` at `5, 13, 17, 29, 37`, and `1` for 11a1 at seven primes. The same surface is a **rank-2 rung of the point ladder over a function field**: `E` over `𝔽_p(E)` has the points `1` and `(π − m)/n`, and its `Ш` is this `Br`. Sources filed (`docs/batches/S51-sources.md` §6): the formula is Tate's (C), a theorem for these surfaces; `#Br(E × E) = (End : ℤ[F])²` and `(n₁ − n₂)²` for non-isogenous curves are **Milne's corollary (1968)**, `[source, P]` | done 26 Nov 2026 | see git log |
| 6 | E2, E3 `[Lean]` (`TauTrack/EtaQuotients/RootFunction.lean`), from TauCeti's criterion: **`(η(τ)/η(Nτ))^r` is invariant under `Γ₀(N)` for even `r` with `24 ∣ r(N − 1)`**, so `(η(τ)/η(Nτ))^{r_N}` and `Δ(τ)/Δ(Nτ)` are, for every `N > 1`; no zero on the upper half-plane; orders at the cusps **`−n_N` at `∞` and `n_N` at `0`** (width `N`), so at a prime the divisor is `n_p((0) − (∞))`; S48's `etaQuot11_smul` is an instance. CS-E closed | done 26 Nov 2026 | see git log |
| 7 | E4 `[script]` (`eisenstein_split.py`, exact, 13 s): Manin symbols at 11, 23, 37, 389 (genus 1, 2, 2, 32). **The Eisenstein vector of the symbols has denominator exactly `n_p` = 5, 11, 3, 97**, the order of `(0) − (∞)` in the Jacobian. `det(3 − T₂)` on the cusp forms is divisible by `n_p`; the curve's factor `3 − a₂` is 5 at 11a1 and 3 at 37b1 (the Eisenstein curves), and 5 at 37a1 and 389a1, a unit modulo 3 and 97: **the rungs of positive rank are off the Eisenstein part**. **`L(E, 1)/Ω` = 1/5, 0, 1/3, 0 for 11a1, 37a1, 37b1, 389a1, as rational numbers**; at 389 the zero is not forced by the sign. The Dedekind–Rademacher homomorphism `Φ_N` of the eta quotient by Dedekind sums (integral, additive, `∓n_N` at the two cusps, equal to the logarithm of the product). **Two Eisenstein classes modulo `n_p`**: `Φ_N` on the closed symbols (odd, `T_q = q + 1`) and the discrete logarithm (even, `T_q v = (q + 1)v + (q − 1)·log q·δ`); the Eisenstein curve carries both | done 26 Nov 2026 | see git log |
| 8(a) | R2 `[Lean]` (`TauTrack/Descent/RankLower.lean`, `Descent/RankLower389.lean`). General: **a relation among integral points of a curve over `ℤ` holds modulo every prime `p ∤ Δ`** (`sum_zsmul_some_zmod_eq_zero`); a parity functional from a point of order 2 (`even_sum_mul_of_sum_zsmul_eq_zero`); descent (`linearIndependent_of_forall_even`); torsion-free from two point counts (`torsion_eq_bot_of_coprime`). **389a1: `E(ℚ)` is torsion-free** (`#E(𝔽₂) = 5`, `#E(𝔽₇) = 13`), **`(0, 0)` and `(−1, 1)` are independent, and `2 ≤ rank E(ℚ)`** (`two_le_finrank_point_curve389a1`); certificates modulo 3 and 17 (`rank_lower_certificates.py`). Rank ≥ 1 for 37a1 is TauCeti's `finrank_point_curve37a1_pos` | done 26 Nov 2026 | see git log |
| 8(b) | R2 `[Lean]` (`TauTrack/Descent/RankLower5077.lean`). **5077a1: `E(ℚ)` is torsion-free** (`#E(𝔽₂) = 5`, `#E(𝔽₃) = 7`), **`(−2, 3)`, `(−1, 3)`, `(0, 2)` are independent, and `3 ≤ rank E(ℚ)`** (`three_le_finrank_point_curve5077a1`); three parity functionals, modulo 5, 11, 13. **37a1 is torsion-free** (`torsion_curve37a1_eq_bot`, counts 5 and 7). `[script]`: the functionals see the index: the triple `(−3, 0), (−2, 3), (−1, 3)` of index 2 gives only a plane modulo 2, because `(−3, 0) + (−2, 3) = 2·(1, −1)`. Stage 8 complete: the three lower bounds `1, 2, 3` and the three torsion statements are in Lean | done 26 Nov 2026 | see git log |
| 9(a) | R3 by script (`descent_37a.py`, exact). **37a1: `Sel₂ = {1, [θ² − 3]} = μ(⟨(0, 0)⟩)`, so rank 1 and `Ш[2] = 0`.** Levels 16 → 8 → 4 → 2: unramified outside 2; even at the prime above 2, **forced by the norm** (the cubic `θ³ − 4θ + 2` is Eisenstein at 2, and so is the cubic of every curve `y² + y = x³ + a₂x² + a₄x + a₆`); square norm; positive at the smallest real root. The image of `E(ℚ₂)` cuts nothing further. Decision: **a Lean route with no local analysis at 2**, from TauCeti's `Cubic148` (class number 1, unit rank 2), `card_selmerGroupFactor_empty`, the real place (`mem_localCondition_real_iff`) and two new lemmas (9(b), 9(c)) | done 26 Nov 2026 | see git log |
| 9(b) | R3 `[Lean]` (`TauTrack/Descent/ParityAtTwo.lean`). **The parity at 2.** For a prime `w = (θ)` of any Dedekind domain with `v₂(N θ) = 1`, and norms of elements outside `w` 2-adic units, `v₂(N u) = −v_w(u)` (`padicValRat_norm_eq_neg_toAdd_valuationOfNeZero`); so a unit of square norm has even valuation at `w` (`two_dvd_toAdd_valuationOfNeZero_of_isSquare`). Outside the only prime above 2, norms are odd (`odd_norm_of_notMem`, by Cauchy in `𝓞/(x)`). In TauCeti's field of discriminant 148: `(θ)` is the only prime above 2 (`Cubic148.eq_span_generator_of_two_mem`) and the parity holds there (`Cubic148.two_dvd_toAdd_valuationOfNeZero_of_isSquare`). Standard axioms | done 26 Nov 2026 | see git log |
| 9(c) | R3 `[Lean]` (`Descent/Rank37.lean`): **`rank 37a1 = 1`, `E(ℚ) ≅ ℤ`, `#Sel₂ = 2`.** `Sel₂ ≤ A(∅, 2)` (the parity of 9(b) carried to TauCeti's factor ring through an isomorphism with `𝓞 K` over `ℤ`, by TauCeti's `tower_bot`); `#A(∅, 2) = 8`; the cuts by `−1` (norm `−1`) and `t = 2T − 1 = θ − 1` (norm 1, negative at the smallest real root); the change of variables `y ↦ y − 1/2` to `curve37a1` | done 27 Nov 2026 | see git log |
| 9(d)(i) | R3 for 389a1 and 5077a1 by script (`descent_389_5077.py`, exact). **`h(K₁₅₅₆) = 1` and `h(K₂₀₃₀₈) = 2`, so `#Sel₂ ≤ 4·#Cl[2]` gives `#Sel₂(389a1) ≤ 4` and `#Sel₂(5077a1) ≤ 8`. The point classes fill both groups: rank 389a1 = 2, rank 5077a1 = 3, `Ш[2] = 0`.** No real cut is available: in both fields the sign image of the units is `±(+,+,+), ±(+,−,−)`, so `h⁺ = 2h`. The class of `(0, 2)` on 5077a1 is the nontrivial class of `Cl[2]`. Across the three rungs, `dim Sel₂ = 1 + rk₂ Cl⁺(K)` (an observation, printed, not asserted) | done 27 Nov 2026 | see git log |
| 9(d)(ii) | R3 `[Lean]` for 389a1 (`Descent/Cubic1556.lean`, `Descent/Rank389.lean`). **`rank 389a1 = 2`, `E(ℚ) ≅ ℤ²`, `#Sel₂ = 4`.** The field of discriminant 1556 has class number 1 and unit rank 2. Minkowski's bound is below 9, and each prime of norm `N ≤ 8` is settled through its residue field: `N = 2, 4, 8` give `(θ)`; `N = 3` gives `(1 − θ)`, since in `ZMod 3` the only root is 1; `N = 5, 7` have no roots; 6 is not a prime power. Then the 37a1 route with TauCeti's `a₂` hypothesis, and **one cut only, by the norm of `−1`**: `#Sel₂ ≤ 8/2`. Standard axioms | done 27 Nov 2026 | see git log |
| 9(d)(iii) | R3 `[Lean]` for 5077a1 (`Descent/Cubic20308.lean`, `Descent/Rank5077.lean`). **`rank 5077a1 = 3`, `E(ℚ) ≅ ℤ³`, `#Sel₂ = 8`, and `h(K₂₀₃₀₈) = 2`.** The field of discriminant 20308 has at most two ideal classes: every class has an ideal of norm `≤ 31`, which factors into primes, and each prime of norm `≤ 31` has class `1` or `[Q]` (`Q` the unique prime of norm 5, `Q² ~ 1` from `(θ) = (θ − 2)Q²`). Only linear elements `a + bθ` are used (`N = a³ − 28ab² − 50b³`). Dedekind's cofactor `(a + bθ) = P·J` has `N(J) ∈ {1, 5, 7, 11}`, and norm 25 is handled by `(5) = P·J`, so no degree-2 residue field is needed. Then `#A(∅, 2) ≤ 16` and `#Sel₂ ≤ 8`. With stage 8(b), the rank is 3, and `16 = 2·#Sel₂ ≤ 8·#Cl[2]` gives `h = 2` exactly, read off from the descent. Standard axioms | done 27 Nov 2026 | see git log |
| 9(e)(i) | R3 `[Lean]` (`TauTrack/Descent/ShaTwo.lean`). **The 2-descent identity `#Sel₂ = 2^r·#E(K)[2]·#Ш(E/K)[2]` for TauCeti's `Ш`, over any number field (for a model `y² = x³ + a₂x² + a₄x + a₆`), and `Ш[2] = 0` for 389a1 and 5077a1, on their short models.** TauCeti's cohomological `Sel₂` at all places is the intersection of the ones at the finite and the infinite places (`selmerGroup_place_eq_inf`), so by TauCeti's comparison it has the order of the explicit `Sel₂` at the infinite completions. TauCeti's exact sequence and Lagrange give the identity (`card_selmerGroup₂_eq`). An explicit count `#Sel₂ ≤ 2^r·#E[2]` then gives `Ш[2] = 0` (`sha_torsionBy_two_eq_bot`). The counts of 9(d) hold for every family of auxiliary local conditions, so they apply. Standard axioms | done 27 Nov 2026 | see git log |
| 9(e)(ii) | R3 `[Lean]` (`Descent/ShaTwo.lean`). **`Ш(37a1)[2] = 0` on the short model, and the class of `(0, 1/2)` generates `E(ℚ)/2E(ℚ)`.** The count of 9(c) is made at `ℝ`, with the real cut. Restriction is transitive in the tower `ℚ → ℚ_∞ → ℝ` (TauCeti's `pointRes_pointRes_eq_zero_iff`, with `ℚ_∞ → ℝ` Mathlib's `extensionEmbeddingOfIsReal`), so Selmer at `ℚ_∞` implies Selmer at `ℝ` (`selmerGroup_le_of_tower`). Hence `#Sel₂` at TauCeti's completion is at most `#Sel₂` at `ℝ`, which is at most 2 (`card_selmerGroup₂_le_of_tower`). No explicit local condition is transported. `μ(0, 1/2) = [0 − T]` is negative at the middle real root `e ∈ [1/4, 3/8]`, so `(0, 1/2) ∉ 2E(ℚ)` (`two_nsmul_ne_point37`) and `E(ℚ)/2E(ℚ) = {0, [(0, 1/2)]}` (`eq_zero_or_eq_point37`). Standard axioms | done 27 Nov 2026 | see git log |
| 10(a) | T2 `[script]` (`scripts/numerics/codim2_powers.py`). **Codimension 2 on `Eⁿ`: the counts, the span by products of divisors, and the pole at `s = 3`.** `dim Hdg⁴(Eⁿ) = n²(n² − 1)/12` without CM and `C(n, 2)²` for `E_i`, exactly from weights (`n ≤ 12`); in every even degree the counts are Narayana numbers and `C(n, k)²`. For `n ≤ 6` products of divisors span `Hdg⁴`, by a squeeze between ranks over `𝔽_p` and over `ℚ`. `tr(Frob_p ∣ H⁴(Eⁿ)) = d₀p² + d₂p(a_p² − p) + d₄(a_p⁴ − 3a_p²p + p²)` exactly at every good `p < 10⁵`. The means of `tr/p²` give `d₀` for 11a1, `C(n, 2)²` for `E_i` at split primes, and `(C(n, 2)² + C(n, 2))/2` over all primes, within five standard errors | done 27 Nov 2026 | see git log |
| 10(b) | T2 `[Lean]` (`TauTrack/HodgeOnPowers/CodimTwo.lean`). **For `n = 2, 3`, with and without CM, the Hodge classes of `Eⁿ` in degrees 2 and 4 are spanned over `ℚ` by the divisor classes and by their products, of dimensions `3, 6` / `4, 9` (degree 2) and `1, 6` / `1, 9` (degree 4).** Coordinate model of `Λ^k ℚ^{2n}` by bitmasks; Hodge classes = common kernel of the Lie algebra (`e, f` for `SL₂`; `J` for `U(1)`); a squeeze in integers (`ker_eq_range_of_cert`) with certificates from `codim2_lean_certs.py`, checked by `decide +kernel`. Standard axioms. `n = 4` is certified by script only: its kernel check exhausted 42 GB | done 27 Nov 2026 | see git log |
| 10(c) | T2 `[script]` (`codim3_index.py`). **Products of `k` divisors span `Hdg^{2k}(Eⁿ)` over `ℚ` for `2k ≤ n ≤ 6`; at `E⁶`, codimension 3, of dimension 175 (no CM; Narayana `N(7, 4)`) and 400 (`E_i`). Over `ℤ`, products of divisors span `Hdg⁴(Eⁿ, ℤ)` for `n = 2, 3, 4`, both cases (index 1, by Smith normal form).** | done 27 Nov 2026 | see git log |
| 11 | R4 `[Lean]` (`BirchSwinnertonDyer/AnalyticRank37.lean`). **A newform of prime level `p`, weight 2, trivial nebentypus, with `a_p = −1`, has odd analytic rank** (`odd_analyticRank_of_coeff_prime_eq_neg_one`, from TauCeti's `a_p = −ε_p`, Fricke sign and parity theorems). **Under `Modularity37`, every continuation of `L(37a1, s)` vanishes to odd order at 1, so `rank E(ℚ) = 1 ≤ ord`** (`finrank_le_analyticOrder_37a1`). Standard axioms. `w = −1 ⇒ L(f, k/2) = 0` at every level was already in TauCeti (`L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul`) | done 27 Nov 2026 | see git log |
| 12 | R5: rank two by special cycles. **An attempt, at the author's direction (see CS-R2): targets (A)–(F), one sub-stage each;** the sheet CS-R2 after the attempt | | |
| 11+(b) | Generalised BSD `[Lean]` (`BirchSwinnertonDyer/GeneralisedStatements.lean`), on the author's question (27 Nov 2026). **The centre clause of Beilinson–Bloch–Kato as a Lean `Prop` (`CentreClause`); BSD's rank clause is that clause in codimension 1 with `CH¹ = Cl(ℚ[E])` (the identification with `CH¹(E)_hom` is `[source, S]`), through TauCeti's `E(ℚ) ≃+ Cl(ℚ[E])`; at every level and weight, root number `−1` makes the clause predict a cycle of infinite order; the Euler factor of `f ⊗ f ⊗ f` is `Sym³ · (f at s − 1)²`; the Euler factor of `H⁴(E³)` has the `ζ(s − 2)` factor 6 times after the `Sym²` factor is split off (9 times in the raw product; a polynomial identity, with the exponent written as `dim Hdg⁴(E³)`), and 20 for `E⁴` (`[script]`); `ζ(s − 2)^d·G` has a pole of order exactly `d` at 3 when `G` is continuous at 3 with `G(3) ≠ 0` (for `H⁴(Eⁿ)` that is Shahidi and Kim–Shahidi, `[source, P]`, not formalised).** Since 15(b) `CentreClause` also requires `CH` finitely generated Standard axioms | done 27 Nov 2026 | see git log |
| 12(A) | R5 `[script]` (`heegner_389a.py`). **The Heegner wall at 389, exactly: for all 19 fundamental `−d ≥ −120` with 389 split, the trace `y_K = Σ φ(τ_j)` of the Heegner points is `0` in `C/Λ_E` (to `10⁻²⁰`; asserted exactly since 15(b), before only as torsion of order `≤ 6`), while for `h(−d) ≥ 2` a single Heegner point is not torsion of order `≤ 1000`.** Forced by Gross–Zagier: `ord L(E/K, s) = 2 + ord L(E_{−d}, s)` is odd, so `≥ 3` | done 27 Nov 2026 | see git log |
| 12(B) | R5 `[script]` (`mazur_tate.py`). **The Mazur–Tate elements `θ_ℓ ∈ ℤ[(ℤ/ℓ)^×]` climb the ladder: for every prime `ℓ < 400` off the level, `θ_ℓ` of 11a1 is outside the augmentation ideal `I` (except the two `ℓ` with `a_ℓ = 2`), `θ_ℓ` of 37a1 is in `I` and, at 96 of the 108 pairs `(ℓ, p)` with `p` an odd prime dividing `ℓ − 1`, not in `I²`; `θ_ℓ` of 389a1 is in `I²` at every pair and, at 96 of 108, not in `I³`.** Exact (integers): modular symbols from stage 7 by Manin's continued-fraction trick, the Hecke relation `Σ[a/ℓ] = (a_ℓ − 2)[0]` asserted at every `ℓ`, and membership in `I^k` decided in `ℤ[T]/((1 + T)^{ℓ−1} − 1)` locally at each odd `p` | done 27 Nov 2026 | see git log |
| 12(C)(i) | R5 `[script]` (`padic_L.py`). **The `p`-adic `L`-function of 389a1 vanishes to order exactly 2 at `p = 3, 5, 7, 11, 13`** (`a₀ = a₁ = 0`, `a₂` a `p`-adic unit, exact modulo `3⁶, 5⁴, 7³, 11², 13²`), against order 1 for 37a1 and order 0 for 11a1 at the same primes (except 37a1 at 3, supersingular, and 11a1 at 11, bad). Mazur–Swinnerton-Dyer measure from stage 7's modular symbols; distribution relation and interpolation asserted; residual irreducibility witnessed at each `p`. With Kato's divisibility and Mazur's control theorem (`[source]`, §9 of `S51-sources.md`) and the Lean rank 2 (9(d)(ii)): **`Ш(389a1)[p^∞]` is finite at these five primes** | done 27 Nov 2026 | see git log |
| 12(C)(ii) | R5 `[script]` (`padic_regulator.py`). **The `p`-adic BSD formula of Mazur–Tate–Teitelbaum, `a_r·log_p(γ)^r = (1 − 1/α)²·Reg_p` (`Ш`, `c_v`, torsion all 1), holds for 389a1 (`r = 2`) at `p = 3, 5, 7, 11, 13` and for 37a1 (`r = 1`) at `p = 5, 7, 11, 13`, modulo `p^{n−1+r}`.** The `p`-adic regulator is computed from scratch: Frobenius on de Rham cohomology by Kedlaya's algorithm (trace `a_p`, determinant `p`), the unit-root line, the Mazur–Tate `σ` (pinned by integrality), heights in Stein–Wuthrich's normalisation. Checked against Mazur–Stein–Tate's published regulators of 389a1 at 5 and 7. The period normalisation `φ⁺ = −2λ_E` (389a1), `+2λ_E` (37a1) comes from `√5·L(E, χ₅, 1)/ω₁ = 8, 4` (20 digits). With Kato's integral divisibility: **`Ш(389a1)[p^∞] = 0` for `p = 5, 7, 11, 13`** (Stein–Wuthrich had it, Thm 12.3) | done 27 Nov 2026 | see git log |
| 12(D) | R5 `[script]` (`function_field_bsd.py`). **The BSD formula over `K = 𝔽_q(C)` at rank 2, with the `L`-function from its Euler product over the places of `K`: for `E = C` (E_i, 11a1, 37a1, 389a1 at every good `p ≤ 23`, 30 cases) `L(E/K, s)` vanishes to order exactly 2 at `s = 1` and `L* = (4q − a²)/#E(𝔽_q)² = #Ш·Reg/#E(K)_tors²`** with the regulator from the degree form on `End` (its off-diagonal entry from the twist's point count), the torsion from point counts and `#Ш = n²` (Milne 1968, Thm 3). Also over `𝔽_{p²}` (`Ш` grows to `(n·a)²`), rank 4 when `a_p = 0` (quaternion order), and rank 0 for non-isogenous pairs (`#Ш = (a − a′)²`). The 389a1 curve at `p = 11` has rank 2 over `𝔽₁₁(E)` with generators `1`, `(π − 1)/2` and `#Ш = 4` | done 27 Nov 2026 | see git log |
| 12(E) | R5 `[script]` (`kolyvagin_389a.py`). **Kolyvagin's derived class `κ₅` of 389a1 is non-zero** (`K = ℚ(√−7)`, `ℓ = 5`, `p = 3`): the six Heegner points of conductor 5 at 60 digits, `y_K = 0` and `Tr y₅ = a₅y_K = 0`; complex conjugation `y_i ↦ −y_{2−i}`; `x(y₅)` a root of a sextic over `ℚ` with denominators `5^a7^b`; `E(K₅)` torsion-free; the derived point `P₅ = Σ iσ^i y₅` is not in `3E(K₅)`, by reduction at `q = 659` for all 24 labellings the Galois structure allows. Kolyvagin's conjecture at `p = 3` for 389a1, recomputed (Jetchev–Lauter–Stein 2009). `P₅ ≡ ±(1, 0)` modulo 3 at every tested prime, the other classes of `E(ℚ)/3` excluded; so `κ₅ = ±δ(1, 0)` if `Ш[3] = 0` | done 27 Nov 2026 | see git log |
| 12(F) | R5 `[script]` (`geodesic_wall.py`) and record. **The real-quadratic wall: the class sums of closed-geodesic periods vanish exactly at 37 (29 discriminants) and 389 (31), while the genus-twisted sums do not**; at 11 the integers reproduce S48's periods (unit `−Ω/10`). Darmon's points (trace carries `L′(E/K, 1) = 0` at 389) and generalised Kato classes recorded and graded. **CS-R2 written**: the wall is the absence of any construction of two independent points (or a cycle of height `L″(E, 1)`) over `ℚ`; the attempt reaches it from (A), (B), (C), (E), (F); over `𝔽_p(E)` the rank-2 formula is Tate's and Milne's theorem, reproduced by script (D). Stage 12 complete | done 27 Nov 2026 | see git log |
| 13 | T3, T4 `[Lean]` (`WeilSeed/Member.lean`, `WeilSeed/Coordinates.lean`, `WeilSeed/Transport.lean`) and sheets. **`X × X̂` with its `√−d`-action is S47's member `seedP Z = [[−Z̄, −Z], [1, 1]]`**: `jfam_seedP` (`Jfam k k (seedP Z) = J_Z`), `seed_member` (in the `K`-coordinates `Φ(x, m) = m − i√d·Jx`, `Φ∘η = i√d·Φ` and `Φ∘J_{X×X̂} = Jfam(seedP Z)∘Φ`; `Φ` injective). The seed is named: `weil_algebraic_of_seed` is S48's shape with `P₀ = seedP Z` (a specialisation; it holds for any `P₀`). **`Sp(M)` acts on `X × X̂` `K`-linearly with `K`-determinant 1** (`lefAct_kLinear_det_one`), so it fixes the Weil classes (`[hand]`); it contains the Lefschetz group of `X × X̂` (`[hand]`), and with Milne's theorem (`[memory]`) the seed's Weil classes are products of divisor classes for every `Z`: `hseed` holds by `[hand]` + `[memory]`, not in Lean (`Alg` is abstract; the identification of `WeilHodge`'s classes with MarkmanShape's under `Φ` is `[script]`, S48 6(a)). CS1, CS2 unchanged; CS5 open, sheets updated | done 27 Nov 2026 | see git log |
| 14 | E5 `[script]` (`eta_span.py`). **At a prime `p`, the eta quotients of weight `k` form one chain `f₀·u^{j r_p}`, spaced by the cuspidal index `n_p` in the order at `∞`**, so there are at most `⌊(p + 1)k/(12n_p)⌋ + 1` of them against `dim S_k(Γ₀(p)) ≈ (p + 1)(k − 1)/12`. Rouse–Webb's answer asserted by enumeration: on the ladder only `S₂(Γ₀(11))` is spanned (`η(z)²η(11z)²`); 23 has one of two dimensions; 37, 389, 5077 have no weight-2 eta quotient (they exist only in weights `12 ∣ k`, `4 ∣ k`, `12 ∣ k`); no `M₂(Γ₀(p))` is spanned (`p < 1000`). For `p < 1000`, `k ≤ 48`: `M_k(Γ₀(p))` is spanned by eta quotients, in every weight where they exist, exactly at the genus-0 primes `2, 3, 5, 7, 13` (`n_p = 1` iff `p − 1 ∣ 12`), and a non-zero `S_k(Γ₀(p))` is spanned by eta quotients exactly there and at `(11, 2)`. **`M₂₄` record**: the 21 cycle-shape eta products are multiplicative cusp forms (Hecke relations to `n ≤ 400`); the six of weight 2 are the newforms of 11a1, 14a1, 15a1, 20a1, 24a1, 36a1 (point counts, `p < 400`), each of root number `+1` and `L(f, 1) ≠ 0`; `[1·23] = (θ_{[1,1,6]} − θ_{[2,1,3]})/2` | done 27 Nov 2026 | see git log |
| 15(a) | D4, the inputs file's carried items `[Lean]` (`CyclesOnTori/InputWitnesses.lean`; S48 `CyclesOnTori/AbelJacobiClass.lean`). **F1 fixed**: `PoincareFormula g Jac Alg` is stated on a locus `Jac` (the Jacobians) with `Alg` depending on the point, and `poincare_span_le` needs `Z ∈ Jac`; witnesses `poincareFormula_top`, `not_poincareFormula_bot`. Row 1's witnesses `kunnethInput_model`, `not_kunnethInput_off`. Row 4's degree-1 witness not added (no bridge from our Siegel forms to Mathlib's `CuspForm`; recorded). The independent review begun (15(b)) | done 27 Nov 2026 | see git log |
| 15(b) | D4: **the review by four independent readers** (BSD Lean in two parts, Hodge Lean, the stage table; 27 Nov 2026), every finding checked against the code. No `sorry`, `axiom` or `native_decide` in the S51 files of `TauTrack/` (present paths in `docs/NAMING-MAP.md`); all 21 S51 scripts rerun, exit 0. **Two named inputs fixed `[Lean]`**: S48's `SemiregularTransport` was false for natural `Alg` (S47's family contains non-algebraic tori; Voisin 2002) and now requires one `K`-rational polarisation `H` of every member (`IsKRational d H`, `IsPolarisedBy H P`: the Riemann conditions; witnesses `isKRational_sigForm`, `isPolarisedBy_one`); `CentreClause` read infinite rank as 0 and now requires `CH` finitely generated. Recorded, not removed: `LFunction37_apply_37` carries the parity under `coeff`; `hseed` is the conclusion at the seed and `weil_algebraic_of_seed` holds for any `P₀`; `maninLattice` is equivalent to the old input (the 5 is what is proved); `rank` for 11a1 stays CS-R1 (the 37a1 route fails at 2). Wording fixed in 20 files (one sign error at `k = 2`, one false congruence line, overreaches listed in `docs/batches/S51-inputs.md`, findings F5–F9); three scripts now assert what the table claims. The 37a1 descent names suffixed `_curve37Model` | done 27 Nov 2026 | see git log |
| 16 | The package: `docs/batches/S51-package.md`, HODGE-STATUS, DICTIONARY §12, ROADMAP row S51 | done 27 Nov 2026 | `docs/batches/S51-package.md` (the two ladders with Lean names at each rung, the eta track, the queue, the construction sheets, the ledger as Appendix A); an unpublished working note; `docs/DICTIONARY.md` §12 (19 entries); ROADMAP row S51 done; outlines added for 10(c), 12(A), 12(B), 12(D), 12(F); every ledger row has a final status. See git log |

## The queue (plan §6; one result at a time)

| # | Result | Track | Target | Stage | Status |
|---|---|---|---|---|---|
| 1 | `logDeriv (η(z)/η(Nz))` for every `N`; `logDeriv u = πi·Ẽ₂` at 11 | E1 | `[Lean]` | 1 | done |
| 2 | The ladder, convergent: heights to 25 digits, roots, saturation | R0 | `[script]` | 2 | done |
| 3 | Poles count cycles: Rankin–Selberg means; `ρ` by Frobenius | T0 | `[script]` | 3 | done |
| 4 | Rank 0 for 11a1 by 2-descent; BSD for 11a1 from three inputs | R1 | `[Lean]` | 4 | rank 0: `[script]` (Selmer group trivial), Lean open with CS-R1; BSD for 11a1: `[Lean]` from four inputs, the Manin one in lattice form (4(b)); inputs graded (4(c)) |
| 5 | `ρ(E × E′) = 2 + rank Hom`; the ladder `ρ = 2, 3, 4` | T1 | `[Lean]` | 5 | 5(a) done: the rank formula, the integral statement, the ladder; 5(b) done: the intersection form and the Gram determinants; 5(c) done: `ρ = 4` iff `τ` quadratic, conjugation; 5(d) done: the leading coefficient over `𝔽_p` |
| 6 | `Δ(z)/Δ(Nz)` on `Γ₀(N)`; the roots at 23, 37 | E2, E3 | `[Lean]` | 6 | done, at every `N > 1` |
| 7 | The split of `S₂(Γ₀(p))`; exact `L(E, 1)/Ω` by modular symbols | E4 | `[script]` | 7 | done, at 11, 23, 37, 389; with the Dedekind–Rademacher homomorphism and the two Eisenstein classes modulo `n_p` |
| 8 | `r ≤ rank` for 37a1, 389a1, 5077a1 | R2 | `[Lean]` | 8 | done: `1 ≤ rank` (TauCeti), `2 ≤ rank`, `3 ≤ rank` for 37a1, 389a1, 5077a1, each curve torsion-free |
| 9 | Exact ranks by 2-descent | R3 | `[Lean]` | 9 | 9(a) done: `#Sel₂(37a1) = 2` by script, and a Lean route that needs no image at 2; 9(b) done: the parity at 2 in Lean, general and for the field of 148; 9(c) done: `rank 37a1 = 1`, `E(ℚ) ≅ ℤ`, `#Sel₂ = 2` in Lean; 9(d)(i) done: rank 389a1 = 2 and rank 5077a1 = 3 by script, through `h = 1, 2` of the cubic fields; 9(d)(ii) done: `rank 389a1 = 2`, `E(ℚ) ≅ ℤ²`, `#Sel₂ = 4` in Lean, with class number 1 for the field of 1556; 9(d)(iii) done: `rank 5077a1 = 3`, `E(ℚ) ≅ ℤ³`, `#Sel₂ = 8` in Lean, with class number 2 for the field of 20308; 9(e)(i) done: `#Sel₂ = 2^r·#E[2]·#Ш[2]` for TauCeti's `Ш`, and `Ш[2] = 0` for 389a1 and 5077a1, in Lean; 9(e)(ii) done: `Ш(37a1)[2] = 0` and the generator class of `E(ℚ)/2E(ℚ)` in Lean. **Stage 9 complete** |
| 10 | Codimension 2 on `Eⁿ` | T2 | `[script]`, `[Lean]` | 10 | 10(a) done: the counts `n²(n² − 1)/12` and `C(n, 2)²`, the span by products of divisors (`n ≤ 6`), and the pole at `s = 3` (Frobenius exact, means) by script; 10(b) done: `n = 2, 3` in Lean, both cases, degrees 2 and 4; 10(c) done: codimension 3 on `E⁶` (175, 400) spanned by triple products, and integral index 1 in codimension 2 for `n ≤ 4`, by script. Stage 10 complete |
| 11 | The functional equation at level `N`; the analytic half for 37a1 | R4 | `[Lean]` | 11 | done: TauCeti had the sign theorems; ours is the prime-level `a_p = −1` corollary and `rank ≤ ord` for 37a1 under `Modularity37` |
| 12 | Rank two by special cycles | R5 | `[script]`, CS-R2 | 12 | (A) done: the Heegner traces vanish at 389; (B) done: Mazur–Tate's `θ_ℓ` in `I^r` at ranks 0, 1, 2, exactly `r` at most pairs; (C)(i) done: the `p`-adic `L`-function of 389a1 has order exactly 2 at five primes, so `Ш(389a1)[p^∞]` is finite there (with Kato and Mazur); (C)(ii) done: the `p`-adic BSD formula at rank 2 (389a1, five primes) and rank 1 (37a1, four primes), with the `p`-adic regulator from Kedlaya's algorithm, so `Ш(389a1)[p^∞] = 0` at `p = 5, 7, 11, 13` (with Kato); (D) done: BSD over `𝔽_q(E)` at rank 2 from the Euler product (and ranks 0, 4); (E) done: Kolyvagin's derived class `κ₅` at 389a1 is non-zero (`K = ℚ(√−7)`, `ℓ = 5`, `p = 3`), and `≡ ±δ(1, 0)` at every tested prime; (F) done: the geodesic class sums vanish exactly at 37 and 389 (genus twists do not), Darmon's points and generalised Kato classes recorded; CS-R2 written. **Stage 12 complete** |
| 13 | Beyond products of divisors; the seed `P₀` | T3 | `[Lean]`, CS | 13 | done: the seed is S47's member `seedP Z` (`seed_member`, `jfam_seedP`), so `weil_algebraic_of_seed` starts from it; its Weil classes are fixed by `Sp(M)` (`lefAct_kLinear_det_one`), hence Lefschetz classes (`[hand]`, Milne `[memory]`; not Lean); CS1 (Schoen), CS2 (the sixfold) unchanged, sheets updated |
| 14 | Exterior powers of Hodge structures | T4 | `[Lean]` or CS5 | 13 | CS5, open: TauCeti (pin `522d48f`) has Tate twists, duals, products and internal Hom of Hodge structures; Mathlib has `⋀[R]^n M` with a basis and a Hodge star; the sheet says what is missing |
| 15 | Eta quotients spanning cusp forms | E5 | `[source]`, `[script]` | 14 | done: Rouse–Webb's answer by enumeration (only `S₂(Γ₀(11))` on the ladder); the chain spaced by `n_p`; the genus-0 primes; the 21 `M₂₄` shapes recorded, the six of weight 2 identified with rank-0 curves |
| 16 | The inputs and the independent review | D4 | `[Lean]`, review | 15 | done: F1 fixed and witnesses (15(a)); four independent readers, F5 (`SemiregularTransport` polarised) and F7 (`CentreClause` finite) fixed in Lean, F6, F8, F9 recorded, wording fixed (15(b)) |
| 17 | The package | D1–D3 | docs | 16 | done (stage 16): `docs/batches/S51-package.md`, HODGE-STATUS §7, DICTIONARY §12, ROADMAP row S51 |

## Components (filled as they are proved)

- **The seed in S47's family** (stage 13, `[Lean]`, `TauTrack/WeilSeed/Member.lean`, `WeilSeed/Coordinates.lean`, `WeilSeed/Transport.lean`): `seedP`, `det_seedP` (`(2i)^k det Y`), `isUnit_det_seedP`, `cx_siegelJ_mul_seedP`, **`jfam_seedP`**; `kMat` (`Φ(x, m) = m − i√d·Jx`), `kMat_mul_eta`, `kMat_mul_dualJ`, `kMat_mulVec_injective`, **`seed_member`**; `lefAct`, `etaMat_comm_lefAct`, `kMat_mul_lefAct`, **`lefAct_kLinear_det_one`**; `weil_algebraic_of_seed`. For stages 15, 16 and CS5.
- **The rank of 37a1** (stage 9(c), `[Lean]`, `TauTrack/Descent/Rank37.lean`): the model `curve37Model`
  (`y² = x³ − x + 1/4`, `Δ = 37`), `variableChange37_smul`, `irreducible_cubic148_int`/`_rat`,
  `irreducible_f_curve37Model`, `exists_generator_curve37Model` (`θ = 2T`, the hypotheses of `Cubic148`),
  `isIntegralClosure_factor`, `factorEquivCurve37Model` (TauCeti's factor ring `≃ 𝓞 K`), `two_dvd_of_mem_primesAbove_curve37Model`,
  `isSquare_norm_projFactor_curve37Model`, **`selmerGroup₂_curve37Model_le_selmerGroupA_empty`**, **`card_selmerGroupA_empty_curve37Model`** (`= 8`),
  `exists_smallest_root_curve37Model`, `unitT37`, `norm_unitT37`, `unitT37_mem_selmerGroupA`, **`card_selmerGroup₂_curve37Model_le_two`**,
  `pointEquiv37`, **`finrank_point_curve37a1`** (`= 1`), **`card_selmerGroup₂_curve37Model_eq_two`**,
  **`nonempty_addEquiv_int_point_curve37a1`**. For 9(d), 9(e).
- **The parity at 2** (stage 9(b), `[Lean]`, `TauTrack/Descent/ParityAtTwo.lean`): `odd_card_of_isUnit_two`,
  `odd_norm_of_notMem` (for `𝓞 F`), `padicValRat_norm_eq_neg_toAdd_valuationOfNeZero` and
  `two_dvd_toAdd_valuationOfNeZero_of_isSquare` (any Dedekind domain `B` with fraction field `L` finite over `ℚ`);
  in `Cubic148`: `absNorm_span_generator`, `isMaximal_span_generator`, `eq_span_generator_of_two_mem`,
  `primeAboveTwo`, `odd_norm_of_notMem_span_generator`, `two_dvd_toAdd_valuationOfNeZero_of_isSquare`. For 9(c),
  9(d).
- **2-descent for 37a1** (stage 9(a), `[script]`, `descent_37a.py`): arithmetic in `ℤ[θ]`, `θ³ = 4θ − 2` (`mul`,
  `norm`, `vp`, `signs`); `sqrt_in_K` (square roots through the three real embeddings, checked exactly); the four
  levels of the Selmer bound; `class_of` (the class of `μ(nP)`); `ec_add` on `y² + y = x³ − x`; units modulo `θ⁷`
  and their squares. For 9(b)–(d).
- **The cubic field of discriminant 1556** (stage 9(d)(ii), `[Lean]`, `TauTrack/Descent/Cubic1556.lean`):
  - General lemmas: `nonempty_quotient_ringEquiv_zmod` (a prime of norm `p` has residue ring `ZMod p`) and
    `isPrimePow_absNorm`.
  - In `Cubic1556`: `discr_polynomial` (1556), `discr_pos_and_le`, `nrRealPlaces_eq_three`, `norm_generator`
    (`−2`) and `norm_one_sub_generator` (`−3`).
  - Also in `Cubic1556`: `eq_span_generator_of_two_mem`, `eq_span_one_sub_generator_of_absNorm_eq_three`,
    `absNorm_ne_five_and_seven`, `isPrincipalIdealRing`, `classNumber_eq_one`, `units_rank_eq_two` and
    `odd_norm_of_notMem_span_generator`. Template: TauCeti's `Cubic148`. For 9(d)(ii), and 9(d)(iii) as a
    template.
- **The rank of 389a1** (stage 9(d)(ii), `[Lean]`, `TauTrack/Descent/Rank389.lean`):
  - The model: `curve389Model = ⟨0, 1, 0, −2, 1/4⟩` (`IsCharNeTwoNF`) and `variableChange389_smul`.
  - The field: `irreducible_cubic1556_int` (no root modulo 5) and `exists_generator_curve389Model`.
  - The bound: `selmerGroup₂_curve389Model_le_selmerGroupA_empty`, `card_selmerGroupA_empty_curve389Model`
    (8) and `card_selmerGroup₂_curve389Model_le_four`.
  - The results: **`finrank_point_curve389a1`** (= 2), `card_selmerGroup₂_curve389Model_eq_four`, the
    `HasUniqueDiv` instance and **`nonempty_addEquiv_point_curve389a1`**.
- **The cubic field of discriminant 20308** (stage 9(d)(iii), `[Lean]`, `TauTrack/Descent/Cubic20308.lean`):
  - General lemma: `mk0_eq_inv_of_span_eq_mul` (`(α) = P·J` gives `[P] = [J]⁻¹`).
  - In `Cubic20308`: `discr_polynomial` (20308), `discr_pos_and_le`, `units_rank_eq_two`, **`norm_add_mul`**
    (`N(a + bθ) = a³ − 28ab² − 50b³`), `norm_sub_two` (`−2`) and `norm_generator` (`−50`).
  - The prime above 2: `eq_span_sub_two_of_two_mem` and `odd_norm_of_notMem_span_sub_two`.
  - The prime of norm 5: `eq_of_absNorm_eq_five` (at most one) and `mk0_mul_self_eq_one` (`[Q]² = 1`).
  - The classes: `IsSmall` (`1` or `[Q]`), `isSmall_mul`, `isSmall_inv`, `isSmall_of_mem` (Dedekind's
    cofactor), `isSmall_of_residue`, `isSmall_of_isPrime` (norm `≤ 31`), `isSmall_of_absNorm_le` (by
    `UniqueFactorizationMonoid.induction_on_prime`) and `isSmall`.
  - **`card_classGroup_le_two`** and `classNumber_le_two`. For 9(d)(iii).
- **The rank of 5077a1** (stage 9(d)(iii), `[Lean]`, `TauTrack/Descent/Rank5077.lean`):
  - The model: `curve5077Model = ⟨0, 0, 0, −7, 25/4⟩` (`IsCharNeTwoNF`) and `variableChange5077_smul`.
  - The field: `irreducible_cubic20308_int` (no root modulo 3) and `exists_generator_curve5077Model`.
  - The bound: `selmerGroup₂_curve5077Model_le_selmerGroupA_empty`, `card_selmerGroupA_empty_curve5077Model_eq`
    (`8·#Cl[2]`, through `ClassGroup.mulEquiv`), `two_mul_card_selmerGroup₂_curve5077Model_le` and
    `card_selmerGroup₂_curve5077Model_le_eight`.
  - The results: **`finrank_point_curve5077a1`** (= 3), `card_selmerGroup₂_curve5077Model_eq_eight`,
    **`classNumber_factor_curve5077Model`** (= 2), the `HasUniqueDiv` instance and
    **`nonempty_addEquiv_point_curve5077a1`**.
- **`Ш[2]` from an explicit count** (stage 9(e)(i), `[Lean]`, `TauTrack/Descent/ShaTwo.lean`):
  - In `ShaTwo`, over any number field `K`: `InfCompletion` (the completion at an infinite place, as TauCeti's
    `Place.Completion (.inr w)`, with its instances fixed), `selmerGroup_place_eq_inf`,
    `card_selmerGroup_two_place` (cohomological `#Sel₂` at all places = explicit `#Sel₂` at the infinite
    completions), `card_quotient_two` (`#E/2E = 2^r·#E[2]`), **`card_selmerGroup₂_eq`**
    (`#Sel₂ = 2^r·#E[2]·#Ш[2]`) and **`sha_torsionBy_two_eq_bot`**.
  - For the curves: **`sha_torsionBy_two_curve389Model`**, **`sha_torsionBy_two_curve5077Model`**. The Selmer
    counts of 9(d)(ii)–(iii) now take any family `Loc`. For 9(e)(ii), 12.
  - Towers (stage 9(e)(ii)): `selmerGroup_le_of_tower` (Selmer for a family implies Selmer for any family
    over it) and **`card_selmerGroup₂_le_of_tower`** (a count at fields over the infinite completions bounds
    the count at the completions).
  - For 37a1: **`sha_torsionBy_two_curve37Model`**; `exists_middle_root_curve37Model` (`e ∈ [1/4, 3/8]`),
    `nonsingular_point37`, `point37 = (0, 1/2)`, **`two_nsmul_ne_point37`**, **`eq_zero_or_eq_point37`**. In
    `Descent/Rank37.lean`, `card_ker_nsmul_two_curve37Model` and `finrank_point_curve37Model` are now public.
- **2-descents for 389a1 and 5077a1** (stage 9(d)(i), `[script]`, `descent_389_5077.py`): the class `Cubic`
  for any monic integral cubic with `𝓞_K = ℤ[θ]`. It provides exact signs at the real places (rational brackets),
  prime ideals by Kummer–Dedekind (`primes_above`), the factorisation of `(u)` (`factor`: Hensel at simple roots,
  norms elsewhere), and non-square certificates (`nonsquare_witness`: a quadratic non-residue at a degree-one
  prime). Also the class-group closure from smooth relations, and units as quotients of elements with equal
  ideals. For 9(d)(ii), 12.
- **Rank lower bounds by reduction** (stage 8(a), `[Lean]`, `TauTrack/Descent/RankLower.lean`):
  `even_sum_mul_of_sum_zsmul_eq_zero`, `linearIndependent_of_forall_even`, `sum_zsmul_eq_zero_of_mapAlong`,
  `sum_zsmul_some_zmod_eq_zero`, `torsion_eq_bot_of_coprime`, `two_nsmul_eq_zero_of_torsion_eq_bot`. In
  `Descent/RankLower389.lean`: `curve389a1`, `equation_curve389a1_iff`, `Δ_curve389a1`, `points389`,
  `card_point_curve389a1_zmod_two`, `card_point_curve389a1_zmod_seven`, `torsion_curve389a1_eq_bot`,
  `even_of_sum_zsmul_points389_eq_zero`, `linearIndependent_points389`, `two_le_finrank_point_curve389a1`. The
  search for certificates: `scripts/numerics/rank_lower_certificates.py`. For stages 8(b), 9, 12.
  In `Descent/RankLower5077.lean` (stage 8(b)): `curve5077a1`, `equation_curve5077a1_iff`, `Δ_curve5077a1`, `points5077`,
  `card_point_curve5077a1_zmod_two`, `card_point_curve5077a1_zmod_three`, `torsion_curve5077a1_eq_bot`,
  `even_of_sum_zsmul_points5077_eq_zero`, `linearIndependent_points5077`, `three_le_finrank_point_curve5077a1`;
  `card_point_curve37a1_zmod_two`, `card_point_curve37a1_zmod_three`, `torsion_curve37a1_eq_bot`,
  `one_le_finrank_point_curve37a1`.
- **Modular symbols at a prime level** (stage 7, `[script]`, `eisenstein_split.py`): `level(N, curves)` (the Manin
  symbols on `P¹(𝔽_N)`, a `ℤ`-basis of `M*`, `δ`, `T₂`, `T₃`, `ι`, the Eisenstein functional, the eigenvectors
  `φ⁺`, `φ⁻` of a curve), `charpoly` (Faddeev–LeVerrier in integers), `polysqrt`; `ded` (Dedekind sums by
  reciprocity), `Phi` (`Φ_N`), `gamma_x` (the element of `Γ₀(N)` of a closed symbol), `log_eta`. For stages 11,
  12, 14.
- **The eta quotient on `X₀(N)`** (stage 6, `[Lean]`, `TauTrack/EtaQuotients/RootFunction.lean`): `rootExponents`,
  `etaQuotient_rootExponents`, `etaQuotient_rootExponents_smul`, `etaRoot_smul`, `discriminantQuot_smul`,
  `etaQuotientOrder_etaRoot_zero`, `natCast_mul_etaQuotientOrder_etaRoot_one`, `orderAtInfty_etaRoot`,
  `orderAtInfty_etaRoot_S`, `etaQuot11_smul_of_criterion`. For stages 7, 14.
- **The pole over `𝔽_p`** (stage 5(d), `[script]`, `artin_tate_products.py`): `end_index` (the index of `ℤ[π]`
  in `End` by the torsion test on the curve and its twist), `count_Fp2`, the table of `#Br`. For stage 12.
- **Endomorphisms and conjugation** (stage 5(c), `[Lean]`, `TauTrack/HodgeOnPowers/ProductEndomorphisms.lean`):
  `IsQuadratic`, `finrank_homLattice_self_eq_two_iff`, `finrank_hodgeClasses_self_eq_four_iff`,
  `finrank_hodgeClasses_self`, `det_gram_quadratic`, `mem_ellipticHodgeEndomorphisms_of_mem_homLattice`;
  `conjClass`, `conjHom`, `conjClass_graphClass`, `inter_conjClass`, `conjClass_mem_hodgeClasses`,
  `fixedHodge`, `finrank_fixedHodge`, `fixedHodge_eq_span`. For 10, 13, 16.
- **The intersection form on `E × E′`** (stage 5(b), `[Lean]`, `TauTrack/HodgeOnPowers/ProductIntersection.lean`): `inter`
  (minus S43's `wedgeZ`), `polar`, `inter_decomp`, `inter_graphClass`, `degree_mul_im`, `degree_pos`, `gram`,
  `det_gram_fibres`, `det_gram_graph`, `det_gram_five`, `gram_fourCurves`, `det_gram_fourCurves`,
  `graphClass_one`, `graphClass_I`. For 5(c), 10, 13.
- **Hodge classes of `E × E′`** (stage 5(a), `[Lean]`, `TauTrack/HodgeOnPowers/ProductPicard.lean`): `omegaProd`,
  `hodgeProd` (a TauCeti `HodgeStructure` on `Λ²ℤ⁴`), `mem_hodgeClasses_prod`, `homLattice`, `reducedGraph`,
  `degree`, `graphClass` (`graphClass_eq_pluckerZ`), `hodgeClassesProdEquiv`, `finrank_hodgeClasses_prod`,
  `integralHodgeConjectureFor_prod`, `mem_homLattice_mul_I`, the four instances. For 5(b), 5(c), 10, 13.
- **The Manin input in lattice form** (stage 4(b), `[Lean]`, `TauTrack/BirchSwinnertonDyer/ManinLattice11.lean`): `omegaLattice11`,
  `IsRealPeriod` (with `unique`), `isRealPeriod_omegaLattice11` (`10πκ`), `Lf_one_eq` (`L(f, 1) = 2πκ`),
  `realPeriod_eq_five_mul_Lf_one`, `ManinBSDInputs11`, `birchSwinnertonDyer_11a1_of_lattice`. For stage 4(c), 7, 16.
- **2-descent, exactly** (stage 4(a), `[script]`, `descent_11a.py`): arithmetic in `ℤ[β]`; quadratic characters at
  primes of degree 1; squares in `ℚ₂(β)` modulo `β⁷`; the image of `E(ℚ₂)`. For stage 9 (37a1 on the same pattern).
- **Cycles on products** (stage 3, `[script]`, `poles_count_cycles.py`): `velu` (quotient by a cyclic subgroup of
  odd order), `cyclotomic_factors` (which powers of Frobenius have eigenvalue `pⁿ` on `H¹ ⊗ H¹`), the Gram
  matrices of `(h, v, Γ_f)` and of the four curves, conjugation on the four curves. For stages 5 and 10.
- **The ladder's numbers** (stage 2, `[script]`, `rank_ladder_heights.py`): `Ω`, `R`, `L^{(r)}(1)/r!`, the Gram
  matrices, the bounds on `ĥ − h`, the least heights; the functions `hhat` (the real series), `phi_bounds` (exact),
  `search`, `G` (Cremona's `G_r` by its series). For stages 7–9, 11, 12.
- **`dlog` of the eta quotient** (stage 1, `[Lean]`): `logDeriv_eta_div_eta_mul`, `logDeriv_eta_div_eta_mul_pow`
  (every `N ≥ 1`, every power `r`); `etaRootExponent` (`r_N`), with `etaRootExponent_mul`
  (`r_N·(N − 1) = 24·cuspidalIndex N`), `even_etaRootExponent`, `etaRootExponent_eq_two_mul_den`; the expansion
  `etaRootExponent_div_mul_coeff_zero`, `div_mul_coeff_correctedE2`; at 11, `etaQuot11_eq`, `logDeriv_etaQuot11`,
  `eta_arrow_eleven`. For stage 6 (the divisor at every prime) and stage 7 (the Eisenstein split).

## Open problems

None yet beyond the walls of plan §5.

## Construction sheets

### CS-R1, opened in stage 0(a): 2-descent for 11a1 against TauCeti's template

**Closed for 11a3 in S52 step 1 (27 Nov 2026).** The last cut did not need the image of `E(ℚ₂)`: in the coordinates
of `s`, "`x − T = η·s²`" is a pair of integer quadratic equations with no solution, by descent at 2
(`TauTrack/ParityDescent/ParityObstruction11.lean`). The descent image of 11a3 is trivial, its rank is 0 and `#E(ℚ) = 5`, in Lean
(`TauTrack/ParityDescent/Rank11.lean`). What remains for 11a1 is the 5-isogeny as a TauCeti `Hom`: `docs/batches/S52-progress.md`,
CS-R1b. The sheet below is kept as written.

- **Objects.** `W : Y² = f(X) = X³ − 4X² − 160X − 1264`, the model of 11a1 with `X = 4x`, `Y = 4(2y + 1)`
  `[hand]`; its étale algebra `A = ℚ[X]/(f)`; the descent map `μ : W(ℚ) → A^×/(A^×)²`, `P ↦ x(P) − T`
  (TauCeti `MordellWeil/XSubT.lean`); the Selmer group `Sel₂ ⊂ A^×/(A^×)²` cut out by the local images.
- **How they interact.** `E(ℚ)/2E(ℚ) ↪ Sel₂`; `2^rank·#E(ℚ)[2] ≤ #Sel₂` (`pow_rank_le_card_selmerGroup₂`). For 11a1
  `E(ℚ)[2] = 0` (the torsion is `ℤ/5`), so `rank = 0` iff `Sel₂ = 1` when `Ш[2] = 0`.
- **What cannot work as it stands.** The global bound `pow_rank_add_one_le_prod` assumes `v(disc f) ≤ 1` at
  every prime. Here `disc f = 2⁸·(−11⁵)` (checked by computer, stage 0(a)). No integral model of 11a1 has
  `11⁵ ∤ disc f`, because the minimal discriminant is `−11⁵`. And a model `y² = f(x)` always has bad reduction at 2,
  so for a curve with good reduction at 2 it has `v₂(Δ) ≥ 12` and `2⁸ | disc f` (`Δ = 16·disc f`) `[hand]`. The same
  obstruction at 2 holds for 37a1, 389a1 and 5077a1: `disc f = 2⁸·37`, `2⁸·389`, `2⁸·5077` for the models
  `X³ − 16X + 16`, `X³ + 4X² − 32X + 16` and `X³ − 112X + 400`.
- **What works nearby.** `two_mul_card_selmerGroup₂_le_card_selmerGroupA` with `S = {2, 11}`:
  `2·#Sel₂ ≤ #A(S, 2)`, the `S`-unramified square classes. That group is too large to give rank 0 alone.
- **What is missing.** The local images `μ(W(ℚ₂))` and `μ(W(ℚ₁₁))` (sizes `2·#W(ℚ₂)[2]` and `#W(ℚ₁₁)[2]`,
  `[source, P]`: Schaefer–Stoll 2004, Lemma 4.4 and §5; at the real place `#W(ℝ)[2]/2`, `[hand]` from Cremona §3.6), and the cubic field `ℚ[X]/(f)` (its discriminant, class group, units),
  in TauCeti's `LocalCondition.lean` language. TauCeti defines the local condition and base change, and proves
  unramifiedness where `v(disc f) ≤ 1` (`SquarefreeDiscriminant.lean`); it does not compute images at other
  primes.
- **What to read.** TauCeti `MordellWeil/LocalCondition.lean`, `SelmerGroupA.lean`, `SemilocalComparison.lean`;
  Cremona, *Algorithms*, §3.6; Schaefer–Stoll, "How to do a `p`-descent on an elliptic curve". A classical
  proof of rank 0 for 11a1 was not located in the textbooks tried; Billing–Mahler 1940 treat 11a3 (`[source, S]`),
  and Mazur 1977 gives `J₀(11)(ℚ) = ℤ/5` (`[source, S]`): `docs/batches/S51-sources.md` §2.
- **Decision for stage 4.** Compute the cubic field and the two local images by script first. Then decide between
  the local-image route in Lean and a recorded sheet.
- **Stage 4(a): the script, and the decision.** `descent_11a.py` does the descent on **11a3**
  (`Y² = X³ − 4X² + 16`, `disc f = −2⁸·11`), where 11 need not be in `S` (`v₁₁(disc f) = 1`), so `S = {2}`:
  - `K = ℚ(β)`, `β³ − 2β² + 2 = 0`, discriminant `−44`, class number 1, `(2) = (β)³`; `θ = 2β`. The root of 11a1's
    cubic is `−14β + 8β²`: the same field.
  - `A({2}, 2)` has order 8, generated by `−1`, `ε = β − 1`, `β`. TauCeti's
    `two_mul_card_selmerGroup₂_le_card_selmerGroupA` then gives `#Sel₂ ≤ 4`: rank `≤ 2`.
  - The classes of square norm are `1` and `η = 1 − β`: rank `≤ 1`. The real place does not help (`η > 0` there,
    as its norm is positive), and at 11 every unramified class of square norm is in the local image (`[hand]`: both
    sets have 2 elements).
  - The image of `E(ℚ₂)` in `K₂^×/(K₂^×)²` is `{1, [5 − θ]}`, and `η` is in neither class. So `Sel₂ = 1`.
  - **What Lean is missing, exactly**: one local statement, *for every point `P` of `W` over `ℚ₂`,
    `μ(P) ≠ [η]`* (or the full image `{1, [5 − θ]}`), in TauCeti's `localCondition (v.adicCompletion ℚ)` at
    `v = 2`. It needs the totally ramified cubic extension `ℚ₂(β)`, its squares (a unit is a square iff it is one
    modulo `β⁷`), and the case analysis on `X` (`X ≡ 0 mod 4`, `X ≡ 5 mod 8`, `X = u/4^k`). Besides it: the count
    of `A(S, 2)` for `S ≠ ∅` (TauCeti has `card_selmerGroupFactor_empty`), the cubic field of discriminant
    `−44` on the pattern of TauCeti's `Cubic23`, and, to pass from 11a3 to 11a1, the 5-isogeny as a homomorphism
    of Mordell–Weil groups. **Corrected in stage 4(c)**: TauCeti has this last piece in general form
    (`veluIsogeny W Φ : W → W/Φ` for a finite subgroup `Φ`, of degree `#Φ` and kernel `Φ`;
    `eq_veluCurve_of_equation` to identify the quotient; and `finrank ℤ (PointModTorsion W₁) =
    finrank ℤ (PointModTorsion W₂)` along any non-zero map, `MordellWeil/PointModTorsion/Isogeny.lean`). What is
    missing there is only the instance: that the quotient of 11a3 by `⟨(0, 0)⟩` is 11a1 (stage 3 has it by
    script).
  - **Decision.** Recorded as open. The same local statement at 2 is what every rung needs (stage 9): the
    obstruction is one piece of 2-adic analysis, not the arithmetic of the cubic fields. `BSDInputs11.rank` stays
    an input (F3), now checked by an exact script.
- **Stage 9(a): the prime above 2 leaves `S` by the norm.** If `𝔭` is the only prime of `K` above 2 and has
  residue degree 1, then `v₂(N α) = v_𝔭(α)` for every `α ∈ K^×`. So a class of square norm has even valuation at
  `𝔭`, and `Sel₂ ≤ A(S ∖ {2}, 2)` with no local analysis. The hypothesis holds whenever the cubic is Eisenstein at 2.
  That is the case for every curve `y² + y = x³ + a₂x² + a₄x + a₆`, since `θ = 2x` satisfies
  `θ³ + 2a₂θ² + 4a₄θ + 8a₆ + 2 = 0`: for 11a3 (`β³ − 2β² + 2`) and for the three rungs of positive rank. For 11a3
  this removes "the count of `A(S, 2)` for `S ≠ ∅`" from the list above. `A(∅, 2)` has order `2^(1+1) = 4`, the
  norm leaves 2, and rank `≤ 1` follows in Lean from TauCeti's count once the field of discriminant `−44` is in
  place. The last cut, `η ∉ μ(E(ℚ₂))`, still needs the image at 2. The real place cannot supply it: there is one
  real root, `E(ℝ)` is connected, and the norm already forces the sign. At 37a1 the real place does supply it
  (stage 9(a)).

### CS-E, from the plan: the eta multiplier at prime level

**Closed in stage 6**: `TauTrack/EtaQuotients/RootFunction.lean` applies TauCeti's criterion at every `N > 1`.

Largely closed by the scan: TauCeti has the multiplier (`etaMultiplier`, Dedekind-sum and Kronecker forms) and the
eta-quotient criterion of Ligozat type (`etaQuotient_slash_eq_smul`, `etaQuotientChar`, `etaQuotientModularForm`)
with orders at the cusps (`etaQuotientOrder`, Ligozat's formula). Stage 6 applies them.

### CS-L37, from the plan: the newform of level 37 in Lean

Open; to be filled in stage 11.

*Added 27 Nov 2026:* taken up in S52 step 3. The sheet is in `docs/batches/S52-progress.md` ("CS-L37"), written after
step 3(a): four quaternary lattices of level 37 in Lean, with the candidate form `(θ_C − θ_D)/2`.

### CS-R2, from the plan: rank two

Written after the attempt (stage 12(A)–(F), 27 Nov 2026); the sheet follows the target list below. From stage 0(b)
(`docs/batches/S51-sources.md` §§4–5), the starting point:
- The Gross–Kudla cycle with three equal forms of prime level has sign `a_N(f)`, the root number (`w = a_N` is
  `[script]` since stage 2): the cycle case is
  37 and 5077, not 389, and there the conjectured height is 0 because `L(f, s − 1)²` divides the triple product
  `[hand]`. So "the diagonal cycle on `X₀(389)³`" is not the object for rank 2.
- The objects that are proposed for rank 2 over `ℚ`: generalised Kato classes (Darmon–Rotger; `p`-adic, one form
  of weight 2 and two of weight 1, `[memory]` for the weights; conjectural), and over function fields the Heegner–Drinfeld cycles of Yun–Zhang
  (a theorem, for even `r`).
- The trace of the Heegner points is torsion at 389 for every `K` (`[hand]` from Gross–Zagier).

**The author's direction for stage 12** (26 Nov 2026, after the update on stages 0–7): the wall is to be attempted
in our framework, and the work is to move towards that goal, not away from it. So stage 12 is an attempt, and this
sheet is written after it, naming the exact point where it stopped. The targets, each to be made a checkable
statement from what the corpus has (one sub-stage each):
- (A) The Heegner wall, seen exactly at 389: the Heegner points and their trace, torsion (hence 0, since stage
  8(a) proves `E(ℚ)` torsion-free).
- (B) Mazur–Tate: the theta element `θ_ℓ` of 389a1 lies in `I²` (the square of the augmentation ideal), from
  stage 7's modular symbols and discrete logarithm.
- (C) `p`-adic BSD at rank 2.
- (D) `E` over `𝔽_p(E)` as a full rank-2 identity, where the two ladders coincide (stage 5(d)).
- (E) Kolyvagin's derived classes at 389a1.
- (F) Stark–Heegner and generalised Kato classes: recorded, graded.

**The sheet, after the attempt.**

*Objects in our coordinates.*
- `E = 389a1`, `E(ℚ) = ℤ(0, 0) ⊕ ℤ(−1, 1)` (`[Lean]`, 9(d)(ii)).
- `R = 0.15246017794314375162` and `L″(E, 1)/2 = 0.75931650028842677023` (stage 2, `[script]`).
- `L(E, 1) = 0` exactly by modular symbols (stage 7).
- Over imaginary `K`: the Heegner points, zero (12(A); `y_K = 0` for `K = ℚ(√−7)`, 12(E)), and the derived class
  `κ₅ ≠ 0`, `≡ ±δ(1, 0)` (12(E)).
- Over real `K`: the geodesic class sums `P_D = 0`, and genus-twisted sums non-zero (12(F)).
- On the `L`-side: Mazur–Tate's `θ_ℓ ∈ I²` (12(B)); `L_p` with `a₀ = a₁ = 0`, `a₂ ≠ 0` (12(C)(i)) and
  `a₂·log_p(γ)² = (1 − 1/α)²·Reg_p` (12(C)(ii)).
- Over `𝔽_p(E)`: rank 2 with generators `1`, `(π − m)/n` and the BSD identity exact (12(D)).

*How they interact.*
- Order 0 and 1 objects vanish, and order 2 objects do not. The Heegner trace measures `L′(E/K, 1)` and the
  geodesic sum measures `L(E/K, 1)`; both vanish because `L(E, s)` has a double zero.
- The second-order objects all see the regulator:
  - `a₂` is the `p`-adic regulator, exactly (12(C)(ii));
  - `θ_ℓ` modulo `I³` is conjecturally a Mazur–Tate regulator (`[memory]`);
  - `κ₅` is a class modulo 3 that coincides with a rational point (12(E)).
- Over a function field the second point is supplied by Frobenius (12(D)).

*What cannot work, and why.*
- **Gross–Zagier over imaginary `K`**: `L′(E/K, 1) = 0`, so the Heegner point is torsion (12(A)).
- **Waldspurger–Popa over real `K`**: `L(E/K, 1) = 0`, so the class sums vanish (12(F)).
- **Darmon's points**: the trace to `K` carries `L′(E/K, 1)` (Bertolini–Darmon), which is 0 (12(F)).
- **The Gross–Kudla–Schoen cycle with `f = g = h`**: the sign is `a₃₈₉ = +1`, so the cycle lives on a Shimura curve
  cube, not on `X₀(389)³`.
- Each of these produces one point (or class) from a first-order quantity, and rank 2 needs a lattice of rank 2.

*What works nearby.*
- `p`-adic: BSD at rank 2 holds at five primes, and `Ш[p^∞]` is finite there (12(C)).
- Kolyvagin's derived classes: non-zero (12(E)); with Kolyvagin's structure theorem they give Selmer coranks
  (`[memory]`).
- Function fields: Yun–Zhang (`[source, P]`) give the `r`-th derivative as the self-intersection of a
  Heegner–Drinfeld cycle for even `r`, and 12(D) makes rank 2 explicit for constant curves.
- Generalised Kato classes: canonical `p`-adic Selmer classes in analytic rank 2 (conjectural; first non-vanishing
  cases by Castella–Hsieh).

*What is missing.* The exact stopping point:
1. **In the literature** (`[source, P]`, §4): no construction of two independent rational points from special
   points or cycles is known for `E/ℚ` of rank 2. Correspondingly there is no cycle over `ℚ` whose height is
   `L″(E, 1)`. This is the wall itself. Our framework reaches it from five sides ((A), (B), (C), (E), (F)) and
   over `𝔽_p(E)` reproduces Tate's and Milne's theorem by script (D); it does not cross it.
2. **In the corpus, open and computable:**
   - Darmon's 1992 prediction compared with `κ₅ ≡ ±δ(1, 0)` (read the paper first);
   - `Ш(389a1)[3] = 0` (12(E) ledger);
   - Darmon's points at 389 (`389`-adic integration, Darmon–Pollack's overconvergent symbols);
   - generalised Kato classes (weight-1 theta series, Lauder's algorithm).
3. **In Lean:** Gross–Zagier, Euler systems (Kolyvagin, Kato), the modular parametrisation as a map; none in
   Mathlib or TauCeti (scan of stage 0(a)).

*The Euler-system reading* (27 Nov 2026, Leads). Targets (B), (E) and (F) are three faces of Euler systems:
Mazur–Tate elements in `I^r`, Kolyvagin's derived classes, and generalised Kato classes from diagonal cycles. S48
8(b)'s weight-3/2 relation is the first norm relation of the Heegner Euler system. The Lean-reachable pieces (the
cyclotomic norm relation, the derivative identity in `ℤ[C_m]`, the distribution relation of Siegel functions) are
step 7 of the proposed staging.

*What to read.*
- Darmon, Invent. Math. 110 (1992) and *Rational points on modular elliptic curves* (CBMS 101, 2004);
- Bertolini–Darmon, Duke 76 (1994), derived heights;
- Jetchev–Lauter–Stein (2009);
- Darmon–Rotger, diagonal cycles I and II, and "Elliptic curves of rank two and generalised Kato classes";
- Darmon–Lauder–Rotger, "Stark points and `p`-adic iterated integrals attached to modular forms of weight one";
- Castella–Hsieh, arXiv:1809.09066;
- Yun–Zhang (2017).

All are graded in `S51-sources.md` §§4, 10.

The grading rules are unchanged.

Carried from S48 (text in `docs/batches/S48-progress.md` and `docs/batches/S48-package.md` §8): CS1 (Schoen), CS2 (the sixfold),
CS3 (rank two, now CS-R2), CS4 (weight 3/2), CS5 (exterior powers of Hodge structures; stage 0(a) confirms that
TauCeti's `Geometry/Hodge/` has duals, products and internal Hom, but no exterior or tensor powers).

### CS1, CS2, CS5 after stage 13

**What stage 13 changed.** The seed is placed: `X × X̂` is S47's member `seedP Z` (`seed_member`), and its Weil classes are Lefschetz classes for every `Z` (`lefAct_kLinear_det_one`, `[Lean]`; the invariance and the containment `[hand]`, Milne `[memory]`). So in the chain *seed algebraic → transport → every member*, only the transport is an input. CS1 and CS2 ask for cycles where the transport is not available, and CS5 for the setting in which all of this is one statement.

- **CS1 (Schoen).**
  - *Objects.* A triple cover `C₇ → C₃` (genus 7 over genus 3); its Prym `P`, a fourfold of Weil type for `ℚ(√−3)`; the three lifts of the canonical `ℙ²`, surfaces in `P`.
  - *Interactions.* Their classes in `Λ⁴H₁(P)` span the Weil plane (Schoen, `[source]` through S48).
  - *Missing.* `H₁(P)` with its `ℤ[ζ₃]`-action in coordinates. That needs a period matrix of `C₇` with the `ℤ/3` action, then the classes of the three surfaces as vectors.
  - *What stage 13 adds.* A target: in `K`-coordinates `P` must be `Jfam 2 2 Q` for some `Q`. Compare `Q` with `seedP Z`, as S48 6(c) compared Markman's swap on `E_i⁴`.
  - *To read.* Schoen 1998 (`[source]`, S48 sources); van Geemen's survey, §§5–6 (`[memory]`).
- **CS2 (the sixfold).**
  - *Objects.* The non-split Weil sixfold (`det = −3`); a quaternionic surface `B` on the Shimura curve of discriminant 6; the split eightfold `A × B`.
  - *Missing.* Semiregularity of a secant sheaf on a fourfold (Markman at `n = 4`). Stage 13's seed argument works in every dimension: `X × X̂` is the member `seedP Z` and its classes are Lefschetz classes for every `k`. So the gap is the transport alone, as in S48.
  - *To read.* Markman's paper, the semiregularity step (S48 sources); S48-PACKAGE §8.
- **CS5 (exterior powers of Hodge structures).**
  - *Objects.* A TauCeti `HodgeStructure` `H` of weight 1; `⋀[ℚ]^k H_ℚ`, with Hodge pieces `⊕_{p+q=k} ⋀^pH^{1,0} ⊗ ⋀^qH^{0,1}`.
  - *Interactions.* With it, S47's `hodgeSubalgebra` (circle-fixed, over `ℝ`), S48 13(b) ("fixed by the circle = type `(k, k)`") and stage 10(b)'s coordinate model `HodgeOnPowers/CodimTwo.lean` all become statements about one TauCeti object. A Hodge class is then a `Hom` from `ℚ(−k)`.
  - *What exists.* TauCeti (pin `522d48f`): `Tate/TensorProduct.lean` (tensor with a Tate structure only), `Dual`, `Prod`, `InternalHom`, `MumfordTate`. Mathlib: `⋀[R]^n M` (`ExteriorPower/Basic.lean`), its basis (`ExteriorPower/Basis.lean`), the pairing and a Hodge star (`ExteriorPower/HodgeStar.lean`); `ExteriorAlgebra.gradedAlgebra`.
  - *Correction, 27 Nov 2026 (S52 queue row 8(a)).* Item (1) below exists in TauCeti in another form: `exteriorPower.typeSubmodule k J p q` (`LinearAlgebra/ExteriorPower/AlmostComplexType.lean`), the classes of type `(p, q)` in `ℂ ⊗ ⋀^k V` for an almost complex structure `J`, with `mem_typeSubmodule` (type `(p, q)` iff the derivation of `J` acts by `(p − q)i`). It is a submodule, not a `HodgeStructureOn`. Item (3) is under way in S52 (`ExteriorBridge/FockDerivation.lean`; sheet CS-Bridge in `docs/batches/S52-progress.md`).
  - *Missing.* (1) the decomposition of `⋀^k(V ⊗ ℂ)` from `V ⊗ ℂ = H^{1,0} ⊕ H^{0,1}`, as a TauCeti Hodge structure; (2) its compatibility with `exteriorPower.map` (morphisms); (3) the bridge from `HodgeOnPowers/CodimTwo.lean`'s bitmask model to `Basis.exteriorPower` (ledger, stage 10(b)); (4) the Lefschetz group and Milne's theorem, which would put `hseed` (stage 13) in Lean.
  - *To read.* Mathlib's `ExteriorPower/Basis.lean` and `HodgeStar.lean`; TauCeti `Tate/TensorProduct.lean`, as the pattern for (1); Milne 1999, "Lefschetz classes on abelian varieties" (`[memory]`).

## Implications ledger

Every result's implications, each with a status: pursued (where), a later stage, a construction sheet, or out of
scope (with the reason). No row stays blank.

| From | Implication | Status | Where |
|---|---|---|---|
| S48 `SemiregularTransport` fix | the seed `P₀ = X × X̂` must be a member of S47's family | pursued, stage 13: `seed_member`, `jfam_seedP`, `weil_algebraic_of_seed` | 13 |
| S48 `BSDInputs11` | rank 0 is provable by descent; `Ш[2]` from the same Selmer group | construction sheet, then stage | CS-R1, 4 |
| S48 Eisenstein congruence mod 5 | the eta quotient's log-derivative is the Eisenstein series | pursued (`eta_arrow_eleven`) | stage 1 |
| S48 cusp class of order 11 at 23 | the root `(η(z)/η(pz))^{r_p}` at every prime, divisor `cuspidalIndex p` | pursued (`etaRoot_smul`, `orderAtInfty_etaRoot`, `natCast_mul_etaQuotientOrder_etaRoot_one`) | stage 6 |
| Probe: index 2 at 5077a1 | saturation must be checked at every rung | pursued (each basis saturated, `[script]`) | stage 2 |
| Probe: genuine zeros at 389, 5077 | exact vanishing by modular symbols at 389 | pursued: the eigenvector of 389a1 vanishes on the path from 0 to `i∞`, so `L(E, 1)/Ω = 0` as a rational number, with sign `+1` (`eisenstein_split.py`, E). At 5077 the zero of `L` is forced by the sign; the zero of `L′` is a statement about a Heegner point (Gross–Zagier), not about this path | stage 7; 12 |
| `τ ≡ a_n (mod 11)` (M₂₄ twining) | eta products of cycle shapes at other levels | pursued, stage 14 (E, F: all 21 shapes; the congruences `Δ ≡ η(z)^aη(pz)^a (mod p)` for `p + 1 ∣ 24` are S47 stage 1's); the moonshine side is S50's | 14, S50 |
| S41, S48 stage 10 | poles count cycles at every rung of T | pursued (`ρ = 2, 3, 4` against the means `0, 1, 2`, `[script]`) | stage 3 |
| June scan (26 Nov 2026) | June carried only `L`-values from point counts and `η(z)²η(11z)²`; S48's machinery is not from June | pursued in the package: provenance (June's analytic ranks, the Fugue audit's coefficients, the `Ω·R` side not from June) in `docs/batches/S51-package.md` §1 | 16 |
| S43 `span_fourCurves_eq_hodgeClasses_hodgeI` | the integral statement at every rung of T, not only over `ℚ` | pursued: `integralHodgeConjectureFor_prod`, for every product of two elliptic curves | stage 5(a) |
| Proposal: rank 0 from `L(E, 1) ≠ 0` and Kolyvagin | out of scope: it hides modularity and the Heegner-point inputs behind one citation, for no gain over 2-descent | out of scope (reason given) | — |
| Proposal: prove `η(z)²η(11z)²` is the newform | already done (`LevelEleven.exists_newform`) | done earlier | — |
| Scan: TauCeti's eta-quotient criterion | S48's hand proof of `etaQuot11_smul` is an instance; the invariance at every prime level is a corollary | pursued (`etaQuot11_smul_of_criterion`, `etaRoot_smul`) | stage 6 |
| Scan: TauCeti's Fricke functional equation at level `N` | `w = −1 ⇒ L(f, 1) = 0` is a corollary at every level; S36's `ElevenFunctionalEquation` is an instance | pursued: `BirchSwinnertonDyer/AnalyticRank37.lean` uses TauCeti's Fricke sign and parity theorems | 11 |
| Scan: the descent bound needs `v(disc f) ≤ 1` | it fails at 11 for 11a1, and at 2 for every curve with good reduction at 2 (all four rungs); local images at bad primes are needed | construction sheet. Corrected in 9(a): at 2 the norm condition does the work of the unramified part for every curve `y² + y = …` (the cubic is Eisenstein at 2), so only the final cut needs a local image, and at 37a1 the real place makes it | CS-R1, 4, 9 |
| Scan: no Néron–Severi group or Picard number in any library | T0–T2 rest on our own classes (S43, S47 `endoGraph`, S48 stage 10) | pursued in our coordinates: `hodgeClasses` of `E × E′` is the Néron–Severi lattice, `ρ` its rank (stages 3, 5) | 3, 5 |
| 0(c) F2: `maninConstant` is the leading half of the conclusion | restate as Manin's statement on `Λ_f`; prove `Ω = 5·L(f, 1)` from S36; the S48 account of "four inputs" is corrected | pursued: fixed (`BirchSwinnertonDyer/ManinLattice11.lean`; `docs/batches/S48-package.md` §10) | stage 4(b) |
| 0(c) F3: `rank` is the order half | acceptable for an input about `E(ℚ)`; removed if the descent goes through | pursued: stays an input, said in every summary; the Lean descent is construction sheet CS-R1 | 4; CS-R1 |
| 0(c) F1: `PoincareFormula` not tied to `Z` | tie to the Jacobian locus or restate; the integral minimal class off that locus is claimed non-algebraic (Engel–de Gaay Fortman–Schreieder, claimed) | pursued: fixed in 15(a) (`PoincareFormula g Jac Alg`) | 15(a) |
| 0(c) F4: S43's `Alg` is abstract | wording in every summary: the cycle side is a script fact | pursued: wording in `docs/batches/S51-package.md` §5 (`Alg` is a parameter) | 16 |
| 0(c): missing witnesses (Künneth model, `NoCuspForms` in degree 1, `PoincareFormula g ⊥` false) | add the lemmas | pursued in 15(a): witnesses for items 1 and 5; item 4's degree-1 witness waits on a bridge from `SiegelModularForm (Fin 1)` to Mathlib's `CuspForm` (recorded in `docs/batches/S51-inputs.md`) | 15(a) |
| 0(c): TauCeti's `sha` must be the classical group | read its definition before using the `sha` input again | pursued: it is (stage 4(c)) | stage 4(c) |
| Stage 6: `u_p` is a function on `X₀(p)` with divisor `n_p((0) − (∞))` | the class of `(0) − (∞)` in the Jacobian is killed by `n_p` at every prime. That its order is exactly `n_p` (Ogg) needs that no smaller power of `η(τ)/η(pτ)` is a function with trivial character; S48 has "exactly 5" at 11 through periods | pursued: the Eisenstein vector of the modular symbols has denominator exactly `n_p` at 11, 23, 37, 389 (`eisenstein_split.py`, C); that this denominator is the order of the class is the reading through Abel–Jacobi and Manin–Drinfeld (`[hand]`), and it agrees with Ogg | stage 7 |
| Stage 6 with stage 1: `u_N` is invariant and `dlog u_N = 2πi·(r_N/24)·Ẽ_N dτ` | the integral of `(r_N/24)·Ẽ_N` from `τ` to `γτ` is an integer for `γ ∈ Γ₀(N)`: the homomorphism of the stage 1 row now has its hypothesis in Lean | pursued: `Φ_N` by Dedekind's formula is an integer on 60 elements of `Γ₀(N)` at each of the four levels, additive, `−n_N` on `T` and `+n_N` round the cusp 0, onto `ℤ`, and equal to `r_N(log η(τ) − log η(Nτ))` along three elements at each level (`eisenstein_split.py`, G) | stage 7 |
| Stage 6: the invariance needs `r` even | for odd `r` with `24 ∣ r(N − 1)` the quotient transforms by the quadratic character `(N/d)`: at `N ≡ 1 (mod 24)` the function `η(τ)/η(Nτ)` lives on a double cover of `X₀(N)` | out of scope: no curve of the ladder has `N ≡ 1 (mod 24)` (11, 37, 389, 5077 are `11, 13, 5, 13 mod 24`); recorded | — |
| Stage 6: the statement holds at every `N > 1` | at composite `N` there are more cusps, with orders from TauCeti's `etaQuotientOrder` at each divisor of `N` | out of scope: the ladder has prime conductors | — |
| Stage 6: `Δ(τ)/Δ(Nτ) = u_N^{gcd(N − 1, 12)}` | the root is extracted exactly as far as the cuspidal index allows: `gcd(N − 1, 12)` is the denominator of `(N − 1)/12`'s complement, the same arithmetic as stage 1 | pursued (both functions are in the file; `etaRootExponent_eq_two_mul_den`) | stage 6 |
| Stage 5(d): `E` over `K = 𝔽_p(E)` has rank 2, with the points `1` and `(π − m)/n` | over a function field the rank-2 rung of the point ladder is a theorem with explicit independent points, and they are cycles (graphs) on `E × E`: the two ladders are one ladder there. Yun–Zhang's higher derivatives live in the same world | pursued in 12(D): BSD at ranks 0, 2, 4 over `𝔽_q(E)` from the Euler product (Tate and Milne's theorem, reproduced) | 12(D) |
| Stage 5(d): `#Br = [End : ℤ[π]]²` | the twin of `Ш` is computable here and is a square for a visible reason; over `ℚ` no such description of `Ш` exists. At 11a1 the index is 1 at the seven primes tried: the reduction has the smallest endomorphism ring | out of scope: a statement about reductions of 11a1, not about the ladder; recorded | — |
| Stage 5(d): the leading coefficient is `(4p − a²)/p = #Br·|disc NS|/p` | the regulator of the constant curve over `𝔽_p(E)` is `|disc End|` up to powers of `log p`: on this rung the regulator of points is the discriminant of cycles, literally | pursued (stated in the entry); the source's exact normalisation when the reader reports | stage 5(d) |
| Stage 5(c): `ρ(E × E) = 4` iff `τ` is quadratic | the top rung is a countable set of points of the upper half-plane (the CM points); the generic point has `ρ = 3`. On the point ladder nothing like it is known: no description of where the rank jumps | pursued (recorded; a contrast for the package) | stage 5(c); 16 |
| Stage 5(c): the discriminant at `ρ = 4` is `B² − 4AC` | the cycle ladder's top "volume" is the discriminant of the CM order; class numbers of imaginary quadratic fields count the curves with a given lattice (S48's Heegner points are those curves' images) | out of scope: the Heegner side is S48's; nothing new here | — |
| Stage 5(c): conjugation is `Γ_α ↦ Γ_ᾱ` | the classes fixed by conjugation are the fibres and `D_α` with `α` real (`b = 0`): on `E_i × E_i`, rank 3. The Lean statement is about the real structure; that the action of `Gal(ℚ(i)/ℚ)` on divisor classes is this involution is the classical fact (`[hand]`) | pursued (stated in the entry) | stage 5(c) |
| Stage 5(c): the sign on `e₁₂, e₃₄` is minus the push-forward | conjugation reverses the orientation of complex curves, and the Tate twist restores it: the first place in S51 where the twist `ℤ(1)` is visible in coordinates | pursued (explained in the entry; `docs/DICTIONARY.md` §12 in stage 16) | stage 5(c); 16 |
| Stage 5(b): `deg α·Im τ′ = |α|²·Im τ` | `(Hom(E, E′), deg)` is a positive definite lattice of rank `≤ 2` in `ℂ`; its theta series `Σ q^{deg α}` is the generating series of the graph classes (S48 stage 4 at `E_i`: `θ·[E × 0] + θ′·[0 × E]`) | out of scope: S48 has the series at `E_i`; the general statement adds nothing on the ladder | — |
| Stage 5(b): signature `(1, ρ − 1)` | on the point side the height pairing is positive definite, so the regulator is positive; here the determinant has sign `(−1)^{ρ−1}`. The two "volumes" of the ladders have fixed signs for the same reason, positivity of a degree | pursued (stated in the entry and the ladder line) | stage 5(b) |
| Stage 5(b): the determinant at `ρ = 3` is `2·deg α₀` | at `ρ = 4` it is minus the discriminant of the order `End`, `−4` for `ℤ[i]`; for a general pair with complex multiplication it is the discriminant of the norm form on `Hom` | pursued for `E × E` (`det_gram_quadratic`: `B² − 4AC` on `ℤ·1 ⊕ ℤ·Aτ`, which is all of `End` when `gcd(A, B, C) = 1`, not proved) | stage 5(c) |
| Stage 5(a): the Hodge classes are `ℤ² ⊕ Hom(E, E′)` over `ℤ`, by `α ↦ D_α` | the intersection form is `U ⊕ (Hom, −2·deg)`; the Gram determinants of the ladder | pursued (`inter_decomp`, `det_gram_fibres`, `det_gram_graph`, `det_gram_fourCurves`) | stage 5(b) |
| Stage 5(a): `rank Hom ≤ 2` by `α ↦ (a, b)` | `Hom(E, E′)` is a lattice in `ℂ` (the numbers `α = a + bτ′`): `ρ = 4` iff the two curves are isogenous with complex multiplication. For `E = E′`, TauCeti's `ellipticHodgeEndomorphisms` says `End ⊗ ℚ` is `ℚ` unless `τ` is quadratic: so `ρ(E × E) = 4` iff `τ` is imaginary quadratic, for every `τ` | pursued (`finrank_hodgeClasses_self_eq_four_iff`; the bridge `mem_ellipticHodgeEndomorphisms_of_mem_homLattice`) | stage 5(c) |
| Stage 5(a): the model is `Λ²ℤ⁴` with one `(2,0)`-line | the same structure for any abelian surface (S42's `k3HodgeStructure`), so `ρ ≤ 4` and the Hodge classes are `Ω^⊥ ∩ Λ²ℤ⁴`: for a simple abelian surface the count is by the endomorphism algebra, not by `Hom` of factors | out of scope: the ladder is products of elliptic curves; S48 stage 10 has `J₀(23)` (`ρ = 2`) by script | — |
| Stage 5(a): `D_α` is linear in `α` and `Γ_α = [E × 0] + deg α·[0 × E′] + D_α` | the Hecke cycles `T_n = Σ_{deg α = n} Γ_α` of S48 stage 4 make sense on any `E × E′`; their classes are `r(n)·([E × 0] + n·[0 × E′])` whenever `α ↦ −α` preserves the set | out of scope: S48 has it at `E_i`; nothing on the ladder needs it | — |
| Stage 5(a): the lattices are `ℤ + τℤ`, with `τ` explicit | the curves of the point ladder (11a1, 37a1) have no closed-form `τ`; the Lean ladder is on pairs with the same `Hom` ranks (`E_i`, `E_{√2 i}`, `t² = √2`), and stage 3's script has the ranks for the curves themselves | pursued (stated in the entry); the package says which pairs are which | stage 5(a); 16 |
| Stage 4(c): TauCeti has `0 → E/2 → Sel₂ → Ш[2] → 0` and the comparison with the explicit `Sel₂` | a Lean theorem "explicit `Sel₂` trivial ⇒ rank 0 and `Ш[2] = 0`" is a composition of TauCeti's results; the script's `Sel₂ = 1` would then become Lean given the one local statement at 2 | pursued: the composition is in Lean as `ShaTwo.sha_torsionBy_two_eq_bot`, with the identity `card_selmerGroup₂_eq` (9(e)(i)); done at 389a1 and 5077a1. Done at 37a1 too, through the tower `ℚ → ℚ_∞ → ℝ` (9(e)(ii)). At 11a1 it is the last mile of CS-R1, whose open piece is the explicit bound | CS-R1, 9(c), 9(e)(i), 9(e)(ii) |
| Stage 4(c): TauCeti has Vélu's quotient and rank invariance along a map | `rank 11a1 = rank 11a3` in Lean needs only the instance "the quotient of 11a3 by `⟨(0, 0)⟩` is 11a1" (`eq_veluCurve_of_equation`) | construction sheet CS-R1: for 11a1 an isogeny would only move the same missing local image at 2; the ranks at 37, 389, 5077 were proved directly | CS-R1 |
| Stage 4(c): TauCeti states the quotient `Ω·R·#Ш·∏c_p/#T²` along an isogeny | at level 11 the three curves 11a1, 11a2, 11a3 have different `Ω`, `c₁₁`, `#T` and the same quotient: the point-side twin of stage 3's "same `L`-function, different lattice" | pursued: `Ω(11a3) = 5·Ω(11a1) = 25·Ω(11a2)` to `10⁻²⁵`; `Δ = −11⁵, −11, −11` with split reduction, so `c₁₁ = 5, 1, 1`; points of order 5 on 11a1 and 11a3. `Ω·c₁₁/#T² = 0.25384…` three times, equal to `L(E, 1)` (`eisenstein_split.py`, F). That 11a2 has no point of order 5 is LMFDB's value (`[memory]`) | stage 7 |
| Stage 4(c): Miller's theorem covers 37a1 and stops at rank 1 | at rung 1 the formula is a theorem of the literature; at rungs 2 and 3 not even the rationality of the analytic `Ш` is known. The package says so, and a `sha` input for 37a1 can cite Miller | pursued: stage 11 gives the analytic half for 37a1 under modularity; beyond rank 1 Miller's method does not apply (package §3) | 11, 16 |
| Stage 4(c): Miller treats 11a at `p = 5` through Mazur's Eisenstein ideal | 5 is the prime where `E[p]` is reducible: the prime of the eta quotient is the one the general method cannot reach | pursued: modulo 5 the eigenvectors of 11a1 are the boundary and the two Eisenstein classes (`φ⁺ ≡ 2δ`, `(φ⁺ − 2δ)/5 ≡ 3·log`, `φ⁻ ≡ Φ₁₁`; `eisenstein_split.py`, I). `H¹(X₀(11), ℤ/5)`, which is `E[5]` up to duality (`[hand]`), is spanned by the cuspidal and the Shimura class: reducible, with both pieces explicit | stage 7 |
| Stage 4(c): the scan of 0(a) missed a whole directory | searching by name is not a scan; later stages list the directories of `EllipticCurve/`, `ModularForms/`, `Geometry/Hodge/` before any Lean | pursued (done here for `EllipticCurve/`); the others at stages 5 and 6 | stage 4(c); 5, 6 |
| Stage 4(b): the 5 in `Ω = 5·L(f, 1)` is the index of the path `0 → i∞` among closed paths | at a prime level `p` and rank 0, `L(E, 1)/Ω` has denominator dividing `n_p` for the same reason (Manin–Drinfeld); the exact values by modular symbols | pursued: `L(E, 1)/Ω = 1/5` at 11a1 and `1/3` at 37b1, denominators `n_p`; 0 at 37a1 and 389a1 (`eisenstein_split.py`, E, with the numerical check F). The mechanism: on the Eisenstein curve `φ⁺ ≡ φ⁺(∞)·δ (mod n_p)`, so `n_p` divides every closed real period and not the path from 0 to `i∞` (I) | stage 7 |
| Stage 4(b): the input compares one real number with a lattice | the full statement is an equality of lattices; it needs the period lattice of a Weierstrass curve | out of scope: TauCeti has `realPeriod`, and at 11a1, with one real component, the real period is all the formula uses | — |
| Stage 4(b): with two real components `Ω` is twice the least positive real period | the lattice form of the Manin input at 37a1, 389a1, 5077a1 (`Δ > 0`) needs the factor 2 (stage 2: `Ω = 2π/AGM` over both components) | out of scope for S51: no Manin input was stated at 37 (stage 11 uses modularity only); the `Δ < 0` restriction is now in `BirchSwinnertonDyer/ManinLattice11.lean`'s header (15(b)) | 15(b) |
| Stage 4(b): the new input is equivalent, given the proved lemmas, to the old equation | any true sufficient input about one real number is; the independent review should judge whether the statement is now Manin's | pursued in 15(b): rechecked and recorded (`BirchSwinnertonDyer/ManinLattice11.lean` header; `docs/batches/S51-inputs.md` row 7′) | 15(b) |
| Stage 4(a): `Sel₂ = 1` for 11a3 | `Ш[2] = 0` for 11a3 and, the isogeny having odd degree, for 11a1: the 2-part of the `sha` input of S48 is checked by an exact script | pursued (recorded in `docs/batches/S51-inputs.md`, input 9) | stage 4(a); 4(c) |
| Stage 4(a): the three levels 8, 2, 1 | TauCeti's bound uses the first level only; the norm condition is in its definition of `Sel₂` but not in its count. A count of the norm kernel of `A(S, 2)` would give rank `≤ 1` in Lean for 11a3 with no local analysis | out of scope: rank `≤ 1` does not remove the `rank` input, and it needs the `S ≠ ∅` count and the field of discriminant `−44` for no gain here; recorded in CS-R1 as the first half of the Lean route | CS-R1 |
| Stage 4(a): the local statement at 2 is the one missing piece | the same for 37a1, 389a1, 5077a1 (all have good reduction at 2, so `2 ∈ S`); for the totally real cubic fields (37a1: discriminant 148) the real places help as well | pursued: at 37a1 no local statement at 2 is needed (9(a)). The norm removes 2 from `S`, and the real place makes the last cut. For 389a1 and 5077a1 the same question is 9(d) | 9(a); 9(d) |
| Stage 4(a): the image of `E(ℚ₂)` is `{1, [5 − θ]}`, generated by a point of the kernel of reduction | the local image at a good prime above 2 comes from the formal group: `E₁(ℚ₂)/2E₁(ℚ₂)` has order 2; a proof for every curve with good reduction at 2 would settle the local statement once | construction sheet CS-R1 ("what to read": Schaefer–Stoll §5; Silverman IV, VII) | CS-R1 |
| Stage 3: `det Gram(h, v, Γ_f) = 2·deg f` | isogenous curves have the same `L`-function and different lattices (2 for 11a1 × 11a1, 10 for 11a3 × 11a1). The pole sees the rank; the lattice sees the degree. On the point side the same happens: `Ω`, `c_p`, `#T` change under isogeny and `L(E, 1)` does not | pursued (`det_gram_graph`: `2·deg α` for every graph; `det_gram_five = 10`) | stage 5(b) |
| Stage 3: a leading coefficient at the pole | the twin of the Birch–Swinnerton-Dyer formula on the cycle side is the Artin–Tate formula: over `𝔽_p`, the leading coefficient of the zeta function of `E × E` at the pole is `#Br·|disc NS|/p`, and here `(4p − a_p²) = #Br·|disc End|`, so `#Br = [End : ℤ[π]]²` (`[hand]`; the formula's statement is `[memory]`). `Br` is the twin of `Ш`. Over `ℚ` the residue is a Petersson norm (S48 8(a)) | pursued over `𝔽_p` (`artin_tate_products.py`, stage 5(d)); over `ℚ` the residue as a Petersson norm is not pursued (out of scope: S48 8(a) has `(f, f)` to 25 digits, and no leading-coefficient formula at the pole over `ℚ` is on the ladder) | stage 5(d) |
| Stage 3: conjugation acts on the four curves by `Γ_i ↦ 2h + 2v − Γ_i` | `NS(E_i × E_i) = 1³ ⊕ χ_{−4}` as a Galois module, so `L(NS, s) = ζ(s)³·L(χ_{−4}, s)`: an Artin `L`-function of S42's kind counts the cycles field by field | pursued: `[script]` in stage 3, `[Lean]` in 5(c) (`conjClass_classGraphI`, `finrank_fixedHodge`, `fixedHodge_eq_span`) | stage 3; 5(c) |
| Stage 3: the means converge like `1/√π(X)` | they are statistical shadows of the pole. An exact statement needs the `L`-function itself (S41's pole counts), not a mean | out of scope: S41 has the pole orders in Lean for `ζ` and Dirichlet factors; `L(E ⊗ E′, s)` for two modular curves is not in any library (scan 0(a)) | — |
| Stage 3: the kernel of 11a3 → 11a1 is the rational 5-torsion `⟨(0, 0)⟩` | the fives of level 11 again (S48: three fives); on `X₁(11) → X₀(11)` the kernel should be cuspidal (`[memory]`) | pursued on `X₀(11)`: the class of `(0) − (∞)` has order exactly 5 (`eisenstein_split.py`, C) and `#E(ℚ)_tors = 5` (S48, `[Lean]`), so the rational torsion of 11a1 is the cuspidal group. On `X₁(11)` = 11a3, that `⟨(0, 0)⟩` is the group of rational cusps stays `[memory]`; `(0, 0)` has order 5 (F) | stage 7 |
| Stage 2: each basis is saturated | with `rank E(ℚ) = r` it is a basis of `E(ℚ)`; the rank is the missing half (lower bound by independence, upper bound by descent) | lower bound: pursued for 389a1 (`linearIndependent_points389`, `[Lean]`, stage 8(a)), 37a1 is TauCeti's, 5077a1 in 8(b) (`linearIndependent_points5077`, for LMFDB's generators `(−2, 3), (−1, 3), (0, 2)`; stage 2's saturated basis is `(−3, 0), (−1, 3), (0, 2)`, and `(−2, 3) = (−3, 0) − 2(−1, 3) − 2(0, 2)`, so the two triples generate the same group, `[script]`). The basis of stage 2 for 389a1 was `(−1, 1), (0, 0)`: the same two points. Upper bound: stage 9 | stage 8(a), 8(b); 9 |
| Stage 2: for `|Δ| = N` prime the height is `h` plus a real series | explicit bounds `m/3 ≤ ĥ − h ≤ M/3` on each curve: a point with `h > −m/3` is not torsion. Compare with TauCeti's proof that `(0, 0)` on 37a1 has infinite order | compared, and not pursued in Lean: TauCeti's proof and ours use reduction at two primes, with no heights (`torsion_curve37a1_eq_bot`, `torsion_curve389a1_eq_bot`, `torsion_curve5077a1_eq_bot`: every non-zero point has infinite order). The height bounds stay `[script]` (stage 2); in Lean they would need TauCeti's `CanonicalHeight/` at these curves, and nothing in S51 needs them | stage 8(b) |
| Stage 2: the least height of a non-zero point is `0.0511`, `0.3270`, `0.6682` | "no points of small height" is the ingredient that, with Gross–Zagier, forces `L′(E, 1) = 0` at 5077 (Buhler–Gross–Zagier); it is certified here, the Gross–Zagier half is a named input if used | pursued: recorded in stage 2's entry and the package's rung table | 2, 16 |
| Stage 2: the two sides agree to `10⁻³⁷` | the analytic order of `Ш` is 1 to that precision at every rung; at rank `≥ 2` this is consistency only (plan §5), and no theorem here takes `R` as an input | pursued (recorded); the package says so | stage 2, 16 |
| Stage 2: `w = a_N` at prime level | the sign statement of CS-R2 (Gross–Kudla for three equal forms) rests on it; now `[script]` | construction sheet | CS-R2, 12 |
| Stage 2: at 11a1 the height has a term at 11 (`Δ = −11⁵`, `c₁₁ = 5`) | the series of stage 2 does not apply; the term at 11 is the Tate-parameter height of S48 stage 9 | out of scope: rank 0, no height enters the formula at 11a1; the twists of S48 8(a) used Gross–Zagier's own heights | — |
| Stage 2: `Ω = 2π/AGM(√(e₁ − e₃), √(e₁ − e₂))` when `Δ > 0` | the real period is a theta constant (Gauss); a bridge to the theta side of the corpus | out of scope for S51: no curve with `Δ > 0` needed a period in Lean; recorded under Leads | Leads |
| 0(b): Tate's conjecture counts classes over the base field | every rung of T names its field: `E_i × E_i` has `ρ = 3` and a simple pole over `ℚ`, `ρ = 4` and a double pole over `ℚ(i)` | pursued in stage 3 (`[script]`: 3 over `ℚ`, 4 over `ℚ(i)`, with the Galois action on the four curves); Lean in stage 5 | stage 3; 5 |
| 0(b): Rouse–Webb: no prime level has `M₂` spanned by eta quotients | E5 is answered by the source: only `S₂(Γ₀(11))` on the ladder; at 37, 389, 5077 no weight-2 eta quotient exists. The rank-`≥ 1` newforms are not eta quotients, which is why CS-L37 needs theta series or modular symbols | pursued, stage 14 (`eta_span.py` B, D: asserted by enumeration) | 14; CS-L37, 11 |
| 0(b): the Gross–Kudla sign for `f = g = h` at prime level is the root number | the cycle case is the odd rungs (37, 5077) and its conjectured height is 0; the diagonal cycle with three equal forms does not see rank 2 | construction sheet | CS-R2, 12 |
| 0(b): Cremona's series for `L^{(r)}(1)` assumes order `≥ r` | the series proves nothing about the lower derivatives: exact vanishing at 389 by modular symbols; at 5077, `L′(1) = 0` is Gross–Zagier with a torsion trace, a named input if used | pursued: exact `L(E, 1)/Ω` by modular symbols (7), odd order at 37 under modularity (11) | 7, 11 |
| 0(b): local images have sizes `#E(ℚ_ℓ)[2]`, `2·#E(ℚ₂)[2]`, `#E(ℝ)[2]/2` | the script of stage 4 can check its computed images against these sizes at 2, 11 and `∞` | pursued in 4(a): the image of `E(ℚ₂)` for 11a3 computed by script; its Lean form is CS-R1 | 4(a); CS-R1 |
| 0(b): rank = analytic rank and `Ш` finite at rank `≤ 1` needs three theorems | the `sha` input of S48 names one fact about one curve; its source for the exact order is still `[memory]` | pursued: `[source, P]`, Miller Thm 1.2 (stage 4(c)) | stage 4(c) |
| 0(b): "exactly 3" at 5077a1 is numerical | the package says so wherever the analytic rank of 5077a1 is quoted | pursued: the algebraic rank is exactly 3 in Lean (9(d)(iii)); the analytic order 3 stays numerical (`rank_ladder_heights.py`) | 9(d)(iii) |
| 0(b): the CM count `C(n, k)²` and the value 2 of the mean over `ℚ(i)` are `[hand]` | assert both by script | the mean: pursued (2.001 over the split primes below `10⁵`, `[script]`); the count: pursued in 10(a) (`C(n, k)²` for `E_i`, `n ≤ 12`, `codim2_powers.py`, `[script]`) | stage 3; 10(a) |
| Stage 1: the constant term of `θ log u_N` is `−n_N` at every `N` | it is the order of `u_p` at `∞` once `u_p` is a function on `X₀(p)`; the Fricke involution moves it to the cusp 0; the divisor is `n_p((0) − (∞))` | pursued: the order at `∞` is `−n_N` by the criterion too (`orderAtInfty_etaRoot`), and `n_N` at the cusp 0 | stage 6 |
| Stage 1: `dlog u_N` has integer residues | its periods over `Γ₀(N)` lie in `2πi·ℤ`: `γ ↦ (r_N/24)·∫_z^{γz} Ẽ_N dz` is a homomorphism `Γ₀(N) → ℤ` (Dedekind–Rademacher, `[memory]`); modulo `n_p` it is the Eisenstein class | pursued: the homomorphism (G); modulo `n_p`, on the closed Manin symbols, it satisfies the Manin relations, is odd, and `T_q = q + 1` for `q = 2, 3, 5, 7` at 11, 23, 37, 389 (`eisenstein_split.py`, H). It is one of two Eisenstein classes; the other is the discrete logarithm | stage 7 |
| Stage 1: the coefficients of `θ log u_p` are `−r_p·σ*_p(n)` | the Eisenstein congruence at every rung: a newform of level `p` congruent to `σ*_p` modulo a prime over `n_p` (Mazur, `[memory]`); S35 proved it at 11, where `dim S₂ = 1` | pursued: `det(3 − T₂)` on `S₂(Γ₀(p))` is 5, 11, 15, 1135540588000 at 11, 23, 37, 389, each divisible by `n_p` (`eisenstein_split.py`, D). The congruent form is 11a1 at 11; a form over `ℚ(√5)` at 23; 37b1 at 37 (`a₂ = 0 ≡ 3`); at 389 a form off the curve (`3 − a₂(389a1) = 5`, and 97 divides the cofactor) | stage 7 |
| Stage 1 with TauCeti's `isCompl_span_correctedE2_cuspFormSubmodule` | at every prime level, `M₂(Γ₀(p)) = ℂ·dlog u_p ⊕ S₂(Γ₀(p))`: the one form that is not a cusp form is the `dlog` of the eta quotient | pursued (stated in the stage 1 entry; both halves `[Lean]`) | stage 1 |
| Stage 1 holds at every `N`, not only primes | composite levels have more cusps and more units; the orders are TauCeti's `etaQuotientOrder` | out of scope: every curve on the ladder has prime conductor | — |
| Stage 1: `r_N` is twice the denominator of `(N − 1)/12`, `n_N` its numerator | as 691 is the numerator of `B₁₂/24`, `n_N` is the numerator of the constant term of the Eisenstein series normalised to integer higher coefficients: the modulus of the congruence is read off the constant term | pursued at 11 (`eta_arrow_eleven`, with S35); at the other rungs it is the congruence row above | stage 1, 7 |
| Stage 7: `T_q v_log = (q + 1)·v_log + (q − 1)·log q·δ (mod n_p)` | on the even symbols modulo `n_p` the Eisenstein eigenvalue has a Jordan block, so an even eigenvector congruent to Eisenstein is congruent to the boundary: the reason for the `n_p` in the denominator of `L(E, 1)/Ω` on the Eisenstein curve. `(q − 1)·log q` is Mazur's invariant of `T_q − q − 1` in the Eisenstein ideal modulo its square, and `q` is a good prime when it is not zero (`[memory]`; `t₇ = 0` at 37) | pursued: asserted at `q = 2, 3, 5, 7` and four levels; the general statement is Mazur's and is not proved here | stage 7 |
| Stage 7: two Eisenstein classes modulo `n_p`, the cuspidal one (odd) and the Shimura one (even) | they pair: the Weil pairing of the cuspidal and the Shimura subgroups of `J₀(p)` (Merel 1996, `[memory]`); on the symbols it is the cup product modulo `n_p` | out of scope for S51: S48's cup product on symbols carries a factor 6, not a unit at `n₃₇ = 3`, and no later stage uses the pairing; recorded | Leads |
| Stage 7: at 37 the Eisenstein curve is 37b1, with `L(E, 1)/Ω = 1/3` | the class of order 3 that stage 6 placed elsewhere in the Jacobian is on 37b1; the rung 37a1 is the factor of `J₀(37)` without the cusp. For 37b1 the formula reads `1/3 = c₃₇·#Ш/#T²` with `#T = c₃₇ = 3` (`[memory]`, LMFDB) | pursued: `[script]` for `L/Ω` and the two congruences (I); the torsion and Tamagawa number of 37b1 are not computed here | stage 7 |
| Stage 7: `L(389a1, 1)/Ω = 0` exactly, with sign `+1` | the order of vanishing is even and at least 2; that it is exactly 2 is numerical (stage 2). At rank 2 the path from 0 to `i∞` pairs to zero with the curve and carries no information about it: CS-R2 asks what replaces it | construction sheet | CS-R2, 12 |
| Stage 7: `Φ_N` modulo `r_N` is the multiplier of `η(τ)/η(Nτ)` on `Γ₀(N)` | TauCeti has the multiplier of `η` by Dedekind sums (`etaMultiplier_of_c_pos`), so `Φ_N` modulo `r_N` is within reach of Lean; the integer itself needs a continuous logarithm of `η` | out of scope for S51: no later stage uses it; recorded | Leads |
| Stage 7: the Eisenstein prime 97 at 389 lies off the curve | which simple factor of `J₀(389)` carries it (dimensions 1, 2, 3, 6, 20, `[memory]`) needs the factorisation of a polynomial of degree 32 | out of scope for S51: the ladder needs only that it is not on 389a1, which is asserted; recorded | Leads |
| Stage 8(a): relations among integral points reduce modulo every good prime (`sum_zsmul_some_zmod_eq_zero`) | the lemma is general (any curve over `ℤ`, any finite family of integral points): it gives 5077a1 with three functionals, and any further rung | pursued (`linearIndependent_points5077`) | stage 8(b) |
| Stage 8(a): the parity functional is the map `E(𝔽_p) → E(𝔽_p)/2E(𝔽_p)` | this is the local condition of the 2-descent at a good odd prime, read from below: stage 8 shows the image of `E(ℚ)/2E(ℚ)` in `∏E(𝔽_p)/2` has dimension at least `r`; the descent bounds the Selmer group from above. The two meet when the Selmer group has dimension `r` (no 2-torsion, `Ш[2] = 0`) | pursued: they meet at 37a1, where `Sel₂` has dimension 1 = `r`: by script in 9(a), in Lean in 9(c) (`card_selmerGroup₂_eq_two`); 389a1 and 5077a1 in 9(d) | 9(a); 9(c); 9(d) |
| Stage 8(a) with stage 7: at 389 both sides of the rank statement are bounded below by 2 | `2 ≤ rank E(ℚ)` is `[Lean]`; `L(E, 1) = 0` exactly with sign `+1`, so order of vanishing `≥ 2`, is `[script]`. Neither equality is proved: rank `≤ 2` needs descent (stage 9), order `≤ 2` needs `L″(E, 1) ≠ 0`, which is numerical (stage 2) | recorded; the two upper bounds are stage 9 and stage 11 | 9, 11 |
| Stage 8(a): `E(ℚ)` torsion-free for 389a1, by counts modulo 2 and 7 | with rank exactly 2 this is `E(ℚ) ≅ ℤ²`; and it is the Lean form of stage 7's statement that the cusp class of order 97 does not land on the curve | pursued in 9(d)(ii): `E(ℚ) ≅ ℤ²` | 9(d)(ii) |
| Stage 8(b): three parity functionals of full rank for `(−2, 3), (−1, 3), (0, 2)`, each the map to `E(𝔽_p)/2` | the three points are independent in `E(ℚ)/2E(ℚ)`, so the group they generate has odd index in `E(ℚ)`: saturation at 2, from below. For the triple of index 2 the functionals span a plane, and `(−3, 0) + (−2, 3) = 2·(1, −1)` | pursued by script (`rank_lower_certificates.py`, E; 20 primes below 200). In Lean only independence over `ℤ` is stated; index 1 (stage 2, by heights) is `[script]` | stage 8(b) |
| Stage 8(b): `#T = 1` at the three rungs of positive rank, in Lean | the torsion factor of the formula at 37a1, 389a1, 5077a1 was a `[script]` value in stage 2 and is now a theorem; with stage 7, the cusp classes of order 3, 97 (and 423 at 5077, not computed) are not on these curves | recorded; for the package | 16 |
| Stage 8(b): 37a1 torsion-free with rank at least 1 | with the upper bound, `E(ℚ) ≅ ℤ`, generated by `(0, 0)` once saturation is known | pursued: `E(ℚ) ≅ ℤ` in Lean (9(c), `nonempty_addEquiv_int_point_curve37a1`). By script `Sel₂ = μ(⟨(0, 0)⟩)` (9(a)); in Lean, `(0, 1/2) ∉ 2E(ℚ)` and `E(ℚ)/2E(ℚ) = {0, [(0, 1/2)]}` on the model (9(e)(ii)), so the index of `⟨(0, 0)⟩` in `E(ℚ) ≅ ℤ` is odd. That `(0, 0)` generates `E(ℚ)`, not only `E(ℚ)/2E(ℚ)`, needs saturation at odd primes, hence heights (stage 2) | 9(a); 9(c); 9(e) |
| Stage 9(a): `v₂(N α) = v_𝔭(α)` when `𝔭` is the only prime above 2 and has degree 1 | a class of square norm is even at `𝔭`, so 2 leaves `S` with no local analysis, for every curve `y² + y = x³ + a₂x² + a₄x + a₆` (the cubic in `θ = 2x` is Eisenstein at 2). In Lean it is one lemma about the ideals of `𝓞_K` | pursued: `padicValRat_norm_eq_neg_toAdd_valuationOfNeZero` and `two_dvd_toAdd_valuationOfNeZero_of_isSquare` (`[Lean]`, any Dedekind domain), with the field of 148 in `Cubic148.two_dvd_toAdd_valuationOfNeZero_of_isSquare` | 9(b) |
| Stage 9(a): the levels 16, 8, 4, 2 at 37a1 | TauCeti's count reaches `2·#Sel₂ ≤ #A(∅, 2) = 8`, rank `≤ 2`. The cut by `θ − 1` (norm 1, negative at the smallest root) halves it again. Only two classes are named, `−1` and `θ − 1`: `#A(∅, 2)` comes from Dirichlet and the class number, with no fundamental units | pursued: exactly this in Lean (9(c), `card_selmerGroup₂_curve37Model_le_two`); the units `θ − 1` and its inverse `θ² + θ − 3` are the only explicit elements | 9(c) |
| Stage 9(a): the real place cuts at 37a1 and not at 11a3 | with three real roots `E(ℝ)` has two components, and the sign at the smallest root is a condition beyond the norm. With one real root the norm implies it, so at rank 0 with `Δ < 0` the last cut must come from a finite place | pursued (CS-R1 updated) | CS-R1 |
| Stage 9(a): the signs of `−1`, `θ − 1`, `θ² − 3` are independent over `𝔽₂` | `U/U² → {±1}³` is an isomorphism: `K` has units of every signature, so its narrow class number is 1 (`[hand]`). The three real conditions of the descent see the whole unit group | pursued (asserted, E); the Lean route of 9(c) needs only the sign of `θ − 1` | 9(a) |
| Stage 9(a): `Sel₂(37a1) = μ(⟨(0, 0)⟩)` | `Ш(37a1)[2] = 0`. With Miller's theorem (`[source, P]`, stage 4(c)) all of `Ш` is trivial. In Lean, `Ш[2] = 0` follows from TauCeti's exact sequence once `#Sel₂ ≤ 2` | `#Sel₂ = 2` is in Lean (9(c)); the sequence is assembled in Lean (9(e)(i)); `Ш(37a1)[2] = 0` in Lean (9(e)(ii)). The rest of `Ш(37a1)` is the Gross–Zagier–Kolyvagin bound (`[source, P]`), out of Lean's reach in S51 (CS-L37 records the analytic side) | 9(c); 9(e)(i); 9(e)(ii); CS-L37 |
| Stage 9(a): the image of `E(ℚ₂)` is `{1, [θ² − 3]}` | consistency only: the global class satisfies the condition at 2 because it is the image of a global point. The bound never uses the condition at 2 | pursued (asserted, I) | 9(a) |
| Stage 9(a): `(θ)` is the prime above 2, and `Cubic148` has `eq_span_generator_of_absNorm_eq_two` | "every prime containing 2 is `(θ)`" follows from `θ³ = 4θ − 2 ∈ (2)` and the maximality of `(θ)`. The parity lemma of 9(b) needs exactly this and `absNorm (θ) = 2` | pursued: `Cubic148.eq_span_generator_of_two_mem`, `absNorm_span_generator` (`[Lean]`) | 9(b) |
| Stage 9(b): the parity lemma is stated for any Dedekind domain `B` with fraction field finite over `ℚ` | it applies to TauCeti's factor ring `integralClosure (𝓞 ℚ) (𝕃 p)` once `w = (θ)` and the oddness of norms are carried from `𝓞 K` along `IsIntegralClosure.equiv` | pursued (9(c), `two_dvd_of_mem_primesAbove`). The isomorphism is taken over `ℤ`: over `𝓞 ℚ` the two `𝓞 ℚ`-algebra structures on `𝕃 p` (TauCeti's, through `AdjoinRoot`, and Mathlib's, through `𝓞 K`) are equal but not reducibly so, and instance search fails. TauCeti's `tower_bot` makes the factor ring an integral closure of `ℤ` | 9(c) |
| Stage 9(b): the hypotheses are `w = (θ)` with `v₂(N θ) = 1` and odd norms outside `w` | at 389a1 the cubic `θ³ + 2θ² − 8θ + 2` has `N(θ) = −2`, so `θ` is the generator; at 5077a1, `θ³ − 28θ + 50` has `N(θ) = −50`, so `(θ)` is not prime, but `N(θ − 2) = −f(2) = −2` and `θ − 2` generates the prime above 2 (`[hand]`; asserted in 9(d)). At 11a3, `N(β) = −2` | pursued: asserted in 9(d)(i), block C (`2 = η·π³` with `η` a unit, `v_{𝔭₂} = v₂ ∘ N` on a box); the Lean use is 9(d)(ii); 11a3 is CS-R1 | 9(d); CS-R1 |
| Stage 9(b): `odd_norm_of_notMem` uses only that every maximal ideal containing 2 is `𝔭` | the same proof gives: outside the primes above any `p`, norms are prime to `p`. With several primes above 2 the parity needs the residue degrees (`v₂(N α) = Σ f_w v_w(α)`), and then it is a statement about a sum, not about one valuation | out of scope: the four rungs have a single prime above 2 of degree 1 (Eisenstein); recorded | — |
| Stage 9(c): `rank 37a1 = 1` and `E(ℚ) ≅ ℤ` in Lean | the algebraic half of the rank-1 rung. With `L′(E, 1) ≠ 0` (stage 11, CS-L37) it would be the rank statement of BSD for 37a1; Gross–Zagier and Kolyvagin give it in the literature (`[source, P]`) | pursued in 11: `finrank_le_analyticOrder_37a1` under `Modularity37`; the newform in Lean is CS-L37 | 11; CS-L37 |
| Stage 9(c): the bound is `2·#Sel₂ ≤ #A(∅, 2) = 2^{r+1}·#Cl[2]` once 2 leaves `S` by the norm, so `2^{rank+1} ≤ 2^{r+1}·#Cl[2]` with `r = 2` for a totally real cubic | 389a1 (field discriminant 1556, totally real): if `Cl` has odd order, `rank ≤ 2`, and with stage 8(a) (`rank ≥ 2`, `[Lean]`) **`rank 389a1 = 2` exactly**, with no cut at the real place. 5077a1 (field discriminant 20308, totally real; Eisenstein at 2, so the index is odd): `rank = 3` forces `#Cl[2] ≥ 2`, **so the class number of that field is even** (`[hand]`, both). The rank is read off the 2-rank of a class group | pursued: by script in 9(d)(i). `h(K₁₅₅₆) = 1` (Minkowski `8.77`), so rank 389a1 = 2. `h(K₂₀₃₀₈) = 2` exactly: at most 2 from 804 relations, and even because of the eight point classes. So `#Sel₂(5077a1) ≤ 8` and rank 5077a1 = 3. The Lean half needs the class number and unit rank of these two fields | 9(d)(i); 9(d)(ii) |
| Stage 9(c): the archimedean cut uses only the smallest root `e` | at 37a1 one sign suffices because `#Sel₂` already meets the lower bound. In general the three real places cut `ker N` by the image of `U/U² → {±1}³`; at 37a1 that image is all of `{±1}³` (stage 9(a)), the narrow class number is 1 | pursued (9(a), asserted) | 9(a) |
| Stage 9(d)(i): `h(K₁₅₅₆) = 1`, `h(K₂₀₃₀₈) = 2`; `rank 389a1 = 2`, `rank 5077a1 = 3`, `Ш[2] = 0` for both (`[script]`, with TauCeti's `selmerGroup₂_le_selmerGroupA` and the parity of 9(b) for `Sel₂ ≤ A(∅, 2) ∩ ker N`) | the algebraic halves of rungs 2 and 3, by the same three cuts as rung 1 less the real one. At rank `≥ 2` there is no Kolyvagin, and these ranks are known by descent, not from `L`. Buhler–Gross–Zagier (1985) prove that the order of vanishing at 5077a1 is 3 and test BSD numerically (`[memory]`, not checked here) | pursued: `rank 389a1 = 2`, `E(ℚ) ≅ ℤ²`, `#Sel₂ = 4` in Lean (9(d)(ii)); `rank 5077a1 = 3`, `E(ℚ) ≅ ℤ³`, `#Sel₂ = 8` in Lean (9(d)(iii)); `Ш[2] = 0` as a statement about TauCeti's `Ш`, done for both in 9(e)(i) (`sha_torsionBy_two_curve389Model`, `sha_torsionBy_two_curve5077Model`); the analytic side for rank `≥ 2` is CS-R2 | 9(d)(ii); 9(d)(iii); 9(e)(i); 12 |
| Stage 9(d)(i): in both fields the units have sign image `±(+,+,+), ±(+,−,−)`, so `h⁺ = 2h` | the real cut fails at rungs 2 and 3. Every norm-one unit class already has the signs that `E(ℝ)` allows, so the real place removes nothing. At rung 1 it removes half. The real place sees the narrow class group, and the narrow class group is where the Selmer rank sits | pursued (asserted, G) | 9(d)(i) |
| Stage 9(d)(i): `dim Sel₂ = 1 + rk₂ Cl⁺(K)` at 37a1, 389a1, 5077a1 (1, 2, 3; `Cl⁺ = 1, ℤ/2, (ℤ/2)²`) | for curves `y² + y = x³ + a₂x² + a₄x + a₆` with prime `Δ` and three real roots, the Selmer rank may be read off the narrow class group of the cubic field. Brumer–Kramer (1977) bound `dim Sel₂` by the 2-rank of the class group of this cubic field (`[source, S]`, from secondary accounts; the exact hypotheses are not checked) | out of scope for S51: stage 12 went to the rank-2 wall by special cycles, not to Selmer statistics; the observation is printed, not asserted (`descent_389_5077.py`). S52 candidate: next batch, not staged | S52 |
| Stage 9(d)(i): the class of `(0, 2)` on 5077a1 is `−2θ`, with `(−2θ) = (𝔭₂²𝔭₅)²` and `[𝔭₅]` of order 2 | the third independent point is invisible to the units. It enters only through the class group, so any Lean proof of rank 5077a1 `≤ 3` must name `𝔭₅`, show `𝔭₅² = (25 − 2θ − θ²)`, and bound `h ≤ 2` (13 primes up to Minkowski's `31.67`) | pursued: `h ≤ 2` in Lean in 9(d)(iii), by ten residue rows rather than the 13-prime closure. `[Q]² = 1` comes from `(θ) = (θ − 2)Q²` instead of `25 − 2θ − θ²`. The class of `(0, 2)` itself is not named in Lean, because the count does not need it | 9(d)(iii) |
| Stage 9(d)(i): all five generators have signs `(+, −, −)` | every integral generator used lies on the bounded component of `E(ℝ)` (`e₁ < x < e₂`). Their sums reach the other component | out of scope: a remark about these generators, with no use in the bound | — |
| Stage 9(d)(ii): `rank 389a1 = 2` and `E(ℚ) ≅ ℤ²` in Lean (`finrank_point_curve389a1`, `nonempty_addEquiv_point_curve389a1`) | the algebraic half of rung 2, in Lean. Rungs 1 and 2 are now exact in Lean. Rung 0 (rank 0 for 11a1) is still open in Lean (CS-R1). That `(0, 0)` and `(−1, 1)` generate `E(ℚ)`, and not a subgroup of odd index, is saturation (stage 2, `[script]`), not Lean | out of scope for S51: that the named points generate needs a Lean lower bound for `ĥ − h` (saturation is `[script]`, stage 2). S52 candidate: next batch, not staged | S52 |
| Stage 9(d)(ii): `nonempty_quotient_ringEquiv_zmod` and `isPrimePow_absNorm` | a Minkowski check in Lean becomes a finite residue computation. A prime of norm `p` is read off a root of the cubic in `ZMod p` by `decide`, and a composite norm that is not a prime power is ruled out by `decide`. The same pattern serves every field on the ladder whose bound is small | pursued: used in 9(d)(iii) (bound 31). Odd composite norms (15, 21) need `decide +kernel`, because `Nat.minFac` is well-founded | 9(d)(iii) |
| Stage 9(d)(ii): at rank 2 the Lean proof needs **one** cut, the norm class of `−1` | the bound `#Sel₂ ≤ #A(∅, 2)/2 = 4` is the whole argument once `h = 1`, with no real place and no place at 2. At rank 1 (37a1) the real place was needed, and at rank 3 the class group is | pursued (the shape of `card_selmerGroup₂_curve389Model_le_four`) | 9(d)(ii) |
| Stage 9(d)(ii): for 5077a1 only `h(K₂₀₃₀₈) ≤ 2` is needed in Lean | TauCeti's `card_selmerGroupA` counts `#ker(x ↦ x²)` on `Cl`, which is at most `#Cl`. The evenness of `h` (from the points) is not needed for the bound, only for knowing that `h = 2` | pursued: `card_classGroup_le_two` in 9(d)(iii). The evenness then came for free in Lean: `classNumber_factor_curve5077Model` | 9(d)(iii) |
| Stage 9(d)(iii): `rank 5077a1 = 3` and `E(ℚ) ≅ ℤ³` in Lean (`finrank_point_curve5077a1`, `nonempty_addEquiv_point_curve5077a1`) | the algebraic half of rung 3, in Lean. Rungs 1, 2 and 3 are exact in Lean, and rung 0 (rank 0 for 11a1) is still open in Lean (CS-R1). `#Sel₂ = 2^{rank}` at all three, so `Ш[2] = 0` at all three once the sequence `0 → E/2E → Sel₂ → Ш[2] → 0` is assembled (9(e)) | pursued: `Ш[2] = 0` at 389a1 and 5077a1 in Lean (9(e)(i)), at 37a1 in Lean (9(e)(ii)); saturation as in 9(d)(ii) | 9(e)(i); 9(e)(ii); 12 |
| Stage 9(d)(iii): `classNumber_factor_curve5077Model`, **`h(K₂₀₃₀₈) = 2` read off from the descent** | the usual direction runs from class group to rank bound. Here it is reversed: three independent points (`rank ≥ 3`, stage 8(b)) and the Selmer bound `2·#Sel₂ ≤ 8·#Cl[2]` force a nontrivial class group. Lean thus has a class number 2 for a cubic field without exhibiting a non-principal ideal. In general, `rank E(ℚ) > r_K` (units) forces `2 ∣ h(K)` for every curve of this shape | out of scope for S51: the three curves were done one by one and need no general form. S52 candidate: next batch, not staged | S52 |
| Stage 9(d)(iii): Dedekind's cofactor with linear elements (`isSmall_of_mem`, `norm_add_mul`) | a class-group bound in Lean reduces to a table `(p, z, a, b, N(J))` of linear elements, checked by `decide` in `ZMod p` and by `norm_num` on `a³ − 28ab² − 50b³`. The table is found by a two-line search (block J of `descent_389_5077.py` asserts it). Degree-2 residue fields are never needed when `(p) = P·J` has a cofactor of known class | out of scope for S51: no further field is needed on the four rungs. Recorded as the template for any cubic field on a later ladder | — |
| Stage 9(e)(i): `card_selmerGroup₂_eq`, **`#Sel₂ = 2^r·#E(K)[2]·#Ш(E/K)[2]`** for TauCeti's `Ш`, over any number field | the explicit count now decides `Ш[2]` in both directions. If `#Sel₂ = 2^r·#E[2]`, then `Ш[2] = 0`. If the rank is known and `#Sel₂` is larger, then `Ш[2] ≠ 0` in Lean. At 11a1 (`r = 0`, `E[2] = 0`), an explicit `Sel₂ = 1` gives rank 0 and `Ш[2] = 0` at once | pursued: `Ш[2] = 0` at 389a1 and 5077a1 (9(e)(i)) and at 37a1 (9(e)(ii)), all in Lean; at 11a1 this is CS-R1's last mile. The other direction, a curve with `Ш[2] ≠ 0` (571a1, whose `Ш` has order 4 in Cremona's tables, `[memory]`, not checked here), is a later stage: 12, where it would test the identity against a nontrivial `Ш` | 9(e)(ii); CS-R1; 12 |
| Stage 9(e)(i): `Place.Completion (.inr w)` and `w.Completion` carry instance paths that Lean cannot match quickly (a `whnf` timeout at 200000 heartbeats) | every statement that uses TauCeti's `Ш` together with explicit data at the infinite places should name the family once (`InfCompletion`, with its instances fixed as those of `Place.Completion`). The finite places need no such step: `v.adicCompletion K` unifies at once | pursued: used in 9(e)(i) and in 9(e)(ii), where `InfCompletion ℚ_∞ → ℝ` is Mathlib's `extensionEmbeddingOfIsReal` and the instances unify at once | 9(e)(i); 9(e)(ii) |
| Stage 9(e)(i): at ranks 2 and 3, `Ш[2] = 0` is in Lean | the Ш term of BSD at 389a1 and 5077a1 has its 2-part settled. Finiteness of `Ш` is not known for any curve of analytic rank `≥ 2` (`[memory]`): the Gross–Zagier–Kolyvagin method stops at analytic rank 1. So `Ш[2] = 0` is the strongest unconditional statement about `Ш` on these two rungs | construction sheet: CS-R2 (the rank-2 wall, stage 12) | 12; CS-R2 |
| Stage 9(e)(i): `Ш[2] = 0` is proved for the short models `curve389Model`, `curve5077Model`, not for `curve389a1`, `curve5077a1` | TauCeti's `sha` is a subgroup of `H¹(G_K, E(Kˢ))` for a given equation; an admissible change of variables `C` gives an isomorphism of Galois modules `E(Kˢ) ≅ (C • E)(Kˢ)`, hence of `H¹` and of `Ш`. With it, every statement of 9(e) holds for the minimal models | pursued in 15(b): the statements now say "on the short models"; moving `Ш` along the change of variables to the Cremona models is open. S52 candidate: next batch, not staged | 15(b); S52 |
| Stage 9(e)(ii): `selmerGroup_le_of_tower`, `card_selmerGroup₂_le_of_tower` | an explicit count made at `ℝ`, or at any field over a completion, bounds the count that TauCeti's `Ш` sees. No explicit local condition has to be transported, and the cohomology does the transport. The same holds at the finite places: a count made over an extension of `ℚ_p` bounds the count at `ℚ_p` | pursued: used for 37a1 (9(e)(ii)). At 11a1 it lets CS-R1 make its real cut at `ℝ` | 9(e)(ii); CS-R1 |
| Stage 9(e)(ii): `Ш(37a1)[2] = 0` and `E(ℚ)/2E(ℚ) = {0, [(0, 1/2)]}` in Lean | with `#Sel₂ = 2` and the Kummer map bijective, `Sel₂(37a1) = {1, μ(0, 1/2)} = μ(⟨(0, 0)⟩)`, the conclusion of the script 9(a), is a corollary in Lean. The index of `⟨(0, 0)⟩` in `E(ℚ) ≅ ℤ` is odd. That it is 1 is saturation at odd primes, which needs heights | pursued: the corollary is the composition of `eq_zero_or_eq_point37` with the bijection of 9(e)(i), recorded with no new Lean. Saturation is a later stage: 12, with 9(d)(ii)'s row (canonical heights, TauCeti's `CanonicalHeight/`) | 9(a); 12 |
| Stage 9(e)(i), twin: the Kummer sequence `0 → Pic(X)/2 → H²(X, μ₂) → Br(X)[2] → 0` on a variety has the shape of `0 → E/2E → Sel₂ → Ш[2] → 0` | on the cycle ladder, `Br` plays the part of `Ш`. For a surface over `𝔽_q`, the Tate conjecture holds iff `Br` is finite, and then `#Br` enters the leading term at the pole, as `#Ш` enters BSD (Artin–Tate, `[memory]`). Stage 5(d) computed that leading coefficient for `E × E` over `𝔽_p` without `Br` | pursued: DICTIONARY §12 (`Ш` and `Br`, with the Kummer sequence); stage 5(d)'s `#Br = n²` is there as the example | 16 |
| Stage 10(a): products of divisors span `Hdg⁴(Eⁿ)` for `n ≤ 6`, without CM and for `E_i` (squeeze over `𝔽_p` and `ℚ`) | the Hodge conjecture in codimension 2 for these varieties, checked at `n ≤ 6`. For all `n` it is a theorem (Tankeev; Murasaki 1969; Murty 1990; `[source, S]` through Gordon's survey). In Lean the statement is finite-dimensional linear algebra over `ℤ` for each fixed `n`: the kernel of `e, f` (or of `J`) on `Λ⁴ℤ^{2n}` is spanned rationally by wedge products of kernel vectors on `Λ²` | pursued in 10(b) (`n = 2, 3` in Lean) | 10(b) |
| Stage 10(a): the counts in every even degree are Narayana numbers, `N(n + 1, k + 1)`, with total the Catalan number `C_{n+1}` (no CM), and `C(n, k)²` with total `C(2n, n)` (`E_i`) | above the middle degree every count mirrors one below it (the symmetry `k ↦ n − k`, asserted; hard Lefschetz). The first degree not reached from codimension 2 or its dual is codimension 3 on `E⁶`: `dim Hdg⁶(E⁶) = 175` without CM, `400` for `E_i`. Whether triple products of divisors span there is the next rung of the same question | pursued: 10(c) `[script]`. Triple products of divisors span `Hdg⁶(E⁶)` (175 and 400), and products of `k` divisors span `Hdg^{2k}(Eⁿ)` for every `2k ≤ n ≤ 6` | 10(c) |
| Stage 10(a): `L(H⁴(Eⁿ), s) = ζ(s − 2)^{d₀}·L(Sym²E, s − 1)^{d₂}·L(Sym⁴E, s)^{d₄}` up to finitely many factors, with `(d₀, d₂, d₄) = (m₀ − m₂, m₂ − m₄, m₄)` | the order of the pole at `s = 3` is `d₀` exactly when `L(Sym²E, 2)` and `L(Sym⁴E, 3)` are finite and nonzero: the edge of the critical strip, by Gelbart–Jacquet and Kim–Shahidi (`[source, S]`). `Sym⁴` first enters at `n = 4` (`d₄ = 1`), so `E⁴` is the first power whose Tate count uses the automorphy of `Sym⁴` | pursued: the trace identity is asserted exactly in 10(a), block C; the non-vanishing is cited, not checked | 10(a) |
| Stage 10(a): for `E_i` over `ℚ` the mean over all primes is `(C(n, 2)² + C(n, 2))/2`: at inert primes `a_p = 0` and `tr/p² = C(n, 2)` | complex conjugation acts on the `C(n, 2)²` Hodge classes with trace `C(n, 2)`. So over `ℚ` they are `1^{(C² + C)/2} ⊕ χ₋₄^{(C² − C)/2}` as a Galois module (`C = C(n, 2)`; `[hand]`). At `n = 2` in degree 2 the same count gives stage 3's three classes over `ℚ` and four over `ℚ(i)` | pursued: the means in 10(a), block D; the Galois module is `[hand]` here, the same mechanism as stage 5(c)'s conjugation in Lean | 10(a); 5(c) |
| Stage 10(a): the squeeze `rank_p ≤ rank_ℚ ≤ dim_ℚ ker ≤ dim_p ker` | a computation over `𝔽_p` proves a dimension over `ℚ` when the two ends meet. When they do not meet, as for products of divisors on a Weil-type fourfold, it gives only bounds, and the defect has to be computed over `ℚ` | pursued, stage 13: the defect over `ℚ` is S47 5(a)'s (0 on `E_i⁴`, 2 for generic Weil `(2, 2)`, exact); at every seed `X × X̂` it is 0 (`lefAct_kLinear_det_one` with Milne) | 13 |
| Stage 10(b): `HodgeOnPowers/CodimTwo.lean` works in a coordinate model (bitmasks, signs by inversion count), not in Mathlib's `ExteriorAlgebra` | the theorems are about the model. The bridge is `Basis.ExteriorAlgebra` with `basis_mul_of_disjoint` (sign `permOfDisjoint`) for the wedge, and `ExteriorAlgebra.map (1 + e)` = `exp` of our derivation for the group action; with it the statements transfer to S47's `hodgeSubalgebra` framework (for `J`, over `ℝ`) | construction sheet CS5 (stage 13 sheet, what is missing 1) | CS5 |
| Stage 10(b): `n = 4` (`70 × 70` certificates, entries `≤ 2`, `d = 2`) exhausted 42 GB in the kernel and was dropped from Lean | the cost is recomputation of definitional entries and `O(i)` access into literal vectors, not arithmetic. A kernel-friendly encoding (one packed `Nat` per row, or `Array` with `Nat` indices) would bring `n = 4` within reach | out of scope for S51: `n = 4` stands at `[script]` (10(a), and the certificates are asserted by `codim2_lean_certs.py`); recorded for whoever next needs a larger `decide`. *27 Nov 2026:* done in S52 step 4 (`TauTrack/HodgeOnPowers/CodimTwoFour.lean`): sparse rows, literal masks, supports; 20 seconds | S52 step 4 |
| Stage 10(b): the certificate for `n = 4` needs `d = 2` | whether products of divisors span the **integral** Hodge classes of `H⁴(E⁴, ℤ)` (index of the `ℤ`-span in its saturation) is a separate question; `d = 2` here comes from the chosen left inverse and decides nothing | pursued: 10(c) `[script]`. The index is 1 for `n = 2, 3, 4`, both cases: products of divisors span `Hdg⁴(Eⁿ, ℤ)` over `ℤ`; `d = 2` was an artefact of the left inverse | 10(c) |
| Stage 10(c): products of divisors span `Hdg⁴(Eⁿ, ℤ)` over `ℤ` for `n ≤ 4` | this is the integral Hodge conjecture for these classes, in the strongest form (products of divisors alone). The 10(b) certificates for `n ≤ 3` have `d = 1`, and `C·B = 1`, `1 − B·C = X·M` over `ℤ` already give `ker_ℤ M = range_ℤ B`: the Lean statement over `ℤ` needs only an integer version of `ker_eq_range_of_cert` | out of scope for S51: a short Lean lemma with no new mathematics; recorded here for whoever needs the integral form (the certificates are already in `HodgeOnPowers/CodimTwo.lean`) | — |
| Stage 10(c): the integral index in codimension 3 on `E⁶` | the same Smith normal form on `924`-dimensional `Λ⁶`, with `2625` and `14040` generators | out of scope for S51: the rational span is the rung, and the integral question in codimension 2 is answered (`n ≤ 4`); the generator counts make it a long exact computation with nothing new expected at the ladder | — |
| Stage 11: `rank ≤ ord` for 37a1 under `Modularity37` | the reverse inequality `ord ≤ 1` is Gross–Zagier with Kolyvagin (`L′(E, 1) ≠ 0` via the Heegner point of S48 8(b)); numerically `L′(E, 1) = 0.3059997738…` (stage 2) | out of scope for S51: `L′(E, 1) ≠ 0` needs the derivative of `ModularForm.L` at 1 bounded away from 0, a rigorous numerical integral; Gross–Zagier is not formalised (CS-L37) | CS-L37 |
| Stage 11: the same corollary at 389 and 5077 | `a_389(389a1) = +1`, `a_5077(5077a1) = −1` give even and odd parity, so `ord ≥ 2` and `ord ≥ 3` need more than the sign: for 389a1 the sign gives only `ord` even, i.e. `ord ≥ 2` once `L(E, 1) = 0` is known (stage 7: `L(E, 1)/Ω = 0` by modular symbols, `[script]`) | pursued in 12(A): `L(E, 1) = 0` at 389 is the starting point (`[script]`, exact by modular symbols); a Lean `L(E, 1) = 0` needs the modular-symbol identity in Lean: CS-R2 | 12(A); CS-R2 |
| Stage 11: `Modularity37` has no Lean witness | the input is satisfiable only through an explicit newform of level 37 in Lean (theta series of quaternary forms, or `η`-free constructions; plan CS-L37) | construction sheet CS-L37, unchanged | CS-L37 |
| Stage 12(A): the Heegner traces of 389a1 vanish | the individual Heegner points `φ(τ_j) ∈ E(H)` (ring class field) are not torsion; only their trace to `K` dies. So the rank-2 information, if any, sits in the Galois structure of the points over `H` (the `χ`-components `Σ χ(σ) φ(τ_σ)` for nontrivial class-group characters `χ`, whose heights are `L′(E/K, χ, 1)` by Gross–Zagier) | pursued next as a script check within 12 (the `χ`-components are non-zero, and they see `L(E, χ)`, not `L(E)`, so they carry no rank-2 information over `ℚ`); recorded in CS-R2 | 12; CS-R2 |
| Stage 12(A): the same check at 5077 (rank 3, odd sign) | over `K` the sign is `−1` and `ord L(E/K) ≥ 3 + 0`; the traces vanish there too, and the Heegner method is blind to every rank `≥ 2` | out of scope: the 389 case already shows the wall; at 5077 the `q`-series at level 5077 needs `~3·10⁵` terms per point | — |
| Stage 11, extended at the author's request (27 Nov 2026): parity at every weight | `coeff_prime_mul_neg_one_pow_analyticRank` `[Lean]`: at prime level, `a_p·(−1)^r = −i^k·p^{(k−2)/2}`. In Beilinson–Bloch–Kato's form (`M = H^{2k−1}(X)(k)`: order at the centre = rank of `CH^k(X)_hom`; `k = 1`, `X = E` is BSD), an odd `r` at weight 4 predicts a non-torsion Heegner cycle in `CH²` of a Kuga–Sato variety (Nekovář, S.-W. Zhang, `[source, P]`, not yet regraded). The two ladders are the two columns of that conjecture (`Ext¹`: `CH_hom`; `Hom`: algebraic classes, stage 10) | pursued (Lean, this row); the cycle side: (a) Zhang's higher-weight Gross–Zagier by script, with Beilinson–Bloch heights: out of scope for S51 (a new script track, no Kuga–Sato machinery in the corpus), recorded for the review; (b) Gross–Kudla–Schoen: CS-R2; (c) Bloch–Kato Selmer groups in general, abelian varieties beyond products, Euler systems: not formalised here | 11; CS-R2 |
| Stage 11+(b): `CentreClause` and `Cl(ℚ[E])` | in codimension 1 a Chow group exists in Lean (TauCeti's `toClassEquiv`, genus-one Riemann–Roch). The step `Cl(ℚ[E]) = CH¹(E ∖ O) = CH¹(E)_hom` is `[source, S]` (Pic of a Dedekind domain; removing `O` kills `ℤ·[O]`) | out of scope for S51: Chow groups in Lean are a library project; recorded for the review, with the class group as the template | — |
| Stage 11+(b): the triple-product factorisation | at 37 (rank 1) the factor `L(f, s − 1)²` gives `ord_{s=2} L(f ⊗ f ⊗ f) ≥ 2`, so `L′(f ⊗ f ⊗ f, 2) = 0` and the Gross–Kudla height of the diagonal cycle on `X₀(37)³` is `0` (Gross–Kudla 1992, Conjecture 13.2; Yuan–Zhang–Zhang 2012 prove the formula, `[source, P]`, not yet regraded). At 389 the sign `a_389 = +1` is even and the cycle is not the object (CS-R2). The bad-prime factor (Steinberg at `p ∥ N`) is not in Lean | CS-R2 (this sharpens its first bullet: the local identity is now `[Lean]`); the global order needs `L(Sym³ f, s)` entire (Kim–Shahidi) | CS-R2 |
| Stage 11+(b): the edge factor of `H⁴(Eⁿ)` | with `hasPoleOfOrder_zeta_pow_mul`, Tate's clause for `H⁴(E³)` (pole order 6 = rank of the algebraic classes, all products of divisors by 10(b)) reduces to two inputs: the Euler product of the local identity, and `L(Sym² E, 2) ≠ 0` (Shimura 1975, Gelbart–Jacquet 1978, `[source, P]`); for `E⁴` also `L(Sym⁴ E, 3) ≠ 0` (Kim–Shahidi 2002) | out of scope for S51: symmetric-power `L`-functions are not formalised here; the local half and the pole lemma are in Lean | — |
| Stage 11+(b): CM | for `E_i` the `Sym^{2j}` factors split into Hecke characters and the edge exponent becomes `d₀ + d₄` over `ℚ` (stage 10(a)); S41's `hasPoleOfOrder_prod_LFunction` is the Dirichlet-character case of that count | out of scope for S51: Hecke `L`-functions of `ℚ(i)` with infinity type (S42's road) | — |
| Stage 12(B): `θ_ℓ(389a1) ∈ I²` everywhere tested, and not in `I³` at 96 of 108 pairs | Mazur–Tate's refined conjecture gives the image of `θ_ℓ` in `I²/I³` as `#Ш·∏c_v/#E(ℚ)_tors²` times a `G`-valued regulator, the determinant of their height pairing of the two generators with values in `(ℤ/ℓ)^× ⊗ (ℤ/ℓ)^×` (`[memory]` for the exact shape). The 12 pairs where `θ_ℓ ∈ I³` are then the `(ℓ, p)` where that determinant vanishes modulo `p` | construction sheet CS-R2: stage 12 continued with (C)–(F); the leading-term check of Mazur–Tate is listed there as computable and open | CS-R2 |
| Stage 12(B): the same at 5077a1 (rank 3, `θ_ℓ ∈ I³`) | the exact modular symbols at level 5077 need the plus quotient of dimension `≈ 423` over `ℚ`; the stage-7 code (rational elimination) does not reach it in reasonable time | out of scope for S51: a sparse modular-symbol solver over `𝔽_p` with rational reconstruction is a new tool; recorded for the review | — |
| Stage 12(B): the order of `θ_ℓ` is a rank read off the group ring, with no `L`-value and no analytic continuation | it is the `p`-adic and "mod `ℓ`" shadow of the centre clause (`BirchSwinnertonDyer/GeneralisedStatements.lean`); in Lean, `ℤ[G]`, the augmentation ideal and its powers exist (Mathlib `MonoidAlgebra`, `Ideal.pow`), and the Manin-symbol values are finite data | out of scope for S51: the six integers rest on the stage-7 script, so a `decide` statement would only restate it; recorded in CS-R2 | CS-R2 |
| Stage 12(C)(i): `ord_T L_p(389a1) = 2` at `p = 3, 5, 7, 11, 13` | with Kato 17.4(2), Mazur's control and the Lean rank: `Ш(389a1)[p^∞]` finite and Schneider's `p`-adic height non-degenerate at these primes (Stein–Wuthrich Thm 6.1) | pursued: this entry (`[script]` + `[Lean]` + `[source]`); Stein–Wuthrich Thm 12.3 already has `Ш[p] = 0` for all good ordinary `p < 48 859` but 16 231 | 12(C)(i) |
| Stage 12(C)(i): `a₂` is a `p`-adic unit at all five primes | `p`-adic BSD (Mazur–Tate–Teitelbaum, as quoted by Stein–Wuthrich Conj 5.1) predicts `a₂ = (1 − 1/α)²·Reg_γ` (`Ш`, `c_v`, torsion all 1), `Reg_γ = Reg_p/log_p(γ)²`. So `v_p(Reg_γ) = −2v_p(1 − 1/α)`: 0 at 5, 7, 11, 13 and `−2` at 3 (anomalous, `α ≡ 1 mod 3`). With Kato's integral divisibility this would give `Ш[p^∞] = 0` | pursued: 12(C)(ii). In Stein–Wuthrich's normalisation (no `1/p` in the height) both sides have valuation 2 at every tested `p`, and they are equal; the valuations predicted here assumed the `1/p` and are superseded | 12(C)(ii) |
| Stage 12(C)(i): `a₁ ≡ 0` at 389 to the precision | forced by the functional equation `L_p(E, 2 − s) = w⟨N⟩^{s−1}L_p(E, s)` with `w = +1` (Greenberg, `[source, S]`); a check of the symbols at `p`-power denominators, not an independent fact | recorded; no further action | — |
| Stage 12(C)(i): the same chain at 5077a1 | `ord_T L_p = 3` would give `Ш(5077a1)[p^∞]` finite, rung 3 | out of scope for S51: the level-5077 symbols (12(B) row) | — |
| Stage 12(C)(i): the chain in Lean | TauCeti has `Λ ≅ ℤ_p[[T]]` (`powerSeriesCoordinate`) and Mathlib has abstract `p`-adic measures (`Padics/Measure`); the chain also needs Selmer groups over `ℚ_∞`, the structure theorem for `Λ`-modules, the control theorem, and Kato's Euler system | out of scope for S51: a named-input version (Kato's inequality as input) would hide the content; recorded for the review | — |
| Stage 12(C)(ii): `a₂·log_p(γ)² = (1 − 1/α)²Reg_p` for 389a1 at five primes, `Reg_p` from Kedlaya's matrix | with Kato 17.4(3) and Schneider–Perrin-Riou: `Ш(389a1)[p^∞] = 0` at `p = 5, 7, 11, 13` | pursued: this entry (`[script]` + `[Lean]` + `[source]`); all `p` at once is the wall (CS-R2) | 12(C)(ii); CS-R2 |
| Stage 12(C)(ii): at `p = 3` the formula holds, but Kato's integral hypothesis needs `ρ_{E,3}` onto `GL₂(ℤ₃)` | `Ш(389a1)[3^∞] = 0` would follow; surjectivity modulo 3 does not by itself lift to `ℤ₃` | out of scope for S51: a check of the image modulo 9 by Frobenius traces is a script, recorded for the review; `Ш[3^∞]` finite stands (12(C)(i)) | — |
| Stage 12(C)(ii): the constant is exactly 1 in Stein–Wuthrich's normalisation (no `1/p`, factor 2) and in no other we tried | numerical confirmation of their footnote that this normalisation makes the conjecture hold unmodified; Mazur–Stein–Tate's `h` is `ĥ_p/(2p)` up to sign | recorded (`docs/batches/S51-sources.md` §9) | — |
| Stage 12(C)(ii): the unit-root constant `c` is Katz's `E₂(E, ω)`, `E₂ = b₂ − 12c` | the `p`-adic `E₂` at a single curve, the evaluation counterpart of stage 1's `E₂(z) − pE₂(pz)` | recorded; no further implication within S51 | — |
| Stage 12(C)(ii): 37a1 at 13 has `v₁₃(Reg) = 2` and `v₁₃(a₁) = 1` | the formula is consistent with the extra divisibility (`Ш(37a1)` trivial, Gross–Zagier–Kolyvagin) | recorded | — |
| Stage 12(C)(ii): the method in Lean | it needs Monsky–Washnitzer cohomology, `p`-adic sigma functions and `p`-adic heights | out of scope for S51; recorded for the review | — |
| Stage 12(D): BSD at rank 2 over `𝔽_q(E)` from the Euler product, with explicit generators `1`, `(π − m)/n` | over a function field the rank-2 rung is a theorem because Frobenius supplies the second point; over `ℚ` no endomorphism does (`End_ℚ(E) = ℤ` for 389a1). The analogue "E over `ℚ(E)`" has rank `r + 1` (the identity map), not `2r` | recorded in CS-R2 (what `ℚ` lacks) | CS-R2 |
| Stage 12(D): `#Ш(E/𝔽_{p^k}(E)) = (n·v_k)²` grows along the tower `𝔽_{p^k}` (`v_k` the index of `ℤ[π^k]` in `ℤ[π]`) | the function-field shadow of Iwasawa's growth of `Ш` along `ℚ_n` (12(C)); here the growth is the conductor of `ℤ[π^k]` | recorded under Leads as `[speculation]`; no further stage | — |
| Stage 12(D): `a_p = 0` gives rank 4 over `𝔽_{p²}(E)` | the rank of `E(K)` is the rank of `End_K`, 4 for a quaternion order: the top rung of the point ladder over function fields, twin of `ρ(E × E) = 6` for supersingular `E` over `𝔽_{p²}` | recorded; the regulator (reduced norm form) and `Ш` not computed | — |
| Stage 12(D): the supersingular rows over `𝔽_p` | `#Ш = n²` follows from Milne's Theorem 3 (`#Ш·|det| = 4q − a²`, `Hom_k = End_{𝔽_p}`, commutative of rank 2 over a prime field), not from his Corollary, which assumes ordinary | recorded (`[hand]` from `[source, P]`) | — |
| Stage 12(D): in Lean | the identity is algebra once the Euler product is rational: `∏(1 − α_iα_jT)` with `α + β = a`, `αβ = q` and the degree-form determinant are ring identities; the content (Milne's theorem, `E(K) = E(k) ⊕ End`) is not formalised here | out of scope for S51: a ring-identity file would add no content; recorded for the review | — |
| Stage 12(E): `κ₅ = ±δ(1, 0)` if `Ш(389a1)[3] = 0` | the derived class lands on a definite rational point. Darmon's refined conjecture of Mazur–Tate type for Heegner points (1992, `[memory]`) predicts the image of the Heegner element in `I/I² ⊗ E` as a regulator, so `(1, 0)` is a test of that prediction | recorded; Darmon's formula not read, so the comparison is not made in S51 | CS-R2 |
| Stage 12(E): `Ш(389a1)[3] = 0` | would make `κ₅ = ±δ(1, 0)` unconditional. Stein–Wuthrich Thm 12.3 as summarised in `S51-sources.md` §9 covers good ordinary `p < 48 859` but 16 231; whether `p = 3` is within their hypotheses is not re-read (row "at `p = 3` … Kato's integral hypothesis") | recorded for the review | — |
| Stage 12(E): `κ₅ ≠ 0` with `κ₁ = 0` | Kolyvagin's structure theorem (1991, `[memory]`) reads the coranks of `Sel_{3^∞}(E/K)^±` off the least number of Kolyvagin primes with a non-zero class; with analytic rank 2 this is Jetchev–Lauter–Stein's route to "corank `≥ 2`" | recorded `[memory]`; the theorem is not read or checked in S51 | CS-R2 |
| Stage 12(E): the derived point is the image of the Heegner element `θ = Σ σ^i ⊗ y_i` in `I/I² ⊗ E` | the Heegner-point twin of 12(B)'s `θ_ℓ ∈ I^r` | recorded in the entry (`[hand]`) | — |
| Stage 12(E): other Kolyvagin primes `ℓ` and other `p` | which `κ_ℓ` vanish; the conjecture needs only one non-zero class | out of scope for S51 | — |
| Stage 12(F): the geodesic class sums vanish at ranks 1 and 2, genus twists survive | Popa's formula with genus characters checked numerically against `L(f ⊗ χ_{D₁}, 1)·L(f ⊗ χ_{D₂}, 1)` at 37 and 389 (the constant should be the same at every `D`) | out of scope for S51: a first attempt was too slow; recorded for the review | — |
| Stage 12(F): norm `+1` units hide the twisted sums in the minus part | the genus characters with `D₁, D₂ < 0` need minus symbols, which stage 7 does not have | out of scope for S51 (stage 7's symbols are plus symbols) | — |
| Stage 12(F): Darmon's points at 389 | twins of `y₅` over real fields; computable by `389`-adic integration (Darmon–Pollack); their trace vanishes | construction sheet CS-R2 (what is missing, 2) | CS-R2 |
| Stage 12(F): generalised Kato classes for 389a1 | the proposed canonical rank-2 classes; the elliptic Stark conjecture as a `2 × 2` determinant of `p`-adic logs | construction sheet CS-R2 (what is missing, 2) | CS-R2 |
| Stage 13: `jfam_seedP`, `seed_member` | `X × X̂` with its `√−d`-action sits in S47's family at `seedP Z`, so Markman's transport (S48's named input) starts from a point of the family | pursued here: `weil_algebraic_of_seed` | 13 |
| Stage 13: `lefAct_kLinear_det_one` | the Weil classes of `X × X̂` are fixed by its Lefschetz group for every `Z`; with Milne's theorem they are products of divisor classes, so `hseed` holds with `Alg` = algebraic classes | pursued here (`[hand]` for the invariance and the Lefschetz group, `[memory]` for Milne; not Lean); in Lean it needs the Lefschetz group and Milne's theorem | CS5 |
| Stage 13: off the seed the `K`-determinant is a non-trivial character on the Lefschetz group (`U(H)`, not `SU(H)`) | the Weil classes stop being Lefschetz classes there; this is all that the transport has to carry | recorded (S47 5(a) A–D: 2 exceptional classes in `H⁴` for generic Weil `(2, 2)`) | — |
| Stage 13: CS1, CS2 | unchanged: Schoen's surfaces need the Prym of the triple cover in coordinates; the sixfold needs semiregularity of a secant sheaf on a fourfold | construction sheets CS1, CS2 (updated in this stage) | CS1, CS2 |
| Stage 13: CS5 | the exterior power of a Hodge structure, so that `Λ^k` of a torus is a TauCeti object and S47's `hodgeSubalgebra`, S48 13(b) and `HodgeOnPowers/CodimTwo.lean` speak about it | construction sheet CS5 (updated in this stage) | CS5 |
| Stage 14: the chain, spaced by `n_p` | eta quotients of prime level see one order at `∞` in every `n_p`, so the order of the cuspidal group measures how far they are from spanning; at the rank-`≥ 1` rungs `n_p = 3, 97, 423` | pursued here (C, D) | 14 |
| Stage 14: `n_p = 1` iff `X₀(p)` has genus 0 | `u^{r_p}` is then a Hauptmodul (a function of degree 1), and eta quotients span every `M_k` in which they exist | pursued here (D, by enumeration for `p < 1000`) | 14 |
| Stage 14: the rank-1 newform at 37 lies in `S₂(Γ₀(37m))` as an oldform | if some level `37m` has `S₂` spanned by eta quotients (Rouse–Webb list 121 levels `≤ 500` whose ring is generated by them), the level-37 newform becomes a finite combination of eta quotients, each modular by TauCeti's Newman–Gordon–Hughes criterion: a route to CS-L37 in Lean | construction sheet CS-L37 (lead, `[speculation]` until the list is checked) | CS-L37 |
| Stage 14: the six weight-2 `M₂₄` shapes are rank-0 curves | no cycle shape reaches rank `≥ 1`; the eta products stay on the bottom rung, as the eta quotient does at the prime rungs | recorded (F) | — |
| Stage 14: `[1·23]`, `[3·21]`, `[12²]` have weight 1 | weight-1 eta products are theta series of class-group characters (`h(−23) = 3` asserted for 23), i.e. Artin `L`-functions of dihedral representations | out of scope for S51 (the Galois track, S40/S42); record for S50 | S42, S50 |
| Stage 15(a): `PoincareFormula` on the Jacobian locus | `poincare_span_le` says nothing off `Jac`, where the integral class of degree 2 is claimed not algebraic (Engel–de Gaay Fortman–Schreieder, claimed); `Jac` is abstract in Lean | pursued (the statement); the locus itself is out of scope | — |
| Stage 15(b): `IsKRational` and `IsPolarisedBy` cut S47's family down to abelian varieties | the members of signature `(n, n)` polarised by a fixed `K`-rational `H` form the symmetric domain of `U(n, n)`, connected; S47's Hodge theorems hold on all invertible `P`, the transport only on this part. To fire `weil_algebraic_of_seed` at `X × X̂` one needs `seedP Z` polarised by the `H` of `X × X̂` | out of scope for S51 (the batch ends at stage 16). S52 candidate: next batch, not staged: `IsPolarisedBy H (seedP Z)` for the Weil-type form of `X × X̂` | S52 |
| Stage 15(b): `a₃₇ = −1` is a local computation, not evaluated in Lean here | TauCeti's `LocalPolynomial.lean` gives the local factor from the reduction type; with the coefficient of an Euler product at a prime it would evaluate `E.LFunction p` at bad primes, remove `LFunction37_apply_37`, and check modularity inputs coefficient by coefficient | out of scope for S51 (route recorded in `BirchSwinnertonDyer/AnalyticRank37.lean`). S52 candidate: next batch, not staged: evaluate `E.LFunction p` at a bad prime from TauCeti's `LocalPolynomial.lean` | S52 |
| Stage 15(b): the two `weilRe` | S48's `WeilHodge.weilRe` and `MarkmanShape.weilRe` share a name, so the identification under `Φ` (stage 6(a), `[script]`) cannot be stated in Lean; renaming one would let `hseed` be derived from `weil_mem` | out of scope for S51 (a rename touches S48 files). S52 candidate: next batch, not staged: rename one `weilRe`, then derive `hseed` from `weil_mem` | S52; CS5 |
| Stage 15(b): `CentreClause` needs finiteness | in codimension 1 the finiteness is Mordell–Weil (TauCeti); in higher codimension finite generation of `CH^k(X)_hom` is itself conjectural (Bloch–Beilinson), so the clause now carries that conjecture explicitly | pursued: the definition says so | 16 |
| Stage 12 complete: the wall reached from five sides | the review (stage 15) should check that no entry claims progress on rank 2 beyond these graded statements | pursued in 15(b): one overreach found, 12(F)'s "crosses it over `𝔽_p(E)`"; reworded (Tate's and Milne's theorem reproduced by script) | 15 |
| Stage 10(a), twin: the Hodge classes of `Eⁿ` are the spin singlets of `2k` fermions on `n` orbitals (Weyl–Paldus at `S = 0`), and CM breaks `SU(2)` to `U(1)` | a physical reading of the counts and of the span by products of divisors (singlet pairs) | pursued: the unpublished notes on physical parallels A19 | — |
| Euler-system direction (the author, 27 Nov 2026), Lean piece (a): `N(1 − ζ_{nℓ}) = (1 − ζ_n)^{1 − Frob_ℓ^{−1}}` for a prime `ℓ ∤ n` | the smallest Euler system, in reach of Mathlib's cyclotomic fields | S52 candidate: proposed step 7(a) | Leads; package §10 |
| Euler-system direction, Lean piece (b): `(σ − 1)D = m − N` in `ℤ[C_m]`, `D = Σ_{i<m} iσ^i` | the algebra of Kolyvagin's derived classes, provable on Mathlib's group rings | S52 candidate: proposed step 7(b) | Leads; package §10 |
| Euler-system direction, Lean piece (c): the distribution relation of Siegel functions (Kubert–Lang ch. 2) | the norm relations of Kato's Euler system, on TauCeti's `SiegelFunction/` (which has the Siegel units) | S52 candidate: proposed step 7(c) | Leads; package §10 |
| Euler-system direction: S48 8(b)'s relation `b(ℓ²d) = (a_ℓ − χ_{−d}(ℓ))b(d) − ℓb(d/ℓ²)` | it is Kolyvagin's first norm relation summed over the class group `[hand]`: the Heegner Euler system is already in our record, at 37a1 | recorded | Leads; CS-R2 |
| Euler-system direction: stage 12(A) is the bottom class vanishing | the derived classes carry rank 2 (Kolyvagin's conjecture; W. Zhang 2014 under hypotheses, `[memory]`) | pursued: 12(E), `κ₅ ≠ 0` at 389a1 | 12(E) |
| Euler-system direction: Euler-system bounds need `E[p]` irreducible, and `E[5]` of 11a1 is reducible | the bound fails at the prime the eta quotient governs; Mazur's Eisenstein ideal takes over there (Miller) | recorded | S51-INPUTS row 9; stage 7 |
| Euler-system direction: `D = (y d/dy)Σ_{i<m} yⁱ` at `y = σ` | Mazur–Tate's `θ ∈ I^r` and Darmon's refined conjecture (Invent. Math. 110, 1992) as the counterpart of a fugacity-refined index | analogy recorded; `θ ∈ I^r` pursued in 12(B) | the unpublished notes on physical parallels A21; 12(B) |
| Euler-system direction: the Gan–Gross–Prasad tower `SO(n) ⊂ SO(n + 1)` | Heegner points (`n = 2`), Gross–Kudla–Schoen cycles (`n = 3`) and the `GSp₄` Euler system (`Spin(3, 2) ≅ Sp(4, ℝ)`) on one spin road | out of scope for S51 (no spin groups in the S51 Lean); S49 row (f), CS-R2 | the unpublished notes on physical parallels A22; S49 |
| Euler-system direction: block-diagonal pullback of Siegel Eisenstein series (Garrett 1987: `ℍ³ ⊂ ℍ₃` gives `L(f ⊗ g ⊗ h, s)`) | the `L`-function of CS-R2's cycle from our own Siegel machinery, where `Θ(diag(Z₁, Z₂)) = Θ(Z₁)Θ(Z₂)` is the theta case | S52 candidate: proposed step 7(e) | Leads; package §10 |
| Euler-system direction: S47 9(c), `691E₈⁽⁴⁾ ≡ −405J` with `J` the Ikeda lift of `Δ` | an Eisenstein congruence, hence a lower bound on a Bloch–Kato Selmer group (Brown 2007 for Saito–Kurokawa lifts; Brown–Keaton for Ikeda lifts, to check) | out of scope for S51: sources to check first | Leads |
| Euler-system direction: `Δ ≡ η(z)^aη(pz)^a (mod p)`, `a = 24/(p + 1)`, `p = 5, 7, 11, 23` `[hand]` | S48 7(a) at every `p` with `p + 1 ∣ 24`; at 23 a weight-1 dihedral form, the input type of generalised Kato classes | S52 candidate: proposed step 7(d); the fit to 389a1 `[speculation]` | Leads; 12(F) |
| Euler-system direction: `τ(11) ≡ a₁₁(11a1) = 1 (mod 11)`, both forms ordinary at 11 | `Δ` and 11a1 in one 11-adic Hida family; the exceptional zero's `L`-invariant from S48 9's Tate parameter (Greenberg–Stevens) | out of scope for S51: sources to check; a calibration script at most | Leads |
| Euler-system direction: Kato's Euler system for `Δ`, away from 2, 3, 5, 7, 23, 691 (Swinnerton-Dyer) | the exceptional primes are where our eta and Eisenstein congruences live | recorded | Leads |

## Stage 0(a): library scan (26 Nov 2026)

Local: Mathlib and TauCeti at the pin `522d48f` (25 Nov 2026). Upstream: `gh search code` on
`TauCetiProject/TauCeti` (`main`) and the `AxiomMath` organisation. The rate limit stopped one AxiomMath query
("Selmer"), to be repeated in stage 4.

**What exists, by stage.**

| Stage | Needed | Found | Where |
|---|---|---|---|
| 1 | `η′/η` | `logDeriv_eta_eq_E2`: `logDeriv η z = (πi/12)·E2 z` | Mathlib `ModularForms/DedekindEta.lean` |
| 1 | the chain rule for `logDeriv` | `logDeriv_comp` | Mathlib `Analysis/Calculus/LogDeriv.lean` |
| 1 | `E₂(z) − N·E₂(Nz)` | `correctedE2 t`, a `ModularForm` on `Γ₀(t)` of weight 2, with underlying function `E2 − E2 ∣[2] scaleGL t` | TauCeti `EisensteinSeries/WeightTwo/Basic.lean`; also `correctedE2AtLevel` (`Independence.lean`) |
| 6 | the eta multiplier | `etaMultiplier` (`η(γz) = ε(γ)√(cz + d)η(z)`), its values on `S`, `T`, by Dedekind sums (`etaMultiplier_of_c_pos`), and in Kronecker form; `eta_natCast_mul_smul` for `η(δz)` | TauCeti `DedekindEta/Transformation.lean`, `DedekindSum.lean`, `Kronecker.lean`, `ScaledTransformation.lean` |
| 6 | eta quotients on `Γ₀(N)` | `etaQuotient N r`; **the criterion** (`Σr_δ = 2k`, `Σδr_δ ≡ 0`, `Σ(N/δ)r_δ ≡ 0 (mod 24)` ⇒ `f ∣[k] γ = χ(d)f`): `etaQuotient_slash_eq_smul`, `etaQuotientChar`, `etaQuotientModularForm`, `etaQuotientCuspForm`; orders at cusps `etaQuotientOrder` with Ligozat's formula | TauCeti `DedekindEta/Quotient.lean`, `Nebentypus.lean` |
| 6 | the cuspidal index | `cuspidalIndex P = (P − 1)/gcd(P − 1, 12)` | TauCeti `EisensteinIdeal/CuspidalIndex.lean` |
| 4, 9 | 2-descent | `x − T` map, local conditions with base change, Selmer groups `selmerGroup₂`, `selmerGroupA`, finiteness, `pow_rank_le_card_selmerGroup₂`, `two_mul_card_selmerGroup₂_le_card_selmerGroupA` (any finite `S`), `pow_rank_add_one_le_prod` (needs `v(disc f) ≤ 1` everywhere and `y² = f(x)` form) | TauCeti `MordellWeil/` |
| 4, 9 | a worked exact rank | `y² = x³ − x + 1`: `finrank_point_curveX3SubXAddOne = 1`, `E(ℚ) ≅ ℤ`, with the cubic field of discriminant `−23` (`Cubic23`: unit rank 1, class number 1) | TauCeti `MordellWeil/WorkedExamples/X3SubXAddOne/`, `NumberField/WorkedExamples/Cubic23/` |
| 4, 9 | computed cubic fields | discriminants `−23` and `148` only | TauCeti `NumberField/WorkedExamples/` |
| 8 | a point of infinite order on 37a1 | `not_isOfFinAddOrder_curve37a1Point`, `finrank_point_curve37a1_pos` | TauCeti `MordellWeil/WorkedExamples/Curve37a1.lean` |
| 11 | a functional equation at level `N` | `CuspForm.frickeCompletedL`, `frickeCompletedL_functional_equation` (`Λ_N(k − s, f) = i^k Λ_N(s, g)` for a Fricke companion `g`), the `Γ₁(N)` form; Fricke and Atkin–Lehner operators | TauCeti `ModularForms/LFunction/FunctionalEquation.lean`, `ModularForms/Fricke/` |
| 11 | the BSD statement | `WeierstrassCurve.BirchSwinnertonDyer` (`analyticOrderAt_eq_finrank`, `leadingCoeff_eq_bsdQuotient`, for every continuation) | TauCeti `BirchSwinnertonDyer/Statement.lean` |
| 7 | modular symbols | `Manin.lean`, `Hecke/`, `Period/`, `Boundary.lean` | TauCeti `ModularForms/ModularSymbols/`; ours `Manin/LevelN.lean` |
| 3, 5 | Néron–Severi group, Picard number | **not found** (Mathlib, TauCeti pin and `main`, AxiomMath) | ours: S43 `CyclesOnTori/Subtori.lean`, S47 `CyclesOnTori/Intersections.lean`, S48 stage 10 |
| 3 | Rankin–Selberg | **not found** outside ours | ours `RankinSelberg/` (15 files), `TatePoles/LocalRankinSelberg.lean`, `TatePoles/PoleCount.lean` |
| 13 | exterior powers of Hodge structures | **not found**; TauCeti `Geometry/Hodge/` has `Dual/`, `Prod.lean`, `InternalHom/`, `MumfordTate.lean`, `Polarization.lean`, `Mixed/` | |
| 14 | eta quotients as a spanning set | TauCeti's criterion (above); AxiomMath has eta-quotient files in a supersingular-congruences project (`LevelTwoForms/EtaQuotient.lean`) and in ternary period polynomials | |
| — | 389a1, 5077a1, local images at bad primes, `NeronSeveri`, `RankinSelberg` | **not found** on TauCeti `main` by code search | |

**Scan corrected in stage 4(c)** (26 Nov 2026). The scan of 0(a) searched by name and missed TauCeti's isogeny
library. Found by reading `AlgebraicGeometry/EllipticCurve/` directory by directory:

| For | What exists | Where (TauCeti, pin `522d48f`) |
|---|---|---|
| 4, 9 | isogenies of Weierstrass curves as embeddings of function fields; degree, kernel, dual, separability; the map on points `pointMapHom`, with finite kernel and finite index | `Isogeny/` (`Basic`, `Degree`, `Kernel`, `Dual/`, `Hom/PointMap`, `Hom/Cokernel`) |
| 4, 5 | **Vélu**: `veluIsogeny W Φ : W → W/Φ` for a finite subgroup `Φ ⊂ W(F)`, of degree `#Φ`, kernel `Φ`, with the universal property; the quotient is elliptic; `eq_veluCurve_of_equation` | `Isogeny/Velu/` |
| 4, 9 | the rank is the same along a non-zero map: `finrank ℤ (PointModTorsion W₁) = finrank ℤ (PointModTorsion W₂)` | `MordellWeil/PointModTorsion/Isogeny.lean` |
| 4, 9 | the Selmer group of `m` and of an isogeny in Galois cohomology; **`0 → E(K)/m → Sel_m → Ш[m] → 0`** (`exact_kummerSelmerMap_selmerShaMap`, `selmerShaMap_surjective`); `#Sel_φ = [E₂(K) : φE₁(K)]·#Ш(E₁)[φ]` | `GaloisCohomology/Selmer/Basic.lean`, `Selmer/Isogeny/` |
| 4, 9 | the cohomological 2-Selmer group is the explicit one: `selmerGroupTwoMulEquivSelmerGroup₂` | `GaloisCohomology/Selmer/EtaleTwoDescent.lean` |
| 4, 16 | `Ш` (`sha`): the classes of `H¹(G_K, E(Kˢ))` that vanish at every completion, finite and infinite; independent of the embeddings | `GaloisCohomology/Selmer/NumberField.lean` |
| 4, 16 | the Birch–Swinnerton-Dyer quotient along an isogeny; Cassels' invariance as an identity of Selmer orders (stated as an equivalence, not proved) | `BirchSwinnertonDyer/Isogeny.lean`, `MordellWeil/Regulator/Isogeny.lean` |
| 5 | `End` of an ordinary reduction has rank 2, with its field | `Isogeny/Frobenius/Ordinary.lean`, `EndomorphismField.lean` |
| 4, 9 | local images of the descent map at a bad prime, or at 2 | **not found**, at the pin and on `main` (`gh search code`, 26 Nov 2026); AxiomMath has no Selmer groups (the search that was rate-limited in 0(a), repeated) |

**Consequences for the stages.**
- **Stage 1** is short: `logDeriv` of `z ↦ η(Nz)` by `logDeriv_comp`, then `logDeriv_eta_eq_E2` twice; the link to
  `correctedE2` is the identity `(E2 ∣[2] scaleGL t)(z) = t·E2(tz)`.
- **Stage 6** becomes a corollary of TauCeti's criterion at weight 0. With `r₁ = r`, `r_p = −r`, the sum is 0 and
  both congruences say `24 ∣ r(p − 1)`. The character is `(p^{−r}/d)`, trivial for even `r`. So
  `(η(z)/η(pz))^{r_p}` is invariant under `Γ₀(p)` for every prime `p`, and the cusp orders come from
  `etaQuotientOrder`. S48's `etaQuot11` should be identified with `etaQuotient 11 r` as a check. What this batch adds is
  the identification with `cuspidalIndex` and the Eisenstein link of stage 1.
- **Stage 4** is not a template application: see CS-R1. A script first (the cubic field of `f`, the local images at
  2 and 11), then the decision.
- **Stage 11**: `w = −1 ⇒ L(f, 1) = 0` should follow from `frickeCompletedL_functional_equation` at `k = 2`,
  `s = 1`, with `g = w·f`. The analytic half for 37a1 still needs the level-37 newform (CS-L37).
- **Stages 3, 5, 10, 13**: everything on the cycle side is ours; nothing upstream to reuse beyond Hodge structures.

## Stage 1 (E1): the log-derivative of the eta quotient is the Eisenstein series (26 Nov 2026)

`tau-track/TauTrack/EtaQuotients/LogDerivative.lean`, `[Lean]`, standard axioms only. Named inputs: none. Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 1".

**Objects.**
- `u_N = (η(z)/η(Nz))^r`, a function on the upper half-plane with no zero and no pole (`N ≥ 1`, `r ≥ 0`).
- `Ẽ_N = E₂(z) − N·E₂(Nz)`, TauCeti's `correctedE2 N`: a modular form of weight 2 on `Γ₀(N)`. As a differential
  `Ẽ_N dz` it lives on the modular curve, with poles only at the cusps.
- `θ = q·d/dq = (2πi)⁻¹·d/dz`.

**Morphisms.**
- `dlog : u ↦ du/u`, a group homomorphism from functions without zeros (under multiplication) to differentials
  (under addition). It turns the divisor of `u` into residues: the order of `u` at a cusp is the constant term of
  `θ log u` there.
- Pullback by `z ↦ Nz` (TauCeti's `scaleGL N`): `dlog (η(Nz)) = N·(dlog η)(Nz)`.

**Result** `[Lean]`.
1. `logDeriv_eta_div_eta_mul`: for every `N ≥ 1` and `z` in the upper half-plane,
   **`logDeriv (η(w)/η(Nw))(z) = (πi/12)·Ẽ_N(z)`**.
2. `logDeriv_eta_div_eta_mul_pow`: `logDeriv u_N = 2πi·(r/24)·Ẽ_N`, that is, **`θ log u_N = (r/24)·Ẽ_N`**.
3. The exponent. `r_N = 24/gcd(N − 1, 12)` (`etaRootExponent`) is twice the denominator of `(N − 1)/12`
   (`etaRootExponent_eq_two_mul_den`), so it is even; and `r_N·(N − 1) = 24·n_N` (`etaRootExponent_mul`), where
   `n_N` is TauCeti's `cuspidalIndex N`, the numerator of `(N − 1)/12`.
4. The expansion (`etaRootExponent_div_mul_coeff_zero`, `div_mul_coeff_correctedE2`, on TauCeti's
   `qExpansion_coeff_correctedE2`): **`θ log (η(z)/η(Nz))^{r_N} = −n_N − r_N·Σ_{n ≥ 1} σ*_N(n)·qⁿ`**, with
   `σ*_N(n) = σ(n) − N·σ(n/N)`.
5. Level 11. S48's `u` is `(η(z)/η(11z))¹²` (`etaQuot11_eq`); `logDeriv u = πi·Ẽ₁₁` (`logDeriv_etaQuot11`).
   `eta_arrow_eleven` sets four statements side by side: `θ log u = Ẽ₁₁/2`; its constant term is `−5`; its
   coefficient of `qⁿ` is `−12·σ*(n)`; and `a(n) ≡ σ*(n) (mod 5)` for the newform (S35). The first is proved here; the
   second and third are TauCeti's expansion; the fourth is S35's theorem.
6. With TauCeti's `isCompl_span_correctedE2_cuspFormSubmodule`: at every prime `p`,
   **`M₂(Γ₀(p)) = ℂ·Ẽ_p ⊕ S₂(Γ₀(p))`, and `Ẽ_p` is `dlog` of the eta quotient** (up to the constant `πi·r/12`).
   The space of forms at prime level is the cusp forms and one more line, and that line comes from a function
   whose divisor is supported on the two cusps.

**What is not proved here.** Items 1–4 are identities of functions on the upper half-plane and of the expansion of
the Eisenstein series. That `u_p` is a function on `X₀(p)`, and that the constant term `−n_p` is its order at the
cusp `∞` on that curve, is proved at `p = 11` (S48: `etaQuot11_smul`, `tendsto_etaQuot11_mul_qParam`) and is
stage 6 at the other primes.

**The rungs** `[Lean]` (`etaRootExponent_values`, `cuspidalIndex_values`).

| `p` | `(p − 1)/12` | `r_p` | `n_p` | `θ log u_p` |
|---|---|---|---|---|
| 11 | 5/6 | 12 | 5 | `−5 − 12·Σσ*(n)qⁿ` |
| 23 | 11/6 | 12 | 11 | `−11 − 12·Σσ*(n)qⁿ` |
| 37 | 3 | 2 | 3 | `−3 − 2·Σσ*(n)qⁿ` |
| 389 | 97/3 | 6 | 97 | `−97 − 6·Σσ*(n)qⁿ` |
| 5077 | 423 | 2 | 423 | `−423 − 2·Σσ*(n)qⁿ` |

**Worked example: `p = 37`.** `gcd(36, 12) = 12`, so `r = 2` and `n = 3`:
`u = (η(z)/η(37z))² = q⁻³·∏((1 − qⁿ)/(1 − q³⁷ⁿ))²`. On the product side `[hand]`,
`θ log (1 − qⁿ) = −n·qⁿ/(1 − qⁿ)`, and summing over `n` gives `−Σσ(n)qⁿ`; so
`θ log u = −3 − 2(q + 3q² + 4q³ + 7q⁴ + …) + 74(q³⁷ + …)`. The first coefficient where 37 enters is
`σ*(37) = 38 − 37 = 1`. The Eisenstein side `[Lean]` gives the same series. The exponent `q⁻³` and the constant
term `−3` are one number read twice.

**Physical analogy.** `1/η(z) = q^{−1/24}·∏(1 − qⁿ)⁻¹` is the partition function of the oscillators of one free
boson, and `θ log` of a partition function is its mean energy. The exponent `−1/24` is the vacuum energy
(`ζ(−1)/2`). So the order of `u_N` at the cusp, `r·(N − 1)/24`, is a difference of vacuum energies between `r`
bosons at `q^N` and `r` bosons at `q`; `r_N` is the least even number of them for which that difference is an
integer, which is the condition for invariance under `z ↦ z + 1` (level matching). Recorded in
the unpublished notes on physical parallels B4.

**Ladder line.** The BSD ladder starts from torsion. The eta quotient gives the class of `(0) − (∞)` in the
Jacobian of `X₀(p)`, killed by `n_p`. At 11 its order is exactly 5 `[Lean]` (S48 stage 5(a)) and
`#E(ℚ)_tors = 5` `[Lean]` (S48 stage 12(b)): the rank-0 rung, where torsion is all there is (rank 0 itself is a
named input, F3). At 37, 389 and 5077 the class has order 3, 97 and 423 and lives in the part of the Jacobian with
rank 0, while the curve of rank `r` lies in the complement (the order is Ogg's, 1973; that the class generates
the rational torsion and that the Eisenstein quotient has rank 0 are Mazur's, 1977; `[source, S]`,
`docs/batches/S51-sources.md` §2; to be made exact by modular symbols in stage 7). The Eisenstein series `Ẽ_p` has the same shape at every rung; what changes with the rank is
the cusp form beside it.

## Stage 2 (R0): the ladder to 25 digits, root numbers, saturation (26 Nov 2026)

`scripts/numerics/rank_ladder_heights.py`, `[script]`, 7 seconds, asserting (A–I); `docs/NUMERICS.md`. Named inputs:
none. No Lean. Outline of the two arguments: `docs/PROOF-OUTLINES.md`, "S51 stage 2".

**Objects.**
- `E`, one of the four curves, by its minimal equation; `E(ℚ)`, its group of rational points (the Mordell–Weil
  group).
- The **naive height** `h(P) = log max(|a|, |b|)` for `x(P) = a/b` in lowest terms: the number of digits of the point.
- The **canonical height** (Néron–Tate height) `ĥ(P) = lim h(2ⁿP)/4ⁿ`: a positive definite quadratic form on
  `E(ℚ)` modulo torsion. Its pairing is `⟨P, Q⟩ = (ĥ(P + Q) − ĥ(P) − ĥ(Q))/2`, and the **regulator** `R` of points
  `P₁, …, P_r` is `det ⟨P_i, P_j⟩`: the squared volume of the cell they span.
- `Ω`, the real period `∫_{E(ℝ)} |dx/(2y + a₁x + a₃)|`; the **root number** `w = ±1`, the sign in the functional
  equation `Λ(2 − s) = w·Λ(s)`.
- A subgroup `L ⊂ E(ℚ)` is **saturated** if `nQ ∈ L` implies `Q ∈ L`: no point of `E(ℚ)` is a proper fraction of a
  point of `L`.

**Morphisms.**
- Doubling `P ↦ 2P`. On `x`-coordinates it is the map `x ↦ F(x)/G(x)` of degree 4, with
  `F = x⁴ − b₄x² − 2b₆x − b₈` and `G = 4x³ + b₂x² + 2b₄x + b₆` (the doubling forms). On the real points, a circle or
  two, it is the angle-doubling map.
- The Fricke involution `z ↦ −1/(Nz)` of the upper half-plane, under which the newform goes to `−w` times itself.
- Reduction modulo `N`, from `E(ℚ)` to the points of the cubic over `𝔽_N`, which has a node.

**Result.**
1. **The height is the naive height plus a real series** (`[hand]` for the argument, `[script]` for its checks).
   For `|Δ| = N` prime (37a1, 389a1, 5077a1) and every `P ∈ E(ℚ)`,
   **`ĥ(P) = h(P) + Σ_{n ≥ 0} 4^{−(n+1)}·φ(x(2ⁿP))`**, `φ(x) = log(max(|F|, |G|)/max(|A|, |B|)⁴)` for `x = A/B`.
   Only the real place contributes: the resultant of `F` and `G` is `Δ²` (asserted exactly), and no point of
   `E(ℚ_N)` reduces to the node when `v_N(Δ) = 1`, so `F(A, B)` and `G(A, B)` stay coprime (asserted for eight
   doublings; the first eight terms of the series equal `h(2⁸P)/4⁸` to `10⁻⁴⁵`).
2. **The numbers** (stable to `10⁻⁴⁰` under more terms and digits).

   | | 11a1 | 37a1 | 389a1 | 5077a1 |
   |---|---|---|---|---|
   | `Ω` | 1.269209304279553421688794617 | 5.986917292463919259664019959 | 4.980425121710110150642715584 | 4.151687983086933049884175684 |
   | `R` | 1 | 0.05111140823996884023588610 | 0.1524601779431437516243248 | 0.4171435587583839698171195 |
   | `L^{(r)}(1)/r!` | 0.2538418608559106843377589234 | 0.3059997738340523018204836833 | 0.7593165002884267702301926079 | 1.731849900119300689791975085 |
   | `Ω·R·∏c_p/#T²` against it | `2·10⁻³⁷` | `3·10⁻³⁸` | `9·10⁻⁴¹` | `4·10⁻⁴³` |

   Heights of the points used: 37a1, `ĥ(0, 0) = 0.0511114082…`; 389a1, `ĥ(−1, 1) = 0.6866670833…`,
   `ĥ(0, 0) = 0.3270007737…`; 5077a1, `ĥ(−3, 0) = 1.5019245366…`, `ĥ(−1, 3) = 1.2050811042…`,
   `ĥ(0, 2) = 0.9909063332…`. LMFDB's values agree to `10⁻¹⁵`, and Buhler–Gross–Zagier's `Ω`, `R` and
   `L‴(1)/3!` for 5077a1 to `10⁻²⁵`.
3. **Root numbers.** `F(1/(t√N)) = w·t²·F(t/√N)` for `F(y) = Σ a_n e^{−2πny}` holds at `t = 5/4` to `10⁻³⁰` with
   `w = (−1)^r = +1, −1, +1, −1`, and fails with the other sign; and `w = a_N` at each rung.
4. **The zeros not forced by the sign.** Cremona's series at `k = 0` for 389a1 is `−5·10⁻³⁷`, and at `k = 1` for
   5077a1 it is `−1·10⁻³⁸`. Numerical vanishing; the exact statement at 389 is stage 7.
5. **`Ω` on both components.** For `Δ > 0` (37a1, 389a1, 5077a1) the bounded and the unbounded real component have
   equal periods, and `Ω = 2π/AGM(√(e₁ − e₃), √(e₁ − e₂))`, to `10⁻³⁵`.
6. **Saturation.** With `m ≤ φ ≤ M` on the real points (exact rational arithmetic), `m/3 ≤ ĥ − h ≤ M/3`:

   | | `ĥ − h` between | `B` | search to | points with `ĥ ≤ B` | least height of a non-zero point |
   |---|---|---|---|---|---|
   | 37a1 | `−0.1644`, `0.5973` | 0.0128 | `H = 2` | none | 0.05111140824 |
   | 389a1 | `−0.0004`, `0.7675` | 0.4903 | `H = 2` | 2 values of `x`, in the span | 0.32700077365 |
   | 5077a1 | `−0.0063`, `1.5787` | 2.7535 | `H = 16` | 14 values of `x`, in the span | 0.66820516565 |

   Here `B = (Σ√ĥ(P_i))²/4`. If the span were not saturated there would be a point outside it of height at most
   `B`; every point of height at most `B` has `max(|a|, |b|) ≤ H`, the search finds them all, and each is an integer
   combination of the given points (computed exactly). **Each of the three sets of points is saturated.**
7. **Index 2.** The points `(−3, 0), (−2, 3), (−1, 3)` of 5077a1 have regulator `4R` to `10⁻²⁴`.

**What is not proved here.** That `rank E(ℚ) = r`. With it (LMFDB, `[source, P]`; stages 8 and 9 for Lean) a
saturated set of `r` independent points is a basis of `E(ℚ)`. The agreement of the two sides is a check of the
formula with `Ш` of order 1; it is not a proof of it, and at rank `≥ 2` nothing more is known (plan §5).

**Worked example: 37a1, `P = (0, 0)`.** `b₄ = −2`, `b₆ = 1`, `b₈ = −1`, so `F = x⁴ + 2x² − 2x + 1` and
`G = 4x³ − 4x + 1`. The orbit of `x` under doubling: `0 → 1 → 2 → 21/25 → 480106/4225 → …` (the denominators are
squares: `25 = 5²`, `4225 = 65²`). `h(P) = log 1 = 0`. The terms: `φ(0) = log 1 = 0`; `φ(1) = log 2`;
`φ(2) = log(25/16)`; `φ(21/25) = log(480106/390625)`. So
`ĥ(P) = 0 + 0/4 + 0.6931/16 + 0.4463/64 + 0.2063/256 + … = 0.04332 + 0.00697 + 0.00081 + … = 0.05111…`.
Three non-zero terms give four decimal places (`0.05110`); seventy terms give forty.

**Physical analogy.** Doubling on the circle `E(ℝ)⁰` is the Bernoulli shift, the standard chaotic map: it reads off
the binary digits of the angle. The canonical height is the naive height plus a discounted sum of the observable
`φ` along the orbit, with discount `1/4` per step. The regulator is the volume of the unit cell of the lattice
`E(ℚ)` when `ĥ` is its energy, and saturation says the cell cannot be made smaller.

**Ladder line.** Rung: all four, the right-hand side of the formula. Twin on the cycle ladder: the regulator is
the Gram determinant of the lattice of points, and its twin is the Gram determinant of the lattice of cycles (the
discriminant of the Néron–Severi group, stage 5); saturation of points is the twin of primitivity of cycles (S48
stage 11: `θ^c/c!` is primitive, and the glue index `4N²`). The eta quotient enters only at the bottom rung,
through the factor `∏c_p/#T² = 5/25`: at 37, 389 and 5077 the torsion is trivial and `c_N = 1`, so the cuspidal
class of order 3, 97, 423 does not reach these curves (stage 1; exact in stage 7). Landscape: at 11,
`L(E, 1)/Ω = 1/5` (S48).

## Stage 3 (T0): poles count cycles on products of two elliptic curves (26 Nov 2026)

`scripts/numerics/poles_count_cycles.py`, `[script]`, 27 seconds, asserting (A–E); `docs/NUMERICS.md`. Named
inputs: none. No Lean. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 3".

**Objects.**
- `E`, `E′` elliptic curves over a field `k`, and the surface `E × E′`.
- A **divisor** on the surface is an integer combination of curves on it. Two curves have an **intersection
  number**. The **Néron–Severi group** `NS` is the divisors up to those that meet every curve in 0 points (up to
  torsion): a lattice with the intersection pairing. Its rank `ρ` is the **Picard number**. By Lefschetz, `NS` is
  the lattice of integral Hodge classes of type `(1, 1)` in `H²`: for divisors the Hodge conjecture is a theorem,
  and `ρ` is what it counts.
- The curves used: `h = E × {point}`, `v = {point} × E′`, the **graph** `Γ_f = {(x, f(x))}` of a map `f : E → E′`,
  and the diagonal `Δ = Γ_id`.
- At a good prime `p`, the Frobenius numbers `α, ᾱ` of `E` (`α + ᾱ = a_p`, `αᾱ = p`) and `β, β̄` of `E′`. The
  **Rankin–Selberg `L`-function** `L(E ⊗ E′, s)` has the four numbers `α_iβ_j` in its Euler factor at `p`:
  `L(H²(E × E′), s) = ζ(s − 1)²·L(E ⊗ E′, s)`.

**Morphisms.**
- `f ↦ Γ_f`, from `Hom(E, E′)` to `NS(E × E′)`; with `h` and `v` it gives `NS = ℤh ⊕ ℤv ⊕ Hom(E, E′)` (Tate 1966,
  `[source, P]`).
- Reduction modulo `p`: `Hom_k(E, E′) → Hom_{𝔽_p}(Ē, Ē′)` is injective. So Frobenius bounds `Hom` from above.
- The isogeny `φ : 11a3 → 11a1` of degree 5, the quotient by the subgroup generated by `(0, 0)`.
- `[i] : (x, y) ↦ (−x, iy)` on `E_i : y² = x³ − x`, defined over `ℚ(i)`.

**Result** `[script]`.

| Pair | Field | `ρ` | Curves | Gram determinant | Pole of `L(E ⊗ E′, s)` at 2 | Mean of `a_p a′_p/p`, `p < 10⁵` |
|---|---|---|---|---|---|---|
| 11a1 × 37a1 | `ℚ` (and `ℚ̄`) | 2 | `h, v` | `−1` | none | `−0.006` |
| 11a1 × 11a1 | `ℚ` (and `ℚ̄`) | 3 | `h, v, Δ` | 2 | simple | `0.991` |
| 11a3 × 11a1 | `ℚ` (and `ℚ̄`) | 3 | `h, v, Γ_φ` | 10 | simple | the same `a_p` |
| `E_i × E_i` | `ℚ` | 3 | `h, v, Δ` | 2 | simple | `0.998` |
| `E_i × E_i` | `ℚ(i)` | 4 | `h, v, Δ, Γ_i` | `−4` | double | `2.001` (split primes) |

1. **Lower bounds: explicit curves.** `h·v = 1`, `h² = v² = 0`; `Γ_f·h = deg f`, `Γ_f·v = 1`, `Γ_f² = 0`;
   `Γ_f·Γ_g = deg(f − g)` (`[hand]`, classical). So **`det Gram(h, v, Γ_f) = 2·deg f`**: 2 for the diagonal, 10 for
   the 5-isogeny. On `E_i × E_i`, `Δ·Γ_i = deg(1 − i) = 2`: the two fixed points `O` and `(0, 0)` of `[i]` (counted).
   The signs are `(−1)^{ρ−1}`: signature `(1, ρ − 1)`, the Hodge index theorem.
2. **The 5-isogeny, exactly.** By Vélu's formulas the quotient of 11a3 by `⟨(0, 0)⟩` is the equation
   `[0, −1, 1, −10, −20]` of 11a1, with no change of variables.
3. **Upper bounds: Frobenius at two primes.**
   - 11a1 × 37a1 at `p = 3` (`a₃ = −1, −3`): the polynomial of the four numbers `α_iβ_j/p` has no cyclotomic
     factor, so no power of Frobenius has eigenvalue `pⁿ` on `H¹ ⊗ H¹`. `Hom = 0`, even over `ℚ̄`.
   - 11a1: the Frobenius fields are `ℚ(√−11)` at 3 and `ℚ(√−19)` at 5. If `End` had rank 2 it would be both
     fields. So `End = ℤ` over `ℚ̄`.
   - `E_i` over `ℚ`: `ℚ(√−3)` at 3 and `ℚ(i)` at 5, so `End = ℤ` over `ℚ`. Over `ℚ(i)`: `[i]` is there, and the
     field is `ℚ(i)` at every split prime below 200.
4. **The Galois action on the four curves.** Complex conjugation takes `Γ_i` to `Γ_{−i} = 2h + 2v − Γ_i`. It is
   an isometry of the lattice; it fixes `h, v, Δ` and negates `Γ_i − h − v` (of square `−2`). So
   `NS(E_i × E_i) = 1 ⊕ 1 ⊕ 1 ⊕ χ_{−4}` as a Galois module: **three classes over `ℚ`, the fourth over `ℚ(i)`**.
5. **The means.** Over the primes below `10⁵`: `−0.006`, `0.991`, `0.998` and, over the primes `p ≡ 1 (mod 4)`,
   `2.001`, within five standard errors of `0, 1, 1, 2`. For `E_i`, `a_p = 0` at every `p ≡ 3 (mod 4)`.

**What is not proved here.** That the order of the pole is `ρ` is a theorem for these surfaces (Faltings for the
cycles, Rankin and Selberg for the pole; `docs/batches/S51-sources.md` §3). The script checks the two sides separately:
`ρ` exactly, and the pole through its statistical shadow, the mean. The means are not proofs.

**Worked example: `E_i × E_i`.** In the basis `h, v, Δ, Γ_i` the Gram matrix is

`[[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 2], [1, 1, 2, 0]]`, determinant `−4`.

The entry 2 is `Δ·Γ_i`: the points with `P = [i]P`, which are `O` and `(0, 0)`. Change basis to
`h, v, Δ − h − v, Γ_i − h − v`: the matrix becomes `[[0, 1], [1, 0]] ⊕ [[−2, 0], [0, −2]]`. The second block is
`−2` times the norm form `x² + y²` of `ℤ[i]`: the endomorphisms `1` and `i`, with their degrees. Conjugation
negates the last vector. On the other side: `a₅ = ±2`, `a₁₃ = ±6`, `a₁₇ = ±2`, `a₂₉ = ±10`, so `a_p²/p` is
`0.80, 2.77, 0.24, 3.45`: values of `4cos²θ` with `θ` equidistributed, of mean 2; and `a_p = 0` at 3, 7, 11, 19.
Over all primes the mean is `(2 + 0)/2 = 1`.

**Physical analogy.** This is a selection rule. The mean of a product of two characters over a group counts the
pieces the two representations share (Schur orthogonality). `a_p/√p` is the character of the Frobenius class, in
`SU(2)` for a curve without complex multiplication and in a circle group for `E_i` over `ℚ(i)`; the mean of
`a_p a′_p/p` is the number of maps between the two curves' `H¹`. Two unrelated curves do not interfere (0); a curve
with itself gives 1; a curve with a symmetry gives 2. An analogy for the mechanism; the count itself is the theorem.

**Ladder line.** Rungs 0, 1, 2 of the cycle ladder, with the field named at each. Twin on the point ladder: both
ranks are the multiplicity of the trivial representation, in `Hom` here and in `Ext¹` there; the Gram determinant
`2·deg f` is the twin of the regulator (stage 2), and it changes under isogeny while the `L`-function does not,
as `Ω` and `c_p` do on the point side. The eta quotient: 11a3 and 11a1 are `X₁(11)` and `X₀(11)`, and the
determinant `10 = 2·5` carries the 5 of the cuspidal class (stage 1; `[memory]` that the kernel `⟨(0, 0)⟩` is
cuspidal). Landscape: level 11, and the four curves of S43.

## Stage 4(a) (R1, by script): the 2-Selmer group of 11a3 is trivial (26 Nov 2026)

`scripts/numerics/descent_11a.py`, `[script]`, integers and rationals only, 0.1 seconds, asserting (A–G);
`docs/NUMERICS.md`. Named inputs: none. No Lean (CS-R1 says what Lean is missing). Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 4(a)".

**Objects.**
- `E`: the curve 11a3, `y² + y = x³ − x²`, written `Y² = f(X) = X³ − 4X² + 16`. It is 5-isogenous to 11a1 (stage 3).
- `K = ℚ[X]/(f)`, the cubic field generated by a root `θ` of `f`: the field of the points of order 2.
- The **square classes** `K^×/(K^×)²`: numbers of `K` up to squares, a vector space over `𝔽₂`.
- The **2-Selmer group** `Sel₂ ⊂ K^×/(K^×)²`: the classes of square norm that, at every place `v` of `ℚ`, come from
  a point of `E` over the completion `ℚ_v`. It is finite and computable.
- `Ш[2]`: the classes of `Sel₂` that come from no rational point (the 2-torsion of the Tate–Shafarevich group).

**Morphisms.**
- The descent map `μ : E(ℚ)/2E(ℚ) → K^×/(K^×)²`, `P ↦ X(P) − θ`: an injective homomorphism (TauCeti `XSubT.lean`),
  with image in `Sel₂`. So `2^rank·#E(ℚ)[2] ≤ #Sel₂`, and `Sel₂/μ(E(ℚ)) = Ш[2]`.
- The same map over `ℚ₂`: `μ₂ : E(ℚ₂)/2E(ℚ₂) → K₂^×/(K₂^×)²`, `K₂ = ℚ₂(β)`.
- The norm `K^× → ℚ^×`.

**Result** `[script]`.
1. **The field.** `θ = 2β` with `β³ − 2β² + 2 = 0`: discriminant `−44`, Eisenstein at 2, so the integers are `ℤ[β]`
   and `(2) = (β)³`; one real place; class number 1 (Minkowski's bound is below 2). `E(ℚ)[2] = 0`.
2. **Unramified outside 2: 8 classes**, generated by `−1`, `ε = β − 1` (norm `−1`) and `β` (norm `−2`).
3. **Square norm: 2 classes**, `1` and `η = 1 − β`.
4. **Squares in `K₂`.** A unit is a square iff it is a square modulo `β⁷`; there are 64 units and 4 squares modulo
   `β⁷`, so 16 classes of units.
5. **The image of `E(ℚ₂)`: 2 classes.** `f(X)` is a square in `ℚ₂` exactly for `X ≡ 0 (mod 4)`, `X ≡ 5 (mod 8)`
   and `X = u/4^k` with `u ≡ 1 (mod 8)`; over all of them `X − θ` takes two classes, `1` and that of `5 − θ`.
6. **`η` is in neither.** So **`Sel₂(11a3/ℚ) = 1`: `rank E(ℚ) = 0` and `Ш(E/ℚ)[2] = 0`**. The curve 11a1 has the
   same field (root `−14β + 8β²`), and by the isogeny of degree 5 the same rank and the same `Ш[2]`.

| Level of information | Classes left | Bound on the rank |
|---|---|---|
| unramified outside `S = {2}` (TauCeti's theorem, with the class of `−1`) | 8 | `≤ 2` |
| and of square norm | 2 | `≤ 1` |
| and in the image of `E(ℚ₂)` | 1 | `0` |

**What is not proved here.** The steps from the script's facts to the Selmer group are the classical theory:
that `Sel₂` lies in the classes unramified outside `S` (`[Lean, TauCeti]`), the structure of the units outside 2
(Dirichlet), and the reduction of step 5 to residues (`[hand]`, in the script's docstring). The count
`#E(ℚ₂)/2E(ℚ₂) = 2` of Schaefer–Stoll (`[source, P]`) agrees with step 5 and is not used. Nothing here is Lean.

**Worked example: the class of one point.** `X = 5`: `f(5) = 125 − 100 + 16 = 41 ≡ 1 (mod 8)`, a square in `ℚ₂`,
so `(5, √41)` is a point of `E(ℚ₂)`; in the first equation `x = 5/4`, a point that reduces to the origin modulo 2.
Its class is `5 − θ = 5 − 2β`, a unit of `K₂`. Modulo `β⁷` it is `(5, 2, 0)` in the coordinates
`(a mod 8, b mod 4, c mod 4)` of `a + bβ + cβ²`, and it is not among the four squares. The torsion points `X = 0`
and `X = 4` have trivial class, as they must (`−θ = (β²/(β² − β − 1))²` already in `K`). And `η = 1 − β` is
`(1, 3, 0)`: not a square, and not `(5, 2, 0)` times a square.

**Physical analogy.** None claimed. (The descent is a local-to-global obstruction count; the nearest physical
picture is a gauge field that is trivial on every patch but not globally, which is what `Ш` measures.
Recorded here and not in the links file.)

**Ladder line.** Rung 0 of the point ladder: the rank of the bottom rung is now checked from the arithmetic side,
independently of `L(E, 1) ≠ 0`. Twin on the cycle ladder: stage 3's upper bounds by Frobenius, where local
information at two primes cut the rank of `Hom`; here local information at one prime cuts the rank of `Ext¹`. The
eta quotient: 11a3 is `X₁(11)`, the curve whose rational 5-torsion is the kernel of stage 3's isogeny; its points
of order 5 have trivial class, so the cuspidal group is invisible to the 2-descent. Landscape: level 11.

## Stage 4(b) (F2): the Manin input as a statement about the period lattice (26 Nov 2026)

`tau-track/TauTrack/BirchSwinnertonDyer/ManinLattice11.lean`, `[Lean]`, standard axioms only; `lake build` passes. Named inputs: one,
restated (`docs/batches/S51-inputs.md`, 7′). Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 4(b)".

**Objects.**
- The modular curve `X₀(11)` and on it the differential `f(z)dz`, `f = η(z)²η(11z)²`.
- `Λ_f`, the **period lattice** of `f(z)dz`: its integrals over closed paths on `X₀(11)` (S36's `periodLattice11`,
  equal to `ℤ·5I₀ ⊕ ℤ·w`).
- `I₀ = ∫₀^{i∞} f(z)dz = iκ`, `κ > 0`: the integral along the path between the two cusps. That path is not closed.
- `E` (11a1) with its Néron differential `ω`, and `Ω`, the real period: the integral of `|ω|` over `E(ℝ)`.
- The **real period of a lattice** `Λ ⊂ ℂ` (`IsRealPeriod`): the positive number `t ∈ Λ` such that every real point
  of `Λ` is an integer multiple of `t`.

**Morphisms.**
- The modular parametrisation `φ : X₀(11) → E` (here an isomorphism). The **Manin constant** `c` is defined by
  `φ*ω = c·2πi·f(z)dz`; "Manin constant 1" says `c = ±1`, so the period lattice of `E` is `2πi·Λ_f`.
- Multiplication by `2πi`, from `Λ_f` to the lattice `2πi·Λ_f` (`omegaLattice11`): it exchanges the real and the
  imaginary axis.

**Result** `[Lean]`.
1. `isRealPeriod_omegaLattice11`: **the real period of `2πi·Λ_f` is `10πκ`.** The real points of `2πi·Λ_f` are
   `2πi` times the imaginary points of `Λ_f`, which are `ℤ·5I₀` (S36).
2. `Lf_one_eq`: **`L(f, 1) = 2πκ`**.
3. `realPeriod_eq_five_mul_Lf_one`: if `Ω` is the real period of `2πi·Λ_f`, then **`Ω = 5·L(f, 1)`**.
4. `ManinBSDInputs11`: the four inputs with `maninLattice : IsRealPeriod omegaLattice11 Ω_E` in place of the
   equation; `ManinBSDInputs11.toBSDInputs11`; **`birchSwinnertonDyer_11a1_of_lattice`**.
5. `isRealPeriod_omegaLattice11_iff`: the input holds for `t` exactly when `t = 10πκ`.

**What changed, and what did not.** Before, the input was `Ω = 5·L(f, 1)`: the leading-coefficient clause of the
conclusion, under another name. Now the input compares the period of the curve with a period of the modular form,
and the `L`-value and the 5 are proved. Given those proofs the two inputs are equivalent, as they must be: each is
one true equation about `Ω`. The input is weaker than the equality of the two lattices. The rank is still an input (F3), checked by the descent of stage 4(a). Nothing here proves an input.

**Worked example: the numbers.** `L(f, 1) = 0.2538418609` (stage 2), so `κ = L(f, 1)/2π = 0.0404002` and
`10πκ = 1.2692093`, which is `Ω` of 11a1 (stage 2, to `2·10⁻³⁷`). The lattice `2πi·Λ_f` is generated by `10πκ` and
`5πκ + 2πi·Re w`: one real generator `Ω` and one generator over the midpoint `Ω/2`, the shape of the period
lattice of a curve whose real points form one circle (`Δ < 0`). The path from `0` to `i∞` gives `2πi·I₀ = −2πκ`,
one fifth of `−Ω`: five trips from `0` to `i∞` close up.

**Physical analogy.** A winding number. The path from one cusp to the other closes only after five trips, and
`L(f, 1)` is the period of one trip: the value at the centre is a fifth of a full period. An analogy for the
mechanism; the statement is the theorem.

**Ladder line.** Rung 0 of the point ladder: the leading coefficient `1/5`, now with the 5 proved from the
modular symbols. Twin on the cycle ladder: stage 3's determinant `10 = 2·5` for the graph of the 5-isogeny. The
eta quotient: the 5 is the order of the class of `(0) − (∞)`, the divisor `5(0) − 5(∞)` of stage 1's function; the
path between the cusps is a fifth of a closed path because five times that divisor is the divisor of a function.
Landscape: the level-11 form.

## Stage 4(c): TauCeti's `Ш`, the corrected scan, and the grades of the four inputs (26 Nov 2026)

No new Lean and no script: definitions read, the library re-scanned by directory, one source read. Named inputs:
regraded in `docs/batches/S51-inputs.md` (8, 9). `docs/batches/S51-sources.md` §2 (Miller).

**Objects.**
- `H¹(G_K, E(Kˢ))`: classes of twisted forms of `E` (principal homogeneous spaces, curves of genus 1 on which `E`
  acts simply transitively), up to isomorphism. A class is trivial when the curve has a point over `K`.
- `Ш(E/K)` (the Tate–Shafarevich group): the classes that are trivial over every completion of `K`. These are the
  curves with points everywhere locally and none globally.
- `Sel_m(E/K)`: the classes of `H¹(G_K, E[m])` whose image in `H¹(G_K, E)` lies in `Ш`.

**Morphisms.**
- The Kummer map `E(K)/m → Sel_m`, and `Sel_m → Ш[m]`: together the exact sequence
  **`0 → E(K)/mE(K) → Sel_m → Ш[m] → 0`**, the reason a descent bounds the rank and measures `Ш` at once.
- Restriction to a completion, `H¹(G_K, ·) → H¹(G_{K_v}, ·)`.

**Result.**
1. **TauCeti's `sha` is the classical group** `[Lean, TauCeti]` (definition read): the classes of
   `H¹(G_K, E(Kˢ))`, continuous cohomology with discrete coefficients, whose restriction to the completion at every
   place, finite and infinite, vanishes; it does not depend on the embeddings of separable closures
   (`sha_eq_shafarevichTateGroup`). So the `sha` input is a statement about the group the literature means.
2. **The scan, corrected** (table above, "Scan corrected in stage 4(c)"). TauCeti has the exact sequence, the
   comparison of the cohomological and the explicit 2-Selmer groups, isogenies with Vélu's quotient, and rank
   invariance along a map. It has no local image of a descent map at a bad prime or at 2. CS-R1 is corrected: of
   its four missing pieces, the isogeny is there in general form; the local statement at 2 remains the obstacle.
3. **`Ш(11a1/ℚ)` is trivial: `[source, P]`** (Miller, Thm 1.2). The same theorem gives the full formula for every
   curve of rank `≤ 1` and conductor below 5000 outside 11 listed pairs, so for 11a1 and 37a1.
4. **The four inputs of `ManinBSDInputs11`, graded**: modularity (checked at 78 primes; source not read);
   the Manin lattice (to `2·10⁻³⁷`; source for the Manin constant not read); rank 0 (exact script; `[source, P]`);
   `Ш` trivial (`[source, P]`).

**What this means for the claim.** The formula for 11a1 is a theorem of the literature. What S48 and S51 have in
Lean is the implication from four named inputs to TauCeti's statement, with torsion, the Tamagawa number, the
value `L(f, 1) ≠ 0`, `L(f, 1) = 2πκ` and the real period of the lattice proved. The target of three inputs (queue
row 4) was not reached: the rank is not proved in Lean.

**Worked example: the sequence at `m = 2` for 11a3.** Stage 4(a) found `Sel₂ = 1`. The sequence
`0 → E(ℚ)/2E(ℚ) → 1 → Ш[2] → 0` then forces both ends to vanish: `E(ℚ) = 2E(ℚ)`, so the rank is 0 (the group is
`ℤ/5`, and `2` is invertible modulo 5), and `Ш` has no element of order 2. In Miller's proof the prime 2 is
handled the same way, by descents.

**Physical analogy.** As in stage 4(a): a field that is pure gauge on every patch and not globally. `Ш` counts
those, and `Sel_m` is what a finite computation can see of them.

**Ladder line.** Rungs 0 and 1 of the point ladder: the formula is a theorem there (in the literature), and at
rungs 2 and 3 not even the rationality of the analytic order of `Ш` is known. Twin on the cycle ladder: `Ш` is to
points what the Brauer group is to divisors (stage 3's lead on the Artin–Tate formula, for stage 5). The eta
quotient: 5 is the one prime where Miller needs Mazur's Eisenstein ideal for 11a, because `E[5]` contains the
rational point of order 5 that the eta quotient's divisor produces. Landscape: level 11.

## Stage 5(a) (T1): the Hodge classes of `E × E′` are `ℤ² ⊕ Hom(E, E′)` (26 Nov 2026)

`tau-track/TauTrack/HodgeOnPowers/ProductPicard.lean`, `[Lean]`, standard axioms only; `lake build` passes. Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 5(a)".

**Search first.** Directories listed before writing: TauCeti `Geometry/Hodge/` (all of it), ours `S42/`, `S43/`,
`S47/`, `S48/`. Found and used: S42's `k3HodgeStructure Ω` (a TauCeti `HodgeStructure` of weight 2 on `Λ²ℤ⁴` for
any `Ω` with `Ω ∧ Ω = 0`, `Ω ∧ Ω̄ ≠ 0`) and `mem_hodgeClasses_k3` (its Hodge classes are `Ω^⊥`); S43's `pluckerZ`
and the classes of the fibres. Found and not used: TauCeti `WeightOne/EllipticEndomorphisms.lean` (the rational
endomorphisms of `E_τ`: `ℚ`, or `ℚ(τ)` when `τ` is quadratic), for 5(b); `InternalHom/` (morphisms of Hodge
structures are the `(0,0)`-classes of the internal Hom). No library has `Λ²` of a Hodge structure, a Néron–Severi
group or a Picard number (0(a), unchanged).

**Objects.**
- `E = ℂ/(ℤ + τℤ)`, `E′ = ℂ/(ℤ + τ′ℤ)`, for any `τ, τ′` off the real line.
- `H₁(E × E′, ℤ) = ℤ⁴`, basis `e₁, e₃` for `E` (`e₁ ↔ −τ`, `e₃ ↔ 1`) and `e₂, e₄` for `E′`. At `τ = τ′ = i` these are
  S43's coordinates.
- `H₂ = Λ²ℤ⁴ = ℤ⁶`: classes of real 2-tori, with Plücker coordinates `x₁₂, x₁₃, x₁₄, x₃₄, x₂₄, x₂₃`. A plane
  spanned by `u, v` has class `u ∧ v`.
- The Hodge structure on `H₂`: its `(2,0)`-line is spanned by `Ω = (e₁ + τ̄e₃) ∧ (e₂ + τ̄′e₄)`, the wedge of the
  two eigenvectors of the complex structure. A **Hodge class** is an integral class orthogonal to `Ω` for the
  wedge pairing (type `(1,1)`). By Lefschetz these are the classes of divisors; their rank is the Picard number
  `ρ`.
- `Hom(E, E′)`: the complex numbers `α` with `α·(ℤ + τℤ) ⊂ ℤ + τ′ℤ`, as integers `(a, b, c, d)` with
  `α = a + bτ′` and `ατ = c + dτ′`. Its degree is `ad − bc`.

**Morphisms.**
- `α ↦ Γ_α`, the graph `{(z, αz)}`: the plane spanned by `e₁ + de₂ − ce₄` and `e₃ − be₂ + ae₄`.
- `α ↦ D_α = Γ_α − [E × 0] − deg α·[0 × E′]`, which is **linear** in `α`.
- `x ↦ (x₁₃, x₂₄, α)`, from Hodge classes to `ℤ × ℤ × Hom(E, E′)`: the isomorphism of the theorem.

**Result** `[Lean]`.
1. `mem_hodgeClasses_prod`: `x` is a Hodge class iff **`ττ′x₁₂ − τx₁₄ + τ′x₂₃ + x₃₄ = 0`**. The coordinates `x₁₃`,
   `x₂₄` (the two fibres) are free.
2. `reducedGraph_mem_iff`: **`D_α` is a Hodge class exactly when `α` is a homomorphism**: the equation of 1 is the
   equation `(a + bτ′)τ = c + dτ′`.
3. `hodgeClassesProdEquiv`: the Hodge classes are **`ℤ[E × 0] ⊕ ℤ[0 × E′] ⊕ Hom(E, E′)`**.
4. `finrank_hodgeClasses_prod`: **`ρ(E × E′) = 2 + rank Hom(E, E′)`**; `finrank_hodgeClasses_prod_le`:
   `2 ≤ ρ ≤ 4`.
5. `integralHodgeConjectureFor_prod`: **the classes of `E × 0`, `0 × E′` and the graphs span the Hodge classes
   over `ℤ`**, for every `τ, τ′`. S43's `span_fourCurves_eq_hodgeClasses_hodgeI` is the case `τ = τ′ = i`
   (`omegaProd_I`: the same `Ω`).
6. The ladder, with `τ = ti`, `τ′ = si`:

   | Pair | `Hom` | `ρ` | Lean |
   |---|---|---|---|
   | `E_i × E_{√2 i}` | 0 | 2 | `finrank_hodgeClasses_two` |
   | `E × E`, `E = E_{ti}`, `t² = √2` | `ℤ` | 3 | `finrank_hodgeClasses_three` |
   | `E × E′`, `E′ = E_{5ti}` | `ℤ·5`, of degree 5 | 3 | `homLattice_five`, `degree_five`, `finrank_hodgeClasses_fiveIsogeny` |
   | `E_i × E_i` | `ℤ[i]` | 4 | `finrank_hodgeClasses_four` |

**What is not proved here.** As in S43, "the class of the graph" is the Plücker vector of a plane in `ℤ⁴`
(`graphClass_eq_pluckerZ`); that such planes are the complex subtori, and that Hodge classes of degree 2 are
classes of divisors, is the classical theory (Appell–Humbert, Lefschetz), not formalised here. The curves of the
point ladder have no explicit `τ`, so the Lean ladder is on pairs with the same `Hom` ranks; stage 3's script has
the ranks for 11a1 × 37a1, 11a1 × 11a1 and 11a3 × 11a1 themselves. The intersection form and the Gram
determinants are 5(b).

**Worked example: the graph of `i` on `E_i × E_i`.** `α = i`: `α·1 = i = 0 + 1·τ′`, so `(a, b) = (0, 1)`;
`α·τ = −1 = −1 + 0·τ′`, so `(c, d) = (−1, 0)`. The condition `(a + bτ′)τ = c + dτ′` reads `i·i = −1`. The degree
is `ad − bc = 0 − (1)(−1) = 1`. `D_i = −b e₁₂ + a e₁₄ + d e₂₃ + c e₃₄ = −e₁₂ − e₃₄`, and
`Γ_i = e₁₃ + e₂₄ − e₁₂ − e₃₄`, which is S43's `classGraphI`. For the 5-isogeny: `α = 5` takes `1` to `5` and
`τ = ti` to `5ti = τ′`, so `(a, b, c, d) = (5, 0, 0, 1)`, of degree 5; the number `α = 1` is not a map, because
`τ = τ′/5` is not in the lattice `ℤ + τ′ℤ`.

**Physical analogy.** The split (25 Nov 2026): the diagonal blocks of `Λ²(H₁(E) ⊕ H₁(E′))` are
the two fibres, always there; the cross block `H₁(E) ⊗ H₁(E′)` is where the Hodge classes beyond them live, and
they are the maps between the two curves. Two systems that do not talk have only their own conserved classes;
each symmetry relating them adds one. An analogy for the bookkeeping; the statement is the theorem.

**Ladder line.** Rungs 0, 1, 2 of the cycle ladder in Lean: `ρ = 2, 3, 4` is `rank Hom = 0, 1, 2`. Twin on the
point ladder: `rank E(ℚ)` is the rank of `Ext¹`, here the rank of `Hom`; both are lattices of maps, and stage
2's saturation is the twin of the integral statement 5. The eta quotient: the 5-isogeny row is the shape of
11a3 → 11a1 (stage 3: determinant `10 = 2·5`, for 5(b)). Landscape: the four curves of S43 are the top rung.

## Stage 5(b) (T1): the intersection form is `U ⊕ (Hom, −2·deg)`; the Gram determinants (26 Nov 2026)

`tau-track/TauTrack/HodgeOnPowers/ProductIntersection.lean`, `[Lean]`, standard axioms only; `lake build` passes. Named
inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 5(b)".

**Search first.** Used: S43's `wedgeZ` (the integral wedge pairing on `Λ²ℤ⁴`), stage 5(a)'s classes. Compared:
S47 `CyclesOnTori/Intersections.lean` has `Γ_φ·Γ_ψ = deg(φ − ψ)`, the four curves' Gram matrix and `U ⊕ End(−2)` on
`E_i × E_i`, in the real exterior algebra; the determinant `−4` was `[script]` there. Here the same statements
are on the integral lattice and for every pair `E, E′`.

**Objects.**
- The **intersection number** `x·y` of two classes of `H₂ = Λ²ℤ⁴`: the coefficient of `x ∧ y` in `Λ⁴ℤ⁴ = ℤ`, read
  against the orientation `e₁ ∧ e₃ ∧ e₂ ∧ e₄` that the complex structure gives. For two curves on the surface it
  counts their common points.
- The **Gram matrix** of classes `c₁, …, c_n`: the matrix of the numbers `c_i·c_j`. Its determinant is the
  discriminant of the lattice they span, when they are a basis.
- `B(α, β) = deg(α + β) − deg α − deg β`, the bilinear form of which the degree is the quadratic form.
- A **hyperbolic plane** `U`: the lattice `ℤ² ` with Gram matrix `[[0, 1], [1, 0]]`.

**Morphisms.**
- `(p, q, α) ↦ p[E × 0] + q[0 × E′] + D_α`, stage 5(a)'s isomorphism, now an isometry onto its image.
- `α ↦ |α|²`: the degree, up to the ratio of the areas of the two lattices.

**Result** `[Lean]`.
1. `inter_decomp`: **`(p, q, α)·(p′, q′, β) = pq′ + qp′ − B(α, β)`**. The lattice of Hodge classes is
   `U ⊕ (Hom(E, E′), −2·deg)`: `D_α² = −2·deg α` (`inter_reducedGraph_self`).
2. `inter_graphClass`: **`Γ_α·Γ_β = deg(α − β)`**; `(E × 0)·Γ_α = deg α`; `(0 × E′)·Γ_α = 1`; `Γ_α² = 0`.
3. `degree_mul_im`: **`deg α·Im τ′ = |α|²·Im τ`**; `degree_pos`: a non-zero homomorphism has positive degree. So
   `D_α² < 0` (`inter_reducedGraph_self_neg`): the form is negative definite on `Hom`, and the signature is
   `(1, ρ − 1)`. This is the Hodge index theorem on `E × E′`.
4. The Gram determinants of the ladder:

   | `ρ` | Classes | Determinant | Lean |
   |---|---|---|---|
   | 2 | `E × 0`, `0 × E′` | `−1` | `det_gram_fibres` |
   | 3 | and the graph of `α` | `2·deg α` | `det_gram_graph` |
   | 3 | the diagonal | 2 | `det_gram_diag` |
   | 3 | the 5-isogeny | 10 | `det_gram_five` |
   | 4 | S43's four curves on `E_i × E_i` | `−4` | `gram_fourCurves`, `det_gram_fourCurves` |

   The signs are `(−1)^{ρ−1}`. These are stage 3's numbers (`−1, 2, 10, 2, −4`), there by script for the curves
   of level 11 and for `E_i`.

**What is not proved here.** That the intersection number of two curves is this wedge is the classical fact
(Poincaré duality on a torus); the Lean statements are about the lattice. The determinant is a discriminant only
for a basis: at `ρ = 3` the graph of a generator `α₀` of `Hom` with the fibres is a basis by 5(a), so the
discriminant is `2·deg α₀`.

**Worked example: the 5-isogenous pair.** `α = 5`, `(a, b, c, d) = (5, 0, 0, 1)`. `D_α = 5e₁₄ + e₂₃`, and
`Γ_α = e₁₃ + 5e₂₄ + 5e₁₄ + e₂₃`. Then `(E × 0)·Γ = 5`, `(0 × E′)·Γ = 1`,
`Γ² = 2·(1·5) − 2·(5·1) = 0`, and `D² = −2·(5·1) = −10`. The Gram matrix of the three curves is
`[[0, 1, 5], [1, 0, 1], [5, 1, 0]]`, of determinant `5 + 5 = 10`. In the basis `E × 0, 0 × E′, D` it is
`[[0, 1, 0], [1, 0, 0], [0, 0, −10]]`: a hyperbolic plane and one vector of square `−10`.

**Physical analogy.** A Lorentzian lattice: one time-like direction (the class `[E × 0] + [0 × E′]`, of square 2)
and `ρ − 1` space-like ones. The curves of genus 1 on the surface, fibres and graphs alike, are null vectors
(`Γ² = 0`), and `Γ_α·Γ_β = deg(α − β)` is the pairing of two null vectors. Recorded in the unpublished notes on physical parallels
A17.

**Ladder line.** Rungs 0, 1, 2 of the cycle ladder, with their discriminants. Twin on the point ladder: the
regulator `det⟨P_i, P_j⟩` of stage 2 is positive because the height is a positive definite form, and this
determinant has sign `(−1)^{ρ−1}` because minus the degree is negative definite: both ladders carry a volume
whose sign is forced by the positivity of a degree. The eta quotient: `10 = 2·5`, the 5 of the isogeny whose
kernel is the cuspidal group at level 11. Landscape: the four curves of S43, now with their determinant in Lean.

## Stage 5(c) (T1): `ρ(E × E) = 4` iff `τ` is quadratic; three classes are real (26 Nov 2026)

`tau-track/TauTrack/HodgeOnPowers/ProductEndomorphisms.lean`, `[Lean]`, standard axioms only; `lake build` passes. Named
inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 5(c)".

**Search first.** TauCeti `Geometry/Hodge/WeightOne/EllipticEndomorphisms.lean`: `ellipticHodgeEndomorphisms τ`,
the `ℚ`-algebra of the `α` that preserve `ℚ + ℚτ`; it is `ℚ` without a rational quadratic relation and `ℚ(τ)` with
one. That is the rational statement, as a subalgebra of `ℂ`. Not there: the integral lattice `End(E)`, its rank,
the Picard number, conjugation. So the rank statements are proved here on our lattice, with a bridge lemma to
TauCeti's algebra.

**Objects.**
- `End(E) = Hom(E, E)`, for `E = ℂ/(ℤ + τℤ)`: the `(a, b, c, d)` with `bτ² + (a − d)τ − c = 0`.
- `τ` is **quadratic** if `Aτ² + Bτ + C = 0` for integers with `A ≠ 0`. Then `E` has **complex multiplication**:
  endomorphisms that are not integers.
- **Complex conjugation** on `E_{ti}`: the lattice `ℤ + tiℤ` is stable under `z ↦ z̄`, so conjugation is a map of the
  curve to itself (the curve is defined over `ℝ`). On `H₁` it sends `e₁ ↦ −e₁`, `e₃ ↦ e₃`.

**Morphisms.**
- `α ↦ ᾱ` on `Hom(E_{ti}, E_{si})`: `(a, b, c, d) ↦ (a, −b, −c, d)`.
- `conjClass` on `Λ²ℤ⁴`: the signs of `e₁₂` and `e₃₄` change. This is **minus** the push-forward by conjugation.
  Conjugation reverses the orientation of every complex curve, so the push-forward sends the class of a real
  curve to its negative; classes of divisors live in `H²(1)`, and the twist `ℤ(1) = 2πi·ℤ` contributes the other
  sign.

**Result** `[Lean]`.
1. `finrank_homLattice_self_of_not_isQuadratic`, `finrank_homLattice_self_of_isQuadratic`: **`End(E)` has rank 1
   if `τ` is not quadratic, and rank 2 if it is.**
2. `finrank_hodgeClasses_self_eq_four_iff`: **`ρ(E × E) = 4` iff `τ` is quadratic**;
   `finrank_hodgeClasses_self`: `ρ(E × E)` is 3 or 4.
3. `det_gram_quadratic`: for `Aτ² + Bτ + C = 0`, the two fibres with `D_1` and `D_{Aτ}` have Gram determinant
   **`B² − 4AC`**, the discriminant of the equation.
4. `mem_ellipticHodgeEndomorphisms_of_mem_homLattice`: our lattice lies in TauCeti's algebra.
5. `conjClass`: an involution (`conjClass_conjClass`), an isometry (`inter_conjClass`), **`Γ_α ↦ Γ_ᾱ`**
   (`conjClass_graphClass`), and it preserves the Hodge classes of `E_{ti} × E_{si}`
   (`conjClass_mem_hodgeClasses`).
6. On `E_i × E_i`: `conjClass_classGraphI`, **`Γ_i ↦ 2[E × 0] + 2[0 × E] − Γ_i`**; `finrank_fixedHodge`,
   `fixedHodge_eq_span`: **the Hodge classes fixed by conjugation have rank 3, spanned by the two fibres and the
   diagonal.**

**What is not proved here.** That `ℤ·1 ⊕ ℤ·Aτ` is all of `End(E)` when `gcd(A, B, C) = 1`, so that `B² − 4AC` is the
discriminant of the whole lattice (true, classical; at `τ = i` it is `−4`, and 5(a) has `End = ℤ[i]` exactly).
That the action of the Galois group of `ℚ(i)/ℚ` on classes of divisors is this involution: the Lean statement is
about the real structure of the torus. Stage 3 asserted the same numbers by script.

**Worked example: `τ = i` and `τ = i√2`.** `τ = i`: `τ² + 1 = 0`, so `(A, B, C) = (1, 0, 1)`, the extra
endomorphism is `Aτ = i`, the vector `(0, 1, −1, 0)`, and the determinant is `0 − 4 = −4`. `τ = i√2`: `τ² + 2 = 0`,
`(A, B, C) = (1, 0, 2)`, the endomorphism is `i√2 = (0, 1, −2, 0)` of degree 2, and the determinant is `−8`: the
discriminant of `ℤ[√−2]`. For conjugation on `E_i × E_i`: `Γ_i = e₁₃ + e₂₄ − e₁₂ − e₃₄` goes to
`e₁₃ + e₂₄ + e₁₂ + e₃₄`, the graph of `−i`, and `Γ_i + Γ_{−i} = 2e₁₃ + 2e₂₄`.

**Physical analogy.** A symmetry that appears only at special points of a parameter space: at a generic `τ` the
torus has only the symmetry `z ↦ −z`, and at the quadratic `τ` it gains extra ones, each adding a conserved class.
In the language of the physics links: enhanced symmetry at special points of a moduli space.

**Ladder line.** Rungs 1 and 2 of the cycle ladder are separated exactly: `ρ = 3` off the quadratic points, `4` on
them. Twin on the point ladder: nothing comparable is known there, no description of the curves where the rank
jumps; the cycle ladder's top rung is a countable, explicit set. The field of definition (three classes over
`ℝ`, the fourth after adjoining `i`) is the twin of the field of definition of points: the Heegner points of S48
are defined over the same kind of field. The eta quotient does not enter. Landscape: the four curves of S43.

## Stage 5(d) (T1): the leading coefficient at the pole, for `E × E` over `𝔽_p` (26 Nov 2026)

`scripts/numerics/artin_tate_products.py`, `[script]`, integers and rationals, under a second, asserting (A–E);
`docs/NUMERICS.md`. Named inputs: none. No Lean. Sources: `docs/batches/S51-sources.md` §6, filed with stage 6: the formula
is Tate's conjecture (C) (1966), a theorem for products of two curves (Tate 1966; Milne 1968, 1975), `[source, P]`;
the two formulas for `#Br` below are Milne's corollary (1968), `[source, P]`, except the supersingular row
(11a1 at `p = 19`), which is our reading (`[hand]`). The script also has the non-isogenous case:
`#Br(E_i × 11a1) = (a − a′)² = 1, 9, 4, 4, 16` at `p = 3, 5, 7, 13, 17`.

**Objects.**
- `E` over `𝔽_p`, with `a = a_p(E)` and Frobenius `π` (`π² − aπ + p = 0`); `X = E × E`, a surface over `𝔽_p`.
- The **zeta function** of `X`, built from the numbers of points of `X` over the fields `𝔽_{p^k}`; `P₂(X, T)`, its
  factor from `H²`: the polynomial whose roots are the inverses of the eigenvalues of Frobenius on `H²`.
- `NS(X)`: the divisor classes defined over `𝔽_p`, with the intersection form; `ρ(X)` its rank.
- The **Brauer group** `Br(X)`: a finite group (here) attached to the surface, the obstruction classes that no
  divisor explains. It is to divisors what `Ш` is to points.
- `End_{𝔽_p}(E)`: the endomorphisms defined over `𝔽_p`, an order in the quadratic field `ℚ(π)` that contains
  `ℤ[π]`; `n` is its index over `ℤ[π]`.

**Morphisms.**
- Frobenius `π`, an endomorphism that every curve over a finite field has: over `𝔽_p` every `E × E` is on the top
  rung, `ρ = 4`.
- The descent from surfaces to curves over function fields: `X = E × E → E` (the first projection) has generic
  fibre the constant curve `E` over `K = 𝔽_p(E)`, whose points are the maps `E → E`.

**Result** `[script]`.
1. `P₂(X, T) = (1 − pT)⁴·(1 − (a² − 2p)T + p²T²)`, checked through the trace formula for `k ≤ 4` and a direct count
   over `𝔽_{p²}`.
2. **The pole has order exactly 4, and the leading coefficient is `(4p − a²)/p`.**
3. The index `n = [End : ℤ[π]]` by the torsion test, and `4p − a² = n²·|disc End|`:

   | Curve | `p` | `a` | `4p − a²` | `n` | `\|disc End\|` | `#Br = n²` |
   |---|---|---|---|---|---|---|
   | `E_i` | 5 | `−2` | 16 | 2 | 4 | 4 |
   | `E_i` | 13 | 6 | 16 | 2 | 4 | 4 |
   | `E_i` | 17 | 2 | 64 | 4 | 4 | 16 |
   | `E_i` | 29 | `−10` | 16 | 2 | 4 | 4 |
   | `E_i` | 37 | `−2` | 144 | 6 | 4 | 36 |
   | 11a1 | 3 | `−1` | 11 | 1 | 11 | 1 |
   | 11a1 | 13 | 4 | 36 | 1 | 36 | 1 |
   | 11a1 | 17 | `−2` | 64 | 1 | 64 | 1 |
   | 11a1 | 19 | 0 | 76 | 1 | 76 | 1 |

   (also 11a1 at 5, 7, 23: `n = 1`.)
4. With stage 5's lattice (`NS = U ⊕ (End, −2·deg)`, of discriminant `−|disc End|`) the Artin–Tate formula
   `leading coefficient = #Br·|disc NS|/p` reads **`#Br(E × E) = [End_{𝔽_p}(E) : ℤ[π]]²`**.

**The same statement on the point ladder.** The curve `E` over the function field `K = 𝔽_p(E)` has
`E(K) = E(𝔽_p) ⊕ End(E)`: **rank 2**, with the independent points `1` and `(π − m)/n`. Its `L`-function vanishes to
order 2 at the centre (the factor `(1 − p^{1−s})²` that the two fibres do not account for), its regulator is the
discriminant of the degree form on `End`, and its `Ш` is `Br(E × E)`. So over a function field the rank-2 rung is
a theorem, the two points are explicit, and they are cycles. (`[source, P]`: Milne 1968, Theorem 3: for a constant
abelian variety the points modulo torsion are `Hom`, the height pairing is the trace form, `Ш` is finite and the
formula holds; Tate's Theorem 3.1 identifies `Br(X)` with `Ш` when there is a section.)

**What is not proved here.** The Artin–Tate formula itself (a theorem for these surfaces, by the sources). The
script does not compute a Brauer group; it computes the two sides of `4p − a² = n²·|disc End|`, and the formula
turns that into the order of `Br`. The identification of `NS(X)` over `𝔽_p` with `U ⊕ End` is stage 5's lattice
statement with `End` taken over `𝔽_p`.

**Worked example: `E_i` at `p = 17`.** `#E(𝔽₁₇) = 16`, so `a = 2`; `π = 1 + 4i`. The leading coefficient is
`(68 − 4)/17 = 64/17`. All 16 points of order dividing 4 are rational (`E(𝔽₁₇) ≅ (ℤ/4)²`), so `(π − 1)/4 = i` is
an endomorphism and `n = 4`: `ℤ[π] = ℤ[4i]` has index 4 in `ℤ[i]`. Then `64 = 4²·4` and `#Br = 16`. At `p = 5`:
`π = −1 + 2i`, `n = 2`, `16 = 2²·4`, `#Br = 4`.

**Physical analogy.** None beyond stage 4's: `Br`, like `Ш`, counts what is trivial everywhere locally and not
globally.

**Ladder line.** The top rung of the cycle ladder, with its leading coefficient. Twin on the point ladder: this
is the twin, exactly: pole of order `ρ` and leading coefficient `#Br·|disc NS|/p` against zero of order `r` and
leading coefficient `#Ш·R·…`; over `𝔽_p(E)` they are one formula, and the rank is 2. Over `ℚ` the two sides are
far apart: rank 2 has no construction (CS-R2). The eta quotient does not enter. Landscape: `E_i`, and the
reductions of the level-11 curve.

## Stage 6 (E2, E3): `(η(τ)/η(Nτ))^{r_N}` is a function on `X₀(N)`, with divisor `n_p((0) − (∞))` at a prime (26 Nov 2026)

`tau-track/TauTrack/EtaQuotients/RootFunction.lean`, `[Lean]`, standard axioms only; `lake build` passes. Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 6".

**Search first.** TauCeti `NumberTheory/ModularForms/DedekindEta/` listed in full (`Basic`, `DedekindSum`,
`Kronecker`, `Nebentypus`, `Power`, `Quotient`, `ScaledTransformation`, `Transformation`; 2851 lines). Used:
`etaQuotient`, `etaQuotient_slash_eq_smul` (the criterion), `etaQuotientOrder`, `orderAtInfty_etaQuotient_slash`,
`etaQuotient_ne_zero`, and `sq_intCast_kroneckerSym_eq_one` from its Kronecker symbol. Nothing to build: the
stage is the specialisation to two divisors.

**Objects.**
- `Γ₀(N)`: the matrices of `SL(2, ℤ)` with lower left entry divisible by `N`. The quotient of the upper half-plane
  by it, with its cusps added, is the modular curve `X₀(N)`. For a prime `p` it has two cusps, `∞` and `0`.
- An **eta quotient**: `∏_{δ ∣ N} η(δτ)^{r_δ}`, for integers `r_δ`.
- `u_N = (η(τ)/η(Nτ))^{r_N}`, the eta quotient with exponents `r_N` at `δ = 1` and `−r_N` at `δ = N`;
  `r_N = 24/gcd(N − 1, 12)` and `n_N = (N − 1)/gcd(N − 1, 12)` (stage 1).
- The **order** of a function at a cusp: the exponent of the leading term in the local parameter there. At `∞`
  the parameter is `q = e(τ)`; at the cusp 0 of `Γ₀(N)`, of width `N`, it is `e(τ/N)` after moving 0 to `∞` by `S`.
- The **divisor** of a function on a curve: its zeros minus its poles, with multiplicities.

**Morphisms.**
- `τ ↦ γτ` for `γ ∈ Γ₀(N)`: a function on `X₀(N)` is one unchanged by these.
- `S : τ ↦ −1/τ`, which exchanges the cusps `∞` and 0.

**Result** `[Lean]`.
1. `etaQuotient_rootExponents_smul`: for even `r` with `24 ∣ r(N − 1)`, **`(η(τ)/η(Nτ))^r` is invariant under
   `Γ₀(N)`**. In the criterion the weight is 0, the two congruences are `24 ∣ r(1 − N)` and `24 ∣ r(N − 1)`, and
   the character is `(N/d)^{−r}`, which is 1 because `r` is even and `d` is prime to `N`.
2. `etaRoot_smul`: **`u_N` is invariant under `Γ₀(N)`, for every `N > 1`**; `discriminantQuot_smul`: so is
   `Δ(τ)/Δ(Nτ)` (`r = 24`).
3. `etaQuotient_rootExponents_ne_zero`: no zero and no pole on the upper half-plane.
4. `orderAtInfty_etaRoot`: **the order at `∞` is `−n_N`.** `orderAtInfty_etaRoot_S` with
   `natCast_mul_etaQuotientOrder_etaRoot_one`: **at the cusp 0 the order is `n_N`** (it is `n_N/N` in `e(τ)`, and
   the width is `N`).
5. So at a prime `p`: **`u_p` is a function on `X₀(p)` with divisor `n_p·((0) − (∞))`**: 5, 11, 3, 97, 423 at
   11, 23, 37, 389, 5077.
6. `etaQuotient_rootExponents_eleven`, `etaQuot11_smul_of_criterion`: at `N = 11`, `r = 12` this is S48's `u`, and
   S48's invariance is an instance.

**What is not proved here.** That `N` times the order in `e(τ)` is the order in the local parameter at the cusp 0
is stated as an interpretation (as in TauCeti; no statement about `e(τ/N)` is formalised). That `X₀(p)` has
exactly the two cusps, and the word "divisor", are the classical reading of items 3 and 4. That the class of
`(0) − (∞)` has order exactly `n_p` (Ogg) is not proved: only that `n_p` kills it.

**Worked example: `p = 37` and `p = 23`.** `p = 37`: `r = 2`, and `24 ∣ 2·36 = 72`. `u = (η(τ)/η(37τ))²`. At `∞`:
`2·(1 − 37)/24 = −3`. At 0: `2·36/(24·37) = 3/37` in `e(τ)`, times the width 37: 3. Divisor `3(0) − 3(∞)`.
`p = 23`: `r = 12` (`gcd(22, 12) = 2`), `12·22/24 = 11`: divisor `11(0) − 11(∞)`. The exponent 2 would give
`2·22/24`, not an integer; and `r = 1` at 37 gives order `−3/2`. A non-example for the evenness: `N = 73`
is prime and `≡ 1 (mod 24)`, so `η(τ)/η(73τ)` has the integral order `−3` at `∞`; but for odd `r` the character
`(N/d)^{−r} = (N/d)` is not trivial, and this quotient is not a function on `X₀(73)`. Its square is
(`r₇₃ = 2`).

**Physical analogy.** Modular invariance of a partition function. The two congruences `24 ∣ Σδr_δ` and
`24 ∣ Σ(N/δ)r_δ` are invariance under `τ ↦ τ + 1` at the two cusps (level matching, stage 1), and the evenness
of `r` removes a sign. An analogy, as in stage 1.

**Ladder line.** The eta quotient at every rung of the point ladder: a function whose divisor is `n_p` times
the difference of the two cusps, so the cusps differ by a torsion class in the Jacobian of `X₀(p)`. At 11 this
torsion is the whole of `E(ℚ)` (order 5). At 37, 389, 5077 the ladder's curves have no torsion (stage 2), so the
class of order dividing 3, 97, 423 lives elsewhere in the Jacobian (stage 7). Twin on the cycle ladder: a
function with prescribed divisor is a rational equivalence between cycles of dimension 0; torsion in cycles
modulo rational equivalence is the cycle-side name for what the eta quotient exhibits. Landscape: the level-11
function `u` of S48, now one of a family.

## Stage 7 (E4): the Eisenstein split at 11, 23, 37, 389, and `L(E, 1)/Ω` as a rational number (26 Nov 2026)

`scripts/numerics/eisenstein_split.py`, `[script]`, exact (integers and rationals; mpmath only for the cross-checks
F and G), 13 seconds, asserting (A–I); `docs/NUMERICS.md`. Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`,
"S51 stage 7". Sources: `docs/batches/S51-sources.md` §7 (all `[memory]`; nothing was read in this stage).

**Search first.** `scripts/numerics/` listed. S48's `x0_23_exact.py` has Manin symbols at the fixed level 23 (the
relations, `int_kernel`, Merel's matrices, the boundary), and `level11_manin.py`, `level11_symbols.py` at 11; this
script takes the level as a parameter and uses the same method. The Lean side is TauCeti
`ModularForms/ModularSymbols/` and our `Manin/LevelN.lean` (stage 0(a)); nothing new in Lean in this stage.
TauCeti's `DedekindEta/DedekindSum` and `etaMultiplier_of_c_pos` have the multiplier of `η` by Dedekind sums.

**Objects.**
- A **Manin symbol** of level `N`: a point `x = (c : d)` of `P¹(𝔽_N)`; there are `N + 1`. It stands for the path
  `{g·0, g·∞}` in the upper half-plane, `g ∈ SL(2, ℤ)` any matrix with bottom row `(c, d)` modulo `N`; on `X₀(N)`
  the path depends only on `x`. The symbol `∞ = (0 : 1)` is the path from 0 to `i∞`, the symbol `0 = (1 : 0)` its
  reverse; the other `N − 1` symbols are **closed** paths on `X₀(N)` (both ends at the cusp 0).
- `M*`: the integer functions `v` on the symbols with `v(x) + v(xS) = 0` and `v(x) + v(xR) + v(xR²) = 0` (`S`, `R`
  of order 2 and 3). By Manin's theorem it is the dual of the homology of `X₀(N)` relative to the cusps. Its rank
  is `2g + 1`.
- `δ ∈ M*`, the **boundary**: `δ(∞) = 1`, `δ(0) = −1`, and 0 on the closed symbols. `M*/ℤδ = H¹(X₀(N), ℤ)`.
- The **Eisenstein functional** `c`: the projection of `M* ⊗ ℚ` onto `ℚδ` that commutes with the Hecke operators.
  Read in homology it is the Eisenstein vector `e`: `T_q e = (q + 1)e`, with boundary 1.
- For an elliptic curve `E` of conductor `N`: `φ⁺`, `φ⁻`, the primitive vectors of `M*` with `T₂φ = a₂(E)φ` and
  `ιφ = ±φ`. `φ⁺(x)` is the real part of the period of `E` along the path `x`, in a unit; `φ⁻(x)` the imaginary
  part.
- `Φ_N : Γ₀(N) → ℤ`, the **Dedekind–Rademacher homomorphism** of the eta quotient `u_N` of stage 6:
  `log u_N(γτ) − log u_N(τ) = 2πi·Φ_N(γ)`, for the continuous logarithm on the upper half-plane.
- The **discrete logarithm** `log : 𝔽_N^× → ℤ/n_N`, for a fixed generator.

**Morphisms.**
- The Hecke operators on `M*` by Merel's matrices, `(T_q v)(x) = Σ_m v(x·m)`; and `(ιv)(x) = v(−x)`, the
  reflection `τ ↦ −τ̄`. They commute, and `T_q δ = (q + 1)δ`.
- From a homomorphism `ψ : Γ₀(N) → ℤ/n` that kills the parabolic elements to a function on the closed symbols:
  `v(x) = ψ(γ_x)`, where `γ_x ∈ Γ₀(N)` carries the start of the path `x` to its end.
- Reduction modulo `n_N`.

**Result** `[script]`.
1. (A, B) The rank of `M*` is `3, 5, 5, 65`. The characteristic polynomial of `T₂` on `H¹` is `P²`, with
   `P = x + 2` at 11; `x² + x − 1` at 23; `x(x + 2)` at 37 (the curves 37b1 and 37a1); of degree 32 at 389, where
   `x + 2` (the curve 389a1) divides it exactly once.
2. (C) **The Eisenstein functional has denominator exactly `n_N`: 5, 11, 3, 97.** Also `c∘T₃ = 4c`. The projection
   of the path from 0 to `i∞` to the homology of the closed curve is `{0, ∞} − e`, so `n_N` is the least multiple
   of it that is an integral cycle: the order of the class of `(0) − (∞)` in the Jacobian. (This reading is
   `[hand]`; the number is Ogg's.)
3. (D) **The Eisenstein congruence at every rung.** `P(3) = det(3 − T₂)` on `S₂(Γ₀(N))` is
   `5, 11, 15, 1135540588000`, divisible by `n_N`. The factor of a curve is `3 − a₂(E)`: 5 at 11a1 and 3 at 37b1,
   divisible by `n_N` (the Eisenstein curves); 5 at 37a1 and at 389a1, prime to 3 and to 97. At 389,
   `P(3) = 5·227108117600`, and 97 divides the second factor. **The rungs of positive rank are off the Eisenstein
   part**, as Mazur's theorem requires (the Eisenstein quotient has finite Mordell–Weil group,
   `docs/batches/S51-sources.md` §2).
4. (E) **`L(E, 1)/Ω`, exactly**: it is `|φ⁺(∞)|/(2g)`, `g` the gcd of `φ⁺` on the closed symbols.

   | curve | `φ⁺(∞)` | gcd on closed symbols | `L(E, 1)/Ω` | sign |
   |---|---|---|---|---|
   | 11a1 | 2 | 5 | **1/5** | `+1` |
   | 37a1 | 0 | 1 | **0** | `−1` |
   | 37b1 | 2 | 3 | **1/3** | `+1` |
   | 389a1 | 0 | 1 | **0** | `+1` |

   At 37a1 the sign forces the zero. **At 389a1 nothing forces it: the eigenvector of the curve, 390 integers,
   vanishes on the path from 0 to `i∞`.** (F) Numerically `L/Ω = 0.2` and `0.3333…` to `10⁻²⁵` for 11a1 and 37b1,
   which fixes the factor 2 (the real parts of the periods are the multiples of `Ω/2` for either sign of `Δ`,
   `[hand]`).
5. (F) On the isogeny class of 11a: `Ω(11a3) = 5·Ω(11a1) = 25·Ω(11a2)`; `Δ = −11⁵, −11, −11` with split reduction,
   so `c₁₁ = 5, 1, 1`; points of order 5 on 11a1 and 11a3. **`Ω·c₁₁/#T²` is `0.2538418608559…` for the three
   curves**, with `#T = 5, 1, 5` (`#T(11a2) = 1` is `[memory]`), and it is `L(E, 1)`.
6. (G) **`Φ_N` by Dedekind sums.** For `c > 0`,
   `Φ_N(a b; c d) = (r_N/2)·[(a + d)(1 − N)/(12c) − s(d, c) + s(d, c/N)]`. It is an integer on 60 elements of
   `Γ₀(N)` at each level, additive on 30 products, odd under `ι`, onto `ℤ`; `Φ_N(T) = −n_N`, and round the cusp 0
   it is `+n_N` (the divisor `n_N((0) − (∞))` of stage 6, as winding numbers); and it agrees to `10⁻²⁰` with
   `r_N(log η(τ) − log η(Nτ))` computed from the product.
7. (H) **Two Eisenstein classes modulo `n_N`** (`n_N` is prime at the four levels). Each satisfies the Manin
   relations modulo `n_N`, vanishes on the two open symbols, and is not zero.
   - `v_Φ(x) = Φ_N(γ_x)`: odd, and **`T_q v_Φ = (q + 1)·v_Φ`** for `q = 2, 3, 5, 7`. It is the class of the
     `n_N`-th root of the eta quotient (the cuspidal class).
   - `v_log(x) = log x`: even, and **`T_q v_log = (q + 1)·v_log + (q − 1)·log q·δ`** for `q = 2, 3, 5, 7`. It is
     the class of the Shimura covering (`[memory]` for the name).

   `Φ_N` modulo `n_N` is not a function of `d` modulo `N`: the two classes are different.
8. (I) **The Eisenstein curve carries both.** For 11a1 (`n = 5`) and 37b1 (`n = 3`), modulo `n`:
   `φ⁺ ≡ φ⁺(∞)·δ`; `(φ⁺ − φ⁺(∞)·δ)/n ≡ κ·v_log`; `φ⁻ ≡ κ′·v_Φ`, with `(κ, κ′) = (3, 1)` and `(1, 1)`.

**Why the denominator** (`[hand]`, from items 7 and 8). The second formula of item 7 says that modulo `n_N` the
Eisenstein eigenvalue has a Jordan block on the even symbols: `δ` is an eigenvector and `v_log` is not. An even
eigenvector of every `T_q` whose eigenvalues are `≡ q + 1` is therefore `≡ s·δ`: divisible by `n_N` on every
closed path, and for `s ≢ 0` not on the path from 0 to `i∞`. That is the `1/5` and the `1/3`.

**What is not proved here.** Manin's theorem and Merel's matrices are used, `[memory]`. The reading of item 2
through Abel–Jacobi, the factor 2 of item 4 and the names "cuspidal" and "Shimura" are `[hand]` and `[memory]`.
`T_q` is checked for `q ≤ 7` only. 5077 is not done (genus 422; the method is the same). The general statements
behind items 3, 7, 8 are Mazur's (1977) and are not proved.

**Worked example: level 11.** `P¹(𝔽₁₁)` has 12 points and `M*` has rank 3: `δ`, `φ⁺`, `φ⁻`, with `T₂ = −2` on the
last two (11a1 has 5 points modulo 2). `φ⁺(∞) = 2` and `φ⁺` is divisible by 5 on the ten closed symbols, so
`L(E, 1)/Ω = 2/(2·5) = 1/5`: the statement `Ω = 5·L(f, 1)` of S48 and stage 4(b), there by periods, here by
integers. The eta quotient is `u = (η(τ)/η(11τ))¹²`. `Φ₁₁(γ_x)` for `x = 1, …, 10` is
`−5, −5, −4, −4, 0, −5, −1, −1, 0, 0`; modulo 5 that is `0, 0, 1, 1, 0, 0, 4, 4, 0, 0`, which is `φ⁻` modulo 5.
One value by hand: `γ = (1 0; 11 1)`, `s(1, 11) = 15/22`, `s(1, 1) = 0`, so
`Φ₁₁(γ) = 6·[2·(−10)/132 − 15/22] = 6·(−55/66) = −5`: once round the cusp 0, clockwise. With the generator 2 of
`𝔽₁₁^×`: `(φ⁺ − 2δ)/5 ≡ 3·log₂ x (mod 5)`, and `(q − 1)·log₂ q = 1, 1, 1, 2` at `q = 2, 3, 5, 7`. A non-example:
at 37, `(7 − 1)·log 7 ≡ 0 (mod 3)`, so `T₇ − 8` kills `v_log` and does not see the Jordan block (7 is not a good
prime for 37 in Mazur's sense, `[memory]`).

**Physical analogy.** `Φ_N(γ)` is a winding number: the phase of `(η(τ)/η(Nτ))^{r_N}` followed round a closed loop
on the modular curve. The phase of `η` itself under `SL(2, ℤ)`, a Dedekind sum, is the framing correction of
Chern–Simons theory on a mapping torus (Atiyah 1987, `[memory]`). An analogy; the unpublished notes on physical parallels A18.

**Ladder line.** Rungs 0, 1, 2 of the point ladder, exactly: `L(E, 1)/Ω` is `1/5`, 0 (forced by the sign), 0 (not
forced). The eta quotient enters as the Eisenstein part: at 11 it is the curve (torsion of order 5,
`L/Ω = 1/5`); at 37 it is the other curve 37b1, and the rung 37a1 is the factor without the cusp; at 389 it is in
the complement of the rung. The cusp class of stage 6 never meets a rung of positive rank. Twin on the cycle
ladder: both Eisenstein classes are torsion, a class of points of order `n_p` and a covering of degree `n_p`; the
torsion that a leading coefficient counts was `Br(E × E)` over `𝔽_p` there (stage 5(d)), and is `#T` and `c_p`
here, in `L(E, 1)/Ω = c_p·#Ш/#T²`. Landscape: S48's `Ω = 5·L(f, 1)` at level 11, now with its reason and at four
levels.

## Stage 8(a) (R2): 389a1 has rank at least 2 and no torsion; relations reduce modulo good primes (26 Nov 2026)

`tau-track/TauTrack/Descent/RankLower.lean` (general) and `Descent/RankLower389.lean`, `[Lean]`, standard axioms only; `lake build`
passes. Certificates found by `scripts/numerics/rank_lower_certificates.py` (`[script]`, exact; `docs/NUMERICS.md`);
the kernel checks each of them again. Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 8(a)".

**Search first.** TauCeti `EllipticCurve/MordellWeil/` listed in full, and `Affine/Point/`. Found and used:
`Point.reductionHom` (reduction at a prime of good reduction, a homomorphism), `reductionHom_some_of_valuation_le_one`,
`Point.not_isOfFinAddOrder_of_coprime` (the two-prime certificate), `map_integralModel_baseChange_eq_map`,
`card_nsmul_reductionHom_baseChange_eq_zero`, `pointCount_eq_card_point`, `Point.mapAlong` with
`mapAlong_injective`, `mapAlong_add`, `mapAlong_zsmul`, and the Mordell–Weil theorem (`Module.Finite`).
**Already there: `finrank_point_curve37a1_pos`** (37a1 has positive rank, by reduction of `(0, 0)` modulo 2 and 3)
and the torsion computation for `y² = x³ − x + 1`, whose pattern is followed. Not there: independence of two or
more points; the curves 389a1 and 5077a1; a statement that relations reduce.

**Objects.**
- `E(ℚ)`: the rational points of `E : y² + y = x³ + x² − 2x` with the point at infinity, an abelian group
  (Mordell–Weil group); finitely generated (Mordell's theorem, in TauCeti). Its **rank** is the number of
  independent points of infinite order: `finrank ℤ E(ℚ)`.
- The **torsion subgroup**: the points of finite order.
- `E(𝔽_p)`: the points of the same equation modulo a prime `p`; a finite abelian group when `p ∤ Δ = 389`.
- A **relation**: integers `a₁, a₂` with `a₁P₁ + a₂P₂ = 0`. The points are **independent** if the only relation is
  `a₁ = a₂ = 0`.
- A **parity functional** at `p`: a point `T ≠ 0` of `E(𝔽_p)` with `2T = 0`, a multiplier `m`, and bits `e_i` with
  `m·P̄_i = e_i·T`.

**Morphisms.**
- **Reduction** `E(ℚ) → E(𝔽_p)`, `(x, y) ↦ (x mod p, y mod p)` on integral points: a group homomorphism for
  `p ∤ Δ`. It is injective on torsion of order prime to `p`.
- Multiplication by `m` on `E(𝔽_p)`, landing in `{0, T}` on the points in question.
- Halving a relation: from `2x = 0 ⇒ x = 0`.

**Result** `[Lean]`.
1. `sum_zsmul_some_zmod_eq_zero`: **relations reduce.** For any Weierstrass curve over `ℤ`, any prime `p ∤ Δ` and
   any finite family of integral points: `Σ a_i·(X_i, Y_i) = 0` in `E(ℚ)` implies the same relation among
   `(X_i mod p, Y_i mod p)` in `E(𝔽_p)`.
2. `even_sum_mul_of_sum_zsmul_eq_zero`: a parity functional makes `Σ a_i e_i` even in every relation.
3. `linearIndependent_of_forall_even`: in a group without 2-torsion, if every relation has even coefficients, the
   points are independent (descent on `Σ|a_i|`).
4. `torsion_eq_bot_of_coprime`: for a curve over `ℤ` and two primes of good reduction with `p·#E(𝔽_p)` and
   `q·#E(𝔽_q)` coprime, `E(ℚ)` is torsion-free.
5. For 389a1: `card_point_curve389a1_zmod_two` (5), `card_point_curve389a1_zmod_seven` (13), and
   `torsion_curve389a1_eq_bot`: **`E(ℚ)` is torsion-free.**
6. `linearIndependent_points389`: **`(0, 0)` and `(−1, 1)` are linearly independent over `ℤ`.**
7. `two_le_finrank_point_curve389a1`: **`2 ≤ rank E(ℚ)`.**

**What is not proved here.** The upper bound: that the rank is exactly 2 (stage 9). Nothing about `L(E, s)`.
5077a1 is stage 8(b); its certificates are found (modulo 5, 11, 13).

**Worked example: the two certificates.** Modulo 3, `E(𝔽₃)` has 6 points. `(0, 0)` has order 3, and `(−1, 1)`
becomes `(2, 1)`, of order 2. Take `m = 3`, `T = (2, 1)`: `3·(0, 0) = 0` and `3·(2, 1) = (2, 1)`, so
`e = (0, 1)`, and a relation `a₁P₁ + a₂P₂ = 0` gives `a₂·T = 0`: `a₂` is even. Modulo 17, `E(𝔽₁₇)` has 24 points;
with `m = 6`, `6·(0, 0) = 6·(−1, 1) = (5, 8)`, of order 2: `e = (1, 1)`, so `a₁ + a₂` is even. Hence `a₁` and `a₂`
are both even, `2·(a₁/2·P₁ + a₂/2·P₂) = 0`, and with no 2-torsion the halved relation holds: descend to 0. Torsion:
`#E(𝔽₂) = 5` and `#E(𝔽₇) = 13`; a prime dividing the order of a torsion point would divide `2·5` and `7·13`. A
non-example: modulo 3 alone, the relation `2P₁ + 0·P₂` is not excluded (`e = (0, 1)` does not see `a₁`); and the
primes 2 and 5 do not settle the torsion (`2·5` and `5·9` share 5).

**Physical analogy.** A parity functional is a `ℤ/2` charge: `P̄ ↦ m·P̄ ∈ {0, T}`. A relation is a process with
nothing left over, and it must conserve each charge; two independent charges forbid every relation with an odd
coefficient. A selection rule.

**Ladder line.** Rung 2 of the point ladder: the lower half of "rank = 2" in Lean, by a certificate that is
checked by the kernel. Twin on the cycle ladder: `ρ ≥ k` was proved by exhibiting `k` classes with non-zero Gram
determinant (stage 5(b)); the point-side Gram determinant is the regulator (0.1525 at 389, `[script]`, stage 2),
and here independence is proved by parity instead, with no heights. The eta quotient enters by its absence: the
cusp class of order 97 is torsion, and `E(ℚ)` has none (stage 7 by symbols, here by two point counts). Landscape:
389 is the least conductor of a curve of rank 2 (Cremona's tables, `[memory]`).

## Stage 8(b) (R2): 5077a1 has rank at least 3; the three rungs are torsion-free (26 Nov 2026)

`tau-track/TauTrack/Descent/RankLower5077.lean`, `[Lean]`, standard axioms only; `lake build` passes. Certificates and the
index check: `scripts/numerics/rank_lower_certificates.py` (`[script]`, exact). Named inputs: none. Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 8(b)". The general lemmas are those of stage 8(a).

**Search first.** As in stage 8(a). TauCeti's `Curve37a1.lean` proves rank at least 1 for 37a1 and does not state
its torsion; TauCeti has no 5077a1.

**Objects.**
- `E : y² + y = x³ − 7x + 6` (5077a1), of discriminant 5077, and its group `E(ℚ)` of rational points.
- The three points `P₁ = (−2, 3)`, `P₂ = (−1, 3)`, `P₃ = (0, 2)`.
- The finite groups `E(𝔽_p)` for `p = 2, 3` (orders 5, 7) and `p = 5, 11, 13` (orders 10, 18, 18). In each of the
  last three there is exactly one point `T` of order 2, so `E(𝔽_p)/2E(𝔽_p)` has two elements.
- A **relation**: integers with `a₁P₁ + a₂P₂ + a₃P₃ = 0`.
- `E(ℚ)/2E(ℚ)`: the points modulo doubles; an `𝔽₂`-vector space of dimension `rank + dim E(ℚ)[2]`.

**Morphisms.**
- Reduction `E(ℚ) → E(𝔽_p)` at a prime `p ≠ 5077` (stage 8(a): relations reduce).
- `E(𝔽_p) → E(𝔽_p)/2E(𝔽_p) ≅ ℤ/2`, computed as `R ↦ (#E(𝔽_p)/2)·R ∈ {0, T}`.
- The composite `E(ℚ)/2E(ℚ) → ∏_p E(𝔽_p)/2E(𝔽_p)`: the certificate shows its image has dimension at least 3.

**Result** `[Lean]`.
1. `card_point_curve5077a1_zmod_two` (5), `card_point_curve5077a1_zmod_three` (7),
   `torsion_curve5077a1_eq_bot`: **`E(ℚ)` is torsion-free.**
2. `even_of_sum_zsmul_points5077_eq_zero`: in a relation the three coefficients are even.
3. `linearIndependent_points5077`: **`(−2, 3)`, `(−1, 3)`, `(0, 2)` are linearly independent over `ℤ`.**
4. `three_le_finrank_point_curve5077a1`: **`3 ≤ rank E(ℚ)`.**
5. `torsion_curve37a1_eq_bot`: **37a1 is torsion-free** (counts 5 and 7 modulo 2 and 3);
   `one_le_finrank_point_curve37a1` is TauCeti's theorem.

`[script]` (block E). With `m = #E(𝔽_p)/2` the functional factors through `E(ℚ)/2E(ℚ)`, so the three points are
independent there: the group they generate has odd index. For the triple `(−3, 0), (−2, 3), (−1, 3)`, of index 2
by heights (stage 2), the functionals at the 20 usable primes below 200 span only a plane, all killing
`(1, 1, 0)`; and `(−3, 0) + (−2, 3) = 2·(1, −1)` exactly.

**What is not proved here.** The upper bounds (ranks exactly 3 and 1), and that the points generate `E(ℚ)`. By
script, `(−2, 3) = (−3, 0) − 2(−1, 3) − 2(0, 2)`, so the triple generates the same group as stage 2's saturated
basis; that this group is `E(ℚ)` rests on the rank and on stage 2's heights.

**Worked example: the three charges.**

| `p` | `#E(𝔽_p)` | `m` | `T` | `m·P̄₁, m·P̄₂, m·P̄₃` | parity |
|---|---|---|---|---|---|
| 5 | 10 | 5 | `(0, 2)` | `T, 0, T` | `a₁ + a₃` even |
| 11 | 18 | 9 | `(5, 5)` | `0, 0, T` | `a₃` even |
| 13 | 18 | 9 | `(4, 6)` | `T, T, 0` | `a₁ + a₂` even |

So `a₃`, then `a₁`, then `a₂` are even; halve and descend. Modulo 5 the point `P₃ = (0, 2)` is itself the point of
order 2. A non-example: for `(−3, 0), (−2, 3), (−1, 3)` every prime gives a vector among `(0, 0, 0)`, `(0, 0, 1)`,
`(1, 1, 0)`, `(1, 1, 1)`, so no three primes can certify that triple by parity, though it is independent over `ℤ`.

**Physical analogy.** As in stage 8(a): three independent `ℤ/2` charges, each conserved by any relation.

**Ladder line.** Rungs 1, 2, 3 of the point ladder now have their lower bounds in Lean: `1 ≤`, `2 ≤`, `3 ≤ rank`,
each with `E(ℚ)` torsion-free. Twin on the cycle ladder: `ρ ≥ 2, 3, 4` for products of elliptic curves (stage 5),
there with equality, because the Hodge classes are computed exactly; here equality needs the descent (stage 9).
The eta quotient: absent from all three (no torsion), as stage 7 found. Landscape: 5077a1 is the curve of Buhler,
Gross and Zagier, where the vanishing of `L′` at the centre is a statement about a Heegner point (stage 12).

## Stage 9(a) (R3, by script): the 2-Selmer group of 37a1 has order 2; a Lean route with no image at 2 (26 Nov 2026)

`scripts/numerics/descent_37a.py`, `[script]`, exact: integers and rationals, with mpmath only to locate the three
real roots and to propose square roots, each then checked by exact multiplication. Under a second, asserting
(A–J); `docs/NUMERICS.md`. Named inputs: none. No Lean yet (9(b), 9(c)). Outline: `docs/PROOF-OUTLINES.md`, "S51
stage 9(a)".

**Search first.** TauCeti has the field. `NumberTheory/NumberField/WorkedExamples/Cubic148.lean` proves, for a
field generated by an integral root `θ` of `X³ − 4X + 2`: class number 1 (`classNumber_eq_one`), unit rank 2
(`units_rank_eq_two`), three real places, and that every prime of norm 2 is `(θ)`
(`eq_span_generator_of_absNorm_eq_two`). Its docstring names the 2-descent on `y² + y = x³ − x` as its purpose.
The descent is in `MordellWeil/RankBound.lean` (`selmerGroup₂_le_selmerGroupA` for
any `S`, `two_mul_card_selmerGroup₂_le_card_selmerGroupA`, `pow_rank_le_card_selmerGroup₂`) and `SelmerGroupA.lean`
(`card_selmerGroupFactor_empty`, the order `2^(r+1)·#Cl[2]`; `neg_one_mem_selmerGroupA`;
`mem_selmerGroupFactor_unit_iff`). The real place is `RealPlace.lean` (`mem_localCondition_real_iff`), the worked
example is `X3SubXAddOne/Rank.lean`, and the change of variables is `Affine/Point/VariableChange.lean`
(`addEquivVariableChange`).

**Objects.**
- `E`: 37a1, `y² + y = x³ − x`. With `y′ = y + 1/2` it is `W : y′² = f(x) = x³ − x + 1/4`, in TauCeti's normal
  form; `a₆ = 1/4` is integral at every odd prime, and `disc f = 37/16`.
- `K = ℚ(θ)`, `θ³ − 4θ + 2 = 0`, with `θ = 2r` for a root `r` of `f`. Discriminant 148, `𝓞_K = ℤ[θ]` (Eisenstein
  at 2, so the index is odd, and it divides 2), totally real, with roots `θ₁ = −2.2143 < θ₂ = 0.5392 < θ₃ = 1.6751`.
- The prime `𝔭 = (θ)`, of norm 2, with `(2) = 𝔭³`: `2 = ηθ³` with `η = 15 − 2θ − 4θ²`, a unit of norm `−1`.
- The units `−1`, `ε₁ = θ − 1`, `ε₂ = θ² − 3`, of norms `−1, 1, 1`.
- The square classes `K^×/(K^×)²`, and in them `A(S, 2)`, the classes of even valuation outside `S`.

**Morphisms.**
- The descent map `μ : E(ℚ)/2E(ℚ) → K^×/(K^×)²`, `P ↦ x(P) − r`, with image in `Sel₂`.
- The norm `N : K^×/(K^×)² → ℚ^×/(ℚ^×)²`.
- The three signs `K^× → {±1}`, one for each real root. TauCeti's real condition uses the one at `θ₁`.
- The valuation `v_𝔭` and the composite `v₂ ∘ N`: they are equal on `K^×`.

**Result** `[script]`.
1. **The norm makes 2 harmless.** `v_𝔭(α) = v₂(N α)`: checked on the 2196 nonzero `α` in `[−6, 6]³`, and true in
   general because `𝔭` is the only prime above 2 and has degree 1. So a class of square norm has even valuation
   at `𝔭`.
2. **The levels.**

   | Condition | Classes | Bound on the rank |
   |---|---|---|
   | unramified outside `{2}`: `⟨−1, ε₁, ε₂, θ⟩` | 16 | `≤ 3` |
   | even at `𝔭` as well (forced by the norm): `U/U² = ⟨−1, ε₁, ε₂⟩` | 8 | `≤ 2` (TauCeti's `2·#Sel₂ ≤ #A(∅, 2)`) |
   | of square norm: `⟨ε₁, ε₂⟩` | 4 | `≤ 2` |
   | positive at `θ₁`: `{1, ε₂}` | 2 | `≤ 1` |
   | in the image of `E(ℚ₂)` | 2 | `≤ 1` |

3. **The point.** `μ(nP)` for `P = (0, 0)` and `n = 1, …, 8` is `[ε₂]` for odd `n` and trivial for even `n`. So
   **`Sel₂ = μ(E(ℚ)) ≅ ℤ/2`: rank 1 and `Ш(37a1)[2] = 0`**. With stage 8 (no torsion), `E(ℚ) ≅ ℤ`.
4. **The signs** of `−1, ε₁, ε₂` are `(−, −, −)`, `(−, −, +)`, `(+, −, −)`. They are independent, so they span
   `U/U²`, of order 8 by Dirichlet, and `K` has units of every signature.
5. **`E(ℝ)`.** On the bounded component the signs of `x − r_i` are `(+, −, −)`, on the other `(+, +, +)`:
   TauCeti's criterion (square norm, positive at the smallest root).
6. **At 2.** `ε₂` is not a square in `ℚ₂(θ)` (modulo `θ⁷`: 64 units, 4 square residues, 16 classes). So `μ(P)` is
   nontrivial there, and the image of `E(ℚ₂)`, of order 2, is `{1, [ε₂]}`.

**The Lean route** (decided here; 9(b), 9(c)).
- (i) `Sel₂(W, ℝ) ≤ A({v₂}, 2)`: TauCeti's `selmerGroup₂_le_selmerGroupA` with `S = {v₂}`. At odd `v` the
  coefficients `0, −1, 1/4` are integral and `v(37/16) ≤ 1`.
- (ii) **To be proved (9(b)).** A class of `A({v₂}, 2)` with trivial norm class lies in `A(∅, 2)`. The lemma: in a number
  field in which `𝔭` is the only prime above 2 and `absNorm 𝔭 = 2`, `v_𝔭(α) ≡ v₂(N α) (mod 2)`. For `Cubic148`,
  every prime containing 2 contains `θ³ = 2(2θ − 1)`, hence `θ`, hence equals `(θ)`.
- (iii) `#A(∅, 2) = 2^(2+1)·#Cl[2] = 8`: `card_selmerGroupA`, `card_selmerGroupFactor_empty`,
  `Cubic148.units_rank_eq_two` and `classNumber_eq_one`, applied to the factor `AdjoinRoot f` generated by
  `θ = 2r`.
- (iv) **To be proved (9(c)).** The cuts. `Sel₂` lies in the kernel of `m ↦ (N m, sign at θ₁)`. The classes of `−1` and
  of `2r − 1 = θ − 1` lie in `A(∅, 2)` with images `(−1, −)` and `(1, −)`, which are independent. So
  `#Sel₂ ≤ 8/4 = 2`.
- (v) `2^rank ≤ #Sel₂` (`pow_rank_le_card_selmerGroup₂`), so rank `≤ 1`. Then transport to `curve37a1` along
  `addEquivVariableChange`. With TauCeti's rank `≥ 1` and `torsion_curve37a1_eq_bot`, this gives `rank = 1` and
  `E(ℚ) ≅ ℤ`.

**What is not proved here.** That `Sel₂` lies in `A(S, 2)` is TauCeti's theorem. The reduction of the local
conditions to the levels of the table is classical theory, `[hand]` in the script's docstring, and so is
`𝓞_K = ℤ[θ]` (Eisenstein). Nothing here is Lean. That `(0, 0)` generates `E(ℚ)`, and not only `E(ℚ)/2E(ℚ)`, rests
on heights (stage 2).

**Worked example: the class of `(0, 0)`.** Here `x − r = −θ/2`, which is `−2θ` up to the square `1/4`. Since
`θ⁴ = 4θ² − 2θ`, `(−2θ)(θ² − 3) = 4 − 2θ = (θ² − 2)²`, so `μ(0, 0) = [θ² − 3] = [ε₂]`. Its values at `θ₁, θ₂, θ₃`
are `1.903, −2.709, −0.194`, signs `(+, −, −)`: the signature of the bounded component, where `(0, 0)` lies
(`r₁ = −1.107 ≤ 0 ≤ r₂ = 0.270`). The class `ε₁ = θ − 1` has norm 1 and is negative at `θ₁`: it passes the norm
condition and fails the real one, and that is the cut from 4 to 2.

**Physical analogy.** As in stage 4(a), global sections counted against local constraints. Here the
constraint at 2 is not imposed but follows from a conserved total, the norm, as the last charge of a system is fixed
by the others and the total.

**Ladder line.** Rung 1 of the point ladder. The upper bound has a complete route, and its two pieces to be proved are
lemmas about one number field, not about 2-adic points. The same shape (Eisenstein at 2) holds at 389a1 and 5077a1
(9(d)). Twin on the cycle ladder: stage 5's `ρ = 3` on `E × E`, where the upper bound came from the Hodge structure;
here it comes from the arithmetic of `K`. The eta quotient: absent (37a1 has no torsion; at 37 the Eisenstein curve
is 37b1, stage 7). Landscape: rank 1 with `Ш[2] = 0` is the case of Gross–Zagier–Kolyvagin; this route reaches the
rank from the arithmetic of one cubic field.

## Stage 9(b) (R3, Lean): the parity at 2 (26 Nov 2026)

`tau-track/TauTrack/Descent/ParityAtTwo.lean`, `[Lean]`, standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`); `lake build` passes. Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 9(b)".

**Search first.** Mathlib has the adic valuation of a Dedekind domain (`HeightOneSpectrum.valuation`,
`intValuation_singleton`, `valuation_eq_one_iff_notMem`), its value on units (`valuationOfNeZero`, the map used by
Mathlib's and TauCeti's Selmer groups), the absolute norm of an ideal (`Ideal.absNorm_span_singleton`:
`|N x|` for `(x)`), finite multiplicity in a Noetherian domain (`FiniteMultiplicity.of_not_isUnit`), and Cauchy's
theorem (`exists_prime_addOrderOf_dvd_card`). TauCeti's `Cubic148.eq_span_generator_of_absNorm_eq_two` proves, inside its
proof, that a prime containing 2 contains `θ`; it states only the case of norm 2. TauCeti upstream `main`
(`557dcf0`, 26 Nov 2026) has no use of `Cubic148` and no open pull request on the descent of 37a1.

**Objects.**
- `B`: a Dedekind domain with fraction field `L`, finite over `ℚ` (for 37a1, the ring of integers of `K`).
- `w`: a prime of `B` (a point of the height-one spectrum), **principal**, `w = (θ)`.
- `N = N_{L/ℚ}`, the norm; `v₂ : ℚ^× → ℤ`, the 2-adic valuation (`padicValRat 2`).
- `v_w : L^× → ℤ`, the valuation at `w` (`toAdd ∘ w.valuationOfNeZero`, so that `v_w(θ) = −1` in Mathlib's sign
  convention: `v_w` is minus the exponent of `θ`).
- `𝓞 F ⧸ (x)`, the residue ring of an element, of order `|N x|`.

**Morphisms.**
- `v₂ ∘ N` and `v_w` are both homomorphisms `L^× → ℤ`; the theorem says they agree up to sign.
- `x ↦ θ^k·a`: every nonzero `x ∈ B` is a power of `θ` times an element outside `w` (finite multiplicity).

**Result** `[Lean]`.
1. `odd_card_of_isUnit_two`: **a finite commutative ring in which 2 is a unit has odd order.**
2. `odd_norm_of_notMem`: **if every maximal ideal of `𝓞 F` containing 2 is `𝔭`, then `N x` is odd for every
   `x ∉ 𝔭`.** The ideals `(x)` and `(2)` are coprime, so 2 is a unit in `𝓞 F ⧸ (x)`, whose order is `|N x|`.
3. `padicValRat_norm_eq_neg_toAdd_valuationOfNeZero`: **if `w = (θ)` with `v₂(N θ) = 1`, and `v₂(N a) = 0` for
   every `a ∉ w`, then `v₂(N u) = −v_w(u)` for every `u ∈ L^×`.**
4. `two_dvd_toAdd_valuationOfNeZero_of_isSquare`: **under the same hypotheses, if `N u` is a square in `ℚ`, then
   `v_w(u)` is even.**
5. In TauCeti's field of discriminant 148 (`θ³ − 4θ + 2 = 0`): `absNorm_span_generator` (`(θ)` has norm 2),
   `isMaximal_span_generator`, **`eq_span_generator_of_two_mem` (every prime containing 2 is `(θ)`)**,
   `primeAboveTwo` (`(θ)` as a point of the height-one spectrum), `odd_norm_of_notMem_span_generator`, and
   **`Cubic148.two_dvd_toAdd_valuationOfNeZero_of_isSquare`: a unit of `K` of square norm has even valuation at
   `(θ)`.**

**What is not proved here.** The application to the Selmer group, `Sel₂ ≤ A(∅, 2)`: TauCeti's classes live in
the factor ring `integralClosure (𝓞 ℚ) (𝕃 p)`, not in `𝓞 K`, and their norm condition is stated for `W.M`. Carrying
items 4 and 5 there is the first step of 9(c).

**Worked example: five elements of `K`.**

| `u` | `N u` | `v₂(N u)` | `u` in terms of `θ` | `v_𝔭(u)` (exponent of `θ`) |
|---|---|---|---|---|
| `θ` | `−2` | 1 | `θ` | 1 |
| `2` | `8` | 3 | `ηθ³`, `η = 15 − 2θ − 4θ²` a unit | 3 |
| `θ − 1` | `1` | 0 | a unit | 0 |
| `θ + 1` | `−5` | 0 | outside `(θ)`: odd norm (item 2) | 0 |
| `−2θ`, the class of `(0, 0)` | `16` | 4 | `−ηθ⁴` | 4: square norm, even (item 4) |

(`N(θ − a) = −(a³ − 4a + 2)`, so `N(θ − 1) = 1` and `N(θ + 1) = −5`, `[hand]`; both elements lie in the box on
which stage 9(a), D, checks `v_𝔭 = v₂ ∘ N`.)

**Physical analogy.** The norm is a total charge and the valuations at the primes are its parts; with one prime
above 2, of degree 1, the part at that prime is the whole 2-adic charge.

**Ladder line.** Rung 1 of the point ladder: the first of the two lemmas of the route is proved, so the condition
at 2 is now a theorem about the field, with no 2-adic points. Twin on the cycle ladder: the degree of a cycle is
read off its class (stage 5(b), `degree_pos`); here the valuation at 2 is read off the norm. The eta quotient:
absent. Landscape: the same lemma serves 389a1 (`N(θ) = −2`), 5077a1 (`N(θ − 2) = −2`) and 11a3 (`N(β) = −2`).

## Stage 9(c) (R3, Lean): the rank of 37a1 is 1, and `E(ℚ) ≅ ℤ` (27 Nov 2026)

`tau-track/TauTrack/Descent/Rank37.lean`, `[Lean]`, standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`); `lake build` passes. Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 9(c)".
Numbers: `descent_37a.py` (stage 9(a)); no new script.

**Search first.** TauCeti (pinned `522d48f`; upstream `main` `557dcf0`, 26 Nov 2026) proves `rank 37a1 > 0`
(`finrank_point_curve37a1_pos`) and nothing above it; no open pull request computes the rank. Its worked example
`X3SubXAddOne/Rank.lean` (`y² = x³ − x + 1`, field of discriminant `−23`) is the template. There the bound
`pow_rank_add_one_le_prod` applies directly, because `disc f = −23` is squarefree and unit rank 1 already gives
rank `≤ 1`. At 37a1 neither holds: `disc f = 37/16`, and the unit rank is 2. The pieces used:
`selmerGroup₂_le_selmerGroupA` (with `S` the place 2), `mem_selmerGroupA_iff`, `mem_selmerGroupFactor_unit_iff`,
`card_selmerGroupA`, `card_selmerGroupFactor_empty`, `normM_mk`, `normM_neg_one`, `neg_one_mem_selmerGroupA`,
`mem_localCondition_real_iff`, `evalM_mk_eq_one_iff_real`, `localRes_mk`, `mapA_mk`,
`AdjoinRoot.norm_eq_prod_norm_projFactor`, `AdjoinRoot.norm_algebraMap_sub_root`, `pow_rank_le_card_selmerGroup₂`,
`Point.addEquivVariableChange`, `TauCeti.IsIntegralClosure.tower_bot`, `finrank_units_integralClosure`,
`isPrincipalIdealRing_integralClosure_iff` and `Cubic148` (unit rank 2, class number 1, `N θ = −2`). Mathlib:
`HeightOneSpectrum.valuation_of_unit_eq`, `IsIntegralClosure.equiv`, `Ideal.map_isPrime_of_equiv`,
`intermediate_value_Icc`.

**Objects.**
- `E = 37a1 : y² + y = x³ − x`, and the model `W : y² = f(x) = x³ − x + 1/4`, with `C • E = W` for
  `C = (u, r, s, t) = (1, 0, 0, −1/2)` (`variableChange37_smul`). `Δ(W) = 37`, `disc f = 37/16`.
- `A = ℚ[T]⧸(f)`, a field (`f` is irreducible: a rational root `x` would give the root `2x` of `X³ − 4X + 2`, which
  has none modulo 3). `M = A^×/A^{×2}`.
- `K = A`, with `θ = 2T ∈ 𝓞 K` of minimal polynomial `X³ − 4X + 2` (`exists_generator`): TauCeti's `Cubic148`.
- `B`: TauCeti's factor ring, the integral closure of `𝓞 ℚ` in `K`; `B ≅ 𝓞 K` (`factorEquiv`).
- `A(S, 2) ⊆ M`: classes of even valuation at every prime of `B` outside `S`. `Sel₂ ⊆ M`: square norm, and the
  local conditions at every finite place and at `ℝ`.
- `e ≈ −1.10716`, the smallest real root of `f`; `t = 2T − 1 = θ − 1`, a unit with inverse `4T² + 2T − 3 = θ² + θ − 3`.

**Morphisms.**
- `φ = (N, s_e) : A(∅, 2) → ℚ^×/ℚ^{×2} × ℝ^×/ℝ^{×2}`, the norm class and the sign at `e`. `Sel₂` lies in its
  kernel: the norm condition, and TauCeti's real local condition (`mem_localCondition_real_iff`).
- `μ : E(ℚ) → M`, with `E(ℚ)/2E(ℚ) ↪ Sel₂` (TauCeti); `2^{rank}·#E[2] ≤ #Sel₂`.
- `Point.addEquivVariableChange : W(ℚ) ≃+ E(ℚ)`.

**Result** `[Lean]`.
1. `selmerGroup₂_curve37Model_le_selmerGroupA_empty`: **`Sel₂(W) ≤ A(∅, 2)`.** Away from 2 TauCeti's comparison applies (`a₆ = 1/4`
   and `16` are units, and `37` is squarefree). At the one prime `w` of `B` above 2, carried to `(θ) ⊂ 𝓞 K`, the
   component of a Selmer class has square norm (`isSquare_norm_projFactor_curve37Model`), hence even valuation (9(b)).
2. `card_selmerGroupA_empty_curve37Model`: **`#A(∅, 2) = 2^{2+1}·1 = 8`.**
3. `card_selmerGroup₂_curve37Model_le_two`: **`#Sel₂ ≤ 2`.** `φ(−1) = ([−1], [−1])` and `φ(t) = (1, [2e − 1]) = (1, [−1])`, so
   the range contains `1, φ(−1), φ(t), φ(−1)φ(t)`, four distinct values, and `#Sel₂ ≤ #ker φ = 8/#range ≤ 2`.
4. `finrank_point_curve37a1`: **the rank of 37a1 over `ℚ` is 1.** (`2^{rank} ≤ 2` with `E[2] = 0`, and TauCeti's
   `rank > 0`.)
5. `card_selmerGroup₂_curve37Model_eq_two`: **`#Sel₂ = 2`**, so `Sel₂ = E(ℚ)/2E(ℚ)`.
6. `nonempty_addEquiv_int_point_curve37a1`: **`E(ℚ) ≅ ℤ`** (torsion-free by stage 8(b), finitely generated by
   TauCeti's Mordell–Weil).

**What is not proved here.** `Ш(37a1)[2] = 0` as a statement about TauCeti's `Ш`, and that `(0, 0)` is not in
`2E(ℚ)`: both are 9(e). That `(0, 0)` generates `E(ℚ)` needs saturation at odd primes (heights, stage 2). The
analytic side, `L′(E, 1) ≠ 0`, is stage 11.

**Worked example: the eight classes of `A(∅, 2)`.** `Cl(K) = 1`, so `A(∅, 2) = U/U²` with `U = ±⟨ε₁, ε₂⟩`,
`ε₁ = θ − 1 = t`, `ε₂ = θ² − 3 = 4T² − 3`. Values at the roots `x = −1.10716, 0.26959, 0.83757` of `f`:

| class | values at the three roots | `N` | sign at `e` | in `Sel₂`? |
|---|---|---|---|---|
| `1` | `(1, 1, 1)` | 1 | + | yes |
| `−1` | `(−1, −1, −1)` | −1 | − | no (norm) |
| `ε₁ = 2T − 1` | `(−3.2143, −0.4608, 0.6751)` | 1 | − | no (sign) |
| `ε₂ = 4T² − 3` | `(1.9032, −2.7093, −0.1939)` | 1 | + | yes: the class of `(0, 1/2)` |
| `ε₁ε₂` | `(−6.1175, 1.2485, −0.1309)` | 1 | − | no (sign) |
| `−ε₁`, `−ε₂`, `−ε₁ε₂` | | −1 | | no (norm) |

The point `(0, 1/2)` of `W` (the point `(0, 0)` of `E`) maps to `[0 − T] = [−T]`, values
`(1.1072, −0.2696, −0.8376)`, norm `1/4`. Its signs are those of `ε₂`, and `(−T)·ε₂` is a square (stage 9(a):
`(−2θ)(θ² − 3) = (θ² − 2)²`). The Lean proof names only `−1` and `ε₁`; the other classes enter through the count.

**Physical analogy.** A selection rule. The eight unramified classes are the states allowed by the conserved charges
at the finite places. The norm is a global charge and the sign at `e` a parity; each conservation law halves the
allowed states. The two that remain are the vacuum and the one-particle state `(0, 0)`.

**Ladder line.** Rung 1 of the point ladder is closed on the algebraic side: rank exactly 1, in Lean. Twin on the cycle ladder: `ρ(E × E) = 3` for non-CM `E` (stage 5), an exact count from
an upper bound (the Hodge structure) meeting explicit classes; here the 2-descent meets the point `(0, 0)`. The eta
quotient: absent. Landscape: the same bound, `2^{rank+1} ≤ 2^{r+1}·#Cl[2]`, gives `rank 389a1 = 2` once the cubic
field of discriminant 1556 has odd class number, and it shows that the field of discriminant 20308 attached to
5077a1 has even class number (`[hand]`, ledger; 9(d)).

## Stage 9(d)(i) (R3, by script): the ranks of 389a1 and 5077a1 are 2 and 3; the class groups decide (27 Nov 2026)

`scripts/numerics/descent_389_5077.py`, `[script]`. It runs in exact arithmetic, apart from proposing square roots,
which are then checked exactly. It asserts (A)–(I) and exits 0. Listed in `docs/NUMERICS.md`.

**Search first.** TauCeti is pinned at `522d48f`. Upstream `main` is `557dcf0`, unchanged since 26 Nov 2026. A code
search for `389a1` and `5077a1` finds nothing, and no open pull request computes these ranks: the Selmer pull
requests are on isogeny Kummer conditions and Tate duality. TauCeti's `selmerGroup₂_le_selmerGroupA` takes an
`a₂` hypothesis, so the 389a1 model `⟨0, 1, 0, −2, 1/4⟩` qualifies as it stands. Neither TauCeti nor Mathlib has a
number field of discriminant 1556 or 20308; the worked fields are `Cubic23`, `Cubic148` and quadratic fields. No
PARI or Sage is installed, so the class groups are certified inside the script. Brumer–Kramer (Duke 1977) bound
`dim Sel₂` by the 2-rank of the class group of this same cubic field. That is from secondary accounts, a web search
on 27 Nov 2026 (`[source, S]`); the exact hypotheses are not checked.

**Objects.**
- `E₂ = 389a1 : y² + y = x³ + x² − 2x` and `E₃ = 5077a1 : y² + y = x³ − 7x + 6`, with prime `Δ = 389` and `5077`.
- The models `y′² = f(x)`, `disc f = q/16`. Then `θ = 2x` gives `K₁₅₅₆ = ℚ(θ)`, `θ³ + 2θ² − 8θ + 2 = 0`, and
  `K₂₀₃₀₈ = ℚ(θ)`, `θ³ − 28θ + 50 = 0`. Both cubics are Eisenstein at 2, so `𝓞_K = ℤ[θ]` and
  `d_K = 4q`. Both fields are totally real.
- `𝔭₂`, the prime above 2, is `(θ)` in `K₁₅₅₆` and `(θ − 2)` in `K₂₀₃₀₈`, with `(2) = 𝔭₂³`. In `K₂₀₃₀₈`,
  `𝔭₅ = (5, θ)`.
- `A(∅, 2) ⊆ K^×/K^{×2}`: the classes of even valuation everywhere. It sits in
  `1 → U/U² → A(∅, 2) → Cl[2] → 1`, so `#A(∅, 2) = 8·#Cl[2]`.
- `μ(P) = [2(2x − θ)]`, the class of `x − θ/2`.

**Morphisms.**
- `N : A(∅, 2) → {±1}`, onto, with `N(−1) = −1`. So `#(A(∅, 2) ∩ ker N) = 4·#Cl[2]`.
- The sign map `A(∅, 2) → {±1}³` at the three real places.
- `μ : E(ℚ)/2E(ℚ) ↪ Sel₂ ⊆ A(∅, 2) ∩ ker N`. The second inclusion is TauCeti's `selmerGroup₂_le_selmerGroupA`
  with `S` the place 2: `a₂, a₄, a₆` are integral away from 2, and `q` divides `disc f` once, so the local images
  at `q` are unramified. Then comes the parity at 2 of 9(b) (`[Lean]` for the model of 37a1; the same lemmas
  apply here, which is 9(d)(ii)).

**Result** `[script]`.
1. **`h(K₁₅₅₆) = 1`.** Minkowski's bound is `8.77`. The primes of norm `≤ 8` are `𝔭₂` and `𝔭₃` (5 and 7 are inert,
   and `(3) = 𝔭₃𝔮₉`), and both are principal.
2. **`h(K₂₀₃₀₈) = 2`.**
   - `𝔭₅² = (25 − 2θ − θ²) = (θ/(θ − 2))`.
   - Minkowski's bound is `31.67`. All 13 primes of norm `≤ 31` are placed in `⟨[𝔭₅]⟩` by a closure over 804
     smooth elements of `[−10, 10]³`. Each step uses an element `u` with `(u) = 𝔭·(primes already placed)`.
     So `h ≤ 2`.
   - `h` is even. If it were odd, each class of `A(∅, 2) ∩ ker N` would be a norm-one unit class, and there are at
     most four of those. The eight point classes are distinct, which rules this out.
3. **`#Sel₂(389a1) ≤ 4` and `#Sel₂(5077a1) ≤ 8`**, since `4·#Cl[2] = 4` and `8`.
4. **`rank 389a1 = 2`, `rank 5077a1 = 3`, and `Sel₂ = E(ℚ)/2E(ℚ)`, so `Ш[2] = 0`, for both curves.** The 4 and 8
   point classes are distinct. Each nonempty product has a non-residue certificate at a degree-one prime. With
   `E(ℚ)[2] = 0`, this gives the lower bound again, independently of stage 8.
5. **No real cut.** In both fields the units have sign image `±(+,+,+), ±(+,−,−)`, of order 4. So `h⁺ = 2h`, and
   `Cl⁺ = ℤ/2` and `(ℤ/2)²`. The generator `25 − 2θ − θ²` of `𝔭₅²` is totally positive, so `[𝔭₅]⁺` has order 2.
   Every norm-one class already has the signs that `E(ℝ)` allows. At 37a1 the sign map is onto and `Cl⁺ = 1`.
6. **Observation.** `dim Sel₂ = 1 + rk₂ Cl⁺(K)` on the three rungs: `1 = 1 + 0`, `2 = 1 + 1`, `3 = 1 + 2`.

**What is not proved here.**
- The Lean half: the class numbers, the unit rank, and the parity at the prime above 2 in these fields. That is
  9(d)(ii).
- The analytic side at rank `≥ 2`. That is CS-R2.
- That the observation in 6 is a theorem in this family. That is stage 12.
- Saturation: that the points generate `E(ℚ)` and not a subgroup of odd index. That is from heights, stage 2.

**Worked example: the eight classes of 5077a1.** Units `ε₁ = 13 − 4θ − θ²` and `ε₂ = 33 − 24θ + 4θ²`, both of norm 1.
`ε₂` is totally positive and not a square. The regulator of `⟨ε₁, ε₂⟩` is `16.2424`; its index in the norm-one
units is odd. The points are `P₁ = (−2, 3)`, `P₂ = (−1, 3)` and `P₃ = (0, 2)`.

| sum of points | class | ideal of the representative | signs |
|---|---|---|---|
| `0` | `1` | `(1)` | `(+,+,+)` |
| `P₁` | `ε₁` | unit | `(+,−,−)` |
| `P₂ + P₃` | `ε₂` | unit | `(+,+,+)` |
| `P₁ + P₂ + P₃` | `ε₁ε₂ = 29 − 20θ + 3θ²` | unit | `(+,−,−)` |
| `P₃` | `−2θ` | `(𝔭₂²𝔭₅)²`, `[𝔭₂²𝔭₅] = [𝔭₅] ≠ 1` | `(+,−,−)` |
| `P₂` | `ε₂·(−2θ)` | `(𝔭₂²𝔭₅)²` times a unit | `(+,−,−)` |
| `P₁ + P₃` | `ε₁·(−2θ)` | the same | `(+,+,+)` |
| `P₁ + P₂` | `ε₁ε₂·(−2θ)` | the same | `(+,+,+)` |

At 389a1 the four classes are units:
- `(−1, 1)` gives `1 − 4θ − θ²`;
- `(0, 0)` gives `1 − 4θ + θ²`;
- their sum gives `−3 + 10θ + 4θ²`, which is totally positive and not a square.

The regulator of the pair is `8.3758`.

**Physical analogy.** Superselection sectors.
- The unit classes are the states of the trivial flux sector.
- `Cl[2] = ℤ/2` is a ℤ/2 flux, and the point `(0, 2)` carries one unit of it. No unit, which is a local
  measurement, detects it; only the ideal `𝔭₅` does.
- The real places are a parity. At 37a1 that parity forbids half the states. At 389a1 and 5077a1 every state
  already respects it, because the narrow class group is twice the size of the class group.

**Ladder line.** Rungs 2 and 3 of the point ladder are closed on the algebraic side by script: rank exactly 2 and
3, with `Ш[2] = 0`. Rung 1 is in Lean (9(c)).
- **Twin on the cycle ladder.** `ρ(E_i × E_i) = 4` is an upper bound, the Hodge structure, met by explicit classes:
  the four curves. Here the upper bound `4·#Cl[2]` is met by the point classes, and the extra room at rung 3 is
  the class group, much as the extra room at `ρ = 4` is `Hom(E, E′)` of rank 2.
- **The eta quotient.** Absent: the descent uses no modular form.
- **Landscape.** The rank climbs with the 2-rank of `Cl⁺` of the cubic field of `E[2]`: `0, 1, 2` on rungs 1, 2, 3.
  On average 2-torsion in class groups of cubic fields is scarce. Bhargava's average of `#Cl[2]` over totally real
  cubic fields is `5/4` (`[memory]`, not checked here), and it is the narrow 2-rank that carries the rank here.
  The question for stage 12 is whether the rank-2 wall, an analytic or cycle-theoretic proof, has anything to say
  about `Cl⁺[2]`.

## Stage 9(d)(ii) (R3, Lean): the rank of 389a1 is 2, and `E(ℚ) ≅ ℤ²` (27 Nov 2026)

`tau-track/TauTrack/Descent/Cubic1556.lean` and `tau-track/TauTrack/Descent/Rank389.lean`, `[Lean]`. Standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), and `lake build` passes. Named inputs: none. Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 9(d)(ii)". Numbers: `descent_389_5077.py` (9(d)(i)); no new script.

**Search first.** TauCeti (pin `522d48f`; upstream `main` `557dcf0`) has no field of discriminant 1556 and no exact
rank for 389a1 (9(d)(i)). The template for the field is `Cubic148`: the index formula bounds `d_K`, Minkowski's bound
follows, and the primes below it are checked. From TauCeti:
- `PowerBasis.norm_algebraMap_sub_gen`, which gives `N(r − θ) = g(r)`. Its module was built locally at the same
  pin; the pin is unchanged.
- `IntegralPrimitiveElement`, `selmerGroup₂_le_selmerGroupA` (with its `a₂` hypothesis) and the rest of the
  9(c) list.

From Mathlib:
- `isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime` and `ZMod.ringEquivOfPrime`;
- `FiniteField.isPrimePow_card`, the decidable `IsPrimePow`, and `Ideal.absNorm_mem`.

`Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver` was found but not needed.

**Objects.**
- `K`, any number field with an integer `θ` of minimal polynomial `g = X³ + 2X² − 8X + 2` that generates it.
  In the descent, `K = ℚ[T]⧸(f)` for `f = X³ + X² − 2X + 1/4`, with `θ = 2T` (`exists_generator_curve389Model`).
- `𝓞 K ⧸ P` for a prime `P`, the residue field, and `ZMod p`.
- `W = curve389Model : y² = x³ + x² − 2x + 1/4`, with `C • E = W` for `C = (1, 0, 0, −1/2)` and `E = 389a1`.
- `A(∅, 2) ⊆ M = A^×/A^{×2}` and `Sel₂ ⊆ M`, as in 9(c).

**Morphisms.**
- `𝓞 K ⧸ P ≃+* ZMod p` when `absNorm P = p` is prime (`nonempty_quotient_ringEquiv_zmod`). It sends `θ` to a root
  of `g` modulo `p` (`residue_eq`).
- `N : A(∅, 2) → ℚ^×/ℚ^{×2}`, the norm class (`normM.domRestrict`). `Sel₂` lies in its kernel.
- `μ : E(ℚ)/2E(ℚ) ↪ Sel₂` (TauCeti), and `Point.addEquivVariableChange : W(ℚ) ≃+ E(ℚ)`.

**Result** `[Lean]`.
1. `Cubic1556.isPrincipalIdealRing`, `classNumber_eq_one`: **`h(K) = 1`.** Minkowski's bound is
   `(2/9)√d_K ≤ (2/9)√1556 < 9`. A prime `P` of norm `N ≤ 8` contains `N` (`absNorm_mem`), and `N` is a prime power
   (`isPrimePow_absNorm`).
   - `N = 2, 4, 8`: `2 ∈ P`, so `P = (θ)`.
   - `N = 3`: `P = (1 − θ)`.
   - `N = 5, 7`: impossible.
   - `N = 6`: not a prime power.
2. `Cubic1556.units_rank_eq_two`: **unit rank 2** (`d_K > 0`, so the three places are real).
3. `selmerGroup₂_curve389Model_le_selmerGroupA_empty`: **`Sel₂ ≤ A(∅, 2)`.** TauCeti gives `Sel₂ ≤ A({2}, 2)`:
   `a₂ = 1`, `a₄ = −2` and `a₆ = 1/4` are integral away from 2, and 389 is squarefree. At `(θ)`, the parity of 9(b)
   applies, using `Cubic1556.eq_span_generator_of_two_mem` and `odd_norm_of_notMem_span_generator`.
4. `card_selmerGroupA_empty_curve389Model`: **`#A(∅, 2) = 2^{2+1}·1 = 8`.**
5. `card_selmerGroup₂_curve389Model_le_four`: **`#Sel₂ ≤ 4`**, since the norm class of `−1` is `[−1] ≠ 1`.
6. `finrank_point_curve389a1`: **the rank of 389a1 is 2** (`2^{rank} ≤ 4`, `E[2] = 0`, and stage 8(a)).
7. `card_selmerGroup₂_curve389Model_eq_four`: **`#Sel₂ = 4`**.
8. `nonempty_addEquiv_point_curve389a1`: **`E(ℚ) ≅ ℤ²`** (torsion-free, stage 8(a)).

**What is not proved here.**
- That `(0, 0)` and `(−1, 1)` generate `E(ℚ)`. That is saturation, from heights (stage 2, `[script]`).
- `Ш(389a1)[2] = 0` as a statement about TauCeti's `Ш`. It follows from 7 by the sequence of 9(e).
- 5077a1 in Lean, which is 9(d)(iii).
- The analytic side, which is CS-R2.

**Worked example: the primes below Minkowski's bound `8.766`.** `g(z) = z³ + 2z² − 8z + 2`.

| norm | primes of `𝓞 K` | why |
|---|---|---|
| 2 | `(θ)` | `N(θ) = −2`; `θ³ = 2(−θ² + 4θ − 1)`, so every prime containing 2 contains `θ` |
| 3 | `(1 − θ)` | `g(0, 1, 2) ≡ 2, 0, 2 (mod 3)`; `N(1 − θ) = g(1) = −3` |
| 4, 8 | none | the only prime above 2 is `(θ)`, of norm 2 |
| 5 | none | `g(0, …, 4) ≡ 2, 2, 2, 3, 1 (mod 5)` |
| 6 | none | not a prime power |
| 7 | none | `g(0, …, 6) ≡ 2, 4, 2, 2, 3, 4, 4 (mod 7)` |

The descent count: `#A(∅, 2) = 8`. The norm halves it to 4, and the two points `(0, 0)` and `(−1, 1)`, with their
sum, fill all of it: the four unit classes `1`, `1 − 4θ + θ²`, `1 − 4θ − θ²` and `−3 + 10θ + 4θ²` of 9(d)(i).

**Physical analogy.** A crystal checked for defects up to a length scale. Minkowski's bound says that any defect,
here a non-principal ideal class, would already show up in a prime of norm below 9. Five residue computations,
one for each `N`, find none, so the lattice `𝓞 K` is defect-free.

**Ladder line.**
- **Rung.** Rung 2 of the point ladder is closed on the algebraic side in Lean: rank exactly 2 and `E(ℚ) ≅ ℤ²`.
- **Twin.** The twin is `ρ(E_i × E_i) = 4` (S43's four curves). There an upper bound meets explicit classes, as
  here `#Sel₂ ≤ 4` meets four point classes.
- **The eta quotient.** Absent.
- **Landscape.** Rank 2 costs one cut once the class number is 1. The narrow class group (`ℤ/2` here,
  9(d)(i)) is invisible to the Lean proof: it is the reason no real cut exists, not a step of the bound.

## Stage 9(d)(iii) (R3, Lean): the rank of 5077a1 is 3, `E(ℚ) ≅ ℤ³`, and the field of 20308 has class number 2 (27 Nov 2026)

`tau-track/TauTrack/Descent/Cubic20308.lean` and `tau-track/TauTrack/Descent/Rank5077.lean`, `[Lean]`. Standard axioms
only (`propext`, `Classical.choice`, `Quot.sound`), and `lake build` passes (24475 jobs). Named inputs: none.
Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 9(d)(iii)". Numbers: `descent_389_5077.py`, new block J (the Lean
certificate, asserted).

**Search first.** TauCeti (pin `522d48f`; upstream `main` `557dcf0`, unchanged since 9(d)(ii)) has one class number 2,
`ℚ(√−5)` (`classNumber_eq_two_of_minpoly_eq_X_sq_add_five`). There every class has a representative of norm
`< 3`, so no factorisation step is needed. It has no cubic field with a nontrivial class group and nothing for
5077a1 beyond stage 8(b). From Mathlib:
- `exists_ideal_in_class_of_norm_le` (Minkowski, in a given class) and `UniqueFactorizationMonoid.induction_on_prime`
  on `Ideal (𝓞 K)`;
- `ClassGroup.mk0_eq_one_iff`, `ClassGroup.mulEquiv` (`Mathlib.RingTheory.ClassGroup.ExtendedHom`, the transfer
  from `𝓞 K` to TauCeti's factor ring) and `Ideal.dvd_iff_le`;
- `Ideal.absNorm_span_singleton`, `Ideal.isPrime_of_irreducible_absNorm` and `Ideal.mul_eq_inf_of_isCoprime`.

From TauCeti: `PowerBasis.norm_algebraMap_sub_gen` (as in 9(d)(ii)) and the 9(c) list.

**Objects.**
- `K`, any number field with an integer `θ` of minimal polynomial `g = X³ − 28X + 50` that generates it. In the
  descent, `K = ℚ[T]⧸(f)` for `f = X³ − 7X + 25/4`, with `θ = 2T` (`exists_generator_curve5077Model`).
- `Q`, a prime of norm 5. There is at most one (`eq_of_absNorm_eq_five`); the script shows it is `(5, θ)`.
- `IsSmall C`: `C = 1` or `C = [Q]`, a subset of `Cl(K)` closed under products and inverses.
- `W = curve5077Model : y² = x³ − 7x + 25/4`, with `C • E = W` for `C = (1, 0, 0, −1/2)` and `E = 5077a1`.
- `A(∅, 2)`, `Sel₂ ⊆ M = A^×/A^{×2}`, as in 9(c).

**Morphisms.**
- `ClassGroup.mk0 : (Ideal 𝓞 K)⁰ →* Cl(K)`. A relation `(α) = P·J` gives `[P] = [J]⁻¹`
  (`mk0_eq_inv_of_span_eq_mul`).
- `𝓞 K ⧸ P ≃+* ZMod p` for `N(P) = p` prime, sending `θ` to a root `z` of `g`. Then `a + bθ ∈ P` iff `a + bz = 0`
  (`add_mul_mem`).
- `ClassGroup.mulEquiv : Cl(𝓞 K) ≃* Cl(B)`, for `B` TauCeti's factor ring, along `IsIntegralClosure.equiv`.
- `N : A(∅, 2) → ℚ^×/ℚ^{×2}` (the norm class) and `μ : E(ℚ)/2E(ℚ) ↪ Sel₂`, as in 9(d)(ii).

**Result** `[Lean]`.
1. `Cubic20308.norm_add_mul`: **`N(a + bθ) = a³ − 28ab² − 50b³`**. For `b ≠ 0`, `a + bθ = −b·(−a/b − θ)` and TauCeti
   gives `N(r − θ) = g(r)`; for `b = 0`, `N(a) = a³`.
2. `eq_span_sub_two_of_two_mem`: **`(θ − 2)` is the only prime above 2** (`θ³ = 2(14θ − 25)`, `N(θ − 2) = −2`).
3. `eq_of_absNorm_eq_five`: **at most one prime of norm 5.** Modulo 5, `g = X(X² + 2)`, so `θ ∈ Q`, and two such
   primes would give `Q·Q′ ∣ (5 − θ)` and `25 ∣ 35`.
4. `mk0_mul_self_eq_one`: **`[Q]² = 1`.** `θ ∈ (θ − 2)` (because `2 ∈ (θ − 2)`), so `(θ) = (θ − 2)·J` with
   `N(J) = 25`. `Q ∣ J`, since `θ ∈ Q` and `Q ∤ (θ − 2)`. So `J = Q·J′` with `N(J′) = 5`, and `J′ = Q` by 3. Hence
   `(θ) = (θ − 2)·Q²`.
5. `isSmall_of_isPrime`: **every prime of norm `≤ 31` has class `1` or `[Q]`**, by the table below and
   `isSmall_of_mem`. If `α ∈ P` and `|N(α)| = N(P)·m`, then `(α) = P·J` with `N(J) = m` (`Ideal.dvd_iff_le` and
   multiplicativity), so `[P] = [J]⁻¹`.
6. `isSmall`, `card_classGroup_le_two`: **`h(K) ≤ 2`.** Minkowski: `(2/9)√20308 < 32`. An ideal of norm `≤ 31`
   factors into primes of norm `≤ 31`, by induction on prime factors.
7. `card_selmerGroupA_empty_curve5077Model_eq`: **`#A(∅, 2) = 8·#Cl[2]`**, and `≤ 16` by 6.
8. `two_mul_card_selmerGroup₂_curve5077Model_le`: **`2·#Sel₂ ≤ #A(∅, 2)`**, so `#Sel₂ ≤ 8`. The bound
   `Sel₂ ≤ A(∅, 2)` comes from TauCeti's `a₂`-form, with `a₄ = −7` and `a₆ = 25/4` integral away from 2, and `5077`
   prime. At `(θ − 2)` it uses the parity of 9(b) with `N(θ − 2) = −2`.
9. `finrank_point_curve5077a1`: **the rank of 5077a1 is 3** (`2^{rank} ≤ 8`, `E[2] = 0`, and stage 8(b)).
10. `card_selmerGroup₂_curve5077Model_eq_eight`: **`#Sel₂ = 8`.**
11. `classNumber_factor_curve5077Model`: **`h(K) = 2`.** `16 = 2·#Sel₂ ≤ 8·#Cl[2]`, so `#Cl[2] ≥ 2`, and `≤ 2` by 6.
12. `nonempty_addEquiv_point_curve5077a1`: **`E(ℚ) ≅ ℤ³`** (torsion-free, stage 8(b)).

**What is not proved here.**
- That `(−2, 3)`, `(−1, 3)`, `(0, 2)` generate `E(ℚ)`. That is saturation (stage 2, `[script]`).
- That `Q = (5, θ)` is not principal, by an ideal-theoretic argument. Lean gets it from the count in 11; the class
  of `(0, 2)`, `−2θ = (𝔭₂²Q)²` (9(d)(i), block H), is not named.
- `Ш(5077a1)[2] = 0` as a statement about TauCeti's `Ш` (9(e)), and the analytic side (CS-R2).

**Worked example: the Lean certificate, `g(z) = z³ − 28z + 50`, Minkowski `31.67`.** Each row is a prime `P` of norm
`p`, the residue `z` of `θ`, an element `a + bθ ∈ P`, its norm, and the cofactor norm `N(J) = |N|/p` (block J asserts
every row).

| `p` | `z` | element | `N(a + bθ)` | `N(J)` | class of `P` |
|---|---|---|---|---|---|
| 2 | 0 | `θ − 2` | −2 | 1 | 1 |
| 3, 19 | — | none (no root) | — | — | — |
| 5 | 0 | `Q` | — | — | `[Q]` |
| 7 | 3 | `3 − θ` | −7 | 1 | 1 |
| 7 | 5 | `5 − θ` | 35 | 5 | `[Q]` |
| 7 | 6 | `2θ − 5` | 35 | 5 | `[Q]` |
| 11 | 10 | `7θ − 15` | 55 | 5 | `[Q]` |
| 13 | 8 | `−5 − θ` | 65 | 5 | `[Q]` |
| 17 | 9 | `5θ − 11` | 119 | 7 | `[Q]` (the 7-cofactor has residue `−11/5 ≡ 5`, so it lies in the class of `Q`) |
| 23 | 1 | `1 − θ` | 23 | 1 | 1 |
| 29 | 11 | `4θ − 15` | 145 | 5 | `[Q]` |
| 31 | 9 | `2θ + 13` | 341 | 11 | `[Q]` |
| 4, 8, 16 | — | contain 2 | — | — | `(θ − 2)` |
| 9 | — | `(3) = P·J`, `N(J) = 3` | 27 | 3 | impossible |
| 25 | — | `(5) = P·J` | 125 | 5 | `[Q]` |
| 27 | — | `P = (3)` | 27 | 1 | 1 |

The search for the rows took two lines. With `b = −1` only (`c − θ`), five residues are left without a cofactor of
known class: `(7, 6)`, `(11, 10)`, `(17, 9)`, `(29, 11)`, `(31, 9)`. Allowing `b ∈ {2, 4, 5, 7}` closes all five. No
element of norm `±25` lies in `Q` among `|a| ≤ 400`, `|b| ≤ 30`, so `[Q]² = 1` goes through `(θ) = (θ − 2)Q²`.

**Physical analogy.** A `ℤ/2` defect, like a half-integer disclination in a nematic: two of them annihilate
(`[Q]² = 1`). The ten rows show that every small defect is either trivial or this one. The descent then shows that the defect
exists. Three independent rational points need more room in `A(∅, 2)` than the units provide, and the only extra
room is the defect's.

**Ladder line.**
- **Rung.** Rung 3 of the point ladder is closed on the algebraic side in Lean: rank exactly 3, `E(ℚ) ≅ ℤ³`. Rungs
  1–3 are now exact in Lean; rung 0 waits on CS-R1.
- **Twin.** The split (S46): on `E × E′` the classes beyond `E × 0` and `0 × E′` live only in `Hom(E, E′)`, the
  cross term. Here the third point lives only in `Cl[2]`, beyond what the units see. In both, the extra class is
  invisible to the diagonal data and is forced by a count.
- **The eta quotient.** Absent.
- **Landscape.** Rank 0, 1, 2, 3 cost, in Lean: rank 0 is open (CS-R1). Rank 1 needs the real cut, rank 2 the norm
  of `−1` once `h = 1`, and rank 3 the class group, whose order the points themselves determine.

## Stage 9(e)(i) (R3, Lean): the 2-descent identity for TauCeti's `Ш`, and `Ш[2] = 0` for 389a1 and 5077a1 (27 Nov 2026)

`tau-track/TauTrack/Descent/ShaTwo.lean`, `[Lean]`. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`),
and `lake build` passes (24489 jobs). Named inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 9(e)(i)".
Numbers: the orders are those of 9(d) (`descent_389_5077.py`); no new script.

**Search first.** TauCeti (pin `522d48f`) has `WeierstrassCurve.sha` (local triviality at every place,
`Selmer/NumberField.lean`), the exact sequence `0 → E/mE → Sel_m → Ш[m] → 0` (`kummerSelmerMap_injective`,
`exact_kummerSelmerMap_selmerShaMap`, `selmerShaMap_surjective`), `finite_torsionBy_sha`,
`finite_selmerGroup_place`, the comparison `selmerGroupTwoMulEquivSelmerGroup₂` (`Selmer/EtaleTwoDescent.lean`) and
`AddSubgroup.index_range_nsmul_of_fg`. It has no statement that joins them: no order of `Ш[2]` and no count of
`Sel₂` at all places. Upstream `main` (`ac8801f`) has 207 commits since `557dcf0`. None of their titles concerns
elliptic curves, Selmer groups, `Ш` or local conditions. From Mathlib: `AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup`,
`QuotientAddGroup.quotientKerEquivOfSurjective`, `AddMonoidHom.ofInjective`, `Finite.card_le_one_iff_subsingleton`.

**Objects.**
- `K`, a number field; `Place K = HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K`, with TauCeti's completions
  `Place.Completion`; `InfCompletion w`, the completion at `.inr w`.
- `W`, an elliptic curve over `K` in the form `y² = f(x)` (`IsCharNeTwoNF`); `E(K)`, of rank `r`.
- `Sel₂(τ) ⊆ H¹(G_K, E[2])`, TauCeti's 2-Selmer group at all places, for `τ` the embeddings that define `W.sha`.
- `Sel₂ = selmerGroup₂ (𝓞 K) InfCompletion ⊆ M = A^×/A^{×2}`, the explicit 2-Selmer group, and `Ш[2]`, the 2-torsion
  of `W.sha`.

**Morphisms.**
- `δ : E(K)/2E(K) ↪ Sel₂(τ)` (the Kummer map) and `s : Sel₂(τ) ↠ Ш[2]` (from `E[2] ⊂ E`), with `ker s = im δ`.
- The cohomological descent map, an isomorphism from `Sel₂(τ∘inl) ⊓ Sel₂(τ∘inr)` onto the explicit `Sel₂`.

**Result** `[Lean]`.
1. `selmerGroup_place_eq_inf`: **`Sel_m(τ) = Sel_m(τ∘inl) ⊓ Sel_m(τ∘inr)`**: a condition at every place is a
   condition at every finite place and at every infinite place.
2. `card_selmerGroup_two_place`: **the cohomological `#Sel₂` at all places equals the explicit `#Sel₂`** at the infinite
   completions.
3. `card_selmerGroup₂_eq`: **`#Sel₂ = 2^r·#E(K)[2]·#Ш(E/K)[2]`.** Lagrange on `ker s ≤ Sel₂(τ)`, with
   `Sel₂(τ)/ker s ≅ Ш[2]` and `ker s = im δ ≅ E/2E`, and `#E/2E = 2^r·#E[2]`.
4. `sha_torsionBy_two_eq_bot`: **if `#Sel₂ ≤ 2^r·#E(K)[2]`, then `Ш(E/K)[2] = 0`.** `#E/2E > 0`, since it injects into
   the finite `Sel₂(τ)`.
5. `sha_torsionBy_two_curve389Model`, `sha_torsionBy_two_curve5077Model`: **`Ш[2] = 0` for 389a1 and 5077a1**
   (short models). The counts of 9(d)(ii)–(iii) are now stated for every family `Loc` of auxiliary local
   conditions. They used no real cut, so they hold at `InfCompletion`.

**What is not proved here.**
- `Ш(37a1)[2] = 0`. The count of 9(c) uses the real cut at `ℝ`. That cut must be carried to `InfCompletion`, which is
  `ℝ` only up to isomorphism (9(e)(ii)).
- `Ш[2] = 0` for the curves `389a1` and `5077a1` themselves, rather than their short models. TauCeti's `sha` is
  defined for a given Weierstrass equation, and the change of variables `C` acts on `H¹` through
  `E(Kˢ) ≅ (C • E)(Kˢ)`. That transport is not formalised here.
- Anything about `Ш[p]` for odd `p`, or the finiteness of `Ш`.

**Worked example: the identity on the ladder.** Each row gives the rank `r`, `#E(ℚ)[2]`, the explicit `#Sel₂`, and
`#Ш[2]` as `#Sel₂/(2^r·#E[2])`.

| curve | `r` | `#E(ℚ)[2]` | `#Sel₂` | `#Ш[2]` | status |
|---|---|---|---|---|---|
| 11a1 | 0 | 1 | 1 (stage 4(a), for 11a3, `[script]`) | 1 | Lean: CS-R1 |
| 37a1 | 1 | 1 | 2 (9(c), `[Lean]` at `ℝ`) | 1 | Lean: 9(e)(ii) |
| 389a1 | 2 | 1 | 4 (9(d)(ii), `[Lean]`) | 1 | **Lean** |
| 5077a1 | 3 | 1 | 8 (9(d)(iii), `[Lean]`) | 1 | **Lean** |
| 571a1 | 0 | 1 | 4 (`[memory]`) | 4 | `Ш` of order 4 in Cremona's tables, not checked here |

On the four rungs the count of `Sel₂` is spent entirely on points. At 5077a1, eight classes are three
independent points modulo 2, and no class is left over for `Ш`.

**Physical analogy.** Frustration. The Selmer group counts configurations that satisfy every local constraint,
place by place, like spin states that satisfy each bond of a lattice. `E/2E` counts those that come from a
global state. `Ш[2]` counts the frustrated ones: locally consistent everywhere, globally impossible. The identity
says that the local count is the global count times the number of frustrated classes. On the four rungs the
local count equals the global count, so nothing is frustrated.

**Ladder line.**
- **Rung.** Rungs 2 and 3 now carry `Ш[2] = 0` as a statement about TauCeti's `Ш`. Rung 1 follows in 9(e)(ii). At
  rung 0 the identity is the last mile of CS-R1: an explicit `Sel₂ = 1` for 11a1 would give rank 0 and `Ш[2] = 0`
  together.
- **Twin.** On a variety, the Kummer sequence `0 → Pic/2 → H²(μ₂) → Br[2] → 0` has the same shape, with the
  Brauer group in the place of `Ш`. For surfaces over `𝔽_q`, `#Br` enters the leading term at the pole (Artin–Tate,
  `[memory]`), as `#Ш` enters BSD.
- **The eta quotient.** Absent.
- **Landscape.** At ranks 2 and 3, `Ш[2] = 0` is the strongest unconditional statement about `Ш`: finiteness of `Ш`
  is not known for any curve of analytic rank `≥ 2` (`[memory]`). That is the wall of stage 12 (CS-R2).

## Stage 9(e)(ii) (R3, Lean): `Ш(37a1)[2] = 0`, and `(0, 0)` generates `E(ℚ)/2E(ℚ)` (27 Nov 2026)

`tau-track/TauTrack/Descent/ShaTwo.lean`, `[Lean]`. Standard axioms only, and `lake build` passes (24489 jobs). Named
inputs: none. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 9(e)(ii)". Numbers: `descent_37a.py`, new block K (the
Lean certificate, asserted).

**Search first.** TauCeti (pin `522d48f`; upstream `main` `ac8801f`, unchanged on elliptic curves since 9(e)(i))
transports an explicit local condition only along a surjective `algebraMap` (`range_μ_of_surjective_algebraMap`).
It has no transport along an isomorphism `ℚ_∞ ≅ ℝ`. It does have transitivity of restriction in towers,
`pointRes_pointRes_eq_zero_iff` (`GaloisCohomology/Tower.lean`), and that is enough: the transport is done in
cohomology. From Mathlib: `InfinitePlace.Completion.extensionEmbeddingOfIsReal`, `Rat.isReal_infinitePlace`,
`RingHom.ext_rat`, `Nat.card_eq_two_iff'`. From TauCeti, for the generator: `μ₀_two_nsmul`, `localRes_μX`,
`evalM_μX_of_ne`, `powMonoidHom_two_range_mk_eq_one_iff_pos_real`.

**Objects.**
- `ℚ_∞ = InfCompletion Rat.infinitePlace`, TauCeti's completion of `ℚ` at its infinite place, and `ℝ`. They are
  joined by Mathlib's embedding `ℚ_∞ → ℝ` (an isomorphism, though only the map is used).
- `W = curve37Model : y² = x³ − x + 1/4`, and `P = (0, 1/2)` on it (`(0, 0)` on 37a1).
- `Sel₂` at a family of fields, cohomological (`H¹(G_ℚ, E[2])`) or explicit (`⊆ M = A^×/A^{×2}`), as in 9(e)(i).
- `e ≈ 0.2696`, the middle real root of `x³ − x + 1/4`.

**Morphisms.**
- Restriction `H¹(G_ℚ, E) → H¹(G_{ℚ_∞}, E) → H¹(G_ℝ, E)`. The composite is restriction to `ℝ` (TauCeti).
- `μ : E(ℚ) → M` (the `x − T` map, [the "descent map" of Cassels]), with `μ(2Q) = 1`. Also `res : M → M_ℝ` and
  `ev_e : M_ℝ → ℝ^×/ℝ^{×2} = {±1}` (the sign at `e`).

**Result** `[Lean]`.
1. `selmerGroup_le_of_tower`: **Selmer for a family of fields implies Selmer for any family over it.** If a class
   restricts to zero over `ℚ_∞`, it restricts to zero over `ℝ`.
2. `card_selmerGroup₂_le_of_tower`: **`#Sel₂` at the infinite completions is at most `#Sel₂` at any family over
   them.** Both are orders of cohomological groups (TauCeti's comparison), and 1 gives the inclusion.
3. `sha_torsionBy_two_curve37Model`: **`Ш(37a1)[2] = 0`.** `#Sel₂(ℚ_∞) ≤ #Sel₂(ℝ) ≤ 2 = 2¹·1` (9(c)), and 9(e)(i).
4. `two_nsmul_ne_point37`: **`(0, 1/2) ∉ 2E(ℚ)`.** `μ(P) = [0 − T]`, and `ev_e(res μ(P)) = [0 − e] = −1`, since
   `e > 0`. But `μ(2Q) = 1`.
5. `eq_zero_or_eq_point37`: **`E(ℚ)/2E(ℚ) = {0, [P]}`.** It has order `2¹·1 = 2` (9(e)(i)), and `[P] ≠ 0` by 4.

**What is not proved here.**
- That `(0, 0)` generates `E(ℚ)`, rather than a subgroup of odd index. That is saturation at odd primes (heights;
  stage 2 `[script]`, stage 12).
- `Ш(37a1)` beyond its 2-torsion. Gross–Zagier–Kolyvagin give `Ш(37a1)` finite and trivial (`[source, P]`); no Euler
  system is formalised here.
- The statements for the minimal model 37a1 itself, rather than the short model (ledger, stage 15).

**Worked example: the sign that decides.** `f(x) = x³ − x + 1/4`; `f(1/4) = 1/64 > 0 > −37/512 = f(3/8)`.

| root of `f` | value | sign of `0 − T` | sign of `θ² − 3 = 4T² − 3` |
|---|---|---|---|
| `e₁` | `−1.1071599` | `+` | `+` |
| `e₂` (Lean: `∈ [1/4, 3/8]`) | `0.26959444` | `−` | `−` |
| `e₃` | `0.83756544` | `−` | `−` |

The two columns agree: `[0 − T] = [θ² − 3] = [ε₂]`, the class of 9(a), block H. Its sign at the smallest root is `+`.
So it passes the real local condition, as a point class must, and is still not a square. Lean reads the class off
the middle root alone.

**Physical analogy.** A defect detected by a probe at one site. The class `[0 − T]` looks trivial at the
smallest root, where the real local condition looks. At the middle root it reads `−1`, a sign no square can
have. One reading at one site separates the point from every doubled point.

**Ladder line.**
- **Rung.** Rung 1 now has, in Lean: rank 1, `E(ℚ) ≅ ℤ`, `#Sel₂ = 2`, `Ш[2] = 0` and the generator class modulo 2.
  With 9(e)(i), rungs 1–3 all carry `Ш[2] = 0`. Stage 9 is complete. Rung 0 waits on CS-R1, which can now make its
  real cut at `ℝ` and transport it by 2.
- **Twin.** Stage 5(b): on `E × E′`, classes of `NS` are told apart by the intersection form `U ⊕ (Hom, −2·deg)`.
  Here classes of `E/2E` are told apart by signs at the real roots. Both are detections by pairing with test
  objects: the sign at `e` pairs `M_ℝ` with the root `e`, as `(D · D′)` pairs two divisors.
- **The eta quotient.** Absent at 37 here. At 37 the eta quotient `(η(z)/η(37z))^{r_37}` governs the cuspidal
  group (stage 6), which is disjoint from `E(ℚ) ≅ ℤ`: 37a1 has no torsion.
- **Landscape.** Rank 1 is where Gross–Zagier and Kolyvagin reach. `Ш(37a1)` is trivial by their theorems
  (`[source, P]`), and Lean has its 2-part by descent alone.

## Stage 10(a) (T2, by script): codimension 2 on `Eⁿ`: the counts, the span by products of divisors, and the pole at `s = 3` (27 Nov 2026)

`scripts/numerics/codim2_powers.py`, `[script]`, 10 seconds, asserting (A–D); `docs/NUMERICS.md`. Named inputs:
none. No Lean (10(b)). Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 10(a)". Physics: the unpublished notes on physical parallels, A19.

**Search first.** TauCeti (pin `522d48f`; upstream `main` `ac8801f`, unchanged) has Hodge structures, mixed Hodge
structures and the Deligne torus (`Geometry/Hodge/`, `Algebra/AlgebraicGroup/DeligneTorus/`). It has no Hodge group
of an abelian variety and no count of Hodge classes on a product. Exterior powers of Hodge structures are stage 13's
CS5. Mathlib has the exterior algebra and no Hodge classes. Ours: S43 `HodgeConjectureFor` and
`hodgeConjectureFor_iff_finrank` (the statement and its dimension form); S47 `divisorAlg_le_hodge` (products of
divisors are Hodge, for any complex structure); S48 stage 11(a) (`θ^c/c!` primitive); S43's four curves on
`E_i × E_i` (the case `n = 2` in degree 2). Sources: `docs/batches/S51-sources.md`, rows T2.

**Objects.**
- `E` an elliptic curve over `ℚ`, and `V = H¹(E, ℚ) = ℚx ⊕ ℚy`. By Künneth `H^k(Eⁿ, ℚ) = Λ^k(V ⊗ ℚⁿ)`, with
  `x_j, y_j` the classes of the `j`-th factor.
- The **Hodge group** `Hg(E)`: the smallest algebraic group over `ℚ` whose real points contain the circle of the
  complex structure. It is `SL(V)` for `E` without CM, and the norm-one torus `U(1)` of `ℚ(i)` for `E_i`. It acts
  diagonally on `V ⊗ ℚⁿ`, and `Hg(Eⁿ) = Hg(E)` (`[source, S]`, Gordon's survey). The Hodge classes in `H^{2k}` are
  its invariants.
- **Divisor classes** (Hodge classes in `H²`). Without CM: `ω_{jk} = x_j∧y_k + x_k∧y_j` (`j ≤ k`), `n(n + 1)/2` of
  them. `ω_{jj}/2` is the class of the divisor `{point}` in the `j`-th factor, and `ω_{jk}` comes from the diagonal
  of factors `j` and `k`. For `E_i`, also `x_j∧x_k + y_j∧y_k` (`j < k`), from the graph of `[i]`: `n²` in all. At
  `n = 2` these are S43's four curves.
- At a good prime `p`, `a_p`, and the trace of `Frob_p` on `H⁴(Eⁿ)`.

**Morphisms.**
- The Lie algebra of `Hg` acting by derivations: `e : y ↦ x` and `f : x ↦ y` without CM; `J : x ↦ y, y ↦ −x` for
  `E_i`. A connected group in characteristic 0 has the common kernel of its Lie algebra as its invariants.
- The cup product `Λ² ⊗ Λ² → Λ⁴`: products of divisors.
- Reduction of an integer matrix modulo `p = 2³¹ − 1`, which can only lower its rank.

**Result** `[script]`.

| `n` | divisors, no CM | `Hdg⁴`, no CM `= n²(n² − 1)/12` | divisors, `E_i` | `Hdg⁴`, `E_i` `= C(n, 2)²` | `(d₀, d₂, d₄)` | `dim H⁴` |
|---|---|---|---|---|---|---|
| 2 | 3 | 1 | 4 | 1 | `(1, 0, 0)` | 1 |
| 3 | 6 | 6 | 9 | 9 | `(6, 3, 0)` | 15 |
| 4 | 10 | 20 | 16 | 36 | `(20, 15, 1)` | 70 |
| 5 | 15 | 50 | 25 | 100 | `(50, 45, 5)` | 210 |
| 6 | 21 | 105 | 36 | 225 | `(105, 105, 15)` | 495 |

1. **The counts (A).** In `Λ^k` the weight `a − b` (`a` classes `x`, `b` classes `y`) has multiplicity
   `m_{a−b} = Σ C(n, a)·C(n, b)`. The `SL₂`-invariants number `m₀ − m₂`, and the `U(1)`-invariants `m₀`. In degree 4
   these are **`C(n, 2)² − n·C(n, 3) = n²(n² − 1)/12`** (Tate's count) and **`C(n, 2)²`**, for `n ≤ 12`. In degree
   `2k` they are the Narayana number `C(n + 1, k)·C(n + 1, k + 1)/(n + 1)` and `C(n, k)²`. The totals are the
   Catalan number `C_{n+1}` and `C(2n, n)`. Odd degrees carry none.
2. **The span (B).** For `n ≤ 6`, in both cases, the products `ω ∧ ω′` of a basis of divisor classes are killed
   by the derivations, exactly over `ℤ`. Their rank over `𝔽_p` equals the dimension over `𝔽_p` of the kernel, and
   both equal the count. Since `rank_p ≤ rank_ℚ` for an integer matrix,
   `count = rank_p(products) ≤ rank_ℚ(products) ≤ dim_ℚ(kernel) ≤ dim_p(kernel) = count`. So **over `ℚ` the products
   of divisors span the Hodge classes of `H⁴(Eⁿ)`**, of the dimension of 1.
3. **Frobenius, exactly (C).** On `H¹(E)` Frobenius has characteristic polynomial `T² − a_pT + p`, so on `H⁴(Eⁿ)`
   its trace is `[u⁴](1 + a_pu + pu²)ⁿ`. At every good `p < 10⁵`, for 11a1 and `E_i` and `n ≤ 6`, this equals
   **`d₀p² + d₂p(a_p² − p) + d₄(a_p⁴ − 3a_p²p + p²)`**, with `(d₀, d₂, d₄) = (m₀ − m₂, m₂ − m₄, m₄)`. So
   `L(H⁴(Eⁿ), s) = ζ(s − 2)^{d₀}·L(Sym²E, s − 1)^{d₂}·L(Sym⁴E, s)^{d₄}`, up to finitely many factors (`[hand]`: the
   `SL₂`-decomposition of `Λ⁴(V ⊗ ℚⁿ)`). For 11a1 the pole at `s = 3` has order `d₀`, given that `L(Sym²E, 2)` and
   `L(Sym⁴E, 3)` are finite and nonzero (the edge of the critical strip; Gelbart–Jacquet, Kim–Shahidi,
   `[source, S]`). For `E_i` the symmetric powers split (`[hand]`):
   - `Sym²V = Ind(ψ²) ⊕ χ₋₄(−1)`;
   - `Sym⁴V = Ind(ψ⁴) ⊕ Ind(ψ²)(−1) ⊕ ℚ(−2)`.

   So over `ℚ` the order of the pole is `d₀ + d₄ = (C(n, 2)² + C(n, 2))/2`. Over `ℚ(i)` it is `C(n, 2)²`.
4. **The means (D)** of `tr_p/p²` over the primes `2 < p < 10⁵`, against five standard errors:

   | `n` | 11a1 (expected `d₀`) | `E_i`, `p ≡ 1 (mod 4)` (expected `C(n, 2)²`) | `E_i`, all `p` (expected `d₀ + d₄`) |
   |---|---|---|---|
   | 3 | `5.974` (6, tol `0.153`) | `9.004` (9, tol `0.307`) | `5.994` (6, tol `0.217`) |
   | 4 | `19.863` (20, tol `0.768`) | `36.014` (36, tol `1.639`) | `20.968` (21, tol `1.121`) |
   | 5 | `49.576` (50, tol `2.312`) | `100.032` (100, tol `5.138`) | `54.899` (55, tol `3.444`) |

**What is not proved here.**
- The span for `n ≥ 7`, and the Hodge conjecture for `Eⁿ` in other codimensions. Both are theorems (Tankeev;
  Murasaki 1969; Murty 1990; `[source, S]` through Gordon's survey), and the script checks only codimension 2 for
  `n ≤ 6`.
- `Hg(Eⁿ) = Hg(E)`: cited, not checked.
- The `L`-function identity is checked on traces at `p`, not on whole Euler factors. Non-vanishing at the edge is
  cited.
- The means are statistics, not proofs. Sato–Tate for 11a1 is a theorem (Barnet-Lamb, Geraghty, Harris, Taylor,
  2011, `[source, S]`), and for `E_i` it is Hecke's equidistribution.

**Worked example: `n = 3`.**
- **Weights.** `Λ⁴(V ⊗ ℚ³)` has dimension 15, with weights `−2` (3 times), `0` (9 times) and `+2` (3 times).
- **Without CM.** `9 − 3 = 6` invariants, `= 9·8/12`. The six divisor classes `ω_{jk}` give 21 products, and these
  span exactly a 6-dimensional space.
- **`E_i`.** All 9 weight-zero vectors are invariant, and the 45 products of the nine divisor classes span them.
- **Frobenius for 11a1 at 3** (`a₃ = −1`). `[u⁴](1 − u + 3u²)³ = 36 = 6·9 + 3·3·((−1)² − 3)`. So
  `L(H⁴(E³), s) = ζ(s − 2)⁶·L(Sym²E, s − 1)³`, with no `Sym⁴` until `n = 4`.
- **Frobenius for `E_i`.**
  - At 5 (`a₅ = −2`): `[u⁴](1 − 2u + 5u²)³ = 135 = 6·25 + 3·5·(4 − 5)`.
  - At 3 (inert, `a₃ = 0`): `[u⁴](1 + 3u²)³ = 27`, so `tr/p² = 3 = C(3, 2)`. This is the trace of complex
    conjugation on the nine classes, so six of them are defined over `ℚ`. The means: `9.004` at the split primes,
    and `5.994 ≈ (9 + 3)/2` over all.

**Physical analogy** (the unpublished notes on physical parallels, A19). `Λ^{2k}(V ⊗ ℚⁿ)` is the space of `2k`
spin-½ fermions on `n` orbitals, with `V` the spin doublet. The Hodge classes without CM are the total-spin
singlets. Their number is the Weyl–Paldus count of singlet configuration state functions, which is the Narayana
number. The divisor classes are the singlet pair creators, and "products of divisors span" says that every
four-fermion singlet is a sum of products of two singlet pairs. Complex multiplication breaks `SU(2)` to the
`U(1)` of `S_z`, and the Hodge classes become all the `S_z = 0` states: `C(n, k)²` of them, `k` up and `k` down.

**Ladder line.**
- **Rung.** The cycle ladder goes from codimension 1 (`ρ = 2, 3, 4` on `E × E′`, stages 3 and 5) to codimension 2
  on `Eⁿ`. The counts are `1, 6, 20, 50, 105` without CM and `1, 9, 36, 100, 225` for `E_i`, and each is
  spanned by products of rung-1 classes.
- **Twin.** On the point ladder the rank is the order of the zero of `L(E, s)` at the centre: the multiplicity of
  the trivial representation in `Ext¹`. Here `d₀` is the order of the pole of `L(H⁴, s)` at the edge: the
  multiplicity of `ℚ(−2)` in `H⁴`. At `n = 4` the first `Sym⁴` factor enters, and with it the automorphy of
  `Sym⁴` (Kim–Shahidi) as an input to the count. On the point side the twin input is the modularity of `E`.
- **The eta quotient.** 11a1 is `X₀(11)`. The `Sym²` factor at `s − 1 = 2` is, up to `π`-powers and the level,
  the Petersson norm `(f, f)` of `f = η(z)²η(11z)²` (Shimura, Sturm, `[memory]`): the same `(f, f)` as in S48
  stage 8(a)'s Gross–Zagier formula. So the edge value that makes the pole exactly `d₀` is a norm of the
  eta-product form.
- **Landscape.** For products of elliptic curves the Hodge conjecture is a theorem, by divisors. This rung is a
  check of a known theorem. The standard place where products of divisors fail to
  span is a Weil-type abelian fourfold (Weil 1977). Stage 13 goes there, with Markman's theorem (S48) as the known
  case.

## Stage 10(b) (T2, Lean): codimension 2 on `E²` and `E³`, with and without CM (27 Nov 2026)

`tau-track/TauTrack/HodgeOnPowers/CodimTwo.lean`, `[Lean]`, standard axioms, 49 seconds to build. Certificates:
`scripts/numerics/codim2_lean_certs.py` (asserting; `docs/NUMERICS.md`). Named inputs: none. Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 10(b)".

**Search first.** Mathlib has `Basis.ExteriorAlgebra` (basis by finite sets, sign `permOfDisjoint`); TauCeti (pin `522d48f`, upstream `ac8801f`) has Hodge
structures but no exterior powers of them (CS5). S47 has `hodgeSubalgebra` (circle-fixed, over `ℝ`) and
`divisorAlg_le_hodge`. None computes a dimension. So this stage works in coordinates and records the bridge.

**Objects.**
- `Λ^k ℚ^{2n}` in coordinates: a basis vector `e_S` is a bitmask `S` with `k` bits (bit `2j` is `x_j`, bit `2j + 1`
  is `y_j`); `N = C(2n, k)` coordinates in increasing order of masks.
- The derivation `D` of an operator `e_s ↦ c(s)·e_{π(s)}` (`derMat`), and the wedge product (`wedge`).
- `hodgeNoCM n k N`: killed by `e : y ↦ x` and `f : x ↦ y`. `hodgeCM n k N`: killed by `J : x ↦ y, y ↦ −x`.
- Divisor classes `x_j ∧ y_j`, `x_j ∧ y_k + x_k ∧ y_j`, and for CM `x_j ∧ x_k + y_j ∧ y_k`; their products.

**Morphisms.** The cast `ℤ → ℚ` on matrices; the matrix of a certificate as a linear map.

**Result** `[Lean]`.
- `ker_eq_range_of_cert`: if `M·B = 0`, `C·B = d·1`, `d·1 − B·C = X·M`, `d ≠ 0` over `ℤ`, then over `ℚ`
  `ker M = range B` and `B` is injective. `eq_span_of_cert` adds: if every given vector is in `ker M` and the
  columns of `B` are among them, `ker M` is their span, of dimension `r`.
- Eight theorems, `hodge{NoCM,CM}_{two,three}_{two,four}`:

| | degree 2 (divisors) | degree 4 (products) |
|---|---|---|
| `E²`, no CM | 3 | 1 |
| `E²`, `E_i` | 4 | 1 |
| `E³`, no CM | 6 | 6 |
| `E³`, `E_i` | 9 | 9 |

**What is not proved here.** That the coordinate model is Mathlib's exterior algebra (ledger); that these kernels
are the Hodge classes (`Hg(E) = SL₂` or `U(1)` and invariants = Lie kernel, `[source, S]`); `n = 4` (script only).

**Worked example: `E_i²` in degree 2 is S43's four curves.** With S47's `Je₁ = e₃`: `E × 0 = x₀ ∧ y₀`,
`0 × E = x₁ ∧ y₁`, `Δ = (x₀ + x₁) ∧ (y₀ + y₁) = x₀y₀ + x₁y₁ + ω₀₁`, `Γ_i = x₀y₀ + x₁y₁ − η₀₁`. Lean's four classes
`x₀y₀, x₁y₁, ω₀₁, η₀₁` span the same space, and `hodgeCM_two_two` says it is all of the Hodge classes, of
dimension 4. In degree 4 on `E³` without CM: 36 products, of which six (`sel3_4`) form a basis with `d = 1`.

**Physical analogy** (A19). The certificate is a statement about singlets: every four-fermion spin
singlet on three orbitals is a combination of six products of singlet pairs, and none is missing.

**Ladder line.**
- **Rung.** Codimension 2 on the cycle ladder is now in Lean for `n ≤ 3`; `n = 3` is the first case where products
  of divisors are not just powers of `θ`.
- **Twin.** On the point ladder, the Lean ranks of stage 9 are also certified counts (Selmer bounds against explicit
  points); both rungs are dimension equalities proved by a squeeze between a lower and an upper certificate.
- **The eta quotient.** Absent here.
- **Landscape.** A known theorem (Tankeev, Murasaki, Murty) checked formally at small `n`.

## Stage 10(c) (T2, script): codimension 3 on `E⁶`, and the integral index (27 Nov 2026)

`scripts/numerics/codim3_index.py`, `[script]`, asserting, 20 seconds. Outline: `docs/PROOF-OUTLINES.md`, "S51 stage
10(c)" (added in stage 16).

**Objects.** As in 10(a): `Λ^{2k} ℤ^{2n} = H^{2k}(Eⁿ, ℤ)`; the Hodge classes are the common kernel of `e, f` (no CM) or
`J` (`E_i`). `Hdg^{2k}_ℤ` is the kernel inside the integer lattice, which is saturated: an integer vector that is a
rational combination of Hodge classes is Hodge. NS(Eⁿ) is the integral kernel in degree 2 (Lefschetz (1, 1)).
**Morphisms.** The wedge product `Hdg² × ⋯ × Hdg² → Hdg^{2k}`.

**Result** `[script]`.
- **Over `ℚ`, every rung up to `E⁶`.** Products of `k` divisor classes span `Hdg^{2k}(Eⁿ)` for every `2k ≤ n ≤ 6`, by the
  10(a) squeeze (a random projection over `𝔽_p` keeps the lower bound). At `E⁶`, codimension 3: dimension
  `N(7, 4) = 175` (no CM) from 2625 triple products, `C(6, 3)² = 400` (`E_i`) from 14040.
- **Over `ℤ`, codimension 2.** For `n = 2, 3, 4`, both cases, the `ℤ`-span of products of a `ℤ`-basis of NS has index 1 in
  `Hdg⁴(Eⁿ, ℤ)` (the product of the elementary divisors of the generator matrix, by exact Smith normal form; the
  routine is self-tested on four lattices of known index). Adding the divided squares `D²/2` changes nothing.

**Worked example.** `E²` without CM: `Hdg⁴_ℤ = ℤ·x₀y₀x₁y₁`, the class of a point, and it is the product of the two
fibres `x₀y₀ · x₁y₁`: index 1. On `E⁴` without CM: 20 integral Hodge classes in `Λ⁴ℤ⁸` (`70` coordinates), and the
`55` products of the `10` NS classes generate them with no index.

**Physical analogy** (A19). The integral statement says the singlet sector of four fermions on up to four
orbitals is generated over the integers by products of singlet pairs, with no fractional combinations needed.

**Ladder line.**
- **Rung.** The cycle ladder on `Eⁿ` is now settled by products of divisors in every degree up to `n = 6` over `ℚ`, and
  in codimension 2 up to `n = 4` over `ℤ`. Stage 10 is complete; above this the next rungs are the Weil classes (13).
- **Twin.** On the point ladder the integral question is the index of a basis in `E(ℚ)` (saturation, stage 2); here
  it is the index of products in `Hdg_ℤ`. Both indices are 1.
- **The eta quotient.** Absent here.
- **Landscape.** Known theorems over `ℚ` (Tankeev, Murasaki, Murty).

## Stage 11 (R4, Lean): the analytic half for 37a1 (27 Nov 2026)

`tau-track/TauTrack/BirchSwinnertonDyer/AnalyticRank37.lean`, `[Lean]`, standard axioms. Witness for the local input:
`scripts/numerics/a37_nonsplit.py`. Named inputs: `Modularity37` (`docs/batches/S51-inputs.md`, row 11). Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 11".

**Search first.** TauCeti (pin `522d48f`) already has the functional equation at level `N`
(`frickeCompletedL_functional_equation`), the sign `i^k ε_N` (`LFunction/Sign.lean`), `w ≠ 1 ⇒ L(f, k/2) = 0`
(`L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul`), the parity `(−1)^r = i^k ε_N(f)` (`LFunction/Parity.lean`),
Atkin–Lehner signs (`AtkinLehner/Sign.lean`) and `a_p = −ε_p·p^{(k−2)/2}` at `p ∥ N`
(`Newforms/BadPrime/AtkinLehner.lean`). So the first half of R4 is TauCeti's; this stage assembles the second.

**Objects.**
- A **newform** (primitive Hecke eigenform) `f` of level `N`, weight `k`: TauCeti's `Newform N k`, with `q`-expansion
  `Σ a_n qⁿ`, `a_1 = 1`; `χ = 1` means it lives on `Γ₀(N)`.
- Its **analytic rank**: the order of vanishing of Mathlib's entire `L(f, s)` at the centre `s = k/2`.
- The **Fricke involution** (Atkin–Lehner `W_N`, `z ↦ −1/(Nz)`), with eigenvalue `ε_N(f) = ±1`; the **root number**
  (sign of the functional equation) is `i^k ε_N`.
- `E37Q`: 37a1 over `ℚ`, `y² + y = x³ − x`; `E37Q.LFunction`: Mathlib's Euler product of local factors.
**Morphisms.** `f ↦ W_N f` (an involution of the new space); the Mellin transform `f ↦ Λ_N(s, f)`; a continuation
`F` of the Dirichlet series of `E`, compared with `L(f, s)` by modularity.

**Result** `[Lean]`.
- `odd_analyticRank_of_coeff_prime_eq_neg_one`: level `p` prime, weight 2, `χ = 1`, `a_p(f) = −1` ⇒ the analytic rank
  is odd. (`a_p = −ε_p`; `ε_p = ε_N` since `N = p`; `(−1)^r = i²·ε_N = −1`.)
- Under `Modularity37`: `analyticOrderNatAt_eq` (every continuation's order at 1 is `f`'s analytic rank),
  `analyticOrder_odd_37a1`, and `finrank_le_analyticOrder_37a1`: **`rank E(ℚ) ≤ ord_{s=1} L(E, s)`**, with the
  rank 1 of stage 9(c).

**What is not proved.** `ord ≤ 1` (Gross–Zagier, Kolyvagin); the input itself (CS-L37).

**Worked example.** At 37 the reduction of `y² + y = x³ − x` is a node at `(5, 18)`; its tangents have slopes
`(−1 ± √23)/2`, and 23 is not a square mod 37, so the node is non-split: `#Ẽ(𝔽₃₇) = 39 = 37 + 2`, `a₃₇ = −1`. Then
`ε₃₇ = −a₃₇ = +1`, the root number is `i²·(+1) = −1`, and `L(E, s)` vanishes to odd order; numerically
`L(E, 1) = 0` and `L′(E, 1) = 0.30599977…` (stage 2), order exactly 1, matching the Lean rank 1.

**Physical analogy.** The Fricke involution is a parity operator (`z ↦ −1/(Nz)`, a reflection of the
strip across `|z| = 1/√N`); an odd state has a node at the reflection's fixed point, as `L(E, s)` has a zero at the
centre.

**Ladder line.**
- **Rung.** Rank 1 on the point ladder now has both inequalities' easy halves in Lean: `rank = 1` (9(c)) and
  `ord ≥ 1` (here, from modularity). The missing piece is `ord ≤ 1`.
- **Twin.** On the cycle ladder the parity has no analogue at the edge: poles there are forced by algebraic classes
  (`Hom`), zeros at the centre by the sign (`Ext¹`); the sign is the one place the functional equation decides a rank.
- **The eta quotient.** Absent: no eta quotient lies in `S₂(Γ₀(37))` (Rouse–Webb, stage 0(b)), which is why the newform
  has to come in as an input.
- **Landscape.** At 11 the sign is `+1` (`a₁₁ = +1`, split) and `L(f, 1) ≠ 0` is proved (S48); at 37 it is `−1`.

## Stage 12(A) (R5, script): the Heegner wall at 389, exactly (27 Nov 2026)

`scripts/numerics/heegner_389a.py`, `[script]`, mpmath at 34 digits, 7 seconds, asserting. Adapted from S48 8(b)'s
`heegner_37a.py`.

**Objects.**
- `X₀(389)`, the modular curve (pairs of elliptic curves with a cyclic 389-isogeny); `φ : X₀(389) → E`, the **modular
  parametrisation**, here `φ(τ) = Σ (a_n/n) qⁿ` into `ℂ/Λ_E`.
- `K = ℚ(√−d)` with 389 split; its **Heegner points** `τ = (−b + √−d)/(2a)`, `389 ∣ a`, one per ideal class; their
  images lie in `E(H)`, `H` the Hilbert class field (`[source, P]`, Gross–Zagier).
- `y_K = Σ_j φ(τ_j)`, the **trace** to `E(K)`.
**Morphisms.** `φ`; the trace `E(H) → E(K)`; the height `ĥ`.

**Result** `[script]`.
- **A.** The periods of `f` along ten elements of `Γ₀(389)` lie in `Λ_E` (from the curve by the AGM) with integer
  coordinates and generate it.
- **B.** For each of the 19 fundamental discriminants `−d ≥ −120` with 389 split (`h` from 1 to 10): `y_K = 0` in
  `ℂ/Λ_E` (both coordinates integers to `10⁻²⁰`). For `h ≥ 2`, one Heegner point alone is at distance `> 6·10⁻⁵` from
  every torsion point of order `≤ 1000`.

**Why it must be so** (`[source, P]` Gross–Zagier, with `[hand]` for the count): `ĥ(y_K) = c·L′(E/K, 1)` with `c ≠ 0`,
and `L(E/K, s) = L(E, s)·L(E_{−d}, s)`. Here `ord L(E, s) = 2` (even sign, `a₃₈₉ = +1`; `L(E, 1) = 0`, stage 7) and the
sign over `K` is `−1`, so `ord L(E/K) ≥ 3`: `L′(E/K, 1) = 0`, `y_K` torsion, and `E(K)_tors = 0` here.

**Worked example.** `d = 7`, `h = 1`: the one Heegner point `τ = (−b + √−7)/778` maps to `0 ∈ E(K)`. At 37a1 the same
construction gives `P₇ = b(7)·(0, 0) ≠ 0` (S48 8(b)): one rank lower, the point is there.

**Physical analogy.** Destructive interference: each Heegner point is a non-zero amplitude, and the sum
over the class group (a discrete Fourier mode at the trivial character) cancels exactly.

**Ladder line.**
- **Rung.** Rank 2 on the point ladder: the one explicit construction of rational points from modular curves stops
  here, as the theory says. This is the wall, seen exactly.
- **Twin.** On the cycle ladder the analogous wall is the Weil classes (stage 13): products of divisors span every
  Hodge class up to codimension 3 on `E⁶` (stage 10), and the constructions stop where the classes are no longer
  products.
- **The eta quotient.** Absent: no eta quotient at 389 (Rouse–Webb, stage 0(b)).
- **Landscape.** At 11 (rank 0) the Heegner traces are torsion for the opposite reason (`L(E, 1) ≠ 0` makes the
  twist's sign carry the zero; S48 stage 1).

## Stage 11 addendum (b) (Lean): statements of the generalised conjecture (27 Nov 2026)

`tau-track/TauTrack/BirchSwinnertonDyer/GeneralisedStatements.lean`, `[Lean]`, standard axioms. Asked by the author (27 Nov 2026): what the
generalised version of BSD is, and whether any statements related to it can be filled in. Named inputs: none; the
conjecture's centre clause appears only as an antecedent (`docs/batches/S51-inputs.md`, row 12). Outline:
`docs/PROOF-OUTLINES.md`, "S51 stage 11, addendum (b)".

**Search first.** No library has Chow groups, Bloch–Kato Selmer groups, Kuga–Sato varieties, symmetric-power or
triple-product `L`-functions (grep of Mathlib and TauCeti at the pin for `Chow`, `BlochKato`, `Beilinson`, `Kuga`,
`tripleProduct`, `Sym`). TauCeti has `Point.toClassEquiv : W.Point ≃+ Additive (ClassGroup W.CoordinateRing)`
(surjectivity by a genus-one Riemann–Roch argument, ported from AINTLIB) and `isDedekindDomain_coordinateRing`;
S41 has `HasPoleOfOrder` and the local Rankin–Selberg identities.

**Objects.**
- A **motive** `M = H^{2k−1}(X)(k)` for a smooth projective `X` over `ℚ` (here only its `L`-function enters).
- The **Chow group** `CH^k(X)`: cycles of codimension `k` modulo rational equivalence; `CH^k(X)_hom` the ones whose
  cohomology class is `0` (null-homologous). For `X = E`, `k = 1`: `CH¹(E)_hom = Pic⁰(E) = E(ℚ)` (Abel–Jacobi).
- The **ideal class group** `Cl(ℚ[E])` of the coordinate ring of the affine curve `E ∖ O` (a Dedekind domain).
- `CentreClause F s₀ CH`: `ord_{s₀} F = rank_ℤ CH`, for any abelian group `CH`.
- The **triple product** `f ⊗ f ⊗ f`, Euler factor of degree 8; **`Sym³ f`**, degree 4.
- `lambdaFourLocal n α β X`: `det(1 − X·Frob | Λ⁴H¹(Eⁿ))`, the product over the 4-element subsets of coordinates.
**Morphisms.** `toClassEquiv : E(ℚ) ≃+ Cl(ℚ[E])` (a point `P` goes to the class of the ideal `⟨X − x, Y − y⟩`); the
grouping of 4-subsets by their number of `x`-coordinates (`Finset.prod_comp`).

**Results** `[Lean]`.
1. `centreClause_classGroup_iff`, `centreClause_classGroup`: BSD's rank clause for `E` is the
   centre clause with `CH = Cl(ℚ[E])`. `centreClause_witness`, `not_centreClause_witness`: the clause can hold and
   can fail.
2. `exists_not_isTorsion_of_centreClause`: an odd order gives an element of infinite order.
   `exists_not_isTorsion_of_rootNumber_eq_neg_one` (every level `N`, weight `k`, trivial character, `i^k ε_N = −1`)
   and `exists_not_isTorsion_of_coeff_prime` (prime level, `a_p = i^k p^{(k−2)/2}`): **under the centre clause, a
   cycle of infinite order exists.** At `k = 4` the group meant is the `f`-part of `CH²(W₂)_hom` of the Kuga–Sato
   threefold, where Heegner cycles live (Nekovář 1995, S.-W. Zhang 1997, `[source, P]`, not yet regraded).
3. `tripleProduct_local`: `∏(1 − e_i e_j e_l X) = Sym³(X)·((1 − αβ·αX)(1 − αβ·βX))²`.
4. `lambdaFourLocal_three`: `det(1 − X·Frob | H⁴(E³)) = (1 − (αβ)²X)^{dim Hdg⁴(E³)}·(Sym²(αβX))³`, the exponent
   being `finrank ℚ (hodgeNoCM 3 4 15)`, which `HodgeOnPowers/CodimTwo.lean` proves is 6. `lambdaFourLocal_four`: exponents
   `20, 15, 1` (the `d₀, d₂, d₄` of stage 10(a)).
5. `hasPoleOfOrder_zeta_pow_mul`: `ζ(s − 2)^d·G(s)` has a pole of order exactly `d` at `s = 3` if `G` is continuous
   at 3 with `G(3) ≠ 0`.

**What is not proved.** Any instance of the centre clause beyond what BSD-type theorems give; Chow groups in
codimension `≥ 2`; the Euler products of 3 and 4 (no `L(Sym^m, s)`: Search first, above); the bad-prime factors.

**Worked example.** At `p = 5` on 11a1, `a₅ = 1`, so `α, β = (1 ± √−19)/2`, `αβ = 5`, `α² + β² = a² − 2p = −9`. In
the degree-15 polynomial `det(1 − X·Frob | H⁴(E³))` the factor `(1 − 25X)` occurs `9` times (the subsets with two
`x`'s and two `y`'s, `3·3 = 9`): `6` of them are the edge factor `ζ(s − 2)^6` and `3` sit inside the three
`Sym²` factors `(1 − 5α²X)(1 − 25X)(1 − 5β²X)`. The trace is `9·25 + 3·5·(α² + β²) = 225 − 135 = 90`, which is stage
10(a)'s formula `d₀p² + d₂p(a² − p) + d₄(a⁴ − 3a²p + p²)` at `(d₀, d₂, d₄) = (6, 3, 0)`: `150 − 60 + 0 = 90` (the
formula is asserted in `codim2_powers.py`, block C, at every good `p < 10⁵`).

**Physical analogy.** The two clauses are a sum rule read at two ends of the critical strip: zeros at
the centre count the null-homologous states (extensions, `Ext¹`), poles at the edge count the conserved charges
(invariants, `Hom`).

**Ladder line.**
- **Rung.** Both ladders are now stated as the two clauses of one Lean-level pattern; the point ladder's bottom
  rung is the only place the Chow group is in Lean.
- **Twin.** The centre clause (`Ext¹`) and the edge factor (`Hom`) sit in the same file, with the Hodge dimension of
  10(b) written into the Euler factor's exponent.
- **The eta quotient.** Absent.
- **Landscape.** At 11 the sign is `+1`; at 37 and 5077 the triple product's sign is `−1` and the `L(f, s − 1)²` factor
  forces a zero of order `≥ 2` (37) and `≥ 6` (5077) at its centre.

## Stage 12(B) (R5, script): the Mazur–Tate elements and the augmentation ideal (27 Nov 2026)

`scripts/numerics/mazur_tate.py`, `[script]`, exact, 13 seconds (it reruns stage 7's `eisenstein_split.py` first).
Source: Mazur and Tate, "Refined conjectures of the 'Birch and Swinnerton-Dyer type'", Duke Math. J. 54 (1987)
(`[source, P]`, not yet regraded: recorded in `docs/batches/S51-sources.md` §8).

**Objects.**
- The **modular symbol** `[r]` of a cusp `r ∈ ℚ`: the period of the newform `f_E` along the path from `i∞` to `r`,
  real part, normalised; here `[r] = φ⁺({∞, r})` with `φ⁺` stage 7's primitive integer plus-eigenvector on Manin
  symbols, evaluated by **Manin's trick** (the continued fraction of `r` cuts `{∞, r}` into unimodular paths `g{0, ∞}`,
  each a Manin symbol `(c : d)` read off the bottom row of `g`).
- `G = (ℤ/ℓ)^×`, the Galois group of `ℚ(ζ_ℓ)/ℚ`; the **group ring** `ℤ[G]`; the **augmentation ideal** `I` (sums
  `Σ c_a σ_a` with `Σ c_a = 0`) and its powers `I^k`.
- The **Mazur–Tate element** `θ_ℓ = Σ_{a ∈ G} [a/ℓ] σ_a ∈ ℤ[G]` (the "modular element"; its images under the characters
  of `G` are the twisted values `L(E, χ, 1)` up to Gauss sums and periods).
**Morphisms.** The augmentation `ℤ[G] → ℤ`; the isomorphism `ℤ[G] ≅ ℤ[T]/((1 + T)^n − 1)`, `σ_g ↦ 1 + T` for a generator
`g` (`n = ℓ − 1`); `I/I² ≅ G` (`σ − 1 ↦ σ`).

**The conjecture** (Mazur–Tate's weak vanishing, `[source, P]`): `θ_ℓ ∈ I^r`, `r = rank E(ℚ)`. It needs no analytic
continuation: it is a statement about finitely many integers.

**Result** `[script]`, for every prime `ℓ < 400` off the level:
- **Checks of the set-up.** `[−r] = [r]`, and `Σ_{a=1}^{ℓ−1}[a/ℓ] = (a_ℓ − 2)[0]` (the Hecke relation, with `a_ℓ` from point
  counts) at every `ℓ`, for all three curves.
- **Rank 0, 11a1** (`[0] = −2`): `θ_ℓ ∉ I` except at the two `ℓ` with `a_ℓ = 2` (101, 151).
- **Rank 1, 37a1** (`[0] = 0`): `θ_ℓ ∈ I` at every `ℓ`; at 96 of the 108 pairs `(ℓ, p)`, `p` an odd prime dividing
  `ℓ − 1`, `θ_ℓ ∉ I² ⊗ ℤ_(p)`: the order is exactly 1.
- **Rank 2, 389a1** (`[0] = 0`, stage 7): **`θ_ℓ ∈ I² ⊗ ℤ_(p)` at all 108 pairs**, and `∉ I³ ⊗ ℤ_(p)` at 96 of them: the
  order is exactly 2 there.

The tests are local at odd `p` because the normalisation of `φ⁺` (a factor 2 between `Ω` and the least real period;
the Manin constant) can rescale `θ_ℓ` by a power of 2.

**Worked example: 389a1 at `ℓ = 7`.** `[a/7]` for `a = 1, …, 6` is `−1, −1, 2, 2, −1, −1` (symmetric under `a ↦ −a`).
The sum is 0, so `θ_7 ∈ I`. With the generator 3 (`a = 3^k`: `k = 0, 2, 1, 4, 5, 3` for `a = 1, …, 6`):
`b₁ = Σ [a/7]·k_a = 0 + (−1)·2 + 2·1 + 2·4 + (−1)·5 + (−1)·3 = 0`, so `θ_7 ∈ I²` (even over `ℤ`); `b₂ = Σ [a/7]·C(k_a, 2) =
−1 + 2·6 − 10 − 3 = −2`, not `0` modulo 3, so `θ_7 ∉ I³`: order exactly 2. For 37a1 at `ℓ = 7`, `[a/7] = 1, 0, −1, −1,
0, 1` and `b₁ = −2`, not divisible by 3: order exactly 1.

**Physical analogy.** `θ_ℓ` is a finite Fourier series on the circle group `(ℤ/ℓ)^×`; lying in `I^r` is
vanishing of its first `r` moments, as a multipole expansion whose monopole and dipole vanish starts at the
quadrupole. Rank 2 is a quadrupole.

**Ladder line.**
- **Rung.** The point ladder's rung 2 now has a finite, exact witness of its order: `θ_ℓ ∈ I²` at 389, against `I` at 37
  and nothing at 11. The Heegner wall of 12(A) does not stop it: Mazur–Tate elements are made from all twists, not
  from one quadratic field.
- **Twin.** On the cycle ladder the order of the pole at the edge is the exponent of `ζ(s − 2)` in the Euler factor
  (`lambdaFourLocal_three`); here the order at the centre is the power of `I` containing `θ_ℓ`. Both are read off
  finite data.
- **The eta quotient.** It enters through stage 7: the Eisenstein part, cut off by `T₂ − 3`, is where the eta
  quotient's class lives; `φ⁺` of 389a1 lies off it (`3 − a₂ = 5` is prime to `n₃₈₉ = 97`).
- **Landscape.** At 11 the order is 0 except where `a_ℓ = 2`; the level-11 form is the bottom rung of this ladder too.

## Stage 12(C)(i) (R5, script): the `p`-adic `L`-function at rank 2, and `Ш(389a1)[p^∞]` finite at five primes (27 Nov 2026)

`scripts/numerics/padic_L.py`, `[script]`, exact (integers modulo `p^M`), 14 seconds (it reruns 12(B) and stage 7
first). Sources, graded in `docs/batches/S51-sources.md` §9: Mazur–Tate–Teitelbaum (1986), Kato (2004), Mazur (1972),
Stein–Wuthrich (2013).

**Objects.**
- A prime `p` of **good ordinary reduction** (old word: the reduction modulo `p` has non-zero **Hasse invariant**):
  `p ∤ N` and `p ∤ a_p`. The **unit root** `α ∈ ℤ_p^×` of `x² − a_p x + p`: the eigenvalue of Frobenius that is a
  `p`-adic unit (the other is `p/α`).
- The **cyclotomic `ℤ_p`-extension** `ℚ_∞ = ⋃ ℚ_n`, `ℚ_n ⊂ ℚ(ζ_{p^{n+1}})` of degree `p^n`; its Galois group
  `Γ ≅ 1 + pℤ_p` (by the cyclotomic character), with generator `γ = 1 + p`.
- The **Iwasawa algebra** `Λ = ℤ_p[[Γ]] ≅ ℤ_p[[T]]`, `γ ↦ 1 + T` (in TauCeti: `powerSeriesCoordinate`).
- The **Mazur–Swinnerton-Dyer measure** `μ` on `ℤ_p^×`, a finitely additive `ℤ_p`-valued function on residue classes:
  `μ(a + p^nℤ_p) = α^{−n}[a/p^n] − α^{−n−1}[a/p^{n−1}]`, with `[r]` the modular symbol of 12(B). The **`p`-adic
  `L`-function** `L_p(E, T) = ∫ (1 + T)^{log_γ⟨x⟩} dμ(x) ∈ Λ`, `⟨x⟩ = x/ω(x)`, `ω` the Teichmüller character.
- The **`p`-primary Selmer group** `Sel_{p^∞}(E/F) ⊂ H¹(F, E[p^∞])`; over `ℚ_∞` its Pontryagin dual
  `X = X(E/ℚ_∞)` is a finitely generated `Λ`-module; when it is torsion, the structure theorem gives
  `X ~ ⊕ Λ/(f_i)` (up to finite modules), and its **characteristic ideal** is `char(X) = (∏ f_i)`.

**Morphisms.** The **augmentation** `Λ → ℤ_p`, `T ↦ 0` (descending from `ℚ_∞` to `ℚ`); the restriction
`Sel_{p^∞}(E/ℚ) → Sel_{p^∞}(E/ℚ_∞)^Γ` (Mazur's control theorem); the **Kummer map**
`E(ℚ) ⊗ ℚ_p/ℤ_p → Sel_{p^∞}(E/ℚ)`; and interpolation, `L_p(E, 0) = (1 − 1/α)² L(E, 1)/Ω⁺`.

**Result** `[script]`. Write `L_p(E, T) = Σ a_k T^k`. Modulo `w_{n−1}(T) = (1 + T)^{p^{n−1}} − 1`, `L_p` equals the
Riemann sum `Σ_j c_j (1 + T)^j`, `c_j = Σ_a μ(ω(a)γ^j + p^n)`, and for `p` odd `a₀, a₁, a₂` are exact modulo
`p^{n−1}` (`n = 7, 5, 4, 3, 3` at `p = 3, 5, 7, 11, 13`).
- **Checks.** `α² − a_pα + p ≡ 0`; the distribution relation `μ(a + p^k) = Σ_{b ≡ a} μ(b + p^{k+1})` at every level
  (the Hecke relation at `p`); `a₀ = (1 − 1/α)²[0]`.
- **11a1** (rank 0): order 0 at `p = 3, 5, 7, 13`. At 5 (anomalous, `a₅ = 1`) `v₅(a₀) = 2`.
- **37a1** (rank 1): `a₀ = 0`, `a₁` a unit at 5, 7, 11, and `v₁₃(a₁) = 1`: order exactly 1 at `p = 5, 7, 11, 13`
  (3 is supersingular, `a₃ = −3`).
- **389a1** (rank 2): **`a₀ = 0`, `a₁ ≡ 0` and `a₂` a `p`-adic unit at `p = 3, 5, 7, 11, 13`**: order exactly 2.
  `a₂ ≡ 704 (3⁶)`, `277 (5⁴)`, `130 (7³)`, `37 (11²)`, `7 (13²)`. `a₁ = 0` exactly is forced by the functional
  equation (sign `+1`); the computation confirms it to the precision.
- **Residual irreducibility.** At each tested `p` some prime `ℓ` has `a_ℓ ≢ 1 + ℓ (mod p)`. For a semistable curve a
  reducible `ρ̄_{E,p}` has semisimplification `1 ⊕ χ_p`, so this rules it out `[hand]`. The one exception is
  11a1 at 5 (its rational 5-torsion). Finiteness below does not need it (Kato's 17.4(2) assumes only good ordinary
  reduction); the integral divisibility of 12(C)(ii) does (Kato's 17.4(3): `p ≠ 2` and a big-image condition).

**What follows: `Ш(389a1)[p^∞]` is finite for `p = 3, 5, 7, 11, 13`** (`[script]` + `[Lean]` + `[source]`; outline in
`docs/PROOF-OUTLINES.md`). With `r = rank E(ℚ) = 2` (`[Lean]`, 9(d)(ii)):
`2 ≤ corank Sel_{p^∞}(E/ℚ) ≤ ord_T char(X) ≤ ord_T L_p = 2`. The first inequality is the Kummer map. The second is
Mazur's control theorem (`[source, S]`) with the structure theorem (`[hand]`). The third is Kato's Theorem 17.4(2)
at the height-one prime `(T)` (`[source, P]`). So the corank of `Ш[p^∞] = Sel/(E(ℚ) ⊗ ℚ_p/ℤ_p)` is 0. The same chain
gives `ord_T char(X) = 2 = r`: the order part of the `p`-adic BSD conjecture of Mazur–Tate–Teitelbaum, at rank 2, at
five primes. By Schneider and Perrin-Riou (Stein–Wuthrich, Thm 6.1, `[source, P]`), `ord_T char(X) ≥ r` with
equality if and only if Schneider's `p`-adic height pairing is non-degenerate and `Ш[p^∞]` is finite. **So the
`p`-adic regulator of 389a1 is non-zero at these five primes** as well.

This is Stein and Wuthrich's method, and they prove more (2013, Thm 12.3, `[source, P]`): `Ш(389a1)[p] = 0` for
every good ordinary `p < 48 859` except 16 231, from the leading coefficient against the `p`-adic regulator. Our five
primes re-derive the weaker statement (finiteness) on our own modular symbols.

**What is not claimed.** Finiteness of `Ш(389a1)` (all `p` at once); `Ш[p^∞] = 0` (that needs the leading
coefficient against the `p`-adic regulator, sub-stage 12(C)(ii)); anything at 5077a1 (its symbols are out of reach,
12(B)).

**Worked example: 389a1 at `p = 5`, level `n = 2`** (precision 5). `[a/5] = −2, 2, 2, −2` for `a = 1, …, 4`, and the
units modulo 25 are `ω(a)·6^j` with `ω = 1, 7, 18, 24`. In each `c_j` the `[·/5]` terms cancel
(`−2 + 2 + 2 − 2 = 0`), so `c_j = α^{−2} Σ_a [ω(a)6^j/25] = α^{−2}·(0, 2, 2, 0, −4)` for `j = 0, …, 4`. Then
`a₀ = α^{−2}·0 = 0`, `a₁ = Σ j c_j = α^{−2}(2 + 4 − 16) = −10α^{−2} ≡ 0`, and `a₂ = Σ C(j, 2)c_j = α^{−2}(2 − 24) =
−22α^{−2}`. With `α ≡ 2 (mod 5)`, `α^{−2} ≡ 4`, so `a₂ ≡ 4·3 ≡ 2 (mod 5)`: not 0, and the order is 2. At level 5
the same coefficient is `277 (mod 625)`.

**Physical analogy.** `X` is like a state space carrying a symmetry `γ`, and `char(X)` is like its
characteristic polynomial in `T = γ − 1`. The order at `T = 0` counts the "zero modes", the directions that `γ`
fixes. Iwasawa's main conjecture is then an identity of the form "spectral determinant = analytic partition
function". Kato's divisibility is one inequality of that identity, and it is enough to count zero modes.

**Ladder line.**
- **Rung.** Rung 2's order now has an exact `p`-adic witness at five primes, and through Kato and Mazur it bounds
  the Selmer corank. `Ш(389a1)[p^∞]` is finite at those primes. The complex order `ord_{s=1} L = 2` stays numerical
  (stage 2). The wall of CS-R2 is finiteness of `Ш` at analytic rank `≥ 2`. Here, as in Stein–Wuthrich, it gives way
  one prime at a time, never at all primes together.
- **Twin.** On the cycle ladder over `𝔽_p`, the Tate conjecture for `E × E` is a theorem (stage 5(d)), and its `Ш`,
  the Brauer group, is finite with order `n²`. Here the Selmer side is the `Ext¹` twin, finite one prime at a time.
- **The eta quotient.** It enters through irreducibility. At prime level, a reducible `ρ̄_{E,p}` is Eisenstein:
  `a_ℓ ≡ 1 + ℓ (mod p)`, the congruence of the eta quotient's Eisenstein series, possible only for `p ∣ n_N`
  (stage 7). At 389 that is `n₃₈₉ = 97`, so the witnesses at `p ≤ 13` find what the eta quotient predicts. At 11 the
  eta quotient's prime 5 is the one exception, where 11a1 is reducible.
- **Landscape.** The level-11 form at 5 is anomalous (`a₅ = 1`) and Eisenstein at the same prime. Its `p`-adic
  `L`-value, in our integral normalisation (`[0] = −2`), has `v₅ = 2`, all of it from the Euler factor
  `(1 − 1/α)²`: `α(α − 1) = −5`, so `v₅(α − 1) = 1`.

## Stage 12(C)(ii) (R5, script): the `p`-adic BSD formula at ranks 1 and 2, with the regulator from scratch (27 Nov 2026)

`scripts/numerics/padic_regulator.py`, `[script]`, exact (rationals, `p`-adically rounded) except one 30-digit
calibration; 38 seconds (it reruns 12(C)(i), 12(B) and stage 7 first). Sources (`docs/batches/S51-sources.md` §9):
Stein–Wuthrich (2013) for the normalisation, Mazur–Stein–Tate (2006) for the method and a table, Kedlaya (2001) for
the Frobenius matrix, Kato (2004) for the consequence.

**Objects.**
- **De Rham cohomology** `H¹_dR(E/ℚ_p)`, 2-dimensional. Write the curve as `Y² = Q(x)` with `Q` a monic cubic and
  `Y = y + (a₁x + a₃)/2`; the classes `w₀ = dx/Y` (twice the invariant differential `ω`) and `w₁ = x dx/Y` span it.
- **Frobenius on it** (old form: the Dwork–Monsky–Washnitzer theory of `p`-adic cohomology), computed by **Kedlaya's
  algorithm**: lift Frobenius by `x ↦ x^p`, `Y ↦ Y^p(1 + (Q(x^p) − Q(x)^p)/Y^{2p})^{1/2}`, expand, and reduce each
  term `A(x)dx/Y^{2m+1}` to a combination of `w₀, w₁` by the exact differentials `d(S/Y^{2m−1})` and `d(x^kY)`. The
  result is a 2 × 2 matrix `M` with trace `a_p` and determinant `p`.
- **The unit-root line** `U ⊂ H¹_dR`: the eigenline of the unit eigenvalue `α`. It is spanned by `w₁ + c·w₀` for one
  `c ∈ ℤ_p` (`c` is `b₂/12 − E₂(E, ω)/12`, with `E₂` Katz's `p`-adic Eisenstein series of weight 2).
- **The `p`-adic sigma function** (Mazur–Tate) `σ(t) ∈ ℤ_p[[t]]`, `t = −x/y`: the odd function with
  `−(log σ)'' = x + c` in the formal logarithm `z` (the derivative `d/ω`). For one value of `c` its coefficients are
  `p`-integral, and that value is the `c` of the unit-root line.
- **The `p`-adic height** (Stein–Wuthrich (4.1)): `ĥ_p(P) = (2/n²)·log_p(d(nP)/σ(t(nP)))`, where `nP` is the first
  multiple reducing to the identity modulo `p`, `x(nP) = a/d²`, and `log_p` is the Iwasawa logarithm (`log_p p = 0`).
  The pairing is `⟨P, R⟩ = (ĥ_p(P + R) − ĥ_p(P) − ĥ_p(R))/2`, and the **`p`-adic regulator** is
  `Reg_p = det⟨P_i, P_j⟩` on a basis of `E(ℚ)`.
- **The period normalisation.** `λ_E(r)` is the plus modular symbol normalised by the BSD period
  `Ω_E = ∫_{E(ℝ)}|ω| = 2ω₁` (two real components, `Δ > 0`), and `φ⁺ = u_E·λ_E`.

**Morphisms.** Frobenius `M` acting on `H¹_dR`; the formal logarithm `t ↦ z`; the reduction map `E(ℚ) → E(𝔽_p)`, whose
kernel `nP` lands in; the twist by `χ₅`, `Σ_a χ₅(a)λ_E(a/5) = √5·L(E, χ₅, 1)/Ω_E` (Birch's formula), which calibrates
`u_E`.

**Result** `[script]`.
- **Checks of the machinery.** Kedlaya's `M` has trace `a_p` and determinant `p` to `p^{N−1}` at every prime used.
  `σ_c` is integral to degree `2p + 3` or more, and `σ_{c+1}` is not. `ĥ_p(2P) = 4ĥ_p(P)` and the parallelogram law
  hold. **Mazur–Stein–Tate's table** (§4.3, source read): their regulator of 389a1 is `Reg_p/p²` in our
  normalisation, and it agrees, `1 + 2·5 + 2·5² + 4·5³ + 3·5⁴ (mod 5⁵)` and `6 + 3·7² + 2·7³ (mod 7⁴)`.
- **Calibration** (mpmath, 30 digits). `√5·L(E, χ₅, 1)/ω₁ = 8.000…` for 389a1 and `4.000…` for 37a1, to 20 digits.
  The exact sums `Σχ₅(a)φ⁺(a/5)` are `−8` and `4`. So `u_E = −2` (389a1) and `u_E = +2` (37a1).
- **The formula.** With `L_p` normalised by `Ω_E` (`a_r(λ_E) = a_r(φ⁺)/u_E`) and `γ = 1 + p`,
  **`a_r·log_p(γ)^r = (1 − 1/α)²·Reg_p`**, the `p`-adic BSD formula of Mazur–Tate–Teitelbaum with `#Ш = ∏c_v =
  #E(ℚ)_tors = 1`. It holds modulo `p^{n−1+r}`, with both sides of valuation `r` or more:
  - 389a1 (`r = 2`) at `p = 3, 5, 7, 11, 13`, with both sides of valuation 2. At 3 (anomalous) `(1 − 1/α)²` carries
    the 9 and `Reg₃` is a unit.
  - 37a1 (`r = 1`) at `p = 5, 7, 11, 13`, with valuation 1, and 2 at 13, where the height of `(0, 0)` is divisible
    by `13²`.

  The two sides come from disjoint data: the left from modular symbols (stage 7), the right from the curve's
  equation through Kedlaya's matrix and the two points.
- **What follows: `Ш(389a1)[p^∞] = 0` for `p = 5, 7, 11, 13`** (`[script]` + `[Lean]` + `[source]`; outline in
  `docs/PROOF-OUTLINES.md`). The chain:
  - Kato's integral divisibility (17.4(3): `p ≠ 2`, big image) gives `char(X) ∣ L_p` in `Λ`. Both have order 2
    at `T = 0` (12(C)(i)).
  - The leading coefficient of `char(X)` is `(1 − 1/α)²·Reg_γ·#Ш[p^∞]` up to a unit (Schneider, Perrin-Riou).
  - Hence `v_p(#Ш[p^∞]) ≤ v_p(a₂·log_p(γ)²) − v_p((1 − 1/α)²Reg_p) = 0`.

  The big-image hypothesis holds for `p ≥ 5`: `ρ̄_{E,p}` is irreducible (12(C)(i)'s witnesses), and for a
  semistable curve with `p ∤ v_389(Δ) = 1` irreducible implies surjective (Serre, `[memory]`), which lifts to
  `ℤ_p` for `p ≥ 5` (Stein–Wuthrich Prop. 7.2). At 3 the lift is not automatic, so `Ш[3^∞]` stays "finite"
  (12(C)(i)). Stein and Wuthrich prove this and more (Thm 12.3, all good ordinary `p < 48 859` but one). This is
  their method, re-run on our symbols with our own regulator.

**Worked example: 389a1 at `p = 5`.** `#E(𝔽₅) = 9`, and `9·(0, 0)` reduces to the identity (its `x` has denominator
`246050721225 = 5²·…`). Kedlaya's matrix is `[[70, 96], [435, 552]] (mod 5⁴)`, with trace `622 ≡ −3 = a₅` and
determinant `≡ 5`. The unit-root constant is `c ≡ 208`. The heights, divided by 5, are
`ĥ(P₁)/5 ≡ 425`, `ĥ(P₂)/5 ≡ 138` and `⟨P₁, P₂⟩/5 ≡ 158`, so
`Reg₅/25 ≡ 425·138 − 158² ≡ 561 = 1 + 2·5 + 2·5² + 4·5³`, Mazur–Stein–Tate's value. On the other side,
`a₂(φ⁺) ≡ 277` (12(C)(i)), so `a₂(λ_E) ≡ 277/(−2) ≡ 174`. With `α ≡ 407`, `(1 − 1/α)² ≡ 514` and
`log₅(6)/5 ≡ 361`, both sides divided by 25 give `174·361² ≡ 229 ≡ 514·561 (mod 5⁴)`.

**Physical analogy.** Kedlaya's matrix is a transfer matrix for one step of Frobenius. Its unit-root
line is the dominant mode, and iterating `M` projects onto it, as a power method finds a ground state. The constant
`c` is that mode's offset, and it fixes the `p`-adic analogue of the Green's function (`log σ`), from which the
heights are read. The formula equates a determinant of two-point functions (the regulator) with a second-order
response coefficient (`a₂`), the same pairing of a Gram determinant with an `L`-value as in the real BSD formula
(stage 2).

**Ladder line.**
- **Rung.** At rung 2 the `p`-adic analogue of the full BSD formula, leading coefficient included, now holds at
  five primes, the regulator side computed independently. With Kato it gives `Ш(389a1)[p^∞] = 0` at four primes.
  The complex formula at rung 2 is still numerical (stage 2, 25 digits). Rung 1 (37a1) runs the same machinery as a
  control.
- **Twin.** On the cycle ladder the twin of `Reg_p` is the Gram determinant of the divisor classes (stage 5, the
  `ρ = 2, 3, 4` ladder): there the pairing is the intersection form and the determinant is an integer. Here it is a
  `p`-adic height pairing on `Ext¹`, and the determinant is a `p`-adic number matched against `a₂`.
- **The eta quotient.** Through the big-image hypothesis, as in 12(C)(i): it fails only at Eisenstein primes, at 389
  only at `n₃₈₉ = 97`.
- **Landscape.** Katz's `p`-adic `E₂` enters as `c`, the same `E₂` whose `Γ₀(p)`-corrected form `E₂(z) − pE₂(pz)` is the
  eta quotient's log-derivative (stage 1). Here `E₂` is evaluated at one curve, through Frobenius.

## Stage 12(D) (R5, script): BSD at rank 2 over a function field, from the Euler product (27 Nov 2026)

`scripts/numerics/function_field_bsd.py`, `[script]`, integers and rationals, under a second. Sources:
`docs/batches/S51-sources.md` §6 (Milne 1968, Theorem 3 and its Corollary, `[source, P]`; Tate's Bourbaki talk, conjectures
(B), (C), (d)). Stage 5(d) recorded the statement as the twin of the Artin–Tate formula. This stage computes the
point side on its own terms: the `L`-function from its Euler product, and the Mordell–Weil group, its torsion and its
regulator by separate counts.

**Objects.**
- The **function field** `K = 𝔽_q(C)` of a curve `C` over `𝔽_q`: the rational functions on `C`. Here `C` is itself an
  elliptic curve. Its **places** are the closed points `v` of `C` (Galois orbits of points over `𝔽̄_q`), each with a
  residue field `𝔽_{q^{d(v)}}`, `d(v)` its degree. They play the role the primes play for `ℚ`.
- A **constant curve** `E/K`: an elliptic curve over `𝔽_q` regarded over `K`. It has good reduction at every place,
  and at `v` the reduction is `E` over `𝔽_{q^{d(v)}}`, with Frobenius trace `a_v = a_{q^{d(v)}}(E)`.
- Its **`L`-function** `L(E/K, T) = ∏_v (1 − a_vT^{d(v)} + q^{d(v)}T^{2d(v)})^{−1}`, `T = q^{−s}`, the centre
  `s = 1` being `T = 1/q`.
- Its **Mordell–Weil group** `E(K)`, the `K`-points of `E`, which are the maps `C → E` over `𝔽_q`. A map is a
  translate of a homomorphism, so `E(K) = E(𝔽_q) ⊕ Hom_{𝔽_q}(C, E)`.
- For `C = E`: `Hom = End_{𝔽_q}(E)`, an order `O` in `ℚ(π)` containing `ℤ[π]` with index `n`. The **height pairing**
  is the trace form `⟨φ, ψ⟩ = deg(φ + ψ) − deg φ − deg ψ` (Milne's Theorem 3), and the regulator is its determinant.
  `Ш(E/K) = Br(E × E)`.

**Morphisms.** Grouping the places by degree turns the Euler product into a sum over extension fields:
`log L(E/K, T) = Σ_j #C(𝔽_{q^j})·a_{q^j}(E)·T^j/j`, since `Σ_{d∣j} d·N_d = #C(𝔽_{q^j})` (`N_d` places of degree
`d`). The map `φ ↦ 1 + π` on `End` has kernel the points of the quadratic twist, so `deg(1 + π) = #E^tw(𝔽_q)`.

**Result** `[script]`.
- **The Euler product is rational.** It is computed to degree 12 from point counts. Times
  `D(T) = (1 − a_qT + qT²)(1 − qa_qT + q³T²)` (the factors from `H⁰(C)` and `H²(C)`) it is the polynomial
  `(1 − qT)²·(1 − (a_q² − 2q)T + q²T²)` exactly: coefficients 5 to 12 vanish.
- **Rank 2** (`E = C`; E_i, 11a1, 37a1, 389a1 at every good odd `p ≤ 23`, 30 cases): `L` vanishes to order exactly 2
  at `T = 1/q`, with leading coefficient `L* = (4q − a²)/#E(𝔽_q)²` in `u = 1 − qT`. On the Mordell–Weil side, computed
  separately:
  - `#E(K)_tors = #E(𝔽_q)`;
  - the Gram matrix of the trace form on `ℤ[π]` is `[[2, b], [b, 2q]]`, with `b = #E^tw(𝔽_q) − 1 − q`, which equals
    `a`;
  - `n` is found by the torsion test of 5(d), and `Reg = (4q − a²)/n²`.

  Then **`L* = #Ш·Reg/#E(K)_tors²` with `#Ш = n²`**: the BSD formula at rank 2, exactly. The factors `log q` cancel
  between `L*` and the heights.
- **Over `𝔽_{p²}`** (ordinary, 22 cases): `End` is unchanged, `n₂ = n·|a|`, and the identity holds with
  `#Ш = (n·a)²`. For example `Ш(E_i/𝔽₁₆₉(E_i))` has order 144, and 389a1 over `𝔽₂₈₉(E)` has order 144.
- **Rank 4** (`a_p = 0`, 8 cases): over `𝔽_{p²}` Frobenius is the scalar `−p`, `End` becomes a quaternion order of
  rank 4, and `L·D = (1 − qT)⁴`: a zero of order 4.
- **Rank 0** (non-isogenous `E′` over `𝔽_p(C)`, 28 cases): `L(E′/K, 1/q) = (a − a′)²/#E′(𝔽_q)² = #Ш/#tors²` with
  `#Ш = (a − a′)²`, Milne's corollary.
- **The two ladders** (F): `L* = ((4q − a²)/q)·q/#E(𝔽_q)²`, with `(4q − a²)/q` stage 5(d)'s Artin–Tate leading
  coefficient of `E × E`. Rank 2 is `ρ − 2`, `Reg·n²` is `|disc NS|` modulo the hyperbolic plane, and `Ш` is `Br`.

Milne's Theorem 3 is the identity `#Ш·|det| = q·∏_{a_i ≠ b_j}(1 − a_i/b_j) = 4q − a²` for this case. The script
checks it in BSD form against an independently computed `L`-function.

**Worked example: 389a1 at `p = 11`.** `#E(𝔽₁₁) = 16`, so `a = −4`. The Euler product starts
`L = 1 − 64T + …` (`#E(𝔽₁₁)·a = 16·(−4)`), and `L·D = (1 − 11T)²(1 + 6T + 121T²)` with
`D = (1 + 4T + 11T²)(1 + 44T + 1331T²)`. At `T = 1/11` the remaining factor is `1 + 6/11 + 1 = 28/11` and
`D(1/11) = (16/11)·16 = 256/11`, so `L* = 28/256 = 7/64`. On the other side:
- the twist has `#E^tw(𝔽₁₁) = 8`, so `b = 8 − 12 = −4 = a`; the Gram matrix is `[[2, −4], [−4, 22]]`, of
  determinant 28;
- `E(𝔽₁₁)` contains all four 2-torsion points, so `(π − 1)/2` is an endomorphism and `n = 2`; then `Reg = 28/4 = 7`
  and `#Ш = 4`;
- `#Ш·Reg/#tors² = 4·7/16² = 7/64`.

**The curve 389a1 has rank 2 over `𝔽₁₁(E)`, with the generators `1` and `(π − 1)/2`.**

**Physical analogy.** Over a finite field, time evolution (Frobenius) is itself a symmetry of the
system, and it supplies the second conserved charge. Over `ℚ` there is no such symmetry to borrow, and the rank-2
points have to be found one by one, as `(0, 0)` and `(−1, 1)` were.

**Ladder line.**
- **Rung.** Rung 2 of the point ladder holds as a theorem with explicit generators over every `𝔽_p(E)`, on the
  reductions of 389a1 themselves. Rungs 0 and 4 hold there too.
- **Twin.** The cycle ladder's `E × E` over `𝔽_p`, `ρ = 4` and `#Br = n²` (5(d)): one formula seen from the two
  columns. Points of `E/K` are cycles (graphs) on `E × E`, the height is the intersection form, and `Ш` is `Br`.
- **The eta quotient.** It does not enter.
- **Landscape.** `E_i` (the rows `n = 2, 4`) and the reductions of the level-11 curve (`n = 1`). 11a1 at 19 is
  supersingular, rank 4 over `𝔽₃₆₁`.

## Stage 12(E) (R5, script): Kolyvagin's derived class at 389a1 is non-zero (27 Nov 2026)

`scripts/numerics/kolyvagin_389a.py`, `[script]`, 60 digits and then exact arithmetic modulo primes, about 13 seconds.
Sources: `docs/batches/S51-sources.md` §10 (Gross 1991 on Kolyvagin's construction, Jetchev–Lauter–Stein 2009, Kolyvagin
1991, Cox, Darmon 1992; all `[memory]`). Stage 12(A) found the Heegner wall: at rank 2 the Heegner point over `K` is
torsion. This stage takes the next step of Kolyvagin's method, the derived classes, and finds one that is not zero.

**Objects.**
- `E = 389a1`, `y² + y = x³ + x² − 2x`, with `Y = 2y + 1`; `E(ℚ) = ℤ(0, 0) ⊕ ℤ(−1, 1)` (9(d)(ii), `[Lean]`).
- `K = ℚ(√−7)`: class number 1, and 389 splits in `K` (the Heegner hypothesis).
- The **ring class field** `K₅` of conductor 5. Its Galois group over `K` is `Pic(O₅)`, with `O₅ = ℤ + 5O_K` of
  discriminant −175. That group is cyclic of order 6 = `5 + 1`, generated by the class `σ` of the form `[2, −1, 22]`.
  `K₅` has degree 12 over `ℚ`, and its Galois group over `ℚ` is dihedral: complex conjugation `τ` inverts `σ`.
- The **Heegner points** `y₁ ∈ E(K)` (conductor 1) and `y₅ ∈ E(K₅)` (conductor 5). Both are images under the modular
  parametrisation `φ: X₀(389) → E` of CM points `τ = (−B + √−7c²)/(2A)`, with `389 ∣ A` and `B ≡ c·β₁ (mod 778)`. The
  points `y_i = σ^i y₅` (`i ∈ ℤ/6`) correspond to the six form classes, by Shimura reciprocity.
- **Kolyvagin's prime** `ℓ = 5` for `p = 3`: 5 is inert in `K`, `3 ∣ a₅ = −3` and `3 ∣ 5 + 1`.
- The **derived operator** `D₅ = Σ_{i=0}^{5} i·σ^i ∈ ℤ[Gal(K₅/K)]` and the **derived point** `P₅ = D₅y₅`.
- **Kolyvagin's class** `κ₅ ∈ H¹(K, E[3])`. It is the class whose restriction to `K₅` is `δ(P₅)`, where
  `δ: E(K₅)/3 → H¹(K₅, E[3])` is the Kummer map. It exists because `P₅` modulo 3 is fixed by the Galois group, and
  `E(K₅)[3] = 0` makes restriction an isomorphism onto the invariants. It lies in the 3-Selmer group (Kolyvagin).

**Morphisms.**
- The telescoping identity `(σ − 1)D₅ = 6 − Tr` in the group ring. With the **norm relation** `Tr y₅ = a₅y₁` (the
  Hecke operator `T₅` on Heegner points), it gives `(σ − 1)P₅ = 6y₅ − a₅y₁ ∈ 3E(K₅)`.
- **Reduction** at a prime `𝔔` of `K₅` of residue degree 1. It maps `E(K₅)` to `E(𝔽_q)` and sends `3E(K₅)` into
  `3E(𝔽_q)`. So a single `𝔔` with `P₅ mod 𝔔 ∉ 3E(𝔽_q)` proves `P₅ ∉ 3E(K₅)`. The primes `q` that split completely
  in `K₅` are those of the form `x² + xy + 44y²`.

**Result** `[script]`.
- **(B) The norm relation and the wall.** `y₁ = 0` exactly: the point lies on the lattice to 60 digits, so the
  Heegner point over `K` is zero, not just torsion. Also `Tr y₅ = Σ y_i = 0 = a₅y₁`, and `(σ − 1)P₅ = 6y₅`.
- **(C) Complex conjugation.** It acts on the six points as the reflection `y_i ↦ −y_{2−i}`, as Gross's
  sign rule predicts with root number +1. Two consequences:
  - `x(y₁)` and `x(y₄)` are real, with `Y` purely imaginary;
  - `τP₅ ≡ P₅` modulo `3E(K₅)`, so `κ₅` lies in the `+` eigenspace, the one belonging to `E(ℚ)`.
- **(D) The points are algebraic, and small.** `x(y₅)` is a root of
  `T⁶ + (10/7)T⁵ − (867/49)T⁴ − (76/245)T³ + (3148/35)T² − (25944/245)T + 48771/1225`.
  - The reflection fixes `x(y₁)`, so the field `ℚ(x(y₅))` has degree 6, not 12.
  - The edge polynomials `H = ∏(T − x_ix_{i+1})` and `H₂ = ∏(T − Y_iY_{i+1})` are rational too, with
    denominators only powers of 5 and 7.
  - All three are recognised with residual below `10⁻⁴⁵`.
- **(E) Labellings and torsion.** Modulo each split prime `q < 2300` (except 389):
  - `F` has six roots in `𝔽_q`;
  - exactly 24 labellings `i ↦ (x, Y)` respect `F`, `H` and `H₂`: the 12 primes of `K₅` above `q`, times the
    global sign `P ↦ −P`;
  - the true reduction is among them, because the true points satisfy all three equations;
  - at `q = 239` an accidental coincidence lets 48 labellings through, and that prime is skipped.

  `#E(𝔽₁₇₉) = 199` and `#E(𝔽₁₉₁) = 196` are coprime, so **`E(K₅)` is torsion-free**, and `E(K₅)[3] = 0` in particular.
- **(F) `P₅ ∉ 3E(K₅)`, so `κ₅ ≠ 0`.**
  - At `q = 659` (`#E(𝔽_q) = 3·229`) the reduction of `P₅` is not in `3E(𝔽_q)` for any of the 24 labellings. The same
    holds at 709, 1061, 1471, 1789 and 2251.
  - **This is Kolyvagin's conjecture for 389a1 at `p = 3`, at the first Kolyvagin prime.** Jetchev, Lauter and Stein
    (2009, `[memory]`) verified it with the same `K`, `ℓ` and `p`. This computation is independent of theirs and
    agrees.
- **(G) Which class.**
  - Modulo `3E(𝔽_q)`, the reduction of `P₅` agrees with `±R` at all seven split primes `q < 2300` where 3 divides
    `#E(𝔽_q)`, for `R = (1, 0) = (0, 0) + (−1, 1)`.
  - Each other line of `E(ℚ)/3E(ℚ) ≅ 𝔽₃²` is excluded at some prime:
    - `q = 659` excludes `(1, 2)`;
    - `q = 1061` excludes `(1, 0)`;
    - `q = 1471` excludes `(0, 1)`;
    - `q = 659` and 1061 exclude `(0, 0)`.
  - `Sel₃(E/K)⁺ = Sel₃(E/ℚ)`, and `κ₅` is in the `+` part. So **if `Ш(389a1)[3] = 0`, then `κ₅ = ±δ(1, 0)`**
    (`[hand]` from the script). The `±` is the sign convention of `φ` and of `σ`.

What is checked by reduction is exact. What is numerical is the recognition of `F`, `H` and `H₂`: their
coefficients are read off at 60 digits and asserted to `10⁻⁴⁵`. The reductions inherit that grade.

**Worked example: `q = 659`.**
- `659 = 21² + 21·2 + 44·2²` splits completely in `K₅`.
- `F ≡ ∏(T − r)` modulo 659, over `r ∈ {12, 192, 206, 596, 602, 650}`.
- One labelling allowed by `H` and `H₂` is `y₀, …, y₅ ↦ (12, 335), (192, 625), (650, 133), (596, 472), (602, 205),
  (206, 525)`.
- Then `P₅ = Σ i·y_i ≡ (363, 303)`.
- `E(𝔽₆₅₉)` has order `687 = 3·229`, so `E(𝔽₆₅₉)/3 ≅ ℤ/3`, detected by multiplication by 229:
  `229·(363, 303) = (239, 166) ≠ O`.
- So `P₅` is not 3 times anything in `E(𝔽₆₅₉)`, and not 3 times anything in `E(K₅)`.
- On the rational side, `229·(0, 0) = 229·(−1, 1) = (239, 166)` and `229·(1, 0) = (239, 492) = −(239, 166)`:
  `P₅ ≡ −(1, 0)` there, in this labelling.

**The derived point is the first moment of the Heegner element.** Write `θ = Σ σ^i ⊗ y_i` in
`ℤ[G] ⊗ E(K₅)`, and expand `σ^i = 1 + i(σ − 1) + (terms in I²)`, where `I` is the augmentation ideal. Then
`θ ≡ 1 ⊗ Tr y₅ + (σ − 1) ⊗ P₅ (mod I²)` (`[hand]`). At rank 2 the trace vanishes, so `θ ∈ I`, and its image in
`I/I² ⊗ E = G ⊗ E` is `σ ⊗ P₅`. This is the Heegner-point twin of stage 12(B), where the Mazur–Tate element `θ_ℓ`
lies in `I^r`. Darmon's refined conjecture of Mazur–Tate type for Heegner points (1992, `[memory]`) predicts this
image as a regulator.

**Physical analogy.** When the total charge (the monopole moment, here `Tr y₅`) of a distribution
vanishes, the dipole moment `Σ i·y_i` is the leading observable. It is independent of the choice of origin exactly
because the total charge is zero: shifting `i ↦ i + k` changes `P₅` by `k·Tr y₅`. That is the identity
`(σ − 1)P₅ = 6y₅ − Tr y₅` read modulo 3.

**Ladder line.**
- **Rung.** Rung 2 (389a1). The Euler system does not vanish at rank 2: the base class `κ₁ = y₁` is zero, and the
  first derived class is not. Kolyvagin's structure theorem (1991, `[memory]`) turns the least number of primes
  carrying a non-zero class (here 1) into the coranks of the eigenspaces of `Sel_{3^∞}(E/K)`. That theorem is not
  read or checked here. Through it, Jetchev–Lauter–Stein relate the conjecture to Selmer coranks at analytic rank
  `≥ 2` (`[memory]`).
- **Twin.** 12(B): the same "first non-vanishing moment" on the `L`-side, `θ_ℓ ∈ I^r`.
- **The eta quotient.** It does not enter.
- **Landscape.**
  - 37a1 (rank 1): `y_K` itself is non-torsion (S48 8(b)), and no derivative is needed.
  - 5077a1 (rank 3): the classes with two Kolyvagin primes are the first expected to be non-zero (`[memory]`), out
    of reach here.

## Stage 12(F) (R5, script and record): the real-quadratic wall, Stark–Heegner points and generalised Kato classes (27 Nov 2026)

`scripts/numerics/geodesic_wall.py`, `[script]`, exact (integer modular symbols), about 13 seconds. Sources:
`docs/batches/S51-sources.md` §4 (Darmon 2001, Bertolini–Darmon 2009, Darmon–Rotger, Castella–Hsieh, Yun–Zhang; graded in
stage 0(b)) and §10 (Popa 2006, `[memory]`). S48 8(c) found the closed geodesics of `X₀(11)` and their periods (the
real-quadratic twin of Heegner points). This stage runs the same objects at 37 and 389, exactly, and records the two
rank-2 constructions that go beyond them.

**Objects.**
- A **real quadratic field** `K = ℚ(√D)`, `D > 0` fundamental, in which `N` splits. Its **narrow class group** (the
  classes of binary quadratic forms of discriminant `D` under `SL₂(ℤ)`, "proper equivalence") has order `h⁺`, which
  is `h` or `2h` as the fundamental unit has norm `−1` or `+1`.
- For each narrow class, a form `Q = [A, B, C]` in it with `N ∣ A` and `B ≡ β (mod 2N)`; its **automorph**
  `γ_Q = [[(t − Bu)/2, −Cu], [Au, (t + Bu)/2]] ∈ Γ₀(N)`, `t² − Du² = 4`. On `X₀(N)` the semicircle joining the
  two roots of `Q` closes up into a **closed geodesic**, and `γ_Q` moves a point once round it.
- The **geodesic period** `∫ 2πi f(z) dz` along it. It equals the modular symbol `{∞, γ_Q∞}` (a cycle on `X₀(N)`), so
  its plus part is the integer `p(Q) = [(t − Bu)/(2Au)]` of stage 7's symbols.
- The **class sum** `P_D = Σ p(Q)` over the narrow classes (the trivial genus character), and the **genus-twisted**
  sums `Σ χ(Q)p(Q)`, `χ` a character of the class group that factors through the genera (`D = D₁D₂`).

**Morphisms.**
- The period map `γ ↦ ∫_τ^{γτ} 2πi f` is a homomorphism `Γ₀(N) → Λ` (independent of `τ`). This is what makes a
  geodesic period a modular symbol, and an integer once the lattice is fixed.
- Popa's formula (2006, `[memory]`; S48 checked the case `h = 1` at 11a1 to 30 digits) is the twin of Gross's formula
  for definite Heegner objects: `(Σ χ(Q)·period)² = √D·L(f ⊗ χ_{D₁}, 1)·L(f ⊗ χ_{D₂}, 1)`. For `χ = 1` the
  product is `L(f, 1)·L(f ⊗ χ_D, 1) = L(E/K, 1)`.
- Since `D > 0` and `N` splits, `L(E/K, s)` has sign `+1`. So the geodesics see the **value** at the centre, where
  Heegner points see the **derivative**.

**Result** `[script]`.
- **11a1 (rank 0).**
  - `P_D` is non-zero at every tested `D < 220`.
  - At S48's thirteen discriminants it equals `−10·(P_D/Ω)` exactly. The symbol unit is `−Ω/10`, so the integers
    reproduce S48's periods `1, 1, 1, 2, −2, 3, 1, −1, 2, −2, 2, 2, 1`.
- **37a1 (rank 1, 29 discriminants) and 389a1 (rank 2, 31 discriminants): `P_D = 0` at every one, exactly.**
  - When `h = 1` the single period `p(Q)` is 0: the closed geodesic carries no `f`-part in its plus period.
  - When `h = 2` with a unit of norm `−1` (`D = 40, 65, 85, 104` at 37; `D = 65, 85` at 389), the two periods are
    `p` and `−p` with `p = 2` (37) and `p = 4` (389).
  - So the genus-twisted sum `2p` is not zero: `L(f ⊗ χ_{D₁}, 1)·L(f ⊗ χ_{D₂}, 1) ≠ 0` there (Popa, `[memory]`),
    and only the trivial character vanishes.

  This is `L(f, 1) = 0` seen on every real quadratic field at once; stage 7 has
  `L(E, 1)/Ω = 0` exactly at 37 and 389.

**The wall, with its two sides.**
- **Imaginary `K`, `N` split.** The sign of `L(E/K, s)` is `−1`. Heegner points carry `L′(E/K, 1)`. They vanish at
  rank 2 (12(A)), and their first derived classes do not (12(E)).
- **Real `K`, `N` split.** The sign is `+1`. Geodesic periods carry `L(E/K, 1)`. They vanish at rank 1 and at rank 2
  (this stage).
- **Real `K`, `N = pM`, `p` inert.** The sign is `−1`. **Darmon's (Stark–Heegner) points** are defined by `p`-adic
  integration (Darmon 2001, Conj. 7: global over narrow ring class fields, `[source, P]`). By Bertolini–Darmon
  (2009, `[source, P]`) their genus combinations are global points of infinite order iff `L′(E/K, χ, 1) ≠ 0`.
  - With `χ = 1`, `L′(E/K, 1) = L′(E, 1)·L(E_D, 1) + L(E, 1)·L′(E_D, 1)`, which is `0` at 389 (`[hand]`). So the
    trace of Darmon's points to `K` is torsion at 389 for every such `K`: the same wall as 12(A).
  - At 389, `p = 389` and `M = 1`. Computing the points needs `389`-adic integration against the measure that the
    modular symbols define on `ℙ¹(ℚ₃₈₉)`, and Tate's parameter at 389. Not attempted: individual points over ring
    class fields would be the twins of `y₅` (12(E)), and their trace is already known to vanish.
- **Generalised Kato classes** (Darmon–Rotger, `[source, P]` for the conjecture, `[memory]` for the weights). They
  are `p`-adic Selmer classes `κ(f, g, h)` from diagonal cycles, with `g`, `h` of weight 1, conjecturally non-zero
  exactly in analytic rank 2 (for the twist by `ρ_g ⊗ ρ_h`).
  - Darmon–Lauder–Rotger's "elliptic Stark conjecture" (`[memory]`) predicts the matching `p`-adic iterated integral
    as a 2 × 2 determinant of `p`-adic logarithms of points, divided by the logarithm of a unit. Castella–Hsieh
    (arXiv:1809.09066, `[source, P]`) give first cases of non-vanishing.
  - These are the objects proposed for rank 2 over `ℚ`. They need weight-1 forms and Lauder's ordinary
    projection, neither in the corpus.

**Worked example: `D = 65` at 389.**
- `65 = 5·13`, `h = 2`, and `8² − 65 = −1`, so the unit `8 + √65` has norm `−1`.
- The square of the unit gives `(t, u) = (258, 32)` in `t² − 65u² = 4`, and both narrow classes appear.
- The two forms of the classes, moved to `389 ∣ A`, give plus periods `4` and `−4`. Their sum is `0 = P₆₅`, as
  `L(389a1, 1) = 0` requires. Their difference `8` is the genus-twisted sum for `χ_{5,13}`, predicted non-zero
  because the twists of 389a1 by `χ₅` and `χ₁₃` both have sign `+1` (`χ_D(−389) = 1`) and non-vanishing central
  values (`[memory]`; not computed here).

**Physical analogy.** A closed geodesic is a periodic orbit of the geodesic flow, and its period is
the flux of `f` through the loop. Summing over all orbits of one discriminant is averaging over a symmetry class. At
rank `≥ 1` that average is zero, while orbit-by-orbit fluxes with alternating signs (the genus characters) survive.
A dipole has no net charge but a non-zero dipole moment, the same pattern as 12(E).

**Ladder line.**
- **Rung.** Ranks 1 and 2 on the real-quadratic side, where the value at the centre vanishes; rank 0 is the only
  rung with non-zero class sums. With 12(A) and 12(E) it closes the special-point side of stage 12. Every special
  point or cycle over a quadratic field sees `L(E/K)` to order 0 or 1, so none sees order 2.
- **Twin.** On the cycle ladder, the Hodge classes of `E × E` are the `Hom` column. The closed geodesics are cycles
  (`H₁(X₀(N))`) as well, and the class sum is a projection to the `f`-isotypic part, as S48 8(c) recorded.
- **The eta quotient.** It does not enter (at 11 the symbols are those of `η(z)²η(11z)²`; the Eisenstein part is
  stage 7's).
- **Landscape.** The level-11 form: the S48 values, now as exact integers.

## Stage 13 (T3, T4, Lean and sheets): the seed `X × X̂` is S47's member `seedP Z`, and its Weil classes are Lefschetz classes (27 Nov 2026)

`tau-track/TauTrack/WeilSeed/Member.lean`, `WeilSeed/Coordinates.lean`, `WeilSeed/Transport.lean`, `[Lean]`, standard axioms;
`lake build` passes. No named input is added. `weil_algebraic_of_seed` carries S48's `SemiregularTransport` and
`hseed` unchanged (`docs/batches/S51-inputs.md`, row 10). Outline: `docs/PROOF-OUTLINES.md`, "S51 stage 13".

**Why three files.** S48's `WeilSeed/MarkmanShape.lean` and `WeilClasses/HodgeOnProduct.lean` both declare `TauTrack.WeilSeed.weilRe`, as
different objects, so no file can import both. `WeilSeed/Member.lean` needs neither. `WeilSeed/Coordinates.lean` imports
`WeilHodge` and `WeilSeed/Transport.lean` imports `MarkmanShape`, and each also imports `SeedMember`.

**Objects.**
- `Z ∈ ℍ_k`. The torus `X = ℂ^k/(ℤ^k + Zℤ^k)` has the real complex structure `J_Z = siegelJ Z` on `M = ℝ^{2k}`
  (S48).
- `X × X̂`, on `V = M* ⊕ M`. It has the complex structure `dualJ J_Z = [[−J_Zᵀ, 0], [0, J_Z]]` and the action
  `η = etaMat d = [[0, J], [dJ, 0]]` of `√−d` (S48 6(d)).
- S47's family: complex structures `Jfam p q P = P·J₀·P⁻¹` on `ℂ^{p+q}`, with `J₀ = diag(i·1_p, −i·1_q)`.
- **The seed matrix** `seedP Z = [[−Z̄, −Z], [1, 1]]`, of size `2k × 2k`.
- **The `K`-coordinates** `Φ = kMat d : V → ℂ^{2k}`, `Φ(x, m) = m − i√d·Jx`.
- **The action of `Sp(M)` on `X × X̂`**: `lefAct g = [[g^{−T}, 0], [0, g]]`.

**Morphisms.**
- `Φ` takes `(V, η)` to `(ℂ^{2k}, multiplication by i√d)`. It is an isomorphism for `d > 0`.
- `seedP Z` takes `(ℂ^{2k}, J₀)` to `(ℂ^{2k}, J_Z)`.
- `lefAct g` is an automorphism of `(V, η)`.

**Result** `[Lean]`.
- `det_seedP`: `det (seedP Z) = (2i)^k·det Y`, a unit.
- `cx_siegelJ_mul_seedP`: `J_Z·P = P·J₀`. The columns `(−Z̄w, w)` span the `+i` eigenspace of `J_Z`, and the columns
  `(−Zw, w)` the `−i` eigenspace.
- **`jfam_seedP`: `Jfam k k (seedP Z) = J_Z`**, a member of signature `(k, k)`.
- `kMat_mul_eta`: `Φ∘η = i√d·Φ` for `d ≥ 0`. `kMat_mul_dualJ`: `Φ∘dualJ M = M∘Φ` when `M² = −1` and `M` preserves
  `J`. `kMat_mulVec_injective`: `Φ` is injective for `d > 0`.
- **`seed_member`**: `X × X̂` with its `ℚ(√−d)`-action is S47's member `seedP Z`. In `K`-coordinates `√−d` is `√d·i`,
  the complex structure is `Jfam k k (seedP Z)`, and `det (seedP Z)` is a unit.
- `weil_algebraic_of_seed`: S48's `weil_algebraic_of_semiregularTransport` with `P₀ = seedP Z`. This closes the S48
  fix (ledger: "the seed `P₀ = X × X̂` must be a member of S47's family").
- **`lefAct_kLinear_det_one`**: for `g ∈ Sp(M)` (Mathlib's `symplecticGroup`), `lefAct g` has three properties:
  - it commutes with `η`;
  - it is the real matrix `g` in `K`-coordinates (`Φ∘lefAct g = g∘Φ`);
  - its `K`-determinant is `det g = 1` (Mathlib's `SymplecticGroup.det_eq_one`).

**The seed's Weil classes are Lefschetz classes** (`[hand]` on `[Lean]`, with `[memory]` for Milne's theorem).
1. The Weil classes are `Re Ω` and `Im Ω`, where `Ω` spans `⋀^{2k}_K` of the `K`-dual of `V`. An automorphism of
   `(V, η)` multiplies `Ω` by its `K`-determinant. By `lefAct_kLinear_det_one`, every `lefAct g` fixes both classes.
2. `X` is principally polarised by `J`, so `X̂ ≅ X` and `End⁰(X × X̂) ⊇ M₂(ℚ)`. The centraliser of `M₂(ℚ)` in the
   symplectic group of the product polarisation is `Sp(M)` acting diagonally. In the coordinates `M* ⊕ M` that is
   `lefAct g`, because `J·g·J⁻¹ = g^{−T}` for symplectic `g`. So the Lefschetz group of `X × X̂` (the centraliser of
   `End⁰`) lies in `lefAct(Sp(M))` for every `Z` (`[hand]`).
3. By Milne's theorem (1999, `[memory]`; tested in S47 5(a)(B) on nine test-beds, `[script]`), the invariants of
   the Lefschetz group are the classes spanned by products of divisor classes.
4. So at every seed the Weil classes are sums of products of divisor classes, hence algebraic. The input `hseed` of
   `weil_algebraic_of_seed` holds with `Alg` = algebraic classes, by `[hand]` + `[memory]`; not in Lean.
5. This is where products of divisors end. Off the seed, on a generic member of signature `(2, 2)`, the Lefschetz
   group is `U(H)`. The `K`-determinant is a non-trivial character on it, and the Weil classes are 2 exceptional
   classes in `H⁴` (S47 5(a), exact over `ℚ`). The transport has to carry exactly this.

**What is not proved.**
- Steps 2–3 are not in Lean. They need the Lefschetz group and Milne's theorem (CS5, what is
  missing 4).
- The transport (Markman) stays a named input.
- The family `Fam` through `seedP Z` along which Markman transports (the secant sheaf) is not constructed.
- CS1, CS2 and CS5 are open. Their sheets were updated in this stage (construction sheets, "CS1, CS2, CS5 after
  stage 13").

**Worked example: `k = 1`, `Z = i`, `d = 3`.**
- `X = E_i`, and `J_Z = [[0, −1], [1, 0]]`, which is Mathlib's `J`.
- `seedP i = [[i, −i], [1, 1]]`, with `det = 2i = (2i)¹·det(1)`.
- `J(i, 1)ᵀ = (−1, i) = i·(i, 1)ᵀ`, so the first column is the `+i` eigenvector.
- On `V = ℝ⁴ = M* ⊕ M`, `Φ(x, m) = (m₁ + i√3·x₂, m₂ − i√3·x₁)` and `η(x, m) = (Jm, 3Jx)`. Then
  `Φ(η(x, m)) = (−3x₂ + i√3·m₁, 3x₁ + i√3·m₂) = i√3·Φ(x, m)`.
- So `E_i × E_i` carries a `ℚ(√−3)`-action of signature `(1, 1)`, besides its CM by `ℤ[i]`.
- Its Weil classes lie in `H²` and are divisor classes, as step 4 says. In this lowest case they lie in the span of
  S43's four curves (S43: the four curves span the Hodge classes of `E_i × E_i` over `ℤ`).
- `g = [[1, 1], [0, 1]] ∈ SL₂ = Sp₂` acts by `lefAct g`. Its `K`-determinant is 1.

**Physical analogy.**
- `V = M* ⊕ M` is a phase space: positions `x`, momenta `m`. `Φ = m − i√d·Jx` is the oscillator's complex
  coordinate `p − iωq`, and `η` is the generator of the motion, `η² = −d`, frequency `√d`.
- The Weil class `Ω` is a filled Fermi sea: the top wedge of all `2k` orbitals. A unitary change of orbitals
  multiplies it by a determinant; a special unitary one fixes it.
- At the seed every symmetry is special unitary (det 1), and the sea is built from pairs (divisors). Off the seed
  the symmetry group gains a phase, and the sea is a new state that pairs do not reach.

**Ladder line.**
- **Rung.** T3, beyond products of divisors. The seed is the last point where products of divisors still suffice,
  and it is now in Lean as a member of the family. The rung above is the generic member, reached only through the
  transport.
- **Twin.** On the point ladder, a CM point (Heegner) is a seed where a construction exists. Rank 2 needs a
  construction away from such points, which is CS-R2's wall. Both walls ask for a way to move a cycle off its
  special point.
- **The eta quotient.** Absent.
- **Landscape.** `Z = i` gives S43's `E_i × E_i` with a second, `ℚ(√−3)`, Weil structure. `Z = τ·1` gives
  `E_τ^{2k}`, where stage 10 found products of divisors spanning, as the argument predicts.

## Stage 14 (E5, script and record): eta quotients at prime level form one chain spaced by the cuspidal index; the `M₂₄` eta products (27 Nov 2026)

`scripts/numerics/eta_span.py`, `[script]`, standard library, exact (integers and fractions), except the `L`-values
and root numbers of part F, which are in double precision (stated margins). It runs in 2.4 seconds. Sources:
`docs/batches/S51-sources.md` §4 (Rouse–Webb `[P]`; Ligozat `[P]`; Newman, Gordon–Hughes `[S]`; Mason and
Dummit–Kisilevsky–McKay `[S]`); §11 (this stage).

**Objects.**
- **The eta function** (Dedekind's) `η(z) = q^{1/24}∏(1 − qⁿ)`, `q = e^{2πiz}`. An **eta quotient of level `N`** is
  `f = ∏_{δ∣N} η(δz)^{r_δ}`, of **weight** `k = Σr_δ/2`.
- **The criterion** (Newman 1957–59, Gordon–Hughes 1993). Suppose `Σδr_δ ≡ 0` and `Σ(N/δ)r_δ ≡ 0 (mod 24)`. Then `f`
  transforms like a form on `Γ₀(N)` with the character `χ(d) = ((−1)^k∏δ^{r_δ}/d)`.
- **Ligozat's order** of `f` at the cusp `c/d`: `N/(24·gcd(d, N/d)·d)·Σ gcd(d, δ)²r_δ/δ`. `f` is **holomorphic** when
  every order is `≥ 0`, and a **cusp form** when every order is `> 0`.
- `M_k(Γ₀(N))`, `S_k(Γ₀(N))`: the modular forms and the cusp forms of weight `k` with trivial character. The
  difference `M_k/S_k` is the **Eisenstein part**.
- At a prime `p`:
  - the eta quotients are `η(z)^aη(pz)^b`, with orders `(a + pb)/24` at `∞` and `(pa + b)/24` at `0`;
  - the character is trivial iff `b` is even;
  - `u = η(z)/η(pz)`, `r_p = 24/gcd(12, p − 1)`, and `n_p = numerator((p − 1)/12)`, **the cuspidal index** (the
    order of the cuspidal group, Ogg). By stage 6, `u^{r_p}` is a function on `X₀(p)` with divisor
    `n_p((0) − (∞))`.
- **`M₂₄`** (the Mathieu group, of order 244823040) permutes 24 points. A **cycle shape** `∏δ^{a_δ}` lists its cycle
  lengths, with `Σδa_δ = 24`. Its **eta product** is `∏η(δz)^{a_δ}`.

**Morphisms.**
- Multiplication by `u^{r_p}` preserves the weight and the character, and moves the order at `∞` down by `n_p` and
  the order at `0` up by `n_p`.
- `f ↦ (c(p))_p`: the Hecke eigenvalues of a multiplicative form.
- **Modularity** (Wiles et al.) attaches to each elliptic curve `E/ℚ` of conductor `N` a newform with `c(p) = a_p(E)`.
  It is used here only to name the curve whose point counts the script matches.

**Result** `[script]`.
- **A. Dimensions.** `dim M_k`, `dim S_k` by the genus formula. Checked values: `S₂(Γ₀(p))` has dimension `1, 2, 2,
  32, 422` at `p = 11, 23, 37, 389, 5077`.
- **B. Weights** (Rouse–Webb, Lemma 12). An eta quotient of level `p` with trivial character, even a weakly
  holomorphic one, exists in weight `k` exactly as follows (`k ≤ 48`):
  - every even `k` at 11 and 23 (`≡ 11 (mod 12)`);
  - `12 ∣ k` at 37 and 5077 (`≡ 1 (mod 12)`);
  - `4 ∣ k` at 389 (`≡ 5 (mod 12)`).
- **C. The chain.** In each weight, the holomorphic eta quotients of level `p` are `f₀·u^{j r_p}`, `j = 0, 1, …`. The
  step is `(a, b) ↦ (a + r_p, b − r_p)`, and the orders at `∞` are spaced by exactly `n_p`. Asserted for every prime
  `p < 1000`, for 5077, and for every even `k ≤ 48`. So the number of them is at most `⌊(p + 1)k/(12n_p)⌋ + 1`, and
  they are linearly independent, because their orders at `∞` are distinct.
- **D. Spanning.**
  - Weight 2 on the ladder:
    - at 11, exactly `η(z)²η(11z)²`, which **spans `S₂(Γ₀(11))`**;
    - at 23, exactly `η(z)²η(23z)²`, which spans one of the two dimensions;
    - at 37, 389 and 5077, none.
  - **No `M₂(Γ₀(p))` is spanned** for `p < 1000`: every weight-2 eta quotient of prime level is a cusp form, and
    `M₂` has an Eisenstein line.
  - `n_p = 1` ⇔ `p − 1 ∣ 12` ⇔ `X₀(p)` has genus 0 (`p = 2, 3, 5, 7, 13`).
  - For `p < 1000` and even `k ≤ 48`:
    - **`M_k(Γ₀(p))` is spanned by eta quotients of level `p` exactly at the genus-0 primes**, in every weight where
      they exist;
    - `S_k(Γ₀(p)) ≠ 0` is spanned exactly there and at `(p, k) = (11, 2)`.
- **E. `M₂₄`** (record for S50). For each of the 21 cycle shapes:
  - Take `N = (least cycle)·(largest cycle)` and `k = (number of cycles)/2`. The eta product is then **a cusp form on
    `Γ₀(N)` with character `χ`**: Ligozat's order is `> 0` at every cusp.
  - It is balanced: `a_δ = a_{N/δ}`.
  - It is **multiplicative**: its coefficients satisfy the Hecke relations of weight `k` and character `χ` up to
    `n = 400`.
- **F. The six of weight 2** (`[1²11²]`, `[1·2·7·14]`, `[1·3·5·15]`, `[2²10²]`, `[2·4·6·12]`, `[6⁴]`).
  - **They are the newforms of 11a1, 14a1, 15a1, 20a1, 24a1 and 36a1**: `c(p) = p + 1 − #E(𝔽_p)` for every good
    `p < 400`.
  - Each has root number `+1`: `F(1/t) = t²F(t)` at `t = 1.3` to `10⁻¹⁰`. By hand, the shapes are balanced, so the
    Fricke sign is `i^{−k} = −1`.
  - Each has `L(f, 1) = 0.2538, 0.3302, 0.3502, 0.4707, 0.5391, 0.7011` (margin `> 0.1`), so each has analytic rank
    0.
  - The weight-1 shape `[1·23]` is `(θ_{[1,1,6]} − θ_{[2,1,3]})/2` for `n ≤ 400`, the class-group character of
    `ℚ(√−23)` (`h = 3`).

**Why the chain decides it** (`[hand]`, asserted in C).
- Two eta quotients of the same weight and level `p` differ by a weight-0 eta quotient `u^c` with trivial character,
  and the congruences force `r_p ∣ c`.
- `u^{r_p}` has order `−n_p` at `∞`. So the orders at `∞` run through one residue class modulo `n_p` inside
  `[0, (p + 1)k/12]`; the two orders always add up to `(p + 1)k/12`.
- `dim S_k(Γ₀(p))` grows like `(p + 1)(k − 1)/12`. So spanning needs `n_p` small. At `n_p = 1` (genus 0) every order
  is reached, and `u^{r_p}` is a Hauptmodul (the generator of the function field of `X₀(p)`, of degree 1).
- 11 is the one prime of positive genus where it still happens: `n₁₁ = 5`, genus 1, weight 2.

**Not done.**
- Higher levels `N = pm`, where Rouse–Webb find more spanned spaces. This is a lead for CS-L37 (ledger).
- Which result is in which `M₂₄` paper (S51-SOURCES §4).
- The moonshine side: the coefficients as virtual characters (Mason) are not computed. S50 is not staged.

**Worked example: weight 12, where `Δ` lives.**
- At every prime the chain in weight 12 contains `Δ(z) = η(z)²⁴` and `Δ(pz) = η(pz)²⁴`, `gcd(12, p − 1)` steps of
  `u^{−r_p}` apart.
- At 13 (genus 0) it runs one step past each end: 15 eta quotients, with orders at `∞` equal to `0, 1, …, 14`. That
  is all of `M₁₂(Γ₀(13))` (dimension 15).
- At 37: 13 quotients, orders `1, 4, 7, …, 37` (spacing `n₃₇ = 3`), against `dim S₁₂(Γ₀(37)) = 35`.
- At 5077: 13 quotients, spacing 423, against 4655.
- At 11 the chain is `Δ(z)`, `η(z)¹²η(11z)¹²`, `Δ(11z)`. The middle term is `(η(z)²η(11z)²)⁶`, the sixth power of
  the level-11 form. Its order at `∞` is 6, midway between those of `Δ(z)` (1) and `Δ(11z)` (11).

**Physical analogy.** A comb with teeth `n_p` apart, laid across a band of width `(p + 1)k/12`,
resolves only one mode in `n_p`. A spectrum is resolved completely only when the comb's spacing is 1, which here is
genus 0. At 11 the band in weight 2 is so narrow (width 2, one cusp-form mode) that one tooth is enough.

**Ladder line.**
- **Rung.** The eta quotient reaches the newform only at rank 0: 11a1 on the ladder, and the six weight-2 `M₂₄` shapes,
  all rank 0. At the rungs of rank `≥ 1` (37, 389, 5077) no weight-2 eta quotient exists. There the chain's spacing
  is the order of the cuspidal group (`3, 97, 423`), which is the torsion and Eisenstein side. So the rank lives off
  the eta quotients, as the plan's opening paragraph put it.
- **Twin.** On the cycle ladder, products of divisors span the Hodge classes only at the bottom and at the seed
  (stages 10, 13), and the Weil classes are what they miss. Here products of etas span only at genus 0 and at 11, and
  the newforms of positive rank are what they miss (an analogy between the two "product" constructions, not a
  theorem).
- **The eta quotient.** It is the subject. Its log-derivative (stage 1) reaches the Eisenstein line that the eta
  quotients themselves never reach in weight 2 (D).
- **Landscape.** `[1²⁴] = Δ` (`τ`). `[1²11²]` is the level-11 form. The congruence `Δ ≡ η(z)²η(11z)² (mod 11)` (S47
  stage 1; S48 7(a)) is the `11A` twining of `M₂₄` at the bottom of the chain.

## Stage 15 (D4): the named inputs and the independent review (27 Nov 2026)

**Objects and morphisms.**
- The ten named inputs of S42–S48, with S51's `maninLattice`, `Modularity37` and `CentreClause` (`docs/batches/S51-inputs.md`,
  rows 1–12), each with three checks: not the conclusion, true as stated, witnesses.
- Four independent readers with no access to this file's conclusions. They read the Lean files in full: BSD part 1
  (ManinInput, AnalyticHalf37, GeneralisedBSD, ShaTwo, ParityAtTwo, EtaLogDeriv, EtaQuotientPrime), BSD part 2 (the
  rank and cubic-field files), the Hodge side (Product*, CodimTwo, Seed*). The fourth checked the stage table and
  queue against the Lean and the scripts.
- The polarisation `IsPolarisedBy H P` (S48 `WeilSeed/MarkmanShape.lean`): `H` hermitian, `J = Jfam p q P` with `JᴴHJ = H`,
  and `−i·H·J` positive definite; and `IsKRational d H`, entries in `ℚ(√−d)`.

**Result.**
- 15(a) `[Lean]`: F1 fixed (`PoincareFormula` on a locus); witnesses for rows 1 and 5.
- 15(b) `[Lean]`: `SemiregularTransport d H Fam Alg φ` requires one `K`-rational `H` polarising every member (F5);
  witnesses `isPolarisedBy_one`, `isKRational_sigForm`.
  `CentreClause` requires `CH` finitely generated (F7).
- 15(b) recorded: F6 (`a₃₇` carries the parity), F8 (11a1's rank stays CS-R1), F9 (`hseed` is the seed by design).
- 15(b) wording and scripts: the dispositions are listed in `docs/batches/S51-inputs.md`. No statement became weaker
  except the two inputs above, which became true.

**Worked example: the Riemann conditions at `J₀`.**
- With `H = diag(1, −1)` and `J₀ = diag(i, −i)` (`p = q = 1`): `J₀ᴴHJ₀ = diag(−i·1·i, i·(−1)·(−i)) = diag(1, −1) = H`.
- `−i·H·J₀ = −i·diag(i, i) = 1`, positive definite. So `E = Im H` satisfies `E(Jx, Jy) = E(x, y)` and `E(x, Jx) > 0`.
- With `H = 1` instead, `−i·J₀ = diag(1, −1)` is not positive: the same complex structure, the wrong form.
- Every member `J = PJ₀P⁻¹` is polarised by the complex form `(P⁻¹)ᴴ·H·P⁻¹`, so the Riemann conditions alone cut
  nothing. What cuts is rationality: the input fixes one `K`-rational `H` for the whole family (`IsKRational d H`;
  `sigForm` is rational for every `d`). A generic `P` gives a torus that no `K`-rational form polarises; S47's Hodge
  statements still hold there, and the transport claims nothing.

**Analogy.** A thermometer calibrated on the bench and then trusted in the field. The calibration (the
seed) and the continuity of the reading along a path (the transport) are not enough if the path leaves the range
where the instrument works. The polarisation is the instrument's range: inside it, algebraic classes move with the
family; outside it, there may be nothing algebraic to move.

**Ladder line.**
- **Rung.** The review moved no rung. The BSD rungs keep their inputs: 11a1 (four), 37a1 (`Modularity37`).
  Every rank, torsion and `Ш[2]` statement is in Lean without inputs.
- **Twin.** Both ladders' conditional theorems now have inputs that are true as stated: on the BSD side by
  construction, on the Hodge side after F5.
- **The eta quotient.** Unchanged; `EtaLogDeriv`'s header now states the congruence correctly.

**Ledger rows.** Four new rows (Stage 15(b), above); the stage-12 review row is closed.

**Queue update.** Row 16 done; row 17 (the package, stage 16) next.

## Stage 16 (D1–D3): the package (27 Nov 2026)

`docs/batches/S51-package.md`, an unpublished working note, `docs/DICTIONARY.md` §12, `docs/ROADMAP.md` row S51,
`docs/PROOF-OUTLINES.md` (five script stages). No new Lean and no new script; the Lean files were last built in 15(b).

**Objects and morphisms.** The objects of the batch, named once for a reader who has not seen this file: the
Mordell–Weil group and its rank, the 2-descent map `P ↦ x(P) − T` into `A^×/(A^×)²`, the Selmer group, `Ш`, the
Brauer group as its function-field twin, saturation, the regulator, the root number, the analytic rank, the
Rankin–Selberg `L`-function, the Néron–Severi group and the Picard number, the Tate conjecture, the eta quotient, the
cuspidal group, the Eisenstein ideal, the modular symbol, the Gross–Kudla–Schoen cycle (DICTIONARY §12, each with an
old name, a definition and an example from this batch).

**Result** `[Lean]`, `[script]` and `[source]` as graded in the entries it collects.
- The two ladders, rung by rung, with the Lean name or script at each rung (package §2).
- The ledger: every row has a final status (pursued, construction sheet, or out of scope with an S52 candidate);
  the package's Appendix A is a copy.
- The named inputs after the independent review (package §7, `docs/batches/S51-inputs.md`).

**Worked example: one rung read across.** 37a1. Point side: `E(ℚ) ≅ ℤ` (`nonempty_addEquiv_int_point_curve37a1`),
`#Sel₂ = 2` (`card_selmerGroup₂_curve37Model_eq_two`), `Ш[2] = 0` (`sha_torsionBy_two_curve37Model`), odd analytic order
under `Modularity37` (`finrank_le_analyticOrder_37a1`), `R = 0.0511114082…` and `L′(1) = 0.3059997738…` by script.
Eta side: `n₃₇ = 3`, and the Eisenstein curve 37b1 has `L(E, 1)/Ω = 1/3`. Cycle side: `E × E` for 37a1 has `ρ = 3`
(no CM), the middle rung.

**Analogy.** A survey map after the fieldwork: the map adds no ground, but every path on it now has a
name, a grade and a place where it stops.

**Ladder line.**
- **Rung.** No rung moved. Ranks 1, 2, 3 in Lean; rank 0 for 11a1 is CS-R1; BSD's quotient at ranks 0–3 by script.
- **Twin.** `ρ = 2, 3, 4` in Lean; `ρ − 2` is the rank over `𝔽_q(E)` and `Br` is `Ш` (12(D)).
- **The eta quotient.** One chain at each prime, spaced by `n_p`; the divisor `n_p((0) − (∞))` in Lean.

**Ledger rows.** None new; the 31 open rows were given final statuses in this stage.

**Queue update.** Row 17 done. The queue is empty. The S52 candidates are in the package, §10.

