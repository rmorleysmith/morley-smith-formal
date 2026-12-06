# S69: the functional equation of `L(P, s)` by Rankin–Selberg

The author's choice, 1 Dec 2026: take the Rankin–Selberg route. Keep Hecke over `K = ℚ(ζ₁₂)` as a
parallel or later route.

## The identity (stage 0, done 1 Dec 2026)

The Hecke character of `P` splits (`scripts/numerics/zeta12_rankin_split.py`) as
`ψ = Φ₁∘N_{K/ℚ(i)} · Φ₂∘N_{K/ℚ(ρ)}`. Here:
- `f₁ = ∑ aₙqⁿ = ¼ ∑_{α ∈ ℤ[i]} Φ₁(α) q^{N(α)} ∈ S₂(Γ₀(144), χ₁₂)` (level 144, not 288 as first written: corrected 1 Dec 2026 by PARI and by the eta-quotient form of stage 1(d), `scripts/numerics/zeta12_f1_eta.py`), where `Φ₁(α) = ω₁(α)ᾱ` with
  `α ≡ 1 mod (2 + 2i)` and `ω₁` of order 8 on `𝔽₉^×`; the coefficients lie in `ℚ(√−2)`;
- `f₂ = ∑ bₙqⁿ = ⅙ ∑_{β ∈ ℤ[ρ]} ω₂(β)β² q^{N(β)} = η(2z)³η(6z)³ ∈ S₃(Γ₀(12), χ₋₃)`.

Checked exactly at every prime `p < 200` to order `T⁶` (`scripts/numerics/zeta12_rankin_selberg_p.py`):

  `L(ψ, s) = (1 + 27·9^{−s}) · L(2s − 3, χ₋₄) · D(s)`,   `D(s) = ∑ aₙbₙ n^{−s}`,

with `χ₋₄ = χ₁₂χ₋₃`, the product of the nebentypes.

The completed function is `Λ(s) = 20736^{s/2} Γ_ℂ(s) Γ_ℂ(s − 1) L(ψ, s)`, and it satisfies
`Λ(4 − s) = −Λ(s)`.
- `20736 = |d_K| · N𝔣 = 144²`.
- The Gamma factors come from the Hodge types `(2,1)` and `(0,3)`.
- PARI `lfuncheckfeq` gives `10⁻¹³⁵` with `W = −1` and fails with `W = +1` (printed only).

## What the corpus already has (reuse, do not redo)

- `Zeros/EisensteinTheta.lean`: `Θ_z(t) = ∑ e^{−πt|cz+d|²/y}`, with `Θ_z(1/t) = tΘ_z(t)` by
  two-variable Poisson summation, built from Mathlib's one-variable formula.
- `Zeros/EisensteinFE.lean`: continuation, `Λ(z, 1 − s) = Λ(z, s)`, residue `π`, and
  `SL₂(ℤ)`-invariance, via Mathlib's `WeakFEPair`.
- `EpsteinZeta/FunctionalEquation.lean`, `EpsteinZeta/PlanarLattice.lean`: the Epstein functional equation in every rank,
  and for the ideal lattices of imaginary quadratic fields.
- `RankinSelberg/`:
  - `Kernel.lean`: any nonnegative kernel `F` with finite moments gives a completed `Λ_F` with
    `Λ(1 − s) = Λ(s)`, poles and residues;
  - `Unfolding.lean`, `CosetSum.lean`: the strip and `Γ∞ \ PSL₂(ℤ)`;
  - `Trace.lean`: the level-`N` trace kernel;
  - `Identity.lean`, `Continuation.lean`, `LFunction.lean`: the level-one case;
  - `TwoForms.lean`: `f ⊗ ḡ` of equal weight by polarisation;
  - `Level11.lean`: `Γ₀(11)`.
- `Zeta12/JacobiHecke.lean`, `Zeta12/TateGlobal.lean`: `ψ`, `χ_f`, and Tate's `W = −1`. Stage 6
  must meet this.
- Eta-quotient and CM-theta technology: S54 (`modularity_curve32`, `modularity_curve27`, the
  Jacobi triple product), S56 (theta series on `ℍ`), and S62 (`IdealSum`).

## What is new

The existing machinery is weight 0, level 1 (or a trace to level 1), with no character, and pairs
forms of equal weight. Here the weights are 2 and 3, there are nebentypes, and the levels are 144
and 12. So the classical (Shimura) integral needs a weight-one Eisenstein series with character:

  `⟨f₂, f₁^ρ · E₁(·, s̄; χ)⟩_{Γ₀(N)} = c · Γ(s + 2)(4π)^{−(s+2)} D(s + 2)`,
  `E₁(z, s; χ) = ∑_{Γ∞\Γ₀(N)} χ(d) (cz + d)^{−1} Im(γz)^s`.

## Stages

0. **Identity and constants.** Done (above).
1. **Local identity in Lean.**
   - (a) Done 1 Dec 2026 (`PsiRankinSelberg/LocalRankin.lean`): for Hecke sequences `a, b` at a good prime,
     `(1 − e₁T + e₂T² − e₃T³ + e₄T⁴) ∑ aₖbₖTᵏ = 1 − PQT²` as formal power series. The order-4
     recurrence is a polynomial identity, and `satake_product` identifies the left factor.
   - (b) Done 1 Dec 2026 (`PsiRankinSelberg/HeckeSplit.lean`, `psi_split`): for every `π ∈ O_K` prime to 6,
     `χ_f(π)σ₁(π)²σ₇(π)³σ₁₁(π) = Φ₁(N₁π)·Φ₂(N₂π)`.
     - `Φ₁(a + bi) = (−1)^b ω₁(a + bi)(a − bi)`. The sign `(−1)^b` replaces the choice of a primary
       generator and makes `Φ₁` unit-invariant (`Phi1_mul_I`, `Phi1_neg`). For primary `α` it is
       Hecke's `ω₁(α)ᾱ` (`Phi1_of_even`).
     - `Φ₂(β) = ω₂(β)β²` is unit-invariant (`Phi2_mul_rho`, `Phi2_neg`).
     - Infinity types: `\overline{N₁π} = σ₁₁σ₇` and `N₂π = σ₁σ₇` (`normI_conj`, `normRho_spec`).
     - Finite parts: the check splits by the Chinese remainder theorem. At 2 it is
       `χ₂ = (−1)^{b(N₁π)}·ω₂(N₂π)` on the 12 units of `O/2` (`part_two`); at 3 it is `χ₃ = ω₁(N₁π)`
       on the 72 units of `O/3` (`part_three`). Since `N₁π ≡ π² mod 𝔭₃`, only `ω₁²` is seen there.
     - The Jacobi sums of `JacobiHecke` factor: `α₁α₂α₉ = Φ₁(N₁π)Φ₂(N₂π)` at the twelve primes
       (`jacobi_split_13` … `jacobi_split_277`).
   - (c) Done 1 Dec 2026. The coefficients of `f₁`, `f₂` are Hecke sequences, and `f₂` is the eta
     quotient at every `n` prime to 6 (not only to a Sturm bound).
     - `PsiRankinSelberg/HeckeLadder.lean` (0c23976): S56's `LadderRing` sums with any multiplicative weight
       `g : R →* S`, `cW`. Multiplicative (`cW_mul`); at split primes
       `heckeSeq (gπ + gπ̄) (gπ·gπ̄)` (`cW_split_hecke`); at inert primes `heckeSeq 0 (−g q)`
       (`cW_inert_hecke`).
     - `PsiRankinSelberg/ThetaCoeffs.lean` (0c23976): the weights `g₁(α) = ω₁(α)ᾱ` on `ℤ[i]`, `g₂(β) = ω₂(β)β²`
       on `ℤ[ω]`, equal to `Φ₁`, `Φ₂` on primary elements (`g1_eq_Phi1`, `g2_eq_Phi2`).
       `aₙ = coeffA n`, `bₙ = coeffB n`. For every prime `p ≥ 5`,
       `a_{pᵉ} = heckeSeq a_p (χ₁₂(p)p) e` and `b_{pᵉ} = heckeSeq b_p (χ₋₃(p)p²) e`
       (`coeffA_prime_pow`, `coeffB_prime_pow`). With stage 1(a) this gives the local Rankin–Selberg
       factor `1 − χ₋₄(p)p³T²` at every `p ≥ 5` (`rankin_local_P`).
     - `PsiRankinSelberg/Eta26Series.lean` (20bb383): `η(2z)³η(6z)³ = q·P(q²)³P(q⁶)³` from Jacobi's identity at
       two scales, its coefficients as a sum over pairs `m(m+1) + 3m′(m′+1) = N`
       (`coeff_eta26Series`).
     - `PsiRankinSelberg/EtaLattice.lean` (26abd2f): for odd `n`, `2c_n = Σ_{a² + 3b² = n} (a² − 3b²)`
       (`two_mul_coeff_eta26_sq`). The parity of `m + m′` splits the pairs into the classes of
       `ωβ` and `ω²β`; in each, the weight is a quadratic in `(a, b)` whose linear part cancels.
     - `PsiRankinSelberg/Eta26Hecke.lean`: `bₙ = c_n(η(2z)³η(6z)³)` for `n` prime to 6 (`coeffB_eq_eta26`). Each
       primary `β` of odd norm has exactly two associates `±u(β)β` in `ℤ[√−3]`, giving a bijection
       `{β primary, Nβ = n} × {±1} → {a² + 3b² = n}` (`two_mul_coeffB_sum`). The six units are
       distinct mod 3 (`unit_mod_three`), and a unit keeping `ℤ[√−3]` is `±1` (`unit_of_even`).
       On `ℤ[√−3]`, `ω₂ = 1`, so `g₂ = (a + b√−3)²` and the cross terms cancel under `b ↦ −b`.
     - `PsiRankinSelberg/Eta26Form.lean`: **`f₂ = η(2z)³η(6z)³ ∈ S₃(Γ₁(12), χ₋₃)`** (`eta26Form`,
       `eta26Form_mem_cuspFormCharSpace`, `eta26Char_eq`), by TauCeti's eta-quotient criterion
       (Newman's congruences `Σδr_δ = Σ(12/δ)r_δ = 24`, Ligozat's orders positive). These are the
       linear admissibility conditions on exponent vectors met in June 2026
       (`Fugue/02-threads/composition-algebra.md`, `eta_compose.py`). Its `q`-expansion is
       `eta26Series`, so **the `n`-th coefficient of the cusp form is `bₙ` for every `n` prime to 6**
       (`qExpansion_eta26Form_eq_coeffB`, `w = e^{2πi/24}`, `w24_rel`). From the libraries: `L(f₂, s)`
       entire, its Dirichlet series on `Re s > 5/2`, Hecke's two-form functional equation at
       level 12 (`functional_equation_eta26`).
     - `coeffB` misses `b₃ = −3` by definition; `D(s)` is unaffected, since `a₃ₖ = 0`.
   - (d) Done 1 Dec 2026: **`f₁ ∈ S₂(Γ₀(144), χ₁₂)` by eta quotients, for every `n`.** The author
     pointed back to the June Newman and Ligozat conditions; they apply to `f₁` too, once `f₁` is
     split into its coordinates in `ℤ[ζ₈]`. With `E(z) = Σ_{n ≥ 1} χ₋₃(n) n q^{n²}` and
     `θ(z) = Σ q^{t²}`:
     `f₁ = g + √−2·h`, `g = F₁ + 2F₂`, `2h = F₃ − F₁ + 2F₄ − 2F₂`, where
     `F₁ = E(z)θ(36z)`, `F₂ = E(4z)θ(9z)`, `F₃ = E(z)θ(4z)`, `F₄ = E(4z)θ(z)`
     (script `scripts/numerics/zeta12_f1_eta.py`, cb3cc2b).
     - `PsiRankinSelberg/F1Lattice.lean` (eb6b3c0): the four `ζ₈`-coordinates of `aₙ` are lattice series over
       `ℤ²` with exponent `a² + b²`; the identities above hold as power series
       (`cSer_zero_eq`, `two_mul_cSer_one_eq`, `cSer_two`, `cSer_three`). The proof averages over
       the eight symmetries of `a² + b²` and then compares two tables of weights mod 12 by `decide`
       (144 residue pairs). `ser_embed` carries each product `E(dz)θ(d′z)` to `ℤ²`. Link with
       stage 1(c): `two_mul_coeffA`.
     - `PsiRankinSelberg/F1Form.lean` (f7f215c): `E(z) = η(3z)²η(12z)²/η(6z)` (`eBlock`), from Jacobi's
       `P²ψ = 2A₁` (S54 `pent_sq_mul_psi`, the weight-3/2 identities of S54) and Gauss's
       `ψ·P(x²) = 2P(x⁴)²` (S56 `psiTwo_mul_pent`, with `ψ = 2Ψ(x²)`, `psi_eq_two_psiTwo`); and
       `θ(z) = η(2z)⁵/(η(z)²η(4z)²)` (`thBlock`, S56 `phi_mul_pent`). So each `F_i` is an eta
       quotient of level 144. Newman's congruences and Ligozat's orders (all positive) make it a cusp
       form on `Γ₁(144)` (TauCeti `etaQuotientCuspForm`). Its nebentypus is `(3/d) = χ₁₂(d)`
       (`charF_eq`, by `(δ/d) = (2/d)^i(3/d)^j` for `δ = 2^i3^j`).
       `f1Form = F₁ + 2F₂ + ((w³ + w⁹)/2)(F₃ − F₁ + 2F₄ − 2F₂)`, and **its `n`-th coefficient is
       `aₙ` for every `n`** (`qExpansion_f1Form_coeff`); `f1Form_mem_cuspFormCharSpace`. From the
       libraries: `L(f₁, s) = Σ aₙn^{−s}` on `Re s > 2` (`hasSum_L_f1`), entire, and Hecke's
       two-form functional equation at level 144 (`functional_equation_f1`).
     - So both factors are now cusp forms with nebentypus in Lean: `f₁` at level 144 with `χ₁₂`,
       `f₂` at level 12 with `χ₋₃`. The twisted theta inversion of stage 2 is no longer needed for
       `f₁`; it is still needed for the Eisenstein series `E₁(z, s; χ₋₄)` of stage 3, at level 144.
2. **Weight-one twisted theta inversion.** `Θ_z^{(1),χ}(t) = ∑ χ(d)(c z̄ + d) e^{−πt|cz+d|²/y}`.
   This is Poisson summation with a harmonic polynomial of degree 1 and a character, extending
   `Zeros/EisensteinTheta`. The Gauss sum of `χ` enters here.
   - **Done 1 Dec 2026 in Lean** (`PsiRankinSelberg/TwistTheta.lean`; numerics `scripts/numerics/s69_stage2_theta.py`).
     One variable: shifted, phased Poisson summation with and without a linear factor, from
     Mathlib's functional equations of `jacobiTheta₂` and `jacobiTheta₂'`. Two variables:
     `P(c, d) = c z̄ + d`, `Q(c, d) = |cz + d|²/y`, and **the shifted inversion**
     `Σ P(v + α) e^{−πtQ(v + α)} = t^{−2} Σ e(α₂c − α₁d) P(c, d) e^{−πQ(c, d)/t}` (`tsum_twistTerm_eq`):
     Poisson in `d`, exchange (the kernel is summable on `ℤ²`), Poisson in `c`. **Periodic weights**:
     `Θ_φ(t) = N^{−3} t^{−2} Θ_{φ'}(1/(tN²))` with the symplectic finite Fourier transform
     `φ'(w) = Σ_r φ(r) e((r₂w₁ − r₁w₂)/N)` (`wTheta_inv`). **The character**: for `φ = χ₋₄(d)` on
     `(ℤ/4)²`, `φ' = 4·g(χ₋₄)·[w₂ = 0]·χ₋₄(w₁)` with `g(χ₋₄) = 2i` (`symplFT_chiWeight`, from the corpus'
     `gaussSum_chiFour` and `chiFour_isPrimitive`), so the dual series runs over `4 | d` weighted by
     `χ₋₄(c)` (`wTheta_chiWeight_inv`). **Level 144**: `Σ_{144 | c} χ₋₄(d) P_z e^{−πtQ_z}` is the
     level-4 series at the point `144z` and time `144t`, since `P_z(Nc, d) = P_{Nz}(c, d)` and
     `Q_z(Nc, d) = N Q_{Nz}(c, d)` (`pf_level`, `qf_level`). This replaces the level-144 transform
     `φ' = 36·2i·χ₋₄(w₁/36)[36 | w₁]` of the script, which stays as an exact check.
     Commits 9134c86, 39787d8, cfb69f4.
3. **`E₁(z, s; χ)`.** Continuation and functional equation as a `WeakFEPair`, with weight and root
   number from stage 2.
   - **Done 1 Dec 2026 in Lean** (`PsiRankinSelberg/TwistFE.lean`, commit 23b1444). For a weight `φ` on `(ℤ/N)²`,
     `E_φ(z, s) = Σ φ(v) P(v) Q(v)^{−s}` (`twistSeries`; `P(v)(cz + d) = yQ(v)`, so this is
     `y Σ φ(v)(cz + d)^{−1} Q(v)^{1−s}`, weight one at `s − 1`). `G_φ(t) = Θ_φ(t/N)` is continuous and
     decays exponentially (the `v = 0` term vanishes, `Q ≥ r(z)²/y` elsewhere), and
     `G_φ(1/x) = N^{−1}x²G_{φ'}(x)`; so `(G_φ, G_{φ'})` is a strong `WeakFEPair` of weight 2 with
     root number `N^{−1}` (`twistFEPair`). Hence `Λ_φ` is **entire** (`differentiable_completedTwist`),
     **`Λ_φ(2 − s) = N^{−1}Λ_{φ'}(s)`** (`completedTwist_two_sub`), and
     **`Λ_φ(s) = N^s π^{−s} Γ(s) E_φ(z, s)` for `Re s > 3/2`** (`completedTwist_eq`). For `χ₋₄`:
     `Λ_χ(2 − s) = 4^{−1}Λ_{φ'}(s)` with `φ'(w) = 8i[w₂ = 0]χ₋₄(w₁)` (`completedTwist_chi_two_sub`).
     Level 144 enters through the point `144z` (`pf_level`, `qf_level`). No poles: neither theta
     function has a constant term.
4. **Unfolding at `Γ₀(N)` with nebentype.** Extend `Unfolding`/`CosetSum` from `Γ∞ \ PSL₂(ℤ)` to
   `Γ∞ \ Γ₀(N)` (cusp `∞`), and `Trace.lean` to complex-valued kernels of weight 1.
   - **Plan (1 Dec 2026, from the stage-4 search).** The integrand is `H(z) y^{−1} E_φ(z, s)` with
     `H = f₁ · \bar f₂ · y³` and `φ(c, d) = χ₋₄(d)[144 | c]`, our stage-3 series. Why this is
     `Γ₀(144)`-invariant: for `γ ∈ Γ₀(N)` with bottom row `(e, f)`,
     `H(γz) = χ₁₂χ₋₃(f)(ez + f)^{−1} H(z) = χ₋₄(f)(ez + f)^{−1}H(z)` (weights 2 and 3 differ by one;
     the characters multiply, which is the graded-monoid fact of `docs/ETA-MONOID.md`), while
     `y^{−1}E_φ(γz, s) = \bar χ₋₄(f)(ez + f) y^{−1}E_φ(z, s)` because `P_{γz}(v) = P_z(vγ)/(e z̄ + f)` and
     `Q_{γz}(v) = Q_z(vγ)`. Writing each nonzero `v = m·(c, d)` with `(c, d)` primitive,
     `E_φ = L(2s − 1, χ₋₄) · Σ_{(c,d) primitive, N | c} χ₋₄(d) P Q^{−s}`, and for the `γ` with bottom
     row `(c, d)` the summand times `H y^{−1}` is `H(γz) Im(γz)^{s−1}`. Unfolding gives
     `∫_{Γ₀(N)\ℍ} H y^{−1} E_φ dμ = 2 L(2s − 1, χ₋₄) Γ(s + 1)(4π)^{−(s+1)} Σ aₙ bₙ n^{−(s+1)}`
     (`bₙ` real). Absolute convergence for `Re s > 3/2` from `|f₁| y`, `|f₂| y^{3/2}` bounded.
     Steps:
     - (a) **generic unfolding** for any `H ≤ PSL₂(ℤ)` containing `Γ∞` and any fundamental domain
       of `H` (nonnegative, then complex with a finite-norm hypothesis) — generalises
       `Unfolding.lean`, using TauCeti's `subgroup_iUnion_out_inv_smul` and
       `isFundamentalDomain_subgroupOf_iff`;
     - (b) `Γ∞ \ Γ̄₀(N)` ↔ primitive `(c, d)` with `N | c`, modulo `±` (generalises `CosetSum`);
     - (c) the primitive decomposition `E_φ = L(2s − 1, χ) × coset sum`;
     - (d) the invariance identities for `H` and `y^{−1}E_φ` (from `mul_mem_functionCharSpace`);
     - (e) the strip integral `∫_strip f \bar g y^{s+1} dμ = Γ(s+1)(4π)^{−(s+1)} Σ aₙ \bar bₙ n^{−(s+1)}`
       (generalises `StripLIntegral`'s `|f|²` case and `TwoForms`).
     Library listing (1 Dec 2026, octo then grep): Mathlib has `Gamma0`, `cuspOrbitInfty`,
     `UpperHalfPlane.petersson`; TauCeti has `peterssonInner`, `peterssonInnerCosets` (level `N`,
     sum over `SL₂(ℤ)/Γ` of `∫_𝒟`), `cuspFormCharSpace` orthogonality, `fdHalfOpen`,
     `isFundamentalDomain_iUnion_out_inv_smul_fdo(_withCenter)`, and `covolume_eq_index_mul_covolume`.
     Neither has an Eisenstein series with character, a `Γ∞ \ Γ₀(N)` coset sum, or a Rankin–Selberg
     unfolding (grep for `unfold`, `Gamma_infty`, `eisenstein.*char` over
     `NumberTheory/ModularForms` of both).
   - **4(a) and 4(d) done 1 Dec 2026 in Lean.** `PsiRankinSelberg/UnfoldGamma0.lean`: for any `H ≤ PSL₂(ℤ)`
     containing `Γ∞` and any fundamental domain `s` of `H`, `∫_strip G = ∫_s Σ_{p ∈ H/Γ∞} G(p⁻¹z)`
     (`lintegral_strip_eq_fd_tsum`; complex form `integral_strip_eq_fd_tsum` under
     `∫_strip ‖G‖ < ∞`); `Gamma0bar N`, `GammaInf_le_Gamma0bar`, and `integral_strip_eq_Gamma0_tsum` on
     TauCeti's tiling. `PsiRankinSelberg/PairingWeight.lean`: `charSpace_smul` (`f(γz) = χ(d)(cz + d)^k f(z)`) and
     **`pairing_smul`**: `H = f ḡ y^{k+1}` has `H(γz) = χ(d) ψ̄(d) (cz + d)^{−1} H(z)`.
     Next: 4(b) cosets ↔ primitive pairs, 4(c) primitive decomposition, 4(e) strip integral.
   - **4(b), 4(c), 4(e) and the assembly done 1 Dec 2026 in Lean.**
     - `PsiRankinSelberg/CosetPairs` (e780fef): `cosetN` sends a primitive `(c, d)` with `N ∣ c` to
       `γ_v⁻¹Γ∞ ∈ Γ̄₀(N)/Γ∞`, two-to-one with fibres `±v`; cosets of `Γ∞` in `Γ̄₀(N)` are compared with
       those in `PSL₂(ℤ)` (`mk_eq_iff`), so the level-one `CosetSum` carries over;
       `tsum_coset_eq_half_pairs(_complex)`.
     - `PsiRankinSelberg/PrimitiveSplit` (e780fef): `tsum_eq_mul_tsum_primitive` (sort by gcd, Mathlib's
       `gammaSetDivGcdSigmaEquiv`); `shimuraTerm` `= [M ∣ c] χ(d) P Q^{−s}` is homogeneous with
       factor `χ(n) n^{1−2s}` **when `χ` is taken modulo the level `M`** (a gcd sharing a prime with
       `M` would otherwise break `M ∣ nc ⟺ M ∣ c`); `tsum_shimuraTerm_eq`:
       `Σ_{ℤ²} T = L(2s − 1, χ) Σ_{primitive, M ∣ c} T` for `Re s > 3/2`. For S69 the character is
       `χ₋₄` lifted to modulus 144, whose `L`-function is `L(2s − 1, χ₋₄)(1 + 3^{1−2s})`.
     - `PsiRankinSelberg/StripPair` (e9b825e): `hasSum_mul_conj_horizontal`, Parseval for two `q`-series by
       polarization from Mathlib's `hasSum_norm_sq_qExpansion_coeff_mul_exp`;
       `integral_strip_mul_conj`: `∫_strip f ḡ y^{s+1} dμ = Σ aₙ b̄ₙ (4πn)^{−s} Γ(s)`.
     - `PsiRankinSelberg/ShimuraUnfold`: `pairing_mul_shimuraTerm`, the pointwise identity
       `H(z) y^{−1} T(v) = H(γ_v z) Im(γ_v z)^{s−1}`; and **`integral_shimura_eq`**: for `f` of weight
       `k`, character `χ`, `g` of weight `k + 1`, character `ψ`, `η = χψ̄` modulo `N`, `Re s > 3/2`,
       `∫_{D_N} f ḡ y^{k} E(z, s) dμ = 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+k−1)} Γ(s + k − 1)`,
       with `D_N` TauCeti's tiling of a fundamental domain for `Γ̄₀(N)`. Two hypotheses remain
       named inputs: `∫_strip |f ḡ| y^{Re s + k} dμ < ∞`, and summability of the right side.
     - **Stage 4(f) done (1 Dec 2026).** `PsiRankinSelberg/ShimuraLink`: `tsum_shimuraTerm_eq_twistSeries`,
       `E(z, s) = M^{−s} · twistSeries (Mz) (r ↦ η(r₂)) s`, by `c = Mc'` and `pf_level`, `qf_level`
       (`scalePt M z` is the point `Mz`). `PsiRankinSelberg/ShimuraInputs`: both named inputs for cusp forms of
       width one. The strip input by AM–GM, `|f||g|y^{k+σ} ≤ |f|²y^k y^{σ−1/2} + |g|²y^{k+1}y^{σ−1/2}`
       (`enorm_shimuraG_le`), whose strip integrals are the Rankin–Selberg series of `f` and `g`
       (`lintegral_strip_eq_tsum`), so `hfin` reduces to `Σ|aₙ|²n^{−(σ+k−3/2)}`, `Σ|bₙ|²n^{−(σ+k−1/2)}`
       (`lintegral_shimuraG_ne_top`). Those and `hsum` follow from Hecke's bound `aₙ = O(n^{k/2})`
       (Mathlib's `CuspFormClass.qExpansion_isBigO`) for `Re s > 5/2` (`summable_norm_mul_coeff`,
       `lintegral_shimuraG_ne_top_of_width`, `summable_shimura_coeff`). Not the sharp range; enough
       for stage 5, which continues from there. For `f₁`, `f₂`: `f₂` raised to level 144 by TauCeti's
       `slash_scaleGL_mem_functionCharSpace_of_dvd` with `d = 1` (character `psi144`, `χ₋₃` of
       `u mod 12`); the unfolding character `etaShimura = χ₁₂ χ̄₋₃` on `(ℤ/144)ˣ`, equal to `χ₋₄` on
       `n` prime to 6 (`etaShimura_natCast`, from `chi12_mul_chiM3`) and 0 otherwise
       (`etaShimura_natCast_eq_zero`). **`integral_shimura_f1_f2`**: for `Re s > 5/2`,
       `∫_{D₁₄₄} f₁ f̄₂ y³ · y^{−1}E(z, s) dμ = 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`, and
       **`integral_shimura_f1_f2_twist`** the same with `E = 144^{−s} twistSeries(144z, r ↦ η(r₂), s)`.
       Standard axioms only.
     - **For stage 5:** `L(2s − 1, η) = L(2s − 1, χ₋₄)(1 + 3^{1−2s})` (η is `χ₋₄` with the
       Euler factor at 3 removed); `twistSeries(144z, ·)` continues by stage 3 with `N = 144`
       (`completedTwist_eq`); the integral against an entire, moderately growing kernel continues
       because `f₁` is cuspidal.
5. **Continuation and functional equation of `D`.** Target: `Λ(ψ, 4 − s) = W Λ(ψ, s)`, through the
   completed Rankin–Selberg integral `𝓘(s) = ∫_{D₁₄₄} f₁ f̄₂ y³ · y^{−1} Λ_η(144z, s) dμ`, where
   `Λ_η(Z, s) = completedTwist Z (r ↦ η(r₂)) s = 144^s π^{−s} Γ(s) twistSeries(Z)`. By stage 4,
   `𝓘(s) = 144^{2s} π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)` for `Re s > 5/2`.
   - **5(a) The Eisenstein side. Done 1 Dec 2026** (`PsiRankinSelberg/EisensteinDual`). Let
     `B(Z, s) = Σ_{ℤ²} χ₋₄(d) P_Z Q_Z^{−s}` be stage 3's `chiWeight` series (`N = 4`), with
     `Λ_B = 4^s π^{−s} Γ(s) B`.
     - `η = [3 ∤ d] χ₋₄` on integers (`etaShimura_intCast`). With `χ₋₄(3) = −1` this gives
       `Σ η(d) P_Z Q_Z^{−s} = B(Z) + 3^{1−s} B(Z/3)` (`twistSeries_eta_eq`), via
       `P_Z(c, 3d) = 3P_{Z/3}(c, d)` and `Q_Z(c, 3d) = 3Q_{Z/3}(c, d)`.
     - The swap: `E_φ(−1/Z) = Z̄^{−1} E_{φ∘rot}(Z)`, with `rot(c, d) = (−d, c)`
       (`twistSeries_negInv`, from `P_{−1/Z}(c, d) = P_Z(d, −c)/Z̄` and
       `Q_{−1/Z}(c, d) = Q_Z(d, −c)`).
     - The scale: `Σ_{4∣c} χ₋₄(d) P_W Q_W^{−s} = 4^{−s} B(4W)` (`twistSeries_cusp_eq`).
     - Together with `completedTwist_chi_two_sub`, these give the **`W₄` self-duality**
       `Λ_B(Z, 2 − s) = 2i Z̄ 4^{−s} Λ_B(−4/Z, s)` (`completedTwist_chi_W4`), and
       `Λ_η(Z, s) = 36^s (Λ_B(Z, s) + 3^{1−s} Λ_B(Z/3, s))` (`completedTwist_eta_eq`).
     - Both hold for every `s`: they are proved for `Re s > 3/2`, and the identity theorem extends
       them (`eq_of_eq_on_re_gt`).
     - **`completedTwist_eta_two_sub`**: with `Z = 144z`,
       `Λ_η(Z, 2 − s) = 36^{2−s} · 2i Z̄ 4^{−s} [Λ_B(−1/(36z), s) + 3^{s−2} Λ_B(−1/(12z), s)]`.
       So the dual of `E_η` is the level-4 `χ₋₄` series at the points `−1/(36z) = 4·W₁₄₄z` and
       `−1/(12z) = 4·W₄₈z` (`coe_dualPt`, `coe_dualPt3`).
     - Standard axioms only.
   - **5(b) Continuation. Done 1 Dec 2026** (`PsiRankinSelberg/ShimuraKernel`, `PsiRankinSelberg/ShimuraContinuation`).
     The integral is continued as a whole, through the integrated theta function
     `Θ_I(φ, t) = ∫_{D₁₄₄} H(z) y^{−1} G_φ(144z, t) dμ` (`shimuraTheta`), `H = f₁ f̄₂ y³`.
     - **Cusp decay at every cusp** (`petAt_isBigO`, `isKernel_petAt`): for a cusp form `f` on an
       arithmetic group and `γ ∈ SL(2, ℤ)`, `|f(γw)|² Im(γw)^k = O(Im(w)^t)` at `i∞` for every `t`
       (Mathlib's `CuspForm.translate`, `petersson_exp_decay_left`,
       `exists_bound_fundamental_domain_of_isBigO`), so it is a Rankin–Selberg kernel in the sense
       of `RankinSelberg/Kernel`.
     - **The theta bound** (`norm_thetaFE_smul_le`): for `Z = Nγw`,
       `|G_φ(Z, t)| ≤ (Σ|φ|) √(Im Z) (πt/N)^{−1/2} (Θ_w(t/(2N²)) − 1)`. Here
       `Q_Z(c, d) = Q_w((Nc, d)γ)/N` (`qf_scalePt_smul`), the lattice map is injective
       (`injective_vecMul_scale`), and `√q e^{−aq} ≤ a^{−1/2} e^{−aq/2}` (`sqrt_mul_exp_le`).
     - **Domination** (`lintegral_thetaIntegrand_le`): `D₁₄₄` is the union of the `γ_q𝒟ᵒ` over the
       cosets of `Γ̄₀(144)` (finite index, `cosetLift`). With `2ab ≤ a² + b²` for `a = |f₁|y`,
       `b = |f₂|y^{3/2}`, `∫_{D₁₄₄} |H y^{−1} G_φ(144z, t)| ≤ (Σ|φ|) 144 (πt)^{−1/2} Φ_K(t/(2·144²))`,
       where `Φ_K` is the theta function of the level-one kernel
       `K(w) = Σ_q (|f₁|²y² + |f₂|²y³)(γ_q w)` (`shimuraKernel`).
     - Hence `Θ_I` decays faster than every power, is locally integrable, and satisfies
       `Θ_I(φ, 1/x) = 144^{−1} x² Θ_I(φ', x)`. It is a strong FE pair (`shimuraFEPair`), so
       **`Λ_I(φ, s)` is entire** (`differentiable_shimuraΛ`) with
       **`Λ_I(φ, 2 − s) = 144^{−1} Λ_I(φ', s)`** (`shimuraΛ_two_sub`).
     - **Fubini** (`shimuraΛ_eq_integral`, `Re s > 3/2`):
       `Λ_I(φ, s) = ∫_{D₁₄₄} H y^{−1} Λ_φ(144z, s) dμ`.
     - **The Dirichlet side** (`shimuraΛ_eta_eq`, `Re s > 5/2`), with `φ_η(c, d) = η(d)`:
       `Λ_I(φ_η, s) = 144^{2s} π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙb̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`.
       So `L(2s − 1, η) Σ aₙb̄ₙ n^{−s−1}`, completed, continues to an entire function.
     - Standard axioms only. No named inputs.
     - What remains for the FE is the dual side `Λ_I(φ_η', s)`, with `φ_η'` the symplectic Fourier
       transform of `φ_η`: that is 5(c).
   - **5(c) The dual integrals. Started 1 Dec 2026**: design verified numerically, first two Lean
     pieces done (`PsiRankinSelberg/DualWeight`, `PsiRankinSelberg/EtaFricke`, standard axioms only).
     - **The dual weight** (`symplFT_etaWeight`, `gaussEta_intCast`, `gaussEta_twelve_mul`):
       `φ_η'(c, d) = 144 [144 ∣ d] G(c)` with `G(c) = Σ_r η(r) e(rc/144)`; `G(c) = 0` unless `12 ∣ c`
       (η has period 12), and `G(12K) = 24i χ₋₄(K)(1 − 3[3 ∣ K])`. So
       `Λ_I(φ_η', s) = 144² π^{−s} Γ(s) J(s)`, `J(s) = ∫_{D₁₄₄} f₁ f̄₂ y² S dμ`,
       `S(z) = Σ G(c) conj(cz + d) y^s |cz + d|^{−2s}`.
     - **The cusp-by-cusp unfolding** (numerics: `scripts/numerics/s69_dual_cusps.py`). Write
       `(c, d) = m(c₀, d₀)` with `(c₀, d₀)` the bottom row of `τ ∈ SL(2, ℤ)` and group by the cusp
       `κ = τ^{−1}∞`. With `h_κ` the width and `f|τ^{−1} = Σ α_λ e(λz)`, `f₂|τ^{−1} = Σ β_λ e(λz)`:
       `J = 2Γ(s+1)(4π)^{−s−1} Σ_κ A_κ(s) h_κ Σ_λ α_λ β̄_λ λ^{−s−1}`, `A_κ(s) = Σ_m m^{1−2s} G(−m c_κ)`.
       The FE with `W = −1` is equivalent to: for every `N`,
       `Σ_{κ, m, λ : m²λ = N} G(−m c_κ) m³ h_κ α_λ β̄_λ = −144 ψ_N`.
       The cusp expansions were computed exactly in form (`δγ = γ'U`, `η(γ'w) = ε(γ')√(c'w + d') η(w)`
       with Dedekind sums, PARI series at 80 digits); the identity holds for every `N ≤ 300` to 10^{−67}.
       This replaces the unreliable naive try noted earlier the same day.
     - **Only six cusps contribute**: `1/12, 5/12, 7/12, 11/12, 1/36, 7/36`, all of width 1, all
       above the cusp `∞` of `Γ₀(12)`. At the ten other cusps where some `G(−mc) ≠ 0`, the exponents
       of `f₁|τ^{−1}` and `f₂|τ^{−1}` lie in different classes mod 1, so the strip integrals vanish
       (e.g. at `1/6`: `f₁` on `1/4 + ℤ`, `f₂` on `ℤ`).
     - **At the six**: `f₂|γ = χ₋₃(d) f₂` (level 12), and `f₁|γ = u g₁ + v g₅`, where `g₁`, `g₅` are
       the parts of `f₁` on `n ≡ 1, 5 (12)`. Since `f₂` lives on `n ≡ 1, 3, 7, 9 (12)`, only `u` pairs.
       `Σ χ₋₃(d) u = −2i` over the four cusps of denominator 12 (`u = −1/(2√3) + i(√(2/3) ∓ 1/2)`),
       and `−2i` over the two of denominator 36 (`u = −i`). With
       `A₁₂ = −24i L(2s−1, χ₋₄)(1 + 3^{2−2s})` and `A₃₆ = −48i L(2s−1, χ₋₄)`:
       `−48(1 + 9·9^{−s}) − 96 = −144(1 + 3·9^{−s})`, which is `−144 L(2s−1, η)/L(2s−1, χ₋₄)`.
       So the dual side is `−144 L(2s−1, η) Σ aₙbₙ n^{−s−1} = −144 L(ψ, s+1)`: `W = −1`.
     - **The symmetries of `f₁`** that reach these cusps. `Γ₀(144)`, the translation `T^{1/12}` and
       the Fricke involution `W₁₄₄` generate `M^{−1} SL(2, ℤ) M` with `M = diag(12, 1)`
       (`M T^{1/12} M^{−1} = T`, `M W M^{−1} = S`, `⟨Γ₀(12), S⟩ = SL(2, ℤ)`), which contains `Γ₀(12)`.
       On `f₁` they act on the two-dimensional space spanned by `f₁` and `f̄₁` (conjugate
       coefficients):
       - `Γ₀(144)`: `χ₁₂(d)` (have);
       - `T^{1/4}`: `f₁(z + 1/4) = i f₁` (`aₙ` lives on `n ≡ 1 (4)`); `T^{1/3}`:
         `f₁(z + 1/3) = −f₁/2 + (i√3/2) f̄₁` (`aₙ` lives on `n ≡ 1, 5 (12)`, real on 1, imaginary on 5:
         `f̄₁ = f₁ ⊗ χ₋₃`, an inner twist). **Done in Lean** (`PsiRankinSelberg/F1Shifts`, standard axioms only):
         `g = F₁ + 2F₂` lives on `n ≡ 1 (12)` and `h = F₃ − F₁ + 2F₄ − 2F₂` on `n ≡ 5 (12)`
         (`coeff_cSer_zero_eq_zero`, `coeff_cSer_one_eq_zero`: a primary `a + bi` has
         `a² + b² ≡ 1 (4)`, and `a, b mod 3` fix the `ζ₈`-coordinate it feeds; `decide` over 144
         residue pairs), so `g(z + k/12) = ζ^k g`, `h(z + k/12) = ζ^{5k} h` (`f1G_vadd`, `f1H_vadd`),
         and `f1Form_add_quarter`, `f1Form_add_third`, `f1Conj_add_quarter`, `f1Conj_add_third`.
       - **`W₁₄₄` (done, `EtaFricke`)**: `etaQuotient_fricke` for every eta quotient
         (`∏ η(δ(−1/(Nτ)))^{r_δ} = C(−iτ)^k ∏ η(δτ)^{r_{N/δ}}`, `C² = ∏ (N/δ)^{r_δ}`); `W` swaps
         `F₁ ↔ F₄`, `F₂ ↔ F₃` with constants `96√3, 72√3, 24√3, 288√3`;
         **`f₁(−1/(144z)) = −48√3(1 + i√2) z² f̄₁(z)`** (`f1Form_fricke`), i.e.
         `f₁ | W₁₄₄ = −((1 + i√2)/√3) f̄₁` (absolute value 1, checked numerically to `n ≤ 60`), with
         `coeff_f1Conj`; and `f₂(−1/(144z)) = 24√3 · 1728 i z³ f₂(12z)` (`eta26Form_fricke`).
     - **`f₂` on the same group**: `f₂` lives on `n ≢ 2 (3)` and `b_{3n} = b₃bₙ`, so
       `f₂(z + 1/3) = ω f₂(z) + (1 − ω) b₃ f₂(3z)`; and `η(τ + 1/2) = e^{πi/24} η(2τ)³/(η(τ)η(4τ))` makes
       `f₂(z + 1/4)` an eta quotient of level 24. So the orbit of `f₂` stays in a finite span of eta
       quotients of level dividing 144, closed under `W₁₄₄` by `etaQuotient_fricke`. Only the six
       cusps above are needed for the value; the vanishing at the other ten needs the exponent classes.
     - **The Lean route** (designed 1 Dec 2026; numerics: sections 8–13 of
       `scripts/numerics/s69_dual_cusps.py`). It replaces the Γ₀(12)-trace proposal and uses
       `integral_shimura_eq` at level 144 as it stands.
       1. *`Γ₀(144)` is normal in `N = M⁻¹ SL(2, ℤ) M`.* Under `w = 12z`, `Γ₀(144)` becomes
          `Γ₀(12) ∩ Γ⁰(12)`, the preimage of the scalars `{±1, ±5}` of `SL(2, ℤ/12)`. These are
          central, since `(ℤ/12)ˣ` has exponent 2, so the preimage is normal. So `T^{1/12}`,
          `W₁₄₄` and all of `Γ₀(12)` normalise `Γ₀(144)`, and `z ↦ αz` for `α ∈ N` carries a
          fundamental domain of `Γ₀(144)` to another. Mathlib's measure on `ℍ` is
          `GL(2, ℝ)`-invariant (`SMulInvariantMeasure`).
       2. *`h` drops out.* `S(z + 1/12) = S(z)`, since `G` lives on `12 ∣ c`. We have
          `f₁(z + k/12) = ζ^k g + ζ^{5k}(√−2/2) h`, and `f₂` has no coefficient on `n ≡ 5 (12)`.
          Substituting `z ↦ z + k/12` and averaging over `k` gives **`J = ∫ g f̄₂ y² S`**. Numerics:
          the cusp sum with `g` in place of `f₁` still gives `−144ψ_N`.
       3. *Two orbits of cusps.* Write `S = Σ_{c₁ odd, d} g(c₁) T(z; 12c₁, d)`.
          - The pairs with `v₃(c₁) ≤ v₃(d)` form the `T^{1/12}`-orbit of the cusp `0`: twelve
            translates of `S₀`, the sum over the pairs `(12c₁, 12d₁)` with `v₃(c₁) ≤ v₃(d₁)`.
          - The other pairs form the orbit of the cusp `1/36`. Its stabiliser is `T^{1/3}`, so
            there are four translates, taken at `k = 0, 3, 6, 9`.

          Both are reindexings `d ↦ d − kc₁`, and both are unique: the residue of `k` mod 4 is
          forced, and mod 3 it is fixed by `v₃`.
       4. *The orbit of `0`.* `J₀ = Σ_k ζ^k ∫ g conj(f₂(· + k/12)) y² S₀ = 12 ∫ g conj(f₂⁽¹⁾) y² S₀`,
          with **`f₂⁽¹⁾ = (f₂ + Q)/2 − (b₃/2)(f₂(3z) − Q(3z))`**, `b₃ = −3`, and
          **`Q = η(4z)⁹η(12z)⁹/(η(2z)η(8z)η(6z)η(24z))³ = f₂ ⊗ χ₋₄ = −i f₂(z + 1/4)`** (checked
          exactly to `n ≤ 120`). Substitute `z = W₁₄₄ u`:
          - `S₀(Wu)` is `144^s conj(144u)^{−1}` times `L(2s − 1, χ₋₄)(1 + 3^{2−2s})` times the
            primitive level-144 series with `etaShimura` on `d`;
          - `g(Wu) = −48√3 u² (g + h)(u)` (from `formF1_fricke`, `formF2_fricke`), and
            `(g + h)(Wu) = −144√3 u² g(u)`;
          - `f₂⁽¹⁾(Wu)` has the Fricke duals `f₂(12u)`, `f₂(4u)`, `Q̃(u)`, `Q(u)`
            (`etaQuotient_fricke`).

          Only `Q`, with coefficients `χ₋₄(n) bₙ`, meets the support of `g + h`, so the result is
          `Σ aₙ b̄ₙ`.
       5. *The orbit of `1/36`.* `f₂(z + 1/2) = −f₂(z)` and `f₂(z ± 1/4) = ±i Q`, so
          **`J₁ = 2 ∫ g conj(f₂ + Q) y² S_{1/36}`**. Substitute `z = σu`, `σ = (1, 0; 36, 1) ∈ Γ₀(12)`:
          - `g(σu) = −i (36u + 1)² g(u)`;
          - `f₂(σu) = (36u + 1)³ f₂(u)`;
          - **`Q(σu) = 8i (36u + 1)³ f₂(4u)`**: TauCeti's `eta_natCast_mul_smul` for `δ ∣ 36`, and for
            `δ = 8, 24` a factorisation through `η(τ + 1/2)`;
          - `S_{1/36}(σu)` is `−48i L(2s − 1, χ₋₄)` times the same primitive series.

          Only `f₂` meets the support of `g`.
       6. *Unfolding.* Both pieces are Shimura's unfolding at `∞` of `Γ₀(144)` with `η = etaShimura`
          (`integral_shimura_eq`, in a primitive form), followed by Parseval. The supports
          finish it. The cusp `1/9` of the earlier table contributes 0 here through `f₂(4u)`.

       Lean pieces, in order:
       - (a) substitution by a normalising `α`. **Done 1 Dec 2026** (`PsiRankinSelberg/NormalizerSubst`,
         f3044a2, 5ace5ee): for `α ∈ GL(2, ℝ)` with `α⁻¹Γ₀(N)α = Γ₀(N)` and `F` invariant under
         `Γ₀(N)`, `∫_{D_N} F(αz) = ∫_{D_N} F(z)` and integrability moves with it
         (`setIntegral_domainN_comp_smul`, `integrableOn_domainN_comp_smul`); instances for
         `W_N` (`conjAct_frickeGL_Gamma0`), `T^{k/12}` (`setIntegral_domainN_comp_vadd`) and
         `Γ₀(12)` (`setIntegral_domainN_comp_Gamma0_12`), and `W₁₄₄` in the coordinates of
         `EtaFricke` (`setIntegral_domainN_comp_frickePt`).
       - (b) `h` drops out. **Done 1 Dec 2026** (`PsiRankinSelberg/DualSeries` 0829302, `PsiRankinSelberg/DualDropH`
         5ace5ee). `DualSeries` sets up the dual integrand `F Ḡ y² E_Φ(144z, s)` for any bounded
         weight `Φ` on `ℤ²`: it is integrable on `D₁₄₄` for `Re s > 3/2`
         (`integrableOn_dualIntegrand`; on `z = γw` the series is at most
         `B√(144y)·144^{σ'}E(w, σ')`, `σ' = Re s − 1/2`, and `2ab ≤ a² + b²` puts it under the
         level-one kernel of 5(b)), it transforms under `SL(2, ℤ)` and translations by
         reindexing (`wSeries_smul`, `wSeries_vadd`), `144(γz) = γ'(144z)` with
         `γ' = (a, 144b; c/144, d)` (`scalePt_smul_Gamma0`), and it is `Γ₀(144)`-invariant when
         `χ(γ)ψ̄(γ)Φ(uγ'⁻¹) = Φ(u)` (`dualIntegrand_smul`). `DualDropH`: the dual weight is such
         an eigen-weight (`dualPhi_eigen`, from `G(xv)η(v) = G(x)`), unchanged by the shear
         `d ↦ d − 12kc` (`dualPhi_shear`); `f₂` has no coefficient on `n ≡ 5 (12)`
         (`coeff_eta26Series_five`: `a² + 3b² ≢ 2 (3)`), so
         `Σ_k e(5k/12) conj f₂(z + k/12) = 0` (`sum_conj_eta26_shift`), and averaging the
         `h`-integrand over the twelve translates gives `12∫P = 0`
         (`integral_dualIntegrand_f1H`), hence **`∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s) =
         ∫_{D₁₄₄} g f̄₂ y² E'(144z, s)`** for `Re s > 3/2` (`integral_dual_f1_eq_g`).
         Axioms: `propext`, `Classical.choice`, `Quot.sound`.
       - (c) the reindexing of pairs. **Done 2 Dec 2026** (`PsiRankinSelberg/DualOrbits`, c4c18f2). In the
         coordinates of `z` the pairs of `φ_η'` are `(12c₁, D)` with `c₁` odd
         (`dualPhi_support`). Base sets: `Z0`: `4 ∣ D` and `D/(3c₁) ∈ ℤ₍₃₎` (i.e.
         `12·3^{v₃(c₁)} ∣ D`); `Z1`: `4 ∣ c₁ + 3D` and `D/c₁ ∉ ℤ₍₃₎`. Every pair lies in exactly
         one of the twelve translates `D − kc₁ ∈ Z0` or the four `D − 3jc₁ ∈ Z1`
         (`card_Z0_add_card_Z1`, residues mod 4 and 3 by `decide`), so
         `φ_η' = Σ_k φ₀(shear k) + Σ_j φ₁(shear 3j)` (`dualPhi_eq_orbits`). Both bases are
         `Γ₀(144)`-stable: `x/y ∈ ℤ₍₃₎` is carried by any integral matrix with `3 ∣ r`, `3 ∤ t`
         (`inZ3_map`), and the action on `(D − kc₁, 3c₁)` is such a matrix of determinant 1
         (`Z0_iff`, `Z1_iff`); so every translate is an eigen-weight (`phi0_shear_eigen`,
         `phi1_shear_eigen`). Moving each translate back and using `g(z − k/12) = e(−k/12)g(z)`:
         **`∫ f₁ f̄₂ y² E' = ∫ g conj(A₀f₂) y² E_{φ₀} + ∫ g conj(A₁f₂) y² E_{φ₁}`** for
         `Re s > 3/2` (`integral_dual_f1_orbits`), with `A₀f₂ = Σ_{k<12} e(k/12) f₂(z − k/12)`
         (12 × the part of `f₂` on `n ≡ 1 (12)`) and `A₁f₂ = Σ_{j<4} e(j/4) f₂(z − j/4)`
         (4 × the part on `n ≡ 1 (4)`, i.e. `2(f₂ + Q)`) (`shiftAvg`).
       - (d) the eta-quotient identities. **Done 2 Dec 2026** (`PsiRankinSelberg/DualEtaIds`, 89882cf,
         d207727; standard axioms only).
         - `η(τ + 1/2) η(τ) η(4τ) = e^{πi/24} η(2τ)³` (`eta_add_half`), from TauCeti's
           `eta_two_mul` and `eta_add_one_div_two` and Euler's split
           `∏(1 + qⁿ) = ∏(1 + q^{2n+1}) ∏(1 + q^{2n})` (`tprod_one_add_split`). Hence
           `f₂(z + 1/2) = −f₂` and **`f₂(z + 1/4) = i Q(z)`** with `Q` the eta quotient of level 24
           (`qEta`, `f2C_add_quarter`), and **`A₁f₂ = 2(f₂ + Q)`** (`shiftAvg_three_four`).
         - The coefficients: `bₙ = 0` for even `n` and for `n ≡ 2 (3)`, and **`b_{3m} = −3bₘ`**
           (`coeff_eta26Series_three_mul`: `(a, b) ↦ (3b, a)` is multiplication by `√−3` on the
           lattice of `2bₙ = Σ_{a² + 3b² = n}(a² − 3b²)`). With the `q`-expansions of `f₂(dz + x)`
           (`hasSum_f2C`, reindexed by `Function.Injective.hasSum_iff`):
           **`A₀f₂ = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))`** (`shiftAvg_one_twelve`), i.e.
           `f₂⁽¹⁾ = (f₂ + Q)/2 − (b₃/2)(f₂(3z) − Q(3z))`, coefficient by coefficient.
         - Fricke duals: `f₂(−1/(12τ)) = 24√3(−iτ)³f₂(τ)`, `Q(−1/(24τ)) = 24√3(−iτ)³Q(τ/2)`
           (`f2C_fricke`, `qEta_fricke`), so
           **`A₀f₂(Wu) = 24√3 i u³ (10368 f₂(12u) + 1296 Q(3u) + 1152 f₂(4u) − 144 Q(u))`**
           (`shiftAvg_one_twelve_frickePt`); `g(Wu) = −48√3u²(g + h)(u)` and
           `(g + h)(Wu) = −144√3u² g(u)` (`f1G_frickePt`, `f1G_add_f1H_frickePt`).
         - `σ`-transforms, by `σ = W₁₄₄ T^{−1/4} W₁₄₄` (no Dedekind sums or `η(τ + 1/2)` at
           `δ = 8, 24` needed): **`f₂(σu) = (36u + 1)³f₂(u)`**, **`Q(σu) = 8i(36u + 1)³f₂(4u)`**
           (`f2C_sigma`, `qEta_sigma`), so `A₁f₂(σu) = 2(36u + 1)³(f₂(u) + 8i f₂(4u))`
           (`shiftAvg_three_four_sigma`), and **`g(σu) = −i(36u + 1)²g(u)`** (`f1G_sigma`, from
           `(g + h)(z + 1/4) = i(g + h)(z)`). The Atkin–Lehner signs were not needed.
       - (e) **done 2 Dec 2026** (`PsiRankinSelberg/DualUnfold`, e88999d … 923f6fa): the primitive unfolding with
         the supports, for both orbits, by a 3-adic recursion instead of the gcd decomposition (no
         division by `L`-values). Write `x = 3^{1−2s}` and `T_p = P(p)Q(p)^{−s}`.
         - Orbit of `0`: `z = W₁₄₄u` turns `E_{φ₀}(144z)` into `\bar u^{−1}E_{ψ₀}(u)` with
           `ψ₀(c, d) = φ₀(−d, c)` (closed form `psi0'_eq`); the weight obeys
           `ψ(3c, 3d) = −ψ(c, d) + κ[3 ∤ d]ψ(c, d)` (`tsum_recursion_three`), so
           `(1 + x)E_{ψ₀} = 12^{1−2s}(1 + 3x)(−3456i)` times the level-144 Shimura series with
           `η = χ₋₄[3 ∤ d]` (`wSeries_psi0_eq`). Supports by phases: `f₂(12u)`, `f₂(4u)`,
           `f₂(3u + 1/4)` give zero under `u ↦ u + k/12` (`integral_f2s_eq_zero`, with `V_d` from
           TauCeti's `CuspForm.levelRaise` for integrability), and `Q(u) = −if₂(u + 1/4)` moves
           back with `(g + h)(u + 1/4) = i(g + h)(u)` (`rShift_integral`). Result
           (`integral_orbit0`): `(1 + x)J₀ = −82944·12^{1−2s}(1 + 3x)·2L(2s − 1, η)Σ cₙ(g + h)b̄ₙ(4πn)^{−s−1}Γ(s + 1)`.
         - Orbit of `1/36`: `z = σu` turns `E_{φ₁}(144z)` into `\overline{(36u + 1)}^{−1}144^s`
           times a series with weight `Ψ₁ = ψ₁(144·)`, `ψ₁(c, d) = φ₁(c − 36d, 144d)`
           (`wSeries_phi1_sigma`, `psi1_eq`); the same recursion with `κ = 0` (`tsum_Psi1_eq`);
           the powers of `36u + 1` cancel (`dualIntegrand_orbit1_sigma`); `8if₂(4u)` drops by the
           phase `i` under `u ↦ u + 1/4`. Result (`integral_orbit1`):
           `(1 + x)J₁ = −13824·144^s·144^{1−2s}·2L(2s − 1, η)Σ aₙ(g)b̄ₙ(4πn)^{−s−1}Γ(s + 1)`.
         - Together (`integral_dual_unfolded`, `Re s > 5/2`, axioms `propext`, `Classical.choice`,
           `Quot.sound`): `(1 + x)∫_{D₁₄₄} f₁f̄₂y²E'(144z, s)` is the sum of the two.
       - (f) **done 2 Dec 2026** (`PsiRankinSelberg/DualSign`, 41e2b1b): the constants, giving `W = −1`.
         `cₙ(h)b̄ₙ = 0` for every `n` (`h` on `n ≡ 5 (12)`, `coeff_eta26Series_five`), so both orbit
         sums are `Σ aₙb̄ₙ(…)`; with `12^{1−2s} = 12·144^{−s}`, `144^s·144^{1−2s} = 144·144^{−s}` and
         `82944·12(1 + 3x) + 13824·144 = 144³(1 + x)`, and `1 + x ≠ 0` for `Re s > 1/2`:
         **`∫ f₁f̄₂y²E'(144z, s) = −144^{3−s}·2L(2s − 1, η)Σ aₙb̄ₙ(4πn)^{−s−1}Γ(s + 1)`**
         (`integral_dual_closed`). Hence `Λ_I(φ_η', s) = −144³·144^{−2s}Λ_I(φ_η, s)` for every `s`
         (`shimuraΛ_symplFT_eta`, identity theorem), and the completed Rankin–Selberg function
         `Λ_RS(s) = 144^{−s}Λ_I(φ_η, s) = 144^sπ^{−s}Γ(s)·2L(2s − 1, η)Σ aₙb̄ₙ(4πn)^{−(s+1)}Γ(s + 1)`
         (`rsΛ_eq`, `Re s > 5/2`) is entire with **`Λ_RS(2 − s) = −Λ_RS(s)`** (`rsΛ_two_sub`).
         Standard axioms only, no named inputs. This is the `W = −1` of the cusp-by-cusp check.
   - **5(d) Assembly. Done 2 Dec 2026 in three layers** (standard axioms only, no named inputs).
     - Layer 1 (`PsiRankinSelberg/RankinL`, 11dc27c): with `t = s + 1`, `L(2s − 1, η)Σ aₙb̄ₙ n^{−t}` is the one
       Dirichlet series `L_RS(t) = Σ rsCoeff(N) N^{−t}`, `rsCoeff = sqEta ⍟ (aₙb̄ₙ)`,
       `sqEta(m²) = η(m)m³` (`LSeries_rsCoeff`, Mathlib's `LSeries_convolution'`), absolutely
       convergent for `Re t > 7/2`. `Λ_ψ(t) = Λ_RS(t − 1)` is entire with
       **`Λ_ψ(4 − t) = −Λ_ψ(t)`** (`completedRS_four_sub`) and
       `Λ_ψ(t) = 2·144^{t−1}π^{1−t}(4π)^{−t}Γ(t − 1)Γ(t)L_RS(t)` (`completedRS_eq`), which is
       `144^tΓ_ℂ(t)Γ_ℂ(t − 1)L_RS(t)/576`: the stage-0 shape with `20736 = 144²`.
     - Layer 2 (`PsiRankinSelberg/RankinEuler`, 3c1483c): `aₙb̄ₙ = aₙbₙ` with the Hecke theta coefficients for
       every `n`, multiplicative, zero at `2^e`, `3^e` (`abCoeff_eq`, `abCoeff_mul`); the formal
       identity `rankin_local_P` evaluated at `T = p^{−t}` (`satakeP_mul_tsum`); with Mathlib's Euler
       products, **`L_RS(t) = ∏_{p ≥ 5} S_p(p^{−t})^{−1}`** for `Re t > 7/2` (`hasProd_rsLocal`), the
       factors at 2 and 3 being 1. The factor `(1 + 27·9^{−s})` of stage 0 is the 3-factor of
       `L(2s − 3, χ₋₄)` that `η = χ₋₄[3 ∤ ·]` leaves out.
     - Layer 3 (`PsiRankinSelberg/RankinHecke`, 86e9620): `S_p` factored by `p mod 12` with the Hecke weights
       `g₁ = Φ₁`, `g₂ = Φ₂`: `p ≡ 1`: `∏(1 − g₁(α′)g₂(β′)T)` over `α′ ∈ {α, ᾱ}`, `β′ ∈ {β, β̄}`;
       `p ≡ 5`: `∏(1 − g₁(α′)²g₂(−p)T²)`; `p ≡ 7`: `∏(1 − g₁(−p)g₂(β′)²T²)`; `p ≡ 11`:
       `(1 − g₁(−p)g₂(−p)T²)²` (`satakeP_one_mod_twelve` … `satakeP_eleven_mod_twelve`). Each is
       `∏_{𝔓 ∣ p}(1 − Φ₁(N₁𝔓)Φ₂(N₂𝔓)T^{f_𝔓})`, and `Φ₁(N₁π)Φ₂(N₂π) = ψ(π)` (`psi_split`).
     - Layer 4, **`L(ψ, s)` over the ideals of `ℤ[ζ₁₂]`. Done 2 Dec 2026** (`PsiRankinSelberg/CycloTwelve`,
       `PsiRankinSelberg/PsiIdeal`, 5c8ffca; `PsiRankinSelberg/PsiPrimes`, `PsiRankinSelberg/PsiLSeries`, e3f20c3; standard axioms only).
       `𝓞(ℚ(ζ₁₂))` is a PID and `ψ` is a multiplicative function on its ideals (`psiHom`,
       `psiArith`), defined on a generator by `Φ₁(N₁π)Φ₂(N₂π)` and independent of the choice. For
       `p ≥ 5` the primes above `p` are the spans of the Galois conjugates of one coordinate, with
       norm `p^f`, `f = ord(p mod 12)`, unramified (`conj_cover`, `absNorm_eq_of_mem`,
       `emultiplicity_span`); Frobenius acts on `ζ` as `ζ^p` (`frob_eq`). The local identity
       **`∏_{𝔓 ∣ p}(1 − ψ(𝔓)T^{f}) = S_p(T)`** holds in all four classes `p mod 12`
       (`localIdentity`). Summing over norms, **`normCoeff ψ = rsCoeff`** exactly
       (`normCoeff_psi_apply`): the coefficients at 2 and 3 agree with no correction factor, and
       `ψ̄` gives the same coefficients (`LSeries_psi_star_eq`). With `|ψ(𝔞)| ≤ N𝔞^{3/2}`
       (`norm_psiHom_le`), **`L_RS(t) = Σ_𝔞 ψ(𝔞) N𝔞^{−t}`** over the nonzero ideals for
       `Re t > 5/2` (`LSeries_rsCoeff_eq_tsum_ideals`), the completion of the ideal sum is `Λ_RS`
       (`completedRS_eq_psi`), and stage 6 becomes **`Λ(ψ, 4 − t) = tateW·Λ(ψ̄, t)` for the ideal
       sum itself** (`functional_equation_psi`). Mathlib's `HeckeCharacter.LFunction` (idelic) is
       not used; `ψ` stays a function on ideals, through TauCeti's `normCoeff`.
6. **The sign. Done 2 Dec 2026** (`PsiRankinSelberg/RankinTate`, c899409; standard axioms only, no named inputs).
   Hecke's functional equation reads `Λ(ψ, 4 − t) = W·Λ(ψ̄, t)`, so two things are needed.
   - **`ψ̄` gives the same function.** The coefficients of `L_RS` are real: `aₙb̄ₙ = cₙ(g)bₙ ∈ ℤ`
     (`h` lives on `n ≡ 5 (12)`, where `b` vanishes; `abCoeff_conj`), `η(m)m³ ∈ ℤ` (`sqEta_conj`),
     hence `rsCoeff` is real (`rsCoeff_conj`). With `Λ_ψ̄(t) := \overline{Λ_ψ(t̄)}`
     (`completedRSbar`, entire by `differentiableAt_conj_conj_iff`), the real Gamma factors and the
     Dirichlet series give `Λ_ψ̄ = Λ_ψ` on `Re t > 7/2` (`completedRSbar_eq_of_re`), and everywhere by
     the identity theorem (`completedRSbar_eq`).
   - **The sign is Tate's.** **`Λ(ψ, 4 − t) = tateW(i, τ(χ_f))·Λ(ψ̄, t)`** for every `t`
     (`completedRS_four_sub_tateW`), where `tateW = W_∞·χ_u(12)·τ(χ_f)/√144` is Tate's global root
     number from the Gauss sum of the finite part of `ψ` (S68, `Zeta12/TateGlobal.tateW_eq`); the same
     in the other three conventions, `s = −i` and `χ̄_f` (`completedRS_four_sub_tateW_all`).
   So the `−1` found analytically, by unfolding the dual integral at the two cusp orbits of `Γ₀(144)`
   (5(c)), and the `−1` given by Tate's local constants (S68) are the same number, now as one Lean
   statement. Layer 4 of 5(d) carries it to `L(ψ, s)` itself, as a sum over the ideals of `ℤ[ζ₁₂]`,
   with nothing left over at 2 and 3 (`functional_equation_psi`, e3f20c3).

## Hecke over `K`: the parallel route

TauCeti's `main` branch, newer than our pin, has the functional equation of the partial zeta
function of every ideal class of every number field. That machinery handles the infinite unit
group, which has rank 1 for `K`; `ζ − 1` is a unit of infinite order. To use it we would add the
harmonic weight `σ₁(α)²σ₁₁(α)σ₇(α)³` (equivalently `\overline{N₁α}·(N₂α)²`) and the finite
character `χ_f`. This needs a TauCeti pin bump, which is the author's decision. Keep it in reserve,
or run it as a parallel session.

## References

Added 2 Dec 2026 (review F9). Each entry gives the work this batch follows or re-derives in Lean.

- E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  I, Math. Z. 1 (1918), 357–376; II, Math. Z. 6 (1920), 11–51. Grössencharacters and the functional
  equation of their L-functions; `functional_equation_psi` is this functional equation for `ψ`.
- R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions*, I and II, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372.
- A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50.
- G. Shimura, *The special values of the zeta functions associated with cusp forms*, Comm. Pure
  Appl. Math. 29 (1976), 783–804. The Rankin–Selberg integral for two forms of different weights
  against an Eisenstein series of the difference weight with character, as used at `Γ₀(144)` in
  stages 4–5.
- J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis, Princeton, 1950;
  printed in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Academic Press,
  1967, 305–347. The root number as a product of local constants (`Zeta12/TateGlobal.tateW`).
- A. Weil, *Jacobi sums as "Grössencharaktere"*, Trans. Amer. Math. Soc. 73 (1952), 487–495. That
  the Jacobi sums of `y¹² = x(1 − x)²` are the values of `ψ`, hence `L(P, s) = L(ψ, s)`; not in
  Lean (checked at the twelve split primes below 300 in `Zeta12/JacobiHecke`).
- M. Newman, *Construction and application of a class of modular functions*, Proc. London Math.
  Soc. (3) 7 (1957), 334–350; II, ibid. 9 (1959), 373–387. With G. Ligozat, *Courbes modulaires de
  genre 1*, Bull. Soc. Math. France, Mém. 43 (1975), 5–80: the criteria for an eta quotient to be a
  modular form on `Γ₀(N)` (in TauCeti, used for `f₂ = η(2z)³η(6z)³` in `PsiRankinSelberg/Eta26Form`).
- C. G. J. Jacobi, *Fundamenta nova theoriae functionum ellipticarum*, Königsberg, 1829: the triple
  product identity, behind the lattice expressions of `f₁` and `f₂` (S54, S56).
