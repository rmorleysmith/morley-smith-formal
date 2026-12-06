# The Cauchy and Dirichlet algebras as linear algebra: convolutions, Rankin–Cohen brackets, Brandt matrices

**Date:** 28 November 2026
**Names.** "Cauchy algebra" is `R⟦q⟧` and "Dirichlet algebra" is `ArithmeticFunction R`; earlier drafts called them Ring A and Ring B. Their structure, with the Bell map, is in `docs/DIRICHLET-ALGEBRA-STRUCTURE.md`.
**Scope.** The original corpus treated arithmetic convolutions on lattices as linear algebra. This note records that formulation, the three Lean files added to `tau-track/TauTrack/CauchyDirichlet/`, and what came out of the accompanying script for CM and non-CM levels. Each statement carries an evidence tag: `[Lean]`, `[script]`, `[source]`, `[hand]` or `[open]`.

The Lean files and the script were drafted with Gemini on 28 November 2026 and reviewed the same day. The review checked the build, the axioms and the script run, and corrected the claims recorded in §5.

---

## 1. Where it comes from `[source]`

The sources are the May–October 2026 files (`Fugue/.work/run/dna_algebra.py`, `Python/hsln/hecke.py`, `Python/hsln/algebra.py`) and `TauTrack/CauchyDirichlet/{Basic,CuspModule,CuspModuleFree,Hecke,Noetherian,SigmaSeven}.lean`. The programme in them rests on one structural fact about coefficient sequences `(a_n)`:

* **The Cauchy algebra** is the ring of `q`-series under the Cauchy product. It encodes direct sums of lattices, since `Θ_{L ⊕ M} = Θ_L · Θ_M`.
* **The Dirichlet algebra** is the ring of arithmetic functions under Dirichlet convolution. It encodes Euler products and the divisor-sum lattice counts: `r_2 = 4(1 ∗ χ₋₄)`, `r_hex = 6(1 ∗ χ₋₃)` and `r_{E₈} = 240·σ₃`.
* **The two algebras are different.** The Cauchy algebra over a field is Noetherian (`isNoetherianRing_powerSeries`, `[Lean]`). The Dirichlet algebra is a UFD in infinitely many variables and is not Noetherian (Cashwell–Everett 1959, `[source]`).
* **The Dirichlet algebra acts linearly on the Cauchy algebra** through the operators `V_d : F(q) ↦ F(q^d)`: `dirichletAct g F = Σ_d g(d) V_d F`. Pairing the `V_a` with `U_d : Σ c_m q^m ↦ Σ c_{dm} q^m` gives the weight-`k` Hecke operators, `T_n = Σ_{ad = n} a^{k−1} V_a U_d` (`heckeSeries_eq_sum`).
* **The audited boundary** (`Fugue/02-threads/composition-algebra.md`). Neither convolution inverts integer factorisation, and eta quotients have no zeros in `ℍ`. The leverage of the two algebras is forward linear algebra in finite-dimensional spaces of modular forms and lattices.

---

## 2. In Lean `[Lean]`

The three files build with `lake build` (Lean `v4.37.0-rc1`) with no `sorry`, `admit`, axiom or `native_decide`. `#print axioms` on the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

### A. Finite matrices: [`Matrices.lean`](../tau-track/TauTrack/CauchyDirichlet/Matrices.lean)

* **The Cauchy algebra.** `cauchyMatrix N f` is the `N × N` lower-triangular Toeplitz matrix of `f`, with entry `coeff (i − j) f` for `j ≤ i`. The map `cauchyMatrixHom N : R⟦X⟧ →+* Matrix (Fin N) (Fin N) R` is a ring homomorphism, and `cauchyMatrix_mulVec` says the matrix acts on truncations as multiplication by `f`.
* **The Dirichlet algebra.** `dirichletMatrix N g` has entry `g((i+1)/(j+1))` when `(j+1) ∣ (i+1)`. The map `dirichletMatrixHom N` is a ring homomorphism (`dirichletMatrix_mulVec`).
* **Möbius inversion is a matrix inverse.** `M_B(ζ) M_B(μ) = 1` (`dirichletMatrix_zeta_mul_moebius`), and the product the other way round is also `1`.
* **The operators as sparse matrices.**
  * `vMatrix N d` and `uMatrix N d` are the matrices of `V_d` and `U_d`.
  * `dirichletAct_eq_sum_vMatrix`: for `F` with zero constant term, `(g · F)` truncated to `N` terms is `(Σ_{d ≤ N} g(d) V_d)` applied to the truncation of `F`.
  * `heckeMatrix N p k χp` is the matrix of `T_p`. By `heckeMatrix_qExpansion_E`, `E_k` is an eigenvector with eigenvalue `σ_{k−1}(p)` on the rows `p·i < N`.

### B. Rankin–Cohen brackets: [`RankinCohenSeries.lean`](../tau-track/TauTrack/CauchyDirichlet/RankinCohenSeries.lean)

* **The bracket.** `thetaD` is the Euler derivation `q d/dq`. It satisfies `thetaD_mul` and `thetaD_V` (`θ(V_d f) = d·V_d(θf)`). The formal bracket is `rcBracket k l n f g`, with these properties:
  * the first bracket written out (`rcBracket_one`);
  * antisymmetry (`rcBracket_one_antisymm`);
  * `[f, f]₁ = 0` at equal weights (`rcBracket_one_self`);
  * the scaling law under `V_d` (`rcBracket_one_V`).
* **`η(3z)⁸` is a bracket.** Set `a = Θ_hex`, `G₀(x) = P(x³)³/P(x)` and `F₀(q) = q·G₀(q³)`. Then `rcBracket 1 1 1 (V 3 Θ_hex) F₀ = η(3z)⁸` (`rcBracket_one_thetaHex_F0_eq_eta9Series`).
  * The proof is a few lines of algebra from `thetaD_thetaHex` and `thetaHex_sq` in [`LatticeLadder/CubicSystem.lean`](../tau-track/TauTrack/LatticeLadder/CubicSystem.lean).
  * It does not reprove `rung_three` ([`LatticeLadder/AtRhoRungThree.lean`](../tau-track/TauTrack/LatticeLadder/AtRhoRungThree.lean)), the statement `Σ_{α ∈ 1+3ℤ[ω]} α³ q^{N(α)} = η(3z)⁸`. The two results describe the same form in two ways: as a bracket of two weight-one theta series, and as a lattice sum weighted by `α³`.
  * The corollary `two_mul_coeff_rcBracket_eq_rung_three` combines the two, so it depends on `rung_three`.

### C. Brandt matrices: [`Brandt.lean`](../tau-track/TauTrack/CauchyDirichlet/Brandt.lean)

* **The general results.** `BrandtSystem ι κ` is the structure of three axioms: rows sum to the degree (`row_sum`), `w_j B_{ij} = w_i B_{ji}` (`detailed_balance`), and the matrices commute (`comm`). From these alone:
  * `isHermitian_symmetrize` and `symmetrize_mul_eq`: `W^{−1/2} B(k) W^{1/2}` is real symmetric.
  * `eisenstein_right_eigenvector`: the all-ones vector is a right eigenvector.
  * `mass_left_eigenvector`: `(1/w_i)` is a left eigenvector, and its entries sum to the mass.
  * `cusp_orthogonality` and `cusp_subspace_invariant`: every other eigenvector lies in the invariant hyperplane `Σ v_i/w_i = 0`.
  * `conjugate_pair_vanishing`: suppose an involution `σ` preserves `w` and a theta assignment `Θ`. Then every `σ`-anti-invariant `v` has `Σ (v_i/w_i)·Θ_i = 0`.
* **The concrete systems.** `brandt11`, `brandt19`, `brandt23`, `brandt37` and `brandt43` are data tables for `p ∈ {2, 3}`, computed by the script from maximal orders of `B_{N,∞}`. Lean checks:
  * the three axioms;
  * the masses `(N−1)/12`, which are `5/6`, `3/2`, `11/6`, `3` and `7/2`;
  * the Hecke eigenvalues of `11a1`, `19a1`, `37a1`, `37b1` and `43a1`;
  * the `ℚ(√5)` relation at 23 (`brandt23_cusp_charpoly`) and the `ℚ(√2)` relation at 43 (`brandt43_sym_cusp_charpoly`).

  Lean does not prove that these tables are the Brandt matrices of the orders. In `brandt37a1_ternary_vanishes` and `brandt43a1_ternary_vanishes`, the equality of the ternary theta series of conjugate classes is a hypothesis.
* **Credits.** Brandt matrices are Brandt's and Eichler's, and the mass formula is Eichler's. The weight-3/2 forms and their relation to central values are Gross's (*Heights and special values of L-series*, 1987).

---

## 3. What the script shows `[script]`

[`scripts/numerics/cauchy_dirichlet_linear_algebra.py`](../scripts/numerics/cauchy_dirichlet_linear_algebra.py) runs with python3 (numpy) and exits 0. Every check is an assert. The reference values of `a_p` come from point counts on the Weierstrass models. The Part 3 eigenvalues are numpy floats; everything else is exact.

### Lattice counts by matrix–vector products

* The script computes these theta series by matrix–vector products in `M_B` and `C_A`, with no lattice-point loop:
  * `ℤ²` and `ℤ⁴`;
  * the hexagonal lattice `ℤ[ω]`;
  * `E₈`, through `E₄² = E₈`;
  * the principal form of discriminant −11, `x² + xy + 3y²`.
* The quaternion side is different. For `N ∈ {11, 19, 23, 37, 43, 67}`, building `B(p)` still means counting subideals of norm `p`, a short lattice search done once for each prime. After that, everything is linear algebra in dimension `h`, where `h` is between 2 and 6.
  * The rational cusp eigenvectors match `11a1`, `19a1`, `37a1`, `37b1`, `43a1` and `67a1`.
  * The irrational ones lie in `ℚ(√5)` (at 23 and 67) and in `ℚ(√2)` (at 43).

### Brackets along the CM ladder at `ρ`

Here `a = a(q³)` and `b = b(q³)`, the Borwein–Borwein–Garvan cubic theta functions at `q³`. The first four brackets lie in `F₀·ℤ[a, b]`, checked on truncations:

* `[a, F₀]₁ = F₀ b³ = η(3z)⁸` (proved in Lean, §2B);
* `[a, F₀]₂ = F₀ a² b³`;
* `[a, F₀]₃ = F₀ (9a⁴b³ − 8ab⁶)`;
* `[a, F₀]₄ = F₀ (9a⁶b³ − 24a³b⁶ + 16b⁹)`.

### Parity at 37, 43 and 67

The script pairs the `B(p)` eigenvectors with Gross's ternary lattices `T_i = {2x − Tr x : x ∈ O_R(I_i)}`:

* **At 37.** The ternary combination `½(Θ_{T₀} − Θ_{T₁})` comes from the eigenvector `[−2, 1, 1]`, which is `37b1` (rank 0, root number +1), not `37a1`.
* **At 37 and 43, for the rank-1 curves.** The eigenvectors of `37a1` (`[0, 1, −1]`) and `43a1` (`[0, 0, −1, 1]`) are anti-invariant under the swap of two conjugate classes, and those classes have the same ternary theta series. So their ternary Gross sum is zero, as `conjugate_pair_vanishing` gives in Lean, and as Gross's theorem predicts for root number −1.
  * The quaternary Brandt series weighted by the same `43a1` eigenvector reproduces `f_{43a1} = q − 2q² − 2q³ + 2q⁴ − 4q⁵ + 4q⁶ + …`. It matches the point counts through `p = 13`.
* **At 67.** The eigenvector of `67a1` (rank 0) gives a weight-3/2 form `g`.
  * Its coefficients vanish at every `|D| ≤ 55` where the twist has root number −1.
  * They are nonzero at `|D| ∈ {4, 15, 19, 23, 39, 40, 47, 55}`.
  * They vanish at `|D| = 24` and `35`, where the root number is +1.

  By Gross's formula, these two twists then have `L(E ⊗ χ_D, 1) = 0` with even sign, so analytic rank at least 2. Neither has been checked against tables. `[script]` + `[open]`

---

**Update, 28 Nov 2026 (later).** Part 3 now has a Bonus C. It computes `a_p` at primes only and fills in the rest by the sieve, as described in `docs/DIRICHLET-ALGEBRA-STRUCTURE.md` §4. The rational `a_p` are rechecked exactly as roots of `det(B(p) − a_p)`.

## 5. Review corrections, 28 November 2026

* The first draft cited `not_ringEquiv_powerSeries` for "the two algebras are not isomorphic". No such Lean result exists. §1 now gives the Noetherian argument, with its sources.
* The script sat in a scratch directory outside the repository. It is now `scripts/numerics/cauchy_dirichlet_linear_algebra.py`.
* The draft said the bracket "reduces `F₃ = η(3z)⁸` to a short derivation", replacing `LatticeLadder/AtRhoRungThree.lean`. It does not: §2B says what it adds.
* The draft called the Brandt tables "certified". They are script data checked in Lean; §2C says what is proved.
* Credits added: Brandt, Eichler, Gross, Rankin, Cohen, Borwein–Borwein–Garvan, Cashwell–Everett. No novelty is claimed.
