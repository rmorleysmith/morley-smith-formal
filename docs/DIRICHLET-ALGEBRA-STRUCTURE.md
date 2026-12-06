# The Dirichlet algebra as a product of power-series algebras

**Date:** 28 November 2026. **Status:** targets 1–3 and 5 done in Lean or found in the libraries; target 4 done in its abstract form; Hecke eigen-series and TauCeti eigenforms as Euler products (§2.1); the script uses the testing trick (§4). This follows `docs/CAUCHY-DIRICHLET-LINEAR-ALGEBRA.md`. Tags: `[Lean]` = in our tree, `[Mathlib]`, `[TauCeti]`, `[open]` = to formalise.

## 0. Names

Earlier notes called these "Ring A" and "Ring B". This note uses these names instead:

| name | object | as a monoid algebra | Lean |
|---|---|---|---|
| **Cauchy algebra** | `R⟦q⟧`, the product of `q`-series | completed algebra of `(ℕ, +)` | `PowerSeries R` |
| **Dirichlet algebra** | arithmetic functions under Dirichlet convolution | completed algebra of `(ℕ_{>0}, ×)` | `ArithmeticFunction R` |
| **`q`-expansion module** | `q·R⟦q⟧`, with `g • F = ∑_d g(d)·F(q^d)` | a free Dirichlet-module of rank one on `q` | `dirichletAct`, `dirichletAct_qSeries`, `dirichletAct_X` |
| **Bell map** | `f ↦ (∑_k f(p^k) X^k)_p` | the factorisation `(ℕ_{>0}, ×) ≅ ⊕_p (ℕ, +)` | `bellPi` |

The Lean folder is `tau-track/TauTrack/CauchyDirichlet/` (namespace `TauTrack.CauchyDirichlet`); it was `TwoRings/` until 28 Nov 2026.

## 1. The structural fact

* The Cauchy algebra's truncated matrices are Toeplitz: they are unchanged by the translation `n ↦ n + 1` (`cauchyMatrixHom`, `CauchyDirichlet/Matrices.lean`) `[Lean]`.
* The Dirichlet algebra's truncated matrices are unchanged by the dilation `n ↦ dn` (`dirichletMatrixHom`, `vMatrix`) `[Lean]`.
* Unique factorisation, `(ℕ_{>0}, ×) ≅ ⊕_p (ℕ, +)`, makes the Dirichlet algebra a product of Cauchy algebras, one variable `X_p` for each prime. This explains three things:
  * why the two algebras differ: one variable against infinitely many. Over a field the Cauchy algebra is Noetherian (`isNoetherianRing_powerSeries` `[Lean]`), and the Dirichlet algebra is not;
  * why the Dirichlet algebra is a UFD (Cashwell–Everett);
  * why Euler products exist.

## 2. What is now in Lean

All of the following is in `tau-track/TauTrack/CauchyDirichlet/Bell.lean` `[Lean]`, over any commutative ring `R`. The proofs use only the standard axioms.

* **The Bell series at a prime is a ring homomorphism** (`bellHom`). This is the one shared map: `TauTrack/Dedekind/LocalFactor.lean` and `Dedekind/BellHom.lean` (previously over `ℂ` only) now import it and keep only their complex specialisations.
* **The Bell map** `bellPi : ArithmeticFunction R →+* (Nat.Primes → R⟦X⟧)` is a ring homomorphism, and it is injective on multiplicative functions (`bellPi_injOn`).
* **Multiplicative functions are families of local factors** (`multiplicativeEquiv`). The Bell series give an isomorphism of monoids
  `{multiplicative f} ≃* ∏_p {F ∈ R⟦X⟧ : F(0) = 1}`.
  Dirichlet convolution becomes the product of power series, prime by prime. The inverse is the formal Euler product. It is built on Mathlib's `ArithmeticFunction.ofPowerSeries` and `eulerProduct` (Thomas Browning) `[Mathlib]`, which needed only a Northcott instance for the primes (`northcott_primes`). The pieces are:
  * `bellSeries_eulerProduct`: the Euler product has the given Bell series;
  * `eulerProduct_bellSeries`: a multiplicative function is the Euler product of its Bell series.
* **The multiplicative sieve** (`bellSeries_mul_heckePoly_eq_one_iff`). `bellSeries p f · (1 − aX + cX²) = 1` holds exactly when `f(1) = 1`, `f(p) = a` and `f(p^{e+2}) = a·f(p^{e+1}) − c·f(p^e)` for all `e`. Related lemmas:
  * `bellSeries_mul_heckePoly_of_isMultiplicative`: the multiplicative case, where `f(1) = 1` is automatic;
  * `bellSeries_eq_invOfUnit`: the same statement as `bellSeries p f = (1 − aX + cX²)⁻¹`.
* **Hecke relations give multiplicative eigenvalues** (`hecke_eigenvalues`). Take linear maps `T n` on a vector space with:
  * `T 1 = 1`;
  * `T(mn) = T(m)T(n)` for coprime `m` and `n`;
  * `T(p^{e+2}) = T(p)T(p^{e+1}) − c_p T(p^e)`.

  Let `v ≠ 0` be a common eigenvector with `T n v = λ_n v`. Then `n ↦ λ_n` is multiplicative, and its Bell series at `p` is `1/(1 − λ_p X + c_p X²)`.

**Instances: the rungs** (`tau-track/TauTrack/LatticeLadder/RungBell.lean`) `[Lean]`.

* **At `i`.** Take `c_j = rungIFun j`, of weight `k = j + 1` and character `χ₄^{j+1}`, where `χ₄` is Mathlib's `ZMod.χ₄`. At **every** prime `p` its local factor is
  `1/(1 − c_j(p) X + χ₄(p)^{j+1} pʲ X²)` (`bellSeries_rungFun`).
  The split, inert and ramified primes all fit this one formula, `1 − a_p X + χ(p)p^{k−1}X²`. So `c_j` is the formal Euler product of these factors (`rungFun_eq_eulerProduct`). This fills the gap that `LatticeLadder/AtIEulerProduct.lean` recorded: the closed form of the local factor had not been derived from the recursions.
* **At `ρ`.** Take `r_j/2 = rhoFun j` over `ℚ`, with `χ₋₃(p) = (p/3)`. The same results hold (`bellSeries_rhoFun`, `rhoFun_eq_eulerProduct`), and the ramified prime is `3`.

### 2.1 From the `q`-expansion module to Euler products

These results are in `tau-track/TauTrack/CauchyDirichlet/EigenSeries.lean` `[Lean]`. They link the two sides: an eigenvector on the Cauchy side is an Euler product on the Dirichlet side.

* **The first coefficient of `T_n F` is `a_n`** (`coeff_one_heckeSeries`). This is why eigenvalues are coefficients.
* **Formal eigen-series** (`heckeSeries_eigen`). Let `F ∈ ℂ⟦q⟧` with `a_1 ≠ 0`, and suppose `T_n F = λ_n F` for every weight-`k` operator `heckeSeries k n`. Then:
  * `λ_n = a_n/a_1`;
  * `λ` is multiplicative;
  * its Bell series at `p` is `1/(1 − λ_p X + p^{k−1}X²)`.

  No modularity is used. Reading coefficient `m` of `T_n F = λ_n F` gives `λ_n a_m = ∑_{d∣(m,n)} d^{k−1} a_{mn/d²}`, and the sieve's hypotheses follow:
  * coprime `m, n`: the sum has one term, so `a_{mn} = a_m a_n` up to the factor `a_1`;
  * `m = p^{e+1}`, `n = p`: the sum has two terms, which give the prime-power recursion.

  So the relation `T(mn) = T(m)T(n)` is *produced* by the eigenvector, not assumed.
* **TauCeti's Hecke eigenforms** (`eigenCoeff_eq_eulerProduct`). Every normalised `HeckeRing.GL2.Eigenform N k`, at any level `N` and nebentypus `χ`, is the formal Euler product of `1/(1 − a_p X + χ(p)p^{k−1}X²)`. TauCeti supplies the two recursions (`qExpansion_coeff_mul`, `qExpansion_coeff_prime_pow_add_two`); the Euler-product packaging is `multiplicativeEquiv`.
* **Ramanujan's `τ`** (`tau_eq_eulerProduct`): `∑ τ(n) n^{−s} = ∏_p (1 − τ(p)p^{−s} + p^{11−2s})^{−1}` (Mordell, 1917).

### 2.2 The fermionic inverse

The fermionic inverse is in `Bell.lean` and `EigenSeries.lean` `[Lean]`. If `f` has local factors `(1 − a_p X + c_p X²)⁻¹`, its Dirichlet inverse has local factors `1 − a_p X + c_p X²`. So the inverse is:
* multiplicative;
* `−a_p` at `p`;
* `c_p` at `p²`;
* zero off the cube-free numbers.

The main lemmas are `exists_inverse_of_bellSeries_mul_heckePoly` and `apply_eq_zero_of_cube_dvd`. The instances are `eigenCoeff_inverse` (every normalised TauCeti eigenform) and `tau_inverse`. For `ζ` the same reasoning gives Möbius on the squarefree numbers. This is the primon-gas count of the unpublished notes on physical parallels §A16, with two fermionic modes per prime.

## 3. Lean targets, status

1. **`bellHom` over any commutative ring.** Done (§2).
2. **The product map.** Done: `bellPi`, `bellPi_injOn` and `multiplicativeEquiv`. The map is a ring homomorphism on *all* arithmetic functions, not only on multiplicative ones, because the divisors of `p^k` are the `p^i`.
3. **The multiplicative sieve as a theorem.** Done, in both directions. The rung lemmas at `i` and `ρ` are instances of it (§2).
4. **From Brandt matrices to multiplicative eigenvalues.** Done abstractly (`hecke_eigenvalues`). To apply it, `BrandtSystem` needs the operators `B(n)` for every `n` and the Hecke relations among them. The structure has only `B(2)` and `B(3)`, so this waits on deriving the tables from quaternion orders (target 1 of the linear-algebra note) `[open]`.
5. **A Sturm bound for `Γ₀(N)`.** Already in TauCeti; the earlier search was wrong. `TauCeti/NumberTheory/ModularForms/SturmBound.lean` has:
   * `ModularForm.sturm_bound_finiteIndex_SL2Z`: bound `k·[SL₂(ℤ) : Γ]/12`, for every finite-index `Γ`, so including `Γ₀(N)`;
   * `ModularForm.eq_of_sturm_bound`: forms that agree up to the bound are equal;
   * `ModularForm.sturmLength`.

   They are ported from Chris Birkbeck's Mathlib PR #39000 `[TauCeti]`. The search of 28 Nov 2026 grepped `TauCeti/NumberTheory/ModularForms/` from the wrong root, so it missed the package under `.lake/packages/TauCeti/`. Our own files already use Sturm bounds: `LevelThirtySeven/HeckeTwo.lean`, `LevelEleven/Dimension.lean`, `EisensteinLine/Table.lean`, `RamanujanTau/Basic.lean` and `CauchyDirichlet/SigmaSeven.lean`. So the sieve and this bound together turn a finite check at primes into a proof that two eigenforms are equal.

## 4. The numerical-testing trick

To test an identity between eigenforms, or to extract an eigenform from a lattice or a quaternion order:

1. **Do the expensive step only at primes.** Here that means lattice enumeration, quaternion ideal counts or `B(p)`. At CM levels, get `a_p` from a norm representation `p = N(π)` (Cornacchia), with no enumeration, and set `a_p = 0` at inert primes.
2. **Fill in every `n ≤ X` with a linear sieve.** At prime powers use `a_{p^{e+1}} = a_p a_{p^e} − χ(p)p^{k−1}a_{p^{e−1}}`. For coprime `m` and `n` use `a_{mn} = a_m a_n`. This takes `O(X)` operations after about `X/log X` computations at primes. In Lean this step is now exactly `bellSeries_mul_heckePoly_eq_one_iff` and `eulerProduct_bellSeries`.
3. **Prefer operations in the Dirichlet algebra (divisor matrices), which cost `N log N`.** Products in the Cauchy algebra (Toeplitz matrices) cost `N²`. Use an FFT for them, or avoid them.
4. **Stop at the Sturm bound** `(k/12)·N·∏_{p|N}(1 + 1/p)` (TauCeti's `sturm_bound_finiteIndex_SL2Z`). Agreement up to it is a proof, not just evidence.
5. **Keep it exact.** Use integer characteristic polynomials, and work in `ℚ(√d)` for irrational eigenvalues instead of float eigenvalues.

Applied to `scripts/numerics/cauchy_dirichlet_linear_algebra.py`, Bonus C of Part 3 `[script]`:
* For each rational curve at levels 11, 19, 37 (both curves), 43 and 67, `B(p)` is built only at primes `p ≤ 13`, which covers the Sturm bound `⌊(N+1)/6⌋` in every case.
* Each `a_p` from the point counts is checked exactly as a root of `det(B(p) − a_p)`.
* Every other `a_n` is then filled in by the sieve.
* The composites agree with two independent full expansions:
  * `η(z)²η(11z)²` for all `n ≤ 80` prime to 11;
  * the quaternary theta counts at 43 for `n ≤ 15`.
* The whole script runs in about 5 seconds.

The sieve and the Sturm bound are theorems. Two inputs are still needed: that the Brandt eigenvector gives an eigenform (Eichler), and that the curve gives an eigenform (modularity). Both are `[source]`. With them, agreement up to the bound proves the forms are equal.

Credits: Bell series (E. T. Bell, 1915); the Dirichlet ring (Cashwell–Everett, 1959); Hecke's Euler products (1937); the formal Euler product API (Thomas Browning, Mathlib); the Sturm bound (Sturm, 1987; Lean port by Chris Birkbeck). No novelty is claimed.

## 6. S57 in Lean (28 Nov 2026, night)

Items 1, 2, 3, 5, 6 and 7 of §5 now have Lean files in `tau-track/TauTrack/CauchyDirichlet/`. All build with the standard axioms only. Item 4 (weight 3/2) is for later. `scripts/numerics/cauchy_dirichlet_linear_algebra.py` Part 4 checks items 1, 2, 3 and 6 numerically `[script]`.

1. **Big Witt vectors** (`Witt.lean`). The map is `E(x) = ∏_{n≥1} (1 − x_n Xⁿ)` on TauCeti's `BigWittVector ⊤ R`.
   * `theta_wittSeries`: the ghost components are the logarithmic derivative, `θE(x) = −(∑ w_n(x)Xⁿ)·E(x)` with `θ = X d/dX`.
   * `wittSeries_add`: Witt addition is multiplication of local factors over every commutative ring. Over a ring without additive torsion the logarithmic derivative determines the series (`eq_of_theta_eq`). The general case follows from the universal ring `ℤ[x_n, y_n]`.
   * `wittSeries_injective`; `E([a]) = 1 − aX`; `[a][b] = [ab]`.
   * `heckePoly_eq_wittSeries`: `1 − (α+β)X + αβX² = E([α] + [β])`. `wittSeries_rankinSelberg`: the Witt product `([α]+[β])([γ]+[δ])` gives the Rankin–Selberg local factor.
   * `wittSeries_versch`: the Witt Verschiebung is the Cauchy-side operator `q ↦ qⁿ`, `E(V_n x) = V_n E(x)`. So `E(V_n[a]) = 1 − aXⁿ`.
   * TauCeti's big Witt folder has no link to power series (no "PowerSeries" in `Big/`, listed 28 Nov 2026). Its Frobenius and Verschiebung are announced in `TruncationSet.lean` but not yet defined.
2. **The operator Bell series** (`OperatorBell.lean`). `heckeBell_mul`: `(1 − T_pY + p^{k−1}Y²)·∑ T_{pᵉ}Yᵉ = 1` in `(End ℂ⟦q⟧)⟦Y⟧`, on every `q`-series, with no modular form chosen. `heckeSeries_coprime_mul`: `T_mT_n = T_{mn}` for coprime `m, n`. The abstract sieve `mul_bellOf_eq_one` holds in any ring with central `c`. Brandt prime-power matrices satisfy the same identity with `c = p` (`brandtBell_mul`).
3. **Isogeny cycles** (`IsogenyCycles.lean`). `isogenyCycle_eq_gauss`: `[T_n]/4 = g(n)·[E×0] + n·g(n)·[0×E]` with `g = ζ * χ₄`. Formally, `∑ [T_n]/4·n^{−s} = ζ_{ℚ(i)}(s)[E×0] + ζ_{ℚ(i)}(s−1)[0×E]`.
   * Both coordinates are multiplicative. Their local factors are `1/((1−X)(1−χ₄(p)X))` and `1/((1−pX)(1−χ₄(p)pX))`, and both are formal Euler products.
   * `r₂_mul_of_coprime`: `r₂(m)r₂(n) = 4r₂(mn)`.
   * So the Bell map separates the isogeny classes of `E_i × E_i` by prime.
5. **Congruences** (`Congruence.lean`).
   * `map_eq_of_hecke`: if a ring map identifies `(f(p), c_p)` with `(g(p), d_p)` at every prime, it identifies `f` and `g` everywhere.
   * `ramanujanTau_modEq_iff_prime`: `τ ≡ σ₁₁ (mod 691)` holds everywhere if and only if it holds at primes.
   * The Witt reading: modulo 691 the local factor of `Δ` is `E([1] + [p^{11}])`, the local factor of `E₁₂` (`heckePoly_tau_mod_691`). Modulo 5 the level-11 newform has `E([1] + [p])` at `p ≠ 11` (`heckePoly_newform11_mod_5`). An Eisenstein congruence says that the Satake parameters reduce to the Teichmüller vectors of `1` and `p^{k−1}`.
6. **Redheffer** (`Redheffer.lean`). `det_redheffer`: `det R_N = M(N)` for `N ≥ 1`. It comes from a general statement, `det_updateCol_transpose_dirichletMatrix`: if `g(1) = 1` and `g * h = 1`, then the transposed divisor matrix of `g` with its first column replaced by ones has determinant `∑_{n≤N} h(n)`. So every invertible arithmetic function has a Redheffer matrix whose determinant is the summatory function of its inverse.
7. **The CM ladder** (`CMLadder.lean`). The local factor of rung `j` at `i` is the induction formula `E(⊕_{𝔭|p} V_{f_𝔭}[ψ(𝔭)ʲ])`:
   * at split `p`, `E([πʲ] + [π̄ʲ])`;
   * at inert `p`, `E(V₂[(−p)ʲ])`;
   * at `2`, `E(0)`.

   In ghost coordinates the Adams operation `ψ^j` (`w_m ↦ w_{mj}`) commutes with `V₂` for odd `j`. For `j = 2i` it gives `[βⁱ] + [βⁱ]`. So the ladder is `Ind_K(ψʲ)`, and it equals `ψ^j(Ind_K ψ)` exactly for odd `j`. The even case is the Witt identity `F₂V₂ = 2`.

Credits: Witt (1937), Cartier, Hazewinkel's survey (2009) for the power-series model; Hecke (1937) for the operator identities; Redheffer (1977); Ramanujan (1916) for 691; Hecke characters and the induction formula are classical. No novelty is claimed.

