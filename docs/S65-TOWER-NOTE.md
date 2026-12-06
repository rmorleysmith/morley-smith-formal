# S65: climbing powers and genera in the Dirichlet algebra

30 Nov 2026. This note is the account of S65's prime-power stage and what it says about higher
class numbers and the genus tower. Lean: `tau-track/TauTrack/SingularSeries/PluckerSingularSeries.lean`,
`SingularSeries/PluckerPrimePowers.lean`. Numerics: `scripts/numerics/siegel_prime_powers_tower.py` (P1–P5, all
asserting). The classical sources are Siegel (1935–39), Maass (1972), Kaufhold (1959), Cohen (1975),
Katsurada (1999), Igusa (1981); everything below that is a theorem of theirs is credited to them, and
the Lean statements are our own derivations of the genus-two cases.

## 1. The object and the algebra

`E⁽²⁾_k(Z) = ½ Σ_p ⟨p, π(Z)⟩^{−k}` over Plücker points of Lagrangians (S62). For `T = (n, r, m)`,
`Δ = r² − 4nm`, its Fourier coefficient is an archimedean factor times the singular series
`Σ_a S_T(a) a^{−k}`, with

  `S_T(a) = Σ_{(b, c, x) mod a, Plücker} e((mb + nc + rx)/a)`.

`a ↦ S_T(a)` lives in the **Dirichlet algebra** `(ArithmeticFunction, ⋆)`: functions on `ℕ`
under Dirichlet convolution, a commutative monoid object whose multiplicative elements are fixed by
their values on prime powers (their Bell series `Σ_j f(p^j)X^j`, one power series per prime). The
monoidal structure is the one the author points to: convolution of arithmetic functions is
multiplication of Bell series prime by prime, and of Dirichlet series globally.

```text
   binary forms T  ──── S ────▶  (ArithmeticFunction ℂ, ⋆)
        │                              │ Bell_p
        │ (content, Δ)                 ▼
        ▼                         ℂ[[X]]  at each prime p
   local invariants  ─────────▶  (1 − X)(1 + χ_Δ(p) p X)   (p ∤ 2Δ)
```

## 2. Climbing the powers of a prime (proved)

| statement | Lean | scope |
|---|---|---|
| `S_T(aa′) = S_T(a)S_T(a′)`, `(a, a′) = 1` | `plSum_mul` | every `T` |
| `S_T(p) = p·N_p(T) − (p + 1)`, `N_p(T)` = zeros of `ms² + rst + nt²` on `ℙ¹(𝔽_p)` | `plSum_prime_veronese` | every `T`, `p` |
| `S_T(p^{j+2}) = Hens_{j+2}(T) + Z(p^{j+1}, p^j) − Z(p^{j+1}, p^{j+1})` | `plSum_climb` | every `T`, `p`, `j` |
| `Z(pq′, d) = 0` if `d ∣ q′` and `T ≢ 0 (p)` | `zSum_eq_zero_of_free_digit` | |
| `Hens_{j+2}(T) = 0` if `p ∤ Δ` | `hensSum_eq_zero` | every `p`, also `p = 2` |
| `S_T(p²) = −(1 + S_T(p))`, `S_T(p^{j+3}) = 0` if `p ∤ Δ` | `plSum_prime_sq`, `plSum_prime_pow` | |
| `S_T(p^j) = 1, χp − 1, −χp, 0, …` | `plSum_primePow_good` | odd `p ∤ Δ` |
| `S_T(a) = ∏_{p^k ∥ a} L_p(k)` | `plSumN_euler` | `a` prime to `2Δ` |
| **`S_T = μ ⋆ (μ² · χ_Δ · id)`** | `plSumN_eq_moebius_mul` | `a` prime to `2Δ` |

**How the climb works.** Three moves, each a statement about the lattice `(ℤ/p^j)³`:

1. *A free digit.* If the condition only sees `v mod p^{j−1}`, translating one coordinate by
   `p^{j−1}` keeps the condition and multiplies the character by a nontrivial `p`-th root of unity,
   so the sum is zero.
2. *Hensel along a tangent.* At a point of the cone `bc = x²` off the vertex, the normal is
   `(c, b, −2x)`. If `ℓ_T = (m, n, r)` were proportional to it, then
   `c²Δ = 4m²(x² − bc) = 0` (or `b²Δ = 0`), so `p ∣ Δ`. At good `p` there is a tangent direction `u`
   that `T` sees; the shift `v ↦ v + p^{j+1}u` stays on the cone mod `p^{j+2}` and rotates the
   character. The smooth part of the cone contributes nothing above level 1.
3. *One level down.* The multiples `p·v′` of level `j + 2` are the cone of level `j + 1`, because
   `F(pv′) = p²F(v′)` and `e(ℓ_T(pv′)/p^{j+2}) = e(ℓ_T(v′)/p^{j+1})`.

Moves 1–3 give the climbing identity for every `T` and every `p`. At good primes, moves 1 and 2 kill
everything except level 1, so the whole Bell series is read off the genus-one count `N_p(T)`.

At bad primes (`p ∣ Δ`) the Hensel part survives. Its value depends on the conductor `f` in
`Δ = Df²` (`β = v_p(f)`) and on the content (`α`), and the result is Kaufhold's `F_p(T, X)`.

### 2a. Bad primes by two lattice moves

Write `L_p(T, X) = Σ_j S_T(p^j)X^j` and `g = diag(1, p)`, so `T[g] = (n, pr, p²m)` is the form on the
index-`p` sublattice `{y ≡ 0}`. For `p ∤ n` there are two moves (script
`siegel_bad_prime_moves.py`, K1–K2, at `p = 2, 3, 5`):

* **M1, sublattice.** `L_p(T[g], X) = p³X² L_p(T, X) + (1 − X)(1 − p²X²)`.
* **M2, content.** `L_p(pT, X) = p²X L_p(T, X) + L_p(T[g], X)`.

For odd `p`, every `T` reduces by `x ↦ x + ty` to `p^α(n, 0, p^{2β+d}m₀)` with `p ∤ nm₀`,
`d ∈ {0, 1}`. Start from the good factor `(1 − X)(1 + χpX)` (`d = 0`) or the ramified factor
`(1 − X)(1 − p²X²)` (`d = 1`), apply M1 `β` times and M2 `α` times, and the result is the brute-force
sum and Kaufhold's polynomial (K3, 28 forms at `p = 3, 5`). At `X = p^{−k}` the recursion
`G_{b+1} = (1 − χpX) + p³X²G_b` is the conductor recursion inside Cohen's `H(k − 1, N)`:
`G_b(p^{−k}) = p^{(3−2k)b}(σ_{2k−3}(p^b) − χp^{k−2}σ_{2k−3}(p^{b−1}))` (K4). So the divisor sum of
Cohen's function is the sublattice tower of `T`, one index-`p` step per power of the conductor.

**M1 is proved at every prime** (`SingularSeries/PluckerSublattice.lean`, `plSum_sublattice`). The argument:

1. *Units on the cone.* Let `U_T(q)` be the cone sum over points with `b` a unit. A free digit in `c`
   gives `S_T(p^{j+2}) = U_T(p^{j+2}) − U_T(p^{j+1})` and `S_T(p) = U_T(p) − 1`
   (`plSum_eq_uSum`, `plSum_prime_eq_uSum`).
2. *Parametrise by `(b, x)`.* With `b` a unit the cone point is `(b, x²/b, x)`, so
   `U_T(q) = Σ_{b unit, x} e((mb + nx²b⁻¹ + rx)/q)` (`uSum_eq_uPar`).
3. *For `T[g]`, units in `x` cancel.* Substituting `c = x²/b` and shifting `c ↦ c + p^{K−1}` rotates
   the character by `e(n/p) ≠ 1` (`sum_xunit_eq_zero`).
4. *The rest is one level down with fibre `p³`.* With `x = py`, the sum reduces to level `p^k`, each
   point counted `p²` times in `b` and `p` times in `y` (`uPar_sublattice`).

The boundary values `U_{T[g]}(p) = 0` and `U_{T[g]}(p²) = p²(p − 1)` give the correction
`(1 − X)(1 − p²X²)`.

Index-`p` reduction formulas for local densities are classical in essence: Kaufhold (1959) for genus
two, and Katsurada and Kitaoka for the general recursions. Cohen (1975) gives `H(k − 1, N)`. What is
ours is to read Cohen's divisor sum as the sublattice tower of the cone sum, and to prove the step by a
cancellation on the Veronese cone.

**M2 is proved at every prime** (`SingularSeries/PluckerContent.lean`, `plSum_content`). The cone sum of `pT`
splits as

  `C_{pT}(j + 2) = p² Hens_{j+1}(T) + p³ C_T(j)`   (`zSum_content`, every `T`, every `p`).

The second term is the multiples of `p`. The first is Hensel's lemma in counting form: a smooth point
of the cone mod `p^{j+1}` has `p²` lifts mod `p^{j+2}`, and `pT` does not see the lift. The count is
done without lifting. Off the vertex one of `b`, `c` is a unit and fixes the cone point, so the Hensel
part is a sum over `(b, x)`, `b` a unit (`hensSum_eq_gPar`). The reduction `ℤ/p^{j+2} → ℤ/p^{j+1}` is
`p`-to-one in each coordinate (`gPar_content`).

### 2b. The Veronese rule at every power: roots of the genus-one form

The `(b, x)` parametrisation gives more. Put `x = bt`; the phase becomes `b·Q_T(t)` with
`Q_T(t) = nt² + rt + m`. The sum over units `b` is then a Ramanujan sum, which counts the `t` with
`Q_T(t) ≡ 0`. For `p ∤ n`, at every prime (`SingularSeries/PluckerRootCount.lean`, `plSum_rootCount`):

  `L_p(T, X) = (1 − X)(1 − pX) Σ_{K ≥ 0} N_T(p^K)(pX)^K`,   `N_T(p^K) = #{t mod p^K : Q_T(t) ≡ 0}`.

At `K = 1` this is the Veronese rule `S_T(p) = p N_p(T) − (p + 1)` of §2. The formula climbs it: the
whole local factor of the genus-two coefficient counts the roots of the genus-one form `T` modulo every
power of `p`. For odd `p`, `t ↦ 2nt + r` turns `N_T(p^K)` into the number of square roots of `Δ` mod
`p^K` (`rootCount_eq_sqrtCount`). This gives:

* the good factor again: `Δ` a unit has `1 + χ` roots at every level;
* the ramified base `(1 − X)(1 − p²X²)` at `p ∥ Δ`: `0` is the one root mod `p`, and there is none mod
  `p²` (`plSum_ramified`).

Script K5 checks the formula at `p = 2, 3, 5`, `Δ = 0` included. The link between local densities and
counts of solutions of congruences is Siegel's definition of a local density. Square-root counts of
discriminants are the classical way to count binary forms: the forms `(a, b, c)` of discriminant `D`
with first coefficient `a` correspond to the `b mod 2a` with `b² ≡ D mod 4a`. What is ours is the derivation from the cone: two substitutions on the Veronese
parametrisation, with no Gauss sums and no reduction theory.

### 2c. Kaufhold's polynomial and Cohen's local factor (proved)

For odd `p` and every `T` (`SingularSeries/KaufholdCohen.lean`, `kaufhold`). Write `T = p^α T₀` with `T₀`
primitive at `p`, and `Δ(T₀) = p^{2β}Δ₁` with `p² ∤ Δ₁`, `χ = (Δ₁/p)` (so `χ = 0` when `p ∣ Δ₁`). Then

  `(1 − χpX) L_p(T, X) = (1 − X)(1 − p²X²) F_{α, β+α}(X)`,   `F_{α,B} = Σ_{i ≤ α} (p²X)^i G_{B−i}`,

  `G₀ = 1`,  `G_{b+1} = 1 − χpX + p³X² G_b`,  so `G_b = Σ_{j ≤ b}(p³X²)^j − χpX Σ_{j < b}(p³X²)^j`
  (`kaufG_eq`).

At `X = p^{−k}` (`cohen_G`, `cohen_F`):

  `p^{(2k−3)b} G_b = σ_{2k−3}(p^b) − χp^{k−2}σ_{2k−3}(p^{b−1})`,
  `p^{(2k−3)B} F_{α,B} = Σ_{i ≤ α} p^{(k−1)i}[σ_{2k−3}(p^{B−i}) − χp^{k−2}σ_{2k−3}(p^{B−i−1})]`.

These are the `p`-parts of Cohen's `H(k − 1, N)` and of Maass's `Σ_{d ∣ (n, r, m)} d^{k−1}H(k − 1, N/d²)`.

The proof works entirely with the whole-cone sums `C_T(K) = Z(p^K, p^K)` and their series
`c_T = Σ C_T(K)X^K`, with `L_p = (1 − X)c_T`. Three steps:

1. **Content tower.** From `zSum_content`, `c_{pT} = Q + (p²X + p³X²)c_T`, with an extra
   `− p⁵X³c_{T'}` when `T = pT'`, and `Q = 1 − p²X²`. Take any chain `c_{b+1} = Q + p³X²c_b` with
   `c_{T₀} = c_β`. Then `c_{p^αT₀} = Σ_{i ≤ α}(p²X)^i c_{β+α−i}` (`content_tower`).
2. **Conductor chain.** The chain is the sublattice tower `T₁[g^b] = (1, p^b r, p^{2b}m₁)`
   (`cSer_chain_succ`, from M1).
3. **Base.** For `p ∤ n` the cone series depends only on `Δ` (`cSer_eq_of_disc`, from §2b). So `T₀`
   can be replaced by `T₁[g^β]`, where `T₁ = (1, r₀, n₀m₀ + (v² + v)Δ₁)` and `p^β = 2v + 1`. Here
   `T₁` has discriminant `Δ₁`. The swap `(n, r, m) ↦ (m, r, n)` exchanges `b` and `c` on the cone
   (`zSum_swap`) and covers `p ∤ m`. If `p` divides both `n` and `m`, then `p ∤ r`, so `β = 0` and the
   good base applies. The base is `(1 − χpX)c_{T₁} = Q`, using `χ² = 1` or `χ = 0` (`cSer_base`), and
   `(1 − χpX)c_b = Q·G_b` follows by induction (`chain_mul`).

**The links used.** The theorems are classical: Kaufhold (1959) for the polynomial, Cohen (1975) for
`H(k − 1, N)`, Maass (1972) for the divisor sum over the content. Our route reaches them through three
links:

* **Cohen's divisor sum `Σ_{d ∣ content}` is the content move.** It comes from Hensel's lemma in
  counting form on the Veronese cone (`zSum_content`), as a power series identity that closes on
  itself (`content_tower`). It is not assumed from Maass's lifting.
* **The conductor recursion inside `H(k − 1, N)` is the index-`p` sublattice tower** `T[g^b]` of the
  genus-one form, with one step per power of the conductor.
* **The base is the root count of the genus-one form.** The local factor depends only on `Δ` because
  it counts the square roots of `Δ` modulo `p^K` (§2b). That replaces the reduction theory of binary
  forms in the usual treatment.

Not covered: `p = 2`, where `t ↦ 2nt + r` is not invertible. The root-count formula itself holds at
`p = 2`, but the square-root counts differ. Script K3 checks the `p = 3, 5` statements against brute
force.

## 3. Higher class numbers

At a good prime,

  `1 + χpX = (1 − p²X²)/(1 − χpX)`,

so the singular series is, away from `2Δ`,

  `Σ_a S_T(a) a^{−s} = L(s − 1, χ_Δ) / (ζ(s) ζ(2s − 2))`.

There are three rungs of Dirichlet convolution:

* `μ`: Bell series `1 − X`, the genus-one rung, the same factor that gives Ramanujan's sums and
  `σ_{k−1}` for `E_k`.
* `χ_Δ · id`: Bell series `1/(1 − χpX)`, the class-number rung.
* `μ(√·)·id²` on squares: Bell series `1 − p²X²`, Siegel's `ζ(2s − 2)^{−1}`.

At `s = k`, the factor `L(k − 1, χ_D)` with `D` the fundamental discriminant of `Δ`
(`Δ = Df²`) is a **higher class number**. By the functional equation it equals
`L(2 − k, χ_D) = −B_{k−1, χ_D}/(k − 1)` up to explicit factors. Cohen's `H(k − 1, N)`, `N = −Δ`, is
`L(2 − k, χ_D)` times the divisor sum over the conductor that the bad primes supply. At the edge
`k = 2`, `L(1, χ_D) = πh(D)/√|D|` (for `D < −4`) is the class number itself.

Combined with the Garrett sum rule (`garrett_sum_rule`, S65 F4), Maass's formula gives
**Cohen's class number relations**:

  `Σ_r H(k − 1, 4n − r²) = 2ζ(3 − 2k)σ_{k−1}(n)/ζ(1 − k)`   (k = 4, 6, 8, 10),

with defect `−(25401600/15893)·τ(n)` at `k = 12`, from the single cusp form `Δ ⊗ Δ` in Garrett's
formula. The Kronecker–Hurwitz relation `Σ_r H(4n − r²) = 2σ(n) − Σ_{d∣n} min(d, n/d)` is the
`k = 2` shadow: the extra term is the non-holomorphic correction. (Script P4; Cohen 1975 for the
relations; here they are read as a consequence of the genus-two restriction to `ℍ × ℍ`.)

## 4. The genus tower at a prime

In degree `n` the singular series runs over `R ∈ Sym_n(ℚ)/Sym_n(ℤ)` with weight `ν(R)` (the product
of the denominators of the elementary divisors). Its part with `ν(R) = p` is `R = S/p` with `S`
symmetric of rank one mod `p`. Over a field these are `λvvᵗ`, the **Veronese image** of
`𝔽_p^× × ℙ^{n−1}(𝔽_p)`, and `tr(TS) = λT[v]`. So for every `n`, every `T` and every `p`:

  **`S^{(n)}_T(p) = p · #Q_T(𝔽_p) − #ℙ^{n−1}(𝔽_p)`**,   `Q_T = {T[v] = 0}`, the quadric of `T`.

This is one rule for the whole tower: the degree-`n` local factor at `p` counts points on the
`(n − 2)`-dimensional quadric of the degree-`n` form. With the classical point counts of a smooth
quadric (`#ℙ^{n−2}`, plus `χ p^{(n−2)/2}` when `n` is even):

| `n` | `S^{(n)}_T(p)` (`p ∤ det 2T`) | good local factor (Katsurada) |
|---|---|---|
| 1 | `p[p ∣ t] − 1 = c_p(t)` (Ramanujan) | `1 − X` (at `p ∤ t`) |
| 2 | `χ_{−det 2T}(p) p − 1` | `(1 − X)(1 − p²X²)/(1 − χpX)` |
| 3 | `−1` | `(1 − X)(1 − p²X²)` |
| 4 | `χ_{det 2T}(p) p² − 1` | `(1 − X)(1 − p²X²)(1 − p⁴X²)/(1 − χp²X)` |

**Proved in Lean** (`SingularSeries/GenusVeronese.lean`, 30 Nov 2026), for every `n` and every prime `p`:
symmetric rank one ⇔ `λvvᵗ` (`rank_eq_one_iff_of_isSymm`), fibres are `𝔽_p^×`-orbits
(`veronese_fibre`, `card_veronese_fibre`), and
`(p − 1)Σ_{rank one} e(⟨A, S⟩/p) = p·#{v ≠ 0 : Q_A(v) = 0} − (pⁿ − 1)` (`genus_prime_rule`).
For a diagonal form `Σ aᵢvᵢ²`, `p` odd, the Gauss-sum evaluation gives the table's closed form
`χ((−1)^{n/2}∏aᵢ)p^{n/2} − 1` / `−1` (`genus_prime_rule_diag`), and the genus-two `S_T(p)` is the
`n = 2` case on the nose (`plSum_eq_rankOne`). Script P3 checks `n = 2, 3, 4` against Katsurada
and genus three at `3²`. **Climbing the powers in degree `n` (proved in Lean, `SingularSeries/GenusClimb.lean`, 30 Nov 2026).** Put
`W_q(w) = Σ_{S ∈ Sym_n(ℤ/q)} w(ν(S/q)) e(⟨A, S⟩/q)` for any weight `w`, where `ν(S/q) = |S(ℤ/q)ⁿ|`.
The coefficient of `X^j` in the local Siegel series is `c_j = W_{p^j}([ν = p^j])`. At a good prime
(`p ∤ det(A + Aᵀ)`) the three moves of §2 work in `n` variables:

* **Hensel along a tangent** (`hensel_sum`). Let `S ≢ 0 (mod p)` at level `p^{r+1}` with `r ≥ 1`.
  Congruence by `g = 1 + p^r E_ik` is the translation `S ↦ S + p^r(E_ik S + S E_ki)`. It keeps `ν`
  (`imCard_congr`) and multiplies the character by `e((ÃS̄)_ik/p)`. Since `Ã` is invertible mod `p`,
  some entry of `ÃS̄` is nonzero, so each class mod `p` cancels.
* **One level down** (`sum_red_zero`). `S ≡ 0` is `pS'`, with `ν(pS'/p^{r+1}) = ν(S'/p^r)` and the
  same character.
* So **`W_{p^{r+1}} = W_{p^r}` for `r ≥ 1`, for every weight** (`siegelW_collapse`). Every power
  collapses to the prime (`siegelW_pow_eq_prime`), and there **`ν(S/p) = p^{rank S}`**
  (`imCard_eq_pow_rank`).

Consequences, for every `n` and every good `p`:

* `c_j` is the rank-`j` character sum over `Sym_n(𝔽_p)` (`siegelCoeff_eq_rankSum`).
* `c_j = 0` for `j > n` (`siegelCoeff_eq_zero_of_lt`).
* `1 + Σ_{j=1}^{n} c_j = 0`, so `b_p(T, X)` has the factor `1 − X` in every degree
  (`siegel_series_one`).
* `(p − 1)c_1 = p·#{v ≠ 0 : Q_A(v) = 0} − (pⁿ − 1)` (`siegelCoeff_one_rule`).

The whole climb in degree `n` is therefore a statement about `Sym_n(𝔽_p)` alone: a character sum
graded by rank. Script `siegel_degree_n_collapse.py` checks `W_{p²} = W_p` by brute force for
`n = 1, 2, 3` and sees it fail at bad primes. It also checks the rank sums against Katsurada's good
factor for `n ≤ 4`. In genus two this matches §2: the rank-two sum is `−χp = S_T(p²)`.

**The rank sums by hyperbolic planes (proved in Lean, `SingularSeries/GenusHyperbolic.lean` and
`SingularSeries/GenusNormalForm.lean`, 30 Nov 2026).** Collect the rank sums into one polynomial,

  `P_A(X) = Σ_{S ∈ Sym_n(𝔽_p)} e(⟨A, S⟩/p) X^{rank S}`,

so that at a good prime `P_A(X) = 1 + Σ_j c_j X^j` is the local Siegel series
(`siegel_poly_eq_rankPoly`). One step climbs every degree:

* **The hyperbolic step** (`rankPoly_hyp`). For `H = x₁x₂` and any `A'`, at every prime (`p = 2` and
  degenerate `A'` included),

    `P_{H ⊥ A'}(X) = (1 − X)(1 + pX) · P_{A'}(pX)`.

  Write `S = [[M, N], [Nᵀ, S']]` with `M` the `2 × 2` block. Fix `S'` and sum over the border `N`
  and over `M`.
  * If a row of `N` is not orthogonal to `ker S'`, a congruence by `[[1, P], [0, 1]]` with `S'Pᵀ = 0`
    shifts `M₀₁` and keeps the rank, so the sum over `M` cancels (`border_eq_zero`).
  * Otherwise `N = RS'`. A congruence clears the border, and the rank splits as
    `rank(M − RS'Rᵀ) + rank S'` (`rank_bord_clear`). The sum over `M` is then
    `(1 − X)(1 + pX) · X^{rank S'}` times a character of `N` (`border_of_range`, with the plane's own
    sum `hypBase_eq`).
  * That character sums to `|im S'| = p^{rank S'}` over the border (`border_sum`).

  So each `S'` is weighted by `(pX)^{rank S'}`. This is the same scaling by `p` per rung as in §2.
* **Climbing** (`rankPoly_stack`). Iterating the step over `w` planes gives

    `P_{H^w ⊥ A₀}(X) = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X) · P_{A₀}(p^w X)`.

  The kernel contributes `1`, `1 − Y` or `(1 − Y)(1 − pY)` (no kernel, a line, an anisotropic plane:
  `rankPoly_empty`, `rankPoly_dim_one`, `rankPoly_aniso`, the last two from `siegelCoeff_one_rule`).
* **Every good form is such a stack** (`rankPoly_normal`).
  * `P_A` depends only on the quadratic form `Q_A`, at `p = 2` too (`rankPoly_congr_quadF`). This is
    because symmetric matrices are spanned by the `vvᵀ`.
  * `P_A` is unchanged by a change of basis (`rankPoly_congr_mat`).
  * In three or more variables `Q_A` has a nonzero zero (`exists_isotropic`, from Mathlib's
    Chevalley–Warning `char_dvd_card_solutions`).
  * A nonzero zero `v` of a nondegenerate form has a partner `u'` with `Q(u') = 0` and
    `B(v, u') = 1`. The pair splits off a plane, and the orthogonal complement is again
    nondegenerate (`split_hyperbolic`).

  Induction on `n` then gives `w`, and `a ≤ 2` with `2w + a = n`, for every nondegenerate form at
  every prime.

At every good prime, for every `A`, this gives Katsurada's good factor:

* `n = 2k + 1`: `1 + Σ c_j X^j = (1 − X) Π_{i=1}^{k} (1 − p^{2i} X²)` (`siegel_poly_odd`);
* `n = 2k + 2`: `1 + Σ c_j X^j = (1 − X)(1 + ε p^{k+1} X) Π_{i=1}^{k} (1 − p^{2i} X²)` with `ε = ±1`
  (`siegel_poly_even`). `ε = +1` when the form splits completely.

**`ε` is the character of the discriminant (proved, odd `p`).** Put
`disc A = (−1)^{⌊n/2⌋} det(A + Aᵀ)` (`discF`, `SingularSeries/GenusDiscriminant.lean`). The matrix `A + Aᵀ` is
fixed by `Q_A` at every prime (`symm_eq_of_quadF`), and each hyperbolic plane split off multiplies
`disc` by a nonzero square: `det(A_W + A_Wᵀ)` picks up `−c²` (`discF_split`). An anisotropic plane has
a non-square discriminant: if `b² − 4ac = s²`, the form vanishes at `(s − b, 2a)`
(`not_isSquare_discF_aniso`). So the anisotropic kernel of an even-rank form is a plane exactly when
`disc` is a non-square, and

  `1 + Σ c_j X^j = (1 − X)(1 + (((−1)^{k+1} det(A + Aᵀ))/p) p^{k+1}X) Π_{i=1}^{k}(1 − p^{2i}X²)`

(`siegel_poly_even_legendre`, `n = 2k + 2`, `p` odd). Reading off `c₁` through the Veronese rule gives
the number of zeros of `Q_A` with no Gauss sum (`quadric_count_odd`, `quadric_count_even`,
`quadric_count_legendre`):

* `n = 2k + 1`: `#{v ≠ 0 : Q_A(v) = 0} = p^{2k} − 1`;
* `n = 2k + 2`: `#{v ≠ 0 : Q_A(v) = 0} = p^{2k+1} − 1 + ε(p − 1)p^k`.

This is the classical count of points on a nonsingular quadric (Weil's Gauss-sum count; Lidl–
Niederreiter, *Finite Fields*, §6.2). Here it comes the other way round, from the rank-graded climb: the
Siegel series is computed first, by border sums, and the point count is its linear coefficient. At
`p = 2` the polynomial identity holds with `ε = ±1` (`siegel_poly_even`), and script R5 checks that
`ε` is the Kronecker symbol `(D/2)` there; the Arf-invariant argument is not in Lean.

This is the classical route to local densities: Witt's decomposition into hyperbolic planes and an
anisotropic kernel (Siegel; see Kitaoka, *Arithmetic of Quadratic Forms*, on local densities). Katsurada (1999)
gives the explicit polynomial in every degree. What is ours is the argument for the step, a border
sum on `Sym_n(𝔽_p)` with no Gauss sums, and its formalisation. The step is uniform in `p`, and the
factor `(1 + pX)` is the same rung as the `p`-scaling of §2.

Script `siegel_rank_sum_closed_form.py` checks four things:

* R1: the border sum at `p = 2, 3, 5`;
* R2: the step for random `A'`, degenerate ones included;
* R3: the isotropic expansion `P_A = Σ_{U totally singular} p^{d(d+1)/2} X^d Π_{i<n−d} (1 − p^i X)`;
* R4: the closed form against Katsurada for `n ≤ 4`.

Not yet in Lean: the isotropic expansion R3, and `ε` at `p = 2`.

The pattern of rungs is:

* **odd `n`.** No character. The tower adds the factor `ζ(2s − n + 1)^{−1}`.
* **even `n`.** A new character `χ_T` with discriminant `(−1)^{n/2}det 2T`. Its `L(s − n/2, χ_T)`
  is the higher class number of the even-rank form `T`.

Genus two is the first even rung. The binary quadratic forms there are the source of the ordinary
class numbers.

## 5. Faithfulness: what the coefficient sees

The map `T ↦ S_T` is not faithful on classes. At good primes it sees only `χ_Δ`, and at bad primes
the content and the conductor: it sees the **genus** of `T`, never its class. Siegel's theorem says
the same thing from the other side: the Eisenstein series is the weighted average of theta series
over a genus.

* **E₈, weight 4 (Siegel–Weil; script P5).** `x² + 5y²` and `2x² + 2xy + 3y²` are the two classes of
  discriminant `−20`. `E₈` represents each of them `1814400` times, which is `A_4(T)`. A one-class
  genus cannot see the difference.
* **`E₈ ⊕ E₈` and `D₁₆⁺`, weight 8 (P5).** These are two classes in one genus. Their genus-two
  theta coefficients agree, and both equal `A_8(T)`. The theta series of these two lattices agree
  in genera 1, 2 and 3 and first differ in genus 4, by a multiple of Schottky's `J` (Igusa 1981;
  S44's Schottky form).

So the tower separates lattice classes only from genus four up, and the separating part is the cusp
part (Siegel cusp forms), not the Eisenstein part. The Eisenstein part is the faithful image of the
*genus* (the local data at every prime). The cusp part carries the classes; at weight 12 in genus
one it is `τ(n)`, the defect in Cohen's relation in §3.

## 6. Toward the four curves

At the CM point the binary form is the norm form of `ℤ[i]`, `T = (1, 0, 1)`, with `Δ = −4`. Its
singular series is `L(s − 1, χ₋₄)/(ζ(s)ζ(2s − 2))` (at odd primes; times the factor at 2).

The character `χ₋₄` is the one by which Frobenius acts on the fourth curve `Γ_i` of
`NS(E_i × E_i)`. S62's `GaloisTate` has Frobenius on `NS` as `diag(χ₋₄(p), 1, 1, 1)`. The same
`L(s − 1, χ₋₄)` is the Néron–Severi factor of S62's central `L(H²(E_i × E_i), s)`.

We record this as the starting point for the monodromy phase, not as a theorem: the genus-two
Fourier coefficient at the norm form of the CM lattice carries exactly the quadratic character by
which Galois moves the graph of complex multiplication (`Γ_i ↔ Γ_{−i}`), while `E × 0`, `0 × E` and
`Δ` carry the trivial character.

## 7. Next

* **(a) Genus-`n` Veronese, prime powers and the closed form in Lean.** Done 30 Nov 2026
  (`SingularSeries/GenusVeronese.lean`, `SingularSeries/GenusClimb.lean`, `SingularSeries/GenusHyperbolic.lean`,
  `SingularSeries/GenusNormalForm.lean`). Proved:
  * `ν(S/p) = p^{rank S}`;
  * every power collapses to the prime at good `p`;
  * `c_j` is the rank-`j` sum;
  * the hyperbolic step and the normal form;
  * hence Katsurada's good factor for every `A` at every good prime, in every degree (§4).

  `ε = ((−1)^{n/2} det(A + Aᵀ) / p)` and the quadric counts done 30 Nov 2026 for odd `p`
  (`SingularSeries/GenusDiscriminant.lean`).
* **(b) Bad primes.** Two lattice moves give Kaufhold's `F_p`, and with it Cohen's full
  `H(k − 1, N)` (§2a). Both moves are in Lean (`SingularSeries/PluckerSublattice.lean`,
  `SingularSeries/PluckerContent.lean`). So are the root-count formula and the ramified base
  (`SingularSeries/PluckerRootCount.lean`, §2b). Kaufhold's polynomial and Cohen's local factor for every `T` at
  odd `p` done 30 Nov 2026 (`SingularSeries/KaufholdCohen.lean`, §2c). Open: `p = 2`.
* **(c) F5–F6 and W1.** The analytic assembly and Siegel–Weil at weight 4.
* **(d) Monodromy.** The four curves through §6.

For the Hodge-side programme that comes out of this, see an unpublished working note.
