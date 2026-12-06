# S47 progress: cycles, the walls of the frontier in our framework, and the 691 thread

Status before it: an unpublished working note. Begun 26 Nov 2026 at the author's direction: to start with the cycles, and
to follow the plan with full confidence until a change of course is needed or a new construction or link is conceived.

**Grading tags.**
- `[Lean]`: proved in Lean, no `sorry`.
- `[script]`: asserted by a script that has been run.
- `[source, P]`: the paper's own text was read; `[source, S]`: a later source states it.
- `[memory]`: not yet checked.
- `[hand]`: computed by hand here, to be asserted.

Unrefereed claims are cited as "claimed".

**Facts carried forward.**
- **Four curves give everything** (S43): `E × 0`, `0 × E`, `Δ`, `Γ_i` span the Hodge classes of `E_i × E_i` over `ℤ`.
- **The split** (S44–S46): theta sees the diagonal blocks; Hodge classes of a product live in the cross terms `Hom`.
- **The boundary** (S46): Φ, cusp forms, `J` born at 4, the minimal class, `M(K₅)`.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib, TauCeti, corpus) | done 26 Nov 2026 | see git log |
| 0(b) | Sources (eleven items, from Lefschetz/Hodge groups to Katsurada–Mizumoto), graded in `docs/batches/S47-sources.md`; six corrections recorded | done 26 Nov 2026 | see git log |
| 1 | The landscape: `τ`, `σ`, `Δ`, `φ`, `η` and 691 (`scripts/numerics/landscape_tau.py`, all fifteen congruences of the sources table to `n ≤ 600`); Lean: **every even unimodular lattice of rank 24 forces `τ ≡ σ₁₁ mod 691`**, every non-zero Leech shell is divisible by `65520`, `τ(n) ≤ σ₁₁(n)` (`Schottky/LatticeCongruence24.lean`); **`η(z)^a η(Nz)^a ≡ Δ mod N`** for `(N + 1) ∣ 24`, so `τ(p) ≡ a_p(11a) mod 11` | done 26 Nov 2026 | see git log |
| 2 | Hodge classes of a complex torus in every dimension, as the fixed points of the Deligne circle; cup products; complex lines and subtori are Hodge; the four curves as instances (`HodgeStructures/DeligneCircle.lean`) | done 26 Nov 2026 | see git log |
| 3(a) | Classes of abelian subvarieties: images, graphs, Pontryagin products; **`AbCycles ⊆ Hodge`**; the axis curves of `E_i^g` (`CyclesOnTori/Subvarieties.lean`) | done 26 Nov 2026 | see git log |
| 3(b) | The minimal class in homology: **`γ^{g−1} = (g−1)!·[Θ]`** for the axis-curve sum `γ`, `γ^g = g!·[E^g]`, all `e_m(ν)` Hodge (`CyclesOnTori/MinimalClassHomology.lean`); closes S46's `[hand]` identification | done 26 Nov 2026 | see git log |
| 4 | Divisors: in degree 2 circle-invariance = the Riemann condition `E(Jx, Jy) = E(x, y)`; the divisor (Lefschetz) algebra; the product polarisation of `E_i^g` (`CyclesOnTori/Divisors.lean`); ledger entries L1, L2 | done 26 Nov 2026 | see git log |
| 5(a) | Lefschetz group against Hodge group on nine test-beds, exact (`scripts/numerics/lefschetz_hodge.py`): divisor algebra = Lefschetz invariants everywhere; **on these test-beds the exceptional classes are the Weil classes**, 2 in `H⁴` of the Weil fourfold and 2 in `H⁶` of the Weil sixfold; ledger L3 | done 26 Nov 2026 | see git log |
| 5(b) | Lean: **a `K`-linear map of `K`-trace zero kills the `K`-determinant**; every member of the family has `K`-trace `i(p − q)`; **the Weil classes are fixed by stage 2's Deligne circle on every member iff the signature is `(p, p)`** (`WeilClasses/Family.lean`) | done 26 Nov 2026 | see git log |
| 6 | Degenerations of cycles: **the monodromy `1 + N` (`N² = 0`) fixes the class of a subtorus `W` iff `N(W) ⊆ W`**, in every dimension; `W₀ ⊆ W₁`, `N : Gr₂ ≅ Gr₀`; S46 6(a)'s two pinches as theorems (blocks survive both, `Δ` survives the simultaneous pinch only, `Γ_i` neither, `θ` both) (`CyclesOnTori/Degenerations.lean`); ledger L4 | done 26 Nov 2026 | see git log |
| 7 | Torsion, isogenies and Tamagawa numbers. (a, b, d, e): 11a1's 5-torsion seen three ways (the point `(5, 5)`, `a_p ≡ 1 + p mod 5` with `E[5] ≅ ℤ/5 ⊕ μ_5`, the node at 11 carrying `Φ₁₁ = ℤ/5`, `c₁₁ = 5`), the Tate monodromy on `(ℤ/n)²`, Ogg's eta quotient (`scripts/numerics/torsion_tamagawa.py`); Lean: **`Γ_φ · Γ_ψ = deg(φ − ψ)`** on `E × E`, `Δ · Γ_φ = deg(1 − φ)`, the four curves' Gram, **the Hodge index theorem on the graphs** (`CyclesOnTori/Intersections.lean`); ledger L5. (c): **the projection formula** `f_*x · f_*y = deg f · (x · y)`, and **`T(E_i × E_{Ni}) = T(E_i × E_i)(N)` read through the degree-`N` isogeny**, so S43's gap is `64 = 4 · 4²` (`CyclesOnTori/Isogenies.lean`, `scripts/numerics/isogeny_classes.py`) | done 26 Nov 2026 | see git log |
| 8 | The frontier atlas. (a): exceptional classes by dimension and who made them algebraic (Moonen–Zarhin, Markman, Mostaed; the Hexagon claims flagged as claims); **the first open case is stage 5(a)'s Weil sixfold with one polarisation weight changed from 1 to 3**: same Hodge numbers, same Weil plane, same CM point `E_i⁶`, but `det h = −3` is non-split and the Witt index drops from 3 to 2 (`scripts/numerics/frontier_atlas.py`); Lean: **a prime `p ≡ 3 mod 4` is not a sum of two rational squares**, so `[−p]` is non-split for `ℚ(i)`; `[−2]` is non-split for `ℚ(√−3)`; the discriminant is a class mod norms (`WeilClasses/Discriminant.lean`); ledger L6. (b): **the Fermat sixfold `X^6_{44}`, exhaustively**: of its 822,935,947 Hodge characters, the ones no known construction reaches are exactly the 20 Galois conjugates of `ξ₄₄ ⊔ (22)`, i.e. `20 · 8! = 806400` characters; the surface and fourfold of degree 44 are fully reached (`scripts/numerics/fermat_sixfold_44.py`); Lean: that character is Hodge under all 20 units, its only Hodge sub-tuples are `ξ₄₄` and `(22)`, its orbit has 20 members (`FermatVarieties/Sixfold44.lean`); ledger L7. (c): **the integral wall**: on `E_i⁴` the 16 curves and their Pontryagin products span the integral Hodge lattice in every degree (ranks 16, 36, 16, 1, elementary divisors 1); on a very general ppav the integral Hodge lattice is `ℤθ^c/c!` and `θ` with the subtori reaches index `c!`; the closure from the curve class reaches everything iff `g ≤ 3`, from twice it (Pryms) index 2 iff `g ≤ 5`; with the claimed lower bound, **the index is exactly 2 for `g = 4, 5`** (`scripts/numerics/integral_wall.py`); Lean: **divided powers `e_a e_b = C(a+b, a) e_{a+b}`**, the closure `gcd(c!, m^k k!)` (`CyclesOnTori/DividedPowers.lean`); ledger L2 extended | 8(a), 8(b), 8(c) done 26 Nov 2026 | see git log |
| 9 | The Schottky and `τ` thread. (a): **"up to 3" as "no cusp forms of weight 8"**: if `S₈ = 0` in degrees `2, …, g` then `J⁽ᵍ⁾ = 0`, by induction on the degree through `isCusp_schottky_iff`; with the named dimension facts `S₈(Γ₂) = S₈(Γ₃) = 0` (Igusa), `J⁽²⁾ = J⁽³⁾ = 0` and `J⁽⁴⁾` is a cusp form; where `J` is born there is a non-zero cusp form of weight 8 (`Schottky/NoCuspForms.lean`); ledger L8. (b): **all six of `J`'s coefficient ratios `1, −1, 2, 6, −12, 40` from `Δ`**: Kohnen's formula `a(T) = Σ_{a∣f_T} a⁵ φ(a; T) c(D_T/a²)` with the weight-13/2 plus-space form `g = q − 56q⁴ + 120q⁵ − ⋯` (Shimura relations with `τ` checked) and `φ` computed from its definition gives `−120 × (1, −1, 2, 6, −12, 40)`; e.g. `a(D₄) = τ(2) − 3·2⁵` (`scripts/numerics/ikeda_ratios.py`). (c): **the 691 congruence `691E₈^{(4)} ≡ −405J` is Ramanujan's, lifted**: Kohnen's Thm 21 with the same `φ` and Cohen's `H(6, ·)` reproduces S46's six Eisenstein coefficients; `H_{13/2} = ζ(−11)·E₆(4z)θ − (3/65)g`, so `H(6, N) ≡ −c(N)/252 mod 691`; the lift splits `E₈^{(4)} = θ_{E₈⊕E₈} − (405/691)J`, the same `405/691` as S46's mass weight (`scripts/numerics/eisenstein_691.py`) | 9(a), 9(b), 9(c) done 26 Nov 2026 | see git log |
| 10 | The limits ledger and the package. (a): **`docs/batches/S47-limits.md`**, the seven walls W1–W7 (non-linear cycles; exceptional classes; families; integrality and torsion; the open region; the missing cycle class map from Chow groups; the modular side and 691), each with what we express (Lean names checked), where it stops and what a new construction must supply; the S48 pointer; the five leads; "up to 3 / at 4" and the four curves and the split as found. (b): HODGE-STATUS §3–§6 (S47 rows in §3; gaps after S47 in §4; walls with S47's map in §5; proposals E–H in §6), DICTIONARY §10 (sixteen terms), outlines checked (one per S47 Lean file, and 9(c)), `lake build` passes (only the Palomar `Challenge.lean` files carry `sorry`), ROADMAP row S47 done | done 26 Nov 2026 | see git log |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| **The 691 congruence in degree 4 from Ramanujan's**: Cohen's `H(6, N)` from generalised Bernoulli numbers (`H(6, 0) = ζ(−11) = 691/32760`, Hecke eigenvalues `1 + p¹¹`); **`H_{13/2} = (691/32760)·E₆(4z)θ − (3/65)·g`** to `q⁴⁰⁰`; Kohnen's Thm 21 checked in degree 2 (`θ_{E₈}`, `θ_{E₈⊕E₈}`) and degree 4 (S46's six `a_E`), factor `2ⁿ`; `H(6, N) ≡ −c(N)/252 mod 691`; **`θ_{E₈⊕E₈}(T) = −11520·L_e(T)`** and **`E₈^{(4)} = θ_{E₈⊕E₈} − (405/691)J`** from the lift side | `run` (asserts A–F) | `scripts/numerics/eisenstein_691.py` | `[script]` (Thm 21, Cohen, dimensions `[source]`) |
| **`J`'s Fourier coefficients from `Δ` (Ikeda, Kohnen)**: the plus-space form `g = [E₄(4z), θ]₁` of weight 13/2 (`q − 56q⁴ + 120q⁵ − 240q⁸ + 9q⁹ + 1440q¹² − ⋯`), plus space and Shimura relations with `τ(p)`, `p ≤ 7`; `det G = 4, 5, 8, 9, 12, 16`; Kohnen's `φ(a; T)` from its definition (`s_p`, `λ_p`, `ρ_T`, overlattices); **`a(T) = −120 × (1, −1, 2, 6, −12, 40)` at `D₄, A₄, A₃+A₁, 2A₂, A₂+2A₁, 4A₁`** | `run` (asserts A–F) | `scripts/numerics/ikeda_ratios.py` | `[script]` (formula `[source, P]`) |
| **"Up to 3" as "no cusp forms of weight 8"**: the degree types `Deg m` (degree `m + 1`); `NoCuspForms n k` (`S_k(Γ_n) = 0`); **`S₈ = 0` in degrees `2, …, g` ⟹ `J⁽ᵍ⁾ = 0`**; `J⁽²⁾ = 0`, `J⁽³⁾ = 0` from the dimension facts; **`J⁽⁴⁾` is a cusp form** from them (replacing S44's degree-3 theta identity); **where `J` is born, `S₈ ≠ 0`** | `Deg`, `instFintypeDeg`, `instDecidableEqDeg`, `NoCuspForms`, `schottky_deg_eq_zero`, `schottky_two_eq_zero`, `schottky_three_eq_zero`, `isCusp_schottky_four_of_noCusp`, `isCusp_schottky_birth`, `not_noCuspForms_of_birth`, `not_noCuspForms_four` | `tau-track/TauTrack/Schottky/NoCuspForms.lean` | `[Lean]` (dimension facts named, `[source, S]`) |
| **Divided powers of the curve class**: for commuting square-zero `x_i` over any commutative ring, **`e_a(x)·e_b(x) = C(a+b, a)·e_{a+b}(x)`**; the same for the axis classes of `E_i^g`; `(m·γ)^k = m^k k!·e_k`; Bézout in a subgroup; **`curve_closure`: `m·γ, c!·e_k ∈ S` (`S` closed under the Pontryagin product) `⟹ gcd(c!, m^k k!)·e_k ∈ S`**; the gcd is 1 for `m = 1`, `g ≤ 3`, and 2 for `m = 2`, `g = 4, 5`; it is 2 at `g = 4`, `m = 1`, `k = 2` and 6 at `g = 6`, `m = 2`, `k = 3` | `esymmF_mul_esymmF`, `esymmClass_mul`, `natCast_mul_sum_pow`, `gcd_mul_mem`, `pow_succ_mem`, `curve_closure`, `gcd_sub_factorial_factorial_eq_one`, `gcd_two_factorial_two_factorial_eq_two`, `gcd_sub_factorial_two_pow_mul_factorial_eq_two`, `gcd_three_factorial_eight_mul_three_factorial_eq_six` | `tau-track/TauTrack/CyclesOnTori/DividedPowers.lean` | `[Lean]` |
| **The integral wall**: on `E_i⁴` the 16 curves and their products span the integral Hodge lattice in every degree (ranks 16, 36, 16, 1; elementary divisors 1); a generic product of four elliptic curves: coordinate subtori, saturated; very general ppav: `sp_{2g}`-invariants `ℚγ^d` (`g ≤ 4`), coefficients of `γ^d` all `±d!` (`g ≤ 8`), so the integral Hodge lattice is `ℤγ^d/d!`; the closure under both products from `θ` (index `c!`), from `γ` (all 1 iff `g ≤ 3`), from `2γ` (all `≤ 2` iff `g ≤ 5`); dimension counts of `M_g`, `R_{g+1}`, `A_g`; the wall-height table | `run` (asserts A–F) | `scripts/numerics/integral_wall.py` | `[script]` |
| **The open character of `X^6_{44}`**: `χ = (8, 11, 15, 19, 27, 31, 43, 22)` is a character; **Shioda's criterion: level 4 under every unit of `ℤ/44`**; **its only proper Hodge sub-tuples are `ξ₄₄` and `ε = (22)`** (the class is the join `ξ₄₄ ∗ ε`); no unit `t ≠ 1` stabilises `ξ₄₄`, so its Galois orbit has 20 members | `chi44`, `chi44_mem`, `chi44_hodge`, `IsHodgeSub44`, `chi44_hodge_subtuples`, `xi44_stabiliser` | `tau-track/TauTrack/FermatVarieties/Sixfold44.lean` | `[Lean]` (`decide`) |
| **The Fermat sixfold `X^6_{44}`, exhaustively**: Hodge tuples of degree 44 by length 1–8 (`1, 22, 42, 293, 743, 3164, 8814, 29610`); atoms (`1, 21, 20, 20, 30, 50, 100, 220`); the atoms that are not quasi-decomposable: the 20 standard `(i, i + 22, −2i)` and the 20 conjugates of `ξ₄₄`; **unreached characters of `X^6_{44}` = the 20 multisets `tξ₄₄ ⊔ (22)`**, 806400 of 822,935,947 Hodge characters; lengths 4 and 6 all reached; `dim H⁶_prim = 265640915401`; MMRV's set `Q` | `run` (asserts A–G) | `scripts/numerics/fermat_sixfold_44.py` | `[script]` |
| **The discriminant of a Weil sixfold**: rational solutions clear to integral ones; **a prime `p ≡ 3 mod 4` is not a sum of two rational squares** (descent through `ZMod p`); split for `ℚ(i)` ⇔ `−det h` is a sum of two rational squares; **stage 5(a)'s sixfold (`det −1`) and `w = (2,1,…,1)` (`det −2`) are split, `w = (1,1,3,1,1,1)` (`det −3`) is not**; **`2` is not a norm from `ℚ(√−3)`**; `det(P* H P) = N(det P) · det H` | `exists_int_of_rat`, `int_sum_two_sq_eq_prime_mul_sq`, `not_sum_two_rat_sq_of_prime`, `IsSplitSixfold`, `isSplitSixfold_one`, `isSplitSixfold_two`, `not_isSplitSixfold_of_prime`, `not_isSplitSixfold_three`, `det_weilOne`, `det_weilTwo`, `det_weilThree`, `weilSixfold_split_nonsplit`, `int_sq_add_three_sq_eq_two_mul_sq`, `not_norm_sqrtNegThree_two`, `det_conjTranspose_mul_mul` | `tau-track/TauTrack/WeilClasses/Discriminant.lean` | `[Lean]` |
| **The frontier atlas and the first open case**: the atlas by dimension (printed, graded); three Weil sixfolds in stage 5(a)'s coordinates (`w = (1,…,1)`, `(2,1,…,1)`, `(1,1,3,1,1,1)`): `dim u(h) = 36`, `su(h) = 35`, `E_i⁶` on all three, family of complex dimension 9, **identical Hodge `(1,1,1,3,1,1,1)` and Lefschetz `(1,…,1)` dimensions and the same Weil plane**; discriminant invariance; **Witt index 3, 3, 2** by gluing slot pairs with graphs of `φ ∈ ℚ(i)`; discriminant classes for `ℚ(i)`, `ℚ(√−3)`, `d ≤ 30` (Hilbert symbols = box search = integral norms), first non-split `[−3]`, `[−2]`; at `E_i⁶`, `w = −(w₀∧w₃)(w₁∧w₄)(w₂∧w₅)`, cross-term divisors | `run` (asserts B–G) | `scripts/numerics/frontier_atlas.py` | `[script]` |
| **The projection formula and the isogeny `E_i × E_{Ni} → E_i × E_i`**: `Λ(g)ω = det g · ω`; `Λ⁴ℝ⁴ = ℝω`, so two degree-2 classes have an intersection number; **`f_*x · f_*y = deg f · (x · y)`**; `deg = N`; `f_*[E × 0] = [E × 0]`, `f_*[0 × E_{Ni}] = N[0 × E_i]`; `f_*t_k(A) = N t_k(B)`; **`T(A)` has Gram `diag(2N, 2N)`, derived from `diag(2, 2)` and the degree** | `map_omegaC`, `exteriorPower_four_le`, `exists_mul_eq_smul_omegaC`, `map_mul_map_of_mul_eq`, `ι_mul_ι_mem`, `isogN`, `isogN_apply`, `det_isogN`, `isogN_e4`, `isogN_e₁`–`isogN_e₄`, `map_isogN_blockClass`, `map_isogN_vertClass`, `transOne`, `transTwo`, `transOne_mem`, `transTwo_mem`, `map_isogN_transOne`, `map_isogN_transTwo`, `e₃₄_mul_e₁₂`, `e₁₂_mul_e₃₄`, `e₁₄_mul_e₂₃`, `e₂₃_mul_e₁₄`, `ι_mul_ι_mul_ι_mul_ι_eq_zero`, `transOne_one_sq`, `transTwo_one_sq`, `transOne_one_mul_transTwo_one`, `pairing_of_isogN`, `transOne_sq`, `transTwo_sq`, `transOne_mul_transTwo`, `eight_mul_eight_eq_sixty_four` | `tau-track/TauTrack/CyclesOnTori/Isogenies.lean` | `[Lean]` |
| **Isogenies on integral classes**, `N = 1..8`: `NS(A) ≅ U ⊕ ⟨−2N⟩²`, `T(A) ≅ diag(2N, 2N)`, `[Λ² : NS ⊕ T] = 4N²` (S43 recomputed); `f_*f^* = f^*f_* = N`; **`f^*T(B) = T(A)`**, `f_*T(A) = N·T(B)`, `[NS(A) : f^*NS(B)] = N`, `[NS(B) : f_*NS(A)] = N³`; ten curves: `deg(f|C) ∣ N`, `f_*[C_A] = deg·[C_B]`, `f^*[C_B] = (N/deg)·[C_A]`; contrasts `[1+i] × 1`, `[2]` (index 2, 16); Hodge classes of `T ⊗ T` of index `n² = |A_T|` | asserts 1–6 | `scripts/numerics/isogeny_classes.py` | `[script]` |
| **Intersection numbers as wedges on `E × E`**: `f v = det_b(v) · f(b)` for top-degree alternating maps with values anywhere; `Λ⁴ℝ⁴ = ℝω` with `ω = e₁ ∧ e₃ ∧ e₂ ∧ e₄ ≠ 0`; the graphs `Γ_{a+bi}` are Hodge; **`Γ_φ · Γ_ψ = |φ − ψ|²`**, `(0 × E) · Γ_φ = 1`, `(E × 0) · Γ_φ = deg φ`, **`Δ · Γ_φ = 1 − tr φ + deg φ = deg(1 − φ)`**, `Δ · Γ_i = 2`; the four curves' Gram `[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]`; **`D_φ = Γ_φ − (E × 0) − deg φ · (0 × E)` is orthogonal to both factors, `D_φ · D_ψ = −2 Re(φψ̄)`, `D_φ² ≤ 0`** (the Hodge index theorem on the graphs) | `alternatingMap_eq_basis_det_smul`, `complexOrder`, `basisC`, `basisC_apply`, `basisC_repr`, `omegaC`, `omegaC_eq`, `omegaC_ne_zero`, `smul_omegaC_injective`, `ιMulti_four_eq_det_smul`, `ιMulti_two_mul`, `basisC_det_apply`, `endoGraph`, `vertClass`, `endoGraph_zero`, `endoGraph_one`, `endoGraph_i`, `vertClass_eq`, `endoGraph_mem`, `endoGraph_mul_endoGraph`, `vertClass_mul_endoGraph`, `endoGraph_mul_vertClass`, `vertClass_mul_self`, `endoGraph_mul_self`, `blockClass_mul_endoGraph`, `diag_mul_endoGraph`, `diag_mul_graph_i`, `fourCurves_gram`, `reducedClass`, `blockClass_mul_reduced`, `vertClass_mul_reduced`, `reduced_mul_reduced`, `reduced_mul_self` | `tau-track/TauTrack/CyclesOnTori/Intersections.lean` | `[Lean]` |
| **Torsion, the Tate curve, Tamagawa numbers**: 11a1's invariants, `P = (5, 5)` of order 5 (exact over `ℚ`); `a_p` = coefficients of `η(z)²η(11z)²`; `5 ∣ #E(𝔽_p)`, gcd 5; injective reduction of torsion; `E(𝔽_p)[5]` of order 25 iff `p ≡ 1 mod 5`; Tate monodromy on `(ℤ/n)²` (fixed `μ_n`); Mazur's `num((N − 1)/12)` = Ogg's eta-quotient order; `Γ_φ · Γ_ψ = |φ − ψ|²`, Gram det `−4` and `U ⊕ ⟨−2⟩ ⊕ ⟨−2⟩`; `#E_i(𝔽_p) = Δ · Γ_π`; Hasse as Hodge index (`a_p² − 4p < 0`); at 11: the node `(5, 5)`, split, all torsion on the node, `c₁₁ = 5` | asserts (a), (b), (d), (e) | `scripts/numerics/torsion_tamagawa.py` | `[script]`, `p < 500` (also `1500`) |
| The weight filtration of `N` with `N² = 0` (`W₀ = Im N ⊆ W₁ = ker N`, `N : Gr₂ ≅ Gr₀`, `T = 1 + N` invertible); wedges of independent vectors are non-zero; `v ∧ ω = 0 ⇒ v ∈ span`; **`f(g ∘ v) = det g · f(v)`** for top-degree alternating maps with values anywhere; `det(1 + M) = 1` for `M² = 0`; **the monodromy fixes `w₁ ∧ ⋯ ∧ w_k` (independent `w`) iff `N(span w) ⊆ span w`**; the pinches `pinchA` (`N e₄ = e₂`), `pinchB` (`N e₃ = e₁`, `N e₄ = e₂`) on `E_i × E_i`: blocks fixed by both, `Δ` by `pinchB` only, `Γ_i` by neither, `θ` by both | `range_le_ker`, `grEquiv`, `one_add_mul_one_sub`, `ιMulti_ne_zero_of_linearIndependent`, `mem_span_of_ι_mul_ιMulti_eq_zero`, `ι_mul_ιMulti_self`, `alternatingMap_comp_eq_det_smul`, `det_one_add_of_sq_eq_zero`, `map_ιMulti_of_mapsTo`, `mapsTo_of_map_ιMulti`, `map_ιMulti_eq_iff`, `pinchA`, `pinchB`, `pinchA_sq`, `pinchB_sq`, `ιMulti_two`, `linearIndependent_pair_of_coords`, `not_mem_span_pair_of_coords`, `e₂_not_mem_span_graph`, `pinchA_blocks`, `pinchA_graphs`, `pinchB_blocks_diag`, `pinchB_graph`, `theta_fixed` | `tau-track/TauTrack/CyclesOnTori/Degenerations.lean` | `[Lean]` |
| **An even unimodular lattice of rank 24 forces `τ(n) ≡ σ₁₁(n) (mod 691)`**, whatever its number of roots; `r_L(2n) ≡ r_L(2)·τ(n) (mod 65520)`; the Leech instance; **every non-zero Leech shell has size divisible by `65520`**; `τ(n) ≤ σ₁₁(n)` | `int_identity`, `modEq_691_of_eq`, `modEq_65520_of_eq`, `representationNumber_eq_of_lattice`, `ramanujanTau_modEq_of_lattice`, `representationNumber_modEq_of_lattice`, `leech_shell_mul_691`, `ramanujanTau_modEq_of_leech`, `dvd_representationNumber_leech`, `ramanujanTau_le_sigma` | `tau-track/TauTrack/Schottky/LatticeCongruence24.lean` | `[Lean]` |
| **The landscape**: `η` as the exponential of the `σ₁` series; `E₄² = E₈`, `E₄³ − E₆² = 1728Δ`, Ramanujan's convolution formula; the fifteen congruences of `S47-sources.md` item 7 and Wilton's mod-23 rule; partitions; Eisenstein shapes; the Dirichlet ring; `B₁₂` and C2's six moduli; 11a1 (`a_p ≡ 1 + p mod 5`, point counts); rank-24 thetas; **`η(z)^a η(Nz)^a ≡ Δ mod N`** for `N = 2, 3, 5, 7, 11, 23` | asserts (a1)–(d) | `scripts/numerics/landscape_tau.py` | `[script]`, `n ≤ 600` |
| **A `K`-linear map of `K`-trace zero kills the `K`-determinant** (`d/dt det((1 + tR)A)|₀ = tr R·det A`); the family `PJ₀P⁻¹` of signature `(p, q)`: complex structures, `K`-trace `i(p − q)`, in `su(H)` iff `p = q`; `det_K(cos θ + sin θ·J) = e^{iθ(p−q)}`; **the Weil classes `Re ω`, `Im ω` are fixed by the Deligne circle of every member iff `p = q`** | `det_one_add_smul_eq_eval`, `hasDerivAt_det_one_add_smul_mul`, `hasDerivAt_det_of_trace_eq_zero`, `sigEigen`, `J0`, `J0_mul_J0`, `trace_J0`, `Jfam`, `Jfam_mul_Jfam`, `trace_Jfam`, `trace_Jfam_eq_zero_iff`, `circleMat`, `exp_mul_I_ofReal`, `exp_neg_mul_I_ofReal`, `det_circleMat_J0`, `det_circleMat_Jfam`, `det_circleMat_Jfam_eq_exp`, `det_circle_eq_one_iff`, `weilForm`, `weilForm_mulVec`, `Jreal`, `Jreal_Jreal`, `deligneCircle_Jreal`, `weilForm_circle_iff`, `weilClasses_circle_iff` | `tau-track/TauTrack/WeilClasses/Family.lean` | `[Lean]` |
| **Hodge against Lefschetz, nine test-beds**: divisor algebra = `𝔩`-invariants in every degree; exceptional classes only on the Weil fourfold `(2,2)` (`H⁴`) and sixfold `(3,3)` (`H⁶`), spanned with `γ^{n/2}` by `Re w`, `Im w`; `J ∈ su(H)` iff `p = q` | `run` (asserts A–F) | `scripts/numerics/lefschetz_hodge.py` | `[script]` |
| **In degree 2, circle-invariance ⇔ `E(Jx, Jy) = E(x, y)`** (the Riemann condition); the divisor (Lefschetz) algebra `⊆` Hodge; the product polarisation of `E_i^g` is of Riemann type, positive, circle-invariant | `IsRiemannType`, `isRiemannType_iff_circle`, `degTwo`, `divisorAlg`, `divisorAlg_le_hodge`, `stdForm`, `Jg_apply_inl`, `Jg_apply_inr`, `isRiemannType_stdForm`, `stdForm_self_J`, `stdForm_circle` | `tau-track/TauTrack/CyclesOnTori/Divisors.lean` | `[Lean]` |
| The axis classes generate a commutative subalgebra; **`γ^m = m!·e_m(ν)`**, **`γ^{g−1} = (g−1)!·[Θ]`** (the theta divisor of `E_i^g` as the divided Pontryagin power of the curve class), `γ^g = g!·ν₀⋯ν_{g−1}`; every `e_m(ν)` is Hodge | `axisAlg`, `axisAlg_isMulCommutative`, `axisClass'`, `axisClass'_sq`, `esymmClass`, `sum_axisClass_pow`, `sum_axisClass_pow_pred`, `sum_axisClass_pow_top`, `axisAlg_le_hodge`, `esymmClass_mem` | `tau-track/TauTrack/CyclesOnTori/MinimalClassHomology.lean` | `[Lean]` |
| Images (`f ∘ J_A = J_B ∘ f` carries subtorus classes to subtorus classes); products and graphs of homomorphisms; the Pontryagin product of subtorus classes; **`AbCycles` (generated by subtorus classes) `⊆` Hodge**; the axis curves `ν_k = e_k ∧ Je_k` of `E_i^g`: Hodge, square-zero, commuting | `map_subtorusClass`, `prodMap_prodMap`, `graphClass`, `prodMap_graph`, `graphClass_mem`, `subtorusClass_append`, `abCycles`, `abCycles_le_hodge`, `Jg`, `Jg_inl`, `axisClass`, `axisClass_mem`, `axisClass_mul_self`, `ι_mul_ι_commute`, `axisClass_comm`, `sum_axisClass_mem` | `tau-track/TauTrack/CyclesOnTori/Subvarieties.lean` | `[Lean]` |
| The Deligne circle `h(θ) = cos θ + sin θ·J`; **the Hodge subalgebra** (fixed by every `Λ(h(θ))`); cup products of Hodge classes are Hodge; **a complex line `u ∧ Ju` is Hodge**; **subtorus classes `∏(u_j ∧ Ju_j)` are Hodge**; on `E_i × E_i` the four curves as complex lines | `deligneCircle`, `hodgeSubalgebra`, `mem_hodgeSubalgebra`, `mul_mem_hodgeSubalgebra`, `planeClass_mem`, `subtorusClass`, `subtorusClass_mem`, `J4`, `J4_J4`, `fourCurves_mem` | `tau-track/TauTrack/HodgeStructures/DeligneCircle.lean` | `[Lean]` |

## Open problems

- **Stage 1: the strict inequality.** `τ(n) < σ₁₁(n)` for `n ≥ 2` is `[script]` (`n ≤ 600`). In Lean it needs a
  non-empty Leech shell of every norm `2n ≥ 4`, which the corpus does not have; Lean has `τ(n) ≤ σ₁₁(n)`.
- **Stage 1: the eta-product congruence in Lean.** `η(z)^a η(Nz)^a ≡ Δ mod N` is `[script]` with a `[hand]` proof
  (Frobenius on `∏(1 − qⁿ)`). The series are in place: `eta11Series : ℤ⟦X⟧` (`LevelEleven/Integral.lean`, through
  `pentagonalSeries`) and C2's `DeltaZ`. Needed is Frobenius for power series over `ZMod N`, `f(X)^N = f(X^N)`: Mathlib
  has it for polynomials (`Polynomial.expand_char`). With it, `N = 11` gives
  `τ(n) ≡ a_n(11a) (mod 11)` in Lean.
- **Stage 2: the comparison with the type decomposition.** That the fixed points of the Deligne circle in `Λ^{2p}V` are
  exactly the real classes of type `(p, p)` is classical (`[source, S]`, the Hodge classes as invariants of the Deligne
  torus) but not formalised; we use the fixed points as the definition. Also not done: the comparison with S42's `hodgeI`
  for `g = 2`, and the statement that `e₁ ∧ e₂` is not fixed (it needs a basis of `Λ²ℝ⁴` in Lean).

## Limits ledger

Each entry: what our framework expresses (Lean names), where exactly it stops, what a new construction or link would
have to supply.

- **L1. Our cycles are linear** (stage 4).
  - *What we express.* Classes of complex subtori and their Pontryagin products (`abCycles`), and the algebra generated
    by degree-2 Hodge classes (`divisorAlg`). Both consist of Hodge classes (`abCycles_le_hodge`,
    `divisorAlg_le_hodge`).
  - *Where it stops.* A *simple* abelian variety has no abelian subvarieties but `0` and itself. If moreover
    `End = ℤ`, then `NS = ℤθ` (`[source, S]`), and our cycle algebra is `ℚ[θ]`: the powers of one divisor. For a very
    general ppav that is all the Hodge classes (the Hodge group is all of `Sp`, `[source, S]`), so rationally there is no
    wall there. The wall appears when `End` is larger and the Hodge group is smaller than the Lefschetz group (stage 5,
    the Weil classes).
  - *What a new construction must supply.* Cycles that are not linear: curves in an abelian variety that are not
    subtori (the Abel–Jacobi curve of a Jacobian), images of curves under maps, zero loci of sections of vector
    bundles, sheaves (Markman's secant sheaves). Our framework has no source of non-linear cycles.
- **L2. The integral minimal class** (stage 4).
  - *What we express.*
    - Rationally, `θ^{g−1}/(g−1)!` lies in `ℚθ^{g−1}`, so the rational Hodge conjecture for it is trivial.
    - On products of elliptic curves the curve class is integral and effective: the axis curves
      (`sum_axisClass_pow_pred`, stage 3(b)).
  - *Where it stops.*
    - On a very general ppav of dimension `≥ 4` the minimal class is claimed not to be algebraic
      (Engel–de Gaay Fortman–Schreieder, unrefereed).
    - Our homology is `Λ^*V` over `ℝ`, which forgets the lattice. Integrality is invisible to the rational machinery,
      so this wall is invisible to it.
  - *What would be needed.*
    - An integral cycle class map: `Λ^*Λ` over `ℤ`, with the classes of curves as lattice vectors.
    - A source of curves.
    - The obstruction itself lives at the boundary (S46 stage 7(a), `M(K₅)`).
  - *Stage 8(c) adds.*
    - Lean (`CyclesOnTori/DividedPowers.lean`): divided powers `e_a e_b = C(a+b, a) e_{a+b}` over any commutative ring, so over `ℤ`;
      `curve_closure`: an additive subgroup closed under the Pontryagin product that contains `m·γ` and `c!·e_k`
      contains `gcd(c!, m^k k!)·e_k`; the gcds for Jacobians (`g ≤ 3`) and Pryms (`g = 4, 5`).
    - Script (`integral_wall.py`): the integral Hodge lattice of a very general ppav is `ℤθ^c/c!`; our ring
      (`θ`, the subtori `0` and `A`, both products) reaches exactly `c!·ℤθ^c/c!`; on `E_i⁴` the 16 curves reach every
      integral Hodge class in every degree. With the sources: the index is 1 for `g ≤ 3`, exactly 2 for `g = 4, 5` and
      for `c = 2` in every `g ≥ 4` (the lower bound claimed).
    - Still not reached: primitivity of `θ^c/c!` in Lean (it needs a basis of `Λ^{2c}ℤ^{2g}`); the lower bound (a
      degeneration argument we cannot express); for `g ≥ 6` no upper bound below `c!` in our sources.
- **L3. The exceptional classes** (stage 5(a)).
  - *What we express.*
    - Lean: subtorus classes (`abCycles`) and the divisor algebra (`divisorAlg`), both inside the Hodge classes.
    - Script: the Hodge classes are the `𝔥`-invariants and the divisor algebra is exactly the `𝔩`-invariants
      (`lefschetz_hodge.py`, B). On products of elliptic curves and on CM surfaces the two agree in every degree.
  - *Where it stops.*
    - On the generic Weil fourfold of signature `(2,2)` (simple, `End⁰ = ℚ(i)`, `[source, S]`), `H⁴` has 3 Hodge
      dimensions against 1 divisor dimension (`θ²`). The 2 missing are `Re w`, `Im w`. The sixfold `(3,3)` repeats this
      in `H⁶`.
    - The cause is one dimension of Lie algebra. `𝔩 = u(H)` has the centre `ℚM`, which `𝔥 = su(H)` lacks, and `M` acts
      on `w` by `n i`. Divisors are invariants of the bigger group, so they cannot reach `w`.
    - `abCycles` is smaller still. A simple abelian variety has no subtori but `0` and itself.
    - At the CM point `E_i⁴` the same classes are products of divisors (E), built from the four curves (S43 stage 6).
      So the wall is not a missing class but a missing *family* of cycles: something algebraic on every member that
      specialises to the four-curve expression.
    - **Not every wall is a Weil class.**
      - On `X²` for a Mumford fourfold `X` (`End = ℤ`, `Hdg` a `ℚ`-form of `SL₂³`) the exceptional classes are not of
        Weil type (Moonen–Zarhin, Thm 0.1(iii), `[source, P]`).
      - There the Hodge group is not cut out by endomorphisms at all, so no `End`-based test-bed of ours can see it.
        Stage 8 places it in the atlas.
  - *What a new construction must supply.*
    - Either cycles on the generic member: Schoen's, or Markman's secant sheaves. Both our test-beds are *split* Weil
      type:
      - `det H = (−1)^{n/2}`, which is the discriminant `(−1)^{n/2}` in Markman's convention `det H ∈ ℚ^×/Nm K^×`;
      - so their Weil classes are algebraic (Markman, arXiv:2502.03415, Thm 1.5.1 for sixfolds, Cor. 1.6.1 for
        fourfolds, `[source, P]`).
    - The non-split sixfold `H = diag(1, 1, 3, −1, −1, −1)` (`det −3`, not a norm class) is open in the refereed
      literature (Mostaed, arXiv:2603.20268), and claimed in an unrefereed, primarily AI-generated Hexagon item
      (2610.00477). See `docs/batches/S47-sources.md`, item 2.
    - Or a way to spread the CM-point expression across the family. The Hodge side is now a theorem: the Weil classes
      are fixed by the circle of every member iff `p = q` (stage 5(b), `weilClasses_circle_iff`). The algebraic side is
      what the framework does not have: a relative cycle over the family, i.e. the variational Hodge conjecture for
      this family.

- **L4. Degenerations: invariance, not yet the limit** (stage 6).
  - *What we express.* For any nilpotent `N` with `N² = 0` (the monodromy logarithm of a one-parameter degeneration),
    the class of a subtorus is fixed by `T = 1 + N` iff `N` preserves it (`map_ιMulti_eq_iff`), in every dimension.
    Also the weight filtration `W₀ ⊆ W₁` with `N : Gr₂ ≅ Gr₀` (`range_le_ker`, `grEquiv`), and S46 6(a)'s pinches as
    theorems.
  - *Where it stops.*
    - *Survival* into the limit needs two more things:
      - the **limiting mixed Hodge structure** (Schmid's nilpotent orbit theorem `[source, S]`), with the monodromy
        weight filtration on every `Λ^k` and the limit Hodge filtration;
      - **Deligne's theorem of the fixed part** (invariant classes come from the total space, `[source, S]`).
    - Neither is formalised. TauCeti has the target object, `MixedHodgeStructure` with its Deligne splitting
      (`Geometry/Hodge/Mixed/`).
    - So "weight 2", the second half of survival, is `[script]` only (`pinch_four_curves.py`).
    - Only linear cycles are tracked. A non-linear cycle (a curve that is not a subtorus) has no Plücker class here, so
      its specialisation is invisible (L1).
  - *What a new construction must supply.*
    - The monodromy weight filtration of `N` on `Λ^k V`, built from the `W` above (`W_k = ∑_{i+j≤k} W_i ∧ W_j`).
    - The limit `F_∞ = lim exp(−τN)F_τ` as an element of TauCeti's `MixedHodgeStructure`.
    - A Lean statement of the fixed-part theorem as a named input, as was done for Appell–Humbert in stage 4.
- **L5. Torsion and Tamagawa numbers: arithmetic beyond the real torus** (stage 7).
  - *What we express.* Intersection numbers on `E × E` as wedges in `Λ⁴ = ℝω` (`CyclesOnTori/Intersections.lean`):
    `Γ_φ · Γ_ψ = deg(φ − ψ)`, the Lefschetz count `Δ · Γ_φ = deg(1 − φ)`, and the Hodge index theorem on the graphs
    (`reduced_mul_self`), for every real-linear `φ = a + bi` commuting with `J`. Stage 6's monodromy, over a field.
  - *Where it stops.*
    - Frobenius is not a map of a complex torus; it lives on `E` over `𝔽_p`. So `#E(𝔽_p) = Δ · Γ_π` and "Hasse is
      Hodge index" are `[script]` and `[source, S]` (Weil). For `E_i` the formula has the right shape (`π = a + bi`,
      `diag_mul_endoGraph`), but identifying Frobenius with that element is outside Lean.
    - Mathlib (Nov 2026) has Weierstrass curves, the group law, division polynomials, integral models, reduction types
      and `WeierstrassCurve.localPolynomial` (`1 − T` at split multiplicative primes). TauCeti has
      function fields of elliptic curves.
    - Torsion, component groups and indices are integral. Our `Λ^*V` over `ℝ` forgets the lattice (L2 again).
  - *What would be needed.*
    - Isogenies with degree, and `deg` as a positive definite quadratic form on `End(E)`. That alone gives
      `a_p² ≤ 4p` (Weil's argument without surfaces); with the intersection pairing on `NS(E × E)` over any field it is
      the Hodge index theorem proved here, in characteristic `p`.
    - The Tate curve and Grothendieck's monodromy pairing, `Φ_p = coker(N)` integrally (SGA 7 IX, `[source, S]`), to
      make `c_p` a theorem. Stage 6's `N : Gr₂ ≅ Gr₀` is its rational shadow.
    - `H₁(E, ℤ)` inside our exterior algebra over `ℤ` (L2's need).
  - *Stage 7(c) adds.*
    - In Lean: the projection formula for any linear map, and the degree-`N` isogeny `E_i × E_{Ni} → E_i × E_i` with
      `T(A)`'s Gram derived from `T(B)`'s (`CyclesOnTori/Isogenies.lean`).
    - Lattice statements are `[script]`: `f^*T(B) = T(A)` as lattices, indices, discriminant groups, the curves'
      degrees (`isogeny_classes.py`). The reason is the same: our classes live in `Λ^*` over `ℝ`.
    - TauCeti's `AbelianVariety.IsIsogeny` (finite surjective homomorphisms, any field) has composition, base change
      and `[−1]`. Its own docstring says `[n]` being an isogeny needs torsion theory not yet
      formalised.
    - So a Lean `deg f = [Λ_B : Λ_A] = det f = |ker f|` needs the analytic uniformisation `A = ℂ^g/Λ` linked to the
      algebraic `AbelianVariety`.
- **L6. The discriminant: rational arithmetic that the real Hodge theory cannot see** (stage 8(a)).
  - *What we express.*
    - The Hodge side, for every discriminant: the Weil classes are Hodge on the whole family iff the signature is
      `(n, n)` (stage 5(b), `weilClasses_circle_iff`, which sees only the signature).
    - The discriminant itself (`WeilClasses/Discriminant.lean`): `[−p]` is non-split for `ℚ(i)` when `p ≡ 3 mod 4`, `[−2]` is
      non-split for `ℚ(√−3)`, and `det h` is a class modulo norms.
    - Script: the three sixfolds have identical invariant dimensions and the same Weil plane. Their Witt indices are
      3, 3, 2. The discriminant classes up to 30 come from Hilbert symbols (`frontier_atlas.py`).
  - *Where it stops.*
    - **Over `ℝ` the split and non-split families coincide.** All signature-`(3, 3)` forms are isometric over `ℝ`, so
      every computation in stages 2–5 gives the same answer for both.
    - Mathlib (Nov 2026) has sesquilinear forms (`LinearAlgebra/SesquilinearForm`). The equivalence
      "split ⇔ Witt index `n` ⇔ `h ≅ Hⁿ`" is `[hand]` one way and `[memory]` (Landherr) the other.
    - The step from a split discriminant to algebraic Weil classes is Markman's theorem, an input
      (`[source, P]`). His construction produces discriminant `(−1)ⁿ` (his Lemma 3.1.3).
    - For the non-split classes there is no construction in the refereed literature. Hexagon's claims are unrefereed
      and unread.
    - Beyond Weil type, sixfolds were not surveyed, and neither were Mumford's `X²` in dimension 8. Our `End`-based
      test-beds cannot see non-Weil exceptional classes (L3).
  - *What a new construction must supply.* An algebraic cycle on a family whose hermitian form has Witt index
    `n − 1` only. That means a construction that does not need a Lagrangian `K`-subspace. In our coordinates, it must
    glue the third pair of slots without an element of `ℚ(i)` of norm 3.
- **L7. The Fermat frontier: characters, not cycles** (stage 8(b)).
  - *What we express.*
    - Lean (`FermatVarieties/Sixfold44.lean`, `decide`): the open character `ξ₄₄ ⊔ (22)` of `X^6_{44}` is Hodge under every unit,
      its only Hodge sub-tuples are `ξ₄₄` and `(22)`, and its Galois orbit has 20 members. S43's
      `FermatVarieties/SexticSurface.lean` covers the sextic surface.
    - Script (`fermat_sixfold_44.py`): every Hodge tuple of degree 44 up to length 8 is classified. The unreached
      characters of `X^6_{44}` are exactly the 20 conjugates of `ξ₄₄ ⊔ (22)`, which is MMRV's statement reproduced
      under our reading.
  - *Where it stops.*
    - "Reached" is a predicate on characters that mirrors the theorems of Shioda, Aoki and MMRV (`[source, P]`):
      linear, quasi-decomposable, standard, joins. The cycles themselves (linear subspaces, Aoki's cycles,
      Shioda–Katsura's inductive structure `X^r × X^s ⇢ X^{r+s}`) are constructed neither in Lean nor in a script.
    - Our reading of quasi-decomposability is S43's restatement. It was checked against Shioda's theorem only for
      fourfolds with `d ≤ 24` (S43 stage 3, C).
    - S42's characters are combinatorial,
      and Shioda's criterion is a definition here, not a theorem.
  - *What a new construction must supply.* An algebraic cycle on `X^6_{44}` (or on any variety dominating it) with a
    character in the orbit of `ξ₄₄ ⊔ (22)`.
    - By Shioda–Katsura, `X^n_d` is, after blowing up, a quotient of a product of `n` Fermat curves `F_d` by a finite
      group (`[source, S]`). So the class pulls back to a Hodge class on a power of the CM Jacobian `J(F₄₄)`: the open
      Fermat case is a CM-abelian case.
    - The unrefereed OpenAI CM-abelian claim exists (claimed only). We have not checked whether it bears on this.
- **L8. Dimensions of spaces of Siegel modular forms** (stage 9(a)).
  - *What we express.* The reduction (`Schottky/NoCuspForms.lean`): no cusp forms of weight 8 in degrees `2, …, g` forces
    `J⁽ᵍ⁾ = 0`; where `J` is born, a non-zero cusp form exists. `J⁽¹⁾ = 0` is TauCeti's; `Φ`, cusp forms and
    `ker Φ = S_k` are S46's.
  - *Where it stops.*
    - `S₈(Γ₂) = 0` and `S₈(Γ₃) = 0` are named hypotheses. They come from Igusa's structure theorems (the ring of
      degree-2 forms, 1962; `M₈(Γ₃) = ℂf₄²`, 1967), `[source, S]`. Neither is formalised here; Mathlib has the degree-1 fact
      (`CuspForm.rank_eq_zero_of_weight_lt_twelve`).
    - `J⁽⁴⁾ ≠ 0` is `[script]` (`schottky_birth.py`: the coefficient `5160960` at `D₄`), and `dim S₈(Γ₄) = 1`
      (Poor–Yuen) is `[source, P]`. Lean has no Fourier coefficient of a degree-4 theta series at a given Gram matrix.
      *Update 4 Dec 2026:* `J⁽⁴⁾ ≠ 0` is now in Lean with no input (`Hub/SchottkyCount.lean`,
      `schottky_four_ne_zero`, by the `D₄` coefficient: `r(E₈, D₄) = 3628800 > 2096640 = r(D₁₆⁺, D₄)`, kernel
      counts). `dim S₈(Γ₄) = 1` stays `[source, P]`.
  - *What would be needed.* Either Igusa's generators and Φ's image in degree 2 and 3 (heavy), or a direct proof of
    `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}` (Kneser's neighbour method; S44's named `SchottkyVanishes … (Fin 3)`), plus a
    Lean evaluation of one Fourier coefficient of `J⁽⁴⁾` (a finite count of root quadruples).
  - *Stage 9(b) adds.* Ikeda's lift and Kohnen's coefficient formula are sources, used in a script: `J`'s six root
    coefficients are reproduced from `Δ`'s plus-space form. Not formalised here: half-integral weight forms, the Shimura
    correspondence, local singular series. For `p = 2`, "radical" in Kohnen's definition is our reading (`[hand]`),
    supported by the fit at `1₄`.
  - *Stage 9(c) adds.* Kohnen's Eisenstein formula (Thm 21), Cohen's `H(r, N)`, `dim M⁺_{13/2} = 2` and Siegel–Weil
    are sources; the congruence and the split `E₈^{(4)} = θ_{E₈⊕E₈} − (405/691)J` are `[script]` at six `T` and
    `[hand]` for all `T`. Not formalised here: Siegel Eisenstein series in degree `> 1` with their coefficients, Cohen's
    function, the plus space. The congruence itself is at the level of Fourier coefficients; Katsurada–Mizumoto's
    Hecke-eigenvalue form would need Hecke operators in degree 4.

## Stage 0(a): library scan (26 Nov 2026)

Local file counts (TauCeti `522d48f`, its Mathlib), and what the hits are:

| Term | TauCeti | Mathlib | What the hits are |
|---|---|---|---|
| `exteriorPower`, `ExteriorAlgebra` | 274, 197 | 12, 12 | Mathlib `LinearAlgebra/ExteriorPower/` (`exteriorPower.map` with `map_id`, `map_comp`, `map_apply_ιMulti`; `ιMulti`, `ιMulti_family`, bases, pairings); TauCeti uses them widely (forms, Grassmannians); **none in `Geometry/Hodge/`** |
| `Plücker` | 47 | 0 | TauCeti `Topology/Grassmannian/Plucker.lean`, `RingTheory/MvPolynomial/Plucker`, heights and subspace theorem; no Hodge-theoretic use |
| `ComplexTorus` | 30 | 0 | TauCeti `Geometry/Toric/` (algebraic tori `(ℂ^×)ⁿ`), not abelian varieties |
| Néron–Severi, Appell–Humbert | 0 | 0 | none (the "Appell" hits are Appell functions and quasi-periodic analysis) |
| Lefschetz group, Lefschetz class | 0 | 0 | none (the 89 "Lefschetz" hits are fixed-point and `(1,1)`-type uses) |
| `MumfordTate` | 7 | 0 | `Geometry/Hodge/MumfordTate.lean`, `Algebra/AlgebraicGroup/DeligneTorus/MumfordTate/` |
| `cycleClass` | 32 | 0 | Chow groups and Galois cohomology; **no cycle class map into Hodge or Betti cohomology** (as in S43) |
| `TateCurve` | 34 | 0 | `AlgebraicGeometry/EllipticCurve/TateCurve/` (uniformisation, `q`-expansion, nodal reduction, **`Torsion/`**: division tower, Galois action, Tate module) |
| `Tamagawa` | 12 | 0 | `EllipticCurve/Tamagawa/` (`Local`, `Product`), `TateAlgorithm/` (local index, **`WorkedExamples.lean`**: Cremona 11a1 = LMFDB 11.a2 has type `I₅` at 11), isogeny index formulas |

**Found for S47 stage 7 and S48** (TauCeti `AlgebraicGeometry/EllipticCurve/`, a large library):
- `BirchSwinnertonDyer/Statement.lean`: `WeierstrassCurve.BirchSwinnertonDyer E`, `TauCeti.BirchSwinnertonDyerConjecture`,
  and in rank zero `apply_one_eq_bsdQuotient`;
- `BirchSwinnertonDyer/Quotient.lean`: the arithmetic side `Ω·Reg·#Ш·∏c_p/#E_tors²`;
- `RealPeriod/` (`realPeriod`, with a one-real-root case), `LFunction/` (Euler product, multiplicativity, isogeny
  invariance), `MordellWeil/`, `TateModule/`, `QuadraticTwist/`, `Twist/`, `PointCount.lean`, `HasseBound.lean`.

So the BSD statement is already in Lean (TauCeti); S48 maps our pieces onto it rather than stating it afresh.

**The corpus.**
- S43: `HodgeStructures/HodgeConjectureFor.lean` (`Alg` as input); `CyclesOnTori/Subtori.lean` (**`g = 2` only**: `Jz`, `pluckerZ`, the four curves,
  on S42's weight-2 structure `hodgeI` on `Λ²ℤ⁴` built from a 2-form); `CyclesOnTori/WeilClassesOnSurface.lean`.
- `Siegel/Hodge.lean`: every `Z ∈ ℍ_n` as a polarised weight-one Hodge structure (`siegelHodgeStructure`,
  `siegelACS Z`) on `ℤ^{n ⊕ n}`; S42 `HodgeStructures/HodgeClasses.lean`: `hodgeClasses hs k` for any TauCeti Hodge structure.
- The congruence track: `Workshop/RamanujanCongruences` (C2), `RamanujanTau`, `LevelEleven`,
  `ElevenFunctionalEquation`.

**Consequence for stage 2 (design).** There is no exterior power of a Hodge structure to reuse, and S42's `hodgeI` is
special to `g = 2`. For every `g` the criterion chosen is invariance under the **Deligne circle**
`h(θ) = cos θ + sin θ·J`:
- it acts on type `(a, b)` by `e^{iθ(a − b)}`, so the invariants in `Λ^{2p}` are exactly the classes of type `(p, p)`;
- `exteriorPower.map` is functorial, so wedge products of invariants are invariant;
- on a `J`-stable `W`, `det(h(θ)|W) = 1`, so subtorus classes are invariant.

This matches TauCeti's description of Hodge classes as invariants (`MumfordTate.lean`). Comparison with S42's
`hodgeI` for `g = 2` as a check.

## Stage 1: the landscape: `τ`, `σ`, `Δ`, `φ`, `η` and 691 (26 Nov 2026)

**Definitions.**
- `σ_k(n) = ∑_{d∣n} d^k`. `Δ = q∏(1 − qⁿ)²⁴ = ∑ τ(n)qⁿ`. `η = q^{1/24}∏(1 − qⁿ)`, so `Δ = η²⁴`. `φ` is Euler's totient.
- `E_k = 1 − (2k/B_k)∑σ_{k−1}(n)qⁿ`, the normalised Eisenstein series. At `k = 12`, `2k/B_k = −65520/691`.
- An **Eisenstein congruence** mod `ℓ` is `τ(p) ≡ p^a + p^{11−a}` for all primes `p ≠ ℓ`. By Chebotarev and Brauer–Nesbitt
  (`[source, S]`), it says Deligne's mod-`ℓ` representation of `Δ` has semisimplification `χ^a ⊕ χ^{11−a}`, where `χ` is
  the mod-`ℓ` cyclotomic character.
- For a lattice `L`, `r_L(2m)` is the number of vectors of squared norm `2m`.

**Results.**

*(a) Where `τ` comes from* (`[script]`, `landscape_tau.py`, to `q^600`):
- **`η` is the exponential of the `σ₁` series**: `∏(1 − qⁿ) = exp(−∑σ₁(n)qⁿ/n)`, by the recursion
  `n g_n = −∑σ₁(k)g_{n−k}`. Proof `[hand]`: `q d/dq log ∏(1 − qⁿ) = −∑σ₁(n)qⁿ`.
- `E₄² = E₈`, i.e. `σ₇ = σ₃ + 120∑σ₃σ₃` (S16(e)), and `E₄³ − E₆² = 1728Δ`.
- **Ramanujan's convolution formula** `τ = (65σ₁₁ + 691σ₅)/756 − (691/3)∑σ₅(m)σ₅(n − m)`. This is how `τ` first meets
  divisor sums; the formula's place in the 1916 paper is `[memory]`.
- Multiplicativity, `τ(p^{r+1}) = τ(p)τ(p^r) − p¹¹τ(p^{r−1})` and `τ(p)² ≤ 4p¹¹`. The first two are `[Lean]` in
  `RamanujanTau` (Mordell 1917); Deligne's bound is checked numerically only.

*(b) The congruences* (`[script]`, `1 ≤ n ≤ 600`). All fifteen rows of `S47-sources.md` item 7 hold, with their exact
`n`-ranges:
- mod 691, 7, 5, 25, 27 for all `n`;
- mod 49 for `n ≡ 3, 5, 6 (7)`; mod 125 and 81 for `5 ∤ n`, `3 ∤ n`;
- mod `3⁶`/`3⁷` for `n ≡ 1`/`2 (3)`;
- mod `2⁸` for odd `n`; mod `2¹¹`, `2¹²`, `2¹³`, `2¹⁴` for `n ≡ 1, 5, 3, 7 (8)`.

The rows graded `S` there (81, `3⁶`/`3⁷`, `2¹¹`–`2¹⁴`) are now also `[script]` to 600; their source grades are
unchanged.
- **Wilton mod 23** (`p < 600`, `p ≠ 23`): `τ(p) ≡ 0, 2, −1` as `x³ − x − 1` has 1, 3, 0 roots mod `p`.
  - The weight-one form `η(z)η(23z)` has `a_p` **equal** to `0, 2, −1`: the character of `S₃`'s 2-dimensional
    representation.
  - One root iff `(−23/p) = −1`; three roots iff `p = u² + 23v²`. At those primes, `τ(p) ≡ σ₁₁(p) mod 23²`.
- Partitions: `p(5n+4) ≡ 0 (5)`, `p(7n+5) ≡ 0 (7)`, `p(11n+6) ≡ 0 (11)`, where `24δ ≡ 1 mod ℓ`.
- In Lean, the 691 congruence was already proved twice: `congr_12` in C2 and `ramanujanTau_congr` in `RamanujanTau`. (d)
  adds a third proof.

*(c) What they mean.*
- **Eisenstein shape** `[script]`: `τ(p) ≡ p^a + p^{11−a} mod ℓ` for `(ℓ, a) = (2, 0), (3, 2), (5, 1), (7, 1), (691, 0)`.
  - These are the reducible exceptional primes.
  - At 23 the representation is irreducible with projective image `S₃` (Serre 1972, `[source, P]`): small image, not
    Eisenstein.
- `τ(p)` is the trace of Frobenius on `Δ`'s 2-dimensional `ℓ`-adic representation (Deligne; S31; `[source, S]`).
  - At 691 the congruence is forced by `691 ∣` the numerator of `B₁₂ = −691/2730` (`[script]`).
  - The numerators of `B_k/2k` for `k = 12, 16, 18, 20, 22, 26` are exactly C2's six moduli (`[script]`).
- **Ribet (1976)** `[source, S]` used the 691 congruence to build an unramified extension of `ℚ(ζ₆₉₁)`.
  - `[ℚ(ζ₆₉₁) : ℚ] = φ(691) = 690` (`[script]`).
  - The congruence constructs an arithmetic object.
- **The Dirichlet ring** `[script]`, `n ≤ 600`: `φ = id ∗ μ`, `σ_k = id_k ∗ 1`, `σ = φ ∗ d`.
- **The level-11 cousin** `[script]`:
  - for 11a1 (`y² + y = x³ − x² − 10x − 20`), `a_p = p + 1 − #E(F_p)` for `p < 200`;
  - `a_p ≡ 1 + p mod 5` for `p < 600`, `p ≠ 11`;
  - so `5 ∣ #E(F_p)`, matching the rational 5-torsion. The mod-5 representation is `1 ⊕ χ₅` (`[source, S]`, Mazur).
- **Periods**: `delta_691.py` (the 691 in `Δ`'s period polynomial: `σ₁₁(2) + 24 = 2073 = 3·691` appears there too);
  S45's Kronecker constant.

*(d) Where 691 appears in our framework.*
- `[Lean]`, `Schottky/LatticeCongruence24.lean`, from TauCeti's rank-24 theta identity
  `r_L(2m) = (65520/691)σ₁₁(m) + (r_L(2) − 65520/691)τ(m)`:
  - `ramanujanTau_modEq_of_lattice`: **every even unimodular lattice of rank 24 forces `τ(n) ≡ σ₁₁(n) (mod 691)`**,
    whatever its number of roots.
  - `representationNumber_modEq_of_lattice`: `r_L(2n) ≡ r_L(2)τ(n) (mod 65520)`.
  - `ramanujanTau_modEq_of_leech`: the Leech instance, unconditional.
  - `leech_shell_mul_691`, `dvd_representationNumber_leech`: `691 r_Λ(2n) = 65520(σ₁₁(n) − τ(n))`, so **every non-zero
    shell of the Leech lattice has size divisible by `65520`**.
  - `ramanujanTau_le_sigma`: `τ(n) ≤ σ₁₁(n)`, because a count is non-negative.
  - Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
  - Since `E₄ = Θ_{E₈}`, `E₄³` is the theta series of `E₈³`, a Niemeier lattice with 720 roots. **The `E₄³` proof of
    `RamanujanTau` is the case `r_L(2) = 720` of this one.**
- `[script]`:
  - `Θ_Leech = E₁₂ − (65520/691)Δ = E₄³ − 720Δ = 1 + 196560q² + 16773120q³ + 398034000q⁴ + …` (`q^m` counts norm `2m`);
    `65520 ∣ r(m)` for `1 ≤ m ≤ 600`.
  - `τ(m) < σ₁₁(m)` for `2 ≤ m ≤ 600` (strict).
  - `E₁₂ + (r₁ − 65520/691)Δ` is integral, with `r(2) + 24r(1) = 196560`, for every `r₁ ∈ 24ℤ ∩ [0, 2000)`.
- **Eta products** `[script]`, `n ≤ 600`:
  - The `N ≤ 24` with `(N + 1) ∣ 24` are `1, 2, 3, 5, 7, 11, 23`, all prime except 1.
  - With `a = 24/(N + 1)`, **`η(z)^a η(Nz)^a ≡ Δ mod N`** coefficientwise.
  - The eigenform checks pass: multiplicativity, and `a(p²) = a(p)² − χ(p)p^{a−1}` with `χ = (−N/·)` for the odd weights
    3 and 1.
  - Proof `[hand]`: for prime `N`, `(1 − x)^N ≡ 1 − x^N (mod N)`, so `∏(1 − qⁿ)^a(1 − q^{Nn})^a ≡ ∏(1 − qⁿ)^{a(N+1)}`.
    The powers of `q` agree, since `a(N + 1)/24 = 1`.
  - The same argument works for any shape `1^a N^b` with `a + Nb = 24`; the balanced shapes are the ones that give the
    newforms (`[source, P]` via LMFDB, `S47-sources.md` item 6).
  - Consequences:
    - `τ(p) ≡ a_p(11a) (mod 11)`;
    - Wilton's rule is the weight-one form at `N = 23`;
    - `Δ ≡ η⁸(z)η⁸(2z) (mod 2)`, and so on.
  - It is a one-line Frobenius argument, and the mod-11 congruence between `Δ` and 11a is classical
    (`[memory]`).
- **A chain of two congruences** `[script]`: level 1 →(mod 11)→ level 11 →(mod 5)→ Eisenstein. `Δ` is congruent mod 11
  to the form of 11a, and that form is Eisenstein mod 5.

*(e) Why this sits next to cycles* (`[memory]`, a parallel).
- An Eisenstein congruence is a non-split extension mod `ℓ` (Ribet's lattice argument).
- Bloch–Kato and Beilinson relate `L`-values to extensions and to cycles; S41's poles are the Tate side of the same
  question.

**Terminology.**
- "Twists in the orbifold" are the **torsion elements** of `SL₂(ℤ)`: `S` (order 4, fixing `i`) and `ST` (order 6, fixing
  `ρ`); in `PSL₂(ℤ)` they have orders 2 and 3. They are the curves with extra automorphisms, `E_i` and `E_ρ`.
- A **twist** in the technical sense is a quadratic twist, `E ⊗ χ_D`.
- The "invariant field" is `ℂ(j)`. The level-`N` torsion points generate the function fields above it, with `SL₂(ℤ/N)`
  acting (S31(f)).

**Worked example.** `n = 2`:
- `τ(2) = −24`, `σ₁₁(2) = 2049`, so `σ₁₁(2) − τ(2) = 2073 = 3·691`.
- So the Leech lattice has `r(4) = 65520·3 = 196560` minimal vectors: `leech_shell_mul_691` at `n = 2`.
- Mod 11: `τ(2) = −24 ≡ −2 = a_2(11a)`. Mod 5: `a_2 = −2 ≡ 3 = 1 + 2`. The chain, at `p = 2`.

**Motif and four curves.**
- Mod 691 the motive of `Δ` has the Jordan–Hölder pieces of `E₁₂`'s, `ℤ/691(0)` and `ℤ/691(−11)` (`[source, S]`, via
  Ribet).
- At the four-curve point `diag(i, i)` (S43), the genus-2 theta of any lattice splits as `θ_L(i)²` (the split, S44–S46).
  So the four curves see only the genus-1 identity behind 691. The difference of two lattices first appears at genus 4,
  as `J`.
- `Δ`'s zero at the node is S45's.

## Stage 6: degenerations of cycles (26 Nov 2026)

**Definitions.**
- A **degeneration to the cusp** is a family of period matrices `Z + τB`, `B` symmetric and integral, with `Im τ → ∞` (S46
  stage 6(a)).
- Going once round (`τ ↦ τ + 1`) acts on `H₁` by the **monodromy** `T` (Picard–Lefschetz): `aⱼ ↦ aⱼ`,
  `bⱼ ↦ bⱼ + ∑ₖ Bⱼₖaₖ`. Here `T = 1 + N` with `N² = 0`; `N` is the **monodromy logarithm**.
- The **monodromy weight filtration** on weight one is `W₀ = Im N ⊆ W₁ = ker N ⊆ W₂ = H₁`. `N` maps `Gr₂ = H₁/W₁`
  isomorphically onto `Gr₀ = W₀`.
- `T` acts on classes through the exterior algebra, `Λ(T)(w₁ ∧ ⋯ ∧ w_k) = Tw₁ ∧ ⋯ ∧ Tw_k` (`ExteriorAlgebra.map`).
- A class **survives** the degeneration (as a Hodge class of the limiting mixed Hodge structure) when it is
  - monodromy invariant (Deligne's theorem of the fixed part, `[source, S]`), and
  - of weight 2.

  Stage 6 proves the first condition in Lean; the second stays `[script]`.

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/Degenerations.lean`:
- `map_ιMulti_eq_iff`: **for independent `w₁, …, w_k` spanning `W`, the monodromy fixes `w₁ ∧ ⋯ ∧ w_k` iff
  `N(W) ⊆ W`.** This holds in every dimension and for every `k`.
  - `⇐` (`map_ιMulti_of_mapsTo`):
    - `T` restricts to `W`, so `Λ(T)` multiplies the top class of `W` by `det(T|_W)`
      (`alternatingMap_comp_eq_det_smul`);
    - `det(1 + M) = 1` for `M² = 0` (`det_one_add_of_sq_eq_zero`: the characteristic polynomial of a nilpotent map is
      `Xⁿ`).
  - `⇒` (`mapsTo_of_map_ιMulti`), for any linear `N`:
    - `Tw_j ∧ ω = Λ(T)(w_j ∧ ω) = 0`, so `Nw_j ∧ ω = 0`;
    - a vector whose wedge with `ω` vanishes lies in `W` (`mem_span_of_ι_mul_ιMulti_eq_zero`). This uses Mathlib's
      linear independence of wedges of independent vectors (`ιMulti_ne_zero_of_linearIndependent`).
- `range_le_ker`, `grEquiv`, `one_add_mul_one_sub`: `W₀ ⊆ W₁`, `N : Gr₂ ≅ Gr₀`, and `T⁻¹ = 1 − N`.
- **S46 stage 6(a) as theorems**, on `E_i × E_i` in S43's coordinates (`e₂` the vanishing cycle):
  - `pinchA_blocks`, `pinchA_graphs`: under the pinch of the second factor (`N e₄ = e₂`), `E × 0 = e₁ ∧ e₃` and
    `0 × E = e₂ ∧ e₄` are fixed; `Δ = (e₁ + e₂) ∧ (e₃ + e₄)` and `Γ_i = (e₁ + e₄) ∧ (e₃ − e₂)` are not.
  - `pinchB_blocks_diag`, `pinchB_graph`: under the simultaneous pinch (`N e₃ = e₁`, `N e₄ = e₂`), the blocks and `Δ`
    are fixed; `Γ_i` is not.
  - `theta_fixed`: `θ = [E × 0] + [0 × E]` is fixed by both.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

**What it means.**
- For linear cycles, "monodromy invariant" is a statement about subspaces: the subtorus must be carried into itself by
  the vanishing-cycle map `N`.
- The determinant does the rest. A unipotent map has determinant 1, so an `N`-stable subtorus is fixed on the nose, not
  just up to scale.
- This is the cycle-level form of S46's "Φ keeps the blocks and erases the cross terms".
  - Each block is a subtorus that `N` preserves.
  - A graph mixes the two factors. `N` sends it partly into the vanishing direction `e₂`, which is outside the graph.

**Worked example.** Pinch A, `Δ`:
- `W = span(e₁ + e₂, e₃ + e₄)`, and `N(e₃ + e₄) = e₂`.
- If `e₂ = s(e₁ + e₂) + t(e₃ + e₄)`, then coordinate `e₁` gives `s = 0` and coordinate `e₃` gives `t = 0`. Coordinate
  `e₂` then gives `1 = 0`. So `e₂ ∉ W`, and `Δ` is not fixed.
- Concretely, `Λ(T)Δ = (e₁ + e₂) ∧ (e₃ + e₄ + e₂) = Δ + e₁ ∧ e₂` (S46's computation).
- `0 × E`: `N e₂ = 0` and `N e₄ = e₂ ∈ W`, so the class is fixed. Indeed `e₂ ∧ (e₄ + e₂) = e₂ ∧ e₄`.

**Physical reading** (an analogy, as in S46 6(a)). The vanishing cycle is a circle shrinking to zero length. A cycle
that the shrinking direction maps into itself (a block) is unaffected. A cycle that winds partly along it (a graph)
is sheared by going round, and does not come back to itself.

**Motif and four curves.** The four curves split as two and two: the blocks survive every single pinch, and the graphs
survive only a pinch adapted to them (S46's transported pinch, not formalised here). In the split's language, the
pinch keeps the diagonal blocks and moves the cross terms. "Up to 3 / at 4" does not enter: the theorem holds in every
dimension. The landscape (stage 1) enters through S45: `Δ`'s simple zero at the node is the same degeneration seen on
the modular side, and stage 7(b) reads it on torsion.

## Stage 7 (a, b, d, e): torsion, the Tate curve and Tamagawa numbers (26 Nov 2026)

**Definitions.**
- `E(ℚ)_tors` is the group of points of finite order. At a good prime `p ≥ 3`, reduction `E(ℚ)_tors → E(𝔽_p)` is
  injective (`[source, S]`, Silverman VII.3.1).
- An **Eisenstein congruence** mod `ℓ` is a congruence between a cusp form and an Eisenstein series: `a_p ≡ 1 + p`
  (weight 2), `τ(p) ≡ 1 + p¹¹` (weight 12, `ℓ = 691`). On the Galois side the mod-`ℓ` representation has
  semisimplification `1 ⊕ χ^{k−1}`, `χ` the mod-`ℓ` cyclotomic character.
- The **Tate curve**. At a prime of split multiplicative reduction, `E(ℚ̄_p) ≅ ℚ̄_p^×/q^ℤ` with
  `v_p(q) = v_p(Δ_min) = v` (Tate, `[source, S]`). `E[n]` is generated by `ζ_n` and `q^{1/n}`. A generator of tame
  inertia fixes `ζ_n` and sends `q^{1/n} ↦ ζ_n^v q^{1/n}`: on `(ℤ/n)²` it is `M_v = [[1, v], [0, 1]]`.
- The **component group** `Φ_p = E(ℚ_p)/E⁰(ℚ_p)`, where `E⁰` is the points reducing to non-singular points. The
  **Tamagawa number** is `c_p = |Φ_p(𝔽_p)|`. At a split multiplicative prime `Φ_p ≅ ℤ/v` and `c_p = v`
  (`[source, S]`, Silverman, *Advanced Topics* IV.9).
- The **intersection number** of two curves on `E × E` is the coefficient of `ω = e₁ ∧ e₃ ∧ e₂ ∧ e₄` (the complex
  orientation) in the wedge of their classes. `Γ_φ` is the graph of `φ = a + bi`, spanned by `(1, φ) = e₁ + a e₂ + b e₄`
  and `(i, φi) = e₃ − b e₂ + a e₄`. So `E × 0 = Γ_0` and `Δ = Γ_1`; `0 × E = e₂ ∧ e₄`.

**Result (d)** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/Intersections.lean`:
- The determinant and the orientation:
  - `alternatingMap_eq_basis_det_smul`: `f(v) = det_b(v) · f(b)` for a top-degree alternating map with values in any
    vector space. This is stage 6's lemma in basis form, proved the same way, against linear functionals.
  - `ιMulti_four_eq_det_smul`, `omegaC_ne_zero`, `smul_omegaC_injective`: every 4-fold wedge is `det · ω`, and
    `ω ≠ 0`, so the intersection number is well defined.
- `endoGraph_mem`: every `Γ_φ` is Hodge (`Γ_φ = v ∧ Jv`, `planeClass_mem`).
- `endoGraph_mul_endoGraph`: **`Γ_φ · Γ_ψ = |φ − ψ|² = deg(φ − ψ)`**.
  - `vertClass_mul_endoGraph`, `endoGraph_mul_vertClass`: `(0 × E) · Γ_φ = 1`.
  - `vertClass_mul_self`, `endoGraph_mul_self`: all self-intersections are 0.
- Torsion counts:
  - `blockClass_mul_endoGraph`: `(E × 0) · Γ_φ = deg φ = #ker φ`.
  - `diag_mul_endoGraph`: **`Δ · Γ_φ = 1 − tr φ + deg φ = deg(1 − φ)`**, the Lefschetz number of `φ`.
  - `diag_mul_graph_i`: `Δ · Γ_i = 2`.
- `fourCurves_gram`: S43's four curves pair as `[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]`.
- `reducedClass`, `blockClass_mul_reduced`, `vertClass_mul_reduced`, `reduced_mul_reduced`, `reduced_mul_self`:
  - `D_φ = Γ_φ − (E × 0) − deg φ · (0 × E)` is orthogonal to both factors;
  - `D_φ · D_ψ = −2 Re(φψ̄)`, so `D_φ² = −2 deg φ ≤ 0`: **the Hodge index theorem on the graphs**.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
- All eight S47 modules import together. Stage 3(a) already has a general `graphClass` in the same namespace, so the
  new one is `endoGraph`.

**Results (a), (b), (d), (e)** `[script]`, `scripts/numerics/torsion_tamagawa.py` (exact, 0.3 s at `N = 500`, also
run at `N = 1500`):
- **(a) 11a1.**
  - `(b₂, b₄, b₆, b₈) = (−4, −20, −79, −21)`, `Δ = −11⁵`, `c₄ = 496`, `1728Δ = c₄³ − c₆²`.
  - `P = (5, 5)` has order 5 over `ℚ`: `2P = (16, −61)`, `3P = (16, 60)`, `4P = (5, −6) = −P`.
  - At all 94 good `p < 500`: `a_p` from point counts equals the `q^p` coefficient of `η(z)²η(11z)²`, and
    `5 ∣ #E(𝔽_p)`.
  - The gcd of the `#E(𝔽_p)` is 5. With injectivity, `E(ℚ)_tors = ℤ/5` exactly. The torsion reduces injectively at
    every good `p`.
  - `E(𝔽_p)[5]` has 25 points when `p ≡ 1 (mod 5)` and 5 points otherwise (`p < 160`). This fits
    `E[5] ≅ ℤ/5 ⊕ μ_5`, with Frobenius acting as `diag(1, p)`. The splitting is `[source, P]`: 11a1 is 5-isogenous to
    both other curves of its isogeny class, so it has two rational 5-subgroups (from memory of LMFDB 11.a, not
    fetched).
- **(b) The Tate monodromy**, `M_v` on `(ℤ/n)²` for `n ≤ 30`, `v ∈ {1, 2, 3, 5, 6}`.
  - The fixed subgroup has order `n · gcd(n, v)`, and `M_v` has order `n/gcd(n, v)`.
  - For `v = 1` the fixed subgroup is exactly `⟨ζ_n⟩ = μ_n`, the toric part.
  - For 11a1, `v = 5`, so `M_5 = 1` on `E[5]`: `E[5]` is unramified at 11.
- **(b′) Mazur and Ogg.**
  - The rational torsion of `J₀(N)`, `N` prime, has order `num((N − 1)/12)` (Mazur, `[source, S]`): 1 for the genus-0
    levels, 5 at 11, 4 at 17, 3 at 19, 11 at 23.
  - Ogg: `(0) − (∞)` is the divisor of the eta quotient `(η(z)/η(Nz))^r` for the least `r` satisfying Ligozat's
    conditions. Its order is `r(N − 1)/24`, which equals Mazur's number at every prime `N < 60`.
  - At level 11, `r = 12`: `(η(z)/η(11z))¹²` has divisor `5(0) − 5(∞)`.
- **(d) Intersections.**
  - `Γ_φ · Γ_ψ = |φ − ψ|²` on a grid of `(φ, ψ)`.
  - The four-curve Gram has determinant `−4`. The basis change `D_φ = Γ_φ − f₁ − deg φ · f₂` brings it to
    `U ⊕ ⟨−2⟩ ⊕ ⟨−2⟩`. With `NS(E × E) = U ⊕ End(E)(−2)` (`[source, S]`), the four curves are a `ℤ`-basis of
    `NS(E_i × E_i)`.
  - `E_i` (`y² = x³ − x`):
    - `#E(𝔽_p) = Δ · Γ_π = |1 − π|²` for some `π ∈ ℤ[i]` with `ππ̄ = p`, at all 44 primes `p ≡ 1 (mod 4)` below 500;
    - `8 ∣ #E(𝔽_p)` at those primes, and `a_p = 0` for `p ≡ 3 (mod 4)`;
    - the automorphism `[i]` has exactly 2 fixed points over `𝔽_p`, which is `Δ · Γ_i`.
  - **Hasse as Hodge index.** The Gram of `(E × 0, 0 × E, Δ, Γ_π)` has determinant `a_p² − 4p < 0` at every good `p`,
    for 11a1 and for `E_i`.
- **(e) The prime 11.**
  - Mod 11 there are 10 affine points, including the node `(5, 5)`, so `#Ẽ(𝔽₁₁) = 11` and `a₁₁ = 1`, the eta
    product's coefficient.
  - The tangent cone at the node is `v² − 3u²`, and `3 = 5²` mod 11; also `−c₆` is a square mod 11. So the reduction is
    split, and `Ẽ_ns(𝔽₁₁) ≅ 𝔾_m(𝔽₁₁)` has 10 points.
  - **All four non-zero torsion points reduce to the node.**
  - `v₁₁(Δ) = 5 = c₁₁` (`[source, S]`, Tate).
  - The torsion meets `E⁰(ℚ₁₁)` only in `O`, so `E(ℚ)_tors ≅ Φ₁₁ = ℤ/5`.
  - `c₁₁/|tors|² = 5/25 = 1/5 = L(E, 1)/Ω`, the BSD quotient checked in S48.

**What it means.**
- **One torsion group, seen four ways.** 11a1's `ℤ/5` is:
  - the rational point `(5, 5)`;
  - the `1` in `E[5] ≅ 1 ⊕ χ`, i.e. the Eisenstein congruence `a_p ≡ 1 + p`. The `χ = μ_5` is its Weil-pairing
    partner;
  - the component group at 11, since every torsion point lands on the node;
  - the cusp difference `(0) − (∞)` on `X₀(11) = 11a1`.
- **η twice at level 11.** `η(z)²η(11z)²` is the cusp form (it gives the `a_p`); `(η(z)/η(11z))¹²` is the function
  whose divisor makes the torsion. Stage 1's eta product and stage 7's torsion are two uses of the same `η`.
- **The bad prime hides from `E[5]`.**
  - `v₁₁(q) = 5` makes inertia act trivially on `E[5]`, so `E[5]` is unramified at 11.
  - This is the level-lowering condition (`ℓ ∣ v_p(Δ)`, Ribet, `[source, S]`). At level 1 there is no weight-2 cusp
    form, so the mod-5 representation must be Eisenstein.
  - Stage 1's chain `level 11 → (mod 5) → Eisenstein` is the same fact, read from the bad prime.
- **The integral shadow of the degeneration.** Over a field, stage 6 has `N : Gr₂ ≅ Gr₀`. Over `ℤ`, for the Tate
  curve, `N` is multiplication by `v`, and its cokernel `ℤ/v` is the component group (Grothendieck's monodromy pairing,
  `[source, S]`). The Tamagawa number is what the isomorphism loses integrally.
- **Intersection numbers count torsion.**
  - `Δ · Γ_φ = #ker(1 − φ)` is the number of fixed points of `φ` (Lefschetz); for Frobenius it is `#E(𝔽_p)`.
  - Positivity of `deg` (`D_φ² ≤ 0` off the hyperbolic plane) gives `|a_p| ≤ 2√p`. This is Weil's proof of the
    Riemann hypothesis for elliptic curves, here in the four curves' coordinates.

**Worked example.** `Δ · Γ_i`:
- In the complex order `(e₁, e₃, e₂, e₄)` the vectors are `(1,0,1,0)`, `(0,1,0,1)`, `(1,0,0,1)`, `(0,1,−1,0)`.
- Subtracting the first two rows from the last two leaves the block `[[−1, 1], [−1, −1]]`, of determinant `2`.
- The fixed points of `z ↦ iz` on `ℂ/ℤ[i]`: `(1 − i)z ∈ ℤ[i]`, so `z ∈ (1 − i)⁻¹ℤ[i]/ℤ[i]`, which has
  `|1 − i|² = 2` elements, `0` and `(1 + i)/2`. Over `𝔽_p` they are `O` and `(0, 0)`.

At `p = 13` for `E_i`: `13 = 3² + 2²`, `π = 3 ± 2i`, and `|1 − π|² = 4 + 4 = 8 = #E_i(𝔽₁₃)`, so `a₁₃ = 6 = 2 · 3`.

At `p = 31` for 11a1: `#E(𝔽₃₁) = 25`, so `a₃₁ = 7`. The Gram determinant is `49 − 124 = −75 < 0`, and all of `E[5]` is
rational over `𝔽₃₁`.

**Physical reading** (the unpublished notes on physical parallels A7).
- `1 − tr φ + deg φ` is a supertrace over `H⁰, H¹, H²` that counts fixed points: the shape of a Witten index localised
  on the fixed points of a symmetry.
- The Tate curve is a torus degenerating to a long thin cylinder glued with a twist. The vanishing circle winds
  `v = 5` times, and `c₁₁` counts those windings.

**Motif and four curves.**
- The four curves now have their intersection numbers in Lean: `E × 0 = Γ_0`, `0 × E`, `Δ = Γ_1`, `Γ_i`. By the script
  and `[source, S]` they are a `ℤ`-basis of `NS`, of discriminant `−4`.
- **The split, once more.**
  - The blocks `E × 0`, `0 × E` span the hyperbolic plane `U`, the diagonal side that `θ` sees.
  - The reduced graphs `D_φ`, the cross terms (`Hom`), carry `−2 · deg`, the norm form of `End(E)`.
  - The negativity of the cross terms is the Hasse bound. Replacing `Γ_i` by the graph of Frobenius turns the fourth
    curve into the point count.
- **The landscape.**
  - `a_p ≡ 1 + p (mod 5)` is the weight-2 sibling of `τ(p) ≡ 1 + p¹¹ (mod 691)`; both are `1 ⊕ χ^{k−1}`.
  - Both moduli are numerators of Eisenstein data: `691 ∣ num ζ(−11)` (`ζ(−11) = 691/32760`), and
    `5 = num((11 − 1)/12)` (Mazur's Eisenstein ideal, `[source, S]`).
- "Up to 3 / at 4" does not enter.

## Stage 7(c): isogenies on cycle classes, and S43's gap 64 (26 Nov 2026)

**Definitions.**
- An **isogeny** `f : A → B` of complex tori is a surjective homomorphism with finite kernel; its **degree** is
  `|ker f|`. Write `A = ℂ^g/Λ_A`, `B = ℂ^g/Λ_B`, with `f` induced by a linear map. Then `f(Λ_A) ⊆ Λ_B` has index
  `deg f = |det f|`, the determinant of `f` on `H₁` in lattice coordinates.
- The example is `f : A = E_i × E_{Ni} → B = E_i × E_i`, `(z, w) ↦ (z, w)`.
  - It is well defined because `ℤ + Niℤ ⊆ ℤ[i]`.
  - `ker f = 0 × (ℤ[i]/(ℤ + Niℤ)) ≅ ℤ/N`, generated by `(0, i)`. So the degree is `N`.
  - In lattice coordinates (`e₄ = (0, Ni)` on `A`, `e₄ = (0, i)` on `B`) it is `e₄ ↦ N e₄`.
  - It is a cyclic `N`-isogeny, so `(E_{Ni} → E_i)` is a point of `X₀(N)` (`[source, S]`), the curve of stage 7(b′).
- On `H₂ = Λ²H₁`:
  - **pushforward** `f_* = Λ²f` sends a curve's class to (the degree of `f` on the curve) × the image curve;
  - **pullback** `f^*` is the adjoint for the two intersection pairings, and gives the class of the preimage;
  - `f_*f^* = f^*f_* = deg f`.
- The **transcendental lattice** is `T = NS^⊥` in `H₂`.
  - For a lattice `L`, the **discriminant group** is `A_L = L^∨/L`, of order `|disc L|`.
  - For `NS` and `T` inside the unimodular `H₂`, `A_NS ≅ A_T` and `[H₂ : NS ⊕ T] = |A_T|` (the glue).
  - `L(n)` is `L` with its form multiplied by `n`.

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/Isogenies.lean`:
- `map_omegaC`, `exteriorPower_four_le`, `exists_mul_eq_smul_omegaC`:
  - `Λ(g)` multiplies `ω` by `det g`;
  - `Λ⁴ℝ⁴ = ℝω`, so any two classes of degree 2 have an intersection number.
- `map_mul_map_of_mul_eq`: **the projection formula `f_*x · f_*y = deg f · (x · y)`**. `Λ(g)` is an algebra map, and
  the top degree scales by `det g`.
- `det_isogN`, `map_isogN_blockClass`, `map_isogN_vertClass`:
  - `deg f = N`;
  - `f_*[E × 0] = [E × 0]`;
  - `f_*[0 × E_{Ni}] = N · [0 × E_i]`.
- `map_isogN_transOne`, `map_isogN_transTwo`: `f_* t_k(A) = N · t_k(B)` for S43's `t₁ = e₃₄ − N e₁₂`,
  `t₂ = e₁₄ − N e₂₃`.
- `transOne_one_sq`, `transTwo_one_sq`, `transOne_one_mul_transTwo_one`: `T(B)` has Gram `diag(2, 2)`, computed
  directly.
- `pairing_of_isogN`, `transOne_sq`, `transTwo_sq`, `transOne_mul_transTwo`: **`T(A)`'s Gram `diag(2N, 2N)` follows from
  `T(B)`'s and the degree**: `N² · 2 = N · t_k(A)²`, by the projection formula and `ω ≠ 0`. S43's `wedgeZ_tN` computed
  it directly; here it is derived.
- `eight_mul_eight_eq_sixty_four`: `8 · 8 = (2 · 2) · 4² = 64`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only. All nine S47 modules import together.

**Results** `[script]`, `scripts/numerics/isogeny_classes.py` (exact integer lattices, 0.05 s). `NS` and `T` are
recomputed from scratch as integer kernels, and `f^*` is the adjoint of `Λ²f`. For `N = 1, …, 8`:
- `NS(A) ≅ U ⊕ ⟨−2N⟩ ⊕ ⟨−2N⟩`, `T(A) ≅ diag(2N, 2N)` and `[Λ² : NS ⊕ T] = 4N²`, as S43 found.
- The projection formula holds on all of `NS ⊕ T`, and `f_*f^* = f^*f_* = N`.
- **`f^*T(B) = T(A)`** (index 1) and `f_*T(A) = N · T(B)` (index `N²`). `[NS(A) : f^*NS(B)] = N` and
  `[NS(B) : f_*NS(A)] = N³`.
- Ten curves (`z₂ = αz₁` for several `α ∈ ℚ(i)`, and `0 × E`) are Hodge. Each has `deg(f|C) = [Λ_B ∩ L : Λ_A ∩ L]`
  dividing `N`, `f_*[C_A] = deg(f|C)·[C_B]` and `f^*[C_B] = (N/deg(f|C))·[C_A]`.
- Contrasts:
  - endomorphisms of `B`: `[1+i] × 1` (degree 2) and `[2]` (degree 16) give `f^*T(B)` of index 2 and 16 in `T(B)`;
  - in every case `[T(A) : f^*T(B)]² · disc T(A) = deg² · disc T(B)`.
- For `T = diag(n, n)`, `Hom(T^∨, T) ∩ ℤ[ι] = nℤ[ι]`, of index `n² = |A_T|`.

**The gap 64, read through the isogeny** (`[hand]`, with the results above).
1. `f^*` multiplies the pairing by `N`, so `f^*T(B)` is a copy of `T(B)(N)` inside `T(A)`.
2. Both have discriminant `4N²`, so the inclusion has index 1: **`f^*T(B) = T(A)`, i.e. `T(A) ≅ T(B)(N)`**
   (`[script]`, `N ≤ 8`; the Gram is `[Lean]`).
3. On a rank-2 lattice, multiplying the form by `N` multiplies the discriminant by `N²`. So
   `|A_{T(A)}| = |A_{T(B)}| · N²`, and at `N = 4`, **`64 = 4 · 4²`**.
4. The 4 belongs to `E_i × E_i` itself: `T(B) = diag(2, 2)` is `ℤ[i]` with twice its norm form, and
   `A_T = (ℤ/2)²`. The 16 is `deg(f)²`.
5. S43's example: `T(X)` of the Fermat quartic is `T(E_i × E_{4i}) = diag(8, 8)` (Shioda–Inose, `[source, S]` in
   S43).
   - The integral Hodge classes in `T ⊗ T` correspond to `Hom(T^∨, T) ∩ ℤ[ι] = 8ℤ[ι]`, of index `8² = 64 = |A_T|` in
     the rational Hodge endomorphisms `ℤ[ι]`.
   - Through the isogeny, `8 = 2 · 4`: the 2 of `ℤ[i]`'s doubled norm form, times the degree 4.
6. The Kummer route gives the same number.
   - `E_i × E_{2i} → E_i × E_i` has degree 2, so `T = diag(4, 4)` and `|A_T| = 4 · 2² = 16`.
   - The Kummer surface doubles `T` (`T(Km A) = T(A)(2)`, Morrison, `[source, S]`), which multiplies by another `2²`.
7. **Saturation matters.** For endomorphisms (`[1+i] × 1`, `[2]`), `f^*T(B)` is a proper sublattice of `T(B)`.
   "`T` scales by the degree" is the saturated case, which the cyclic isogeny `E_{Ni} → E_i` gives.
8. **Curves.** Pushforward and pullback multiply subtorus classes by divisors of the degree: `deg(f|C)` and
   `N/deg(f|C)`.

**What it means.**
- `64 = |A_T|` is the glue between the algebraic and transcendental parts of `H₂`: `[H₂ : NS ⊕ T] = |A_T|`.
- An isogeny of degree `d` multiplies the transcendental form by `d` (when `f^*T` is saturated), so the glue grows by
  `d²`.
- Isogenous varieties have the same rational Hodge theory and differ exactly in such finite groups. This is the
  integral side of the cycle story (stage 8(c), L2).
- On abelian surfaces the integral Hodge conjecture holds in degree 2 (Lefschetz `(1, 1)`, `[source, S]`), so the gap
  is not a failure. It measures how far `NS ⊕ T` is from `H₂`, and how far `Hom(T^∨, T)` is from `End(T)`.

**Worked example** (`N = 4`).
- `t₁(A) = e₃₄ − 4e₁₂` in `A`'s coordinates, and `f_* t₁(A) = e₃ ∧ 4e₄ − 4e₁₂ = 4(e₃₄ − e₁₂) = 4 t₁(B)`.
- `(f_* t₁)² = 16 · 2 = 32`, which is `4 · t₁(A)²`, so `t₁(A)² = 8 = 2N`. Discriminant: `8 · 8 = 64 = 4 · 16`.
- `0 × E_{4i}`: `H₁ = ⟨(0, 1), (0, 4i)⟩` sits in `⟨(0, 1), (0, i)⟩` with index 4. So
  `f_*[0 × E_{4i}] = 4[0 × E_i]`, and `f^*[0 × E_i] = [0 × E_{4i}]` (the preimage is connected).
- `E × 0`: `f` has degree 1 on it, so `f_*[E × 0] = [E × 0]`. The preimage of `E_i × 0` is `E_i × ker f`, four
  translates, so `f^*[E_i × 0] = 4[E_i × 0]`.

**Physical reading** (the unpublished notes on physical parallels A8). An isogeny with kernel `G` is a quotient by a finite group of
translations: a free orbifold. It changes the charge lattice by a finite index and leaves all rational data alone. The
discriminant group, S43's "torsion flux" group, is where it shows.

**Motif and four curves.**
- The four curves of `E_i × E_{4i}` are not those of `E_i × E_i`.
  - `Hom(E_i, E_{4i}) = 4ℤ[i]`, of minimal degree 4, so `Δ` and `Γ_i` are not graphs there.
  - The graph lattice is `⟨−8⟩²` instead of `⟨−2⟩²`.
- **In the split:** the blocks (`U`) pass through the isogeny unimodular, and the cross terms (`Hom`, the `⟨−2N⟩²`)
  absorb the degree. The integral gap lives in the cross terms.
- "Up to 3 / at 4" does not enter.

## Stage 8(a): the frontier atlas, and the first open case in our coordinates (26 Nov 2026)

**Definitions.**
- An abelian variety `A` of dimension `2n` is **of Weil type** for an imaginary quadratic field `K` if `K ⊆ End⁰(A)`
  and `K` acts on the tangent space with multiplicities `(n, n)`.
  - Then `V = H₁(A, ℚ)` is a `K`-vector space of dimension `2n`.
  - A `K`-compatible polarisation is `E = −Im h` for a `K`-hermitian form `h` of signature `(n, n)` (`[source, S]`,
    van Geemen's notes; stage 5).
- The **Weil classes** are `Λ^{2n}_K V`, a `K`-line, so a `ℚ`-plane in `Λ^{2n}_ℚ V`: the real and imaginary parts of
  the `K`-determinant `w`. **They depend on the `K`-action only, not on `h`.**
- The **discriminant** (Markman's convention, S47-SOURCES item 2) is `det h ∈ ℚ^×/Nm K^×`.
  - `h` is **split** if the discriminant is the class of `(−1)ⁿ`.
  - For `K = ℚ(i)` the norms are the non-zero sums of two rational squares, so in dimension 6, `h` is split iff
    `−det h` is a sum of two rational squares (`IsSplitSixfold`).
- The **Witt index** of `h` is the largest dimension of a `K`-subspace on which `h` vanishes. A **hyperbolic plane**
  `H` has a basis `w, w′` with `h(w, w) = h(w′, w′) = 0` and `h(w, w′) = 1`; its determinant is `−1`.
- **Our coordinates** (stage 5(a)):
  - `V = ℚ¹²`, with slot `k = span(e_k, e_{6+k})`;
  - `K` acts by `M_ε` with `ε = (+, +, +, −, −, −)`;
  - the polarisation with weights `w = (w₀, …, w₅)` is `E_w = Σ_k w_k e_k^* ∧ e_{6+k}^*`;
  - this is the hermitian form `h = diag(ε_k w_k)`, so `det h = −w₀⋯w₅`.
- An **exceptional class** is a Hodge class outside the divisor algebra (stage 5(a)).

**Result 1: the atlas** (`[source, P]`, S47-SOURCES items 1–2; printed by `frontier_atlas.py` A).

| dim | exceptional classes | algebraic? | source |
|---|---|---|---|
| 1, 2 | none | — | classical |
| 3 | none, on `X` and on every power (`Hg = Sp_D`) | — | MZ 1999 §5.2 |
| 4 | Weil classes: MZ cases (a), (b), and (c) (type III, every `k ⊂ D`) | yes, every `K` and every discriminant (Markman Cor. 1.6.1) | Markman 2502.03415 |
| 4 | Mumford type (d): none on `X`, non-Weil classes on `X²` | `X²` has dimension 8, outside the next row's theorem | MZ 1999 Thm 0.1(iii) |
| 5 | (e), (f): pull-backs of Weil classes from quotient fourfolds; (g): none on `X`, `Hg ≠ Sp_D`; simple: none (Tankeev) | **the Hodge conjecture holds in dimension `≤ 5`** | MZ 1999 Thm 0.2; Markman ICM Cor. 1.3 |
| 6 | Weil `(3, 3)`, every `K`, discriminant `−1` (split) | yes (Markman Thm 1.5.1) | Markman 2502.03415 |
| 6 | Weil `(3, 3)`, discriminant `≠ −1` | **open** | Mostaed 2603.20268 |
| 6 | the classes `ℚ(i)`, `[−3]` and `ℚ(√−3)`, `[−2]` | claimed: unrefereed, primarily AI-generated | Hexagon 2610.00477, 2610.00246 (listing only) |

Sixfolds not of Weil type, and Mumford's `X²`, are not surveyed further (ledger L6).

**Result 2: the first open case in our coordinates** (`[script]`, `scripts/numerics/frontier_atlas.py`, exact over
`ℚ`, 0.5 s, built on `lefschetz_hodge.py`).
- **B. Three data.** The weights are `w = (1,1,1,1,1,1)`, `(2,1,1,1,1,1)` and `(1,1,3,1,1,1)`, so
  `det h = −1, −2, −3`.
  - The flip `e_{6+k} ↦ ε_k e_{6+k}` carries `(M_ε, E_w)` to `(M, E_h)`, with `M = i` on every slot.
  - In each case `dim u(h) = 36` and `dim su(h) = 35`.
  - The base point `J = M_ε` lies in `su(h)`, and `E_w(x, Jx)` is positive definite. So **`(ℝ¹²/ℤ¹², J) = E_i⁶` lies
    on all three families**, each time with a different polarisation.
  - The centraliser of `J` in `su(h)` has dimension 17, so each family has real dimension 18 = complex dimension
    `9 = 3 · 3`.
- **C. The Hodge computation cannot see the discriminant.** For all three data:
  - the Hodge dimensions in degrees 0, 2, …, 12 are `(1,1,1,3,1,1,1)`;
  - the Lefschetz dimensions, which equal the divisor-algebra dimensions, are `(1,…,1)`;
  - `su(h)` kills `Re w` and `Im w`, and `D_M w = 6i·w`;
  - Hodge in `H⁶` is `⟨γ³, Re w, Im w⟩`, and the Weil classes are not Lefschetz;
  - the Weil plane is the same subspace of `Λ⁶ℚ¹²` for all three; only the polarisation class `γ` changes.
- **D.** `det(P* h P) = N(det P) · det h` for random Gaussian-integer `P`.
- **E. Witt index, by gluing.** Pair slot `k` with slot `3 + k`.
  - The binary form `⟨w_k, −w_{3+k}⟩` has an isotropic `K`-line iff `w_k/w_{3+k} = |φ|²` for some `φ ∈ ℚ(i)`.
  - That line is then the graph of `φ`, of degree `|φ|²` (stage 7(a)).
  - `w = (1,…,1)`: `φ = 1` three times, so the Witt index is 3.
  - `w = (2,1,…,1)`: `φ = 1 + i` on the first pair (stage 7(c)'s `[1+i]`, degree 2), so the Witt index is 3.
  - `w = (1,1,3,1,1,1)`: two pairs glue, and the third needs `|φ|² = 3`. No such `φ` exists:
    - squares mod 3 are 0 and 1, so `x² + y² ≡ 0 (mod 3)` forces `3 ∣ x, y`, and then `3 ∣ z` (descent);
    - equivalently, the Hilbert symbol `(3, −1)₃ = −1`;
    - a box search finds nothing for `z ≤ 300`.
  - **Witt index exactly 2: `h = H ⊥ H ⊥ ⟨3, −1⟩`, with an anisotropic residue.**
- **F. Discriminant classes of signature `(3, 3)`**, squarefree `d ≤ 30`, `det h = −d`.
  - `d` is split iff every Hilbert symbol `(d, −D)_p` is 1 (Hasse's norm theorem).
  - This agrees with a box search for `x² + D y² = d z²`, and with integral norms (class number one).
  - `ℚ(i)`: split for `1, 2, 5, 10, 13, 17, 26, 29`; non-split for `3, 6, 7, 11, 14, 15, 19, 21, 22, 23, 30`.
  - `ℚ(√−3)`: split for `1, 3, 7, 13, 19, 21`; non-split for the others.
  - **The first non-split class is `[−3]` for `ℚ(i)` and `[−2]` for `ℚ(√−3)`**: in each case the smallest inert prime.
- **G. At the CM point the Weil classes are cubic in cross-term divisors.**
  - At `J`, `w = −(w₀ ∧ w₃) ∧ (w₁ ∧ w₄) ∧ (w₂ ∧ w₅)`.
  - Each `w_k ∧ w_{3+k}` has `J`-weight `i + (−i) = 0`. Its real and imaginary parts are rational `J`-invariant
    classes of degree 2, supported on the cross terms of slots `k` and `3 + k` only.
  - So `Re w` and `Im w` are Lefschetz at `E_i⁶`, on the split and the non-split family alike.

**Result 3** (`[Lean]`, `tau-track/TauTrack/WeilClasses/Discriminant.lean`).
- `exists_int_of_rat`: a rational solution of `x² + D y² = d` clears to `a² + D b² = d c²` with `c ≠ 0`.
- `int_sum_two_sq_eq_prime_mul_sq`, `not_sum_two_rat_sq_of_prime`: **a prime `p ≡ 3 mod 4` is not a sum of two rational
  squares.**
  - The proof is a descent through `ZMod p`, using Mathlib's `mod_four_ne_three_of_sq_eq_neg_sq'` (`−1` is not a
    square mod `p`).
- `IsSplitSixfold`, `not_isSplitSixfold_of_prime`, `not_isSplitSixfold_three`, `isSplitSixfold_one`,
  `isSplitSixfold_two`, `det_weilOne`–`det_weilThree`, **`weilSixfold_split_nonsplit`**:
  - stage 5(a)'s sixfold is split, and so is `w = (2,1,…,1)`;
  - `w = (1,1,3,1,1,1)` is not.
- `int_sq_add_three_sq_eq_two_mul_sq`, `not_norm_sqrtNegThree_two`: `x² + 3y² = 2` has no rational solution (descent
  mod 3), so `[−2]` is non-split for `ℚ(√−3)`.
- `det_conjTranspose_mul_mul`: `det(P^*HP) = (star(det P) · det P) · det H` over any commutative `*`-ring.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

**What it means** (`[hand]` unless marked).
1. **Split and non-split are the same over `ℝ`.**
   - All signature-`(3, 3)` hermitian forms are isometric over `ℝ`. So the period domains, the real Hodge groups and
     every invariant dimension coincide (C), and stage 5(b)'s theorem covers both.
   - The discriminant lives in `ℚ_{>0}/Nm K^×`. For `ℚ(i)` that group is `⊕_{p ≡ 3 (4)} ℤ/2`: one bit for each inert
     prime. It is purely arithmetic.
2. **Split ⇔ Witt index 3 ⇔ `h ≅ H³`.**
   - (⇐) `H³` has determinant `(−1)³`.
   - (⇒) Landherr: rank, signature and discriminant classify hermitian forms over `K/ℚ` (`[memory]`).
   - The open form is `H ⊥ H ⊥ ⟨3, −1⟩`.
   - In our coordinates, Markman's case is the one where all three slot pairs glue rationally. The open one has two
     glued pairs and one that would need an element of `ℚ(i)` of norm 3.
3. **A generic non-split member is never isogenous to a generic split one.**
   - A generic member has `End⁰ = K` and Néron–Severi rank 1: the Rosati-symmetric elements of `K` are `ℚ`
     (`[source, S]`).
   - So a `K`-linear isogeny `f : X → Y` has `f^*h_Y = λh_X`. Taking determinants, `N(det f) · det h_Y = λ⁶ det h_X`,
     so the two classes agree. A `K`-antilinear `f` gives the same, because `det h` is rational.
4. **Over `ℚ(√3)` they meet.**
   - `P = diag(1, 1, √3, 1, 1, 1)` is `K`-linear with `P^*h_split = h_non-split`.
   - `J ↦ PJP⁻¹` carries the non-split family onto the split one, and `Λ⁶_K P` multiplies `w` by `√3`.
   - So each non-split member is isomorphic to a split member as a real Hodge structure with `ℚ(√3)`-structure, but
     not rationally (3). There is no contradiction: Hodge classes with coefficients in a real field `F` are not
     `F ⊗` (rational Hodge classes), because `J` is not rational.
5. **The atlas in one sentence.** Exceptional classes are born at 4. They are algebraic through dimension 5, and in
   dimension 6 for split Weil forms. The first open case known to us is a sixfold whose rational hermitian form is one
   hyperbolic plane short.

**Worked example.** `K = ℚ(i)`, `h = diag(1, 1, 3, −1, −1, −1)`, `det h = −3`.
- `e₀ + e₃` and `e₁ + e₄` (in `K`-coordinates) are isotropic and orthogonal: `1 − 1 = 0`.
- On slots 2, 5 the form is `3|x|² − |y|²`. It is isotropic iff `|y/x|² = 3`.
  - Mod 3, the sums `x² + y²` over residues `(x, y) = (0,0), (0,1), …, (2,2)` are `0, 1, 1, 1, 2, 2, 1, 2, 2`, and
    only `(0, 0)` gives 0. So
    `x² + y² = 3z²` descends to `z = 0`.
  - The Hilbert symbols are `(3, −1)₂ = −1`, `(3, −1)₃ = −1`, `(3, −1)_∞ = 1`, with product 1.
- Against the split control `w = (2,1,1,1,1,1)`: `v = e₀ + (1 + i)e₃` has `h(v, v) = 2 − |1 + i|² = 0`.
- At `E_i⁶`, `w₀ ∧ w₃ = (e₀ − ie₆) ∧ (e₃ − ie₉) = (e₀∧e₃ − e₆∧e₉) − i(e₀∧e₉ + e₆∧e₃)`. Both parts are `J`-invariant
  cross terms between slots 0 and 3.

**Physical reading** (analogy; the unpublished notes on physical parallels A9).
- The discriminant behaves like a discrete theta angle, or discrete torsion: one `ℤ/2` label for each inert prime.
- It is invisible to the classical moduli space (everything over `ℝ` agrees) and is seen only by the rational
  structure, the "charge lattice" of A8.
- The open sixfold is stage 5(a)'s with one flux quantum changed from 1 to 3.
- The `ℚ(√3)`-isometry is a duality that exists only after the charge lattice is extended by `√3`.

**Motif, four curves, the split.**
- *Motif.* "At 4" exceptional classes are born, and they are now algebraic there. The frontier sits at 6, where the
  form needs three hyperbolic planes and the non-split one has two.
- *Four curves.* Each slot pair is glued by a graph `Γ_φ`, as `Δ = Γ₁` and `Γ_i` glue `E_i × E_i`. By stage 7(a),
  `Γ_φ · Γ_ψ = |φ − ψ|²`, so the available degrees are the norms of `ℚ(i)`, and 3 is not one of them.
- *The split.* At `E_i⁶` the Weil classes are cubic in cross-term divisors, `Hom(slot k, slot 3 + k)`, and never use
  the blocks. Being non-split means one cross term cannot be glued rationally.

## Stage 8(b): the Fermat sixfold `X^6_{44}`, and the characters no construction reaches (26 Nov 2026)

**Definitions.**
- The **Fermat variety** `X^n_d` is `x₀^d + ⋯ + x_{n+1}^d = 0` in `ℙ^{n+1}`. Here `n = 6` and `d = 44`.
- The group `μ_d^{n+2}/μ_d` (multiply each coordinate by a `d`-th root of unity) acts on `X^n_d`. Its characters
  split the primitive middle cohomology into lines.
  - A **character** is a tuple `a = (a₀, …, a_{n+1})` with `aᵢ ∈ {1, …, d − 1}` and `∑ aᵢ ≡ 0 (mod d)` (S42
    `fermatChars`).
  - Each character indexes one line of `H^n_prim`.
- **Level and Shioda's criterion** (S43 stage 3).
  - Write `⟨x⟩` for the representative of `x mod d` in `{1, …, d − 1}`. The **level** of `a` is
    `∑ ⟨aᵢ⟩ / d`; the line lies in `H^{p,q}` with `q = level − 1`.
  - The rational Hodge classes are spanned (after Galois descent, `t ∈ (ℤ/d)^×` acting by `a ↦ ta`) by the characters
    whose level is `(n + 2)/2` under **every** unit `t`.
- **Tuples** of any length `l`, following MMRV: a tuple is **Hodge** if `∑ ⟨t aᵢ⟩ = d l/2` for every unit `t`.
  Odd lengths occur for even `d`, e.g. `ε = (d/2)`.
- **Ways to reach a Hodge tuple** (MMRV §3–4 restating Shioda and Aoki, `[source, P]`; our reading, S43 stage 3):
  - **linear**: the entries pair off as `a + b ≡ 0`, plus singletons `ε`. These are the classes of linear subspaces.
  - **join**: the tuple contains a proper Hodge sub-tuple (then the rest is Hodge too). The class lives on Shioda–Katsura's
    inductive structure, built from two smaller Fermat varieties.
  - an **atom** (indecomposable Hodge tuple) that is **quasi-decomposable**: adding a pair `(b, d − b)` lets it split
    into non-linear Hodge tuples (Shioda).
  - an atom that is **standard**: `(i, i + d/p, …, i + (p − 1)d/p, −pi)` for a prime `p ∣ d` (Aoki). For `d = 44` and
    `p = 2` this is `(i, i + 22, −2i)`.
  - A tuple is **reached** if it is linear, a quasi-decomposable or standard atom, or a join of reached tuples.
- MMRV's **exceptional tuples** `ξ_q` are what remains after Aoki's theorem. **`ξ₄₄ = (8, 11, 15, 19, 27, 31, 43)`** is
  from their Table 2.

**Result 1** (`[script]`, `scripts/numerics/fermat_sixfold_44.py`, exact, 10 s, built on S43's
`fermat_hodge_characters.py`).
- **A.** Hodge tuples of degree 44 by length 1, …, 8 (multisets): `1, 22, 42, 293, 743, 3164, 8814, 29610`.
  - The enumeration uses the exact `t = 1` sum `22l` as a pruning bound.
  - It agrees with S43's enumeration of characters for `l = 2, 4`.
- **B.** Atoms by length: `1, 21, 20, 20, 30, 50, 100, 220`. The linear atoms are exactly `(22)` and the 21 pairs
  `(a, 44 − a)`.
- **C. The atoms that are not quasi-decomposable:**
  - length 3: exactly the 20 standard tuples `(i, i + 22, −2i)`;
  - length 7: exactly the 20 tuples `tξ₄₄`, `t ∈ (ℤ/44)^×`, the Galois orbit of `ξ₄₄` (trivial stabiliser);
  - lengths 4, 5, 6 and 8: none.
- **D. On `X^6_{44}` (length 8) the unreached Hodge characters are exactly the 20 multisets `tξ₄₄ ⊔ (22)`.**
  - Each has exactly two proper Hodge sub-tuples, `tξ₄₄` and `(22)`, so the join `ξ₄₄ ∗ ε` is its only decomposition.
  - As ordered characters this is `20 · 8! = 806400` lines. The set is Galois-stable, so they span a `ℚ`-subspace of
    dimension 806400 of the Hodge classes in `H^{3,3}`.
  - The surface (`l = 4`) and the fourfold (`l = 6`) of degree 44 are entirely reached: the obstruction first
    appears in dimension 6.
- **E. Totals.**
  - `dim H⁶_prim(X^6_{44}) = (43⁸ + 43)/44 = 265,640,915,401`.
  - The Hodge characters number 822,935,947, of which 311,839,627 are linear.
  - The unreached ones are 806,400, which is 0.098% of the Hodge classes.
- **F.** Every unreached character has level 4 under all 20 units: type `(3, 3)` in every Galois conjugate.
- **G.** MMRV's set `Q` up to 70 is `12, 15, 20, 21, 28, 33, 35, 39, 44, 51, 52, 55, 57, 65, 68, 69`. The open
  degrees `44 = 4·11`, `51 = 3·17`, `52 = 4·13` and `68 = 4·17` lie in it.

**Result 2** (`[Lean]`, `tau-track/TauTrack/FermatVarieties/Sixfold44.lean`, all by `decide`).
- `chi44`, `chi44_mem`: `χ = (8, 11, 15, 19, 27, 31, 43, 22)` is a character of `X^6_{44}`.
- `chi44_hodge`: **level 4 under every unit of `ℤ/44`**.
- `IsHodgeSub44`, `chi44_hodge_subtuples`: **the only proper Hodge sub-tuples are `ξ₄₄` and `(22)`.** All 254 proper
  subsets are checked against all 20 units.
- `xi44_stabiliser`: no unit `t ≠ 1` maps the entries of `ξ₄₄` into themselves, so the orbit has `φ(44) = 20` members.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
- A sanity run confirmed that `decide` evaluates: it proves the true sub-cases and rejects a false variant.

**What it means.**
1. **MMRV's frontier, reproduced exhaustively in our framework** (`[script]`, under our reading of their criteria).
   - MMRV state that the open classes of `X^6_{44}` are those whose characters involve `ξ₄₄` (`[source, P]`).
   - The classification finds exactly that set, 20 multisets, and nothing else. In particular there is no further
     exceptional atom of length `≤ 8` in degree 44.
2. **The wall is one indecomposable piece.** Every open character is the join of the linear `ε = (22)` with an
   exceptional tuple of length 7. The `ε` factor is reached by everything; the obstruction is entirely in `ξ₄₄`.
3. **The frontier is thin but not small.** 806,400 of 822,935,947 Hodge lines (about 1 in 1000) are open. The other
   99.9% are linear, joins, quasi-decomposable or standard.
4. **The Fermat frontier is a CM-abelian frontier** (`[source, S]`, Shioda–Katsura).
   - `X^6_{44}` is, after blowing up, a quotient of a product of six Fermat curves `F₄₄` by a finite group.
   - So the open classes pull back to Hodge classes on a power of the CM Jacobian `J(F₄₄)`, with CM by subfields of
     `ℚ(ζ₄₄)`. Their algebraicity there would give it on `X^6_{44}`.
   - Stage 8(a)'s open case also passes through a CM point, `E_i⁶`.

**Worked example.**
- `χ = (8, 11, 15, 19, 27, 31, 43, 22)`, with `∑ = 176 = 4 · 44`, so the level is 4.
- `t = 3`: `3χ ≡ (24, 33, 1, 13, 37, 5, 41, 22)`, with `∑ = 176`, so the level is again 4.
  - The first seven entries sum to `154 = 22 · 7`, and `(22)` gives `22 · 1`: both pieces are Hodge tuples.
  - Sorted, the seven are `(1, 5, 13, 24, 33, 37, 41)`, the first entry of the script's non-quasi-decomposable list.
- A pair such as `(8, 43)` sums to 51, not 44, so it is not linear. Of the 254 proper sub-tuples only `ξ₄₄` and `(22)`
  pass all 20 units.
- Against the standard atoms: `(1, 23, 42)` has `⟨t·⟩` sums `66 = 44 · 3/2` for every `t`; it is reached (Aoki).

**Physical reading** (analogy; the unpublished notes on physical parallels A10).
- The Fermat hypersurface is the geometric phase of the Landau–Ginzburg model `W = ∑ xᵢ^d` (Greene–Vafa–Warner,
  Gepner, `[memory]`). A character is a state whose fields carry charges `aᵢ/d`.
- Shioda's criterion asks that the total charge be the same in every Galois-twisted sector `t`.
- A join is a product of decoupled sectors (`W = W₁ + W₂`). `ξ₄₄` is a seven-field state that is neutral in every
  twisted sector and cannot be split into neutral pieces.

**Motif, four curves, the split.**
- *Motif.* MMRV's set `Q` treats 4 as a prime. Degree 4 is the base case where everything is linear (the quartic; S43's
  four curves through Shioda–Inose). The first open degree is `4 · 11`, in dimension 6 (lead "At 4").
- *Four curves.* The linear characters, pairs `(a, −a)` and `ε`, are the classes of linear subspaces, the higher
  analogue of the lines on the Fermat quartic that give S43's four-curve lattice. At `d = 44` they are 311,839,627 of
  the Hodge characters.
- *The split.* The open character is a join `ε ∗ ξ₄₄`. The `ε` factor is the trivially reached block; the wall is
  entirely in the indecomposable factor.

## Stage 8(c): the integral wall (26 Nov 2026)

**Definitions.**
- Work in homology: `H_{2d}(A, ℤ) = Λ^{2d}H₁` with `H₁ = ℤ^{2g}`, basis `e₁, …, e_g, f₁, …, f_g`. The **Pontryagin
  product** (push-forward along the group law `A × A → A`) is the wedge product of `Λ^*H₁`. A `k`-dimensional subtorus
  spanned by lattice vectors `u₁, …, u_{2k}` has class `u₁ ∧ ⋯ ∧ u_{2k}` (stage 3(a)).
- `ν_k = e_k ∧ f_k`, and `γ = ∑_k ν_k`, the **minimal class**: Poincaré dual to `θ^{g−1}/(g−1)!`. The classes `ν_k`
  commute and square to zero, so `γ^d = d!·e_d(ν)` (stage 3(b)). `e_d(ν)` is the **divided power** `γ^{[d]} = γ^d/d!`,
  Poincaré dual to `θ^{g−d}/(g−d)!`.
- An **integral Hodge class** is a lattice vector of `Λ^{2d}H₁` that is a Hodge class. The **integral Hodge
  conjecture** asks that every one be the class of an algebraic cycle with `ℤ`-coefficients.
- For a very general ppav, write the algebraic classes of codimension `c` as `n_c·ℤθ^c/c!` (they lie in the rank-1
  lattice of result A3). The **index** `n_c` measures the wall: `n_c = 1` is the integral Hodge conjecture in
  codimension `c`.
- The **closure** of a set of algebraic classes: the subgroup they generate under both products. Intersection:
  `θ^a/a! · θ^b/b! = C(a+b, a)·θ^{a+b}/(a+b)!`. Pontryagin: codimensions `a, b ↦ a + b − g`, with coefficient
  `C(2g − a − b, g − a)` (the dimensions add, result B1). Both products of algebraic cycles are algebraic.

**Result A** (`[script]`, `scripts/numerics/integral_wall.py`, exact, standard library, 0.3 s).
1. **`E_i⁴`: everything, in every degree** (S43 stage 5 extended from `H₂, H₄` to `H₆, H₈`). The 16 curves (the four
   curves of `E_i × E_i` on each pair of factors: 4 axes, 6 diagonals, 6 graphs of `i`) and their Pontryagin products
   span the integral Hodge lattice of `Λ^{2d}ℤ⁸` for `d = 1, 2, 3, 4`. The ranks are 16, 36, 16, 1 (the rational
   Hodge dimensions), and every elementary divisor is 1.
2. **A generic product** `E₁ × E₂ × E₃ × E₄` (no CM, pairwise non-isogenous; Hodge group `SL₂⁴`, Imai 1976,
   `[source, S]`). The `sl₂⁴`-invariants of `Λ^{2d}ℚ⁸` have dimension `C(4, d)` and are spanned by the coordinate
   subtori `∏_{k∈T} ν_k`. These are distinct basis monomials with coefficient `±1`, so their span is saturated.
3. **The very general ppav** (Hodge group `Sp_{2g}`, `[memory]`).
   - For `g = 2, 3, 4` the `sp_{2g}`-invariants of `Λ^{2d}ℚ^{2g}` are `ℚγ^d` in every degree.
   - For `g ≤ 8` every coefficient of `γ^d` is `±d!` on `C(g, d)` monomials. So `γ^d/d!` is a primitive lattice vector,
     and **the integral Hodge lattice in each degree is `ℤγ^d/d!`**: the divided power.
   - A simple `A` has no subtori but `0` and `A`.
4. **The closure**, iterated to a fixed point from three inputs:
   - from `θ` and the subtori `0`, `A`: **`n_c = c!` exactly**, for `g = 2, …, 9`; the products add nothing;
   - adding the curve class `γ` (a Jacobian: the Abel–Jacobi curve `W₁`): **every `n_c = 1` iff `g ≤ 3`**; at `g = 4`
     the closure stops at `n₂ = 2`;
   - adding `2γ` (a Prym, below): **every `n_c ≤ 2` iff `g ≤ 5`**; at `g = 6` it stops at `(n₂, …, n₅) = (2, 6, 8, 2)`.
   - Both thresholds are arithmetic, checked to `g = 12`: the closure from `m·γ` (`m = 1, 2`) reaches `n_c ∣ m` for all
     `c` iff `min(c, g − c) ≤ m` for all `c`, i.e. iff `g ≤ 2m + 1`.
5. **Dimension counts.** `dim M_g = 3g − 3` (`g ≥ 2`), `dim R_{g+1} = 3g` (double covers of curves of genus `g + 1`,
   whose Pryms have dimension `g`), `dim A_g = g(g + 1)/2`. Jacobians can fill `A_g` only for `g ≤ 3`, Pryms only for
   `g ≤ 5`. At `g = 4` the Jacobian locus is a divisor, the zero locus of Schottky's `J` (stage 9).
6. **The wall height on a very general ppav**, `2 ≤ c ≤ g − 1`.
   - Upper bound: 1 for `g ≤ 3` (every ppav is a Jacobian or a product of Jacobians, `[memory]`; Poincaré's formula
     `[source, S]`); 2 for `g = 4, 5`: the very general ppav is a Prym (the Prym map is dominant, `[memory]`), on Pryms
     `2γ_θ` is algebraic (Beckmann–de Gaay Fortman, Thm 1.2, `[source, P]`), then 4 above; `c!` for `g ≥ 6` (our
     sources give nothing better).
   - Lower bound: **claimed** even for `g ≥ 4` (Engel–de Gaay Fortman–Schreieder, arXiv:2507.15704, Thm 1.1,
     unrefereed).
   - Settled with the claim: **`n_c = 2` for `g = 4, 5`, every `2 ≤ c ≤ g − 1`**; `n₂ = 2` for every `g ≥ 4`
     (`θ² = 2·θ²/2!`); `n₃ ∈ {2, 6}` for `g ≥ 6`.

**Result B** (`[Lean]`, `tau-track/TauTrack/CyclesOnTori/DividedPowers.lean`; axioms `propext`, `Classical.choice`,
`Quot.sound`).
1. `esymmF_mul_esymmF`: **divided powers.** For commuting `x_i` with `x_i² = 0` in any commutative ring,
   `e_a(x)·e_b(x) = C(a+b, a)·e_{a+b}(x)`. It holds over `ℤ`, so `γ^{[a]}γ^{[b]} = C(a+b, a)γ^{[a+b]}` integrally, and
   `γ^{[d]}` is an integral class, not a fraction. Induction on the index set with Pascal's rule.
   `esymmClass_mul` is the same identity for the axis classes of `E_i^g` (stage 3(b)).
2. `natCast_mul_sum_pow`: `(m·γ)^k = m^k k!·e_k`.
3. `gcd_mul_mem` (Bézout in an additive subgroup) and `curve_closure`: **if `S` is an additive subgroup closed under
   the Pontryagin product with `m·γ ∈ S` and `c!·e_k ∈ S` (the dual of `θ^c`, `c = g − k`), then
   `gcd(c!, m^k k!)·e_k ∈ S`.**
4. The arithmetic, by `decide`: `gcd_sub_factorial_factorial_eq_one` (`m = 1`, `g ≤ 3`: the gcd is 1 for every `k`); `gcd_two_factorial_two_factorial_eq_two`
   (`g = 4`, `k = 2`: 2); `gcd_sub_factorial_two_pow_mul_factorial_eq_two` (`m = 2`, `g = 4, 5`, `1 ≤ k ≤ g − 2`: 2); `gcd_three_factorial_eight_mul_three_factorial_eq_six` (`g = 6`, `k = 3`: 6).

**What it means.**
1. **Where the cross terms are, everything is integral.** On `E_i⁴` our cycle algebra (subtori and products) gives
   every integral Hodge class in every degree. On a generic product of elliptic curves the coordinate subtori do.
2. **On a very general ppav the wall is purely integral.** Rationally `θ` gives every Hodge class (L1). Integrally
   the Hodge lattice is `ℤθ^c/c!`, and the question is the index `n_c`. Our ring reaches `c!`; the divided power
   `θ^c/c!` is what products cannot produce.
3. **Jacobians and Pryms are how the index comes down.** The curve `W₁` of a Jacobian brings it to 1 by products alone
   only for `g ≤ 3`; `2γ` on a Prym brings it to 2 for `g ≤ 5`. Both thresholds are where the family fills `A_g`
   (lead "Two thresholds").
4. **The upper half of a claimed theorem, from published inputs.** For `g = 4, 5` Engel–de Gaay Fortman–Schreieder
   claim the algebraic classes in codimension `2 ≤ c ≤ g − 1` are exactly `2ℤθ^c/c!` (Cor. 1.2, unrefereed). The
   closure derives the inclusion `2ℤθ^c/c! ⊆ algebraic` from Beckmann–de Gaay Fortman Thm 1.2 and the dominance of the
   Prym map. This is a reading of their result in our terms.
5. **At `g = 6` the arithmetic stops at the prime 3.** Even granting `2γ`, the closure leaves `n₃ ∣ 6` and `n₄ ∣ 8`:
   `gcd(3!, 2³·3!) = 6`. A cycle of dimension 3 or codimension 3 not built from `θ` and curves would be needed.

**Worked example** (`g = 5`, a very general ppav, so a Prym).
- `2γ` is algebraic (Beckmann–de Gaay Fortman). Its Pontryagin square is `(2γ)² = 4γ² = 4·2!·e₂ = 8e₂`.
- `θ³` is algebraic (three translates of `Θ` meet). Its dual is `3!·e₂ = 6e₂`.
- `8e₂ − 6e₂ = 2e₂`: **twice the surface class `e₂ = θ³/3!` is algebraic.** In coordinates, `e₂` has `C(5, 2) = 10`
  monomials, each with coefficient `±1`; `γ²` has the same 10 with coefficient `±2`.
- The claim is that `e₂` itself is not algebraic, so `n₃ = 2` exactly.
- On `E_i⁴`, by contrast, `γ = ν₁ + ν₂ + ν₃ + ν₄` and `γ³/3! = e₃(ν)` is the sum of the four coordinate threefolds,
  the theta divisor: effective.

**Physical reading** (analogy; the unpublished notes on physical parallels A11).
- Integral Hodge classes are like the fluxes allowed by Dirac quantisation; algebraic classes are like the charges
  actually carried by branes. In string theory the two lattices differ: brane charges live in K-theory, and not every
  integral cohomology class lifts (Minasian–Moore, Witten, Diaconescu–Moore–Witten, `[memory]`). Witten's M-theory flux
  quantisation shifts the allowed lattice by a half-integral class (`[memory]`).
- On a very general ppav of dimension 4 or 5 the realised sublattice has index exactly 2 (claimed): a `ℤ/2`
  discrepancy between allowed and realised charge, as in those examples.

**Motif, four curves, the split.**
- *Motif.* "Up to 3 / at 4" exactly: every ppav of dimension `≤ 3` has `n_c = 1`; at 4 the index is claimed to become
  2. The curve `W₁` alone generates everything iff `g ≤ 3`; the Jacobian locus fills `A_g` iff `g ≤ 3` and is the
  divisor `J = 0` at `g = 4`.
- *Four curves.* On `E_i⁴` the four curves, placed on each pair of factors, and their products reach every integral
  Hodge class in every degree.
- *The split.* The divided power `θ^c/c!` is effective when `θ` splits into blocks: on a product, `θ^c/c! = e_c(ν)` is
  a sum of products of block classes. On a very general ppav `θ` has no blocks and no cross terms (`End = ℤ`), and the
  claimed wall appears.

## Stage 9(a): "up to 3" as "no cusp forms of weight 8" (26 Nov 2026)

**Definitions.**
- A **Siegel modular form** of degree `g` and weight `k` is a holomorphic function `F` on the Siegel upper half-space
  `ℍ_g` (symmetric complex `g × g` matrices with positive definite imaginary part) with
  `F((AZ + B)(CZ + D)⁻¹) = det(CZ + D)^k F(Z)` for `(A B; C D) ∈ Sp_{2g}(ℤ)`. Degree 1 is the classical case (S16).
- **Siegel's Φ-operator** (S46): `ΦF(Z) = lim_{t→∞} F(diag(Z, it))`, from degree `g` to degree `g − 1`. A **cusp form**
  is a form with `ΦF = 0` (S46: `ker Φ = S_k`). `S_k(Γ_g)` is the space of cusp forms, `M_k(Γ_g)` of all forms.
- The **Schottky form** `J⁽ᵍ⁾ = Θ⁽ᵍ⁾_{E₈⊕E₈} − Θ⁽ᵍ⁾_{D₁₆⁺}`, the difference of the degree-`g` theta series of the two even
  unimodular lattices of rank 16 (weight 8). Its Fourier coefficient at a Gram matrix `G` is the difference of the
  numbers of `g`-tuples of lattice vectors with Gram matrix `G`. `ΦJ⁽ᵍ⁺¹⁾ = J⁽ᵍ⁾` (S46, `phi_schottky`).
- In Lean the degree is a finite index type. `Deg m` is `Fin 1 ⊕ Fin 1 ⊕ ⋯` with `m + 1` summands (degree `m + 1`), so
  that `Φ` goes from `Deg (m + 1) = Deg m ⊕ Fin 1` to `Deg m`. `NoCuspForms n k` says `S_k(Γ_n) = 0`.

**Result** (`[Lean]`, `tau-track/TauTrack/Schottky/NoCuspForms.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
1. `schottky_deg_eq_zero`: **if `S₈ = 0` in degrees `2, …, g`, then `J⁽ᵍ⁾ = 0`.** Induction on the degree: `J⁽¹⁾ = 0`
   (TauCeti); if `J⁽ᵐ⁾ = 0` then `J⁽ᵐ⁺¹⁾` is a cusp form (`isCusp_schottky_iff`), hence zero.
2. `schottky_two_eq_zero`, `schottky_three_eq_zero`: `J⁽²⁾ = J⁽³⁾ = 0` from the named facts `S₈(Γ₂) = 0` (Igusa 1962)
   and `S₈(Γ₃) = 0` (Igusa 1967, via Poor–Yuen), both `[source, S]` (`S47-sources.md` item 10).
3. `isCusp_schottky_four_of_noCusp`: **`J⁽⁴⁾` is a cusp form**, from the two dimension facts. S46 had it from S44's
   named degree-3 theta identity (Witt, Igusa, Kneser); now the input is a statement about spaces of forms, not about
   lattices.
4. `isCusp_schottky_birth`, `not_noCuspForms_of_birth`, `not_noCuspForms_four`: **where `J` is born there is a non-zero
   cusp form of weight 8**: if `J⁽ᵐ⁾ = 0` and `J⁽ᵐ⁺¹⁾ ≠ 0`, then `S₈(Γ_{m+1}) ≠ 0`. With `J⁽⁴⁾ ≠ 0` (`[script]`; in Lean
   since 4 Dec 2026, `Hub/SchottkyCount.lean`) and
   `dim S₈(Γ₄) = 1` (Poor–Yuen 1996, Thm 2.6, `[source, P]`), `J⁽⁴⁾` spans `S₈(Γ₄)`.

**What it means.**
1. **"Up to 3" is a statement about modular forms.** `J` vanishes in degrees `≤ 3` because there is no room for it:
   every weight-8 form there is a multiple of the Eisenstein series, and `J` is cuspidal at each step. At degree 4 a
   cusp form of weight 8 exists for the first time, and `J` is it.
2. The direction proved is "no cusp forms ⟹ `J = 0`". The converse at degree 4 is the birth statement 4.
3. The two inputs of S46's version (a lattice identity in degree 3) and of this one (two dimension facts) are equivalent
   in effect but of different kinds; both are named, neither is proved in Lean (ledger L8).

**Worked example** (`[script]`, `scripts/numerics/schottky_birth.py`, S46).
- Degree 2, `G = A₂` (two roots with inner product `−1`): `E₈ ⊕ E₈` has `480 · 56 = 26880` such ordered pairs, and so
  does `D₁₆⁺`. In `E₈` each root has 56 roots at inner product `−1`; in `D₁₆` each root `±eᵢ ± e_j` has `4(16 − 2) = 56`.
- Degree 3, `G = A₃`: `725760` for both; `G = A₁³`: `47174400` for both.
- Degree 4, `G = D₄`: `7257600` against `2096640`, difference `5160960 = 2¹⁰ · 7!`. So `J⁽⁴⁾ ≠ 0`, and by result 3 it is
  a cusp form: its coefficients at Gram matrices of rank `< 4` vanish (`[hand]`: a tuple with a singular Gram matrix
  spans a sublattice of rank `≤ 3`, and its count reduces to degree-3 counts, which agree).

**Physical reading** (analogy; S44, the unpublished notes on physical parallels B). The two theta series are the lattice parts of the
partition functions of the two heterotic strings (`E₈ × E₈` and `Spin(32)/ℤ₂`) on a worldsheet of genus `g`. They agree
for genus `≤ 3`, because no weight-8 cusp form exists to tell them apart. At genus 4 they differ by the one cusp form,
which vanishes at every degeneration of the surface (a cusp form is killed by Φ, the pinch of a handle).

**Motif, four curves, the split.**
- *Motif.* Exactly "up to 3 / at 4": `S₈ = 0` in degrees `≤ 3`, `dim S₈ = 1` at degree 4.
- *Four curves.* On a product of four elliptic curves (block-diagonal `Z`) `J⁽⁴⁾ = 0` (S44, `[Lean]`
  `schottkyForm_E8_D16_diag4`), in particular at `E_i⁴`: the four axis curves see nothing.
- *The split.* `J` vanishes on the diagonal blocks (products of lower-degree period matrices, S44's product principle)
  and lives on the cross terms: a cusp form is the part of a modular form that the block degenerations do not see.

## Stage 9(b): `J`'s Fourier coefficients from `Δ`, through Ikeda's lift (26 Nov 2026)

**Definitions.**
- **Fourier coefficients in degree 4.** A Siegel form `F` of degree 4 has `F(Z) = Σ_T a(T) e^{2πi tr(TZ)}` over
  half-integral `T ≥ 0` (integer diagonal, half-integer off-diagonal). For a theta series `a(T)` counts 4-tuples of
  lattice vectors with Gram matrix `G = 2T`. S46 stage 3 computed `J` at six root Gram matrices:
  `J/5160960 = 1, −1, 2, 6, −12, 40` at `D₄, A₄, A₃+A₁, A₂+A₂, A₂+A₁+A₁, A₁⁴`.
- The **discriminant** of `T` is `D_T = (−1)ⁿ det(2T)` (here `n = 2`, so `D_T = det G`), written `D_T = D_{T,0} f_T²`
  with `D_{T,0}` a fundamental discriminant (1 allowed) and `f_T ≥ 1`.
- A **modular form of half-integral weight** `k + 1/2` on `Γ₀(4)` (the classical example is `θ(z) = Σ q^{n²}`, weight
  1/2). **Kohnen's plus space** `S⁺_{k+1/2}`: those whose coefficients `c(m)` vanish unless `(−1)^k m ≡ 0, 1 (mod 4)`.
  **Shimura's correspondence** matches Hecke eigenforms there with eigenforms of weight `2k` on `SL₂(ℤ)`: the Hecke
  operator `T(p²)` acts on `g` by the same eigenvalue `τ(p)`. For `Δ` (`2k = 12`, `k = 6`) the partner is
  `g ∈ S⁺_{13/2}`.
- The **Ikeda lift** (Ikeda 2001; Kohnen's notes Thm 18, `[source, P]`): for `n ≡ k (mod 2)` it sends `f ∈ S_{2k}` to
  `F ∈ S_{k+n}(Γ_{2n})`. For `Δ` with `n = 2` it gives weight 8, degree 4: `J`, up to a scalar (Cléry–van der Geer,
  `[source, P]`).
- **Kohnen's linear form** (Thm 19, `[source, P]`): `a(T) = Σ_{a ∣ f_T} a^{k−1} φ(a; T) c(|D_T|/a²)`. Here `φ(a; T)`
  is an integer built from `T` modulo primes `p ∣ f_T`: the radical dimension `s_p`, the sign `λ_p` (is the rest
  hyperbolic?), a polynomial `H_{n,p}`, and the overlattices of index `d` (`d² ∣ a`) on which the form stays integral
  (the full definition is in `S47-sources.md` item 8 and the script's docstring).

**Result** (`[script]`, `scripts/numerics/ikeda_ratios.py`, exact, 0.1 s).
- **A, B.** `g = [E₄(4z), θ]₁` (the first Rankin–Cohen bracket, `4·E₄(4z)·Dθ − ½·D(E₄(4z))·θ`, `D = q d/dq`),
  normalised: `g = q − 56q⁴ + 120q⁵ − 240q⁸ + 9q⁹ + 1440q¹² − ⋯`, integral, in the plus space to `q⁴⁰⁰`. It is `Δ`'s
  partner: the 84 Shimura relations `c(p²m) + (m/p)p⁵c(m) + p¹¹c(m/p²) = τ(p)c(m)` hold for `p = 2, 3, 5, 7`; in
  particular `c(p²) = τ(p) − p⁵`.
- **C.** `det G = 4, 5, 8, 9, 12, 16`: `(D_{T,0}, f_T) = (1, 2), (5, 1), (8, 1), (1, 3), (12, 1), (1, 4)`.
- **D.** Where `f_T = 1`, `a(T) = c(D_T)`: `c(5), c(8), c(12) = 120, −240, 1440`, which is `−120 × (−1, 2, −12)`.
  The scalar is `−120`.
- **E.** `φ(a; T)` from its definition: at `D₄` (`p = 2`) and `A₂+A₂` (`p = 3`), `(s_p, λ_p) = (2, −1)` and
  `φ(p; T) = −p`; at `A₁⁴` (`T = 1₄`, `p = 2`), `s₂ = 3`, `ρ(2) = 0`, `ρ(4) = −3`, one overlattice `ℤ⁴ + ½(1,1,1,1)`, so
  `φ(2) = 0`, `φ(4) = −4`.
- **F. All six ratios.** `a(T) = −120 × (1, −1, 2, 6, −12, 40)`. Reading "radical" at `p = 2` as the whole radical of
  the bilinear form would give `a(1₄) = −11968`, which does not fit; so the check also fixes that convention
  (`[hand]`).

**What it means.**
1. **The genus-4 Schottky form is made of `τ`.** Every coefficient computed is a value of Shimura's partner of `Δ`,
   combined with local factors at the primes dividing `f_T`. For example `a(D₄) = τ(2) − 3·2⁵ = −120` and
   `a(A₂+A₂) = τ(3) − 4·3⁵ = −720`. Stage 1's `τ` reappears as the content of `J`.
2. **The ratios `1, −1, 2, 6, −12, 40` of S46 stage 3 are explained.** S46 recorded them as an observation; now each is
   a formula.
3. **Why degree 4.** The lift of `Δ` needs `n ≡ k = 6 (mod 2)`, so `n` even: `n = 1` (degree 2, Saito–Kurokawa) is
   excluded, and `n = 2` (degree 4) is the first. With stage 9(a): the first weight-8 cusp form appears in degree 4,
   and it is the first lift of `Δ`.

**Worked example** (`T = 1₄`, Gram `2I₄`, four orthogonal roots).
- `D_T = det(2I₄) = 16 = 1 · 4²`, so `f_T = 4` and `a(1₄) = c(16) + 2⁵φ(2)c(4) + 4⁵φ(4)c(1)`.
- `c(16) = τ(2)c(4) − 2¹¹ = (−24)(−56) − 2048 = −704`, `c(4) = −56`, `c(1) = 1`.
- Mod 2 the form `q(x) = x₁² + ⋯ + x₄² = (x₁ + ⋯ + x₄)²` has bilinear form 0; its singular vectors are the hyperplane
  `Σxᵢ = 0`, so `s₂ = 3`; `H = 1 − 2X²`, `(1 − X²)H = 1 − 3X² + 2X⁴`: `ρ(2) = 0`, `ρ(4) = −3`.
- Index-2 overlattices with `q` integral: `ℤ⁴ + ½v` needs `|v|² ≡ 0 (mod 4)`, only `v = (1,1,1,1)` (the `D₄*`-type
  glue): one. So `φ(4) = √4 · (ρ(4) + 1) = −4`, `φ(2) = √2 · ρ(2) = 0`.
- `a(1₄) = −704 + 0 + 1024 · (−4) = −4800 = −120 · 40`.

**Physical reading** (analogy; S44, the unpublished notes on physical parallels B). `J` is the difference of the two heterotic lattice
partition functions at genus 4 (stage 9(a)). Its coefficients are values of a weight-13/2 form attached to
`Δ = η²⁴`, the inverse of the bosonic string's oscillator partition function at genus 1 (`[memory]`). So the genus-4
discrepancy between the two heterotic strings is controlled by genus-1 data of `Δ`.

**Motif, four curves, the split.**
- *Motif.* "At 4" twice: degree 4 is the first degree with a weight-8 cusp form (9(a)) and the first to which `Δ` lifts.
- *Four curves.* `1₄ = A₁⁴` is the four-block case, four orthogonal roots, like the four axis curves.
- *The split.* For `1₄` the formula needs an overlattice, `ℤ⁴ + ½(1,1,1,1)`, which glues the four blocks. The
  diagonal case gets its coefficient from a cross term, as the split predicts.

## Stage 9(c): the 691 congruence in degree 4 is Ramanujan's, lifted (26 Nov 2026)

**Definitions.**
- The **Siegel Eisenstein series** `E_k^{(m)}` of weight `k` and degree `m` is the sum of `det(CZ + D)^{−k}` over the
  cosets of `Γ_m` modulo the subgroup with `C = 0` (Siegel 1939, `[source, S]`). It converges for `k > m + 1`, and
  `Φ E^{(m)} = E^{(m−1)}`. In degree 4 and weight 8 it spans `M₈(Γ₄)` together with `J` (S46 stage 8).
- **Siegel–Weil** (Siegel's Hauptsatz, `[source, S]`): `E₈^{(m)} = w₁θ_{E₈⊕E₈} + w₂θ_{D₁₆⁺}`, with `w_i` the share of
  `1/|Aut L_i|` in the mass. Here `w₁ = 286/691` and `w₂ = 405/691` (S46 stage 8, `[script]`). So
  `691E₈^{(4)} = 691θ_{E₈⊕E₈} − 405J`.
- **Cohen's function** `H(r, N)` (Cohen 1975, `[source, S]`; for `r = 1` it is Hurwitz's class number).
  - `H(r, 0) = ζ(1 − 2r)`.
  - For `N > 0` write `(−1)^r N = D f²` with `D` a fundamental discriminant (1 allowed). Then
    `H(r, N) = L(1 − r, χ_D) Σ_{d ∣ f} μ(d) χ_D(d) d^{r−1} σ_{2r−1}(f/d)`, and `H(r, N) = 0` if `(−1)^r N ≡ 2, 3 mod 4`.
  - The values `L(1 − r, χ_D) = −B_{r,χ_D}/r` come from the **generalised Bernoulli numbers**
    `B_{r,χ} = F^{r−1} Σ_{a=1}^{F} χ(a) B_r(a/F)`, `F = |D|`.
  - The generating function `H_{r+1/2} = Σ H(r, N)qᴺ` is the **Cohen–Eisenstein series**. It lies in Kohnen's plus space
    of weight `r + 1/2`, and under Shimura's correspondence it matches `E_{2r}`: its `T(p²)` eigenvalue is
    `σ_{2r−1}(p) = 1 + p^{2r−1}`.
- **Kohnen's Thm 21** (2001, his notes, `[source, P]`). For `k` even, `k > 2n + 1`, and `T > 0`, the coefficients of
  `E_k^{(2n)}` are
  `a(T) = 2ⁿ / (ζ(1 − k) ∏_{j=1}^{n} ζ(1 − 2k + 2j)) · Σ_{a ∣ f_T} a^{k−n−1} φ(a; T) H(k − n, D_{T,0}(f_T/a)²)`.
  This is stage 9(b)'s formula with the same `φ`, but with Cohen's `H(k − n, ·)` in place of `Δ`'s form `g`. For
  `k = 8`, `n = 2` the factor is `4/(ζ(−7)ζ(−13)ζ(−11))`, and `ζ(−11) = −B₁₂/12 = 691/32760` is the 691.
- For a form `f = Σ f(N)qᴺ` of weight 13/2, write `L_f(T) = Σ_{a ∣ f_T} a⁵ φ(a; T) f(D_{T,0}(f_T/a)²)` (Kohnen's
  linear map in degree 4, weight 8).

**Result** (`[script]`, `scripts/numerics/eisenstein_691.py`, exact, 2.7 s).
- **A.** Cohen's `H(6, ·)` from generalised Bernoulli numbers:
  - values: `H(6, 0) = 691/32760`, `H(6, 1) = ζ(−5) = −1/252`, `H(6, 4) = −2017/252`, `H(6, 5) = L(−5, χ₅) = −134/5`;
  - the 84 Hecke relations `H(p²m) + (m/p)p⁵H(m) + p¹¹H(m/p²) = (1 + p¹¹)H(m)` hold for `p = 2, 3, 5, 7`.
- **B.** **`H_{13/2} = (691/32760)·E₆(4z)θ(z) − (3/65)·g`**, checked coefficientwise to `q⁴⁰⁰`.
  - `e = E₆(4z)θ(z) = 1 + 2q − 502q⁴ − 1008q⁵ + ⋯` lies in the plus space: its exponents are `4m + n² ≡ 0, 1 mod 4`.
  - `dim M⁺_{13/2} = dim M₁₂ = 2` (Kohnen 1980, `[source, S]`), with basis `e`, `g`. So the coefficients at `q⁰` and
    `q¹` already force the identity; the check to `q⁴⁰⁰` tests our `H`.
- **C. Thm 21 in degree 2** (`n = 1`; Kohnen's remark gives `φ(a; T) = a` if `a` divides the content of `T`).
  - Weight 4: `E₄^{(2)} = θ_{E₈}^{(2)}` at `A₂` and `A₁ + A₁`: `13440 = 240·56` and `30240 = 240·126`.
  - Weight 8: `E₈^{(2)}` equals the common count in `E₈ ⊕ E₈` and `D₁₆⁺`: `26880` and `175680`. Along the way,
    `H(7, 4) = L(−6, χ₋₄) = E₆/2 = −61/2`, with `E₆` the Euler number.
  - **The factor is `2ⁿ`.** Our earlier transcription, `2^{2n}`, doubles every value here. `S47-sources.md` item 8 is
    corrected.
- **D. Degree 4.** Thm 21, with stage 9(b)'s `φ`, gives S46's six Eisenstein coefficients exactly:
  - `D₄`: `2924812800/691`; `A₄`: `10114191360/691`; `A₃+A₁`: `136239667200/691`;
  - `2A₂`: `263841177600/691`; `A₂+2A₁`: `1268802662400/691`; `4A₁`: `6180129446400/691`.
- **E. Modulo 691.** `H(6, N) ≡ −c(N)/252 (mod 691)` for `N ≤ 400`.
  - The reason: `691 ∣ H(6, 0)`, and `−3/65 ≡ −1/252` because `3·252 = 65 + 691`.
  - At `m = 1`, the Hecke relations of A and of `g` turn this into `τ(p) ≡ 1 + p¹¹`. The script checks this for
    `p ≤ 19`, and Ramanujan's congruence directly for the 78 primes below 400.
- **F. The mechanism.** Kohnen's map is linear, and B splits `H_{13/2}` into an `e`-part and a `g`-part.
  - The `e`-part carries `P·ζ(−11) = 4/(ζ(−7)ζ(−13)) = −11520`, which is free of 691. At all six `T`,
    **`−11520·L_e(T) = θ_{E₈⊕E₈}(T)`**.
  - The `g`-part carries `P·(−3/65) = 17418240/691`. Since `J = −43008·L_g` (stage 9(b): `L_g = −120 ×` the ratios,
    `5160960 = 120·43008`), the `g`-part is `−(405/691)J`, with **`405 = 17418240/43008`**.
  - So the lift gives **`E₈^{(4)} = θ_{E₈⊕E₈} − (405/691)J`**: the same split as Siegel–Weil, with the same `405/691`.
    Given the sources, it holds at every `T > 0` (`[hand]`, `docs/PROOF-OUTLINES.md`).

**What it means.**
1. **The degree-4 congruence is Ramanujan's, lifted.** Both basis vectors of `M₈(Γ₄)` are Kohnen lifts from the
   two-dimensional `M⁺_{13/2}`, which corresponds to `M₁₂`:
   - `E₈^{(4)}` is the lift of `H_{13/2}`, which matches `E₁₂`;
   - `J` is the lift of `g`, which matches `Δ`.

   Ramanujan's `Δ ≡ E₁₂` becomes `H_{13/2} ≡ −g/252` in weight 13/2, and the lift (the same `φ` for both) carries it to
   degree 4. This is Katsurada–Mizumoto's Remark 4.9 ("easily obtained by applying the Ikeda lift"), worked out here
   for `n = 4`, `k = 8` at the level of Fourier coefficients. They point to it.
2. **Two roads to `405/691`.**
   - The lattice side: the mass of rank-16 even unimodular lattices has numerator 691, from `B₁₂` (S46).
   - The lift side: the constant term of the Cohen–Eisenstein series is `ζ(−11) = −B₁₂/12`.

   It is the same 691. The 405 also agrees: it is `691·|Aut(E₈ ⊕ E₈)|/(|Aut E₈ ⊕ E₈| + |Aut D₁₆⁺|)` on one side
   and `(3/65)·(377395200/43008)` on the other.
3. **Rank 24 in degree 1, rank 16 in degree 4.** The argument has the same shape in both cases.
   - Stage 1 (`[Lean]`): an even unimodular lattice of rank 24 has `θ = E₁₂ + cΔ` with integer coefficients, which
     forces `τ ≡ σ₁₁ (mod 691)`.
   - Here: `θ_{E₈⊕E₈} = E₈^{(4)} + (405/691)J`, again with integer coefficients (they count tuples), which forces
     `691E₈^{(4)} ≡ −405J`.
   - In both, the Eisenstein part has 691 in the denominator, and the cusp part must cancel it.
4. **Where the 691 enters.** In Thm 21 the product `∏_{j=1}^{n} ζ(1 − 2k + 2j)` at `k = 8` is `ζ(−13)` in degree 2 and
   `ζ(−13)ζ(−11)` in degree 4. So the 691 appears in the Eisenstein series exactly at degree 4. In degrees `≤ 3`,
   `E₈^{(m)} = θ_{E₈⊕E₈} = θ_{D₁₆⁺}` has integer coefficients (S46, `[script]`).

**Worked example** (`T = D₄`, `D_T = 4 = 1·2²`, `f_T = 2`, `φ(2; D₄) = −2` from stage 9(b)).
- Cohen: `H(6, 1) = ζ(−5) = −1/252`; `H(6, 4) = ζ(−5)(σ₁₁(2) − 2⁵) = −(2049 − 32)/252 = −2017/252`.
- The sum: `H(6, 4) + 2⁵·(−2)·H(6, 1) = (−2017 + 64)/252 = −1953/252 = −31/4`.
- The factor: `4/((1/240)(−1/12)(691/32760)) = −377395200/691`. So `a_E(D₄) = (−377395200/691)(−31/4) =
  2924812800/691`, which is S46's value.
- The split:
  - `e(4) = −502`, `e(1) = 2`, so `L_e = −502 − 128 = −630` and `−11520·(−630) = 7257600`. That is the number of
    `D₄`-quadruples of roots in `E₈ ⊕ E₈`.
  - `c(4) = −56`, `c(1) = 1`, so `L_g = −56 − 64 = −120` and `J(D₄) = −43008·(−120) = 5160960`.
- Check: `691·7257600 − 405·5160960 = 5015001600 − 2090188800 = 2924812800 = 691·a_E(D₄)`.

**Physical reading** (analogy; the unpublished notes on physical parallels B1, physics `[memory]`). In averaged holography the Siegel–Weil
average over the genus is the ensemble partition function. At genus 4 that average splits into one member's partition
function (`E₈ ⊕ E₈`) minus `405/691` times the difference of the two heterotic lattices. The weight `405/691` is
an ensemble probability on the lattice side. On the other side it is read off from the weight-13/2 forms attached to
`E₁₂` and `Δ`.

**Motif, four curves, the split.**
- *Motif.* "Up to 3 / at 4": the Eisenstein series is a theta series with integer coefficients up to degree 3. At
  degree 4 it acquires the 691, and `J` is born to balance it.
- *Four curves.* At the four-block `T = 1₄`, stage 9(b)'s gluing overlattice enters `E₈^{(4)}` through the same `φ`.
- *The split.* `E₈ ⊕ E₈` is the block lattice, and its theta series is exactly the 691-free part. The glued lattice
  `D₁₆⁺` differs from it only by `J`: `θ_{D₁₆⁺} = −11520·L_e + 43008·L_g`. The blocks are Eisenstein; the gluing is
  `Δ`.

## Stage 2: Hodge classes on a complex torus in every dimension (26 Nov 2026)

**Definitions.**
- A *complex torus* of dimension `g` is `A = V/Λ`, with `V` a real vector space of dimension `2g` and a *complex
  structure* `J` on it (`J² = −1`, multiplication by `i`); `Λ ≅ ℤ^{2g}` is a lattice. Its first homology is `H₁(A, ℝ) = V`,
  and its homology in degree `k` is `Λ^kV`: the exterior algebra `ExteriorAlgebra ℝ V`. Its product, the wedge product,
  is the *Pontryagin product* on homology (the class of the sum `X + Y` of two cycles under the group law, e.g.
  `[E × 0] ∧ [0 × E] = [E × E]`). The intersection product is the cup product on cohomology `Λ^*V^*`, the dual exterior
  algebra, where every statement below holds with the transposed `J`. (Corrected in stage 3: the first version of this
  entry called the wedge product on homology the intersection product.)
- The *Deligne circle* (the unitary part of the Deligne torus) is `h(θ) = cos θ + sin θ·J`, a rotation by `θ` in every
  complex line of `V`. It acts on `Λ^kV` through `Λ(h(θ))` (`ExteriorAlgebra.map`). On `V ⊗ ℂ = V^{1,0} ⊕ V^{0,1}` it acts by
  `e^{iθ}` and `e^{−iθ}`, so on a vector of *type* `(a, b)` (a wedge of `a` vectors of `V^{1,0}` and `b` of `V^{0,1}`) it
  acts by `e^{iθ(a−b)}`.
- A *Hodge class* (here) is a real class fixed by every `Λ(h(θ))`. In degree `2p` these are exactly the real classes of
  type `(p, p)` (`[source, S]`; the comparison is listed as open, and the fixed points are our definition).

**Result** `[Lean]`, `tau-track/TauTrack/HodgeStructures/DeligneCircle.lean`:
- `hodgeSubalgebra J`: the Hodge classes form a **subalgebra** of the exterior algebra. Each `Λ(h(θ))` is an algebra
  homomorphism, so its fixed points are closed under sums and products: **the cup product of Hodge classes is a Hodge
  class** (`mul_mem_hodgeSubalgebra`).
- `planeClass_mem`: **a complex line gives a Hodge class**: if `J² = −1`, then `u ∧ Ju` is fixed, since
  `h(θ)u ∧ h(θ)Ju = (cu + sJu) ∧ (cJu − su) = (c² + s²)·u ∧ Ju` (`u ∧ u = 0`, `Ju ∧ u = −u ∧ Ju`).
- `subtorusClass_mem`: **the class of a complex subtorus is a Hodge class**: for `u₁, …, u_d`, the class
  `(u₁ ∧ Ju₁) ∧ ⋯ ∧ (u_d ∧ Ju_d)` of the subtorus spanned by `u₁, Ju₁, …, u_d, Ju_d` is fixed. Every complex subspace has a
  basis of this shape (a complex basis `u_j`), so every complex subtorus, in particular every abelian subvariety, has
  a Hodge class: the core of stage 3.
- `fourCurves_mem`: **on `E_i × E_i` the four curves are complex lines**, with `J = Matrix.J` (`Je₁ = e₃`, `Je₂ = e₄`,
  `Je₄ = −e₂`): `E × 0 = e₁ ∧ Je₁`, `0 × E = e₂ ∧ Je₂`, `Δ = (e₁ + e₂) ∧ J(e₁ + e₂)`, `Γ_i = (e₁ + e₄) ∧ J(e₁ + e₄)`. S43's
  `g = 2` statement (`pluckerZ_Jz_mem`) is now an instance of a statement in every dimension.

Search (26 Nov 2026): Mathlib `LinearAlgebra/ExteriorAlgebra/Basic.lean` (`map` as an algebra homomorphism, `map_apply_ι`,
`ι_sq_zero`, `ι_add_mul_swap`), `LinearAlgebra/SymplecticGroup.lean` (`Matrix.J`, `J_squared`); `Subalgebra.list_prod_mem`.
No derivation `J_*` was needed: the circle replaces it.

**Worked example.** At `θ = π/2`, `h = J`.
- `E × 0`: `e₁ ∧ e₃ ↦ Je₁ ∧ Je₃ = e₃ ∧ (−e₁) = e₁ ∧ e₃`, so it is fixed.
- `span(e₁, e₂)`, a real 2-torus that is not complex: `e₁ ∧ e₂ ↦ e₃ ∧ e₄`, so it is not fixed (S43's
  `pluckerZ_e₁_e₂_not_mem`, in its model).
- At a general `θ`: `e₁ ∧ e₃ ↦ (c e₁ + s e₃) ∧ (c e₃ − s e₁) = (c² + s²) e₁ ∧ e₃`.

*Physical reading (an analogy).* `h(θ)` is a `U(1)` rotation under which a form of type `(a, b)` has charge `a − b`; the
Hodge classes are the neutral states, and neutral states multiply to neutral states.

**Failure recorded.** The first version of this entry and of the file's docstring called the wedge product on homology
the intersection product; it is the Pontryagin product (corrected in stage 3, no theorem affected).

**Motif and four curves.** The four curves are the `g = 2` case of `subtorusClass_mem`; "up to 3 / at 4" enters in
stage 5, where the subtorus and divisor classes stop filling the neutral classes.

## Stage 3(a): classes of abelian subvarieties (26 Nov 2026)

**Definitions.**
- An *abelian subvariety* (old: "abelian subvariety", a complex subtorus that is algebraic) of `A = V/Λ` is `W/(W ∩ Λ)` for a
  real subspace `W ⊆ V` that is `J`-stable (a complex subspace) and rational (spanned by lattice vectors). Its homology
  class is the top wedge of `W`. Choosing a complex basis `u₁, …, u_d` of `W` (so `u₁, Ju₁, …, u_d, Ju_d` is a real basis),
  the class is `subtorusClass J [u₁, …, u_d]` up to a non-zero scalar.
- A *homomorphism* `φ : A → B` of complex tori is, on `H₁`, a linear map with `φ ∘ J_A = J_B ∘ φ`. Its *graph* is
  `{(x, φx)} ⊂ A × B`, and its *image* is `φ(A) ⊂ B`.
- The *Pontryagin product* on `H_*(A) = Λ^*H₁` is the wedge product: the class of `X + Y = {x + y}` under the group law.

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/Subvarieties.lean`:
- `map_subtorusClass`: **images**: the pushforward along a homomorphism carries the class of the subtorus spanned by `us`
  to the class of the subtorus spanned by `φ(us)`.
- `graphClass_mem`: **the graph of a homomorphism has a Hodge class**: it is spanned by the vectors `(u, φu)`, and
  `J_A × J_B` carries `(u, φu)` to `(J_Au, φ(J_Au))` (`prodMap_graph`), with `(J_A × J_B)² = −1` (`prodMap_prodMap`).
- `subtorusClass_append`: the subtorus spanned by `us ++ vs` (the sum of two subtori) has class the Pontryagin product.
- `abCycles_le_hodge`: **the algebra `AbCycles` generated by the classes of complex subtori consists of Hodge
  classes**. For these cycles, the hypothesis "cycle classes are Hodge" (`hAlgHodge` in S43's `FermatVarieties/HodgeConjectureInstances.lean`) is
  now a theorem.
- On `E_i^g` (`J = Matrix.J`, `Je_k = e_{g+k}`): the axis curve `0 × ⋯ × E × ⋯ × 0` has class `ν_k = e_k ∧ Je_k`
  (`axisClass_eq_subtorusClass`), which is Hodge (`axisClass_mem`); `ν_k ∧ ν_k = 0` (`axisClass_mul_self`); and the `ν_k`
  commute (`axisClass_comm`, from `ι_mul_ι_commute`). The sum `γ = ∑ν_k` is Hodge (`sum_axisClass_mem`).

**Not yet (stage 3(b)).** The minimal class: S46's ring identity `(∑x_i)^m = m!·e_m(x)` needs a commutative ring, and the
exterior algebra is not one; the `ν_k` commute, so the identity holds, but it needs the commutative subring that commuting
elements generate (`adjoinCommRingOfComm` is absent from Mathlib at this pin). Next: a commuting version of the
identity, giving in homology `[Θ] = γ^{g−1}/(g−1)!` (the Pontryagin form of Poincaré's formula on a product).

**Worked example.** On `E_i × E_i`:
- `[E × 0] ∧ [0 × E] = e₁ ∧ e₃ ∧ e₂ ∧ e₄ = −e₁ ∧ e₂ ∧ e₃ ∧ e₄`, the fundamental class up to orientation: the sum of the two
  axis curves is the whole surface.
- The graph of `i` is spanned by `(e₁, ie₁) = e₁ + e₄`, with `J(e₁ + e₄) = e₃ − e₂`; its class
  `(e₁ + e₄) ∧ (e₃ − e₂)` is `classGraphI` of S43.
- Pushing the diagonal forward under `1 × [i]` gives `Γ_i` (S46 stage 6(a) used this automorphism).

*Physical reading (an analogy).* Subtori are the "flat branes" of a torus: linear, wrapped on sublattices, and supersymmetric
(Hodge) exactly when they are complex. Sums of branes (Pontryagin products) stay flat; what they cannot produce is a
curved brane, the first wall (stage 5, ledger).

**Motif and four curves.** The four curves are now four subtorus classes (two axis curves, the diagonal as the graph of
`1`, the graph of `i`) in a statement valid in every dimension. "Up to 3 / at 4": the algebra `AbCycles` is what stage 5
compares with the Hodge ring; in dimension 4 the Weil classes are outside it.

## Stage 3(b): the minimal class in homology on `E_i^g` (26 Nov 2026)

**Definitions.**
- On `E_i^g`, the **axis curve** `E_k = 0 × ⋯ × E × ⋯ × 0` has homology class `ν_k = e_k ∧ Je_k ∈ H₂`. The **curve class**
  `γ = ν₁ + ⋯ + ν_g` is the class of `E₁ ∪ ⋯ ∪ E_g`, the minimal-class curve of the product polarisation.
- The **theta divisor** of the product polarisation is `Θ = ∑_k {x_k = 0}`. Its homology class is `∑_k ∏_{j≠k} ν_j`
  (the divisor `{x_k = 0}` is the subtorus `∏_{j≠k} E_j`), which is the elementary symmetric function `e_{g−1}(ν)`.
- `γ^m` is the `m`-th Pontryagin power. `e_m(ν) = ∑_{|t| = m} ∏_{k∈t} ν_k` is the sum of the classes of the `m`-dimensional
  coordinate subtori `∏_{k∈t} E_k`.

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/MinimalClassHomology.lean`:
- `axisAlg_isMulCommutative`: the subalgebra generated by the `ν_k` is commutative, by Mathlib's
  `Algebra.isMulCommutative_adjoin`, since the `ν_k` commute (stage 3(a)). Inside it S46's ring identity
  (`pow_sum_eq_factorial_mul_esymm`) applies.
- `sum_axisClass_pow`: **`γ^m = m!·e_m(ν)`** for every `m`.
- `sum_axisClass_pow_pred`: **`γ^{g−1} = (g−1)!·[Θ]`**: the theta divisor is the `(g−1)`-th divided Pontryagin power
  of the curve class. This is the homology (Pontryagin) form of Poincaré's formula on a product of elliptic curves, dual
  to S46's cohomological `θ^{g−1}/(g−1)! = ∑` axis curves (`[source, S]` for the duality). **It closes S46's `[hand]`
  identification**: the classes are now the classes of explicit subtori (`axisClass_eq_subtorusClass`), not vectors
  identified with curves by hand.
- `sum_axisClass_pow_top`: `γ^g = g!·ν₁⋯ν_g`, `g!` times the fundamental class.
- `esymmClass_mem`: every `e_m(ν)`, the theta divisor included, is a Hodge class: it lies in `AbCycles`.

**Worked example** (`g = 3`, `E_i³`). `γ = ν₁ + ν₂ + ν₃`.
- `γ² = 2(ν₁ν₂ + ν₁ν₃ + ν₂ν₃)`: twice the class of the theta divisor `E₁×E₂×0 + E₁×0×E₃ + 0×E₂×E₃`. The square terms
  vanish, and each cross term appears twice.
- `γ³ = 6·ν₁ν₂ν₃`: `3!` times the fundamental class.
- In the cohomology dual (S46, `θ = ω₁ + ω₂ + ω₃`): `θ²/2! = ω₁ω₂ + ω₁ω₃ + ω₂ω₃`, the three axis curves.

*Physical reading (an analogy).* Pontryagin powers of the curve class sweep out the torus: one copy of each axis curve
added `g − 1` times gives the divisor, and `g` times fills the whole torus. The factorials count the orderings.

**Motif and four curves.** For `g = 2`, `γ = [E × 0] + [0 × E] = θ`: two of the four curves, the minimal class of
S46 stage 5, now `[Lean]` as subtorus classes in every dimension. "Up to 3 / at 4": on products of elliptic curves the
minimal class is always effective; its failure belongs to the very general ppav (stage 8(c), the integral wall).

## Stage 4: divisors, Riemann forms and the divisor algebra (26 Nov 2026)

**Definitions.**
- A *divisor* on `A` is a formal sum of hypersurfaces. Its *first Chern class* (old: "the characteristic class of the
  line bundle") lies in `H²(A, ℤ) = Λ²Λ^*`, an integral alternating form `E` on `V`.
- `E` is *of Riemann type* if `E(Jx, Jy) = E(x, y)` (it is of Hodge type `(1,1)`). A *Riemann form* (old: "Riemann's
  bilinear relations") is one of Riemann type with `E(x, Jx) > 0` for `x ≠ 0`: a polarisation.
- The *Néron–Severi group* `NS(A)` is the group of first Chern classes of divisors. **Appell–Humbert** (Lefschetz `(1,1)`
  for tori): `NS(A)` = the integral alternating forms of Riemann type (`[source, S]`, Birkenhake–Lange §2.2; a named
  input here, not formalised).
- The *divisor algebra* (the *Lefschetz algebra*) is the subalgebra of `H^*(A)` generated by `NS(A)` under the cup
  product.

**Result** `[Lean]`, `tau-track/TauTrack/CyclesOnTori/Divisors.lean`:
- `isRiemannType_iff_circle`: **for `J² = −1`, an alternating (or any bilinear) form is fixed by the Deligne circle iff
  it is of Riemann type.** Proof:
  - At `θ = π/2`, `h = J`.
  - Conversely, expanding `E(cx + sJx, cy + sJy)` gives `c²E(x,y) + cs(E(x,Jy) + E(Jx,y)) + s²E(Jx,Jy)`. The cross
    term vanishes because `E(x, Jy) = E(Jx, J²y) = −E(Jx, y)`.

  So in degree 2, stage 2's definition of a Hodge class is the classical one.
- `divisorAlg`, `divisorAlg_le_hodge`: the divisor algebra (generated by degree-2 Hodge classes) consists of Hodge
  classes.
- `isRiemannType_stdForm`, `stdForm_self_J`: on `E_i^g` the product polarisation `E(x, y) = ∑(x_k y_{g+k} − x_{g+k} y_k)`
  is of Riemann type and positive, `E(x, Jx) = |x|²`. This is `θ`, the class of the theta divisor.

**The two recorded cases** (ledger L1, L2):
- On a simple abelian variety with `End = ℤ`, the cycle algebra is `ℚ[θ]`.
- The minimal class is rationally a multiple of `θ^{g−1}`, so its claimed failure is purely integral.

**Theta divisor and Riemann's theta function** (`[source, S]`, Mumford, *Tata Lectures on Theta I*; Birkenhake–Lange
§8). The polarisation `θ` is the first Chern class of a line bundle whose section is Riemann's theta function
`ϑ(z, Z) = ∑_{n∈ℤ^g} exp(πi nᵀZn + 2πi nᵀz)`. Its zero locus is the theta divisor. Our `Siegel/` theta series are the lattice
versions at `z = 0`, and the Riemann theta function in `z` is not in the corpus (`[hand]`).

**Worked example.**
- On `ℝ⁴ = H₁(E_i × E_i)` the alternating forms of Riemann type form a real space of dimension `4 = g²` (`[hand]`: it is
  `h^{1,1} = g²` for every `J`). It contains `θ = e₁* ∧ e₃* + e₂* ∧ e₄*`.
- `NS(E_i × E_i)` has rank 4, spanned by the four curves (S43). Picard number `ρ = 4 = g²` is the maximum, reached
  because `E_i` has CM. Asserted again in stage 5(a) (`[script]`), with `ρ(E_i⁴) = 16 = g²`.
- For `E × E′` with `E, E′` not isogenous, `ρ = 2` (`[script]`, stage 5(a), given the Hodge group `SL₂ × SL₂`,
  `[source, S]`).
- Check of the positivity formula: `E(x, Jx) = x₁² + x₂² + x₃² + x₄²`, e.g. `= 1` at `x = e₁`.

*Physical reading (an analogy).* A Riemann form is a magnetic flux on the torus compatible with its complex structure
(of type `(1,1)`). Positivity makes the lowest Landau level holomorphic, with theta functions as its ground states.

**Motif and four curves.** `θ = [E × 0] + [0 × E]` (S46) is the degree-2 class here; the four curves span `NS(E_i × E_i)`.
"Up to 3 / at 4": in dimension `≤ 3` the divisor algebra is the whole Hodge ring (stage 5, by the sources).

## Stage 5(a): where divisors stop, the Lefschetz group against the Hodge group (26 Nov 2026)

**Definitions.**
- The *Hodge group* `Hdg(A)` is the smallest algebraic subgroup of `GL(V)` over `ℚ` whose real points contain the Deligne
  circle `h(θ)` (stage 2). Its invariants in `Λ^{2p}V` are the rational Hodge classes (`[source, S]`).
- The *Lefschetz group* `L(A)`, in Murty's definition, is the identity component of the centraliser of `End⁰(A)` in
  `Sp(V, E)` (`[source, P]`, Murty 1984 §2). Endomorphisms are Hodge classes in `End V`, so they commute with `Hdg(A)`,
  and hence `Hdg(A) ⊆ L(A)`. Milne's `L(A)` (Duke 96 (1999), Def. 4.3, Thm 4.4) adds a similitude factor and may be
  disconnected.
- **Theorem** (`[source, P]`): the divisor algebra is the algebra of Lefschetz invariants.
  - Murty, Lemma 3.6, with the connected `L`: `H^*(A^k)^L = 𝒟(A^k)` for `A` simple and **not of type III**.
  - Milne, Cor. 4.5, with his `L`: the same for every `A` and every power.
  - The two differ exactly at type III. There a class is fixed by the identity component but not by the whole
    centraliser (Milne, Remark 4.9; Murty, Thm 3.2).
  - No test-bed here has a type III factor, so the Lie-algebra computation is the right one.
- *Exceptional classes* are Hodge classes outside the divisor algebra. On `A` they exist iff `Hdg(A)` has more
  invariants than `L(A)` in `H^*(A)`.
- `Hdg(A) ⊊ L(A)` is not enough by itself.
  - Murty, Thm 3.1 (`[source, P]`): the Hodge ring of *every power* `A^k` is generated by divisors iff `A` has no
    type III factor and `Hdg = L`.
  - A Mumford fourfold has `Hdg ⊊ L` but no exceptional classes on `X`. It has exceptional classes on `X²`, and they
    are not of Weil type (Moonen–Zarhin, Math. Ann. 315 (1999), Thm 0.1(iii), `[source, P]`).

**Result** `[script]`, `scripts/numerics/lefschetz_hodge.py` (exact over `ℚ`, 0.4 s). Each Lie algebra is given by a
basis of rational matrices. `𝔩` is computed from `E` and `End⁰`. The invariants are computed in every even degree, and the
divisor algebra is generated from degree 2.

| Test-bed | `dim 𝔥` | `dim 𝔩` | Hodge `H⁰, H², …` | Lefschetz = divisor | Exceptional |
|---|---|---|---|---|---|
| `E_i × E_i` | 1 | 1 | 1, 4, 1 | same | none |
| `E_i⁴` | 1 | 1 | 1, 16, 36, 16, 1 | same | none |
| `E × E′` (no CM, not isogenous) | 6 | 6 | 1, 2, 1 | same | none |
| `E × E` (no CM) | 3 | 3 | 1, 3, 1 | same | none |
| `E_i × E_ρ` | 2 | 2 | 1, 2, 1 | same | none |
| simple CM surface, `K = ℚ(ζ₅)` | 2 | 2 | 1, 2, 1 | same | none |
| Weil fourfold, `ℚ(i)`, `(2,2)`, generic | 15 | 16 | 1, 1, **3**, 1, 1 | 1, 1, 1, 1, 1 | **2 in `H⁴`** |
| Weil-type fourfold, `(3,1)`, generic | 16 | 16 | 1, 1, 1, 1, 1 | same | none |
| Weil sixfold, `ℚ(i)`, `(3,3)`, generic | 35 | 36 | 1, 1, 1, **3**, 1, 1, 1 | all 1 | **2 in `H⁶`** |

Hodge groups quoted, not computed (`[source, S]`):
- `SL₂ × SL₂` for `E × E′`, and the diagonal `SL₂` for `E × E` (Imai);
- `SU(H)` for the generic Weil member of signature `(n, n)` (Weil 1977; van Geemen; Moonen–Zarhin);
- `U(H)` for signature `(3,1)`.

The CM tori, and every `𝔩`, are computed.

What the table says:
1. **Murty–Milne holds on every test-bed, as an equality of subspaces** (B). The divisor algebra is exactly the
   `𝔩`-invariants in every degree.
2. **On products of elliptic curves and on CM surfaces, Hodge = Lefschetz.** Every Hodge class is a polynomial in
   divisors. The Picard numbers come out as `ρ = 4, 16, 2, 3, 2, 2`.
3. **On these test-beds the exceptional classes are the Weil classes, and one Lie-algebra dimension causes them.**
   - `𝔩 = u(H)` and `𝔥 = su(H)` differ by the centre `ℚM`, the norm-one elements of `K` acting as scalars.
   - `M` acts on the `K`-determinant `w = w₁ ∧ ⋯ ∧ w_n` by `n i` (D), so `Re w`, `Im w` are invisible to `L` but
     invariant under `Hdg`.
   - For `p = q`, the Hodge classes in the middle degree are exactly `⟨γ^{n/2}, Re w, Im w⟩`.
4. **The signature condition is `J ∈ su(H)`.**
   - `Re w`, `Im w` are `su(H)`-invariant for *every* signature (D, including `(3,1)`).
   - They are Hodge only when the Hodge circle lies in `SU(H)`. Since `tr(MJ) = −2(p − q)`, that happens exactly when
     `p = q`.
   - This is the Lean content of stage 5(b), here checked numerically.
5. **At the CM point the wall disappears.** On `E_i⁴` the Weil classes of the `(2,2)` family lie in the span of products
   of the 16 divisors (E). They are exceptional on the generic member only.

**Why exceptional classes need `g ≥ 4`** (`[hand]`; Moonen–Zarhin 1999 state it in their introduction, `[source, P]`,
and prove more in §5.2: for `g ≤ 3`, `Hdg = L` and every power has its Hodge ring generated by divisors).
- Cup product with `θ^{g−2}` is an isomorphism of Hodge structures `H² → H^{2g−2}`, and it carries divisor classes to
  divisor classes.
- So every Hodge class in `H^{2p}` with `p ≤ 1` or `p ≥ g − 1` lies in the divisor algebra.
- Exceptional classes can occur only for `2 ≤ p ≤ g − 2`, first in `H⁴` of a fourfold.
- On a fourfold `X` itself the exceptional classes are Weil classes (Moonen–Zarhin, Thm 0.1, `[source, P]`). That
  includes the type III fourfolds, where `Hdg` is the full centraliser and yet Weil classes for every imaginary
  quadratic subfield of the quaternion algebra are needed.
- In dimension 5:
  - simple fivefolds have none (Tankeev);
  - non-simple fivefolds need pull-backs of Weil classes from quotient fourfolds (Moonen–Zarhin, Thm 0.2).
- This is the precise form of stage 4's "up to 3 / at 4".

**Worked example: the `(2,2)` Weil class at `E_i⁴`.**
- With `ε = (1, 1, −1, −1)`, the eigenvectors of `M` with eigenvalue `i` are `w₁ = e₁ − ie₅`, `w₂ = e₂ − ie₆`,
  `w₃ = e₃ + ie₇`, `w₄ = e₄ + ie₈`.
- `w = w₁ ∧ w₂ ∧ w₃ ∧ w₄` has 16 terms. `Re w` collects the terms with an even number of `e_{4+k}`, `Im w` those with an
  odd number.
- `J` (with `Je_k = e_{4+k}`) lies in `su(H)`, since `tr(MJ) = −2(2 − 2) = 0`. So `w` is Hodge at `E_i⁴`.
- Assert E places it in the divisor algebra there. S43 stage 6 wrote it out: `w = −(a + ib) ∧ (a′ + ib′)`, with
  `a = [E × 0] + [0 × E] − [Γ_i]` and `b = [Δ] − [E × 0] − [0 × E]` on the factor pairs: the four curves.

*Physical reading (an analogy, with the precise mathematics behind it).*
- The First Fundamental Theorem of invariant theory (Weyl, *The Classical Groups*, `[source, S]`) says:
  - the `GL_n`-invariants of vectors and covectors are generated by contractions;
  - the `SL_n`-invariants are generated by contractions and determinants.
- In colour language: under `U(3)` the singlets are mesons `q̄q`; under `SU(3)` the baryons `ε^{abc} q_a q_b q_c` join
  them. The extra `U(1)` in `U(3)` is baryon number, and it rotates every baryon.
- Here:
  - the divisors are the mesons, bilinears contracted by the hermitian form;
  - the Weil classes are the baryons, the `K`-determinant;
  - the centre `M` of the Lefschetz group is baryon number, acting on `w` by `n i`.
- The signature condition says the Hodge circle carries no baryon number. A Weil class is a Hodge class that is a baryon,
  not a meson.

**Motif and four curves.** At the CM point the four curves give everything: the exceptional classes become products of
four-curve classes. Along the family they cannot stay products of divisors. The one-dimensional centre of `U(H)` is the
whole difference. Ledger L3 records the wall.

## Stage 5(b): the Weil classes are Hodge on their whole family (26 Nov 2026)

**Definitions.**
- `K ⊗ ℝ = ℂ`, so `V = H₁(A, ℝ)` of a variety of Weil type is `ℂ^n` through the `K`-action, and every complex structure
  of the family is `ℂ`-linear (it commutes with `M`).
- In a `K`-basis the base complex structure of signature `(p, q)` is `J₀ = diag(i, …, i, −i, …, −i)`. The family is the
  set of conjugates `PJ₀P⁻¹`, `P` invertible and `K`-linear.
  - This conjugacy class contains the Weil family proper (members that also preserve the polarisation and are positive).
  - Everything below holds on the whole class.
- The **Weil form** is the `K`-determinant `ω = det_K`, complex-valued. Its real and imaginary parts are the two Weil
  classes, real alternating `n`-forms on `V`.
- *Hodge* is stage 2's definition: fixed by the Deligne circle `h(θ) = cos θ + sin θ·J` for every `θ` (on forms, as for
  the Riemann forms of stage 4).

**Result** `[Lean]`, `tau-track/TauTrack/WeilClasses/Family.lean`:
- `hasDerivAt_det_one_add_smul_mul`: **`d/dt det((1 + tR)A)|_{t=0} = tr R · det A`**. So `hasDerivAt_det_of_trace_eq_zero`:
  **a `K`-linear map of `K`-trace zero kills the `K`-determinant.**
  - `su(H)` kills `ω`.
  - The centre, `R = i·1` with trace `ni`, moves it at rate `ni`: stage 5(a)'s `D_M w = n i w`.
- `trace_Jfam`, `trace_Jfam_eq_zero_iff`: **every member has `K`-trace `i(p − q)`, so the family lies in `su(H)` iff
  `p = q`.** The real `tr(MJ) = −2(p − q)` of S43 and 5(a) is the same number.
- `det_circleMat_Jfam_eq_exp`: **`det_K(cos θ + sin θ·J) = e^{iθ(p−q)}` on every member.**
- `weilForm_circle_iff`, `weilClasses_circle_iff`: **the Weil classes are fixed by the Deligne circle of every member
  iff `p = q`.**
  - The statement uses stage 2's `deligneCircle` on the underlying real map (`deligneCircle_Jreal`).
  - `Jreal_Jreal` gives stage 2's hypothesis `J² = −1`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

**What it means.**
- The Hodge side of the variational picture for this family is a theorem: the Weil classes are Hodge at every point, not
  just at the CM point `E_i^n`.
- The same computation shows why the signature matters. The circle's determinant is `e^{iθ(p−q)}`: the "baryon number"
  of the unpublished notes on physical parallels A1 is `p − q`, and it vanishes exactly in signature `(p, p)`.
- What remains for the Hodge conjecture on this family is the algebraic side (ledger L3).

**Worked example.**
- `(p, q) = (2, 2)`, `P = 1`: `J₀ = diag(i, i, −i, −i)`, `h(θ) = diag(e^{iθ}, e^{iθ}, e^{−iθ}, e^{−iθ})`, determinant
  `e^{2iθ}e^{−2iθ} = 1`.
- So `ω(h(θ)v) = ω(v)`, and `Re ω`, `Im ω` are fixed: S43's Weil classes at `E_i⁴`.
- `(p, q) = (3, 1)`: the determinant is `e^{2iθ}`. At `θ = π/2` it is `−1`, and `ω` changes sign: not Hodge (the
  Weil-type fourfold of 5(a)).

**Motif and four curves.** At `P = 1` (the CM point) S43 wrote the Weil class out in four-curve classes. Here the
circle-invariance is carried along the whole conjugacy class by `det_conj`: the determinant does not see `P`.

## Stage 0(b): sources (26 Nov 2026)

The eleven items of the brief of S47 were read and graded in a separate source check. The full graded record, one section per item, is
`docs/batches/S47-sources.md`. Most of it was read in the papers themselves (`[source, P]`). The exceptions, graded `[source, S]`
or "not found", are: Swinnerton-Dyer (LNM 350), Ikeda 2001, Kohnen 2002, Dummit–Kisilevsky–McKay, Silverman and
Birkenhake–Lange. Theorem numbers for Silverman and Birkenhake–Lange are unconfirmed.

**Confirmed.**
- **Low dimension** (Moonen–Zarhin, Math. Ann. 315 (1999), `[P]`):
  - `g ≤ 3`: every power has its Hodge ring generated by divisors.
  - `g = 4`: on `X` the exceptional classes are Weil classes.
  - `g = 5`: simple fivefolds have none (Tankeev); non-simple ones need pull-backs of Weil classes.
- **Markman** (`[P]`):
  - arXiv:2502.03415, Thm 1.5.1: for every imaginary quadratic `K`, Weil classes on sixfolds of discriminant −1 are
    algebraic. Cor. 1.6.1: the Hodge conjecture holds for abelian fourfolds.
  - The ICM survey arXiv:2509.23403, Cor. 1.3: dimension `≤ 5`.
- **Fermat** (`[P]`): arXiv:2609.27301 (Miranda–Movasati–Rufino–Villaflor) exists.
  - Thm 1.1: the Hodge conjecture holds for all Fermat varieties of degree `< 65` except 44, 51, 52.
  - `X^6_{44}` is the smallest open case in degree and dimension (Remark 4.15).
- **11a1** (LMFDB 11.a2, `[P]`):
  - `Δ_min = −11⁵`, torsion `ℤ/5`, split `I₅`, `c₁₁ = 5`;
  - `L(E,1)/Ω = 0.2 = 1·5/5²`, analytic Sha 1.
- **The Schottky form** (`[P]`):
  - Cléry–van der Geer (arXiv:1409.7176v4) state that `J` is the Ikeda lift of `Δ`.
  - Their §6 table (normalised `J = 1` at `D₄/2`) is `40, −12, 6, 2, −1, 1` at `4A₁, 2A₁⊕A₂, 2A₂, A₁⊕A₃, A₄, D₄`, and
    the source check reproduced it by counting root tuples.
  - The raw `θ_{E₈⊕E₈} − θ_{D₁₆⁺}` is `+5160960` at `D₄/2`: S46's `a_J ∈ 5160960ℤ`.
- **Dimensions** (Poor–Yuen 1996, Thm 2.6, `[P]`): `dim S₈(Γ₄) = 1`. `S₈(Γ₃) = S₈(Γ₂) = 0` is `[S]`.
- **The exceptional primes of `Δ`** (Serre, Bourbaki exp. 416, §3.3, `[P]`): 2, 3, 5, 7, 23, 691.

**Corrections** (each changes something we had written or planned).
1. **Lefschetz group.** "Generated by divisors iff `Hdg = L`" is a statement about all powers `Aⁿ`, and with Murty's
   connected `L` it also needs "no type III factor". Stage 5(a)'s definitions now say this, and ledger L3 records the
   Mumford fourfold.
2. **Discriminant convention.**
   - Markman's discriminant is `det H` in `ℚ^×/Nm K^×`. For a `2n`-fold the split class is `(−1)ⁿ`, so "−1" for sixfolds
     means split. Other authors normalise by `(−1)ⁿ`, so that split = 1.
   - This settles the S43 open item on the convention.
   - Stage 8's candidate `H = diag(1, 1, 3, −1, −1, −1)` (`det −3`, and 3 is not a norm from `ℚ(i)`) is **non-split**.
     It is open in the refereed literature (Mostaed, arXiv:2603.20268) and *claimed* in an unrefereed, primarily
     AI-generated Hexagon item (2610.00477, 22 Oct 2026), which we cite only as a claim.
3. **The `τ` congruences (for stage 1; they supersede the lines of the brief of S47 on mod 25 and mod 27).**
   - `τ ≡ nσ₉` mod 25 and `τ ≡ n²σ₇` mod 27 hold for **all** `n`. The conditions `5 ∤ n`, `3 ∤ n` belong to the mod 125 and
     mod 81 refinements.
   - Mod `2¹¹` for `n ≡ 1 mod 8` is Kolberg (1962); Ramanujan had mod `2⁸` for odd `n`.
   - The 1916 paper has identities that imply the 691 congruence but never states it. Ramanujan's unpublished manuscript
     states it (Berndt–Ono, eq. (12.7)), and Wilton (1929) is the first printed proof.
   - The `x³ − x − 1` form of the mod-23 rule is Serre's (1967/68, §3.4(b)).
4. **Ribet 1976.** The theorem is right (`p | B_k ⇔ C(χ^{1−k}) ≠ 0`), but the proof uses weight-2 forms on `Γ₁(p)`. The
   `τ` mod 691 congruence is the motivating level-1 case, not the proof.
5. **Eta products.** `η(z)^a η(Nz)^a` with `(N + 1) | 24` has weight **`a = 24/(N + 1)`**.
   - All seven are newforms: 1.12.a.a, 2.8.a.a, 3.6.a.a, 5.4.a.a, 7.3.b.a, 11.2.a.a, 23.1.b.a.
   - `N = 7` and `N = 23` carry the quadratic characters of conductor 7 and 23.
6. **Katsurada–Mizumoto** (for stage 9).
   - Their Thm 3.1 concerns Klingen–Eisenstein series of lower-degree cusp forms, and is vacuous for `J` (no weight-8
     cusp forms in degree 1–3).
   - Only their Remark 4.9 points at the case: the Ikeda lift of `Δ ≡ E₁₂ mod 691`, with `691 | ζ(−11)`.
   - Not found in the sources read (`docs/batches/S47-sources.md`, item 9): a statement of `J ≡ E₈^{(4)} mod 691`.
   - S46 stage 8's asserted weights give the coefficient form at once (`[hand]` from `[script]`): from the
     Siegel–Weil weights `286/691` (`E₈ ⊕ E₈`) and `405/691` (`D₁₆⁺`),
     `691·E₈^{(4)} = 691·θ_{E₈⊕E₈} − 405(θ_{E₈⊕E₈} − θ_{D₁₆⁺}) ≡ −405(θ_{E₈⊕E₈} − θ_{D₁₆⁺}) mod 691`, a non-zero
     multiple of `J` since `691 ∤ 5160960`. This is the degree-4 analogue of `691·E₁₂ ≡ 65520·Δ mod 691`. Stage 9
     compares it with Remark 4.9's eigenvalue form.
