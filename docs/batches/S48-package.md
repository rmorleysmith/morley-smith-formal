# Hodge and Birch–Swinnerton-Dyer in tandem: explicit cycles on both sides (S48)

26 November 2026. A self-contained account of roadmap row S48. Records: `docs/batches/S48-progress.md` (every stage, with
objects and maps first), the unpublished plan of S48 (the plan and the rundown of Markman's work), `docs/batches/S48-sources.md` (the
sources, graded); numerics: `docs/NUMERICS.md`; proof outlines: `docs/PROOF-OUTLINES.md`; terms: `docs/DICTIONARY.md`
§11; physics parallels kept for later: the unpublished notes on physical parallels (A12–A15).

**Grades.** `[Lean]` proved in Lean in the S48 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`) with no `sorry` and the standard axioms; `[script]`
asserted by a script in `scripts/numerics/` that exits 0; `[source, P]` read in the source itself; `[source, S]` stated
in a secondary account; `[memory]` not checked; `[hand]` our own argument, not formalised. Everything here is known
mathematics, formalised or computed. Unrefereed claims are cited as *claimed*.

---

## 1. The idea

A Hodge class is a map `ℤ(−p) → H^{2p}`. A rational point of an elliptic curve is an extension of `ℤ` by `H₁(E)`. Both
conjectures say that such an invariant comes from an algebraic cycle, and both are proved where someone built the
cycle from a **special point** and a **transport mechanism**: Heegner points (a CM point, carried by the modular
parametrisation), and Markman's sheaves (the Abel–Jacobi curve, carried by Orlov's equivalence and a deformation
theorem). S48 builds explicit cycles on both sides, alternately, and turns numerical observations into theorems
one at a time.

The base is the level-11 form `f = η(z)²η(11z)²` and its curve 11a1, `y² + y = x³ − x² − 10x − 20` (S35, S36), and on
the Hodge side the square `E_i × E_i` with its four curves, the Weil classes, and the walls of S47.

## 2. The tandem table, filled in

| | Hodge side | Birch–Swinnerton-Dyer side |
|---|---|---|
| **The cycle built** | the Abel–Jacobi curve class `γ` and its divided powers `γ^d/d!`, Hodge at every `Z ∈ ℍ_g`: `curveClass_mem_siegel`, `esymmClass_mem_siegel` `[Lean]` | four Heegner points on 11a1 (`D = −7, −8, −19, −43`), on the curve and on its twists: `equation_heegner_neg7` (and three more), `equation_twistPoint_neg7` (and three more) `[Lean]` |
| **It is not trivial** | `θ^c/c!` is a primitive vector of `Λ^{2c}(ℤ^{2g})`: `latticeDivPow_primitive` `[Lean]` | the twist points have infinite order, and the twists positive rank: `not_isOfFinAddOrder_twistPoint_neg7` (and three more), `finrank_heegnerTwist_pos` `[Lean]` |
| **How a cycle is detected** | fixed by the Deligne circle; on any Hodge structure of weight `2k` this is type `(k, k)`: `mem_piece_iff_circle_fixed` `[Lean]` | its class in `ℂ/Λ`, an extension of `ℤ` by the lattice: `exists_isExtIso_iff`, `extClass_eq_iff`; on TauCeti's mixed Hodge structures: `extension`, `exists_shear_iff_isExtIso` `[Lean]` |
| **The special point** | `X × X̂`, where the Weil classes are polynomials in three divisor classes: `weilClass_mem_siegel` `[Lean]`, `markman_spinors.py` `[script]` | the cusp `0` of `X₀(11)`, whose class has order exactly 5: `addOrderOf_extClass_cusp` `[Lean]`; the CM points `τ_D` `[script]` |
| **The transport** | semiregular deformation, a named input, with the seed (algebraic at one member) a second hypothesis: `SemiregularTransport`, `weil_algebraic_of_semiregularTransport` `[Lean]`, conditional | the modular parametrisation, a named input (modularity): `BSDInputs11`, `birchSwinnertonDyer_11a1` `[Lean]`, conditional |
| **A bound from a special fibre, a bound from an object** | `NS(J₀(23))` has rank at most 2 by Frobenius at `p = 2, 5, 7`, at least 2 by two curves: `x0_23_exact.py` `[script]` | the torsion of 11a1 has order at most 5 by reduction at 3, at least 5 by the point `(5, 5)`: `card_torsion_curve11a2` `[Lean]` |
| **The finite groups** | the glue `Λ²ℤ⁴/(NS ⊕ T) ≅ (ℤ/2N)²`, of order 64 at `N = 4`: `glueEquiv`, `gap_sixty_four_index` `[Lean]` | torsion `ℤ/5`, Tamagawa number 5 at 11: `card_torsion_curve11a2`, `tamagawaNumberAt_curve11a2_primeEleven` `[Lean]` |
| **Degeneration** | the Tate parameter `q` as an extension class, monodromy `1 + N`, cokernel of order `|m|`: `exists_isExtIso_tate_iff`, `monodromy_isExtIso`, `index_range_grN` `[Lean]` | the same object: `c₁₁ = v₁₁(q) = 5`, `level11_three_fives` `[Lean]` |
| **Correspondences** | the isogeny cycles `T_n` on `E_i × E_i`: `isogenyCycle_eq`, `diag_mul_isogenyCycle` `[Lean]` | Hecke operators on `J₀(23)`: `T₂² + T₂ − 1 = 0`, `x0_23_exact.py` `[script]` |
| **The `L`-value** | (the pole order of `L(H^{2p}, s)`; S41) | `L(f, 1) ≠ 0`: `Lf_one_ne_zero`; Gross–Zagier on four points to 25 digits `[script]`; the geodesic law at `D = 5`: `geodesicFive_law` `[Lean]` |

## 3. The side of Birch and Swinnerton-Dyer

**Heegner points (stage 1).** For the four class-number-one fields in which 11 splits, the CM point `τ_D` maps to a
point `P_D` of 11a1 over `ℚ(√D)` (`heegner_points_11a.py`, 60 digits, `[script]`). Exactly: each `P_D` is on the curve;
its trace is `(16, −61) = 2·(5, 5)` every time; its minus part is a rational point of the twist
`W_D : V² = U³ − 4DU² − 160D²U − 1264D³`, namely `(36, 484)`, `(−28, 968)`, `(1065/4, 33517/8)`,
`(769209/16, 675794317/64)` (`heegner_twists_11a.py`, exact; `BirchSwinnertonDyer/HeegnerPoints.lean`, `[Lean]`). These twist points have
infinite order, by reduction at two primes (`BirchSwinnertonDyer/HeegnerInfiniteOrder.lean`, `[Lean]`). The link "`P_D = φ(τ_D)`" stays
`[script]`: it needs the uniformisation `ℂ/Λ ≅ E(ℂ)`.

**Points as extensions (stage 5).** A point `z mod Λ` is the class of the extension `E_z` of `ℤ` by `Λ` with period
map `(h, n) ↦ p(h) − n·z`. `E_z ≅ E_{z′}` iff `z′ − z` is a period; the Baer sum is the sum of points; an integral
lift of 1 killed by the period map exists iff the point is zero (`MixedHodge/PointExtension.lean`). The same on TauCeti's
`MixedHodgeStructure`, through a twist of the Hodge filtration (`MixedHodge/Extension.lean`). TauCeti's category has
rational morphisms, so torsion classes split there: the order 5 of the cusp is visible only integrally.

**The eta quotient and the congruence (stage 7).** `τ(n) ≡ a_n(f) (mod 11)` for every `n`
(`ramanujanTau_modEq_newform11`, `[Lean]`), by `P¹¹ = P(q¹¹)` over `𝔽₁₁`. The function `u = (η(z)/η(11z))¹²` is
invariant under `Γ₀(11)`, has no zeros in the upper half-plane, and `u·q⁵ → 1`: its divisor is `5(0) − 5(∞)`, the
explicit rational equivalence behind the order 5 (`EtaQuotients/Level11Function.lean`, `[Lean]`).

**Gross–Zagier, Gross–Kohnen–Zagier, geodesics (stage 8).**
- `L(f, 1)·L′(f_D, 1)·√|D| = 4π²(f, f)·ĥ(R_D)` for the four points, to 25 digits, and `L′(f_D, 1) = (5/2)·Ω_D·ĥ(R_D)`
  (`gross_zagier_11a.py`, `[script]`; the theorem `[memory]`).
- On 37a1 the Heegner sums are `b(d)·(0, 0)` for 38 values `d ≤ 150`, with Zagier's `b(67) = 6`, `b(83) = −1`,
  `b(148) = −3`, and the Hecke relation of weight 3/2 (`heegner_37a.py`, `[script]`).
- For `D > 0` the closed geodesic replaces the CM point: `L(E_D, 1)√D/Ω = 5(P_D/Ω)²` on 13 discriminants
  (`geodesic_periods_11a.py`, `[script]`), and for `D = 5` the law `(2πi·period)² = L(f, 1)·g(χ)·L(f ⊗ χ, 1)` in Lean
  (`geodesicFive_law`).

**The conjecture for 11a1, conditionally (stage 12).** `birchSwinnertonDyer_11a1 : BSDInputs11 → E.BirchSwinnertonDyer`,
against TauCeti's statement (`[Lean]`). The four inputs, as stated in S48 (§10 corrects the second: it is the leading-coefficient clause, not Manin's
statement; S52's `birchSwinnertonDyer_11a1_of_three` replaces it by Manin's statement on the period lattice):

| Input | Statement in Lean |
|---|---|
| modularity | `E.LFunction n = newform11 n` for all `n` |
| "Manin constant 1" (the equation `Ω = 5·L(f, 1)`) | `Ω(E) = 5·L(f, 1)` |
| rank 0 | `finrank ℤ E(ℚ) = 0` |
| `Ш` trivial | `Nat.card Ш = 1` |

Everything else in the quotient `Ω·Reg·#Ш·∏c_p/#tors²` is a theorem: the regulator in rank 0 (TauCeti);
`#E(ℚ)_tors = 5` (`card_torsion_curve11a2`); `∏c_p = 5` (`tamagawaProduct_curve11a2_eq_five`: good reduction away
from 11, and Tate's algorithm at type `I₅` over the integers of `ℚ₁₁`); `L(f, 1) ≠ 0`; and the fact that every analytic
continuation of `L(E, s)` is forced to be `L(f, s)` (`isContinuation_eqOn`).

## 4. The Hodge side

**The curve class on every principally polarised torus (stage 2).** `γ = Σ a_k ∧ b_k` is fixed by the Deligne circle
of `siegelJ Z` for every `Z ∈ ℍ_g`, and so is every `γ^d/d!`. The reason: `Λ(A)` sends the bivector of `S` to that of
`ASAᵀ`, and the circle is symplectic (`CyclesOnTori/AbelJacobiClass.lean`). Poincaré's formula (that these are the classes of the
loci `W_d` on a Jacobian) is a named input.

**Integral classes (stage 11).** `θ^c/c!` is defined over `ℤ`, `θ^c = c!·(θ^c/c!)`, and it is primitive: two
contractions act as `∂/∂ν_k`, and `c` of them send it to 1. Consequences: the rational line through `θ^c` meets the
lattice in `ℤ·θ^c/c!`, and `θ^c` is divisible by `c!` and by nothing more (`WeilClasses/IntegralClasses.lean`). S43's gap 64 is the
index of `NS ⊕ T` in `Λ²ℤ⁴` for `E_i × E_{4i}`: the map `x ↦ (x₁₂ + N·x₃₄, x₂₃ + N·x₁₄)` to `(ℤ/2N)²` has kernel `NS ⊕ T`
(`CyclesOnTori/GlueIndex.lean`).

**Markman's linear algebra (stages 3, 6).** `ΛM` is the spinor module of `M* ⊕ M` (`WeilClasses/SpinorModule.lean`). The pure spinor
`exp(tΘ)`, `t² = −d`, is killed by the graph `W` of `−t·Θ`; the `K`-structure `η` has `η² = −d`; and `Ωⁿ = n!·Λ^{2n}W` with
`Ω = B − dA + tπ`, for every `n` (`WeilClasses/PureSpinor.lean`, `[Lean]`). The spinor square `T(ℓ, ℓ) = 4ⁿΩⁿ/n!` is `[script]` for
`n ≤ 3` (`markman_spinors.py`). So on `X × X̂` the Weil classes are the two parts of `(B − dA + √−d·π)ⁿ/n!`, and they are
Hodge classes at every `Z` (`weilClass_mem_siegel`): `π` because the pairing of a space with its dual needs no choice,
`A` and `B` because `Θ` is a polarisation. The secant sheaf count `k = 1`, `m = d + 1` is arithmetic in `ℚ[Θ]`
(`secant_sheaf.py`). On `E_i⁴`, Markman's action and S43's differ by an isogeny of degree 16 (`markman_ei4.py`).

**Correspondences (stage 4).** `T_n = Σ_{deg φ = n} Γ_φ` on `E_i × E_i`: `[T_n] = r₂(n)([E × 0] + n[0 × E])`,
`Δ · T_n = (n + 1)r₂(n)`, `T_m · T_n = (m + n)r₂(m)r₂(n)` (`CyclesOnTori/IsogenyCycles.lean`).

**Genus 2 (stage 10).** `X₀(23)` inside `J₀(23)`, exactly, from Manin symbols: the Hecke operator `T₂` satisfies
`x² + x − 1`, so it is a unit, an automorphism of the Jacobian; the Néron–Severi group is `ℤθ ⊕ ℤθ₂`, spanned by the
curve and its image `T₂⁻¹(X)`; the rank is exactly 2 by Frobenius at `p = 2, 5, 7` with Tate's theorem (`[memory]`);
the cusp class has order 11 (`x0_23_exact.py`, `[script]`). Modulo 3 the surface becomes `E′ × E′` and the rank is 4:
the four curves return in the special fibre (`[hand]`).

**The shape of Markman's theorem (stage 13).** For signature `(n, n)`, on a connected family: if the two Weil classes
are algebraic at one member (the seed) and have semiregular transport along the family, they are algebraic at every
member (`weil_algebraic_of_semiregularTransport`). Lean supplies "Hodge at every member" (S47). The seed stands for
Markman's sheaf at `X × X̂`; the transport, for its semiregularity and the theorem of Buchweitz and Flenner. The
transport alone makes no class algebraic (`semiregularTransport_empty`). For `p ≠ q` the classes have weight `p − q ≠ 0` and are not Hodge. And the definition of Hodge
class used throughout (fixed by the circle) is the classical one (type `(k, k)`) on TauCeti's Hodge structures
(`mem_piece_iff_circle_fixed`).

## 5. One point, seen several times: the fives at level 11

| The 5 | Where | Grade |
|---|---|---|
| `a_p ≡ p + 1 (mod 5)` for primes `p ≠ 11` | the form `f` (S35) | `[Lean]` |
| the cusp class has order 5 in `ℂ/Λ_f` | S36; as an extension class, stage 5(a) | `[Lean]` |
| `div (η(z)/η(11z))¹² = 5(0) − 5(∞)` | stage 7(b) | `[Lean]` (the `q`-expansion form) |
| `#E(ℚ)_tors = 5`, the point `(5, 5)` | stage 12(b) | `[Lean]` |
| `c₁₁ = 5`, the node at 11 | stage 12(d) | `[Lean]` |
| the cokernel of the monodromy `N₅` | stage 9 | `[Lean]` |
| `Ω = 5·L(f, 1)` | the Manin input of stage 12 | input; that `5·L(f, 1)` is a period is `[Lean]` |
| `L(E_D, 1)√D/Ω = 5(P_D/Ω)²`, `L′(f_D, 1) = (5/2)Ω_D ĥ` | stage 8 | `[script]` |

The change of variables in Tate's algorithm moves the torsion point `(5, 5)` to the origin, which modulo 11 is the
node. So the point of order 5 is the point without nonsingular reduction at 11: the torsion 5 and the Tamagawa 5
are one point (the generation is `[hand]`). The formula then reads `L(f, 1) = Ω·5/5²`.

## 6. The two conditional theorems, side by side

| | Stage 12 | Stage 13 |
|---|---|---|
| Statement | TauCeti's `BirchSwinnertonDyer` for 11a1 | the Weil classes are algebraic on the family of signature `(n, n)` |
| Named input | modularity, Manin constant 1, rank 0, `Ш` trivial | the seed (both Weil classes algebraic at one member) and `SemiregularTransport` for each |
| What Lean supplies | the continuation argument; `L(f, 1) ≠ 0`; torsion; Tamagawa product; regulator | the Weil classes are Hodge at every member; weights |
| What the input is | the transport from CM points to rational points, and the finiteness theorems | the transport of a sheaf across the family |

In both, the input cannot be weakened to a statement about all objects: for all classes the second would be the
variational Hodge conjecture.

## 7. The queue

| # | Result | State |
|---|---|---|
| 1 | Four Heegner points on 11a1 | `[Lean]`: on the curve, on the twists, infinite order; `[script]`: `P_D = φ(τ_D)` |
| 2 | `γ` Hodge on every principally polarised torus | `[Lean]` |
| 3 | The secant sheaf count | `[script]` |
| 4 | The isogeny cycles `T_n` | `[Lean]` |
| 5 | `η(z)²η(11z)² ≡ Δ (mod 11)` | `[Lean]` |
| 6 | Points as extensions | `[Lean]` |
| 7 | The Clifford module; Markman at `n = 1, 2, 3` | `[Lean]` for the module, the annihilator and `Ωⁿ = n!·Λ^{2n}W`; the spinor square `[script]`, `n ≤ 3` |
| 8 | `θ^c/c!` primitive; the gap 64 | `[Lean]` |
| 9 | Gross–Zagier, Gross–Kohnen–Zagier | `[script]` |
| 10 | BSD for 11a1, conditional | `[Lean]`, four named inputs |
| 11 | `X₀(23) ⊂ J₀(23)` | `[script]`, exact |
| 12 | Circle-invariants are type `(p, p)` | `[Lean]` on abstract Hodge structures; CS5 for `Λ^k` of a torus |
| 13 | Geodesic periods on `X₀(11)` (added at the author's direction) | `[script]`, 13 discriminants; `[Lean]` for `D = 5` |
| 14 | The Weil classes of `X × X̂` are Hodge at every `Z` (added at the author's direction) | `[Lean]` |

## 8. The construction sheets, as they stand

Full text: CS1–CS3 in the unpublished plan of S48 (CS1 revised in `docs/batches/S48-progress.md`); CS4, CS5 in `docs/batches/S48-progress.md`.

- **CS1. A cycle for the Weil class off the CM point.** Changed by the sources: Schoen's cycles are explicit. A
  triple cover `C₇ → C₃` gives a Prym fourfold of Weil type for `ℚ(√−3)`, and the three lifts of the canonical `ℙ²`
  give surfaces whose classes span the Weil classes. Missing: those classes as vectors of `Λ⁴H₁` in coordinates.
- **CS2. The non-split Weil sixfold** (`det = −3`). A sharper form of the wall (`[hand]`): with a quaternionic
  surface `B` on the Shimura curve of discriminant 6, `A × B` is a split eightfold; Markman's method at `n = 4` would
  reach it. Missing: semiregularity for a secant sheaf on a fourfold.
- **CS4. The form of weight 3/2.** The script has `b(d)` from the Heegner points, not the form `g`. Missing: the two
  ternary quadratic forms whose theta series give `g`.
- **CS5. The Hodge structure on `Λ^k` of a torus.** Stage 13(b) proves "fixed by the circle is type `(k, k)`" on any
  TauCeti Hodge structure. Missing: the exterior power as such a structure (TauCeti has tensor products).

## 9. What is not done

- **Inputs never proved here.** Modularity, the Manin constant, rank 0 and `Ш` for 11a1; semiregular transport;
  Poincaré's formula.
- **Links that stay `[script]`.** `P_D = φ(τ_D)` (needs `ℂ/Λ ≅ E(ℂ)`); the group-law step from `P_D` to the twist point;
  the spinor square for general `n`; Gross–Zagier and Gross–Kohnen–Zagier; everything about `J₀(23)`.
- **Theorems used from memory, no source read.** Carlson's theorem on extensions; Gross–Zagier, Waldspurger, Popa;
  Grothendieck's theorem on the group of components; Tate's theorem and Eichler–Shimura (stage 10); Mattuck's theorem
  (stage 11); Buchweitz–Flenner (stage 13).
- **Bridges not built.** Between S47's coordinates for the Weil family and stage 6(d)'s for `X × X̂`; between the real
  classes of stage 6(d) and stage 6(b)'s identity over a ring containing `√−d`; the Hodge structure on `Λ^k` (CS5).
- **Not attempted.** Rank one as a Lean theorem about a Heegner point of 11a1 itself; `L(J₀(23), 1)/Ω`; Heegner points
  on `X₀(23)`; Schoen's surfaces in coordinates.

## 10. Corrections made along the way

- The plan said Markman's machine at `n = 1` "should return our four curves"; it returns three. The fourth, `Γ_i`,
  needs complex multiplication (plan §2.5, corrected).
- The plan's range of `d` for the secant sheaf and its account of Schoen's method were corrected from the sources
  (stage 0(b)).
- Zagier's `b(d)` sums over all forms of discriminant `−d`, primitive or not, and is halved when `37 | d`; summing
  over primitive forms gave `b(148) = −6` and broke the Hecke relation (stage 8(b)).
- The Gross–Zagier constant: with the modular degree the formula was off by 2; the degree-free form
  `L′(E/K, 1)·√|D|·u² = 4·Area·ĥ(P_K)` is the one asserted (stage 8(a), 8(b)).
- `Λ⁴(c)w_M = +4w_N`, not `−4w_N` as first written (stage 6(c)).
- The stage-0 scan said Mathlib had no Frobenius for power series; it has `FiniteField.PowerSeries.expand_card`
  (corrected; used in stage 7(a)).
- Stage 6(d), added from a side study at the author's direction, was overlooked until stage 11 and then
  carried out.
- Stage 12 began with six inputs; the torsion order and the Tamagawa product were then proved, leaving the four of
  the plan.
- `SemiregularTransport` was first stated as "Hodge at every member implies algebraic at every member", with no seed;
  that is the Hodge conjecture for the class along the family, more than the transport supplies. After a review (26
  Nov 2026) the seed (algebraic at one member) and connectedness are antecedents, the seed is a separate hypothesis
  of the theorem, and `semiregularTransport_empty` shows the transport alone gives nothing.
- **Found in S51 stage 0(c), 26 Nov 2026 (`docs/batches/S51-inputs.md`).** (a) The input `maninConstant`, as stated
  (`Ω = 5·L(f, 1)`), is the leading-coefficient half of BSD for 11a1 itself, given the proved torsion and Tamagawa
  product: it is true (to `10⁻⁴⁰`), but it is not Manin's statement. That statement is about the period lattice
  `Λ_f`, and the step to `Ω = 5·L(f, 1)` is a computation in S36's terms. The fix, scheduled for S51 stage 4, makes
  the input "`Ω` is the real period of `Λ_f`" and proves `Ω = 5·L(f, 1)` in Lean. (b) The input `rank` is the
  order-of-vanishing half, which is acceptable for an input about `E(ℚ)`; S51 stage 4 aims to prove it. (c)
  `PoincareFormula` is not tied to the point `Z`; `poincare_span_le` should be read only at Jacobians (S51 stage 15).
- **Fixed in S51 stage 4(b), 26 Nov 2026.** `TauTrack/BirchSwinnertonDyer/ManinLattice11.lean`: the Manin input is now
  `maninLattice`, "the real period of `E` is the real period of the lattice `2πi·Λ_f`", and `Ω = 5·L(f, 1)` is a
  theorem (`realPeriod_eq_five_mul_Lf_one`: the real period of `2πi·Λ_f` is `10πκ`, and `L(f, 1) = 2πκ`). Cite
  `birchSwinnertonDyer_11a1_of_lattice` (inputs `ManinBSDInputs11`) in place of `birchSwinnertonDyer_11a1`. The
  rank stays an input; an exact 2-descent checks it (`scripts/numerics/descent_11a.py`, S51 stage 4(a)).
- **Fixed in S51 stage 15, 27 Nov 2026 (finding F1).** `PoincareFormula g Jac Alg` now quantifies over the points of
  a locus `Jac` (the Jacobians), with `Alg` depending on the point, and `poincare_span_le` needs `Z ∈ Jac`. Witnesses
  `poincareFormula_top`, `not_poincareFormula_bot` in `TauTrack/CyclesOnTori/InputWitnesses.lean`.
- **Fixed in S51 stage 15(b), 27 Nov 2026 (finding F5).** `SemiregularTransport` constrained the family only by
  invertibility and connectedness. S47's family contains complex tori that are not algebraic, where the Weil classes
  are not Chern classes of coherent sheaves (Voisin 2002), so the input was false for natural `Alg`. It now takes a
  hermitian form `H` with entries in `K = ℚ(√−d)` (`IsKRational d H`) and requires every member to be polarised by it
  (`IsPolarisedBy H P`: `H`-unitary, `−i·H·J` positive definite; witnesses `isKRational_sigForm`,
  `isPolarisedBy_one`). Rationality is what makes the members abelian varieties: over `ℂ` every member is polarised by
  some form. For the Weil classes it is then the Lefschetz `(1,1)` theorem at
  `n = 1`, Markman at `n = 2` and at `n = 3` for discriminant `−1`, and open otherwise. Also recorded: the
  `maninLattice` input of 4(b) is equivalent to `maninConstant` given the proved lemmas; what is gained is that the 5
  is proved, not that the input is gone.

## 11. Verification

- `lake build` in `tau-track/` passes; only the Palomar `Challenge.lean` files carry `sorry`. S48 is twenty Lean files
  in the S48 files of `tau-track/TauTrack/` (present paths in `docs/NAMING-MAP.md`), about 4300 lines, with no `sorry` and no axiom beyond `propext`, `Classical.choice`,
  `Quot.sound`.
- Fifteen scripts, all exit 0 (run again on 26 November 2026 for this package): `heegner_points_11a.py`,
  `heegner_twists_11a.py`, `curve_class_hodge.py`, `secant_sheaf.py`, `isogeny_cycles.py`, `point_extensions_11a.py`,
  `markman_spinors.py`, `markman_ei4.py`, `eta_congruence_11.py`, `eta_quotient_11.py`, `gross_zagier_11a.py`,
  `heegner_37a.py`, `geodesic_periods_11a.py`, `x0_23_exact.py`, `torsion_11a_mod3.py`. Those that use `mpmath` run with
  a Python with numpy and mpmath (`scripts/requirements.txt`).
- The TauCeti pin is `522d48f`; any change of it is to be decided by the author.

## 12. Pointers

- Stage by stage, with objects and maps first, a worked example and the tandem line: `docs/batches/S48-progress.md`.
- The Hodge side as a whole, its gaps and walls: an unpublished working note, `docs/batches/S47-limits.md`.
- The level-11 base: ROADMAP rows S35, S36. The cycles and the walls: rows S43–S47, `docs/batches/S46-package.md`.
- Terms: `docs/DICTIONARY.md` §11. Physics parallels: the unpublished notes on physical parallels.
