# S46 (proposed, 25 Nov 2026): the Siegel Φ operator, and the theta map as a cone over the tower of degrees

Status: **proposed**, not started; the author's direction of 25 Nov 2026 (late), after S45 stage 5(b): to move
the construction towards a definition aligned with category theory and to give a more succinct
description of the whole construction. **Widened 26 Nov 2026** into the package batch with the Hodge thread: the
brief of S46 supersedes the stage list below. Found on 26 Nov: Φ is already in Lean in
degree two (`TauTrack/Siegel/SiegelPhi*.lean`, `HeckePhi.lean`), so the new Lean is Φ in every degree.

## The idea in one paragraph
For every degree `g`, the theta map `L ↦ Θ_L^{(g)}` sends lattices to Siegel modular forms. It turns direct sums
into products: `Θ_{L⊕M} = Θ_L Θ_M` (`siegelTheta_orthSum`, `[Lean]`). So for each `g` it is a monoid morphism
`(Lattices, ⊕) → (M_*^{(g)}, ·)`. Siegel's Φ operator, `(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))`, is a morphism of
graded rings `M_*^{(g)} → M_*^{(g−1)}` (it preserves products and weights) with `ΦΘ_L^{(g)} = Θ_L^{(g−1)}`. So
the theta maps are compatible with Φ, and together they form **one morphism into the inverse limit**:

    Θ : (Lattices, ⊕)  →  lim_g ( ⋯ → M_*^{(g)} →Φ M_*^{(g−1)} → ⋯ → M_*^{(1)} → M_*^{(0)} = ℂ ).

The kernel of Φ is the cusp forms, so `0 → S_k^{(g)} → M_k^{(g)} →Φ M_k^{(g−1)}` is exact. Two lattices with the same
theta series up to degree `g − 1` therefore differ in degree `g` by a cusp form. That is the whole Schottky story
in one line: `E₈ ⊕ E₈` and `D₁₆⁺` first differ at `g = 4`, so `J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺} ∈ ker Φ = S₈^{(4)}`. At `g ≥ 5`,
`ΦJ⁽ᵍ⁾ = J⁽ᵍ⁻¹⁾ ≠ 0`, so `J` is cuspidal in exactly one degree. The split (gluing a block, `Schottky/BlockSplit.lean`) and Φ
(pinching a block off at the cusp) are the two directions of the same boundary map.

## Known input
- `[Lean]` `siegelTheta`, `siegelTheta_orthSum`, `siegelTheta_fromBlocks`, `siegelTheta_m1`
  (`TauTrack/Siegel/Theta.lean`); S44 `Schottky/ProductPrinciple.lean`; S45 `Systole/Split.lean`.
- `[script]` `systole_split.py` (block C): along `Z₄₄ = it`, `J/f₄² ∼ e^{−2πt}` and `f₄ →` its genus-3 value.
- `[source, S]` (LMFDB `mf.siegel.phi`, Wikipedia "Siegel operator"): Φ preserves weight; its kernel
  is the cusp forms; `Φ E_k^{(g)} = E_k^{(g−1)}`; it is surjective at level 1 for large `k`, delicate at small `k`.
- `[memory]` `dim S₈(Sp(8, ℤ)) = 1`, spanned by `J` (Poor–Yuen; Igusa), to check.

## Stages
0. **Sources and scan.** Read the LMFDB and Wikipedia entries and one primary text on Φ (Klingen's book, or
   Freitag). Check `dim S₈^{(4)} = 1`. Scan Mathlib and TauCeti for Siegel modular forms, Φ, cusp forms,
   `tendsto_tsum` / dominated convergence for series, and monoid and graded-ring morphisms. Create
   `docs/batches/S46-progress.md`.
1. **Φ on theta series** (Lean). `siegelTheta L (fromBlocks Z′ 0 0 (m1 (it))) → siegelTheta L Z′` as `t → ∞`. The
   terms with `n_g ≠ 0` are bounded by `e^{−π λ t n_g²}`·(the degree-`(g−1)` terms); use dominated convergence
   for `tsum` (search first: `tendsto_tsum_of_dominated_convergence`).
2. **Φ is multiplicative** (Lean) on theta series, from stage 1 and `siegelTheta_orthSum`. The compatibility square
   `Φ ∘ Θ^{(g)} = Θ^{(g−1)}` is then the "cone" statement.
3. **`ΦJ = 0`** (Lean). For `g = 4`, `Φ J⁽⁴⁾ = J⁽³⁾`, which is `0` under S44's named degree-3 hypothesis. For
   `g = 5`, `ΦJ⁽⁵⁾ = J⁽⁴⁾`.
4. **The categorical statement** (statement, Lean if reachable). The lattices with `⊕` form a commutative monoid;
   each `Θ^{(g)}` is a monoid morphism; Φ makes the `M^{(g)}` an inverse system and the `Θ^{(g)}` a cone over it.
   The "genus of birth" of a pair `(A, B)` is the least `g` with `Θ_A^{(g)} ≠ Θ_B^{(g)}`, and the difference
   there lies in `ker Φ`. Worked example: `(E₈ ⊕ E₈, D₁₆⁺)` is born at 4.
5. **Synthesis and dictionary.** Place the systole (genus 1, the cusp), the split and Φ in one picture: the
   boundary of `Ā_g` as the domain of Φ. Dictionary: cusp form, inverse limit, cone, monoid morphism.

## Not in scope
Surjectivity of Φ; Klingen–Eisenstein series; levels other than 1.

## Primer: what Φ is, what it acts on, what it describes (26 Nov 2026)

Grades as in `docs/batches/S46-progress.md`; `[memory]` items are checked in S46 stage 0.

**The objects.**
- *The Siegel upper half-space* `ℍ_g`: complex symmetric `g × g` matrices `Z = X + iY` with `Y` positive definite. A
  point is a principally polarised abelian variety (ppav) with a chosen symplectic basis: `A_Z = ℂ^g/(ℤ^g + Zℤ^g)`.
  For `g = 1` this is the upper half-plane and `A_Z` is the elliptic curve `ℂ/(ℤ + τℤ)`. Block-diagonal `diag(Z₁, Z₂)`
  is the product `A_{Z₁} × A_{Z₂}`.
- *The Siegel modular group* `Sp(2g, ℤ)` acts by `Z ↦ (AZ + B)(CZ + D)⁻¹` (change of symplectic basis); the quotient
  `A_g = ℍ_g/Sp(2g, ℤ)` (moduli of ppav) has dimension `g(g + 1)/2`.
- *A Siegel modular form* of degree `g` and weight `k`: holomorphic `F` on `ℍ_g` with `F(γZ) = det(CZ + D)^k F(Z)` and
  bounded towards infinity (automatic for `g ≥ 2`, Koecher `[memory]`) `[Lean: Siegel/Form.lean]`. Geometrically a
  section of `ω^{⊗k}`, `ω` the determinant of the Hodge bundle (the line of holomorphic `g`-forms on `A_Z`) `[memory]`.
- *Its Fourier expansion*: `F(Z) = ∑_{M} a(M) e^{πi⟨M, Z⟩}`, `⟨M, Z⟩ = ∑ M_ij Z_ij`, over even symmetric positive
  semidefinite integral `M` `[Lean: Siegel/FourierExpansion.lean]`. For a theta series `Θ_L^{(g)}`, `a(M)` counts the
  `g`-tuples of lattice vectors whose Gram matrix is `M` (diagonal: the squared lengths; off-diagonal: the inner
  products).

**The definition.** For `F` of degree `g` and `Z′ ∈ ℍ_{g−1}`,

  `(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))`.

The result is a Siegel modular form of degree `g − 1` and the same weight. In Fourier coefficients Φ keeps exactly
the `a(M′ ⊕ 0)`: the terms with `M_{gg} > 0` carry `e^{−π M_{gg} t} → 0`, and a positive semidefinite `M` with
`M_{gg} = 0` has its whole last row and column 0 `[Lean in degree two: SiegelPhiHom.lean; hand in general]`.

**What it describes.** `diag(Z′, it)` is the product `A′ × E_{it}`; `t → ∞` is `q = e^{−2πt} → 0`, so the elliptic factor
degenerates to the nodal cubic (the Tate curve at `q = 0`, S45 stage 5(a)) and `A′ × E` to a semi-abelian variety
(`A′` extended by the multiplicative group `𝔾_m`) `[memory]`. The Satake compactification
`A_g^* = A_g ⊔ A_{g−1} ⊔ ⋯ ⊔ A₀` remembers only `A′` at that boundary point, and Φ is the restriction of a modular form
to the boundary stratum `A_{g−1}` `[source, P]` (van der Geer, §11; Ghitza–Mullane, arXiv:1403.2451). For curves: a non-separating node pinches a handle, the Jacobian
degenerates to an extension of the Jacobian of the normalisation (genus `g − 1`) by `𝔾_m`, and Φ sees the
normalisation's Jacobian `[memory]`.

**Properties.** Linear and multiplicative (a homomorphism of graded rings), `Φ(1) = 1` `[Lean, degree two]`; kernel
= cusp forms (forms vanishing on the whole boundary) `[Lean, degree two]`; `ΦΘ_L^{(g)} = Θ_L^{(g−1)}`: the tuples
whose last vector is non-zero die `[Lean, degree two]`; `ΦE_k^{(g)} = E_k^{(g−1)}` for Siegel Eisenstein series `[memory]`;
surjective for even `k ≥ g + 2` (Weissauer 1986; van der Geer proves `k > 2g`), where Klingen's Eisenstein series lift
cusp forms back up `[source, P]`; with Hecke
operators, `Φ(T(p)F) = (1 + p^{k−2})T_p(ΦF)` `[Lean, degree two: HeckePhi.lean]`.

**How it is used.** To define cusp forms; for induction on the degree (dimension formulas; Igusa's structure of
the degree-two ring); to construct Klingen Eisenstein series and the Satake compactification; to find where two
theta series first differ (the Schottky form `J` is born in degree 4); for Hecke eigenvalues of non-cusp forms
(`HeckePhi.lean`). In string theory the same limit is a handle of the worldsheet pinching (the non-separating
factorisation of an amplitude) `[memory]`, an analogy only.

**Related.** *The split* (block restriction `F(diag(Z₁, Z₂))`, the separating degeneration; an interior point of
`A_g`, not a boundary point of the Satake compactification) `[Lean: BlockRestriction.lean, Systole/Split.lean]`. The
two are Fourier dual: the split sums out the off-diagonal index `M₁₂` (it pairs with `Z₁₂`); Φ keeps the indices
with last block 0 `[hand]`. *The Fourier–Jacobi expansion*: Φ is its constant term (`SiegelPhi.lean`). *Degree one*:
`Φf = lim_{τ→i∞} f(τ) = a(0)`, the value at the cusp, and its kernel is the cusp forms; `Δ = q + ⋯` has a simple zero
there, the node of the Tate curve (S45). *Toroidal compactifications* keep the extension data that Φ forgets
`[memory]`.

**The four curves.** `E_i × E_i` is `Z = i·1₂ = diag(i, i)`, a split point. Its Néron–Severi group is
`NS(E) ⊕ NS(E) ⊕ Hom(E, E)` `[memory, standard]`: the block classes `[E×0]`, `[0×E]` and the cross classes `Δ`, `Γ_i`
(graphs of `1` and `i ∈ End E`); together they span the integral Hodge classes (S43, `[Lean]`). The minimal class
`θ = [E×0] + [0×E]` is the sum of the two block curves. Pinching one factor (Φ) keeps the block classes and erases the
cross terms, because an abelian variety has no non-constant map to `𝔾_m` (`[hand]`, S46 stage 6). On theta series the
same division: `Θ⁽²⁾(diag(τ, τ′)) = Θ(τ)Θ(τ′)` sees the blocks, the coupling `z` sees the inner products `⟨u, v⟩`
(`ThetaCoupled.lean`), and Φ keeps the pairs with `v = 0`. In degree 4, `E_i⁴ = i·1₄` lies where `J = 0`
(`Schottky/ProductPrinciple.lean`), and its minimal class `θ³/3!` is the sum of the four axis curves, effective, as the
Matsusaka–Ran criterion requires of a product of Jacobians.

## Sources checked 26 Nov 2026 (before the batch; S46 stage 0 starts here)

These were read in a separate source check; `[source, P]` = the paper itself (abstract, introduction or theorem), `[source, S]`
= a secondary account. Five corrections to the first draft of the brief of S46 are marked **Correction**.

1. **Φ.** van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular Forms* (2008),
   arXiv:math/0605346 `[source, P]`: Def. 5.1 (Φ), Def. 5.2 (cusp forms = `ker Φ`); Thm 5.4 (Klingen's `E_{g,r,k}(f)`
   converges for even `k > g + r + 1`, and `Φ^{g−r}E_{g,r,k}(f) = f`; Braun 1938 for `r = 0`); Cor. 5.5 (Φ surjective for
   even `k > 2g`); §11 (`A_g^* = ⊔_{i ≤ g} A_i`; Baily–Borel). **Correction:** the best surjectivity bound is Weissauer,
   *Stabile Modulformen und Eisensteinreihen*, LNM 1219 (1986), p. 87: even `k ≥ g + 2` `[source, S]` (quoted in
   Ghitza–Mullane, arXiv:1403.2451, who also identify Φ with restriction of sections of `ω^k` to `A_{g−1}`,
   `[source, P]`); for odd `k`, Φ can fail to be onto. `ΦE_k^{(g)} = E_k^{(g−1)}` was not found stated `[memory]`.
   Textbook: Freitag, *Siegelsche Modulfunktionen*, Grundlehren 254 (1983).
2. **The Schottky form.** van der Geer §15 `[source, P]`: `θ_{E₈⊕E₈} − θ_{D₁₆⁺}` is a weight-8 cusp form whose zero
   divisor is the closure of the Jacobian locus; Igusa, *Schottky's invariant and quadratic forms*, Christoffel
   Symposium (Birkhäuser 1981), 352–362, and Igusa, *On the irreducibility of Schottky's divisor*, J. Fac. Sci.
   Univ. Tokyo 28 (1981/82), 531–545 `[source, S]`; a proof in Poor, Proc. AMS 124 (1996). `dim S₈(Γ₄) = 1`:
   Poor–Yuen, Bull. Austral. Math. Soc. 54 (1996) `[source, S]`. **`J` is the Ikeda lift of `Δ`** (van der Geer,
   Ex. 21.2, `[source, P]`). Equality of the two theta series: Witt (1941) for `g = 2`, Igusa and Kneser (1967) for
   `g = 3` `[source, S]`; they differ at `g = 4`.
3. **Matsusaka–Ran.** Matsusaka, Mem. Coll. Sci. Kyoto A 32 (1959) (an irreducible curve of class `θ^{g−1}/(g−1)!`
   forces `(A, θ) ≅ (J(C), θ_C)`); Ran, Invent. Math. 62 (1981) (an effective 1-cycle `∑ C_i` generating `A` with
   `C·θ = g` forces `A ≅ ∏ J(C_i)`); Collino, Proc. AMS 92 (1984), a characteristic-free proof `[source, S]`.
4. **The integral Hodge conjecture for one-cycles.** Beckmann–de Gaay Fortman, Compositio 159 (2023), 1188–1213,
   arXiv:2202.05230 `[source, P]`: Thm 1.1, for a ppav the minimal class `γ_θ` is algebraic iff the integral Hodge
   conjecture holds for one-cycles (on `A × Â`, hence on `A`); Thm 1.2, true for products of Jacobians; for Pryms
   `2γ_θ` is algebraic. Grabowski, thesis (Duke 2004): abelian threefolds `[source, S]`. **Correction (the very
   general case is no longer open):** Engel–de Gaay Fortman–Schreieder, *Matroids and the integral Hodge conjecture
   for abelian varieties*, arXiv:2507.15704 (v3 Mar 2026), unrefereed as far as checked `[source, P]`: on a very
   general ppav of dimension `g ≥ 4` every class of codimension `2 ≤ c ≤ g − 1` that is algebraic is `m θ^c/c!` with
   `m` even, so `γ_θ` is not algebraic; the same for the intermediate Jacobian of a very general cubic threefold,
   which is therefore not stably rational. Method: multivariable Mumford degenerations to the boundary, monodromy,
   non-cographic regular matroids. Voisin, JEMS 19 (2017), Cor. 4.4 `[source, S]`: a cubic threefold has a Chow
   decomposition of the diagonal iff `θ⁴/4!` on its intermediate Jacobian is algebraic.
5. **Weil classes.** **Correction (title and method):** Markman, arXiv:2502.03415 is *Cycles on abelian 2n-folds of
   Weil type from secant sheaves on abelian n-folds* `[source, P]`: Thm 1.5.1, Weil classes are algebraic on abelian
   sixfolds of Weil type with discriminant `−1`, every `K`; Cor. 1.6.1, the Hodge conjecture for abelian fourfolds
   (specialising sixfolds to products of a Weil fourfold and a Weil surface, Schoen 1998 Prop. 10, with
   Moonen–Zarhin and Ramón Marí). **The degeneration stays inside the Weil locus of `A₆`; nothing goes to the
   boundary.** His ICM survey, arXiv:2509.23403 `[source, P]`: the Hodge conjecture for all abelian varieties of
   dimension `≤ 5`. Schoen, Compositio 65 (1988) (`K = ℚ(i)`, `ℚ(√−3)` fourfolds) and Addendum, Compositio 114
   (1998). van Geemen, Math. Z. 221 (1996), 617–631: a second proof of the principally polarised `ℚ(i)` fourfold
   case by theta functions (a projection of the Kummer map onto a quadric in `ℙ⁵`; cycles from its rulings)
   `[source, S]`. **Correction (conventions):** Markman and Koike label the `ℚ(i)` discriminants differently.
6. **The boundary of Weil loci.** Brosnan, arXiv:2609.14169 (Sep 2026) `[source, P]`: with `disc = det ∈ ℚ^×/Nm K^×`,
   signature `(n, n)` has an isotropic `K`-subspace of dimension `n` iff `disc = (−1)^n`; Weil fourfold families
   always meet the boundary. Hermitian Φ lowers the degree by one: Nagaoka, arXiv:2312.06318 `[source, P]`. The
   boundary components `U(n − r, n − r)` were not found stated `[memory]`.
7. **Hodge loci and degenerations.** Cattani–Deligne–Kaplan, J. AMS 8 (1995) `[source, P]` (abstract); Deligne,
   *Théorie de Hodge II*, Publ. IHÉS 40 (1971), Thm 4.1.1 (the fixed part) `[source, S]`; Schmid (1973), Steenbrink
   (1976), Clemens (1977) `[memory]`.
8. **Products of elliptic curves.** Imai, Kodai Math. Sem. Rep. 27 (1976): the Hodge ring of any product of
   elliptic curves (CM or not) is generated by divisors `[source, S]`; `Eⁿ`: Tate (1965), Murasaki (1969)
   `[source, S]`. **Correction:** no CM hypothesis is needed.
9. **Siegel–Weil.** `E_k^{(g)}` converges for even `k > g + 1` `[source, P]`; for `k = 8`, `g ≤ 6`, the mass formula for
   the genus of `E₈ ⊕ E₈` and `D₁₆⁺` is Siegel's Hauptsatz (Ann. of Math. 36, 1935); `dim M₈(Γ_g) = 2` for
   `4 ≤ g ≤ 8` `[source, S]`.
