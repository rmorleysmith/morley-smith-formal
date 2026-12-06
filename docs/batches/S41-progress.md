# S41 progress

All seven stages done 25 Nov 2026; row S41 added to `docs/ROADMAP.md`. Verification sweep the same day:
all five scripts exit 0, `lake build` in tau-track passes, no `sorry` in the S41 files of `TauTrack/` (present paths in `docs/NAMING-MAP.md`).

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 1. Lines on X, NS as Galois rep | **done 24 Nov 2026** | scripts/numerics/fermat_quartic_ns.py | see git log |
| 2a. Epstein zeta of any lattice: continuation, FE, residue (Lean) | **done 24 Nov 2026** | tau-track/TauTrack/EpsteinZeta/FunctionalEquation.lean | see git log |
| 2b. Instance ℤ[i] ↦ 4ζ(s)L(s, χ₋₄) = 4ζ_{ℚ(i)}(s), covol 1, residue π (Lean) | **done 25 Nov 2026** | tau-track/TauTrack/EpsteinZeta/GaussianIntegers.lean; reusable lemmas added to EpsteinZeta/FunctionalEquation.lean | see git log |
| 2c. Scaling Z_{aL}(s) = (a²)^{−s} Z_L(s), continuation, residue; flux lattice √c·ℤ[i] (½∫G∧G = c(c₁² + c₂²)), residue π/c (Lean) | **done 25 Nov 2026** | EpsteinZeta/FunctionalEquation.lean (scaling), EpsteinZeta/GaussianIntegers.lean (flux lattice) | see git log |
| 3. Hecke characters of K: `HeckeCharacterPID` (Lean); ψ of η(4z)⁶ (Lean + numerics) | **done 25 Nov 2026** | tau-track/TauTrack/HeckeCharacters/PrincipalIdealDomain.lean, HeckeCharacters/GaussianPsi.lean; scripts/numerics/hecke_psi_eta4.py | see git log |
| 4a. Pole counting for ∏ L(s, χ_i) and for pairs (Lean); instance NS ⊗ NS: order 106 at s = 3 | **done 25 Nov 2026** | tau-track/TauTrack/TatePoles/PoleCount.lean, TatePoles/FermatQuartic.lean | see git log |
| 4b. T⊗T = L(ψ², s)ζ(s−2)L(χ₋₄, s−2) as Euler factors at every odd p (numeric p < 2000; Lean algebra) | **done 25 Nov 2026** | tau-track/TauTrack/TatePoles/TensorEuler.lean, TatePoles/FermatQuartic.lean, HeckeCharacters/GaussianPsi.lean; scripts/numerics/fermat_tensor_euler.py | see git log |
| 5. Table 109 / 212 / 404: explicit classes = pole orders (asserting script) | **done 25 Nov 2026** | scripts/numerics/fermat_quartic_table.py | see git log |
| 6. Λ² of a symplectic 4-space: Sp(4) → O(Λ², Pf) fixing ω, signature (2,3) on ω^⊥, ℍ₂ → positive 2-planes (Lean) | **done 25 Nov 2026** | tau-track/TauTrack/HodgeStructures/SymplecticOrthogonal.lean | see git log |
| 7. Rankin–Selberg: local identity (Lean), global identity for η(4z)⁶ (numeric), statements with sources | **done 25 Nov 2026** | tau-track/TauTrack/TatePoles/LocalRankinSelberg.lean; scripts/numerics/rankin_selberg_eta4.py | see git log |

## Results so far
- Stage 7. Lean (`TatePoles/LocalRankinSelberg.lean`, no `sorry`): for a 2-dimensional g with trace a, determinant d and
  `a_{p^m}` from the Hecke recursion, `a_{p^m}²` satisfies the order-3 recursion of
  `(1 − α²X)(1 − β²X)(1 − αβX)` (a ring identity at each m), so in `R⟦X⟧`
  `∑ a_{p^m}² X^m · (1 − (a² − 2d)X + d²X²)(1 − dX)² = 1 − d²X²`: the local Rankin–Selberg identity at a
  good prime. Numerics (`rankin_selberg_eta4.py`, < 1 s): for f = η(4z)⁶ the local identity at all 1006 odd
  p ≤ 8000 with a_{p^m} read off f, and, coefficient by coefficient for n ≤ 8000,
  `∑ a_n² n^{−s} · ζ^{(2)}(2s − 4) = L(T⊗T, s) = L(ψ², s) ζ^{(2)}(s − 2) L(χ₋₄, s − 2)`.
  Statements (not proved here; sources checked 25 Nov 2026 by bibliographic search):
  * Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical functions*,
    I and II, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372; Selberg, *Bemerkungen über eine
    Dirichletsche Reihe, die mit der Theorie der Modulformen nahe verbunden ist*, Arch. Math. Naturvid. 43
    (1940), 47–50: for a cusp form f of weight k, `∑ |a_n|² n^{−s}` continues meromorphically, with a simple
    pole at s = k whose residue is a positive multiple of the Petersson norm ⟨f, f⟩ (the constant depends on
    the normalisation of ⟨,⟩ and the level; not checked).
  * Shimura, *The special values of the zeta functions associated with cusp forms*, Comm. Pure Appl. Math.
    29 (1976), 783–804: `L(s, f ⊗ g) = L(2s + 2 − k − l, χψ) ∑ a_n b_n n^{−s}` up to bad primes (citation
    confirmed; the displayed form confirmed only through a secondary source, level-1 case, and here
    verified numerically for f = g = η(4z)⁶).
  * Consequence for X: the residue of `∑ a_n² n^{−s}` at s = 3 is `L(ψ², 3)·L(χ₋₄, 1)·½ / ζ^{(2)}(2) =
    L(ψ², 3)/π`, so ⟨η(4z)⁶, η(4z)⁶⟩ is a positive multiple of `L(ψ², 3)/π`; the pole is the one Tate class
    `Δ_T` of T⊗T over ℚ (stage 5).
  * Kudla–Millson (statement only): theta lifts of Kudla–Millson Schwartz forms on a lattice
    of signature (p, q) give generating series of special cycles that are modular; for the flux lattice this
    is the expected modularity of flux-vacuum counting functions. Not checked against a source.
- Stage 6 (`HodgeStructures/SymplecticOrthogonal.lean`, builds in ~18 s, no `sorry`). In Plücker coordinates on Λ²R⁴ ≅ R⁶,
  `Pf(a) = a₁₂a₃₄ − a₁₃a₂₄ + a₁₄a₂₃`, g acts by A ↦ gAgᵀ, i.e. by Λ²g (2 × 2 minors; `act_eq`), multiplicatively
  (`act_mul`). Proved over any commutative ring: `Pf(gAgᵀ) = det g · Pf(A)` (via TauCeti's `det_fin_four`);
  a symplectic g (gᵀJg = J) fixes ω = J, hence `det g = 1` (Pfaffian proof; Pf(ω) = −1) and Sp(4) preserves
  Pf, the wedge pairing and ω^⊥. ω^⊥ = {a₁₃ + a₂₄ = 0} has the orthogonal basis `perpBasis` with −Pf values
  (1, 1, −1, −1, −1) (spanning and independent over any field with 2 ≠ 0): signature (2, 3), so
  Sp(4) → O(2, 3). For Z ∈ Mat₂(ℂ) the frame [Z; 1] has Plücker vector w with Pf(w) = 0 and
  ⟨w, ω⟩ = z₂₁ − z₁₂; for symmetric Z, −Pf(Re w) = −Pf(Im w) = det(Im Z) and Re w ⊥ Im w: ℍ₂ maps to
  positive-definite 2-planes in (ω^⊥, −Pf), the symmetric domain of SO(2, 3). At Z = i·1₂ (`isSiegel_I`)
  the plane is span(perpBasis 0, perpBasis 1). Not proved: det Λ²g = 1 (the "S" of SO), the spin double
  cover Sp(4, ℝ) ≅ Spin(2, 3) (S15(f)), Sp(4)-equivariance of Z ↦ span(Re w, Im w), and the bridge from
  `IsSp` on `Fin 4` to Mathlib's `symplecticGroup (Fin 2)` (a reindexing; Mathlib's `det_eq_one` is the
  same statement there).
- Stage 5 (`fermat_quartic_table.py`, ~6 s; reruns stage 1). Over F = ℚ, ℚ(i), ℚ(ζ₈) (H = Gal(ℚ(ζ₈)/F) =
  {1,3,5,7}, {1,5}, {1}):

  | F | pt×X, X×pt | NS⊗NS | T⊗T | classes | pole at s = 3 | Haar-mean of tr Frob (p < 2·10⁶) |
  |---|---|---|---|---|---|---|
  | ℚ | 2 | 106 | 1 | 109 | 109 | 108.979 |
  | ℚ(i) | 2 | 208 | 2 | 212 | 212 | 211.958 |
  | ℚ(ζ₈) | 2 | 400 | 2 | 404 | 404 | 403.921 |

  Classes: `pt×X`, `X×pt`; the Galois-averaged products `∑_{k∈H} L_{ka} × L_{kb}` of the 48 lines (rank
  computed mod 2⁶¹ − 1; since they are H-invariant, rank_p ≤ rank_ℚ ≤ dim of invariants = (1/|H|)∑χ_NS(k)²,
  so equality proves they span); `Δ_T`, the T-part of the diagonal; over ℚ(i) and ℚ(ζ₈) also `Γ_{σ,T}` for
  σ: x₀ ↦ i x₀. σ permutes the lines by (P, a, b) ↦ (P, a + 2, b); the Lefschetz formula with fixed curve
  x₀ = 0 (genus 3, e = −4) gives tr(σ|H²) = tr(σ²|H²) = −6, hence tr(σ|T) = 0, tr(σ²|T) = −2, so σ_T has
  characteristic polynomial x² + 1, is not a scalar, and Gal(ℚ(i)/ℚ) (σ ↦ σ³ = −σ on T) leaves only Δ_T
  over ℚ. Pole side: points 2; NS⊗NS from characters (stage 4a); NS⊗T 0; T⊗T = #trivial among {1, χ₋₄} on H
  (stage 4b). The mean of the normalized Frobenius trace is weighted uniformly over H (Chebotarev); a
  count-weighted mean reads 108.67 at 2·10⁶, low by Chebyshev's bias (primes ≡ 1 mod 8 are rarer, and that
  class carries t² = 400).
- Stage 4b: `det(1 − X Frob_p | T⊗T) = L_p(ψ², X)(1 − p²X)(1 − χ₋₄(p)p²X)` at every odd p < 2000 (147 split,
  155 inert; `fermat_tensor_euler.py`, left side from a_p(η(4z)⁶) by power sums and Newton, right side
  from Gaussian integers). Lean: `tensorCharPoly a d = (1 − (a² − 2d)X + d²X²)(1 − dX)²` equals
  `(1 − α²X)(1 − β²X)(1 − αβX)²`; `ψ(α)ψ(ᾱ) = N(α)²` for α prime to 2; `ψ(n) = n²` for odd n; the split
  identity (trace ψ(π) + ψ(π̄), det p²) and the inert identity (trace 0, det −p², factor 1 − ψ((p))²X²)
  are proved. Hence L(T⊗T, s) = L(ψ², s)ζ(s−2)L(χ₋₄, s−2) up to the factor at 2, and the pole at s = 3 has
  order 1 from ζ(s − 2), given L(χ₋₄, 1) = π/4 (proved in `Zeros/EisensteinValues.lean`) and
  L(ψ², 3) ≠ 0 (Hecke's non-vanishing on the edge Re s = 3 of absolute convergence; not formalised).
  The class: `Sym²T ⊇ ℚ(−2)`, the T-component of the diagonal (the intersection form on T).
- Stage 4a: `HasPoleOfOrder F s₀ k` ((s − s₀)^k F → c ≠ 0; the order is unique). For Dirichlet
  characters mod `N`, `∏_{i∈S} L(s, χ_i)` has a pole of order exactly `#{i : χ_i = 1}` at `s = 1`
  (Mathlib's `LFunctionTrivChar_residue_one` and `LFunction_apply_one_ne_zero`); for pairs the order
  is `∑_i #{j : χ′_j = χ̄_i}` = `∑_χ m_χ m′_χ̄`. Instance: the four characters `1, χ₋₄ = χ₈χ₋₈, χ₈, χ₋₈`
  mod 8 are quadratic and distinct (values at 3 and 5), so for NS = 5·1 ⊕ 3χ₋₄ ⊕ 6χ₈ ⊕ 6χ₋₈ the pairs
  with χχ′ = 1 number 5² + 3² + 6² + 6² = 106 (`decide`), and `∏_{i,j} L(s − 2, χ_iχ_j)` has a pole of
  order 106 at s = 3. No `sorry`. The pole order is our own `HasPoleOfOrder`, not Mathlib's
  `meromorphicOrderAt` (link not made).
- Stage 3: ψ(a + bi) = λ(a + bi)(a + bi)², λ = 1 (a odd, b even), −1 (a even, b odd), 0 (a ≡ b mod 2), is
  a Hecke character of ℚ(i) of modulus (2) and infinity type z² (Lean `psiGauss`: multiplicative,
  trivial on units, α² on α ≡ 1 mod 2, zero off the units mod 2). Lean also: ψ(ᾱ) = conj ψ(α);
  ψ(π) + ψ(π̄) = 2(a² − b²) for a odd, b even; the coefficient `(1/4)∑_{Nα=n} ψ(α)` vanishes unless
  n ≡ 1 mod 4 (so a_p = 0 at inert p and at 2). Numerics (`hecke_psi_eta4.py`, ~1 s): η(4z)⁶ equals
  the theta series of ψ coefficient by coefficient for n ≤ 8000; a_p = ψ(π) + ψ(π̄) = 2(a² − b²) at 499
  split primes, a_p = 0 at 507 inert primes; a_{p²} = a_p² − χ₋₄(p)p² (weight 3, character χ₋₄).
- Stage 2c: for any full lattice `L` and real `a ≠ 0`, the lattice `aL` (`scaleLattice`, a `ZLattice.comap`)
  has `Z_{aL}(s) = (a²)^{−s} Z_L(s)` as series and for the continuation off `n/2`, with residue
  `(a²)^{−n/2} π^{n/2}/(Γ(n/2) covol L)`. The flux lattice `√c·ℤ[i]` has
  `Z(s) = c^{−s}·4ζ(s)L(s, χ₋₄)` for `s ≠ 1` and residue `π/c`: fluxes with `½∫G∧G ≤ X` number about
  `πX/c` (the counting step is the Tauberian theorem, not formalised). Stage 2 complete.
- Stage 2b: for `L = σ(ℤ[i])` in the mixed space of `ℚ(i)`: `covol L = 1`,
  `Z_L(s) = 4ζ(s)L(s, χ₋₄)` for every `s ≠ 1` (continuation; series identity for real `s > 1` from
  Jacobi's count `tsum_sq_add_sq_rpow`), `= 4ζ_{ℚ(i)}(s)` for `Re s > 1`, residue `π` at `s = 1`. The 4
  is the unit group `{±1, ±i}`. No `sorry`; axioms `propext, Classical.choice, Quot.sound`.
- Stage 2a: the Epstein zeta function of every full lattice continues to `ℂ` with one simple pole at
  `n/2`, residue `π^{n/2}/(Γ(n/2) covol L)`, and `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`. Lean lives in
  tau-track (it needs TauCeti), not in Workshop/ (Mathlib only). Builds with no `sorry`; axioms are
  `propext, Classical.choice, Quot.sound`. In rank 2 the residue is `π/covol(L)`, the Gauss-circle
  constant: by a Tauberian theorem (not formalised) the number of fluxes with `‖G‖² ≤ X` is
  `πX/covol + o(X)`.
- Stage 1: the 48 lines span NS (Gram rank 20, intersections tested over 𝔽₁₇ and 𝔽₄₁, identical);
  Gal(ℚ(ζ₈)/ℚ) acts with character (20, 2, −4, 2) = 5·1 ⊕ 3χ₋₄ ⊕ 6χ₈ ⊕ 6χ₋₈, computed from the
  geometry, and equal to the character read off point counts for all 167 primes 3 ≤ p < 1000
  (#X(𝔽_p) − 1 − p² − a_p(η(4z)⁶) = p·t(p)). Runs in ~3 s.

## Reusable components
- `TauTrack.EpsteinZeta.epsteinFEPair L` (`tau-track/TauTrack/EpsteinZeta/FunctionalEquation.lean`): the radial theta series of
  any full lattice `L` of a mixed space and of its dual as a Mathlib `WeakFEPair` (weight `n/2`, root
  number `covol(L)⁻¹`).
- `completedEpstein_eq`, `completedEpstein_sub`: `Λ_L = π^{−s}Γ(s)Z_L` for `Re s > n/2`;
  `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`.
- `epsteinCont L`, `epsteinCont_eq`, `differentiableAt_epsteinCont`: the continuation of `Z_L`,
  holomorphic off `n/2`.
- `tendsto_epsteinCont_residue`: residue `π^{n/2}/(Γ(n/2) covol(L))` at `s = n/2`.
- `eq_of_ofReal_gt`, `epsteinCont_eq_of_ofReal` (`EpsteinZeta/FunctionalEquation.lean`): identity theorem on `ℂ ∖ {c}`;
  an identity for real `t > n/2` holds for the continuation everywhere off `n/2`.
- `nrComplexPlaces_eq_one`, `mixedInner_self_eq_norm` (`EpsteinZeta/FunctionalEquation.lean`): in an imaginary quadratic
  field (`IsTotallyComplex`, degree 2) the Euclidean length on the mixed space is the norm.
- `gaussLattice`, `gaussEquiv`, `covolume_gaussLattice`, `epsteinCont_gaussLattice`,
  `tendsto_epsteinCont_gaussLattice_residue` (`EpsteinZeta/GaussianIntegers.lean`): the `ℤ[i]` instance.
- `mixedInner_smul_self`, `scaleEquiv`, `scaleLattice L a ha` (instances `DiscreteTopology`, `IsZLattice`),
  `epsteinZeta_scale`, `epsteinCont_scale`, `tendsto_epsteinCont_scale_residue` (`EpsteinZeta/FunctionalEquation.lean`):
  rescaling a lattice.
- `scaledGaussLattice K c hc`, `epsteinCont_scaledGaussLattice`, `tendsto_epsteinCont_scaledGaussLattice_residue`
  (`EpsteinZeta/GaussianIntegers.lean`): the flux lattice `√c·ℤ[i]`.
- `HeckeCharacterPID R σ m k` (`HeckeCharacters/PrincipalIdealDomain.lean`): algebraic Hecke character on generators (modulus `m`,
  infinity type `σ^k`); `map_associated`, `map_pow`; `onIdeal`, `onIdeal_span`, `onIdeal_mul` (descends
  to a multiplicative function on ideals of a PID).
- `psiGauss`, `gaussSign`, `psiGauss_star`, `psiGauss_add_star`, `psiCoeff`, `psiCoeff_eq_zero`
  (`HeckeCharacters/GaussianPsi.lean`): the character of η(4z)⁶. `hecke_psi_eta4.py`: theta series of ψ = η(4z)⁶.
- `HasPoleOfOrder`, `HasPoleOfOrder.unique`, `HasPoleOfOrder.comp_sub`,
  `hasPoleOfOrder_prod_LFunction`, `hasPoleOfOrder_prod_pairs` (`TatePoles/PoleCount.lean`): pole orders of
  products of Dirichlet L-functions at `s = 1`.
- `chi8`, `chiM8`, `chiM4`, `nsChars`, `nsChars_mul_eq_one_iff`, `nsChar`, `card_nsPairs`,
  `hasPoleOfOrder_prod_nsChar_shift` (`TatePoles/FermatQuartic.lean`): the Fermat-quartic instance (106).
- `tensorCharPoly`, `tensorCharPoly_eq_prod` (`TatePoles/TensorEuler.lean`): Euler factor of `g ⊗ g` from trace and
  determinant. `psiGauss_intCast_of_odd`, `odd_norm_of_gaussSign_ne_zero`, `psiGauss_mul_star`
  (`HeckeCharacters/GaussianPsi.lean`). `tensorCharPoly_of_gaussSign_ne_zero`, `tensorCharPoly_of_odd` (`TatePoles/FermatQuartic.lean`).
  `fermat_tensor_euler.py`: the T⊗T Euler-factor identity, p < 2000.
- `fermat_quartic_table.py`: `rank_mod` (exact rank mod 2⁶¹ − 1), `averaged_products(H)` (Galois-rational
  products of curves on X × X), Lefschetz traces of an automorphism on T from a curve permutation; the
  table 109 / 212 / 404.
- `Wedge.antisym`, `coords`, `pf`, `pfPair`, `act`, `wedge2`, `act_eq`, `act_mul`, `pf_act`, `J4`, `omega`,
  `IsSp`, `mul_J4_mul_transpose`, `act_omega`, `det_eq_one_of_isSp`, `pf_act_of_isSp`, `pfPair_act_of_isSp`,
  `pfPair_act_omega`, `perpBasis`, `neg_pf_perpBasis`, `eq_sum_perpBasis`, `linearIndependent_perpBasis`,
  `plucker`, `pf_plucker`, `pfPair_plucker_omega`, `neg_pf_re_plucker`, `neg_pf_im_plucker`,
  `pfPair_re_im_plucker`, `isSiegel_I` (`HodgeStructures/SymplecticOrthogonal.lean`).
- `heckeSeq`, `heckeSeq_sq_rec`, `rankinSelberg_local'`, `rankinSelberg_local` (`TatePoles/LocalRankinSelberg.lean`):
  the local Rankin–Selberg identity. `rankin_selberg_eta4.py`: local and global identities for η(4z)⁶.
- `fermat_quartic_ns.py`: exact `rank_and_basis`, `solve` over ℚ; Galois trace on a lattice spanned by
  permuted curves (trace of the permutation in a basis of the span) — reusable for any surface whose NS
  is spanned by Galois-permuted curves.

## Open problems / hard lemmas
- (stage 3) Bridge to TauCeti's idelic `HeckeCharacter K` (`Global/HeckeCharacter/`): construct the
  continuous idele-class character whose `idealCharacter` is `psiGauss` (needs the ideal → idele
  direction of the ray class correspondence for an infinite-order character). Not attempted; the
  generator-level `HeckeCharacterPID` is the classical definition for class number one.
- (stage 5) Inputs taken as theorems, not checked by the script: the Lefschetz fixed-point formula and
  e(C) = −4 for the plane quartic C; the absence of poles from NS⊗T (twists of the CM L-function, non-zero
  on the edge); that the pole order over F is the Haar mean of the Frobenius trace (Chebotarev / Tate's
  conjecture, which here the two computed sides confirm).
- (stage 4b) `L(ψ², 3) ≠ 0` (Hecke L-functions do not vanish on the edge of absolute convergence):
  statement only; needed for "order exactly 1" of the T⊗T pole, not for the Euler-factor identity.
- (stage 3) The identity `∑ psiCoeff n qⁿ = η(4z)⁶` is numeric only (n ≤ 8000). A Lean proof would need
  Jacobi's triple product or the modularity of the theta series of ψ.

## Library searches
- Stage 7 (25 Nov 2026). Mathlib and TauCeti: no Rankin–Selberg (grep `rankin`: only a "Rankin-style"
  ideal count in `EffectiveBounds/IdealCount` and citations of Zagier in a volume Rankin edited).
  `PowerSeries.coeff_mul_X_pow`, `coeff_mul_X_pow'`, `coeff_C_mul`, `coeff_X`. Sources: web search for the
  three papers above (Cambridge Core, Wikipedia/MathWorld for Rankin and Selberg; Wiley DOI
  10.1002/cpa.3160290618 for Shimura).
- Stage 6 (25 Nov 2026). Mathlib: `Matrix.J`, `symplecticGroup`, `symplecticGroup.transpose_mem`,
  `symplecticGroup.det_eq_one` (via localization), `mul_eq_one_comm`, `Matrix.PosDef.one`; no Pfaffian.
  TauCeti: `Matrix.det_fin_four` (used), `Determinant/Skew.lean` (det of skew matrices is a square; no
  Pfaffian), `Clifford/Spin` (`Spin₅ ≅ Sp₄` over a field when the even Clifford algebra splits, per S15).
  Our tree: `Siegel.IsSiegel`, `SiegelUpperHalfSpace`, `Siegel/Lagrangian.lean` (`frame Z`). CFSG, Stacks,
  Weil: not relevant.
- Stage 4b (25 Nov 2026). Mathlib/TauCeti: no characteristic polynomial of a Kronecker or tensor product
  (grep `charpoly.*kronecker`, `charpoly_tensorProduct`); the identity is proved directly on
  `Polynomial` by `ring`. `Zsqrtd.norm_eq_mul_conj`, `map_intCast`.
- Stage 4a (25 Nov 2026). Mathlib: `DirichletCharacter.LFunction_apply_one_ne_zero` (Nonvanishing.lean),
  `LFunctionTrivChar_residue_one` (residue `∏_{p∣N}(1 − p⁻¹)`), `differentiable_LFunction`,
  `riemannZeta_residue_one`, `ZMod.χ₈`, `ZMod.χ₈'`, `isQuadratic_χ₈`, `MulChar.IsQuadratic.comp`,
  `IsQuadratic.sq_eq_one`, `tendsto_finsetProd`; `meromorphicOrderAt` exists but was not used. TauCeti:
  no pole-counting lemma for products (grep `primeFactors`/`residue` in `LFunctions/`). CFSG, Stacks,
  Weil: not relevant.
- Stage 3 (25 Nov 2026). TauCeti: `Global/HeckeCharacter/` (idelic `HeckeCharacter K :=
  ContinuousMonoidHom (IdeleClassGroup) ℂˣ`, `idealCharacter`, `IsAlgebraic`, `infinityType`,
  `conductor` for finite order, `ofDirichletCharacter`); no construction from ideal data, no CM forms.
  Mathlib: no Hecke characters; `GaussianInt` (`toComplex`, `toComplex_star`, Euclidean domain),
  `Zsqrtd.norm_eq_one_iff'`, `Zsqrtd.norm_eq_mul_conj`, `Ideal.isCoprime_span_singleton_iff`,
  `Ideal.span_singleton_generator`, `ZMod.intCast_eq_intCast_iff_dvd_sub`. CFSG, Stacks, Weil: no
  Hecke characters by name (not re-searched since 16 Nov 2026).
- Stage 2c (25 Nov 2026). Mathlib: `ZLattice.comap` with instances `instIsZLatticeComap` and
  `DiscreteTopology` for a continuous linear equivalence, `ZLattice.comap_equiv`,
  `LinearEquiv.smulOfNeZero`, `LinearEquiv.toContinuousLinearEquiv`, `normAtPlace_smul`,
  `Complex.mul_cpow_ofReal_nonneg`. No scaling lemma for Epstein zeta in TauCeti or Mathlib.
- Stage 2b (25 Nov 2026). Mathlib: `mixedEmbedding.integerLattice` (instances `DiscreteTopology`,
  `IsZLattice`), `covolume_integerLattice` (`2^{−r₂}√|d_K|`), `mixedEmbedding.norm_eq_norm`,
  `Algebra.coe_norm_int`, `IsCyclotomicExtension.Rat.isTotallyComplex`, `IsTotallyComplex.finrank`,
  `card_eq_nrRealPlaces_add_nrComplexPlaces`; TauCeti: `mixedInner_self_eq_sum`. No link between
  `epsteinZeta` and `integerLattice` or Dedekind zeta in TauCeti (grep for `epsteinZeta`: only
  `Theta/Epstein.lean`). Our tree: `gaussCoord_bijective`, `norm_gaussCoord`, `tsum_sq_add_sq_rpow`
  (`Zeros/TwoSquares.lean`), `finrank_gaussian`, `discr_gaussian`, `dedekindZeta_gaussian`
  (`Zeros/IdealCount.lean`), `chiFour_ne_one` (`Zeros/CatalanDerivative.lean`). CFSG, Stacks, Weil:
  not relevant (no mixed-space lattices); not re-searched.
- Stage 2 (24 Nov 2026). Already in our own tree: rank 2 is done (S22(b), S27(a)):
  `Zeros/TwoSquares.lean` (`∑′(c² + d²)^{−s} = 4ζ(s)L(s, χ₄)`, real `s > 1`), `Zeros/IdealCount.lean`
  (`E*(i, s) = 4ζ_{ℚ(i)}(s)`), `Zeros/EisensteinFE.lean`, `Zeros/EisensteinValues.lean` (`E*(i, s)`
  continued, `= 4ζ(s)L(s, χ₄)` for all `s ≠ 1`, residue `π`). TauCeti (pin 83769e44):
  `LFunctions/Theta/Epstein.lean` (`epsteinZeta`, `radialMellin_eq_epsteinZeta`),
  `Theta/Inversion.lean` (`latticeTheta_inv`, Poisson on the mixed space), `Theta/Decay.lean`,
  `CanonicalEmbedding/PoissonSummation.lean` (`mixedDual`, biduality, `covolume_mixedDual`),
  `Theta/MellinKernel.lean` (Hecke's kernel over a unit domain; not needed here). No continuation or
  residue of `epsteinZeta` in TauCeti or Mathlib; Mathlib's `WeakFEPair`
  (`NumberTheory/LSeries/AbstractFuncEq.lean`) does the splitting. CFSG, Stacks, Weil: no Epstein zeta
  (searched the cloned trees by name on 16 Nov 2026 for S22; not re-searched).
