# Key fact: eta quotients form a graded monoid (1 Dec 2026)

Lean: `tau-track/TauTrack/PsiRankinSelberg/EtaCharMul.lean`. Source of the question: the June re-check
(an unpublished working note) and DICTIONARY §15. The author flagged it as a key fact
that may give cleaner identities across our eta-quotient work.

## The statement

Fix a level `N`. An exponent vector is `r : {δ ∣ N} → ℤ`, and `η^r(z) = ∏ η(δz)^{r_δ}`.

1. **Exponents add**: `η^{r+s} = η^r · η^s` (`etaQuotient_add`).
2. **Weight and Newman's congruences add**: `Σ r_δ = 2k`, `Σ δ r_δ ≡ 0`, `Σ (N/δ) r_δ ≡ 0 (mod 24)`
   are additive conditions (`admissible_add`). So the vectors satisfying them form a **sublattice**
   `L₂₄ ⊂ ℤ^{d(N)}` (plus the parity of the weight).
3. **Cusp orders add**: Ligozat's order at each cusp `1/c`, `c ∣ N`, is a linear form in `r`
   (`etaQuotientOrder_add`). Holomorphy at the cusps is `ord_c(r) ≥ 0` for every `c`: a **rational
   polyhedral cone** `C`. Cuspidality is the interior.
4. **Characters multiply**: `χ_{r+s} = χ_r χ_s` (`etaQuotientChar_add`), and
   `M_k(χ) · M_l(ψ) ⊆ M_{k+l}(χψ)` (`mul_mem_functionCharSpace`).

Together: **`r ↦ η^r` is a homomorphism of graded monoids** from `L₂₄ ∩ C` to the ring
`⊕_{k,χ} M_k(Γ₁(N), χ)`, graded by weight and character (`etaQuotientModularForm_add`). The
trivial-character vectors are the kernel of `r ↦ χ_r`, a homomorphism to a finite group, so they
form a submonoid of finite index: the eta quotients on `Γ₀(N)` itself.

Classical: Newman (1957, 1959), Gordon–Hughes (1993), Ligozat (1975) for the criterion (Ono,
*Web of Modularity*, Thm 1.64–1.65). **Finite generation** follows from Gordan's lemma, since
`L₂₄ ∩ C` is the set of lattice points of a rational polyhedral cone. Its irreducible elements (the
Hilbert basis) are finite in number. Bhattacharya proved the corresponding finiteness for
irreducible holomorphic eta quotients of a given level ([Ramanujan J. 2019, arXiv:1602.02814](https://arxiv.org/abs/1602.02814));
Zagier conjectured the analogue for a given weight ([arXiv:1602.02825](https://arxiv.org/abs/1602.02825)).
Rouse–Webb (2015) studied when eta quotients span `M_k(Γ₀(N))`; Martin (1996) listed the
multiplicative ones; Mason (1985) the `M₂₄` cycle-shape eta products.

**One subtlety.** The monoid is not saturated in `ℤ^{d(N)}`. `η(2z)³η(6z)³ = (η(2z)η(6z))³`, but
`η(2z)η(6z)` is not admissible (`Σ δr_δ = 8`). The character is defined on `L₂₄` only, and the
factorisation of a form as an eta quotient need not pass through admissible factors.

## The compact form: one Dirichlet polynomial (1 Dec 2026)

Lean `tau-track/TauTrack/PsiRankinSelberg/EtaDirichlet.lean`; exact checks `scripts/numerics/s69_eta_dirichlet.py`.

To an exponent vector attach `P_r(s) = Σ_{δ|N} r_δ δ^{−s}` (`etaPoly`). Then `r ↦ P_r` is additive
(`etaPoly_add`), so the graded monoid sits inside the Dirichlet polynomials, and:

| datum | read off `P_r` | Lean |
|---|---|---|
| weight `2k` | `P_r(0)` | `etaPoly_zero` |
| order at `∞` | `P_r(−1)/24` | `etaQuotientOrder_zero_eq` |
| order at `0` | `P_r(1)/24`; Newman: `24 ∣ N·P_r(1)` | `etaQuotientOrder_one_eq`, `natCast_mul_etaPoly_one` |
| order at `1/c` | twisted `Σ gcd(δ,c)² r_δ δ^{−s}` at `s = 1` | `etaQuotientOrder_eq_twist` |
| character | `∏ δ^{r_δ} = exp(−P_r′(0))` | `log_prod_eq` |
| Fricke `W_N` | `P_{r(N/·)}(s) = N^{−s}P_r(−s)` | `etaPoly_fricke` |

**Why it is the Mellin shadow.** The `q`-coefficients of `log η^r` are
`−Σ_{δ|n} r_δ σ_{−1}(n/δ)`, so the Dirichlet series of `log η^r` is `−P_r(s)ζ(s)ζ(s+1)` (checked
exactly to `n = 60` on Δ, 11a, `f₂`, `η(4z)⁶`, `η(3z)⁸`, 27a and the two blocks of `f₁`). The `24` is
`1/(ζ(−1)ζ(0))`. Every eta-product newform in the table has orders `1` at both `∞` and `0`.

The three points are not a triangle: they are a segment `{−1, 0, 1}` with the reflection
`s ↦ −s` (Fricke), which swaps the two cusps and fixes the weight.

**As an anchor.** The eta quotient carries weight, level, character, cusp orders, Fricke, and the
Γ₀(N) submonoid, and its Mellin shadow is built from ζ. It does not carry Hecke eigen-ness: products
of eigenforms are rarely eigenforms (Martin lists the finitely many multiplicative eta quotients),
so Hecke theory, CM and theta series sit as a second layer on top of it.
