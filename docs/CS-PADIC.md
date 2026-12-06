# CS-PADIC: the `p`-adic side of `P`, and the non-torsion test at `p = 13`

Construction sheet, 2 Dec 2026. It continues `CS-DO-MATCHING.md` §4 ("the non-torsion class that is
still needed").

Scripts:
- `scripts/numerics/zeta12_P_gross_koblitz.py` (b950066)
- `scripts/numerics/zeta12_padic_branches.py`

Tags:
- `[exact]` means exact arithmetic, asserted.
- `[PARI]` means PARI L-values at 150 digits, with every L-function passing `lfuncheckfeq < −100`. A
  rational fit counts only if its denominator is below 10⁴⁰ and it agrees to 10⁻¹²⁰.
- `[Do]` means read in Do, arXiv:2610.28196, §6.6.
- `[rec]` means recalled, to be checked before public use.

## 0. Summary
1. **`P` is ordinary at every `p ≡ 1 (12)`, and its unit root is a product of Morita `Γ_p`-values at
   twelfths.**
   - This is Stickelberger plus Gross–Koblitz, applied to `ψ(𝔭) = α₁α₂α₉` with
     `α_u = −J(χ^u, χ^{2u})`.
   - It is the `p`-adic twin of the beta integrals `B(u/12, 2u/12)` at `∞`.
   - `[exact]`, mod `p⁸` at `p = 13, 37, 61, 73, 97, 109`. See §1.
2. **The non-torsion question reduces to two rational numbers.**
   - Do's Prop. 6.6.6 writes `(𝓛_p^g)²` for `T_λ` as `w ·` (Katz `ψ`-branch) `·` (Katz `χ`-branch).
   - Each branch is an integral Iwasawa function. Its values at `l = 3` (the balanced point, `P`)
     and at `l = p + 2 = 15` agree mod `p`.
   - At `l = 15`, both branches sit inside Katz's interpolation range. Their algebraic parts,
     normalised by the CM period, are
     - **`N_χ(15) = 1/2835 = 1/(3⁴·5·7)`**;
     - **`N_ψ(15) = 289/430080 = 17²/(2¹²·3·5·7)`**.
   - **Both are 13-adic units.** The Γ-factors are units, and no Euler factor at 13 is exceptional.
     `[PARI + exact]`, §2–§4.
3. **Hence, under §5 (Lemma 6.6.2(i) fails as stated, but the point value does not use it; the constant is a 13-unit), `𝓛_p^g(E₂₅₆, g₃, f₂)(2, 3, 3) ≠ 0` at `p = 13`.**
   - So the bottom class `ᶜz_χ` is non-torsion (BSV reciprocity, Do Thm 6.1.1).
   - So `dim Sel_BK(ℚ, V_P) = 1` (Do Thm 6.8.1 with Remark 6.8.2).
   - This is the upper bound that was missing.
   - We did not need Do's extra ring class twist (BHTY26): at `λ` itself the `ψ`-branch is already
     a unit.

## 1. Ordinarity and the unit root (Gross–Koblitz)
- **Setting.**
  - Take `p ≡ 1 (12)` and `𝔭 = (p, ζ − r)`.
  - `χ` is the 12th-power residue symbol at `𝔭`, and `ψ(𝔭) = α₁α₂α₉` with `α_u = −J(χ^u, χ^{2u})`
    (Weil; S68 `JacobiHecke`).
  - Embed by `ζ ↦ Teich(r)`.
- **Slopes.** The four conjugates `ψ(σ_s 𝔭)`, `s = 1, 5, 7, 11`, have valuations `(2, 0, 3, 1)`.
  - These are the infinity type `(m₁, m₅, m₇, m₁₁)`.
  - So Newton = Hodge, and `P` is ordinary at `p` (Stickelberger).
- **Gross–Koblitz.**
  - `α_u = (−p)^e Γ_p({−u/12}) Γ_p({−2u/12}) / Γ_p({−3u/12})`, with `e ∈ {0, 1}`.
  - Sign convention: `J = −(−p)^e ΓΓ/Γ`, so `α_u = −J` carries the `+` sign. This was fixed by the
    exact comparison: the ratio was `−1` at every factor before the correction.
- **Unit root.** `u_p(P) = ∏_{u ∈ {5,10,9}} Γ_p({−u/12})Γ_p({−2u/12})/Γ_p({−3u/12})`.
  - The same triples `(u, 2u, 3u)` give the beta integrals at `∞`, and the `₃F₂/(B·B)` of S68's
    harmonic volume.
  - Coleman's and Ogus's `p`-adic Chowla–Selberg puts the two side by side `[rec]`. See
    `STRUCTURES.md` 1.13.

## 2. The two branches along the Hida family
- **The family.** `g_l = θ_{νψ̄_E^{l−1}λ}` has weight `l`, with `g₃` the form of `T_λ`.
- **The two branches.** `g_l ⊗ E₂₅₆` splits into two pieces, using `λ^c = λ⁻¹` (ring class):
  - **`χ`-branch:** `χ_l = (νψ̄_E^{l−2})~Φ̃₂`, of weight `l`. `λ` cancels.
  - **`ψ`-branch:** `ψ_l = (νψ̄_E^{l}λ²)~Φ̃₂`, of weight `l + 2`.
- **Do's transcendental parts** `[Do (6.28), (6.29)]`, with `(k₁′, k₁) = (2, l)`:
  - `χ`: `π^{l−3}(Ω_p/Ω_∞)^{2l−4}`;
  - `ψ`: `π^{l−1}(Ω_p/Ω_∞)^{2l}`.
- **Katz types at `l = 15`.** Matching the types with `kΣ + κ(1−c)` gives `k = 1` on both branches:
  - `χ`: `κ = (5, 7)`, Γ-factor `Γ(6)Γ(8)`;
  - `ψ`: `κ = (6, 8)`, Γ-factor `Γ(7)Γ(9)`.
  - All arguments are `< 13`, so the Γ-factors are units.
- **Why `l = 15`.** `l = 3 + (p − 1)` is the first classical point congruent to the balanced point
  mod `p − 1`. There `(1+p)^{l−3} − 1` has valuation 1, so the Iwasawa functions agree mod `p` at
  `l = 3` and `l = 15`.
- **Signs.** Both `χ₁₅` and `ψ₁₅` have root number `+1` `[PARI]` (STRUCTURES 1.12 for `χ`).

## 3. Algebraic parts: Shimura's Rankin–Selberg normalisation
- **Rankin–Selberg form.** Each branch is a Rankin–Selberg `L`-function `L(θ_φ ⊗ f₂)`:
  - `φ = νψ̄_E^n` on `ℚ(i)`, with `n = l − 2` for `χ` and `n = l` (times `λ²`) for `ψ`;
  - `θ_φ` dominant.
- **Shimura's normalisation.** Divide by `⟨θ_φ, θ_φ⟩`, i.e. by `A(n) := L(φ^{1−c}, 1)`. That is the
  unitary anticyclotomic character, of conductor `(3)` and infinity type `2n`. Note `λ^{2(1−c)} = 1`.
- **Rational ratios** `[PARI]`:

| `l` | `L(χ_l,½)/A(l−2)` | `L(ψ_l,½)/A(l)` |
|---|---|---|
| 7 | `5` | `21/160` |
| 11 | `168/67` | `101871/165632` |
| 15 | `3861/32359` | `271146447/1118285824` |
| 27 | `58715297625600/124711726994551` | `2541530275052581554651/11650249698237193650176` |

- **The adjoint chain.**
  - `A(n+2)/A(n) ∈ ℚ · (ϖ²/π)²` for every step computed, with `ϖ = Γ(¼)²/(2√(2π))`.
  - So `A(n) = κ·(ϖ²/π)^n·H(n)`, with `H` rational, `H(5) = 1`, and `κ` one fixed constant.
  - **Calibration without `ν`:** `L((ψ̄_E/ψ_E)⁵, 1) = ϖ¹⁰/(120π⁴)` exactly.
  - The conductor-3 twist `ν^{1−c}` carries the fixed algebraic factor in `κ`, made of a Gauss sum
    and a quartic-twist period. This is why the direct period search on `L(χ_l)` failed.
- **Normalised values** `N_χ(l) = r_χ(l)H(l−2)` and `N_ψ(l) = r_ψ(l)H(l)`. The large primes of the
  Rankin–Selberg ratios (67, 647, 32359, 41·6659, …) cancel exactly against `H`:

| `l` | `N_χ(l)` | `N_ψ(l)` |
|---|---|---|
| 7 | `5` | `5/32` |
| 11 | `8/27` | `49/2304` |
| 15 | `1/2835` | `289/430080` |
| 27 | `512/4701776625` (one 13 in the denominator) | `35081541943/1314846187978752000` (one 13 in the denominator) |

- **Observation: square numerators (both branches)** `[PARI]`. In every normalised value computed,
  each numerator prime larger than `l` occurs to an even power:

| `l` | `N_χ(l)` | `N_ψ(l)` |
|---|---|---|
| 19 | `2²/(3⁷·5)` | `53²·67²/(2¹⁶·3⁷·5²·7²)` |
| 23 | `11·17²/(3¹¹·5²·7²)` | `13²·31²·67²/(2¹⁹·3⁸·5³·7²·11)` |
| 27 | `2⁹/(3¹⁰·5³·7²·13)` | `7·70793²/(2²²·3¹³·5³·11²·13)` |
| 31 | `39937²/(3¹⁶·5⁴·7³·11²·13²)` | `947²·121787²/(2²⁷·3¹⁶·5⁴·7²·11²·13²)` |

  - The denominators are `l`-smooth, which is factorial type. That is the shape of Waldspurger's
    formula: a central value is a square (a toric period or theta coefficient) times local factors.
    Each branch is the central value of a self-dual character.
  - The square roots (`17`, `70793`, `53·67`, `39937`, `947·121787`, …) are a candidate integer
    sequence, not yet identified.
  - At `l = 31`, `Γ_Σ = Γ(14)Γ(16)` contains `13²`, which cancels the `13⁻²`. That is again what
    integrality requires.
- **Katz's value differs from `N·Γ_Σ` by one constant.**
  - `𝓛_Katz(l) = C · N(l) · Γ_Σ(l) · E_p(l) · (Ω_p/Ω_∞)^{period power}`.
  - `C` is independent of `l`. It is `κ/π`, up to the 2- and 3-local constants of Thm 6.6.4.

## 4. Euler factors at 13 and the Kummer check
- **Euler factors** `[exact, ℚ(ζ₂₄)]`. 13 has four primes of residue degree 2 in `ℚ(ζ₂₄)`.
  - The valuations of `χ₁₅(𝔓)` at them are `{0, 2, 13, 15}`; those of `ψ₁₅(𝔓)` are
    `{0, 2, 15, 17}`.
  - The central shifts are `(l+1)/2 = 8` and `(l+3)/2 = 9`.
  - No input to an Euler term is a unit, so every term is `1 + O(13)`: nothing is exceptional.
  - Aside: `χ₁₅(𝔓)/13²` and `/13¹³` are `≡ 1` mod the prime. At `l = 3` the shift is 2, so the
    balanced point has a mod-`p` trivial Euler zero. It is not interpolated there and plays no role.
- **Kummer check, `l = 15` against `l = 27`.**
  - At `l = 27`, `Γ_Σ = Γ(12)Γ(14)` (resp. `Γ(13)Γ(15)`) carries one 13.
  - `N(27)` carries exactly one 13 in its denominator on **both** branches. So `v₁₃(N·Γ_Σ) = 0` at
    both points, as an integral Iwasawa function requires.
  - The ratio `(N Γ_Σ)(27)/(N Γ_Σ)(15) ≡ 10 (mod 13)` on **both** branches. This is one common
    period factor, as `(Ω_p/Ω_∞)^{24}` predicts, since both branches step by 24 in period power.
  - Observation: `10 ≡ 6²`, with `6 ≡ 3 − 2i mod (3 + 2i)` the unit-root residue of `E_i` at 13. Not
    explained yet.

## 5. What the conclusion rests on (updated 2 Dec 2026, evening)

### 5.1 Lemma 6.6.2(i): it fails as stated, and the point value does not need it
- **The data** `[PARI]`.
  - The g-family character is `ξ₁ = νψ̄_E^{l−1}λ`.
  - Its anticyclotomic part `ξ₁^{1−c}` has conductor `(12)`, of norm 144, at `l = 3` and at
    `l = 15`.
  - `λ² = λ^{1−c}` brings in the ramified prime 2, and `ν^{1−c}` brings in the inert prime 3. Neither
    is split, so **(i) fails at both 2 and 3**.
- **What the lemma is for.**
  - It makes the congruence-ideal generator `η_g` of the CM family equal to the Katz adjoint
    `p`-adic `L`-function `L_adj`, up to a unit (ACR25a Prop. 4.6, after Hida–Tilouine). This is
    Do's (6.25).
  - Prop. 6.6.6 uses it only to absorb `(η_g/L_adj)²` into the unit `w`.
- **Our reading: the point value does not need it.**
  1. Without the lemma, comparing interpolation formulae on the Zariski-dense set `k₁ ≥ k₂ + k₁′`
     still gives an identity in `Frac Λ`:
     `(𝓛_p^g)² = w · (η_g/L_adj)² · L_ψ-branch · L_χ-branch`.
  2. At `l = 3`, `η_g(3) ≠ 0`. It is the congruence number of the classical form `g₃`, and Hida's
     Hecke algebra is reduced at classical points.
  3. Also at `l = 3`, `L_adj(3)` is finite and non-zero. `k₁ = 3 ≥ 2` is inside its interpolation
     range [Do, after (6.23)]. There it is a non-zero multiple of `L(ξ₁^{c−1}Ψ^{1−c}, 1)`, and a
     non-trivial unitary Hecke `L`-function does not vanish at `s = 1`. Its Euler factors at `p` have
     the form `1 − x` with `v(x) ≠ 0`.
  4. So `𝓛_p^g(2, 3, 3) ≠ 0` exactly when both branch values at `l = 3` are non-zero. That is what the
     congruence with `l = 15` gives.
- **What the lemma is still needed for.** The integral statements: `w` and `𝓛_p^g` up to units, and
  Do's §6.7 main conjecture. These are not needed for `dim Sel_BK = 1`.
- **Checked against Do §5.1 and §6.1** `[Do]`.
  - `C(g)` is principal, generated by a non-zero `η_g`, as soon as `ρ̄_g` is absolutely irreducible
    and `p`-distinguished [Hid88, Wil95].
  - Thm 5.3.1 and the reciprocity Thm 6.1.1 (BSV22) only "fix a generator `η_g`".
  - Lemma 6.6.2 only identifies that generator with Katz's `L_adj`.
  - For `g₃`, `ρ̄_g = Ind ξ̄₁` is irreducible: `ξ̄₁^{1−c}` is ramified at 3, of order dividing 8,
    which is prime to 13. It is `p`-distinguished by 6.2(5).
  - So everything used at the point `(2, 3, 3)` is available without Lemma 6.6.2(i).

### 5.2 The constant `C` is a 13-adic unit
- **The fixed constant of the adjoint chain:**
  `A(5)·π⁴/ϖ¹⁰ = √2 / (405 · 3^{1/4})`.
  - Its four Galois conjugates under `ν ↦ ν^j` agree. Its fourth power fits `4/(3¹⁷·5⁴)` exactly
    `[PARI]`.
  - The `3^{1/4}` is the quartic-twist period of the conductor-3 part. It is why the first period
    searches failed.
  - So `κ/π`, the `l`-independent factor between `N·Γ_Σ` and Katz's value, involves only 2, 3 and 5.
- **The constants of Thm 6.6.4** involve only 2 and 3: `|D_{K₃}| = 12`, `Im ϑ`, the unit index
  `[O_{K₀}^× : O_{K₃}^×]`, and `Ω_∞/ϖ` for `y² = x³ − x`. That curve has good reduction at 13, so the
  Néron and real periods differ by 2-power factors.
- **Branch conductors are the same at `l = 3` and `l = 15`:** `20736` (χ) and `331776` (ψ). So
  Katz's imprimitive `L^{𝔠₀}` equals the primitive `L` at every weight. No bad-prime Euler factor
  varies with `l`.

### 5.3 Still assumed
1. **Integrality of the Katz measures**, which gives the congruence `l = 3 ≡ l = 15`. Thm 6.6.4 places
   them in `O⟦Z(𝔠₀)⟧ ⊗ Ẑ_p^{ur}`.
2. **Numerics.** The rational fits are PARI evaluations at 150 digits, not proofs.
   - The Euler, conductor and Gross–Koblitz parts are exact.
   - A proof of the ratios would be Shimura's Rankin–Selberg method with Damerell's formula.
3. **`η_g(3) ≠ 0`** (§5.1 step 2). This is standard for Hida families, but we have not computed it for
   `g₃`.

## 6. Classical links and what is ours
- **Classical.**
  - Stickelberger; Gross–Koblitz (1979).
  - Shimura's algebraicity of Rankin–Selberg values; Damerell; Hida's adjoint formula
    `[Do, HT93 Thm 7.1]`.
  - Katz's measure; Kummer congruences.
  - Do's factorisation (Prop. 6.6.6) and reciprocity (Thm 6.1.1, after BSV).
- **Ours (links named).**
  - The test point `l = p + 2` used as a mod-`p` proxy for the balanced point.
  - The exact rational normalisations above, and the cancellation that makes `N_χ(15)` tiny.
  - The common `≡ 10` ratio across the branches.
  - The observation that `λ` already makes the `ψ`-branch a unit.
- **Could parallel.**
  - At `l = 3`, the `χ`-branch is `P` itself, outside the range. A Bertolini–Darmon–Prasanna-type
    formula would express it as a `p`-adic Abel–Jacobi image squared `[rec]`. That is the `p`-adic
    shadow of the `C₁₂` cycle (S68 C3).

## 7. Next
- Write `C` out and check it is a unit (item 5.2). Try Lemma 6.6.2(i) at the ramified prime 2
  (item 5.1).
- Repeat at `p = 37` (`l = 39`). This is heavier; the Gross–Koblitz part is already done there.
- Identify the square roots in §3 (Waldspurger: a toric period or theta coefficient), and look for a
  closed form for `N_χ(l)` and `N_ψ(l)` (Hurwitz-type numbers of `ℚ(i)` against `f₂`).

## 8. The square roots: what they should be (2 Dec 2026, evening)
- **The shape** (§3). Each `N(l)` is an `l`-smooth rational times a square. By Waldspurger, the square
  root is a **toric period**. The `χ`-branch `L(θ_φ ⊗ f₂)` can be read with either torus.
  - **(a) Torus `ℚ(i)`, form `f₂ = η(2z)³η(6z)³`.** The character `φ` is dominant, so this is the
    Bertolini–Darmon–Prasanna regime. The candidate square root is
    `Σ_{A ∈ Pic(O_c)} φ⁻¹(A) · (δ^{(l−5)/2} f₂)(A) / Ω_i^{l−2}`: Maass–Shimura derivatives of `f₂` at
    CM points of `ℚ(i)`.
    - `j = (l−5)/2` is an integer for odd `l`.
    - The order is probably `ℤ[12i]` (`h = 8`), since 3 is inert and `ν` has 3 in its conductor.
    - The factorial-type (`l`-smooth) denominators are what `δ^j` produces.
  - **(b) Torus `ℚ(ρ)`, form `θ_φ`.** The form is dominant, so the setting is a definite quaternion
    algebra. `B = (−1, −3)_ℚ`, ramified at `{3, ∞}` with class number 1, contains both `ℤ[i]` and
    `ℤ[ρ]` (`√−3 = (3/2)i + (1/2)j`, at 30° to `i`). The square root would be a finite
    harmonic-polynomial sum.
- **Test so far** (negative). No single Legendre or Gegenbauer value, up to degree `l + 5` with
  `α ≤ 11/2` at nine candidate angles, has large-prime part equal to `39937`, `70793`,
  `947·121787`, `53·67`, `17` or `13·31·67`. So the period is a genuinely weighted sum, as in both
  (a) and (b).
- **Classical frame.** Rodriguez-Villegas–Zagier (1993) and Rodriguez-Villegas (1991), "square
  roots of central values of Hecke `L`-series", give integer square-root sequences by recursions
  for `ℚ(√−7)`. Ours would be the Rankin–Selberg analogue over `ℚ(ζ₁₂)` `[rec]`.
- **Next.** Compute (a) exactly. Nearly holomorphic values at CM points divided by `Ω_i^{weight}` are
  algebraic (Shimura), so the sum can be done in exact arithmetic through Ramanujan's `E₂, E₄, E₆`
  at `i`.

## 8a. The square roots computed: a CM-point sum (2 Dec 2026, night)
Reading (a) of §8 holds. Script `scripts/numerics/zeta12_cm_square_roots.py` asserts all of this
(mpmath at 90 digits, `f₂` to 9000 terms, rational fits to `10⁻⁴⁵` or better).
- **The sum.** Put `n = l − 2`, `j = (l − 5)/2` and `φ = νψ̄_E^n` on `ℚ(i)`. Then
  `S(l) = Σ_{[𝔞] ∈ Pic(ℤ[6i])} φ(𝔞) N(𝔞)^{−n} · F(𝔞^{−1}L₀, P₀)`, where
  - `L₀ = ℤ + (i/6)ℤ` and `P₀ = 1/12` give a CM point of conductor 6 on `X₁(12)`;
  - `F(L, P) = w₂^{−n} · (δ^j f₂)(w₁/w₂)`, with `(w₁, w₂)` a basis of `L` and `w₂/12 ≡ P mod L`;
  - `δ` is the Maass–Shimura operator and `f₂ = η(2z)³η(6z)³`.
  The class number is 4: the classes are those of `(5, ±4, 8)`, `(4, 0, 9)` and `(1, 0, 36)`, with
  representatives of norm prime to 6. The order is `ℤ[6i]`, not the `ℤ[12i]` guessed in §8. Each term
  is a class function (three representatives per class agree), but only with the weight
  `φ(𝔞)/N(𝔞)^n` unconjugated.
- **Waldspurger, checked.** `L(χ_l, ½) = c_l · π^{l−1} · |S(l)|²` with `c_l` an `l`-smooth rational:

  | `l` | 7 | 11 | 15 | 19 | 23 | 27 |
  |---|---|---|---|---|---|---|
  | `c_l` | `2³/3⁷` | `2⁴/(3¹²·5)` | `2⁵/(3¹⁷5²7)` | `2⁵/(3²⁴5²7²)` | `2⁵/(3³⁰5³7²11)` | `2⁶/(3³⁵5⁴7²11²13)` |

  The script asserts `l = 7` and `15`. The rest were fitted against the PARI values in the scratch run.
- **Sign.** `S(l) = 0` (below `10⁻⁵⁵`) for every `l ≡ 1 (mod 4)`, `l = 9, …, 45`. These are exactly
  the weights where §1.12 of STRUCTURES gives root number `−1`.
- **The square roots on their own.** Without any `L`-value, `Q(l) = |S(l)|²(π/ϖ)^{2l−4}·405·3^{1/4}/√2`
  is rational for `l ≡ 3 (mod 4)` up to 47. Here `ϖ = Γ(¼)²/(2√(2π))` is the lemniscate period of
  `ℚ(i)`, and `√2·3^{−1/4}/405` is the constant `κ/π` of §3. Each `Q(l)` is `5 · 2^a 3^b · A(l)²`:

  | `l` | 7 | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 | 43 | 47 |
  |---|---|---|---|---|---|---|---|---|---|---|---|
  | `A(l)` | 1 | 1 | 1 | 7 | 11·17 | 11 | 39937 | 7·23·1597 | 191·433 | 7·19·67·179·653 | 7·11·23·93539221 |

  `39937` is the large prime already seen in `N_χ(31)` (§3).
- **Classical link.** These are Bertolini–Darmon–Prasanna's toric periods, which Waldspurger's
  formula expresses as Shimura's nearly holomorphic CM values. The integer sequence `A(l)` is the
  Rankin–Selberg analogue of Rodriguez-Villegas–Zagier's square roots for `ℚ(√−7)`.
- **What is new here.** The match of `|S(l)|` with the `χ`-branch values `N_χ(l)` of `T_λ`, and the
  integer sequence `A(l)` over `ℚ(ζ₁₂)`.
- **Next (the rationals side).** Make `S(l)` exact. By Shimura, `(δ^j f₂)(τ)/Ω^{l−2}` at these CM
  points lies in an abelian extension, and it can be computed from `E₂*, E₄, E₆` and `η` at `6i`
  and its translates (Chowla–Selberg; Ramanujan's derivative system). That turns `A(l)` into a
  recursion over `ℚ`, as in Rodriguez-Villegas–Zagier, and makes it a Lean target.
- **The frame count beside it.** The trivial-character analogue at the maximal order `ℤ[i]` is the
  hyperbolic lattice count of `SL₂(ℤ)` around `i`. Its spectral expansion has weights `|u_j(i)|²`,
  which Waldspurger also reads as toric periods. Its arithmetic side is the square-frame count, now
  in Lean (`TauTrack/Hub/FrameCount.lean`, `card_framesSL`): `16·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n+4)` matrices
  for even `n`. See STRUCTURES 1.17.

## 8b. The square roots in exact arithmetic (2 Dec 2026, night)
Script `scripts/numerics/zeta12_cm_exact.py` (13 s). It replaces the 90-digit sum of §8a by polynomial
arithmetic over `ℚ`.
- **Coordinates on `X₀(12)`.** Two eta quotients do all the work:
  - `θ₁ = η(2z)η(12z)⁶/(η(4z)²η(6z)³)` has weight 1 and character `χ₋₃`, with a double zero at `∞` and
    no other zeros;
  - `t = η(4z)⁴η(6z)²/(η(2z)²η(12z)⁴)` is a Hauptmodul with its pole at `∞`.

  So every form of weight `w` is `θ₁^w P(t)` with `P` a polynomial. The script asserts, from
  `q`-expansions:
  - `f₂ = θ₁³·t(t²−1)(t²−9)`;
  - **`D t = −f₂/θ₁`**: the derivative of the Hauptmodul is our form;
  - `(D − E₂/12)θ₁ = θ₁³B(t)` and `E₄ = θ₁⁴C(t)`, with `B` and `C` explicit polynomials.
- **Derivatives as a recursion.** Zagier's modified derivatives `f_[r] = θ₁^{3+2r}P_r(t)` satisfy
  `P_{r+1} = (3+2r)B P_r − P₀P_r′ − r(r+2)/144·C P_{r−1}`. With `E₂*` they give `δ^j f₂`. The script
  checks this against `q`-series at `i/6` to 10⁻¹⁰⁰; it also matched §8a at all four points to 10⁻⁶⁵.
- **The CM orbit** (asserted at 400 digits):
  - the four values `t(τ_𝔞)` are the roots of **`t⁴ − 6t² − 24t − 3`** (a `D₄` field of discriminant
    `−2⁶3³`);
  - `E₂*/θ₁² = −24(1 + 5t + 3t² + t³)`;
  - the period factor `u = θ₁π/(w₂ψ_E(𝔞)ϖ)` satisfies **`u² = 1/(16t)`**.

  So `S(l)(π/ϖ)^{l−2} = Π(X_l)`. Here `X_l = (16t)^{−(l−3)/2}R_{(l−5)/2}(t)` lies in `ℚ[t]/(t⁴−6t²−24t−3)`,
  and `Π(g) = Σ_𝔞 ζ₂₄^{ν(𝔞)}u_𝔞 g(t_𝔞)` is a fixed linear functional.
- **The theorem-shaped facts** (exact over `ℚ`, `l = 7, …, 231`):
  - **`X_l = κ_l·(t² + 2t − 3)` for `l ≡ 3 (4)`** and **`X_l = κ_l·(t² − 6t − 3)` for `l ≡ 1 (4)`**, with
    `κ_l ∈ ℚ`.
  - `Π(t² − 6t − 3) = 0`. This is where the sign `−1` zeros come from.
  - `|Π(t² + 2t − 3)|² = 24√2/3^{1/4}` (numerical).
  - **`L(χ_l, ½) = c_l · π^{l−1} · (ϖ/π)^{2l−4} · (24√2/3^{1/4}) · κ_l²`**, and `Q(l) = 9720κ_l²` matches every
    value in §8a.
  - `κ_l = ±2^a3^b A(l)`, with A(l) = 1, 1, 1, 7, 187, 11, 39937, 257117, 82703, 1041580057, …
- **Why a line** `[rec]`. The only Möbius map preserving the four roots is `t ↦ (3 − t)/(1 + t)`. This is
  the Atkin–Lehner involution `W₄` on `t`, checked numerically. It pairs the four CM points, and its
  fixed points `1` and `−3` are the roots of `t² + 2t − 3`. A proof of the line for every `l` would go
  through `W₄` and Shimura reciprocity; it is not done here.
- **Primes.** 13, 29 and 37 never divide `A(l)` for `l ≤ 231`. Primes `≡ 3 (4)` (7, 11, 19, 23, 31) divide
  it periodically. 17 also does, but 17 sits in the normalisation of this sum.
  `13 ∤ A(l)` is the CM-side picture of §2's unit Katz branch at `p = 13`. Note that 89 and 109
  (`≡ 1 (4)`) do divide some `A(l)`.
- **Classical link.** The method of Rodriguez-Villegas–Zagier: Taylor coefficients at a CM point from
  the differential equation of a Hauptmodul. Zagier's "1-2-3", §5, for the `f_[r]` recursion.
- **What is ours.** The level-12 coordinates, the orbit polynomial, `u² = 1/(16t)`, the line
  structure, and the sequence `A(l)` for `ℚ(ζ₁₂)`.
- **Lean target.** The recursion and the statement "`X_l` lies on the line, for `l ≤ L`" are finite
  polynomial identities over `ℚ`, so `decide`/`norm_num` can check them in principle. The real target
  is the identity for all `l`, through `W₄`.
