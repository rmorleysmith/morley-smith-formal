# Ribet's lemma by lattice walks, and two Eisenstein congruences of weight four

This account collects the Lean files of `tau-track/TauTrack/LatticeWalks/` and
`tau-track/TauTrack/EisensteinCongruences/` (4–5 Dec 2026). They are the first two steps of the Galois
strand whose third step, from a non-split lattice to a Selmer class, is `docs/S74-GALOIS-SELMER.md`
(`GaloisSelmer/`):

1. **From an `L`-value to a congruence.** The newforms 11.4.a.a and 5.4.a.a are congruent to the
   Eisenstein series `E₄` modulo a prime above 61 and modulo 13 (§1–§2), and on the Galois side the
   residual representation has semisimplification `1 ⊕ χ̄³` (§3).
2. **Ribet's lemma by walking lattices** (§4–§12). Starting from any stable lattice, a walk through
   neighbouring lattices ends at one whose reduction is a non-split extension. The walk is given for
   `GL₂` without Ribet's hypothesis of distinct characters (§4), for the Siegel and Klingen parabolics
   of `GSp(4)` (§5–§6), for any isotropic subspace of a symplectic form (§7–§8), in every residue
   characteristic (§9–§10), and for the 2-torsion of `E_ρ : y² + y = x³` (§12).

Every file uses the standard axioms only. Classical sources are credited where they are used: Ribet
(Invent. Math. 34, 1976), Bellaïche, Sudarshan (arXiv:2610.19434), Dummigan–Fretwell (J. Number Theory
143, 2014), Dummigan–Pacetti–Rama–Tornaría (arXiv:2112.03797), Swinnerton-Dyer (LNM 350, 1973).
The sections below were written as the work was done, and keep its dates.

## 1. 11.4.a.a, the prime 61, and its genus-two home (4 Dec 2026)

Lean, standard axioms, no sorry (outline in `docs/PROOF-OUTLINES.md`, "`11.4.a.a ≡ E₄` modulo the prime `(61, √3 − 8)`"; numerics
`scripts/numerics/s73_eleven_four_mod61.py`, integer asserts to `n = 400`). Notation:
`g = η(z)²η(11z)²`, `E₂* = E₂(z) − 11E₂(11z)`, all on `Γ₀(11)`.
- `EisensteinCongruences/ElevenFourCongruence.lean`. `weight4_identity`:
  **`61·E₂*² = 50·E₄(z) + 6050·E₄(11z) + 8064·g² − 1728·g·E₂*`**, by Sturm's bound (`q⁰…q⁴`).
  `ten_dvd`: `h = (6g² − gE₂*)/10` has integer coefficients, and the step modulo 5 is the
  weight-2 congruence `a_n(g) ≡ σ*(n) (mod 5)` of 11a (`ElevenFive`). `congruence61`:
  **`h(n) + 8G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)`** for all `n ≥ 1`, where `G₂(n)` are the coefficients
  of `g²`. `fPlus_low`: `f = h + √3·g² = q + (1 + √3)q² + (−1 − 4√3)q³ + (−4 + 2√3)q⁴ + ⋯`, with
  `a₁₁ = −11`, as LMFDB 11.4.a.a.
- `EisensteinCongruences/ElevenFourEigen.lean`. `cuspForm_span`: **`S₄(Γ₀(11)) = ℂg² + ℂgE₂*`**, by dividing a
  weight-4 cusp form by `g` (no zeros in `ℍ`, one step of vanishing at each cusp: the
  `EtaQuotients/PairEigenform.lean` argument with weights `4 − 2`) into `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg`. `hk`, `coeff_hk`,
  `hk_comm`: the Hecke operators on `S₄(Γ₀(11))` (TauCeti), their coefficient formula with `d³`, and
  commutativity (TauCeti's Atkin–Lehner anti-involution). `hk_two_fS`: `T₂f_s = (1 + s)f_s` for
  `f_s = (6/10 + s)g² − (1/10)gE₂*`, `s² = 3`, by Sturm. `hk_fS`: **`Tₙf_s = a_n(f_s)f_s` for every
  `n ≥ 1`**: `Tₙf_s` lies in the `(1 + s)`-eigenspace of `T₂`, which is the line `ℂf_s`.
  Headline `eleven_four_eisenstein_61`: **the newform `f = f_{√3}` (11.4.a.a) has
  `a_n(f) = h(n) + √3·G₂(n)` and reduces, under `ℤ[√3] → 𝔽₆₁`, `√3 ↦ 8`, to `(E₄(z) − E₄(11z))/240`**:
  `a_n(f) ≡ σ₃(n) − σ₃(n/11)` modulo `𝔭 = (61, √3 − 8)`.
- `EisensteinCongruences/ElevenFourFricke.lean`. `correctedE2_fricke`: `E₂*(−1/(11z)) = −11z²·E₂*(z)`, the same law as
  `g` (the correction terms of `E₂` cancel). `normalizedFrickeOperatorCusp_fS`: **the Fricke
  eigenvalue of 11.4.a.a is `+1`**; `frickeCompletedL_fS_four_sub`: **`Λ₁₁(4 − s) = Λ₁₁(s)`**, root
  number `+1` (TauCeti's functional equation for Fricke eigenvectors).

**The prime.** `61 = (11⁴ − 1)/240 = (11⁴ − 1)·|B₄|/8`. Dummigan–Fretwell (J. Number Theory 143
(2014), Theorem 1.1) prove that for `ℓ > 3` with `ord_ℓ((p^k − 1)B_k/2k) > 0` there is a normalised
eigenform in `S_k(Γ₀(p))` with `a_q ≡ 1 + q^{k−1} (mod λ)` for all primes `q ≠ p`; `(p, k, ℓ) =
(11, 4, 61)` is a case, and 11.4.a.a is the only candidate. At weight 2 the same expression
`(11² − 1)/24 = 5` is Mazur's prime for 11a, and the Lean proof uses the weight-2 congruence to make the
weight-4 lattice integral.

**The genus-two home (sources read 4 Dec 2026).** A paramodular lift of 11.4.a.a at
level 11 does not exist holomorphically. Berger–Klosin (arXiv:2003.11822, §4.2, citing Schmidt,
J. Reine Angew. Math. 604 (2007)): for `f` of weight `2k − 2` a holomorphic Saito–Kurokawa lift
exists on `Γ₀⁽²⁾(N)` only for `k` even and on `K(N)` only when the sign of `f` is `−1`. Here `k = 3`
and the sign is `+1` (proved above). For the generic (non-holomorphic) member of the packet the
conditions are reversed (Berger–Klosin, same paragraph),
and 11.4.a.a meets both. (Ibukiyama's weight-3 dimension formulas give `S₃(K(11)) = S₃(Γ₀⁽²⁾(11)) = 0`,
as reported in a source search, not re-read.)

Where 11.4.a.a does enter genus two: Dummigan–Pacetti–Rama–Tornaría, *Quinary forms and paramodular
forms* (arXiv:2112.03797). Example 9.5 lists it in `S₄^{new,+}(11)` (sign `+1`) among
the forms contributing to the quinary/paramodular space `M_{0,0}(K̂(385))`. Example 9.2 lists the
rational Yoshida lifts `(35.2.a.a, 11.4.a.a)` and `(35.2.a.b, 11.4.a.a)`. Theorem 11.5 is a Harder-type
congruence modulo a prime above 61 for a paramodular `F ∈ S_{7,2}(P(5))` and `g = 5.14.a.b`. Its proof
builds the Yoshida lift from 11.4.a.a and notes `11⁴ ≡ 1 (mod 61)`. So 11.4.a.a feeds a Yoshida lift,
and it stands in for the Eisenstein series exactly because of the congruence proved here: their
level-raising condition (Question 11.4, `q^{j+2} ≡ 1 (mod ℓ)` with `q = 11`, `j = 2`) is `61 ∣ 11⁴ − 1`,
the Dummigan–Fretwell condition at `(11, 4)`.

## 2. Level 5: 5.4.a.a ≡ E₄ modulo 13 (4 Dec 2026)

The S52 `η`-pair `f = η(z)⁴η(5z)⁴ = q − 4q² + 2q³ + 8q⁴ − 5q⁵ + ⋯` is the newform 5.4.a.a
(`dim S₄(Γ₀(5)) = 1`, S52's `finrank_cuspForm_etaPair`). Proved in Lean (standard axioms only):

- `EisensteinCongruences/FiveFourCongruence.lean`. `etaPairChar_five`: the character `d ↦ (−1/d)⁴(5/d)⁴` is trivial, so
  `f ∈ S₄(Γ₀(5))`. `weight4_identity`: **`13·E₂*² = 8·E₄(z) + 200·E₄(5z) + 576·f`** with
  `E₂* = E₂(z) − 5E₂(5z)`, by Sturm's bound (`4·6/12 = 2`: compare `q⁰, q¹, q²`). `congruence13`:
  **`a_n(f) ≡ σ₃(n) − σ₃(n/5) (mod 13)`** for every `n ≥ 1`. `newform5_vals`: `a₁, …, a₅`.
- `EisensteinCongruences/FiveFourFricke.lean`. `f5_fricke`: `f(−1/(5z)) = 25z⁴f(z)` (from `η(−1/u)² = −iuη(u)²` at
  `u = 5z` and `u = z`); `normalizedFrickeOperatorCusp_f5`: **Fricke eigenvalue `+1`**;
  `frickeCompletedL_f5_four_sub`: **`Λ₅(4 − s) = Λ₅(s)`**, root number `+1`.
- Numerics: `scripts/numerics/s73_five_four_mod13.py` (integer asserts to `n = 400`, with the Hecke
  recursions). A split-point evaluation of `Λ₅` (numerical, not asserted) agrees: only `w = +1`
  makes `Λ₅` independent of the split point, and `Λ₅(2) ≈ 0.052`, so `L(f, 2) ≠ 0`.

**The two levels side by side.**

| | level 5 | level 11 |
|---|---|---|
| newform | 5.4.a.a, coefficients in `ℚ` | 11.4.a.a, coefficients in `ℚ(√3)` |
| `dim S₄(Γ₀(p))` | 1 | 2 |
| `(p⁴ − 1)/240` | `13/5` | `61` |
| prime | `13` | `(61, √3 − 8)` |
| `p² mod ℓ` | `25 ≡ −1` | `121 ≡ −1` |
| identity | `13E₂*² = 8E₄ + 200E₄(5z) + 576f` | `61E₂*² = 50E₄ + 6050E₄(11z) + 8064g² − 1728gE₂*` |
| weight-2 input | none (`S₂(Γ₀(5)) = 0`) | Mazur's 5 for 11a makes `h` integral |
| `a_p` | `−5 ≡ 5³` | `−11 ≡ 11³` |
| Fricke sign, root number | `+1`, `+1` | `+1`, `+1` |
| genus two (DPRT) | Theorem 11.6, `5⁴ ≡ 1 (mod 13)` | Theorem 11.5, `11⁴ ≡ 1 (mod 61)` |

In both columns `ℓ ∣ p² + 1`: `ℓ` divides `p⁴ − 1 = (p² − 1)(p² + 1)` but not `p² − 1` (`24`, `120`),
so `p` has order exactly 4 modulo `ℓ`.

**Genus two.** Dummigan–Pacetti–Rama–Tornaría (arXiv:2112.03797), Theorem 11.6 (`N = 42`, `k = 3`,
`j = 2`, `ℓ = 13`, `g = 42.6.a.d`): `λ_F(p) ≡ a_p(g) + p + p⁴ (mod 13)` for the paramodular
`F ∈ S_{3,2}(P(42))`, proved with the Yoshida lift built from 5.4.a.a at paramodular level `5·42`; the
level-raising condition `q^{j+2} ≡ 1 (mod ℓ)` (their Question 11.4) is `5⁴ ≡ 1 (mod 13)`. So the two
Eisenstein congruences proved here are exactly the inputs of their Theorems 11.5 and 11.6.

**The sign label, traced (4 Dec 2026).** DPRT Example 9.5 lists `S₄^{new,−}(5) = {5.4.a.a}` (case
`D₋ = 5`, `D₊ = 77`, `d₋ = 1`). The label is defined in their Proposition 9.4: a Saito–Kurokawa lift
`ι_{d₋}(g)` into `M_{b,b}(K̂(D))` comes from a newform `g` whose **global root number** (the `GL₂` sign of
the functional equation of `L(g, s)`) is `−(−1)^{ω(d₋)}`, so `−1` for `d₋ = 1` and `+1` for `d₋ = 5`. The
same convention is used in their §11.1 (`N = 61`: sign `ε₆₁ = −1`, so the lift is `ι₁(g)`), and it is
the paramodular rule of Schmidt (holomorphic lift to `K(N)` iff sign `−1`). It is not a local
Jacquet–Langlands sign. Those appear separately in their Lemma 10.1 (`e_p = −ε_p` at `p | D₋/d₋`) and
do not enter the label.

Against that rule, every newform of weight 4 and level dividing 385 (`scripts/numerics/
s73_dprt_example95_signs.py`: Atkin–Lehner signs exactly from PARI; LMFDB's API returned the same signs,
with analytic rank 1 exactly where the root number is `−1`):

| `N` | label | rule gives | Example 9.5 prints |
|---|---|---|---|
| 1, 7, 11, 77 | `+` (`d₋ = 5`) | `∅`, `{7.4.a.a}`, `{11.4.a.a}`, `{77.4.a.a, d, e}` | the same |
| 35 | `−` (`d₋ = 1`) | `{35.4.a.a}` | the same |
| 385 | `−` | `{385.4.a.b, e, h, i, j, l}` | the same |
| 5 | `−` | `∅` (5.4.a.a has root number `+1`) | `{5.4.a.a}` |
| 55 | `−` | `{55.4.a.a, 55.4.a.b}` (root number `−1`, rank 1) | `∅` |

No single sign convention reproduces all eight printed lines. The root-number rule reproduces six,
including the fourteen-orbit level 385 exactly. The lines for levels 5 and 55 do not match
Proposition 9.4, and for level 5 the root number `+1` is proved here in Lean
(`frickeCompletedL_f5_four_sub`). Read with Proposition 9.4, 5.4.a.a gives no Saito–Kurokawa lift into
`M_{0,0}(K̂(385))`, and 55.4.a.a, 55.4.a.b do. Theorems 11.5 and 11.6 are not affected: there 11.4.a.a and
5.4.a.a enter Yoshida lifts (Proposition 9.1), which carry no sign condition. Read: arXiv:2112.03797v1
(the only arXiv version); a journal version, if any, not checked.

## 3. The Galois side: `ρ̄^{ss} ≅ 1 ⊕ χ̄³` at levels 5 and 11 (4 Dec 2026)

The congruences of §1–§2 say `a_q(f) ≡ 1 + q³` at the good primes. On the Galois side this is
the classical statement that the residual representation of `f` has the semisimplification of
`1 ⊕ χ̄³`, `χ̄` the mod-`ℓ` cyclotomic character: Swinnerton-Dyer, LNM 350 (1973), for `τ` and the
primes `2, 3, 5, 7, 23, 691`; Ribet, Invent. Math. 34 (1976), for the weight-`k` Eisenstein
congruence behind Herbrand's converse. The deduction is Chebotarev plus Brauer–Nesbitt. Both are in
TauCeti, so it runs in Lean (`EisensteinCongruences/EisensteinGalois.lean`, standard axioms only).

**Setting.** `L/ℚ` finite Galois containing a primitive `ℓ`-th root of unity `ζ`, `χ̄ = hζ.autToPow ℚ`,
`E = 1 ⊕ χ̄³` (`eisRep`, a product of TauCeti's lines `ofLinearCharacter`, hence semisimple), and
`ρ` any representation of `Gal(L/ℚ)` on a finite-dimensional `𝔽_ℓ`-space. `FrobCondition L ρ a S`:
at every prime `q ∉ S` unramified in `L`, every arithmetic Frobenius above `q` acts with
characteristic polynomial `X² − ā_q X + q³`. Deligne's `ρ̄_f` (Sém. Bourbaki 355, 1969) factors
through such an `L` and satisfies the condition with `S = {ℓ, N}` (Eichler–Shimura); that existence is
cited, not formalised. Neither Mathlib nor TauCeti attaches Galois representations to modular forms
(semantic search and grep, 4 Dec 2026).

**Proved.**

- `charpoly_eq_of_frobCondition`: under `ā_q = 1 + q³` (`q ∉ S`, `ℓ ∈ S`), **every** `g` acts on `ρ`
  with `charpoly = (X − 1)(X − χ̄(g)³)`. Chebotarev (`infinite_frobeniusPrimeSet`) puts `g` at a
  Frobenius above a prime outside `S`; there `χ̄(Frob_q) = q` (`autToPow_eq_absNorm`), and the
  Hecke polynomial factors (`heckePoly_eq`).
- `frobCondition_iff`: under the same congruence, **`FrobCondition L ρ a S ↔ ρ^{ss} ≅ 1 ⊕ χ̄³`**
  (Brauer–Nesbitt, `nonempty_equiv_semisimplification_iff_charpoly_eq`, and `E^{ss} ≅ E`). The
  converse direction makes `frobCondition_eisRep` (`E` itself satisfies the condition) the witness.
- `five_four_galois`: `ℓ = 13`, `a = a_n(5.4.a.a)`, `S ∋ 5, 13`, from `congruence13`.
- `eleven_four_galois`: `ℓ = 61`, `ā_n = h(n) + 8G₂(n)`, the reduction of
  `a_n(11.4.a.a) = h(n) + √3G₂(n)` modulo `(61, √3 − 8)` (residue field `𝔽₆₁`), `S ∋ 11, 61`, from
  `congruence61`.
- `heckePoly_five`, `heckePoly_eleven`: `X² − ā_q X + q³ = (X − 1)(X − q³)` at the good primes.

## 4. Ribet's lemma by the lattice walk (5 Dec 2026)

**What exists.** TauCeti proves Ribet's lemma in Ribet's form
(`TauCeti.exists_stable_lattice_nonsplit_reduction`, `RepresentationTheory/Continuous/RibetLattice.lean`):
`ρ : G → GL₂(K)` continuous and irreducible, `G` compact, `A` henselian with `K`'s unit ball as image,
characteristic polynomials reducing to `(X − χ)(X − ψ)` with **`χ ≠ ψ`**. Its proof diagonalises one
`ρ(g₀)` with `χ(g₀) ≠ ψ(g₀)` by Hensel's lemma. TauCeti also has Bellaïche–Chenevier's reducibility
ideals (`RingTheory/GeneralizedMatrixAlgebra/Reducibility.lean`) and the machinery of Ribet's method
(`RibetElement`, `Cocycle/Ribet`). Searched 5 Dec 2026: semantic search over Mathlib, grep over TauCeti and
this repository for `Ribet`, `nonsplit`, `stable lattice`, `Bellaïche`.

Here the characters are `1` and `χ̄³`, distinct for `ℓ = 13, 61` (`χ̄` is onto `𝔽_ℓˣ`, and
`ℓ − 1 ∤ 3`). So TauCeti's lemma already covers our case once `ρ_f` is given.

**Our route** (`LatticeWalks/RibetWalk.lean`, standard axioms only). This is Bellaïche's tree argument
(Rend. Sem. Mat. Univ. Padova 109 (2003), via the Bruhat–Tits building) in rank two, written in
matrices. `O` is any DVR with uniformiser `ϖ`; `G` is any monoid; `ρ : G → M₂(O)` has
upper-triangular reduction. There is no topology, no completeness and no condition on the
characters.

- **The defect quadratic** `Q_g(Y) = b_g + Y(a_g − d_g) − c_g Y²` (`defect`, linear in the matrix).
  `Q_g(Y) = 0` iff the line `(Y, 1)` is `ρ(g)`-stable (`defect_eq_zero_iff`), iff `Y` is a fixed
  point of the Möbius map `Y ↦ (aY + b)/(cY + d)`.
- **The walk.** The lattice `P_{n,Y}O²`, `P_{n,Y} = (ϖⁿ Y; 0 1)`, is stable iff `ϖⁿ ∣ Q_g(Y)` for every
  `g` (`Good`, `walkRep`, `conj_walkRep`). These lattices are the vertices at distance `n` along the
  ray of the Bruhat–Tits tree towards the end `Y`. A good `Y` is a common fixed point of all `ρ(g)` to
  precision `ϖⁿ`.
- `good_succ`: if the reduction at depth `n` splits (`β̄ = x̄(d̄ − ā)`), then `Y + ϖⁿx` is good at depth
  `n + 1`. `pow_dvd_of_good`: depth `n` forces `ϖⁿ ∣ b` whenever `b·E₀₁ ∈ O-span ρ(G)`, since
  `Q_{E₀₁} = 1`. So the walk stops.
- `ribet_lemma`: a lattice with non-split upper-triangular reduction and the same diagonal `ā, d̄`.
  `ribet_lemma_swap`: the other order, through `P₀ = (0 1; ϖ 0)`. `ribet_lemma_both`: both orders.
  `ribet_lemma_of_span_eq_top`: both, from `K[ρ(G)] = M₂(K)` (clearing denominators,
  `exists_smul_mem_span_of_span_eq_top`).
- `exists_triangular`, `ribet_lemma_of_stable_line`: the usual hypothesis. If `ρ̄` fixes a line `k v`
  with character `χ`, a shear `(1 0; y 1)` or the flip `(0 1; 1 0)` in `GL₂(O)` makes the reduction
  triangular with `χ` in the corner. With `K[ρ(G)] = M₂(K)`, a non-split lattice then exists with `χ`
  as sub, and another with `χ` as quotient (`fullRank_conj` carries the span hypothesis across).
- `resSplit_iff`: "split" means the reduced matrices share an eigenvector `(x̄, 1)` off `k e₀`. So
  "non-split" means `k e₀` is the only stable line of the reduction.
- **Witnesses.** The Iwahori monoid (`iwahori_hyps`) and the principal congruence monoid
  (`principal_hyps`) satisfy every hypothesis. In the second both residual characters are trivial.
  `principal_ribet` is then a non-split extension of `1` by `1`, a case Ribet's form excludes.

**Relation to the two forms.** Our hypothesis `b·E₀₁ ∈ O-span ρ(G)` (equivalently
`E₀₁ ∈ K[ρ(G)]`) is weaker than absolute irreducibility, but we assume an integral model with triangular reduction is given. TauCeti derives
that model from compactness and Hensel. For `ρ_f` the chain would be:
1. Deligne's `ρ_f` (cited);
2. a stable lattice (TauCeti's `StableLattice`);
3. `ρ̄^{ss} ≅ 1 ⊕ χ̄³` (§3);
4. a basis with triangular reduction (`exists_triangular`);
5. `ribet_lemma_of_stable_line`, which gives a non-split extension of `χ̄³` by `1` and one of `1` by
   `χ̄³`.

Only steps 1 and 2 (and the profinite bookkeeping between them and §3) are outside this file.

Abstracts read 5 Dec 2026, bodies not read: Ophir–Weiss, arXiv:2111.01559 (Res. Math. Sci. 11
(2024), art. 9), an optimal Ribet lemma for `GL₂` modulo prime powers; Sudarshan, arXiv:2610.19434
(§5).

## 5. Genus two: Ribet's lemma for the Siegel parabolic (5 Dec 2026)

`LatticeWalks/SiegelWalk.lean`, standard axioms only. The walk of §4 with matrices in place of numbers.
Blocks are taken over `n ⊕ m`, `M = (A B; C D)`, and the reduction is block upper triangular
(`C̄ = 0`), so it has a sub of rank `|n|`. For `GSp₂ₗ` (`n = m = l`, `ρᵀJρ = νJ`) that sub is
Lagrangian and the reduction lies in the Siegel parabolic.

- **The Riccati defect** `R_M(Y) = B + AY − YD − YCY` (`riccati`). The graph of `Y`, the column span
  of `(Y; 1)`, is `M`-stable iff `R_M(Y) = 0` (`riccati_eq_zero_iff`). Equivalently, `Y` is a fixed
  point of Siegel's Möbius action `Z ↦ (AZ + B)(CZ + D)⁻¹`. `R` is linear in `M` and quadratic in `Y`
  (a matrix Riccati equation). For `|n| = |m| = 1` it is the defect quadratic of §4, and
  `R_{(0 E; 0 0)} = E` for every `Y`.
- **The walk.** For `P = (ϖᵉ·1 Y; 0 1)` we have `P⁻¹MP = (A − YC, R/ϖᵉ; ϖᵉC, CY + D)`. The lattice
  `P·O^{n⊕m}` is stable iff `ϖᵉ ∣ R_g(Y)` for every `g` (`Good`, `walkRep`, `conj_walkFun`).
  - The reduction there splits iff some complement of the sub is stable. Every complement is a graph
    `graph X̄`, and stability is the Sylvester equation `β̄ + Ā′X̄ − X̄D̄′ = 0` (`ResSplit`).
  - If it splits, `R(Y + ϖᵉX) = ϖᵉ(β + A′X − XD′) − ϖ²ᵉXCX ≡ 0 (mod ϖᵉ⁺¹)`, using `C = ϖC₀`
    (`good_succ_of`, `good_succ`).
  - Linearity bounds the depth: `ϖᵉ ∣ b` whenever `b·(0 E_{ij}; 0 0)` lies in the `O`-span
    (`pow_dvd_of_good`).
  - Hence `block_ribet`: a non-split reduction with the same diagonal blocks.
  - `block_ribet_of_span_eq_top` gets the span hypothesis from `K[ρ(G)] = M(K)`.
- **Symplectic.** `P` is a similitude, with factor `ϖᵉ`, iff `Yᵀ = Y` (`latMat_symplectic`,
  `latMat_symplectic_iff`; Lagrangian graphs are the symmetric matrices, as in Siegel's *Symplectic
  geometry*, Amer. J. Math. 65 (1943)). Then the walk stays in `GSp₂ₗ(O)` with the same `ν` (`symplectic_of_conj`).
  - The reduced walk satisfies `ĀᵀD̄ = D̄ᵀĀ = ν̄` and `D̄ᵀβ̄ = β̄ᵀD̄` (`walkFun_reduced`). These relations
    make the Sylvester equation transpose invariant (`transpose_solves`): `graph X̄ᵀ` is the symplectic
    orthogonal of `graph X̄`.
  - For `2 ≠ 0` in `k`, the average `(X̄ + X̄ᵀ)/2` is a symmetric solution, that is, a Lagrangian stable
    complement. It lifts to a symmetric matrix through a fixed section of `O → k` (`lift`,
    `lift_transpose`).
  - So the walk through symmetric `Y` continues while any complement is stable (`symplectic_step`).
    It stops at a lattice that is self-dual up to `ϖᵉ`. There the reduction is a non-split
    extension of the quotient (the `ν̄`-twisted dual of the sub) by the Lagrangian sub
    (`siegel_ribet`, and `siegel_ribet_of_span_eq_top` for `ρ ⊗ K` absolutely irreducible).
- **Witness.** The Siegel congruence monoid `{M ∈ Sp₂ₗ(O) : C̄ = 0}`, the monoid behind `Γ₀⁽ˡ⁾(ϖ)`,
  satisfies every hypothesis with `ν = 1` and `b = 1`, since `(1 E_{ii}; 0 1)` lies in it
  (`siegelMonoid_hyps`, `siegel_ribet_witness`).

**Relation to the literature.**
- Sudarshan, *Symplectic extension graphs and Ribet's lemma*, arXiv:2610.19434 (Oct 2026; abstract
  read 5 Dec 2026, body not read). It treats `ρ : G → GSp₂ₙ(ℤ_p)` for `p` odd, irreducible and
  residually multiplicity-free. Its graph has the residual factors as vertices and non-split
  extensions realised by stable symplectic lattices as edges, and it finds paths in that graph
  through the Bruhat–Tits building of `GSp₂ₙ(ℚ_p)`.
- §5 is the two-block (Siegel) case written in matrices. It works over any DVR with `2 ≠ 0` in
  `k` (the analogue of `p` odd), for any monoid, with no multiplicity condition, but for one
  Lagrangian sub only.
- Bellaïche (2003) is the `GLₙ` building argument (§4).
- What exists: TauCeti has Ribet's `GL₂` form (`RibetLattice.lean`), `SymplecticMultiplier.lean`,
  `SiegelTransvection.lean` and `TauCeti.GSp`, but no stable-lattice statement for `GSp`.
  - Searched 5 Dec 2026: grep over TauCeti for `Ribet`, `Lagrangian`, `Riccati`, `Klingen`, `GSp` and
    `Siegel parabolic`, and the `TauCeti/LinearAlgebra/Matrix/` listing.

## 6. Genus two: the Klingen parabolic and paramodular lattices (5 Dec 2026)

Lean: `TauTrack/LatticeWalks/KlingenWalk.lean`, standard axioms only (`klingen_ribet`,
`klingen_ribet_of_span_eq_top`, `klingen_ribet_witness_genusTwo`, `paraLat_gram`, `para_shape`,
`resSplit_iff_decouple`).

**Setting.**
- Coordinates are `(e₀ | W | e_∞)`: the line, the middle, the dual line. The Klingen form is
  `kForm J₀ t = (0 tE; −tEᵀ J₁)` with `E = (0 ⋯ 0 1)` and `J₁ = (J₀ 0; 0 0)`, so `⟨e₀, e_∞⟩ = t`
  and `J₀` (alternating, unimodular) sits on the middle. For genus two, `W = Fin 2` and
  `J₀ = (0 1; −1 0)` (`genusTwo_J₀`).
- The Klingen parabolic is the stabiliser of the isotropic line `k·e₀`, hence also of `e₀^⊥`. A
  residually Klingen `ρ` is the two-block case of §5 with `n = {e₀}` and `m = W ⊕ {e_∞}`. The walk is
  `block_ribet`'s, unchanged. What changes is what its lattices are.

**The lattices are paramodular.**
- `latMat_gram`: the lattice `(ϖᵉ Y; 0 1)` has Gram matrix `(0 ϖᵉE; −ϖᵉEᵀ J₁ + YᵀE − EᵀY)`.
- For a line, `Y = (x, z)` and `YᵀE − EᵀY = (0 xᵀ; −x 0)`. The unipotent `(1 v; 0 1)` with
  `v = −J₀⁻¹xᵀ` fixes `E` and removes it, because `vᵀJ₀v = 0` (`corr_gram`, `alt_quad`).
- Hence `paraLat_gram`, **for every `Y`**: in the adapted basis the lattice has Gram matrix
  `kForm J₀ ϖᵉ`, and `det P = ϖᵉ`. Geometrically the lattice is `ϖᵉL ⊕ M₀ ⊕ L′`. Here `L′` is the
  orthogonal of the approximate complement `graph Y` (a line, so always isotropic), and
  `M₀ = (L + L′)^⊥`.
- After `e_∞ ↦ ϖ^{−e}e_∞`, the integral similitudes of `kForm J₀ ϖᵉ` with unit multiplier are the
  stabiliser of `O e₀ ⊕ O^W ⊕ ϖᵉO e_∞` for the unimodular form. In genus two that is the paramodular
  group of level `ϖᵉ`. (Its entry pattern was compared with the standard matrix description;
  Roberts–Schmidt, *Local newforms for GSp(4)*, LNM 1918 (2007), was not re-read.)
- Contrast with §5. There only symmetric `Y` gave self-dual lattices, and `2 ≠ 0` was needed to
  keep `Y` symmetric. Here neither condition arises.
- Why not self-dual lattices. A diagonal similitude that is scalar on the middle has the shape
  `diag(ϖ^{2q}, ϖ^q, ϖ^q, 1)`. A walk through self-dual lattices would therefore move the corner two
  steps for each step in the middle. The paramodular lattices take single steps.

**The residual shape** (`para_shape`).
- On the paramodular lattice, `d̄ = 0` (the dual line is stable modulo the line) and `ᾱδ̄ = ν̄`. The
  second follows by cancelling `ϖᵉ` in the `(e₀, ·)` row of `σᵀ J_e σ = ν J_e`.
- For `e ≥ 1` also `c̄ = 0`. The reduced form `(0 0 0; 0 J̄₀ 0; 0 0 0)` is degenerate, its radical
  `⟨e₀, e_∞⟩` must be stable, and `D̄₀ᵀJ̄₀c̄ = 0` with `D̄₀` invertible.
- So for `e ≥ 1` the reduction is `(χ₁ a b; 0 ρ₂ 0; 0 0 χ₃)`: the sum over the line of the two
  extensions `(χ₁ a; 0 ρ₂)` and `(χ₁ b; 0 χ₃)`.
- `resSplit_iff_decouple`: with a block-diagonal quotient the Sylvester equation splits by columns.
  So "no stable complement to the line" means that **`a` is non-split or `b` is non-split**.

**Theorem** (`klingen_ribet`, conclusion `KlingenRibet`).
- **Hypotheses.** `ρ : G → GSp(kForm J₀ 1)(O)` with multiplier `ν`, reduction stabilising `k·e₀`,
  and `b·(0 E_{0j}; 0 0)` in the `O`-span with `b ≠ 0`.
- **Conclusion.** There are `e` and `P` such that:
  - `det P = ϖᵉ` and `PᵀJP = kForm J₀ ϖᵉ`;
  - `σ = P⁻¹ρP` is a similitude of `kForm J₀ ϖᵉ` with the same `ν`;
  - the reduction keeps the line and its character, with `d̄ = 0` and `ᾱδ̄ = ν̄`, and has no stable
    complement to the line;
  - for `e ≥ 1`, `c̄ = 0` and the dichotomy holds.
- **Variants.**
  - `klingen_ribet_of_span_eq_top`: from `K[ρ(G)] = M(K)`.
  - `klingenMonoid`, `klingenMonoid_hyps`: the Klingen congruence monoid `{M ∈ Sp(J)(O) : C̄ = 0}`
    contains the transvection `(1 E; 0 1)` (`transvection_symplectic`, valid for every `J₀`).
  - `klingen_ribet_witness`, `klingen_ribet_witness_genusTwo`: that monoid satisfies every
    hypothesis.

**The genus-two side of §1–§2 has the Klingen shape.**
- DPRT Theorem 11.6 reads `λ_F(p) ≡ a_p(g) + p + p⁴ (mod 13)` for `F ∈ S_{3,2}(P(42))` and
  `g = 42.6.a.d`. So the reduction of the 4-dimensional representation of `F` has
  semisimplification `ε̄ ⊕ ρ̄_g ⊕ ε̄⁴`. The two characters multiply to `ε⁵`, the multiplier for
  `(k, j) = (3, 2)`.
- This is the Klingen shape `1 + 2 + 1`, not the Siegel shape `2 + 2` of §5.
- Theorem 11.5 is of Harder type for `(k, j) = (7, 2)`. Harder's form
  `a_p(g) + p^{k−2} + p^{j+k−1}` gives `p⁵ + p⁸` there. That was obtained by applying the formula,
  not re-read in DPRT.
- In both, the two characters are `ε^{k−2}·(1 ⊕ ε³)`: the residual `1 ⊕ χ̄³` of 11.4.a.a and 5.4.a.a
  (§3), shifted by `ε^{k−2}`. This is consistent with DPRT's proofs, which build the Yoshida lift
  from the weight-4 form.
- **Reading of the dichotomy here.**
  - The corner class `b` is an extension between `ε^{k−2}` and `ε^{k+1}`. It is of the same type as a
    twist of the rank-one class that §4's walk gives for the weight-4 congruence.
  - The middle class `a` is an extension of `ρ̄_g` by a character, the Bloch–Kato type class that
    Harder's congruence predicts.
  - This is a reading of shapes. The Galois representation of `F` is not in Lean, and the
    paramodular level `P(42)` or `P(5)` of `F` is automorphic: it is not claimed to be the level of
    the Galois-side lattice.

**Relation to the literature.**
- **Saito–Kurokawa lifts have the same Galois shape.** Their spinor representation is `ρ_f` between
  two characters whose product is the multiplier.
  - Brown, *Saito–Kurokawa lifts and applications to the Bloch–Kato conjecture*, Compositio Math.
    143 (2007), 290–322 (arXiv:math/0512279; abstract and summary read, body not read).
  - It proves a congruence between the Saito–Kurokawa lift of `f` and a non-lift `F`. It then
    produces a non-zero element of `H¹_f(ℚ, W_f(1 − k))`.
  - If local conditions exclude the corner class `b`, the dichotomy leaves `a`, a class of that
    type. Whether Brown's argument runs through such a dichotomy is not checked.
- **Klingen–Eisenstein congruences have the Galois shape of §5.** The automorphic Klingen
  parabolic gives Eisenstein series whose spinor representation is a sum of two twists of `ρ_f`:
  the shape `2 + 2`.
  - Urban, *Selmer groups and the Eisenstein–Klingen ideal*, Duke Math. J. 106 (2001)
    (arXiv:math/9803171; abstract read).
  - It uses such congruences towards the adjoint Selmer group.
- **Why the shapes swap.** The dual group of `GSp₄` is `GSp₄`, with the Siegel and Klingen
  parabolics exchanged. Saito–Kurokawa lifts are CAP for the Siegel parabolic and meet the Galois
  Klingen shape. Klingen–Eisenstein series meet the Galois Siegel shape. (The CAP description is the
  standard one for Piatetski-Shapiro, *On the Saito–Kurokawa lifting*, Invent. Math. 71 (1983),
  309–338; the paper was not read.)
- Sudarshan (arXiv:2610.19434, abstract read) works through the building of `GSp₂ₙ(ℚ_p)`.
  - For `e = 1` the paramodular lattice is a vertex of that building. In genus two it is the
    non-special one, and its stabiliser `K(ϖ)` is maximal compact.
  - For `e ≥ 2` the lattice is not a vertex, and the walk leaves the vertex set.

**What exists.** Searched 5 Dec 2026:
- grep for `paramodular` and `Klingen` over TauCeti, `tau-track/TauTrack` and `docs/`. The hits are
  prose only: `ElevenFourFricke` (Schmidt's rule), `Siegel/FundamentalDomain` (Klingen's book),
  `SiegelEisenstein/SiegelEisenstein`, TauCeti `QuadraticCompanion` (the Klingen operator), and this repository's notes.
- semantic search over Mathlib for "paramodular group stabilizer of a lattice" and "Klingen parabolic"; top hits
  `ModularGroup.stabilizer_I` and `PSL.iwasawaT`, neither relevant.
- No Lean statement on paramodular lattices or a Klingen Ribet lemma was found.

**Open.**
- Ribet's lemma for a general isotropic `r`-plane (`r + (2l − 2r) + r`). Done in §7: the
  condition on `Y` is `z − zᵀ = xJ₀⁻¹xᵀ` for the `r × r` corner `z`, not symmetry of `z`, and
  averaging returns (`2 ≠ 0`). The Siegel case is `r = l` and the Klingen case `r = 1`.
- The Galois representation of `F` and the classes `a`, `b` for DPRT's `F`. They need the
  four-dimensional representations of genus-two forms (Taylor, Laumon, Weissauer), which are not in
  Lean.

## 7. Any isotropic plane: lattices of polarisation type `(1, …, 1, ϖᵉ, …, ϖᵉ)` (5 Dec 2026)

Lean: `TauTrack/LatticeWalks/IsotropicWalk.lean`, standard axioms only (`isotropic_ribet`,
`isotropic_ribet_of_span_eq_top`, `isotropic_ribet_witness`, `isotropic_ribet_witness_genusThree`,
`paraLat_gram_iff`, `coiso_step`, `para_rel`, `corner_solves`, `iso_step`).

**Setting.**
- Coordinates are `(L | W | L′)`: an isotropic plane `L` of rank `r`, the middle `W` of rank
  `2l − 2r`, the dual plane `L′`. The form is `iForm J₀ t = (0 tE; −tEᵀ J₁)` with `E = (0 1)` and
  `J₁ = (J₀ 0; 0 0)`, so `⟨eᵢ, e′ⱼ⟩ = tδᵢⱼ` and `J₀` (alternating, unimodular) sits on `W`.
- `r = 1` is §6 (Klingen); `W = ∅` is §5 (Siegel). The walk is again `block_ribet`'s for the
  two blocks `L` against `W ⊕ L′`.

**Which lattices have the right type** (`paraLat_gram_iff`).
- The same unipotent correction as §6, `(1 v; 0 1)` with `v = −J₀⁻¹xᵀ` for `Y = (x z)`, clears
  the cross terms of the Gram matrix.
- What is left is one `r × r` alternating block on `L′`: the **coisotropy defect**
  `coiso Y = z − zᵀ − xJ₀⁻¹xᵀ`. The walk lattice has Gram matrix `iForm J₀ ϖᵉ`, i.e. elementary
  divisors `(1^{2l−2r}, (ϖᵉ)^{2r})`, **iff** `coiso Y = 0`.
- For `r = 1` the defect is `0` automatically (a `1 × 1` alternating matrix with zero diagonal),
  which is why §6 needed no condition. For `x = 0` the condition is `zᵀ = z`, the symmetry of
  §5. Geometrically, `coiso Y = 0` says that the approximate complement `graph Y` corrected by
  `v` is isotropic.

**The step** (`coiso_step`, `iso_step`).
- A step `Y ↦ Y + ϖᵉ(ξ ζ)·corr⁻¹` changes the defect by `ϖᵉ(ζ − ζᵀ − ϖᵉξJ₀⁻¹ξᵀ)`; the cross terms
  in `x` cancel because `v` was chosen to absorb them.
- **Corner lemma** (`corner_solves`). If `(ξ ζ)` is a residual stable complement, so is
  `(ξ ζᵀ + ϖ̄ᵉξJ̄₀⁻¹ξᵀ)`. The proof: the relations of `para_rel` give
  `c₁ = D₀J₀⁻¹ξᵀ − J₀⁻¹ξᵀδ` and the identity `δᵀξc₁ − c₁ᵀξᵀδ − c₁ᵀJ₀c₁ = νq − δᵀqδ`
  (`q = ξJ₀⁻¹ξᵀ`). The corner relation then says that the difference `Δ` of the two candidates
  satisfies `δᵀΔδ = νΔ`, hence `αΔ = Δδ`. This is the `r`-plane form of `transpose_solves` (§5),
  where the orthogonal of a stable complement is again one.
- Averaging the two solutions (`2 ≠ 0`) and lifting with `½ ∈ O` gives an exact
  `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` in `O`, so the walk stays at `coiso = 0`.

**The relations on such a lattice** (`para_rel`). Writing the walk as
`(α (a b); · (D₀ c; d δ))`:
- `d̄ = 0` (the dual plane is stable modulo the plane), `ᾱᵀδ̄ = ν̄`, and `D̄₀ ∈ GSp(J̄₀)` with
  multiplier `ν̄`.
- `c = ϖᵉc₁` in `O`, with `D̄₀ᵀJ̄₀c̄₁ = −āᵀδ̄` and `b̄ᵀδ̄ − δ̄ᵀb̄ + ϖ̄ᵉc̄₁ᵀJ̄₀c̄₁ = 0`.
- For `e ≥ 1`: `c̄ = 0`, and `b̄ᵀδ̄ = δ̄ᵀb̄`. **The corner extension is of Siegel type**: it obeys
  the relation `D̄ᵀβ̄ = β̄ᵀD̄` of §5 for the Lagrangian `L ⊂ L ⊕ L′`.

**Theorem** (`isotropic_ribet`, conclusion `IsotropicRibet`).
- **Hypotheses.** `ρ : G → GSp(iForm J₀ 1)(O)` with multiplier `ν`, reduction stabilising `L`,
  `b·(0 E_{i₀j₀}; 0 0)` in the `O`-span with `b ≠ 0`, and `2 ≠ 0` in `k`.
- **Conclusion.** There are `e` and `P` with `det P = ϖ^{re}` and `PᵀJP = iForm J₀ ϖᵉ`; `σ = P⁻¹ρP`
  is a similitude of that form with the same `ν`; its reduction keeps `L` with the same action and
  has the relations above and **no stable complement to `L`**; for `e ≥ 1` the non-split class
  decouples into the middle (`a`) or the corner (`b`, of Siegel type).
- **Variants.** `isotropic_ribet_of_span_eq_top` (from `K[ρ(G)] = M(K)`); `isoMonoid`,
  `isoMonoid_hyps`, `isotropic_ribet_witness` (the congruence monoid `{M ∈ Sp(J)(O) : C̄ = 0}`,
  with the transvection `e′ᵢ₀ ↦ e′ᵢ₀ + eᵢ₀`); `isotropic_ribet_witness_genusThree` (`GSp₆`, `r = 2`,
  the parabolic that is neither Siegel nor Klingen).

**Readings.**
- **Vertices of the building.** For `e = 1` the lattice `Λ` satisfies `ϖΛ^∨ ⊂ Λ ⊂ Λ^∨` with
  `Λ^∨/Λ ≅ k^{2r}`. These are the lattices that give the vertices of the Bruhat–Tits building of
  `Sp₂ₗ` (the standard description; no source re-read). So `r` is the vertex type:
  `r = l` hyperspecial up to similitude (§5), `r = 1` in genus two the paramodular vertex (§6).
  For `e ≥ 2` the walk leaves the vertex set, as in §6.
- **Isogenies.** For the Tate module of an abelian variety with its Weil pairing, stable lattices
  are `p`-power isogenies and the Gram type is the `p`-part of the induced polarisation. In that
  reading the theorem gives an isogenous abelian variety whose polarisation has `p`-type
  `(1^{l−r}, (pᵉ)^r)`, with a non-split reduction along the plane. This is a reading of the
  statement; nothing about abelian varieties is formalised.
- **Which representations.** For `l ≥ 3` the dual group of `GSp₂ₗ` is `GSpin₂ₗ₊₁`, so the Galois
  representations attached to Siegel forms of genus `l` are spin-valued, not `GSp₂ₗ`-valued.
  Symplectic `2l`-dimensional ones come from abelian varieties and from forms on `SO₂ₗ₊₁` (dual
  group `Sp₂ₗ`). In genus two `GSp₄` is its own dual, which is why
  §5–§6 could read DPRT's congruences directly.

**Relation to the literature.**
- Sudarshan, arXiv:2610.19434 (abstract read 5 Dec 2026, §5) treats `GSp₂ₙ(ℤ_p)`, `p` odd,
  residually multiplicity-free, by paths in the building. Its edges are non-split extensions
  realised by stable symplectic lattices. §7 is one parabolic shape written in matrices, over
  any DVR with `2 ≠ 0`, with blocks of any size and no multiplicity condition. Whether its lattices
  are the vertices of Sudarshan's paths was not checked.
- Ribet's lemma for representations with a pairing is classical in several forms. In particular
  Bellaïche–Chenevier, *Families of Galois representations and Selmer groups*, Astérisque 324
  (2009), work with generalized matrix algebras, including the polarised (conjugate self-dual)
  setting. That book was not re-read.
- TauCeti has Ribet's `GL₂` form (`RibetLattice.lean`, recorded in §4) and no statement with a
  pairing.

**What exists.** Searched 5 Dec 2026:
- semantic search over Mathlib for "isotropic subspace of a symplectic form, stabiliser parabolic subgroup",
  "lattice of polarization type, elementary divisors of alternating form" and "Ribet lemma
  residually reducible Galois representation lattice non-split extension". The top hits were
  `PSL.iwasawaT`, `RootPairing.PolarizationEquiv` and `IsInertiaField.rank_left`, none of them
  relevant.
- grep over TauCeti and `tau-track/TauTrack` for `isotropic`, `Isotropic`, `coisotrop`,
  `polari[sz]ation type`, `parahoric` and `Ribet`.
  - The `isotropic`/`coisotrop` hits are quadratic forms and symplectic geometry
    (`Geometry/Symplectic/LinearReduction`, `QuadraticForm/OrthogonalGroup`), with no lattices.
  - `polarisation type` hits only `Hub/HexFrames` (a different notion).
  - The `parahoric` hits are `ThetaLift/FrobeniusCycle/Parahoric` and `GeneralLinearGroup/Block`
    (for `GL`).
  - The `Ribet` hits are the `GL₂` files (`RibetLattice`, `RibetElement`) and reduced-level
    statements.
- grep over `docs/` for "isotropic plane" and "polarisation type": only `S65-TOWER-NOTE.md`, on
  another subject.
- No Lean statement of a Ribet lemma for an isotropic plane of a symplectic form was found.

**Open.**
- The multiplicity-free graph of Sudarshan in matrices: chaining walks for several planes. Begun in
  §8.
- The case `2 = 0` in `k`. The corner averaging needs `½`. For `r = 1` it is not needed (§6), and
  for `r ≥ 2` a different representative of the alternating defect (its strictly upper part) may
  replace the average. Done in §9, with a weaker conclusion that is the right one there.

## 8. What a walk keeps, towards chaining (5 Dec 2026)

**Done (Lean, `TauTrack/LatticeWalks/IsotropicWalk.lean`, standard axioms, no `sorry`).**
- `IsotropicRibetAt ϖ J₀ ρ ν e P σ` is the conclusion of §7 for one lattice `P` at depth `e`.
  `IsotropicRibet` is now `∃ e P σ, IsotropicRibetAt …`, so later results can add facts about the
  same lattice.
- `unip_conj_blocks`: conjugating `D` on `W ⊕ I` by `(1 v; 0 1)` keeps `D₂₁` and moves the diagonal
  blocks only by `v·D₂₁` and `D₂₁·v`.
- `isotropic_ribet_keeps`: the lattice of `isotropic_ribet` also has `(σ̄₂₂)₁₁ = (ρ̄₂₂)₁₁` (middle) and
  `(σ̄₂₂)₂₂ = (ρ̄₂₂)₂₂` (dual plane). With `σ̄₁₁ = ρ̄₁₁` from §7, every diagonal block of the
  reduction is that of the starting lattice; only the links that cross the plane move.
  - Proof: `σ̄₂₂ = corr̄⁻¹ ρ̄₂₂ corr̄` (`walkFun_blocks`).
  - The conjugation keeps the lower-left block, so `ρ̄₂₂` has `d̄ = 0` because `σ̄₂₂` does
    (`para_rel`).
  - Then `unip_conj_blocks` gives both diagonal blocks.
  - `isotropic_ribet` is now a corollary.

**Reading.** A link inside the plane, or inside the middle, survives the walk for the plane. A
lattice can therefore carry the non-split link across the plane together with a non-split link that
was already present inside it. This is the step needed to realise several edges of Sudarshan's
directed graph (arXiv:2610.19434, Definition 1.3, from the abstract and introduction) in a single lattice. Sudarshan,
and Bellaïche for `GLₙ` (2003, as reported by Sudarshan), realise each edge by some lattice.

**Not done.** The corollaries for two links in one lattice (inside the plane; inside the middle) and
their witnesses (the congruence monoids of the flags `L₁ ⊂ L` and `L ⊕ U`).

## 9. Every residue characteristic: the walk without `½` (5 Dec 2026)

**Where `2` was used.** §7 uses `2 ≠ 0` in `k` once: to average two residual stable complements
into a **coisotropic** one, `ζ̄ − ζ̄ᵀ = ϖ̄ᵉ ξ̄J̄₀⁻¹ξ̄ᵀ`. The lift to `O` does not need `½`.

**The lift without `½`** (`co_step`).
- Lift `ξ = lift ξ̄`, `N = lift ζ̄`, and set `A = ϖᵉξJ₀⁻¹ξᵀ − (N − Nᵀ)`.
- `A` is alternating: it is skew, and its diagonal vanishes because `J₀⁻¹` is alternating
  (`inv_diag_of_alt`: `(J⁻¹)ᵢᵢ = (J⁻¹JJ⁻¹)ᵢᵢ = −(J⁻¹J(J⁻¹)ᵀ)ᵢᵢ`, and `vᵀJv = 0` by pairing the
  terms `(a, b)` and `(b, a)`, `quad_alt`).
- `A ≡ 0` modulo `ϖ`, by the coisotropy of `(ξ̄ ζ̄)`.
- With `U` the strictly upper part of `A`, `A = U − Uᵀ` (`upperPart_sub_transpose`). Then
  `ζ = N − Uᵀ` has `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` exactly and `ζ ≡ N`, so `coiso` stays `0` (`coiso_step`).

**What characteristic 2 changes.** A residual stable complement need not give a coisotropic one, so
the walk can only be continued along coisotropic complements, and the conclusion is about those.
- Example (Lean, `TauTrack/LatticeWalks/SiegelCharTwo.lean`, standard axioms, no `sorry`). The Siegel case
  with `l = 2`, as a representation of `GL₂(O)` on `O⁴`:
  `σ(A) = (A, E₁₂·adj(A)ᵀ − A·E₁₂; 0, adj(A)ᵀ)`, the conjugate of `diag(A, adj(A)ᵀ)` by
  `(1 E₁₂; 0 1)`.
  - `exFun_mul`, `exRep`: `σ` is multiplicative on all `2 × 2` matrices.
  - `exFun_symplectic`: `σ(A)ᵀJσ(A) = det(A)·J`, so `σ` lands in `GSp₄(O)` with multiplier `det`
    and stabilises the Lagrangian `L = O²` (`exRep_symplectic`). The conjugating unipotent is not
    symplectic; the corner works because `A·S = S·adj(A)ᵀ` for `S = (0 1; −1 0)` (`mul_sS`).
  - `exRep_resSplit`: `X = E₁₂` is a stable complement, in every characteristic.
  - `exRep_not_symSplit`: if `2 = 0` in `k`, there is no symmetric one. At the one element
    `s = (0 1; −1 0)` the `(0,0)` entry of the splitting equation is `−1 + z₁₀ + z₀₁ = −1 + 2z₀₁`.
  - `exRep_symSplit`: if `2 ≠ 0`, `z = ½(E₁₂ + E₂₁)` is a symmetric stable complement for every
    `A`, since `E₁₂ − z = ½S`. So the same `σ` separates the two cases exactly at `2`.
  - `siegel_charTwo_padic`: over `ℤ₂` (`PadicInt.p_nonunit` gives `2 = 0` in the residue field).
  - The symmetric splittings are what the Siegel walk continues along (`symplectic_step`), and they
    are the `W = ∅`, `e ≥ 1` case of `ResSplitCo`. So the conclusion of `isotropic_ribet_co`
    cannot be strengthened to "non-split" by this walk argument.
- A first sketch by hand (image `GL₂(𝔽₂) ≅ S₃`, before the formalisation) found the same
  phenomenon; the Lean example is simpler, since `s` alone suffices.
- The obstruction is the cokernel of `Δ ↦ Δ − Δᵀ` from equivariant tensors to equivariant
  alternating ones. TauCeti's `finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible`
  (`RepresentationTheory/InvariantForm.lean`) states in its docstring that this map is onto when
  `|G|` is invertible in `k`, by averaging over `G`, in every characteristic. So the obstruction
  needs an image of even order. In the Lean example `s̄` has order `2`; an image of order 3
  (checked by hand) splits coisotropically. The odd-order criterion, for the action twisted by the
  multiplier, is now in Lean (§10).

**Theorem (Lean, `TauTrack/LatticeWalks/CoisoWalk.lean`, standard axioms, no `sorry`).**
`isotropic_ribet_co` takes the hypotheses of `isotropic_ribet` without `2 ≠ 0`, with `J₀`
alternating (zero diagonal) and the plane's index linearly ordered. It gives `IsotropicRibetCo`:
- a lattice of polarisation type `(1, …, 1, ϖᵉ, …, ϖᵉ)`, the same multiplier, and the plane stable
  modulo `ϖ` with the same action on it;
- **no coisotropic stable complement** to the plane (`¬ ResSplitCo`);
- for `e ≥ 1`: the middle link is non-split, or the corner link has **no symmetric splitting**
  (`resSplitCo_of_decouple`).

Also in the file:
- `exists_good_not`: the stopping argument of `exists_good_not_split` for any continuation predicate.
- `resSplit_of_resSplitCo`: coisotropic splitting implies splitting, so the conclusion of §7 is
  the stronger one when `2 ≠ 0`. There the averaging in `iso_step` turns any residual complement
  into a coisotropic one, so the two conclusions agree. This is shown in the proof of `iso_step`,
  not as a separate lemma.
- Witnesses with no condition on `2`: `isotropic_ribet_co_witness` (the congruence monoid of any
  isotropic plane, `J₀` alternating) and `isotropic_ribet_co_witness_genusThree` (`GSp₆`, `r = 2`,
  including the `2`-adic case).

**Search (5 Dec 2026).**
- semantic search over Mathlib, two queries. For the quadratic form of an alternating matrix it found only
  `LinearMap.BilinForm.IsAlt.self_eq_zero` (bilinear forms, not matrices). For the inverse of an
  alternating matrix it found nothing, only transpose and invertibility lemmas.
- grep for `upperPart`, `IsAlt` in Mathlib's `LinearAlgebra/Matrix` and in `tau-track/TauTrack`:
  nothing.
- grep for `IsAlt`, `upperPart`, `strictUpper`, `alternating` and `inv…alt` in TauCeti: the
  invariant-forms result above, and unrelated alternating-group and alternating-map files.

**Open.**
- The characteristic-2 example is formalised (`LatticeWalks/SiegelCharTwo.lean`, above). The odd-order
  criterion is done in §10.

## 10. The odd-order criterion (5 Dec 2026)

**Theorem (Lean, `TauTrack/LatticeWalks/OddOrder.lean`, standard axioms, no `sorry`).**
`isotropic_ribet_of_card`. Take the hypotheses of `isotropic_ribet_co` (every residue
characteristic). Suppose the residual action on the plane and the residual multiplier factor
through a finite group `Γ` of order invertible in `k`:
- `ρ̄₁₁(g) = α(π g)` and `ν̄(g) = μ(π g)`;
- `π : G → Γ` is onto, and `α : Γ → M_r(k)`, `μ : Γ → k^×` are homomorphisms.

Then the lattice of `isotropic_ribet_co` has **non-split** reduction (`¬ ResSplit σ`). When
`2 = 0` in `k`, this asks for `Γ` of odd order (`isotropic_ribet_of_odd`).

**Why.** If `(ξ ζ)` is a stable complement on the final lattice:
- `corner_step` gives a second one, `(ξ ζᵀ + ϖ̄ᵉq)` with `q = ξJ̄₀⁻¹ξᵀ`.
- Their plane columns differ by `Δ = ζ − ζᵀ − ϖ̄ᵉq`. Subtracting the two splitting equations
  gives `ᾱΔ = Δδ̄`. With `ᾱᵀδ̄ = ν̄` (`para_rel`), this is `ᾱΔᾱᵀ = ν̄Δ`.
- `Δ` is alternating: it is skew, and its diagonal is `−ϖ̄ᵉqᵢᵢ = 0` (`diag_quad_alt`).
- Averaging with a multiplier (`exists_equivariant_sub_transpose`). Write `Δ = U − Uᵀ`, with `U`
  the strictly upper part, and set `Y = |Γ|⁻¹ Σ_γ μ(γ)⁻¹α(γ)Uα(γ)ᵀ`.
  - Re-indexing `γ ↦ gγ` gives `α(g)Yα(g)ᵀ = μ(g)Y`.
  - `Y − Yᵀ = |Γ|⁻¹ Σ_γ μ(γ)⁻¹μ(γ)Δ = Δ`.
  - Neither `½` nor any inverse of `α(γ)` is used.
- Then `ᾱY = Yδ̄`. So `(ξ ζ − Y)` is still a stable complement, with
  `(ζ − Y) − (ζ − Y)ᵀ = ϖ̄ᵉq`: it is coisotropic. This contradicts `¬ ResSplitCo`
  (`resSplitCo_of_resSplit`, with the field step in `exists_co_of_two`).

**What enters `Γ`.** Only the action on the plane and the multiplier. The middle block `D̄₀` and the
corner do not appear in the equation for `Δ`.
- Witness: `isoMonoidOne`, the congruence monoid with `ρ̄₁₁ = 1`, with `Γ` trivial
  (`isotropic_ribet_of_card_witness`, `…_genusThree`). Its residual image contains `Sp(W)(k)` and
  the unipotent radical, which have even order in characteristic 2.
- The example of §9 is consistent with the criterion: its plane action is all of `GL₂(k)`,
  which has even order when `2 = 0`.
- For a line (`r = 1`, Klingen) `Δ` is a `1 × 1` alternating matrix, so `Δ = 0` with no averaging.
  This is why `klingen_ribet` (§6) needed no condition on `2`.

**Classical link.** The obstruction is the cokernel of `Y ↦ Y − Yᵀ` from `Γ`-equivariant matrices
to equivariant alternating ones. Averaging kills it when `|Γ|` is invertible, as in Maschke's
theorem. Without the multiplier this is TauCeti's `Representation.exists_mem_invariantForms_sub_flip_eq`
(bilinear forms). Mathlib's `Representation.averageMap` is the general averaging operator. The
twist by `μ` is what the similitude multiplier needs. Our walk reached this classical vanishing
through the corner link of §9.

**Also changed.** `LatticeWalks/CoisoWalk.lean`: `IsotropicRibetCo` is now `∃ e P σ, IsotropicRibetCoAt …`.
The per-`g` clause adds `σ₂₁ = ϖᵉC'` with `C̄' = 0`, which the corner step needs.

**Search (5 Dec 2026).**
- semantic search, averaging over a finite group: Mathlib `Representation.averageMap`,
  `averageMap_invariant`, `GroupAlgebra.average`. These are for linear representations, with no
  multiplier and no matrix action `Y ↦ αYαᵀ`.
- semantic search, "alternating = `B − B.flip`": only the `IsAlt` lemmas.
- grep in TauCeti: `exists_mem_invariantForms_sub_flip_eq` (untwisted, above).
- grep in `tau-track/TauTrack` for `averageMap` and `Equiv.mulLeft`: only `Zeta12/Twists.lean`,
  which uses it for character sums, unrelated.

**Open.**
- The chaining corollaries of §8.

## 11. Corollaries: Galois form, diagonal and CM planes, lines; the link with `ℚ(ζ₁₂)` (5 Dec 2026)

**Lean (`TauTrack/LatticeWalks/OddOrder.lean`, standard axioms, no `sorry`).** `H` is a group (a Galois
group), `ν : H → Oˣ` a character, and in the Galois forms `K[ρ(H)] = M(K)`.
- `isotropic_ribet_of_hom`: the criterion through any homomorphism `φ : H → Γ'` to a finite
  group. Only the order of the **image** of `φ` has to be invertible in `k`.
- `planeRes`, `planeImage`: the residual plane action is multiplicative because `C̄ = 0`. So
  `g ↦ (ρ̄₁₁(g), ν̄(g))` is a homomorphism to `GL_I(k) × kˣ`.
- `isotropic_ribet_galois`: **Galois form.** Suppose the residue field is finite, so the residual
  image is automatically finite, and `p = char k` does not divide the order of the image of the
  plane and the multiplier. Then the final lattice is **non-split**, `p = 2` included.
- `isotropic_ribet_diagonal`: if the residual action on the plane is **diagonal** (a sum of
  characters), there is no condition at all. Characters land in `kˣ`, and
  `|(kˣ)^r × kˣ| = (q − 1)^{r+1}` is `±1` in `k` (`natCast_card_diag_ne_zero`).
- `isotropic_ribet_field`: if the plane is a line over a finite field `k'` (`ι : k' → M_r(k)`) and
  the residual action is a character `H → k'ˣ`, there is again no condition: `(q' − 1)(q − 1)` is
  `1` in `k`. This is the shape of complex multiplication at an inert prime (a nonsplit Cartan).
- `resSplitCo_of_resSplit_subsingleton`, `isotropic_ribet_subsingleton`: for a **line** every
  stable complement is already coisotropic. `ζ − ζᵀ = 0`, and `ξJ̄₀⁻¹ξᵀ` has zero diagonal. So the
  conclusion is non-split over any residue field, finite or not; this is the reason inside
  `klingen_ribet` (§6).

**Reading.** The criterion only matters at `p = 2`; for odd `p`, §7 already gives non-split. A
plane action through a torus (split or nonsplit Cartan) always has image of order prime to `p`,
while a unipotent or ramified part can carry a `p`-part. The example of §9 has plane image
`GL₂(𝔽₂) ≅ S₃`, of order 6, and is exactly where the conclusion must stay weaker.

**The link with the `ℚ(ζ₁₂)` table** (an unpublished working note; not formalised).
- In the table, `χ₋₄(ℓ)` and `χ₋₃(ℓ)` record how `ℓ` splits in the two CM fields: `+1` split,
  `−1` inert, `0` ramified.
- Over its CM field, the residual representation of a CM curve lands in `(O_K/ℓ)ˣ`, since Galois
  commutes with the CM action.
  - Split `ℓ` gives a diagonal plane (`isotropic_ribet_diagonal`).
  - Inert `ℓ` gives a line over `𝔽_{ℓ²}` (`isotropic_ribet_field`).
  - Ramified `ℓ` gives `(𝔽_ℓ[ε]/ε²)ˣ`, of order `ℓ(ℓ − 1)`, which has an `ℓ`-part.

  | `ℓ` | `E_i` (`ℚ(i)`, `χ₋₄`) | `E_ρ` (`ℚ(√−3)`, `χ₋₃`) |
  |---|---|---|
  | 2 | ramified: `(ℤ[i]/2)ˣ` has order 2, but `E_i[2]` is trivial (`x³ − x = x(x − 1)(x + 1)`) | inert: `𝔽₄ˣ`, order 3, **odd** |
  | 3 | inert: `𝔽₉ˣ`, order 8, prime to 3 | ramified: order 6, divisible by 3 |

- At `ℓ = 2`, the one prime where the criterion adds anything, both CM curves give plane images of
  odd order over their CM fields.
  - `E_i[2]` is trivial already over `ℚ`.
  - `E_ρ[2]` (27a3, `y = −1/2`, `4x³ + 1 = 0`) has image `GL₂(𝔽₂) ≅ S₃` over `ℚ`. That is the same
    group as in the §9 example, where the conclusion cannot be strengthened.
  - Over the `χ₋₃` field `ℚ(√−3)`, `x³ + 1/4` stays irreducible, so the image
    is `𝔽₄ˣ ≅ C₃`. `isotropic_ribet_field` (with `k' = 𝔽₄`, `k = 𝔽₂`) then applies. Both are in
    Lean in §12.
- So base change along a row of the table removes exactly the even part that blocks the stronger
  conclusion at `2`. This is a structural statement about residual plane actions. It asserts no
  particular congruence of Galois representations.
- Over `ℚ`, `H¹(E_i) ⊕ H¹(E_ρ)` has no stable isotropic plane (each summand is non-degenerate).
  Over `ℚ(ζ₁₂)`, both summands split into Hecke characters, and one eigenline from each spans a
  Lagrangian with diagonal action `(ψ_i, ψ_ρ)`. `ℚ(ζ₁₂)` is the smallest field of the table where
  that happens.

**Not formalised.**
- Galois images of `E_i[ℓ]` and `E_ρ[ℓ]` for `ℓ ≥ 3` (`E_ρ[2]` is §12). The Frobenius
  on `E_ρ × E_ρ` is modelled (`GaloisRho.frobClassRho`).
- A witness for the Galois forms: a group with `K[ρ(H)] = M(K)` whose reduction has the required
  shape. The hom and card forms have the witnesses of §10.

## 12. The `2`-torsion of `E_ρ`: `S₃` over `ℚ`, `C₃` over `ℚ(√−3)`, and Ribet's lemma at `2` (5 Dec 2026)

**Lean (`TauTrack/LatticeWalks/RhoTwoTorsion.lean`, standard axioms, no `sorry`).** `E_ρ` is 27a3,
`y² + y = x³` (`curve27a3` of S52), with complex multiplication by `ℤ[ρ]`.
- **The points of order two** (over every field). On the curve `4x³ + 1 = (2y + 1)²`
  (`four_cube_add_one`), and `−(x, y) = (x, −y − 1)`. So `(x, y)` has order two iff `4x³ + 1 = 0`
  (`neg_some_eq_self_iff`), and then `y = −1/2` (`two_y_add_one`).
- **Over `ℚ` the image is `S₃`.**
  - `−1/4` is not a rational cube: its `2`-adic valuation `−2` is prime to `3` (`not_cube_rat`).
    So `X³ + 1/4` is irreducible (`irreducible_twoCubic`).
  - It has one real root and two non-real ones, and Mathlib's
    `galActionHom_bijective_of_prime_degree'` makes the Galois action on the three complex roots
    all of `S₃` (`galActionHom_twoCubic_bijective`, `card_gal_twoCubic`: order `6`).
- **Over `ℚ(√−3) = ℚ(ζ₃)` the image is `C₃`.**
  - `−1/4` is not a cube in `ℚ(ζ₃)`: the norm of a cube root would be a rational cube root of
    `(−1/4)² = 1/16`, whose `2`-adic valuation is `−4` (`not_cube_K3`).
  - `ℚ(ζ₃)` contains the cube roots of unity, so Mathlib's Kummer theory applies. The Galois group
    is `ℤ/3` (`galK3Equiv`, `card_gal_twoCubic_K3`). Every automorphism multiplies all three
    roots by **one** cube root of unity `η ∈ ℚ(ζ₃)` (`gal_K3_root`, from
    `autEquivRootsOfUnity_smul`).
- **That multiplication is the complex multiplication.**
  - `[η] : (x, y) ↦ (ηx, y)` preserves the curve when `η³ = 1` (`equation_cm`). This is the map
    `cmRho` of `Zeta12/GaloisRho.lean`.
  - On the points of order two, `(x, y) + (ηx, y) = (η²x, y)` (`add_cm`, by Mathlib's chord
    formula: the slope is `0`, and `x + ηx + η²x = 0`).
  - So in the basis `(P, [η]P)` of `E_ρ[2]`, `[η]` has matrix `c = [[0, 1], [1, 1]]` (`cMat`),
    with `c² = c + 1` (`cMat_mul_self`) and `c³ = 1` in characteristic `2` (`cMat_pow_three`).
  - Over `ℚ(√−3)` the Galois image therefore lies in the commutant of `c`. That commutant is
    `{a + bc}` (`mul_cMat_comm_iff`), which is `𝔽₄` over `𝔽₂`.
- **Ribet's lemma at `2` for a CM plane** (`isotropic_ribet_cm_two`).
  - Hypotheses: a two-dimensional isotropic plane, a finite residue field of characteristic `2`,
    and a residual plane action commuting with `c`.
  - Conclusion: the lattice of `isotropic_ribet_co` has **non-split** reduction.
  - Proof: in characteristic `2` neither the commutant of `c` (`eq_one_of_comm_cMat`: from
    `M = a + bc` and `M² = 1`, `b² = 0` and `(a − 1)² = 0`) nor `kˣ`
    (`units_eq_one_of_mul_self`) has an involution. By Cauchy the image of the plane and the
    multiplier has odd order (`not_two_dvd_card`), and `isotropic_ribet_galois` applies.

**Reading.**
- The obstruction at `2` found in §9 has image `GL₂(𝔽₂) ≅ S₃`. The `2`-torsion of `E_ρ` over `ℚ`
  has exactly that image. Base change to the `χ₋₃` field of the `ℚ(ζ₁₂)` table cuts it to the
  rotation subgroup `C₃`, generated by the complex multiplication, and there Ribet's lemma holds
  in full.
- The sign character `S₃ → {±1}` cuts out the discriminant field. `disc(X³ + 1/4) = −27/16`, so
  that field is `ℚ(√−27) = ℚ(√−3)`, and **the sign of the `2`-torsion representation is `χ₋₃`**,
  the table's own row. Complex conjugation is one of the transpositions (the one real root;
  `galActionHom_bijective_of_prime_degree'` uses it). The discriminant identity is classical and
  not stated in Lean; the Lean content is the order `3` over `ℚ(√−3)`.

**Links that reached classical results.**
- `−1/4 = (−∛2/2)³`, so the field of `2`-torsion is `ℚ(∛2, ζ₃)`, the splitting field of `X³ − 2`.
  Its Galois group is the classical `S₃` of a pure cubic field.
- The S52/S56 `2`-descent of 27a3 (`ParityDescent/Sha27Two.lean`: `Ш(27a3)[2] = 0`) works in the étale
  algebra of the same cubic, `ℚ[T]/(T³ + 1/4)`. Irreducibility (`irreducible_twoCubic`) says that
  algebra is the field `ℚ(∛2)`.
- S56's `eval_Ψ₂Sq_E27Q` uses the same `4x³ + 1` with its one real root for the real period
  `Ω = √3·Γ(1/3)³/(2π)`.

**Not formalised.**
- `Gal(ℚ̄/ℚ) → GL(E_ρ[2])` as a representation on the points: the Lean statements are on the roots
  of `X³ + 1/4` and on the group law separately.
- A witness of `isotropic_ribet_cm_two` with `K[ρ(H)] = M(K)` (as for the other Galois forms,
  §11).

