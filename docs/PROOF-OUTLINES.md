# Proof outlines

One short outline per formal result, so the machinery can be followed without reading Lean.
Newest track first.

**"Not proved" lists.** Each result ends with what a reader might assume it covers but it does
not. The list is scoped to that result, not to the roadmap. From 17 Nov 2026 each item carries a
tag: `[S31(b)]` and the like for a roadmap row in `ROADMAP.md`, or `[not on the roadmap]`.
Earlier lists are untagged.

## Siegel track (`tau-track/TauTrack/Siegel/`)

### S1. The symplectic group acts on the Siegel upper half-space (`Basic.lean`, 11 Nov 2026)

Statement. `ℍ_n` = symmetric complex `n × n` matrices `Z` with `Im Z` positive definite. For a
real symplectic `M = (A B; C D)`: `CZ + D` is invertible, `M·Z = (AZ + B)(CZ + D)⁻¹` is in `ℍ_n`,
`1·Z = Z`, `(MN)·Z = M·(N·Z)`.

1. **One identity.** Write `P = AZ + B`, `Q = CZ + D`. The symplectic relations `AᵀC = CᵀA`,
   `BᵀD = DᵀB`, `AᵀD − CᵀB = 1` give `QᴴP − PᴴQ = Z − Zᴴ` (`key_conjTranspose`), and for
   symmetric `Z` also `QᵀP = PᵀQ` (`key_transpose`). Both are expansions of the products.
2. **Invertibility.** If `Qv = 0` then `vᴴ(QᴴP − PᴴQ)v = 0`, so `vᴴ(Im Z)v = 0`, so `v = 0`.
3. **Symmetry of `M·Z`.** From `QᵀP = PᵀQ`, multiply by `Q⁻ᵀ` on the left and `Q⁻¹` on the right.
4. **Imaginary part.** `Im(M·Z) = Q⁻ᴴ (Im Z) Q⁻¹` (`imH_act`), from step 1. A positive definite
   matrix conjugated by an invertible one is positive definite.
5. **Real versus complex.** `Im Z` is a real matrix; steps 2 and 4 use it as a complex Hermitian
   matrix. `posDef_cx_iff` shows the two notions of positive definite agree (split a complex
   vector into real and imaginary parts; the cross terms cancel by symmetry).
6. **Action law.** For the product `MN`: `P_{MN}(Z) = P_M(N·Z)·Q_N(Z)` and
   `Q_{MN}(Z) = Q_M(N·Z)·Q_N(Z)` (`num_mul`, `den_mul`, block multiplication). Divide.

Sources. Mathlib: `Matrix.symplecticGroup`, `fromBlocks_mem_iff` (the three block relations),
`Matrix.PosDef`. Checked elsewhere: Cobord/ZetaThetaFunctions has the same action (Lean
v4.33.0-rc1, no licence file, so not used).

### S2. Siegel modular forms: the definition (`Form.lean`, 11 Nov 2026)

Definitions.
- `j(M, Z) = det(CZ + D)`.
- `(F ∣[k] M)(Z) = j(M, Z)^(−k) · F(M·Z)` for `M ∈ Sp(2n, ℝ)`.
- `F` is **holomorphic** when `X ↦ F((X + Xᵀ)/2)` is complex differentiable on the set of all
  square matrices `X` whose symmetric part lies in `ℍ_n`. That set is open, and `(X + Xᵀ)/2` is a
  linear retraction onto symmetric matrices, so this is holomorphy in the `n(n+1)/2` coordinates.
- `F` is **bounded at infinity** when it is bounded on some region `Im Z ≥ c·1`.
- `SiegelModularForm n k`: holomorphic, `F ∣[k] γ = F` for all `γ ∈ Sp(2n, ℤ)`, bounded at
  infinity.

Proved.
1. **Cocycle.** `j(MN, Z) = j(M, N·Z) · j(N, Z)`: determinant of `den_mul` from S1.
2. **Slash is a right action.** `F ∣ (MN) = (F ∣ M) ∣ N`, from the cocycle and the action law.
   Registered as Mathlib's `SlashAction`.
3. **Weights add.** `(FG) ∣[k+l] M = (F ∣[k] M)(G ∣[l] M)`. So forms of weight `k` are closed
   under sums and scalars, products land in weight `k + l`, constants have weight `0`.
4. **The domain is open** (`isOpen_domain`): preimage of the open cone of positive definite
   matrices (TauCeti `Matrix.isOpen_setOfPred_posDef_selfAdjoint`) under `X ↦ Im((X + Xᵀ)/2)`.
5. **Transformation law** `F(γ·Z) = det(CZ + D)^k F(Z)` (`map_smul`).

Not proved: boundedness on *every* region `Im Z ≥ c·1` (equivalent for invariant holomorphic
`F`; for `n ≥ 2` it is Koecher's principle); that `F ∣ M` is holomorphic for real `M`.

### S2, degree one: Siegel modular forms are modular forms (`DegreeOne.lean`, 11 Nov 2026)

Statement. Every `F : SiegelModularForm (Fin 1) k` gives a Mathlib `ModularForm 𝒮ℒ k` with the
same values, and conversely (`exists_modularForm`, `exists_siegelModularForm`).

1. **Points.** `z ↦ (z)` identifies `ℍ` with `ℍ_1` (a `1 × 1` real matrix is positive definite
   exactly when its entry is positive).
2. **Groups.** `(a b; c d) ↦` the block matrix with `1 × 1` blocks maps `SL(2, ℤ)` into
   `Sp(2, ℤ)`; it is onto because the third block relation is `ad − bc = 1`.
3. **Actions agree.** `(AZ + B)(CZ + D)⁻¹ = (az + b)/(cz + d)` and `det(CZ + D) = cz + d`.
4. **Invariance.** Translate `F(γ·Z) = j^k F(Z)` into Mathlib's `f ∣[k] γ = f`, and back.
5. **Holomorphy.** Mathlib: `f` is holomorphic iff `f ∘ ofComplex` is differentiable on
   `{Im z > 0}`. Compose with the linear maps `w ↦ (w)` and `X ↦ X₀₀`.
6. **Boundedness.** `Im Z ≥ c·1` reads `Im z ≥ c`; Mathlib's `IsBoundedAtImInfty` is "bounded on
   some `Im z ≥ A`". At level one every cusp is a translate of `∞` and `f` is invariant
   (Mathlib `OnePoint.isBoundedAt_iff_forall_SL2Z`).

Example (`Examples.lean`). The theta series of an even unimodular lattice of rank `2k` is a
Siegel modular form of degree one and weight `k`: TauCeti's `ZLattice.thetaForm` plus the
comparison.

### S3 (first half). The theta series of a lattice in degree n (`Theta.lean`, 11 Nov 2026)

Definition. `L` a discrete subgroup of a Euclidean space, `x = (x_i)` in `Lⁿ`,
`G(x) = (⟪x_i, x_j⟫)`. `Θ_L(Z) = ∑_{x ∈ Lⁿ} exp(πi·tr(G(x) Z))`, for any complex matrix `Z`.

**Convergence** (`summable_norm_thetaTerm`, `norm_siegelTheta_le`), for `Im Z` positive definite.

1. `|exp(πi·tr(G Z))| = exp(−π·tr(G·Im Z))`.
2. The trace of a product of two positive semidefinite matrices is `≥ 0` (write the second as
   `BᵀB`; then the trace is that of `B G Bᵀ`, which is positive semidefinite).
3. So if `Im Z − c·1 ≥ 0` then `tr(G·Im Z) ≥ c·tr G = c·∑‖x_i‖²`, and each term is at most
   `∏_i exp(−πc‖x_i‖²)`.
4. A positive definite `Y` has `Y − c·1 ≥ 0` for some `c > 0` (the positive definite cone is
   open: TauCeti).
5. `∑_{v ∈ L} exp(−πc‖v‖²)` converges (TauCeti `summable_exp_neg_mul_norm_add_sq`), and a
   product of `n` convergent nonnegative series converges over `Lⁿ` (`summable_pi_prod`: bound
   each finite partial sum by the product of the full sums).
6. The bound in 3 depends only on `c`: `Θ` is bounded on each region `Im Z ≥ c·1`, `c > 0`.

**Translation** (`siegelTheta_add_int`), `L` even, `S` symmetric integral: `Θ(Z + S) = Θ(Z)`.

1. For even `L`, `G(x)` is integral, symmetric, with even diagonal (TauCeti: even ⇒ integral).
2. `∑_{i,j} S_ij G_ij` is even: modulo 2 the off-diagonal terms cancel in pairs `(i,j), (j,i)`
   and the diagonal terms vanish.
3. So `exp(πi·tr(G S)) = 1`, term by term. No convergence needed.

**Change of basis** (`siegelTheta_conj_int`), `U` in `GL(n, ℤ)`: `Θ(U Z Uᵀ) = Θ(Z)`.

1. `x ↦ xU`, `(xU)_j = ∑_i U_ij x_i`, is a bijection of `Lⁿ` (inverse `x ↦ xU⁻¹`).
2. `G(xU) = Uᵀ G(x) U`, and `tr(Uᵀ G U Z) = tr(G · U Z Uᵀ)`.
3. Reindex the sum. No convergence needed.

**Product formulas** (the composition used in the original investigation).

- `siegelTheta_fromBlocks`: `Θ^{(n+m)}(diag(Z₁, Z₂)) = Θ^{(n)}(Z₁)·Θ^{(m)}(Z₂)`. A tuple indexed
  by `n ⊔ m` is a pair of tuples; the trace against a block diagonal matrix only sees the two
  diagonal blocks of the Gram matrix; product of absolutely convergent series.
- `siegelTheta_orthSum`: `Θ_{L ⊕ M}(Z) = Θ_L(Z)·Θ_M(Z)` in every degree. The Gram matrix of a
  tuple in `L ⊕ M` is the sum of the Gram matrices of its components.
- `siegelTheta_m1`: in degree one `Θ_L` is TauCeti's `ZLattice.thetaSeries L`.
- `siegelTheta_E8_diag` (`Examples.lean`): `Θ^{(2)}_{E8}(diag(τ₁, τ₂)) = E₄(τ₁)·E₄(τ₂)`. From the
  first and third lines and TauCeti's `Θ_{E8} = E₄`. This is the identity the original
  investigation checked numerically to `1e−15` (`Fugue/02-threads/architecture.md` §5).

**Holomorphy and boundedness** (`ThetaHolomorphic.lean`: `isHolomorphic_siegelTheta`,
`isBoundedAtInfinity_siegelTheta`).

1. `tr(G X) = tr(G Xᵀ)` for symmetric `G`, so `Θ(X) = Θ((X + Xᵀ)/2)` for every square `X`: the
   series is already defined on all matrices and only sees the symmetric part.
2. The term is `exp(πi·ℓ(X))` with `ℓ(X) = tr(G X)` linear, so its derivative is the term times
   `πi·ℓ`, and `‖ℓ‖ ≤ ∑|G_ij| ≤ |n|·t`, `t = ∑‖x_i‖²` (Cauchy–Schwarz).
3. On `Im X ≥ c·1` the derivative has norm `≤ π|n|·t·e^{−πct} ≤ const·e^{−πct/2}`
   (`t·e^{−2bt} ≤ b⁻¹e^{−bt}`), which is summable over `Lⁿ` as before.
4. Around any point choose `c` and a ball on which `Im X − c·1` stays positive definite; apply
   Mathlib's term-by-term differentiation on the ball (`hasFDerivAt_tsum_of_isPreconnected`).
5. Boundedness: the bound of the convergence step with `c = 1`.

Not yet proved: the inversion `Z ↦ −Z⁻¹`; generation of `Sp(2n, ℤ)`. Until those are done `Θ_L`
is not yet a `SiegelModularForm` for `n ≥ 2`; the only missing field is invariance under all of
`Sp(2n, ℤ)`.

### S3(c), first two steps. Inversion on scalar multiples of real matrices (`ThetaInversion.lean`, 12 Nov 2026)

Statement (`siegelTheta_inversion_smul`): `L` unimodular of rank `2k`, `R S = S R = 1` real,
`τ ∈ ℍ`:

  `Θ_L(−τ⁻¹·RᵀR) = |det S|^{2k}·(−i)^{nk}·τ^{nk}·Θ_L(τ·SSᵀ)`.

With `Z = τ·SSᵀ` this is `Θ_L(−Z⁻¹) = det(−iZ)^k·Θ_L(Z)`. It covers every `Z = τ·Y`, `Y` real
positive definite, in particular the whole "imaginary axis" `Z = iY`.

| Step | Result | Outline |
|---|---|---|
| 1 | `piLattice L` = `Lⁿ` in `PiLp 2 (n → E)`; `dual_piLattice`: `(Lⁿ)^∨ = (L^∨)ⁿ` | Inner product on the sum is the sum of inner products; test against tuples supported at one index |
| 2 | `isUnimodular_piLattice` | From 1. TauCeti then gives discreteness, full rank and covolume 1 for free (`IsUnimodular.covolume_eq_one`) |
| 3 | `mix R : x ↦ (∑_j R_{ij} x_j)_i`; `mix (RS) = mix R ∘ mix S`; `inner_mix`: adjoint of `mix R` is `mix Rᵀ` | Direct |
| 4 | `norm_mix_sq`: `‖mix R x‖² = tr(G(x)·RᵀR)` | From 3 |
| 5 | `det_mix`: `det(mix R) = (det R)^{dim E}` | In coordinates of a basis of `E`, `mix R` is `dim E` independent copies of `R` (`LinearMap.det_conj`, `LinearMap.det_pi`) |
| 6 | `thetaSeries_comap_mix`: the degree-one theta series of the lattice `mix R (Lⁿ)` at `τ` equals `Θ_L(τ·RᵀR)` | Reindex by `x ↦ mix R x`, then 4 |
| 7 | the inversion | TauCeti `thetaSeries_S_smul` for the lattice `mix R (Lⁿ)` of rank `2nk`; its dual is `mix Sᵀ (Lⁿ)` (TauCeti `dual_comap_continuousLinearEquiv` + 1 + 3); its covolume is `|det S|^{−2k}` (TauCeti `covolume_comap_continuousLinearEquiv` + 2 + 5) |

### S3(c), completed. Inversion on all of `ℍ_n` (`ThetaInversionGeneral.lean`, 12 Nov 2026)

`siegelTheta_inversion`: `L` unimodular of rank `2k`, `Z ∈ ℍ_n`:
`Θ_L(−Z⁻¹) = (−i)^{nk}·det(Z)^k·Θ_L(Z)`.
`siegelTheta_act_J`: `L` even unimodular: `Θ_L(J·Z) = det(Z)^k·Θ_L(Z)`.

| Step | Result | Outline |
|---|---|---|
| 1 | `exists_mul_transpose_of_posDef`: `Y > 0` real is `S Sᵀ`, `S` invertible | `S = √Y` (`CFC.sqrt`), symmetric, `det S² = det Y ≠ 0` |
| 2 | `siegelTheta_inversion_imag`: `Θ(iY⁻¹) = det(Y)^k Θ(iY)` | `siegelTheta_inversion_smul` at `τ = i` (fixed by `S`); `(−i·i)^{nk} = 1`, `|det S|^{2k} = det(Y)^k` |
| 3 | `IsSiegel.neg_inv`, `IsSiegel.det_ne_zero` | `−Z⁻¹ = J·Z` and S1 |
| 4 | `differentiableAt_det`, `differentiableAt_inv_apply`: determinant and inverse of a matrix with holomorphic entries (one variable) | Leibniz formula; inverse = adjugate/det, adjugate entries are determinants |
| 5 | path `Z_s = s·Re Z + i·Im Z`; `pathSet Z = {s : Z_s ∈ ℍ_n}` is open and convex, contains `0` and `1` | `Im Z_s = Im(s)·Re Z + Im Z`; positive definite matrices form an open convex cone |
| 6 | both sides are holomorphic in `s` on `pathSet Z` | `differentiableOn_siegelTheta` composed with 4 and 5 |
| 7 | they agree at `s = it`, `t` real | `Z_{it} = i(t·Re Z + Im Z)`, then 2 |
| 8 | the inversion | identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) at the accumulation point `0`, evaluated at `s = 1` |
| 9 | even case | TauCeti `IsEven.eight_dvd_finrank`: `4 ∣ k`, so `(−i)^{nk} = 1` |

### S3(d), reduced to one classical theorem (`ThetaForm.lean`, 12 Nov 2026; the theorem is now proved, see below)

| Result | Outline |
|---|---|
| `slash_gJ`: `Θ_L ∣_k J = Θ_L` | `j(J, Z) = det Z` and the inversion |
| `slash_gT`: `Θ_L ∣_k (1 S; 0 1) = Θ_L`, `S` symmetric integral | `j = 1`, `siegelTheta_add_int` |
| `slash_gU`: `Θ_L ∣_k (U 0; 0 Vᵀ) = Θ_L`, `UV = VU = 1` integral | `j = det V = ±1`, `k` even, `siegelTheta_conj_int` |
| `slash_thetaFun_of_mem`: invariance under `standardSubgroup n`, the subgroup these generate | The invariant elements form a subgroup (`slash_mul`); `Subgroup.closure_induction` |
| `thetaForm … (hgen : standardSubgroup n = ⊤) : SiegelModularForm n k` | holomorphy + boundedness (earlier) + the line above |

**The one missing statement:** `standardSubgroup n = ⊤`, i.e. `Sp(2n, ℤ)` is generated by `J`,
the translations and the image of `GL(n, ℤ)`. Not found in Mathlib or TauCeti (searched the
symplectic group files; CFSG, Stacks, Weil not yet searched for it). Classical proof: Euclidean
algorithm on the first column, induction on `n` (e.g. Freitag, *Siegelsche Modulfunktionen*,
A 5.4; Klingen, Ch. 1 — references from memory, to be checked). TauCeti's
`SymplecticGroup/BlockSucc.lean` (embedding `Sp(2n) → Sp(2n+2)` and its image) is the right tool
for the induction step.

Found in passing, relevant to the author's later directions: TauCeti has `Geometry/Toric`
(fans, star subdivision) and `CliffordAlgebra/Spin`, `RepresentationTheory/Spin`. So the
roadmap's "no toric geometry" does not hold for TauCeti; to be surveyed for S7(d).

### S3(d), completed. `Sp(2n, ℤ)` is generated by `J`, translations and `GL(n, ℤ)` (`Generation.lean`, 13 Nov 2026)

**Statement.** `standardSubgroup_eq_top`: the subgroup generated by `J = (0 −1; 1 0)`, the
translations `(1 S; 0 1)` (`S` symmetric) and the matrices `(U 0; 0 U⁻ᵀ)` (`U ∈ GL(n, ℤ)`) is all
of `Sp(2n, ℤ)`. Hence (`ThetaModular.lean`) `thetaModularForm : SiegelModularForm n k` for every
even unimodular lattice of rank `2k`, with no hypothesis; `siegelTheta_smul` is the transformation
law under every `γ ∈ Sp(2n, ℤ)`; `thetaE8 n : SiegelModularForm n 4`.

Write `e_j` for the `j`-th basis vector of the first half of `ℤⁿ ⊕ ℤⁿ`, `H` for the generated
subgroup. No induction on `n`: the induction is on a set `s` of "frozen" indices.

| Step | Outline |
|---|---|
| Claim | every `M ∈ Sp(2n, ℤ)` with `M e_j = e_j` for all `j ∈ s` lies in `H`. The theorem is the case `s = ∅` |
| `s` = everything | then `M = (1 B; 0 D)`; the symplectic relations give `D = 1`, `B` symmetric, so `M` is a translation |
| Step | pick `i ∉ s`, `v = M e_i = (a, c)`. Find `h ∈ H` fixing the `e_j` (`j ∈ s`) with `h v = e_i`; then `hM` fixes one more basis vector |
| `c_j = 0` on `s` | `M` preserves the symplectic form and fixes `e_j` |
| Phase 1: `c ↦ 0` | for each `k ∉ s`, Euclid's algorithm on the pair `(a_k, c_k)`, using `(1 tE_kk; 0 1)` and `(1 0; tE_kk 1) = J·(1 −tE_kk; 0 1)·J⁻¹`; these touch coordinate `k` only |
| Bezout certificate | row `i` of the inverse of the current matrix gives `w` with `w·a = 1`, `w_j = 0` on `s`: the entries of `a` outside `s` have gcd 1 |
| Phase 2: `a ↦ e_i` | descent on `∑_{k ∉ s} |a_k|` by `x ↦ x + x_l·c` (a unit of `M_n(ℤ)` when `c_l = 0`): subtract the smaller entry from the larger until one entry outside `s` is left; it is `±1` by the certificate; move it to position `i`, fix the sign, clear the rest |

Written from this plan, then checked: builds, no `sorry`, standard
axioms only. Not found in Mathlib, TauCeti (field case only), CFSG, Stacks, Weil or Mordell.

### S12(a), (b). Inversion for any lattice; the Fricke involution on theta series (`ThetaInversionLattice.lean`, 13 Nov 2026)

**Statements.** For a lattice `L` of rank `2k` (not necessarily unimodular or integral), `Z ∈ ℍ_n`:

- `siegelTheta_inversion_lattice`: `Θ_L(−Z⁻¹) = covol(L)^{−n} (−i)^{nk} det(Z)^k Θ_{L^∨}(Z)`.
- `siegelTheta_fricke`: for real `N > 0`,
  `Θ_L(−(NZ)⁻¹) = covol(L)^{−n} (−i)^{nk} N^{nk} det(Z)^k Θ_{L^∨}(NZ)`.
- `covolume_piLattice`: `covol(Lⁿ) = covol(L)ⁿ` (even rank).
- `siegelTheta_I_smul_one`: `Θ_M^{(n)}(i·1) = (∑_{v ∈ M} e^{−π‖v‖²})ⁿ`.

| Step | Outline |
|---|---|
| `Lⁿ` is a lattice | discrete because `Lⁿ → (n → L)` is continuous and injective; spans because each coordinate does |
| Inversion on `τ·Y`, on the axis, on `ℍ_n` | the unimodular proof (S3(c)) with `L^∨` kept on the right and the factor `covol(Lⁿ)⁻¹` kept; the identity theorem needs `Θ_{L^∨}` holomorphic, which holds because `L^∨` is a lattice (TauCeti) |
| `covol(Lⁿ) = covol(L)ⁿ` | at the fixed point `Z = i·1` the degree-`n` inversion reads `g(L)ⁿ = covol(Lⁿ)⁻¹ g(L^∨)ⁿ` and the degree-one inversion (TauCeti) reads `g(L) = covol(L)⁻¹ g(L^∨)`, where `g(M) = ∑_{v ∈ M} e^{−π‖v‖²} > 0`; divide |
| Product at `i·1` | `tr(G(x)) = ∑_i ‖x_i‖²`, so each term is a product over `i`; a product of absolutely convergent series is the series over tuples (TauCeti `prod_tsum_of_summable_norm`) |
| Fricke | the inversion at `N·Z` |

Added 13 Nov 2026: `siegelTheta_smul_lattice` (`Θ_{c·L}(Z) = Θ_L(c²Z)`, by the bijection `v ↦ cv`) and
`siegelTheta_fricke_sqrt` (the Fricke formula with `Θ_{√N·L^∨}(Z)` on the right).
Not proved: `covol(Lⁿ) = covol(L)ⁿ` in odd rank (true, not needed here); the comparison with TauCeti's `W_N` in degree one; that for `L` even of level `N` both
sides are modular forms for `Γ₀^{(n)}(N)`. Standard axioms only.

### S3(c). Original plan for the inversion (11 Nov 2026; carried out 12 Nov 2026, see above)

`L` even unimodular of rank `2k`. A route that needs no Gaussian with a matrix parameter:

1. **Purely imaginary `Z = iY`.** Let `R` be the positive square root of `Y`. The linear map
   `φ_R : Eⁿ → Eⁿ`, `(φ_R x)_i = ∑_j R_ij x_j`, has `‖φ_R x‖² = tr(G(x) Y)`. So
   `Θ_L(iY)` is the *degree-one* theta series at `τ = i` of the lattice `φ_R(Lⁿ)` in `Eⁿ`.
2. **Scalar inversion for that lattice** (TauCeti `ZLattice.thetaSeries_S_smul`, valid for any
   lattice): `Θ_Λ(i) = covol(Λ)⁻¹·Θ_{Λ*}(i)`. Here `covol = det(R)^{2k} = det(Y)^k` and the dual
   is `φ_{R⁻¹}(Lⁿ)` (TauCeti `covolume_comap_continuousLinearEquiv`,
   `dual_comap_continuousLinearEquiv`; `Lⁿ` unimodular because `L` is). Result:
   `Θ_L(iY⁻¹) = det(Y)^k·Θ_L(iY)`.
3. **General `Z = X + iY`.** For `s` in the open convex set `U = {s ∈ ℂ : Y + Im(s)·X > 0}`
   put `Z_s = iY + sX`. Both sides of the identity are holomorphic in `s` on `U`
   (`ThetaHolomorphic.lean`; `det(Z)^k` is a polynomial since the rank is even). They agree
   for `s = it`, `t` real and small, by step 2. `U` is connected and contains `1`: the
   one-variable identity theorem (Mathlib) gives the identity at `s = 1`.

Needed that we do not have yet: `Lⁿ` as a lattice in `PiLp 2 (n → E)` with its covolume and
dual; the map `φ_R`; holomorphy of `Z ↦ Θ(−Z⁻¹)`.

### S4 (theta case). Fourier expansion of the theta series (`ThetaFourier.lean`, 11 Nov 2026)

| Result | Outline |
|---|---|
| `finite_gramL_fiber`: finitely many `x ∈ Lⁿ` have a given Gram matrix `T` | At `Z = i·1` the series converges absolutely and its terms are the constant `e^{−π tr T} ≠ 0` on the fibre; a nonzero constant is summable only over a finite set |
| `siegelTheta_eq_tsum_repNumber`: `Θ_L(Z) = ∑_T r_L(T)·e^{πi tr(TZ)}` | Reindex `Lⁿ` as the disjoint union of the fibres of `x ↦ G(x)` (`Equiv.sigmaFiberEquiv`), sum fibre by fibre (`Summable.tsum_sigma'`); on a fibre the term is constant, so the inner sum is `r_L(T)` times it (`tsum_const`) |
| `repNumber_zero`: `r_L(0) = 1` | `G(x) = 0` forces every `‖x_i‖² = 0` |
| `posSemidef_of_repNumber_ne_zero` | A Gram matrix is positive semidefinite |

The sum is written over all real matrices; `r_L(T) = 0` off the Gram matrices. Consequence for
the cusp-form stage: the constant coefficient of every theta series is `1`, so `Θ_L` is not a
cusp form; cusp forms arise as differences such as `Θ_{E8⊕E8} − Θ_{D16⁺}` (degree 4, Schottky;
stated from memory, to be checked).

The expansion of a *general* Siegel modular form was proved on 15 Nov 2026 (stages A–E below),
and `ThetaCoeff.lean` identifies its coefficients for `Θ_L` with the representation numbers.

### S4, stage A. Periodicity, the `GL(n, ℤ)` law and the contour shift (`Fourier.lean`, 14 Nov 2026)

Target of S4: `F(Z) = ∑_{T ≥ 0} a(T) e^{2πi tr(TZ)}` for every Siegel modular form, absolutely
convergent on `ℍ_n`, with `a(UᵀTU) = det(U)^k a(T)`; and as a consequence `F` is bounded on every
region `Im Z ≥ c·1`, `c > 0` (this unblocks S10(d) and the definition of cusp forms).

Done in stage A:

1. **Periodicity** (`map_add_ci`): `F(Z + S) = F(Z)`, from the generator `(1 S; 0 1)`.
2. **`GL(n, ℤ)` law** (`map_gU`, `smul_gU_val`): `F(U Z Uᵀ) = det(V)^k F(Z)` for `VU = 1`, from
   the generator `(U 0; 0 Vᵀ)`.
3. **Contour shift** (`integral_lineFun_eq`). For `N` symmetric integral and `m ∈ ℤ` put
   `g(w) = F(Z + wN) e^{−2πi m w}` (`lineFun`). It is holomorphic where `Z + wN ∈ ℍ_n`
   (`differentiableAt_lineFun`) and has period 1 (`lineFun_add_one`, by 1). Cauchy's theorem on
   the rectangle `[0,1] × [t₁,t₂]` (Mathlib's `integral_boundary_rect_eq_zero_of_differentiableOn`)
   gives bottom − top + right − left = 0, and right = left by periodicity
   (`integral_eq_of_periodic_of_differentiableOn`). So `∫₀¹ g(x + it) dx` does not depend on `t`.

### S4, stages B–E. The Fourier expansion of a Siegel modular form (15 Nov 2026)

**Statement.** For a Siegel modular form `F` of degree `n` and weight `k` there are numbers
`a(M)`, `M` an integral `n × n` matrix (`SiegelModularForm.coeff`), with

  `F(Z) = ∑_M a(M) e^{πi ⟨M, Z⟩}`,  `⟨M, Z⟩ = ∑ M_ij Z_ij = tr(Mᵀ Z)`,

absolutely convergent on `ℍ_n` (`hasSum_fourier`, `summable_norm_fourier`). `a(M) = 0` unless `M`
is symmetric, positive semidefinite and has even diagonal. With `T = M/2` this is the textbook
`∑_{T ≥ 0 half-integral} a(T) e^{2πi tr(TZ)}`. Consequences: `F` is bounded on every region
`Im Z ≥ c·1`, `c > 0` (`exists_bound_of_pos`); the coefficients are unique
(`coeff_eq_of_hasSum`); `a(Vᵀ M V) = det(V)^k a(M)` for `V ∈ GL(n, ℤ)` (`coeff_conj`).

Files: `TorusLift.lean` and `ParametricRect.lean` (Mathlib only, general), `FourierCoeff.lean`,
`FourierExpansion.lean`, `FourierUnique.lean`. Standard axioms only.

| Stage | Outline |
|---|---|
| B.1 torus (`TorusLift.lean`) | A `ℤ^d`-periodic `G` on `ℝ^d` gives `torusLift G` on Mathlib's `UnitAddTorus d`; continuous when `G` is (the covering map is an open surjection). Coefficients are box integrals; if summable, `G(x) = ∑ c_m e^{2πi⟨m,x⟩}`. **Translation**: `G(· + b)` has coefficients `e^{2πi⟨m,b⟩} c_m` (Haar measure on the torus is translation invariant). **Bound**: `|c_m| ≤ sup |G|`. **Uniqueness**: if `G(x) = ∑ c_m e^{2πi⟨m,x⟩}` with `∑ |c_m| < ∞` then the `c_m` are the Fourier coefficients (the series converges uniformly, hence in `L²`, and the characters are orthonormal) |
| B.2 slice (`FourierCoeff.lean`) | `slice F W x = F(W + X + Xᵀ)` for a real array `x` (all of `n × n`, so no ordering of the index set is needed). It is continuous and `ℤ^{n×n}`-periodic by `F(Z + S) = F(Z)`. `fc F W M` is its Fourier coefficient at `M` |
| C real shifts | `slice F W (x + b) = slice F (W + B + Bᵀ) x`, so by the translation law `fc F (W + N) M = e^{πi⟨M,N⟩} fc F W M` for `N` real symmetric (`fc_add_cx`) |
| C imaginary shifts | Claim: `fc F (W + iN) M = e^{−π⟨M,N⟩} fc F W M` if `Im W + tN > 0` on `[0,1]` (`fc_add_I_smul_cx`). Put `K(x, w) = e^{−2πi⟨M,x⟩} F(W + wN + X + Xᵀ) e^{−πi⟨M,N⟩w}` and `k(w) = ∫_box K(x, w) dx`. `K` is holomorphic in `w` on the unit square and jointly continuous. By the real-shift law `k(w + s) = k(w)` for real `s`. **Cauchy with a parameter** (`ParametricRect.lean`): for each `x` the integral of `K(x, ·)` round the square is 0; integrate over `x` and exchange the integrals (Fubini, continuous on a compact set); so the integral of `k` round the square is 0. The vertical sides cancel and the horizontal sides are `k(0)` and `k(i)`, so `k(i) = k(0)` |
| C conclusion | The cone of positive matrices is convex: join `1` to `Y = Im Z` by a segment (`posDef_segment`), then add `Re Z`. So `fc F Z M = a(M) e^{πi⟨M,Z⟩}` for all `Z ∈ ℍ_n` (`fc_eq`), where `a(M)` is defined at the base point `i·1` |
| D support | Not symmetric: the slice is invariant under antisymmetric `b`, and a suitable `b` has `e^{2πi⟨M,b⟩} = −1`. Odd diagonal: shift by `E_ii` (integral, so the slice is unchanged) gives the factor `e^{πi M_ii} = −1`. `vᵀMv < 0`: on `Im Z = c₁·1 + λ vvᵀ` the form is bounded by `B` (the definition's bound), so `|a(M)| e^{−π c₁ tr M} e^{πλ|vᵀMv|} ≤ B` for all `λ ≥ 0`, hence `a(M) = 0`. Our definition includes boundedness on one region, so Koecher's principle is not used |
| D growth | On the compact torus `Im Z = ε·1` the form is bounded by some `C_ε`, so `|a(M)| ≤ C_ε e^{πε tr M}` (`exists_coeff_bound`) |
| D convergence | For `M ≥ 0` and `Im Z ≥ 2ε·1`: `⟨M, Im Z⟩ ≥ 2ε tr M` (trace of a product of positive semidefinite matrices), so the term is at most `C_ε e^{−πε tr M}`. Entries of `M ≥ 0` satisfy `|M_ij| ≤ tr M`, so this is at most `C_ε ∏_{ij} e^{−δ|M_ij|}`, summable over all integral matrices as a product of geometric series (`summable_matrix_majorant`) |
| D expansion | Fourier inversion for the slice at base point `Z` itself, evaluated at `x = 0` (`hasSum_fourier`). The same majorant bounds `F` on `Im Z ≥ c·1` |
| E uniqueness | For `b` supported on symmetric matrices the series `∑ b(M) e^{πi⟨M, Z₀ + X + Xᵀ⟩}` is a Fourier series in `x` with coefficients `b(M) e^{πi⟨M,Z₀⟩}`; apply torus uniqueness (`coeff_eq_of_hasSum`). The restriction to symmetric `b` is needed: `M` and `Mᵀ` give the same function of `x` |
| E `GL(n, ℤ)` | For `VU = 1`: `F(UZUᵀ) = det(V)^k F(Z)` and `⟨VᵀMV, UZUᵀ⟩ = ⟨M, Z⟩`. Reindex the expansion at `UZUᵀ` by `M ↦ VᵀMV` and compare coefficients, using `det(V)^{2k} = 1` |

**Consequences proved the same day.**

* `BlockRestriction.lean`: `Z₁ ↦ F(diag(Z₁, Z₂))` is a Siegel modular form of degree `n`
  (`SiegelModularForm.restrictLeft`). Boundedness: pick `c > 0` with `Im Z₂ ≥ c·1`; then
  `Im diag(Z₁, Z₂) ≥ c·1` whenever `Im Z₁ ≥ c·1`, and `F` is bounded there.
* `CuspForm.lean`: `F ↦ a_F(M)` is linear (by uniqueness); `IsCusp F` means `a(M) = 0` unless
  `M` is positive definite; `cuspSubmodule n k`.

* `ThetaCoeff.lean`: for `L` even unimodular, `a_{Θ_L}(M) = r_L(M)`, the number of tuples in
  `Lⁿ` with Gram matrix `M` (`coeff_thetaModularForm`). Proof: group the theta series by the
  (integral) Gram matrix (`hasSum_fiber`: a sum over the fibres of a map with finite fibres), then
  uniqueness. Since `r_L(0) = 1`, `Θ_L` is not a cusp form.

**Not yet done.** Coefficients of a product; Koecher's principle; the Siegel `Φ` operator (S6).

### S5 / S17(b), first part. The Fourier–Jacobi expansion in degree two (`FourierJacobi.lean`, 15 Nov 2026)

**Setting.** `Z = (τ z; z τ')`, `⟨M, Z⟩ = M₀₀τ + (M₀₁ + M₁₀)z + M₁₁τ'`. For a Siegel modular form
`F` of degree two put `φ_c(τ, z) = ∑_{M₁₁ = c} a(M) e^{πi(M₀₀τ + (M₀₁+M₁₀)z)}` (`fjCoeff F c`). The
`φ_m` of the literature is `φ_c` with `c = 2m`.

| Statement | Outline |
|---|---|
| `F(τ, z, τ') = ∑_c φ_c(τ, z) e^{πi c τ'}` (`hasSum_fourierJacobi`) | Group the absolutely convergent Fourier expansion by the value of `M₁₁` (`HasSum.sigma` over the fibres). Each fibre sum converges: it is a sub-sum of the full series divided by `e^{πi c τ'}`; a `τ'` with `(τ z; z τ') ∈ ℍ₂` exists for every `τ` with `Im τ > 0` (`exists_isSiegel_two`) |
| `φ_c = 0` for `c` odd or `c < 0` | every `a(M)` in the fibre vanishes (even diagonal; `M ≥ 0` has `M₁₁ ≥ 0`) |
| period 1 in `z` and in `τ` | term by term: `M` symmetric gives `e^{2πi M₀₁} = 1`; `M₀₀` even gives `e^{πi M₀₀} = 1`; otherwise `a(M) = 0` |
| elliptic law `φ_c(τ, z + λτ) = e^{−πi c(λ²τ + 2λz)} φ_c(τ, z)` (`fjCoeff_add_int_mul`) | The shear `V = (1 0; λ 1)` has `(VᵀMV)₁₁ = M₁₁`, so `M ↦ VᵀMV` permutes the fibre; `a(VᵀMV) = a(M)` (`coeff_conj`, `det V = 1`); and `(VᵀMV)₀₀ τ + 2(VᵀMV)₀₁ z = M₀₀τ + 2M₀₁(z + λτ) + c(λ²τ + 2λz)`. Reindex the sum |
| exchange `F(τ', z, τ) = (−1)^k F(τ, z, τ')` (`swap_two`), `a(c b; b a) = (−1)^k a(a b; b c)` | the `GL(2, ℤ)` law with `U = V = (0 1; 1 0)`, `det = −1` |

The shear here is the author's shear in the coupling: on the Fourier side it moves
`(a, b, c) ↦ (a + 2λb + λ²c, b + λc, c)`, keeping `c` and the discriminant `ac − b²`. Standard
axioms only.

**The modular law (`JacobiModular.lean`, 15 Nov 2026).** For `(p q; r s) ∈ SL(2, ℤ)` and
`Im τ > 0`:

  `φ_c((pτ+q)/(rτ+s), z/(rτ+s)) = (rτ+s)^k e^{πi c · r z²/(rτ+s)} φ_c(τ, z)`  (`fjCoeff_modular`).

| Step | Outline |
|---|---|
| Embedding | `jacobiEmbed p q r s` is the element `(A B; C D)` of `Sp(4, ℤ)` with `A = diag(p, 1)`, `B = diag(q, 0)`, `C = diag(r, 0)`, `D = diag(s, 1)` (block criterion `AᵀC`, `BᵀD` symmetric, `AᵀD − CᵀB = 1`) |
| Action | `CZ + D = (rτ+s, rz; 0, 1)`, determinant `rτ + s`; `AZ + B = (pτ+q, pz; z, τ')`. Check `W·(CZ + D) = AZ + B` entry by entry for `W = ((pτ+q)/(rτ+s), z/(rτ+s); z/(rτ+s), τ' − rz²/(rτ+s))`; the entry `(0,1)` uses `ps − qr = 1` (`act_jacobiEmbed`) |
| Two expansions | `F(γZ) = (rτ+s)^k F(Z)`. Expand both sides in `τ'`: `∑_c [φ_c(γτ, z/(rτ+s)) e^{−πi c w}] e^{πi c τ'} = ∑_c [(rτ+s)^k φ_c(τ, z)] e^{πi c τ'}` with `w = rz²/(rτ+s)`, for all `τ' = x + it`, `t` fixed and large |
| Uniqueness in `τ'` | Two absolutely convergent expansions `∑ α_c e^{πi c(x+it)}` of the same function of `x` have the same coefficients (`eq_of_hasSum_cexp_int` in `TorusLift.lean`: the difference is a Fourier series on the circle summing to 0). Absolute convergence of the Fourier–Jacobi expansion is `summable_norm_fourierJacobi` |

Special case `τ ↦ −1/τ`: `φ_c(−1/τ, z/τ) = τ^k e^{πi c z²/τ} φ_c(τ, z)` (`fjCoeff_inv`).

`φ_0(τ, z)` does not depend on `z` (`fjCoeff_zero_eq`): a positive semidefinite `M` with
`M₁₁ = 0` has `M₀₁ = 0`, so only `M = (a 0; 0 0)` contribute.

**Holomorphy (`JacobiHolomorphic.lean`, 15 Nov 2026).** `(τ, z) ↦ φ_c(τ, z)` is complex
differentiable in both variables at every point with `Im τ > 0` (`differentiableAt_fjCoeff`). The
series is differentiated term by term (`hasFDerivAt_tsum_of_isPreconnected`). Near `(τ₀, z₀)`
pick `T` with `(τ z; z iT)` in a region `Im Z ≥ 2ε·1` for all `(τ, z)` in a small ball; there the
term of the Fourier series of `F` at `M` is at most `C e^{−δ ∑|M_ij|}` (`norm_term_le`), the term
of `φ_c` is `e^{πcT}` times that, and the derivative costs a factor `π ∑|M_ij|`, absorbed by half
the exponent (`t e^{−2bt} ≤ b⁻¹ e^{−bt}`).

**Jacobi forms (`JacobiForm.lean`, 15 Nov 2026).** `JacobiForm k m` is a function `φ(τ, z)` with:
holomorphy on `Im τ > 0`; the modular law with factor `(rτ+s)^k e^{2πi m r z²/(rτ+s)}`; the
elliptic law `φ(τ, z + λτ + μ) = e^{−2πi m(λ²τ + 2λz)} φ(τ, z)`; and an expansion
`∑_{n,r} c(n, r) e^{2πi(nτ + rz)}` with `c(n, r) = 0` unless `r² ≤ 4nm` (Eichler–Zagier's
definition, stated from memory). `F.fourierJacobi m : JacobiForm k m` has function
`φ_m = fjCoeff F (2m)` and coefficients `c(n, r) = a(2n, r; r, 2m)`: the terms of `φ_{2m}` with
`a(M) ≠ 0` have `M` symmetric with even `M₀₀`, so they are indexed by `(n, r)`; and `M ≥ 0` gives
`det M = 4nm − r² ≥ 0`. `hasSum_fourierJacobi_nat`: `F(τ, z, τ') = ∑_{m ≥ 0} φ_m(τ, z) e^{2πi m τ'}`.

**Siegel's `Φ` operator in degree two (`SiegelPhi.lean`, 15 Nov 2026).**
`F.siegelPhi : ModularForm 𝒮ℒ k` is `τ ↦ φ_0(τ, 0)`, a modular form of level one in Mathlib's
sense.

| Field | Outline |
|---|---|
| modular law | `fjCoeff_modular` with `c = 0`, `z = 0`: `φ_0(γτ, 0) = (rτ+s)^k φ_0(τ, 0)`; matched to Mathlib's slash action as in `DegreeOne.lean` |
| holomorphy | `differentiableAt_fjCoeff` composed with `τ ↦ (τ, 0)` |
| bounded at `i∞` | for `Im τ ≥ 1`: `|φ_0(τ, 0)| ≤ ∑_{M₁₁ = 0} |a(M)| e^{−π M₀₀}`, because `a(M) ≠ 0` forces `M₀₀ ≥ 0` and the terms shrink as `Im τ` grows |
| `q`-expansion | `(Φ F)(τ) = ∑_{n ≥ 0} a(2n 0; 0 0) e^{2πi n τ}` (`hasSum_siegelPhi`): in the expansion of `φ_0` the coefficients with `r ≠ 0` or `n < 0` vanish |

**Cusp forms are the kernel of `Φ` (`SiegelPhiCusp.lean`, 15 Nov 2026).**
`F.IsCusp ⟺ F.siegelPhi = 0` (`isCusp_iff_siegelPhi_eq_zero`), where `IsCusp` means `a(M) = 0`
unless `M` is positive definite.

| Step | Outline |
|---|---|
| `⟹` | every term of `φ_0` has `M₁₁ = 0`, so `M` is not positive definite |
| `Φ F = 0 ⟹ a(2n 0; 0 0) = 0` | uniqueness of the expansion on the line `Im τ = 1` (`eq_of_hasSum_cexp_int`) |
| `⟹ a(M) = 0` if `M₁₁ = 0` | such `M` with `a(M) ≠ 0` is `(2n 0; 0 0)` |
| general `M ≥ 0`, not `> 0` | then `M₀₁² = M₀₀ M₁₁` (else `posDef_two`). If `M₀₀ = 0`: exchange the variables (`coeff_swap`). Otherwise write `M₀₀ = g a'`, `M₀₁ = g b'` with `g = gcd`, take Bézout `a'A + b'B = 1` and `W = (A −b'; B a') ∈ SL(2, ℤ)`: its second column `(−b', a')` is in the kernel of `M`, so `(WᵀMW)₁₁ = 0`, and `a(WᵀMW) = a(M)` (`coeff_conj`) |

**`Φ` as a limit; linear, multiplicative; the theta case (`SiegelPhiHom.lean`, 15 Nov 2026).**

| Statement | Outline |
|---|---|
| `F(diag(τ, τ')) → (Φ F)(τ)` as `Im τ' → ∞` (`tendsto_siegelPhi`) | `F(diag(τ, τ')) = ∑_c φ_c(τ, 0) e^{πi c τ'}` (`hasSum_diagPoint`). Dominated convergence for series: each term with `c > 0` tends to `0`, terms with `c < 0` are `0`, and for `Im τ' ≥ 1` the terms are bounded by their values at `τ' = i`, which are summable (`summable_norm_fourierJacobi`). This is the classical definition of `Φ` |
| `Φ` linear (`siegelPhiₗ`) | `φ_c` is linear in `F` (`fjCoeff_add`, `fjCoeff_smul`), from linearity of `a(M)` |
| `ker Φ = ` cusp forms (`ker_siegelPhiₗ`) | restates `isCusp_iff_siegelPhi_eq_zero` |
| `Φ(F G) = Φ(F) Φ(G)` (`siegelPhi_mul`), `Φ(c) = c` (`siegelPhi_const`) | both sides are the limit of the same function along the diagonal; limits are unique |
| `Φ(Θ⁽²⁾_L) = Θ_L` (`siegelPhi_thetaModularForm`, `…_eq`) | `φ_0 = ∑_{‖v‖² = 0} ϑ_L(τ; z, v)` (`fjCoeff_thetaModularForm`), only `v = 0` contributes, and `ϑ_L(τ; 0, 0) = Θ_L(τ)` |

**The operators `V_l` (`JacobiV.lean`, `JacobiVForm.lean`, 15 Nov 2026).**
`(V_l φ)(τ, z) = l^{k−1} ∑_{ad = l} d^{−k} ∑_{b mod d} φ((aτ + b)/d, a z)` (`jacobiV`; written as
`∑ a^{k−1} d^{−1} …`, the same thing). Source for the shape of the definition and of the
coefficient formula: S. Das, *Some aspects of Hermitian Jacobi forms*, arXiv:0910.4306,
Definition 5.1 and Lemma 5.1 (the Hermitian analogue, quoting Eichler–Zagier). **Confirmed
15 Nov 2026** against G. van der Geer, *Siegel modular forms*, arXiv:math/0605346, §21 (sketch of
the proof of Theorem 21.1): it gives the same definition of `V_l`, the same coefficient formula
`∑_{a ∣ (n, r, l)} a^{k−1} c(nl/a², r/a)`, the statement `V_l : J_{k,m} → J_{k,ml}`, the lift
`φ ↦ ∑_{m ≥ 0} (φ|V_m) e^{2πi m τ'}` and the Maass relation
`a([n, r, m]) = ∑_{d ∣ (n, r, m)} d^{k−1} c((4mn − r²)/d²)`. (Its last displayed line prints
`a([nm/d², r, 1])`; the line before it forces `r/d`, which is what we use.) Eichler–Zagier's own
Theorem 4.2 has not been read.

| Statement | Outline |
|---|---|
| `∑_{b < d} e^{2πi n b/d} = d` if `d ∣ n`, else `0` (`sum_cexp_range`) | geometric sum of a `d`-th root of unity |
| coefficient formula (`hasSum_jacobiV`): if `φ = ∑ c(n, r) e^{2πi(nτ + rz)}` then `V_l φ = ∑ c*(n, r) e^{2πi(nτ + rz)}`, `c*(n, r) = ∑_{a ∣ (n, r, l)} a^{k−1} c(nl/a², r/a)` (`coefV`) | for one divisor `a` (`hasSum_vAverage`): add the expansions of the `d` translates; the character sum keeps `d ∣ n`; put `n = d n'` (an injective reindexing with zeros outside its range), and the term `c(dn', r) e^{2πi(an'τ + arz)}` sits at the place `(an', ar)` (a second such reindexing). Then add over the divisors |
| Hermite normal form (`hnf_exists`, `hnf_unique`) | `(α β; γ δ)` of determinant `l > 0`: `g = gcd(α, γ)`, `α = gp`, `γ = gr`, Bézout `px + ry = 1`; `d = pδ − rβ`, `b₀ = xβ + yδ`; then `(p, −y; r, x)` and `(g, b₀; 0, d)` work, and replacing `b₀` by `b₀ mod d` is absorbed by a translation. Uniqueness: `(p q; r s)(a b; 0 d)` triangular forces `r = 0`, `p = s = 1`, then `q = 0` because `0 ≤ b, b' < d` |
| `A ↦ σ(A)` with `Aγ = γ_A σ(A)` permutes the representatives (`exists_rep`, `rep_eq_of_mul`, `sum_comp_of_injOn`) | existence from the normal form of `Aγ`; if `σ(A₁) = σ(A₂)` then `A₂ = γ₂ γ₁⁻¹ A₁`, so `A₁ = A₂` by uniqueness; an injective self-map of a finite set is onto |
| modular law, term by term (`vTerm_modular`) | with `τ₁ = (a'τ + b')/d'`: `(a·γτ + b)/d = γ'τ₁` and `a z/(rτ + s) = a'z/(r'τ₁ + s')`, because `r'τ₁ + s' = d(rτ + s)/d'`. Apply the modular law of `φ` for `γ'` at `(τ₁, a'z)`. The weight factors match since `ad = a'd'`, and the exponent since `r'a' = dr` |
| `V_l φ` has the modular law of index `ml` (`jacobiV_modular`) | sum `vTerm_modular` over the representatives and reindex by `σ` |
| elliptic law of index `ml` (`jacobiV_elliptic`) | `a(z + λτ + μ) = az + (λd)τ₁ + (aμ − λb)` with `τ₁ = (aτ + b)/d`; apply the elliptic law of `φ`; the extra factor `e^{−2πi mλ²db}` is `1` |
| holomorphy, support (`differentiableAt_jacobiV`, `coefV_support`) | finite sum of compositions with affine maps; `c(nl/a², r/a) ≠ 0 ⟹ (r/a)² ≤ 4(nl/a²)m ⟹ r² ≤ 4n(ml)` |
| `JacobiForm.V φ l : JacobiForm k (m·l)` | the four conditions above |

**The Maass relation (`Maass.lean`, 15 Nov 2026).** With `A(n, r, m) = a(2n r; r 2m)`:
`F.IsMaass` means `A(n, r, l) = ∑_{a ∣ (n, r, l)} a^{k−1} A(nl/a², r/a, 1)` for all `l ≥ 1`, that is,
the coefficients of `φ_l` are `coefV k l` of those of `φ_1`. The forms with this property are a
subspace (`maassSubmodule`). For such `F`, `φ_l = V_l φ_1` as functions
(`IsMaass.fourierJacobi_eq`): both sides have expansions with the same coefficients
(`hasSum_fjCoeff`, `hasSum_jacobiV`). Conversely, if `φ_l = V_l φ_1` for all `l ≥ 1` then `F` has
the Maass relation (`isMaass_iff_fourierJacobi`), because the coefficients `c(n, r)` of an
expansion `∑ c(n, r) e^{2πi(nτ + rz)}` are unique (`coef_eq_of_hasSum_two`, `JacobiUnique.lean`):
the difference of two expansions is an expansion of `0` on the torus `(Re τ, z) ∈ (ℝ/ℤ)²` at
height `Im τ = 1`.

**Not yet done.** A Maass form is
determined by `φ_1` (needs the case `l = 0`: `A(n, 0, 0)` from the exchange symmetry, and
`A(0, 0, 0)` because a level-one modular form of weight `k ≠ 0` with no higher coefficients is
zero); the composition law of the `V_l`; the Maass lift `φ ↦ ∑ (V_m φ) e^{2πi m τ'}` (needs
`V_0`, convergence, and the generation of `Sp(4, ℤ)`); the vector space of Jacobi forms and
`E_{4,1}`.

**S18(a), Hecke operators on Siegel modular forms (`HeckeTriangular.lean`,
`SlashTriangular.lean`, `Hecke.lean`, 16 Nov 2026; any degree `n`).**
Source for the framework: van der Geer, arXiv:math/0605346, §16 (`O(m)`, Lemma 16.1 on triangular
representatives, `T_M f = ∑_i f|γ_i`). The proofs below are ours.

**Statement.** `O(m)` (`Sim n m`) is the set of integral `γ` with `γ J γᵀ = m J`; `Γ = Sp(2n, ℤ)`.
For `F` of weight `k`, `heckeSum m F = ∑_{Γγ ∈ Γ\O(m)} F ∣[k] (γ/√m)` is again a Siegel modular
form of weight `k`; it is linear in `F` (`heckeSumₗ`) and the identity for `m = 1`
(`heckeSum_one`). In degree two `hecke k m = m^{k−3} · heckeSum m`, which is the classical
`m^{2k−3} ∑ det(CZ + D)^{−k} F(γ·Z)`.

| Step | Outline |
|---|---|
| slash by `γ ∈ O(m)` | `γ/√m` is real symplectic (`Sim.toReal`), so the slash of `Form.lean` and `slash_mul` apply; `(gγ)/√m = g·(γ/√m)` and `(γg)/√m = (γ/√m)·g` |
| the term depends only on the coset `Γγ` (`heckeTerm`) | `F ∣ g = F` for `g ∈ Γ` |
| the sum is `Γ`-invariant | slashing the term of `Γγ` by `g` gives the term of `Γγg` (`slash_heckeTerm`), and `Γγ ↦ Γγg` is a bijection of `Γ\O(m)` (`HeckeQuot.mulRightEquiv`); no normal form is used |
| `Γ\O(m)` is finite (`instFiniteHeckeQuot`) | if `γ' = γ + mE` then `γ'γ⁻¹ = 1 − E J γᵀ J` is integral, and an integral `g` with `gγ = γ'` is symplectic (cancel `m`); so the coset is determined by `γ mod m`, an element of the finite set of matrices over `ℤ/m` |
| `γᵀ J γ = m J` from `γ J γᵀ = m J` (`Sim.transpose_rel`) | pass to `γ/√m ∈ Sp(2n, ℝ)`, where both forms of the relation are known, and come back by injectivity of `ℤ → ℝ` |
| every coset has a representative `(A B; 0 D)` (`exists_mul_toBlocks₂₁_eq_zero`) | induction on the number of non-frozen indices, see below |
| a triangular slash keeps holomorphy (`isHolomorphic_slash_of_toBlocks₂₁`) | for `M = (A B; 0 D)` real symplectic: `A Dᵀ = 1`, `B Aᵀ` symmetric, so `M·Z = (AZ + B)Aᵀ` is affine in `Z` and `det(CZ + D) = det D` is constant |
| a triangular slash keeps boundedness at infinity (`isBoundedAtInfinity_slash_of_toBlocks₂₁`) | `Im(M·Z) = A Y Aᵀ`; choose `t` with `DᵀD ≤ t` (Cauchy–Schwarz); if `Y ≥ ct` with `c ≥ 0` then `A Y Aᵀ − c = A(Y − ct)Aᵀ + c·A(t − DᵀD)Aᵀ ≥ 0`, using `A DᵀD Aᵀ = 1` |
| holomorphy and boundedness of the sum | each term is computed with a triangular representative of its coset |

**Triangular representatives, the induction (`Generation.clear_aux`).** Only the first `n` columns
`V i = γ e_i` matter, and only that they are pairwise orthogonal for the symplectic form. For a set
`s` of frozen indices the invariant is: *every integral `u` with `u ⬝ V i = 0` for all `i` has
`u ⬝ e_j = 0`, for each `j ∈ s`* (that is, `e_j` lies in the double orthogonal complement of the
span of the columns, for the ordinary dot product).

1. If every column has zero lower half, stop.
2. Otherwise take a column `v = (a, c)` with `c ≠ 0`. `J v` is orthogonal to all columns, so the
   invariant gives `c j = 0` for `j ∈ s`.
3. The Euclidean descent `reach_clear` of `Generation.lean` (it fixes `e_j`, `j ∈ s`) moves `v` to
   `(a', 0)`; `GLReach.descent` then moves it to `(b, 0)` with at most one non-zero entry of `b`
   outside `s`. Call the element of `Γ` used `h`.
4. Some `b l ≠ 0` with `l ∉ s`: otherwise `(b, 0)` is a combination of the `e_j`, `j ∈ s`, hence
   fixed by `h`, hence `v = (b, 0)`, contradicting `c ≠ 0`.
5. The invariant holds for `s ∪ {l}` and the columns `h V i`: for `j ∈ s` because `h` fixes `e_j`;
   for `l` because `h v = ∑_{j ∈ s} b_j e_j + b_l e_l` with `b_l ≠ 0`.

When `s` is everything, step 2 shows all lower halves vanish. This differs from the proof for the
generation of `Sp(2n, ℤ)`, where frozen columns are equal to `e_j`; here the columns are not
unimodular, so the invariant is about the saturation of their span and no rank argument is needed.

**S18(b), the cosets of `T(p)` and the Fourier coefficients of `T(p)F` (`HeckeCosets.lean`,
`HeckeRep.lean`, `FourierDegreeTwo.lean`, `HeckeFourier.lean`, 16 Nov 2026).**
Sources for the statements: the list of representatives is Colman, Ghitza, Ryan, arXiv:1806.01612,
Proposition 8 (attributed there to Andrianov and to Cléry and van der Geer); the coefficient
formula is in Skoruppa, *Computations of Siegel modular forms of genus two*, MPI preprint 1990-82,
§2, for even weight (from Andrianov's book, Exercise 4.2.10), and Walling, arXiv:1608.00158,
Theorem 2.1, in the language of lattices. The proofs below are ours.

**Statements.**

1. *Coset criterion, any degree* (`Sim.mk_eq_mk_iff_dvd`): for `γ, γ' ∈ O(m)`, `Γγ = Γγ'` if and
   only if every entry of `γ' J γᵀ` is divisible by `m`. For triangular elements
   (`Sim.mk_eq_mk_iff_of_blocks`): `(A B; 0 D)` and `(A' B'; 0 D')` are in the same coset if and
   only if `A' Dᵀ ≡ 0`, `D' Aᵀ ≡ 0` and `B' Aᵀ ≡ A' Bᵀ` modulo `m`.
2. *The cosets for `p` prime, degree two* (`heckeRepEquiv`, `card_heckeQuot`): `Γ\O(p)` has
   exactly `p³ + p² + p + 1` elements, the cosets of
   - `rep₀ = diag(p, p, 1, 1)`;
   - `rep₁ S = (1 S; 0 p)`, `S = (a b; b c)` modulo `p` (`p³`);
   - `rep₂ a`: `A = diag(1, p)`, `B = diag(a, 0)`, `D = diag(p, 1)` (`p`);
   - `rep₃ b a`: `A = (p 0; −b 1)`, `B = diag(0, a)`, `D = (1 b; 0 p)` (`p²`).
3. *Coefficients* (`coeff₂_hecke`): with `A(n, r, m) = F.coeff₂ (n, r, m)` the coefficient of `F`
   at `(2n r; r 2m)`, the coefficients of `T(p)F = hecke k p F` are

   `A*(n, r, m) = A(pn, pr, pm) + p^{2k−3} A(n/p, r/p, m/p) + p^{k−2} A(pn, r, m/p)`
   `            + p^{k−2} ∑_{v mod p} A((n + rv + mv²)/p, r + 2mv, pm)`,

   a term being omitted when an argument is not an integer. Any integer weight `k`. (Skoruppa
   writes the third term as `A(m/p, r, pn)`; for even `k` the two agree by the exchange law.)
4. *Corollaries*: `A*(n, 0, 0) = (1 + p^{k−2})(A(pn, 0, 0) + p^{k−1} A(n/p, 0, 0))`
   (`coeff₂_hecke_left`): on the coefficients of `ΦF` the operator `T(p)` acts as `(1 + p^{k−2})`
   times the degree one `T_p`. The constant term is multiplied by `(1 + p^{k−1})(1 + p^{k−2})`
   (`coeff₂_hecke_zero`).

| Step | Outline |
|---|---|
| criterion | `γ⁻¹ = −J γᵀ J/m`, so `γ'γ⁻¹ = −(γ' J γᵀ) J/m`; if `γ' J γᵀ = mG` then `g = −GJ` is integral with `gγ = γ'`, and an integral `g` with `gγ = γ'` is symplectic (`exists_smul_eq_of_mul`). Conversely `γ' = gγ` gives `γ' J γᵀ = m·gJ` |
| triangular form of the criterion | `(A' B'; 0 D') J (A B; 0 D)ᵀ = (B'Aᵀ − A'Bᵀ, −A'Dᵀ; D'Aᵀ, 0)` |
| the representatives are pairwise inequivalent (`mk_heckeRep_injective`) | for two different representatives an entry of `A'Dᵀ` or `D'Aᵀ` is `1`, or an entry of these matrices or of `B'Aᵀ − A'Bᵀ` is a difference of two parameters in `[0, p)` |
| every coset contains a representative (`exists_heckeRep`) | take a triangular element `(A B; 0 D)` (S18(a)); then `ADᵀ = p` and `ABᵀ = BAᵀ`. Work in the field `ℤ/p`. `A ≡ 0`: `rep₀`. `det A ≢ 0`: `D ≡ 0` by Cramer, and `S ≡ A⁻¹B` is symmetric: `rep₁ S`. Second column of `A` is `≡ 0`, `A ≢ 0`: first column of `D` is `≡ 0` and the first column of `B` is `≡ a·`(first column of `A`): `rep₂ a`. Otherwise: first column of `A` is `≡ −b·`(second column), second column of `D` is `≡ b·`(first column), and `(B₀₁ − bB₀₀, B₁₁ − bB₁₀) ≡ a·`(second column of `A`): `rep₃ b a`. In each case the three congruences of the criterion hold |
| the term of `γ = (A B; 0 D)` (`heckeTerm_of_blocks`, `smul_val_of_blocks`) | `(F∣(γ/√p))(Z) = (det D/p)^{−k} F((AZ + B)Aᵀ/p)` |
| expansion in triples (`hasSum_coeff₂`, `coeff₂_eq_of_hasSum`) | only the matrices `(2n r; r 2m)` have non-zero coefficient, so `F(Z) = ∑_{(n,r,m)} A(n,r,m) e^{2πi(nτ + rz + mτ')}`; uniqueness from `FourierUnique.lean` |
| `rep₀` | point `pZ`; `∑ A(t) e(pt·Z)`; reindex by `t ↦ pt` |
| `rep₁` | point `(Z + S)/p`; `∑_S e(t·S/p)` is `p³` if `p ∣ t` and `0` otherwise (`sum_cexp_range`); the surviving terms are `A(pN) e(N·Z)` |
| `rep₂` | point `((τ + a)/p, z; z, pτ')`; the sum over `a` keeps `p ∣ n`; the term of `(pn', r, m)` sits at `N = (n', r, pm)` |
| `rep₃ b` | point `(pτ, z − bτ; z − bτ, (b²τ − 2bz + τ' + a)/p)`; the sum over `a` keeps `p ∣ m`; the term of `(n, r, pm')` sits at `N = (pn − br + b²m', r − 2bm', m')`, an injective map of `ℤ³` with image `{p ∣ N₁ + bN₂ + b²N₃}` |
| factors | `p^{k−3}` times `(det D/p)^{−k}`: `p^{2k−3}`, `p^{−3}`, `p^{k−3}`, `p^{k−3}`; the character sums give `1`, `p³`, `p`, `p` |

In the language of the Lagrangian Grassmannian (not formalised, roadmap S19): the row space of
`γ` modulo `p` depends only on the coset `Γγ`, and it is isotropic because `γ J γᵀ ≡ 0`; so the
cosets map to the Lagrangian planes of `𝔽_p⁴`, of which there are `(p + 1)(p² + 1)`, and the four
families, of sizes `1, p³, p, p²`, should be the Schubert cells.

**S18(c), `T(p)` and `Φ`; cusp forms; one double coset (`HeckePhi.lean`, `HeckeDouble.lean`,
16 Nov 2026).** Degree two, `p` prime, any integer weight `k`.

| Statement | Outline |
|---|---|
| The `q`-expansion of `ΦF` is `∑_{n ≥ 0} A(n, 0, 0) qⁿ` (`qExpansion_coeff_siegelPhi`) | `ΦF(τ) = φ_0(τ, 0) = ∑_{n ∈ ℤ} A(n, 0, 0) e^{2πi nτ}` (`hasSum_fjCoeff_zero_int`), the terms with `n < 0` vanish, and `q`-expansions are unique |
| `Φ(T(p)F) = (1 + p^{k−2}) · T_p(ΦF)` (`siegelPhi_hecke`; as linear maps `siegelPhiₗ_comp_hecke`) | both sides are modular forms of level one, so compare `q`-expansions (`ModularForm.qExpansion_injective`): left is `A*(n, 0, 0)` from `coeff₂_hecke_left`, right is `U_p + p^{k−1}V_p` on `∑ A(n, 0, 0)qⁿ` (`qExpansion_heckeTLevelOne_prime`); `T_p` is TauCeti's `heckeTLevelOne` |
| `T(p)` maps cusp forms to cusp forms (`IsCusp.hecke`, `heckeCusp`) | cusp `⟺ ΦF = 0` (`isCusp_iff_siegelPhi_eq_zero`), and `Φ(T(p)F) = c · T_p(0) = 0` |
| If `T(p)F = λF` then `(1 + p^{k−2}) T_p(ΦF) = λ ΦF` (`siegelPhi_eigen`) | apply `Φ` |
| `Γ` acts transitively on `Γ\O(p)` by right multiplication (`exists_mulRight_diagRep`); `O(p) = Γ · diag(1, 1, p, p) · Γ` (`exists_smul_mulRight_diagRep`) | enough for the four families of `exists_heckeRep`; with `δ = diag(1, 1, p, p)`: `rep₁ = δ (1 S; 0 1)`, `J rep₀ = δ J`, `rep₂(a) = K δ h₂(a)`, `rep₃(b, a) = g₃ δ h₃(b, a)`, for explicit `K, g₃, h₂, h₃ ∈ Sp(4, ℤ)` (`K` is `J` in the second pair of coordinates) |

So `hecke k p` is the classical `T(p)`, the operator of the double coset of `diag(1, 1, p, p)`.

**Not proved, S18.** That `T(p)` preserves the Maass space (the classical proof goes through the
action on the Fourier–Jacobi coefficients); the relation with `V_p`; commutativity of the `T(m)`;
the second generator `T_1(p²)`; the spinor zeta function and its Euler factor of degree 4.

**S19(b), the cosets of `T(m)` are Lagrangians modulo `m` (`HeckeLagrangian.lean`, 16 Nov
2026).** Any degree `n`, any `m ≥ 1`. Let `ω(x, y) = x J yᵀ` on `(ℤ/m)^{2n}` (`omegaMod`) and let
`L(γ)` be the row space of `γ ∈ O(m)` modulo `m` (`Sim.rowSpace`).

| Statement | Outline |
|---|---|
| `ω(xγ', yγ) = x (γ' J γᵀ) yᵀ` (`omegaMod_vecMul`) | associativity |
| `Γγ = Γγ' ⟺ L(γ')` is orthogonal to `L(γ)` (`mk_eq_mk_iff_omegaMod`) | the coset criterion `γ' J γᵀ ≡ 0` of S18(b), read through the previous line |
| `L(γ)` is its own orthogonal complement (`mem_rowSpace_iff_omegaMod`) | isotropic: the criterion with `γ' = γ`. Conversely let `y ⟂ L(γ)` and lift `y` to an integral `X`; then `X J γᵀ = m w` with `w` integral, and multiplying by `J γ` and using `γᵀ J γ = m J` gives `−m X = m (wJ)γ`, so `X = −(wJ)γ` is an integral combination of the rows |
| `Γγ = Γγ' ⟺ L(γ) = L(γ')` (`mk_eq_mk_iff_rowSpace_eq`) | `Γγ = Γγ' ⟺ L(γ') ⊆ L(γ)^⟂ = L(γ)`, and the relation is symmetric |
| `Γγ ↦ L(γ)` is injective (`HeckeQuot.lagrangian_injective`) and its values are self-orthogonal (`HeckeQuot.mem_lagrangian_iff`) | the two lines above |
| `L(γg) = L(γ)·g` for `g ∈ Sp(2n, ℤ)` (`rowSpace_mulRight`) | rows of `γg` are rows of `γ` times `g` |

For `m = p` prime: a subspace equal to its own orthogonal complement is a Lagrangian subspace of
`𝔽_p^{2n}`, so the cosets of `T(p)` inject into the Lagrangian Grassmannian over `𝔽_p`, and by
`rowSpace_mulRight` the right action of `Γ` on cosets is the action of `Sp(2n, 𝔽_p)` on
Lagrangians. For `n = 2` there are `p³ + p² + p + 1` cosets (`card_heckeQuot`), which is the
number `(p + 1)(p² + 1)` of Lagrangian planes in `𝔽_p⁴` (the count of planes is from memory and
is not formalised). Not proved: surjectivity (every Lagrangian is the row space of some `γ`), in
any degree; that needs the lift of a Lagrangian basis to `Sp(2n, ℤ)`.

**S19(a), `ℍ_n` inside the Lagrangian Grassmannian (`Lagrangian.lean`, 16 Nov 2026).**
For a complex `n × n` matrix `Z` let `L_Z ⊆ ℂ^{2n}` be the set of vectors `(Zv, v)`, the column
space of `(Z; 1)`; it has dimension `n`. Let `ω(x, y) = xᵀ J y`.

| Statement | Outline |
|---|---|
| `L_Z` is isotropic `⟺ Z` is symmetric (`isotropic_iff_isSymm`) | `ω((Zv, v), (Zw, w)) = vᵀ(Z − Zᵀ)w` |
| `M (Zv, v) = ((M·Z)w, w)` with `w = (CZ + D)v` (`mulVec_frame`) | `M (Zv, v) = ((AZ + B)v, (CZ + D)v)` and `(M·Z)(CZ + D) = AZ + B` |
| `M · L_Z = L_{M·Z}` for `M ∈ Sp(2n, ℝ)`, `Z ∈ ℍ_n` (`map_lagrangian`) | the previous line, and `CZ + D` is invertible |

So the formula `(AZ + B)(CZ + D)⁻¹` is the linear action of `Sp(2n, ℝ)` on `n`-dimensional
subspaces written in the chart `Z ↦ L_Z`, and `CZ + D` is the change of frame; its determinant is
the automorphy factor. Not proved: that `ℍ_n` is exactly the set of Lagrangians on which
`−i ω(x̄, x)` is positive definite.

**The theta case (`ThetaJacobi.lean`, 15 Nov 2026).** For `L` even unimodular,
`φ_c(τ, z) = ∑_{v ∈ L, ‖v‖² = c} ϑ_L(τ; z, v)` (`fjCoeff_thetaModularForm`), with `ϑ_L` the lattice
Jacobi theta function of `ThetaCoupled.lean`. Both sides are the sum of
`e^{πi(‖u‖²τ + 2⟪u,v⟫z)}` over pairs `(u, v)` with `‖v‖² = c` (it converges: it is a sub-sum of the
theta series divided by `e^{πi c τ'}`). Grouping the pairs by Gram matrix gives
`∑_{M₁₁ = c} r_L(M) e^{πi(M₀₀τ + 2M₀₁z)}`, which is `φ_c` because `a(M) = r_L(M)`; grouping by `v`
gives the right side. So the elliptic law proved for single `ϑ_L(τ; z, v)` in `ThetaCoupled.lean`
and the elliptic law of `φ_c` are the same statement, summed over the vectors of norm `c`.

### S26(a), S19(b). Duality on `(ℤ/m)^{2n}` and the size of a Lagrangian (`Siegel/LagrangianCount.lean`, 16 Nov 2026)

`V = (ℤ/m)^{2n}`, `ω` the symplectic form, `e(t) = e^{2πit/m}` (Mathlib's `ZMod.stdAddChar`). The
pairing `(y, z) ↦ e(ω(y, z))` identifies `V` with its own Pontryagin dual; the file proves the
counting form.

| Statement | Outline |
|---|---|
| `ω` is nondegenerate: `ω(y, z) = 0` for all `y` forces `z = 0` (`omegaMod_eq_zero_left`) | `ω(eᵢ, z) = (Jz)ᵢ`, so `Jz = 0`, and `J² = −1` |
| `y ↦ e(ω(y, z))` is a nontrivial character of `V` for `z ≠ 0` (`pairCharLeft_ne_one`) | some `(Jz)ᵢ ≠ 0`; `e` is primitive, so `e(t(Jz)ᵢ) ≠ 1` for some `t`; take `y = t eᵢ` |
| `z ↦ e(ω(y, z))` is a nontrivial character of `L` for `y ∉ L^⊥` (`pairCharRight_ne_one`) | `ω(y, z₀) = c ≠ 0` for some `z₀ ∈ L`; `e(tc) ≠ 1` for some `t`; `t z₀ ∈ L` |
| **`|L| · |L^⊥| = m^{2n}`** for every submodule `L` (`card_mul_card_orth`) | `S = ∑_{z∈L}∑_{y∈V} e(ω(y, z))`. Inner sum over `y`: `|V|` if `z = 0`, else `0` (a nontrivial character sums to zero), so `S = |V|`. Inner sum over `z`: `|L|` if `y ∈ L^⊥`, else `0`, so `S = |L||L^⊥|` |
| **`|L(γ)| = m^n`** for `γ ∈ O(m)` (`Sim.card_rowSpace`) | `L(γ)^⊥ = L(γ)` (`mem_rowSpace_iff_omegaMod`), so `|L(γ)|² = m^{2n}` |

For `m = p` prime this says the row space has dimension `n`: a Lagrangian subspace of `𝔽_p^{2n}`.
Not proved: the isomorphism `V ≅ V^` as groups (only the count); `L^{⊥⊥} = L`; surjectivity of
`Γγ ↦ L(γ)` onto the self-orthogonal submodules that are free of rank `n` (S19(b)).

### S10(a). The graded ring of Siegel modular forms (`GradedRing.lean`, 13 Nov 2026)

**Statement.** For a fixed degree `n`, each `M_k` (Siegel modular forms of weight `k`) is a complex
vector space, and `M_* = ⨁_k M_k` is a commutative graded `ℂ`-algebra
(`SiegelModularForm.instGCommRing`, `instGAlgebra`). Evaluation `M_* → (ℍ_n → ℂ)` is a homomorphism
of `ℂ`-algebras (`evalAlgHom`). The `m`-th power of a form of weight `k` has weight `m·k` (`pow`).

| Step | Outline |
|---|---|
| Vector space | `−F`, `F − G`, `m • F` are defined through `c • F`; the group and module laws are pulled back from functions along the injective map `F ↦ (Z ↦ F(Z))` |
| Unit | the constant `1`, of weight `0` |
| Graded laws | each law (`1·F = F`, associativity, commutativity, distributivity) is an identity of functions, after a cast along an equality of weights such as `0 + k = k` (`mcast`, `gradedMonoid_eq_of_cast`) |
| Algebra | constants `c ↦ const c` in weight `0` |

Same pattern as Mathlib's `DirectSum.GCommRing (ModularForm Γ)`. Standard axioms only.

### Where the directions of 13 Nov 2026 stand in the libraries (checked 13 Nov 2026 at our pins)

| Direction | Exists | Where | Not found |
|---|---|---|---|
| Graded ring, degree one | yes | Mathlib `ModularForms/Basic.lean` (`instGCommRing`); `M_*(SL₂(ℤ)) = ℂ[E₄, E₆]` in Mathlib `LevelOne/GradedRing.lean` (generation, `Δ = (E₄³ − E₆²)/1728`) and TauCeti `LevelOne/GradedRing.lean` (algebraic independence) | for Siegel forms: now ours |
| Serre derivative | yes | Mathlib `ModularForms/Derivative.lean`: `D = (2πi)⁻¹ d/dz`, `∂_k = D − (k/12)E₂`, Leibniz rule, maps `M_k(Γ) → M_{k+2}(Γ)` (`serreDerivativeMF`); `RamanujanFormula.lean`: `∂E₄ = −E₆/3`, `∂E₆ = −E₄²/2`, `DE₂ = (E₂² − E₄)/12` | `∂_{12}Δ = 0` (text search); any analogue for Siegel forms |
| Lie derivative | as formulas | Ramanujan's three formulas are the statement that `D` is differentiation along one vector field on `ℂ³` with coordinates `(E₂, E₄, E₆)` | the vector-field / `sl₂` formulation |
| Fricke involution | yes, degree one | TauCeti `ModularForms/Fricke/` (`W_N`, `W_N² = scalar`, relation to Hecke and Atkin–Lehner, Petersson unitarity) | for Siegel forms |
| Theta inversion, any lattice | yes, degree one | TauCeti `thetaSeries_S_smul`: `Θ_L(−1/τ) = covol(L)⁻¹ (−i)^k τ^k Θ_{L^∨}(τ)` | degree `n` for a lattice that is not unimodular (ours covers unimodular) |
| Period domain, Hodge structures | yes | TauCeti `Geometry/Hodge/` (polarisations, period-domain points, weight one, Riemann forms); `WeightOne/Standard.lean` is the single point `Z = i·1` on `ℤ^{2g}` with form `Matrix.J` | the point attached to a general `Z ∈ ℍ_g` |
| Fuchsian groups, orbifold quotients | yes, real dimension 2 | TauCeti `Analysis/Complex/Fuchsian/` (cusps, compactification, fundamental polygon, covolume, Euler characteristic, coarse quotient; covolume of `PSL₂(ℤ)`) | Teichmüller space, mapping class groups, period matrices of Riemann surfaces (text search) |
| Generation of `Sp` | over a field | TauCeti `Symplectic/GaussianGeneration.lean` (root subgroups and torus); CFSG has `Sp` over finite fields | over `ℤ` (Stacks, Weil, Mordell: no hits for `symplecticGroup`) |
| Faltings, Jacobians, heights | yes | AxiomMath/Mordell (Bombieri–Vojta; Mordell–Weil, Jacobians, theta divisor, Néron–Tate) on AxiomMath/Stacks | no Siegel modular forms there |
| Cluster algebras | yes | AxiomMath/ClusterAlgebras (not yet read); TauCeti `Geometry/ScatteringDiagram` | |

**Precise forms of the three geometric goals** (a reading, to be confirmed by the author):

1. *Teichmüller link.* A compact Riemann surface of genus `g` with a symplectic basis of `H₁` has
   a period matrix in `ℍ_g`; this is a map `T_g → ℍ_g` from Teichmüller space, equivariant for
   mapping class group → `Sp(2g, ℤ)`. For `g = 1` it is the identity of `ℍ`. A Siegel modular
   form pulled back along it is a function on moduli of curves (a Teichmüller modular form).
   Reachable first step: every `Z ∈ ℍ_g` gives a Riemann form on `ℤ^{2g}` (a polarised weight-one
   Hodge structure in TauCeti's sense), extending `WeightOne/Standard.lean` from `Z = i·1`.
2. *Fricke.* On `ℍ_n` the map is `Z ↦ −(NZ)⁻¹`. For a lattice `L` of level `N` it exchanges
   `Θ_L` and the theta series of the rescaled dual `√N·L^∨`. Reachable first step: the inversion
   for a lattice that is not unimodular, `Θ_L(−Z⁻¹) = covol(L)^{−n} (−i)^{nk} det(Z)^k Θ_{L^∨}(Z)`.
3. *Frobenius.* It exists in characteristic `p`, on the reduction of a modular curve or abelian
   variety; its link to modular forms is the Eichler–Shimura relation `T_p = Frob + Ver`. Nothing
   reachable yet on the Siegel side; recorded as a destination.

### S11(a). Every `Z ∈ ℍ_n` is a polarized Hodge structure of weight one (`ComplexStructure.lean`, `Hodge.lean`, 13 Nov 2026)

**Statement.** For `Z = X + iY ∈ ℍ_n` let `J_Z = (−XY⁻¹, −Y − XY⁻¹X; Y⁻¹, Y⁻¹X)` (`complexStructure`).
Then the standard symplectic form on `ℤ^{2n}` is a Riemann form for `J_Z`
(`isRiemannForm_siegelACS`), so `Z` defines a polarized effective Hodge structure of weight one on
`ℤ^{2n}` in TauCeti's sense (`siegelHodgeStructure`, `siegelPolarization`). The lattice and the
form are the same for all `Z`; only the complex structure moves. TauCeti had the one point `Z = i·1`.

| Step | Outline |
|---|---|
| Where `J_Z` comes from | `(x, y) ↦ x + Zy` identifies `ℝⁿ ⊕ ℝⁿ` with `ℂⁿ` and `ℤⁿ ⊕ ℤⁿ` with the period lattice `ℤⁿ + Zℤⁿ`; `J_Z` is multiplication by `i` (`period_complexStructure_re`, `_im`: if `(x′, y′) = J_Z(x, y)` then `x′ + Xy′ = −Yy` and `Yy′ = x + Xy`) |
| `J_Z² = −1` | block multiplication; each block is a noncommutative polynomial identity plus `YY⁻¹ = 1` |
| `J_Zᵀ J J_Z = J` | `J_Zᵀ J = G_Z := (Y⁻¹, Y⁻¹X; XY⁻¹, Y + XY⁻¹X)` (uses `X`, `Y` symmetric), then `G_Z J_Z = J` |
| Positivity | `G_Z = Tᵀ·diag(Y⁻¹, Y)·T` with `T = (1 X; 0 1)` invertible; `Y`, `Y⁻¹` positive definite |
| To TauCeti | coordinates on `ℝ ⊗ ℤ^{2n}`; the three matrix facts are exactly the fields of `IsRiemannForm`; `IsRiemannForm.polarization` then gives the polarized Hodge structure |

`G_Z` is the matrix of the roadmap's S7(b) remark (the coupling matrix of the original investigation
is a block of its inverse). Not proved: equivariance under `Sp(2n, ℤ)` (S11(b)); that `Z ↦` this point
is injective; anything about curves. Standard axioms only.

### S11(b). `Sp(2n, ℝ)` permutes the complex structures `J_Z` (`Equivariance.lean`, 13 Nov 2026)

**Statement.** For `γ = (A B; C D) ∈ Sp(2n, ℝ)` put `g_γ = (Dᵀ Bᵀ; Cᵀ Aᵀ) = σγᵀσ`, `σ = (0 1; 1 0)`
(`periodAction`). Then `g_γ J_{γZ} = J_Z g_γ` (`periodAction_mul_complexStructureOf_act`,
`complexStructureOf_smul`). `g_γ` is symplectic, `g_{γγ′} = g_{γ′}g_γ`, and `g_γ⁻¹ = εγε` with
`ε = diag(1, −1)`, so `J_{γZ} = h J_Z h⁻¹` with `h = εγε` (`complexStructureOf_act`).

| Step | Outline |
|---|---|
| The period map as a matrix | `φ_Z(x, y) = x + Zy` is the complex matrix `Π_Z = (1 Z; 0 0)` (`periodMatrix`) |
| `J_Z` is multiplication by `i` | `Π_Z · J_Z = i · Π_Z` (`periodMatrix_mul_complexStructureOf`): two block identities using `Z = X + iY`, `YY⁻¹ = 1` |
| `J_Z` is the only such real matrix | if `Π_Z N = Π_Z N′` with `N, N′` real then `N = N′` (`periodMatrix_mul_cx_injective`): real and imaginary parts of `K₁ + ZK₂ = 0` give `YK₂ = 0`, then `K₁ = 0` |
| How `γ` moves the period map | `Π_Z · g_γ = (CZ + D)ᵀ · Π_{γZ}` (`periodMatrix_mul_periodAction`): first block is `(CZ + D)ᵀ = ZCᵀ + Dᵀ`; second is `(CZ + D)ᵀ(γZ) = (AZ + B)ᵀ`, which is the symmetry of `γZ` (`key_transpose`) |
| Conclusion | `Π_Z g_γ J_{γZ} = (CZ+D)ᵀ Π_{γZ} J_{γZ} = i (CZ+D)ᵀ Π_{γZ} = i Π_Z g_γ = Π_Z J_Z g_γ`, then uniqueness |

The reason in one line: `(CZ + D)ᵀ` is a *complex* linear map `ℂⁿ → ℂⁿ`, so it commutes with `i`.
That is also why `det(CZ + D)` is the automorphy factor: it is the determinant of the map between
the two complex vector spaces. Not yet done: the same statement for TauCeti's `HodgeStructure`
objects (transport of `siegelHodgeStructure` along the lattice automorphism `g_γ` for
`γ ∈ Sp(2n, ℤ)`). Standard axioms only.

### S11(e). The Siegel upper half-space is Kähler (`Kaehler.lean`, `KaehlerCalculus.lean`, 13 Nov 2026)

The author's suggestion of 13 Nov 2026. `ℍ_n` is an open subset of the complex vector space of
symmetric matrices, so its tangent space at every point is that space and its complex structure
is multiplication by `i` (constant, hence integrable). A Kähler structure is then a positive
definite Hermitian form `h_Z` on tangent vectors whose imaginary part is a closed 2-form.

Mathlib's `KaehlerDifferential` is the algebraic module of differentials,
a different thing. TauCeti has the pointwise linear algebra (`AlmostComplexStructure.kahlerForm`)
and, on manifolds, `SmoothTwoForm.IsSymplectic` and `Compatible`. The statement is proved here unpacked, on the open set.

At `Z = X + iY`: `h_Z(U, V) = tr(Y⁻¹ U Y⁻¹ Vᴴ)` (`hermForm`).

1. **Hermitian and positive definite** (`hermForm_conj`, `hermForm_self_pos`). Write
   `Y⁻¹ = S Sᵀ` (square root, `exists_mul_transpose_of_posDef`). Then
   `h(U, U) = tr(A Aᴴ)` with `A = Sᵀ U S`, which is `> 0` unless `A = 0`, i.e. `U = 0`.
2. **Invariant under `Sp(2n, ℝ)`** (`hermForm_act`). With `Q = CZ + D`:
   `(Im γZ)⁻¹ = Q (Im Z)⁻¹ Qᴴ` (`cx_inv_im_act`, from `imH_act`), and also `= Q̄ (Im Z)⁻¹ Qᵀ`
   by transposing (`cx_inv_im_act'`). The tangent action is `U ↦ Q⁻ᵀ U Q⁻¹` (`tangentAct`).
   Substituting, every `Q` cancels against a `Q⁻¹` (`trace_conj_aux`).
3. **`tangentAct` is the derivative of the action, and the action is holomorphic**
   (`hasDerivAt_act`). Product and inverse rules give the derivative
   `(A − γZ·C) U Q⁻¹`; and `A − γZ·C = Q⁻ᵀ` (`sub_act_mul_eq`) because `γZ` is symmetric and
   `Qᵀ A − Nᵀ C = 1` by the symplectic relations.
4. **`h = g − iω`** on symmetric matrices (`hermForm_eq`), with real forms
   `g(U,V) = tr(PU₁PV₁) + tr(PU₂PV₂)`, `ω(U,V) = tr(PU₁PV₂) − tr(PU₂PV₁)`, `P = Y⁻¹`,
   `U = U₁ + iU₂`. `ω(U,V) = g(iU,V)`, `g(iU,iV) = g(U,V)`, `ω` alternating, `g` symmetric and
   positive definite on symmetric matrices (`metricForm_self_pos`).
5. **`dω = 0`** (`kaehlerForm_closed`). `d/dt (Y + tW₂)⁻¹ = −P W₂ P` (`hasDerivAt_matrix_inv`,
   from Mathlib's derivative of `Ring.inverse`). So
   `D_W ω(U,V) = −tr(PW₂PU₁PV₂) − tr(PU₁PW₂PV₂) + tr(PW₂PU₂PV₁) + tr(PU₂PW₂PV₁)`
   (`hasDerivAt_kaehlerForm`), and the cyclic sum over `(W,U,V)` cancels in pairs by the cyclic
   invariance of the trace (`dKaehlerForm_cyclic`). No symmetry of the matrices is used.
6. **Potential** `φ = −log det Y`. Jacobi's formula on a line (`hasDerivAt_det_line`, from
   Mathlib's `det_one_add_smul`) gives `D_V φ = −tr(P V₂)` (`hasDerivAt_potential`), then
   `D²φ(U,V) = tr(PU₂PV₂)` (`hasDerivAt_dPotential`). Hence
   `g(U,V) = D²φ(U,V) + D²φ(iU,iV)` (`metricForm_eq_hessForm`), which is `g = 4 Re ∂∂̄φ`, and
   `ω(U,V) = D²φ(V,iU) − D²φ(U,iV)` (`kaehlerForm_eq_hessForm`): `ω` is exact with primitive
   `θ(U) = −Dφ(iU) = tr(P U₁)`. Also `φ(γZ) = φ(Z) + log|det(CZ+D)|²` (`potential_act`).

Form of the statements: derivatives are taken along lines `t ↦ Z + tW` (`HasDerivAt` in one
variable), at every point with `Im Z` invertible. Not done: packaging as a `SmoothTwoForm` on a
manifold structure for `ℍ_n` (TauCeti's `IsSymplectic`, `Compatible`), and `extDeriv ω = 0` in
Mathlib's sense. Not done either: the metric descends to `Sp(2n, ℤ)\ℍ_n`, which is an orbifold.

### S17(a). The degree-two theta series as two variables and a coupling (`ThetaCoupled.lean`, 15 Nov 2026)

The author's picture of 15 Nov 2026 (two fields `Z11`, `Z22` coupled through `Z12`), made exact for
theta series. With `Z = (τ z; z τ')` and a pair `(u, v)` of lattice vectors,
`tr(G(u,v) Z) = ‖u‖²τ + 2⟪u,v⟫z + ‖v‖²τ'` (`thetaTerm_two`).

1. `siegelTheta_two`: `Θ⁽²⁾(τ, z, τ') = ∑_{v ∈ L} e^{πi‖v‖²τ'} ϑ_L(τ; z, v)` with
   `ϑ_L(τ; z, v) = ∑_{u ∈ L} e^{πi‖u‖²τ + 2πi⟪u,v⟫z}` (`jacobiThetaL`). Proof: the series over
   `L²` is absolutely summable (`summable_thetaTerm`), so it can be summed over `v` and then `u`
   (`Summable.tsum_prod`); pull the `v`-factor out.
2. `jacobiThetaL_zero`: at `z = 0` the inner sum is the degree-one theta series, for every `v`.
   This recovers `Θ⁽²⁾(diag(τ, τ')) = Θ(τ)Θ(τ')`.
3. `jacobiThetaL_add_one`: period 1 in `z` when `⟪u, v⟫ ∈ ℤ` for all `u`: each term changes by
   `e^{2πi⟪u,v⟫} = 1`.
4. `jacobiThetaL_add_tau`: `ϑ(τ; z + τ, v) = e^{−πi‖v‖²(τ + 2z)} ϑ(τ; z, v)` for `v ∈ L`: replace
   `u` by `u + v` in the sum and expand `‖u + v‖²`.

3 and 4 are the elliptic laws of a Jacobi form of index `‖v‖²/2`. Not done: grouping the `v` with
`‖v‖² = 2m` into the Fourier–Jacobi coefficient `φ_m`, its modular law in `τ`, the definition of
Jacobi forms, and `φ_m = φ₁ | V_m` (roadmap S5).

### S15(a). The orthogonal group of the lattice and the theta series (`ThetaOrthogonal.lean`, 13 Nov 2026)

**Statement.** `latticeOrthogonalGroup L` is the group `O(L)` of isometries `g` of the ambient
space with `g(L) = L`. It acts on tuples (`orthAct`); the Gram matrix and so every theta term is
invariant (`gramL_orthAct`, `thetaTerm_orthAct`); the action commutes with the action of integral
matrices on the index (`orthAct_tupleMul`). Isometric lattices have the same theta series in every
degree (`siegelTheta_map_isometry`). Proofs are one line each: an isometry preserves inner
products. Standard axioms only.

What this is the start of: `Lⁿ = L ⊗ ℤⁿ` carries `O(L)` on the left factor and `GL(n, ℤ)` on the
right. `Sp(2n, ℤ)` extends the `GL(n, ℤ)` action, not on `Lⁿ` but on functions on it (the theta
series). See S15(c).

### S15(b). Quadratic Hamiltonians are `sp(2n, ℝ)`; the oscillator of `Z` (`Hamiltonian.lean`, 13 Nov 2026)

**Statement.** Phase space `ℝⁿ ⊕ ℝⁿ ∋ z = (q, p)`; `H_K(z) = ½ zᵀKz` for `K` symmetric; Hamilton's
equations are `z′ = −JKz` (`hamiltonianField K`, with Mathlib's `J = (0 −1; 1 0)`).

| Result | Outline |
|---|---|
| `A ∈ sp(2n, ℝ) ⟺ JA` symmetric (`mem_sp_iff_isSymm`) | Mathlib's `sp` is `AᵀJ = −JA`; transpose `JA` |
| `sp(2n, ℝ) = {−JK : K symmetric}` (`mem_sp_iff_exists`) | `K = JA`, and `−J(JA) = A` |
| `[X_K, X_L] = X_{{K, L}}`, `{K, L} = LJK − KJL` (`lie_hamiltonianField`) | noncommutative ring identity |
| `½ zᵀ{K, L}z = (Kz)·(X_L z)` (`dotProduct_poissonBracket`) | `K`, `L` symmetric and `J` antisymmetric; the right side is the derivative of `H_K` along the flow of `H_L`, given `∇H_K = Kz` (that one line of calculus is not formalised) |
| Energy conservation `(Kz)·(X_K z) = 0` | `{K, K} = 0` |
| `exp(tA) ∈ Sp(2n, ℝ)` for `A ∈ sp` (`exp_smul_mem_symplecticGroup`) | `J Aᵀ J⁻¹ = −A`, so `J exp(Aᵀ) = exp(−A) J` (Mathlib `Matrix.exp_conj`), so `exp(A) J exp(A)ᵀ = J` |
| `exp((s+t)A) = exp(sA)exp(tA)` (`exp_add_smul`) | Mathlib `Matrix.exp_add_of_commute` |
| `X_{G_Z} = −J_Z` (`hamiltonianField_metricMatrix`) | `G_Z J_Z = J` and `J_Z² = −1` from S11(a) |
| `exp(tM) = cos t + sin t·M` if `M² = −1` (`exp_smul_of_mul_self_eq_neg_one`) | `a + bi ↦ a + bM` is a continuous ring homomorphism `ℂ → Mat`; apply it to `e^{it} = cos t + i sin t` (Mathlib `NormedSpace.map_exp`, `Complex.liftAux`) |
| Flow of the oscillator of `Z` is `cos t − sin t·J_Z`, period `2π` | the two rows above |

So a point `Z ∈ ℍ_n` is the same thing as a harmonic oscillator on phase space with all
frequencies 1: the Hamiltonian `½ zᵀG_Zz`, whose flow is rotation by `−t` in the complex structure
`J_Z`. `Z = i·1` is the standard oscillator `½(|q|² + |p|²)`. Standard axioms only.

### S15(c). The pair `(O(S), Sp(2n))` inside one symplectic group (`DualPair.lean`, 13 Nov 2026)

**Statement.** For `S` symmetric `m × m` and `J` the standard symplectic matrix: `S ⊗ J` is
alternating (`transpose_kronecker_J`), nondegenerate if `S` is (`isUnit_det_kronecker_J`); if
`gᵀSg = S` and `γ ∈ Sp(2n)` then `g ⊗ γ` preserves `S ⊗ J` (`kronecker_preserves`); `g ⊗ 1` and
`1 ⊗ γ` commute (`kronecker_one_commute`). Over any commutative ring; proofs are
`(A ⊗ B)(C ⊗ D) = AC ⊗ BD`. Standard axioms only.

Not done: identifying `S ⊗ J` with the standard `J` of size `2nm` after reindexing (so that the
pair literally lands in Mathlib's `symplecticGroup (m × n)`); that each group is the full
centraliser of the other (Howe's "dual pair" property); the Weil representation.

### Where Spin, orthogonal groups and the metaplectic group stand in the libraries (checked 13 Nov 2026 at our pins)

Survey of TauCeti and Mathlib by text search and reading module headers; the two statements marked
(read) were opened and checked, the rest are as reported by the survey.

| Topic | What exists | Where |
|---|---|---|
| Spin group | Mathlib defines `spinGroup Q` for any quadratic form, no covering statement. TauCeti: `spinToSpecialOrthogonal`, kernel `{±1}` (`mem_ker_spinToSpecialOrthogonal_iff`, `card_ker_… = 2`), surjective over separably closed fields and for positive definite real forms; over `ℝ` in indefinite signature the image is the identity component of `SO` | TauCeti `LinearAlgebra/CliffordAlgebra/Spin/`, `Topology/Algebra/CliffordAlgebra/Spin/` |
| Topology of Spin | compact `Spin(n) → SO(n)` is a covering map; `Spin(n)` simply connected and the universal cover of `SO(n)` for `n ≥ 3`; `π₁(SO(n)) ≅ ℤ/2` | `…/Spin/Covering.lean`, `SimplyConnected.lean`, `UniversalCover.lean` |
| Low-rank isomorphisms | `Spin(3) ≅ SU(2)`; **`Spin(2,1) ≅ SL₂(ℝ)`** (`TauCeti.realSpinTwoOneEquivSpecialLinear`); **`Spin(3,1) ≅ SL₂(ℂ)`** (`TauCeti.realSpinThreeOneEquivSpecialLinear`, read); `Spin(2,2) ≅ SL₂(ℝ)²`; `Spin(4) ≅ SU(2)²` | `LinearAlgebra/CliffordAlgebra/Spin/Real/` |
| `Spin₅ ≅ Sp₄` | over a field `K`: for `Q` nondegenerate of rank 5 whose even Clifford algebra is `M₄(K)`, `spinGroup Q ≃* symplecticGroup (Fin 2) K` (`exists_spinGroupEquivSymplecticGroup_of_finrank_eq_five`, read). The real signature `(3,2)` case, which would give `Spin(3,2) ≅ Sp(4, ℝ)` with the same `symplecticGroup (Fin 2) ℝ` that acts on our `ℍ₂`, is **not stated**: it needs the splitting `C₀(3,2) ≅ M₄(ℝ)` | `…/Spin/LowRank/Symplectic.lean` |
| Orthogonal group of a form | `TauCeti.QuadraticMap.orthogonalGroup Q : Subgroup (M ≃ₗ[R] M)`, `specialOrthogonalGroup`; closed, compact iff definite | `LinearAlgebra/QuadraticForm/OrthogonalGroup/`, `Topology/Algebra/QuadraticForm/OrthogonalGroup/` |
| `O(L)` of a lattice | For TauCeti's *rational* model `IntegralLattice`: a group structure on `Isometry L L`, `det`, `specialOrthogonalGroup`, `weylGroup`; `card_isometry_typeE₈RootLattice = 696729600`, generated by root reflections; mass of the `E₈` genus. For the *real* model (`ZLattice`, the one our theta series use): no group, only invariance lemmas under `ZLattice.comap` (`thetaSeries_comap`, `gaussSum_comap`, …) | `LinearAlgebra/IntegralLattice/Isometry/`, `NumberTheory/IntegralLattice/` |
| Genus, mass | `SameGenus`, `mass`, local densities, Conway–Sloane; **no** Siegel mass formula as a theorem; **no** spinor genus | `NumberTheory/IntegralLattice/` |
| Theta with harmonic polynomials | not found | |
| Odd rank, half-integral weight, theta multiplier, metaplectic group, Weil representation | not found; TauCeti's inversion and Hecke–Schoeneberg files assume rank `2k` | |
| Heisenberg group | `TauCeti.HeisenbergGroup R` (triples, topology, pro-`p`); no Schrödinger representation, no Stone–von Neumann | `GroupTheory/SpecificGroups/Heisenberg.lean` |
| `sp`, `so` | Mathlib `LieAlgebra.Symplectic.sp`, `LieAlgebra.Orthogonal.so`, `so'` | `Mathlib/Algebra/Lie/Classical.lean` |
| Hamiltonian mechanics, Poisson bracket | not found in Mathlib or TauCeti (text search) | |

AxiomMath repositories (GitHub code search across the organisation, 13 Nov 2026; file names only,
nothing opened or built): CFSG has Spin groups of Lie type over finite fields
(`CFSG/LieType/Universal/Spin/`, `CurtisTits/Spin.lean`), orthogonal groups and Heisenberg groups
in the finite-group setting. No hits for "spinor genus" or "Poisson bracket". A repository not on
our list, `AxiomMath/DedekindZetaZeroFree` (Apache-2.0, last pushed 13 Oct 2026), has a
`Metaplectic/` directory (`Weil/`, `Kubota/`, `Torus/`, `Iwasawa/`, `Intertwining/`, …; file names
such as `Weil/ThetaAndQuadraticOperators.lean`, `Weil/GlobalPhaseProductAndThetaSymmetries.lean`,
`Torus/FiniteHeisenbergInducingData.lean`). Its README states the result as `ζ_K(s) ≠ 0` for
`Re(s) > 31/32` for every number field `K`, formalising a paper by Cureton and Thorner; that is
the repository's own claim, not checked here. To read before building anything metaplectic.

Overlap to resolve later: our `latticeOrthogonalGroup` is the real-model counterpart of TauCeti's
`Isometry L L`; the bridge is TauCeti's `realModel`.

### S13(b), first half. Period polynomials are values of parabolic cocycles (`Cohomology/PeriodCocycle.lean`, 13 Nov 2026)

**What TauCeti already has.** `periodPolynomials R w = ker(1 + S) ∩ ker(1 + U + U²)` in binary
forms of degree `w` (`U = TS`); the period polynomials of a cusp form; and the full level-one
Eichler–Shimura isomorphism `periodPolynomialEquiv : (M_k × S_k) ≃ₗ[ℂ] W_w`, Hecke-equivariant,
with the Popa–Zagier trace identity. Also `S² = 1`, `U³ = 1` and generation of `PSL(2, ℤ)` by
`S, U` (`Modular/Relations.lean`).

**Statement proved here.** A 1-cocycle is `φ : SL(2, ℤ) → V_w` with `φ(γδ) = φ(γ)∣δ + φ(δ)`
(`IsCocycle`); it is parabolic if `φ(T) = 0`. For `w` even and `2` invertible:
`φ(S) ∈ W_w` (`IsCocycle.map_S_mem_periodPolynomials`), and a cocycle is determined by `φ(S)`,
`φ(T)` (`IsCocycle.ext_of_S_T`), so `φ ↦ φ(S)` is injective on parabolic cocycles. Coboundaries
`γ ↦ P∣γ − P` are cocycles (`IsCocycle.coboundary`).

| Step | Outline |
|---|---|
| `φ(1) = 0`, `φ(γ⁻¹) = −φ(γ)∣γ⁻¹` | cocycle rule on `1·1` and `γγ⁻¹` |
| `φ(−1) = 0` | `(−1)² = 1` and `−1` acts trivially for even `w`: `2φ(−1) = 0` |
| `P + P∣S = 0` for `P = φ(S)` | cocycle rule on `S·S = −1` |
| `φ(U) = P` | `φ(TS) = φ(T)∣S + φ(S)` and `φ(T) = 0` |
| `P + P∣U + P∣U² = 0` | cocycle rule on `U·U·U = −1` |
| determined by `S`, `T` | the set where two cocycles agree is closed under products and inverses; `S, T` generate (Mathlib `SL2Z_generators`) |

**Still needed for the full statement** `W_w ≅ Z¹_par(SL(2, ℤ), V_w)`: the converse, that every
`P ∈ W_w` is `φ(S)` of a parabolic cocycle. This needs the presentation
`PSL(2, ℤ) = ⟨S, U | S², U³⟩` (free product of `ℤ/2` and `ℤ/3`).
After that: the quotient by coboundaries with `P∣T = P` gives parabolic `H¹`, and the comparison
with Mathlib's `groupCohomology` (`RepresentationTheory/Homological/GroupCohomology/LowDegree.lean`).
Standard axioms only.

### S13(b), second half. From a period polynomial to a cocycle; the Eisenstein coboundary (`Cohomology/PeriodCocycleConverse.lean`, `EisensteinCoboundary.lean`, 13 Nov 2026)

**Statement (converse).** Given the presentation of `PSL(2, ℤ)` (`HasPresentation G`: for `s, u ∈ G`
with `s² = 1`, `u³ = 1` there is a homomorphism `S ↦ s`, `U ↦ u`), for `G` the permutations of
`V_w`: for `w` even and `P ∈ W_w` there is a cocycle `φ` with `φ(T) = 0`, `φ(S) = P`
(`exists_cocycle_of_mem_periodPolynomials`).

| Step | Outline |
|---|---|
| affine maps | `A_{γ,c} : v ↦ v∣γ + c` (`aff`); `A_{δ,d} ∘ A_{γ,c} = A_{γδ, c∣δ + d}` (`aff_mul_aff`); `A_{γ,c}⁻¹ = A_{γ⁻¹, −c∣γ⁻¹}` |
| the relations | `A_{S,P}² = A_{−1, P∣S + P} = 1` is the first condition of `W_w`; `A_{U,P}³ = A_{−1, P∣U² + P∣U + P} = 1` is the second (`−1` acts trivially, `w` even) |
| the homomorphism | the presentation gives `Ψ : SL(2, ℤ) → Perm(V_w)` with `Ψ(S) = A_{S,P}⁻¹`, `Ψ(U) = A_{U,P}⁻¹` |
| the cocycle | by induction over the generators, `Ψ(γ)⁻¹ = A_{γ, c}` for some `c`; put `φ(γ) = Ψ(γ)⁻¹(0)`; the composition rule is the cocycle rule |
| parabolic | `P = φ(U) = φ(T)∣S + φ(S) = φ(T)∣S + P`, so `φ(T)∣S = 0`, so `φ(T) = 0` |

**Statement (Eisenstein).** `Y^w∣T = Y^w` and `Y^w∣S = X^w`, so the coboundary of `Y^w` is a
parabolic cocycle with value `X^w − Y^w` at `S` (`eisensteinCocycle_S`), TauCeti's
`eisensteinPeriodPolynomial`. So parabolic `H¹` is `W_w` modulo the line of `X^w − Y^w`; with
TauCeti's `W_w ≅ M_k × S_k` this is the Eichler–Shimura statement `H¹_par ≅ S_k ⊕ S_k`
(the quotient and that last identification are not yet written in Lean). Standard axioms only.

### S13(b), completed. `PSL(2, ℤ) = ⟨S, U | S², U³⟩` and `W_w` = values of parabolic cocycles (`Cohomology/Presentation.lean`, `PeriodCocycleIff.lean`, 13 Nov 2026)

**Statement.** For any group `G` and `s, u ∈ G` with `s² = 1`, `u³ = 1` there is a homomorphism
`PSL(2, ℤ) → G` with `S ↦ s`, `U = TS ↦ u` (`exists_hom_of_relations`); it is unique
(`hom_ext_S_U`); `coprodEquiv : C₂ * C₃ ≃* PSL(2, ℤ)`. Consequently, for `w` even and `2`
invertible: `P ∈ W_w ⟺ P = φ(S)` for a 1-cocycle `φ` with `φ(T) = 0`
(`mem_periodPolynomials_iff_exists_cocycle`), and that cocycle is unique
(`existsUnique_cocycle_of_mem_periodPolynomials`).

The presentation was written from the plan below and re-checked
(build, no `sorry`, standard axioms only, statement as specified).

| Step | Outline |
|---|---|
| factors | `C₂ = Multiplicative (ZMod 2)`, `C₃ = Multiplicative (ZMod 3)`, mapped to `S` and `U` |
| ping-pong space | integer `2 × 2` matrices with `M ↦ gMgᵀ` (`−1` acts trivially, so `PSL(2, ℤ)` acts) |
| ping-pong sets | symmetric `(a b; b c)` with `a, c ≥ 0` and `b < 0` (`X₀`), resp. `b > 0` (`X₁`) |
| inclusions | `S : (a, b, c) ↦ (c, −b, a)` sends `X₁` into `X₀`; `U : (a, b, c) ↦ (a − 2b + c, a − b, a)` and `U² : ↦ (c, c − b, a − 2b + c)` send `X₀` into `X₁` |
| injectivity | Mathlib's ping-pong lemma for free products (`Monoid.CoprodI.lift_injective_of_ping_pong`) |
| surjectivity | `S, U` generate (TauCeti `closure_coe_S_coe_T_mul_coe_S`) |

Not found in Mathlib or TauCeti (two text searches). Still to write:
parabolic `H¹` as the quotient `W_w / ⟨X^w − Y^w⟩`, and the comparison with Mathlib's
`groupCohomology`.

### S13(b'), parabolic cohomology and Eichler–Shimura (`Cohomology/Parabolic.lean`, `EichlerShimura.lean`, 13 Nov 2026)

Objects: `Cochain R w` (functions `SL(2, ℤ) → V_w`), `cocycles`, `coboundaryMap v = (γ ↦ v∣γ − v)`,
`parabolicCocycles` (cocycles with `φ(T) = v∣T − v` for some `v`), and
`ParabolicH1 R w = parabolicCocycles ⧸ coboundaries`.

1. **`W_w → H¹_par` is onto** (`periodToH1_surjective`, `2` invertible, `w` even). For a period
   polynomial `P` let `φ_P` be the unique cocycle with `φ(T) = 0`, `φ(S) = P`
   (`cocycleOfPeriod`); uniqueness makes `P ↦ φ_P` linear (`periodToCocycle`). Given a parabolic
   `φ` with `φ(T) = v∣T − v`, the cocycle `φ − ∂v` vanishes at `T`, so it is `φ_P` for
   `P = (φ − ∂v)(S) ∈ W_w`, and `[φ] = [φ_P]`.
2. **Kernel** (`periodToH1_eq_zero_iff`): `[φ_P] = 0` iff `P = v∣S − v` for some `v` with
   `v∣T = v`. (If `φ_P = ∂v`, evaluate at `T` and at `S`; conversely `∂v` is a cocycle vanishing
   at `T` with value `P` at `S`, so it is `φ_P`.)
3. **Forms fixed by `T` are multiples of `Y^w`** over a field of characteristic zero
   (`eq_smul_yPow_of_act_T`). Dehomogenise: `p(x) = P(x, 1)` (`dehom`). Then `P∣T = P` becomes
   `p(x + 1) = p(x)` (`dehom_linearSubst_T`), so `p − p(0)` vanishes at every natural number and
   is zero (`eq_C_of_comp_X_add_one`). Dehomogenisation is injective on forms of fixed degree
   (TauCeti's `dehomogenize_injOn`), and `Y^w ↦ 1`.
4. Hence the kernel is the line of `X^w − Y^w` (`ker_periodToH1`, using
   `eisensteinCocycle_S`), and **`W_w ⧸ ⟨X^w − Y^w⟩ ≃ H¹_par`** (`parabolicH1Equiv`).
5. **Eichler–Shimura** (`eichlerShimuraParabolic`, `w` even, `w ≠ 0`, over `ℂ`):
   `S_{w+2} × S_{w+2} ≃ H¹_par`, `(f, g) ↦ [r_f⁺ + r_g⁻]`. TauCeti gives
   `periodPolynomialEquiv : M_k × S_k ≃ W_w` with `(E_k, 0) ↦ X^w − Y^w`
   (`extendedEvenPeriodPolynomialEquiv_E`) and `M_k = S_k ⊕ ℂE_k`
   (`isCompl_cuspFormSubmodule_span_E`). Injective: if the class is zero then
   `(f, g) = c·(E_k, 0)`, so `g = 0` and `f ∈ S_k ∩ ℂE_k = 0`. Surjective: write
   `F = f + cE_k`; the `E_k` part maps to the class of `X^w − Y^w`, which is zero.
   Corollary `finrank_parabolicH1`: `dim H¹_par = 2 dim S_{w+2}`.

Lean obstacle met and worked around: for a submodule `p` of TauCeti's
`homogeneousSubmodule (Fin 2) R w` (or of functions into it), `p ⧸ q` and `q.mkQ` fail to
elaborate (the unifier does not match the two `AddCommMonoid` instance paths on `↥p`). Wrapping
the ambient types in definitions `Cochain`, `PeriodSpace` with their instances declared once
fixes it. `PeriodSpace R w` is `W_w` (`periodSpaceEquiv` is the identity).

Not done: the comparison with Mathlib's `groupCohomology` (left action, `Rep` category); Hecke
operators on `H¹_par` and the Hecke-equivariance of the isomorphism; the full `H¹` (which also
contains the Eisenstein class).

### S10(d), first step. A Siegel form on block-diagonal matrices (`Siegel/BlockDiagonal.lean`, 13 Nov 2026)

**Statement.** `diag(Z₁, Z₂) ∈ ℍ_{n+m}` (`isSiegel_fromBlocks`). The embedding
`ι : (A B; C D) ↦ (A⊕1, B⊕0; C⊕0, D⊕1)` (`blockEmbed`) maps `Sp(2n)` into `Sp(2(n+m))`
(`blockEmbed_mem`, over any commutative ring), with `ι(γ)·diag(Z₁, Z₂) = diag(γZ₁, Z₂)`
(`act_blockEmbed`) and the same automorphy factor (`j_blockEmbed`). Hence for a Siegel modular form
`F` of degree `n + m`, weight `k`, and `γ ∈ Sp(2n, ℤ)`:
`F(diag(γZ₁, Z₂)) = det(CZ₁ + D)^k F(diag(Z₁, Z₂))` (`SiegelModularForm.restrict_smul`).
Proofs: block multiplication; `(CZ + D)` becomes `diag(CZ₁ + D, 1)`. The restriction is holomorphic
(`isHolomorphic_restrictLeft`: compose with the affine map `X ↦ diag(X, Z₂)`). **Obstacle, resolved
15 Nov 2026:** boundedness of `Z₁ ↦ F(diag(Z₁, Z₂))` on `Im Z₁ ≥ c` for *fixed* `Z₂` does not
follow from our definition, which bounds `F` on one region only. It follows from the Fourier
expansion (S4, `exists_bound_of_pos`), and `SiegelModularForm.restrictLeft` in
`BlockRestriction.lean` is now a `SiegelModularForm n k`. The homomorphism of graded rings
`M_*(Sp(2(n+m))) → M_*(Sp(2n))` is still to be written down. The
theta case `Θ(diag(Z₁, Z₂)) = Θ(Z₁)Θ(Z₂)` was already in `Theta.lean`. Standard axioms only.

### S10(c), second half. The `sl₂` of Ramanujan's vector field (`SerreDerivative/Sl2.lean`, 13 Nov 2026)

**Statement.** On `ℂ[X₀, X₁, X₂]`: `L` (`ramanujanDerivation`), `W` (`weightDerivation`,
`Xᵢ ↦ (2, 4, 6)ᵢXᵢ`), `δ = −12 ∂/∂X₀` (`loweringDerivation`) satisfy `[W, L] = 2L`, `[W, δ] = −2δ`,
`[L, δ] = W`. Two derivations of a polynomial ring agree if they agree on the variables, so each
relation is three small computations. Standard axioms only.

### Palomar-ready folders added 13 Nov 2026

| Folder | Statement | Comparator |
|---|---|---|
| `tau-track/TauTrack/SymplecticGeneration` | `Sp(2n, ℤ)` generated by `J`, translations, `GL(n, ℤ)`; Challenge and proof import only Mathlib | passes |
| `tau-track/TauTrack/SerreDerivative` | `∂₁₂Δ = 0`; `DΔ = E₂Δ`; `D(P(E₂,E₄,E₆)) = (LP)(E₂,E₄,E₆)`; Challenge and proof import only Mathlib | passes |

Both built against the Mathlib commit pinned by TauCeti, not Mathlib v4.35.0; the public results
repository is on v4.35.0, so promotion needs a version check first.

### Sources read for cusp forms and Haar measure (11 Nov 2026)

Wikipedia, *Cusp form*, *Cuspidal representation*, *Haar measure* (the author's links).

- Cusp form = zero constant Fourier coefficient at every cusp. Petersson product
  `∫_{Γ\ℍ} f·conj(g)·y^k dx dy/y²`, finite when one of the two is a cusp form;
  `M_k = E_k ⊕ S_k` orthogonally. Adelic form: constant term `∫_{U(k)\U(𝔸)} φ(ug) du` along
  every proper parabolic vanishes. The page does not treat Siegel forms.
- `L²₀(G(K)\G(𝔸), ω)` is a Hilbert space and is a Hilbert direct sum of irreducibles, each with
  finite multiplicity (cited there: Cogdell–Kim–Murty, *Lectures on Automorphic L-functions*).
  This is the representation-theoretic form of S9(e),(f).
- Haar: unique left-invariant Radon measure up to scale; `GL(n, ℝ)` has `dX/|det X|^n`; an
  invariant measure on `G/H` exists iff `Δ_G|_H = Δ_H`. For us `ℍ_n = Sp(2n, ℝ)/U(n)`, both
  unimodular, so the invariant measure exists and is unique up to scale; it is
  `(det Y)^{−(n+1)} dX dY`.
- None of the three pages mentions Heegner numbers, class numbers or volumes.
- Mathlib already has degree one: `Analysis/Complex/UpperHalfPlane/Measure.lean` defines
  `dx dy/y²` on `ℍ` and proves `SMulInvariantMeasure (GL (Fin 2) ℝ) ℍ volume`. This is S9(b)
  for `n = 1` and the template for general `n`.

On Heegner numbers and volumes (a note, from memory, to be checked): the volume of
`Sp(2n, ℤ)\ℍ_n` is Siegel's product of `ζ(2j)` values, `j = 1..n` (`π/3` for `n = 1`); no
class-number-one condition enters. Heegner numbers do enter for groups over the ring of integers
of an imaginary quadratic field `K`: `PSL₂(𝒪_K)` acting on hyperbolic 3-space has covolume
`|d_K|^{3/2} ζ_K(2)/(4π²)` (Humbert) and its number of cusps is the class number `h_K`, so the
nine Heegner fields are exactly those with one cusp. The same holds for Hermitian modular groups
over `𝒪_K`. This ties to S8(b) (`ζ_K` for imaginary quadratic `K`).

### Source noted: Bringmann–Rolen on quantum modular forms (12 Nov 2026)

K. Bringmann, L. Rolen, *Half-integral weight Eichler integrals and quantum modular forms*,
J. Number Theory 161 (2016) 240–254, doi 10.1016/j.jnt.2015.03.001, arXiv:1409.3781 (the author's
link). **Only the abstract and the reference list were read** (the publisher page was not
accessible); the body is still to be read from the arXiv version.

- Abstract: Lawrence and Zagier studied Eichler integrals of certain half-integral weight
  modular forms; these were prototypes of Zagier's quantum modular forms. The paper develops the
  theory in general and obtains a well-defined class of quantum modular forms.
- From the reference list: Lawrence–Zagier, *Modular forms and quantum invariants of
  3-manifolds* (1999); Zagier, *Quantum modular forms* (2010); Zagier's "strange identity" for
  the Dedekind eta function (2001); Hikami on `q`-series and `L`-functions (2006).
- A reading, from memory, to be checked against the body: the half-integral weight
  forms in question are one-variable theta functions; their Eichler integrals have asymptotic
  expansions at roots of unity whose coefficients are values of `L`-functions at negative
  integers. That is the same kind of statement as roadmap S8(d) (values of `ζ_K` at negative
  integers from theta/Eisenstein data). "Quantum" refers to quantum modular forms and quantum
  invariants of 3-manifolds; no Hilbert space or spinor appears in the abstract or references.

### Source noted for later: cluster algebras (12 Nov 2026)

S. Fomin, L. Williams, A. Zelevinsky, *Introduction to Cluster Algebras. Chapters 1–3*,
arXiv:1608.05735 (total positivity; mutations of quivers and matrices; clusters and seeds).
The author's interest: the Grassmannian, geodesics, braid groups. An announcement
that AxiomMath has formalised it is reported; not yet located. Check in the next ecosystem scan. Not on the
roadmap yet.

### S9(a). The Petersson integrand is invariant (`Petersson.lean`, 11 Nov 2026)

Statement. `petersson k F G Z = conj(F(Z))·G(Z)·(det Im Z)^k`. For Siegel modular forms `F`, `G`
of weight `k` and `γ` in `Sp(2n, ℤ)`: `petersson k F G (γ·Z) = petersson k F G Z`.

1. S1 gave `Im(M·Z) = (CZ + D)⁻ᴴ · Im Z · (CZ + D)⁻¹`. Take determinants:
   `det Im(M·Z) = det Im Z / |j(M, Z)|²` (`detIm_act`).
2. `(F ∣[k] M)(Z) = j^{−k} F(M·Z)`, so the two factors `j^{−k}` and `conj(j)^{−k}` cancel
   against `|j|^{2k}` from step 1: `petersson k (F∣M) (G∣M) Z = petersson k F G (M·Z)`.
3. For modular forms `F∣γ = F`, `G∣γ = G`.
4. `petersson k F F = |F|²·(det Im Z)^k ≥ 0`.

So the integrand is a function on the quotient `Sp(2n, ℤ)\ℍ_n`. What is still missing for a
Hilbert space is on the roadmap as S9(b)–(f): the invariant measure, a finite-volume
fundamental domain, cusp forms, convergence, finite dimension.

### Sources read for the geometric side (11 Nov 2026)

- **K. Hulek, G. K. Sankaran, *The Geometry of Siegel Modular Varieties*, Adv. Stud. Pure Math.
  35 (2002), 89–156** (pp. 89–108 read). What it
  states that we can use, with its own page numbers:
  - p. 93–95: `ℍ_g` from the Riemann bilinear relations; `A_g = Sp(2g, ℤ)\ℍ_g` is the coarse
    moduli space of principally polarised abelian varieties. Our `act` is its action with
    `E = 1`.
  - p. 99: modular form of weight `k` for `Γ`: holomorphic with
    `F(Mτ) = det(Cτ + D)^k F(τ)`; "for `g = 1` one has to add the condition that `F` is
    holomorphic at the cusps, but this is automatic for `g ≥ 2`" (the Koecher principle). So
    for `n ≥ 2` our boundedness field is redundant; proving that is part of S4.
  - p. 99: Cayley transform `τ ↦ (τ − i)(τ + i)⁻¹` onto `{Z symmetric : 1 − Z Z̄ > 0}`.
  - p. 101: set-theoretically the Satake compactification is `A_g ⊔ A_{g−1} ⊔ … ⊔ A_0`.
  - p. 104–105: the stabiliser of the standard cusp is generated by four explicit kinds of
    matrix `g₁, …, g₄`; the partial quotient `τ ↦ (τ', z, t = e^{2πi τ_gg})`; the expansion
    `F = ∑_{n ≥ 0} F_n(τ', z) tⁿ`; `F` is a cusp form iff `F₀ = 0`. This is the Fourier–Jacobi
    expansion of S5 seen geometrically.
  - p. 102–103: toroidal compactification from an admissible collection of fans in
    `Sym(g', ℝ)`; depends on the fans; maps to the Satake compactification.
  - p. 104–106: weight `g + 1` forms are the invariant top-degree forms `F dτ`;
    `K = (g + 1)L − D` on a toroidal compactification; Freitag: cusp forms of weight `g + 1`
    are the canonical forms of a smooth model.
- **MathWorld, Siegel Theta Function**: `Θ(Z, s) = ∑_{t ∈ ℤ^p} exp(πi tᵀZt + 2πi tᵀs)`. This is
  the Riemann theta function (lattice `ℤ^p`, with a characteristic `s`), not the theta series
  of a general lattice. `ℤ^p` is not even, so `Θ(Z, 0)` is invariant only under `Z ↦ Z + S`
  with `S` even on the diagonal. The page's "Γ_n-invariant and meromorphic" is looser than
  what is true.
- **MathWorld, Riemann–Siegel Functions**: `Z(t) = e^{iθ(t)} ζ(1/2 + it)`,
  `θ(t) = arg Γ(1/4 + it/2) − (t/2) log π`. These concern `ζ` on the critical line. The link
  to this track is only through Siegel's name and the fact that `θ(t)` comes from the gamma
  factor of the functional equation, which itself comes from a theta inversion.
  How it ties in (the author, 11 Nov 2026; roadmap S8): the gamma factor is the Mellin transform
  of a Gaussian, so the completed zeta function is a Mellin transform of a theta series
  (Riemann for `ζ`, Hecke for the Dedekind zeta function `ζ_K`), and the functional equation is
  the theta inversion. For imaginary quadratic `K`, `ζ_K` is a sum over the class group of
  Epstein zeta functions, i.e. Mellin transforms of degree-one theta series of rank-2 lattices.
  Siegel's own contributions on this side (references to be checked by the author, stated from
  memory): the Riemann–Siegel formula (1932); values of `ζ_K` at negative integers for totally
  real `K` by restricting a Hilbert Eisenstein series to the diagonal (1969; Klingen–Siegel
  rationality); the Siegel–Weil formula (a weighted average of theta series over a genus is
  an Eisenstein series). Mathlib already has the Hardy `Z`-function (`hardyZ`).
- **MathWorld, Siegel's Theorem**: finiteness of integral points on an elliptic curve; and
  `|ξ − p/q| > A(ξ)/q^{2√r}` for algebraic `ξ` of degree `r`. Not used in this track.

### What exists elsewhere for the next stage (checked 11 Nov 2026)

- **TauCeti** (our pin): lattice theta series in degree one with the inversion law
  (`ThetaSeries/Inversion.lean`), by Poisson summation over a lattice
  (`Analysis/Fourier/PoissonSummation`) applied to the Gaussian `exp(πi(−1/τ)‖x‖²)`; the Fourier
  transform of that Gaussian has a *scalar* parameter only.
- **Cobord/ZetaThetaFunctions**: the Riemann theta function of degree `g` under the generators
  `T`, `GL`, `S` of `Sp(2g, ℤ)`, with a rank-`g` Poisson summation for a matrix Gaussian. Lean
  v4.33.0-rc1, no licence file: a guide to the route, not importable.
- **bjbraams/lean-DLMF**: Riemann theta convergence and a modular file (earlier scan: has
  `sorry`s).
- **Mathlib, CFSG, Stacks, Weil**: nothing on Siegel modular forms found (Mathlib and TauCeti by
  local text search at our pin; the AxiomMath repositories by GitHub code search).

## The Cauchy and Dirichlet algebras (`tau-track/TauTrack/CauchyDirichlet/`)

### S16(a), (b). The Dirichlet algebra acts on the Cauchy algebra; Lambert series; Noetherian (`Basic.lean`, `Noetherian.lean`, 13 Nov 2026)

**Setting.** A sequence `(a_n)_{n ≥ 1}` is a `q`-series `∑ a_n qⁿ` (`qSeries`) or an arithmetic
function. The Cauchy algebra: product of `q`-series (Cauchy, `coeff_qSeries_mul`). The Dirichlet algebra: Mathlib's
`ArithmeticFunction` with Dirichlet product. The author's witness that the two products differ
(`rings_disagree_on_zeta`) is in the June corpus and is not repeated here.

**Statement.** `V_d F(q) = F(q^d)` is an endomorphism of the Cauchy algebra (`V_mul`) with `V_d V_e = V_{de}`
(`V_V`). Put `g • F = ∑_d g(d) V_d F` (`dirichletAct`, defined by coefficients:
`∑_{d ∣ n} g(d) F_{n/d}`). Then `g • qSeries f = qSeries (g * f)` (`dirichletAct_qSeries`). So
`q`-series without constant term are a module over the Dirichlet algebra (`dirichletAct_mul`, `dirichletAct_one`,
`dirichletAct_add_left`), free of rank one on `q` (`dirichletAct_X : g • q = qSeries g`).

| Step | Outline |
|---|---|
| `V_d` is a ring map | for `d ≠ 0` it is Mathlib's `PowerSeries.expand` (compare coefficients), an algebra homomorphism |
| the action is the Dirichlet product | `(g * f)(n) = ∑_{de = n} g(d) f(e) = ∑_{d ∣ n} g(d) f(n/d)` (`Nat.sum_divisorsAntidiagonal`) |
| module laws | every `F` with `F(0) = 0` is a `qSeries f`; then the laws are associativity and unit of the Dirichlet algebra |
| Lambert series | `qSeries ζ = q/(1 − q)` (`qSeries_zeta_mul_one_sub`); `n^k • q/(1 − q) = ∑ σ_k(n) qⁿ` (`dirichletAct_pow_qSeries_zeta`) is `ζ * n^k = σ_k` (Mathlib `zeta_mul_pow_eq_sigma`) |

So the non-constant part of Ramanujan's Eisenstein series `E_{k+1}` is one element of the Dirichlet algebra
(`n ↦ n^k`) acting on one element of the Cauchy algebra (the geometric series). In words: the Dirichlet algebra is the
(completed) monoid algebra of `(ℕ_{>0}, ×)`, and that monoid acts on the Cauchy algebra by the ring
endomorphisms `q ↦ q^d`.

**Noetherian.** `⨁_k M_k(SL(2, ℤ))` is Noetherian (`isNoetherianRing_levelOne`): it is
`ℂ[E₄, E₆]` (TauCeti) and Hilbert's basis theorem is in Mathlib. `K⟦q⟧` is Noetherian
(`isNoetherianRing_powerSeries`, a Mathlib instance). Not proved, stated from memory (Cashwell and
Everett 1959, to be checked): the Dirichlet algebra over a field is a power series ring in countably many
variables, one per prime, a unique factorisation domain that is *not* Noetherian. (The Bell map of `Bell.lean`, 28 Nov 2026, is this product decomposition in Lean.)

**What "module in the graded-ring sense" can mean, precisely.** Two structures, which do not
combine: (1) over the graded ring `M_*` (Cauchy side): cusp forms `S_* = Δ·M_*`, Jacobi forms of
fixed index, quasimodular forms; (2) over the Dirichlet algebra / the Hecke algebra, one weight at a time:
`T_p = U_p + p^{k−1}V_p` on `M_k`. `T_n` is not `M_*`-linear (`T_n(fg) ≠ f·T_n g`). Not yet in
Lean: (1) as a `DirectSum.Gmodule` instance; the weight-`k` twist of the action that gives Hecke operators. Standard
axioms only.

### S16(c). Cusp forms are a graded module over `M_*`, free on `Δ` at level one (`CuspModule.lean`, `CuspModuleFree.lean`, 13 Nov 2026)

**Statement.** For any `Γ` (with determinants `±1`): `DirectSum.Gmodule (ModularForm Γ) (CuspForm Γ)`
(`instGmodule`), so `⨁ S_k` is a module over `⨁ M_k`. At level one: every cusp form is a modular
form times `Δ` (`of_cuspForm_eq_smul_discriminant`), so `Δ` generates (`span_discriminant_eq_top`);
`f • Δ = 0` only for `f = 0` (`smul_discriminant_eq_zero_iff`); hence
`discriminantModuleEquiv : M_* ≃ S_*`, `f ↦ f • Δ`, an isomorphism of `M_*`-modules.

| Step | Outline |
|---|---|
| graded action | Mathlib's `CuspForm.mulModularForm` (cusp × modular is cusp), cast along `j + i = i + j`; the six module laws are pointwise identities in `ℂ` |
| generation | Mathlib's `CuspForm.discriminantEquiv` (`g ↦ g/Δ`), and `(g/Δ)·Δ = g` since `Δ` has no zeros |
| freeness | the inclusion `ι : S_* → M_*` is `M_*`-linear (`cuspToModular_smul`, checked on homogeneous pieces) and injective; `ι(f • Δ) = f·Δ`; `M_*` is a domain (TauCeti) and `Δ ≠ 0` |

`CuspModule.lean` imports only Mathlib. Standard axioms only.

### S16(e). `E₄² = E₈` as an identity in both rings (`SigmaSeven.lean`, 13 Nov 2026)

**Statement.** `E₄² = E₈` (`E₄_mul_E₄_eq_E_eight`); `σ₇(n) = σ₃(n) + 120 ∑_{i+j=n} σ₃(i)σ₃(j)` for
all `n` (`sigma_seven_eq`, in `ℕ`); for Lambert series, with `G = q/(1 − q)`:
`n⁷ • G = n³ • G + 120·(n³ • G)²` (`dirichletAct_pow_seven`). The `•` is the Dirichlet algebra, the square is
The Cauchy algebra.

| Step | Outline |
|---|---|
| `E₄² = E₈` | both have weight 8 and constant term 1; the difference has `q`-expansion of order `> 8/12`, so it vanishes (Mathlib `sturm_bound_levelOne_nat`) |
| `q`-expansions | `E₄ = 1 + 240 ∑σ₃(n)qⁿ`, `E₈ = 1 + 480 ∑σ₇(n)qⁿ` (Mathlib `E_qExpansion_coeff`, `B₄ = B₈ = −1/30`) |
| compare | `(1 + 240s₃)² = 1 + 480s₃ + 57600s₃²`; divide by 480; coefficients are natural numbers |

TauCeti proves `Θ_L = E₄²` and `= E₈` for rank 16 lattices; the convolution identity for `σ₇` was
not found in Mathlib or TauCeti (text search). Imports only Mathlib. Standard axioms only.

### S16(d). Hecke operators on `q`-series as the weight-`k` action (`Hecke.lean`, 13 Nov 2026)

**Statement.** With `U_d(∑c_m q^m) = ∑c_{dm}q^m` and `V_a F(q) = F(q^a)`:
`heckeSeries k n = ∑_{ad = n} a^{k−1}·V_a ∘ U_d` (`heckeSeries_eq_sum`), where `heckeSeries k n` has
coefficients `∑_{d ∣ (m,n)} d^{k−1}c_{mn/d²}`. For `p` prime, `T_p = U_p + p^{k−1}V_p`
(`heckeSeries_prime`). `U_d V_d = 1` (`U_V`). On level-one modular forms the `q`-expansion of
TauCeti's `T_n f` is `heckeSeries k n` of the `q`-expansion of `f` (`qExpansion_heckeTLevelOne`), and
the Eisenstein series are common eigenvectors with eigenvalue `σ_{k−1}(n)`
(`heckeSeries_qExpansion_E`, from TauCeti's `heckeTLevelOne_E`).

| Step | Outline |
|---|---|
| the sum over `ad = n` | the coefficient of `q^m` in `V_a U_d F` is `c_{d·m/a}` if `a ∣ m`, else 0; the `a ∣ n` with `a ∣ m` are the divisors of `gcd(m, n)`; `(n/a)(m/a) = mn/a²` |
| to modular forms | TauCeti's `qExpansion_coeff_heckeTLevelOne` is the same coefficient formula |

So the picture is: The Dirichlet algebra acts on `q`-series through `V` alone (weight "one", no `U`); the Hecke
operators are the Dirichlet convolution of the family `a ↦ a^{k−1}V_a` with the family `d ↦ U_d`.
The multiplication rule for `heckeSeries` is now proved in two parts (S57(b), `OperatorBell.lean`):
`T_mT_n = T_{mn}` for coprime `m, n`, and `T_pT_{p^{e+1}} = T_{p^{e+2}} + p^{k−1}T_{pᵉ}`. That a
normalised common eigenvector has multiplicative coefficients is `EigenSeries.lean`. Standard axioms
only.

### S57. The Dirichlet algebra programme (`Witt.lean`, `OperatorBell.lean`, `IsogenyCycles.lean`, `Congruence.lean`, `CMLadder.lean`, `Redheffer.lean`, 28 Nov 2026, night)

**(a) Big Witt vectors.** `E(x) = ∏ (1 − x_n Xⁿ)`, as the coefficientwise limit of the finite
products (`wittProd`; coefficient `m` is stable from `M = m` on).

| Step | Outline |
|---|---|
| ghost identity | `θ(1 − aXᵈ) = −(∑_{k≥1} d aᵏ X^{dk})(1 − aXᵈ)`; `θ` is a derivation, so `θ∏ = −(∑ gᵢ)∏`; the sum of the factor ghosts up to `M` agrees with `∑ w_n Xⁿ` below degree `M` |
| uniqueness | if `θF = −gF`, `θH = −gH`, `g(0) = 0`, `F(0) = H(0)`: then `n f_n = −∑_{i≥1} g_i f_{n−i}` and strong induction, cancelling `n` (no additive torsion) |
| addition | ghost is additive, so `E(x+y)` and `E(x)E(y)` have the same `θ`-equation; general `R` by pushing the universal pair over `ℤ[x_n, y_n]` along `eval₂` (`wittSeries_map`, `BigWittVector.map`) |
| injectivity | `[Xⁿ]E(x) = [Xⁿ]∏_{k<n} − x_n`; induction on `n` |
| Teichmüller | `[a]` has one coordinate; ghosts `aⁿ`; `[a][b] = [ab]` by `ghostMap_injective` over `ℤ[a, b]` and naturality |
| Verschiebung | `∏_{k ≤ nM}(1 − (V_n x)_k X^k)`: factors with `n ∤ k` are `1`; reindex by `k = ni`; `expand` is a ring map |

**(b) Operator Bell series.** `T_{pᵉ} = ∑_{i≤e} p^{i(k−1)}V_{pⁱ}U_{p^{e−i}}` from `heckeSeries_eq_sum`
and `Nat.divisors_prime_pow`. Apply `T_p = U_p + p^{k−1}V_p`: `U_pV_1U_{pᵉ} = U_{p^{e+1}}`,
`U_pV_{p^{i+1}} = V_{pⁱ}`, `V_pV_{pⁱ} = V_{p^{i+1}}`; the terms regroup into `T_{p^{e+2}} + p^{k−1}T_{pᵉ}`.
Coprime: `U_dV_b = V_bU_d` when `(d, b) = 1`, and the divisors of `mn` are the products `ab`
(`Nat.Coprime.mul_injOn_divisors`). The abstract sieve compares coefficients of
`(1 − tY + cY²)·∑T_eYᵉ`.

**(c) Isogeny cycles.** S48's `[T_n] = r₂(n)([E×0] + n[0×E])` and S54's `r₂(n) = 4∑_{d|n}χ₄(d)`
(the `finsum` over `{a² + b² = n}` is S48's `Finset` count). `(ζ * h)(pᵉ) = ∑ h(p)ⁱ` for completely
multiplicative `h`, so the recursion holds with `c = h(p)`, and the sieve gives the local factors.

**(d) Congruences.** Push `f, g` along `φ`; multiplicative functions agree if they agree on prime
powers; induction on `(e, e+1)` with the two recursions. For 691: `σ_{11}` obeys the recursion with
`c = p^{11}`; the Witt reading is `heckePoly_eq_wittSeries` with `α = 1`, `β = p^{11}`.

**(e) CM ladder.** Split: S56's `cG_split` at `e = 1` gives `c_j(p) = πʲ + π̄ʲ`, and `ππ̄ = p`. Inert:
`c_j(p) = 0` and `χ₄(p)^{j+1}pʲ = −(−p)ʲ`. Ghosts of `V₂[β]`: `2β^{m/2}` at even `m`, else `0`; for odd
`j`, `2 ∣ mj ⇔ 2 ∣ m`.

**(f) Redheffer.** `D(g)` is lower triangular with diagonal `g(1)`, so `det D(g)ᵀ = 1`, and
`D(h)ᵀD(g)ᵀ = D(gh)ᵀ = 1`. Cramer: `det(Aᵀ with column 0 := 𝟙) = cramer(Aᵀ, 𝟙)₀`, and
`Aᵀ·cramer = det·𝟙` gives `cramer = D(h)ᵀ𝟙`, whose first coordinate is `∑_{j} h(j+1)`.
Redheffer's matrix is the case `g = ζ`, `h = μ`.

Standard axioms only. Numerical cross-checks: script Part 4.

## Level one and level eleven

### S10(b), (c). The Serre derivative of `Δ`; `D` as a Lie derivative (`SerreDerivative/Basic.lean`, 13 Nov 2026)

**Statements.** With `D = (2πi)⁻¹ d/dz` and `∂_k = D − (k/12)E₂` (Mathlib's definitions):

- `serreDerivative_discriminant`: `∂₁₂ Δ = 0`.
- `normalizedDerivOfComplex_discriminant`: `D Δ = E₂ · Δ`.
- `D_aeval`: for every polynomial `P ∈ ℂ[X₀, X₁, X₂]`,
  `D (P(E₂, E₄, E₆)) = (L_v P)(E₂, E₄, E₆)`, where `L_v` (`ramanujanDerivation`) is the derivation
  with `X₀ ↦ (X₀² − X₁)/12`, `X₁ ↦ (X₀X₁ − X₂)/3`, `X₂ ↦ (X₀X₂ − X₁²)/2`. That is: `D` on the ring
  generated by `E₂, E₄, E₆` is the Lie derivative along one polynomial vector field on `ℂ³`.
- `ramanujanDerivation_discriminantPoly`: `L_v` multiplies `(X₁³ − X₂²)/1728` by `X₀`.

| Step | Outline |
|---|---|
| `∂₁₂ Δ = 0` | `Δ = (E₄³ − E₆²)/1728` (Mathlib); Leibniz rule for `∂` (Mathlib) gives `∂₁₂(E₄³) = 3E₄²·∂₄E₄ = −E₄²E₆` and `∂₁₂(E₆²) = 2E₆·∂₆E₆ = −E₄²E₆` by Ramanujan's formulas (Mathlib); they cancel |
| `D Δ = E₂Δ` | unfold `∂₁₂ = D − E₂` |
| `D_aeval` | induction on the polynomial: constants (`D c = 0`), sums, and `P·Xᵢ` by the Leibniz rule on both sides; the base case `D Eᵢ = vᵢ(E₂, E₄, E₆)` is Ramanujan's three formulas |
| Polynomial form | a computation in `ℂ[X₀, X₁, X₂]` |

Not proved here: that `E₂, E₄, E₆` are algebraically independent (so that `L_v` is *the* derivation
induced by `D`); the weight operator and `∂/∂X₀`, which with `L_v` span an `sl₂`. Standard axioms only.

### S23(a). The second derivative and the modular Hessian (`SerreDerivative/Hessian.lean`, 16 Nov 2026)

`D = (2πi)⁻¹ d/dz`; `L`, `W`, `δ` are the derivations of `ℂ[X₀, X₁, X₂]` of `Sl2.lean` (Lie
derivative along Ramanujan's field, weight, `−12 ∂/∂X₀`). For weight `k` put
`H_k(P) = k · P · L²P − (k + 1)(LP)²` (`hessianPoly`); on functions `H_k(f) = k f D²f − (k+1)(Df)²`,
the second Rankin–Cohen bracket of `f` with itself up to a constant.

| Statement | Outline |
|---|---|
| If `δP = 0` and `WP = kP` then `δ(H_k P) = 0` (`lowering_hessianPoly`): the Hessian of a modular form has no `E₂` | `δL = Lδ − W` gives `δLP = −kP`; `WL = LW + 2L` gives `W(LP) = (k+2)LP`, so `δL²P = L(δLP) − W(LP) = −k·LP − (k+2)LP = −(2k+2)LP`; then `δ(H_k P) = k·P·(−(2k+2)LP) − (k+1)·2·LP·(−kP) = 0` |
| `W(H_k P) = (2k + 4) H_k P` (`weight_hessianPoly`) | `L` raises the weight by 2, twice |
| `D²E₄ = (5/36)(E₂²E₄ − 2E₂E₆ + E₄²)`, `D²E₆ = (7/24)(E₂²E₆ − 2E₂E₄² + E₄E₆)` (`D_D_E₄`, `D_D_E₆`) | `D_aeval` twice, then a computation |
| `4E₄D²E₄ − 5(DE₄)² = 960Δ` (`hessian_E₄`) | substitute; the `E₂` terms cancel and `(5/9)(E₄³ − E₆²)` is left |
| `6E₆D²E₆ − 7(DE₆)² = −3024 E₄Δ` (`hessian_E₆`) | the same; `−(7/4)E₄(E₄³ − E₆²)` is left |
| Zeros of `E₄` and of `E₆` are simple (`D_E₄_ne_zero_of_E₄_eq_zero`, `D_E₆_ne_zero_of_E₆_eq_zero`) | at a zero the Hessian is `−(k+1)(Df)²`, and the right side is not `0` there (`Δ ≠ 0`; `E₄`, `E₆` have no common zero) |
| Every critical point of `E₄` is non-degenerate (`D_D_E₄_ne_zero_of_D_E₄_eq_zero`) | where `DE₄ = 0`: `4E₄D²E₄ = 960Δ ≠ 0` |

Not proved: that `H_k(f)` is a modular form of weight `2k + 4` for a general `f` (here it is shown
on polynomials in `E₄, E₆`, through `δ` and `W`; that `δP = 0` characterises modular forms is not
proved); the higher Rankin–Cohen brackets; critical points of the invariant height `y^{k/2}|f|`.

**Status of the Hessian identity: classical.** `H(E₄) = 960Δ` is the statement that the second
Rankin–Cohen bracket `[E₄, E₄]₂ = 5·H(E₄)` equals `4800Δ` (Zagier 1994, as quoted in
arXiv:1912.12809). Its `q`-expansion is van der Pol's identity for `τ(n)` (1951; other proofs by
Lanphier, and by Ramakrishnan–Sahu, arXiv:0711.3512, equation (1), with Rankin–Cohen brackets).
References found by web search on 16 Nov 2026 and not read in full; for the author to check. What
is ours is the formalisation.

### S23(a′). `D` on `q`-expansions and van der Pol's identity (`SerreDerivative/QExpansion.lean`, 16 Nov 2026)

`IsQNice f`: `f` is 1-periodic, holomorphic on `ℍ`, bounded at `i∞`; closed under `+`, `·`,
scalars and `D`. `θ` is the operator on `ℂ⟦q⟧` multiplying the `n`-th coefficient by `n`
(`theta`).

| Statement | Outline |
|---|---|
| `D f(τ) = ∑ n aₙ qⁿ` (`hasSum_D`) | on the half-plane `Im w > Im τ/2` the terms `aₙ e^{2πi n w}` are bounded by `|aₙ| rⁿ`, `r = e^{−π Im τ}`, which is summable because the `q`-expansion converges at `q = r`; so the series may be differentiated term by term (Mathlib `hasSum_deriv_of_summable_norm`) |
| the `n`-th coefficient of `D f` is `n aₙ`; `qExpansion (D f) = θ (qExpansion f)` (`qExpansion_coeff_D`, `qExpansion_D`) | uniqueness of `q`-expansions (TauCeti) |
| `∑ τ(n)qⁿ = θ²S + 240·S·θ²S − 300·(θS)²`, `S = ∑ σ₃(n)qⁿ` (`discriminantSeries_eq`) | take `q`-expansions in `4E₄D²E₄ = 5(DE₄)² + 960Δ` (`hessian_E₄`), with `E₄ = 1 + 240S` (`qExpansion_E₄`), `θ(1) = 0`, and divide by 960 |
| `τ(n) = n²σ₃(n) + 60∑_{i+j=n}(4j² − 5ij)σ₃(i)σ₃(j)` (`ramanujanTau_vanDerPol`), in `ℤ` | the coefficient of `qⁿ` |

So the analytic `D` and the formal derivation of the Cauchy algebra are the same operator, which is the
corpus's "one Lie derivative, two gradings" on the `q`-series side. Not proved: the same for
`E₆` (`−3024E₄Δ` gives a formula for the coefficients of `E₄Δ`); the symmetrised form
`60∑(2n − 3m)(n − 3m)σ₃(m)σ₃(n − m)`.

### Ramanujan's `L`-function and the `L`-function of a theta series of rank 24 (`Dedekind/ThetaLFunction.lean`, 17 Nov 2026)

What existed before: Mathlib's `L(f, s)` and `Λ(f, s)` for any modular form (entire for cusp
forms, Mellin transform of `f(it)`); TauCeti's Euler product for eigenforms, its Fricke
functional equation, non-vanishing for `Re s > k/2 + 1`, and the identification of `L(f, s)` with
the Dirichlet series of the `q`-coefficients; this repository's `τ` (multiplicative, recursion,
congruence mod 691, `RamanujanTau/`). TauCeti's `Θ_L = E₁₂ + (N₂ − 65520/691)Δ` for an even
unimodular lattice of rank 24, `N₂ = r_L(2)` the number of roots.

| Statement | Outline |
|---|---|
| `∑ σ₁₁(n) n^{−s} = ζ(s)ζ(s − 11)`, `Re s > 12` (`LSeries_sigma_eleven`) | `σ₁₁ = ζ * n¹¹` (`sigmaC`, `Ramanujan.lean`), multiplicativity of Dirichlet series |
| `∑ τ(n) n^{−s} = L(Δ, s)`, `Re s > 7` (`LSeries_ramanujanTau_eq_L`) | TauCeti's `CuspForm.LSeries_qExpansion_coeff_eq`, width `1` |
| **`∑_{m≥1} r_L(2m) m^{−s} = (65520/691)ζ(s)ζ(s − 11) + (N₂ − 65520/691)L(Δ, s)`**, `Re s > 12` (`LSeries_representationNumber`) | TauCeti's representation numbers in rank 24, termwise; linearity of Dirichlet series |
| **`L(Θ_L, s)` is the same combination**, `Re s > 13` (`L_thetaForm`) | TauCeti's `ModularForm.LSeries_qExpansion_coeff_eq` and `qExpansion_thetaForm_coeff` |
| **Leech lattice**: `∑ r(2m) m^{−s} = (65520/691)(ζ(s)ζ(s − 11) − L(Δ, s))` (`LSeries_representationNumber_leech`) | `N₂ = 0` (TauCeti's `representationNumber_leechLattice_two_mul`) |
| `∑ σ_k(n) n^{−s} = ζ(s)ζ(s − k)`, `Re s > k + 1`, every `k : ℕ` (`LSeries_sigma`) | same proof as `k = 11` |
| **Rank 8** (`E₈`): `∑ r_L(2m) m^{−s} = 240 ζ(s)ζ(s − 3)` (`LSeries_representationNumber_eight`, `LSeries_representationNumber_E₈`) | TauCeti's `Θ = E₄`, `r(2m) = 240σ₃(m)` |
| **Rank 16** (`E₈ ⊕ E₈`, `D₁₆⁺`): `∑ r_L(2m) m^{−s} = 480 ζ(s)ζ(s − 7)` (`LSeries_representationNumber_sixteen`) | TauCeti's `Θ = E₄² = E₈` (weight 8), `r(2m) = 480σ₇(m)`; the two lattices have the same Epstein zeta function |

The left side is the Epstein zeta function of the lattice in Dirichlet-series form
(`∑_{v ≠ 0} (|v|²/2)^{−s}`). **Not proved:** that form of the sum over lattice vectors; the
statement in terms of TauCeti's Mellin transform of `Θ_L(it) − 1`; the Euler product of
`L(Δ, s)` stated for `τ` (TauCeti has it for eigenforms; the transport to `Δ` is not written
here).

**Related, already in this repository.** `E₄² = E₈` (weight 8) as `σ₇(n) = σ₃(n) + 120 ∑ σ₃(i)σ₃(j)`
(`CauchyDirichlet/SigmaSeven.lean`); `E₄³ = E₁₂ + (720 − 65520/691)Δ` (`RamanujanTau/Basic.lean`,
`E₄_cube_eq`), which is the rank-24 formula for the lattice `E₈ ⊕ E₈ ⊕ E₈` (`N₂ = 720`) and the
source of `τ ≡ σ₁₁ (mod 691)`. **Ramanujan's theta function** `f(a, b) = ∑_{n ∈ ℤ}
a^{n(n+1)/2} b^{n(n−1)/2}` is not defined under that name; it is Mathlib's two-variable Jacobi
theta `jacobiTheta₂ z τ` with `a = e^{πiτ + 2πiz}`, `b = e^{πiτ − 2πiz}`. Mathlib has the
pentagonal number theorem (`f(−q, −q²)`); the Jacobi triple product was not found in Mathlib
or TauCeti (17 Nov 2026 grep).

### S30(h), first part. `(E₄, E₆)` and `j` as a weighted Hopf coordinate (`Orbifold/WeightedHopf.lean`, 17 Nov 2026)

`ℂ^×` acts on `ℂ²` with weights `(4, 6)`: `c · (a, b) = (c⁴a, c⁶b)`; on `S³` the circle part is
a weighted Hopf (Seifert) fibration with base the weighted projective line `ℙ(4, 6)`. The
curve `a³ = b²` meets `S³` in the trefoil. TauCeti has `j = E₄³/Δ`, its invariance, `j(ρ) = 0`,
`j(i) = 1728`, its ramification; what is added here is the weighted picture.

| Statement | Outline |
|---|---|
| `E₄(z)³ ≠ E₆(z)²`, so `(E₄, E₆)(z) ≠ 0` (`E₄_cube_ne_E₆_sq`, `E₄_E₆_ne_zero`) | `Δ = (E₄³ − E₆²)/1728` and `Δ` has no zero (both Mathlib) |
| `(E₄, E₆)(γz) = (cz + d) · (E₄, E₆)(z)` for the weighted action (`E₄_smul`, `E₆_smul`) | modularity in weights 4 and 6 |
| `j(z) = j(w) ⟺ E₄(z)³E₆(w)² = E₄(w)³E₆(z)²` (`j_eq_j_iff_cross`) | `j = 1728a³/(a³ − b²)`; clear denominators |
| **`j(z) = j(w) ⟺ (E₄, E₆)(w) = c · (E₄, E₆)(z)` for some `c ≠ 0`** (`j_eq_j_iff`) | three cases: `a = 0` (then `a′ = 0`, take `c⁶ = b′/b`), `b = 0` (take `c⁴ = a′/a`), otherwise `c² = b′a/(a′b)`; the identity `a³b′² = a′³b²` gives `a′ = c⁴a`, `b′ = c⁶b` |

**Not proved.** That `j(z) = j(w)` forces `w ∈ SL(2, ℤ)·z` (it
needs the valence formula or the fundamental domain); `SL(2, ℤ)\SL(2, ℝ) ≅ S³ ∖ trefoil`;
Ghys's linking-number theorem.

### S31(b). The Hodge structure on the parabolic cohomology of `SL(2, ℤ)` (`Cohomology/PeriodConj.lean`, `Cohomology/PeriodConjPoly.lean`, `Cohomology/HodgeStructure.lean`, 17 Nov 2026)

**Result** (`parabolicHodgeStructure`). For `w` even and positive, `k = w + 2`: the parabolic
cohomology `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`, in the model `W_w ⧸ ⟨X^w − Y^w⟩` (period polynomials
modulo the Eisenstein line, `parabolicH1Equiv`), with the conjugation "conjugate the
coefficients", is a **pure Hodge structure of weight `k − 1`** in TauCeti's sense
(`TauCeti.Hodge.HodgeStructureOn`). Its filtration is `F^p = everything` for `p ≤ 0`,
`F^p = H^{k−1,0}` for `1 ≤ p ≤ k − 1`, `F^p = 0` beyond, where `H^{k−1,0}` (`hodgeF`) is the
set of classes of the period polynomials `r_f`, `f ∈ S_k`. So the Hodge types are `(k − 1, 0)`
and `(0, k − 1)`, and `dim H^{k−1,0} = dim S_k` (`finrank_hodgeF`). This is the Hodge
realisation of the cusp forms of weight `k`; for `k = 12` it is the Hodge structure of `Δ`, of
weight `11` and rank `2`.

`r_f(X, Y) = ∫₀^{i∞} f(τ)(X − τY)^w dτ` is TauCeti's `periodPolynomial`;
`f^c(τ) = conj f(−conj τ)` is TauCeti's `CuspForm.conj` (`conjForm`).

| Statement | Outline |
|---|---|
| `conj Λ(f, n + 1) = Λ(f^c, n + 1)` (`conj_Λ_natCast_add_one`) | `Λ(f, s)` is the Mellin transform of `t ↦ f(it)` (Mathlib), and `f^c(it) = conj f(it)` because `−conj(it) = it` |
| `conj ρ_n(f) = (−1)^{n+1} ρ_n(f^c)` for the periods `ρ_n(f) = ∫₀^{i∞} f(τ)τⁿ dτ` (`conj_cuspIntegral_mul_pow`) | `ρ_n(f) = i^{n+1}Λ(f, n + 1)` (TauCeti) |
| `conj r_f(x, 1) = −r_{f^c}(−x, 1)` for `x` real (`conj_eval_periodPolynomial`) | `r_f(x, 1) = ∑_j (w choose j)(−x)^{w−j}ρ_j(f)` (TauCeti's binomial expansion); the signs `(−1)^{w−j}(−1)^{j+1} = −1` since `w` is even |
| Conjugation of coefficients `binaryConj` is a conjugate-linear involution of the binary forms of degree `w`, commutes with integer substitutions and preserves `W_w` (`binaryConj_binaryFormRep`, `binaryConj_mem_periodPolynomials`) | two ring homomorphisms of polynomials that agree on constants and variables are equal; integers are fixed by conjugation |
| A form of degree `w` is determined by its values at `(x, 1)`, `x` real (`eq_of_eval_real`) | dehomogenise (`dehom_injOn`, from `Parabolic.lean`); a polynomial with infinitely many prescribed values |
| **`conj(r_f) = −r_{f^c} ∣ ε`**, `ε = diag(−1, 1)` (`binaryConj_periodPolynomial`) | the two previous rows |
| On `W_w ⧸ ⟨X^w − Y^w⟩` conjugation is well defined (`parabolicConjugation`) | `X^w − Y^w` has real coefficients; TauCeti's `Conjugation.restrict`, `Conjugation.quotient` |
| The conjugate of the class of `r_f` is the image of `(−f^c, f^c)` under the Eichler–Shimura isomorphism `(f, g) ↦ [r_f⁺ + r_g⁻]` (`parabolicConjugation_diag`) | `−r ∣ ε = −r⁺ + r⁻` |
| `H^{k−1,0}` and its conjugate are complementary (`isCompl_hodgeF`, `conj_hodgeF`) | they are the images of the diagonal `{(f, f)}` and the antidiagonal `{(−g, g)}` of `S_k × S_k`, which are complementary; `f ↦ f^c` is a bijection of `S_k` |

**Not proved.** That the conjugation corresponds, under `parabolicH1Equiv`, to conjugating the
values of cocycles (clear, not written); that its fixed points are `H¹_par(SL(2, ℤ), V_w ⊗ ℝ)`,
and the integral structure `H¹_par(SL(2, ℤ), V_w)`; a polarization (the pairing of period
polynomials and its relation to the Petersson product, Haberland's formula); the `ℓ`-adic
realisation. (Compatibility with Hecke operators: done, next section.)

### S31(b), continued. Hecke operators on the Hodge structure; the Hodge realisation of `Δ` (`Cohomology/HodgeHecke.lean`, 17 Nov 2026)

**Results.** `Tₙ` acts on `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)` and is an endomorphism of its Hodge
structure (`isMorphism_heckeParabolic`, TauCeti's `HodgeStructureOn.IsMorphism`). Each
eigenform with real coefficients gives a sub-Hodge structure of rank two on which `Tₙ` is the
eigenvalue. For `w = 10` the whole space is that piece for `Δ`: rank 2, weight 11, Hodge
numbers `h^{11,0} = h^{0,11} = 1`, and `Tₙ = τ(n)`.

| Statement | Outline |
|---|---|
| `(Tₙ f)^c = Tₙ (f^c)` (`conjForm_hecke`) | compare `q`-expansions: `aₘ(Tₙ f) = ∑_{d ∣ (m,n)} d^{k−1} a_{mn/d²}(f)` has real structure constants (TauCeti's `qExpansion_coeff_heckeTCuspLevelOne`, `CuspForm.qExpansion_conj`) |
| `Tₙ` on `W_w ⧸ ⟨X^w − Y^w⟩` (`heckeParabolic`) | defined by transport of `Tₙ × Tₙ` on `S_k × S_k` along the Eichler–Shimura isomorphism |
| **`Tₙ [P] = [P ∣ ξ]`** for every solution `ξ` of Popa–Zagier's period relation (A) (`heckeParabolic_mk`) | TauCeti's `PeriodRelation.periodAction_periodPolynomialEquiv` on `M_k × S_k`; split `M_k = S_k ⊕ ℂE_k`; `Tₙ E_k = σ_{k−1}(n) E_k` and `(E_k, 0) ↦ X^w − Y^w`, which is zero in the quotient |
| The conjugation is `(f, g) ↦ (−f^c, g^c)` on `S_k × S_k` (`parabolicConjugation_eichlerShimuraPeriod`) | known on the diagonal (`parabolicConjugation_diag`); on the antidiagonal by applying the involution; then `(f, g) = (a, a) + (−b, b)` |
| `Tₙ` commutes with the conjugation (`heckeParabolic_conj`) | the two previous rows and `conjForm_hecke` |
| **`Tₙ` is a morphism of Hodge structures** (`isMorphism_heckeParabolic`) | it preserves the image of the diagonal, which is `H^{k−1,0}` |
| `H^{k−1,0}` and `H^{0,k−1}` are the images of the diagonal and antidiagonal; **`h^{k−1,0} = h^{0,k−1} = dim S_k`** (`piece_top`, `piece_zero`, `hodgeNumber_top`, `hodgeNumber_zero`) | unfold the filtration; TauCeti's Hodge symmetry |
| The plane of `f ≠ 0` (image of `ℂf × ℂf`) has dimension 2; if `Tₙ f = a f` then `Tₙ = a` on it; if `f^c = f` it is a sub-Hodge structure (`finrank_eigenPlane`, `heckeParabolic_eigenPlane`, `isSubstructure_eigenPlane`) | `(c₁f, c₂f)` splits into a diagonal and an antidiagonal part, both in the plane |
| `Δ^c = Δ` (`conjForm_discriminant`) | the coefficients `τ(n)` are integers |
| `Tₙ = τ(n)` on `S₁₂` (`heckeTCuspLevelOne_twelve`) | `dim S₁₂ = 1` (TauCeti's dimension formula), `Tₙ Δ = τ(n) Δ` (`RamanujanTau/Basic.lean`) |
| **`dim H¹_par(SL(2, ℤ), V₁₀) = 2`, `Tₙ = τ(n)` on it, Hodge numbers `(1, 1)`** (`finrank_parabolic_ten`, `heckeParabolic_ten`, `hodgeNumber_ten`) | the rows above at `w = 10` |

**Not proved.**
- That a normalised eigenform has real coefficients (true at level one; needed to apply
  `isSubstructure_eigenPlane` beyond `Δ`). `[not on the roadmap]`
- That `H¹_par` is the direct sum of the planes of the eigenforms (TauCeti has an eigenbasis at
  level one; the sum decomposition is not written here). `[S31(b)]`
- The polarization. `[S31(b)]`, blocked: see the next section.
- The `ℓ`-adic realisation and the Galois action, which is what turns "`Tₙ = τ(n)` on a rank-two
  Hodge structure" into "`tr(Frob_p) = τ(p)`". `[S31(c)]`, statements only.

### S31(b), continued. The integral structure: the lattice `H¹_par(SL(2, ℤ), V_w)` (`Cohomology/IntegralStructure.lean`, 17 Nov 2026)

**Results.** The lattice is `L_w = W_w(ℤ) ⧸ ℤ(X^w − Y^w)`: period polynomials with integer
coefficients modulo the Eisenstein one. Extending coefficients gives a map
`L_w → W_w(ℂ) ⧸ ℂ(X^w − Y^w)` which is a base change (`isBaseChange_latticeMap`): the complex
cohomology is `ℂ ⊗_ℤ L_w`. The conjugation defined by the lattice is conjugation of
coefficients (`latticeConjugation_eq`), so the Hodge structure of the previous sections is an
**integral Hodge structure** in TauCeti's sense (`parabolicIntegralHodgeStructure :
HodgeStructure (isBaseChange_latticeMap hw) (w + 1)`). `L_w` is free of rank `2 dim S_k`
(`free_parabolicLattice`, `finrank_parabolicLattice_eq`); for `w = 10` the rank is 2.

| Statement | Outline |
|---|---|
| A linear map sending a basis to a basis is a base change (`isBaseChange_of_basis`); so is `f × f` (`isBaseChange_prodMap_of_basis`) | compare with the basis `1 ⊗ bᵢ` of the tensor product |
| Binary forms: `V_w(ℂ) = ℂ ⊗ V_w(ℤ)` (`isBaseChange_coeffMap`) | monomial bases (TauCeti's `binaryFormMonomialBasis`) |
| Extending coefficients commutes with the action of integer matrices (`coeffMap_binaryFormRep`) | both sides are ring maps on polynomials; compare on constants and variables |
| `W_w` is the kernel of `P ↦ (P + P∣S, P + P∣U + P∣U²)` (`ker_periodRelMap`) | TauCeti's `mem_periodPolynomials_iff` |
| **`W_w(ℂ) = ℂ ⊗ W_w(ℤ)`** (`isBaseChange_periodSpaceMap`) | kernels commute with flat base change (Mathlib's `IsBaseChange.of_left_exact`; `ℂ` is flat over `ℤ`, being torsion-free) |
| **`W_w(ℂ) ⧸ ℂe = ℂ ⊗ (W_w(ℤ) ⧸ ℤe)`**, `e = X^w − Y^w` (`isBaseChange_latticeMap`) | cokernels commute with base change (Mathlib's `IsBaseChange.of_right_exact`), applied to `ℤ → W_w(ℤ) → L_w → 0` |
| The lattice conjugation is conjugation of coefficients (`latticeConjugation_eq`) | TauCeti's `latticeConj_unique`: a conjugate-linear map fixing the lattice; integer coefficients are fixed |
| `L_w` is torsion-free (`isTorsionFree_parabolicLattice`) | if `nP = m e`, compare coefficients of `X^w`: `m = n c`, so `P = c e` (`e` is primitive; needs `w ≠ 0`) |
| `L_w` is free, of rank `dim_ℂ = 2 dim S_k` (`free_parabolicLattice`, `finrank_parabolicLattice_eq`, `finrank_parabolicLattice_ten`) | finitely generated and torsion-free over `ℤ`; rank is preserved by base change |

**Not proved.**
- That `Tₙ` preserves the lattice: done, next section.
- That `L_w` is `H¹_par(SL(2, ℤ), V_w(ℤ))` computed with integral cocycles (over `ℤ` the map
  from period polynomials to cohomology need not be an isomorphism: this repository's
  `parabolicH1Equiv` is over a field). `L_w` is a lattice in the right complex space; whether
  it is the image of integral cohomology is not addressed. `[S31(b)]`
- **The polarization.** TauCeti's `Polarization` needs an integral bilinear form on `L_w` with
  the Hodge–Riemann relations. The form is the pairing of period polynomials; the relations
  are Haberland's formula (pairing of `r_f`, `r_g` = Petersson product up to a constant). Its
  proof integrates over the fundamental domain with Stokes' theorem. Searched 17 Nov 2026: no
  Haberland formula in TauCeti or Mathlib, and no Stokes or Green theorem for a region like the
  fundamental domain (Mathlib has the divergence theorem on boxes only). `[S31(b)]`, was marked
  **blocked** on that analysis; the algebraic half (the `SL₂`-invariant pairing on binary forms
  and on `L_w`) can be done without it. **Update 19 Nov 2026:** that search missed TauCeti's
  `Analysis/Calculus/DifferentialForm/`, which has Green's theorem on rectangles
  (`TauCeti.integral_fderiv_sub_fderiv_Icc`), Stokes on annuli and on the standard simplex, and
  pullbacks of forms. Route: truncate the fundamental domain at height `Y`; the map
  `(u, v) ↦ u + i(√(1 − u²) + v(Y − √(1 − u²)))` from `[−½, ½] × [0, 1]` is smooth and onto
  it; pull the one-form back and apply Green on the rectangle. The sides `u = ±½` cancel
  under `T`, the halves of the arc `v = 0` under `S`, and the edge `v = 1` is the boundary term
  at the cusp, which tends to `0` as `Y → ∞` for cusp forms. See ROADMAP S34(c). Not started.

### S31(b), continued. The Hecke operators preserve the lattice (`Cohomology/IntegralHecke.lean`, 18 Nov 2026)

**Results.** `Tₙ` maps the lattice `L_w` into itself (`heckeParabolic_latticeMap`), so there is
an endomorphism `heckeLattice` of `L_w` with `latticeMap (Tₙ v) = Tₙ (latticeMap v)`. Hence
**the characteristic polynomial of `Tₙ` on `H¹_par` has integer coefficients**
(`charpoly_heckeParabolic`). For `w = 10`, `Tₙ` on the rank-two lattice is multiplication by the
integer `τ(n)` (`heckeLattice_ten`).

| Statement | Outline |
|---|---|
| Extension of coefficients `ℤ[X] → ℂ[X]` commutes with a permutation action and sends Popa–Zagier's `Tₙ^∞` over `ℤ` to the one over `ℂ` (`cmapAlg_ofMulAction`, `cmapAlg_upperTriangularSum`) | check on single terms |
| **An integral solution of the period relation (A) is a complex solution** (`periodRelation_cmapAlg`) | apply the coefficient map to the witness of the relation |
| The action on binary forms commutes with extension of coefficients (`periodAction_cmapAlg`) | on a single matrix it is `coeffMap_binaryFormRep` |
| A form with integer coefficients is a period polynomial iff it is one over `ℂ` (`coeffMap_mem_periodPolynomials_iff`) | the coefficient map is injective and commutes with the defining relations |
| **`Tₙ` of a lattice vector is a lattice vector** (`heckeParabolic_latticeMap`) | take `ξ` over `ℤ` (TauCeti's `exists_periodRelation ℤ`); `Tₙ[P] = [P ∣ ξ]` (`heckeParabolic_mk`); `P ∣ ξ` has integer coefficients |
| `L_w → ℂ ⊗ L_w` is injective (`latticeMap_injective`) | `L_w` is free, hence flat |
| `Tₙ` on the lattice (`heckeLattice`, `latticeMap_heckeLattice`) | choose the lattice vector of the previous row; additive by injectivity |
| **`charpoly(Tₙ | H¹_par) = charpoly(Tₙ | L_w)`, coefficients in `ℤ`** (`charpoly_heckeParabolic`) | `Tₙ` on `ℂ ⊗ L_w` is the base change of `Tₙ` on `L_w`; Mathlib's `LinearMap.charpoly_baseChange` |
| `Tₙ = τ(n)` on the lattice for `w = 10` (`heckeLattice_ten`) | injectivity and `heckeParabolic_ten` |

**Not proved.**
- That the eigenvalues of `Tₙ` on `S_k` are algebraic integers. It follows from the last-but-one
  row and `charpoly(Tₙ | H¹_par) = charpoly(Tₙ | S_k)²`, which is not written. `[S31(b)]`
- That `heckeLattice` does not depend on choices is automatic (it is determined by `Tₙ`), but
  that it is given by the action of an integral `ξ` on integral period polynomials is only used
  inside the proof, not stated. `[not on the roadmap]`
- The invariant pairing: done over a field, next section. Its Hecke self-adjointness is open. `[S31(b)]`

### S31(b), continued. The invariant pairing and the pairing on parabolic cohomology (`Cohomology/Pairing.lean`, 18 Nov 2026)

Over a field `K` of characteristic zero. Checked numerically first (exact rational arithmetic,
`w = 2, 4, 10, 12, 16, 22`): invariance, symmetry, adjointness, antisymmetry of the bracket, and
that its radical on `W_w` is exactly the Eisenstein line (rank 2 for `w = 10`, 4 for `w = 22`).

**Results.** (1) The `SL₂`-invariant pairing `⟨ , ⟩` on binary forms of degree `w`, defined as
the inverse of TauCeti's `binaryFormDual`, with `⟨P, (xY − yX)^w⟩ = P(x, y)`. (2) The bracket
`{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩` is antisymmetric for `w` even, and `X^w − Y^w` is orthogonal to
every period polynomial. (3) So the bracket descends to an **antisymmetric bilinear form on
`W_w ⧸ ⟨X^w − Y^w⟩ = H¹_par`** (`parabolicPairing`).

| Statement | Outline |
|---|---|
| `binaryFormDual : V_w^* → V_w` is an isomorphism (`binaryFormDualEquiv`) | injective when the binomial coefficients are invertible (TauCeti), equal dimensions |
| `⟨P, (xY − yX)^w⟩ = P(x, y)` (`invariantPairing_linearFormPow`) | TauCeti's `eval_binaryFormDual` |
| `⟨P ∣ M, Q⟩ = ⟨P, Q ∣ adj M⟩` for every integer matrix `M` (`invariantPairing_binaryFormRep`) | TauCeti's equivariance `(Dφ) ∣ M = D(φ ∘ (· ∣ adj M))` and injectivity of `D` |
| `⟨P ∣ γ, Q ∣ γ⟩ = ⟨P, Q⟩` for `γ ∈ SL(2, ℤ)` (`invariantPairing_SL`) | `γ · adj γ = 1` |
| `⟨X^iY^{w−i}, X^kY^{w−k}⟩ = (−1)^k / C(w, k)` if `i + k = w`, else `0` (`invariantPairing_basis`) | read off the coefficients of `D⟨P, ·⟩ = P` |
| `⟨Q, P⟩ = (−1)^w ⟨P, Q⟩` (`invariantPairing_symm`) | the previous row, on the monomial basis |
| **`{Q, P} = −{P, Q}`** for `w` even (`bracket_antisymm`) | `⟨Q ∣ T, P⟩ = ⟨Q, P ∣ T⁻¹⟩ = ⟨P ∣ T⁻¹, Q⟩`, and the same with `T⁻¹`; no period relation is used |
| A period polynomial vanishes at `(1, 1)` and `(−1, 1)` (`eval_one_one`, `eval_neg_one_one`) | the `U`-relation at `(1, 0)` gives `Q(1,0) + Q(1,1) + Q(0,1) = 0`; the `S`-relation at `(1, 0)` gives `Q(1,0) + Q(0,1) = 0`; the `S`-relation at `(1, 1)` gives `Q(1,1) + Q(−1,1) = 0` |
| **`{Q, X^w − Y^w} = Q(1, 1) − Q(−1, 1) = 0`** for `Q ∈ W_w` (`bracket_eisenstein`) | `X^w − Y^w = (0·Y − 1·X)^w − (1·Y − 0·X)^w`; reproducing property; `T(0,1) = (1,1)`, `T⁻¹(0,1) = (−1,1)`, `T^{±1}(1,0) = (1,0)` |
| The bracket descends to `W_w ⧸ ⟨X^w − Y^w⟩` and is antisymmetric there (`parabolicPairing`, `parabolicPairing_mk`, `parabolicPairing_antisymm`) | the Eisenstein line is in both radicals; `Submodule.liftQ` twice |

**Not proved.**
- **Nondegeneracy on `H¹_par`** (the radical of the bracket on `W_w` is exactly the Eisenstein
  line). True numerically in every case tried. A proof is Poincaré duality for the orbifold, or
  it follows from Haberland's formula and the positivity of the Petersson product. `[S31(b)]`
- That the pairing of two lattice vectors is rational, with bounded denominator (it is: the
  values on monomials are `±1/C(w, k)`), so that a multiple is an integral form on `L_w`.
  `[S31(b)]`, next.
- That `Tₙ` is self-adjoint for the pairing. `[S31(b)]`
- The Hodge–Riemann relations (`{r_f, r_g} = 0`, and positivity), i.e. that this is a
  polarization. `[S31(b)]`, needs Haberland; route through TauCeti's Green theorem found 19 Nov
  2026 (see above and ROADMAP S34(c)).

### S31(b), continued. The integral pairing on the lattice (`Cohomology/LatticePairing.lean`, 18 Nov 2026)

**Results.** `w!` times the invariant pairing is integer-valued on forms with integer
coefficients (`intPairing`, `intPairing_cast`). So `w!` times the bracket descends to an
**integer-valued antisymmetric bilinear form on the lattice `L_w`** (`latticePairing`), and
`(latticePairing u v : ℂ) = w! · parabolicPairing (ι u) (ι v)` (`latticePairing_cast`).

| Statement | Outline |
|---|---|
| Two biadditive functions on a free `ℤ`-module agreeing on a basis are equal (`biadditive_ext`) | basis extensionality, twice |
| `intPairing` is defined on monomials by `(−1)^k k!(w − k)!` if `i + k = w`, else `0`; it is `w! ⟨ , ⟩` (`intPairing_cast`) | `invariantPairing_basis` and `C(w, k) k! (w − k)! = w!` |
| `intBracket = w! { , }`, antisymmetric, kills `X^w − Y^w` against integral period polynomials (`intBracket_cast`, `intBracket_antisymm`, `intBracket_eisenstein`) | the complex statements and injectivity of `ℤ → ℂ` |
| The form on `L_w` (`latticePairing`, `latticePairing_cast`, `latticePairing_antisymm`) | `Submodule.liftQ` twice |

**Not proved.**
- The factor `w!` is not optimal: numerically the bracket itself is already integer-valued on
  `W₁₀(ℤ)` (Gram matrix `[[0, −6], [6, 0]]` on a basis). The smallest multiple that is integral
  for general `w` is not determined. `[not on the roadmap]`
- `Tₙ` self-adjoint for `latticePairing`. `[S31(b)]`

### S31(b), continued. The lattice of `Δ`: the pairing is nondegenerate in weight 12 (`Cohomology/DeltaLattice.lean`, 18 Nov 2026)

Numerics first (`scripts/numerics/lattice_basis.py`, `delta_linear_powers.py`): `P⁺ =
X²Y²(X² − Y²)³`, `P⁻ = 4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹` and `X¹⁰ − Y¹⁰` are a `ℤ`-basis of
`W₁₀(ℤ)` (the `3 × 3` minors have gcd 1), and `{P⁺, P⁻} = −6`.

**Results.** `P⁺` and `43545600 · P⁻` are period polynomials; their bracket is
`−6 · 43545600` (`bracket_tenEven_tenOddScaled`); so **the pairing on `H¹_par(SL(2, ℤ), V₁₀ ⊗ ℂ)`
is nondegenerate** (`parabolicPairing_ten_leftSeparating`), and the integral form on the
rank-two lattice is not zero (`latticePairing_delta`).

| Statement | Outline |
|---|---|
| `43545600 · P⁻ = ∑_{t=1}^{5} n_t [(Y − tX)¹⁰ − (Y + tX)¹⁰]`, `n = (−18456438, 7193472, −1947753, 334912, −27203)` (`tenOddScaled`, `coe_tenOddScaled`) | solve a `5 × 5` Vandermonde system (script); `ring` checks the identity |
| `P⁺`, `43545600 · P⁻` are period polynomials (`tenEven_mem`, `tenOddScaled_mem`) | substitute `S` and `U = TS` explicitly; four polynomial identities, by `ring` |
| `⟨P⁺ ∣ T − P⁺ ∣ T⁻¹, (Y − tX)¹⁰⟩ = P⁺(1 + t, t) − P⁺(1 − t, t)` (`pairing_tenEven_linearFormPow`) | the reproducing property; `T(1, t) = (1 + t, t)`, `T⁻¹(1, t) = (1 − t, t)` |
| **`{P⁺, 43545600 · P⁻} = −261273600`** (`bracket_tenEven_tenOddScaled`) | sum the previous row over `t = ±1, …, ±5` with weights `n_t`; arithmetic |
| **Nondegeneracy** (`parabolicPairing_ten_leftSeparating`) | the two classes pair to a nonzero number and each pairs to `0` with itself, so they are independent; the space has dimension 2 (`finrank_parabolic_ten`), so they span; a vector orthogonal to both is `0` |
| On the lattice: `latticePairing = 10! · (−261273600)` on the two classes (`latticePairing_delta`) | `latticePairing_cast` |

**Not proved.**
- That `P⁺`, `P⁻` are the period polynomials of `Δ` up to the two real periods (numerically:
  `docs/NUMERICS.md`). `[S31(b)]`
- That the classes of `P⁺`, `P⁻` are a `ℤ`-basis of `L₁₀`: done, next section.
- Nondegeneracy for general `w`. `[S31(b)]`

### S31(b), continued. A basis of the lattice of `Δ` and the Gram matrix (`Cohomology/DeltaBasis.lean`, 18 Nov 2026)

**Results.** The classes of `P⁺ = X²Y²(X² − Y²)³` and `P⁻ = 4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ +
4XY⁹` are a `ℤ`-basis of `L₁₀ = W₁₀(ℤ) ⧸ ℤ(X¹⁰ − Y¹⁰)` (`deltaLatticeBasis`), and in that basis

  `latticePairing x y = −6 · 10! · (x₀ y₁ − x₁ y₀)`   (`latticePairing_deltaBasis`).

So the pairing divided by `10!` is `6` times the standard symplectic form on `ℤ²`: Gram matrix
`[[0, −6], [6, 0]]`, determinant `36`.

| Statement | Outline |
|---|---|
| Coordinates in the monomial basis commute with extension of coefficients (`repr_coeffMap`) | both sides are additive; check on the basis |
| The coefficient of `X^jY^{10−j}`, `j ≠ 0, 10`, is a functional on `H¹_par ⊗ ℂ` (`coordQuot`) | it vanishes on `X¹⁰ − Y¹⁰` |
| `P⁻` is an integral period polynomial (`coeffMap_tenOddPrim_mem`) | `43545600 · P⁻` is one (previous section) and period polynomials over `ℂ` form a subspace |
| **Every lattice vector is `m[P⁺] + n[P⁻]` with `m, n ∈ ℤ`** (`exists_lattice_coords`) | over `ℂ` it is `a[P⁺] + b[P⁻]` (the classes span, previous section); the coefficient of `X⁸Y²` gives `a ∈ ℤ`; those of `X⁹Y` and `X⁷Y³` give `4b, −25b ∈ ℤ`, so `b = 25b − 6·4b ∈ ℤ`; then injectivity of the lattice in its complexification |
| The classes are independent over `ℤ` and form a basis (`linearIndependent_deltaLattice`, `deltaLatticeBasis`) | pair a relation with each class |
| **Gram matrix** (`latticePairing_tenEven_tenOddPrim`, `latticePairing_deltaBasis`) | `latticePairing_delta` divided by `43545600`; bilinearity |

**Not proved.**
- That `10!` divides nothing more: the statement is about `latticePairing`, which carries the
  factor `10!` by construction; "the form divided by `10!`" is not introduced as an object.
  `[not on the roadmap]`
- That `P⁺`, `P⁻` are the period polynomials of `Δ` up to its two real periods. `[S31(b)]`
  Within reach: the odd period polynomial of `Δ` lies in the odd part of `W₁₀(ℂ)`, which is the
  line of `P⁻`, and the even one in the span of `P⁺` and `X¹⁰ − Y¹⁰`.
- `Tₙ` self-adjoint for the pairing, for general `w`. Proved here only for `w = 10`
  (`latticePairing_heckeLattice_ten`, where `Tₙ` is a scalar). True numerically in weight 24
  (`docs/NUMERICS.md`). The general statement is Paşol–Popa's Theorem 1 (arXiv 1207.5766), an
  algebraic identity for the Hecke elements under the adjugate; its proof is a paper-length
  argument, not blocked on analysis. `[S31(b)]`

### S31(b), continued. Rational ratios of the critical values of `L(Δ, s)` (`Cohomology/DeltaLValues.lean`, 18 Nov 2026)

`L(Δ, s)` is Mathlib's `ModularForm.L` for `Δ`: the continuation to `ℂ` of `∑ τ(n) n^{−s}` (the
series itself converges for `Re s > 13/2`; see `Dedekind/ThetaLFunction.lean`). `Λ(Δ, s) =
(2π)^{−s} Γ(s) L(Δ, s)`.

**Results.**
- `48 Λ(Δ, 4) = 25 Λ(Δ, 2)`, `12 Λ(Δ, 6) = 5 Λ(Δ, 2)`, `14 Λ(Δ, 5) = 9 Λ(Δ, 3)`
  (`Λ_delta_four`, `Λ_delta_six`, `Λ_delta_five`), and `Λ(Δ, s) = Λ(Δ, 12 − s)` for
  `s = 2, 3, 4, 5` (`Λ_delta_symm`).
- **`L(Δ, 4) = (25π²/72) L(Δ, 2)`**, **`L(Δ, 6) = (π⁴/18) L(Δ, 2)`**,
  **`L(Δ, 5) = (3π²/14) L(Δ, 3)`** (`L_delta_four`, `L_delta_six`, `L_delta_five`).

Numerical agreement (`docs/NUMERICS.md`): `L(4)/L(2) = 3.42694…`, `25π²/72 = 3.42695…`;
`L(6)/L(2) = 5.41161…`, `π⁴/18 = 5.41161…`; `L(5)/L(3) = 2.11491…`, `3π²/14 = 2.11491…`.

| Statement | Outline |
|---|---|
| The coefficient of `X^jY^{10−j}` in `r_Δ` is `(−1)^{10−j} C(10, j) i^{11−j} Λ(Δ, 11 − j)` (`repr_deltaPeriodPolynomial`) | TauCeti's `binaryFormMonomialBasis_repr_periodPolynomial` |
| For `0 < j < 10` that coefficient is `a·(P⁺)_j + b·(P⁻)_j` for two complex numbers `a, b` (`exists_deltaPeriod_coords`) | `r_Δ` is a period polynomial; its class is a combination of the classes of `P⁺`, `P⁻` (they span, `exists_deltaClasses_coords`); the coefficient functionals `coordQuot` are defined on the quotient |
| `10Λ(2) = 4b`, `120Λ(4) = 25b`, `252Λ(6) = 42b`, `120Λ(8) = 25b`, `10Λ(10) = 4b` (`exists_odd_coords`) | `j = 9, 7, 5, 3, 1`; `P⁻ = 4X⁹Y − 25X⁷Y³ + 42X⁵Y⁵ − 25X³Y⁷ + 4XY⁹`; powers of `i` |
| `−45iΛ(3) = a`, `210iΛ(5) = −3a`, `−210iΛ(7) = 3a`, `45iΛ(9) = −a` (`exists_even_coords`) | `j = 8, 6, 4, 2`; `P⁺ = X⁸Y² − 3X⁶Y⁴ + 3X⁴Y⁶ − X²Y⁸` |
| The ratios of `Λ` | eliminate `a` and `b` |
| `L(Δ, n + 1) = Λ(Δ, n + 1) (2π)^{n+1} / n!` (`LΔ_natCast_add_one`) | Mathlib's `L = Λ · 2/Γ_ℂ`, `Γ_ℂ(s) = 2(2π)^{−s}Γ(s)`, `Γ(n + 1) = n!` |
| The ratios of `L` | the two previous rows |

**Not proved.**
- The values at the ends: `Λ(Δ, 1) = Λ(Δ, 11)` in terms of `Λ(Δ, 3)` (numerically
  `r₀ : r₂ = 1620/691 : 1`). The coefficients of `X¹⁰` and `Y¹⁰` are not visible modulo
  `X¹⁰ − Y¹⁰`, so the period relations alone do not give it; it needs the Eisenstein series
  (Rankin's method or the extended period polynomial of `E₁₂`). `[S31(b)]`
- That `L(Δ, 2)` and `L(Δ, 3)` are not rational multiples of each other times a power of `π`
  (expected; not known here as a theorem). `[not on the roadmap]`
- Manin's theorem for a general eigenform (ratios in the field of its Hecke eigenvalues).
  `[S31(b)]`
- These statements are instances of Manin's theorem on the
  periods of `Δ`. Whether they have been formalised elsewhere was not checked beyond TauCeti and
  Mathlib.

### S31(b), continued. The end values of `L(Δ, s)` and the prime `691` (`Cohomology/HeckeTwo.lean`, `Cohomology/DeltaEndValues.lean`, 18–19 Nov 2026)

**Results.** **`691 Λ(Δ, 1) = 1620 Λ(Δ, 3)`** and `Λ(Δ, 11) = Λ(Δ, 1)` (`Λ_delta_one`,
`Λ_delta_eleven`); so **`L(Δ, 1) = 810/(691π²) · L(Δ, 3)`** (`L_delta_one`) and
`L(Δ, 11) = (2π)¹⁰/10! · L(Δ, 1)` (`L_delta_eleven`). Numerically `L(Δ, 1) = 0.0374412812…`,
`810/(691π²) · L(Δ, 3) = 0.03744128…`.

With the previous section, every critical value `L(Δ, s)`, `s = 1, …, 11`, is now a rational
multiple of a power of `π` times `L(Δ, 2)` or `L(Δ, 3)`, and the `691` of Ramanujan's congruence
appears in the odd ones.

| Statement | Outline |
|---|---|
| `heckeTwo`: Popa–Zagier's element `T̃₂` written out (nine matrices of determinant 2, coefficients `±1/2`, `−1`) | computed from TauCeti's `PopaZagier.weight` (`scripts/numerics/pz_witness.py`) |
| `T₂^∞ = (2 0; 0 1) + (1 0; 0 2) + (1 1; 0 2)` (`upperTriangularSum_two`) | the upper-triangular representatives of determinant 2: `a > 0`, `ad = 2`, `0 ≤ b < d`, by `interval_cases` |
| **`T̃₂` satisfies the period relation (A)** (`periodRelation_heckeTwo`) | an explicit witness `y` (seven terms) with `(1 − S)T̃₂ − T₂^∞(1 − S) = (1 − T)y`; nineteen matrix products computed and normalised up to sign, then a linear identity (`module`) |
| `T̃₂` sends `X¹⁰ − Y¹⁰ ↦ 2049(X¹⁰ − Y¹⁰)`, `P⁺ ↦ −24P⁺ + 108(X¹⁰ − Y¹⁰)`, `P⁻ ↦ −24P⁻` (`periodAction_heckeTwo_*`) | evaluate both sides at a point `(x, y)` (polynomials over `ℂ` are determined by their values) and `ring` |
| `T₂Δ = −24Δ`, so `r_Δ ∣ T̃₂ = −24 r_Δ` (`heckeTwo_discriminant`, `periodAction_heckeTwo_deltaPeriodPolynomial`) | `τ(2) = −24` (TauCeti), `Δ` is an eigenform (`RamanujanTau/Basic.lean`), TauCeti's `periodAction_periodPolynomial` |
| `2073α + 108a = 0` for `r_Δ = α(X¹⁰ − Y¹⁰) + aP⁺ + bP⁻` (`deltaPeriod_eisenstein_coeff`) | apply `T̃₂`; `2049 + 24 = 2073 = 3 · 691` |
| The end values | `α = iΛ(1) = iΛ(11)` (coefficients of `X¹⁰`, `Y¹⁰`), `a = −45iΛ(3)` (coefficient of `X⁸Y²`) |

Also in this step: the L-value proofs no longer go through Eichler–Shimura. `dim W₁₀ = 3` comes
from TauCeti's direct count (`finrank_periodPolynomials_add_eq`), and the pairing on binary forms
was split out (`Cohomology/BinaryPairing.lean`, `Cohomology/DeltaPeriods.lean`), so
`DeltaLValues.lean` imports 108 TauCeti modules instead of 455.

**Not proved.**
- The analogous statements for other eigenforms (would need `T̃₂` acting on period polynomials
  of other degrees: the element is the same, only the polynomial identities change). `[S31(b)]`
- That the comparator check of these results fits in a CI runner: `leanchecker` used about
  12.5 GB of memory on the `RamanujanLValues` entry (19 Nov 2026), cause not yet found.
  `[not on the roadmap]`

### S33(c). Fifths and octaves: the Pythagorean comma (`Tones/Comma.lean`, 17 Nov 2026)

A pure fifth is the ratio `3/2`, an octave is `2`.

| Statement | Outline |
|---|---|
| `3^m ≠ 2^n` for `m > 0` (`three_pow_ne_two_pow`) | one side is odd, the other even (or `1`) |
| `log₂ 3` is irrational (`irrational_logb_two_three`) | `log₂ 3 = a/b` gives `3^{|b|} = 2^{|a|}` |
| twelve fifths over seven octaves is `3¹²/2¹⁹ = 531441/524288`, between `1` and `74/73` (`pythagorean_comma`, `pythagorean_comma_bounds`) | arithmetic |
| `(2^{7/12})¹² = 2⁷` and `2^{7/12} < 3/2 < 2^{7/12}(1 + 1/800)` (`tempered_fifth_pow`, `tempered_fifth_lt`, `pure_fifth_lt`) | compare twelfth powers |
| fifty-three fifths over thirty-one octaves lies between `1` and `1.0021` (`mercator_comma_bounds`) | arithmetic |
| `2^{k/N} ≠ 3/2` for all `k`, `N > 0`: no equal temperament contains a pure fifth (`equal_temperament_fifth_ne`) | the `N`-th power gives `3^N = 2^{k+N}` |

Not proved: that `7/12` and `31/53` are convergents of the continued fraction of `log₂(3/2)`.

### S30(a). The modular orbifold as a triangle: three reflections and the `(2, 3, ∞)` Coxeter group (`Orbifold/Triangle.lean`, 17 Nov 2026)

The triangle with vertices `i`, `ρ`, `∞` in the upper half-plane has sides `Re z = 0`, `|z| = 1`,
`Re z = −1/2` and angles `π/2`, `π/3`, `0`; two copies make the standard fundamental domain of
`SL(2, ℤ)`. The reflections in its sides are `σ₁(z) = −z̄`, `σ₂(z) = 1/z̄`, `σ₃(z) = −1 − z̄`
(anti-holomorphic maps of `ℍ`).

| Statement | Outline |
|---|---|
| The mirrors are the three sides (`refl₁_eq_self_iff`, `refl₂_eq_self_iff`, `refl₃_eq_self_iff`) | compare real parts; `1/z̄ = z ⟺ z z̄ = 1` |
| `σ₁σ₂ = S`, `σ₁σ₃ = T`, `σ₂σ₃ = ST` as maps of `ℍ` (`refl₁_refl₂`, `refl₁_refl₃`, `refl₂_refl₃`) | `−conj(1/z̄) = −1/z`; `−conj(−1 − z̄) = z + 1` |
| `(σ₁σ₂)² = 1`, `(σ₂σ₃)³ = 1` (`σ₁_mul_σ₂_sq`, `σ₂_mul_σ₃_cube`) | `w ↦ −1/(w + 1)` applied three times is the identity |
| The reflections satisfy the Coxeter relations of the matrix `m₁₂ = 2`, `m₂₃ = 3`, `m₁₃ = ∞` (`isLiftable_reflections`), so the Coxeter group of that matrix (Mathlib's `CoxeterMatrix.Group`) acts on `ℍ` with the `i`-th generator acting as `σᵢ` (`triangleAction`, `triangleAction_simple`) | the universal property of a Coxeter group (Mathlib's `CoxeterSystem.lift`) |
| Every `γ ∈ SL(2, ℤ)` acts on `ℍ` as some element of the Coxeter group (`exists_triangleAction_eq_smul`) | `S` and `T` generate `SL(2, ℤ)` (Mathlib) and each is a product of two reflections |

**Overlap, found after this was written (scan of 17 Nov 2026).** TauCeti's
`Analysis/Complex/Fuchsian/LevelOne/TriangleGroup.lean` already has the triangle, its angles, the
products of reflections in consecutive sides and `PSL(2, ℤ) ≅ Δ(3, 2, ∞)`; its `LevelOne/Basic.lean`
has the covolume `π/3`. What this file adds is the link to Mathlib's Coxeter groups. The items
below are therefore to be taken from TauCeti where it has them.

**Not proved.** That the action of the Coxeter group is faithful and that the triangle is a
fundamental domain for it (then the Coxeter group is `PGL(2, ℤ)` and `PSL(2, ℤ)` is its
subgroup of index two of products of an even number of reflections); the orbifold Euler
characteristic `1/2 + 1/3 − 1 = −1/6` and Gauss–Bonnet (area `π/3`).

### S27(c). The Fourier expansion of the completed Eisenstein series (`Zeros/EisensteinFourier.lean`, `Zeros/EisensteinConstantTerm.lean`, `Zeros/EisensteinFourierSeries.lean`, 17 Nov 2026)

**Result** (`completedEisenstein_fourier`). For `z = x + iy` and `Re s > 1`:

  `Λ(z, s) = 2ξ(2s)y^s + 2ξ(2s − 1)y^{1−s} + 8√y ∑_{m ≥ 1} m^{s−1/2} σ_{1−2s}(m) K_{s−1/2}(2πmy) cos(2πmx)`,

with `ξ(s) = π^{−s/2}Γ(s/2)ζ(s)` (Mathlib's `completedRiemannZeta`), `σ_{1−2s}(m) = ∑_{d∣m} d^{1−2s}`
and `K` the function of S27(b). The formula agrees with the published one (checked 17 Nov 2026
against lecture notes found by search, arXiv 2303.02520, which normalise the series to have
constant term `y^s + …`; ours is `2ξ(2s)` times theirs). No Fourier transform of
`(x² + y²)^{−s}` is used.

**Stage 1: a sum over pairs** (`EisensteinFourier.lean`). `Λ(z, s) = ∑_{(c, n) ∈ ℤ²} G(c, n)`
(`hasSum_eisFourierCoeff`), where `G = eisFourierCoeff` is

* `Γ(s)(πn²/y)^{−s}` for `c = 0`, `n ≠ 0`;
* `√y·Γ(s − 1/2)(πyc²)^{−(s − 1/2)}` for `c ≠ 0`, `n = 0`;
* `2√y(|n|/|c|)^{s−1/2}K_{s−1/2}(2πy|cn|)e^{−2πixcn}` for `c, n ≠ 0`.

| Statement | Outline |
|---|---|
| For `t > 0`: `t^{s−1}(Θ_z(t) − 1) = ∑_{(c, n)} F_{c,n}(t)` (`hasSum_eisFourierFun`), with `F_{0,n} = t^{s−1}e^{−πtn²/y}` (`n ≠ 0`) and `F_{c,n} = t^{s−1}√(y/t)e^{−πtyc² − π(y/t)n²}e^{−2πixcn}` (`c ≠ 0`) | the terms `(0, d)` of `Θ_z` are kept; for each `c ≠ 0` the sum over `d` is replaced by its Poisson transform (`tsum_epsteinTheta_inner`, from S27(a)); the two families are summable over `ℤ²` and have the same sum over each row `c` |
| `∫₀^∞ |t^{w−1}|e^{−at − b/t}dt ≤ e^{−r}(2/a)^{Re w}Γ(Re w)` if `r² ≤ ab` (`integral_norm_mellin_exp_le`) | `at + b/t ≥ (a/2)t + r` (`add_div_ge`: a quadratic in `t` with negative discriminant), then the Gamma integral |
| `∑_{(c, n)} ∫₀^∞ |F_{c,n}| < ∞` (`integral_norm_eisFourierFun_le`, `summable_eisFourierBound`) | with `a = πyc²`, `b = πyn²`, `r = πy|cn|`: the integral is `≤ C|c|^{−(2σ−1)}e^{−πy|n|}`, a product of two summable sequences since `2σ − 1 > 1`; the row `c = 0` is `C|n|^{−2σ}` |
| `Λ(z, s) = ∑_{(c, n)} ∫₀^∞ F_{c,n}` (`hasSum_integral_eisFourierFun`) | Mathlib's `hasSum_integral_of_summable_integral_norm` (sum and integral may be exchanged when the integrals of the norms are summable); `Λ` is the Mellin transform of `Θ_z − 1` for `Re s > 1` |
| the values of the integrals (`integral_eisFourierFun`) | Gamma integrals for `c = 0` or `n = 0`; for `c, n ≠ 0` the formula `∫₀^∞ e^{−at − b/t}t^{ν−1}dt = 2(b/a)^{ν/2}K_ν(2√(ab))` of S27(b) with `ν = s − 1/2` |

**Stage 2: the constant term** (`EisensteinConstantTerm.lean`).

| Statement | Outline |
|---|---|
| `∑_{n ≠ 0} |n|^{−v} = 2ζ(v)` (`hasSum_int_natAbs_cpow`) | split `ℤ` into `n ≥ 0` and `n < 0` |
| the pairs `(0, n)` sum to `2π^{−s}Γ(s)ζ(2s)y^s`; the pairs `(c, 0)` to `2π^{−(s−1/2)}Γ(s − 1/2)ζ(2s − 1)y^{1−s}` (`hasSum_eisFourierCoeff_zero_left`, `_zero_right`) | `(1/(An²))^w = A^{−w}|n|^{−2w}`; `√y·y^{−(s−1/2)} = y^{1−s}` |
| `ξ(2w) = π^{−w}Γ(w)ζ(2w)` (`completedRiemannZeta_two_mul`) | Mathlib's `riemannZeta_def_of_ne_zero` and `Gammaℝ_def` |
| `Λ = 2ξ(2s)y^s + 2ξ(2s − 1)y^{1−s} + ∑_{c, n ≠ 0} G(c, n)` (`completedEisenstein_eq_constantTerm_add`) | subtract the two families from the sum over all pairs |

**Stage 3: divisor sums** (`EisensteinFourierSeries.lean`).

| Statement | Outline |
|---|---|
| a sum over `ℤ²` of a function vanishing on the axes is the sum over `a, b ≥ 1` of the four terms `(±a, ±b)` (`tsum_int_prod_eq_tsum_pnat_prod`) | Mathlib's `tsum_int_eq_zero_add_tsum_pnat` in each variable |
| the four terms add up to `8√y(b/a)^{s−1/2}K_{s−1/2}(2πyab)cos(2πxab)` (`eisFourierOsc_four`) | the phases are `e^{∓2πixab}`, twice each |
| a sum over `(a, b)` is the sum over `m = ab` of the sum over factorisations (`tsum_pnat_prod_eq_tsum_divisorsAntidiagonal`) | Mathlib's `sigmaAntidiagonalEquivProd` (used there for Lambert series) |
| `∑_{ab = m}(b/a)^{ν} = m^{ν}∑_{d∣m}d^{−2ν}` (`sum_eisFourierPair`) | `b/a = m/a²` |

**Not proved.** The expansion for `Re s ≤ 1` (each term on the right is entire in `s` and the
series converges for every `s`, so the identity extends by the identity theorem once the
series is shown to be holomorphic in `s`; this needs a bound for `K_ν(x)` uniform in `ν` on
compact sets); the functional equation read off from the expansion (`K_{−ν} = K_ν` and
`m^{ν}σ_{−2ν}(m) = m^{−ν}σ_{2ν}(m)` exchange `s` and `1 − s` term by term); moderate growth as
`y → ∞`; Kronecker's limit formula (S27(d)).

### S27(b), first part. The Bessel function `K_ν` (`Zeros/BesselK.lean`, 17 Nov 2026)

**Definition.** For `x > 0` and complex `ν`: `K_ν(x) = ½∫₀^∞ e^{−(x/2)(t + 1/t)} t^{ν−1} dt`
(`besselK`), half the Mellin transform at `ν` of the kernel `e^{−(x/2)(t + 1/t)}`
(`besselKernel`). That this integral is the standard `K_ν` is DLMF 10.32.10 after the
substitution `t ↦ xt/2` (reference from memory; the value at `ν = 1/2` proved below agrees with
the standard one). AxiomMath's `modifiedBesselK` is the same integral for real `ν` in the
variable `t = e^u`.

| Statement | Outline |
|---|---|
| The integral converges for every `ν` (`mellinConvergent_besselKernel`) | the kernel is `≤ e^{−(x/2)t}`, and it is invariant under `t ↦ 1/t`, so it is `O(t^{−b})` at `0` for every `b`; Mathlib's `mellinConvergent_of_isBigO_rpow_exp` |
| **`K_{−ν} = K_ν`** (`besselK_neg`) | Mathlib's `mellin_comp_inv` and the invariance of the kernel |
| **`∫₀^∞ e^{−at − b/t}t^{ν−1}dt = 2(b/a)^{ν/2}K_ν(2√(ab))`**, `a, b > 0` (`mellin_exp_neg_add_div`) | `e^{−at − b/t}` is the kernel at `x = 2√(ab)` evaluated at `t/√(b/a)`; Mathlib's `mellin_comp_mul_left` |
| `∫₀^∞ e^{−b(w − 1/w)²}dw = ½√(π/b)` (`integral_gauss_sub_inv`) | Cauchy–Schlömilch. `φ(w) = w − 1/w` is a bijection `(0, ∞) → ℝ` with `φ′ = 1 + w^{−2}`, so `∫_ℝ e^{−bu²}du = ∫₀^∞ (1 + w^{−2})e^{−bφ(w)²}dw` (Mathlib's change of variables `integral_image_eq_integral_abs_deriv_smul`); the two halves are equal by `w ↦ 1/w` |
| **`K_{1/2}(x) = √(π/(2x))e^{−x}`** (`besselK_one_half`) | `t = w²` (Mathlib's `mellin_comp_rpow`) gives `∫₀^∞ e^{−(x/2)(w² + w^{−2})}dw`, and `w² + w^{−2} = (w − 1/w)² + 2` |

**Not proved.** The differential equation `x²K″ + xK′ = (x² + ν²)K`; the recurrences;
`K_ν(x) > 0` for real `ν`; the asymptotics for general `ν`.

The Fourier expansion that uses this function is the next section above (S27(c)).

### S27(a). Continuation and functional equation of `E*(z, s)`; the values at `s = 0` and the residue at `s = 1` (`Zeros/EisensteinTheta.lean`, `Zeros/EisensteinFE.lean`, `Zeros/EisensteinValues.lean`, 17 Nov 2026)

**Result.** For every `z` in the upper half-plane there is a function `Λ(z, s)` of `s ∈ ℂ`
(`completedEisenstein`) with

* `Λ(z, s) = π^{−s} Γ(s) E*(z, s)` for `Re s > 1` (`completedEisenstein_eq`);
* **`Λ(z, 1 − s) = Λ(z, s)`** (`completedEisenstein_one_sub`);
* `Λ(z, s) + 1/s + 1/(1 − s)` entire (`completedEisenstein_eq_sub`,
  `differentiable_completedEisenstein₀`);
* `Λ(γz, s) = Λ(z, s)` for `γ ∈ SL(2, ℤ)`, every `s` (`completedEisenstein_smul`).

`E*(z, s)` itself continues to `ℂ` (`eisensteinCont`), holomorphic for `s ≠ 1`
(`differentiableAt_eisensteinCont`), equal to `realEisenstein` for real `s > 1`
(`eisensteinCont_ofReal`), with **residue `π` at `s = 1`** (`tendsto_eisensteinCont_residue`) and
**`E*(z, 0) = −1`** (`eisensteinCont_zero`), both for every `z`. No Bessel function is used.

Here `E*(z, s) = ∑_{(c, d) ≠ 0} Q_z(c, d)^{−s}` with `Q_z(c, d) = |cz + d|²/y`, a positive
definite binary form of determinant `1` (`epsteinForm`, `epsteinTerm_eq_rpow`).

**The theta function** (`EisensteinTheta.lean`). `Θ_z(t) = ∑_{(c, d) ∈ ℤ²} e^{−πtQ_z(c, d)}`
(`epsteinTheta`).

| Statement | Outline |
|---|---|
| The series converges for `t > 0` (`summable_epsteinTheta_term`) | `e^{−u} ≤ 2/u²`, so a term with `(c, d) ≠ 0` is `≤ (2/(πt)²)·Q_z(c, d)^{−2}`, the term of `E*(z, 2)`, which converges (`RealEisenstein.lean`) |
| `Θ_z(t) − 1 ≤ e^{−πm(t − 1)}(Θ_z(1) − 1)` for `t ≥ 1`, `m = r(z)²/y` (`epsteinTheta_sub_one_le`) | `Q_z ≥ m` on nonzero vectors (Mathlib's `r(z)‖(c, d)‖ ≤ |cz + d|`); compare term by term |
| `Θ_z` is continuous on `t > 0` (`continuousOn_epsteinTheta`) | on `t ≥ a` the terms are bounded by those at `t = a` |
| `∑_n e^{−πan² + 2πivn} = a^{−1/2}∑_m e^{−π(m − v)²/a}` (`tsum_gauss_phase`) | Mathlib's `Complex.tsum_exp_neg_quadratic` (Poisson summation for a Gaussian) with `b = iv` |
| Poisson in `d` for fixed `c`: `∑_d e^{−πtQ_z(c, d)} = √(y/t)·∑_n K(c, n)`, `K(c, n) = e^{−πtyc² − π(y/t)n² − 2πixcn}` (`tsum_epsteinTheta_inner`, `thetaKernel`) | `Q_z(c, d) = (cx + d)²/y + c²y`; the formula above read from right to left with `a = y/t`, `v = −cx` |
| Poisson in `c` for fixed `n`: `∑_c K(c, n) = (ty)^{−1/2}·∑_m e^{−πQ_z(n, m)/t}` (`tsum_thetaKernel_outer`) | the same formula with `a = ty`, `v = −nx` |
| **`Θ_z(1/t) = tΘ_z(t)`** (`epsteinTheta_inv`) | write `Θ_z(t) = ∑_c∑_d`, apply the first step, exchange `∑_c∑_n = ∑_n∑_c` (`K` is absolutely summable on `ℤ²`: a product of two Gaussians), apply the second step; the constants are `√(y/t)/√(ty) = 1/t` |
| `Θ_{γz} = Θ_z` (`epsteinTheta_smul`) | `Q_{γz}(c, d) = Q_z((c, d)γ)`, from the same statement for the terms of `E*` |

**The functional equation** (`EisensteinFE.lean`).

| Statement | Outline |
|---|---|
| `∫₀^∞ (Θ_z(t) − 1)t^{s−1}dt = π^{−s}Γ(s)E*(z, s)` for `Re s > 1` (`mellin_epsteinTheta_sub_one`) | Mathlib's `hasSum_mellin_pi_mul` (Mellin transform of a sum of exponentials, term by term), with coefficient `0` at `(0, 0)` and `1` elsewhere |
| `Θ_z` is a `WeakFEPair` with `f = g = Θ_z`, weight `1`, root number `1`, constants `f₀ = g₀ = 1` (`eisensteinFEPair`) | the three inputs are continuity, the inversion, and the decay of `Θ_z − 1` faster than any power (`isBigO_epsteinTheta_sub_one`) |
| `Λ`, its functional equation, its poles and residues | Mathlib's `WeakFEPair.Λ`, `functional_equation`, `differentiable_Λ₀`, `Λ_residue_k`, `Λ_residue_zero`: Riemann's splitting of the Mellin integral at `t = 1`, done once for all such pairs |
| `E*(z, s) := π^s(Λ₀(s)/Γ(s) − 1/Γ(s + 1) − 1/((1 − s)Γ(s)))` is `π^sΛ(z, s)/Γ(s)` for `s ≠ 0` and is holomorphic for `s ≠ 1` (`eisensteinCont_eq_completed`, `differentiableAt_eisensteinCont`) | `1/Γ` is entire and `1/(sΓ(s)) = 1/Γ(s + 1)`, so the pole of `Λ` at `0` is cancelled |
| `E*(z, 0) = −1` | `1/Γ(0) = 0`, `Γ(1) = 1` |
| residue `π` at `s = 1` | `(s − 1)E*(z, s) = π^s((s − 1)(Λ₀/Γ − 1/Γ(s + 1)) + 1/Γ(s))`, continuous, value `π` at `s = 1` |

**At `i` and `ρ`** (`EisensteinValues.lean`). An identity for real `s > 1` between `E*(z, s)` and
a function holomorphic on `s ≠ 1` holds for all `s ≠ 1` (`eisensteinCont_eq_of_ofReal`; the
identity theorem on the connected set `ℂ ∖ {1}`). So

* `E*(i, s) = 4ζ(s)L(s, χ₄)` and `E*(ρ, s) = 6(√3/2)^sζ(s)L(s, χ₋₃)` for every `s ≠ 1`
  (`eisensteinCont_I`, `eisensteinCont_ρ`);
* `s = 0`: **`L(0, χ₄) = 1/2`, `L(0, χ₋₃) = 1/3`** (`LFunction_chiFour_zero`,
  `LFunction_chiThree_zero`), from `E*(z, 0) = −1` and `ζ(0) = −1/2`. These are `2h/w` for
  `ℚ(i)` and `ℚ(√−3)`;
* residue at `1`: `L(1, χ₄) = π/4`, `L(1, χ₋₃) = π/(3√3)` (`LFunction_chiFour_one_of_residue`,
  `LFunction_chiThree_one_of_residue`), a second proof of the values of `ClassNumberValues.lean`;
* the functional equation of `ζ(s)L(s, χ₄) = ζ_{ℚ(i)}(s)`: `π^{−s}Γ(s)ζ(s)L(s, χ₄)` is invariant
  under `s ↦ 1 − s` (`completed_zeta_mul_chiFour_one_sub`).

The statement "the residue of `E*(z, s)` at `s = 1` does not depend on `z`" is the analytic class
number formula for the two fields, read at the points `i` and `ρ`.

**Not proved.** That the continued `E*(·, s)` is an eigenfunction of `y²Δ` for every `s`
(proved only for real `s > 1`); the Fourier expansion in `x` (S27(b), (c)); Kronecker's limit
formula, the constant term at `s = 1` (S27(d)); the general statement
`E*(z_Q, s) = w·(√|D|/2)^s·ζ_K(s)` at a CM point for class number one, and the sum over the
class group otherwise.

### S25(b), application. Ramanujan's formula `ζ(s)ζ(s−α)ζ(s−β)ζ(s−α−β) = ζ(2s−α−β)∑σ_α(n)σ_β(n)n^{−s}` (`Dedekind/Ramanujan.lean`, 17 Nov 2026)

For complex `α, β` and `Re s, Re(s − α), Re(s − β), Re(s − α − β) > 1`
(`riemannZeta_mul_eq_LSeries_sigmaC_mul`). Iwaniec–Kowalski, *Analytic Number Theory*, (1.28).
In the PNT+ project (`PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean`, read 17 Nov 2026) the
statement `zeta_mul_zeta_mul_zeta_mul_zeta_eq` is a `sorry`; ours has the same shape, with
`sigmaC ν n = ∑_{d ∣ n} d^ν` (`sigmaC_apply`) in place of their `σᴿ`. With `α = β = 0`:
`ζ(s)⁴ = ζ(2s)∑τ(n)²n^{−s}`.

| Statement | Outline |
|---|---|
| `powC ν : n ↦ n^ν` is multiplicative, Bell series at `p` is `∑ aᵏXᵏ`, `a = p^ν`; `sigmaC ν = ζ * powC ν`, `σ_ν(pᵏ) = 1 + a + … + aᵏ` (`bellSeries_powC`, `sigmaC_prime_pow`) | `(pᵏ)^ν = (p^ν)ᵏ`; the Bell series is a ring homomorphism (`BellHom.lean`) |
| `∑ₖ SₖTₖXᵏ = (1 − abX²)/((1 − X)(1 − aX)(1 − bX)(1 − abX))`, `Sₖ = 1 + … + aᵏ`, `Tₖ = 1 + … + bᵏ` (`mk_geomSum_mul`) | no division by `a − 1` (it may vanish): `SₖTₖ − Sₖ₋₁Tₖ₋₁ = aᵏTₖ + bᵏSₖ − (ab)ᵏ`, so `(1 − X)∑SₖTₖXᵏ = G_{ab}G_a + G_{ab}G_b − G_{ab}` with `G_x = 1/(1 − xX)`, because `∑aᵏTₖXᵏ = G_aG_{ab}`; then `G_a + G_b − 1 = G_aG_b(1 − abX²)` |
| `sqLift f : m² ↦ f(m)`, zero off the squares, is multiplicative when `f` is (`isMultiplicative_sqLift`) | for coprime `m, n`: `mn` is a square iff both are (Mathlib `exists_associated_pow_of_mul_eq_pow`) |
| `sqLift f (pᵏ) = f(p^{k/2})` for `k` even, `0` for `k` odd; Bell series of `sqLift(μ·n^c)` is `1 − p^cX²` (`sqLift_prime_pow`, `bellSeries_sqLift_moebius`) | a square dividing `pᵏ` is `p^{2i}`; `μ(pʲ) = 0` for `j ≥ 2` |
| `L(sqLift f, s) = L(f, 2s)`; `L(f·n^c, s) = L(f, s − c)` (`LSeries_sqLift`, `LSeries_pmul_powC`) | reindex the sum over squares by `m ↦ m²`; `n^c/n^s = 1/n^{s−c}` |
| `σ_α·σ_β = ζ * n^α * n^β * n^{α+β} * sqLift(μ·n^{α+β})` (`sigmaC_pmul_eq`) | both sides multiplicative with the same Bell series at each prime (`eq_of_bellSeries_eq`) |
| the formula | L-series of a convolution is the product; `L(sqLift(μ·n^{α+β}), s) = 1/ζ(2s − α − β)`; writing `σ_α·σ_β` as a convolution of summable series also gives the convergence of `∑σ_ασ_βn^{−s}` |

Not done: the other open statements of that PNT+ file; offering this proof to PNT+ (to be decided by the
author; their definitions differ in name only).

### S22(c), (d) completed. `E*(·, s)` is an eigenfunction; the coprime sum; `G = (π/2)L′(−1, χ₄)`; `L′(−1, χ)` for odd `χ` (`Zeros/EisensteinLaplace.lean`, `Zeros/CoprimeEisenstein.lean`, `Zeros/CatalanDerivative.lean`, `Zeros/OddDerivative.lean`, 16 Nov 2026)

**The eigenfunction.** For `s > 1`: `y²Δ E*(·, s) = s(s − 1) E*(·, s)`
(`im_sq_mul_laplacian_realEisenstein`). With `E*(γz, s) = E*(z, s)` this makes `E*(·, s)` a
Maass form of weight `0` for `SL(2, ℤ)` (the growth condition is not treated).

| Statement | Outline |
|---|---|
| `Δ(∑ fᵢ) = ∑ Δfᵢ` on an open connected `U ⊂ ℂ`, if the first derivatives `Dfᵢ` and the derivatives of `∂ₓfᵢ`, `∂ᵧfᵢ` are bounded on `U` by summable sequences (`laplacian_tsum`) | Mathlib's theorem on the derivative of a series (`hasFDerivAt_tsum_of_isPreconnected`), applied to `∑ fᵢ` and then to `∑ ∂ₓfᵢ` and `∑ ∂ᵧfᵢ`; a linear form on `ℂ` is `L(1)·Re + L(i)·Im` (`clm_eq_re_im`), so the derivative of `D(∑ fᵢ)` exists and `Δ = ∂ₓ∂ₓ + ∂ᵧ∂ᵧ` (`laplacian_eq_of_hasFDerivAt`) |
| For `g` holomorphic, `Im g > 0`: `D(Im g)^s = s(Im g)^{s−1}·Im(g′·)`, and the derivative of `w ↦ D(Im g)^s(w)v` is explicit (`hasFDerivAt_rpowIm`, `hasFDerivAt_rpowImD1`) | chain rule and product rule; `D(Im g) = Im(g′·)` |
| `‖D(Im g)^s‖ ≤ s(Im g)^{s−1}|g′|`; second derivatives `≤ s(Im g)^{s−1}|g″| + s|s − 1|(Im g)^{s−2}|g′|²` (`norm_rpowImD1_le`, `norm_rpowImD2_le`) | `|Im(av)| ≤ |a||v|` |
| For the term `T = y^s/|cw + d|^{2s}`: `‖DT‖ ≤ (s/y)T`, second derivatives `≤ (s(s + 1)/y²)T` (`exists_epsteinFun_deriv`) | `T = Im(g)^s` with `g(w) = (aw + b)/(cw + d)`, `ad − bc = 1` (real `a, b`); `|g′| = Im g/y`, `|g″| = 2|c|/|cw + d|³ ≤ 2 Im g/y²` because `|c|y ≤ |cw + d|` |
| `y²Δ(∑ T) = s(s − 1)∑ T` for any family of distinct pairs (`im_sq_mul_laplacian_tsum_epsteinFun_comp`) | on the disc of radius `y/2` around `z`: `T ≤ K‖(c, d)‖^{−2s}` (Mathlib's bound on vertical strips), summable for `s > 1`; each term is an eigenfunction (`EisensteinTerm.lean`) |

A point of technique: in this Mathlib the norm on `ℂ →L[ℝ] ℂ →L[ℝ] ℝ` (where a second derivative
lives) unifies only after heavy unfolding (`rw [norm_zero]` fails on it, `Summable.of_norm_bounded`
times out). The proof therefore never uses a bilinear map with a norm: the second derivative is
carried by the two linear forms `D(∂ₓf)` and `D(∂ᵧf)`.

**The coprime sum.** `E(z, s) = ∑_{gcd(c, d) = 1} y^s/|cz + d|^{2s}` (`coprimeEisenstein`).

| Statement | Outline |
|---|---|
| The term of the bottom row of `γ ∈ SL(2, ℤ)` is `Im(γz)^s` (`epsteinTerm_bottomRow`) | `Im(γz) = y/|cz + d|²` |
| `E*(z, s) = ζ(2s)·E(z, s)` (`realEisenstein_eq_riemannZeta_mul`) | sort the pairs by `n = gcd(c, d)` (Mathlib `gammaSetDivGcdSigmaEquiv`); the pairs with gcd `n` are `n` times the coprime pairs and the term is homogeneous of degree `−2s` (`epsteinTerm_nsmul`); this is the proof of Mathlib's `G_k = ζ(k)E_k` with `|·|^{−2s}` in place of `(·)^{−k}` |
| `E(γz, s) = E(z, s)` (`coprimeEisenstein_smul`) | divide the statement for `E*` by `ζ(2s) > 0` |
| `y²Δ E(·, s) = s(s − 1)E(·, s)` (`im_sq_mul_laplacian_coprimeEisenstein`) | the series theorem above for the family of coprime pairs |

**Catalan's constant as a derivative.** `L′(−1, χ₄) = (2/π)L(2, χ₄)`, that is
`G = (π/2)L′(−1, χ₄)` (`deriv_LFunction_chiFour_neg_one`, `LFunction_chiFour_two_eq_deriv`).

| Statement | Outline |
|---|---|
| `χ₄` is primitive (`chiFour_isPrimitive`) | the conductor divides `4`; if it divided `2`, `χ₄` would be trivial on the units `≡ 1 mod 2`, but `χ₄(−1) = −1` |
| Gauss sum `∑ χ₄(a)e^{2πia/4} = 2i`; root number `ε(χ₄) = 1` (`gaussSum_chiFour`, `rootNumber_chiFour`) | `i − (−i)`; `ε = 2i/(i·√4)` |
| `Λ(−1, χ₄) = (4/π)L(2, χ₄)` (`completedLFunction_chiFour_neg_one`) | Mathlib's functional equation `Λ(1 − s, χ) = N^{s−1/2}ε(χ)Λ(s, χ⁻¹)` at `s = 2`: `4^{3/2} = 8`, `χ₄⁻¹ = χ₄`, `Λ(2) = Γ_ℝ(3)L(2)`, `Γ_ℝ(3) = 1/(2π)` |
| `1/Γ_ℝ` has derivative `1/2` at `0` (`hasDerivAt_inv_Gammaℝ_zero`) | `sΓ_ℝ(s) → 2` as `s → 0` (Mathlib) |
| `L′(−1) = Λ(−1)/2` (`hasDerivAt_LFunction_chiFour_neg_one`) | `L(s) = Λ(s)·(1/Γ_ℝ(s + 1))`, product rule, `1/Γ_ℝ(0) = 0` |

**Every primitive odd character; the hexagonal case** (`Zeros/OddDerivative.lean`).

| Statement | Outline |
|---|---|
| `L′(−1, χ) = N^{3/2} ε(χ) L(2, χ⁻¹)/(4π)` for `χ` primitive and odd modulo `N` (`hasDerivAt_LFunction_neg_one_of_odd`) | the proof for `χ₄` word for word: `Λ(−1, χ) = N^{3/2}ε(χ)Λ(2, χ⁻¹)`, `Λ(2, χ⁻¹) = L(2, χ⁻¹)/(2π)`, `L′(−1) = Λ(−1)/2` |
| `χ₋₃` is primitive; Gauss sum `i√3`; root number `1` (`chiThree_isPrimitive`, `gaussSum_chiThree`, `rootNumber_chiThree`) | the conductor divides the prime `3` and `χ₋₃ ≠ 1`; `ω − ω² = i√3` with `ω = e^{2πi/3} = −1/2 + i√3/2` |
| `L′(−1, χ₋₃) = (3√3/(4π)) L(2, χ₋₃)` (`deriv_LFunction_chiThree_neg_one`) | `N = 3`, `3^{3/2} = 3√3` |

From memory, not checked against a source and not formalised: the number `L′(−1, χ₋₃)` is the
logarithmic Mahler measure of `1 + x + y` (Smyth).

Not proved: the Fourier expansion of `E(z, s)` in `x` (Bessel functions), its continuation in `s`
and the functional equation `s ↔ 1 − s` (roadmap S27); complex `s`; the growth condition.

### S22(a), (b), S24(c). Jacobi's two-square count; the lattice sums as `ζ · L`; Catalan's constant (`Zeros/TwoSquares.lean`, `Zeros/EisensteinLattice.lean`, 16 Nov 2026)

| Statement | Outline |
|---|---|
| In a number field with `𝓞 K` a principal ideal ring, `#{α : N(α𝓞) = n} = #units · #{ideals of norm n}` for `n ≥ 1` (`card_absNorm_span_eq`) | the map (ideal `I`, unit `u`) `↦ u · gen(I)` is a bijection: `span{u·g} = span{g}`; two generators of one ideal are associated; `g ≠ 0` so `u` is determined |
| **Jacobi**: `#{(a, b) ∈ ℤ² : a² + b² = n} = 4 ∑_{d∣n} χ₄(d)` (`card_sq_add_sq`) | `K = ℚ(i)` (fourth cyclotomic field). TauCeti: `𝓞 K` is a PID, 4 units, every element is `a + bi` with norm `a² + b²`, `discr = −4`, `#{ideals of norm n} = ∑_{d∣n} χ_D(d)` for quadratic `K`, and `χ_{−4} = χ₄`. `(c, d) ↦ d + ci` is a bijection `ℤ² → 𝓞 K` (injective: the norm of a difference is a sum of two squares) |
| `#{(c, d) : c² − cd + d² = n} = 6 ∑_{e∣n} χ₋₃(e)` (`card_sq_sub_mul_add_sq`) | the same with `K = ℚ(ζ₃)`: PID (Mathlib `three_pid`), 6 units, norm `a² − ab + b²` (TauCeti), `discr = −3` (Mathlib `discr_prime`), `χ_{−3}` = the quadratic character mod 3 |
| Regrouping: `∑_a g(N a) = ∑_n #{a : N a = n} · g(n)` (`tsum_comp_eq_tsum_card_mul`) | sum over the fibres of `N` (`Equiv.sigmaFiberEquiv`, `Summable.tsum_sigma`); the inner sum is constant |
| If `#{a : N a = n} = w ∑_{d∣n} χ(d)` for `n ≥ 1` then `∑_a N(a)^{−s} = w ζ(s) L(s, χ)`, real `s > 1` (`tsum_natCast_rpow_eq`) | regroup; the result is `w` times the Dirichlet series of `ζ * χ` (Mathlib's `zetaMul`), which is `ζ(s)L(s, χ)` (TauCeti `LSeries_zetaMul`); the term `n = 0` vanishes on both sides |
| **`∑ (c² + d²)^{−s} = 4ζ(s)L(s, χ₄)`** (`tsum_sq_add_sq_rpow`), **`E*(i, s) = 4ζ(s)L(s, χ₄)`** (`realEisenstein_I_eq`) | the two lines above; summability from `summable_epsteinTerm` |
| **`∑ (c² − cd + d²)^{−s} = 6ζ(s)L(s, χ₋₃)`**, `E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)` (`tsum_sq_sub_mul_add_sq_rpow`, `realEisenstein_ρ_eq`) | the same |
| **`E*(i, 2) = (2π²/3) L(2, χ₄)`**, `E*(ρ, 2) = (3π²/4) L(2, χ₋₃)` (`realEisenstein_I_two`, `realEisenstein_ρ_two`) | `ζ(2) = π²/6` (Mathlib) |
| **`L(2, χ₄) = ∑_{k≥0} (−1)^k/(2k + 1)²`** (`hasSum_LFunction_chiFour_two`) | `L = ` its Dirichlet series for `Re s > 1`; even terms vanish, `χ₄(2k + 1) = (−1)^k` |
| `L(3, χ₄) = π³/32` (`LFunction_chiFour_three`); `L(−1, χ₄) = 0` (`LFunction_chiFour_neg_one`) | Mathlib's `hasSum_L_function_mod_four_eval_three` with `sin(πn/2) = χ₄(n)`; `χ₄` is odd and Mathlib has the trivial zeros of odd characters |

So Catalan's constant `G = 1 − 1/9 + 1/25 − …` is `L(2, χ₄)`, and the value of the real-analytic
Eisenstein series at the zero `i` of `E₆` is `E*(i, 2) = (2π²/3)·G`. The sums are over all of
`ℤ²` with the term `(0, 0)` equal to `0`.

Status of Jacobi's theorem: classical (Jacobi 1829); the count for `c² − cd + d²` is equally
classical. TauCeti has the
ideal count `∑_{d∣n} χ_D(d)`, from which both follow as above.

Not proved: `E*(·, s)` as an eigenfunction (term-by-term differentiation); the analytic
continuation and functional equation of `E*`; `G = (π/2)L′(−1, χ₄)` (S22(d));
the theta series `θ(τ)² = 1 + 4∑_n (∑_{d∣n}χ₄(d)) q^n` as a modular form of weight 1 and level 4
(the count is proved, the modularity is not). Irrationality of `G` is an open problem.

### S24(b), general `n`, and S25(b). Every cyclotomic field; the Bell series as a ring homomorphism (`Dedekind/BellHom.lean`, `Dedekind/CharacterProduct.lean`, `Dedekind/CyclotomicGeneral.lean`, 16 Nov 2026)

`K = ℚ(ζ_n)`, `n ≥ 1`. `charProd n = ∏_{χ mod n} χ` is the Dirichlet convolution of all Dirichlet
characters modulo `n`.

| Statement | Outline |
|---|---|
| `bellHom p`: for `p` prime, `f ↦ ∑_k f(p^k)X^k` is a ring homomorphism from arithmetic functions under Dirichlet convolution to power series; `bellSeries p μ = 1 − X`; a multiplicative function is determined by its Bell series at all primes (`bellSeries_moebius`, `eq_of_bellSeries_eq`) | `bellSeries_mul` of `LocalFactor.lean`, and the values of `μ` at prime powers |
| `∏_{ζ^d = 1}(1 − ζX) = 1 − X^d`; for a finite subgroup of `ℂˣ` with `d` elements, `∏_u (1 − uX) = 1 − X^d` (`prod_one_sub_root_mul_X`, `prod_subgroup_one_sub`) | evaluate at every `x ∈ ℂ` and use Mathlib's `xⁿ − yⁿ = ∏(x − ζy)`; a finite subgroup of `ℂˣ` is cyclic, so it is the group of `d`-th roots of unity |
| **`∏_{χ mod n}(1 − χ(a)X) = (1 − X^f)^{φ(n)/f}`**, `f` the order of the unit `a` (`prod_one_sub_dirichletCharacter`) | `χ ↦ χ(a)` is a homomorphism to `ℂˣ`; all its fibres have the same size `c`; its image is a subgroup with `d` elements, `cd = φ(n)`; `d ∣ f` because `χ(a)^f = 1`; `f ∣ d` because `χ(a^d) = 1` for all `χ` forces `a^d = 1` (characters separate points, Mathlib) |
| For `p ∤ n`: the local factors of `ζ_K` and of `charProd n` agree (`bellSeries_normCoeff_one_eq_bellSeries_charProd`) | number field side `(1 − X^f)^{−g}`, `f = ord_n(p)`, `gf = φ(n)` (`Cyclotomic.lean`); character side `∏_χ (1 − χ(p)X)^{−1}`; both are inverse to the same polynomial |
| For `p ∣ n`: the local factor of `charProd n` is `1` (`bellSeries_charProd_of_dvd`) | every character vanishes at `p` |
| **`charProd n (N)` = number of ideals of `ℤ[ζ_n]` of norm `N` if `(N, n) = 1`, and `0` otherwise** (`normCoeff_one_pmul_trivial_eq_charProd`, `dedekindZetaCoeff_cyclotomic_of_coprime`) | both sides are multiplicative with the same Bell series at every prime |
| **`∏_{χ mod n} L(s, χ) = ∑_{(N,n)=1} #{ideals of norm N}·N^{−s}`**, `Re s > 1` (`LSeries_charProd`, `prod_LFunction_eq_LSeries_coprime`) | the Dirichlet series of a finite convolution product is the product of the Dirichlet series (induction) |

This is `ζ_K` with its Euler factors at the primes dividing `n` removed. Not proved: the
statement with all Euler factors, `ζ_K = ∏_χ L(s, χ*)` over the primitive characters (for
`n = 12` it is `Twelve.lean`, by cases); the analytic continuation of the identity; the
consequence `L(1, χ) ≠ 0`. Status: classical. For S25(b): `bellHom` is the precise sense in which
Dirichlet convolution is, prime by prime, multiplication of power series; the coalgebra
formulation is not written.

### S24(b). `ζ_{ℚ(ζ₁₂)} = ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂)` (`Dedekind/LocalFactor.lean`, `Dedekind/Cyclotomic.lean`, `Dedekind/Twelve.lean`, 16 Nov 2026)

`K` is the twelfth cyclotomic field, `ℚ(ζ₁₂) = ℚ(i, √−3)`; `χ₁₂ = χ₋₄χ₋₃` is the character
modulo 12 (`chiTwelve`); `twelveAF = ζ * χ₋₄ * χ₋₃ * χ₁₂` (Dirichlet convolution).

| Statement | Outline |
|---|---|
| Bell series `bellSeries p f = ∑_k f(p^k)X^k`; `bellSeries p (f * g) = bellSeries p f · bellSeries p g` for `p` prime (`bellSeries_mul`) | a convolution at `p^k` only sees the divisors `p^i`; this is the Cauchy product |
| Local factor of `ζ_K` (any number field): if every prime above `p` has norm `p^f` and there are `g` of them, then `bellSeries p (ideal count) = (1 + X^f + X^{2f} + …)^g` (`bellSeries_normCoeff_one`) | TauCeti: the ideal count at `p^k` is the value at `p^k` of the product of the local factors at the primes above `p`; a local factor at a prime of norm `p^f` is the arithmetic function of `1 + X^f + …` (Mathlib `ofPowerSeries_pow`); `ofPowerSeries p` is multiplicative |
| Cyclotomic `K = ℚ(ζ_n)`, `n = p^k m`, `p ∤ m`, `f = ord_m(p)`, `g = φ(m)/f`: every prime above `p` has norm `p^f` and `bellSeries p (ideal count) = (1 − X^f)^{−g}` (`absNorm_eq_pow_orderOf`, `bellSeries_normCoeff_one_cyclotomic`) | TauCeti's splitting law (`inertiaDegIn_eq_orderOf`, `ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul`); the norm is `p^{residue degree}`; in a Galois extension all primes above `p` have the same residue degree |
| If `(1 − X^f)^g = (1 − X)(1 − aX)(1 − bX)(1 − cX)` then `(1 − X^f)^{−g}` is the product of the four geometric series (`stepSeries_pow_eq_geomSeries_mul`) | both are inverses of the same polynomial |
| `bellSeries p (ideal count of K) = bellSeries p (ζ * χ₋₄ * χ₋₃ * χ₁₂)` for every prime `p` (`bellSeries_normCoeff_one_twelve`) | six cases, table below; in each the polynomial identity is checked by `ring` |
| **The number of ideals of `ℤ[ζ₁₂]` of norm `n` is `(ζ * χ₋₄ * χ₋₃ * χ₁₂)(n)`** (`normCoeff_one_twelve`, `dedekindZetaCoeff_twelve`) | both sides are multiplicative and agree at prime powers |
| **`ζ_K(s) = ζ(s)L(s, χ₋₄)L(s, χ₋₃)L(s, χ₁₂)`**, `Re s > 1` (`dedekindZeta_twelve`) | the Dirichlet series of a convolution is the product of the Dirichlet series |
| `ζ_K = ζ_{ℚ(i)} · L(χ₋₃)L(χ₁₂) = ζ_{ℚ(ρ)} · L(χ₋₄)L(χ₁₂)` (`dedekindZeta_twelve_eq_gaussian_mul`, `…_eisenstein_mul`) | the quadratic cases of `Zeros/IdealCount.lean` |
| **`ℤ[ζ₁₂]` has 4 ideals of prime norm `p` if `p ≡ 1 mod 12`, and none otherwise** (`dedekindZetaCoeff_twelve_prime`) | the value at `p` is `1 + χ₋₄(p) + χ₋₃(p) + χ₁₂(p)`; for `p ∤ 12` this is `(1 + χ₋₄(p))(1 + χ₋₃(p))` |

| `p` | `f` | `g` | `χ₋₄(p)` | `χ₋₃(p)` | `χ₁₂(p)` | Euler factor |
|---|---|---|---|---|---|---|
| `≡ 1 mod 12` | 1 | 4 | 1 | 1 | 1 | `(1 − X)⁻⁴` |
| `≡ 5` | 2 | 2 | 1 | −1 | −1 | `(1 − X²)⁻²` |
| `≡ 7` | 2 | 2 | −1 | 1 | −1 | `(1 − X²)⁻²` |
| `≡ 11` | 2 | 2 | −1 | −1 | 1 | `(1 − X²)⁻²` |
| `2` (ramified) | 2 | 1 | 0 | −1 | 0 | `(1 − X²)⁻¹` |
| `3` (ramified) | 2 | 1 | −1 | 0 | 0 | `(1 − X²)⁻¹` |

So the ideal count of the field containing both `ℤ[i]` and `ℤ[ρ]` is a convolution of four
characters, and its value at a prime `p ∤ 12` is the product of the two counts
`(1 + χ₋₄(p))(1 + χ₋₃(p))` of `ℤ[i]` and `ℤ[ρ]`. Status: classical (the factorisation of the zeta
function of an abelian field into Dirichlet `L`-functions). The general lemmas
(`bellSeries_normCoeff_one`, `bellSeries_normCoeff_one_cyclotomic`) hold for every cyclotomic field; only the
comparison with the characters is done by cases for `n = 12`. Not proved: the general statement
`ζ_{ℚ(ζ_n)} = ∏_χ L(s, χ*)` over the primitive characters of conductor dividing `n`.

### S24(a), (b), quadratic case. Convolving `ζ` with a character counts ideals (`Zeros/IdealCount.lean`, 16 Nov 2026)

The underlying theorem is TauCeti's (`normCoeff_one_eq_zetaMul`): for a quadratic field of
discriminant `D`, the number of ideals of norm `n` is `(1 * χ_D)(n) = ∑_{d∣n} χ_D(d)`. Here it is
stated for `ℤ[i]` and `ℤ[ρ]` with the concrete characters, and joined to the zeros and to `E*`.

| Statement | Outline |
|---|---|
| `#{ideals of ℤ[i] of norm n} = ∑_{d∣n} χ₄(d) = (ζ * χ₄)(n)` (`dedekindZetaCoeff_gaussian`, `…_eq_zetaMul`); the same for `ℤ[ρ]` with `χ₋₃` | TauCeti's count, with `discr = −4` (`−3`) and `χ_{−4} = χ₄` (`χ_{−3}` = quadratic character mod 3) |
| `r₂(n) = 4 × #{ideals of norm n}`; `#{c² − cd + d² = n} = 6 × #{ideals of norm n}` | previous line and the counts of `TwoSquares.lean`, `EisensteinLattice.lean` |
| For `p` prime: `#{ideals of ℤ[i] of norm p} = 1 + χ₄(p)`: `1` if `p = 2`, `2` if `p ≡ 1 mod 4`, `0` if `p ≡ 3 mod 4` (`dedekindZetaCoeff_gaussian_prime_eq`); for `ℤ[ρ]`: `1` if `p = 3`, `2` if `p ≡ 1 mod 3`, `0` if `p ≡ 2 mod 3` | the divisors of `p` are `1, p` |
| `ζ_{ℚ(i)}(s) = ζ(s)L(s, χ₄)`, `ζ_{ℚ(ρ)}(s) = ζ(s)L(s, χ₋₃)`, `Re s > 1` (`dedekindZeta_gaussian`, `dedekindZeta_eisenstein`) | `ζ_K` is the Dirichlet series of the ideal count; the series of `ζ * χ` is `ζ · L(χ)` |
| **`E₆` has a zero at height `1/p` `⟺` `ℤ[i]` has an ideal of norm `p`**; **`E₄` has a zero at height `(√3/2)/p` `⟺` `ℤ[ρ]` has an ideal of norm `p`** (`exists_E₆_zero_iff_exists_ideal`, `exists_E₄_zero_iff_exists_ideal`) | both sides are `p ≢ 3 mod 4` (`p ≢ 2 mod 3`): an ideal is `(α)`, `α = d + ci`, of norm `c² + d²` |
| **`E*(i, s) = 4ζ_{ℚ(i)}(s)`**, **`E*(ρ, s) = 6(√3/2)^s ζ_{ℚ(ρ)}(s)`** (`realEisenstein_I_eq_dedekindZeta`, `realEisenstein_ρ_eq_dedekindZeta`) | `E*(i, s) = 4ζ(s)L(s, χ₄)` and the line above |

Not proved: the case of `ℚ(ζ₁₂)` (four characters; needs the splitting of primes in a field of
degree four); the general abelian case.

### S22(a). The values `L(1, χ)` of the June corpus (`Zeros/ClassNumberValues.lean`, 16 Nov 2026)

The five values checked numerically in `PythonAndVisualizations/lfunctions.py` (figure 39) are now
theorems: four here, and `L(2, χ₋₄) = G` as a series in `TwoSquares.lean`.

| Statement | Outline |
|---|---|
| **`L(1, χ₋₄) = π/4`** (`LFunction_chiFour_one`) | TauCeti's class number formula for `D = −4`: `h = 4L(1, χ)/π`; `h = 1` (`ℤ[i]` is a PID); the character of discriminant `−4` is `χ₄` |
| **`L(1, χ₋₃) = π/(3√3)`** (`LFunction_chiThree_one`) | the same for `D = −3`: `h = 3√3·L(1, χ)/π`, `h = 1` (Mathlib `three_pid`) |
| **`L(1, χ_D) = π/√|D|`** for imaginary quadratic `K`, `D ≠ −3, −4`, `|D| ≤ 9`; **`π/√7`** for `D = −7` (`LFunction_one_of_natAbs_discr_le_nine`, `LFunction_one_of_discr_eq_neg_seven`) | `h = √|D|·L(1, χ)/π` (two units); `h = 1` by Minkowski's bound for `|D| ≤ 9` (TauCeti) |
| **`L(1, χ₈) = log(1 + √2)/√2`** for `K = ℚ(√2)` (`LFunction_one_sqrt_two`) | `Res_{s=1}ζ_K = L(1, χ_D)` (TauCeti); the residue is `2^{r₁}(2π)^{r₂}hR/(w√|D|)` with `(r₁, r₂) = (2, 0)`, `h = 1`, `R = log(1 + √2)` (TauCeti), `w = 2`, `D = 8` |

For `D = −7` and `D = 8` the statement is about any field with that discriminant (resp. generated
by a root of `X² − 2`), with TauCeti's character `χ_D`; the field itself is not constructed here,
and `χ_D` is not rewritten as an explicit table of values. All four are classical (Dirichlet).

### S20(a), rank one. The heat equation for the Jacobi theta function (`Laplace/ThetaHeat.lean`, 16 Nov 2026)

`θ(z, τ) = ∑_{n ∈ ℤ} e^{2πi n z + πi n² τ}` is Mathlib's `jacobiTheta₂`; `θ′` is its `z`-derivative.

| Statement | Outline |
|---|---|
| `∂θ/∂τ = ∑ πi n² · (term)` (`hasSum_deriv_jacobiTheta₂_snd`) | on `Im t > Im τ/2` the terms are bounded by Mathlib's `e^{−π(T n² − 2S|n|)}`, which is summable; a locally uniform limit of holomorphic functions is differentiated term by term (`hasSum_deriv_of_summable_norm`) |
| `∂²θ/∂z² = ∑ (2πi n)² · (term)` (`hasSum_deriv_jacobiTheta₂'`) | the same for the series of `θ′` on the strip `|Im w| < |Im z| + 1`, with the bound multiplied by `2π|n|` |
| **`∂²θ/∂z² = 4πi · ∂θ/∂τ`** (`jacobiTheta₂_heat`, `iteratedDeriv_two_jacobiTheta₂`) | `(2πi n)² = 4πi · πi n²` term by term, and uniqueness of sums |

At `τ = it`: `∂θ/∂t = (1/4π) ∂²θ/∂x²`. Not proved: the lattice case `Δ_w ϑ_L = 4πi ∂_τ ϑ_L` in
rank above one; the heat operator of a Jacobi form of index `m`; the statement that `θ` is the heat
kernel of the circle.

### S22(c). The real-analytic Eisenstein series (`Zeros/RealEisenstein.lean`, 16 Nov 2026)

`E*(z, s) = ∑_{(c, d) ∈ ℤ²} y^s/|cz + d|^{2s}` (`realEisenstein`; the term of `(0, 0)` is `0`).

| Statement | Outline |
|---|---|
| The series converges for `s > 1` (`summable_epsteinTerm`) | Mathlib: `|cz + d|^{−k} ≤ r(z)^{−k}‖(c, d)‖^{−k}` and `∑ ‖(c, d)‖^{−k} < ∞` for `k > 2`; take `k = 2s` |
| The term of `(c, d)` at `γz` is the term of `(c, d)γ` at `z` (`epsteinTerm_smul`) | `c(γz) + d = ((c, d)γ)(z)/(c′z + d′)` (Mathlib `eisSummand_SL2_apply` with `k = 1`) and `Im(γz) = y/|c′z + d′|²` |
| `E*(γz, s) = E*(z, s)`, `γ ∈ SL(2, ℤ)` (`realEisenstein_smul`) | `(c, d) ↦ (c, d)γ` is a bijection of `ℤ²` |
| `E*(i, s) = ∑ (c² + d²)^{−s}` (`realEisenstein_I`); `E*(ρ, s) = (√3/2)^s ∑ (c² − cd + d²)^{−s}` (`realEisenstein_ρ`) | `|ci + d|² = c² + d²`, `|cρ + d|² = c² − cd + d²` |

So the values of `E*` at the two elliptic points are the Epstein zeta functions of the Gaussian and
of the Eisenstein integers. Proved later the same day: `E*(·, s)` is an eigenfunction of `y²Δ`
(`Zeros/EisensteinLaplace.lean`); `E*(i, s) = 4ζ(s)L(s, χ₋₄)` and
`E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)` (`Zeros/TwoSquares.lean`, `Zeros/EisensteinLattice.lean`).
Not proved: analytic continuation and the functional equation.

### S24(a), part. Primes and the rows of zeros (`Zeros/Primes.lean`, 16 Nov 2026)

| Statement | Outline |
|---|---|
| For `p` prime: `E₆` has a zero at height `1/p` `⟺ p ≢ 3 (mod 4)` (`exists_E₆_zero_im_eq_inv_prime_iff`) | heights are `1/(c² + d²)`, `(c, d)` coprime (S21(a)). `⟸`: Fermat's two-square theorem (Mathlib `Nat.Prime.sq_add_sq`), and `a² + b² = p` forces `gcd(a, b) = 1` because `gcd² ∣ p`. `⟹`: a sum of two squares is not `3 mod 4` |
| If `E₄` has a zero at height `(√3/2)/p` then `p ≢ 2 (mod 3)` (`mod_three_of_E₄_zero_im`) | `c² − cd + d²` is never `2 mod 3` |

So the primes that are not Gaussian primes (`2` and `p ≡ 1 mod 4`) are exactly the primes `p` with
a row of zeros of `E₆` at height `1/p`.

**The converse for `E₄` (`Zeros/EisensteinPrimes.lean`, 16 Nov 2026).**

| Statement | Outline |
|---|---|
| For `p ≡ 1 (mod 3)` prime there is `x` with `x² + x + 1 ≡ 0 (mod p)` (`exists_sq_add_self_add_one_eq_zero`) | `3` divides the order `p − 1` of `(ℤ/p)ˣ`, so there is `u` of order 3 (Cauchy); `(u − 1)(u² + u + 1) = u³ − 1 = 0` in a field |
| Every prime `p ≡ 1 (mod 3)` is `c² − cd + d²` (`prime_eq_sq_sub_mul_add_sq`) | Thue: with `k = ⌊√p⌋` there are `(k+1)² > p` pairs `(a, b)`, `0 ≤ a, b ≤ k`, so two have the same `a − xb mod p`; their difference has `|a|, |b| ≤ k`, `a ≡ xb`, so `p ∣ a² + ab + b²` and `0 < a² + ab + b² < 3p`. It is not `2p`: if `a² + ab + b²` is even then `a, b` are even and `4` divides it. Take `c = a`, `d = −b` |
| For `p` prime: `E₄` has a zero at height `(√3/2)/p` `⟺ p ≢ 2 (mod 3)` (`exists_E₄_zero_im_eq_prime_iff`) | the line above, `3 = 1² − 1·(−1) + (−1)²`, and `gcd(c, d)² ∣ p` forces coprimality |

So: a prime `p` has a row of zeros of `E₆` at height `1/p` iff it is not a Gaussian prime, and a
row of zeros of `E₄` at height `(√3/2)/p` iff it is not an Eisenstein prime. By `p mod 12`:
`1`: both; `5`: `E₆` only; `7`: `E₄` only; `11`: neither (and `2`: `E₆`; `3`: `E₄`).

### S23(b). The first Rankin–Cohen bracket; the Hessian of any modular form (`SerreDerivative/RankinCohen.lean`, `HessianForm.lean`, 16 Nov 2026)

`κ_γ(z) = (2πi)⁻¹ c/(cz + d)` for `γ = (a b; c d) ∈ SL(2, ℤ)` (`kap`). All forms are of level one.

| Statement | Outline |
|---|---|
| If `f∣[k]γ = f` then `(Df)∣[k+2]γ = Df + kκf` (`D_slash_of_invariant`) | Mathlib's `normalizedDerivOfComplex_SL_slash`, rearranged |
| `[f, g]₁ = k f Dg − l g Df` satisfies `[f, g]₁∣[k+l+2]γ = [f, g]₁` (`rankinCohenFun_slash`) | slash of a product is the product of slashes; the two error terms are `klκfg` and cancel |
| `[f, g]₁` is a cusp form of weight `k + l + 2` (`rankinCohenOne`) | holomorphic; `Df → 0` at `i∞` (Mathlib), so `f·Dg → 0` |
| `[E₄, E₆]₁ = −3456Δ` (`rankinCohenOne_E₄_E₆`) | Ramanujan's formulas: `2E₂E₄E₆ − 2E₄³ − 2E₂E₄E₆ + 2E₆²` |
| `Dκ = −κ²` (`D_kap`) | derivative of `c/(cz + d)` |
| `(D²f)∣[k+4]γ = D²f + (2k+2)κDf + k(k+1)κ²f` (`D_D_slash_of_invariant`) | apply the law of `D` in weight `k + 2` to `Df∣[k+2]γ = Df + kκf`, with the product rule and `Dκ = −κ²` |
| `H(f) = k f D²f − (k+1)(Df)²` satisfies `H(f)∣[2k+4]γ = H(f)` (`hessianFun_slash`) | substitute the two lines above: the coefficient of `κ f Df` is `2k(k+1) − 2k(k+1)` and that of `κ²f²` is `k²(k+1) − k²(k+1)` |
| `H(f)` is a cusp form of weight `2k + 4` (`hessianForm`); `H(E₄) = 960Δ`, `H(E₆) = −3024E₄Δ` as cusp forms | as for the bracket |

This closes the gap left in S23(a): there the Hessian was shown free of `E₂` only on polynomials in
`E₄, E₆`. `[f, f]₂ = (k + 1) H(f)` in the usual normalisation. Not proved: the brackets `[f, g]_n`
for `n ≥ 2` and `f ≠ g`; levels above one; that `[·,·]₁` makes `M_*` a graded Lie algebra.

### S22(c), part. `Im(γz)^s` is an eigenfunction (`Zeros/EisensteinTerm.lean`, 16 Nov 2026)

| Statement | Outline |
|---|---|
| For `g` holomorphic: `|∇ Im g|² = |g′|²` (`norm_gradient_im_sq`) | the real derivative of `Im g` is `v ↦ Im(g′ v)`; at `v = 1, i` this gives `Im g′`, `Re g′` |
| `Δ (Im g)^s = s(s − 1)(Im g)^{s−2}|g′|²` where `Im g > 0` (`laplacian_im_rpow_comp`) | TauCeti's chain rule `Δ(F∘q) = F″(q)|∇q|² + F′(q)Δq`, and `Im g` is harmonic |
| For real `a, b, c, d` with `ad − bc = 1`: `Im((az+b)/(cz+d)) = y/|cz+d|²`, derivative `1/(cz+d)²` (`im_mobius`, `hasDerivAt_mobius`) | computation |
| `y²Δ(Im(γz)^s) = s(s − 1) Im(γz)^s` for `γ ∈ SL(2, ℝ)` (`im_sq_mul_laplacian_mobius_rpow`) | `|γ′|² = (Im γz / y)²` |

So every term of the real-analytic Eisenstein series `E(z, s) = ∑ Im(γz)^s` is an eigenfunction of
`y²Δ` with eigenvalue `s(s − 1)`. Not proved: convergence for `s > 1` and term-by-term
differentiation, hence the statement for `E(z, s)` itself; the invariance of `y²Δ` for general
functions (only for functions of `Im`).

### S20(c), S21(c). The hyperbolic Laplacian and the potential (`Zeros/Potential.lean`, 16 Nov 2026)

`Δ` is Mathlib's Laplacian on `ℂ`; the hyperbolic Laplacian is `y²Δ`. For real `k` and `f`
holomorphic, `u = (k/2)log y + log|f|` (`potential`).

| Statement | Outline |
|---|---|
| `Δ(g ∘ Im) = g″ ∘ Im` (`laplacian_comp_im`) | the second derivative of `g ∘ Im` is `g″ · Im ⊗ Im` (composition with a linear map); `Im 1 = 0`, `Im i = 1` |
| `Δ log y = −1/y²` (`laplacian_log_im`); `y²Δ(y^s) = s(s − 1)y^s` (`im_sq_mul_laplacian_im_rpow`) | `g″` for `g = log`, `g = x^s` |
| `Δu = −(k/2)/y²` where `f ≠ 0` (`laplacian_potential`); `y²Δu = −k/2` for `f` on `ℍ` (`im_sq_mul_laplacian_potential`) | `log|f|` is harmonic off the zeros (Mathlib `AnalyticAt.harmonicAt_log_norm`); add the previous line |
| `|f|²y^k` and `u` are `Γ`-invariant for `f` of weight `k` (`sq_norm_mul_im_zpow_smul`, `potential_smul`) | `|f|²y^k` is the norm of Mathlib's Petersson product of `f` with itself, which is invariant; take logarithms |
| `E₄`: `y²Δu = −2` off `Γ·ρ`; `E₆`: `−3` off `Γ·i` | S21(a) |

Reading: `u` lives on the orbifold, its hyperbolic Laplacian is the constant `−k/2` away from the
zeros (a uniform background fixed by the weight), and the zeros are the sources. Not proved: the
local form `u ∼ m log|z − a|` at a zero of order `m`; Gauss's law (integrating `y²Δu` over the
orbifold of area `π/3` gives the valence formula); invariance of `y²Δ` under Möbius maps; that the
real-analytic Eisenstein series `∑ Im(γz)^s` is an eigenfunction.

### S21(a). The zeros of `E₄` and `E₆` (`Zeros/Eisenstein.lean`, 16 Nov 2026)

| Statement | Outline |
|---|---|
| `E₄(ρ) = 0` (`E₄_ρ`), `E₆(i) = 0` (`E₆_I`) | TauCeti's valence formula `N + ½ord_i + ⅓ord_ρ + ord_∞ = k/12` times 6: for `k = 4`, `6N + 3ord_i + 2ord_ρ + 6ord_∞ = 2` forces `ord_ρ ≠ 0`; for `k = 6` the right side is 3 and `ord_i` is odd |
| `E₄(z) = 0 ⟺ z ∈ Γ·ρ` (`E₄_eq_zero_iff`) | an orbit of elliptic order `e` has no zero when `ke < 12` (TauCeti); `e ≤ 2` off the orbit of `ρ`; the order is constant on orbits |
| `E₆(z) = 0 ⟺ z ∈ Γ·i` (`E₆_eq_zero_iff`) | orbits with `e = 1`: `6 < 12`; the orbit of `ρ`: `E₄` vanishes there and `E₄`, `E₆` have no common zero |
| `Im(γ·ρ) = (√3/2)/(c² − cd + d²)`, `Im(γ·i) = 1/(c² + d²)` (`im_smul_ρ`, `im_smul_I`) | `Im(γz) = Im z/|cz + d|²` (Mathlib) and `|cρ + d|² = c² − cd + d²` |
| The heights of the zeros of `E₄` are `(√3/2)/(c² − cd + d²)`, `(c, d)` coprime; of `E₆`: `1/(c² + d²)` (`exists_E₄_zero_im_iff`, `exists_E₆_zero_im_iff`) | bottom rows of `SL(2, ℤ)` are exactly the coprime pairs (Mathlib `bottom_row_coprime`, `bottom_row_surj`) |

So the rows of zeros in the half-plane picture of `E₄` sit at heights `(√3/2)/N` with `N` a norm
of a primitive Eisenstein integer (`1, 3, 7, 13, 19, 21, …`), and those of `E₆` at `1/N` with `N`
a norm of a primitive Gaussian integer (`1, 2, 5, 10, 13, 17, …`). With S23(a) the divisors are
`div E₄ = Γ·ρ` and `div E₆ = Γ·i`, each point with multiplicity one.

Not proved: the tree (the orbit of the arc from `i` to `ρ` is a trivalent tree with vertices
`Γ·ρ` and edge midpoints `Γ·i`); `PSL(2, ℤ) ≅ ℤ/2 ∗ ℤ/3`; zeros placed freely at weight 12 each
(S21(g)); the Nullstellensatz dictionary (S21(h)).

See the description field of each `formalization.yaml`:
`Workshop/RamanujanCongruences`, `tau-track/TauTrack/LevelEleven`, `tau-track/TauTrack/RamanujanTau`,
`Workshop/HeckePropagation`.

### S34(c). Haberland's formula through the standard fundamental domain (19 Nov 2026)

Source for the statement: Paşol–Popa, arXiv 1202.5802, Theorem 3.2(a), conventions of their §2–3
(read 19 Nov 2026 through ar5iv): `ρ_f(X) = ∫₀^{i∞} f(t)(t − X)^w dt`,
`(f, g) = ∫_{SL₂(ℤ)\ℍ} f ḡ y^k dx dy / y²`, `⟨(aX + b)^w, (cX + d)^w⟩ = (ad − bc)^w`,
`P ∣ g = P(gX)(cX + d)^w` (this is TauCeti's `binaryFormRep (op g)`), and
`6 C_k (f, g) = ⟨ρ_f ∣ (T − T⁻¹), ρ̄_g⟩`, `C_k = −(2i)^{k−1}`. Their proof uses Stokes on the
ideal quadrilateral `i∞, −1, 0, 1` (six copies of the fundamental domain, three cusps). The
derivation below uses the standard domain `𝒟`, which has one cusp, so that it can run
on TauCeti's Green theorem for a rectangle.

1. `F(z) = ∫_{i∞}^z f(t)(t − z̄)^w dt`; `∂F/∂z = f(z)(z − z̄)^w` and `ḡ` is antiholomorphic, so
   `d(F ḡ dz̄) = f ḡ (2iy)^w dz ∧ dz̄ = C_k f ḡ y^k dx dy / y²`.
2. Stokes on `𝒟` cut at height `Y`; the top edge tends to `0` (both factors decay at the cusp).
3. Vertical sides: `F(z + 1) = F(z)` (the period of `T` vanishes), so they cancel.
4. Arc: `S` maps the arc `ρ → i` onto `i → ρ + 1`; with `j(S, z̄)^w F(Sz) = F(z) + ρ_f(z̄)`
   (Paşol–Popa (3.5) at level one) the weights cancel and
   `C_k (f, g) = −∫_ρ^i ρ_f(τ̄) ḡ(τ) dτ̄ = −conj ⟨ρ̄_f, R_ρ − R_i⟩`,
   `R_z = ∫_z^{i∞} g(t)(t − X)^w dt` (using `P(τ) = ⟨P, (X − τ)^w⟩` for `w` even).
5. `R_{Sz} = (R_z − ρ_g) ∣ S` and `R_{Tz} = R_z ∣ T⁻¹`; at the fixed points `S i = i` and
   `S T ρ = ρ`: `R_i = (R_i − ρ_g) ∣ S`, `R_ρ = (R_ρ ∣ T⁻¹ − ρ_g) ∣ S`.
6. Algebra (**done 19 Nov 2026**, `Cohomology/HaberlandAlgebra.lean`, standard axioms):
   `2⟨P, R_i⟩ = ⟨P, ρ⟩` (order 2 at `i`), `3⟨P, R_ρ⟩ = ⟨P, ρ⟩ + ⟨P ∣ T⁻¹, ρ⟩` (order 3 at `ρ`),
   `⟨P ∣ T, Q⟩ + ⟨P, Q ∣ T⟩ = ⟨P, Q⟩`, hence `6⟨P, R_ρ − R_i⟩ = −{P, ρ}`
   (`six_mul_pairing_sub`). With step 4: `6 C_k (f, g) = {ρ_f, ρ̄_g}`.

Numerical check (`scripts/numerics/haberland.py`, 30 digits, `f = g = Δ`): `(Δ, Δ) =
1.0353620568043209223…·10⁻⁶`; `6 C_k (Δ, Δ)`, `⟨ρ_Δ ∣ (T − T⁻¹), ρ̄_Δ⟩` and six times the
arc integral of step 4 all agree.

Green's theorem, **done 19 Nov 2026** (`Haberland/ShearGreen.lean`, standard axioms). The
cut-off is along the translate `√(1 − u²) + L` of the arc rather than at a fixed height: the
shear `(u, v) ↦ (u, h(u) + v)` has Jacobian 1 (it preserves area, as the author noted), so the
pull-back has the same curl and no change-of-variables factor. Built on Mathlib's divergence
theorem on a rectangle (`integral_divergence_prod_Icc_of_hasFDerivAt_of_le`), which is
vector-valued, so complex forms need no splitting into real and imaginary parts.
- `integral_curl_shear`: Green for `P dx + Q dy` on the sheared rectangle, any `C²` shear `h`.
- `integral_dzbar_shear`: the case `G dz̄`, curl `−i G'(1) − G'(i)`; bottom and top edges carry
  `(1 − i h'(u)) du`, the sides `−i dv`.
- `curl_conj_mul`: for `a`, `B` holomorphic the curl of `conj(a) B dz̄` is `−2i conj(a) B'`.
- `arcHeight u = √(1 − u²)`, `C²` on `u² < 1`, positive there.

The analytic half, **done 19 Nov 2026** except the limit (all standard axioms):
- `Haberland/VectorEichler.lean`. The functional `𝓡_f(z) : P ↦ ∫_z^{i∞} f(τ) P(τ, 1) dτ`
  (vertical ray), defined on the monomial basis by the moments `A_m(z) = ∫_z^{i∞} f(τ) τ^m dτ`.
  - (R1) `hasDerivAt_rayMoment`: `A_m' = −f zᵐ`. The moments are written through TauCeti's
    Eichler integrals `e_j = j!/(−2πi)^{j+1} E_{j+1}f`, with `e_j' = −j e_{j−1}` and
    `e_0' = −f`; the derivative telescopes since `C(m,j)(m − j) = C(m,j+1)(j + 1)`.
    `hasDerivAt_eichlerFunctional`: `d/dz 𝓡_f(z)(P) = −f(z) P(z, 1)`.
  - (R2)/(R3) `eichlerFunctional_binaryFormRep`: for `γ ∈ SL(2, ℤ)`,
    `𝓡_f(z)(P ∣ γ) = 𝓡_f(γz)(P) + ∫_{i∞}^{γ∞} f(τ) P(τ, 1) dτ`. Not by the constant-of-integration
    argument planned earlier: TauCeti already has the substitution `z ↦ γz` for an integral from a
    point of `ℍ` to `i∞` (`integral_Ioi_slash_eq_add_cuspIntegral`, Cauchy for the triangle
    `γz, γ∞, i∞`), with the hypotheses supplied by its period-integrand lemmas.
- `Haberland/ArcPairing.lean`. `R_z = binaryFormDual(𝓡_g(z))`; `R_{Tz} = R_z ∣ T⁻¹`,
  `R_{Sz} = (R_z − r_g) ∣ S` with TauCeti's `periodPolynomial` `r_g` (whose binary form is
  `binaryFormDual` of `P ↦ ∫₀^{i∞} g P`, so the conventions agree). At `S i = i` and `S T ρ = ρ`
  these are the hypotheses of `six_mul_pairing_sub`: `6(𝓡_g(ρ)(P) − 𝓡_g(i)(P)) = −{P, r_g}`.
  The fundamental theorem of calculus along `z(u) = u + i√(1 − u²)`, `u ∈ [−½, 0]`, with
  primitive `−𝓡_g(z)(P)`: **`6 ∫_ρ^i g(z) P(z, 1) dz = −{P, r_g}`** for every period polynomial
  `P` (`six_mul_integral_arc`).
- `Haberland/BoundaryForm.lean`. `Φ_f(z) = R^f_z(z̄, 1)`, `G = −Φ_f ḡ`. `Φ_f(z + 1) = Φ_f(z)`;
  `z̄ʷ Φ_f(−1/z) = Φ_f(z) − r_f(z̄, 1)` (homogeneity of `R` in degree `w`);
  `G(−1/z) = z̄²(G(z) + r_f(z̄, 1) ḡ(z))`. On the arc `S z(u) = z(−u)` and
  `(1 + i h'(u)) z̄(u)² = −(1 − i h'(u))`, so the right half of the arc folds onto the left:
  `∫_arc G dz̄ = −conj ∫_ρ^i g r̄_f dz` and **`6 ∫_arc G dz̄ = conj {r̄_f, r_g}`**
  (`six_mul_integral_bottom`; `r̄_f` = coefficients conjugated, `binaryConj`).
- `Haberland/BoundaryGreen.lean`. `G = ∑ⱼ cⱼ conj(zʲ g) A_{w−j}` is `C¹` on `ℍ` with curl
  `−2i f ḡ (z̄ − z)ʷ` (`curl_boundaryG`). Green on `{|x| ≤ ½, h(x) ≤ y ≤ h(x) + T}` with the
  sides cancelling by periodicity (`green_boundaryG`):
  `∫∫ −2i f ḡ (z̄ − z)ʷ = ∫_arc G dz̄ − top(T)`.

The limit, **done 19 Nov 2026**:
- `Haberland/TopDecay.lean`. `Φ_f(z) = ∑ⱼ C(w,j)(−1)ʲ (z̄ − z)^{w−j} e_j(z)` with `|z̄ − z| = 2y`
  and the `e_j` bounded at `i∞` (TauCeti's `isZeroAtImInfty_eichlerIntegral`), so `Φ_f = O(yʷ)`;
  `g = O(e^{−2πy})` (Mathlib's `CuspFormClass.exp_decay_atImInfty`); hence `G → 0` at `i∞` and
  `top(T) → 0` (`tendsto_topIntegral`).
- `Haberland/PeterssonPlane.lean`. Mathlib's measure on `ℍ` is the pull-back of Lebesgue
  measure with density `1/y²`; set integrals and integrability over measurable `D ⊆ ℍ` move to
  `ℝ × ℝ` (`setIntegral_upperHalfPlane`, `integrableOn_upperHalfPlane_iff`), and `𝒟` is
  `{|x| ≤ ½, y ≥ √(1 − x²)}` in coordinates (`toC_preimage_fd`).
- `Haberland/Formula.lean`. The shear is measure preserving (`MeasurePreserving.skew_product`
  with translations), so the rectangle integral is the integral over the truncated domain
  `fdTrunc T`; `fdTrunc n` increases to `𝒟` (`tendsto_setIntegral_of_monotone`, integrability from
  TauCeti's `integrableOn_petersson_fd_left`); on `𝒟` the area integrand is `(−2i)ʷ` times the
  plane Petersson integrand.

**Haberland's formula, done 19 Nov 2026** (`TauTrack.Haberland.haberland`, standard axioms):
for level-one cusp forms `f`, `g` of weight `w + 2`, `w` even,
`6 (−2i)^{w+1} ⟨g, f⟩ = conj {r̄_f, r_g}`, with `⟨g, f⟩ = peterssonInner (w + 2) 𝒟 g f`
(`= ∫_𝒟 ḡ f yᵏ dμ`, Paşol–Popa's `(f, g)`), `{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩`. Since
`(−2i)^{w+1} = −(2i)^{k−1} = C_k` for `w` even, this is Paşol–Popa's Theorem 3.2(a). The `6`
is `2 · 3`, the orders of the stabilisers of `i` and `ρ`. Files, in order: `ShearGreen`,
`VectorEichler`, `ArcPairing`, `BoundaryForm`, `BoundaryGreen`, `TopDecay`, `PeterssonPlane`,
`Formula` (all in `tau-track/TauTrack/Haberland/`), with `Cohomology/HaberlandAlgebra`.

### S31(b), completed. The polarization: both Hodge–Riemann relations and Poincaré duality (`Haberland/Isotropy.lean`, `Haberland/Positivity.lean`, `Haberland/Polarization.lean`, 19 Nov 2026)

**Results** (standard axioms). For `w` even and positive, `k = w + 2`:
1. **`{r_f, r_g} = 0`** for all cusp forms `f`, `g` of weight `k` (`bracket_periodPolynomial_eq_zero`):
   the first Hodge–Riemann relation, `H^{k−1,0}` is isotropic.
2. **`i^{w+1} {r_f, r̄_f} = 6 · 2^{w+1} ⟨f, f⟩`** (`I_pow_mul_bracket_self`), hence
   **`0 < i^{w+1} {r_f, r̄_f}`** for `f ≠ 0` (`hodgeRiemann_pos`): the second relation.
3. **The pairing on `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)` is nondegenerate** (`parabolicPairing_nondegenerate`),
   and so is `w!{·, ·}` on the lattice `L_w` (`latticePairing_nondegenerate`). This was the open
   item "nondegeneracy for general `w`" (Poincaré duality); before, only `w = 10` was done.
4. **`w!{·, ·}` is a polarization in TauCeti's sense** of the integral Hodge structure of weight
   `k − 1` on `L_w` (`isPolarization_latticePairing`, `parabolicPolarization`,
   `isPolarizable_parabolicIntegralHodgeStructure`).

| Statement | Outline |
|---|---|
| (1) | The holomorphic companion of Haberland's argument. Boundary form `G = −conj(Ψ_f g)` with `Ψ_f(z) = R^f_z(z, 1) = ∫_z^{i∞} f(τ)(z − τ)ʷ dτ`. `Ψ_f g` is holomorphic, so the curl of `G dz̄` is `0` (`curl_conj_mul` with a constant second factor). `Ψ_f(z + 1) = Ψ_f(z)`, `zʷ Ψ_f(−1/z) = Ψ_f(z) − r_f(z, 1)` (same proof as for `Φ_f`, evaluating at `z` instead of `z̄`), so `G(−1/z) = z̄²(G(z) + r̄_f(z̄, 1) ḡ(z))`: the law of the arc reflection with `r̄_f` in place of `r_f`, giving `6 ∫_arc G dz̄ = conj {r_f, r_g}`. `Ψ_f = e_w` (the Eichler integral, for `w` even), bounded at `i∞`, and `g → 0`, so the top edge vanishes. Green: `0 = ∫_arc G dz̄ − top(T)`; let `T → ∞`. |
| Reuse | The arc reflection, Green's theorem and the top-edge limit were restated for any boundary form with the right laws (`integral_bottom_eq_of_S`, `six_mul_integral_bottom_of_S`, `green_of_periodic`, `tendsto_topEdge`); Haberland's formula now goes through these. |
| (2) | Haberland with `g = f`; `⟨f, f⟩` is real; conjugate; antisymmetry of the bracket; `i^{w+1}(2i)^{w+1} = (−2)^{w+1} = −2^{w+1}` for `w` even. Positivity of `⟨f, f⟩` for `f ≠ 0` is TauCeti's `CuspForm.peterssonInnerFd_definite`. |
| (3) over `ℂ` | `H¹_par = H^{k−1,0} ⊕ H^{0,k−1}` (`isCompl_hodgeF`), the second the conjugate of the first. Both are isotropic (the second because the pairing is real: `{x̄, ȳ} = conj{x, y}`, from TauCeti's `bilinForm_latticeConj`). If `x = a + c̄` pairs to zero with everything, pair with `ā`: `{a, ā} = 0`, so `a = 0` by (2); pair with `c`: `{c̄, c} = −{c, c̄} = 0`, so `c = 0`. |
| (3) over `ℤ` | The complexification of `w!{·, ·}` is `w!` times the complex pairing (`bilinForm_latticePairing`, TauCeti's `bilinForm_unique`); nondegeneracy descends along `ℤ → ℂ` on a free module (TauCeti's `nondegenerate_of_nondegenerate_baseChange`; `L_w` is free by `free_parabolicLattice`). |
| (4) | Antisymmetry is the weight sign (`k − 1` odd). The pieces: a nonzero vector of a Hodge component lies in `H^{k−1,0}` (`p = k − 1`) or its conjugate does (`p = 0`) (`mem_piece_cases`). Orthogonality of `F^p` and `F^{k−p}` is (1) (or one of them is `0`). Positivity at `p = k − 1` is (2); at `p = 0` it is (2) for the conjugate vector, with `i^{−(k−1)} = −i^{k−1}` and antisymmetry. TauCeti's convention `0 < i^{p−q} Q(x, x̄)` matches with no extra sign. |

**Not proved.**
- Hecke self-adjointness for general `w` (Paşol–Popa Theorem 1). `[S31(b)]`
- That `L_w` is the image of cohomology with integer coefficients. `[S31(b)]`
- The decomposition of `H¹_par` into the planes of the eigenforms as a Hodge-theoretic statement
  (orthogonal for the polarization). `[S31(b)]`
- Haberland's formula and (1) at other levels, or for Eisenstein series (regularised periods).
  `[S34(b)]`

### S35(a). The Eisenstein congruence modulo 5 at level 11 (`ElevenFive/Lattice.lean`, `Theta.lean`, `Congruence.lean`, 19 Nov 2026)

**Result** (standard axioms; Palomar entry `ElevenFive`, Mathlib-only Challenge). For
`f = η(z)²η(11z)² = ∑ a(n)qⁿ`: `a(n) ≡ σ*(n) (mod 5)` for `n ≥ 1`, `σ*(n) = ∑_{d ∣ n, 11 ∤ d} d`
(`newform11_modEq_sigmaStar`, `sigmaStar_eq_sum`), and `a(p) ≡ 1 + p (mod 5)` for primes `p ≠ 11`
(`newform11_prime_modEq`). The level-11 analogue of Ramanujan's 691 (`Workshop/RamanujanCongruences`).

| Statement | Outline |
|---|---|
| The lattice (`lattice11`) | TauCeti's `IntegralLattice.ofGramMatrix` on `ℚ⁴` with `G = (2 1; 1 6) ⊕ (2 1; 1 6)`. Even (diagonal even), positive definite (`2Q = ((2x₀ + x₁)² + 11x₁² + …)/2`), determinant `121` (cofactor expansion), level `∣ 11` (`11·G⁻¹ = (6 −1; −1 2) ⊕ (6 −1; −1 2)`, integral with even diagonal; TauCeti's `level_dvd_iff_gramMatrix`). |
| `θ` on `Γ₀(11)` (`theta11`) | The real model `L11` (TauCeti `realModel`) is even, of rank 4, level `∣ 11`, signed discriminant `121`. Hecke–Schoeneberg (`thetaSeries_slash_of_mem_Gamma0`) on `Γ₀(level) ⊇ Γ₀(11)`; the theta character is trivial for a square discriminant (`thetaCharacter_eq_one_of_isSquare`), and `d` is a unit mod `N` for `(a b; c d) ∈ Γ₀(N)`. Coefficients: representation numbers, `r(0) = 1`. |
| `θ = Ẽ + c f` (`theta11_eq`) | TauCeti's `sub_smul_correctedE2_mem_cuspFormSubmodule_iff`: at prime level, `θ − (r(0)/(1 − 11))·(E₂(z) − 11E₂(11z))` is a cusp form; `S₂(Γ₀(11)) = ℂ f` (`cuspForm_eq_coeff_one_smul`). |
| Coefficients | `E₂(z) − 11E₂(11z) = −10 − 24∑σ*(n)qⁿ` (TauCeti's `qExpansion_coeff_correctedE2`); so `r(n) = (12/5)σ*(n) + c a(n)`, `c = r(1) − 12/5`, i.e. `5r(n) = 12σ*(n) + (5r(1) − 12)a(n)` in `ℤ`, and `5 ∣ 12(σ*(n) − a(n))`. |

**Not proved.** `r(1) = 4` (so `5θ = 5Ẽ + 8f`), not needed `[S35(a)]`; the curve side `5 ∣ #E(F)`
`[S35(b)]`; `a(p) = p + 1 − #E(𝔽_p)` `[S35(d)]`; other prime levels `[not on the roadmap]`.

### S35(b). The point of order 5 on 11a1 (`ElevenFive/Torsion.lean`, 19 Nov 2026)

**Results** (standard axioms). For `E: y² + y = x³ − x² − 10x − 20` (TauCeti's `curve11a2`) over
a field `F` with `11 ≠ 0`: `P = (5, 5)` has order 5 (`addOrderOf_P`); `5 ∣ #E(F)` (`five_dvd_card`);
for `F` finite, TauCeti's `frobeniusTrace ≡ |F| + 1 (mod 5)` (`frobeniusTrace_modEq`); over `𝔽_p`,
`p ≠ 11` prime: `a_p(E) ≡ 1 + p (mod 5)` (`frobeniusTrace_zmod_modEq`).

| Statement | Outline |
|---|---|
| Nonsingularity | Mathlib's `nonsingular_iff'`: the equation, and `y ≠ −y − a₁x − a₃`, i.e. `2y + 1 ≠ 0`; at `(5, 5)`, `(16, −61)` this is `11 ≠ 0`, `−121 ≠ 0`. |
| `2P = (16, −61)` | `Point.add_self_of_Y_ne`; tangent slope `(3·25 − 10 − 10)/11 = 5`; `addX = 25 + 1 − 10 = 16`, `addY = −61`. |
| `2(2P) = −P` | slope `(768 − 32 − 10)/(−121) = −6`; `addX = 5`, `addY = −6 = negY(5, 5)`. |
| `5P = 0`, order 5 | `5P = 2(2P) + P = −P + P`; `addOrderOf_eq_prime`. |
| `5 ∣ #E(F)` | Lagrange (`addOrderOf_dvd_natCard`). |
| Trace | `E` is elliptic (`Δ = −11⁵ ≠ 0`); TauCeti's `frobeniusTrace_eq_card_point`: `a = |F| + 1 − #E(F)`. |

**Not proved.** That `a_p(E)` equals the coefficient `a(p)` of `η(z)²η(11z)²` (modularity of
11a1; Eichler 1954, from memory) `[S35(d)]`; so the form-side and curve-side congruences are
proved separately and are not deduced from each other.

### S31(b), continued. Hecke self-adjointness for the polarization, every even `w` (`Haberland/HeckeSelfAdjoint.lean`, 19 Nov 2026)

**Results** (standard axioms). For `p` prime and `w > 0` even: `⟨Tₚ f, g⟩ = ⟨f, Tₚ g⟩` for the
Petersson product over `𝒟` at level one (`peterssonInner_heckeTCuspLevelOne_prime`), and
**`{Tₚ x, y} = {x, Tₚ y}`** on `H¹_par(SL(2, ℤ), V_w ⊗ ℂ)` (`parabolicPairing_heckeParabolic_prime`):
Paşol–Popa's Theorem 1 at primes, previously only `w = 10` here.

| Statement | Outline |
|---|---|
| Level-one adjointness | TauCeti: `⟪Tₚ f, g⟫ = ⟪f, χ(p)⁻¹ Tₚ g⟫` on `S_k(Γ₁(N), χ)`; at `N = 1`, `χ = 1`; `SL(2, ℤ) ⧸ Γ₁(1)·{±1}` is a point, so the coset pairing is `∫_𝒟` (`peterssonInnerCosets_gamma1_one`); the level-one `Tₚ` is the `Γ₁(1)` one (`heckeTCuspLevelOne_cuspFormGamma1OneEquiv`, `heckeTCompositeGamma0_prime`). |
| The mixed pairing | Haberland with `f`, `g` exchanged, conjugated, and antisymmetry: `{r_f, r̄_g} = −6(2i)^{w+1}⟨g, f⟩` (`bracket_conj_eq`). |
| Self-adjointness | Write `x = [r_a] + conj[r_c]`, `y = [r_b] + conj[r_d]` (`exists_eq_diag_add_conj`). `Tₚ[r_f] = [r_{Tₚf}]`, `Tₚ` commutes with conjugation. The pure terms vanish (isotropy and its conjugate); the mixed terms are `−6(2i)^{w+1}⟨d, Tₚa⟩` against `−6(2i)^{w+1}⟨Tₚd, a⟩`, and `6(2i)^{w+1}⟨Tₚc, b⟩` against `6(2i)^{w+1}⟨c, Tₚb⟩`, equal by level-one adjointness. |

**Not proved.** General `n` (needs `T_{mn} = T_m T_n` for coprime `m`, `n` at level one) `[S31(b)]`; the integral form of the statement on `L_w` (immediate from the complex one by
`latticePairing_cast`, not written) `[S31(b)]`.

### S31(b), continued. The orthogonal decomposition into eigen-planes (`Haberland/EigenDecomposition.lean`, 19 Nov 2026)

**Results** (standard axioms). For `f` in TauCeti's basis of normalized eigenforms of
`S_{w+2}(SL(2, ℤ))` (`levelOneNewformBasis`), with plane `eigenPlane f = ES(ℂf × ℂf)`:
the planes span `H¹_par` (`iSup_eigenPlane_basis`); planes of distinct `f`, `g` are orthogonal
(`parabolicPairing_eigenPlane_basis`); the pairing on each plane is nondegenerate
(`parabolicPairing_eigenPlane_nondegenerate`).

| Statement | Outline |
|---|---|
| Orthogonality | `a{x, y} = {Tₚx, y} = {x, Tₚy} = b{x, y}` for `x`, `y` in planes with `Tₚ`-eigenvalues `a ≠ b`; distinct level-one newforms differ at a prime (TauCeti's `Newform.eq_of_forall_prime_eigenvalue_eq`, as in its `levelOneNewformBasis_mem_of_forall_prime`). |
| Spanning | `u ↦ ES(u, 0)` and `v ↦ ES(0, v)` land in the sum of the planes on the basis vectors (`(1, 0)`, `(0, 1)` in `ℂf × ℂf`), hence everywhere (`Basis.span_eq`). |
| Nondegeneracy on a plane | If `x` pairs to zero with its own plane, it pairs to zero with every plane, hence with everything; global nondegeneracy (`parabolicPairing_separatingLeft`). |

Each plane is a sub-Hodge structure (`isSubstructure_eigenPlane_basis`): the basis eigenforms
have real coefficients, `f^c = f` (`conjForm_levelOneNewformBasis`), by TauCeti's
`Newform.conj_eq_self_of_χ_eq_one` (trivial nebentypus: real good eigenvalues, then strong
multiplicity one), transported through `q`-expansions.

**Not proved.** That the Hodge structure is the direct sum of the planes as TauCeti Hodge
structures (an internal direct sum statement) `[S31(b)]`; the integral version on `L_w` (the
planes are defined over the field of coefficients of `f`, not over `ℤ`) `[S31(b)]`.

### S34(b). The moments of `E_k` at the puncture (`Puncture/EisensteinMoments.lean`, 19 Nov 2026)

**Results** (standard axioms), for `k ≥ 4` even, `E_k` Mathlib's normalised Eisenstein series and
`Λ(f, s)` Mathlib's completed `L`-function (the regularised Mellin transform of `f(it) − a₀`):

* `L_E`: `L(E_k, s) = −(2k/B_k) ζ(s) ζ(s − k + 1)` for `s ∉ {0, 1, k}`;
* `tendsto_mul_Λ_E_zero`: `s Λ(E_k, s) → −1` as `s → 0` (the pole at the puncture, residue `−a₀`);
* `Λ_E_two_mul`: `Λ(E_k, 2m) = (−1)^{m+1} k B_{2m} B_{k−2m} / (2m (k − 2m) B_k)` for `2 ≤ 2m ≤ k − 2`;
* `Λ_E_two_mul_add_one`: `Λ(E_k, 2m + 1) = 0` for `3 ≤ 2m + 1 ≤ k − 3`.

| Statement | Outline |
|---|---|
| Half-plane | Coefficients `−(2k/B_k)σ_{k−1}(n)` (Mathlib's `E_qExpansion_coeff`); TauCeti's `LSeries_qExpansion_coeff_eq`; our `LSeries_sigma` (`Dedekind/ThetaLFunction.lean`). |
| Continuation | `L = Λ · 2/Γ_ℂ` is differentiable off `{0, k}` (`WeakFEPair.differentiableAt_Λ`, `differentiable_Gammaℂ_inv`); `ζ(s)ζ(s − k + 1)` off `{1, k}`; `ℂ ∖ {0, 1, k}` is connected (complement of a countable set, `ℂ` of real rank 2); identity theorem from `s = k + 2`. |
| Residue | `WeakFEPair.Λ_residue_zero` with `f₀ = a₀ = 1`. |
| Even moments | `Λ(f, n + 1) = n!/(2π)^{n+1} L(f, n + 1)` (TauCeti); `ζ(2m) = (−1)^{m+1}2^{2m−1}π^{2m}B_{2m}/(2m)!`, `ζ(2m + 1 − k) = −B_{k−2m}/(k − 2m)` (`k − 1 − 2m` odd); the powers of `π` cancel. Check: `k = 4`, `m = 1` gives `−5/6 = 240 ζ(2) ζ(−1)/(2π)²`. |
| Odd moments | `ζ(2m + 2 − k) = ζ(−2(k/2 − m − 1)) = 0` (trivial zero). |

**Not proved.** The regularised period polynomial of `E_k` as a rational function with the
`X⁻¹`, `X^{k−1}` terms and its period relations (Kohnen–Zagier) `[S34(b)]`; Rankin–Selberg
`[S34(b)]`; the transcendence of the periods of `Δ` `[not on the roadmap]`.

### S34(b), plan. Rankin–Selberg by unfolding (planned 19 Nov 2026; steps 1–6, the identity and the residue done the same day, see below)

Goal: for a level-one cusp form `f = ∑ aₙqⁿ` of weight `k`, and `Re s > 1`,
`∫_𝒟 |f|² yᵏ E(z, s) dμ = (4π)^{−(s+k−1)} Γ(s + k − 1) ∑ |aₙ|² n^{−(s+k−1)}`, with
`E(z, s) = ∑_{Γ∞\PSL(2,ℤ)} Im(γz)^s = E*(z, s)/(2ζ(2s))`; then continuation and the residue
`Res_{s=k} ∑|aₙ|² n^{−s} = (4π)ᵏ/Γ(k) · (3/π) ⟨f, f⟩` (statement from memory, to be checked).

Steps and what exists (scan of 19 Nov 2026: no Rankin–Selberg in TauCeti or Mathlib):
1. `Γ∞ ≤ PSL(2, ℤ)` (the image of `⟨T, −1⟩`); the strip `{0 < Re z < 1}` is a fundamental domain
   for it. To write.
2. TauCeti's `isFundamentalDomain_iUnion_out_inv_smul_fdo Γ∞`: the translates of `𝒟ᵒ` over
   `Γ∞\PSL(2, ℤ)` tile another fundamental domain; Mathlib's
   `IsFundamentalDomain.setIntegral_eq` compares the two integrals of a `Γ∞`-invariant function.
3. Split the union (countable, disjoint), move each piece back to `𝒟ᵒ` (the action preserves the
   measure), exchange sum and integral (absolute convergence for `Re s > 1`, `|f|²yᵏ` bounded).
4. The coset sum is the coprime Eisenstein series: `Im(γz)^s = y^s/|cz + d|^{2s}`;
   `Zeros/CoprimeEisenstein.lean` relates it to `E*(z, s)` of S27.
5. The strip integral: Parseval in `x` for `f(x + iy)` (orthogonality of `e^{2πinx}` on `[0, 1]`),
   then the Mellin integral `∫₀^∞ e^{−4πny} y^{s+k−2} dy = Γ(s + k − 1)(4πn)^{−(s+k−1)}`.
6. Continuation and residue from S27 (`eisensteinCont`, residue `π` of `E*` at `s = 1`).

### S34(b), continued. The Rankin–Selberg identity (`RankinSelberg/`, 19 Nov 2026)

**Result** (standard axioms; `RankinSelberg.rankinSelberg`). For a level-one cusp form
`f = ∑ aₙqⁿ` of weight `k > 0` and real `σ > 1`, `s = σ + k − 1`, `E(z, σ)` the coprime
Eisenstein series of S27:

`∫_{𝒟ᵒ} |f|² yᵏ E(z, σ) dμ = 2 Γ(s) ∑ₙ |aₙ|² (4πn)^{−s}`   (in `ℝ≥0∞`).

| Step | File | Outline |
|---|---|---|
| 1. `Γ∞`, the strip | `Unfolding.lean` | `Γ∞ = ⟨T⟩ ≤ PSL(2, ℤ)`; `{0 ≤ Re z < 1}` is a fundamental domain (`IsFundamentalDomain.mk'`, the unique `n = −⌊Re z⌋`). |
| 2–3. Unfolding | `Unfolding.lean` | TauCeti's coset tiling `⋃ γ⁻¹𝒟ᵒ` is another fundamental domain for `Γ∞`; Mathlib's `setLIntegral_eq` compares the two; split the union (a.e. disjoint, `lintegral_iUnion₀`), move each piece to `𝒟ᵒ` (measure preserving), exchange sum and integral (Tonelli, `lintegral_tsum`). Works for any nonnegative `PSL(2, ℤ)`-invariant `F`. |
| 4. Coset sum | `CosetSum.lean` | `v ↦ γ_v⁻¹Γ∞` from coprime pairs onto `PSL(2, ℤ)/Γ∞` is two-to-one with fibres `{v, −v}` (matrices with `c = 0` are `±Tᵐ`); so `2∑_γ Im(γ⁻¹z)^σ = E(z, σ)`. |
| 5a–b. Horizontal | `StripLIntegral.lean` | `∫₀¹ |f(x + iy)|² dx = ∑ |aₙ|² e^{−4πny}`: Mathlib's `UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp` (Parseval for `q`-expansions, Mathlib PR #43558). Our own Parseval files (`Parseval.lean`, `StripIntegral.lean`, commits 9990f46, bffe946) duplicated it and were deleted the same day. |
| 5c. Strip | `StripLIntegral.lean` | Nonnegative integrals over `D ⊆ ℍ` in coordinates (`dx dy/y²`); the strip is `[0, 1) × (0, ∞)`; Tonelli; the inner integral by 5a–b; the outer by `∫₀^∞ y^{s−1}e^{−ry} dy = r^{−s}Γ(s)`; `a₀ = 0`. |
| 6. Identity | `Identity.lean` | `|f|²yᵏ` is `PSL(2, ℤ)`-invariant (`petersson_slash_SL`); combine. |

**Not proved yet.** The form with `E*(z, σ) = ζ(2σ)E(z, σ)` (immediate); the meromorphic
continuation in `s` `[S34(b)]`. (Finiteness and the residue: done, next section.)

### S34(b), continued. The residue and convergence (`RankinSelberg/EisensteinBound.lean`, `Residue.lean`, 19 Nov 2026)

**Results** (standard axioms). For a level-one cusp form `f = ∑ aₙqⁿ` of weight `k > 0`, with
`D(s) = ∑ |aₙ|² n^{−s}` and `⟨f, f⟩` TauCeti's `peterssonInner k fd f f`:
* `D(s)` converges for every real `s > k` (`summable_norm_sq_mul_rpow_neg`); Hecke's bound alone
  gives only `s > k + 1`;
* `(∫_𝒟 |f|² yᵏ E(z, σ) dμ).toReal = 2Γ(s)(4π)^{−s} D(s)`, `s = σ + k − 1` (`toReal_lintegral_eq`);
* **`(s − k) D(s) → (3/π)(4π)ᵏ/Γ(k) · ⟨f, f⟩` as `s → k⁺`** (`tendsto_residue`). The constant was
  stated from memory in the plan; it is now proved. Numerical check for `Δ`
  (`scripts/numerics/rankin_selberg_residue.py`): `⟨Δ, Δ⟩ = 1.0353620568·10⁻⁶` by quadrature over
  `𝒟`, predicted residue `0.384084`; smoothed sums `∑τ(n)²e^{−n/X}/(Γ(12)X¹²)` give
  `0.38509, 0.38389, 0.38370, 0.38436` for `X = 25, 50, 100, 150`.

| Step | File | Outline |
|---|---|---|
| 1. Termwise bound | `EisensteinBound.lean` | On `𝒟`: `r(z) ≥ r₀ = r(½ + i√3/2)` (`𝒟` lies in Mathlib's `verticalStrip ½ (√3/2)`, `r_lower_bound_on_verticalStrip`); Mathlib's `summand_bound` `|cz + d|^{−2σ} ≤ r^{−2σ}‖(c, d)‖_∞^{−2σ}`, and `‖·‖_∞² ≥ (c² + d²)/2`; so `E*(z, σ) ≤ (2y/r₀²)^σ E*(i, σ)`. No Fourier expansion needed. |
| 2. At `z = i` | `EisensteinBound.lean` | `(σ − 1)E*(i, σ)` extends continuously to `[1, 2]` (value `π` at `1`, S27's `tendsto_eisensteinCont_residue`; holomorphy elsewhere), hence is bounded on `(1, 2]`. |
| 3. Domination | `EisensteinBound.lean` | `E ≤ E*` (`ζ(2σ) ≥ 1`), `E(z, 3) ≥ y³` (the pair `(0, 1)`), `y ≥ √3/2`, `b^σ ≤ 1 + b²` for `σ ≤ 2`: `(σ − 1)E(z, σ) ≤ C·E(z, 3)` on `𝒟`, `σ ∈ (1, 2]`. |
| 4. Pointwise limit | `Residue.lean` | `(σ − 1)E*(z, σ) → π` (S27) and `ζ(2σ) → π²/6` (Mathlib's `riemannZeta_two`, continuity of `ζ` at 2), so `(σ − 1)E(z, σ) → 6/π`. |
| 5. Finite dominant | `Residue.lean` | The identity at `σ = 3` and Mathlib's Hecke bound `aₙ = O(n^{k/2})` (`CuspFormClass.qExpansion_isBigO`): `∫_𝒟 |f|²yᵏE(z, 3) dμ < ∞`. |
| 6. Limit of integrals | `Residue.lean` | Dominated convergence in `ℝ≥0∞` (`tendsto_lintegral_filter_of_dominated_convergence`, filter `𝓝[>] 1`): `(σ − 1)∫_𝒟 |f|²yᵏE(z, σ) → (6/π)∫_𝒟 |f|²yᵏ`. |
| 7. Real form | `Residue.lean` | `∫_𝒟 |f|²yᵏ < ∞` (TauCeti's `integrableOn_petersson_fd_left`) and equals `⟨f, f⟩` (`fd =ᵃᵉ fdo`); divide by `2Γ(s)(4π)^{−s} → 2Γ(k)(4π)^{−k}`; substitute `σ = s − k + 1`. |
| 8. Convergence for `s > k` | `Residue.lean` | For `σ ∈ (1, 2]`, `E(z, σ) ≤ C/(σ − 1)·E(z, 3)` on `𝒟`, so the integral is finite; the identity makes `∑ ofReal(|aₙ|²n^{−s})` finite. |

**Not proved yet.** The continuation of `D(s)` past `Re s = k` `[S34(b)]` (plan below); complex
`s` in the identity `[S34(b)]`; the consequence `∑_{n≤X}|aₙ|² ~ (R/k)Xᵏ` (a Tauberian theorem) `[S34(b)]`.

### S34(b), continued. The continuation of the Rankin–Selberg series through theta (`RankinSelberg/Continuation.lean`, 19 Nov 2026; done the same day)

Route (no Bessel functions; the same `WeakFEPair` machinery as S27(a)). With `w(z) = |f(z)|²yᵏ`,
`P = ∫_𝒟 w dμ = ⟨f, f⟩` and `Θ_z` the theta function of S27:
1. **Moments**: `∫_𝒟 w y^σ dμ ≤ ∫_𝒟 w E(z, σ) dμ < ∞` for `σ > 1` (`y^σ ≤ E(z, σ)`, the pair
   `(0, 1)`; finiteness from `Residue.lean`). No exponential decay of `f` needed.
2. **Theta bound on `𝒟`**: `Θ_z(t) − 1 ≤ e^{−π r(z)²(t−1)/y}(Θ_z(1) − 1)` (S27), `r(z) ≥ r₀`,
   `Θ_z(1) − 1 ≤ (2/π²)E*(z, 2) ≤ A y²` (`EisensteinBound.lean`): `Θ_z(t) − 1 ≤ A y² e^{−c(t−1)/y}`.
3. **`Φ(t) = ∫_𝒟 w (Θ_z(t) − 1) dμ`**: integrable in `z` (step 2 for `t ≥ 1`, `Θ_z(t) = Θ_z(1/t)/t`
   otherwise); `Φ(1/t) = tΦ(t) + (t − 1)P` from `Θ_z(1/t) = tΘ_z(t)`; antitone, hence locally
   integrable; `Φ(t) = O(t^{−n})` for every `n` (`e^{−u} ≤ n!/uⁿ` and step 1).
4. **The pair** `(Φ + P, Φ + P)`, weight 1, root number 1, constant terms `P`: Mathlib gives
   `Λ_RS` meromorphic, `Λ_RS(1 − s) = Λ_RS(s)`, `Λ_RS + P/s + P/(1 − s)` entire.
5. **Mellin transform** for real `σ > 1` (Tonelli in `ℝ≥0∞`; S27's term-by-term Gamma integral):
   `Λ_RS(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2Γ(s)(4π)^{−s} D(s)`, `s = σ + k − 1`.
Check against `tendsto_residue`: `(σ − 1)Λ_RS(σ) → P` gives `(σ − 1)D → 6P/(2πΓ(k)(4π)^{−k})`,
the same constant.

**Results** (standard axioms). `rsFEPair` (the pair), `rsΛ` (`Λ_RS`), `rsΛ₀` (entire):
`rsΛ_one_sub` (`Λ_RS(1 − s) = Λ_RS(s)` for all `s`), `differentiable_rsΛ₀`,
`differentiableAt_rsΛ` (`s ≠ 0, 1`), `rsΛ_eq_sub` (`Λ_RS = Λ₀ − P/s − P/(1 − s)`),
`tendsto_rsΛ_residue_one` (residue `P = ⟨f, f⟩` at `s = 1`, `rsNorm_eq`), `tendsto_rsΛ_residue_zero`
(residue `−P` at `0`), and `rsΛ_ofReal`: for real `σ > 1`,
`Λ_RS(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2Γ(s)(4π)^{−s} ∑|aₙ|²n^{−s}`, `s = σ + k − 1`.
So `∑|aₙ|²n^{−s} = Λ_RS(s − k + 1)/(π^{−w}Γ(w)ζ(2w) · 2Γ(s)(4π)^{−s})`, `w = s − k + 1`, continues
meromorphically to `ℂ` (poles possible at the zeros of `ζ(2w)` as well; the usual normalisation
`ζ(2s − 2k + 2)∑|aₙ|²n^{−s}` removes them).

Lean notes: the moments came for free from the identity (`y^σ ≤ E(z, σ)`), so no exponential
decay of `f` was needed; local integrability of `Φ + P` from monotonicity
(`AntitoneOn.integrableOn_isCompact`); measurability of `(t, z) ↦ Θ_z(t)` from Mathlib's
`Measurable.tsum`; the Mellin integral of `Φ` by Tonelli in `ℝ≥0∞` and S27's term-by-term Gamma
integral redone in `ℝ≥0∞` (`lintegral_rpow_mul_epsteinTheta`).

**Complex `s` done 19 Nov 2026** (`RankinSelberg/LFunction.lean`; standard axioms): with
`D = LSeries (n ↦ |aₙ|²)` (Mathlib), `abscissaOfAbsConv ≤ k`, and `rsΛ_eq`:
`Λ_RS(s) = π^{−s}Γ(s)ζ(2s) · 2Γ(s + k − 1)(4π)^{−(s+k−1)} D(s + k − 1)` for all `Re s > 1`, by the
identity theorem (`eqOn_of_preconnected_of_frequently_eq`) from the real points.

**Two forms done 19 Nov 2026** (`RankinSelberg/TwoForms.lean`; standard axioms), by
**polarization** rather than by redoing the unfolding: `4ab̄ = ∑ⱼ iʲ|a + iʲb|²`
(`mul_conj_eq_polarization`) and the coefficients of `f + iʲg` are `aₙ + iʲbₙ` (Mathlib's
`qExpansion_add`, `qExpansion_smul`). `Λ_RS(f, g) = ¼∑ⱼ iʲΛ_RS(f + iʲg)`: functional equation,
holomorphic off `0, 1`, `= Λ₀ − ⟨g, f⟩/s − ⟨g, f⟩/(1 − s)` with `Λ₀` entire (TauCeti's
sesquilinearity of `peterssonInnerFd`: `∑ⱼ iʲ⟨f + iʲg, f + iʲg⟩ = 4⟨g, f⟩`), residue `⟨g, f⟩` at
`1`, and for `Re s > 1` the same formula with `∑ aₙb̄ₙn^{−s}`. **Distinct level-one eigenforms
are orthogonal** (`peterssonInnerFd_levelOneNewformBasis_of_ne`: `Tₚ` self-adjoint, eigenvalues
real by `conj_eq_self_of_χ_eq_one`, different at some prime by strong multiplicity one), so
**`Λ_RS(f, g)` is entire for distinct eigenforms** (`differentiable_rsΛ₂_of_ne`).

### S34(b), continued. The symmetric square (`RankinSelberg/SymSquare.lean`, 19 Nov 2026)

**Results** (standard axioms). For a normalised level-one eigenform `f = ∑ aₙqⁿ` (TauCeti's
`Newform 1 k`, `levelOneNewformBasis`), `q = p^{k−1}`:
* `powerSeries_sq_of_recurrence` (pure algebra, any commutative ring): if `c₀ = 1`, `c₁ = a`,
  `c_{r+2} = a c_{r+1} − q c_r`, then `(1 − (a² − 2q)X + q²X²)(1 − qX)∑c_r²X^r = 1 + qX`. Proof:
  coefficients `0, 1, 2` by hand, then for `r ≥ 3` substitute the recursion twice and `ring` (the
  three-term recursion of `c_r²` is Cayley–Hamilton for the action on `(c_r², c_r c_{r−1}, c_{r−1}²)`).
* `isMultiplicative_eigenAF`, `eigenAF_prime_pow_add_two`: TauCeti's
  `EigenformAwayFromLevel.qExpansion_coeff_mul` and `qExpansion_coeff_prime_pow_add_two` at level 1
  (`χ` trivial).
* `symSq := (aₙ²) * (μ(n)n^{k−1}) * (m² ↦ m^{2k−2})`, i.e. `L(Sym² f, s) = ζ(2s−2k+2)D(s)/ζ(s−k+1)`;
  `bellSeries_symSq`: its Bell series times `(1 − (a_p² − 2q)X + q²X²)(1 − qX)` is `1`;
  `bellSeries_symSq_satake`: `= 1/((1 − α²X)(1 − αβX)(1 − β²X))` for `α + β = a_p`, `αβ = q` (Shimura's
  Euler factor). Uses S25's Bell-series ring homomorphism (`Dedekind/BellHom.lean`) and the
  `sqLift`/`powC` toolkit of `Dedekind/Ramanujan.lean`, unchanged.
* `LSeries_symSq_mul_riemannZeta`: `L(Sym² f, s)ζ(s − k + 1) = ζ(2s − 2k + 2)∑aₙ²n^{−s}` for
  `Re s > k` (aₙ real: `conj_coeff_newform`).
* **`tendsto_LSeries_symSq`: `L(Sym² f, s) → (π/2)(4π)ᵏ/Γ(k) · ⟨f, f⟩` as `s → k⁺`**, i.e.
  `L(Sym² f, k) = 2^{2k−1}π^{k+1}/(k−1)! · ⟨f, f⟩` (the classical formula, cited from memory, Zagier
  1977; not checked against the paper). From the residue: `(π²/6)·(3/π) = π/2`.
Numerical checks (`scripts/numerics/sym_square_delta.py`): for `Δ`, `Sym(p) = τ(p)² − p¹¹ = τ(p²)`
for `p ≤ 13`, multiplicativity, the Euler factor at 2 to order 8; and
`L(Sym²Δ, 12) = (π/2)(4π)¹²/11! · ⟨Δ, Δ⟩ = 0.631793`.

**Not proved yet.** Shimura's theorem that `L(Sym² f, s)` is entire (needs the half-integral
weight theta function; far) `[S34(b)]`; the general level, where the bad Euler factors differ
`[S34(b)]`.

### S34(b), continued. `L(Sym² f, k)` through the periods (`RankinSelberg/SymSquarePeriods.lean`, 19 Nov 2026)

**Results** (standard axioms).
* `tendsto_LSeries_symSq_bracket`: `L(Sym² f, k) = 2^{w+1}π^{w+3}/(3 (w+1)!) · i^{w+1}{r_f, r̄_f}`,
  `k = w + 2` (the special value and Haberland's `i^{w+1}{r_f, r̄_f} = 6·2^{w+1}⟨f, f⟩`).
* `peterssonInner_discriminant`: **`⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)`**. Proof:
  `r_Δ = αE + aP⁺ + bD` (S31(b) coordinates; `D = 43545600 P⁻`), `a = −45iΛ(Δ, 3)` and
  `4·43545600·b = 10Λ(Δ, 2)` read off the coefficients of `X⁸Y²`, `X⁹Y`; `r̄_Δ = −r_Δ∣ε`,
  `ε = diag(−1, 1)` (`binaryConj_periodPolynomial`, `Δ^c = Δ`) fixes `E`, `P⁺` and negates `D`, so
  `{r_Δ, r̄_Δ} = −2ab{D, P⁺} = 1350iΛ(Δ, 2)Λ(Δ, 3)` (`{P⁺, D} = −261273600`, `{E, ·} = 0`). This avoids
  proving that `Λ(Δ, s)` is real.
* `tendsto_LSeries_symSq_discriminant`, `symSq_discriminant_value_eq`:
  **`L(Sym²Δ, 12) = π⁸ L(Δ, 2) L(Δ, 3)/693 = (4π²/33) L(Δ, 5) L(Δ, 6)`** (with the period relations
  `L(Δ, 6) = (π⁴/18)L(Δ, 2)`, `L(Δ, 5) = (3π²/14)L(Δ, 3)` of S31(b)).
Numerics (`scripts/numerics/sym_square_periods.py`, mpmath, 30 digits): all three agree to 28
digits; `L(Δ, 5) = 0.6667091884`, `L(Δ, 6) = 0.7921228386`, `L(Sym²Δ, 12) = 0.6317929457`.
The general rationality statement `L(Sym² f, k) ∈ π^{k+1}ω₊ω₋ℚ(f)` (Sturm, Zagier; from memory)
needs Manin's rationality of the periods for every `f`, which we have only for `Δ` `[S34(b)]`.

### S34(b), plan. Rankin–Selberg at level 11 (planned 19 Nov 2026)

Route: reuse the level-one theta continuation with any `SL(2, ℤ)`-invariant kernel `F` in place of
`|f|²yᵏ`, and feed it the trace of `|f|²y²` over the twelve cosets of `Γ₀(11)`. No fundamental
domain for `Γ₀(11)` is needed beyond TauCeti's coset form of the Petersson product.
1. `RankinSelberg/Kernel.lean` (generic): for continuous `F ≥ 0` with `∫_𝒟 F y^σ dμ < ∞` for
   `σ > 2`: `Φ_F(t) = ∫_𝒟 F(Θ_z(t) − 1)`, the `WeakFEPair`, `Λ_F(1 − s) = Λ_F(s)`, poles at `0, 1`
   with residues `∓∫_𝒟 F`, and `Λ_F(σ) = π^{−σ}Γ(σ)ζ(2σ)∫_𝒟 F·E(z, σ)` for `σ > 1`.
   `Continuation.lean` becomes the instance `F = |f|²yᵏ`.
2. `RankinSelberg/Trace.lean` (any finite-index `Γ ≤ SL(2, ℤ)`):
   `G_f(z) = ∑_{q ∈ SL₂(ℤ)/Γ·{±I}} |(f∣q⁻¹)(z)|²yᵏ` is continuous and `SL(2, ℤ)`-invariant, and
   `∫_𝒟 G_f = ⟨f, f⟩_Γ` (TauCeti's `peterssonInnerCosets`).
3. Level 11: coset representatives `1`, `T^{−j}S` (`j < 11`); the Fricke relation
   `f∣S = −(1/11) f(z/11)` for `f = η(z)²η(11z)²` (from `η(−1/z)² = −iz η(z)²`); so
   `G(z) = y²(|f(z)|² + (1/121)∑_{j<11}|f((z + j)/11)|²)`.
4. The strip: `∫_{strip} G y^σ dμ = (1 + 11^σ)Γ(σ + 1)∑ aₙ²(4πn)^{−σ−1}` (Parseval at heights `y` and
   `y/11`; the eleven translates tile `[0, 1]`).
5. Hence `Λ₁₁(σ) = π^{−σ}Γ(σ)ζ(2σ)·2(1 + 11^σ)Γ(σ + 1)(4π)^{−σ−1}D(σ + 1)`, `D(s) = ∑aₙ²n^{−s}`:
   continuation, `Λ₁₁(1 − s) = Λ₁₁(s)`, and **`Res_{s=2} D(s) = 4π⟨f, f⟩_{Γ₀(11)}`**
   (in general `3(4π)ᵏ/(π(N + 1)Γ(k))⟨f, f⟩_{Γ₀(N)}` for prime `N`).
Numerics (`scripts/numerics/level11_petersson.py`): the Fricke relation and the invariance of `G` to
30 digits; `⟨f, f⟩_{Γ₀(11)} = 0.0469001478735` (quadrature over `𝒟`); smoothed sums
`∑aₙ²e^{−n/X}/X² = 0.59288, 0.59078, 0.58906` for `X = 150, 300, 600` against `4π⟨f, f⟩ = 0.58936`;
and **`4π²⟨f, f⟩ = 1.851543623455959` = the area of the period lattice of 11a1**
(`Ω·Im ω₂ = 1.26920930427955 × 1.45881661693850`), to 16 digits: the Petersson norm is the area of
the torus `X₀(11)`, as Zagier's degree formula `deg φ = 4π²⟨f, f⟩/vol(E)` predicts for the
degree-one parametrisation `X₀(11) → 11a1` (from memory). That area statement needs the
Abel–Jacobi map and is not planned `[S34(b)]`.

### S34(b), continued. Rankin–Selberg at level 11 (`RankinSelberg/Kernel.lean`, `Trace.lean`, `Level11.lean`, 19 Nov 2026)

**Results** (standard axioms).
* `Kernel.lean`: the theta continuation of S34(b) for any continuous `F ≥ 0` on `ℍ` with
  `∫_𝒟 F y^σ dμ < ∞` for `σ > 2` (`IsKernel`): `Φ_F(1/t) = tΦ_F(t) + (t − 1)∫_𝒟 F`,
  `kernelΛ` meromorphic with `Λ_F(1 − s) = Λ_F(s)`, residues `∓∫_𝒟 F` at `0, 1`, and
  `Λ_F(σ) = π^{−σ}Γ(σ)ζ(2σ)∫_𝒟 F E(z, σ)` for `σ > 1` (so that integral is finite).
  `Continuation.lean` is now the instance `F = |f|²yᵏ` (same theorem names downstream).
* `Trace.lean` (any finite-index `Γ ≤ SL(2, ℤ)`): `traceWeight f = ∑_{q} |(f ∣ q⁻¹)|²yᵏ` over
  `SL₂(ℤ)/Γ·{±I}` is continuous, `SL(2, ℤ)`-invariant (`traceWeight_smul`), computed by any set of
  coset representatives (`traceWeight_eq_sum`), with `∫_𝒟 traceWeight f = ⟨f, f⟩_Γ`
  (`integral_traceWeight`, TauCeti's `peterssonInnerCosets`), and it unfolds:
  `∫_𝒟 G E(z, σ) = 2∫_{strip} G y^σ`.
* `Level11.lean`: representatives `1`, `T^{−j}S`; the Fricke relation `f(−1/w) = −(w²/11)f(w/11)`
  for `f = η(z)²η(11z)²` (from `η(−1/u)² = −iuη(u)²`); `G = y²(|f|² + (1/121)∑_j|f((z + j)/11)|²)`;
  the maps `z ↦ (z + j)/11` are hyperbolic isometries (elements of `GL(2, ℝ)`) carrying the strip
  onto the eleven substrips `{j/11 ≤ Re w < (j + 1)/11}`, so the second term is `11^σ` times the
  first (no Parseval at the second cusp); `rankinSelberg_eleven`; `isKernel_eta11` (Hecke's bound
  `aₙ = O(n)`); `rsΛ11` with `rsΛ11_one_sub`, `tendsto_rsΛ11_residue_one` (residue
  `⟨f, f⟩_{Γ₀(11)}`), `rsΛ11_ofReal`; `summable_a11_rpow_neg` (`∑aₙ²n^{−s}` converges for `s > 2`,
  from the finiteness of the kernel integral); **`tendsto_residue_eleven`:
  `(s − 2)∑aₙ²n^{−s} → 4π⟨f, f⟩_{Γ₀(11)}`** (`c(1) = (π/6)·24·(4π)^{−2} = 1/(4π)`).
Numerically `4π⟨f, f⟩ = 0.589365 = Area(11a1)/π`. Not done: the complex-`s` identification (as in
`LFunction.lean`, routine); the symmetric square at level 11 (Euler factor `1/(1 − 11^{−s})` at the
bad prime, since `a(11^r) = 1`); the area statement `4π²⟨f, f⟩ = vol(E)` (Abel–Jacobi)
`[S34(b)]`.

### S34(b), continued. The symmetric square at level 11 (`RankinSelberg/SymSquare11.lean`, 19 Nov 2026)

**Results** (standard axioms). For `f = η(z)²η(11z)²` and `χ₀` the trivial character mod 11:
* `newform11_eleven`: `a₁₁ = 1` (the `q¹⁰` coefficient of `∏(1 − qⁿ)²`, from `q⁵·q⁵`; pentagonal
  numbers up to 11 by bounding `k`), so `a(11ʳ) = 1`.
* `symSq11 = (n ↦ aₙ²) * (n ↦ χ₀(n)μ(n)n) * sqLift(m ↦ χ₀(m)m²)`, i.e.
  `L(Sym² f, s) = D(s) L(χ₀, 2s − 2)/L(χ₀, s − 1)`; Euler factors: `bellSeries_symSq11`
  (`p ≠ 11`): `1/((1 − (a_p² − 2p)X + p²X²)(1 − pX))` `= 1/((1 − α²X)(1 − αβX)(1 − β²X))`;
  `bellSeries_symSq11_eleven`: `1/(1 − X)` at `p = 11`.
* `LSeries_symSq11_mul`: `L(Sym² f, s) L(χ₀, s − 1) = L(χ₀, 2s − 2) D(s)` for `Re s > 2` (Mathlib's
  `LSeries.mul_mu_eq_one`, `LFunctionTrivChar`).
* **`tendsto_LSeries_symSq11`: `L(Sym² f, s) → 8π³⟨f, f⟩_{Γ₀(11)}/11` as `s → 2⁺`**: `(s − 2)D(s) → 4π⟨f, f⟩`,
  `L(χ₀, 2) = (1 − 1/121)π²/6`, `(s − 2)L(χ₀, s − 1) → 1 − 1/11` (Mathlib's
  `LFunctionTrivChar_residue_one`). In general (same proof) `L(Sym² f, k) = (π/2)(4π)ᵏ/(NΓ(k))·⟨f, f⟩_{Γ₀(N)}`
  for prime `N` and `a_N² = 1` — the level-one formula divided by `N`.
Numerics (`scripts/numerics/level11_symsquare.py`, numpy venv): partial Euler products at `s = 2` with
the factor `1/(1 − 11^{−s})` give `1.059454, 1.057451, 1.057619, 1.057658` to `10⁴, 10⁵, 10⁶, 2·10⁶`,
against `8π³⟨f, f⟩/11 = 1.0575992` (ratio `1.00002` at `10⁶`); the naive factor `(1 + 11X)/(1 − X)` would
give `1.1537`. With the lattice area: `L(Sym² E, 2) = 2π·vol(E)/11`. Sources: the degree formula
`L(Sym²E, 2)/(πiΩ) = deg φ/(N c²)·∏_{p²|N} U_p(2)` (Shimura, reformulated by Flach; Watkins, *Exp.
Math.* 11 (2002); quoted in arXiv 2308.13708; Watkins' paper itself was not read) with
`Ω` the complex volume (`πiΩ = 2π vol` if `Ω = ∫ω∧ω̄`) gives `deg φ = 1` for 11a, consistent; the
normalisation of `Ω` there is not checked `[S34(b)]`.
**Correction (19 Nov 2026).** It had been suggested that Hida's theorem would connect `L(Sym² f, 2)` to the
mod-5 Eisenstein congruence of ElevenFive. That is wrong as stated: Hida's congruence primes (Hida
1981, Ribet 1983; search of 19 Nov) are congruences between *cusp forms*, detected by the adjoint
value `L(1, Ad f) ~ L(Sym² f, k)`. `S₂(Γ₀(11))` is one-dimensional, so 11a has no cusp-form
congruences (congruence number 1, matching `deg φ = 1`). The mod-5 congruence is with the Eisenstein
series; it belongs to `L(f, 1)/Ω⁺ = 1/5` and the torsion point (Mazur's Eisenstein ideal), not to the
symmetric square.

### S35, continued. Manin's argument at level 11: the 5 in `L(f, 1)` (`Manin/Level11.lean`, 20 Nov 2026)

**Results** (standard axioms). `f = η(z)²η(11z)²`, `∫_α^β` = TauCeti's `cuspIntegral` of `f(z) dz`
between cusps (additivity, substitution `z ↦ gz` for rational `g` of positive determinant, and
`∫₀^{i∞} f = L(f, 1)/(−2πi)` are all TauCeti's).
* `newform11_hecke`: `a(pj) + p·a(j/p) = a(p)a(j)` for prime `p ≠ 11` (from `newform11_mul`).
* `slash_diagRep_add_heckeSlashUpperTri`: `f ∣ diag(p, 1) + ∑_{b<p} f ∣ (1 b; 0 p) = a(p) f` as
  functions on `ℍ` (TauCeti's `hasSum_slash_natDiagGL_d_one`, `hasSum_qExpansion_heckeSlashUpperTri`,
  uniqueness of sums).
* **`manin_relation`: `(1 + p − a(p)) ∫₀^{i∞} f = ∑_{b<p} ∫₀^{b/p} f`** (integrate the previous line
  from `0` to `i∞`; `diag(p, 1)` fixes `0, ∞`; `(1 b; 0 p)` sends `0 ↦ b/p`, `∞ ↦ ∞`; then
  `∫_{b/p}^{i∞} = ∫₀^{i∞} − ∫₀^{b/p}`).
* `period11 γ = ∫_{i∞}^{γ i∞} f`; `cuspIntegral_smul_self`: `∫_α^{γα} f = period11 γ` for every cusp
  `α` (`γ ∈ Γ₀(11)`); `period11_mul`: a homomorphism; `periodLattice11`: its image, a subgroup of `ℂ`.
* `cuspIntegral_zero_div_mem`: `b/p = γ0` with `γ = (u b; −11w p)`, `up + 11wb = 1`, so
  `∫₀^{b/p} f ∈ Λ_f`. **`manin_mem_periodLattice11`: `(1 + p − a(p))·∫₀^{i∞} f ∈ Λ_f` for all primes
  `p ≠ 11`.**
* **`five_mul_cuspIntegral`: `5 ∫₀^{i∞} f = period11 γ₀`, `γ₀ = (6 1; 11 2)`; `five_mul_L_eq`:
  `5 L(f, 1) = −2πi · period11 γ₀`** (`p = 2`, `a(2) = −2`).
Numerics (`scripts/numerics/level11_manin.py`, mpmath, 30 digits): `L(f, 1) = 0.2538418608559106843`,
`∫₀^{i∞} f = 0.0404001869188633 i`, `period(γ₀) = 0.2020009345943164 i` at two base points `= 5∫₀^{i∞} f`;
the relation checked also at `p = 3, 5, 7` (truncation error `~10⁻⁹`). `2π · 0.20200093459 = 1.26920930428`,
the LMFDB real period of 11a1 (searched 20 Nov), so `5 L(f, 1) = Ω` numerically.
Geometric reading: `z ↦ ∫_{i∞}^z f` maps `X₀(11)` to `ℂ/Λ_f`, `∞ ↦ 0`, `0 ↦ −∫₀^{i∞} f`; the cusp
`0` lands on a point of order dividing 5, and `1 + p − a(p) = #E(𝔽_p)` kills it for every good `p`
(ElevenFive: 5 divides every one of these; `p = 2` gives exactly 5).
**Not proved** `[S35(f)]`: `∫₀^{i∞} f ∉ Λ_f` (order exactly 5; needs Abel–Jacobi for the genus-1
curve, or generators of `Γ₀(11)` with certified period numerics); `Λ_f` a lattice with
`ℂ/Λ_f ≅ X₀(11) ≅ E` (Manin constant 1), turning this into `L(E, 1)/Ω_E = 1/5`. 
**Added the same day:** `eta_I_mul_re` (`η(iy)` real: conjugation commutes with the convergent
product, Mathlib's `Multipliable.map_tprod`), `resToImagAxis_eta11Form_pos` (`f(iy) > 0`),
**`L_one_eq_two_pi_integral`: `L(f, 1) = 2π∫₀^∞ f(iy) dy`, `L_one_pos`: this is `> 0`**, and
`period11_gamma0Eleven_ne_zero`. (Nonvanishing of `L(E, 1)` is the rank-0 side of BSD for 11a; the
positivity argument works for any eta quotient that is positive on the imaginary axis.)

### S35, continued. The cusp `0` has order exactly 5; the period group (`Manin/Level11Order.lean`, 20 Nov 2026)

At the author's direction (20 Nov 2026) the work continued with items (1) and (2) and the roadmap; (1) was the order.

**Results** (standard axioms). `I₀ = ∫₀^{i∞} f`, `κ = Im I₀ = L(f, 1)/(2π) > 0` (`κ_pos`), `Re I₀ = 0`.
* Manin symbols: `sym g = ∫_{g0}^{g∞} f` for `g ∈ SL(2, ℤ)`; `x j = sym (0 −1; 1 j)`, the row
  `(1 : j)`. `sym_eq_of_dvd_sub`: `sym g = x j` when `c j ≡ d (mod 11)` (coset `Γ₀(11) g`);
  `exists_sym_eq_x`: every `g` with `11 ∤ c` has `sym g = x j`, `j = d c⁻¹ mod 11`.
* Relations: `x_two_term` (`x j' = −x j` for `j j' ≡ −1`, reversed path); `sym_three_term`,
  `x_three_term` (triangle `{g0, g∞, g1}`, additivity); `x_six` (`x 6 = ∫₀^{1/2} f = 5I₀`, Manin
  at `p = 2`); **`conj_sym`: `conj (sym g) = −sym (ε g ε)`, `ε = diag(−1, 1)`** (`η(−z̄) = conj η(z)`,
  `eta_neg_conj`; on the imaginary axis the reflected integrand is the conjugate, then
  Mathlib's `integral_conj`). This is complex conjugation acting on paths, the real structure.
* **`x_values`**: `x0 = −I₀`, `x1 = x10 = 0`, `x5 = x6 = 5I₀`, `x2 = x9 = −5I₀`, and with `w = x3`:
  `x7 = −w`, `x4 = 5I₀ + w`, `x8 = −5I₀ − w`, `conj w = 5I₀ + w`. Solving uses the two-term
  pairs `(1,10), (2,5), (3,7), (4,8), (6,9)`, the triangles at `j = 0, 1, 2` and the reflection at
  `j = 3`. Hence `Im w = −5κ/2` and `Im x_j ∈ (5κ/2)ℤ` for `1 ≤ j ≤ 10` (`im_x_mem`).
* **`manin_trick`** (general): if `sym g − (t c − t d) ∈ H` for all `g` and `t 0 = 0`, then
  `∫_{i∞}^{g∞} f − t c ∈ H` for all `g`. Induction on `|c|`: `g (1 k; 0 1)` has row
  `(c, d mod c)`, the same `g∞`, and `g (1 k; 0 1) S` has row `(d mod c, −c)`.
  With `H = {z : Im z ∈ (5κ/2)ℤ}`, `t c = iτ(c)`, `τ(c) = 0` if `11 ∣ c`, `−κ` otherwise:
  `im_cuspIntegral_infty_mem`; for `γ ∈ Γ₀(11)`: `im_mem_of_mem_periodLattice11`.
* **`int_mul_mem_periodLattice11_iff`: `k I₀ ∈ Λ_f ⟺ 5 ∣ k`.
  `addOrderOf_cuspIntegral_zero_infty`: the order of `I₀` in `ℂ/Λ_f` is 5.
  `five_dvd_one_add_sub`: `5 ∣ 1 + p − a(p)` for every prime `p ≠ 11`**, a second proof of the
  ElevenFive congruence, from `a(2) = −2`, the Hecke recursion and the geometry.
* **`cuspIntegral_mem_relPeriods`: every `∫_α^β f` between cusps lies in `ℤI₀ + ℤw`**
  (`manin_trick` with `t = 0`), and **`periodLattice11_eq`: `Λ_f = ℤ·5I₀ + ℤ·w`**, with `5I₀` the
  period of `(6 1; 11 2)` and `w = −`(period of `(4 −1; −11 3)`) (`x_three_mem`).
Numerics (`scripts/numerics/level11_symbols.py`): the twelve values match `x_values`;
`w = 0.2321778756503574855 − 0.1010004672971581980 i`, `5I₀ = 0.2020009345943163960 i`.
Correction to `[S35(f)]` above: order exactly 5 needed neither Abel–Jacobi nor certified numerics;
the reflection fixes the imaginary parts of all symbols exactly.
**Not proved** `[S35(g)]`: `Λ_f` is a lattice (`Re w ≠ 0`; numerically `0.2322`): by the Riemann
bilinear relation (`Im(conj(5I₀)·w) = −5κ Re w`, to be compared with the Petersson norm) or by
certified numerics; `ℂ/Λ_f ≅ X₀(11) ≅ E` and Manin constant 1.

### S35, continued. Twisted central values: Birch–Manin (`Manin/Level11Twist.lean`, 20 Nov 2026)

**Results** (standard axioms). `χ`, `ψ` Dirichlet characters mod `m`, `g(ψ) = gaussSum ψ stdAddChar`.
* `twist11 χ = ∑ χ(n) a(n) qⁿ`; `twistL χ = −2πi ∫₀^{i∞} twist11 χ`.
* `slash_transGL`: `(F ∣[2] (1 r; 0 1))(τ) = F(τ + r)`; `qParam_vadd_pow`.
* **`gaussSum_mul_twist11` (Birch): `g(ψ) f_{ψ⁻¹}(z) = ∑_a ψ(a) f(z + a/m)`** for primitive `ψ`
  (Mathlib `gaussSum_mulShift_of_isPrimitive`; `g ≠ 0` from `norm_gaussSum_stdAddChar`, `|g| = √m`).
* **`gaussSum_mul_twistL_eq`: `g(ψ) L(f ⊗ ψ⁻¹, 1) = 2πi ∑_a ψ(a) ∫₀^{a/m} f`** for primitive
  `ψ ≠ 1` (`∑ ψ(a) = 0` removes the `I₀` terms).
* `cuspIntegral_zero_div_mem'`: `gcd(m, 11b) = 1 ⇒ ∫₀^{b/m} f ∈ Λ_f`.
  **`exists_gaussSum_mul_twistL`: `g(ψ) L(f ⊗ ψ⁻¹, 1) ∈ 2πi·ℤ[ψ]Λ_f`; `gaussSum_mul_twistL_mem`:
  `∈ 2πiΛ_f` for real `ψ`** (`gcd(m, 11) = 1`).
* **`twistForm χ`** = TauCeti's `CuspForm.twist` of `f|Γ₁(11)` (level `Γ₁(11m²)`);
  `coe_twistForm`: its function is `twist11 χ`; **`twistL_eq_L`: `twistL χ` = Mathlib's
  `L(twistForm χ, 1)`**; `hasSum_L_twistForm`: `L(f ⊗ χ, s) = ∑ χ(n)a(n)n^{−s}` for `Re s > 2`.
Numerics (`scripts/numerics/level11_twists.py`): the formula for the 22 quadratic characters of
conductor `≤ 41` prime to 11, to `10⁻²³`; even twists with `L ≠ 0` (`d = 5, 12, 37`):
`∑ ψ(a)∫₀^{a/m} f = −5·5I₀`, `L(f⊗χ_d, 1)√d/Ω = 5`; odd (`d = −3, −4, −15, −20, −23, −31`):
`∑ = 5I₀ + 2w` (real); `χ(−11) = −1` gives `0` on both sides (root number `w(f)χ(−11)`, from
memory, confirmed by the period side).
Source note: TauCeti's `Twist/Basic.lean` (twist as a cusp form; translate formula with the DFT
`𝓕χ`) was missed by the first scan (truncated grep output) and found afterwards; `twist11` and
`gaussSum_mul_twist11` stay as the Gauss-sum form and are tied to it by `coe_twistForm`.
**Not proved** `[S35(h)]` (parity refinements: done as S35(j) below, in the stronger integral form): parity refinements (`L(f⊗χ, 1)√m/Ω ∈ ½ℤ` for even real `χ`), which
need `conj_sym` for general cusps; the root-number formula; Manin's symbols at general level `N`.

### S35(i). The period group is a lattice (`Manin/Level11Lattice.lean`, `Manin/Level11TwistThree.lean`, 20 Nov 2026)

**Results** (standard axioms).
* **`CuspForm.eq_zero_of_periods_mem_zmultiples`** (any finite-index `Γ ≤ SL(2, ℤ)`): a weight-2
  cusp form whose periods `∫_{σ⁻¹ i∞}^{i∞} f`, `σ ∈ Γ`, all lie in `ℤμ`, `μ ≠ 0`, is `0`.
  Proof: TauCeti's Eichler integral `E = E₁ f` satisfies `E(στ) = E(τ) + 2πi·period(σ)`
  (`eichlerIntegral_slash_apply_of_mem`, `n = 0`), so `φ = exp(E/μ)` is `Γ`-invariant; it is
  holomorphic, and at each cusp `E ∘ σ` is the Eichler integral of the translate (→ 0) plus a
  constant (`eichlerIntegral_slash_apply`), so `φ` is bounded there. Thus `φ` is a modular form
  of weight 0, constant (Mathlib `ModularForm.eq_const_of_weight_zero`); differentiating,
  `exp(E/μ)·E'/μ = 0`, and `D E = f` (`iterate_normalizedDerivOfComplex_eichlerIntegral`).
  (Template: TauCeti's proof of `periodMap_injective`.)
* **`re_x_three_ne_zero`: `Re w ≠ 0`.** If `Re w = 0` then `w = −(5/2)I₀`, so
  `Λ_f = ℤ·5I₀ + ℤ·w ⊆ ℤ·(5/2)I₀` and `f = 0`, but `f(i) > 0`.
* `linearIndependent_periods`: `(5I₀, w)` is `ℝ`-independent; `periodBasis` an `ℝ`-basis of `ℂ`;
  **`periodLatticeℤ_toAddSubgroup`: `Λ_f` = the `ℤ`-span of `periodBasis`**, with Mathlib's
  `DiscreteTopology` and `IsZLattice ℝ` instances.
* **`L_twistForm_three_ne_zero`, `norm_twistL_three`**: for the nontrivial `χ` mod 3,
  `g(χ) L(f ⊗ χ⁻¹, 1) = 2πi(∫₀^{1/3} f − ∫₀^{2/3} f) = 2πi(5I₀ + 2w) = 2πi·2 Re w`
  (`∫₀^{1/3} f = x 4 = 5I₀ + w` by `(1 0; 3 1)`; `∫₀^{2/3} f = x 6 + x 8 = −w` through `1/2`),
  so `|L(f ⊗ χ, 1)| = 4π|Re w|/√3 ≠ 0`, as Mathlib's `L` of TauCeti's twist (level `Γ₁(99)`).
  Numerically `1.684496332975` (`level11_twists.py`, `d = −3`).
Geometric reading: a nonconstant holomorphic function on the compact curve `X₀(11)` would be
needed; the cyclic case is where `exp` makes the Abel–Jacobi integral single-valued.
**Not proved** `[S35(i)]`: `ℂ/Λ_f ≅ X₀(11)` (needs `X₀(11)` as a compact Riemann surface of genus
1); the area of `ℂ/Λ_f` against `‖f‖²` (Riemann bilinear, S36(c)).

### S35(j). Integrality of quadratic twisted central values (`Manin/Level11Integrality.lean`, 20 Nov 2026)

**Results** (standard axioms). `χ` primitive mod `m`, `χ² = 1`, `χ ≠ 1`, `gcd(m, 11) = 1`.
* **`conj_cuspIntegral`: `conj ∫_α^β f = −∫_{−α}^{−β} f` for all cusps** (`εGL = diag(−1, 1)`
  acts by `α ↦ −α`; `reflGL g = εgε`; `slash_reflGL_I_mul` for every `g ∈ GL(2, ℚ)⁺`; the cusps
  are `g·0`, `g·∞` by TauCeti's `OnePoint.exists_smul_zero_infty_eq`).
* `cuspIntegral_zero_add_one`: `∫₀^{x+1} f = ∫₀^x f` (`(1 1; 0 1) ∈ Γ₀(11)`, `∫₀^1 f = 0`).
* **`conj_birchSum`: `conj S = −χ(−1) S`**, `S = ∑_a χ(a)∫₀^{a/m} f` (reindex `a ↦ −a`).
* `exists_eq_of_mem_of_re_eq_zero`: `Λ_f ∩ iℝ = ℤ·5I₀`; `exists_eq_of_mem_of_im_eq_zero`:
  `Λ_f ∩ ℝ = ℤ·(5I₀ + 2w)` (both from `Re w ≠ 0`).
* `L_eta11Form_one`: Mathlib's `L(f, 1) = 2πκ`.
* **`norm_twistL_mul_sqrt_even`: `χ(−1) = 1 ⇒ |L(f ⊗ χ, 1)|√m = n·5L(f, 1)`;
  `norm_twistL_mul_sqrt_odd`: `χ(−1) = −1 ⇒ |L(f ⊗ χ, 1)|√m = n·4π|Re w|`**, `n ∈ ℕ`.
This replaces the planned `½ℤ` statement: with the lattice known, the intersections with the
real and imaginary axes are cyclic and the values are integers. Numerically `n = 5` (even, `L ≠ 0`)
and `n = 1` (odd). The Gauss-sum sign (`g = √m` or `i√m`) is not needed, only `|g| = √m`.
Classical (Birch; Manin 1972; Mazur–Tate–Teitelbaum 1986, from memory).
**Not proved** `[S35(j)]`: the sign of `L(f ⊗ χ, 1)` (needs the Gauss sign); `n = 5`, `n = 1`
in general; vanishing when `χ(−11) = −1` (root number, functional equation of the twist).

### S35(k). Manin's argument and Manin symbols at general level `N` (`Manin/LevelN.lean`, 20 Nov 2026)

**Results** (standard axioms), for any `N ≥ 1` and `f ∈ S₂(Γ₀(N))` (namespace `TauTrack.Manin.LevelN`).
* `period f γ`, `periodLattice f`; `cuspIntegral_smul_self` (base-point independence),
  `period_mul`; **`cuspIntegral_zero_div_mem`: `gcd(m, Nb) = 1 ⇒ ∫₀^{b/m} f ∈ Λ_f`**
  (`γ = (u b; −Nw m)`, `um + bNw = 1`).
* `slash_diagRep_add_heckeSlashUpperTri`: from `T_p(f|Γ₁(N)) = λ f|Γ₁(N)` (TauCeti
  `heckeTCuspNat`, `coe_heckeTCuspNat_prime`; diamond operators trivial by `diamondOpCusp_restrict`)
  to `f ∣ diag(p, 1) + ∑_b f ∣ (1 b; 0 p) = λ f`, for a prime `p ∤ N`.
* **`manin_relation`: `(1 + p − λ) ∫₀^{i∞} f = ∑_{b<p} ∫₀^{b/p} f`**; `manin_mem_periodLattice`;
  **`addOrderOf_cuspIntegral_zero_infty_dvd`: for `λ = n ∈ ℤ`, the order of `∫₀^{i∞} f` in `ℂ/Λ_f` divides `1 + p − n`**
  (Manin–Drinfeld for `(0) − (∞)`).
* `sym f g = ∫_{g0}^{g∞} f`: `sym_mul_left` (depends on `Γ₀(N)g`, i.e. on `ℙ¹(ℤ/N)`), `sym_mul_S`
  (two-term), `sym_add_add` (triangles); **`manin_trick`** (continued fractions); **`cuspIntegral_mem_closure_sym`:
  every cusp integral lies in the subgroup generated by the symbols**; `periodLattice_le_closure_sym`.
The level-11 proofs (`Level11.lean`, `Level11Order.lean`) were the template; the only level-specific
inputs there were the Hecke relation (from `newform11`'s recursion) and the explicit values.
Already general: `CuspForm.eq_zero_of_periods_mem_zmultiples` (S35(i)), for any finite-index `Γ`.
**Not proved** `[S35(k)]`: the newforms of the other genus-1 levels as Lean objects (eta products
`η(z)η(2z)η(7z)η(14z)`, `η(z)η(3z)η(5z)η(15z)`, `η(2z)²η(10z)²`, `η(2z)η(4z)η(6z)η(12z)`,
`η(3z)²η(9z)²`, `η(4z)²η(8z)²`, `η(6z)⁴` for `N = 14, 15, 20, 24, 27, 32, 36`, from memory; levels 17,
19, 21, 49 have no eta product) and `dim S₂(Γ₀(N)) = 1` for them; finiteness of the set of symbols
(`[SL₂(ℤ) : Γ₀(N)]` values) and finite generation of `Λ_f`.

### S36(c). Weight-2 Haberland formula at any level; the Riemann bilinear relation at level 11 (`Manin/PeterssonSymbols.lean`, `Level11Bilinear.lean`, `Level11Periods.lean`, 20 Nov 2026)

**General** (standard axioms; `Γ ≤ SL(2, ℤ)` of finite index, `f ∈ S₂(Γ)`, `Q = SL(2, ℤ)/Γ·{±1}`,
`A_q = q.out⁻¹`, `h_q = f ∣ A_q`, `m(q) = ∫₀^{i∞} h_q = ∫_{A_q 0}^{A_q ∞} f`):
**`PeterssonSymbols.peterssonInnerCosets_eq`: `⟨f, f⟩ = (1/6) Im ∑_q m(q) conj m(q⋅ST)`** (TauCeti's
`peterssonInnerCosets`; `q⋅ST` is `(ST)⁻¹ • q`). Steps:
* `h_smul`: `h_{gq} = h_q ∣ g⁻¹`; `smul_eq_of_mem_center`; `S_inv_smul`; `ST_pow_three`: `(ST)³ = −1`.
* `Ψ_q = rayEichler h_q 0` (`= ∫_z^{i∞} h_q`), `hasDerivAt_Ψ` (`Ψ' = −h`); `Ψ_add_one`:
  `Ψ_q(z+1) = Ψ_{T⁻¹q}(z)`; **`Ψ_S_smul`: `Ψ_q(Sτ) = Ψ_{S⁻¹q}(τ) − m(S⁻¹q)`** (TauCeti
  `eichlerIntegral_slash_apply`, `n = 0`); `m_S_inv_smul`: `m(S⁻¹q) = −m(q)`.
* `G = ∑_q conj(h_q) Ψ_q`: `contDiffOn_G`, `curl_G` (`= 2i ∑ |h_q|²`, `curl_conj_mul`), `G_T`
  (periodic, reindexing by `T⁻¹`), `tendsto_G`; **`arcG_eq`: `∫_arc G dz̄ = 2i⟨f, f⟩`** (Haberland's
  `green_of_periodic`, `setIntegral_Icc_shear`, `tendsto_topEdge`; `integral_area` identifies the
  area integral with `peterssonInnerCosets` through `setIntegral_fd`).
* `G_S`: `G(Sz) = z̄²(G(z) + K(z))`, `K = −∑ m(q) conj h_q`; `integral_arc_reflect` (the level-one
  reflection with a general `K`); `integral_arc_h` (FTC: `∫_ρ^i h_q dz = Ψ_q(ρ) − Ψ_q(i)`);
  **`arcG_eq_sum`: `∫_arc G dz̄ = ∑_q m(q) conj(Ψ_q(ρ) − Ψ_q(i))`**.
* `Ψ_I`: `Ψ_q(i) = Ψ_{Sq}(i) + m(q)`; `Ψ_rho`: `Ψ_q(ρ) = Ψ_{(ST)⁻¹q}(ρ) + m(q)`;
  `im_sum_mul_conj_of_involution` (the `i` sum is real); `im_sum_mul_conj_of_order_three`
  (`3 Im ∑ m conj a = Im ∑ m conj (m ∘ σ)` when `a = a ∘ σ + m`, `σ³ = 1`).
**Level 11** (standard axioms): `e_bijective`: `ℙ¹(𝔽₁₁) ≅ Q` (reps `1`, `M j`); `m_mk_inv`:
`m(Γ g) = sym g`; `sum_m_mul_conj`, `sym_M_mul_ST` (`x j ↦ x j'`, `j' = (j − 1)/j`);
`im_sum_m_mul_conj`: `Im ∑ = 30κ Re w`; **`peterssonInnerCosets_eta11Form`: `⟨f, f⟩ = 5κ Re w`
`= Im(conj(w)·5I₀)` (area of `ℂ/Λ_f`)**; **`re_x_three_pos`: `Re w > 0`** (second proof of the
lattice, with orientation). **`tendsto_LSeries_symSq11_eq_L_values`: `L(Sym² f, 2) = (40π³/11)κ Re w
= (5√3π/11) L(f, 1)|L(f ⊗ χ₋₃, 1)|`** (with `RankinSelberg.tendsto_LSeries_symSq11`).
Numerics: `scripts/numerics/level11_bilinear.py` (`0.0469001478734952`, both sides and the
Rankin–Selberg value); `L(Sym² f, 2) = 1.0575992…`.
**Not proved** `[S36(c)]`: the general Haberland formula `⟨f, g⟩` (two forms; only the norm here);
higher weight at level `N`; `ℂ/Λ_f ≅ X₀(11)` (so "area" is the area of the torus `ℂ/Λ_f`, not yet of
the curve).

### S36(b). Eichler–Shimura at level 11, weight 2 (`Manin/Level11EichlerShimura.lean`, 20 Nov 2026)

**Result** (standard axioms). `IsParHom φ`: `φ : SL(2, ℤ) → ℂ`, additive on `Γ₀(11)`, zero on the
`Γ₀(11)`-stabilisers of `∞` and `0`. **`eichlerShimura`: every such `φ` equals `α π + β π̄` on
`Γ₀(11)` for exactly one `(α, β) ∈ ℂ²`, `π = period11`** (`H¹_par(Γ₀(11), ℂ) = ℂπ ⊕ ℂπ̄`).
Steps:
* `smul_zero_ne_infty` (`0`, `∞` inequivalent: `γ 0 = ∞` forces `γ₁₀ = ±1`); `exists_orbit`
  (`11 ∣ c`: `γ = g`; else `g (M j)⁻¹ ∈ Γ₀(11)`); `orb` (choice).
* `Φ φ α = φ(orb α)`; `Φ_smul_infty`, `Φ_smul_zero` (`Φ(γ∞) = Φ(γ0) = φ(γ)`), `Φ_smul`
  (`Φ(δα) = φ(δ) + Φ(α)`); `Φ_infty = Φ_zero = 0`.
* `msym φ g = Φ(g∞) − Φ(g0)`, `y φ j = msym φ (M j)`: `msym_mul_left`, `msym_eq_of_dvd_sub`,
  `y_two_term`, `y_three_term`; **`y_values`**: `y 0 = y 1 = y 10 = 0`, `y 9 = −y 6`, `y 5 = y 6`,
  `y 2 = −y 6`, `y 7 = −y 3`, `y 4 = y 6 + y 3`, `y 8 = −y 6 − y 3` (the bare relation system has
  rank 9, nullity 3, checked by row reduction; `m(1) = 0` fixes the third parameter).
* `Φ_sub_mem` (Manin's trick for a function on cusps); **`eq_zero_of_y`**: `y 3 = y 6 = 0 ⇒ φ = 0`.
* `y_add`, `y_conj` (linearity: the choices do not depend on `φ`); `y_period_three = x 3`,
  `y_period_six = 5I₀`; existence by solving the 2×2 system (determinant `∝ κ Re w ≠ 0`);
  uniqueness at `(6 1; 11 2)` (period `5I₀`) and `(4 −1; −11 3)` (period `−w`).
**Not proved** `[S36(b)]`: the general-level and higher-weight statements (level one is TauCeti's
`periodPolynomialEquiv` and our `Cohomology/EichlerShimura.lean`); `H¹_par` as Mathlib group
cohomology (here a predicate on functions); Hecke-equivariance at level 11.

### S36(c), continued. The two Riemann bilinear relations at any level (`Manin/RiemannBilinear.lean`, 20 Nov 2026)

**Results** (standard axioms; `f, g ∈ S₂(Γ)`, `Γ` of finite index, `σ q = (ST)⁻¹ • q`):
* **`riemannBilinear_first` (R1): `∑_q m_f(q) m_g(σq) = ∑_q m_f(σq) m_g(q)`**: `H₂ = ∑ conj(h^g_q Ψ^f_q)`
  is antiholomorphic (`curl_H₂ = 0`, `curl_conj_mul` with `B = 1`), so `arcH₂_eq_zero` and
  `sum_m_mul_sub_eq_zero`: `∑_q m_f(q)(Ψ^g_q(ρ) − Ψ^g_q(i)) = 0`.
* **`peterssonInnerCosets_eq_intersection` (R2): `⟨g, f⟩ = (i/12) ∑_q (m_f(σq) conj m_g(q) −
  m_f(q) conj m_g(σq))`**: `G₂ = ∑ conj(h^g_q) Ψ^f_q`, `arcG₂_eq` (`= 2i⟨g, f⟩`), `arcG₂_eq_sum`.
* Finite sums, for any ring endomorphism `F` of `ℂ`: `three_term_of`; `sum_mul_map_of_involution`
  (`2∑ m F(b) = ∑ m F(m')`); `sum_mul_map_of_order_three` (`3∑ m F(a) = 2∑ m F(m') + ∑ m F(m'∘σ)`);
  `sum_symm_of_three_term`; `six_mul_sum` combines them.
For `g = f`, (R2) gives back `PeterssonSymbols.peterssonInnerCosets_eq`. Meaning: `⟪m, m'⟫ = ∑_q (m(σq)m'(q) −
m(q)m'(σq))` is the intersection pairing in Manin-symbol coordinates; (R1), (R2) are Riemann's
bilinear relations; for a basis `f₁, …, f_g` they put the period matrix against a symplectic basis
of `H₁` in Siegel's `𝔥_g` (from memory, standard).
**Not proved** `[S36(c)]`: a symplectic basis of `H₁(Γ\ℍ*)` and the period matrix in `𝔥_g` (needs
the cuspidal homology as a lattice with its intersection form); a genus-2 example (`X₀(23)`,
`X₀(37)`).

### S35(e). Positivity, modelling: the explicit formula and the functional equation at level 11 (`ElevenFunctionalEquation/`, `scripts/numerics/explicit_formula.py`, 20 Nov 2026)

**Formal** (standard axioms):
* `eta11_frickeGL_smul`: `f(−1/(11z)) = −11z² f(z)` (TauCeti `frickeGL_smul_eq_S_smul` and the
  Fricke relation `eta11_S_smul`, both now in `ElevenFunctionalEquation/Fricke.lean`).
* **`normalizedFrickeOperatorCusp_eta11Form₁`: `f ∣ W₁₁ = −f`.**
* **`frickeCompletedL_eta11_two_sub`: `Λ₁₁(2 − s) = Λ₁₁(s)` (root number `i²·(−1) = +1`)**; and
  `Λ_eta11_two_sub`: `Λ(2 − s) = 11^{s−1}Λ(s)` (Mathlib's `ModularForm.Λ`). TauCeti's
  `frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul` does the analysis.
* `Λ_eta11Form₁`, `Λ_eta11Form_two_sub`: the same for the form on `Γ₀(11)`; `Λ` is the Mellin
  transform of `t ↦ f(it)` (Mathlib's `CuspForm.Λ_eq_mellin`), so it does not see the group.
* `CentralValue.lean`: `f(it) > 0` (`resToImagAxis_eta11Form_pos`), `L(f, 1) = 2π∫₀^∞ f(it) dt > 0`
  (`L_one_pos`; integrability from Mathlib's `IsStrongFEPair.hasMellin` at `s = 1`);
  **`Λ_eta11Form_conj`: `Λ(s̄) = conj Λ(s)`** (`integral_conj`, `Complex.cpow_conj`, `f(it)` real);
  **`im_cpow_mul_Λ_eta11Form`: `11^{s/2}Λ(s)` is real for `s = 1 + it`** (on the line `2 − s = s̄`, so
  `conj Λ(s) = 11^{s−1}Λ(s)`, and `conj(11^{s/2}) · 11^{s−1} = 11^{s/2}`). This is Hardy's `Z` for
  `L(f, s)`: its real zeros are the zeros on the critical line.
* Public result `ElevenFunctionalEquation` (`Challenge.lean` Mathlib-only: `fricke_relation`,
  `exists_newform_functional_equation`); comparator passes with the standard axioms.

**Numerical** (modelling only): Weil's explicit formula
`∑_γ h(γ) = (1/π)∫ h(r)[log(√N/2π) + Re ψ(k/2 + ir)] dr − 2∑ Λ_f(n) g(log n)/√n` (derived by
contour integration of `Φ Λ'/Λ`, recorded in the script). For 11a and `Δ` the zeros below height 32
come from sign changes on the critical line (11a: `6.362613895`, …; `Δ`: `9.2223794`, …). Both
sides agree to `~10⁻³⁰` for Gaussian `h`, so no off-line zero contributes at these heights. The zero
side is a sum of `h(γ) ≥ 0`. Weil's criterion (from memory): GRH ⟺ the right side is `≥ 0` for all
`g` of positive type. This is the sign Alpöge's RH note works with.

**Not proved** `[S35(e)]`: the explicit formula itself (needs zeros of entire functions of order 1,
Hadamard products); Weil's criterion; anything about RH.

### S39, packaged. The twelve characters of the modular group as a Palomar-ready result (`tau-track/TauTrack/Tones/Challenge.lean`, `Solution.lean`, 21 Nov 2026)

**Formal** (standard axioms; Mathlib-only Challenge; comparator passes):
* `Tones.character_determined`: for every commutative group `G` and `χ : SL(2, ℤ) →* G`:
  `χ(S) = χ(T)⁻³`, `χ(T)¹² = 1`, and `χ(T)` determines `χ` (from `char_S`, `char_T_pow_twelve`,
  `char_ext`).
* `Tones.exists_pitch`: the map `p = etaSqExp : SL(2, ℤ) → ℤ/12` (the explicit exponent of
  `LevelEleven/EtaSq.lean`) satisfies
  1. `p(γδ) = p(γ) + p(δ)`: the two descriptions of the multiplier agree,
     `etaChar γ = stdAddChar(etaSqExp γ)` (both scalars multiply the same nonzero function), and
     `stdAddChar` is injective on `ℤ/12`;
  2. `p(T) = 1`, `p(S) = 9`, `p(−1) = 6`;
  3. **universal property**: `χ(γ) = χ(T)^{p(γ)}` for every `χ` into a commutative group: the map
     `γ ↦ χ(T)^{p(γ)}` is a homomorphism (`χ(T)¹² = 1` and `ZMod.val_add`) agreeing with `χ` at `T`;
  4. the explicit formula `(a + d)c − bd(c² − 1) − 3c` (`c` odd),
     `(a + d)c − bd(c² − 1) + 3d − 3 − 3cd` (`c` even), entries modulo 12 (Rademacher's formula for
     the multiplier of `η`, squared; from memory);
  5. `η(γτ)² = e^{2πi p(γ)/12}(cτ + d)η(τ)²` (`etaSq_smul`);
  6. every `χ : SL(2, ℤ) →* ℂˣ` is `γ ↦ e^{2πi k p(γ)/12}` for exactly one `k ∈ ℤ/12`
     (`exists_eq_pow`; uniqueness by evaluating at `T`).

**Not proved** `[S39]`: the multiplier of `η` itself (24th roots of unity, metaplectic); the kernel of
`p` as a congruence subgroup; the Galois action on the characters (`(b′)`).

### Note 05 and note 08, formal. The shortest closed geodesic `4 log φ`; `tanh d(i, ρ) = 1/2` (`Workshop/ModularSystole/`, 21 Nov 2026)

**Formal** (root package, Mathlib only; standard axioms; comparator passes):
* **`cosh_dist_smul`**: for `γ = (a b; c d) ∈ SL(2, ℤ)`, `t = a + d`, `z = x + iy`:
  `cosh d(z, γz) = t²/2 − 1 + (c(x² + y²) + (d − a)x − b)²/(2y²)`.
  1. Mathlib: `cosh d(z, w) = 1 + |z − w|²/(2 Im z Im w)`, `Im γz = y/|cz + d|²`,
     `γz = (az + b)/(cz + d)`.
  2. `z − γz = (cz² + (d − a)z − b)/(cz + d)`, so `cosh d = 1 + |cz² + (d − a)z − b|²/(2y²)`.
  3. `normSq_identity`: `|cz² + (d − a)z − b|² = (c|z|² + (d − a)x − b)² + (t² − 4)y²`, a polynomial
     identity equal to `−4y²(ad − bc − 1)` (one `linear_combination`).
* **`four_mul_log_goldenRatio_le_dist`**: `|t| > 2 ⟹ d(z, γz) ≥ 4 log φ`. `t ∈ ℤ`, so `t² ≥ 9`,
  `cosh d ≥ 7/2 = cosh(4 log φ)` (`φ⁴ = 3φ + 2`, `φ⁻⁴ = 5 − 3φ` from `φ² = φ + 1`), and `cosh` is
  monotone in `|·|`.
* `dist_I_smul_golden`: `(2 1; 1 1)` moves `i` exactly `4 log φ` (the square term vanishes at `i`).
* `exists_cosh_dist_smul_eq`: for `|t| > 2` the point `x = (a − d)/(2c)`, `y = √(t² − 4)/(2|c|)` is
  moved exactly `arcosh(t²/2 − 1)`; `c ≠ 0` since `c = 0` forces `a = d = ±1`.
* `dist_I_of_re_im`, `tanh_dist_I_of_re_im`: `d(i, ρ) = (log 3)/2`, `tanh d(i, ρ) = 1/2`
  (`cosh d = 2/√3 = cosh(log √3)`).
* Already in TauCeti (not used; the root package has no TauCeti): `tr² − 4 ≤ 2(cosh d(gz, z) − 1)`
  for `SL(2, ℝ)` and positivity of the systole of a cofinite Fuchsian group.

**Not proved** `[note 05; not on the roadmap]`: closed geodesics on the quotient and their
correspondence with hyperbolic conjugacy classes; the reciprocal structure of the shortest geodesic.

### Note 06, formal. The hypercharges from Fermat's theorem for cubes (`Workshop/Hypercharge/`, 21 Nov 2026)

**Formal** (root package, Mathlib only; standard axioms; comparator passes):
* `cubic_eq`: with `l = −3q`, `d = −2q − u`: `6q³ + 3u³ + 3d³ + 2l³ + e³ = e³ + (u − 2q)³ − (u + 4q)³`
  (`ring`).
* `fermat_cubic`: over `ℚ`, `x³ + y³ = z³ ⟹ xyz = 0` (Mathlib's `fermatLastTheoremThree` and
  `fermatLastTheoremFor_iff_rat`).
* **`solutions_iff`** (`Hypercharge.gauge_anomaly_iff`): the three gauge conditions hold iff
  `q = l = e = 0, d = −u`, or `(u, d, l, e) = (2q, −4q, −3q, 6q)`, or `(−4q, 2q, −3q, 6q)`. Cases of
  `fermat_cubic`: `e = 0` gives `(u − 2q)³ = (u + 4q)³`, so `q = 0` (cubing is injective,
  `Odd.strictMono_pow`); `u = 2q` and `u = −4q` give `e³ = (6q)³`.
* **`gravitational`**: the three conditions imply `6q + 3u + 3d + 2l + e = 0` (check on each family).
* Related: Physlib's `SM.SMNoGrav.One.accGravSatisfied` (the gravitational consequence, through its
  own definitions of the anomaly cancellation conditions). Source: Lohitsiri–Tong 2020 (not
  consulted; known through its title and Physlib).

**Not proved** `[note 06; not on the roadmap]`: the derivation of the anomaly conditions from the
representations; several generations; a right-handed neutrino.

## SilentShells (`Workshop/SilentShells`, 21 Nov 2026)

**Statement.** `x² + y² + z² ≠ 4^a (8b + 7)` over ℤ; the shell of that squared radius in ℤ³ is empty.

**Outline.** Induction on `a`. `a = 0`: cast to `ZMod 8`, where `decide` shows three squares never sum to 7.
`a + 1`: cast to `ZMod 4`; the sum of squares is 0 there, and `decide` gives `2x = 2y = 2z = 0` in `ZMod 4`,
i.e. `x, y, z` even; write `x = 2x'` etc. and cancel 4. The converse (Legendre–Gauss) is not attempted; Mathlib
has two and four squares but not three (checked `Mathlib/NumberTheory`, 21 Nov 2026).

## Hypercharge with N colours (`Workshop/Hypercharge`, 21 Nov 2026)

**Statement.** For `N ≥ 1` and rational `q, u, d, l, e`: `2q + u + d = 0`, `Nq + l = 0`,
`2Nq³ + Nu³ + Nd³ + 2l³ + e³ = 0` hold exactly when `q = l = e = 0, d = −u`, or
`{u, d} = {(N − 1)q, −(N + 1)q}`, `l = −Nq`, `e = 2Nq`; and they imply `2Nq + Nu + Nd + 2l + e = 0`.

**Outline.** Same three steps as `N = 3`. (1) `ring`: with `l = −Nq`, `d = −2q − u` the cubic is
`e³ + (u + (1 − N)q)³ − (u + (N + 1)q)³` (`cubic_eq_colours`). (2) Mathlib's Fermat for cubes over ℚ:
one of the three cubes is zero. (3) Cubing is injective on ℚ: `e = 0` forces `2Nq = 0`, so `q = 0`
(here `N ≠ 0` is used); the other two cases give `e³ = (2Nq)³`. Found during the adversarial review of
note 06 (21 Nov 2026): the exponent 3 is the triangle diagram's, not SU(3)'s.

## FermatCubicModP (`Workshop/FermatCubicModP`, 21 Nov 2026)

**Statement.** For a prime `p ≡ 2 (mod 3)`: cubing is a bijection of `ℤ/p`, and `x³ + y³ = z³` has `p²`
solutions in `(ℤ/p)³`.

**Outline.** `p = 3m + 2` gives `3(2m + 1) = 2(p − 1) + 1` (`omega`), so `(x³)^(2m+1) = x` by Fermat's
little theorem (`ZMod.pow_card_sub_one_eq_one`; `x = 0` separately). So `y ↦ y^(2m+1)` is a two-sided
inverse of cubing. The solution set is equivalent to `ℤ/p × ℤ/p` by `(x, y) ↦ (x, y, (x³+y³)^(2m+1))`.
In the notes: this is `a(p) = 0` for the L-function of the hypercharge curve (note 06, Derivation 6.1).
Next step on this line: Gauss's count for `p ≡ 1 (mod 3)` through Mathlib's `JacobiSum`.

## LatticeMetricEntropy (`Workshop/LatticeMetricEntropy`, 21 Nov 2026)

**Statement.** For `M(z) = (1/y)[[x²+y², x],[x, 1]]` and `G = M(z)M(w)⁻¹`: `det G = 1`, `tr G = 2 cosh d(z,w)`;
`e^{±d}` are the roots of `λ² − (tr G)λ + det G`; `∑(λ − 1 − log λ) = 2 cosh d − 2`. For `γ ∈ SL(2,ℤ)`:
`tr(M(z)M(γz)⁻¹) − 2 = t² − 4 + (c(x²+y²) + (d−a)x − b)²/y²`, so `≥ t² − 4`, `≥ 5` if `|t| > 2`, `= 5` at `(2 1;1 1)`, `i`.

**Outline.** `M(w)⁻¹` is written explicitly (`Matrix.inv_eq_right_inv`); the trace is
`(|z|² − 2xx' + |w|²)/(yy') = 2 + |z − w|²/(yy')`, which is `2 cosh d` by `UpperHalfPlane.cosh_dist`.
The change of basis is `ModularSystole.cosh_dist_smul` multiplied by 2. No matrix logarithm.

**Why.** The author asked (21 Nov 2026) for an exact counterpart of Bianconi's *Gravity from entropy* in
the number-theoretic setting. Her emergent cosmological term is `(1/6β) Tr_F(G − I − ln G)` (eq. 19 of
arXiv:2610.34496); this is that functional on two flat lattice metrics. Chain to L-functions (classical,
not formalised): min entropy `= t² − 4 = D`; translation length `ℓ = 2 log ε_t`; Dirichlet:
`L(1, χ_D) = 2h log ε_D/√D`. For `t = 3`: `L(1, χ₅) = 2 log φ/√5 = ℓ/(2√S)` with `ℓ = 4 log φ`, `S = 5`.
This is a toy evaluation of her functional, not a statement about her theory of gravity.

**Update (21 Nov 2026, after review):** renamed `LatticeMetricDivergence`. The functional is the form of
Bianconi's *cosmological term* `Λ_𝒢 ∝ Tr(𝒢 − I − ln 𝒢)` (her eq. 19), not her entropy Lagrangian
`−Tr ln(𝐆̃g̃⁻¹)` (eq. 9), which is `log det G = 0` on equal-determinant lattice metrics. Challenge now defines
`divergence A B := tr(AB⁻¹) − 2 − log det(AB⁻¹)` and states `divergence_eq_discriminant_iff` (equality ⟺
`c(x²+y²) + (d−a)x − b = 0`) and `divergence_golden` with an explicit `golden`.

## SquareFrameEnergies (`Workshop/SquareFrameEnergies`, 21 Nov 2026)

Statement. For `ad − bc = 1`: `a² + b² + c² + d² − 2 = (a − d)² + (b + c)²` and
`(a − d)² + (b + c)² + 4 = (a + d)² + (b − c)²`; and `n = (a − d)² + (b + c)²` for such a matrix iff
`n` and `n + 4` are both sums of two squares. (Note 13, Derivation 13.2: `S(M(i), M(γi))`.)

1. **Identities** (`identities`): `linear_combination ±k * h`.
2. **Squares mod 4** (`sq_emod_four`): `x² % 4 = x % 2`, by `x = 2k` or `2k + 1`.
3. **Parity matching** (`parity_match`): from `r² + s² = p² + q² + 4` the residues mod 2 of `(r, s)`
   are those of `(p, q)` in some order. Generalise the squares to atoms and split on the four parities
   (`omega` alone failed on the unsplit goal: it does not implement the full decision procedure).
4. **Construction** (`construct`): with `r + p = 2x`, `s + q = 2y`, take `a = x`, `b = y`,
   `c = y − s`, `d = x − p`; then `4(ad − bc) = 4` by `linear_combination h`, cancel 4.

Not proved: the count `r₂(n) r₂(n + 4)` (halved for odd `n`) of matrices with value `n`
[not on the roadmap]; anything about Lorentz transformations [not on the roadmap].

### S41 stage 2a. The Epstein zeta function of any lattice: continuation, functional equation, residue (`tau-track/TauTrack/EpsteinZeta/FunctionalEquation.lean`, 24 Nov 2026)

Statement. For a full lattice `L` in the mixed space of a number field of degree `n` (every Euclidean
lattice of rank `n` is one), `Z_L(s) = ∑′ ‖x‖^{−2s}` continues to `ℂ` holomorphically away from `n/2`,
`Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)` with `Λ_L = π^{−s}Γ(s)Z_L`, and the residue at `n/2` is
`π^{n/2}/(Γ(n/2) covol(L))`.

1. **Pair** (`epsteinFEPair`): `f = θ_L`, `g = θ_{L^∨}` on the diagonal; `f(1/x) = covol⁻¹ x^{n/2} g(x)`
   is TauCeti's `latticeTheta_inv` with `archNorm(1/x, …, 1/x) = x^{−n}` (`∑ mult w = n`); decay from
   `exists_norm_latticeTheta_sub_one_le` and `isLittleO_exp_neg_mul_rpow_atTop`.
2. **Mellin** (`completedEpstein_eq`): Mathlib's `WeakFEPair.hasMellin` against TauCeti's
   `radialMellin_eq_epsteinZeta`.
3. **Symmetry** (`epsteinFEPair_symm`): `congr 1` on the structure; biduality and `covol(L^∨) = covol(L)⁻¹`.
4. **Continuation and residue** (`epsteinCont`, `tendsto_epsteinCont_residue`): write
   `Z = π^s(Λ₀/Γ − 1/Γ(s+1) − ε/((k − s)Γ))`, entire except at `k = n/2` because `1/Γ` is entire;
   `(s − k)Z(s)` agrees off `k` with a continuous function whose value at `k` is `π^k ε/Γ(k)`.

### S41 stage 2b. The Epstein zeta function of `ℤ[i]` (`tau-track/TauTrack/EpsteinZeta/GaussianIntegers.lean`, 25 Nov 2026)

Statement. For `K = ℚ(i)` and `L = σ(ℤ[i])` in the mixed space, `covol L = 1` and
`Z_L(s) = ∑′_{(c,d)≠0} (c² + d²)^{−s} = 4ζ(s)L(s, χ₋₄) = 4ζ_{ℚ(i)}(s)`, the first equality for real
`s > 1`, the second for every `s ≠ 1` (the continuation), the third for `Re s > 1`; the residue at `1` is `π`.

1. **Length is norm** (`mixedInner_self_eq_norm`, reusable): an imaginary quadratic field has one
   infinite place, complex (`IsTotallyComplex.finrank`), so `∑_w |x_w|² = ∏_w |x_w|^{mult w}`.
2. **Coordinates** (`gaussEquiv`): `ℤ² ≃ 𝓞K ≃ L` from `gaussCoord_bijective` and the injective
   `ℤ`-linear embedding; `‖σ(d + ci)‖² = |N(d + ci)| = c² + d²` (`norm_eq_norm`, `coe_norm_int`).
3. **Series** (`epsteinZeta_gaussLattice`): move the sum to `ℝ`, drop the restriction `x ≠ 0` (the term
   at `0` vanishes), reindex by `gaussEquiv`, then `tsum_sq_add_sq_rpow` (Jacobi's count).
4. **Continuation** (`epsteinCont_gaussLattice`): the identity theorem on `ℂ ∖ {c}`
   (`eq_of_ofReal_gt`, reusable) from agreement on real `t > 1`.
5. **Constants** (`covolume_gaussLattice`, `tendsto_epsteinCont_gaussLattice_residue`): Mathlib's
   `covol = 2^{−r₂}√|d_K| = ½ · 2`; the general residue `π^{n/2}/(Γ(n/2) covol)` at `n = 2` is `π`.

### S41 stage 2c. Rescaling a lattice; the flux lattice `√c·ℤ[i]` (`EpsteinZeta/FunctionalEquation.lean`, `EpsteinZeta/GaussianIntegers.lean`, 25 Nov 2026)

Statement. For a full lattice `L` and real `a ≠ 0`, `Z_{aL}(s) = (a²)^{−s} Z_L(s)` (series, every `s`;
continuation, every `s ≠ n/2`), so the residue at `n/2` scales by `(a²)^{−n/2}`. For `√c·ℤ[i]`:
`Z(s) = c^{−s}·4ζ(s)L(s, χ₋₄)` (`s ≠ 1`), residue `π/c`.

1. **Lattice** (`scaleLattice`): `ZLattice.comap` of `L` by multiplication by `a⁻¹`, a continuous linear
   equivalence, so Mathlib's instances give discreteness and full rank.
2. **Series** (`epsteinZeta_scale`): reindex the nonzero points by `ZLattice.comap_equiv` (`x ↦ a x`),
   `‖ax‖² = a²‖x‖²` (`normAtPlace_smul`), `(a²q)^{−s} = (a²)^{−s}q^{−s}` for `a², q ≥ 0`, `tsum_mul_left`.
3. **Continuation** (`epsteinCont_scale`): both sides holomorphic off `n/2` and equal for real `t > n/2`;
   identity theorem (`epsteinCont_eq_of_ofReal`).
4. **Residue**: multiply the residue limit of `Z_L` by the continuous factor `(a²)^{−s}`. For the flux
   lattice, `a = √c`, `covol(ℤ[i]) = 1`, `n/2 = 1`: `c^{−1}·π`.

### S41 stage 3. The Hecke character `ψ` of `ℚ(i)` behind `η(4z)⁶` (`HeckeCharacters/PrincipalIdealDomain.lean`, `HeckeCharacters/GaussianPsi.lean`, 25 Nov 2026)

Statement. `ψ(a + bi) = λ(a + bi)(a + bi)²` (`λ` the character of `(ℤ[i]/2)ˣ = {1, i}` with `λ(i) = −1`,
extended by `0`) is multiplicative, trivial on units, `α²` on `α ≡ 1 (mod 2)` and `0` off the units mod
`2`; `ψ(π) + ψ(π̄) = 2(a² − b²)`; `(1/4)∑_{Nα=n} ψ(α) = 0` unless `n ≡ 1 (mod 4)`.

1. **Sign** (`gaussSign_mul`): `λ` depends on `(a, b) mod 2`; multiplicativity is a 16-case check in
   `ZMod 2` (`decide`) after casting `re(zw) = ac − bd`, `im(zw) = ad + bc`.
2. **Units** (`psiGaussFun_of_norm_eq_one`): `a² + b² = 1` forces `(a, b) ∈ {(±1, 0), (0, ±1)}`
   (`nlinarith`, `interval_cases`); `ψ(±i) = (−1)(−1) = 1`.
3. **Modulus** (`gaussSign_of_sub_one_mem`, `isCoprime_of_gaussSign_ne_zero`): `α = 1 + 2β` gives
   `λ(α) = 1`; `λ(α) ≠ 0` makes `N(α) = 1 − 2k` odd, so `ᾱ·α + k·2 = 1`.
4. **Coefficients** (`psiCoeff_eq_zero`): for even `n`, `a² + b² ≡ 0 (mod 2)` gives `a ≡ b` and `λ = 0`; for
   `n ≡ 3 (mod 4)` there are no pairs, `a² + b² ≢ 3 (mod 4)` (`decide` in `ZMod 4`).
5. **Ideals** (`HeckeCharacterPID.onIdeal_mul`): unit-invariance gives `ψ(gen(IJ)) = ψ(gen I · gen J)`.

### S41 stage 4a. Pole counting for products of Dirichlet L-functions; `NS ⊗ NS` of the Fermat quartic (`TatePoles/PoleCount.lean`, `TatePoles/FermatQuartic.lean`, 25 Nov 2026)

Statement. `∏_{i∈S} L(s, χ_i)` has a pole of order exactly `#{i : χ_i = 1}` at `s = 1`; for pairs the order
is `∑_i #{j : χ′_j = χ̄_i}`. For the 20 characters of `NS(X)` (`1⁵, χ₋₄³, χ₈⁶, χ₋₈⁶`) the order is 106.

1. **Order** (`HasPoleOfOrder.unique`): if `k < l`, `(s − s₀)^l F = (s − s₀)^{l−k}·(s − s₀)^k F → 0·c = 0`.
2. **Split** (`hasPoleOfOrder_prod_LFunction`): `(s−1)^k ∏_S L = ∏_{χ_i=1}((s−1)L(s, 1_N)) · ∏_{χ_i≠1} L`;
   the first tends to `(∏_{p∣N}(1 − p⁻¹))^k ≠ 0`, the second to `∏ L(1, χ_i) ≠ 0` (Mathlib).
3. **Pairs**: apply 2 to `S × T` and count the trivial products fibrewise (`χ_iχ′_j = 1 ↔ χ′_j = χ_i⁻¹`).
4. **Instance**: `χ₋₄ := χ₈χ₋₈`; quadratic, separated by values at `3, 5`, so `χ_aχ_b = 1 ↔ a = b`;
   the count `5² + 3² + 6² + 6² = 106` by `decide`; shift `s ↦ s − 2` moves the pole to `s = 3`.

### S41 stage 4b. Euler factors of `T ⊗ T` for the Fermat quartic (`TatePoles/TensorEuler.lean`, `TatePoles/FermatQuartic.lean`, `HeckeCharacters/GaussianPsi.lean`, 25 Nov 2026)

Statement. `det(1 − X(g⊗g)) = (1 − (a² − 2d)X + d²X²)(1 − dX)² = (1 − α²X)(1 − β²X)(1 − αβX)²`; `ψ(α)ψ(ᾱ) = N(α)²`
for `α` prime to 2; at split `p = ππ̄` the factor is `(1 − ψ(π)²X)(1 − ψ(π̄)²X)(1 − p²X)²`, at inert `p` it is
`(1 − ψ((p))²X²)(1 − p²X)(1 + p²X)`.

1. **Tensor** (`tensorCharPoly_eq_prod`): expand with `a = α + β`, `d = αβ`; `ring` in `R[X]`.
2. **`ψψ̄ = N²`** (`psiGauss_mul_star`): `ψ(α)ψ(ᾱ) = ψ(αᾱ) = ψ(N α)`; `N α` is odd (`λ(α) ≠ 0` gives
   `a² + b² ≡ 1 mod 2` by `decide` in `ZMod 2`), so `N α ≡ 1 (mod 2)` and `ψ(N α) = (N α)²`.
3. **Split / inert** (`tensorCharPoly_of_gaussSign_ne_zero`, `tensorCharPoly_of_odd`): substitute `d = ψ(π)ψ(π̄)` and use 1;
   at inert `p`, `ψ(p) = p²` and `ring`.

### S41 stage 6. `Sp(4)` on `Λ²` of a symplectic 4-space; signature `(2, 3)`; `ℍ₂` as positive 2-planes (`HodgeStructures/SymplecticOrthogonal.lean`, 25 Nov 2026)

Statement. `Pf(gAgᵀ) = det g·Pf(A)`; symplectic `g` fixes `ω = J`, has `det g = 1`, and preserves `Pf` and `ω^⊥`;
`(ω^⊥, −Pf)` has an orthogonal basis with values `1, 1, −1, −1, −1`; for symmetric `Z` the Plücker vector `w` of
`[Z; 1]` is null with `−Pf(Re w) = −Pf(Im w) = det Im Z`, `Re w ⊥ Im w`.

1. **Plücker** (`act_eq`): `(gAgᵀ)_{ij} = ∑_{k<l} a_{kl}(g_{ik}g_{jl} − g_{il}g_{jk})`, i.e. `Λ²g`; coordinatewise `ring`.
2. **Pfaffian** (`pf_act`): `det_fin_four` (TauCeti) and `ring` on the degree-6 polynomial identity.
3. **ω fixed** (`mul_J4_mul_transpose`): `(−JgᵀJ)g = −J·J = 1`, so `g(−JgᵀJ) = 1` and `gJgᵀ = J`.
4. **det = 1** (`det_eq_one_of_isSp`): `Pf(ω) = Pf(gωgᵀ) = det g·Pf(ω)` with `Pf(ω) = −1`.
5. **Pairing** (`pfPair_act_of_isSp`): polarize `Pf(g(a+b)gᵀ) = Pf(a+b)` with additivity of the action.
6. **Signature**: `ω^⊥ = {a₁₃ + a₂₄ = 0}`; explicit coordinates of `a` in `perpBasis` (division by 2).
7. **ℍ₂**: expand the 2 × 2 determinant and real/imaginary parts with `z₁₂ = z₂₁`; `ring`.

### S41 stage 7. The local Rankin–Selberg identity (`TatePoles/LocalRankinSelberg.lean`, 25 Nov 2026)

Statement. With `a_{p^0} = 1`, `a_{p} = a`, `a_{p^{m+2}} = a·a_{p^{m+1}} − d·a_{p^m}`:
`∑ a_{p^m}² X^m · (1 − (a² − 2d)X + d²X²)(1 − dX)² = 1 − d²X²` in `R⟦X⟧`.

1. **Recursion** (`heckeSeq_sq_rec`): write `a_{p^{m+3}}, a_{p^{m+2}}` in terms of `x = a_{p^{m+1}}, y = a_{p^m}`; then
   `((a² − d)x − ady)² = (a² − d)(ax − dy)² − (a²d − d²)x² + d³y²` by `ring`.
2. **Series** (`rankinSelberg_local'`): coefficient `n` of `S·(1 − uX + vX² − wX³)` is `c_n − u c_{n−1} + v c_{n−2} − w c_{n−3}`
   (`coeff_mul_X_pow`); `n = 0, 1, 2` by evaluation, `n ≥ 3` by 1; the product is `1 + dX`.
3. **Euler factor** (`rankinSelberg_local`): `(1 − (a² − 2d)X + d²X²)(1 − dX) = 1 − uX + vX² − wX³`, then multiply
   `1 + dX` by `1 − dX`.

### S42 stage 1(b). A lattice of the plane is similar to its dual; each Epstein zeta function has its own functional equation (`tau-track/TauTrack/EpsteinZeta/PlanarLattice.lean`, 25 Nov 2026)

Statement. `K` imaginary quadratic (mixed space = one copy of `ℂ`, `‖x‖² = N(x)`), `L` any full
lattice of the mixed space. Then `L^∨ = d⁻¹·rot⁻¹(L)` for a real `d ≠ 0` (`exists_mixedDual_eq`);
`Z_{L^∨}(s) = covol(L)^{2s}·Z_L(s)` for the continuations, `s ≠ 1` (`epsteinCont_mixedDual`); and
`Λ_L(1 − s) = covol(L)^{2s−1}·Λ_L(s)` for `s ≠ 1`, `s ∉ {0, −1, −2, …}` (`completedEpstein_one_sub`).
For a fractional ideal `I`: `Z(s) = ∑ N(x)^{−s}`, `covol = N(I)√|d_K|/2`.

1. **Quarter turn** (`rotLin`): multiplication by `I` at the complex places. It preserves the pairing
   (`mixedInner_rot_rot`: `I·conj(I) = 1`). With no real places it is skew (`mixedInner_rot_left`) and
   squares to `−1` (`rot_rot`), so `ω(x, z) = ⟨x, rot z⟩` is alternating: `ω(x, x) = 0`,
   `ω(z, x) = −ω(x, z)`.
2. **Basis.** `L` is free of rank 2 over `ℤ` (`finrank_lattice`); take a basis `b₀, b₁`
   (`Module.finBasisOfFinrankEq`), also a real basis of the plane (`ofZLatticeBasis`). Put
   `d = ω(b₀, b₁)`. On combinations, `ω(m b₀ + n b₁, m′b₀ + n′b₁) = (m n′ − n m′)·d`
   (`mixedInner_rot_comb`).
3. **`d ≠ 0`.** If `d = 0`, `rot b₁` is orthogonal to `b₀` and to `b₁`, hence to a basis, hence zero
   (TauCeti's `eq_of_forall_mixedInner_eq`), so `b₁ = 0`.
4. **The dual.** Claim: `y ∈ L^∨ ⟺ rot(d·y) ∈ L`.
   (⇒) `m = ⟨b₀, y⟩`, `n = ⟨b₁, y⟩` are integers. Then `d·y = rot(−n b₀ + m b₁)`: both sides have the
   same pairing with `b₀` (`d m`) and with `b₁` (`d n`). Apply `rot` and use `rot² = −1`.
   (⇐) `u = rot(d·y) ∈ L` gives `d·y = −rot u`; for `x ∈ L`, `d·⟨x, y⟩ = −ω(x, u) = (n m′ − m n′)·d`
   with integer coordinates, and `d` cancels.
   In terms of lattices: `L^∨ = scaleLattice (rotLattice L) d⁻¹`.
5. **Zeta functions.** `Z_{rot⁻¹L} = Z_L` (reindex the sum; `rot` is an isometry), also for the
   continuations (identity theorem, as for scaling in S41). With S41's scaling law,
   `Z_{L^∨}(s) = c^{−s} Z_L(s)` with `c = d⁻²`.
6. **The constant, without a determinant.** Compare residues at `s = 1`
   (`tendsto_epsteinCont_residue`): the left side has `π/covol(L^∨) = π·covol(L)`
   (`covolume_mixedDual`), the right side `c⁻¹·π/covol(L)`. Limits are unique, so `c = covol(L)⁻²`.
7. **Functional equation.** S41: `Λ_L(1 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`. Away from the poles of `Γ`,
   `Λ = π^{−s}Γ(s)·Z` (`completedEpstein_eq_cont`), so step 6 gives
   `Λ_{L^∨}(s) = covol(L)^{2s} Λ_L(s)`.

Not proved. That `|d| = covol(L)` directly (only `d² = covol²` is used, through step 6). The link to
TauCeti's partial zeta function `rayClassCoeff` (stage 1(c)) `[S42 1(c)]`. The points `s = 0, −1, −2, …`
of the functional equation (removable; not treated) `[not on the roadmap]`. TauCeti `main` has the
functional equation of every partial zeta function of every number field
(`completedPartialZeta_one_sub`); this file does not use it and does not replace it.

### S42 stage 1(c). Partial zeta functions of an imaginary quadratic field are Epstein zeta functions; class group L-functions (`tau-track/TauTrack/EpsteinZeta/ClassZeta.lean`, 25 Nov 2026)

Statement. `K` imaginary quadratic, `J` a non-zero integral ideal, `c` the class of `J⁻¹`. Then
`ζ(s, c) = N(J)^s/w · Z_J(s)` for `Re s > 1` (`partialZeta_eq_LSeries`); the right side continues it,
with residue `2π/(w√|d_K|)` at `s = 1` (`tendsto_partialZeta_residue`) and
`ξ(1 − s, c) = ξ(s, c)` for `ξ(s, c) = (√|d_K|/2π)^s Γ(s) ζ(s, c)` (`completedPartialZeta_one_sub`).
`ζ_K = ∑_c ζ(·, c)`; for a class group character `χ`, `L(s, χ) = ∑_c χ(c) ζ(s, c)` continues to
`ℂ ∖ {1}`, `ξ(1 − s, χ) = ξ(s, χ)`, and the residue vanishes for `χ ≠ 1`.

1. **Cone** (`fundamentalCone_eq`): Mathlib's cone is `logMap⁻¹(fundamental domain of the unit
   lattice) ∖ {norm = 0}`. The unit lattice has a basis indexed by `Fin (rank K)`, and
   `rank K = #places − 1 = 0`, so the condition "all coordinates in `[0, 1)`" is empty.
2. **Points** (`idealSetEquivNonzero`): in the mixed space of `K`, `norm x = ⟨x, x⟩`
   (`mixedInner_self_eq_norm`), which is positive for `x ≠ 0`. So the points of the lattice of `J` in
   the cone are its non-zero points, and TauCeti's sum over `idealSet K J` is the Epstein series
   (`tsum_idealSet_eq_epsteinZeta`).
3. **Partial zeta** (`partialZeta_eq_LSeries`): TauCeti's
   `LSeries_rayClassCoeff_one_eq_tsum_idealSet` (Neukirch VII (5.3)–(5.4)) gives
   `ζ(s, c) = N(J)^s/w · ∑_{idealSet}`; steps 1–2 and `epsteinCont_eq` finish.
4. **Residue**: `Z_J` has residue `π/covol(J)` (S41), `covol(J) = N(J)√|d_K|/2`
   (`covolume_idealLattice_mk0`, from Mathlib's `covolume_idealLattice`), and `N(J)^s/w → N(J)/w`.
   The norms cancel.
5. **Functional equation** (`completedPartialZeta_one_sub`): `ξ = V^s/w · Λ_J` with `V = covol(J)`.
   Stage 1(b) gives `Λ_J(1 − s) = V⁻¹ (V²)^s Λ_J(s)`; `V^{1−s} = V/V^s` and `(V²)^s = V^s·V^s` for
   `V > 0`. The classical normalisation (`completedPartialZeta_eq`) splits
   `V^s = N(J)^s (√|d_K|/2)^s`.
6. **Sums**: representatives exist because `idealClass` is onto (TauCeti's moving lemma,
   `exists_classRep`). `ζ_K = ∑_c ζ(·, c)` is TauCeti's `sum_LSeries_rayClassCoeff_one`, and
   `L(s, χ) = ∑_c χ(c)ζ(s, c)` its `sum_mul_LSeries_rayClassCoeff`; the functional equation and
   differentiability pass to finite sums.
7. **Residue of `L(s, χ)`**: the sum of the residues is `(∑_c χ(c))·2π/(w√|d_K|)`, and
   `∑_c χ(c) = 0` for `χ ≠ 1` (Mathlib's `sum_hom_units_eq_zero`).

Not proved. Holomorphy of the continuation of `L(s, χ)` at `s = 1` for `χ ≠ 1`, and `L(1, χ) ≠ 0`
`[not on the roadmap]`. The identification with TauCeti's `heckeLFunctionC` (a canonical continuation
defined at the pin without an existence theorem) `[S42 3]`. The instance `D = −20` and Kronecker's
factorisation `L(s, χ) = L(s, χ₋₄)L(s, χ₅)` in Lean (script only) `[S42 1(a)]`. The points
`s = 0, −1, −2, …`.

### S42 stage 3(b1). Theta inversion with a harmonic polynomial on the Gaussian integers (`tau-track/TauTrack/HeckeCharacters/GaussTheta.lean`, 25 Nov 2026)

Statement. `ℤ[i] ⊂ ℂ` is the span of the orthonormal basis `1, i` (`gaussLat`). For
`θ_n(t) = ∑_{α ∈ ℤ[i]} αⁿ e^{−πt|α|²}`: `θ_n(t) = (−i)ⁿ t^{−(n+1)} θ_n(1/t)` for `t > 0`
(`gaussTheta_inv`); `θ_n = 0` unless `4 ∣ n` (`gaussTheta_eq_zero`); `θ₄(1/t) = t⁵θ₄(t)`
(`gaussTheta_four_inv`).

1. **The function.** `z ↦ zⁿ e^{−b|z|²}` with `b = πt` is a Schwartz function on `ℂ` (TauCeti's
   `SchwartzMap.complexPowMulGaussian`).
2. **Its Fourier transform** (TauCeti's `fourier_pow_mul_cexp_neg_mul_norm_sq`, by induction on `n`
   with the conjugate Wirtinger derivative): `(π/b)^{n+1}(−i)ⁿ ξⁿ e^{−π²|ξ|²/b}`. At `b = πt`:
   `π/b = 1/t` and `π²/b = π/t`.
3. **Poisson summation** over the span of an orthonormal basis (TauCeti's
   `tsum_eq_tsum_fourier_span_orthonormalBasis`, at the point `v = 0`): the sum over `ℤ[i]` of the
   function equals the sum over `ℤ[i]` of its transform. No covolume and no dual lattice appear,
   because the basis is orthonormal.
4. **Inversion.** Pull the constant `(−i)ⁿ t^{−(n+1)}` out of the sum (`tsum_mul_left`).
5. **Symmetry.** `α ↦ iα` is a bijection of `ℤ[i]` (`mulI`; `i(a + bi) = −b + ai`), `|iα| = |α|` and
   `(iα)ⁿ = iⁿαⁿ`, so `θ_n = iⁿθ_n`; `iⁿ ≠ 1` unless `4 ∣ n` (`isPrimitiveRoot_I`).
6. **`n = 4`**: `(−i)⁴ = 1`, and `t^{−5}` moves to the other side.

Not proved. Continuity and decay of `θ_n`, its Mellin transform and the continuation of `L(χ₄, s)`
`[S42 3(b2)]`. The twisted sum for `ψ` (a shift by `1` on the lattice `2ℤ[i]`) `[S42 3(b2)]`.
Lattices other than `ℤ[i]` `[not on the roadmap; TauCeti main has the general statement]`.

### S42 stage 3(b2). The Hecke L-function of `α ↦ αⁿ` on `ℤ[i]`: continuation and functional equation (`tau-track/TauTrack/HeckeCharacters/GaussPowerL.lean`, 25 Nov 2026)

Statement. For `n ≥ 1`, `θ_n` as in stage 3(b1) and `Z_n(s) = ∑_{α ∈ ℤ[i]} αⁿ/|α|^{2s}`: the Mellin
transform `Λ_n` of `θ_n` is entire (`differentiable_completedGaussL`),
`Λ_n(n + 1 − s) = (−i)ⁿ Λ_n(s)` (`completedGaussL_sub`), and `Λ_n(s) = π^{−s}Γ(s)Z_n(s)` for
`Re s > n/2 + 1` (`completedGaussL_eq`). For `n = 4`: `Λ₄(5 − s) = Λ₄(s)`.

1. **Terms.** `e^{−πt|z|²}` as a real exponential (`gaussTerm_eq`); the series for `θ_n(t)` converges
   absolutely because `zⁿe^{−πt|z|²}` is a Schwartz function (TauCeti's
   `ZLattice.summable_poisson_left`).
2. **Decay** (`norm_gaussTheta_le`). A non-zero Gaussian integer `a + bi` has `a² + b² ≥ 1`. For
   `t ≥ 1` and `α ≠ 0`: `e^{−πt|α|²} ≤ e^{−π(t−1)}e^{−π|α|²}`. The term `α = 0` vanishes since
   `n ≥ 1`. Sum: `|θ_n(t)| ≤ e^{−π(t−1)}·C`, hence `O(t^r)` for every `r`.
3. **Continuity** (`continuousOn_gaussTheta`). On `(t/2, ∞)` the terms are dominated by their values
   at `t/2`, a summable family (`continuousOn_tsum`).
4. **The pair** (`gaussFEPair`). `f = g = θ_n`, `k = n + 1`, `ε = (−i)ⁿ`, `f₀ = g₀ = 0`; the
   functional equation `f(1/x) = ε x^k g(x)` is `gaussTheta_inv` at `t = 1/x`.
5. **Mathlib's theorems for strong pairs**: `Λ = mellin f` is entire, and
   `Λ(k − s) = ε·Λ_g(s)`; here `Λ_g = Λ` because `g = f`.
6. **Mellin transform term by term** (`hasSum_mellin_gaussTheta`): Mathlib's `hasSum_mellin_pi_mul`
   with `a_α = αⁿ`, `q_α = |α|²`. Its hypotheses: `a_α = 0` or `q_α > 0` (true: `α = 0` has
   `a = 0`); `∑|α|ⁿ/|α|^{2σ} < ∞` for `σ > n/2 + 1`, which is `∑|α|^{n−2σ}` with exponent below
   `−2 = −rank` (`ZLattice.summable_norm_rpow`).

Not proved. The regrouping of `Z₄/4` by norm into `∑a_n n^{−s}` and the Euler product
`[S42 3(b3)]`. `L(ψ, s)` and `L(ψ², s)` `[S42 3(b3)]`. Non-vanishing on the line `Re s = n/2 + 1`
`[S42 3(c)]`. Values at integers (`[script]`, stage 3(a)).

### S42 stage 3(b3). `L(ψ², s) = (1 + 4·2^{−s})L(χ₄, s)` and its continuation (`tau-track/TauTrack/HeckeCharacters/GaussPsiSquared.lean`, 25 Nov 2026)

Statement. `∑_α ψ(α)²/|α|^{2s} = (1 + 4·2^{−s})Z₄(s)` for `Re s > 3` (`psiSqL_eq`);
`(1 + 4·2^{−s})Λ₄(s)` is entire and equals `π^{−s}Γ(s)` times that sum there (`completedPsiSqL_eq`).

1. **Parity.** `λ(α)² = 1` if `a + b` is odd, `0` if even (16 cases in `ZMod 2`, `decide`), so
   `ψ(α)² = α⁴` off the set `E` of even `a + b`, and `0` on it (`psiGauss_sq`).
2. **`E = (1 + i)ℤ[i]`** (`range_mulOnePlusI`): `(1 + i)(c + di) = (c − d) + (c + d)i`; conversely
   `a + b = 2k` gives `c = k`, `d = k − a`.
3. **Split.** The terms `f(α) = α⁴/|α|^{2s}` are summable for `Re s > 3` (stage 3(b2)). So
   `∑f = ∑_E f + ∑_{Eᶜ} f` (indicators), and `∑_{Eᶜ} f` is the sum for `ψ²`.
4. **The even part.** Reindex `E` by `β ↦ (1 + i)β` (injective, `Function.Injective.tsum_eq`):
   `f((1 + i)β) = (1 + i)⁴/2^s · f(β) = −4·2^{−s}f(β)` since `(1 + i)⁴ = −4` and `|1 + i|² = 2`.
5. **Conclusion.** `∑_{Eᶜ} f = (1 + 4·2^{−s})∑f`; multiply the completed identity of stage 3(b2).

Not proved. `L(ψ, s)` `[S42 open problem]`. Non-vanishing of `L(ψ², 3)` `[S42 3(c)]`.

### S42 stage 3(b4). Theta inversion and functional equation for `L(ψ, s)` (`tau-track/TauTrack/HeckeCharacters/GaussPsiL.lean`, 25 Nov 2026)

Statement. `S(t) = ∑ w(α)α²e^{−πt|α|²}` (`w` the indicator of `a` odd, `b` even) satisfies
`S(t) = 8(4t)^{−3}S(1/(4t))`; `f(t) = S(t/2)` gives an entire `Λ_ψ = mellin f` with `Λ_ψ(3 − s) = Λ_ψ(s)` and
`Λ_ψ(s) = 2^sπ^{−s}Γ(s)∑w(α)α²/|α|^{2s}` for `Re s > 2`.

1. **Coset.** `ℓ ↦ 1 + 2ℓ` is injective and its image contains the support of `w`: `w(α) ≠ 0` forces
   `e^{πia} ≠ 1` (so `a` odd) and `e^{πib} ≠ −1` (so `b` even); on the image `w = 1`. `Injective.tsum_eq`
   (no summability needed) and `(1 + 2ℓ)² = 4(½ + ℓ)²`, `t|1 + 2ℓ|² = 4t|½ + ℓ|²` give
   `S(t)/4 = ∑_ℓ (½ + ℓ)²e^{−4πt|½+ℓ|²}`.
2. **Poisson** with shift `v = ½` for `z²e^{−4πt|z|²}`: the right side is
   `∑_m (1/(4t))³(−i)²m²e^{−π|m|²/(4t)}e^{2πi⟨½, m⟩}`, and `⟨½, m⟩ = Re(m)/2`: `−(4t)^{−3}A(1/(4t))`.
3. **Twisted sum.** Reindex `A` and `S` by `α ↦ iα` (`Re(iα) = −Im α`, `(−1)^{−b} = (−1)^b`,
   `(iα)² = −α²`): `A = −B`, `S = −S'`. Pointwise `(−1)^a − (−1)^b = −2w + 2w'` (ring), and all four sums
   converge absolutely (weights of norm `≤ 1` times the summable `|α|²e^{−πu|α|²}`), so
   `A − B = −2S + 2S'`, i.e. `2A = −4S`.
4. **Inversion.** `S(t)/4 = −(4t)^{−3}(−2S(1/(4t)))`.
5. **Pair.** At `t = x/2`: `S(1/(2x)) = x³S(x/2)`. Decay: `|S(t)| ≤ ∑|α|²e^{−πt|α|²} ≤ Ce^{−πt}` (`|α| ≥ 1`
   off `0`, `w(0) = 0`), so `f = O(e^{−πt/2})`; continuity by locally uniform convergence. Mathlib's
   `StrongFEPair` gives entire `Λ` and `Λ(k − s) = εΛ(s)` with `k = 3`, `ε = 1`.
6. **Dirichlet series.** `hasSum_mellin_pi_mul` with `a(α) = w(α)α²`, `q(α) = |α|²/2`; summability from
   `|a|/q^σ ≤ 2^σ|α|^{2−2σ}` and `ZLattice.summable_norm_rpow` for `σ > 2`; then `(x/2)^s = x^s/2^s`.

Not proved in Lean. That `Z_ψ = 2L(ψ, s)` as a sum over ideals (the coefficients are checked by script).

### S42 stage 3(c). `Re θ₄ > 0`, hence `Λ₄(σ) ≠ 0` at real `σ` and `L(ψ², 3) ≠ 0` (`tau-track/TauTrack/HeckeCharacters/GaussNonvanishingReal.lean`, 25 Nov 2026)

Statement. `Re θ₄(t) > 0` for every `t > 0` (`re_gaussTheta_four_pos`); `Re Λ₄(σ) > 0` for every real
`σ` (`re_completedGaussL_four_pos`); `(1 + 4·2^{−3})Λ₄(3) ≠ 0` (`completedPsiSqL_three_ne_zero`).

1. **The number.** For an integer `n ≥ 1`: `n² ≤ 4^{n−1}` (induction) and `e^{−π(n−1)} ≤ 20^{−(n−1)}`
   (`e^π ≥ e³ ≥ 2.718³ ≥ 20`), so `n²e^{−πn} ≤ e^{−π}5^{−(n−1)}`. For `α = a + bi ≠ 0`,
   `n = a² + b² ≥ |a| + |b|`, so the term of `N₄(1)` at `α` is `≤ 5e^{−π}5^{−|a|}5^{−|b|}`. Sum over
   `ℤ²` through `(a, b) ↦ a + bi` (`gaussPairEquiv`): `5e^{−π}((3/2)² − 1) = (25/4)e^{−π} < 8e^{−π}`.
   The bound subtracts the `(0, 0)` term with `hasSum_ite_eq` and compares with `hasSum_le`.
2. **Units.** `Re z⁴ + |z|⁴ ≥ 0` (`|Re w| ≤ |w|`), so the family
   `(Re α⁴ + |α|⁴)e^{−πt|α|²}` is non-negative; its sum is `Re θ₄(t) + N₄(t)` (`Complex.hasSum_re`).
   The four units `i^k` (`gaussUnit`, injective by `IsPrimitiveRoot.pow_inj`) each give `2e^{−πt}`, and a
   sub-sum of a non-negative family is at most the sum (`tsum_comp_le_tsum_of_inj`).
3. **Large `t`.** `N₄(t) ≤ e^{−π(t−1)}N₄(1)` for `t ≥ 1` (termwise, as in stage 3(b2)), so
   `Re θ₄(t) ≥ 8e^{−πt} − N₄(t) ≥ e^{−π(t−1)}(8e^{−π} − N₄(1)) > 0`.
4. **Small `t`.** `θ₄(1/t) = t⁵θ₄(t)` (`gaussTheta_four_inv`) with `t⁵ > 0` real.
5. **Mellin.** `Λ₄ = mellin θ₄` (strong pair); the integrand `t^{σ−1}θ₄(t)` is integrable on
   `(0, ∞)` (`IsStrongFEPair.hasMellin`). Real part through the integral (`reCLM.integral_comp_comm`);
   for real `σ` the factor `t^{σ−1}` is real (`ofReal_cpow`), so the integrand of `Re Λ₄(σ)` is
   `t^{σ−1}Re θ₄(t) > 0`; its support is `(0, ∞)`, of infinite measure, so the integral is positive
   (`setIntegral_pos_iff_support_of_nonneg_ae`).
6. **`ψ²`.** `1 + 4·2^{−σ}` is a positive real number at real `σ`.

Not proved. Non-vanishing at `3 + iτ`, `τ ≠ 0` `[S42 open problem]`.

### S42 stage 5(b). The degree-two theta series of `ℤ[i]` counts divisors (`tau-track/TauTrack/SiegelDiagonal/GaussianTheta.lean`, 25 Nov 2026)

Statement. For `a > 0` and `ac − b² = d²`, `d > 0`: `#{(α, β) : Nα = a, Re(αβ̄) = b, Nβ = c} =
#{α : Nα = a, α ∣ b + di} + #{α : Nα = a, α ∣ b − di}` (`ncard_pairSet`); this is
`Siegel.repNumber gaussLat (a b; b c)` (`repNumber_gaussLat`).

1. **Forward map** `(α, β) ↦ (α, αβ̄)`: `N(αβ̄) = NαNβ = ac` (`norm_mul`, `norm_conj`),
   `Re(αβ̄) = b`, `α ∣ αβ̄`.
2. **Injective**: `α ≠ 0` (norm `a > 0`), so `αβ̄ = αβ̄′` gives `β̄ = β̄′` (`mul_left_cancel₀`), then
   `β = β′` (`star_injective`).
3. **Surjective**: `γ = ακ`; take `β = κ̄`. `Nκ = c` from `a·Nκ = ac`, `a ≠ 0`.
4. **The two `γ`**: `Nγ = (Re γ)² + (Im γ)²`, so `Re γ = b`, `Nγ = ac` iff `(Im γ)² = d²` iff
   `Im γ = ±d` (`sq_eq_sq_iff_eq_or_eq_neg`).
5. **Count**: `divSet` is the disjoint union of `{(α, b + di)}` and `{(α, b − di)}` over the divisors
   (disjoint since `d ≠ −d`); both are finite (finitely many `α` of norm `a`: `|Re α|, |Im α| ≤ a`).
   `ncard` of an image under an injective map, of a disjoint union, of an image under `InjOn`.
6. **Gram matrix**: `⟪g, h⟫ = Re(h·ḡ) = Re(g·h̄)` for Gaussian integers (`Complex.inner`,
   `toComplex_mul`, `toComplex_star`, `intCast_re`); `(Fin 2 → gaussLat) ≃ ℤ[i] × ℤ[i]`
   (`finTwoArrowEquiv`, `gaussIntEquiv`), and `gram x = (a b; b c)` matches `pairSet` entry by entry
   (`Equiv.subtypeEquiv`, `Nat.card_congr`).

Not proved. The analogue for `ℤ[ρ]` (`[script]`, stage 5(a)). The Koecher–Maass identity of stage
5(a) (`[script]`).

### S42 stage 6(a). Characters of Fermat hypersurfaces; the 21 characters of the quartic (`tau-track/TauTrack/FermatVarieties/Characters.lean`, `FermatVarieties/QuarticSurface.lean`, 25 Nov 2026)

Statement. For `a ∈ fermatChars d m`: `d ∣ ∑aᵢ`, `1 ≤ ⟨a⟩ ≤ m − 1`, `⟨−a⟩ = m − ⟨a⟩`. For `d = m = 4`:
21 characters, levels 1/19/1, level 2 Galois-stable, transcendental characters `{(1,1,1,1), (3,3,3,3)}`.

1. **Exactness** (`dvd_sum_val`): `∑(aᵢ.val : ZMod d) = ∑aᵢ = 0`, so `d ∣ ∑aᵢ.val`
   (`ZMod.natCast_eq_zero_iff`, `natCast_zmod_val`).
2. **Bounds**: each `aᵢ.val ∈ [1, d − 1]`, so `0 < ∑ < md`; with `∑ = dk`, `1 ≤ k < m`.
3. **Conjugation** (`charLevel_neg`): `(−aᵢ).val + aᵢ.val = d` for `aᵢ ≠ 0`
   (`ZMod.val_neg_of_ne_zero`); summing, `∑(−a)ᵢ.val = dm − dk = d(m − k)`.
4. **Galois action**: `u·aᵢ ≠ 0` for a unit `u`, and `∑u·aᵢ = u·∑aᵢ = 0`.
5. **The quartic** (`decide` over the 256 elements of `(ℤ/4)⁴`): counts and the two exceptional
   characters. Level 2 is stable because the only non-trivial unit is `3 = −1` and `4 − 2 = 2`.

Not proved. That the characters index `H²_prim` with these Hodge types (Weil, Shioda; `[memory]`). The
fourfold count (stage 8).

### S42 stage 8(e). The characters of the Fermat quartic fourfold (`tau-track/TauTrack/FermatVarieties/QuarticFourfold.lean`, 25 Nov 2026)

Statement. `(fermatChars 4 6).card = 183`; levels 1..5 occur 0, 21, 141, 21, 0 times; at level 3, 91 have
an even and 50 an odd number of entries 1; on a quartic Fermat hypersurface in `2k` variables the middle
level `k` is stable under `(ℤ/4)ˣ`.

1. **Counts** by `decide` over the 4096 elements of `(ℤ/4)⁶`, with `maxRecDepth` raised to `100000` for the
   kernel's evaluation of `Finset.univ` on a Pi type.
2. **Stability**: `(ℤ/4)ˣ = {1, 3}` (`units_zmod_four`, `fin_cases`); `1` acts trivially, `3 = −1` acts as
   `a ↦ −a` (`unitAct_three'`), and `charLevel_neg` (stage 6(a)) gives `⟨−a⟩ = 2k − ⟨a⟩ = k`.

Not proved. That the characters index `H⁴_prim(Y)` with these Hodge types (Weil, Shioda; `[memory]`);
the discriminant `2¹²⁶` (`[script]`, part E of `fermat_fourfold.py`).

### S42 stage 9(a). Hodge classes of a Hodge structure on a lattice (`tau-track/TauTrack/HodgeStructures/HodgeClasses.lean`, `HodgeStructures/WeightOneNoClasses.lean`, 25 Nov 2026)

Statement. `hodgeClasses hs k = ιℂ⁻¹(H^{k,n−k})`. For `n = 2k`: `x` Hodge iff `ιℂ x ∈ F^k`. For `n ≠ 2k`: only
`0` (lattice embedding). Odd weight: none. Saturated. `siegelHodgeStructure Z`: none.

1. **Lattice vectors are real**: the lattice conjugation fixes `ιℂ v` (`latticeConj_ι`).
2. **`F^k` criterion**: for a real vector, `x ∈ H^{k,n−k} ⟺ x ∈ F^k ∧ x ∈ F^{n−k}`
   (`mem_piece_iff_of_conj_eq`); with `n − k = k` the two conditions coincide.
3. **Off the middle**: conjugation maps `H^{k,n−k}` to `H^{n−k,k}` (`conj_mem_piece`); a real vector in
   the first is in both; the components are independent (`piece_iSupIndep.pairwiseDisjoint`), so it is 0.
4. **Injectivity**: `ιℂ x = hℂ.equiv (1 ⊗ x)`, and `x ↦ 1 ⊗ x` is injective for flat `V`
   (`Module.Flat.tensorProduct_mk_injective`).
5. **Saturation**: `ιℂ(m • x) = (m : ℂ) • ιℂ x`; a complex subspace is closed under `(m : ℂ)⁻¹`.
6. **Siegel**: weight 1 is odd; `ℤ^{n⊕n}` is free, hence flat.

Not proved. Hodge classes for weight 2 instances (9(b)–(d)).

### S42 stage 9(b). `Λ²` of the Siegel Hodge structure at `Z = i·1₂` (`tau-track/TauTrack/HodgeStructures/WeightTwoPlucker.lean`, `HodgeStructures/SiegelHOneZero.lean`, 25 Nov 2026)

Statement. For `Ω ∈ Λ²ℂ⁴`, `Ω ∧ Ω = 0`, `Ω ∧ Ω̄ ≠ 0`: a weight-two Hodge structure with `F² = ℂΩ`, `F¹ = Ω^⊥`,
Hodge classes `{x : x ∧ Ω = 0}`. At `Z = i·1₂`: `ω₁, ω₂ ∈ H^{1,0}(siegelHodgeStructure Z)`, `Ω₀ = ω₁ ∧ ω₂`, and
the Hodge classes are `v₁₂ = v₃₄`, `v₁₄ = v₂₃`, of rank 4.

1. **Filtration**: `⊤ ⊇ Ω^⊥ ⊇ ℂΩ ⊇ 0` (`ℂΩ ⊆ Ω^⊥` is `Ω ∧ Ω = 0`).
2. **Opposedness** at `p = 1`: `Ω^⊥` and `conj(ℂΩ) = ℂΩ̄` are complementary because `Ω ∧ Ω̄ ≠ 0`
   (a non-zero functional is surjective, its kernel is a coatom, and a vector outside a coatom spans a
   complement). At `p = 2` the same with the roles of `Ω, Ω̄` exchanged; `conj(Ω^⊥) = Ω̄^⊥` because the
   pairing has integer coefficients (`wedgeWith_star`). Other `p`: `⊤`/`⊥`.
3. **Hodge classes**: stage 9(a), `F¹` criterion.
4. **`H^{1,0}` in coordinates**: the transported `J` and `mulVec` of the complex structure matrix are
   ℂ-linear maps agreeing on lattice vectors (`IsBaseChange.algHom_ext`): on `ιℂ x` the transported `J` is
   `1 ⊗ J(1 ⊗ x)` (TauCeti), whose coordinates are `M·x` (`realCoord_matrixACS`); a real vector `1 ⊗ r` has
   coordinates `realCoord r` (induction on the tensor).
5. **At `i·1₂`**: `Re Z = 0`, `Im Z = 1`, so the matrix is `J` (`complexStructure_zero_one`); `Jω = iω` by
   computation; `ω₁ ∧ ω₂ = Ω₀` coordinatewise.
6. **Rank 4**: `x ∧ Ω₀ = (x₃₄ − x₁₂) + i(x₁₄ − x₂₃)`; real and imaginary parts; an explicit `ℤ`-linear
   isomorphism with `ℤ⁴`.

Not proved. `Λ²` as a functor on TauCeti's Hodge structures; `F¹(Λ²) = Ω^⊥` from it.

### S42 stage 9(c). Weight-`2w` structures with `h^{2w,0} = 1`; the Hodge classes of `T ⊗ T` (`tau-track/TauTrack/HodgeStructures/IsotropicLine.lean`, 25 Nov 2026)

Statement. For integral symmetric `G` and `Ω` with `⟨Ω,Ω⟩ = 0 ≠ ⟨Ω,Ω̄⟩`, the filtration `⊤ / Ω^⊥ / ℂΩ / 0`
(breaks at `0, w, 2w`) is a Hodge structure of weight `2w` whose `(w,w)` Hodge classes are `Ω^⊥ ∩ ℤ^{l⊕l}`.
`T` (`ω = e₁ + ie₂`) has none; `T ⊗ T` (`Ω = ω ⊗ ω`) has `x₁₁ = x₂₂`, `x₂₁ = −x₁₂`, rank 2.

1. **Opposedness**, `q = 2w + 1 − p`: `p ≤ 0` ⟹ `q > 2w`: `⊤` against `0`. `1 ≤ p ≤ w` ⟹ `w < q ≤ 2w`:
   `Ω^⊥` against `conj(ℂΩ) = ℂΩ̄`, complementary as `⟨Ω, Ω̄⟩ ≠ 0`. `w < p ≤ 2w` ⟹ `1 ≤ q ≤ w`: `ℂΩ` against
   `conj(Ω^⊥) = Ω̄^⊥` (`G` real), complementary as `⟨Ω̄, Ω⟩ = ⟨Ω, Ω̄⟩ ≠ 0` (`G` symmetric). `p > 2w`: `0`
   against `⊤`.
2. **Hodge classes**: stage 9(a), `F^w = Ω^⊥`.
3. **`T`**: `⟨ω, x⟩ = x₁ + ix₂ = 0` forces `x = 0`.
4. **`T ⊗ T`**: real and imaginary parts of `(x₁₁ − x₂₂) + i(x₁₂ + x₂₁)`; an explicit isomorphism with `ℤ²`.

Not proved. `T ⊗ T` as TauCeti's tensor product of `hodgeT` with itself; the integral structure with the
true form (stage 7, `[script]`).

### S42 stage 9(d). The 404 Hodge classes of `X × X` from Künneth pieces (`tau-track/TauTrack/FermatVarieties/KunnethCount.lean`, 25 Nov 2026)

Statement. The direct sum `pure(rank 2) ⊕ pure(rank 400) ⊕ off(rank 80) ⊕ hodgeTT` (weight 4) has Hodge
classes of rank `2 + 400 + 0 + 2 = 404`; so does any weight-4 Hodge structure whose Hodge classes are
isomorphic to the model's (the named hypothesis `hKunneth`).

1. **Direct sums**: TauCeti's `prod_piece` gives `H^{k,n−k}(V ⊕ V') = H^{k,n−k}(V) × H^{k,n−k}(V')`; the lattice
   map is `ιℂ × ι'ℂ`; so `x` is a Hodge class iff both components are (`Submodule.mem_prod`).
2. **Pure `(k,k)`**: `F^p = ⊤` for `p ≤ k`, `0` after; opposedness pairs `⊤` with `0` because
   `q = 2k + 1 − p` lies on the other side of `k`. Every lattice vector is in `F^k`, so is a Hodge class
   (9(a)).
3. **Off-middle `(k+1,k−1) + (k−1,k+1)`**: `A = {v_{inr} = i v_{inl}}`, `conj A = {v_{inr} = −i v_{inl}}`.
   `A ∩ conj A = 0` (subtract: `2i v_{inl} = 0`); `A + conj A = ⊤` by `v = a + b`, `a_{inl} = (v_{inl} − i v_{inr})/2`,
   `b_{inl} = (v_{inl} + i v_{inr})/2`. Filtration `⊤ / A / 0` with breaks at `k − 1`, `k + 1`: for
   `k ≤ p ≤ k + 1` also `k ≤ q ≤ k + 1`, and `A` meets `conj A`. Hodge classes: `F^k = A`; a real vector in
   `A` has `x_{inr} = i x_{inl}`, so imaginary part `x_{inl} = 0` and real part `x_{inr} = 0`.
4. **Count**: 1–3 and 9(c) give the Hodge classes of the model as `(ℤ² × ℤ⁴⁰⁰) × 0 × ℤ²`; `finrank` is additive
   on products.

Not proved. Künneth for `X × X`, `H¹(X) = H³(X) = 0`, `H²(X, ℚ) = NS ⊕ T` and the types of `NS` and `T`: these
are the content of `hKunneth`. Tensor products are not built functorially (as in 9(b), 9(c)): the pieces
are given by their types.

### S42 stage 2(b). Thirteen certified zeros of `Z_{x²+5y²}` off the critical line (`scripts/numerics/epstein_certified_zero.py`, 25 Nov 2026)

Statement. For each of 13 explicit centres `s₀` with `0.59 < Re s₀ < 0.94`, `15 < Im s₀ < 97`,
`Z = ζL(χ₋₂₀) + L(χ₋₄)L(χ₅)` has exactly one zero in `|s − s₀| < 10⁻⁶`. Computer-assisted.

1. **Enclosures.** Balls in correctly rounded decimal arithmetic; `Z` from the twenty series
   `∑(20m + r)^{−s}` by Euler–Maclaurin (DLMF 2.10.1) with the remainder bounded by
   `|B̃_{2K}| ≤ |B_{2K}|` (Fourier series) and `∫_N^∞|f^{(2K)}|`.
2. **A priori bound.** On `|w − s₀| ≤ 0.1`, each Euler–Maclaurin term is bounded by its absolute value at
   `Re w = Re s₀ − 0.1`, `|w| ≤ |s₀| + 0.1`, `|w − 1| ≥ |s₀ − 1| − 0.1`; `|Z| ≤ 2(∑_r|H_r|)²`.
3. **Derivatives.** Cauchy's estimates give `|Z''|` on the small disc and the error of the central
   difference quotient for `Z'(s₀)`.
4. **Rouché.** Taylor: `Z(s) = Z(s₀) + Z'(s₀)(s − s₀) + E`, `|E| ≤ |Z''|ρ²/2`; on `|s − s₀| = ρ`,
   `|Z(s) − Z'(s₀)(s − s₀)| ≤ |Z(s₀)| + |Z''|ρ²/2 < |Z'(s₀)|ρ`, so one zero inside, as for the linear map.

Not proved in Lean. The script is the proof; the identity `Z_{x²+5y²} = A + B` is stage 1 (Lean for the
general class-sum statement, script for this instance).

### S43 stage 1. The Hodge conjecture for a Hodge structure and a sublattice; the rank criterion (`tau-track/TauTrack/HodgeStructures/HodgeConjectureFor.lean`, `FermatVarieties/HodgeConjectureInstances.lean`, 25 Nov 2026)

Statement. For a Hodge structure `hs` on a finite lattice `V` and `Alg ≤ hodgeClasses hs k`:
(every Hodge class has a nonzero multiple in `Alg`) ⟺ `rank Alg = rank hodgeClasses`. The model of `H⁴(Y)`
has Hodge classes of rank 142; with named inputs, the conjecture holds for `H⁴(X × X)` and `H⁴(Y)`.

1. Put `H = hodgeClasses hs k` and `A = Alg` viewed inside `H` (`comap` along the inclusion, isomorphic to
   `Alg` because `Alg ≤ H`). Rank–nullity over the domain `ℤ`: `rank(H/A) + rank A = rank H`; all ranks are
   finite (`V` finite, `ℤ` Noetherian), so this is an identity of natural numbers.
2. (⇒) Each `x ∈ H` has `m·x ∈ A` with `m ≠ 0`, so every element of `H/A` is torsion and `rank(H/A) = 0`
   (`rank_eq_zero_iff`); hence `rank A = rank H`.
3. (⇐) `rank A = rank H` forces `rank(H/A) = 0`, so the class of `x` in `H/A` is killed by some `m ≠ 0`, that
   is, `m·x ∈ A`.
4. Models: `yModel = pure(Fin 71) ⊕ off(Fin 21)` in weight 4; its Hodge classes are those of the pure piece
   (rank `2·71 = 142`) and none of the off-middle piece (S42 9(d)); the instances apply 1–3 through the
   isomorphism `hKunneth` or `hY`.

Not proved in Lean. The geometric inputs: Künneth and Hodge types, that cycle classes are Hodge classes,
the ranks of the explicit cycle lattices (scripts).

### S43 stage 2. Subtori of `E_i × E_i`: complex planes give Hodge classes, and four elliptic curves span them over `ℤ` (`tau-track/TauTrack/CyclesOnTori/Subtori.lean`, 25 Nov 2026)

Statement. On `Λ²ℤ⁴` with the Hodge structure of `Z = i·1₂`: `u ∧ Ju` is a Hodge class; if `u ≠ 0` and
`Ju ∈ span(u, v)` then `u ∧ v` is a Hodge class; `e₁ ∧ e₂` is not; the classes of `E × 0`, `0 × E`, `Δ`, `Γ_i`
span the Hodge classes over `ℤ`.

1. **`u ∧ Ju`.** Direct computation of the six coordinates: `v₁₂ = v₃₄ = bc − ad`, `v₁₄ = v₂₃ = ab + cd`.
2. **`J`-stable planes.** `pluckerZ` is alternating and bilinear, so `u ∧ (αu + βv) = β(u ∧ v)`. If `β = 0`,
   `Ju = αu`, so `−u = J²u = α²u` and `(α² + 1)u = 0`, forcing `u = 0`. Hence `β ≠ 0`, `β(u ∧ v)` is Hodge by
   step 1, and saturation (`mem_hodgeClasses_of_smul`) gives `u ∧ v`.
3. **Non-example.** `e₁ ∧ e₂` has `v₁₂ = 1`, `v₃₄ = 0`.
4. **Spanning.** Each of the four is `u ∧ Ju` (`Je₁ = e₃`, `Je₂ = e₄`, `J(e₁ + e₂) = e₃ + e₄`,
   `J(e₁ + e₄) = e₃ − e₂`), hence Hodge. Conversely, for a Hodge class with `(v₁₂, v₁₃, v₂₄, v₁₄) = (p, q, r, s)`
   (and `v₃₄ = p`, `v₂₃ = s`), the combination `(q + p − s)[E × 0] + (r + p − s)[0 × E] + s[Δ] − p[Γ_i]` agrees in
   all six coordinates (`omega` after unfolding).

### S43 stage 3. Hodge characters of the Fermat sextic surface by `decide` (`tau-track/TauTrack/FermatVarieties/SexticSurface.lean`, 25 Nov 2026)

Statement. Among the characters `a ∈ (ℤ/6)⁴` (all `aᵢ ≠ 0`, `∑aᵢ = 0`), exactly 85 have level 2 under both units
`t = 1, 5` (Shioda's Hodge condition), and 24 of those admit no pairing into sums `0`.

1. `fermatChars 6 4` is a finite filter of `Fin 4 → ZMod 6` (1296 functions); `IsHodge6` and `IsLinear4` are
   decidable (finite conjunctions and disjunctions of equalities in `ℤ/6`, and `charLevel` is a computable
   natural number).
2. Both cardinalities are evaluated by the kernel (`decide`, recursion depth raised), and agree with the
   script.

### S43 stage 5. `E_i × E_{Ni}`: `Λ²` of the Siegel Hodge structure, `NS` and `T` (`tau-track/TauTrack/CyclesOnTori/NeronSeveriProduct.lean`, 25 Nov 2026)

Statement. At `Z_N = diag(i, Ni)`: `ω₁ = e₁ − ie₃`, `ω₂ = Ne₂ − ie₄` lie in `H^{1,0}(siegelHodgeStructure Z_N)` and
`ω₁ ∧ ω₂ = Ω_N = Ne₁₂ − ie₁₄ + Nie₂₃ − e₃₄`; the Hodge classes of the weight-two structure with `(2,0)`-line `ℂΩ_N`
are the `x` with `x₁₂ = Nx₃₄`, `x₂₃ = Nx₁₄` (rank 4); their `wedgeZ`-orthogonal complement is `ℤt₁ ⊕ ℤt₂`
(`t₁ = e₃₄ − Ne₁₂`, `t₂ = e₁₄ − Ne₂₃`) with Gram `diag(−2N, −2N)`, and `Ω_N = −(t₁ + it₂)`.

1. **The complex structure.** `Re Z_N = 0`, `Im Z_N = diag(1, N)` (`diagonal_map`), whose inverse is
   `diag(1, 1/N)` (`inv_eq_left_inv`); so `J_Z = (0, −Y; Y⁻¹, 0)` (`complexStructure_siegelPointN`).
2. **`H^{1,0}`.** By S42's `mem_F_one_siegel_iff`, `v ∈ F¹` iff `J_Z v = iv`; for `ω₁`, `ω₂` this is four
   coordinate identities (`simp`).
3. **Plücker.** `plucker ω₁ ω₂` coordinate by coordinate; at `N = 1` it is S42's `omegaI`.
4. **Hodge structure.** `Ω_N ∧ Ω_N = 2(N·(−1) + (−i)(Ni)) = 0` and `Ω_N ∧ Ω̄_N = −4N ≠ 0`, so S42's
   `k3HodgeStructure` applies (`hodgeN`).
5. **Hodge classes.** `mem_hodgeClasses_k3`: `x` is Hodge iff `x ∧ Ω_N = 0`, i.e.
   `(Nx₃₄ − x₁₂) + i(Nx₁₄ − x₂₃) = 0`; real and imaginary parts (`linarith`, `exact_mod_cast`).
   The coordinates `(x₃₄, x₁₃, x₂₄, x₁₄)` are free, which gives the equivalence with `ℤ⁴` and rank 4.
6. **The complement.** Testing `y` against the Hodge classes `e₁₃`, `e₂₄`, `Ne₁₂ + e₃₄`, `e₁₄ + Ne₂₃` gives
   `y₂₄ = y₁₃ = 0`, `y₁₂ = −Ny₃₄`, `y₂₃ = −Ny₁₄`, i.e. `y = y₃₄t₁ + y₁₄t₂`; conversely `wedgeZ(x, t_k)` vanishes
   on the Hodge equations (`ring`). The Gram matrix and `Ω_N = −(t₁ + it₂)` are coordinate computations.

### S43 stage 6. Weil classes in dimension 2: the signature decides, and the four curves give them (`tau-track/TauTrack/CyclesOnTori/WeilClassesOnSurface.lean`, 25 Nov 2026)

Statement. With `M = (i, −i)` on `H₁(E_i × E_i) = ℤ⁴` (`e₁ ↦ e₃ ↦ −e₁`, `e₂ ↦ −e₄ ↦ −e₂`; `M² = −1`, `MJ = JM`), the
`i`-eigenvectors `ω₁ = e₁ − ie₃ ∈ H^{1,0}` and `ω̄₂ = e₂ + ie₄ ∈ H^{0,1}` have `ω₁ ∧ ω̄₂ = (e₁₂ + e₃₄) + i(e₁₄ + e₂₃)`;
both parts are Hodge classes, equal to `[E × 0] + [0 × E] − [Γ_i]` and `[Δ] − [E × 0] − [0 × E]`; the parts of
`Ω₀ = ω₁ ∧ ω₂` (signature `(2, 0)`) are not Hodge.

1. **`M`.** `Mz`, `Mc` are given by coordinates; `M² = −1` and `MJ = JM` are coordinate checks (`simp`), and so
   are the eigenvector equations `Mω₁ = iω₁`, `Mω̄₂ = iω̄₂`; `ω̄₂ = star ω₂`.
2. **The determinant.** `plucker ω₁ ω̄₂`, coordinate by coordinate (`simp`).
3. **Hodge.** S42's `mem_hodgeClasses_omegaI`: `x` is Hodge iff `x₁₂ = x₃₄` and `x₁₄ = x₂₃`; both hold by `rfl`.
4. **The four curves.** Rewrite `[Γ_i]` by `classGraphI_eq`; the identities then hold in each of the six
   coordinates by `rfl` (the Plücker coordinates of the curves are integers computed by the kernel).
5. **Signature `(2, 0)`.** `e₁₂ − e₃₄` has `x₁₂ = 1 ≠ −1 = x₃₄`; `e₂₃ − e₁₄` has `x₁₄ = −1 ≠ 1 = x₂₃` (`simp`).

### S44 stage 1. Symmetric matrices, `dim ℍ_g = g(g + 1)/2`, and the defect `(g − 2)(g − 3)/2` (`tau-track/TauTrack/Schottky/DimensionCount.lean`, 25 Nov 2026)

Statement. The symmetric `n × n` matrices over a field form a subspace of dimension `(card n + 1).choose 2`
(`g(g + 1)/2` for `n = Fin g`); `ℍ_g` lies in it and is non-empty; with `curveModuli g = 3g − 3`, the integer
`schottkyDefect g = g(g + 1)/2 − (3g − 3)` satisfies `2·schottkyDefect g = (g − 2)(g − 3)` for `g ≥ 1`, vanishes
for `g ≥ 2` exactly at `g = 2, 3`, is positive for `g ≥ 4`, and equals 1 at `g = 4`, 3 at `g = 5`.

1. **Symmetric matrices = functions on `Sym2 n`.** Send `A` to `Sym2.lift` of `(i, j) ↦ A i j` (well defined by
   `IsSymm.apply`), and `f` to the matrix `(i, j) ↦ f s(i, j)` (symmetric by `Sym2.eq_swap`); linearity and the two
   inverse laws are checked on `s(i, j)` (`Sym2.ind`).
2. **Dimension.** `finrank (Sym2 n → K) = card (Sym2 n) = (card n + 1).choose 2` (`Sym2.card`); for `Fin g`,
   `(g + 1).choose 2 = (g + 1)g/2` (`Nat.choose_two_right`).
3. **`ℍ_g`.** Membership is the first half of `IsSiegel`; `i·1` is in it (`isSiegel_basePoint`).
4. **The defect.** `g(g + 1)` is even, so `2·(g(g + 1)/2) = g(g + 1)`; for `g ≥ 1`, `3g − 3` casts to `ℤ` without
   truncation; then `g(g + 1) − 2(3g − 3) = (g − 2)(g − 3)` by `ring`. Zero forces `g = 2` or `g = 3`
   (`mul_eq_zero`); for `g ≥ 4` both factors are positive. The values at 4 and 5 by `decide`.

### S44 stage 3. The product principle: the Schottky form vanishes on products (`tau-track/TauTrack/Schottky/ProductPrinciple.lean`, 25 Nov 2026)

Statement. For lattices `L, M` with equal theta series in degrees `n` and `m`, the degree-`(n + m)` series agree on
`diag(Z₁, Z₂)`. With `J_{A,B} = Θ_A² − Θ_B`: `J(Z₁) = J(Z₂) = 0` implies `J(diag(Z₁, Z₂)) = 0`. For `A = E₈`, `B = D₁₆⁺`
(TauCeti's real models), `J` vanishes identically in degree 1 and at every `diag(τ₁, τ₂, τ₃, τ₄)`, in particular at
`i·1₄`; with the degree-2 and degree-3 equalities as hypotheses, on `diag(Z₂, Z₂′)` and `diag(Z₁, Z₃)`.

1. **Congruence.** `siegelTheta_fromBlocks` (needs only `Im Z₁, Im Z₂` positive definite, the second half of
   `IsSiegel`) turns both sides into products; rewrite the factors by the two hypotheses.
2. **Pointwise.** `J(Zₖ) = 0` means `Θ_A(Zₖ)² = Θ_B(Zₖ)`; on `diag(Z₁, Z₂)`,
   `Θ_A² = (Θ_A(Z₁)Θ_A(Z₂))² = Θ_A(Z₁)²Θ_A(Z₂)² = Θ_B(Z₁)Θ_B(Z₂) = Θ_B` (`mul_pow`).
3. **Degree 1.** A `1 × 1` Siegel matrix is `m1 τ` with `Im τ > 0` (`eq_m1`, `posDef_m1`); `siegelTheta_m1` turns both
   series into `ZLattice.thetaSeries`, which TauCeti identifies with `E₄` and `E₄²`; `simp` closes `E₄(τ)² − E₄(τ)² = 0`.
4. **Four elliptic curves.** `diag4` is two levels of `fromBlocks`; apply step 2 at the inner level (four times degree
   1) and then at the outer level. `diag4_I`: entrywise on the nested sum type (`Fin 1` is a subsingleton).
5. **Genus 4 products.** Step 2 in its identical form, with degree 1 proved and degrees 2, 3 as hypotheses.

### S45 stage 1. The systole of a flat torus: invariant under `SL(2, ℤ)`, and `1/Im τ` on the fundamental domain (`tau-track/TauTrack/Systole/Basic.lean`, 25 Nov 2026)

Statement. `sys τ = inf_{(m,n) ≠ 0} |m + nτ|²/Im τ`. Then `sys (g • τ) = sys τ` for `g ∈ SL(2, ℤ)`;
`sys τ = 1/Im τ` for `τ ∈ 𝒟`; hence `sys τ = 1/Im (g • τ)` whenever `g • τ ∈ 𝒟`, and `sys (t i) = 1/t` for `t ≥ 1`.

1. **Change of basis.** For `g = (a b; c d)` and `D = cτ + d`: `g • τ = (aτ + b)/D` (`coe_specialLinearGroup_apply`)
   and `Im (g • τ) = Im τ/|D|²` (`ModularGroup.im_smul_eq_div_normSq`). `D ≠ 0` because `Im (g • τ) > 0`. With
   `(m′, n′) = (am − bn, −cm + dn)`: `m′ + n′ (g • τ) = (m + nτ)/D`, by clearing `D` and `linear_combination` with
   `ad − bc = 1`. So `|m′ + n′(g • τ)|²/Im (g • τ) = (|m + nτ|²/|D|²)/(Im τ/|D|²) = |m + nτ|²/Im τ`.
2. **Bijection.** `(m′, n′) = 0` forces `m = dm′ + bn′ = 0` and `n = cm′ + an′ = 0` (`linear_combination` with the
   determinant). So every value for `τ` is a value for `g • τ`: `sys (g • τ) ≤ sys τ`. Apply this to `g⁻¹` and
   `g • τ` for the reverse (`inv_smul_smul`).
3. **Integers.** `m² − |m||n| + n² ≥ 1` unless `m = n = 0`. If one is zero, the other has `|·| ≥ 1`. Otherwise
   `m² − |m||n| + n² = (|m| − |n|)² + |m||n| ≥ |m||n| ≥ 1`.
4. **The domain.** `|m + nτ|² = m² + 2mn Re τ + n²|τ|²`. On `𝒟`, `|τ|² ≥ 1` gives `n²|τ|² ≥ n²`, and
   `|Re τ| ≤ 1/2` gives `2mn Re τ ≥ −|mn|` (two cases on the sign of `mn`). So `|m + nτ|² ≥ m² − |mn| + n² ≥ 1`.
5. **The infimum.** `(1, 0)` gives `1/Im τ` (`ciInf_le`, bounded below by 0); every value is
   `≥ 1/Im τ` by step 4 (`le_ciInf`).

### S45 stage 2. The maximum of the systole at ρ, and Hermite's constant `γ₂ = 2/√3` for real binary forms (`tau-track/TauTrack/Systole/Maximum.lean`, 25 Nov 2026)

Statement. `sys τ ≤ 2/√3` on ℍ, with equality iff `g • τ = ρ` for some `g ∈ SL(2, ℤ)`; the infimum defining
`sys` is attained. For real `a > 0`, `ac − b² > 0`, some nonzero integer `(m, n)` has
`am² + 2bmn + cn² ≤ (2/√3)√(ac − b²)`, and `m² − mn + n²` attains the bound.

1. **Bound.** Move `τ` into `𝒟` (`exists_smul_mem_fd`); `sys τ = 1/Im (g • τ)` (stage 1). Mathlib's
   `three_le_four_mul_im_sq_of_mem_fd` gives `(2 Im)² ≥ 3`, so `2 Im ≥ √3` (`Real.sqrt_le_iff`), i.e. `1/Im ≤ 2/√3`.
2. **Equality.** If `1/Im w = 2/√3` with `w ∈ 𝒟` then `Im w = √3/2`; `|w|² ≥ 1` forces `(Re w)² ≥ 1/4`, and
   `|Re w| ≤ 1/2` forces `(Re w)² ≤ 1/4`, so `(Re w − 1/2)(Re w + 1/2) = 0`. `Re w = −1/2` is `w = ρ`; `Re w = 1/2`
   is `T⁻¹ • w = ρ` (`re_T_zpow_smul`). Conversely `sys` is invariant and `sys ρ = 1/(√3/2)`.
3. **Attained.** For `g = (a b; c d)` with `g • τ ∈ 𝒟`, stage 1's change of basis sends `(d, c)` to
   `(ad − bc, −cd + dc) = (1, 0)`, whose length is `1/Im (g • τ) = sys τ`; `(d, c) ≠ 0` since `ad − bc = 1`.
4. **Hermite.** Put `τ = (b + i√D)/a`, `D = ac − b²`. Then `|m + nτ|²/Im τ = (am² + 2bmn + cn²)/√D` (rewrite
   `(n√D/a)² = n²D/a²`, clear denominators, `ring`). Apply steps 1 and 3.
5. **Sharpness.** `(2/√3)√(3/4) = 1`, and `m² − mn + n² ≥ m² − |mn| + n² ≥ 1` (stage 1's integer lemma).

### S45 stage 3. The saddle at i, the maximum at ρ, and the ties (`tau-track/TauTrack/Systole/Saddle.lean`, 25 Nov 2026)

Statement. `sys (t i) = min t (1/t)` for `t > 0`; along `up s = i eˢ`, `sys = e^{−|s|}`; along
`arc s = tanh s + i sech s`, `sys = cosh s` while `2|sinh s| ≤ cosh s`. Hence `i` is neither a local maximum nor
a local minimum, and `ρ` is a local maximum. Shortest vectors: exactly `±1, ±i` at `i`; exactly `±1, ±ρ, ±(1 + ρ)`
at `ρ`; only `±1` in the interior of `𝒟`; exactly `±1, ±τ` on the open arc.

1. **Imaginary axis.** `(0, 1)` gives `t` and `(1, 0)` gives `1/t`, so `sys ≤ min`. Conversely, if `n ≠ 0` then
   `(m² + n²t²)/t ≥ n²t ≥ t`; if `n = 0` then `m² ≥ 1` and `m²/t ≥ 1/t`. With `t = eˢ`, the minimum of `eˢ` and
   `e^{−s}` is `e^{−|s|}` (two cases on the sign of `s`).
2. **Arc.** `|arc s|² = (sinh² s + 1)/cosh² s = 1` (`cosh² − sinh² = 1`); `2|sinh s| ≤ cosh s` is `|Re| ≤ 1/2`, so
   `arc s ∈ 𝒟` and stage 1 gives `sys = 1/Im = cosh s`.
3. **Not a local maximum.** Suppose `sys ≤ sys i = 1` near `i`. Composing with the continuous `arc`
   (`Continuous.upperHalfPlaneMk`) and `arc 0 = i`, `cosh s ≤ 1` for `s` near 0, where also `2|sinh s| < cosh s`
   (`ContinuousAt.eventually_lt`). `Real.one_lt_cosh` then forces `s = 0` on a neighbourhood of 0: impossible
   (take `s = ε/2`).
4. **Not a local minimum.** Likewise along `up`: `1 ≤ e^{−|s|}` forces `|s| = 0` near 0.
5. **ρ.** `sys ≤ 2/√3 = sys ρ` everywhere (stage 2).
6. **Ties.** At `i`, `ℓ = m² + n²`; at `ρ`, `ℓ = (2/√3)(m² − mn + n²)` (`linear_combination` with `√3² = 3`).
   `m² + n² = 1` and `m² − mn + n² = 1` bound `|m|, |n| ≤ 1` (using `4(m² − mn + n²) = (2m − n)² + 3n²`), then
   `interval_cases`. In the interior of `𝒟`, `n ≠ 0` makes `|m + nτ|² > m² − |mn| + n² ≥ 1` strict (from
   `|τ| > 1`); on the open arc, `mn ≠ 0` makes `2mn Re τ > −|mn|` strict (from `|Re τ| < 1/2`).

### S45 stage 4. No local minimum; a local maximum exactly on the orbit of ρ (`tau-track/TauTrack/Systole/Extrema.lean`, 25 Nov 2026)

Statement. `¬ IsLocalMin sys τ` for every `τ ∈ ℍ`; `IsLocalMax sys τ ↔ ∃ g, g • τ = ρ`.

1. **Transport.** `z ↦ g • z` is continuous (`sl_moeb`, `continuous_const_smul` for `GL(2, ℝ)`), and
   `sys ∘ (g • ·) = sys` (stage 1). `IsLocalMax.comp_continuous` moves a local extremum at `g • τ` back to `τ`;
   apply it with `g⁻¹` for the converse.
2. **Paths.** `bend τ σ c t = (Re τ + σt) + i Im τ e^{ct²}`, continuous (`Continuous.upperHalfPlaneMk`), equal to `τ`
   at `t = 0`; only `t → 0⁺` is used (`𝓝[>] 0`).
3. **No minimum.** Move `τ` into `𝒟`. Along `bend τ 0 1` (straight up) the point stays in `𝒟` (`|·|²` only grows,
   since `e^{t²} ≥ 1`), and `sys = 1/(Im τ e^{t²}) < 1/Im τ` for `t > 0`. A local minimum would give
   `sys τ ≤ sys(bend t)` for small `t > 0`: contradiction.
4. **Larger values away from the corners.** For `w ∈ 𝒟` not a corner, take `c = −1/(2 (Im w)²)`, so that
   `(Im w)² e^{2ct²} ≥ (Im w)² − t²` (`1 + u ≤ eᵘ`). Then `|bend|² ≥ |w|² + 2σ Re w · t`.
   - If `|Re w| < 1/2`, take `σ = sign Re w`. Then `|bend|² ≥ |w|² ≥ 1`, and `|Re|` stays below `1/2` for small `t`.
   - If `|Re w| = 1/2`, then `|w| > 1`, since the corners are excluded. Take `σ = −sign Re w`, moving inward. Then
     `|bend|² ≥ |w|² − t ≥ 1` for `t < |w|² − 1`.

   In both cases `Im` drops, so `sys` rises.
5. **Maximum.** A local maximum at a non-corner of `𝒟` contradicts step 4
   (`Frequently.and_eventually`). At a corner `|w| = 1`, `|Re w| = 1/2`, so `Im w = √3/2`, `sys = 2/√3`, and stage
   2's equality case gives the orbit of ρ. Conversely ρ is a local maximum (stage 3), and step 1 transports it.

### S45 stage 5(a). The squeeze: `sys → 0` at the cusp, `sys = 2π/log(1/|q|)` (`tau-track/TauTrack/Systole/Squeeze.lean`, 25 Nov 2026)

Statement. `sys τ ≤ 1/Im τ`; `sys → 0` along `atImInfty`; `sys(i eˢ) → 0`; with `g • τ ∈ 𝒟`,
`sys τ < ε ↔ 1/ε < Im(g • τ)`; on `𝒟`, `sys τ = −2π/log|e^{2πiτ}|`.

1. **Bound.** The vector `(1, 0)` has `lengthSq = 1/Im τ`.
2. **Limit.** `Im → ∞` along `atImInfty` (`tendsto_comap`, as `atImInfty = comap im atTop`), so `1/Im → 0`
   (`tendsto_inv_atTop_zero`); squeeze between `0 ≤ sys ≤ 1/Im`.
3. **Geodesic.** `sys(up s) = e^{−|s|} = e^{−s}` for `s ≥ 0` (stage 3); `Real.tendsto_exp_neg_atTop_nhds_zero`.
4. **Iff.** `sys τ = 1/Im(g • τ)` (stage 1) and `inv_lt_comm₀`.
5. **q-formula.** `|e^{2πiτ}| = e^{Re(2πiτ)} = e^{−2π Im τ}` (`Complex.norm_exp`), so `log|q| = −2π Im τ`
   (`Real.log_exp`), and `1/Im τ = −2π/log|q|`.

### S45 stage 5(b). The split: the Schottky form on block sums; the hexagonal torus kills it (`tau-track/TauTrack/Schottky/BlockSplit.lean`, 25 Nov 2026)

Statement. For lattices `A`, `B` and Siegel `Z₁`, `Z₂`: if `J(Z₂) = 0` then `J(diag(Z₁, Z₂)) = J(Z₁) · Θ_B(Z₂)`, and
`J/Θ_A²` is unchanged when moreover `Θ_A(Z₂) ≠ 0`. For `E₈`, `D₁₆⁺` and any `Z₁`:
`J(diag(Z₁, τ)) = J(Z₁) · E₄(τ)²`, and `J(diag(Z₁, ρ)) = 0 = Θ_{E₈}(diag(Z₁, ρ))`.

1. **Factor.** `siegelTheta_fromBlocks` for `A` and for `B` (it needs only `Im Z₁`, `Im Z₂` positive definite);
   `(Θ_A(Z₁)Θ_A(Z₂))² = Θ_A(Z₁)²Θ_A(Z₂)²` (`mul_pow`); substitute `Θ_A(Z₂)² = Θ_B(Z₂)`; `ring`.
2. **Ratio.** The numerator is `J(Z₁)Θ_A(Z₂)²` and the denominator `Θ_A(Z₁)²Θ_A(Z₂)²`; cancel the non-zero
   `Θ_A(Z₂)²` (`mul_div_mul_right`). (If `Θ_A(Z₁) = 0` both sides are `x/0 = 0` in Lean's convention.)
3. **Degree 1.** `J` vanishes on `m1 τ` (S44's `schottkyVanishes_E8_D16_one`); `Θ_{D₁₆⁺}(m1 τ) = (E₄²)(τ)`
   (`siegelTheta_m1`, TauCeti's `thetaSeries_realModel_checkerboardPlusLattice_sixteen`), `Θ_{E₈}(m1 τ) = E₄(τ)`.
4. **ρ.** TauCeti's `E₄_ρ : E₄ ρ = 0` (the forced zero of a weight-4 form at the order-3 elliptic point) makes
   both `J(diag(Z₁, ρ))` and `Θ_{E₈}(diag(Z₁, ρ))` zero.

### S45 stage 6. Nielsen realisation in genus 1: orbit sums of lengths are minimised exactly at i and ρ (`tau-track/TauTrack/Systole/Convexity.lean`, 25 Nov 2026)

Statement. `ℓ₁ + ℓ_τ ≥ 2` with equality iff `τ = i`; `ℓ₁ + ℓ_τ + ℓ_{1+τ} ≥ 2√3` with equality iff `τ = ρ`.

1. **Formulas.** `ℓ_{(m,n)} = ((m + nx)² + (ny)²)/y` (`normSq_add_mul`), so the sums are `(1 + x² + y²)/y` and
   `(2 + 2x + 2x² + 2y²)/y`.
2. **Sums of squares.** Multiply by `y > 0`: `1 + x² + y² − 2y = x² + (y − 1)² ≥ 0`, and
   `2 + 2x + 2x² + 2y² − 2√3 y = 2(x + 1/2)² + 2(y − √3/2)² ≥ 0` (with `√3² = 3`); `nlinarith`.
3. **Equality.** Both squares vanish: `x = 0, y = 1` (the point `I`, by `UpperHalfPlane.ext`, `Complex.ext`) and
   `x = −1/2, y = √3/2` (`eq_rho_of`). Conversely evaluate at `I` and `ρ` (`norm_num`, `field_simp`).

### S45 stage 8. The Epstein zeta function as the smooth systole: soft minimum, tie count, forced critical points (`tau-track/TauTrack/Systole/Epstein.lean`, 25 Nov 2026)

Statement. `E*(τ, s) = ∑_{p ∈ ℤ²} ℓ_p(τ)^{−s}`; `E*(τ, s)^{−1/s} → sys(τ)` and `sys(τ)^s E*(τ, s) → #{p : ℓ_p = sys}` as
`s → ∞` (6 at ρ, 4 at i); `DE*(·, s) = 0` at i and ρ for every `s > 1`.

1. **The bridge.** `y^s‖cτ + d‖^{−2s} = (normSq(d + cτ)/y)^{−s}` by `norm_rpow_neg_two_mul` (S27), `Real.div_rpow`,
   `Real.rpow_neg`; reindex `ℤ² ≃ ℤ × ℤ`, `x ↦ (x 1, x 0)` (`vecPairEquiv`, `Equiv.tsum_eq`).
2. **Two bounds.** A shortest vector (`exists_lengthSq_eq_sys`) gives `sys^{−s} ≤ E*(s)` (`Summable.le_tsum`, terms
   `≥ 0`). For `s ≥ 2` and `p ≠ 0`, `ℓ_p ≥ sys` (`sys_le`) gives `ℓ_p^{−s} = ℓ_p^{2−s}ℓ_p^{−2} ≤ sys^{2−s}ℓ_p^{−2}`
   (`Real.rpow_le_rpow_of_nonpos`); the zero vector contributes 0; sum (`Summable.tsum_le_tsum`).
3. **The soft minimum.** Raise to `−1/s ≤ 0` (order reverses): `sys^{1−2/s}E*(2)^{−1/s} ≤ E*(s)^{−1/s} ≤ sys`. Both
   bounds tend to `sys` (`Real.continuousAt_const_rpow`, `2/s → 0`); squeeze
   (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`).
4. **The tie count.** `sys^s ℓ_p^{−s} = (sys/ℓ_p)^s`, which is `1` if `ℓ_p = sys` and tends to 0 if `ℓ_p > sys`
   (`tendsto_rpow_atTop_of_base_lt_one`); for `s ≥ 2` it is at most `(sys/ℓ_p)²` (`rpow_le_rpow_of_exponent_ge`), a
   summable bound (step 1 at `s = 2`). Dominated convergence for series (`tendsto_tsum_of_dominated_convergence`).
   At ρ and i the indicator sums over the explicit six and four vectors of `lengthSq_rho_eq_iff`,
   `lengthSq_I_eq_one_iff` (`tsum_eq_sum`).
5. **Invariance forces a critical point.** If `F ∘ m = F` near `z₀`, `m(z₀) = z₀`, `m′(z₀) = a`, then
   `L ∘ (a·) = L` for `L = DF(z₀)` (chain rule, `HasFDerivAt.unique`). With `w = v/(a − 1)`,
   `L v = L(wa) − L(w) = 0` when `a ≠ 1`.
6. **Differentiability.** On the disc of radius `y/2` about `z`, the derivative of each term is at most
   `(s/δ)·K‖(c, d)‖^{−2s}` (S27's `exists_epsteinFun_deriv`, Mathlib's `summand_bound_of_mem_verticalStrip`),
   summable for `s > 1`; `hasFDerivAt_tsum_of_isPreconnected`; then `ofComplex_apply_of_im_pos`.
7. **At i and ρ.** `m(w) = −w⁻¹` (`S`, `modular_S_smul`), derivative `(i²)⁻¹ = −1`; `m(w) = −(w + 1)⁻¹` (`ST`,
   `mul_smul`, `modular_T_smul`, `coe_vadd`), derivative `((ρ + 1)²)⁻¹`, and `Re (ρ + 1)² = 1/4 − 3/4 ≠ 1`. The
   fixed point `−(ρ + 1)⁻¹ = ρ` from `(ρ + 1)ρ = −1`. Invariance: `realEisenstein_smul`.

### S46 stage 1(a). Siegel's Φ in every degree: the limit formula (`tau-track/TauTrack/Siegel/SiegelPhiN.lean`, 26 Nov 2026)

Statement. For `F` of degree `n + 1` and `Z ∈ ℍ_n`, `F(diag(Z, i·max(t, 1))) → ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` as `t → ∞`; the
limit is bounded on `Im Z ≥ c·1` and has the transformation law of weight `k`.

1. **Blocks.** `⟨M, diag(Z, W)⟩ = ⟨M₁₁, Z⟩ + ⟨M₂₂, W⟩` (`Fintype.sum_sum_type`); with `W = it`, `⟨M₂₂, W⟩ = M_{∗∗}·it`, so the
   term is `a(M) e^{πi⟨M₁₁, Z⟩} e^{−π M_{∗∗} t}` (`term_pinch`).
2. **Zero corner.** `a(M) ≠ 0` gives `M` symmetric and positive semidefinite; `eᵀMe = 0` gives `Me = 0`
   (`dotProduct_mulVec_zero_iff`); symmetry gives the row; so `M = diag(M₁₁, 0)` (`eq_padZero_of_coeff_ne_zero`).
3. **Dominated convergence.** Pointwise limit: the term if `M_{∗∗} = 0`, else `0` (`M_{∗∗} ≥ 1`, `e^{−πM_{∗∗}t} → 0`); bound
   for `t ≥ 1`: the term at `t = 1` (`summable_norm_fourier`). `tendsto_tsum_of_dominated_convergence`.
4. **Reindex.** The limit sum is supported on the image of the injective `M ↦ diag(M, 0)` (step 2):
   `Function.Injective.tsum_eq`.
5. **Bound and transformation law.** `‖F‖ ≤ B` on `Im ≥ c·1` (`exists_bound_of_pos`) passes to the limit
   (`le_of_tendsto`); `F(diag(γZ, it)) = det(CZ + D)^k F(diag(Z, it))` (`restrict_smul`) passes to the limit
   (`tendsto_nhds_unique`).

### S46 stage 1(b). Siegel's Φ in every degree is a Siegel modular form (`tau-track/TauTrack/Siegel/SiegelPhiNForm.lean`, 26 Nov 2026)

Statement. For `F` of degree `n + 1` and weight `k`, `Z ↦ ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` is a Siegel modular form of degree
`n` and weight `k` (`SiegelModularForm.phi`).

1. **Entries of a positive semidefinite matrix.** The `2 × 2` principal submatrix at `(i, j)` (`PosSemidef.submatrix`)
   evaluated at `(1, s)` gives `0 ≤ A_ii + 2sA_ij + s²A_jj`; `s = ±1` gives `2|A_ij| ≤ A_ii + A_jj`; sum over `i, j`.
2. **Pairing.** `⟨M, Y⟩ = ⟨M, Y − c·1⟩ + c·tr M` and `⟨M, Y − c·1⟩ = tr(Mᵀ(Y − c·1)) ≥ 0` (`trace_mul_nonneg_of_posSemidef`).
3. **Symmetric part.** For symmetric `M`, `⟨M, Xᵀ⟩ = ⟨M, X⟩` (`Finset.sum_comm`), so `⟨M, (X + Xᵀ)/2⟩ = ⟨M, X⟩`; non-symmetric
   `M` have `a = 0`.
4. **Majorant.** On the open set `Im(symPart X) > c·1`: `‖D(term_M)‖ ≤ π|n|(πc/2)⁻¹ ‖a(diag(M, 0)) e^{πi⟨diag(M, 0), i(c/2)·1⟩}‖`
   (steps 1, 2, `mul_exp_neg_le`), summable by `summable_norm_fourier` composed with the injective `M ↦ diag(M, 0)`.
5. **Holomorphy.** `hasFDerivAt_tsum_of_isPreconnected` on a ball, as for theta series; then `extend_apply` and step 3.
6. **The form.** Transformation law and boundedness from stage 1(a); the slash identity as in `restrictLeft`.

### S46 stage 1(c). Φ is a ring homomorphism; `a_{ΦF}(M) = a_F(diag(M, 0))`; its kernel (`tau-track/TauTrack/Siegel/SiegelPhiNHom.lean`, 26 Nov 2026)

1. **Algebra.** `(F + G)(pinch) = F(pinch) + G(pinch)` etc. (`coe_add`, `coe_smul`, `coe_mul`, `coe_const`); `Tendsto.add`,
   `.const_mul`, `.mul`; `tendsto_nhds_unique` with `tendsto_phi`.
2. **Coefficients.** `coeff_eq_of_hasSum` for `ΦF` with `b(M) = a_F(diag(M, 0))`: non-symmetric `M` give non-symmetric
   `diag(M, 0)` (`isSymm_of_padZero`); summability at every `W` from `F`'s expansion at `diag(W, i)`, the terms being equal
   (`term_pinch` with corner 0); the slice at `Z + symOf x` is a value of `ΦF` (`slice_eq`).
3. **Cusp ⇒ 0.** `diag(M, 0)` is not positive definite (`dotProduct_mulVec_pos` fails at `e_last`).
4. **0 ⇒ zero-corner coefficients vanish.** Step 2 and `eq_padZero_of_coeff_ne_zero`.
5. **0 ⇒ cusp, given `CornerCompletion`.** `a(VᵀMV) = det(V)^k a(M)` (`coeff_conj`), `det V = ±1`, step 4.

### S46 stage 1(c′). Corner completion and `ker Φ = cusp forms` in every degree (`tau-track/TauTrack/Siegel/CornerCompletion.lean`, 26 Nov 2026)

1. **A kernel vector.** `det M = 0` gives `v ≠ 0`, `Mv = 0` (`exists_mulVec_eq_zero_iff`), so `N = ker M ≠ 0`.
2. **Smith normal form.** `N.smithNormalForm (Pi.basisFun ℤ ι)`: `bN i = aᵢ • bM (f i)`; rank `r > 0` (a basis indexed by
   `Fin 0` forces `N = 0`); `a₀ ≠ 0` (`Basis.ne_zero`); `a₀ • M u = 0` gives `M u = 0`, `u = bM (f 0)`.
3. **Unimodular matrix.** `b' = bM.reindex (swap (f 0) l)`, `b' l = u`; `V = (Pi.basisFun).toMatrix b'`,
   `U = b'.toMatrix (Pi.basisFun)`, `V * U = 1`; column `l` of `V` is `u`.
4. **Corner.** `(VᵀMV)_{ll} = ∑ᵢ V_{il}(MV)_{il} = uᵀ(Mu) = 0`.
5. **Positive semidefinite, not definite ⇒ singular** (`posDef_iff_det_ne_zero`, `RingHom.map_det`); then stage 1(c).

### S46 stage 2. Siegel's Φ on theta series in every degree (`tau-track/TauTrack/Siegel/SiegelPhiTheta.lean`, 26 Nov 2026)

1. **Degree one at `it`.** `thetaTerm x (it) = e^{−πt‖x₀‖²}` (trace of a `1 × 1` product, `I² = −1`).
2. **Limit 1.** `1 = ∑_x [x = 0]` (`tsum_ite_eq`); termwise limits `1` (`x = 0`) and `0` (`‖x₀‖ > 0`, `e^{−π max(t,1)‖x₀‖²} → 0`);
   bound for `t ≥ 1` by the term at `t = 1` (`summable_norm_thetaTerm`); `tendsto_tsum_of_dominated_convergence`.
3. **Φ.** `Θ(pinch Z t) = Θ(Z)·Θ(i·max(t, 1))` (`siegelTheta_fromBlocks`); `Tendsto.const_mul`; `phi_eq_of_tendsto`.

### S46 stage 3. The Schottky form as a cusp form (`tau-track/TauTrack/Schottky/CuspForm.lean`, 26 Nov 2026)

1. **The form.** `J⁽ⁿ⁾ = mcast (Θ_{E₈}·Θ_{E₈}) − Θ_{D₁₆⁺}` (TauCeti's `checkerboardPlusLattice 16`, even, unimodular, rank 16 via
   `isEven_realModel_iff`, `isUnimodular_realModel_iff`); values `schottkyForm` (`coe_sub`, `coe_mul`, `mcast_apply`).
2. **`ΦJ = J`.** `tendsto_phi` for `Θ_{E₈}` and `Θ_{D₁₆⁺}`, rewritten by `phi_thetaModularForm`; `Tendsto.mul`, `.sub`.
3. **`J⁽¹⁾ = 0`.** S44's `schottkyVanishes_E8_D16_one`.
4. **Cusp iff vanishing below.** `phi_eq_zero_iff_isCusp'` and step 2; degree 2 from step 3; degree 4 from the named
   degree-3 hypothesis.

### S46 stage 4. The split in Fourier coefficients (`tau-track/TauTrack/Schottky/FourierDictionary.lean`, 26 Nov 2026)

1. `⟨M, diag(Z₁, Z₂)⟩ = ⟨M₁₁, Z₁⟩ + ⟨M₂₂, Z₂⟩` (`Fintype.sum_sum_type`; the off-diagonal blocks of `diag(Z₁, Z₂)` are 0).
2. `hasSum_fourier` at `diag(Z₁, Z₂)`, rewritten by step 1: the expansion on the product locus.
3. Two indices with the same diagonal blocks give the same exponential (step 1).

### S46 stage 5. The minimal class on a product of elliptic curves; the four curves split (`tau-track/TauTrack/CyclesOnTori/MinimalClass.lean`, 26 Nov 2026)

1. **Square-zero binomial.** `(S + y)^{m+1} = S^{m+1} + (m + 1)S^m y` if `y² = 0` (induction on `m`, `linear_combination`).
2. **Elementary symmetric recursion.** `powersetCard (m+1) (insert a s) = powersetCard (m+1) s ∪ (powersetCard m s).image (insert a)`
   (`powersetCard_succ_insert`), disjoint, `insert a` injective on subsets of `s` (`erase_insert`); `prod_insert`.
3. **Main identity.** Induction on `s`: `(∑_{insert a s} x)^{m+1} = (S + x_a)^{m+1}`, steps 1–2, `(m+1)! = (m+1)·m!`.
4. **Top degree.** `powersetCard s.card s = {s}`.
5. **Four curves.** Each identity is a coordinate check in `Λ²ℤ⁴` (`funext`, `fin_cases`, `rfl`); independence from two
   coordinates.

### S46 stage 6(b). The reflection lines are gradient lines (`tau-track/TauTrack/Schottky/ReflectionLines.lean`, 26 Nov 2026)

1. **Chain rule at a fixed point.** `F ∘ m = F` near `z₀`, `m z₀ = z₀`: `DF(z₀) ∘ Dm(z₀)` and `DF(z₀)` are both derivatives of
   `F ∘ m` at `z₀` (`HasFDerivAt.comp`, `congr_of_eventuallyEq`), so they agree (`HasFDerivAt.unique`).
2. **Eigenvectors of `−1`.** `L(Rv) = L v` and `Rv = −v` give `L v = −L v`, so `2 L v = 0` and `L v = 0` (`smul_eq_zero`).
3. **`E*(−τ̄) = E*(τ)`.** `|c(−τ̄) + d| = |conj(−cτ + d)|` (`norm_conj`), `Im(−τ̄) = Im τ`; reindex the sum by `(c, d) ↦ (−c, d)`
   (`Equiv.tsum_eq`).
4. **The other two.** `−1 − τ̄ = T⁻¹(−τ̄)` (`modular_T_zpow_smul`), `1/τ̄ = S(−τ̄)` (`modular_S_smul`), and `realEisenstein_smul`.
5. **The lines.** `m(w) = −w̄` and `−1 − w̄` have derivative `−conj`, which sends `1` to `−1`; on `x = 0` and `x = −1/2` they fix
   `τ`. `m(w) = (w̄)⁻¹` has derivative `v ↦ v̄·(−τ̄⁻²)`; on `|τ| = 1`, `τ̄ = τ⁻¹`, so it sends `τ` to `−τ̄⁻¹ = −τ`. Steps 1–2 with
   `exists_hasFDerivAt_realEisenstein` (S45).

### S46 stage 6(b). The product locus as a reflection locus (`tau-track/TauTrack/Schottky/ProductLocusReflection.lean`, 26 Nov 2026)

1. **The reflection.** `D = diag(1, −1)`, `D² = 1`, `det D = (−1)^{|m|}` (`det_fromBlocks_zero₂₁`); `gU D D` acts by
   `Z ↦ DZD` (`smul_gU_val`), which negates the off-diagonal blocks (`fromBlocks_multiply`); fixed iff they vanish
   (`fromBlocks_inj`, `−X = X ↔ X = 0`).
2. **The law.** `F(DZD) = det(D)^k F(Z)` (`map_gU`). At a fixed point with `det(D)^k = −1`: `F = −F`, so `F = 0`; the same for any
   involutive `U` with `det U = −1` (the swap gives `Z₁₁ = Z₂₂` in genus 2).
3. **Coupling derivative.** If `det(D)^k = 1`, `extend F (DXD) = extend F X` for every square `X`: `symPart(DXD) = D symPart(X) D`,
   `IsSiegel` is preserved both ways (`D(DXD)D = X`), and step 2. `X ↦ DXD` is a continuous linear map (`Matrix.ofLinearEquiv`,
   `LinearMap.mulLeft`, `mulRight`); steps 1–2 of the previous outline at `diag(Z₁, Z₂)` in the direction `(0 B; C 0)`, which
   `D·D` negates.

### S46 stage 7(a). Φ does not see the matroid (`tau-track/TauTrack/Schottky/MatroidBlindness.lean`, 26 Nov 2026)

1. **The point.** `Z + i·s·B` is in `ℍ_n` for `s ≥ 0`, `B > 0`: symmetric (`transpose_map`), imaginary part `Y + sB > 0`
   (`map_add`, `PosDef.add_posSemidef`).
2. **The term.** `⟨M, Z + isB⟩ = ⟨M, Z⟩ + i s ⟨M, B⟩` (`fpair_add`, `fpair_smul`, `fpair M (cx Y) = rpair M Y`), so the term is
   `a(M) e^{πi⟨M, Z⟩} e^{−πs⟨M, B⟩}`.
3. **Positivity.** For `M ≥ 0` symmetric, `|M_ij| ≤ tr M` (`abs_le_trace_of_posSemidef`), so `tr M = 0` forces `M = 0`;
   `B ≥ c·1` (`exists_pos_posSemidef_sub`) gives `⟨M, B⟩ ≥ c·tr M > 0` for `M ≠ 0` (`le_rpair`).
4. **Limit.** Each term tends to `a(0)` at `M = 0` and to `0` otherwise (step 3, `exp(−πs r) → 0`); the terms at `t ≥ 0` are
   bounded by those at `t = 0` (`rpair_nonneg`), summable (`summable_norm_fourier`); `tendsto_tsum_of_dominated_convergence`,
   and `∑ (if M = 0 then … else 0) = a(0)` (`tsum_ite_eq`).

### S46 stage 8. The inverse limit of Φ, the theta cone, the genus of birth (`tau-track/TauTrack/Siegel/SiegelPhiTower.lean`, 26 Nov 2026)

1. **The tower.** `tower 0 = Fin 0`, `tower (m + 1) = tower m ⊕ Fin 1` (an `abbrev` by recursion), with `Fintype` and
   `DecidableEq` instances by the same recursion; so `SiegelModularForm (tower (m + 1)) k` is literally a form on
   `tower m ⊕ Fin 1` and `phi` applies.
2. **The limit.** The submodule of `∀ m, M_k^{(tower m)}` cut out by `ΦF_{m+1} = F_m`; closed under `0`, `+`, `•` by `phi_zero`,
   `phi_add`, `phi_smul`. `lift g` sends `v` to `(g_m v)_m`; `proj ∘ lift = g` by `rfl`; uniqueness by `LinearMap.ext`,
   `Subtype.ext`, `funext`.
3. **The cone.** `(Θ_L^{(tower m)})_m` is compatible by `phi_thetaModularForm` at `n = tower m`.
4. **Exactness.** `ker phiₗ = cuspSubmodule` by `phi_eq_zero_iff_isCusp'`.
5. **Birth.** `Φ(Θ_A − Θ_B) = ΦΘ_A − ΦΘ_B` (`map_sub` of `phiₗ`) `= Θ_A − Θ_B` one degree down; cusp iff `Φ = 0` iff equal
   (`sub_eq_zero`). Agreement in degree `m + 1` gives agreement in `m` (`congrArg phi`); induction on `m ≤ m'`
   (`Nat.le.rec`).

### S47 stage 2. Hodge classes on a complex torus as fixed points of the Deligne circle (`tau-track/TauTrack/HodgeStructures/DeligneCircle.lean`, 26 Nov 2026)

1. **Subalgebra.** `{x | ∀θ, map(h θ) x = x}`: closed under `+`, `·` and scalars because each `ExteriorAlgebra.map` is an
   algebra homomorphism (`map_add`, `map_mul`, `AlgHom.commutes`).
2. **A complex line.** `map(h θ)(ι u · ι Ju) = ι(cu + sJu) · ι(cJu − su)` (`map_apply_ι`, `J² = −1`); expand
   (`add_mul`, `mul_sub`, `smul_mul_smul_comm`), use `ι u · ι u = 0`, `ι Ju · ι Ju = 0` (`ι_sq_zero`) and
   `ι Ju · ι u = −ι u · ι Ju` (`ι_add_mul_swap`), and `c² + s² = 1`.
3. **A subtorus.** A list product of plane classes (`Subalgebra.list_prod_mem`).
4. **Four curves.** `J = Matrix.J (Fin 2) ℝ` (`J_squared`); `Je₁ = e₃`, `Je₂ = e₄`, `Je₄ = −e₂` by evaluation; each curve is
   `u ∧ Ju` for `u = e₁, e₂, e₁ + e₂, e₁ + e₄`.

### S47 stage 3(a). Classes of abelian subvarieties (`tau-track/TauTrack/CyclesOnTori/Subvarieties.lean`, 26 Nov 2026)

1. **Images.** Induction on the list: `map f (ι u · ι J_Au · rest) = ι fu · ι f(J_Au) · map f rest`, and `f(J_Au) = J_B(fu)`.
2. **Graphs.** `(J_A × J_B)(u, φu) = (J_Au, J_Bφu) = (J_Au, φJ_Au)`; `(J_A × J_B)² = −1` componentwise; then
   `subtorusClass_mem`.
3. **Sums.** `List.map_append`, `List.prod_append`.
4. **`AbCycles ⊆ Hodge`.** `Algebra.adjoin_le` with `subtorusClass_mem` on the generators.
5. **Axis curves.** `Matrix.J` sends `e_{inl k}` to `e_{inr k}` (evaluation); `ν_k ∧ ν_k = a b a b = a(ba)b = −a a b b = 0`
   (`ι_add_mul_swap`, `ι_sq_zero`); `x y z = z x y` for three vectors (two anticommutations), so even products commute.

### S47 stage 3(b). The minimal class in homology on `E_i^g` (`tau-track/TauTrack/CyclesOnTori/MinimalClassHomology.lean`, 26 Nov 2026)

1. **A commutative subalgebra.** The axis classes commute pairwise (stage 3(a)), so `Algebra.adjoin` of them is
   `IsMulCommutative` (`Algebra.isMulCommutative_adjoin`); `open scoped IsMulCommutative` makes it a `CommRing`.
2. **The identity inside.** S46's `pow_sum_eq_factorial_mul_esymm` and `pow_sum_eq_factorial_mul_prod` apply to the
   axis classes viewed in the subalgebra, which square to zero (`axisClass_mul_self`).
3. **Back to the exterior algebra.** Apply the algebra homomorphism `(axisAlg g).val` (`map_pow`, `map_sum`, `map_mul`,
   `map_natCast`).
4. **Hodge.** `axisAlg ≤ AbCycles ≤ Hodge` (`Algebra.adjoin_mono`, `axisClass_eq_subtorusClass`, `abCycles_le_hodge`).

### S47 stage 4. Divisors: the Riemann condition as circle-invariance (`tau-track/TauTrack/CyclesOnTori/Divisors.lean`, 26 Nov 2026)

1. **⇒.** At `θ = π/2` the circle is `J` (`cos(π/2) = 0`, `sin(π/2) = 1`).
2. **⇐.** `E(x, Jy) = E(Jx, J²y) = −E(Jx, y)` (Riemann type at `(x, Jy)`, `J² = −1`). Expand `E(cx + sJx, cy + sJy)` by
   bilinearity; the cross terms cancel and `c² + s² = 1` (`linear_combination`).
3. **Divisor algebra.** `Algebra.adjoin_le` on generators already in the Hodge subalgebra.
4. **The product polarisation.** `J e_{inl k} = −x_{inr k}`, `J e_{inr k} = x_{inl k}` by evaluating `Matrix.J`; termwise
   `ring` for both identities.

### S47 stage 5(b). The Weil classes are Hodge on their whole family (`tau-track/TauTrack/WeilClasses/Family.lean`, 26 Nov 2026)

1. **Trace kills the determinant.**
   - `det((1 + tR)A) = det(1 + tR)·det A`.
   - `det(1 + tR)` is the polynomial `det(1 + X·R)` at `t` (`RingHom.map_det` with `evalRingHom`).
   - Mathlib's `derivative_det_one_add_X_smul` gives its derivative at `0` as `tr R`; then `Polynomial.hasDerivAt`.
2. **The trace of a member.**
   - `J₀ = diag(i^p, (−i)^q)` squares to `−1` (`diagonal_mul_diagonal`).
   - `tr(PJ₀P⁻¹) = tr(P⁻¹PJ₀) = tr J₀ = i(p − q)` (`trace_mul_comm`, `nonsing_inv_mul`).
   - This is zero iff `p = q`, since `i ≠ 0`.
3. **The circle's determinant.**
   - `P(c + sJ₀)P⁻¹ = c + s·PJ₀P⁻¹` (`mul_nonsing_inv`), so `det_conj` reduces to `J₀`.
   - There `c + sJ₀` is diagonal with entries `c ± is = e^{±iθ}` (`exp_mul_I`, `ofReal_cos`, `ofReal_sin`).
   - So the determinant is `(e^{iθ})^p(e^{−iθ})^q = e^{i(p−q)θ}` (`exp_natCast_mul`, `exp_add`).
4. **Determinant one for all `θ` iff `p = q`.** If `p ≠ q`, take `θ = π/(p − q)`: the determinant is `e^{iπ} = −1`
   (`field_simp`, `exp_pi_mul_I`).
5. **The Weil form.**
   - `ω(gv) = det g · ω(v)` (`Basis.det_comp`, `det_toLin'`).
   - Stage 2's `deligneCircle` of the underlying real map is the matrix `cos θ + sin θ·J` (`Complex.real_smul`).
   - So `ω` is fixed iff `det h(θ) = 1`: evaluate at the standard basis for ⇒ (`Basis.det_self`).
   - The real and imaginary parts follow by `Complex.ext_iff`.

### S47 stage 1(d). Every even unimodular lattice of rank 24 forces 691 (`tau-track/TauTrack/Schottky/LatticeCongruence24.lean`, 26 Nov 2026)

1. **TauCeti's identity.** `Θ_L = E₁₂ + (r_L(2) − 65520/691)Δ` for `L` even, unimodular, of rank 24 (Sturm bound in
   weight 12), read at `qᵐ`: `r_L(2m) = (65520/691)σ₁₁(m) + (r_L(2) − 65520/691)τ(m)`
   (`representationNumber_two_mul_of_finrank_eq_twenty_four`). Replace the complex coefficient of `Δ` by the integer
   `ramanujanTau m` (`ramanujanTau_spec`).
2. **Clear the denominator.** Multiply by 691 in `ℂ` (`push_cast`, `ring`) and cast back:
   `691(r − r₂t) = 65520(s − t)` in `ℤ` (`int_identity`).
3. **Read it twice.** `gcd(691, 65520) = 1` (`Int.isCoprime_iff_gcd_eq_one`, `norm_num`), so
   - mod 691: `691 ∣ 65520(s − t)` gives `691 ∣ s − t` (`IsCoprime.dvd_of_dvd_mul_left`);
   - mod 65520: `65520 ∣ (r − r₂t)·691` gives `65520 ∣ r − r₂t` (`IsCoprime.dvd_of_dvd_mul_right`).
4. **Leech.** TauCeti's `representationNumber_leechLattice_two_mul` is the case `r₂ = 0`. Then `65520 ∣ r_Λ(2n)` by step 3,
   and `τ ≤ σ₁₁` by `omega` from `691·r = 65520(s − t)` with `r ≥ 0`.

### S47 stage 6. The monodromy fixes a subtorus class iff `N` preserves the subtorus (`tau-track/TauTrack/CyclesOnTori/Degenerations.lean`, 26 Nov 2026)

1. **Top-degree alternating maps scale by the determinant.** For `f : W [⋀^Fin k]→ₗ P`, `dim W = k`, test against every
   linear functional `φ` (`Module.forall_dual_apply_eq_zero_iff`). `φ ∘ f` is scalar, so it equals `c·det_b`
   (`AlternatingMap.eq_smul_basis_det`), and `det_b(g ∘ v) = det g · det_b v` (`Basis.det_comp`).
2. **Unipotent determinant.** If `M² = 0` then `−M` is nilpotent, its characteristic polynomial is `Xⁿ`
   (`IsNilpotent.charpoly_eq_X_pow_finrank`), and evaluating at 1 gives `det(1 + M) = 1` (`LinearMap.eval_charpoly`).
3. **`⇐`.** If `w` is dependent, both sides are 0 (`AlternatingMap.map_linearDependent`). Otherwise, with
   `b = Basis.span hw`, restrict `T = 1 + N` and `N` to `W` (`LinearMap.restrict`). Write `ιMulti ∘ T ∘ w` as
   `f(T|_W ∘ b)` with `f = ιMulti ∘ W.subtype`, and apply steps 1 and 2.
4. **Non-vanishing.** Mathlib's `ιMulti_family_linearIndependent_field` at the family member indexed by the identity
   embedding (`ofFinEmbEquiv`, `Equiv.symm_apply_apply`) gives `ιMulti w ≠ 0` for independent `w`. Then
   `v ∧ ιMulti w = 0` forces `v ∈ span w`: otherwise `Fin.cons v w` is independent (`LinearIndependent.finCons`), and
   `ιMulti_succ_apply` gives a contradiction.
5. **`⇒`.** `w_j ∧ ιMulti w = 0` (a repeated vector, `map_eq_zero_of_eq`). Apply `Λ(T)` (`map_mul`, `map_apply_ι`, the
   hypothesis), expand `Tw_j = w_j + Nw_j`, and conclude by step 4.
6. **Instances.** Membership through `Fin.forall_fin_two` and `subset_span`. Non-membership through
   `mem_span_range_iff_exists_fun`: two coordinates force both coefficients to 0, and a third gives `1 = 0`.

### S47 stage 7(d). Intersection numbers on `E × E` as wedges (`tau-track/TauTrack/CyclesOnTori/Intersections.lean`, 26 Nov 2026)

1. **Alternating maps are determinants.** For `f : W [⋀^Fin k]→ₗ P` and a basis `b` of `W`, `f(v) = det_b(v) · f(b)`:
   test against every functional `φ`; `φ ∘ f = (φ ∘ f)(b) · det_b` (`AlternatingMap.eq_smul_basis_det`).
2. **The orientation.** `basisC` is the standard basis reindexed by `complexOrder = (e₁, e₃, e₂, e₄)`
   (`Basis.reindex`); `ω = ιMulti basisC`. So every 4-fold wedge is `det_{basisC}(v) · ω`, and `ω ≠ 0` by stage 6's
   `ιMulti_ne_zero_of_linearIndependent`.
3. **Products.** `ιMulti 2 u * ιMulti 2 w = ιMulti 4 (u ++ w)` (`ιMulti_apply`, associativity).
   `det_{basisC}(v)` is the matrix `v j (complexOrder i)` (`Basis.det_apply`, definitional).
4. **The determinant.** `Matrix.det_succ_row_zero` twice with `Fin.sum_univ_succ` and `Pi.single_apply`; `ring` gives
   `(a − c)² + (b − d)²`, and `1` for `0 × E` against a graph.
5. **Hodge.** `J(e₁ + a e₂ + b e₄) = e₃ − b e₂ + a e₄` (`J4_e₁`, `J4_e₂`, `J4_e₄`, `module`), so `Γ_φ = v ∧ Jv` and
   `planeClass_mem` applies.
6. **Hodge index.** Expand `D_φ · D_ψ` bilinearly (`mul_sub`, `sub_mul`, `smul_mul_assoc`, `mul_smul_comm`), rewrite
   each product by step 4, and close with `module`: `−2(ac + bd)`.

### S47 stage 7(c). The projection formula and `T(E_i × E_{Ni}) = T(E_i × E_i)(N)` (`tau-track/TauTrack/CyclesOnTori/Isogenies.lean`, 26 Nov 2026)

1. **Top degree.** `map g ω = ιMulti (g ∘ basisC) = det g · ω` (`map_apply_ιMulti`, stage 6's
   `alternatingMap_comp_eq_det_smul`).
2. **`Λ⁴ = ℝω`.** `⋀⁴ = span(range ιMulti 4)` (`ιMulti_span_fixedDegree`), and each `ιMulti 4 v = det · ω`
   (`Submodule.span_le`, `mem_span_singleton`). A product of two elements of `⋀²` lies in `⋀² · ⋀² = ⋀⁴`
   (`Submodule.mul_mem_mul`; `pow_add` on `(range ι)^n`, definitional).
3. **Projection formula.** `map g x · map g y = map g (x y) = map g (c ω) = c det g · ω` (`map_mul`, `map_smul`, step 1).
4. **The isogeny.** `isogN N = toLin' (diagonal (update 1 (inr 1) N))`; `det = N` (`det_toLin'`, `det_diagonal`); on
   basis vectors `diagonal_mulVec_single`, `Pi.single_smul`, `update_self` / `update_of_ne`.
5. **`T(B)`.** Expand `(e₃₄ − e₁₂)²` (`sub_mul`, `mul_sub`); two-planes sharing a vector multiply to 0
   (`map_eq_zero_of_eq` on `ιMulti 4`); `e₃₄ e₁₂ = e₁₂ e₃₄ = −ω` by the 4×4 determinant (`det_succ_row_zero`);
   `module` gives `2ω`.
6. **`T(A)` from `T(B)`.** Take `c` with `t(A)² = cω` (step 2); push forward: `(N t(B))² = N c ω` (step 3,
   `map_isogN_transOne`), i.e. `N² · 2 = N c` (`smul_omegaC_injective`), so `c = 2N` for `N ≠ 0`
   (`mul_left_cancel₀`).

### S47 stage 8(a). The discriminant of a Weil sixfold (`tau-track/TauTrack/WeilClasses/Discriminant.lean`, 26 Nov 2026)

1. **Clearing denominators.** `x = num/den`: `Rat.mul_den_eq_num`; set `a = x.num·y.den`, `b = y.num·x.den`,
   `c = x.den·y.den`; `push_cast`, rewrite, `linear_combination (x.den·y.den)² · h`.
2. **Descent for `p ≡ 3 mod 4`.** Strong induction on `|c|`. Cast `a² + b² = pc²` to `ZMod p` (`ZMod.natCast_self`):
   `a² = −b²`. If `b ≠ 0` this contradicts `ZMod.mod_four_ne_three_of_sq_eq_neg_sq'`; so `b = 0`, then `a = 0`
   (`ZMod.intCast_zmod_eq_zero_iff_dvd`). Write `a = pa'`, `b = pb'`; cancel `p` (`mul_left_cancel₀`):
   `c² = p(a'² + b'²)`, so `p ∣ c` (`Prime.dvd_of_dvd_pow`); `c = pc'`, cancel `p²`: `a'² + b'² = pc'²`, and
   `|c'| < |c|` (`Int.natAbs_mul`, `nlinarith`).
3. **Split / non-split.** `IsSplitSixfold d := ∃ x y, −d = x² + y²`; witnesses `(1, 0)`, `(1, 1)`; `−3` from step 2 with
   `p = 3`. Determinants of the diagonal forms by `det_diagonal`, `Fin.prod_univ_succ`.
4. **`ℚ(√−3)`, `[−2]`.** Same descent mod 3: `a² ≡ 2c²` forces `a ≡ c ≡ 0` (`decide` on `ZMod 3`), then `3 ∣ b`, then
   divide by 9.
5. **Invariance.** `det_mul` twice, `det_conjTranspose`, `ring`.

### S47 stage 8(b). The open character of `X^6_{44}` (`tau-track/TauTrack/FermatVarieties/Sixfold44.lean`, 26 Nov 2026)

1. **Character.** `mem_fermatChars` (S42), then `decide` on the eight entries and the sum in `ZMod 44`.
2. **Shioda's criterion.** `∀ t : ZMod 44, Coprime t.val 44 → charLevel (t • χ) = 4`: `decide` over the 44 residues.
3. **Sub-tuples.** `IsHodgeSub44 a S := ∀ t unit, ∑_{i∈S} (t aᵢ).val = 22·#S`, decidable; `decide` over all
   `S : Finset (Fin 8)` (with `maxRecDepth`), giving `S = {7}` or `S = univ.erase 7`.
4. **Stabiliser.** For each unit `t ≠ 1` some entry of `tξ₄₄` is not an entry of `ξ₄₄`: `decide`.
5. Sanity: a false variant (`S = {7}` only) is rejected by `decide`.

### S47 stage 8(c). The integral wall (`tau-track/TauTrack/CyclesOnTori/DividedPowers.lean`, 26 Nov 2026)

1. **Divided powers.** Induction on the index set (`Finset.induction_on`, generalising `a`, `b`). Empty set:
   `e₀ = 1`, `e_{m+1}(∅) = 0`. Insert `c ∉ s`: the cases `a = 0` or `b = 0` are `simp`; otherwise expand
   `e_{a+1}(s ∪ c) = e_{a+1}(s) + x_c e_a(s)` (`esymmF_insert`) three times, apply the hypothesis to `(a+1, b+1)`,
   `(a, b+1)`, `(a+1, b)`, use `x_c² = 0` and Pascal `C(n+2, a+1) = C(n+1, a) + C(n+1, a+1)` (`Nat.choose_succ_succ`);
   `linear_combination`.
2. **On `E_i^g`.** Apply 1 in the commutative subalgebra `axisAlg g` (stage 3(b)) and map down by `Subalgebra.val`.
3. **`(mγ)^k`.** `mul_pow`, then `pow_sum_eq_factorial_mul_esymm` (S46).
4. **Bézout.** `Nat.gcd_eq_gcd_ab` writes `gcd(a, b) = a·A + b·B` in `ℤ`; cast to `R` (`Int.cast_natCast`); the element
   is `A • (a y) + B • (b y)`, in `S` by `zsmul_mem`, `add_mem`.
5. **Closure.** `(mγ)^{k}` lies in `S` for `k ≥ 1` by induction (`pow_succ`, closure under products); by 3 it is
   `m^k k!·e_k`; with `c!·e_k ∈ S`, apply 4.
6. **The gcds.** `decide` (the kernel evaluates `Nat.gcd` and small factorials).

### S47 stage 9(a). No cusp forms of weight 8 ⟹ `J = 0` (`tau-track/TauTrack/Schottky/NoCuspForms.lean`, 26 Nov 2026)

1. **Degree types.** `Deg 0 = Fin 1`, `Deg (m+1) = Deg m ⊕ Fin 1` (reducible), with `Fintype` and `DecidableEq`
   instances by the same recursion (`inferInstanceAs` on the sum), so S46's `isCusp_schottky_iff` applies with
   `n := Deg m` and its conclusion is about `Deg (m + 1)` definitionally.
2. **Induction.** `m = 0`: `schottky_one` (TauCeti). Step: the hypothesis for `j < m` gives `J(Deg m) = 0`; then
   `isCusp_schottky_iff.2` makes `J(Deg (m+1))` a cusp form, and `NoCuspForms (Deg (m+1)) 8` sends it to 0.
3. **Degrees 2, 3, 4.** Specialise 2 (`omega` to enumerate `j < 2`); `J⁽⁴⁾` cusp is `isCusp_schottky_iff.2` of
   `J⁽³⁾ = 0`.
4. **Birth.** If `J(Deg m) = 0` and `J(Deg (m+1)) ≠ 0`, a hypothesis `NoCuspForms (Deg (m+1)) 8` would kill the cusp
   form `J(Deg (m+1))`: contradiction.

### S47 stage 9(c). The 691 congruence in degree 4, through Kohnen's lift (`scripts/numerics/eisenstein_691.py`, 26 Nov 2026)

Script-level with a `[hand]` argument; the inputs are sources (Cohen 1975, Kohnen 1980 and 2001, Siegel–Weil).
1. **Weight 13/2.** `M⁺_{13/2}` has dimension 2 (`= dim M₁₂`). `e = E₆(4z)θ(z)` lies in it (its exponents `4m + n²` are
   `0, 1 mod 4`), and so do `g` (`Δ`'s partner) and Cohen's `H_{13/2}`. Matching `q⁰, q¹`:
   `H_{13/2} = ζ(−11)·e − (3/65)·g`, since `H(6, 0) = ζ(−11) = 691/32760` and `H(6, 1) = ζ(−5) = −1/252 = 2ζ(−11) + β`.
2. **Mod 691.** `ζ(−11) ≡ 0` and `−3/65 ≡ −1/252` (`3·252 = 65 + 691`), so `H(6, N) ≡ −c(N)/252` for all `N`.
3. **Linearity of the lift.** Kohnen's formula `f ↦ L_f(T) = Σ_{a ∣ f_T} a⁵ φ(a; T) f(D_{T,0}(f_T/a)²)` is linear in `f`.
   Thm 21: `E₈^{(4)} = P·L_H` with `P = 4/(ζ(−7)ζ(−13)ζ(−11)) = −377395200/691`. Stage 9(b): `J = −43008·L_g`.
4. **The split of `P·L_H`.** `P·ζ(−11) = 4/(ζ(−7)ζ(−13)) = −11520` (no 691), and `P·(−3/65)·L_g = −(405/691)J` because
   `377395200·3/65 = 405·43008`. So `E₈^{(4)} = −11520·L_e − (405/691)J` and `691E₈^{(4)} ≡ −405J (mod 691)`.
5. **Agreement with Siegel–Weil.** S46: `E₈^{(4)} = θ_{E₈⊕E₈} − w₂J`, `w₂ = 405/691`. Comparing with 4,
   `θ_{E₈⊕E₈} = −11520·L_e` on positive `T`; checked exactly at the six root Gram matrices.

### S48 stage 1(b). Heegner points on 11a1 and the rational points on its twists (`tau-track/TauTrack/BirchSwinnertonDyer/HeegnerPoints.lean`, 26 Nov 2026)

1. **On the curve.** TauCeti's `equation_curve11a2_iff` turns "lies on `E_R`" into `y² + y = x³ − x² − 10x − 20` in
   any commutative ring `R`. For each point the difference of the two sides is an explicit multiple of the relation:
   `(16 − ω)(ω² − ω + 2)`, `(19 − s)(s² + 2)`, `(92 − 8s)(s² + 19)`, `(−592 − 64s)(s² + 43)`. One
   `linear_combination` each.
2. **The orders.** In `QuadraticAlgebra ℤ a b`, `ω·ω = ⟨a, b⟩` (`omega_mul_omega_eq_mk`); `ext` and `simp` give the
   relation, and 1 applies.
3. **The twist.** `heegnerTwist D := curve11a2.quadraticTwistOf 0 (−D)`; TauCeti's coefficient lemmas give
   `⟨0, −4D, 0, −160D², −1264D³⟩` (`1264 = 20·64 − 16`). The equation lemma follows as for `E`.
4. **The twist map.** With `U = 4Dx`, `V = 4Ds(2y + 1)`:
   `V² − (U³ − 4DU² − 160D²U − 1264D³) = 64D³·(E's equation) + 16D²(2y + 1)²·(s² − D)`.
5. **Minus parts.** For `y = −1/2 + ts`: `y² + y − (x³ − x² − 10x − 20) = t²(s² − D) + (Dt² − (x³ − x² − 10x − 79/4))`,
   and the last bracket is a rational identity checked by `norm_num`. The twist map gives `V = 8Dt·s² = 8D²t`.
6. **Twist points.** Four rational identities, by `norm_num`.

Not proved: (HU) `P_D = φ(τ_D)` `[S48 stage 1, script]`; `Q_D = P_D − c(P_D)` in the group law
`[S48 stage 1, script]`; infinite order `[S48 stage 1(c), next]`.

### S48 stage 1(c). The twist points have infinite order (`tau-track/TauTrack/BirchSwinnertonDyer/HeegnerInfiniteOrder.lean`, 26 Nov 2026)

Follows TauCeti's `MordellWeil/WorkedExamples/Curve37a1.lean`, generalised from the point `(0, 0)` to any integral
point of any integral model.
1. **The model.** `twistModel D = ⟨0, −4D, 0, −160D², −1264D³⟩` equals `heegnerTwist D`; `Δ = −11⁵(4D)⁶` by `ring`.
2. **Reduction of an integral point.** At a prime `v ∋ p` of `ℤ`: the residue field has characteristic `p`; the
   reduced integral model is `(W mod p)` base-changed along `ZMod p → k` (`map_integralModel_baseChange_eq_map`); an
   integer `n` has valuation `≤ 1` and residue `(n : k)` (it is the image of `n` in the valuation subring). So
   `reductionHom` sends `(a, b)` to `((a : k), (b : k))` (`reductionHom_some_of_valuation_le_one`).
3. **Transport of the finite computation.** `m·(a, b) = O` over `ZMod p` maps along `ZMod p → k`
   (`Point.mapAlong_zsmul`), giving `m·reductionHom(P) = O`.
4. **The certificate.** Good reduction at `p`, `q` from `IsCoprime p Δ` (`isElliptic_integralModel_baseChange`); then
   TauCeti's `not_isOfFinAddOrder_of_coprime`.
5. **Coprimality to `Δ`.** `p` coprime to `2·11·|D|` gives `p` coprime to `−11⁵(4D)⁶` (`isCoprime_Δ`).
6. **The four points.** Nonsingularity over `ℚ` by `norm_num`; over `ZMod p` and the multiples `m·P = O` by
   `decide +kernel`.
7. **Rank.** A point of infinite order with Mordell–Weil gives `finrank > 0`; `rw` along
   `heegnerTwist D = twistModel D`.

Not proved: the group isomorphism between the twists by `D` and `c²D` `[S48 stage 1, open problems]`; the group-law
link from `P_D` to the twist point `[S48 stage 1, open problems]`; (HU) `[S48 stage 1, blocked: no uniformisation]`.

### S48 stage 2. The Abel–Jacobi curve class is Hodge for every `Z` (`tau-track/TauTrack/CyclesOnTori/AbelJacobiClass.lean`, 26 Nov 2026)

1. **Bivectors.** `bivec S = Σ_i e_i ∧ Se_i`. Expand `Ae_i = Σ_a A_{ai}e_a` (`mulVec_single_one_eq_sum`), swap the two
   sums, and collect `Σ_i A_{ai}·(AS)e_i = (ASAᵀ)e_a`. This is `map_bivec : Λ(A)(bivec S) = bivec(ASAᵀ)`.
2. **`bivec J = 2γ`.** Split the sum over `n ⊕ n`; `Je_{inl k} = e_{inr k}`, `Je_{inr k} = −e_{inl k}`; and
   `−(y ∧ x) = x ∧ y` (`ι_add_mul_swap`).
3. **The circle is symplectic.** From `MᵀJM = J`, Mathlib's `SymplecticGroup.mem_iff'` and `mem_iff` give `MJMᵀ = J`;
   multiplying by `M` and using `M² = −1` gives `JMᵀ = −MJ`. Expanding
   `(c + sM)J(c + sMᵀ) = c²J + cs(JMᵀ + MJ) + s²MJMᵀ = (c² + s²)J = J`.
4. **`γ` is Hodge.** `deligneCircle M θ` is the matrix `cos θ + sin θ·M`; by 1 and 3 it fixes `bivec J = 2γ`; divide
   by 2.
5. **Every `Z`.** `siegelJ Z = complexStructure (Re Z) (Im Z)` satisfies both hypotheses (`complexStructure_mul_self`,
   `transpose_mul_J_mul_complexStructure`, from the Siegel track).
6. **Divided powers.** S47's `γ^d = d!·e_d(ν)` is an identity in the exterior algebra, independent of the complex
   structure; the Hodge classes form a subalgebra over `ℝ`, so `e_d = γ^d/d!` is Hodge.

Not proved: Poincaré's formula and that `γ` is the class of a curve `[S48 stage 2, named input]`.

### S48 stage 3(b). The exterior algebra as a spinor module (`tau-track/TauTrack/WeilClasses/SpinorModule.lean`, 26 Nov 2026)

TauCeti's `spinAction` (`RepresentationTheory/Spin/Polarization/`) is the general theory; this is the split case
written on `ExteriorAlgebra R M` itself.
1. **Generators.** `c(d, v) = (v ∧ ·) + (d ⌟ ·)`, linear in `(d, v)`; the contraction is Mathlib's
   `CliffordAlgebra.contractLeft` for the zero form.
2. **The Clifford relation.** `c(p)(c(p)x) = v ∧ v ∧ x + v ∧ (d ⌟ x) + d ⌟ (v ∧ x) + d ⌟ d ⌟ x`. The first and last
   terms vanish (`ι_sq_zero`, `contractLeft_contractLeft`), and `d ⌟ (v ∧ x) = d(v)x − v ∧ (d ⌟ x)`
   (`contractLeft_ι_mul`). What is left is `d(v)x`.
3. **The module.** `CliffordAlgebra.lift` on 1 and 2.
4. **The anticommutator.** Polarise 2 at `p + q`.
5. **Annihilators.** Apply 2 and 4 to a spinor killed by `c(p)` (and `c(q)`).
6. **The vacuum.** `c(d, v)1 = v` (`contractLeft_one`), and `ι` is injective.
7. **`1 + a ∧ b`.** With `v = d(b)a − d(a)b`: `v ∧ (1 + a ∧ b) = v` (as `a ∧ a ∧ b = b ∧ a ∧ b = 0`), and
   `d ⌟ (a ∧ b) = d(a)b − d(b)a = −v`.

Not proved: maximality of the annihilators, the general `exp(B)`, the half-spin splitting on this model, the
comparison with TauCeti's `spinAction (hyperbolic _)` `[S48 stage 6 or not on the roadmap]`.

### S48 stage 4. The isogeny cycles on `E_i × E_i` (`tau-track/TauTrack/CyclesOnTori/IsogenyCycles.lean`, 26 Nov 2026)

1. **`D_φ` is linear.** Write `Γ_φ = (e₁ + ae₂ + be₄) ∧ (e₃ − be₂ + ae₄)` and expand. The terms of degree 0 and 2 in
   `(a, b)` are `e₁ ∧ e₃` and `(a² + b²)e₂ ∧ e₄` (using `e₂ ∧ e₂ = e₄ ∧ e₄ = 0`, `e₄ ∧ e₂ = −e₂ ∧ e₄`), which `D_φ`
   removes. What is left is linear in `(a, b)`; `module` checks it.
2. **Norm `n`.** `gaussNorm n` filters a box `[−n, n]²`; membership is `a² + b² = n` because `|a| ≤ a²` for integers.
   The set is stable under negation, so the sums of `a` and of `b` are their own negatives.
3. **`[T_n]`.** `Γ_φ = Γ₀ + n·V + (aD₁ + bD_i)` on the set; sum and use 2.
4. **Intersections.** From 3 and S47's table: `Γ₁ · Γ₀ = 1`, `Γ₁ · V = 1`, `Γ₀ · Γ₀ = V · V = 0`, `Γ₀ · V = 1`.
5. **`r₂`.** Kernel evaluation of the finite sets.

### S48 stage 5(a). A point of a torus as an extension (`tau-track/TauTrack/MixedHodge/PointExtension.lean`, 26 Nov 2026)

1. **The model.** `E_z` is `H × ℤ` with period map `p_z(h, n) = p(h) − n·z`. An isomorphism of extensions fixes `H`,
   induces the identity on `ℤ`, and satisfies `p_{z′} ∘ φ = p_z`.
2. **Classification.** (⇒) `φ(0, 1) = (μ, 1)`; the period maps at `(0, 1)` give `p(μ) − z′ = −z`. (⇐) The shear
   `(h, n) ↦ (h + nμ, n)` with `p(μ) = z′ − z`; `abel` checks the period maps.
3. **Hodge class iff trivial.** `p_z(h, 1) = 0` is `p(h) = z`.
4. **Classes.** `extClass` is the quotient map `L → L/p(H)`; equality in a quotient is membership of the difference.
5. **Baer sum.** `p(h) − nz + p(h′) − nz′ = p(h + h′) − n(z + z′)`.
6. **Filtration.** If `φ = id` on `H_ℂ`, `P′ = P` on `H_ℂ` and `P` maps `H_ℂ` onto `L`: given `x`, pick `h ∈ H_ℂ` with
   `P h = P x`; then `x − h ∈ ker P`, so `P′φ(x) = P′φ(h) = P h = P x`.
7. **Level 11.** `p` is the inclusion of the period group, whose range is the group itself; S35(g) says `k·I₀` is a
   period iff `5 ∣ k`. Order exactly 5: `5·[I₀] = 0` and `[I₀] ≠ 0`, with 5 prime.

### S48 stage 5(b). Extensions on TauCeti's `MixedHodgeStructure` (`tau-track/TauTrack/MixedHodge/Extension.lean`, 26 Nov 2026)

1. **`g(W_k) = W_k`.** `g x = (g x − x) + x` gives `⊂`. For `⊃`: `W_m = 0` for some `m`; induct upwards. Given
   `x ∈ W_{n+1}`, `w = g x − x ∈ W_n = g(W_n)`, so `w = g w′`, and `g(x − w′) = x`.
2. **The bigrading moves.** Independence passes through the order isomorphism `U ↦ g(U)`; the formulas for `W_k`
   and `F^p` are images of sums; the conjugation condition is the computation
   `conj(gx) = gy + (w + conj(gx − x) − (gy − y))`.
3. **`twist`.** `ofIsHodgeBigrading` with the bounds of `X` (`g` is onto, and `g(0) = 0`).
4. **The shear.** `(s_ζ − 1)(x, c) = (cζ, 0)`. In `W_k(X × ℤ(m)) = W_kX × W_kℤ(m)`: for `k < −2m` the second factor is
   0, so `c = 0`; for `k ≥ −2m`, `ζ ∈ W_{−2m−1} ⊂ W_{k−1}`.
5. **`F` of the extension.** `x ∈ s_ζ(S)` iff `s_ζ⁻¹x ∈ S`, and `s_ζ⁻¹(x, c) = (x − cζ, c)`; `F^pℤ(m)` is everything
   for `p ≤ −m` and 0 above.
6. **Shears.** (⇒) apply to the lift `(ζ, 1) ∈ F^{−m}`. (⇐) `(x + cμ) − cζ′ = (x − cζ) − c(ζ′ − ζ − μ)`, and
   `F^{−m} ⊂ F^p` for `p ≤ −m`; for `p > −m`, `c = 0`.
7. **The link.** `ζ′ − ζ − ι(μ) ∈ F^{−m}` is `[ζ′] − [ζ] = p(μ)` in the quotient; then `exists_isExtIso_iff`.
8. **Morphisms.** The complex extensions of `inl`, `snd` are TauCeti's `inl_toLinearMap`, `snd_toLinearMap`; then 5.
9. **Rational splitting.** `0 − ζ + l/n = −(1/n)(nζ − l)`.
10. **Siegel.** `siegelHodgeStructure Z` has weight `1 = −2·(−1) − 1`, and `W₁ = ⊤` for a pure structure.

### S48 stage 6(b). The pure spinor `exp(ω)` and `Λ^{2n}W = Ωⁿ/n!` (`tau-track/TauTrack/WeilClasses/PureSpinor.lean`, 26 Nov 2026)

1. **`δ ⌟ exp(ω) = (δ ⌟ ω) ∧ exp(ω)`.** Induction on the list of pairs. With `δ ⌟ s = m ∧ s`, expand
   `δ ⌟ (s + a ∧ b ∧ s)` by `δ ⌟ (v ∧ x) = δ(v)x − v ∧ (δ ⌟ x)` twice; the target expands to the same four terms once
   `b ∧ a ∧ b ∧ s = 0`, `a ∧ a ∧ b ∧ s = 0` and `m ∧ a ∧ b ∧ s = a ∧ b ∧ m ∧ s` are used; `module` matches them.
2. **Annihilator.** `c(δ, −δ ⌟ ω)exp(ω) = −(δ ⌟ ω) ∧ exp(ω) + δ ⌟ exp(ω) = 0`.
3. **Isotropy.** `δ(δ′ ⌟ ω) = Σ δ′(a_i)δ(b_i) − δ′(b_i)δ(a_i)`, antisymmetric in `(δ, δ′)`.
4. **A symplectic basis.** `δ ⌟ Σ x_i ∧ y_i = Σ δ(x_i)y_i − δ(y_i)x_i` (induction on `n`); the dual vectors pick out one
   term.
5. **`η`.** Componentwise: `η²(δ, x) = (−g(d·fδ), d·f(−gx)) = −d(δ, x)`; `Q(η(δ, x)) = −d·(gx)(fδ) = d·δ(f(gx)) = d·δ(x)`
   by skewness; on the graph, `(tδ, d·fδ) = t(δ, −t·fδ)` because `−t² = d`.
6. **Top power.** The `a_i ∧ b_i` commute pairwise and square to zero, so they generate a commutative subalgebra;
   S46's `(Σ x_i)ⁿ = n!·∏ x_i` holds there, and the product over `Fin n` is the list product.
7. **`weil_top`.** `(p − ts) ∧ (q + tr) = p ∧ q + t(p ∧ r + q ∧ s) + t²(r ∧ s)` (two sign changes); sum over `i` and
   apply 6.

### S48 stage 7(a). `τ(n) ≡ a_n (mod 11)` (`tau-track/TauTrack/EtaQuotients/Congruence11.lean`, 26 Nov 2026)

1. **The series.** `deltaSeries = X·P²⁴` in `ℤ⟦X⟧`, `P` Euler's pentagonal series. `Rep` is closed under products, so
   `deltaSeries` represents `q·(∏(1 − qⁿ))²⁴` on the unit disc.
2. **`Δ`.** Mathlib: `Δ(z) = q∏(1 − qⁿ)²⁴`; the product of the 24th powers is the 24th power of the product
   (multipliable). A function with an absolutely convergent expansion in `q` has that expansion as its
   `q`-expansion (uniqueness, applied to the cusp form `Δ`). So the `n`-th coefficient of `Δ` is that of `deltaSeries`.
3. **`τ`.** `ramanujanTau n` was defined as the integer equal to that coefficient; integers embed in `ℂ`.
4. **Modulo 11.** Reduction commutes with products, powers, `X` and `expand`; `P` reduces to `P`. Over `𝔽₁₁`,
   `P¹¹ = expand 11 P` (Frobenius, `FiniteField.PowerSeries.expand_card`, with `#𝔽₁₁ = 11`). Then `ring`:
   `X·P²⁴ = X·(P·P·(P¹¹·P¹¹))`.
5. **Coefficients.** Equal reductions of two integers mean a congruence modulo 11.

### S48 stage 7(b). The function `(η(z)/η(11z))¹²` (`tau-track/TauTrack/EtaQuotients/Level11Function.lean`, 26 Nov 2026)

1. **Invariance.** For `γ ∈ Γ₀(11)`, `11·γz = γ′·(11z)` with `γ′` the conjugate of `γ` (`conjScale`), with the same
   `cz + d`. `η²(γz) = χ·η²(z)·(cz + d)` and `η²(γ′·11z) = χ′·η²(11z)·(cz + d)` (`etaSq_smul`), and `χχ′ = 1`
   (`etaSqExp_conjScale`). The quotient is multiplied by `χ/χ′ = χ²`; `χ¹² = 1` since the exponent lives in `ℤ/12`.
2. **No zeros.** `η ≠ 0` on the upper half-plane (Mathlib).
3. **At `∞`.** `η(z)¹² = q^{1/2}∏(1 − qⁿ)¹²`, `η(11z)¹² = q^{11/2}∏(1 − q¹¹ⁿ)¹²`, and `q^{1/2}·q⁵ = q^{11/2}`. The products tend
   to 1 as `q → 0` (`tendsto_tprod_one_sub_pow`).
4. **Fricke.** `η²(−1/w) = −iw·η²(w)` (`etaSq_S_smul`), applied at `w` and at `w/11`; `11·(−1/w) = −1/(w/11)`. The
   factors `−iw` and `−iw/11` leave `11`, to the 6th power.

### S48 stage 8(c)(ii). The geodesic of discriminant 5 and the law (`tau-track/TauTrack/BirchSwinnertonDyer/GeodesicFive.lean`, 26 Nov 2026)

1. **Algebra of `γ = (−2 −1; 11 5)`.** `ring` for the form; the fixed-point equation is `−2z − 1 = z(11z + 5)`; and
   `(22z + 7)² − 5 = 44(11z² + 7z + 1)`.
2. **The period.** `period11 γ` is by definition the integral from `∞` to `γ∞ = −2/11`. `γ₀⁻¹ = (2 −1; −11 6)` has the
   same cusp (`γ₀γ₀⁻¹ = 1` by `decide`). `period11` is additive on `Γ₀(11)`, so `period11 γ₀⁻¹ = −period11 γ₀ = −5I₀`
   (`five_mul_cuspIntegral`).
3. **`L(f, 1)`.** `I₀ = L(f, 1)/(−2πi)`, so `2πi·(−5I₀) = 5L(f, 1)`.
4. **Cusps `a/5`.** `sym M = ∫_{M0}^{M∞} f = x j` when `c·j ≡ d (mod 11)` for the bottom row `(c, d)` of `M`:
   `(1 0; 5 1) ↦ x 9`; `(1 0; 2 1) ↦ x 6`, `(−2 1; −5 2) ↦ x 4`; `(3 1; 5 2) ↦ x 7`; `(1 0; 1 1) ↦ x 1`,
   `(−4 1; −5 1) ↦ x 2`. Adjacent integrals add; `x_values` gives each `x j` in terms of `I₀` and `w = x 3`.
5. **The character.** `ψ(2) = −1` gives `ψ(4) = 1`, `ψ(3) = −1`, `ψ(0) = 0`; `ψ ≠ 1`, so it is primitive (5 is prime).
6. **Birch–Manin** (`gaussSum_mul_twistL_eq`) with the sum of 4, then 3; then `ring`.

### S48 stage 9. The Tate parameter as an extension class (`tau-track/TauTrack/MixedHodge/TateParameter.lean`, 26 Nov 2026)

1. **`q(ζ) = q(ζ′)` iff `ζ′ − ζ ∈ ℤ`.** `exp x = exp y` iff `x = y + n·2πi`; divide by `2πi`.
2. **Classification.** Stage 5(a) with `H = ℤ`, `p(k) = k`: `E_ζ ≅ E_{ζ′}` iff `ζ′ − ζ ∈ p(ℤ) = ℤ`; then 1.
3. **On TauCeti's structure.** `tateExtension ζ = extension (ℤ(1)) 0 ζ`; `ℤ(1)` has weight `−2`, so `W₋₁ = ⊤` and every
   `ζ` is allowed. `F⁰ℤ(1) = 0`, so stage 5(b)'s criterion `ζ′ − ζ − k ∈ F⁰` is `ζ′ − ζ = k`.
4. **Monodromy.** `shear m (h, n) = (h + n·m, n) = (h, n) + (m·n, 0)`. The shear by `μ` is an isomorphism
   `E_z → E_{z + p(μ)}` (the computation of stage 5(a)); here `p(m) = m`.
5. **Cokernel.** The range of multiplication by `m` on `ℤ` is `mℤ`, of index `|m|` (Mathlib).
6. **Level 11.** TauCeti's `Δ_curve11a2` and `tateLocalIndex_curve11a2_11`, and 5 with `m = 5`.

### S48 stage 11(a). `θ^c/c!` is primitive in `Λ^*ℤ^{2g}` (`tau-track/TauTrack/WeilClasses/IntegralClasses.lean`, 26 Nov 2026)

1. **`e_m` by recursion on a list.** `e_0 = 1`, `e_{m+1}([]) = 0`, `e_{m+1}(k :: l) = e_{m+1}(l) + ν_k·e_m(l)`. No
   commutativity is needed to state it, and ring maps preserve it by induction.
2. **`(Σ ν_k)^m = m!·e_m`.** For commuting `x, s` with `x² = 0`, `(x + s)^{m+1} = s^{m+1} + (m + 1)·x·s^m` (induction on
   `m`). Apply it with `x = ν_k`, `s` the sum over the tail; `(m + 1)·m! = (m + 1)!`.
3. **Contraction of a pair.** `δ ⌟ (x ∧ y ∧ z) = δ(x)·(y ∧ z) − δ(y)·(x ∧ z) + x ∧ y ∧ (δ ⌟ z)`: Mathlib's rule
   `δ ⌟ (v ∧ w) = δ(v)·w − v ∧ (δ ⌟ w)`, twice.
4. **A functional that kills the list passes through.** If `δ(a_j) = δ(b_j) = 0` for `j ∈ l` then
   `δ ⌟ (e_m(l)·z) = e_m(l)·(δ ⌟ z)`: induction on `l` with 3. With `z = 1`: `δ ⌟ e_m(l) = 0`.
5. **Two contractions lower.** `α_k ⌟ e_{m+1}(k :: l) = α_k ⌟ (ν_k·e_m(l)) = b_k ∧ e_m(l)` by 3 and 4; then
   `β_k ⌟ (b_k ∧ e_m(l)) = e_m(l)` by Mathlib's rule and 4.
6. **The functional.** Induction on the list: for `c + 1 ≤ |k :: l|` compose the functional for `(l, c)` with
   `β_k ⌟ (α_k ⌟ ·)`. Finish with `algebraMapInv`, the degree-zero part.
7. **Primitive, saturated, `m ∣ c!`.** Apply `φ` to `e_c = m·x`, to `n·x = m·e_c`, and to `c!·e_c = m·x`.
8. **To the real classes.** `ExteriorAlgebra.lift ℤ` of `v ↦ ι(v)` is a ring map `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}` sending `ν_k`
   to the axis class. S46's `esymmF` on the set of a list without repetition equals `e_m` of the list (induction,
   `esymmF_insert`); so S47's `esymmClass g c` is `e_c` of the axis classes, and 1 gives the image. Stage 2 says
   that image is Hodge at every `Z`.

### S48 stage 11(b). The gap 64 as an index (`tau-track/TauTrack/CyclesOnTori/GlueIndex.lean`, 26 Nov 2026)

1. **The two subgroups.** `NS = {x₁₂ = N x₃₄, x₂₃ = N x₁₄}` and `T = {x₁₂ = −N x₃₄, x₂₃ = −N x₁₄, x₁₃ = x₂₄ = 0}`: closed
   under sums and negatives because the conditions are linear. S43's two theorems identify them with the Hodge
   classes and their orthogonal complement.
2. **`NS ∩ T = 0`.** `N x₃₄ = −N x₃₄` with `N > 0` gives `x₃₄ = 0`; likewise `x₁₄ = 0`; the other coordinates follow.
3. **The kernel.** On `NS` the two coordinates of the glue map are `2N·x₃₄` and `2N·x₁₄`; on `T` they are `0`.
   Conversely, if `x₁₂ + N x₃₄ = 2N s` and `x₂₃ + N x₁₄ = 2N t`, put `y = (x₃₄ − s)·t₁ + (x₁₄ − t)·t₂ ∈ T`; then
   `x − y ∈ NS` (two linear checks).
4. **Onto.** The class with `x₁₂ = a`, `x₂₃ = b` and the rest zero maps to `(a, b)`.
5. **The index.** The index of a kernel is the size of the image (Mathlib), and `|(ℤ/2N)²| = 4N²`. The first
   isomorphism theorem gives the quotient group.
6. **The discriminant.** S43's Gram matrix `diag(−2N, −2N)` has determinant `4N²`.

### S48 stage 6(d). The Weil classes of `X × X̂` are Hodge (`tau-track/TauTrack/WeilClasses/HodgeOnProduct.lean`, 26 Nov 2026)

1. **Two parts of a power.** `Re_0 = 1`, `Im_0 = 0`, `Re_{m+1} = R·Re_m − d·P·Im_m`, `Im_{m+1} = R·Im_m + P·Re_m`. Then
   `(R + tP)^{m+1} = (R + tP)(Re_m + t·Im_m)`, expanded with `t² = −d`. Multiplying on the left, no commutativity is
   used. Both parts lie in any subalgebra containing `R` and `P` (induction).
2. **Functoriality.** If `f ∘ J_V = J_W ∘ f` then `h_W(θ) ∘ f = f ∘ h_V(θ)` for the circles `cos θ + sin θ·J`; so
   `Λ(h_W(θ))Λ(f)x = Λ(f)Λ(h_V(θ))x = Λ(f)x`.
3. **`𝕁 = diag(−Jᵀ, J)`.** Block multiplication: `𝕁² = diag((J²)ᵀ, J²) = −1`, and `𝕁ᵀ J₀' 𝕁 = J₀'` for the canonical
   form `J₀' = (0 −1; 1 0)` of `M* ⊕ M`, using only `J² = −1`.
4. **`π`.** `π = Σ_j ∂_j ∧ x_j` is stage 2's curve class of the index set `n ⊕ n`; stage 2's theorem with 3.
5. **`A`, `B`.** The inclusions `M → V`, `M* → V` commute with `(J, 𝕁)` and `(−Jᵀ, 𝕁)`. Stage 2 gives the class on `M`
   (for `J`) and on `M*` (for `−Jᵀ`: its square is `−1` and `(−Jᵀ)ᵀJ₀(−Jᵀ) = JJ₀Jᵀ = J₀`). Then 2.
6. **The Weil classes.** `R = B − dA` and `π` lie in the Hodge subalgebra; then 1. For `Z ∈ ℍ_n`, `siegelJ Z` has
   square `−1` and preserves the form (`Siegel/ComplexStructure.lean`).
7. **`η`.** `η = (0 J₀; d·J₀ 0)`; `η² = d·J₀² = −d`. `η𝕁 = 𝕁η` reads `J₀J = −JᵀJ₀` and `−d·J₀Jᵀ = d·JJ₀`; with `J² = −1`
   the first is `JᵀJ₀J = J₀`, and the second follows from `JJ₀Jᵀ = J₀`.

### S48 stage 12(a). BSD for 11a1 from named inputs (`tau-track/TauTrack/BirchSwinnertonDyer/Curve11.lean`, 26 Nov 2026)

1. **Continuations against an entire function.** Let `F` continue `Σ a_n n^{−s}` to `U`, and let `G` be entire with
   `G = Σ a_n n^{−s}` on `Re s > c`. TauCeti: `a` then has an entire extension `G₀`, equal to the series on its whole
   half-plane of absolute convergence. `G₀` and `G` are entire and agree on a right half-plane, so `G₀ = G` (identity
   theorem). `G₀` is a continuation to `ℂ`, and continuations agree on the smaller domain: `F = G` on `U`.
2. **`L(f, s)` and its series.** TauCeti: for a cusp form of weight `k`, `Σ a_n(f)n^{−s} = w^{−s}·L(f, s)` on
   `Re s > k/2 + 1`, `w` the width of the cusp; for `Γ₀(11)`, `w = 1`. The coefficients are `newform11`.
3. **Under modularity.** The coefficient sequences are equal, so by 1 and 2 every continuation of `L(E, s)` equals
   `L(f, s)` on its domain; in particular at `s = 1`.
4. **`L(f, 1) ≠ 0`.** `L(f, 1) = 2π∫₀^∞ f(iy)dy > 0` (ours).
5. **Order of vanishing.** An analytic function has order 0 at a point iff it does not vanish there; the rank is 0.
6. **The quotient.** Rank 0 gives rank 0 for the points modulo torsion (a quotient), so the regulator is 1
   (TauCeti). Then `Ω·1·1·5/5² = Ω/5`, and `Ω = 5·L(f, 1)`.
7. **The leading coefficient.** With order 0 it is `F(1) = L(f, 1)`.

### S48 stage 12(b). The torsion of 11a1 has order 5 (`tau-track/TauTrack/BirchSwinnertonDyer/Torsion11.lean`, 26 Nov 2026)

1. **`#E(𝔽₃) = 5`.** TauCeti: on an elliptic model the point count is the number of solutions plus 1. The solutions of
   `y² + y = x³ − x² − 10x − 20` in `𝔽₃ × 𝔽₃` are enumerated by `decide`: 4.
2. **Ramification.** `p ∈ (3)^{p−1}` would mean `3^{p−1} | p`, but `p < 3^{p−1}` for every prime `p`
   (`p − 1 < 2^{p−1} < 3^{p−1}`).
3. **The bound.** `Δ = −11⁵ ∉ (3)`, so the integral model at 3 is elliptic. TauCeti: under 2, reduction is injective
   on the whole torsion subgroup, so its order divides the number of points of the reduced curve, which is the
   number over `ZMod 3` (TauCeti), which is 5.
4. **The point.** `(5, 5)` has additive order 5 (S35), so it lies in the torsion subgroup and 5 divides its order.
5. Two natural numbers that divide each other are equal.

### S48 stage 12(c). The Tamagawa product of 11a1 is `c₁₁` (`tau-track/TauTrack/BirchSwinnertonDyer/Tamagawa11.lean`, 26 Nov 2026)

1. **Integrality.** An integer `n` maps into the integers of `ℚ_v` (Mathlib's `coe_mem_adicCompletionIntegers`); the
   five coefficients `0, −1, 1, −10, −20` are integers, so the equation over `ℚ_v` is integral
   (`isIntegral_of_exists_lift`).
2. **The discriminant.** `Δ = −11⁵`. Its `v`-adic valuation is 1 iff `−11⁵ ∉ v`, and `v` is prime, so iff `11 ∉ v`.
3. **Good reduction.** TauCeti: an element of the integers of `ℚ_v` coming from `x ∈ ℚ` is a unit iff `v(x) = 1`; so
   the discriminant of the integral model is a unit, the reduction is good, and `c_v = 1`.
4. **The prime.** If `11 ∈ v` then `(11) ⊆ v`; `(11)` is maximal, so `v = (11)`.
5. **The product.** TauCeti: a finite set containing every `v` with `c_v ≠ 1` computes the product; take `{(11)}`.

### S48 stage 12(d). `c₁₁ = 5` for 11a1 (`tau-track/TauTrack/BirchSwinnertonDyer/Tamagawa11.lean`, 26 Nov 2026)

1. **The valuation of 11.** In `ℚ₁₁` it is the `(11)`-adic valuation of the integer 11, which is `exp(−1)` because
   `(11)` is generated by 11 (Mathlib's `intValuation_singleton`).
2. **Uniformiser.** TauCeti: `x ∈ 𝔪ⁿ` iff the valuation of `x` is at most `exp(−n)`. So `11 ∈ 𝔪` and `11 ∉ 𝔪²`. Take a
   uniformiser `ϖ`; `11 = ϖ·y`, and `y ∈ 𝔪` would put 11 in `𝔪²`. So `y` is a unit and 11 is irreducible.
3. **Tate's algorithm.** Over `ℤ`, the equation changed by `(1, 5, 0, 5)` satisfies the stopping conditions of `I₅`
   at 11 (`simp`). The cast `ℤ → ℤ₁₁` reflects divisibility by powers of 11 (TauCeti, since 11 is a non-unit and
   regular), and the stopping conditions are read along such a map (`isTateTerminal_map_iff`).
4. **The same curve.** The changed equation over `ℤ₁₁`, base changed to `ℚ₁₁`, is the image of the change of
   variables applied to `E` over `ℚ₁₁` (both are the map of an equation over `ℤ` along `ℤ → ℚ₁₁`).
5. **Assembly.** The Tamagawa number is invariant under a change of variables; the integral model of the base
   change of an equation over `ℤ₁₁` is that equation; TauCeti: where Tate's algorithm stops, the local index is the
   Tamagawa number; and the local index of this equation at `I₅` is 5 (TauCeti).
6. **The product.** Stage 12(c): `∏c_v = c₁₁`.

### S48 stage 13(a). The shape of Markman's theorem (`tau-track/TauTrack/WeilSeed/MarkmanShape.lean`, 26 Nov 2026)

1. **Weights.** `e^{iwθ} = 1` for all `θ` forces `w = 0`: put `θ = π/w` to get `e^{iπ} = −1`. If `φ(h(θ)x) = e^{iwθ}φ(x)`
   and `φ(x) ≠ 0` for some `x`, then `φ` is fixed iff `e^{iwθ} = 1` for all `θ`.
2. **The Weil form.** S47: the circle of a member is the matrix `cos θ + sin θ·J`; a `K`-linear map pulls the
   `K`-determinant back to its determinant times it; and `det(cos θ + sin θ·J) = e^{i(p−q)θ}` on every member.
3. **Hodge on the family.** S47's `weilClasses_circle_iff`, split into its two classes.
4. **The shape.** `SemiregularTransport` asks for a connected family, a seed (algebraic at one member) and "Hodge at
   every member"; the first two are hypotheses of theorem, and 3 with `p = q = n` supplies the third for both
   classes. Without the seed the input is empty: with no algebraic classes at all it holds (`semiregularTransport_empty`).
5. **Necessity.** If both classes were algebraic at a member and algebraic classes are Hodge there, 3 gives `p = q`.

### S48 stage 13(b). Fixed by the circle is type `(k, k)` (`tau-track/TauTrack/HodgeStructures/CircleType.lean`, 26 Nov 2026)

1. **The action on a piece.** TauCeti: `z` acts on `H^{p, n−p}` by `z^{−p}·z̄^{p−n}`. On the circle `z̄ = z⁻¹`, so with
   `n = 2k` this is `z^{−p}·z^{2k−p} = z^{2(k−p)}`.
2. **Type `(k, k)` is fixed.** `p = k` gives `z⁰ = 1`.
3. **Fixed is type `(k, k)`.** Let `x` be fixed and `q ≠ k`. Put `m = 2(k − q) ≠ 0` and `z = e^{iπ/m}`, a point of the
   circle with `z^m = e^{iπ} = −1`. Apply the projection to `H^{q, 2k−q}` to `h(z)x = x`: the projection turns the
   action into the scalar `z^m` (TauCeti's `proj_pieceSMul`), so `−x_q = x_q`, and `x_q = 0`.
4. A vector whose projections to every piece other than `H^{k,k}` vanish lies in `H^{k,k}` (TauCeti's
   `mem_of_proj_mem`).

### S51 stage 1. The log-derivative of `η(z)/η(Nz)` (`tau-track/TauTrack/EtaQuotients/LogDerivative.lean`, 26 Nov 2026)

1. **One eta.** Mathlib: `logDeriv η(z) = (πi/12)·E₂(z)` on the upper half-plane (`q^{1/24}` gives `2πi/24`, and
   each factor `1 − qⁿ` gives `−2πi·n·qⁿ/(1 − qⁿ)`).
2. **The chain rule.** `logDeriv (η(N·))(z) = N·(logDeriv η)(Nz)`, and `Nz` is the point `scaleGL N • z` of the upper
   half-plane, so 1 applies there.
3. **The quotient.** `logDeriv (f/g) = logDeriv f − logDeriv g` where neither vanishes; `η` has no zero on the upper
   half-plane. This gives `(πi/12)·(E₂(z) − N·E₂(Nz))`, which is TauCeti's `correctedE2 N` at `z`.
4. **Powers.** `logDeriv (f^r) = r·logDeriv f`.
5. **The exponent.** `g = gcd(N − 1, 12)` divides 24 and `N − 1`, so `(24/g)·(N − 1) = 24·((N − 1)/g)`; and
   `24/g = 2·(12/g)`, with `12/g` the denominator of `(N − 1)/12` (TauCeti).
6. **The expansion.** TauCeti: the coefficients of `correctedE2 N` are `1 − N` and `−24·σ*_N(n)`. Multiply by
   `r_N/24` and use 5.
7. **Level 11.** `(η²(z)/η²(11z))⁶ = (η(z)/η(11z))¹²`; 4 with `r = 12`; S35's congruence for the last clause.

### S51 stage 2. The height as a real series, and saturation (`scripts/numerics/rank_ladder_heights.py`, 26 Nov 2026)

Arguments by hand, with every numerical step asserted by the script. Not Lean.

1. **Telescoping.** `ĥ(P) = h(P) + Σ_{n ≥ 0} 4^{−(n+1)}·(h(2^{n+1}P) − 4h(2ⁿP))`.
2. **One step.** For `x(Q) = A/B` in lowest terms, `x(2Q) = F(A, B)/G(A, B)`, so
   `h(2Q) − 4h(Q) = log(max(|F|, |G|)/max(|A|, |B|)⁴) − log gcd(F(A, B), G(A, B))`.
3. **The gcd divides `Δ²`** (the resultant of the two forms, computed exactly), so for `|Δ| = N` it is a power of `N`.
4. **`N` does not divide it.** If it did, `x(Q)` would reduce to a common root of `F` and `G` modulo `N`, which is
   the `x`-coordinate of the node, and `Q` would reduce to the node. Move the node to the origin: then
   `v(a₃), v(a₄), v(a₆) ≥ 1`, and a point with `v(x), v(y) ≥ 1` on the curve forces `v(a₆) ≥ 2`; so
   `v(b₄) ≥ 1`, `v(b₆), v(b₈) ≥ 2`, and `v(Δ) ≥ 2`. But `v_N(Δ) = 1`.
5. **So** `ĥ(P) = h(P) + Σ 4^{−(n+1)}φ(x(2ⁿP))`, with `φ` a continuous function on the real projective line, and
   `m/3 ≤ ĥ − h ≤ M/3` for bounds `m ≤ φ ≤ M` on the real points.
6. **Saturation.** If `L = ⟨P_i⟩` is not saturated, some `Q ∉ L` has `pQ ∈ L` for a prime `p`. Subtract a point of
   `L` so that `pQ = Σc_iP_i` with `|c_i| ≤ p/2`. As `√ĥ` is a norm, `√ĥ(pQ) ≤ (p/2)·Σ√ĥ(P_i)`, so
   `ĥ(Q) ≤ B = (Σ√ĥ(P_i))²/4`. By 5, `h(Q) ≤ B − m/3`: a finite search. Every point it finds with `ĥ ≤ B` is in `L`.

### S51 stage 3. `ρ` of a product of two elliptic curves, from both sides (`scripts/numerics/poles_count_cycles.py`, 26 Nov 2026)

Arguments by hand on classical facts, with the arithmetic asserted by the script. Not Lean (stage 5 is).

1. **The lattice.** `NS(E × E′) = ℤh ⊕ ℤv ⊕ Hom(E, E′)` (Tate 1966), so `ρ = 2 + rank Hom(E, E′)`.
2. **Below.** `h, v` and one graph `Γ_f` have Gram determinant `2·deg f ≠ 0`, so they are independent. With
   `D_f = Γ_f − h − (deg f)·v`: `D_f·h = D_f·v = 0` and `D_f² = −2·deg f`, so the lattice is a hyperbolic plane plus
   `Hom` with the form `−2·deg`.
3. **Above, the rank.** `Hom_k(E, E′) ⊗ ℚ` embeds in `Hom_{𝔽_q}(Ē, Ē′) ⊗ ℚ`, which by Tate's theorem is the part of
   `H¹ ⊗ H¹` where Frobenius acts by `q`. If no `α_iβ_j/p` is a root of unity, that part is 0 over every finite
   extension: `Hom = 0`.
4. **Above, for `E = E′`.** If `α/ᾱ` is not a root of unity, `End ⊗ ℚ` of the reduction is the field
   `ℚ(π) = ℚ(√(a_p² − 4p))` over every finite extension. `End(E) ⊗ ℚ` embeds in it at every such `p`. Two primes
   with different fields leave only rank 1.
5. **The field of definition.** For `E_i` over `ℚ`, the reductions at 3 and 5 are taken over the prime fields,
   where `ℚ(π)` is `ℚ(√−3)` and `ℚ(i)`: rank 1 over `ℚ`. Over `ℚ(i)`, `[i]` gives rank 2.
6. **Conjugation.** `Γ_{−i}` has intersection numbers `1, 1, 2, 4` with `h, v, Δ, Γ_i`, which are those of
   `2h + 2v − Γ_i`; the lattice is non-degenerate, so the classes are equal.

### S51 stage 4(a). The 2-Selmer group of 11a3 is trivial (`scripts/numerics/descent_11a.py`, 26 Nov 2026)

The classical descent, with every computation asserted by the script. Not Lean (CS-R1).

1. **Where `Sel₂` lives.** `Sel₂ ⊂ A(S, 2)`, the classes unramified outside `S`, for any `S` outside which the
   coefficients are integral and `v(disc f) ≤ 1` (TauCeti). `disc f = −2⁸·11`, so `S = {2}`.
2. **`A({2}, 2)`.** The class number is 1, so it is the units outside 2 modulo squares. By Dirichlet they are
   `±1 × ℤ²`, so the quotient has order 8; `−1`, `β − 1`, `β` are independent modulo squares (valuation for `β`,
   quadratic characters for the other two).
3. **The norm.** `Sel₂` lies in the kernel of the norm to `ℚ^×/(ℚ^×)²`: the classes `1` and `η = 1 − β`.
4. **The condition at 2.** `Sel₂` lies in the classes whose image in `K₂^×/(K₂^×)²` is `μ₂` of a point of `E(ℚ₂)`.
   - Squares in `K₂`: if `u ≡ w² (mod 4β)` then `u/w² = 1 + 4t` with `t` in the maximal ideal, and
     `1 + 4t = (1 + 2s)²` for the root `s` of `s² + s = t` (Hensel).
   - Which `X` give points: by the valuation and the residue modulo 8 of `f(X)`.
   - The class of `X − θ` for integral `X` depends on `X` modulo `2⁸` (its valuation is at most 4); for
     `X = u/4^k` it is the class of `u ≡ 1 (mod 8)`, trivial.
   - The enumeration gives two classes, `1` and `[5 − θ]`.
5. **`η` is not among them**, so `Sel₂ = 1`; then `E(ℚ)/2E(ℚ) = 0` gives rank 0 (the group is finitely generated)
   and `Ш[2] = Sel₂/μ(E(ℚ)) = 0`.
6. **11a1.** An isogeny of degree 5 with its dual gives maps both ways whose composites are multiplication by 5:
   equal ranks, and isomorphic 2-parts of `Ш`.

### S51 stage 4(b). `Ω = 5·L(f, 1)` from the lattice form of the Manin input (`tau-track/TauTrack/BirchSwinnertonDyer/ManinLattice11.lean`, 26 Nov 2026)

1. **Real points.** `2πi·l` is real iff `l` is imaginary (`Im(2πi·l) = 2π·Re l`).
2. **The imaginary points of `Λ_f`** are `ℤ·5I₀` (S36, `exists_eq_of_mem_of_re_eq_zero`), and `I₀ = iκ` with
   `κ > 0`. So the real points of `2πi·Λ_f` are `ℤ·(2πi·5iκ) = ℤ·10πκ`, and `10πκ = 2πi·(−5I₀)` is one of them.
3. **Uniqueness.** Two real periods `s, t` of one lattice are positive integer multiples of each other, so equal.
4. **The central value.** S36: `I₀ = L(f, 1)/(−2πi)`; with `I₀ = iκ` this is `L(f, 1) = 2πκ`.
5. **Together.** A real period `Ω` of `2πi·Λ_f` is `10πκ = 5·(2πκ) = 5·L(f, 1)`.

### S51 stage 5(a). `ρ(E × E′) = 2 + rank Hom(E, E′)` (`tau-track/TauTrack/HodgeOnPowers/ProductPicard.lean`, 26 Nov 2026)

1. **The `(2,0)`-line.** `Ω = (e₁ + τ̄e₃) ∧ (e₂ + τ̄′e₄)` has `Ω ∧ Ω = 0` (it is decomposable) and
   `Ω ∧ Ω̄ = −4·Im τ·Im τ′ ≠ 0`. S42: this defines a Hodge structure of weight 2 on `Λ²ℤ⁴` whose Hodge classes are
   the integral `x` with `x ∧ Ω = 0`.
2. **The equation.** `x ∧ Ω = τ̄τ̄′x₁₂ − τ̄x₁₄ + τ̄′x₂₃ + x₃₄`; `x` is integral, so this vanishes iff its conjugate
   `ττ′x₁₂ − τx₁₄ + τ′x₂₃ + x₃₄` does. `x₁₃` and `x₂₄` do not appear.
3. **Homomorphisms.** With `(x₁₂, x₁₄, x₂₃, x₃₄) = (−b, a, d, c)` the equation is `−((a + bτ′)τ − (c + dτ′)) = 0`.
4. **The isomorphism.** `x ↦ ((x₁₃, x₂₄), (x₁₄, −x₁₂, x₃₄, x₂₃))` and its inverse; both land where they should by 3.
5. **The rank.** `finrank` of a product; `rank Hom ≤ 2` because `(a, b)` determines `(c, d)`: if `c + dτ′ = 0` with
   `Im τ′ ≠ 0` then `d = 0` and `c = 0`.
6. **Over `ℤ`.** A Hodge class is `x₁₃[E × 0] + x₂₄[0 × E′] + D_α`, and
   `D_α = Γ_α − [E × 0] − deg α·[0 × E′]`.
7. **The ladder.** For `τ = ti`, `τ′ = si`: `c = −b·st` and `at = ds`. Then `√2` irrational kills the cross terms:
   `(s, t) = (√2, 1)` gives 0; `s = t`, `t² = √2` gives `a = d`, `b = c = 0`; `s = 5t` gives `a = 5d`; `s = t = 1`
   gives `c = −b`, `a = d`.

### S51 stage 5(b). The intersection form `U ⊕ (Hom, −2·deg)` (`tau-track/TauTrack/HodgeOnPowers/ProductIntersection.lean`, 26 Nov 2026)

1. **Coordinates.** `x·y = x₁₃y₂₄ + x₂₄y₁₃ − x₁₂y₃₄ − x₃₄y₁₂ − x₁₄y₂₃ − x₂₃y₁₄`. The fibres are `e₁₃` and `e₂₄`;
   `D_α = −be₁₂ + ae₁₄ + de₂₃ + ce₃₄`.
2. **Orthogonality.** The fibres pair to 1 with each other, to 0 with themselves and with every `D_α`.
3. **On `Hom`.** `D_α·D_β = −(ad′ + a′d − bc′ − b′c) = −B(α, β)`, and `B(α, α) = 2(ad − bc)`.
4. **Graphs.** `Γ_α = e₁₃ + deg α·e₂₄ + D_α`, so `Γ_α·Γ_β = deg α + deg β − B(α, β) = deg(α − β)`.
5. **Positivity.** `ᾱ·(ατ) = |α|²·τ`, and `ατ = c + dτ′` with `α = a + bτ′`: the imaginary part of
   `(a + bτ̄′)(c + dτ′)` is `(ad − bc)·Im τ′`. So `deg α·Im τ′ = |α|²·Im τ`, positive unless `α = 0`; and `α = 0`
   forces `(a, b) = 0`, then `(c, d) = 0`.
6. **Determinants.** `det[[0, 1, d], [1, 0, 1], [d, 1, 0]] = 2d`; the `4 × 4` matrix of the four curves by expansion
   along the first row.

### S51 stage 5(c). `ρ(E × E) = 4` iff `τ` is quadratic; conjugation (`tau-track/TauTrack/HodgeOnPowers/ProductEndomorphisms.lean`, 26 Nov 2026)

1. **The equation.** `(a, b, c, d) ∈ End(E)` iff `bτ² + (a − d)τ − c = 0`.
2. **Not quadratic.** Then `b = 0`; `(a − d)τ = c` with `Im τ ≠ 0` gives `a = d` and `c = 0`. So `End = ℤ·(1, 0, 0, 1)`.
3. **Quadratic.** `Aτ² + Bτ + C = 0` gives the element `(0, A, −C, −B)`; with the identity it spans rank 2 (their
   `(a, b)` are `(1, 0)` and `(0, A)`, `A ≠ 0`), and the rank is at most 2 (5(a)).
4. **The Picard number.** `ρ = 2 + rank End` (5(a)).
5. **The determinant.** On `1` and `Aτ` the form `−B(·, ·)` has matrix `[[−2, B], [B, −2AC]]`, of determinant
   `4AC − B²`; with the hyperbolic plane, `−(4AC − B²)`.
6. **Conjugation.** Changing the signs of `x₁₂, x₃₄` preserves `x·y` (those coordinates enter only through
   `x₁₂y₃₄ + x₃₄y₁₂`) and sends `D_{(a,b,c,d)} = (−b, a, d, c)` to `(b, a, d, −c) = D_{(a,−b,−c,d)}`. For `τ = ti`,
   `τ′ = si` the conditions `c = −bst`, `at = ds` are invariant under `(b, c) ↦ (−b, −c)`.
7. **Fixed classes on `E_i × E_i`.** Hodge: `x₁₂ = x₃₄`, `x₁₄ = x₂₃`. Fixed: `x₁₂ = x₃₄ = 0`. Together: free
   coordinates `x₁₃, x₂₄, x₁₄`.

### S51 stage 6. `(η(τ)/η(Nτ))^r` on `Γ₀(N)` (`tau-track/TauTrack/EtaQuotients/RootFunction.lean`, 26 Nov 2026)

1. **Two divisors.** With exponents `r` at 1 and `−r` at `N`: `Σr_δ = 0`, `Σδr_δ = r(1 − N)`, `Σ(N/δ)r_δ = r(N − 1)`,
   and the product over the divisors of `N` is `η(τ)^r·η(Nτ)^{−r}`.
2. **The criterion** (TauCeti): at weight 0, `f(γτ) = (1/d)^r·(N/d)^{−r}·f(τ)` for `γ ∈ Γ₀(N)` with lower right
   entry `d`, when 24 divides both sums.
3. **The character.** `ad − bc = 1` with `N ∣ c` gives `gcd(N, d) = 1`, so `(N/d)² = 1`, and an even power is 1.
4. **The exponent `r_N`.** Even, and `r_N(N − 1) = 24·n_N` (stage 1).
5. **Orders** (TauCeti): the order at a cusp of denominator `c` is `Σ gcd(δ, c)²r_δ/(24δ)`. At `c = 0` (the cusp
   `∞`): `r/24 − Nr/24 = r(1 − N)/24 = −n_N`. At `c = 1` (the cusp 0): `r/24 − r/(24N) = r(N − 1)/(24N) = n_N/N`.
6. **Level 11.** `η(τ)^{12}·η(11τ)^{−12} = (η(τ)/η(11τ))^{12}`, S48's `u`.

### S51 stage 7. The Eisenstein split by modular symbols (`scripts/numerics/eisenstein_split.py`, 26 Nov 2026)

A script, not a Lean proof; this is the argument that turns its integers into the statements of the stage.

1. **The lattice.** `M*` is the integer kernel of the Manin relations on functions on `P¹(𝔽_N)` (column
   reduction, so the basis is saturated). `δ` is the boundary and `M*/ℤδ = H¹(X₀(N), ℤ)`, because the two cusps
   give a boundary map onto `ℤ`.
2. **The Eisenstein vector.** `T₂ − 3` is invertible on the cuspidal part (`|a₂| ≤ 2√2 < 3`), so `M* ⊗ ℚ` is
   `ℚδ` plus the image of `T₂ − 3`, and the projection `c` onto `ℚδ` is the unique functional with `c∘T₂ = 3c`,
   `c(δ) = 1`. A functional on `M*` is a relative cycle: `c` is the Eisenstein vector `e`.
3. **The order of the cusp class.** `{0, ∞} − e` has boundary 0 and is the Hecke-equivariant projection of the
   path to `H₁(X₀(N), ℚ)`. Integration against cusp forms kills `e` (the eigenvalue `q + 1` does not occur on
   cusp forms), so this projection is the image of the path under Abel–Jacobi. Its order in
   `H₁(ℚ)/H₁(ℤ)` is the least `n` with `n·e` integral: the denominator of `c` on the basis of `M*`.
4. **`L(E, 1)/Ω`.** `φ⁺` is proportional to the real part of the period map of `E`. Its values on closed symbols
   generate the real parts of the periods, `ℤ·Ω/2` (for `Δ < 0` the lattice is `ℤΩ + ℤ(Ω/2 + iy)`; for `Δ > 0` it
   is rectangular with real side `Ω/2`). Its value on the symbol `∞` is `L(E, 1)` in the same unit. Hence
   `|φ⁺(∞)|/(2g)`. The curves must be the optimal ones with Manin constant 1; the numerical check (F) covers
   11a1 and 37b1.
5. **`Φ_N`.** Dedekind's formula for `log η(γτ)` and the same for `η(Nτ)` with `γ′ = (a, Nb; c/N, d)`; the terms
   `½·log((cτ + d)/i)` cancel; multiply by `r_N` and divide by `2πi`. Integrality follows from the invariance of
   `u_N` (stage 6); the script asserts it.
6. **From `Φ_N` to symbols.** For a closed symbol `x` with `g = (1, x − 1; 1, x)`: `γ_x = g·σ·p·g⁻¹`,
   `σ = (0 −1; 1 0)`, `p = (1 0; t 1)` with `t ≡ (1 + x²)/x`; it lies in `Γ₀(N)`, carries `g·0` to `g·∞`, and has
   lower right entry `≡ −1/x`. Another choice of `t` changes `γ_x` by a parabolic element, on which `Φ_N ≡ 0`
   modulo `n_N`.
7. **The Jordan block gives the denominator.** If `T_q v_log = (q + 1)v_log + t_q δ` with some `t_q ≢ 0`, the
   kernel of `T_q − q − 1` on the even Eisenstein part modulo `n` is spanned by `δ`. An even eigenvector `φ⁺`
   with `a_q ≡ q + 1` lies in it: `φ⁺ ≡ s·δ`, with `s = φ⁺(∞)`.

### S51 stage 8(a). Rank at least 2 for 389a1 (`tau-track/TauTrack/Descent/RankLower.lean`, `Descent/RankLower389.lean`, 26 Nov 2026)

1. **Relations reduce** (`sum_zsmul_some_zmod_eq_zero`). At `v = (p)` with `p ∤ Δ` the integral model is elliptic,
   and TauCeti's `reductionHom` is a homomorphism `E(ℚ) → Ẽ(k_v)`. An integral point `(X, Y)` reduces to the
   residues of its coordinates, which are the images of `X, Y mod p` under `ZMod p → k_v`; the reduced curve is the
   image of `E mod p` under the same map. So the reduced relation is the image under `mapAlong` of the relation
   over `ZMod p`, and `mapAlong` is injective and additive.
2. **Parity** (`even_sum_mul_of_sum_zsmul_eq_zero`). `0 = m·Σa_iR_i = Σa_i(e_iT) = (Σa_ie_i)·T`; if the sum were
   `2k + 1` this would be `T ≠ 0`.
3. **Descent** (`linearIndependent_of_forall_even`). Strong induction on `Σ|a_i|`: write `a_i = 2a′_i`; then
   `2·Σa′_iP_i = 0`, so `Σa′_iP_i = 0` (no 2-torsion), with a smaller sum unless `a = 0`.
4. **Torsion** (`torsion_eq_bot_of_coprime`). TauCeti's `not_isOfFinAddOrder_of_coprime`: the reduction of any
   point is killed by `#E(𝔽_p)`, so a prime dividing the order of a torsion point divides `p·#E(𝔽_p)` and
   `q·#E(𝔽_q)`.
5. **389a1.** Counts 5 (mod 2) and 13 (mod 7) by `decide`; `gcd(10, 91) = 1`. Certificates by `decide +kernel`:
   mod 3, `3·(0, 0) = 0`, `3·(2, 1) = (2, 1)`, `2·(2, 1) = 0`; mod 17, `6·(0, 0) = 6·(16, 1) = (5, 8)`,
   `2·(5, 8) = 0`. So `a₂` and `a₁ + a₂` are even.
6. **The rank.** `LinearIndependent.fintype_card_le_finrank`, with Mordell–Weil for finite generation.

### S51 stage 8(b). Rank at least 3 for 5077a1; torsion of 37a1 (`tau-track/TauTrack/Descent/RankLower5077.lean`, 26 Nov 2026)

1. **Torsion.** `torsion_eq_bot_of_coprime` (stage 8(a)) with the counts 5 (mod 2) and 7 (mod 3) for both 5077a1
   and 37a1; `gcd(10, 21) = 1`.
2. **Three functionals.** By `decide +kernel` over `ZMod 5`, `ZMod 11`, `ZMod 13`: `5·P̄ = (T, 0, T)` with
   `T = (0, 2)`; `9·P̄ = (0, 0, T)` with `T = (5, 5)`; `9·P̄ = (T, T, 0)` with `T = (4, 6)`; each `T` has order 2.
3. **Parity.** Stage 8(a)'s `sum_zsmul_some_zmod_eq_zero` and `even_sum_mul_of_sum_zsmul_eq_zero` give
   `a₁ + a₃`, `a₃`, `a₁ + a₂` even; so all three are even.
4. **Descent and rank.** `linearIndependent_of_forall_even`, then `LinearIndependent.fintype_card_le_finrank`.

### S51 stage 9(a). The 2-Selmer group of 37a1 has order 2 (`scripts/numerics/descent_37a.py`, 26 Nov 2026)

The classical descent, with every computation asserted by the script, arranged so that the condition at 2 is never
used. Not Lean yet (9(b), 9(c)).

1. **Where `Sel₂` lives.** `Sel₂ ⊂ A({2}, 2)` (TauCeti, for `y′² = x³ − x + 1/4`: at odd primes the coefficients
   are integral and `v(37/16) ≤ 1`).
2. **The norm removes 2.** `(θ)` is the only prime above 2 (`θ³ = 2(2θ − 1)`), of norm 2, so
   `v₂(N α) = v_{(θ)}(α)` (the norm of the ideal `(α)` is the product of the norms of its prime factors, and only
   `(θ)` contributes a power of 2). A class of square norm is therefore even at `(θ)`: `Sel₂ ⊂ A(∅, 2)`.
3. **`A(∅, 2)`.** Class number 1, so it is `U/U²`, of order `2^(2+1) = 8` (Dirichlet, `μ_K = ±1`).
4. **Two cuts.** The class of `−1` has norm class `−1`. The class of `θ − 1` has norm 1 and is negative at the
   smallest root `θ₁`, so it fails TauCeti's real condition. Their images under `(norm class, sign at θ₁)` are
   independent, so the kernel, which contains `Sel₂`, has order `8/4 = 2`.
5. **Equality.** `μ(0, 0) = [θ² − 3] ≠ 1` (`(−2θ)(θ² − 3) = (θ² − 2)²`, and `θ² − 3` is not a square), so
   `Sel₂ = μ(E(ℚ))` has order 2: `E(ℚ)/2E(ℚ) ≅ ℤ/2` with `E(ℚ)[2] = 0`, rank 1, and `Ш[2] = 0`.

### S51 stage 9(b). The parity at 2 (`tau-track/TauTrack/Descent/ParityAtTwo.lean`, 26 Nov 2026)

1. **Odd rings.** In a finite commutative ring `Q` with `2` a unit, an element `r` of additive order 2 (Cauchy, if
   `#Q` were even) satisfies `2·r = 0`, so `r = 0`, which has order 1. So `#Q` is odd.
2. **Odd norms.** If `x ∉ 𝔭` and every maximal ideal containing 2 is `𝔭`, then `(x) + (2)` lies in no maximal ideal,
   so `ax + 2c = 1` for some `a, c`. Then `2·c ≡ 1` in `𝓞 ⧸ (x)`, a ring of order `|N x| ≠ 0`, and step 1 makes
   `N x` odd.
3. **One element.** For `x ≠ 0` in `B`, finite multiplicity of the non-unit `θ` gives `x = θ^k·a` with `θ ∤ a`, i.e.
   `a ∉ w`. Then `w(x) = w(θ)^k·w(a) = exp(−1)^k·1 = exp(−k)` and `v₂(N x) = k·v₂(N θ) + v₂(N a) = k`.
4. **Every unit.** `u = x/y` with `x, y ∈ B` nonzero; `u·y = x` gives `v₂(N u) + j = i` on the norm side and
   `w(u)·exp(−j) = exp(−i)` on the valuation side, so `v₂(N u) = i − j = −v_w(u)`.
5. **Parity.** If `N u = q²` then `v₂(N u) = 2·v₂(q)`, so `v_w(u) = −2·v₂(q)` is even.
6. **The field of 148.** A prime containing 2 contains `4θ` and 2, hence `θ³ = 4θ − 2`, hence `θ`, hence the maximal
   ideal `(θ)` (norm 2, so prime, and nonzero). Steps 2 and 5 apply with `w = (θ)`: `v₂(N θ) = v₂(−2) = 1`, and
   `N a` odd for `a ∉ (θ)` gives `v₂(N a) = 0`.

### S51 stage 9(c). The rank of 37a1 is 1 (`tau-track/TauTrack/Descent/Rank37.lean`, 27 Nov 2026)

1. **Model.** `y ↦ y − 1/2` takes `y² + y = x³ − x` to `W : y² = x³ − x + 1/4`, of discriminant 37. Points of the two
   curves correspond as groups (TauCeti's `addEquivVariableChange`).
2. **The field.** `f = x³ − x + 1/4` has no rational root, since a root `x` gives the root `2x` of `X³ − 4X + 2`,
   which has no root modulo 3. So `A = ℚ[T]⧸(f)` is a cubic field, and `θ = 2T` is an integer of minimal
   polynomial `X³ − 4X + 2` that generates it: `Cubic148` applies (class number 1, unit rank 2, `N θ = −2`).
3. **Unramified away from 2.** Outside the place 2 the coefficients `0, −1, 1/4` are integral and
   `disc f = 37/16` has valuation `≥ exp(−1)`, so TauCeti's comparison puts `Sel₂` in `A({2}, 2)`.
4. **Unramified at 2.** A Selmer class `[u]` has `N u` a square. Its component in the field factor has the same
   norm (one factor). The only prime of the factor ring above 2 is carried to `(θ) ⊂ 𝓞 K`, through an isomorphism
   of integral closures of `ℤ` (TauCeti's `tower_bot`, then `IsIntegralClosure.equiv`). There, 9(b) gives
   `v_θ(u) = −v₂(N u)`, which is even. So `Sel₂ ≤ A(∅, 2)`.
5. **Count.** `#A(∅, 2) = 2^{r+1}·#Cl[2] = 2³·1 = 8`.
6. **Cuts.** Let `φ = (norm class, sign at the smallest real root e)` on `A(∅, 2)`. Selmer classes lie in `ker φ`
   (norm condition; TauCeti's real local condition). `φ(−1)` has norm class `[−1] ≠ 1`, since `−1` is not a square
   in `ℚ`. `t = 2T − 1` is a unit (`(2T − 1)(4T² + 2T − 3) = 1 + 2(4T³ − 4T + 1)`), so `[t] ∈ A(∅, 2)`;
   `N t = (−2)³·f(1/2) = 1`, and `t(e) = 2e − 1 < 0` (`e < −1` by the intermediate value theorem on `[−2, −1]`).
   So `1, φ(−1), φ(t), φ(−1)φ(t)` are distinct, `#range φ ≥ 4`, and `#Sel₂ ≤ #ker φ = 8/#range φ ≤ 2`.
7. **Rank.** `2^{rank}·#E[2] ≤ #Sel₂ ≤ 2`, `E[2] = 0` (torsion-free, stage 8(b)), so `rank ≤ 1`; TauCeti gives
   `rank ≥ 1`. Then `2 = 2^{rank} ≤ #Sel₂ ≤ 2`, and a finitely generated torsion-free group of rank 1 is `ℤ`.

### S51 stage 9(d)(i). The ranks of 389a1 and 5077a1 are 2 and 3 (`scripts/numerics/descent_389_5077.py`, 27 Nov 2026)

The descent of 9(a) with the real cut replaced by the class group. Every computation is asserted by the script. Not
Lean yet (9(d)(ii)).

1. **Where `Sel₂` lives.** `Sel₂ ⊂ A({2}, 2)` (TauCeti, for `y′² = f(x)`: the coefficients are integral away from 2,
   and the prime `q` divides `disc f = q/16` once). The cubic in `θ = 2x` is Eisenstein at 2, so `(2) = 𝔭₂³`.
   As in 9(a), square norm forces even valuation at `𝔭₂`, so `Sel₂ ⊂ A(∅, 2) ∩ ker N`.
2. **The count.** `1 → U/U² → A(∅, 2) → Cl[2] → 1` and `#U/U² = 8` (Dirichlet, totally real cubic). The norm maps
   `A(∅, 2)` onto `{±1}`, because valuations are even and `N(−1) = −1`. So `#(A(∅, 2) ∩ ker N) = 4·#Cl[2]`.
3. **`h(K₁₅₅₆) = 1`.** The primes of norm at most Minkowski's `8.77` are `𝔭₂` and `𝔭₃`, both principal (Kummer–Dedekind
   with `𝓞_K = ℤ[θ]`; 5 and 7 are inert). So `#Sel₂(389a1) ≤ 4`.
4. **`h(K₂₀₃₀₈) ≤ 2`.** `𝔭₅² = (θ/(θ − 2))` is principal. Each of the 13 primes of norm `≤ 31` is joined to
   `⟨[𝔭₅]⟩` by an element whose ideal is that prime times primes already joined.
5. **`h(K₂₀₃₀₈)` is even.** Each `α_P = 2(2x − θ)` has norm `16(2y + 1)²` and even valuations, so its class is in
   `A(∅, 2) ∩ ker N`. The eight products over the three points are distinct classes (non-residue certificates). If
   `h` were odd, `A(∅, 2) ∩ ker N` would be the norm-one unit classes, at most 4 of them. So `h = 2` and
   `#Sel₂(5077a1) ≤ 8`.
6. **Equality.** The point classes give `2² = 4` and `2³ = 8` distinct elements of `μ(E(ℚ))`, so equality holds
   everywhere: `Sel₂ = μ(E(ℚ))`, `E(ℚ)[2] = 0`, rank 2 and rank 3, and `Ш[2] = 0`.

### S51 stage 9(d)(ii). The rank of 389a1 is 2 (`tau-track/TauTrack/Descent/Cubic1556.lean`, `Descent/Rank389.lean`, 27 Nov 2026)

1. **The field.** For `θ` of minimal polynomial `g = X³ + 2X² − 8X + 2` generating `K`, the index formula gives
   `0 < d_K ≤ 1556`. So `K` is totally real with unit rank 2, and Minkowski's bound is `(2/9)√1556 < 9`.
2. **Residue fields.** If `absNorm P = p` is prime, then `𝓞 K ⧸ P ≅ ZMod p` (cardinality `p`), and the image of `θ` is
   a root of `g` in `ZMod p`. A finite check settles each `p`: modulo 3 the only root is 1, and there are none
   modulo 5 or 7.
3. **Class number 1.** A prime `P` of norm `N ≤ 8` contains `N`, and `N` is a prime power (the residue field is
   finite).
   - If `2 | N`, then `2 ∈ P`, so `θ³ = 2(−θ² + 4θ − 1) ∈ P`, so `θ ∈ P`, so `P = (θ)` (norm 2, maximal).
   - If `N = 3`, then `1 − θ ∈ P`, so `P = (1 − θ)` (norm `|g(1)| = 3`, maximal).
   - `N = 5, 7` are impossible by step 2, and 6 is not a prime power.
4. **The descent.** As in 9(c): `Sel₂ ≤ A(∅, 2)` (TauCeti away from 2, the parity of 9(b) at `(θ)`), and
   `#A(∅, 2) = 2^{2+1}·#Cl[2] = 8`. The norm class kills `Sel₂` and is nontrivial at `−1`, so `#Sel₂ ≤ 4`.
5. **Rank.** `2^{rank}·#E[2] ≤ #Sel₂ ≤ 4` with `E[2] = 0` gives `rank ≤ 2`. Stage 8(a) gives `rank ≥ 2`. Then
   `#Sel₂ = 4`, and since `E(ℚ)` is finitely generated and torsion-free, `E(ℚ) ≅ ℤ²`.

### S51 stage 9(d)(iii). The rank of 5077a1 is 3, and `h(K₂₀₃₀₈) = 2` (`tau-track/TauTrack/Descent/Cubic20308.lean`, `Descent/Rank5077.lean`, 27 Nov 2026)

1. **The field.** For `θ` of minimal polynomial `g = X³ − 28X + 50` generating `K`, the index formula gives
   `0 < d_K ≤ 20308`. So `K` is totally real with unit rank 2, and Minkowski's bound is `(2/9)√20308 < 32`.
2. **Norms of linear elements.** `N(a + bθ) = −b³·g(−a/b) = a³ − 28ab² − 50b³`, from `N(r − θ) = g(r)`.
3. **Dedekind's cofactor.** If `α ∈ P`, then `P ∣ (α)`, so `(α) = P·J` with `N(J) = |N(α)|/N(P)`, and
   `[P] = [J]⁻¹` in `Cl(K)`.
4. **The prime above 2.** A prime containing 2 contains `θ³ = 2(14θ − 25)`, hence `θ − 2`. Since `N(θ − 2) = −2`,
   it equals `(θ − 2)`.
5. **The prime `Q` of norm 5.** Modulo 5, `g = X(X² + 2)`, so `θ ∈ Q` and `5 − θ ∈ Q`.
   - Uniqueness: two such primes are coprime, so their product contains `5 − θ`, and `25 ∣ N(5 − θ) = 35` is false.
   - `[Q]² = 1`: `θ = (θ − 2) + 2 ∈ (θ − 2)`, so `(θ) = (θ − 2)·J` with `N(J) = 50/2 = 25`. `Q ∣ J`, because
     `Q ∣ (θ)` and `Q ≠ (θ − 2)`. Then `J = Q·J′` with `N(J′) = 5`, so `J′ = Q`, and `(θ) = (θ − 2)·Q²`.
6. **Small classes.** Let `S = {1} ∪ {[Q]}`. By 5 it is closed under products and inverses. A prime `P` of norm
   `≤ 31`, of norm `p^f`:
   - `p = 2`: `P = (θ − 2)` by 4.
   - `p = 3, 19`: `f = 1` is impossible (`g` has no root mod 3 or 19). `N(P) = 9` would give `(3) = P·J` with `N(J) = 3`,
     a prime of norm 3. `N(P) = 27` gives `P = (3)`.
   - `p = 5`: `N(P) = 5` gives `P = Q`; `N(P) = 25` gives `(5) = P·J` with `N(J) = 5`, so `J = Q`.
   - `f = 1`, `p ∈ {7, 11, 13, 17, 23, 29, 31}`: the residue `z` of `θ` is a root of `g` mod `p`. A linear element
     `a + bθ` with `a + bz ≡ 0` has `N = p·m` with `m ∈ {1, 5, 7, 11}`, and every ideal of norm 1, 5, 7 or 11 has
     already been placed in `S` (7 and 11 first, by the same method with `m ∈ {1, 5}`). Apply 3.
7. **`h ≤ 2`.** Every class contains an ideal of norm `≤ 31` (Minkowski), and that ideal factors into primes of norm
   `≤ 31`, each with class in `S` by 6. So `Cl(K) = S`, and `S` has at most two elements because `Q` is unique.
8. **The descent.** As in 9(d)(ii): `Sel₂ ≤ A(∅, 2)`, at `(θ − 2)` by the parity of 9(b). `#A(∅, 2) = 2^{2+1}·#Cl[2]
   = 8·#Cl[2] ≤ 16`, and the norm class (nontrivial at `−1`) gives `2·#Sel₂ ≤ #A(∅, 2)`, so `#Sel₂ ≤ 8`.
9. **Rank.** `2^{rank} ≤ #Sel₂ ≤ 8` with `E[2] = 0` gives `rank ≤ 3`. Stage 8(b) gives `rank ≥ 3`. So `#Sel₂ = 8`
   and `E(ℚ) ≅ ℤ³`.
10. **`h = 2`.** `16 = 2·#Sel₂ ≤ 8·#Cl[2]`, so `#Cl[2] ≥ 2`. With 7, `h = 2`.

### S51 stage 9(e)(i). The 2-descent identity for TauCeti's `Ш`, and `Ш[2] = 0` for 389a1 and 5077a1 (`tau-track/TauTrack/Descent/ShaTwo.lean`, 27 Nov 2026)

1. **All places as two families.** `Place K = HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K`. A class is Selmer at all
   places iff it is Selmer at every `.inl v` and every `.inr w`. So `Sel_m(τ) = Sel_m(τ∘inl) ⊓ Sel_m(τ∘inr)`: `≤` by
   TauCeti's `selmerGroup_le_comp`, `≥` by cases on the place.
2. **Comparison.** TauCeti's cohomological descent map is an isomorphism from `Sel₂(τ∘inl) ⊓ Sel₂(τ∘inr)` onto the
   explicit `selmerGroup₂ (𝓞 K) Loc`, with `Loc` the infinite completions. So the two have the same order.
3. **`E/2E`.** `E(K)` is finitely generated (Mordell–Weil, TauCeti), so `#E/2E = 2^r·#E[2]`.
4. **The sequence.** `0 → E/2E → Sel₂(τ) → Ш[2] → 0` is exact (TauCeti). Lagrange for `ker s ≤ Sel₂(τ)` gives
   `#Sel₂ = #(Sel₂/ker s)·#ker s = #Ш[2]·#E/2E`, because `s` is onto and `ker s = im δ ≅ E/2E`.
5. **`Ш[2] = 0`.** If `#Sel₂ ≤ 2^r·#E[2]`, then `#E/2E·#Ш[2] ≤ #E/2E`. Here `#E/2E > 0`, because `E/2E` injects into the
   finite `Sel₂(τ)`, and `Ш[2]` is finite. So `#Ш[2] ≤ 1`.
6. **The curves.** For 389a1, `#Sel₂ = 4 = 2²·1`; for 5077a1, `#Sel₂ = 8 = 2³·1`. Both counts use no real cut, so they
   hold for every family of auxiliary local conditions, in particular the infinite completions.

### S51 stage 9(e)(ii). `Ш(37a1)[2] = 0`, and `(0, 0)` generates `E(ℚ)/2E(ℚ)` (`tau-track/TauTrack/Descent/ShaTwo.lean`, 27 Nov 2026)

1. **Towers.** For fields `K → F → G` with `G` an `F`-algebra compatibly with `K`, restricting a class of
   `H¹(G_K, E)` to `F` and then to `G` is restricting it to `G` (TauCeti). So a class that vanishes over `F`
   vanishes over `G`: Selmer for a family `F` implies Selmer for any family `G` over it.
2. **The count at `ℚ_∞`.** Give `ℝ` the `ℚ_∞`-algebra structure of Mathlib's embedding `ℚ_∞ → ℝ`. It is compatible with
   `ℚ`, because two ring maps `ℚ → ℝ` agree. By 1, `Sel₂(finite places, ℚ_∞) ≤ Sel₂(finite places, ℝ)`, so the
   explicit counts satisfy `#Sel₂(ℚ_∞) ≤ #Sel₂(ℝ) ≤ 2` (9(c), with the real cut).
3. **`Ш[2] = 0`.** `2 ≤ 2^1·#E[2] = 2`, and 9(e)(i).
4. **The generator class.** `μ(0, 1/2) = [0 − T]`. Restricted to `ℝ` and evaluated at a root `e` of `f`, it is the
   class of `0 − e` in `ℝ^×/ℝ^{×2}`. There is a root `e ∈ [1/4, 3/8]` by the intermediate value theorem
   (`f(1/4) = 1/64`, `f(3/8) = −37/512`). There `0 − e < 0` is not a square, so `μ(0, 1/2) ≠ 1`. Since `μ(2Q) = 1`,
   `(0, 1/2) ≠ 2Q`.
5. **`E/2E = {0, [P]}`.** `#E/2E = 2^1·1 = 2`, and `[P] ≠ 0` by 4. A group of order 2 is `{0, [P]}`.

### S51 stage 10(a). Codimension 2 on `Eⁿ`: the counts, the span, the pole (`scripts/numerics/codim2_powers.py`, 27 Nov 2026)

Arguments by hand on cited facts, with the linear algebra and the arithmetic asserted by the script. Not Lean
(10(b)).

1. **Hodge classes are invariants.** `H^*(Eⁿ) = Λ(V ⊗ ℚⁿ)`, and the Hodge classes are the invariants of
   `Hg(Eⁿ) = Hg(E)`, which acts on `V` alone (`[source, S]`). The group is connected, so its invariants are the
   common kernel of its Lie algebra acting by derivations: `e, f` for `SL(V)`, and `J` for `U(1)`.
2. **The count.** `e, f, h` span `sl₂`, with `h` acting on `Λ^k` with the weights `a − b`. A finite-dimensional
   `sl₂`-module has `m₀ − m₂` invariants: `m₀` counts the summands of odd dimension, and `m₂` those of odd
   dimension at least 3. `J` is diagonalisable over `ℂ`, with eigenvalues `±i` on `V`. On `Λ^k` its eigenvalue
   `i(a − b)` has the same multiplicity `m_{a−b}`, so its kernel has dimension `m₀`. In degree 4: `m₀ = C(n, 2)²` and `m₂ = C(n, 3)·C(n, 1)`.
3. **The squeeze.** The derivation matrices `D` and the products `P` have integer entries. For an integer matrix
   the rank over `𝔽_p` is at most the rank over `ℚ` (a nonzero minor modulo `p` is a nonzero minor). If `DP = 0`,
   then `rank_p P ≤ rank_ℚ P ≤ dim_ℚ ker D = N − rank_ℚ D ≤ N − rank_p D`. When the two ends agree, every
   inequality is an equality.
4. **The trace.** If Frobenius on `H¹` has eigenvalues `α, ᾱ`, then on `Λ⁴(V ⊗ ℚⁿ)` its eigenvalues are the
   products over 4-subsets, and the trace is `e₄` of the multiset `{α, ᾱ}ⁿ`, that is `[u⁴](1 + a_pu + pu²)ⁿ`.
   Grouping by weight, the trace is `Σ_w m_w·α^{(4+w)/2}ᾱ^{(4−w)/2}`. Written in characters of `Sym^0`, `Sym²` and
   `Sym⁴` of `H¹`, twisted to weight 4, this is `d₀p² + d₂p·χ₂ + d₄·χ₄`, with `χ₂ = a² − p` and
   `χ₄ = a⁴ − 3a²p + p²`.
5. **The pole.** `ζ(s − 2)^{d₀}` has a pole of order `d₀` at `s = 3`. The other factors are finite and nonzero
   there (cited). For `E_i` over `ℚ`, `Sym⁴` contributes one more `ζ(s − 2)` (its middle character is trivial:
   Frobenius at an inert prime acts on it by `+p²`), so the order is `d₀ + d₄`. The identity
   `C² − nC(n, 3) + C(n, 4) = C(C + 1)/2` with `C = C(n, 2)` is asserted.

### S51 stage 10(b). Codimension 2 on `E²`, `E³` in Lean (`tau-track/TauTrack/HodgeOnPowers/CodimTwo.lean`, 27 Nov 2026)

1. **Cast.** Over `ℚ`: `M'B' = 0`, `C'B' = d·1`, `d·1 − B'C' = X'M'` (`Matrix.map_mul`, `map_cast_smul_one`).
2. **`ker ⊆ range`.** If `M'v = 0`, then `(d·1 − B'C')v = X'M'v = 0`, so `v = B'(d⁻¹C'v)`.
3. **`range ⊆ ker`.** `M'B'w = 0`.
4. **Injective.** `B'w = B'w'` gives `d·w = C'B'w = C'B'w' = d·w'`.
5. **Span.** `range B' = span` of its columns (`Matrix.range_mulVecLin`), the selected vectors; all given vectors lie
   in the kernel (`decide`), so the kernel is their span, of dimension `r` (`finrank_range_of_inj`).
6. **The instances.** Each identity is a finite computation on integer matrices, checked by `decide +kernel`.

### S51 stage 10(c). Codimension 3 on `E⁶`, and the integral index in codimension 2 (`scripts/numerics/codim3_index.py`, 27 Nov 2026)

`[script]` for the numbers, `[hand]` for the reductions.
1. **Set-up** (as 10(a)). `Hᵏ(Eⁿ, ℤ) = Λᵏℤ^{2n}`; the Hodge classes are the common kernel of the Lie algebra of the
   Hodge group (`e`, `f` of `SL₂` without CM; `J` for `E_i`), acting by derivations.
2. **Over `ℚ`.** `rank_p(products) ≤ rank_ℚ(products) ≤ dim_ℚ(kernel) ≤ dim_p(kernel)`, `p = 2³¹ − 1`. Equality of the two
   ends forces equality throughout: products of `k` divisor classes span. At `(n, k) = (6, 3)` the dimension is the
   Narayana number `N(7, 4) = 175` (no CM) and `C(6, 3)² = 400` (`E_i`).
3. **Over `ℤ`.** `Hdg⁴_ℤ` is the kernel inside `Λ⁴ℤ^{2n}`, a saturated lattice. The products have full rank, so their
   saturation is `Hdg⁴_ℤ`, and the index of their `ℤ`-span is the product of the elementary divisors of the generator
   matrix (Smith normal form). It is 1 for `n = 2, 3, 4`, with and without CM.
4. **The divided squares.** `D ∧ D = 2Σ_{i<j} d_i ∧ d_j`, so `D²/2` is integral; adding these changes nothing.

### S51 stage 11. Odd analytic rank for 37a1 (`tau-track/TauTrack/BirchSwinnertonDyer/AnalyticRank37.lean`, 27 Nov 2026)

1. **`a_p = −ε_p`.** TauCeti `qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul` at `p ∥ p` (`¬ p² ∣ p`), weight 2.
2. **`ε_p = ε_N`.** `atkinLehnerSign_self` at `N = p`.
3. **Parity.** `neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign`: `(−1)^r = i²·ε_N = −1`, so `r` is odd.
4. **Continuations.** A continuation `F` of `L(E, s)` equals `L(f, s)` on its domain (S48's
   `eqOn_of_differentiable_of_eq_on_lt_re`, with `LSeries_qExpansion_coeff_eq` on `Re s > 2` and modularity);
   `U` is open, so `F` and `L(f, ·)` agree near 1 and have the same order there (`analyticOrderAt_congr`).
5. **`rank ≤ ord`.** `rank = 1` (stage 9(c)) and an odd number is `≥ 1`.

### S51 stage 11, addendum. Parity read off `a_p` at every weight (27 Nov 2026)

`a_p = −ε_p·(√p)^{k−2}` (TauCeti, `p ∥ p`), `ε_p = ε_N`, `(−1)^r = i^k ε_N`; multiply and use `ε_N² = 1`
(`linear_combination`).

### S51 stage 11, addendum (b). Statements of the generalised conjecture (`tau-track/TauTrack/BirchSwinnertonDyer/GeneralisedStatements.lean`, 27 Nov 2026)

1. **Codimension 1.** `CentreClause` depends on `CH` only through `finrank ℤ`, which an `≃+` preserves
   (`toIntLinearEquiv.finrank_eq`); apply to TauCeti's `toClassEquiv`.
2. **Odd order.** `ord = finrank` and odd give `finrank ≥ 1`, so a linearly independent `f : Fin 1 → CH`
   (`exists_linearIndependent_of_le_finrank`); `n • f 0 = 0` forces `n = 0` (`linearIndependent_iff'`).
3. **Sign.** `(−1)^r = i^k ε_N = −1` (TauCeti) gives `r` odd; at prime level, `a_p(−1)^r = −a_p` with `a_p ≠ 0`.
4. **Triple product.** Expand the eight factors (`Fintype.prod_prod_type`) and `ring`.
5. **`H⁴(Eⁿ)`.** `∏_{j∈S} e_j = α^a β^{4−a}` with `a` the number of even coordinates (`prod_filter_mul_prod_filter_not`);
   group by `a` (`Finset.prod_comp`); the image and fibre sizes by `decide +kernel` (`3, 9, 3`; `1, 16, 36, 16, 1`);
   match each target factor to a `fourFactor` atom and `ring`.
6. **Edge.** `(s − 1)ζ(s) → 1` (Mathlib's `riemannZeta_residue_one`), so `(s − 1)^d ζ(s)^d G(s + 2) → G(3)`; shift by 2
   (S41's `HasPoleOfOrder.comp_sub`).

### S51 stage 12(A). The Heegner points of 389a1 vanish (`scripts/numerics/heegner_389a.py`, 27 Nov 2026)

`[script]` for 1–2, `[source, P]` Gross–Zagier and `[hand]` for 3.
1. **The lattice.** `Λ_E` from the curve by the AGM. The periods of `f` along ten elements of `Γ₀(389)` lie in `Λ_E`
   with integer coordinates and generate it.
2. **The point.** For each fundamental discriminant `−d ≥ −120` with 389 split, `y_K` is the sum over the class group
   of `∫_{τ_Q}^{i∞} 2πi f(z) dz` modulo `Λ_E`. Both coordinates are integers to `10⁻²⁰`: `y_K = 0`.
3. **Why.** `ĥ(y_K) = c·L′(E/K, 1)` with `c ≠ 0`, and `L(E/K, s) = L(E, s)·L(E_{−d}, s)`. The root number of `E` is
   `+1` and `L(E, 1) = 0` (stage 7), so `ord L(E, s) ≥ 2`; the sign over `K` is `−1`, so `ord L(E/K, s)` is odd and at
   least 3. So `L′(E/K, 1) = 0`, `y_K` is torsion, and `E(K)_tors = 0` here.

### S51 stage 12(B). The Mazur–Tate elements lie in `I^r` (`scripts/numerics/mazur_tate.py`, 27 Nov 2026)

`[script]`, with Mazur–Tate's conjecture `[source, P]` and `[hand]` for 2–3.
1. **The symbols.** `[r] = φ⁺({∞, r})`, with `φ⁺` stage 7's integer plus-eigenvector on Manin symbols, evaluated by
   Manin's trick: the continued fraction of `r` cuts `{∞, r}` into unimodular paths.
2. **The element.** `θ_ℓ = Σ_{a ∈ G}[a/ℓ]σ_a ∈ ℤ[G]`, `G = (ℤ/ℓ)^×`. With a generator `g`, `ℤ[G] ≅ ℤ[T]/((1 + T)^{ℓ−1} − 1)`
   and `I = (T)`, so membership in `I^k ⊗ ℤ_(p)` is a finite linear test on the coefficients.
3. **The degree.** The augmentation of `θ_ℓ` is `Σ[a/ℓ] = (a_ℓ − 2)[0]` (the Hecke relation). At ranks 1 and 2,
   `[0] = 0` (stage 7), so `θ_ℓ ∈ I`.
4. **The order.** At 37a1 `θ_ℓ ∉ I² ⊗ ℤ_(p)` at 96 of 108 pairs; at 389a1 `θ_ℓ ∈ I² ⊗ ℤ_(p)` at all 108 pairs, and
   `∉ I³ ⊗ ℤ_(p)` at 96. The tests are local at odd `p` because the normalisation of `φ⁺` can rescale by a power of 2.

### S51 stage 12(C)(i). `Ш(389a1)[p^∞]` is finite at `p = 3, 5, 7, 11, 13` (`scripts/numerics/padic_L.py`, 27 Nov 2026)

`[script]` for step 1, `[Lean]` for step 2, `[source]` for steps 3, 4 and 6 (`docs/batches/S51-sources.md` §9), `[hand]`
for 5.
1. **The order is at most 2.** The coefficient `a₂` of `L_p(E, T)` is computed exactly modulo `p^{n−1}` from the
   Riemann sum of the Mazur–Swinnerton-Dyer measure, and is a unit; so `ord_{T=0} L_p ≤ 2`.
2. **The rank is 2.** `finrank_point_curve389a1` (stage 9(d)(ii)); the Kummer map puts `E(ℚ) ⊗ ℚ_p/ℤ_p` inside
   `Sel_{p^∞}(E/ℚ)`, so its `ℤ_p`-corank is at least 2.
3. **Kato** (Thm 17.4(1), (2); good ordinary reduction is the only hypothesis). `X(E/ℚ_∞)` is `Λ`-torsion, and
   `length_𝔭 X ≤ ord_𝔭 L_p` at every height-one prime `𝔭 ∌ p`; at `𝔭 = (T)`: `ord_T char(X) ≤ ord_T L_p`.
4. **Mazur's control theorem.** `Sel_{p^∞}(E/ℚ) → Sel_{p^∞}(E/ℚ_∞)^Γ` has finite kernel and cokernel, so the corank
   of `Sel_{p^∞}(E/ℚ)` is the `ℤ_p`-rank of `X/TX`.
5. **Structure theorem.** `X ~ ⊕ Λ/(f_i)`, so `rank_{ℤ_p} X/TX` is the number of `i` with `T ∣ f_i`, at most
   `ord_T char(X)`. Hence `2 ≤ corank Sel ≤ ord_T char(X) ≤ ord_T L_p ≤ 2`: the corank of `Ш[p^∞]` is
   `corank Sel − rank = 0`, and a cofinitely generated `ℤ_p`-module of corank 0 is finite.
6. **Non-degeneracy.** `ord_T char(X) = r`, so by Schneider and Perrin-Riou (Stein–Wuthrich Thm 6.1) the `p`-adic height
   pairing is non-degenerate.

### S51 stage 12(C)(ii). `Ш(389a1)[p^∞] = 0` at `p = 5, 7, 11, 13` (`scripts/numerics/padic_regulator.py`, 27 Nov 2026)

`[script]` for steps 1–2, `[Lean]` and 12(C)(i) for step 3, `[source]` for steps 4–5, `[hand]` for 6.
1. **The formula.** `a₂(λ_E)·log_p(γ)² = (1 − 1/α)²·Reg_p` modulo `p^{n+1}`, both sides of valuation 2. The regulator
   is in Stein–Wuthrich's normalisation, and `L_p` is normalised by `Ω_E`.
2. **Big image.** `a_ℓ ≢ 1 + ℓ (mod p)` for some `ℓ`, so `ρ̄_{E,p}` is irreducible.
3. **Orders.** `ord_T L_p = 2 = rank = ord_T char(X)` (12(C)(i)).
4. **Kato, integral.** `ρ̄_p` irreducible and `E` semistable give `ρ̄_p` surjective (Serre). For `p ≥ 5` this gives
   `ρ_p` surjective (Stein–Wuthrich 7.2), so Kato's 17.4(3) applies: `char(X) ∣ L_p` in `Λ`, whence
   `v_p(char(X)^*) ≤ v_p(L_p^*)` for the leading coefficients at `T = 0` (equal orders).
5. **Schneider and Perrin-Riou.** With the `p`-adic height non-degenerate (step 1: `Reg_p ≠ 0`),
   `char(X)^* = (1 − 1/α)²·Reg_γ·#Ш[p^∞]·∏c_v/#E(ℚ)_tors²` up to a `p`-adic unit.
6. **Conclusion.** `v_p(#Ш[p^∞]) ≤ v_p(L_p^*) − v_p((1 − 1/α)²Reg_γ) = 0` by step 1, so `Ш[p^∞] = 0`.

### S51 stage 12(D). BSD at rank 2 over `𝔽_q(E)`, from the Euler product (`scripts/numerics/function_field_bsd.py`, 27 Nov 2026)

`[script]`, with Milne 1968, Theorem 3 `[source, P]`, and `[hand]` for 1–2.
1. **The points.** For the constant curve `E` over `K = 𝔽_q(C)`, `C = E`: `E(K) = Mor(C, E) = E(𝔽_q) ⊕ Hom(C, E)`
   (a morphism is a translate of a homomorphism). So `E(K)_tors = E(𝔽_q)` and the free part is `End_{𝔽_q}(E)`, of rank 2
   for ordinary `E`.
2. **The heights.** The canonical height is `deg` times `log q`, so the Gram matrix of `ℤ[π]` is `[[2, a], [a, 2q]]`, of
   determinant `4q − a²`. `End(E) ⊇ ℤ[π]` with index `n`, so `Reg = (4q − a²)/n²`.
3. **The `L`-function.** The Euler product over the places of `C`, to degree 12, times `D(T)` equals
   `(1 − qT)²(1 − (a² − 2q)T + q²T²)`: a zero of order 2 at `T = 1/q`, with leading coefficient `(4q − a²)/#E(𝔽_q)²`.
4. **The match.** `L* = #Ш·Reg/#E(K)_tors²` with `#Ш = n²`, Milne's corollary. Over `𝔽_{p²}` with `a_p = 0`, Frobenius
   is the scalar `−p` and the order is 4.

### S51 stage 12(E). Kolyvagin's class `κ₅` of 389a1 is non-zero (`scripts/numerics/kolyvagin_389a.py`, 27 Nov 2026)

`[script]` for steps 1–4, `[memory]` for the construction of `κ₅` (Gross 1991; Kolyvagin).
1. **The points.** Compute the six Heegner points `y_i = σ^iy₅` over `K₅` (`K = ℚ(√−7)`, conductor 5) at 60 digits,
   indexed by `Pic(O₅) = ⟨[2, −1, 22]⟩`. Check `Tr y₅ = a₅y_K` (both 0) and `τy_i = −y_{2−i}`.
2. **Algebraic data.** Recognise `F = ∏(T − x_i)`, `H = ∏(T − x_ix_{i+1})` and `H₂ = ∏(T − Y_iY_{i+1})` in `ℚ[T]`
   (residual `< 10⁻⁴⁵`; denominators `5^a7^b`). Each is invariant under the dihedral group.
3. **Reduction.** For a prime `q = x² + xy + 44y²` (split completely in `K₅`) and a prime `𝔔 ∣ q`, the reductions of
   `(x_i, Y_i)` satisfy `F`, `H` and `H₂` modulo `q`. So the true reduction is among the labellings of the roots that
   respect them (24 at the primes used).
4. **Non-divisibility.** At `q = 659`, `Σ i·y_i` is not in `3E(𝔽_q)` for any of the 24. Reduction carries
   `3E(K₅)` into `3E(𝔽_q)`, so `P₅ ∉ 3E(K₅)`.
5. **The class.** `E(K₅)` is torsion-free (reduction at 179 and 191), so the Kummer map `E(K₅)/3 → H¹(K₅, E[3])` is
   injective and restriction from `K` is injective: `κ₅ ≠ 0`.

### S51 stage 12(F). Geodesic periods vanish at ranks 1 and 2 (`scripts/numerics/geodesic_wall.py`, 27 Nov 2026)

`[script]` for 1–3, `[source, P]` and `[hand]` for 4.
1. **The cycle.** For `D > 0` and a form `Q = [a, b, c]` of discriminant `D` with `N ∣ a`, the automorph `γ_Q` (from the
   fundamental unit) fixes the roots of `Q`; the closed geodesic is the image of `{r, γ_Q r}`, a modular symbol.
2. **The period.** `p(Q) = φ⁺({r, γ_Q r})`, exact by Manin's trick; `P_D = Σ_Q p(Q)` over the narrow class group.
3. **The law.** `(2πi·period)² = L(f, 1)·g(χ)·L(f ⊗ χ, 1)` (S48 stage 8(c)(ii), Lean at `D = 5`), so `P_D = 0` whenever
   `L(f, 1) = 0`: at 37a1 and 389a1 for every tested `D`. Genus characters give `p` and `−p`, so the twisted sum `2p`
   is not zero.
4. **The other side.** For real `K` with `p` inert the sign is `−1` and Darmon's points carry `L′(E/K, 1) =
   L′(E, 1)L(E_D, 1) + L(E, 1)L′(E_D, 1)`, which is 0 at 389: their trace is torsion, the same wall as 12(A).

### S51 stage 13. The seed `X × X̂` is S47's member `seedP Z`; `Sp(M)` fixes its Weil classes (`TauTrack/WeilSeed/Coordinates.lean`, `Member.lean`, `Transport.lean`, 27 Nov 2026)

`[Lean]` for steps 1–4; `[hand]` and `[memory]` (Milne) for step 5.
1. **Eigenvectors.** Write `Z = X + iY`. Then `Z̄ = X − iY`, and `J_Z = [[−XY⁻¹, −Y − XY⁻¹X], [Y⁻¹, Y⁻¹X]]`.
   Multiplying blocks gives `J_Z·(−Z̄, 1)ᵀ = i·(−Z̄, 1)ᵀ` and `J_Z·(−Z, 1)ᵀ = −i·(−Z, 1)ᵀ`; this is where
   `i² = −1` enters. So `J_Z·P = P·J₀` (`cx_siegelJ_mul_seedP`).
2. **Invertible.** `det P = det(−Z̄ − (−Z)) = det(2iY) = (2i)^k det Y ≠ 0`, using the Schur complement with the
   identity block (`det_fromBlocks_one₂₂`). So `Jfam k k P = P·J₀·P⁻¹ = J_Z` (`jfam_seedP`).
3. **`K`-coordinates.** `Φ = [−i√d·J | 1]`. Blockwise:
   - `Φ·η = [d·J | −(−i√d)·1]`, and `(i√d)·(−i√d) = d`, so `Φ·η = i√d·Φ`;
   - `Φ·dualJ M = [−i√d·J·(−Mᵀ) | M]`, and `−J·Mᵀ = M·J` when `M J Mᵀ = J` and `M² = −1`, so `Φ·dualJ M = M·Φ`;
   - `Φ` is injective: real parts give `m`, imaginary parts give `Jx`, and `J` is invertible.
   With step 2, `seed_member` follows.
4. **`Sp(M)`.** From `g J gᵀ = J` and `gᵀ J g = J`: `J·g^{−T} = g·J` and `J·g = g^{−T}·J`. These give
   `η·lefAct g = lefAct g·η` and `Φ·lefAct g = g·Φ`, and `det g = 1` is Mathlib's `SymplecticGroup.det_eq_one`
   (`lefAct_kLinear_det_one`).
5. **Lefschetz** (`[hand]`, `[memory]`). The Lefschetz group of `X × X̂ ≅ X × X` centralises `M₂(ℚ) ⊆ End⁰`, so it
   lies in `Sp(M)` acting diagonally, which is `lefAct` in the coordinates `M* ⊕ M`. The Weil classes are `Re Ω` and
   `Im Ω`, and `Ω` is scaled by the `K`-determinant, which is 1. So they are invariants of the Lefschetz group, and by
   Milne (1999) they are products of divisor classes.

### S51 stage 14. Eta quotients of prime level form one chain spaced by the cuspidal index (`scripts/numerics/eta_span.py`, 27 Nov 2026)

`[hand]`, asserted by enumeration (primes `< 1000` and 5077, weights `≤ 48`).
1. **Ratios.** If `η^aη_p^b` and `η^{a′}η_p^{b′}` have weight `k` and trivial character on `Γ₀(p)`, then
   `c = a − a′ = b′ − b`, and their ratio is `u^c`, `u = η(z)/η(pz)`.
2. **The step.** The congruences `a + pb ≡ 0 ≡ pa + b (mod 24)` give `c(p − 1) ≡ 0 (mod 24)`, and evenness of `b`
   gives `2 ∣ c`. So `c` is a multiple of `lcm(2, 24/gcd(24, p − 1)) = 24/gcd(12, p − 1) = r_p`.
3. **Orders.** `ord_∞ u^{r_p} = r_p(1 − p)/24 = −n_p`, with `n_p = (p − 1)/gcd(12, p − 1)`, the numerator of
   `(p − 1)/12`. The two orders of a weight-`k` eta quotient add up to `(p + 1)k/12`. So holomorphic ones have
   `ord_∞ ∈ [0, (p + 1)k/12]` in a single class modulo `n_p`: at most `⌊(p + 1)k/(12n_p)⌋ + 1` of them, linearly
   independent because their leading exponents differ.
4. **Spanning.** `dim S_k(Γ₀(p)) = (k − 1)(g − 1) + ⌊k/4⌋ε₂ + ⌊k/3⌋ε₃ + (k/2 − 1)·2` for `k ≥ 4`, which grows like
   `(p + 1)(k − 1)/12`. Comparing with step 3: for `n_p ≥ 2` spanning fails once `p` or `k` is moderate. The
   enumeration finds the exceptions (D): the genus-0 primes (`n_p = 1`) and `(11, 2)`.

### S51 stage 15(a). Witnesses for the Künneth and Poincaré inputs (`TauTrack/CyclesOnTori/InputWitnesses.lean`, 27 Nov 2026)

`[Lean]`.
1. `kunnethInput_model`: `LinearEquiv.refl`.
2. `not_kunnethInput_off`: an equivalence would carry finrank `0` (the off structure's Hodge classes form a
   subsingleton, `subsingleton_hodgeClasses_off`) to finrank `404` (`finrank_hodgeClasses_kunnethModel`).
3. `poincareFormula_top`: every class lies in `⊤`.
4. `not_poincareFormula_bot`: at a point of the locus and `d = 0`, `esymmClass g 0 = 1`
   (`esymmF_zero`), and `1 ∉ ⊥` since the exterior algebra is non-trivial.

### S51 stage 15(b). The polarised transport and the finite centre clause (S48 `WeilSeed/MarkmanShape.lean`, S51 `BirchSwinnertonDyer/GeneralisedStatements.lean`, 27 Nov 2026)

`[Lean]`.
1. `isKRational_sigForm`: on the diagonal the entries are `1` (take `a = 1, b = 0`) and `−1` (`a = −1, b = 0`); off the
   diagonal `0` (`a = b = 0`).
2. `isPolarisedBy_one`: `Jfam p q 1 = J₀` (`inv_one`). Hermitian: the conjugate transpose of a diagonal matrix is the
   diagonal of the conjugates, and `±1` are real. Unitary: `J₀ᴴ·H·J₀` is diagonal with entries `conj(i)·1·i = 1` and
   `conj(−i)·(−1)·(−i) = −1`. Positive: `(−i)·H·J₀` is diagonal with entries `−i·1·i = 1` and `−i·(−1)·(−i) = 1`,
   so it is `1` (`diagonal_smul`), and `PosDef.one`.
3. `weil_algebraic_of_semiregularTransport`, `weil_algebraic_of_seed`: the transport now has two more antecedents
   (`IsKRational d H`, every member polarised by `H`); the proofs pass `hH` and `hpol` through.
4. `CentreClause` is `Module.Finite ℤ CH ∧ ord = finrank`. `CentreClause.congr`: finiteness transfers along the
   equivalence both ways (`Module.Finite.equiv`), and `finrank` is invariant. `centreClause_classGroup_iff`: the
   finiteness of `E(ℚ)` is TauCeti's `moduleFinite_point_of_numberField`, so BSD's rank clause is equivalent to the
   centre clause for `E(ℚ)` (`and_iff_right`), and then for `Cl(ℚ[E])` by `Point.toClassEquiv`. The witnesses: `ℤ` is
   finite; `PUnit` fails on the second conjunct.
5. `seed_member` (now `d > 0`): `kMat_mulVec_injective` is the new first conjunct; the rest as before, with
   `kMat_mul_eta` at `hd.le`.

### S52 step 1. 11a3 has rank 0: the descent image is trivial (`tau-track/TauTrack/ParityDescent/Rank11.lean`, `ParityDescent/ParityObstruction11.lean`, `ParityDescent/Cubic44.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. `W : y² = x³ − x² + 1/4`, `β = 2T`, `β³ − 2β² + 2 = 0`, `η = 1 − β`.
1. **The field** (`Cubic44`). The index formula gives `−44 ≤ d_K < 0`: one complex place, one real. Minkowski's bound
   is `(4/π)(2/9)√44 < 2`, so every ideal is principal. Unit rank 1. A prime containing 2 contains
   `β³ = 2(β² − 1)`, so it is `(β)`, of norm 2.
2. **Unramified.** A class in the image of `μ` is in TauCeti's Selmer group. Away from 2, `disc f = −11/16` has
   valuation at most 1, so TauCeti's `selmerGroup₂_le_selmerGroupA` applies. At `(β)` the norm is a square, and
   `v_β = v₂ ∘ N` (S51 `ParityAtTwo`), so the valuation is even. So the image lies in `A(∅, 2)`.
3. **The count.** `#A(∅, 2) = 2^{1+1}·#Cl[2] = 4`. The norm class is non-trivial at `−1`, so its kernel on
   `A(∅, 2)` has at most 2 elements. It contains `1` and `[η]` (`N(η) = 2³·f(1/2) = 1`).
4. **Coordinates.** Every `s ∈ A` has `4s = U + Vβ + Wβ²` (reduce a polynomial modulo `f`). Then
   `16(1 − β)s² = iii − ii·β − i·β²`, by expanding and reducing with `β³ = 2β² − 2` (`linear_combination`). `1`,
   `β`, `β²` are independent (a polynomial of degree `≤ 2` divisible by `f` is 0).
5. **`[η] ≠ 1`.** `1 = η·s²` gives `i = 0`, `ii = 0`, `iii = 16`; scaled by 4, the system of `no_rat_one`.
6. **`[η]` is not the class of a point.** `x − T = η·s²` gives `i = 0`, `ii = 8`; scaled by 2, the system of
   `no_rat_point`. (`f` has no rational root, so the class of `(x, y)` is that of `x − T`.)
7. **The two systems.** Over a common denominator the unknowns are integers `(a, b, c, d)`. Modulo 4 the equations
   force all four even (`decide` on `ℤ/4`); halving gives a solution with smaller `|d|`; strong induction on `|d|`
   gives `d = 0`, which a denominator is not.
8. **Conclusion.** By 3, 5, 6 a class in the image is `1`. So `range μ = ⊥`, and TauCeti's
   `card_range_μ : #range μ = 2^rank·#E(ℚ)[2]` gives `2^rank ∣ 1`: rank 0. With `card_torsion_curve11a3`,
   `#E(ℚ) = 5`.

### S52 step 1(b). The 5-isogeny `X₁(11) → X₀(11)`; rank 0 for 11a1 (`tau-track/TauTrack/ParityDescent/Isogeny11.lean`, `BirchSwinnertonDyer/Curve11ThreeInputs.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. `x`, `y` the generic point of `E₃ : y² + y = x³ − x²`; `D = x(x − 1)`.
1. **Vélu's functions** (`[hand]` for the derivation). With `Φ = ⟨(0, 0)⟩`: `t = 2`, `w = 4`, so the quotient is
   `y² + y = x³ − x² − 10x − 20`, and `X′ = N_X/D²`, `Y′ = N_Y/D³`.
2. **The equation.** `x ≠ 0` and `x ≠ 1` in the function field (the valuation of `x` at infinity is `exp 2`). The
   cleared identity is `linear_combination c(x) * (y² + y = x³ − x²)`; dividing by `D⁶` gives the equation of `E₁`
   at `(X′, Y′)`.
3. **The pole.** `N_X` and `D²` are polynomials in `x` of degrees 5 and 4, so the valuation of `X′` at infinity is
   `exp(2·5 − 2·4) = exp 2` (TauCeti's `infinityPlace_algebraMap_polynomial`). So `X′` is transcendental.
4. **The isogeny.** TauCeti's `functionFieldLift` gives `ℚ(E₁) → ℚ(E₃)` from 2 and 3, and
   `mapsInfinity_of_one_lt_infinityPlace` gives pointedness from the pole.
5. **The rank.** `finrank_pointModTorsion_eq` for the non-zero `Hom`: the ranks modulo torsion agree. The torsion
   submodule has rank 0, so `finrank ℤ E₁(ℚ) = finrank ℤ E₃(ℚ) = 0`.
6. **BSD.** S48's `birchSwinnertonDyer_11a1` with the `rank` field filled by 5.

### S52 step 1(c). `Sel₂(11a3) = 1` and `Ш(11a3)[2] = 0` (`tau-track/TauTrack/ParityDescent/Selmer11.lean`, `ParityDescent/ParityObstruction11.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. `L` a field over `ℚ`, `O` a valuation ring of `L`, `ρ : O → ℤ/4`.
1. **Scaling.** Among `U, V, W, D` (with `D ≠ 0`) pick the one of largest valuation and divide by it: all four
   land in `O` and one is `1`.
2. **The systems over `L`.** They are homogeneous, so the scaled unknowns satisfy them in `O`; apply `ρ`; step 1's
   lemma modulo 4 makes every reduction even; `ρ(1) = 1` is not.
3. **No root.** A root `x` of `f` gives `β = 2x` with `β³ − 2β² + 2 = 0`. If `β ∈ O`, reduce: no root in `ℤ/4`. If
   not, `γ = β⁻¹ ∈ O` and `1 − 2γ + 2γ³ = 0`: no root in `ℤ/4` either.
4. **Coordinates over `L`.** The lemmas of step 1 (`4s = U + Vβ + Wβ²`, independence, the expansion of
   `(1 − β)s²`) hold unchanged for `L[T]/(f)`.
5. **The local condition.** If `[η]` restricted to `L` were the class of a point of `E(L)`: for the point at
   infinity, `η` would be a square (system two); for `(x, y)`, by 3 the class is that of `x − T`, and
   `x − T = η·s²` (system one). Both are impossible.
6. **At 2.** `L` the completion of `ℚ` at 2, `O` its integers, `ρ` Mathlib's `toZModPow 2` through
   `adicCompletionIntegersEquiv`.
7. **`Sel₂`.** A Selmer class is unramified of square norm, so `1` or `[η]` (step 1); `[η]` fails at 2.
8. **`Ш[2]`.** S51's `sha_torsionBy_two_eq_bot`: `#Sel₂ = 1 ≤ 2⁰·1`.

### S52 step 1(d). `#Sel₂(37a1) = 2` with no real place (`tau-track/TauTrack/ParityDescent/Parity37.lean`, `ParityDescent/CubicCoords.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. `θ = 2T`, `θ³ − 4θ + 2 = 0`, `t = θ − 1`.
1. **Coordinates** for any monic cubic (`exists_coords_cubic`, `coords_eq_zero_cubic`), and
   `16(θ − 1)s² = r₀ + r₁θ + r₂θ²` by `linear_combination` with the relation `4T³ − 4T + 1 = 0`.
2. **The systems.** "`x − T = t·s²`" is `r₂ = 0`, `r₁ = −8`; "`1 = t·s²`" is `r₂ = 0`, `r₁ = 0`, `r₀ = 16`. Scaled
   and made homogeneous, both force all coordinates even modulo 4 (`decide`); with `exists_scaling` they have no
   solution over a field with a valuation ring reducing modulo 4.
3. **No root.** `θ³ − 4θ + 2` has no root modulo 4, nor does the equation of `θ⁻¹`.
4. **The local condition.** As step 1(c): `[t]` is not the class of a point over the completion at 2.
5. **Counting.** `N` = unramified classes of square norm. `−1 ∈ A(∅, 2) ∖ N`, so `2·#N ≤ 8`. `t ∈ N ∖ Sel₂`, so
   `2·#Sel₂ ≤ #N`. Hence `#Sel₂ ≤ 2`. (`two_mul_card_le_of_notMem`: `H` and `tH` are disjoint in `N`.)
6. **Equality.** TauCeti's `pow_rank_le_card_selmerGroup₂` with rank 1 and trivial 2-torsion (S51).

### S52 step 2(a). The Hecke relation on every path between cusps (`tau-track/TauTrack/ManinSymbols/HeckeRelation.lean`, 27 Nov 2026)

`[Lean]`, standard axioms.
1. **A path is `g{0, ∞}`.** Two distinct cusps are `g·0` and `g·∞` for a rational matrix `g` of positive
   determinant (TauCeti).
2. **Integrate the eigen-equation.** `f|diag(p, 1) + Σ_j f|(1 j; 0 p) = λf` (S36), integrated from `g·0` to `g·∞`.
   The integral is additive over the `p + 1` terms because each `f|δ|g = f|(δg)` is integrable along the imaginary
   axis (S36), and `∫_a^b f|δ = ∫_{δa}^{δb} f` (TauCeti's `cuspIntegral_slash`).
3. **Bottom rows.** For `g, h ∈ SL₂(ℤ)` the lower-left entry of `hg⁻¹` is `c′d − d′c`. If `N` divides it then
   `hg⁻¹ ∈ Γ₀(N)` and the symbols agree (S36's `sym_mul_left`).

### S52 step 2(b). `T₂` on Manin symbols (`tau-track/TauTrack/ManinSymbols/HeckeTwo.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. `g = (a b; c d) ∈ SL₂(ℤ)`, `N` an odd prime.
1. **Ends from columns.** For a rational matrix `G`, `G·0` is the ratio of the second column and `G·∞` of the
   first; proportional columns give the same cusp.
2. **Determinant 2.** `M = (p q; r s)`, `ps − qr = 2`. First column even: `M·0`, `M·∞` are the ends of the symbol of
   `(p/2 q; r/2 s)`. Second column even: of `(p q/2; r s/2)`. Otherwise `p + q = 2u`, `r + s = 2v`, and
   `(u q; v s)`, `(p u; r v)` have determinant `(ps − qr)/2 = 1`; the first runs from `M·0` to `u/v`, the second
   from `u/v` to `M·∞`.
3. **The three matrices.** `diag(2, 1)·g = (2a 2b; c d)`: by the parity of `c`, `d` the path is `R(c : 2d)`,
   `R(2c : d)`, or `R(c + d : 2d) + R(2c : c + d)`. `(1 j; 0 2)·g = (A B; 2c 2d)` with `A = a + jc`, `B = b + jd`:
   by the parity of `A`, `B` the same three outcomes (after scaling the row by 2, which is invertible modulo `N`).
4. **Each outcome once.** `ad − bc = 1` is odd. Going through the parities of `a, b, c, d` (ten of the sixteen
   are excluded by the determinant), the three matrices give the three outcomes, one each.
5. **Sum.** Step 2(a) with `p = 2` on the path `{g0, g∞}`.

### S52 step 2(c). The certificate theorem, and level 37 (`tau-track/TauTrack/ManinSymbols/LinearSystem.lean`, `ManinSymbols/Level37.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; the certificate is checked by the kernel.
1. **Relations.** The 2-term relation from S36's `sym_mul_S` (the bottom row of `gS` is `(d, −c)`); the 3-term
   relation from S36's `sym_add_add` with `A = (0 1; −1 1)`, `B = (1 −1; 1 0)` (the triangle `0, 1, ∞`); the `T₂`
   relation from step 2(b).
2. **Standard unknowns.** `R(u : v) = Y_j` when `u ≢ 0` and `uj ≡ v` (scale the row by `u`), and `R(0 : v) = Y_N`
   when `v ≢ 0` (scale by `v`).
3. **A line vanishes.** Take `g` with the bottom row of the point (`rowMat p` or `1`), apply 1, rewrite each term
   by 2, multiply by `m`.
4. **Forms.** A linear form is a list of (index, coefficient); its value is the sum of the coefficients of each
   index against the unknowns (induction on the list).
5. **Certificate.** The value of the concatenated forms is 0 by 3 and `D·Y_N` by 4, so `Y_N = 0`.
6. **Level 37.** Three decidable checks on `cert37` (16 lines, `D = 60`): indices correct, indices at most 37,
   coefficients equal to `60` at 37 and `0` elsewhere.

### S52 step 2(d). Level 389: `∫₀^{i∞} f = 0` for `T₂ f = −2f` (`tau-track/TauTrack/ManinSymbols/Level389.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; the certificate is checked by the kernel.
1. **The theorem of step 2(c)** at `N = 389`, `e = −2`.
2. **The certificate** `cert389`: 370 lines, found in two stages (S and T relations first, leaving 65 free
   unknowns; then the `T₂` relations on those).
3. **Three decidable checks**: every claimed index is correct (`u·j ≡ v` modulo 389); every index is at most 389;
   the coefficient of each of the 390 unknowns in the sum is `290` at 389 and `0` elsewhere.

### S52 step 2(e). Order at least 2 for 389a1 under modularity (`tau-track/TauTrack/BirchSwinnertonDyer/AnalyticRank389.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; named input `Modularity389`.
1. **The newform on `Γ₀(389)`.** With trivial nebentypus, `f` lies in the character space of `1`; re-read it as a
   cusp form `g` on `Γ₀(389)` with the same values; its restriction to `Γ₁(389)` is `f`.
2. **`T₂`.** `T₂ f = a₂ f` for a newform (TauCeti), and `a₂ = −2`: the hypothesis of step 2(d).
3. **The period.** `∫₀^{i∞} g = 0` (step 2(d)); and `∫₀^{i∞} f = L(f, 1)/(−2πi)` (TauCeti). So `L(f, 1) = 0`.
4. **Not zero.** `L(f, s)` is entire and not identically zero (the first coefficient is 1), so its order at 1 is
   finite; it is not 0 because `L(f, 1) = 0`.
5. **Even.** `a₃₈₉·(−1)^r = −i²·1 = 1` (S51 stage 11) and `a₃₈₉ = 1`, so `r` is even. Even and not 0: at least 2.
6. **The curve.** Under the input the continuation of `L(E, s)` agrees with `L(f, s)` near 1 (as in S51 stage
   11), and `rank E(ℚ) = 2` (S51 stage 9(d)(ii)).

### S52 step 3(a). Four lattices of level 37 and their theta series (`tau-track/TauTrack/LevelThirtySeven/Theta.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. The Gram matrices are found by `scripts/numerics/genus37.py`.
1. **The data** `Gram37`: `G` symmetric with even diagonal, `A` with even diagonal and `G·A = 37`, `det G = 37²`,
   and `xᵀGx > 0` for `x ≠ 0`.
2. **Positivity** for each lattice: write `xᵀGx` as four squares in triangular form with positive weights
   (`pos_of_squares`: a sum of non-negative terms that is not positive has every term 0, and the triangular shape
   gives `x₃ = 0`, then `x₂`, `x₁`, `x₀`).
3. **The lattice** is TauCeti's `ofGramMatrix` on the standard basis of `ℚ⁴`: even by the diagonal, determinant
   `det G`.
4. **Level divides 37**: TauCeti's criterion `level ∣ N ⟺ N·G⁻¹` is integral with even diagonal, with witness `A`
   (`G⁻¹ = A/37` from `G·A = 37`).
5. **Level is not 1**: level 1 means even unimodular, so the discriminant group has one element; it has
   `|det| = 1369`.
6. **The form**: the signed discriminant `(−1)²·1369 = 37²` is a square, so the nebentypus is trivial, and
   `ZLattice.thetaFormGamma0` gives a `ModularForm (Γ₀(level)) 2`; cast along `level = 37`.
7. **Coefficients**: TauCeti's `qExpansion_thetaSeries_realModel_coeff`: the `m`-th coefficient is `r_L(2m)`.
8. **Half-differences**: `q`-expansions are linear on modular forms of one group, so `(θ_c − θ_d)/2` has
   coefficients `(r_c(2m) − r_d(2m))/2`; at `m = 0` both counts are 1 (only the zero vector has `Q = 0`, by
   positivity).

### S52 step 3(b). Shell counts and the first coefficients of `form37a` (`tau-track/TauTrack/LevelThirtySeven/Shells.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; the counts are checked by the kernel; no named input.
1. **Columns of `G⁻¹`.** `y = A eᵢ/37` has `G y = eᵢ` (from `G·A = 37`), so `⟨x, y⟩ = xᵢ` and `Q(y) = Aᵢᵢ/37`.
2. **The box.** Cauchy–Schwarz for the positive form: `xᵢ² = ⟨x, y⟩² ≤ Q(x)·Q(y)`, that is `37xᵢ² ≤ Q(x)Aᵢᵢ`.
3. **Coordinates.** Every lattice point is `point (a, b, c, d)` for unique integers, and its norm is the integer
   `qf G a b c d`.
4. **The shell is a filtered box.** If `Q(x) = n` and `n·Aᵢᵢ < 37(bᵢ + 1)²` then `xᵢ² < (bᵢ + 1)²`, so
   `|xᵢ| ≤ bᵢ`. So the shell is the image, under the injective `point`, of the points of the box with `qf = n`.
5. **Count.** The size of a filtered product of four intervals is a fourfold sum of indicators; each sum over
   `−b, …, b` is a sum over `range (2b + 1)` shifted by `b` (`sumZ_eq`).
6. **Evaluation.** `shellCount G … (2m)` for `m < 13` against the list, by `decide +kernel`, for each lattice.
7. **Coefficients.** `a_m = (r_C(2m) − r_D(2m))/2` (step 3(a)) with the two lists, case by case.

### S52 step 3(c). `form37a` is a cusp form (`tau-track/TauTrack/LevelThirtySeven/Cusp.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **At `∞`.** Each theta series tends to 1 at `i∞` (TauCeti), so `(θ_c − θ_d)/2` tends to 0.
2. **Covolume.** For the real model of a lattice of the genus, the covolume is the square root of the order of the
   discriminant group, `√1369 = 37`.
3. **Inversion.** TauCeti's `thetaSeries_S_smul` with `k = 2`: `θ_L(−1/τ) = 37⁻¹·(−i)²·τ²·θ_{L^∨}(τ)`.
4. **At `0`.** `(f|S)(τ) = f(−1/τ)·τ⁻² = −(1/74)(θ_{c^∨}(τ) − θ_{d^∨}(τ))`, and each dual theta series tends to 1.
5. **Cosets.** If `37 ∤ c` for the bottom row `(c, d)` of `γ`, take `j ≡ d/c (mod 37)`; then
   `γ·(S·U_j)⁻¹` has lower-left entry `c·j − d ≡ 0`, so it lies in `Γ₀(37)`.
6. **Every cusp.** For `γ ∈ Γ₀(37)`: `f|γ = f`, use 1. Otherwise `f|γ = ((f|δ)|S)|U_j = (f|S)|U_j`; use 4 and that
   slashing by an upper-triangular matrix keeps vanishing at `i∞` (Mathlib).
7. **Bundle.** Mathlib's criterion: vanishing at a cusp of `SL₂(ℤ)` is vanishing of `f|γ` at `i∞` for every `γ`
   sending `∞` to it; every cusp of `Γ₀(37)` is a cusp of `SL₂(ℤ)`.

### S52 steps 3(d), 3(e). `T₂ cusp37a = −2·cusp37a` and `L(cusp37a, 1) = 0` (`tau-track/TauTrack/LevelThirtySeven/HeckeTwo.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Sturm at 37.** A cusp form on `Γ₀(37)` is a modular form; the index is 38, the strict width at `∞` is 1, and
   `⌊2·38/12⌋ = 6`. If `a₀ = … = a₆ = 0` the order of the `q`-expansion is at least 7, so the form is 0.
2. **The form `g = T₂ f + 2f`**, `f = res cusp37a` on `Γ₁(37)`. `f` has trivial character (it comes from `Γ₀`),
   `T₂` preserves the trivial-character space, so `g` does too, and `g` is a cusp form on `Γ₀(37)` with the same
   values.
3. **Its coefficients.** `q`-expansion is additive; TauCeti's recurrence at the prime `2 ∤ 37` with trivial
   character gives `a_m(T₂ f) = a_{2m} + 2a_{m/2}`; the coefficients `a₀, …, a₁₂` are step 3(b)'s. For `m ≤ 6` the
   sum `a_{2m} + 2a_{m/2} + 2a_m` is 0, case by case.
4. **So** `g = 0` by 1, that is `T₂ f = −2f`.
5. **The integral.** Step 2(c)'s `cuspIntegral_eq_zero_level37` with 4: `∫₀^{i∞} cusp37a = 0`.
6. **The `L`-value.** `∫₀^{i∞} f = L(f, 1)/(−2πi)` (TauCeti), so `L(cusp37a, 1) = 0`.

### S52 step 4. Codimension 2 on `E⁴` (`tau-track/TauTrack/HodgeOnPowers/CodimTwoFour.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. Certificates from `scripts/numerics/codim2_sparse_certs.py`.
1. **Sparse rows.** `rowEntry r j` is the sum of the values a row lists at `j`; `toMatR` is the matrix of a list
   of rows. `mulRow r B` is the combination of the rows of `B` named by `r`; by induction on `r`,
   `rowEntry (mulRow r B) j = Σ_k rowEntry r k · rowEntry B_k j` when the columns of `r` are in range. Hence
   `toMatR A · toMatR B = toMatR (mulR A B)`.
2. **Masks.** `masks 8 2` and `masks 8 4` equal the literal lists `L2`, `L4` (one evaluation each).
3. **The derivations.** Each derivation matrix equals `toMatR` of its sparse rows: entry by entry on the literal
   masks.
4. **Products.** A product `u ∧ v` at a coordinate is a double sum over all pairs of coordinates; terms with
   `u_i = 0` or `v_j = 0` vanish, so it is a sum over the supports. With the supports of the divisor classes
   (checked), the column of `B` for a selected product is read off.
5. **The squeeze.** `M·B = 0`, `C·B = d`, `d − B·C = X·M` reduce by 1 to equalities of row entries of list
   products, each checked by the kernel; without CM `M` is `e` stacked on `f` and `X = (X_e | X_f)`.
6. **Conclusion.** S51's `eq_span_sel_of_cert`: the kernel is the span of the selected vectors, of dimension the
   number of columns: 10, 16 in degree 2; 20, 36 in degree 4.

### S52 step 5. The family of Weil type through the seeds (`tau-track/TauTrack/WeilSeed/Family.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. The last theorem has S48's `SemiregularTransport` and the seed as hypotheses.
1. **The form.** `H = −i√d·Ω` is hermitian (`Ωᵀ = −Ω`), with entries `0, ±√−d`.
2. **Eigen-coordinates.** For invertible `P` and `J = PJ₀P⁻¹`, put `K = PᴴHP`. Then
   `JᴴHJ = (P⁻¹)ᴴ(J₀ᴴKJ₀)P⁻¹` and `−i·HJ = (P⁻¹)ᴴ(−i·KJ₀)P⁻¹`; so `J₀ᴴKJ₀ = K` gives `JᴴHJ = H`, and positivity
   of `−i·KJ₀` gives positivity of `−i·HJ` (congruence by an invertible matrix).
3. **The member.** For `P = [[−Wᴴ, −W], [1, 1]]`: `PᴴΩP = diag(W − Wᴴ, Wᴴ − W)` by block multiplication, and
   `det P = det(W − Wᴴ)`.
4. **Polarised.** `K = −i√d·diag(D, −D)`, `D = W − Wᴴ`. `J₀ = diag(i, −i)` commutes with a block-diagonal
   matrix, so `J₀ᴴKJ₀ = K`. `−i·KJ₀ = diag(√d·E, √d·E)` with `E = −i(W − Wᴴ)`, positive definite by hypothesis; a
   block-diagonal matrix with positive blocks is positive.
5. **Connected.** `−i(W − Wᴴ)` is real-linear in `W`, so the parameter space is convex; the family is its image
   under a continuous map.
6. **The seeds.** For `Z` symmetric, `Zᴴ = Z̄`, so `weilP Z = seedP Z`, and `−i(Z − Z̄) = 2·Im Z` is positive.
7. **Transport.** S51's `weil_algebraic_of_seed` with the family and 1–6.

### S52 step 6. The Lefschetz step at the seed, `k = 2` (`tau-track/TauTrack/WeilSeed/Lefschetz.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. Certificates from `scripts/numerics/lefschetz_seed_certs.py`.
1. **Generators.** Ten integer matrices `X` with `XᵀJ + JX = 0`; each sends a basis vector of `M` to a multiple
   of one basis vector, and so does `−Xᵀ` on `M*`; the tables `(π, c)` record this (checked entry by entry).
2. **Invariants.** `spInv` is the common kernel of the ten derivations of `Λ^k ℚ⁸` induced by the tables.
3. **Squeeze for a family.** Stack the ten matrices into one indexed by pairs (generator, row); S51's squeeze
   applies, with `X·M = Σ_t X_t·M_t` and the kernel of the stack equal to the common kernel.
4. **Sparse certificates.** As in step 4: each derivation matrix equals `toMatR` of its rows (on the literal
   masks), products are taken on lists, and every identity is an equality of row entries checked by the kernel.
5. **Degree 2.** `B` has the columns `A`, `B`, `π`; the kernel has dimension 3.
6. **Degree 4.** The six products are evaluated on the supports of `A`, `B`, `π` (2, 2 and 4 coordinates); the
   kernel has dimension 6.
7. **The Weil combinations.** Members of a span.

### S52 steps 7(a), 7(b). The cyclotomic norm relation; Kolyvagin's derivative on a character (`tau-track/TauTrack/BirchSwinnertonDyer/EulerSystemPieces.lean`, 27 Nov 2026)

`[Lean]`, standard axioms. (a) and the identity of (b) are TauCeti's theorems, specialised.
1. **(a)** TauCeti: the minimal polynomial of `ζ_{mℓ}` over `F(μ_m)` times `X − η^{ℓ'}` is `X^ℓ − η`; evaluate at
   1. Over `ℚ` the cyclotomic polynomial is irreducible (Mathlib), which is the hypothesis.
2. **(b)** TauCeti: `(σ − 1)·Σ i·σ^i` telescopes to `m·σ^m − Σ σ^{i+1}`.
3. **On a character.** Apply the ring homomorphism `ℤ[R] → R` that is the identity on the monoid `R` to (b) at
   `σ = ω`: `(ω − 1)·Σ i·ω^i = m − Σ ω^{i+1}`.
4. **The norm vanishes.** `(ω − 1)·Σ_{i<m} ω^{i+1} = ω·(ω^m − 1) = 0`, and `ω ≠ 1` in a domain.

### S52 step 7(c)(i). The vertical distribution relation of Siegel functions (`tau-track/TauTrack/EtaQuotients/SiegelDistribution.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Roots of unity.** `X^N − y^N = ∏_{b<N}(X − ζᵇy)` (Mathlib); at `X = 1`: `∏_{b<N}(1 − ζᵇy) = 1 − y^N`.
2. **Inside the infinite product.** A finite product of convergent products is the product of the finite
   products; apply 1 with `y = qⁿv` to each factor: `∏_b ∏_n (1 − qⁿζᵇv) = ∏_n (1 − q^{Nn}v^N)`.
3. **The members.** For the point `(r₁, (r₂ + b)/N)`: `w = ζᵇ·w₀` and `w⁻¹ = ζ⁻ᵇ·w₀⁻¹`, with
   `w₀ = e^{2πi(r₁τ + r₂/N)}`; `ζ⁻¹` is also a primitive root.
4. **At `Nτ`.** `q^N`, `w₀^N` and `w₀^{−N}` are the `q`, `w`, `w⁻¹` of `g_{(r₁, r₂)}(Nτ)`.
5. **The elementary factors.** `∏_b(−e^{πiB₂τ}) = (−1)^N e^{πiB₂·Nτ}`; `Σ_b (r₂ + b)/N = r₂ + (N − 1)/2`, which
   gives the constant.
6. **Assemble.** Split the product over `b` factor by factor, apply 1 once and 2 twice, compare.

### S52 step 7(c)(ii). The horizontal half and the distribution relation (`tau-track/TauTrack/EtaQuotients/SiegelDistribution.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Regrouping.** `ℕ ≅ Fin N × ℕ` by `m = nN + a`; an absolutely convergent product can be taken over the
   product index set fibre by fibre (Mathlib), and a product over `Fin N` is a finite product.
2. **The `w`-side.** `∏_{m≥0}(1 − q^m x) = (1 − x)∏_{m≥1}(1 − q^m x)`; regroup the left side by 1; in each fibre
   split off `n = 0`: `(1 − qᵃx)·∏_{n≥1}(1 − (q^N)ⁿ·qᵃx)`.
3. **The `w⁻¹`-side.** With `qᵃ·y_a = y`: `(q^N)^{n+1}·y_a = q^{nN + (N−1−a) + 1}·y`; reflect `a ↦ N − 1 − a` and
   regroup `∏_{m≥1}(1 − q^m y)` by 1.
4. **`B₂`.** `N·B₂((x + a)/N) = x²/N − x + N/6 + (2x/N − 1)a + a²/N`; sum with `Σa = N(N−1)/2` and
   `Σa² = (N−1)N(2N−1)/6`.
5. **The members at `Nτ`.** For the point `((r₁ + a)/N, r₂)`: `w = qᵃ·w₀`, and `qᵃ·w⁻¹ = w₀⁻¹`, with `w₀` the
   `w` of `r` at `τ`. The elementary factors multiply to `(−1)^N e^{πiB₂(r₁)τ}` by 4 and to
   `e^{πi r₂(r₁−1)}·e^{−πi r₂(N−1)/2}`.
6. **Assemble** the horizontal half from 2, 3, 5.
7. **The grid.** For each `a` apply the vertical half (7(c)(i)) at the point `((r₁ + a)/N, r₂)`; then 6.

### S52 step 7(d). `τ(n) ≡ c_n(η(z)ᵃη(pz)ᵃ) (mod p)` for `p + 1 ∣ 24` (`tau-track/TauTrack/EtaQuotients/TauCongruence.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **`τ` as coefficients.** `τ(n)` is the `n`-th coefficient of `q·P²⁴`, `P = ∏(1 − qⁿ)` (S48).
2. **Reduction.** `P` reduces to `P` over `𝔽_p` (S48).
3. **Frobenius.** In `𝔽_p⟦q⟧`, `P^p = P(q^p)` (Mathlib).
4. **Count.** `24 = a + pa`, so `P²⁴ = Pᵃ·(P^p)ᵃ = Pᵃ·P(q^p)ᵃ` in `𝔽_p⟦q⟧`.
5. **Coefficients.** Two integer series with the same reduction have coefficients congruent modulo `p`.
6. **The primes.** `p + 1 ∣ 24` and `p ≤ 23`: check each `p`.

### S52 step 7(e). A Siegel cusp form of degree 2 and weight `< 12` vanishes on the diagonal (`tau-track/TauTrack/SiegelDiagonal/Vanishing.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Weight.** The Jacobi transformation law of `φ_c` at `z = 0` has no exponential factor: `τ ↦ φ_c(τ, 0)` is
   invariant of weight `k` under `SL₂(ℤ)`.
2. **Decay.** For a cusp form only positive definite `M` contribute, so `M₀₀ ≥ 1`; each term at height `y ≥ 1` is
   at most `e^{−π(y − 1)}` times its size at height 1, and the series at height 1 converges.
3. **Cusp form.** Holomorphic (the Fourier–Jacobi coefficient is holomorphic in `(τ, z)`), invariant by 1, and
   zero at `i∞` by 2; every cusp of `SL₂(ℤ)` is a translate of `i∞`.
4. **No cusp forms below weight 12** (Mathlib): `φ_c(τ, 0) = 0` for every `c`.
5. **Sum.** `F(τ, 0, τ′) = Σ_c φ_c(τ, 0)·e^{πi c τ′}` is a sum of zeros.

### S52 queue row 6. Cubes modulo 9, 1728, 1729; the parity method on `y² + y = x³` (`tau-track/TauTrack/ParityDescent/Cubes.lean`, `ParityDescent/ParityCube.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.

**Cubes.**
1. **Modulo 9.** Check the 9 residues: a cube is `0, ±1`. Check the 81 pairs and the 729 triples: two cubes miss
   `3, 4, 5, 6`, three cubes miss `4, 5`. An integer statement follows by casting to `ZMod 9`.
2. **13.** `13 ≡ 4`, so no two or three integer cubes; `7³ + 2³ = 13·27`.
3. **A cube is not two rational cubes.** Mathlib's `fermatLastTheoremThree`, moved to `ℚ` by
   `fermatLastTheoremFor_iff_rat`; `1728 = 12³`.
4. **1729.** If `a ≤ b` and `a³ + b³ ≤ 1729` then `b < 13` (`13³ = 2197`). Check all pairs, and all quadruples,
   below 13.

**The parity method on the `j = 0` curve.**
1. **Coordinates.** `A = ℚ[T]/(T³ + 1/4)`, `β = 2T`, `β³ = −2`; every `s` is `U + Vβ + Wβ²`, and `1, β, β²` are
   independent (degree count in `AdjoinRoot`).
2. **Expansion.** `−(1 + β)s² = iii − ii·β − i·β²`: multiply out and reduce by `β³ = −2`.
3. **A point with class `η`** means `i = 0`, `ii = 1/2`. Clear denominators: `i(a, b, c) = 0`,
   `2·ii(a, b, c) = d²`. Modulo 4 all of `a, b, c, d` are even (256 cases); the halves satisfy the same
   equations; strong induction on `|d|` gives `d = 0`.
4. **`η` a square** means `i = 0`, `ii = 0`, `iii = 1`. Clear denominators; modulo 5 all of `a, b, c, d` vanish
   (625 cases); descent at 5 gives `d = 0`.

### S52 queue row 7. BSD for 11a1 from three inputs, with Manin's in lattice form (`tau-track/TauTrack/BirchSwinnertonDyer/Curve11ThreeInputs.lean`, corrected 27 Nov 2026)

`[Lean]`, standard axioms; named inputs: `modularity`, `maninLattice`, `sha` (`docs/batches/S51-inputs.md`, rows 6, 7′, 9).
1. **Rank.** `finrank_point_curve11a2` (step 1 and the 5-isogeny of step 1(b)) fills the `rank` field of S51's
   `ManinBSDInputs11`.
2. **The equation.** From `maninLattice`: the real period of `2πi·Λ_f` is `10πκ` and is unique, so `Ω = 10πκ`;
   `L(f, 1) = 2πκ`; hence `Ω = 5·L(f, 1)` (`realPeriod_eq_five_mul_Lf_one`). This fills S48's `BSDInputs11`.
3. **BSD.** S48's `birchSwinnertonDyer_11a1`.

### S52 queue row 6b. `y² + y = x³`: rank 0, three points, and Fermat's theorem for cubes (`tau-track/TauTrack/ParityDescent/Cubic108.lean`, `ParityDescent/ParityAtPrime.lean`, `ParityDescent/Rank27.lean`, `ParityDescent/FermatCubes.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.

**The field `K = ℚ(θ)`, `θ³ = −2`.**
1. `disc(X³ + 2) = −108 = index²·d_K`, so `−108 ≤ d_K < 0`: one real and one complex place; unit rank 1.
2. `N θ = −2` (constant term) and `N(1 − θ) = 3` (the value of `X³ + 2` at 1). Ideals of prime norm are prime.
   A prime containing 2 contains `θ³`, so it is `(θ)`; a prime containing 3 contains `(1 − θ)³ = 3(1 − θ + θ²)`,
   so it is `(1 − θ)`.
3. Minkowski: a prime ideal to check has norm `< 3`, so norm 2, so it contains 2, so it is `(θ)`. Class number 1.

**Parity at a prime `p`.** If `(θ)` is the only prime above `p`, `v_p(N θ) = 1`, and norms outside `(θ)` are prime
to `p` (the quotient by `(x)` is a finite ring in which `p` is a unit), then `v_p(N u) = −v_{(θ)}(u)`; a square
norm gives an even valuation.

**Rank.**
1. Selmer classes lie in `A(S, 2)`, `S` = places above 2 and 3 (TauCeti; `disc f = −27/16`).
2. Their norm is a square, so by the parity at 2 and at 3 they lie in `A(∅, 2)`.
3. `#A(∅, 2) = 2^{1+1} = 4`; the norm class is non-trivial at `−1`, so at most two classes have square norm; `1`
   and `[η]` are two (row 6: `η` is not a square).
4. `[η]` is not the class of a point (row 6). So the image of `μ` is trivial, `#E(ℚ)/2E(ℚ) = 1 = 2^{rank}`.

**Points.** Rank 0, so every point is torsion. Nagell–Lutz: integral with `(2y + 1)² ∣ 108`, so
`y ∈ {0, −1, 1, −2}` and `x³ ∈ {0, 2}`: `x = 0`; or of order 2 with `(4x)³ = −16`: none.

**Fermat.** From `r³ + s³ = t³`, `rst ≠ 0`: `(x, y) = (rt/s², r³/s³)` is on the curve and `x ≠ 0`.

### S52 queue row 8(a). A derivation of `⋀ M` is a sum of creations after contractions (`tau-track/TauTrack/ExteriorBridge/FockDerivation.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **`x ↦ m ∧ (d ⌟ x)` is a derivation.** Contraction is an odd derivation:
   `d ⌟ (xy) = (d ⌟ x)y + x̃(d ⌟ y)` (`x̃` the grade involution). A vector passes `x̃` and becomes `x`:
   `m ∧ x̃ = x ∧ m`. So `m ∧ (d ⌟ (xy)) = (m ∧ (d ⌟ x))y + x(m ∧ (d ⌟ y))`.
2. **On a generator** `v`: `m ∧ (d ⌟ v) = d(v)·m`. A derivation is determined by its values on generators
   (TauCeti's `eq_derivationOfEnd`), so it is `D_f` for `f(v) = d(v)·m`.
3. **Sum over a basis.** `Σᵢ f(bᵢ) ∧ (bᵢ* ⌟ ·)` is a derivation with value `Σᵢ bᵢ*(v)·f(bᵢ) = f(v)` on `v`: it is
   `D_f`.
4. **On `e_S`, monomial `f`.** `bᵢ* ⌟ e_S` is `0` for `i ∉ S` and `±e_{S∖i}` for `i ∈ S`; `b_p ∧ e_T` is `0` for
   `p ∈ T` and `±e_{T∪p}` otherwise; the signs are `(−1)` to the number of elements below (TauCeti's
   `basisEraseSign`).
5. **The sign.** Elements of `T = S∖{s}` below both `s` and `p` are counted twice; what is left is the number
   strictly between.

### S52 queue row 8(b). The bitmask model is the exterior power; `derMat` is the matrix of `lieMap` (`tau-track/TauTrack/ExteriorBridge/MaskBridge.lean`, `ExteriorBridge/HodgeExteriorPower.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Bits.** For `d = 4, 6, 8`, checked on all masks below `2^d`: `popc` counts the set bits; clearing a set bit
   `s` removes `s` from the subset; adding `2^p` to a mask with bit `p` clear inserts `p` and stays below `2^d`;
   the bits of `X` under `2^{max} − 2^{min+1}` are the elements of its subset strictly between.
2. **`derEntry` is a sum.** The fold over the set bits of `S` is a sum over `Fin d`; by 1, each condition and each
   sign is the corresponding statement about subsets: `derEntry T S = lieCoef (set T) (set S)`.
3. **The library side.** Row 8(a) gives `D_f e_S` as a sum of signed basis vectors; taking the coordinate at `e_T`
   and using "below `s` plus below `p` ≡ strictly between" gives `lieCoef T S`.
4. **Indexing.** Masks below `2^d` and subsets of `Fin d` correspond (injective by bits, onto by counting `2^d`);
   the masks with `k` bits are the `k`-subsets; the list has no repeats. So `i ↦ set(mk i)` is a bijection from
   `Fin N` to the `k`-subsets, and the coordinates are an isomorphism.
5. **The matrix.** On a basis vector `e_T`, `T = set(mk j₀)`: the left side is `lieCoef (set(mk i)) T` by 3; the
   right side is the entry `derEntry (mk i) (mk j₀)` by 4, equal to it by 2. Linearity gives every `x`.
6. **Kernels and dimensions.** Kernels correspond under the isomorphism, so they have the dimensions of step 4.

### S52 queue row 8(c). The product of basis vectors; the model's wedge; step 4 in the library's terms (`tau-track/TauTrack/ExteriorBridge/MaskWedge.lean`, `ExteriorBridge/HodgeExteriorPower.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **`e_S · e_T`.** Induction on `S`, removing its least element `a`: `e_S = b_a ∧ e_{S'}`, so
   `e_S · e_T = b_a ∧ (e_{S'} · e_T)`. Wedging `b_a` into `e_{S' ∪ T}` costs `(−1)` to the number of elements
   below `a`, all of them in `T` because `a` is below `S'`; it is zero if `a ∈ T`.
2. **Masks.** No common bit ⟺ disjoint; `|||` ⟺ union; the bits of `T` below `s` are counted by `popc` under the
   mask `2^s − 1` (kernel check). So `wsign` is the sign of 1.
3. **Coordinates.** Expand `x` and `y` in the basis of the masks; the coordinate of `x · y` at a mask is the
   model's double sum.
4. **Spanning.** "Products of killed classes are killed" is the Leibniz rule for `lieMap`. For the converse, the
   model says the kernel in degree 4 is spanned by the model-wedges of pairs of the degree-2 classes; carry each
   through 3 and the isomorphism of row 8(b).

### S52 queue row 8(d)(i). Killed by `J` ⟺ rational of type `(p, p)` (`tau-track/TauTrack/ExteriorBridge/TypePP.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **`lieMap` and extension of scalars.** On `a ⊗ (m₁ ∧ … ∧ m_n)`: the comparison sends it to
   `a·(1 ⊗ m₁) ∧ … ∧ (1 ⊗ m_n)`; the derivation of `f ⊗ A` replaces one factor `1 ⊗ m_j` by `1 ⊗ f(m_j)`; that is
   the image of `a ⊗ (m₁ ∧ … f(m_j) … ∧ m_n)`. Such elements span.
2. **Type `(p, p)`.** By TauCeti's `mem_typeSubmodule`, the condition is that the complexified derivation kills
   `1 ⊗ x_ℝ` (eigenvalue `(p − p)i = 0`). It acts on the second factor; by 1 the second factor becomes the image
   of `1 ⊗ lieMap J x`.
3. **Nothing is lost.** `m ↦ 1 ⊗ m` is injective for `ℚ → ℝ` and for `ℝ → ℂ` (faithfully flat), and the comparison
   is an isomorphism: the image is `0` exactly when `lieMap J x = 0`.
4. **`E_i⁴`.** Rows 8(b), 8(c).

### S52 queue row 8(d)(ii). The Lefschetz step at the seed in the library's terms (`tau-track/TauTrack/WeilSeed/LefschetzExteriorPower.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Generators.** Each of the ten tables of step 6 is a monomial operator on `ℚ⁸`; on basis vectors it agrees
   with the matrix `(−Xᵀ, X)` (step 6's `tables_spec`).
2. **Invariants.** By row 8(b), the common kernel of the ten `derMat`s is the common kernel of the ten `lieMap`s,
   in coordinates; dimensions 3 and 6 follow.
3. **Degree 2.** The coordinates of `e_a ∧ e_b` are the model's `basisVec2` (the mask `2^a + 2^b` is the pair
   `{a, b}`), so the coordinates of `A`, `B`, `π` are the model's three classes; the isomorphism carries the
   model's span to the span of `A`, `B`, `π`.
4. **Degree 4.** Row 8(c)'s transfer: products of invariants are invariant (Leibniz), and the model says the
   six products span.

### S52 queue row 10(a). Four results (`tau-track/TauTrack/LevelThirtySeven/ThetaRelation.lean`, `ExteriorBridge/Bianchi.lean`, `ExteriorBridge/SmallPowers.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Theta identity.** `(θ_A − θ_C)/2 + (θ_B − θ_D)/2` is a cusp form of weight 2 on `Γ₀(37)` (step 3(c)); its
   coefficients are `((r_A + r_B) − (r_C + r_D))/2`, zero for `m < 7` by the shell counts; the Sturm bound is 6;
   so it is zero, and every coefficient is zero.
2. **Bianchi.** Expand the three products into twelve products of basis vectors; each is `±e_U` by
   `basis_mul_basis`; the twelve terms cancel in pairs.
3. **`n = 2, 3`.** The transfer of rows 8(b)–(d) with S51's theorems, `d = 4, 6`.
4. **`sp₄`.** Evaluate a vanishing combination of the ten matrices at the position where the `t`-th has its
   entry 1 and the others 0.

### S52 queue rows 10(b), 9. The Siegel constant; weight 12 on the diagonal; eta products as eigenforms (`tau-track/TauTrack/EtaQuotients/SiegelDistribution.lean`, `SiegelDiagonal/WeightTwelve.lean`, `EtaQuotients/PairForm.lean`, `EtaQuotients/PairEigenform.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **The constant.** The `N` factors `(−1)^{N+1}` multiply to `(−1)^{N(N+1)} = 1`. The exponentials add:
   `Σ_{a<N} ((r₀ + a)/N − 1) = r₀ − (N + 1)/2`. Combine with the horizontal factor.
2. **Weight 12.** Each `τ ↦ φ_c(τ, 0)` is a cusp form of level one and weight 12 (step 7(e)), so a multiple
   `λ_c·Δ`; hence `φ_c(τ, 0)Δ(τ₀) = φ_c(τ₀, 0)Δ(τ)`. Multiply the Fourier–Jacobi series at `τ` by `Δ(τ₀)` and at
   `τ₀` by `Δ(τ)`: the same series, so the same sum.
3. **Eta products** (an argument from a parallel line of work). `f = η(z)ᵃη(pz)ᵃ` has no zero in the upper half-plane and
   order one step at each cusp; a cusp form `g` has order at least one step at each cusp; `g/f` is a modular
   form of weight 0, hence constant. A line is preserved by every `T_n`, so `f` is an eigenform; the eigenvalue
   of `T_ℓ` is the coefficient of `qˡ` because the coefficient of `q` is 1; the Hecke relations are TauCeti's
   formula for the coefficients of `T_ℓ f`.

### S52 queue row 10(b), completed. `F(diag(τ, τ′)) = c·Δ(τ)Δ(τ′)` at weight 12 (`tau-track/TauTrack/SiegelDiagonal/WeightTwelve.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Exchange.** The matrix `U = [[0, 1], [1, 0]]` is unimodular; the element `diag(U, U)` of `Sp₄(ℤ)` sends
   `diag(τ, τ′)` to `diag(τ′, τ)`, and a form of weight 12 picks up `det(U)¹² = 1`.
2. **Two variables.** `F(τ, τ′)Δ(τ₀) = F(τ₀, τ′)Δ(τ)` (first variable), `F(τ₀, τ′) = F(τ′, τ₀)` (exchange),
   `F(τ′, τ₀)Δ(τ₁) = F(τ₁, τ₀)Δ(τ′)` (first variable again). Multiply out.
3. **The constant.** Take `τ₀ = τ₁ = i` and divide by `Δ(i)² ≠ 0`.

### S52, after the batch. Eta is a theta series for the character modulo 12 (`tau-track/TauTrack/EtaQuotients/EulerTheta12.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. **Exponent.** `2·pentagonal k = k(3k − 1)` (Mathlib), so `24·pentagonal k + 1 = 36k² − 12k + 1 = (6k − 1)²`.
2. **Sign.** For even `k`, `6k − 1 ≡ 11 (mod 12)` and `χ₁₂(11) = χ₋₄(3)·χ₋₃(2) = (−1)(−1) = 1`; for odd `k`,
   `6k − 1 ≡ 5` and `χ₁₂(5) = χ₋₄(1)·χ₋₃(2) = −1`. So `χ₁₂(6k − 1) = (−1)ᵏ`.
3. **Coefficient.** Mathlib's pentagonal number theorem gives `(−1)ᵏ` at the exponent `pentagonal k`.

### S54 C4 at level 27. `a_p(y² + y = x³) = c_p(η(3z)²η(9z)²)` (`tau-track/TauTrack/CMCurves/LatticeSeries.lean`, `CMCurves/Level27Series.lean`, `CMCurves/Modularity27.lean`, `CMCurves/Eta27Form.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. Script: `scripts/numerics/s54_level27.py`. Full account:
`docs/batches/S54-progress.md`, CS-C4-27, "Closed".
1. **Lattice series.** `ser e w = Σ_v w(v)X^{e(v)}`; products of lattice series are lattice series of the product
   lattice. An identity of series is an identity of weighted point counts on each fibre `{e = N}`.
2. **Jacobi.** `P³ = −Σ (−1)^a a x^{a(a−1)/2}`: the limit of the corpus's finite triple product `jacobi_finite`.
3. **Two weight-`3/2` identities.** `P²·Σ x^{t²} = Σ (6m + 1) x^{3m²+m}` and
   `P²·Σ x^{u(u+1)} = 2Σ (3m + 1) x^{3m²+2m}`. Multiply Jacobi by the theta series; split the weight `a` as
   `(a + b) − b`; `(−1)^a b` cancels under `a ↦ 1 − a`; sort by `a + b (mod 3)`: two classes are linear images of
   `ℤ²`, the third carries a sign-reversing involution. Cancel `P`.
4. **One weight-1 identity.** `2P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)`: turn `ℤ²` by 45° (`n ± m`), sort by residues
   mod 3, five linear bijections.
5. **The form.** Multiply 3 and 4 and put `x = q³`: `2c(N) = Σ A` over `A² + 27B² = 4N`, `A ≡ 2 (mod 3)`, the theta
   series of `1 + 3ℤ[ω]` with the point as weight.
6. **At a prime.** `gauss27_unique` leaves the two points `(A, ±B)`, so `c(p) = A = a_p` (`gauss27`); the fibre is
   empty and `a_p = 0` when `p ≢ 1 (mod 3)`.
7. **The cusp form.** `η(3z)²η(9z)²` on `Γ₁(27)` by TauCeti's eta-quotient criterion; its `q`-expansion is the
   series of step 5.

### S54 C6 at level 27. `2p + a_p² = 3p + (p/3)p + c_p(η(3z)²η(9z)²·Θ_hex(3z))` (`tau-track/TauTrack/CMCurves/KunnethTrace27.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. Script: `scripts/numerics/s54_level27.py`, checks (W), (7).
1. **The hexagonal theta series.** `Θ_hex = φ·φ(x³) + x·ψ·ψ(x³)`: points `(X + Y√−3)/2`, `X ≡ Y (mod 2)`.
2. **Product.** `P²φ = A₂`, `P²ψ = 2A₁` in the variables `x` and `x³`:
   `F = η(3z)²η(9z)²·Θ_hex(3z) = q·A₂(q³)A₂(q⁹) + 4q⁴·A₁(q³)A₁(q⁹)`.
3. **Change of basis.** `(A, B) = (3m + 9n + 2, m − n)` and `(−3m − 9n − 4, n − m)` carry the two planes onto the
   fibre `A² + 27B² = 4N`, `A ≡ 2 (mod 3)`; the weight becomes `(A + 9B)(A − 3B)/4`; `AB` cancels under `B ↦ −B`.
   So `4c_F(N) = Σ (A² − 27B²)`.
4. **At a prime.** The fibre is `(a, ±d)` (`gauss27_unique`): `c_F(p) = (a² − 27d²)/2 = a² − 2p`. Empty for
   `p ≡ 2 (mod 3)`.
5. **The trace.** `a_p = a` (`gauss27`) or `0`; `(p/3) = ±1`; add.

### S56 direction 4. The hexagonal lattice has `6·Σ_{d ∣ N} χ₋₃(d)` points of norm `N` (`tau-track/TauTrack/LatticeCounts/HexagonalCount.lean`, `LatticeCounts/LambertChi3.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. Script: `scripts/numerics/s56_hex_count.py`.
1. **Lattice side.** `P·Θ_hex = Σ (−1)^k (1 − 6k) x^{pen k}`: multiply by `P`, use `P²φ = A₂`, `P²ψ = 2A₁`; on the plane
   `(c, k)` the weight `3(c − k)` cancels under `c ↔ k`; `c + k` even/odd are the two planes turned by 45°.
2. **Divisor side.** `P·L = −Σ (−1)^k k x^{pen k}`: the `z`-derivative at `z = −X` of the finite triple product `Q_M`
   at `y = X³` (a polynomial in `z`); product rule for the Lambert sum, `coeff_mul_E` for the series; coefficients
   below `M` are those of the limit.
3. **Cancel `P`.** `Θ_hex = 1 + 6L`.

### S56 direction 4 at `i`. `#{a² + b² = N} = 4·Σ_{d ∣ N} χ₋₄(d)` (`tau-track/TauTrack/LatticeCounts/LambertChi4.lean`, `LatticeCounts/TwoSquares.lean`, 27 Nov 2026)

`[Lean]`, standard axioms; no named input. Script: `scripts/numerics/s56_hex_count.py`, checks (4)–(9).
1. **Divisor side.** `T·L₄ = −D₄`, `T = Σ (−1)^k x^{k(2k−1)}`: the `z`-derivative of `Q_M` at `y = X²`, `z = −X`. The
   value of `Q_M` there gives `T·P(x²) = P(x⁴)·P(x)`.
2. **Gauss twice.** `P² = P(x²)·θ` and, at `−x`, `P(−x)² = P(x²)·φ`.
3. **A plane identity.** `θ·φ = θ(x²)²`: `m + n` even is the plane turned by 45°; odd cancels under `m ↔ n`.
4. **A product.** Squares of `P(−x)P(x)P(x⁴)` and `P(x²)³` agree (2, 3); constant terms give the sign.
5. **Lattice side.** `T·φ²·P(x²)³ = P(−x)³·P(x²)³` from 1, 2, 4; `P(−x)³ = T − 4D₄` is Jacobi at `−x`.
6. **Cancel `T`.** `φ² = 1 + 4L₄`.

### S56 stage 1(c), `k = 3`. `Σ α³·q^{N(α)} = η(3z)⁸` over `1 + 3ℤ[ω]` (`tau-track/TauTrack/LatticeLadder/AtRhoRungThree.lean`, 28 Nov 2026)

`[Lean]`, standard axioms; no named input. Script: `scripts/numerics/s56_ladder.py`, checks (W), (U).
1. **`θ = x·d/dx`** multiplies the weight of a lattice point by its exponent; Leibniz.
2. **Wronskian.** `φψ + 4(φ·θψ − θφ·ψ) = 2P⁶`: the weight `(2u + 1)² − (2t)²` is a product of two linear forms on
   the plane turned by 45°; `P⁶` is Jacobi's series squared.
3. **Three cosets.** `α³` is the same for `α`, `ωα`, `ω²α`; on the union the weight is `(X³ − 9XY²)/4`.
4. **Leibniz.** With `2A₁ = P²ψ`, `A₂ = P²φ` the `θP` terms cancel: `3P²` times the Wronskian.

### S56 stage 1(c), `k = 4`. `Σ α⁴·q^{N(α)} = η(3z)²η(9z)²·Θ_hex(3z)³` (`tau-track/TauTrack/LatticeLadder/EulerSigma.lean`, `LatticeLadder/LambertChi3Square.lean`, `LatticeLadder/AtRhoRungFour.lean`, 28 Nov 2026)

`[Lean]`, standard axioms; no named input. Script: `scripts/numerics/s56_rung_four.py`.
1. **Weight.** In the coordinates of `ωα` the weight is `−X′Y′(X′² − 3Y′²)` plus a term odd in `B`: the rung is
   the bracket `B(A, A′) = A·θA′ − θA·A′` of the two series whose product is the second rung.
2. **Rotation by `ω`.** `Σ (X² − 3Y²) = 0` over the points of norm `N`; as series, the bracket of `φ, φ₃` and of
   `ψ, ψ₃` reduces to `−xψψ₃/2`.
3. **Euler.** `θP = −P·Σσ(N)x^N`, from finite products and the pentagonal number theorem.
4. **Second derivative in `z`** of the finite triple product: `P·(L² − Σ_{3 ∤ n} xⁿ/(1 − xⁿ)²) = Σ (−1)^k k² x^{k(3k−1)/2}`.
5. **Heat equation.** `3k² = 2·k(3k − 1)/2 + k`: the right side of 4 is `(2θP + D)/3`.
6. **Eta identity.** From 3, 4, 5 and `a = 1 + 6L`: `P·P₃·a² = P·P₃ + 12(P·θP₃ − P₃·θP)`.
7. **Leibniz.** With `A₂ = P²φ`, `2A₁ = P²ψ`: `F₄/q = P·P₃·a·(P·P₃ + 12·B(P, P₃)) = P²P₃²a³`.

### S56 stage 2. `Σ α²·q^{N(α)} = η(4z)⁶` at `i`, every `N` (`tau-track/TauTrack/LatticeLadder/AtI.lean`, `rungI_two`, 28 Nov 2026)

`[Lean]`, standard axioms; no named input.
1. `η(4z)⁶ = q·J(q⁴)²`, the plane `(a, b)` with weight `(−1)^{a+b}ab`.
2. The four parity classes of `(a, b)` are four copies of the lattice points `(m, k)`.
3. The four weights add to `m² − 4k² − 2k`; `Σ k = 0` under `k ↦ −k`.

### S56, 28 Nov 2026 (fourth): rungs 3, 4 at `i`; Ramanujan's identity; rung 5 at `ρ` reduced

- `ramanujan_sigma` (`6θS = S − 12S² + 5S₃`): Mathlib's `D E₂ = (E₂² − E₄)/12` → q-series of both sides
  (termwise derivative, Cauchy product) → the difference is the zero form → coefficients vanish → cast to `ℤ`.
- `rungI_three`: fibre → plane of the curve (`gauss_sort`) → cubic weight `= θ(fg) − 4f·θg` → Euler → `G₁·𝓔(q⁴)`.
- `rungI_four_bracket`: fibre ↔ plane of `Ψ²` by `(k, l) ↦ (2k + 2l − 1, k − l)` → weight `a⁴ − 6a²b² + b⁴` in
  `θ`-derivatives of `Ψ`.
- `rungI_four_eq`: `Ψ·P = P(x²)²` → `θΨ = Ψ(S − 4S(x²))` → `θ²Ψ` by `ramanujan_sigma` at `x`, `x²` →
  `9·bracket = Ψ²(2𝓔² + 8E₄(x²) − E₄)`.
- `coeff_quinticSeries`: `hecke_planes` → quintic weight on the two planes (`sixteen_mul_tr_five`) → `thetaD_ser`.
- `pent_cube_dissect`: Jacobi's `P³ = Σ(−1)^k(2k+1)x^{tri k}` sorted by `k mod 3`; classes 0, 2 give
  `P(x³)a(x³)` (`pent_mul_thetaHex`), class 1 gives `−3x·P(x⁹)³`.

### S56, 28 Nov 2026 (eighth). `L(η(3z)²η(9z)², 1) = Ω/9`; BSD for 27a3 from `#Ш = 1` (`tau-track/TauTrack/BirchSwinnertonDyerCM/Curve27OneInput.lean`)

`[Lean]`, standard axioms; BSD with the one named input `#Ш = 1`.
1. **Mellin.** `L(f, 1) = 2π∫₀^∞ f(iy) dy`; with `x = e^{−6πy}`, `= (1/3)∫₀¹ x^{−2/3}·P(x)²P(x³)² dx`.
2. **Theta coordinates.** `X = b/a = P³/(P₃a)`, `Y = c/a`, `X³ + Y³ = 1` (C1).
3. **Derivative.** `θ(b)·a − b·θ(a) = −9x·P₃⁸` as series (from (Da), (C1), `a²`), termwise on `(0, 1)`:
   `X′ = −9P₃⁸/a²`.
4. **Integrand.** `|X′|·Y^{−2} = x^{−2/3}·P²P₃²`.
5. **Ends.** `X(0) = 1`; `X ≤ (1 − x)²`; strictly decreasing; image `(0, 1)`.
6. **Substitution.** `∫₀¹ x^{−2/3}P²P₃² dx = ∫₀¹ dX/(1 − X³)^{2/3}`; Euler's beta integral: `= B(1/3, 1/3)/3 = Ω/3`.

### S56, 28 Nov 2026 (ninth). `Ш(27a3)[2] = 0` (`tau-track/TauTrack/ParityDescent/Sha27Two.lean`)

`[Lean]`, standard axioms, for the model `W : y² = x³ + 1/4`.
1. **Selmer bound (S52).** `Sel₂ ⊆ A(∅, 2)`, `#A(∅, 2) = 4`; square norm leaves `{1, [η]}`, `η = −(1 + 2T)`.
2. **Coordinates.** Over `L ⊇ ℚ`: `t = −2T`, `t³ = 2`, `η = t − 1`; every `w = A + Bt + Ct²`, uniquely.
3. **Equations.** `η·w² = x − T` ⟺ `c² = 2b² + 4ac + 8ab` and `4a² − 2ac − 2bc − b² = 2`, `(a, b, c) = (A, −2B, 4C)`;
   `η·w² = 1` gives `= 0` in place of `= 2`, with `(a, b, c) ≠ 0`.
4. **Valuation.** `v(2) = π = exp(−1)`, `M = max`: first equation ⟹ `v(c), v(b) ≤ π²·v(a)`, `v(a) = M`;
   then `v(4a² − 2ac − 2bc − b²) = π²M²`, never `v(2) = π` and never `0`.
5. **Points.** `x³ + 1/4 ≠ 0` over `L` (`3·v(x) ≠ 2`), so the image of `(x, y)` is `[x − T]`.
6. **Conclusion.** `[η] ∉` local condition at `ℚ₂` ⟹ `Sel₂ = 1`; `2^r·#E[2] = 1` (S52) ⟹ `Ш[2] = 0` (S51's descent
   identity).
7. **Transfer** (`BirchSwinnertonDyerCM/ShaTransfer.lean`). The change of variables `y ↦ y + 1/2` is an isogeny of degree one with
   inverse the isogeny of the inverse change; the induced maps on Ш are inverse, so `Ш(E27Q)[2] = 0` and
   `#Ш(E27Q) = #Ш(model)`.

### S56, 28 Nov 2026 (tenth). `Ш(27a3)[3] = 0` (`tau-track/TauTrack/S56/Sha27Three*.lean`)

`[Lean]`, standard axioms, for `E27Q : y² + y = x³`; `φ = phi27 : E → E' = 27a1`, `φ̂` its dual.
1. **Vélu.** `Φ = {O, T, −T}`, `T = (0, 0)`: `veluCurve E Φ = E' : y² + y = x³ − 7`, `X = x + 1/x²`; `deg φ = 3`.
2. **Kernels.** `E[φ] = Φ`, trivial action; `E'[φ̂] ≅ μ₃` (Weil pairing with a generator of `Φ`).
3. **`Sel_φ̂ ⊆ {1, 3, 9}`.** Unramified at `p ≠ 3` (good reduction, `3 ∤ p`) ⟹ Kummer class of `a = ±3^k d³`; `−1` a cube.
4. **Local at 3.** `c₃(E) = 1`, `c₃(E') = 3` (IV*) ⟹ Kummer ratio 3; `μ₃(ℚ₃) = 1` ⟹ `E'(ℚ₃)[φ̂] = 0`; product formula
   ⟹ `#H¹_φ̂(ℚ₃) = 1`, `#H¹_φ(ℚ₃) = #H¹(ℚ₃, E'[φ̂]) = 9`.
5. **`Sel_φ̂ = 0`.** 3, 9 not cubes in `ℚ₃` ⟹ `Ш(E')[φ̂] = 0` (`selmerShaMap` onto).
6. **Relaxed.** `Sel_φ̂^{3} = {0, x₃, 2x₃}`, `x₃ = ε_*⁻¹κ(3)`: good reduction away from 3, `∛3 ∈ ℝ`.
7. **Strict.** `c ∈ Sel_φ,{3}` ⟹ unramified at every prime ⟹ `χ_c : G_ℚ → ℤ/3` kills every inertia group ⟹ fixed
   field of `ker χ_c` finite Galois, unramified everywhere ⟹ `ℚ` (Minkowski) ⟹ `c = 0`.
8. **Bound.** Orthogonality for `φ̂` at `{3}`: `3 · #Sel_φ ≤ 9`.
9. **`Ш(E)[φ] = 0`.** `#E(ℚ) = 3` ⟹ `φE(ℚ) = 0`; `#E'(ℚ) ≥ 3`; `#Sel_φ = #E'(ℚ)·#Ш(E)[φ]`.
10. **`Ш(E)[3] = 0`.** `φ̂ ∘ φ = [3]` on Ш; steps 5 and 9.
11. **BSD.** `Ш` finite, `Ш[p] = 0` for `p ≥ 5`, with `Ш[2] = Ш[3] = 0` ⟹ `#Ш = 1` (Cauchy) ⟹ BSD for 27a3.

### Cauchy and Dirichlet algebras, 28 Nov 2026. Matrices, Rankin–Cohen brackets, Brandt systems (`tau-track/TauTrack/CauchyDirichlet/{Matrices,RankinCohenSeries,Brandt}.lean`)

Account: `docs/TWO-RINGS-LINEAR-ALGEBRA.md`.

* **Matrices.** Truncating to `N` terms turns each ring into a ring of `N × N` matrices.
  * Cauchy multiplication becomes lower-triangular Toeplitz matrices. The homomorphism property is a re-indexing of the antidiagonal sum.
  * Dirichlet convolution becomes divisor matrices. Here the re-indexing runs over `divisorsAntidiagonal`, through the middle divisor `j + 1 = p₂(k + 1)`.
  * So `ζ ∗ μ = 1` gives `M_B(ζ)M_B(μ) = 1`. The operators `V_d`, `U_d` and `T_p` become sparse matrices, and `E_k` is an eigenvector of `T_p` on the rows `p·i < N`.
* **Brackets.** `θ` is a derivation that commutes with `V_d` up to the factor `d`. The relation `[Θ_hex(q³), F₀]₁ = η(3z)⁸` is checked at `x = q³`, after multiplying by `4·P·P₃³`, as one `linear_combination` of four facts:
  * `G₀·P = P₃³`;
  * its `θ`-derivative;
  * `12θa = a·E₂ + 3a³ − 4b³`;
  * `a² = 1 + 12S − 36S₃`.
* **Brandt systems.** Detailed balance makes `W^{−1/2}BW^{1/2}` symmetric and makes `(1/w_i)` a left eigenvector. Pairing an eigenvector `v` with `(1/w_i)` gives `(λ − deg)·⟨1/w, v⟩ = 0`. An anti-invariant `v` gives a sum `T` with `T = −T`, so `T = 0` over `ℚ`. The tables at 11, 19, 23, 37 and 43 are script data: Lean checks them by `decide`, and for 23 and 43 by `linarith` on the cusp hyperplane.

### Cauchy and Dirichlet algebras, 28 Nov 2026 (later). The Bell map, the sieve, Hecke eigenvalues (`tau-track/TauTrack/CauchyDirichlet/Bell.lean`, `LatticeLadder/RungBell.lean`)

**Statement.** Over any commutative ring `R`, the Bell series `f ↦ ∑_k f(p^k)X^k` at a prime is a ring homomorphism (`bellHom`). All primes together give `bellPi : ArithmeticFunction R →+* (Nat.Primes → R⟦X⟧)`. The multiplicative functions are, as a monoid, the product over the primes of the power series with constant term `1` (`multiplicativeEquiv`); the inverse is Mathlib's formal Euler product. `bellSeries p f · (1 − aX + cX²) = 1` holds exactly when `f(1) = 1`, `f(p) = a` and `f(p^{e+2}) = a f(p^{e+1}) − c f(p^e)` (`bellSeries_mul_heckePoly_eq_one_iff`). Under the Hecke relations, a common eigenvector has multiplicative eigenvalues with these local factors (`hecke_eigenvalues`). For the rungs, `rungIFun j` at `i` and `rhoFun j` at `ρ` are formal Euler products of `1/(1 − a_p X + χ(p)^{j+1}pʲX²)`, with `χ = χ₄` and `χ = χ₋₃` respectively (`rungFun_eq_eulerProduct`, `rhoFun_eq_eulerProduct`).

| Step | Outline |
|---|---|
| ring homomorphism | the divisors of `p^k` are the `p^i`, so the Dirichlet sum at `p^k` is the Cauchy sum at `k` (`bellSeries_mul`); this holds for every `f`, not only multiplicative ones |
| Euler factor at another prime | `ofPowerSeries q F` vanishes at `p^k` for `k ≥ 1` and `p ≠ q`, since `p^k` is not a power of `q`; so its Bell series at `p` is the constant `F(0)` (`bellSeries_ofPowerSeries_of_ne`) |
| Bell series of an Euler product | Mathlib's `tendsTo_eulerProduct_ofPowerSeries` (with the new instance `northcott_primes`): at `p^k` the Euler product equals a finite product over a set `s ∋ p`; take its Bell series at `p` factor by factor, so only the factor at `p` survives (`bellSeries_eulerProduct`) |
| inverse | the Euler product of the Bell series of a multiplicative `f` is multiplicative (Mathlib `isMultiplicative_eulerProduct`) and has the same Bell series, so it is `f` (`eq_of_bellSeries_eq`) |
| sieve | coefficient `n` of `F·(1 − aX + cX²)` is `F_n − aF_{n−1} + cF_{n−2}`; read it at `n = 0`, `1` and `e + 2` |
| eigenvalues | `T(mn)v = T(m)(λ_n v) = λ_m λ_n v`; the same for the prime-power recursion; cancel `v ≠ 0` (`smul_left_injective`), then apply the sieve |
| rungs | split primes: `rungFun_split_pow` (`χ(p) = 1`); inert primes: `rungFun_inert_even` / `_odd` give `a_p = 0` and `c = −(−p)ʲ = χ(p)^{j+1}pʲ` with `χ(p) = −1`; ramified prime: all higher values vanish, `a_p = c = 0`. At `ρ` the same over `ℚ` from `rung_split_pow`, `rung_inert_even`/`_odd`, `rung_three_pow` |

Standard axioms only. Sources: E. T. Bell (1915); Cashwell–Everett (1959); Hecke (1937); the formal Euler product API is Thomas Browning's (Mathlib). The Sturm bound for every finite-index `Γ ≤ SL(2, ℤ)` was already in TauCeti (`ModularForm.sturm_bound_finiteIndex_SL2Z`, ported from Chris Birkbeck's Mathlib PR #39000). Not done: the operators `B(n)` for every `n` on a `BrandtSystem`, which `hecke_eigenvalues` needs before it applies there.

### Cauchy and Dirichlet algebras, 28 Nov 2026 (evening). Hecke eigen-series are Euler products (`tau-track/TauTrack/CauchyDirichlet/EigenSeries.lean`)

**Statement.** Let `F ∈ ℂ⟦q⟧` with `a_1 ≠ 0`, and suppose `T_n F = λ_n F` for every `n ≥ 1`, where `T_n = heckeSeries k n` (coefficients `∑_{d∣(m,n)} d^{k−1}a_{mn/d²}`). Then `λ_n = a_n/a_1`, `λ` is multiplicative, and `bellSeries p λ · (1 − λ_p X + p^{k−1}X²) = 1` (`heckeSeries_eigen`). Every normalised TauCeti `Eigenform N k` is the formal Euler product of `1/(1 − a_p X + χ(p)p^{k−1}X²)` (`eigenCoeff_eq_eulerProduct`). So is `τ`, with `p^{11}` (`tau_eq_eulerProduct`).

| Step | Outline |
|---|---|
| eigenvalue = coefficient | `gcd(1, n) = 1`, so coefficient 1 of `T_n F` is `a_n`; comparing with `λ_n a_1` gives `λ_n a_1 = a_n` |
| multiplicative | coefficient `m` of `T_n F` for coprime `m, n`: one divisor, so `λ_n a_m = a_{mn}`; substitute `a_j = λ_j a_1` and cancel `a_1` |
| prime powers | `m = p^{e+1}`, `n = p`: divisors `{1, p}`, so `λ_p a_{p^{e+1}} = a_{p^{e+2}} + p^{k−1}a_{p^e}`; substitute and cancel; then apply the sieve |
| eigenforms, `τ` | TauCeti's coprime and prime-power recursions, then `bellSeries_mul_heckePoly_of_isMultiplicative` and `eulerProduct_bellSeries` |

Standard axioms only. Sources: Hecke (1937); Mordell (1917). The analytic Euler product of an eigenform's `L`-function is TauCeti's (`ModularForms/LFunction/EulerProduct.lean`); this file gives the formal one in the Dirichlet algebra.

### Cauchy and Dirichlet algebras, 28 Nov 2026 (night). The fermionic inverse (`CauchyDirichlet/Bell.lean`, `EigenSeries.lean`)

**Statement.** If the multiplicative `f` has Bell series `(1 − a_p X + c_p X²)⁻¹` at every prime, the Euler product `g` of the polynomials `1 − a_p X + c_p X²` satisfies `g * f = 1`. Then `g(p) = −a_p`, `g(p²) = c_p`, `g(p^{k+3}) = 0`, and `g(n) = 0` whenever `p³ ∣ n` (`exists_inverse_of_bellSeries_mul_heckePoly`, `apply_prime_pow_of_bellSeries_eq_heckePoly`, `apply_eq_zero_of_cube_dvd`). The instances are every normalised TauCeti eigenform (`eigenCoeff_inverse`) and `τ` (`tau_inverse`).

| Step | Outline |
|---|---|
| existence | `g` is the Euler product of polynomials with constant term `1` (`bellSeries_eulerProduct`); `g * f` is multiplicative with Bell series `1` at every prime, so it is `1` (`eq_of_bellSeries_eq`) |
| values | read the coefficients of `1 − aX + cX²` (`coeff_heckePoly`) |
| cube-free support | write `n = p^v m` with `p ∤ m` and `v ≥ 3`; multiplicativity gives `g(n) = g(p^v) g(m) = 0` |

Standard axioms only.

### Siegel's fundamental domain, 29 Nov 2026 (`tau-track/TauTrack/Siegel/FundamentalDomain.lean`)

**What there already was.** Genus one had Mathlib's `𝒟 = {|z| ≥ 1, |Re z| ≤ 1/2}` (`ModularGroup.fd`), used in RankinSelberg, S44 (systole) and S46 (reflection lines). It also had the shear parametrisation of the truncated domain in Haberland (`ShearGreen.lean`, `BoundaryGreen.lean`), and the triangle `i, ρ, ∞` with its three reflections (`Orbifold/Triangle.lean`). Degree `n` had no fundamental domain: Mathlib has none, and TauCeti (pin 522d48f) has Minkowski reduction only for integral lattices.

**The definition.** `siegelFD n` is the set of `Z` satisfying three conditions, one for each family of generators of `Sp(2n, ℤ)`:

1. *Height* (for `J` and everything it generates): `|det(CZ + D)| ≥ 1` for all `γ`.
2. *Minkowski* (for `Z ↦ UZUᵀ`): `Y = Im Z` is Minkowski-reduced. That is, `y_kk ≤ gᵀYg` whenever `gcd(g_k, …) = 1`, and `y_{k,k+1} ≥ 0`.
3. *Shear* (for `Z ↦ Z + S`): `|Re z_ij| ≤ 1/2` for every entry.

**Proof outline.**
- `height_smul`. Take determinants in `Im(γZ) = (CZ+D)⁻ᴴ Im Z (CZ+D)⁻¹` (`imH_act`). The determinant of a conjugate transpose is the conjugate, so `det Im(γZ) = det Im Z / |det(CZ + D)|²`. Then `heightReduced_iff`: condition 1 holds iff `det Im(γZ) ≤ det Im Z` for all `γ`, by dividing by the positive number `det Im Z`.
- Generators.
  - `smul_gT_val`: the blocks `(1 S; 0 1)` give `num = Z + S`, `den = 1`.
  - `smul_gU_val`: `(U 0; 0 Vᵀ)` gives `UZ(Vᵀ)⁻¹`, and `(Vᵀ)⁻¹ = Uᵀ` from `VU = 1`. Taking imaginary parts entrywise gives `im_smul_gU`, because the entries of `U` are real.
  - `exists_shearReduced`: subtract the rounded real parts, `S_ij = −round(Re z_ij)`. This `S` is symmetric because `Z` is.
  - `j_gJ`: `den(J, Z) = Z`, so condition 1 gives `|det Z| ≥ 1`.
- `toSiegel_mem_siegelFD_iff`, genus one. Condition 2 is empty, because `gcd(g₀) = 1` forces `g₀ = ±1`. Condition 3 is `|Re z| ≤ 1/2`. For condition 1, every `γ ∈ Sp(2, ℤ)` is `spOf g` (`exists_spOf`), so `j = cz + d`. Taking `g = S` gives `|z| ≥ 1`. Conversely, on `𝒟` every `(d, c) ≠ 0` has `|d + cz|² ≥ 1` (S44's `one_le_normSq_of_mem_fd`), and `(c, d) ≠ 0` because `det g = 1`.
- `mem_fd_iff_shear`. For `y > 0`, `x² + y² ≥ 1` iff `y ≥ √(1 − x²)`. So `𝒟` is the image of the half-strip `[−1/2, 1/2] × [0, ∞)` under the shear `(u, v) ↦ (u, √(1 − u²) + v)`. This is Haberland's parametrisation.
- Two triangles.
  - `mem_fd_iff_triangle`: `σ₁` negates `Re` and keeps `|z|`, so `𝒟 = Δ ∪ σ₁(Δ)`.
  - `exists_triangleAction_mem_triangle`: take `g` with `gz ∈ 𝒟` (Mathlib's `exists_smul_mem_fd`). `g` acts through the Coxeter group (`exists_triangleAction_eq_smul`), so compose with `σ₁` if needed.
- `negConj_mem_siegelFD`. Conjugating `γ` by `diag(1, −1)` gives `flipSp γ = (A −B; −C D)`, which is again in `Sp(2n, ℤ)`. Because `C` and `D` are real, `det(C(−Z̄) + D)` is the complex conjugate of `det(−CZ + D)`. Hence `Z ↦ −Z̄` preserves condition 1. It fixes `Im Z` and negates `Re Z`, so it preserves conditions 2 and 3 as well.

**Open.**
- Every orbit meets `F_n`: **done 29 Nov 2026**, in the next section.
- `F_n` is cut out by finitely many walls.
- Interior points of `F_n` in the same orbit differ by `±1`.
- The volume: the arithmetic and the Tamagawa form are done (sections below), and so is the invariant measure `det Y^{−(n+1)} dX dY` (S9(b)). Siegel's theorem that `V_n` is the volume of `F_n` for this measure is open.

### Every orbit meets `F_n`, 29 Nov 2026 (`Siegel/Reduction.lean`, `Siegel/HeightMax.lean`)

**Statement.** `exists_smul_mem_siegelFD`: for every `Z ∈ ℍ_m` there is `γ ∈ Sp(2m, ℤ)` with `γZ ∈ F_m` (Siegel 1939). It uses the standard axioms only.

**Proof outline.**
- *Finitely many lattice points in an ellipsoid* (`finite_qInt_le`). A positive definite `A` has `μ‖v‖² ≤ vᵀAv` for some `μ > 0`. The minimum of `vᵀAv` on the unit sphere is attained by compactness (`exists_lower_bound`). So `{x ∈ ℤᵐ : xᵀAx ≤ c}` is bounded, hence finite. With finite sublevel sets, any nonempty family has a minimiser (`exists_min_of_finite_sublevel`).
- *Minkowski reduction over `ℝ`* (`exists_minkowskiReduced`). Choose the rows of `U ∈ GL(m, ℤ)` one at a time in lexicographic order: row `k` minimises `gᵀYg` over the `g` with `gcd(g_k, …, g_{m−1}) = 1` that can still be completed. Completion uses Bezout through `Generation`'s `exists_unit_mulVec_eq_single`. The first condition of Minkowski reduction is then the minimality (`minkowskiFirst_of_lexMin`). The second, `y_{k,k+1} ≥ 0`, comes from a diagonal `±1` matrix chosen row by row (`signSeq`). This changes no diagonal entry.
- *The height as a Plücker form* (`HeightMax.lean`).
  - For `γ ∈ Sp(2m, ℝ)` the bottom rows are Lagrangian, `C Dᵀ = D Cᵀ` (`rows_lagrangian`). So the imaginary cross terms cancel: `(CZ + D) Y⁻¹ (CZ + D)ᴴ = (CX + D) Y⁻¹ (CX + D)ᵀ + C Y Cᵀ`, a real matrix (`den_mul_mul_conjTranspose`).
  - Factor `Y = RᵀR` by the spectral theorem (`exists_factor`). With `G = (C D)` and `K = (Rᵀ, XR⁻¹; 0, R⁻¹)` this is `H Hᵀ` with `H = GK` (`gk_mul_transpose`). So `|det(CZ + D)|² = det Y · det(HHᵀ)` (`normSq_j_eq`), and `det Im(γZ) = 1/det(HHᵀ)` (`height_smul_eq_inv`).
  - Cauchy–Binet (TauCeti's `Matrix.compound_mul`) gives `det(HHᵀ) = p Q pᵀ`. Here `p` is the integral Plücker vector of `G`, its `m × m` minors (`plucker`), and `Q = K_m K_mᵀ` with `K_m` the `m`-th compound of `K` (`det_HHt_eq_qInt`). `K_m` is invertible because `K` is, so `Q` is positive definite (`posDef_pluckerForm`).
  - So `det Im(γZ)` is `1/q(p(γ))` for one positive definite form `q`. Finitely many `p` have `q(p) ≤ c`, so the height has a maximum on the orbit (`exists_height_max`).
- *Assembly.*
  1. Move `Z` to a point `W` of maximal height. It satisfies the height condition (`heightReduced_iff`).
  2. Apply `Z ↦ UZUᵀ` with `U` from the Minkowski step. This keeps the height, because `det U = ±1` (`height_smul_gU`).
  3. Apply the shear `Z ↦ Z + S` that rounds the real parts. This keeps `Im Z` (`im_smul_gT`).

  A move that keeps the height keeps the height condition (`heightReduced_smul_of_height_eq`).

### The invariant measure on `ℍ_n`, 29 Nov 2026 (`Siegel/SymCongruence.lean`, `Siegel/InvariantMeasure.lean`)

**Statement.** In the coordinates `s = (z_ij)_{i ≤ j} ∈ ℂ^{n(n+1)/2}`, let `μ` be Lebesgue measure on `ℍ_n` with density `det(Im Z)^{−(n+1)}` (`siegelMeasure`). For every `γ ∈ Sp(2n, ℝ)` and every `g ≥ 0`, `∫ g(γZ) dμ = ∫ g dμ` (`lintegral_siegelMeasure_comp_act`, Siegel 1943). The `Sp(2n, ℤ)` case is `lintegral_siegelMeasure_comp_act_int`. Only the standard axioms are used.

**Proof outline.**
- *Congruence on symmetric matrices* (`SymCongruence.lean`, any field with `2 ≠ 0`). `S ↦ MSMᵀ` is a linear map `congMap M` of the coordinate space, and `M ↦ det(congMap M)` is multiplicative.
  - On a transvection the value is `1`. Conjugating by `diag(…, 2, …)` doubles the parameter, and two transvections with the same indices multiply by adding their parameters. So the value `x` has `x = x²` and `x ≠ 0`.
  - On `diag(d)` the coordinate `(i, j)` is multiplied by `d_i d_j`. Each index occurs `n + 1` times among the pairs `i ≤ j`, so the value is `(det)^{n+1}`.
  - Mathlib writes every matrix as transvections times a diagonal times transvections. Hence `det(congMap M) = (det M)^{n+1}` (`det_congMap`).

  TauCeti has the real case on the self-adjoint submodule. Over `ℂ`, Mathlib's `LinearMap.det_restrictScalars` turns this into the real determinant `|det W|^{2(n+1)}` (`det_restrictScalars_congMap`).
- *The derivative of the action* (`hasFDerivAt_act`). `γZ = (AZ + B)(CZ + D)⁻¹`. Use the product rule, and Mathlib's derivative of `Ring.inverse` in the matrix normed ring. Together with S11's identity `A − (γZ)C = (CZ + D)⁻ᵀ` (`sub_act_mul_eq`), the derivative is `U ↦ (CZ + D)⁻ᵀ U (CZ + D)⁻¹`. This is congruence by `W = (CZ + D)⁻ᵀ`, of real determinant `|det(CZ + D)|^{−2(n+1)}` (`det_actDeriv`).
- *Density.* `det Im(γZ) = det Im Z / |det(CZ + D)|²` (`height_smul`). So `det Im(γZ)^{−(n+1)}` is `det Im Z^{−(n+1)} · |det(CZ + D)|^{2(n+1)}`, and the Jacobian cancels this factor (`jacobian_mul_density`).
- *Change of variables.* `γ` maps `ℍ_n` bijectively onto itself (`image_actCoord`, `injOn_actCoord`, from the group action). Mathlib's `lintegral_image_eq_lintegral_abs_det_fderiv_mul` gives the result for the whole group at once, without generators.

### Siegel's volume and its Tamagawa form, 29 Nov 2026 (`Siegel/Volume.lean`, `Siegel/Tamagawa.lean`)

**Statements.**
- `siegelVolume n = 2 ∏_{k=1}^n π^{−k} Γ(k) ζ(2k)`, with `V_1 = π/3`, `V_2 = π³/270` and `V_3 = π⁶/127575`.
- Bernoulli form: `V_n = 2 ∏ (k−1)! 2^{2k−1} |B_{2k}| π^k/(2k)!`.
- Against Harder's `χ = ∏ ζ(1 − 2k)` (−1/12, −1/1440): `V_n = 2 ∏ (2^{2k−1} π^k (k−1)!/(2k−1)!) · |χ|`.
- Genus one: TauCeti's covolume of `PSL(2, ℤ)` is `V_1`. The local density is `#SL(2, 𝔽_p)/p³ = 1 − p^{−2}`, with product `6/π²`, the density of coprime pairs. The halved coprime Eisenstein series has residue `3/π = 1/V_1`.
- Every genus (`Tamagawa.lean`):
  - Dickson's `#Sp(2n, 𝔽_p) = p^{n²} ∏ (p^{2k} − 1)` equals `p^{n(2n+1)} ∏_{k=1}^n (1 − p^{−2k})`.
  - `∏_p ∏_k (1 − p^{−2k}) = ∏_k ζ(2k)^{−1}`.
  - Hence `V_n = 2 ∏ π^{−k} Γ(k) · (∏_p #Sp(2n, 𝔽_p)/p^{dim Sp_{2n}})^{−1}` (`siegelVolume_eq_tamagawa_card`).

**Proof outline.**
- The values come from `riemannZeta_two_mul_nat` (Bernoulli form of `ζ(2k)`) and `riemannZeta_neg_nat_eq_bernoulli`.
- The Euler product is Mathlib's `riemannZeta_eulerProduct_hasProd` at `s = 2k`, inverted, moved from `ℂ` to `ℝ`, and multiplied over `k` (`hasProd_prod`).
- Dickson's formula is rewritten by induction on `n` (`spOrder_succ`): `(n+1)(2n+3) = n(2n+1) + (2n+1) + 2(n+1)`.

**Not proved here.**
- Siegel's theorem that `V_n` is the volume of `Sp(2n, ℤ)\ℍ_n` for `n ≥ 2`, with the invariant measure.
- Weil's `τ(Sp_{2n}) = 1`, whose shape the last formula has.

### Dickson's order of `Sp(2N, 𝔽_p)`, by Lagrangian frames, 29 Nov 2026 (`Siegel/Dickson.lean`)

**Statements.**
- `natCard_symplecticGroup`: `#Sp(2N, 𝔽_p) = p^{N²} ∏_{k=1}^N (p^{2k} − 1)` for every `N` and every prime `p`.
- `siegelVolume_eq_tamagawa_group`: `V_N = 2 ∏ π^{−k} Γ(k) · (∏_p #Sp(2N, 𝔽_p)/p^{N(2N+1)})^{−1}`, now with the true group order rather than Dickson's formula.
- `completeSp`: every Lagrangian frame of `𝔽_p^{2N}` is the bottom half of a symplectic matrix.

**Proof outline.** This is the framework of `LagrangianCount.lean`: `ω(x, y) = x · J y` and `|L| · |L^⊥| = p^{2N}`.
1. Isotropic frames of length `k` (independent, pairwise `ω`-orthogonal) number `∏_{i<k} (p^{2N−i} − p^i)`. The next vector lies in `⟨f⟩^⊥` (`p^{2N−k}` points) and outside `⟨f⟩` (`p^k` points). The equivalence `isoFrameSuccEquiv` splits off the last vector (`Fin.snoc`).
2. The bottom rows of `M ∈ Sp` form a Lagrangian frame. `M J Mᵀ = J` read entrywise is `ω(row a, row b) = J_ab` (`mem_symplecticGroup_iff_omegaMod`).
3. Completion. Given a Lagrangian frame `f`, the map `v ↦ (ω(v, f_j))_j` has kernel `⟨f⟩^⊥`, which has `p^N` elements, so by rank–nullity it is onto. Choose `g_i` with `ω(g_i, f_j) = −δ_ij`. Replace `g_a` by `g_a + ∑_{b<a} ω(g_b, g_a) f_b`. That keeps `ω(·, f)` and makes the `g` isotropic. The rows `(g, f)` then form a symplectic matrix.
4. Fibres. If `K ∈ Sp` has bottom rows `(0 1)`, then `K = (1 S; 0 1)` with `S` symmetric (`eq_shear_of_bottom`). So `(f, S) ↦ (1 S; 0 1) · completeSp f` is a bijection from frames × `Sym_N(𝔽_p)` onto `Sp`. Its inverse sends `M` to its bottom frame and to `M · (completeSp f)⁻¹`. TauCeti's `Matrix.natCard_isSymm` counts `Sym_N`.
5. Arithmetic: `p^{2N−i} − p^i = p^i (p^{2(N−i)} − 1)`, the product reflected, and `binom(N, 2) + binom(N+1, 2) = N²`.

Sanity check by `#eval`: `#Sp(4, 𝔽_2) = 720`, `#Sp(4, 𝔽_3) = 51840`.

**Library check (29 Nov 2026).** Mathlib has `Matrix.card_GL_field` and `Matrix.card_SL_field`. Neither Mathlib nor TauCeti (pin 522d48f) has the order of the symplectic group: octo search, and a grep of `card` in TauCeti's symplectic files. TauCeti's `BilinearForm/SymplecticBasis.lean` gives symplectic bases, a different route to step 3, which we did not use.

**Not proved here.**
- The count over `𝔽_q` for prime powers `q`. The argument is the same, but `omegaMod` lives on `ZMod m`.
- Surjectivity of `Sp(2N, ℤ) → Sp(2N, 𝔽_p)`. With it, `completeSp` would close the `m = p` case of the "not proved" item in `HeckeLagrangian.lean`. Not tried.
- The count modulo `p^r`.

**Status notes.** Every `Siegel/` file named in the last four sections now ends its docstring with `## Status (29 Nov 2026)`: what is proved, what is open, a rough difficulty, and what was tried.

### S62: the H² package of `E_i × E_i`, 29 Nov 2026 (`GaussianSurface/H2Package.lean`, `GaussianSurface/HeckeBridge.lean`)

**Statements.**
- `h2CharPoly_curve32`: at every odd `p`, `det(1 − X·Frob_p | H²) = (1 − pX)³(1 − χ₋₄(p)pX)(1 − c_pX + χ₋₄(p)p²X²)`, with Künneth's `H² = Λ²H¹ ⊕ (H¹ ⊗ H¹) ⊕ Λ²H¹`.
- `bellSeries_h2Fun_mul_h2CharPoly`: `h2Fun = id³ * (χ₋₄·id) * c` has Bell series `det(1 − X·Frob_p | H²)⁻¹` at every odd `p` (and `(1 − 2X)⁻³` at `2`).
- `LSeries_h2Fun`: `L(h2Fun, s) = ζ(s − 1)³ L(χ₋₄, s − 1) L(η(4z)⁶, s)`, `Re s > 4`.
- `LSeries_h2Fun_eq_orbit`: the same with `ζ(s − 1)L(χ₋₄, s − 1) = ¼E*(i, s − 1)`, the genus-one orbit sum at `z = i`.
- `hasPoleOfOrder_h2_algebraic`: the algebraic part has a pole of order exactly `3` at `s = 2`; over `ℚ(i)`, `4`.
- `psiCoeff_eq_coeff_eta16`: S41's `L(ψ, s)` has the coefficients of `η(4z)⁶` at every `n`.

**Proof outline.**
- Local: S54's `kunnethTrace_eq_eta` gives `c_p = a_p² − p − χ₋₄(p)p`. At split `p` the factorisation is a ring identity. At inert `p`, `a_p = 0` and `c_p = 0`, and `(1 − pX)⁴(1 + pX)² = (1 − pX)³(1 + pX)(1 − p²X²)`.
- Formal: Bell series turn convolution into products (`bellSeries_mul`). `id` and `χ₋₄·id` have Bell series `(1 − pX)⁻¹` and `(1 − χ₋₄(p)pX)⁻¹` by the sieve (`bellSeries_mul_heckePoly_of_isMultiplicative`). `c` has `(1 − c_pX + χ₋₄(p)p²X²)⁻¹` (S56 `bellSeries_rungFun`, with `χ³ = χ`).
- Analytic: `L(n·f, s) = L(f, s − 1)` termwise. Then Mathlib's `ArithmeticFunction.LSeries_mul'` four times, with summability from `LSeriesSummable_one_iff`, `LSeriesSummable_of_one_lt_re` and S56's `rungCoeff_summable`.
- Orbit: `realEisenstein_I_eq` (Zeros) is `E*(i, s) = 4ζ(s)L(s, χ₄)`.
- Poles: `((s − 1)ζ(s))³ L(χ₋₄, s) → L(χ₋₄, 1) ≠ 0` (Mathlib's residue and nonvanishing), then S41's `HasPoleOfOrder.comp_sub`.
- Bridge: the sum of `ψ` over all `α` of norm `n` is a sum over (unit, primary) pairs. `ψ(uβ) = ψ(β) = β²`, and each primary `β` is `toG v` with `v` in S56's fibre.

**The Tate shape (`GaussianSurface/TatePole.lean`).** The goal is that the full `L(H², s)` has a pole of order exactly 3 at `s = 2`, so the transcendental factor must not vanish there: `L(η(4z)⁶, 2) ≠ 0`. The point `s = 2` is the edge of absolute convergence, where the usual tool is Hecke's nonvanishing. This proof avoids it.
1. On the imaginary axis `η(it)` is real (`eta_I_mul_re`) and nonzero, so `η(4it)⁶ > 0` (`eta16_re_pow_pos`).
2. Mathlib's completed `L`-function is the Mellin integral `Λ(f, s) = ∫₀^∞ f(it) t^{s−1} dt`, convergent for every `s` (`IsStrongFEPair.hasMellin`). For real `σ > 0` it is the integral of a positive function, so `Λ(σ) > 0` (`setIntegral_pos_iff_support_of_nonneg_ae`).
3. `L = Λ · 2/Γ_ℂ(σ)` with `Γ_ℂ(σ) = 2(2π)^{−σ}Γ(σ) > 0`, so `L(σ) > 0` (`L_ofReal_pos_of_imagAxis`, for any cusp form positive on the axis).
4. S56's lattice series is Mathlib's `L` (`LSeries_rungCoeff_two_eq_L`). Multiply the pole of order 3 of `ζ(s − 1)³L(χ₋₄, s − 1)` by the continuous nonzero factor (`hasPoleOfOrder_LH2`).
5. Over `ℚ(i)`, `(ζ(s − 1)L(χ₋₄, s − 1))⁴ L(η(4z)⁶, s)²` has order 4, the Hodge rank of S52 (`tate_shape_gauss`). The centre `L(η(4z)⁶, 3/2) ≠ 0` comes from the same lemma.

**The Galois side (`GaussianSurface/GaloisTate.lean`).** Tate's conjecture reads the pole order as the rank of the Galois-invariant classes.
1. On `y² = x³ − x` in characteristic `p`, `[c](x, y) = (−x, cy)` with `c² = −1` is the automorphism `i`, and `Frob ∘ [c] = [c^p] ∘ Frob` with `c^p = χ₋₄(p)c` (`frobMap_cmMap`, `pow_eq_chi_mul`). So Frobenius fixes the graph `Γ_i` at split primes and sends it to `Γ_{−i}` at inert ones.
2. On classes this is S51's `conjClass` at inert primes (`frobClass`, `frobClass_graphClass`). In S42's coordinates on `NS ≅ ℤ⁴` it is `diag(χ₋₄(p), 1, 1, 1)` (`toMatrix_frobNS`).
3. The algebraic part of the Euler factor is `det(1 − pX·Frob_p | NS) = (1 − pX)³(1 − χ₋₄(p)pX)` (`h2CharPoly_curve32_galois`).
4. The classes fixed at every odd prime are S51's `fixedHodge`, of rank 3 (`galoisInv_oddPrimes`; the prime 3 already forces it). So the pole order equals the invariant rank (`tate_EiEi_rat`).
5. Base change: the coefficients of `η(4z)⁶` live on `n ≡ 1 (mod 4)`, so the form equals its twist by `χ₋₄` (`pmul_chiA_rungFun_two`). Twisting is multiplicative for Dirichlet convolution (`pmul_chiA_mul`), so `L(H² ⊗ χ₋₄) = L(χ₋₄, s−1)³L(χ₀, s−1)L(η(4z)⁶, s)`, and `L(H²)L(H² ⊗ χ₋₄) = (1 − 2^{1−s})(ζL(χ₋₄))⁴(s−1)L(η(4z)⁶, s)²` (`LH2_mul_LH2tw`). Its pole has order 4, the rank of `NS`, all fixed at split primes (`tate_EiEi_gauss`).

**The true half-plane (`GaussianSurface/H2Package.lean`).** A bound on prime powers passes to all `n` for multiplicative functions (`abs_le_of_primePow`). At a split prime `c(pᵉ) = Re Σ_a (πᵃπ̄^{e−a})²` (S56), and `|Re w²| ≤ N(w) = pᵉ`; at an inert prime `c(p^{2k}) = p^{2k}`; otherwise `0`. So `|c(n)| ≤ n·d(n) = (id ∗ id)(n)` and `Σ c(n)n^{−s}` converges absolutely on `Re s > 2` (`rungCoeff_two_summable`). Both the lattice series and Mathlib's `L` are analytic there and agree on `Re s > 5/2`, so they agree on `Re s > 2` (identity theorem).

**Ideal sums (`GaussianSurface/IdealSum.lean`).** Over `ℚ(i)` every factor of `L(H²)` is a sum over the ideals of `ℤ[i]`.
1. `ℤ[i]` is a PID with four units (TauCeti). The map `(𝔞, u) ↦ u·gen(𝔞)` is a bijection from {ideals of norm `n`} × units onto {elements of norm `n`} (`idealUnitEquiv`), and those are the pairs `a² + b² = n` (`coordNormEquiv`).
2. `ψ(α) = λ(α)α²` is unit-invariant, so `Σ_{N𝔞=n} ψ(𝔞) = ¼ Σ_{a²+b²=n} ψ(a + bi) = c(n)` (`idealCoeff_psiIdeal`, through S62's `psiCoeff_eq_rungFun`). `λ` vanishes on even norms, so `ψ` has conductor at `(1 + i)` (`psiIdeal_eq_zero_of_even`).
3. `Σ_𝔞 N𝔞 · N𝔞^{−s} = ζ_{ℚ(i)}(s − 1)` (`idealLSeries_absNorm`); `L(ψ, s) = L(ψ̄, s) = L(η(4z)⁶, s)` on `Re s > 2`.
4. `L(H²/ℚ(i), s) := ζ_{ℚ(i)}(s − 1)⁴ L(ψ, s) L(ψ̄, s) = (ζL(χ₋₄))⁴(s − 1) L(η(4z)⁶, s)²` (`LH2Gauss_eq`), and `(1 − 2^{1−s}) L(H²/ℚ(i), s) = L(H², s) L(H² ⊗ χ₋₄, s)` (`LH2Gauss_mul_eq`). The coefficientwise twist kills the Euler factor `(1 − 2^{1−s})^{−1}` of one copy of `ζ_{ℚ(i)}(s − 1)` at `(1 + i)`: that is the factor at 2.
5. For `K = ℚ(i)`, `ζ_{ℚ(i)}(s − 1) = ¼E*(i, s − 1)` (`idealLSeries_absNorm_eq_realEisenstein`): the Tate classes over `ℚ(i)` are the fourth power of the square lattice's orbit sum.

**Higher genus (`SiegelEisenstein/LagrangianEpstein.lean`, `SiegelEisenstein/LagrangianPoints.lean`, `SiegelEisenstein/LagrangianGenusOne.lean`).** The genus-one orbit sum runs over the points of `ℙ¹ = LG(1, 2)`; in genus `m` it runs over the integral points of the Lagrangian Grassmannian.
1. HeightMax: `det Im(γZ) = 1/q_Z(p(γ))`, `p(γ)` the Plücker vector of the bottom rows, `q_Z` positive definite (`pluckerQ_plucker`). Define `E_m(Z, s) = Σ_{p} q_Z(p)^{−s}` over the Plücker points (`siegelEpstein`).
2. Cauchy–Binet: the bottom rows of `γδ` are those of `γ` times `δ`, so `p(γδ) = p(γ)·δ^{(m)}` (`plucker_mul`). Right multiplication permutes the Plücker points (`pluckerPerm`, inverse `(δ⁻¹)^{(m)}`), and `q_{δZ}(p(γ)) = 1/det Im(γδZ) = q_Z(p(γδ))`, so `E_m(δZ) = E_m(Z)` (`siegelEpstein_smul`).
3. `q_Z ≥ μ‖p‖²`, and `Σ_{ℤ^N} ‖x‖^{−2s}` converges for `2s > N` (Mathlib's `ZLattice.summable_norm_rpow` on the span of the standard basis), so `E_m` converges for `s > C(2m, m)/2` (`summable_siegelEpstein`).
4. Genus two: `ω(row₁, row₂) = 0` is `p₁₃ + p₂₄ = 0` (`pl2_isotropic`, from `C Dᵀ = D Cᵀ`); with the Plücker relation (`pl2_plucker`, a ring identity) the five coordinates `(p₁₃, p₁₂, p₃₄, p₁₄, p₂₃)` are isotropic for `x² + yz + uw` (`q32_pt5`), signature `(3, 2)`.
5. Over `𝔽_p`: a full isotropic frame spans a Lagrangian, and the frames spanning `L` are its ordered bases (`frameFiberEquiv`), of which there are `∏_{i<N}(p^N − p^i)` (Mathlib's `card_linearIndependent`). Dickson's frame count `∏_{i<N}(p^{2N−i} − p^i)` and `p^{2N−i} − p^i = (p^{N−i} + 1)(p^N − p^i)` give `#LG = ∏_{k=1}^{N}(p^k + 1)` (`natCard_lagrangianSub`), which expands as `Σ_{S ⊆ [N]} p^{ΣS}` (`Finset.prod_add`).
6. Genus one: `SL(2, ℤ) → Sp(2, ℤ)` is onto and the Plücker vector of `spOf γ` is the bottom row `(c, d)`; every coprime pair is a bottom row. So the Plücker points are Mathlib's `gammaSet 1 1 0` (`pluckerSetOneEquiv`) and `E_1(z, s) = coprimeEisenstein s z` (`siegelEpstein_one`). At `i`, `ζ(2s)E_1(i, s) = 4ζ_{ℚ(i)}(s)`, and the Tate-class factor of the ideal-sum `L(H²/ℚ(i), s)` is `¼ζ(2s − 2)E_1(i, s − 1)` (`idealLSeries_absNorm_eq_siegelEpstein`).

**The split part (`SiegelEisenstein/LagrangianSplit.lean`).**
1. `SL(2, ℤ)² → Sp(4, ℤ)` by diagonal blocks (`splitSp`); at `diag(z, w)`, `det(CZ + D) = (c₁z + d₁)(c₂w + d₂)` (`j_splitSp`), so the height is `Im(γ₁z)·Im(γ₂w)` (`height_splitSp`).
2. The bottom rows `diag(c₁, c₂), diag(d₁, d₂)` have Plücker point `(c₁, d₁) ⊗ (c₂, d₂)` (`pl2_splitSp`): `x = p₁₃ = 0` and `(y, z, u, w) = (c₁c₂, d₁d₂, c₁d₂, −d₁c₂)`, a null vector of `yz + uw`, signature `(2, 2)` (`pt5_splitSp`).
3. Negating both rows multiplies the minors by `(−1)² = 1` (`plucker_neg_gMat`, `compound_smul`). Conversely equal tensors force `det(v₁, v₁')·v₂' = 0`, so `v₁' = ±v₁` (`eq_or_eq_neg_of_det`: `v' = tv` with `t = av'₀ + bv'₁` from `av₀ + bv₁ = 1`, and `t` a unit), and likewise `v₂' = ±v₂`; mixed signs make every product `cᵢdⱼ` vanish, impossible (`splitPl_eq_iff`). With a sign bit this is `splitEquiv : pairs ≃ split points × Bool`.
4. Sum: `E_1(z)E_1(w) = Σ_{pairs} e_z(v₁)e_w(v₂)` (Mathlib's `tsum_mul_tsum_of_summable_norm`) `= Σ_{split × Bool}` (each term is a split height, `pluckerQ_splitPl`) `= 2·split` (`coprimeEisenstein_mul_eq_splitPart`). The split points are among all Plücker points, so `≤ 2E₂(diag(z, w))` for `s > 3`.
5. At `diag(i, i)`: `ζ(2s)E_1(i, s) = 4ζ_{ℚ(i)}(s)` gives `ζ(2s)²·split = 8ζ_{ℚ(i)}(s)²` (`splitPart_I`), so `(Σ_𝔞 N𝔞^{1−s})² = ζ(2s − 2)²·split(s − 1)/8`.
6. Pairing: `CZ + D = (C D)·[Z; 1]`, and Cauchy–Binet on `(C D)` (`m × 2m`) and `[Z; 1]` (`2m × m`) gives `det(CZ + D) = Σ_J p_J(γ)π_J(Z)` (`j_eq_sum_plucker`), hence `det Im(γZ) = det Y/|⟨p(γ), π(Z)⟩|²`.

**The non-split part and the coupling `τ` (`SiegelEisenstein/LagrangianNonSplit.lean`).**
1. Coordinates: `a = p₀₁, b = p₀₃, c = −p₁₂, d = p₂₃, x = p₀₂ = −p₁₃` (`plA`, …, `plX`). Expanding the `2 × 2` determinant of `CZ + D` at `Z = (z τ; τ w)` and using isotropy gives `det(CZ + D) = a(zw − τ²) + bz + cw + d − 2xτ` (`j_coupled`).
2. The Plücker relation `p₀₁p₂₃ − p₀₂p₁₃ + p₀₃p₁₂ = 0` with `p₁₃ = −p₀₂` gives `ad − bc = −x²` (`plA_mul_plD_sub`).
3. If `x ≠ 0` then `az + c ≠ 0` (otherwise `a = c = 0` and `x = 0`), and `det(CZ + D) = (az + c)(w + g·z)` with `g·z = (bz + d)/(az + c)`, `Im(g·z) = x² Im z/|az + c|²` (`j_diagZ_factor`, `im_corr`).
4. Mathlib's `cosh_half_dist` gives `cosh(ρ(w, u)/2) = |w − ū|/(2√(Im w Im u))`; at `u = −\overline{g·z}` this is `|w + g·z|/(2√(Im w Im g·z))`, so `det Im(γ·diag(z, w)) = Im z Im w/(|az + c|²|w + g·z|²) = 1/(4x² cosh²(ρ/2))` (`height_nonsplit`).
5. Taylor in `τ`, one term: for `P = A + Bτ + Cτ²`, `∂P^m = mP^{m−1}(B + 2Cτ)` and `∂²P^m(0) = m(m−1)A^{m−2}B² + 2mCA^{m−1}` (`deriv_deriv_quad_zpow`, via an eventual equality near `0`). With `B = −2x`, `C = −a`, and the mixed derivative `∂_z∂_w P^m = m(m−1)P^{m−2}(aw + b)(az + c) + maP^{m−1}`, the identity `(aw + b)(az + c) = aP₀ + x²` (step 2) cancels the `a`-terms: `½∂_τ²F + (1/m)∂_z∂_wF = (m − 1)(2m + 1)x²P₀^{m−2}` (`heat_correction`, `heat_correction_lagrangian`). First order: `∂_τF = −2mxP₀^{m−1}` (`deriv_tau_lagrangian`).

**The sum and the double cosets (`SiegelEisenstein/LagrangianNonSplitSum.lean`, `SiegelEisenstein/LagrangianHecke.lean`).**
1. Base bound: `|⟨p, π(diag(z, w))⟩|² = Im z Im w · q(p) ≥ Im z Im w · μ‖p‖²` (`pluckerQ_plucker`, the positive Plücker form). Perturbation: `|L(p; z', τ, w') − L(p; z, 0, w)| ≤ ‖p‖ r(|z| + |w| + 6)` on the polydisc of radius `r ≤ 1`; with `r` small, `|L| ≥ (c/2)‖p‖` there (`exists_polydisc_bound`).
2. So `|L^{−k}| ≤ (c/2)^{−k}‖p‖^{−k}`, summable over `ℤ⁶` for `k > 6`. Cauchy's estimate on a smaller ball bounds the derivatives; Mathlib's `Complex.hasSum_deriv_of_summable_norm`, applied twice (and once per variable for `∂_z∂_w`), moves the derivatives inside (`hasSum_deriv_deriv`, `hasSum_deriv_mixed`); the per-term identity `heat_correction` gives `hasSum_heat`.
3. Primitivity: `γJγᵀ = J` gives `A Dᵀ − B Cᵀ = 1`; Cauchy–Binet expands `det(A Dᵀ − B Cᵀ) = 1` as an integral combination of the bottom Plücker coordinates (`bezout_poly`). A common divisor `e` of the Hecke matrix has `e² ∣ ad − bc = −x²`, so `e ∣ x`, so `e ∣ 1` (`isUnit_of_dvd_heckeM`).
4. Right multiplication by `splitSp(γ₁, γ₂)` replaces columns `(v₀, v₂)` by `γ₁ᵀ`-combinations and `(v₁, v₃)` by `γ₂ᵀ`-combinations: `x ↦ (det γ₁)x = x`, `M ↦ γ₁ᵀ M (Sγ₂S)` (`plX_mul_splitSp`).
5. Two primitive matrices of determinant `x²` are both in `SL(2, ℤ) diag(1, x²) SL(2, ℤ)` (TauCeti, Shimura 3.32–3.33 at level 1, translated from `GL(2, ℚ)` in `exists_SL_mul_diag_mul`), so `M' = PMQ`; step 4 realises `P, Q`; equal `(x, M)` give equal Plücker points (`plucker_eq_of_heckeM_eq`). Hence `nonsplit_orbit`; with `γ_x = (0 −1; 1 S)`, `S = (0 x; x 0)`, also `heckeM_surj`.

**Split = `{x = 0}`, the fibres, the kernels (`SiegelEisenstein/LagrangianHeckeSum.lean`, `SiegelEisenstein/LagrangianSpectral.lean`).**
1. If `x = 0` the Hecke matrix `M` is primitive of determinant `0`. Its first nonzero row is `g·v` with `v` primitive (`exists_primitive_mul`); the other row is parallel to `v`, so an integral multiple of it (`exists_mul_of_parallel`). So `M = u vᵀ`, with `u` primitive because `M` is (`exists_outer_of_det_zero`).
2. Take `γ₁, γ₂ ∈ SL(2, ℤ)` with bottom rows `u` and `(v₁, v₀)`. The split point of `splitSp(γ₁, γ₂)` has `x = 0` and the same Hecke matrix, so by step 5 above it is the same point (`split_of_plX_eq_zero`, `mem_splitSet_iff`).
3. For `x ≠ 0`, `p ↦ M(p)` from the fibre `{qx = x}` to the primitive matrices of determinant `x²` is injective (step 5 above) and onto (`heckeM_surj`): `fiberEquiv`.
4. Regroup the summable series of `hasSum_heat` by the value of `x` (`Equiv.sigmaFiberEquiv`, `HasSum.sigma`). The `x = 0` fibre contributes `0·…`. Each `x ≠ 0` fibre becomes `x² K_{k+2,x²}` through `fiberEquiv`, since `⟨p, π(diag(z, w))⟩ = M₀₁zw + M₀₀z + M₁₁w + M₁₀` (`Lfun_heckeMp`): `hasSum_heat_kernel`.
5. Modularity: `L_M(z, w) = (z, 1)·MP·(w, 1)ᵀ`, so `(w, 1)ᵀ ↦ g(w, 1)ᵀ/(cw + d)` turns `L_M` into `L_{M·PgP}/(cw + d)` (`pairM_smul_right`), and similarly `L_M(gz, w) = L_{gᵀM}(z, w)/(cz + d)`. Multiplying by a determinant-one integral matrix keeps determinant and primitivity (a prime dividing every entry of `AB` divides every entry of `ABB⁻¹`), so it permutes the index set. Reindexing the `tsum` gives the weight-`κ` laws, with no convergence needed (`heckeKernel_smul_right`, `heckeKernel_smul_left`).
6. Convergence: restrict the bound `‖L_p‖ ≥ c‖p‖` to the fibre and carry it across `fiberEquiv` (`summable_heckeKernel`).
7. Spectral side, numerics only so far: `K_{κ,n}` is the primitive part of Zagier's `ω_n`, whose unfolding against the reproducing kernel gives `ω_n = C_κ n^{1−κ} Σ_f a_f(n) f ⊗ f/(f, f)`. Möbius over `d² ∣ n` and `Σ_y a_f(y²)y^{−s} = L(Sym² f, s)/ζ(2s − 2κ + 2)` turn the `τ²` coefficient into `2(k + 1)(2k − 1)C_{k+2}/(ζ(k)ζ(2k − 2)) Σ_f L(Sym² f, 2k) f ⊗ f/(f, f)`. At `κ = 12` the script checks every factor (`scripts/numerics/hecke_kernel_spectral.py`). The Lean route S1–S6 is in the unpublished plan of S62, item (g⁗).

**The kernels are cusp forms (`SiegelEisenstein/LagrangianCusp.lean`).**
1. Holomorphy: on a polydisc around `(z₀, w₀)` the Plücker terms satisfy `|L_p| ≥ C‖p‖`; restricted to the fibre over `x` this is a summable majorant, and a locally uniformly convergent series of holomorphic functions is holomorphic (`Complex.differentiableOn_tsum_of_summable_norm`).
2. The key identity: with `c = M₀₁w + M₀₀`, `e = M₁₁w + M₁₀`, `s = |c|²`, `L_M c̄ = s z + e c̄` and `Im(e c̄) = det M · Im w`, so `|L_M|² s = (s Re z + A)² + (s Im z + det M Im w)²`. Since `det M > 0`, `c ≠ 0`, and the identity gives `|L_M| ≥ |c| Im z`.
3. On the strip `|Re z| ≤ ½`, `Im z ≥ 1`: `A² ≤ 2(s Re z + A)² + s²/2`, `s² ≤ (s + B)² ≤ (s Im z + B)²`, so `|L_M(i, w)|² ≤ 4|L_M(z, w)|²`.
4. Decay: `K` is 1-periodic (`T^m`, denominator 1), so move `z` into the strip. Each term tends to `0` (step 2) and is bounded by `2^κ|L_M(i, w)|^{−κ}`, summable (step 3); Tannery's theorem gives `K → 0`. Slash invariance is `heckeKernel_smul_left` through `slash_action_eq'_iff`; at the other cusps `OnePoint.isZeroAt_iff_forall_SL2Z` reduces to `∞`.
5. Weight 12: `K(·, w) = c(w)Δ`; symmetry gives `c(w)Δ(i) = c(i)Δ(w)`, and `Δ(i) ≠ 0`. Weight 10: each term of `hasSum_heat_kernel` is `a_x Δ(z)Δ(w)`; at `z = w = i` the factor is nonzero, so `(a_x)` is summable and the sum is `(Σ a_x)Δ(z)Δ(w)` by uniqueness of limits.

**S6 and S3a (`SiegelEisenstein/LagrangianSymSq.lean`, `SiegelEisenstein/LagrangianUnfold.lean`).**
1. Even part of a Hecke recursion: from `c_{r+2} = ac_{r+1} − qc_r` three times, `c_{r+4} = (a² − 2q)c_{r+2} − q²c_r`; so `(1 − (a² − 2q)X + q²X²) Σ c_{2e}X^e = 1 + qX`, checking the coefficients 0, 1 by hand.
2. `n ↦ a(n²)` is multiplicative (`m², n²` coprime). At `p` its Bell series is the even part above; the corpus's `bellSeries_symSq` gives `bellSeries(symSq)·(1 − (a² − 2q)X + q²X²)(1 − qX) = 1`, and `ζ(2s − 2k + 2)^{−1}` has Bell series `1 − q²X²`. Multiply out: `bellSeries(sqAF) = bellSeries(symSq)(1 − q²X²)` at every prime, so `sqAF = symSq ∗ ζ₂^{−1}` (`eq_of_bellSeries_eq`). L-series: product formula for absolutely convergent Dirichlet series, `ζ(u)·Σμ(n)n^{−u} = 1`.
3. `primAF = (μ·n^{−k}) ∗ (a(n²)·n^{2−2k})`; its L-series at `s` is `Σμ(n)n^{−s−k} · Σ a(n²)n^{−(s+2k−2)}`, and step 2 at `u = s + 2k − 2`.
4. Unfolding bijection. For `M` primitive of determinant `n ≠ 0`, the second column is `g·(p, q)` with `(p, q)` primitive; for `v = ±(p, q)`, `(γ_v⁻¹)ᵀM` has `(0, 1)` entry `v₁M₀₁ − v₀M₁₁ = 0` and `(0, 0)` entry `±(qM₀₀ − pM₁₀)`, nonzero since `n = g(qM₀₀ − pM₁₀)`; choose the sign. Injectivity: if `γ_vᵀM₁ = γ_uᵀM₂` then `B = γ_vγ_u⁻¹` has `B₁₀M₁,₁₁ = 0`, so `B₁₀ = 0`, `B₀₀ = B₁₁ = ±1`, and positivity of the `(0, 0)` entries forces `+1`; then `γ_v` and `γ_u` share their bottom row, `v = u`.
5. `L_{γᵀM'}(z, w) = (cz + d)·L_{M'}(γz, w)` (`pairM_smul_left`), reindex by the bijection, split the absolutely convergent double sum (`Summable.tsum_prod'`).

**S3b and S4 (`SiegelEisenstein/LagrangianSeed.lean`, `SiegelEisenstein/LagrangianStrip.lean`).**
1. Seeds by residue. A seed `[[a, 0], [b, d]]` has `ad = n`, `a > 0`; write `b = b₀ + at` with `0 ≤ b₀ < a`. A prime dividing `a` divides `b` iff it divides `b₀`, so primitivity depends on `(a, b₀, d)` only (`isPrimMat_shift`). Hence `seedSet n ≃ seedIndex n × ℤ`.
2. Along one line, `az + dw + b₀ + at = a(τ + t)` with `τ = z + (dw + b₀)/a ∈ ℍ` (as `d > 0`), and Lipschitz gives `Σ_t (τ + t)^{−κ} = (−2πi)^κ/(κ − 1)! Σ_m m^{κ−1}e(mτ)`. Split the absolutely convergent sum over `seedIndex × ℤ`.
3. Holomorphy in `z`: the kernel's local majorant (`exists_local_bound`) restricted to seeds. Period one: from the expansion, `e(m(z + n + c)) = e(m(z + c))`.
4. Unfolding for any periodic `G`: the strip and `⋃ γ⁻¹𝒟ᵒ` are both fundamental domains for `Γ∞`; split the union (a.e. disjoint), move each piece to `𝒟ᵒ`, and exchange sum and integral (`integral_tsum`), every step controlled by `∫_strip |G|` through the same two fundamental domains.
5. With `G = H f̄ y^κ`: `f(γz) = j^κ f(z)` and `Im(γz) = y/(j j̄)` give `G(γz) = j^{−κ}H(γz)f̄(z)y^κ`, so `K f̄ y^κ = Σ_{(c,d)} G(γz)`; each coset of `Γ∞\PSL(2, ℤ)` comes from `±(c, d)`, so this is `2Σ_q G(q⁻¹z)`; integrate over `𝒟ᵒ` and use 4.

**S4′ and S5 (`SiegelEisenstein/StripParseval.lean`, `SiegelEisenstein/LagrangianPetersson.lean`).**
1. In coordinates `z = x + iy` on `[0, 1) × (0, ∞)` with `dμ = dx dy/y²`, `(Σ A_m q^m)·conj(Σ B_n q^n)·y^{κ−2} = Σ_{m,n} A_m conj(B_n) e((m − n)x) y^{κ−2} e^{−2π(m+n)y}` (Cauchy product of two absolutely convergent series; `|q| = e^{−2πy}`).
2. Each term: `∫₀¹ e(kx) dx = δ_{k0}` and `∫₀^∞ y^{κ−2}e^{−ry} dy = Γ(κ − 1)r^{1−κ}`, a product integral.
3. Domination: the norm of the `(m, n)` term integrates to `|A_m||B_n|Γ(κ − 1)(2π(m + n))^{1−κ} ≤ Γ(κ − 1)|A_m|·|B_n|n^{1−κ}` (`B₀ = 0`), summable if `Σ|A_m| < ∞` and `Σ|B_n|n^{1−κ} < ∞`; the latter is Hecke's `a_n = O(n^{κ/2})` with `κ > 4`. This gives both `∫_strip |Φ| < ∞` and the exchange of sum and integral.
4. The seed is one `q`-series: `H(z, w) = Σ_m c_m(w) e(mz)`, `c_m(w) = (−2πi)^κ/(κ − 1)! m^{κ−1} Σ_{(a,b₀)} a^{−κ} e(m(dw + b₀)/a)`, finitely many `(a, b₀)` and `|e((dw + b₀)/a)| < 1`, so `Σ|c_m(w)| < ∞`.
5. With S4: `∫_𝒟ᵒ K f̄ y^κ = 2 Σ_m c_m(w) conj(a_m) Γ(κ − 1)/(4πm)^{κ−1}`. At `n = 1`, `c_m(w) = (−2πi)^κ/(κ − 1)! m^{κ−1} e(mw)`, and the powers of `m` cancel: the reproducing property with `C_κ = 2(−2πi)^κΓ(κ − 1)/((κ − 1)!(4π)^{κ−1}) = (−1)^{κ/2}π/(2^{κ−3}(κ − 1))`.

**S5b and the spectral expansion (`SiegelEisenstein/PeterssonHecke.lean`, `SiegelEisenstein/HeckeSpectral.lean`, `SiegelEisenstein/HeckeKernelTwelve.lean`).**
1. In S5's series, `m^{κ−1}` from the seed coefficient cancels `(4πm)^{1−κ}`, leaving `C_κ Σ_{(a,b₀)} a^{−κ} Σ_m conj(a_m) e(m(dw + b₀)/a) = C_κ Σ_{(a,b₀)} a^{−κ} f^ρ((dw + b₀)/a)`, `f^ρ = Σ conj(a_m)qᵐ`.
2. TauCeti's `T_n = Σ_{reps} f∣[k](a' b; 0 d')`; Mathlib's slash by an upper-triangular rational matrix is `(a'd')^{k−1}d'^{−k} f((a'τ + b)/d')`. Relabelling `(a', d') = (d, a)`: `T_n H(w) = n^{k−1} Σ_{a∣n} Σ_{b<a} a^{−k}H((dw + b)/a)`, the sum over all lower Hermite matrices `(a 0; b d)` of determinant `n`.
3. Content fibration: `(a, b, d)` with `gcd = g` is `g·(a', b', d')` with `(a', b', d')` primitive of determinant `n/g²`; `g² ∣ x²` gives `g ∣ x`; the summand scales by `g^{−κ}` (`(gdw + gb)/(ga) = (dw + b)/a`). So `x^κ Ψ(x²) = Σ_{e∣x} e^κ Φ(e²)` (full `Ψ`, primitive `Φ`), and Möbius inversion gives `Φ(x²) = Σ_{ge=x} μ(g)g^{−κ}Ψ(e²)`, `Ψ(e²) = (e²)^{1−κ}T_{e²}f^ρ(w)`.
4. For an eigenform with real coefficients, `f^ρ = f` and `T_{e²}f = a(e²)f`; the bracket is S6's `primAF F x = ((μ·n^{−κ}) ∗ (a(n²)n^{2−2κ}))(x)`.
5. Spectral expansion: `K_{κ,x²}(·, w)` is a cusp form; expand in the newform basis, pair with each `F` (orthogonality from self-adjointness of `T_p`, corpus `TwoForms.lean`): the coefficient of `F` is `C_κ primAF F |x| F(w)/⟨F, F⟩`.
6. Plücker coefficient: `Σ_{x∈ℤ} (k + 1)(2k − 1)x² K_{k+2,x²}` is even in `x`, so `= 2Σ_{n≥1}`; exchange the finite `F`-sum and the `n`-sum (each `Σ n² primAF(n)` converges: `L(primAF, s)` on `Re s > 2 − κ`); `Σ n² primAF(n) = L(primAF, −2)`, and S6 at `s = −2` gives `L(primAF, −2)ζ(k)ζ(2k − 2) = L(Sym² F, 2k)`.
7. Weight 12: `S₁₂ = ℂΔ`, `τ(n)` real, `T_nΔ = τ(n)Δ` (corpus `RamanujanTau`), `C₁₂ = π/(2⁹·11)`; `⟨Δ, Δ⟩ = (225/2048)Λ(Δ, 2)Λ(Δ, 3) ≠ 0` (corpus `SturmZagier`, `Positivity`) fixes the constants of `heckeKernel_twelve` and `heat_weight_ten`.

**Not proved here.** The cycle class map joining the curve-level and class-level Frobenius (étale cohomology; surveyed 29 Nov 2026, not feasible on today's libraries); `ψ` as Mathlib's idelic Hecke character; in higher genus, the sharp abscissa `(m + 1)/2`, the `τ⁰` non-split part (`L(Sym² F, 2k + 2)`), the Eisenstein (split) part and the Siegel-modular reading as Garrett's pullback (degree-two Siegel Eisenstein series as objects), and continuation.

### Square frame count, 2 Dec 2026 (`Hub/FrameCount.lean`)
1. `(a, b, c, d) ↦ (x, y, u, v) = (a − d, b + c, a + d, b − c)`. Then `u² + v² − x² − y² = 4(ad − bc) = 4`, and `x + u = 2a`, `y + v = 2b` are even. Inverse: `a = (u + x)/2`, `b = (y + v)/2`, `c = (y − v)/2`, `d = (u − x)/2`. With `x = 2k − u`, `y = 2m − v`, the determinant is `k(u − k) − m(m − v) = (u² + v² − x² − y²)/4 = 1` (`framesEquiv`).
2. Parity bookkeeping (`parities`): `x² ≡ x mod 2` modulo 4, so the residues of `x² + y² = n` and `u² + v² = n + 4` mod 4 fix how many of `x, y` and of `u, v` are odd. For even `n` the parities match by themselves (`matched_eq_prod_of_even`). For `n ≡ 1 (mod 4)` exactly one of each pair is odd, so swapping `u ↔ v` exchanges matched and unmatched pairs (`prodEquivSum`). `n ≡ 3` has no representation.
3. Counts: `Nat.card_prod`, `Nat.card_sum` (finite: `twoSq n ⊆ [−n, n]²` via `Int.le_self_sq`); Jacobi `r₂(N) = 4 Σ_{d∣N} χ₋₄(d)` (`TauTrack.LatticeCounts.Lattice.card_two_squares`) through `finsum_one` and `Nat.cast_finsum_mem`.
4. `SL₂(ℤ)` form: `framesSLEquiv` by `Matrix.det_fin_two`, `!![a, b; c, d]`; `card_framesSL`.
5. Lattice moments (`latticeMoment_eq_zero`): `(u, v) ↦ (v, −u)` is a bijection of `{u² + v² = N}` with `u + vi = i·(v − ui)`, so `S = i^k S`; `i^k ≠ 1` when `4 ∤ k` (reduce `k mod 4`).
6. Weighted even-energy sum (`frame_moment_even`): transport along `frameMap` (`finsum_mem_eq_of_bijOn`, bijectivity from `framesEquiv`), `matched = twoSq n ×ˢ twoSq (n + 4)`, then `Finset.sum_product` and `Finset.sum_const`.
7. Weighted `n ≡ 1 (4)` sum (`frame_moment_one_mod_four`): `swapFirst ((x, y), w) = ((y, x), w)` maps the matched set bijectively onto `product \ matched` (`swapFirst_bijOn`); split `product = matched ∪ (product \ matched)` (`Set.union_sdiff_cancel`, `finsum_mem_union`), and the swap leaves the weight `(u + vi)^k` alone.
8. Cayley package (`Hub/CayleyFrame.lean`): the norm identities are `linear_combination 4 * det`. Products use `Matrix.mul_apply`, `Fin.sum_univ_two`, then `ext <;> simp <;> ring`; inverses use `adjugate_fin_two`. For surjectivity, solve `A − B̄ = 2z` for `γ = !![B.re + z.re, z.im − B.im; −z.im, z.re]`; the determinant is `4·det = N(A) − N(B) = 4`, cancelled by `mul_left_cancel₀`.
9. `cosh_dist_I_smul`: `γ i = ((ac + bd) + i)/(c² + d²)` (`coe_specialLinearGroup_apply`, then `div_eq_iff` and componentwise `linear_combination`). Then Mathlib's `cosh_dist`, `Complex.sq_norm`, `normSq_apply`, `field_simp`. The residual is `(D − 1)(2(c² + d²) − D − 1)` with `D = ad − bc`.
10. Hexagonal Cayley (`Hub/HexCayley.lean`): as item 8, in `ℤ[√−3]` (`Zsqrtd (-3)`, `Zsqrtd.sqrtd`), norm difference `linear_combination 12 * det`. Surjectivity: `3c = Re(Ã + B̃)`, then `a`, `b` from two parity facts, `d = Im Ã − a`, determinant by `mul_left_cancel₀` from `12·det = 12`. `cosh_dist_smul_self`: `ModularGroup.im_smul_eq_div_normSq`, `z − (az + b)/(cz + d) = (cz² + (d − a)z − b)/(cz + d)`, `Complex.normSq_div`, `field_simp`.
11. Hexagonal count (`Hub/HexFrameCount.lean`): `hexFrames_bijOn` with inverse `c = (U + X)/3`, `a = (V + Y − c)/2`, `d = V − a`, `b = (X + a − c − d)/2`; parities from `hex_parity` (`X² + 3Y² ≡ 0 mod 4 ⇒ X ≡ Y mod 2`, via `sq_emod_four`); residues mod `3` from `sq_emod_three` (`Int.mul_emod`). For `n ≡ 1 (3)`, `negFirst` swaps matched and unmatched (case split on `x, u mod 3`; plain `omega` gave up here). Moments: `rotRho (U, V) = ((−U − 3V)/2, (U − V)/2)`, with `emb ∘ rotRho = ρ·emb` by `linear_combination (−V/2)·(s² = −3)`, `ρ³ = 1` by `linear_combination ((s − 3)/8)·(s² = −3)`, and `ρ^k ≠ 1` from real parts.
12. Weight-one Liouville half (`Hub/HexSublattice.lean`): split `hexSq N` into the four classes `cls N a b` (parities of `x = (U + V)/2` and `y = V`); `rotRho` maps class `(1,0) → (0,1) → (1,1)` (`rotRho_cls`: `x' = −y`, `y' = x − y`), so three classes have equal size; `(U, V) = (2x, 2y)` identifies classes `(0,0) ∪ (1,0)` with `x² + 3y² = N`, and class `(0,0)` with `hexSq (N/4)` (empty unless `4 ∣ N`). `Set.ncard_union_eq` four times; `InjOn.ncard_image`.
13. Liouville's formula (`Hub/LiouvilleTwelve.lean`, `Hub/LiouvilleSigma.lean`): `ℤ[ρ] = ℤ²` with `Nm(x, y) = x² − xy + y²`; class `cl(x, y) = (x mod 2, y mod 2)`; `rot(x, y) = (−y, x − y)` (multiplication by `ρ`) cycles the non-zero classes, so `F(c₁, c₂)` (pairs by class) depends only on which `cᵢ` vanish (`Finset.card_nbij'`). Then `#T = F₀₀ + 3s₁ + 3s₂ + 9t` (fiberwise sum over the 16 classes), `#Q = F₀₀ + s₁ + s₂ + t` (`ℤ[√−3]² ↔ y₁, y₂` even, bijection `(p, k) ↦ (p + k, 2k)`), the diagonal `z₁ ≡ z₂` has `F₀₀ + 3t` and is `T(n/2)` under `(u, v) ↦ (u + v, u − v)` (`Nm(u+v) + Nm(u−v) = 2Nm u + 2Nm v`), `F₀₀ = #T(n/4)`; linear elimination. Divisor sums: `Tf m` as a `biUnion` over the antidiagonal of products of norm shells (`card_Tf_eq_sum`), shells = coefficients of `Θ_hex` via `(x, y) ↦ (2x − y, y)` onto `hexSq`, then `thetaHex_sq`, `coeff_mul`, `coeff_expand`, `coeff_sigmaS`; `sig_comp` (`Nat.dvd_div_iff_mul_dvd`) for `σ((n/d)/e) = σ(n/de)`.
14. Every genus (`Hub/SiegelCayley.lean`): `mk X Y = X + iY` as `Matrix.of fun i j => ⟨X i j, Y i j⟩`; `mk_mul` entrywise via `reHom`/`imHom` (`map_sum`) and `Zsqrtd.re_mul`/`im_mul`; `mk_conjTranspose : (mk X Y)ᴴ = mk Xᵀ (−Yᵀ)`. Each Cayley identity becomes two integer-matrix identities (`mk_inj`), proved by `noncomm_ring` after `transpose_add/sub/neg`. Relations ⟺ symplectic: real parts give `2(X + Xᵀ) = 4`, `2(Xᵀ − X) = 0` with `X = ADᵀ − BCᵀ`, imaginary parts give `2U ∓ 2V = 0`; cancel entrywise (`four_eq_diagonal`, `omega`). Mathlib's `fromBlocks_mem_iff` is the `MᵀJM` form, so apply it to `Mᵀ` (`transpose_mem_iff`, `fromBlocks_transpose`). Surjectivity: `A = (Re P + Re Q)/2`, `D = (Re P − Re Q)/2`, `B = (Im P − Im Q)/2`, `C = (−Im P − Im Q)/2`, entrywise `omega` from the parities. Energy: `trace(ADᵀ − BCᵀ) = trace 1 = card n`, then `Σᵢⱼ((A − D)² + (B + C)²) = Σ(A² + B² + C² + D²) − 2Σ(AD − BC)` by `ring` under `Finset.sum_congr`.
15. Link-ups (`Hub/SiegelLinks.lean`, `SiegelS62Bridge.lean`, `SiegelStabiliser.lean`, `HexSiegel.lean`, `LiouvilleZeta12.lean`): multiplier `m` by `fromBlocks_multiply` + `fromBlocks_inj` and the entrywise cancel with `4m`; Gram: real part `(A − D)(A − D)ᵀ + (B + C)(B + C)ᵀ − (S₁₁ + S₂₂ − 2) = −(X − 1) − (Xᵀ − 1)` by `noncomm_ring` (write `2` as `1 + 1`); `S(JSJᵀ) = M(MᵀJM)MᵀJᵀ = MJMᵀJᵀ = JJᵀ = 1` from `mem_iff`, `mem_iff'`, `J_transpose`, `J_squared`; stabiliser: `Q̃ = 0 ⟺ D = A, C = −B`, then `ADᵀ − BCᵀ = AAᵀ + BBᵀ`; invariance: `Q̃(Mk) = Q̃·Ū` by `mk_mul` + `noncomm_ring`, `ŪŪᴴ = 1` from `UUᴴ = 1`; 32: entries of a unitary Gaussian `2 × 2` matrix have `re² + im² ≤ 1` (`nlinarith`, `interval_cases`) so lie in `{0, ±1, ±i}`, `decide` counts 32 of the `5⁴` index matrices, `Set.ncard_congr` to `Sp(4, ℤ)` via `stabiliser_iff`; S62 bridge: `pl2_entries`, `det_fin_two`, `j_coupled'` at `z = w = i`, `τ = 0`; hexagonal: same `mk` scheme over `ℤ√(−3)` (`re_mul` carries `−3`), the four parts `6(X + Xᵀ)`, `4U − 4V − 2X + 2Xᵀ`, `6(X − Xᵀ) + 6V`, `−4U + 2(X − Xᵀ) − 2V` (found with sympy noncommutative symbols), entrywise `omega` gives `V = 0`, `U = 0`, `X = 1`; `ℤ[ζ₁₂]`: `(1 + i)(u, v) = (u − v, u + v)`, range = `cl z₁ = cl z₂` by halving with `omega`.
16. Genus-2 count (`Hub/SiegelCount.lean`): `Mᵀ ∈ Sp` via `SymplecticGroup.transpose_mem` + `fromBlocks_transpose`; `Pt Aᵀ Cᵀ Bᵀ Dᵀ = P̃ᴴ`, `Qt Aᵀ Cᵀ Bᵀ Dᵀ = Q̃ᵀ` give the transposed relations from `cayley_relations_iff`. `𝒱𝒱ᴴ = P̃(Q̃ᵀQ̄̃)P̃ᴴ = P̃(P̃ᴴP̃ − 4)P̃ᴴ = (P̃P̃ᴴ)² − 4P̃P̃ᴴ` with `P̃P̃ᴴ = E + 4` (`noncomm_ring`); `E𝒱 = Q̃(Q̃ᴴP̃)Q̃ᵀ` with `Q̃ᴴP̃ = P̃ᵀQ̄̃` (conjTranspose of the second transposed relation). Gram: `P_mul`/`Q_mul` with `M' = Mᵀ`, cancel `2 •` by `smul_right_injective`. Fibres: `MMᵀ = γγᵀ` ⟹ `k = γ⁻¹M` has `kkᵀ = 1`; orthogonal + symplectic ⟹ `kJ = Jk` (`mul_eq_one_comm`), and `fromBlocks_inj` on `kJ = Jk` gives `B = −C`, `A = D`, i.e. `Q̃(k) = 0`; converse through `energy_Vt_eq_iff` against the identity. Count: `Set.ncard_image_of_injective` of left multiplication by `γ` on `ncard_stabiliser_two`.
    Parity (`Vt_sub_energy`): `Z − Z̄ = 2•mk 0 (Im Z)` entrywise (`Zsqrtd.ext`, simp, ring), then `Vt_sub_conj_energy` minus it. Halving (`Vt_halve`): `𝒱 = 2•(E' + X)` from parity; `(2•V)(2•V)ᴴ = 2•2•VVᴴ` (`conjTranspose_smul`, `smul_mul_smul_comm`, `smul_smul`, norm_num for `star 2`), `(2•E')(2•E' + 4) = 2•2•E'(E' + 2)` with `4 = 2•2`, cancel `2•` twice by `smul_right_injective`.
    Criterion (`parity_criterion_two`): `set` E, V, W; entries `V i j = E i j + 2 W i j` from `Vt_sub_energy` (`linear_combination`); `V 0 1 = V 1 0` from `Vt_transpose`; `star (E 0 1) = E 1 0`, `star (E 1 1) = E 1 1` from `energy_isHermitian`; the `(0,1)` entry of `energy_mul_Vt` (rewrite only the outer `Matrix.mul_apply` so `E` stays folded), substitute, `linear_combination hc`.
    Parity class (`parity_class_relations`, every genus): `V = E + 2•W`; `Eᵀ = E.map star` from `hE` via `map_star_conjTranspose`; `E.map star = E − 2•JE` (`sub_map_star`); transpose `hV` and cancel `2•` (`two_smul_cancel`) for `Wᵀ = W + JE`; expand `hc` (`mul_add`, `add_mul`, `mul_smul_comm`, `smul_mul_assoc`) and cancel `2•` for `EW = W(E − 2•JE) − E·JE`.
    Mod 4 (`norm_mod_four`): `Wᴴ = (Wᵀ).map star = W − 2•JW − JE` (`Matrix.map_add`, `mk_map_star` for `JE.map star = −JE`); `(E + 2•W)ᴴ = E + 2•Wᴴ`; then `LHS − RHS = 2•(EW − (W(E − 2•JE) − E·JE))` by `simp only [ofNat_smul_eq_nsmul GaussianInt]; noncomm_ring`, and the bracket is 0.

17. Frame blocks, every genus (`Hub/FrameBlocks.lean`, `Hub/UnitaryCount.lean`). Intertwining: `A^kX = XB^k` by induction, then `Polynomial.induction_on'` with `aeval_monomial` and `Algebra.algebraMap_eq_smul_one`. Sylvester: `aeval_self_charpoly` gives `X·χ_A(B) = 0`; `X·(det C • 1) = X·(C·adj C)` (`mul_adjugate`) gives `det C • X = 0`; `smul_eq_zero` over a domain. Block frames: `simp only` with `fromBlocks_transpose`, `fromBlocks_multiply`, `fromBlocks_conjTranspose`, `fromBlocks_inj`, `fromBlocks_four` (`4` as `diagonal`, `fromBlocks_diagonal`), `exists_two_smul_fromBlocks` (take `toBlocks₁₁`, `toBlocks₂₂` of `W`), then `tauto`. Off-diagonal: rewrite `V` by `fromBlocks_toBlocks`; the `(1,2)` entry of `E𝒱 = 𝒱Ē` is `E_aX = XĒ_b`, Sylvester kills `X`, and `𝒱ᵀ = 𝒱` gives the `(2,1)` block as `Xᵀ`. Count: image of the product under `(Va, Vb) ↦ fromBlocks Va 0 0 Vb`, injective by `fromBlocks_inj`; `Set.ncard_image_of_injective`, `Set.ncard_prod`. Scalar block: `det p(c·1) = p(c)^g` by `aeval_algebraMap_apply_eq_algebraMap_eval`, `det_smul`. Parity orbit: `two_smul_cancel`, then `match_scalars` with `i² = −1` (`decide`) and `module`. Unitary count: row `i` of `UUᴴ = 1` gives `Σ_j N(U_ij) = 1` (`Zsqrtd.norm_eq_mul_conj`, `exact_mod_cast`); nonnegative integers with sum 1 (`Finset.add_sum_erase`, `sum_eq_zero_iff_of_nonneg`); `N = 0` ⟹ entry `0` (`GaussianInt.norm_eq_zero`); norm-one entries are `±1, ±i` (from `norm_le_one_of_add`). Rows of `Uᴴ` (unitary by `mul_eq_one_comm`) make `σ` injective, so `Equiv.ofBijective` with `Finite.injective_iff_bijective`. The set is the range of the injective map `(σ, u) ↦ monomialU σ u` on `Perm g × (g → Fin 4)`: `Set.ncard_range_of_injective`, `Fintype.card_perm`, `Fintype.card_fun`. Stabiliser and fibre as in item 16, with `ncard_unitary`. Split: `Nat.add_choose_mul_factorial_mul_factorial`, `Nat.choose_symm_add`. Block embedding: `mem_symplecticGroup_iff` on block-diagonal `A, B, C, D` reduces by `fromBlocks_multiply` and `← fromBlocks_one` to the two blocks; `Pt`, `Qt` through `mk_fromBlocks_diag` (entrywise `rfl`).
18. Tamagawa dictionary entries (`Hub/UnitaryMonomial.lean`, `Hub/TamagawaDictionary.lean`, `Hub/TateRule11.lean`, 3 Dec 2026). Unitary count over any `R` with `zz̄ ∈ ℕ`, `zz̄ = 0 ⟹ z = 0`, char 0: as item 17 with `Nat.card (NormOne R)` in place of `4` (`ncard_range_of_injective`, `Nat.card_prod`, `Nat.card_perm`, `Nat.card_fun`). `ℤ`: `star = id`, norm-one `±1` (`Int.mul_self_eq_one`). `ℤ[ρ]`: `StarSubalgebra ℤ ℂ` with carrier `{a + bω}` (closed under `*` by `ω² = −1 − ω`, under `star` by `ω̄ = −1 − ω`); `eisPair` bijective by `re`, `im`; `N(a + bω) = a² − ab + b²`, so norm one is six pairs (`interval_cases` on `|a|, |b| ≤ 1`). `S₂ = 0`: Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`, `rank_zero_iff_forall_zero`. `φ`'s Bell factor: coefficientwise, `k = 0, 1` by `Nat.totient_prime`, `k + 2` by `Nat.totient_prime_pow_succ` and `ring`; beside it the corpus's `bellSeries_tauAF`. `qParam`: `Complex.exp_eq_exp_iff_exists_int` for the kernel, `Complex.exp_log` for surjectivity, `‖exp w‖ = exp(re w)` and `Real.exp_lt_exp` for the disc. Tate's rule for 11a1: `j = c₄³/Δ` by `simp` with `map_Δ`, `map_c₄` and the TauCeti values, then `padicValRat.div`, `.pow`, `.neg`, `.self`; `c₁₁ = 5` is the corpus's `tamagawaNumberAt_curve11a2_primeEleven`.
19. Glued energies (`Hub/GluedFrames.lean`, 3 Dec 2026). `map_star_mulVec`: entrywise, `star_sum`, `star_mul'`. Eigenline: `mulVec_mulVec`, `E𝒱 = 𝒱Ē`, then `M̄ū = conj(Mu)`, `star_smul`. Norm: `𝒱ᴴ = 𝒱̄` from `𝒱ᵀ = 𝒱` (`conjTranspose`), so `𝒱ᴴu = ᾱū`; both sides of `𝒱𝒱ᴴu = E(E + 4)u` are scalars times `u` (`ofNat_mulVec` for the `4`), then `sub_smul` and `smul_eq_zero` over a domain. Complement: `dotProduct_mulVec`, `← mulVec_transpose`, `𝒱ᵀ = 𝒱`. Glue: with `uᴴx = 1`, the vector `c x − u` is in `u^⊥`, so `U(cx − u) = ζ₂(cx − u)`; rearranged (`linear_combination (norm := module)`), `(ζ₁ − ζ₂)u = c(Ux − ζ₂x)`, and pairing with `y` (`y·u = 1`) gives `c ∣ ζ₁ − ζ₂`. Units: `ζζ̄ = 1` gives `re² + im² = 1` (`Zsqrtd.re_mul`, `re_star`), so coordinates in `[−1, 1]`; `Zsqrtd.intCast_dvd` splits `c ∣ ζ₁ − ζ₂` into coordinates, `Int.eq_zero_of_abs_lt_dvd` with `c ≥ 3`. `1 + i`: a unit has a zero coordinate, so one coordinate of `1 + i − rζ` is `1`, and `Int.le_of_dvd`.
20. The full count (`Hub/EnergyCount.lean`, `Hub/BlockRealise.lean`, 3 Dec 2026). Finiteness: `trace_energy`, each block square `≤` the sum of the four (`linarith`), and `Finset.single_le_sum` twice; then the box `Set.Finite.pi` of `Set.finite_Icc`. Frames: `(𝒱𝒱ᴴ)_{ii} = Σ_j 𝒱_{ij}·conj 𝒱_{ij}` with real part `re² + im²` (`Zsqrtd.re_mul`, `re_star`, `im_star`), and the box of Gaussian integers as the image of `Icc × Icc`; `Int.le_self_sq` for `|x| ≤ x²`. Count: `Finset.card_eq_sum_card_image` over `VtM`, the image `= realFrames`, each fibre by `ncard_fibre`. Eichler's step: `gram_side` (rewrite `M` by `fromBlocks_toBlocks`, `Pt_gram`, `Qt_gram`; the real and imaginary parts of the `(x, y)` entries give four linear equations, `omega`). `col_split`: `c` = row `j` of `N`, split by the side of the row into `c_a`, `c_b`; `x_a = c_a M`, `x_b = c_b M`; `x_a·x_b = c_a·(MMᵀ)c_b = 0` by support; `x_a·x_a + x_b·x_b = e_j·e_j = 1` (`dotProduct_single`), so one of them is `0` (`dotProduct_self_eq_zero`), and `M x = (MMᵀ)c` (`mulVec_mulVec`) vanishes on the other side. `card_le_of_split`: the submatrix `R = M[p, q]` has `R·N[q, p] = 1` (sum over `q` and `¬q`, `Fintype.sum_subtype_add_sum_subtype`), so `rank_one ≤ rank_mul_le_left ≤ rank_le_card_width`. Pairs: entry `(j, j′)` of `MᵀJM = J` (`SymplecticGroup.mem_iff'`) is a double sum whose terms vanish by the side of `k` and `J_{kl} ≠ 0 ⟹ side k = side l`. Sizes: `card_subtype_sum_elim` (`Fintype.sum_sum_type`), `Fintype.card_subtype_compl`, `omega`. Permutation: `e = (equivOfCardEq ⊕ equivOfCardEq).trans (Equiv.sumCompl _)`, `M' = M.submatrix id (Sum.map e e)`; `J.submatrix σ σ = J` (`fromBlocks_submatrix_sumMap`, `submatrix_one_equiv`), `submatrix_mul` with `σ` bijective, `submatrix_id_id`. Blocks: 16 entry cases (`rfl` or the zero entries). `mem_symplecticGroup_blocks_iff` as `mem_symplecticGroup_blocks` with `tauto` both ways. Binomial: `Nat.choose_symm_add`, `← Nat.add_choose_mul_factorial_mul_factorial`, `pow_add`, `ring`.
21. The Gaussian `E₈` (`Hub/GaussianE8.lean`, 3 Dec 2026). Even form: cast `x·Sx` to `ZMod 2`, write the double sum over `univ ×ˢ univ` (`Finset.sum_product'`), and apply `Finset.sum_involution` with `(k, l) ↦ (l, k)`. Swapped terms add to `2·(…) = 0` (`linear_combination … * (2 = 0)`, symmetry entrywise from `Sᵀ = S`). Fixed points are diagonal terms, `0` since `S_kk = 2r`. Then `ZMod.intCast_zmod_eq_zero_iff_dvd`. Gram diagonal: `Pt_gram`, `Qt_gram` at entry `(k, k)`, real parts, `simp [Pt, Qt, mk, ofNat_apply]`; `M·Mᵀ` rewritten by `gram_fromBlocks` under `conv_lhs` only (a plain `rw [← fromBlocks_toBlocks M]` also rewrites `energyM M`). Obstruction: `omega` with `Int.ModEq` unfolded makes each `S_kk` even; `x = N⁻ᵀe` from the group inverse (`inv_mul_cancel`), `Mᵀx = e` (`mulVec_mulVec`, `transpose_mul`), `x·Sx = e·e = 1` (`dotProduct_mulVec`, `mulVec_transpose`), `Int.not_even_one`. `frameGram_energyM_VtM`: four entry equations (re/im of `P̃`, `Q̃`), `by_cases i = j`, `omega` through `/ 2` (write the identity as `if i = j then 1 else 0`; `(1 : Matrix) i j` was not reduced by `simp`). Example: `Matrix.ext` and `fin_cases` on `Fin 2 ⊕ Fin 2`, then `decide` on Gaussian integers (stop `ext` at entries, or it splits `re`/`im`). `E₈`: `B`, `B⁻¹` found by exact root enumeration (box from `S⁻¹ = −JSJ`), simple roots for a generic functional, arms of the Dynkin diagram matched to Bourbaki's labelling; `by decide` on the `8 × 8` products after `reindex` by `finSumFinEquiv`. Every genus: `isFrame_fromBlocks_iff` with the zero frame, `mem_realFrames_of_fromBlocks`.
22. The complex structure of a frame (`Hub/FrameComplex.lean`, 3 Dec 2026).
    - `K = J·S` for symmetric symplectic `S`. Start from `SJS = J` (`SymplecticGroup.mem_iff` with
      `Sᵀ = S`). Then `K² = J(SJS) = J² = −1` (`J_squared`). For `KᵀSK`: `(JS)ᵀ = S(−J)`
      (`J_transpose`), and `−(SJS)JS = −J²S = S`. Membership: `JSJ·S(−J) = −J(SJS)J = −J³ = J`. Each
      step is `simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]` and then a `rw`.
    - `frameGram_inj`: the four block entries at `(i, j)` (`congrFun` twice, `fromBlocks_apply₁₁`…), and
      the parity entries (`Zsqrtd.re_sub`, `im_sub`, `re_mul`, `im_mul`, `re_ofNat`, `im_ofNat`, then
      `norm_num`). `omega` goes through `/ 2`, and `Zsqrtd.ext` closes.
    - `mem_realFrames_iff_conj`.
      - Forwards: `P = Mᵀ` (`transpose_mem`), with `Mᵀ(J(MMᵀ)) = (MᵀJM)Mᵀ` and
        `SymplecticGroup.mem_iff'`.
      - Backwards: multiply by `1 = −(JPᵀJP)` (`inv_left_mul_aux`), reassociate, use `PK = JP`, then
        `J² = −1`, to get `JS = J(PᵀP)`. Left-multiply by `−J` to get `S = PᵀP`.
        `frameGram_energyM_VtM` for `Pᵀ` (`transpose_transpose`), then `frameGram_inj` with the parity
        of `IsFrame` and of the realised frame (`realFrames_subset`).
    - `e8Gauss`: `C·K·B` computed in Python with the `B`, `C = B⁻¹` of `frameGram_e8Frame`. The three
      `8 × 8` identities are by `decide`.
23. `J/f₄² = 35/81` at Varley's fourfold (by hand and exact script, CS-FRAMES §11.17, 3 Dec 2026).
    - `θ⁸` is constant on the orbits of the automorphism group. Every automorphism fixes `Z`, and
      `det(CZ + D)⁴ = 1`.
    - Poisson summation in `d = p − p′` gives
      `|θ[a, b]|² = (2^g det Y)^{−1/2} Σ (−1)^{u·v + a·v + b·u} e^{−(π/2)S[λ]}`.
    - `E₈/2E₈` splits as `1 + 120 + 135` classes; three equations in `T₀`, `T_R`, `T_F` from `E₄` at
      `2i`, `i/2`, `(1+i)/2`.
    - `|θ|² = (E₄(i)/2)(1 + A/24)` with `A = 8, 40, −24`.
    - Riemann's relation at the orbit of 6: `16 = s₆ + s·s₁₂₀`, `|s₆| ≤ 6`, so `s` is real.
    - Then the arithmetic of §11.16(d).
24. Frames at `ρ` (`Hub/HexFrames.lean`, CS-FRAMES §11.18, 3 Dec 2026).
    - `IsHexFrame.conj`: `(MGMᵀ)J(MGMᵀ) = MG(MᵀJM)GMᵀ` (`SymplecticGroup.mem_iff'`), then
      `MJMᵀ = J` (`mem_iff`). Parity: `MGMᵀ − J = M(G − J)Mᵀ`.
    - Base point: `fromBlocks_multiply`, then `congr 1 <;> simp <;> norm_num`. Parity by `fromBlocks_add`
      and `fromBlocks_neg`.
    - Norm-2 vector: `y = JMJe` has `Mᵀy = −e` (`mulVec_mulVec`, `J_squared`). Then
      `y·(MG₀Mᵀ)y = (Mᵀy)·G₀(Mᵀy)` by `← mulVec_mulVec`, `dotProduct_mulVec` and `← mulVec_transpose`,
      after `generalize` of `y`. The entry `G₀(e, e) = 2` needs a separate `simp [Matrix.ofNat_apply]`.
    - Unimodular obstruction: `J = (HG)J(GH) = H(GJG)H = 3·HJH`. At the entry `(inl i, inr i)` this is
      `−1 = 3·…`, then `omega`. `GH = 1` comes from `mul_eq_one_comm`.
    - `E₈`: an explicit `C⁻¹` (`decide`), then `submatrix_mul_equiv` and `submatrix_one_equiv` through
      `reindex`.
    - `(1, 1, 3, 3)`: `W` is the product of the Coxeter elements `s_α s_β` of four orthogonal `A₂`'s,
      found by root search. The symplectic basis comes from a reduction that splits off `e, f` with
      `A(e, f) = −d`, `d` the least nonzero value. Everything is checked by `decide`.
    - `eisNorm_facts`:
      - `4N = (2a − b)² + 3b²` (`nlinarith`);
      - mod 3 via `ZMod 3` and `decide` on `x + y = 0 → N = 0` and `x + y ≠ 0 → N = 1`, with
        `ZMod.intCast_zmod_eq_zero_iff_dvd` and `ZMod.intCast_eq_intCast_iff'`.
    - `eisNorm_sum_ne_three`: one big `omega` with 12 implications timed out. Finset reasoning instead:
      - if all `3 ∣ N_i`, pick `k` with `N_k ≠ 0` (`Finset.sum_pair`,
        `sum_le_sum_of_subset_of_nonneg`); the other coordinates are 0, and
        `Finset.sum_eq_single` gives `3 ∣ a_k, b_k`, hence `9 ∣ N_k = 3`;
      - otherwise each `N_i ≥ 1` (`Finset.sum_le_sum`).
    - `k12Frame`: `isHexFrame` by `decide` (12 × 12). `three_mul_k12Frame_norm` by `simp [dotProduct,
      mulVec, Fintype.sum_sum_type, Fin.sum_univ_six, …]; ring`; the congruences by `fin_cases` and
      `omega`.
25. `1 : 1/3 : 1/9` at the Coxeter–Todd point (`Hub/K12Theta.lean`, CS-FRAMES §11.19, 4 Dec 2026).
    - `ℤ[ω]` as a `ZLattice` in `ℂ`: basis `1, ω` (`basisOfLinearIndependentOfCardEqFinrank`),
      `‖a + bω‖² = a² − ab + b²` (`norm_sq_eisCoords`), so `thetaSeries eisLattice = eisTheta`.
    - Dual lattice: `⟪x, y⟫ = Re x Re y + Im x Im y`; membership in the dual is two integrality
      conditions, solved by `linear_combination`; the dual is `(2/√3)·(i·ℤ[ω])`, written with
      `ZLattice.comap` along the rotation by `i`. Then Tau Ceti's `thetaSeries_smul`, `thetaSeries_comap`
      and its inversion law give `eisTheta_fricke`.
    - The CM value: apply the Fricke law at `σ₁ = i√3/2` and `σ₂ = −3/2 + i√3/2`; the four point
      identities are `push_cast; field_simp; linear_combination` with coefficients read off from the
      residuals; `eisTheta (τ + 2n) = eisTheta τ` because the norms are integers.
    - Coset sums: `cosetSum c = Σ' p, if redTwo p = c then …`; rotation by `ω` (`rotOmega`, an `Equiv`
      of `ℤ²`) permutes the nonzero classes (`rotF4`, `decide`), so `Equiv.tsum_eq` makes them equal.
      Their sum with the zero class is `eisTheta tauZero` by `tsum_add`/`Finset.sum` over the four
      classes.
    - Hexacode: a systematic `12 × 6` generator over `ZMod 2`, image of `𝔽₂⁶`; the 64 codewords'
      signed enumerators by `decide` on 21 coefficients.
    - Factorisation (`tsum_hexacode_factor`): Tau Ceti's `prod_tsum_of_summable_norm` turns each
      product of six coset sums into one sum over `(ℤ²)⁶`; `Summable.tsum_finsetSum` swaps with the
      code sum; `Fintype.prod_ite_zero` and `Finset.sum_ite_eq` collapse the indicator.
    - Frame map: `decide` on `PᵀMP = 2G`, `RP = PR = 2`, `P ≡ Gen·T`, `R·Gen ≡ 0`, the parity
      certificate and `Pᵀu_S − Swapᵀm = 2v`. Surjectivity onto Construction A: `R x ≡ 0 (mod 2)` by
      `RingHom.map_mulVec`, so `λ = Rx/2` and `Pλ = x` by cancelling `2`.
    - Signs: `Int.negOnePow` throughout; `exp(πiτ₀Q) = (−1)^{charExp − s + 2W}·e^{−πQ/(2√3)}` by
      `linear_combination (2·charExp − 2s + 4W)·I_sq`, then `Int.negOnePow_add`, `negOnePow_two_mul`.
    - The final sums: `Function.Injective.tsum_eq` along `hexMap` (support inside its range), then
      the factorisation and `A² = −3B²` by `linear_combination`.
26. Poisson for `|θ[a, b](Z)|²` in genus `g`, and the Coxeter–Todd theta constants
    (`Hub/ThetaPoisson.lean`, `Hub/K12ThetaConst.lean`, CS-FRAMES §11.19 step 6, 4 Dec 2026).
    - Lattices: `ℤ^g` inside `PiLp 2` as `piLattice (span ℤ {1})` (our `TauTrack.Siegel`), its image
      under `mix R` as `ZLattice.comap` along `mixEquiv`; dual by `dual_comap_continuousLinearEquiv`
      and `dual_piLattice`, covolume by `covolume_comap_continuousLinearEquiv` and unimodularity.
    - Gaussian with phase: `SchwartzMap.smulLeftCLM` of `Complex.exp(2πi⟨y, ·⟩)` (temperate growth)
      applied to Tau Ceti's `SchwartzMap.gaussian`; Fourier transform by Mathlib's
      `fourier_gaussian_innerProductSpace'`; then `SchwartzMap.tsum_eq_tsum_dual_fourier`
      (`tsum_cexp_gauss_phase`).
    - One term of `θ·θ̄` at `(w + k, k)` is the sign `(−1)^{w·b}`, the weight `e^{−(π/2)wᵀYw}`, and a
      Gaussian in `2Rk` with phase `⟨Sᵀ(Xw/2), ·⟩` (`thetaNullTerm_mul_conj`, by completing the
      square; the phases combine into `cexp(πi·m)` with `m` an integer).
    - Assembly: `tsum_mul_tsum_of_summable_norm`, reindex by the `Equiv` `(w, k) ↦ (w + k, k)`,
      `Summable.tsum_prod`, Poisson in `k`, and back to `ℤ^{2g}` by `Equiv.sumArrowEquivProdArrow`.
      Summability over `ℤ^{2g}` from the block-triangular change of variables
      `K = (R, 0; −SᵀX, Sᵀ)` with explicit inverse.
    - `Y = Rᵀ R` for positive definite `Y`: `R = CFC.sqrt Y` (`open scoped MatrixOrder`),
      `det R = √det Y` by `PosSemidef.det_sqrt`.
    - Frames: `poissonForm_eq_fromBlocks` (`fromBlocks_mulVec`, `sumElim_dotProduct_sumElim`) and
      `poissonForm_frame` (three block identities, then `fromBlocks_smul`).
    - Coxeter–Todd: integer certificates by `decide`, cast to `ℝ` with `Matrix.map_mul`,
      `transpose_map`; scalar `√3` bookkeeping by `field_simp` and the `module` tactic. Positivity of
      `Y` from `posSemidef_conjTranspose_mul_self` and `PosSemidef.posDef_iff_isUnit`.
    - Pitfall: `0 < k12Y.det` as a hypothesis or a term-mode goal sends unification into `whnf` of
      the concrete matrix; a generic lemma (`poissonConst_inv_ne_zero`) applied with `have` avoids it.
27. Hurwitz quaternions on `E₈`, the commuting `c`, and the swap on `E₈ ⊕ E₈` (`Hub/E8Hurwitz.lean`,
    script `e8_hurwitz.py`, CS-FRAMES §11.22, 4 Dec 2026; S72 steps B1–B2).
    - `I` is the frame's `e8Gauss`. `J` was found by fixing a `ℤ[I]`-basis of four roots and searching
      their images among the 240 roots (an antilinear isometry sends roots to roots, so the search is
      complete: 144 such `J`, 24 Hurwitz-integral).
    - Certificates by `decide` on `8 × 8` integer matrices: `J² = −1`, `JI = −K`, `Jᵀ C J = C`,
      `2W = 1 + I + J + K`, `Xᵀ C = −C X` for `X = I, J, K`, the `𝒪`-frame and its inverse, and the
      relations for `c`.
    - `QuaternionAlgebra.Basis` over `ℚ` with `i = toQ I` etc., where `toQ = (Int.castRingHom ℚ).mapMatrix`.
      The axioms reduce to the integer certificates through `← map_mul`, `map_neg`, `map_one`.
      `liftHom` gives `e8Quat`, and `e8Quat_apply` unfolds `Basis.lift`.
    - Integrality on Tau Ceti's `hurwitzOrder`: `mem_hurwitzOrder_iff_exists` gives
      `x = ⟨a/2, a/2 + b, a/2 + c, a/2 + d⟩`. The image is `aW + bI + cJ + dK`, by `toQ_e8W` and the
      `module` tactic. The ring map `e8Hurwitz` takes `Classical.choose` and proves each axiom through
      `toQ_injective`; name the membership proof explicitly (`(x * y).2`), or `rw` leaves a side goal.
    - Similitude: `ρ(x)ᵀC = Cρ(x̄)` is linear in `x` (simp the transposes and products, then `module`).
      Then `ρ(x)ᵀCρ(x) = Cρ(x̄x)`, and `x̄x = N(x)` by `QuaternionAlgebra.star_mul_eq_coe` and
      `(star x * x).re = N(x)` by `simp; ring`.
    - The swap: generic in the ring and the block, by `simp [fromBlocks_multiply]`.
28. The Serre point `Θ_L(Z) = θ(Z ⊗ G)` and the Schottky form as two tensor products
    (`Hub/SerrePoint.lean`, 4 Dec 2026; S72 steps B3–B4; STRUCTURES 1.39).
    - Coordinates: `coordEquiv b : ℤ^{n × κ} ≃ Lⁿ`, `v ↦ (Σₖ v(a,k) bₖ)ₐ` (`Equiv.curry`, then
      `b.equivFun.symm` in each slot). Rewrite `siegelTheta` along it (`Equiv.tsum_eq`); the
      characteristic-zero `thetaNullTerm` has the same summand once the exponents agree.
    - Exponent: `tr(cx(G(x)) Z) = vᵀ (Z ⊗ G) v`. Expand both sides to four-fold sums (`sum_inner`,
      `inner_sum`, `real_inner_smul_left/right`, `kroneckerMap_apply`, `Fintype.sum_prod_type`),
      distribute (`Finset.sum_mul`, `Finset.mul_sum`), swap the outer pair and the middle pair of sums
      (`Finset.sum_comm` twice, each followed by `Finset.sum_congr`), and close with `G k l = G l k`
      (`real_inner_comm`). Only the symmetry of `G` is used; the trace pairs `Z b a` with the term the
      quadratic form pairs with `Z a b`.
    - Bases: `orthSumBasis = (b.prod b').map (orthSumEquivProd L M).symm`, Gram matrix by
      `ext (i | i) (j | j) <;> simp [WithLp.prod_inner_apply]`. For Tau Ceti's `ofGramMatrix b G`,
      `gramRealBasis` maps `ofGramMatrix.basis` through `realModelCarrierEquiv`; its Gram matrix is `G` by
      `inner_realModelMap`, `← integralForm_cast`, `integralForm_ofGramMatrix_apply`.
    - Pitfall: stating the `E₈` basis directly as `(ofGramMatrix.basis …).map
      (realModelCarrierEquiv typeE₈RootLattice …)` is type-correct only up to unfolding
      `typeE₈RootLattice`, and `rw`/`simp` then fail ("not type-correct under implicit transparency").
      Prove the generic lemma for `ofGramMatrix b G hG` and instantiate it (`e8RootBasis`).
    - Schottky: `schottky_apply`, then `schottkyForm_eq_orthSum` (S44) and the two instances of the main
      theorem.
29. `J⁽⁴⁾ ≠ 0` by the `D₄` coefficient (`Hub/SchottkyCount.lean`, `Hub/D4Count.lean`, `Hub/RootConfig.lean`,
    `Hub/CheckerboardRoots.lean`, data `Hub/D4Certs.lean`, script `schottky_d4_certs.py`; 4 Dec 2026; S72 step B5).
    - If `J⁽⁴⁾ = 0` then `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺}` (`thetaE8E8_eq`, `siegelTheta_orthSum`), and the coefficients agree:
      `coeff_thetaModularForm` gives `repNumber L T = #{x ∈ L⁴ : G(x) = T}`. Take `T = D₄` (Mathlib's
      `CartanMatrix.D 4`, centre `1`).
    - Real model to lattice: `repNumber_realModel` turns `repNumber (M.realModel hM)` into the count of
      `Config M T` (tuples in `M.carrier` with `M.form` Gram matrix `T`), through `realModelCarrierEquiv` and
      `inner_realModelMap`. `card_config_congr` moves along `typeE₈IsometryD8Plus` from `typeE₈RootLattice` to
      `D₈⁺`.
    - Roots by codes: `RootCoding` (injective, onto the norm-2 vectors). For `D_m⁺` in doubled coordinates
      `ρ₂ = 2x`: integral codes `(i < j, s, t)` and, for `m = 8`, half codes (sign vectors with an even number of
      minus signs). Surjectivity: a norm-2 vector of `D_m` has two entries `±1` (`exists_intCode`); a norm-2 spinor
      vector of `D₈⁺` is `(±½)⁸` (`exists_halfCode`, from `Σ (2w+1)² = 8` and `w(w+1) ≥ 0`). For `m = 16` the
      spinor vectors have norm 4, so all roots are integral (TauCeti's
      `mem_checkerboardLattice_carrier_of_mem_vectorsOfNorm_two`).
    - Count = `#roots × fibre`: the fibre over position `o` at code `c` has the same size at `c` and at its
      reflection `s_r(c)`, since `s_r` is an isometry permuting the roots (`card_fiber_refl`). A certificate
      `(k, p, r)` (each `p` seen before, `ρk = s_{ρr}(ρp)`) reaches every root (`card_fiber_of_cert`), so all fibres
      agree (`card_codeConfig_of_cert`).
    - The `D₄` fibre at the centre `c₀ = e₀ − e₁` is `count3`: ordered triples of neighbours (`⟨c₀, a⟩ = −1`)
      that are pairwise orthogonal (`card_fiber_D4`; equivalence with `![a, c₀, b, d]`, entries by `fin_cases`).
    - Kernel checks (`decide +kernel`, `maxRecDepth 100000`): certificate order, the integer identities
      `4ρ₂k = 4ρ₂p − ⟨ρ₂p, ρ₂r⟩ρ₂r` at every coordinate (`half_eq_reflect` converts them), coverage,
      `#IntCode 16 = 480`, `#E8Code = 240`, `count3 = 4368` and `15120`. About 45 s for the file. Keep the
      inner products to two or eight explicit terms (`ip4I`, `ipE` with `Fin.sum_univ_eight`); a flat
      `56³` filter times out, the nested sum does not.
    - Raw data: `RawInt = ℕ × ℕ × Bool × Bool` (no `Fin (8 * 2)` numerals), read by `toIntCode` with
      `filterMap`; a dropped entry would make the coverage check fail.
    - Close: `E₈` embeds in `E₈ ⊕ E₈` as `x ↦ (x, 0)` (`repNumber_le_orthSum`, finiteness from
      `finite_gramL_fiber`), so `3628800 ≤ r(E₈ ⊕ E₈, D₄) = r(D₁₆⁺, D₄) = 2096640`, a contradiction.

30. Theta series of binary Construction A as a weight enumerator; `E₄` from the Hamming code
    (`Hub/CodeTheta.lean`, 4 Dec 2026; REVIEW-2026-12-04 G2).
    - `tsum_code_factor`: for a finite set `C ⊂ R^ι` and a reduction `red : P → R`, the sum over `x ∈ P^ι` with
      `red ∘ x ∈ C` of `∏ fᵢ(xᵢ)` is `Σ_{c∈C} ∏ᵢ Σ'_{p : red p = cᵢ} fᵢ(p)`. Proof: each product of
      one-variable sums is one sum over `P^ι` (TauCeti `prod_tsum_of_summable_norm`, absolutely summable by
      `summable_norm_prod_of_summable_norm`); swap the finite sum over `C` inside (`Summable.tsum_finsetSum`);
      termwise, `∏ᵢ (if red xᵢ = cᵢ then fᵢ xᵢ else 0)` is `if red ∘ x = c then ∏ fᵢ xᵢ else 0`
      (`Fintype.prod_ite_zero`), and `Finset.sum_ite_eq` picks out `c = red ∘ x`.
      `K12Theta`'s hexacode factorisation is now this lemma.
    - `thetaSeries_constructionA`: `ZLattice.thetaSeries` of TauCeti's `ConstructionA.integralLattice 2 C`
      in its real model is `Σ_{c∈C} ∏ᵢ θ_{cᵢ}(τ)`, with `θ_a(τ) = Σ_{p ≡ a (2)} e^{πi p²τ/2}`
      (`cosetTheta`; `θ₀ = θ₃(2τ)`, `θ₁ = θ₂(2τ)`). The lattice is `{x ∈ ℤⁿ : x mod 2 ∈ C}` scaled by `1/√2`;
      `intEquiv` identifies its carrier with those integer vectors, and the norm is `Σ xᵢ²/2`.
    - Grouping `C` by weight gives `Σ A^{n−wt c} B^{wt c}` (`thetaSeries_constructionA_eq_enum`).
    - Hamming `[8,4,4]`: `hamming8 = ker H` for the four rows of RM(1,3); the kernel is the span of the rows
      (`decide +kernel` over the 16 combinations), self-dual and doubly even (`isTypeII_hamming8`), weight
      enumerator `A⁸ + 14A⁴B⁴ + B⁸` (`hamming8_enum`, by `decide` on the 16 words). Type II makes the lattice
      even unimodular of rank 8 (TauCeti `Coding.Binary.TypeII`), and TauCeti's
      `ZLattice.IsEven.thetaSeries_eq_E₄` closes `E₄_eq_hamming8_enum` (Broué–Enguehard 1972).
31. The Jacobi dimension bound in every weight; a line lifts to a Hecke eigenform; `χ₁₄`
    (`Siegel/JacobiDimBound.lean`, `Siegel/PhiFourteen.lean`, `scripts/numerics/chi14_eigen_check.py`;
    4 Dec 2026; REVIEW-2026-12-04 G5).
    - Sharp vanishing (`modularForm_eq_zero_of_dimM_le`): order `≥ dim M_k` at `i∞` forces `f = 0`. For
      `k ≢ 2 (12)` this is Mathlib's `sturm_bound_levelOne_nat`. For `k ≡ 2` strong induction: `k = 2` is
      `M₂ = 0`; otherwise order `≥ 1` makes `f` a cusp form, `discriminantEquiv` gives `g ∈ M_{k−12}` with
      `qExp f = qExp Δ · qExp g`, and order drops by exactly one (`discriminant_qExpansion_order`).
    - `qser_coeff_eq_zero_of_low`: build `cuspFormOfQSeries`, identify its `q`-expansion with `b` by uniqueness
      of coefficients (`qser_coeff_eq_qExpansion`, from `coef_eq_of_hasSum_one`), then the sharp vanishing.
    - `jacobi_one_eq_zero_of_low`: as at weight 10, with the two vanishing statements replaced by the sharp one
      at weights `k` (for `χ₀`) and `k + 2` (for `χ₂`, via `chi2_S`), then `d_eq_zero_of_AB`.
    - Dimension: `jacobiCuspCoeffs k` is a submodule of `ℤ → ℂ` (closed under sums and scalars because the
      expansion and the `S`-law are). `jAcoef`, `jBcoef` are finite sums over `|r| ≤ 2n` when `d` vanishes on
      `N ≤ 0` (`jAfin`, `jBfin`), so the Taylor map to `ℂ^{dim S_k} × ℂ^{dim S_{k+2}}` is linear; it is
      injective on the space by the previous step and `DiscSupported`. `finrank_le_finrank_of_injective`.
    - `levelOneDimS_add_eq_one_iff`: write `k = 2j`, unfold, `split_ifs <;> omega`.
    - Line ⇒ eigenform (`hecke_maassLiftOfCusp_eigen_of_line`): the coefficients of `T(p)F` at `(n, r, 1)` are
      `kohnenShift k c p (4n − r²)` (`heckeRHS_maassG_one`, `heckeRHS_maassA_one`, both weight-free). They are
      the coefficients of the Jacobi form `(T(p)F).fourierJacobi 1`, so lie on the line: `= λ c₀` on
      `N ≡ 0, 3`. That is `KohnenEigen` with `λ − p^{k−1} − p^{k−2}`, and `hecke_maassLiftOfCusp` closes.
    - `φ_{14,1} = φ_{10,1}E₄`: `e4C = E₄ ∘ ofComplex` (holomorphic by `mdifferentiable_iff`; modular by
      `slash_action_eqn'` through `E₄_smul_SL`). Expansion: `HasSum.mul` of the two absolutely summable series
      (`summable_norm_iff` in `ℂ`), the shear `((N, R), m) ↦ ((N − m, R), m)` (`shearNat`), then
      `HasSum.prod_fiberwise`; each fibre is a finite sum (`summable_phiC14_terms`). Give the fibre sum its
      argument `4N − R²` explicitly: leaving it to unification times out.
    - `χ₁₄ = maassLiftOfCusp` of `φ_{14,1}`; `A(1,1,1) = c₁₄(3) = 1`; eigenvalue from the line at weight 14
      (`levelOneDimS 14 = 0`, `levelOneDimS 16 = 1` by `decide`) and `kohnenShift_discPart_three`.
    - Script: `φ_{10,1} = η¹⁸ϑ₁²` coefficients in integers, `c₁₄(12) = 4048`, `a₂ = 4048 − 2¹² = −48` for
      `ΔE₄²E₆`, `λ₂ = 12240`.
32. Jacobi's derivative formula from the Maass lift of `φ_{10,1}` (`Siegel/ThetaOneDerivative.lean`;
    4 Dec 2026; input `psi_chiTen_two`, `SiegelDiagonal/OrderTwo.lean`).
    - Slice (`coeff_chiTen_fjMatrix_one`): at `(n, r, 1)` the content is 1, so the coefficient of `χ₁₀` is
      `c(4n − r²) = jc phiC0 n r`, and 0 when `4n − r² ≤ 0` (`discPart_neg`). Then
      `fjCoeff_chiTen_two_eq_phiTen` by uniqueness of sums (`hasSum_fjCoeff`, `hasSum_jc_phiC0`).
    - Zero: `chiTen_fj_zero` (`SiegelDiagonal/OrderTwo.lean`) and `η ≠ 0` give `ϑ(τ, 0) = 0` (`thetaOne_zero_right`).
    - Square: `∂_z²(−η¹⁸ϑ²)(τ, 0) = −2η¹⁸ϑ′(τ, 0)²` from `HasDerivAt.pow`, `HasDerivAt.mul` (the term with
      `ϑ(τ, 0)` drops out). With `psi_chiTen_two` (`−8π²Δ`, `Δ = η²⁴` by `rfl`), cancel `η¹⁸`:
      `ϑ′(τ, 0)² = 4π²η⁶` (`deriv_thetaOne_zero_sq`).
    - Sign (`deriv_thetaOne_zero`): `thetaOne_eq` and `hasDerivAt_jacobiTheta₂_fst` give
      `ϑ′(τ, 0) = e^{πiτ/4}·i·θ₂′(½ + τ/2, τ)`. The terms of `θ₂′` there are `2πin(−1)ⁿe^{πin(n+1)τ}`, of
      norm `2π|n|e^{−πn(n+1)Im τ}`, bounded for `Im τ ≥ 1` by Mathlib's summable `|n|e^{−π(n² − |n|)}`.
      Only `n = −1` survives at `i∞`, so `θ₂′(½ + τ/2, τ) → 2πi` (`tendsto_tsum_of_dominated_convergence`).
      `η = q^{1/24}∏(1 − qⁿ)` and `tendsto_tprod_one_sub_pow` give `e^{−πiτ/4}η³ → 1`.
      `IsPreconnected.eq_or_eq_neg_of_sq_eq` on the convex `{Im τ > 0}` leaves two global branches; the `+`
      branch would force `i·2πi = 2π`. Pitfall: Mathlib's bound has `↑|n|`, not `|↑n|`; rewrite with
      `Int.cast_abs` (otherwise whnf times out).
33. The parity in genus two (`Siegel/ParityGenusTwo.lean`; 4 Dec 2026; GENUS-TWO-GOALS P1, STRUCTURES 1.41).
    - On S41's `Λ²` model: `act iotaMat a = ![−a₀, a₁, −a₂, −a₃, a₄, −a₅]` (`act_iota`, by `fin_cases`,
      `simp`). With `v = parityVec = ![0, −1, 0, 0, 1, 0]`, `pfPair a v = a₄ − a₁` and `Pf(v) = 1`, so the
      reflection needs no division: `s_v(a) = a − pfPair(a, v)·v`. On `ω^⊥` (`a₁ + a₄ = 0`) both sides of
      `act_iota_eq_neg_reflect` agree coordinatewise after substituting `a₄ = −a₁`.
    - `TauTrack.HodgeStructures.Wedge.act` must be written in full: inside `TauTrack.Siegel`, `act` resolves to the Siegel action.
    - `ω^⊥ = ℤv ⊕ cross` with explicit coefficient `a₄`; `crossBasis` is S41's `perpBasis` without its fifth
      vector (which is `−v`), so the cross term has signature `(2, 2)`.
    - Mirror: `pfPair (plucker Z) v = z₂₁ + z₁₂`, so for symmetric `Z` it is `2z₁₂`; the real and imaginary
      parts give the plane statement.
    - Characteristics: `decide +kernel` on `(Fin 2 → ZMod 2)²` (16 or 256 cases); no `ofReduceBool` axiom.
      `charForm m x = q₀(x + m) + e(m)` with `q₀(x) = x′·x″` of Arf invariant 0, which is why the counts
      are 10 and 6.
    - Ladder: `deriv_const_mul` and `deriv_thetaOne_zero`; `phiTen_eq_neg_sq` by `ring`.
34. Jacobi forms of index one to the plus space, the weight `k − ½` law (`Siegel/PlusSpace.lean`; 4 Dec 2026;
    GENUS-TWO-GOALS P2 stage 1, STRUCTURES 1.42).
    - `plusP_modular`: write `c = 4c′`. Then `4γτ = γ′(4τ)` with `γ′ = (a, 4b; c′, d)`; `φ.modular` at `z = 0`
      gives the first term. At `z = 2(aτ + b)`, `a = 2l + 1` is odd (from `ad − 4bc′ = 1`), so
      `2(aτ + b) = 4τ/2 + l·4τ + 2b` and `φ.elliptic` moves it to `4τ/2`. The exponents collapse by
      `(aτ + b)/D + 4c′(aτ + b)²/D − (a² − 1)τ = τ + ab`, which is `1 + 4c′(aτ + b) = aD`.
    - `qser_discPart_mul_theta`: `HasSum.sum` of `φ(4τ, 0)` and `q·φ(4τ, 2τ)` over `(ℤ × ℤ) ⊕ (ℤ × ℤ)`,
      pushed through the injective `plusMap` (`Function.Injective.hasSum_iff`; off the range the term is 0 by
      parity of `s` and `N mod 4`). Then `HasSum.mul` of `h` and `θ` and uniqueness. Absolute summability of `h`
      comes from the `s = 0` slice of the plus family (`summable_norm_iff`, `Summable.comp_injective`).
      Pitfall: `summable_mul_of_summable_norm hsN hθN` times out at `whnf`; give `R`, `f`, `g` explicitly.
    - `differentiableOn_qser_discPart`: `h = plusP/θ` near each point; `φ.holo` composed with
      `w ↦ (4w, 0)`, `(4w, 2w)` (state the composite with `have := …; exact this`).
    - `qser_discPart_smul`: `j⁴ = (cz + d)²` from `thetaAutomorphy_sq_eq_kroneckerSym_mul` and
      `kroneckerSym(−1, d)² = 1`; with `k = 2m`, `(cz + d)^k = j^{2k}`. Then `h(γz)·j·θ(z) = j^{2k}h(z)θ(z)`;
      cancel `jθ(z) ≠ 0`.
    - Build note: Tau Ceti's `JacobiTheta/Multiplier` had no `.olean`; `lake build` of that module first.
35. Kohnen's plus space of cusp forms and the map from Jacobi cusp forms (`Siegel/PlusSpaceCusps.lean`;
    4 Dec 2026; GENUS-TWO-GOALS P2 stage 2, STRUCTURES 1.42).
    - Growth (`norm_qser_le`): `pow_mul_exp_le` at `nv` gives `N^m e^{−2πNv} ≤ m!(2/π)^m v^{−m} r^N` with
      `r = e^{−3πv/2}`. Split the `ℤ`-sum (`tsum_of_nat_of_neg_add_one`; the negative half is 0) and sum the
      geometric series. Then `(1 − r)^{−1} ≤ 1 + v^{−1}` from `r(1 + v) ≤ 1`, by `1 + v ≤ 1 + 3πv/2 ≤ e^{3πv/2}`.
    - Hecke on `h` (`exists_norm_discPart_le`): `norm_jc_le` at `(n, r) = (N/4, 0)` or `((N + 1)/4, 1)`, with
      `N^{k/2} = N^m` (`Real.rpow_natCast`).
    - Norm law: `|j|² = |j²| = |κ(cz + d)| = |cz + d|`, with `κ = (−1/d)` and `κ² = 1`.
    - Period 4 (`normSlashSq_T_four_mul_smul`): `γ′ = γT^{4n}γ⁻¹` has bottom row `(−4nc², 1 + 4nac)`; compute the
      entries after rewriting the coercion to `γ·!![1, 4n; 0, 1]·adj γ`. A plain `simp` with `coe_inv` goes through
      `trace` and fails. Then `γ′(γz) = γ(z + 4n)` by `mul_smul`, and
      `(c′·γz + d′)(cz + d) = c(z + 4n) + d`, which is `4nc(ad − bc − 1) = 0`.
    - Strip (`normSlashSq_le_of_strip`): with `R = |cz + d| ≤ (3|c| + |d|)y` and `X = (Im γz)^{−1} = R²/y`,
      `R^{4m} = X^{2m}y^{2m}`, so `normSlashSq ≤ K²(1 + X)²R/y^{2m} ≤ M y³/y^{2m} ≤ M/y` (needs `2m ≥ 4`).
      Pitfall: `gcongr` on `y³/y^{2m} ≤ 1/y` splits into the wrong goals; use `div_le_div_iff₀`.
    - Decay (`tendsto_normSlashSq`): translate by `T^{−4⌊(x + 2)/4⌋}` into the strip; squeeze with `M/Im z`.
    - Injectivity: `coef_eq_of_hasSum_one` on the two `q`-expansions, then `jc_discPart` and `HasSum.unique`.
36. From the plus space back to Jacobi forms (`Siegel/PlusSpaceConverse.lean`; 4 Dec 2026; GENUS-TWO-GOALS P2
    stage 3, STRUCTURES 1.42).
    - Quarter shifts (`qser_add_quarter`): for `N = ρ + 4(N/4)` (`Int.emod_add_mul_ediv`),
      `2πiN(w + j/4) = 2πiNw + (N/4)j·2πi + ρj·(π/2)i`, by `linear_combination (πij/2)·hd`; then
      `exp_int_mul_two_pi_mul_I`, `exp_natCast_mul`, `exp_pi_div_two_mul_I`.
    - `S`-law of `(h₀, h₁)`: apply `H.transform` at `⟨(τ − 1)/4, _⟩ : ℍ` with `γ₁`, and at `(τ − 3)/4` with `γ₃`.
      `coe_SL_smul`, then `4w + d = τ` by `ring`. `thetaAutomorphy_eq_of_mem_Gamma0` with `kroneckerSym_one_right`,
      and `kroneckerSym_sq_one` for `(4/3) = (2²/3)`. The right side is moved to `τ/4 + 3/4` or `τ/4 + 1/4` by
      `← qser_add_one`. `(−i)^{2k−1} = i` for even `k` by `zpow_sub₀` and `zpow_mul`. Solving the pair needs
      `linear_combination … + c·I_sq` with `c` the leftover coefficient of `(i² + 1)`.
    - Parity split (`jacobiTheta₂_half`): `HasSum.sum` over `ℤ ⊕ ℤ` along `Sum.elim (2·) (2· + 1)`, which is
      injective (`Function.Injective.sumElim`) with every `n` in the range (`Int.even_or_odd'`). Give
      `(f := (fun n ↦ term n) ∘ g)` explicitly.
    - `S`-laws of `θ_{1,μ}`: the functional equation solved for the value at `−1/τ` (`jacobiTheta₂_S`, the
      `thetaOne_S` template), at `τ/2` with `w = z` and `w = z − ½`. `jacobiTheta₂_add_left` turns `z − ½` into
      `z + ½`, and `θ_{1,0}(z + ½) = θ_{1,0}`, `θ_{1,1}(z + ½) = −θ_{1,1}` give `θ_{1,0} − θ_{1,1}`.
    - Branch (`cpow_half_mul_one_add_I`): `cpow_inv_two_re` and `abs_cpow_inv_two_im` give `Re u^{1/2} > |Im u^{1/2}|`
      for `Re u > 0`, so `Re(u^{1/2}(1 + i)) > 0`; `Re √τ > 0` from `abs_re_lt_norm`. Equal squares and
      `(a − b)(a + b) = 0` finish it.
    - `S`-law of `φ`: `linear_combination (√τ^{2k−1}e(z²/τ)φ)·hbr + (e(z²/τ)φ)·hpow`, with
      `hpow : √τ^{2k−1}√τ = τ^k` from `zpow_add_one₀`, `zpow_mul` and `csqrt_sq'`.
    - Elliptic law: `ϑ(w + lτ + n, τ)` by reindexing with `Equiv.addRight l` (the `thetaOne_sq_elliptic`
      template). For `θ_{1,1}` the prefactor carries `e^{2πi(lτ + n)}`, with `e^{2πin} = 1`.
    - Expansion: `h₀ = Σ_M c(4M)q^M` by `Function.Injective.hasSum_iff` along `M ↦ 4M` (the terms off the
      range vanish by `resPart_ne_zero`). Products by `HasSum.mul` and `summable_mul_of_summable_norm`; in `ℂ`,
      norm summability is `summable_norm_iff.mpr` of summability. Then `thetaIdx` is a bijection; rewrite each
      term with `mul_assoc (H.coeff _)`, since a bare `mul_assoc` rewrites inside the exponent.
    - Round trips: `discPart H.coeff = H.coeff` by `coeff_plus` (`not_imp_comm`); `jc_discPart` and
      `HasSum.unique` for `φ ↦ h ↦ φ`. Use `show discPart H.coeff N = H.coeff N` instead of
      `rw [toPlusCuspForm_coeff]`, which fails on the `Even k` proof term.

37. Level `4N` and characters (`Siegel/PlusSpaceLevel.lean`, `Siegel/HalfIntegralLaw.lean`; 4 Dec 2026;
    GENUS-TWO-GOALS P2 stage 4, STRUCTURES 1.43).
    - `torsionTerm_add`: the elliptic law with `l = t` at `z = 2jτ`, `τ′ = 4Nτ`. The exponent identity closes by `ring`.
      `torsionTerm_congr` writes `j′ = j + 2N(−t)` by `linarith`.
    - `torsionTerm_modular`: apply `φ.modular` at `(a, 4Nb; c′, d)` with `c = 4Nc′` and `w = 2j(aτ + b)`. The
      exponent identity `j²(aτ + b)/D + Nc′(2j(aτ + b))²/D = (ja)²τ + j²ab` uses `ad − 4Nbc′ = 1`.
    - `plusPN_modular`: `a` is a unit mod `2N` (`⟨a, d, hu, (mul_comm _ _).trans hu⟩`), so
      `Equiv.sum_comp (Units.mulRight u)` reindexes. First prove the reindexed sum as a `have`, then
      `rw [← Finset.mul_sum, hs]`; `congr 1` times out.
    - `hasSum_starTerm_slice`: for each `x mod 2N`, transport `φ`'s expansion along the injective
      `torsionIdx j`. The slice indicator is `[(s : ZMod 2N) − μ = x]`; use `simp only [hx', ↓reduceIte]`, not
      `if_pos` (motive problem). Give the value with `have hT : torsionTerm … = … := rfl` before `convert`.
    - `hasSum_starTerm`: `hasSum_sum` over `x`, then `Finset.sum_ite_eq`. `hasSum_cStar_term`:
      `HasSum.prod_fiberwise` with `hasSum_fintype` on each fibre, then `Finset.sum_mul`.
    - `qser_cStar_mul_theta`: the `s = 0` slice gives norm summability (`comp_injective` along `D ↦ (D, 0)`). Then
      `HasSum.mul` and `summable_mul_of_summable_norm (R := ℂ)` as in stage 1, and `HasSum.unique`.
    - Holomorphy of `P_N`: one lemma per term (`differentiableAt_torsionTerm`: `φ.holo` composed with
      `w ↦ (4Nw, 2jw)`), then `DifferentiableAt.sum` after `funext; simp only [plusPN, Finset.sum_apply]`. A
      one-shot `fun_prop` proof timed out.
    - `qser_cStar_smul`: as stage 1, with `Γ₀(4N) ⊆ Γ₀(4)` from `mem_Gamma0_iff_dvd`.
    - Fourier–Jacobi corollary: pass `(c := fun n r ↦ F.coeff (fjMatrix N n r))` explicitly, and the expansion
      as `by exact hasSum_fjCoeff F N hτ z`. Without them, elaboration times out at `whnf`.
    - `thetaScaled_smul`: `jacobiTheta_two_mul_smul_of_mem_Gamma0` at `conjScale m γ (4c) hc` and
      `scaleGL m • z`, with `conjScale_smul_scaleGL_smul` and `coe_scaleGL_smul`. The explicit formula
      `thetaAutomorphy_eq_of_mem_Gamma0` is on both sides. Then:
      - `(m·4c / d) = (m/d)(4c/d)` (`kroneckerSym_natCast_mul_left`; the case `c = 0` forces `d = ±1`);
      - `(m/d)² = 1` (`sq_intCast_kroneckerSym_eq_one`, with coprimality from `γ.isCoprime_row 1`);
      - `linear_combination`.
    - `halfIntegralLaw_of_integral`: `cz + d = (−1/d) j²` from the square law, then `mul_zpow`, `zpow_mul`,
      `zpow_ofNat`. For eta quotients:
      - `ModularForm.SL_slash_apply` and `ModularGroup.denom_apply` on Tau Ceti's `etaQuotient_slash_eq_smul`;
      - `div_eq_iff`;
      - the two `(−1/d)^k` factors cancel since `(−1/d)² = 1`.
    - Tunnell: `Nat.divisors 128 = {1, 2, 4, 8, 16, 32, 64, 128}` by `decide`. Newman's sums by `decide`, and the
      eta quotient as `η(8z)η(16z)` by `simp`. Characters:
      - `Odd d` from `odd_apply_one_one_of_mem_Gamma0`;
      - products of Kronecker symbols by `kroneckerSym_mul_left`;
      - `(2^{2e}/d) = 1` by `kroneckerSym_eq_one_of_isSquare` with `Int.isCoprime_two_left`.
      Exponents are matched by `of_exp_eq (by norm_num)`.
    - Files open `scoped Real`. Without it `π` becomes an auto-bound variable, and the expansion hypothesis fails
      to unify (a `whnf` timeout, not a type error).

38. Tunnell's forms as theta products (`Siegel/TunnellSeries.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2 stage 4 (iii),
    STRUCTURES 1.43, BSD-ALL-GENERA D).
    - Plan: no Sturm bound. Write both sides as integer power series and use Gauss's two product identities.
      1. `psiT_mul_thetaS`: `ψ(x)φ(−x) = P(x)P(x²)`. Cancel `P` (`pentagonalSeries_ne_zero`) and
         `linear_combination thetaS * psiT_mul_pent - expand 2 P * pent_sq_eq_thetaS`.
      2. `expand_four_phi`: `φ(x⁴) = ser sq [t even]`, by `ser_embed` along `t ↦ 2t` (S69 `F1Lattice`).
      3. `phi_sub_expand_four`: `φ(x) − φ(x⁴) = X·expand 4 psi`, by `ser_sub` and `ser_embed` along
         `u ↦ 2u + 1`; the fibres of `1 + 4u(u + 1)` are finite via `finFib_mul … (N − 1)`.
      4. `two_expand_four_phi_sub`: `2φ(x⁴) − φ(x) = thetaS`, weights `2[t even] − 1 = (−1)^t` by
         `Int.negOnePow_even`/`_odd`.
      5. `tunnell_series`: `(φ − φ(x⁴))(2φ(x³²) − φ(x⁸)) = 2X·P(x⁸)P(x¹⁶)`. Use `psi_eq_two_psiTwo`,
         `expand_mul` for `expand 4 ∘ expand 2 = expand 8` and `expand 16 = expand 8 ∘ expand 2`, `expand_C`,
         then `linear_combination (C 2 * X) * (expand 8 of step 1)`.
      6. On the disc: `Rep` for each factor (`rep_phi`, `rep_expand`, `Rep.euler`, `Rep.var`, `rep_const`, and a
         local `rep_sub` from `rep_add` and `C (−1)`), then `rep_eq_of_eq`.
      7. On `ℍ`: `phiFun (q^m) = θ(mτ)` from `phiFun_qParam` at `mτ`; `η(8τ)η(16τ) = q∏∏` from
         `eta_natCast_mul` and `qParam 24 (8τ)·qParam 24 (16τ) = q`.
      8. Counts: `2·tunnellSeries m = 2φ·φ(x^{2m})φ(x³²) − φ·φ(x^{2m})φ(x⁸) − expand 2 (…)` (from step 5
         and the `expand_mul` splittings). At odd `n` the last term has coefficient 0
         (`coeff_expand_of_not_dvd`). The first two are ternary counts by `ser_mul` twice and `coeff_ser`
         (`coeff_phi_mul_expand_mul_expand`).
    - Pitfalls:
      - `constantCoeff_pent` is ambiguous between `S56` and `Lattice`, so name it.
      - In the second `ser_mul`, give the pair exponent `fun p : ℤ × ℤ ↦ a·sq p.1 + b·sq p.2` explicitly;
        otherwise higher-order unification puts metavariables in place of `p.1`, `p.2`.
      - `rw [← pow_one q]` rewrites every `q`. Prove `phiFun q = θ(τ)` separately with `simpa`.
      - `etaQuotient` needs `open TauCeti.ModularForm`. `rep_add`/`rep_const` live in
        `BirchSwinnertonDyerCM/CentralValue27FermatSeries.lean`, so import it.

39. Tunnell's forms at the cusps (`Siegel/TunnellCusps.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2 stage 4 (ii),
    STRUCTURES 1.43, BSD-ALL-GENERA D).
    - Plan: square the forms so that the weight is integral, then use Tau Ceti's eta-quotient criteria.
      1. `thetaScaled_mul_eta`: `θ(mτ)η(mτ)²η(4mτ)² = η(2mτ)⁵`, from S56 `jacobiTheta_mul_eta` at `mτ`.
      2. `tunnellSqForm₂`, `_₄`: exponent tables (2:−4, 4:10, 8:−2, 16:2) and (4:−4, 8:12, 16:−2). Then
         `etaQuotientCuspForm 128 … 3`: the three side conditions by `decide` after `divisors_one_two_eight`, the
         orders at the eight cusps `1/d` by `etaQuotientOrder_def` and `norm_num`.
      3. `_apply`: `F τ = g(τ)²`. Unfold with `etaQuotient_apply`, `norm_num [Finset.prod_insert]`, `set` each eta
         and theta to an atom, `field_simp`, then `linear_combination` with step 1.
      4. `normSlashSq_eq_norm_slash`: `‖g(γz)‖²/|cz + d|³ = ‖(F|₃γ)(z)‖`, by `SL_slash_apply` and `norm_zpow`.
      5. Vanishing: `CuspFormClass.zero_at_infty_slash F γ`, take norms, rewrite by step 4.
      6. The ternary thetas: exponent tables for `(θ(z)θ(2z)θ(8z))²` on `Γ₁(32)` and `(θ(z)θ(2z)θ(32z))²` on
         `Γ₁(128)`, all orders `≥ 0`, so `etaQuotientModularForm`. Boundedness from
         `ModularFormClass.bdd_at_infty_slash` and `IsBigO.bound`.
    - Pitfalls:
      - `mapGL` needs `open Matrix.SpecialLinearGroup`.
      - `norm_num` reorders the eta products, so `field_simp` could not clear `η(8τ)⁻¹` until the etas were `set`
        to atoms.
      - The `_apply` lemma for the ternary thetas needs each `θ(mτ)` rewritten as `η(2mτ)⁵/(η(mτ)²η(4mτ)²)` first
        (`field_simp; linear_combination` with step 1).

40. `h` determines `φ` at prime index (`Siegel/PlusSpaceLevelConverse.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2
    stage 4 (i), STRUCTURES 1.43).
    - Plan: show `c*` is a fixed multiple of one coefficient, then divide.
      1. `coef_neg_of_even`: `φ.modular (−1) 0 0 (−1)` gives `φ(τ, −z) = φ(τ, z)` for even `k`
         (`Even.neg_one_zpow`). Reindex `r ↦ −r` with `Equiv.prodCongr` (`hasSum_neg_index`) and use uniqueness,
         `coef_eq_of_hasSum_two (c := fun n r ↦ c n (−r))`.
      2. `dvd_sub_or_dvd_add_of_sq`: if `4N ∣ μ² − ν²` then `μ − ν` is even (else `(μ − ν)(μ + ν)` is odd). Write
         `μ = 2a + ν`, so `μ² − ν² = 4a(a + ν)` and `N ∣ a(a + ν)`. For `N` prime, `N ∣ a` or `N ∣ a + ν`, which is
         `2N ∣ μ − ν` or `2N ∣ μ + ν`.
      3. `cStar_eq_rootCount_mul`: in the sum over `μ ∈ ℤ/2N`, a term is nonzero only if `4N ∣ μ² − r²`, so only
         for `μ = ±r` (step 2). For `μ.val = εr + 2Nl`, `D + μ² = 4N(n + εlr + Nl²)`, and the term is
         `c(n + εlr + Nl², εr + 2Nl) = c(n, r)` by `coef_shift_index` (and step 1 when `ε = −1`). If `N ∣ r` then
         `r ≡ −r` mod `2N` and there is one term; otherwise two (`Finset.sum_ite_eq'`).
      4. `hasSum_cStar_div`: rewrite each coefficient as `c*/m` (`mul_div_cancel_left₀`). Injectivity by
         `HasSum.unique`. The Siegel corollary applies step 3 to `F.fourierJacobi N` with `hasSum_fjCoeff`.
    - Pitfalls:
      - `if_pos`/`if_neg` are deprecated in this toolchain; use `ite_eq_left`/`ite_eq_right`.
      - `simp` turns `↑(−r)` into `−↑r`, which breaks matching the two residues; `subst` the residue and use
        `simp only` with `hab`/`hab.symm`.
      - `coef_eq_of_hasSum_two` needs the twisted coefficients given explicitly (`c :=`).

41. Hecke's bound at index `N`, and `h` at the cusps of `Γ₀(4N)` (`Siegel/JacobiBoundIndex.lean`,
    `Siegel/PlusSpaceLevelCusps.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2 stage 4 (ii), STRUCTURES 1.43).
    - Plan: copy index one (`JacobiBound.lean`) with `N` in every exponent and
      arbitrary coefficients `c(n, r)` with the cusp hypothesis `4Nn − r² ≤ 0 → c(n, r) = 0`.
      1. `jphiIndex_elliptic`, `jphiIndex_modular`: index one's identities times `N`. In the modular law, rewrite
         `2πI·N·(rz²/w)` as `((2πN : ℝ) : ℂ)·I·(rz²/w)` before taking real parts.
      2. `exists_jphiIndex_le_region`: `Q = n + rα + Nα²` with `1 ≤ 4NQ` (`nlinarith [sq_nonneg (2Nα + r)]`).
         Then `(v − ½)/N/2 + Q ≤ 2vQ` from `(2v − 1)·1 ≤ (2v − 1)·4NQ`, and `Q ≥ n + min(0, r)` as before.
         The power of `v`: `v^K e^{−π(v/N)/2} ≤ N^K K!(2/π)^K` (`pow_mul_exp_index_le`, from `pow_mul_exp_le` at `v/N`).
      3. `norm_coef_le_index`: `v = 1/D`, `y = −r/(2ND)`, so `2π(Ny²/v + nv + ry) = π/(2N)`; then
         `norm_coef_mul_exp_le` as at index one.
      4. `exists_norm_cStar_le`: each nonzero term of `c*(D)` is `c(q, μ)` with `4Nq = D + μ²`
         (`Int.mul_ediv_cancel'`), discriminant `D`; sum over `ZMod (2N)` with `Finset.sum_const`, `ZMod.card`.
      5. `tendsto_normSlashSq_level`: stage 2's proof with `T^{Ln}` and the strip `|Re z| ≤ L`
         (`n = ⌊Re z / L⌋`); the strip lemma takes `C₁ = (A + 1)|c| + |d|`.
      6. `tendsto_normSlashSq_cStar`: `norm_qser_le` for the growth bound, `qser_cStar_smul` and
         `thetaAutomorphy_sq_eq_kroneckerSym_mul` for the norm law, then step 5 at `L = 4N`.
      7. Siegel corollary: `IsCusp` gives `F.coeff (fjMatrix N n r) = 0` unless the matrix is positive definite, and
         `PosDef.det_pos` with `det = 4Nn − r²`.
    - Pitfalls: none beyond index one's; both files compiled on the first full check.

42. The image at odd prime index, `S⁺_{k−½}(Γ₀(4N)) ≅ J^cusp_{k,N}` (`Siegel/PlusSpaceLevelRank.lean`,
    `Siegel/PlusSpaceLevelImage.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2 stage 4 (i), STRUCTURES 1.43).
    - Plan: get the `S`-law of `(h_μ)` from `Γ₀(4N)` and a rank lemma; then `φ = Σ h_μ θ_μ` by `modular_of_S_T`.
      1. Phases: `phase4N N x = e(x/4N)`, periodic mod `4N`; `μ² mod 4N` depends on `μ mod 2N`
         (`four_mul_dvd_sq_sub_sq`). Completing the square: if `4N ∣ uv − 1`,
         `Σ_μ e((−uμ² + 2μν)/4N) = e(vν²/4N)·g(−u)` (`sum_phase4N_complete`, reindex `μ ↦ μ − vν`); and
         `g(−d) = g(−a)` when `4N ∣ ad − 1` (reindex by the unit `d`).
      2. Rank lemma (`eq_zero_of_sum_phase4N`), `N` odd prime, `X` even on `ℤ/2N`:
         - parity: `e(−2Nμ²/4N) = (−1)^μ`, so the relations at `a` and `a + 2N` give each parity class separately;
         - `sum_sqClass_eq_zero`: sum the relations at `a = 4t + 1`, `t ∈ range N`, against `e(ts/N)`; orthogonality
           (`sum_range_exp_mul`) leaves `N·Σ_{μ² ≡ s (N)} e(−μ²/4N) X_μ` minus the term of the missing `t₀`
           (`N ∣ 4t₀ + 1`). That term does not depend on `s`; at a nonsquare `s` the left side is `0`, so it is `0`;
         - on one parity class, `μ² ≡ β² (N)` means `μ ≡ ±β (N)`, and with parity `μ ≡ ±β (2N)`; evenness of `X`.
      3. θ by residues (`thetaIndex`): `θ_μ = e(μ²τ/4N + μz)·ϑ(μτ + 2Nz, 2Nτ)`, `hasSum_thetaIndex`. Twisted sum
         `Σ_μ e(μν/2N) θ_μ(τ, z) = ϑ(z + ν/2N, τ/2N)` by splitting `ℤ` as `ℤ/2N × ℤ` (`eq_sum_zmod_of_hasSum`); with
         `jacobiTheta₂_S` this gives the twisted S-law `sum_thetaIndex_S`.
      4. Gauss constant from θ (`cpow_eq_gauss4N_mul_thetaAutomorphy`): at `w = (τ − d)/4N`, split `θ(w)` by residues,
         apply step 3's S-law at `z = 0` and complete the square (step 1); this gives
         `(−2Niτ)^{1/2}θ(w) = g(−d)θ((−1/τ + a)/4N) = g(−a)·θ(γw) = g(−a)·j(γ, w)θ(w)`. Cancel `θ(w) ≠ 0`
         (`jacobiTheta_two_mul_ne_zero`). Then `j^{2k} = τᵏ` for even `k` (`thetaAutomorphy_gammaLevel_zpow`).
      5. `hComp_S`: `qser_add_div` splits `h((x + t)/4N) = Σ_μ e(−tμ²/4N) h_μ(x)`; the transform law at `gammaLevel`
         and `wPoint` gives `Σ_μ e(−aμ²/4N) X_μ = 0` with `X_μ = h_μ(−1/τ) − C Σ_ν e(μν/2N) h_ν(τ)`; `X` is even by
         `hComp_neg`; step 2.
      6. Expansion: slice `r ≡ μ (2N)` of `Σ c(4Nn − r²)/m(r) qⁿζʳ` is `h_μ θ_μ` via `(M, s) ↦ (M + μs + Ns², μ + 2Ns)`
         (`thetaIdxLevel_injective`, `hasSum_prod_mul_level`); sum the slices. T-law by uniqueness of the expansion;
         elliptic law from `jacobiTheta₂_add_int_mul_add_int`; S-law from steps 3 and 5.
      7. Round trips: `c*(c(4Nn − r²)/m(r)) = c` because `Σ_{μ² ≡ −D} 1/m(μ) = 1` (`sum_inv_rootCount`); the other
         way is `toFun_eq_of_cStar_eq` (entry 40).
    - Pitfalls:
      - `HasSum.mul` with `summable_mul_of_summable_norm` inferred inline timed out at `whnf`; a standalone helper
        with explicit `f`, `g` (`hasSum_prod_mul_level`) compiles at once.
      - `if_pos hc` failed after `simp only [thetaIdxLevel]`: the `Decidable` instance still mentions the old term;
        `simp only [hc, ↓reduceIte]` works.
      - Definitions after `variable {N}` inside a namespace take `N` implicitly; keep index helpers (`jcLevel`,
        `thetaIdxLevel`) outside.
      - `DifferentiableAt.sum` is stated for `∑ i, A i` as a function; use `DifferentiableAt.fun_sum`.
      - `congr 2` on large sums timed out; restate with `show` and a helper lemma.

43. The image at `N = 2` (`Siegel/PlusSpaceLevelImage.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2 stage 4 (i),
    STRUCTURES 1.43).
    - Plan: get the `S`-law of `g = h₀ + h₂` from those of `h₁` and `u = h₀ − h₂` and the `T`-laws.
      1. Refactor: the defect `sDefect H τ μ = h_μ(−1/τ) − C Σ_ν e(μν/2N)h_ν(τ)`, its evenness (`sDefect_neg`), and
         the relations `Σ_μ e(−aμ²/4N) X_μ = 0` (`sum_phase4N_sDefect`) for every prime `N`. Odd `N`: rank lemma
         (`sDefect_eq_zero_of_ne_two`). `N = 2`: below. `sDefect_eq_zero` splits on `N = 2` with `subst`.
      2. `T`-law of the components (`hComp_add_int`): `h_μ(τ + t) = e(−tμ²/4N)h_μ(τ)`, by uniqueness of the
         `q`-series (`hasSum_hComp`) and `e(Mt) = 1`.
      3. Expansions at `N = 2` (`sDefect_two_zero`, `_one`, `_two`): `∑` over `ZMod (2 * 2)` is `Fin.sum_univ_four`;
         `ZMod.val` of the numerals is `rfl`; `push_cast` evaluates the phase arguments; `phase4N_two_eq` turns
         `e(x/8)` into `ω^n` when `8 ∣ x − n`; `linear_combination` with `ω⁴ = −1`.
      4. `sDefect_two_rel`: the relations at `a = 1` and `a = 5` differ by `2(ω³ − ω⁷)X₁`, and `ω⁷ = −ω³`, so
         `4ω³X₁ = 0`; then `X₀ = X₂`.
      5. `hComp_two_S_add`: `w = τ − 1`, `y = −1/w`, `x = y − 1`; `x·w = −τ` and `−1/x = −1/τ + 1` (`field_simp`).
         Chain: `T`-law at `−1/τ` (`t = 1`), the `u`-law at `x`, the `h₁` `T`-law at `y` (`t = −1`), the `h₁`-law
         at `w`, the `T`-law at `τ` (`t = −1`), then `sFactorTwo_mul`.
      6. Branch (`cpow_half_mul_cpow_half_two`): `a = (−4ix)^{1/2}(−4iw)^{1/2}`, `b = 2ω(−4iτ)^{1/2}`, both square to
         `16τ`. `Re a > 0` from `|Im p| < Re p` for principal square roots of right-half-plane numbers
         (`cpow_inv_two_re`, `abs_cpow_inv_two_im`); `Re b = √2(Re s − Im s) > 0` with `ω = (√2/2)(1 + i)`
         (`exp_ofReal_mul_I_re`, `Real.cos_pi_div_four`). Then `(a − b)(a + b) = 0`.
      7. `sDefect_eq_zero_two`: `X₀ + X₂ = 0` from step 5, `X₀ = X₂`, `X₁ = 0`, `X₃ = X₁`; cases on `ZMod (2 * 2)`
         by `decide`.
    - Calibration: `scripts/numerics/s72_plus_space_level8_dims.py` (exact; `dim M⁺_{k−½}(Γ₀(8)) = dim J_{k,2}`,
      `k ≤ 20`), run before the proof to confirm that the statement is true at `N = 2`.
    - Pitfalls:
      - `four_ne_zero` in `ℂ` failed to find `NeZero 4`; `by norm_num` works.
      - `cpow_ne_zero_level` lives in `namespace PlusCuspFormLevel`; outside it, use the full name.
      - `linarith` for `Re(pq) > 0` needs the upper bound `p.im·q.im ≤ |p.im|·|q.im|` (`le_abs_self`), not
        `neg_abs_le`.

44. The image at odd squarefree index (`Siegel/PlusSpaceLevelSqfree.lean`, `Siegel/PlusSpaceLevelConverse.lean`,
    `Siegel/PlusSpaceLevelImage.lean`; 5 Dec 2026, pushed f95ba28; GENUS-TWO-GOALS P2 stage 4 (i), STRUCTURES 1.43).
    - Plan: make every step of entries 42–43 index-free except the rank lemma, prove the rank lemma at odd
      squarefree `N` for an `X` that depends only on `μ² mod 4N`, and show the defect has that property.
      1. Root count: `m(r) = #{ν mod 2N : ν² ≡ r² (4N)}` (`rootCount`, a sum of indicators over `ZMod (2N)`);
         `rootCount_of_prime` gives `1` or `2` at prime `N`; `rootCount_congr` (depends on `r² mod 4N`);
         `‖m(r)‖ ≥ 1` (`r mod 2N` is a root, `dvd_val_intCast_sq_sub`). Then `Σ_{μ² ≡ −D} 1/m(μ) = 1` at every `N`:
         every `μ` of the class has `m(μ) = m(μ₀)`, the class size (`sum_inv_rootCount`), so `qser_add_div`,
         `sum_phase4N_sDefect` and `cStar_jcLevel` lose their primality hypothesis.
      2. Unit frequencies see squares (`eq_zero_of_sum_exp_coprime`), strong induction on `N`, `p = minFac N`,
         `N = pM`: for `a ∈ ℤ` put `F_a(t) = Σ_{j < p} [p ∣ t + jM − a] F(t + jM)` (`M`-periodic, supported on squares
         mod `M`). Frequencies `xM + yp` (`0 < x < p`, `y` prime to `M`) are prime to `N`; summing them against
         `e(−xa/p)` over `x < p` gives `p·A(a) = K` with `A(a) = Σ_{s ≡ a (p)} F(s)e(ys/M)` and `K` the missing
         `x = 0` term, independent of `a`; a nonsquare `b` mod `p` gives `A(b) = 0`, so `K = 0`. Then
         `Σ_{t < M} F_a(t)e(yt/M) = A(a)` by `Σ_{s < Mp} = Σ_{j < p}Σ_{t < M}` (`sum_range_mul_split`), and the
         induction hypothesis kills `F_a`. Finally `F(s) = F_s(s)` (only `j = 0` survives: `p ∤ jM`).
      3. Rank lemma (`eq_zero_of_sum_phase4N_sqfree`): the relations at `a = N + 4w` and `a + 2N` (both prime to
         `4N` when `w` is prime to `N`) split off the parity class of `β` (as in entry 42) and factor as
         `e(−μ²/4)·e(−wμ²/N)`. So `F(s) = Σ_{μ² ≡ s (N)} e(−Nμ²/4N)X_p(μ)` satisfies step 2 (one `s < N` per `μ`,
         `s = μ² mod N`). At `s = β²`, every surviving `μ` has `4N ∣ μ² − β²`, so `X(μ) = X(β)`: `F(β²)` is a
         positive count times `e(−Nβ²/4N)X(β)`.
      4. Square roots differ by a unit (`exists_sq_one_of_sq_eq`): `a = gcd(μ' − μ, N)`, `N = ab`, `(a, b) = 1`
         (squarefree), `b ∣ μ' + μ` (`gcd(b, (μ' − μ)/a) = 1` because `a·g` divides `gcd(μ' − μ, N) = a`), and
         `ε = wb − 2au` from `u·2a + w·b = 1`: `ε² − 1 = −8Nuw`, `μ' − εμ` divisible by `2a` and by `b`.
      5. `sDefect_congr`: reindex `Σ_ν` by the unit `ε` (`Equiv.sum_comp u.mulLeft`); `h_{εν} = h_ν`
         (`hComp_congr`, from `levelPart_congr`) and `e(2μ'(εν)/4N) = e(2μν/4N)`, both by explicit
         `linear_combination` witnesses.
      6. The chain hypothesis becomes `N = 2 ∨ (Odd N ∧ Squarefree N)` (`two_or_odd_sqfree_of_prime` for prime
         `N`). Image forms have discriminant-only coefficients (`jcLevel_disc`); injectivity on such forms at
         any `N` (`cStar_eq_rootCount_mul_of_disc`, `toFun_eq_of_cStar_eq_of_disc`).
    - Calibration: `scripts/numerics/s72_plus_space_composite.py` (exact: `dim J^W = rank h(J^W) = dim S⁺ =`
      joint rank, `rank h(J) = rank h(J^W)`, for `N = 4, 6, 8, 9, 10, 12, 15`). A first run compared `h` beyond
      the coefficient window (`D` up to `4N(Q − 1)` needs `n ≤ Q − 1 + N/4`) and showed false mismatches at
      `N = 9, 10, 12`; the window `D ≤ 4NQ − N²` fixed it.
    - Open: even composite `N` (the `N = 2` gap sits at the prime `2`, tensored with the odd part; the `T`-trick
      would need the odd part's Weil matrices; done in entry 45 without them); non-squarefree `N` (a class of
      `μ² mod 4N` holds several `W`-orbits, e.g. `{3, 15}` and `{9}` at `N = 9`, and the inverse must separate
      them through the `S`-law).
    - Pitfalls:
      - `rw` of a divisibility inside `if` fails on the `Decidable` instance (motive not type correct);
        `simp only [the iff]` works.
      - `simp` turns `((μ.val : ℕ) : ℤ)` into `μ.cast`, after which hypotheses about `μ.val` no longer match;
        use `simp only` with explicit lemmas.
      - `Int.dvd_sub_of_emod_eq` is not in this Mathlib; `⟨x / N, by rw [Int.emod_def]; ring⟩`.
      - `(⟨2, by ring⟩ : a ∣ b).trans` fails (`Exists.trans`); use `dvd_trans ⟨2, by ring⟩ h`.
      - `congr 2` on the unfolded defect timed out; prove the sum equality as a `have` and `rw` it.

45. The image at even squarefree index (`Siegel/PlusSpaceLevelSqfree.lean`, `Siegel/PlusSpaceLevelImage.lean`;
    5 Dec 2026, pushed b7fd1c1; GENUS-TWO-GOALS P2 stage 4 (i), STRUCTURES 1.43). With entry 44 this gives
    `J^{W,cusp}_{k,N} ≅ S⁺_{k−½}(Γ₀(4N))` for every squarefree `N`; the chain hypothesis is `Squarefree N`.
    - Plan: at `N = 2M`, `M` odd, find what the relations give, then run the `N = 2` `T`-trick of entry 43 with
      `μ` and `μ + N` in place of `0` and `2`. No Weil matrices of the odd part are needed: the double sum of the
      route collapses to one Gauss sum.
      1. Unit lemma at `8M` (`exists_sq_one_of_sq_eq_two_mul`): the odd lemma at `4M` gives `ε₁`; `8 ∣ μ'² − μ²`
         gives `s = ±1` with `μ' ≡ sμ (4)` (a `decide` over `ZMod 8`); `ε = 4uε₁ + sMv` from `4u + Mv = 1`, so
         `ε ≡ ε₁ (M)`, `ε ≡ s (4)`, and `ε` odd gives `8 ∣ ε² − 1`. With entry 44's, every squarefree `N`
         (`exists_sq_one_of_sq_eq_sqfree`, via `exists_odd_sqfree_of_even`), so `sDefect_congr` needs only
         `Squarefree N`.
      2. Class sums (`classSum_eq_zero_two_mul`): for `b` odd and `v` prime to `M`, `a = Mb − 8v` is prime to `8M`
         and `e(−aμ²/8M) = e(−bMμ²/8M)·e(vμ²/M)`; so `F_b(s) = Σ_{μ² ≡ s (M)} e(−bMμ²/8M) X(μ)` satisfies the
         hypothesis of entry 44 step 2 at `M`, and vanishes.
      3. Rank lemma (`rank_two_mul`): `e(−5Mμ²/8M) = (−1)^μ e(−Mμ²/8M)`, so `F₁ ∓ F₅` keep the odd or the even
         `μ`. Odd `β`: every odd `μ` with `M ∣ μ² − β²` has `8M ∣ μ² − β²` (odd squares), so `X(β) = 0` by the
         count. Even `β`: reindex `F₁ + F₅` by `μ ↦ μ + N` and add; the terms become `[M ∣ μ² − β²]·2Q(μ)` with
         `Q(μ) = e(−Mμ²/8M)(X(μ) − X(μ + N))`, using `e(−M(μ + N)²/8M) = −(−1)^μ e(−Mμ²/8M)`
         (`phase4N_val_add_natCast`). `Q` is constant on even `μ` of the class: `Q(μ + N) = Q(μ)`, and `μ ≡ β (4)`
         gives `X(μ) = X(β)`, `X(μ + N) = X(β + N)`. So `Q(β) = 0`. This is all: `X` vanishing on odd `μ` with
         `X(μ + N) = X(μ)` satisfies every relation (pairs cancel); checked over `𝔽_p` for `M = 3, 5, 15, 21`.
      4. The Gauss sum (`gauss4N_one`): `Σ_{μ mod 2N} e(μ²/4N) = (1 + i)√N` at every `N`, from
         `cpow_eq_gauss4N_mul_thetaAutomorphy` at `γ = (−1 0; 4N −1)`, `τ = i`, and TauCeti's Shimura formula
         `j = ε_d⁻¹ (c/d) √(cz + d)` (`thetaAutomorphy_eq_of_mem_Gamma0`): `ε_{−1} = i`, `(4N/−1) = 1`,
         `cz + d = i`, `√i = e(1/8)` (`sqrt_I_eq_exp`).
      5. Branch (`cpow_half_mul_cpow_half_level`): `(−2Nix)^{1/2}(−2Niw)^{1/2} = (1 + i)√N(−2Niτ)^{1/2}` for
         `xw = −τ`; both square to `4N²τ`, both have positive real part (`Re = √N(Re s − Im s)` on the right).
         Then `sFactorLevel_mul`: `(1 + i)√N C(x)C(w) = C(τ)`.
      6. The odd-class Gauss sum (`sum_one_sub_neg_one_pow_phase4N`): `Σ_ρ (1 − (−1)^ρ)e((ρ² + 2ρc)/4N) =
         e(−c²/4N)(1 + i)√N(1 + (−1)^c)`, by completing the square twice (`(−1)^ρ = e(−2Nρ/4N)` shifts `c` to
         `c − N`) and `e(−N²/4N) = −1` for `N ≡ 2 (4)`.
      7. `T`-trick (`sDefect_add_shift_eq_zero`), from `X(odd) = 0` and `X(μ + N) = X(μ)` at every point: the
         `u`-law `(h_μ − h_{μ+N})(−1/σ) = C(σ)Σ_κ e(2μκ/4N)(1 − (−1)^κ)h_κ(σ)` and the odd `h_ρ`-law (as
         `(1 − (−1)^ρ)h_ρ(−1/σ) = (1 − (−1)^ρ)C(σ)Σ…`). Route of entry 43: `w = τ − 1`, `y = −1/w`, `x = y − 1`;
         `T` at `−1/τ` (`e(−(μ + N)²/4N) = −e(−μ²/4N)` for even `μ`), the `u`-law at `x`, `T` at `y`, the odd law at
         `w`, `T` at `τ`; swap the sums; step 6 with `c = μ + κ` kills odd `κ`; step 5 gives `C(τ)`; reindex
         `κ ↦ −κ` (`hComp_neg`, `neg_one_pow_val_neg`) turns `e(−2μκ/4N)` into `e(2μκ/4N)`. Result:
         `X_μ + X_{μ+N} = 0` for even `μ`; with `X_{μ+N} = X_μ`, all defects vanish (`sDefect_eq_zero_two_mul`).
    - Calibration: before the proof, a float check of steps 4 and 6 (`N ≤ 12`, `M ∈ {1, 3, 5, 7, 15}`) and an exact
      check over `𝔽_p` that the relations' kernel on class functions has the dimension of step 3, scratch only;
      the isomorphism at `N = 6, 10` is in `scripts/numerics/s72_plus_space_composite.py`.
    - Pitfalls:
      - `rw [hNM]` (`N = 2 * M`) fails in goals containing `μ.val` for `μ : ZMod (2 * N)` (motive not type
        correct); rewrite the cast `(N : ℤ) = 2 * M` instead.
      - `omega` rejects `M * t`; `generalize (m : ℤ) + M * t = w at e` first.
      - `rw [← Finset.mul_sum]` before `Finset.sum_comm`: pull the constant out of the outer sum first, then swap.
      - A `set C := sFactorLevel N k` blocks `rw` with lemmas about `sFactorLevel N k τ`; state the needed
        equation as a `have` about `C τ` (accepted by defeq).

46. The image at index four, and a framework for non-squarefree index (`Siegel/PlusSpaceComponents.lean`,
    `Siegel/PlusSpaceFricke.lean`, `Siegel/PlusSpaceLevelFour.lean`; 5 Dec 2026; GENUS-TWO-GOALS P2 stage 4 (i),
    STRUCTURES 1.43). `J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))` for even `k ≥ 4`; at `N = 4` the only involution is
    `μ ↦ −μ`, so this is all of `J^cusp`.
    - Why entries 44–45 stop: mod 16 the squares of `μ mod 8` form the classes `{0, 4}`, `{±1}`, `{±2}`, `{±3}`.
      The class `{0, 4}` holds two `±`-orbits, so `h` gives only `F₀ + F₄` and the inverse cannot be `c(D)/m`.
    - Plan: build `φ` from any even family of components with the right class sums, and prove its `S`-law by
      an `S²` argument that needs only class sums of the defect, plus one finite separation property of `ℤ/2N`.
      1. Components (`CompData N`, `comp`, `jacobiFun`, `toJacobiForm`): an even family `b_μ(D)` on `ZMod (2N)`
         supported on `D ≡ −μ² (4N)`, `D > 0`, gives `F_μ(σ) = Σ_D b_μ(D)e(Dσ/4N)` and `φ = Σ_μ F_μθ_μ`; the
         `T`-law and elliptic law come from the support, the `S`-law (`SLaw`) is the hypothesis
         `F_μ(−1/σ) = C(σ)Σ_ν e(μν/2N)F_ν(σ)`, `C(σ) = σ^k(−2Niσ)^{−1/2}` (`jacobiFun_S`). Then
         `c*(φ)(D) = Σ_{μ² ≡ −D} b_μ(D)` (`cStar_jc`). Conversely every Jacobi cusp form is `toJacobiForm` of its
         own components (`CompData.ofJacobi`, `CompData.sLaw_ofJacobi`).
      2. `S² = −1` on defects (`sDefectOf_neg_inv`): for an even family `G`, the defect
         `X(σ) = G(−1/σ) − C(σ)·SG(σ)` (`sDefectOf`, `S = zFourier N` the finite Fourier transform with
         `S² = 2N·(μ ↦ −μ)`, `sum_phase4N_mul_phase4N`) satisfies `X(−1/σ) = −C(−1/σ)·SX(σ)`, since
         `C(σ)C(−1/σ)·2N = 1` (`sFactorLevel_mul_neg_inv`, from the branch identity
         `(−2Niσ)^{1/2}(−2Ni(−1/σ))^{1/2} = 2N`, `cpow_half_mul_cpow_half_neg_inv`).
      3. The `S²` argument (`eq_zero_of_classSum_of_fourier`, `sDefectOf_eq_zero`): if the class sums
         `Σ_{μ² ≡ μ₀² (4N)} X_μ(σ)` (`sqClassSum`) vanish at every `σ`, then at `−1/σ` they vanish too, so the class
         sums of `SX(σ)` vanish. `SepProperty N` (an even vector with vanishing class sums and vanishing transformed
         class sums is zero) then gives `X = 0`.
      4. Class sums of the defect (`sum_phase4N_sDefectOf_eq`, `sum_sDefectOf`): the twisted sums
         `Σ_μ e(−aμ²/4N)G_μ` are those of `h` (they read off `qser h` at `(σ + t)/4N`, `qser_cStar_add_div`), so for
         `a` prime to `4N` the defect relations transfer from `h`'s `Γ₀(4N)` law as in entry 42. The `a = 0`
         relation `Σ_μ X_μ = 0` is not in `Γ₀(4N)`; it holds when `G₀(−1/σ) = C(σ)Σ_ν G_ν(σ)`, which is where the
         Fricke component comes in.
      5. The Fricke component (`PlusSpaceFricke.lean`, every `N`): `F₀(σ) = h(−1/4Nσ)/(2N·C(σ))`
         (`frickeComp`). It has period 1 (`frickeComp_add_one`: the law of `h` at `γ = (−1 0; 4N −1)` (via
         `gammaLevel`) evaluated at `−1/σ − 1`, with `sFactorLevel_mul`), it decays at `i∞` (`tendsto_frickeComp`:
         `‖F₀(σ)‖²` is a constant times `h`'s cusp quantity at `S` evaluated at `4Nσ`, `norm_frickeComp_sq`), so it has a
         `q`-expansion with zero constant term (`frickeCoeff`, `hasSum_frickeCoeff`, `frickeCoeff_zero`, from
         Mathlib's `UpperHalfPlane.hasSum_qExpansion`). In the `D`-grading its coefficients sit at `D ≡ 0 (4N)`
         (`frickeFamily`, `frickeComp_eq_qser`). If `φ` exists, this is its `F₀` (the `S`-law at `μ = 0` and
         `Σ_ν F_ν(σ) = h(σ/4N)`).
      6. `N = 4` (`PlusSpaceLevelFour.lean`): the family `F₀ = ` Fricke, `F₄ = 2h₀ − F₀`, `F_μ = h_μ` otherwise
         (`fourFamily`, `fourComp`) has the class sums of `h` (`cStar_fourComp`). The relations at `a = 1, 9, 3, 11`,
         `Σ_μ e(−aμ²/16)X_μ = (X₀ + X₄) + 2e(−4a/16)X₂ + 2e(−a/16)(X₁ − X₃)` (`sum_phase4N_four_odd`), and `Σ_μ X_μ = 0`
         give `X₀ + X₄ = X₁ = X₂ = X₃ = 0` (`classSums_four`), i.e. every class sum vanishes.
      7. `SepProperty 4` (`sepProperty_four`): vanishing class sums leave `x = (x₀, 0, 0, 0, −x₀, 0, 0, 0)`, whose
         transform is `x₀(1 − (−1)^ν)`, with class sum `4x₀` on `{±1}`. So `x = 0`.
      8. Injectivity at any `N` with `SepProperty N` (`CompData.comp_eq_of_cStar_eq`, `toFun_eq_of_cStar_eq_of_sep`):
         two Jacobi cusp forms with the same `h` have component differences with vanishing class sums that satisfy
         the `S`-law, so the core of step 3 applies to the difference. With `sepProperty_four`:
         `toFun_eq_of_cStar_eq_four`, and the round trips `toPlusCuspFormLevel_fourComp_coeff`,
         `toJacobiForm_toPlusCuspFormLevel_four`, `exists_jacobiForm_of_plusCuspFormLevel_four`.
    - Calibration: `scripts/numerics/s72_plus_space_composite.py` (`dim J^cusp_{10,4} = dim S⁺_{19/2}(Γ₀(16)) = 2`,
      `φ ↦ h` onto). Scratch float checks (not committed, nothing asserted), on even vectors of `ℤ/2N`:
      - `SepProperty N` holds at `N = 1, …, 5, 8, 9, 16, 25, 27` and fails at `N = 6, 12, 18, 36` (the
        `W`-anti-invariant vectors survive). Restricted to `W`-invariant vectors it holds at `N = 6, 12, 18, 20` and
        fails at `N = 36, 72, 100`.
      - The class sums of the defect: at `N = 4` the unit relations leave `X₁ = X₃` free, and the `a = 0` relation
        closes it (step 6). At `N = 8, 9, 12, 25, 27, 36` the unit relations and `a = 0` still leave `2, 1, 1, 3, 5, 6`
        class sums free, so those indices need more relations (other cusps of `Γ₀(4N)`).
    - Open: `N = 9`, `p²`, `8`, `12`, … (more relations from the other cusps, and Fricke-type components for the
      classes with several orbits; `SepProperty` holds at prime powers checked, and in a `W`-invariant form at
      `12, 18, 20`); `N = 36, 72, 100` (the `S²` argument alone does not reach them).
    - Pitfalls:
      - Inline `⟨m, by omega⟩` proofs of `Even k` inside a big term hit `whnf` timeouts; take `hk : Even k` as an
        explicit argument.
      - `simp` does not evaluate membership in `ZMod` finsets; `rw [show Finset.univ = {0, …, 7} by decide]` and a
        chain of `Finset.sum_insert (by decide)`.
      - `open UpperHalfPlane` makes `I` ambiguous; qualify `UpperHalfPlane.atImInfty`, `UpperHalfPlane.ofComplex`.
      - `DifferentiableAt.comp` needs `(g := qser H.coeff) (f := …)` explicitly.
      - `field_simp` left mismatched normal forms in the norm identities; `div_mul_cancel₀`, `mul_right_cancel₀` and
        `eq_div_iff` by hand.

47. Kohnen's count: `dim J^cusp_{k,1} = dim S_{2k−2}` and `dim S⁺_{k−½}(Γ₀(4)) = dim S_{2k−2}` (`Siegel/JacobiDimEq.lean`,
    `Siegel/KohnenPlusDimension.lean`, 5 Dec 2026). Stage 5 (a) of GENUS-TWO-GOALS.
    - Product with a level-one form (`jmul`, `hasSum_jmul`, `jmul_mem`): for `g = Σ a(m)qᵐ ∈ M_j` and `d` in
      `jacobiCuspCoeffs k`, `g·φ` has coefficient `d′(N) = Σ_{m ≤ N} a(m)·d(N − 4m)`, since `qᵐ·q^{n}ζʳ` keeps
      `4n − r²` shifted by `4m`. Cauchy product of two absolutely summable families (`summable_mul_of_summable_norm`,
      `HasSum.mul`), reindexed by `((n, r), m) ↦ (m, (n − m, r))`, then summed on fibres (`HasSum.prod_fiberwise`);
      the fibre sum is finite because `d` vanishes at `D ≤ 0`. The `S`-law of `g·φ` is the product of the two
      `S`-laws (`modularForm_ofComplex_S`). So `(g, g′) ↦ gφ_{12,1} + g′φ_{10,1}` is a linear map
      `M_{k−12} × M_{k−10} → jacobiCuspCoeffs k` (`jacobiPair`).
    - Injectivity by Taylor coefficients at `z = 0` (`jAfin`, `jBfin` = `χ₀`, `χ₂`): both are multiplicative,
      `χ(gφ) = g·χ(φ)` as Cauchy products (`jAfin_jmul`). Leading terms: `χ₀(φ₁₂) = 12q + …` (from `d(3) = 1`,
      `d(4) = 10`); `χ₀(φ₁₀) = 0` because `ϑ(τ, 0) = 0` (terms `n` and `−1 − n` cancel); `χ₂(φ₁₀) = −8π²q + …`.
      If `gφ₁₂ + g′φ₁₀ = 0`, then `χ₀` gives `g·χ₀(φ₁₂) = 0`, so `g = 0` by a leading-term induction
      (`eq_zero_of_conv_eq_zero`: `A(n) = 0` for `n ≤ 0`, `A(1) ≠ 0`, every convolution zero, so every `a(m) = 0`);
      then `χ₂` gives `g′ = 0` the same way.
    - Dimension: the upper bound `dim J^cusp_{k,1} ≤ dim S_k + dim S_{k+2}` was `JacobiDimBound.lean`; injectivity
      gives `≥`, with `dim M_{k−12} = dim S_k` and `dim M_{k−10} = dim S_{k+2}` from Mathlib's level-one formula
      (`ModularForm.dimension_level_one`, `levelOne_neg_weight_rank_zero`, `CuspForm.discriminantEquiv`). Then
      `dim S_k + dim S_{k+2} = dim S_{2k−2}` by the explicit level-one count (`finrank_jacobiCuspCoeffs_eq_cuspForm`).
      Equal dimensions make `jacobiPair` bijective: the structure theorem.
    - Plus space (`KohnenPlusDimension.lean`): for `d ∈ jacobiCuspCoeffs k`, the theta components
      `b_μ(D) = d(D)` (`D ≡ −μ² mod 4`) form a `CompData 1` (`discComp`), whose `S`-law follows from the `S`-law of
      the function by independence of `θ_{1,0}`, `θ_{1,1}` (`discComp_sLaw`); `CompData.toJacobiForm` then gives a
      `JacobiForm k 1`, and stage 2's `toPlusCuspForm` a plus cusp form with coefficient `d`. Conversely stage 2's
      `discPart_mem_jacobiCuspCoeffs`. So `jacobiCuspCoeffs k` is the coefficient space of `S⁺_{k−½}(Γ₀(4))`
      (`mem_jacobiCuspCoeffs_iff_plus`, `k = 2m ≥ 4`), of dimension `dim S_{2k−2}` (`finrank_plusCuspCoeffs`).
    - Classical: Eichler–Zagier Theorem 3.5 and §9 (the structure theorem, `J_{k,1} ≅ M⁺_{k−½}`); Kohnen (1980)
      (`M⁺_{k+½}(Γ₀(4)) ≅ M_{2k}` as Hecke modules) `[memory]`. Our links: the count by Taylor coefficients `χ₀`,
      `χ₂` and the leading-term induction, and the plus space reached through theta components (stages 2–3).
      Not here: Hecke equivariance (stage 5 (b)) and Shimura's correspondence of eigenvalues (5 (c)).
    - Pitfalls:
      - `hG.mul hF (summable_mul_of_summable_norm …)` hit a `whnf` timeout; `set` the two families and pass
        `(f := …) (g := …)` explicitly.
      - `convert hasSum_sum_of_ne_finset_zero …` leaves `(SummationFilter.unconditional ℕ).LeAtTop`; `infer_instance`.
      - `ring` silently falls back to `ring_nf` (an info message with no location); find it by replacing `ring` with
        `ring1` in a scratch copy, then rewrite the exponent explicitly.
      - Theorems named `CompData.X` make `jc` resolve to `CompData.jc`; use names outside the namespace (`discComp`).
      - `ModularGroup.denom_S` (not `denom_S`); `Complex.exp_natCast_mul` (not the deprecated `exp_nat_mul`).

## `χ₁₀` vanishes to order exactly two on the diagonal (4 Dec 2026)

File `tau-track/TauTrack/SiegelDiagonal/OrderTwo.lean`. Notation: `φ_c(τ, z) = fjCoeff F c τ z`,
`b(M) = πi(M₀₁ + M₁₀)`, so `∂_z fjTerm = b·fjTerm`.

1. **Termwise derivatives in `z`.** On `|Im w| < R` each term is bounded by
   `|a(M)|·|b|^j·e^{−πM₀₀ Im τ}·e^{π|M₀₁+M₁₀|R}`, summable for `j ≤ 2` because
   `x^j e^{xR} ≤ e^{x(R+2)} ≤ e^{x(R+2)} + e^{−x(R+2)}` and the right side is the norm of the series at
   `z = ±(R+2)i` (`summable_fjCoeff`). Mathlib's `hasSum_deriv_of_summable_norm` twice gives
   `∂_z²φ_c(τ, z) = Σ a(M) b(M)² fjTerm M τ z`; `differentiableOn_tsum_of_summable_norm` gives that
   `φ_c(τ, ·)` and `∂_zφ_c(τ, ·)` are entire.
2. **Weight `k + 2`.** Put `ψ_c(τ) = ∂_z²φ_c(τ, 0)`. If `φ_c(·, 0) = 0`, differentiate the Jacobi law
   `φ_c(γτ, z/D) = D^k e^{πic·rz²/D} φ_c(τ, z)` (`D = rτ + s`) twice at `z = 0`: the left side gives
   `ψ_c(γτ)/D²`; on the right `E = e^{πic·rz²/D}` has `E(0) = 1`, `E′(0) = 0`, so only `D^k ψ_c(τ)`
   survives (the term `κ·φ_c(τ, 0)` vanishes). So `ψ_c(γτ) = D^{k+2} ψ_c(τ)`.
3. **Evenness.** `γ = −I` gives `φ_c(τ, −z) = (−1)^k φ_c(τ, z)`; for even `k` the first derivative at
   `z = 0` vanishes.
4. **Holomorphy and decay of `ψ_c`.** `ψ_c(τ) = Σ a(M) b² e^{πiM₀₀τ}`; on `Im τ > T` the terms are
   bounded by their values at `Im τ = T` (`M₀₀ ≥ 0` when `a(M) ≠ 0`), so `ψ_c` is holomorphic; for a cusp
   form `M₀₀ ≥ 1`, so `|ψ_c(τ)| ≤ e^{−π(Im τ − 1)}·S` and `ψ_c → 0` at `i∞`. Hence
   `ψ_c ∈ S_{k+2}(SL₂(ℤ))` (`psiCusp`).
5. **`χ₁₀`.** `chiTen` is a cusp form (`chiTen_isCusp`: coefficients vanish unless `n > 0` and
   `4nm − r² > 0`). With `k = 10`, `ψ_c = λ_c Δ`. For `c = 2` (index 1, `φ_{10,1}`): regroup the series as
   `Σ_n (Σ_r A(n, r, 1)(2πir)²) qⁿ`; the `q¹` coefficient is `−4π²(A(1,1,1) + A(1,−1,1)) = −8π²`
   (`A(1, ±1, 1) = c₀(3) = 1`, `A(1, r, 1) = 0` for `|r| ≥ 2`). Uniqueness of `q`-expansions
   (`qExpansion_coeff_unique`) and `τ(1) = 1` give `λ₂ = −8π²`. So
   `φ_{10,1}(τ, 0) = 0`, `∂_zφ_{10,1}(τ, 0) = 0`, `∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ) ≠ 0`.

## `11.4.a.a ≡ E₄` modulo the prime `(61, √3 − 8)` (4 Dec 2026)

Setting: `g = η(z)²η(11z)² = q − 2q² − q³ + 2q⁴ + …` (`eta11Form`, weight 2), `E₂* = E₂(z) − 11E₂(11z)
= −10 − 24∑σ*(n)qⁿ` with `σ*(n) = σ(n) − 11σ(n/11)` (TauCeti's `correctedE2 11`), `E₄(z)`, `E₄(11z)`
(Mathlib's `E₄`, TauCeti's `levelRaise`). All on `Γ₀(11)`; Sturm's bound for weight 4 is
`4·12/12 = 4` (TauCeti's `eq_of_sturm_bound`, used as in `LevelEleven/Dimension.lean`).
Numerics: `scripts/numerics/s73_eleven_four_mod61.py` (integer asserts to `n = 400`).
1. **The weight-4 identity.** `61·E₂*² = 50·E₄(z) + 6050·E₄(11z) + 8064·g² − 1728·g·E₂*`.
   Both sides lie in `M₄(Γ₀(11))`; compare `q⁰, …, q⁴` (products by `PowerSeries.coeff_mul`).
2. **Integer coefficients.** With `G₂(n)`, `GE(n)`, `EE(n)` the integer convolutions of the
   coefficients of `g·g`, `g·E₂*`, `E₂*·E₂*`, step 1 reads, for `n ≥ 1`,
   `61·EE(n) = 12000σ₃(n) + 1452000σ₃(n/11) + 8064G₂(n) − 1728GE(n)`.
3. **An integral basis from the mod-5 congruence.** `h = (6g² − gE₂*)/10` has integer
   coefficients: `6G₂ − GE = 6G₂ + 10g + 24·(g ⋆ σ*)` is even, and modulo 5 it is
   `G₂ − g ⋆ σ* = g ⋆ (g − σ*) ≡ 0`, by `a_n(g) ≡ σ*(n) (mod 5)` (`newform11_modEq_sigmaStar`,
   `ElevenFive/Congruence.lean`). So the weight-2 Eisenstein congruence of `11a` makes the weight-4
   lattice integral. `h = q + q² − q³ − 4q⁴ + q⁵ − 13q⁶ + …`.
4. **The newform.** `f = h + √3·g² = q + (1 + √3)q² + (−1 − 4√3)q³ + …` (LMFDB 11.4.a.a, one
   embedding; `S₄(Γ₀(11))` is the Galois orbit `{f, f^σ}`, `T₂` has `λ² − 2λ − 2`).
5. **The congruence.** Reduce `ℤ[√3] → 𝔽₆₁`, `√3 ↦ 8` (`8² = 64 ≡ 3`). Then
   `17280·(h(n) + 8G₂(n)) = 61·(EE(n) + 2304G₂(n)) − 12000σ₃(n) − 1452000σ₃(n/11)` by steps 2–3,
   and modulo 61 (`17280 ≡ 17 ≡ −12000`, `1452000 ≡ 17`, and `121 ≡ −1`):
   `a_n(f) ↦ h(n) + 8G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)` for every `n ≥ 1`.
   Classical reading: the Eisenstein series `(E₄(z) − E₄(11z))/240` has `U₁₁`-eigenvalue `11³ ≡ −11`, and
   `61 = (11⁴ − 1)/240 = (11⁴ − 1)·|B₄|/8`; at weight 2 the same expression `(11² − 1)/24 = 5` is
   Mazur's Eisenstein prime for `11a` (sources in `docs/LATTICE-WALKS.md` §1).
   Since `a₁₁(f) = −11·ε₁₁` must be `≡ −11`, the Atkin–Lehner sign is `ε₁₁ = +1`, the root number is
   `+1`.
6. **Eigenform.** `T₂f = (1 + √3)f` by Sturm (coefficients up to `q⁸`); every `T_n` commutes with
   `T₂`, and the `(1 + √3)`-eigenspace of `T₂` is a line once `dim S₄(Γ₀(11)) = 2`; that dimension by
   division: a cusp form `F` of weight 4 over `g` (no zeros in `ℍ`, order one step at each cusp) is
   in `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg`, the S52 `EtaPairEigen` argument with weights `4 − 2`. Write
   `Tₙf = x f + y f^σ` (`f^σ = f_{−√3}`); applying `T₂` gives `y(1 − √3 − (1 + √3)) = 0`, so `y = 0`,
   and `x = a₁(Tₙf) = a_n(f)`. Done 4 Dec 2026 (`EisensteinCongruences/ElevenFourEigen.lean`).
7. **Fricke sign and root number.** `E₂(−1/u) = u²E₂(u) − (πi/ζ(2))u` (Mathlib, `E2_slash_action` at
   `S`); in `E₂*(−1/(11z)) = E₂(−1/(11z)) − 11E₂(−1/z)` the linear terms cancel:
   `E₂*(−1/(11z)) = −11z²E₂*(z)`, the law of `g` (`eta11_frickeGL_smul`). So every `F ∈ S₄(Γ₀(11))`
   has `F(−1/(11z)) = 121z⁴F(z)`, the normalized Fricke operator (`11^{−1}` times the weight-4 slash
   by `(0 −1; 11 0)`) fixes `F`, and TauCeti's functional equation gives `Λ₁₁(4 − s) = i⁴Λ₁₁(s)`.
   Done 4 Dec 2026 (`EisensteinCongruences/ElevenFourFricke.lean`). With `k = 3` odd and sign `+1`, neither holomorphic
   Saito–Kurokawa lift exists at level 11 (Schmidt 2007, via Berger–Klosin §4.2).

## `5.4.a.a ≡ E₄` modulo 13 (4 Dec 2026)

Setting: `f = η(z)⁴η(5z)⁴ = q − 4q² + 2q³ + 8q⁴ − 5q⁵ − …` (S52's `etaPairCuspForm 5 4`, LMFDB
5.4.a.a), `E₂* = E₂(z) − 5E₂(5z) = −4 − 24∑σ*(n)qⁿ` with `σ*(n) = σ(n) − 5σ(n/5)` (TauCeti's
`correctedE2 5`), `E₄(z)`, `E₄(5z)`. All on `Γ₀(5)` (index 6); Sturm's bound for weight 4 is
`4·6/12 = 2`, so `q⁰, q¹, q²` decide every identity. `dim M₄(Γ₀(5)) = 3`, `dim S₄(Γ₀(5)) = 1`
(S52's `finrank_cuspForm_etaPair`), so here no integral-basis step is needed.
Numerics: `scripts/numerics/s73_five_four_mod13.py` (integer asserts to `n = 400`).
1. **The character is trivial.** The character of `η⁴(z)η⁴(5z)` on `Γ₀(5)` is
   `d ↦ (−1/d)⁴(5/d)⁴ = 1` (S52's `etaPairChar_apply`; each Kronecker symbol is `±1` for `d`
   prime to 5), so `f ∈ S₄(Γ₀(5))` (TauCeti's `cuspFormCharSpaceOneEquiv`).
2. **The weight-4 identity.** `13·E₂*² = 8·E₄(z) + 200·E₄(5z) + 576·f`: compare `q⁰` (`208 = 8 + 200`),
   `q¹` (`13·192 = 1920 + 576`), `q²` (`13·1152 = 17280 − 2304`).
3. **The congruence.** For `n ≥ 1`, `576·a_n(f) = 13·EE(n) − 1920σ₃(n) − 48000σ₃(n/5)`; modulo 13
   (`576 ≡ 4`, `−1920 ≡ 4`, `−48000 ≡ −4`, and 4 is a unit): `a_n(f) ≡ σ₃(n) − σ₃(n/5) (mod 13)`.
   Classical reading: `13 = numerator of (5⁴ − 1)/240 = 13/5`, Dummigan–Fretwell's `(p, k) = (5, 4)`;
   `25 ≡ −1 (mod 13)` as `121 ≡ −1 (mod 61)` at level 11, and `a₅(f) = −5 ≡ 5³ (mod 13)`.
   Steps 1–3 done 4 Dec 2026 (`EisensteinCongruences/FiveFourCongruence.lean`, `congruence13`).
4. **Eigenform.** Every Hecke operator preserves the line `S₄(Γ₀(5)) = ℂf` (S52's
   `heckeT_prime_etaPairCuspForm`).
5. **Fricke sign and root number.** `η(−1/u)² = −iuη(u)²` at `u = 5z` and `u = z` gives
   `η²(z)η²(5z)` at `−1/(5z)` equal to `−5z²·η²(z)η²(5z)`; squaring, `f(−1/(5z)) = 25z⁴f(z)`. The
   normalized Fricke operator (`5^{−1}` times the weight-4 slash) fixes `f`; `Λ₅(4 − s) = i⁴Λ₅(s)`,
   root number `+1` (consistent with `a₅ = −5 = −5^{k/2−1}·ε₅`). Done 4 Dec 2026
   (`EisensteinCongruences/FiveFourFricke.lean`).

## The Galois side of the congruences: `ρ̄^{ss} ≅ 1 ⊕ χ̄³` at levels 5 and 11 (4 Dec 2026)

Setting: a finite Galois `L/ℚ` containing a primitive `ℓ`-th root of unity `ζ`; `χ̄ : Gal(L/ℚ) → 𝔽_ℓˣ`
by `g(ζ) = ζ^{χ̄(g)}` (Mathlib's `IsPrimitiveRoot.autToPow`); `E = 1 ⊕ χ̄³` on `𝔽_ℓ²`, the diagonal
matrices `diag(1, χ̄(g)³)`. A representation `ρ` of `Gal(L/ℚ)` on a finite-dimensional `𝔽_ℓ`-space
satisfies the **Frobenius condition** for `(a, S)` if at every prime `𝔭` of `ℚ` with norm `q ∉ S`,
unramified in `L`, every arithmetic Frobenius `σ` at a prime above `𝔭` has
`charpoly ρ(σ) = X² − ā_q X + q³`. (Deligne's `ρ̄_f` for `f` of weight 4, reduced at `λ`, factors
through such an `L` and satisfies it with `S = {ℓ, N}`; that existence is cited, not formalised.)
1. **Frobenius on `ζ`.** At `𝔭 ∤ ℓ`, a Frobenius `σ` has `χ̄(σ) = q` (TauCeti's
   `IsArithFrobAt.autToPow_eq_absNorm`); the norm of a prime of `𝓞 ℚ` is a rational prime
   (`Rat.HeightOneSpectrum.prime_absNorm_asIdeal`).
2. **The Eisenstein shape.** If `ā_q = 1 + q³` (the congruences `congruence13`, `congruence61` at
   `n = q` prime, `σ₃(q) = 1 + q³`), then `X² − ā_q X + q³ = (X − 1)(X − χ̄(σ)³)`.
3. **Chebotarev.** For any `g`, the primes whose Frobenius class is `[g]` form an infinite set
   (TauCeti's `infinite_frobeniusPrimeSet`); remove the finitely many with norm in `S` (the norm is
   injective on the primes of `𝓞 ℚ`, `Rat.HeightOneSpectrum.absNorm_asIdeal_injective`) and take `𝔭`
   in what remains, with `g` itself a Frobenius at some `Q | 𝔭`
   (`exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk`). By 1–2,
   `charpoly ρ(g) = (X − 1)(X − χ̄(g)³) = charpoly E(g)` for **every** `g`.
4. **Brauer–Nesbitt.** Equal characteristic polynomials at every element give `ρ^{ss} ≅ E^{ss}`
   (TauCeti's `nonempty_equiv_semisimplification_iff_charpoly_eq`, any field). `E` is a sum of two
   lines (TauCeti's `ofLinearCharacter`), so it is semisimple and `E^{ss} ≅ E`: **`ρ^{ss} ≅ E`**.
5. **Witness and converse.** `E` itself satisfies the Frobenius condition (steps 1–2). Conversely, if
   `ρ^{ss} ≅ E` then `ρ` has the characteristic polynomials of `E` everywhere, so it satisfies the
   condition. Under the congruence, the Frobenius condition is **equivalent** to `ρ^{ss} ≅ 1 ⊕ χ̄³`.

Done in Lean, standard axioms only (`EisensteinCongruences/EisensteinGalois.lean`): `charpoly_eq_of_frobCondition`
(steps 1–3), `frobCondition_eisRep` (witness), `frobCondition_iff` (steps 4–5), `heckePoly_five`,
`heckePoly_eleven`, and the two instances `five_four_galois` (`ℓ = 13`, `S ∋ 5, 13`) and
`eleven_four_galois` (`ℓ = 61`, `ā_n = h(n) + 8G₂(n)`, `S ∋ 11, 61`).

## Ribet's lemma by the lattice walk (5 Dec 2026)

TauCeti already proves Ribet's lemma in Ribet's form (`TauCeti.exists_stable_lattice_nonsplit_reduction`,
Invent. Math. 34 (1976) Prop. 2.1): distinct residual characters, a compact group, a henselian
coefficient ring, and a proof that diagonalises one `ρ(g₀)` with `χ(g₀) ≠ ψ(g₀)` by Hensel's lemma.
The route here walks along the lattices instead, as in Bellaïche's generalisation (Rend. Sem. Mat.
Univ. Padova 109 (2003)). It needs no second character value, no topology and no completeness.

Setting: `O` a DVR with uniformiser `ϖ`, `G` a monoid, `ρ : G → M₂(O)` multiplicative with
`ϖ | c_g` (the reduction is upper triangular, `ρ̄ = (ā b̄; 0 d̄)`), and `b·E₀₁ ∈ O-span ρ(G)` for some
`b ≠ 0` (true when `K[ρ(G)] = M₂(K)`, that is, `ρ ⊗ K` absolutely irreducible).
1. **The defect quadratic.** `Q_g(Y) = b_g + Y(a_g − d_g) − c_g Y²`. The line `(Y, 1)` is stable under
   `ρ(g)` iff `Q_g(Y) = 0`. `Q` is `O`-linear in the matrix, and `Q_{E₀₁} = 1`.
2. **The lattices `P_{n,Y} = (ϖⁿ Y; 0 1)`.** `P⁻¹ρ(g)P = (a − Yc, Q_g(Y)/ϖⁿ; ϖⁿc, cY + d)`. It is
   integral iff `ϖⁿ | Q_g(Y)` for every `g` ("`Y` is good at depth `n`"). Its reduction is upper
   triangular with the same diagonal `ā, d̄`, since `ϖ | c`.
3. **Split ⇒ go one step deeper.** The reduction `(ā β̄; 0 d̄)` is split iff `β̄ = x̄(d̄ − ā)` for one
   `x̄ ∈ k` (conjugate by `(1 x̄; 0 1)`). Then `Q_g(Y + ϖⁿx) = ϖⁿ(β_g + x(a′ − d′)_g − ϖⁿc_g x²)`, which
   is divisible by `ϖⁿ⁺¹`. So `Y + ϖⁿx` is good at depth `n + 1`.
4. **The walk stops.** If `Y` is good at depth `n`, then `ϖⁿ | Q_M(Y)` for all `M` in the `O`-span of
   `ρ(G)` (the condition defines a submodule). Hence `ϖⁿ | Q_{bE₀₁}(Y) = b`. Since `b ≠ 0`, depth
   `v(b) + 1` is never reached, so some lattice `P_{n,Y}` has non-split reduction.
5. **The other order.** `P₀ = (0 1; ϖ 0)` turns `ρ` into `(d, c/ϖ; ϖb, a)`, still upper triangular
   mod `ϖ`, with the diagonal swapped. The span condition transfers through `M ↦ adj(P₀)·M·P₀`
   (`E₁₀ ↦ −E₀₁`), so step 4 applies with `b·E₁₀` in place of `b·E₀₁`.
6. **Witnesses.** The Iwahori monoid `{M : ϖ | M₁₀}` satisfies every hypothesis. The principal
   congruence monoid `{M ≡ 1 mod ϖ}` does too, and there both residual characters are trivial, so
   it is a case Ribet's form does not cover.

Done in Lean, standard axioms only (`LatticeWalks/RibetWalk.lean`): `defect_eq_zero_iff` (1), `conj_walkRep`
(2), `good_succ` (3), `pow_dvd_of_good`, `exists_good_not_split` (4), `ribet_lemma`, `ribet_lemma_swap`
(5), `ribet_lemma_both`, `exists_smul_mem_span_of_span_eq_top`, `ribet_lemma_of_span_eq_top`,
`resSplit_iff`, `iwahori_hyps`, `principal_hyps`, `principal_ribet` (6). From a residual stable line
`k v` with character `χ`: a shear `(1 0; y 1)` (`ȳ = v₁/v₀`) or the flip `(0 1; 1 0)` (`v₀ = 0`) gives
triangular reduction with `χ` in the corner (`exists_triangular`). Full rank transfers with
`b ↦ b·det(P)²` (`fullRank_conj`, through `adj(P)·P M adj(P)·P = det(P)²M`). Then
`ribet_lemma_of_stable_line` gives both orders. Bellaïche's paper is
Rend. Sem. Mat. Univ. Padova 109 (2003), 45–62 (checked on Numdam, 5 Dec 2026).

## Ribet's lemma for the Siegel parabolic (5 Dec 2026)

The walk of the previous section, with matrices in place of numbers. Setting: `O` a DVR, `G` a
monoid, `ρ : G → M_{n⊕m}(O)` with blocks `(A B; C D)` and `C̄ = 0`. For the symplectic case
`n = m = l`, `ρᵀJρ = νJ` with `ν` unit valued, and `2 ≠ 0` in `k`.
1. **The Riccati defect.** `R_M(Y) = B + AY − YD − YCY`. The graph of `Y` is `M`-stable iff
   `R_M(Y) = 0`, the fixed-point equation of `Z ↦ (AZ + B)(CZ + D)⁻¹`. `R` is linear in `M`, and
   `R_{(0 E; 0 0)} = E`.
2. **The lattices `P = (ϖᵉ·1 Y; 0 1)`.** `P⁻¹MP = (A − YC, R/ϖᵉ; ϖᵉC, CY + D)`. It is integral iff
   `ϖᵉ ∣ R_g(Y)` for every `g`. Its reduction keeps `C̄ = 0` and the diagonal blocks `Ā, D̄`.
3. **Split ⇒ one step deeper.** Every complement of `kⁿ ⊕ 0` is a graph `graph X̄`. It is stable iff
   `β̄ + Ā′X̄ − X̄D̄′ = 0` (a Sylvester equation). Then
   `R(Y + ϖᵉX) = ϖᵉ(β + A′X − XD′) − ϖ²ᵉXCX`, which is divisible by `ϖᵉ⁺¹` since `ϖ ∣ C`.
4. **The walk stops.** `ϖᵉ ∣ R_M(Y)` on the whole `O`-span of `ρ(G)`, so `ϖᵉ ∣ b` when
   `b·(0 E_{ij}; 0 0)` lies in it. This is Ribet's lemma in block form.
5. **Symplectic.**
   - `PᵀJP = ϖᵉJ` iff `Yᵀ = Y`. Then `σ = P⁻¹ρP` satisfies `σᵀJσ = νJ`: cancel `ϖᵉ` in
     `ϖᵉ·σᵀJσ = (Pσ)ᵀJ(Pσ) = (ρP)ᵀJ(ρP) = ν·ϖᵉJ`.
   - The reduction satisfies `ĀᵀD̄ = D̄ᵀĀ = ν̄` and `D̄ᵀβ̄ = β̄ᵀD̄`. So if `X̄` solves step 3's equation,
     so does `X̄ᵀ`: multiply `β̄ + ĀX̄ᵀ − X̄ᵀD̄` on the left by `D̄ᵀ` and use `β̄ᵀ = D̄ᵀX̄ᵀ − X̄ᵀĀᵀ`; `D̄ᵀ`
     is invertible because `ν̄ ≠ 0`.
   - `(X̄ + X̄ᵀ)/2` is then a symmetric solution. A fixed section of `O → k` lifts it to a symmetric
     `X`, so `Y + ϖᵉX` stays symmetric.
   - The walk through symmetric `Y` therefore stops only where no complement is stable at all.
6. **Witness.** The Siegel congruence monoid `{M ∈ Sp₂ₗ(O) : C̄ = 0}` contains `1` and
   `(1 E_{ii}; 0 1)`, so `b = 1` and `ν = 1`.

Done in Lean, standard axioms only (`LatticeWalks/SiegelWalk.lean`):
- step 1: `riccati_eq_zero_iff`, `riccati_single`;
- step 2: `conj_walkFun`, `walkRep`, `walkFun_blocks`;
- step 3: `good_succ_of`, `good_succ`;
- step 4: `pow_dvd_of_good`, `exists_good_not_split` (with a property `Q` carried along the walk),
  `block_ribet`;
- step 5: `latMat_symplectic`, `latMat_symplectic_iff`, `symplectic_of_conj`, `symplectic_blocks`,
  `walkFun_reduced`, `transpose_solves`, `average_solves`, `symplectic_step`, `siegel_ribet`;
- the span hypothesis from `K[ρ(G)] = M(K)`: `exists_smul_mem_span_of_span_eq_top` (any size),
  `block_ribet_of_span_eq_top`, `siegel_ribet_of_span_eq_top`;
- step 6: `siegelMonoid_hyps`, `siegel_ribet_witness`.

Sudarshan (arXiv:2610.19434, abstract read) treats `GSp₂ₙ(ℤ_p)`, `p` odd, through the building, with
extension graphs among multiplicity-free residual factors.

## Ribet's lemma for the Klingen parabolic (5 Dec 2026)

The walk of the Siegel section for a line, with the lattices identified. Setting: coordinates
`(e₀ | W | e_∞)` and the form `J = kForm J₀ 1 = (0 E; −Eᵀ J₁)`, with `E = (0 ⋯ 0 1)`,
`J₁ = (J₀ 0; 0 0)` and `J₀` alternating and unimodular. `ρᵀJρ = νJ`, and the reduction stabilises
`k·e₀`. No `2 ≠ 0` is needed.
1. **The walk is unchanged.** Take `n = {e₀}` and `m = W ⊕ {e_∞}` in `block_ribet`. It gives `e` and
   `Y = (x, z)` with `P = (ϖᵉ Y; 0 1)`, and the walk `τ = P⁻¹ρP` has non-split reduction.
2. **Gram matrix.** `PᵀJP = (0 ϖᵉE; −ϖᵉEᵀ J₁ + YᵀE − EᵀY)`, and `YᵀE − EᵀY = (0 xᵀ; −x 0)`.
3. **Correction.** Let `N = (1 v; 0 1)` with `J₀v = −xᵀ`. Then `EN = E`, `vᵀJ₀ = x` (transpose and use
   `J₀ᵀ = −J₀`), and `xv = vᵀJ₀v = 0` (the diagonal of `J₀` is zero: pair the terms `(i, j)` and
   `(j, i)`). Multiplying out, `Nᵀ(J₁ + YᵀE − EᵀY)N = J₁`. So `P′ = P·(1 0; 0 N)` has
   `P′ᵀJP′ = kForm J₀ ϖᵉ` and `det P′ = ϖᵉ`.
4. **Transport.** `σ = (1 0; 0 N⁻¹) τ (1 0; 0 N)` satisfies `ρP′ = P′σ`. Its Gram relation
   `σᵀ(P′ᵀJP′)σ = ν(P′ᵀJP′)` is formal. A splitting `X̄` for `σ` gives the splitting `X̄N̄⁻¹` for `τ`.
5. **Shape.**
   - The lower-left block of `σ` is `ϖᵉC′` with `C̄′ = 0`.
   - In the `(e₀, ·)` row of `σᵀJ_eσ = νJ_e` every term carries `ϖᵉ`. Cancel it and reduce:
     `ᾱ(ĒD̄) = ν̄Ē`, so `d̄ = 0` and `ᾱδ̄ = ν̄`.
   - For `e ≥ 1` the `(m, m)` block reduces to `D̄ᵀJ̄₁D̄ = ν̄J̄₁`. Its blocks give
     `D̄₀ᵀJ̄₀D̄₀ = ν̄J̄₀`, so `D̄₀ᵀJ̄₀` is invertible, and `D̄₀ᵀJ̄₀c̄ = 0` gives `c̄ = 0`.
6. **Decoupling.** If `D̄ = (D̄₀ 0; 0 δ̄)`, then `β̄ + ᾱX̄ − X̄D̄` with `X̄ = (x̄, z̄)` is
   `(ā + ᾱx̄ − x̄D̄₀, b̄ + ᾱz̄ − z̄δ̄)`. So a split needs both column blocks split.
7. **Witness.** The transvection `(1 E; 0 1)` is the lattice matrix of step 2 with `ϖ = 1`,
   `e = 0` and `Y = E`. There `YᵀE − EᵀY = 0`, so it is symplectic for every `J₀`, and the Klingen
   congruence monoid gives `b = 1`, `ν = 1`.

Done in Lean, standard axioms only (`LatticeWalks/KlingenWalk.lean`):
- step 2: `latMat_gram`;
- step 3: `alt_quad`, `corr_gram`, `paraLat_gram`, `det_paraLat`;
- step 4: `bdiag_conj`, `conj_paraFun`, `similitude_of_conj`, `resSplit_of_bdiag_conj`;
- step 5: `paraFun_blocks`, `kE_row`, `kJ₁_rel`, `para_shape`;
- step 6: `resSplit_iff_decouple`;
- the theorem: `klingen_ribet` (conclusion `KlingenRibet`), `klingen_ribet_of_span_eq_top`;
- step 7: `transvection_symplectic`, `klingenMonoid_hyps`, `klingen_ribet_witness`,
  `genusTwo_J₀`, `klingen_ribet_witness_genusTwo`.

## Ribet's lemma for an isotropic `r`-plane (5 Dec 2026)

The Klingen section for a plane `L` of rank `r`. Setting: coordinates `(L | W | L′)` and the form
`J = iForm J₀ 1 = (0 E; −Eᵀ J₁)`, with `E = (0 1)`, `J₁ = (J₀ 0; 0 0)` and `J₀` alternating and
unimodular. `ρᵀJρ = νJ`, the reduction stabilises `L`, and `2 ≠ 0` in `k`.
1. **Gram matrix and defect.** For `Y = (x z)` and `N = (1 v; 0 1)` with `v = −J₀⁻¹xᵀ`,
   `Nᵀ(J₁ + YᵀE − EᵀY)N = (J₀ 0; 0 −coiso Y)` with `coiso Y = z − zᵀ − xJ₀⁻¹xᵀ`. (As in the Klingen
   section, `J₀v = −xᵀ` and `vᵀJ₀ = x`. Now also `vᵀ = xJ₀⁻¹`, since `J₀⁻¹` is alternating, so the
   corner is `zᵀ − z + vᵀxᵀ = zᵀ − z + xJ₀⁻¹xᵀ`.) So `P′ᵀJP′ = iForm J₀ ϖᵉ` iff `coiso Y = 0`.
2. **Moving the defect.** For `X = (ξ ζ)`, `X·N⁻¹ = (ξ, ζ − ξv)`. Expanding
   `coiso(Y + ϖᵉXN⁻¹)`, the terms linear in `x` are `ϖᵉ(ξJ₀⁻¹xᵀ + xJ₀⁻¹ξᵀ)` from `−ξv + vᵀξᵀ`
   and `−ϖᵉ(xJ₀⁻¹ξᵀ + ξJ₀⁻¹xᵀ)` from the quadratic term; they cancel. What is left is
   `ϖᵉ(ζ − ζᵀ − ϖᵉξJ₀⁻¹ξᵀ)`.
3. **Relations at a lattice of the right type.** Let `σ = (α (a b); ϖᵉC′ (D₀ c; d δ))`, a similitude
   of `iForm J₀ ϖᵉ` with `C̄′ = 0`.
   - The `(L, ·)` row, divided by `ϖᵉ` and reduced, gives `ᾱᵀ(d̄ δ̄) = ν̄(0 1)`. So `ᾱᵀδ̄ = ν̄`, and
     `d̄ = 0` since `ᾱᵀ` is invertible.
   - The `(W ⊕ L′)²` block is `ϖᵉ(βᵀED − DᵀEᵀβ) + DᵀJ₁D = νJ₁`. Its `WW` part reduces to
     `D̄₀ᵀJ̄₀D̄₀ = ν̄J̄₀`. So `D₀ᵀJ₀` has unit determinant in `O`.
   - Its `WL′` part is `ϖᵉ(aᵀδ − dᵀb) + D₀ᵀJ₀c = 0`. So `c = ϖᵉc₁` with
     `c₁ = −(D₀ᵀJ₀)⁻¹(aᵀδ − dᵀb)`.
   - Its `L′L′` part is `ϖᵉ(bᵀδ − δᵀb) + ϖ²ᵉc₁ᵀJ₀c₁ = 0`. Divide by `ϖᵉ` and reduce:
     `b̄ᵀδ̄ − δ̄ᵀb̄ + ϖ̄ᵉc̄₁ᵀJ̄₀c̄₁ = 0`.
4. **Corner lemma** (over `k`, bars dropped). Let `(ξ ζ)` solve `β + αX − XD = 0`. Its `W` columns
   give `a = ξD₀ − αξ`, and its `L′` columns give `b = ϖᵉξc₁ + ζδ − αζ`.
   - From `D₀ᵀJ₀c₁ = −aᵀδ`: `(D₀ᵀJ₀)⁻¹ = ν⁻¹D₀J₀⁻¹` and `D₀J₀⁻¹D₀ᵀ = νJ₀⁻¹`, so
     `c₁ = D₀J₀⁻¹ξᵀ − J₀⁻¹ξᵀδ`.
   - Expanding with `q = ξJ₀⁻¹ξᵀ`: `δᵀξc₁ − c₁ᵀξᵀδ − c₁ᵀJ₀c₁ = νq − δᵀqδ`.
   - Substitute `b` into the corner relation of step 3 and use `αᵀδ = δᵀα = ν`. With
     `Δ = ζᵀ + ϖᵉq − ζ` it becomes `δᵀΔδ = νΔ`.
   - From `αδᵀ = ν`, `Δδ = ν⁻¹αδᵀΔδ = αΔ`. So `(ξ, ζᵀ + ϖᵉq)` is again a solution, because its
     `L′` columns differ from those of `(ξ ζ)` by `αΔ − Δδ = 0`.
5. **Step.** Average the two solutions and lift: `ξ = lift ξ̄`, `ζ = ½(Z + Zᵀ + ϖᵉξJ₀⁻¹ξᵀ)` with
   `Z = lift ζ̄`. Then `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` exactly, since `ξJ₀⁻¹ξᵀ` is alternating, so by step 2
   `coiso` stays `0`. The reduction of `(ξ ζ)` is the average, which solves for `σ`, so `(ξ ζ)N⁻¹`
   solves for the walk (step 4 of the Klingen section). `good_succ_of` continues the walk.
6. **Theorem.** Run `exists_good_not_split` with the invariant `coiso Y = 0`, true at `Y = 0`.
   Steps 1 and 3 give the shape. For `e ≥ 1`, `ϖ̄ᵉ = 0`, so `c̄ = 0` and `b̄ᵀδ̄ = δ̄ᵀb̄`, and the
   decoupling of the Klingen section applies.
7. **Witness.** The transvection `(1 E_{i₀,i₀′}; 0 1)` has `Y = (0, E_{i₀i₀})`, so `coiso Y = 0` and
   `YᵀE − EᵀY = 0`. It is symplectic, and the congruence monoid gives `b = 1`, `ν = 1`.

Done in Lean, standard axioms only (`LatticeWalks/IsotropicWalk.lean`):
- step 1: `iJ₁_add`, `inv_transpose_of_alt`, `corr_gram`, `paraLat_gram'`, `paraLat_gram_iff`,
  `det_paraLat`;
- step 2: `coiso_step`;
- step 3: `iE_mul`, `gram_iJ₁`, `iE_row`, `para_rel`;
- step 4: `c₁_eq`, `corner_identity`, `corner_solves`, `corner_step`;
- step 5: `average_cols`, `sylvester_paraFun`, `walkFun_eq`, `iso_step`;
- step 6: `isotropic_ribet` (conclusion `IsotropicRibet`), `isotropic_ribet_of_span_eq_top`;
- step 7: `transvection_symplectic`, `isoMonoid_hyps`, `isotropic_ribet_witness`,
  `isotropic_ribet_witness_genusThree` (`GSp₆`, `r = 2`).

## Ribet's lemma for an isotropic plane in every residue characteristic (5 Dec 2026)

Goal: `isotropic_ribet` without `2 ≠ 0` in `k` (`docs/LATTICE-WALKS.md` §9). The only use of `½` was the
averaging in step 5 of the previous section.

1. **Alternating without `½`.** For `K` skew with zero diagonal, `vᵀKv = 0`: the involution
   `(a, b) ↦ (b, a)` pairs the terms with sum `0`, and fixes only diagonal terms, which vanish. So
   `ξKξᵀ` has zero diagonal. `J₀⁻¹` is alternating: `(J₀⁻¹)ᵢᵢ = (J₀⁻¹J₀J₀⁻¹)ᵢᵢ`, and
   `(J₀⁻¹)ᵀ = −J₀⁻¹` makes this `−(vᵀJ₀v)` with `v` the `i`-th row of `J₀⁻¹`.
2. **Upper part.** An alternating `A` is `U − Uᵀ` for its strictly upper part `U` (any linear
   order on the index), and `U` commutes with reduction.
3. **Coisotropic splitting.** `ResSplitCo`: a residual stable complement `(ξ̄ ζ̄)` with
   `ζ̄ − ζ̄ᵀ = ϖ̄ᵉξ̄J̄₀⁻¹ξ̄ᵀ`. It implies `ResSplit`.
4. **Step.** Lift `ξ = lift ξ̄`, `N = lift ζ̄`. The defect `A = ϖᵉξJ₀⁻¹ξᵀ − (N − Nᵀ)` is alternating
   (step 1) and reduces to `0` (step 3). Put `ζ = N − Uᵀ`. Then `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` and the
   reduction of `(ξ ζ)` is `(ξ̄ ζ̄)`, so `coiso` stays `0` (`coiso_step`) and `good_succ_of`
   continues the walk.
5. **Stopping.** The argument of `exists_good_not_split` works for any continuation predicate. Run
   it with `coiso Y = 0` and `ResSplitCo` of the adapted walk.
6. **Theorem.** The shape comes from `para_rel` as before (no `2` is used there). For `e ≥ 1`,
   `c̄ = d̄ = 0` and `ϖ̄ᵉ = 0`, so a middle solution `x` and a symmetric corner solution `z` give the
   coisotropic complement `(x z)`. Hence the middle link is non-split, or the corner has no
   symmetric splitting.
7. **Witness.** The congruence monoid of `docs/LATTICE-WALKS.md` §7 with alternating `J₀`, for example `GSp₆` with
   `r = 2`; `2` may vanish in `k`.

Done in Lean, standard axioms only (`LatticeWalks/CoisoWalk.lean`):
- step 1: `quad_alt`, `diag_quad_alt`, `inv_diag_of_alt`;
- step 2: `upperPart`, `upperPart_sub_transpose`, `upperPart_map`, `upperPart_zero`;
- step 3: `ResSplitCo`, `resSplit_of_resSplitCo`;
- step 4: `co_step`;
- step 5: `exists_good_not`;
- step 6: `resSplitCo_of_decouple`, `isotropic_ribet_co` (conclusion `IsotropicRibetCo`);
- step 7: `isotropic_ribet_co_witness`, `isotropic_ribet_co_witness_genusThree`.

8. **Characteristic 2 is sharp** (`LatticeWalks/SiegelCharTwo.lean`). Let
   `σ(A) = (A, E₁₂·adj(A)ᵀ − A·E₁₂; 0, adj(A)ᵀ)`.
   - It is multiplicative, since `adj(AB) = adj(B)adj(A)`.
   - `A·S = S·adj(A)ᵀ` for `S = (0 1; −1 0)`, entry by entry. So `adj(A)·S·adj(A)ᵀ = det(A)·S`, and
     the corner term `adj(A)·B − Bᵀ·adj(A)ᵀ = adj(A)(E − Eᵀ)adj(A)ᵀ − det(A)(E − Eᵀ)` vanishes,
     giving `σᵀJσ = det(A)·J`.
   - `E₁₂` splits `σ`.
   - A symmetric `z` must satisfy `−1 + 2z₀₁ = 0` at `s = S`, which fails if `2 = 0`.
   - If `2 ≠ 0`, `z = ½(E₁₂ + E₂₁)` gives `E₁₂ − z = ½S` and the equation becomes
     `½(S·adj(A)ᵀ − A·S) = 0`.

   Done in Lean: `mul_sS`, `exFun_mul`, `exFun_symplectic`, `exRep_symplectic`, `exRep_resSplit`,
   `exRep_not_symSplit`, `exRep_symSplit`, `siegel_charTwo_padic`.

9. **The odd-order criterion** (`LatticeWalks/OddOrder.lean`, `docs/LATTICE-WALKS.md` §10). Suppose the residual plane
   action `ᾱ` and multiplier `ν̄` factor through a finite group `Γ` with `|Γ|` invertible in `k`.
   - **Averaging with a multiplier.** An alternating `Δ` with `α(γ)Δα(γ)ᵀ = μ(γ)Δ` is `Y − Yᵀ`
     for an equivariant `Y`. Take `Y = |Γ|⁻¹ Σ_γ μ(γ)⁻¹α(γ)Uα(γ)ᵀ`, `U` the strictly upper part
     of `Δ`. Re-index `γ ↦ gγ` for equivariance. For `Y − Yᵀ`, each term is `μ(γ)⁻¹μ(γ)Δ = Δ`.
   - **Two complements.** A stable complement `(ξ ζ)` gives a second, `(ξ ζᵀ + ϖ̄ᵉq)`, by
     `corner_step`. In the splitting expression, the plane columns read
     `β₂ + ᾱZ − ξD₁₂ − Zδ̄`, so the difference `Δ = ζ − ζᵀ − ϖ̄ᵉq` has `ᾱΔ = Δδ̄`. With
     `ᾱᵀδ̄ = ν̄`, that is `ᾱΔᾱᵀ = ν̄Δ`. `Δ` is alternating by step 1.
   - **Correct.** Averaging gives `Y`. Multiply `ᾱYᾱᵀ = ν̄Y` on the right by `δ̄` to get
     `ᾱY = Yδ̄`. Then `(ξ ζ − Y)` is stable (the `W`-columns do not see `Z`, since `d̄ = 0`) and
     coisotropic.
   - **Conclusion.** The final lattice of step 6 has no coisotropic complement, so none at all. In
     characteristic 2, `|Γ|` odd is enough (`(2m + 1 : k) = 1`).
   - **Witness.** `ρ̄₁₁ = 1` and `ν = 1`, with `Γ` trivial.

   Done in Lean: `exists_equivariant_sub_transpose`, `sylvester_cols`, `exists_co_of_two`,
   `resSplitCo_of_resSplit`, `isotropic_ribet_of_card`, `isotropic_ribet_of_odd`, `isoMonoidOne`,
   `isotropic_ribet_of_card_witness`, `isotropic_ribet_of_card_witness_genusThree`.

10. **Corollaries** (`LatticeWalks/OddOrder.lean`, `docs/LATTICE-WALKS.md` §11).
    - **Through a homomorphism.** Replace `Γ` by the image of `φ : H → Γ'` (`rangeRestrict` is
      onto). `|image|` divides `|Γ'|`, so `|Γ'| ≠ 0` in `k` is enough.
    - **Galois form.** `ρ̄₁₁` is multiplicative because `C̄ = 0` (block product,
      `(ρ(gh))₁₁ = ρ₁₁ρ₁₁ + ρ₁₂ρ₂₁`). For a group it lands in units, `toHomUnits`. Pair it with
      `ν̄`. The hypothesis becomes `p ∤ |image|`, by `CharP.cast_eq_zero_iff`.
    - **Diagonal plane.** The diagonal entries are characters (`Finset.sum_eq_single`). Map
      `(kˣ)^r × kˣ → M_r(k)` by `diag`. Its order `(q − 1)^{r+1}` is `±1` in `k`, since
      `(q : k) = 0`.
    - **Plane = line over `k'`.** `(|k'| : k) = 0`, read off a diagonal entry of
      `ι(|k'|) = |k'|·1`. So `|k'ˣ × kˣ| = (q' − 1)(q − 1)` is `1` in `k`.
    - **Line.** With one plane index, `ζ − ζᵀ = 0` and `qᵢᵢ = 0`, so `X` itself is coisotropic.

    Done in Lean: `natCast_card_range_ne_zero`, `isotropic_ribet_of_hom`, `planeRes`, `planeImage`,
    `isotropic_ribet_galois`, `natCast_card_diag_ne_zero`, `diagUnits`, `diagMat`,
    `isotropic_ribet_diagonal`, `isotropic_ribet_field`, `resSplitCo_of_resSplit_subsingleton`,
    `isotropic_ribet_subsingleton`.

11. **The `2`-torsion of `E_ρ`, and Ribet's lemma at `2` for a CM plane**
    (`LatticeWalks/RhoTwoTorsion.lean`, `docs/LATTICE-WALKS.md` §12).
    - **Order two.** `4x³ + 1 = (2y + 1)²` on `y² + y = x³`, and `−(x, y) = (x, −y − 1)`, so
      `2P = 0` iff `4x³ + 1 = 0`.
    - **`S₃` over `ℚ`.** `v₂(−1/4) = −2` is prime to `3`, so `X³ + 1/4` is irreducible. One real
      root and two non-real ones make the image all of `S₃` (Mathlib's prime-degree criterion).
    - **`C₃` over `ℚ(ζ₃)`.** A cube root of `−1/4` in `ℚ(ζ₃)` would have norm a rational cube root
      of `1/16` (`v₂ = −4`). So the cubic stays irreducible, and Kummer theory gives `ℤ/3`, acting
      by one cube root of unity `η` on all roots.
    - **CM matrix.** Chord through `(x, −½)` and `(ηx, −½)`: slope `0`, third point
      `x₃ = −x − ηx = η²x`. So `[η]` has matrix `c = [[0, 1], [1, 1]]` in the basis `(P, [η]P)`.
      Its commutant is `{a + bc}`.
    - **No involutions.** In characteristic `2`, `M = a + bc` and `M² = 1` give `b² = 0` and
      `(a − 1)² = 0`. Likewise `m² = 1` in `kˣ` gives `m = 1`. By Cauchy the image of the plane
      and the multiplier has odd order. Step 10's Galois form then gives non-split.

    Done in Lean: `four_cube_add_one`, `neg_some_eq_self_iff`, `two_y_add_one`, `not_cube_rat`,
    `irreducible_twoCubic`, `galActionHom_twoCubic_bijective`, `card_gal_twoCubic`,
    `not_cube_K3`, `galK3Equiv`, `card_gal_twoCubic_K3`, `gal_K3_root`, `equation_cm`, `add_cm`,
    `cMat_mul_self`, `cMat_pow_three`, `mul_cMat_comm_iff`, `eq_one_of_comm_cMat`,
    `units_eq_one_of_mul_self`, `not_two_dvd_card`, `isotropic_ribet_cm_two`.

## S74: from Ribet's lattice to a class in `H¹`, unramified outside `S` (5 Dec 2026)

`TauTrack/GaloisSelmer/RibetClass.lean`, `RibetUnramified.lean`; account `docs/S74-GALOIS-SELMER.md`; STRUCTURES 1.50.

1. **Characters.** With `ϖ ∣ σ₁₀`, the residues `ā = σ̄₀₀` and `d̄ = σ̄₁₁` are multiplicative: in `(σ_gσ_h)₀₀` and `(σ_gσ_h)₁₁`
   the cross terms carry `σ₁₀`. On a group they are nonzero (`d̄(g)d̄(g⁻¹) = 1`).
2. **Cocycle.** `(σ_gσ_h)₀₁ = σ_g,₀₀σ_h,₀₁ + σ_g,₀₁σ_h,₁₁` gives `b̄(gh) = ā(g)b̄(h) + b̄(g)d̄(h)`. Divide by `d̄(g)d̄(h)`
   (`field_simp`) to get `c(gh) = ψ(g)c(h) + c(g)`, `ψ = ā/d̄`.
3. **Coboundary iff split.** `c = ψx − x` iff `b̄ = x(ā − d̄)`, and `ResSplit` is `b̄ = x(d̄ − ā)`, so take `x ↦ −x`. Mathlib's
   `H1π_eq_zero_iff` turns this into the vanishing of the class.
4. **Ribet's lemma in `H¹`.** `ribet_lemma` gives `P`, `σ` with the same residual diagonal as `ρ` and `¬ ResSplit σ`. So
   `c_σ` is a cocycle for the character of `ρ` itself, with nonzero class. The swap uses `ribet_lemma_swap`, whose diagonal is
   reversed, so the character is `d̄/ā`.
5. **Modulo `ϖ det P`.** `P(σ_g − σ_{g′}) = (ρ_g − ρ_{g′})P`. Multiply by `adj P`: `det P·(σ_g − σ_{g′}) = adj P (ρ_g − ρ_{g′}) P`.
   If `ρ_g − ρ_{g′} = ϖ det P·M`, cancel `det P` (a domain). Residues mod `ϖ` then agree, so `c(g) = c(g′)`.
6. **Inflation and continuity.** `ρ(n) = 1` gives `Pσ(n) = P`, so `σ(n) = 1` (`cancel_left`) and `c(gn) = c(g)`. The congruence
   subgroup `{ρ ≡ 1 mod m}` is a subgroup, by `ρ(gh) − 1 = (ρg − 1)ρh + (ρh − 1)` and `ρ(g⁻¹) − 1 = −ρ(g⁻¹)(ρg − 1)`. Step 5
   makes `c` constant on its cosets, so `c` is locally constant when the subgroup is open (cosets `g • U` are open).
7. **`G_{K,S}`.** A hom trivial on the kernel of a surjection descends (`surjInv`; well defined since `ρ(xy⁻¹) = 1`). TauCeti's
   `ker_restrictionS_eq_inertiaOutsideSubgroup` identifies the kernel of `G_K → G_{K,S}`. The descended `ρ_S` has the same
   range, so the span hypothesis transfers, and step 4 runs on `G_{K,S}`.
   - From local inertia: `inertiaOutsideSubgroup_le_iff_of_isClosed` with `H = ker ρ`.
8. **At `q ∣ N`: the Frobenius criterion** (`RibetLocal.lean`).
   - For `ψ(t) = 1`, the cocycle identity gives `c(tt′) = c(t) + c(t′)` and `c(tⁿ) = n c(t)`.
   - Expanding `c((Ft)F⁻¹)` and `0 = c(FF⁻¹)` gives `c(FtF⁻¹) = ψ(F)c(t)`.
   - If `c(FtF⁻¹) = c(t^q)`, then `(ψ(F) − q)c(t) = 0`.
9. **Unipotent inertia.**
   - `(M − 1)² = 0` has `(0,0)` entry `(a − 1)² + bc` and `(1,1)` entry `cb + (d − 1)²`. Reducing with `ϖ ∣ c` gives
     `(ā − 1)² = 0 = (d̄ − 1)²`, so `ψ = 1` on unipotent elements.
   - `ρ(x) = ρ(y)` gives `σ(x) = σ(y)` by `cancel_left`, so `ρ(FtF⁻¹) = ρ(t)^q` becomes `c(FtF⁻¹) = c(t^q)`.
10. **The tame relation** (`RibetLocalGalois.lean`).
    - TauCeti's `toTameQuotient_mul_toTameQuotient_mul_inv` gives `σ τ σ⁻¹ = τ^q` in `G/P`.
    - `eq_of_map_eq` along `toTameQuotient` (kernel `P`, killed by `ρ`) gives `ρ(στσ⁻¹) = ρ(τ^q)`.
    - The decomposition map is `absoluteGaloisGroupMap τ ∘ absoluteGaloisGroupRestrictEquiv`. Its domain is
      `Field.absoluteGaloisGroup` (algebraic closure), where TauCeti's tame theory lives.
11. **Numbers.** In characteristic `ℓ`, `q³ = q` iff `ℓ ∣ q³ − q` (`CharP.intCast_eq_zero_iff`). Also `(q³)⁻¹ = q` iff
    `q⁴ = 1`. `norm_num` checks `13 ∤ 120`, `13 ∣ 624`, `61 ∤ 1320` and `61 ∣ 14640`.
12. **`H¹_ur = 0` when `ψ(F) ≠ 1`** (`RibetLocalTrivial.lean`).
    - `c(a⁻¹) = −ψ(a⁻¹)c(a)` from `c(a⁻¹a) = 0`, so `{c = 0}` is a subgroup (`lawKernel`).
    - `c − d x` is again a cocycle; with `x = c(F)/(ψ(F) − 1)` it vanishes at `F` (`ψ(F)x − x = (ψ(F) − 1)x`) and on `J`
      (`ψ = 1`, `c = 0`). `sup_le` and `Subgroup.zpowers_le` give `⟨F⟩ ⊔ J ≤ lawKernel`.
    - `{c = d x}` is closed (`IsLocallyConstant.comp₂`, `isClosed_fiber`); `closure_minimal` and
      `Subgroup.topologicalClosure_coe` extend it to the closure, which is `⊤` by TauCeti's
      `topologicalClosure_zpowers_sup_inertiaSubgroup`.
13. **Restriction.** `resCocycle ι z = z ∘ ι` (`mem_cocycles₁_iff`); `H1π_eq_zero_iff`, `coboundaries₁` as a range and
    `d₀₁_hom_apply` turn the vanishing of its class into `∃ x, z(ι h) = ψ(ι h)x − x`.
14. **Local constancy on `G_{K_v}`.** `ψ = ā/d̄` is `1` on the congruence subgroup mod `ϖ` (residues of the diagonal are `1`), so
    constant on its cosets. The cocycle uses `isLocallyConstant_extFun` for `ρ ∘ ι`, `σ ∘ ι`. Both need only
    `IsOpen (congrSubgroup (ρ ∘ ι) m)` for `m ≠ 0`.
15. **`B₄`.** `bernoulli_four` and `norm_num` give `num(B₄) = −1`; a prime dividing `−1` would be a unit.
16. **Primitive vectors** (`RibetOrdinary.lean`). For `w ≠ 0`, some `w i = uϖ^m` (`eq_unit_mul_pow_irreducible`), so
    `ϖ^{m+1}` does not divide both entries. `Nat.find` gives the least such exponent `N = m + 1`; `ϖ^m` divides both,
    and the quotient `w'` is primitive.
17. **Eigenline to lattice.** `det P • (adj P · ρ) = adj P ρ (P adj P) = adj P P σ adj P = det P • (σ · adj P)`; cancel
    `det P` (`smul_right_injective`). So `σ (adj P w) = ε (adj P w)`; it is nonzero since `P (adj P w) = det P • w`. Divide
    by `ϖ^n` the same way.
18. **Second eigenline splits.** Entries of `σ w = ε w` mod `ϖ`: `āu + b̄v = ε̄u`, `d̄v = ε̄v`. If `v = 0` then `u ≠ 0`
    (primitive) and `ε̄ = ā` everywhere. Otherwise `ε̄ = d̄` and `b̄v = (d̄ − ā)u`; `field_simp` and `linear_combination`.
    The restricted cocycle is `extCocycle` of `σ ∘ ι` by `rfl`, so `H1π_extCocycle_eq_zero_iff` finishes.
19. **Ordinarity of the examples** (`OrdinaryExamples.lean`). `congruence13` and `congruence61` at `n = ℓ`;
    `σ₃(p) = 1 + p³` from `Nat.Prime.sum_divisors`; `decide` on the residues.
20. **FL splitting** (`FLSplit.lean`). `LinearMap.exists_rightInverse_of_surjective` (projective `V`) lifts `V` into
    `Fil^b E`. `δ = φ^b s₀ − s₀ψ` has `p δ = ψ − ψ = 0` (`hom_phi`, `concentrated_phi_self`), so `δ ∈ Fil^{b+1}` and
    `φ^b δ = ϖ φ^{b+1} δ = 0`. The section `s = s₀ + δψ⁻¹` (`LinearEquiv.ofBijective`) is checked in degrees `< b`
    (both sides `ϖ • _ = 0`), `= b`, and `> b` (`x = 0`).
21. **Peu ramifié witness.** A section `s` sends `1` into `Fil^1 = W e₂` with second entry `1`, so `s 1 = e₂`;
    `hom_phi` in degree `1` gives `s 1 = φ^1(s 1) = y e₁ + e₂`, so `y = 0`.
22. **The period object** (`FLRankOne.lean`). `frobDiv π n x` picks `y` with `π^n y = x` (choice) and returns
    `(−1)^n π^n y^p`. It is independent of `y`: `π^n(y − y′) = 0` gives `π^n(y − y′)^p = 0` (one factor suffices), and
    `sub_pow_char`. Additivity and `𝔽_p`-linearity: `add_pow_char`, `smul_pow`, `ZMod.pow_card`. The axiom
    `φ_i = 0 · φ_{i+1}`: `φ_i(π^{i+1} w) = (−1)^i π^i π^p w^p` and `π^{i+p} = 0` (`linear_combination`).
23. **Galois endomorphisms.** If `g π = cπ`, then `g(π^i y) = π^i (c^i g y)` and `(c^i)^p = c^i`, so
    `g ∘ φ_i = φ_i ∘ g`. `g` is `𝔽_p`-linear because ring maps out of `ZMod p` are unique (`Subsingleton`).
24. **Hom out of rank one.** `f ↦ f 1`; inverse `toSpanSingleton x`. Degree `i < j`: `φ_i = 0 · φ_{i+1}` on both sides.
    Degree `j`: `φ_j(a x) = a u x`. Degree `i > j`: `a = 0`.
25. **The rank-one equation.** `x = π^j(ι a + πz)`, `(ι a + πz)^p = ι a^p` (`π^p = 0`). Multiply
    `(−1)^j π^j ι a^p = u π^j(ι a + πz)` by `π^{p−2−j}` to get `ι((−1)^j a^p − u a) π^{p−2} = 0`, so `(−1)^j a^p = u a`
    (`free`). Then `u π^{j+1} z = 0` and `u` is a unit. Converse: `linear_combination` with `((−1)^j)² = 1`.
26. **Dimension and actions.** Two solutions `c, c′` with `c ≠ 0`: `(c′/c)^p = c′/c`, so `c′/c ∈ ⊥ = range(𝔽_p)`
    (`Subfield.mem_bot_iff_pow_eq_self`, `Subfield.bot_eq_of_zmod_algebra`). Existence: `c^{p−1} = (−1)^j u`
    (`IsAlgClosed.exists_pow_nat_eq`). Inertia: `g(ι c π^j) = ι c (ζπ)^j`. Frobenius: `ι(c^p) π^j = (−1)^j u · ι c π^j`.
27. **The model.** `AdjoinRoot (X^{p−1})`: `root^{p−1} = mk(X^{p−1}) = 0` (`mk_self`); `g = X·divX g + C(g₀)`
    (`X_mul_divX_add`); `X^{p−1} ∣ C a · X^{p−2}` forces `a = 0` (`X_pow_dvd_iff`, `coeff_C_mul_X_pow`). Inertia and
    Frobenius by `AdjoinRoot.lift` (`eval₂_X_pow`, then `root^{p−1} = 0`). `CharP` via `of.injective_of_degree_ne_zero`.
28. **Continuous coefficients** (`RibetContinuous.lean`). `CharMod ψ := κ` with `⊥` topology and `g • x = ψ(g)x`.
    `ContinuousSMul` from `IsLocallyConstant.iff_exists_open` on `g ker ψ ×ˢ {x}`. `ker(ā/d̄)` open by
    `Subgroup.isOpen_mono` from `congrSubgroup ρ ϖ` (`extChar_eq_one_of_mem_congrSubgroup`).
29. **Cocycles transfer.** `mem_Z1_iff` is `Continuous ∧ IsCocycle₁`; `IsCocycle₁` in `CharMod ψ` matches
    `mem_cocycles₁_iff` after `charRep_ρ_apply` (defeq); `IsCoboundary₁` matches `coboundaries₁ = range d₀₁`.
    `H1pi_eq_zero_iff`, `mem_B1_iff`, then `extFun_mem_coboundaries₁_iff`.
30. **Descent.** `resS ⁻¹' congrSubgroup ρ_S m = congrSubgroup ρ m` by `galRepS_resS`; open by
    `isQuotientMap_restrictionS … |>.isOpen_preimage`. The walk on `ρ_S` (`ribet_lemma`) gives `P`, `σ`, `hdiag`,
    non-split; `isLocallyConstant_extFun` at `ϖ det P ≠ 0`.
31. **Inflation and finiteness.** On `G_K` use `σ ∘ res` (`ρ g P = P σ(res g)` from `galRepS_resS`); a splitting of
    `σ ∘ res` splits `σ` (surjectivity). Finite: `finite_H1_galoisGroupS` and `Finite.of_equiv` along
    `explicitH1AddEquivContinuousCohomology`.
32. **Local restriction** (`Selmer.lean`). `charLocalRes ψ ι := explicitMap1 … ι (AddMonoidHom.id κ)`; the compatibility
    `f(ι d • m) = d • f m` is `rfl`. `ContinuousSMul D (CharMod (ψ.comp ι))`: compose `continuous_smul` with
    `ι.continuous.prodMap continuous_id`, and pass between the two synonyms by `id`, continuous because both are discrete.
    Vanishing: `explicitMap1_mk`, `H1pi_eq_zero_iff`, `mem_B1_iff`, then flip the equations.
33. **Selmer group.** `⨅ v, (L v).comap (charLocalRes ψ (ι v))`; membership by `AddSubgroup.mem_iInf` and `rfl`; finite
    by `Subtype.finite` inside `finite_H1_charMod`.
34. **`H¹_ur = 0`.** `H0 = FixedPoints.addSubgroup`; `ψ(g)x = x` with `ψ g ≠ 1` gives `x = 0`. Then
    `natCard_unramifiedH1_eq_natCard_H0`, `AddSubgroup.card_bot`, `AddSubgroup.eq_bot_of_card_eq`. Outside `S`:
    `mem_unramifiedH1_iff`, `explicitRes1_mk`, coboundary of `0`, `localToGaloisGroupS_eq_one_of_mem_inertia`,
    `map_one_of_mem_Z1`.
35. **Criteria on any lattice.** Ordinary line: the proof of `ribet_class_res_eq_zero_of_eigenline` with the lattice as
    input (`adjugate_mulVec_eigen`, `exists_eq_pow_smul_primitive`, `resSplit_of_eigenvector`). Frobenius: rewrite the goal
    `ResSplit (σ ∘ ι)` as `extFun (σ ∘ ι) ∈ coboundaries₁` (`extFun_mem_coboundaries₁_iff`), unbundle
    (`mem_coboundaries₁_charRep_iff`), then `law_vanish_inertia_iff_coboundary` and `law_eq_zero_of_frob` with
    `conj_eq_of_eq` on `ρ ∘ ι`, `σ ∘ ι`.
36. **One lattice.** `ribet_lemma` on `ρ_S`; the cocycle is `contExtCocycle`; `charLocalRes … = 0 ↔ ResSplit (σ ∘ ι)` by
    `charLocalRes_mk_eq_zero_iff`, `extFun_mem_coboundaries₁_iff` (backwards) and `mem_coboundaries₁_charRep_iff`, closed
    by `rfl`. At TauCeti's `G_{K_v}`, the Frobenius criterion is applied to `ι ∘ e` with
    `e = absoluteGaloisGroupRestrictEquiv` (Mathlib's `G_{K_v}` ≃ TauCeti's), and `resSplit_comp_of_surjective` along `e`
    brings the splitting back.
37. **Local order** (`LocalOrder.lean`). `natCard_H1_eq_mul p Kv (CharMod ψ)`, then
    `natCard_H2_eq_natCard_H0_internalHom` with `ℓ • x = 0` on `CharMod ψ` (`CharP.cast_eq_zero`). `H⁰` is `⊤` or `⊥`
    by `ψ g = 1`. For the dual, `φ((ψ g − m)x) = 0` with `m = ω(g).val`, then invert `ψ g − m`. `#Hom(κ, μ_ℓ) = #κ` by
    `kummerCoeffAddEquivZMod` and `natCard_addMonoidHom_zmod`. `p^{d·v_p(#κ)}` is `#κ^d` or `1` by
    `FiniteField.card` and `Nat.multiplicity_prime_pow`.
38. **`ω` at `v ∤ ℓ`.** `ω(restrict σ) = q` from `hσ.apply_of_pow_eq_one` and `modularCyclotomicCharacter.unique`;
    `ω = 1` on inertia from `apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one`. For `ω^j = 1` everywhere: the kernel of
    `(powMonoidHom j) ∘ ω ∘ restrict` is open (contains the fixing group of `Kv(ζ)`), hence closed. It contains
    `zpowers σ ⊔ I`, so contains its closure, which is `⊤` (`topologicalClosure_zpowers_sup_inertiaSubgroup`).
39. **`ω` at `v = ℓ` over `ℚ`.** `Φ_ℓ` irreducible over `ℚ_[ℓ]` (TauCeti), carried to `v.adicCompletion ℚ` by
    `padicEquiv` (`Polynomial.mapEquiv`, `map_cyclotomic`), then `modularCyclotomicCharacter_surjective_of_irreducible`.
    `ω^n = 1` everywhere iff `ℓ − 1 ∣ n` by surjectivity and `IsCyclic.exponent_eq_card`.
40. **Selmer index.** `f : H¹_{L′} → H¹(D_{v₀})` the local restriction. `ker f` injects into `H¹_L`, since all other
    conditions hold. `#H¹_{L′} = #ker f · #range f` (`AddSubgroup.card_ker_mul_card_range`).
41. **Stickelberger kills an eigenvector** (`Herbrand.lean`). Apply `f` to TauCeti's principal ideal
    `∏_σ (σ⁻¹ • I) ^ ⌊b c(σ)/m⌋` (`Ideal.isPrincipal_prod_inv_smul_pow_mul_div`); equivariance turns `f([σ⁻¹ I])` into
    `χ(σ)⁻¹ f([I])`; the scalar is a sum over `(ℤ/m)ˣ` (`Fintype.sum_equiv` along `galEquivZMod`), nonzero by
    `decide +kernel` at `b = 2`.
42. **Equivariant Artin map** (`ClassArtin.lean`). `classArtin` is TauCeti's ray-class Artin map at `Modulus.one` through
    `oneEquivClassGroup`. For a prime `P` of `F` and `Q` over it, `conjAut τ (Art P)` is a Frobenius at `τ • Q`
    (`isArithFrobAt_conjAut`), and `τ • Q` lies over `σ • P`; uniqueness at unramified primes gives
    `Art([σP]) = τ Art([P]) τ⁻¹`. Nonzero ideals by `UniqueFactorizationMonoid.induction_on_prime`.
43. **The cocycle field** (`HerbrandSelmer.lean`). `ψ̃ = inflChar F₀ χ`. On `F₀.fixingSubgroup`, `ψ̃ = 1`, so
    `z(nm) = z n + z m` and `z(gng⁻¹) = ψ̃(g) z n` (`cocycle_conj_of_eq_one`). `cocycleKer` is open (contains the open
    `fixingSubgroup` of a finite field meeting the kernel of the locally constant `z`) and normal; `cocycleField` is its
    fixed field, finite and Galois by `InfiniteGalois.isOpen_iff_finite`, `normal_iff_isGalois`. Descend `z` along
    `liftNormal` (`descendCocycle`) and check it is a cocycle of `Gal(L₀/ℚ)` (`descendCocycle_mul`).
44. **Unramified everywhere.** At `v ∉ S`: `L₀.fixingSubgroup ⊇ (maxUnramifiedOutside).fixingSubgroup`
    (`le_maxUnramifiedOutside_of_fixingSubgroup_le`). At `v ∈ S`: an element of the stabiliser of `w` comes from
    `G_{ℚ_v}` (TauCeti's `AlgHom.exists_absoluteGaloisGroupMap_apply_eq_of_mem_stabilizer`, after changing the embedding by
    conjugation, `exists_sepClosureEmbMap_eq_conj`); local triviality `z(ι d) = ψ(ι d) x − x` and `ψ̃ = 1` on `N` give
    `z = 0` there, so it fixes `L₀` (`eq_one_of_mem_stabilizer`). Inertia `≤` stabiliser gives `IsUnramifiedAt`; infinite
    places from `IsTotallyComplex`. Then `isAdmissibleModulus_of_isUnramifiedAt`.
45. **Vanishing and the coboundary.** `cocycle_eq_zero_of_classGroup_eigen` on `Gal(L₀/ℚ)` gives `z = 0` on `N`; the
    commutator `(ab)⁻¹(ba)` restricts to `1` on the abelian `F₀` (`mem_fixingSubgroup_commutator`), so
    `exists_eq_coboundary_of_eq_zero` with `x = z(δ)/(ψ(δ) − 1)`. For the class in `H1 G_S`, lift along the surjective
    `restrictionS` and `mem_B1_iff`.
46. **Index bound and the examples.** `L₁ v = ⊥` on `S`, `⊤` off it; `natCard_selmerH1_le (L := L₁)`; `Sel(L₁) = ⊥` by
    step 45, `AddSubgroup.card_bot`. Cyclotomic case: `F₀ = ℚ⟮ζ⟯` (`intermediateField_adjoin_isCyclotomicExtension`),
    `χ = cycloGalPow`, `inflChar = cycloPow` by `cycloCharMod_eq_galEquivZMod`, `ZMod.natCast_zmod_val` and `simp`; `δ` lifts
    `galEquivZMod⁻¹(−1)` (`j` odd); `F₀ ≤ ℚ_S` by `le_maxUnramifiedOutside_iff` and `isUnramifiedAt_of_natCast_notMem`.
    Local orders transported by `natCard_H1_charMod_congr` (`subst`). Equality: `ℓ • c = 0` in `H¹` (`CharP.cast_eq_zero`
    on the cocycle), so `addOrderOf c = ℓ` divides `#Sel ≤ ℓ`.
47. **Any residue field** (5 Dec 2026). The examples take `κ` with `[CharP κ ℓ]`, `#κ = ℓ`. Herbrand's hypothesis for
    `κ`-valued maps: `stickelbergerScalar_map` along `φ = ZMod.castHom (dvd_refl ℓ) κ`, then `ZMod.castHom_injective`.
    `δ`: `Ring.neg_one_ne_one_of_char_ne_two` with `ringChar.eq κ ℓ`.
48. **Trace and determinant** (`RibetSelmerOrder.lean`). `(a − 1)(d − 1) = ad − (a + d) + 1 = 0` by `linear_combination`.
    If `a x ≠ 1` and `d y ≠ 1` then `d x = 1` and `a y = 1`; at `xy` one of `a(xy) = a x`, `d(xy) = d y` is not `1`.
    Then `a = χ ∧ d = 1` or the reverse by cancelling in the trace.
49. **The join.** `extChar (res g) = ā(g) d̄(g)⁻¹` (`extChar_apply`, `galRepS_resS`). With `ā = ω^j`, `d̄ = 1`: the walk's
    `ψ` is `ω^j` on `G_ℚ`, so the bound applies to `extChar`, and `natCard_eq_of_le_of_ne_zero` with the nonzero Ribet
    class gives `#H¹ = ℓ`. With `ā = 1`, `d̄ = ω^j`: `ψ = ω^{j′}`, `j + j′ = ℓ − 1`
    (`ZMod.units_pow_card_sub_one_eq_one`). `ribet_class_mem_selmerH1` with `L = strictAtCond` (`⊥` at `ℓ`, `⊤` elsewhere;
    `hord` at `ℓ`, `ite_eq_right` elsewhere) and `natCard_selmerH1_eq_of_mem`.
50. **Whole `H¹`.** `ω³`: the Selmer bound with `L = ⊤`, then `selmerH1_top`, `AddSubgroup.card_top`. `ω⁻³`:
    `natCard_selmerH1_le (L := strictAtCond) (L' := ⊤) v₀`; away from `v₀`, `⊤ ≤ L v` by `ite_eq_right` and
    `natGenerator_injective`; the local factor is `ℓ` by `natCard_H1_charMod_congr` and `natCard_H1_ell13_cycloPow`.
51. **Cocycle from an equivariant hom** (`KummerPlane.lean`, `extendCocycle_mul`). `z(g) = f(g g₁^{i(g)})` with
    `g g₁^{i(g)} ∈ N` (`Classical.choose`). Any other `i` gives the same value: the two differ by `g₁^d ∈ N`, and
    `f(g₁^d) = 0` (`extendCocycle_eq`). Then `g h g₁^{i+j} = (g g₁^i) · g₁^{−i}(h g₁^j)g₁^{i}`, the second factor is in
    `N` by normality, and `ψ(g) = ψ(g₁^{−i})`. With `g₁ = g₀^ℓ`: `u^ℓ = u` in `(ℤ/ℓ)ˣ`, so `g₁^d ∈ N` iff `g₀^d ∈ N`,
    and `f(g₁^d) = ℓ f(g₀^d) = 0`.
52. **Kummer equivariance** (`kummerLog_conj_of_eigen`). `K_X(g n g⁻¹) = ω(g) K_{g⁻¹X}(n)` (`kummerLog_conj`), and
    `σ(X^ℓ)γ^ℓ = (X^ℓ)^E` gives `K_{σX} = E K_X` (`kummerLog_apply_of_eigen`). With `E = ω(σ)^a`, Fermat
    `u · u⁻¹^a = u^j` for `a + j = ℓ` (`units_zmod_mul_inv_pow`).
53. **Unramified tower** (`mem_maxUnramifiedOutside_of_pow_eq_tower`). `E = F₀⟮X⟯`, `L = E.restrictScalars ℚ` with an
    explicit `RingEquiv` and `AlgEquiv.ofRingEquiv`; `RingOfIntegers.mapAlgEquiv … |>.isUnramifiedIn_iff` transports.
    Upper layer: TauCeti's `isUnramifiedIn_adjoin_simple_of_pow_eq_of_valuation_eq_one`; lower: `IsUnramifiedAt.comp`.
54. **Eigen units** (`kummerW_eigen`). `σ(kummerW) = ∏_c P(ζ^{ec})^{c^{−a}}`; reindex `c ↦ e c`
    (`prod_units_eigen`); exponents agree modulo `ℓ`, so the ratio is an `ℓ`-th power in `F₀`. `S`-unit: the cofactor
    identity `P(x)B(x) = N` at every `t^c` (`evalSparse_mul_of_forall`, from `pow_of_coprime` and `geom_sum_eq_zero`),
    each a `linear_combination` of `x^ℓ − 1` and `Φ_ℓ(x)`.
55. **Independence** (`pow_mul_pow_eq_one_of_testPrime`). `minpoly ℤ (integralPowerBasis.gen) = Φ_ℓ`
    (`cyclotomic_eq_minpoly`), so `PowerBasis.lift r` with `Φ_ℓ(r) = 0` is a ring map `𝓞 F₀ → 𝔽_p`, `ζ ↦ r`
    (`map_kummerW`). Apply it to `y^ℓ = W₁^A W₂^B`, raise to `m`, `ZMod.pow_card_sub_one_eq_one`. Then `orderOf_eq_prime`.
    The `ℓ = 61` values need `decide +kernel` (the elaborator's `decide` hits `maxRecDepth`); about 8 s each.
56. **Count and examples.** `le_natCard_H1_of_independent`: the map `(A, B) ↦ [A c₁ + B c₂]` from `(ℤ/ℓ)²` is injective
    because a coboundary vanishes on `T` where `ψ = 1`. `natCard_H1_five_four_nine`: `le_antisymm` with §3h's bound; `F₀ =
    ℚ(ζ)` inside `Ω`, `t = (zeta_spec 13 ℚ F₀).toInteger`, `S`-integrality of `5` by `natCast_notMem_asIdeal_rat`.
57. **Local `ℓ`-th powers by norms** (`KummerLine.lean`, `eq_of_norm_pow_sub_one_lt`). `Vˡ − 1 = ∏_{μ} (V − μ)`
    (`pow_sub_pow_eq_prod_sub_mul`) and `‖Vˡ − 1‖ < ‖1 − ζ‖ˡ` give a root `μ = ζⁱ` with `‖V − μ‖ < ‖1 − ζ‖`, so `‖V‖ = 1`.
    `h` fixes `Vˡ`, so `hV = ζʲ V`; `h` fixes `μ` and keeps norms, so `‖(ζʲ − 1)V‖ < ‖1 − ζ‖`; `‖1 − ζʲ‖ = ‖1 − ζ‖` for
    `ℓ ∤ j` (`norm_one_sub_pow_eq`), so `j = 0`. The bound: `‖ℓ‖ = ‖1 − ζ‖^{ℓ−1}` from `∏ (1 − ζᵏ) = ℓ`
    (`prod_pow_sub_one_eq_order`), so `‖ℓ (1 − ζ)²‖ = ‖1 − ζ‖^{ℓ+1}` and `‖ℓ²‖ = ‖1 − ζ‖^{2ℓ−2}`, both `< ‖1 − ζ‖ˡ` for
    `ℓ ≥ 3` (`norm_sub_one_lt_of_eq`).
58. **Lists modulo `ℓ²`** (`lAdd`, `lMul`, `lFold`, `lMulMod`, `lPow`, `lSparse`, `lKummer`). Evaluation `lEval a t =
    Σ aᵢ tⁱ` is a ring map for each operation when `tⁿ = 1` and `m = 0` (`lEval_lMulMod`, `lEval_lPow` for `e < 2ᵏ`).
    `kummerW_eq_prod_range'` reindexes `∏_{c ∈ (ℤ/ℓ)ˣ}` as `∏_{c=1}^{ℓ−1}` (`Finset.prod_nbij'`, `Units.mk0`), so
    `lEval (lKummer …) t = kummerW … t`. The list identity read in `ℤ[X] ⧸ (Xˡ − 1, m)` and pulled back by
    `Ideal.mem_span_pair` gives an integer polynomial `r`, evaluated by `eval₂ (Int.castRingHom _)` (not `aeval`: the
    `ℤ`-algebra on `SeparableClosure` is not reducibly the default one).
59. **Coboundary from the kernel** (`exists_eq_coboundary_of_ker`). If `ψ(δ) ≠ 1` for some `δ`, the cocycle trick
    (`exists_eq_coboundary_of_eq_zero`, commutators lie in `ker χ`); if `ψ = 1`, `z` is additive and `z(gᵉ) = e z(g) = 0`.
60. **Local vanishing** (`charLocalRes_eq_zero_of_congr`). `charLocalRes_mk_eq_zero_iff`, then (59) with
    `χ = cycloCharMod ℚ ℓ ∘ sepClosureEmbMap τ` and `e = ℓ − 1` (`ZMod.units_pow_card_sub_one_eq_one`). On `ker χ`,
    `n = sepClosureEmbMap τ d` fixes `F₀` (`mem_fixingSubgroup_iff_cycloCharMod`), and `τ (n V) = d (τ V)`
    (`sepClosureEmbMap_commutes`); (57) in `ℚ_ℓˢ` with `algebraicExtensionNormedField`, `‖d x‖ = ‖x‖` by
    `spectralNorm_eq_of_equiv` (pass the normalized norm with `@`: the completion's own `NormedField` wins instance
    search), `‖ℓ‖ < 1` by `normalizedAbsoluteValue_natCast` and `natCastValuation_eq_zero_iff`.
61. **The line** (`selmerH1_strictAtCond_eq_zmultiples`). `V = X₁ˣ X₂ g`: `kummerLog_mul_pow` and
    `kummerLog_mul_natCast`; membership by (60) at `natGen v = ℓ` and `⊤` elsewhere; nonzero because a coboundary
    vanishes on `ker ω`, so `X₁ˣ X₂` is fixed there and `W₁ˣ W₂` is an `ℓ`-th power in `𝓞 F₀`
    (`exists_pow_eq_of_forall_fixed`), against independence; then `natCard_selmerH1_eq_of_mem`, `addOrderOf_eq_prime`,
    `Nat.card_zmultiples`, `AddSubgroup.eq_of_le_of_card_ge`.
62. **Examples** (`KummerLineData.lean`). `thirteen_line_lists` by one `decide +kernel` (2 s);
    `sixtyOne_line_lists` from `sixtyOne_lKummer₁`, `sixtyOne_lKummer₂` and a final check. Each Kummer product is
    proved from twelve block theorems of five factors (step 78).
    `exists_kummerW_mul_pow_eq` at `t = ζ`, `push_cast; ring` for `169 = 13²`.
63. **The Ribet class on the line** (`RibetKummerLine.lean`). `zmultiples_eq_and_exists_nsmul_of_mem`: from
    `Nat.card_zmultiples`, `addOrderOf g = ℓ`; write `z = m • g`, so `ℓ • z = 0` (`smul_comm`,
    `addOrderOf_nsmul_eq_zero`) and `addOrderOf z = ℓ` (`addOrderOf_eq_prime`); `⟨z⟩ = H` by
    `AddSubgroup.eq_of_le_of_card_ge`; `n = (m % ℓ).toNat` with `mod_addOrderOf_zsmul`, `n ≠ 0` since `z ≠ 0`.
    `ribet_class_mem_selmerLine`: `ribet_class_mem_selmerH1` with `strictAtCond` (ordinary line at `ℓ`, `⊤` elsewhere),
    then the lemma. Examples: `ψ = ā/d̄ = ω⁻³` from `extChar_galRepS_restrictionS` and `cycloPow_mul_cycloPow_eq_one`,
    then `selmerH1_strict_five_four_nine` / `selmerH1_strict_eleven_four_fiftySeven` give the line and its order.
    The `ContinuousSMul` instance is a hypothesis (a `Prop`, so it agrees with `continuousSMul_charMod_galRepS`).
64. **Chebotarev for `ρ mod ϖ`** (`DeligneBridge.lean`, `charpoly_residue_eq_of_residualFrob`). `F₀ = ℚ(ζ_ℓ)` by
    `HasEnoughRootsOfUnity.exists_isPrimitiveRoot` and `intermediateField_adjoin_isCyclotomicExtension`;
    `N = congrSubgroup ρ ϖ ⊓ F₀.fixingSubgroup`, open (`hU.inter F₀.fixingSubgroup_isOpen`), normal
    (`congrSubgroup_normal`: `ρ(gng⁻¹) − 1 = ρ(g)(ρ(n) − 1)ρ(g)⁻¹`; `InfiniteGalois.normal_iff_isGalois`).
    `L = fixedField N`: `fixingSubgroup_fixedField`, finite by `isOpen_iff_finite`, Galois by `normal_iff_isGalois`.
    Chebotarev: `infinite_frobeniusPrimeSet` minus the finitely many `𝔭` over `S`,
    `exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk`, `isUnramifiedAt_of_mem_frobeniusPrimeSet`. `ω(g) = q`:
    `cycloCharMod_eq_of_forall` with `apply_eq_pow_absNorm_of_pow_eq_one` on `μ_ℓ ⊆ L`. Close with
    `ZMod.val_natCast`, `← CharP.cast_eq_mod`, `heckePoly_eq`. Converse (`residualFrob_of_charpoly`): the same chain
    backwards; `residualFrob_iff` pairs them.
65. **Stable line** (`exists_stable_line`). `R = toLinAlgEquiv' ∘ ρ` as a `Representation`; compare with
    `E = ofLinearCharacter 1 ⊕ ofLinearCharacter χ` by `Matrix.charpoly_toLin'`, `charpoly_prod_apply`,
    `charpoly_ofLinearCharacter_apply`. Irreducible: `nonempty_equiv_semisimplification_iff_charpoly_eq` and
    `nonempty_equiv_semisimplification_of_isIrreducible` give `R ≅ E`; take the image of `(1, 0)`. Reducible: a
    `Subrepresentation` `W ≠ ⊥, ⊤` has `finrank W = 1` (`Submodule.finrank_lt`, `one_le_finrank_iff`), so
    `finrank_eq_one_iff'` gives the line and the eigenvalues by `choose`.
66. **Trace and determinant on a triangular lattice** (`diag_add_mul_of_charpoly`). Reduce `ρ(g)P = Pτ(g)`
    (`Matrix.map_mul`); `P mod ϖ` invertible (`RingHom.map_det`, `isUnit_iff_isUnit_det`), so
    `τ̄ = P̄⁻¹ρ̄P̄` and `charpoly_units_conj'`. `charpoly_fin_two`, `trace_fin_two`, `det_fin_two` with `τ̄₁₀ = 0`;
    compare coefficients `1` and `0` of `X² − C(1 + c)X + C c`.
67. **The Eisenstein lattice** (`exists_lattice`). `exists_stable_line` with `χ.toHomUnits`, `exists_triangular`,
    then `diag_eq_or_eq_of_trace_det` on `resA`, `resD` (`resA_mul`, `resD_mul`). Case `(χ, 1)`: the second half of
    `ribet_lemma_both` on `τ` with span constant `b·det P²` (`fullRank_conj`); compose `P Q`. Transport
    (`congrSubgroup_le_of_conj`): `det P • (σ(g) − 1) = adj P (ρ(g) − 1) P` (`det_smul_sub_one_eq`), then
    `mul_dvd_mul_iff_right`. Openness by `Subgroup.isOpen_mono`.
68. **From `NewformRep`** (`NewformRep.exists_eisensteinLattice` and the examples).
    `exists_smul_mem_span_of_span_eq_top` over `FractionRing O`; (64) gives the characteristic polynomials; (67)
    the lattice; `conj_eq_one`, `fullRank_conj`, `adjugate_mulVec_eigen`, `adjugate_mulVec_ne_zero` carry the rest, and
    `ā = 1` turns `ε̄(t) ≠ 1` into `HasOrdinaryLine` (`hasOrdinaryLine_galRepS`, through
    `galRepS_localToGaloisGroupS`, which is `galRepS_resS`). Examples: the congruence over `k` is that of `EisensteinCongruences/` over `ZMod ℓ`
    pushed by `ZMod.castHom`; `ψ = extChar …` by `resS_surjective` and `eq_inv_of_mul_eq_one_right`
    (`eq_extChar_of_cycloPow`); `obtain rfl` substitutes `ψ`, and the §3j (L7) theorem finishes with the composed
    lattice `P Q`.
69. **The `ω³` twist from `NewformRep`** (`exists_lattice_swap`, `NewformRep.ribet_H1_line_five_four_three`). Apply
    the second half of `ribet_lemma_both` to the lattice of (67): diagonal `(χ, 1)`. In the examples,
    `eq_extChar_of_cycloPow_swap` (`inv_one`, `mul_one`), `obtain rfl`, then `continuousSMul_charMod_galRepS`,
    `ribet_natCard_H1_five_four_three` for `#H¹ = ℓ` and `ribet_class_selmer` for `z`. The relation on `G_ℚ` is
    `galRepS_resS` backwards. `⟨[z]⟩ = ⊤` by `AddSubgroup.eq_top_of_card_eq`, `Nat.card_zmultiples`,
    `addOrderOf_eq_prime` with `nsmul_H1_charMod_eq_zero`.
70. **`ζ(−3)` as a rational** (`ZetaLoop.lean`, `eq_inv_of_cast_eq_riemannZeta_neg_three`). `Rat.cast_injective`
    into `ℂ`, Mathlib's `riemannZeta_neg_three`, `simp`. Valuations by `padicValRat.div`, `.mul`, `.inv`, `.self`,
    `.of_nat` (now `multiplicity`) and `multiplicity_eq_zero_of_not_dvd`, after rewriting the rational as a quotient
    of `ℕ`-casts (`26/5`, `122`, `120`).
71. **The primitive Selmer group is zero** (`natCard_selmerH1_bot_five_four_nine_eq_zeta`). Relax the zero
    conditions at an auxiliary place `v₀` over `2 ∉ S`: `natCard_selmerH1_le_cycloPow` with `hL` from "zero on `S`"
    and `#H¹(ℚ₂, κ(ω^j)) = 1` (`natCard_H1_cycloPow` with `2^{j}, 2^{j−1} ≢ 1`, by `decide`). Then `#Sel ≤ 1` and
    `Nat.card_pos` give `1 = ℓ^0`.
72. **Relaxed at `q`** (`natCard_selmerH1_strict_five_four_nine_eq_zeta`). Rewrite `r = 1/120` and the valuation
    `1`; §3j's `natCard_selmerH1_strict_five_four_nine` closes.
73. **Ramified at `q`** (`charLocalRes_ne_zero_of_mem_strict_five_four_nine`,
    `NewformRep.ribet_class_ramified_five_four_nine`). If the restriction at `q` vanished, the class would lie in the
    Selmer group with conditions `if w ∈ S then ⊥ else ⊤` (by `mem_selmerH1_iff`, cases `natGen w = q` with
    `natGenerator_injective`, and `natGen w = ℓ` from `strictAtCond`), which has one element (71), so
    `AddSubgroup.eq_bot_of_card_eq`. For `ρ_f`: §3k's class spans `Sel_strict`, so it lies in it
    (`hsel ▸ AddSubgroup.mem_zmultiples _`).
74. **`ζ(−11)` and Ramanujan at primes** (`RibetDelta.lean`). `riemannZeta_neg_ofNat_eq_bernoulli 11` with TauCeti's
    `bernoulli_twelve`, `push_cast`, `norm_num`. `σ₁₁(q) = 1 + q¹¹` by `sigma_apply_prime_pow` at `q¹` and
    `Finset.sum_range_succ`. Then `CharP.intCast_eq_intCast` turns `ramanujanTau_congr` into an equality in `k`.
75. **The class of `ρ_Δ`** (`NewformRep.ribet_class_delta`). As (68): `exists_eisensteinLattice` with (74),
    `obtain rfl := eq_extChar_of_cycloPow (j := 11)` (`11 + 679 = 690`), and `ribet_class_mem_selmerH1` with
    `strictAtCond S 691 τ` (ordinary line at 691, `⊤` elsewhere). Use `have` before `obtain`.
76. **Lower bound and class group** (`NewformRep.le_natCard_selmerH1_delta`, `NewformRep.ribet_delta_classGroup`).
    `addOrderOf_eq_prime` with `nsmul_H1_charMod_eq_zero`, `Nat.card_zmultiples`, `AddSubgroup.card_le_of_le`
    `(zmultiples_le.2 _)`. For the class group, `exists_classGroup_hom_ne_zero_of_locallyTrivial`: the set-up of
    `natCard_selmerH1_le_cycloPow` (`F₀`, `χ`, `hinfl`, `hδ` from `−1`, `hF₀S`), then `by_contra`, `push Not`, and
    `H1_eq_zero_of_locallyTrivial` with `hHerb` from the negation.
77. **A witness for the Steinberg shape** (`SteinbergWitness.lean`, `steinberg_shape_witness`). Take `G` to be the units
    of `iwahori ϖ`, with `t = (1 0; ϖ 1)` and `F = (1 0; 0 q)` built as `Units` by hand. `iwahoriRep (g ^ k)` comes
    from `Int.induction_on` (the inverse via `inv_mul_cancel`), and `conj_zpow` moves `F` inside. `hspan` holds with
    `b = 1`: `single 0 1 1 = (1 1; 0 1) − 1`. `ψ(F) = q̄⁻¹ ≠ q̄` follows from `q̄² ≠ 1`. For `ℤ_[5]`, decide in `ZMod 5`
    through `PadicInt.residueField`.
78. **Kernel checks in blocks** (`KummerLineData.lean`, `lKummerFrom_of_blocks`). The kernel's memory for one
    `decide +kernel` grows with the work (about 0.5 GB per Kummer factor at `ℓ = 61`) and is freed only between
    declarations. Write the product as `lKummerFrom … s n init` (`foldr` over `List.range' s n`), split it by
    `List.range'_append_1` and `List.foldr_append`, store the partial products as data (computed by a Python replica
    of the list functions), and prove each five-factor block as its own theorem; a descending induction joins them,
    and a `match` on `k < 12` hands it the twelve block theorems.
- Pitfalls:
  - `galEquivZMod` needs `open IsCyclotomicExtension.Rat`; `push_neg` is deprecated (`push Not`).
  - The Stickelberger scalar at `ℓ = 691` over `(ZMod 691)ˣ` took three minutes and more than 16 GB by `decide +kernel`
    (the units' `Fintype` and `a⁶⁷⁹` by repeated products). Moved to `ℕ` first (`a⁻⁶⁷⁹ = a¹¹`, `Finset.sum_bij'` to
    `univ.erase 0`, `Finset.sum_erase`, `Fin.sum_univ_eq_sum_range`, `ZMod.natCast_eq_zero_iff`) it takes a second.
  - `exact_mod_cast` does not move `(120 : ℂ)⁻¹` to `ℚ`; `Rat.cast_injective (α := ℂ) (by rw [hr, …]; simp)` does.
  - `padicValNat.mul`, `padicValNat_self`, `padicValNat.eq_zero_of_not_dvd` are deprecated here (`padicValNat` is
    `multiplicity`); `padicValRat.mul`/`.self` with `multiplicity_eq_zero_of_not_dvd` work.
  - `ResidueField` in a `local notation` needs `open IsLocalRing` in the section (the quotation precheck fails
    otherwise); copy `DeligneBridge`'s opens.
  - The coercion `Z1 → H1` needs `ContinuousSMul` in the statement. Without a hypothesis, put it in the conclusion
    (`∃ _ : ContinuousSMul …, …`); a binder of class type is a local instance for the rest of the statement. When
    destructuring such a result, name the instance (`obtain ⟨_, -, -, h⟩`): `-` clears it together with `h`.
  - Inside `theorem NewformRep.foo`, the bare name `foo` resolves to the theorem being declared. Call the root
    theorem by its full name (`TauTrack.GaloisSelmer.ribet_class_kummerLine_five_four_nine`).
  - The `11.4.a.a` example hits `maxRecDepth` while matching the `G_S` types (diagnostics: `galoisGroupS`,
    `maxUnramifiedOutside`, `IntermediateField.adjoin` unfolded); `set_option maxRecDepth 8000` suffices. The `5.4.a.a`
    example does not need it.
  - `adjugate_mulVec_eigen`, `adjugate_mulVec_ne_zero`, `adjugate_mul_eq_of_mul_eq` already exist (`RibetOrdinary`);
    grep before proving transport lemmas.
  - `rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]` fails on `(P.map f).det`; state
    `(P.map f).det = f P.det` from `(RingHom.map_det f P).symm` first.
  - `obtain ⟨…⟩ := ribet_class_mem_selmerH1 …` needs about 300 000 heartbeats at `whnf`; `have h := …` is fast.
    A type mismatch inside a hypothesis lambda (`le_top` for `⊤ ≤ L v`) also surfaced as a `whnf` timeout at the
    declaration. Bisect with `sorry`, and pass `(ψ := ψ)` explicitly to `natCard_selmerH1_le` and `strictAtCond`.
  - `if_pos`/`if_neg` are deprecated at this toolchain: `ite_eq_left`/`ite_eq_right`.
  - `natCard_H1_eq_mul` wants `Kv : Type`, `[FinitePadicExtension Kv p]`; the completions of `ℚ` get it from TauCeti's
    `instFinitePadicExtensionAdicCompletion` with `p = natGenerator v`.
  - `padicEquiv` needs the `Algebra ℚ` instance pinned: `let : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v`. `DivisionRing.toRatAlgebra` is a different instance.
  - `Field.absoluteGaloisGroup Kv` (Mathlib, `AlgebraicClosure`) has no function coercion by itself; write
    `DFunLike.coe (F := Gal(AlgebraicClosure Kv/Kv)) g x`. Bridge to TauCeti's `SeparableClosure` version by
    `coe_absoluteGaloisGroupRestrictEquiv_apply` used with `.trans`, not `rw`.
  - `((x : ZMod ℓ) : κ)` does not coerce; go through `ZMod.castHom (dvd_refl ℓ) κ` and `ZMod.cast_eq_val`.
  - `Nontrivial ℚ_[p]` and `StrongRankCondition ℚ_[p]` time out by search for `p = natGenerator v`; give them by
    `DivisionRing.toNontrivial` and `commRing_strongRankCondition`.
  - `padicValNat.prime_pow` and friends are deprecated; use `Nat.padicValNat_def` with `Nat.multiplicity_prime_pow`.
  - `𝓀[K]` for TauCeti's local fields is the scoped notation of `ValuativeRel` (`open ValuativeRel`), not the `Valued` one.
  - Mathlib's `groupCohomology` needs `k` and `G` in one universe. Put `O` and `G` in `Type u`, and write `charRep.{u}` in
    statements, or elaboration gets stuck on `max` constraints.
  - `charRep` must be an `abbrev`. Otherwise `extFun σ : G → k` does not typecheck as an element of `G → charRep ψ`.
  - `AbsoluteGaloisGroup` is TauCeti's (`open TauCeti`), not Mathlib's.
  - `g • U` needs `open scoped Pointwise`. The coset element is `(fun x ↦ g • x) n`; use `show … (g * n) …`, not
    `rw [smul_eq_mul]`.
  - `IsLocallyConstant` is a plain `def` (preimages open), with no `.congr`. Rewrite the function by `funext` first.
  - `lawKernel (law_sub_coboundary hc x)` does not elaborate: give the function, `lawKernel (c := fun g ↦ c g - (ψ g * x - x))`.
  - `((-30⁻¹ : ℚ)).num = -1` is not `rfl`; `norm_num` or `decide +kernel` proves it.
  - TauCeti's `FilteredFrobeniusModule` files need their oleans built first
    (`lake build TauCeti.Algebra.Category.FilteredFrobeniusModule.Concentrated`).
  - An element `x` of a `ModuleCat.of W (W × W)` object has no `.2` by field notation; state helper lemmas with
    `x : W × W` and apply them by defeq.
  - Rewriting `s 0 = 0` under `E.phi i ⟨s 0, _⟩` hits the membership proof (motive error). Prove
    `∀ hm, E.phi i ⟨s 0, hm⟩ = 0` first and rewrite with that.
  - `TauCeti.periodHom` exists (de Rham periods), and so do several `period`s: our names are `flPeriod`, `flPeriodHom`.
  - Elements of `flPeriod π hπ` live in the `ModuleCat` carrier, not syntactically in `R`. State helper lemmas with
    `x : R` and apply them by defeq. `ζ • (x : R)` still elaborates with the carrier's `SMul`, so `rw [Algebra.smul_def]`
    fails. Use `Eq.trans ?_ (Algebra.smul_def ζ (y : R)).symm` instead.
  - `homRankOneEquiv` needs `E` in the universe of `W` (`concentrated` on `V = W`). So the tame section takes
    `k R : Type`.
  - `Subfield.mem_bot_iff_pow_eq_self` takes `F` and `p` explicitly and needs `CharP F p`. Get that from
    `charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p`.
  - A type synonym `CharMod ψ := κ`: `ψ g * x` with `x : CharMod ψ` has no `HMul`; write `(show κ from x)`. But
    `show … from f` inside a statement leaves a `have` that `rw` cannot see through; use a named cast
    (`CharMod.ofFun ψ f`) instead.
  - `cocycles₁ (charRep ψ)` in a statement needs `charRep.{u}`, or universe unification gets stuck.
  - `(z : H1 G _)` with the module as `_` leaves a metavariable; spell the module out.
  - TauCeti's `RestrictedRamification.Cohomology` needs its oleans built first (about 9800 jobs).
  - `(show κ from x : CharMod ψ)` still has type `κ`, so it does not give a map between two `CharMod` synonyms. Use
    `(id : CharMod ψ₁ → CharMod ψ₂)`.
  - A `def` in a section with `[IsDomain O] [IsDiscreteValuationRing O]` takes both, so lemmas about it cannot `omit` them.
  - `v.adicCompletion K` is a nonarchimedean local field by TauCeti's instance (`isNonarchimedeanLocalField_adicCompletion`,
    finite residue ring found automatically for `𝓞 K`), so `unramifiedH1 (v.adicCompletion K) M` elaborates directly.
  - **The `ℚ_v` instance diamond.** For `K = ℚ`, `Algebra ℚ (v.adicCompletion ℚ)` synthesises as
    `DivisionRing.toRatAlgebra`, while TauCeti's decomposition maps use `instAlgebraAdicCompletion`; lemmas stated at
    `K = ℚ` then fail to apply. State them for a generic number field `K` (`SepClosureEmb K v`, `sepClosureEmbMap`) and
    specialise.
  - A section with `local notation "Ω" => SeparableClosure ℚ` breaks named arguments `(Ω := …)`: the notation fires inside
    the binder name. Give the expected type instead.
  - `IsLocallyConstant z` for `z : G_S → κ` needs a topology on `κ`; state it for `fun h ↦ (z h : CharMod ψ)` and use
    `IsLocallyConstant.iff_continuous`.
  - `nsmul_eq_mul` does not fire on `ℓ • (x : CharMod ψ)`: prove `∀ x : κ, ℓ • x = 0` and apply it by defeq.
  - `rw [← h]` with `h : Nat.card … = 13` fails (the `13` also sits in `Fact (Nat.Prime 13)`): use `(…).trans h.le`.
  - `local instance` declares a global name: `factPrimeThirteen` already exists in `LocalOrder`; use a fresh name.
  - A single `decide +kernel` over both `ℓ = 61` Kummer products "failed to reduce" after 3 minutes; split into stored
    list equalities and `rw` them first.
  - `X ^ 61` written with a literal exponent elaborates through `Monoid.npow`, while `exists_kummerClass`'s `X ^ ℓ` uses
    the subtype's `Pow` on `SeparableClosure ℚ`; matching them at `61` unfolds the power and hits `maxRecDepth` (13 is
    fine). Feed `exists_kummerClass` output to the generic theorem (variable `ℓ`) instead.

