# CS-FRAMES: the square frame at the CM point `i`, arithmetic and spectral (2 Dec 2026)

The square-frame result (`SquareFrameEnergies`, public) said which energies occur. This sheet counts
them, weights them, and reads the weighted count spectrally. It is the trivial-level relative of the
CM-point sums of `CS-PADIC.md` §8a–8b.

## 1. Coordinates
For `γ = (a b; c d) ∈ SL₂(ℤ)`, the Cayley transform to the disc gives `γ ↦ [[α, β], [β̄, ᾱ]]`, with
- `2α = (a + d) + i(b − c)`,
- `2β = (a − d) − i(b + c)`,
- `|α|² − |β|² = 1`.

The frame energy is `n = |2β|² = (a − d)² + (b + c)²`, and `|2α|² = n + 4`. Also
`a² + b² + c² + d² = n + 2 = 2 cosh d(i, γi)`. So the energy is the hyperbolic distance from `i`, and
the frame bijection `(a, b, c, d) ↦ (2β̄, 2α)` is the Cayley transform written in integers.

## 2. Counting (Lean, `TauTrack/Hub/FrameCount.lean`)
- `card_framesSL`: `#{γ : energy n}` is
  - `16·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n + 4)` for even `n ≥ 2`;
  - `8·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n + 4)` for `n ≡ 1 (4)`;
  - `0` for `n ≡ 3 (4)`.
- `frame_moment_even`: for even `n`,
  `Σ_{γ : energy n} (2α)^k = r₂(n) · c_k(n + 4)`, where `c_k(N) = Σ_{u²+v²=N} (u + vi)^k`.
- `frame_moment_one_mod_four`: for `n ≡ 1 (4)`,
  `2 Σ_{γ : energy n} (2α)^k = r₂(n) · c_k(n + 4)`. Swapping the first pair, `swapFirst_bijOn`, carries the
  matched pairs onto the unmatched ones, so the matched sum is half the product sum.
- `latticeMoment_eq_zero`: `c_k(N) = 0` unless `4 ∣ k`. Multiplication by `i` permutes the
  representations.

The Cayley package (Lean, `TauTrack/Hub/CayleyFrame.lean`), with `A = 2α`, `B = 2β` as Gaussian integers:
- `norm_A_sub_norm_B`: `N(A) − N(B) = 4` (the determinant), and `norm_A_add_norm_B`.
- `A_mul`, `B_mul`: `2A(γδ) = A(γ)A(δ) + B(γ)B̄(δ)` and `2B(γδ) = A(γ)B(δ) + B(γ)Ā(δ)`. This is the
  `SU(1, 1)` product, doubled.
- `A_inv`, `B_inv`: `A(γ⁻¹) = Ā` and `B(γ⁻¹) = −B`.
- `A_sub_star_B`: `A − B̄ = 2(d − ci)`, the parity condition.
- `cayley_injective` and `cayley_surjective`: `γ ↦ (A, B)` is a bijection from `SL₂(ℤ)` onto
  `{(A, B) ∈ ℤ[i]² : N(A) − N(B) = 4, A ≡ B̄ mod 2}`.
- `B_eq_zero_iff`, `A_mul_of_B_eq_zero`, `B_mul_of_B_eq_zero`: energy zero is exactly the stabiliser of
  `i`, and on it `A/2` is a homomorphism to `ℤ[i]ˣ`.
- `cosh_dist_I_smul`: `cosh d(i, γi) = 1 + N(B)/2`. So `N(B) = 4 sinh²(d/2)` (`norm_B_eq_sinh_sq`) and
  `N(A) = 2 cosh d + 2` (`norm_A_eq_cosh`). The frame energy *is* the hyperbolic displacement of `i`,
  proved against Mathlib's metric on `ℍ`.

All three use only the standard axioms. The divisor sums `(1⋆χ₋₄)` are the coefficients of the weight-one
Eisenstein series `θ²` of `ℚ(i)`. The moments `c_k` are the coefficients of the CM form
`4θ_k = Σ_{α ∈ ℤ[i]} α^k q^{Nα}` of weight `k + 1`.

## 3. The spectral side (asserted, `scripts/numerics/frame_bergman_at_i.py`)
- **Bergman kernel at `i`.**
  `Σ_{γ ∈ SL₂(ℤ)} ᾱ^{−k} = (8π/(k − 1)) Σ_f |f(i)|²/⟨f, f⟩`, summed over eigenforms of level one. It is
  checked to 10⁻¹⁵ at `k = 12, 16, 20`. By §2 the left side is the shifted convolution
  `2^k Σ_N ε(N) r₂(N − 4) c_k(N)/N^k` of `θ²` against `θ_k`.
- **Sign.** For `k ≡ 2 (4)` both sides vanish. On the lattice side, `c_k = 0` is in Lean. On the form
  side, `f(i) = 0`. This is the same pattern as `S(l) = 0` at sign `−1` in CS-PADIC §8b.
- **Chowla–Selberg.** `f(i)(π/ϖ)^k = 1/64, 3/64, 9/64` for `Δ, ΔE₄, ΔE₈`. Here `ϖ` is the lemniscate
  period, and `E₄(i) = 3(ϖ/π)⁴`.
- **The CM value is a central value.** `L(f × θ_k, k) = 2^{2k−2} π^{k+1} |f(i)|²/(k − 1)!`.
  - The conductor is 16 and the sign is `+1`.
  - Checked to 10⁻³⁰, 10⁻²⁵ and 10⁻¹⁸ at `k = 12, 16, 20`.
  - There is no Petersson norm: the character `θ_k` has the larger weight, as for `S(l)`.
  - Note that `L(f, k/2)·L(f ⊗ χ₋₄, k/2)` is the wrong partner: the twist has sign `−1`, so it vanishes.
- **A Petersson norm from frames.** `⟨Δ, Δ⟩ = (8π/11)(ϖ/π)^{24}/(4096 Σ_γ ᾱ^{−12})`. The lattice
  count of `SL₂(ℤ)` around `i` computes `⟨Δ, Δ⟩`.

## 4. The chain, in one line
frame count (σ-type divisor sums, Lean) → weighted by `ᾱ^{−k}`, a shifted convolution of `θ²` and
`θ_k` → Bergman kernel `Σ|f(i)|²/⟨f,f⟩` → CM values `f(i) ∈ ℚ·(ϖ/π)^k` → central values
`L(f × θ_k, k)`. CS-PADIC §8a–8b runs the same chain at conductor 6, with a character
of `Pic(ℤ[6i])` and the form `η(2z)³η(6z)³` in place of the level-one forms.

## 5. Classical links
- Petersson: the Bergman/Poincaré kernel.
- Zagier (1977), "Modular forms whose Fourier coefficients involve zeta-functions of quadratic
  fields": kernel identities with shifted convolutions.
- Chowla–Selberg.
- Bertolini–Darmon–Prasanna: central values in the dominant-character range as squares of CM values.
- Hyperbolic lattice-point counting (Selberg, Patterson).

## 6. Open
- (Closed 2 Dec 2026.) Liouville's formula for `x² + y² + 3z² + 3w²` is in Lean (§8.5), by lattice
  classes and the norm-doubling similitude `(u, v) ↦ (u + v, u − v)`; (IIa) and (IIb) were not needed.
- The constants `2^{2k−2}π^{k+1}/(k − 1)!` (at `i`) and `2^{2k+1}π^{k+1}y₀^k/(3^{5/2}(k − 1)!)` (at `ρ`) as
  theorems (Rankin–Selberg unfolding against `θ_k`); a uniform formula in the discriminant is not yet
  guessed from two points.
- The Maass-form version, with the trivial character and `|u_j(i)|²`. There the odd forms vanish at
  `i`, the third instance of the sign pattern.

## 7. Tie-ins with the corpus (scan of 2 Dec 2026)
- **σ anchor at level 12** (`scripts/numerics/hauptmodul12_sigma.py`, exact `q`-series to `q^400`). The
  Hauptmodul `t = η(4z)⁴η(6z)²/(η(2z)²η(12z)⁴)` of CS-PADIC §8 satisfies
  - `D log t = −1 − Σ_d r_d d Σ σ(n) q^{dn}`, with `(r₂, r₄, r₆, r₁₂) = (−2, 4, 2, −4)`. This is the
    eta-monoid rule: exponents add, and log-derivatives are `E₂(dz)` combinations (S51
    `logDeriv_eta_div_eta_mul`, ETA-MONOID).
  - `D log t = −φ(−q²)²φ(−q⁶)²`, the theta series of `x² + y² + 3z² + 3w²` at `−q²`.
  
  Equating the two is Liouville's formula
  `r(n) = 4σ(n) − 8σ(n/2) − 12σ(n/3) + 16σ(n/4) + 24σ(n/6) − 48σ(n/12)`. The coordinate `t` of the CM
  orbit is therefore a σ-object. Its level-3 analogue is in Lean: `θ log(c³/b³) = a²`
  (S56 `CubicSystem.logDeriv_c_div_b`). At level 4 the analogue is Jacobi's four squares
  (S56 `Ladder32Eta`).
- **The sign pattern, both sides in Lean.** `latticeMoment_eq_zero` (moments vanish unless `4 ∣ k`) is the
  lattice side of S56 `CMZeros.levelOne_apply_I_eq_zero` (`f(i) = 0` unless `4 ∣ k`). The Bergman
  identity of §3 connects the two.
- **Hyperbolic distance.** `cosh_dist_I_smul` is the `z = i` case of the systole formula
  (`morley-smith-formal`, `ModularSystole.cosh_dist_smul`). Here it is proved directly in tau-track.
- **Eta quotients at level 12.** `t`, `θ₁` and `f₂ = η(2z)³η(6z)³` are elements of the eta monoid (S69
  `EtaCharMul`, `Eta26Form`). `2c_n = Σ_{a²+3b²=n}(a² − 3b²)` (S69 `EtaLattice`) is the `ℤ[ρ]` lattice
  moment, the conductor-12 twin of `c_k`.

## 8. The hexagonal frame at `ρ` (2 Dec 2026, later)

### 8.1 Coordinates (Lean, `TauTrack/Hub/HexCayley.lean`)
At a CM point `z₀` the Cayley coordinates times `z₀ − z̄₀` are integral. At `i` the factor is `2i`; at
`ρ = (−1 + √−3)/2` it is `√−3`, the ramified prime of `ℤ[ρ]`:
- `√−3·α = (c − b) + dρ − aρ̄`, `√−3·β = b + (a − d)ρ − cρ̄`, both in `ℤ[ρ]`.
- Doubled into Mathlib's `ℤ[√−3]`: `Ã = (a − 2b + 2c − d) + (a + d)√−3`, `B̃ = (−a + 2b + c + d) + (a + c − d)√−3`.

Proved:
- `normH_A_sub_normH_B`: `N(Ã) − N(B̃) = 12`.
- `Ah_mul`, `Bh_mul`: `2√−3·Ã(γδ) = ÃÃ′ − B̃B̃̄′` and `2√−3·B̃(γδ) = ÃB̃′ − B̃Ã̄′`.
- `Ah_inv`, `Bh_inv`: `Ã(γ⁻¹) = −Ã̄` and `B̃(γ⁻¹) = −B̃`.
- `Ah_add_Bh`: `Ã + B̃ = 3c + (2a + c)√−3`, so `Ã ≡ −B̃` modulo `√−3`.
- `hex_injective`, `hex_surjective`: a bijection onto the pairs with `N(Ã) − N(B̃) = 12`, both in `2ℤ[ρ]`,
  and `3 ∣ Re(Ã + B̃)`.
- `Bh_eq_zero_iff`: the six matrices fixing `ρ`.
- `cosh_dist_smul_self`, for every `z`: `cosh d(z, γz) = 1 + |cz² + (d − a)z − b|²/(2(Im z)²)`. This is
  the systole formula of `morley-smith-formal`, now in tau-track.
- `cosh_dist_rho_smul`: `cosh d(ρ, γρ) = 1 + N(B̃)/6`. So the hexagonal energy `n = N(B̃)/4` is
  `3 sinh²(d/2)`; at `i` it was `4 sinh²(d/2)`.

### 8.2 Counting (Lean, `TauTrack/Hub/HexFrameCount.lean`)
- `card_hexFramesSL`: `#{γ : energy n}` is `36·(1⋆χ₋₃)(n)·(1⋆χ₋₃)(n + 3)` for `3 ∣ n`,
  `18·(…)(…)` for `n ≡ 1 (3)`, and `0` for `n ≡ 2 (3)`. This is the pattern at `i` with
  `(2, 4, χ₋₄)` replaced by `(√−3, 3, χ₋₃)`. Negating `X` exchanges matched and unmatched pairs.
- `hexMoment_eq_zero_of_odd`, `hexMoment_eq_zero_of_not_three_dvd`: the moments
  `Σ_{U²+3V²=4N}(U + V√−3)^k` vanish unless `6 ∣ k`, through `−1` and the rotation by `ρ`
  (`rotRho_bijOn`). This is the lattice side of `f(ρ) = 0` for `6 ∤ k`.
- `hexFrame_moment_three_dvd`, `hexFrame_moment_one_mod_three`: the energy shells of `Σ_γ Ã^k` are
  `r(n)·c_k(n + 3)`, halved for `n ≡ 1 (3)`.

### 8.3 Liouville, the weight-one half (Lean, `TauTrack/Hub/HexSublattice.lean`)
- `three_mul_ncard_normThree`, `ncard_normThree_divisors`:
  `3·#{x² + 3y² = N} = r(N) + 2r(N/4)`, i.e. `#{x² + 3y² = N} = 2(1⋆χ₋₃)(N) + 4(1⋆χ₋₃)(N/4)`.
  - As theta series this is **(I)** `3φ(q)φ(q³) = a(q) + 2a(q⁴)`.
  - Proof: `ℤ[√−3]` is the preimage of `𝔽₂ ⊂ 𝔽₄ = ℤ[ρ]/2`, and multiplication by `ρ` cycles the three
    non-zero classes, so a third of the elements outside `2ℤ[ρ]` lie in `ℤ[√−3]`. It is the frame
    argument once more, with classes modulo `2` in place of energy shells.
- Liouville's formula is `3φ(q)²φ(q³)² = a(q)² − 2a(q²)² + 4a(q⁴)²`, because `a²` is a σ-series
  (S56 `logDeriv_c_div_b`). Given (I), it is equivalent to
  **(II)** `a(q)² − 2a(q)a(q⁴) − 3a(q²)² + 4a(q⁴)² = 0`.
- With `a(q) − a(q⁴) = 6qψ(q²)ψ(q⁶)` (the odd part), (II) becomes `a(x)² − a(x²)² = 12xψ(x)²ψ(x³)²`.
  That is the product of
  - **(IIa)** `a(q) + a(q²) = 2ψ(q)³/ψ(q³)` and
  - **(IIb)** `a(q) − a(q²) = 6qψ(q³)³/ψ(q)`.
- All of these are asserted to `q⁴⁰⁰` in `scripts/numerics/hauptmodul12_sigma.py`. (IIa) and (IIb) are
  cubic identities of the Borweins' kind (from memory; the exact source still to be checked). They are
  not in Lean, and §8.5 shows they are not needed: (II) is a lattice statement in its own right.

### 8.5 Liouville's formula in Lean (`TauTrack/Hub/LiouvilleTwelve.lean`, `LiouvilleSigma.lean`)
- **Statement** (`liouville_twelve`). For `n ≥ 1`,
  `#{x² + y² + 3z² + 3w² = n} = 4σ(n) − 8σ(n/2) − 12σ(n/3) + 16σ(n/4) + 24σ(n/6) − 48σ(n/12)`.
- **The lattice step** (`three_mul_ncard_Q`). Let `T(m)` be the pairs `(z₁, z₂) ∈ ℤ[ρ]²` with
  `N(z₁) + N(z₂) = m`. Then
  `3·#Q(n) + 2·#T(n/2) = #T(n) + 4·#T(n/4)`.
  The proof is a count over the 16 classes of `(ℤ[ρ]/2)² = 𝔽₄²`.
  - Multiplying either coordinate by `ρ` cycles the three non-zero classes of `𝔽₄`
    (`F_rot_left`, `F_rot_right`), so a class count depends only on which coordinates are zero:
    `#T(n) = F₀₀ + 3s₁ + 3s₂ + 9t` (`card_Tf`).
  - `ℤ[√−3]²` is the classes in `𝔽₂²`: `#Q(n) = F₀₀ + s₁ + s₂ + t` (`card_even`, `ncard_Q`).
  - The isotropic line `z₁ ≡ z₂ (mod 2)` has `F₀₀ + 3t` elements (`card_diag`). It is the image of `T(n/2)`
    under the **norm-doubling similitude** `(u, v) ↦ (u + v, u − v)`
    (`Nm_add_Nm_sub`, `card_diag_two_mul`); for odd `n` it is empty apart from `F₀₀ = 0`
    (`card_diag_odd`).
  - `F₀₀ = #T(n/4)` (both coordinates in `2ℤ[ρ]`, `F_zero_four_mul`).
  - Eliminating `s₁ + s₂` and `t` gives the identity.
- **The σ step** (`card_Tf_sigma`). `#T(m)` is the `m`-th coefficient of `a(q)²`, and S56 `thetaHex_sq`
  gives `a² = 1 + 12S − 36S(x³)`, so `#T(m) = 12σ(m) − 36σ(m/3)`. Substituting at `n`, `n/2`, `n/4`
  (`sig_comp`) gives the six terms.
- **What this says.** Weight one (§8.3) used the cyclic action of `ρ` on `𝔽₄`. Weight two adds the one
  further symmetry of `𝔽₄²` that preserves `N(z₁) + N(z₂)` up to the factor 2: the matrix
  `[[1, 1], [1, −1]]`, i.e. `(1 + i)` acting on `ℤ[ρ] ⊗ ℤ[i]`. It is the genus-2 Cayley picture in the
  smallest case: a `2 × 2` matrix over `ℤ[i]` with `HH* = 2I`, acting on the `ℤ[ρ]`-lattice `A₂ ⊕ A₂`.
- **Classical links.** The formula is Liouville's (19th century; modern proofs by theta functions are
  in the work of Alaca, Alaca and Williams — from memory, exact reference to check). The similitude
  step is the classical relation between `ℤ[ρ]²` and its sublattice `{z₁ ≡ z₂ mod 2}`, the same device
  as `r₄(n) − r₄(n/2)` arguments for four squares. Our route reaches Liouville's formula
  through S56's cubic identity `a² = 1 + 12S − 36S(x³)` (itself proved from the Borweins' `a³ = b³ + c³`
  in our own way) and the class count; the Borwein identities (IIa), (IIb) are bypassed.

### 8.4 Spectral side at `ρ` (asserted, `scripts/numerics/frame_bergman_at_rho.py`)
- **Bergman kernel**: `conj(2√−3)^k Σ_n ε(n) r(n) c_k(n + 3)/(4(n + 3))^k = (8π/(k − 1)) y₀^k Σ_f |f(ρ)|²/⟨f, f⟩`.
  Here `y₀ = √3/2`, and the identity is checked at `k = 12, 18, 24, 30`; the constant is the same as at `i`.
- **Chowla–Selberg**: `Δ(ρ) = −27(Ω/2π)¹²` and `(ΔE₆)(ρ) = −5832(Ω/2π)¹⁸`, with `Ω = Γ(1/3)³/(2π)`.
- **Central values over `ℚ(√−3)`**: `L(f × θ_k, k) = 2^{2k+1}π^{k+1}y₀^k|f(ρ)|²/(3^{5/2}(k − 1)!)`.
  Here `θ_k = Σ_𝔞 x_𝔞^k q^{N𝔞}`, the Rankin–Selberg conductor is `9`, and the identity holds at
  `k = 12, 18` and for both embeddings at `k = 24`.
- **Corollary**: the ratio of the two weight-12 frame sums (at `i` and at `ρ`) is
  `|Δ(i)|²/(y₀¹²|Δ(ρ)|²)`, a ratio of Chowla–Selberg periods with `⟨Δ, Δ⟩` cancelled.

## 9. Twists and higher genus (the author's questions, 2 Dec 2026)
- **Other imaginary quadratic fields.** The construction works at every CM point `z₀`:
  `(z₀ − z̄₀)α, (z₀ − z̄₀)β ∈ O`, and `N(A) − N(B) = |D|`. For class number one (`D = −3, −4, −7, −8,
  −11, −19, …`) the frame count is `r_K(n)·r_K(n + |D|)`, corrected on the classes modulo the
  different. For class number above one, the CM points of a class group are summed, as in CS-PADIC §8
  over `Pic(ℤ[6i])`.
- **Which L-functions appear (terminology).**
  - Holomorphic weight `k` gives Rankin–Selberg products `L(f × θ_{ψ^k})` with Hecke characters of
    infinity type `k` (the BDP range): §3 at `i`, §8.4 at `ρ`.
  - The quadratic twist `L(f ⊗ χ_D)` belongs to the *trivial* character. There
    `L(f_K, s) = L(f, s)L(f ⊗ χ_D, s)`, and it is seen by the unweighted count (`k = 0`). That count is
    the hyperbolic lattice-point count, whose spectral side runs over Maass forms with
    `|u_j(z₀)|² ∝ L(u_j, ½)L(u_j ⊗ χ_D, ½)` (Waldspurger; Zhang for this form).
  - So "twisting by ℚ(√−3)" means sitting at `ρ`. Holomorphic weights give Hecke-character twists;
    weight zero gives the quadratic twist by `χ₋₃`.
- **Higher genus.** The Cayley transform of `Sp(2g, ℝ)` sends `γ = (A B; C D)` to `[[P, Q], [Q̄, P̄]]`,
  with `2P = (A + D) + i(B − C)` and `2Q = (A − D) − i(B + C)`. These are Gaussian-integer `g × g`
  matrices satisfying `PP* − QQ* = 1` and `PQᵀ = QPᵀ`, and the frame energy becomes the Hermitian matrix
  `4QQ*`.
  - At `Z₀ = iI₂` (the point of `E_i × E_i`, S62) the count is graded by Hermitian `ℤ[i]`-matrices.
    These are Fourier-coefficient territory: Hermitian and Siegel Eisenstein series, S65.
  - The spectral side is `Σ_F |F(iI₂)|²/⟨F, F⟩`. Pulled back to `ℍ × ℍ` (Garrett, S62), `F(i, i)`
    involves the genus-one values `g(i)`, and Ichino's pullback formula puts `L(½, Sym²g × F)` there
    (for Saito–Kurokawa lifts).
  - Done for the coordinates in every genus (2 Dec 2026, §11); the spectral side is not started.

## 10. The June fugue (search of 2 Dec 2026; facts only)
What the June material has, from `hsln-archive` and `fugue-exploration`:
- the disc picture of `E₄ = Θ_{E₈}` under `τ ↦ (τ − i)/(τ + i)`, with `ρ` at Cayley radius `2 − √3`
  (`fugue-exploration/scripts/render.py`, `geom.py`);
- `r₂ = 4(1⋆χ₋₄)` and the hexagonal `6(1⋆χ₋₃)`;
- the radii of the zeros of `E₄` in the `q`-disc, `|q(γρ)| = exp(−π√3/(c² − cd + d²))`, indexed by
  hexagonal norms;
- genus-2 representation numbers of `E₈` for the Siegel theta;
- `τ` through `Δ`'s product, Hecke relations and `691`.

It has no Siegel disc, no `SU(1, 1)` matrices, and no link between `τ` and lattices. The present work
supplies those links:
- `c² − cd + d² = N(cρ + d)` is the hexagonal norm of the frame;
- `E₄(ρ) = 0` is the `k ≡ 4 (6)` case of `hexMoment_eq_zero_of_not_three_dvd` through the kernel;
- at weight 12 the frame sum at `i` or `ρ` is `(8π/11)y₀¹²|Δ(z₀)|²/⟨Δ, Δ⟩`, so `Δ`, and through it `τ`,
  is what the weight-12 frame count measures.

## 11. Every genus, and the link-ups (2 Dec 2026, late)

### 11.0 The top line: frame counts are Dedekind-zeta coefficients (3 Dec 2026)
From the side note an unpublished working note (fork session), checked and asserted here.
- **Genus one.**
  - For `γ = (a b; c d) ∈ SL₂(ℤ)`, put `u = (a + d) + i(b − c)` and `v = (a − d) + i(b + c)`. Then
    `|u|² = n + 4`, `|v|² = n` and `u ≡ v (mod 2)`, where `a² + b² + c² + d² = n + 2`;
    `ad − bc = 1` is automatic.
  - Hence, with `1 ⋆ χ₄ = r₂/4` the coefficients of `ζ_{ℚ(i)} = ζ·L(χ₄)` (Jacobi):
    - `#{γ} = 8·(1 ⋆ χ₄)(n(n + 4))` for `n` odd;
    - `#{γ} = 16·(1 ⋆ χ₄)(n'(n' + 2))` for `n = 2n'`.
  - The two cases are the parity condition `v ≡ n (2)` and the halving `Vt_halve` (shift 4 → 2).
  - Asserted for `n ≤ 60` (`scripts/numerics/siegel_count_genus2.py`).
- **Genus two.**
  - `N(E) = 32·[c·Im b ∈ (b, b̄, c − a)]·w(E)·#{𝔫 ⊂ O_K : 𝔫c(𝔫) = (e(e + 4)), class condition}`,
    with `K = ℚ(√D, i)` and `F = ℚ(√D)` (§11.5–11.8).
  - These are ideal counts of relative norm `e(e + 4)`, i.e. coefficients of
    `ζ_K/ζ_F = L(χ_{K/F})` on one ideal class.
  - The 2-part (parity, halving, the per-`E` criterion, the stabiliser weight `w(E)`) is the local
    factor at 2. The ring class characters at odd `p | f/2` come from the conductor of `ℤ[i][e]`.
- **One rung up.** `ℚ` becomes `F` and `ℚ(i)` becomes `K`. This is the June corpus's "`ζ ⋆ χ`
  counts lattice points", one level up the tower.
- **Split energies (asserted, `tr E ≤ 11`).**
  - `N(diag(n₁, n₂)) = 2·N₁(n₁)·N₁(n₂)` for `n₁ ≠ n₂`. The factor 2 is `32/(4·4)`, the ratio of
    stabilisers.
  - At `n₁ = n₂` frames mixing the two factors appear:

    | `n` | `N(nI)` | `2N₁(n)²` |
    |---|---|---|
    | 1 | 768 | 512 |
    | 2 | 1024 | 0 |
    | 3 | 1024 | 0 |
    | 4 | 1152 | 512 |
    | 5 | 2816 | 512 |

    This is "the split" seen in the counts: maps between the factors appear only when they match.
  - These spectra have `D = 0`, outside the norm route.
- **The commutator (Lean, `energy_Vt_commutator`).** `E𝒱 − 𝒱E = −2i·𝒱·Im E`: the cross-coupling
  `Im E` alone measures how far `E` and `𝒱` fail to commute.
- **Open.** The scalar energies `E = nI` count symmetric `𝒱` with `𝒱𝒱ᴴ = n(n + 4)·I` and
  `𝒱 ≡ n (2)`: `N(nI)/32 = 24, 32, 32, 36, 88` for `n = 1, …, 5`. This is a count of quaternion type,
  with no closed form yet.

### 11.1 Coordinates (Lean, `TauTrack/Hub/SiegelCayley.lean`)
For `M = (A B; C D)` with integer `g × g` blocks, put `P̃ = (A + D) + i(B − C)` and
`Q̃ = (A − D) − i(B + C)`, Gaussian `g × g` matrices (twice the Cayley blocks at `iI_g`).
- `cayley_relations_iff`, `mem_symplecticGroup_iff`: `P̃P̃ᴴ − Q̃Q̃ᴴ = 4` and `P̃Q̃ᵀ = Q̃P̃ᵀ` hold exactly
  when `M ∈ Sp(2g, ℤ)` (Mathlib's `symplecticGroup`, `J = (0, −1; 1, 0)`).
- `cayley_injective`, `cayley_surjective`: `M ↦ (P̃, Q̃)` is a bijection onto the pairs satisfying the two
  relations with `P̃ ≡ Q̄̃ (mod 2)` (`P_sub_conj_Q`: `P̃ − Q̄̃ = 2(D − iC)`).
- `P_mul`, `Q_mul`: `2P̃(MN) = P̃P̃' + Q̃Q̄̃'`, `2Q̃(MN) = P̃Q̃' + Q̃P̄̃'`.
- `trace_energy`: `tr(Q̃Q̃ᴴ) = Σ M_{kl}² − 2g`.
- `Pt_diagonal`, `Qt_diagonal`, `energy_diagonal`: on `SL₂(ℤ)^g` the coordinates are `diag(A(γ_k))`,
  `diag(B(γ_k))` of §1, and `E = Q̃Q̃ᴴ = diag(N(B(γ_k)))`.
- The algebra runs through `mk X Y = X + iY` for integer matrices (`mk_mul`, `mk_conjTranspose`,
  `mk_inj`), so every identity is a statement about integer matrices, proved by `noncomm_ring`.

### 11.2 The genus-2 count (asserted, `scripts/numerics/siegel_frame_genus2.py`)
- The count through `(P̃, Q̃)` agrees with brute force over `Sp(4, ℤ)` at every trace energy `≤ 6`:
  `32, 256, 768, 1024, 3840, 6400, 4096`.
- Energy `0` has 32 elements: `P̃ = 2U` with `U` a monomial unitary matrix over `ℤ[i]`, the group
  `μ₄ ≀ S₂`. This is the automorphism group of `E_i × E_i` with its product polarisation (classical).
- `charpoly(MMᵀ)(x) = x² · charpoly(E)(x + 1/x − 2)`, exactly. So the eigenvalues of the energy
  matrix are `4 sinh² t_k`, where `e^{±t_k}` are the singular values of `M`. In other words, `E` is the
  Cartan projection: the vector-valued distance from `iI₂` to `M(iI₂)`. At `g = 1` this is
  `N(B) = 4 sinh²(d/2)` (`CayleyFrame.norm_B_eq_sinh_sq`).
- The counts `N(E)` are printed beside the Hermitian representation numbers `r(E)`, `r(4 + E)` of
  `ℤ[i]²`. The ratio is not constant. What replaces the genus-one rule "`r₂(n)r₂(n + 4)` corrected on
  classes" is open.

### 11.3 Link-ups with the corpus, as theorems (2 Dec 2026, night)
All of these are in Lean with the standard axioms (commits a898c73, 90e7b76).
- **L1, the split and S62's coupling** (`Hub/SiegelS62Bridge.lean`).
  - `cayley_splitSp`: on S62's `splitSp γ₁ γ₂`, `P̃ = diag(A(γ₁), A(γ₂))`, `Q̃ = diag(B(γ₁), B(γ₂))`, and
    `x = 0`.
  - The bottom block in Cayley form is `G = D − iC`, with `P̃ − Q̄̃ = 2G`. `det_G` gives
    `det G = (d − a) − i(b + c)` in S62's Plücker coordinates, and `j_at_I_eq_conj_det` gives
    `j(γ, iI₂) = conj(det G)`. The coupling `x` drops out because it pairs with `τ = 0`.
    `det_P_sub_conj_Q`: `det(P̃ − Q̄̃) = 4 det G`.
  - `plX_eq_im`: `x = Im(Ḡ₀₀G₁₀)`. `gram_G_one_zero_im`: the second column contributes `−x`, so
    `(GGᴴ)₁₀` is real. So `x` is the imaginary part that cancels between the two columns of `G`.
  - `coupling_independent`: `x` and the off-diagonal energy `E₀₁` are different invariants. One
    explicit element has `x = 0`, `E₀₁ = 1`; another has `x = 1`, `E₀₁ = 0`. Matching `E₀₁` with S62's
    `x`, as proposed in §11.3's first version, is therefore false as an identity. What holds is that
    both vanish on the split part, and that `x` is the part of the bottom row invisible at `iI₂`.
- **L2, the distance** (`Hub/SiegelLinks.lean`).
  - `energy_eq_gram`: `E = (S₁₁ + S₂₂ − 2) + i(S₁₂ − S₂₁)` for the Gram matrix `S = MMᵀ`.
  - `gram_mul_J_gram`: `S·(JSJᵀ) = 1`.
  - `gram_add_inv`: `S + S⁻¹ = (X Y; −Y X)` with `E + 2 = X + iY`.
  
  Hence the eigenvalues of `E` are `λ + λ⁻¹ − 2 = 4 sinh² t` over the eigenvalues `λ = e^{2t}` of `S`.
  This is the Lean form of the exact charpoly check of §11.2.
- **L3, Hecke operators and Liouville.**
  - `cayley_relations_iff_mul`: `P̃P̃ᴴ − Q̃Q̃ᴴ = 4m`, `P̃Q̃ᵀ = Q̃P̃ᵀ` ⟺ `MJMᵀ = mJ` (multiplier-`m`
    similitudes, the Hecke double cosets).
  - `liouville_frame`: Liouville's map `(1 −1; 1 1)` is the multiplier-2 frame with `Q̃ = 0` and
    `P̃ = 2(1 − i)`.
  - `Hub/LiouvilleZeta12.lean`: `ℤ[ρ]² = ℤ[ρ] ⊕ iℤ[ρ] = ℤ[ζ₁₂]`, with `N((a + bi)p) = (a² + b²)N(p)`
    (`NmSum_gaussAct`) and the `ℤ[i]`-action commuting with `ρ` (`gaussAct_rot`). The ideal `(1 + i)`
    is exactly the isotropic line `{cl z₁ = cl z₂}` (`mem_range_one_add_I_iff`), and `(1 + i)² = (2)`
    (`mem_range_two_iff`).
  
  So Liouville's identity is `3·#Q(n) = #T(n) − 2·#(𝔭 ∩ T(n)) + 4·#(𝔭² ∩ T(n))` for the prime
  `𝔭 = (1 + i)` of `ℤ[ζ₁₂]` above 2. Its residue field is `𝔽₄`, because 2 is inert in `ℤ[ρ]`
  (`card_prime_multiples`). This ties Liouville's formula to the ring `ℤ[ζ₁₂]` of S67/S69.
- **L4, Hermitian forms and the stabiliser** (`Hub/SiegelLinks.lean`, `Hub/SiegelStabiliser.lean`).
  - `energy_isHermitian`, `Pt_Pt_eq`: `E` is Hermitian, and `P̃P̃ᴴ = 4 + E`.
  - `energy_mul_unitary`: `E(Mk) = E(M)`, so `E` is a function of the point `M(iI_g)`.
    `energy_unitary_mul`: `E(kM) = UEUᴴ`.
  - `stabiliser_iff`: the stabiliser is `U_g(ℤ[i])`, i.e. `M = (X Y; −Y X)` with `X + iY` unitary.
  - `ncard_unitary_two`, `ncard_stabiliser_two`: it has 32 elements when `g = 2` (finite check by
    `decide` over entries in `{0, ±1, ±i}`).
  
  The counts `N(E)` for `E ≠ 0` are reduced to a `2 × 2` problem in §11.4.
- **L5, the hexagonal frame in every genus** (`Hub/HexSiegel.lean`). At `ρI_g`:
  - `Ã = (A − 2B + 2C − D) + (A + D)√−3` and `B̃ = (−A + 2B + C + D) + (A + C − D)√−3`.
  - `hex_relations_iff`: `ÃÃᴴ − B̃B̃ᴴ = 12` and `ÃB̃ᵀ = B̃Ãᵀ` ⟺ `Sp(2g, ℤ)`.
  - `hexA_mul`, `hexB_mul`: the group law with `2√−3`.
  - `hex_injective`, `hex_surjective`: a bijection onto the admissible pairs.
- **The model in one line.** The pieces used are:
  - integer polynomial Cayley coordinates at a CM point, in every genus;
  - a unit of the CM order acting on residue classes;
  - one prime of `ℤ[ζ₁₂]` above 2;
  - one σ-identity from S56.
  
  From these come `SL₂(ℤ)` and `Sp(2g, ℤ)` as Gaussian or Eisenstein pairs, the frames at `i` and
  `ρ`, the vanishing of moments, Liouville's formula, the stabiliser, the energy as Cartan projection,
  and the meeting point with S62's Plücker coordinates.
- **Open.**
  - A closed formula for `#Sym(E)` (§11.4); the norm route is §11.5.
  - `E` as a function of `Z = M(iI)` written out (`Y + XY⁻¹X + Y⁻¹ − 2 + i(XY⁻¹ − Y⁻¹X)`, from
    `S = MMᵀ`; not in Lean).
  - The spectral side in genus 2.

### 11.4 The genus-2 count through the symmetric square root (2 Dec 2026, late)
In Lean with the standard axioms (`Hub/SiegelCount.lean`). Asserted for `tr E ≤ 11` in
`scripts/numerics/siegel_count_genus2.py`.
- **The object.** Put `𝒱 = P̃Q̃ᵀ`, a Gaussian `g × g` matrix. For `M ∈ Sp(2g, ℤ)`:
  - `Vt_transpose`: `𝒱` is symmetric (this is the relation `P̃Q̃ᵀ = Q̃P̃ᵀ`);
  - `Vt_mul_conjTranspose`: `𝒱𝒱ᴴ = E(E + 4)`;
  - `energy_mul_Vt`: `E𝒱 = 𝒱Ē`;
  - `Vt_sub_conj_energy`: `𝒱 − Ē = 2(D − iC)Q̃ᵀ`, so `𝒱 ≡ Ē (mod 2)`.
  
  The second and third use the transposed relations `P̃ᴴP̃ − Q̃ᵀQ̄̃ = 4`, `P̃ᴴQ̃ = Q̃ᵀP̄̃`, which come from
  `Mᵀ ∈ Sp(2g, ℤ)` (`transpose_relations`).
- **What `(E, 𝒱)` is.** `Pt_gram`, `Qt_gram`: for the Gram matrix `S = MMᵀ`, `P̃(S) = E + 2` and
  `Q̃(S) = 𝒱`. So `(E + 2, 𝒱)` is the Cayley frame of `S`: `E + 2` is twice the `ℤ[i]`-linear part of
  `S` and `𝒱` twice its antilinear part. `S` is the point `M(iI_g)` written as a positive symplectic
  matrix, and `(E, 𝒱)` determines it (`energy_Vt_eq_iff`).
- **The fibres.** `orthogonal_iff_Qt_eq_zero`: for `k ∈ Sp(2g, ℤ)`, `kkᵀ = 1` exactly when `Q̃(k) = 0`
  (an orthogonal symplectic matrix commutes with `J`). `fibre_eq_image`: the fibre of
  `M ↦ (E, 𝒱)` through `γ` is the coset `γ·U_g(ℤ[i])`. `ncard_fibre_two`: in genus two every fibre has
  32 elements. Hence
  `N(E) = #{M ∈ Sp(4, ℤ) : E(M) = E} = 32 · #{𝒱(M) : E(M) = E}`.
- **The count.** Let `Sym(E) = {𝒱 ∈ Sym₂(ℤ[i]) : 𝒱𝒱ᴴ = E(E + 4), E𝒱 = 𝒱Ē, 𝒱 ≡ Ē (2)}`. Lean gives
  `𝒱(M) ∈ Sym(E)`. Conversely, every `𝒱 ∈ Sym(E)` comes from some `M`: the matrix `S` with frame
  `(E + 2, 𝒱)` is integral, symmetric, symplectic and positive (`E + 2 > 0`), and a positive unimodular
  integral form of rank 4 is the sum of four squares (classical; not in Lean), so `S = MMᵀ`. The script
  asserts the resulting identity
  `N(E) = 32 · #Sym(E)`
  for every Hermitian `E` with `tr E ≤ 11`, against the count through the pairs `(P̃, Q̃)`.
- **Genus one.** There `𝒱 = v` is a Gaussian integer and the identity reads
  `#{γ ∈ SL₂(ℤ) : N(B(γ)) = n} = 4·#{v ∈ ℤ[i] : |v|² = n(n + 4), v ≡ n (2)}`
  (asserted for `n ≤ 60` by brute force over `SL₂(ℤ)`). This is the hyperbolic lattice-point count at
  `i` as a representation number of `n(n + 4) = 4 sinh²(d/2)·4 cosh²(d/2)`.
- **Structure of `Sym(E)` (observations, not in Lean).**
  - `E ∈ Herm₂(ℤ[i])` is a class in `NS(E_i × E_i)`, the classical identification of the Néron–Severi
    group of `E × E` (CM by `ℤ[i]`) with Hermitian matrices over `ℤ[i]`. With `θ` the product
    polarisation, `tr E = E·θ` and `2 det E = E·E`. So the counts are graded by divisor classes, and
    the spectral data `(tr E, det E)` are intersection numbers (S43's "four curves give everything").
  - If `E` has distinct eigenvalues, `E𝒱 = 𝒱Ē` cuts `𝒱` down to a rank-4 lattice, and `𝒱𝒱ᴴ = E(E + 4)`
    becomes a relative norm equation `N(v) = e(e + 4)` in `K = F(i)`, `F = ℚ(√D)`, `D = tr² − 4 det`.
    For diagonal `E` this is visible directly: `𝒱 = diag(v₁, v₂)` with `|v_k|² = e_k(e_k + 4)`, the
    genus-one count twice. For `D = 5, 13, 17` (class number one) the spectral sums
    `Σ_{(tr, det) fixed} N(E)/32` matched `r_K(e)·r_K(e + 4)` in the order `ℤ[i][E]`; elsewhere that
    order gives 0, so ideal classes of `ℤ[i][E]` must be summed. Not yet a formula.
  - For scalar `E = aI` the commutant is all of `Sym₂`, and `#Sym(aI)` is a genuine representation
    count of `a(a + 4)·I` by symmetric Gaussian matrices: `N(aI)/32 = 1, 24, 32, 32, 36, 88, 96, 64`
    for `a = 0, …, 7`. This is where Siegel/Hermitian local densities (S65) apply directly.
  - So S65's Siegel series are not the tool for generic `E`. The reduction points instead to norm
    equations over the CM fields `ℚ(√D, i)`, which is the Hilbert-modular side (real multiplication
    by `ℚ(√D)` on the orbit points).

### 11.5 The norm route: `N(E)` as an ideal count in `K = ℚ(√D, i)` (2 Dec 2026, night)
Asserted in `scripts/numerics/siegel_count_norms.py` (PARI via cypari2). Not in Lean.
- **Setting.** Let `E` be Hermitian over `ℤ[i]` with distinct eigenvalues, `D = tr² − 4 det` not a
  square. Put `F = ℚ(√D)` and `K = F(i)`, a CM field over `F`, with `c` the complex conjugation
  (`i ↦ −i`, fixing `F`). Write `e` for the eigenvalue as an element of `F` and `m = e(e + 4)`, which
  is totally positive.
  - `ℤ[i]²` with `E` acting is a module over `ℤ[i][E] ⊂ K`. Sending `e₁ ↦ 1` and
    `e₂ ↦ γ = (e − E₀₀)/E₁₀` identifies it with an ideal `𝔞` of `K` on which `E` is multiplication
    by `e` (Latimer–MacDuffee).
  - Put `𝔟_E = 𝔞/c(𝔞)`. Then `N_{K/F}(𝔟_E) = 1`.
- **Why norms (argument; not in Lean).**
  - `𝒱` gives the antilinear map `V(v) = 𝒱v̄`. The condition `E𝒱 = 𝒱Ē` says `V` commutes with `E`.
    So `V(k) = w·c(k)` on `K`, with `w = 𝒱₀₀ + 𝒱₁₀γ`.
  - `V² = 𝒱𝒱̄ = 𝒱𝒱ᴴ` (as `𝒱` is symmetric) is multiplication by `w·c(w)`. So `𝒱𝒱ᴴ = E(E + 4)` becomes
    `N_{K/F}(w) = m`: the genus-one equation `|v|² = n(n + 4)`, moved from `ℚ(i)/ℚ` to `K/F`.
  - Integrality `V(𝔞) ⊆ 𝔞` is `w ∈ 𝔟_E`. Symmetry of `𝒱` is automatic, because the standard form is
    `Tr_{K/ℚ(i)}(λ k c(l))` with `λ ∈ F`.
  - Then `w ↦ 𝔫 = w𝔟_E⁻¹` turns solutions into integral ideals with `𝔫·c(𝔫) = (m)` in the class
    `[𝔟_E]⁻¹`. Each ideal carries `|μ_K|` generators of exact norm `m`, since the norm-one units of
    `K` are the roots of unity.
- **(A) Per energy, asserted.** For all 344 energies with `tr E ≤ 11` and `D ≡ 1 (4)` squarefree
  (`D = 5, 13, 17, 21, 29, 41, 69, 77, 89, 101, 105`; `h(K)` from 1 to 8):
  `#{𝒱 : 𝒱 sym., 𝒱𝒱ᴴ = E(E + 4), E𝒱 = 𝒱Ē} = |μ_K|·#{𝔫 ⊂ O_K : 𝔫c(𝔫) = (m), 𝔫𝔟_E = (w), w c(w) = m}`.
  The parity condition `𝒱 ≡ Ē (2)` keeps exactly half, so
  `N(E)/32 = ½|μ_K|·#{such 𝔫}`.
  The halving is observed, not explained.
- **(B) The energies of one spectrum, asserted.** For `t ≤ 40` and `D ≡ 1 (4)` squarefree (2122
  spectra, 307 discriminants): `#{E Hermitian over ℤ[i] : tr E = t, det E = d} = 8·h(K)/h(F)`, eight
  times the relative class number `h⁻(K)`.
  - The classes `[𝔟_E]` fill a coset in `Cl(K)`, with the same number of `E` in each class (8, 16
    or 32 in the cases computed).
  - So the spectral sum `Σ_{tr, det fixed} N(E)/32` is a constant times the number of ideals of
    relative norm `(m)` in that coset. This is the class-group bookkeeping behind the ratios 16/32
    seen first.
- **Reading.**
  - In genus one at `i`, the count is a coefficient of the theta series of `ℤ[i]`, the CM form for
    `ℚ(i)/ℚ`.
  - In genus two at `iI₂`, each spectral type `F = ℚ(√D)` gives the partial theta series of `K/F` for
    one ideal class: weight-one CM Hilbert modular forms over `F`, evaluated at `e(e + 4)`. Summing the
    classes against characters of `Cl(K)` gives Hecke L-functions of `K`.
  - The real quadratic field is the field of real multiplication of the pair (orbit point, `iI₂`);
    the CM field `ℚ(√D, i)` is its composite with the CM field of `E_i`.
  - `D = 12` gives `K = ℚ(ζ₁₂)`, and `D = 8` gives `K = ℚ(ζ₈)`. These are not yet tested (`D`
    even), and `ℤ[i] ⊗ O_F` is not maximal there.
- **Open.**
  - `D` even, non-squarefree `D` (orders, ring class groups), and square `D` (split `F = ℚ × ℚ`:
    integral eigenvalues, products of genus-one counts).
  - A proof of the parity halving and of (B).
  - The explicit coset in `Cl(K)` and its multiplicity.
  - The generating function over all `E` as a sum of Hilbert-modular CM forms.

### 11.6 The count over `ℚ(ζ₁₂)` and `ℚ(ζ₈)` (2 Dec 2026, night)
Asserted in `scripts/numerics/siegel_count_cyclotomic.py`. Not in Lean.
- **Which energies.** `F = ℚ(√3)` (so `K = ℚ(√3, i) = ℚ(ζ₁₂)`) comes from the spectra with
  `D = 3f²`, and `F = ℚ(√2)` (so `K = ℚ(ζ₈)`) from `D = 2f²`. Here `ℤ[i][E]` is never the maximal
  order: `ℤ[i, √3]` has index 4 in `ℤ[ζ₁₂]` (discriminants `2304` and `144`; corrected 3 Dec 2026,
  this line said index 2), and `ℤ[i, √2]` has index 2 in `ℤ[ζ₈]`.
- **The exact count, by generators.**
  - Let `𝔞O_K` and `𝔟_E = 𝔞O_K/c(𝔞O_K)` be as in §11.5, and `m = e(e + 4)`.
  - A generator `w` of `𝔫𝔟_E` with `w·c(w) = m` gives back `𝒱(w) = (x y; y z)`, where `w = x + yγ` and
    `βz = β̄x + (c − a)y`.
  - Then `N(E)/32` is the number of such `w`, over the ideals `𝔫` with `𝔫c(𝔫) = (m)`, for which
    `𝒱(w)` is Gaussian-integral with `𝒱(w) ≡ Ē (mod 2)`.
  
  Asserted for every Hermitian `E` with `D = 3f²`, `t ≤ 40` (3168 energies, 80 with `N > 0`), and
  `D = 2f²`, `t ≤ 30` (2868 energies, 376 with `N > 0`), against a direct count of `𝒱`. This confirms
  the bijection `𝒱 ↔ w` of §11.5 for non-maximal orders and with the parity condition.
- **`ℚ(ζ₁₂)`: the prime above 2 decides.**
  - Let `𝔭 = (1 + i)`, the unique prime of `ℤ[ζ₁₂]` above 2, with `𝔭² = (2)`. It is the prime of
    Liouville's step (§11.3, L3).
  - Each ideal `𝔫` carries 12 generators of exact norm `m`. The number that survive is:
    - 0 when `𝔫` is prime to `𝔭` (3248 ideals);
    - 0 or 4 when `v_𝔭(𝔫) = 2` (the four are `±w, ±iw`);
    - all 12 when `v_𝔭(𝔫) = 5`.
  - So only `m = e(e + 4)` divisible by `𝔭²` contributes, and the `ℚ(√3)` spectra are sparse.
  - `D = 12` itself never contributes for `t ≤ 40`. The nonzero spectral sums `Σ N(E)/32` for
    `t ≤ 40` are, as `(t, d): value`:
    `(8, 4): 64`, `(20, 52): 128`, `(24, 36): 64`, `(32, 64): 192`, `(32, 148): 256`,
    `(32, 244): 128`, `(40, 292): 128`.
  - Example: at `(8, 4)` the energy has eigenvalue `e = 4 + 2√3`, and
    `m = e(e + 4) = 4(11 + 6√3)` with `N_{F/ℚ}(11 + 6√3) = 13`. The two primes of `ℤ[ζ₁₂]` above
    `11 + 6√3` give 24 generators, of which 8 survive: `N(E)/32 = 8`.
- **`ℚ(ζ₈)`.** Here `2 = 𝔮⁴` is totally ramified and `μ = μ₈`. The surviving generators per ideal
  are:
  - 0 or 2 when `v_𝔮(𝔫) = 0`;
  - 0, 2 or 4 when `v_𝔮(𝔫) = 2`;
  - 4 or 8 when `v_𝔮(𝔫) = 4`;
  - 8 when `v_𝔮(𝔫) = 11`.
  
  The survivors always form a subgroup orbit `{±1}`, `μ₄` or `μ₈`, growing with the power of the
  prime above 2.
- **Reading.**
  - The parity condition (integrality of `S = MMᵀ`) is a congruence on the generator at the prime
    above 2. The guess made here, that the weights are Hecke characters of 2-power conductor, is
    wrong for `ℚ(ζ₁₂)`: §11.7 shows the 2-adic weight is constant, fixed by `v₂(det E)`.
  - The prime `𝔭` is S69's (the `L(ψ)` of S69 runs over the ideals of `ℤ[ζ₁₂]`) and Liouville's.
- **Open.** The `ℚ(ζ₈)` weights (§11.7); a proof of the bijection (§11.5 argument plus the parity
  translation).

### 11.7 What decides the weights over `ℚ(ζ₁₂)` (2 Dec 2026, night)
Lean: `Vt_sub_energy`, `Vt_halve` in `TauTrack/Hub/SiegelCount.lean` (standard axioms). Asserted:
`scripts/numerics/siegel_count_two_adic.py` (`t ≤ 56`, 35 s).
- **Parity is `𝒱 ≡ E (mod 2)` (Lean).**
  - A Gaussian matrix agrees with its conjugate mod 2: `Z − Z̄ = 2i·Im Z` (`sub_map_star`). So
    `𝒱 ≡ Ē` (`Vt_sub_conj_energy`) is the same as `𝒱 ≡ E (mod 2)`.
  - At the source: `P̃ − Q̃ = 2(D + iB)` and `Q̃̄ ≡ Q̃`, so `𝒱 = P̃Q̃ᵀ ≡ Q̃Q̃ᴴ = E`.
  - Genus one is `v ≡ n (mod 2)`, word for word.
- **Halving (Lean, `Vt_halve`).** If `E = 2E'` then `𝒱 = 2𝒱'` with `𝒱'𝒱'ᴴ = E'(E' + 2)`. The parity
  condition is used up, and only integrality of `𝒱'` is left. The shift `4` becomes `2`, the shift
  of `(E + 2, 𝒱)`, the Cayley frame of `S = MMᵀ` (§11.4).
- **The 2-adic dictionary for `D = 3f²`.**
  - `f` is even and `tr E = t` is even. Write `t = 2t₁`, `f = 2f₁`.
  - Then `e = t₁ + f₁√3 ∈ ℤ[√3]`, and `v_𝔭(e) = v₂(det E)`, where `𝔭 = (1 + i) = (1 + √3)ℤ[ζ₁₂]`.
    The prime `1 + √3` of `ℤ[√3]` is inert in `K/F`.
  - `E ≡ 0 (mod 2)` exactly when `v₂(det E) ≥ 2`.
- **Results.**
  - **(a) Proved by a finite search.** If `v₂(det E) = 0` (`D ≡ 12 mod 32`, `t ≡ 0 mod 4`), the
    equations for `𝒱` have no solution mod 8, in any of the 128 residue classes of `E`. This is a
    local obstruction at 2.
  - **(b) Asserted.** `N(E) = 0` whenever `v₂(det E)` is 0 or odd: 8064 energies, with
    `v₂ = 0, 1, 3, 5, 7`, for `t ≤ 56`. For odd `v₂`, solutions exist mod 8, so that obstruction
    needs a finer 2-adic argument (open).
  - **(c) Asserted.** When `v₂(det E)` is even and at least 2, every ideal `𝔫` with an exact-norm
    generator has weight:
    - 4 (`±w, ±iw`) or 0, when `v₂(det E) = 2`;
    - 12 (all of `μ₁₂`), when `v₂(det E) ≥ 4`.

    Weight 0 occurs only when `f/2` has an odd prime factor (`f = 12, 20, 24, 28`). Among
    `t ≤ 56` the ideal counts are:

    | `v₂(det E)` | weight | odd prime divides `f/2` | ideals |
    |---|---|---|---|
    | 2 | 4 | no | 128 |
    | 2 | 4 | yes | 400 |
    | 2 | 0 | yes | 896 |
    | 4 | 12 | no | 40 |
    | 6 | 12 | no | 16 |
- **Reading.**
  - At the prime above 2 there is no character. Parity removes every `E ≢ 0 (mod 2)`. After halving,
    each surviving ideal counts `|μ₄| = 4` or `|μ₁₂| = 12` according to `v₂(det E)` alone.
  - When `f/2` is a power of 2, the count is a plain ideal count:
    `N(E) = 32·4·#{𝔫 : 𝔫c(𝔫) = (m), 𝔫𝔟_E principal with an exact-norm generator}`, with 12 in place
    of 4 for `v₂(det E) ≥ 4`.
  - The split between 0 and 4 lives at the odd primes dividing the conductor `f/2` of `ℤ[i][e]`.
    It is a ring-class condition (Pic of the order, as in Gauss's composition for orders of
    non-fundamental discriminant), not a ray-class condition at 2.
- **Open.**
  - The odd-`v₂` obstruction (b) as a proof.
  - The ring-class condition at odd `p | f/2`, stated through `Pic(ℤ[i][e])`.
  - `ℚ(ζ₈)`: settled in §11.8. There is no 2-adic character there either. The 1 : 2 split is the
    per-`E` parity criterion.

### 11.8 No 2-adic character: the parity criterion and the stabiliser (3 Dec 2026)
Lean: `parity_criterion_two` in `TauTrack/Hub/SiegelCount.lean` (standard axioms). Asserted:
`scripts/numerics/siegel_count_two_adic.py` part (d), over `ℚ(ζ₈)` (`t ≤ 30`), `ℚ(ζ₁₂)` (`t ≤ 40`)
and `D ≡ 1 (4)` squarefree (`t ≤ 11`), 57 s.
- **The per-`E` criterion (Lean, necessary direction).**
  - Write `E = (a b; b̄ c)`. The only non-trivial entry of `E𝒱 = 𝒱Ē` is `bz = b̄x + (c − a)y`.
  - Put in `x = a + 2X`, `y = b̄ + 2Y`, `z = c + 2Z` (from `𝒱 ≡ E (2)`) and cancel 2:
    `bZ = −i·c·Im b + b̄X + (c − a)Y`.
  - So a parity-compatible integral `𝒱` exists, ignoring the norm equation, exactly when
    **`c·Im b ∈ (b, b̄, c − a)`**, an ideal of `ℤ[i]`. The converse is the same computation read
    backwards.
  - The criterion depends on `E` itself, not only on its spectrum: it picks some of the `8h(K)/h(F)`
    energies of a spectrum and discards the rest.
- **The stabiliser.**
  - Multiplying `w` by `e` is left multiplication of `𝒱` by `E`, since `w(E𝒱) = e·w(𝒱)` in the
    coordinates `w = x + yγ`. So a root of unity `ζ ∈ K` acts as `𝒱 ↦ ζ(E)𝒱`.
  - The good generators of a contributing ideal are `ζw`, with `ζ` ranging over the stabiliser
    `{ζ : (ζ − 1)w₀ ∈ 2L_E}` of the parity coset `w₀ + 2L_E`. For `ζ` in the multiplier ring of `L_E`
    (always for `μ₄`) the condition depends only on the coset, so it is the same for every good `w₀`.
    For `ζ` outside it (`ζ₈`, `ζ₁₂` when the order is not maximal at 2) it depends on the generator
    itself. The constancy of the weights 8 and 12 across ideals is then observed, not derived
    (wording corrected 3 Dec 2026; §11.9).
  - `−1` always stabilises. `i` stabilises exactly when `(1 − i)𝒱 ∈ 2M₂(ℤ[i])`, i.e. `𝒱 ≡ 0`, i.e.
    **`E ≡ 0 (mod 1 + i)`**.
- **Asserted: no character when the conductor of `ℤ[i][e]` is a power of 2.**
  - If the criterion fails, `N(E) = 0`. That is 524 energies over `ℚ(ζ₈)` and 1672 over `ℚ(ζ₁₂)`.
  - For `ℚ(ζ₁₂)`, the criterion fails exactly when `v₂(det E) = 0`. So the mod-8 obstruction (a) of
    §11.7 is this criterion at work.
  - If the criterion holds and `f/2` is a power of 2, **every** ideal `𝔫` with `𝔫c(𝔫) = (m)` and an
    exact-norm generator of `𝔫𝔟_E` contributes, all with the same weight `w(E) > 0`. So
    `N(E) = 32·w(E)·#{𝔫}` with no congruence on `𝔫`. The weights (with `k = min(v_{1+i}(E), 2)`):

    | field | `(k, w(E))`: energies |
    |---|---|
    | `ℚ(ζ₈)` | `(0, 2)`: 88, `(1, 4)`: 12, `(2, 4)`: 32, `(2, 8)`: 28 |
    | `ℚ(ζ₁₂)` | `(2, 4)`: 24, `(2, 12)`: 8 |
    | `D ≡ 1 (4)` squarefree | `(0, 2)`: 344 |

    In every case `4 | w(E)` exactly when `E ≡ 0 (mod 1 + i)`. For `D ≡ 1 (4)` this recovers the
    factor `½|μ_K| = 2` of §11.5.
  - Weights differ between the ideals of one `E` only when an odd prime divides `f/2`: 120 energies
    over `ℚ(ζ₈)` and 24 over `ℚ(ζ₁₂)`.
- **Correction.** §11.6 guessed that the per-ideal weights are Hecke characters of 2-power conductor.
  They are not. At 2 there are only:
  - a linear condition on `E` (the criterion);
  - a stabiliser size (`2`, `4`, `8` or `12`), constant over the ideals.

  The anticyclotomic ray class group at 2 is exhausted by `μ_K` in all three families tested.
- **Reading.**
  - The whole 2-adic structure is the genus-two form of genus one's `v ≡ n (mod 2)`:
    - `N(E)/32 = [criterion]·w(E)·#{𝔫}`;
    - genus one is `4·#{v : |v|² = n(n + 4), v ≡ n (2)}`, where `v` is determined up to `±1`
      (`n` odd) or `μ₄` (`n` even).
  - Genuine characters come only from odd primes of the conductor (ring class characters of
    `ℤ[i][e]`).
- **Open.**
  - A proof that every ideal contributes, i.e. that the local norm-one units at 2 are covered by
    `μ_K` modulo `2L_E`. Done in §11.9 when `ℤ[i][e]` is maximal at 2 (all odd `D`) and when the
    multiplier ring of `𝔞` is maximal at 2; open for the non-maximal orders at 2.
  - The ring class characters at odd `p | f/2`.
  - A closed form for `w(E) = 8` versus `4` (`ℚ(ζ₈)`, `k = 2`) and `12` versus `4` (`ℚ(ζ₁₂)`).

### 11.9 Every ideal counts: the proof at 2 (3 Dec 2026)
Lean: `parity_class_relations`, `norm_mod_four` in `TauTrack/Hub/SiegelCount.lean` (every genus,
standard axioms). Asserted: `scripts/numerics/siegel_count_two_adic.py` parts (e)–(h), 62 s.
- **Theorem A (genus two, `ℤ[i][e]` maximal at 2).** Let `E` be Hermitian over `ℤ[i]` with distinct
  eigenvalues, and suppose the parity criterion holds. Then every `w ∈ L_E` with `N_{K/F}(w) = m`
  has a multiple `ζw`, `ζ ∈ μ_K`, in the good coset `w₀ + 2L_E`. The good multiples are `ζ'ζw` with
  `ζ'` in the stabiliser. So every candidate ideal `𝔫` contributes, all with the same weight.
- **Corollary (`D` odd).** The criterion always holds, and the stabiliser is `{±1}`. So
  `N(E) = 32 · ½ · #{𝒱 ∈ Sym₂(ℤ[i]) : E𝒱 = 𝒱Ē, 𝒱𝒱ᴴ = E(E + 4)}`:
  **parity keeps exactly half of the integral solutions.**
  - For `D ≡ 1 (4)` squarefree this reads `N(E) = 64·#{𝔫 ⊂ O_K : 𝔫c(𝔫) = (m), 𝔫𝔟_E = (w), w c(w) = m}`.
  - This proves §11.5 (A), including the halving that was only observed there. It assumes the
    bijection `𝒱 ↔ w` of §11.5, which is argued by hand and asserted, not in Lean.
  - Why the criterion is automatic: `D = (a − c)² + 4|b|²` is odd, so `c − a` is odd. The ideal
    `(b, b̄, c − a) = (g)` is then prime to 2, and `g | b − b̄ = 2i·Im b` forces `g | Im b`.
- **Proof.**
  0. **The good set.** `w ↦ 𝒱(w)` is `ℤ[i]`-linear, and `𝒱(w)/2` is integral exactly when
     `w ∈ 2L_E`. So the good `w` (those with `𝒱(w) ≡ E (2)`) form one coset `w₀ + 2L_E`. In field
     terms, `w₀ ≡ e` and `w₀c(γ) ≡ eγ (mod 2𝔞)`: these are the columns of `𝒱 ≡ E` on the basis
     `1, γ`.
  1. **Mod 4 (Lean, `norm_mod_four`).**
     - Every symmetric `𝒱 = E + 2W` with `E𝒱 = 𝒱Ē` has
       `𝒱𝒱ᴴ = E² + 4(WE − W·JE − E·JE − E·JW + WWᴴ)`, where `JZ = i·Im Z`. So `𝒱𝒱ᴴ ≡ E(E + 4) (mod 4)`.
     - The proof runs through `parity_class_relations`: `Wᵀ = W + JE` and `EW = WĒ − E·JE`. Then
       `EWᴴ + WE = 2(…)`, and `noncomm_ring` does the rest.
     - A polynomial in `E` is `≡ 0 (mod 4)` exactly when the element lies in `4(𝔞 : 𝔞)`. So every good
       `w₀` has `N(w₀) ≡ m (mod 4)`.
  2. **Localise at 2.**
     - At odd primes `2L = L`, so only 2 matters.
     - There `𝔞₂ = αO₂`, so `L₂ = βO₂` with `β = α/c(α)` and `N(β) = 1`. Put `u = w/β`. Then "good"
       is `u ≡ u₀ (mod 2O₂)`, and `N(u) = N(w)`.
     - `O₂ = ℤ₂[i] ⊗ O_{F,2}` is `ℤ₂[i] × ℤ₂[i]` when 2 splits in `F` (`D ≡ 1 mod 8`) and `ℤ₄[i]` when 2
       is inert (`D ≡ 5 mod 8`). `c` acts on each factor by `i ↦ −i`.
  3. **One unit factor.** `tr E` is odd, so in the split case exactly one component `e_j` of `e` is
     even.
     - There `v₂(m_j) ≥ 2`. Both `u` (as `N(u)_j = m_j`) and every good `u₀` (by step 1) then lie in
       `2ℤ₂[i]`, so that factor imposes nothing.
     - In the inert case `det E` is odd, so `m` is a unit.
     - Either way it remains to treat one factor `R = ℤ_{2^f}[i]` on which `m` is a unit.
  4. **Hensel (L2).**
     - `N(1 + 2(x + iy)) = 1 + 4(x² + x + y²)`. Here `y²` runs over all of `𝔽_{2^f}` (Frobenius), and
       `x` lifts by Hensel, since `2x + 1` is a unit. So `N(1 + 2R) ⊇ 1 + 4ℤ_{2^f}`.
     - With step 1, `m/N(u₀) = N(r)` for some `r ∈ 1 + 2R`. Then `u_* = u₀r` is good and has
       `N(u_*) = m`.
  5. **Norm-one units mod 2 (L1).**
     - A candidate `u₁` gives `λ = u₁/u_*` with `N(λ) = 1`. By Hilbert 90, `λ = δ/c(δ)`. Write
       `δ = (1 + i)^k δ'` with `δ'` a unit.
     - Then `(1 + i)/(1 − i) = i`, and
       `δ'/c(δ') = δ'²/N(δ') ≡ (x² − y²)/(x² + y²) ≡ 1 (mod 2)`. So `λ ≡ i^k (mod 2)`.
     - Hence `i^{−k}u₁ ≡ u_* ≡ u₀`, which is good.
  6. **Weight.**
     - `μ_K = μ₄ ⊂ O`, so the stabiliser `{ζ : (ζ − 1)u₀ ∈ 2R}` depends only on the coset.
     - `−1` lies in it. `i` lies in it exactly when `E ≡ 0 (mod 1 + i)`, which is impossible for `D`
       odd.
     - So the weight is 2. ∎
- **Genus two, `D` odd, with no fields (part (f), a proof by exhaustion).**
  - Mod 4, over all 128 classes of `E` with `a − c` odd, every symmetric `𝒱` with `E𝒱 = 𝒱Ē` and
    `𝒱𝒱ᴴ ≡ E(E + 4)` has `𝒱 ≡ E` or `𝒱 ≡ iE (mod 2)`, never both. There are 4096 solutions.
  - `𝒱 ↦ i𝒱` preserves the equations and swaps the two classes, so the parity condition keeps
    exactly half.
  - This covers square `D` (split `F = ℚ × ℚ`) and odd conductors too.
  - Part (h) checks `2·N(E)/32 = #{𝒱 integral}` directly for 2504 energies with `t ≤ 14`.
- **Ramified 2: `ℚ(ζ₈)`, `ℚ(ζ₁₂)`.**
  - Steps 0–2 and 6 stand, with `R` the multiplier ring of `𝔞` at 2. Here
    `R = ℤ₂[i] + (1 + i)^j O_{K,2}`: for `D = 3f²` the order `ℤ[i][e]` has `j = 2v₂(f)`, and for
    `D = 2f²` it has `j = 2v₂(f) − 1`.
  - **`j = 0`, proved by an exact finite check (part (g)).** For `K₂ = ℚ₂(ζ₈)` and `ℚ₂(ζ₁₂)`: take any
    `u_* ∈ O_K`, any `u₀` with `N(u₀) ≡ N(u_*) (mod 4)`, and any norm-one `λ`. Then some `ζλu_*` lies in
    `u₀ + 2O_K`.
    - Residues mod `2^P` decide this, with `P = 2 + ⌈j/2⌉`.
    - The norm-one units mod `2^P` are the `δ/c(δ)`, and `π/c(π) ∈ μ_K`.
    - So Theorem A holds whenever the multiplier ring of `𝔞` is maximal at 2.
  - **`j ≥ 1`, open.** The same weak form fails: at `j = 1`, 640 residues over `ℚ₂(ζ₈)` and 64 over
    `ℚ₂(ζ₁₂)`.
    - A proof there has to use the parity class itself (step 0: `w₀ ≡ e`, `w₀c(γ) ≡ eγ`), not only
      the congruence of step 1.
    - The statement is asserted in §11.8 for `t ≤ 30` and `t ≤ 40`.
    - When `j ≥ 1`, `ζ₈` and `ζ₁₂` lie outside `R`. So the weights 8 and 12 are generator-dependent
      conditions, and their constancy is observed.
- **Classical links.**
  - Hensel's lemma and Hilbert 90 for the local field `ℚ₂(i)` (resp. `ℚ₄(i)`).
  - `(1 + i)/(1 − i) = i`: the prime of Liouville's step (§11.3, L3) is the only source of the sign.
  - Genus one is the same proof with `K = ℚ(i)`, `F = ℚ`: `v ≡ n (mod 2)` keeps half of
    `{v : |v|² = n(n + 4)}` when `n` is odd.

### 11.10 Every genus (3 Dec 2026)
What holds for all `g`, what is proved, and where genus two is special.
- **In Lean for every `g`.**
  - The coordinates `P̃, Q̃` (§11.1).
  - The relations `𝒱ᵀ = 𝒱`, `𝒱𝒱ᴴ = E(E + 4)` and `E𝒱 = 𝒱Ē`.
  - Parity `𝒱 ≡ E (2)` and halving.
  - `parity_class_relations`: the criterion in genus `g` is the solvability of the linear system
    `Wᵀ = W + JE`, `EW = WĒ − E·JE` over `ℤ[i]`.
  - `norm_mod_four`.
  - The fibre `γ·U_g(ℤ[i])` (`fibre_eq_image`). `U_g(ℤ[i])` is the group of monomial matrices with
    entries in `μ₄`, of order `4^g·g!`; in Lean for every `g` (`ncard_fibre`, §11.12).
- **Which solutions come from some `M` (by hand).**
  - A parity solution `(E, 𝒱)` determines an integral, symmetric, positive, symplectic `S`. It comes
    from `M ∈ Sp(2g, ℤ)` exactly when the lattice `(ℤ^{2g}, S)` is isometric to `ℤ^{2g}`.
  - Proof: write `S = NNᵀ` with `N ∈ GL(2g, ℤ)`. Then `J' = N⁻¹JN⁻ᵀ` is integral, alternating and
    orthogonal (`J'J'ᵀ = N⁻¹(JS⁻¹Jᵀ)N⁻ᵀ = N⁻¹SN⁻ᵀ = 1`, using `SJS = J`). So `J'` is a signed
    fixed-point-free pairing, `J' = OJOᵀ` with `O` a signed permutation. Then `M = NO` lies in
    `Sp(2g, ℤ)` and `MMᵀ = S`.
  - Positive unimodular lattices of rank `≤ 7` are `ℤⁿ` (classical). So for `g ≤ 3`,
    `N_g(E) = 4^g g!·#Sym_g(E)` exactly.
  - From `g = 4` on, `S` may be of `E₈` type. In rank 8 the lattices are `ℤ⁸` and `E₈`; in ranks 9–11,
    `ℤⁿ` and `E₈ ⊕ ℤ^{n−8}`; in rank 12, `D₁₂⁺` joins them. Such `S` are counted in `Sym_g(E)` but not
    in `N_g(E)`, and they occur when the lattice carries an integral complex structure `J'`.
    Parity does not exclude them: it is the integrality of `S`, and `E₈ ⊕ ℤ` is odd.
- **The field in genus `g`.**
  - Let `E` be non-derogatory with characteristic polynomial `p ∈ ℤ[x]` (its roots are real).
    `F = ℚ[x]/(p)` is a totally real étale algebra of degree `g`, and `K = F(i)` is CM of degree `2g`.
  - Latimer–MacDuffee over the principal ideal domain `ℤ[i]` gives `ℤ[i]^g ≅ 𝔞`, a fractional ideal
    of `ℤ[i][e]`.
  - Taussky–Zassenhaus: every `X` with `EX = XEᵀ` is symmetric, so symmetry of `𝒱` is automatic.
  - `𝒱 ↔ w ∈ L = (𝔞 : c𝔞)` with `N_{K/F}(w) = m = e(e + 4)`, which is totally positive.
  - The norm-one units of `K` are `μ_K` (Kronecker). So
    `#Sym_g(E) = Σ_𝔫 #{ζ ∈ μ_K : ζw_𝔫 good}`, over the ideals `𝔫` with `𝔫c(𝔫) = (m)` and `𝔫𝔟_E`
    principal with an exact-norm generator.
  - Summed over a spectrum, these are coefficients of `ζ_K/ζ_F = L(s, χ_{K/F})` at `(m)`, the genus-`g`
    form of §11.0, with the class bookkeeping of §11.5 (B). (B) is asserted only in genus two.
- **At 2, `disc p` odd.**
  - Then `F` is unramified at 2, `ℤ[i][e]` is maximal there, and
    `O₂ = ∏_{𝔭 | 2} ℤ_{2^{f_𝔭}}[i]`. Steps 1–5 of §11.9 run factor by factor.
  - Let `U(E) = {𝔭 | 2 : e ∉ 𝔭}`, the factors where `m` is a unit. A candidate counts exactly when
    the signs `k_𝔭` of `λ ≡ i^{k_𝔭} (2)` agree mod 2 on `U(E)`.
  - **`#U(E) ≤ 1`:** every candidate counts, all with the same weight, the stabiliser of the parity
    coset in `μ_K`. When `μ_K = μ₄` the weight is 2, or 4 exactly when `E ≡ 0 (mod 1 + i)`; that case
    forces `U(E) = ∅`.
  - **Genus two always has `#U(E) ≤ 1`**, because `tr E` is odd. That is why genus two shows no
    2-adic character.
  - **`#U(E) ≥ 2`** is possible from genus three on, e.g. 2 split in `F` with `e ≡ (1, 1, 0)`.
    - With `λ = δ/c(δ)` one has `k_𝔭 ≡ v_𝔓(δ) (mod 2)`, where `𝔓` is the prime of `K` over `𝔭`
      (ramified in `K/F`, as 2 ramifies in `ℚ(i)`).
    - So the condition is `(−1)^{v_𝔓(δ) − v_{𝔓'}(δ)} = 1` on `𝔫₁/𝔫 = (δ)/c(δ)`: a genus character
      of `K/F` at the ramified primes over 2, as in Gauss's genus theory.
    - **Prediction:** in genus three, the energies with `#U(E) ≥ 2` split their candidate ideals by
      such a character. Confirmed in §11.11, where it is a character of the class group of `K`.
- **Genus one inside every genus.**
  - `det 𝒱` is a Gaussian integer with `|det 𝒱|² = det E · det(E + 4)` and `det 𝒱 ≡ det E (mod 2)`,
    and `det(E + 4) ≡ det E (mod 4)`.
  - So the determinant sends a genus-`g` frame to a genus-one frame for the pair
    `(det E, det(E + 4))`; in genus one the pair is `(n, n + 4)`.
  - In the field picture, `det 𝒱` is `N_{K/ℚ(i)}(w)` times a unit fixed by the basis of `𝔞`
    (`b̄/b` in genus two).
- **Open, in order.**
  1. Genus-three counts, to test the predicted genus character: done in §11.11.
  2. The non-maximal orders at 2 (`j ≥ 1`), using step 0's description of the parity class.
  3. `ncard` of the fibre (`4^g g!`) in Lean for every `g`: done in §11.12.
  4. The `E₈`-type solutions from `g = 4` on: count them, or show which energies they reach. Answered
     in §11.15: they exist (Lean), first at `E = 2·I₄`, and in genus four they are exactly the frames
     with even Gram matrix.

### 11.11 Genus three: genus two inside, and a class-group character at 2 (3 Dec 2026)
Asserted: `scripts/numerics/siegel_count_genus3.py`, 111 s. It covers `tr E ≤ 9`: 765 orbits under
`U₃(ℤ[i])`, 48054 energies. Not in Lean.
- **The count.**
  - `N₃(E) = 384·#{good 𝒱}`. The fibres are `γ·U₃(ℤ[i])` with `384 = 4³·3!`, and every good `𝒱` comes
    from `Sp(6, ℤ)`, since the positive unimodular lattices of rank 6 are `ℤ⁶` (§11.10).
  - `𝒱` runs over the commutant lattice (PARI `matkerint`), enumerated by `qfminim` on one row of
    `𝒱𝒱ᴴ` and filtered by the exact equation.
- **Genus two sits inside genus three.**
  - Let `E = E₂ ⊕ (n)` with `n` not an eigenvalue of `E₂`. The off-diagonal block `X` of `𝒱` satisfies
    `E₂X = nX` (Sylvester), so `X = 0` and `Sym₃(E) = Sym₂(E₂) × Sym₁(n)`, parity included.
  - Hence **`N₃(E₂ ⊕ n) = 3·N₂(E₂)·N₁(n)`**, with `3 = |U₃|/(|U₂||U₁|) = 4³·3!/(4²·2!·4)`. Asserted for
    7020 block energies, against an independent genus-two count.
  - The same argument gives `N_{a+b}(E_a ⊕ E_b) = C(a + b, a)·N_a(E_a)·N_b(E_b)` for disjoint spectra.
    The binomial coefficient counts the ways to place the blocks.
  - In the field picture `F = F₂ × ℚ` and `K = K₂ × ℚ(i)`. The roots of unity act on each factor
    separately, so the 2-adic halvings multiply: `#good/#all = ¼` when both factors have a unit at 2
    (216 energies).
- **One unit factor at 2 (§11.9–11.10, asserted here).** If `disc(charpoly E)` is odd and the
  characteristic polynomial mod 2 is `x³ + x + 1`, `x³ + x² + 1` or `x(x² + x + 1)`, then
  `#good = ½·#all`. This holds for all 7680 energies with solutions: irreducible, block and glued.
- **Two unit factors at 2: the prediction holds, as a class-group character.**
  - `x³ + 1 = (x + 1)(x² + x + 1)` is the only squarefree cubic over `𝔽₂` with two factors other than
    `x`. For it, 2 splits in `F` as `𝔭₁𝔭₂` (residue degrees 1 and 2), `e` is a unit at both, and both
    ramify in `K`: `𝔭_jO_K = 𝔓_j²`.
  - Observed ratios `#good/#all` for irreducible characteristic polynomial:
    - `½` (960 energies);
    - `0` (192 energies, `t = 8`), with the parity criterion holding and integral solutions present;
    - `¼`, `⅓` and `⅙` in the shifted families `E₀ + 2kI`, which keep `F` and `𝔞` and move
      `m = (e + 2k)(e + 2k + 4)`.
  - **The class rule** (asserted for 24 energies, 16 of them with several candidate ideals; proof
    below). Let `𝔫`, `𝔫'` be candidate ideals of one `E`. Their `μ₄`-orbits have the same parity
    status exactly when the numerator of `𝔫'/𝔫` lies in `i(Cl(F))`. Otherwise it lies in
    `[𝔓₁]·i(Cl(F))`.
    - The fields with several candidates have discriminants 229 (`Cl(K) = ℤ/2 = ⟨[𝔓₁]⟩`) and 1765
      (`Cl(K) = ℤ/10`, `[𝔓₁]` of order 2); both have `Cl(F) = 1`.
  - So `N₃(E)/384 = 2·#{𝔫 : ψ(numerator of 𝔫/𝔫₀) = ψ₀(E)}`. Here `ψ` is a character of
    `Cl(K)/i(Cl(F))` with `ψ(𝔓₁) = −1`, and `ψ₀(E) = ±1`.
    - The count is half a partial zeta coefficient plus half a `ψ`-twisted one.
    - It vanishes when every candidate falls in the wrong class.
  - **Proof.**
    1. Two candidate generators differ by `λ = w'/w` with `N(λ) = 1`. At each unit factor
       `λ ≡ i^{k_j} (mod 2)` (§11.9, step 5). There is no other factor over 2, so the two orbits agree
       exactly when `k₁ ≡ k₂`.
    2. Hilbert 90, globally: `λ = δ/c(δ)` with `δ = 1 + λ`. Locally `δ = (1 + i)^v δ'` with `δ'` a
       unit, so `k_j ≡ v_{𝔓_j}(δ) (mod 2)`.
    3. `(λ) = 𝔡/c(𝔡)`, where `𝔡` is the numerator. It is supported on split primes, since `𝔫` and
       `𝔫'` agree at inert and ramified primes.
       - Then `(δ)𝔡⁻¹` is `c`-invariant: `(δ) = 𝔡·𝔠O_K·𝔓₁^{a₁}𝔓₂^{a₂}` with `𝔠` an ideal of `F`.
       - So `k₁ + k₂ ≡ a₁ + a₂`.
       - As `𝔓₁𝔓₂ = (1 + i)` and `𝔓₁² = 𝔭₁O_K`, we get `[𝔡] ≡ [𝔓₁]^{a₁+a₂} (mod i(Cl(F)))`.
    4. `[𝔓₁] ∉ i(Cl(F))`. Otherwise `𝔓₁ = (π)𝔠O_K`, and `π/c(π)` is a norm-one unit, hence a root of
       unity `i^k`. Its signs would be `(k₁, k₂) ≡ (1, 0)`, impossible for `i^k`. ∎
  - **A genus character.** For `disc F = 229` the Hilbert class field of `K` is `K(√ε)`, where
    `ε³ − 4ε + 1 = 0`; `ε` is a unit of `F` with signs `(−, +, +)`. So `ψ(𝔡)` is the quadratic residue
    symbol of `ε` at the norm of `𝔡`: **a unit of the cubic field decides the sign of a frame count.**
- **Why genus two cannot see it, and blocks cannot either.**
  - In genus two `tr E` is odd, so one factor at 2 is even (§11.10).
  - On blocks the roots of unity act on each factor separately.
  - The character lives on the indecomposable energies whose characteristic polynomial is
    `≡ x³ + 1 (mod 2)`.
- **Classical links.**
  - Sylvester's equation `AX = XB`.
  - Hilbert 90.
  - Genus theory: the ambiguous classes of `K/F` come from `i(Cl(F))` and the ramified primes
    (Chevalley's ambiguous class number formula).
  - The Hilbert class field.
  - Gauss's genus characters, here relative to a cubic field.
- **Open.**
  - Glued energies (reducible but indecomposable) with two unit factors: ratios `¼` and `½`
    (480 energies). Done in §11.13: the glue is a ring class group.
  - The class rule when `Cl(F) ≠ 1`, and in genus `g` with several unit factors.
  - The generating function: `Σ_E N₃(E)` through `ψ`-twisted theta series of `K/F`.
  - Lean: the block lemma (Sylvester, via Cayley–Hamilton): done in §11.12, for every split `a + b`.

### 11.12 Every genus in Lean, and the commutative algebra behind it (3 Dec 2026)
Lean: `TauTrack/Hub/FrameBlocks.lean`, `TauTrack/Hub/UnitaryCount.lean`; standard axioms only. Every
statement is for an arbitrary finite index type, so it holds in every genus, and the block statements hold
for every split `g = a + b`.
- **Frames as a predicate.**
  - `IsFrame E 𝒱` means `𝒱ᵀ = 𝒱`, `E𝒱 = 𝒱Ē`, `𝒱𝒱ᴴ = E(E + 4)` and `𝒱 ≡ E (mod 2)`.
  - `isFrame_Vt`: every `M ∈ Sp(2g, ℤ)` gives a frame of its energy.
  - `realFrames E` is the set of `𝒱(M)` with `E(M) = E`, and `realFrames_subset` puts it inside the
    frames.
- **Sylvester's lemma, over any commutative domain.**
  - `aeval_mul_of_intertwine`: `AX = XB` implies `p(A)X = Xp(B)` for every polynomial `p`.
  - `intertwine_eq_zero`: `AX = XB` and `det χ_A(B) ≠ 0` imply `X = 0`.
  - Proof: Cayley–Hamilton gives `X·χ_A(B) = 0`. Multiplying by the adjugate gives
    `det χ_A(B)·X = 0`.
  - `det χ_A(B) = ±Res(χ_A, χ_B)`, which is nonzero exactly when `A` and `B` share no eigenvalue.
  - For Hermitian `E_b`, `Ē_b = E_bᵀ` has the characteristic polynomial of `E_b`.
- **Block energies.**
  - `isFrame_fromBlocks_iff`: `𝒱_a ⊕ 𝒱_b` is a frame of `E_a ⊕ E_b` exactly when each block is a frame
    of its energy.
  - `isFrame_eq_fromBlocks`: if `det χ_{E_a}(Ē_b) ≠ 0`, every frame of `E_a ⊕ E_b` is block diagonal.
    The upper off-diagonal block intertwines `E_a` with `Ē_b`; the lower one is its transpose.
  - `frames_fromBlocks`, `ncard_frames_fromBlocks`: the frames of `E_a ⊕ E_b` are the products, and
    `#𝒱(E_a ⊕ E_b) = #𝒱(E_a)·#𝒱(E_b)`.
  - `ncard_frames_fromBlocks_scalar`: the case `E_b = k·1` with `χ_{E_a}(k) ≠ 0`. This is genus `g + 1`
    from genus `g`, and §11.11's `E₂ ⊕ (n)`.
- **The group side.**
  - `mem_symplecticGroup_blocks`, `Pt_blocks`, `Qt_blocks`, `energy_blocks`, `Vt_blocks`: the block
    embedding `Sp(2a, ℤ) × Sp(2b, ℤ) → Sp(2(a + b), ℤ)` carries `P̃`, `Q̃`, `E` and `𝒱` to block sums.
  - `realFrames_fromBlocks_between`: for disjoint spectra,
    `realFrames(E_a) × realFrames(E_b) ⊆ realFrames(E_a ⊕ E_b) ⊆ frames(E_a) × frames(E_b)`.
- **Fibres in every genus.**
  - `row_unit`, `unitary_eq_monomialU`: a unitary `U ∈ M_g(ℤ[i])` is monomial with entries in `μ₄`.
    The norms along a row are nonnegative integers with sum 1.
  - `ncard_unitary`: `#U_g(ℤ[i]) = 4^g·g!`.
  - `ncard_stabiliser`, `ncard_fibre`: every fibre of `M ↦ (E, 𝒱)` on `Sp(2g, ℤ)` has `4^g·g!`
    elements.
  - `ncard_unitary_sum`: `#U_{a+b} = C(a + b, a)·#U_a·#U_b`.
- **Units and parity.**
  - `unit_smul_frame_eqs`: `u ∈ μ₄` preserves the first three frame equations.
  - `parity_unit_orbit`: if `𝒱` and `i𝒱` both satisfy the parity, then `E = (1 + i)(iW − W′)`.
  - `parity_unit_orbit_diag`: in that case every real diagonal entry of `E` is even.
  - So when `E` has an odd diagonal entry, the parity keeps exactly `±𝒱` from each orbit `μ₄𝒱`. That is
    at most half of the integral solutions, and exactly half when every orbit meets the parity class
    (genus two, `D` odd, §11.9).
- **What this gives.**
  - `N_{a+b}(E_a ⊕ E_b) = C(a + b, a)·N_a(E_a)·N_b(E_b)` for disjoint spectra.
  - This is now fully in Lean (§11.14, `ncard_energyFibre_fromBlocks`). Below is the route by hand that
    was planned first. Its two steps were: the fibres partition `{M : E(M) = E}`, and every realised frame
    of `E_a ⊕ E_b` has realised blocks.
  - The second step holds for `g ≤ 3` (§11.10). In every genus it follows from Eichler's theorem (1952):
    a positive definite lattice decomposes uniquely into indecomposable lattices.
    - A block frame gives `S = S_a ⊕ S_b` after reordering coordinates.
    - If `S ≅ ℤ^{2g}`, then `S_a ≅ ℤ^{2a}`, since the indecomposable summands of `ℤⁿ` are its `n` lines.
    - Then §11.10's converse gives `M_a ∈ Sp(2a, ℤ)` with `M_aM_aᵀ = S_a`, and `energy_Vt_eq_iff`
      identifies its frame as `(E_a, 𝒱_a)`.
- **The commutative algebra behind it.**
  - Let `R = ℤ[i][x]`. The energy makes `ℤ[i]^g` an `R`-module `M_E`, with `x` acting by `E`.
  - Since `Ē = Eᵀ`, `M_Ē` is the `ℤ[i]`-dual `M_E^∨` with the transposed action.
  - So a frame is an `R`-linear map `M_E^∨ → M_E` (this is `E𝒱 = 𝒱Ē`). It is symmetric (`𝒱ᵀ = 𝒱`), and
    it satisfies a norm equation and a parity condition.
  - In this language the classical names line up as follows.
  - **Hilbert's basis theorem (1890).**
    - `R` is Noetherian, as a polynomial ring over a Noetherian ring, so every module of frames is
      finitely generated.
    - Hilbert proved the theorem in order to show that rings of invariants are finitely generated.
    - The example nearest to us is Igusa's (1962, 1964): the ring of Siegel modular forms of degree two
      is generated by `ψ₄, ψ₆, χ₁₀, χ₁₂, χ₃₅`. `χ₁₀` and `χ₁₂` are in Lean (S66).
  - **Hilbert's syzygy theorem (1890).**
    - Over a polynomial ring, every finitely generated module has a finite free resolution.
    - For `M_E` the resolution is the characteristic matrix,
      `0 → R^g --(x − E)--> R^g → M_E → 0` (Mathlib's `Matrix.charmatrix`).
    - The determinant `χ_E` generates the Fitting ideal, and Cayley–Hamilton says that `χ_E` kills
      `M_E`. The proof of Sylvester's lemma above uses exactly this: `χ_{E_a}` kills `M_{E_a}`, and on
      `M_{Ē_b}` it acts with determinant `±Res(χ_{E_a}, χ_{E_b})`.
    - For Igusa's ring, the one relation (`χ₃₅²` is a polynomial in the other four) is a syzygy. It gives
      the Hilbert series `(1 + T³⁵)/((1 − T⁴)(1 − T⁶)(1 − T¹⁰)(1 − T¹²))`.
  - **Krull–Remak–Schmidt** (Wedderburn, Remak, Krull, Schmidt, 1909–1928). This is the Krull that fits
    here.
    - Decomposition into indecomposables is unique for modules of finite length. It is also unique for
      finitely generated modules over a complete local ring.
    - A block energy is a decomposition `M_{E_a ⊕ E_b} = M_{E_a} ⊕ M_{E_b}`.
    - Sylvester's lemma is the vanishing of `Hom_R` between summands whose annihilators `(χ_{E_a})` and
      `(χ_{E_b})` are coprime over `ℚ(i)`. That is why frames split (`isFrame_eq_fromBlocks`).
  - **Krull's intersection theorem (1938) and Artin–Rees (1956).**
    - Let `I` be an ideal of a Noetherian ring and `N ⊆ M` finitely generated modules. Artin–Rees: the
      `I`-adic topology of `M` induces that of `N`. Hence completion is exact. Krull: in the local
      case, `⋂ IᵏM = 0`.
    - With `I = (2)`, this lets §11.9 work over `O₂ = ℤ[i][e] ⊗ ℤ₂`: congruences mod `2^k` for all `k`
      are a statement over the completion.
    - Over the complete ring, Hensel lifts the factorisation of `χ_E mod 2`, and Krull–Schmidt holds
      again. So `M_E ⊗ ℤ₂` splits along those factors, and `U(E)` lists the factors on which `E` is
      invertible.
  - **One engine.**
    - Artin–Rees is Hilbert's basis theorem applied to the Rees algebra `⊕ Iᵏtᵏ`.
    - Krull's intersection theorem is Artin–Rees plus Nakayama.
    - The syzygy theorem and the rationality of Hilbert series come from the same Noetherian induction.
    - The names rhyme because they belong to one theory: finitely generated modules over Noetherian
      rings and their completions.
  - **Where the rhyme breaks: class groups.**
    - Over a Dedekind domain with nontrivial class group, Krull–Schmidt fails for lattices:
      `𝔞 ⊕ 𝔟 ≅ O ⊕ 𝔞𝔟` (Steinitz, 1911–12).
    - Locally everything decomposes uniquely; globally the pieces are determined only up to class.
    - Latimer–MacDuffee (1933) is this statement for `M_E`: the energies with a given irreducible
      characteristic polynomial correspond to ideal classes.
    - The character `ψ` of §11.11 lives in this gap. At 2 the module splits into its unit factors,
      each with its own `μ₄`, recorded by the signs `k_𝔭`. Globally only the diagonal `μ_K` acts.
    - Whether a candidate's local signs can be matched is decided by its class in `Cl(K)/i(Cl(F))`.
- **Genus `a` inside genus `a + b`, three ways.**
  - Lattices: `E_a ⊕ E_b`. Frames split and fibres scale by `C(a + b, a)` (Lean).
  - Groups: `Sp(2a) × Sp(2b) ⊂ Sp(2(a + b))`, fixing `iI_a × iI_b` (Lean, `mem_symplecticGroup_blocks`).
  - Modular forms:
    - Witt's operator restricts a Siegel form to the diagonal `diag(Z_a, Z_b)`. For Eisenstein series,
      this is Garrett's pullback (S62, `SiegelEisenstein/GarrettPullback.lean`).
    - Siegel's `Φ` goes down at the boundary instead (`Φ E⁽²⁾_k = E_k`, `SiegelEisenstein/SiegelEisenstein.lean`).
    - In degree two, the `Sp(4, ℤ)`-orbit of the diagonal is the zero locus of `χ₁₀`, of order 2: the
      products of elliptic curves (Igusa).
    - S66's `φ₁₀,₁ = η¹⁸ϑ₁²` shows this in the first Fourier–Jacobi coefficient: `ϑ₁(τ, z)²` vanishes to
      order 2 at `z = 0`.
- **Open.**
  - ~~Eichler's step in Lean~~ Done in §11.14 (`mem_realFrames_of_fromBlocks`).
  - ~~Finiteness of `{𝒱 : IsFrame E 𝒱}`, and `N(E) = 4^g g!·#realFrames(E)` as an `ncard` statement~~
    Done in §11.14 (`frames_finite`, `ncard_energyFibre`).
  - ~~Whether every frame is realised in genus `≥ 4`~~ No: §11.15 (`exists_frame_not_mem_realFrames`).
    §11.10 has it for `g ≤ 3`. The block count does not need it.
  - The class rule when `Cl(F) ≠ 1`. (Glued genus-three energies: §11.13.)

### 11.13 Glued energies: the glue is a ring class group (3 Dec 2026)
Asserted: `scripts/numerics/siegel_count_glued.py`, 55 s. It covers `tr E ≤ 15`: 805 glued orbits,
77280 energies, 202 frame orbits. Lean: `TauTrack/Hub/GluedFrames.lean`, standard axioms only, every
genus where it says so.
- **What glued means.**
  - Let `E` have characteristic polynomial `(x − n)q(x)` with `q` irreducible, and let `E` not be a block
    sum. As in §11.11, take `disc` odd and `charpoly ≡ x³ + 1 (mod 2)`: `n` is odd and `q ≡ x² + x + 1`.
  - Let `u` be a primitive eigenvector, `Eu = nu`, and `c = uᴴu`. The lattice `ℤ[i]³` contains
    `ℤ[i]u ⊕ u^⊥`, and the quotient is `ℤ[i]/c`: the map `x ↦ uᴴx` is onto because `u` is primitive.
  - `c = 1` is a block sum along `u`. A glued energy is a genus-one piece `(n)` and a rank-two piece
    `u^⊥`, glued along `ℤ[i]/c`, as in the gluing of lattices along discriminant groups.
  - `E` acts on the glue `ℤ[i]/c` both as `n` (from the line) and through `q` (from the plane), so
    `q(n)`, the resultant of `x − n` and `q`, kills it: `c ∣ q(n)`. Asserted: `c = |q(n)|` for 70368
    energies, and `c` is a proper divisor for 6912.
- **Genus one inside every eigenline (Lean, every genus).**
  - `IsFrame.mulVec_eigen`: for a frame `𝒱` of `E` and `Eu = nu` with `n ∈ ℤ`, `𝒱ū` is again an
    `n`-eigenvector (`E𝒱ū = 𝒱Ēū = n𝒱ū`). When the eigenspace is `ℤ[i]u`, `𝒱ū = αu`
    (`exists_frame_eigen`).
  - `IsFrame.eigen_norm`: **`αᾱ = n(n + 4)`**. So every frame restricts on each integral eigenline to a
    genus-one frame of the eigenvalue: `𝒱𝒱ᴴu = |α|²u` and `E(E + 4)u = n(n + 4)u`.
  - `frame_eigen_dotProduct`: `uᴴ(𝒱y) = α·(uᵀy)`, so `𝒱` carries the conjugate of `u^⊥` into `u^⊥`. On
    that plane `𝒱` is `w₂ ∈ K₂ = ℚ(i)(θ)`, `q(θ) = 0` (asserted).
  - On blocks this is the earlier splitting. On glued energies it is new: `α` is a Gaussian integer of
    norm `n(n + 4)`, as for `SL₂(ℤ)` in genus one.
- **The glue congruence (asserted).**
  - Let `φ: ℤ[i][θ] → ℤ[i]/c` send `θ ↦ n`. Then `α ≡ κ·φ(w₂) (mod c)`, with `κ` fixed by `E` up to
    `μ₄`. This holds for all 6144 energies where `α` and `w₂` are units at `c`.
  - So the frames of a glued energy are the pairs (genus-one frame, frame of the plane) that agree on
    the glue.
- **The glue removes units.**
  - On a block sum the unit `(i, 1, 1)` commutes with `E`. It turns the parity of one factor and not
    the other, so every candidate keeps `¼` of its orbit: the block ratio `¼` of §11.11.
  - `glue_dvd_sub` (Lean, every genus): **if `U` acts by the scalar `ζ₁` on `u` and by `ζ₂` on `u^⊥`, and
    `u` is primitive, then `uᴴu ∣ ζ₁ − ζ₂`**. Scalars on the two pieces agree modulo the glue.
  - `glued_unit_scalar`: for `uᴴu ≥ 3` and `ζ₁, ζ₂ ∈ μ₄`, this forces `ζ₁ = ζ₂`. Two units of `ℤ[i]`
    differ by something of norm 2 or 4.
  - Asserted: **the unitary matrices commuting with a glued `E` are exactly the scalars `μ₄`**, for all
    805 orbits.
  - So glued energies behave like irreducible ones. Observed `#good/#all`: `½` (4512 energies),
    `0` (2400), `¼` (2016), `⅓` (480), `⅙` (288). The glued `¼` is half the candidate orbits in the good
    class, not the block `¼`.
- **The class rule with the glued order.**
  - The commutant of `E` is the ring of pairs (scalar on the line, endomorphism of the plane) that
    agree on the glue. When `ℤ[θ]` is maximal (all orbits with frames except six, `disc q = 45, 117`),
    it is the fibre product `Λ = ℤ[i] ×_{ℤ[i]/c} O_{K₂}`: pairs `(a, b)` with `a ≡ φ(b) (mod c)`. Its roots
    of unity are the diagonal `μ₄`.
  - Milnor's Mayer–Vietoris sequence for a fibre product gives
    `1 → (ℤ[i]/c)^× / (μ₄·φ(O_{K₂}^×)) → Pic(Λ) → Cl(K₂) → 1`.
  - Modulo the classes from `F`, the new part is
    `G = (ℤ[i]/c)^×/((ℤ/c)^×·μ₄) = Pic(ℤ[ci])`: the class group of the order of conductor `c` in
    `ℚ(i)`. Its classes are the forms of discriminant `−4c²`, Gauss's `x² + c²y²`.
  - Asserted: `φ(O_{K₂}^×) ⊂ (ℤ/c)^×μ₄`, and `|G| = h(ℤ[ci]) = (c/2)∏_{p | c}(1 − χ₋₄(p)/p)` for
    `c = 3, 5, 7, 11, 15, 17, 19, 29, 41`.
  - **The rule.** Take two frame orbits with ratio `w′/w`. Let `d₁ ∈ ℤ[i]` and `d₂O_{K₂}` be the
    numerators of its two components, prime to `c`, and put `g = d₁/φ(d₂) ∈ G`.
    - The parity statuses agree exactly when `g = 1`.
    - They differ exactly when `g = [1 + i]`, the class of the prime over 2.
    - Asserted on 75 pairs: 31 agree, 44 differ.
    - Not tested: 20 pairs whose numerator meets `c` (`gcd(n(n + 4), c) = 5`), and 6 pairs where
      `ℤ[θ]` is not maximal at `c` (`disc q = 117`, `c = 3`).
  - So `N₃(E)/384 = 2·#{𝔫 : ψ(𝔫/𝔫₀) = ψ₀(E)}`, with `ψ` a character of `Pic(Λ)/i(Pic(Λ_F))` and
    `ψ(1 + i) = −1`: the formula of §11.11, with `Λ` in place of `O_K`.
  - **Proof.**
    1. Steps 1–3 of §11.11 run unchanged with `Λ` in place of `O_K`:
       - `Λ` is maximal at 2, since `disc` is odd.
       - At the primes over `c` there are no new ambiguous classes. There `ℤ_ℓ[i]/ℤ_ℓ` is unramified or
         split, so a norm-one unit of `Λ_ℓ` is `y/c(y)` with `y ∈ Λ_ℓ^×`.
       - Write `λ₁ = y₁/ȳ₁` and `λ₂ = y₂/c(y₂)`. The glue gives `y₁ ≡ rφ(y₂)` with `r ∈ (ℤ/c)^×`; replace
         `y₂` by `ry₂`.
    2. Step 4: `[𝔓₁] ∉ i(Pic(Λ_F))`. Otherwise `π/c(π)` is a norm-one unit of `Λ`, hence diagonal
       (`glued_unit_scalar`), with signs `(k, k)`. But its signs are `(1, 0)`.
    3. In `G` the class of `𝔓₁` is that of `1 + i`. `one_add_I_not_glued` (Lean): for `c ≥ 2`,
       `1 + i ≢ rζ (mod c)` for every `r ∈ ℤ` and `ζ ∈ μ₄`, because one coordinate of `1 + i − rζ` is 1. ∎
- **Which residue symbol decides.**
  - `(1 + i)² = 2i` lies in `(ℤ/c)^×μ₄`, so `[1 + i]` has order 2 in `G`. A character with
    `ψ(1 + i) = −1` sees the 2-part of `Pic(ℤ[ci])`.
  - For a prime `c = ℓ ≡ 3 (mod 4)`, `G = 𝔽_{ℓ²}^×/(𝔽_ℓ^×μ₄)` is cyclic of order `(ℓ + 1)/2`.
    - **`ℓ ≡ 3 (mod 8)`**: `ψ(d) = (N d/ℓ)`, the Legendre symbol of the norm, and `(2/ℓ) = −1`. For
      `ℓ = 3` the ring class field of `ℤ[3i]` is `ℚ(ζ₁₂)`; for `c = 5` (split) it is `ℚ(i, √5)`, with
      `ψ(d) = (N d/5)` again.
    - **`ℓ ≡ 7 (mod 8)`**: `(2/ℓ) = +1`, so no quadratic character sees the flip. For `ℓ = 7`,
      `G = ℤ/4` and `ψ(d) = d^{12} = (d/7)₄`, the quartic residue symbol in `ℤ[i]`:
      `(1 + i)^{12} = (2i)⁶ = −64 ≡ −1 (mod 7)`.
    - In general the smallest such `ψ` has order the 2-part of `(ℓ + 1)/2`: `[1 + i]` is the element of
      order 2 in the cyclic group `G`. For `ℓ = 31` that order is 16.
  - **The parity of a glued frame count is read by a residue symbol of `ℤ[i]` at the glue modulus.**
    Which symbol it is depends on how much of 2 divides `h(ℤ[ci])`.
- **Classical links.**
  - Gluing of lattices along discriminant groups (Witt; Nikulin 1979; Conway–Sloane).
  - Fibre products of orders and Milnor's Mayer–Vietoris sequence for `Pic` (Milnor 1971).
  - Ring class groups and forms of discriminant `−4c²` (Gauss; Cox, *Primes of the form x² + ny²*).
  - Quadratic and quartic (biquadratic) residue symbols in `ℤ[i]` (Gauss 1828–32).
  - The genus-one restriction is §11.0's `ℚ(i)` count, now inside every eigenline.
- **Links of ours to classical results.**
  - The parity ratios of §11.11 are reached by the class group of `ℤ[ci]`.
  - The block/glued/irreducible trichotomy is the question whether `(i, 1)` lies in the commutant
    order.
- **Open.**
  - Frames whose numerator meets `c` (`gcd(n(n + 4), c) > 1`). This needs the local structure of `Λ` at
    the glue.
  - Glue moduli where `ℤ[θ]` is not maximal.
  - The glue congruence in Lean (the frame on `ℤ[i]/c`).
  - The same analysis in genus `g` with several eigenlines: an iterated fibre product, and `Pic` of a
    chain of glues.

### 11.14 The full count `N(E)` in Lean (3 Dec 2026)
Lean: `TauTrack/Hub/EnergyCount.lean`, `TauTrack/Hub/BlockRealise.lean`; standard axioms only. Every
statement holds in every genus and for every split `g = a + b`. `N(E)` is the cardinality of
`energyFibre E = {M ∈ Sp(2g, ℤ) : E(M) = E}`.
- **Finiteness.**
  - `sq_le_trace_energy`: every entry of `M ∈ Sp(2g, ℤ)` has `M_{kl}² ≤ tr E + 2g`. This is
    `trace_energy` (`tr E = Σ M_{kl}² − 2g`) with all but one square dropped.
  - `energyFibre_finite`: finitely many `M` have a given energy. Hence `realFrames_finite`.
  - `normSq_le_of_isFrame`: every entry of a frame has `|𝒱_{ij}|² ≤ tr E(E + 4)`, the trace of
    `𝒱𝒱ᴴ = E(E + 4)`.
  - `frames_finite`: finitely many frames have a given energy, realised or not.
- **The count in every genus.**
  - `ncard_energyFibre`: `N(E) = 4^g·g!·#realFrames(E)`.
  - `realFrames_eq_image`: the realised frames are the image of the energy fibre under `M ↦ 𝒱(M)`.
  - The fibres of that map are cosets of the stabiliser, each of size `4^g·g!` (`ncard_fibre`), and they
    partition the energy fibre.
- **Eichler's step for `ℤ^{2g}`** (`mem_realFrames_of_fromBlocks`).
  - If `𝒱_a ⊕ 𝒱_b` is a realised frame of `E_a ⊕ E_b`, then `𝒱_a` is a realised frame of `E_a` and
    `𝒱_b` one of `E_b`. There is no hypothesis on the spectra.
  - Proof, in six steps.
    1. **The Gram matrix splits** (`gram_side`). `P̃ = E + 2` and `Q̃ = 𝒱` are block diagonal
       (`Pt_gram`, `Qt_gram`). The real and imaginary parts of `P̃` and `Q̃` are sums and differences of
       the four blocks of `S = MMᵀ`, so all four blocks vanish between the two parts.
    2. **The columns split** (`col_split`). The rows of `M` are a basis of `ℤ^{2g}`, split into two
       orthogonal families. Write the unit vector `e_j = x_a + x_b`, with `x_a` in the span of the
       first family and `x_b` in the span of the second. Then `1 = |x_a|² + |x_b|²` with both terms
       nonnegative integers, so one of them is `0`. Hence column `j` of `M` vanishes on one family of
       rows.
    3. **Pairs stay together** (`J_eq_zero_of_types`). `MᵀJM = J`, and `J` couples only indices on the
       same side. So if column `j` belongs to one part and column `j′` to the other, then `J_{jj′} = 0`.
       Since `J` pairs `x_j` with `y_j`, each pair `(x_j, y_j)` lies on one side.
    4. **The sides have the right sizes** (`card_le_of_split`). The rows of the first family are
       supported on the columns of the first part. Since `MN = 1`, that submatrix has a right inverse,
       so by rank there are at most as many rows as columns. The same holds for the second family. Both
       totals are `2g`, so the first part has exactly `2a` columns, in `a` pairs.
    5. **A permutation makes `M` a block sum** (`exists_side_diagonal`, `exists_blocks_of_side`). A
       permutation `σ` of `{1, …, g}`, applied to both halves, moves those `a` pairs to the first `a`
       places. It lies in `Sp(2g, ℤ) ∩ O(2g)`, which is inside the stabiliser. So `Mσ` is symplectic
       with the same Gram matrix, and therefore (`energyM_VtM_eq_iff`) it has the same energy and frame.
       After this permutation the matrix does not couple the two parts.
    6. **Each summand is symplectic** (`mem_symplecticGroup_blocks_iff`). A block sum is symplectic
       exactly when both summands are. `energy_blocks`, `Vt_blocks` and `fromBlocks_inj` then read off
       the energy and frame of each summand.
- **The block count.**
  - `realFrames_fromBlocks`: if `det χ_{E_a}(Ē_b) ≠ 0`, then
    `realFrames(E_a ⊕ E_b) = realFrames(E_a) × realFrames(E_b)`.
  - `ncard_energyFibre_fromBlocks`: **`N(E_a ⊕ E_b) = C(a + b, a)·N(E_a)·N(E_b)`**.
  - Nothing is left to be done by hand. The proof does not use §11.10's "every frame is realised": the
    count is stated for realised frames, and step 2 proves Eichler's step for them directly.
- **Classical links.**
  - Eichler (1952): a positive definite lattice decomposes uniquely into indecomposable lattices.
    - The indecomposable summands of `ℤⁿ` are its `n` coordinate lines.
    - Step 2 is the standard argument for this: a unit vector lies wholly in one of two orthogonal
      summands.
  - The binomial `C(a + b, a)` counts the choices of the `a` coordinates that carry the first part. This
    is `ncard_unitary_sum`, `#U_{a+b} = C(a + b, a)·#U_a·#U_b`, seen on the group side.
- **Links of ours to classical results.**
  - Through frames, the block count is the `ℤ^{2g}` case of Eichler's unique decomposition.
  - The disjoint-spectra hypothesis is used only to split all frames (Sylvester's lemma, §11.12). The
    realised frames split by the lattice argument alone.
- **Open.**
  - ~~Whether every frame is realised (`realFrames = frames`) in genus `≥ 4`~~ No, from genus four on:
    §11.15.
  - The glued and iterated-glue counts of §11.13 in Lean.

### 11.15 Which frames are realised: Hermitian lattices over `ℤ[i]` and the Gaussian `E₈` (3 Dec 2026)
Lean: `TauTrack/Hub/GaussianE8.lean`, standard axioms only. Asserted:
`scripts/numerics/frames_gaussian_e8.py`, 7 s.
- **The answer.** Every frame with `E ≥ 0` is realised in genus `g ≤ 3`, and not in genus `g ≥ 4`.
  - The first unrealised frame is in genus four: `E = 2·I₄`,
    `𝒱 = 2·(0 A; Aᵀ 0)` with `A = (1 + i, 1; −1, 1 − i)` and `AAᴴ = 3`. Its Gram matrix is `E₈`.
  - `g ≥ 4` is in Lean. `g ≤ 3` is by hand, from §11.10 and the classification of unimodular lattices
    of rank `≤ 7`, which TauCeti has in Lean (below).
- **The frame as a lattice** (`frameGram`, `frameGram_energyM_VtM`).
  - A frame `(E, 𝒱)` determines the integer matrix `S = (A B; C D)`, given by `A + D = Re E + 2`,
    `A − D = Re 𝒱`, `B − C = Im E` and `B + C = −Im 𝒱`. The parity `𝒱 ≡ E (2)` makes it integral.
  - The frame equations make `S` symmetric and symplectic: `P̃(S) = E + 2`, `Q̃(S) = 𝒱`.
  - `S` is positive definite when `E ≥ 0`. On each eigenspace of `E`, with eigenvalue `λ`,
    `|Re vᵀ𝒱v| ≤ √(λ(λ + 4))·|v|² < (λ + 2)|v|²`.
  - For a realised frame, `S = MMᵀ` (`frameGram_energyM_VtM`).
  - `SJS = J` says that `K = S⁻¹J` satisfies `K² = −1`, and `K` is integral. So `ℤ^{2g}`, with `K`
    acting as `i`, is a `ℤ[i]`-module. Its Hermitian form has real part `S` and imaginary part the
    symplectic form `J`, and it is unimodular because `S` and `J` both are.
  - **So frames with `E ≥ 0` are unimodular positive definite Hermitian `ℤ[i]`-lattices of rank `g`,
    each with a chosen symplectic basis.**
  - §11.10's argument (signed permutations) shows that a frame is realised exactly when its lattice is
    the standard `ℤ[i]^g`, equivalently when `(ℤ^{2g}, S) ≅ ℤ^{2g}`.
- **The parity obstruction** (`even_dotProduct_mulVec_of_diag`, `not_mem_realFrames_of_even`).
  - For a realised frame, `S = MMᵀ` represents 1, at `x = M⁻ᵀe_k`.
  - A symmetric form with even diagonal takes only even values. In `ℤ/2`, the terms `(k, l)` and
    `(l, k)` cancel, and the diagonal terms vanish.
  - So a frame whose `S` has even diagonal is never realised. In terms of the frame, this is
    `E_kk + Re 𝒱_kk ≡ E_kk − Re 𝒱_kk ≡ 2 (mod 4)` for every `k`. It holds in every genus.
- **The Gaussian `E₈`** (`isFrame_e8`, `e8Frame_not_mem_realFrames`, `frameGram_e8Frame`).
  - `E₈` carries a `ℤ[i]`-structure. In the coordinates `D₈ ∪ (D₈ + (½)⁸)`, the rotation
    `(x₁, x₂, …) ↦ (−x₂, x₁, −x₄, x₃, …)` preserves `E₈` and squares to `−1`.
  - The frame above has Gram matrix `E₈`. `frameGram_e8Frame` gives an explicit `B ∈ GL₈(ℤ)` with
    `BᵀSB` equal to Mathlib's Cartan matrix `CartanMatrix.E 8`, checked by `decide`.
  - `E₈` is even, so the parity obstruction applies.
- **Every genus from four on** (`exists_frame_not_mem_realFrames`).
  - `2·I₄ ⊕ 0` has the frame `e8Frame ⊕ 0`.
  - If that frame were realised, Eichler's step (§11.14, `mem_realFrames_of_fromBlocks`) would realise
    `e8Frame`.
  - The parity obstruction alone does not reach this case: the zero block gives odd diagonal entries.
    Here the block count's converse is what carries the genus-four example upward.
- **Genus by genus.**
  - **`g ≤ 3`.** Unimodular lattices of rank `≤ 7` are `Iₙ` (Hermite's inequality for rank `≤ 5`, then
    the splitting off of unit vectors). So every frame with `E ≥ 0` is realised and `N(E) = 4^g g!·#frames(E)`.
    - TauCeti has the lattice statement in Lean:
      `IntegralLattice.IsPosDef.subsingleton_of_vectorsOfNorm_one_eq_empty_of_finrank_le_seven` with
      `IsPosDef.unitNormDecomposition`.
    - The bridge from frames to TauCeti's `IntegralLattice` is not written.
  - **`g = 4`.** Rank 8 has `I₈` and `E₈` (TauCeti:
    `IsPosDef.nonempty_isometry_of_isUnimodular_of_finrank_le_nine`). So **a frame is realised exactly
    when its Gram matrix has an odd diagonal entry**. The direction "even ⟹ not realised" is in Lean.
  - **`g = 5`.** Both `ℤ^{10}` and `E₈ ⊕ ℤ²` are odd. A frame is realised exactly when `S` has `4g`
    vectors of norm 1; parity no longer decides.
  - **`g ≥ 6`.** In rank 12 the odd lattices are `ℤ^{12}`, `E₈ ⊕ ℤ⁴` and `D₁₂⁺` (no vectors of
    norm 1). Whether `D₁₂⁺` carries a `ℤ[i]`-structure, and so gives frames, is open here. It does not
    occur at `E = 2·I₆` (census below).
- **Census for `E = 2·I_g`** (asserted).
  - `𝒱 = 2W` with `W` symmetric and `WWᴴ = 3`.
  - Odd genera have no frames: `|det W|² = 3^g`, and `3` is inert in `ℤ[i]`. Genus one has none
    since `3` is not a norm.
  - Frame counts by genus:

    | `g` | frames | realised (`S ≅ ℤ^{2g}`) | `E₈`-type |
    |---|---|---|---|
    | 2 | 32 | 32 | 0 |
    | 4 | 5760 | 4224 | 1536 |
    | 6 | 1781760 | 1044480 | 737280 (`E₈ ⊕ ℤ⁴`) |

  - In genus four, every odd `S` has 8 orthonormal unit vectors (so `S ≅ ℤ⁸`). Every even `S` has none
    and 240 roots.
  - `N(2·I₄) = 4⁴·4!·4224 = 25 952 256`. The `E₈`-type frames are `4/15` of all frames of `2·I₄`.
  - In genus six every `S` is odd. The realised ones (`ℤ^{12}`, 24 unit vectors) are `17/29` of all
    frames, and the rest (`E₈ ⊕ ℤ⁴`, 8 unit vectors) are `12/29`. Parity no longer decides; the number
    of unit vectors does. `N(2·I₆) = 4⁶·6!·1044480 = 3 080 296 857 600`. This is the script's
    `--genus6` mode, about half an hour; unit vectors there are counted by PARI's `qfminim`.
  - `tr E = tr S − 2g`, and `E₈` has minimum 2, so `E₈`-type frames have `tr E ≥ 8` in genus four.
    Equality holds exactly for bases made of roots. 1820 random symplectic root bases gave 1369
    distinct energies of trace 8, all with diagonal `2`, so `2·I₄` is one of many.
- **Classical links.**
  - **Principal polarizations.**
    - A frame with `E ≥ 0` is a point `Z ∈ ℍ_g` at which the complex structure `K` is integral. So
      `ℂ^g/(ℤ^g + Zℤ^g)` has the automorphism `K` acting as `i`, and it is `E_i^g`, where `E_i` is
      `y² = x³ − x`.
    - The frame is a principal polarization on `E_i^g`. The realised frames, the orbit of `iI_g`, are
      the product polarization.
    - Principal polarizations on `E^g` with CM by `O_K` correspond to positive definite unimodular
      Hermitian `O_K`-forms (Hayashida–Nishi 1965 for `g = 2`; Birkenhake–Lange, *Complex Abelian
      Varieties*).
    - So "every frame is realised" says that `E_i^g` has only the product principal polarization.
      That holds for `g ≤ 3` and fails from `g = 4`, where the Gaussian `E₈` gives an indecomposable
      one.
  - **Fixed points.** `K ∈ Sp(2g, ℤ)` has `K² = −1` and fixes `Z`. Realised frames are those whose `K`
    is `Sp(2g, ℤ)`-conjugate to `J` (`K = M⁻ᵀJMᵀ` when `S = MMᵀ`). For `Sp(4, ℤ)` the elliptic fixed
    points were classified by Gottschling (1961).
  - **Unimodular lattices.** Hermite (1850) for rank `≤ 5`; Mordell (1938), `E₈` is the only even one in
    rank 8; Kneser (1957), neighbours; Conway–Sloane, Ch. 16.
- **Links of ours to classical results.**
  - The frame equations `𝒱ᵀ = 𝒱`, `E𝒱 = 𝒱Ē`, `𝒱𝒱ᴴ = E(E + 4)`, `𝒱 ≡ E (2)` are, coordinate by
    coordinate, the arithmetic of principal polarizations on `E_i^g`.
  - `N(E) = 4^g g!·#realFrames(E)` counts only the product polarization. `#frames(E)` sums over all of
    them.
  - Eichler's step (§11.14) turns the genus-four `E₈` into a counterexample in every higher genus.
- **Open.**
  - The bridge to TauCeti's `IntegralLattice`, giving `g ≤ 3` (every frame realised) and the exact
    genus-four criterion in Lean.
  - ~~Whether the `ℤ[i]`-structure on `E₈` is unique up to isometry.~~ Yes: classical (Carter 1972),
    see §11.16.
  - ~~Genus six: whether `D₁₂⁺` carries a `ℤ[i]`-structure.~~ Yes: Beauville's `Γ₁₂` (§11.16). It does
    not occur at `2·I₆`.
  - ~~The period matrix `Z` of the `E₈`-polarized `E_i⁴`, and whether it is a Jacobian.~~ Done in §11.16:
    it is Varley's fourfold, not a Jacobian, and `J/f₄² = 35/81` there.
  - `#frames(E)` summed over polarizations as a Siegel–Weil-type average, with `N(E)` as the
    product-polarization part.

### 11.16 The Jacobian test: Schottky's form at Varley's fourfold (3 Dec 2026)
Lean: `TauTrack/Hub/FrameComplex.lean`, standard axioms only. Asserted:
`scripts/numerics/frames_schottky.py`, 20 s (`--all`, every frame of `2·I₄`, about 25 min).
- **The answer.**
  - The `E₈` frame's abelian fourfold is **Varley's fourfold** (Varley 1986). Beauville obtained it the
    same way, from `E₈` with an automorphism of square `−1`.
  - It is not a Jacobian, and Schottky's form does not vanish there. `J/f₄² = 35/81` there, proved
    in §11.17 (numerically to 15 digits).
  - At the realised frames, `J = 0`.
- **Our frames are Beauville's Gaussian lattices.** Beauville, *Abelian varieties associated to
  Gaussian lattices*, arXiv:1112.2843 (v2, January 2012):
  - a unimodular lattice `Γ` with an automorphism `i`, `i² = −1`, gives `A_Γ = Γ_ℝ/Γ ≅ E_i^g`, with the
    imaginary part of the Hermitian form as polarization;
  - the polarization is principal exactly when `Γ` is unimodular, and `A_Γ` is indecomposable exactly
    when `Γ` is indecomposable over `ℤ[i]`;
  - for `g > 1`, `A_Γ` is never a Jacobian (§4.2, below);
  - `Aut(A_Γ)` is the centraliser of `i` in `Aut(Γ)`, of order 46080 for `E₈`. For `E₈` the structure
    `i` is unique up to conjugacy; Beauville calls this classical and cites Carter (1972);
  - for even `Γ` there are `2^{g/2−1}(2^{g/2} − (−1)^{g/4})` vanishing even thetanulls: 10 for `E₈`,
    Varley's example;
  - Debarre (1987): Varley's fourfold is the only indecomposable principally polarized fourfold with 10
    vanishing even thetanulls that is not a hyperelliptic Jacobian.

  **A frame is Beauville's datum with a chosen symplectic basis:** `Γ = (ℤ^{2g}, S)` and `i = K = J·S`
  (equal to `S⁻¹J`, since `SJS = J`). This answers two open items of §11.15:
  - the `ℤ[i]`-structure on `E₈` is unique up to isometry (Carter);
  - `D₁₂⁺` does carry one. It is Beauville's `Γ₁₂` (his Example 1, coordinate rotation), odd and
    indecomposable. Its frames are at energies other than `2·I₆`.
- **The complex structure in Lean** (`FrameComplex.lean`).
  - `J_mul_mul_self`, `J_mul_transpose_mul`, `J_mul_mem_symplecticGroup`: for symmetric symplectic `S`
    over any commutative ring, `K = J·S` has `K² = −1`, `KᵀSK = S` and `K ∈ Sp`.
  - `frameGram_inj`: the Gram matrix determines the frame, given the parity `𝒱 ≡ E (2)`.
  - `mem_realFrames_iff_conj`: **a frame is realised exactly when `P·K = J·P` for some
    `P ∈ Sp(2g, ℤ)`**, that is, when its complex structure is the standard one in another symplectic
    basis.
    - Forwards, `P = Mᵀ`, since `MᵀJM = J`.
    - Backwards, `P⁻¹ = −JPᵀJ` turns `P·J·S = J·P` into `S = PᵀP`. Then `M = Pᵀ` has `MMᵀ = S`, and
      `frameGram_inj` gives `E = E(M)` and `𝒱 = 𝒱(M)`.
  - `e8Gauss`, `e8Gauss_mul_self`, `e8Gauss_isometry`, `e8Gauss_eq`: the `E₈` frame's `K`, written on the
    simple roots. It is an integer matrix with `K² = −1` and `KᵀCK = C`, where `C` is Mathlib's Cartan
    matrix of `E₈`. So it is an element of the Weyl group squaring to `−1`.
- **The period point.**
  - With `Z = X + iY` and Hermitian form `H(u, v) = ūᵀY⁻¹v` on `ℂ^g/(Zℤ^g + ℤ^g)`, the real Gram matrix
    in the coordinates `(x, y) ↦ Zx + y` is `S = (Y + XY⁻¹X, XY⁻¹; Y⁻¹X, Y⁻¹)`.
  - So `Y = S₂₂⁻¹` and `X = S₁₂S₂₂⁻¹`. For a frame, `Z` lies in `M_g(ℚ(i))`.
  - For the `E₈` frame:
    `Z = (−½+i, ½, −1+i/2, i/2; ½, ½+i, −i/2, 1+i/2; −1+i/2, −i/2, −½+i, −½; i/2, 1+i/2, −½, ½+i)`.
    `Im Z` has eigenvalues `1 ± 1/√2`, each twice.
  - Every automorphism `t` fixes `Z` exactly, through `γ = J t J⁻¹` (asserted in `ℚ(i)`).
- **Schottky's form.**
  - `J = f₄² − f₈ = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}`, computed from the 136 even theta constants with S44's
    formulas.
  - Igusa (1981): on `A₄` it vanishes exactly on the closure of the Jacobian locus.
  - Values (printed, never asserted):

    | point | `J` | `f₄` | `J/f₄²` |
    |---|---|---|---|
    | `E₈` frame | `61.979154775459` | `11.976538418105` | `0.432098765432100` (`35/81 = 0.432098765432099`) |
    | `i·I₄` | `3·10⁻¹⁴` | `4.491201906789` | `≈ 0` |

  - All 5760 frames of `2·I₄` (`--all`): the 4224 realised ones have `|J/f₄²| < 6·10⁻¹⁵`, and the
    1536 `E₈`-type ones have `J/f₄²` in `[0.432098765432098, 0.432098765432102]`. They give one point
    of `A₄` up to isomorphism, by Carter's uniqueness.
- **The theta constants at Varley's point.**
  - Exact: the automorphism group (generated by `K` and the complex reflections below) has three orbits
    on the 136 even characteristics, of sizes 120, 10 and 6. `K` moves all 120 and fixes the other 16.
  - Exact: `θ⁸` is constant on each orbit. Every automorphism fixes `Z`, and
    `θ[γm](γZ)⁸ = det(CZ + D)⁴ θ[m](Z)⁸` with `det(CZ + D)⁴ = 1`: the group acts on the tangent space
    through reflections of determinant `−1` and through `K = i·1`, of determinant `i⁴ = 1`.
  - Numerically, `θ⁸` is `0` on the 10 (Beauville's vanishing thetanulls), `c` on the 6 and `c/16` on
    the 120.
  - These three values give, exactly,
    `J/f₄² = 1 − 16·(6 + 120/16²)/(6 + 120/16)² = 1 − 46/81 = 35/81`.
  - The ratio `1/16` is proved in §11.17.
- **Realised exactly when on the Jacobian locus** (by hand, with Beauville §4.2). Claim: a frame with
  `E ≥ 0` is realised exactly when its abelian variety lies in the closure `J̄_g` of the Jacobian locus
  in `A_g`.
  - (⟹) A realised frame gives `E_i^g` with the product polarization: `g` elliptic curves, each a
    Jacobian.
  - (⟸) Points of `J̄_g` in `A_g` are products of Jacobians of smooth curves: Jacobians of curves of
    compact type.
    - The decomposition of a principally polarized abelian variety into indecomposable ones is unique
      (classical; e.g. Birkenhake–Lange, *Complex Abelian Varieties*). `K` is an automorphism acting as
      the scalar `i` on the tangent space. So it permutes the factors, preserves each factor's tangent
      space, and hence maps each factor to itself.
    - Each factor of dimension `h` is then itself a Gaussian principally polarized abelian variety.
    - For `h ≥ 2` it is not a Jacobian (Beauville §4.2). By Torelli, an automorphism of a Jacobian that
      acts as a scalar on `H⁰(Ω)` acts trivially on the canonical image. So it is the identity or the
      hyperelliptic involution, and the scalar is `±1`, never `i`.
    - So every factor has dimension 1, and the Gaussian lattice is an orthogonal sum of `g` lattices of
      rank 2. The only unimodular positive lattice of rank 2 is `ℤ²`, so the sum is the standard
      `ℤ[i]^g`, which is realised (§11.15).
  - **In genus four, with Igusa: a frame is realised ⟺ Schottky's form vanishes at its period point ⟺
    `S` has an odd diagonal entry.**
  - The census of §11.15 reads: the 4224 realised frames of `2·I₄` sit at `E_i⁴` with the product
    polarization, on `J̄₄`. The 1536 `E₈`-type frames all sit at Varley's fourfold, off it.
  - In genus six, the `E₈ ⊕ ℤ⁴` frames give Varley's fourfold `× E_i²`, which is off `J̄₆` by the same
    argument.
- **Springer's regular elements and the Petrie projection** (the author's recollection of the June corpus: figure 06 of
  `Fugue/01-atlas/figure-atlas.md`, the 240 roots in the Coxeter, or Petrie, projection, 8 concentric
  30-gons).
  - That plane is an eigenplane of a Coxeter element `c`, of order `h = 30`.
  - Springer (1974), *Regular elements of finite reflection groups*: for a regular number `d`,
    - the regular elements of order `d` form one conjugacy class;
    - their `ζ_d`-eigenspace has dimension `a(d)`, the number of degrees divisible by `d`;
    - the centraliser acts on that eigenspace as a complex reflection group whose degrees are those
      degrees.
  - The degrees of `W(E₈)` are 2, 8, 12, 14, 18, 20, 24, 30.
    - `d = 30`: the Coxeter element. Its eigenspace is a line, the Petrie plane, and its centraliser is
      cyclic of order 30.
    - `d = 4`: the degrees 8, 12, 20, 24, so `a(4) = 4`. A regular element of order 4 has a
      4-dimensional `i`-eigenspace, so it squares to `−1`. By Carter's uniqueness it is our `K`, and its
      `i`-eigenspace is the tangent space `ℂ⁴` of Varley's fourfold.
    - The centraliser is the Shephard–Todd group `G₃₁`, of order `8·12·20·24 = 46080`, Beauville's
      order. So **the automorphism group of Varley's fourfold is `G₃₁`, acting on its tangent space by
      the reflection representation**.
    - Its 60 reflections are `t_r = s_r s_{Kr}`, one for each `ℤ[i]`-line of roots (`240/4`). Asserted:
      the 60 commute with `K`, preserve `S` and `J`, and with `K` generate exactly 46080 elements.
    - `d = 3` and `d = 6`: the degrees 12, 18, 24, 30, giving `G₃₂` of order 155520. This is the
      Eisenstein `E₈` and an indecomposable principal polarization on `E_ρ⁴`, the hexagonal parallel
      (§8).
  - So the Petrie plane and our tangent space come from the same theory: `d = 30` gives a line, `d = 4`
    gives `ℂ⁴`.
- **Links of ours to classical results.**
  - Frames are Beauville's Gaussian lattices with a symplectic basis, and the frame `e8Frame` is
    Varley's fourfold. The frame equations of §11.15 are reached from `Sp(2g, ℤ)` and the Cayley
    transform, not from the lattice side.
  - Realisation (an `Sp(2g, ℤ)` statement) is equivalent to lying on `J̄_g`. In genus four,
    Schottky's form therefore decides realisation, and the frame census of `2·I₄` splits into
    4224 Jacobian points and 1536 at Varley's fourfold.
  - The value `J/f₄² = 35/81` at Varley's fourfold, from the orbit pattern `(0, c, c/16)`. It is not in
    the sources read (Beauville's paper).
  - The automorphism group `G₃₁`, through Springer, ties the Gaussian structure to the Petrie
    projection of the June corpus.
- **Open.**
  - ~~Prove `θ⁸(120-orbit)/θ⁸(6-orbit) = 1/16` exactly.~~ Done in §11.17, by Riemann's relation and a
    signed theta series of `E₈`, not by the isogeny `[1 + i]`.
  - Lean: the period map `S ↦ Z(S)`, and Schottky's form vanishing at every realised period point. S44
    has `J(i·I₄) = 0` (`schottkyForm_E8_D16_Ei4`); what is missing is the transformation along `Mᵀ`.
  - Lean: the 60 complex reflections, and the order 46080.
  - The Eisenstein `E₈` frame at `ρ`, and its fourfold with automorphism group `G₃₂`.
  - A frame of Beauville's `Γ₁₂ = D₁₂⁺` in genus six, and its energy.

### 11.17 Proof that `J/f₄² = 35/81` at Varley's fourfold (3 Dec 2026)
Asserted (exact parts): `scripts/numerics/frames_schottky.py` (e)–(g), about 70 s. The author asked for a
proof of the ratio `1/16` of §11.16. Three steps: magnitudes, then the phase, then the value.
- **Step 1: `|θ|²` is a signed theta series of the lattice.**
  - Write `|θ[a, b](Z)|²` as a double sum over `p, p′ ∈ ℤ^g + a/2`. Pass to `s = p + p′` and
    `d = p − p′`, which satisfy `s ≡ d + a (2)`.
  - The `d`-sum runs over a coset of `2ℤ^g` with Gaussian weight `e^{−(π/2)dᵀYd}`. Apply Poisson
    summation to it. The result, for even `[a, b]` and every `Z = X + iY`, is
    `|θ[a, b](Z)|² = (2^g det Y)^{−1/2} Σ_{λ = (u, v) ∈ ℤ^{2g}} (−1)^{q(λ)} e^{−(π/2) S[λ]}`,
    with `q(u, v) = u·v + a·v + b·u (mod 2)`.
  - Here `S` is the lattice of §11.16 (`Y = S₂₂⁻¹`, `X = S₁₂S₂₂⁻¹`), and `q` is the quadratic form
    on `Γ/2Γ` attached to the characteristic. So **a squared theta constant is the theta series of the
    lattice at `τ = i/2`, signed by the characteristic.** Checked numerically at all 136
    characteristics.
- **Step 2: the coset theta series of `E₈`.**
  - `E₈/2E₈` has `1 + 120 + 135` classes: zero, the classes `±r` of the roots, and the classes of
    norm-4 frames (16 vectors each). This is classical (Conway–Sloane, ch. 4) and is asserted by
    enumeration.
  - `W(E₈)` is transitive on each kind of class, so only three coset series occur: `T₀`, `T_R` and
    `T_F`.
  - Sum over all classes, with and without the sign `(−1)^{S/2}` (which is `−1` exactly on root
    classes), and take the zero class alone:
    - `T₀ = E₄(2i)`;
    - `T₀ + 120T_R + 135T_F = E₄(i/2)`;
    - `T₀ − 120T_R + 135T_F = E₄((1+i)/2)`.
  - The values of `E₄` at these points are classical:
    - `E₄(2i) = (11/16)E₄(i)`, from `E₄ = ½(θ₂⁸ + θ₃⁸ + θ₄⁸)`. At `i`, `θ₂⁴ = θ₄⁴ = θ₃⁴/2` by
      Jacobi's identity and `τ ↦ −1/τ`, and Landen's formulas carry this to `2i`. The arithmetic
      happens in `ℚ(√2)` and is asserted exactly. Equivalently, `j(2i) = 66³`.
    - `E₄(i/2) = 2⁴E₄(2i) = 11E₄(i)`.
    - `E₄((1+i)/2) = (i − 1)⁴E₄(i) = −4E₄(i)`.
  - So `(T₀, T_R, T_F) = (11/16, 1/16, 1/48)·E₄(i)`.
  - Let `A_m` and `B_m` be the signed counts of root classes and frame classes. Then
    `1 + A_m + B_m = 16`, since the Arf invariant is 0, and with `det Y = 1/4`:
    `|θ_m|² = (E₄(i)/2)·(1 + A_m/24)`.
  - Asserted exactly: `A_m` is constant on the three orbits.

    | orbit | `A_m` | `B_m` | `|θ_m|²` |
    |---|---|---|---|
    | 120 | 8 | 7 | `(2/3)E₄(i)` |
    | 6 | 40 | −25 | `(4/3)E₄(i)` |
    | 10 | −24 | 39 | `0` |

  - So `|θ⁸(120)|/|θ⁸(6)| = (1/2)⁴ = 1/16`. The ten vanishing thetanulls appear as the
    characteristics with `A = −24`.
- **Step 3: the phase.**
  - Riemann's theta formula at `z = 0` gives `2^g θ_m⁴ = Σ_n (−1)^{a·b′ + b·a′} θ_n⁴`. This is checked
    numerically at a random genus-two point and at Varley's point.
  - Take `m` in the orbit of 6 and divide by `θ_m⁴ ≠ 0`. With `r = θ⁸(120)/θ⁸(6)` and `s` a square
    root of `r`:
    - each `n` in the orbit of 6 contributes `±1`;
    - each `n` in the orbit of 120 contributes `±s`, where `|s| = 1/4`;
    - the 10 vanishing characteristics and the odd ones contribute nothing.
  - So `16 = s₆ + s·s₁₂₀` with integers `|s₆| ≤ 6` and `s₁₂₀`. Then `s·s₁₂₀ = 16 − s₆ ≥ 10` is real and
    non-zero, so `s` is real and **`r = s² = +1/16`**.
- **The value.**
  - With `θ⁸ = (0, c, c/16)` on the orbits `(10, 6, 120)`, and `θ⁸` constant on orbits (§11.16):
    `J/f₄² = 1 − 16·(6 + 120/16²)/(6 + 120/16)² = 35/81`. This is now proved, by hand with exact script
    parts; it is not in Lean.
  - Exact absolute values in the basis of §11.16:
    - `|f₄(Z)| = (27/32)·(4/3)⁴E₄(i)⁴ = (8/3)E₄(i)⁴`, against `f₄(i·I₄) = E₄(i)⁴` at the product point;
    - `|J(Z)| = (2240/729)E₄(i)⁸`.
- **Links of ours to classical results.**
  - Step 1 turns theta constants of a Gaussian polarization back into theta series of the lattice `Γ`
    itself. Vanishing thetanulls become signed lattice sums that cancel. For `E₈` this re-derives
    Beauville's count of 10 by a different route: the characteristics with `A = −24`.
  - The three numbers `11/16`, `11` and `−4` are `E₄` at the CM points `2i`, `i/2` and `(1+i)/2`. So
    the Schottky value at Varley's fourfold comes down to `j(2i) = 66³` together with the counts of
    `E₈` mod 2.
- **Open.**
  - The sign of `c` itself in the basis of §11.16 (numerically `θ⁸ > 0` there, so `f₄ = (8/3)E₄(i)⁴`
    and `J = (2240/729)E₄(i)⁸`). This needs the phase of one theta constant, not only ratios.
  - The same computation for the Eisenstein `E₈` (`T`-values at `ρ`-type points), and for the
    `E₈ ⊕ ℤ⁴` frames in genus six. At `ρ`, see §11.18: the Eisenstein `E₈` is not principal; the
    computation is done there for the Coxeter–Todd sixfold.

### 11.18 Frames at `ρ`: the Eisenstein `E₈` and the Coxeter–Todd sixfold (3 Dec 2026)
Lean: `TauTrack/Hub/HexFrames.lean` (builds in 2.6 s, standard axioms only). Asserted:
`scripts/numerics/frames_eisenstein.py` (about 70 s; floats printed, never asserted). The author asked for
"Eisenstein `E₈` at `ρ`". The answer has a correction in it: the Eisenstein `E₈` is not a principal
frame at `ρ`. The first unrealised frame at `ρ` is the Coxeter–Todd lattice, in genus six.
- **Frames at `ρ`.**
  - At `ρ`, the base point `ρ·1` has real Gram matrix `S = G₀/√3`, with `G₀ = (2 −1; −1 2)`. The
    integral object is therefore `G = √3·S`.
  - A *hexagonal frame* is an integral symmetric `G` with `G J G = 3J` and `G ≡ J (mod 2)`. Then
    `W = (JG − 1)/2` is integral, symplectic and an isometry of `G`, with `W² + W + 1 = 0`.
    - So `(ℤ^{2g}, G, W)` is a unimodular Hermitian `ℤ[ω]`-lattice: `G = Tr h` and `J = Tr(h/√−3)`.
    - Equivalently, it is a principal polarization on `E_ρ^g`.
  - The realised frames are the `Sp(2g, ℤ)`-orbit `M G₀ Mᵀ`, i.e. the standard lattice `ℤ[ω]^g`.
  - The period point is `Z = G₁₂G₂₂⁻¹ + i√3·G₂₂⁻¹ ∈ M_g(ℚ(√−3))`. At `i` it was in `M_g(ℚ(i))`.
  - In Lean: `IsHexFrame`, `hexRealFrames`, `IsHexFrame.conj` (the orbit consists of frames), and
    `exists_norm_two_of_mem_hexRealFrames`. The last says a realised frame has a vector of norm `2`:
    `x = J M J e` gives `xᵀGx = G₀(e, e) = 2`. That vector is an elliptic factor `E_ρ`.
- **Correction: the Eisenstein `E₈` is not principal at `ρ`.**
  - STRUCTURES 1.34 predicted that the first exception at `ρ` would again be `E₈` in genus four. That
    was wrong.
  - A hexagonal frame has `(det G)² = 3^{2g}`. A unimodular Gram matrix is never one: from `HG = 1`,
    `J = 3·HJH`, but `J` has an entry `−1`. So no basis of `E₈` is a frame at `ρ`. In Lean:
    `not_isHexFrame_of_mul_eq_one` and `e8_not_isHexFrame`.
  - What `E₈` does carry is the following. Take `W` to be the product of the Coxeter elements of four
    orthogonal `A₂`'s, written on the simple roots (`e8Eis`). Then `W² + W + 1 = 0` and `WᵀCW = C`.
  - The Riemann form `C(2W + 1) = C·θ` then has elementary divisors `(1, 1, 3, 3)` (`e8EisForm_normal`,
    by an explicit unimodular basis). **The Eisenstein `E₈` is a `(1, 1, 3, 3)`-polarized `E_ρ⁴`.**
  - Its automorphism group `Aut(E₈, ω)` has order 155520. This is the Shephard–Todd group `G₃₂`.
  - Its principal neighbours are standard.
    - `E₈/θE₈ = 𝔽₃⁴` has 80 nonzero classes, and each holds exactly 3 roots: `r`, `ωr` and `ω²r`.
    - So each of the 40 principal `ℤ[ω]`-overlattices `E₈ + θ⁻¹U` (`U` a Lagrangian plane) contains a
      vector `θ⁻¹r` of norm 1.
    - It therefore splits off a `ℤ[ω]` and is `ℤ[ω]⁴`.
- **No exception before genus six.**
  - A unimodular Hermitian `ℤ[ω]`-lattice with no vector of norm 1 has a trace form of determinant
    `3^g` and minimum `≥ 4`. That needs `γ_{2g} ≥ 4/√3`.
  - Hermite's constants are smaller for `2g ≤ 8`: `γ^{2g} = 4/3, 4, 64/3, 256` against `(16/3)^g`.
  - So every frame at `ρ` is realised for `g ≤ 4`, by an elementary argument.
  - For `g = 5` we rely on Feit's classification (*Some lattices over `ℚ(√−3)`*, J. Algebra 52, 1978):
    all unimodular Hermitian `ℤ[ω]`-lattices of rank `≤ 5` are standard.
- **The Coxeter–Todd frame (genus six).**
  - The lattice: `K₁₂ = {y ∈ ℤ[ω]⁶ : all y_i congruent mod θ, Σ y_i ≡ 0 (mod 3)}` with `h = h_std/3`.
    It has determinant `3⁶`, `E`-determinant 1, and 756 minimal vectors of norm 4.
  - The frame `k12Frame` comes from a symplectic basis made of minimal vectors. Its diagonal is all
    `4`, and `3G = BᵀG₀B` for the coordinate matrix `B`.
  - **It is not realised** (`k12Frame_not_mem_hexRealFrames`). A vector of norm `2` would have
    `Σ |y_i|² = 3`, and both shapes are excluded:
    - if `θ ∤ y_i`, every `|y_i|² ≡ 1 (mod 3)` and the sum is `≥ 6`;
    - if `θ ∣ y_i`, a single `|y_i|² = 3` is forbidden by `Σ y_i ≡ 0 (mod 3)`.

    In Lean this is `eisNorm_sum_ne_three`, using `N(a + bω) ≡ (a + b)² (mod 3)`, together with the
    identity `3·xᵀGx = 2·Σ N(y_i)` (`three_mul_k12Frame_norm`).
  - `U(K₁₂) = Aut(G, J)` has order 39191040. This is Mitchell's group `G₃₄ = 6·PSU₄(3)·2` (Mitchell
    1914; Conway–Sloane 1983). `Aut(G)` has order 78382080. Every generator, and `ω`, fixes `Z` exactly.
  - Classical: this principally polarized sixfold is Grushevsky's **Coxeter–Todd abelian sixfold**
    (arXiv:2611.02013, 1 Nov 2026), written there as `E_ρ⁶/(ℤ/3)⁶`.
    - He proves it is indecomposable and not a Jacobian (`Sing Θ` is 252 ordinary double points in
      `A[3]`).
    - He proves that **no even theta constant vanishes**.
    - He uses it against the strong `Γ₀₀` conjecture and the big Schottky conjecture.
  - So the "Jacobian test" at `ρ` has been done, by him.
  - Our frame is the same lattice, Feit's `U₆`, with a symplectic basis, and the same is true of the
    non-realisation.
  - At `i` the analogue was Varley's fourfold, which has ten vanishing thetanulls. At `ρ` none vanish.
- **Theta constants at the Coxeter–Todd point (ours; we did not find these in the parts of
  arXiv:2611.02013 we could read).**
  - The orbits of `U(K₁₂)` on the 2080 even characteristics have sizes 1, 378 and 1701. `ω` fixes only
    the zero characteristic. In this basis the zero characteristic is `h mod 2`, since every
    `G_ii ≡ 0 (mod 4)`.
  - Numerically, `|θ|² = (1, 1/3, 1/9)·|θ₀|²` on these orbits, to 15 digits, with no zeros. This
    agrees with Grushevsky's theorem.
  - Step 1 of §11.17 carries over with `S = G/√3`. `|θ_m|²` is the theta series of `K₁₂` at the
    self-dual point `τ* = i/(2√3)`, signed by `q_m`.
  - The classes are `K₁₂/2K₁₂ = 1 + 378 + 2016 + 1701`: norms 0, 4, 6, 8, with 1, 2, 2, 12 vectors of
    least norm. The signed counts `(n₄, n₆, n₈)` are:
    - `(378, −2016, 1701)` on the orbit of 1;
    - `(58, 32, −27)` on the orbit of 378;
    - `(−6, 32, 37)` on the orbit of 1701.
  - `K₁₂` is 3-modular (`K₁₂* = θ⁻¹K₁₂`). So Poisson summation at `τ*` makes the coset vector
    `(T₀, T₄, T₆, T₈)` a Hadamard eigenvector with eigenvalue 64: `T₀ = 6T₄ + 32T₆ + 27T₈`. This is
    the same relation as the vanishing of the odd thetanulls.
  - The vector `(711, 39, 9, 7)` satisfies it and gives `|θ|² ∝ 9216 : 3072 : 1024 = 1 : 1/3 : 1/9`.
    The numerically extracted `T/T₀` agree with it to 8 digits.
  - The modular input is `Θ_{K₁₂} = a⁶ − (4/3)a³c³ + (4/3)c⁶` (Borwein's cubic `a`, `c`; Sturm bound 2;
    checked to `q⁹`).
    - `a` vanishes at the elliptic point `τ₀ = τ* + 1/2 = (3 + √−3)/6` of `Γ₀(3)`.
    - `Θ(τ*)/Θ(4τ*) = 64` (self-duality).
    - `Θ(τ₀)/Θ(4τ*) = 1024/79`, to 40 digits.
- **Genus eight.**
  - `E₈ ⊗ ℤ[ω]` gives the frame `G = (2C −1; −1 2C⁻¹)`. It has no vector of norm 2, and its 720
    vectors of norm 4 are root ⊗ unit.
  - `h(u + vω) = ½(|u|² + |v|² + |u − v|²)`, so its minimum is 2. This is "`E₈` at `ρ`" in the tensor
    sense: `E_ρ ⊗ E₈`.
- **Links of ours to classical results.**
  - The frame language identifies Varley's fourfold (at `i`) and Grushevsky's Coxeter–Todd sixfold
    (at `ρ`) as the first unrealised frames. In both cases non-realisation is one congruence argument
    on a single vector.
  - The Poisson step turns Grushevsky's "no even thetanull vanishes" into signed class sums of
    `K₁₂/2K₁₂`. The magnitudes come out as powers of 3, `3^{−h(d)/2}`, where `h(d) = 0, 2, 4` is the
    least norm in the class `d` attached to the characteristic.
- **Open.**
  - ~~A proof of `1 : 1/3 : 1/9`.~~ Proved, in Lean, in §11.19 (4 Dec 2026). The route there is the
    prime `2` (the hexacode), not the isogeny of degree `3⁶` guessed here, and it needs one CM value,
    not two.
  - The phases of the theta constants, and the second-order theta constants (Grushevsky's `T_g`).
  - In Lean: the period map, the group `G₃₄`, and `E₈ ⊗ ℤ[ω]` (positivity of `E₈` needed).

### 11.19 Proof of `1 : 1/3 : 1/9` at the Coxeter–Todd point (4 Dec 2026)
Lean: `TauTrack/Hub/K12Theta.lean` (the frame sums), `TauTrack/Hub/ThetaPoisson.lean` (the Poisson
identity in genus `g`) and `TauTrack/Hub/K12ThetaConst.lean` (the theta constants), all with standard
axioms. Script: `scripts/numerics/frames_eisenstein.py` (g).

- **Statement.** For an even characteristic `m = (m′, m″)` of the Coxeter–Todd frame `G = k12Frame` put
  `F_m = Σ_{λ ∈ ℤ¹²} (−1)^{λ′·λ″ + m′·λ″ + m″·λ′} e^{−π G[λ]/(2√3)}` (`frameCharSum`). By step 1 of
  §11.17 with `S = G/√3`, `|θ[m](Z)|² = (2⁶ det Y)^{−1/2} F_m`. Lean proves (`k12_theta_ratios`)
  - `3F_{m₄} = F₀` and `9F_{m₈} = F₀` for `m₄ = e″₆` (`k12Char4`, orbit of 378) and
    `m₈ = (1,1,1,0,0,0 | 1,0,1,1,0,0)` (`k12Char8`, orbit of 1701);
  - `F₀ = (16/3)·A⁶ ≠ 0`, with `A = Σ_{x ∈ ℤ[ω]} e^{−2π|x|²/√3} ≥ 1`.

  Step 6 (Lean, `k12_thetaNull_ratios`) turns these into the theta constants themselves:
  `3|θ[m₄](Z)|² = |θ[0](Z)|²`, `9|θ[m₈](Z)|² = |θ[0](Z)|²`, `θ[0](Z) ≠ 0`. So `|θ|² = 1 : 1/3 : 1/9`
  on the three orbits, given the orbit decomposition, which is in the script and not in Lean.
- **Step 1: hexacode coordinates (Construction A at 2).**
  - `K₁₂ ≅ {x ∈ ℤ[ω]⁶ : x mod 2 ∈ H₆}` with norm `Σ|x_i|²`, where `H₆ ⊂ 𝔽₄⁶` is Conway's hexacode
    (weights `1 + 45y⁴ + 18y⁶`).
  - An explicit `P : ℤ¹² → ℤ[ω]⁶` with `PᵀMP = 2G` (`M` = the doubled norm form) and `R = 2P⁻¹`
    integral; `P ≡ Gen·T` and `R·Gen ≡ 0 (mod 2)`. These give the bijection of `ℤ¹²` with the
    Construction-A set (`hexMap_injective`, `exists_hexMap_eq`). Found by `qfisom`, certified by
    `decide`.
- **Step 2: the sign is a product over coordinates.** At `τ₀ = 1/2 + i/(2√3)`,
  `e^{πiτ₀Q} = i^Q·e^{−πQ/(2√3)}` with `Q = Σ|x_i|² = G[λ]` even. A parity certificate `D` (with
  `(G − 2J′) + (G − 2J′)ᵀ = 4D + 4Dᵀ`) and a vector `v_m` with `Pᵀu_S − Swapᵀm = 2v_m` give
  `Q/2 ≡ charExp_m(λ) + Σ_{i ∈ S} b_i (mod 2)`, where `x_i = a_i + b_iω` and `S = ∅, {1}, {1, 2}`
  for `m = 0, m₄, m₈`. So
  `(−1)^{charExp} e^{−πQ/(2√3)} = ∏_i ε_i(x_i) e^{πiτ₀|x_i|²}`, `ε_i = (−1)^{b_i}` on `S` and `1` off it.
- **Step 3: factor over the code.** Summing over `x ≡ c (mod 2)` coordinate by coordinate,
  `F_m = Σ_{c ∈ H₆} ∏_i ψ_{S,i}(c_i)`, with `ψ(0) = A` and `ψ(c) = ±B` on the three nonzero classes;
  `ω` permutes those classes and preserves the norm, so all three sums are equal (`cosetSum_rotF4`).
  The signed weight enumerators come out as
  - `F₀ = A⁶ + 45A²B⁴ + 18B⁶`;
  - `F_{m₄} = A⁶ + 5A²B⁴ − 6B⁶`;
  - `F_{m₈} = A⁶ − 3A²B⁴ + 2B⁶`.
- **Step 4: one identity in genus one.** `T(τ) = Σ_{x ∈ ℤ[ω]} e^{πiτ|x|²}` is the Borweins' cubic theta
  function, `T(τ) = a(τ/2)`. Then `A = T(4τ₀) = T(2i/√3)` and `A + 3B = T(τ₀)`.
  - Tau Ceti's inversion law for lattice theta series, with the dual of `ℤ[ω]` computed as
    `(2/√−3)·ℤ[ω]` (`dual_eisLattice`), gives the Fricke law
    `T(−1/σ) = covol⁻¹·(−iσ)·T(4σ/3)` (`eisTheta_fricke`).
  - At `σ₁ = i√3/2` it is the fixed-point statement that pins the constant at `2i/√3`. At
    `σ₂ = −3/2 + i√3/2` (so `−1/σ₂ = τ₀` and `4σ₂/3 = 2i/√3 − 2`) it gives
    `T(τ₀) = (1 + √−3)·T(2i/√3)` (`eisTheta_tauZero`).
  - So `3B = √−3·A` and `A² = −3B²` (`cosetA_sq`).
- **Step 5.** With `A² = −3B²` the enumerators are `−144B⁶`, `−48B⁶`, `−16B⁶`: the ratios `1 : 1/3 : 1/9`,
  and `F₀ = −144B⁶ = (16/3)A⁶ ≠ 0` since `A` is real and `≥ 1`.
- **Step 6: Poisson in genus `g`, and the period point.**
  - `ThetaPoisson.thetaNullChar_mul_conj`: for every `Z = X + iY` with `Y` positive definite and every
    `a, b ∈ ℤ^g` (no parity assumption),
    `|θ[a, b](Z)|² = (2^g det Y)^{−1/2} Σ_{λ ∈ ℤ^{2g}} (−1)^{λ′·λ″ + a·λ″ + b·λ′} e^{−(π/2) λᵀS_Zλ}`,
    `S_Z = (Y + XY⁻¹X, −XY⁻¹; −Y⁻¹X, Y⁻¹)`. This is step 1 of §11.17, for all characteristics.
  - Proof: write `Y = RᵀR` (`R = √Y`), `S = R⁻¹`; put `n = w + k`, `n′ = k` in the double sum and sum
    over `k` first. That sum is a Gaussian with a linear phase over the lattice `2Rℤ^g`; Tau Ceti's
    Poisson formula (`SchwartzMap.tsum_eq_tsum_dual_fourier`, dual lattice `Sᵀℤ^g/2`, covolume
    `2^g|det R|`) gives a sum over `d ∈ ℤ^g`, and `λ = (w, d)`.
  - `ThetaPoisson.poissonForm_frame`: if `G = (A, B; Bᵀ, D)`, `Y·(D/c) = 1`, `DX = −Bᵀ` and
    `cY + XᵀDX = A`, then `S_Z = G/c`. For `k12Frame` (`c = √3`): `Y = √3D⁻¹`, `X = −D⁻¹Bᵀ`, with
    `12D⁻¹` integral and `144A = 36(12D⁻¹) + (12D⁻¹Bᵀ)D(12D⁻¹Bᵀ)` by `decide`. `Y` is positive
    definite since `D/2` is the Gram matrix of six vectors of `ℤ⁸` (`k12Root`).
  - The sign of `X` differs from the `X = S₁₂S₂₂⁻¹` of §11.16: Lean's point is `−Z̄` of that one.
    `|θ[m]|²` takes the same values at both.
  - Constant: `|θ[0](Z)|² = (2⁶ det Y)^{−1/2}·(16/3)·A⁶`.
- **What reached a classical result.**
  - Construction A over `ℤ[ω]` at `2` with the hexacode is the classical model of `K₁₂`
    (Conway–Sloane, *SPLAG*, Ch. 7). Theta series of such lattices are weight enumerators in coset
    theta functions; our step 3 is that principle with characteristic signs.
  - The Fricke law of the cubic theta function is the Borweins' (J. M. and P. B. Borwein, *A cubic
    counterpart of Jacobi's identity and the AGM*, 1991). Our proof of it in Lean goes through the dual
    lattice and Tau Ceti's Poisson inversion.
  - The CM value `T(τ₀) = (1 + √−3)·T(2i/√3)` is ours by this route. We did not search the literature
    for it.
  - The frame language links the two: the ratio `A/B = ±√−3` is the prime above `3`, so each step down
    the orbits costs a factor `|√−3|² = 3` in `|θ|²`. This is the `3^{−h(d)/2}` of §11.18 in closed
    form.
- **Not formalised.**
  - ~~The genus-six Poisson identity linking `F_m` to `|θ[m](Z)|²` (§11.17 step 1).~~ In Lean, step 6.
  - The orbit decomposition `1 + 378 + 1701` of the even characteristics. The script asserts that
    `k12Char4` and `k12Char8` lie in the orbits of 378 and 1701.
- **Open.**
  - ~~Lean: the Poisson identity in genus `g`~~ (done, step 6; it serves Varley's fourfold too). Lean:
    the orbits (the group `G₃₄`).
  - The phases of the theta constants.

### 11.20 Over `ℤ[i]`: Varley's magnitudes by codes (4 Dec 2026)
Script: `scripts/numerics/frames_schottky.py` (h). Lean: not yet (plan below).

The author asked for "the same over `ℤ[i]`": the proof of §11.19, run at Varley's fourfold (§11.16–§11.17).
- **The sign step of §11.19 does not transfer.** It needs `G ≡ J (mod 2)`. Then `(−1)^{G[λ]/2}` and
  `(−1)^{charExp_m(λ)}` differ by a linear character, which the code sees one coordinate at a time.
  - The condition is `Sp(2g, ℤ)`-invariant: if `M` is symplectic, `MᵀGM ≡ J` forces `G ≡ J`.
  - Hexagonal frames satisfy it by definition (§11.18). Gaussian frames do not in general:
    `K = J·G` with `K² = −1` gives `G = −J·K`, so `G ≡ J·K (mod 2)`, and for the `E₈` frame `K ≢ 1 (mod 2)`.
- **What replaces it.** An explicit `P` (asserted) with `PᵀP = 2S` and `P·K = i·P` carries
  `(ℤ⁸, S, K)` onto `L = {x ∈ ℤ[i]⁴ : x mod 2 ∈ C}` with norm `|x|²/2`.
  - Here `C` is a `ℤ[i]/2`-code with 16 words; as a binary code it is the extended Hamming code. `R = 2P⁻¹`
    is integral.
  - The symplectic form becomes the imaginary part of the Hermitian form, coordinate by coordinate.
  - Every even characteristic sign factors over the four `ℤ[i]`-coordinates, with eighth roots of unity
    depending on `x_j mod 4`: `4q_m(λ) ≡ c_m + Σ_j f_j(x_j) (mod 8)`. This is asserted for `m = 0` (orbit
    of 120) and for one characteristic in each of the orbits of 10 and 6, at all `4⁸` classes.
  - The `f_j` involve the cross term `Re x_j · Im x_j`. No ±1-valued factorisation exists. No phase
    factorisation is separable in `(Re x_j, Im x_j)`: checked for this `P`, and in a random search over the
    unitary group (order 46080) and over `Aut(E₈)` with real coordinates.
- **Coset sums and enumerators (printed).**
  - `ψ_j(c) = Σ_{y ≡ c (2)} ζ₈^{f_j(y)} e^{−π|y|²/4}` is 0, or an eighth root of unity times `θ₃(i)θ₄(i)`,
    `θ₄(i)²` or `θ₃(i)²`.
  - The signed enumerators are `F = 2θ₃⁴θ₄⁴, 0, 2θ₃⁸` on the orbits of 120, 10, 6. Then `|θ|² = F/2`, since
    `2⁴ det Y = 4`.
- **Reading.** Given the coset sums, `F₆/F₁₂₀ = θ₃(i)⁴/θ₄(i)⁴ = 2`. This is the lemniscatic value: Jacobi's
  `θ₃⁴ = θ₂⁴ + θ₄⁴` together with `θ₂(i) = θ₄(i)` from `τ ↦ −1/τ`.
  - So the step between the two non-vanishing orbits is `|1 + i|² = 2`, the norm of the ramified prime
    above 2. At `ρ` each step was `|√−3|² = 3`, the norm of the ramified prime above 3 (§11.19).
  - In both cases one CM value at the base point (`2i/√3` at `ρ`, `i` at `i`) sets the ratios.
  - The new feature at `i` is the orbit of 10, where the enumerator vanishes: Varley's ten vanishing
    thetanulls.
- **What reached a classical result.**
  - The orbit pattern and `J/f₄² = 35/81` are §11.17, through `E₄` at `2i`, `i/2`, `(1+i)/2`, Riemann's
    relation, and an enumeration standing in for the transitivity of `W(E₈)` on root and frame classes.
  - The code route replaces the `E₄` values and the transitivity by the Hamming code over `ℤ[i]` and the
    lemniscatic constant.
  - Construction A with the Hamming code is classical (Conway–Sloane, *SPLAG*, Ch. 7). The lemniscatic
    values are Jacobi's and Gauss's.
- **Lean plan.**
  1. The model `P`, `R` and the code by `decide`, as in `K12Theta`.
  2. The factorisation as a quadratic identity mod 8 on `ℤ⁸`, by `decide` on matrices.
  3. The coset sums. Rotate each coordinate by `1 + i`, so `u = a + b`, `v = a − b`; the cross term
     `ab = (u² − v²)/4` separates. This leaves one-variable theta sums, which reduce to `θ₃(i)`, `θ₄(i)`
     through Mathlib's `jacobiTheta₂_functional_equation`, integer shifts, and Landen's two-squares
     identities (lattice bijections on `ℤ²`).
  4. Jacobi's quartic at `i`, from the same Landen identities and `θ₂(i) = θ₄(i)`.
  5. Then `ThetaPoisson.poissonForm_frame` with `c = 1` turns the enumerators into theta constants.

  Size: comparable to `K12Theta` or larger.
  - Available since 4 Dec 2026 (REVIEW G2): `Hub/CodeTheta.tsum_code_factor` factors a sum over
    `{x : red ∘ x ∈ C}` for any finite code `C` and any reduction map, with coordinate weights `fᵢ` that may be
    phases. Once step 2 is in place it gives the code sum of step 3 for the `ℤ[i]/2` code; the genus-1
    Hamming case is `E₄_eq_hamming8_enum`.

### 11.21 The Leech lattice: `(1⁶, 3⁶)` at `ρ`, principal at `i` (4 Dec 2026)
Script: `scripts/numerics/frames_leech.py` (about 4 minutes). Lean: not yet.

The author asked for the genus-12 Leech lattice by the route of §11.19, with the Golay code in mind, and pointed
to `Θ_Λ = (65520/691)(σ₁₁ − τ)`-type formulas and Jacobi's thetas.

**At `ρ` the Leech lattice is not a frame.** This corrects STRUCTURES 1.36, which listed it as one.
- A hexagonal frame has `det G = 3^g` (§11.18), and the Leech lattice is unimodular. The obstruction is the one
  that makes the Eisenstein `E₈` of type `(1, 1, 3, 3)`.
- The model (asserted):
  - `N₀ = {x ∈ ℤ[ω]¹² : x mod θ ∈ C₁₂}`, with `C₁₂` the ternary Golay code and norm `(2/3)|x|²`, is the
    Niemeier lattice `A₂¹²`.
  - Its `θ`-neighbour along `w = (−2, −2, 1¹⁰)` is the Leech lattice `Λ`, with `ω` acting without fixed points.
  - `Aut(Λ, ω)` has order `6·|Suz|`.
  - `E(x, y) = B(θx, y)` has elementary divisors `1¹² 3¹²`: a polarization of type `(1⁶, 3⁶)` on `E_ρ¹²`.
  - The 196560 minimal vectors fill 65520 classes of `Λ/θΛ ≅ 𝔽₃¹²`, three to a class (`v, ωv, ω²v`).
- **Principal neighbours.**
  - For a Lagrangian `C` of `(Λ/θΛ, E mod 3)`, `M_C = θΛ + C` is a hexagonal frame: `E/3` is unimodular on it.
  - `M_C ⊂ Λ` has no vector of norm 2, so no `M_C` is realised (§11.18: realised frames have one).
  - The Golay coordinates give one: `C` is the image of `Λ ∩ θℤ[ω]¹²`. It has 1188 vectors of norm 4 and
    `|U| = 169707392870400 = 2¹¹ 3¹⁶ 5² 7 · 11`.
  - Another is `K₁₂ ⊕ K₁₂`. Two Coxeter–Todd lattices glued along an anti-isometry of `K₁₂*/K₁₂ ≅ 𝔽₃⁶` give an
    even unimodular lattice with 196560 minimal vectors and no roots: the Leech lattice.
    - So the Leech torus is the square of the Coxeter–Todd sixfold divided by an `𝔽₃⁶`.
    - On this frame the method of §11.19 only multiplies genus-6 theta constants. The `(odd, odd)` products
      vanish.
  - No `M_C` has minimum 6: no unimodular Hermitian `ℤ[ω]`-lattice of rank 12 has trace minimum 6 (Feit 1978,
    as cited by Nebe, arXiv:1910.06587, §8).
- **The `τ` side at the frame point.**
  - The Borweins' identities `a³ = b³ + c³` and `E₄ = a⁴ + 8ac³` hold, and `b⁹c³ = 27Δ` by the eta quotients
    (asserted to `q³⁰`). So `Θ_Λ = E₄³ − 720Δ = (a⁴ + 8ac³)³ − (80/3)b⁹c³`.
  - At `τ₀ = 1/2 + i/(2√3)`, `a(τ₀) = 0` (§11.19). Hence `Θ_Λ(τ₀) = −720Δ(τ₀) = (80/3)c¹²`, while
    `Θ_{K₁₂}(τ₀) = (4/3)c⁶`.
  - So **`Θ_Λ(τ₀) = 15·Θ_{K₁₂}(τ₀)²`**. Through the glue, `Θ_Λ` is `Θ_{K₁₂}²` plus 728 products of coset
    thetas, and at `τ₀` those add `14·Θ_{K₁₂}²`.

**At `i` the Leech lattice is a frame (Beauville, Example 2).**
- **The model** (asserted):
  - `i = ε_S·π`. Here `π ∈ M₂₄` is a fixed-point-free involution (cycle type `2¹²`) and `S` is a dodecad with
    `π(S)` its complement. The map changes signs along `S`, then permutes by `π`.
  - In the coordinates `z = y_j + i·y_{π(j)}` (`j ∈ S`) it is multiplication by `i`.
  - `K² = −1`, and `E(x, y) = B(Kx, y)` is unimodular, so this is a principal Gaussian frame in genus 12.
  - `U(Λ, i) = Aut(G, E)` has order `2012774400 = 8|G₂(4)|`. `G₂(4)` is the group of the quaternionic Leech
    lattice; the structure of `U` was not checked.
- **Theta constants.**
  - Poisson (§11.19, `c = 1`): `|θ[q](Z)|² = (2¹² det Y)^{−1/2} F(q)`, where `F(q) = Σ_{λ∈Λ} (−1)^{q(λ)} e^{−πN(λ)/2}`
    and `q` runs over the quadratic refinements of `E mod 2`.
  - `G ≢ J (mod 2)` here (§11.20), so the signs are not `(−1)^{N/2}` times a character. They are handled as at
    Varley's fourfold.
    - `Λ` is split into the `2²⁴` cosets of the product lattice `√2(1 + i)ℤ[i]¹²`.
    - On that lattice `q` is linear.
    - Each coset sum is a product of twelve two-variable sums with eighth-root phases.
  - Orbits of `U` on the `2²⁴` refinements (asserted) and `F` (printed, agreement to `10⁻¹⁵`):

    | orbit | parity | `F/F₁` |
    |---|---|---|
    | 262080 = 4·65520 | even | 2 |
    | 1965600 = 30·65520 | even | 1 |
    | 2016 | even | 1 |
    | 4193280 = 64·65520 | even | 1/2 |
    | 1965600 = 30·65520 | even | 0 |
    | 2080 | even | 0 |
    | 8386560 = 128·65520 | odd | 0 |

  - The odd sums vanish, as they must; this checks the phases.
  - **1967680 even thetanulls vanish.** The non-zero steps are `|1 + i|² = 2`, as at Varley's fourfold
    (`2 : 1 : 0`, §11.20).
  - The orbits of 2016 and 2080 are the `2¹² = 4096` refinements fixed by `i`. They split as the odd and even
    characteristics of genus 6 do, and carry the values 1 and 0.
  - Normalisation: summing `F` over all refinements keeps only `λ ∈ 2Λ`, so `Σ_q F(q) = 2²⁴ Θ_Λ(2i)`. Hence
    `F₁ = 2²⁴ Θ_Λ(2i)/4588416`, with `4588416 = 2·262080 + 1967616 + 4193280/2`.
- **Jacobi's thetas.**
  - `Θ_Λ = (1/8)(θ₂⁸ + θ₃⁸ + θ₄⁸)³ − (45/16)(θ₂θ₃θ₄)⁸`, at `θ₂(i) = θ₄(i)`, `θ₃(i)⁴ = 2θ₄(i)⁴`, gives
    `Θ_Λ(i) = (63/4)θ₄(i)²⁴ = 1008Δ(i)`.
  - In one line, `Θ_Λ/Δ = j − 720`: `−720` at the frame point of `ρ` (`j = 0`) and `1008` at `i` (`j = 1728`).
    Printed.
  - The `τ`-side numbers of the Leech lattice reappear in the orbits: 65520 counts the classes of minimal
    vectors mod `θ` at `ρ`, and divides every orbit at `i` that is not fixed by `i`.
- **What reached a classical result.**
  - The complex Leech lattice from the ternary Golay code and `6·Suz` are classical (Conway–Sloane, *SPLAG*;
    Wilson 1983).
  - Beauville's Example 2 is the Gaussian frame.
  - `Θ_Λ = E₄³ − 720Δ`; the Borweins' cubic identities; Jacobi's values at `i`.
  - The gluing `K₁₂ ⊕ K₁₂ ⊂ Λ` is standard discriminant-form theory (Nikulin). We have not searched whether
    this instance is recorded.
  - Ours, by these routes, literature not searched: the identity `Θ_Λ(τ₀) = 15Θ_{K₁₂}(τ₀)²` and the
    theta-constant table at Beauville's point.
- **Lean.**
  - (a) On the `ρ` side, not started:
    - `K₁₂ ⊕ K₁₂` inside Tau Ceti's `leechLattice`, by an explicit certificate;
    - `Θ_Λ(τ₀) = 15Θ_{K₁₂}(τ₀)²`, which needs `E₄(τ₀) = 0` and the Borweins' identities.
  - (b) On the `i` side, two of three steps built; **parked 4 Dec 2026** (the author: no deeper into the
    Leech lattice; §11.22 and an unpublished working note).
    - `Hub/LeechFrame.lean` (built, about 40 s): the frame `G` in a symplectic basis, `y = Rλ` with
      `RᵀR = 8G` in Tau Ceti's Golay coordinates, the sign form `N` (`RᵀNR = 64J`), an involution `T`
      with `TᵀGT = G` that kills every `λ` with `r·λ` odd, the parity facts against
      `TauCeti.BinaryGolay.generator`, the identities for the period point `Y = D⁻¹`, `X = −D⁻¹Bᵀ` (as
      `2D⁻¹` times integer matrices), and the vectors `h`, `u`, `w` at four characteristics. All by `decide +kernel`.
    - `Hub/LeechGolay.lean` (built, about 170 s): the sum over the 4096 Golay words. With
      `θ₃(i)⁴ = 2θ₄(i)⁴` (`Hub/ThetaLanden.lean`), each word contributes `±2^{n/4}θ₄(i)²⁴` or `0`, and
      the four characteristics give `128 : 64 : 32 : 0` (`golayOut_sum`), no word breaking `4 ∣ n`.
      So the `2²⁴` cosets were not needed: the Golay code over `𝔽₂` and one genus-one theta per
      coordinate suffice.
    - Not built: the analytic assembly (the involution step, `λ = M(2ĉ + 4v)/8` with `Σv` even, the
      sign `(−1)^{e(c)/16}` times a product over coordinates, the product of 24 genus-one thetas, and
      Poisson to `|θ|²`). The draft is `tau-track/parked/LeechTheta.lean`; its first part was never
      checked. Target: `|θ|² = 4 : 2 : 1 : 0` at `(0, e₉)`, `(0, e₁₁)`, `(e₄, e₁₀)`, `(0, e₀ + e₉)` (the
      orbits with `F/F₁ = 2, 1, 1/2, 0` above), the value at `(e₄, e₁₀)` being `16θ₄(i)²⁴` over the
      Poisson constant.
    - The certificate literals were generated by session scripts that were not kept; the Lean files
      check themselves.

### 11.22 Quaternions on the frames: Leech versus `E₈` (4 Dec 2026)

PARI checks: `qfauto` and `qfisom` with extra skew forms `G·X`. The scripts are in a session scratchpad and
are not yet in `scripts/numerics/`. They follow the method of `frames_leech.py`. All results are exact
integer-matrix identities. Floats are not used.

- **Leech lattice, with Beauville's `i`.**
  - `qfisom((G, G·i), (G, −G·i))` gives a `j` with `ji = −ij`, `j² = −1`, and `k = ij`. So the Lipschitz
    order `ℤ⟨i, j, k⟩` acts on `Λ`.
  - An automorphism `W` with `W i W⁻¹ = j` and `W j W⁻¹ = k` exists. It does not have order 3.
  - The commutant `C(i, j)` in `Aut(Λ)` has order 24 192 = 2 · 12 096, and 12 096 = `|G₂(2)|`. The
    structure is not identified.
  - `C(i, j)` contains no `c` with `c² = −1`, and 632 involutions.
  - `(−1 + i + j + k)/2` is not integral for `j`, and not for `j·c` with `c` any involution of `C(i, j)`.
  - Open: values of `j` outside this coset. The `Co₀` class of Beauville's `i` against the units of Wilson's
    quaternionic Leech lattice (group `2·G₂(4)`) is not settled.
- **`E₈`.**
  - Hurwitz: `ω = (−1 + i + j + k)/2` is integral for a `j` found by the same method.
  - The commutant `C(i, j)` has order 1920. The group is the Hermitian automorphism group `2^{1+4}_−.Alt₅` of
    `E₈` over the Hurwitz order (Nebe's catalogue, entry E8H; identified 4 Dec 2026). It is not `W(D₅)`, which
    has the same order but a trivial centre, whereas `−1` lies in `C(i, j)`.
  - `C(i, j)` contains 140 elements with `c² = −1`, so `E₈` carries a biquaternion structure
    `ℍ ⊗ ℂ = M₂(ℂ)`.
  - `C(i, j)` contains 10 elements with `c² = +1` other than `±1`, giving split structures.
- **`E₈ ⊕ E₈`, with the quaternions put diagonally.**
  - The commutant has order 7 372 800 = 1920² · 2. Each summand contributes its own commutant, and the
    swap of the summands contributes the factor 2.
  - The swap squares to `+1`. This gives the split-biquaternion algebra `ℍ ⊕ ℍ`.
- **Lean (4 Dec 2026, `Hub/E8Hurwitz.lean`; script `scripts/numerics/e8_hurwitz.py`).** On the simple roots
  (Mathlib's `CartanMatrix.E 8`) with `I = e8Gauss`:
  - `e8Hurwitz : hurwitzOrder →+* M₈(ℤ)` (Tau Ceti's Hurwitz order) lifting `e8Quat : ℍ[ℚ] →ₐ M₈(ℚ)`;
  - `transpose_e8Quat_mul`: `ρ(x)ᵀC = Cρ(x̄)`, so the adjoint is the canonical involution;
  - `e8Quat_similitude`: `ρ(x)ᵀCρ(x) = N(x)C`;
  - `e8HurwitzFrame_mul_inv`: `E₈ = 𝒪e₁ ⊕ 𝒪e₂` for two roots;
  - `e8Biq`: a commuting `c` with `c² = −1`, an isometry (`e8Biq_comm_e8Quat`);
  - `swapBlocks_*`: the swap on `E₈ ⊕ E₈`, an isometry with square `+1` commuting with the diagonal.
  - The counts are asserted by the script, exactly: 144 `J` anticommuting with `I`, 24 of them
    Hurwitz-integral; commutant of order 1920 with 140 square roots of `−1` and 12 of `+1`. Not in Lean.
- **Reading.**
  - `E₈` and `E₈ⁿ` are the untwisted quaternionic objects. The Leech gluing breaks the extra commuting
    structure.
  - The finite `G₂(q)` are the octonion automorphism groups over `𝔽_q`. `2·G₂(4)` comes from
    `ℤ[ω]/2 = 𝔽₄`. That 12 096 comes in the same way from `ℤ[i]/(1+i) = 𝔽₂` is a guess.
  - The author's direction (4 Dec 2026): lean on `E₈`, `E₈ ⊕ E₈` and the Siegel side, not further into the
    Leech lattice.

