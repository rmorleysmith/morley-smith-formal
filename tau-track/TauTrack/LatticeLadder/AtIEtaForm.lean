module

public import TauTrack.LatticeLadder.AtIRungFour

/-!
# The ladder at `i` in a second coordinate system: `Σ α⁴·q^{N(α)} = η(4z)¹⁴/η(8z)⁴`

The lattice points are `α = −m + 2k·i`, `m ≡ 2k − 1 (mod 4)`, of norm `N = m² + 4k² = 4n + 1`
(`gaussFibre`, `rungI` in `LatticeLadder/AtI.lean`). `LatticeLadder/AtIRungsThreeFour.lean` reads the fourth rung in the
coordinates of `(1 + i)ᾱ` (both odd): the second bracket of `Ψ = Σ_k x^{k(2k−1)}` with itself. Here
the same rungs are read in the coordinates `x = −m` (odd), `y = 2k` (even) of `α` itself, 45° away,
where the two theta series are `ψ(x²) = Σ_k x^{2k(2k−1)}` (`psiTwo`) and `φ(x) = Σ_t x^{t²}` (`phi`).

* `gauss_plane`: the plane `2k(2k − 1) + t² = n` is the fibre of norm `4n + 1`, once each.
* `rungI_zero_plane`, `rungI_two_plane`, `rungI_four_plane`: rungs 0, 2, 4 are the brackets of
  `(ψ(x²), φ)` of order 0, 1, 2 (weights `1`, `x² − y²`, `x⁴ − 6x²y² + y⁴`).
* `psiTwo_mul_phi`: `ψ(x²)·φ(x) = Ψ(x)²` (rung 0 in both systems; here from the products).
* `bracketTwo_eq`, `bracketFour_eq`: the second rung is `2P⁶` (`rungI_two`), and the fourth rung
  read in both systems gives one identity between the two brackets.
* `thetaS_pow_four`: **Jacobi's four-square theorem for `φ(−x)`**,
  `φ(−x)⁴ = 1 − 8·S(x) + 48·S(x²) − 64·S(x⁴)`, `S = Σσ(n)xⁿ`: the second rung in the second system,
  with Euler's `θP = −P·S` (`thetaD_pent`).
* `thetaD_sigma_level_four`: **the differential identity of level 4**,
  `θ(S(x) − 4S(x²)) = (S − 5S(x²) + 4S(x⁴))·(1 + 8S(x²) − 32S(x⁴))`, from `bracketFour_eq` alone
  (no use of Ramanujan's identity): with `κ = θ log`, `θ(κ_ψ + κ_φ) = 4·κ_ψ·κ_φ` up to the shift
  by the exponent of `q`.
* `psiBracket_eq`: the second bracket of `Ψ` with itself is `Ψ²·φ(−x)⁸`.
* `rungI_four_eta`: **`Σ α⁴·q^{N(α)} = η(4z)²η(8z)²·φ(−q⁴)⁶ = η(4z)¹⁴/η(8z)⁴`**, at every `N`.
* `rungI_zero`, `rungI_mul`: rung 0 is `q·Ψ(q⁴)²`, and **`F₄·F₀ = F₂²`**.
* `thetaS_pow_eight`: **Jacobi's eight-square theorem for `φ(−x)`** in the form
  `9·φ(−x)⁸ = 2𝓔² + 8·E₄(x²) − E₄(x)` (with `nine_psiBracket_eq`, which uses Ramanujan's identity
  from Mathlib). The classical form `φ(−x)⁸ = 1 + 16Σ(Σ_{d ∣ n}(−1)^d d³)xⁿ` needs in addition
  `5𝓔² = 4E₄(x²) + E₄(x)`, which is not proved here (it is `eisTwo_sq`, `LatticeLadder/EightSquares.lean`).
* `sigma_two_mul`, `rescale_sigmaS`: `σ(2m) = 3σ(m) − 2σ(m/2)`, `S(−x) = −S + 6S(x²) − 4S(x⁴)`.
* `phi_pow_four`: **Jacobi's four-square theorem**, `φ(x)⁴ = 1 + 8·S(x) − 32·S(x⁴)`
  (`r₄(n) = 8·Σ_{d ∣ n, 4 ∤ d} d` on coefficients).
* `eisTwo_eq`, `rungI_three_eta`: `𝓔 = 2φ⁴ − φ(−x)⁴`, so
  `Σ α³·q^{N(α)} = η(4z)²η(8z)²·(2φ(q⁴)⁴ − φ(−q⁴)⁴)`.

The four- and eight-square theorems are Jacobi's (1829); the proof here reads one lattice in two
coordinate systems 45° apart and uses Euler's and Gauss's product identities. Library
record, 28 Nov 2026: octo on the Mathlib database (queries "Jacobi four square theorem: number of
representations … 8 times sum of divisors not divisible by 4" and "sum of eight squares
representation count Jacobi theta power eight Eisenstein series") returned `Nat.sum_four_squares`
(Lagrange, existence) and `sum_eight_sq_mul_sum_eight_sq` (Degen's identity) and no count; a grep of
TauCeti and `TauTrack` for `four_squares`, `sum_four_sq`, `eight_squares`, `jacobi … four/eight`
found no count either.

S56 stage 2 at `i` (the unpublished plan of S56); script `scripts/numerics/s56_rotation_i.py`.
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### The plane of the second system -/

/-- The exponent of the plane of the second system: `2·k(2k − 1) + t²`. -/
def planeQ (p : ℤ × ℤ) : ℤ := ((2 : ℕ) : ℤ) * pen4 p.1 + Lattice.sq p.2

theorem finFib_planeQ : FinFib planeQ :=
  finFib_prod (fun k : ℤ ↦ ((2 : ℕ) : ℤ) * pen4 k) Lattice.sq
    (fun k ↦ mul_nonneg (by norm_num) (pen4_nonneg k)) sq_nonneg'
    (finFib_mul 2 two_ne_zero finFib_pen4) finFib_sq

/-- The plane `2·k(2k − 1) + t² = n` is the fibre of norm `4n + 1`, once each: `x = 4k − 1` runs
over one of each pair `±x` of odd numbers, and the sign of `m = ±x` is fixed by the parity of `t`. -/
theorem gauss_plane (n : ℕ) (H : ℤ → ℤ → ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | planeQ v = (n : ℤ)}, H (8 * pen4 v.1 + 1) v.2 =
      ∑ᶠ v ∈ gaussFibre ((4 * n + 1 : ℕ) : ℤ), H (v.1 ^ 2) v.2 := by
  refine finsum_mem_bij (fun v ↦ (if v.2 % 2 = 0 then 4 * v.1 - 1 else 1 - 4 * v.1, v.2))
    (fun v ↦ (if v.2 % 2 = 0 then (v.1 + 1) / 4 else (1 - v.1) / 4, v.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, t⟩ hv
    simp only [planeQ, gaussFibre, Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    unfold pen4 Lattice.sq at hv
    push_cast
    split_ifs with h
    · exact ⟨by linear_combination 4 * hv, by omega⟩
    · exact ⟨by linear_combination 4 * hv, by omega⟩
  · rintro ⟨m, t⟩ hv
    simp only [planeQ, gaussFibre, Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    obtain ⟨hv, h4⟩ := hv
    push_cast at hv
    unfold pen4 Lattice.sq
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j - 1 := ⟨(m + 1) / 4, by omega⟩
      rw [show (4 * j - 1 + 1) / 4 = j by omega]
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, m = 1 - 4 * j := ⟨(1 - m) / 4, by omega⟩
      rw [show (1 - (1 - 4 * j)) / 4 = j by omega]
      linarith
  · rintro ⟨k, t⟩ _
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
  · rintro ⟨m, t⟩ hv
    simp only [gaussFibre, Set.mem_ofPred_eq] at hv
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
  · rintro ⟨k, t⟩ _
    show H (8 * pen4 k + 1) t = H ((if t % 2 = 0 then 4 * k - 1 else 1 - 4 * k) ^ 2) t
    congr 1
    unfold pen4
    split_ifs <;> ring

/-! ### The brackets of `ψ(x²)` and `φ(x)` -/

/-- `ψ(x²) = Σ_k x^{2k(2k−1)}`. -/
noncomputable def psiTwo : ℤ⟦X⟧ := expand 2 two_ne_zero psiT

theorem psiTwo_eq : psiTwo = ser (fun k : ℤ ↦ ((2 : ℕ) : ℤ) * pen4 k) (fun _ ↦ 1) :=
  expand_ser 2 two_ne_zero pen4 (fun _ ↦ 1) pen4_nonneg

theorem plane_mul (w w' : ℤ → ℤ) :
    ser (fun k : ℤ ↦ ((2 : ℕ) : ℤ) * pen4 k) w * ser Lattice.sq w' =
      ser planeQ (fun p ↦ w p.1 * w' p.2) :=
  ser_mul _ _ _ _ (fun k ↦ mul_nonneg (by norm_num) (pen4_nonneg k)) sq_nonneg'
    (finFib_mul 2 two_ne_zero finFib_pen4) finFib_sq

/-- The first bracket of `(ψ(x²), φ)` for the weight `x² − y²`. -/
noncomputable def bracketTwo : ℤ⟦X⟧ :=
  C 8 * (thetaD psiTwo * phi) + C 2 * (psiTwo * phi) - C 8 * (psiTwo * thetaD phi)

/-- The second bracket of `(ψ(x²), φ)` for the weight `x⁴ − 6x²y² + y⁴`. -/
noncomputable def bracketFour : ℤ⟦X⟧ :=
  C 32 * (thetaD (thetaD psiTwo) * phi) + C 16 * (thetaD psiTwo * phi) + C 2 * (psiTwo * phi) -
    C 192 * (thetaD psiTwo * thetaD phi) - C 48 * (psiTwo * thetaD phi) +
    C 32 * (psiTwo * thetaD (thetaD phi))

theorem bracketZero_plane : psiTwo * phi = ser planeQ (fun _ ↦ 1) := by
  rw [psiTwo_eq, phi, plane_mul]
  exact ser_congr fun _ ↦ by ring

theorem bracketTwo_plane :
    bracketTwo = ser planeQ (fun p ↦ 2 * (8 * pen4 p.1 + 1) - 8 * p.2 ^ 2) := by
  rw [bracketTwo, psiTwo_eq, phi]
  simp only [thetaD_ser, plane_mul]
  ext n
  have key : ∀ w : ℤ × ℤ → ℤ, ∑ᶠ v ∈ {v : ℤ × ℤ | planeQ v = (n : ℤ)}, w v =
      ∑ v ∈ (finFib_planeQ n).toFinset, w v :=
    fun w ↦ finsum_mem_eq_finite_toFinset_sum _ (finFib_planeQ n)
  simp only [map_add, map_sub, coeff_C_mul, coeff_ser, key, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold Lattice.sq
  push_cast
  ring

theorem bracketFour_plane :
    bracketFour = ser planeQ (fun p ↦ 2 * (8 * pen4 p.1 + 1) ^ 2 -
      48 * (8 * pen4 p.1 + 1) * p.2 ^ 2 + 32 * (p.2 ^ 2) ^ 2) := by
  rw [bracketFour, psiTwo_eq, phi]
  simp only [thetaD_ser, plane_mul]
  ext n
  have key : ∀ w : ℤ × ℤ → ℤ, ∑ᶠ v ∈ {v : ℤ × ℤ | planeQ v = (n : ℤ)}, w v =
      ∑ v ∈ (finFib_planeQ n).toFinset, w v :=
    fun w ↦ finsum_mem_eq_finite_toFinset_sum _ (finFib_planeQ n)
  simp only [map_add, map_sub, coeff_C_mul, coeff_ser, key, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold Lattice.sq
  push_cast
  ring

/-! ### The rungs in the second system -/

theorem rungI_zero_plane (n : ℕ) : rungI 0 (4 * n + 1) = 2 * coeff n (psiTwo * phi) := by
  rw [bracketZero_plane, coeff_ser, rungI, gauss_plane n (fun _ _ ↦ 1), mul_finsum_mem]
  refine finsum_mem_congr rfl fun v _ ↦ ?_
  simp only [tr]
  ring

theorem rungI_two_plane (n : ℕ) : rungI 2 (4 * n + 1) = coeff n bracketTwo := by
  rw [bracketTwo_plane, coeff_ser, rungI, gauss_plane n (fun M t ↦ 2 * M - 8 * t ^ 2)]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [gaussFibre, Set.mem_ofPred_eq] at hv
  simp only [tr]
  linear_combination (2 : ℤ) * hv.1

theorem rungI_four_plane (n : ℕ) : rungI 4 (4 * n + 1) = coeff n bracketFour := by
  rw [bracketFour_plane, coeff_ser, rungI,
    gauss_plane n (fun M t ↦ 2 * M ^ 2 - 48 * M * t ^ 2 + 32 * (t ^ 2) ^ 2)]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [gaussFibre, Set.mem_ofPred_eq] at hv
  simp only [tr]
  rw [← hv.1]
  ring

theorem coeff_X_mul_expand_four (g : ℤ⟦X⟧) (n : ℕ) :
    coeff (4 * n + 1) (X * expand 4 (by norm_num) g) = coeff n g := by
  rw [coeff_succ_X_mul, coeff_expand, if_pos (Dvd.intro n rfl),
    Nat.mul_div_cancel_left n (by norm_num)]

/-- The second rung in the second system: the first bracket is `2P⁶`. -/
theorem bracketTwo_eq : bracketTwo = C 2 * P ^ 6 := by
  ext n
  rw [← rungI_two_plane, rungI_two, eta16Series, ← map_pow, coeff_X_mul_expand_four, coeff_C_mul]

/-- The fourth rung in both systems: the second bracket of `(ψ(x²), φ)` is twice the second
bracket of `Ψ` with itself. -/
theorem bracketFour_eq : bracketFour = C 2 * psiBracket := by
  ext n
  rw [← rungI_four_plane, rungI_four_bracket, coeff_X_mul_expand_four, coeff_C_mul]

/-! ### Products and logarithmic derivatives -/

theorem psiT_ne_zero : psiT ≠ 0 := by
  intro h
  have h5 := psiT_mul_pent
  rw [h, zero_mul] at h5
  exact pow_ne_zero 2 (expand_ne_zero_pent 2 two_ne_zero) h5.symm

/-- `ψ(x²)·P(x²) = P(x⁴)²`. -/
theorem psiTwo_mul_pent :
    psiTwo * expand 2 two_ne_zero P = expand 4 (by norm_num) P ^ 2 := by
  have e4 : expand 4 (by norm_num) P = expand 2 two_ne_zero (expand 2 two_ne_zero P) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero P
  have h := congrArg (expand 2 two_ne_zero) psiT_mul_pent
  rw [map_mul, map_pow, ← e4] at h
  exact h

theorem psiTwo_ne_zero : psiTwo ≠ 0 := by
  intro h
  have h5 := psiTwo_mul_pent
  rw [h, zero_mul] at h5
  exact pow_ne_zero 2 (expand_ne_zero_pent 4 (by norm_num)) h5.symm

/-- `φ·P²·P(x⁴)² = P(x²)⁵`. -/
theorem phi_mul_pent :
    phi * P ^ 2 * expand 4 (by norm_num) P ^ 2 = expand 2 two_ne_zero P ^ 5 := by
  have h3 := congrArg (rescale (-1 : ℤ)) pent_sq_eq_thetaS
  rw [map_pow, map_mul, rescale_expand_two, rescale_thetaS] at h3
  have h6 := pent_neg_mul
  refine mul_left_cancel₀ (expand_ne_zero_pent 2 two_ne_zero) ?_
  linear_combination (-(P ^ 2 * expand 4 (by norm_num) P ^ 2)) * h3 +
    (rescale (-1 : ℤ) P * P * expand 4 (by norm_num) P + expand 2 two_ne_zero P ^ 3) * h6

/-- **Rung 0 in both systems**: `ψ(x²)·φ(x) = Ψ(x)²`. -/
theorem psiTwo_mul_phi : psiTwo * phi = psiT ^ 2 := by
  have h5 := psiT_mul_pent
  have h5' := psiTwo_mul_pent
  have hphi := phi_mul_pent
  have hne : expand 2 two_ne_zero P * P ^ 2 * expand 4 (by norm_num) P ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (expand_ne_zero_pent 2 two_ne_zero)
      (pow_ne_zero 2 pentagonalSeries_ne_zero)) (pow_ne_zero 2 (expand_ne_zero_pent 4 (by norm_num)))
  refine mul_right_cancel₀ hne ?_
  linear_combination (phi * P ^ 2 * expand 4 (by norm_num) P ^ 2) * h5' +
    (expand 4 (by norm_num) P ^ 2) * hphi -
    (expand 2 two_ne_zero P * expand 4 (by norm_num) P ^ 2 *
      (psiT * P + expand 2 two_ne_zero P ^ 2)) * h5

theorem phi_ne_zero : phi ≠ 0 := by
  intro h
  have h5 := psiTwo_mul_phi
  rw [h, mul_zero] at h5
  exact pow_ne_zero 2 psiT_ne_zero h5.symm

/-- `Ψ²·φ(−x)⁴ = P⁶`. -/
theorem psiT_sq_mul_thetaS : psiT ^ 2 * thetaS ^ 4 = P ^ 6 := by
  have h5 := psiT_mul_pent
  have hG := pent_sq_eq_thetaS
  refine mul_right_cancel₀ (pow_ne_zero 2 pentagonalSeries_ne_zero) ?_
  linear_combination (thetaS ^ 4 * (psiT * P + expand 2 two_ne_zero P ^ 2)) * h5 -
    ((P ^ 2 + expand 2 two_ne_zero P * thetaS) *
      (P ^ 4 + expand 2 two_ne_zero P ^ 2 * thetaS ^ 2)) * hG

/-- `Ψ²·φ(−x)² = P²·P(x²)²`. -/
theorem psiT_sq_mul_thetaS_sq :
    psiT ^ 2 * thetaS ^ 2 = P ^ 2 * expand 2 two_ne_zero P ^ 2 := by
  have h5 := psiT_mul_pent
  have hG := pent_sq_eq_thetaS
  refine mul_right_cancel₀ (pow_ne_zero 2 pentagonalSeries_ne_zero) ?_
  linear_combination (thetaS ^ 2 * (psiT * P + expand 2 two_ne_zero P ^ 2)) * h5 -
    (expand 2 two_ne_zero P ^ 2 * (P ^ 2 + expand 2 two_ne_zero P * thetaS)) * hG

/-- `θψ(x²) = ψ(x²)·(2S(x²) − 8S(x⁴))`. -/
theorem thetaD_psiTwo :
    thetaD psiTwo = psiTwo * (C 2 * expand 2 two_ne_zero sigmaS -
      C 8 * expand 4 (by norm_num) sigmaS) := by
  have s4 : expand 4 (by norm_num) sigmaS = expand 2 two_ne_zero (expand 2 two_ne_zero sigmaS) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero sigmaS
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
  rw [psiTwo, thetaD_expand, thetaD_psiT, s4, c4, c8]
  simp only [Nat.cast_ofNat, map_mul, map_sub, map_ofNat]
  ring

/-- `θφ = φ·(2S − 10S(x²) + 8S(x⁴))`. -/
theorem thetaD_phi :
    thetaD phi = phi * (C 2 * sigmaS - C 10 * expand 2 two_ne_zero sigmaS +
      C 8 * expand 4 (by norm_num) sigmaS) := by
  have hd := congrArg thetaD psiTwo_mul_phi
  rw [pow_two, thetaD_mul, thetaD_mul] at hd
  have hF := thetaD_psiTwo
  have hΨ := thetaD_psiT
  have hFB := psiTwo_mul_phi
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
  have c10 : (C 10 : ℤ⟦X⟧) = 10 := by simp
  rw [c2, c8] at hF
  rw [c4] at hΨ
  rw [c2, c8, c10]
  refine mul_left_cancel₀ psiTwo_ne_zero ?_
  linear_combination hd - phi * hF + (2 * psiT) * hΨ -
    (2 * (sigmaS - 4 * expand 2 two_ne_zero sigmaS)) * hFB

theorem thetaD_thetaD_psiT :
    thetaD (thetaD psiT) = thetaD psiT * (sigmaS - C 4 * expand 2 two_ne_zero sigmaS) +
      psiT * (thetaD sigmaS - C 8 * expand 2 two_ne_zero (thetaD sigmaS)) := by
  conv_lhs => rw [thetaD_psiT]
  rw [thetaD_mul, thetaD_sub, thetaD_const_mul, thetaD_expand]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

theorem thetaD_thetaD_psiTwo :
    thetaD (thetaD psiTwo) = thetaD psiTwo * (C 2 * expand 2 two_ne_zero sigmaS -
        C 8 * expand 4 (by norm_num) sigmaS) +
      psiTwo * (C 4 * expand 2 two_ne_zero (thetaD sigmaS) -
        C 32 * expand 4 (by norm_num) (thetaD sigmaS)) := by
  conv_lhs => rw [thetaD_psiTwo]
  rw [thetaD_mul, thetaD_sub, thetaD_const_mul, thetaD_const_mul, thetaD_expand, thetaD_expand]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

theorem thetaD_thetaD_phi :
    thetaD (thetaD phi) = thetaD phi * (C 2 * sigmaS - C 10 * expand 2 two_ne_zero sigmaS +
        C 8 * expand 4 (by norm_num) sigmaS) +
      phi * (C 2 * thetaD sigmaS - C 20 * expand 2 two_ne_zero (thetaD sigmaS) +
        C 32 * expand 4 (by norm_num) (thetaD sigmaS)) := by
  conv_lhs => rw [thetaD_phi]
  rw [thetaD_mul, thetaD_add, thetaD_sub, thetaD_const_mul, thetaD_const_mul, thetaD_const_mul,
    thetaD_expand, thetaD_expand]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

theorem C_ne_zero' {c : ℤ} (hc : c ≠ 0) : (C c : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  rw [constantCoeff_C, map_zero] at h'
  exact hc h'

/-! ### Four squares, the differential identity, eight squares -/

/-- **Jacobi's four-square theorem, for `φ(−x)`**:
`φ(−x)⁴ = 1 − 8·S(x) + 48·S(x²) − 64·S(x⁴)`, `S = Σ σ(n)xⁿ`. It is the second rung read in the
second system (`bracketTwo_eq`) with Euler's formula. -/
theorem thetaS_pow_four :
    thetaS ^ 4 = 1 - C 8 * sigmaS + C 48 * expand 2 two_ne_zero sigmaS -
      C 64 * expand 4 (by norm_num) sigmaS := by
  have e2 := bracketTwo_eq
  rw [bracketTwo, thetaD_psiTwo, thetaD_phi] at e2
  have hFB := psiTwo_mul_phi
  have hT := psiT_sq_mul_thetaS
  refine mul_left_cancel₀ (mul_ne_zero (C_ne_zero' (by norm_num : (2 : ℤ) ≠ 0))
    (pow_ne_zero 2 psiT_ne_zero)) ?_
  simp only [map_ofNat] at e2 ⊢
  linear_combination 2 * hT - e2 +
    (2 * (1 - 8 * sigmaS + 48 * expand 2 two_ne_zero sigmaS -
      64 * expand 4 (by norm_num) sigmaS)) * hFB

/-- **The differential identity of level 4**, from the fourth rung read in both systems
(`bracketFour_eq`): `θ(S(x) − 4·S(x²)) = (S − 5·S(x²) + 4·S(x⁴))·(1 + 8·S(x²) − 32·S(x⁴))`.
With `s = θ log(xΨ⁸)`, `u = θ log(xψ(x²)⁸)`, `v = θ log(φ⁸)` it reads `θs = u·v`, `s = u + v`. -/
theorem thetaD_sigma_level_four :
    thetaD sigmaS - C 8 * expand 2 two_ne_zero (thetaD sigmaS) =
      (sigmaS - C 5 * expand 2 two_ne_zero sigmaS + C 4 * expand 4 (by norm_num) sigmaS) *
        (1 + C 8 * expand 2 two_ne_zero sigmaS - C 32 * expand 4 (by norm_num) sigmaS) := by
  have e4 := bracketFour_eq
  rw [bracketFour, psiBracket, thetaD_thetaD_psiTwo, thetaD_psiTwo, thetaD_thetaD_phi,
    thetaD_phi, thetaD_thetaD_psiT, thetaD_psiT] at e4
  have hFB := psiTwo_mul_phi
  refine mul_left_cancel₀ (mul_ne_zero (C_ne_zero' (by norm_num : (128 : ℤ) ≠ 0))
    (pow_ne_zero 2 psiT_ne_zero)) ?_
  simp only [map_ofNat] at e4 ⊢
  set S2 := expand 2 two_ne_zero sigmaS
  set S4 := expand 4 (by norm_num) sigmaS
  set dS := thetaD sigmaS
  set d2 := expand 2 two_ne_zero dS
  set d4 := expand 4 (by norm_num) dS
  linear_combination e4 -
    (32 * ((2 * S2 - 8 * S4) ^ 2 + (4 * d2 - 32 * d4)) + 16 * (2 * S2 - 8 * S4) + 2 -
      192 * (2 * S2 - 8 * S4) * (2 * sigmaS - 10 * S2 + 8 * S4) -
      48 * (2 * sigmaS - 10 * S2 + 8 * S4) +
      32 * ((2 * sigmaS - 10 * S2 + 8 * S4) ^ 2 + (2 * dS - 20 * d2 + 32 * d4))) * hFB

/-- The second bracket of `Ψ` with itself is `Ψ²·φ(−x)⁸`. -/
theorem psiBracket_eq : psiBracket = psiT ^ 2 * thetaS ^ 8 := by
  have ode := thetaD_sigma_level_four
  have hJ := thetaS_pow_four
  rw [psiBracket, thetaD_thetaD_psiT, thetaD_psiT]
  simp only [map_ofNat] at ode hJ ⊢
  linear_combination (-32 * psiT ^ 2) * ode -
    (psiT ^ 2 * (thetaS ^ 4 + (1 - 8 * sigmaS + 48 * expand 2 two_ne_zero sigmaS -
      64 * expand 4 (by norm_num) sigmaS))) * hJ

/-- **Jacobi's eight-square theorem, for `φ(−x)`, in the form
`9·φ(−x)⁸ = 2𝓔² + 8·E₄(x²) − E₄(x)`**, `𝓔 = 1 + 24Σ(σ(n) − 2σ(n/2))xⁿ`, `E₄ = 1 + 240Σσ₃(n)xⁿ`. -/
theorem thetaS_pow_eight :
    C 9 * thetaS ^ 8 = C 2 * eisTwo ^ 2 + C 8 * expand 2 two_ne_zero eisFour - eisFour := by
  have h := nine_psiBracket_eq
  rw [psiBracket_eq] at h
  refine mul_left_cancel₀ (pow_ne_zero 2 psiT_ne_zero) ?_
  linear_combination h

/-! ### The fourth rung as an eta quotient -/

/-- **The fourth rung at `i`**: `Σ α⁴·q^{N(α)} = η(4z)²η(8z)²·φ(−q⁴)⁶ = η(4z)¹⁴/η(8z)⁴`, at every
`N`. -/
theorem rungI_four_eta (N : ℕ) :
    rungI 4 N = 2 * coeff N (eta32Series * (expand 4 (by norm_num) thetaS) ^ 6) := by
  have e8 : expand 4 (by norm_num) (expand 2 two_ne_zero P) = expand 8 (by norm_num) P :=
    (expand_mul 4 (by norm_num) 2 two_ne_zero P).symm
  have h : psiBracket = P ^ 2 * expand 2 two_ne_zero P ^ 2 * thetaS ^ 6 := by
    rw [psiBracket_eq]
    linear_combination thetaS ^ 6 * psiT_sq_mul_thetaS_sq
  have hs : X * expand 4 (by norm_num) psiBracket =
      eta32Series * (expand 4 (by norm_num) thetaS) ^ 6 := by
    rw [h, eta32Series]
    simp only [map_mul, map_pow, e8]
    ring
  rw [rungI_four_bracket, hs]

/-! ### Rung 0 and the product of rungs -/

theorem coeff_X_mul_expand_four_of_ne (g : ℤ⟦X⟧) {N : ℕ} (hN : N % 4 ≠ 1) :
    coeff N (X * expand 4 (by norm_num) g) = 0 := by
  rcases N with _ | M
  · simp
  · rw [coeff_succ_X_mul, coeff_expand, if_neg (by omega)]

/-- **Rung 0 at `i`**: the number of lattice points of norm `N` is `[q^N] q·Ψ(q⁴)²`
(`rungI 0 N` is twice the number). -/
theorem rungI_zero (N : ℕ) :
    rungI 0 N = 2 * coeff N (X * expand 4 (by norm_num) (psiT ^ 2)) := by
  by_cases hN : N % 4 = 1
  · obtain ⟨n, rfl⟩ : ∃ n, N = 4 * n + 1 := ⟨N / 4, by omega⟩
    rw [rungI_zero_plane, coeff_X_mul_expand_four, psiTwo_mul_phi]
  · rw [rungI_of_mod_four 0 hN, coeff_X_mul_expand_four_of_ne _ hN, mul_zero]

/-- **`F₄·F₀ = F₂²`**: with `R_k = Σ_N rungI k N·q^N = 2·F_k`, the fourth rung times the zeroth is
the square of the second. -/
theorem rungI_mul :
    (mk fun N ↦ rungI 4 N : ℤ⟦X⟧) * (mk fun N ↦ rungI 0 N) = (mk fun N ↦ rungI 2 N) ^ 2 := by
  have h4 : (mk fun N ↦ rungI 4 N : ℤ⟦X⟧) = C 2 * (X * expand 4 (by norm_num) psiBracket) := by
    ext N; rw [coeff_mk, coeff_C_mul, rungI_four_bracket]
  have h0 : (mk fun N ↦ rungI 0 N : ℤ⟦X⟧) = C 2 * (X * expand 4 (by norm_num) (psiT ^ 2)) := by
    ext N; rw [coeff_mk, coeff_C_mul, rungI_zero]
  have h2 : (mk fun N ↦ rungI 2 N : ℤ⟦X⟧) = C 2 * eta16Series := by
    ext N; rw [coeff_mk, coeff_C_mul, rungI_two]
  have hT := congrArg (expand 4 (by norm_num)) psiT_sq_mul_thetaS
  rw [h4, h0, h2, psiBracket_eq, eta16Series]
  simp only [map_mul, map_pow, map_ofNat] at hT ⊢
  set a := expand 4 (by norm_num) psiT
  set b := expand 4 (by norm_num) thetaS
  set c := expand 4 (by norm_num) P
  linear_combination (4 * X ^ 2 * (a ^ 2 * b ^ 4 + c ^ 6)) * hT

/-! ### `σ(2m) = 3σ(m) − 2σ(m/2)`, four squares for `φ(x)`, and the third rung -/

theorem sum_even_divisors (K : ℕ) (hK : K ≠ 0) :
    (∑ d ∈ (2 * K).divisors.filter (fun d ↦ d % 2 = 0), (d : ℤ)) =
      2 * ∑ e ∈ K.divisors, (e : ℤ) := by
  rw [mul_sum]
  refine sum_nbij' (fun d ↦ d / 2) (fun e ↦ 2 * e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (by norm_num)).mp hd.1.1, hK⟩
  · intro e he
    have he' := Nat.mem_divisors.mp he
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left 2 he'.1, by omega⟩, by omega⟩
  · intro d hd
    simp only [mem_filter] at hd
    show 2 * (d / 2) = d
    omega
  · intro e _
    show 2 * e / 2 = e
    omega
  · intro d hd
    simp only [mem_filter] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast
    ring

theorem sum_odd_divisors (K : ℕ) (hK : K ≠ 0) :
    (∑ d ∈ (2 * K).divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ)) =
      ∑ d ∈ K.divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ) := by
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h, _⟩, hd⟩
    have hc : Nat.Coprime d 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact ⟨⟨(Nat.Coprime.dvd_mul_left hc).mp h, hK⟩, hd⟩
  · rintro ⟨⟨h, _⟩, hd⟩
    exact ⟨⟨Dvd.dvd.mul_left h 2, by omega⟩, hd⟩

theorem sum_divisors_split (N : ℕ) :
    ∑ d ∈ N.divisors, (d : ℤ) = ∑ d ∈ N.divisors.filter (fun d ↦ d % 2 = 0), (d : ℤ) +
      ∑ d ∈ N.divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ) := by
  rw [show N.divisors.filter (fun d ↦ d % 2 = 1) = N.divisors.filter (fun d ↦ ¬d % 2 = 0) from
    filter_congr fun d _ ↦ by omega]
  exact (sum_filter_add_sum_filter_not N.divisors (fun d ↦ d % 2 = 0) _).symm

/-- `σ(2m) = 3σ(m) − 2σ(m/2)`. -/
theorem sigma_two_mul (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ (2 * m).divisors, (d : ℤ) = 3 * ∑ d ∈ m.divisors, (d : ℤ) -
      2 * (if 2 ∣ m then ∑ d ∈ (m / 2).divisors, (d : ℤ) else 0) := by
  have h1 := sum_divisors_split (2 * m)
  have h2 := sum_divisors_split m
  have h3 := sum_even_divisors m hm
  have h4 := sum_odd_divisors m hm
  have h5 : ∑ d ∈ m.divisors.filter (fun d ↦ d % 2 = 0), (d : ℤ) =
      2 * (if 2 ∣ m then ∑ d ∈ (m / 2).divisors, (d : ℤ) else 0) := by
    split_ifs with h
    · obtain ⟨K, rfl⟩ := h
      have hK : K ≠ 0 := by rintro rfl; exact hm rfl
      rw [Nat.mul_div_cancel_left K (by norm_num)]
      exact sum_even_divisors K hK
    · rw [mul_zero]
      refine sum_eq_zero fun d hd ↦ ?_
      exfalso
      simp only [mem_filter, Nat.mem_divisors] at hd
      exact h (Dvd.dvd.trans (Nat.dvd_of_mod_eq_zero hd.2) hd.1.1)
  linarith

/-- `S(−x) = −S(x) + 6·S(x²) − 4·S(x⁴)`. -/
theorem rescale_sigmaS :
    rescale (-1 : ℤ) sigmaS = -sigmaS + C 6 * expand 2 two_ne_zero sigmaS -
      C 4 * expand 4 (by norm_num) sigmaS := by
  ext n
  rw [coeff_rescale, map_sub, map_add, map_neg, coeff_C_mul, coeff_C_mul, coeff_expand,
    coeff_expand]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow, one_mul, if_pos (Dvd.intro m rfl),
      Nat.mul_div_cancel_left m (by norm_num), coeff_sigmaS, coeff_sigmaS]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : constantCoeff sigmaS = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_sigmaS]
        simp
      simp [h0]
    · have h := sigma_two_mul m hm.ne'
      by_cases h2 : 2 ∣ m
      · obtain ⟨K, rfl⟩ := h2
        rw [if_pos (Dvd.intro K rfl), Nat.mul_div_cancel_left K (by norm_num)] at h
        rw [if_pos (by omega), show 2 * (2 * K) / 4 = K by omega, coeff_sigmaS]
        linarith
      · rw [if_neg h2] at h
        rw [if_neg (by omega)]
        linarith
  · rw [if_neg (by omega), if_neg (by omega), pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

/-- **Jacobi's four-square theorem**: `φ(x)⁴ = 1 + 8·S(x) − 32·S(x⁴)`, that is
`r₄(n) = 8·Σ_{d ∣ n, 4 ∤ d} d`. From `thetaS_pow_four` at `−x`. -/
theorem phi_pow_four :
    phi ^ 4 = 1 + C 8 * sigmaS - C 32 * expand 4 (by norm_num) sigmaS := by
  have s4 : expand 4 (by norm_num) sigmaS = expand 2 two_ne_zero (expand 2 two_ne_zero sigmaS) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero sigmaS
  have h := congrArg (rescale (-1 : ℤ)) thetaS_pow_four
  have hr := rescale_sigmaS
  rw [s4] at h hr ⊢
  simp only [map_ofNat] at h hr ⊢
  rw [map_pow, rescale_thetaS, map_sub, map_add, map_sub, map_one, map_mul, map_mul, map_mul,
    rescale_expand_two, rescale_expand_two, hr] at h
  simp only [map_ofNat] at h
  linear_combination h

/-- `𝓔 = 2φ(x)⁴ − φ(−x)⁴`. -/
theorem eisTwo_eq : eisTwo = C 2 * phi ^ 4 - thetaS ^ 4 := by
  rw [phi_pow_four, thetaS_pow_four, eisTwo]
  simp only [map_ofNat]
  ring

/-- **The third rung at `i`** in the theta language:
`Σ α³·q^{N(α)} = η(4z)²η(8z)²·(2φ(q⁴)⁴ − φ(−q⁴)⁴)`, at every `N`. -/
theorem rungI_three_eta (N : ℕ) :
    rungI 3 N = 2 * coeff N (eta32Series *
      (C 2 * expand 4 (by norm_num) phi ^ 4 - expand 4 (by norm_num) thetaS ^ 4)) := by
  rw [rungI_three, eisTwo_eq]
  simp only [map_sub, map_mul, map_pow, map_ofNat]

end TauTrack.LatticeLadder
