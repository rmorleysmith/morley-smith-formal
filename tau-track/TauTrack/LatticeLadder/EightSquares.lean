module

public import TauTrack.LatticeLadder.AtIEtaForm

/-!
# Jacobi's eight-square theorem in its classical form, and `𝓔² = (4E₄(x²) + E₄(x))/5`

With `S = Σσ(n)xⁿ` (`sigmaS`), `T = Σσ₃(n)xⁿ` (`sigma3S`), `𝓔 = 1 + 24(S(x) − 2S(x²))` (`eisTwo`, the
Eisenstein series of weight 2 and level 2), `E₄ = 1 + 240·T` (`eisFour`), `φ = Σ x^{k²}` (`phi`) and
`φ(−x) = Σ(−1)^k x^{k²}` (`thetaS`):

* `eisFour_sub_sixteen`: `E₄(x) − 16·E₄(x⁴) = 5·(𝓔(x)² − 4·𝓔(x²)²)`. Jacobi's four-square theorem
  `φ⁴ = 1 + 8S − 32S(x⁴)` (`phi_pow_four`) differentiated two ways: through the product for `φ`
  (`thetaD_phi`, Euler's `θP = −P·S`), and through Ramanujan's identity `6θS = S − 12S² + 5T`
  (`ramanujan_sigma`, from Mathlib's `D E₂ = (E₂² − E₄)/12`) at `x` and `x⁴`.
* `eisTwo_sq`: **`5·𝓔² = 4·E₄(x²) + E₄(x)`**. The difference `G` of the two sides satisfies
  `G(x) = 4·G(x²)` by the line above, and such a series is zero (`eq_zero_of_eq_four_expand`).
* `thetaS_pow_eight_classical`: **Jacobi's eight-square theorem for `φ(−x)`**,
  `φ(−x)⁸ = 1 − 16·T(x) + 256·T(x²)`, from `eisTwo_sq` and `thetaS_pow_eight`
  (`9φ(−x)⁸ = 2𝓔² + 8E₄(x²) − E₄(x)`, `LatticeLadder/AtIEtaForm.lean`).
* `coeff_thetaS_pow_eight`: on coefficients, `[xⁿ]φ(−x)⁸ = 16·Σ_{d ∣ n} (−1)^d·d³` for `n ≥ 1`.
* `sigma3_two_mul`, `rescale_sigma3S`: `σ₃(2m) = 9σ₃(m) − 8σ₃(m/2)`,
  `T(−x) = −T + 18·T(x²) − 16·T(x⁴)`.
* `phi_pow_eight`: **Jacobi's eight-square theorem**, `φ(x)⁸ = 1 + 16·T(x) − 32·T(x²) + 256·T(x⁴)`
  (`r₈(n) = 16·Σ_{d ∣ n} (−1)^{n+d}·d³` on coefficients; the coefficient form is not stated here).

The four- and eight-square theorems are Jacobi's (1829). The proof here goes through
the lattice of `y² = x³ − x` read in two coordinate systems (`LatticeLadder/AtIEtaForm.lean`), Euler's
and Gauss's products, Ramanujan's identity, and the functional equation `G(x) = 4·G(x²)`. Library
record, 28 Nov 2026: octo on the Mathlib database returned `Nat.sum_four_squares` (Lagrange,
existence) and `sum_eight_sq_mul_sum_eight_sq` (Degen's identity) as the nearest declarations and
no representation count; a grep of TauCeti and `TauTrack` for `four_squares`, `sum_four_sq`,
`eight_squares`, `jacobi … four/eight` found no count either.

S56 stage 2 at `i` (the unpublished plan of S56); script `scripts/numerics/s56_eight_squares.py`.
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

/-! ### `E₄(x) − 16E₄(x⁴) = 5(𝓔(x)² − 4𝓔(x²)²)` -/

/-- `E₄(x) − 16·E₄(x⁴) = 5·(𝓔(x)² − 4·𝓔(x²)²)`: the four-square theorem differentiated two ways. -/
theorem eisFour_sub_sixteen :
    eisFour - 16 * expand 4 (by norm_num) eisFour =
      5 * (eisTwo ^ 2 - 4 * expand 2 two_ne_zero eisTwo ^ 2) := by
  have s4 : expand 4 (by norm_num) sigmaS = expand 2 two_ne_zero (expand 2 two_ne_zero sigmaS) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero sigmaS
  -- the derivative of `φ⁴`, through the product
  have hφ := thetaD_phi
  have hU := phi_pow_four
  have hd := congrArg thetaD phi_pow_four
  rw [show phi ^ 4 = phi * phi * (phi * phi) by ring, thetaD_mul, thetaD_mul, hφ, thetaD_sub,
    thetaD_add, thetaD_one, thetaD_const_mul, thetaD_const_mul, thetaD_expand] at hd
  -- Ramanujan's identity at `x` and `x⁴`
  have hR : C (6 : ℤ) * thetaD sigmaS = sigmaS - C (12 : ℤ) * sigmaS ^ 2 + C (5 : ℤ) * sigma3S :=
    ramanujan_sigma
  have hR4 := congrArg (expand 4 (by norm_num)) hR
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c5 : (C 5 : ℤ⟦X⟧) = 5 := by simp
  have c6 : (C 6 : ℤ⟦X⟧) = 6 := by simp
  have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
  have c10 : (C 10 : ℤ⟦X⟧) = 10 := by simp
  have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
  have c32 : (C 32 : ℤ⟦X⟧) = 32 := by simp
  have c240 : (C 240 : ℤ⟦X⟧) = 240 := by simp
  simp only [c2, c4, c5, c6, c8, c10, c12, c32, map_add, map_sub, map_mul, map_pow, map_ofNat,
    Nat.cast_ofNat] at hd hR hR4 hU
  rw [expand_eisTwo 2 two_ne_zero, ← s4, eisTwo, eisFour]
  simp only [c2, c240, map_add, map_one, map_mul, map_ofNat]
  set S := sigmaS
  set S2 := expand 2 two_ne_zero sigmaS
  set S4 := expand 4 (by norm_num) sigmaS
  set T := sigma3S
  set T4 := expand 4 (by norm_num) sigma3S
  set dS := thetaD sigmaS
  set dS4 := expand 4 (by norm_num) (thetaD sigmaS)
  set φ := phi
  linear_combination -36 * hd - 48 * hR + 768 * hR4 +
    (144 * (2 * S - 10 * S2 + 8 * S4)) * hU

/-! ### A series with `G(x) = 4·G(x²)` is zero -/

theorem eq_zero_of_eq_four_expand {G : ℤ⟦X⟧} (h : G = 4 * expand 2 two_ne_zero G) : G = 0 := by
  suffices H : ∀ n, coeff n G = 0 by
    ext n
    rw [H, map_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congrArg (coeff n) h
    have c4 : (4 : ℤ⟦X⟧) = C 4 := by simp
    rw [c4, coeff_C_mul, coeff_expand] at hn
    split_ifs at hn with h2
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [Nat.zero_div] at hn
        linarith
      · rw [ih (n / 2) (Nat.div_lt_self hpos (by norm_num)), mul_zero] at hn
        exact hn
    · rw [mul_zero] at hn
      exact hn

/-! ### The square of the Eisenstein series of weight 2 and level 2 -/

/-- **`5·𝓔² = 4·E₄(x²) + E₄(x)`**. -/
theorem eisTwo_sq :
    C 5 * eisTwo ^ 2 = C 4 * expand 2 two_ne_zero eisFour + eisFour := by
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c5 : (C 5 : ℤ⟦X⟧) = 5 := by simp
  have e4 : expand 2 two_ne_zero (expand 2 two_ne_zero eisFour) =
      expand 4 (by norm_num) eisFour := (expand_mul 2 two_ne_zero 2 two_ne_zero eisFour).symm
  rw [c4, c5, ← sub_eq_zero]
  apply eq_zero_of_eq_four_expand
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, e4]
  linear_combination -eisFour_sub_sixteen

/-! ### Eight squares -/

/-- **Jacobi's eight-square theorem for `φ(−x)`**: `φ(−x)⁸ = 1 − 16·T(x) + 256·T(x²)`,
`T = Σσ₃(n)xⁿ`; that is, `15·φ(−x)⁸ = 16·E₄(x²) − E₄(x)`. -/
theorem thetaS_pow_eight_classical :
    thetaS ^ 8 = 1 - C 16 * sigma3S + C 256 * expand 2 two_ne_zero sigma3S := by
  have h8 := thetaS_pow_eight
  have hsq := eisTwo_sq
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c5 : (C 5 : ℤ⟦X⟧) = 5 := by simp
  have c8 : (C 8 : ℤ⟦X⟧) = 8 := by simp
  have c9 : (C 9 : ℤ⟦X⟧) = 9 := by simp
  have c16 : (C 16 : ℤ⟦X⟧) = 16 := by simp
  have c256 : (C 256 : ℤ⟦X⟧) = 256 := by simp
  have c240 : (C 240 : ℤ⟦X⟧) = 240 := by simp
  have hE : expand 2 two_ne_zero eisFour = 1 + 240 * expand 2 two_ne_zero sigma3S := by
    rw [eisFour, c240]
    simp only [map_add, map_one, map_mul, map_ofNat]
  rw [c2, c8, c9, hE] at h8
  rw [c4, c5, hE] at hsq
  rw [eisFour, c240] at h8 hsq
  rw [c16, c256]
  have h45 : (45 : ℤ⟦X⟧) ≠ 0 := by
    have : (45 : ℤ⟦X⟧) = C 45 := by simp
    rw [this]
    exact C_ne_zero' (by norm_num)
  refine mul_left_cancel₀ h45 ?_
  linear_combination 5 * h8 + 2 * hsq

/-! ### Divisor sums of cubes -/

theorem sum_even_divisors_cube (K : ℕ) (hK : K ≠ 0) :
    (∑ d ∈ (2 * K).divisors.filter (fun d ↦ d % 2 = 0), (d : ℤ) ^ 3) =
      8 * ∑ e ∈ K.divisors, (e : ℤ) ^ 3 := by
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

theorem odd_divisors_two_mul (K : ℕ) (hK : K ≠ 0) :
    (2 * K).divisors.filter (fun d ↦ d % 2 = 1) = K.divisors.filter (fun d ↦ d % 2 = 1) := by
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

theorem sum_divisors_split_fun (N : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ N.divisors, f d = ∑ d ∈ N.divisors.filter (fun d ↦ d % 2 = 0), f d +
      ∑ d ∈ N.divisors.filter (fun d ↦ d % 2 = 1), f d := by
  rw [show N.divisors.filter (fun d ↦ d % 2 = 1) = N.divisors.filter (fun d ↦ ¬d % 2 = 0) from
    filter_congr fun d _ ↦ by omega]
  exact (sum_filter_add_sum_filter_not N.divisors (fun d ↦ d % 2 = 0) _).symm

/-- The even divisors of `m`, cubed: `8·σ₃(m/2)` if `m` is even, `0` otherwise. -/
theorem sum_even_divisors_cube' (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors.filter (fun d ↦ d % 2 = 0), (d : ℤ) ^ 3 =
      8 * (if 2 ∣ m then ∑ d ∈ (m / 2).divisors, (d : ℤ) ^ 3 else 0) := by
  split_ifs with h
  · obtain ⟨K, rfl⟩ := h
    have hK : K ≠ 0 := by rintro rfl; exact hm rfl
    rw [Nat.mul_div_cancel_left K (by norm_num)]
    exact sum_even_divisors_cube K hK
  · rw [mul_zero]
    refine sum_eq_zero fun d hd ↦ ?_
    exfalso
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact h (Dvd.dvd.trans (Nat.dvd_of_mod_eq_zero hd.2) hd.1.1)

/-- `σ₃(2m) = 9σ₃(m) − 8σ₃(m/2)`. -/
theorem sigma3_two_mul (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ (2 * m).divisors, (d : ℤ) ^ 3 = 9 * ∑ d ∈ m.divisors, (d : ℤ) ^ 3 -
      8 * (if 2 ∣ m then ∑ d ∈ (m / 2).divisors, (d : ℤ) ^ 3 else 0) := by
  have h1 := sum_divisors_split_fun (2 * m) fun d ↦ (d : ℤ) ^ 3
  have h2 := sum_divisors_split_fun m fun d ↦ (d : ℤ) ^ 3
  have h3 := sum_even_divisors_cube m hm
  have h5 := sum_even_divisors_cube' m hm
  rw [odd_divisors_two_mul m hm] at h1
  linarith

/-- `T(−x) = −T(x) + 18·T(x²) − 16·T(x⁴)`, `T = Σσ₃(n)xⁿ`. -/
theorem rescale_sigma3S :
    rescale (-1 : ℤ) sigma3S = -sigma3S + C 18 * expand 2 two_ne_zero sigma3S -
      C 16 * expand 4 (by norm_num) sigma3S := by
  ext n
  rw [coeff_rescale, map_sub, map_add, map_neg, coeff_C_mul, coeff_C_mul, coeff_expand,
    coeff_expand]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow, one_mul, if_pos (Dvd.intro m rfl),
      Nat.mul_div_cancel_left m (by norm_num), coeff_sigma3S, coeff_sigma3S]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : constantCoeff sigma3S = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_sigma3S]
        simp
      simp [h0]
    · have h := sigma3_two_mul m hm.ne'
      by_cases h2 : 2 ∣ m
      · obtain ⟨K, rfl⟩ := h2
        rw [if_pos (Dvd.intro K rfl), Nat.mul_div_cancel_left K (by norm_num)] at h
        rw [if_pos (by omega), show 2 * (2 * K) / 4 = K by omega, coeff_sigma3S]
        linarith
      · rw [if_neg h2] at h
        rw [if_neg (by omega)]
        linarith
  · rw [if_neg (by omega), if_neg (by omega), pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

/-! ### The coefficient form, and eight squares for `φ(x)` -/

/-- **Jacobi's eight-square theorem for `φ(−x)` on coefficients**:
`[xⁿ]φ(−x)⁸ = 16·Σ_{d ∣ n} (−1)^d·d³` for `n ≥ 1`. -/
theorem coeff_thetaS_pow_eight (n : ℕ) (hn : n ≠ 0) :
    coeff n (thetaS ^ 8) = 16 * ∑ d ∈ n.divisors, (-1 : ℤ) ^ d * (d : ℤ) ^ 3 := by
  rw [thetaS_pow_eight_classical, map_add, map_sub, coeff_one, if_neg hn, coeff_C_mul,
    coeff_C_mul, coeff_expand, coeff_sigma3S]
  have h1 := sum_divisors_split_fun n fun d ↦ (-1 : ℤ) ^ d * (d : ℤ) ^ 3
  have h2 := sum_divisors_split_fun n fun d ↦ (d : ℤ) ^ 3
  have he : ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 0), (-1 : ℤ) ^ d * (d : ℤ) ^ 3 =
      ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 0), (d : ℤ) ^ 3 := by
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [mem_filter] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
  have ho : ∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 1), (-1 : ℤ) ^ d * (d : ℤ) ^ 3 =
      -∑ d ∈ n.divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ) ^ 3 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [mem_filter] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]
    ring
  have h5 := sum_even_divisors_cube' n hn
  split_ifs with h
  · rw [if_pos h] at h5
    rw [coeff_sigma3S]
    linarith
  · rw [if_neg h] at h5
    linarith

/-- **Jacobi's eight-square theorem**: `φ(x)⁸ = 1 + 16·T(x) − 32·T(x²) + 256·T(x⁴)`. From
`thetaS_pow_eight_classical` at `−x`. -/
theorem phi_pow_eight :
    phi ^ 8 = 1 + C 16 * sigma3S - C 32 * expand 2 two_ne_zero sigma3S +
      C 256 * expand 4 (by norm_num) sigma3S := by
  have h := congrArg (rescale (-1 : ℤ)) thetaS_pow_eight_classical
  have hr := rescale_sigma3S
  simp only [map_ofNat] at h hr ⊢
  rw [map_pow, rescale_thetaS, map_add, map_sub, map_one, map_mul, map_mul,
    rescale_expand_two, hr] at h
  simp only [map_ofNat] at h
  linear_combination h

end TauTrack.LatticeLadder
