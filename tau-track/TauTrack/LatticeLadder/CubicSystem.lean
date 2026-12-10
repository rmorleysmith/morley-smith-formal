module

public import TauTrack.LatticeLadder.CubicSystemNorm
public import TauTrack.LatticeLadder.AtRhoRungFive
public import TauTrack.LatticeLadder.RamanujanSigma
public import TauTrack.LatticeLadder.AtIRungsThreeFour

/-!
# The cubic system at `ρ`

With `P = ∏ (1 − xⁿ)`, `P₃ = P(x³)`, `P₉ = P(x⁹)`, `a = Θ_hex` (`thetaHex`), `S = Σ σ(n)xⁿ` and
`E₄ = 1 + 240·Σ σ₃(n)xⁿ` (`eisFour`), write `b = P³/P₃`, `c³ = 27x·P₃⁹/P³` (the cubic theta
functions of J. M. Borwein, P. B. Borwein and F. G. Garvan; `a`, `b`, `c` are theirs, and the
identities below are theirs and Ramanujan's). Denominators are cleared.

* `cubic_identity` (C1): **`a³ = b³ + c³`**, as `a³·P³·P₃³ = P¹² + 27x·P₃¹²`.
* `hex_dissect` (C3): **`a(x) = a(x³) + 2c(x³)`**, as `a·P₃ = a(x³)·P₃ + 6x·P₉³`.
* `two_b`: `b = (3a(x³) − a(x))/2`, as `(3a(x³) − a)·P₃ = 2P³`.
* `thetaHex_sq`: `a² = 1 + 12S − 36S(x³)`.
* `thetaD_thetaHex` (Da): **`12·θa = a·E₂ + 3a³ − 4b³`**, `E₂ = 1 − 24S`.
* `eisFour_sub` (C2′): `E₄(x) − 9E₄(x³) = 8a⁴ − 16a·b³`.
* `eisFour_eq`, `eisFour_cubic` (C2): **`E₄ = a(9a³ − 8b³)`**.
* `nine_eisFour_three`: `9E₄(x³) = a(a³ + 8b³)`; `eis_rung_five`:
  `(9E₄(x³) − E₄(x))/8 = a(2b³ − a³)`, the Eisenstein factor of the fifth rung.
* `logDeriv_c_div_b`: `θ log(c³/b³) = a²`.

The route. `pent_cube_dissect` (`LatticeLadder/AtRhoRungFive.lean`) is `P³ = U − V`, `U = P₃·a(x³)`,
`V = 3x·P₉³`. Over `ℂ`, with `w` a primitive cube root of unity, `P(wx)³ = U − wV` and
`P(w²x)³ = U − w²V`, so `(P(x)P(wx)P(w²x))³ = U³ − V³`; the norm `P(x)P(wx)P(w²x) = P₃⁴/P₉`
(`Cubic.pent_norm`) turns this into (C1) at `x³`. (C3) follows because (C1) at `x` and at `x³` give
`(a·P₃)³ = (U + 2V)³`. (Da) is the `θ`-derivative of (C1), with Euler's `θP = −P·S` and
`pent_hex_sq`. (C2′) is the `θ`-derivative of `a² = 1 + 12S − 36S(x³)` with Ramanujan's identity
(`ramanujan_sigma`) at `x` and `x³`. For (C2), `G = E₄ − a(9a³ − 8b³)` satisfies `G(x) = 9·G(x³)`,
and such a series is zero.

Batch S56 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ
local notation "P₃" => expand 3 (three_ne_zero) (pentagonalSeries ℤ)
local notation "P₉" => expand 9 (by norm_num) (pentagonalSeries ℤ)
local notation "Θ" => thetaHex
local notation "Θ₃" => expand 3 (three_ne_zero) thetaHex
local notation "S" => sigmaS
local notation "S₃" => expand 3 (three_ne_zero) sigmaS

/-! ### (C1): `a³ = b³ + c³` -/

theorem exists_cube_root : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := by
  obtain ⟨w, h3, h1⟩ : ∃ w : ℂ, w ^ 3 = 1 ∧ w ≠ 1 :=
    ⟨_, (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one,
      (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num)⟩
  refine ⟨w, ?_⟩
  have h0 : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h1)

/-- **`a³ = b³ + c³`** (Borwein–Borwein–Garvan): `a³·P³·P₃³ = P¹² + 27x·P₃¹²`. -/
theorem cubic_identity : Θ ^ 3 * P ^ 3 * P₃ ^ 3 = P ^ 12 + C 27 * X * P₃ ^ 12 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  obtain ⟨w, hw⟩ := exists_cube_root
  have hw3 := Cubic.cube_eq_one hw
  have hD := congrArg (PowerSeries.map (Int.castRingHom ℂ)) pent_cube_dissect
  simp only [map_add, map_sub, map_mul, map_pow, map_expand, PowerSeries.map_X,
    Cubic.map_pentagonalSeries, map_ofNat, pow_one] at hD ⊢
  set p : ℂ⟦X⟧ := pentagonalSeries ℂ with hp
  set ac : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) thetaHex with hac
  have e9 : ∀ f : ℂ⟦X⟧, expand 9 (by norm_num) f = expand 3 (by norm_num) (expand 3 (by norm_num) f) :=
    fun f ↦ expand_mul 3 (by norm_num) 3 (by norm_num) f
  have hU : rescale w (expand 3 (by norm_num) p * expand 3 (by norm_num) ac) =
      expand 3 (by norm_num) p * expand 3 (by norm_num) ac := by
    rw [map_mul, Cubic.rescale_expand_three hw3, Cubic.rescale_expand_three hw3]
  have hV : rescale w (3 * (X * expand 9 (by norm_num) p ^ 3)) =
      C w * (3 * (X * expand 9 (by norm_num) p ^ 3)) := by
    rw [map_mul, map_mul, map_pow, map_ofNat, rescale_X, e9, Cubic.rescale_expand_three hw3]
    ring
  have hc := Cubic.cube_norm hw hU hV hD
  have hn := Cubic.pent_norm hw
  have h12 : ((expand 3 (by norm_num) p * expand 3 (by norm_num) ac) ^ 3 -
      (3 * (X * expand 9 (by norm_num) p ^ 3)) ^ 3) * expand 9 (by norm_num) p ^ 3 =
      expand 3 (by norm_num) p ^ 12 := by
    rw [← hc, ← mul_pow, hn, ← pow_mul]
  have hinj : (p * ac) ^ 3 * expand 3 (by norm_num) p ^ 3 -
      27 * X * expand 3 (by norm_num) p ^ 12 = p ^ 12 := by
    apply Cubic.expand_three_injective
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X]
    rw [← e9]
    linear_combination h12
  linear_combination hinj

/-! ### (C3): `a(x) = a(x³) + 2c(x³)` -/

theorem expand_nine (f : ℤ⟦X⟧) :
    expand 9 (by norm_num) f = expand 3 three_ne_zero (expand 3 three_ne_zero f) :=
  expand_mul 3 three_ne_zero 3 three_ne_zero f

/-- `pent_cube_dissect` in the notation of this file: `P³ = P₃·a(x³) − 3x·P₉³`. -/
theorem pent_cube_dissect' : P ^ 3 = P₃ * Θ₃ - 3 * (X * P₉ ^ 3) := by
  have h := pent_cube_dissect
  rw [map_mul, map_pow, pow_one] at h
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  rw [c3] at h
  exact h

/-- (C1) at `x³`: `a(x³)³·P₃³·P₉³ = P₃¹² + 27x³·P₉¹²`. -/
theorem cubic_identity_three : Θ₃ ^ 3 * P₃ ^ 3 * P₉ ^ 3 = P₃ ^ 12 + 27 * X ^ 3 * P₉ ^ 12 := by
  have h := congrArg (expand 3 three_ne_zero) cubic_identity
  simp only [map_add, map_mul, map_pow, expand_X, expand_C, ← expand_nine] at h
  have c27 : (C 27 : ℤ⟦X⟧) = 27 := by simp
  rw [c27] at h
  exact h

theorem eq_of_cube_eq {f g : ℤ⟦X⟧} (h : f ^ 3 = g ^ 3) (hf : constantCoeff f ≠ 0) : f = g := by
  have h0 : (f - g) * (f ^ 2 + f * g + g ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso
    have hc := congrArg constantCoeff h1
    simp only [map_add, map_mul, map_pow, map_zero] at hc
    apply hf
    have h4 : (2 * constantCoeff f + constantCoeff g) ^ 2 + 3 * constantCoeff g ^ 2 = 0 := by
      linear_combination 4 * hc
    have hy : constantCoeff g ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * constantCoeff f + constantCoeff g), sq_nonneg (constantCoeff g)]
    have hy0 : constantCoeff g = 0 := by simpa using hy
    rw [hy0] at h4
    have hx : constantCoeff f ^ 2 = 0 := by linarith
    simpa using hx

theorem constantCoeff_thetaHex : constantCoeff Θ = 1 := by
  have h := congrArg constantCoeff cubic_identity
  simp only [map_add, map_mul, map_pow, constantCoeff_pent, constantCoeff_expand,
    constantCoeff_X, one_pow, mul_one, mul_zero, add_zero] at h
  have h3 : (constantCoeff Θ - 1) * (constantCoeff Θ ^ 2 + constantCoeff Θ + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h3 with h1 | h1
  · linarith
  · exfalso
    nlinarith [sq_nonneg (2 * constantCoeff Θ + 1)]

theorem thetaHex_ne_zero : Θ ≠ 0 := by
  intro h
  have := constantCoeff_thetaHex
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- **`a(x) = a(x³) + 2c(x³)`**: `a·P₃ = a(x³)·P₃ + 6x·P₉³`. -/
theorem hex_dissect : Θ * P₃ = Θ₃ * P₃ + 6 * X * P₉ ^ 3 := by
  have hD := pent_cube_dissect'
  have h1 := cubic_identity
  have h3 := cubic_identity_three
  have c27 : (C 27 : ℤ⟦X⟧) = 27 := by simp
  rw [c27] at h1
  have hne : P ^ 3 ≠ 0 := pow_ne_zero 3 pentagonalSeries_ne_zero
  have hcube : (Θ * P₃) ^ 3 = (Θ₃ * P₃ + 6 * X * P₉ ^ 3) ^ 3 := by
    refine mul_left_cancel₀ hne ?_
    linear_combination h1 +
      (P ^ 9 + P ^ 6 * (P₃ * Θ₃ - 3 * (X * P₉ ^ 3)) + P ^ 3 * (P₃ * Θ₃ - 3 * (X * P₉ ^ 3)) ^ 2 +
        (P₃ * Θ₃ - 3 * (X * P₉ ^ 3)) ^ 3 - (Θ₃ * P₃ + 6 * X * P₉ ^ 3) ^ 3) * hD - 27 * X * h3
  refine eq_of_cube_eq hcube ?_
  rw [map_mul, constantCoeff_thetaHex, constantCoeff_expand, constantCoeff_pent]
  norm_num

/-- `b = (3a(x³) − a(x))/2`: `(3a(x³) − a)·P₃ = 2P³`. -/
theorem two_b : (3 * Θ₃ - Θ) * P₃ = 2 * P ^ 3 := by
  linear_combination -2 * pent_cube_dissect' - hex_dissect

/-! ### (Da): the `θ`-derivative of `a` -/

theorem thetaD_X : thetaD (X : ℤ⟦X⟧) = X := by
  have h := thetaD_X_pow 1
  simpa using h

theorem thetaD_pow (f : ℤ⟦X⟧) (n : ℕ) :
    thetaD (f ^ (n + 1)) = ((n + 1 : ℕ) : ℤ⟦X⟧) * f ^ n * thetaD f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, thetaD_mul, ih]
    push_cast
    ring

theorem thetaD_cube (f : ℤ⟦X⟧) : thetaD (f ^ 3) = 3 * f ^ 2 * thetaD f := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, thetaD_pow]
  push_cast
  ring

theorem thetaD_pow_twelve (f : ℤ⟦X⟧) : thetaD (f ^ 12) = 12 * f ^ 11 * thetaD f := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, thetaD_pow]
  push_cast
  ring

theorem thetaD_pent' : thetaD P = -(P * S) := thetaD_pent

theorem thetaD_pent_three' : thetaD P₃ = -(3 * (P₃ * S₃)) := by
  have h := thetaD_pent_three
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  rw [c3] at h
  exact h

/-- `a² = 1 + 12·S − 36·S(x³)`. -/
theorem thetaHex_sq : Θ ^ 2 = 1 + 12 * S - 36 * S₃ := by
  have h := pent_hex_sq
  have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
  rw [c12] at h
  have hne : P * P₃ ≠ 0 := mul_ne_zero pentagonalSeries_ne_zero (expand_ne_zero_pent 3 three_ne_zero)
  refine mul_left_cancel₀ hne ?_
  linear_combination h + 12 * P * thetaD_pent_three' - 12 * P₃ * thetaD_pent'

/-- **`12·θa = a·E₂ + 3a³ − 4b³`**, `E₂ = 1 − 24S`, as
`12·θa·P₃³ = a·(1 − 24S)·P₃³ + 3a³·P₃³ − 4P⁹`. -/
theorem thetaD_thetaHex :
    12 * thetaD Θ * P₃ ^ 3 = Θ * (1 - 24 * S) * P₃ ^ 3 + 3 * Θ ^ 3 * P₃ ^ 3 - 4 * P ^ 9 := by
  have h1 := cubic_identity
  have c27 : (C 27 : ℤ⟦X⟧) = 27 := by simp
  rw [c27] at h1
  have hd := congrArg thetaD h1
  rw [thetaD_mul, thetaD_mul, thetaD_add, thetaD_mul, thetaD_mul, thetaD_cube, thetaD_cube,
    thetaD_cube, thetaD_pow_twelve, thetaD_pow_twelve, thetaD_X, thetaD_pent',
    thetaD_pent_three'] at hd
  have h27 : thetaD (27 : ℤ⟦X⟧) = 0 := by
    have : (27 : ℤ⟦X⟧) = C 27 * 1 := by simp
    rw [this, thetaD_const_mul, thetaD_one, mul_zero]
  rw [h27] at hd
  have hA := thetaHex_sq
  have hne : Θ ^ 2 * P ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 thetaHex_ne_zero) (pow_ne_zero 3 pentagonalSeries_ne_zero)
  refine mul_left_cancel₀ hne ?_
  linear_combination 4 * hd - (4 - 144 * S₃) * h1 -
    (3 * (Θ ^ 3 * P ^ 3 * P₃ ^ 3) - 4 * P ^ 12) * hA

/-! ### (C2′) and (C2): `E₄` in terms of `a` and `b` -/

local notation "T" => sigma3S
local notation "T₃" => expand 3 (three_ne_zero) sigma3S
local notation "E₄" => eisFour
local notation "E₄₃" => expand 3 (three_ne_zero) eisFour

theorem eisFour_def' : E₄ = 1 + 240 * T := by
  have c : (C 240 : ℤ⟦X⟧) = 240 := by simp
  rw [eisFour, c]

theorem expand_eisFour : E₄₃ = 1 + 240 * T₃ := by
  rw [eisFour_def', map_add, map_mul, map_one, map_ofNat]

/-- Ramanujan's identity, with numerals: `6·θS = S − 12S² + 5·S₃`. -/
theorem ramanujan_sigma' : 6 * thetaD S = S - 12 * S ^ 2 + 5 * T := by
  have h := ramanujan_sigma
  unfold RamanujanSigma at h
  have c6 : (C 6 : ℤ⟦X⟧) = 6 := by simp
  have c12 : (C 12 : ℤ⟦X⟧) = 12 := by simp
  have c5 : (C 5 : ℤ⟦X⟧) = 5 := by simp
  rw [c6, c12, c5] at h
  exact h

theorem thetaD_sigma_three : thetaD S₃ = 3 * expand 3 three_ne_zero (thetaD S) := by
  rw [thetaD_expand]
  simp

/-- `2a·θa = 12·θS − 108·(θS)(x³)`, the `θ`-derivative of `thetaHex_sq`. -/
theorem thetaD_thetaHex_sq :
    2 * Θ * thetaD Θ = 12 * thetaD S - 108 * expand 3 three_ne_zero (thetaD S) := by
  have h := congrArg thetaD thetaHex_sq
  have c12 : (12 : ℤ⟦X⟧) = C 12 := by simp
  have c36 : (36 : ℤ⟦X⟧) = C 36 := by simp
  rw [pow_two, thetaD_mul, thetaD_sub, thetaD_add, thetaD_one, c12, c36, thetaD_const_mul,
    thetaD_const_mul, thetaD_sigma_three, ← c12, ← c36] at h
  linear_combination h

/-- **`E₄(x) − 9·E₄(x³) = 8a⁴ − 16a·b³`**, as
`(E₄ − 9E₄(x³))·P₃³ = 8a⁴·P₃³ − 16a·P⁹`. -/
theorem eisFour_sub : (E₄ - 9 * E₄₃) * P₃ ^ 3 = 8 * Θ ^ 4 * P₃ ^ 3 - 16 * Θ * P ^ 9 := by
  have hDa := thetaD_thetaHex
  have hθ := thetaD_thetaHex_sq
  have hR := ramanujan_sigma'
  have hR3 := congrArg (expand 3 three_ne_zero) ramanujan_sigma'
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hR3
  have hA := thetaHex_sq
  rw [expand_eisFour, eisFour_def']
  linear_combination 4 * Θ * hDa - 24 * P₃ ^ 3 * hθ - 48 * P₃ ^ 3 * hR + 432 * P₃ ^ 3 * hR3 +
    4 * P₃ ^ 3 * (Θ ^ 2 + (1 + 12 * S - 36 * S₃) + (1 - 24 * S)) * hA

theorem eq_zero_of_eq_nine_expand {G : ℤ⟦X⟧} (h : G = 9 * expand 3 three_ne_zero G) : G = 0 := by
  suffices H : ∀ n, coeff n G = 0 by
    ext n
    rw [H, map_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congrArg (coeff n) h
    have c9 : (9 : ℤ⟦X⟧) = C 9 := by simp
    rw [c9, coeff_C_mul, coeff_expand] at hn
    split_ifs at hn with h3
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [Nat.zero_div] at hn
        linarith
      · rw [ih (n / 3) (Nat.div_lt_self hpos (by norm_num)), mul_zero] at hn
        exact hn
    · rw [mul_zero] at hn
      exact hn

theorem two_b_cube : (3 * Θ₃ - Θ) ^ 3 * P₃ ^ 3 = 8 * P ^ 9 := by
  rw [← mul_pow, two_b]
  ring

/-- (C1) at `x³` without products: `8a(x³)³ = (3a(x⁹) − a(x³))³ + (a(x) − a(x³))³`. -/
theorem cubic_identity_hex :
    8 * Θ₃ ^ 3 = (3 * expand 9 (by norm_num) Θ - Θ₃) ^ 3 + (Θ - Θ₃) ^ 3 := by
  have h3 := cubic_identity_three
  have hb := congrArg (expand 3 three_ne_zero) two_b_cube
  simp only [map_sub, map_mul, map_pow, map_ofNat, ← expand_nine] at hb
  have hc : (Θ - Θ₃) ^ 3 * P₃ ^ 3 = 216 * X ^ 3 * P₉ ^ 9 := by
    rw [← mul_pow, show (Θ - Θ₃) * P₃ = 6 * X * P₉ ^ 3 by linear_combination hex_dissect]
    ring
  have hne : P₃ ^ 3 * P₉ ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (expand_ne_zero_pent 3 three_ne_zero))
      (pow_ne_zero 3 (expand_ne_zero_pent 9 (by norm_num)))
  refine mul_right_cancel₀ hne ?_
  linear_combination 8 * h3 - P₃ ^ 3 * hb - P₉ ^ 3 * hc

/-- `E₄(x) − 9E₄(x³) = 8a⁴ − 2a·(2b)³`, with `2b = 3a(x³) − a`. -/
theorem eisFour_sub' : E₄ - 9 * E₄₃ = 8 * Θ ^ 4 - 2 * Θ * (3 * Θ₃ - Θ) ^ 3 := by
  have hne : P₃ ^ 3 ≠ 0 := pow_ne_zero 3 (expand_ne_zero_pent 3 three_ne_zero)
  refine mul_right_cancel₀ hne ?_
  linear_combination eisFour_sub + 2 * Θ * two_b_cube

/-- **`E₄ = 9a⁴ − a·(2b)³`**, `2b = 3a(x³) − a(x)`: no denominators. -/
theorem eisFour_eq : E₄ = 9 * Θ ^ 4 - Θ * (3 * Θ₃ - Θ) ^ 3 := by
  rw [← sub_eq_zero]
  apply eq_zero_of_eq_nine_expand
  simp only [map_sub, map_mul, map_pow, map_ofNat, ← expand_nine]
  linear_combination eisFour_sub' + 9 * Θ₃ * cubic_identity_hex

/-- **`E₄ = a(9a³ − 8b³)`**, as `E₄·P₃³ = a·(9a³·P₃³ − 8P⁹)`. -/
theorem eisFour_cubic : E₄ * P₃ ^ 3 = Θ * (9 * Θ ^ 3 * P₃ ^ 3 - 8 * P ^ 9) := by
  linear_combination P₃ ^ 3 * eisFour_eq - Θ * two_b_cube

/-! ### Corollaries -/

/-- `9·E₄(x³) = a(a³ + 8b³)`. -/
theorem nine_eisFour_three : 9 * E₄₃ * P₃ ^ 3 = Θ * (Θ ^ 3 * P₃ ^ 3 + 8 * P ^ 9) := by
  linear_combination eisFour_cubic - eisFour_sub

/-- The Eisenstein factor of the fifth rung: `(9E₄(x³) − E₄(x))/8 = a(2b³ − a³)`. -/
theorem eis_rung_five : (9 * E₄₃ - E₄) * P₃ ^ 3 = 8 * (Θ * (2 * P ^ 9 - Θ ^ 3 * P₃ ^ 3)) := by
  linear_combination -eisFour_sub

/-- `θ log(c³/b³) = a²`: `θ(x·P₃¹²)·P¹² − x·P₃¹²·θ(P¹²) = a²·x·P₃¹²·P¹²`. -/
theorem logDeriv_c_div_b :
    thetaD (X * P₃ ^ 12) * P ^ 12 - X * P₃ ^ 12 * thetaD (P ^ 12) =
      Θ ^ 2 * (X * P₃ ^ 12 * P ^ 12) := by
  rw [thetaD_mul, thetaD_X, thetaD_pow_twelve, thetaD_pow_twelve, thetaD_pent', thetaD_pent_three',
    thetaHex_sq]
  ring

end TauTrack.LatticeLadder
