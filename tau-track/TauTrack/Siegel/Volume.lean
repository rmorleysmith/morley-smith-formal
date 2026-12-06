module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauTrack.RankinSelberg.Residue
import Mathlib.Tactic

/-!
# Siegel's volume of `Sp(2n, ℤ)\ℍ_n`

Siegel (1943) computed the volume of the Siegel modular variety `Sp(2n, ℤ)\ℍ_n`.
The measure is the invariant one, `det Y^{−(n+1)} ∏_{i ≤ j} dx_{ij} dy_{ij}`.
His answer is

  `V_n = 2 ∏_{k=1}^{n} π^{−k} Γ(k) ζ(2k)`.

This file defines the right-hand side as `siegelVolume n`, with `Γ(k) = (k − 1)!`.
For `n ≥ 2` the equality with the volume is Siegel's theorem.
It is stated here and not proved.
The file proves the arithmetic of `V_n` and the case `n = 1`.

## Values

`ζ(2k) = (−1)^{k+1} 2^{2k−1} π^{2k} B_{2k}/(2k)!` (`riemannZeta_two_mul_re`).
So `V_n = 2 ∏_{k=1}^n (k−1)! 2^{2k−1} |B_{2k}| π^k/(2k)!` (`siegelVolume_eq_bernoulli_abs`).
In particular `V_1 = π/3`, `V_2 = π³/270` and `V_3 = π⁶/127575`.

## The Euler characteristic

Harder's Gauss–Bonnet theorem (1971) gives `χ(Sp(2n, ℤ)) = ∏_{k=1}^n ζ(1 − 2k)`.
That theorem is not formalised here.
The file defines the product as `siegelEuler n`.
It has `siegelEuler 1 = −1/12` and `siegelEuler 2 = −1/1440`.
The functional equation in Bernoulli form, `ζ(1 − 2k) = −B_{2k}/(2k)`, links the two products.
The result is
`V_n = 2 ∏_{k=1}^n (2^{2k−1} π^k (k−1)!/(2k−1)!) · |∏_{k=1}^n ζ(1 − 2k)|`
(`siegelVolume_eq_mul_abs_siegelEuler`).
At `n = 1` it reads `π/3 = 4π · 1/12`.

## Genus one

TauCeti proves that the hyperbolic area of `PSL(2, ℤ)\ℍ` is `π/3`
(`TauCeti.ModularGroup.covolume_psl2zToPSL2RRange`).
So the covolume is `V_1` (`covolume_eq_siegelVolume_one`).

The local density at a prime `p` is `#SL(2, 𝔽_p)/p³ = 1 − p^{−2}` (`localDensity_SL_two`).
Mathlib's count of `SL(2, 𝔽_p)` gives it.
The Euler product of the local densities is `1/ζ(2) = 6/π²` (`hasProd_localDensity`).
The number `6/π²` is also the density of coprime pairs of integers.
Hence `V_1 = 2π^{−1} · (∏_p #SL(2, 𝔽_p)/p³)^{−1}` (`siegelVolume_one_eq_tamagawa`).
The covolume is an archimedean factor divided by the product of the local densities.
That is the shape of the Minkowski–Siegel mass formula.
In Weil's language it is the statement that the Tamagawa number `τ(Sp_{2n})` is `1`.
Neither the mass formula nor `τ(Sp_{2n}) = 1` is formalised here.

The reciprocal `1/V_1 = 3/π` is a residue.
Let `E(z, s) = ½ ∑_{gcd(c, d) = 1} y^s/|cz + d|^{2s}`.
Then `(s − 1) E(z, s) → 3/π` as `s → 1⁺` (`tendsto_sub_one_mul_half_coprimeEisenstein`).
The input is `TauTrack.RankinSelberg.tendsto_sub_one_mul_coprimeEisenstein` in
`TauTrack/RankinSelberg/Residue.lean`.
That theorem gives the limit `6/π` for the full sum over coprime pairs, without the `½`.
The constant `3/π` also appears in the residue of the Rankin–Selberg series
(`TauTrack.RankinSelberg.tendsto_residue`).

## Main results

* `siegelVolume`, `siegelVolume_eq_bernoulli`, `siegelVolume_eq_bernoulli_abs`.
* `siegelVolume_one`, `siegelVolume_two`, `siegelVolume_three`.
* `siegelEuler`, `siegelEuler_one`, `siegelEuler_two`.
* `siegelVolume_eq_mul_siegelEuler`, `siegelVolume_eq_mul_abs_siegelEuler`.
* `covolume_eq_siegelVolume_one`.
* `localDensity_SL_two`, `hasProd_localDensity`, `tprod_localDensity_eq_inv_zeta`.
* `siegelVolume_one_eq_tamagawa`, `three_div_pi_eq_one_div_siegelVolume_one`.

## References

* C. L. Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), 1–86.
* G. Harder, *A Gauss–Bonnet formula for discrete arithmetically defined groups*,
  Ann. Sci. ÉNS 4 (1971), 409–455.
* A. Weil, *Adeles and algebraic groups*, Birkhäuser, 1982.

## Status (29 Nov 2026)

* Proved: the arithmetic of `V_n` in every genus; `V_1` is the covolume (from TauCeti); the
  residue `3/π = 1/V_1`.
* Open: `μ(F_n) = V_n` for `n ≥ 2` (Siegel's theorem). The steps are, in order:
  1. `μ(F_n) < ∞`, from Minkowski's bound (see `Reduction.lean`);
  2. `F_n` is a fundamental domain up to measure zero (see `FundamentalDomain.lean`);
  3. Siegel's computation, by the residue of the Eisenstein series or by Weil's
     `τ(Sp_{2n}) = 1`.

  Hard. The measure itself is in `InvariantMeasure.lean`; the local factors are now proved
  (`Dickson.lean`).
-/

@[expose] public section

open Real Finset Filter Topology Matrix

namespace TauTrack.Siegel

/-- `ζ(2k)` as a real number, in Bernoulli form. -/
theorem riemannZeta_two_mul_re {k : ℕ} (hk : k ≠ 0) :
    (riemannZeta (2 * k)).re =
      (-1) ^ (k + 1) * 2 ^ (2 * k - 1) * π ^ (2 * k) * bernoulli (2 * k) / (2 * k).factorial := by
  rw [riemannZeta_two_mul_nat hk]
  have : ((-1) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (π : ℂ) ^ (2 * k) * bernoulli (2 * k) /
      (2 * k).factorial : ℂ) = (((-1) ^ (k + 1) * 2 ^ (2 * k - 1) * π ^ (2 * k) *
      bernoulli (2 * k) / (2 * k).factorial : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- `ζ(2k) > 0` for `k ≥ 1`. -/
theorem riemannZeta_two_mul_re_pos {k : ℕ} (hk : k ≠ 0) : 0 < (riemannZeta (2 * k)).re := by
  rw [riemannZeta_two_mul_re hk]
  have h := le_hasSum (hasSum_zeta_nat hk) 1 (fun j _ ↦ by positivity)
  simp only [Nat.cast_one, one_pow, div_one] at h
  linarith

/-- `ζ(1 − 2k) = −B_{2k}/(2k)` as a real number. -/
theorem riemannZeta_one_sub_two_mul_re {k : ℕ} (hk : k ≠ 0) :
    (riemannZeta (1 - 2 * k)).re = -bernoulli (2 * k) / (2 * k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h1 : (1 - 2 * ((j.succ : ℕ) : ℂ)) = -((2 * j + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h1, riemannZeta_neg_nat_eq_bernoulli, show 2 * j + 1 + 1 = 2 * j.succ by omega]
  have : ((-1) ^ (2 * j + 1) * (bernoulli (2 * j.succ) : ℂ) / (((2 * j + 1 : ℕ) : ℂ) + 1)) =
      ((-bernoulli (2 * j.succ) / (2 * j.succ) : ℝ) : ℂ) := by
    rw [pow_succ, pow_mul]; push_cast; ring
  rw [this, Complex.ofReal_re]

/-! ### Siegel's volume -/

/-- **Siegel's volume** `V_n = 2 ∏_{k=1}^{n} π^{−k} Γ(k) ζ(2k)`, with `Γ(k) = (k − 1)!`. -/
noncomputable def siegelVolume (n : ℕ) : ℝ :=
  2 * ∏ k ∈ Icc 1 n, (π ^ k)⁻¹ * ((k - 1).factorial : ℝ) * (riemannZeta (2 * k)).re

/-- One factor of `V_n` in Bernoulli form. -/
theorem siegelVolume_factor {k : ℕ} (hk : k ≠ 0) :
    (π ^ k)⁻¹ * ((k - 1).factorial : ℝ) * (riemannZeta (2 * k)).re =
      (k - 1).factorial * 2 ^ (2 * k - 1) * ((-1) ^ (k + 1) * bernoulli (2 * k)) * π ^ k /
        (2 * k).factorial := by
  rw [riemannZeta_two_mul_re hk, show π ^ (2 * k) = π ^ k * π ^ k by ring]
  have hπ : π ^ k ≠ 0 := pow_ne_zero _ pi_ne_zero
  field_simp

/-- **Bernoulli form of Siegel's volume**, with the sign `(−1)^{k+1} B_{2k}`. -/
theorem siegelVolume_eq_bernoulli (n : ℕ) :
    siegelVolume n = 2 * ∏ k ∈ Icc 1 n,
      (k - 1).factorial * 2 ^ (2 * k - 1) * ((-1) ^ (k + 1) * (bernoulli (2 * k) : ℝ)) * π ^ k /
        (2 * k).factorial := by
  rw [siegelVolume]
  congr 1
  refine prod_congr rfl fun k hk ↦ siegelVolume_factor ?_
  simp only [mem_Icc] at hk
  omega

/-- The sign of `B_{2k}` is `(−1)^{k+1}`. -/
theorem neg_one_pow_mul_bernoulli_pos {k : ℕ} (hk : k ≠ 0) :
    0 < (-1) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
  have h := riemannZeta_two_mul_re_pos hk
  rw [riemannZeta_two_mul_re hk] at h
  have hc : 0 < (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) / (2 * k).factorial := by positivity
  have : (-1) ^ (k + 1) * 2 ^ (2 * k - 1) * π ^ (2 * k) * (bernoulli (2 * k) : ℝ) /
      (2 * k).factorial = ((-1) ^ (k + 1) * (bernoulli (2 * k) : ℝ)) *
        (2 ^ (2 * k - 1) * π ^ (2 * k) / (2 * k).factorial) := by ring
  rw [this] at h
  by_contra hneg
  have hneg := not_lt.mp hneg
  nlinarith

/-- `|B_{2k}| = (−1)^{k+1} B_{2k}` for `k ≥ 1`. -/
theorem abs_bernoulli_two_mul {k : ℕ} (hk : k ≠ 0) :
    |(bernoulli (2 * k) : ℝ)| = (-1) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
  rw [← abs_of_pos (neg_one_pow_mul_bernoulli_pos hk), abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

/-- **Bernoulli form of Siegel's volume**, with `|B_{2k}|`:
`V_n = 2 ∏_{k=1}^n (k−1)! 2^{2k−1} |B_{2k}| π^k / (2k)!`. -/
theorem siegelVolume_eq_bernoulli_abs (n : ℕ) :
    siegelVolume n = 2 * ∏ k ∈ Icc 1 n,
      (k - 1).factorial * 2 ^ (2 * k - 1) * |(bernoulli (2 * k) : ℝ)| * π ^ k /
        (2 * k).factorial := by
  rw [siegelVolume_eq_bernoulli]
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  simp only [mem_Icc] at hk
  rw [abs_bernoulli_two_mul (by omega)]

theorem siegelVolume_one : siegelVolume 1 = π / 3 := by
  rw [siegelVolume_eq_bernoulli, Icc_self, prod_singleton]
  norm_num [bernoulli_two, Nat.factorial]
  ring

theorem siegelVolume_two : siegelVolume 2 = π ^ 3 / 270 := by
  rw [siegelVolume_eq_bernoulli, prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
  norm_num [bernoulli_two, bernoulli_four, Nat.factorial]
  ring

theorem siegelVolume_three : siegelVolume 3 = π ^ 6 / 127575 := by
  rw [siegelVolume_eq_bernoulli, prod_Icc_succ_top (by norm_num),
    prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
  norm_num [bernoulli_two, bernoulli_four, bernoulli_six, Nat.factorial]
  ring

theorem siegelVolume_pos (n : ℕ) : 0 < siegelVolume n := by
  rw [siegelVolume]
  refine mul_pos two_pos (prod_pos fun k hk ↦ ?_)
  simp only [mem_Icc] at hk
  have := riemannZeta_two_mul_re_pos (k := k) (by omega)
  positivity

/-! ### The Euler characteristic side -/

/-- `∏_{k=1}^n ζ(1 − 2k)`, the value of `χ(Sp(2n, ℤ))` in Harder's Gauss–Bonnet theorem. -/
noncomputable def siegelEuler (n : ℕ) : ℝ :=
  ∏ k ∈ Icc 1 n, (riemannZeta (1 - 2 * k)).re

theorem siegelEuler_eq_bernoulli (n : ℕ) :
    siegelEuler n = ∏ k ∈ Icc 1 n, -(bernoulli (2 * k) : ℝ) / (2 * k) := by
  rw [siegelEuler]
  refine prod_congr rfl fun k hk ↦ ?_
  simp only [mem_Icc] at hk
  exact riemannZeta_one_sub_two_mul_re (by omega)

theorem siegelEuler_one : siegelEuler 1 = -1 / 12 := by
  rw [siegelEuler_eq_bernoulli, Icc_self, prod_singleton]
  norm_num [bernoulli_two]

theorem siegelEuler_two : siegelEuler 2 = -1 / 1440 := by
  rw [siegelEuler_eq_bernoulli, prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
  norm_num [bernoulli_two, bernoulli_four]

/-- One factor of `V_n` against `ζ(1 − 2k)`:
`π^{−k} (k−1)! ζ(2k) = (−1)^k 2^{2k−1} π^k (k−1)!/(2k−1)! · ζ(1 − 2k)`. -/
theorem siegelVolume_factor_eq_euler {k : ℕ} (hk : k ≠ 0) :
    (π ^ k)⁻¹ * ((k - 1).factorial : ℝ) * (riemannZeta (2 * k)).re =
      (-1) ^ k * 2 ^ (2 * k - 1) * π ^ k * (k - 1).factorial / (2 * k - 1).factorial *
        (riemannZeta (1 - 2 * k)).re := by
  rw [siegelVolume_factor hk, riemannZeta_one_sub_two_mul_re hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
    Nat.factorial_succ (2 * j + 1)]
  push_cast
  field_simp
  ring

/-- **Siegel's volume against the Euler characteristic**:
`V_n = 2 ∏_{k=1}^n ((−1)^k 2^{2k−1} π^k (k−1)!/(2k−1)!) · ∏_{k=1}^n ζ(1 − 2k)`. -/
theorem siegelVolume_eq_mul_siegelEuler (n : ℕ) :
    siegelVolume n = 2 * (∏ k ∈ Icc 1 n,
      (-1) ^ k * 2 ^ (2 * k - 1) * π ^ k * (k - 1).factorial / (2 * k - 1).factorial) *
        siegelEuler n := by
  rw [siegelVolume, siegelEuler, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k hk ↦ siegelVolume_factor_eq_euler ?_
  simp only [mem_Icc] at hk
  omega

/-- **Siegel's volume against `|χ|`**:
`V_n = 2 ∏_{k=1}^n (2^{2k−1} π^k (k−1)!/(2k−1)!) · |∏_{k=1}^n ζ(1 − 2k)|`. -/
theorem siegelVolume_eq_mul_abs_siegelEuler (n : ℕ) :
    siegelVolume n = 2 * (∏ k ∈ Icc 1 n,
      2 ^ (2 * k - 1) * π ^ k * (k - 1).factorial / (2 * k - 1).factorial) *
        |siegelEuler n| := by
  rw [siegelVolume_eq_bernoulli_abs, siegelEuler_eq_bernoulli, abs_prod, mul_assoc,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  simp only [mem_Icc] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ)),
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
    Nat.factorial_succ (2 * j + 1)]
  push_cast
  field_simp
  ring

/-- The check in genus one: `π/3 = 4π · (1/12)`. -/
theorem siegelVolume_one_eq_mul_abs_siegelEuler :
    siegelVolume 1 = 4 * π * |siegelEuler 1| := by
  rw [siegelVolume_eq_mul_abs_siegelEuler, Icc_self, prod_singleton]
  norm_num
  left
  ring

theorem abs_siegelEuler_one : |siegelEuler 1| = 1 / 12 := by
  rw [siegelEuler_one]
  norm_num

/-! ### Genus one: the covolume of the modular group -/

/-- **Genus one**: the hyperbolic area of `PSL(2, ℤ)\ℍ` is `V_1`. -/
theorem covolume_eq_siegelVolume_one :
    MeasureTheory.covolume psl2zToPSL2R.range UpperHalfPlane =
      ENNReal.ofReal (siegelVolume 1) := by
  rw [siegelVolume_one]
  exact TauCeti.ModularGroup.covolume_psl2zToPSL2RRange

/-! ### Genus one: local densities and the Euler product -/

theorem card_SL_two_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  rw [Matrix.card_SL_field, ZMod.card]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hp := (Fact.out : p.Prime).two_le
  apply Nat.div_eq_of_eq_mul_left (by omega)
  have : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub, mul_one, sq]
  rw [this]
  ring

/-- **The local density** `#SL(2, 𝔽_p)/p³ = 1 − p^{−2}`. -/
theorem localDensity_SL_two (p : ℕ) [Fact p.Prime] :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) / (p : ℝ) ^ 3 = 1 - 1 / (p : ℝ) ^ 2 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [card_SL_two_zmod, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The Euler product** `∏_p (1 − p^{−2}) = 1/ζ(2) = 6/π²`. -/
theorem hasProd_one_sub_inv_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2) (6 / π ^ 2) := by
  have hζ : riemannZeta 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := by rw [riemannZeta_two]; push_cast; ring
  have h := (riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)).inv₀
    (by rw [hζ]; exact Complex.ofReal_ne_zero.mpr (by positivity))
  simp only [inv_inv] at h
  rw [← (Topology.IsInducing.hasProd_iff (g := Complex.ofRealHom)
    Complex.isometry_ofReal.isEmbedding.isInducing _ _)]
  convert h using 1
  · funext p
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    rw [Complex.cpow_neg, Complex.cpow_ofNat]
    push_cast
    ring
  · rw [hζ, Complex.ofRealHom_eq_coe, ← Complex.ofReal_inv]
    congr 1
    field_simp

/-- **The Euler product of the local densities**:
`∏_p #SL(2, 𝔽_p)/p³ = 6/π²`. -/
theorem hasProd_localDensity :
    HasProd (fun p : Nat.Primes ↦
      (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) / (p : ℝ) ^ 3) (6 / π ^ 2) := by
  convert hasProd_one_sub_inv_sq using 1
  funext p
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact localDensity_SL_two p

theorem tprod_localDensity :
    ∏' p : Nat.Primes, (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) / (p : ℝ) ^ 3 =
      6 / π ^ 2 :=
  hasProd_localDensity.tprod_eq

/-- `∏_p #SL(2, 𝔽_p)/p³ = 1/ζ(2)`. -/
theorem tprod_localDensity_eq_inv_zeta :
    ∏' p : Nat.Primes, (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) / (p : ℝ) ^ 3 =
      ((riemannZeta 2).re)⁻¹ := by
  rw [tprod_localDensity, riemannZeta_two]
  have : ((π : ℂ) ^ 2 / 6) = ((π ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]
  field_simp

/-- **The Tamagawa form in genus one**: `V_1 = 2 π^{−1} · (∏_p #SL(2, 𝔽_p)/p³)^{−1}`. -/
theorem siegelVolume_one_eq_tamagawa :
    siegelVolume 1 = 2 * π⁻¹ *
      (∏' p : Nat.Primes, (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) / (p : ℝ) ^ 3)⁻¹ := by
  rw [tprod_localDensity, siegelVolume_one]
  field_simp
  ring

/-! ### Genus one: the residue of the Eisenstein series -/

theorem three_div_pi_eq_one_div_siegelVolume_one : 3 / π = 1 / siegelVolume 1 := by
  rw [siegelVolume_one]
  field_simp

/-- **The residue of the coprime Eisenstein series is `1/V_1`.** For
`E(z, s) = ½ ∑_{gcd(c, d) = 1} y^s/|cz + d|^{2s}`, `(s − 1) E(z, s) → 3/π = 1/V_1` as `s → 1⁺`.
The full sum over coprime pairs is `TauTrack.coprimeEisenstein`, whose residue `6/π` is
`TauTrack.RankinSelberg.tendsto_sub_one_mul_coprimeEisenstein`. -/
theorem tendsto_sub_one_mul_half_coprimeEisenstein (z : UpperHalfPlane) :
    Tendsto (fun σ : ℝ ↦ (σ - 1) * (TauTrack.coprimeEisenstein σ z / 2)) (𝓝[>] 1)
      (𝓝 (1 / siegelVolume 1)) := by
  have h := (TauTrack.RankinSelberg.tendsto_sub_one_mul_coprimeEisenstein z).div_const 2
  rw [← three_div_pi_eq_one_div_siegelVolume_one, show (3 : ℝ) / π = 6 / π / 2 by ring]
  refine h.congr fun σ ↦ ?_
  ring

end TauTrack.Siegel
