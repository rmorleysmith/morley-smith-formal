module

public import TauTrack.EtaQuotients.Congruence11
public import TauTrack.LevelEleven.Integral

/-!
# `Δ ≡ η(z)ᵃη(pz)ᵃ (mod p)` for every prime `p` with `p + 1 ∣ 24`

`Δ = q∏(1 − qⁿ)²⁴`. If `a(p + 1) = 24` then `24 = a + pa`, and modulo `p` the Frobenius gives
`(1 − qⁿ)^{pa} ≡ (1 − q^{pn})^a`. So `Δ ≡ q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ = η(z)ᵃη(pz)ᵃ (mod p)`.
S48 stage 7(a) proved the case `p = 11`, `a = 2` (the newform of level 11). Here it is proved
for all six primes at once.

* `etaPairSeries p a`: the integer power series `q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ`.
* `map_deltaSeries_eq_etaPair`: **`q∏(1 − qⁿ)²⁴ = q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ` in `𝔽_p⟦q⟧`** when
  `a(p + 1) = 24`.
* `ramanujanTau_modEq_etaPair`: **`τ(n) ≡ c_n (mod p)`**, `c_n` the `n`-th coefficient of
  `η(z)ᵃη(pz)ᵃ`.
* `prime_of_add_one_dvd`: the primes with `p + 1 ∣ 24` are `2, 3, 5, 7, 11, 23`.
* `ramanujanTau_modEq_two`, `_three`, `_five`, `_seven`, `_eleven`, `_twentyThree`: the six cases,
  with `a = 8, 6, 4, 3, 2, 1`.
* `etaPairSeries_eleven`: at `p = 11` the series is S48's `eta11Series`.

S52 step 7(d) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.EtaQuotients

open TauTrack

/-- The integer power series `q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ`, the `q`-expansion of `η(z)ᵃη(pz)ᵃ` when
`a(p + 1) = 24`. -/
noncomputable def etaPairSeries (p a : ℕ) (hp : p ≠ 0) : ℤ⟦X⟧ :=
  PowerSeries.X * pentagonalSeries ℤ ^ a * (PowerSeries.expand p hp (pentagonalSeries ℤ)) ^ a

/-- **`q∏(1 − qⁿ)²⁴ = q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ` in `𝔽_p⟦q⟧`** when `a(p + 1) = 24`. -/
theorem map_deltaSeries_eq_etaPair (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    PowerSeries.map (Int.castRingHom (ZMod p)) deltaSeries =
      PowerSeries.map (Int.castRingHom (ZMod p)) (etaPairSeries p a hp.out.ne_zero) := by
  have hF : pentagonalSeries (ZMod p) ^ p =
      PowerSeries.expand p hp.out.ne_zero (pentagonalSeries (ZMod p)) := by
    have h := FiniteField.PowerSeries.expand_card (pentagonalSeries (ZMod p))
    simpa [ZMod.card] using h.symm
  have h24 : 24 = a + p * a := by
    rw [← h]
    ring
  rw [deltaSeries, etaPairSeries]
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand, map_pentagonalSeries]
  rw [← hF, ← pow_mul, mul_assoc, ← pow_add, ← h24]

/-- **`τ(n) ≡ c_n (mod p)`** for a prime `p` with `a(p + 1) = 24`, where `c_n` is the `n`-th
coefficient of `η(z)ᵃη(pz)ᵃ`. -/
theorem ramanujanTau_modEq_etaPair (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries p a hp.out.ne_zero).coeff n [ZMOD p] := by
  have h' := congrArg (PowerSeries.coeff n) (map_deltaSeries_eq_etaPair p a h)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h'
  rw [ramanujanTau_eq_coeff]
  exact (ZMod.intCast_eq_intCast_iff _ _ p).1 (by simpa using h')

/-- The primes `p` with `p + 1 ∣ 24` are `2, 3, 5, 7, 11, 23`. -/
theorem prime_of_add_one_dvd {p : ℕ} (hp : p.Prime) (h : p + 1 ∣ 24) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 23 := by
  have hle : p + 1 ≤ 24 := Nat.le_of_dvd (by norm_num) h
  have hp24 : p ≤ 23 := by omega
  interval_cases p <;> first | omega | (exfalso; revert h; decide) | (exfalso; revert hp; decide)

theorem ramanujanTau_modEq_two (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries 2 8 (by norm_num)).coeff n [ZMOD 2] :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ramanujanTau_modEq_etaPair 2 8 (by norm_num) n

theorem ramanujanTau_modEq_three (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries 3 6 (by norm_num)).coeff n [ZMOD 3] :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ramanujanTau_modEq_etaPair 3 6 (by norm_num) n

theorem ramanujanTau_modEq_five (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries 5 4 (by norm_num)).coeff n [ZMOD 5] :=
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  ramanujanTau_modEq_etaPair 5 4 (by norm_num) n

theorem ramanujanTau_modEq_seven (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries 7 3 (by norm_num)).coeff n [ZMOD 7] :=
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  ramanujanTau_modEq_etaPair 7 3 (by norm_num) n

theorem ramanujanTau_modEq_eleven (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries 11 2 (by norm_num)).coeff n [ZMOD 11] :=
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  ramanujanTau_modEq_etaPair 11 2 (by norm_num) n

/-- **`τ(n) ≡ c_n (mod 23)`**, `c_n` the coefficients of `η(z)η(23z) = q∏(1 − qⁿ)(1 − q²³ⁿ)`, a
form of weight 1. -/
theorem ramanujanTau_modEq_twentyThree (n : ℕ) :
    ramanujanTau n ≡ (etaPairSeries 23 1 (by norm_num)).coeff n [ZMOD 23] :=
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  ramanujanTau_modEq_etaPair 23 1 (by norm_num) n

/-- At `p = 11` the series is S48's `eta11Series`, the newform of level 11. -/
theorem etaPairSeries_eleven : etaPairSeries 11 2 (by norm_num) = eta11Series := by
  rw [etaPairSeries, eta11Series]
  ring

end TauTrack.EtaQuotients
