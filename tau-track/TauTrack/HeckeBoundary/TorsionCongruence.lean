module

public import TauTrack.ElevenFive.Torsion
public import TauTrack.ElevenFive.Congruence
public import TauTrack.CMCurves.Eta32Form
public import TauTrack.CMCurves.KunnethTrace16
public import TauTrack.CMCurves.Gauss27

/-!
# Hecke on the boundary: `a_p ≡ 1 + p` modulo the torsion

The Hecke recursion `x(p^{k+1}) = t_p·x(p^k) − p·x(p^{k−1})` has `t_p = 1 + p` on the boundary (the
Eisenstein series) and `t_p = a_p` in the bulk (the cusp form, the curve). Modulo the order of the
torsion visible at the cusps the two agree.

Level 11 (the torsion is `ℤ/5`):
* `modularity_mod_five`: **`a_p(11a1) ≡ a_p(η(z)²η(11z)²) (mod 5)` for every prime `p ≠ 11`, with no
  modularity input.** Each side is `≡ 1 + p` (`ElevenFive/Torsion.lean`, `ElevenFive/Congruence.lean`).
* `frobenius_poly_mod_five`: `X² − a_pX + p ≡ (X − 1)(X − p) (mod 5)`.

Level 32 (`E_i : y² = x³ − x`; cuspidal group of order 4, by `scripts/numerics/s54_cusp_torsion.py`):
* `four_dvd_sub_frobeniusTrace_curve32`, `eight_dvd_sub_frobeniusTrace_curve32`: `4 ∣ p + 1 − a_p` for every odd prime, and
  `8 ∣` when `p ≡ 1 (mod 4)`.
* `coeff_eta32Series_modEq`: `c_p(η(4z)²η(8z)²) ≡ 1 + p (mod 4)`.

Level 27 (`y² + y = x³`; cuspidal group of order 3, by the same script):
* `three_dvd_sub_frobeniusTrace_curve27`, `nine_dvd_sub_frobeniusTrace_curve27`: `3 ∣ p + 1 − a_p` for every prime `p ≠ 3`, and
  `9 ∣` when `p ≡ 1 (mod 3)`.

The Hodge side:
* `coeff_eta16Series_modEq`: **`c_p(η(4z)⁶) ≡ 2p (mod 16)`** for `p ≡ 1 (mod 4)`. Modulo 16 the
  transcendental part of `H²(E_i × E_i)` has the Frobenius trace of two more algebraic classes.

Levels 32 and 27 and the Hodge side follow from Gauss's theorems for `y² = x³ − x` (`gauss32`,
`CMCurves/Gauss32.lean`) and for `y² + y = x³` (`gauss27`, `CMCurves/Gauss27.lean`). At prime level
the congruence of a cusp form with the Eisenstein series modulo the order of the cuspidal group
belongs to Mazur's Eisenstein ideal (the unpublished plan of S55, §5; reference in `Manin/Level11Order.lean`,
from memory).

S55 steps 1, 2 and 5 (the unpublished plan of S55).
-/

@[expose] public section

open PowerSeries

namespace TauTrack.HeckeBoundary

open TauTrack TauTrack.ElevenFive TauTrack.CMCurves

/-- **Modularity of 11a1 modulo 5, with no input.** -/
theorem modularity_mod_five {p : ℕ} [hp : Fact p.Prime] (h11 : p ≠ 11) :
    (E11 (ZMod p)).frobeniusTrace ≡ newform11 p [ZMOD 5] :=
  (frobeniusTrace_zmod_modEq h11).trans (newform11_prime_modEq hp.out h11).symm

/-- `X² − a_pX + p ≡ (X − 1)(X − p) (mod 5)` for the newform of level 11. -/
theorem frobenius_poly_mod_five {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) (x : ℤ) :
    x ^ 2 - newform11 p * x + p ≡ (x - 1) * (x - p) [ZMOD 5] := by
  have h := newform11_prime_modEq hp h11
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨-(c * x), by linear_combination (-x) * hc⟩

/-! ### Level 32 -/

theorem eight_dvd_sub_frobeniusTrace_curve32 {p : ℕ} [Fact p.Prime] (h : p % 4 = 1) :
    (8 : ℤ) ∣ p + 1 - (curve32 (ZMod p)).frobeniusTrace := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨m, k, ha, hq, ⟨w, hw⟩⟩ := gauss32 (F := ZMod p) (by rw [hcard]; omega)
  rw [hcard] at hq
  rw [ha, hq]
  exact ⟨k ^ 2 + 2 * k * w + 2 * w ^ 2, by
    have hm : m = 2 * k + 4 * w - 1 := by linarith
    rw [hm]; ring⟩

theorem four_dvd_sub_frobeniusTrace_curve32 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (4 : ℤ) ∣ p + 1 - (curve32 (ZMod p)).frobeniusTrace := by
  have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  rcases Nat.lt_or_ge (p % 4) 2 with h1 | h3
  · exact (show (4 : ℤ) ∣ 8 by norm_num).trans (eight_dvd_sub_frobeniusTrace_curve32 (by omega))
  · have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have h0 : (curve32 (ZMod p)).frobeniusTrace = 0 := by
      refine WeierstrassCurve.frobeniusTrace_eq_zero_of_b₂_eq_zero_of_b₆_eq_zero _ ?_
        (by simp [curve32, WeierstrassCurve.b₂]) (by simp [curve32, WeierstrassCurve.b₆])
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      omega
    rw [h0]
    omega

/-- `c_p(η(4z)²η(8z)²) ≡ 1 + p (mod 4)`: the eta quotient obeys the boundary recursion modulo 4. -/
theorem coeff_eta32Series_modEq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    coeff p eta32Series ≡ 1 + p [ZMOD 4] := by
  rw [← frobeniusTrace_curve32_eq_coeff, Int.modEq_iff_dvd]
  have h := four_dvd_sub_frobeniusTrace_curve32 hp2
  have e : (1 : ℤ) + p - (curve32 (ZMod p)).frobeniusTrace =
      p + 1 - (curve32 (ZMod p)).frobeniusTrace := by ring
  rw [e]
  exact h

/-! ### Level 27 -/

theorem nine_dvd_sub_frobeniusTrace_curve27 {p : ℕ} [Fact p.Prime] (h : p % 3 = 1) :
    (9 : ℤ) ∣ p + 1 - (curve27 (ZMod p)).frobeniusTrace := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨d, hd, ⟨t, ht⟩⟩ := gauss27 (F := ZMod p) (by rw [hcard]; omega)
  rw [hcard] at hd
  have h4 : 4 * ((p : ℤ) + 1 - (curve27 (ZMod p)).frobeniusTrace) = 9 * (t ^ 2 + 3 * d ^ 2) := by
    have ha : (curve27 (ZMod p)).frobeniusTrace = 3 * t + 2 := by linarith
    rw [ha] at hd ⊢
    linear_combination hd
  omega

theorem three_dvd_sub_frobeniusTrace_curve27 {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    (3 : ℤ) ∣ p + 1 - (curve27 (ZMod p)).frobeniusTrace := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hmod : p % 3 ≠ 0 := fun h0 ↦ hp3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  rcases Nat.lt_or_ge (p % 3) 2 with h1 | h2
  · exact (show (3 : ℤ) ∣ 9 by norm_num).trans (nine_dvd_sub_frobeniusTrace_curve27 (by omega))
  · have h0 : (curve27 (ZMod p)).frobeniusTrace = 0 :=
      frobeniusTrace_curve27_of_not_dvd (by rw [hcard]; omega)
    rw [h0]
    omega

/-! ### The Hodge side -/

/-- **`c_p(η(4z)⁶) ≡ 2p (mod 16)`** for a prime `p ≡ 1 (mod 4)`. -/
theorem coeff_eta16Series_modEq {p : ℕ} [hp : Fact p.Prime] (h : p % 4 = 1) :
    coeff p eta16Series ≡ 2 * p [ZMOD 16] := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨m, k, -, hq, ⟨w, hw⟩⟩ := gauss32 (F := ZMod p) (by rw [hcard]; omega)
  rw [hcard] at hq
  have hm : Odd m := ⟨k + 2 * w - 1, by linarith⟩
  rw [coeff_eta16Series_prime hp.out hq hm, Int.modEq_iff_dvd]
  exact ⟨k ^ 2, by rw [hq]; ring⟩

end TauTrack.HeckeBoundary
