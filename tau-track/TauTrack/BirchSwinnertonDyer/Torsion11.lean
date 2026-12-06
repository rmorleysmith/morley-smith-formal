module

public import TauTrack.ElevenFive.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import Mathlib.Tactic

/-!
# The rational torsion of 11a1 has order 5

`E : y² + y = x³ − x² − 10x − 20` over `ℚ` (TauCeti's `curve11a2`).

* `card_point_curve11a2_zmod_three`: **`E` has 5 points over `𝔽₃`** (four affine points and the point at infinity;
  counted by the kernel).
* `natCast_notMem_span_three_pow`: for every prime `p`, `p ∉ (3)^{p−1}`: the ramification condition under which
  reduction modulo 3 is injective on the whole torsion subgroup.
* `card_torsion_dvd_five`: the order of the torsion subgroup of `E(ℚ)` divides 5 (TauCeti's
  `card_torsion_dvd_card_reduction` at the prime 3, where `Δ = −11⁵` is a unit).
* `five_dvd_card_torsion`: 5 divides it: `(5, 5)` has order 5 (S35).
* `card_torsion_curve11a2`: **`#E(ℚ)_tors = 5`.**

S48 stage 12(b) (`docs/batches/S48-progress.md`). It removes the torsion input of stage 12(a).
-/

@[expose] public section

open WeierstrassCurve Affine IsDedekindDomain IsLocalRing TauCeti.WorkedExamples

namespace TauTrack.BirchSwinnertonDyer

instance isElliptic_curve11a2_zmod_three : (curve11a2.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]
  decide

/-- **11a1 has 5 points over `𝔽₃`**, including the point at infinity. -/
theorem card_point_curve11a2_zmod_three :
    Nat.card (curve11a2.map (Int.castRingHom (ZMod 3))).toAffine.Point = 5 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod 3 × ZMod 3 ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 10 * xy.1 - 20)
      fun xy ↦ by rw [← algebraMap_int_eq]; exact equation_curve11a2_iff xy.1 xy.2),
    Nat.card_eq_fintype_card]
  decide

/-- For every prime `p`, `p ∉ (3)^{p−1}`. -/
theorem natCast_notMem_span_three_pow (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∉ Ideal.span {(3 : ℤ)} ^ (p - 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  have h1 : (3 : ℤ) ^ (p - 1) ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) h
  have h2 : p < 3 ^ (p - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    have hk : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one hp
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) hk
    simp only [Nat.add_sub_cancel]
    omega
  have h2' : (p : ℤ) < 3 ^ (p - 1) := by exact_mod_cast h2
  omega

/-- The order of the torsion subgroup of `E(ℚ)` divides 5: reduction modulo 3 is injective on it. -/
theorem card_torsion_dvd_five :
    Nat.card (AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point) ∣ 5 := by
  classical
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))
  have hv : v.asIdeal = Ideal.span {(3 : ℤ)} := rfl
  have := curve11a2.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [Δ_curve11a2, hv, Ideal.mem_span_singleton]; norm_num)
  have hdvd := Point.card_torsion_dvd_card_reduction (W := (curve11a2.baseChange ℚ).toAffine) v
    (fun p hp => by rw [hv]; exact natCast_notMem_span_three_pow p hp)
  rwa [curve11a2.card_point_reduction_baseChange v 3 hv, card_point_curve11a2_zmod_three] at hdvd

/-- 5 divides the order of the torsion subgroup: `(5, 5)` has order 5. -/
theorem five_dvd_card_torsion :
    5 ∣ Nat.card (AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point) := by
  classical
  have h11 : (11 : ℚ) ≠ 0 := by norm_num
  have hord := TauTrack.ElevenFive.addOrderOf_P h11
  have hmem : TauTrack.ElevenFive.P11 h11 ∈ AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point := by
    rw [AddCommGroup.mem_torsion]
    exact addOrderOf_pos_iff.1 (by rw [hord]; norm_num)
  have h := addOrderOf_dvd_natCard
    (⟨TauTrack.ElevenFive.P11 h11, hmem⟩ : AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point)
  rwa [← AddSubgroup.addOrderOf_coe, hord] at h

/-- **The torsion subgroup of `E(ℚ)` has order 5**, for the curve 11a1. -/
theorem card_torsion_curve11a2 :
    Nat.card (AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point) = 5 :=
  Nat.dvd_antisymm card_torsion_dvd_five five_dvd_card_torsion

end TauTrack.BirchSwinnertonDyer
