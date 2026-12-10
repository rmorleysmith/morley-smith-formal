module

public import TauTrack.ParityDescent.Descent27Local
public import TauTrack.Descent.ShaTwo
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# `Ш(27a3)[2] = 0`

For the model `W : y² = x³ + 1/4` of 27a3 (`y² + y = x³`):

* S52 (`ParityDescent/Rank27.lean`) put every 2-Selmer class in `A(∅, 2)`, of order 4, and showed that a class
  there of square norm is `1` or `[η]`, `η = −(1 + 2T)` (`eq_one_or_eq_cubeEta`);
* `[η]` fails the local condition at the completion `ℚ₂` (`cubeEta_notMem_localCondition`, the
  valuation argument of `ParityDescent/Descent27Valuation.lean`);
* so **`Sel₂(W/ℚ) = 1`** (`selmerGroup₂_curve27a3Model_eq_bot`), for any family of auxiliary local
  conditions; and with `E(ℚ)/2E(ℚ) = 1` (S52) the 2-descent identity of S51
  (`ShaTwo.sha_torsionBy_two_eq_bot`) gives **`Ш(W/ℚ)[2] = 0`** (`sha_torsionBy_two_curve27a3Model`).

S56, the 2-descent of 27a3 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.ParityDescent (curve27a3Model cubeEta)
open scoped NumberField

namespace TauTrack.ParityDescent.Descent27

/-- The place `2` of `ℚ`, as a height-one prime of `𝓞 ℚ`. -/
noncomputable def placeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)

theorem valuation_two_placeTwo : placeTwo.valuation ℚ 2 = WithZero.exp (-1) := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, placeTwo.valuation_of_algebraMap]
  refine placeTwo.intValuation_singleton two_ne_zero ?_
  refine (Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ)
    (⟨2, Nat.prime_two⟩ : Nat.Primes)).trans ?_
  norm_num

/-- `v(2) = exp(−1)` on the completion `ℚ₂`. -/
theorem valued_two_placeTwo :
    Valued.v (2 : placeTwo.adicCompletion ℚ) = WithZero.exp (-1) := by
  rw [← valuation_two_placeTwo, ← placeTwo.valuedAdicCompletion_eq_valuation',
    show (2 : ℚ) = 1 + 1 by norm_num, HeightOneSpectrum.adicCompletion.coe_add,
    HeightOneSpectrum.adicCompletion.coe_one, one_add_one_eq_two]

open scoped Classical in
/-- **`Sel₂ = 1`** for the model of 27a3, whatever the auxiliary local conditions. -/
theorem selmerGroup₂_curve27a3Model_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve27a3Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (curve27a3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  rcases TauTrack.ParityDescent.eq_one_or_eq_cubeEta
    (TauTrack.ParityDescent.selmerGroup₂_curve27a3Model_le_selmerGroupA_empty Loc hm) hm'.1 with h | h
  · exact h
  · have h2 := hm'.2.1 placeTwo
    rw [h] at h2
    exact absurd h2 (@cubeEta_notMem_localCondition (placeTwo.adicCompletion ℚ) _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo) Valued.v valued_two_placeTwo)

/-- `2^rank · #E(ℚ)[2] = 1` for the model, whichever decidable equality the group law uses. -/
theorem pow_finrank_mul_card_ker_curve27a3Model [inst : DecidableEq ℚ] :
    2 ^ finrank ℤ curve27a3Model.toAffine.Point *
      Nat.card (nsmulAddMonoidHom (α := curve27a3Model.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG curve27a3Model.toAffine.Point :=
    fg_point_of_numberField (W := curve27a3Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve27a3Model.toAffine.card_range_μ
  rw [@TauTrack.ParityDescent.range_μ_curve27a3Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact h.symm

/-- **`Ш(27a3)[2] = 0`**, for the short model `y² = x³ + 1/4`: `#Sel₂ = 1 = 2⁰ · 1`. -/
theorem sha_torsionBy_two_curve27a3Model : AddSubgroup.torsionBy curve27a3Model.sha 2 = ⊥ := by
  refine TauTrack.Descent.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_curve27a3Model_eq_bot, Subgroup.card_bot, pow_finrank_mul_card_ker_curve27a3Model]

end TauTrack.ParityDescent.Descent27
