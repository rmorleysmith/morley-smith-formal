module

public import TauTrack.ShaThreeDescent.Sha27ThreeTamagawaPlace
public import TauTrack.ShaThreeDescent.Sha27ThreeDualKernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Annihilator
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness
public import TauCeti.NumberTheory.LocalField.RatCompletion

/-!
# The local conditions of `φ` and `φ̂` at the place 3 of `𝓞 ℚ`

S56, Ш[3] batch (stage C4c). Over `ℚ₃ = placeThree.adicCompletion ℚ` (the
completion that TauCeti's global Selmer groups use), with `φ = phi27 : E → E'` of degree 3:

* `#E(ℚ₃)[φ] = 3` (C3a) and the Kummer ratio is 3 (C4b), so `[E'(ℚ₃) : φE(ℚ₃)] = 9`;
* `E'(ℚ₃)[φ̂] = 0` (C3c, with `μ₃(ℚ₃) = 1` from C4a), and the local product formula
  (TauCeti `Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul`, after Cassels)
  `9 · [E(ℚ₃) : φ̂E'(ℚ₃)] = 3 · 1 · #(ℤ₃ ⧸ 3)` gives `[E(ℚ₃) : φ̂E'(ℚ₃)] = 1`;
* the local condition `H¹_φ̂(ℚ₃)`, the Kummer image of `φ̂`, is therefore trivial, and by local Tate
  duality (TauCeti `natCard_localKummerCondition_mul_dual_eq_natCard_H1`, Milne I.2)
  `#H¹(ℚ₃, E'[φ̂]) = #H¹_φ̂ · #H¹_φ = 1 · 9`, so **`[H¹(ℚ₃, E'[φ̂]) : H¹_φ̂(ℚ₃)] = 9`**, the local factor
  of TauCeti's orthogonality bound for `φ̂` at 3 (stage F).

## Main results

* `index_range_phi27_placeThree`: `[E'(ℚ₃) : φE(ℚ₃)] = 9`.
* `index_range_dual_phi27_placeThree`: `[E(ℚ₃) : φ̂E'(ℚ₃)] = 1`.
* `natCard_localKummerCondition_phi27_placeThree`: `#H¹_φ(ℚ₃) = 9`.
* `natCard_localKummerCondition_dual_phi27_placeThree`: `#H¹_φ̂(ℚ₃) = 1`.
* `natCard_H1_dual_phi27_placeThree`: `#H¹(ℚ₃, E'[φ̂]) = 9`.
* `index_localKummerCondition_dual_phi27_placeThree`: `[H¹(ℚ₃, E'[φ̂]) : H¹_φ̂(ℚ₃)] = 9`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

variable [DecidableEq (placeThree.adicCompletion ℚ)]

theorem natCard_ker_phi27_placeThree :
    Nat.card (Hom.ofIsogeny (phi27.baseChange (placeThree.adicCompletion ℚ))).pointMapHom.ker = 3 :=
  natCard_ker_phi27_map _

omit [DecidableEq (placeThree.adicCompletion ℚ)] in
theorem dual_baseChange_phi27 (L : Type*) [Field L] [Algebra ℚ L] :
    phi27.dual.baseChange L = (phi27.baseChange L).dual :=
  Isogeny.dual_map _ _

omit [DecidableEq (placeThree.adicCompletion ℚ)] in
theorem degree_baseChange_phi27 (L : Type*) [Field L] [Algebra ℚ L] :
    (phi27.baseChange L).degree = 3 :=
  (Isogeny.degree_map phi27 _).trans degree_phi27

omit [DecidableEq (placeThree.adicCompletion ℚ)] in
theorem degree_baseChange_dual_phi27 (L : Type*) [Field L] [Algebra ℚ L] :
    (phi27.dual.baseChange L).degree = 3 :=
  (Isogeny.degree_map phi27.dual _).trans ((Isogeny.degree_dual phi27).trans degree_phi27)

/-- **`E'(ℚ₃)[φ̂] = 0`** at `placeThree`. -/
theorem natCard_ker_dual_phi27_placeThree :
    Nat.card (Hom.ofIsogeny
      (phi27.dual.baseChange (placeThree.adicCompletion ℚ))).pointMapHom.ker = 1 := by
  rw [dual_baseChange_phi27]
  have h := ker_dual_phi27_map_eq_bot (placeThree.adicCompletion ℚ) fun _ hx ↦
    eq_zero_of_mem_H0_kummerCoeff_three_of_valued placeThree valued_three_placeThree hx
  have h' : (Hom.ofIsogeny (phi27.baseChange (placeThree.adicCompletion ℚ)).dual).pointMapHom.ker =
      ⊥ := h
  rw [h', AddSubgroup.card_bot]

/-- **`[E'(ℚ₃) : φE(ℚ₃)] = 9`** at `placeThree`. -/
theorem index_range_phi27_placeThree :
    (Hom.ofIsogeny (phi27.baseChange (placeThree.adicCompletion ℚ))).pointMapHom.range.index = 9 := by
  have h := finiteKummerRatio_phi27_placeThree
  rw [Isogeny.finiteKummerRatio_def phi27 placeThree, Isogeny.kummerRatio_def] at h
  have hk : Nat.card (Hom.ofIsogeny (phi27.map (algebraMap ℚ (placeThree.adicCompletion ℚ)))).pointMapHom.ker
      = 3 := natCard_ker_phi27_placeThree
  rw [hk, div_eq_iff (by norm_num)] at h
  have h9 : ((Hom.ofIsogeny (phi27.map (algebraMap ℚ (placeThree.adicCompletion ℚ)))).pointMapHom.range.index
      : ℚ) = 9 := by rw [h]; norm_num
  exact_mod_cast h9

/-- **`[E(ℚ₃) : φ̂E'(ℚ₃)] = 1`** at `placeThree`, from the local product formula. -/
theorem index_range_dual_phi27_placeThree :
    (Hom.ofIsogeny
      (phi27.dual.baseChange (placeThree.adicCompletion ℚ))).pointMapHom.range.index = 1 := by
  set f := Hom.ofIsogeny (phi27.baseChange (placeThree.adicCompletion ℚ))
  have hd : f.degree = 3 := by
    rw [Hom.degree_ofIsogeny]; exact degree_baseChange_phi27 _
  have hdeg : (f.degree : 𝓞 ℚ) ≠ 0 := by
    rw [hd]
    intro h
    have := congrArg Rat.ringOfIntegersEquiv h
    rw [map_natCast, map_zero] at this
    norm_num at this
  have h := Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul placeThree hdeg
  have hdual : Hom.ofIsogeny (phi27.dual.baseChange (placeThree.adicCompletion ℚ)) = f.dual := by
    rw [Hom.dual_ofIsogeny, dual_baseChange_phi27]
  have hk2 : Nat.card f.dual.pointMapHom.ker = 1 := by
    rw [← hdual]; exact natCard_ker_dual_phi27_placeThree
  have hq : Nat.card (placeThree.adicCompletionIntegers ℚ ⧸
      Ideal.span {(f.degree : placeThree.adicCompletionIntegers ℚ)}) = 3 := by
    rw [hd, Nat.cast_ofNat]; exact natCard_quotient_three_placeThree
  rw [index_range_phi27_placeThree, natCard_ker_phi27_placeThree, hk2, hq] at h
  rw [hdual]
  omega

/-- **`#H¹_φ(ℚ₃) = 9`**: the Kummer image of `φ` at `placeThree`. -/
theorem natCard_localKummerCondition_phi27_placeThree :
    Nat.card (phi27.baseChange (placeThree.adicCompletion ℚ)).localKummerCondition = 9 := by
  have hφ : ((phi27.baseChange (placeThree.adicCompletion ℚ)).degree :
      placeThree.adicCompletion ℚ) ≠ 0 := by rw [degree_baseChange_phi27]; norm_num
  have := ((phi27.baseChange (placeThree.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2 hφ).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap, index_range_phi27_placeThree]

/-- **`#H¹_φ̂(ℚ₃) = 1`**: the Kummer image of `φ̂` at `placeThree` is trivial. -/
theorem natCard_localKummerCondition_dual_phi27_placeThree :
    Nat.card (phi27.dual.baseChange (placeThree.adicCompletion ℚ)).localKummerCondition = 1 := by
  have hφ : ((phi27.dual.baseChange (placeThree.adicCompletion ℚ)).degree :
      placeThree.adicCompletion ℚ) ≠ 0 := by
    rw [degree_baseChange_dual_phi27]; norm_num
  have := ((phi27.dual.baseChange (placeThree.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2 hφ).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap, index_range_dual_phi27_placeThree]

/-- **`#H¹(ℚ₃, E'[φ̂]) = 9`**, by local Tate duality: `#H¹_φ̂ · #H¹_φ = #H¹(ℚ₃, E'[φ̂])`. -/
theorem natCard_H1_dual_phi27_placeThree :
    Nat.card (H1 (AbsoluteGaloisGroup (placeThree.adicCompletion ℚ))
      (Hom.ofIsogeny (phi27.dual.baseChange (placeThree.adicCompletion ℚ))).KerCoeff) = 9 := by
  have h := natCard_localKummerCondition_mul_dual_eq_natCard_H1
    (Rat.HeightOneSpectrum.natGenerator placeThree)
    (phi27.dual.baseChange (placeThree.adicCompletion ℚ))
  have hdd : (phi27.dual.baseChange (placeThree.adicCompletion ℚ)).dual =
      phi27.baseChange (placeThree.adicCompletion ℚ) := by
    rw [dual_baseChange_phi27, Isogeny.dual_dual]
  rw [hdd, natCard_localKummerCondition_dual_phi27_placeThree,
    natCard_localKummerCondition_phi27_placeThree] at h
  omega

/-- **`[H¹(ℚ₃, E'[φ̂]) : H¹_φ̂(ℚ₃)] = 9`**: the local factor of the orthogonality bound for `φ̂` at 3. -/
theorem index_localKummerCondition_dual_phi27_placeThree :
    (phi27.dual.baseChange (placeThree.adicCompletion ℚ)).localKummerCondition.index = 9 := by
  have h := (phi27.dual.baseChange (placeThree.adicCompletion ℚ)).localKummerCondition.card_mul_index
  rw [natCard_localKummerCondition_dual_phi27_placeThree, natCard_H1_dual_phi27_placeThree] at h
  omega

end TauTrack.ShaThreeDescent.Sha27Three
