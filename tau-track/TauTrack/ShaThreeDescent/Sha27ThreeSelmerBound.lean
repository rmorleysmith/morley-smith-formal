module

public import TauTrack.ShaThreeDescent.Sha27ThreeStrictZero
public import TauTrack.ShaThreeDescent.Sha27ThreeRelaxedReal
public import TauTrack.ShaThreeDescent.Sha27ThreeLocalPlace
public import TauTrack.ShaThreeDescent.Sha27ThreeSelmerDual
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Comparison

/-!
# `#Sel_φ ≤ 3`

S56, Ш[3] batch (stage F). TauCeti's orthogonality bound
(`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`, `Selmer/Isogeny/Comparison.lean`;
the Greenberg–Wiles comparison in the form of an inequality), applied to `φ̂ = phi27.dual` and
`S = {3}`, reads

  `[Sel_φ̂^{3} : Sel_φ̂] · [Sel_φ : Sel_φ,{3}] ≤ [H¹(ℚ₃, E'[φ̂]) : H¹_φ̂(ℚ₃)]`,

since the dual of `φ̂` is `φ` (TauCeti `Isogeny.dual_dual`). The numbers:

* `Sel_φ̂ = 0` (stage D) and `#Sel_φ̂^{3} = 3` (stage B2c), so the first factor is 3;
* `Sel_φ,{3} = 0` (stage E4), so the second factor is `#Sel_φ`;
* `#H¹(ℚ₃, E'[φ̂]) = 9` and `H¹_φ̂(ℚ₃) = 0` (stage C4c), so the right side is 9.

Hence `3 · #Sel_φ ≤ 9`. The picture: relaxing the `φ̂`-condition at 3 gains the one class `x₃ = [3]`
(and its double), and duality makes the `φ`-side pay for it; the local budget at 3 is 9 = 3 · 3, so
`Sel_φ` has room for at most three classes, which the three rational points of `E'(ℚ) ≅ ℤ/3` will fill
(stage G).

## Main results

* `natCard_selmerGroup_phi27_le`: **`#Sel_φ ≤ 3`**.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`#Sel_φ ≤ 3`** for `φ = phi27 : 27a3 → 27a1`. -/
theorem natCard_selmerGroup_phi27_le : Nat.card (phi27.selmerGroup τ) ≤ 3 := by
  classical
  have h := relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le phi27.dual τ
    ({Sum.inl placeThree} : Finset (GlobalNumberFields.Place ℚ))
  have hS : (({Sum.inl placeThree} : Finset (GlobalNumberFields.Place ℚ)) : Set (GlobalNumberFields.Place ℚ)) =
      Sum.inl '' ({placeThree} : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [Finset.prod_singleton, hS] at h
  erw [index_localKummerCondition_dual_phi27_placeThree] at h
  rw [Isogeny.dual_dual, selmerGroup_dual_phi27_eq_bot, AddSubgroup.relIndex_bot_left] at h
  have hs : ((phi27.selmerStructure τ).strictAt
      (Sum.inl '' ({placeThree} : Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup = ⊥ :=
    strictSelmer_eq_bot τ
  rw [hs, AddSubgroup.relIndex_bot_left] at h
  have h3 : Nat.card (relaxedSelmerDual τ) = 3 := natCard_relaxedSelmerDual τ
  rw [h3] at h
  omega

end TauTrack.ShaThreeDescent.Sha27Three
