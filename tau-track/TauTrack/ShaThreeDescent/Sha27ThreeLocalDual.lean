module

public import TauTrack.ShaThreeDescent.Sha27ThreeDualKernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Local

/-!
# The local condition of `φ̂` at 3 is trivial

S56, Ш[3] batch (stage C3d). TauCeti's product formula at a finite place
(`natCard_localCondition_selmerStructure_mul_natCard_localCondition_dual`, after Cassels),

`#H¹_φ(ℚ₃) · #H¹_φ̂(ℚ₃) = #E(ℚ₃)[φ] · #E'(ℚ₃)[φ̂] · #(ℤ₃ ⧸ 3ℤ₃)`,

reads `9 · #H¹_φ̂(ℚ₃) = 3 · 1 · 3` with the numbers of the earlier stages: `#H¹_φ(ℚ₃) = [E'(ℚ₃) : φE(ℚ₃)]
= 3 · #E(ℚ₃)[φ]` (Kummer ratio 3, `index_range_phi27_primeThree`), `#E(ℚ₃)[φ] = 3`
(`natCard_ker_phi27_map`), `E'(ℚ₃)[φ̂] = 0` (`ker_dual_phi27_primeThree_eq_bot`), and `#(ℤ₃ ⧸ 3) = 3`.
So **the local condition of the `φ̂`-Selmer structure at 3 is trivial**: a class of `Sel_φ̂` is
locally trivial at 3.

## Main results

* `natCard_quotient_three_adicCompletionIntegers`: `#(ℤ₃ ⧸ 3ℤ₃) = 3`.
* `natCard_localCondition_dual_phi27_primeThree`: `#H¹_φ̂(ℚ₃) = 1`.
* `natCard_localCondition_phi27_primeThree`: `#H¹_φ(ℚ₃) = 9`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti TauCeti.ContCohomology ValuativeRel

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

/-- **`#(ℤ₃ ⧸ 3ℤ₃) = 3`**: 3 is a uniformiser (`irreducible_three_integer`) and the residue field is
`ℤ ⧸ 3`. -/
theorem natCard_quotient_three_adicCompletionIntegers :
    Nat.card (primeThree.adicCompletionIntegers ℚ ⧸
      Ideal.span {(3 : primeThree.adicCompletionIntegers ℚ)}) = 3 := by
  set e := primeThree.integerEquivAdicCompletionIntegers (K := ℚ)
  have hmap : Ideal.span {(3 : primeThree.adicCompletionIntegers ℚ)} =
      (Ideal.span {(3 : 𝒪[primeThree.adicCompletion ℚ])}).map e := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [← Nat.card_congr (Ideal.quotientEquiv _ _ e hmap).toEquiv,
    ← irreducible_three_integer.maximalIdeal_eq]
  change Nat.card 𝓀[primeThree.adicCompletion ℚ] = 3
  rw [← Nat.card_congr (primeThree.residueFieldEquivAdicCompletion (K := ℚ)).toEquiv,
    primeThree_asIdeal, Nat.card_congr (Int.quotientSpanEquivZMod 3).toEquiv, Nat.card_zmod]
  rfl

/- TauCeti's Selmer structures are stated over a general field `K`; at `K = ℚ` the algebra structures
on the completions and separable closures that they carry are the general ones, not `ℚ`'s default
`DivisionRing.toRatAlgebra`. Switching the default off here makes the statements below elaborate to
TauCeti's form. -/
attribute [-instance] DivisionRing.toRatAlgebra

variable [∀ v : HeightOneSpectrum ℤ, DecidableEq (v.adicCompletion ℚ)]
  (τ : ∀ v : HeightOneSpectrum ℤ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))

/-- **`#H¹_φ(ℚ₃) = 9`**: the local condition of `Sel_φ` at 3 is the index `[E'(ℚ₃) : φE(ℚ₃)] = 3 · 3`. -/
theorem natCard_localCondition_phi27_primeThree :
    Nat.card ((phi27.selmerStructure τ).localCondition primeThree) = 9 := by
  have hφ : (phi27.degree : ℚ) ≠ 0 := by rw [degree_phi27]; norm_num
  have := (phi27.isSeparable_dual_and_self_iff.2 hφ).2
  rw [Isogeny.natCard_localCondition_selmerStructure phi27 τ primeThree]
  have h := index_range_phi27_primeThree
  rw [natCard_ker_phi27_map] at h
  exact h

/-- **`#H¹_φ̂(ℚ₃) = 1`**: the local condition of `Sel_φ̂` at 3 is trivial. -/
theorem natCard_localCondition_dual_phi27_primeThree :
    Nat.card ((phi27.dual.selmerStructure τ).localCondition primeThree) = 1 := by
  have hφ : (phi27.degree : ℚ) ≠ 0 := by rw [degree_phi27]; norm_num
  have h := Isogeny.natCard_localCondition_selmerStructure_mul_natCard_localCondition_dual ℤ phi27
    τ hφ primeThree
  have hk1 : Nat.card (Hom.ofIsogeny
      (phi27.baseChange (primeThree.adicCompletion ℚ))).pointMapHom.ker = 3 :=
    natCard_ker_phi27_map _
  have e : phi27.dual.baseChange (primeThree.adicCompletion ℚ) =
      (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ))).dual := Isogeny.dual_map _ _
  have hk2 : Nat.card (Hom.ofIsogeny
      (phi27.dual.baseChange (primeThree.adicCompletion ℚ))).pointMapHom.ker = 1 := by
    rw [e]
    exact natCard_ker_dual_phi27_primeThree
  rw [natCard_localCondition_phi27_primeThree, hk1, hk2, degree_phi27, Nat.cast_ofNat,
    natCard_quotient_three_adicCompletionIntegers] at h
  omega

end TauTrack.ShaThreeDescent.Sha27Three
