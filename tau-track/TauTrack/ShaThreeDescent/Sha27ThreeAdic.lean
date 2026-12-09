module

public import TauTrack.ShaThreeDescent.Sha27ThreeMu
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# The 3-adic place, for any Dedekind domain with fraction field `ℚ`

S56, Ш[3] batch (stage C4a). TauCeti's global Selmer theory over a number
field (`Selmer/Isogeny/Comparison.lean`, `Selmer/NumberField.lean`) indexes the finite places of `ℚ`
by `HeightOneSpectrum (𝓞 ℚ)`, while the Tamagawa numbers of the BSD statement use
`HeightOneSpectrum ℤ`; the two completions at 3 are different types. The local facts at 3 used by
the descent are therefore proved here once, for a height-one prime `v` of any Dedekind domain `R`
with fraction field `ℚ` at which `v(3) = exp (−1)`, and specialised to `placeThree`, the prime 3 of
`𝓞 ℚ`.

## Main results

* `irreducible_three_of_valued`: 3 is a uniformiser of `𝒪[ℚ_v]`.
* `eq_zero_of_mem_H0_kummerCoeff_three_of_valued`: `μ₃(ℚ_v) = 1`, read on Galois invariants.
* `natCard_quotient_three_of_valued`: `#(𝒪_v ⧸ 3) = #(R ⧸ v)`.
* `placeThree`, `valued_three_placeThree`, `natCard_quotient_placeThree`: the prime 3 of `𝓞 ℚ`, with
  `v(3) = exp (−1)` and residue field of order 3.
-/

@[expose] public section

open IsDedekindDomain TauCeti TauCeti.ContCohomology ValuativeRel NumberField
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM

section Generic

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (v : HeightOneSpectrum R) (hv : Valued.v (3 : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ))
include hv

/-- **3 is a uniformiser of the integers of `ℚ_v`.** -/
theorem irreducible_three_of_valued : Irreducible (3 : 𝒪[v.adicCompletion ℚ]) := by
  have hcoe : (((3 : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ)) = 3 := by norm_cast
  have h1 : (3 : 𝒪[v.adicCompletion ℚ]) ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] := by
    have := (v.mem_maximalIdeal_integer_pow_iff (K := ℚ)
      (x := (3 : 𝒪[v.adicCompletion ℚ])) (n := 1)).2 (by rw [hcoe, hv]; simp)
    simpa using this
  have h2 : (3 : 𝒪[v.adicCompletion ℚ]) ∉ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] ^ 2 := by
    rw [v.mem_maximalIdeal_integer_pow_iff (K := ℚ), hcoe, hv, WithZero.exp_le_exp]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.adicCompletion ℚ]
  have hm := hϖ.maximalIdeal_eq
  rw [hm, Ideal.mem_span_singleton'] at h1
  obtain ⟨y, hy⟩ := h1
  have hyu : IsUnit y := by
    by_contra hy'
    have hy2 : y ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] := hy'
    rw [hm, Ideal.mem_span_singleton'] at hy2
    obtain ⟨z, hz⟩ := hy2
    apply h2
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨z, by rw [← hy, ← hz]; ring⟩
  rw [← hy]
  exact (irreducible_isUnit_mul hyu).2 hϖ

/-- `−3` is not a square in `ℚ_v`. -/
theorem not_exists_sq_eq_neg_three_of_valued : ¬ ∃ y : v.adicCompletion ℚ, y ^ 2 = -3 := by
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  have hval : Valued.v y ^ 2 = WithZero.exp (-1 : ℤ) := by
    rw [← map_pow, hy, Valuation.map_neg, hv]
  have hne : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  rw [← WithZero.exp_log hne, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hval
  push_cast at hval
  omega

/-- The only cube root of unity in `ℚ_v` is 1. -/
theorem eq_one_of_pow_three_eq_one_of_valued {x : v.adicCompletion ℚ} (hx : x ^ 3 = 1) : x = 1 := by
  by_contra h1
  have hq : x ^ 2 + x + 1 = 0 := by
    have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  exact not_exists_sq_eq_neg_three_of_valued v hv ⟨2 * x + 1, by linear_combination 4 * hq⟩

/-- **The Galois invariants of `μ₃(ℚ_vˢ)` are trivial.** -/
theorem eq_zero_of_mem_H0_kummerCoeff_three_of_valued {x : KummerCoeff (v.adicCompletion ℚ) 3}
    (hx : x ∈ H0 (AbsoluteGaloisGroup (v.adicCompletion ℚ)) (KummerCoeff (v.adicCompletion ℚ) 3)) :
    x = 0 := by
  obtain ⟨a, ha⟩ := (mem_H0_kummerCoeff_iff 3).1 hx
  have ha1 : a = 1 := by
    apply Subtype.ext
    apply Units.ext
    apply eq_one_of_pow_three_eq_one_of_valued v hv
    have := (mem_rootsOfUnity 3 (a : (v.adicCompletion ℚ)ˣ)).1 a.property
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  rw [ha1, map_one] at ha
  exact Additive.toMul.injective ha.symm

/-- **`#(𝒪_v ⧸ 3) = #(R ⧸ v)`**: 3 is a uniformiser. -/
theorem natCard_quotient_three_of_valued :
    Nat.card (v.adicCompletionIntegers ℚ ⧸ Ideal.span {(3 : v.adicCompletionIntegers ℚ)}) =
      Nat.card (R ⧸ v.asIdeal) := by
  set e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  have hmap : Ideal.span {(3 : v.adicCompletionIntegers ℚ)} =
      (Ideal.span {(3 : 𝒪[v.adicCompletion ℚ])}).map e := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [← Nat.card_congr (Ideal.quotientEquiv _ _ e hmap).toEquiv,
    ← (irreducible_three_of_valued v hv).maximalIdeal_eq]
  change Nat.card 𝓀[v.adicCompletion ℚ] = _
  rw [← Nat.card_congr (v.residueFieldEquivAdicCompletion (K := ℚ)).toEquiv]

end Generic

/-! ### The prime 3 of `𝓞 ℚ` -/

/-- **The place 3 of `ℚ`**, as a height-one prime of `𝓞 ℚ` (the indexing of TauCeti's global
Selmer theory). -/
noncomputable def placeThree : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm (⟨3, Nat.prime_three⟩ : Nat.Primes)

theorem placeThree_asIdeal : placeThree.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} := by
  refine (Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm (R := 𝓞 ℚ)
    (⟨3, Nat.prime_three⟩ : Nat.Primes)).trans ?_
  norm_num

theorem valuation_three_placeThree : placeThree.valuation ℚ 3 = WithZero.exp (-1) := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3, placeThree.valuation_of_algebraMap]
  have h3 : (3 : 𝓞 ℚ) ≠ 0 := fun h ↦ by
    have := congrArg Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  exact placeThree.intValuation_singleton h3 placeThree_asIdeal

/-- `v(3) = exp(−1)` on the completion of `ℚ` at `placeThree`. -/
theorem valued_three_placeThree :
    Valued.v (3 : placeThree.adicCompletion ℚ) = WithZero.exp (-1) := by
  rw [← valuation_three_placeThree, ← placeThree.valuedAdicCompletion_eq_valuation',
    show (3 : ℚ) = 1 + 1 + 1 by norm_num, HeightOneSpectrum.adicCompletion.coe_add,
    HeightOneSpectrum.adicCompletion.coe_add, HeightOneSpectrum.adicCompletion.coe_one]
  norm_num

/-- The residue field of `𝓞 ℚ` at 3 has three elements. -/
theorem natCard_quotient_placeThree : Nat.card (𝓞 ℚ ⧸ placeThree.asIdeal) = 3 := by
  have hmap : Ideal.span {(3 : ℤ)} = placeThree.asIdeal.map Rat.ringOfIntegersEquiv := by
    rw [placeThree_asIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [Nat.card_congr (Ideal.quotientEquiv _ _ Rat.ringOfIntegersEquiv hmap).toEquiv,
    Nat.card_congr (Int.quotientSpanEquivZMod 3).toEquiv, Nat.card_zmod]
  rfl

/-- `#(𝒪_3 ⧸ 3) = 3` at `placeThree`. -/
theorem natCard_quotient_three_placeThree :
    Nat.card (placeThree.adicCompletionIntegers ℚ ⧸
      Ideal.span {(3 : placeThree.adicCompletionIntegers ℚ)}) = 3 := by
  rw [natCard_quotient_three_of_valued placeThree valued_three_placeThree, natCard_quotient_placeThree]

end TauTrack.ShaThreeDescent.Sha27Three
