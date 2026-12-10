module

public import TauTrack.ShaThreeDescent.Sha27ThreeLocal
public import TauTrack.ShaThreeDescent.Sha27ThreeAdic
import TauCeti.Data.Nat.Prime.IntCast

/-!
# The Kummer ratio of `φ : 27a3 → 27a1` at the place 3 of `𝓞 ℚ`

S56, Ш[3] batch (stage C4b). TauCeti's global Selmer groups and Ш are indexed
by the places of `ℚ` as a number field, whose finite places are the height-one primes of `𝓞 ℚ`.
Stages C1–C2 computed the Tamagawa numbers and the Kummer ratio at `primeThree`, the prime 3 of `ℤ`;
here the same Tate-algorithm computations are run at any height-one prime `v` of any Dedekind domain
`R` with fraction field `ℚ` at which 3 is a uniformiser of the completed integers, and then
specialised to `placeThree : HeightOneSpectrum (𝓞 ℚ)` (`ShaThreeDescent/Sha27ThreeAdic.lean`).

## Main results

* `tamagawaNumberAt_curve27_of_irreducible`: `c_v(27a3) = 1` (type `II`, equation
  `y² + 3y = x³ − 3x² + 3x − 3`).
* `tamagawaNumberAt_curve27a1_of_irreducible`: `c_v(27a1) = 3` (type `IV*`, equation
  `y² + 9y = x³ + 9x² + 27x`, the root `y = 0` of Step 8).
* `isMinimal_E27Q_placeThree`, `isMinimal_E27Q'_placeThree`: both equations are minimal at
  `placeThree` (`Δ = −3³` and `−3⁹`).
* `finiteKummerRatio_phi27_placeThree`: **`[E'(ℚ₃) : φE(ℚ₃)] / #E(ℚ₃)[φ] = 3`** at `placeThree`
  (TauCeti's `finiteKummerRatio_eq_of_isMinimal`, Cassels' Lemma 3.3, with `φ^*ω' = ω`).

The Tate algorithm and the Kummer-ratio formula are TauCeti's; the proofs here are those of
`BirchSwinnertonDyerCM/Curve27Local.lean` and `ShaThreeDescent/Sha27ThreeTamagawa.lean` with the prime made a parameter.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped WithZero NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent

attribute [-instance] DivisionRing.toRatAlgebra

section Generic

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] [Algebra R ℚ]
  [IsFractionRing R ℚ] (v : HeightOneSpectrum R) (h3 : Irreducible (3 : 𝒪[v.adicCompletion ℚ]))
include h3

omit [Ring.HasFiniteQuotients R] in
/-- **Tate's algorithm stops at `II` for 27a3** at any `v` where 3 is a uniformiser. -/
theorem isTateTerminal_curve27_of_irreducible :
    (((⟨1, -1, 0, 1⟩ : VariableChange ℤ) • curve27a3).map
      (Int.castRingHom 𝒪[v.adicCompletion ℚ])).IsTateTerminal 3 .II := by
  have hdvd := Nat.prime_three.pow_dvd_intCast_iff
    (R := 𝒪[v.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast h3.ne_zero))
    (by exact_mod_cast h3.not_isUnit)
  have h := (isTateTerminal_map_iff (W := (⟨1, -1, 0, 1⟩ : VariableChange ℤ) • curve27a3)
    (ϖ := (3 : ℤ)) (Int.castRingHom 𝒪[v.adicCompletion ℚ]) (s := .II)
    (fun n x => by simpa using hdvd n x)).2
    (by
      simp only [isTateTerminal_II, variableChange_def, b₂]
      norm_num)
  simpa using h

omit [Ring.HasFiniteQuotients R] in
/-- **Tate's algorithm stops at `IV*` for 27a1** at any `v` where 3 is a uniformiser. -/
theorem isTateTerminal_curve27a1_of_irreducible :
    ((changeIVStar • curve27a1).map
      (Int.castRingHom 𝒪[v.adicCompletion ℚ])).IsTateTerminal 3 .IVStar := by
  have hdvd := Nat.prime_three.pow_dvd_intCast_iff
    (R := 𝒪[v.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast h3.ne_zero))
    (by exact_mod_cast h3.not_isUnit)
  have h := (isTateTerminal_map_iff (W := changeIVStar • curve27a1) (ϖ := (3 : ℤ))
    (Int.castRingHom 𝒪[v.adicCompletion ℚ]) (s := .IVStar)
    (fun n x => by simpa using hdvd n x)).2
    (by
      rw [changeIVStar_smul]
      simp only [isTateTerminal_IVStar, b₆]
      norm_num)
  simpa using h

/-- **`c_v(y² + y = x³) = 1`** at any `v` where 3 is a uniformiser. -/
theorem tamagawaNumberAt_curve27_of_irreducible : E27Q.tamagawaNumberAt v = 1 := by
  classical
  let Kv := v.adicCompletion ℚ
  let O := 𝒪[v.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := ⟨1, -1, 0, 1⟩
  let W₀ : WeierstrassCurve O := (C₀ • curve27a3).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(3 : O)} := h3.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • (E27Q.baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, E27Q, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (v.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[v.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (v.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[v.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 3 .II := by
    rw [hint]
    exact isTateTerminal_curve27_of_irreducible v h3
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (v.adicCompletion ℚ)) hϖ
    (s := .II) hterm]
  exact tateLocalIndex_II

/-- **`c_v(y² + y = x³ − 7) = 3`** at any `v` where 3 is a uniformiser. -/
theorem tamagawaNumberAt_curve27a1_of_irreducible : E27Q'.tamagawaNumberAt v = 3 := by
  classical
  let Kv := v.adicCompletion ℚ
  let O := 𝒪[v.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := changeIVStar
  let W₀ : WeierstrassCurve O := (C₀ • curve27a1).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(3 : O)} := h3.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • (E27Q'.baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, E27Q', WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (v.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[v.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (v.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[v.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 3 .IVStar := by
    rw [hint]
    exact isTateTerminal_curve27a1_of_irreducible v h3
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (v.adicCompletion ℚ)) hϖ
    (s := .IVStar) hterm]
  have h3' : W₀.tateLocalIndex 3 .IVStar = 3 := by
    have ha : (changeIVStar • curve27a1).a₃ = 9 ∧ (changeIVStar • curve27a1).a₆ = 0 := by
      rw [changeIVStar_smul]; exact ⟨rfl, rfl⟩
    refine tateLocalIndex_IVStar_of_hasTateYRoot ((hasTateYRoot_iff
      (by exact_mod_cast h3.ne_zero) (m := 2) (b₃ := 1) (b₆ := 0)
      (by simp only [W₀, C₀, WeierstrassCurve.map_a₃, ha.1]; norm_num)
      (by simp only [W₀, C₀, WeierstrassCurve.map_a₆, ha.2]; norm_num)).2 ⟨0, by simp⟩)
  have h4 : (integralModel O (W₀.baseChange Kv)).tateLocalIndex 3 .IVStar = 3 := by
    rw [hint]; exact h3'
  exact h4

end Generic

/-! ### At `placeThree` -/

theorem irreducible_three_placeThree : Irreducible (3 : 𝒪[placeThree.adicCompletion ℚ]) :=
  irreducible_three_of_valued placeThree valued_three_placeThree

theorem tamagawaNumberAt_curve27_placeThree : E27Q.tamagawaNumberAt placeThree = 1 :=
  tamagawaNumberAt_curve27_of_irreducible placeThree irreducible_three_placeThree

theorem tamagawaNumberAt_curve27a1_placeThree : E27Q'.tamagawaNumberAt placeThree = 3 :=
  tamagawaNumberAt_curve27a1_of_irreducible placeThree irreducible_three_placeThree

/-- An integer equation, read over `𝓞 ℚ`, is minimal at `placeThree` when `3¹²` does not divide its
discriminant. -/
theorem isMinimal_placeThree_of_not_dvd (W : WeierstrassCurve ℤ) (hΔ : ¬ (3 : ℤ) ^ 12 ∣ W.Δ) :
    IsMinimal (Localization.AtPrime placeThree.asIdeal) (W.baseChange ℚ) := by
  have hW : (W.map (algebraMap ℤ (𝓞 ℚ))).baseChange ℚ = W.baseChange ℚ := by
    simp only [WeierstrassCurve.baseChange, map_map]
    congr 1
  rw [← hW]
  refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
  rw [placeThree_asIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    map_Δ]
  intro h
  apply hΔ
  have := map_dvd Rat.ringOfIntegersEquiv h
  rwa [map_pow, map_ofNat, algebraMap_int_eq, eq_intCast, map_intCast, Int.cast_id] at this

theorem isMinimal_E27Q_placeThree :
    IsMinimal (Localization.AtPrime placeThree.asIdeal) E27Q :=
  isMinimal_placeThree_of_not_dvd curve27a3 (by rw [Δ_curve27a3]; decide)

theorem isMinimal_E27Q'_placeThree :
    IsMinimal (Localization.AtPrime placeThree.asIdeal) E27Q' :=
  isMinimal_placeThree_of_not_dvd curve27a1 (by rw [Δ_curve27a1]; decide)

/-- **The local Kummer ratio of `φ` at `placeThree` is 3.** -/
theorem finiteKummerRatio_phi27_placeThree : phi27.finiteKummerRatio placeThree = 3 := by
  have hc : phi27.pullbackDifferential (Affine.invariantDifferential E27Q'.toAffine) =
      (1 : ℚ) • Affine.invariantDifferential E27Q.toAffine := by
    rw [one_smul]; exact pullbackDifferential_phi27
  have := isMinimal_E27Q_placeThree
  have := isMinimal_E27Q'_placeThree
  have h2 : (2 : placeThree.adicCompletion ℚ) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ (placeThree.adicCompletion ℚ)) 2]
    exact (map_ne_zero_iff _ (algebraMap ℚ (placeThree.adicCompletion ℚ)).injective).mpr two_ne_zero
  have hn : (phi27.degree : 𝓞 ℚ) ≠ 0 := by
    rw [degree_phi27]
    intro h
    have := congrArg Rat.ringOfIntegersEquiv h
    rw [map_natCast, map_zero] at this
    norm_num at this
  rw [Isogeny.finiteKummerRatio_eq_of_isMinimal phi27 hc placeThree h2 hn,
    tamagawaNumberAt_curve27a1_placeThree, tamagawaNumberAt_curve27_placeThree]
  simp

end TauTrack.ShaThreeDescent.Sha27Three
