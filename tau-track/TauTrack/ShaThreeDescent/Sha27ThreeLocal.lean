module

public import TauTrack.BirchSwinnertonDyerCM.Period27
public import TauTrack.ShaThreeDescent.Sha27ThreeTamagawa
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Tamagawa
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Cardinality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

/-!
# The local Kummer ratio of `φ : 27a3 → 27a1` at 3

S56, Ш[3] batch (stage C2). For the 3-isogeny `φ = phi27 : E → E'`
(`E : y² + y = x³`, `E' : y² + y = x³ - 7`, `ShaThreeDescent/Sha27ThreeVelu.lean`) both equations are globally
minimal, `φ^*ω' = ω`, and the Tamagawa numbers at 3 are `c₃(E) = 1` (`BirchSwinnertonDyerCM/Curve27Local.lean`) and
`c₃(E') = 3` (`ShaThreeDescent/Sha27ThreeTamagawa.lean`). TauCeti's Kummer-ratio formula on minimal equations
(`TauCeti.Isogeny.finiteKummerRatio_eq_of_isGlobalMinimal`, Cassels' Lemma 3.3) then gives the local
Kummer ratio

`[E'(ℚ₃) : φ E(ℚ₃)] / #E(ℚ₃)[φ] = |1|₃⁻¹ · c₃(E') / c₃(E) = 3`.

## Main results

* `isGlobalMinimal_E27Q'`: `y² + y = x³ - 7` is globally minimal (`Δ = -3⁹`).
* `finiteKummerRatio_phi27_primeThree`: the local Kummer ratio of `φ` at 3 is 3.
* `natCard_ker_phi27_map_le`: over any field of characteristic 0, at most 3 points die under `φ`
  (Galois invariants of the geometric kernel, TauCeti `kerPointMapEquivInvariants`,
  `natCard_kerCoeff_eq_degree`).
* `index_range_phi27_primeThree`, `_le`: `[E'(ℚ₃) : φE(ℚ₃)] = 3·#E(ℚ₃)[φ] ≤ 9`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent

theorem Δ_curve27a1 : curve27a1.Δ = -19683 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- `y² + y = x³ - 7` is a global minimal equation: its discriminant is `-3⁹`. -/
theorem isGlobalMinimal_E27Q' : IsGlobalMinimal ℤ E27Q' := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  by_cases h3 : (3 : ℤ) ∈ v.asIdeal
  · have hv : v.asIdeal = Ideal.span {3} :=
      (((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three).isMaximal (by simp)).eq_of_le
        v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h3) |>.symm
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rw [hv, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      Δ_curve27a1]
    norm_num
  · refine isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem _ (Or.inl ?_)
    rw [Δ_curve27a1]
    intro h
    have h9 : (3 : ℤ) ^ 9 ∈ v.asIdeal := by
      have := neg_mem h
      norm_num at this ⊢
      exact this
    exact h3 (v.isPrime.mem_of_pow_mem 9 h9)

/-- **The local Kummer ratio of `φ` at 3 is 3**: `[E'(ℚ₃) : φ E(ℚ₃)] / #E(ℚ₃)[φ] = 3`. -/
theorem finiteKummerRatio_phi27_primeThree : phi27.finiteKummerRatio primeThree = 3 := by
  have hc : phi27.pullbackDifferential (Affine.invariantDifferential E27Q'.toAffine) =
      (1 : ℚ) • Affine.invariantDifferential E27Q.toAffine := by
    rw [one_smul]; exact pullbackDifferential_phi27
  rw [Isogeny.finiteKummerRatio_eq_of_isGlobalMinimal phi27 hc isGlobalMinimal_E27Q
    isGlobalMinimal_E27Q' primeThree, tamagawaNumberAt_curve27a1_primeThree,
    tamagawaNumberAt_curve27_primeThree]
  simp

/-- **At most three points of `E(K)` die under `φ`**, over every field `K ⊇ ℚ`: they are Galois invariants
of the geometric kernel, which has `deg φ = 3` points (`φ` is separable in characteristic 0). -/
theorem natCard_ker_phi27_map_le (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K] :
    Nat.card (Isogeny.Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).pointMapHom.ker ≤ 3 := by
  set ψ := phi27.map (algebraMap ℚ K)
  have hdeg : ψ.degree = 3 := by rw [Isogeny.degree_map, degree_phi27]
  have hsep : Algebra.IsSeparable ψ.fieldPullback.fieldRange
      (E27Q.map (algebraMap ℚ K)).toAffine.FunctionField :=
    (ψ.isSeparable_dual_and_self_iff.2 (by rw [hdeg]; norm_num)).2
  have := Isogeny.natCard_kerCoeff_eq_degree ψ
  rw [Nat.card_congr (Isogeny.Hom.ofIsogeny ψ).kerPointMapEquivInvariants.toEquiv, ← hdeg, ← this]
  have : Finite (Isogeny.Hom.ofIsogeny ψ).KerCoeff := Nat.finite_of_card_ne_zero (by rw [this, hdeg]; norm_num)
  exact Finite.card_subtype_le _

/-- The points of `E(K)` killed by `φ` form a finite group (inside the Galois invariants of the
geometric kernel, which has three points). -/
theorem finite_ker_phi27_map (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K] :
    Finite (Isogeny.Hom.ofIsogeny (phi27.map (algebraMap ℚ K))).pointMapHom.ker := by
  set ψ := phi27.map (algebraMap ℚ K)
  have hdeg : ψ.degree = 3 := by rw [Isogeny.degree_map, degree_phi27]
  have hsep : Algebra.IsSeparable ψ.fieldPullback.fieldRange
      (E27Q.map (algebraMap ℚ K)).toAffine.FunctionField :=
    (ψ.isSeparable_dual_and_self_iff.2 (by rw [hdeg]; norm_num)).2
  have hc := Isogeny.natCard_kerCoeff_eq_degree ψ
  have : Finite (Isogeny.Hom.ofIsogeny ψ).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hc, hdeg]; norm_num)
  exact Finite.of_equiv _ (Isogeny.Hom.ofIsogeny ψ).kerPointMapEquivInvariants.symm.toEquiv

/-- **The index of `φ E(ℚ₃)` in `E'(ℚ₃)` is three times the number of points of `E(ℚ₃)` killed by
`φ`**: the Kummer ratio at 3 is 3 (`finiteKummerRatio_phi27_primeThree`). With
`natCard_ker_phi27_map_le` the index is at most 9. -/
theorem index_range_phi27_primeThree [DecidableEq (primeThree.adicCompletion ℚ)]
    [Algebra ℚ (primeThree.adicCompletion ℚ)] [IsScalarTower ℤ ℚ (primeThree.adicCompletion ℚ)] :
    (Isogeny.Hom.ofIsogeny (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ)))).pointMapHom.range.index =
      3 * Nat.card
        (Isogeny.Hom.ofIsogeny (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ)))).pointMapHom.ker := by
  have h := finiteKummerRatio_phi27_primeThree
  rw [Isogeny.finiteKummerRatio_def phi27 primeThree, Isogeny.kummerRatio_def] at h
  have := finite_ker_phi27_map (primeThree.adicCompletion ℚ)
  have hpos : (0 : ℚ) < Nat.card
      (Isogeny.Hom.ofIsogeny (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ)))).pointMapHom.ker := by
    exact_mod_cast Nat.card_pos
  rw [div_eq_iff hpos.ne'] at h
  exact_mod_cast h

theorem index_range_phi27_primeThree_le [DecidableEq (primeThree.adicCompletion ℚ)]
    [Algebra ℚ (primeThree.adicCompletion ℚ)] [IsScalarTower ℤ ℚ (primeThree.adicCompletion ℚ)] :
    (Isogeny.Hom.ofIsogeny (phi27.map (algebraMap ℚ (primeThree.adicCompletion ℚ)))).pointMapHom.range.index ≤ 9 := by
  rw [index_range_phi27_primeThree]
  have := natCard_ker_phi27_map_le (primeThree.adicCompletion ℚ)
  omega

end TauTrack.ShaThreeDescent.Sha27Three
