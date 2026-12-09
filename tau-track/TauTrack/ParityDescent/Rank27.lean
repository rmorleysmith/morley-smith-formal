module

public import TauTrack.ParityDescent.Rank11
public import TauTrack.ParityDescent.Cubic108
public import TauTrack.ParityDescent.ParityCube
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# The curve `y² + y = x³` has rank 0: the descent image is trivial

`E : y² + y = x³` (Cremona's 27a3), a curve of `j = 0`. Completing the square, `y ↦ y + 1/2`, gives
the model `W : y² = f(x) = x³ + 1/4`, and `β = 2x` satisfies `β³ = −2`, so the étale algebra
`A = ℚ[T]⧸(f)` of the 2-descent is `ℚ(∛2)` (`Cubic108`: class number 1, unit rank 1, `(β)` the only
prime above 2 and `(1 − β)` the only prime above 3).

* `selmerGroup₂_curve27a3Model_le_selmerGroupA_empty`: every Selmer class is unramified, at 2 and
  at 3 too. The discriminant of `f` is `−27/16`, so TauCeti's bound puts the Selmer group in
  `A(S, 2)` with `S` the places above 2 and 3; the norm removes both, because each has one prime
  above it, of residue degree 1 (`ParityAtPrime`).
* `card_selmerGroupA_empty_curve27a3Model`: `#A(∅, 2) = 2^(1+1) = 4`.
* `cubeEta_ne_one`, `cubeEta_notMem_range_μ`: the class `[η]`, `η = −(1 + β)`, is not trivial and is
  not the class of a rational point (`ParityCube`: a descent at 5 and a descent at 2).
* `range_μ_curve27a3Model_eq_bot`: **the image of the descent map is trivial**: `E(ℚ) = 2E(ℚ)`.
* `finrank_point_curve27a3`: **`rank E(ℚ) = 0`**.

The curve is 3-isogenous to the Fermat cubic `x³ + y³ = 1`; the isogeny is not in this file.
S52 queue row 6b (`docs/batches/S52-progress.md`). The proof is `ParityDescent/Rank11.lean` with one change: two primes
are removed from `S`, not one.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.Descent (placesAboveTwo valuation_two_of_notMem NormClass)
open scoped NumberField

namespace TauTrack.ParityDescent

/-! ### The curve and the model `y² = x³ + 1/4` -/

/-- The curve `y² + y = x³` (Cremona's 27a3), as an integral Weierstrass model. -/
abbrev curve27a3 : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, 0⟩

instance : curve27a3Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve27a3Model : curve27a3Model.Δ = -27 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve27a3Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve27a3Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` (`u = 1`, `r = s = 0`, `t = −1/2`) from `y² + y = x³`. -/
def variableChange27 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange27_smul : variableChange27 • curve27a3.baseChange ℚ = curve27a3Model := by
  ext <;> simp [variableChange27, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve27a3] <;> norm_num

theorem discr_f_curve27a3Model : curve27a3Model.toAffine.f.discr = -(27 / 16) := by
  rw [f_curve27a3Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]

/-! ### The cubic field: `f` is irreducible and `β = 2T` is a root of `X³ + 2` -/

private theorem irreducible_map_cubic108 :
    Irreducible ((X ^ 3 + 2 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h7 := congrArg (Int.cast : ℤ → ZMod 7) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h7
    generalize (m : ZMod 7) = y at h7
    revert y
    decide

/-- `X³ + 2` is irreducible over `ℤ` (no root modulo 7, and Gauss's lemma). -/

theorem irreducible_cubic108_int : Irreducible (X ^ 3 + 2 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 + 2 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic108

/-- `X³ − 2X² + 2` is irreducible over `ℚ`. -/
theorem irreducible_cubic108_rat : Irreducible (X ^ 3 + 2 : ℚ[X]) := by
  simpa using irreducible_map_cubic108

/-- `f` has no rational root: a root `x` would give the root `2x` of `X³ + 2`. -/
theorem eval_f_curve27a3Model_ne_zero (x : ℚ) : curve27a3Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve27a3Model]
  intro hx
  have hroot : IsRoot (X ^ 3 + 2 : ℚ[X]) (2 * x) := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C, eval_ofNat] at hx ⊢
    linear_combination 8 * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic108_rat hroot)
  have h3 : (X ^ 3 + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f = X³ + 1/4` is irreducible over `ℚ`. -/

theorem irreducible_f_curve27a3Model : Irreducible curve27a3Model.toAffine.f := by
  have hd : curve27a3Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve27a3Model_ne_zero x hx

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve27a3Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve27a3Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve27a3Model p.dvd

theorem coe_factor_curve27a3Model (p : curve27a3Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C (1 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve27a3Model

instance (p : curve27a3Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve27a3Model_eq (p : curve27a3Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 + 1 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve27a3Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa using h

/-- **The generator `β = 2T` of the field factor**, an integer of minimal polynomial `X³ + 2` that
generates the field: the hypotheses of `Cubic108`. -/

theorem exists_generator_curve27a3Model (p : curve27a3Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = 2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve27a3Model_eq p
  have hri : _root_.IsIntegral ℤ (2 * r) := ⟨X ^ 3 + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_pow, aeval_X, map_ofNat]
    linear_combination 8 * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination 8 * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic108_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified, at 2 and at 3 too -/

/-- The places of `ℚ` above 3. -/
def placesAboveThree : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (3 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_three_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAboveThree) :
    v.valuation ℚ 3 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv

theorem valuation_a₂_curve27a3Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve27a3Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]
  exact zero_le

theorem valuation_a₄_curve27a3Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve27a3Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]
  exact zero_le

theorem valuation_a₆_curve27a3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve27a3Model.toAffine.a₆ = 1 := by
  change v.valuation ℚ (1 / 4) = 1
  rw [one_div, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, valuation_two_of_notMem hv,
    one_pow, inv_one]

/-- Away from 2 and 3 the discriminant `−27/16` of `f` is a unit. -/
theorem valuation_discr_curve27a3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (h2 : v ∉ placesAboveTwo) (h3 : v ∉ placesAboveThree) :
    v.valuation ℚ curve27a3Model.toAffine.f.discr = 1 := by
  rw [discr_f_curve27a3Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (27 : ℚ) = 3 ^ 3 by norm_num, map_pow, valuation_three_of_notMem h3,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem h2, one_pow, one_pow,
    inv_one, mul_one]


/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_curve27a3Model (p : curve27a3Model.toAffine.f.Factors) :
    IsIntegralClosure (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve27a3Model (p : curve27a3Model.toAffine.f.Factors) :
    curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve27a3Model (p : curve27a3Model.toAffine.f.Factors)
    (b : curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve27a3Model p b) =
      algebraMap (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring**, for `ℚ(∛2)`. -/
theorem two_dvd_of_mem_primesAboveTwo_curve27a3Model (p : curve27a3Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : HeightOneSpectrum.under (𝓞 ℚ) w ∈ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by

  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve27a3Model p
  let e := factorEquivCurve27a3Model p
  have he := algebraMap_factorEquivCurve27a3Model p
  have h2w : (2 : curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveTwo, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic108.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic108.norm_generator hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic108.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- **The parity at 3**: `(1 − β)` is the only prime above 3 and has norm 3. -/
theorem two_dvd_of_mem_primesAboveThree_curve27a3Model (p : curve27a3Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : HeightOneSpectrum.under (𝓞 ℚ) w ∈ placesAboveThree)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve27a3Model p
  let e := factorEquivCurve27a3Model p
  have he := algebraMap_factorEquivCurve27a3Model p
  have h3w : (3 : curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (3 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveThree, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm (1 - θ)} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h3 : (3 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h3w
      rwa [map_ofNat] at h
    have hspan := Cubic108.eq_span_one_sub_of_three_mem hmin hgen hP h3
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm (1 - θ)} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.ParityDescent.two_dvd_toAdd_valuationOfNeZero_of_isSquare 3 w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 3 (Algebra.norm ℚ ((1 - θ : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic108.norm_one_sub_generator hmin hgen,
      show ((3 : ℤ) : ℚ) = (3 : ℚ) by norm_num]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {1 - θ} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 3 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact Cubic108.not_three_dvd_norm_of_notMem_span_one_sub hmin hgen ha' (by exact_mod_cast h)


/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_curve27a3Model (u : curve27a3Model.toAffine.Aˣ)
    (hN : curve27a3Model.toAffine.normM (u : curve27a3Model.toAffine.M) = 1)
    (p : curve27a3Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve27a3Model.toAffine.f_ne_zero
      curve27a3Model.toAffine.squarefree_f p (u : curve27a3Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve27a3Model.toAffine.f_ne_zero
    curve27a3Model.toAffine.squarefree_f (u : curve27a3Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm


open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_curve27a3Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve27a3Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve27a3Model.toAffine.selmerGroup₂_le_selmerGroupA Loc
    (S := placesAboveTwo ∪ placesAboveThree)
    (fun v _ ↦ valuation_a₂_curve27a3Model v)
    (fun v _ ↦ valuation_a₄_curve27a3Model v)
    (fun v hv ↦ (valuation_a₆_curve27a3Model_of_notMem fun h ↦ hv (Or.inl h)).le)
    (fun v hv ↦ by
      rw [valuation_discr_curve27a3Model_of_notMem (fun h ↦ hv (Or.inl h))
        (fun h ↦ hv (Or.inr h)), ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by norm_num)) hm
  have hN := ((curve27a3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (placesAboveTwo ∪ placesAboveThree)
  · have hw' : HeightOneSpectrum.under (𝓞 ℚ) w ∈ placesAboveTwo ∪ placesAboveThree := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff] using hw
    rcases hw' with h | h
    · exact two_dvd_of_mem_primesAboveTwo_curve27a3Model p w h _
        (by simpa using isSquare_norm_projFactor_curve27a3Model u hN p)
    · exact two_dvd_of_mem_primesAboveThree_curve27a3Model p w h _
        (by simpa using isSquare_norm_projFactor_curve27a3Model u hN p)
  · exact hSp w hw


/-! ### `#A(∅, 2) = 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic108`). -/
theorem card_selmerGroupA_empty_curve27a3Model :
    Nat.card (curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve27a3Model (default : curve27a3Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic108.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic108.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The unit `η = −(1 + 2T)` -/

local notation "𝐀" => curve27a3Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve27a3Model.toAffine.f

/-- `N(−(1 + 2T)) = 2³ · f(−1/2) = 1`. -/
theorem norm_cubeEta : Algebra.norm ℚ (cubeEta : 𝐀) = 1 := by
  have h : (cubeEta : 𝐀) = algebraMap ℚ 𝐀 2 *
      (AdjoinRoot.of curve27a3Model.toAffine.f (-(1 / 2)) - 𝐓) := by
    rw [val_cubeEta, ← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul,
      show (2 : ℚ) * (-(1 / 2)) = -1 by norm_num]
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hfin : finrank ℚ 𝐀 = 3 := by
    rw [(AdjoinRoot.powerBasis curve27a3Model.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_f]
  rw [h, map_mul, Algebra.norm_algebraMap, hfin,
    AdjoinRoot.norm_algebraMap_sub_root curve27a3Model.toAffine.monic_f, f_curve27a3Model]
  norm_num

/-- `η` is a unit of the ring of integers, so its class is unramified everywhere. -/
theorem cubeEta_mem_selmerGroupA :
    ((cubeEta : curve27a3Model.toAffine.Aˣ) : curve27a3Model.toAffine.M) ∈
      curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve27a3Model p
  have hθ' : algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) θ =
      2 * AdjoinRoot.root (p : ℚ[X]) := hθ
  have heq := Cubic108.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨-(1 + θ), 1 - θ + θ ^ 2, by linear_combination (-1) * heq, by linear_combination (-1) * heq⟩
  have hb : Units.map (algebraMap (curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve27a3Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve27a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve27a3Model.toAffine.f_ne_zero
        curve27a3Model.toAffine.squarefree_f p).toRingHom.toMonoidHom cubeEta := by
    ext
    have hroot := AdjoinRoot.projFactor_mk curve27a3Model.toAffine.f_ne_zero
      curve27a3Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    have hproj : AdjoinRoot.projFactor curve27a3Model.toAffine.f_ne_zero
        curve27a3Model.toAffine.squarefree_f p (-(1 + 2 * 𝐓)) =
        -(1 + 2 * AdjoinRoot.root (p : ℚ[X])) := by
      rw [map_neg, map_add, map_mul, map_ofNat, map_one, hroot]
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquivCurve27a3Model, RingEquiv.apply_symm_apply, val_cubeEta]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (-(1 + θ)) = _
    rw [map_neg, map_add, map_one, hθ']
    exact hproj.symm
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2


/-! ### The descent image is trivial -/

/-- The class of `η` is not trivial. -/
theorem cubeEta_ne_one : ((cubeEta : curve27a3Model.toAffine.Aˣ) : curve27a3Model.toAffine.M) ≠ 1 := by
  intro h
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h
  obtain ⟨z, hz⟩ := h
  have hu : (cubeEta : 𝐀) * ((cubeEta⁻¹ : curve27a3Model.toAffine.Aˣ) : 𝐀) = 1 := Units.mul_inv _
  have key : (cubeEta : 𝐀) * (z * ((cubeEta⁻¹ : curve27a3Model.toAffine.Aˣ) : 𝐀)) ^ 2 = 1 := by
    rw [mul_pow, hz]
    linear_combination ((cubeEta : 𝐀) * ((cubeEta⁻¹ : curve27a3Model.toAffine.Aˣ) : 𝐀) + 1) * hu
  exact cubeEta_mul_sq_ne_one _ key

open scoped Classical in
/-- **The class of `η` is not the class of a rational point.** -/
theorem cubeEta_notMem_range_μ [DecidableEq ℚ] :
    ((cubeEta : curve27a3Model.toAffine.Aˣ) : curve27a3Model.toAffine.M) ∉
      (μ (W := curve27a3Model.toAffine)).range := by
  rintro ⟨P, hP⟩
  have hP' : curve27a3Model.toAffine.μ₀ (Multiplicative.toAdd P) =
      ((cubeEta : curve27a3Model.toAffine.Aˣ) : curve27a3Model.toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    exact cubeEta_ne_one hP'.symm
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_curve27a3Model_ne_zero x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : (cubeEta : curve27a3Model.toAffine.Aˣ) =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_curve27a3Model_ne_zero x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_curve27a3Model_ne_zero x)).unit)⁻¹ *
            cubeEta := hz
      rw [hz', mul_inv_cancel_left]
    have hval := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, val_cubeEta, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hval
    refine cubeEta_mul_sq_ne_point ((z⁻¹ : curve27a3Model.toAffine.Aˣ) : 𝐀) x ?_
    rw [hval, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]


open scoped Classical in
/-- **An unramified class of square norm is `1` or `[η]`.** `A(∅, 2)` has four elements, the norm
class is non-trivial at `−1`, so its kernel has at most two, and `1 ≠ [η]` lie in it. -/
theorem eq_one_or_eq_cubeEta {m : curve27a3Model.toAffine.M}
    (hmA : m ∈ curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve27a3Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((cubeEta : curve27a3Model.toAffine.Aˣ) : curve27a3Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve27a3Model
  have : Finite (curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve27a3Model.toAffine.normM.domRestrict
      (curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve27a3Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve27a3Model.toAffine.normM (QuotientGroup.mk (-1 : curve27a3Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
          Set NormClass) := by
      intro x hx
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Subgroup.one_mem _
      · exact ⟨n, rfl⟩
    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)
    rw [Set.ncard_coe_finset, hs] at h
    rwa [← Nat.card_coe_set_eq] at h
  have hmul := Subgroup.card_ker_mul_card_range
    (G := curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  -- the class of `η` in the kernel
  let e : φ.ker := ⟨⟨_, cubeEta_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]
    change curve27a3Model.toAffine.normM (cubeEta : curve27a3Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_cubeEta]⟩⟩
  have he : e ≠ 1 := fun h ↦ cubeEta_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve27a3Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by
    rw [MonoidHom.mem_ker]
    exact hN⟩
  rcases eq_one_or_eq_of_card_le_two hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve27a3Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve27a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve27a3Model.toAffine.M)) h)

open scoped Classical in
/-- **The image of the descent map of 27a3 is trivial**: every rational point is twice a rational
point. A class in the image is unramified and of square norm, so it is `1` or `[η]`; and `[η]` is
not the class of a point. -/
theorem range_μ_curve27a3Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve27a3Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve27a3Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rcases eq_one_or_eq_cubeEta (selmerGroup₂_curve27a3Model_le_selmerGroupA_empty _ hSel)
    ((curve27a3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp hSel).1 with h | h
  · exact h
  · exact absurd (h ▸ hm) (@cubeEta_notMem_range_μ fun a b ↦ Classical.propDecidable (a = b))

/-! ### The rank -/

/-- The points of the model and of 27a3 correspond under `y ↦ y − 1/2`. -/
noncomputable def pointEquiv27 :
    curve27a3Model.toAffine.Point ≃+ (curve27a3.baseChange ℚ).toAffine.Point := by
  rw [← variableChange27_smul]
  exact Point.addEquivVariableChange (curve27a3.baseChange ℚ) variableChange27

/-- The rank of the model is 0, whichever decidable equality the group law uses. -/
theorem finrank_point_curve27a3Model [inst : DecidableEq ℚ] :
    finrank ℤ curve27a3Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve27a3Model.toAffine.Point :=
    fg_point_of_numberField (W := curve27a3Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve27a3Model.toAffine.card_range_μ
  rw [@range_μ_curve27a3Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

/-- **The rank of `y² + y = x³` over `ℚ` is 0.** -/
theorem finrank_point_curve27a3 :
    finrank ℤ (curve27a3.baseChange ℚ).toAffine.Point = 0 := by
  rw [← pointEquiv27.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve27a3Model


end TauTrack.ParityDescent
