module

public import TauTrack.ParityDescent.Cubic44
public import TauTrack.ParityDescent.ParityObstruction11
public import TauTrack.Descent.Rank389
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.WorkedExamples
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The curve 11a3 has rank 0: the descent image is trivial

`E : y² + y = x³ − x²` (Cremona's 11a3, LMFDB 11.a3, the modular curve `X₁(11)`). Completing the
square, `y ↦ y + 1/2`, gives the model `W : y² = f(x) = x³ − x² + 1/4`, and `β = 2x` satisfies
`β³ − 2β² + 2 = 0`, so the étale algebra `A = ℚ[T]⧸(f)` of the 2-descent is the cubic field of
polynomial discriminant `−44` (`Cubic44`: class number 1, unit rank 1, `(β)` the only prime above 2).

* `selmerGroup₂_curve11a3Model_le_selmerGroupA_empty`: every Selmer class is unramified, at 2 too
  (the norm removes 2, as for 37a1).
* `card_selmerGroupA_empty_curve11a3Model`: `#A(∅, 2) = 2^(1+1) = 4`.
* `unitEta`: the unit `η = 1 − 2T = 1 − β`, of norm 1. The classes of square norm in `A(∅, 2)` are
  `1` and `[η]`.
* `eta_mul_sq_ne_point`, `eta_mul_sq_ne_one`: **`x − T ≠ η·s²` for every rational `x`, and
  `1 ≠ η·s²`.** In the coordinates `4s = U + Vβ + Wβ²` these are the two systems of
  `ParityObstruction`, which have no rational solution by descent at 2.
* `range_μ_curve11a3Model_eq_bot`: **the image of the descent map is trivial**: `E(ℚ) = 2E(ℚ)`.
* `finrank_point_curve11a3`: **`rank E(ℚ) = 0`**.
* `card_point_curve11a3`: **`#E(ℚ) = 5`**, with TauCeti's torsion count.

The construction sheet CS-R1 (`docs/batches/S51-progress.md`) recorded this as needing the image of
`E(ℚ₂)`. It is not needed: the class `[η]` is excluded for rational points by parity in the
coordinates of `s`. S52 step 1 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauCeti.WorkedExamples (curve11a3)
open TauTrack.Descent (placesAboveTwo valuation_two_of_notMem NormClass)
open scoped NumberField

namespace TauTrack.ParityDescent

/-! ### The model `y² = x³ − x² + 1/4` -/

/-- The model `y² = x³ − x² + 1/4` of 11a3. -/
abbrev curve11a3Model : WeierstrassCurve ℚ := ⟨0, -1, 0, 0, 1 / 4⟩

instance : curve11a3Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve11a3Model : curve11a3Model.Δ = -11 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve11a3Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve11a3Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` (`u = 1`, `r = s = 0`, `t = −1/2`) from 11a3. -/
def variableChange11 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange11_smul : variableChange11 • curve11a3.baseChange ℚ = curve11a3Model := by
  ext <;> simp [variableChange11, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve11a3] <;> norm_num

theorem f_curve11a3Model : curve11a3Model.toAffine.f = X ^ 3 - X ^ 2 + C (1 / 4) := by
  simp only [Affine.f, map_neg, map_one, neg_mul, one_mul, map_zero, zero_mul, add_zero]
  ring

theorem discr_f_curve11a3Model : curve11a3Model.toAffine.f.discr = -(11 / 16) := by
  rw [f_curve11a3Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]

/-! ### The cubic field: `f` is irreducible and `β = 2T` is a root of `X³ − 2X² + 2` -/

private theorem irreducible_map_cubic44 :
    Irreducible ((X ^ 3 - 2 * X ^ 2 + 2 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h3
    generalize (m : ZMod 3) = y at h3
    revert y
    decide

/-- `X³ − 2X² + 2` is irreducible over `ℤ` (no root modulo 3, and Gauss's lemma). -/
theorem irreducible_cubic44_int : Irreducible (X ^ 3 - 2 * X ^ 2 + 2 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 - 2 * X ^ 2 + 2 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic44

/-- `X³ − 2X² + 2` is irreducible over `ℚ`. -/
theorem irreducible_cubic44_rat : Irreducible (X ^ 3 - 2 * X ^ 2 + 2 : ℚ[X]) := by
  simpa using irreducible_map_cubic44

/-- `f` has no rational root: a root `x` would give the root `2x` of `X³ − 2X² + 2`. -/
theorem eval_f_curve11a3Model_ne_zero (x : ℚ) : curve11a3Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve11a3Model]
  intro hx
  have hroot : IsRoot (X ^ 3 - 2 * X ^ 2 + 2 : ℚ[X]) (2 * x) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx ⊢
    linear_combination 8 * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic44_rat hroot)
  have h3 : (X ^ 3 - 2 * X ^ 2 + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f = X³ − X² + 1/4` is irreducible over `ℚ`. -/
theorem irreducible_f_curve11a3Model : Irreducible curve11a3Model.toAffine.f := by
  have hd : curve11a3Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve11a3Model_ne_zero x hx

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve11a3Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve11a3Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve11a3Model p.dvd

theorem coe_factor_curve11a3Model (p : curve11a3Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 - X ^ 2 + C (1 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve11a3Model

instance (p : curve11a3Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve11a3Model_eq (p : curve11a3Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - AdjoinRoot.root (p : ℚ[X]) ^ 2 + 1 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 - X ^ 2 + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve11a3Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa using h

/-- **The generator `β = 2T` of the field factor**, an integer of minimal polynomial
`X³ − 2X² + 2` that generates the field: the hypotheses of `Cubic44`. -/
theorem exists_generator_curve11a3Model (p : curve11a3Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = 2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve11a3Model_eq p
  have hri : _root_.IsIntegral ℤ (2 * r) := ⟨X ^ 3 - 2 * X ^ 2 + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination 8 * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 2 * X ^ 2 + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination 8 * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic44_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified, at 2 too -/

theorem valuation_a₂_curve11a3Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve11a3Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ (-1) ≤ 1
  rw [Valuation.map_neg, map_one]

theorem valuation_a₄_curve11a3Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve11a3Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]
  exact zero_le

theorem valuation_a₆_curve11a3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve11a3Model.toAffine.a₆ = 1 := by
  change v.valuation ℚ (1 / 4) = 1
  rw [one_div, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, valuation_two_of_notMem hv,
    one_pow, inv_one]

theorem exp_neg_one_le_valuation_discr_curve11a3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve11a3Model.toAffine.f.discr := by
  have hsq : Squarefree (11 : ℤ) :=
    Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 11).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve11a3Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_curve11a3Model (p : curve11a3Model.toAffine.f.Factors) :
    IsIntegralClosure (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve11a3Model (p : curve11a3Model.toAffine.f.Factors) :
    curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve11a3Model (p : curve11a3Model.toAffine.f.Factors)
    (b : curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve11a3Model p b) =
      algebraMap (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring**, for the field of discriminant `−44`. -/
theorem two_dvd_of_mem_primesAbove_curve11a3Model (p : curve11a3Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve11a3Model p
  let e := factorEquivCurve11a3Model p
  have he := algebraMap_factorEquivCurve11a3Model p
  have h2w : (2 : curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveTwo, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic44.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic44.norm_generator hmin hgen,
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
    exact (Int.not_even_iff_odd.mpr (Cubic44.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_curve11a3Model (u : curve11a3Model.toAffine.Aˣ)
    (hN : curve11a3Model.toAffine.normM (u : curve11a3Model.toAffine.M) = 1)
    (p : curve11a3Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve11a3Model.toAffine.f_ne_zero
      curve11a3Model.toAffine.squarefree_f p (u : curve11a3Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve11a3Model.toAffine.f_ne_zero
    curve11a3Model.toAffine.squarefree_f (u : curve11a3Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_curve11a3Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve11a3Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve11a3Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ valuation_a₂_curve11a3Model v)
    (fun v _ ↦ valuation_a₄_curve11a3Model v)
    (fun v hv ↦ (valuation_a₆_curve11a3Model_of_notMem hv).le)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve11a3Model_of_notMem hv) hm
  have hN := ((curve11a3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve11a3Model p w hw _
      (by simpa using isSquare_norm_projFactor_curve11a3Model u hN p)
  · exact hSp w hw

/-! ### `#A(∅, 2) = 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic44`). -/
theorem card_selmerGroupA_empty_curve11a3Model :
    Nat.card (curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve11a3Model (default : curve11a3Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic44.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic44.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The unit `η = 1 − 2T` -/

local notation "𝐀" => curve11a3Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve11a3Model.toAffine.f

theorem root_A_curve11a3Model_eq : 4 * 𝐓 ^ 3 - 4 * 𝐓 ^ 2 + 1 = 0 := by
  have h : aeval 𝐓 (X ^ 3 - X ^ 2 + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve11a3Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at h
  have h4 : (4 : 𝐀) * algebraMap ℚ 𝐀 (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h4

/-- The unit `η = 1 − 2T` of `W.A`, with inverse `4T² − 2T − 1`: in the field factor it is the unit
`1 − β` of `𝓞 K`. -/
noncomputable def unitEta : curve11a3Model.toAffine.Aˣ where
  val := 1 - 2 * 𝐓
  inv := 4 * 𝐓 ^ 2 - 2 * 𝐓 - 1
  val_inv := by linear_combination (-2) * root_A_curve11a3Model_eq
  inv_val := by linear_combination (-2) * root_A_curve11a3Model_eq

theorem val_unitEta : (unitEta : 𝐀) = 1 - 2 * 𝐓 := rfl

/-- `N(1 − 2T) = 2³ · f(1/2) = 1`. -/
theorem norm_unitEta : Algebra.norm ℚ (unitEta : 𝐀) = 1 := by
  have h : (unitEta : 𝐀) = algebraMap ℚ 𝐀 2 *
      (AdjoinRoot.of curve11a3Model.toAffine.f (1 / 2) - 𝐓) := by
    rw [val_unitEta, ← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num]
    simp only [map_one, map_ofNat]
  have hfin : finrank ℚ 𝐀 = 3 := by
    rw [(AdjoinRoot.powerBasis curve11a3Model.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_f]
  rw [h, map_mul, Algebra.norm_algebraMap, hfin,
    AdjoinRoot.norm_algebraMap_sub_root curve11a3Model.toAffine.monic_f, f_curve11a3Model]
  norm_num

/-- `η` is a unit of the ring of integers, so its class is unramified everywhere. -/
theorem unitEta_mem_selmerGroupA :
    ((unitEta : curve11a3Model.toAffine.Aˣ) : curve11a3Model.toAffine.M) ∈
      curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve11a3Model p
  have hθ' : algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) θ =
      2 * AdjoinRoot.root (p : ℚ[X]) := hθ
  have heq := Cubic44.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨1 - θ, θ ^ 2 - θ - 1, by linear_combination (-1) * heq, by linear_combination (-1) * heq⟩
  have hb : Units.map (algebraMap (curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve11a3Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve11a3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve11a3Model.toAffine.f_ne_zero
        curve11a3Model.toAffine.squarefree_f p).toRingHom.toMonoidHom unitEta := by
    ext
    have hroot := AdjoinRoot.projFactor_mk curve11a3Model.toAffine.f_ne_zero
      curve11a3Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    have hproj : AdjoinRoot.projFactor curve11a3Model.toAffine.f_ne_zero
        curve11a3Model.toAffine.squarefree_f p (1 - 2 * 𝐓) =
        1 - 2 * AdjoinRoot.root (p : ℚ[X]) := by
      rw [map_sub, map_mul, map_ofNat, map_one, hroot]
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquivCurve11a3Model, RingEquiv.apply_symm_apply, val_unitEta]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (1 - θ) = _
    rw [map_sub, map_one, hθ']
    exact hproj.symm
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

/-! ### Coordinates in `A`, and the parity obstruction -/

/-- Every element of `A`, times 4, is `U + Vβ + Wβ²` with `β = 2T` and rational `U`, `V`, `W`. -/
theorem exists_coords (s : 𝐀) : ∃ U V W : ℚ,
    4 * s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * (2 * 𝐓) + algebraMap ℚ 𝐀 W * (2 * 𝐓) ^ 2 := by
  have hmonic := curve11a3Model.toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk curve11a3Model.toAffine.f (p %ₘ curve11a3Model.toAffine.f) =
      AdjoinRoot.mk curve11a3Model.toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk curve11a3Model.toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ curve11a3Model.toAffine.f).degree ≤ 2 := by
    have h1 : curve11a3Model.toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f curve11a3Model.toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ curve11a3Model.toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : ℚ,
      p %ₘ curve11a3Model.toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨4 * c0, 2 * c1, c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
    map_ofNat]
  ring

/-- `1`, `β`, `β²` are linearly independent over `ℚ` in `A`. -/
theorem coords_eq_zero (c0 c1 c2 : ℚ)
    (h : algebraMap ℚ 𝐀 c0 + algebraMap ℚ 𝐀 c1 * (2 * 𝐓) + algebraMap ℚ 𝐀 c2 * (2 * 𝐓) ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hpoly : AdjoinRoot.mk curve11a3Model.toAffine.f
      (C (4 * c2) * X ^ 2 + C (2 * c1) * X + C c0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
      map_ofNat]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : ℚ[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **`(1 − β)·s²` in coordinates.** With `4s = U + Vβ + Wβ²`,
`16·(1 − β)·s² = iii − ii·β − i·β²` (the forms of `ParityObstruction`). -/
theorem eta_mul_sq_coords (U V W : ℚ) (s : 𝐀)
    (hs : 4 * s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * (2 * 𝐓) + algebraMap ℚ 𝐀 W * (2 * 𝐓) ^ 2) :
    16 * ((1 - 2 * 𝐓) * s ^ 2) =
      algebraMap ℚ 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W) +
      algebraMap ℚ 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * (2 * 𝐓) ^ 2 := by
  have h16 : 16 * ((1 - 2 * 𝐓) * s ^ 2) = (1 - 2 * 𝐓) * (4 * s) ^ 2 := by ring
  rw [h16, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap ℚ 𝐀 U = u
  generalize algebraMap ℚ 𝐀 V = v
  generalize algebraMap ℚ 𝐀 W = w
  linear_combination (2 * ((-2 * w ^ 2 - 2 * v * w - v ^ 2 - 2 * u * w) +
    (-w ^ 2 - 2 * v * w) * (2 * 𝐓) + (-w ^ 2) * (2 * 𝐓) ^ 2)) * root_A_curve11a3Model_eq

/-- **No rational `x` has `x − T = η·s²`.** -/
theorem eta_mul_sq_ne_point (s : 𝐀) (x : ℚ) : (1 - 2 * 𝐓) * s ^ 2 ≠ algebraMap ℚ 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords s
  have hk := eta_mul_sq_coords U V W s hs
  rw [h] at hk
  have hz : algebraMap ℚ 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16 * x) +
      algebraMap ℚ 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2) + 8) * (2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero _ _ _ hz
  exact no_rat_point (U / 2) (V / 2) (W / 2) (by linear_combination (-1 / 4) * h2)
    (by linear_combination (-1 / 4) * h1)

/-- **`η` is not a square: `1 ≠ η·s²`.** -/
theorem eta_mul_sq_ne_one (s : 𝐀) : (1 - 2 * 𝐓) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords s
  have hk := eta_mul_sq_coords U V W s hs
  rw [h] at hk
  have hz : algebraMap ℚ 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16) +
      algebraMap ℚ 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero _ _ _ hz
  exact no_rat_one (U / 4) (V / 4) (W / 4) (by linear_combination (-1 / 16) * h2)
    (by linear_combination (-1 / 16) * h1) (by linear_combination (1 / 16) * h0)

/-! ### The descent image is trivial -/

/-- The class of `η` is not trivial. -/
theorem unitEta_ne_one : ((unitEta : curve11a3Model.toAffine.Aˣ) : curve11a3Model.toAffine.M) ≠ 1 := by
  intro h
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h
  obtain ⟨z, hz⟩ := h
  have hu : (unitEta : 𝐀) * ((unitEta⁻¹ : curve11a3Model.toAffine.Aˣ) : 𝐀) = 1 := Units.mul_inv _
  have key : (unitEta : 𝐀) * (z * ((unitEta⁻¹ : curve11a3Model.toAffine.Aˣ) : 𝐀)) ^ 2 = 1 := by
    rw [mul_pow, hz]
    linear_combination ((unitEta : 𝐀) * ((unitEta⁻¹ : curve11a3Model.toAffine.Aˣ) : 𝐀) + 1) * hu
  exact eta_mul_sq_ne_one _ key

open scoped Classical in
/-- **The class of `η` is not the class of a rational point.** -/
theorem unitEta_notMem_range_μ [DecidableEq ℚ] :
    ((unitEta : curve11a3Model.toAffine.Aˣ) : curve11a3Model.toAffine.M) ∉
      (μ (W := curve11a3Model.toAffine)).range := by
  rintro ⟨P, hP⟩
  have hP' : curve11a3Model.toAffine.μ₀ (Multiplicative.toAdd P) =
      ((unitEta : curve11a3Model.toAffine.Aˣ) : curve11a3Model.toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    exact unitEta_ne_one hP'.symm
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_curve11a3Model_ne_zero x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : (unitEta : curve11a3Model.toAffine.Aˣ) =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_curve11a3Model_ne_zero x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_curve11a3Model_ne_zero x)).unit)⁻¹ *
            unitEta := hz
      rw [hz', mul_inv_cancel_left]
    have hval := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, val_unitEta, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hval
    refine eta_mul_sq_ne_point ((z⁻¹ : curve11a3Model.toAffine.Aˣ) : 𝐀) x ?_
    rw [hval, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

/-- In a group with at most two elements, every element is `1` or a given non-trivial one. -/
theorem eq_one_or_eq_of_card_le_two {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2) {e : G}
    (he : e ≠ 1) (x : G) : x = 1 ∨ x = e := by
  classical
  by_contra hx
  rw [not_or] at hx
  have : Fintype G := Fintype.ofFinite G
  have hs : ({1, e, x} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he.symm, Ne.symm hx.1]),
      Finset.card_pair (Ne.symm hx.2)]
  have h3 := Finset.card_le_univ ({1, e, x} : Finset G)
  rw [hs, ← Nat.card_eq_fintype_card] at h3
  omega

open scoped Classical in
/-- **An unramified class of square norm is `1` or `[η]`.** `A(∅, 2)` has four elements, the norm
class is non-trivial at `−1`, so its kernel has at most two, and `1 ≠ [η]` lie in it. -/
theorem eq_one_or_eq_unitEta {m : curve11a3Model.toAffine.M}
    (hmA : m ∈ curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve11a3Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((unitEta : curve11a3Model.toAffine.Aˣ) : curve11a3Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve11a3Model
  have : Finite (curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve11a3Model.toAffine.normM.domRestrict
      (curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve11a3Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve11a3Model.toAffine.normM (QuotientGroup.mk (-1 : curve11a3Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  -- the class of `η` in the kernel
  let e : φ.ker := ⟨⟨_, unitEta_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]
    change curve11a3Model.toAffine.normM (unitEta : curve11a3Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_unitEta]⟩⟩
  have he : e ≠ 1 := fun h ↦ unitEta_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve11a3Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by
    rw [MonoidHom.mem_ker]
    exact hN⟩
  rcases eq_one_or_eq_of_card_le_two hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve11a3Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve11a3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve11a3Model.toAffine.M)) h)

open scoped Classical in
/-- **The image of the descent map of 11a3 is trivial**: every rational point is twice a rational
point. A class in the image is unramified and of square norm, so it is `1` or `[η]`; and `[η]` is
not the class of a point. -/
theorem range_μ_curve11a3Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve11a3Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve11a3Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rcases eq_one_or_eq_unitEta (selmerGroup₂_curve11a3Model_le_selmerGroupA_empty _ hSel)
    ((curve11a3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp hSel).1 with h | h
  · exact h
  · exact absurd (h ▸ hm) (@unitEta_notMem_range_μ fun a b ↦ Classical.propDecidable (a = b))

/-! ### The rank -/

/-- The points of the model and of 11a3 correspond under `y ↦ y − 1/2`. -/
noncomputable def pointEquiv11 :
    curve11a3Model.toAffine.Point ≃+ (curve11a3.baseChange ℚ).toAffine.Point := by
  rw [← variableChange11_smul]
  exact Point.addEquivVariableChange (curve11a3.baseChange ℚ) variableChange11

/-- The rank of the model is 0, whichever decidable equality the group law uses. -/
theorem finrank_point_curve11a3Model [inst : DecidableEq ℚ] :
    finrank ℤ curve11a3Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve11a3Model.toAffine.Point :=
    fg_point_of_numberField (W := curve11a3Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve11a3Model.toAffine.card_range_μ
  rw [@range_μ_curve11a3Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

/-- **The rank of 11a3 over `ℚ` is 0.** -/
theorem finrank_point_curve11a3 : finrank ℤ (curve11a3.baseChange ℚ).toAffine.Point = 0 := by
  rw [← pointEquiv11.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve11a3Model

/-- **`E(ℚ)` of 11a3 has exactly five elements**: the point at infinity and `(0, 0)`, `(0, −1)`,
`(1, 0)`, `(1, −1)`. Rank 0 makes every point torsion, and TauCeti's `card_torsion_curve11a3` counts
the torsion. As `E = X₁(11)`, these are the five rational cusps. -/
theorem card_point_curve11a3 : Nat.card (curve11a3.baseChange ℚ).toAffine.Point = 5 := by
  have hfg : AddGroup.FG (curve11a3.baseChange ℚ).toAffine.Point :=
    fg_point_of_numberField (W := (curve11a3.baseChange ℚ).toAffine)
  have : Module.Finite ℤ (curve11a3.baseChange ℚ).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ (curve11a3.baseChange ℚ).toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve11a3
  have htop : AddCommGroup.torsion (curve11a3.baseChange ℚ).toAffine.Point = ⊤ := by
    rw [eq_top_iff]
    intro P _
    exact (isAddTorsion_iff_isTorsion_int.mpr htors) P
  rw [← TauCeti.WorkedExamples.card_torsion_curve11a3, htop, AddSubgroup.card_top]

end TauTrack.ParityDescent
