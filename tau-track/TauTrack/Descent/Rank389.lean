module

public import TauTrack.Descent.Cubic1556
public import TauTrack.Descent.Rank37
public import TauTrack.Descent.RankLower389
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RankBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.NumberTheory.NumberField.IntegralClosure
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# The curve 389a1 has rank exactly 2, and `E(ℚ) ≅ ℤ²`

`E : y² + y = x³ + x² − 2x` (Cremona's 389a1, the curve of rank 2 of least conductor in Cremona's
tables and the LMFDB). Completing the
square, `y ↦ y + 1/2`, gives the model `W : y² = f(x) = x³ + x² − 2x + 1/4`, and `θ = 2x` satisfies
`θ³ + 2θ² − 8θ + 2 = 0`, so the étale algebra `ℚ[X]⧸(f)` of the 2-descent is the cubic field `K`
of polynomial discriminant 1556 (equal to `d_K`, since the cubic is Eisenstein at 2 and 389 is prime;
not formalised). `Cubic1556`: class number 1, unit rank 2, and `(θ)` the only prime above 2, of norm 2.

* `selmerGroup₂_curve389Model_le_selmerGroupA_empty`: **every Selmer class is unramified, at 2
  too.** Away from 2 the coefficients of `W` are integral and `disc f = 389/16` has valuation at most 1 at every odd prime, so
  TauCeti's `selmerGroup₂_le_selmerGroupA` (which allows the `a₂` term) puts `Sel₂` in `A({2}, 2)`.
  At the one prime `(θ)` above 2, the norm condition makes the valuation even (`ParityAtTwo`).
* `card_selmerGroupA_empty_curve389Model`: `#A(∅, 2) = 2^(2+1) · #Cl[2] = 8`.
* `card_selmerGroup₂_curve389Model_le_four`: **`#Sel₂(W/ℚ) ≤ 4`.** The norm class on `A(∅, 2)`
  kills `Sel₂` and is nontrivial at `−1`. No cut at the real places is needed, and none is
  available: every unit of norm 1 already has the signs that `E(ℝ)` allows
  (`descent_389_5077.py`, block G).
* `finrank_point_curve389a1`: **`rank E(ℚ) = 2`**, with stage 8's `two_le_finrank_point_curve389a1`.
* `card_selmerGroup₂_curve389Model_eq_four`: `#Sel₂ = 4`, so the image of `E(ℚ)/2E(ℚ)` fills `Sel₂`.
* `nonempty_addEquiv_point_curve389a1`: **`E(ℚ) ≅ ℤ²`** (torsion-free by
  `torsion_curve389a1_eq_bot`).

S51 stage 9(d)(ii) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open scoped NumberField

namespace TauTrack.Descent

/-! ### The model `y² = x³ + x² − 2x + 1/4` -/

/-- The model `y² = x³ + x² − 2x + 1/4` of 389a1. -/
abbrev curve389Model : WeierstrassCurve ℚ := ⟨0, 1, 0, -2, 1 / 4⟩

instance : curve389Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve389Model : curve389Model.Δ = 389 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve389Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve389Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` (`u = 1`, `r = s = 0`, `t = −1/2`) from 389a1. -/
def variableChange389 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange389_smul : variableChange389 • curve389a1.baseChange ℚ = curve389Model := by
  ext <;> simp [variableChange389, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve389a1] <;> norm_num

theorem f_curve389Model : curve389Model.toAffine.f = X ^ 3 + X ^ 2 - 2 * X + C (1 / 4) := by
  simp only [Affine.f, map_one, one_mul, map_neg, neg_mul, map_ofNat]
  ring

theorem discr_f_curve389Model : curve389Model.toAffine.f.discr = 389 / 16 := by
  rw [f_curve389Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C, coeff_ofNat_mul]

/-! ### The cubic field: `f` is irreducible and `θ = 2T` is a root of `X³ + 2X² − 8X + 2` -/

private theorem irreducible_map_cubic1556 :
    Irreducible ((X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h5 := congrArg (Int.cast : ℤ → ZMod 5) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h5
    generalize (m : ZMod 5) = y at h5
    revert y
    decide

/-- `X³ + 2X² − 8X + 2` is irreducible over `ℤ` (no root modulo 5, and Gauss's lemma). -/
theorem irreducible_cubic1556_int : Irreducible (X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic1556

/-- `X³ + 2X² − 8X + 2` is irreducible over `ℚ`. -/
theorem irreducible_cubic1556_rat : Irreducible (X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℚ[X]) := by
  simpa using irreducible_map_cubic1556

/-- `f = X³ + X² − 2X + 1/4` is irreducible over `ℚ`: a root `x` would give the root `2x` of
`X³ + 2X² − 8X + 2`. -/
theorem irreducible_f_curve389Model : Irreducible curve389Model.toAffine.f := by
  rw [f_curve389Model]
  have hd : (X ^ 3 + X ^ 2 - 2 * X + C (1 / 4) : ℚ[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  have hroot : IsRoot (X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℚ[X]) (2 * x) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx ⊢
    linear_combination 8 * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic1556_rat hroot)
  have h3 : (X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve389Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve389Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve389Model p.dvd

theorem coe_factor_curve389Model (p : curve389Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + X ^ 2 - 2 * X + C (1 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve389Model

instance (p : curve389Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve389Model_eq (p : curve389Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 + AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      2 * AdjoinRoot.root (p : ℚ[X]) + 1 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 + X ^ 2 - 2 * X + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve389Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [map_ofNat] using h

/-- **The generator `θ = 2T` of the field factor**, an integer of minimal polynomial
`X³ + 2X² − 8X + 2` that generates the field: the hypotheses of `Cubic1556`. -/
theorem exists_generator_curve389Model (p : curve389Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + 2 * X ^ 2 - 8 * X + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = 2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve389Model_eq p
  have hri : _root_.IsIntegral ℤ (2 * r) := ⟨X ^ 3 + 2 * X ^ 2 - 8 * X + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination 8 * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + 2 * X ^ 2 - 8 * X + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination 8 * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic1556_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified at 2 -/

theorem valuation_a₄_curve389Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve389Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ (-2) ≤ 1
  rw [Valuation.map_neg, valuation_two_of_notMem hv]

theorem valuation_a₆_curve389Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve389Model.toAffine.a₆ = 1 := by
  change v.valuation ℚ (1 / 4) = 1
  rw [one_div, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, valuation_two_of_notMem hv,
    one_pow, inv_one]

theorem exp_neg_one_le_valuation_discr_curve389Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve389Model.toAffine.f.discr := by
  have hsq : Squarefree (389 : ℤ) :=
    Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 389).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve389Model, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_curve389Model (p : curve389Model.toAffine.f.Factors) :
    IsIntegralClosure (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve389Model (p : curve389Model.toAffine.f.Factors) :
    curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve389Model (p : curve389Model.toAffine.f.Factors)
    (b : curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquivCurve389Model p b) =
      algebraMap (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring**, for the field of discriminant 1556. -/
theorem two_dvd_of_mem_primesAbove_curve389Model (p : curve389Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve389Model p
  let e := factorEquivCurve389Model p
  have he := algebraMap_factorEquivCurve389Model p
  have h2w : (2 : curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveTwo, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic1556.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic1556.norm_generator hmin hgen,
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
    exact (Int.not_even_iff_odd.mpr (Cubic1556.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_curve389Model (u : curve389Model.toAffine.Aˣ)
    (hN : curve389Model.toAffine.normM (u : curve389Model.toAffine.M) = 1)
    (p : curve389Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve389Model.toAffine.f_ne_zero
      curve389Model.toAffine.squarefree_f p (u : curve389Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve389Model.toAffine.f_ne_zero
    curve389Model.toAffine.squarefree_f (u : curve389Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_curve389Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve389Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve389Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ by change v.valuation ℚ 1 ≤ 1; rw [map_one])
    (fun v hv ↦ valuation_a₄_curve389Model_of_notMem hv)
    (fun v hv ↦ (valuation_a₆_curve389Model_of_notMem hv).le)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve389Model_of_notMem hv) hm
  have hN := ((curve389Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve389Model p w hw _
      (by simpa using isSquare_norm_projFactor_curve389Model u hN p)
  · exact hSp w hw

/-! ### `#A(∅, 2) = 8` and `#Sel₂ ≤ 4` -/

/-- **`#A(∅, 2) = 8`**: the field factor has unit rank 2 and class number 1 (`Cubic1556`). -/
theorem card_selmerGroupA_empty_curve389Model :
    Nat.card (curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 8 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve389Model (default : curve389Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 2 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic1556.units_rank_eq_two hmin hgen)
  have hpid : IsPrincipalIdealRing (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic1556.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve389Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-- The norm classes `ℚ^×/ℚ^{×2}`. -/
abbrev NormClass : Type := ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range

open scoped Classical in
/-- **`#Sel₂(W/ℚ) ≤ 4`**, for every family `Loc` of auxiliary local conditions (no real cut is
used). The norm class on `A(∅, 2)` kills `Sel₂` and is nontrivial at `−1`. -/
theorem card_selmerGroup₂_curve389Model_le_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve389Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 4 := by
  have hA := card_selmerGroupA_empty_curve389Model
  have : Finite (curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve389Model.toAffine.normM.domRestrict
      (curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  have hker : Nat.card (curve389Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤
      Nat.card φ.ker := by
    refine Nat.card_le_card_of_injective
      (fun m ↦ ⟨⟨m, selmerGroup₂_curve389Model_le_selmerGroupA_empty _ m.2⟩, by
        have hm := (curve389Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp m.2
        rw [MonoidHom.mem_ker]
        exact hm.1⟩) fun m m' h ↦ ?_
    exact Subtype.ext (congrArg (fun x : φ.ker ↦
      ((x : curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve389Model.toAffine.M)) h)
  let n : curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve389Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve389Model.toAffine.normM (QuotientGroup.mk (-1 : curve389Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := curve389Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  nlinarith

/-! ### The rank -/

/-- The points of the model and of 389a1 correspond under `y ↦ y − 1/2`. -/
noncomputable def pointEquiv389 :
    curve389Model.toAffine.Point ≃+ (curve389a1.baseChange ℚ).toAffine.Point := by
  rw [← variableChange389_smul]
  exact Point.addEquivVariableChange (curve389a1.baseChange ℚ) variableChange389

/-- `W(ℚ)[2]` is trivial, whichever decidable equality the group law is built from. -/
theorem card_ker_nsmul_two_curve389Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve389Model.toAffine.Point) 2).ker = 1 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  have hbot : (nsmulAddMonoidHom (α := curve389Model.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hP
    have h : pointEquiv389 P ∈ AddCommGroup.torsion (curve389a1.baseChange ℚ).toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2, two_pos, by rw [← map_nsmul, hP, map_zero]⟩)
    rw [torsion_curve389a1_eq_bot, AddSubgroup.mem_bot] at h
    exact pointEquiv389.injective (h.trans (map_zero _).symm)
  rw [hbot, AddSubgroup.card_bot]

/-- The rank of the model is at most 2, whichever decidable equality the group law uses. -/
private theorem finrank_point_curve389Model_le_two [inst : DecidableEq ℚ] :
    finrank ℤ curve389Model.toAffine.Point ≤ 2 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve389Model.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_curve389Model fun a b ↦ Classical.propDecidable (a = b), mul_one] at h
  have h2 := h.trans (card_selmerGroup₂_curve389Model_le_four _)
  by_contra hr
  rw [not_le] at hr
  have h8 := Nat.pow_le_pow_right two_pos (hr : 3 ≤ _)
  omega

/-- **The rank of 389a1 over `ℚ` is 2.** -/
theorem finrank_point_curve389a1 : finrank ℤ (curve389a1.baseChange ℚ).toAffine.Point = 2 := by
  refine le_antisymm ?_ two_le_finrank_point_curve389a1
  rw [← pointEquiv389.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve389Model_le_two

/-- The rank of the model is 2, whichever decidable equality the group law uses. -/
theorem finrank_point_curve389Model [inst : DecidableEq ℚ] :
    finrank ℤ curve389Model.toAffine.Point = 2 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact pointEquiv389.toIntLinearEquiv.finrank_eq.trans finrank_point_curve389a1

open scoped Classical in
/-- **`#Sel₂ = 4`**: `2^rank · #E[2] = 4 ≤ #Sel₂ ≤ 4`, so the image of `E(ℚ)/2E(ℚ)` fills `Sel₂` (equal
finite cardinalities). -/
theorem card_selmerGroup₂_curve389Model_eq_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve389Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 4 := by
  refine le_antisymm (card_selmerGroup₂_curve389Model_le_four Loc) ?_
  have h := curve389Model.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [@card_ker_nsmul_two_curve389Model fun a b ↦ Classical.propDecidable (a = b), mul_one,
    @finrank_point_curve389Model fun a b ↦ Classical.propDecidable (a = b)] at h
  simpa using h

/-- `E(ℚ)` of 389a1 is torsion-free. -/
instance : HasUniqueDiv (curve389a1.baseChange ℚ).toAffine.Point where
  nsmul_right_injective _ hn a b h :=
    (AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mpr
      torsion_curve389a1_eq_bot).eq_of_nsmul_eq_nsmul_of_addCommute hn (.all a b) h

/-- **`E(ℚ) ≅ ℤ²` for 389a1.** -/
theorem nonempty_addEquiv_point_curve389a1 :
    Nonempty ((curve389a1.baseChange ℚ).toAffine.Point ≃+ (Fin 2 → ℤ)) :=
  ⟨(LinearEquiv.ofFinrankEq _ (Fin 2 → ℤ)
    (finrank_point_curve389a1.trans (Module.finrank_fin_fun ℤ).symm)).toAddEquiv⟩

end TauTrack.Descent
