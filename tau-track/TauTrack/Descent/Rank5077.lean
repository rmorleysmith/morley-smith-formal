module

public import TauTrack.Descent.Cubic20308
public import TauTrack.Descent.Rank389
public import TauTrack.Descent.RankLower5077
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
# The curve 5077a1 has rank exactly 3, and `E(ℚ) ≅ ℤ³`

`E : y² + y = x³ − 7x + 6` (Cremona's 5077a1, the curve of rank 3 of least conductor in Cremona's
tables and the LMFDB; Buhler–Gross–Zagier, Math. Comp. 44 (1985)). Completing
the square, `y ↦ y + 1/2`, gives the model `W : y² = f(x) = x³ − 7x + 25/4`, and `θ = 2x`
satisfies `θ³ − 28θ + 50 = 0`, so the étale algebra `ℚ[X]⧸(f)` of the 2-descent is the cubic
field `K` of polynomial discriminant 20308 (equal to `d_K`, since the cubic is Eisenstein at 2 and 5077 is
prime; not formalised). `Cubic20308`: at most two ideal classes, unit rank 2, and
`(θ − 2)` the only prime above 2, of norm 2.

* `selmerGroup₂_curve5077Model_le_selmerGroupA_empty`: **every Selmer class is unramified, at 2
  too.** Away from 2 the coefficients of `W` are integral and `disc f = 5077/16` has valuation at most 1 at every odd prime;
  at the one prime `(θ − 2)` above 2 the norm condition makes the valuation even
  (`ParityAtTwo`; `N(θ − 2) = −2`).
* `card_selmerGroupA_empty_curve5077Model_le`: `#A(∅, 2) = 2^(2+1) · #Cl[2] ≤ 16`.
* `card_selmerGroup₂_curve5077Model_le_eight`: **`#Sel₂(W/ℚ) ≤ 8`.** The norm class on
  `A(∅, 2)` kills `Sel₂` and is nontrivial at `−1`.
* `finrank_point_curve5077a1`: **`rank E(ℚ) = 3`**, with stage 8's
  `three_le_finrank_point_curve5077a1`.
* `card_selmerGroup₂_curve5077Model_eq_eight`: `#Sel₂ = 8`, so the image of `E(ℚ)/2E(ℚ)` fills `Sel₂`.
* `classNumber_factor_curve5077Model`: **`h(K) = 2`**, read off from the descent:
  `16 = 2·#Sel₂ ≤ #A(∅, 2) = 8·#Cl[2]`, so the class group is not trivial.
* `nonempty_addEquiv_point_curve5077a1`: **`E(ℚ) ≅ ℤ³`** (torsion-free by
  `torsion_curve5077a1_eq_bot`).

S51 stage 9(d)(iii) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open scoped NumberField

namespace TauTrack.Descent

/-! ### The model `y² = x³ − 7x + 25/4` -/

/-- The model `y² = x³ − 7x + 25/4` of 5077a1. -/
abbrev curve5077Model : WeierstrassCurve ℚ := ⟨0, 0, 0, -7, 25 / 4⟩

instance : curve5077Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve5077Model : curve5077Model.Δ = 5077 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve5077Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve5077Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` (`u = 1`, `r = s = 0`, `t = −1/2`) from 5077a1. -/
def variableChange5077 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange5077_smul :
    variableChange5077 • curve5077a1.baseChange ℚ = curve5077Model := by
  ext <;> simp [variableChange5077, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve5077a1] <;> norm_num

theorem f_curve5077Model : curve5077Model.toAffine.f = X ^ 3 - 7 * X + C (25 / 4) := by
  simp only [Affine.f, map_zero, zero_mul, add_zero, map_neg, neg_mul, map_ofNat]
  ring

theorem discr_f_curve5077Model : curve5077Model.toAffine.f.discr = 5077 / 16 := by
  rw [f_curve5077Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C, coeff_ofNat_mul]

/-! ### The cubic field: `f` is irreducible and `θ = 2T` is a root of `X³ − 28X + 50` -/

private theorem irreducible_map_cubic20308 :
    Irreducible ((X ^ 3 - 28 * X + 50 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h3
    generalize (m : ZMod 3) = y at h3
    revert y
    decide

/-- `X³ − 28X + 50` is irreducible over `ℤ` (no root modulo 3, and Gauss's lemma). -/
theorem irreducible_cubic20308_int : Irreducible (X ^ 3 - 28 * X + 50 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 - 28 * X + 50 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic20308

/-- `X³ − 28X + 50` is irreducible over `ℚ`. -/
theorem irreducible_cubic20308_rat : Irreducible (X ^ 3 - 28 * X + 50 : ℚ[X]) := by
  simpa using irreducible_map_cubic20308

/-- `f = X³ − 7X + 25/4` is irreducible over `ℚ`: a root `x` would give the root `2x` of
`X³ − 28X + 50`. -/
theorem irreducible_f_curve5077Model : Irreducible curve5077Model.toAffine.f := by
  rw [f_curve5077Model]
  have hd : (X ^ 3 - 7 * X + C (25 / 4) : ℚ[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  have hroot : IsRoot (X ^ 3 - 28 * X + 50 : ℚ[X]) (2 * x) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx ⊢
    linear_combination 8 * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic20308_rat hroot)
  have h3 : (X ^ 3 - 28 * X + 50 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve5077Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve5077Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve5077Model p.dvd

theorem coe_factor_curve5077Model (p : curve5077Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 - 7 * X + C (25 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve5077Model

instance (p : curve5077Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve5077Model_eq (p : curve5077Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - 7 * AdjoinRoot.root (p : ℚ[X]) + 25 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 - 7 * X + C (25 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve5077Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [map_ofNat] using h

/-- **The generator `θ = 2T` of the field factor**, an integer of minimal polynomial
`X³ − 28X + 50` that generates the field: the hypotheses of `Cubic20308`. -/
theorem exists_generator_curve5077Model (p : curve5077Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 28 * X + 50 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = 2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve5077Model_eq p
  have hri : _root_.IsIntegral ℤ (2 * r) := ⟨X ^ 3 - 28 * X + 50, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination 8 * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 28 * X + 50 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination 8 * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic20308_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified at 2 -/

theorem valuation_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) n

theorem valuation_a₄_curve5077Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve5077Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ ((-7 : ℤ) : ℚ) ≤ 1
  exact valuation_intCast_le_one v _

theorem valuation_a₆_curve5077Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve5077Model.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (25 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow,
    valuation_two_of_notMem hv, one_pow, inv_one, mul_one]
  exact_mod_cast valuation_intCast_le_one v 25

theorem exp_neg_one_le_valuation_discr_curve5077Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve5077Model.toAffine.f.discr := by
  have hsq : Squarefree (5077 : ℤ) :=
    Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 5077).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve5077Model, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_curve5077Model (p : curve5077Model.toAffine.f.Factors) :
    IsIntegralClosure (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve5077Model (p : curve5077Model.toAffine.f.Factors) :
    curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve5077Model (p : curve5077Model.toAffine.f.Factors)
    (b : curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve5077Model p b) =
      algebraMap (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))
        b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring**, for the field of discriminant 20308: the prime
above 2 is `(θ − 2)`, of norm `−2`. -/
theorem two_dvd_of_mem_primesAbove_curve5077Model (p : curve5077Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve5077Model p
  let e := factorEquivCurve5077Model p
  have he := algebraMap_factorEquivCurve5077Model p
  have h2w : (2 : curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveTwo, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm (θ - 2)} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic20308.eq_span_sub_two_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm (θ - 2)} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ ((θ - 2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic20308.norm_sub_two hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ - 2} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic20308.odd_norm_of_notMem_span_sub_two hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_curve5077Model (u : curve5077Model.toAffine.Aˣ)
    (hN : curve5077Model.toAffine.normM (u : curve5077Model.toAffine.M) = 1)
    (p : curve5077Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve5077Model.toAffine.f_ne_zero
      curve5077Model.toAffine.squarefree_f p (u : curve5077Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve5077Model.toAffine.f_ne_zero
    curve5077Model.toAffine.squarefree_f (u : curve5077Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_curve5077Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve5077Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve5077Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ by change v.valuation ℚ 0 ≤ 1; rw [map_zero]; exact zero_le)
    (fun v _ ↦ valuation_a₄_curve5077Model v)
    (fun v hv ↦ valuation_a₆_curve5077Model_of_notMem hv)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve5077Model_of_notMem hv) hm
  have hN := ((curve5077Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve5077Model p w hw _
      (by simpa using isSquare_norm_projFactor_curve5077Model u hN p)
  · exact hSp w hw

/-! ### `#A(∅, 2) ≤ 16` and `#Sel₂ ≤ 8` -/

/-- **`#A(∅, 2) = 8·#Cl[2]`**: the field factor has unit rank 2 (`Cubic20308`). -/
theorem card_selmerGroupA_empty_curve5077Model_eq :
    Nat.card (curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 8 * Nat.card (powMonoidHom 2 :
      ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve5077Model (default : curve5077Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 2 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic20308.units_rank_eq_two hmin hgen)
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu]
  norm_num

/-- **`#A(∅, 2) ≤ 16`**: the field factor has unit rank 2 and at most two ideal classes
(`Cubic20308`), so `#A(∅, 2) = 2^(2+1)·#Cl[2]` with `1 ≤ #Cl[2] ≤ 2`. -/
theorem card_selmerGroupA_empty_curve5077Model_le :
    0 < Nat.card (curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) ∧
      Nat.card (curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) ≤ 16 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve5077Model (default : curve5077Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 2 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic20308.units_rank_eq_two hmin hgen)
  let e := factorEquivCurve5077Model (default : curve5077Model.toAffine.f.Factors)
  have : Finite (ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) :=
    Finite.of_equiv _ (ClassGroup.mulEquiv e).symm.toEquiv
  have hc :
      Nat.card (ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) ≤ 2 := by
    rw [Nat.card_congr (ClassGroup.mulEquiv e).toEquiv, Nat.card_eq_fintype_card]
    exact Cubic20308.card_classGroup_le_two hmin hgen
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker ≤ 2 :=
    (Subgroup.card_le_card_group _).trans hc
  have hk0 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
    Nat.card_pos
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu]
  exact ⟨Nat.mul_pos (by norm_num) hk0, (Nat.mul_le_mul_left _ hk).trans (by norm_num)⟩

open scoped Classical in
/-- **`2·#Sel₂(W/ℚ) ≤ #A(∅, 2)`**, for every family `Loc` of auxiliary local conditions. The norm
class on `A(∅, 2)` kills `Sel₂` and is nontrivial at `−1`. -/
theorem two_mul_card_selmerGroup₂_curve5077Model_le {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    2 * Nat.card (curve5077Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤
      Nat.card (curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) := by
  have hA := card_selmerGroupA_empty_curve5077Model_le
  have : Finite (curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero hA.1.ne'
  let φ := curve5077Model.toAffine.normM.domRestrict
      (curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  have hker : Nat.card (curve5077Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤
      Nat.card φ.ker := by
    refine Nat.card_le_card_of_injective
      (fun m ↦ ⟨⟨m, selmerGroup₂_curve5077Model_le_selmerGroupA_empty _ m.2⟩, by
        have hm := (curve5077Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp m.2
        rw [MonoidHom.mem_ker]
        exact hm.1⟩) fun m m' h ↦ ?_
    exact Subtype.ext (congrArg (fun x : φ.ker ↦
      ((x : curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve5077Model.toAffine.M)) h)
  let n : curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve5077Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve5077Model.toAffine.normM (QuotientGroup.mk (-1 : curve5077Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := curve5077Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [← hmul]
  nlinarith

open scoped Classical in
/-- **`#Sel₂(W/ℚ) ≤ 8`**, from `2·#Sel₂ ≤ #A(∅, 2) ≤ 16`. -/
theorem card_selmerGroup₂_curve5077Model_le_eight {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve5077Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 8 := by
  have h := two_mul_card_selmerGroup₂_curve5077Model_le Loc
  have hA := card_selmerGroupA_empty_curve5077Model_le.2
  omega

/-! ### The rank -/

/-- The points of the model and of 5077a1 correspond under `y ↦ y − 1/2`. -/
noncomputable def pointEquiv5077 :
    curve5077Model.toAffine.Point ≃+ (curve5077a1.baseChange ℚ).toAffine.Point := by
  rw [← variableChange5077_smul]
  exact Point.addEquivVariableChange (curve5077a1.baseChange ℚ) variableChange5077

/-- `W(ℚ)[2]` is trivial, whichever decidable equality the group law is built from. -/
theorem card_ker_nsmul_two_curve5077Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve5077Model.toAffine.Point) 2).ker = 1 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  have hbot : (nsmulAddMonoidHom (α := curve5077Model.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hP
    have h : pointEquiv5077 P ∈ AddCommGroup.torsion (curve5077a1.baseChange ℚ).toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2, two_pos, by rw [← map_nsmul, hP, map_zero]⟩)
    rw [torsion_curve5077a1_eq_bot, AddSubgroup.mem_bot] at h
    exact pointEquiv5077.injective (h.trans (map_zero _).symm)
  rw [hbot, AddSubgroup.card_bot]

/-- The rank of the model is at most 3, whichever decidable equality the group law uses. -/
private theorem finrank_point_curve5077Model_le_three [inst : DecidableEq ℚ] :
    finrank ℤ curve5077Model.toAffine.Point ≤ 3 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve5077Model.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_curve5077Model fun a b ↦ Classical.propDecidable (a = b), mul_one] at h
  have h2 := h.trans (card_selmerGroup₂_curve5077Model_le_eight _)
  by_contra hr
  rw [not_le] at hr
  have h16 := Nat.pow_le_pow_right two_pos (hr : 4 ≤ _)
  omega

/-- **The rank of 5077a1 over `ℚ` is 3.** -/
theorem finrank_point_curve5077a1 :
    finrank ℤ (curve5077a1.baseChange ℚ).toAffine.Point = 3 := by
  refine le_antisymm ?_ three_le_finrank_point_curve5077a1
  rw [← pointEquiv5077.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve5077Model_le_three

/-- The rank of the model is 3, whichever decidable equality the group law uses. -/
theorem finrank_point_curve5077Model [inst : DecidableEq ℚ] :
    finrank ℤ curve5077Model.toAffine.Point = 3 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact pointEquiv5077.toIntLinearEquiv.finrank_eq.trans finrank_point_curve5077a1

open scoped Classical in
/-- **`#Sel₂ = 8`**: `2^rank · #E[2] = 8 ≤ #Sel₂ ≤ 8`, so the image of `E(ℚ)/2E(ℚ)` fills `Sel₂` (equal
finite cardinalities). -/
theorem card_selmerGroup₂_curve5077Model_eq_eight {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve5077Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 8 := by
  refine le_antisymm (card_selmerGroup₂_curve5077Model_le_eight Loc) ?_
  have h := curve5077Model.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [@card_ker_nsmul_two_curve5077Model fun a b ↦ Classical.propDecidable (a = b), mul_one,
    @finrank_point_curve5077Model fun a b ↦ Classical.propDecidable (a = b)] at h
  simpa using h

/-- **The class number of the cubic field `ℚ[X]⧸(X³ − 28X + 50)` is 2**, read off from the descent:
the three independent points give `#Sel₂ = 8`, and `2·#Sel₂ ≤ #A(∅, 2) = 8·#Cl[2]`, so
`#Cl[2] ≥ 2`; with `Cubic20308.classNumber_le_two`. -/
theorem classNumber_factor_curve5077Model (p : curve5077Model.toAffine.f.Factors) :
    classNumber (AdjoinRoot (p : ℚ[X])) = 2 := by
  obtain rfl : p = default := Subsingleton.elim _ _
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve5077Model (default : curve5077Model.toAffine.f.Factors)
  refine le_antisymm (Cubic20308.classNumber_le_two hmin hgen) ?_
  have h2 := two_mul_card_selmerGroup₂_curve5077Model_le (fun _ : Unit ↦ ℝ)
  rw [card_selmerGroup₂_curve5077Model_eq_eight, card_selmerGroupA_empty_curve5077Model_eq] at h2
  let e := factorEquivCurve5077Model (default : curve5077Model.toAffine.f.Factors)
  have : Finite (ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) :=
    Finite.of_equiv _ (ClassGroup.mulEquiv e).symm.toEquiv
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve5077Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker ≤
      classNumber (AdjoinRoot ((default : curve5077Model.toAffine.f.Factors) : ℚ[X])) := by
    refine (Subgroup.card_le_card_group _).trans ?_
    rw [Nat.card_congr (ClassGroup.mulEquiv e).toEquiv, Nat.card_eq_fintype_card]
    exact le_rfl
  omega

/-- `E(ℚ)` of 5077a1 is torsion-free. -/
instance : HasUniqueDiv (curve5077a1.baseChange ℚ).toAffine.Point where
  nsmul_right_injective _ hn a b h :=
    (AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mpr
      torsion_curve5077a1_eq_bot).eq_of_nsmul_eq_nsmul_of_addCommute hn (.all a b) h

/-- **`E(ℚ) ≅ ℤ³` for 5077a1.** -/
theorem nonempty_addEquiv_point_curve5077a1 :
    Nonempty ((curve5077a1.baseChange ℚ).toAffine.Point ≃+ (Fin 3 → ℤ)) :=
  ⟨(LinearEquiv.ofFinrankEq _ (Fin 3 → ℤ)
    (finrank_point_curve5077a1.trans (Module.finrank_fin_fun ℤ).symm)).toAddEquiv⟩

end TauTrack.Descent
