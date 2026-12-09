module

public import TauTrack.Descent.ParityAtTwo
public import TauTrack.Descent.RankLower5077
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RankBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RealPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.NumberTheory.NumberField.IntegralClosure
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import Mathlib.Tactic

/-!
# The curve 37a1 has rank exactly 1, and `E(ℚ) ≅ ℤ`

`E : y² + y = x³ − x` (Cremona's 37a1). Completing the square, `y ↦ y + 1/2`, gives the model
`W : y² = f(x) = x³ − x + 1/4`, and `θ = 2x` satisfies `θ³ − 4θ + 2 = 0`, so the étale algebra
`ℚ[X]⧸(f)` of the 2-descent is the cubic field `K = ℚ(θ)`. Its polynomial discriminant is 148; this
equals `d_K` (the cubic is Eisenstein at 2 and 37 is prime), which is not formalised. TauCeti's
`Cubic148` gives class number 1 and unit rank 2; `ParityAtTwo` (`Cubic148.eq_span_generator_of_two_mem`)
gives that `(θ)` is the only prime above 2, of norm 2 (so `(2) = (θ)³`; not stated in Lean).

* `selmerGroup₂_curve37Model_le_selmerGroupA_empty`: **every Selmer class is unramified, at 2
  too.** Away from 2 the coefficients of `W` are integral and `disc f = 37/16` has valuation at most
  1 at every odd prime (37 is squarefree), so TauCeti's `selmerGroup₂_le_selmerGroupA` puts `Sel₂`
  in `A({2}, 2)`. At the one prime `(θ)` above 2, the
  norm condition makes the valuation even (`ParityAtTwo`: `v_θ(u) = −v₂(N u)`).
* `card_selmerGroupA_empty_curve37Model`: `#A(∅, 2) = 2^(2+1) · #Cl[2] = 8`.
* `card_selmerGroup₂_curve37Model_le_two`: **`#Sel₂(W/ℚ) ≤ 2`.** On `A(∅, 2)` the pair (norm class, sign at the
  smallest real root `e` of `f`) takes four values: `1`, its value at `−1` (norm `−1`), at
  `t = 2T − 1` (the unit `θ − 1`, of norm 1, negative at `e ≈ −1.107`), and their product. The
  Selmer group lies in the kernel.
* `finrank_point_curve37a1`: **`rank E(ℚ) = 1`**, with TauCeti's `finrank_point_curve37a1_pos`.
* `nonempty_addEquiv_int_point_curve37a1`: **`E(ℚ) ≅ ℤ`** (torsion-free by
  `torsion_curve37a1_eq_bot`).

For 11a3 the norm leaves one class, which a parity descent excludes (`TauTrack.ParityDescent.Rank11`). Here the norm alone
removes 2, because `(θ)` is the only prime above 2, principal, of norm 2.

Batch S51 (`docs/batches/S51-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauCeti.WorkedExamples (curve37a1 finrank_point_curve37a1_pos)
open scoped NumberField

namespace TauTrack.Descent

/-! ### The model `y² = x³ − x + 1/4` -/

/-- The model `y² = x³ − x + 1/4` of 37a1. -/
abbrev curve37Model : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 1 / 4⟩

instance : curve37Model.IsShortNF := ⟨rfl, rfl, rfl⟩

theorem Δ_curve37Model : curve37Model.Δ = 37 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve37Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve37Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` (`u = 1`, `r = s = 0`, `t = −1/2`) from 37a1. -/
def variableChange37 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange37_smul : variableChange37 • curve37a1.baseChange ℚ = curve37Model := by
  ext <;> simp [variableChange37, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve37a1] <;> norm_num

theorem f_curve37Model : curve37Model.toAffine.f = X ^ 3 - X + C (1 / 4) := by
  simp [Affine.f, sub_eq_add_neg]

theorem discr_f_curve37Model : curve37Model.toAffine.f.discr = 37 / 16 := by
  rw [f_curve37Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]

/-! ### The cubic field: `f` is irreducible and `θ = 2T` is a root of `X³ − 4X + 2` -/

private theorem irreducible_map_cubic148 :
    Irreducible ((X ^ 3 - 4 * X + 2 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h3
    generalize (m : ZMod 3) = y at h3
    revert y
    decide

/-- `X³ − 4X + 2` is irreducible over `ℤ` (no root modulo 3, and Gauss's lemma). -/
theorem irreducible_cubic148_int : Irreducible (X ^ 3 - 4 * X + 2 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 - 4 * X + 2 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic148

/-- `X³ − 4X + 2` is irreducible over `ℚ`. -/
theorem irreducible_cubic148_rat : Irreducible (X ^ 3 - 4 * X + 2 : ℚ[X]) := by
  simpa using irreducible_map_cubic148

/-- `f = X³ − X + 1/4` is irreducible over `ℚ`: a root `x` would give the root `2x` of
`X³ − 4X + 2`. -/
theorem irreducible_f_curve37Model : Irreducible curve37Model.toAffine.f := by
  rw [f_curve37Model]
  have hd : (X ^ 3 - X + C (1 / 4) : ℚ[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  have hroot : IsRoot (X ^ 3 - 4 * X + 2 : ℚ[X]) (2 * x) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx ⊢
    linear_combination 8 * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic148_rat hroot)
  have h3 : (X ^ 3 - 4 * X + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve37Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve37Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve37Model p.dvd

theorem coe_factor_curve37Model (p : curve37Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 - X + C (1 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve37Model

instance (p : curve37Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve37Model_eq (p : curve37Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - AdjoinRoot.root (p : ℚ[X]) + 1 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 - X + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve37Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa using h

/-- **The generator `θ = 2T` of the field factor**, an integer of minimal polynomial
`X³ − 4X + 2` that generates the field: the hypotheses of TauCeti's `Cubic148`. -/
theorem exists_generator_curve37Model (p : curve37Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 4 * X + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = 2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve37Model_eq p
  have hri : _root_.IsIntegral ℤ (2 * r) := ⟨X ^ 3 - 4 * X + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination 8 * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 4 * X + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination 8 * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic148_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified at 2 -/

/-- The places `v` of `ℚ` at which `2` is not a unit: the one place `2`. -/
def placesAboveTwo : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_two_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAboveTwo) :
    v.valuation ℚ 2 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv

theorem valuation_a₆_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAboveTwo) :
    v.valuation ℚ curve37Model.toAffine.a₆ = 1 := by
  change v.valuation ℚ (1 / 4) = 1
  rw [one_div, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, valuation_two_of_notMem hv,
    one_pow, inv_one]

theorem exp_neg_one_le_valuation_discr_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve37Model.toAffine.f.discr := by
  have hsq : Squarefree (37 : ℤ) := Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 37).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve37Model, div_eq_mul_inv, map_mul, map_inv₀, show (16 : ℚ) = 2 ^ 4 by norm_num,
    map_pow, valuation_two_of_notMem hv, one_pow, inv_one, mul_one]
  exact_mod_cast h

/-- TauCeti's factor ring, the integral closure of `𝓞 ℚ` in the field factor, is also the integral
closure of `ℤ` there (`TauCeti.IsIntegralClosure.tower_bot`). -/
instance isIntegralClosure_factor (p : curve37Model.toAffine.f.Factors) :
    IsIntegralClosure (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve37Model (p : curve37Model.toAffine.f.Factors) :
    curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquiv (p : curve37Model.toAffine.f.Factors)
    (b : curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquivCurve37Model p b) =
      algebraMap (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring.** At a prime `w` above 2 of the integral closure
of `𝓞 ℚ` in the field factor, a unit whose norm is a square has even valuation. The prime is
`(θ)`, transported from `𝓞 K` along `IsIntegralClosure.equiv`. -/
theorem two_dvd_of_mem_primesAbove_curve37Model (p : curve37Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve37Model p
  let e := factorEquivCurve37Model p
  have he := algebraMap_factorEquiv p
  have h2w : (2 : curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveTwo, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic148.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, TauCeti.NumberField.Cubic148.norm_generator hmin hgen,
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
    exact (Int.not_even_iff_odd.mpr (Cubic148.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- The norm condition, componentwise: a unit of `W.A` with square norm class has a component of
square norm in the (single) field factor. -/
theorem isSquare_norm_projFactor_curve37Model (u : curve37Model.toAffine.Aˣ)
    (hN : curve37Model.toAffine.normM (u : curve37Model.toAffine.M) = 1)
    (p : curve37Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve37Model.toAffine.f_ne_zero
      curve37Model.toAffine.squarefree_f p (u : curve37Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve37Model.toAffine.f_ne_zero
    curve37Model.toAffine.squarefree_f (u : curve37Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**: unramified at every prime, including
the prime `(θ)` above 2. -/
theorem selmerGroup₂_curve37Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve37Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ by simp) (fun v _ ↦ by simp) (fun v hv ↦ (valuation_a₆_of_notMem hv).le)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_of_notMem hv) hm
  have hN := ((curve37Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve37Model p w hw _ (by simpa using isSquare_norm_projFactor_curve37Model u hN p)
  · exact hSp w hw

/-! ### `#A(∅, 2) = 8` -/

/-- **`#A(∅, 2) = 8`**: the field factor has unit rank 2 and class number 1 (`Cubic148`). -/
theorem card_selmerGroupA_empty_curve37Model :
    Nat.card (curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 8 := by
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve37Model (default : curve37Model.toAffine.f.Factors)
  have hu : finrank ℤ (Additive (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 2 :=
    (finrank_units_integralClosure ℚ _).trans
      (TauCeti.NumberField.Cubic148.units_rank_eq_two hmin hgen)
  have hpid : IsPrincipalIdealRing (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr
      (TauCeti.NumberField.Cubic148.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker := Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The cuts: the norm class, and the sign at the smallest real root -/

theorem f_baseChange_real : (curve37Model.baseChange ℝ).toAffine.f = X ^ 3 - X + C (1 / 4) := by
  simp [Affine.f, sub_eq_add_neg]

/-- The smallest real root `e ≈ −1.107` of `x³ − x + 1/4`; it is below `1/2`. -/
theorem exists_smallest_root_curve37Model : ∃ e : ℝ, (curve37Model.baseChange ℝ).toAffine.f.eval e = 0 ∧
    (∀ x, (curve37Model.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x) ∧ e < 1 / 2 := by
  have hP0 := (curve37Model.baseChange ℝ).toAffine.monic_f.ne_zero
  have hP := f_baseChange_real
  obtain ⟨x₀, hx₀, hx₀P⟩ : ∃ x₀ ∈ Set.Icc (-2 : ℝ) (-1),
      (curve37Model.baseChange ℝ).toAffine.f.eval x₀ = 0 := by
    have h := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1)
      ((curve37Model.baseChange ℝ).toAffine.f.continuous.continuousOn)
    refine h ⟨?_, ?_⟩ <;> simp only [hP] <;> norm_num
  have hmem : x₀ ∈ (curve37Model.baseChange ℝ).toAffine.f.roots.toFinset := by
    simpa [Multiset.mem_toFinset, mem_roots hP0] using hx₀P
  refine ⟨_, ?_, fun x hx ↦ Finset.min'_le _ _ ?_,
    lt_of_le_of_lt (Finset.min'_le _ _ hmem) (by linarith [hx₀.2])⟩
  · have := Finset.min'_mem _ ⟨x₀, hmem⟩
    simpa [Multiset.mem_toFinset, mem_roots hP0] using this
  · simpa [Multiset.mem_toFinset, mem_roots hP0] using hx

theorem root_A_eq : 4 * AdjoinRoot.root curve37Model.toAffine.f ^ 3 -
    4 * AdjoinRoot.root curve37Model.toAffine.f + 1 = 0 := by
  have h : aeval (AdjoinRoot.root curve37Model.toAffine.f) (X ^ 3 - X + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve37Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at h
  have h4 : (4 : curve37Model.toAffine.A) * algebraMap ℚ curve37Model.toAffine.A (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ curve37Model.toAffine.A) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h4

/-- The unit `t = 2T − 1` of `W.A`, with inverse `4T² + 2T − 3`: in the field factor it is the
unit `θ − 1` of `𝓞 K`. -/
noncomputable def unitT37 : curve37Model.toAffine.Aˣ where
  val := 2 * AdjoinRoot.root curve37Model.toAffine.f - 1
  inv := 4 * AdjoinRoot.root curve37Model.toAffine.f ^ 2 +
    2 * AdjoinRoot.root curve37Model.toAffine.f - 3
  val_inv := by linear_combination 2 * root_A_eq
  inv_val := by linear_combination 2 * root_A_eq

theorem val_unitT37 : (unitT37 : curve37Model.toAffine.A) =
    2 * AdjoinRoot.root curve37Model.toAffine.f - 1 := rfl

/-- `N(2T − 1) = (−2)³ · f(1/2) = 1`. -/
theorem norm_unitT37 : Algebra.norm ℚ (unitT37 : curve37Model.toAffine.A) = 1 := by
  have h : (unitT37 : curve37Model.toAffine.A) = algebraMap ℚ curve37Model.toAffine.A (-2) *
      (AdjoinRoot.of curve37Model.toAffine.f (1 / 2) -
        AdjoinRoot.root curve37Model.toAffine.f) := by
    rw [val_unitT37, ← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul,
      show (-2 : ℚ) * (1 / 2) = -1 by norm_num]
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hfin : finrank ℚ curve37Model.toAffine.A = 3 := by
    rw [(AdjoinRoot.powerBasis curve37Model.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_f]
  rw [h, map_mul, Algebra.norm_algebraMap, hfin,
    AdjoinRoot.norm_algebraMap_sub_root curve37Model.toAffine.monic_f, f_curve37Model]
  norm_num

/-- `t` is a unit of the ring of integers, so its class is unramified everywhere. -/
theorem unitT37_mem_selmerGroupA :
    ((unitT37 : curve37Model.toAffine.Aˣ) : curve37Model.toAffine.M) ∈
      curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve37Model p
  have hθ' : algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) θ =
      2 * AdjoinRoot.root (p : ℚ[X]) := hθ
  have heq : θ ^ 3 - 4 * θ + 2 = 0 := by
    have h := minpoly.aeval ℤ θ
    rw [hmin] at h
    have h4 : aeval θ (4 : ℤ[X]) = (4 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 4
    have h2 : aeval θ (2 : ℤ[X]) = (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 2
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, h4, h2] using h
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨θ - 1, θ ^ 2 + θ - 3, by linear_combination heq, by linear_combination heq⟩
  have hb : Units.map (algebraMap (curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve37Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve37Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve37Model.toAffine.f_ne_zero
        curve37Model.toAffine.squarefree_f p).toRingHom.toMonoidHom unitT37 := by
    ext
    have hroot := AdjoinRoot.projFactor_mk curve37Model.toAffine.f_ne_zero
      curve37Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    have hproj : AdjoinRoot.projFactor curve37Model.toAffine.f_ne_zero
        curve37Model.toAffine.squarefree_f p (2 * AdjoinRoot.root curve37Model.toAffine.f - 1) =
        2 * AdjoinRoot.root (p : ℚ[X]) - 1 := by
      rw [map_sub, map_mul, map_ofNat, map_one, hroot]
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquiv, RingEquiv.apply_symm_apply, val_unitT37]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (θ - 1) = _
    rw [map_sub, map_one, hθ']
    exact hproj.symm
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

/-- The pair (norm class in `ℚ`, sign class in `ℝ`). -/
abbrev ClassPair37 : Type :=
  (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) × (ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range)

open scoped Classical in
/-- **`#Sel₂(W/ℚ) ≤ 2`.** The pair (norm class, sign at `e`) on `A(∅, 2)` kills `Sel₂` and takes
the four values `1`, `φ(−1)`, `φ(t)`, `φ(−1)φ(t)`. -/
theorem card_selmerGroup₂_curve37Model_le_two :
    Nat.card (curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)) ≤ 2 := by
  obtain ⟨e, he, hmin, he2⟩ := exists_smallest_root_curve37Model
  have hA := card_selmerGroupA_empty_curve37Model
  have : Finite (curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := (curve37Model.toAffine.normM.prod
      (((curve37Model.baseChange ℝ).toAffine.evalM he).comp
        (curve37Model.toAffine.localRes ℝ))).domRestrict
      (curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  -- the Selmer group lies in the kernel
  have hker : Nat.card (curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) fun _ : Unit ↦ ℝ) ≤
      Nat.card φ.ker := by
    refine Nat.card_le_card_of_injective (fun m ↦ ⟨⟨m, selmerGroup₂_curve37Model_le_selmerGroupA_empty _ m.2⟩,
      by
        have hm := (curve37Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp m.2
        have hR := (mem_localCondition_real_iff curve37Model.toAffine he hmin _).mp (hm.2.2 ())
        rw [MonoidHom.mem_ker]
        exact Prod.ext hm.1 hR.2⟩) fun m m' h ↦ ?_
    exact Subtype.ext (congrArg (fun x : φ.ker ↦
      ((x : curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve37Model.toAffine.M)) h)
  -- the two values
  let n : curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve37Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  let t : curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := ⟨_, unitT37_mem_selmerGroupA⟩
  have hn1 : (φ n).1 ≠ 1 := by
    change curve37Model.toAffine.normM (QuotientGroup.mk (-1 : curve37Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have ht1 : (φ t).1 = 1 := by
    change curve37Model.toAffine.normM (unitT37 : curve37Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_unitT37]⟩
  have ht2 : (φ t).2 ≠ 1 := by
    change (curve37Model.baseChange ℝ).toAffine.evalM he
      (curve37Model.toAffine.localRes ℝ (unitT37 : curve37Model.toAffine.M)) ≠ 1
    have hroot : curve37Model.toAffine.mapA ℝ (AdjoinRoot.root curve37Model.toAffine.f) =
        AdjoinRoot.root (curve37Model.baseChange ℝ).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    rw [localRes_mk, Ne, evalM_mk_eq_one_iff_real]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitT37, map_sub,
      map_mul, map_ofNat, map_one, hroot, evalA_root]
    linarith
  -- four distinct values in the range
  have hrange : 4 ≤ Nat.card
      (MonoidHom.range (G := curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ)
    have h₁ : (1 : _ × _) ≠ φ n := fun h ↦ hn1 (by rw [← h]; rfl)
    have h₂ : (1 : _ × _) ≠ φ t := fun h ↦ ht2 (by rw [← h]; rfl)
    have h₃ : (1 : _ × _) ≠ φ n * φ t := fun h ↦ hn1 (by
      have h' := congrArg Prod.fst h
      rw [Prod.fst_one, Prod.fst_mul, ht1, mul_one] at h'
      exact h'.symm)
    have h₄ : φ n ≠ φ t := fun h ↦ hn1 (by rw [h]; exact ht1)
    have h₅ : φ n ≠ φ n * φ t := fun h ↦ ht2 (by
      have h' := congrArg Prod.snd h
      rw [Prod.snd_mul] at h'
      have h'' : (φ n).2⁻¹ * (φ n).2 = (φ n).2⁻¹ * ((φ n).2 * (φ t).2) := by rw [← h']
      rw [inv_mul_cancel_left, inv_mul_cancel] at h''
      exact h''.symm)
    have h₆ : φ t ≠ φ n * φ t := fun h ↦ hn1 (by
      have h' := congrArg Prod.fst h
      rw [Prod.fst_mul, ht1, mul_one] at h'
      exact h'.symm)
    let s : Finset (_ × _) := {1, φ n, φ t, φ n * φ t}
    have hs : s.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁, h₂, h₃]),
        Finset.card_insert_of_notMem (by simp [h₄, h₅]), Finset.card_pair h₆]
    have hsub : (s : Set ClassPair37) ⊆
        (MonoidHom.range (G := curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ :
          Set ClassPair37) := by
      intro x hx
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact ⟨n, rfl⟩
      · exact ⟨t, rfl⟩
      · exact Subgroup.mul_mem _ ⟨n, rfl⟩ ⟨t, rfl⟩
    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)
    rw [Set.ncard_coe_finset, hs] at h
    rwa [← Nat.card_coe_set_eq] at h
  have hmul := Subgroup.card_ker_mul_card_range
    (G := curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := ClassPair37) φ
  rw [hA] at hmul
  nlinarith

/-! ### The rank -/

/-- The points of the model and of 37a1 correspond under `y ↦ y − 1/2`. -/
noncomputable def pointEquiv37 :
    curve37Model.toAffine.Point ≃+ (curve37a1.baseChange ℚ).toAffine.Point := by
  rw [← variableChange37_smul]
  exact Point.addEquivVariableChange (curve37a1.baseChange ℚ) variableChange37

/-- `W(ℚ)[2]` is trivial, whichever decidable equality the group law is built from. -/
theorem card_ker_nsmul_two_curve37Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).ker = 1 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  have hbot : (nsmulAddMonoidHom (α := curve37Model.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hP
    have h : pointEquiv37 P ∈ AddCommGroup.torsion (curve37a1.baseChange ℚ).toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2, two_pos, by rw [← map_nsmul, hP, map_zero]⟩)
    rw [torsion_curve37a1_eq_bot, AddSubgroup.mem_bot] at h
    exact pointEquiv37.injective (h.trans (map_zero _).symm)
  rw [hbot, AddSubgroup.card_bot]

/-- The rank of the model is at most 1, whichever decidable equality the group law uses. -/
private theorem finrank_point_curve37Model_le_one [inst : DecidableEq ℚ] :
    finrank ℤ curve37Model.toAffine.Point ≤ 1 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve37Model.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_curve37Model fun a b ↦ Classical.propDecidable (a = b), mul_one] at h
  have h2 := h.trans card_selmerGroup₂_curve37Model_le_two
  by_contra hr
  rw [not_le] at hr
  have h4 := Nat.pow_le_pow_right two_pos (hr : 2 ≤ _)
  omega

/-- **The rank of 37a1 over `ℚ` is 1.** -/
theorem finrank_point_curve37a1 : finrank ℤ (curve37a1.baseChange ℚ).toAffine.Point = 1 := by
  refine le_antisymm ?_ finrank_point_curve37a1_pos
  rw [← pointEquiv37.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve37Model_le_one

/-- The rank of the model is 1, whichever decidable equality the group law uses. -/
theorem finrank_point_curve37Model [inst : DecidableEq ℚ] :
    finrank ℤ curve37Model.toAffine.Point = 1 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact pointEquiv37.toIntLinearEquiv.finrank_eq.trans finrank_point_curve37a1

open scoped Classical in
/-- **`#Sel₂ = 2`**: `2^rank · #E[2] = 2 ≤ #Sel₂ ≤ 2`, so the image of `E(ℚ)/2E(ℚ)` fills `Sel₂`
(equal finite cardinalities). `Ш[2] = 0` is `sha_torsionBy_two_curve37Model` (`Descent/ShaTwo.lean`). -/
theorem card_selmerGroup₂_curve37Model_eq_two :
    Nat.card (curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)) = 2 := by
  refine le_antisymm card_selmerGroup₂_curve37Model_le_two ?_
  have h := curve37Model.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_curve37Model fun a b ↦ Classical.propDecidable (a = b), mul_one,
    @finrank_point_curve37Model fun a b ↦ Classical.propDecidable (a = b)] at h
  simpa using h

/-- `E(ℚ)` of 37a1 is torsion-free. -/
instance : HasUniqueDiv (curve37a1.baseChange ℚ).toAffine.Point where
  nsmul_right_injective _ hn a b h :=
    (AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mpr
      torsion_curve37a1_eq_bot).eq_of_nsmul_eq_nsmul_of_addCommute hn (.all a b) h

/-- **`E(ℚ) ≅ ℤ` for 37a1.** -/
theorem nonempty_addEquiv_int_point_curve37a1 :
    Nonempty ((curve37a1.baseChange ℚ).toAffine.Point ≃+ ℤ) :=
  ⟨(LinearEquiv.ofFinrankEq _ ℤ (finrank_point_curve37a1.trans (finrank_self ℤ).symm)).toAddEquiv⟩

end TauTrack.Descent
