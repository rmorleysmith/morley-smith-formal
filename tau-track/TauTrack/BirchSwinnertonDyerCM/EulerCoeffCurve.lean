module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauTrack.BirchSwinnertonDyerCM.EulerCoeffLocal
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel

/-!
# The coefficients of the `L`-function of a Weierstrass curve over `ℚ` at prime powers

Mathlib's `WeierstrassCurve.LFunction` is an `ArithmeticFunction.eulerProduct` over the height-one
primes of `𝓞 K` of local factors `1/f_v(q_v^{-s})`, with `f_v` (`localPolynomial`) read off the
reduction of Mathlib's chosen minimal equation `W.minimal`. This file evaluates it over `ℚ`.

**Local, over any discrete valuation ring `R` with finite residue field:**
* `localPolynomial_baseChange_of_isUnit_Δ`: for an equation over `R` with unit discriminant the
  local polynomial is `1 − aT + qT²`, `a` the trace of Frobenius of *that* equation over the residue
  field (the chosen minimal equation differs from it by a change of variables over `R`, TauCeti's
  `exists_smul_reduction_eq_of_isMinimal_smul`, and the point count does not see it).
* `localPolynomial_eq_one_of_hasAdditiveReduction`, `localPolynomial_baseChange_eq_one_of_dvd`:
  at additive reduction (`ϖ ∣ Δ`, `ϖ ∣ c₄`, `ϖ¹² ∤ Δ`) the local polynomial is `1`.
* `frobeniusTrace_map_ringEquiv`, `coeff_invOfUnit_quadratic`.

**Over `ℚ`** (places = primes, Mathlib's `Rat.HeightOneSpectrum.primesEquiv` and `padicIntEquiv`):
* `LFunction_apply_prime_pow`: **`W.LFunction (p^e)` is the `e`-th coefficient of the local power
  series at `p`**, for every Weierstrass curve `W` over `ℚ` (from
  `ArithmeticFunction.eulerProduct_ofPowerSeries_apply_prime_pow`, `BirchSwinnertonDyerCM/EulerCoeffLocal.lean`).
* For an equation `E` over `ℤ`:
  `LFunction_baseChange_prime`: **`a(p) = a_p(E mod p)` for `p ∤ Δ`**;
  `LFunction_baseChange_prime_pow_add_two`: **`a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)`**;
  `LFunction_baseChange_prime_pow_succ_of_additive`: **`a(p^{e+1}) = 0`** at additive reduction.

The minimal-model comparisons, the local polynomial at good and bad reduction and the point count
are TauCeti's (`MinimalModel/Basic.lean`, `LocalPolynomial.lean`, `PointCount.lean`); the
identification of the completions of `ℚ` with `ℚ_p` is Mathlib's. Multiplicative reduction is not
treated here (not needed for 27a3 or 32a2). Input A of `BirchSwinnertonDyerCM/Curve27.lean`.
-/

@[expose] public section

open IsDedekindDomain NumberField ArithmeticFunction IsLocalRing Polynomial
open Rat.HeightOneSpectrum

namespace WeierstrassCurve

/-! ### Over a discrete valuation ring -/

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The local polynomial of an equation over `R` with unit discriminant** is
`1 − a T + q T²`, `a` the trace of Frobenius of the equation read over the residue field. -/
theorem localPolynomial_baseChange_of_isUnit_Δ (W : WeierstrassCurve R) (h : IsUnit W.Δ) :
    (W.baseChange K).localPolynomial R =
      1 - C (W.map (residue R)).frobeniusTrace * X + C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
  have hI : IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  have hint : integralModel R (W.baseChange K) = W := integralModel_eq_of_baseChange_eq rfl
  have hg : (W.baseChange K).HasGoodReduction R :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ R _).2 (hint.symm ▸ h)
  have hmin : IsMinimal R (W.baseChange K) := hg.toIsMinimal
  have hell : (W.baseChange K).IsElliptic := hg.isElliptic
  rw [localPolynomial_eq_of_hasGoodReduction R _ hg.hasGoodReduction_minimal]
  obtain ⟨D, hD⟩ := (W.baseChange K).exists_smul_eq_minimal R
  obtain ⟨D', hD'⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  have htr : (((W.baseChange K).minimal R).reduction R).frobeniusTrace =
      (W.map (residue R)).frobeniusTrace := by
    rw [← hD', frobeniusTrace_def, frobeniusTrace_def, variableChange_pointCount, reduction, hint]
  rw [htr]

/-- **Additive reduction has local polynomial `1`**, for an elliptic curve and any of its
equations that is minimal with additive reduction. -/
theorem localPolynomial_eq_one_of_hasAdditiveReduction (W : WeierstrassCurve K) [W.IsElliptic]
    (h : W.HasAdditiveReduction R) : W.localPolynomial R = 1 := by
  have hmin : IsMinimal R W := h.toIsMinimal
  obtain ⟨D, hD⟩ := W.exists_smul_eq_minimal R
  have ha : (W.minimal R).HasAdditiveReduction R :=
    (hasAdditiveReduction_iff_of_isMinimal_smul R D hD).2 h
  rw [localPolynomial_eq_of_not_hasGoodReduction R W ha.not_hasGoodReduction,
    ha.frobeniusTrace_reduction_eq_zero R, C_0, zero_mul, sub_zero]

/-- **An equation over `R` with `ϖ ∣ Δ`, `ϖ ∣ c₄` and `ϖ¹² ∤ Δ` has local polynomial `1`**
(it is minimal, with additive reduction). -/
theorem localPolynomial_baseChange_eq_one_of_dvd (W : WeierstrassCurve R) {ϖ : R}
    (hϖ : Irreducible ϖ) (h12 : ¬ ϖ ^ 12 ∣ W.Δ) (hΔ : ϖ ∣ W.Δ) (hc₄ : ϖ ∣ W.c₄) :
    (W.baseChange K).localPolynomial R = 1 := by
  have hΔ0 : W.Δ ≠ 0 := fun h0 ↦ h12 (h0 ▸ dvd_zero _)
  have hmin : IsMinimal R (W.baseChange K) :=
    isMinimal_baseChange_of_not_pow_twelve_dvd_Δ R W hϖ h12
  have hell : (W.baseChange K).IsElliptic := by
    rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hΔ0
  have hval (r : R) (hr : ϖ ∣ r) :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K r) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    show r ∈ IsLocalRing.maximalIdeal R
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact hr
  refine localPolynomial_eq_one_of_hasAdditiveReduction R _ ⟨?_, ?_⟩
  · rw [WeierstrassCurve.baseChange, map_Δ]
    exact hval _ hΔ
  · rw [WeierstrassCurve.baseChange, map_c₄]
    exact hval _ hc₄

end DVR

/-! ### The trace of Frobenius under an isomorphism of finite fields -/

/-- The trace of Frobenius is unchanged by transport along an isomorphism of finite fields. -/
theorem frobeniusTrace_map_ringEquiv {F F' : Type*} [Field F] [Field F'] [Finite F] [Finite F']
    (W : WeierstrassCurve F) (ψ : F ≃+* F') :
    (W.map (ψ : F →+* F')).frobeniusTrace = W.frobeniusTrace := by
  rw [frobeniusTrace_def, frobeniusTrace_def, pointCount_def, pointCount_def,
    Nat.card_congr ψ.toEquiv,
    Nat.card_congr ((ψ.toEquiv.prodCongr ψ.toEquiv).subtypeEquiv
      (q := fun p : F' × F' ↦ (W.map (ψ : F →+* F')).toAffine.Equation p.1 p.2) fun xy ↦
      (Affine.map_equation W.toAffine (f := (ψ : F →+* F')) ψ.injective xy.1 xy.2).symm)]

/-! ### The inverse of `1 − aT + qT²` -/

/-- The coefficients of `1/(1 − aT + qT²)`: `c₀ = 1`, `c₁ = a`, `c_{e+2} = a·c_{e+1} − q·c_e`. -/
theorem coeff_invOfUnit_quadratic (a q : ℤ) :
    (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff 0 = 1 ∧
    (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff 1 = a ∧
    ∀ e, (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff
        (e + 2) =
      a * (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff
        (e + 1) -
      q * (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff
        e := by
  set f : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) with hf
  set g := PowerSeries.invOfUnit f 1 with hg
  have hf' : f = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    rw [hf]; push_cast; rfl
  have hfg : f * g = 1 := PowerSeries.mul_invOfUnit f 1 (by rw [hf']; simp)
  have key : g = 1 + PowerSeries.C a * (PowerSeries.X * g) -
      PowerSeries.C q * (PowerSeries.X ^ 2 * g) := by
    rw [hf'] at hfg
    linear_combination hfg
  have h0 : g.coeff 0 = 1 := by
    rw [hg, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    simp
  have hc (n : ℕ) : g.coeff n = (if n = 0 then 1 else 0) +
      a * (if 1 ≤ n then g.coeff (n - 1) else 0) - q * (if 2 ≤ n then g.coeff (n - 2) else 0) := by
    conv_lhs => rw [key]
    rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow_mul', ← pow_one (PowerSeries.X : PowerSeries ℤ),
      PowerSeries.coeff_X_pow_mul']
  refine ⟨h0, ?_, fun e ↦ ?_⟩
  · rw [hc 1]; simp [h0]
  · rw [hc (e + 2)]; simp

/-! ### Over `ℚ`: the places are the primes -/

section Rat

/-- The algebra structure `ℚ → ℚ_v` used in Mathlib's `WeierstrassCurve.LFunction` (and not the one
from the characteristic-zero division ring `ℚ_v`; the two are equal, not syntactically). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion
    (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v


/-- The prime below a place of `ℚ` is prime (as an instance, for `ℤ_[p]` and `ZMod p`). -/
local instance factPrimesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact ((primesEquiv v : Nat.Primes) : ℕ).Prime := ⟨(primesEquiv v).property⟩

/-- The integers of the completion of `ℚ` at `v` are `ℤ_[p]` (Mathlib's `padicIntEquiv`, as a ring
isomorphism). -/
noncomputable def integersEquivPadicInt (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.adicCompletionIntegers ℚ ≃+* ℤ_[(primesEquiv v : ℕ)] :=
  (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv

theorem integersEquivPadicInt_intCast (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℤ) :
    integersEquivPadicInt v (algebraMap ℤ (v.adicCompletionIntegers ℚ) k) = (k : ℤ_[(primesEquiv v : ℕ)]) := by
  rw [integersEquivPadicInt]
  simp

/-- The residue field of the completion of `ℚ` at `v` is `ZMod p`. -/
noncomputable def residueFieldEquivZMod (v : HeightOneSpectrum (𝓞 ℚ)) :
    ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (primesEquiv v : ℕ) :=
  (ResidueField.mapEquiv (integersEquivPadicInt v)).trans PadicInt.residueField

instance finite_residueField_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Finite (ResidueField (v.adicCompletionIntegers ℚ)) :=
  Finite.of_equiv _ (residueFieldEquivZMod v).symm.toEquiv

theorem natCard_residueField_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v : ℕ) := by
  rw [Nat.card_congr (residueFieldEquivZMod v).toEquiv, Nat.card_zmod]

/-- The sizes of the residue fields of `ℚ` tend to infinity. -/
instance northcott_natCard_residueField_rat :
    Northcott fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) where
  finite_le b := by
    have h : {v : HeightOneSpectrum (𝓞 ℚ) |
        Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) ≤ b} ⊆
        primesEquiv ⁻¹' ((↑) ⁻¹' Set.Iic b : Set Nat.Primes) := fun v hv ↦ by
      rw [Set.mem_ofPred_eq, natCard_residueField_rat] at hv
      exact hv
    exact (((Set.finite_Iic b).preimage Subtype.val_injective.injOn).preimage
      primesEquiv.injective.injOn).subset h

/-- **The coefficient of the `L`-function of a Weierstrass curve over `ℚ` at a prime power is the
coefficient of its local power series at that prime.** -/
theorem LFunction_apply_prime_pow (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (e : ℕ) :
    W.LFunction ((primesEquiv v : ℕ) ^ e) =
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff
        e := by
  have h := eulerProduct_ofPowerSeries_apply_prime_pow
    (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Nat.card (ResidueField (v.adicCompletionIntegers ℚ)))
    (fun v ↦ (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    (fun v ↦ constantCoeff_localPowerSeries _ _)
    (fun v ↦ by rw [natCard_residueField_rat]; exact (primesEquiv v).property)
    (fun v w hvw ↦ primesEquiv.injective (Subtype.ext (by
      simpa [natCard_residueField_rat] using hvw))) v e
  rw [natCard_residueField_rat] at h
  rw [WeierstrassCurve.LFunction]
  simp only [localEulerFactor]
  exact h

/-! ### An equation over `ℤ` at a place of `ℚ` -/

variable (E : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ))

theorem baseChange_baseChange_adicCompletion :
    (E.baseChange ℚ).baseChange (v.adicCompletion ℚ) =
      (E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange (v.adicCompletion ℚ) := by
  simp only [WeierstrassCurve.baseChange, map_map]
  congr 1
  exact RingHom.ext_int _ _

theorem isUnit_algebraMap_integers_iff (k : ℤ) :
    IsUnit (algebraMap ℤ (v.adicCompletionIntegers ℚ) k) ↔ ¬ ((primesEquiv v : ℕ) : ℤ) ∣ k := by
  rw [← isUnit_map_iff (integersEquivPadicInt v), integersEquivPadicInt_intCast,
    ← PadicInt.norm_int_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]

theorem pow_dvd_algebraMap_integers_iff (n : ℕ) (k : ℤ) :
    algebraMap ℤ (v.adicCompletionIntegers ℚ) ((primesEquiv v : ℕ) : ℤ) ^ n ∣
        algebraMap ℤ (v.adicCompletionIntegers ℚ) k ↔ (((primesEquiv v : ℕ) : ℤ) ^ n) ∣ k := by
  rw [← map_dvd_iff (integersEquivPadicInt v), map_pow, integersEquivPadicInt_intCast,
    integersEquivPadicInt_intCast, Int.cast_natCast, PadicInt.pow_p_dvd_int_iff]

theorem irreducible_algebraMap_integers :
    Irreducible (algebraMap ℤ (v.adicCompletionIntegers ℚ) ((primesEquiv v : ℕ) : ℤ)) := by
  rw [← MulEquiv.irreducible_iff (integersEquivPadicInt v), integersEquivPadicInt_intCast,
    Int.cast_natCast]
  exact PadicInt.irreducible_p

theorem map_residue_integers :
    (E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).map
        (residue (v.adicCompletionIntegers ℚ)) =
      (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).map
        ((residueFieldEquivZMod v).symm :
          ZMod (primesEquiv v : ℕ) →+* ResidueField (v.adicCompletionIntegers ℚ)) := by
  simp only [map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **The local polynomial at a prime of good reduction** of an equation over `ℤ`:
`1 − a_p T + p T²`, `a_p` the trace of Frobenius of the equation over `𝔽_p`. -/
theorem localPolynomial_rat_of_not_dvd (h : ¬ ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ) :
    ((E.baseChange ℚ).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) =
      1 - C (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).frobeniusTrace * X +
        C ((primesEquiv v : ℕ) : ℤ) * X ^ 2 := by
  rw [baseChange_baseChange_adicCompletion,
    localPolynomial_baseChange_of_isUnit_Δ (v.adicCompletionIntegers ℚ) _
      (by rw [map_Δ]; exact (isUnit_algebraMap_integers_iff v _).2 h),
    map_residue_integers, frobeniusTrace_map_ringEquiv, natCard_residueField_rat]

/-- **The local polynomial at a prime of additive reduction** (`p ∣ Δ`, `p ∣ c₄`, `p¹² ∤ Δ`) is
`1`. -/
theorem localPolynomial_rat_of_additive (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ)
    (hc₄ : ((primesEquiv v : ℕ) : ℤ) ∣ E.c₄) (h12 : ¬ ((primesEquiv v : ℕ) : ℤ) ^ 12 ∣ E.Δ) :
    ((E.baseChange ℚ).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1 := by
  rw [baseChange_baseChange_adicCompletion]
  refine localPolynomial_baseChange_eq_one_of_dvd (v.adicCompletionIntegers ℚ) _
    (irreducible_algebraMap_integers v) ?_ ?_ ?_
  · rw [map_Δ, pow_dvd_algebraMap_integers_iff]
    exact h12
  · rw [map_Δ]
    simpa using (pow_dvd_algebraMap_integers_iff v 1 E.Δ).2 (by simpa using hΔ)
  · rw [map_c₄]
    simpa using (pow_dvd_algebraMap_integers_iff v 1 E.c₄).2 (by simpa using hc₄)

/-- At a prime of good reduction: `a(p) = a_p` and `a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)`. -/
theorem LFunction_rat_of_not_dvd (h : ¬ ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ) :
    (E.baseChange ℚ).LFunction (primesEquiv v : ℕ) =
        (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).frobeniusTrace ∧
      ∀ e : ℕ, (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ (e + 2)) =
        (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).frobeniusTrace *
            (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ (e + 1)) -
          ((primesEquiv v : ℕ) : ℤ) * (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ e) := by
  have hc (e : ℕ) := LFunction_apply_prime_pow (E.baseChange ℚ) v e
  simp only [localPowerSeries, localPolynomial_rat_of_not_dvd E v h] at hc
  obtain ⟨-, h1, h2⟩ := coeff_invOfUnit_quadratic
    (E.map (Int.castRingHom (ZMod (primesEquiv v : ℕ)))).frobeniusTrace ((primesEquiv v : ℕ) : ℤ)
  refine ⟨?_, fun e ↦ ?_⟩
  · rw [← h1, ← hc 1, pow_one]
  · rw [hc, hc, hc, h2]

/-- At a prime of additive reduction the coefficients at the powers of the prime vanish. -/
theorem LFunction_rat_of_additive (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ)
    (hc₄ : ((primesEquiv v : ℕ) : ℤ) ∣ E.c₄) (h12 : ¬ ((primesEquiv v : ℕ) : ℤ) ^ 12 ∣ E.Δ)
    (e : ℕ) : (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ (e + 1)) = 0 := by
  rw [LFunction_apply_prime_pow, localPowerSeries, localPolynomial_rat_of_additive E v hΔ hc₄ h12,
    Polynomial.coe_one]
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [h1, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero e)]

/-! ### Stated at a rational prime -/

/-- Every prime is the prime below a place of `ℚ`. -/
theorem exists_place_of_prime (p : ℕ) (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), ((primesEquiv v : Nat.Primes) : ℕ) = p :=
  ⟨primesEquiv.symm (⟨p, hp⟩ : Nat.Primes),
    congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))⟩

/-- **The `p`-th coefficient of the `L`-function at a prime of good reduction is the trace of
Frobenius**, for an equation over `ℤ` and a prime `p ∤ Δ`. -/
theorem LFunction_baseChange_prime (E : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ E.Δ) :
    (E.baseChange ℚ).LFunction p = (E.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  obtain ⟨v, rfl⟩ := exists_place_of_prime p hp.out
  exact (LFunction_rat_of_not_dvd E v h).1

/-- **The recurrence at a prime of good reduction**:
`a(p^{e+2}) = a_p·a(p^{e+1}) − p·a(p^e)`. -/
theorem LFunction_baseChange_prime_pow_add_two (E : WeierstrassCurve ℤ) (p : ℕ)
    [hp : Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) (e : ℕ) :
    (E.baseChange ℚ).LFunction (p ^ (e + 2)) =
      (E.map (Int.castRingHom (ZMod p))).frobeniusTrace * (E.baseChange ℚ).LFunction (p ^ (e + 1)) -
        (p : ℤ) * (E.baseChange ℚ).LFunction (p ^ e) := by
  obtain ⟨v, rfl⟩ := exists_place_of_prime p hp.out
  exact (LFunction_rat_of_not_dvd E v h).2 e

/-- **At a prime of additive reduction the coefficients at its powers vanish**, for an equation
over `ℤ` with `p ∣ Δ`, `p ∣ c₄`, `p¹² ∤ Δ`. -/
theorem LFunction_baseChange_prime_pow_succ_of_additive (E : WeierstrassCurve ℤ) (p : ℕ)
    (hp : p.Prime) (hΔ : (p : ℤ) ∣ E.Δ) (hc₄ : (p : ℤ) ∣ E.c₄) (h12 : ¬ (p : ℤ) ^ 12 ∣ E.Δ)
    (e : ℕ) : (E.baseChange ℚ).LFunction (p ^ (e + 1)) = 0 := by
  obtain ⟨v, rfl⟩ := exists_place_of_prime p hp
  exact LFunction_rat_of_additive E v hΔ hc₄ h12 e

end Rat

end WeierstrassCurve
