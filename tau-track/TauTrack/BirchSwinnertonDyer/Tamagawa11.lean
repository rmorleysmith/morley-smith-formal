module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import Mathlib.Tactic

/-!
# The Tamagawa product of 11a1 is 5

`E : y² + y = x³ − x² − 10x − 20` over `ℚ` (TauCeti's `curve11a2`). TauCeti's `tamagawaProduct` is the product of the
local Tamagawa numbers `c_v`, each computed over the completion `ℚ_v`.

* `exists_integer_adicCompletion`: an integer is integral in every completion `ℚ_v`.
* `tamagawaNumberAt_curve11a2_of_notMem`: **`c_v = 1` at every prime `v` not containing 11**: the equation is
  integral over `ℤ_v` and its discriminant `−11⁵` is a unit there, so the reduction is good.
* `primeEleven`, `eq_primeEleven_of_mem`: the prime `(11)` of `ℤ`, the only one containing 11.
* `tamagawaProduct_curve11a2`: **`∏_v c_v = c₁₁`**. (Stage 12(c).)
* `valued_eleven`, `irreducible_eleven_integer`: **11 is a uniformiser of the integers of `ℚ₁₁`** (its valuation is
  `exp(−1)`, so it lies in the maximal ideal and not in its square).
* `isTateTerminal_curve11a2_integer`: over that ring Tate's algorithm stops at `I₅` after the change of variables
  `(1, 5, 0, 5)` (the divisibility tests are read over `ℤ`).
* `tamagawaNumberAt_curve11a2_primeEleven`: **`c₁₁ = 5`** (TauCeti's `tamagawaNumber_eq_tateLocalIndex` and
  `tateLocalIndex_curve11a2_11`). (Stage 12(d).)
* `tamagawaProduct_curve11a2_eq_five`: **`∏_v c_v = 5`**.

S48 stages 12(c), 12(d) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped WithZero

namespace TauTrack.BirchSwinnertonDyer

/-- The algebra structure `ℚ → ℚ_v` of the completion, preferred here over the generic `ℚ`-algebra structure of a
field of characteristic zero: TauCeti's statements are written with it. -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion (v : HeightOneSpectrum ℤ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-- An integer is integral in every completion `ℚ_v`. -/
theorem exists_integer_adicCompletion (v : HeightOneSpectrum ℤ) (n : ℤ) :
    ∃ y : 𝒪[v.adicCompletion ℚ],
      algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) y =
        algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ) := by
  refine ⟨⟨algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ), ?_⟩, rfl⟩
  rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  simp

/-- **`c_p = 1` for `p ≠ 11`**: 11a1 has good reduction at every prime `v` not containing 11. -/
theorem tamagawaNumberAt_curve11a2_of_notMem (v : HeightOneSpectrum ℤ) (hv : (11 : ℤ) ∉ v.asIdeal) :
    (curve11a2.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ] ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp)
      (by simpa using exists_integer_adicCompletion v (-1))
      (by simp)
      (by simpa using exists_integer_adicCompletion v (-10))
      (by simpa using exists_integer_adicCompletion v (-20))
  have hΔ' : v.valuation ℚ (curve11a2.baseChange ℚ).Δ = 1 := by
    have h1 : (curve11a2.baseChange ℚ).Δ = algebraMap ℤ ℚ (-11 ^ 5) := by
      rw [WeierstrassCurve.baseChange, map_Δ, Δ_curve11a2]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    have hp : v.asIdeal.IsPrime := v.isPrime
    rw [neg_mem_iff] at h
    exact hv (hp.mem_of_pow_mem 5 h)
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ)).HasGoodReduction
      𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact (curve11a2.baseChange ℚ).tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **The prime `(11)` of `ℤ`.** -/
noncomputable def primeEleven : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 11)))

theorem primeEleven_asIdeal : primeEleven.asIdeal = Ideal.span {(11 : ℤ)} :=
  rfl

/-- `(11)` is the only prime of `ℤ` containing 11. -/
theorem eq_primeEleven_of_mem (v : HeightOneSpectrum ℤ) (hv : (11 : ℤ) ∈ v.asIdeal) :
    v = primeEleven := by
  apply HeightOneSpectrum.ext
  have hle : primeEleven.asIdeal ≤ v.asIdeal := by
    rw [primeEleven_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact hv
  exact (primeEleven.isMaximal.eq_of_le v.isPrime.ne_top hle).symm

/-- **The Tamagawa product of 11a1 is its local factor at 11.** -/
theorem tamagawaProduct_curve11a2 :
    (curve11a2.baseChange ℚ).tamagawaProduct (R := ℤ) =
      (curve11a2.baseChange ℚ).tamagawaNumberAt primeEleven := by
  rw [tamagawaProduct_eq_prod _ {primeEleven} fun v hv =>
    tamagawaNumberAt_curve11a2_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeEleven_of_mem v h)), Finset.prod_singleton]

/-! ### The prime 11 -/

/-- The valuation of 11 in `ℚ₁₁` is `exp(−1)`. -/
theorem valued_eleven :
    Valued.v (algebraMap ℚ (primeEleven.adicCompletion ℚ) 11) = WithZero.exp (-1 : ℤ) := by
  refine (primeEleven.valuedAdicCompletion_eq_valuation' (K := ℚ) (11 : ℚ)).trans ?_
  have h : (11 : ℚ) = algebraMap ℤ ℚ 11 := by norm_num
  rw [h, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton primeEleven (by norm_num) primeEleven_asIdeal]

/-- **11 is a uniformiser of the integers of `ℚ₁₁`.** -/
theorem irreducible_eleven_integer : Irreducible (11 : 𝒪[primeEleven.adicCompletion ℚ]) := by
  have hcoe : (((11 : 𝒪[primeEleven.adicCompletion ℚ]) : primeEleven.adicCompletion ℚ)) =
      algebraMap ℚ (primeEleven.adicCompletion ℚ) 11 := by
    rw [map_ofNat]
    rfl
  have h1 : (11 : 𝒪[primeEleven.adicCompletion ℚ]) ∈
      IsLocalRing.maximalIdeal 𝒪[primeEleven.adicCompletion ℚ] := by
    have := (primeEleven.mem_maximalIdeal_integer_pow_iff (K := ℚ)
      (x := (11 : 𝒪[primeEleven.adicCompletion ℚ])) (n := 1)).2 (by rw [hcoe, valued_eleven]; simp)
    simpa using this
  have h2 : (11 : 𝒪[primeEleven.adicCompletion ℚ]) ∉
      IsLocalRing.maximalIdeal 𝒪[primeEleven.adicCompletion ℚ] ^ 2 := by
    rw [primeEleven.mem_maximalIdeal_integer_pow_iff (K := ℚ), hcoe, valued_eleven, WithZero.exp_le_exp]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[primeEleven.adicCompletion ℚ]
  have hm := hϖ.maximalIdeal_eq
  rw [hm, Ideal.mem_span_singleton'] at h1
  obtain ⟨y, hy⟩ := h1
  have hyu : IsUnit y := by
    by_contra hy'
    have hy2 : y ∈ IsLocalRing.maximalIdeal 𝒪[primeEleven.adicCompletion ℚ] := hy'
    rw [hm, Ideal.mem_span_singleton'] at hy2
    obtain ⟨z, hz⟩ := hy2
    apply h2
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨z, by rw [← hy, ← hz]; ring⟩
  rw [← hy]
  exact (irreducible_isUnit_mul hyu).2 hϖ

/-- **Tate's algorithm stops at `I₅` over the integers of `ℚ₁₁`**, on the equation obtained from 11a1 by the change
of variables `(1, 5, 0, 5)`. -/
theorem isTateTerminal_curve11a2_integer :
    (((⟨1, 5, 0, 5⟩ : VariableChange ℤ) • curve11a2).map
      (Int.castRingHom 𝒪[primeEleven.adicCompletion ℚ])).IsTateTerminal 11 (.I 5) := by
  have hirr := irreducible_eleven_integer
  have hdvd := (by norm_num : Nat.Prime 11).pow_dvd_intCast_iff
    (R := 𝒪[primeEleven.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := (⟨1, 5, 0, 5⟩ : VariableChange ℤ) • curve11a2) (ϖ := (11 : ℤ))
    (Int.castRingHom 𝒪[primeEleven.adicCompletion ℚ]) (s := .I 5)
    (fun n x => by simpa using hdvd n x)).2
    (by simp [variableChange_def, Δ, b₂, b₄, b₆, b₈])
  simpa using h

/-- The residue rings of `ℤ` are finite: the instance under which the completions `ℚ_v` are local fields (as in
TauCeti's `Tamagawa/Product.lean`). -/
local instance finiteQuotientInt (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **The Tamagawa number of 11a1 at 11 is 5.** -/
theorem tamagawaNumberAt_curve11a2_primeEleven :
    (curve11a2.baseChange ℚ).tamagawaNumberAt primeEleven = 5 := by
  classical
  let Kv := primeEleven.adicCompletion ℚ
  let O := 𝒪[primeEleven.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := ⟨1, 5, 0, 5⟩
  let W₀ : WeierstrassCurve O := (C₀ • curve11a2).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(11 : O)} :=
    irreducible_eleven_integer.maximalIdeal_eq
  -- the equation over `ℚ₁₁`, two ways
  have hW : W₀.baseChange Kv =
      (C₀.map (algebraMap ℤ Kv)) • ((curve11a2.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeEleven.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeEleven.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (primeEleven.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeEleven.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 11 (.I 5) := by
    rw [hint]
    exact isTateTerminal_curve11a2_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (primeEleven.adicCompletion ℚ)) hϖ
    (s := .I 5) hterm]
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex 11 (.I 5) = 5
  rw [hint]
  exact tateLocalIndex_curve11a2_11

/-- **The Tamagawa product of 11a1 is 5.** -/
theorem tamagawaProduct_curve11a2_eq_five :
    (curve11a2.baseChange ℚ).tamagawaProduct (R := ℤ) = 5 := by
  rw [tamagawaProduct_curve11a2, tamagawaNumberAt_curve11a2_primeEleven]

end TauTrack.BirchSwinnertonDyer
