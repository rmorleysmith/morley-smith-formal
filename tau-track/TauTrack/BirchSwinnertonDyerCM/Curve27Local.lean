module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauTrack.BirchSwinnertonDyer.Curve11
public import TauTrack.ParityDescent.Rank27
import TauCeti.Data.Nat.Prime.IntCast
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The local data of `y² + y = x³` (Cremona 27a3, LMFDB 27.a4): Tamagawa product 1, torsion of order 3

`E : y² + y = x³` over `ℚ` (`curve27a3` of S52; TauCeti's `curve27a4` is the same equation).

* `tamagawaNumberAt_curve27_of_notMem`: `c_v = 1` at every prime not containing 3 (the discriminant
  `−27` is a unit there).
* `isTateTerminal_curve27_integer`: over the integers of `ℚ₃`, Tate's algorithm stops at `II` on the
  equation obtained by the change of variables `(1, −1, 0, 1)`, which is
  `y² + 3y = x³ − 3x² + 3x − 3`.
* `tamagawaNumberAt_curve27_primeThree`: **`c₃ = 1`** (TauCeti's `tamagawaNumber_eq_tateLocalIndex`;
  the local index at `II` is 1).
* `tamagawaProduct_curve27`: **`∏_v c_v = 1`.**
* `card_point_curve27_zmod_five`, `card_point_curve27_zmod_seven`: 6 points over `𝔽₅`, 9 over `𝔽₇`.
* `card_torsion_curve27`: **`#E(ℚ)_tors = 3`**: the order divides `gcd(6, 9)` because reduction at 5
  and at 7 is injective on torsion (TauCeti's `card_torsion_dvd_card_reduction`), and it is not 1
  because `(0, 0)` is a point and `E(ℚ)` has rank 0 (S52 `finrank_point_curve27a3`), so every point
  is torsion.

The method is that of S48 stages 12(b)–12(d) for 11a1 (`BirchSwinnertonDyer/Torsion11.lean`, `BirchSwinnertonDyer/Tamagawa11.lean`).
Tate's algorithm, the Tamagawa numbers and the reduction of torsion are TauCeti's.
S56 stage 6 (the unpublished plan of S56).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped WithZero

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.ParityDescent

/-- **27a3 over `ℚ`**: `y² + y = x³`. -/
noncomputable abbrev E27Q : WeierstrassCurve ℚ := curve27a3.baseChange ℚ

theorem Δ_curve27a3 : curve27a3.Δ = -27 := Δ_curve27a4

/-- The algebra structure `ℚ → ℚ_v` of the completion (as in S48 `BirchSwinnertonDyer/Tamagawa11.lean`). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion27 (v : HeightOneSpectrum ℤ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-! ### The Tamagawa numbers -/

/-- **`c_p = 1` for `p ≠ 3`.** -/
theorem tamagawaNumberAt_curve27_of_notMem (v : HeightOneSpectrum ℤ) (hv : (3 : ℤ) ∉ v.asIdeal) :
    E27Q.tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ] (E27Q.baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have hΔ' : v.valuation ℚ E27Q.Δ = 1 := by
    have h1 : E27Q.Δ = algebraMap ℤ ℚ (-3 ^ 3) := by
      show (curve27a3.map (algebraMap ℤ ℚ)).Δ = _
      rw [map_Δ, Δ_curve27a3]
      norm_num
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    have hp : v.asIdeal.IsPrime := v.isPrime
    rw [neg_mem_iff] at h
    exact hv (hp.mem_of_pow_mem 3 h)
  have hE : (integralModel 𝒪[v.adicCompletion ℚ] (E27Q.baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : (E27Q.baseChange (v.adicCompletion ℚ)).HasGoodReduction 𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact E27Q.tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **The prime `(3)` of `ℤ`.** -/
noncomputable def primeThree : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))

theorem primeThree_asIdeal : primeThree.asIdeal = Ideal.span {(3 : ℤ)} :=
  rfl

theorem eq_primeThree_of_mem (v : HeightOneSpectrum ℤ) (hv : (3 : ℤ) ∈ v.asIdeal) :
    v = primeThree := by
  apply HeightOneSpectrum.ext
  have hle : primeThree.asIdeal ≤ v.asIdeal := by
    rw [primeThree_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact hv
  exact (primeThree.isMaximal.eq_of_le v.isPrime.ne_top hle).symm

/-- The Tamagawa product is the local factor at 3. -/
theorem tamagawaProduct_curve27_eq_at_three :
    E27Q.tamagawaProduct (R := ℤ) = E27Q.tamagawaNumberAt primeThree := by
  rw [tamagawaProduct_eq_prod _ {primeThree} fun v hv =>
    tamagawaNumberAt_curve27_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeThree_of_mem v h)), Finset.prod_singleton]

theorem valued_three :
    Valued.v (algebraMap ℚ (primeThree.adicCompletion ℚ) 3) = WithZero.exp (-1 : ℤ) := by
  refine (primeThree.valuedAdicCompletion_eq_valuation' (K := ℚ) (3 : ℚ)).trans ?_
  have h : (3 : ℚ) = algebraMap ℤ ℚ 3 := by norm_num
  rw [h, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton primeThree (by norm_num) primeThree_asIdeal]

/-- **3 is a uniformiser of the integers of `ℚ₃`.** -/
theorem irreducible_three_integer : Irreducible (3 : 𝒪[primeThree.adicCompletion ℚ]) := by
  have hcoe : (((3 : 𝒪[primeThree.adicCompletion ℚ]) : primeThree.adicCompletion ℚ)) =
      algebraMap ℚ (primeThree.adicCompletion ℚ) 3 := by
    rw [map_ofNat]
    rfl
  have h1 : (3 : 𝒪[primeThree.adicCompletion ℚ]) ∈
      IsLocalRing.maximalIdeal 𝒪[primeThree.adicCompletion ℚ] := by
    have := (primeThree.mem_maximalIdeal_integer_pow_iff (K := ℚ)
      (x := (3 : 𝒪[primeThree.adicCompletion ℚ])) (n := 1)).2 (by rw [hcoe, valued_three]; simp)
    simpa using this
  have h2 : (3 : 𝒪[primeThree.adicCompletion ℚ]) ∉
      IsLocalRing.maximalIdeal 𝒪[primeThree.adicCompletion ℚ] ^ 2 := by
    rw [primeThree.mem_maximalIdeal_integer_pow_iff (K := ℚ), hcoe, valued_three, WithZero.exp_le_exp]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[primeThree.adicCompletion ℚ]
  have hm := hϖ.maximalIdeal_eq
  rw [hm, Ideal.mem_span_singleton'] at h1
  obtain ⟨y, hy⟩ := h1
  have hyu : IsUnit y := by
    by_contra hy'
    have hy2 : y ∈ IsLocalRing.maximalIdeal 𝒪[primeThree.adicCompletion ℚ] := hy'
    rw [hm, Ideal.mem_span_singleton'] at hy2
    obtain ⟨z, hz⟩ := hy2
    apply h2
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨z, by rw [← hy, ← hz]; ring⟩
  rw [← hy]
  exact (irreducible_isUnit_mul hyu).2 hϖ

/-- **Tate's algorithm stops at `II` over the integers of `ℚ₃`**, on the equation
`y² + 3y = x³ − 3x² + 3x − 3` obtained from `y² + y = x³` by the change of variables
`(1, −1, 0, 1)`. -/
theorem isTateTerminal_curve27_integer :
    (((⟨1, -1, 0, 1⟩ : VariableChange ℤ) • curve27a3).map
      (Int.castRingHom 𝒪[primeThree.adicCompletion ℚ])).IsTateTerminal 3 .II := by
  have hirr := irreducible_three_integer
  have hdvd := Nat.prime_three.pow_dvd_intCast_iff
    (R := 𝒪[primeThree.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := (⟨1, -1, 0, 1⟩ : VariableChange ℤ) • curve27a3) (ϖ := (3 : ℤ))
    (Int.castRingHom 𝒪[primeThree.adicCompletion ℚ]) (s := .II)
    (fun n x => by simpa using hdvd n x)).2
    (by
      simp only [isTateTerminal_II, variableChange_def, b₂]
      norm_num)
  simpa using h

local instance finiteQuotientInt27 (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **The Tamagawa number of `y² + y = x³` at 3 is 1.** -/
theorem tamagawaNumberAt_curve27_primeThree : E27Q.tamagawaNumberAt primeThree = 1 := by
  classical
  let Kv := primeThree.adicCompletion ℚ
  let O := 𝒪[primeThree.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := ⟨1, -1, 0, 1⟩
  let W₀ : WeierstrassCurve O := (C₀ • curve27a3).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(3 : O)} :=
    irreducible_three_integer.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • (E27Q.baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, E27Q, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeThree.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeThree.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (primeThree.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeThree.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 3 .II := by
    rw [hint]
    exact isTateTerminal_curve27_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (primeThree.adicCompletion ℚ)) hϖ
    (s := .II) hterm]
  exact tateLocalIndex_II

/-- **The Tamagawa product of `y² + y = x³` is 1.** -/
theorem tamagawaProduct_curve27 : E27Q.tamagawaProduct (R := ℤ) = 1 := by
  rw [tamagawaProduct_curve27_eq_at_three, tamagawaNumberAt_curve27_primeThree]

/-! ### The torsion -/

open Affine IsLocalRing in
/-- `y² + y = x³` over `𝔽_p`. -/
theorem equation_curve27_zmod (p : ℕ) (x y : ZMod p) :
    (curve27a3.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := by
  rw [Affine.equation_iff]
  simp

instance isElliptic_curve27_zmod_five : (curve27a3.map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]
  decide

instance isElliptic_curve27_zmod_seven : (curve27a3.map (Int.castRingHom (ZMod 7))).IsElliptic := by
  rw [isElliptic_iff]
  decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **`y² + y = x³` has 6 points over `𝔽₅`**, with the point at infinity. -/
theorem card_point_curve27_zmod_five :
    Nat.card (curve27a3.map (Int.castRingHom (ZMod 5))).toAffine.Point = 6 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod 5 × ZMod 5 ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3)
      fun xy ↦ equation_curve27_zmod 5 xy.1 xy.2),
    Nat.card_eq_fintype_card]
  decide

/-- **`y² + y = x³` has 9 points over `𝔽₇`**, with the point at infinity. -/
theorem card_point_curve27_zmod_seven :
    Nat.card (curve27a3.map (Int.castRingHom (ZMod 7))).toAffine.Point = 9 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod 7 × ZMod 7 ↦ xy.2 ^ 2 + xy.2 = xy.1 ^ 3)
      fun xy ↦ equation_curve27_zmod 7 xy.1 xy.2),
    Nat.card_eq_fintype_card]
  decide

/-- For `q ≥ 3` and every prime `p`, `p ∉ (q)^{p−1}`: the ramification condition under which
reduction modulo `q` is injective on the torsion subgroup. -/
theorem natCast_notMem_span_pow (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∉ Ideal.span {(q : ℤ)} ^ (p - 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  have h1 : (q : ℤ) ^ (p - 1) ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) h
  have h2 : p < q ^ (p - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    have hk : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one hp
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) hk
    have h5 : 3 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq k
    simp only [Nat.add_sub_cancel]
    omega
  have h2' : (p : ℤ) < (q : ℤ) ^ (p - 1) := by exact_mod_cast h2
  omega

open Affine in
/-- At a prime `q ≥ 5`, the order of the torsion subgroup divides the number of points over `𝔽_q`. -/
theorem card_torsion_dvd_card_zmod (q : ℕ) [hq : Fact q.Prime] (h3 : 3 ≤ q) (hq3 : q ≠ 3) :
    Nat.card (AddCommGroup.torsion E27Q.toAffine.Point) ∣
      Nat.card (curve27a3.map (Int.castRingHom (ZMod q))).toAffine.Point := by
  classical
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hq.out))
  have hv : v.asIdeal = Ideal.span {(q : ℤ)} := rfl
  have := curve27a3.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [Δ_curve27a3, hv, Ideal.mem_span_singleton, dvd_neg]
    intro h
    have h27 : q ∣ 3 ^ 3 := by exact_mod_cast h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).mp (hq.out.dvd_of_dvd_pow h27)))
  have hdvd := Point.card_torsion_dvd_card_reduction (W := E27Q.toAffine) v
    (fun p hp => by rw [hv]; exact natCast_notMem_span_pow q h3 p hp)
  rwa [curve27a3.card_point_reduction_baseChange v q hv] at hdvd

/-- The order of the torsion subgroup divides 3. -/
theorem card_torsion_curve27_dvd_three :
    Nat.card (AddCommGroup.torsion E27Q.toAffine.Point) ∣ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h5 := card_torsion_dvd_card_zmod 5 (by norm_num) (by norm_num)
  have h7 := card_torsion_dvd_card_zmod 7 (by norm_num) (by norm_num)
  rw [card_point_curve27_zmod_five] at h5
  rw [card_point_curve27_zmod_seven] at h7
  exact Nat.dvd_gcd h5 h7

open Affine in
/-- `(0, 0)` is a nonsingular point of `y² + y = x³`. -/
theorem nonsingular_zero_zero : E27Q.toAffine.Nonsingular 0 0 := by
  show (curve27a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 0
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp

open Affine in
/-- **Every rational point of `y² + y = x³` is a torsion point**: the rank is 0 (S52). -/
theorem mem_torsion_curve27 (P : E27Q.toAffine.Point) :
    P ∈ AddCommGroup.torsion E27Q.toAffine.Point := by
  classical
  have hfg : AddGroup.FG E27Q.toAffine.Point := fg_point_of_numberField (W := E27Q.toAffine)
  have : Module.Finite ℤ E27Q.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ E27Q.toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve27a3
  obtain ⟨a, ha⟩ := @htors P
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero]
  exact ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩

open Affine in
/-- **The torsion subgroup of `E(ℚ)` has order 3**, for `E : y² + y = x³`. -/
theorem card_torsion_curve27 :
    Nat.card (AddCommGroup.torsion E27Q.toAffine.Point) = 3 := by
  classical
  rcases (Nat.dvd_prime Nat.prime_three).mp card_torsion_curve27_dvd_three with h | h
  · exfalso
    obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h
    have h0 := @Subsingleton.elim _ hsub
      (⟨Point.some 0 0 nonsingular_zero_zero, mem_torsion_curve27 _⟩ :
        AddCommGroup.torsion E27Q.toAffine.Point) 0
    exact Point.some_ne_zero _ (congrArg Subtype.val h0)
  · exact h

end TauTrack.BirchSwinnertonDyerCM
