module

public import TauTrack.GrossZagier.RankinSelbergOne
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Factorization
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.PrincipalGenus
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.OrdinaryTwoRank
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.NarrowClassGroup
public import Mathlib.Tactic

/-!
# Genus theory, ideal-class counting, and Dirichlet's class number formula

This file develops the algebraic and analytic number theory inputs for the Gross–Zagier
trace/genus computation:

1. **Prime discriminants & `rGenus`**: `primeDiscrsOf` extracts the unique finite set of prime
   discriminants whose product is a fundamental discriminant `D`, and `rGenus D₁ D₂ n` is the
   twisted divisor sum `∑ d ∣ n, χ_{D₁}(d) χ_{D₂}(n / d)`.
2. **Dirichlet's class number formula in Bernoulli form**: for `D < 0` fundamental and
   `K = ℚ(√D)`, `h(K) / w(K) = -B_{1, χ_D} / 2`, along with `w(K) = Nat.card (𝓞 K)ˣ`.
3. **Ideal-class counting & genus-character Dirichlet sum**: `idealClassCount A n` counts
   nonzero integral ideals in class `A` of absolute norm `n`, and for every `S ⊆ primeDiscrsOf hD`,
   `∑ A, χ_S(A) * idealClassCount A n = rGenus h₁ h₂ n`.
4. **Principal genus orthogonality**: summing `χ_S(A)` over all `S ⊆ primeDiscrsOf hD` gives
   `2 ^ (primeDiscrsOf hD).card` when `A` is a square and `0` otherwise.
-/

@[expose] public section

open Complex NumberField IsDedekindDomain Ideal Polynomial
open TauCeti TauCeti.NumberField TauCeti.Multiquadratic TauCeti.IdealArithmeticFunction
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)
open TauTrack.GrossZagier.QuadraticTwistChar (gaussSum_chiD)

open scoped Real NumberField nonZeroDivisors

namespace TauTrack.GrossZagier.GrossGenus

/-! ## Section 1: Prime discriminants & `rGenus` -/

section PrimeDiscriminants

/-- The unique finite set of prime discriminants whose product is the fundamental discriminant `D`. -/
noncomputable def primeDiscrsOf {D : ℤ} (hD : Int.IsFundamentalDiscr D) : Finset ℤ :=
  Classical.choose hD.existsUnique_finset_primeDiscriminant.exists

theorem primeDiscrsOf_spec {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    (∀ P ∈ primeDiscrsOf hD, IsPrimeDiscriminant P) ∧ ∏ P ∈ primeDiscrsOf hD, P = D :=
  Classical.choose_spec hD.existsUnique_finset_primeDiscriminant.exists

theorem primeDiscrsOf_prod {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    ∏ P ∈ primeDiscrsOf hD, P = D :=
  (primeDiscrsOf_spec hD).2

theorem isPrimeDiscriminant_of_mem_primeDiscrsOf {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ primeDiscrsOf hD) : IsPrimeDiscriminant P :=
  (primeDiscrsOf_spec hD).1 P hP

theorem atMostOneEven_primeDiscrsOf {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    ∀ P ∈ primeDiscrsOf hD, ∀ Q ∈ primeDiscrsOf hD,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant Q → P = Q := by
  obtain ⟨s₀, hs₀, heven₀, hprod₀⟩ := hD.exists_finset_primeDiscriminant
  have heq : primeDiscrsOf hD = s₀ :=
    hD.existsUnique_finset_primeDiscriminant.unique (primeDiscrsOf_spec hD) ⟨hs₀, hprod₀⟩
  rw [heq]
  exact heven₀

theorem isFundamentalDiscr_prod_subset {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD) :
    Int.IsFundamentalDiscr (∏ P ∈ S, P) :=
  isFundamentalDiscr_prod
    (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD (hS hP))
    (Set.injOn_id _)
    (fun P hP Q hQ ↦ atMostOneEven_primeDiscrsOf hD P (hS hP) Q (hS hQ))

theorem neZero_natAbs_of_isFundamentalDiscr {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    NeZero D.natAbs :=
  ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩

/-- Two distinct prime discriminants from `primeDiscrsOf hD` are coprime. -/
theorem isCoprime_of_mem_primeDiscrsOf {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {P Q : ℤ} (hP : P ∈ primeDiscrsOf hD) (hQ : Q ∈ primeDiscrsOf hD) (hPQ : P ≠ Q) :
    IsCoprime P Q := by
  have hPD := isPrimeDiscriminant_of_mem_primeDiscrsOf hD hP
  have hQD := isPrimeDiscriminant_of_mem_primeDiscrsOf hD hQ
  have hcop_two_odd : ∀ {p : ℕ}, p.Prime → Odd p → IsCoprime (2 : ℤ) (oddPrimeDiscriminant p) := by
    intro p hp hpodd
    rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs]
    exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr fun hdvd ↦
      (Nat.not_even_iff_odd.mpr hpodd) (even_iff_two_dvd.mpr hdvd)
  by_cases hPe : IsEvenPrimeDiscriminant P <;> by_cases hQe : IsEvenPrimeDiscriminant Q
  · exact absurd (atMostOneEven_primeDiscrsOf hD P hP Q hQ hPe hQe) hPQ
  · rcases hPe with rfl | rfl | rfl <;>
      rcases isPrimeDiscriminant_iff.mp hQD with h | ⟨q, hq, hqodd, rfl⟩
    · exact absurd h hQe
    · rw [show (-4 : ℤ) = -(2 ^ 2) by ring]
      exact (hcop_two_odd hq hqodd).pow_left.neg_left
    · exact absurd h hQe
    · rw [show (8 : ℤ) = 2 ^ 3 by ring]
      exact (hcop_two_odd hq hqodd).pow_left
    · exact absurd h hQe
    · rw [show (-8 : ℤ) = -(2 ^ 3) by ring]
      exact (hcop_two_odd hq hqodd).pow_left.neg_left
  · rcases hQe with rfl | rfl | rfl <;>
      rcases isPrimeDiscriminant_iff.mp hPD with h | ⟨p, hp, hpodd, rfl⟩
    · exact absurd h hPe
    · rw [show (-4 : ℤ) = -(2 ^ 2) by ring]
      exact (hcop_two_odd hp hpodd).symm.pow_right.neg_right
    · exact absurd h hPe
    · rw [show (8 : ℤ) = 2 ^ 3 by ring]
      exact (hcop_two_odd hp hpodd).symm.pow_right
    · exact absurd h hPe
    · rw [show (-8 : ℤ) = -(2 ^ 3) by ring]
      exact (hcop_two_odd hp hpodd).symm.pow_right.neg_right
  · rcases isPrimeDiscriminant_iff.mp hPD with h | ⟨p, hp, _, rfl⟩
    · exact absurd h hPe
    · rcases isPrimeDiscriminant_iff.mp hQD with h | ⟨q, hq, _, rfl⟩
      · exact absurd h hQe
      · have hpq : p ≠ q := fun heq ↦ hPQ (by subst heq; rfl)
        rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs,
          oddPrimeDiscriminant_natAbs]
        exact hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)

/-- Products over disjoint subsets of `primeDiscrsOf hD` are coprime. -/
theorem isCoprime_prod_sdiff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD) :
    IsCoprime (∏ P ∈ S, P) (∏ Q ∈ primeDiscrsOf hD \ S, Q) := by
  refine IsCoprime.prod_left fun P hP ↦ IsCoprime.prod_right fun Q hQ ↦ ?_
  have hQ' := Finset.mem_sdiff.mp hQ
  exact isCoprime_of_mem_primeDiscrsOf hD (hS hP) hQ'.1 (fun heq ↦ hQ'.2 (heq ▸ hP))

/-- The product of `primeDiscriminantCharFun P n` over `P ∈ S` equals `χ_{∏ S}(n)`. -/
theorem genusCharFun_eq_fundamentalDiscriminantChar {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD) (n : ℤ) :
    genusCharFun S n =
      fundamentalDiscriminantChar (∏ P ∈ S, P) (isFundamentalDiscr_prod_subset hD hS) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [genusCharFun_def, Finset.prod_empty]
    exact (DirichletCharacter.modOne_eq_one' _).symm
  | @insert P S hPS ih =>
    have hSsub : S ⊆ primeDiscrsOf hD := Finset.Subset.trans (Finset.subset_insert P S) hS
    have hPmem : P ∈ primeDiscrsOf hD := hS (Finset.mem_insert_self P S)
    have hPD : IsPrimeDiscriminant P := isPrimeDiscriminant_of_mem_primeDiscrsOf hD hPmem
    have hcop : IsCoprime P (∏ Q ∈ S, Q) :=
      IsCoprime.prod_right fun Q hQ ↦
        isCoprime_of_mem_primeDiscrsOf hD hPmem (hSsub hQ) (fun heq ↦ hPS (heq ▸ hQ))
    have hmul := fundamentalDiscriminantChar_mul hPD.isFundamentalDiscr
      (isFundamentalDiscr_prod_subset hD hSsub) hcop n
    rw [genusCharFun_def, Finset.prod_insert hPS, ← genusCharFun_def, ih hSsub,
      ← fundamentalDiscriminantChar_apply_primeDiscriminant hPD n]
    have hcongr : ∀ (E : ℤ) (hE : Int.IsFundamentalDiscr E) (_ : E = P * ∏ Q ∈ S, Q),
        fundamentalDiscriminantChar (P * ∏ Q ∈ S, Q)
          (hPD.isFundamentalDiscr.mul (isFundamentalDiscr_prod_subset hD hSsub) hcop) n =
          fundamentalDiscriminantChar E hE n := by
      rintro E hE rfl; rfl
    rw [← hmul]
    exact hcongr (∏ Q ∈ insert P S, Q) (isFundamentalDiscr_prod_subset hD hS) (Finset.prod_insert hPS)

/-- The genus divisor sum `rGenus D₁ D₂ n = ∑ d ∣ n, χ_{D₁}(d) * χ_{D₂}(n / d)`. -/
noncomputable def rGenus (D₁ D₂ : ℤ) [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, chiD h₁ d * chiD h₂ (n / d)

@[simp]
theorem rGenus_zero {D₁ D₂ : ℤ} [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) :
    rGenus D₁ D₂ h₁ h₂ 0 = 0 := by
  simp [rGenus]

@[simp]
theorem rGenus_one {D₁ D₂ : ℤ} [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) :
    rGenus D₁ D₂ h₁ h₂ 1 = 1 := by
  simp [rGenus]

theorem rGenus_one_left {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    rGenus 1 D Int.isFundamentalDiscr_one hD n = RankinSelbergOne.rK hD n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [RankinSelbergOne.rK_zero]
  simp only [rGenus, RankinSelbergOne.rK]
  have h1 : ∀ d : ℕ, chiD Int.isFundamentalDiscr_one d = 1 := fun d ↦ by
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    simp [DirichletCharacter.modOne_eq_one']
  simp_rw [h1, one_mul]
  exact Finset.sum_bij (fun d _ ↦ n / d)
    (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩)
    (fun d₁ hd₁ d₂ hd₂ h ↦ by
      have hd₁' := Nat.dvd_of_mem_divisors hd₁
      have hd₂' := Nat.dvd_of_mem_divisors hd₂
      have h1' := congrArg (n / ·) h
      rwa [Nat.div_div_self hd₁' hn, Nat.div_div_self hd₂' hn] at h1')
    (fun d hd ↦ ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn⟩)
    (fun _ _ ↦ rfl)

end PrimeDiscriminants

/-! ## Section 2: Dirichlet's class number formula in Bernoulli form -/

section ClassNumberFormula

/-- Public version of `two_mul_LFunction_one_of_isQuadratic` for primitive odd quadratic
Dirichlet characters. -/
theorem two_mul_LFunction_one_of_isQuadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hquad : χ.IsQuadratic) :
    2 * ((q : ℂ) / π) * χ.LFunction 1 =
      -4 * I * gaussSum χ ZMod.stdAddChar * (-(χ.generalizedBernoulli 1) / 2) := by
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hL := χ.two_mul_LFunction_one_eq_sum_mul_cot hodd
  have hsum := hprim.sum_inv_mul_pi_mul_cot (dvd_refl q) hχ1
  rw [hquad.inv] at hsum
  simp only [ZMod.natCast_zmod_val] at hsum
  simp_rw [div_mul_eq_mul_div] at hL
  rw [← Finset.sum_div, hsum] at hL
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc 2 * ((q : ℂ) / π) * χ.LFunction 1
      = ((q : ℂ) / π) * (2 * χ.LFunction 1) := by ring
    _ = ((q : ℂ) / π) * (q * (2 * π * I / q * gaussSum χ ZMod.stdAddChar *
          χ.generalizedBernoulli 1) / q) := by rw [hL]
    _ = -4 * I * gaussSum χ ZMod.stdAddChar * (-(χ.generalizedBernoulli 1) / 2) := by
        field_simp; ring

lemma not_isSquare_rat_of_neg {D : ℤ} (hD_neg : D < 0) : ¬ IsSquare (D : ℚ) := by
  rintro ⟨r, hr⟩
  have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have hneg : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
  linarith

private lemma not_isSquare_int_of_neg {D : ℤ} (hD_neg : D < 0) : ¬ IsSquare D := by
  rintro ⟨r, hr⟩
  have h0 : 0 ≤ r * r := mul_self_nonneg r
  omega

/-- The number of units in the ring of integers of `ℚ(√D)` for `D < 0` fundamental. -/
theorem card_units_O_D {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      if D = -3 then 6 else if D = -4 then 4 else 2 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  let : Fact (¬ IsSquare D) := ⟨not_isSquare_int_of_neg hD_neg⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have hdisc : NumberField.discr K = D :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, hdisc]
  split_ifs <;> omega

/-- **Dirichlet's class number formula in Bernoulli form**: for `D < 0` fundamental and
`K = ℚ(√D)`, `h(K) / w(K) = -B_{1, χ_D} / 2`. -/
theorem classNumber_div_card_units_eq_rK_zero {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    ((NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ)) =
      -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  let : Fact (¬ IsSquare D) := ⟨not_isSquare_int_of_neg hD_neg⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have hdisc : NumberField.discr K = D :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
  have hw_pos : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by
    rw [card_units_O_D hD_neg hD_fund]
    split_ifs <;> norm_num
  have hcnf := TauCeti.NumberField.classNumber_eq_card_units_mul_LFunction_one hK
  have hL_congr : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : E = D),
      DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar E hE).ringHomComp (Int.castRingHom ℂ)) 1 =
        (chiD hD_fund).LFunction 1 := by
    rintro E _ hE rfl
    rw [← TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_int hE,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_ringHomComp]
  rw [hL_congr (E := NumberField.discr K) (isFundamentalDiscr_discr hK) hdisc, hdisc] at hcnf
  have hdiv : (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) =
      (√|(D : ℝ)| : ℂ) * (chiD hD_fund).LFunction 1 / (2 * π) := by
    rw [hcnf]
    field_simp
  rw [hdiv]
  have hprim := TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) hD_fund
  have hodd := RankinSelbergOne.chiD_odd_of_neg hD_neg hD_fund
  have hquad : (chiD hD_fund).IsQuadratic :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD_fund
  have hL := two_mul_LFunction_one_of_isQuadratic hprim hodd hquad
  rw [gaussSum_chiD hD_fund hD_neg] at hL
  have habs : |(D : ℝ)| = (D.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hDpos : (0 : ℝ) < D.natAbs := Nat.cast_pos.mpr (NeZero.pos D.natAbs)
  have hsqrt_ne : (√(D.natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hDpos).ne'
  have hsqrt_sq : (√(D.natAbs : ℝ) : ℂ) * (√(D.natAbs : ℝ) : ℂ) = (D.natAbs : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hDpos.le, Complex.ofReal_natCast]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [habs]
  calc (√(D.natAbs : ℝ) : ℂ) * (chiD hD_fund).LFunction 1 / (2 * π)
      = (2 * ((D.natAbs : ℂ) / π) * (chiD hD_fund).LFunction 1) /
          (4 * (√(D.natAbs : ℝ) : ℂ)) := by
          rw [← hsqrt_sq]
          field_simp; ring
    _ = (-4 * I * ((√(D.natAbs : ℝ) : ℂ) * I) * (-((chiD hD_fund).generalizedBernoulli 1) / 2)) /
          (4 * (√(D.natAbs : ℝ) : ℂ)) := by rw [hL]
    _ = -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
          have hI : (-4 * I) * ((√(D.natAbs : ℝ) : ℂ) * I) = 4 * (√(D.natAbs : ℝ) : ℂ) := by
            calc (-4 * I) * ((√(D.natAbs : ℝ) : ℂ) * I)
                = -4 * (I * I) * (√(D.natAbs : ℝ) : ℂ) := by ring
              _ = 4 * (√(D.natAbs : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
          rw [hI]
          field_simp

end ClassNumberFormula

/-! ## Section 3: Ideal-class counting & genus-character Dirichlet sum -/

section GenusDirichletSum

open Classical in
/-- The number of nonzero integral ideals of `𝓞 (QuadraticAlgebra ℚ D 0)` in ideal class `A`
with absolute norm `n`. -/
noncomputable def idealClassCount {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (n : ℕ) : ℕ :=
  ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) n).filter
    (fun I ↦ ClassGroup.mk0 I = A)).card

noncomputable def genusData {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] :
    Σ' (θ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (d : ℤ),
      minpoly ℤ θ = X ^ 2 - C d ∧
      Algebra.adjoin ℚ {(θ : QuadraticAlgebra ℚ (D : ℚ) 0)} = ⊤ ∧
      Squarefree d :=
  let hK : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let h := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

theorem genusData_prod {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    ∏ P ∈ primeDiscrsOf hD_fund, P = fundamentalDiscriminant (genusData (D := D)).2.1 := by
  let : Fact (¬ IsSquare D) := ⟨not_isSquare_int_of_neg hD_neg⟩
  have hdisc1 : NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D := by
    convert QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
  have hdisc2 : NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) =
      fundamentalDiscriminant (genusData (D := D)).2.1 :=
    discr_eq_fundamentalDiscriminant (genusData (D := D)).2.2.1 (genusData (D := D)).2.2.2.1
      (genusData (D := D)).2.2.2.2
  rw [primeDiscrsOf_prod hD_fund]
  exact hdisc1.symm.trans hdisc2

/-- The genus character `χ_S : Cl(K) →* ℤˣ` on the ordinary class group of `K = ℚ(√D)` (`D < 0`),
obtained from `genusCharFunNarrowClassGroupHom` via `NarrowClassGroup.toClassGroupEquiv`. -/
noncomputable def genusCharClassGroup {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) →* ℤˣ :=
  letI : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  (genusCharFunNarrowClassGroupHom
    (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP)
    (atMostOneEven_primeDiscrsOf hD_fund)
    (genusData_prod hD_neg hD_fund)
    (genusData (D := D)).2.2.1
    (genusData (D := D)).2.2.2.1
    (genusData (D := D)).2.2.2.2 hS).comp
    (NumberField.NarrowClassGroup.toClassGroupEquiv).symm.toMonoidHom

theorem genusCharClassGroup_eq_prod_singleton {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    genusCharClassGroup hD_neg hD_fund hS =
      ∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr (hS P.property)) := by
  let : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  ext A
  simp only [genusCharClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [genusCharFunNarrowClassGroupHom_eq_prod_singleton]
  simp

theorem prod_genusCharClassGroup_singleton_eq_one {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ∏ P : ↥(primeDiscrsOf hD_fund),
        genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr P.property) A = 1 := by
  let : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  intro A
  set B := (NumberField.NarrowClassGroup.toClassGroupEquiv
    (K := QuadraticAlgebra ℚ (D : ℚ) 0)).symm A
  have hmem :
      genusCharFunElementaryTwoQuotientFamilyLinearMap
        (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP)
        (atMostOneEven_primeDiscrsOf hD_fund)
        (genusData_prod hD_neg hD_fund)
        (genusData (D := D)).2.2.1
        (genusData (D := D)).2.2.2.1
        (genusData (D := D)).2.2.2.2
        (TauCeti.elementaryTwoQuotientMk B) ∈
      LinearMap.range (genusCharFunElementaryTwoQuotientFamilyLinearMap
        (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP)
        (atMostOneEven_primeDiscrsOf hD_fund)
        (genusData_prod hD_neg hD_fund)
        (genusData (D := D)).2.2.1
        (genusData (D := D)).2.2.2.1
        (genusData (D := D)).2.2.2.2) := ⟨_, rfl⟩
  rw [mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff] at hmem
  have hsum : ∑ P : ↥(primeDiscrsOf hD_fund),
      Additive.ofMul (genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr P.property) A) = 0 := by
    simpa [genusCharClassGroup, B] using hmem
  exact Additive.ofMul.injective (by simpa [ofMul_prod] using hsum)

private lemma genusCharClassGroup_mk0_eq_primeDiscriminantCharFun {D : ℤ}
    [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund)
    (I : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰)
    (hcop : IsCoprime (Ideal.absNorm (I : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℤ)
      (∏ P ∈ S, P)) :
    (genusCharClassGroup hD_neg hD_fund hS (ClassGroup.mk0 I) : ℤ) =
      fundamentalDiscriminantChar (∏ P ∈ S, P) (isFundamentalDiscr_prod_subset hD_fund hS)
        (Ideal.absNorm (I : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℤ) := by
  let : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have hmk : (NumberField.NarrowClassGroup.toClassGroupEquiv
      (K := QuadraticAlgebra ℚ (D : ℚ) 0)).symm (ClassGroup.mk0 I) =
      NumberField.NarrowClassGroup.mk0 I := by
    apply (NumberField.NarrowClassGroup.toClassGroupEquiv).injective
    simp
  rw [← genusCharFun_eq_fundamentalDiscriminantChar hD_fund hS, genusCharFun_def]
  rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS]
  have hprod_eval : (∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr (hS P.property))) (ClassGroup.mk0 I) =
      ∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr (hS P.property)) (ClassGroup.mk0 I) := by
    simp
  rw [hprod_eval, Units.coe_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hcopP : IsCoprime (Ideal.absNorm (I : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℤ) P.1 :=
    hcop.of_isCoprime_of_dvd_right (Finset.dvd_prod_of_mem id P.2)
  dsimp only [genusCharClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [hmk]
  exact genusCharFunNarrowClassGroupHom_mk0_eq_primeDiscriminantCharFun_absNorm
    (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP)
    (atMostOneEven_primeDiscrsOf hD_fund)
    (genusData_prod hD_neg hD_fund)
    (genusData (D := D)).2.2.1
    (genusData (D := D)).2.2.2.1
    (genusData (D := D)).2.2.2.2
    I.1 I.2 P.1 (hS P.2) hcopP

/-- The `IdealArithmeticFunction` attached to `genusCharClassGroup hD_neg hD_fund hS`. -/
private noncomputable def genusIdealFun {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    IdealArithmeticFunction (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  fun I ↦ (genusCharClassGroup hD_neg hD_fund hS (ClassGroup.mk0 I) : ℂ)

private lemma genusIdealFun_isMultiplicative {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    (genusIdealFun hD_neg hD_fund hS).IsMultiplicative := by
  refine ⟨by simp [genusIdealFun], fun {I J} _ ↦ ?_⟩
  simp [genusIdealFun]

private lemma genusIdealFun_mul {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    ∀ I J : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰,
      genusIdealFun hD_neg hD_fund hS (I * J) =
        genusIdealFun hD_neg hD_fund hS I * genusIdealFun hD_neg hD_fund hS J := by
  intro I J
  simp [genusIdealFun]

private lemma genusIdealFun_primeIdealPow {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    ∀ (P : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (k : ℕ),
      genusIdealFun hD_neg hD_fund hS (P.primeIdealPow k) =
        (genusIdealFun hD_neg hD_fund hS ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) ^ k := by
  intro P k
  induction k with
  | zero => simp [genusIdealFun]
  | succ k ih =>
    have hpow : P.primeIdealPow (k + 1) =
        P.primeIdealPow k * ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ := by
      ext1
      simp [pow_succ]
    rw [hpow, genusIdealFun_mul hD_neg hD_fund hS, ih, pow_succ]

private lemma localArithmeticFactor_genusIdealFun_mul_apply_pow {D : ℤ}
    [Fact (¬ IsSquare (D : ℚ))] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) :
    ∀ (P Q : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) {p : ℕ} (_hp : p.Prime),
      Ideal.absNorm P.asIdeal = p → Ideal.absNorm Q.asIdeal = p → ∀ k : ℕ,
      (localArithmeticFactor (genusIdealFun hD_neg hD_fund hS) P *
        localArithmeticFactor (genusIdealFun hD_neg hD_fund hS) Q) (p ^ k) =
        ∑ i ∈ Finset.range (k + 1),
          (genusIdealFun hD_neg hD_fund hS ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) ^ i *
          (genusIdealFun hD_neg hD_fund hS ⟨Q.asIdeal, mem_nonZeroDivisors_of_ne_zero Q.ne_bot⟩) ^ (k - i) := by
  intro P Q p hp hNP hNQ k
  rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_prime_pow hp,
    Finset.sum_map (Finset.HasAntidiagonal.antidiagonal k)]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    ((genusIdealFun hD_neg hD_fund hS).localArithmeticFactor P) (p ^ i) *
    ((genusIdealFun hD_neg hD_fund hS).localArithmeticFactor Q) (p ^ j)) k).trans
    (Finset.sum_congr rfl fun i _ ↦ by
      rw [← hNP, localArithmeticFactor_apply_pow, genusIdealFun_primeIdealPow, hNP,
        ← hNQ, localArithmeticFactor_apply_pow, genusIdealFun_primeIdealPow])

private noncomputable def chiDArith {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) :
    ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else chiD hD n
  map_zero' := rfl

private lemma chiDArith_isMultiplicative {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) :
    (chiDArith hD).IsMultiplicative := by
  refine ⟨by simp [chiDArith], fun {m n} _ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [chiDArith]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [chiDArith]
  simp [chiDArith, hm, hn, mul_ne_zero hm hn]

private noncomputable def rGenusArith (D₁ D₂ : ℤ) [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) : ArithmeticFunction ℂ :=
  chiDArith h₁ * chiDArith h₂

private lemma rGenusArith_isMultiplicative {D₁ D₂ : ℤ} [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) :
    (rGenusArith D₁ D₂ h₁ h₂).IsMultiplicative :=
  (chiDArith_isMultiplicative h₁).mul (chiDArith_isMultiplicative h₂)

private lemma rGenusArith_apply {D₁ D₂ : ℤ} [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) (n : ℕ) :
    rGenusArith D₁ D₂ h₁ h₂ n = rGenus D₁ D₂ h₁ h₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rGenusArith]
  rw [rGenusArith, ArithmeticFunction.mul_apply, rGenus]
  have h1 : ∑ x ∈ n.divisorsAntidiagonal, chiDArith h₁ x.1 * chiDArith h₂ x.2 =
      ∑ x ∈ n.divisorsAntidiagonal, chiD h₁ x.1 * chiD h₂ x.2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hn)
    have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn)
    simp [chiDArith, hx1, hx2]
  rw [h1]
  exact Nat.sum_divisorsAntidiagonal (fun d e : ℕ ↦ chiD h₁ d * chiD h₂ e)

private lemma fundamentalDiscriminantChar_prime_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    fundamentalDiscriminantChar D hD (p : ℤ) = 0 ↔ (p : ℤ) ∣ D := by
  rw [DirichletCharacter.apply_eq_zero_iff, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast]
  rw [hp.coprime_iff_not_dvd, not_not, Int.ofNat_dvd_left, Int.natAbs_natCast]

private lemma sum_neg_one_pow_even (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (2 * m - i) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ i ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (2 * (m + 1) - i) =
        (-1 : ℂ) ^ (2 * m - i) := fun i hi ↦ by
      have him : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show 2 * (m + 1) - i = (2 * m - i) + 2 by omega, pow_add]
      norm_num
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl h1, ih]
    simp [show 2 * (m + 1) - (2 * m + 1 + 1) = 0 by omega,
      show 2 * (m + 1) - (2 * m + 1) = 1 by omega]

private lemma sum_neg_one_pow_odd (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 2), (-1 : ℂ) ^ (2 * m + 1 - i) = 0 := by
  rw [Finset.sum_range_succ]
  have h1 : ∀ i ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ (2 * m + 1 - i) =
      -((-1 : ℂ) ^ (2 * m - i)) := fun i hi ↦ by
    have him : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show 2 * m + 1 - i = (2 * m - i) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, sum_neg_one_pow_even]
  norm_num

private lemma rGenus_prime_pow {D₁ D₂ : ℤ} [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rGenus D₁ D₂ h₁ h₂ (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chiD h₁ p) ^ i * (chiD h₂ p) ^ (k - i) := by
  rw [rGenus, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hik hp.pos, Nat.cast_pow, Nat.cast_pow, map_pow, map_pow]

open Classical in
/-- **Genus-character Dirichlet sum**: for every `S ⊆ primeDiscrsOf hD_fund`, with
`D₁ = ∏ P ∈ S, P` and `D₂ = ∏ P ∈ primeDiscrsOf hD_fund \ S, P`,
`∑ A : ClassGroup (𝓞 K), (genusCharClassGroup S A : ℂ) * idealClassCount A n = rGenus D₁ D₂ h₁ h₂ n`. -/
theorem sum_genusChar_idealClassCount_eq_rGenus {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund)
    (n : ℕ) :
    let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    let D₁ := ∏ P ∈ S, P
    let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
    letI : NeZero D₁.natAbs := neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
    letI : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr
      (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
    ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (genusCharClassGroup hD_neg hD_fund hS A : ℂ) * (idealClassCount A n : ℂ) =
      rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
        (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  let : Fact (¬ IsSquare D) := ⟨not_isSquare_int_of_neg hD_neg⟩
  let : NeZero D.natAbs := neZero_natAbs_of_isFundamentalDiscr hD_fund
  dsimp only
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : NumberField.discr K = D :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
  set D₁ := ∏ P ∈ S, P
  set D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
  have h₁ := isFundamentalDiscr_prod_subset hD_fund hS
  have h₂ := isFundamentalDiscr_prod_subset hD_fund (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := S))
  let : NeZero D₁.natAbs := neZero_natAbs_of_isFundamentalDiscr h₁
  let : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr h₂
  have hD₁₂ : D₁ * D₂ = D := by
    rw [mul_comm, Finset.prod_sdiff hS, primeDiscrsOf_prod hD_fund]
  have hcop₁₂ : IsCoprime D₁ D₂ := isCoprime_prod_sdiff hD_fund hS
  have hlhs : ∑ A : ClassGroup (𝓞 K),
      (genusCharClassGroup hD_neg hD_fund hS A : ℂ) * (idealClassCount A n : ℂ) =
      normCoeff K (genusIdealFun hD_neg hD_fund hS) n := by
    rw [normCoeff_eq_sum_absNormFiber]
    have hfib : ∀ A : ClassGroup (𝓞 K),
        (genusCharClassGroup hD_neg hD_fund hS A : ℂ) * (idealClassCount A n : ℂ) =
          ∑ I ∈ (Ideal.absNormFiber (𝓞 K) n).filter (fun I ↦ ClassGroup.mk0 I = A),
            genusIdealFun hD_neg hD_fund hS I := by
      intro A
      rw [idealClassCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.mem_filter] at hI
      simp [genusIdealFun, hI.2]
    simp_rw [hfib]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
      (genusIdealFun hD_neg hD_fund hS)
  rw [hlhs, ← rGenusArith_apply h₁ h₂ n]
  suffices h_eq : normCoeff K (genusIdealFun hD_neg hD_fund hS) = rGenusArith D₁ D₂ h₁ h₂ by
    exact congrArg (· n) h_eq
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (genusIdealFun_isMultiplicative hD_neg hD_fund hS).normCoeff _
      (rGenusArith_isMultiplicative h₁ h₂)).mpr fun p k hp ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  rw [rGenusArith_apply, rGenus_prime_pow h₁ h₂ hp k]
  have hchi_mul : chiD hD_fund p = chiD h₁ p * chiD h₂ p := by
    have hmul := fundamentalDiscriminantChar_mul h₁ h₂ hcop₁₂ (p : ℤ)
    have hcongr : ∀ (E : ℤ) (hE : Int.IsFundamentalDiscr E) (_ : E = D₁ * D₂),
        fundamentalDiscriminantChar E hE (p : ℤ) =
          fundamentalDiscriminantChar (D₁ * D₂) (h₁.mul h₂ hcop₁₂) (p : ℤ) := by
      rintro E hE rfl; rfl
    have hc₁ : chiD h₁ p = (fundamentalDiscriminantChar D₁ h₁ (p : ℤ) : ℂ) := by
      rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
      norm_cast
    have hc₂ : chiD h₂ p = (fundamentalDiscriminantChar D₂ h₂ (p : ℤ) : ℂ) := by
      rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
      norm_cast
    have hcD : chiD hD_fund p = (fundamentalDiscriminantChar D hD_fund (p : ℤ) : ℂ) := by
      rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
      norm_cast
    rw [hcD, hc₁, hc₂, hcongr D hD_fund hD₁₂.symm, hmul, Int.cast_mul]
  have hchiD_discr :
      (fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) p : ℂ) = chiD hD_fund p := by
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have hcongr : ∀ (E : ℤ) (hE : Int.IsFundamentalDiscr E) (_ : E = D),
        (fundamentalDiscriminantChar E hE p : ℂ) = (fundamentalDiscriminantChar D hD_fund p : ℂ) := by
      rintro E hE rfl; rfl
    exact hcongr (discr K) (isFundamentalDiscr_discr hK) hdisc
  have hcop_iff : ∀ {E : ℤ} (hE : Int.IsFundamentalDiscr E) [NeZero E.natAbs],
      IsCoprime (p : ℤ) E →
      ∀ (P : HeightOneSpectrum (𝓞 K)), Ideal.absNorm P.asIdeal = p →
      ∀ {T : Finset ℤ} (hT : T ⊆ primeDiscrsOf hD_fund) (_ : (∏ Q ∈ T, Q) = E),
      genusIdealFun hD_neg hD_fund hT ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ =
        chiD hE p := by
    intro E hE _ hcopE P hNP T hT hTE
    rw [genusIdealFun]
    have h := genusCharClassGroup_mk0_eq_primeDiscriminantCharFun hD_neg hD_fund hT
      ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
      (by simp only [hNP, hTE]; exact hcopE)
    have hcast : (genusCharClassGroup hD_neg hD_fund hT
        (ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) : ℂ) =
        ((genusCharClassGroup hD_neg hD_fund hT
          (ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) : ℤ) : ℂ) := by
      norm_cast
    rw [hcast, h]
    simp only [hNP]
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have hcongr : ∀ (X : ℤ) (hX : Int.IsFundamentalDiscr X) (_ : X = E),
        (fundamentalDiscriminantChar X hX (p : ℤ) : ℂ) =
          (fundamentalDiscriminantChar E hE (p : ℤ) : ℂ) := by
      rintro X hX rfl; rfl
    simpa using hcongr (∏ P ∈ T, P) (isFundamentalDiscr_prod_subset hD_fund hT) hTE
  -- Split on `χ_D(p) ∈ {0, 1, -1}`.
  rcases fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr hK) p with h | h | h
  · -- Case 1: `p` ramifies (`χ_D(p) = 0`).
    have hram := (fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mp h
    obtain ⟨𝔭, _, _⟩ := (inferInstance : Nonempty ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
    have hT := primesOver_eq_singleton_of_mem_ramifiedPrimes hK hram 𝔭
    have hN := absNorm_eq_of_mem_ramifiedPrimes hK hram 𝔭
    rw [← heightOneSpectrumOfLiesOver_asIdeal p 𝔭] at hN
    set P₀ := heightOneSpectrumOfLiesOver p 𝔭
    rw [normCoeff_apply_prime_pow_eq_localArithmeticFactor
      (genusIdealFun_isMultiplicative hD_neg hD_fund hS) hp P₀
      (eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton 𝔭 hT),
      ← hN, localArithmeticFactor_apply_pow, genusIdealFun_primeIdealPow, hN]
    have hpdvdD : (p : ℤ) ∣ D := by
      rw [← hdisc]
      exact (fundamentalDiscriminantChar_prime_eq_zero_iff (isFundamentalDiscr_discr hK) hp).mp
        (by simpa using h)
    rw [← hD₁₂] at hpdvdD
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hpdvdD with hp1 | hp2
    · -- `p ∣ D₁`, so `p ∤ D₂`.
      have hcop2 : IsCoprime (p : ℤ) D₂ :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hdvd ↦
          (Nat.prime_iff_prime_int.mp hp).not_isUnit (hcop₁₂.isUnit_of_dvd' hp1 hdvd)
      have hchi1 : chiD h₁ p = 0 := by
        have h0 : fundamentalDiscriminantChar D₁ h₁ (p : ℤ) = 0 :=
          (fundamentalDiscriminantChar_prime_eq_zero_iff h₁ hp).mpr hp1
        rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        simpa using congrArg (fun x : ℤ ↦ (x : ℂ)) h0
      have hval2 : genusIdealFun hD_neg hD_fund (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := S))
          ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ = chiD h₂ p :=
        hcop_iff h₂ hcop2 P₀ hN (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := S)) rfl
      have hprod1 : genusIdealFun hD_neg hD_fund hS
          ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ *
          genusIdealFun hD_neg hD_fund (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := S))
          ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ = 1 := by
        set A₀ := ClassGroup.mk0 ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩
        have hall := prod_genusCharClassGroup_singleton_eq_one hD_neg hD_fund A₀
        have hall' : (∏ P ∈ primeDiscrsOf hD_fund,
            if hP : P ∈ primeDiscrsOf hD_fund then
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A₀
            else 1) = 1 := by
          rw [← Finset.prod_coe_sort (primeDiscrsOf hD_fund)]
          exact (Finset.prod_congr rfl fun P _ ↦ dite_eq_left P.2).trans hall
        rw [← Finset.prod_sdiff hS] at hall'
        have hS1 : genusCharClassGroup hD_neg hD_fund hS A₀ =
            ∏ P ∈ S, if hP : P ∈ primeDiscrsOf hD_fund then
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A₀ else 1 := by
          rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS]
          have hpe : (∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
              (Finset.singleton_subset_iff.mpr (hS P.2))) A₀ =
              ∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
                (Finset.singleton_subset_iff.mpr (hS P.2)) A₀ := by simp
          rw [hpe, ← Finset.prod_coe_sort S]
          exact Finset.prod_congr rfl fun P _ ↦ by simp only [hS P.2, ↓reduceDIte]
        have hS2 : genusCharClassGroup hD_neg hD_fund
            (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := S)) A₀ =
            ∏ P ∈ primeDiscrsOf hD_fund \ S, if hP : P ∈ primeDiscrsOf hD_fund then
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A₀ else 1 := by
          rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund
            (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := S))]
          have hpe : (∏ P : ↥(primeDiscrsOf hD_fund \ S), genusCharClassGroup hD_neg hD_fund
              (Finset.singleton_subset_iff.mpr (Finset.sdiff_subset P.2))) A₀ =
              ∏ P : ↥(primeDiscrsOf hD_fund \ S), genusCharClassGroup hD_neg hD_fund
                (Finset.singleton_subset_iff.mpr (Finset.sdiff_subset P.2)) A₀ := by simp
          rw [hpe, ← Finset.prod_coe_sort (primeDiscrsOf hD_fund \ S)]
          exact Finset.prod_congr rfl fun P _ ↦ by
            simp only [Finset.sdiff_subset P.2, ↓reduceDIte]
        rw [← hS2, ← hS1, mul_comm] at hall'
        have hallC := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) hall'
        simp only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] at hallC
        exact hallC
      have hval2_sq : (chiD h₂ p) ^ 2 = 1 := by
        rcases fundamentalDiscriminantChar_isQuadratic h₂ p with h2 | h2 | h2
        · exfalso
          have h0 : (p : ℤ) ∣ D₂ :=
            (fundamentalDiscriminantChar_prime_eq_zero_iff h₂ hp).mp (by simpa using h2)
          exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hcop2.isUnit_of_dvd' dvd_rfl h0)
        · have : chiD h₂ p = 1 := by
            rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
          rw [this]; norm_num
        · have : chiD h₂ p = -1 := by
            rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
          rw [this]; norm_num
      have hval1 : genusIdealFun hD_neg hD_fund hS
          ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ = chiD h₂ p := by
        rw [hval2] at hprod1
        linear_combination (chiD h₂ p) * hprod1 -
          genusIdealFun hD_neg hD_fund hS
            ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ * hval2_sq
      rw [hval1, hchi1]
      rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [zero_pow hi0])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0)]
      simp
    · -- `p ∣ D₂`, so `p ∤ D₁`.
      have hcop1 : IsCoprime (p : ℤ) D₁ :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hdvd ↦
          (Nat.prime_iff_prime_int.mp hp).not_isUnit (hcop₁₂.isUnit_of_dvd' hdvd hp2)
      have hchi2 : chiD h₂ p = 0 := by
        have h0 : fundamentalDiscriminantChar D₂ h₂ (p : ℤ) = 0 :=
          (fundamentalDiscriminantChar_prime_eq_zero_iff h₂ hp).mpr hp2
        rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        simpa using congrArg (fun x : ℤ ↦ (x : ℂ)) h0
      have hval1 : genusIdealFun hD_neg hD_fund hS
          ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ = chiD h₁ p :=
        hcop_iff h₁ hcop1 P₀ hN hS rfl
      rw [hval1, hchi2]
      rw [Finset.sum_eq_single k (fun i hi hik ↦ by
        have hki : k - i ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik)
        simp [zero_pow hki]) (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk)]
      simp
  · -- Case 2: `p` splits (`χ_D(p) = 1`).
    obtain ⟨𝔭, 𝔮, hne, hT⟩ := Set.ncard_eq_two.mp
      ((fundamentalDiscriminantChar_discr_eq_one_iff hK p).mp h)
    have h𝔭 : 𝔭 ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hT ▸ Set.mem_insert _ _
    have h𝔮 : 𝔮 ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hT ▸ by simp
    have := h𝔭.1; have := h𝔭.2; have := h𝔮.1; have := h𝔮.2
    have hsplit : ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = Module.finrank ℚ K := by
      rw [hT, Set.ncard_pair hne, hK]
    have hN𝔭 := absNorm_eq_of_ncard_primesOver_eq_finrank 𝔭 hsplit
    have hN𝔮 := absNorm_eq_of_ncard_primesOver_eq_finrank 𝔮 hsplit
    rw [← heightOneSpectrumOfLiesOver_asIdeal p 𝔭] at hN𝔭
    rw [← heightOneSpectrumOfLiesOver_asIdeal p 𝔮] at hN𝔮
    have hne' : heightOneSpectrumOfLiesOver p 𝔭 ≠ heightOneSpectrumOfLiesOver p 𝔮 :=
      fun h ↦ hne (by simpa using congrArg HeightOneSpectrum.asIdeal h)
    rw [normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      (genusIdealFun_isMultiplicative hD_neg hD_fund hS) hp
      {heightOneSpectrumOfLiesOver p 𝔭, heightOneSpectrumOfLiesOver p 𝔮}
      (mem_of_natCast_mem_asIdeal fun P hP ↦ by
        rw [hT] at hP
        rcases hP with hP | hP
        · exact Finset.mem_insert.mpr (Or.inl (HeightOneSpectrum.ext
            (hP.trans (heightOneSpectrumOfLiesOver_asIdeal p 𝔭).symm)))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (HeightOneSpectrum.ext
            ((Set.mem_singleton_iff.mp hP).trans (heightOneSpectrumOfLiesOver_asIdeal p 𝔮).symm)))),
      Finset.prod_pair hne',
      localArithmeticFactor_genusIdealFun_mul_apply_pow hD_neg hD_fund hS _ _ hp hN𝔭 hN𝔮]
    have hchiD1 : chiD hD_fund p = 1 := by rw [← hchiD_discr, h]; simp
    have hpndvd : ¬ ((p : ℤ) ∣ D) := fun hdvd ↦ by
      have : chiD hD_fund p = 0 := by
        have h0 : fundamentalDiscriminantChar D hD_fund (p : ℤ) = 0 :=
          (fundamentalDiscriminantChar_prime_eq_zero_iff hD_fund hp).mpr hdvd
        rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        simpa using congrArg (fun x : ℤ ↦ (x : ℂ)) h0
      rw [this] at hchiD1; norm_num at hchiD1
    have hcop1 : IsCoprime (p : ℤ) D₁ :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hdvd ↦
        hpndvd (hdvd.trans ⟨D₂, hD₁₂.symm⟩)
    have hvalP := hcop_iff h₁ hcop1 (heightOneSpectrumOfLiesOver p 𝔭) hN𝔭 hS rfl
    have hvalQ := hcop_iff h₁ hcop1 (heightOneSpectrumOfLiesOver p 𝔮) hN𝔮 hS rfl
    rw [hvalP, hvalQ]
    have hchi12 : chiD h₁ p = chiD h₂ p := by
      have hmul : chiD h₁ p * chiD h₂ p = 1 := by rw [← hchi_mul, hchiD1]
      rcases fundamentalDiscriminantChar_isQuadratic h₁ p with h1 | h1 | h1 <;>
        rcases fundamentalDiscriminantChar_isQuadratic h₂ p with h2 | h2 | h2
      · have ha : chiD h₁ p = 0 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        rw [ha, zero_mul] at hmul; norm_num at hmul
      · have ha : chiD h₁ p = 0 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        rw [ha, zero_mul] at hmul; norm_num at hmul
      · have ha : chiD h₁ p = 0 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        rw [ha, zero_mul] at hmul; norm_num at hmul
      · have hb : chiD h₂ p = 0 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
        rw [hb, mul_zero] at hmul; norm_num at hmul
      · have ha : chiD h₁ p = 1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        have hb : chiD h₂ p = 1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
        rw [ha, hb]
      · have ha : chiD h₁ p = 1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        have hb : chiD h₂ p = -1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
        rw [ha, hb] at hmul; norm_num at hmul
      · have hb : chiD h₂ p = 0 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
        rw [hb, mul_zero] at hmul; norm_num at hmul
      · have ha : chiD h₁ p = -1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        have hb : chiD h₂ p = 1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
        rw [ha, hb] at hmul; norm_num at hmul
      · have ha : chiD h₁ p = -1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        have hb : chiD h₂ p = -1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h2]; simp
        rw [ha, hb]
    rw [hchi12]
  · -- Case 3: `p` is inert (`χ_D(p) = -1`).
    obtain ⟨hunram, hone⟩ := (fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).mp h
    obtain ⟨𝔭, hT⟩ := Set.ncard_eq_one.mp hone
    have h𝔭 : 𝔭 ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hT ▸ rfl
    have := h𝔭.1; have := h𝔭.2
    have he : 𝔭.ramificationIdx ℤ = 1 :=
      (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp
        (by simpa [hp] using hunram)) 𝔭 inferInstance
    have hN : Ideal.absNorm 𝔭 = p ^ 2 := by
      rw [absNorm_eq_pow_finrank_of_primesOver_eq_singleton 𝔭 hT he, hK]
    set P₀ := heightOneSpectrumOfLiesOver p 𝔭
    rw [normCoeff_apply_prime_pow_eq_localArithmeticFactor
      (genusIdealFun_isMultiplicative hD_neg hD_fund hS) hp P₀
      (eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton 𝔭 hT)]
    have hchiD_neg : chiD hD_fund p = -1 := by rw [← hchiD_discr, h]; simp
    have hchi_sq_one : (chiD h₁ p) ^ 2 = 1 := by
      have hmul : chiD h₁ p * chiD h₂ p = -1 := by rw [← hchi_mul, hchiD_neg]
      rcases fundamentalDiscriminantChar_isQuadratic h₁ p with h1 | h1 | h1
      · have ha : chiD h₁ p = 0 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        rw [ha, zero_mul] at hmul; norm_num at hmul
      · have ha : chiD h₁ p = 1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        rw [ha]; norm_num
      · have ha : chiD h₁ p = -1 := by
          rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, h1]; simp
        rw [ha]; norm_num
    have hchi2_eq : chiD h₂ p = -chiD h₁ p := by
      have hmul : chiD h₁ p * chiD h₂ p = -1 := by rw [← hchi_mul, hchiD_neg]
      linear_combination (chiD h₁ p) * hmul - chiD h₂ p * hchi_sq_one
    have hpndvd : ¬ ((p : ℤ) ∣ D) := fun hdvd ↦ by
      have : chiD hD_fund p = 0 := by
        have h0 : fundamentalDiscriminantChar D hD_fund (p : ℤ) = 0 :=
          (fundamentalDiscriminantChar_prime_eq_zero_iff hD_fund hp).mpr hdvd
        rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        simpa using congrArg (fun x : ℤ ↦ (x : ℂ)) h0
      rw [this] at hchiD_neg; norm_num at hchiD_neg
    have hcop1 : IsCoprime (p : ℤ) D₁ :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hdvd ↦
        hpndvd (hdvd.trans ⟨D₂, hD₁₂.symm⟩)
    have hvalP0 : genusIdealFun hD_neg hD_fund hS
        ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩ = 1 := by
      rw [genusIdealFun]
      have hNP0 : Ideal.absNorm P₀.asIdeal = p ^ 2 := by
        simpa [P₀, heightOneSpectrumOfLiesOver_asIdeal] using hN
      have hmk := genusCharClassGroup_mk0_eq_primeDiscriminantCharFun hD_neg hD_fund hS
        ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩
        (by
          change IsCoprime (Ideal.absNorm P₀.asIdeal : ℤ) (∏ P ∈ S, P)
          rw [hNP0, Nat.cast_pow]
          exact hcop1.pow_left)
      have hcast : (genusCharClassGroup hD_neg hD_fund hS
          (ClassGroup.mk0 ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩) : ℂ) =
          ((genusCharClassGroup hD_neg hD_fund hS
            (ClassGroup.mk0 ⟨P₀.asIdeal, mem_nonZeroDivisors_of_ne_zero P₀.ne_bot⟩) : ℤ) : ℂ) := by
        norm_cast
      rw [hcast, hmk]
      change ((fundamentalDiscriminantChar D₁ h₁ (Ideal.absNorm P₀.asIdeal : ℤ) : ℤ) : ℂ) = 1
      rw [hNP0, Nat.cast_pow]
      have hsq : (fundamentalDiscriminantChar D₁ h₁ p : ℂ) ^ 2 = (chiD h₁ p) ^ 2 := by
        rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
      rw [Int.cast_pow, Int.cast_natCast, map_pow, Int.cast_pow, hsq, hchi_sq_one]
    have hsum_rhs : ∑ i ∈ Finset.range (k + 1), (chiD h₁ p) ^ i * (chiD h₂ p) ^ (k - i) =
        if Even k then 1 else 0 := by
      rw [hchi2_eq]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (chiD h₁ p) ^ i * (-chiD h₁ p) ^ (k - i) = (-1 : ℂ) ^ (k - i) * (chiD h₁ p) ^ k := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm ((chiD h₁ p) ^ i),
          mul_assoc, ← pow_add, Nat.add_sub_cancel' hik]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
      · have hev : Even (m + m) := ⟨m, rfl⟩
        simp only [hev, ↓reduceIte]
        have hch : (chiD h₁ p) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul, hchi_sq_one, one_pow]
        rw [hch, mul_one, ← two_mul]
        exact sum_neg_one_pow_even m
      · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
        obtain ⟨m, rfl⟩ := hodd
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, sum_neg_one_pow_odd m, zero_mul]
    rw [hsum_rhs]
    have hNP0 : Ideal.absNorm P₀.asIdeal = p ^ 2 := by
      simpa [P₀, heightOneSpectrumOfLiesOver_asIdeal] using hN
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
    · have hev : Even (m + m) := ⟨m, rfl⟩
      simp only [hev, ↓reduceIte]
      rw [← two_mul, pow_mul, ← hNP0,
        localArithmeticFactor_apply_pow, genusIdealFun_primeIdealPow, hvalP0, one_pow]
    · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
      rw [localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq]
      rintro ⟨n, hn⟩
      rw [hNP0, ← pow_mul, (Nat.pow_right_injective hp.two_le).eq_iff] at hn
      exact Nat.not_even_iff_odd.mpr hodd ⟨n, by omega⟩

end GenusDirichletSum

/-! ## Section 4: Principal genus orthogonality -/

section PrincipalGenusOrthogonality

open Classical in
/-- **Principal genus orthogonality (class-wise)**: summing `χ_S(A)` over all `S ⊆ primeDiscrsOf hD_fund`
gives `2 ^ (primeDiscrsOf hD_fund).card` when `A` is a square in `ClassGroup (𝓞 K)`, and `0`
otherwise. -/
theorem sum_genusCharClassGroup_powerset_eq {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ∑ S ∈ (primeDiscrsOf hD_fund).powerset,
        (if hS : S ⊆ primeDiscrsOf hD_fund then (genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) =
        if IsSquare A then (2 : ℂ) ^ (primeDiscrsOf hD_fund).card else 0 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  let : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  intro A
  have hterm : ∀ S ∈ (primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then (genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) =
        ∏ P ∈ S, if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 1 := by
    intro S hS
    have hS' := Finset.mem_powerset.mp hS
    rw [dite_eq_left hS', genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS']
    have hprod_eval : (∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr (hS' P.property))) A =
        ∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr (hS' P.property)) A := by
      simp
    rw [hprod_eval, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [dite_eq_left (hS' P.2)]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add]
  set e := (NumberField.NarrowClassGroup.toClassGroupEquiv
    (K := QuadraticAlgebra ℚ (D : ℚ) 0)).symm
  set B := e A
  have hsq : IsSquare A ↔ IsSquare B :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by dsimp [B]; rw [hx, _root_.map_mul]⟩,
     fun ⟨y, hy⟩ ↦ ⟨e.symm y, by apply e.injective; rw [_root_.map_mul, e.apply_symm_apply]; exact hy⟩⟩
  simp only [hsq]
  rw [isSquare_iff_forall_genusCharFunNarrowClassGroupHom_eq_one
    (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP)
    (atMostOneEven_primeDiscrsOf hD_fund)
    (genusData_prod hD_neg hD_fund)
    (genusData (D := D)).2.2.1
    (genusData (D := D)).2.2.2.1
    (genusData (D := D)).2.2.2.2]
  split_ifs with h
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    rw [dite_eq_left hP]
    have h1 : genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = 1 :=
      h P hP
    rw [h1]
    norm_num
  · push Not at h
    obtain ⟨P, hP, hne⟩ := h
    refine Finset.prod_eq_zero hP ?_
    rw [dite_eq_left hP]
    have hne' : genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A ≠ 1 :=
      hne
    rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) A) with h1 | hm1
    · exact absurd h1 hne'
    · rw [hm1]
      norm_num

open Classical in
/-- **Principal genus orthogonality (genus-sum identity)**: summing `rGenus D₁ D₂ n` over all
`S ⊆ primeDiscrsOf hD_fund` counts `2 ^ (primeDiscrsOf hD_fund).card` times the number of
nonzero integral ideals of norm `n` in square ideal classes. -/
theorem sum_genus_orthogonality {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (n : ℕ) :
    let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
    ∑ S ∈ (primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
          (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n
      else 0) =
      (2 : ℂ) ^ (primeDiscrsOf hD_fund).card *
        ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          if IsSquare A then (idealClassCount A n : ℂ) else 0 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  have h1 : ∀ S ∈ (primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
          (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n
      else 0) =
      ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (if hS : S ⊆ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) * (idealClassCount A n : ℂ) := by
    intro S hS
    have hS' := Finset.mem_powerset.mp hS
    rw [dite_eq_left hS', ← sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS' n]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [dite_eq_left hS']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_genusCharClassGroup_powerset_eq hD_neg hD_fund]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  split_ifs <;> ring

end PrincipalGenusOrthogonality

end TauTrack.GrossZagier.GrossGenus
