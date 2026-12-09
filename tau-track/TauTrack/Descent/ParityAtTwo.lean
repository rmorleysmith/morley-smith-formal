module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic148

/-!
# S51 stage 9(b): the parity at 2

In explicit 2-descent the Selmer classes live in the square classes of a cubic field `K`. A class
whose norm is a square in `ℚ` has even valuation at a prime `𝔭` of `K` **if `𝔭` is the only prime
above 2 and has norm 2**: then the 2-adic valuation of the norm is the `𝔭`-adic valuation. So the
prime above 2 can be removed from the set `S` of the descent bound with no local analysis at 2.

For every curve `y² + y = x³ + a₂x² + a₄x + a₆` the cubic satisfied by `θ = 2x` is
`θ³ + 2a₂θ² + 4a₄θ + 8a₆ + 2`, which is Eisenstein at 2, so the hypothesis holds; here it is applied
to TauCeti's cubic field of discriminant 148, the field of the 2-descent of 37a1.

## Main results

* `odd_card_of_isUnit_two`: a finite commutative ring in which 2 is a unit has odd order.
* `odd_norm_of_notMem`: if every maximal ideal containing 2 is `𝔭`, an element outside `𝔭` has odd
  norm.
* `padicValRat_norm_eq_neg_toAdd_valuationOfNeZero`: for a prime `w = (θ)` of a Dedekind domain `B`
  with `v₂(N θ) = 1`, and norms of elements outside `w` 2-adic units, `v₂(N u) = -v_w(u)` for every
  `u ∈ Lˣ`.
* `two_dvd_toAdd_valuationOfNeZero_of_isSquare`: the parity, for a class of square norm.
* `Cubic148.eq_span_generator_of_two_mem`: in TauCeti's cubic field of discriminant 148, every prime
  containing 2 is `(θ)`.
* `Cubic148.two_dvd_toAdd_valuationOfNeZero_of_isSquare`: there, a unit of `K` of square norm has
  even valuation at `(θ)`.
-/

@[expose] public section

open IsDedekindDomain NumberField Polynomial
open scoped NumberField nonZeroDivisors

namespace TauTrack.Descent

/-! ### Odd norms -/

/-- **A finite commutative ring in which `2` is a unit has odd order**: an element of additive order
`2` (Cauchy) would be killed by the unit `2`. -/
theorem odd_card_of_isUnit_two {Q : Type*} [CommRing Q] [Finite Q] (h : IsUnit (2 : Q)) :
    Odd (Nat.card Q) := by
  refine Nat.not_even_iff_odd.mp fun he ↦ ?_
  have := Fintype.ofFinite Q
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_eq_fintype_card] at he
  obtain ⟨r, hr⟩ := exists_prime_addOrderOf_dvd_card 2 (even_iff_two_dvd.mp he)
  have h2r : (2 : Q) * r = 0 := by
    rw [two_mul, ← two_nsmul, ← hr, addOrderOf_nsmul_eq_zero]
  rw [h.mul_right_eq_zero.mp h2r, addOrderOf_zero] at hr
  exact absurd hr (by norm_num)

variable {F : Type*} [Field F] [NumberField F]

/-- **Outside the only prime above 2, norms are odd.** If every maximal ideal of `𝓞 F` containing
`2` is `𝔭`, then for `x ∉ 𝔭` the ideals `(x)` and `(2)` are coprime, `2` is a unit in `𝓞 F ⧸ (x)`,
and the order `|N x|` of that ring is odd. -/
theorem odd_norm_of_notMem {𝔭 : Ideal (𝓞 F)}
    (h2 : ∀ P : Ideal (𝓞 F), P.IsMaximal → (2 : 𝓞 F) ∈ P → P = 𝔭) {x : 𝓞 F} (hx : x ∉ 𝔭) :
    Odd (Algebra.norm ℤ x) := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ 𝔭.zero_mem)
  have htop : Ideal.span {x} ⊔ Ideal.span {(2 : 𝓞 F)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have h2P : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self 2))
    have hxP : x ∈ P := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
    exact hx (h2 P hP h2P ▸ hxP)
  have hunit : IsUnit (2 : 𝓞 F ⧸ Ideal.span {x}) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨a, ha, b, hb, hab⟩ := htop
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have ha0 : Ideal.Quotient.mk (Ideal.span {x}) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    calc (2 : 𝓞 F ⧸ Ideal.span {x}) * Ideal.Quotient.mk _ c =
          Ideal.Quotient.mk (Ideal.span {x}) (a + c * 2) := by
          rw [map_add, ha0, zero_add, map_mul, map_ofNat, mul_comm]
      _ = 1 := by rw [hab, map_one]
  have hfin : Finite (𝓞 F ⧸ Ideal.span {x}) := by
    rw [← Ideal.absNorm_ne_zero_iff, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx0
  have hodd := odd_card_of_isUnit_two hunit
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton] at hodd
  exact Int.natAbs_odd.mp hodd

/-! ### The valuation is the 2-adic valuation of the norm -/

section Valuation

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L] [FiniteDimensional ℚ L]

/-- An element of `B` is a power of the generator `θ` of `w` times an element outside `w`, and its
valuation and the 2-adic valuation of its norm are both read off the exponent. -/
private theorem exists_pow_mul (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ})
    (hNθ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ)) = 1)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    {x : B} (hx : x ≠ 0) :
    ∃ k : ℕ, w.valuation L (algebraMap B L x) = WithZero.exp (-(k : ℤ)) ∧
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    exact w.ne_bot (by rw [hθ, Ideal.span_singleton_eq_bot])
  have hθu : ¬IsUnit θ := by
    intro hu
    exact w.isPrime.ne_top (by rw [hθ, Ideal.span_singleton_eq_top]; exact hu)
  obtain ⟨a, hxa, hna⟩ := (FiniteMultiplicity.of_not_isUnit hθu hx).exists_eq_pow_mul_and_not_dvd
  set k := multiplicity θ x
  have ha : a ∉ w.asIdeal := by rwa [hθ, Ideal.mem_span_singleton]
  have hinj := IsFractionRing.injective B L
  have hθL : algebraMap B L θ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hθ0
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ w.asIdeal.zero_mem)
  have haL : algebraMap B L a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha0
  refine ⟨k, ?_, ?_⟩
  · rw [hxa, map_mul, map_pow, map_mul, map_pow, w.valuation_of_algebraMap,
      w.intValuation_singleton hθ0 hθ, (w.valuation_eq_one_iff_notMem (K := L)).mpr ha, mul_one,
      ← WithZero.exp_nsmul]
    simp
  · have hN0 : Algebra.norm ℚ (algebraMap B L θ) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hθL
    have hNa : Algebra.norm ℚ (algebraMap B L a) ≠ 0 := Algebra.norm_ne_zero_iff.mpr haL
    rw [hxa, map_mul, map_pow, map_mul, map_pow, padicValRat.mul (pow_ne_zero _ hN0) hNa,
      padicValRat.pow _, hNθ, hunit a ha]
    simp

/-- **The valuation at `w = (θ)` is minus the 2-adic valuation of the norm**, when `v₂(N θ) = 1`
and every element of `B` outside `w` has norm a 2-adic unit. -/
theorem padicValRat_norm_eq_neg_toAdd_valuationOfNeZero (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ})
    (hNθ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ)) = 1)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) :
    padicValRat 2 (Algebra.norm ℚ (u : L)) = -Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hinj := IsFractionRing.injective B L
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL : algebraMap B L y ≠ 0 := (map_ne_zero_iff _ hinj).mpr hy0
  have hxL : algebraMap B L x ≠ 0 := by
    intro h
    rw [h, zero_div] at hxy
    exact u.ne_zero hxy.symm
  have hx0 : x ≠ 0 := fun h ↦ hxL (by rw [h, map_zero])
  have hmul : (u : L) * algebraMap B L y = algebraMap B L x := by
    rw [← hxy, div_mul_cancel₀ _ hyL]
  obtain ⟨i, hvi, hni⟩ := exists_pow_mul w hθ hNθ hunit hx0
  obtain ⟨j, hvj, hnj⟩ := exists_pow_mul w hθ hNθ hunit hy0
  -- the norm side
  have hNu : Algebra.norm ℚ (u : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
  have hNy : Algebra.norm ℚ (algebraMap B L y) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hyL
  have hn : padicValRat 2 (Algebra.norm ℚ (u : L)) + j = i := by
    rw [← hni, ← hnj, ← padicValRat.mul hNu hNy, ← map_mul, hmul]
  -- the valuation side
  have hv : w.valuation L (u : L) * WithZero.exp (-(j : ℤ)) = WithZero.exp (-(i : ℤ)) := by
    rw [← hvi, ← hvj, ← map_mul, hmul]
  have hm : ((w.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) := rfl
  rw [← w.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at hv
  linarith

/-- **The parity at 2.** Under the hypotheses of
`padicValRat_norm_eq_neg_toAdd_valuationOfNeZero`, a unit of `L` whose norm is a square in `ℚ` has
even valuation at `w`. -/
theorem two_dvd_toAdd_valuationOfNeZero_of_isSquare (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ})
    (hNθ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ)) = 1)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq⟩ := hu
  have hNu : Algebra.norm ℚ (u : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hNu (by rw [hq, mul_zero])
  have h := padicValRat_norm_eq_neg_toAdd_valuationOfNeZero w hθ hNθ hunit u
  rw [hq, padicValRat.mul hq0 hq0] at h
  exact ⟨-padicValRat 2 q, by linarith⟩

end Valuation

/-! ### The cubic field of discriminant 148 -/

namespace Cubic148

open TauCeti.NumberField.Cubic148

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 - 4 * X + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- `(θ)` has norm 2. -/
theorem absNorm_span_generator : (Ideal.span {θ} : Ideal (𝓞 K)).absNorm = 2 := by
  rw [Ideal.absNorm_span_singleton, norm_generator hmin hgen]
  norm_num

/-- `(θ)` is a maximal ideal: its norm is the prime `2`. -/
theorem isMaximal_span_generator : (Ideal.span {θ} : Ideal (𝓞 K)).IsMaximal := by
  have hnorm := absNorm_span_generator hmin hgen
  have hprime : (Ideal.span {θ} : Ideal (𝓞 K)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm]; exact Nat.prime_two)
  have hne : (Ideal.span {θ} : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h
    simp [h] at hnorm
  exact hprime.isMaximal hne

/-- **`(θ)` is the only prime above 2**: a prime containing `2` contains `θ³ = 2(2θ - 1)`, hence
`θ`, hence the maximal ideal `(θ)`. -/
theorem eq_span_generator_of_two_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h2 : (2 : 𝓞 K) ∈ P) :
    P = Ideal.span {θ} := by
  have heq : θ ^ 3 - 4 * θ + 2 = 0 := by
    have h := minpoly.aeval ℤ θ
    rw [hmin] at h
    have h4 : aeval θ (4 : ℤ[X]) = (4 : 𝓞 K) := map_ofNat _ 4
    have h2' : aeval θ (2 : ℤ[X]) = (2 : 𝓞 K) := map_ofNat _ 2
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, h4, h2'] using h
  have hpow : θ ^ 3 ∈ P := by
    have h := P.sub_mem (P.mul_mem_right (2 * θ) h2) h2
    convert h using 1
    linear_combination heq
  have hθ : θ ∈ P := hP.mem_of_pow_mem 3 hpow
  exact ((isMaximal_span_generator hmin hgen).eq_of_le hP.ne_top
    ((Ideal.span_singleton_le_iff_mem P).mpr hθ)).symm

/-- The prime `(θ)` above 2, as a point of the height-one spectrum. -/
noncomputable def primeAboveTwo : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {θ}
  isPrime := (isMaximal_span_generator hmin hgen).isPrime
  ne_bot := by
    intro h
    have hnorm := absNorm_span_generator hmin hgen
    rw [h, Ideal.absNorm_bot] at hnorm
    norm_num at hnorm

/-- **An element of `𝓞 K` outside `(θ)` has odd norm.** -/
theorem odd_norm_of_notMem_span_generator {x : 𝓞 K} (hx : x ∉ Ideal.span {θ}) :
    Odd (Algebra.norm ℤ x) :=
  odd_norm_of_notMem (fun _ hP h2 ↦ eq_span_generator_of_two_mem hmin hgen hP.isPrime h2) hx

/-- **The parity at 2 for the field of 37a1's descent.** A unit of `K` whose norm is a square in
`ℚ` has even valuation at the prime `(θ)` above 2. -/
theorem two_dvd_toAdd_valuationOfNeZero_of_isSquare (u : Kˣ)
    (hu : IsSquare (Algebra.norm ℚ (u : K))) :
    (2 : ℤ) ∣ Multiplicative.toAdd ((primeAboveTwo hmin hgen).valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare (primeAboveTwo hmin hgen)
    (θ := θ) rfl ?_
    (fun a ha ↦ ?_) u hu
  · change padicValRat 2 (Algebra.norm ℚ (θ : K)) = 1
    rw [← Algebra.coe_norm_int, norm_generator hmin hgen]
    rw [show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · change padicValRat 2 (Algebra.norm ℚ (a : K)) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (odd_norm_of_notMem_span_generator hmin hgen ha))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

end Cubic148

end TauTrack.Descent
