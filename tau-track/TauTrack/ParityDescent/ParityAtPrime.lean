module

public import TauTrack.Descent.ParityAtTwo

/-!
# The parity of a valuation from the norm, at any prime `p`

`Descent/ParityAtTwo.lean` removes the prime above 2 from the set `S` of a 2-descent: a class whose norm
is a square has even valuation at a prime `𝔭 = (θ)` of the cubic field when `v₂(N θ) = 1` and norms
of elements outside `𝔭` are odd. Nothing in that argument uses `p = 2`. Here it is stated for a
prime `p`, so that it also removes a totally ramified prime above an odd `p` (for `y² + y = x³`,
the prime `(1 − β)` above 3 in `ℚ(∛2)`).

* `not_dvd_card_of_isUnit`: a finite commutative ring in which `p` is a unit has order prime to `p`.
* `not_dvd_norm_of_notMem`: if every maximal ideal containing `p` is `𝔭`, an element outside `𝔭` has
  norm prime to `p`.
* `padicValRat_norm_eq_neg_toAdd_valuationOfNeZero`: for a prime `w = (θ)` with `v_p(N θ) = 1`, and
  norms of elements outside `w` prime to `p`: `v_p(N u) = −v_w(u)`.
* `two_dvd_toAdd_valuationOfNeZero_of_isSquare`: **a unit of square norm has even valuation at
  `w`.**

S52 queue row 6b (`docs/batches/S52-progress.md`, sheet CS-Cubes).
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped NumberField nonZeroDivisors

namespace TauTrack.ParityDescent

/-- **A finite commutative ring in which `p` is a unit has order prime to `p`** (Cauchy). -/
theorem not_dvd_card_of_isUnit {Q : Type*} [CommRing Q] [Finite Q] (p : ℕ) [hp : Fact p.Prime]
    (h : IsUnit (p : Q)) : ¬p ∣ Nat.card Q := by
  intro hd
  have := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨r, hr⟩ := exists_prime_addOrderOf_dvd_card p hd
  have hpr : (p : Q) * r = 0 := by
    rw [← nsmul_eq_mul, ← hr, addOrderOf_nsmul_eq_zero]
  rw [h.mul_right_eq_zero.mp hpr, addOrderOf_zero] at hr
  exact hp.out.one_lt.ne hr

variable {F : Type*} [Field F] [NumberField F]

/-- **Outside the only prime above `p`, norms are prime to `p`.** -/
theorem not_dvd_norm_of_notMem (p : ℕ) [Fact p.Prime] {𝔭 : Ideal (𝓞 F)}
    (hp : ∀ P : Ideal (𝓞 F), P.IsMaximal → (p : 𝓞 F) ∈ P → P = 𝔭) {x : 𝓞 F} (hx : x ∉ 𝔭) :
    ¬(p : ℤ) ∣ Algebra.norm ℤ x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ 𝔭.zero_mem)
  have htop : Ideal.span {x} ⊔ Ideal.span {(p : 𝓞 F)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpP : (p : 𝓞 F) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hxP : x ∈ P := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
    exact hx (hp P hP hpP ▸ hxP)
  have hunit : IsUnit (p : 𝓞 F ⧸ Ideal.span {x}) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨a, ha, b, hb, hab⟩ := htop
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have ha0 : Ideal.Quotient.mk (Ideal.span {x}) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    calc (p : 𝓞 F ⧸ Ideal.span {x}) * Ideal.Quotient.mk _ c =
          Ideal.Quotient.mk (Ideal.span {x}) (a + c * p) := by
          rw [map_add, ha0, zero_add, map_mul, map_natCast, mul_comm]
      _ = 1 := by rw [hab, map_one]
  have hfin : Finite (𝓞 F ⧸ Ideal.span {x}) := by
    rw [← Ideal.absNorm_ne_zero_iff, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx0
  have hnd := not_dvd_card_of_isUnit p hunit
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton] at hnd
  exact fun h ↦ hnd (Int.natCast_dvd.mp h)

section Valuation

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L] [FiniteDimensional ℚ L]

variable (p : ℕ) [hp : Fact p.Prime]

/-- An element of `B` is a power of the generator `θ` of `w` times an element outside `w`, and its
valuation and the `p`-adic valuation of its norm are both read off the exponent. -/
private theorem exists_pow_mul (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ})
    (hNθ : padicValRat p (Algebra.norm ℚ (algebraMap B L θ)) = 1)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat p (Algebra.norm ℚ (algebraMap B L a)) = 0)
    {x : B} (hx : x ≠ 0) :
    ∃ k : ℕ, w.valuation L (algebraMap B L x) = WithZero.exp (-(k : ℤ)) ∧
      padicValRat p (Algebra.norm ℚ (algebraMap B L x)) = k := by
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

/-- **The valuation at `w = (θ)` is minus the `p`-adic valuation of the norm**, when
`v_p(N θ) = 1` and every element of `B` outside `w` has norm a `p`-adic unit. -/
theorem padicValRat_norm_eq_neg_toAdd_valuationOfNeZero (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ})
    (hNθ : padicValRat p (Algebra.norm ℚ (algebraMap B L θ)) = 1)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat p (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) :
    padicValRat p (Algebra.norm ℚ (u : L)) = -Multiplicative.toAdd (w.valuationOfNeZero u) := by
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
  obtain ⟨i, hvi, hni⟩ := exists_pow_mul p w hθ hNθ hunit hx0
  obtain ⟨j, hvj, hnj⟩ := exists_pow_mul p w hθ hNθ hunit hy0
  have hNu : Algebra.norm ℚ (u : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
  have hNy : Algebra.norm ℚ (algebraMap B L y) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hyL
  have hn : padicValRat p (Algebra.norm ℚ (u : L)) + j = i := by
    rw [← hni, ← hnj, ← padicValRat.mul hNu hNy, ← map_mul, hmul]
  have hv : w.valuation L (u : L) * WithZero.exp (-(j : ℤ)) = WithZero.exp (-(i : ℤ)) := by
    rw [← hvi, ← hvj, ← map_mul, hmul]
  have hm : ((w.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) := rfl
  rw [← w.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at hv
  linarith

/-- **The parity at `p`.** A unit of `L` whose norm is a square in `ℚ` has even valuation at `w`. -/
theorem two_dvd_toAdd_valuationOfNeZero_of_isSquare (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ})
    (hNθ : padicValRat p (Algebra.norm ℚ (algebraMap B L θ)) = 1)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat p (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  obtain ⟨q, hq⟩ := hu
  have hNu : Algebra.norm ℚ (u : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hNu (by rw [hq, mul_zero])
  have h := padicValRat_norm_eq_neg_toAdd_valuationOfNeZero p w hθ hNθ hunit u
  rw [hq, padicValRat.mul hq0 hq0] at h
  exact ⟨-padicValRat p q, by linarith⟩

end Valuation

end TauTrack.ParityDescent
