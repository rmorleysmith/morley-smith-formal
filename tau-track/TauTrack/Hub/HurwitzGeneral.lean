module

public import TauTrack.Hub.HurwitzTower
public import TauTrack.Hub.RamanujanEuler
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units

/-!
# Hub: `H(n₀f²) = h_K·((μχ) ⋆ σ₁)(f)` for every conductor `f`

Let `K` be imaginary quadratic with discriminant `−n₀` and `w_K = 2`. For every `f ≥ 1`,

`H(n₀ f²) = h_K · ((μχ) ⋆ σ₁)(f) = h_K · Σ_{d ∣ f} Π_{p ∣ d} p^{v_p(d) − 1}(p − χ(p))`
(`hurwitz_eq_cohenAF`).

* `neg_emod_four_of_mem_primitiveReducedForms`: a form of discriminant `−r` forces `−r ≡ 0, 1 mod 4`.
* `dvd_of_sq_mul_eq`: if `r g² = n₀ f²` with `−n₀` fundamental and `−r ≡ 0, 1 mod 4`, then `g ∣ f`.
  So in `H(n₀f²) = Σ_{g² ∣ n₀f²} 2h(n₀f²/g²)/w`, only the `g ∣ f` contribute.
* `phiAF χ = (μχ) ⋆ id` takes the value `Π_{p ∣ d} p^{v − 1}(p − χ(p))` (`phiAF_apply`). That is
  TauCeti's class number of the order of conductor `d` divided by `h_K` (Cox 7.24). Summed over the
  divisors it gives `cohenAF χ = (μχ) ⋆ σ₁` (`sum_divisors_phiAF`).

For every imaginary quadratic `K`, including `ℚ(i)` and `ℚ(√−3)`,
`H(n₀f²) = (2h_K/w_K)·((μχ) ⋆ σ₁)(f)` (`hurwitz_eq_cohenAF_of_imagQuadratic`). The extra roots of
unity are absorbed by `weight_mul_index`: `w(n₀d²)·[O_K^× : O_d^×] = w_K`, from TauCeti's unit index
(`index_range_unitsMap_intAddMulOrder_mul_two`). Since `2h_K/w_K = L(0, χ)`, every Hurwitz class
number is `L(0, χ_D)` times the `f`-th coefficient of `ζ(s)ζ(s − 1)/L(s, χ_D)`.

Credits: Hurwitz and Kronecker; Dedekind and Weber; Cox, Theorem 7.24 (in TauCeti, with the unit
index); Cohen (1975).
-/

@[expose] public section

open ArithmeticFunction TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.NumberFieldOrder TauCeti.Multiquadratic

namespace TauTrack.Hub

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-! ### Which divisors contribute -/

theorem neg_emod_four_of_mem_primitiveReducedForms {r : ℕ} (hr : r ≠ 0)
    {F : BinaryQuadraticForm ℤ} (hF : F ∈ primitiveReducedForms r) :
    (-(r : ℤ)) % 4 = 0 ∨ (-(r : ℤ)) % 4 = 1 := by
  obtain ⟨hd, -, -⟩ := (mem_primitiveReducedForms hr).mp hF
  rw [BinaryQuadraticForm.discrim_def, discrim] at hd
  rw [← hd]
  rcases Int.even_or_odd F.b with ⟨k, hk⟩ | hk
  · left
    have : F.b ^ 2 - 4 * F.a * F.c = 4 * (k * k - F.a * F.c) := by rw [hk]; ring
    rw [this]; simp
  · right
    have := Int.sq_emod_four_eq_one_of_odd hk
    rw [show F.b ^ 2 - 4 * F.a * F.c = F.b ^ 2 + 4 * (-(F.a * F.c)) by ring,
      Int.add_mul_emod_self_left]
    exact this

/-- **Only `g ∣ f` contribute.** If `r g² = n₀ f²` with `−n₀` fundamental and `−r` a discriminant,
then `g ∣ f`. -/
theorem dvd_of_sq_mul_eq {n₀ r g f : ℕ} (hD : Int.IsFundamentalDiscr (-(n₀ : ℤ)))
    (hg : 0 < g) (h : r * g ^ 2 = n₀ * f ^ 2)
    (hr : (-(r : ℤ)) % 4 = 0 ∨ (-(r : ℤ)) % 4 = 1) : g ∣ f := by
  have hgcd : 0 < Nat.gcd g f := Nat.gcd_pos_of_pos_left _ hg
  obtain ⟨g', f', hcop, hg', hf'⟩ := Nat.exists_coprime g f
  -- `g = g' e`, `f = f' e`
  set e := Nat.gcd g f
  have he : 0 < e := hgcd
  have h' : r * g' ^ 2 = n₀ * f' ^ 2 := by
    have : (r * g' ^ 2) * e ^ 2 = (n₀ * f' ^ 2) * e ^ 2 := by
      rw [hg', hf'] at h; linarith [h, show r * (g' * e) ^ 2 = r * g' ^ 2 * e ^ 2 by ring,
        show n₀ * (f' * e) ^ 2 = n₀ * f' ^ 2 * e ^ 2 by ring]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos he 2) this
  have hdvd : g' ^ 2 ∣ n₀ := by
    have : g' ^ 2 ∣ n₀ * f' ^ 2 := ⟨r, by rw [← h']; ring⟩

    exact (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_right this
  obtain ⟨k, hk⟩ := hdvd
  have hg'0 : 0 < g' := Nat.pos_of_ne_zero (by rintro rfl; simp at hg'; omega)
  have hrk : r = k * f' ^ 2 := by
    have : r * g' ^ 2 = (k * f' ^ 2) * g' ^ 2 := by rw [h', hk]; ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg'0 2) this
  -- `−k ≡ 0, 1 mod 4`
  have hk4 : (-(k : ℤ)) % 4 = 0 ∨ (-(k : ℤ)) % 4 = 1 := by
    rcases Nat.even_or_odd g' with hge | hgo
    · -- `f'` is odd, so `f'² ≡ 1 mod 4` and `−r ≡ −k`
      have hfo : Odd f' := by
        rcases Nat.even_or_odd f' with hfe | hfo
        · exfalso
          have h2 := Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp hge) hcop
          exact absurd (Nat.coprime_two_left.mp h2) (Nat.not_odd_iff_even.mpr hfe)
        · exact hfo
      have hsq := Int.sq_emod_four_eq_one_of_odd ((Int.odd_natCast _).mpr hfo)
      have : (-(r : ℤ)) = -(k : ℤ) * (f' : ℤ) ^ 2 := by rw [hrk]; push_cast; ring
      rw [this, Int.mul_emod, hsq, mul_one, Int.emod_emod] at hr
      exact hr
    · have hsq := Int.sq_emod_four_eq_one_of_odd ((Int.odd_natCast _).mpr hgo)
      have h1 := hD.emod_four_eq_zero_or_one
      have : (-(n₀ : ℤ)) = (g' : ℤ) ^ 2 * -(k : ℤ) := by rw [hk]; push_cast; ring
      rw [this, Int.mul_emod, hsq, one_mul, Int.emod_emod] at h1
      exact h1
  have hone := hD.eq_one_of_eq_sq_mul (m := g') (e := -(k : ℤ))
    (by rw [hk]; push_cast; ring) hk4
  rw [hg', hone, one_mul]
  exact Dvd.intro_left _ hf'.symm

/-! ### The multiplicative function `(μχ) ⋆ id` -/

/-- `(μχ) ⋆ id`, whose value at `d` is `Π_{p ∣ d} p^{v−1}(p − χ(p))`. -/
noncomputable def phiAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  pmul μC (charAF χ) * powC 1

theorem isMultiplicative_phiAF {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (phiAF χ).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul (isMultiplicative_powC 1)

theorem phiAF_prime_pow {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    phiAF χ (p ^ (k + 1)) = (p : ℂ) ^ k * (p - χ p) := by
  have hb : bellSeries p (phiAF χ) = (1 - PowerSeries.C (χ p) * PowerSeries.X) * geomSeries (p : ℂ) := by
    rw [phiAF, bellSeries_mul hp, bellSeries_pmul_moebius_charAF χ hp, bellSeries_powC hp, Complex.cpow_one]
  have := congrArg (PowerSeries.coeff (k + 1)) hb
  rw [coeff_bellSeries] at this
  rw [this, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]
  simp only [geomSeries, PowerSeries.coeff_mk]
  ring

/-- `Σ_{d ∣ f} ((μχ) ⋆ id)(d) = ((μχ) ⋆ σ₁)(f)`. -/
theorem sum_divisors_phiAF {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℕ) :
    ∑ d ∈ f.divisors, phiAF χ d = cohenAF χ f := by
  rw [← coe_zeta_mul_apply, cohenAF, sigmaC, phiAF]
  congr 1
  ring

/-- The value of `(μχ) ⋆ id` as a product over the prime factors. -/
theorem phiAF_apply {N : ℕ} (χ : DirichletCharacter ℂ N) {d : ℕ} (hd : d ≠ 0) :
    phiAF χ d = ∏ p ∈ d.primeFactors, (p : ℂ) ^ (d.factorization p - 1) * (p - χ p) := by
  rw [(isMultiplicative_phiAF χ).multiplicative_factorization _ hd, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < d.factorization p :=
    hpp.factorization_pos_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ : ∃ k, d.factorization p = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  simp only [Nat.factorization_def d hpp] at hk
  rw [Nat.factorization_def d hpp, hk, phiAF_prime_pow χ hpp, Nat.add_sub_cancel]

/-! ### The theorem -/

variable {K : Type*} [Field K] [NumberField K]

/-- The character of `K` with complex values. -/
noncomputable abbrev chiK (hK : Module.finrank ℚ K = 2) : DirichletCharacter ℂ (NumberField.discr K).natAbs :=
  fundamentalDiscriminantCharCast ℂ (NumberField.discr K) (isFundamentalDiscr_discr hK)

/-- **One order**: `h(n₀d²) = h_K·((μχ) ⋆ id)(d)` when `w_K = 2`. -/
theorem card_prim_eq_phiAF (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    (hw : NumberField.Units.torsionOrder K = 2) {n₀ : ℕ} (hn₀ : NumberField.discr K = -n₀)
    (d : ℕ) [NeZero d] :
    ((primitiveReducedForms (n₀ * d ^ 2)).card : ℂ) =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) * phiAF (chiK hK) d := by
  rw [← card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (f := d) (n := n₀ * d ^ 2)
    (by rw [hn₀]; push_cast; ring)]
  have h := card_pic_intAddMulOrder_mul_index_eq hK d
  rw [unitIndex_eq_one hK hw, Nat.cast_one, mul_one] at h
  have hc := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at hc
  rw [hc, phiAF_apply _ (NeZero.ne d)]
  simp [chiK, fundamentalDiscriminantCharCast_apply]

/-- **`H(n₀f²) = h_K·((μχ) ⋆ σ₁)(f)`** for `K` of discriminant `−n₀`, `w_K = 2`, every `f ≥ 1`. -/
theorem hurwitz_eq_cohenAF (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    (hw : NumberField.Units.torsionOrder K = 2) {n₀ : ℕ} (hn₀ : NumberField.discr K = -n₀)
    (h4 : 4 < n₀) (f : ℕ) [NeZero f] :
    (hurwitzClassNumber (n₀ * f ^ 2) : ℂ) =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) * cohenAF (chiK hK) f := by
  have hD : Int.IsFundamentalDiscr (-(n₀ : ℤ)) := hn₀ ▸ isFundamentalDiscr_discr hK
  have hf0 : f ≠ 0 := NeZero.ne f
  have hN : n₀ * f ^ 2 ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ hf0)
  rw [hurwitzClassNumber_eq_sum_card_primitiveReducedForms hN]
  push_cast
  -- only the divisors of `f` contribute
  rw [← Finset.sum_subset (s₁ := f.divisors)]
  rotate_left
  · intro g hg
    have hgf : g ∣ f := Nat.dvd_of_mem_divisors hg
    have hsq : g ^ 2 ∣ n₀ * f ^ 2 := Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hgf 2) _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Dvd.intro _ (pow_two g).symm).trans hsq, hN⟩, hsq⟩
  · intro g hg hgf
    obtain ⟨hgN, hsq⟩ := Finset.mem_filter.mp hg
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hgN
    have hr0 : n₀ * f ^ 2 / g ^ 2 ≠ 0 := by
      intro h0
      rw [Nat.div_eq_zero_iff_lt (pow_pos hg0 2)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hsq) (not_le.mpr h0)
    have hcard : (primitiveReducedForms (n₀ * f ^ 2 / g ^ 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro F hF
      have h4' := neg_emod_four_of_mem_primitiveReducedForms hr0 hF
      have := dvd_of_sq_mul_eq hD hg0 (Nat.div_mul_cancel hsq) h4'
      exact hgf (Nat.mem_divisors.mpr ⟨this, hf0⟩)
    simp [hcard]
  -- reindex `g ↦ f/g`
  rw [← Nat.sum_div_divisors, ← sum_divisors_phiAF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  haveI : NeZero d := ⟨hd0⟩
  have hdf : d ∣ f := Nat.dvd_of_mem_divisors hd
  have hdiv : n₀ * f ^ 2 / (f / d) ^ 2 = n₀ * d ^ 2 := by
    obtain ⟨k, hk⟩ := hdf
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hf0 hk
    rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), mul_pow,
      show n₀ * (d ^ 2 * k ^ 2) = n₀ * d ^ 2 * k ^ 2 by ring,
      Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero hk0) 2)]
  simp only [hdiv]
  have hbig : 4 < n₀ * d ^ 2 :=
    lt_of_lt_of_le h4 (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hd0) 2))
  rw [if_neg (by omega), if_neg (by omega), card_prim_eq_phiAF hK hw hn₀ d]
  ring

/-! ### Every imaginary quadratic field: the unit index -/

/-- A fundamental discriminant `−n₀ < 0` has `n₀ ≥ 3`. -/
theorem three_le_of_isFundamentalDiscr {n₀ : ℕ} (hD : Int.IsFundamentalDiscr (-(n₀ : ℤ))) :
    3 ≤ n₀ := by
  have h0 := hD.ne_zero
  have h4 := hD.emod_four_eq_zero_or_one
  omega

/-- **The automorphism weights balance the unit index**: for the order of conductor `d`,
`w(n₀d²)·[O_K^× : O_d^×] = w_K`, where `w(3) = 6`, `w(4) = 4` and `w = 2` otherwise. -/
theorem weight_mul_index (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    {n₀ : ℕ} (hn₀ : NumberField.discr K = -n₀) (d : ℕ) [NeZero d] :
    (if n₀ * d ^ 2 = 3 then 6 else if n₀ * d ^ 2 = 4 then 4 else 2 : ℕ) *
      (Units.map ((intAddMulOrder K d).toRingOfIntegers.val :
        (intAddMulOrder K d).toRingOfIntegers →* NumberField.RingOfIntegers K)).range.index =
      NumberField.Units.torsionOrder K := by
  have h3 : 3 ≤ n₀ := three_le_of_isFundamentalDiscr (hn₀ ▸ isFundamentalDiscr_discr hK)
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hbig : 4 < n₀ * d ^ 2 := by nlinarith
    rw [if_neg (by omega), if_neg (by omega), mul_comm]
    exact index_range_unitsMap_intAddMulOrder_mul_two hK hd
  · have hd1 : d = 1 := by have := NeZero.ne d; omega
    subst hd1
    rw [index_range_unitsMap_intAddMulOrder hK,
      TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hK, hn₀]
    simp only [one_pow, mul_one, if_true]
    split_ifs <;> omega

/-- **One order, any imaginary quadratic field**: `2h(n₀d²)/w(n₀d²) = (2h_K/w_K)·((μχ) ⋆ id)(d)`. -/
theorem weighted_card_prim_eq_phiAF (hK : Module.finrank ℚ K = 2)
    [NumberField.IsTotallyComplex K] {n₀ : ℕ} (hn₀ : NumberField.discr K = -n₀) (d : ℕ)
    [NeZero d] :
    2 * ((primitiveReducedForms (n₀ * d ^ 2)).card : ℂ) /
        (if n₀ * d ^ 2 = 3 then 6 else if n₀ * d ^ 2 = 4 then 4 else 2 : ℂ) =
      2 * Nat.card (ClassGroup (NumberField.RingOfIntegers K)) /
        NumberField.Units.torsionOrder K * phiAF (chiK hK) d := by
  set idx := (Units.map ((intAddMulOrder K d).toRingOfIntegers.val :
    (intAddMulOrder K d).toRingOfIntegers →* NumberField.RingOfIntegers K)).range.index
  have hpic : (Nat.card (Pic (intAddMulOrder K d)) : ℂ) * idx =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) * phiAF (chiK hK) d := by
    have h := congrArg (Int.cast : ℤ → ℂ) (card_pic_intAddMulOrder_mul_index_eq hK d)
    push_cast at h
    rw [h, phiAF_apply _ (NeZero.ne d)]
    simp [chiK, fundamentalDiscriminantCharCast_apply]
  have hw := congrArg (Nat.cast : ℕ → ℂ) (weight_mul_index hK hn₀ d)
  push_cast at hw
  rw [← card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (f := d) (n := n₀ * d ^ 2)
    (by rw [hn₀]; push_cast; ring), ← hw]
  have hidx : (idx : ℂ) ≠ 0 := by
    intro h0
    have h := hw
    rw [h0, mul_zero] at h
    exact (Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero K)) h.symm
  have hwne : (if n₀ * d ^ 2 = 3 then 6 else if n₀ * d ^ 2 = 4 then 4 else 2 : ℂ) ≠ 0 := by
    split_ifs <;> norm_num
  calc _ = 2 * ((Nat.card (Pic (intAddMulOrder K d)) : ℂ) * idx) /
        ((if n₀ * d ^ 2 = 3 then 6 else if n₀ * d ^ 2 = 4 then 4 else 2 : ℂ) * idx) := by
          field_simp
    _ = _ := by rw [hpic]; ring

/-- **`H(n₀f²) = (2h_K/w_K)·((μχ) ⋆ σ₁)(f)` for every imaginary quadratic field `K` of
discriminant `−n₀` and every conductor `f ≥ 1`.** For `w_K = 2` this is `hurwitz_eq_cohenAF`; for
`ℚ(i)` it reads `H(4f²) = ½·Σ_{d ∣ f} φ_χ(d)`, and for `ℚ(√−3)` it reads `H(3f²) = ⅓·Σ_{d ∣ f} φ_χ(d)`. -/
theorem hurwitz_eq_cohenAF_of_imagQuadratic (hK : Module.finrank ℚ K = 2)
    [NumberField.IsTotallyComplex K] {n₀ : ℕ} (hn₀ : NumberField.discr K = -n₀) (f : ℕ)
    [NeZero f] :
    (hurwitzClassNumber (n₀ * f ^ 2) : ℂ) =
      2 * Nat.card (ClassGroup (NumberField.RingOfIntegers K)) /
        NumberField.Units.torsionOrder K * cohenAF (chiK hK) f := by
  have hD : Int.IsFundamentalDiscr (-(n₀ : ℤ)) := hn₀ ▸ isFundamentalDiscr_discr hK
  have h3 : 3 ≤ n₀ := three_le_of_isFundamentalDiscr hD
  have hf0 : f ≠ 0 := NeZero.ne f
  have hN : n₀ * f ^ 2 ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ hf0)
  rw [hurwitzClassNumber_eq_sum_card_primitiveReducedForms hN]
  push_cast
  rw [← Finset.sum_subset (s₁ := f.divisors)]
  rotate_left
  · intro g hg
    have hgf : g ∣ f := Nat.dvd_of_mem_divisors hg
    have hsq : g ^ 2 ∣ n₀ * f ^ 2 := Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hgf 2) _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Dvd.intro _ (pow_two g).symm).trans hsq, hN⟩, hsq⟩
  · intro g hg hgf
    obtain ⟨hgN, hsq⟩ := Finset.mem_filter.mp hg
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hgN
    have hr0 : n₀ * f ^ 2 / g ^ 2 ≠ 0 := by
      intro h0
      rw [Nat.div_eq_zero_iff_lt (pow_pos hg0 2)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hsq) (not_le.mpr h0)
    have hcard : (primitiveReducedForms (n₀ * f ^ 2 / g ^ 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro F hF
      have h4' := neg_emod_four_of_mem_primitiveReducedForms hr0 hF
      have := dvd_of_sq_mul_eq hD hg0 (Nat.div_mul_cancel hsq) h4'
      exact hgf (Nat.mem_divisors.mpr ⟨this, hf0⟩)
    simp [hcard]
  rw [← Nat.sum_div_divisors, ← sum_divisors_phiAF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have : NeZero d := ⟨hd0⟩
  have hdf : d ∣ f := Nat.dvd_of_mem_divisors hd
  have hdiv : n₀ * f ^ 2 / (f / d) ^ 2 = n₀ * d ^ 2 := by
    obtain ⟨k, hk⟩ := hdf
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hf0 hk
    rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), mul_pow,
      show n₀ * (d ^ 2 * k ^ 2) = n₀ * d ^ 2 * k ^ 2 by ring,
      Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero hk0) 2)]
  simp only [hdiv]
  rw [← weighted_card_prim_eq_phiAF hK hn₀ d]
  congr 1
  split_ifs <;> norm_num

end TauTrack.Hub
