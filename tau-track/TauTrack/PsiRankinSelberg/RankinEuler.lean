module

public import TauTrack.PsiRankinSelberg.RankinL

/-!
# The Euler product of `L(f₁ ⊗ f₂, t)`

S69 stage 5(d), second layer (`docs/S69-RANKIN-SELBERG-P.md`).

`L_RS(t) = Σ rsCoeff(n) n^{−t}` (`RankinL`) has the Euler product

  `L_RS(t) = ∏_{p ≥ 5} S_p(p^{−t})^{−1}`,   `Re t > 7/2`   (`hasProd_rsLocal`),

where `S_p(T) = 1 − e₁T + e₂T² − e₃T³ + e₄T⁴ = ∏_{i,j}(1 − αᵢβⱼT)` is the Satake polynomial of
`f₁ ⊗ f₂` at `p` (`satake_product`), built from `aₚ`, `χ₁₂(p)p`, `bₚ`, `χ₋₃(p)p²`. The factors at
`2` and `3` are `1`.

* `aₙ b̄ₙ = aₙ bₙ` with `aₙ = coeffA n`, `bₙ = coeffB n` for every `n` (`abCoeff_eq`): `b` is real,
  `aₙ = 0` unless `n ≡ 1, 5 (12)`, and `bₙ` is the Hecke theta coefficient for `n` prime to 6;
  hence `aₙ b̄ₙ` is multiplicative (`abCoeff_mul`) and vanishes at `2^e`, `3^e`, `e ≥ 1`.
* Mathlib's Euler products for `L(η, 2t − 3)` and for the multiplicative `aₙ b̄ₙ n^{−t}`.
* The formal identity `S_p(T) · Σ aₚₑbₚₑ Tᵉ = 1 − χ₋₄(p)p³T²` (`rankin_local_P`, stage 1(a)) is
  evaluated at `T = p^{−t}` (`hasSum_coeff_mul_mk`, `satakeP_mul_tsum`): Cauchy products with a
  polynomial are finite shifts.
* The factor `(1 − η(p)p^{3−2t})^{−1}` of `L(η, 2t − 3)` cancels the right side.
-/

@[expose] public section

open Complex Finset
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm LSeries
open scoped Real ComplexConjugate MatrixGroups ModularForm LSeries.notation

namespace TauTrack.PsiRankinSelberg.RankinEuler

open TauTrack TauTrack.PsiRankinSelberg ShimuraInputs F1Form F1Shifts Eta26Form ThetaCoeffs RankinL

/-! ### The coefficients `aₙ b̄ₙ` -/

theorem coeff_f1Form_eq_zero {n : ℕ} (h1 : n % 12 ≠ 1) (h5 : n % 12 ≠ 5) :
    (qExpansion 1 f1Form).coeff n = 0 := by
  rw [f1Form_eq, cf_add, cf_smul, coeff_f1G, coeff_f1H, coeff_cSer_zero_eq_zero h1,
    coeff_cSer_one_eq_zero h5]
  simp

theorem coeffA_eq_zero {n : ℕ} (h1 : n % 12 ≠ 1) (h5 : n % 12 ≠ 5) :
    coeffA w24 w24_rel (n : ℤ) = 0 := by
  rw [← qExpansion_f1Form_coeff, coeff_f1Form_eq_zero h1 h5]

/-- **`aₙ b̄ₙ = aₙ bₙ`** with the Hecke theta coefficients, for every `n`. -/
theorem abCoeff_eq (n : ℕ) :
    abCoeff n = coeffA w24 w24_rel (n : ℤ) * coeffB w24 w24_rel (n : ℤ) := by
  have hc : conj ((qExpansion 1 eta26Form).coeff n) = (qExpansion 1 eta26Form).coeff n := by
    rw [qExpansion_eta26Form_coeff, map_intCast]
  rw [abCoeff, hc, qExpansion_f1Form_coeff]
  by_cases h : n % 2 = 1 ∧ n % 3 ≠ 0
  · rw [qExpansion_eta26Form_eq_coeffB n h.1 h.2]
  · rw [coeffA_eq_zero (by omega) (by omega), zero_mul, zero_mul]

theorem abCoeff_one : abCoeff 1 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hA := coeffA_prime_pow w24 w24_rel 5 le_rfl 0
  have hB := coeffB_prime_pow w24 w24_rel 5 le_rfl 0
  simp only [pow_zero] at hA hB
  rw [abCoeff_eq, Nat.cast_one, hA, hB]
  simp [heckeSeq]

/-- **`aₙ b̄ₙ` is multiplicative.** -/
theorem abCoeff_mul {m n : ℕ} (h : Nat.Coprime m n) : abCoeff (m * n) = abCoeff m * abCoeff n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [abCoeff_zero]
  have hc : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  rw [abCoeff_eq, abCoeff_eq, abCoeff_eq, Nat.cast_mul,
    coeffA_mul w24 w24_rel (by exact_mod_cast hm) hc, coeffB_mul w24 w24_rel (by exact_mod_cast hm) hc]
  ring

theorem abCoeff_pow_small {p e : ℕ} (hp : p = 2 ∨ p = 3) (he : 1 ≤ e) : abCoeff (p ^ e) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p ^ e = n := ⟨_, rfl⟩
  have hd : p ∣ n := hn ▸ dvd_pow_self p (by omega)
  rw [hn, abCoeff]
  rcases hp with rfl | rfl <;> rw [coeff_f1Form_eq_zero (by omega) (by omega), zero_mul]

/-! ### `η` at primes -/

theorem eta_prime_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (etaShimura (p : ZMod 144) : ℂ) = chiM4 p := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact etaShimura_natCast h2 h3

theorem eta_small {p : ℕ} (hp : p = 2 ∨ p = 3) : (etaShimura (p : ZMod 144) : ℂ) = 0 :=
  etaShimura_natCast_eq_zero (by rcases hp with rfl | rfl <;> decide)

/-! ### Evaluating a polynomial times a power series -/

/-- `Σ coeffₙ((Σⱼ aⱼXʲ) · Σ cₖXᵏ) xⁿ = (Σⱼ aⱼxʲ) Σ cₖxᵏ` when `Σ cₖxᵏ` converges. -/
theorem hasSum_coeff_mul_mk (a : ℕ → ℂ) (J : ℕ) (c : ℕ → ℂ) (x : ℂ)
    (hS : Summable fun k ↦ c k * x ^ k) :
    HasSum (fun n ↦ PowerSeries.coeff n ((∑ j ∈ range J, PowerSeries.C (a j) * PowerSeries.X ^ j) *
        PowerSeries.mk c) * x ^ n)
      ((∑ j ∈ range J, a j * x ^ j) * ∑' k, c k * x ^ k) := by
  have hshift : ∀ j, HasSum (fun n ↦ (if j ≤ n then c (n - j) else 0) * x ^ n)
      (x ^ j * ∑' k, c k * x ^ k) := by
    intro j
    have h := hS.hasSum.mul_left (x ^ j)
    have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ k + j),
        (fun n ↦ (if j ≤ n then c (n - j) else 0) * x ^ n) n = 0 := by
      intro n hn
      have : n < j := by
        by_contra h'
        exact hn ⟨n - j, Nat.sub_add_cancel (by omega)⟩
      simp [show ¬ j ≤ n by omega]
    refine ((add_left_injective j).hasSum_iff hsupp).mp ?_
    convert h using 1
    funext k
    simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
      Nat.add_sub_cancel, pow_add]
    ring
  have hsum := hasSum_sum (s := range J) fun j _ ↦ (hshift j).mul_left (a j)
  convert hsum using 1
  · funext n
    simp only [Finset.sum_mul, map_sum, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

theorem hasSum_one_sub_C_mul_X_sq (k x : ℂ) :
    HasSum (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 : PowerSeries ℂ) *
      x ^ n) (1 - k * x ^ 2) := by
  have h : ∀ n ∉ range 3, PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 :
      PowerSeries ℂ) * x ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [PowerSeries.coeff_one, show n ≠ 0 by omega,
      show n ≠ 2 by omega]
  have h2 : HasSum (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 :
      PowerSeries ℂ) * x ^ n) (∑ n ∈ range 3, PowerSeries.coeff n (1 - PowerSeries.C k *
        PowerSeries.X ^ 2 : PowerSeries ℂ) * x ^ n) :=
    hasSum_sum_of_ne_finset_zero h
  have e : ∑ n ∈ range 3, PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 :
      PowerSeries ℂ) * x ^ n = 1 - k * x ^ 2 := by
    simp [Finset.sum_range_succ, PowerSeries.coeff_one]
    ring
  rwa [e] at h2

/-! ### The Satake polynomial -/

/-- `cₖ = a_{pᵏ} b_{pᵏ}`. -/
noncomputable def cAB (p k : ℕ) : ℂ :=
  coeffA w24 w24_rel ((p : ℤ) ^ k) * coeffB w24 w24_rel ((p : ℤ) ^ k)

/-- **The Satake polynomial** `S_p(x) = 1 − e₁x + e₂x² − e₃x³ + e₄x⁴ = ∏ᵢⱼ(1 − αᵢβⱼx)`. -/
noncomputable def satakeP (p : ℕ) (x : ℂ) : ℂ :=
  1 - e₁ (coeffA w24 w24_rel p) (coeffB w24 w24_rel p) * x +
    e₂ (coeffA w24 w24_rel p) ((chi12 p : ℂ) * p) (coeffB w24 w24_rel p) ((chiM3 p : ℂ) * p ^ 2) *
      x ^ 2 -
    e₃ (coeffA w24 w24_rel p) ((chi12 p : ℂ) * p) (coeffB w24 w24_rel p) ((chiM3 p : ℂ) * p ^ 2) *
      x ^ 3 +
    e₄ ((chi12 p : ℂ) * p) ((chiM3 p : ℂ) * p ^ 2) * x ^ 4

/-- **The local identity at a point**: `S_p(x) · Σ a_{pᵏ}b_{pᵏ}xᵏ = 1 − χ₋₄(p)p³x²`. -/
theorem satakeP_mul_tsum (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (x : ℂ)
    (hS : Summable fun k ↦ cAB p k * x ^ k) :
    satakeP p x * ∑' k, cAB p k * x ^ k = 1 - (chiM4 p : ℂ) * p ^ 3 * x ^ 2 := by
  have hP := rankin_local_P w24 w24_rel p h5
  simp only at hP
  set s := coeffA w24 w24_rel p
  set P := (chi12 p : ℂ) * p
  set σ := coeffB w24 w24_rel p
  set Q := (chiM3 p : ℂ) * p ^ 2
  set a : ℕ → ℂ := fun j ↦ if j = 0 then 1 else if j = 1 then -e₁ s σ else if j = 2 then e₂ s P σ Q
    else if j = 3 then -e₃ s P σ Q else e₄ P Q with ha
  have hpoly : (1 - PowerSeries.C (e₁ s σ) * PowerSeries.X + PowerSeries.C (e₂ s P σ Q) *
      PowerSeries.X ^ 2 - PowerSeries.C (e₃ s P σ Q) * PowerSeries.X ^ 3 +
      PowerSeries.C (e₄ P Q) * PowerSeries.X ^ 4 : PowerSeries ℂ) =
      ∑ j ∈ range 5, PowerSeries.C (a j) * PowerSeries.X ^ j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha]
    norm_num
    ring
  have hval : satakeP p x = ∑ j ∈ range 5, a j * x ^ j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha, satakeP]
    norm_num
    ring
  have h1 := hasSum_coeff_mul_mk a 5 (cAB p) x hS
  rw [← hpoly] at h1
  have hmk : PowerSeries.mk (cAB p) =
      PowerSeries.mk (fun k ↦ coeffA w24 w24_rel ((p : ℤ) ^ k) * coeffB w24 w24_rel ((p : ℤ) ^ k)) :=
    rfl
  rw [hmk, hP] at h1
  rw [hval]
  exact h1.unique (hasSum_one_sub_C_mul_X_sq _ x)

/-! ### The Euler product -/

/-- The local factor of `L_RS` at `p`: `S_p(p^{−t})^{−1}` for `p ≥ 5`, and `1` at `2`, `3`. -/
noncomputable def rsLocal (p : ℕ) (t : ℂ) : ℂ :=
  if p < 5 then 1 else (satakeP p ((p : ℂ) ^ (-t)))⁻¹

theorem term_abCoeff_mul {t : ℂ} {m n : ℕ} (h : Nat.Coprime m n) :
    term abCoeff t (m * n) = term abCoeff t m * term abCoeff t n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [term]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  rw [term_of_ne_zero (mul_ne_zero hm hn), term_of_ne_zero hm, term_of_ne_zero hn, abCoeff_mul h,
    Nat.cast_mul, natCast_mul_cpow, div_mul_div_comm]

theorem term_abCoeff_pow (t : ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    term abCoeff t (p ^ e) = abCoeff (p ^ e) * ((p : ℂ) ^ (-t)) ^ e := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [term_of_ne_zero (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, ← natCast_cpow_natCast_mul,
    ← cpow_mul_nat, div_eq_mul_inv, ← cpow_neg]
  congr 2
  ring

/-- **The Euler product of `L(f₁ ⊗ f₂, t)`**: for `Re t > 7/2`,
`L_RS(t) = ∏_p rsLocal p t`, with `rsLocal p t = S_p(p^{−t})^{−1}` for `p ≥ 5` and `1` at `2`, `3`. -/
theorem hasProd_rsLocal {t : ℂ} (ht : 7 / 2 < t.re) :
    HasProd (fun p : Nat.Primes ↦ rsLocal p t) (LSeries rsCoeff t) := by
  set s := t - 1 with hs_def
  have hs : 5 / 2 < s.re := by simp [hs_def]; linarith
  have hts : t = s + 1 := by ring
  have hL := LSeries_rsCoeff hs
  rw [← hts] at hL
  have hη := DirichletCharacter.LSeries_eulerProduct_hasProd etaShimura (s := 2 * s - 1)
    (by simp; linarith)
  have hsum := summable_norm_term_abCoeff hs
  rw [← hts] at hsum
  have hab := EulerProduct.eulerProduct_hasProd (f := term abCoeff t)
    (by rw [term_of_ne_zero one_ne_zero, abCoeff_one, Nat.cast_one, one_cpow, div_one])
    (fun h ↦ term_abCoeff_mul h) hsum (by simp [term])
  have hval : LSeries abCoeff t = ∑' n, term abCoeff t n := rfl
  rw [hL, hval]
  convert hη.mul hab using 1
  funext q
  obtain ⟨p, hp⟩ := q
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [rsLocal]
  split_ifs with h5
  · -- `p = 2, 3`
    have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp (by norm_num)
    rw [eta_small hp23, zero_mul, sub_zero, inv_one, one_mul,
      tsum_eq_single 0 fun e he ↦ by
        rw [term_abCoeff_pow t hp, abCoeff_pow_small hp23 (Nat.one_le_iff_ne_zero.mpr he), zero_mul]]
    rw [pow_zero, term_of_ne_zero one_ne_zero, abCoeff_one, Nat.cast_one, one_cpow, div_one]
  · -- `p ≥ 5`
    rw [not_lt] at h5
    have : Fact p.Prime := ⟨hp⟩
    set x := (p : ℂ) ^ (-t) with hx
    have hterm : ∀ e, term abCoeff t (p ^ e) = cAB p e * x ^ e := by
      intro e
      rw [term_abCoeff_pow t hp, abCoeff_eq, cAB]
      push_cast
      rfl
    have hS : Summable fun k ↦ cAB p k * x ^ k := by
      have hinj : Function.Injective fun e : ℕ ↦ p ^ e := Nat.pow_right_injective hp.two_le
      refine ((hsum.comp_injective hinj).of_norm).congr fun e ↦ ?_
      simp only [hterm]
    have hloc := satakeP_mul_tsum p h5 x hS
    rw [tsum_congr hterm, eta_prime_ge_five hp h5]
    have hk : (p : ℂ) ^ (-(2 * s - 1)) = (p : ℂ) ^ 3 * x ^ 2 := by
      rw [hx, ← cpow_mul_nat, ← cpow_natCast, ← cpow_add _ _ hp0, hts]
      congr 1
      push_cast
      ring
    rw [hk]
    set k : ℂ := (chiM4 p : ℂ) * p ^ 3 * x ^ 2 with hk_def
    have hkn : ‖k‖ < 1 := by
      have hc : ‖(chiM4 p : ℂ)‖ ≤ 1 := by
        simp only [chiM4]
        have : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
        interval_cases (p % 4) <;> simp
      have hxn : ‖x‖ = (p : ℝ) ^ (-t.re) := by
        rw [hx, norm_natCast_cpow_of_pos hp.pos, neg_re]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hpow : (p : ℝ) ^ 3 * ((p : ℝ) ^ (-t.re)) ^ 2 < 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity)]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by push_cast; linarith)
      calc ‖k‖ = ‖(chiM4 p : ℂ)‖ * ((p : ℝ) ^ 3 * ‖x‖ ^ 2) := by
            rw [hk_def, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]; ring
        _ ≤ 1 * ((p : ℝ) ^ 3 * ‖x‖ ^ 2) := by gcongr
        _ < 1 := by rw [one_mul, hxn]; exact hpow
    have hk1 : 1 - k ≠ 0 := by
      intro h
      have : k = 1 := by linear_combination -h
      rw [this, norm_one] at hkn
      exact lt_irrefl _ hkn
    have hsat : satakeP p x ≠ 0 := by
      intro h
      rw [h, zero_mul] at hloc
      exact hk1 hloc.symm
    have hB : ∑' k, cAB p k * x ^ k = (1 - k) / satakeP p x := by
      rw [eq_div_iff hsat, mul_comm]
      exact hloc
    have hk1' : 1 - (chiM4 p : ℂ) * ((p : ℂ) ^ 3 * x ^ 2) = 1 - k := by rw [hk_def]; ring
    rw [hB, hk1']
    field_simp

/-- **The Euler product, `tprod` form.** -/
theorem LSeries_rsCoeff_eq_tprod {t : ℂ} (ht : 7 / 2 < t.re) :
    LSeries rsCoeff t = ∏' p : Nat.Primes, rsLocal p t :=
  (hasProd_rsLocal ht).tprod_eq.symm

end TauTrack.PsiRankinSelberg.RankinEuler
