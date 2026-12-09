module

public import TauTrack.ElevenFive.Congruence
public import TauTrack.LevelEleven.Dimension
public import TauTrack.RankinSelberg.SymSquare11

/-!
# `11.4.a.a ≡ E₄` modulo the prime `(61, √3 − 8)`

Level 11 (`docs/LATTICE-WALKS.md` §1). On `Γ₀(11)` take `g = η(z)²η(11z)²`
(`eta11Form`, weight 2), `E₂* = E₂(z) − 11E₂(11z) = −10 − 24∑σ*(n)qⁿ` (TauCeti's
`correctedE2 11`), and `E₄(z)`, `E₄(11z)` (Mathlib's `E₄`, restricted and level-raised).

* `weight4_identity`: **`61·E₂*² = 50·E₄(z) + 6050·E₄(11z) + 8064·g² − 1728·g·E₂*`** in
  `M₄(Γ₀(11))`, by Sturm's bound (`4·12/12 = 4`: compare `q⁰, …, q⁴`).
* `hCoeff`, `ten_dvd`: `h = (6g² − gE₂*)/10 = q + q² − q³ − 4q⁴ + …` has integer coefficients. The
  step modulo 5 is the weight-2 Eisenstein congruence `a_n(g) ≡ σ*(n) (mod 5)` of 11a
  (`newform11_modEq_sigmaStar`).
* `newform_coeff`: the form `f = h + √3·g²` has `a₁ = 1`, `a₂ = 1 + √3`, `a₃ = −1 − 4√3`,
  `a₄ = −4 + 2√3`: LMFDB's 11.4.a.a at one embedding of `ℚ(√3)`.
* `congruence61`: **`h(n) + 8·G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)`** for every `n ≥ 1`, where
  `a_n(f) = h(n) + √3·G₂(n)`. Since `8² = 64 ≡ 3`, this is `a_n(f) ≡ σ₃(n) − σ₃(n/11)` modulo the
  prime `(61, √3 − 8)` of `ℤ[√3]`. At `n = 11` it reads `a₁₁(f) ≡ 11³ ≡ −11`.

The prime `61 = (11⁴ − 1)/240` is the case `(p, k) = (11, 4)` of Dummigan–Fretwell, JNT 143 (2014),
Theorem 1.1; at weight 2 the same expression `(11² − 1)/24 = 5` is Mazur's prime for 11a.
-/

@[expose] public section

open UpperHalfPlane ModularForm TauCeti.EisensteinSeries
open scoped MatrixGroups ArithmeticFunction.sigma

set_option linter.unusedSimpArgs false

namespace TauTrack.EisensteinCongruences.ElevenFour

open TauTrack TauTrack.ElevenFive

/-! ## The forms -/

/-- `g = η(z)²η(11z)²` in `M₂(Γ₀(11))`. -/
noncomputable abbrev gF : ModularForm Γ₁₁ 2 := CuspForm.toModularFormₗ eta11Form

/-- `E₂* = E₂(z) − 11E₂(11z)` in `M₂(Γ₀(11))`. -/
noncomputable abbrev eF : ModularForm Γ₁₁ 2 := correctedE2 11

/-- `g²`. -/
noncomputable def gg : ModularForm Γ₁₁ 4 := gF.mul gF

/-- `g·E₂*`. -/
noncomputable def ge : ModularForm Γ₁₁ 4 := gF.mul eF

/-- `E₂*²`. -/
noncomputable def ee : ModularForm Γ₁₁ 4 := eF.mul eF

/-- `E₄(z)` on `Γ₀(11)`. -/
noncomputable def e4 : ModularForm Γ₁₁ 4 :=
  _root_.ModularForm.restrict (Subgroup.map_le_range _ _) E₄

/-- `E₄(11z)` on `Γ₀(11)`. -/
noncomputable def e4b : ModularForm Γ₁₁ 4 := TauCeti.ModularForm.levelRaise 11 Γ₁₁_le E₄

/-! ## Integer coefficients -/

/-- The coefficients of `E₂*`. -/
def eI (n : ℕ) : ℤ := if n = 0 then -10 else -24 * sigmaStar n

/-- Cauchy product of two coefficient sequences. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

/-- The coefficients of `g²`. -/
noncomputable def G2 : ℕ → ℤ := conv newform11 newform11

/-- The coefficients of `g·E₂*`. -/
noncomputable def GE : ℕ → ℤ := conv newform11 eI

/-- The coefficients of `E₂*²`. -/
noncomputable def EE : ℕ → ℤ := conv eI eI

/-- `σ₃(n/11)` when `11 ∣ n`, else `0`. -/
def s3b (n : ℕ) : ℤ := if 11 ∣ n then (σ 3 (n / 11) : ℤ) else 0

theorem coeff_gF (n : ℕ) : (qExpansion 1 gF).coeff n = (newform11 n : ℂ) := newform11_spec n

theorem coeff_eF (n : ℕ) : (qExpansion 1 eF).coeff n = (eI n : ℂ) := by
  by_cases hn : n = 0
  · subst hn
    rw [coeff_zero_correctedE2]
    norm_num [eI]
  · rw [coeff_correctedE2 hn]
    simp [eI, hn]

theorem coeff_mul11 (f g : ModularForm Γ₁₁ 2) (n : ℕ) :
    (qExpansion 1 (f.mul g)).coeff n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (qExpansion 1 f).coeff p.1 * (qExpansion 1 g).coeff p.2 := by
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Γ₁₁, PowerSeries.coeff_mul]

theorem coeff_conv {f g : ModularForm Γ₁₁ 2} {a b : ℕ → ℤ}
    (hf : ∀ n, (qExpansion 1 f).coeff n = (a n : ℂ)) (hg : ∀ n, (qExpansion 1 g).coeff n = (b n : ℂ))
    (n : ℕ) : (qExpansion 1 (f.mul g)).coeff n = (conv a b n : ℂ) := by
  rw [coeff_mul11, conv]
  push_cast
  simp only [hf, hg]

theorem coeff_gg (n : ℕ) : (qExpansion 1 gg).coeff n = (G2 n : ℂ) :=
  coeff_conv coeff_gF coeff_gF n

theorem coeff_ge (n : ℕ) : (qExpansion 1 ge).coeff n = (GE n : ℂ) :=
  coeff_conv coeff_gF coeff_eF n

theorem coeff_ee (n : ℕ) : (qExpansion 1 ee).coeff n = (EE n : ℂ) :=
  coeff_conv coeff_eF coeff_eF n

theorem coeff_E₄ (m : ℕ) :
    (qExpansion 1 E₄).coeff m = if m = 0 then 1 else 240 * ((σ 3 m : ℕ) : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩ m]
  split_ifs
  · rfl
  · norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem coeff_e4 (m : ℕ) :
    (qExpansion 1 e4).coeff m = if m = 0 then 1 else 240 * ((σ 3 m : ℕ) : ℂ) := by
  rw [e4, _root_.ModularForm.coe_restrict, coeff_E₄]

theorem coeff_e4b (m : ℕ) :
    (qExpansion 1 e4b).coeff m =
      if 11 ∣ m then (if m / 11 = 0 then 1 else 240 * ((σ 3 (m / 11) : ℕ) : ℂ)) else 0 := by
  rw [e4b, TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL, coeff_E₄]


/-! ## Small coefficients -/

open PowerSeries TauTrack.RankinSelberg in
/-- The coefficients of `∏(1 − qⁿ)` up to `q¹⁰`: `1 − q − q² + q⁵ + q⁷`. -/
theorem pent_vals :
    (pentagonalSeries ℤ).coeff 0 = 1 ∧ (pentagonalSeries ℤ).coeff 1 = -1 ∧
    (pentagonalSeries ℤ).coeff 2 = -1 ∧ (pentagonalSeries ℤ).coeff 3 = 0 ∧
    (pentagonalSeries ℤ).coeff 4 = 0 ∧ (pentagonalSeries ℤ).coeff 5 = 1 ∧
    (pentagonalSeries ℤ).coeff 6 = 0 ∧ (pentagonalSeries ℤ).coeff 7 = 1 ∧
    (pentagonalSeries ℤ).coeff 8 = 0 ∧ (pentagonalSeries ℤ).coeff 9 = 0 ∧
    (pentagonalSeries ℤ).coeff 10 = 0 := by
  refine ⟨pentagonalSeries_coeff_zero, pentagonalSeries_coeff_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [pentagonalSeries_coeff_val (-1) (by simp [pentagonal_def])]
    simp
  · exact pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [pentagonalSeries_coeff_val 2 (by simp [pentagonal_def]), Int.negOnePow_even 2 (by decide)]
    rfl
  · exact pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [pentagonalSeries_coeff_val (-2) (by simp [pentagonal_def]),
      Int.negOnePow_even (-2) (by decide)]
    rfl
  · exact pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

open PowerSeries in
/-- `a₃, …, a₁₀` of `g = q − 2q² − q³ + 2q⁴ + q⁵ + 2q⁶ − 2q⁷ − 2q⁹ − 2q¹⁰ + ⋯`. -/
theorem newform11_vals :
    newform11 3 = -1 ∧ newform11 4 = 2 ∧ newform11 5 = 1 ∧ newform11 6 = 2 ∧ newform11 7 = -2 ∧ newform11 8 = 0 ∧ newform11 9 = -2 ∧ newform11 10 = -2 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pent_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [newform11, eta11Series]
    nth_rw 1 [show (3 : ℕ) = 2 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (4 : ℕ) = 3 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (5 : ℕ) = 4 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (6 : ℕ) = 5 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (7 : ℕ) = 6 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (8 : ℕ) = 7 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (9 : ℕ) = 8 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
  · rw [newform11, eta11Series]
    nth_rw 1 [show (10 : ℕ) = 9 + 1 from rfl]
    rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]

/-! ## The weight-4 identity -/

/-- The coefficient functional `F ↦ a_n(F)` on `M₄(Γ₀(11))`. -/
noncomputable def c4 (n : ℕ) : ModularForm Γ₁₁ 4 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (qExpansionAt 1)

theorem c4_apply (n : ℕ) (f : ModularForm Γ₁₁ 4) : c4 n f = (qExpansion 1 f).coeff n := by
  rw [c4, LinearMap.comp_apply, qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]


theorem sigmaStar_vals : sigmaStar 1 = 1 ∧ sigmaStar 2 = 3 ∧ sigmaStar 3 = 4 ∧ sigmaStar 4 = 7 ∧
    sigmaStar 5 = 6 ∧ sigmaStar 6 = 12 ∧ sigmaStar 7 = 8 ∧ sigmaStar 8 = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem sigma3_vals : σ 3 1 = 1 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 ∧ σ 3 4 = 73 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **The weight-4 identity** `61·E₂*² = 50·E₄(z) + 6050·E₄(11z) + 8064·g² − 1728·g·E₂*`, by Sturm's
bound for `M₄(Γ₀(11))`. -/
theorem weight4_identity :
    (61 : ℂ) • ee = (50 : ℂ) • e4 + (6050 : ℂ) • e4b + (8064 : ℂ) • gg - (1728 : ℂ) • ge := by
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi4 : i ≤ 4 := by simpa using hi
  rw [hw, ← c4_apply, ← c4_apply]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, c4_apply, coeff_gg, coeff_ge, coeff_ee,
    coeff_e4, coeff_e4b]
  obtain ⟨n3, n4, -⟩ := newform11_vals
  obtain ⟨s1, s2, s3, s4, -⟩ := sigmaStar_vals
  obtain ⟨t1, t2, t3, t4⟩ := sigma3_vals
  interval_cases i <;>
    simp [G2, GE, EE, conv, eI, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, newform11_zero, newform11_one, newform11_two, n3, n4, s1, s2, s3, s4,
      t1, t2, t3, t4] <;> norm_num


/-! ## The integer identity and the integral basis -/

/-- Step 2: for `n ≥ 1`, `61·EE(n) = 12000σ₃(n) + 1452000σ₃(n/11) + 8064G₂(n) − 1728GE(n)`. -/
theorem coeff_identity {n : ℕ} (hn : n ≠ 0) :
    61 * EE n = 12000 * (σ 3 n : ℤ) + 1452000 * s3b n + 8064 * G2 n - 1728 * GE n := by
  have h := congrArg (c4 n) weight4_identity
  simp only [map_add, map_sub, map_smul, smul_eq_mul, c4_apply, coeff_gg, coeff_ge, coeff_ee,
    coeff_e4, coeff_e4b, hn, ite_false] at h
  have key : ((61 * EE n : ℤ) : ℂ) =
      ((12000 * (σ 3 n : ℤ) + 1452000 * s3b n + 8064 * G2 n - 1728 * GE n : ℤ) : ℂ) := by
    rw [s3b]
    split_ifs at h ⊢ with h11 h0
    · exact absurd (Nat.eq_zero_of_dvd_of_div_eq_zero h11 h0) hn
    · push_cast
      linear_combination h
    · push_cast
      linear_combination h
  exact_mod_cast key

/-- `10 ∣ 6a_j(g) − a_j(E₂*)` for every `j`: at `j = 0` it is `10`; for `j ≥ 1` it is
`6a_j(g) + 24σ*(j)`, even, and `≡ a_j(g) − σ*(j) ≡ 0 (mod 5)` by the congruence of 11a. -/
theorem ten_dvd_term (j : ℕ) : (10 : ℤ) ∣ 6 * newform11 j - eI j := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    simp [eI, newform11_zero]
  · have h5 := (newform11_modEq_sigmaStar h0.ne').dvd
    have he : eI j = -24 * sigmaStar j := by simp [eI, h0.ne']
    rw [he]
    omega

/-- `10 ∣ 6G₂(n) − GE(n)`. -/
theorem ten_dvd (n : ℕ) : (10 : ℤ) ∣ 6 * G2 n - GE n := by
  have e : 6 * G2 n - GE n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      newform11 p.1 * (6 * newform11 p.2 - eI p.2) := by
    simp only [G2, GE, conv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [e]
  exact Finset.dvd_sum fun p _ ↦ Dvd.dvd.mul_left (ten_dvd_term p.2) _

/-- The coefficients of `h = (6g² − gE₂*)/10`. -/
noncomputable def hI (n : ℕ) : ℤ := (6 * G2 n - GE n) / 10

theorem hI_spec (n : ℕ) : 10 * hI n = 6 * G2 n - GE n := Int.mul_ediv_cancel' (ten_dvd n)

/-! ## The newform and the congruence -/

/-- `f = h + √3·g² = ((6/10) + √3)·g² − (1/10)·g·E₂*`: LMFDB 11.4.a.a at the embedding
`β ↦ √3`. -/
noncomputable def fPlus : ModularForm Γ₁₁ 4 :=
  ((6 / 10 : ℂ) + (Real.sqrt 3 : ℂ)) • gg - (1 / 10 : ℂ) • ge

/-- `a_n(f) = h(n) + √3·G₂(n)`. -/
theorem coeff_fPlus (n : ℕ) :
    (qExpansion 1 fPlus).coeff n = (hI n : ℂ) + (Real.sqrt 3 : ℂ) * (G2 n : ℂ) := by
  rw [← c4_apply, fPlus]
  simp only [map_sub, map_smul, smul_eq_mul, c4_apply, coeff_gg, coeff_ge]
  have h := hI_spec n
  have hc : (10 : ℂ) * (hI n : ℂ) = 6 * (G2 n : ℂ) - (GE n : ℂ) := by exact_mod_cast h
  linear_combination (-1 / 10 : ℂ) * hc

/-- **The congruence**: `h(n) + 8G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)` for `n ≥ 1`. With
`a_n(f) = h(n) + √3·G₂(n)` and `8² ≡ 3 (mod 61)`, this is `a_n(f) ≡ σ₃(n) − σ₃(n/11)` modulo the
prime `(61, √3 − 8)` of `ℤ[√3]`: `11.4.a.a` is congruent to `(E₄(z) − E₄(11z))/240`. -/
theorem congruence61 {n : ℕ} (hn : n ≠ 0) :
    hI n + 8 * G2 n ≡ (σ 3 n : ℤ) - s3b n [ZMOD 61] := by
  have h1 := coeff_identity hn
  have h2 := hI_spec n
  rw [Int.modEq_iff_dvd]
  omega


theorem sigmaStar_vals' : sigmaStar 9 = 13 ∧ sigmaStar 10 = 18 ∧ sigmaStar 11 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **The first coefficients of `f`**: `q + (1 + √3)q² + (−1 − 4√3)q³ + (−4 + 2√3)q⁴ + ⋯`, as in
LMFDB 11.4.a.a (`β = √3`), and `a₁₁(f) = −11`. -/
theorem fPlus_low :
    (hI 1 = 1 ∧ G2 1 = 0) ∧ (hI 2 = 1 ∧ G2 2 = 1) ∧ (hI 3 = -1 ∧ G2 3 = -4) ∧
      (hI 4 = -4 ∧ G2 4 = 2) ∧ (hI 11 = -11 ∧ G2 11 = 0) := by
  obtain ⟨n3, n4, n5, n6, n7, n8, n9, n10⟩ := newform11_vals
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sigmaStar_vals
  obtain ⟨s9, s10, s11⟩ := sigmaStar_vals'
  have n11 := TauTrack.RankinSelberg.newform11_eleven
  simp [hI, G2, GE, conv, eI, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, newform11_zero, newform11_one, newform11_two, n3, n4, n5, n6, n7, n8,
    n9, n10, n11, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

end TauTrack.EisensteinCongruences.ElevenFour
