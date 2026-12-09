module

public import TauTrack.EisensteinLine.Valence
public import TauCeti.NumberTheory.Bernoulli.Values
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-!
# The table of level-one Eisenstein series in `E₄` and `E₆`

Every level-one modular form is a polynomial in `E₄` and `E₆` (Mathlib's
`ModularForm.evalE₄E₆_surjective`). For the normalised Eisenstein series `E_k`, `8 ≤ k ≤ 24`, the
polynomials are

* `E₈ = E₄²`, `E₁₀ = E₄E₆`, `E₁₄ = E₄²E₆`;
* `691·E₁₂ = 441·E₄³ + 250·E₆²` (`EisensteinLine/LambdaLine.lean`);
* `3617·E₁₆ = 1617·E₄⁴ + 2000·E₄E₆²`;
* `43867·E₁₈ = 38367·E₄³E₆ + 5500·E₆³`;
* `174611·E₂₀ = 53361·E₄⁵ + 121250·E₄²E₆²`;
* `77683·E₂₂ = 57183·E₄⁴E₆ + 20500·E₄E₆³`;
* `236364091·E₂₄ = 49679091·E₄⁶ + 176400000·E₄³E₆² + 10285000·E₆⁴`.

Each is proved by comparing the `q⁰`, `q¹` and `q²` coefficients and the level-one Sturm bound
(Mathlib's `ModularForm.sturm_bound_levelOne`). The normalisers are the numerators of `B_k/(2k)`:
the coefficients of `E_k` are `−(2k/B_k)·σ_{k−1}(n)` (Mathlib's `E_qExpansion_coeff`), with the
Bernoulli numbers of TauCeti's `Bernoulli/Values.lean`.

**Garvan's identity** (`garvan`): `Δ² = −691/(1728²·250)·det(E₄ E₆ E₈; E₆ E₈ E₁₀; E₈ E₁₀ E₁₂)`, with
Mathlib's `Δ = η²⁴ = (E₄³ − E₆²)/1728`. It is algebra once the table is known: the determinant is
`(E₄³ − E₆²)(E₁₂ − E₄³)`.

**The zeros of `E_k` on the `j`-line** (`j_of_E_twelve_eq_zero`, …). With `j = E₄³/Δ` (TauCeti's
`TauCeti.ModularForm.j`) one has `E₄³ = jΔ` and `E₆² = (j − 1728)Δ`, so the table turns the
equation `E_k(z) = 0` into a polynomial equation for `j(z)` whose leading coefficient is the
normaliser:

| `k` | `j` at the zeros of `E_k` |
|---|---|
| 12 | `691·j = 432000` |
| 16 | `j = 0` or `3617·j = 3456000` |
| 18 | `j = 1728` or `43867·j = 9504000` |
| 20 | `j = 0` or `174611·j = 209520000` |
| 22 | `j = 0`, `j = 1728` or `77683·j = 35424000` |
| 24 | `236364091·j² − 340364160000·j + 30710845440000 = 0` |

On the line `E₄³ − λE₆²` of `EisensteinLine/Valence.lean` the bulk zero of `E_k`, `k = 12, 16, 18, 20, 22`, sits
at `λ_k = −250/441, −2000/1617, −5500/38367, −121250/53361, −20500/57183`, and `j = 1728λ/(λ − 1)`.

S55 step 7, continued (`docs/batches/S55-progress.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.EisensteinLine

open TauTrack

/-! ### Monomials in `E₄` and `E₆` -/

/-- The monomial `E₄ᵃE₆ᵇ` as a level-one form of weight `k = 4a + 6b`. -/
noncomputable def mono (k : ℤ) (a b : ℕ) (h : (a : ℤ) * 4 + b * 6 = k) : ModularForm 𝒮ℒ k :=
  ModularForm.mcast h ((E₄.pow a).mul (E₆.pow b))

theorem mono_apply (k : ℤ) (a b : ℕ) (h : (a : ℤ) * 4 + b * 6 = k) (z : ℍ) :
    mono k a b h z = E₄ z ^ a * E₆ z ^ b := by
  simp only [mono, ModularForm.mcast_apply]
  show (E₄.pow a) z * (E₆.pow b) z = _
  rw [ModularForm.coe_pow, ModularForm.coe_pow]
  rfl

theorem qExpansion_mono (k : ℤ) (a b : ℕ) (h : (a : ℤ) * 4 + b * 6 = k) :
    qExpansion 1 (mono k a b h) = qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b := by
  rw [mono, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-! ### `q`-expansion algebra and the Sturm bound -/

theorem qExpansion_smul' {k : ℤ} (a : ℂ) (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (⇑(a • f) : ℍ → ℂ) = a • qExpansion 1 f := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]

theorem qExpansion_add' {k : ℤ} (f g : ModularForm 𝒮ℒ k) :
    qExpansion 1 (⇑(f + g) : ℍ → ℂ) = qExpansion 1 f + qExpansion 1 g := by
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL]

/-- Two level-one forms of weight `k < 36` that agree in their first three `q`-coefficients are
equal (Sturm bound). -/
theorem eq_of_coeff_lt_three {k : ℤ} (hk : k.toNat / 12 < 3) {f g : ModularForm 𝒮ℒ k}
    (h : ∀ i < 3, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  apply sub_eq_zero.mp
  apply ModularForm.sturm_bound_levelOne
  refine lt_of_lt_of_le (by exact_mod_cast hk) (PowerSeries.nat_le_order _ 3 ?_)
  intro i hi
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub,
    h i hi, sub_self]

/-! ### Low coefficients -/

theorem E₄_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 := by
  rw [E₄, E_qExpansion_coeff _ ⟨2, rfl⟩]; simp

theorem E₆_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 := by
  rw [E₆, E_qExpansion_coeff _ ⟨3, rfl⟩]; simp

theorem sigma_one' (k : ℕ) : σ k 1 = 1 := by simp

theorem sigma_two' (k : ℕ) : σ k 2 = 1 + 2 ^ k := by
  rw [ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]
  simp [Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)]

/-- The coefficients of `E_k` at `q⁰`, `q¹`, `q²`. -/
theorem E_coeff_low {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (qExpansion 1 (E hk)).coeff 0 = 1 ∧
      (qExpansion 1 (E hk)).coeff 1 = -(2 * k / bernoulli k : ℂ) ∧
      (qExpansion 1 (E hk)).coeff 2 = -(2 * k / bernoulli k : ℂ) * (1 + 2 ^ (k - 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [E_qExpansion_coeff hk hk2]
  · simp
  · simp
  · simp [sigma_two']

/-! ### The table -/

/-- `E₈ = E₄²`. -/
theorem E_eight_form : (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ 8) = mono 8 2 0 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 8) ⟨4, rfl⟩
  rw [qExpansion_mono]
  interval_cases i
  · simp [h0, E₄_coeff_zero, pow_succ, coeff_mul]
  · simp [h1, E₄_coeff_zero, E₄_qExpansion_coeff_one, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, TauCeti.bernoulli_eight]
    norm_num
  · simp [h2, E₄_coeff_zero, E₄_qExpansion_coeff_one,
      TauCeti.ModularForm.E₄_qExpansion_coeff_two, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, TauCeti.bernoulli_eight]
    norm_num

/-- The simp set for the low coefficients of products of `E₄` and `E₆`. -/
theorem coeffs_E₄E₆ :
    (qExpansion 1 E₄).coeff 0 = 1 ∧ (qExpansion 1 E₄).coeff 1 = 240 ∧
      (qExpansion 1 E₄).coeff 2 = 2160 ∧ (qExpansion 1 E₆).coeff 0 = 1 ∧
      (qExpansion 1 E₆).coeff 1 = -504 ∧ (qExpansion 1 E₆).coeff 2 = -16632 ∧
      constantCoeff (qExpansion 1 E₄) = 1 ∧ constantCoeff (qExpansion 1 E₆) = 1 :=
  ⟨E₄_coeff_zero, E₄_qExpansion_coeff_one, TauCeti.ModularForm.E₄_qExpansion_coeff_two,
    E₆_coeff_zero, E₆_qExpansion_coeff_one, TauCeti.ModularForm.E₆_qExpansion_coeff_two,
    by rw [← coeff_zero_eq_constantCoeff_apply]; exact E₄_coeff_zero,
    by rw [← coeff_zero_eq_constantCoeff_apply]; exact E₆_coeff_zero⟩

set_option linter.unusedSimpArgs false in
/-- `E₁₀ = E₄E₆`. -/
theorem E_ten_form : (E (by norm_num : 3 ≤ 10) : ModularForm 𝒮ℒ 10) = mono 10 1 1 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 10) ⟨5, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  rw [qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_ten] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- `E₁₄ = E₄²E₆`. -/
theorem E_fourteen_form :
    (E (by norm_num : 3 ≤ 14) : ModularForm 𝒮ℒ 14) = mono 14 2 1 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 14) ⟨7, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  rw [qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_fourteen] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- `3617·E₁₆ = 1617·E₄⁴ + 2000·E₄E₆²`. -/
theorem E_sixteen_form :
    (3617 : ℂ) • (E (by norm_num : 3 ≤ 16) : ModularForm 𝒮ℒ 16) =
      (1617 : ℂ) • mono 16 4 0 (by norm_num) + (2000 : ℂ) • mono 16 1 2 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 16) ⟨8, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  simp only [qExpansion_smul', qExpansion_add', qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_sixteen] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- `43867·E₁₈ = 38367·E₄³E₆ + 5500·E₆³`. -/
theorem E_eighteen_form :
    (43867 : ℂ) • (E (by norm_num : 3 ≤ 18) : ModularForm 𝒮ℒ 18) =
      (38367 : ℂ) • mono 18 3 1 (by norm_num) + (5500 : ℂ) • mono 18 0 3 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 18) ⟨9, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  simp only [qExpansion_smul', qExpansion_add', qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_eighteen] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- `174611·E₂₀ = 53361·E₄⁵ + 121250·E₄²E₆²`. -/
theorem E_twenty_form :
    (174611 : ℂ) • (E (by norm_num : 3 ≤ 20) : ModularForm 𝒮ℒ 20) =
      (53361 : ℂ) • mono 20 5 0 (by norm_num) + (121250 : ℂ) • mono 20 2 2 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 20) ⟨10, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  simp only [qExpansion_smul', qExpansion_add', qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_twenty] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- `77683·E₂₂ = 57183·E₄⁴E₆ + 20500·E₄E₆³`. -/
theorem E_twentyTwo_form :
    (77683 : ℂ) • (E (by norm_num : 3 ≤ 22) : ModularForm 𝒮ℒ 22) =
      (57183 : ℂ) • mono 22 4 1 (by norm_num) + (20500 : ℂ) • mono 22 1 3 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 22) ⟨11, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  simp only [qExpansion_smul', qExpansion_add', qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_twentyTwo] <;> norm_num

set_option linter.unusedSimpArgs false in
/-- `236364091·E₂₄ = 49679091·E₄⁶ + 176400000·E₄³E₆² + 10285000·E₆⁴`. -/
theorem E_twentyFour_form :
    (236364091 : ℂ) • (E (by norm_num : 3 ≤ 24) : ModularForm 𝒮ℒ 24) =
      (49679091 : ℂ) • mono 24 6 0 (by norm_num) + (176400000 : ℂ) • mono 24 3 2 (by norm_num) +
        (10285000 : ℂ) • mono 24 0 4 (by norm_num) := by
  apply eq_of_coeff_lt_three (by norm_num)
  intro i hi
  obtain ⟨h0, h1, h2⟩ := E_coeff_low (by norm_num : 3 ≤ 24) ⟨12, rfl⟩
  obtain ⟨a0, a1, a2, b0, b1, b2, c4, c6⟩ := coeffs_E₄E₆
  simp only [qExpansion_smul', qExpansion_add', qExpansion_mono]
  interval_cases i <;>
    simp [h0, h1, h2, a0, a1, a2, b0, b1, b2, c4, c6, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      TauCeti.bernoulli_twentyFour] <;> norm_num

/-! ### Pointwise forms -/

/-- `E₈ = E₄²`. -/
theorem E_eight_apply (z : ℍ) : (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ 8) z = E₄ z ^ 2 := by
  rw [E_eight_form, mono_apply, pow_zero, mul_one]

/-- `E₁₀ = E₄E₆`. -/
theorem E_ten_apply (z : ℍ) : (E (by norm_num : 3 ≤ 10) : ModularForm 𝒮ℒ 10) z = E₄ z * E₆ z := by
  rw [E_ten_form, mono_apply, pow_one, pow_one]

/-- `E₁₄ = E₄²E₆`. -/
theorem E_fourteen_apply (z : ℍ) :
    (E (by norm_num : 3 ≤ 14) : ModularForm 𝒮ℒ 14) z = E₄ z ^ 2 * E₆ z := by
  rw [E_fourteen_form, mono_apply, pow_one]

/-- `3617·E₁₆ = 1617·E₄⁴ + 2000·E₄E₆²`. -/
theorem E_sixteen_apply (z : ℍ) :
    3617 * (E (by norm_num : 3 ≤ 16) : ModularForm 𝒮ℒ 16) z =
      1617 * E₄ z ^ 4 + 2000 * E₄ z * E₆ z ^ 2 := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 16 ↦ f z) E_sixteen_form
  simp only [add_apply, smul_apply, smul_eq_mul, mono_apply] at h
  rw [h]; ring

/-- `43867·E₁₈ = 38367·E₄³E₆ + 5500·E₆³`. -/
theorem E_eighteen_apply (z : ℍ) :
    43867 * (E (by norm_num : 3 ≤ 18) : ModularForm 𝒮ℒ 18) z =
      38367 * E₄ z ^ 3 * E₆ z + 5500 * E₆ z ^ 3 := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 18 ↦ f z) E_eighteen_form
  simp only [add_apply, smul_apply, smul_eq_mul, mono_apply] at h
  rw [h]; ring

/-- `174611·E₂₀ = 53361·E₄⁵ + 121250·E₄²E₆²`. -/
theorem E_twenty_apply (z : ℍ) :
    174611 * (E (by norm_num : 3 ≤ 20) : ModularForm 𝒮ℒ 20) z =
      53361 * E₄ z ^ 5 + 121250 * E₄ z ^ 2 * E₆ z ^ 2 := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 20 ↦ f z) E_twenty_form
  simp only [add_apply, smul_apply, smul_eq_mul, mono_apply] at h
  rw [h]; ring

/-- `77683·E₂₂ = 57183·E₄⁴E₆ + 20500·E₄E₆³`. -/
theorem E_twentyTwo_apply (z : ℍ) :
    77683 * (E (by norm_num : 3 ≤ 22) : ModularForm 𝒮ℒ 22) z =
      57183 * E₄ z ^ 4 * E₆ z + 20500 * E₄ z * E₆ z ^ 3 := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 22 ↦ f z) E_twentyTwo_form
  simp only [add_apply, smul_apply, smul_eq_mul, mono_apply] at h
  rw [h]; ring

/-- `236364091·E₂₄ = 49679091·E₄⁶ + 176400000·E₄³E₆² + 10285000·E₆⁴`. -/
theorem E_twentyFour_apply (z : ℍ) :
    236364091 * (E (by norm_num : 3 ≤ 24) : ModularForm 𝒮ℒ 24) z =
      49679091 * E₄ z ^ 6 + 176400000 * E₄ z ^ 3 * E₆ z ^ 2 + 10285000 * E₆ z ^ 4 := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 24 ↦ f z) E_twentyFour_form
  simp only [add_apply, smul_apply, smul_eq_mul, mono_apply] at h
  rw [h]; ring

/-! ### On the line `E₄³ − λE₆²` -/

/-- `E₁₆ = (1617/3617)·E₄·L(λ₁₆)` with `λ₁₆ = −2000/1617` (`lineForm`, `EisensteinLine/Valence.lean`). -/
theorem E_sixteen_eq_lineForm (z : ℍ) :
    3617 * (E (by norm_num : 3 ≤ 16) : ModularForm 𝒮ℒ 16) z =
      1617 * E₄ z * lineForm (-2000 / 1617) z := by
  rw [E_sixteen_apply, lineForm_apply]; ring

/-- `E₁₈ = (38367/43867)·E₆·L(λ₁₈)` with `λ₁₈ = −5500/38367`. -/
theorem E_eighteen_eq_lineForm (z : ℍ) :
    43867 * (E (by norm_num : 3 ≤ 18) : ModularForm 𝒮ℒ 18) z =
      38367 * E₆ z * lineForm (-5500 / 38367) z := by
  rw [E_eighteen_apply, lineForm_apply]; ring

/-- `E₂₀ = (53361/174611)·E₄²·L(λ₂₀)` with `λ₂₀ = −121250/53361`. -/
theorem E_twenty_eq_lineForm (z : ℍ) :
    174611 * (E (by norm_num : 3 ≤ 20) : ModularForm 𝒮ℒ 20) z =
      53361 * E₄ z ^ 2 * lineForm (-121250 / 53361) z := by
  rw [E_twenty_apply, lineForm_apply]; ring

/-- `E₂₂ = (57183/77683)·E₄E₆·L(λ₂₂)` with `λ₂₂ = −20500/57183`. -/
theorem E_twentyTwo_eq_lineForm (z : ℍ) :
    77683 * (E (by norm_num : 3 ≤ 22) : ModularForm 𝒮ℒ 22) z =
      57183 * E₄ z * E₆ z * lineForm (-20500 / 57183) z := by
  rw [E_twentyTwo_apply, lineForm_apply]; ring

/-! ### Garvan's identity -/

/-- **Garvan's identity**: `Δ² = −691/(1728²·250)·det(E₄ E₆ E₈; E₆ E₈ E₁₀; E₈ E₁₀ E₁₂)`. -/
theorem garvan (z : ℍ) :
    discriminant z ^ 2 = -(691 / (1728 ^ 2 * 250)) *
      !![E₄ z, E₆ z, (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ 8) z;
        E₆ z, (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ 8) z,
          (E (by norm_num : 3 ≤ 10) : ModularForm 𝒮ℒ 10) z;
        (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ 8) z,
          (E (by norm_num : 3 ≤ 10) : ModularForm 𝒮ℒ 10) z,
          (E (by norm_num : 3 ≤ 12) : ModularForm 𝒮ℒ 12) z].det := by
  have h12 := E_twelve_eq z
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [E_eight_apply, E_ten_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
  linear_combination ((E₄ z ^ 3 - E₆ z ^ 2) / (1728 ^ 2 * 250)) * h12

/-! ### The zeros of `E_k` on the `j`-line -/

open TauCeti.ModularForm in
theorem E₄_cube_eq_j_mul (z : ℍ) : E₄ z ^ 3 = j z * discriminant z := by
  rw [j_apply, div_mul_cancel₀ _ (discriminant_ne_zero z)]

open TauCeti.ModularForm in
theorem E₆_sq_eq_j_mul (z : ℍ) : E₆ z ^ 2 = (j z - 1728) * discriminant z := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq z
  have h3 := E₄_cube_eq_j_mul z
  field_simp at h
  linear_combination h3 + h

open TauCeti.ModularForm in
theorem j_eq_zero_of_E₄ {z : ℍ} (h : E₄ z = 0) : j z = 0 := by
  rw [j_apply, h]; simp

open TauCeti.ModularForm in
theorem j_eq_1728_of_E₆ {z : ℍ} (h : E₆ z = 0) : j z = 1728 := by
  have h2 := E₆_sq_eq_j_mul z
  rw [h, zero_pow two_ne_zero] at h2
  have := (mul_eq_zero.mp h2.symm).resolve_right (discriminant_ne_zero z)
  linear_combination this

open TauCeti.ModularForm in
/-- At a zero of `E₁₂`, `691·j = 432000`. -/
theorem j_of_E_twelve_eq_zero {z : ℍ} (hz : (E (by norm_num : 3 ≤ 12) : ModularForm 𝒮ℒ 12) z = 0) :
    691 * j z = 432000 := by
  have key : discriminant z * (691 * j z - 432000) = 0 := by
    linear_combination (-441) * E₄_cube_eq_j_mul z + (-250) * E₆_sq_eq_j_mul z -
      E_twelve_eq z + 691 * hz
  have := (mul_eq_zero.mp key).resolve_left (discriminant_ne_zero z)
  linear_combination this

open TauCeti.ModularForm in
/-- At a zero of `E₁₆`, `j = 0` or `3617·j = 3456000`. -/
theorem j_of_E_sixteen_eq_zero {z : ℍ} (hz : (E (by norm_num : 3 ≤ 16) : ModularForm 𝒮ℒ 16) z = 0) :
    j z = 0 ∨ 3617 * j z = 3456000 := by
  have key : E₄ z * discriminant z * (3617 * j z - 3456000) = 0 := by
    linear_combination (-1617 * E₄ z) * E₄_cube_eq_j_mul z + (-2000 * E₄ z) * E₆_sq_eq_j_mul z -
      E_sixteen_apply z + 3617 * hz
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (j_eq_zero_of_E₄ ((mul_eq_zero.mp h).resolve_right (discriminant_ne_zero z)))
  · exact Or.inr (by linear_combination h)

open TauCeti.ModularForm in
/-- At a zero of `E₁₈`, `j = 1728` or `43867·j = 9504000`. -/
theorem j_of_E_eighteen_eq_zero {z : ℍ}
    (hz : (E (by norm_num : 3 ≤ 18) : ModularForm 𝒮ℒ 18) z = 0) :
    j z = 1728 ∨ 43867 * j z = 9504000 := by
  have key : E₆ z * discriminant z * (43867 * j z - 9504000) = 0 := by
    linear_combination (-38367 * E₆ z) * E₄_cube_eq_j_mul z + (-5500 * E₆ z) * E₆_sq_eq_j_mul z -
      E_eighteen_apply z + 43867 * hz
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (j_eq_1728_of_E₆ ((mul_eq_zero.mp h).resolve_right (discriminant_ne_zero z)))
  · exact Or.inr (by linear_combination h)

open TauCeti.ModularForm in
/-- At a zero of `E₂₀`, `j = 0` or `174611·j = 209520000`. -/
theorem j_of_E_twenty_eq_zero {z : ℍ} (hz : (E (by norm_num : 3 ≤ 20) : ModularForm 𝒮ℒ 20) z = 0) :
    j z = 0 ∨ 174611 * j z = 209520000 := by
  have key : E₄ z ^ 2 * discriminant z * (174611 * j z - 209520000) = 0 := by
    linear_combination (-53361 * E₄ z ^ 2) * E₄_cube_eq_j_mul z +
      (-121250 * E₄ z ^ 2) * E₆_sq_eq_j_mul z - E_twenty_apply z + 174611 * hz
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (j_eq_zero_of_E₄ (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp h).resolve_right (discriminant_ne_zero z))))
  · exact Or.inr (by linear_combination h)

open TauCeti.ModularForm in
/-- At a zero of `E₂₂`, `j = 0`, `j = 1728` or `77683·j = 35424000`. -/
theorem j_of_E_twentyTwo_eq_zero {z : ℍ}
    (hz : (E (by norm_num : 3 ≤ 22) : ModularForm 𝒮ℒ 22) z = 0) :
    j z = 0 ∨ j z = 1728 ∨ 77683 * j z = 35424000 := by
  have key : E₄ z * E₆ z * discriminant z * (77683 * j z - 35424000) = 0 := by
    linear_combination (-57183 * E₄ z * E₆ z) * E₄_cube_eq_j_mul z +
      (-20500 * E₄ z * E₆ z) * E₆_sq_eq_j_mul z - E_twentyTwo_apply z + 77683 * hz
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (discriminant_ne_zero z)) with h4 | h6
    · exact Or.inl (j_eq_zero_of_E₄ h4)
    · exact Or.inr (Or.inl (j_eq_1728_of_E₆ h6))
  · exact Or.inr (Or.inr (by linear_combination h))

open TauCeti.ModularForm in
/-- At a zero of `E₂₄`, `236364091·j² − 340364160000·j + 30710845440000 = 0`. -/
theorem j_of_E_twentyFour_eq_zero {z : ℍ}
    (hz : (E (by norm_num : 3 ≤ 24) : ModularForm 𝒮ℒ 24) z = 0) :
    236364091 * j z ^ 2 - 340364160000 * j z + 30710845440000 = 0 := by
  have h3 := E₄_cube_eq_j_mul z
  have h2 := E₆_sq_eq_j_mul z
  have key : discriminant z ^ 2 *
      (236364091 * j z ^ 2 - 340364160000 * j z + 30710845440000) = 0 := by
    linear_combination (-49679091 * (E₄ z ^ 3 + j z * discriminant z) - 176400000 * E₆ z ^ 2) * h3 +
      (-176400000 * j z * discriminant z -
        10285000 * (E₆ z ^ 2 + (j z - 1728) * discriminant z)) * h2 -
      E_twentyFour_apply z + 236364091 * hz
  exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 (discriminant_ne_zero z))

end TauTrack.EisensteinLine
