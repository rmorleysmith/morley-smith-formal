module

public import TauTrack.LatticeLadder.RungForms
public import TauTrack.PsiRankinSelberg.Eta26Hecke
public import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# `f₂ = η(2z)³η(6z)³` as a cusp form of weight 3 on `Γ₁(12)` with nebentypus `χ₋₃`

S69 stage 1(c), the modular side of `f₂` (`docs/S69-RANKIN-SELBERG-P.md`). The eta-quotient
criterion of Newman, Gordon–Hughes and Ligozat is in TauCeti (`etaQuotientCuspForm`,
`DedekindEta/Nebentypus.lean`); it was met in June 2026 as the linear admissibility conditions on
exponent vectors (`Fugue/02-threads/composition-algebra.md`, `eta_compose.py`). For
`r = (r₁, r₂, r₃, r₄, r₆, r₁₂) = (0, 3, 0, 0, 3, 0)`:

* weight: `Σ r_δ = 6 = 2·3`;
* Newman's congruences: `Σ δ r_δ = 6 + 18 = 24` and `Σ (12/δ) r_δ = 18 + 6 = 24`, both `≡ 0 (24)`;
* Ligozat's orders at the cusps `1/c`, `c ∣ 12`: all positive, since every `r_δ ≥ 0` and `r ≠ 0`.

So `η(2z)³η(6z)³ ∈ S₃(Γ₁(12))`, and its character `d ↦ (−1/d)³(2/d)³(6/d)³` is `χ₋₃`
(`eta26Char_eq`). The `q`-expansion is `eta26Series` (`qExpansion_eta26Form_coeff`), so with
`Eta26Hecke.coeffB_eq_eta26`:

* `qExpansion_eta26Form_eq_coeffB`: **for every `n` prime to `6`, the `n`-th coefficient of the cusp
  form `η(2z)³η(6z)³` is `bₙ = Σ_{β ≡ 1 (3), Nβ = n} ω₂(β)β²`**, the theta coefficient of the Hecke
  character `Φ₂` of `ℤ[ω]` (with `w = e^{2πi/24}`).

From the libraries: `L(f₂, s)` (Mathlib `ModularForm.L`) is entire, `Σ c_n n^{−s} = L(f₂, s)` on
`Re s > 5/2`, and Hecke's two-form functional equation at level 12 holds (TauCeti
`frickeCompletedL_functional_equation_gamma1`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

set_option linter.deprecated false

namespace TauTrack.PsiRankinSelberg.Eta26Form

open TauTrack TauTrack.EtaQuotients TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeLadder TauTrack.PsiRankinSelberg TauTrack.PsiRankinSelberg.ThetaCoeffs
  TauTrack.PsiRankinSelberg.Eta26Hecke

/-- The exponents of `η(2z)³η(6z)³`. -/
def r12 : ℕ → ℤ := fun d ↦ if d = 2 ∨ d = 6 then 3 else 0

theorem divisors_12 : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide

theorem r12_sum : ∑ δ ∈ Nat.divisors 12, r12 δ = 2 * 3 := by rw [divisors_12]; decide

/-- Newman's first congruence: `Σ δ r_δ = 24`. -/
theorem r12_newman : (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 12, (δ : ℤ) * r12 δ := by
  rw [divisors_12]; decide

/-- Newman's second congruence: `Σ (12/δ) r_δ = 24`. -/
theorem r12_newman' : (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 12, ((12 / δ : ℕ) : ℤ) * r12 δ := by
  rw [divisors_12]; decide

/-- Ligozat's orders at the cusps `1/c`, `c ∣ 12`, are positive. -/
theorem r12_ligozat : ∀ d ∈ Nat.divisors 12, 0 < etaQuotientOrder 12 r12 d := by
  intro d hd
  rw [divisors_12] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rw [etaQuotientOrder_def, divisors_12]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [r12, Finset.sum_insert]

/-- **`η(2z)³η(6z)³` as a cusp form of weight 3 on `Γ₁(12)`.** -/
noncomputable def eta26Form : CuspForm ((Gamma1 12).map (mapGL ℝ)) (3 : ℤ) :=
  etaQuotientCuspForm 12 r12 3 r12_sum r12_newman r12_newman' r12_ligozat

theorem eta26Form_apply (τ : ℍ) :
    eta26Form τ = η (2 * (τ : ℂ)) ^ 3 * η (6 * (τ : ℂ)) ^ 3 := by
  simp only [eta26Form, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_12]
  norm_num [r12, Finset.prod_insert]

/-! ### The nebentypus is `χ₋₃` -/

/-- The character of `η(2z)³η(6z)³` from the eta-quotient criterion. -/
noncomputable abbrev eta26Char : (ZMod 12)ˣ →* ℂˣ :=
  etaQuotientChar 12 r12 3 r12_sum r12_newman r12_newman'

theorem eta26Form_mem_cuspFormCharSpace : eta26Form ∈ cuspFormCharSpace 3 eta26Char :=
  etaQuotientCuspForm_mem_cuspFormCharSpace 12 r12 3 r12_sum r12_newman r12_newman' r12_ligozat

theorem kr_nat (a : ℤ) (b : ℕ) (hb : Odd b) : kroneckerSym a (b : ℤ) = jacobiSym a b :=
  kroneckerSym_eq_jacobiSym a hb

/-- The Kronecker symbols `(−1/d)`, `(2/d)`, `(6/d)` at `d = 1, 5, 7, 11`. -/
theorem symb_values (d : ℕ) (hd : d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 11) :
    (kroneckerSym (-1) d : ℂ) ^ (3 : ℤ) *
        ∏ δ ∈ Nat.divisors 12, (kroneckerSym δ d : ℂ) ^ r12 δ = (chiM3 d : ℂ) := by
  have hodd : Odd d := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  simp only [kr_nat _ _ hodd]
  rw [divisors_12]
  rcases hd with rfl | rfl | rfl | rfl <;> norm_num [r12, chiM3, Finset.prod_insert]

/-- **The nebentypus of `η(2z)³η(6z)³` is `χ₋₃`**: `χ(d) = (−3/d)`, read off as `chiM3`. -/
theorem eta26Char_eq (u : (ZMod 12)ˣ) :
    (eta26Char u : ℂ) = (chiM3 (u : ZMod 12).val : ℂ) := by
  rw [etaQuotientChar_apply r12_sum r12_newman r12_newman' u (d := ((u : ZMod 12).val : ℤ))
    (by simp)]
  have hcop := ZMod.val_coe_unit_coprime u
  have hlt := ZMod.val_lt (u : ZMod 12)
  have hv : (u : ZMod 12).val = 1 ∨ (u : ZMod 12).val = 5 ∨ (u : ZMod 12).val = 7 ∨
      (u : ZMod 12).val = 11 := by
    generalize (u : ZMod 12).val = v at hcop hlt
    interval_cases v <;> simp_all (config := { decide := true })
  exact_mod_cast symb_values _ hv

/-! ### The `q`-expansion -/

theorem rep_eta26Series :
    Rep eta26Series (fun q ↦ q * ((∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 3 *
      (∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1))) ^ 3)) :=
  Rep.var.mul (((rep_expand Rep.euler 2 (by norm_num)).pow (by norm_num)).mul
    ((rep_expand Rep.euler 6 (by norm_num)).pow (by norm_num)))

theorem eta26Form_eq_prod (τ : ℍ) :
    eta26Form τ = Periodic.qParam 1 (τ : ℂ) *
      ((∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 2) ^ (n + 1))) ^ 3 *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 6) ^ (n + 1))) ^ 3) := by
  have h1 : Periodic.qParam 24 (2 * (τ : ℂ)) ^ 3 * Periodic.qParam 24 (6 * (τ : ℂ)) ^ 3 =
      Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 := eta_natCast_mul 2 (τ : ℂ)
  have h6 := eta_natCast_mul 6 (τ : ℂ)
  push_cast at h2 h6
  rw [eta26Form_apply, h2, h6, ← h1]
  ring

/-- **The `q`-expansion of `η(2z)³η(6z)³` is `eta26Series`.** -/
theorem qExpansion_eta26Form_coeff (n : ℕ) :
    (qExpansion 1 eta26Form).coeff n = ((eta26Series.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep eta26Form eta26Series rep_eta26Series eta26Form_eq_prod n

/-! ### The Hecke theta coefficients are those of the cusp form -/

/-- `w = e^{2πi/24}` satisfies `w⁸ − w⁴ + 1 = 0`. -/
theorem w24_rel : cexp (2 * π * I / 24) ^ 8 - cexp (2 * π * I / 24) ^ 4 + 1 = 0 := by
  have h4 : cexp (2 * π * I / 24) ^ 4 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    rw [← Complex.exp_nat_mul]
    have e : ((4 : ℕ) : ℂ) * (2 * π * I / 24) = ((π / 3 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast
    ring
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show cexp (2 * π * I / 24) ^ 8 = (cexp (2 * π * I / 24) ^ 4) ^ 2 by ring, h4]
  push_cast
  linear_combination (-1 / 4 : ℂ) * hs + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq

/-- **`f₂` is the cusp form `η(2z)³η(6z)³`**: for `n` prime to `6`, the `n`-th coefficient of
`η(2z)³η(6z)³ ∈ S₃(Γ₁(12), χ₋₃)` is the Hecke theta coefficient `bₙ = Σ_{β ≡ 1 (3), Nβ = n} ω₂(β)β²`,
with `w = e^{2πi/24}`. -/
theorem qExpansion_eta26Form_eq_coeffB (n : ℕ) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    (qExpansion 1 eta26Form).coeff n = coeffB (cexp (2 * π * I / 24)) w24_rel (n : ℤ) := by
  rw [qExpansion_eta26Form_coeff, coeffB_eq_eta26 _ w24_rel n h2 h3]

/-! ### The `L`-function from the libraries -/

/-- `Σ c_n n^{−s} = L(η(2z)³η(6z)³, s)` for `Re s > 5/2`. -/
theorem hasSum_L_eta26 {s : ℂ} (hs : 5 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ ((eta26Series.coeff n : ℤ) : ℂ) / (n : ℂ) ^ s)
      (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta26Form s) := by
  have h := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 3) eta26Form (s := s)
    (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  convert h using 2 with n
  rw [qExpansion_eta26Form_coeff]

/-- `L(η(2z)³η(6z)³, ·)` is entire. -/
theorem differentiable_L_eta26 :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta26Form) :=
  CuspForm.differentiable_L _ _

/-- Hecke's two-form functional equation for `η(2z)³η(6z)³` at level 12. -/
theorem functional_equation_eta26 (s : ℂ) :
    CuspForm.frickeCompletedL eta26Form ((12 : ℕ).toPNat (NeZero.pos 12)) (((3 : ℤ) : ℂ) - s) =
      Complex.I ^ (3 : ℤ) * CuspForm.frickeCompletedL (normalizedFrickeOperatorCusp 3 eta26Form)
        ((12 : ℕ).toPNat (NeZero.pos 12)) s :=
  CuspForm.frickeCompletedL_functional_equation_gamma1 eta26Form s

end TauTrack.PsiRankinSelberg.Eta26Form
