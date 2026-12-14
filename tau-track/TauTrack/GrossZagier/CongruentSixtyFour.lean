module

public import TauTrack.GrossZagier.AtkinLiTwist
public import TauTrack.GrossZagier.TunnellCongruentNumber
public import TauTrack.ElevenFunctionalEquation.CentralValue
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
public import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic

/-!
# Level-32 Fricke Law, Level-64 Newform `η(8z)⁸ / (η(4z)² η(16z)²)`, Modularity of `E₂`, and Fermat Descent for `n = 2`

This module establishes the level-`32` and level-`64` modular and arithmetic foundations for the
Birch–Stephens congruent-number theorem:

1. **Level-32 Fricke law & positive central value** (`eta32FormGamma0_fricke`,
   `L_eta32_one_eq_real`, `L_eta32_one_re_pos`, `L_eta32_one_im_eq_zero`):
   `f₃₂(z) = η(4z)² η(8z)²` satisfies `f₃₂(−1/(32 z)) = −32 z² f₃₂(z)` (root number `+1`) and
   has strictly positive real central value `L(f₃₂, 1) > 0`.
2. **Level-64 newform `eta64FormGamma0`** (`eta_add_half`, `eta64FormGamma0`,
   `eta64FormGamma0_apply`, `eta64FormGamma0_eq_shift_eta32`, `eta64FormGamma0_fricke`,
   `L_eta64_one_eq_real`, `qExpansion_eta64FormGamma0_coeff`):
   the eta quotient `f₆₄(z) = η(8z)⁸ / (η(4z)² η(16z)²) ∈ S₂(Γ₀(64))` equals
   `e^{−π i / 4} f₃₂(z + 1/8)`, satisfies the Fricke law `f₆₄(−1/(64 z)) = −64 z² f₆₄(z)`
   (root number `+1`), has strictly positive real central value `L(f₆₄, 1) > 0`, and has
   `q`-expansion coefficients `a_m(f₆₄) = χ₈(m) a_m(f₃₂)` for every `m : ℕ`.
3. **Additive reduction at `p = 2` for even squarefree curves & modularity of `E₂`**
   (`LFunction_congruentCurve_even_two_pow`, `congruentCurve_two_LFunction_eq`,
    `modularity_congruentCurve_two`, `exists_isContinuationOn_univ_congruentCurve_two`):
   for every odd `m`, `E_{2m} : y² = x³ − (2m)² x` has integral `j`-invariant `1728` (hence
   potential good reduction at `2`) and no good reduction at `2`, giving `a(2^{e+1}) = 0`;
   consequently `(congruentCurve 2).LFunction k = [q^k] f₆₄` for every `k : ℕ`.
4. **Fermat descent for `n = 2` and unconditional rank-0 BSD rank clause for `E₂`**
   (`not_isCongruentNumber_two`, `finrank_point_congruentCurve_two`,
    `analyticOrderAt_eq_finrank_congruentCurve_two`):
   combining Mathlib's `not_fermat_42` (`a⁴ + b⁴ ≠ c²`) with `L(f₆₄, 1) > 0` proves
   `¬ IsCongruentNumber 2`, `finrank ℤ E₂(ℚ) = 0`, and `analyticOrderAt F 1 = 0` unconditionally.
-/

@[expose] public section

open Complex MeasureTheory Set PowerSeries WeierstrassCurve
open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.GrossZagier.AtkinLiTwist hiding two_pos
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.CMCurves
open TauTrack.BirchSwinnertonDyerCM
open scoped MatrixGroups ModularForm Real

namespace TauTrack.GrossZagier.CongruentSixtyFour

/-! ## Section 1: Level-32 Fricke Law & Positive Real Central Value -/

theorem eta32FormGamma0_apply (z : ℍ) :
    eta32FormGamma0 z = ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (8 * (z : ℂ)) ^ 2 := by
  rw [coe_eta32FormGamma0, eta32Form_apply]

/-- **Level-32 Fricke relation**: `f₃₂(−1/(32 z)) = −32 z² f₃₂(z)` (root number `+1`). -/
theorem eta32FormGamma0_fricke (z : ℍ) :
    eta32FormGamma0 (frickeGL ℝ 32 • z) = -(32 : ℂ) * (z : ℂ) ^ 2 * eta32FormGamma0 z := by
  rw [eta32FormGamma0_apply, eta32FormGamma0_apply, coe_frickeGL_smul]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h4im : 0 < (4 * (z : ℂ)).im := by
    have : (4 * (z : ℂ)).im = 4 * z.im := by simp
    rw [this]; linarith [z.im_pos]
  have h8im : 0 < (8 * (z : ℂ)).im := by
    have : (8 * (z : ℂ)).im = 8 * z.im := by simp
    rw [this]; linarith [z.im_pos]
  have h4arg : 4 * (-1 / (((32 : ℕ) : ℂ) * (z : ℂ))) = -1 / (8 * (z : ℂ)) := by
    push_cast; field_simp [hz]; ring
  have h8arg : 8 * (-1 / (((32 : ℕ) : ℂ) * (z : ℂ))) = -1 / (4 * (z : ℂ)) := by
    push_cast; field_simp [hz]; ring
  rw [h4arg, h8arg, eta_neg_one_div_sq h8im, eta_neg_one_div_sq h4im]
  linear_combination (32 * (z : ℂ) ^ 2 * ModularForm.eta (4 * (z : ℂ)) ^ 2 *
    ModularForm.eta (8 * (z : ℂ)) ^ 2) * Complex.I_sq

/-- `f₃₂(i t)` is strictly positive real for every `t > 0`. -/
theorem resToImagAxis_eta32FormGamma0_pos {t : ℝ} (ht : 0 < t) :
    ((resToImagAxis eta32FormGamma0 t).re : ℂ) = resToImagAxis eta32FormGamma0 t ∧
      0 < (resToImagAxis eta32FormGamma0 t).re := by
  have h4t : (0 : ℝ) < 4 * t := by positivity
  have h8t : (0 : ℝ) < 8 * t := by positivity
  have e4 := TauTrack.eta_I_mul_re h4t
  have e8 := TauTrack.eta_I_mul_re h8t
  have n4 : ModularForm.eta (I * ((4 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h4t)
  have n8 : ModularForm.eta (I * ((8 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h8t)
  have hval : resToImagAxis eta32FormGamma0 t =
      (((ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ^ 2 *
        (ModularForm.eta (I * ((8 * t : ℝ) : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    rw [resToImagAxis_of_pos _ ht, eta32FormGamma0_apply, ofReal_mul, ofReal_pow, ofReal_pow,
      e4, e8]
    show ModularForm.eta (4 * (I * t)) ^ 2 * ModularForm.eta (8 * (I * t)) ^ 2 = _
    rw [show (4 : ℂ) * (I * t) = I * ((4 * t : ℝ) : ℂ) by push_cast; ring,
      show (8 : ℂ) * (I * t) = I * ((8 * t : ℝ) : ℂ) by push_cast; ring]
  have r4 : (ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ≠ 0 :=
    fun h ↦ n4 (by rw [← e4, h, ofReal_zero])
  have r8 : (ModularForm.eta (I * ((8 * t : ℝ) : ℂ))).re ≠ 0 :=
    fun h ↦ n8 (by rw [← e8, h, ofReal_zero])
  rw [hval, ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- Generic Mellin positivity helper: a weight-2 cusp form that is strictly positive real on the
positive imaginary axis has a strictly positive real central value `L(f, 1)`. -/
private theorem L_one_eq_real_pos_of_resToImagAxis_pos {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (f : CuspForm Γ 2)
    (hpos : ∀ {t : ℝ}, 0 < t →
      ((resToImagAxis f t).re : ℂ) = resToImagAxis f t ∧ 0 < (resToImagAxis f t).re) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L AtkinLiTwist.two_pos f 1 = r := by
  have hint : IntegrableOn (resToImagAxis f) (Ioi 0) := by
    have h := ((CuspForm.isStrongFEPair AtkinLiTwist.two_pos f).hasMellin 1).1
    rw [MellinConvergent] at h
    refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp only [ModularForm.weakFEPair_f, sub_self, cpow_zero, one_smul]
    rw [resToImagAxis_of_pos _ ht, ofComplex_apply_of_im_pos (by simpa using ht)]
  have hval : ModularForm.L AtkinLiTwist.two_pos f 1 =
      ((2 * π * ∫ t in Ioi (0 : ℝ), (resToImagAxis f t).re : ℝ) : ℂ) := by
    rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Gammaℂ_one, mellin,
      sub_self]
    have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) • f (ofComplex (I * t)) =
        ∫ t in Ioi (0 : ℝ), (((resToImagAxis f t).re : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [cpow_zero, one_smul, (hpos ht).1, resToImagAxis_of_pos _ ht,
        ofComplex_apply_of_im_pos (by simpa using ht)]
    rw [hcongr, integral_complex_ofReal]
    push_cast
    field_simp
  have hint_pos : 0 < ∫ t in Ioi (0 : ℝ), (resToImagAxis f t).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ (hpos ht).2.le) hint.re]
    refine lt_of_lt_of_le (by simp) (measure_mono (s := Ioi (0 : ℝ)) fun t (ht : 0 < t) ↦
      ⟨(hpos ht).2.ne', ht⟩)
  exact ⟨2 * π * ∫ t in Ioi (0 : ℝ), (resToImagAxis f t).re, by positivity, hval⟩

/-- **`L(f₃₂, 1)` is a strictly positive real number.** -/
theorem L_eta32_one_eq_real :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L AtkinLiTwist.two_pos eta32FormGamma0 1 = r :=
  L_one_eq_real_pos_of_resToImagAxis_pos eta32FormGamma0 resToImagAxis_eta32FormGamma0_pos

theorem L_eta32_one_re_pos : 0 < (ModularForm.L AtkinLiTwist.two_pos eta32FormGamma0 1).re := by
  obtain ⟨r, hr, hEq⟩ := L_eta32_one_eq_real
  simpa [hEq] using hr

theorem L_eta32_one_im_eq_zero : (ModularForm.L AtkinLiTwist.two_pos eta32FormGamma0 1).im = 0 := by
  obtain ⟨r, -, hEq⟩ := L_eta32_one_eq_real
  simp [hEq]

/-! ## Section 2: Half-Shift Eta Identity and Level-64 Newform `eta64FormGamma0` -/

/-- **Half-shift identity for Dedekind's eta function**:
`η(z + 1/2) = e^{π i / 24} · η(2z)³ / (η(z) η(4z))` for `Im z > 0`. -/
theorem eta_add_half {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (z + 1 / 2) =
      cexp (π * I / 24) * ModularForm.eta (2 * z) ^ 3 /
        (ModularForm.eta z * ModularForm.eta (4 * z)) := by
  have h2z : 0 < (2 * z).im := by
    have : (2 * z).im = 2 * z.im := by simp
    rw [this]; linarith
  have h4z : 0 < (4 * z).im := by
    have : (4 * z).im = 4 * z.im := by simp
    rw [this]; linarith
  have h1 := eta_div_two h2z
  have h2 := eta_add_one_div_two h2z
  have h3 := eta_div_two h4z
  rw [show 2 * z / 2 = z by ring] at h1
  rw [show (2 * z + 1) / 2 = z + 1 / 2 by ring] at h2
  rw [show 4 * z / 2 = 2 * z by ring] at h3
  set s : ℂ := cexp (π * I * (2 * z)) with hs_def
  have hs_norm : ‖s‖ < 1 := by
    rw [hs_def, Complex.norm_exp]
    have hre : (π * I * (2 * z)).re = -(2 * π * z.im) := by simp; ring
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, hz]
  have hs_sq : cexp (π * I * (4 * z)) = s ^ 2 := by
    rw [hs_def, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hprod : (∏' n : ℕ, (1 - s ^ (2 * n + 1))) * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - cexp (π * I * (4 * z)) ^ (2 * n + 1)) := by
    rw [← (multipliable_one_sub_pow_odd hs_norm).tprod_mul
      (multipliable_one_add_pow_odd hs_norm)]
    refine tprod_congr fun n ↦ ?_
    rw [hs_sq, ← pow_mul, mul_comm 2 (2 * n + 1), pow_mul]
    ring
  have hηz : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hz
  have hη4z : ModularForm.eta (4 * z) ≠ 0 := ModularForm.eta_ne_zero h4z
  have hexp_mul :
      cexp (-(π * I * (2 * z) / 24)) * cexp (-(π * I * (2 * z) / 24)) =
        cexp (-(π * I * (4 * z) / 24)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hmul : ModularForm.eta z * ModularForm.eta (z + 1 / 2) * ModularForm.eta (4 * z) =
      cexp (π * I / 24) * ModularForm.eta (2 * z) ^ 3 := by
    calc ModularForm.eta z * ModularForm.eta (z + 1 / 2) * ModularForm.eta (4 * z)
        = cexp (π * I / 24) *
            (cexp (-(π * I * (2 * z) / 24)) * cexp (-(π * I * (2 * z) / 24))) *
            ModularForm.eta (2 * z) ^ 2 * ModularForm.eta (4 * z) *
            ((∏' n : ℕ, (1 - s ^ (2 * n + 1))) * (∏' n : ℕ, (1 + s ^ (2 * n + 1)))) := by
          rw [h1, h2]; ring
      _ = cexp (π * I / 24) * ModularForm.eta (2 * z) ^ 2 *
            (cexp (-(π * I * (4 * z) / 24)) * ModularForm.eta (4 * z) *
              ∏' n : ℕ, (1 - cexp (π * I * (4 * z)) ^ (2 * n + 1))) := by
          rw [hexp_mul, hprod]; ring
      _ = cexp (π * I / 24) * ModularForm.eta (2 * z) ^ 3 := by
          rw [← h3]; ring
  rw [eq_div_iff (mul_ne_zero hηz hη4z)]
  linear_combination hmul

/-- The exponents of the level-64 eta quotient `η(8z)⁸ / (η(4z)² η(16z)²)`. -/
def r64 : ℕ → ℤ := fun d ↦
  if d = 4 then -2 else if d = 8 then 8 else if d = 16 then -2 else 0

theorem divisors_64 : Nat.divisors 64 = {1, 2, 4, 8, 16, 32, 64} := by decide

/-- **`η(8z)⁸ / (η(4z)² η(16z)²)` as a cusp form of weight 2 on `Γ₁(64)`.** -/
noncomputable def eta64Form : CuspForm ((Gamma1 64).map (mapGL ℝ)) (2 : ℤ) :=
  etaQuotientCuspForm 64 r64 2
    (by rw [divisors_64]; decide)
    (by rw [divisors_64]; decide)
    (by rw [divisors_64]; decide)
    (by
      intro d hd
      rw [divisors_64] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_64]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [r64, Finset.sum_insert])

theorem eta64Form_apply (τ : ℍ) :
    eta64Form τ =
      ModularForm.eta (8 * (τ : ℂ)) ^ 8 /
        (ModularForm.eta (4 * (τ : ℂ)) ^ 2 * ModularForm.eta (16 * (τ : ℂ)) ^ 2) := by
  simp only [eta64Form, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_64]
  norm_num [r64, Finset.prod_insert]
  ring

/-- `eta64Form` has trivial nebentypus on `Γ₀(64)`. -/
theorem eta64Form_mem_cuspFormCharSpace_one :
    eta64Form ∈ cuspFormCharSpace (N := 64) 2 (1 : (ZMod 64)ˣ →* ℂˣ) := by
  rw [mem_cuspFormCharSpace_one_iff]
  rintro - ⟨γ, hγ, rfl⟩
  have hslash := etaQuotient_slash_eq_smul (N := 64) (r := r64) (k := 2)
    (by rw [divisors_64]; decide) (by rw [divisors_64]; decide) (by rw [divisors_64]; decide) hγ
  have hcop : IsCoprime (γ 1 1) (64 : ℤ) := by
    have hrow := γ.isCoprime_row 1
    obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
    exact hrow.symm.of_isCoprime_of_dvd_right ⟨t, ht⟩
  have h1 : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (by simp)
  have h4 : (kroneckerSym ((4 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_two, ← sq, Nat.cast_ofNat,
      sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
        (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (4 : ℤ) ∣ 64))), inv_one]
  have h8 : (kroneckerSym ((8 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (8 : ℤ) = 1 := by
    rw [show (8 : ℤ) = 2 * 4 by norm_num, zpow_mul, zpow_two, ← sq, Nat.cast_ofNat,
      sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
        (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (8 : ℤ) ∣ 64))), one_zpow]
  have h16 : (kroneckerSym ((16 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_two, ← sq, Nat.cast_ofNat,
      sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
        (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (16 : ℤ) ∣ 64))), inv_one]
  have hchi : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ Nat.divisors 64, (kroneckerSym δ (γ 1 1) : ℂ) ^ r64 δ = 1 := by
    rw [divisors_64]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      r64, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 16 by decide,
      show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 16 by decide,
      show (4 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 16 by decide,
      show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 16 by decide,
      show (16 : ℕ) ≠ 4 by decide, show (16 : ℕ) ≠ 8 by decide,
      show (32 : ℕ) ≠ 4 by decide, show (32 : ℕ) ≠ 8 by decide, show (32 : ℕ) ≠ 16 by decide,
      show (64 : ℕ) ≠ 4 by decide, show (64 : ℕ) ≠ 8 by decide, show (64 : ℕ) ≠ 16 by decide,
      ↓reduceIte, zpow_zero, one_mul, mul_one, not_false_eq_true, or_self, Nat.reduceEqDiff]
    rw [h1, h4, h8, h16, mul_one, mul_one, mul_one]
  rw [hchi, one_smul] at hslash
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
  simpa only [eta64Form, coe_etaQuotientCuspForm] using hslash

/-- **`η(8z)⁸ / (η(4z)² η(16z)²)` as a cusp form of weight 2 on `Γ₀(64)`** (trivial nebentypus,
newform `64a1` for `E₂ : y² = x³ − 4x`). -/
noncomputable def eta64FormGamma0 : CuspForm ((Gamma0 64).map (mapGL ℝ)) 2 :=
  cuspFormCharSpaceOneEquiv 64 2 ⟨eta64Form, eta64Form_mem_cuspFormCharSpace_one⟩

theorem coe_eta64FormGamma0 : ⇑eta64FormGamma0 = ⇑eta64Form :=
  coe_cuspFormCharSpaceOneEquiv_apply _

theorem eta64FormGamma0_apply (z : ℍ) :
    eta64FormGamma0 z =
      ModularForm.eta (8 * (z : ℂ)) ^ 8 /
        (ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (16 * (z : ℂ)) ^ 2) := by
  rw [coe_eta64FormGamma0, eta64Form_apply]

/-- **Shift identity linking level 64 to level 32**:
`f₆₄(z) = e^{−π i / 4} · f₃₂(z + 1/8)`. -/
theorem eta64FormGamma0_eq_shift_eta32 (z : ℍ) :
    eta64FormGamma0 z = cexp (-(Real.pi : ℂ) * I / 4) * eta32FormGamma0 ((1 / 8 : ℝ) +ᵥ z) := by
  rw [eta64FormGamma0_apply, eta32FormGamma0_apply, coe_vadd]
  have h4im : 0 < (4 * (z : ℂ)).im := by
    have : (4 * (z : ℂ)).im = 4 * z.im := by simp
    rw [this]; linarith [z.im_pos]
  have harg4 : 4 * (((1 / 8 : ℝ) : ℂ) + (z : ℂ)) = 4 * (z : ℂ) + 1 / 2 := by push_cast; ring
  have harg8 : 8 * (((1 / 8 : ℝ) : ℂ) + (z : ℂ)) = 8 * (z : ℂ) + 1 := by push_cast; ring
  rw [harg4, harg8, eta_add_half h4im, eta_add_one]
  have h24 : 2 * (4 * (z : ℂ)) = 8 * (z : ℂ) := by ring
  have h44 : 4 * (4 * (z : ℂ)) = 16 * (z : ℂ) := by ring
  rw [h24, h44]
  set A : ℂ := cexp (-(Real.pi : ℂ) * I / 4)
  set B : ℂ := cexp (π * I / 24)
  set C : ℂ := cexp (2 * π * I / 24)
  set E4 : ℂ := ModularForm.eta (4 * (z : ℂ))
  set E8 : ℂ := ModularForm.eta (8 * (z : ℂ))
  set E16 : ℂ := ModularForm.eta (16 * (z : ℂ))
  have hphase : A * B ^ 2 * C ^ 2 = 1 := by
    dsimp only [A, B, C]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : -(Real.pi : ℂ) * I / 4 + ((2 : ℕ) : ℂ) * (π * I / 24) +
        ((2 : ℕ) : ℂ) * (2 * π * I / 24) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hE4 : E4 ≠ 0 := ModularForm.eta_ne_zero h4im
  have hE16 : E16 ≠ 0 := by
    refine ModularForm.eta_ne_zero (show 0 < (16 * (z : ℂ)).im by
      have : (16 * (z : ℂ)).im = 16 * z.im := by simp
      rw [this]; linarith [z.im_pos])
  field_simp [hE4, hE16]
  linear_combination (-E8 ^ 8) * hphase

/-- **Level-64 Fricke relation**: `f₆₄(−1/(64 z)) = −64 z² f₆₄(z)` (root number `+1`). -/
theorem eta64FormGamma0_fricke (z : ℍ) :
    eta64FormGamma0 (frickeGL ℝ 64 • z) = -(64 : ℂ) * (z : ℂ) ^ 2 * eta64FormGamma0 z := by
  rw [eta64FormGamma0_apply, eta64FormGamma0_apply, coe_frickeGL_smul]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h4im : 0 < (4 * (z : ℂ)).im := by
    have : (4 * (z : ℂ)).im = 4 * z.im := by simp
    rw [this]; linarith [z.im_pos]
  have h8im : 0 < (8 * (z : ℂ)).im := by
    have : (8 * (z : ℂ)).im = 8 * z.im := by simp
    rw [this]; linarith [z.im_pos]
  have h16im : 0 < (16 * (z : ℂ)).im := by
    have : (16 * (z : ℂ)).im = 16 * z.im := by simp
    rw [this]; linarith [z.im_pos]
  have h8arg : 8 * (-1 / (((64 : ℕ) : ℂ) * (z : ℂ))) = -1 / (8 * (z : ℂ)) := by
    push_cast; field_simp [hz]; ring
  have h4arg : 4 * (-1 / (((64 : ℕ) : ℂ) * (z : ℂ))) = -1 / (16 * (z : ℂ)) := by
    push_cast; field_simp [hz]; ring
  have h16arg : 16 * (-1 / (((64 : ℕ) : ℂ) * (z : ℂ))) = -1 / (4 * (z : ℂ)) := by
    push_cast; field_simp [hz]; ring
  rw [h8arg, h4arg, h16arg, show ModularForm.eta (-1 / (8 * (z : ℂ))) ^ 8 =
      (ModularForm.eta (-1 / (8 * (z : ℂ))) ^ 2) ^ 4 by ring,
    eta_neg_one_div_sq h8im, eta_neg_one_div_sq h16im, eta_neg_one_div_sq h4im]
  have hη4 : ModularForm.eta (4 * (z : ℂ)) ≠ 0 := ModularForm.eta_ne_zero h4im
  have hη16 : ModularForm.eta (16 * (z : ℂ)) ≠ 0 := ModularForm.eta_ne_zero h16im
  have hI4 : (-I) ^ 4 = (1 : ℂ) := by
    rw [show (-I) ^ 4 = (I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have hI2 : (-I) * (-I) = (-1 : ℂ) := by linear_combination Complex.I_sq
  have hnum : (-I * (8 * (z : ℂ)) * ModularForm.eta (8 * (z : ℂ)) ^ 2) ^ 4 =
      4096 * (z : ℂ) ^ 4 * ModularForm.eta (8 * (z : ℂ)) ^ 8 := by
    calc (-I * (8 * (z : ℂ)) * ModularForm.eta (8 * (z : ℂ)) ^ 2) ^ 4
        = (-I) ^ 4 * (4096 * (z : ℂ) ^ 4 * ModularForm.eta (8 * (z : ℂ)) ^ 8) := by ring
      _ = 4096 * (z : ℂ) ^ 4 * ModularForm.eta (8 * (z : ℂ)) ^ 8 := by rw [hI4, one_mul]
  have hden : (-I * (16 * (z : ℂ)) * ModularForm.eta (16 * (z : ℂ)) ^ 2) *
        (-I * (4 * (z : ℂ)) * ModularForm.eta (4 * (z : ℂ)) ^ 2) =
      -(64 * (z : ℂ) ^ 2) *
        (ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (16 * (z : ℂ)) ^ 2) := by
    calc (-I * (16 * (z : ℂ)) * ModularForm.eta (16 * (z : ℂ)) ^ 2) *
          (-I * (4 * (z : ℂ)) * ModularForm.eta (4 * (z : ℂ)) ^ 2)
        = ((-I) * (-I)) * (64 * (z : ℂ) ^ 2 *
            (ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (16 * (z : ℂ)) ^ 2)) := by ring
      _ = -(64 * (z : ℂ) ^ 2) *
            (ModularForm.eta (4 * (z : ℂ)) ^ 2 * ModularForm.eta (16 * (z : ℂ)) ^ 2) := by
          rw [hI2]; ring
  rw [hnum, hden]
  field_simp [hz, hη4, hη16]
  ring

/-- `f₆₄(i t)` is strictly positive real for every `t > 0`. -/
theorem resToImagAxis_eta64FormGamma0_pos {t : ℝ} (ht : 0 < t) :
    ((resToImagAxis eta64FormGamma0 t).re : ℂ) = resToImagAxis eta64FormGamma0 t ∧
      0 < (resToImagAxis eta64FormGamma0 t).re := by
  have h4t : (0 : ℝ) < 4 * t := by positivity
  have h8t : (0 : ℝ) < 8 * t := by positivity
  have h16t : (0 : ℝ) < 16 * t := by positivity
  have e4 := TauTrack.eta_I_mul_re h4t
  have e8 := TauTrack.eta_I_mul_re h8t
  have e16 := TauTrack.eta_I_mul_re h16t
  have n4 : ModularForm.eta (I * ((4 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h4t)
  have n8 : ModularForm.eta (I * ((8 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h8t)
  have n16 : ModularForm.eta (I * ((16 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h16t)
  set x4 : ℝ := (ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re
  set x8 : ℝ := (ModularForm.eta (I * ((8 * t : ℝ) : ℂ))).re
  set x16 : ℝ := (ModularForm.eta (I * ((16 * t : ℝ) : ℂ))).re
  have hval : resToImagAxis eta64FormGamma0 t = (((x8 ^ 8 / (x4 ^ 2 * x16 ^ 2) : ℝ) : ℂ)) := by
    rw [resToImagAxis_of_pos _ ht, eta64FormGamma0_apply]
    push_cast
    rw [e4, e8, e16]
    show ModularForm.eta (8 * (I * t)) ^ 8 /
        (ModularForm.eta (4 * (I * t)) ^ 2 * ModularForm.eta (16 * (I * t)) ^ 2) = _
    rw [show (4 : ℂ) * (I * t) = I * ((4 * t : ℝ) : ℂ) by push_cast; ring,
      show (8 : ℂ) * (I * t) = I * ((8 * t : ℝ) : ℂ) by push_cast; ring,
      show (16 : ℂ) * (I * t) = I * ((16 * t : ℝ) : ℂ) by push_cast; ring]
  have r4 : x4 ≠ 0 := fun h ↦ n4 (by rw [← e4, h, ofReal_zero])
  have r8 : x8 ≠ 0 := fun h ↦ n8 (by rw [← e8, h, ofReal_zero])
  have r16 : x16 ≠ 0 := fun h ↦ n16 (by rw [← e16, h, ofReal_zero])
  rw [hval, ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- **`L(f₆₄, 1)` is a strictly positive real number.** -/
theorem L_eta64_one_eq_real :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 1 = r :=
  L_one_eq_real_pos_of_resToImagAxis_pos eta64FormGamma0 resToImagAxis_eta64FormGamma0_pos

theorem L_eta64_one_re_pos : 0 < (ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 1).re := by
  obtain ⟨r, hr, hEq⟩ := L_eta64_one_eq_real
  simpa [hEq] using hr

theorem L_eta64_one_im_eq_zero : (ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 1).im = 0 := by
  obtain ⟨r, -, hEq⟩ := L_eta64_one_eq_real
  simp [hEq]

theorem L_eta64_one_ne_zero : ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 1 ≠ 0 := by
  intro h0
  have hre : 0 < (ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 1).re := L_eta64_one_re_pos
  rw [h0, zero_re] at hre
  exact lt_irrefl (0 : ℝ) hre

/-- For `m ≡ 1 (mod 4)`, `e^{−π i / 4} · e^{2π i m / 8} = χ₈(m)`. -/
private theorem phase_shift_eq_chi8 {m : ℕ} (hm4 : m % 4 = 1) :
    cexp (-(Real.pi : ℂ) * I / 4) * cexp (2 * π * I * (m : ℂ) / 8) =
      (ZMod.χ₈ (m : ZMod 8) : ℂ) := by
  have hm8 : m % 8 = 1 ∨ m % 8 = 5 := by omega
  rcases hm8 with h1 | h5
  · have hdiv : (m : ℂ) = 8 * ((m / 8 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : m = 8 * (m / 8) + 1)
    rw [← Complex.exp_add, hdiv,
      show -(Real.pi : ℂ) * I / 4 + 2 * π * I * (8 * ((m / 8 : ℕ) : ℂ) + 1) / 8 =
        ((m / 8 : ℕ) : ℂ) * (2 * π * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I]
    have hχ : ZMod.χ₈ (m : ZMod 8) = 1 := by
      rw [ZMod.χ₈_nat_mod_eight, h1]; decide
    rw [hχ, Int.cast_one]
  · have hdiv : (m : ℂ) = 8 * ((m / 8 : ℕ) : ℂ) + 5 := by
      exact_mod_cast (by omega : m = 8 * (m / 8) + 5)
    rw [← Complex.exp_add, hdiv,
      show -(Real.pi : ℂ) * I / 4 + 2 * π * I * (8 * ((m / 8 : ℕ) : ℂ) + 5) / 8 =
        ((m / 8 : ℕ) : ℂ) * (2 * π * I) + π * I by ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    have hχ : ZMod.χ₈ (m : ZMod 8) = -1 := by
      rw [ZMod.χ₈_nat_mod_eight, h5]; decide
    rw [hχ, Int.cast_neg, Int.cast_one]

/-- **`q`-expansion of `eta64FormGamma0`**: for every `m : ℕ`,
`[q^m] f₆₄ = χ₈(m) · [q^m] f₃₂`. -/
theorem qExpansion_eta64FormGamma0_coeff (m : ℕ) :
    (qExpansion 1 eta64FormGamma0).coeff m =
      (ZMod.χ₈ (m : ZMod 8) : ℂ) * (qExpansion 1 eta32FormGamma0).coeff m := by
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := eta64FormGamma0)
    (c := fun k ↦ (ZMod.χ₈ (k : ZMod 8) : ℂ) * (qExpansion 1 eta32FormGamma0).coeff k)
    one_pos (ModularFormClass.analyticAt_cuspFunction_zero eta64FormGamma0 one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 64)) (fun z ↦ ?_) m
  rw [eta64FormGamma0_eq_shift_eta32 z]
  have hsum := (ModularForm.hasSum_qExpansion (f := eta32FormGamma0) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 32) ((1 / 8 : ℝ) +ᵥ z)).mul_left
    (cexp (-(Real.pi : ℂ) * I / 4))
  refine hsum.congr_fun fun k ↦ ?_
  simp only [smul_eq_mul]
  have hqshift : Function.Periodic.qParam 1 ((((1 / 8 : ℝ) +ᵥ z : ℍ) : ℂ)) ^ k =
      cexp (2 * π * I * (k : ℂ) / 8) * Function.Periodic.qParam 1 (z : ℂ) ^ k := by
    rw [coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hqshift]
  by_cases hk4 : k % 4 = 1
  · symm
    calc cexp (-(Real.pi : ℂ) * I / 4) *
          ((qExpansion 1 eta32FormGamma0).coeff k *
            (cexp (2 * π * I * (k : ℂ) / 8) * Function.Periodic.qParam 1 (z : ℂ) ^ k))
        = (cexp (-(Real.pi : ℂ) * I / 4) * cexp (2 * π * I * (k : ℂ) / 8)) *
            (qExpansion 1 eta32FormGamma0).coeff k * Function.Periodic.qParam 1 (z : ℂ) ^ k := by
          ring
      _ = (ZMod.χ₈ (k : ZMod 8) : ℂ) * (qExpansion 1 eta32FormGamma0).coeff k *
            Function.Periodic.qParam 1 (z : ℂ) ^ k := by
          rw [phase_shift_eq_chi8 hk4]
  · have h0 : (qExpansion 1 eta32FormGamma0).coeff k = 0 := by
      rw [qExpansion_eta32FormGamma0_coeff, coeff_eta32Series_of_mod_four hk4, Int.cast_zero]
    simp [h0]

/-! ## Section 3: Additive Reduction at `p = 2` for `congruentCurve (2 * m)` & Modularity of `E₂` -/

section AdicTwo

noncomputable local instance (priority := 2000) algebraRatAdicCompletion64
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
    (NumberField.RingOfIntegers ℚ) ℚ v

/-- No Weierstrass variable change turns `y² = x³ − (2 m)² x` (`Odd m`) into a model with good
reduction over the `2`-adic integers of `ℚ`. -/
private theorem not_hasGoodReduction_minimal_congruentCurve_even_two
    {m : ℕ} (hm : Odd m) {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)}
    (hv2 : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = 2) :
    ¬ (((congruentCurve (2 * m)).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  set E := congruentCurveInt (2 * m)
  set W : WeierstrassCurve K := (congruentCurve (2 * m)).baseChange K
  intro hgood
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  have hgoodC : (C • W).HasGoodReduction R := hC.symm ▸ hgood
  have : WeierstrassCurve.IsMinimal R (C • W) := hgoodC.toIsMinimal
  obtain ⟨W', hW'⟩ := (inferInstance : WeierstrassCurve.IsIntegral R (C • W)).integral
  -- Uniformizer `varpi = 2` in `R`, units `3` and `m` in `R`.
  set varpi : R := algebraMap ℤ R 2
  have hπ_irr : Irreducible varpi := by
    have h := WeierstrassCurve.irreducible_algebraMap_integers v
    rwa [hv2, Nat.cast_ofNat] at h
  have hπ_prime : Prime varpi := hπ_irr.prime
  have hπ_ne : varpi ≠ 0 := hπ_irr.ne_zero
  have hπ_eq : varpi = (2 : R) := by simp [varpi]
  have h3_unit : IsUnit (3 : R) := by
    have h := (WeierstrassCurve.isUnit_algebraMap_integers_iff v 3).2 (by rw [hv2]; norm_num)
    simpa using h
  have hm_unit : IsUnit ((m : ℤ) : R) := by
    have hndvd : ¬ (2 : ℤ) ∣ (m : ℤ) := by
      obtain ⟨k, rfl⟩ := hm; omega
    have h := (WeierstrassCurve.isUnit_algebraMap_integers_iff v (m : ℤ)).2 (by rw [hv2]; exact hndvd)
    simpa using h
  -- `W.Δ = 2^12 * m^6` in `K`.
  have hW_base : W = (E.map (algebraMap ℤ R)).baseChange K :=
    WeierstrassCurve.baseChange_baseChange_adicCompletion E v
  have hW_a₁ : W.a₁ = 0 := by simp [W, congruentCurveInt, WeierstrassCurve.baseChange]
  have hW_a₂ : W.a₂ = 0 := by simp [W, congruentCurveInt, WeierstrassCurve.baseChange]
  have hW_a₃ : W.a₃ = 0 := by simp [W, congruentCurveInt, WeierstrassCurve.baseChange]
  have hW_a₄ : W.a₄ = algebraMap R K (-(4 * ((m : ℤ) : R) ^ 2)) := by
    have h1 : W.a₄ = -(4 * ((m : ℤ) : K) ^ 2) := by
      simp [W, congruentCurveInt, WeierstrassCurve.baseChange]
      ring
    rw [h1]
    simp only [map_neg, map_mul, map_pow, map_ofNat, map_intCast]
  have hW_Δ : W.Δ = algebraMap R K (varpi ^ 12 * ((m : ℤ) : R) ^ 6) := by
    rw [hW_base, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ,
      Δ_congruentCurveInt]
    simp only [map_mul, map_pow, map_ofNat, map_natCast, hπ_eq]
    push_cast
    ring
  -- From `v((C • W).Δ) = 1`, `v(C.u⁻¹ * 2) = 1`, so `C.u⁻¹ * 2 = algebraMap R K u₀` for `u₀ : Rˣ`.
  have hv_m : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K ((m : ℤ) : R)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff
      (v := IsDiscreteValuationRing.maximalIdeal R)).2 (IsLocalRing.notMem_maximalIdeal.2 hm_unit)
  have hv_prod12 :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((↑C.u⁻¹ : K) * algebraMap R K varpi) ^ 12 = 1 := by
    have h1 := hgoodC.goodReduction
    rw [WeierstrassCurve.variableChange_Δ, hW_Δ] at h1
    simp only [map_mul, map_pow, hv_m, one_pow, mul_one] at h1 ⊢
    rwa [mul_pow]
  have hv_prod :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((↑C.u⁻¹ : K) * algebraMap R K varpi) = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp hv_prod12
  obtain ⟨u₀, hu₀⟩ := IsDiscreteValuationRing.associated_of_valuation_eq (A := R) 1
    ((↑C.u⁻¹ : K) * algebraMap R K varpi) (by rw [map_one]; exact hv_prod.symm)
  rw [Units.smul_def, Algebra.smul_def, mul_one] at hu₀
  -- `hu₀ : algebraMap R K u₀ = ↑C.u⁻¹ * algebraMap R K varpi`
  have h2K : (algebraMap R K varpi : K) = (2 : K) := by rw [hπ_eq, map_ofNat]
  have h2u : (↑C.u⁻¹ : K) * 2 = algebraMap R K (u₀ : R) := by rw [← h2K]; exact hu₀.symm
  have hu₀_inv : (algebraMap R K (u₀⁻¹ : Rˣ) : K) * algebraMap R K (u₀ : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  -- Extract `s₀, r₀, t₀ ∈ R` from integrality of `(C • W).a₁, .a₂, .a₃, .a₄`.
  have ha₁ : algebraMap R K W'.a₁ = (C • W).a₁ := by
    rw [hW']; simp [WeierstrassCurve.baseChange]
  have ha₂ : algebraMap R K W'.a₂ = (C • W).a₂ := by
    rw [hW']; simp [WeierstrassCurve.baseChange]
  have ha₃ : algebraMap R K W'.a₃ = (C • W).a₃ := by
    rw [hW']; simp [WeierstrassCurve.baseChange]
  have ha₄ : algebraMap R K W'.a₄ = (C • W).a₄ := by
    rw [hW']; simp [WeierstrassCurve.baseChange]
  -- (1) `C.s = algebraMap R K s₀`
  set s₀ : R := (u₀⁻¹ : Rˣ) * W'.a₁
  have hCs : C.s = algebraMap R K s₀ := by
    rw [WeierstrassCurve.variableChange_a₁, hW_a₁, zero_add, ← mul_assoc, h2u] at ha₁
    have hmul := congrArg (algebraMap R K (u₀⁻¹ : Rˣ) * ·) ha₁
    simp only [← mul_assoc, hu₀_inv, one_mul, ← map_mul] at hmul
    exact hmul.symm
  -- (2) `3 * r₀ - s₀^2 = 4 * (u₀⁻¹^2 * W'.a₂)` and `C.r = algebraMap R K r₀`
  set b₂ : R := ((u₀⁻¹ : Rˣ) : R) ^ 2 * W'.a₂
  set r₀ : R := (h3_unit.unit⁻¹ : Rˣ) * (s₀ ^ 2 + 4 * b₂)
  have hr₀_rel : 3 * r₀ - s₀ ^ 2 = 4 * b₂ := by
    dsimp only [r₀]
    rw [← mul_assoc, h3_unit.mul_val_inv, one_mul]
    ring
  have hCr : C.r = algebraMap R K r₀ := by
    rw [WeierstrassCurve.variableChange_a₂, hW_a₂, hW_a₁, mul_zero, sub_zero, zero_add] at ha₂
    have hmul := congrArg (4 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 2 * ·) ha₂
    have hL : 4 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 2 * algebraMap R K W'.a₂ =
        algebraMap R K (4 * b₂) := by
      simp only [b₂, map_mul, map_pow, map_ofNat]
      ring
    have hR : 4 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 2 *
          ((↑C.u⁻¹ : K) ^ 2 * (3 * C.r - C.s ^ 2)) = 3 * C.r - C.s ^ 2 := by
      have hsq : (algebraMap R K (u₀⁻¹ : Rˣ) * ((↑C.u⁻¹ : K) * 2)) ^ 2 = 1 := by
        rw [h2u, hu₀_inv, one_pow]
      linear_combination (3 * C.r - C.s ^ 2) * hsq
    rw [hL, hR, hCs] at hmul
    simp only [map_mul, map_ofNat] at hmul
    have h3r : (3 : K) * C.r = (3 : K) * algebraMap R K r₀ := by
      have h3r₀ : algebraMap R K (3 * r₀) = algebraMap R K (s₀ ^ 2 + 4 * b₂) := by
        congr 1; linear_combination hr₀_rel
      simp only [map_mul, map_add, map_pow, map_ofNat] at h3r₀
      linear_combination -hmul - h3r₀
    have h3K : (3 : K) ≠ 0 := by
      have := (h3_unit.map (algebraMap R K)).ne_zero
      simp
    exact mul_left_cancel₀ h3K h3r
  -- (3) `C.t = algebraMap R K (4 * t₀)`
  set t₀ : R := ((u₀⁻¹ : Rˣ) : R) ^ 3 * W'.a₃
  have hCt : C.t = algebraMap R K (4 * t₀) := by
    rw [WeierstrassCurve.variableChange_a₃, hW_a₃, hW_a₁, mul_zero, add_zero, zero_add] at ha₃
    have hmul := congrArg (4 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 3 * ·) ha₃
    have hL : 4 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 3 * algebraMap R K W'.a₃ =
        algebraMap R K (4 * t₀) := by
      simp only [t₀, map_mul, map_pow, map_ofNat]
      ring
    have hR : 4 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 3 * ((↑C.u⁻¹ : K) ^ 3 * (2 * C.t)) = C.t := by
      have hcb : (algebraMap R K (u₀⁻¹ : Rˣ) * ((↑C.u⁻¹ : K) * 2)) ^ 3 = 1 := by
        rw [h2u, hu₀_inv, one_pow]
      linear_combination C.t * hcb
    rw [hL, hR] at hmul
    exact hmul.symm
  -- (4) `16 * b₄ = -(4 * m^2) + 3 * r₀^2 - 8 * s₀ * t₀` in `R`.
  set b₄ : R := ((u₀⁻¹ : Rˣ) : R) ^ 4 * W'.a₄
  have hb₄_rel : 16 * b₄ = -(4 * ((m : ℤ) : R) ^ 2) + 3 * r₀ ^ 2 - 8 * s₀ * t₀ := by
    apply IsFractionRing.injective R K
    rw [WeierstrassCurve.variableChange_a₄, hW_a₄, hW_a₃, hW_a₂, hW_a₁] at ha₄
    have hmul := congrArg (16 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 4 * ·) ha₄
    have hL : 16 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 4 * algebraMap R K W'.a₄ =
        algebraMap R K (16 * b₄) := by
      simp only [b₄, map_mul, map_pow, map_ofNat]
      ring
    have hR : 16 * (algebraMap R K (u₀⁻¹ : Rˣ)) ^ 4 *
          ((↑C.u⁻¹ : K) ^ 4 * (algebraMap R K (-(4 * ((m : ℤ) : R) ^ 2)) - C.s * 0 +
            2 * C.r * 0 - (C.t + C.r * C.s) * 0 + 3 * C.r ^ 2 - 2 * C.s * C.t)) =
        algebraMap R K (-(4 * ((m : ℤ) : R) ^ 2) + 3 * r₀ ^ 2 - 8 * s₀ * t₀) := by
      have h4p : (algebraMap R K (u₀⁻¹ : Rˣ) * ((↑C.u⁻¹ : K) * 2)) ^ 4 = 1 := by
        rw [h2u, hu₀_inv, one_pow]
      rw [hCs, hCr, hCt]
      simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      linear_combination (-(4 * algebraMap R K ((m : ℤ) : R) ^ 2) +
        3 * algebraMap R K r₀ ^ 2 - 8 * algebraMap R K s₀ * algebraMap R K t₀) * h4p
    rw [hL, hR] at hmul
    exact hmul
  -- Parity contradiction in `R` at the prime `2`:
  rw [hπ_eq] at hπ_prime hπ_ne
  by_cases hs : (2 : R) ∣ s₀
  · obtain ⟨s₁, hs₁⟩ := hs
    have h4_3r₀ : (4 : R) ∣ 3 * r₀ := ⟨s₁ ^ 2 + b₂, by rw [hs₁] at hr₀_rel; linear_combination hr₀_rel⟩
    have h4_r₀ : (4 : R) ∣ r₀ := by
      obtain ⟨k, hk⟩ := h4_3r₀
      refine ⟨((h3_unit.unit⁻¹ : Rˣ) : R) * k, ?_⟩
      have hmul := congrArg ((((h3_unit.unit⁻¹ : Rˣ) : R)) * ·) hk
      rw [← mul_assoc, h3_unit.val_inv_mul, one_mul] at hmul
      linear_combination hmul
    obtain ⟨r₁, hr₁⟩ := h4_r₀
    have h16_4m2 : (16 : R) ∣ 4 * ((m : ℤ) : R) ^ 2 :=
      ⟨3 * r₁ ^ 2 - s₁ * t₀ - b₄, by rw [hs₁, hr₁] at hb₄_rel; linear_combination hb₄_rel⟩
    obtain ⟨q, hq⟩ := h16_4m2
    have h4_ne : (4 : R) ≠ 0 := by
      rw [show (4 : R) = 2 * 2 by norm_num]; exact mul_ne_zero hπ_ne hπ_ne
    have h2_m2 : (2 : R) ∣ ((m : ℤ) : R) ^ 2 := ⟨2 * q, by
      apply mul_left_cancel₀ h4_ne
      linear_combination hq⟩
    have h2_m : (2 : R) ∣ ((m : ℤ) : R) := hπ_prime.dvd_of_dvd_pow h2_m2
    exact hπ_prime.not_isUnit (isUnit_of_dvd_unit h2_m hm_unit)
  · have h2_ns2 : ¬ (2 : R) ∣ s₀ ^ 2 := fun h ↦ hs (hπ_prime.dvd_of_dvd_pow h)
    have h2_nr₀ : ¬ (2 : R) ∣ r₀ := by
      intro ⟨r₁, hr₁⟩
      exact h2_ns2 ⟨3 * r₁ - 2 * b₂, by rw [hr₁] at hr₀_rel; linear_combination -hr₀_rel⟩
    have h2_n3 : ¬ (2 : R) ∣ (3 : R) := fun h ↦ hπ_prime.not_isUnit (isUnit_of_dvd_unit h h3_unit)
    have h2_n3r2 : ¬ (2 : R) ∣ 3 * r₀ ^ 2 := fun h ↦
      (hπ_prime.dvd_or_dvd h).elim h2_n3 (fun h' ↦ h2_nr₀ (hπ_prime.dvd_of_dvd_pow h'))
    exact h2_n3r2 ⟨8 * b₄ + 2 * ((m : ℤ) : R) ^ 2 + 4 * s₀ * t₀, by linear_combination -hb₄_rel⟩

/-- **Additive reduction at `p = 2` for every even squarefree congruent-number curve**:
for every odd `m : ℕ` and every `e : ℕ`, `(congruentCurve (2 * m)).LFunction (2 ^ (e + 1)) = 0`. -/
theorem LFunction_congruentCurve_even_two_pow {m : ℕ} (hm : Odd m) (e : ℕ) :
    (congruentCurve (2 * m)).LFunction (2 ^ (e + 1)) = 0 := by
  obtain ⟨v, hv2⟩ := WeierstrassCurve.exists_place_of_prime 2 Nat.prime_two
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hm)
  have : NeZero (2 * m) := ⟨by positivity⟩
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  set W : WeierstrassCurve K := (congruentCurve (2 * m)).baseChange K
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, show W = (congruentCurve (2 * m)).baseChange K from rfl,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_congruentCurve, isUnit_iff_ne_zero]
    have hq : (64 * ((2 * m : ℕ) : ℚ) ^ 6) ≠ 0 := by positivity
    exact (map_ne_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mpr hq
  have hj_eq : W.j = algebraMap R K 1728 := by
    rw [WeierstrassCurve.j_eq, show W = (congruentCurve (2 * m)).baseChange K from rfl,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      congruentCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_Δ, c₄_congruentCurveInt, Δ_congruentCurveInt]
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    simp only [map_mul, map_pow, map_ofNat]
    push_cast
    field_simp [hmK]
    ring
  have hpot : W.HasPotentialGoodReduction R :=
    WeierstrassCurve.hasPotentialGoodReduction_of_isInteger_j R ⟨1728, hj_eq.symm⟩
  have hnotgood : ¬ (W.minimal R).HasGoodReduction R :=
    not_hasGoodReduction_minimal_congruentCurve_even_two hm hv2
  have hloc : W.localPolynomial R = 1 :=
    WeierstrassCurve.localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction
      R hpot hnotgood
  have hlp := WeierstrassCurve.LFunction_apply_prime_pow (congruentCurve (2 * m)) v (e + 1)
  rw [hv2] at hlp
  rw [hlp, WeierstrassCurve.localPowerSeries, hloc, Polynomial.coe_one]
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [h1, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero e)]

end AdicTwo

/-- The integer-valued arithmetic function `k ↦ χ₈(k) · E32Q.LFunction k`. -/
private noncomputable def chi8Eta32AF : ArithmeticFunction ℤ :=
  ⟨fun k ↦ ZMod.χ₈ (k : ZMod 8) * E32Q.LFunction k, by simp⟩

private theorem isMultiplicative_chi8Eta32AF : chi8Eta32AF.IsMultiplicative := by
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · simp [chi8Eta32AF]
  · simp only [chi8Eta32AF, ArithmeticFunction.coe_mk, Nat.cast_mul, map_mul,
      E32Q.isMultiplicative_LFunction.map_mul_of_coprime hab]
    ring

/-- Frobenius trace of `E₂ : y² = x³ − 4x` over `𝔽_p` (`p ≠ 2`):
`a_p(E₂) = χ₈(p) · a_p(E₁)`. -/
theorem frobeniusTrace_congruentCurveInt_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((congruentCurveInt 2).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      ZMod.χ₈ (p : ZMod 8) * (curve32 (ZMod p)).frobeniusTrace := by
  have h2z : (2 : ZMod p) ≠ 0 := TauTrack.Zeta12.twists_two_ne_zero p hp2
  have hmap : (congruentCurveInt 2).map (Int.castRingHom (ZMod p)) =
      TauTrack.Zeta12.shortW (-1 * (2 : ZMod p) ^ 2) (0 * (2 : ZMod p) ^ 3) := by
    ext <;> simp [congruentCurveInt, TauTrack.Zeta12.shortW]
    norm_num
  rw [hmap, TauTrack.Zeta12.frobeniusTrace_shortW_twist
      (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2) (-1) 0 (2 : ZMod p) h2z,
    ← TauTrack.Zeta12.curve32_eq_shortW p]
  have hleg : quadraticChar (ZMod p) 2 = ZMod.χ₈ (p : ZMod 8) := by
    have h1 : legendreSym p 2 = quadraticChar (ZMod p) 2 := by simp [legendreSym]
    rw [← h1, legendreSym.at_two hp2]
  rw [hleg]

/-- **All-`k` integer `LFunction` match for `E₂ : y² = x³ − 4x`**:
`(congruentCurve 2).LFunction k = χ₈(k) · E32Q.LFunction k`. -/
theorem congruentCurve_two_LFunction_eq (k : ℕ) :
    (congruentCurve 2).LFunction k = ZMod.χ₈ (k : ZMod 8) * E32Q.LFunction k := by
  have key : (congruentCurve 2).LFunction = chi8Eta32AF := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      _ (congruentCurve 2).isMultiplicative_LFunction _ isMultiplicative_chi8Eta32AF]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero =>
        rw [pow_zero, (congruentCurve 2).isMultiplicative_LFunction.map_one,
          isMultiplicative_chi8Eta32AF.map_one]
      | succ e =>
        have h2 := LFunction_congruentCurve_even_two_pow odd_one e
        rw [mul_one] at h2
        rw [h2]
        simp [chi8Eta32AF, LFunction_E32Q_two_pow e]
    · have hnot_dvd_Δ : ¬ (p : ℤ) ∣ (congruentCurveInt 2).Δ := by
        rw [Δ_congruentCurveInt]
        intro hdvd
        have hdvd_nat : p ∣ 2 ^ 12 := by
          have : (p : ℤ) ∣ ((2 ^ 12 : ℕ) : ℤ) := by
            convert hdvd using 1; norm_num
          exact_mod_cast this
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd_nat))
      have hχsq : (ZMod.χ₈ (p : ZMod 8)) ^ 2 = 1 := by
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        rw [ZMod.χ₈_nat_mod_eight]
        have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [h]
      induction i using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, (congruentCurve 2).isMultiplicative_LFunction.map_one,
          isMultiplicative_chi8Eta32AF.map_one]
      | one =>
        rw [pow_one, congruentCurve, LFunction_baseChange_prime (congruentCurveInt 2) p
          hnot_dvd_Δ, frobeniusTrace_congruentCurveInt_two hp2]
        simp [chi8Eta32AF, LFunction_E32Q_prime p hp2]
      | more e ih0 ih1 =>
        rw [congruentCurve,
          LFunction_baseChange_prime_pow_add_two (congruentCurveInt 2) p hnot_dvd_Δ e]
        change _ * (congruentCurve 2).LFunction (p ^ (e + 1)) -
          (p : ℤ) * (congruentCurve 2).LFunction (p ^ e) = _
        rw [ih0, ih1, frobeniusTrace_congruentCurveInt_two hp2]
        simp only [chi8Eta32AF, ArithmeticFunction.coe_mk, Nat.cast_pow, map_pow,
          LFunction_E32Q_prime_pow_add_two p hp2 e]
        set c : ℤ := ZMod.χ₈ (p : ZMod 8)
        set ap : ℤ := (curve32 (ZMod p)).frobeniusTrace
        calc (c * ap) * (c ^ (e + 1) * E32Q.LFunction (p ^ (e + 1))) -
              (p : ℤ) * (c ^ e * E32Q.LFunction (p ^ e))
            = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
              1 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by ring
          _ = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
              c ^ 2 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by rw [hχsq]
          _ = c ^ (e + 2) *
              (ap * E32Q.LFunction (p ^ (e + 1)) - (p : ℤ) * E32Q.LFunction (p ^ e)) := by ring
  rw [key]
  rfl

/-- **All-`k` Modularity of `E₂ : y² = x³ − 4x` (`64a1`)**:
`((congruentCurve 2).LFunction k : ℂ) = [q^k] f₆₄` for every `k : ℕ`. -/
theorem modularity_congruentCurve_two (k : ℕ) :
    ((congruentCurve 2).LFunction k : ℂ) = (qExpansion 1 eta64FormGamma0).coeff k := by
  rw [congruentCurve_two_LFunction_eq k, qExpansion_eta64FormGamma0_coeff k,
    qExpansion_eta32FormGamma0_coeff k, ← modularity_32a k, Int.cast_mul]

/-- `L(E₂, s)` extends to an entire function on `ℂ`. -/
theorem exists_isContinuationOn_univ_congruentCurve_two :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 2).LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff eta64FormGamma0
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  have ha : (fun m ↦ (qExpansion 1 eta64FormGamma0).coeff m) =
      ((↑) ∘ (congruentCurve 2).LFunction : ℕ → ℂ) := by
    funext m
    exact (modularity_congruentCurve_two m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- Every analytic continuation `F` on `U` of `L(E₂, s)` agrees with `ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0`. -/
theorem eqOn_L_eta64_of_isContinuationOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 2).LFunction) F U) :
    Set.EqOn F (ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0) U := by
  refine TauTrack.BirchSwinnertonDyer.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L AtkinLiTwist.two_pos eta64FormGamma0) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq AtkinLiTwist.two_pos eta64FormGamma0 (s := s)
    (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  have hL' : ModularForm.L AtkinLiTwist.two_pos eta64FormGamma0 s =
      LSeries (fun m ↦ (qExpansion 1 eta64FormGamma0).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact (modularity_congruentCurve_two m).symm

/-! ## Section 4: Fermat Descent for `n = 2` and Unconditional BSD Rank Clause for `E₂` -/

/-- **Fermat's Non-Congruence Theorem for `n = 2`**: `2` is not a congruent number.
Clearing denominators gives `A² + B² = C²` and `A B = (2 D)²`; cancelling `g = gcd(A, B)` gives
coprime `A₁ B₁ = K²`, hence `A₁ = u²`, `B₁ = v²`, and `u⁴ + v⁴ = C₁²`, contradicting `not_fermat_42`. -/
theorem not_isCongruentNumber_two : ¬ IsCongruentNumber 2 := by
  intro h2
  obtain ⟨a, b, c, ha, hb, hc, hpyth, harea⟩ := (isCongruentNumber_iff_pos (by norm_num)).mp h2
  let D : ℕ := a.den * b.den * c.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have ha_num_pos : 0 < a.num := Rat.num_pos.mpr ha
  have hb_num_pos : 0 < b.num := Rat.num_pos.mpr hb
  have hc_num_pos : 0 < c.num := Rat.num_pos.mpr hc
  let A : ℕ := a.num.natAbs * b.den * c.den
  let B : ℕ := b.num.natAbs * a.den * c.den
  let C : ℕ := c.num.natAbs * a.den * b.den
  have hA_pos : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha_num_pos.ne') b.den_pos) c.den_pos
  have hB_pos : 0 < B :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hb_num_pos.ne') a.den_pos) c.den_pos
  have hA_rat : (A : ℚ) = a * (D : ℚ) := by
    have hnum : (a.num.natAbs : ℚ) = (a.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha_num_pos.le]
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have ha_eq : (a.num : ℚ) = a * (a.den : ℚ) := by
      calc (a.num : ℚ) = ((a.num : ℚ) / (a.den : ℚ)) * (a.den : ℚ) :=
            (div_mul_cancel₀ _ hden).symm
        _ = a * (a.den : ℚ) := by rw [Rat.num_div_den]
    dsimp only [A, D]; push_cast; rw [hnum, ha_eq]; ring
  have hB_rat : (B : ℚ) = b * (D : ℚ) := by
    have hnum : (b.num.natAbs : ℚ) = (b.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb_num_pos.le]
    have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hb_eq : (b.num : ℚ) = b * (b.den : ℚ) := by
      calc (b.num : ℚ) = ((b.num : ℚ) / (b.den : ℚ)) * (b.den : ℚ) :=
            (div_mul_cancel₀ _ hden).symm
        _ = b * (b.den : ℚ) := by rw [Rat.num_div_den]
    dsimp only [B, D]; push_cast; rw [hnum, hb_eq]; ring
  have hC_rat : (C : ℚ) = c * (D : ℚ) := by
    have hnum : (c.num.natAbs : ℚ) = (c.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hc_num_pos.le]
    have hden : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    have hc_eq : (c.num : ℚ) = c * (c.den : ℚ) := by
      calc (c.num : ℚ) = ((c.num : ℚ) / (c.den : ℚ)) * (c.den : ℚ) :=
            (div_mul_cancel₀ _ hden).symm
        _ = c * (c.den : ℚ) := by rw [Rat.num_div_den]
    dsimp only [C, D]; push_cast; rw [hnum, hc_eq]; ring
  have hAB_sq : A ^ 2 + B ^ 2 = C ^ 2 := by
    have hq : ((A ^ 2 + B ^ 2 : ℕ) : ℚ) = ((C ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hA_rat, hB_rat, hC_rat]; linear_combination (D : ℚ) ^ 2 * hpyth
    exact_mod_cast hq
  have hAB_prod : A * B = (2 * D) ^ 2 := by
    have hq : ((A * B : ℕ) : ℚ) = (((2 * D) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hA_rat, hB_rat]
      have hab4 : a * b = 4 := by simp only [Nat.cast_ofNat] at harea; linarith
      linear_combination (D : ℚ) ^ 2 * hab4
    exact_mod_cast hq
  set g : ℕ := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
  obtain ⟨A₁, hA₁⟩ : g ∣ A := Nat.gcd_dvd_left A B
  obtain ⟨B₁, hB₁⟩ : g ∣ B := Nat.gcd_dvd_right A B
  have hA₁_pos : 0 < A₁ := Nat.pos_of_mul_pos_left (hA₁ ▸ hA_pos)
  have hB₁_pos : 0 < B₁ := Nat.pos_of_mul_pos_left (hB₁ ▸ hB_pos)
  have hcop : Nat.Coprime A₁ B₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [← Nat.gcd_mul_left, ← hA₁, ← hB₁, mul_one]
  have hg_dvd_C : g ∣ C := by
    refine (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨A₁ ^ 2 + B₁ ^ 2, ?_⟩
    rw [← hAB_sq, hA₁, hB₁]; ring
  obtain ⟨C₁, hC₁⟩ := hg_dvd_C
  have hg_dvd_2D : g ∣ 2 * D := by
    refine (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨A₁ * B₁, ?_⟩
    rw [← hAB_prod, hA₁, hB₁]; ring
  obtain ⟨K, hK⟩ := hg_dvd_2D
  have hsq1 : A₁ ^ 2 + B₁ ^ 2 = C₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2)
    calc g ^ 2 * (A₁ ^ 2 + B₁ ^ 2) = (g * A₁) ^ 2 + (g * B₁) ^ 2 := by ring
      _ = C ^ 2 := by rw [← hA₁, ← hB₁, hAB_sq]
      _ = g ^ 2 * C₁ ^ 2 := by rw [hC₁]; ring
  have hprod1 : A₁ * B₁ = K ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2)
    calc g ^ 2 * (A₁ * B₁) = (g * A₁) * (g * B₁) := by ring
      _ = (2 * D) ^ 2 := by rw [← hA₁, ← hB₁, hAB_prod]
      _ = g ^ 2 * K ^ 2 := by rw [hK]; ring
  have hgcdZ : Int.gcd (A₁ : ℤ) (B₁ : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  have hprodZ : (A₁ : ℤ) * (B₁ : ℤ) = (K : ℤ) ^ 2 := by exact_mod_cast hprod1
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hgcdZ hprodZ
  have hu_sq : (A₁ : ℤ) = u ^ 2 := hu.resolve_right fun h ↦ by nlinarith [sq_nonneg u]
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm (A₁ : ℤ) (B₁ : ℤ) ▸ hgcdZ)
    (mul_comm (A₁ : ℤ) (B₁ : ℤ) ▸ hprodZ)
  have hv_sq : (B₁ : ℤ) = v ^ 2 := hv.resolve_right fun h ↦ by nlinarith [sq_nonneg v]
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu_sq; omega
  have hv_ne : v ≠ 0 := by rintro rfl; simp at hv_sq; omega
  have hflt : u ^ 4 + v ^ 4 = (C₁ : ℤ) ^ 2 := by
    have hsqZ : (A₁ : ℤ) ^ 2 + (B₁ : ℤ) ^ 2 = (C₁ : ℤ) ^ 2 := by exact_mod_cast hsq1
    rw [hu_sq, hv_sq] at hsqZ
    linear_combination hsqZ
  exact not_fermat_42 hu_ne hv_ne hflt

/-- **Mordell–Weil rank 0 for `E₂ : y² = x³ − 4x` (`64a1`)**, deduced unconditionally from
`¬ IsCongruentNumber 2` and the torsion theorem. -/
theorem finrank_point_congruentCurve_two :
    Module.finrank ℤ (congruentCurve 2).toAffine.Point = 0 := by
  by_contra hne
  exact not_isCongruentNumber_two
    ((isCongruentNumber_iff_finrank_ne_zero (by norm_num)).mpr hne)

/-- **Unconditional BSD rank clause for `E₂ : y² = x³ − 4x` (`64a1`)**:
every analytic continuation `F` of `L(E₂, s)` to an open set containing `1` satisfies
`analyticOrderAt F 1 = Module.finrank ℤ E₂(ℚ) = 0`. -/
theorem analyticOrderAt_eq_finrank_congruentCurve_two ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 2).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve 2).toAffine.Point := by
  rw [finrank_point_congruentCurve_two, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero,
    eqOn_L_eta64_of_isContinuationOn hF h₁]
  exact L_eta64_one_ne_zero

end TauTrack.GrossZagier.CongruentSixtyFour
