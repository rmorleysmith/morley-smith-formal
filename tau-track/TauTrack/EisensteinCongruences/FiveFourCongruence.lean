module

public import TauTrack.EisensteinCongruences.ElevenFourCongruence
public import TauTrack.EtaQuotients.PairEigenform
import Mathlib.Tactic.NormNum.Prime

/-!
# `5.4.a.a ≡ E₄` modulo 13

Level 5 (`docs/LATTICE-WALKS.md` §1). On `Γ₀(5)` take `f = η(z)⁴η(5z)⁴`
(S52's `etaPairCuspForm 5 4`, weight 4, LMFDB 5.4.a.a), `E₂* = E₂(z) − 5E₂(5z) = −4 − 24∑σ*(n)qⁿ`
(TauCeti's `correctedE2 5`), and `E₄(z)`, `E₄(5z)`.

* `etaPairChar_five`: the character `d ↦ (−1/d)⁴(5/d)⁴` of `f` is trivial, so `f ∈ S₄(Γ₀(5))`
  (`fF`).
* `weight4_identity`: **`13·E₂*² = 8·E₄(z) + 200·E₄(5z) + 576·f`** in `M₄(Γ₀(5))`, by Sturm's bound
  (`4·6/12 = 2`: compare `q⁰, q¹, q²`).
* `congruence13`: **`a_n(f) ≡ σ₃(n) − σ₃(n/5) (mod 13)`** for every `n ≥ 1`: the cusp form is
  congruent to the Eisenstein series `(E₄(z) − E₄(5z))/240`. At `n = 5` it reads `a₅ = −5 ≡ 5³`
  (`newform5_vals`: `f = q − 4q² + 2q³ + 8q⁴ − 5q⁵ + ⋯`).

Here `dim S₄(Γ₀(5)) = 1` (S52's `finrank_cuspForm_etaPair`), so `f` is the newform and every Hecke
operator acts on it by a scalar (S52's `heckeT_prime_etaPairCuspForm`); no integral-basis step is
needed, unlike level 11. The prime `13` is the numerator of `(5⁴ − 1)/240 = 13/5`, the case
`(p, k) = (5, 4)` of Dummigan–Fretwell, JNT 143 (2014), Theorem 1.1; `25 ≡ −1 (mod 13)` as
`121 ≡ −1 (mod 61)` at level 11.
-/

@[expose] public section

open UpperHalfPlane ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ArithmeticFunction.sigma Pointwise

set_option linter.unusedSimpArgs false

namespace TauTrack.EisensteinCongruences.FiveFour

open TauTrack TauTrack.EtaQuotients

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## The group and the forms -/

/-- `Γ₀(5)` inside `GL(2, ℝ)`. -/
abbrev Γ₅ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 5).map (mapGL ℝ)

theorem Γ₅_le : Γ₅ ≤ ConjAct.toConjAct (scaleGL 5)⁻¹ • 𝒮ℒ := by
  simpa [Gamma0_one_top, ← MonoidHom.range_eq_map] using Gamma0_map_le_conjAct_scaleGL 1 5

theorem card_quotient_Γ₅ : Nat.card (𝒮ℒ ⧸ Γ₅.subgroupOf 𝒮ℒ) = 6 := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right, Gamma0_prime_index 5 (by decide)]

theorem one_mem_strictPeriods_Γ₅ : (1 : ℝ) ∈ Γ₅.strictPeriods := by
  have h := Subgroup.strictWidthInfty_mem_strictPeriods (𝒢 := Γ₅)
  rwa [show Γ₅.strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 5] at h

theorem h54 : 4 * (5 + 1) = 24 := by norm_num

/-- A Kronecker symbol with coprime arguments has fourth power `1`. -/
theorem kroneckerSym_pow_four {a d : ℤ} (h : a.gcd d = 1) : (kroneckerSym a d : ℂ) ^ 4 = 1 := by
  rcases kroneckerSym_trichotomy a d with h0 | h1 | h1
  · exact absurd h (kroneckerSym_eq_zero_iff.mp h0)
  · simp [h1]
  · rw [h1]
    norm_num

/-- **The character of `η⁴(z)η⁴(5z)` is trivial**: `(−1/d)⁴(1/d)⁴(5/d)⁴ = 1`. -/
theorem etaPairChar_five : etaPairChar 5 4 h54 = 1 := by
  refine MonoidHom.ext fun u ↦ Units.ext ?_
  have hcop : Nat.Coprime (u : ZMod 5).val 5 := ZMod.val_coe_unit_coprime u
  rw [etaPairChar_apply 5 4 h54 u (d := ((u : ZMod 5).val : ℤ)) (by simp)]
  have h1 : (-1 : ℤ).gcd ((u : ZMod 5).val : ℤ) = 1 := by simp
  have h5 : ((5 : ℕ) : ℤ).gcd ((u : ZMod 5).val : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop.symm
  rw [kroneckerSym_pow_four h1, kroneckerSym_pow_four h5, Nat.cast_one, kroneckerSym_one_left]
  simp

theorem mem_five : etaPairCuspForm 5 4 h54 ∈
    cuspFormCharSpace (N := 5) ((4 : ℕ) : ℤ) (1 : (ZMod 5)ˣ →* ℂˣ) := by
  have h := etaPairCuspForm_mem_cuspFormCharSpace 5 4 h54
  rwa [etaPairChar_five] at h

/-- **`f = η(z)⁴η(5z)⁴` in `S₄(Γ₀(5))`**. -/
noncomputable def f5 : CuspForm Γ₅ 4 :=
  cuspFormCharSpaceOneEquiv 5 ((4 : ℕ) : ℤ) ⟨etaPairCuspForm 5 4 h54, mem_five⟩

theorem coe_f5 : ⇑f5 = ⇑(etaPairCuspForm 5 4 h54) :=
  coe_cuspFormCharSpaceOneEquiv_apply _

/-- `f` in `M₄(Γ₀(5))`. -/
noncomputable abbrev fF : ModularForm Γ₅ 4 := CuspForm.toModularFormₗ f5

/-- `E₂* = E₂(z) − 5E₂(5z)` in `M₂(Γ₀(5))`. -/
noncomputable abbrev eF : ModularForm Γ₅ 2 := correctedE2 5

/-- `E₂*²`. -/
noncomputable def ee : ModularForm Γ₅ 4 := eF.mul eF

/-- `E₄(z)` on `Γ₀(5)`. -/
noncomputable def e4 : ModularForm Γ₅ 4 :=
  _root_.ModularForm.restrict (Subgroup.map_le_range _ _) E₄

/-- `E₄(5z)` on `Γ₀(5)`. -/
noncomputable def e4b : ModularForm Γ₅ 4 := TauCeti.ModularForm.levelRaise 5 Γ₅_le E₄

/-! ## Integer coefficients -/

/-- The coefficients of `f` (LMFDB 5.4.a.a). -/
noncomputable def newform5 (n : ℕ) : ℤ := (etaPairSeries 5 4 (by norm_num)).coeff n

/-- `σ*(n) = σ(n) − 5σ(n/5)`. -/
def sigmaStar5 (n : ℕ) : ℤ := σ 1 n - if 5 ∣ n then 5 * σ 1 (n / 5) else 0

/-- The coefficients of `E₂*`. -/
def eI (n : ℕ) : ℤ := if n = 0 then -4 else -24 * sigmaStar5 n

/-- The coefficients of `E₂*²`. -/
def EE : ℕ → ℤ := ElevenFour.conv eI eI

/-- `σ₃(n/5)` when `5 ∣ n`, else `0`. -/
def s3b (n : ℕ) : ℤ := if 5 ∣ n then (σ 3 (n / 5) : ℤ) else 0

theorem coeff_fF (n : ℕ) : (qExpansion 1 fF).coeff n = (newform5 n : ℂ) := by
  rw [show (⇑fF : ℍ → ℂ) = ⇑(etaPairCuspForm 5 4 h54) from coe_f5]
  exact qExpansion_etaPairCuspForm_coeff 5 4 h54 n

theorem coeff_eF (n : ℕ) : (qExpansion 1 eF).coeff n = (eI n : ℂ) := by
  rw [qExpansion_coeff_correctedE2]
  by_cases hn : n = 0
  · subst hn
    norm_num [eI]
  · simp only [hn, ite_false, eI, sigmaStar5]
    split_ifs <;> push_cast <;> ring

theorem coeff_ee (n : ℕ) : (qExpansion 1 ee).coeff n = (EE n : ℂ) := by
  rw [ee, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Γ₅, PowerSeries.coeff_mul, EE,
    ElevenFour.conv]
  push_cast
  simp only [coeff_eF]

theorem coeff_e4 (m : ℕ) :
    (qExpansion 1 e4).coeff m = if m = 0 then 1 else 240 * ((σ 3 m : ℕ) : ℂ) := by
  rw [e4, _root_.ModularForm.coe_restrict, ElevenFour.coeff_E₄]

theorem coeff_e4b (m : ℕ) :
    (qExpansion 1 e4b).coeff m =
      if 5 ∣ m then (if m / 5 = 0 then 1 else 240 * ((σ 3 (m / 5) : ℕ) : ℂ)) else 0 := by
  rw [e4b, TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL,
    ElevenFour.coeff_E₄]

/-! ## Small coefficients -/

theorem newform5_zero : newform5 0 = 0 := by
  simp [newform5, etaPairSeries]

theorem newform5_one : newform5 1 = 1 := etaPairSeries_coeff_one 5 4 _

open PowerSeries in
theorem newform5_two : newform5 2 = -4 := by
  obtain ⟨p0, p1, -⟩ := ElevenFour.pent_vals
  have q0 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 0 = 1 := by
    rw [coeff_expand]
    simpa using p0
  have q1 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 1 = 0 := by
    rw [coeff_expand]
    simp
  rw [newform5, etaPairSeries, mul_assoc, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul]
  generalize expand 5 _ (pentagonalSeries ℤ) = Q at q0 q1 ⊢
  generalize pentagonalSeries ℤ = P at p0 p1 ⊢
  have e : P ^ 4 * Q ^ 4 = P * P * P * P * Q * Q * Q * Q := by ring
  rw [e]
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, p0, p1, q0, q1]

open PowerSeries in
/-- `a₃ = 2`, `a₄ = 8`, `a₅ = −5`: with `newform5_one`, `newform5_two` this is LMFDB's
`q − 4q² + 2q³ + 8q⁴ − 5q⁵ + ⋯` for 5.4.a.a. -/
theorem newform5_vals : newform5 3 = 2 ∧ newform5 4 = 8 ∧ newform5 5 = -5 := by
  obtain ⟨p0, p1, p2, p3, p4, -⟩ := ElevenFour.pent_vals
  have hq : ∀ n, (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff n =
      if 5 ∣ n then (pentagonalSeries ℤ).coeff (n / 5) else 0 := fun n ↦ coeff_expand ..
  have q0 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 0 = 1 := by rw [hq]; simpa using p0
  have q1 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 1 = 0 := by rw [hq]; simp
  have q2 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 2 = 0 := by rw [hq]; simp
  have q3 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 3 = 0 := by rw [hq]; simp
  have q4 : (expand 5 (by norm_num) (pentagonalSeries ℤ)).coeff 4 = 0 := by rw [hq]; simp
  have hx : ∀ m, newform5 (m + 1) =
      ((pentagonalSeries ℤ) ^ 4 * (expand 5 (by norm_num) (pentagonalSeries ℤ)) ^ 4).coeff m := by
    intro m
    rw [newform5, etaPairSeries, mul_assoc, coeff_succ_X_mul]
  rw [show (3 : ℕ) = 2 + 1 from rfl, show (4 : ℕ) = 3 + 1 from rfl, show (5 : ℕ) = 4 + 1 from rfl,
    hx, hx, hx]
  generalize expand 5 _ (pentagonalSeries ℤ) = Q at q0 q1 q2 q3 q4 ⊢
  generalize pentagonalSeries ℤ = P at p0 p1 p2 p3 p4 ⊢
  have e : P ^ 4 * Q ^ 4 = P * P * P * P * Q * Q * Q * Q := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, p0, p1, p2, p3, p4, q0, q1, q2, q3, q4]

/-! ## The weight-4 identity -/

/-- The coefficient functional `F ↦ a_n(F)` on `M₄(Γ₀(5))`. -/
noncomputable def c4 (n : ℕ) : ModularForm Γ₅ 4 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (qExpansionAt 1)

theorem c4_apply (n : ℕ) (f : ModularForm Γ₅ 4) : c4 n f = (qExpansion 1 f).coeff n := by
  rw [c4, LinearMap.comp_apply, qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

/-- **The weight-4 identity** `13·E₂*² = 8·E₄(z) + 200·E₄(5z) + 576·f`, by Sturm's bound for
`M₄(Γ₀(5))`. -/
theorem weight4_identity :
    (13 : ℂ) • ee = (8 : ℂ) • e4 + (200 : ℂ) • e4b + (576 : ℂ) • fF := by
  have hw : Γ₅.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 5
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₅] at hi
  have hi2 : i ≤ 2 := by simpa using hi
  rw [hw, ← c4_apply, ← c4_apply]
  simp only [map_add, map_smul, smul_eq_mul, c4_apply, coeff_ee, coeff_e4, coeff_e4b, coeff_fF]
  have s1 : sigmaStar5 1 = 1 := by decide
  have s2 : sigmaStar5 2 = 3 := by decide
  have t1 : σ 3 1 = 1 := by decide
  have t2 : σ 3 2 = 9 := by decide
  interval_cases i <;>
    simp [EE, ElevenFour.conv, eI, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, newform5_zero, newform5_one, newform5_two, s1, s2, t1, t2] <;>
    norm_num

/-! ## The congruence -/

/-- For `n ≥ 1`, `13·EE(n) = 1920σ₃(n) + 48000σ₃(n/5) + 576a_n(f)`. -/
theorem coeff_identity {n : ℕ} (hn : n ≠ 0) :
    13 * EE n = 1920 * (σ 3 n : ℤ) + 48000 * s3b n + 576 * newform5 n := by
  have h := congrArg (c4 n) weight4_identity
  simp only [map_add, map_smul, smul_eq_mul, c4_apply, coeff_ee, coeff_e4, coeff_e4b, coeff_fF,
    hn, ite_false] at h
  have key : ((13 * EE n : ℤ) : ℂ) =
      ((1920 * (σ 3 n : ℤ) + 48000 * s3b n + 576 * newform5 n : ℤ) : ℂ) := by
    rw [s3b]
    split_ifs at h ⊢ with h5 h0
    · exact absurd (Nat.eq_zero_of_dvd_of_div_eq_zero h5 h0) hn
    · push_cast
      linear_combination h
    · push_cast
      linear_combination h
  exact_mod_cast key

/-- **The congruence**: `a_n(f) ≡ σ₃(n) − σ₃(n/5) (mod 13)` for `n ≥ 1`. The newform 5.4.a.a is
congruent to the Eisenstein series `(E₄(z) − E₄(5z))/240` modulo `13`. -/
theorem congruence13 {n : ℕ} (hn : n ≠ 0) :
    newform5 n ≡ (σ 3 n : ℤ) - s3b n [ZMOD 13] := by
  have h := coeff_identity hn
  rw [Int.modEq_iff_dvd]
  omega

end TauTrack.EisensteinCongruences.FiveFour
