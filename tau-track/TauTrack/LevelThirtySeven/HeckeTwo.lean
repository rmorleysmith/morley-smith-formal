module

public import TauTrack.LevelThirtySeven.Cusp
public import TauTrack.ManinSymbols.Level37
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import TauCeti.NumberTheory.ModularForms.LFunction.Period

/-!
# `T₂ cusp37a = −2·cusp37a`, and the central value of `cusp37a` is 0

* `cuspForm37_eq_zero_of_coeff`: **the Sturm bound at level 37.** A cusp form of weight 2 on
  `Γ₀(37)` whose coefficients of `q⁰, …, q⁶` vanish is 0 (TauCeti's Sturm bound; the index of
  `Γ₀(37)` is 38 and `⌊2·38/12⌋ = 6`).
* `heckeT_two_cusp37a`: **`T₂ cusp37a = −2·cusp37a`.** The form `T₂ f + 2f` has trivial character,
  so it is a cusp form on `Γ₀(37)`; its `m`-th coefficient is `a_{2m} + 2a_{m/2} + 2a_m`
  (TauCeti's recurrence for `T_p`), which is 0 for `m ≤ 6` by the twelve coefficients of step
  3(b).
* `cuspIntegral_cusp37a`: **`∫₀^{i∞} cusp37a = 0`**, from the certificate of step 2(c). No named
  input.
* `L_cusp37a_one`: **`L(cusp37a, 1) = 0`.**
* `cusp37a_ne_zero`: the form is not 0 (its first coefficient is 1).

S52 steps 3(d), 3(e) (`docs/batches/S52-progress.md`, CS-L37).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.LevelThirtySeven

open TauTrack.ManinSymbols

/-- **The Sturm bound at level 37 and weight 2**: seven vanishing coefficients force a cusp form
on `Γ₀(37)` to be 0. -/
theorem cuspForm37_eq_zero_of_coeff (g : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2)
    (h : ∀ i < 7, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index 37 (by decide)]
    refine lt_of_lt_of_le (b := ((7 : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    exact_mod_cast (by decide : ((2 : ℤ) * ((37 + 1 : ℕ) : ℤ)).toNat / 12 < 7)
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

/-- **`T₂ cusp37a = −2·cusp37a`.** -/
theorem heckeT_two_cusp37a :
    heckeTCuspNat (N := 37) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res cusp37a) =
      ((-2 : ℤ) : ℂ) • res cusp37a := by
  have hp := Nat.prime_two
  have hmem : res cusp37a ∈ cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one cusp37a
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a) +
      (2 : ℂ) • res cusp37a ∈ cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a) +
        (2 : ℂ) • res cusp37a) := coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩ = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map 37
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res cusp37a) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((2 : ℂ) • res cusp37a) one_pos h1
    have e : (⇑(heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a) +
        (2 : ℂ) • res cusp37a) : ℍ → ℂ) =
        ⇑(heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a)) +
          (2 : ℂ) • ⇑(res cusp37a) := rfl
    have e2 : (⇑((2 : ℂ) • res cusp37a) : ℍ → ℂ) = (2 : ℂ) • ⇑(res cusp37a) := rfl
    rw [e2] at hs'
    have hrec := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
      2 hp (by decide : Nat.Coprime 2 37) (1 : (ZMod 37)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res cusp37a) : ℍ → ℂ) = ⇑cusp37a := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr', map_add,
      PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres,
      qExpansion_cusp37a_coeff_eq (2 * i) (by omega), qExpansion_cusp37a_coeff_eq i (by omega),
      qExpansion_cusp37a_coeff_eq (i / 2) (by omega)]
    interval_cases i <;> simp [coeffs37a] <;> norm_num
  have hfun : (⇑(heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a) +
      (2 : ℂ) • res cusp37a) : ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  have hsum0 : heckeTCuspNat (N := 37) 2 2 (_hn := ⟨hp.ne_zero⟩) (res cusp37a) +
      (2 : ℂ) • res cusp37a = 0 := DFunLike.coe_injective hfun
  rw [eq_neg_of_add_eq_zero_left hsum0]
  push_cast
  exact (_root_.neg_smul _ _).symm

/-- **`∫₀^{i∞} cusp37a = 0`**: the certificate of step 2(c) applied to the explicit form. -/
theorem cuspIntegral_cusp37a : cuspIntegral cusp37a ((0 : ℚ) : OnePoint ℚ) ∞ = 0 :=
  cuspIntegral_eq_zero_level37 cusp37a heckeT_two_cusp37a

/-- **`L(cusp37a, 1) = 0`.** -/
theorem L_cusp37a_one : ModularForm.L (by norm_num : (0 : ℤ) < 2) cusp37a 1 = 0 := by
  have hper := cuspIntegral_mul_pow_zero_infty_eq_L (by norm_num : (0 : ℤ) < 2) cusp37a 0
  have hfun : (fun τ : ℍ ↦ cusp37a τ * (τ : ℂ) ^ 0) = ⇑cusp37a := by
    funext τ
    simp
  rw [hfun, cuspIntegral_cusp37a] at hper
  have hc : ((Nat.factorial 0 : ℕ) : ℂ) / (-2 * π * I) ^ (0 + 1) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hL := (mul_eq_zero.mp hper.symm).resolve_left hc
  simpa using hL

/-- The form is not zero: its first coefficient is 1. -/
theorem cusp37a_ne_zero : cusp37a ≠ 0 := by
  intro h
  have h1 := qExpansion_cusp37a_coeff_eq 1 (by norm_num)
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma0 37).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp [coeffs37a] at h1

end TauTrack.LevelThirtySeven
