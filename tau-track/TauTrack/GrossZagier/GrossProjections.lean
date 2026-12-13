module

public import TauTrack.GrossZagier.RankinSelbergOne
public import TauTrack.GrossZagier.Brandt11
public import TauTrack.GrossZagier.Brandt37
public import TauTrack.GrossZagier.Gross37Twists
public import TauTrack.GrossZagier.TunnellQuaternions
public import TauTrack.LevelEleven.Hecke
public import TauTrack.BirchSwinnertonDyerCM.Modularity32All
public import TauTrack.BSDLadder.Newform37
public import TauTrack.BSDLadder.X0ThirtySevenShells
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import Mathlib.Tactic

/-!
# Petersson Positivity, Hecke Eigenforms, and Orthogonality for Gross–Zagier Projections

This file provides the analytic and Hecke-theoretic ingredients needed to project Gross's
height-pairing forms onto the newforms of levels 11, 37, and 32:

1. **Petersson positivity** (`peterssonInnerCosetsMF_self_pos`): for any nonzero cusp form
   `f ∈ S₂(Γ₀(N))`, `⟪f, f⟫ > 0` (positive real, nonzero).
2. **`IsWeightTwoHeckeSeq` and real Fourier coefficients** for:
   - `TauTrack.eta11Form` (level 11),
   - `TauTrack.LevelThirtySeven.cusp37b` (level 37, via multiplicity one for `(T₂, T₃, T₅)` and
     commutativity of `heckeRingHomCuspCharSpace`),
   - `TauTrack.GrossZagier.TunnellQuaternions.eta32FormGamma0` (level 32).
3. **Hecke eigenvalues of `correctedE2AtLevel`**: for every `N`, divisor `1 < d ∣ N`, and prime
   `p ∤ N`, `T_p (correctedE2AtLevel N d) = (p + 1) • correctedE2AtLevel N d`.
4. **Orthogonality** against the Eisenstein series `Brandt11.eis11`, `Brandt37.eis37`,
   `TunnellQuaternions.eis32`, and every modular form in `M₂(Γ₀(16))` against `eta32FormGamma0`.
-/

@[expose] public section

open Complex MeasureTheory Filter
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 TauCeti TauCeti.ModularForm TauCeti.EisensteinSeries
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.QuadraticTwistChar (chiD)
open scoped Real ComplexConjugate MatrixGroups ModularForm ArithmeticFunction

namespace TauTrack.GrossZagier.GrossProjections

/-! ## 1. Positivity of `peterssonInnerCosetsMF f f` -/

/-- For any `N ≥ 1` and nonzero `f ∈ S₂(Γ₀(N))`, `peterssonInnerCosetsMF f f` is a positive
real number (in particular nonzero, with `.re > 0` and `.im = 0`). -/
theorem peterssonInnerCosetsMF_self_pos {N : ℕ} [NeZero N]
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0) :
    peterssonInnerCosetsMF f f ≠ 0 ∧
      (peterssonInnerCosetsMF f f).re > 0 ∧
      (peterssonInnerCosetsMF f f).im = 0 := by
  have hne : peterssonInnerCosetsMF f f ≠ 0 := by
    rw [peterssonInnerCosetsMF_coe_cuspForm]
    exact mt (CuspForm.peterssonInnerCosets_self_eq_zero f).mp hf
  have him : (peterssonInnerCosetsMF f f).im = 0 := by
    rw [peterssonInnerCosetsMF_coe_cuspForm]
    exact CuspForm.peterssonInnerCosets_self_im f
  have hre_nonneg : 0 ≤ (peterssonInnerCosetsMF f f).re := by
    rw [peterssonInnerCosetsMF_coe_cuspForm]
    exact CuspForm.peterssonInnerCosets_self_re_nonneg f
  have hre_ne : (peterssonInnerCosetsMF f f).re ≠ 0 := by
    intro hre0
    apply hne
    exact Complex.ext hre0 him
  exact ⟨hne, lt_of_le_of_ne hre_nonneg (Ne.symm hre_ne), him⟩

/-! ## 2. `IsWeightTwoHeckeSeq` and real Fourier coefficients -/

section Level11

/-- Every Fourier coefficient of `eta11Form` is real (in fact, an integer). -/
theorem qExpansion_eta11Form_conj (n : ℕ) :
    (starRingEnd ℂ) ((qExpansion 1 eta11Form).coeff n) = (qExpansion 1 eta11Form).coeff n := by
  rw [eta11Form_coeff]
  simp

/-- `eta11Form` satisfies `IsWeightTwoHeckeSeq 11`. -/
theorem isWeightTwoHeckeSeq_eta11Form :
    IsWeightTwoHeckeSeq 11 (fun n ↦ (qExpansion 1 eta11Form).coeff n) where
  zero := CuspFormClass.qExpansion_coeff_zero eta11Form zero_lt_one one_mem_strictPeriods_Γ₁₁
  one := eta11Form_coeff_one
  mul := fun {m n} _ hn hmn ↦ by
    have h := TauTrack.coeff11_mul m hn
    rw [hmn.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton] at h
    change TauTrack.coeff11 eta11Form (m * n) =
      TauTrack.coeff11 eta11Form m * TauTrack.coeff11 eta11Form n
    simpa [TauTrack.coeff11] using h.symm
  prime_pow_add_two := fun p hp r ↦ by
    have h := TauTrack.coeff11_mul p (n := p ^ (r + 1)) (pow_ne_zero _ hp.ne_zero)
    have hgcd : Nat.gcd p (p ^ (r + 1)) = p :=
      Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero r))
    rw [hgcd, hp.divisors, Finset.sum_pair hp.ne_one.symm] at h
    have hdiv1 : p * p ^ (r + 1) / 1 ^ 2 = p ^ (r + 2) := by
      simp [pow_succ']
    have hdivp : p * p ^ (r + 1) / p ^ 2 = p ^ r := by
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
      rw [show p * p ^ (r + 1) = p ^ 2 * p ^ r by ring, Nat.mul_div_right _ (Nat.pos_of_ne_zero hp2)]
    simp only [Nat.cast_one, one_mul, hdiv1, hdivp, show ¬ (11 ∣ (1 : ℕ)) by decide,
      ite_false] at h
    change TauTrack.coeff11 eta11Form (p ^ (r + 2)) =
      TauTrack.coeff11 eta11Form p * TauTrack.coeff11 eta11Form (p ^ (r + 1)) -
        (if p ∣ 11 then 0 else (p : ℂ)) * TauTrack.coeff11 eta11Form (p ^ r)
    by_cases hp11 : p = 11
    · subst hp11
      simp only [dvd_refl, ↓reduceIte, zero_mul, sub_zero] at h ⊢
      linear_combination -h
    · have hn11 : ¬ 11 ∣ p := fun hd ↦
        hp11 ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm
      have hnp : ¬ p ∣ 11 := fun hd ↦
        hp11 ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd |>.resolve_left hp.ne_one)
      simp only [hn11, hnp, ↓reduceIte] at h ⊢
      linear_combination -h

end Level11

section Level32

/-- Every Fourier coefficient of `TunnellQuaternions.eta32FormGamma0` is real. -/
theorem qExpansion_eta32FormGamma0_conj (n : ℕ) :
    (starRingEnd ℂ) ((qExpansion 1 TunnellQuaternions.eta32FormGamma0).coeff n) =
      (qExpansion 1 TunnellQuaternions.eta32FormGamma0).coeff n := by
  rw [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff]
  simp

/-- `TunnellQuaternions.eta32FormGamma0` satisfies `IsWeightTwoHeckeSeq 32`. -/
theorem isWeightTwoHeckeSeq_eta32FormGamma0 :
    IsWeightTwoHeckeSeq 32
      (fun n ↦ (qExpansion 1 TunnellQuaternions.eta32FormGamma0).coeff n) where
  zero := by
    rw [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff, TauTrack.BirchSwinnertonDyerCM.coeff_eta32Series_zero]
    simp
  one := by
    rw [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff, TauTrack.BirchSwinnertonDyerCM.coeff_eta32Series_one]
    simp
  mul := fun {m n} _ _ hmn ↦ by
    simp only [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff]
    rw [TauTrack.BirchSwinnertonDyerCM.hecke32_mul hmn]
    push_cast
    rfl
  prime_pow_add_two := fun p hp r ↦ by
    simp only [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff]
    by_cases hp2 : p = 2
    · subst hp2
      have h32 : (2 : ℕ) ∣ 32 := by decide
      have hc2 : TauTrack.CMCurves.eta32Series.coeff 2 = 0 :=
        TauTrack.CMCurves.coeff_eta32Series_of_mod_four (n := 2) (by decide)
      have hcpow : TauTrack.CMCurves.eta32Series.coeff (2 ^ (r + 2)) = 0 := by
        apply TauTrack.CMCurves.coeff_eta32Series_of_mod_four
        have h4 : 4 ∣ 2 ^ (r + 2) := by
          rw [show 2 ^ (r + 2) = 4 * 2 ^ r by ring]
          exact dvd_mul_right 4 _
        omega
      simp [h32, hc2, hcpow]
    · have h32 : ¬ p ∣ 32 := by
        intro hd
        have hp_dvd : p ∣ 2 ^ 5 := by simpa using hd
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_dvd)
          |>.resolve_left hp.ne_one)
      rw [ite_eq_right (fun h ↦ absurd h h32), TauTrack.BirchSwinnertonDyerCM.hecke32_prime_pow hp hp2 r]
      push_cast
      ring

end Level32

section Level37

open TauTrack.ParityDescent TauTrack.LevelThirtySeven TauTrack.EtaQuotients TauTrack.ManinSymbols TauTrack.Manin.LevelN TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.X0ThirtySeven

def coeffs37b31 : List ℤ :=
  [0, 1, 0, 1, -2, 0, 0, -1, 0, -2, 0, 3, -2, -4, 0, 0, 4, 6, 0, 2, 0, -1, 0, 6, 0, -5, 0, -5, 2,
   -6, 0]

private theorem coeffs37b31_eq : ∀ m : ℕ, m < 31 →
    2 * coeffs37b31.getD m 0 = (shellsA50.getD m 0 : ℤ) - shellsB50.getD m 0 := by decide

private theorem qExpansion_cusp37b_coeff_eq31 (m : ℕ) (hm : m < 31) :
    (qExpansion 1 cusp37b).coeff m = (coeffs37b31.getD m 0 : ℤ) := by
  rw [coe_cusp37b, qExpansion_form37b_coeff, shells_gramA_50 m (by omega),
    shells_gramB_50 m (by omega)]
  have h := coeffs37b31_eq m hm
  have h' : ((2 * coeffs37b31.getD m 0 : ℤ) : ℂ) =
      (((shellsA50.getD m 0 : ℤ) - shellsB50.getD m 0 : ℤ) : ℂ) := by
    exact_mod_cast h
  push_cast at h'
  have h'' : ((shellsA50.getD m 0 : ℕ) : ℂ) - ((shellsB50.getD m 0 : ℕ) : ℂ) =
      2 * (coeffs37b31.getD m 0 : ℂ) := by
    linear_combination -h'
  rw [h'']
  ring

noncomputable def f37bχ : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
  ⟨res cusp37b, restrict_mem_cuspFormCharSpace_one cusp37b⟩

private theorem coe_f37bχ : ⇑(f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) = ⇑cusp37b := by
  simp [f37bχ, res]

theorem coeff_f37bχ (m : ℕ) (hm : m < 31) :
    (qExpansion 1 (f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m =
      (coeffs37b31.getD m 0 : ℤ) := by
  rw [coe_f37bχ]
  exact qExpansion_cusp37b_coeff_eq31 m hm

theorem f37bχ_ne_zero : (f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := coeff_f37bχ 1 (by norm_num)
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp [coeffs37b31] at h1

private theorem heckeT_prime_cusp37b_of_coeffs {p : ℕ} (hp : p.Prime) (hp37 : Nat.Coprime p 37)
    (ev : ℤ) (hp6 : p * 6 < 31)
    (hc : ∀ i < 7, coeffs37b31.getD (p * i) 0 +
      (if p ∣ i then (p : ℤ) * coeffs37b31.getD (i / p) 0 else 0) =
      ev * coeffs37b31.getD i 0) :
    heckeTCuspNat (N := 37) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp37b) =
      (ev : ℂ) • res cusp37b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : res cusp37b ∈ cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one cusp37b
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := 37) 2 p (res cusp37b) + (-(ev : ℂ)) • res cusp37b ∈
      cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := 37) 2 p (res cusp37b) + (-(ev : ℂ)) • res cusp37b) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩ = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map 37
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := 37) 2 p (res cusp37b)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res cusp37b) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-(ev : ℂ)) • res cusp37b)
      one_pos h1
    have e : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37b) + (-(ev : ℂ)) • res cusp37b) :
        ℍ → ℂ) = ⇑(heckeTCuspNat (N := 37) 2 p (res cusp37b)) +
          (-(ev : ℂ)) • ⇑(res cusp37b) := rfl
    have e2 : (⇑((-(ev : ℂ)) • res cusp37b) : ℍ → ℂ) = (-(ev : ℂ)) • ⇑(res cusp37b) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hp37 (1 : (ZMod 37)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res cusp37b) : ℍ → ℂ) = ⇑cusp37b := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, map_smul, smul_eq_mul,
      heckeTCuspNat_def, hrec, one_char_mul_pow, hres,
      qExpansion_cusp37b_coeff_eq31 (p * i) (by nlinarith),
      qExpansion_cusp37b_coeff_eq31 i (by omega),
      qExpansion_cusp37b_coeff_eq31 (i / p) (by have := Nat.div_le_self i p; omega)]
    have hci := hc i hi
    have hci' : (coeffs37b31.getD (p * i) 0 : ℂ) +
        (if p ∣ i then (p : ℂ) * (coeffs37b31.getD (i / p) 0 : ℂ) else 0) =
        (ev : ℂ) * (coeffs37b31.getD i 0 : ℂ) := by
      split_ifs with hd
      · have hci2 : (coeffs37b31.getD (p * i) 0 : ℂ) +
            (p : ℂ) * (coeffs37b31.getD (i / p) 0 : ℂ) =
            (ev : ℂ) * (coeffs37b31.getD i 0 : ℂ) := by
          exact_mod_cast (by simpa [hd] using hci :
            coeffs37b31.getD (p * i) 0 + (p : ℤ) * coeffs37b31.getD (i / p) 0 =
              ev * coeffs37b31.getD i 0)
        exact hci2
      · have hci2 : (coeffs37b31.getD (p * i) 0 : ℂ) =
            (ev : ℂ) * (coeffs37b31.getD i 0 : ℂ) := by
          exact_mod_cast (by simpa [hd] using hci :
            coeffs37b31.getD (p * i) 0 = ev * coeffs37b31.getD i 0)
        simpa [hd] using hci2
    linear_combination hci'
  have hfun : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37b) + (-(ev : ℂ)) • res cusp37b) :
      ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  have hsum0 : heckeTCuspNat (N := 37) 2 p (res cusp37b) + (-(ev : ℂ)) • res cusp37b = 0 :=
    DFunLike.coe_injective hfun
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, _root_.neg_smul] using hsum0)

private theorem heckeT_three_cusp37b :
    heckeTCuspNat (N := 37) 2 3 (_hn := ⟨Nat.prime_three.ne_zero⟩) (res cusp37b) =
      ((1 : ℤ) : ℂ) • res cusp37b :=
  heckeT_prime_cusp37b_of_coeffs Nat.prime_three (by decide) 1 (by decide) (by decide)

private theorem heckeT_five_cusp37b :
    heckeTCuspNat (N := 37) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) (res cusp37b) =
      ((0 : ℤ) : ℂ) • res cusp37b :=
  heckeT_prime_cusp37b_of_coeffs Nat.prime_five (by decide) 0 (by decide) (by decide)

private theorem eq_smul_f37bχ_of_eigen
    (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ))
    (h2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) g = (0 : ℂ) • g)
    (h3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) g = (1 : ℂ) • g)
    (h5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) g = (0 : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff 1 • f37bχ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • f37bχ with hh
  have hf2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) f37bχ =
      (0 : ℂ) • f37bχ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_two]
    exact_mod_cast TauTrack.GrossZagier.Gross37Twists.heckeT_two_cusp37b
  have hf3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) f37bχ =
      (1 : ℂ) • f37bχ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_three]
    exact_mod_cast heckeT_three_cusp37b
  have hf5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) f37bχ =
      (0 : ℂ) • f37bχ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_five]
    exact_mod_cast heckeT_five_cusp37b
  have e2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) h = (0 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h2, hf2, smul_sub, smul_comm]
  have e3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) h = (1 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h3, hf3, smul_sub, smul_comm]
  have e5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) h = (0 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h5, hf5, smul_sub, smul_comm]
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map 37
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c • (f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) -
          c • ⇑(f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c • (f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c • ⇑(f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, coeff_f37bχ 1 (by norm_num), ← hc]
    simp [coeffs37b31]
  have r2 : ∀ m, a (2 * m) = 0 * a m - if 2 ∣ m then ((2 : ℕ) : ℂ) * a (m / 2) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_two (by norm_num) e2
  have r3 : ∀ m, a (3 * m) = 1 * a m - if 3 ∣ m then ((3 : ℕ) : ℂ) * a (m / 3) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_three (by norm_num) e3
  have r5 : ∀ m, a (5 * m) = 0 * a m - if 5 ∣ m then ((5 : ℕ) : ℂ) * a (m / 5) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_five (by norm_num) e5
  have a2 : a 2 = 0 := by simpa [a1] using r2 1
  have a3 : a 3 = 0 := by simpa [a1] using r3 1
  have a5 : a 5 = 0 := by simpa [a1] using r5 1
  have a4 : a 4 = 0 := by simpa [a1, a2] using r2 2
  have a6 : a 6 = 0 := by simpa [a3] using r2 3
  have hzero : cuspFormCharSpaceOneEquiv 37 2 h = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv 37 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    change a i = 0
    interval_cases i
    exacts [a0, a1, a2, a3, a4, a5, a6]
  have h0 : h = 0 := by
    have := congrArg (cuspFormCharSpaceOneEquiv 37 2).symm hzero
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  rw [hh, sub_eq_zero] at h0
  exact h0

theorem heckeGen_f37bχ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) f37bχ = c • f37bχ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) f37bχ with hg
  have hf : ∀ (q : ℕ) (hq : q.Prime) (ev : ℂ),
      heckeTCuspNat (N := 37) 2 q (_hn := ⟨hq.ne_zero⟩) (res cusp37b) = ev • res cusp37b →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) g = ev • g := by
    intro q hq ev hT
    have hfq : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) f37bχ = ev • f37bχ := by
      apply Subtype.ext
      rw [coe_heckeGen hq]
      exact hT
    rw [hg, heckeGen_comm p q, hfq, map_smul]
  refine ⟨_, eq_smul_f37bχ_of_eigen g ?_ ?_ ?_⟩
  · exact hf 2 Nat.prime_two 0 (by exact_mod_cast TauTrack.GrossZagier.Gross37Twists.heckeT_two_cusp37b)
  · exact hf 3 Nat.prime_three 1 (by exact_mod_cast heckeT_three_cusp37b)
  · exact hf 5 Nat.prime_five 0 (by exact_mod_cast heckeT_five_cusp37b)

theorem f37bχ_mem_cuspFormsNew :
    (f37bχ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) ∈ cuspFormsNew 37 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := TauTrack.BSDLadder.Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 37) _ using 2
  ext τ
  simp

/-- `cusp37b = (θ_A − θ_B)/2` as a TauCeti `Newform 37 2`. -/
noncomputable def newform37b : Newform 37 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime f37bχ.property f37bχ_ne_zero
    fun p _ _ ↦ heckeGen_f37bχ_eq_smul p
  isNew := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact f37bχ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm, coeff_f37bχ 1 (by norm_num)]
    simp [coeffs37b31]

/-- Every Fourier coefficient of `cusp37b` is real (in fact, an integer). -/
theorem qExpansion_cusp37b_conj (n : ℕ) :
    (starRingEnd ℂ) ((qExpansion 1 cusp37b).coeff n) = (qExpansion 1 cusp37b).coeff n := by
  rw [TauTrack.GrossZagier.qExpansion_cusp37b_coeff_eq_eigB]
  simp

/-- `cusp37b` satisfies `IsWeightTwoHeckeSeq 37`. -/
theorem isWeightTwoHeckeSeq_cusp37b :
    IsWeightTwoHeckeSeq 37 (fun n ↦ (qExpansion 1 cusp37b).coeff n) := by
  have h := isWeightTwoHeckeSeq_of_eigenform newform37b.toEigenform
    (by simpa only [Newform.toEigenform_toCuspForm] using newform37b.isNorm)
    (by simp [newform37b, Newform.toEigenform_χ])
  have hcoeff : ∀ n : ℕ, (qExpansion 1 cusp37b).coeff n =
      (qExpansion 1 newform37b.toEigenform.toCuspForm).coeff n := fun n ↦ by
    have heq : (⇑cusp37b : ℍ → ℂ) = ⇑newform37b.toEigenform.toCuspForm := by
      simp [newform37b, Newform.toEigenform_toCuspForm, coe_f37bχ]
    simp only [qExpansion, heq]
  simpa only [hcoeff] using h

end Level37

/-! ## 3. General lemma `heckeTNat_correctedE2AtLevel` -/

private lemma sigma_one_prime_pow_recurrence {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (ArithmeticFunction.sigma 1 (p ^ (e + 1))) +
        (if 1 ≤ e then p * (ArithmeticFunction.sigma 1 (p ^ (e - 1))) else 0) =
      (p + 1) * (ArithmeticFunction.sigma 1 (p ^ e)) := by
  have hpow (n : ℕ) : ArithmeticFunction.sigma 1 (p ^ n) =
      ∑ x ∈ Finset.range (n + 1), p ^ x := by
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp
  rw [hpow (e + 1), hpow e]
  have hsum : ∀ n : ℕ, ∑ x ∈ Finset.range (n + 1), p ^ x =
      1 + p * ∑ x ∈ Finset.range n, p ^ x := by
    intro n
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', add_comm]
  cases e with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ e' =>
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, hpow]
    rw [show e' + 1 + 1 + 1 = (e' + 2) + 1 from rfl,
      show e' + 1 + 1 = (e' + 1) + 1 from rfl,
      hsum (e' + 2), hsum (e' + 1), hsum e']
    ring

private lemma sigma_one_prime_mul {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    (ArithmeticFunction.sigma 1 (p * k)) +
        (if p ∣ k then p * (ArithmeticFunction.sigma 1 (k / p)) else 0) =
      (p + 1) * (ArithmeticFunction.sigma 1 k) := by
  have hord := Nat.ordProj_mul_ordCompl_eq_self k p
  set e := k.factorization p
  set r := k / p ^ (k.factorization p)
  have hr_cop : Nat.Coprime p r :=
    (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp hk)
  have hr_pow_cop : ∀ n : ℕ, Nat.Coprime (p ^ n) r := fun n ↦ hr_cop.pow_left n
  have hk_eq : k = p ^ e * r := hord.symm
  have hpk_eq : p * k = p ^ (e + 1) * r := by rw [hk_eq]; ring
  have hmul1 : ArithmeticFunction.sigma 1 (p * k) =
      ArithmeticFunction.sigma 1 (p ^ (e + 1)) * ArithmeticFunction.sigma 1 r := by
    rw [hpk_eq]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hr_pow_cop (e + 1))
  have hmul2 : ArithmeticFunction.sigma 1 k =
      ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 r := by
    rw [hk_eq]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hr_pow_cop e)
  have hdvd_iff : p ∣ k ↔ 1 ≤ e := by
    rw [hk_eq, hr_cop.dvd_mul_right]
    constructor
    · intro h
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at h
      exact hp.ne_one (Nat.dvd_one.mp h)
    · intro he
      exact dvd_pow_self p (by omega)
  by_cases hpk : p ∣ k
  · have he : 1 ≤ e := hdvd_iff.mp hpk
    have hkdiv : k / p = p ^ (e - 1) * r := by
      rw [hk_eq, show p ^ e = p * p ^ (e - 1) from by
        rw [← pow_succ', Nat.sub_add_cancel he]]
      rw [mul_assoc, Nat.mul_div_right _ hp.pos]
    have hmul3 : ArithmeticFunction.sigma 1 (k / p) =
        ArithmeticFunction.sigma 1 (p ^ (e - 1)) * ArithmeticFunction.sigma 1 r := by
      rw [hkdiv]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hr_pow_cop (e - 1))
    simp only [hpk, ↓reduceIte, hmul1, hmul2, hmul3]
    have hrec := sigma_one_prime_pow_recurrence hp e
    simp only [he, ↓reduceIte] at hrec
    linear_combination (ArithmeticFunction.sigma 1 r) * hrec
  · have he0 : e = 0 := by
      have := mt hdvd_iff.mpr hpk
      omega
    simp only [hpk, ↓reduceIte, add_zero, hmul1, hmul2, he0, zero_add, pow_one, pow_zero]
    nth_rw 1 [ArithmeticFunction.sigma_apply]
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
    have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
    rw [hs1]
    ring

private lemma sigma_one_prime_mul_cast {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    ((ArithmeticFunction.sigma 1 (p * k) : ℕ) : ℂ) +
        (if p ∣ k then (p : ℂ) * ((ArithmeticFunction.sigma 1 (k / p) : ℕ) : ℂ) else 0) =
      ((p + 1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 1 k : ℕ) : ℂ) := by
  have h := sigma_one_prime_mul hp hk
  by_cases hpk : p ∣ k
  · simp only [hpk, ↓reduceIte] at h ⊢
    exact_mod_cast h
  · simp only [hpk, ↓reduceIte, add_zero] at h ⊢
    exact_mod_cast h

/-- Every `correctedE2AtLevel N d` (restricted to `Γ₁(N)`) is an eigenform of `T_p` with
eigenvalue `p + 1` for every prime `p ∤ N`. -/
theorem heckeTNat_correctedE2AtLevel {N : ℕ} [NeZero N] (d : {d : ℕ // 1 < d ∧ d ∣ N})
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    heckeTNat 2 p (_hn := ⟨hp.ne_zero⟩)
        (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N))
          (correctedE2AtLevel N d)) =
      ((p + 1 : ℕ) : ℂ) •
        ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N))
          (correctedE2AtLevel N d) := by
  have hpN_cop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
  have hpd_cop : Nat.Coprime p d.1 := hp.coprime_iff_not_dvd.mpr fun hd ↦ hpN (hd.trans d.2.2)
  set F : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
    ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) (correctedE2AtLevel N d)
  have hF : F ∈ modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    (mem_modFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
      rw [ModularForm.coe_restrict]
      exact SlashInvariantFormClass.slash_action_eq _ γ hγ
  rw [heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN_cop hF]
  intro m
  have hcoeff : ∀ k : ℕ, (qExpansion 1 F).coeff k =
      (qExpansion 1 (correctedE2AtLevel N d)).coeff k := fun k ↦ by
    have heq : (⇑F : ℍ → ℂ) = ⇑(correctedE2AtLevel N d) := rfl
    rw [heq]
  simp only [hcoeff, qExpansion_coeff_correctedE2AtLevel, MonoidHom.one_apply, Units.val_one,
    one_mul, show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
    ring
  · have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
    simp only [hpm, hm, ↓reduceIte]
    have hs1 := sigma_one_prime_mul_cast hp hm
    by_cases hdm : d.1 ∣ m
    · have hdpm : d.1 ∣ p * m := hdm.trans (dvd_mul_left m p)
      have hmd_ne : m / d.1 ≠ 0 := by
        intro h0
        exact hm (Nat.eq_zero_of_dvd_of_lt hdm (by
          by_contra hge
          have h1 : 1 ≤ m / d.1 := Nat.div_pos (not_lt.mp hge) (by omega)
          omega))
      have hdiv_eq : p * m / d.1 = p * (m / d.1) := Nat.mul_div_assoc p hdm
      have hs2 : ((ArithmeticFunction.sigma 1 (p * m / d.1) : ℕ) : ℂ) +
          (if p ∣ m then (p : ℂ) * ((ArithmeticFunction.sigma 1 ((m / p) / d.1) : ℕ) : ℂ)
            else 0) =
          ((p + 1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 1 (m / d.1) : ℕ) : ℂ) := by
        rw [hdiv_eq]
        have hpd_dvd : p ∣ m ↔ p ∣ m / d.1 := by
          conv_lhs => rw [← Nat.mul_div_cancel' hdm]
          exact hpd_cop.dvd_mul_left
        have := sigma_one_prime_mul_cast hp hmd_ne
        by_cases hpm' : p ∣ m
        · have hpm'' : p ∣ m / d.1 := hpd_dvd.mp hpm'
          have hdiv_comm : (m / p) / d.1 = (m / d.1) / p := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
          rw [hdiv_comm]
          simp only [hpm', hpm'', ↓reduceIte] at this ⊢
          exact this
        · have hpm'' : ¬ p ∣ m / d.1 := fun h ↦ hpm' (hpd_dvd.mpr h)
          simp only [hpm', hpm'', ↓reduceIte] at this ⊢
          exact this
      by_cases hpm' : p ∣ m
      · have hdm_p : d.1 ∣ m / p := by
          rw [← hpd_cop.symm.dvd_mul_left, Nat.mul_div_cancel' hpm']
          exact hdm
        have hm_p : m / p ≠ 0 := by
          intro h0
          exact hm (by rw [← Nat.mul_div_cancel' hpm', h0, mul_zero])
        simp only [hdpm, hdm, hpm', hm_p, hdm_p, ↓reduceIte] at hs1 hs2 ⊢
        linear_combination -24 * hs1 + 24 * (d.1 : ℂ) * hs2
      · simp only [hdpm, hdm, hpm', ↓reduceIte] at hs1 hs2 ⊢
        linear_combination -24 * hs1 + 24 * (d.1 : ℂ) * hs2
    · have hdpm : ¬ d.1 ∣ p * m := fun h ↦ hdm (hpd_cop.symm.dvd_mul_left.mp h)
      by_cases hpm' : p ∣ m
      · have hdm_p : ¬ d.1 ∣ m / p := fun h ↦ hdm (h.trans (Nat.div_dvd_of_dvd hpm'))
        have hm_p : m / p ≠ 0 := by
          intro h0
          exact hm (by rw [← Nat.mul_div_cancel' hpm', h0, mul_zero])
        simp only [hdpm, hdm, hpm', hm_p, hdm_p, ↓reduceIte] at hs1 ⊢
        linear_combination -24 * hs1
      · simp only [hdpm, hdm, hpm', ↓reduceIte] at hs1 ⊢
        linear_combination -24 * hs1

/-! ## 4. Orthogonality of Eisenstein series and `M₂(Γ₀(16))` -/

/-- `peterssonInnerCosetsMF eta11Form Brandt11.eis11 = 0`. -/
theorem peterssonInnerCosetsMF_eta11_eis11 :
    peterssonInnerCosetsMF eta11Form (TauTrack.GrossZagier.eis11 : ModularForm _ 2) = 0 := by
  rw [TauTrack.GrossZagier.eis11_eq, peterssonInnerCosetsMF_smul_right]
  have hf : heckeTCuspNat (N := 11) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩)
      (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11)) eta11Form) =
      (-2 : ℂ) • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11)) eta11Form := by
    have hmem : CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11)) eta11Form ∈
        cuspFormCharSpace (N := 11) 2 (1 : (ZMod 11)ˣ →* ℂˣ) :=
      (mem_cuspFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
        rw [CuspForm.coe_restrict]
        exact SlashInvariantFormClass.slash_action_eq eta11Form γ hγ
    have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) Nat.prime_two hmem
    have hspan := TauTrack.BSDLadder.Newform11.charSpace_eq_smul_f11χ ⟨_, hTmem⟩
    have hTcoe := congrArg (fun x : cuspFormCharSpace (N := 11) 2 (1 : (ZMod 11)ˣ →* ℂˣ) ↦
      (x : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2)) hspan
    have ha2 : (qExpansion 1 (cuspFormCharSpaceOneEquiv 11 2 ⟨_, hTmem⟩)).coeff 1 = -2 := by
      have hrec :=
        qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
          2 Nat.prime_two (by decide : Nat.Coprime 2 11) (1 : (ZMod 11)ˣ →* ℂˣ) hmem 1
      have hcoe1 : (⇑(cuspFormCharSpaceOneEquiv 11 2 ⟨_, hTmem⟩) : ℍ → ℂ) =
          ⇑(heckeTCuspNat (N := 11) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩)
            (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11)) eta11Form)) :=
        coe_cuspFormCharSpaceOneEquiv_apply _
      have hcoe2 : (⇑(CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11)) eta11Form) :
          ℍ → ℂ) = ⇑eta11Form := _root_.CuspForm.coe_restrict _ _
      rw [hcoe1, heckeTCuspNat_def, hrec, hcoe2, TauTrack.newform11_spec 2, TauTrack.newform11_two]
      simp
    rw [ha2] at hTcoe
    ext τ
    have hτ := congrArg (fun F : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 ↦ F τ) hTcoe
    simpa [TauTrack.BSDLadder.Newform11.coe_f11χ] using hτ
  have hg := heckeTNat_correctedE2AtLevel (N := 11) ⟨11, by decide⟩ Nat.prime_two (by decide)
  have hcorr : ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11))
      (correctedE2 11) =
      ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 11))
        (correctedE2AtLevel 11 ⟨11, by decide⟩) := by
    ext z; simp
  rw [← hcorr] at hg
  have h0 := peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 11) (n := 2) 2
    (by decide) eta11Form (correctedE2 11) hf (by simpa using hg) (by norm_num [map_ofNat])
  rw [h0, mul_zero]

/-- `peterssonInnerCosetsMF cusp37b Brandt37.eis37 = 0`. -/
theorem peterssonInnerCosetsMF_cusp37b_eis37 :
    peterssonInnerCosetsMF TauTrack.LevelThirtySeven.cusp37b
      (TauTrack.GrossZagier.eis37 : ModularForm _ 2) = 0 := by
  rw [TauTrack.GrossZagier.eis37_eq, peterssonInnerCosetsMF_smul_right]
  have hf : heckeTCuspNat (N := 37) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩)
      (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 37)) TauTrack.LevelThirtySeven.cusp37b) =
      (0 : ℂ) • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 37))
        TauTrack.LevelThirtySeven.cusp37b := by
    simpa using TauTrack.GrossZagier.Gross37Twists.heckeT_two_cusp37b
  have hg := heckeTNat_correctedE2AtLevel (N := 37) ⟨37, by decide⟩ Nat.prime_two (by decide)
  have hcorr : ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 37))
      (correctedE2 37) =
      ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 37))
        (correctedE2AtLevel 37 ⟨37, by decide⟩) := by
    ext z; simp
  rw [← hcorr] at hg
  have h0 := peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 37) (n := 2) 2
    (by decide) TauTrack.LevelThirtySeven.cusp37b (correctedE2 37) hf (by simpa using hg) (by norm_num)
  rw [h0, mul_zero]

private theorem heckeTCuspNat_five_eta32 :
    heckeTCuspNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩)
        (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          TunnellQuaternions.eta32FormGamma0) =
      (-2 : ℂ) • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
        TunnellQuaternions.eta32FormGamma0 := by
  set F := CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
    TunnellQuaternions.eta32FormGamma0
  have hF : F ∈ cuspFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one TunnellQuaternions.eta32FormGamma0
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul Nat.prime_five (by decide) hF]
  intro m
  have hcoeff : ∀ k : ℕ, (qExpansion 1 F).coeff k =
      ((TauTrack.CMCurves.eta32Series.coeff k : ℤ) : ℂ) := fun k ↦ by
    have heq : (⇑F : ℍ → ℂ) = ⇑TunnellQuaternions.eta32FormGamma0 := rfl
    rw [← TunnellQuaternions.qExpansion_eta32FormGamma0_coeff k, heq]
  simp only [hcoeff, MonoidHom.one_apply, Units.val_one, one_mul,
    show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  have h5 : TauTrack.CMCurves.eta32Series.coeff 5 = -2 := by
    have h := TauTrack.CMCurves.coeff_eta32Series_prime (p := 5) (by decide) (m₀ := 1) (k := 1)
      (by norm_num) (by norm_num)
    linarith
  by_cases hm5 : 5 ∣ m
  · obtain ⟨k, rfl⟩ := hm5
    have hdiv : 5 * k / 5 = k := Nat.mul_div_right k (by norm_num)
    simp only [dvd_mul_right, hdiv, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp [TauTrack.BirchSwinnertonDyerCM.coeff_eta32Series_zero]
    · have hrec := TauTrack.BirchSwinnertonDyerCM.hecke32_prime_pow Nat.prime_five (by decide)
      have hord := Nat.ordProj_mul_ordCompl_eq_self k 5
      set e := k.factorization 5
      set r := k / 5 ^ e
      have hr_cop : Nat.Coprime 5 r :=
        Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (Nat.not_dvd_ordCompl (by decide) hk0)
      have hr_pow_cop : ∀ n : ℕ, Nat.Coprime (5 ^ n) r := fun n ↦ hr_cop.pow_left n
      have hk_eq : k = 5 ^ e * r := hord.symm
      have h5k_eq : 5 * k = 5 ^ (e + 1) * r := by rw [hk_eq]; ring
      have h25k_eq : 5 * (5 * k) = 5 ^ (e + 2) * r := by rw [hk_eq]; ring
      rw [h25k_eq, h5k_eq, hk_eq,
        TauTrack.BirchSwinnertonDyerCM.hecke32_mul (hr_pow_cop (e + 2)),
        TauTrack.BirchSwinnertonDyerCM.hecke32_mul (hr_pow_cop (e + 1)),
        TauTrack.BirchSwinnertonDyerCM.hecke32_mul (hr_pow_cop e),
        hrec e, h5]
      push_cast
      ring
  · have hcop : Nat.Coprime 5 m := Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hm5
    simp only [hm5, ↓reduceIte, sub_zero]
    rw [TauTrack.BirchSwinnertonDyerCM.hecke32_mul hcop, h5]
    push_cast
    ring

/-- `peterssonInnerCosetsMF eta32FormGamma0 TunnellQuaternions.eis32 = 0`. -/
theorem peterssonInnerCosetsMF_eta32_eis32 :
    peterssonInnerCosetsMF TunnellQuaternions.eta32FormGamma0
      (TunnellQuaternions.eis32 : ModularForm _ 2) = 0 := by
  rw [TunnellQuaternions.eis32_eq, TunnellQuaternions.eis32Explicit]
  simp only [peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right]
  have north (d : {d : ℕ // 1 < d ∧ d ∣ 32}) :
      peterssonInnerCosetsMF TunnellQuaternions.eta32FormGamma0
        (correctedE2AtLevel 32 d) = 0 :=
    peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 32) (n := 5) 2
      (by decide) TunnellQuaternions.eta32FormGamma0 (correctedE2AtLevel 32 d)
      heckeTCuspNat_five_eta32
      (by simpa using heckeTNat_correctedE2AtLevel (N := 32) d Nat.prime_five (by decide))
      (by norm_num [map_ofNat])
  simp only [north, mul_zero, add_zero]

/-! ### Orthogonality of `eta32FormGamma0` against all of `M₂(Γ₀(16))` -/

private theorem Gamma0_16_index : (Gamma0 16).index = 24 := by
  simpa using Gamma0_prime_power_index 2 Nat.prime_two 4 (by norm_num)

private theorem modForm16_eq_zero_of_coeff (g : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2)
    (h : ∀ i < 5, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_16_index]
  refine lt_of_lt_of_le (b := ((5 : ℕ) : ℕ∞)) ?_
    (PowerSeries.nat_le_order _ _ fun i hi ↦ by exact_mod_cast h i hi)
  exact_mod_cast (by decide : ((2 : ℤ) * (24 : ℤ)).toNat / 12 < 5)

private theorem isFundamentalDiscr_neg_four : Int.IsFundamentalDiscr (-4) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by decide, ?_, by decide⟩)
  rw [show (-4 : ℤ) / 4 = -1 by decide]
  exact isUnit_one.neg.squarefree

private noncomputable def chi4 : DirichletCharacter ℂ 4 :=
  chiD isFundamentalDiscr_neg_four

private theorem chi4_isPrimitive : chi4.IsPrimitive := by
  dsimp [chi4, chiD]
  have : NeZero (2 : ℂ) := ⟨by norm_num⟩
  exact TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) (D := -4)
    isFundamentalDiscr_neg_four

private theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := congrFun (congrArg DFunLike.coe h) (3 : ZMod 4)
  have hneg3 : chi4 (3 : ZMod 4) = -1 := by
    dsimp [chi4, chiD]
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have := TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_four_three
      isFundamentalDiscr_neg_four
    simpa using congrArg (Int.cast : ℤ → ℂ) this
  have h1 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  rw [hneg3, h1] at h3
  norm_num at h3

private theorem chi4_mul_chi4 : chi4 * chi4 = 1 := by
  dsimp [chi4, chiD]
  have hq := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic (R := ℂ)
    isFundamentalDiscr_neg_four
  ext a
  rcases hq (a : ZMod 4) with h0 | h1 | hneg
  · exact absurd h0 (Units.ne_zero ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-4)
      isFundamentalDiscr_neg_four).toUnitHom a))
  · simp [h1]
  · simp [hneg]

private theorem chi4_apply_two : chi4 2 = 0 := by
  dsimp [chi4, chiD]
  rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  have := TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_four_two
    isFundamentalDiscr_neg_four
  simpa using congrArg (Int.cast : ℤ → ℂ) this

private theorem chi4_apply_three : chi4 3 = -1 := by
  dsimp [chi4, chiD]
  rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  have := TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_four_three
    isFundamentalDiscr_neg_four
  simpa using congrArg (Int.cast : ℤ → ℂ) this

private theorem chi4_apply_five : chi4 5 = 1 := by
  have h51 : (5 : ZMod 4) = 1 := by decide
  rw [show (chi4 5 : ℂ) = chi4 (5 : ZMod 4) from rfl, h51, map_one]

private theorem chi4_neg_one : chi4 (-1) = -1 := by
  have h3 : (-1 : ZMod 4) = 3 := by decide
  rw [h3]
  exact chi4_apply_three

private noncomputable def e4_16_Gamma1 : ModularForm ((Gamma1 16).map (mapGL ℝ)) 2 :=
  normalizedCharG2MF chi4 chi4 (by decide : 4 * 4 ∣ 16)

private theorem e4_16_Gamma1_mem :
    e4_16_Gamma1 ∈ modFormCharSpace 2 (1 : (ZMod 16)ˣ →* ℂˣ) := by
  have h := normalizedCharG2MF_mem_modFormCharSpace chi4 chi4 (by decide : 4 * 4 ∣ 16)
  have htriv : (chi4.changeLevel (dvd_of_mul_right_dvd (by decide : 4 * 4 ∣ 16)) *
      chi4.changeLevel (dvd_of_mul_left_dvd (by decide : 4 * 4 ∣ 16))).toUnitHom = 1 := by
    ext a
    simp only [MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, MulChar.mul_apply,
      DirichletCharacter.changeLevel_apply_unitsMap, Units.val_one, MonoidHom.one_apply]
    rw [← MulChar.mul_apply, chi4_mul_chi4, MulChar.one_apply (Units.isUnit _)]
  rwa [htriv] at h

private noncomputable def e4_16 : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2 :=
  modFormCharSpaceOneEquiv 16 2 ⟨e4_16_Gamma1, e4_16_Gamma1_mem⟩

private theorem coe_e4_16 : (⇑e4_16 : ℍ → ℂ) = ⇑e4_16_Gamma1 :=
  coe_modFormCharSpaceOneEquiv_apply _

private noncomputable def basis16 : Fin 5 → ModularForm ((Gamma0 16).map (mapGL ℝ)) 2
  | 0 => correctedE2AtLevel 16 ⟨2, by decide⟩
  | 1 => correctedE2AtLevel 16 ⟨4, by decide⟩
  | 2 => correctedE2AtLevel 16 ⟨8, by decide⟩
  | 3 => correctedE2AtLevel 16 ⟨16, by decide⟩
  | 4 => e4_16

private theorem qExpansion_e4_16_coeff (n : ℕ) :
    (qExpansion 1 e4_16).coeff n = (qExpansion 1 e4_16_Gamma1).coeff n := by
  rw [coe_e4_16]

private theorem qExpansion_e4_16_Gamma1_coeff_zero :
    (qExpansion 1 e4_16_Gamma1).coeff 0 = 0 := by
  dsimp [e4_16_Gamma1]
  rw [qExpansion_normalizedCharG2MF_coeff_zero _ _ _ (Or.inl chi4_ne_one) chi4_isPrimitive]
  simp

private theorem qExpansion_e4_16_Gamma1_coeff_pos {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 e4_16_Gamma1).coeff n = chi4 n * ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := by
  dsimp [e4_16_Gamma1]
  rw [qExpansion_normalizedCharG2MF_coeff _ _ _ (Or.inl chi4_ne_one)
    (by rw [chi4_neg_one]; norm_num) chi4_isPrimitive hn,
    DirichletCharacter.twistedDivisorSum_apply]
  have hsum : ∑ d ∈ n.divisors, chi4 (n / d) * chi4 d * (d : ℂ) ^ 1 =
      ∑ d ∈ n.divisors, chi4 n * (d : ℂ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [pow_one, ← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel hdn]
  rw [hsum, ← Finset.mul_sum, ArithmeticFunction.sigma_apply]
  push_cast
  simp

private def basis16Entry : ℕ → ℕ → ℤ
  | 0, 0 => -1 | 0, 1 => -24 | 0, 2 => -24 | 0, 3 => -96 | 0, 4 => -24
  | 1, 0 => -3 | 1, 1 => -24 | 1, 2 => -72 | 1, 3 => -96 | 1, 4 => -72
  | 2, 0 => -7 | 2, 1 => -24 | 2, 2 => -72 | 2, 3 => -96 | 2, 4 => -168
  | 3, 0 => -15 | 3, 1 => -24 | 3, 2 => -72 | 3, 3 => -96 | 3, 4 => -168
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 0 | 4, 3 => -4 | 4, 4 => 0
  | _, _ => 0

private theorem basis16_coeff_eq (j i : Fin 5) :
    (qExpansion 1 (basis16 j)).coeff i = (basis16Entry j.1 i.1 : ℂ) := by
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hs4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  have hc (d : {d : ℕ // 1 < d ∧ d ∣ 16}) (k : ℕ) :
      (qExpansion 1 (correctedE2AtLevel 16 d)).coeff k =
        if k = 0 then 1 - (d.1 : ℂ) else
          -24 * ((ArithmeticFunction.sigma 1 k : ℂ) -
            if d.1 ∣ k then d.1 * (ArithmeticFunction.sigma 1 (k / d.1) : ℂ) else 0) :=
    qExpansion_coeff_correctedE2AtLevel 16 d k
  fin_cases j
  · dsimp [basis16]
    fin_cases i <;> rw [hc] <;> dsimp [basis16Entry] <;> simp only [hs1, hs2, hs3, hs4] <;> norm_num
  · dsimp [basis16]
    fin_cases i <;> rw [hc] <;> dsimp [basis16Entry] <;> simp only [hs1, hs2, hs3, hs4] <;> norm_num
  · dsimp [basis16]
    fin_cases i <;> rw [hc] <;> dsimp [basis16Entry] <;> simp only [hs1, hs2, hs3, hs4] <;> norm_num
  · dsimp [basis16]
    fin_cases i <;> rw [hc] <;> dsimp [basis16Entry] <;> simp only [hs1, hs2, hs3, hs4] <;> norm_num
  · dsimp [basis16]
    fin_cases i
    · rw [qExpansion_e4_16_coeff, qExpansion_e4_16_Gamma1_coeff_zero]
      simp [basis16Entry]
    · rw [qExpansion_e4_16_coeff, qExpansion_e4_16_Gamma1_coeff_pos (by decide : (1 : ℕ) ≠ 0)]
      simp [basis16Entry, hs1]
    · rw [qExpansion_e4_16_coeff, qExpansion_e4_16_Gamma1_coeff_pos (by decide : (2 : ℕ) ≠ 0),
        show ((2 : ℕ) : ZMod 4) = 2 from rfl, chi4_apply_two, zero_mul]
      simp [basis16Entry]
    · rw [qExpansion_e4_16_coeff, qExpansion_e4_16_Gamma1_coeff_pos (by decide : (3 : ℕ) ≠ 0),
        show ((3 : ℕ) : ZMod 4) = 3 from rfl, chi4_apply_three, hs3]
      simp [basis16Entry]
    · rw [qExpansion_e4_16_coeff, qExpansion_e4_16_Gamma1_coeff_pos (by decide : (4 : ℕ) ≠ 0)]
      have hchi4 : chi4 ((4 : ℕ) : ZMod 4) = 0 := by
        have h4 : ((4 : ℕ) : ZMod 4) = (2 : ZMod 4) * 2 := by decide
        rw [h4, map_mul, chi4_apply_two, zero_mul]
      rw [hchi4, zero_mul]
      simp [basis16Entry]

private noncomputable def coeff16 (m : ℕ) :
    ModularForm ((Gamma0 16).map (mapGL ℝ)) 2 →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff m
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 16) f g, map_add]
  map_smul' a f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 16) a f, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

private theorem exists_linear_comb_basis16 (g : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2) :
    ∃ c : Fin 5 → ℂ, g = ∑ j : Fin 5, c j • basis16 j := by
  let v : Fin 5 → ℂ := fun i ↦ coeff16 i g
  let S : ℂ := -(4 * v 1 + v 3) / 192
  let c₀ : ℂ := (v 2 + 72 * S) / 48
  let c₁ : ℂ := (v 4 + 168 * S - 144 * c₀) / 96
  let c₂ : ℂ := (v 0 + 15 * S - 14 * c₀ - 12 * c₁) / 8
  let c₃ : ℂ := S - c₀ - c₁ - c₂
  let c₄ : ℂ := v 1 + 24 * S
  let c : Fin 5 → ℂ := ![c₀, c₁, c₂, c₃, c₄]
  refine ⟨c, ?_⟩
  rw [← sub_eq_zero]
  apply modForm16_eq_zero_of_coeff
  intro i hi
  change coeff16 i (g - ∑ j : Fin 5, c j • basis16 j) = 0
  rw [map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  obtain ⟨i', hi'⟩ : ∃ i' : Fin 5, (i' : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
  have hsum : ∑ j : Fin 5, c j * coeff16 i (basis16 j) = v i' := by
    have hcoeff (j : Fin 5) : coeff16 i (basis16 j) = (basis16Entry j.1 i'.1 : ℂ) := by
      rw [← hi']
      exact basis16_coeff_eq j i'
    simp_rw [hcoeff]
    fin_cases i' <;>
      simp [Fin.sum_univ_five, c, c₀, c₁, c₂, c₃, c₄, S, basis16Entry] <;>
      ring
  rw [hsum, ← hi']
  simp [v]

private theorem heckeTNat_five_e4_16_restrict :
    heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩)
        (ModularForm.restrict
          (Subgroup.map_mono
            ((Gamma1_le_Gamma0 32).trans (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))))
          e4_16) =
      (6 : ℂ) • ModularForm.restrict
        (Subgroup.map_mono
          ((Gamma1_le_Gamma0 32).trans (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))))
        e4_16 := by
  set F : ModularForm ((Gamma1 32).map (mapGL ℝ)) 2 :=
    ModularForm.restrict
      (Subgroup.map_mono
        ((Gamma1_le_Gamma0 32).trans (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))) e4_16
  have hF : F ∈ modFormCharSpace 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    (mem_modFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
      rw [ModularForm.coe_restrict]
      exact SlashInvariantFormClass.slash_action_eq e4_16 γ
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)) hγ)
  rw [heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul Nat.prime_five (by decide) hF]
  intro m
  have hcoeff : ∀ k : ℕ, (qExpansion 1 F).coeff k = (qExpansion 1 e4_16_Gamma1).coeff k := fun k ↦ by
    have heq : (⇑F : ℍ → ℂ) = ⇑e4_16_Gamma1 := coe_e4_16
    rw [heq]
  simp only [hcoeff, MonoidHom.one_apply, Units.val_one, one_mul,
    show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [qExpansion_e4_16_Gamma1_coeff_zero]
  · have h5m : 5 * m ≠ 0 := mul_ne_zero (by decide) hm
    rw [qExpansion_e4_16_Gamma1_coeff_pos h5m, qExpansion_e4_16_Gamma1_coeff_pos hm]
    have hs := sigma_one_prime_mul_cast Nat.prime_five hm
    have h6 : ((5 + 1 : ℕ) : ℂ) = 6 := by norm_num
    rw [h6] at hs
    have hchi5m : chi4 ((5 * m : ℕ) : ZMod 4) = chi4 (m : ZMod 4) := by
      rw [Nat.cast_mul, map_mul]
      have h5 : chi4 ((5 : ℕ) : ZMod 4) = 1 := chi4_apply_five
      rw [h5, one_mul]
    by_cases hm5 : 5 ∣ m
    · have hm_5 : m / 5 ≠ 0 := by
        intro h0
        exact hm (by rw [← Nat.mul_div_cancel' hm5, h0, mul_zero])
      have hchi_div : chi4 ((m / 5 : ℕ) : ZMod 4) = chi4 (m : ZMod 4) := by
        have h5 : chi4 ((5 : ℕ) : ZMod 4) = 1 := chi4_apply_five
        conv_rhs => rw [← Nat.mul_div_cancel' hm5]
        rw [Nat.cast_mul, map_mul, h5, one_mul]
      simp only [hm5, ↓reduceIte] at hs ⊢
      rw [qExpansion_e4_16_Gamma1_coeff_pos hm_5, hchi5m, hchi_div]
      linear_combination (chi4 (m : ZMod 4)) * hs
    · simp only [hm5, ↓reduceIte, add_zero, sub_zero] at hs ⊢
      rw [hchi5m]
      linear_combination (chi4 (m : ZMod 4)) * hs

/-- Every modular form in `M₂(Γ₀(16))`, restricted to `Γ₀(32)`, is Petersson-orthogonal to
`eta32FormGamma0`. -/
theorem peterssonInnerCosetsMF_eta32_M2_16_eq_zero
    (g : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2) :
    peterssonInnerCosetsMF TunnellQuaternions.eta32FormGamma0
      (ModularForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
        g) = 0 := by
  obtain ⟨c, rfl⟩ := exists_linear_comb_basis16 g
  have hres_sum : ModularForm.restrict
      (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
      (∑ j : Fin 5, c j • basis16 j) =
      ∑ j : Fin 5, c j • ModularForm.restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 j) := by
    ext τ
    simp
  rw [hres_sum]
  induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on with
  | empty => simp [peterssonInnerCosetsMF_zero_right]
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, peterssonInnerCosetsMF_add_right, ih, add_zero,
      peterssonInnerCosetsMF_smul_right]
    suffices h0 : peterssonInnerCosetsMF TunnellQuaternions.eta32FormGamma0
        (ModularForm.restrict
          (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
          (basis16 j)) = 0 by
      rw [h0, mul_zero]
    refine peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 32) (n := 5) 2
      (by decide) TunnellQuaternions.eta32FormGamma0 _ heckeTCuspNat_five_eta32
      (β := 6) ?_ (by norm_num [map_ofNat])
    fin_cases j
    · change (heckeTNat 2 5) (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 0))) =
        (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 0))
      have h := heckeTNat_correctedE2AtLevel (N := 32) ⟨2, by decide⟩ Nat.prime_five (by decide)
      have heq : ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
            (basis16 0)) =
          ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
            (correctedE2AtLevel 32 ⟨2, by decide⟩) := by
        ext z; simp [basis16]
      rw [heq]
      simpa using h
    · change (heckeTNat 2 5) (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 1))) =
        (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 1))
      have h := heckeTNat_correctedE2AtLevel (N := 32) ⟨4, by decide⟩ Nat.prime_five (by decide)
      have heq : ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
            (basis16 1)) =
          ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
            (correctedE2AtLevel 32 ⟨4, by decide⟩) := by
        ext z; simp [basis16]
      rw [heq]
      simpa using h
    · change (heckeTNat 2 5) (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 2))) =
        (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 2))
      have h := heckeTNat_correctedE2AtLevel (N := 32) ⟨8, by decide⟩ Nat.prime_five (by decide)
      have heq : ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
            (basis16 2)) =
          ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
            (correctedE2AtLevel 32 ⟨8, by decide⟩) := by
        ext z; simp [basis16]
      rw [heq]
      simpa using h
    · change (heckeTNat 2 5) (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 3))) =
        (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32))) (basis16 3))
      have h := heckeTNat_correctedE2AtLevel (N := 32) ⟨16, by decide⟩ Nat.prime_five (by decide)
      have heq : ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
          (ModularForm.restrict
            (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 16 ∣ 32)))
            (basis16 3)) =
          ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
            (correctedE2AtLevel 32 ⟨16, by decide⟩) := by
        ext z; simp [basis16]
      rw [heq]
      simpa using h
    · exact heckeTNat_five_e4_16_restrict

end TauTrack.GrossZagier.GrossProjections
