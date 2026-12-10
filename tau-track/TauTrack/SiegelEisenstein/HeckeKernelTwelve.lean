module

public import TauTrack.SiegelEisenstein.HeckeSpectral
public import TauTrack.RamanujanTau.Basic
public import TauTrack.RankinSelberg.SymSquarePeriods

/-!
# S5b at weight twelve: the constants of the kernel and of the weight-ten series

At weight twelve `S₁₂ = ℂΔ`, so S5b fixes the constants that S1–S2 left open.

* `heckeTCusp_discriminant`, `discriminant_coeff_real`: `Δ` is a Hecke eigenform with real (integer)
  coefficients `τ(n)` (from the corpus's `heckeTLevelOne_Δ₁₂`).
* `const_twelve`: `C₁₂ = π/(2⁹·11)`.
* `heckeKernel_twelve_const`, `heckeKernel_twelve_explicit`: **`K_{12,x²}(z, w) = c_x Δ(z)Δ(w)`,
  `c_x ⟨Δ, Δ⟩ = π/(2⁹·11) · Σ_{ge = |x|} μ(g) g^{−12} (e²)^{−11} τ(e²)`**, with the corpus's
  `⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)` (`RankinSelberg/SymSquarePeriods.lean`) and its positivity
  (`Haberland/Positivity.lean`). This is the script's `predicted_ratio`
  (`scripts/numerics/hecke_kernel_spectral.py`, items 1–2).
* `eigenAF_twelve`, `primAF_twelve`: the bracket is S6's `primAF F x` for the weight-twelve newform `F`.
* `heat_weight_ten_primAF`, `heat_weight_ten_symSq`: **the constant `A` of `heat_weight_ten`**,
  `ζ(10) ζ(18) · (∂²_τ/2 − (1/10)∂_z∂_w) Pl₁₀|_{τ=0} = 19π/(2⁸⟨Δ, Δ⟩) · L(Sym² Δ, 20) · Δ(z)Δ(w)`,
  from S6's `LSeries_primAF` at `s = −2` (the script's item 3, numerically `L(Sym² Δ, 20) = 0.998568…`).
  This is the `j = 1` case of the pullback shape: the τ² coefficient of the degree-two Plücker series of
  weight `k` sees the one critical value `L(Sym² f, 2k)`.

## Status (29 Nov 2026)

Done: both constants at weight twelve, with no inputs. The statements take a newform `F : Newform 1 12`
as an argument, as the corpus's `tendsto_LSeries_symSq_discriminant` does; TauCeti's eigenbasis gives one.
Open: the `j = 0` case (the weight-twelve series' `τ⁰` non-split part, `L(Sym² Δ, 22)`, the script's
item 4) needs the `τ⁰` analogue of `hasSum_heat_kernel`; higher weights need the general-weight step
(see `SiegelEisenstein/PeterssonHecke.lean`).
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups Nat ModularForm ComplexOrder

namespace TauTrack.Siegel


theorem heckeTCusp_discriminant (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 n CuspForm.discriminant =
      ((TauTrack.ramanujanTau n : ℤ) : ℂ) • CuspForm.discriminant := by
  ext z
  have := congrArg (fun F : ModularForm 𝒮ℒ 12 ↦ F z) (TauTrack.heckeTLevelOne_Δ₁₂ n)
  simp only [TauCeti.coe_heckeTLevelOne, TauTrack.coe_Δ₁₂, ModularForm.smul_apply] at this
  simp only [TauCeti.coe_heckeTCuspLevelOne, CuspForm.smul_apply, CuspForm.coe_discriminant]
  exact this

theorem discriminant_coeff_real (m : ℕ) :
    (starRingEnd ℂ) ((qExpansion 1 CuspForm.discriminant).coeff m) =
      (qExpansion 1 CuspForm.discriminant).coeff m := by
  rw [CuspForm.coe_discriminant, TauTrack.ramanujanTau_spec, map_intCast]

/-- The constant `C₁₂ = 2(−2πi)¹²Γ(11)/(11!(4π)¹¹) = π/(2⁹·11)`. -/
theorem const_twelve :
    2 * ((-2 * Real.pi * Complex.I) ^ (12 : ℕ) / ((12 : ℕ) - 1)!) *
      (((1 / (4 * Real.pi)) ^ (((12 : ℕ) : ℝ) - 1) * Real.Gamma (((12 : ℕ) : ℝ) - 1) : ℝ) : ℂ) =
      (Real.pi : ℂ) / (2 ^ 9 * 11) := by
  rw [Nat.cast_ofNat]
  have h11 : (12 : ℝ) - 1 = ((11 : ℕ) : ℝ) := by norm_num
  rw [h11, Real.rpow_natCast, show ((11 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  have hI : (-2 * (Real.pi : ℂ) * Complex.I) ^ 12 = 2 ^ 12 * (Real.pi : ℂ) ^ 12 := by
    rw [mul_pow, mul_pow, show Complex.I ^ 12 = (Complex.I ^ 4) ^ 3 by ring, Complex.I_pow_four]
    ring
  rw [hI]
  norm_num [Nat.factorial]
  field_simp
  ring


/-- **The constant of `K₁₂ = C Δ ⊗ Δ`** (`heckeKernel_twelve`), against the Petersson norm:
`C · ∫_{𝒟ᵒ} |Δ|² y¹² dμ = π/(2⁹·11) · Σ_{ge = |x|} μ(g) g^{−12} (e²)^{−11} τ(e²)`. -/
theorem heckeKernel_twelve_const {x : ℤ} (hx : x ≠ 0) {C : ℂ}
    (hC : ∀ z w : ℍ, heckeKernel 12 (x ^ 2) z w =
      C * ModularForm.discriminant z * ModularForm.discriminant w) :
    C * ∫ z in ModularGroup.fdo, ModularForm.discriminant z *
        (starRingEnd ℂ) (ModularForm.discriminant z) * ((z.im : ℂ)) ^ 12 =
      (Real.pi : ℂ) / (2 ^ 9 * 11) *
        ∑ p ∈ x.natAbs.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
          (p.1 : ℂ) ^ (-(12 : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (12 : ℤ)) *
            ((TauTrack.ramanujanTau (p.2 ^ 2) : ℤ) : ℂ) := by
  have h := petersson_heckeKernel_eigen (κ := 12) (by norm_num) hx CuspForm.discriminant
    discriminant_coeff_real (fun n ↦ ((TauTrack.ramanujanTau n : ℤ) : ℂ))
    (fun n _ ↦ heckeTCusp_discriminant n) UpperHalfPlane.I
  rw [const_twelve, CuspForm.coe_discriminant] at h
  have hL : (fun z : ℍ ↦ heckeKernel 12 (x ^ 2) z UpperHalfPlane.I *
      (starRingEnd ℂ) (ModularForm.discriminant z) * ((z.im : ℂ)) ^ 12) =
      fun z ↦ (C * ModularForm.discriminant UpperHalfPlane.I) * (ModularForm.discriminant z *
        (starRingEnd ℂ) (ModularForm.discriminant z) * ((z.im : ℂ)) ^ 12) := by
    funext z; rw [hC]; ring
  rw [hL, MeasureTheory.integral_const_mul] at h
  beta_reduce at h
  have hI := ModularForm.discriminant_ne_zero UpperHalfPlane.I
  apply mul_right_cancel₀ hI
  push_cast at h ⊢
  linear_combination h


theorem cuspDiscriminant_ne_zero : (CuspForm.discriminant : CuspForm 𝒮ℒ 12) ≠ 0 := fun h ↦
  ModularForm.discriminant_ne_zero UpperHalfPlane.I (by
    rw [← CuspForm.coe_discriminant, h]; rfl)

/-- The integral of `|Δ|² y¹²` over the open domain is TauCeti's Petersson norm `⟨Δ, Δ⟩`. -/
theorem integral_fdo_discriminant :
    ∫ z in ModularGroup.fdo, ModularForm.discriminant z *
        (starRingEnd ℂ) (ModularForm.discriminant z) * ((z.im : ℂ)) ^ 12 =
      UpperHalfPlane.peterssonInner 12 ModularGroup.fd CuspForm.discriminant
        CuspForm.discriminant := by
  rw [UpperHalfPlane.peterssonInner_def,
    MeasureTheory.setIntegral_congr_set ModularGroup.fd_ae_eq_fdo.symm]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [UpperHalfPlane.petersson, CuspForm.coe_discriminant]
  rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
  push_cast
  ring

/-- **The weight-twelve kernel, explicitly**: `K_{12,x²}(z, w) = c_x Δ(z) Δ(w)` with
`c_x · (225/2048) Λ(Δ, 2) Λ(Δ, 3) = π/(2⁹·11) · Σ_{ge = |x|} μ(g) g^{−12} (e²)^{−11} τ(e²)`. -/
theorem heckeKernel_twelve_explicit {x : ℤ} (hx : x ≠ 0) (z w : ℍ) :
    heckeKernel 12 (x ^ 2) z w =
      ((Real.pi : ℂ) / (2 ^ 9 * 11) *
        (∑ p ∈ x.natAbs.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
          (p.1 : ℂ) ^ (-(12 : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (12 : ℤ)) *
            ((TauTrack.ramanujanTau (p.2 ^ 2) : ℤ) : ℂ)) /
        (225 / 2048 * TauTrack.Cohomology.ΛΔ 2 * TauTrack.Cohomology.ΛΔ 3)) *
        ModularForm.discriminant z * ModularForm.discriminant w := by
  obtain ⟨C, hC⟩ := heckeKernel_twelve hx
  have h := heckeKernel_twelve_const hx hC
  rw [integral_fdo_discriminant, TauTrack.RankinSelberg.peterssonInner_discriminant] at h
  have hP : (225 / 2048 * TauTrack.Cohomology.ΛΔ 2 * TauTrack.Cohomology.ΛΔ 3 : ℂ) ≠ 0 := by
    rw [← TauTrack.RankinSelberg.peterssonInner_discriminant]
    exact (TauTrack.Haberland.peterssonInner_self_pos cuspDiscriminant_ne_zero).ne'
  rw [hC, eq_div_of_mul_eq hP h]



open TauCeti HeckeRing.GL2 in
theorem eigenAF_twelve (F : Newform 1 12) (n : ℕ) :
    TauTrack.RankinSelberg.eigenAF F n = ((TauTrack.ramanujanTau n : ℤ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [TauTrack.RankinSelberg.eigenAF_apply F hn, ← coe_levelOneNewformBasis_apply,
    TauTrack.RankinSelberg.levelOneNewformBasis_twelve, CuspForm.coe_discriminant,
    TauTrack.ramanujanTau_spec]

open TauCeti HeckeRing.GL2 in
/-- The primitive `x`-coefficient of S6 is the Möbius sum of S5b:
`primAF F x = Σ_{ge = x} μ(g) g^{−12} (e²)^{−11} τ(e²)`. -/
theorem primAF_twelve (F : Newform 1 12) (x : ℕ) :
    primAF F x = ∑ p ∈ x.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
      (p.1 : ℂ) ^ (-(12 : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (12 : ℤ)) *
        ((TauTrack.ramanujanTau (p.2 ^ 2) : ℤ) : ℂ) := by
  rw [primAF, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have h2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.pmul_apply, powC_apply h1, powC_apply h2,
    sqAF_apply, eigenAF_twelve, ArithmeticFunction.intCoe_apply]
  have e1 : (p.1 : ℂ) ^ (-((12 : ℤ) : ℂ)) = (p.1 : ℂ) ^ (-(12 : ℤ)) := by
    rw [← Complex.cpow_intCast]; push_cast; rfl
  have e2 : (p.2 : ℂ) ^ (2 - 2 * ((12 : ℤ) : ℂ)) = ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (12 : ℤ)) := by
    rw [show (2 - 2 * ((12 : ℤ) : ℂ)) = (((-22 : ℤ)) : ℂ) by push_cast; ring, Complex.cpow_intCast]
    push_cast
    rw [← zpow_natCast, ← _root_.zpow_mul]; norm_num
  rw [e1, e2]
  ring


open TauCeti HeckeRing.GL2 in
/-- **The corrected `τ²` coefficient of the weight-ten Plücker series, by its symmetric square**:
`(∂²_τ/2 − (1/10)∂_z∂_w) Pl₁₀|_{τ=0} = 19π/(2⁸⟨Δ, Δ⟩) · L(primAF, −2) · Δ(z)Δ(w)`, with
`⟨Δ, Δ⟩ = (225/2048)Λ(Δ, 2)Λ(Δ, 3)` and `L(primAF, −2) ζ(10) ζ(18) = L(Sym² Δ, 20)`
(`heat_weight_ten_symSq`). This is the constant `A` of `heat_weight_ten`. -/
theorem heat_weight_ten_primAF (F : Newform 1 12) (z w : ℍ) :
    deriv (deriv (fun τ ↦ holPl 10 z τ w)) 0 / 2 -
        (1 / 10) * deriv (fun z' ↦ deriv (fun w' ↦ holPl 10 z' 0 w') w) z =
      19 * Real.pi / (2 ^ 8 * (225 / 2048 * TauTrack.Cohomology.ΛΔ 2 * TauTrack.Cohomology.ΛΔ 3)) *
        LSeries (fun n ↦ primAF F n) (-2) *
          (ModularForm.discriminant z * ModularForm.discriminant w) := by
  have h := hasSum_heat_kernel (k := 10) (by norm_num) z w
  set g : ℤ → ℂ := fun x ↦ ((10 : ℕ) + 1 : ℂ) * (2 * (10 : ℕ) - 1) * (x : ℂ) ^ 2 *
    heckeKernel (10 + 2) (x ^ 2) z w with hg
  have heven : Function.Even g := fun x ↦ by simp [hg]
  rw [show (1 / ((10 : ℕ) : ℂ)) = 1 / 10 by norm_num] at h
  rw [← h.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat heven h.summable]
  set P : ℂ := 225 / 2048 * TauTrack.Cohomology.ΛΔ 2 * TauTrack.Cohomology.ΛΔ 3
  have hterm : ∀ n : ℕ+, g ((n : ℕ) : ℤ) = (209 * ((Real.pi : ℂ) / (2 ^ 9 * 11)) / P *
      (ModularForm.discriminant z * ModularForm.discriminant w)) *
        (((n : ℕ) : ℂ) ^ 2 * primAF F n) := by
    intro n
    have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    simp only [hg]
    rw [show (10 + 2 : ℕ) = 12 from rfl, heckeKernel_twelve_explicit hn, Int.natAbs_natCast,
      ← primAF_twelve]
    push_cast
    ring
  have h0 : g 0 = 0 := by simp [hg]
  rw [h0, zero_add, tsum_congr hterm, tsum_mul_left, tsum_pnat_sq_eq_LSeries, nsmul_eq_mul]
  push_cast
  ring

open TauCeti HeckeRing.GL2 in
/-- **`L(Sym² Δ, 20)` in the weight-ten Plücker series**:
`ζ(10) ζ(18) · (∂²_τ/2 − (1/10)∂_z∂_w) Pl₁₀|_{τ=0} = 19π/(2⁸⟨Δ, Δ⟩) · L(Sym² Δ, 20) · Δ(z)Δ(w)`. -/
theorem heat_weight_ten_symSq (F : Newform 1 12) (z w : ℍ) :
    riemannZeta 10 * riemannZeta 18 * (deriv (deriv (fun τ ↦ holPl 10 z τ w)) 0 / 2 -
        (1 / 10) * deriv (fun z' ↦ deriv (fun w' ↦ holPl 10 z' 0 w') w) z) =
      19 * Real.pi / (2 ^ 8 * (225 / 2048 * TauTrack.Cohomology.ΛΔ 2 * TauTrack.Cohomology.ΛΔ 3)) *
        LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) 20 *
          (ModularForm.discriminant z * ModularForm.discriminant w) := by
  have hL := LSeries_primAF (k := 12) (by norm_num) F (s := -2) (by norm_num)
  rw [heat_weight_ten_primAF F z w]
  have e1 : (-2 : ℂ) + ((12 : ℤ) : ℂ) = 10 := by push_cast; norm_num
  have e2 : 2 * (-2 : ℂ) + 2 * ((12 : ℤ) : ℂ) - 2 = 18 := by push_cast; norm_num
  have e3 : (-2 : ℂ) + 2 * ((12 : ℤ) : ℂ) - 2 = 20 := by push_cast; norm_num
  rw [e1, e2, e3] at hL
  rw [← hL]
  ring

end TauTrack.Siegel
