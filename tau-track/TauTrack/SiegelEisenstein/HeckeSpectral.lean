module

public import TauTrack.SiegelEisenstein.PeterssonHecke
public import TauTrack.SiegelEisenstein.LagrangianSymSq
public import TauTrack.RankinSelberg.TwoForms

/-!
# S5b at every weight: the spectral expansion of the Hecke kernel and of the Plücker coefficient

For `κ > 6` and `x ≠ 0` (`heckeKernel_spectral`):

**`K_{κ,x²}(z, w) = C_κ Σ_F primAF F |x| · F(z) F(w)/⟨F, F⟩`**,

`F` over TauCeti's level-one newform basis (`levelOneNewformBasis`), `C_κ = 2(−2πi)^κΓ(κ − 1)/((κ − 1)!(4π)^{κ−1})`
and `primAF F |x| = Σ_{ge = |x|} μ(g) g^{−κ} (e²)^{1−κ} a_F(e²)` (S6's primitive coefficient, `primAF_eq`).
This is Zagier's expansion of his kernel `ω_n` (1977, §5), for the primitive kernel of the Plücker sum.

* `petersson_heckeKernel_newform`: S5b for a newform, from `petersson_heckeKernel_eigen` with the
  corpus's `conj_coeff_newform` (real coefficients) and TauCeti's `heckeTCuspLevelOne_levelOneNewformBasis`.
* `heckeKernel_spectral`: expand `K_{κ,x²}(·, w)` (`heckeCuspForm`) in the basis; the coefficients are
  read off with the corpus's orthogonality `peterssonInnerFd_levelOneNewformBasis_of_ne` and TauCeti's
  definiteness.
* `heat_spectral`: **the corrected `τ²` coefficient of the degree-two Plücker series of weight `k > 6`**,
  `ζ(k) ζ(2k − 2) · (∂²_τ/2 − (1/k)∂_z∂_w) Pl_k|_{τ=0} = Σ_F 2(k + 1)(2k − 1) C_{k+2} L(Sym² F, 2k)/⟨F, F⟩ · F(z) F(w)`,
  from `hasSum_heat_kernel`, the expansion, and S6's `LSeries_primAF` at `s = −2`. This is the cusp-form
  shape of Garrett's pullback formula (1984): the `τ²` coefficient sees the one critical value
  `L(Sym² F, 2k)`. At `k = 10`, `S₁₂ = ℂΔ`, it is `heat_weight_ten_symSq` (`SiegelEisenstein/HeckeKernelTwelve.lean`).

## Status (29 Nov 2026)

Done at every weight, no inputs. The `τ⁰` part (Garrett's formula itself, with `E_k ⊗ E_k` from the split
points and `L(Sym² F, 2k − 2)`) is `garrett_pullback` (`SiegelEisenstein/GarrettPullback.lean`). Open: the Siegel-modular reading (the pullback of the degree-two Eisenstein
series to `ℍ × ℍ`), which needs Siegel Eisenstein series of degree two as objects.
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups Nat ModularForm

namespace TauTrack.Siegel

open TauCeti HeckeRing.GL2 ArithmeticFunction

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-- S6's primitive coefficient at any weight: `primAF F x = Σ_{ge = x} μ(g) g^{−κ} (e²)^{1−κ} a(e²)`. -/
theorem primAF_eq {κ : ℕ} (F : Newform 1 (κ : ℤ)) (x : ℕ) :
    primAF F x = ∑ p ∈ x.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
      (p.1 : ℂ) ^ (-(κ : ℤ)) * ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (κ : ℤ)) *
        TauTrack.RankinSelberg.eigenAF F (p.2 ^ 2) := by
  rw [primAF, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have h2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.pmul_apply, powC_apply h1, powC_apply h2,
    sqAF_apply, ArithmeticFunction.intCoe_apply]
  have e1 : (p.1 : ℂ) ^ (-(((κ : ℤ) : ℂ))) = (p.1 : ℂ) ^ (-(κ : ℤ)) := by
    rw [← Complex.cpow_intCast]; push_cast; rfl
  have e2 : (p.2 : ℂ) ^ (2 - 2 * (((κ : ℤ) : ℂ))) = ((p.2 ^ 2 : ℕ) : ℂ) ^ (1 - (κ : ℤ)) := by
    rw [show (2 - 2 * (((κ : ℤ) : ℂ))) = (((2 * (1 - (κ : ℤ)) : ℤ)) : ℂ) by push_cast; ring,
      Complex.cpow_intCast]
    push_cast
    rw [← zpow_natCast, ← _root_.zpow_mul]; norm_num
  rw [e1, e2]
  ring

/-- **S5b for a newform**: `∫_{𝒟ᵒ} K_{κ,x²}(z, w) \overline{F(z)} y^κ dμ = C_κ primAF F |x| · F(w)`. -/
theorem petersson_heckeKernel_newform {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    (F : Newform 1 (κ : ℤ)) (w : ℍ) :
    ∫ z in ModularGroup.fdo, heckeKernel κ (x ^ 2) z w *
        (starRingEnd ℂ) (levelOneNewformBasis κ F z) * ((z.im : ℂ)) ^ κ =
      2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) *
        primAF F x.natAbs * levelOneNewformBasis κ F w := by
  have hq : qExpansion 1 (levelOneNewformBasis κ F) = qExpansion 1 F.toCuspForm := by
    rw [coe_levelOneNewformBasis_apply]
  have hreal : ∀ m, (starRingEnd ℂ) ((qExpansion 1 (levelOneNewformBasis κ F)).coeff m) =
      (qExpansion 1 (levelOneNewformBasis κ F)).coeff m := fun m ↦ by
    rw [hq]; exact TauTrack.RankinSelberg.conj_coeff_newform F m
  rw [petersson_heckeKernel_eigen hκ hx _ hreal (fun n ↦ (qExpansion 1 F.toCuspForm).coeff n)
    (fun n _ ↦ heckeTCuspLevelOne_levelOneNewformBasis κ n F) w, primAF_eq]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
  rw [TauTrack.RankinSelberg.eigenAF_apply F (pow_ne_zero 2 h2)]

theorem peterssonInnerFd_sum_right {k : ℤ} {ι : Type*} (s : Finset ι) (f : CuspForm 𝒮ℒ k)
    (g : ι → CuspForm 𝒮ℒ k) :
    CuspForm.peterssonInnerFd f (∑ i ∈ s, g i) = ∑ i ∈ s, CuspForm.peterssonInnerFd f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CuspForm.peterssonInnerFd_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CuspForm.peterssonInnerFd_add_right, ih]


theorem cuspForm_sum_apply {k : ℤ} {ι : Type*} (s : Finset ι) (g : ι → CuspForm 𝒮ℒ k) (z : ℍ) :
    (∑ i ∈ s, g i) z = ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CuspForm.add_apply, ih]

/-- **The spectral expansion of the primitive Hecke kernel** (Zagier 1977, §5, for `ω_n`): for `κ > 6`
and `x ≠ 0`,
`K_{κ,x²}(z, w) = C_κ Σ_F primAF F |x| · F(z) F(w)/⟨F, F⟩`,
`F` over TauCeti's level-one newform basis, `C_κ = 2(−2πi)^κΓ(κ − 1)/((κ − 1)!(4π)^{κ−1})`, and
`primAF F |x| = Σ_{ge = |x|} μ(g) g^{−κ} (e²)^{1−κ} a_F(e²)` (S6's primitive coefficient). -/
theorem heckeKernel_spectral {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0)
    [Fintype (Newform 1 (κ : ℤ))] (z w : ℍ) :
    heckeKernel κ (x ^ 2) z w = ∑ F : Newform 1 (κ : ℤ),
      2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
        (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ) *
        primAF F x.natAbs / CuspForm.peterssonInnerFd (levelOneNewformBasis κ F)
          (levelOneNewformBasis κ F) *
        levelOneNewformBasis κ F z * levelOneNewformBasis κ F w := by
  set b := levelOneNewformBasis (κ : ℤ)
  set G := heckeCuspForm hκ hx w
  set C : ℂ := 2 * ((-2 * Real.pi * Complex.I) ^ κ / (κ - 1)!) *
    (((1 / (4 * Real.pi)) ^ ((κ : ℝ) - 1) * Real.Gamma ((κ : ℝ) - 1) : ℝ) : ℂ)
  have hrep := b.sum_repr G
  have hpair : ∀ F, CuspForm.peterssonInnerFd (b F) G = C * primAF F x.natAbs * b F w := by
    intro F
    rw [← petersson_heckeKernel_newform hκ hx F w, CuspForm.peterssonInnerFd_def,
      UpperHalfPlane.peterssonInner_def, MeasureTheory.setIntegral_congr_set ModularGroup.fd_ae_eq_fdo]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [UpperHalfPlane.petersson, G, heckeCuspForm_apply]
    push_cast
    simp only [zpow_natCast]
    ring
  have hcoef : ∀ F, b.repr G F * CuspForm.peterssonInnerFd (b F) (b F) =
      CuspForm.peterssonInnerFd (b F) G := by
    intro F
    conv_rhs => rw [← hrep]
    rw [peterssonInnerFd_sum_right, Finset.sum_eq_single F]
    · rw [CuspForm.peterssonInnerFd_smul_right]
    · intro F' _ hF'
      rw [CuspForm.peterssonInnerFd_smul_right,
        TauTrack.RankinSelberg.peterssonInnerFd_levelOneNewformBasis_of_ne hF', mul_zero]
    · simp
  have hne : ∀ F, CuspForm.peterssonInnerFd (b F) (b F) ≠ 0 := fun F h ↦
    b.ne_zero F (CuspForm.peterssonInnerFd_definite _ h)
  have hz := congrArg (fun H : CuspForm 𝒮ℒ (κ : ℤ) ↦ H z) hrep
  rw [← heckeCuspForm_apply hκ hx z w, ← hz]
  rw [cuspForm_sum_apply]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [CuspForm.smul_apply, smul_eq_mul, eq_div_of_mul_eq (hne F) ((hcoef F).trans (hpair F))]
  ring


theorem LSeriesSummable_primAF {k : ℤ} (hk : 0 < k) (F : Newform 1 k) {s : ℂ}
    (hs : 2 - (k : ℝ) < s.re) : LSeriesSummable (fun n ↦ primAF F n) s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : (k : ℝ) < (s + 2 * k - 2).re := by simp; linarith
  have h1 : 1 < (s - -(k : ℂ)).re := by simp; linarith
  have s1 : LSeriesSummable (fun n ↦ pmul μC (powC (-(k : ℂ))) n) s := by
    rw [LSeriesSummable_pmul_powC]
    exact (LSeriesSummable_moebius_iff.mpr h1).congr fun n ↦ by simp [intCoe_apply]
  have s2 : LSeriesSummable (fun n ↦ pmul (sqAF F) (powC (2 - 2 * (k : ℂ))) n) s := by
    rw [LSeriesSummable_pmul_powC, show s - (2 - 2 * (k : ℂ)) = s + 2 * k - 2 by ring]
    exact LSeriesSummable_sqAF hk F hu
  exact LSeriesSummable_mul s1 s2

/-- `Σ_{n ≥ 1} n² a(n) = L(a, −2)`. -/
theorem tsum_pnat_sq_eq_LSeries (a : ℕ → ℂ) :
    ∑' n : ℕ+, ((n : ℕ) : ℂ) ^ 2 * a n = LSeries a (-2) := by
  rw [LSeries, ← (Function.Injective.tsum_eq PNat.coe_injective (f := LSeries.term a (-2))
    fun n hn ↦ ⟨⟨n, Nat.pos_of_ne_zero fun h ↦ hn (by simp [h])⟩, rfl⟩)]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero n.ne_zero, Complex.cpow_neg, div_inv_eq_mul,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  ring

theorem summable_pnat_sq {a : ℕ → ℂ} (h : LSeriesSummable a (-2)) :
    Summable fun n : ℕ+ ↦ ((n : ℕ) : ℂ) ^ 2 * a n := by
  refine (h.comp_injective PNat.coe_injective).congr fun n ↦ ?_
  simp only [Function.comp, LSeries.term_of_ne_zero n.ne_zero, Complex.cpow_neg, div_inv_eq_mul,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  ring

/-- **The corrected `τ²` coefficient of the degree-two Plücker series at every weight**, by the
symmetric squares of the level-one newforms of weight `k + 2` (the cusp-form shape of Garrett's
pullback formula): for `k > 6`,
`ζ(k) ζ(2k − 2) · (∂²_τ/2 − (1/k)∂_z∂_w) Pl_k|_{τ=0}
  = Σ_F 2(k + 1)(2k − 1) C_{k+2} L(Sym² F, 2k)/⟨F, F⟩ · F(z) F(w)`. -/
theorem heat_spectral {k : ℕ} (hk : 6 < k) [Fintype (Newform 1 ((k + 2 : ℕ) : ℤ))] (z w : ℍ) :
    riemannZeta k * riemannZeta (2 * k - 2) *
      (deriv (deriv (fun τ ↦ holPl k z τ w)) 0 / 2 -
        (1 / k) * deriv (fun z' ↦ deriv (fun w' ↦ holPl k z' 0 w') w) z) =
      ∑ F : Newform 1 ((k + 2 : ℕ) : ℤ),
        2 * (((k : ℂ) + 1) * (2 * k - 1)) *
        (2 * ((-2 * Real.pi * Complex.I) ^ (k + 2) / (k + 2 - 1)!) *
          (((1 / (4 * Real.pi)) ^ (((k + 2 : ℕ) : ℝ) - 1) *
            Real.Gamma (((k + 2 : ℕ) : ℝ) - 1) : ℝ) : ℂ)) *
        LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k) /
          CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F) *
        levelOneNewformBasis _ F z * levelOneNewformBasis _ F w := by
  have h := hasSum_heat_kernel hk z w
  set g : ℤ → ℂ := fun x ↦ ((k : ℂ) + 1) * (2 * k - 1) * (x : ℂ) ^ 2 *
    heckeKernel (k + 2) (x ^ 2) z w with hg
  have heven : Function.Even g := fun x ↦ by simp [hg]
  rw [← h.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat heven h.summable]
  set C : ℂ := 2 * ((-2 * Real.pi * Complex.I) ^ (k + 2) / (k + 2 - 1)!) *
    (((1 / (4 * Real.pi)) ^ (((k + 2 : ℕ) : ℝ) - 1) * Real.Gamma (((k + 2 : ℕ) : ℝ) - 1) : ℝ) : ℂ)
  set b := levelOneNewformBasis (((k + 2 : ℕ) : ℤ))
  set c : Newform 1 ((k + 2 : ℕ) : ℤ) → ℂ := fun F ↦ ((k : ℂ) + 1) * (2 * k - 1) * C /
    CuspForm.peterssonInnerFd (b F) (b F) * b F z * b F w
  have hterm : ∀ n : ℕ+, g ((n : ℕ) : ℤ) =
      ∑ F, c F * (((n : ℕ) : ℂ) ^ 2 * primAF F n) := by
    intro n
    have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    simp only [hg]
    rw [heckeKernel_spectral (κ := k + 2) (by omega) hn, Int.natAbs_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [c, Int.cast_natCast]
    ring
  have h0 : g 0 = 0 := by simp [hg]
  have hk0 : (0 : ℤ) < ((k + 2 : ℕ) : ℤ) := by omega
  have hsF : ∀ F : Newform 1 ((k + 2 : ℕ) : ℤ),
      Summable fun n : ℕ+ ↦ c F * (((n : ℕ) : ℂ) ^ 2 * primAF F n) := fun F ↦
    (summable_pnat_sq (LSeriesSummable_primAF hk0 F (by push_cast; norm_num; linarith))).mul_left _
  rw [h0, zero_add, tsum_congr hterm, Summable.tsum_finsetSum fun F _ ↦ hsF F, nsmul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [tsum_mul_left, tsum_pnat_sq_eq_LSeries]
  have hL := LSeries_primAF hk0 F (s := -2) (by push_cast; norm_num; linarith)
  have e1 : (-2 : ℂ) + (((k + 2 : ℕ) : ℤ) : ℂ) = k := by push_cast; ring
  have e2 : 2 * (-2 : ℂ) + 2 * (((k + 2 : ℕ) : ℤ) : ℂ) - 2 = 2 * k - 2 := by push_cast; ring
  have e3 : (-2 : ℂ) + 2 * (((k + 2 : ℕ) : ℤ) : ℂ) - 2 = 2 * k := by push_cast; ring
  rw [e1, e2, e3] at hL
  rw [← hL]
  simp only [c]
  push_cast
  ring

end TauTrack.Siegel
