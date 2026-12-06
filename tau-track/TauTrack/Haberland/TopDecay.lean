module

public import TauTrack.Haberland.BoundaryGreen
import Mathlib.Tactic

/-!
# The top edge vanishes at the cusp

For level-one cusp forms `f`, `g` of weight `w + 2`, the boundary form `G = −Φ_f ḡ` tends to `0`
at `i∞` (`tendsto_boundaryG`): `Φ_f` grows at most like `yʷ`, because

`Φ_f(z) = ∑ⱼ (w choose j) (−1)ʲ (z̄ − z)^{w−j} e_j(z)`   (`Phi_eq_sum_rayEichler`)

with `|z̄ − z| = 2y` and the Eichler integrals `e_j` bounded at `i∞`, while `g` decays like
`e^{−2πy}`. Hence the integral of `G dz̄` along the top edge of the truncated fundamental domain
tends to `0` as the truncation height `T → ∞` (`tendsto_topIntegral`). This is the boundary
term at the puncture of S34(a): it vanishes for cusp forms.

The bound on the `e_j` is TauCeti's `isZeroAtImInfty_eichlerIntegral`; the decay of `g` is Mathlib's
`CuspFormClass.exp_decay_atImInfty`.

Batch S34(c) (`docs/ROADMAP.md`, `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex MvPolynomial MulOpposite OnePoint Matrix.SpecialLinearGroup ModularGroup Set Filter
  Asymptotics MeasureTheory
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate Topology Real Nat Interval

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-- `Φ_f` through the Eichler integrals `e_j`. -/
theorem Phi_eq_sum_rayEichler (f : CuspForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    Phi w f z = ∑ j ∈ Finset.range (w + 1),
      (w.choose j : ℂ) * (-1) ^ j * (conj z - z) ^ (w - j) * rayEichler f j z := by
  have h1 : Phi w f z = eichlerFunctional w f z (linearFormPow ℂ w (conj z) 1) := by
    rw [Phi, eichlerForm, eval_binaryFormDual]
    rfl
  rw [h1, eichlerFunctional_eq_integral f one_pos one_mem_strictPeriods_SL hz]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      periodIntegrand f (linearFormPow ℂ w (conj z) 1) (ofComplex (z + t * I)) * I =
        ∑ j ∈ Finset.range (w + 1), (w.choose j : ℂ) * (-1) ^ j * (conj z - z) ^ (w - j) *
          (f (ofComplex (z + t * I)) * (t * I) ^ j * I) := by
    intro t ht
    rw [periodIntegrand_apply, coe_ofComplex_ray hz ht, coe_linearFormPow]
    simp only [map_pow, map_sub, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply,
      one_mul, mul_one]
    rw [show conj z - (z + t * I) = -(t * I) + (conj z - z) by ring, add_pow, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ fun j _ ↦
    (integrableOn_rayEichler f one_pos one_mem_strictPeriods_SL j hz).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, rayEichler]

theorem norm_conj_sub_self (z : ℂ) : ‖conj z - z‖ = 2 * |z.im| := by
  have h : conj z - z = ((-2 * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
    ring
  rw [h, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

/-- The Eichler integrals are bounded at `i∞`. -/
theorem eventually_norm_rayEichler_le (f : CuspForm 𝒮ℒ k) (j : ℕ) :
    ∀ᶠ τ : ℍ in atImInfty, ‖rayEichler f j τ‖ ≤ ‖(j ! / (-2 * π * I) ^ (j + 1) : ℂ)‖ := by
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hE := (isZeroAtImInfty_eichlerIntegral one_pos hper (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) j)
  have h1 : ∀ᶠ τ : ℍ in atImInfty, ‖eichlerIntegral 1 (j + 1) f τ‖ ≤ 1 := by
    have h := hE.norm
    rw [norm_zero] at h
    exact h.eventually (ge_mem_nhds one_pos)
  filter_upwards [h1] with τ hτ
  rw [rayEichler_eq f one_pos one_mem_strictPeriods_SL j τ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hτ

/-- **`Φ_f` grows at most like `yʷ` at `i∞`.** -/
theorem isBigO_Phi (f : CuspForm 𝒮ℒ k) :
    (fun τ : ℍ ↦ Phi w f τ) =O[atImInfty] fun τ ↦ τ.im ^ w := by
  have him : ∀ᶠ τ : ℍ in atImInfty, 1 ≤ τ.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  set C : ℕ → ℝ := fun j ↦ (w.choose j : ℝ) * 2 ^ w * ‖(j ! / (-2 * π * I) ^ (j + 1) : ℂ)‖
  refine IsBigO.of_bound (∑ j ∈ Finset.range (w + 1), C j) ?_
  have hE : ∀ᶠ τ : ℍ in atImInfty, ∀ j ∈ Finset.range (w + 1),
      ‖rayEichler f j τ‖ ≤ ‖(j ! / (-2 * π * I) ^ (j + 1) : ℂ)‖ :=
    (Finset.eventually_all _).mpr fun j _ ↦ eventually_norm_rayEichler_le f j
  filter_upwards [him, hE] with τ h1 h2
  have hpos : 0 ≤ τ.im := τ.im_pos.le
  have hterm : ∀ j ∈ Finset.range (w + 1),
      ‖(w.choose j : ℂ) * (-1) ^ j * (conj (τ : ℂ) - τ) ^ (w - j) * rayEichler f j τ‖ ≤
        C j * τ.im ^ w := by
    intro j hj
    have hn : ‖(w.choose j : ℂ) * (-1) ^ j * (conj (τ : ℂ) - τ) ^ (w - j) * rayEichler f j τ‖ =
        (w.choose j : ℝ) * (2 * τ.im) ^ (w - j) * ‖rayEichler f j τ‖ := by
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_conj_sub_self,
        UpperHalfPlane.coe_im, abs_of_pos τ.im_pos, Complex.norm_natCast]
    have h3 : (2 * τ.im) ^ (w - j) ≤ 2 ^ w * τ.im ^ w := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le w j))
        (pow_le_pow_right₀ h1 (Nat.sub_le w j)) (pow_nonneg hpos _) (by positivity)
    have hc : (0 : ℝ) ≤ w.choose j := Nat.cast_nonneg _
    rw [hn]
    calc (w.choose j : ℝ) * (2 * τ.im) ^ (w - j) * ‖rayEichler f j τ‖
        ≤ (w.choose j : ℝ) * (2 ^ w * τ.im ^ w) * ‖(j ! / (-2 * π * I) ^ (j + 1) : ℂ)‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hc) (h2 j hj) (norm_nonneg _)
            (by positivity)
      _ = C j * τ.im ^ w := by simp only [C]; ring
  rw [Phi_eq_sum_rayEichler f τ.im_pos, Real.norm_of_nonneg (pow_nonneg hpos w), Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)

/-- `yʷ e^{−2πy} → 0` at `i∞`. -/
theorem tendsto_im_pow_mul_exp (w : ℕ) :
    Tendsto (fun τ : ℍ ↦ τ.im ^ w * Real.exp (-2 * π * τ.im / 1)) atImInfty (𝓝 0) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hlim : Tendsto (fun τ : ℍ ↦ 2 * π * τ.im) atImInfty atTop :=
    tendsto_comap.const_mul_atTop h2π
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero w).comp hlim
  have h' := h.const_mul ((2 * π) ^ w)⁻¹
  rw [mul_zero] at h'
  refine h'.congr fun τ ↦ ?_
  simp only [Function.comp_apply, mul_pow]
  field_simp

/-- **The boundary form vanishes at `i∞`.** -/
theorem tendsto_boundaryG (f g : CuspForm 𝒮ℒ k) :
    Tendsto (fun τ : ℍ ↦ boundaryG w f g τ) atImInfty (𝓝 0) := by
  have hg := CuspFormClass.exp_decay_atImInfty g one_pos one_mem_strictPeriods_SL
  have hgc : (fun τ : ℍ ↦ conj (g τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-2 * π * τ.im / 1) :=
    (hg.norm_left.congr_left fun τ ↦ (Complex.norm_conj (g τ)).symm).of_norm_left
  have hG : (fun τ : ℍ ↦ boundaryG w f g τ) =O[atImInfty]
      fun τ ↦ τ.im ^ w * Real.exp (-2 * π * τ.im / 1) := by
    have h := ((isBigO_Phi (w := w) f).neg_left).mul hgc
    refine h.congr_left fun τ ↦ ?_
    simp [boundaryG, ofComplex_apply]
  exact hG.trans_tendsto (tendsto_im_pow_mul_exp w)

/-- **The top edge tends to `0`** as the truncation height goes to `∞`, for any `G` that tends
to `0` at `i∞`. -/
theorem tendsto_topEdge {G : ℂ → ℂ} (hG : Tendsto (fun τ : ℍ ↦ G τ) atImInfty (𝓝 0)) :
    Tendsto (topEdge G) atTop (𝓝 0) := by
  -- a bound for the factor `1 − i h'(u)` on `[−1/2, 1/2]`
  have hd : ContinuousOn (fun u : ℝ ↦ (1 - ((deriv arcHeight u : ℝ) : ℂ) * I))
      (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    continuousOn_const.sub ((continuous_ofReal.comp_continuousOn fun u hu ↦
      (hasDerivAt_deriv_arcHeight (sq_lt_one_of_mem_Icc hu)).continuousAt.continuousWithinAt).mul
      continuousOn_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM' : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hsmall := hG.eventually
    (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos two_pos hM')))
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hsmall
  refine ⟨max A 0, fun T hT ↦ ?_⟩
  rw [dist_zero_right, topEdge]
  have hbound : ∀ u ∈ Ι (-(1 / 2) : ℝ) (1 / 2),
      ‖(1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        G (u + (arcHeight u + T) * I)‖ ≤ max M 1 * (ε / (2 * max M 1)) := by
    intro u hu
    rw [uIoc_of_le (by norm_num)] at hu
    have hu' : u ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨hu.1.le, hu.2⟩
    have hpos : 0 < arcHeight u + T :=
      add_pos_of_pos_of_nonneg (arcHeight_pos (sq_lt_one_of_mem_Icc hu'))
        ((le_max_right A 0).trans hT)
    set τ : ℍ := ⟨u + (arcHeight u + T) * I, by simpa using hpos⟩
    have hτ : A ≤ τ.im := by
      show A ≤ ((u : ℂ) + ((arcHeight u : ℂ) + (T : ℂ)) * I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.add_re,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      linarith [(le_max_left A 0).trans hT, (arcHeight_pos (sq_lt_one_of_mem_Icc hu')).le]
    have h1 := hA τ hτ
    simp only [dist_zero_right] at h1
    rw [norm_mul]
    exact mul_le_mul ((hM u hu').trans (le_max_left M 1)) h1.le (norm_nonneg _) hM'.le
  calc ‖∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) *
        G (u + (arcHeight u + T) * I)‖
      ≤ max M 1 * (ε / (2 * max M 1)) * |1 / 2 - (-(1 / 2) : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε / 2 := by
        rw [show |1 / 2 - (-(1 / 2) : ℝ)| = 1 by norm_num]
        field_simp
    _ < ε := half_lt_self hε

/-- **The top edge tends to `0`** for the boundary form `G = −Φ_f ḡ`. -/
theorem tendsto_topIntegral (f g : CuspForm 𝒮ℒ k) :
    Tendsto (topIntegral w f g) atTop (𝓝 0) :=
  tendsto_topEdge (tendsto_boundaryG f g)

end TauTrack.Haberland
