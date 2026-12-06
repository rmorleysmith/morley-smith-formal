module

public import TauTrack.Zeros.CoprimeEisenstein
public import TauTrack.Zeros.EisensteinFE
public import Mathlib.NumberTheory.Modular
import Mathlib.Tactic

/-!
# A uniform bound for `(σ − 1) E(z, σ)` on the fundamental domain

For `z` in the standard fundamental domain `𝒟` and `1 < σ ≤ 2`,

`(σ − 1) E(z, σ) ≤ C E(z, 3)`   (`exists_sub_one_mul_coprimeEisenstein_le`),

with `C` independent of `z` and `σ`, and `E` the coprime Eisenstein series. This is the
domination needed to let `σ → 1⁺` under the Rankin–Selberg integral.

The proof avoids the Fourier expansion:

* every term satisfies `|cz + d|² ≥ r(z)² max(|c|, |d|)² ≥ r₀² (c² + d²)/2` with `r₀ = r(½ + i√3/2)`
  (Mathlib's `summand_bound` and `r_lower_bound_on_verticalStrip`), so
  `E*(z, σ) ≤ (2y/r₀²)^σ E*(i, σ)` (`realEisenstein_le_I`);
* `(σ − 1) E*(i, σ)` is bounded on `(1, 2]`, since it extends continuously to `σ = 1` with value
  `π` (the residue, `tendsto_eisensteinCont_residue`) (`exists_bound_sub_one_mul_realEisenstein_I`);
* `E ≤ E*` (`E* = ζ(2σ) E`, `ζ(2σ) ≥ 1`), and `E(z, 3) ≥ y³` (the pair `(0, 1)`), with `y ≥ √3/2`
  on `𝒟`.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, the residue).
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries Filter Topology Set
open scoped MatrixGroups Real

namespace TauTrack.RankinSelberg

/-- The corner `½ + i√3/2` of the fundamental domain. -/
noncomputable def corner : ℍ := ⟨⟨1 / 2, √3 / 2⟩, by show (0 : ℝ) < √3 / 2; positivity⟩

/-- `r₀ = r(½ + i√3/2) > 0`. -/
noncomputable def r₀ : ℝ := r corner

theorem r₀_pos : 0 < r₀ := r_pos corner

theorem mem_verticalStrip_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    z ∈ verticalStrip (1 / 2) (√3 / 2) := by
  refine ⟨hz.2, ?_⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have hs : √3 / 2 = √(3 / 4) := by
    rw [Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs, Real.sqrt_le_left z.im_pos.le]
  linarith

theorem r₀_le_r {z : ℍ} (hz : z ∈ ModularGroup.fd) : r₀ ≤ r z :=
  r_lower_bound_on_verticalStrip z (by positivity) (mem_verticalStrip_of_mem_fd hz)

/-- `‖x‖^{−2σ} ≤ 2^σ (c² + d²)^{−σ}` for the sup norm. -/
theorem norm_rpow_le_sq_add_sq {σ : ℝ} (hσ : 0 < σ) (x : Fin 2 → ℤ) :
    ‖x‖ ^ (-(2 * σ)) ≤ 2 ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ) := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.zero_rpow (by linarith : -(2 * σ) ≠ 0), Real.zero_rpow (by linarith : -σ ≠ 0)]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h0 : |(x 0 : ℝ)| ≤ ‖x‖ := by
    have := norm_le_pi_norm x 0
    simpa [Int.norm_eq_abs] using this
  have h1 : |(x 1 : ℝ)| ≤ ‖x‖ := by
    have := norm_le_pi_norm x 1
    simpa [Int.norm_eq_abs] using this
  have hpos : 0 < (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
    by_contra h
    push Not at h
    apply hx
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply]
      have : (x 0 : ℝ) = 0 := by nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ)]
      exact_mod_cast this
    · simp only [Fin.mk_one, Pi.zero_apply]
      have : (x 1 : ℝ) = 0 := by nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ)]
      exact_mod_cast this
  have hle : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) / 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ), abs_nonneg (x 0 : ℝ), abs_nonneg (x 1 : ℝ)]
  have e1 : ‖x‖ ^ (-(2 * σ)) = (‖x‖ ^ 2) ^ (-σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    congr 1
    push_cast
    ring
  rw [e1]
  calc (‖x‖ ^ 2) ^ (-σ) ≤ (((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) / 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = 2 ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ) := by
        rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, inv_inv, mul_comm]

/-- **Termwise comparison with `z = i`** on the fundamental domain. -/
theorem epsteinTerm_le_I {σ : ℝ} (hσ : 0 < σ) {z : ℍ} (hz : z ∈ ModularGroup.fd)
    (x : Fin 2 → ℤ) :
    epsteinTerm σ z x ≤ (2 * z.im / r₀ ^ 2) ^ σ * epsteinTerm σ I x := by
  rw [epsteinTerm_I, epsteinTerm]
  have hb := summand_bound z (by linarith : (0 : ℝ) ≤ 2 * σ) x
  have hr : r z ^ (-(2 * σ)) ≤ r₀ ^ (-(2 * σ)) :=
    Real.rpow_le_rpow_of_nonpos r₀_pos (r₀_le_r hz) (by linarith)
  have hy : 0 ≤ z.im ^ σ := Real.rpow_nonneg z.im_pos.le _
  calc z.im ^ σ * ‖((x 0 : ℂ)) * z + (x 1 : ℂ)‖ ^ (-(2 * σ))
      ≤ z.im ^ σ * (r₀ ^ (-(2 * σ)) * (2 ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ))) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) hy
        exact mul_le_mul hr (norm_rpow_le_sq_add_sq hσ x) (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg r₀_pos.le _)
    _ = (2 * z.im / r₀ ^ 2) ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ) := by
        have h2 : (r₀ ^ 2) ^ σ = r₀ ^ (2 * σ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul r₀_pos.le]
        have hpos : 0 < r₀ ^ (2 * σ) := Real.rpow_pos_of_pos r₀_pos _
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) z.im_pos.le,
          h2, Real.rpow_neg r₀_pos.le]
        field_simp

/-- **`E*(z, σ) ≤ (2y/r₀²)^σ E*(i, σ)`** on the fundamental domain. -/
theorem realEisenstein_le_I {σ : ℝ} (hσ : 1 < σ) {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    realEisenstein σ z ≤ (2 * z.im / r₀ ^ 2) ^ σ * realEisenstein σ I := by
  rw [realEisenstein, realEisenstein, ← tsum_mul_left]
  exact (summable_epsteinTerm hσ z).tsum_le_tsum (epsteinTerm_le_I (by linarith) hz)
    ((summable_epsteinTerm hσ I).mul_left _)

/-- **`(σ − 1) E*(i, σ)` is bounded on `(1, 2]`**: it extends continuously to `[1, 2]` (the value at
`1` being the residue `π`). -/
theorem exists_bound_sub_one_mul_realEisenstein_I :
    ∃ M : ℝ, ∀ σ ∈ Ioc (1 : ℝ) 2, (σ - 1) * realEisenstein σ I ≤ M := by
  set g : ℂ → ℂ := fun s ↦ (s - 1) * eisensteinCont I s with hg
  set G : ℂ → ℂ := Function.update g 1 (π : ℂ) with hG
  have hcont : ContinuousOn (fun σ : ℝ ↦ G σ) (Icc 1 2) := by
    intro σ _
    suffices h : ContinuousAt G (σ : ℂ) from
      (h.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt).continuousWithinAt
    by_cases h1 : (σ : ℂ) = 1
    · rw [h1, hG]
      exact continuousAt_update_same.mpr (tendsto_eisensteinCont_residue I)
    · have hgc : ContinuousAt g σ :=
        ((continuousAt_id.sub continuousAt_const).mul
          (differentiableAt_eisensteinCont I h1).continuousAt)
      refine hgc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h1] with w hw
      rw [hG, Function.update_of_ne hw]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨M, fun σ hσ ↦ ?_⟩
  have h1 : (σ : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [hσ.1]
  have hval : G σ = (((σ - 1) * realEisenstein σ I : ℝ) : ℂ) := by
    rw [hG, Function.update_of_ne h1, hg]
    simp only
    rw [eisensteinCont_ofReal I hσ.1]
    push_cast
    ring
  have := hM σ ⟨hσ.1.le, hσ.2⟩
  rw [hval, Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- `E ≤ E*` (as `E* = ζ(2σ) E` with `ζ(2σ) ≥ 1`). -/
theorem coprimeEisenstein_le_realEisenstein {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    coprimeEisenstein σ z ≤ realEisenstein σ z := by
  rw [realEisenstein_eq_tsum_mul_coprimeEisenstein hσ z]
  have hE : 0 ≤ coprimeEisenstein σ z := tsum_nonneg fun x ↦ epsteinTerm_nonneg _ _ _
  have hz : 1 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)) := by
    have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(2 * σ)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have := hs.le_tsum 1 fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _
    simpa using this
  nlinarith

/-- `E(z, 3) ≥ y³`: the term of the pair `(0, 1)`. -/
theorem im_pow_three_le_coprimeEisenstein (z : ℍ) :
    z.im ^ (3 : ℝ) ≤ coprimeEisenstein 3 z := by
  have hmem : (![0, 1] : Fin 2 → ℤ) ∈ gammaSet 1 1 0 := by
    rw [gammaSet_one_mem_iff]
    simp
  have hsum : Summable fun x : gammaSet 1 1 0 ↦ epsteinTerm 3 z x :=
    (summable_epsteinTerm (by norm_num) z).subtype _
  have := hsum.le_tsum ⟨_, hmem⟩ fun j _ ↦ epsteinTerm_nonneg _ _ _
  refine le_trans (le_of_eq ?_) this
  simp [epsteinTerm]

theorem rpow_le_one_add_sq {b σ : ℝ} (hb : 0 ≤ b) (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    b ^ σ ≤ 1 + b ^ 2 := by
  rcases le_total b 1 with h | h
  · have := Real.rpow_le_one hb h hσ0
    nlinarith [sq_nonneg b]
  · have := Real.rpow_le_rpow_of_exponent_le h hσ2
    rw [Real.rpow_two] at this
    linarith

/-- **The domination**: there is `C` with `(σ − 1) E(z, σ) ≤ C E(z, 3)` for all `σ ∈ (1, 2]` and
`z ∈ 𝒟`. -/
theorem exists_sub_one_mul_coprimeEisenstein_le :
    ∃ C : ℝ, ∀ σ ∈ Ioc (1 : ℝ) 2, ∀ z ∈ ModularGroup.fd,
      (σ - 1) * coprimeEisenstein σ z ≤ C * coprimeEisenstein 3 z := by
  obtain ⟨M, hM⟩ := exists_bound_sub_one_mul_realEisenstein_I
  set M' := max M 0
  set y₀ : ℝ := √3 / 2
  have hy₀ : 0 < y₀ := by positivity
  set b₀ : ℝ := 2 / r₀ ^ 2
  have hb₀ : 0 < b₀ := by have := r₀_pos; positivity
  refine ⟨M' * (1 / y₀ ^ 3 + b₀ ^ 2 / y₀), fun σ hσ z hz ↦ ?_⟩
  have hy : y₀ ≤ z.im := (mem_verticalStrip_of_mem_fd hz).2
  have hyp : 0 < z.im := z.im_pos
  have hσ1 : 0 ≤ σ - 1 := by linarith [hσ.1]
  -- `(σ − 1) E(z, σ) ≤ (2y/r₀²)^σ M'`
  have h1 : (σ - 1) * coprimeEisenstein σ z ≤ (b₀ * z.im) ^ σ * M' := by
    calc (σ - 1) * coprimeEisenstein σ z ≤ (σ - 1) * realEisenstein σ z :=
          mul_le_mul_of_nonneg_left (coprimeEisenstein_le_realEisenstein hσ.1 z) hσ1
      _ ≤ (σ - 1) * ((2 * z.im / r₀ ^ 2) ^ σ * realEisenstein σ I) :=
          mul_le_mul_of_nonneg_left (realEisenstein_le_I hσ.1 hz) hσ1
      _ = (2 * z.im / r₀ ^ 2) ^ σ * ((σ - 1) * realEisenstein σ I) := by ring
      _ ≤ (2 * z.im / r₀ ^ 2) ^ σ * M' :=
          mul_le_mul_of_nonneg_left ((hM σ hσ).trans (le_max_left _ _))
            (Real.rpow_nonneg (by have := r₀_pos; positivity) _)
      _ = (b₀ * z.im) ^ σ * M' := by congr 2; ring
  -- `(b₀ y)^σ ≤ 1 + b₀² y² ≤ (1/y₀³ + b₀²/y₀) y³ ≤ (…) E(z, 3)`
  have h2 : (b₀ * z.im) ^ σ ≤ 1 + (b₀ * z.im) ^ 2 :=
    rpow_le_one_add_sq (by positivity) (by linarith [hσ.1]) hσ.2
  have h3 : 1 + (b₀ * z.im) ^ 2 ≤ (1 / y₀ ^ 3 + b₀ ^ 2 / y₀) * z.im ^ (3 : ℝ) := by
    rw [show z.im ^ (3 : ℝ) = z.im ^ (3 : ℕ) by norm_cast]
    have e1 : 1 ≤ z.im ^ 3 / y₀ ^ 3 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hy₀.le hy 3
    have e2 : z.im ^ 2 ≤ z.im ^ 3 / y₀ := by
      rw [le_div_iff₀ hy₀]
      nlinarith [sq_nonneg z.im]
    have : (1 / y₀ ^ 3 + b₀ ^ 2 / y₀) * z.im ^ 3 = z.im ^ 3 / y₀ ^ 3 + b₀ ^ 2 * (z.im ^ 3 / y₀) := by
      field_simp
    rw [this, mul_pow]
    nlinarith [sq_nonneg b₀]
  have h4 := im_pow_three_le_coprimeEisenstein z
  have hM' : 0 ≤ M' := le_max_right _ _
  calc (σ - 1) * coprimeEisenstein σ z ≤ (b₀ * z.im) ^ σ * M' := h1
    _ ≤ (1 + (b₀ * z.im) ^ 2) * M' := mul_le_mul_of_nonneg_right h2 hM'
    _ ≤ ((1 / y₀ ^ 3 + b₀ ^ 2 / y₀) * z.im ^ (3 : ℝ)) * M' := mul_le_mul_of_nonneg_right h3 hM'
    _ ≤ ((1 / y₀ ^ 3 + b₀ ^ 2 / y₀) * coprimeEisenstein 3 z) * M' := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hM'
    _ = M' * (1 / y₀ ^ 3 + b₀ ^ 2 / y₀) * coprimeEisenstein 3 z := by ring

end TauTrack.RankinSelberg
