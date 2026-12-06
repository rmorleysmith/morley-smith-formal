module

public import TauTrack.Systole.Saddle
import Mathlib.Tactic

/-!
# The local extrema of the systole: one maximum, no minimum

The systole of a flat torus of area `1`, as a function on the upper half-plane, has

* `not_isLocalMin_sys`: **no local minimum anywhere**. From any `τ ∈ 𝒟`, the path `t ↦ Re τ + i Im τ e^{t²}`
  stays in `𝒟` and `sys = 1/Im` strictly decreases along it; invariance carries this to every point of `ℍ`. The
  infimum `0` is approached only at the cusp (stage 5).
* `isLocalMax_sys_iff`: **a local maximum exactly on the orbit of `ρ`**. From any `τ ∈ 𝒟` other than the two
  corners `ρ`, `ρ + 1`, the path `t ↦ (Re τ ± t) + i Im τ e^{−t²/(2 (Im τ)²)}` (sign chosen to move away from
  `Re τ = 0`, or inward on the vertical sides) stays in `𝒟` for small `t > 0`, since
  `|w|² ≥ |τ|² + 2 (±Re τ) t`, and `sys` strictly increases along it.

With stage 3 (`not_isLocalMax_sys_I`, `not_isLocalMin_sys_I`) the square torus is the one other point where the
systole is not monotone in some direction in a smooth way; that `i` and the orbit of `ρ` are the only
*topological* critical points (and that `i` is a saddle only upstairs, regular on the coarse modular curve) is
checked by crossing counts in `scripts/numerics/systole_critical.py`.

* `isLocalMax_smul_iff`, `isLocalMin_smul_iff`: local extrema are `SL(2, ℤ)`-invariant (the action is by
  homeomorphisms and `sys` is invariant).

S45 stage 4 (`docs/batches/S45-progress.md`).
-/

@[expose] public section

namespace TauTrack.Systole

open UpperHalfPlane ModularGroup Complex Filter Topology
open scoped MatrixGroups Modular

theorem continuous_smul_SL (g : SL(2, ℤ)) : Continuous fun z : ℍ ↦ g • z := by
  have h : (fun z : ℍ ↦ g • z) = fun z ↦ (g : GL (Fin 2) ℝ) • z := funext fun z ↦ sl_moeb g z
  rw [h]
  exact continuous_const_smul _

theorem sys_comp_smul (g : SL(2, ℤ)) : (sys ∘ fun z : ℍ ↦ g • z) = sys :=
  funext fun z ↦ sys_smul g z

private theorem isLocalMax_of_smul (g : SL(2, ℤ)) {τ : ℍ} (h : IsLocalMax sys (g • τ)) :
    IsLocalMax sys τ := by
  have := h.comp_continuous (g := fun z : ℍ ↦ g • z) (continuous_smul_SL g).continuousAt
  rwa [sys_comp_smul] at this

private theorem isLocalMin_of_smul (g : SL(2, ℤ)) {τ : ℍ} (h : IsLocalMin sys (g • τ)) :
    IsLocalMin sys τ := by
  have := h.comp_continuous (g := fun z : ℍ ↦ g • z) (continuous_smul_SL g).continuousAt
  rwa [sys_comp_smul] at this

theorem isLocalMax_smul_iff (g : SL(2, ℤ)) (τ : ℍ) : IsLocalMax sys (g • τ) ↔ IsLocalMax sys τ := by
  refine ⟨isLocalMax_of_smul g, fun h ↦ isLocalMax_of_smul g⁻¹ ?_⟩
  rwa [inv_smul_smul]

theorem isLocalMin_smul_iff (g : SL(2, ℤ)) (τ : ℍ) : IsLocalMin sys (g • τ) ↔ IsLocalMin sys τ := by
  refine ⟨isLocalMin_of_smul g, fun h ↦ isLocalMin_of_smul g⁻¹ ?_⟩
  rwa [inv_smul_smul]

/-! ### Paths -/

/-- The path `t ↦ (Re τ + σ t) + i Im τ · e^{c t²}`. -/
noncomputable def bend (τ : ℍ) (σ c t : ℝ) : ℍ :=
  ⟨⟨τ.re + σ * t, τ.im * Real.exp (c * t ^ 2)⟩, mul_pos τ.im_pos (Real.exp_pos _)⟩

@[simp] theorem bend_re (τ : ℍ) (σ c t : ℝ) : (bend τ σ c t).re = τ.re + σ * t := rfl

@[simp] theorem bend_im (τ : ℍ) (σ c t : ℝ) : (bend τ σ c t).im = τ.im * Real.exp (c * t ^ 2) := rfl

theorem continuous_bend (τ : ℍ) (σ c : ℝ) : Continuous (bend τ σ c) := by
  have hf : Continuous fun t : ℝ ↦ (⟨τ.re + σ * t, τ.im * Real.exp (c * t ^ 2)⟩ : ℂ) := by
    have : (fun t : ℝ ↦ (⟨τ.re + σ * t, τ.im * Real.exp (c * t ^ 2)⟩ : ℂ)) =
        fun t ↦ ((τ.re + σ * t : ℝ) : ℂ) + ((τ.im * Real.exp (c * t ^ 2) : ℝ) : ℂ) * Complex.I :=
      funext fun t ↦ Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop
  exact hf.upperHalfPlaneMk _

theorem bend_zero (τ : ℍ) (σ c : ℝ) : bend τ σ c 0 = τ := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change τ.re + σ * 0 = τ.re
    ring
  · change τ.im * Real.exp (c * 0 ^ 2) = τ.im
    simp

theorem tendsto_bend (τ : ℍ) (σ c : ℝ) : Tendsto (bend τ σ c) (𝓝[>] 0) (𝓝 τ) := by
  have h := (continuous_bend τ σ c).tendsto 0
  rw [bend_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem normSq_bend (τ : ℍ) (σ c t : ℝ) :
    normSq (bend τ σ c t : ℂ) = (τ.re + σ * t) ^ 2 + τ.im ^ 2 * Real.exp (c * t ^ 2) ^ 2 := by
  rw [normSq_apply, coe_re, coe_im, bend_re, bend_im]
  ring

/-! ### No local minimum -/

/-- **The systole has no local minimum.** -/
theorem not_isLocalMin_sys (τ : ℍ) : ¬ IsLocalMin sys τ := by
  intro h
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  rw [← isLocalMin_smul_iff g] at h
  set w := g • τ with hw
  -- the path straight up from `w` stays in `𝒟`
  have hmem : ∀ t, bend w 0 1 t ∈ 𝒟 := by
    intro t
    refine ⟨?_, by simpa using hg.2⟩
    rw [normSq_bend]
    have h1 : 1 ≤ w.re * w.re + w.im * w.im := by simpa [normSq_apply] using hg.1
    have he : 1 ≤ Real.exp (1 * t ^ 2) := Real.one_le_exp (by positivity)
    have he2 : 1 ≤ Real.exp (1 * t ^ 2) ^ 2 := one_le_pow₀ he
    nlinarith [mul_le_mul_of_nonneg_left he2 (sq_nonneg w.im)]
  have hev := (tendsto_bend w 0 1).eventually h
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2⟩ := (hev.and hpos).exists
  rw [sys_eq_inv_im_of_mem_fd (hmem t), sys_eq_inv_im_of_mem_fd hg, bend_im] at ht1
  have hy := w.im_pos
  have he : 1 < Real.exp (1 * t ^ 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by have := ht2; positivity)
  rw [div_le_div_iff₀ hy (mul_pos hy (Real.exp_pos _))] at ht1
  nlinarith

/-! ### Local maxima -/

/-- From a point of `𝒟` other than the corners, a path along which `sys` strictly increases. -/
theorem frequently_lt_sys {w : ℍ} (hw : w ∈ 𝒟) (hc : ¬ (normSq (w : ℂ) = 1 ∧ |w.re| = 1 / 2)) :
    ∃ᶠ z in 𝓝 w, sys w < sys z := by
  have hy := w.im_pos
  have h1 : 1 ≤ w.re * w.re + w.im * w.im := by simpa [normSq_apply] using hw.1
  have hx := hw.2
  -- the direction: away from `Re = 0` inside the strip, inward on the sides
  set σ : ℝ := if |w.re| < 1 / 2 then (if 0 ≤ w.re then 1 else -1) else (if 0 ≤ w.re then -1 else 1)
    with hσ
  set c : ℝ := -1 / (2 * w.im ^ 2) with hcdef
  have hσ2 : σ ^ 2 = 1 := by simp only [hσ]; split_ifs <;> norm_num
  -- along the path: `Im` drops, `|·|² ≥ |w|² + 2σ Re w · t`
  have hlow : ∀ t, (w.re + σ * t) ^ 2 + w.im ^ 2 * Real.exp (c * t ^ 2) ^ 2 ≥
      w.re * w.re + w.im * w.im + 2 * σ * w.re * t := by
    intro t
    have he : Real.exp (c * t ^ 2) ^ 2 = Real.exp (-(t ^ 2 / w.im ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; rw [hcdef]; field_simp; ring
    have hb := Real.add_one_le_exp (-(t ^ 2 / w.im ^ 2))
    rw [he]
    have : w.im ^ 2 * (-(t ^ 2 / w.im ^ 2) + 1) = w.im ^ 2 - t ^ 2 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg w.im), hσ2]
  -- eventually (for small `t > 0`) the path is in `𝒟`
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), bend w σ c t ∈ 𝒟 := by
    by_cases hin : |w.re| < 1 / 2
    · have hre : ∀ᶠ t in 𝓝 (0 : ℝ), |w.re + σ * t| < 1 / 2 :=
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hin)
      have hsx : 0 ≤ σ * w.re := by
        simp only [hσ, hin, ite_true]; split_ifs with h0 <;> nlinarith
      filter_upwards [hre.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
      refine ⟨?_, ?_⟩
      · rw [normSq_bend]
        have := hlow t
        have : 0 ≤ 2 * σ * w.re * t := by nlinarith [Set.mem_Ioi.mp htpos]
        linarith
      · rw [bend_re]; exact ht.le
    · have hedge : |w.re| = 1 / 2 := le_antisymm hx (not_lt.mp hin)
      have hgt : 1 < w.re * w.re + w.im * w.im := by
        rcases h1.lt_or_eq with h | h
        · exact h
        · exact absurd ⟨by simpa [normSq_apply] using h.symm, hedge⟩ hc
      have hsx : σ * w.re = -(1 / 2) := by
        simp only [hσ, hin, ite_false]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hedge with h | h <;>
          · rw [h]; norm_num
      have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t < w.re * w.re + w.im * w.im - 1 ∧ t < 1 :=
        (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)).and
          (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num))
      filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
      have htp := Set.mem_Ioi.mp htpos
      refine ⟨?_, ?_⟩
      · rw [normSq_bend]
        have := hlow t
        nlinarith [ht.1]
      · rw [bend_re]
        -- moving inward from `Re = ±1/2` by `t < 1`
        have hre2 : (w.re + σ * t) ^ 2 ≤ (1 / 2) ^ 2 := by
          have : (w.re + σ * t) ^ 2 = w.re ^ 2 + 2 * (σ * w.re) * t + σ ^ 2 * t ^ 2 := by ring
          rw [this, hsx, hσ2]
          have : w.re ^ 2 = 1 / 4 := by
            have := sq_abs w.re; rw [hedge] at this; linarith
          nlinarith [ht.2]
        exact abs_le_of_sq_le_sq' hre2 (by norm_num) |>.elim (fun h1 h2 ↦ abs_le.mpr ⟨h1, h2⟩)
  -- along the path, `sys` is larger
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), sys w < sys (bend w σ c t) := by
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht htpos
    rw [sys_eq_inv_im_of_mem_fd ht, sys_eq_inv_im_of_mem_fd hw, bend_im]
    have htp := Set.mem_Ioi.mp htpos
    have hc0 : c * t ^ 2 < 0 := by
      rw [hcdef]
      have : 0 < t ^ 2 := by positivity
      have : 0 < 2 * w.im ^ 2 := by positivity
      have : -1 / (2 * w.im ^ 2) < 0 := div_neg_of_neg_of_pos (by norm_num) this
      nlinarith
    have he : Real.exp (c * t ^ 2) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 hc0
    rw [div_lt_div_iff₀ hy (mul_pos hy (Real.exp_pos _))]
    nlinarith [Real.exp_pos (c * t ^ 2)]
  exact (tendsto_bend w σ c).frequently hlt.frequently

/-- **The systole has a local maximum exactly on the orbit of `ρ`.** -/
theorem isLocalMax_sys_iff (τ : ℍ) : IsLocalMax sys τ ↔ ∃ g : SL(2, ℤ), g • τ = ρ := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
    rw [← isLocalMax_smul_iff g] at h
    by_cases hc : normSq ((g • τ : ℍ) : ℂ) = 1 ∧ |(g • τ).re| = 1 / 2
    · -- a corner: `Im = √3/2`, so `sys τ = 2/√3`
      have him : (g • τ).im = √3 / 2 := by
        have h2 : (g • τ).re * (g • τ).re + (g • τ).im * (g • τ).im = 1 := by
          simpa [normSq_apply] using hc.1
        have hr : (g • τ).re * (g • τ).re = 1 / 4 := by
          have := sq_abs (g • τ).re; rw [hc.2] at this; nlinarith
        have hy := (g • τ).im_pos
        have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs : 0 < √3 := by positivity
        nlinarith [sq_nonneg ((g • τ).im - √3 / 2), sq_nonneg ((g • τ).im + √3 / 2)]
      have hsys : sys τ = 2 / √3 := by
        rw [sys_eq_inv_im_smul hg, him]; field_simp
      exact (sys_eq_two_div_sqrt_three_iff τ).1 hsys
    · exfalso
      obtain ⟨z, hz1, hz2⟩ := ((frequently_lt_sys hg hc).and_eventually h).exists
      exact absurd hz2 (not_le.mpr hz1)
  · rintro ⟨g, hg⟩
    rw [← isLocalMax_smul_iff g, hg]
    exact isLocalMax_sys_rho

end TauTrack.Systole
