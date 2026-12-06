module

public import TauTrack.Zeros.EisensteinTheta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Tactic

/-!
# Continuation and functional equation of the real-analytic Eisenstein series

For `z` in the upper half-plane and complex `s` with `Re s > 1`,

  `E*(z, s) = ∑_{(c, d) ≠ (0, 0)} Q_z(c, d)^{−s}`,   `Q_z(c, d) = |c z + d|²/y`

(`eisensteinSeriesC`; for real `s` it is `realEisenstein`, `eisensteinSeriesC_ofReal`).

* `mellin_epsteinTheta_sub_one`: **`∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt = π^{−s} Γ(s) E*(z, s)`** for
  `Re s > 1`.
* `eisensteinFEPair z`: the theta function `Θ_z`, with `Θ_z(1/t) = t Θ_z(t)` and exponential
  decay of `Θ_z − 1`, as an instance of Mathlib's `WeakFEPair` (weight `1`, root number `1`,
  constant terms `1`).
* `completedEisenstein z s`: **the completed Eisenstein series `Λ(z, s)`**, defined for every `s`;
  `completedEisenstein_eq`: `Λ(z, s) = π^{−s} Γ(s) E*(z, s)` for `Re s > 1`.
* `completedEisenstein_one_sub`: **the functional equation `Λ(z, 1 − s) = Λ(z, s)`**.
* `completedEisenstein₀`, `differentiable_completedEisenstein₀`,
  `completedEisenstein_eq_sub`: `Λ(z, s) + 1/s + 1/(1 − s)` is entire.
* `completedEisenstein_smul`: `Λ(γ z, s) = Λ(z, s)` for `γ ∈ SL(2, ℤ)` and every `s`.
* `eisensteinCont z s`: **the continuation of `E*(z, s)`** to `ℂ`;
  `eisensteinCont_eq`: it is the series for `Re s > 1`; `eisensteinCont_ofReal`: it is
  `realEisenstein` for real `s > 1`; `differentiableAt_eisensteinCont`: holomorphic for `s ≠ 1`;
  `completedEisenstein_eq_cont`: `Λ(z, s) = π^{−s} Γ(s) E*(z, s)` away from the poles of `Γ`.
* `tendsto_eisensteinCont_residue`: **the residue at `s = 1` is `π`**, for every `z`.
* `eisensteinCont_zero`: **`E*(z, 0) = −1`**, for every `z`.

The proof is Riemann's second proof of the functional equation of `ζ`, with the theta function
of the binary form `Q_z` in place of Jacobi's; Mathlib's `WeakFEPair` carries out the splitting
of the Mellin integral at `t = 1`. No Bessel function is used.

Batch S27(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries Filter Asymptotics Set
open scoped Real Topology

namespace TauTrack

/-! ## The series for complex `s` -/

/-- The Eisenstein series `E*(z, s) = ∑_{(c, d) ≠ 0} (|c z + d|²/y)^{−s}` for complex `s`
(convergent for `Re s > 1`). -/
noncomputable def eisensteinSeriesC (z : ℍ) (s : ℂ) : ℂ :=
  ∑' x : Fin 2 → ℤ, (if x = 0 then 0 else 1) / (epsteinForm z x : ℂ) ^ s

theorem epsteinTerm_zero_vec {s : ℝ} (hs : s ≠ 0) (z : ℍ) : epsteinTerm s z 0 = 0 := by
  have h : -(2 * s) ≠ 0 := by simpa using hs
  simp [epsteinTerm, Real.zero_rpow h]

/-- For real `s ≠ 0` the complex series is the real one. -/
theorem eisensteinSeriesC_ofReal {s : ℝ} (hs : s ≠ 0) (z : ℍ) :
    eisensteinSeriesC z s = (realEisenstein s z : ℂ) := by
  unfold eisensteinSeriesC realEisenstein
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x = 0
  · simp [hx, epsteinTerm_zero_vec hs]
  · rw [epsteinTerm_eq_rpow, Real.rpow_neg (epsteinForm_nonneg z x), Complex.ofReal_inv,
      Complex.ofReal_cpow (epsteinForm_nonneg z x)]
    simp [hx]

/-- **The Mellin transform of `Θ_z − 1` is `π^{−s} Γ(s) E*(z, s)`** for `Re s > 1`. -/
theorem mellin_epsteinTheta_sub_one (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => (epsteinTheta z t : ℂ) - 1) s =
      (π : ℂ) ^ (-s) * Complex.Gamma s * eisensteinSeriesC z s := by
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun x : Fin 2 → ℤ =>
      (if x = 0 then (0 : ℂ) else 1) * Real.exp (-π * epsteinForm z x * t))
      ((epsteinTheta z t : ℂ) - 1) := by
    intro t ht
    have h := Complex.hasSum_ofReal.mpr (hasSum_epsteinTheta_sub_one z ht)
    have e : (fun x : Fin 2 → ℤ =>
        (((if x = 0 then (0 : ℝ) else 1) * Real.exp (-π * epsteinForm z x * t) : ℝ) : ℂ)) =
        fun x => (if x = 0 then (0 : ℂ) else 1) * Real.exp (-π * epsteinForm z x * t) := by
      funext x
      by_cases hx : x = 0 <;> simp [hx]
    rw [e] at h
    simpa using h
  have hsum : Summable fun x : Fin 2 → ℤ =>
      ‖(if x = 0 then (0 : ℂ) else 1)‖ / epsteinForm z x ^ s.re := by
    refine (summable_epsteinTerm hs z).congr fun x => ?_
    by_cases hx : x = 0
    · simp [hx, epsteinTerm_zero_vec (by linarith : s.re ≠ 0)]
    · rw [epsteinTerm_eq_rpow, Real.rpow_neg (epsteinForm_nonneg z x)]
      simp [hx]
  have hq : ∀ x : Fin 2 → ℤ, (if x = 0 then (0 : ℂ) else 1) = 0 ∨ 0 < epsteinForm z x := by
    intro x
    by_cases hx : x = 0
    · exact Or.inl (by simp [hx])
    · exact Or.inr (epsteinForm_pos z hx)
  have h := hasSum_mellin_pi_mul hq (by linarith) hF hsum
  rw [← h.tsum_eq, eisensteinSeriesC, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  ring

/-! ## The functional equation -/

theorem isBigO_epsteinTheta_sub_one (z : ℍ) (e : ℝ) :
    (fun t : ℝ => (epsteinTheta z t : ℂ) - 1) =O[atTop] (· ^ e) := by
  have hm : 0 < π * (r z ^ 2 / z.im) :=
    mul_pos Real.pi_pos (div_pos (pow_pos (r_pos z) 2) z.im_pos)
  have h1 : (fun t : ℝ => (epsteinTheta z t : ℂ) - 1) =O[atTop]
      fun t => Real.exp (-(π * (r z ^ 2 / z.im)) * t) := by
    refine IsBigO.of_bound (Real.exp (π * (r z ^ 2 / z.im)) * (epsteinTheta z 1 - 1)) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h0 := epsteinTheta_sub_one_nonneg z (one_pos.trans_le ht)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (epsteinTheta_sub_one_le z ht).trans (le_of_eq ?_)
    rw [mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hm e).isBigO

/-- The theta function `Θ_z` as a pair for Mathlib's abstract functional equation: weight `1`,
root number `1`, constant terms `1`. -/
noncomputable def eisensteinFEPair (z : ℍ) : WeakFEPair ℂ where
  f := fun t => (epsteinTheta z t : ℂ)
  g := fun t => (epsteinTheta z t : ℂ)
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_epsteinTheta z)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_epsteinTheta z)).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by
    rw [epsteinTheta_inv z hx, Real.rpow_one]
    simp
  hf_top := isBigO_epsteinTheta_sub_one z
  hg_top := isBigO_epsteinTheta_sub_one z

theorem eisensteinFEPair_symm (z : ℍ) : (eisensteinFEPair z).symm = eisensteinFEPair z := by
  unfold WeakFEPair.symm eisensteinFEPair
  congr 1
  simp

theorem eisensteinFEPair_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    eisensteinFEPair (γ • z) = eisensteinFEPair z := by
  unfold eisensteinFEPair
  congr 1 <;> rw [epsteinTheta_smul]

/-- **The completed Eisenstein series** `Λ(z, s)`, equal to `π^{−s} Γ(s) E*(z, s)` for
`Re s > 1` and defined for every `s` (with the value of Mathlib's convention at the poles
`s = 0, 1`). -/
noncomputable def completedEisenstein (z : ℍ) (s : ℂ) : ℂ := (eisensteinFEPair z).Λ s

/-- The entire function `Λ(z, s) + 1/s + 1/(1 − s)`. -/
noncomputable def completedEisenstein₀ (z : ℍ) (s : ℂ) : ℂ := (eisensteinFEPair z).Λ₀ s

/-- **`Λ(z, s) = π^{−s} Γ(s) E*(z, s)` for `Re s > 1`.** -/
theorem completedEisenstein_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completedEisenstein z s = (π : ℂ) ^ (-s) * Complex.Gamma s * eisensteinSeriesC z s := by
  have h := ((eisensteinFEPair z).hasMellin (s := s) hs).2
  rw [← mellin_epsteinTheta_sub_one z hs]
  exact h.symm

/-- **The functional equation `Λ(z, 1 − s) = Λ(z, s)`.** -/
theorem completedEisenstein_one_sub (z : ℍ) (s : ℂ) :
    completedEisenstein z (1 - s) = completedEisenstein z s := by
  have h := (eisensteinFEPair z).functional_equation s
  have hk : (eisensteinFEPair z).k = 1 := rfl
  have hε : (eisensteinFEPair z).ε = 1 := rfl
  rw [eisensteinFEPair_symm, hk, hε, one_smul, Complex.ofReal_one] at h
  exact h

theorem differentiable_completedEisenstein₀ (z : ℍ) :
    Differentiable ℂ (completedEisenstein₀ z) :=
  (eisensteinFEPair z).differentiable_Λ₀

theorem completedEisenstein_eq_sub (z : ℍ) (s : ℂ) :
    completedEisenstein z s = completedEisenstein₀ z s - 1 / s - 1 / (1 - s) := by
  change (eisensteinFEPair z).Λ₀ s - (1 / s) • (1 : ℂ) -
    ((1 : ℂ) / (((1 : ℝ) : ℂ) - s)) • (1 : ℂ) = _
  simp [completedEisenstein₀]

theorem completedEisenstein₀_one_sub (z : ℍ) (s : ℂ) :
    completedEisenstein₀ z (1 - s) = completedEisenstein₀ z s := by
  have h := completedEisenstein_one_sub z s
  rw [completedEisenstein_eq_sub, completedEisenstein_eq_sub] at h
  have e : (1 : ℂ) - (1 - s) = s := by ring
  rw [e] at h
  linear_combination h

/-- `Λ(z, s)` is holomorphic away from `s = 0, 1`. -/
theorem differentiableAt_completedEisenstein (z : ℍ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (completedEisenstein z) s :=
  (eisensteinFEPair z).differentiableAt_Λ (Or.inl hs0)
    (Or.inl (by simpa [eisensteinFEPair] using hs1))

/-- `Λ(γ z, s) = Λ(z, s)` for `γ ∈ SL(2, ℤ)`, for every `s`. -/
theorem completedEisenstein_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) (s : ℂ) :
    completedEisenstein (γ • z) s = completedEisenstein z s := by
  unfold completedEisenstein
  rw [eisensteinFEPair_smul]

theorem completedEisenstein₀_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) (s : ℂ) :
    completedEisenstein₀ (γ • z) s = completedEisenstein₀ z s := by
  unfold completedEisenstein₀
  rw [eisensteinFEPair_smul]

/-- The residue of `Λ(z, s)` at `s = 1` is `1`. -/
theorem tendsto_completedEisenstein_residue_one (z : ℍ) :
    Tendsto (fun s : ℂ => (s - 1) * completedEisenstein z s) (𝓝[≠] 1) (𝓝 1) := by
  have h := (eisensteinFEPair z).Λ_residue_k
  have hk : (eisensteinFEPair z).k = 1 := rfl
  have hε : (eisensteinFEPair z).ε = 1 := rfl
  have hg : (eisensteinFEPair z).g₀ = 1 := rfl
  rw [hk, hε, hg, Complex.ofReal_one, one_smul] at h
  exact h

/-- The residue of `Λ(z, s)` at `s = 0` is `−1`. -/
theorem tendsto_completedEisenstein_residue_zero (z : ℍ) :
    Tendsto (fun s : ℂ => s * completedEisenstein z s) (𝓝[≠] 0) (𝓝 (-1)) :=
  (eisensteinFEPair z).Λ_residue_zero

/-! ## The continuation of `E*(z, s)` -/

/-- **The continuation of `E*(z, s)` to the complex plane**:
`π^s (Λ₀(z, s)/Γ(s) − 1/Γ(s + 1) − 1/((1 − s) Γ(s)))`, which is `π^s Λ(z, s)/Γ(s)` for `s ≠ 0`
(`1/Γ` is entire). -/
noncomputable def eisensteinCont (z : ℍ) (s : ℂ) : ℂ :=
  (π : ℂ) ^ s * (completedEisenstein₀ z s * (Complex.Gamma s)⁻¹ - (Complex.Gamma (s + 1))⁻¹ -
    (1 - s)⁻¹ * (Complex.Gamma s)⁻¹)

theorem pi_cpow_mul_neg (s : ℂ) : (π : ℂ) ^ s * (π : ℂ) ^ (-s) = 1 := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), add_neg_cancel,
    Complex.cpow_zero]

/-- `E*(z, s) = π^s Λ(z, s)/Γ(s)` for `s ≠ 0`. -/
theorem eisensteinCont_eq_completed (z : ℍ) {s : ℂ} (hs : s ≠ 0) :
    eisensteinCont z s = (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completedEisenstein z s := by
  rw [eisensteinCont, completedEisenstein_eq_sub, Complex.Gamma_add_one s hs, mul_inv]
  field_simp

/-- **`Λ(z, s) = π^{−s} Γ(s) E*(z, s)`** whenever `s` is not a pole of `Γ`. -/
theorem completedEisenstein_eq_cont (z : ℍ) {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    completedEisenstein z s = (π : ℂ) ^ (-s) * Complex.Gamma s * eisensteinCont z s := by
  have h0 : s ≠ 0 := by simpa using hs 0
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  rw [eisensteinCont_eq_completed z h0]
  have h := pi_cpow_mul_neg s
  calc completedEisenstein z s
      = ((π : ℂ) ^ s * (π : ℂ) ^ (-s)) * (Complex.Gamma s * (Complex.Gamma s)⁻¹) *
          completedEisenstein z s := by rw [h, mul_inv_cancel₀ hΓ, one_mul, one_mul]
    _ = _ := by ring

/-- **The continuation is the series for `Re s > 1`.** -/
theorem eisensteinCont_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    eisensteinCont z s = eisensteinSeriesC z s := by
  have h0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  rw [eisensteinCont_eq_completed z h0, completedEisenstein_eq z hs]
  have h := pi_cpow_mul_neg s
  calc (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        ((π : ℂ) ^ (-s) * Complex.Gamma s * eisensteinSeriesC z s)
      = ((π : ℂ) ^ s * (π : ℂ) ^ (-s)) * (Complex.Gamma s * (Complex.Gamma s)⁻¹) *
          eisensteinSeriesC z s := by ring
    _ = _ := by rw [h, mul_inv_cancel₀ hΓ, one_mul, one_mul]

/-- For real `s > 1` the continuation is `realEisenstein`. -/
theorem eisensteinCont_ofReal (z : ℍ) {s : ℝ} (hs : 1 < s) :
    eisensteinCont z s = (realEisenstein s z : ℂ) := by
  rw [eisensteinCont_eq z (by simpa using hs), eisensteinSeriesC_ofReal (by linarith)]

/-- **`E*(z, s)` is holomorphic for `s ≠ 1`.** -/
theorem differentiableAt_eisensteinCont (z : ℍ) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (eisensteinCont z) s := by
  have hπ : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ s) s :=
    (differentiableAt_id).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hΓ : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s :=
    Complex.differentiable_one_div_Gamma s
  have hΓ1 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) s := by
    have hadd : DifferentiableAt ℂ (fun s : ℂ => s + 1) s := differentiableAt_id.add_const 1
    exact DifferentiableAt.comp (g := fun s : ℂ => (Complex.Gamma s)⁻¹) s
      (Complex.differentiable_one_div_Gamma (s + 1)) hadd
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (1 - s)⁻¹) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).inv (sub_ne_zero.mpr (Ne.symm hs))
  exact hπ.mul ((((differentiable_completedEisenstein₀ z s).mul hΓ).sub hΓ1).sub (h1.mul hΓ))

/-- `E*(γ z, s) = E*(z, s)` for `γ ∈ SL(2, ℤ)`, for every `s`. -/
theorem eisensteinCont_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) (s : ℂ) :
    eisensteinCont (γ • z) s = eisensteinCont z s := by
  unfold eisensteinCont
  rw [completedEisenstein₀_smul]

/-- **`E*(z, 0) = −1`** for every `z`. -/
theorem eisensteinCont_zero (z : ℍ) : eisensteinCont z 0 = -1 := by
  simp [eisensteinCont, Complex.Gamma_zero, Complex.Gamma_one]

/-- **The residue of `E*(z, s)` at `s = 1` is `π`**, for every `z`. -/
theorem tendsto_eisensteinCont_residue (z : ℍ) :
    Tendsto (fun s : ℂ => (s - 1) * eisensteinCont z s) (𝓝[≠] 1) (𝓝 π) := by
  -- away from `s = 1` the function is `π^s ((s − 1)(Λ₀/Γ − 1/Γ(s + 1)) + 1/Γ(s))`
  set F : ℂ → ℂ := fun s => (π : ℂ) ^ s *
    ((s - 1) * (completedEisenstein₀ z s * (Complex.Gamma s)⁻¹ - (Complex.Gamma (s + 1))⁻¹) +
      (Complex.Gamma s)⁻¹) with hF
  have hcont : Continuous F := by
    have hπ : Continuous fun s : ℂ => (π : ℂ) ^ s :=
      continuous_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hΓ : Continuous fun s : ℂ => (Complex.Gamma s)⁻¹ :=
      Complex.differentiable_one_div_Gamma.continuous
    have hΓ1 : Continuous fun s : ℂ => (Complex.Gamma (s + 1))⁻¹ :=
      hΓ.comp (continuous_id.add continuous_const)
    exact hπ.mul (((continuous_id.sub continuous_const).mul
      (((differentiable_completedEisenstein₀ z).continuous.mul hΓ).sub hΓ1)).add hΓ)
  have hF1 : F 1 = π := by simp [hF, Complex.Gamma_one]
  have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  rw [hF1] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [hF, eisensteinCont]
  field_simp
  ring

end TauTrack
