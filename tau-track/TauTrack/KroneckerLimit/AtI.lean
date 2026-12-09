module

public import TauTrack.KroneckerLimit.Formula
public import TauTrack.Zeros.TwoSquares
public import TauTrack.Zeros.CatalanDerivative

/-!
# Kronecker's limit formula at the CM point `i`: the class number formula and the value of eta

At `z = i` the torus is `ℂ/ℤ[i]`, the curve `E_i` (`j = 1728`, the zero of `E₆`), and its Epstein
zeta function is `E*(i, s) = 4ζ(s)L(s, χ₋₄)` (`Zeros/TwoSquares.lean`). Kronecker's limit formula
(`KroneckerLimit/Formula.lean`) says that `E*(i, s) − π/(s − 1)` has the limit
`2π(γ − log 2 − log|η(i)|²)` at `s = 1`. Comparing the two:

* `LFunction_chiFour_one`: **`L(1, χ₋₄) = π/4`** (Leibniz; the analytic class number formula of
  `ℚ(i)`). The pole of the Epstein zeta has residue `π` for every torus, and for this torus it is
  `4L(1, χ₋₄)`. TauCeti has the value, by the cotangent formula, as
  `DirichletCharacter.LFunction_one_eq_pi_div_four`; the proof here is from the torus (the residue argument
  is also in `Zeros/EisensteinValues.lean`, `LFunction_chiFour_one_of_residue`).
* `kronecker_at_I`: **`2π(γ − log 2 − log|η(i)|²) = πγ + 4L′(1, χ₋₄)`**, that is
  `log|η(i)|² = γ/2 − log 2 − (2/π)·L′(1, χ₋₄)`.

The general step is `laurent_of_mul_zeta`: if `F(s) = A(s)ζ(s)` for `s > 1` and `F(s) − π/(s − 1)`
has a limit `K` at `1⁺`, then `A(1) = π` and `K = γA(1) + A′(1)`.

S54 strand K, K3 at `i` in Lean (the Chowla–Selberg/Lerch value of eta at a CM point). TauCeti `main`
(not the commit pinned here) has the Chowla–Selberg class mean `TauCeti.NumberField.chowlaSelberg_classMean` for every
imaginary quadratic field; `kronecker_at_I` is its case `D = 4`.
-/

@[expose] public section

open Complex Filter Topology ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.KroneckerLimit

open TauTrack

/-- **The Laurent step.** If `F = A·ζ` on `s > 1` and `F(s) − π/(s − 1) → K` as `s → 1⁺`, then
`A(1) = π` and `K = γ·A(1) + A′(1)`. -/
theorem laurent_of_mul_zeta {A F : ℝ → ℂ} {A' K : ℂ} (hA : HasDerivAt A A' 1)
    (hF : ∀ s : ℝ, 1 < s → F s = A s * riemannZeta s)
    (hK : Tendsto (fun s : ℝ ↦ F s - π / ((s : ℂ) - 1)) (𝓝[>] 1) (𝓝 K)) :
    A 1 = π ∧ K = Real.eulerMascheroniConstant * A 1 + A' := by
  have hζ := ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right
  have hAc : Tendsto A (𝓝[>] 1) (𝓝 (A 1)) := hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ ↦ (A s - π) / ((s : ℂ) - 1)) (𝓝[>] 1)
      (𝓝 (K - A 1 * Real.eulerMascheroniConstant)) := by
    refine (hK.sub (hAc.mul hζ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : (1 : ℝ) < s := hs
    have hne : (s : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hs1.ne'
    rw [hF s hs1]
    field_simp
    ring
  -- the numerator tends to `0`
  have hs0 : Tendsto (fun s : ℝ ↦ (s : ℂ) - 1) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ (s : ℂ) - 1) := by fun_prop
    have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using h
  have h3 : Tendsto (fun s : ℝ ↦ A s - π) (𝓝[>] 1)
      (𝓝 ((K - A 1 * Real.eulerMascheroniConstant) * 0)) := by
    refine (h2.mul hs0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : (1 : ℝ) < s := hs
    have hne : (s : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hs1.ne'
    field_simp
  have h3' : Tendsto (fun s : ℝ ↦ A s - π) (𝓝[>] 1) (𝓝 (A 1 - π)) := hAc.sub_const _
  have hA1 : A 1 = π := by
    have := tendsto_nhds_unique h3' h3
    rw [mul_zero] at this
    exact sub_eq_zero.mp this
  refine ⟨hA1, ?_⟩
  -- the slope
  have h4 : Tendsto (fun s : ℝ ↦ (A s - π) / ((s : ℂ) - 1)) (𝓝[>] 1) (𝓝 A') := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hA).mono_left
      (nhdsWithin_mono (1 : ℝ) (show Set.Ioi (1 : ℝ) ⊆ {1}ᶜ from
        fun s hs ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hs)))
    refine h.congr' (Eventually.of_forall fun s ↦ ?_)
    rw [slope, vsub_eq_sub, hA1, Complex.real_smul]
    push_cast
    ring
  have := tendsto_nhds_unique h2 h4
  rw [← this]
  ring

/-- The real limit of `KroneckerLimit/Formula.lean`, as a complex limit. -/
theorem tendsto_realEisenstein_sub_pole_complex (z : ℍ) :
    Tendsto (fun s : ℝ ↦ (realEisenstein s z : ℂ) - π / ((s : ℂ) - 1)) (𝓝[>] 1)
      (𝓝 ((2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (Real.sqrt z.im * ‖η (z : ℂ)‖ ^ 2)) : ℝ) : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_realEisenstein_sub_pole z)
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply]
  push_cast
  ring

theorem hasDerivAt_four_mul_LFunction :
    HasDerivAt (fun s : ℝ ↦ 4 * chiFour.LFunction s) (4 * deriv chiFour.LFunction 1) 1 := by
  have hd : DifferentiableAt ℂ chiFour.LFunction ((1 : ℝ) : ℂ) :=
    DirichletCharacter.differentiableAt_LFunction chiFour _ (Or.inr chiFour_ne_one)
  have h := hd.hasDerivAt.comp_ofReal
  simpa using h.const_mul (4 : ℂ)

theorem kronecker_at_I_aux :
    (4 * chiFour.LFunction 1 = π) ∧
      ((2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (Real.sqrt (UpperHalfPlane.I).im * ‖η ((UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2)) : ℝ) : ℂ)
        = Real.eulerMascheroniConstant * (4 * chiFour.LFunction 1) +
          4 * deriv chiFour.LFunction 1 := by
  have h := laurent_of_mul_zeta (A := fun s : ℝ ↦ 4 * chiFour.LFunction s)
    (F := fun s : ℝ ↦ (realEisenstein s UpperHalfPlane.I : ℂ)) hasDerivAt_four_mul_LFunction
    (fun s hs ↦ by rw [realEisenstein_I_eq hs]; ring)
    (tendsto_realEisenstein_sub_pole_complex UpperHalfPlane.I)
  simpa using h

/-- **`L(1, χ₋₄) = π/4`**, from the residue of the Epstein zeta function of the square torus. -/
theorem LFunction_chiFour_one : chiFour.LFunction 1 = π / 4 := by
  have h := kronecker_at_I_aux.1
  linear_combination (1 / 4 : ℂ) * h

/-- **Eta at the CM point `i`**: `2π(γ − log 2 − log|η(i)|²) = πγ + 4L′(1, χ₋₄)`. -/
theorem kronecker_at_I :
    ((2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (‖η ((UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2)) : ℝ) : ℂ) =
      π * Real.eulerMascheroniConstant + 4 * deriv chiFour.LFunction 1 := by
  obtain ⟨h1, h2⟩ := kronecker_at_I_aux
  rw [h1] at h2
  have him : (UpperHalfPlane.I).im = 1 := UpperHalfPlane.I_im
  rw [him, Real.sqrt_one, one_mul] at h2
  rw [h2]
  ring

end TauTrack.KroneckerLimit
