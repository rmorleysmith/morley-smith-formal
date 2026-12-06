module

public import TauTrack.Siegel.JacobiForm
public import TauTrack.Siegel.TorusLift
import Mathlib.Tactic

/-!
# Uniqueness of the Fourier coefficients of a Jacobi form

`coef_eq_of_hasSum_two`: if `∑ c(n, r) e^{2πi(nτ + rz)} = ∑ c'(n, r) e^{2πi(nτ + rz)}` for all `τ` in
the upper half-plane and all `z`, then `c = c'`.

The difference of the two expansions is an expansion of the zero function on the torus
`(Re τ, z) ∈ (ℝ/ℤ)²` at height `Im τ = 1`, and the Fourier coefficients of the zero function vanish
(`mFourierCoeff_torusLift_eq_of_hasSum`).

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-- **Uniqueness of the coefficients `c(n, r)`.** -/
theorem coef_eq_of_hasSum_two {c c' : ℤ → ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ => c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (h' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ => c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (n r : ℤ) : c n r = c' n r := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  have he : ∀ m : Fin 2 → ℤ, e m = (m 0, m 1) := fun _ => rfl
  let δ : ℤ × ℤ → ℂ := fun nr =>
    (c nr.1 nr.2 - c' nr.1 nr.2) * cexp (2 * π * I * (nr.1 * I))
  have hδ : ∀ y : Fin 2 → ℝ, HasSum (fun m : Fin 2 → ℤ =>
      δ (e m) * cexp (2 * π * I * ∑ i, (m i : ℂ) * y i)) ((fun _ => 0 : (Fin 2 → ℝ) → ℂ) y) := by
    intro y
    have him : 0 < ((y 0 : ℂ) + I).im := by simp
    have h1 := (h _ him (y 1)).sub (h' _ him (y 1))
    rw [sub_self] at h1
    have h2 := (e.hasSum_iff).mpr h1
    convert h2 using 1
    funext m
    simp only [Function.comp_apply, he, δ, Fin.sum_univ_two]
    rw [← sub_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hδs : Summable fun m : Fin 2 → ℤ => ‖δ (e m)‖ := by
    have h0 := summable_norm_iff.mpr (hδ 0).summable
    refine h0.congr fun m => ?_
    simp
  have k1 := mFourierCoeff_torusLift_eq_of_hasSum (G := fun _ : Fin 2 → ℝ => (0 : ℂ))
    (fun _ _ => rfl) continuous_const hδs hδ (e.symm (n, r))
  have k2 := mFourierCoeff_torusLift_eq_of_hasSum (G := fun _ : Fin 2 → ℝ => (0 : ℂ))
    (c := fun _ => 0) (fun _ _ => rfl) continuous_const (by simp)
    (fun y => by simp) (e.symm (n, r))
  have h0 : δ (n, r) = 0 := by
    have := k1.symm.trans k2
    simpa using this
  have h1 : c n r - c' n r = 0 := by
    rcases mul_eq_zero.mp h0 with h2 | h2
    · exact h2
    · exact absurd h2 (Complex.exp_ne_zero _)
  exact sub_eq_zero.mp h1

end TauTrack.Siegel
