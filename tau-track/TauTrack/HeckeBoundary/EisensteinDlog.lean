import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import Mathlib.NumberTheory.ModularForms.DedekindEta
import TauTrack.ElevenFive.Congruence

/-!
# The Eisenstein series of level 11 is the logarithmic derivative of the boundary function

`u(z) = (η(z)/η(11z))¹²` is the function on `X₀(11)` with divisor `5(0) − 5(∞)` (S48 stage 7(b)):
all its zeros and poles are at the cusps. Its logarithmic derivative is the weight-2 Eisenstein
series of level 11:

**`u′(z)/u(z) = πi·(E₂(z) − 11·E₂(11z))`** (`logDeriv_u11`),

with `E₂(z) − 11E₂(11z)` TauCeti's `correctedE2 11`, whose `q`-expansion is `−10 − 24·Σ σ*(n)qⁿ`
(`ElevenFive/Congruence.lean`). In the variable `q`: `q·(d/dq) log u = −5 − 12·Σ σ*(n)qⁿ`. The
constant term `−5` is the order of `u` at the cusp `∞`: a residue. So the `5` of the congruence
`a(n) ≡ σ*(n) (mod 5)` is the order of the eta quotient at the boundary.

The proof applies Mathlib's `logDeriv_eta_eq_E2` (`η′/η = (πi/12)·E₂`) at `z` and at `11z`.
`coeff_zero_correctedE2_eq`: the constant term of `correctedE2 11` is `−10 = −2·5`.

S55 step 3 (the unpublished plan of S55).
-/

open ModularForm Complex TauCeti TauCeti.EisensteinSeries
open _root_.UpperHalfPlane hiding I
open scoped Real

local notation "ℍₒ" => upperHalfPlaneSet

namespace TauTrack.HeckeBoundary

/-- The boundary function at level 11: `(η(z)/η(11z))¹²`. -/
noncomputable def u11 (τ : ℂ) : ℂ := (η τ / η (11 * τ)) ^ 12

/-- **`u′/u = πi·(E₂(z) − 11E₂(11z))`.** -/
theorem logDeriv_u11 (z : ℍ) : logDeriv u11 (z : ℂ) = π * I * correctedE2 11 z := by
  have hz : (z : ℂ) ∈ ℍₒ := z.coe_im_pos
  set z' : ℍ := scaleGL 11 • z with hz'_def
  have hz'c : ((z' : ℍ) : ℂ) = 11 * (z : ℂ) := by
    rw [hz'_def, coe_scaleGL_smul]; norm_num
  have hz' : (11 * (z : ℂ)) ∈ ℍₒ := by rw [← hz'c]; exact z'.coe_im_pos
  have hd1 : DifferentiableAt ℂ η (z : ℂ) := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have hd2 : DifferentiableAt ℂ η (11 * (z : ℂ)) :=
    differentiableAt_eta_of_mem_upperHalfPlaneSet hz'
  have hlin : DifferentiableAt ℂ (fun τ : ℂ ↦ 11 * τ) (z : ℂ) := by fun_prop
  have hd3 : DifferentiableAt ℂ (fun τ : ℂ ↦ η (11 * τ)) (z : ℂ) :=
    DifferentiableAt.comp (z : ℂ) hd2 hlin
  have hcomp : logDeriv (fun τ : ℂ ↦ η (11 * τ)) (z : ℂ) = logDeriv η (11 * (z : ℂ)) * 11 := by
    have h := logDeriv_comp (f := η) (g := fun τ : ℂ ↦ 11 * τ) (x := (z : ℂ)) hd2 hlin
    have hderiv : deriv (fun τ : ℂ ↦ 11 * τ) (z : ℂ) = 11 := by
      simp
    rw [hderiv] at h
    exact h
  have hdiv : logDeriv (fun τ : ℂ ↦ η τ / η (11 * τ)) (z : ℂ) =
      logDeriv η (z : ℂ) - logDeriv η (11 * (z : ℂ)) * 11 := by
    rw [← hcomp]
    exact logDeriv_div (z : ℂ) (eta_ne_zero hz) (eta_ne_zero hz') hd1 hd3
  have hpow : logDeriv u11 (z : ℂ) = 12 * logDeriv (fun τ : ℂ ↦ η τ / η (11 * τ)) (z : ℂ) := by
    have := logDeriv_fun_pow (f := fun τ : ℂ ↦ η τ / η (11 * τ)) (x := (z : ℂ))
      (hd1.div hd3 (eta_ne_zero hz')) 12
    exact this
  have hE : correctedE2 11 z = EisensteinSeries.E2 z - 11 * EisensteinSeries.E2 z' := by
    show (EisensteinSeries.E2 - EisensteinSeries.E2 ∣[(2 : ℤ)] scaleGL 11) z = _
    rw [Pi.sub_apply, slash_scaleGL_apply]
    norm_num
    rfl
  have h1 := logDeriv_eta_eq_E2 z
  have h2 := logDeriv_eta_eq_E2 z'
  rw [hz'c] at h2
  rw [hpow, hdiv, h1, h2, hE]
  ring

/-- The constant term of the Eisenstein series is `−10 = −2·5`: twice the order of `u` at the
cusp. -/
theorem coeff_zero_correctedE2_eq :
    (qExpansion 1 (correctedE2 11)).coeff 0 = -(2 * 5) := by
  rw [TauTrack.ElevenFive.coeff_zero_correctedE2]
  norm_num

end TauTrack.HeckeBoundary
