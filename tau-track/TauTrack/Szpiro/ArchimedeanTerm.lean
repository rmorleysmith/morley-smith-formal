module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The archimedean term `y⁶|Δ(τ)|` and the hexagonal minimum

The function `y⁶ |Δ(τ)| = (y |η(τ)|⁴)⁶`, `y = Im τ`, through TauCeti's logarithmic period
`logPeriod τ = log(4π y |η(τ)|⁴)`, and the step from the Epstein zeta function to it by
Kronecker's first limit formula. This is the part of `Szpiro/FaltingsHeight.lean` in the
workshop repository (morley-smith-workshop) that the hexagonal minimum (`TauTrack.Szpiro.Montgomery`
to `TauTrack.Szpiro.MontgomeryBoxes`) needs; the Faltings height itself, and the values at `i` and
`ρ` by Chowla–Selberg, stay there.

## Main results

* `archimedeanTerm τ = −(1/12) log(y⁶ |Δ(τ)|)`; `archimedeanTerm_eq_logPeriod`,
  `archimedeanTerm_smul`, `im_pow_six_mul_norm_discriminant_smul`: it is a function of
  `logPeriod`, hence `SL(2, ℤ)`-invariant.
* `EpsteinMinimalAtRho`: the statement that the hexagonal lattice minimises the Epstein zeta
  function for `s > 1` (Rankin 1953, Cassels 1959, Ennola 1964, Diananda 1964), proved in
  `TauTrack.Szpiro.MontgomeryBoxes`.
* `logPeriod_le_logPeriod_ρ`, `archimedeanTerm_ρ_le`, `im_pow_six_mul_norm_discriminant_le_at_ρ`:
  from it, by the limit formula, `y⁶ |Δ(τ)| ≤ (Im ρ)⁶ |Δ(ρ)|` for every `τ ∈ ℍ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. II (Kronecker's
  limit formula).
* R. A. Rankin, *A minimum problem for the Epstein zeta-function*, Proc. Glasgow Math. Assoc. 1
  (1953); J. W. S. Cassels, *On a problem of Rankin about the Epstein zeta-function*, ibid. 4
  (1959); V. Ennola, *A lemma about the Epstein zeta-function*, ibid. 6 (1964); P. H. Diananda,
  *Notes on two lemmas concerning the Epstein zeta-function*, ibid. 6 (1964).
-/

@[expose] public section

open Complex Filter Topology UpperHalfPlane
open scoped Real ModularForm MatrixGroups

namespace TauTrack.Szpiro

/-! ### The archimedean term -/

/-- The archimedean term `−(1/12) log(y⁶ |Δ(τ)|)`, `y = Im τ`. -/
noncomputable def archimedeanTerm (τ : ℍ) : ℝ :=
  -(1 / 12) * Real.log (τ.im ^ 6 * ‖ModularForm.discriminant τ‖)

theorem norm_eta_pos (τ : ℍ) : 0 < ‖η (τ : ℂ)‖ :=
  norm_pos_iff.2 (ModularForm.eta_ne_zero τ.2)

theorem im_pow_six_mul_norm_discriminant (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ = (τ.im * ‖η (τ : ℂ)‖ ^ 4) ^ 6 := by
  simp only [ModularForm.discriminant, norm_pow]
  ring

theorem im_pow_six_mul_norm_discriminant_pos (τ : ℍ) :
    0 < τ.im ^ 6 * ‖ModularForm.discriminant τ‖ := by
  have := norm_eta_pos τ
  have := τ.im_pos
  rw [im_pow_six_mul_norm_discriminant]
  positivity

theorem archimedeanTerm_eq (τ : ℍ) :
    archimedeanTerm τ = -(1 / 2) * Real.log (τ.im * ‖η (τ : ℂ)‖ ^ 4) := by
  rw [archimedeanTerm, im_pow_six_mul_norm_discriminant, Real.log_pow]
  push_cast
  ring

theorem archimedeanTerm_eq_logPeriod (τ : ℍ) :
    archimedeanTerm τ = -(1 / 2) * (logPeriod τ - Real.log (4 * π)) := by
  have h1 : 0 < τ.im * ‖η (τ : ℂ)‖ ^ 4 := by
    have := norm_eta_pos τ
    have := τ.im_pos
    positivity
  rw [archimedeanTerm_eq, logPeriod_def,
    show 4 * π * τ.im * ‖η (τ : ℂ)‖ ^ 4 = (4 * π) * (τ.im * ‖η (τ : ℂ)‖ ^ 4) by ring,
    Real.log_mul (by positivity) h1.ne']
  ring

theorem archimedeanTerm_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    archimedeanTerm (γ • τ) = archimedeanTerm τ := by
  rw [archimedeanTerm_eq_logPeriod, archimedeanTerm_eq_logPeriod, logPeriod_smul]

theorem im_pow_six_mul_norm_discriminant_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).im ^ 6 * ‖ModularForm.discriminant (γ • τ)‖ =
      τ.im ^ 6 * ‖ModularForm.discriminant τ‖ := by
  have h := archimedeanTerm_smul γ τ
  rw [archimedeanTerm, archimedeanTerm] at h
  exact Real.log_injOn_pos (im_pow_six_mul_norm_discriminant_pos _)
    (im_pow_six_mul_norm_discriminant_pos _) (mul_left_cancel₀ (by norm_num) h)

theorem coe_T_smul_ρ :
    ((ModularGroup.T • UpperHalfPlane.ρ : ℍ) : ℂ) = (1 + (√3 : ℂ) * Complex.I) / 2 := by
  rw [modular_T_smul, coe_vadd]
  apply Complex.ext <;> simp [UpperHalfPlane.ρ]
  ring

theorem im_T_smul_ρ : (ModularGroup.T • UpperHalfPlane.ρ).im = √3 / 2 := by
  rw [UpperHalfPlane.im, coe_T_smul_ρ]
  simp

/-! ### The hexagonal minimum and the limit formula -/

/-- **Named input: the hexagonal lattice minimises the Epstein zeta function** (Rankin 1953,
Cassels 1959, Ennola 1964, Diananda 1964): `E(ρ, s) ≤ E(τ, s)` for all `τ ∈ ℍ` and `s > 1`, where
`E(τ, s) = ∑ (y/|mτ + n|²)^s` is the Epstein zeta function of the covolume-one lattice
`y^{-1/2}(ℤτ + ℤ)`. -/
def EpsteinMinimalAtRho : Prop :=
  ∀ (τ : ℍ) (s : ℝ), 1 < s → epsteinZeta UpperHalfPlane.ρ s ≤ epsteinZeta τ s

/-- Under `EpsteinMinimalAtRho`, Kronecker's first limit formula gives
`log(4π y |η(τ)|⁴) ≤ log(4π y |η(ρ)|⁴)`. -/
theorem logPeriod_le_logPeriod_ρ (h : EpsteinMinimalAtRho) (τ : ℍ) :
    logPeriod τ ≤ logPeriod UpperHalfPlane.ρ := by
  have hle := le_of_tendsto_of_tendsto (tendsto_epsteinZeta_sub UpperHalfPlane.ρ)
    (tendsto_epsteinZeta_sub τ)
    (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦ by linarith [h τ s hs])
  by_contra hc
  have := mul_lt_mul_of_pos_left (lt_of_not_ge hc) Real.pi_pos
  linarith

theorem archimedeanTerm_ρ_le (h : EpsteinMinimalAtRho) (τ : ℍ) :
    archimedeanTerm UpperHalfPlane.ρ ≤ archimedeanTerm τ := by
  rw [archimedeanTerm_eq_logPeriod, archimedeanTerm_eq_logPeriod]
  linarith [logPeriod_le_logPeriod_ρ h τ]

/-- **`y⁶|Δ|` is largest at `ρ`**, under `EpsteinMinimalAtRho`: `y⁶ |Δ(τ)| ≤ (Im ρ)⁶ |Δ(ρ)|`. -/
theorem im_pow_six_mul_norm_discriminant_le_at_ρ (h : EpsteinMinimalAtRho) (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤
      UpperHalfPlane.ρ.im ^ 6 * ‖ModularForm.discriminant UpperHalfPlane.ρ‖ := by
  have h1 := archimedeanTerm_ρ_le h τ
  rw [archimedeanTerm, archimedeanTerm] at h1
  exact (Real.log_le_log_iff (im_pow_six_mul_norm_discriminant_pos τ)
    (im_pow_six_mul_norm_discriminant_pos _)).1 (by linarith)

end TauTrack.Szpiro
