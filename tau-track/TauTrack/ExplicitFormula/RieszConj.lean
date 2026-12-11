module

public import TauTrack.ExplicitFormula.RieszWeil
import Mathlib.Tactic

/-!
# The conj-even archimedean weight (S75, route B′ for complex characters)

For `ζ` and `ζ_K` the zeros are symmetric under `ρ ↦ 1 − ρ` and the zero weight
`W(x) = e^{−x/2} Σ_ρ m_ρ e^{ρx}/(ρ(1 − ρ))` is even. For a complex Dirichlet character the zeros
of `ξ_χ` are symmetric under `ρ ↦ 1 − ρ̄` (the functional equation joined to conjugation), and
`W(−x) = conj W(x)`. The archimedean term of route B′ is then the pairing of `L u` with the
conj-even extension of `x ↦ e^{−x/2} E(e^x)` from `x ≥ 0` (`rieszArchConj`). For real `E` it is the
even extension of `S75/RieszWeil.lean`'s `rieszArch`.

`archRieszMain κ c m δ` is the shape of the Riesz remainder of a primitive character `χ ≠ 1`:
`E(y) = κ y − G(δ, 2)(y) − (c + m(1 + log y))`, with `κ = L'/L(1, χ)`, `c` the finite part of
`L'/L(·, χ)` at `0`, `m` the order of the zero at `0`, and `δ` the first gamma pole offset.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex TauCeti
open scoped ComplexConjugate

/-- The conj-even extension of `x ↦ e^{−x/2} E(e^x)` from `x ≥ 0`: for `x < 0` it is the conjugate
of the value at `−x`. -/
noncomputable def conjArchWeight (E : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 ≤ x then cexp (-(x : ℂ) / 2) * E (Real.exp x)
  else conj (cexp (-((-x : ℝ) : ℂ) / 2) * E (Real.exp (-x)))

/-- Route B′'s archimedean term with the conj-even weight: `∫ B_E(x) (L u)(x) dx`. -/
noncomputable def rieszArchConj (E : ℝ → ℂ) (u : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, conjArchWeight E x * weilLap u x

/-- The Riesz remainder shape of a primitive Dirichlet character `χ ≠ 1`:
`E(y) = κ y − G(δ, 2)(y) − (c + m(1 + log y))`. -/
noncomputable def archRieszMain (κ c : ℂ) (m δ : ℝ) (y : ℝ) : ℂ :=
  κ * y - rieszGammaCorrection δ 2 y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))

/-- For real `E` the conj-even weight is the even one. -/
theorem conjArchWeight_of_real {E : ℝ → ℂ} (hE : ∀ y, conj (E y) = E y) (x : ℝ) :
    conjArchWeight E x = cexp (-((|x| : ℝ) : ℂ) / 2) * E (Real.exp |x|) := by
  unfold conjArchWeight
  split_ifs with hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx), map_mul, hE, ← Complex.exp_conj, map_div₀, map_neg,
      Complex.conj_ofReal, map_ofNat]

/-- For real `E`, `rieszArchConj` is `rieszArch`. -/
theorem rieszArchConj_of_real {E : ℝ → ℂ} (hE : ∀ y, conj (E y) = E y) (u : ℝ → ℂ) :
    rieszArchConj E u = rieszArch E u := by
  unfold rieszArchConj rieszArch
  simp_rw [conjArchWeight_of_real hE]

end TauTrack.ExplicitFormula
