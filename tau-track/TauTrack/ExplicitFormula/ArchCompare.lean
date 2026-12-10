module

public import TauTrack.ExplicitFormula.ArchFourier
public import TauTrack.ExplicitFormula.ArchByParts
import Mathlib.Tactic

/-!
# The two archimedean forms agree: Weil's explicit formula for `ζ` as a theorem (S75)

Route B′ (`S75/RieszWeil.lean`) proves Weil's explicit formula for `ζ` with the archimedean
term written as one integral against `L u`, `L = D² − 1/4`:
`Σ_ρ m_ρ û(ρ) = −Σ_n Λ(n) n^{−1/2}(u(log n) + u(−log n)) − ∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`
(`zeta_rieszWeil`). PaperLib writes the same term as the polar part `û(0) + û(1)` plus the
digamma integral `(1/2π) ∫ û(1/2 + ir) K(r) dr` (`zetaPoleSide`, `zetaArchSide`). This file
shows the two agree, so the explicit formula in PaperLib's shape, `ZetaExplicitFormula`, is a
theorem here (`zetaExplicitFormula`), and Weil positivity needs only RH.

Both sides reduce to Laplace integrals of the even part `v(t) = u(t) + u(−t)` on `t > 0`:

* PaperLib's side (`S75/ArchFourier.lean`): Gauss's series `ψ(s) = −γ + Σ_n (1/(n+1) − 1/(s+n))`
  at `s = 1/4 + ir/2`, and `(1/2π) ∫ û(1/2 + ir)/(a ± ir) dr = ∫_0^∞ e^{−at} u(±t) dt` by Fourier
  inversion, give `Σ_n (u(0)/(n+1) − ∫_0^∞ e^{−(2n+1/2)t} v)`.
* Our side (`S75/ArchByParts.lean`): integrating by parts against `L`, the terms of `E` are
  eigenfunctions or Green's functions of `L`; the gamma correction's term `e^{−(2k+1/2)t}` has
  eigenvalue `2k(2k+1)`, which cancels its coefficient. This gives the same Laplace integrals,
  shifted by one index, plus `−∫_0^∞ e^{t/2} v`.

The shift leaves the `n = 0` integral `∫_0^∞ e^{−t/2} v`, which with `∫_0^∞ e^{t/2} v` is the
polar term `û(0) + û(1)`; the constants cancel by `Σ_n (1/(n+2) − 1/(2n+2) − 1/(2n+3)) = −log 2`
and `log 2π = log 2 + log π`.

## Main results

* `zetaPoleSide_add_zetaArchSide`: `û(0) + û(1) + (1/2π) ∫ û(1/2 + ir) K(r) dr
  = −∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`.
* `zetaExplicitFormula`: **Weil's explicit formula for `ζ` in PaperLib's shape, as a theorem.**
* `weil_positivity_of_riemannHypothesis`: RH gives `W(u ⋆ ũ) ≥ 0`, with no other input.

Classical: Weil (1952), §2; the archimedean term in this form goes back to Guinand (1948).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set
open scoped ComplexConjugate ComplexOrder

/-- The polar term as Laplace integrals of the even part: `û(0) + û(1)` is
`∫_0^∞ e^{−t/2} v + ∫_0^∞ e^{t/2} v`. -/
theorem zetaPoleSide_eq_split {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    zetaPoleSide u =
      (∫ t in Ioi (0 : ℝ), (Real.exp (t / 2) : ℂ) * (u t + u (-t))) +
        ∫ t in Ioi (0 : ℝ), (Real.exp (-((2 * ((0 : ℕ) : ℝ) + 1 / 2) * t)) : ℂ) *
          (u t + u (-t)) := by
  obtain ⟨R, hR⟩ := exists_eq_zero_of_lt_abs hus
  have hv : HasCompactSupport (fun t : ℝ ↦ u t + u (-t)) :=
    hasCompactSupport_of_eq_zero_of_lt_abs (R := R) fun x hx ↦ by
      rw [hR x hx, hR (-x) (by rwa [abs_neg]), add_zero]
  have hvc : Continuous (fun t : ℝ ↦ u t + u (-t)) :=
    hu.continuous.add (hu.continuous.comp continuous_neg)
  have hint : ∀ φ : ℝ → ℝ, Continuous φ → IntegrableOn
      (fun t : ℝ ↦ (Real.exp (φ t) : ℂ) * (u t + u (-t))) (Ioi 0) := fun φ hφ ↦
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).mul hvc
      |>.integrable_of_hasCompactSupport hv.mul_left).integrableOn
  rw [zetaPoleSide_eq_integral hu.continuous hus, ← integral_add]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Nat.cast_zero, mul_zero, zero_add]
    ring_nf
  · exact hint (fun t ↦ t / 2) (by fun_prop)
  · exact hint (fun t ↦ -((2 * ((0 : ℕ) : ℝ) + 1 / 2) * t)) (by fun_prop)

/-- **The two archimedean forms agree**: PaperLib's polar and digamma terms together are minus
route B′'s archimedean integral. -/
theorem zetaPoleSide_add_zetaArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    zetaPoleSide u + zetaArchSide u = -rieszArch zetaRieszMain u := by
  have hP := hasSum_zetaArchSide hu hus
  have hO := hasSum_rieszArch_zetaRieszMain hu hus
  have hC := (Complex.hasSum_ofReal.mpr hasSum_neg_log_two).mul_left (u 0)
  -- shift PaperLib's series by one index
  have hP' := (hasSum_nat_add_iff' 1).mpr hP
  have hshift : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ),
      (Real.exp (-((2 * ((n + 1 : ℕ) : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-((2 * n + 5 / 2) * t)) : ℂ) * (u t + u (-t)) :=
    fun n ↦ by
    congr 1; ext t; push_cast; ring_nf
  simp only [hshift, Finset.sum_range_one] at hP'
  have hsum := hP'.add hO
  have huniq := hsum.unique (by
    convert hC using 1
    ext n
    push_cast
    field_simp
    ring)
  rw [zetaPoleSide_eq_split hu hus]
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  rw [hlog] at huniq
  push_cast at huniq ⊢
  linear_combination huniq

/-- **Weil's explicit formula for `ζ`, in PaperLib's shape, is a theorem**: route B′
(`zeta_rieszWeil`) with the archimedean forms matched (`zetaPoleSide_add_zetaArchSide`). -/
theorem zetaExplicitFormula : ZetaExplicitFormula := by
  unfold ZetaExplicitFormula ExplicitFormulaFor
  intro u hu hus
  have h := zetaPoleSide_add_zetaArchSide hu hus
  rw [zeta_rieszWeil hu hus]
  simp only [Complex.conj_ofReal]
  linear_combination -h

/-- **E2 from RH alone**: the Riemann hypothesis gives Weil positivity `W(u ⋆ ũ) ≥ 0` for every
test function, `W` the pole, digamma and prime side of the explicit formula. -/
theorem weil_positivity_of_riemannHypothesis (hRH : RiemannHypothesis) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    0 ≤ weilFunctional (weilConv u (weilAdjoint u)) :=
  weil_positivity hRH zetaExplicitFormula hu hus

end TauTrack.ExplicitFormula
