module

public import TauTrack.Szpiro.MontgomeryBoxes

/-!
# Solution: the hexagonal lattice is the minimum of theta and Epstein; `y⁶|Δ|` peaks at `ρ`

Restates `Challenge.lean` and proves it from `TauTrack.Szpiro`:

* the theta function is `TauTrack.epsteinTheta` (`Zeros/EisensteinTheta.lean`), a sum over
  `Fin 2 → ℤ`, reindexed here to `ℤ × ℤ`; Montgomery's theorem is
  `TauTrack.Szpiro.montgomeryThetaMinimal` (`Szpiro/MontgomeryBoxes.lean`);
* the Epstein zeta function is TauCeti's `UpperHalfPlane.epsteinZeta`, with its summability
  `UpperHalfPlane.hasSum_epsteinZeta`; the minimum is `TauTrack.Szpiro.epsteinMinimalAtRho`;
* the maximum of `y⁶|Δ|` is `TauTrack.Szpiro.im_pow_six_mul_norm_discriminant_max`, through
  Kronecker's first limit formula in TauCeti's form (`Szpiro/ArchimedeanTerm.lean`).

The route: Montgomery's reduction to the fundamental domain and to `t ≥ 1` by Jacobi inversion;
the cusp `Im τ ≥ 3/2` directly; on the compact part, a lattice inequality at `ρ` in which the six
units of `ℤ[ρ]` cancel the linear terms, Conway's topograph relation near `ρ + 1`, and a cover by
85 boxes, each one rational inequality (`Szpiro/Montgomery.lean`, `Szpiro/MontgomeryLattice.lean`,
`Szpiro/MontgomeryBoxes.lean`). Montgomery's own proof uses two monotonicity lemmas from Jacobi's
triple product.
-/

@[expose] public section

open UpperHalfPlane
open scoped Real

namespace HexagonalMinimum

theorem theta_eq (τ : ℍ) (t : ℝ) :
    TauTrack.epsteinTheta τ t =
      ∑' p : ℤ × ℤ, Real.exp (-π * t * ‖(p.1 : ℂ) * τ + p.2‖ ^ 2 / τ.im) := by
  rw [TauTrack.epsteinTheta, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [TauTrack.epsteinForm, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring_nf

theorem summable_theta (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦ Real.exp (-π * t * ‖(p.1 : ℂ) * τ + p.2‖ ^ 2 / τ.im) := by
  have h := (TauTrack.summable_epsteinTheta_term τ ht).comp_injective
    (finTwoArrowEquiv ℤ).symm.injective
  refine h.congr fun p ↦ ?_
  simp only [Function.comp_apply, TauTrack.epsteinForm, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- Montgomery's theorem: the hexagonal lattice minimises the theta function. -/
theorem theta_minimal (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    ∑' p : ℤ × ℤ, Real.exp (-π * t * ‖(p.1 : ℂ) * UpperHalfPlane.ρ + p.2‖ ^ 2 /
        UpperHalfPlane.ρ.im) ≤
      ∑' p : ℤ × ℤ, Real.exp (-π * t * ‖(p.1 : ℂ) * τ + p.2‖ ^ 2 / τ.im) := by
  rw [← theta_eq, ← theta_eq]
  exact TauTrack.Szpiro.montgomeryThetaMinimal τ t ht

theorem summable_epstein (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable fun p : ℤ × ℤ ↦ (τ.im / ‖(p.1 : ℂ) * τ + p.2‖ ^ 2) ^ s :=
  (UpperHalfPlane.hasSum_epsteinZeta τ hs).summable

/-- The Rankin–Cassels–Ennola–Diananda theorem: the hexagonal lattice minimises the Epstein zeta
function for `s > 1`. -/
theorem epstein_minimal (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    ∑' p : ℤ × ℤ, (UpperHalfPlane.ρ.im / ‖(p.1 : ℂ) * UpperHalfPlane.ρ + p.2‖ ^ 2) ^ s ≤
      ∑' p : ℤ × ℤ, (τ.im / ‖(p.1 : ℂ) * τ + p.2‖ ^ 2) ^ s := by
  rw [(UpperHalfPlane.hasSum_epsteinZeta UpperHalfPlane.ρ hs).tsum_eq,
    (UpperHalfPlane.hasSum_epsteinZeta τ hs).tsum_eq]
  exact TauTrack.Szpiro.epsteinMinimalAtRho τ s hs

/-- `(Im τ)⁶ |Δ(τ)|` is largest at `ρ`. -/
theorem discriminant_max (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤
      UpperHalfPlane.ρ.im ^ 6 * ‖ModularForm.discriminant UpperHalfPlane.ρ‖ :=
  TauTrack.Szpiro.im_pow_six_mul_norm_discriminant_max τ

end HexagonalMinimum
