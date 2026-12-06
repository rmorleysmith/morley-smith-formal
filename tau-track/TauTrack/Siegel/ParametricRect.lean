module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Cauchy's theorem on a rectangle for an integral with a parameter

Let `K(x, w)` be continuous on `C × R`, with `C` compact and `R = [0,1] × [0,1] ⊆ ℂ` the unit
square, and holomorphic in `w` on `R` for each `x`. Put `k(w) = ∫_B K(x, w) dμ(x)` for a measurable
`B ⊆ C`. Then the integral of `k` around the boundary of `R` vanishes
(`integral_boundary_unitSquare_parametric`): apply Cauchy's theorem for each `x` and exchange the
two integrals (Fubini).

Consequence (`parametric_eq_of_translation_invariant`): if moreover `k(s + it) = k(it)` for real
`s`, then `k(i) = k(0)`. This is how the Fourier coefficients of a Siegel modular form are shown to
depend on `Im Z` only through the expected exponential factor.

Batch S4, stages B–E (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open MeasureTheory Set Complex Function

namespace TauTrack

/-- The closed unit square in `ℂ`. -/
def unitSquare : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1

theorem mem_unitSquare {w : ℂ} : w ∈ unitSquare ↔ w.re ∈ Icc (0 : ℝ) 1 ∧ w.im ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [SFinite μ]

/-- Fubini along a path in the unit square: integrability of the inner integral and the exchange
of the two integrals. -/
theorem integral_path_swap {C B : Set X} (hC : IsCompact C) (hBC : B ⊆ C)
    {K : X → ℂ → ℂ} (hcont : ContinuousOn (uncurry K) (C ×ˢ unitSquare))
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hγR : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ unitSquare) :
    IntegrableOn (fun x => ∫ s : ℝ in (0 : ℝ)..1, K x (γ s)) B μ ∧
      ∫ x in B, (∫ s : ℝ in (0 : ℝ)..1, K x (γ s)) ∂μ =
        ∫ s : ℝ in (0 : ℝ)..1, (∫ x in B, K x (γ s) ∂μ) := by
  have hf : ContinuousOn (uncurry fun (x : X) (s : ℝ) => K x (γ s)) (C ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : Continuous fun p : X × ℝ => (p.1, γ p.2) := by fun_prop
    refine hcont.comp h1.continuousOn ?_
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    exact ⟨hx, hγR s hs⟩
  have hint : Integrable (uncurry fun (x : X) (s : ℝ) => K x (γ s))
      ((μ.restrict B).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have h1 : IntegrableOn (uncurry fun (x : X) (s : ℝ) => K x (γ s)) (C ×ˢ Icc (0 : ℝ) 1)
        (μ.prod volume) := hf.integrableOn_compact (hC.prod isCompact_Icc)
    exact h1.mono_set (prod_mono hBC Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact ⟨hint.integral_prod_left, integral_integral_swap hint⟩

/-- **Cauchy's theorem on the unit square for an integral with a parameter.** -/
theorem integral_boundary_unitSquare_parametric {C B : Set X} (hC : IsCompact C) (hBC : B ⊆ C)
    (hB : MeasurableSet B) {K : X → ℂ → ℂ} (hcont : ContinuousOn (uncurry K) (C ×ˢ unitSquare))
    (hdiff : ∀ x ∈ B, DifferentiableOn ℂ (K x) unitSquare) :
    (∫ s : ℝ in (0 : ℝ)..1, ∫ x in B, K x s ∂μ) -
        (∫ s : ℝ in (0 : ℝ)..1, ∫ x in B, K x (s + I) ∂μ) +
        I • (∫ t : ℝ in (0 : ℝ)..1, ∫ x in B, K x (1 + t * I) ∂μ) -
        I • (∫ t : ℝ in (0 : ℝ)..1, ∫ x in B, K x (t * I) ∂μ) = 0 := by
  obtain ⟨i1, e1⟩ := integral_path_swap (μ := μ) hC hBC hcont
    (γ := fun s : ℝ => (s : ℂ)) (by fun_prop) (fun s hs => by simpa [mem_unitSquare] using hs)
  obtain ⟨i2, e2⟩ := integral_path_swap (μ := μ) hC hBC hcont
    (γ := fun s : ℝ => (s : ℂ) + I) (by fun_prop) (fun s hs => by simpa [mem_unitSquare] using hs)
  obtain ⟨i3, e3⟩ := integral_path_swap (μ := μ) hC hBC hcont
    (γ := fun t : ℝ => 1 + (t : ℂ) * I) (by fun_prop)
    (fun s hs => by simpa [mem_unitSquare] using hs)
  obtain ⟨i4, e4⟩ := integral_path_swap (μ := μ) hC hBC hcont
    (γ := fun t : ℝ => (t : ℂ) * I) (by fun_prop) (fun s hs => by simpa [mem_unitSquare] using hs)
  have hsplit : ∫ x in B, ((∫ s : ℝ in (0 : ℝ)..1, K x s) - (∫ s : ℝ in (0 : ℝ)..1, K x (s + I)) +
        I • (∫ t : ℝ in (0 : ℝ)..1, K x (1 + t * I)) - I • ∫ t : ℝ in (0 : ℝ)..1, K x (t * I)) ∂μ =
      (∫ s : ℝ in (0 : ℝ)..1, ∫ x in B, K x s ∂μ) -
        (∫ s : ℝ in (0 : ℝ)..1, ∫ x in B, K x (s + I) ∂μ) +
        I • (∫ t : ℝ in (0 : ℝ)..1, ∫ x in B, K x (1 + t * I) ∂μ) -
        I • (∫ t : ℝ in (0 : ℝ)..1, ∫ x in B, K x (t * I) ∂μ) := by
    rw [integral_sub
        (f := fun x => (∫ s : ℝ in (0 : ℝ)..1, K x s) - (∫ s : ℝ in (0 : ℝ)..1, K x (s + I)) +
          I • (∫ t : ℝ in (0 : ℝ)..1, K x (1 + t * I)))
        (g := fun x => I • ∫ t : ℝ in (0 : ℝ)..1, K x (t * I))
        ((i1.sub i2).add (i3.smul I)) (i4.smul I),
      integral_add
        (f := fun x => (∫ s : ℝ in (0 : ℝ)..1, K x s) - (∫ s : ℝ in (0 : ℝ)..1, K x (s + I)))
        (g := fun x => I • (∫ t : ℝ in (0 : ℝ)..1, K x (1 + t * I)))
        (i1.sub i2) (i3.smul I),
      integral_sub i1 i2, integral_smul, integral_smul, e1, e2, e3, e4]
  rw [← hsplit]
  refine (setIntegral_congr_fun hB fun x hx => ?_).trans (integral_zero _ _)
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (K x) 0 (1 + I)
    (by simpa [unitSquare] using hdiff x hx)
  simpa using h

/-- **If `k(w) = ∫ K(x, w) dμ(x)` is invariant under real translations, then `k(i) = k(0)`.** -/
theorem parametric_eq_of_translation_invariant {C B : Set X} (hC : IsCompact C) (hBC : B ⊆ C)
    (hB : MeasurableSet B) {K : X → ℂ → ℂ} (hcont : ContinuousOn (uncurry K) (C ×ˢ unitSquare))
    (hdiff : ∀ x ∈ B, DifferentiableOn ℂ (K x) unitSquare)
    (hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ x in B, K x (s + t * I) ∂μ = ∫ x in B, K x (t * I) ∂μ) :
    ∫ x in B, K x I ∂μ = ∫ x in B, K x 0 ∂μ := by
  have h := integral_boundary_unitSquare_parametric (μ := μ) hC hBC hB hcont hdiff
  have h1 : ∫ s : ℝ in (0 : ℝ)..1, ∫ x in B, K x s ∂μ = ∫ x in B, K x 0 ∂μ := by
    have : ∀ s ∈ uIcc (0 : ℝ) 1, ∫ x in B, K x s ∂μ = ∫ x in B, K x 0 ∂μ := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      simpa using hinv s hs 0 (by simp)
    rw [intervalIntegral.integral_congr this]
    simp
  have h2 : ∫ s : ℝ in (0 : ℝ)..1, ∫ x in B, K x (s + I) ∂μ = ∫ x in B, K x I ∂μ := by
    have : ∀ s ∈ uIcc (0 : ℝ) 1, ∫ x in B, K x (s + I) ∂μ = ∫ x in B, K x I ∂μ := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      simpa using hinv s hs 1 (by simp)
    rw [intervalIntegral.integral_congr this]
    simp
  have h3 : ∫ t : ℝ in (0 : ℝ)..1, ∫ x in B, K x (1 + t * I) ∂μ =
      ∫ t : ℝ in (0 : ℝ)..1, ∫ x in B, K x (t * I) ∂μ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simpa using hinv 1 (by simp) t ht
  rw [h1, h2, h3] at h
  have h' : ∫ x in B, K x 0 ∂μ - ∫ x in B, K x I ∂μ = 0 := by
    linear_combination h
  exact (sub_eq_zero.mp h').symm

end TauTrack
