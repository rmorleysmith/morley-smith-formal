module

public import TauTrack.ExplicitFormula.ArchCompare
public import TauTrack.ExplicitFormula.ArchGamma
public import TauTrack.ExplicitFormula.ArchByPartsDedekind
public import TauTrack.ExplicitFormula.DedekindOrigin
import Mathlib.Tactic

/-!
# Weil's explicit formula for `ζ_K` in PaperLib's shape, as a theorem (S75)

PaperLib states Weil's explicit formula for an `L`-function with completion
`Q^s ∏_j Γ(λ_j s + μ_j) L(s)`; its archimedean kernel is
`2 log Q + Σ_j λ_j (ψ(λ_j(1/2 + ir) + μ_j) + conj ψ(λ_j(1/2 + ir) + μ_j))`. For the Dedekind zeta
function of a number field `K` with `r₁` real and `r₂` complex places, Hecke's completion
`Λ_K(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` has `Q = |d_K|^{1/2} π^{−r₁/2} (2π)^{−r₂}`,
`r₁` factors `Γ(s/2)` and `r₂` factors `Γ(s)` (`dedekindArchKernel`). This file proves the formula
in that shape (`dedekindExplicitFormula`) from route B′'s `dedekind_rieszWeil`.

The archimedean terms are matched as for `ζ` (`S75/ArchCompare.lean`), one place at a time:

* a real place contributes PaperLib's `Γ(s/2)` series (`hasSum_gammaArchSide_half`) and, on our
  side, the trivial zeros `−2, −4, …` of `G(2,2)`, with rates `2n + 1/2` and `2n + 5/2`;
* a complex place contributes the `Γ(s)` series (`hasSum_gammaArchSide_one`) and the trivial zeros
  `−1, −2, …` of `G(1,1)`, with rates `n + 1/2` and `n + 3/2`, and the constants close by the
  telescoping sum `Σ_n (1/(n+2) − 1/(n+1)) = −1`;
* the order `r₁ + r₂ − 1` of the zero of `ζ_K` at `0` gives the term `t e^{−t/2}` of `E_K`; it
  cancels the left-over integrals `∫_0^∞ e^{−t/2} v` of the shifts against the pole `û(0)`;
* the discriminant enters through the finite part of `ζ_K'/ζ_K` at `0`,
  `n(γ + log 2π) − log |d_K| − γ_K` (`logDerivFinitePart_dedekindZetaC_zero`).

## Main results

* `dedekindArchKernel`, `dedekindArchSide`, `DedekindExplicitFormula`: PaperLib's shape for `ζ_K`;
  for `K = ℚ` the kernel is `ζ`'s (`dedekindArchKernel_rat`).
* `zetaPoleSide_add_dedekindArchSide`: the two archimedean forms agree.
* `dedekindExplicitFormula`: **Weil's explicit formula for `ζ_K` in PaperLib's shape.**
* `dedekind_weil_positivity_paperLib`: under ERH for `K`, `W_K(u ⋆ ũ) ≥ 0`.

Classical: Hecke (1917) for `Λ_K`; Weil (1952); Barner (1981) for the archimedean term of a number
field over the trivial zeros; Ihara (2006) for `γ_K`.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder

variable (K : Type*) [Field K] [NumberField K]

/-- **PaperLib's archimedean kernel for `ζ_K`**: `2 log Q` with
`Q = |d_K|^{1/2} π^{−r₁/2} (2π)^{−r₂}`, plus one digamma term per gamma factor: `Γ(s/2)` for each
real place and `Γ(s)` for each complex place. -/
noncomputable def dedekindArchKernel (r : ℝ) : ℂ :=
  ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
      2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) +
    nrRealPlaces K * gammaArchKernel (1 / 2) 0 r + nrComplexPlaces K * gammaArchKernel 1 0 r

/-- The archimedean term of `ζ_K`: `(1/2π) ∫ û(1/2 + ir) K_K(r) dr`. -/
noncomputable def dedekindArchSide (u : ℝ → ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r * dedekindArchKernel K r

/-- **Weil's explicit formula for `ζ_K` in PaperLib's shape**: zeros of `ξ_K`, the polar term
`û(0) + û(1)`, the archimedean term, and the prime side `Λ_K(n) = Σ_{N𝔞 = n} Λ(𝔞)`. -/
def DedekindExplicitFormula : Prop :=
  ExplicitFormulaFor (dedekindXi K) zetaPoleSide (dedekindArchSide K)
    (normCoeff K IdealArithmeticFunction.vonMangoldt)
    (fun m ↦ conj (normCoeff K IdealArithmeticFunction.vonMangoldt m))

/-- **For `K = ℚ` the kernel is `ζ`'s**: `r₁ = 1`, `r₂ = 0`, `d = 1`. -/
theorem dedekindArchKernel_rat (r : ℝ) : dedekindArchKernel ℚ r = zetaArchKernel r := by
  have h2 : nrComplexPlaces ℚ = 0 := IsTotallyReal.nrComplexPlaces_eq_zero ℚ
  have h1 : nrRealPlaces ℚ = 1 := by
    have := card_add_two_mul_card_eq_rank ℚ
    rw [h2, Module.finrank_self] at this
    omega
  rw [dedekindArchKernel, zetaArchKernel_eq_gammaArchKernel, h1, h2, discr_rat]
  push_cast
  simp

/-- The ideal von Mangoldt coefficients are real. -/
theorem conj_normCoeff_vonMangoldt (m : ℕ) :
    conj (normCoeff K IdealArithmeticFunction.vonMangoldt m) =
      normCoeff K IdealArithmeticFunction.vonMangoldt m := by
  have hreal : star (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) =
      IdealArithmeticFunction.vonMangoldt := by
    funext I
    exact Complex.conj_eq_iff_im.mpr IdealArithmeticFunction.vonMangoldt_im
  rw [← RCLike.star_def, ← normCoeff_star_apply, hreal]

/-- `Σ_n (1/(n+2) − 1/(n+1)) = −1`, by telescoping. -/
theorem hasSum_one_div_add_two_sub_one_div_add_one :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1)) (-1) := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
    rw [sub_nonneg]
    gcongr
    linarith
  have hpart (N : ℕ) : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    have := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring_nf
  have h := (hasSum_iff_tendsto_nat_of_nonneg hnn 1).mpr (by
    simp_rw [hpart]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ))
  convert h.neg using 1
  · ext n; ring

variable {K} in
/-- The rate `e^{−t/2}`, written three ways. -/
theorem integral_exp_neg_half_eq (v : ℝ → ℂ) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-((2 * ((0 : ℕ) : ℝ) + 1 / 2) * t)) : ℂ) * v t) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * v t ∧
      (∫ t in Ioi (0 : ℝ), (Real.exp (-((((0 : ℕ) : ℝ) + 1 / 2) * t)) : ℂ) * v t) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * v t := by
  constructor <;>
  · congr 1; ext t; push_cast; ring_nf

/-- **The two archimedean forms agree for `ζ_K`**: PaperLib's polar and archimedean terms
together are minus route B′'s archimedean integral. -/
theorem zetaPoleSide_add_dedekindArchSide {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    zetaPoleSide u + dedekindArchSide K u = -rieszArch (dedekindRieszMain K) u := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := integrable_critFourier hu hus
  have hgR := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    hu hus
  have hgC := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1) le_rfl
    hu hus
  -- split PaperLib's archimedean term into the constant, the real and the complex places
  have hsplit : dedekindArchSide K u =
      ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
        2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) * u 0 +
      (nrRealPlaces K : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) 0 r) +
      (nrComplexPlaces K : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r) := by
    have hfun : (fun r ↦ critFourier u r * dedekindArchKernel K r) = fun r ↦
        ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
          2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) * critFourier u r +
        ((nrRealPlaces K : ℂ) * (critFourier u r * gammaArchKernel (1 / 2) 0 r) +
          (nrComplexPlaces K : ℂ) * (critFourier u r * gammaArchKernel 1 0 r)) := by
      ext r
      rw [dedekindArchKernel]
      ring
    rw [dedekindArchSide, hfun, integral_add, integral_add, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_critFourier hu hus]
    · field_simp
      ring
    all_goals first
      | exact hg.const_mul _
      | exact hgR.const_mul _
      | exact hgC.const_mul _
      | exact (hgR.const_mul _).add (hgC.const_mul _)
  have hR := hasSum_gammaArchSide_half hu hus
  have hC := hasSum_gammaArchSide_one hu hus
  have hO := hasSum_rieszArch_dedekindRieszMain K hu hus
  -- shift PaperLib's series by one index; the rates become ours
  have hR' := (hasSum_nat_add_iff' 1).mpr hR
  have hC' := (hasSum_nat_add_iff' 1).mpr hC
  have hshR : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ),
      (Real.exp (-((2 * ((n + 1 : ℕ) : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-((2 * n + 5 / 2) * t)) : ℂ) * (u t + u (-t)) :=
    fun n ↦ by congr 1; ext t; push_cast; ring_nf
  have hshC : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ),
      (Real.exp (-((((n + 1 : ℕ) : ℝ) + 1 / 2) * t)) : ℂ) * (u t + u (-t))) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-((n + 3 / 2) * t)) : ℂ) * (u t + u (-t)) :=
    fun n ↦ by congr 1; ext t; push_cast; ring_nf
  simp only [hshR, hshC, Finset.sum_range_one] at hR' hC'
  have hsum := ((hR'.mul_left (nrRealPlaces K : ℂ)).add
    (hC'.mul_left (nrComplexPlaces K : ℂ))).add hO
  have hT := ((Complex.hasSum_ofReal.mpr hasSum_neg_log_two).mul_left
    ((nrRealPlaces K : ℂ) * u 0)).add
    ((Complex.hasSum_ofReal.mpr hasSum_one_div_add_two_sub_one_div_add_one).mul_left
      ((nrComplexPlaces K : ℂ) * u 0))
  have huniq := hsum.unique (by
    convert hT using 1
    ext n
    push_cast
    field_simp
    ring)
  have hc := logDerivFinitePart_dedekindZetaC_zero K
  have hn : (Module.finrank ℚ K : ℂ) = nrRealPlaces K + 2 * nrComplexPlaces K := by
    exact_mod_cast (card_add_two_mul_card_eq_rank K).symm
  rw [hn] at hc
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  obtain ⟨hI0, hJ0⟩ := integral_exp_neg_half_eq (fun t ↦ u t + u (-t))
  rw [zetaPoleSide_eq_split hu hus, hsplit, hI0]
  rw [hI0, hJ0] at huniq
  rw [hlog] at hc ⊢
  push_cast at hc huniq ⊢
  linear_combination huniq + u 0 * hc

/-- **Weil's explicit formula for `ζ_K`, in PaperLib's shape, is a theorem**: route B′
(`dedekind_rieszWeil`) with the archimedean forms matched. -/
theorem dedekindExplicitFormula : DedekindExplicitFormula K := by
  unfold DedekindExplicitFormula ExplicitFormulaFor
  intro u hu hus
  have h := zetaPoleSide_add_dedekindArchSide K hu hus
  rw [dedekind_rieszWeil K hu hus]
  simp only [conj_normCoeff_vonMangoldt]
  linear_combination -h

/-- **Weil positivity for `ζ_K` in PaperLib's shape, under ERH for `K`** (a hypothesis):
`û(0) + û(1) + (1/2π) ∫ û(1/2 + ir) K_K(r) dr − Σ Λ_K(n) n^{−1/2}(u(log n) + u(−log n)) ≥ 0`
for `u ⋆ ũ`. -/
theorem dedekind_weil_positivity_paperLib (hERH : DedekindERH K) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    0 ≤ zetaPoleSide (weilConv u (weilAdjoint u)) +
        dedekindArchSide K (weilConv u (weilAdjoint u)) -
      primeSide (normCoeff K IdealArithmeticFunction.vonMangoldt)
        (fun m ↦ conj (normCoeff K IdealArithmeticFunction.vonMangoldt m))
        (weilConv u (weilAdjoint u)) := by
  rw [← dedekindExplicitFormula K _ (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ re_eq_half_of_dedekindXi_eq_zero K hERH hρ)
    hu.continuous hus

end TauTrack.ExplicitFormula
