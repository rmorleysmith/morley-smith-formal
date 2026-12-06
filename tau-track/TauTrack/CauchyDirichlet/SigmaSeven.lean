module

public import TauTrack.CauchyDirichlet.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic

/-!
# `E₄² = E₈`: an identity that uses both rings

The space of level-one modular forms of weight 8 is one-dimensional, so `E₄² = E₈`. On
coefficients this is

  `σ₇(n) = σ₃(n) + 120 ∑_{i + j = n} σ₃(i) σ₃(j)`.

Here `σ_k = ζ * n^k` is a product in the Dirichlet algebra, and the sum on the right is a product in
the Cauchy algebra. In the language of `CauchyDirichlet/Basic.lean`, with `G = q/(1 − q)`:

  `n⁷ • G = n³ • G + 120 · (n³ • G)²`.

* `E₄_mul_E₄_eq_E_eight`: `E₄² = E₈` as modular forms of weight 8.
* `sigma_seven_eq`: the identity for the divisor sums, in `ℕ`.
* `dirichletAct_pow_seven`: the same identity for the Lambert series.

From Mathlib: the level-one Sturm bound `sturm_bound_levelOne_nat` (two forms of weight 8 with the
same constant term are equal) and the `q`-expansions `E_qExpansion_coeff`.

Batch S16(e) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open ModularForm EisensteinSeries UpperHalfPlane PowerSeries Finset ArithmeticFunction
open scoped MatrixGroups ArithmeticFunction.sigma ArithmeticFunction.zeta

namespace TauTrack.CauchyDirichlet

/-- **`E₄² = E₈`.** -/
theorem E₄_mul_E₄_eq_E_eight :
    ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = ((8 : ℕ) : ℤ)) (E₄.mul E₄) =
      (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ ((8 : ℕ) : ℤ)) := by
  rw [← sub_eq_zero]
  refine sturm_bound_levelOne_nat ?_
  suffices h : (qExpansion 1 (ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = ((8 : ℕ) : ℤ))
      (E₄.mul E₄) -
      (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ ((8 : ℕ) : ℤ)))).coeff 0 = 0 by
    simpa [pos_iff_ne_zero, PowerSeries.order_ne_zero_iff_constCoeff_eq_zero] using h
  have hE4 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have hE8 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 8) ⟨4, rfl⟩
  have hsub := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
    (ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = ((8 : ℕ) : ℤ)) (E₄.mul E₄))
    (E (by norm_num : 3 ≤ 8) : ModularForm 𝒮ℒ ((8 : ℕ) : ℤ))
  have hmul := ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL E₄ E₄
  simp_all

/-- The `q`-series `∑ σ_k(n) qⁿ` with complex coefficients. -/
noncomputable abbrev sigmaSeries (k : ℕ) : ℂ⟦X⟧ :=
  qSeries ((σ k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

theorem coeff_sigmaSeries (k n : ℕ) : coeff n (sigmaSeries k) = (σ k n : ℂ) := by
  rw [coeff_qSeries]; rfl

theorem qExpansion_E₄ : qExpansion 1 E₄ = 1 + (240 : ℂ) • sigmaSeries 3 := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, map_add, coeff_smul, coeff_sigmaSeries, coeff_one,
    show bernoulli 4 = -1 / 30 by decide +kernel]
  split_ifs with h
  · subst h; simp
  · push_cast; norm_num

theorem qExpansion_E_eight :
    qExpansion 1 (E (by norm_num : 3 ≤ 8)) = 1 + (480 : ℂ) • sigmaSeries 7 := by
  ext n
  rw [E_qExpansion_coeff _ ⟨4, rfl⟩, map_add, coeff_smul, coeff_sigmaSeries, coeff_one,
    show bernoulli 8 = -1 / 30 by decide +kernel]
  split_ifs with h
  · subst h; simp
  · push_cast; norm_num

/-- The identity of `q`-series behind `E₄² = E₈`. -/
theorem sigmaSeries_seven :
    sigmaSeries 7 = sigmaSeries 3 + (120 : ℂ) • (sigmaSeries 3 * sigmaSeries 3) := by
  have h : qExpansion 1 E₄ * qExpansion 1 E₄ = qExpansion 1 (E (by norm_num : 3 ≤ 8)) := by
    rw [← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL E₄ E₄]
    exact congrArg (fun F : ModularForm 𝒮ℒ ((8 : ℕ) : ℤ) => qExpansion 1 F) E₄_mul_E₄_eq_E_eight
  rw [qExpansion_E₄, qExpansion_E_eight] at h
  ext n
  have hn := congrArg (coeff n) h
  have e : (1 + (240 : ℂ) • sigmaSeries 3) * (1 + (240 : ℂ) • sigmaSeries 3) =
      1 + (480 : ℂ) • sigmaSeries 3 + (57600 : ℂ) • (sigmaSeries 3 * sigmaSeries 3) := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm]
    rw [show (480 : ℂ) = 240 + 240 by norm_num, add_smul]
    norm_num
    abel
  rw [e] at hn
  simp only [map_add, coeff_smul, smul_eq_mul] at hn ⊢
  linear_combination (-1 / 480 : ℂ) * hn

/-- **`σ₇(n) = σ₃(n) + 120 ∑_{i + j = n} σ₃(i) σ₃(j)`.** -/
theorem sigma_seven_eq (n : ℕ) :
    σ 7 n = σ 3 n + 120 * ∑ p ∈ antidiagonal n, σ 3 p.1 * σ 3 p.2 := by
  have h := congrArg (coeff n) sigmaSeries_seven
  rw [map_add, coeff_smul, coeff_sigmaSeries, coeff_sigmaSeries, coeff_mul] at h
  simp only [coeff_sigmaSeries, smul_eq_mul] at h
  exact_mod_cast h

/-- The same identity for Lambert series: with `G = q/(1 − q)` the `q`-series of `ζ`,
`n⁷ • G = n³ • G + 120 · (n³ • G)²`. The action `•` is the Dirichlet product, the square the Cauchy product. -/
theorem dirichletAct_pow_seven :
    dirichletAct ((pow 7 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
        (qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) =
      dirichletAct ((pow 3 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
          (qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) +
        (120 : ℂ) • (dirichletAct ((pow 3 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
            (qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) *
          dirichletAct ((pow 3 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
            (qSeries ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))) := by
  rw [dirichletAct_pow_qSeries_zeta, dirichletAct_pow_qSeries_zeta]
  exact sigmaSeries_seven

end TauTrack.CauchyDirichlet
