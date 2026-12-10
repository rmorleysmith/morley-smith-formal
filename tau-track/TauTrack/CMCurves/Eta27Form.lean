module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauTrack.EtaQuotients.PairForm
public import TauTrack.CMCurves.Modularity27

/-!
# `y² + y = x³` and the cusp form `η(3z)²η(9z)²` of level 27: the same coefficients at every prime

* `eta27Form`: **`η(3z)²η(9z)²` as a cusp form of weight 2 on `Γ₁(27)`**, by TauCeti's eta-quotient
  criterion `etaQuotientCuspForm` (its orders at `c = 1, 3, 9, 27` are all positive).
* `qExpansion_eta27Form_coeff`: its `q`-expansion is `eta27Series`.
* `modularity_curve27`: **for every prime `p`, the `p`-th `q`-expansion coefficient of the cusp
  form `η(3z)²η(9z)²` is the trace of Frobenius of `y² + y = x³` over `𝔽_p`.**

The proof uses no modularity theorem: the curve side is a cubic Jacobi sum (`CMCurves/CubicCount.lean`,
`CMCurves/Gauss27.lean`), the form side is Euler's and Jacobi's identities and three theta identities on
`ℤ²` (`CMCurves/LatticeSeries.lean`, `CMCurves/Level27Series.lean`), and they meet at `4p = a² + 27d²`
(`CMCurves/Modularity27.lean`).

S54 strand C, stages 2(a) and 4 at level 27 (the unpublished plan of S54, CS-C4-27).
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

namespace TauTrack.CMCurves

open TauTrack TauTrack.EtaQuotients

/-- The exponents of `η(3z)²η(9z)²`. -/
def r27 : ℕ → ℤ := fun d ↦ if d = 3 ∨ d = 9 then 2 else 0

theorem divisors_27 : Nat.divisors 27 = {1, 3, 9, 27} := by decide

/-- **`η(3z)²η(9z)²` as a cusp form of weight 2 on `Γ₁(27)`.** -/
noncomputable def eta27Form : CuspForm ((Gamma1 27).map (mapGL ℝ)) (2 : ℤ) :=
  etaQuotientCuspForm 27 r27 2
    (by rw [divisors_27]; decide)
    (by rw [divisors_27]; decide)
    (by rw [divisors_27]; decide)
    (by
      intro d hd
      rw [divisors_27] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_27]
      rcases hd with rfl | rfl | rfl | rfl <;>
        norm_num [r27, Finset.sum_insert])

/-- The value of the cusp form: `η(3τ)²·η(9τ)²`. -/
theorem eta27Form_apply (τ : ℍ) :
    eta27Form τ = η (3 * (τ : ℂ)) ^ 2 * η (9 * (τ : ℂ)) ^ 2 := by
  simp only [eta27Form, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_27]
  norm_num [r27, Finset.prod_insert]

/-- `eta27Series` represents `q∏(1 − q^{3n})²∏(1 − q^{9n})²` on the unit disc. -/
theorem rep_eta27Series :
    Rep eta27Series (fun q ↦ q * (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (q ^ 9) ^ (n + 1))) ^ 2) :=
  (Rep.var.mul ((rep_expand Rep.euler 3 (by norm_num)).pow two_ne_zero)).mul
    ((rep_expand Rep.euler 9 (by norm_num)).pow two_ne_zero)

/-- The product formula, with `q = e^{2πiτ}`. -/
theorem eta27Form_eq_prod (τ : ℍ) :
    eta27Form τ = Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 3) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 9) ^ (n + 1))) ^ 2 := by
  have h1 : Periodic.qParam 24 (3 * (τ : ℂ)) ^ 2 * Periodic.qParam 24 (9 * (τ : ℂ)) ^ 2 =
      Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : ∀ (d : ℕ) (n : ℕ), eta_q n ((d : ℂ) * (τ : ℂ)) =
      (Periodic.qParam 1 (τ : ℂ) ^ d) ^ (n + 1) := by
    intro d n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e : ∀ x y P Q : ℂ, (x * P) ^ 2 * (y * Q) ^ 2 = (x ^ 2 * y ^ 2) * P ^ 2 * Q ^ 2 := by
    intros; ring
  have h4 := h3 3
  have h8 := h3 9
  push_cast at h4 h8
  rw [eta27Form_apply]
  simp only [ModularForm.eta, h4, h8]
  rw [e, h1]

/-- **The `q`-expansion of the cusp form `η(3z)²η(9z)²` is `eta27Series`.** -/
theorem qExpansion_eta27Form_coeff (n : ℕ) :
    (qExpansion 1 eta27Form).coeff n = ((eta27Series.coeff n : ℤ) : ℂ) := by
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := eta27Form)
    (c := fun n ↦ ((eta27Series.coeff n : ℤ) : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero eta27Form zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma1_map 27)) (fun τ ↦ ?_) n
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := rep_eta27Series _ hq
  beta_reduce at he
  rw [eta27Form_eq_prod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-- **Modularity of `y² + y = x³` at the primes, with no input.** For every prime `p`, the `p`-th
`q`-expansion coefficient of the cusp form `η(3z)²η(9z)²` of weight 2 and level 27 is the trace of
Frobenius of `y² + y = x³` over `𝔽_p`. -/
theorem modularity_curve27 (p : ℕ) [Fact p.Prime] :
    (qExpansion 1 eta27Form).coeff p = (((curve27 (ZMod p)).frobeniusTrace : ℤ) : ℂ) := by
  rw [qExpansion_eta27Form_coeff, frobeniusTrace_curve27_eq_coeff]

/-- `c₇ = −1`, `c₁₃ = 5`, `c₁₉ = −7`: `28 = 1 + 27`, `52 = 25 + 27`, `76 = 49 + 27`. -/
theorem coeff_eta27Series_small :
    eta27Series.coeff 7 = -1 ∧ eta27Series.coeff 13 = 5 ∧ eta27Series.coeff 19 = -7 :=
  ⟨coeff_eta27Series_prime (p := 7) (by decide) (d := 1) (by norm_num) (by decide),
   coeff_eta27Series_prime (p := 13) (by decide) (d := 1) (by norm_num) (by decide),
   coeff_eta27Series_prime (p := 19) (by decide) (d := 1) (by norm_num) (by decide)⟩

end TauTrack.CMCurves
