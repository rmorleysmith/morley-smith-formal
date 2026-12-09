module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauTrack.EtaQuotients.PairForm
public import TauTrack.CMCurves.Modularity32

/-!
# `y² = x³ − x` and the cusp form `η(4z)²η(8z)²` of level 32: the same coefficients at every prime

* `eta32Form`: **`η(4z)²η(8z)²` as a cusp form of weight 2 on `Γ₁(32)`**, by TauCeti's eta-quotient
  criterion `etaQuotientCuspForm` (its orders at `c = 1, 2, 4, 8, 16, 32` are `1/32, 1/8, 1/2, 1, 1, 1`,
  all positive).
* `qExpansion_eta32Form_coeff`: its `q`-expansion is `eta32Series`.
* `modularity_curve32`: **for every prime `p`, the `p`-th `q`-expansion coefficient of the cusp
  form `η(4z)²η(8z)²` is the trace of Frobenius of `y² = x³ − x` over `𝔽_p`.**

The proof uses no modularity theorem: the curve side is a Jacobi sum (`CMCurves/Gauss32.lean`), the form
side is Jacobi's triple product (`CMCurves/Eta32Series.lean`), and they meet at `p = m₀² + 4k²`
(`CMCurves/Modularity32.lean`).

S54 strand C, stages 2(a) and 4 at level 32 (the unpublished plan of S54).
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

namespace TauTrack.CMCurves

open TauTrack TauTrack.EtaQuotients

/-- The exponents of `η(4z)²η(8z)²`. -/
def r32 : ℕ → ℤ := fun d ↦ if d = 4 ∨ d = 8 then 2 else 0

theorem divisors_32 : Nat.divisors 32 = {1, 2, 4, 8, 16, 32} := by decide

/-- **`η(4z)²η(8z)²` as a cusp form of weight 2 on `Γ₁(32)`.** -/
noncomputable def eta32Form : CuspForm ((Gamma1 32).map (mapGL ℝ)) (2 : ℤ) :=
  etaQuotientCuspForm 32 r32 2
    (by rw [divisors_32]; decide)
    (by rw [divisors_32]; decide)
    (by rw [divisors_32]; decide)
    (by
      intro d hd
      rw [divisors_32] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_32]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [r32, Finset.sum_insert])

/-- The value of the cusp form: `η(4τ)²·η(8τ)²`. -/
theorem eta32Form_apply (τ : ℍ) :
    eta32Form τ = η (4 * (τ : ℂ)) ^ 2 * η (8 * (τ : ℂ)) ^ 2 := by
  simp only [eta32Form, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_32]
  norm_num [r32, Finset.prod_insert]

/-- `eta32Series` represents `q∏(1 − q^{4n})²∏(1 − q^{8n})²` on the unit disc. -/
theorem rep_eta32Series :
    Rep eta32Series (fun q ↦ q * (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (q ^ 8) ^ (n + 1))) ^ 2) :=
  (Rep.var.mul ((rep_expand Rep.euler 4 (by norm_num)).pow two_ne_zero)).mul
    ((rep_expand Rep.euler 8 (by norm_num)).pow two_ne_zero)

/-- The product formula, with `q = e^{2πiτ}`. -/
theorem eta32Form_eq_prod (τ : ℍ) :
    eta32Form τ = Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 4) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 8) ^ (n + 1))) ^ 2 := by
  have h1 : Periodic.qParam 24 (4 * (τ : ℂ)) ^ 2 * Periodic.qParam 24 (8 * (τ : ℂ)) ^ 2 =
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
  have h4 := h3 4
  have h8 := h3 8
  push_cast at h4 h8
  rw [eta32Form_apply]
  simp only [ModularForm.eta, h4, h8]
  rw [e, h1]

/-- **The `q`-expansion of the cusp form `η(4z)²η(8z)²` is `eta32Series`.** -/
theorem qExpansion_eta32Form_coeff (n : ℕ) :
    (qExpansion 1 eta32Form).coeff n = ((eta32Series.coeff n : ℤ) : ℂ) := by
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := eta32Form)
    (c := fun n ↦ ((eta32Series.coeff n : ℤ) : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero eta32Form zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma1_map 32)) (fun τ ↦ ?_) n
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := rep_eta32Series _ hq
  beta_reduce at he
  rw [eta32Form_eq_prod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-- **Modularity of `y² = x³ − x` at the primes, with no input.** For every prime `p`, the `p`-th
`q`-expansion coefficient of the cusp form `η(4z)²η(8z)²` of weight 2 and level 32 is the trace of
Frobenius of `y² = x³ − x` over `𝔽_p`. -/
theorem modularity_curve32 (p : ℕ) [Fact p.Prime] :
    (qExpansion 1 eta32Form).coeff p = (((curve32 (ZMod p)).frobeniusTrace : ℤ) : ℂ) := by
  rw [qExpansion_eta32Form_coeff, frobeniusTrace_curve32_eq_coeff]

end TauTrack.CMCurves
