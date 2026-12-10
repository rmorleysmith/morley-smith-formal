module

public import TauTrack.BirchSwinnertonDyer.Curve11
public import TauTrack.Descent.Rank37
public import TauCeti.NumberTheory.ModularForms.LFunction.Parity
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
public import Mathlib.Tactic

/-!
# S51 stage 11 (R4): the analytic half for 37a1, with modularity as the input

* `odd_analyticRank_of_coeff_prime_eq_neg_one`: **a newform of prime level `p`, weight 2 and trivial nebentypus
  with `a_p(f) = −1` has odd analytic rank.** The chain, all TauCeti: `a_p = −ε_p` (Atkin–Lehner at an exact
  divisor, weight 2), `ε_p = ε_N` the Fricke sign (`N = p`), and `(−1)^r = i^k·ε_N` (the functional equation).
* `coeff_prime_mul_neg_one_pow_analyticRank`: for every weight `k > 0`, `a_p·(−1)^r = −i^k·p^{(k−2)/2}`: the
  parity is read off `a_p` (the generalised conjecture of Beilinson–Bloch–Kato predicts a non-torsion cycle in
  `CH^{k/2}` of a Kuga–Sato variety when `r` is odd; that side is not formalised).
* `Modularity37`: the named input: a newform of level 37, weight 2, trivial nebentypus, whose `q`-expansion
  coefficients are the Dirichlet coefficients of `L(E, s)` for `E = 37a1` (Mathlib's `LFunction`, an Euler product of
  local factors).
* `LFunction37_apply_37`: the second named input, `a_37(E) = −1` (non-split multiplicative reduction at 37; checked
  by `scripts/numerics/a37_nonsplit.py`).
* `analyticOrder_odd_37a1`, `finrank_le_analyticOrder_37a1`: under the two inputs, **every continuation of
  `L(E, s)` to a connected open set containing 1 vanishes to odd order at 1, and that order is at least
  `rank E(ℚ) = 1`** (stage 9(c)). This is the inequality `rank ≤ ord` of BSD for 37a1; the reverse (`ord ≤ 1`) is
  Gross–Zagier and Kolyvagin and is not proved here.

The first input is a statement about coefficients. The second is a local computation (non-split multiplicative
reduction at 37), checked by script and not formalised (the route to a coefficient of Mathlib's
`LFunction`: TauCeti's `localPolynomial_eq_of_not_hasGoodReduction` and
`HasMultiplicativeReduction.frobeniusTrace_reduction_eq_neg_one` over `ℚ₃₇`, and the coefficient of an Euler product
at a prime). Under `coeff` the second input is equivalent to root number `−1`, so it carries the parity; what Lean
adds is the chain from `a₃₇` through the Atkin–Lehner and Fricke signs to the functional equation. S51 stage 11, `docs/batches/S51-progress.md`.
-/

@[expose] public section

namespace TauTrack.BirchSwinnertonDyer

open TauTrack.Descent

open HeckeRing.GL2 UpperHalfPlane
open TauCeti.WorkedExamples (curve37a1)

/-- **Odd analytic rank from `a_p = −1` at prime level.** -/
theorem odd_analyticRank_of_coeff_prime_eq_neg_one {p : ℕ} [NeZero p] (hp : p.Prime) (f : Newform p 2)
    (hχ : f.χ = 1) (ha : (qExpansion 1 f.toCuspForm).coeff p = -1) :
    Odd (f.analyticRank (by norm_num : (0 : ℤ) < 2)) := by
  have hpsq : ¬ p ^ 2 ∣ p := by
    intro h
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have h := f.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ hp dvd_rfl hpsq
  rw [ha, show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one, neg_inj] at h
  rw [f.atkinLehnerSign_self hχ] at h
  have hr := f.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign hχ (by norm_num : (0 : ℤ) < 2)
  rw [← h, mul_one, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp [zpow_two]] at hr
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).1 hr

/-- **Parity read off `a_p`, every weight** (prime level `p`, trivial nebentypus, `k > 0`):
`a_p(f) · (−1)^r = −i^k · (√p)^{k−2}`, i.e. `ε_p = −a_p / p^{(k−2)/2}` and the root number `i^k ε_p` is
`−i^k a_p / p^{(k−2)/2}`. At `k = 2` this is `(−1)^r = a_p`. -/
theorem coeff_prime_mul_neg_one_pow_analyticRank {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ} (hk : 0 < k)
    (f : Newform p k) (hχ : f.χ = 1) :
    (qExpansion 1 f.toCuspForm).coeff p * (-1 : ℂ) ^ f.analyticRank hk =
      -(Complex.I ^ k * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2)) := by
  have hpsq : ¬ p ^ 2 ∣ p := by
    intro h
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  rw [f.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ hp dvd_rfl hpsq, f.atkinLehnerSign_self hχ,
    f.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign hχ hk]
  have hε : f.frickeSign hχ * f.frickeSign hχ = 1 := by
    rcases f.frickeSign_eq_one_or_neg_one hχ with h | h <;> simp [h]
  linear_combination (-(Complex.I ^ k * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2))) * hε

/-- **37a1 over `ℚ`**: `y² + y = x³ − x`. -/
noncomputable abbrev E37Q : WeierstrassCurve ℚ := curve37a1.baseChange ℚ

/-- **The input: modularity of 37a1.** A newform of level 37, weight 2 and trivial nebentypus whose coefficients
are the Dirichlet coefficients of `L(E, s)`, together with the local fact `a_37(E) = −1`. Not proved here. -/
structure Modularity37 where
  /-- The newform. -/
  f : Newform 37 2
  /-- Trivial nebentypus (`f` is on `Γ₀(37)`). -/
  hχ : f.χ = 1
  /-- **Modularity**: `a_n(f) = a_n(E)` for every `n`. -/
  coeff : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E37Q.LFunction n : ℂ)
  /-- **The local factor at 37**: `a_37(E) = −1` (non-split multiplicative reduction). -/
  LFunction37_apply_37 : E37Q.LFunction 37 = -1

namespace Modularity37

open TauTrack.Descent

variable (M : Modularity37)
include M

theorem odd_analyticRank : Odd (M.f.analyticRank (by norm_num : (0 : ℤ) < 2)) :=
  odd_analyticRank_of_coeff_prime_eq_neg_one (by norm_num) M.f M.hχ (by
    rw [M.coeff, M.LFunction37_apply_37]; push_cast; ring)

/-- Under modularity, every continuation of `L(E, s)` agrees with `L(f, s)` on its domain. -/
theorem isContinuation_eqOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm) U := by
  refine TauTrack.BirchSwinnertonDyer.eqOn_of_differentiable_of_eq_on_lt_re hF (CuspForm.differentiable_L _ _) (c := 2)
    fun {s} hs => ?_
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm (s := s)
    (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow,
    one_mul] at h
  rw [← h]
  congr 1
  funext n
  simp [M.coeff n]

/-- **The order of vanishing at `s = 1` of every continuation of `L(37a1, s)` is the analytic rank of `f`.** -/
theorem analyticOrderNatAt_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = M.f.analyticRank (by norm_num : (0 : ℤ) < 2) := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num]
  have hev : F =ᶠ[nhds 1] ModularForm.L (by norm_num : (0 : ℤ) < 2) M.f.toCuspForm :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (M.isContinuation_eqOn hF)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]

/-- **The analytic half of rank one for 37a1**: every continuation of `L(E, s)` vanishes to odd order at `1`. -/
theorem analyticOrder_odd_37a1 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    Odd (analyticOrderNatAt F 1) := by
  rw [M.analyticOrderNatAt_eq hF h₁]
  exact M.odd_analyticRank

/-- **`rank E(ℚ) ≤ ord_{s=1} L(E, s)` for 37a1**, with the rank 1 of stage 9(c). -/
theorem finrank_le_analyticOrder_37a1 {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    Module.finrank ℤ E37Q.toAffine.Point ≤ analyticOrderNatAt F 1 := by
  rw [finrank_point_curve37a1]
  exact (M.analyticOrder_odd_37a1 hF h₁).pos

end Modularity37

end TauTrack.BirchSwinnertonDyer
