module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauTrack.EtaQuotients.TauCongruence
import Mathlib.Tactic.NormNum.Prime

/-!
# `η(z)ᵃη(pz)ᵃ` is a cusp form of weight `a` and level `p` when `a(p + 1) = 24`

Step 7(d) proved `τ(n) ≡ c_n (mod p)` with `c_n` the coefficients of the power series
`q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ`. Here the function `η(z)ᵃη(pz)ᵃ` is shown to be a cusp form, by
TauCeti's eta-quotient criterion (`etaQuotientCuspForm`). The two divisibility conditions of the
criterion are both `a(p + 1) = 24`: the equation that makes the congruence work is the one that
makes the product modular.

* `etaPairCuspForm p a h`: the cusp form of weight `a` on `Γ₁(p)`.
* `etaPairCuspForm_apply`, `etaPairCuspForm_ne_zero`: its value is `η(τ)ᵃ·η(pτ)ᵃ`, and it has no
  zero in the upper half-plane.
* `rep_expand`, `rep_etaPairSeries`: the substitution `q ↦ qᵖ` on represented series for any
  `p ≠ 0` (S48 had `p = 11`), and the series of step 7(d) represents the infinite product.
* `etaPairCuspForm_eq_prod`: with `q = e^{2πiτ}` the form is `q∏(1 − qⁿ)ᵃ·∏(1 − q^{pn})ᵃ`. The
  leading `q` is `e^{2πiτ·a(p + 1)/24}`: the same equation a third time.
* `qExpansion_etaPairCuspForm_coeff`: **the `q`-expansion of the cusp form is
  `etaPairSeries p a`.**
* `ramanujanTau_modEq_etaPairCuspForm`: **`τ(n)` is congruent modulo `p` to the `n`-th
  coefficient of a cusp form of weight `a` and level `p`**, for the six pairs
  `(p, a) = (2, 8), (3, 6), (5, 4), (7, 3), (11, 2), (23, 1)`.
* `qExpansion_etaPairCuspForm_eleven`: at `(11, 2)` the `q`-expansion is that of S48's
  `eta11Form`, the newform of level 11.

S52 step 7(d), completed 27 Nov 2026 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

namespace TauTrack.EtaQuotients

open TauTrack

/-- **`η(z)ᵃη(pz)ᵃ` as a cusp form of weight `a` on `Γ₁(p)`**, for a prime `p` with
`a(p + 1) = 24`. -/
noncomputable def etaPairCuspForm (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    CuspForm ((Gamma1 p).map (mapGL ℝ)) (a : ℤ) :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h1p : (1 : ℕ) ≠ p := hp.out.one_lt.ne
  have hz : ((a : ℤ)) * ((p : ℤ) + 1) = 24 := by exact_mod_cast h
  have ha : 0 < (a : ℚ) := by
    have : a ≠ 0 := fun h0 ↦ by simp [h0] at h
    exact_mod_cast Nat.pos_of_ne_zero this
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.out.pos
  etaQuotientCuspForm p (fun _ ↦ (a : ℤ)) (a : ℤ)
    (by rw [hp.out.divisors, Finset.sum_pair h1p]; ring)
    (by rw [hp.out.divisors, Finset.sum_pair h1p]; exact ⟨1, by push_cast; linarith⟩)
    (by
      rw [hp.out.divisors, Finset.sum_pair h1p, Nat.div_one, Nat.div_self hp.out.pos]
      exact ⟨1, by push_cast; linarith⟩)
    (by
      intro d hd
      rw [hp.out.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, hp.out.divisors, Finset.sum_pair h1p, Int.natAbs_natCast]
      rcases hd with rfl | rfl
      · simp only [Nat.gcd_one_right]
        refine lt_of_lt_of_eq (?_ : (0 : ℚ) < a / 24 + a / (24 * p)) (by push_cast; ring)
        exact add_pos (div_pos ha (by norm_num)) (div_pos ha (mul_pos (by norm_num) hpq))
      · simp only [Nat.gcd_one_left, Nat.gcd_self]
        refine lt_of_lt_of_eq (?_ : (0 : ℚ) < a / 24 + (d : ℚ) ^ 2 * a / (24 * d))
          (by push_cast; ring)
        exact add_pos (div_pos ha (by norm_num))
          (div_pos (mul_pos (pow_pos hpq 2) ha) (mul_pos (by norm_num) hpq)))

/-- The value of the cusp form: `η(τ)ᵃ·η(pτ)ᵃ`. -/
theorem etaPairCuspForm_apply (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) (τ : ℍ) :
    etaPairCuspForm p a h τ = η (τ : ℂ) ^ a * η (p * (τ : ℂ)) ^ a := by
  have h1p : (1 : ℕ) ≠ p := hp.out.one_lt.ne
  simp only [etaPairCuspForm, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, hp.out.divisors, Finset.prod_pair h1p]
  simp [zpow_natCast]

/-- The cusp form has no zero in the upper half-plane. -/
theorem etaPairCuspForm_ne_zero (p a : ℕ) [Fact p.Prime] (h : a * (p + 1) = 24) (τ : ℍ) :
    etaPairCuspForm p a h τ ≠ 0 := by
  rw [etaPairCuspForm, coe_etaQuotientCuspForm]
  exact etaQuotient_ne_zero p (fun _ ↦ (a : ℤ)) τ.im_pos

/-- Substitution `q ↦ qᵖ` on represented series, for any `p ≠ 0` (S48 had `p = 11`). -/
theorem rep_expand {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hA : Rep A F) (p : ℕ) (hp : p ≠ 0) :
    Rep (PowerSeries.expand p hp A) (fun q ↦ F (q ^ p)) := by
  intro q hq
  have hqp : ‖q ^ p‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hp
  obtain ⟨sA, eA⟩ := hA (q ^ p) hqp
  have hinj : Injective (fun m : ℕ ↦ p * m) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hab
  have hcomp : ∀ m : ℕ, ((PowerSeries.expand p hp A).coeff (p * m) : ℂ) * q ^ (p * m)
      = (A.coeff m : ℂ) * (q ^ p) ^ m := by
    intro m
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  have hzero : ∀ n ∉ Set.range (fun m : ℕ ↦ p * m),
      ((PowerSeries.expand p hp A).coeff n : ℂ) * q ^ n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_expand_of_not_dvd, Int.cast_zero, zero_mul]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun n hn ↦ by rw [hzero n hn, norm_zero])]
    simpa only [comp_def, hcomp] using sA
  · rw [← hinj.tsum_eq (fun n hn ↦ by
      by_contra hne; exact hn (hzero n hne))]
    simp only [hcomp]
    exact eA

/-- The series `etaPairSeries p a` represents `q∏(1 − qⁿ)ᵃ·∏(1 − q^{pn})ᵃ` on the unit disc. -/
theorem rep_etaPairSeries (p a : ℕ) (hp : p ≠ 0) (ha : a ≠ 0) :
    Rep (etaPairSeries p a hp) (fun q ↦ q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ a *
      (∏' n : ℕ, (1 - (q ^ p) ^ (n + 1))) ^ a) :=
  (Rep.var.mul (Rep.euler.pow ha)).mul ((rep_expand Rep.euler p hp).pow ha)

/-- The product formula: with `q = e^{2πiτ}`, the cusp form is `q∏(1 − qⁿ)ᵃ·∏(1 − q^{pn})ᵃ`. The
factor `q` is `e^{2πiτ·a(p + 1)/24}`. -/
theorem etaPairCuspForm_eq_prod (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24) (τ : ℍ) :
    etaPairCuspForm p a h τ = Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ a *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ p) ^ (n + 1))) ^ a := by
  have hc : (a : ℂ) * ((p : ℂ) + 1) = 24 := by exact_mod_cast h
  have h1 : Periodic.qParam 24 (τ : ℂ) ^ a * Periodic.qParam 24 (p * (τ : ℂ)) ^ a =
      Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (2 * π * I * (τ : ℂ) / 24) * hc
  have h2 : ∀ n : ℕ, eta_q n (τ : ℂ) = Periodic.qParam 1 (τ : ℂ) ^ (n + 1) := fun n ↦ rfl
  have h3 : ∀ n : ℕ, eta_q n (p * (τ : ℂ)) = (Periodic.qParam 1 (τ : ℂ) ^ p) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e : ∀ x y P Q : ℂ, (x * P) ^ a * (y * Q) ^ a = (x ^ a * y ^ a) * P ^ a * Q ^ a := by
    intros; ring
  rw [etaPairCuspForm_apply]
  simp only [ModularForm.eta, h2, h3]
  rw [e, h1]

/-- **The `q`-expansion of the cusp form `η(z)ᵃη(pz)ᵃ` is the integer series `etaPairSeries p a`**
of step 7(d). -/
theorem qExpansion_etaPairCuspForm_coeff (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (n : ℕ) :
    (qExpansion 1 (etaPairCuspForm p a h)).coeff n =
      ((etaPairSeries p a hp.out.ne_zero).coeff n : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at h
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := etaPairCuspForm p a h)
    (c := fun n ↦ ((etaPairSeries p a hp.out.ne_zero).coeff n : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero (etaPairCuspForm p a h) zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma1_map p)) (fun τ ↦ ?_) n
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := rep_etaPairSeries p a hp.out.ne_zero ha _ hq
  beta_reduce at he
  rw [etaPairCuspForm_eq_prod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-- **Ramanujan's `τ` is congruent modulo `p` to the coefficients of a cusp form of weight `a`
and level `p`**, for `a(p + 1) = 24`: the `n`-th coefficient of `etaPairCuspForm p a` is an
integer `c`, and `τ(n) ≡ c (mod p)`. -/
theorem ramanujanTau_modEq_etaPairCuspForm (p a : ℕ) [hp : Fact p.Prime] (h : a * (p + 1) = 24)
    (n : ℕ) :
    ∃ c : ℤ, (qExpansion 1 (etaPairCuspForm p a h)).coeff n = (c : ℂ) ∧
      ramanujanTau n ≡ c [ZMOD p] :=
  ⟨_, qExpansion_etaPairCuspForm_coeff p a h n, ramanujanTau_modEq_etaPair p a h n⟩

/-- At `p = 11`, `a = 2` the cusp form has the `q`-expansion of S48's `eta11Form` (the newform of
level 11, the form of the curve 11a1). -/
theorem qExpansion_etaPairCuspForm_eleven (n : ℕ) :
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    (qExpansion 1 (etaPairCuspForm 11 2 (by norm_num))).coeff n =
      (qExpansion 1 eta11Form).coeff n := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [qExpansion_etaPairCuspForm_coeff, eta11Form_coeff, etaPairSeries_eleven]

end TauTrack.EtaQuotients
