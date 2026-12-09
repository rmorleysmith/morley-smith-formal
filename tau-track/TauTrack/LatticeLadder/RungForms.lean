module

public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
public import TauTrack.CMCurves.KunnethTrace27Form
public import TauTrack.CMCurves.Eta32Form
public import TauTrack.LatticeLadder.AtRhoRungFour
public import TauTrack.LatticeLadder.AtIEtaForm

/-!
# The rungs as cusp forms, and their `L`-functions from the libraries

The rungs of the two ladders (`LatticeLadder/AtRho.lean`, `LatticeLadder/AtI.lean`) were identified as integer power
series. Here those series are the `q`-expansions of cusp forms on the half-plane, and the
`L`-function of each is taken from Mathlib (`ModularForm.L`, D. Loeffler) and TauCeti.

## The forms

At `ρ` (`rung k N = Σ_{α ≡ 1 (3), N(α) = N} (αᵏ + ᾱᵏ)`):
* `eta9Form`: `η(3z)⁸`, weight 4 on `Γ₁(9)`; `two_mul_qExpansion_eta9Form_coeff`:
  `2·a_n = rung 3 n`.
* `eta27CubeForm`: `η(3z)²η(9z)²·Θ_{A₂}(3z)³`, weight 5 on `Γ₁(27)`;
  `two_mul_qExpansion_eta27CubeForm_coeff`: `2·a_n = rung 4 n`.
* (`eta27Form`, `eta27HexForm` of S54 are rungs 1 and 2: `two_mul_qExpansion_eta27Form_coeff`,
  `two_mul_qExpansion_eta27HexForm_coeff`.)

At `i` (`rungI k N = Σ_{α, N(α) = N} (αᵏ + ᾱᵏ)`):
* `eta16Form`: `η(4z)⁶`, weight 3 on `Γ₁(16)`; `two_mul_qExpansion_eta16Form_coeff`:
  `2·a_n = rungI 2 n`.
* `eta32FourForm`: `η(4z)¹⁴/η(8z)⁴`, weight 5 on `Γ₁(32)` (an eta quotient with a negative
  exponent; its order at every cusp is positive); `two_mul_qExpansion_eta32FourForm_coeff`:
  `2·a_n = rungI 4 n`.
* (`eta32Form` of S54 is rung 1: `two_mul_qExpansion_eta32Form_coeff`.)

The eta quotients are cusp forms by TauCeti's criterion `etaQuotientCuspForm`; the `q`-expansions
are read off as in `CMCurves/Eta27Form.lean` (`Rep`). For `η(4z)¹⁴/η(8z)⁴` the series is
`eta32Series·θ(x⁴)⁶` with `θ = Σ(−1)^k x^{k²}`, and `rep_thetaS` gives `θ(q) = E(q)²/E(q²)` on the
disc from Gauss's `P² = P(x²)·θ` (`pent_sq_eq_thetaS`).

## The `L`-functions

For a cusp form `f` of weight `k` on any arithmetic group, Mathlib gives `ModularForm.L hk f`,
entire (`CuspForm.differentiable_L`), with `Σ a_n n^{−s} = h^{−s}·L(f, s)` for `Re s > k/2 + 1`
(`CuspForm.hasSum_L`; `h = 1` on `Γ₁(N)`). TauCeti gives the two-form functional equation
`Λ_N(k − s, f) = iᵏ·Λ_N(s, W_N f)` on `Γ₁(N)` (`frickeCompletedL_functional_equation_gamma1`).

* `hasSum_L_rung_three`, `hasSum_L_rung_four`, `hasSum_L_rungI_two`, `hasSum_L_rungI_four`:
  **`Σ_n (rung k n)·n^{−s} = 2·L(F_k, s)`** on `Re s > (k + 1)/2 + 1`, with `F_k` the cusp form of
  weight `k + 1`.
* `differentiable_L_*`: `L(F_k, ·)` is entire.
* `functional_equation_*`: `Λ_N(k + 1 − s, F_k) = i^{k+1}·Λ_N(s, W_N F_k)`.

Not here: that `W_N F_k` is a multiple of `F_k` (it is, by the transformation of `η` under
`z ↦ −1/z`), which would turn the two-form equation into `s ↔ k + 1 − s` for `F_k` alone; and the
Euler product, for which TauCeti's `Eigenform.L_eulerProduct` needs `F_k` as a full Hecke
eigenform (or, from the lattice, multiplicativity of `rung k` on coprime norms).

S56 plan stage 4(c)–(e) (the unpublished plan of S56).
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack TauTrack.EtaQuotients TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### The eta function at a multiple of `τ` -/

theorem eta_natCast_mul (d : ℕ) (τ : ℂ) :
    η ((d : ℂ) * τ) = Periodic.qParam 24 ((d : ℂ) * τ) *
      ∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ d) ^ (n + 1)) := by
  have h3 : ∀ n : ℕ, eta_q n ((d : ℂ) * τ) = (Periodic.qParam 1 τ ^ d) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, h3]

/-- The Euler product at `qᵈ` does not vanish, `q = e^{2πiτ}`. -/
theorem euler_qParam_ne_zero (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    ∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ d) ^ (n + 1)) ≠ 0 := by
  have h : η ((d : ℂ) * (τ : ℂ)) ≠ 0 := _root_.ModularForm.eta_ne_zero <| by
    simpa using mul_pos (Nat.cast_pos.2 hd) τ.im_pos
  rw [eta_natCast_mul] at h
  exact right_ne_zero_of_mul h

/-- A series is the `q`-expansion of a form on `Γ₁(N)` once it sums to the form. -/
theorem qExpansion_coeff_of_rep {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (A : ℤ⟦X⟧) {F : ℂ → ℂ} (hA : Rep A F)
    (hF : ∀ τ : ℍ, f τ = F (Periodic.qParam 1 (τ : ℂ))) (n : ℕ) :
    (qExpansion 1 f).coeff n = ((A.coeff n : ℤ) : ℂ) := by
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := f)
    (c := fun n ↦ ((A.coeff n : ℤ) : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero f zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)) (fun τ ↦ ?_) n
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := hA _ hq
  rw [hF, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-! ### `η(3z)⁸`: the third rung at `ρ` -/

/-- The exponents of `η(3z)⁸`. -/
def r9 : ℕ → ℤ := fun d ↦ if d = 3 then 8 else 0

theorem divisors_9 : Nat.divisors 9 = {1, 3, 9} := by decide

/-- **`η(3z)⁸` as a cusp form of weight 4 on `Γ₁(9)`.** -/
noncomputable def eta9Form : CuspForm ((Gamma1 9).map (mapGL ℝ)) (4 : ℤ) :=
  etaQuotientCuspForm 9 r9 4
    (by rw [divisors_9]; decide)
    (by rw [divisors_9]; decide)
    (by rw [divisors_9]; decide)
    (by
      intro d hd
      rw [divisors_9] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_9]
      rcases hd with rfl | rfl | rfl <;>
        norm_num [r9, Finset.sum_insert])

theorem eta9Form_apply (τ : ℍ) : eta9Form τ = η (3 * (τ : ℂ)) ^ 8 := by
  simp only [eta9Form, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_9]
  norm_num [r9, Finset.prod_insert]

theorem rep_eta9Series :
    Rep eta9Series (fun q ↦ q * (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 8) :=
  Rep.var.mul ((rep_expand Rep.euler 3 (by norm_num)).pow (by norm_num))

theorem eta9Form_eq_prod (τ : ℍ) :
    eta9Form τ = Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 3) ^ (n + 1))) ^ 8 := by
  have h1 : Periodic.qParam 24 (3 * (τ : ℂ)) ^ 8 = Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h := eta_natCast_mul 3 (τ : ℂ)
  push_cast at h
  rw [eta9Form_apply, h, mul_pow, h1]

/-- **The `q`-expansion of `η(3z)⁸` is `eta9Series`.** -/
theorem qExpansion_eta9Form_coeff (n : ℕ) :
    (qExpansion 1 eta9Form).coeff n = ((eta9Series.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep eta9Form eta9Series rep_eta9Series eta9Form_eq_prod n

/-- **The third rung at `ρ` is the cusp form `η(3z)⁸`**: `2·a_n = Σ (α³ + ᾱ³)`. -/
theorem two_mul_qExpansion_eta9Form_coeff (n : ℕ) :
    2 * (qExpansion 1 eta9Form).coeff n = ((rung 3 n : ℤ) : ℂ) := by
  rw [qExpansion_eta9Form_coeff, rung_three]
  push_cast
  rfl

/-! ### Rungs 1, 2, 4 at `ρ` -/

theorem two_mul_qExpansion_eta27Form_coeff (n : ℕ) :
    2 * (qExpansion 1 eta27Form).coeff n = ((rung 1 n : ℤ) : ℂ) := by
  rw [qExpansion_eta27Form_coeff, rung_one]
  push_cast
  rfl

theorem two_mul_qExpansion_eta27HexForm_coeff (n : ℕ) :
    2 * (qExpansion 1 eta27HexForm).coeff n = ((rung 2 n : ℤ) : ℂ) := by
  rw [qExpansion_eta27HexForm_coeff, rung_two]
  push_cast
  rfl

/-- **The cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)³` of weight 5 on `Γ₁(27)`.** -/
noncomputable def eta27CubeForm : CuspForm ((Gamma1 27).map (mapGL ℝ)) (5 : ℤ) :=
  ((eta27HexForm.mulModularForm thetaA2Three).mulModularForm thetaA2Three).mcast (by norm_num)

/-- **Its `q`-expansion is `eta27CubeSeries`.** -/
theorem qExpansion_eta27CubeForm_coeff (n : ℕ) :
    (qExpansion 1 eta27CubeForm).coeff n = ((eta27CubeSeries.coeff n : ℤ) : ℂ) := by
  have h1 : qExpansion 1 eta27HexForm = PowerSeries.map (Int.castRingHom ℂ) eta27HexSeries := by
    ext m; rw [qExpansion_eta27HexForm_coeff, coeff_map]; rfl
  have h2 : qExpansion 1 thetaA2Three =
      PowerSeries.map (Int.castRingHom ℂ) (expand 3 (by norm_num) thetaHex) := by
    ext m; rw [qExpansion_thetaA2Three_coeff, coeff_map]; rfl
  have hp := TauCeti.one_mem_strictPeriods_Gamma1_map 27
  have h4 : qExpansion 1 (eta27HexForm.mulModularForm thetaA2Three) =
      PowerSeries.map (Int.castRingHom ℂ) (eta27HexSeries * expand 3 (by norm_num) thetaHex) := by
    have h3 : (⇑(eta27HexForm.mulModularForm thetaA2Three) : ℍ → ℂ) =
        ⇑eta27HexForm * ⇑thetaA2Three := rfl
    rw [h3, ModularForm.qExpansion_mul_coe one_pos hp eta27HexForm thetaA2Three, h1, h2, ← map_mul]
  have h5 : (⇑eta27CubeForm : ℍ → ℂ) =
      ⇑(eta27HexForm.mulModularForm thetaA2Three) * ⇑thetaA2Three := rfl
  rw [h5, ModularForm.qExpansion_mul_coe one_pos hp
    (eta27HexForm.mulModularForm thetaA2Three) thetaA2Three, h4, h2, ← map_mul, coeff_map]
  have e : eta27HexSeries * expand 3 (by norm_num) thetaHex * expand 3 (by norm_num) thetaHex =
      eta27CubeSeries := by
    rw [eta27HexSeries, eta27CubeSeries]; ring
  rw [e]
  rfl

/-- **The fourth rung at `ρ` is the cusp form `η(3z)²η(9z)²·Θ_{A₂}(3z)³`.** -/
theorem two_mul_qExpansion_eta27CubeForm_coeff (n : ℕ) :
    2 * (qExpansion 1 eta27CubeForm).coeff n = ((rung 4 n : ℤ) : ℂ) := by
  rw [qExpansion_eta27CubeForm_coeff, rung_four]
  push_cast
  rfl

/-! ### `η(4z)⁶`: the second rung at `i` -/

/-- The exponents of `η(4z)⁶`. -/
def r16 : ℕ → ℤ := fun d ↦ if d = 4 then 6 else 0

theorem divisors_16 : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide

/-- **`η(4z)⁶` as a cusp form of weight 3 on `Γ₁(16)`.** -/
noncomputable def eta16Form : CuspForm ((Gamma1 16).map (mapGL ℝ)) (3 : ℤ) :=
  etaQuotientCuspForm 16 r16 3
    (by rw [divisors_16]; decide)
    (by rw [divisors_16]; decide)
    (by rw [divisors_16]; decide)
    (by
      intro d hd
      rw [divisors_16] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_16]
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [r16, Finset.sum_insert])

theorem eta16Form_apply (τ : ℍ) : eta16Form τ = η (4 * (τ : ℂ)) ^ 6 := by
  simp only [eta16Form, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_16]
  norm_num [r16, Finset.prod_insert]

theorem rep_eta16Series :
    Rep eta16Series (fun q ↦ q * (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) ^ 6) :=
  Rep.var.mul ((rep_expand Rep.euler 4 (by norm_num)).pow (by norm_num))

theorem eta16Form_eq_prod (τ : ℍ) :
    eta16Form τ = Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 4) ^ (n + 1))) ^ 6 := by
  have h1 : Periodic.qParam 24 (4 * (τ : ℂ)) ^ 6 = Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h := eta_natCast_mul 4 (τ : ℂ)
  push_cast at h
  rw [eta16Form_apply, h, mul_pow, h1]

/-- **The `q`-expansion of `η(4z)⁶` is `eta16Series`.** -/
theorem qExpansion_eta16Form_coeff (n : ℕ) :
    (qExpansion 1 eta16Form).coeff n = ((eta16Series.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep eta16Form eta16Series rep_eta16Series eta16Form_eq_prod n

/-- **The second rung at `i` is the cusp form `η(4z)⁶`.** -/
theorem two_mul_qExpansion_eta16Form_coeff (n : ℕ) :
    2 * (qExpansion 1 eta16Form).coeff n = ((rungI 2 n : ℤ) : ℂ) := by
  rw [qExpansion_eta16Form_coeff, rungI_two]
  push_cast
  rfl

theorem two_mul_qExpansion_eta32Form_coeff (n : ℕ) :
    2 * (qExpansion 1 eta32Form).coeff n = ((rungI 1 n : ℤ) : ℂ) := by
  rw [qExpansion_eta32Form_coeff, rungI_one]
  push_cast
  rfl

/-! ### `θ = Σ(−1)^k x^{k²}` on the disc -/

theorem norm_coeff_thetaS_le (n : ℕ) : ‖((thetaS.coeff n : ℤ) : ℂ)‖ ≤ 2 := by
  rw [← thetaSigned_eq, thetaSigned, coeff_mk]
  split_ifs
  · simp
  · simp
  · simp

/-- The sum of `θ` on the disc. -/
noncomputable def thetaFun (q : ℂ) : ℂ := ∑' n : ℕ, (thetaS.coeff n : ℂ) * q ^ n

theorem rep_thetaS : Rep thetaS thetaFun := by
  intro q hq
  refine ⟨?_, rfl⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_thetaS_le n) (pow_nonneg (norm_nonneg _) _)

/-- Gauss: `E(q²)·θ(q) = E(q)²` on the disc. -/
theorem euler_sq_mul_thetaFun {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * thetaFun q = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 := by
  have h1 := ((rep_expand Rep.euler 2 two_ne_zero).mul rep_thetaS) q hq
  have h2 := (Rep.euler.pow two_ne_zero) q hq
  rw [← pent_sq_eq_thetaS] at h1
  exact h1.2.symm.trans h2.2

/-! ### `η(4z)¹⁴/η(8z)⁴`: the fourth rung at `i` -/

/-- The exponents of `η(4z)¹⁴/η(8z)⁴`. -/
def r32four : ℕ → ℤ := fun d ↦ if d = 4 then 14 else if d = 8 then -4 else 0

/-- **`η(4z)¹⁴/η(8z)⁴` as a cusp form of weight 5 on `Γ₁(32)`.** -/
noncomputable def eta32FourForm : CuspForm ((Gamma1 32).map (mapGL ℝ)) (5 : ℤ) :=
  etaQuotientCuspForm 32 r32four 5
    (by rw [divisors_32]; decide)
    (by rw [divisors_32]; decide)
    (by rw [divisors_32]; decide)
    (by
      intro d hd
      rw [divisors_32] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_32]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [r32four, Finset.sum_insert])

theorem eta32FourForm_apply (τ : ℍ) :
    eta32FourForm τ = η (4 * (τ : ℂ)) ^ 14 * (η (8 * (τ : ℂ)) ^ 4)⁻¹ := by
  simp only [eta32FourForm, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply, divisors_32]
  norm_num [r32four, Finset.prod_insert]

theorem rep_eta32FourSeries :
    Rep (eta32Series * (expand 4 (by norm_num) thetaS) ^ 6)
      (fun q ↦ (q * (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q ^ 8) ^ (n + 1))) ^ 2) * thetaFun (q ^ 4) ^ 6) :=
  rep_eta32Series.mul ((rep_expand rep_thetaS 4 (by norm_num)).pow (by norm_num))

theorem eta32FourForm_eq_prod (τ : ℍ) :
    eta32FourForm τ = (Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 4) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 8) ^ (n + 1))) ^ 2) *
        thetaFun (Periodic.qParam 1 (τ : ℂ) ^ 4) ^ 6 := by
  set q := Periodic.qParam 1 (τ : ℂ) with hq
  have hq1 : ‖q‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by norm_num)
  have h1 : Periodic.qParam 24 (4 * (τ : ℂ)) ^ 14 * (Periodic.qParam 24 (8 * (τ : ℂ)) ^ 4)⁻¹ =
      q := by
    simp only [hq, Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h4 := eta_natCast_mul 4 (τ : ℂ)
  have h8 := eta_natCast_mul 8 (τ : ℂ)
  push_cast at h4 h8
  have hE8 : ∏' n : ℕ, (1 - (q ^ 8) ^ (n + 1)) ≠ 0 := euler_qParam_ne_zero 8 (by norm_num) τ
  have hG := euler_sq_mul_thetaFun hq4
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at hG
  have hQ8 : Periodic.qParam 24 (8 * (τ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [eta32FourForm_apply, h4, h8, ← hq]
  set E4 := ∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1)) with hE4
  set E8 := ∏' n : ℕ, (1 - (q ^ 8) ^ (n + 1)) with hE8'
  set T := thetaFun (q ^ 4) with hT
  set Q4 := Periodic.qParam 24 (4 * (τ : ℂ))
  set Q8 := Periodic.qParam 24 (8 * (τ : ℂ))
  have hT' : T = E4 ^ 2 / E8 := by
    rw [eq_div_iff hE8, mul_comm]; exact hG
  rw [hT', ← h1]
  field_simp

/-- **The `q`-expansion of `η(4z)¹⁴/η(8z)⁴` is `eta32Series·θ(x⁴)⁶`.** -/
theorem qExpansion_eta32FourForm_coeff (n : ℕ) :
    (qExpansion 1 eta32FourForm).coeff n =
      (((eta32Series * (expand 4 (by norm_num) thetaS) ^ 6).coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep eta32FourForm _ rep_eta32FourSeries eta32FourForm_eq_prod n

/-- **The fourth rung at `i` is the cusp form `η(4z)¹⁴/η(8z)⁴`.** -/
theorem two_mul_qExpansion_eta32FourForm_coeff (n : ℕ) :
    2 * (qExpansion 1 eta32FourForm).coeff n = ((rungI 4 n : ℤ) : ℂ) := by
  rw [qExpansion_eta32FourForm_coeff, rungI_four_eta]
  push_cast
  rfl

/-! ### The `L`-functions -/

section LFunction

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- On `Γ₁(N)`: if `2·a_n = r n` for the `q`-expansion of a cusp form `f` of weight `k > 0`, then
`Σ r(n)·n^{−s} = 2·L(f, s)` for `Re s > k/2 + 1`. (Mathlib's `CuspForm.hasSum_L` at width 1.) -/
theorem hasSum_L_of_two_mul (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hk : 0 < k)
    (r : ℕ → ℤ) (hr : ∀ n, 2 * (qExpansion 1 f).coeff n = ((r n : ℤ) : ℂ)) {s : ℂ}
    (hs : k / 2 + 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((r n : ℤ) : ℂ) / (n : ℂ) ^ s) (2 * ModularForm.L hk f s) := by
  have h := (CuspForm.hasSum_L hk f hs).mul_left 2
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  convert h using 2 with n
  rw [← hr n, mul_div_assoc]

end LFunction

/-- **`Σ (rung 3 n)·n^{−s} = 2·L(η(3z)⁸, s)`** for `Re s > 3`. -/
theorem hasSum_L_rung_three {s : ℂ} (hs : 3 < s.re) :
    HasSum (fun n : ℕ ↦ ((rung 3 n : ℤ) : ℂ) / (n : ℂ) ^ s)
      (2 * ModularForm.L (by norm_num : (0 : ℤ) < 4) eta9Form s) :=
  hasSum_L_of_two_mul eta9Form _ _ two_mul_qExpansion_eta9Form_coeff (by push_cast; linarith)

/-- `L(η(3z)⁸, ·)` is entire. -/
theorem differentiable_L_rung_three :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 4) eta9Form) :=
  CuspForm.differentiable_L _ _

/-- Hecke's two-form functional equation for `η(3z)⁸` at level 9. -/
theorem functional_equation_rung_three (s : ℂ) :
    CuspForm.frickeCompletedL eta9Form ((9 : ℕ).toPNat (NeZero.pos 9)) (((4 : ℤ) : ℂ) - s) =
      Complex.I ^ (4 : ℤ) * CuspForm.frickeCompletedL (normalizedFrickeOperatorCusp 4 eta9Form)
        ((9 : ℕ).toPNat (NeZero.pos 9)) s :=
  CuspForm.frickeCompletedL_functional_equation_gamma1 eta9Form s

/-- **`Σ (rung 4 n)·n^{−s} = 2·L(η(3z)²η(9z)²Θ_{A₂}(3z)³, s)`** for `Re s > 7/2`. -/
theorem hasSum_L_rung_four {s : ℂ} (hs : 7 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ ((rung 4 n : ℤ) : ℂ) / (n : ℂ) ^ s)
      (2 * ModularForm.L (by norm_num : (0 : ℤ) < 5) eta27CubeForm s) :=
  hasSum_L_of_two_mul eta27CubeForm _ _ two_mul_qExpansion_eta27CubeForm_coeff
    (by push_cast; linarith)

theorem differentiable_L_rung_four :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 5) eta27CubeForm) :=
  CuspForm.differentiable_L _ _

theorem functional_equation_rung_four (s : ℂ) :
    CuspForm.frickeCompletedL eta27CubeForm ((27 : ℕ).toPNat (NeZero.pos 27))
        (((5 : ℤ) : ℂ) - s) =
      Complex.I ^ (5 : ℤ) * CuspForm.frickeCompletedL
        (normalizedFrickeOperatorCusp 5 eta27CubeForm) ((27 : ℕ).toPNat (NeZero.pos 27)) s :=
  CuspForm.frickeCompletedL_functional_equation_gamma1 eta27CubeForm s

/-- **`Σ (rungI 2 n)·n^{−s} = 2·L(η(4z)⁶, s)`** for `Re s > 5/2`. -/
theorem hasSum_L_rungI_two {s : ℂ} (hs : 5 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ ((rungI 2 n : ℤ) : ℂ) / (n : ℂ) ^ s)
      (2 * ModularForm.L (by norm_num : (0 : ℤ) < 3) eta16Form s) :=
  hasSum_L_of_two_mul eta16Form _ _ two_mul_qExpansion_eta16Form_coeff (by push_cast; linarith)

theorem differentiable_L_rungI_two :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta16Form) :=
  CuspForm.differentiable_L _ _

theorem functional_equation_rungI_two (s : ℂ) :
    CuspForm.frickeCompletedL eta16Form ((16 : ℕ).toPNat (NeZero.pos 16)) (((3 : ℤ) : ℂ) - s) =
      Complex.I ^ (3 : ℤ) * CuspForm.frickeCompletedL (normalizedFrickeOperatorCusp 3 eta16Form)
        ((16 : ℕ).toPNat (NeZero.pos 16)) s :=
  CuspForm.frickeCompletedL_functional_equation_gamma1 eta16Form s

/-- **`Σ (rungI 4 n)·n^{−s} = 2·L(η(4z)¹⁴/η(8z)⁴, s)`** for `Re s > 7/2`. -/
theorem hasSum_L_rungI_four {s : ℂ} (hs : 7 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ ((rungI 4 n : ℤ) : ℂ) / (n : ℂ) ^ s)
      (2 * ModularForm.L (by norm_num : (0 : ℤ) < 5) eta32FourForm s) :=
  hasSum_L_of_two_mul eta32FourForm _ _ two_mul_qExpansion_eta32FourForm_coeff
    (by push_cast; linarith)

theorem differentiable_L_rungI_four :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 5) eta32FourForm) :=
  CuspForm.differentiable_L _ _

theorem functional_equation_rungI_four (s : ℂ) :
    CuspForm.frickeCompletedL eta32FourForm ((32 : ℕ).toPNat (NeZero.pos 32))
        (((5 : ℤ) : ℂ) - s) =
      Complex.I ^ (5 : ℤ) * CuspForm.frickeCompletedL
        (normalizedFrickeOperatorCusp 5 eta32FourForm) ((32 : ℕ).toPNat (NeZero.pos 32)) s :=
  CuspForm.frickeCompletedL_functional_equation_gamma1 eta32FourForm s

end TauTrack.LatticeLadder
