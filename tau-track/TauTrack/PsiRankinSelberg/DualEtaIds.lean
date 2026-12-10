module

public import TauTrack.PsiRankinSelberg.DualOrbits

/-!
# The two averages of `f₂` as eta quotients

S69 stage 5(c), piece (d) (`docs/S69-RANKIN-SELBERG-P.md`). Piece (c) (`DualOrbits`) left the dual
integral as two integrals against the averages

* `A₁f₂ = Σ_{j < 4} e(j/4) f₂(z − j/4)` (`shiftAvg 3 4`), four times the part of `f₂` on
  `n ≡ 1 (4)`, and
* `A₀f₂ = Σ_{k < 12} e(k/12) f₂(z − k/12)` (`shiftAvg 1 12`), twelve times the part on
  `n ≡ 1 (12)`.

Here they become eta quotients, which the Fricke involution and `σ = (1, 0; 36, 1)` move.

* **`η(τ + 1/2) η(τ) η(4τ) = e^{πi/24} η(2τ)³`** (`eta_add_half`): the products
  `∏(1 + qⁿ)`, `∏(1 + q^{2n+1})`, `∏(1 + q^{2n})` of TauCeti's `eta_two_mul` and
  `eta_add_one_div_two` (Euler's even/odd split, `tprod_one_add_split`).
* **`f₂(z + 1/2) = −f₂(z)`** and **`f₂(z + 1/4) = i Q(z)`** with
  `Q = η(4z)⁹η(12z)⁹ / (η(2z)η(8z)η(6z)η(24z))³` (`qEta`), so **`A₁f₂ = 2(f₂ + Q)`**
  (`shiftAvg_three_four`).
* **The coefficients.** `bₙ = 0` for even `n` (`f₂ = q·S(q²)`) and for `n ≡ 2 (3)`
  (`a² + 3b² ≢ 2`), and **`b_{3m} = −3 bₘ`** (`coeff_eta26Series_three_mul`: `(a, b) ↦ (3b, a)`,
  multiplication by `√−3`, carries the points of norm `m` onto those of norm `3m` and multiplies
  `a² − 3b²` by `−3`). With the `q`-expansions of `f₂(dz + x)` (`hasSum_f2C`) this gives
  **`A₀f₂ = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))`** (`shiftAvg_one_twelve`), coefficient by coefficient.
* **The Fricke duals.** `f₂ | W₁₂ = f₂` and `Q | W₂₄ = Q(·/2)` up to `24√3(−iτ)³`
  (`f2C_fricke`, `qEta_fricke`), so at `Wu = −1/(144u)`:
  **`A₀f₂(Wu) = 24√3 i u³ (10368 f₂(12u) + 1296 Q(3u) + 1152 f₂(4u) − 144 Q(u))`**
  (`shiftAvg_one_twelve_frickePt`); and `g(Wu) = −48√3 u² (g + h)(u)`,
  `(g + h)(Wu) = −144√3 u² g(u)` (`f1G_frickePt`, `f1G_add_f1H_frickePt`).
* **`σ = (1, 0; 36, 1)`** (`sigma36 ∈ Γ₀(12)`) is `W₁₄₄ T^{−1/4} W₁₄₄`, so no Dedekind sums are
  needed: **`f₂(σu) = (36u + 1)³ f₂(u)`**, **`Q(σu) = 8i (36u + 1)³ f₂(4u)`**, hence
  **`A₁f₂(σu) = 2(36u + 1)³ (f₂(u) + 8i f₂(4u))`** (`shiftAvg_three_four_sigma`), and
  **`g(σu) = −i (36u + 1)² g(u)`** (`f1G_sigma`).

Standard axioms only.
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup ModularForm
open scoped Real ModularForm MatrixGroups

namespace TauTrack.PsiRankinSelberg.DualEtaIds

open TauTrack TauTrack.PsiRankinSelberg Eta26Form EtaFricke DualOrbits F1Form F1Shifts

/-! ### `η(τ + 1/2)` -/

/-- **Euler's even/odd split**: `∏(1 + qⁿ⁺¹) = ∏(1 + q^{2n+1}) ∏(1 + (q²)ⁿ⁺¹)` for `‖q‖ < 1`. -/
theorem tprod_one_add_split {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ (n + 1)) =
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q]
  have h1 : Summable fun n : ℕ ↦ q ^ (2 * n + 1) :=
    ((summable_geometric_of_norm_lt_one hq2).mul_left q).congr fun n ↦ by
      rw [← pow_mul, ← pow_succ']
  have h2 : Summable fun n : ℕ ↦ (q ^ 2) ^ (n + 1) :=
    ((summable_geometric_of_norm_lt_one hq2).mul_left (q ^ 2)).congr fun n ↦ by
      rw [← pow_succ']
  have he : (fun k : ℕ ↦ 1 + q ^ (2 * k + 1 + 1)) = fun k ↦ 1 + (q ^ 2) ^ (k + 1) := by
    funext k
    rw [← pow_mul]
    ring_nf
  have hmo : Multipliable fun k : ℕ ↦ 1 + q ^ (2 * k + 1 + 1) := by
    rw [he]
    exact Complex.multipliable_one_add_of_summable h2
  rw [← tprod_even_mul_odd (f := fun n : ℕ ↦ 1 + q ^ (n + 1))
    (Complex.multipliable_one_add_of_summable h1) hmo]
  rw [he]

/-- **`η(τ + 1/2) η(τ) η(4τ) = e^{πi/24} η(2τ)³`** on the upper half-plane. -/
theorem eta_add_half {τ : ℂ} (hτ : 0 < τ.im) :
    η (τ + 1 / 2) * η τ * η (4 * τ) = cexp (π * I / 24) * η (2 * τ) ^ 3 := by
  have h2τ : 0 < (2 * τ).im := by
    rw [show (2 * τ).im = 2 * τ.im by simp]
    positivity
  have hA := eta_two_mul hτ
  have hC := eta_two_mul h2τ
  have hB := eta_add_one_div_two h2τ
  have hq2 : cexp (2 * π * I * (2 * τ)) = cexp (2 * π * I * τ) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hq1 : cexp (π * I * (2 * τ)) = cexp (2 * π * I * τ) := by
    congr 1
    ring
  have hnorm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  rw [hq2, show 2 * (2 * τ) = 4 * τ by ring] at hC
  rw [hq1, show (2 * τ + 1) / 2 = τ + 1 / 2 by ring] at hB
  rw [tprod_one_add_split hnorm] at hA
  have he : cexp (-(π * I * (2 * τ) / 24)) * cexp (π * I * (2 * τ) / 12) = cexp (π * I * τ / 12) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hB, hC]
  linear_combination (cexp (π * I / 24) * η (2 * τ) ^ 2 * η τ *
    (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (2 * n + 1))) *
    ∏' n : ℕ, (1 + (cexp (2 * π * I * τ) ^ 2) ^ (n + 1))) * he -
    (cexp (π * I / 24) * η (2 * τ) ^ 2) * hA

/-! ### `f₂` and `Q` on `ℂ` -/

/-- `f₂ = η(2w)³η(6w)³` as a function on `ℂ`. -/
noncomputable def f2C (w : ℂ) : ℂ := η (2 * w) ^ 3 * η (6 * w) ^ 3

theorem eta26Form_eq_f2C (z : ℍ) : eta26Form z = f2C z := eta26Form_apply z

theorem eta26Form_vadd_eq (x : ℝ) (z : ℍ) : eta26Form (x +ᵥ z) = f2C ((z : ℂ) + x) := by
  rw [eta26Form_apply, UpperHalfPlane.coe_vadd, f2C, add_comm (x : ℂ)]

/-- The exponents of `Q = η(4z)⁹η(12z)⁹ / (η(2z)η(8z)η(6z)η(24z))³`. -/
def rQ : ℕ → ℤ := fun d ↦ if d = 4 ∨ d = 12 then 9 else if d = 2 ∨ d = 6 ∨ d = 8 ∨ d = 24 then -3 else 0

theorem divisors_24 : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide

/-- **`Q = η(4z)⁹η(12z)⁹ / (η(2z)η(8z)η(6z)η(24z))³`**, an eta quotient of level 24. -/
noncomputable def qEta (w : ℂ) : ℂ := etaQuotient 24 rQ w

theorem qEta_apply (w : ℂ) :
    qEta w = η (4 * w) ^ 9 * η (12 * w) ^ 9 *
      ((η (2 * w) * η (8 * w) * η (6 * w) * η (24 * w)) ^ 3)⁻¹ := by
  rw [qEta, etaQuotient_apply, divisors_24]
  simp only [rQ]
  norm_num [zpow_neg, Finset.prod_insert]
  ring

theorem cexp_pi_I_twelve_mul (n : ℤ) (w : ℂ) : η (w + n) = cexp (π * I * n / 12) * η w :=
  TauCeti.ModularForm.eta_add_intCast w n

/-- **`f₂(w + 1) = f₂(w)`.** -/
theorem f2C_add_one (w : ℂ) : f2C (w + 1) = f2C w := by
  have h2 := cexp_pi_I_twelve_mul 2 (2 * w)
  have h6 := cexp_pi_I_twelve_mul 6 (6 * w)
  rw [f2C, f2C, show 2 * (w + 1) = 2 * w + ((2 : ℤ) : ℂ) by push_cast; ring,
    show 6 * (w + 1) = 6 * w + ((6 : ℤ) : ℂ) by push_cast; ring, h2, h6]
  have hc : cexp (π * I * ((2 : ℤ) : ℂ) / 12) ^ 3 * cexp (π * I * ((6 : ℤ) : ℂ) / 12) ^ 3 = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  linear_combination (η (2 * w) ^ 3 * η (6 * w) ^ 3) * hc

/-- **`f₂(w + 1/2) = −f₂(w)`.** -/
theorem f2C_add_half (w : ℂ) : f2C (w + 1 / 2) = -f2C w := by
  have h2 := cexp_pi_I_twelve_mul 1 (2 * w)
  have h6 := cexp_pi_I_twelve_mul 3 (6 * w)
  rw [f2C, f2C, show 2 * (w + 1 / 2) = 2 * w + ((1 : ℤ) : ℂ) by push_cast; ring,
    show 6 * (w + 1 / 2) = 6 * w + ((3 : ℤ) : ℂ) by push_cast; ring, h2, h6]
  have hc : cexp (π * I * ((1 : ℤ) : ℂ) / 12) ^ 3 * cexp (π * I * ((3 : ℤ) : ℂ) / 12) ^ 3 = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  linear_combination (η (2 * w) ^ 3 * η (6 * w) ^ 3) * hc

theorem im_mul_pos {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) : 0 < ((a : ℂ) * w).im := by
  simpa [Complex.im_ofReal_mul] using mul_pos ha hw

theorem eta_ne_zero_of_im {w : ℂ} (hw : 0 < w.im) : η w ≠ 0 := ModularForm.eta_ne_zero hw

/-- **`f₂(w + 1/4) = i Q(w)`**: the quarter shift of `f₂` is the eta quotient `Q`, whose
coefficients are `χ₋₄(n) bₙ`. -/
theorem f2C_add_quarter {w : ℂ} (hw : 0 < w.im) : f2C (w + 1 / 4) = I * qEta w := by
  have hpos : ∀ a : ℕ, 0 < a → η ((a : ℂ) * w) ≠ 0 := fun a ha ↦
    eta_ne_zero_of_im (by exact_mod_cast im_mul_pos (a := a) (by exact_mod_cast ha) hw)
  have hD : η (2 * w) * η (8 * w) * η (6 * w) * η (24 * w) ≠ 0 := by
    have := hpos 2 (by norm_num); have := hpos 8 (by norm_num)
    have := hpos 6 (by norm_num); have := hpos 24 (by norm_num)
    push_cast at *
    positivity
  have hA := eta_add_half (τ := 2 * w) (by exact_mod_cast im_mul_pos (a := 2) (by norm_num) hw)
  have hB := eta_add_half (τ := 6 * w) (by exact_mod_cast im_mul_pos (a := 6) (by norm_num) hw)
  rw [show (4 : ℂ) * (2 * w) = 8 * w by ring, show (2 : ℂ) * (2 * w) = 4 * w by ring] at hA
  rw [show (4 : ℂ) * (6 * w) = 24 * w by ring, show (2 : ℂ) * (6 * w) = 12 * w by ring] at hB
  have hc : cexp (π * I / 12) ^ 3 * cexp (π * I / 24) ^ 6 = I := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have key : (η (2 * w + 1 / 2) ^ 3 * (cexp (π * I / 12) * η (6 * w + 1 / 2)) ^ 3) *
      (η (2 * w) * η (8 * w) * η (6 * w) * η (24 * w)) ^ 3 =
      I * (η (4 * w) ^ 9 * η (12 * w) ^ 9) := by
    set P := η (2 * w + 1 / 2) * η (2 * w) * η (8 * w)
    set R := η (6 * w + 1 / 2) * η (6 * w) * η (24 * w)
    set A := cexp (π * I / 24) * η (4 * w) ^ 3
    set B := cexp (π * I / 24) * η (12 * w) ^ 3
    linear_combination cexp (π * I / 12) ^ 3 * (P ^ 2 + P * A + A ^ 2) * R ^ 3 * hA +
      cexp (π * I / 12) ^ 3 * A ^ 3 * (R ^ 2 + R * B + B ^ 2) * hB +
      η (4 * w) ^ 9 * η (12 * w) ^ 9 * hc
  rw [qEta_apply, f2C, show 2 * (w + 1 / 4) = 2 * w + 1 / 2 by ring,
    show 6 * (w + 1 / 4) = (6 * w + 1 / 2) + 1 by ring, TauCeti.ModularForm.eta_add_one,
    ← mul_assoc, ← key, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hD), mul_one]

/-- `f₂(w − 1/4) = −i Q(w)`. -/
theorem f2C_sub_quarter {w : ℂ} (hw : 0 < w.im) : f2C (w - 1 / 4) = -(I * qEta w) := by
  have h := f2C_add_half (w - 1 / 4)
  rw [show w - 1 / 4 + 1 / 2 = w + 1 / 4 by ring, f2C_add_quarter hw] at h
  linear_combination h

/-- `f₂(w − 1/2) = −f₂(w)`. -/
theorem f2C_sub_half (w : ℂ) : f2C (w - 1 / 2) = -f2C w := by
  have h := f2C_add_half (w - 1 / 2)
  rw [show w - 1 / 2 + 1 / 2 = w by ring] at h
  linear_combination h

/-- `f₂(w − 3/4) = i Q(w)`. -/
theorem f2C_sub_three_quarters {w : ℂ} (hw : 0 < w.im) : f2C (w - 3 / 4) = I * qEta w := by
  have h := f2C_add_one (w - 3 / 4)
  rw [show w - 3 / 4 + 1 = w + 1 / 4 by ring, f2C_add_quarter hw] at h
  exact h.symm

/-! ### `A₁f₂ = 2(f₂ + Q)` -/

theorem shiftAvg_three_term (f : ℍ → ℂ) (hf : ∀ (x : ℝ) (z : ℍ), f (x +ᵥ z) = f2C ((z : ℂ) + x))
    (j : ℕ) (z : ℍ) :
    cexp (2 * π * I * ((3 * j : ℕ) : ℂ) / 12) * f ((((-((3 * j : ℕ) : ℤ) : ℤ) : ℝ) / 12) +ᵥ z) =
      I ^ j * f2C ((z : ℂ) - (j : ℂ) / 4) := by
  have h1 : cexp (2 * π * I * ((3 * j : ℕ) : ℂ) / 12) = I ^ j := by
    rw [show I ^ j = cexp (π / 2 * I) ^ j by rw [Complex.exp_pi_div_two_mul_I],
      ← Complex.exp_natCast_mul]
    exact congrArg cexp (by push_cast; ring)
  have h2 : (z : ℂ) + ((((-((3 * j : ℕ) : ℤ) : ℤ) : ℝ) / 12 : ℝ) : ℂ) = (z : ℂ) - (j : ℂ) / 4 := by
    push_cast
    ring
  rw [hf, h1, h2]

/-- **`A₁f₂ = Σ_{j < 4} e(j/4) f₂(z − j/4) = 2(f₂ + Q)`.** -/
theorem shiftAvg_three_four (z : ℍ) :
    shiftAvg 3 4 eta26Form z = 2 * (f2C z + qEta z) := by
  simp only [shiftAvg, shiftAvg_three_term eta26Form eta26Form_vadd_eq, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  rw [f2C_sub_quarter z.im_pos, f2C_sub_half, f2C_sub_three_quarters z.im_pos]
  ring_nf
  rw [I_sq]
  ring

/-! ### The coefficients of `f₂` at even `n`, at `n ≡ 2 (3)` and at `3m` -/

/-- `f₂ = q·S(q²)`: `eta26Series = X · expand₂(P³ · expand₃(P)³)`. -/
theorem eta26Series_eq_expand :
    eta26Series = PowerSeries.X * PowerSeries.expand 2 two_ne_zero
      ((PowerSeries.pentagonalSeries ℤ) ^ 3 * (PowerSeries.expand 3 three_ne_zero (PowerSeries.pentagonalSeries ℤ)) ^ 3) := by
  have h6 : PowerSeries.expand 6 (by norm_num) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.expand 3 three_ne_zero (PowerSeries.pentagonalSeries ℤ)) :=
    PowerSeries.expand_mul 2 two_ne_zero 3 three_ne_zero _
  rw [eta26Series, h6, map_mul, map_pow, map_pow]

/-- **`f₂` lives on odd `n`.** -/
theorem coeff_eta26Series_of_even {n : ℕ} (hn : n % 2 = 0) : PowerSeries.coeff n eta26Series = 0 := by
  rw [eta26Series_eq_expand]
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]

/-- **`f₂` has no coefficient on `n ≡ 2 (3)`**: `a² + 3b² ≢ 2 (3)`. -/
theorem coeff_eta26Series_of_mod_three {n : ℕ} (hn : n % 3 = 2) :
    PowerSeries.coeff n eta26Series = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact coeff_eta26Series_of_even (Nat.even_iff.mp he)
  have hodd := Nat.odd_iff.mp ho
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := two_mul_coeff_eta26_sq N (by omega)
  have hempty : ∑ v ∈ normBox3 (N + 1), (v.1 ^ 2 - 3 * v.2 ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [mem_normBox3] at hv
    exfalso
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hv
    push_cast at h3
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero] at h3
    have hN : ((N + 1 : ℕ) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, show (N + 1) % 3 = 2 by omega]
      rfl
    exact DualDropH.sq_mod_three_ne_two _ (h3.trans (by exact_mod_cast hN))
  rw [hempty] at h
  linarith

theorem three_dvd_fst_of_mem {m : ℕ} {v : ℤ × ℤ} (hv : v ∈ normBox3 (3 * m)) : (3 : ℤ) ∣ v.1 := by
  rw [mem_normBox3] at hv
  have h : (3 : ℤ) ∣ v.1 ^ 2 := ⟨m - v.2 ^ 2, by push_cast at hv; linarith⟩
  exact Int.prime_three.dvd_of_dvd_pow h

/-- Multiplication by `√−3`: `(a, b) ↦ (3b, a)` carries the points of norm `m` onto those of
norm `3m`, and multiplies `a² − 3b²` by `−3`. -/
theorem sum_normBox3_three_mul (m : ℕ) :
    ∑ v ∈ normBox3 (3 * m), (v.1 ^ 2 - 3 * v.2 ^ 2) =
      -3 * ∑ v ∈ normBox3 m, (v.1 ^ 2 - 3 * v.2 ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun v ↦ (v.2, v.1 / 3)) (fun v ↦ (3 * v.2, v.1)) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨k, hk⟩ := three_dvd_fst_of_mem hv
    have hv' := mem_normBox3.mp hv
    rw [hk] at hv'
    rw [mem_normBox3, hk, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast at hv'
    linarith
  · intro v hv
    have hv' := mem_normBox3.mp hv
    rw [mem_normBox3]
    push_cast
    linear_combination 3 * hv'
  · intro v hv
    obtain ⟨k, hk⟩ := three_dvd_fst_of_mem hv
    refine Prod.ext ?_ rfl
    simp only
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro v _
    refine Prod.ext rfl ?_
    simp only
    rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro v hv
    obtain ⟨k, hk⟩ := three_dvd_fst_of_mem hv
    simp only
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring

/-- **`b_{3m} = −3 bₘ`**: `3` is ramified in `ℚ(√−3)` and `b₃ = −3`. -/
theorem coeff_eta26Series_three_mul (m : ℕ) :
    PowerSeries.coeff (3 * m) eta26Series = -3 * PowerSeries.coeff m eta26Series := by
  rcases Nat.even_or_odd m with he | ho
  · have hm := Nat.even_iff.mp he
    rw [coeff_eta26Series_of_even hm, coeff_eta26Series_of_even (n := 3 * m) (by omega)]
    ring
  have hm := Nat.odd_iff.mp ho
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, 3 * m = M + 1 := ⟨3 * m - 1, by omega⟩
  have h1 := two_mul_coeff_eta26_sq N (by omega)
  have h2 := two_mul_coeff_eta26_sq M (by omega)
  rw [← hN] at h1
  rw [← hM, sum_normBox3_three_mul, ← h1] at h2
  linarith

/-! ### `q`-expansions of `f₂(dz + x)` -/

/-- The coefficients `bₙ` of `f₂`, in `ℂ`. -/
noncomputable def bC (n : ℕ) : ℂ := ((PowerSeries.coeff n eta26Series : ℤ) : ℂ)

theorem bC_of_even {n : ℕ} (hn : n % 2 = 0) : bC n = 0 := by
  rw [bC, coeff_eta26Series_of_even hn, Int.cast_zero]

theorem bC_of_mod_three {n : ℕ} (hn : n % 3 = 2) : bC n = 0 := by
  rw [bC, coeff_eta26Series_of_mod_three hn, Int.cast_zero]

theorem bC_three_mul (m : ℕ) : bC (3 * m) = -3 * bC m := by
  rw [bC, bC, coeff_eta26Series_three_mul]
  push_cast
  ring

/-- **`f₂(dz + x) = Σ_m b_m e(mx) q^{dm}`**, as a sum over `n = dm`. -/
theorem hasSum_f2C (d : ℕ) (hd : 0 < d) (x : ℝ) (z : ℍ) :
    HasSum (fun n : ℕ ↦ if d ∣ n then bC (n / d) * cexp (2 * π * I * x * ((n / d : ℕ) : ℂ)) *
      cexp (2 * π * I * z) ^ n else 0) (f2C (d * z + x)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let w : ℍ := ⟨d * z + x, by simpa [Complex.im_ofReal_mul] using mul_pos hdR z.im_pos⟩
  have hper := one_mem_strictPeriods_Gamma1_map 12
  have : Fact (IsCusp OnePoint.infty ((Gamma1 12).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hper⟩
  have h := ModularForm.hasSum_qExpansion (f := eta26Form) one_pos hper w
  rw [eta26Form_eq_f2C] at h
  have hg : Function.Injective (fun m : ℕ ↦ d * m) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left hd hab
  refine (hg.hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hnd : ¬d ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp only [hnd, ↓reduceIte]
  · convert h using 1
    funext m
    simp only [Function.comp, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hd]
    rw [qExpansion_eta26Form_coeff, Function.Periodic.qParam, bC, mul_assoc]
    congr 1
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    change _ = (m : ℂ) * (2 * π * I * ((d : ℂ) * z + x) / ((1 : ℝ) : ℂ))
    push_cast
    ring

/-- `f₂(z + x) = Σ bₙ e(nx) qⁿ`. -/
theorem hasSum_f2C_add (x : ℝ) (z : ℍ) :
    HasSum (fun n : ℕ ↦ bC n * cexp (2 * π * I * x * (n : ℂ)) * cexp (2 * π * I * z) ^ n)
      (f2C (z + x)) := by
  have h := hasSum_f2C 1 one_pos x z
  simp only [one_dvd, ↓reduceIte, Nat.div_one, Nat.cast_one, one_mul] at h
  exact h

theorem exp_quarter_mul (n : ℕ) : cexp (2 * π * I * ((1 / 4 : ℝ) : ℂ) * (n : ℂ)) = I ^ n := by
  rw [show I ^ n = cexp (π / 2 * I) ^ n by rw [Complex.exp_pi_div_two_mul_I],
    ← Complex.exp_natCast_mul]
  exact congrArg cexp (by push_cast; ring)

theorem qEta_eq {w : ℂ} (hw : 0 < w.im) : qEta w = -I * f2C (w + 1 / 4) := by
  rw [f2C_add_quarter hw]
  linear_combination qEta w * I_sq

/-- **`Q = Σ χ₋₄(n) bₙ qⁿ`**, in the form `Q = −i Σ iⁿ bₙ qⁿ`. -/
theorem hasSum_qEta (z : ℍ) :
    HasSum (fun n : ℕ ↦ -I * (I ^ n * bC n) * cexp (2 * π * I * z) ^ n) (qEta z) := by
  rw [qEta_eq z.im_pos]
  have h := (hasSum_f2C_add (1 / 4) z).mul_left (-I)
  push_cast at h
  convert h using 1
  · funext n
    rw [← exp_quarter_mul n]
    push_cast
    ring

/-- `f₂(3z) = Σ b_m q^{3m}`. -/
theorem hasSum_f2C_three (z : ℍ) :
    HasSum (fun n : ℕ ↦ if 3 ∣ n then bC (n / 3) * cexp (2 * π * I * z) ^ n else 0)
      (f2C (3 * z)) := by
  have h := hasSum_f2C 3 (by norm_num) 0 z
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
  push_cast at h
  exact h

/-- `Q(3z) = −i Σ i^m b_m q^{3m}`. -/
theorem hasSum_qEta_three (z : ℍ) :
    HasSum (fun n : ℕ ↦ if 3 ∣ n then -I * (I ^ (n / 3) * bC (n / 3)) * cexp (2 * π * I * z) ^ n
      else 0) (qEta (3 * z)) := by
  have him : 0 < (3 * (z : ℂ)).im := by
    simpa using mul_pos (by norm_num : (0 : ℝ) < 3) z.im_pos
  rw [qEta_eq him]
  have h := (hasSum_f2C 3 (by norm_num) (1 / 4) z).mul_left (-I)
  push_cast at h
  convert h using 1
  funext n
  split_ifs
  · rw [← exp_quarter_mul (n / 3)]
    push_cast
    ring
  · ring

/-! ### `A₀f₂ = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))` -/

/-- **The average `A₀f₂` is twelve times the part of `f₂` on `n ≡ 1 (12)`.** -/
theorem hasSum_shiftAvg_one_twelve (z : ℍ) :
    HasSum (fun n : ℕ ↦ (if n % 12 = 1 then 12 * bC n else 0) * cexp (2 * π * I * z) ^ n)
      (shiftAvg 1 12 eta26Form z) := by
  have hs := hasSum_sum (s := Finset.range 12) fun k _ ↦
    (hasSum_f2C_add (((-((1 * k : ℕ) : ℤ) : ℤ) : ℝ) / 12) z).mul_left
      (cexp (2 * π * I * ((1 * k : ℕ) : ℂ) / 12))
  simp only [shiftAvg, eta26Form_vadd_eq]
  convert hs using 1
  funext n
  have hterm : ∀ k ∈ Finset.range 12, cexp (2 * π * I * ((1 * k : ℕ) : ℂ) / 12) *
      (bC n * cexp (2 * π * I * ((((((-((1 * k : ℕ) : ℤ) : ℤ) : ℝ) / 12 : ℝ)) : ℂ)) * (n : ℂ)) *
        cexp (2 * π * I * z) ^ n) =
      bC n * cexp (2 * π * I * z) ^ n * cexp (2 * π * I * (k : ℂ) * ((1 - (n : ℤ) : ℤ) : ℂ) / 12) := by
    intro k _
    rw [show ∀ a b c d : ℂ, a * (b * c * d) = b * d * (a * c) by intros; ring, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, DualWeight.sum_exp_twelve]
  by_cases h : n % 12 = 1
  · have h' : (12 : ℤ) ∣ (1 - (n : ℤ)) := by omega
    simp only [h, h', ↓reduceIte]
    ring
  · have h' : ¬(12 : ℤ) ∣ (1 - (n : ℤ)) := by omega
    simp only [h, h', ↓reduceIte]
    ring

theorem I_pow_four_mul_add (k r : ℕ) : I ^ (4 * k + r) = I ^ r := by
  rw [pow_add, pow_mul, show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num,
    one_pow, one_mul]

/-- The coefficient identity behind `A₀f₂ = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))`. -/
theorem coeff_shiftAvg_one_twelve (n : ℕ) :
    (if n % 12 = 1 then 12 * bC n else 0) =
      6 * (bC n + -I * (I ^ n * bC n)) +
        18 * ((if 3 ∣ n then bC (n / 3) else 0) -
          (if 3 ∣ n then -I * (I ^ (n / 3) * bC (n / 3)) else 0)) := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    have h1 : ¬(3 * m) % 12 = 1 := by omega
    simp only [h1, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m (show 0 < 3 by norm_num),
      bC_three_mul]
    rcases Nat.even_or_odd m with he | ho
    · rw [bC_of_even (Nat.even_iff.mp he)]
      ring
    · have hI : I ^ (3 * m) = -I ^ m := by
        rw [show 3 * m = m + 2 * m by ring, pow_add, pow_mul, I_sq, Odd.neg_one_pow ho]
        ring
      rw [hI]
      ring
  · simp only [h3, ↓reduceIte]
    rcases Nat.even_or_odd n with he | ho
    · have h1 : ¬n % 12 = 1 := by have := Nat.even_iff.mp he; omega
      simp only [h1, ↓reduceIte, bC_of_even (Nat.even_iff.mp he)]
      ring
    have hodd := Nat.odd_iff.mp ho
    by_cases h32 : n % 3 = 2
    · have h1 : ¬n % 12 = 1 := by omega
      simp only [h1, ↓reduceIte, bC_of_mod_three h32]
      ring
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 3 := ⟨n / 4, by omega⟩
    · have h1 : (4 * k + 1) % 12 = 1 := by omega
      simp only [h1, ↓reduceIte, I_pow_four_mul_add, pow_one]
      linear_combination (6 * bC (4 * k + 1)) * I_sq
    · have h1 : ¬(4 * k + 3) % 12 = 1 := by omega
      simp only [h1, ↓reduceIte, I_pow_four_mul_add]
      rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
      linear_combination (-6 * bC (4 * k + 3)) * I_sq

/-- **`A₀f₂ = Σ_{k < 12} e(k/12) f₂(z − k/12) = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))`**: twelve times
the part of `f₂` on `n ≡ 1 (12)`, which is `(f₂ + Q)/2 − (b₃/2)(f₂(3z) − Q(3z))`, `b₃ = −3`. -/
theorem shiftAvg_one_twelve (z : ℍ) :
    shiftAvg 1 12 eta26Form z =
      6 * (f2C z + qEta z) + 18 * (f2C (3 * z) - qEta (3 * z)) := by
  have hF : HasSum (fun n : ℕ ↦ bC n * cexp (2 * π * I * z) ^ n) (f2C z) := by
    have h := hasSum_f2C_add 0 z
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
    exact h
  have h := ((hF.add (hasSum_qEta z)).mul_left 6).add
    (((hasSum_f2C_three z).sub (hasSum_qEta_three z)).mul_left 18)
  refine (hasSum_shiftAvg_one_twelve z).unique ?_
  convert h using 1
  funext n
  rw [coeff_shiftAvg_one_twelve n]
  split_ifs <;> ring

/-! ### The Fricke involution on `f₂`, `f₂(3·)`, `Q`, `Q(3·)` -/

theorem f2C_eq_etaQuotient (w : ℂ) : f2C w = etaQuotient 12 r12 w := by
  rw [etaQuotient_apply, divisors_12]
  norm_num [r12, Finset.prod_insert, f2C]

/-- **`f₂ | W₁₂`**: `f₂(−1/(12τ)) = 24√3 (−iτ)³ f₂(τ)`. -/
theorem f2C_fricke {τ : ℂ} (hτ : 0 < τ.im) :
    f2C (-1 / (12 * τ)) = ((24 * Real.sqrt 3 : ℝ) : ℂ) * (-I * τ) ^ 3 * f2C τ := by
  rw [f2C_eq_etaQuotient, f2C_eq_etaQuotient, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num,
    etaQuotient_fricke (by norm_num) r12 3 (by rw [r12_sum]; norm_num) hτ, frickeC_r12,
    etaQuotient_apply, etaQuotient_apply,
    Finset.prod_congr rfl fun δ hδ ↦ by
      rw [show r12 (12 / δ) = r12 δ by rw [divisors_12] at hδ; revert δ; decide]]

theorem rQ_sum : ∑ δ ∈ Nat.divisors 24, rQ δ = 2 * 3 := by rw [divisors_24]; decide

theorem frickeC_rQ : frickeC 24 rQ = 24 * Real.sqrt 3 :=
  frickeC_eq (by positivity) (by rw [sq_mul_sqrt_three, divisors_24]; norm_num [rQ, Finset.prod_insert])

/-- **`Q | W₂₄`**: `Q(−1/(24τ)) = 24√3 (−iτ)³ Q(τ/2)`. -/
theorem qEta_fricke {τ : ℂ} (hτ : 0 < τ.im) :
    qEta (-1 / (24 * τ)) = ((24 * Real.sqrt 3 : ℝ) : ℂ) * (-I * τ) ^ 3 * qEta (τ / 2) := by
  change etaQuotient 24 rQ (-1 / (24 * τ)) = _
  rw [show (24 : ℂ) = ((24 : ℕ) : ℂ) by norm_num,
    etaQuotient_fricke (by norm_num) rQ 3 (by rw [rQ_sum]; norm_num) hτ, frickeC_rQ, qEta_apply,
    etaQuotient_apply, divisors_24]
  norm_num [rQ, Finset.prod_insert, zpow_neg]
  ring_nf
  simp only [true_or]

theorem im_frickePt_pos {u : ℂ} (hu : 0 < u.im) (a : ℝ) (ha : 0 < a) : 0 < ((a : ℂ) * u).im :=
  im_mul_pos ha hu

/-- `f₂(Wu) = 24√3 (−12iu)³ f₂(12u)`, `Wu = −1/(144u)`. -/
theorem f2C_frickePt {u : ℂ} (hu : 0 < u.im) :
    f2C (-1 / (144 * u)) = ((24 * Real.sqrt 3 : ℝ) : ℂ) * (-I * (12 * u)) ^ 3 * f2C (12 * u) := by
  rw [← f2C_fricke (by exact_mod_cast im_mul_pos (a := 12) (by norm_num) hu)]
  congr 1
  ring

/-- `f₂(3Wu) = 24√3 (−4iu)³ f₂(4u)`. -/
theorem f2C_three_frickePt {u : ℂ} (hu : 0 < u.im) :
    f2C (3 * (-1 / (144 * u))) = ((24 * Real.sqrt 3 : ℝ) : ℂ) * (-I * (4 * u)) ^ 3 * f2C (4 * u) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [← f2C_fricke (by exact_mod_cast im_mul_pos (a := 4) (by norm_num) hu)]
  congr 1
  field_simp
  ring

/-- `Q(Wu) = 24√3 (−6iu)³ Q(3u)`. -/
theorem qEta_frickePt {u : ℂ} (hu : 0 < u.im) :
    qEta (-1 / (144 * u)) = ((24 * Real.sqrt 3 : ℝ) : ℂ) * (-I * (6 * u)) ^ 3 * qEta (3 * u) := by
  rw [show 3 * u = 6 * u / 2 by ring,
    ← qEta_fricke (by exact_mod_cast im_mul_pos (a := 6) (by norm_num) hu)]
  congr 1
  ring

/-- `Q(3Wu) = 24√3 (−2iu)³ Q(u)`. -/
theorem qEta_three_frickePt {u : ℂ} (hu : 0 < u.im) :
    qEta (3 * (-1 / (144 * u))) = ((24 * Real.sqrt 3 : ℝ) : ℂ) * (-I * (2 * u)) ^ 3 * qEta u := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have h := qEta_fricke (τ := 2 * u) (by exact_mod_cast im_mul_pos (a := 2) (by norm_num) hu)
  rw [show 2 * u / 2 = u by ring] at h
  rw [show 3 * (-1 / (144 * u)) = -1 / (24 * (2 * u)) by field_simp; ring, h]

/-- **`A₀f₂` at `W₁₄₄u`**: `A₀f₂(Wu) = 24√3 i u³ (10368 f₂(12u) + 1296 Q(3u) + 1152 f₂(4u) − 144 Q(u))`.
Of the four, only `Q(u)` has coefficients on `n ≡ 1 (12)`. -/
theorem shiftAvg_one_twelve_frickePt (u : ℍ) :
    shiftAvg 1 12 eta26Form (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) =
      ((24 * Real.sqrt 3 : ℝ) : ℂ) * I * (u : ℂ) ^ 3 *
        (10368 * f2C (12 * u) + 1296 * qEta (3 * u) + 1152 * f2C (4 * u) - 144 * qEta u) := by
  rw [shiftAvg_one_twelve, coe_frickePt]
  push_cast
  rw [f2C_frickePt u.im_pos, qEta_frickePt u.im_pos, f2C_three_frickePt u.im_pos,
    qEta_three_frickePt u.im_pos]
  ring_nf
  rw [I_pow_three]
  push_cast
  ring

/-! ### `σ = (1, 0; 36, 1)` -/

/-- `σ = (1, 0; 36, 1) ∈ Γ₀(12)`, the matrix taking the cusp `∞` to `1/36`. -/
def sigma36 : SL(2, ℤ) := ⟨!![1, 0; 36, 1], by norm_num [Matrix.det_fin_two]⟩

theorem sigma36_mem_Gamma0 : sigma36 ∈ Gamma0 12 := by
  rw [Gamma0_mem]
  show ((36 : ℤ) : ZMod 12) = 0
  decide

theorem coe_sigma36_smul (u : ℍ) : ((sigma36 • u : ℍ) : ℂ) = u / (36 * u + 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [sigma36]

/-- `σu = W(Wu − 1/4)`: `σ = W₁₄₄ T^{−1/4} W₁₄₄`. -/
theorem sigma_eq_fricke {u : ℂ} (hu : 0 < u.im) :
    u / (36 * u + 1) = -1 / (144 * (-1 / (144 * u) - 1 / 4)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have h1 : 36 * u + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
    linarith
  have e : 144 * (-1 / (144 * u) - 1 / 4) = -(36 * u + 1) / u := by
    field_simp
    ring
  rw [e]
  field_simp

theorem im_sub_quarter_frickePt {u : ℂ} (hu : 0 < u.im) : 0 < (-1 / (144 * u) - 1 / 4).im := by
  have h := (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 ⟨u, hu⟩)).im_pos
  rw [UpperHalfPlane.im, coe_frickePt] at h
  simpa using h

/-- **`f₂(w + n) = f₂(w)`** for every integer `n`. -/
theorem f2C_add_int (w : ℂ) (n : ℤ) : f2C (w + n) = f2C w := by
  have h2 := cexp_pi_I_twelve_mul (2 * n) (2 * w)
  have h6 := cexp_pi_I_twelve_mul (6 * n) (6 * w)
  push_cast at h2 h6
  rw [f2C, f2C, show 2 * (w + n) = 2 * w + 2 * n by ring, show 6 * (w + n) = 6 * w + 6 * n by ring,
    h2, h6]
  have hc : cexp (π * I * (2 * n) / 12) ^ 3 * cexp (π * I * (6 * n) / 12) ^ 3 = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  linear_combination (η (2 * w) ^ 3 * η (6 * w) ^ 3) * hc

theorem ne_zero_of_im_pos {u : ℂ} (hu : 0 < u.im) : u ≠ 0 := fun h ↦ by simp [h] at hu

theorem thirtysix_mul_add_one_ne_zero {u : ℂ} (hu : 0 < u.im) : 36 * u + 1 ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem im_neg_one_div_pos {u : ℂ} (hu : 0 < u.im) (a : ℝ) (ha : 0 < a) :
    0 < (-1 / ((a : ℂ) * u)).im := by
  have h := (⟨(a : ℂ) * u, im_mul_pos ha hu⟩ : ℍ).im_inv_neg_coe_pos
  rw [show (-1 / ((a : ℂ) * u)) = (-((a : ℂ) * u))⁻¹ by rw [neg_div, one_div, inv_neg]]
  exact h

theorem sqrt3_sq_C : ((24 * Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 1728 := by
  rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem neg_I_pow_three_sq : ((-I) ^ 3) ^ 2 = -1 := by
  rw [← pow_mul, show (-I) ^ (3 * 2) = ((-I) ^ 2) ^ 3 by ring, neg_sq, I_sq]
  norm_num

/-- **`f₂(σu) = (36u + 1)³ f₂(u)`**, `σ = (1, 0; 36, 1)`. -/
theorem f2C_sigma {u : ℂ} (hu : 0 < u.im) : f2C (u / (36 * u + 1)) = (36 * u + 1) ^ 3 * f2C u := by
  have hu0 := ne_zero_of_im_pos hu
  have h36 := thirtysix_mul_add_one_ne_zero hu
  have hw := im_neg_one_div_pos hu 12 (by norm_num)
  push_cast at hw
  have hv : 0 < (-1 / (12 * u) + ((-3 : ℤ) : ℂ)).im := by simpa using hw
  have h1 : u / (36 * u + 1) = -1 / (12 * (-1 / (12 * u) + ((-3 : ℤ) : ℂ))) := by
    have : -1 / (12 * u) + ((-3 : ℤ) : ℂ) = -(36 * u + 1) / (12 * u) := by
      push_cast
      field_simp
      ring
    rw [this]
    field_simp
  rw [h1, f2C_fricke hv, f2C_add_int, f2C_fricke hu]
  have hau : (-1 / (12 * u) + ((-3 : ℤ) : ℂ)) * u = -(36 * u + 1) / 12 := by
    push_cast
    field_simp
    ring
  calc _ = ((24 * Real.sqrt 3 : ℝ) : ℂ) ^ 2 * ((-I) ^ 3) ^ 2 *
        ((-1 / (12 * u) + ((-3 : ℤ) : ℂ)) * u) ^ 3 * f2C u := by ring
    _ = _ := by
      rw [sqrt3_sq_C, neg_I_pow_three_sq, hau]
      ring

/-- **`Q(σu) = 8i (36u + 1)³ f₂(4u)`**: the quotient `Q` at the cusp `1/36`. -/
theorem qEta_sigma {u : ℂ} (hu : 0 < u.im) :
    qEta (u / (36 * u + 1)) = 8 * I * (36 * u + 1) ^ 3 * f2C (4 * u) := by
  have hu0 := ne_zero_of_im_pos hu
  have h36 := thirtysix_mul_add_one_ne_zero hu
  have hw := im_neg_one_div_pos hu 144 (by norm_num)
  push_cast at hw
  set w := -1 / (144 * u) with hw_def
  have hv : 0 < (6 * (w - 1 / 4)).im := by
    have : 0 < (w - 1 / 4).im := by simpa using hw
    simpa using mul_pos (by norm_num : (0 : ℝ) < 6) this
  have h3v : 0 < (6 * (w - 1 / 4) / 2).im := by
    have : 0 < (w - 1 / 4).im := by simpa using hw
    have h3 : (6 * (w - 1 / 4) / 2) = 3 * (w - 1 / 4) := by ring
    rw [h3]
    simpa using mul_pos (by norm_num : (0 : ℝ) < 3) this
  have h1 : u / (36 * u + 1) = -1 / (24 * (6 * (w - 1 / 4))) := by
    rw [show (24 : ℂ) * (6 * (w - 1 / 4)) = 144 * (w - 1 / 4) by ring, hw_def]
    exact sigma_eq_fricke hu
  rw [h1, qEta_fricke hv, qEta_eq h3v,
    show 6 * (w - 1 / 4) / 2 + 1 / 4 = 3 * w - 1 / 2 by ring, f2C_sub_half, hw_def,
    f2C_three_frickePt hu]
  have hau : (6 * (-1 / (144 * u) - 1 / 4)) * (4 * u) = -(36 * u + 1) / 6 := by
    field_simp
    ring
  calc _ = ((24 * Real.sqrt 3 : ℝ) : ℂ) ^ 2 * ((-I) ^ 3) ^ 2 * I *
        ((6 * (-1 / (144 * u) - 1 / 4)) * (4 * u)) ^ 3 * f2C (4 * u) := by ring
    _ = _ := by
      rw [sqrt3_sq_C, neg_I_pow_three_sq, hau]
      ring

/-! #### The forms at `σ • u` -/

theorem eta26Form_sigma (u : ℍ) :
    eta26Form (sigma36 • u) = (36 * (u : ℂ) + 1) ^ 3 * eta26Form u := by
  rw [eta26Form_eq_f2C, eta26Form_eq_f2C, coe_sigma36_smul, f2C_sigma u.im_pos]

/-- **`A₁f₂` at `σu`**: `A₁f₂(σu) = 2(36u + 1)³ (f₂(u) + 8i f₂(4u))`. Only `f₂(u)` has
coefficients prime to `4`. -/
theorem shiftAvg_three_four_sigma (u : ℍ) :
    shiftAvg 3 4 eta26Form (sigma36 • u) =
      2 * (36 * (u : ℂ) + 1) ^ 3 * (f2C u + 8 * I * f2C (4 * u)) := by
  rw [shiftAvg_three_four, coe_sigma36_smul, f2C_sigma u.im_pos, qEta_sigma u.im_pos]
  ring

/-- `σu = W₁₄₄ v` with `v = W₁₄₄u − 1/4`. -/
noncomputable def sigmaMid (u : ℍ) : ℍ :=
  ⟨(EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u) : ℂ) - 1 / 4, by
    have := (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)).im_pos
    simpa using this⟩

theorem vadd_sigmaMid (u : ℍ) :
    (((3 : ℕ) : ℝ) / 12) +ᵥ sigmaMid u = EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u) := by
  ext
  rw [UpperHalfPlane.coe_vadd, sigmaMid]
  change ((((3 : ℕ) : ℝ) / 12 : ℝ) : ℂ) + (((EisensteinDual.negInvPt
    (ShimuraLink.scalePt 144 u) : ℍ) : ℂ) - 1 / 4) = _
  push_cast
  ring

theorem sigma36_smul_eq (u : ℍ) :
    sigma36 • u = EisensteinDual.negInvPt (ShimuraLink.scalePt 144 (sigmaMid u)) := by
  ext
  rw [coe_sigma36_smul, coe_frickePt]
  change _ = -1 / (((144 : ℕ) : ℂ) * (((EisensteinDual.negInvPt
    (ShimuraLink.scalePt 144 u) : ℍ) : ℂ) - 1 / 4))
  rw [coe_frickePt]
  push_cast
  exact sigma_eq_fricke u.im_pos

theorem f1G_apply' (z : ℍ) : f1G z = formF1 z + 2 * formF2 z := by
  simp [f1G]

theorem f1H_apply' (z : ℍ) :
    f1H z = formF3 z - formF1 z + 2 * formF4 z - 2 * formF2 z := by
  simp [f1H]

theorem coe_sigmaMid_mul (u : ℍ) : ((sigmaMid u : ℍ) : ℂ) * u = -(36 * (u : ℂ) + 1) / 144 := by
  have hu0 := ne_zero_of_im_pos u.im_pos
  change (((EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u) : ℍ) : ℂ) - 1 / 4) * u = _
  rw [coe_frickePt]
  push_cast
  field_simp
  ring

/-- **`g(σu) = −i (36u + 1)² g(u)`**, `g = F₁ + 2F₂` the part of `f₁` on `n ≡ 1 (12)`:
`σ = W₁₄₄ T^{−1/4} W₁₄₄`, with `g | W = −48√3 (g + h)`, `(g + h) | W = −144√3 g` and
`(g + h)(z + 1/4) = i (g + h)(z)`. -/
theorem f1G_sigma (u : ℍ) : f1G (sigma36 • u) = -I * (36 * (u : ℂ) + 1) ^ 2 * f1G u := by
  have hG := f1G_vadd 3 (sigmaMid u)
  have hH := f1H_vadd 3 (sigmaMid u)
  rw [vadd_sigmaMid] at hG hH
  have e3 : cexp (2 * π * I * ((3 * 1 : ℕ) : ℂ) / 12) = I := by
    rw [show (2 * π * I * ((3 * 1 : ℕ) : ℂ) / 12) = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have e15 : cexp (2 * π * I * ((3 * 5 : ℕ) : ℂ) / 12) = I := by
    rw [show (2 * π * I * ((3 * 5 : ℕ) : ℂ) / 12) = π / 2 * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, mul_one]
  rw [e3] at hG
  rw [e15] at hH
  rw [f1G_apply', f1G_apply'] at hG
  rw [f1H_apply', f1H_apply'] at hH
  have hsum : formF3 (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) +
      2 * formF4 (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) =
      I * (formF3 (sigmaMid u) + 2 * formF4 (sigmaMid u)) := by
    linear_combination hG + hH
  have hv34 : formF3 (sigmaMid u) + 2 * formF4 (sigmaMid u) =
      ((144 * Real.sqrt 3 : ℝ) : ℂ) * I * (u : ℂ) ^ 2 * (formF1 u + 2 * formF2 u) := by
    have h' : formF3 (sigmaMid u) + 2 * formF4 (sigmaMid u) =
        -I * (formF3 (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) +
          2 * formF4 (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u))) := by
      rw [hsum]
      linear_combination (formF3 (sigmaMid u) + 2 * formF4 (sigmaMid u)) * I_sq
    rw [h', formF3_fricke, formF4_fricke]
    push_cast
    ring
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [sigma36_smul_eq, f1G_apply', formF1_fricke, formF2_fricke, f1G_apply' u]
  calc _ = -((48 * Real.sqrt 3 : ℝ) : ℂ) * ((sigmaMid u : ℍ) : ℂ) ^ 2 *
        (formF3 (sigmaMid u) + 2 * formF4 (sigmaMid u)) := by push_cast; ring
    _ = -(48 * 144) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * I * (((sigmaMid u : ℍ) : ℂ) * u) ^ 2 *
        (formF1 u + 2 * formF2 u) := by rw [hv34]; push_cast; ring
    _ = _ := by
      rw [hs, coe_sigmaMid_mul]
      ring

/-! #### `g` and `g + h` under `W₁₄₄` -/

/-- **`g(Wu) = −48√3 u² (g + h)(u)`**. -/
theorem f1G_frickePt (u : ℍ) :
    f1G (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) =
      -((48 * Real.sqrt 3 : ℝ) : ℂ) * (u : ℂ) ^ 2 * (f1G u + f1H u) := by
  rw [f1G_apply', f1G_apply', f1H_apply', formF1_fricke, formF2_fricke]
  push_cast
  ring

/-- **`(g + h)(Wu) = −144√3 u² g(u)`**. -/
theorem f1G_add_f1H_frickePt (u : ℍ) :
    f1G (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) +
        f1H (EisensteinDual.negInvPt (ShimuraLink.scalePt 144 u)) =
      -((144 * Real.sqrt 3 : ℝ) : ℂ) * (u : ℂ) ^ 2 * f1G u := by
  rw [f1G_apply', f1G_apply', f1H_apply', formF3_fricke, formF4_fricke]
  push_cast
  ring

end TauTrack.PsiRankinSelberg.DualEtaIds
