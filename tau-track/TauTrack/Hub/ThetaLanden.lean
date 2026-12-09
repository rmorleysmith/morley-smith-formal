module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Theta constants at `τ = i`: Landen's identities and `θ₃(i)⁴ = 2 θ₄(i)⁴`

For `t > 0` and `c, k ∈ {0, 1}` put

  `θ[c, k](t) = Σ_{n ∈ ℤ} (−1)^{kn} e^{−πt(n + c/2)²}` (`halfTheta`),

so that `θ[0,0], θ[0,1], θ[1,0]` are `θ₃, θ₄, θ₂` at `τ = it`, and `θ[1,1] = 0`
(`halfTheta_one_one`, the sum is odd under `n ↦ −1 − n`).

* **Landen's identities** (`landen_three`, `landen_four`, `landen_three_four`): rotating `ℤ²` by
  `(m, n) = (s + d, s − d)` and `(s + d + 1, s − d)` (the two cosets of `(1 + i)ℤ[i]`) gives
  `θ₃(t)² = θ₃(2t)² + θ₂(2t)²`, `θ₄(t)² = θ₃(2t)² − θ₂(2t)²`, `θ₃(t)θ₄(t) = θ₄(2t)²`.
* **At `τ = i`**: `θ₂(i) = θ₄(i)` from the Poisson formula for `Σ e^{−πn² + 2πbn}` with `b = i/2`
  (Mathlib's `Complex.tsum_exp_neg_quadratic`; `halfTheta_one_zero_eq`), and Landen at `t = 1/2`
  gives Jacobi's quartic relation `θ₃⁴ = θ₂⁴ + θ₄⁴` at `i`, hence **`θ₃(i)⁴ = 2 θ₄(i)⁴`**
  (`theta_three_pow_four`).

These are the genus-one inputs for the theta constants of the Gaussian Leech frame
(`TauTrack.Hub.LeechTheta`). Classical: Landen's transformation (1771, 1775) and Jacobi's relation
(*Fundamenta Nova*, 1829); `θ₃(i)⁴ = 2θ₄(i)⁴` is the statement that the lemniscatic modulus is
`k = 1/√2`. Account in `docs/CS-FRAMES.md` §11.21.
-/

@[expose] public section

namespace TauTrack.Hub.ThetaLanden

open Real

/-- `θ[c, k](t) = Σ_{n ∈ ℤ} (−1)^{kn} e^{−πt(n + c/2)²}`: `θ₃, θ₄, θ₂` at `τ = it` for
`(c, k) = (0, 0), (0, 1), (1, 0)`. -/
noncomputable def halfTheta (t : ℝ) (c k : ℕ) : ℝ :=
  ∑' n : ℤ, ((((k : ℤ) * n).negOnePow : ℤ) : ℝ) * Real.exp (-π * t * ((n : ℝ) + c / 2) ^ 2)

/-- The term `(−1)^{kn} e^{−πt(n + c/2)²}` of `halfTheta`. -/
noncomputable def halfTerm (t : ℝ) (c k : ℕ) (n : ℤ) : ℝ :=
  ((((k : ℤ) * n).negOnePow : ℤ) : ℝ) * Real.exp (-π * t * ((n : ℝ) + c / 2) ^ 2)

theorem halfTheta_eq (t : ℝ) (c k : ℕ) : halfTheta t c k = ∑' n : ℤ, halfTerm t c k n := rfl

theorem summable_gauss {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-π * t * ((n : ℝ) + a) ^ 2) := by
  refine (HurwitzKernelBounds.summable_f_int 0 a ht).congr fun n => ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  congr 1
  ring

theorem norm_negOnePow_mul (m : ℤ) (x : ℝ) : ‖((m.negOnePow : ℤ) : ℝ) * x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]

theorem summable_norm_halfTerm {t : ℝ} (ht : 0 < t) (c k : ℕ) :
    Summable fun n : ℤ => ‖halfTerm t c k n‖ :=
  (summable_gauss ht ((c : ℝ) / 2)).congr fun n => by
    rw [halfTerm, norm_negOnePow_mul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-! ## `θ[1, 1] = 0` and positivity -/

theorem halfTheta_one_one (t : ℝ) : halfTheta t 1 1 = 0 := by
  let σ : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight 1)
  have h : halfTheta t 1 1 = -halfTheta t 1 1 := by
    conv_lhs => rw [halfTheta, ← σ.tsum_eq]
    rw [halfTheta, ← tsum_neg]
    refine tsum_congr fun n => ?_
    simp only [σ, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, Nat.cast_one, one_mul]
    have hs : (-n - 1).negOnePow = -n.negOnePow := by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_neg,
        Int.negOnePow_one, mul_neg_one]
    rw [hs]
    push_cast
    ring_nf
  linarith

theorem halfTheta_pos {t : ℝ} (ht : 0 < t) (c : ℕ) : 0 < halfTheta t c 0 := by
  have hs := summable_gauss ht ((c : ℝ) / 2)
  have : halfTheta t c 0 = ∑' n : ℤ, Real.exp (-π * t * ((n : ℝ) + c / 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    simp
  rw [this]
  exact hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-! ## Landen's identities -/

/-- The two cosets of `(1 + i)ℤ[i]` in `ℤ²`: `(s, d) ↦ (s + d, s − d)` and `(s + d + 1, s − d)`. -/
def landenEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun q : ℤ × ℤ => (q.1 + q.2, q.1 - q.2))
    (fun q : ℤ × ℤ => (q.1 + q.2 + 1, q.1 - q.2))
  invFun x := if (x.1 - x.2) % 2 = 0 then Sum.inl ((x.1 + x.2) / 2, (x.1 - x.2) / 2)
    else Sum.inr ((x.1 + x.2 - 1) / 2, (x.1 - x.2 - 1) / 2)
  left_inv p := by
    rcases p with ⟨s, d⟩ | ⟨s, d⟩
    · dsimp only [Sum.elim_inl]
      rw [ite_eq_left (by omega)]
      congr 1
      ext <;> dsimp only <;> omega
    · dsimp only [Sum.elim_inr]
      rw [ite_eq_right (by omega)]
      congr 1
      ext <;> dsimp only <;> omega
  right_inv x := by
    rcases x with ⟨m, n⟩
    dsimp only
    by_cases h : (m - n) % 2 = 0
    · rw [ite_eq_left h]
      ext <;> dsimp only [Sum.elim_inl] <;> omega
    · rw [ite_eq_right h]
      ext <;> dsimp only [Sum.elim_inr] <;> omega

/-- A sum over `ℤ²` split over the two cosets of `(1 + i)ℤ[i]`. -/
theorem tsum_landen (F : ℤ × ℤ → ℝ) (hF : Summable F) :
    ∑' x, F x = ∑' q : ℤ × ℤ, F (q.1 + q.2, q.1 - q.2) + ∑' q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2) := by
  have hF' : Summable (F ∘ landenEquiv) := landenEquiv.summable_iff.mpr hF
  rw [← landenEquiv.tsum_eq, Summable.tsum_sum (f := fun c => F (landenEquiv c))
    (hF'.comp_injective Sum.inl_injective) (hF'.comp_injective Sum.inr_injective)]
  rfl

/-- `θ[c, k](t)·θ[c', k'](t)` as a sum over `ℤ²`. -/
theorem halfTheta_mul {t : ℝ} (ht : 0 < t) (c k c' k' : ℕ) :
    halfTheta t c k * halfTheta t c' k' =
      ∑' x : ℤ × ℤ, halfTerm t c k x.1 * halfTerm t c' k' x.2 :=
  tsum_mul_tsum_of_summable_norm (f := halfTerm t c k) (g := halfTerm t c' k')
    (summable_norm_halfTerm ht _ _) (summable_norm_halfTerm ht _ _)

theorem summable_halfTheta_prod {t : ℝ} (ht : 0 < t) (c k c' k' : ℕ) :
    Summable fun x : ℤ × ℤ => halfTerm t c k x.1 * halfTerm t c' k' x.2 :=
  (summable_mul_of_summable_norm (f := halfTerm t c k) (g := halfTerm t c' k')
    (summable_norm_halfTerm ht _ _) (summable_norm_halfTerm ht _ _))

theorem gauss_even (t : ℝ) (s d : ℤ) :
    Real.exp (-π * t * (((s + d : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2) *
        Real.exp (-π * t * (((s - d : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2) =
      Real.exp (-π * (2 * t) * ((s : ℝ) + (0 : ℕ) / 2) ^ 2) *
        Real.exp (-π * (2 * t) * ((d : ℝ) + (0 : ℕ) / 2) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem gauss_odd (t : ℝ) (s d : ℤ) :
    Real.exp (-π * t * (((s + d + 1 : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2) *
        Real.exp (-π * t * (((s - d : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2) =
      Real.exp (-π * (2 * t) * ((s : ℝ) + (1 : ℕ) / 2) ^ 2) *
        Real.exp (-π * (2 * t) * ((d : ℝ) + (1 : ℕ) / 2) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The general Landen step: a product of two theta series at `t` with signs `σ` splits into the
two cosets, each a product of theta series at `2t`. -/
theorem landen_split {t : ℝ} (ht : 0 < t) (k k' : ℕ) (ke ke' ko ko' : ℕ) (εe εo : ℤˣ)
    (he : ∀ s d : ℤ, (((k : ℤ) * (s + d)).negOnePow * ((k' : ℤ) * (s - d)).negOnePow) =
      εe * (((ke : ℤ) * s).negOnePow * ((ke' : ℤ) * d).negOnePow))
    (ho : ∀ s d : ℤ, (((k : ℤ) * (s + d + 1)).negOnePow * ((k' : ℤ) * (s - d)).negOnePow) =
      εo * (((ko : ℤ) * s).negOnePow * ((ko' : ℤ) * d).negOnePow)) :
    halfTheta t 0 k * halfTheta t 0 k' =
      (εe : ℤ) * (halfTheta (2 * t) 0 ke * halfTheta (2 * t) 0 ke') +
        (εo : ℤ) * (halfTheta (2 * t) 1 ko * halfTheta (2 * t) 1 ko') := by
  have ht2 : 0 < 2 * t := by linarith
  rw [halfTheta_mul ht, tsum_landen _ (summable_halfTheta_prod ht _ _ _ _), halfTheta_mul ht2,
    halfTheta_mul ht2, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun q => ?_
    simp only [halfTerm]
    have h1 := gauss_even t q.1 q.2
    have h2 := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (he q.1 q.2)
    simp only [Units.val_mul, Int.cast_mul] at h2
    calc _ = ((((k : ℤ) * (q.1 + q.2)).negOnePow : ℤ) : ℝ) *
          ((((k' : ℤ) * (q.1 - q.2)).negOnePow : ℤ) : ℝ) *
          (Real.exp (-π * t * (((q.1 + q.2 : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2) *
            Real.exp (-π * t * (((q.1 - q.2 : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2)) := by push_cast; ring
      _ = _ := by rw [h2, h1]; ring
  · refine tsum_congr fun q => ?_
    simp only [halfTerm]
    have h1 := gauss_odd t q.1 q.2
    have h2 := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (ho q.1 q.2)
    simp only [Units.val_mul, Int.cast_mul] at h2
    calc _ = ((((k : ℤ) * (q.1 + q.2 + 1)).negOnePow : ℤ) : ℝ) *
          ((((k' : ℤ) * (q.1 - q.2)).negOnePow : ℤ) : ℝ) *
          (Real.exp (-π * t * (((q.1 + q.2 + 1 : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2) *
            Real.exp (-π * t * (((q.1 - q.2 : ℤ) : ℝ) + (0 : ℕ) / 2) ^ 2)) := by push_cast; ring
      _ = _ := by rw [h2, h1]; ring

/-- **Landen**: `θ₃(t)² = θ₃(2t)² + θ₂(2t)²`. -/
theorem landen_three {t : ℝ} (ht : 0 < t) :
    halfTheta t 0 0 ^ 2 = halfTheta (2 * t) 0 0 ^ 2 + halfTheta (2 * t) 1 0 ^ 2 := by
  rw [sq, landen_split ht 0 0 0 0 0 0 1 1 (fun s d => by simp) (fun s d => by simp)]
  simp [sq]

/-- **Landen**: `θ₄(t)² = θ₃(2t)² − θ₂(2t)²`. -/
theorem landen_four {t : ℝ} (ht : 0 < t) :
    halfTheta t 0 1 ^ 2 = halfTheta (2 * t) 0 0 ^ 2 - halfTheta (2 * t) 1 0 ^ 2 := by
  rw [sq, landen_split ht 1 1 0 0 0 0 1 (-1)
    (fun s d => by
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Int.negOnePow_zero, mul_one,
        one_mul, ← Int.negOnePow_add]
      rw [show s + d + (s - d) = 2 * s by ring, Int.negOnePow_two_mul])
    (fun s d => by
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Int.negOnePow_zero, mul_one,
        ← Int.negOnePow_add]
      rw [show s + d + 1 + (s - d) = 2 * s + 1 by ring, Int.negOnePow_add, Int.negOnePow_two_mul,
        Int.negOnePow_one, one_mul])]
  push_cast
  ring

/-- **Landen**: `θ₃(t)θ₄(t) = θ₄(2t)²`. -/
theorem landen_three_four {t : ℝ} (ht : 0 < t) :
    halfTheta t 0 0 * halfTheta t 0 1 = halfTheta (2 * t) 0 1 ^ 2 := by
  rw [landen_split ht 0 1 1 1 1 1 1 1
    (fun s d => by
      simp only [Nat.cast_zero, zero_mul, Int.negOnePow_zero, Nat.cast_one, one_mul, one_mul]
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg])
    (fun s d => by
      simp only [Nat.cast_zero, zero_mul, Int.negOnePow_zero, Nat.cast_one, one_mul, one_mul]
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg]),
    halfTheta_one_one]
  push_cast
  ring

/-! ## At `τ = i` -/

theorem cexp_pi_I_int (n : ℤ) : Complex.exp (π * Complex.I * n) = ((n.negOnePow : ℤ) : ℂ) := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Int.negOnePow_two_mul]
    have : (π : ℂ) * Complex.I * ((2 * k : ℤ) : ℂ) = k * (2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp
  · rw [Int.negOnePow_two_mul_add_one]
    have : (π : ℂ) * Complex.I * ((2 * k + 1 : ℤ) : ℂ) = k * (2 * π * Complex.I) + π * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    simp

/-- **`θ₂(i) = θ₄(i)`**, from the Poisson formula for `Σ e^{−πn² + 2πbn}` at `b = i/2`. -/
theorem halfTheta_one_zero_eq : halfTheta 1 1 0 = halfTheta 1 0 1 := by
  have h := Complex.tsum_exp_neg_quadratic (a := 1) (by simp) (Complex.I / 2)
  have hl : ∑' n : ℤ, Complex.exp (-π * 1 * n ^ 2 + 2 * π * (Complex.I / 2) * n) =
      ((halfTheta 1 0 1 : ℝ) : ℂ) := by
    rw [halfTheta, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [show -(π : ℂ) * 1 * n ^ 2 + 2 * π * (Complex.I / 2) * n =
        ((-π * 1 * ((n : ℝ) + ((0 : ℕ) : ℝ) / 2) ^ 2 : ℝ) : ℂ) + π * Complex.I * n by
      push_cast; ring, Complex.exp_add, cexp_pi_I_int, ← Complex.ofReal_exp]
    push_cast
    ring_nf
  have hr : ∑' n : ℤ, Complex.exp (-π / 1 * (n + Complex.I * (Complex.I / 2)) ^ 2) =
      ((halfTheta 1 1 0 : ℝ) : ℂ) := by
    rw [halfTheta, Complex.ofReal_tsum, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.coe_addRight, Nat.cast_zero, zero_mul, Int.negOnePow_zero, Units.val_one,
      Int.cast_one, one_mul]
    rw [Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      rw [← mul_div_assoc, Complex.I_mul_I]; ring
    rw [hI]
    push_cast
    ring
  rw [hl, hr, Complex.one_cpow, div_one, one_mul] at h
  exact_mod_cast h.symm

/-- **Jacobi's relation at `τ = i`**: `θ₃(i)⁴ = θ₄(i)⁴ + θ₂(i)⁴`, from Landen at `t = 1/2`. -/
theorem jacobi_quartic_at_i :
    halfTheta 1 0 0 ^ 4 = halfTheta 1 0 1 ^ 4 + halfTheta 1 1 0 ^ 4 := by
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := landen_three ht
  have h2 := landen_four ht
  have h3 := landen_three_four ht
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h1 h2 h3
  have h4 : (halfTheta (1 / 2) 0 0 * halfTheta (1 / 2) 0 1) ^ 2 =
      halfTheta (1 / 2) 0 0 ^ 2 * halfTheta (1 / 2) 0 1 ^ 2 := by ring
  rw [h3, h1, h2] at h4
  linear_combination -h4

/-- **`θ₃(i)⁴ = 2 θ₄(i)⁴`** (the lemniscatic modulus `k² = 1/2`). -/
theorem theta_three_pow_four : halfTheta 1 0 0 ^ 4 = 2 * halfTheta 1 0 1 ^ 4 := by
  rw [jacobi_quartic_at_i, halfTheta_one_zero_eq]
  ring

theorem halfTheta_zero_one_pos : 0 < halfTheta 1 0 1 := by
  rw [← halfTheta_one_zero_eq]
  exact halfTheta_pos one_pos 1

end TauTrack.Hub.ThetaLanden
