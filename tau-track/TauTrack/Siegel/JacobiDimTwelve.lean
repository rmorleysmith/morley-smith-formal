module

public import TauTrack.Siegel.PhiTwelveForm
public import TauTrack.Siegel.JacobiDimOne

/-!
# `J^cusp_{12,1} = ℂ φ_{12,1}`

The argument of `JacobiDimOne.lean` one weight higher. For `ψ` of weight 12 and index 1 with
coefficients `c(n, r) = d(4n − r²)`:

* `χ₀(τ) = ψ(τ, 0)` lies in `S₁₂ = ℂΔ` and its `q`-coefficient is `d(4) + 2 d(3)`;
* `χ₂(τ) = ∂²_z ψ(τ, 0)` lies in `S₁₄ = 0` (`cuspForm_fourteen_eq_zero`, from Mathlib's
  `S_k ≅ M_{k−12}` and `M₂ = 0`).

So if `d(4) + 2d(3) = 0` both vanish, and the triangle induction (`d_eq_zero_of_AB`) gives `d = 0`
(`jacobi_twelve_one_eq_zero`). For `φ_{12,1}` the numbers are `c₀(3) = 1` and **`c₀(4) = 10`**
(`phiTwelveC0_four`: two terms of `η¹⁸ϑ₃(0)²ϑ₄(0)²ϑ₂(z)²` and four each of the other two products
sit at `qζ⁰`), so `d(4) + 2d(3) = 12 ≠ 0`, and

* **`jacobi_twelve_one_eq`**: `c₀ = c₀(3) · c₀^{φ_{12,1}}` for every cusp form of weight 12 and
  index 1.

Credits: Eichler–Zagier (1985), Theorem 9.3 (`J_{k,1}` is free over `M_*` on `φ_{10,1}, φ_{12,1}`
in the cusp part, and `dim J^cusp_{12,1} = 1`).
-/

@[expose] public section

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-! ## `S₁₄ = 0` -/

theorem cuspForm_fourteen_eq_zero (f : CuspForm 𝒮ℒ 14) : f = 0 := by
  have h : Module.rank ℂ (CuspForm 𝒮ℒ 14) = 0 :=
    CuspForm.discriminantEquiv.rank_eq.trans ModularForm.levelOne_weight_two_rank_zero
  exact rank_zero_iff_forall_zero.mp h f

/-- **`S₁₄ = 0`** on `q`-series. -/
theorem qser_coeff_eq_zero_of_fourteen {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → qser b (-1 / τ) = τ ^ (14 : ℤ) * qser b τ) (n : ℤ) : b n = 0 := by
  have h0 : cuspFormOfQSeries 14 b hb hb0 hS = 0 := cuspForm_fourteen_eq_zero _
  refine qser_coeff_eq_zero_of_eq_zero hb hb0 (fun τ hτ ↦ ?_) n
  have := congrArg (fun F : CuspForm 𝒮ℒ 14 ↦ F ⟨τ, hτ⟩) h0
  simpa [cuspFormOfQSeries_apply] using this

/-! ## `c₀(4) = 10` -/

theorem fiberCoef_eq_sum {κ : I7 → ℂ} {idx : I7 → ℤ × ℤ} {y : ℤ × ℤ} (s : Finset I7)
    (hs : ∀ x, idx x = y → x ∈ s) :
    fiberCoef κ idx y = ∑ x ∈ s, if idx x = y then κ x else 0 := by
  unfold fiberCoef
  rw [show (∑' x : {x // idx x = y}, κ x.1) = ∑' x : I7, Set.indicator {x | idx x = y} κ x from
    tsum_subtype {x | idx x = y} κ]
  rw [tsum_eq_sum (s := s) (fun x hx ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hs x h) hx)])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

set_option synthInstance.maxSize 2000 in
instance : DecidableEq I7 := inferInstance

/-- The point `(j, k₁, …, k₆)` of `I7`. -/
def pt7 (j : ℕ) (k1 k2 k3 k4 k5 k6 : ℤ) : I7 := ((((((j, k1), k2), k3), k4), k5), k6)

theorem fiberCoef_A_eight_zero : fiberCoef kappaA idxA (8, 0) = 2 := by
  rw [fiberCoef_eq_sum {pt7 0 0 0 0 0 0 (-1), pt7 0 0 0 0 0 (-1) 0}]
  · rw [Finset.sum_pair (by decide)]
    simp [pt7, idxA, idxNA, kappaA, etaCoef_zero]
    norm_num
  · rintro ⟨⟨⟨⟨⟨⟨j, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ hx
    have hd := disc_A ((((((j, k1), k2), k3), k4), k5), k6)
    rw [hx] at hd
    have h2 := congrArg Prod.snd hx
    simp only [idxA] at h2 hd
    have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    have s1 := sq_nonneg k1
    have s2 := sq_nonneg k2
    have s3 := sq_nonneg k3
    have s4 := sq_nonneg k4
    have s5 := sq_nonneg (k5 - k6)
    have e1 : k1 = 0 := by nlinarith
    have e2 : k2 = 0 := by nlinarith
    have e3 : k3 = 0 := by nlinarith
    have e4 : k4 = 0 := by nlinarith
    have ej : (j : ℤ) = 0 := by nlinarith
    have e56 : (k5 - k6 - 1) * (k5 - k6 + 1) = 0 := by subst e1 e2 e3 e4; nlinarith
    have ej' : j = 0 := by exact_mod_cast ej
    subst e1 e2 e3 e4 ej'
    rcases mul_eq_zero.mp e56 with h | h
    · have e5 : k5 = 0 := by omega
      have e6 : k6 = -1 := by omega
      subst e5 e6; simp [pt7]
    · have e5 : k5 = -1 := by omega
      have e6 : k6 = 0 := by omega
      subst e5 e6; simp [pt7]

/-- The four points `k₁, k₂ ∈ {0, −1}` of the products with `ϑ₂(0)²`. -/
def ptsB : Finset I7 :=
  {pt7 0 0 0 0 0 0 0, pt7 0 0 (-1) 0 0 0 0, pt7 0 (-1) 0 0 0 0 0, pt7 0 (-1) (-1) 0 0 0 0}

theorem mem_ptsB {x : I7} (hx : idxB x = (8, 0)) : x ∈ ptsB := by
  obtain ⟨⟨⟨⟨⟨⟨j, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := x
  have hd := disc_B ((((((j, k1), k2), k3), k4), k5), k6)
  rw [hx] at hd
  have h2 := congrArg Prod.snd hx
  simp only [idxB] at h2 hd
  have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
  have odd_sq : ∀ k : ℤ, 1 ≤ (2 * k + 1) ^ 2 := fun k ↦ by
    rcases le_or_gt 0 k with h | h <;> nlinarith
  have o1 := odd_sq k1
  have o2 := odd_sq k2
  have s3 := sq_nonneg k3
  have s4 := sq_nonneg k4
  have s5 := sq_nonneg (k5 - k6)
  have e3 : k3 = 0 := by nlinarith
  have e4 : k4 = 0 := by nlinarith
  have ej : (j : ℤ) = 0 := by nlinarith
  have e56 : k5 = k6 := by nlinarith
  have f1 : k1 * (k1 + 1) = 0 := by nlinarith
  have f2 : k2 * (k2 + 1) = 0 := by nlinarith
  have e5 : k5 = 0 := by omega
  have e6 : k6 = 0 := by omega
  have ej' : j = 0 := by exact_mod_cast ej
  subst e3 e4 e5 e6 ej'
  have c1 : k1 = 0 ∨ k1 = -1 := by
    rcases mul_eq_zero.mp f1 with h | h
    · left; exact h
    · right; omega
  have c2 : k2 = 0 ∨ k2 = -1 := by
    rcases mul_eq_zero.mp f2 with h | h
    · left; exact h
    · right; omega
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> decide

theorem fiberCoef_B_eight_zero : fiberCoef kappaB idxB (8, 0) = 4 := by
  rw [fiberCoef_eq_sum ptsB fun x hx ↦ mem_ptsB hx]
  simp [ptsB, pt7, idxB, idxNB, kappaB, etaCoef_zero]
  norm_num

theorem fiberCoef_C_eight_zero : fiberCoef kappaC idxB (8, 0) = 4 := by
  rw [fiberCoef_eq_sum ptsB fun x hx ↦ mem_ptsB hx]
  simp [ptsB, pt7, idxB, idxNB, kappaC, etaCoef_zero]
  norm_num

/-- **`c₀(4) = 10`**: `φ_{12,1} = (ζ + 10 + ζ⁻¹) q + ⋯`. -/
theorem phiTwelveC0_four : phiTwelveC0 4 = 10 := by
  unfold phiTwelveC0 indexOneC phiTwelveCoef phiTwelveE
  norm_num
  rw [fiberCoef_A_eight_zero, fiberCoef_B_eight_zero, fiberCoef_C_eight_zero]
  norm_num

/-! ## Dimension one -/

/-- **A cusp form of weight 12 and index 1 with `d(4) + 2d(3) = 0` vanishes.** -/
theorem jacobi_twelve_one_eq_zero {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ (12 : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)
    (hneg : ∀ N ≤ 0, d N = 0) (h1 : d 4 + 2 * d 3 = 0) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → d N = 0 := by
  have hτ' : ∀ τ : ℂ, 0 < τ.im → 0 < (-1 / τ).im := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
    have : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hτ0
    rw [neg_div, neg_neg]; positivity
  -- the `q`-coefficient of `χ₀` is `d(4) + 2 d(3)`
  have hA1 : jAcoef d 1 = 0 := by
    have hrest : ∀ r ∉ ({-1, 0, 1} : Finset ℤ), jc d 1 r = 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hr2 : 4 ≤ r ^ 2 := by
        rcases le_or_gt r (-2) with h | h
        · nlinarith
        · have : 2 ≤ r := by omega
          nlinarith
      unfold jc
      exact hneg _ (by omega)
    unfold jAcoef
    rw [tsum_eq_sum (s := {-1, 0, 1}) hrest]
    simp [jc]
    linear_combination h1
  -- `χ₀ ∈ S₁₂ = ℂΔ` with no `q`-term
  have hA : ∀ n, jAcoef d n = 0 := by
    refine qser_coeff_eq_zero_of_twelve (chi_fiber0 hexp).1 (jAcoef_nonpos hneg)
      (fun τ hτ ↦ ?_) hA1
    rw [← f_zero_eq_qser hexp hτ, ← f_zero_eq_qser hexp (hτ' τ hτ)]
    have := hS τ hτ 0
    simpa using this
  have h0 : ∀ τ : ℂ, 0 < τ.im → f τ 0 = 0 := by
    intro τ hτ
    rw [f_zero_eq_qser hexp hτ]
    unfold qser
    simp [hA]
  -- `χ₂ ∈ S₁₄ = 0`
  have hB : ∀ n, jBcoef d n = 0 := by
    refine qser_coeff_eq_zero_of_fourteen (chi_fiber2 hexp).1 (jBcoef_nonpos hneg)
      (fun τ hτ ↦ ?_)
    rw [← jH_zero_eq_qser hexp hτ, ← jH_zero_eq_qser hexp (hτ' τ hτ),
      chi2_S hexp hS h0 hτ]
    norm_num
  exact d_eq_zero_of_AB hneg hA hB

/-- **`J^cusp_{12,1} = ℂ φ_{12,1}`** on coefficients: `c₀ = c₀(3) · c₀^{φ_{12,1}}`. -/
theorem jacobi_twelve_one_eq (ψ : JacobiForm 12 1) {c₀ : ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (ψ.toFun τ z))
    (hneg : ∀ N ≤ 0, c₀ N = 0) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → c₀ N = c₀ 3 * phiTwelveC0 N := by
  -- `12 ψ − (c₀(4) + 2 c₀(3)) φ` has `d(4) + 2d(3) = 0`
  set a := c₀ 4 + 2 * c₀ 3 with ha
  have key : ∀ N, N % 4 = 0 ∨ N % 4 = 3 → 12 * c₀ N - a * phiTwelveC0 N = 0 := by
    refine jacobi_twelve_one_eq_zero
      (f := fun τ z ↦ 12 * ψ.toFun τ z - a * phiTwelveForm.toFun τ z)
      (d := fun N ↦ 12 * c₀ N - a * phiTwelveC0 N) (fun τ hτ z ↦ ?_) (fun τ hτ z ↦ ?_)
      (fun N hN ↦ by simp [hneg N hN, phiTwelveC0_nonpos N hN]) ?_
    · convert ((hc τ hτ z).mul_left 12).sub ((hasSum_jc_phiTwelveC0 τ hτ z).mul_left a) using 1
      funext nr
      simp only [jc]
      ring
    · show 12 * ψ.toFun (-1 / τ) (z / τ) - a * phiTwelveForm.toFun (-1 / τ) (z / τ) =
        τ ^ (12 : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) *
          (12 * ψ.toFun τ z - a * phiTwelveForm.toFun τ z)
      rw [JacobiForm.S_law ψ hτ, JacobiForm.S_law phiTwelveForm hτ]
      ring
    · simp only [phiTwelveC0_four, phiTwelveC0_three, ha]
      ring
  have h3 := key 3 (by norm_num)
  rw [phiTwelveC0_three, mul_one] at h3
  intro N hN
  have hN' := key N hN
  rw [← sub_eq_zero.mp h3] at hN'
  have : (12 : ℂ) * (c₀ N - c₀ 3 * phiTwelveC0 N) = 0 := by linear_combination hN'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))

end TauTrack.Siegel
