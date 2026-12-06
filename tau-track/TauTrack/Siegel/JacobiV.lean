module

public import TauTrack.Siegel.JacobiForm
import Mathlib.Tactic

/-!
# The index-raising operators `V_l` on Jacobi forms: definition and coefficient formula

For a function `φ(τ, z)`, a weight `k` and `l ≥ 1`,

  `(V_l φ)(τ, z) = l^{k−1} ∑_{ad = l} d^{−k} ∑_{b mod d} φ((aτ + b)/d, a z)`.

This is the sum of `φ` over the matrices of determinant `l` modulo `SL(2, ℤ)`, with the upper
triangular representatives `(a b; 0 d)`. Since `l^{k−1} d^{−k} = a^{k−1}/d`, each divisor `a`
contributes `a^{k−1}` times an average over `b`; that is the form used here (`vTerm`, `jacobiV`).

* `sum_cexp_range`: `∑_{b < d} e^{2πi n b/d}` is `d` if `d ∣ n` and `0` otherwise.
* `hasSum_jacobiV`: **the coefficient formula.** If `φ = ∑ c(n, r) e^{2πi(nτ + rz)}` then
  `V_l φ = ∑ c*(n, r) e^{2πi(nτ + rz)}` with `c*(n, r) = ∑_{a ∣ (n, r, l)} a^{k−1} c(nl/a², r/a)`
  (`coefV`).

The average over `b` keeps the terms with `d ∣ n`; writing `n = d n'` the term at `(n, r)` becomes
`c(d n', r) e^{2πi(a n' τ + a r z)}`, which sits at the place `(a n', a r)`.

Sources recorded in `docs/PROOF-OUTLINES.md` for the shape of the definition and of the coefficient
formula: S. Das, *Some aspects of Hermitian Jacobi forms*, arXiv:0910.4306, Definition 5.1 and
Lemma 5.1 (the Hermitian analogue, quoting Eichler–Zagier); confirmed against G. van der Geer,
*Siegel modular forms*, arXiv:math/0605346, §21.

Batch S5 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {k : ℤ}

/-- The term of `V_l φ` at the matrix `(a b; 0 d)`: `a^{k−1} d^{−1} φ((aτ + b)/d, a z)`. -/
noncomputable def vTerm (k : ℤ) (φ : ℂ → ℂ → ℂ) (a b d : ℤ) (τ z : ℂ) : ℂ :=
  (a : ℂ) ^ (k - 1) * (d : ℂ)⁻¹ * φ ((a * τ + b) / d) (a * z)

/-- **The operator `V_l`** in weight `k`. -/
noncomputable def jacobiV (k : ℤ) (l : ℕ) (φ : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  ∑ d ∈ l.divisors, ∑ b ∈ Finset.range d, vTerm k φ ((l / d : ℕ) : ℤ) (b : ℤ) (d : ℤ) τ z

/-- **The operator `V_l` on coefficients**: `c*(n, r) = ∑_{a ∣ (n, r, l)} a^{k−1} c(nl/a², r/a)`. -/
noncomputable def coefV (k : ℤ) (l : ℕ) (c : ℤ → ℤ → ℂ) (n r : ℤ) : ℂ :=
  ∑ a ∈ l.divisors,
    if (a : ℤ) ∣ n ∧ (a : ℤ) ∣ r then (a : ℂ) ^ (k - 1) * c (l * n / a ^ 2) (r / a) else 0

/-- The imaginary part of `(aτ + b)/d` is positive. -/
theorem im_affine_pos {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (((a : ℂ) * τ + b) / d).im := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ((a : ℂ) * τ + b) / d = (((a : ℝ) / (d : ℝ) : ℝ) : ℂ) * τ +
      (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  exact mul_pos (div_pos ha' hd') hτ

/-- **Orthogonality of the additive characters modulo `d`.** -/
theorem sum_cexp_range {d : ℕ} (hd : 0 < d) (n : ℤ) :
    ∑ b ∈ Finset.range d, cexp (2 * π * I * (n * (b / d))) =
      if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set ζ : ℂ := cexp (2 * π * I * (n / d)) with hζ
  have hterm : ∀ b : ℕ, cexp (2 * π * I * (n * (b / d))) = ζ ^ b := by
    intro b
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hterm]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have h1 : ζ = 1 := by
      have e : 2 * π * I * (((d * q : ℤ) : ℂ) / d) = q * (2 * π * I) := by
        push_cast
        field_simp
      rw [hζ, e, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      apply h
      refine ⟨q, ?_⟩
      have h2 : (n : ℂ) / d = q :=
        mul_left_cancel₀ Complex.two_pi_I_ne_zero (hq.trans (mul_comm _ _))
      have h3 : (n : ℂ) = d * q := by
        rw [div_eq_iff hd0] at h2
        rw [h2, mul_comm]
      exact_mod_cast h3
    have hpow : ζ ^ d = 1 := by
      have e : (d : ℂ) * (2 * π * I * (n / d)) = n * (2 * π * I) := by field_simp
      rw [hζ, ← Complex.exp_nat_mul, e, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- The contribution of the divisor `a` (with `ad = l`) to the expansion of `V_l φ`, at the place
`(n, r)`. -/
noncomputable def vCoefTerm (k : ℤ) (c : ℤ → ℤ → ℂ) (a d : ℕ) (τ z : ℂ) (nr : ℤ × ℤ) : ℂ :=
  if (a : ℤ) ∣ nr.1 ∧ (a : ℤ) ∣ nr.2 then
    (a : ℂ) ^ (k - 1) * c (d * (nr.1 / a)) (nr.2 / a) *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))
  else 0

/-- The expansion of the average `a^{k−1} d^{−1} ∑_{b < d} φ((aτ + b)/d, a z)`. -/
theorem hasSum_vAverage {φ : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ => c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ τ z))
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (vCoefTerm k c a d τ z)
      (∑ b ∈ Finset.range d, vTerm k φ (a : ℤ) (b : ℤ) (d : ℤ) τ z) := by
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  -- the expansions of the `d` translates, added up
  have hb : ∀ b ∈ Finset.range d, HasSum (fun nr : ℤ × ℤ => c nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * (((a : ℂ) * τ + b) / d) + nr.2 * ((a : ℂ) * z))))
      (φ (((a : ℂ) * τ + b) / d) ((a : ℂ) * z)) := by
    intro b _
    have him := im_affine_pos (a := (a : ℤ)) (d := (d : ℤ)) (by exact_mod_cast ha)
      (by exact_mod_cast hd) (b : ℤ) hτ
    simp only [Int.cast_natCast] at him
    exact hc _ him _
  have hS := (hasSum_sum hb).mul_left ((a : ℂ) ^ (k - 1) * (d : ℂ)⁻¹)
  -- the average keeps the terms with `d ∣ n`
  have H1 : HasSum (fun nr : ℤ × ℤ => if (d : ℤ) ∣ nr.1 then
      (a : ℂ) ^ (k - 1) * c nr.1 nr.2 *
        cexp (2 * π * I * (nr.1 * ((a : ℂ) * τ / d) + nr.2 * ((a : ℂ) * z))) else 0)
      (∑ b ∈ Finset.range d, vTerm k φ (a : ℤ) (b : ℤ) (d : ℤ) τ z) := by
    convert hS using 1
    · funext nr
      have hsplit : ∀ b : ℕ, c nr.1 nr.2 *
          cexp (2 * π * I * (nr.1 * (((a : ℂ) * τ + b) / d) + nr.2 * ((a : ℂ) * z))) =
          c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * ((a : ℂ) * τ / d) + nr.2 * ((a : ℂ) * z))) *
            cexp (2 * π * I * (nr.1 * (b / d))) := by
        intro b
        rw [mul_assoc (c nr.1 nr.2) (cexp _) (cexp _), ← Complex.exp_add]
        congr 2
        ring
      simp only [hsplit]
      rw [← Finset.mul_sum, sum_cexp_range hd]
      split_ifs with h
      · field_simp
      · ring
    · simp only [vTerm, Int.cast_natCast]
      rw [Finset.mul_sum]
  -- reindex by `n = d n'`
  let ιd : ℤ × ℤ → ℤ × ℤ := fun qr => ((d : ℤ) * qr.1, qr.2)
  have hιd : Function.Injective ιd := by
    intro x y hxy
    have h := Prod.ext_iff.mp hxy
    exact Prod.ext (mul_left_cancel₀ hd0 h.1) h.2
  have H2 := (hιd.hasSum_iff (fun nr hnr => by
    have hnd : ¬ (d : ℤ) ∣ nr.1 := by
      rintro ⟨q, hq⟩
      exact hnr ⟨(q, nr.2), Prod.ext hq.symm rfl⟩
    simp only [hnd, ↓reduceIte])).mpr H1
  -- and place the term at `(a n', a r)`
  let ιa : ℤ × ℤ → ℤ × ℤ := fun qr => ((a : ℤ) * qr.1, (a : ℤ) * qr.2)
  have hιa : Function.Injective ιa := by
    intro x y hxy
    have h := Prod.ext_iff.mp hxy
    exact Prod.ext (mul_left_cancel₀ ha0 h.1) (mul_left_cancel₀ ha0 h.2)
  refine (hιa.hasSum_iff (fun nr hnr => ?_)).mp ?_
  · have hnd : ¬ ((a : ℤ) ∣ nr.1 ∧ (a : ℤ) ∣ nr.2) := by
      rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
      exact hnr ⟨(q, r), Prod.ext hq.symm hr.symm⟩
    simp only [vCoefTerm, hnd, ↓reduceIte]
  · convert H2 using 1
    funext qr
    have h1 : (a : ℤ) ∣ (a : ℤ) * qr.1 ∧ (a : ℤ) ∣ (a : ℤ) * qr.2 :=
      ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    have h2 : (d : ℤ) ∣ (d : ℤ) * qr.1 := dvd_mul_right _ _
    simp only [Function.comp_apply, vCoefTerm, ιa, ιd, h1, h2, and_self, ↓reduceIte,
      Int.mul_ediv_cancel_left _ ha0]
    congr 2
    push_cast
    field_simp

/-- **The coefficient formula for `V_l`.** -/
theorem hasSum_jacobiV {φ : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ => c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ τ z))
    {l : ℕ} (hl : 0 < l) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ => coefV k l c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (jacobiV k l φ τ z) := by
  have h : ∀ d ∈ l.divisors, HasSum (vCoefTerm k c (l / d) d τ z)
      (∑ b ∈ Finset.range d, vTerm k φ ((l / d : ℕ) : ℤ) (b : ℤ) (d : ℤ) τ z) := by
    intro d hd
    have hdl := Nat.dvd_of_mem_divisors hd
    exact hasSum_vAverage hc (Nat.div_pos (Nat.le_of_dvd hl hdl) (Nat.pos_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd) hτ z
  have hS := hasSum_sum h
  convert hS using 1
  · funext nr
    have e1 : ∑ d ∈ l.divisors, vCoefTerm k c (l / d) d τ z nr =
        ∑ d ∈ l.divisors, vCoefTerm k c (l / d) (l / (l / d)) τ z nr := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hl.ne']
    rw [e1, Nat.sum_div_divisors l (fun a => vCoefTerm k c a (l / a) τ z nr), coefV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors ha
    have hdiv : l / a = e := by
      rw [he, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors ha)]
    unfold vCoefTerm
    split_ifs with hcond
    · obtain ⟨q, hq⟩ := hcond.1
      have h1 : ((l : ℕ) : ℤ) * nr.1 = (a : ℤ) ^ 2 * (e * q) := by
        rw [hq, he]
        push_cast
        ring
      rw [h1, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 ha0), hdiv, hq,
        Int.mul_ediv_cancel_left _ ha0]
    · rw [zero_mul]
  · rfl

end TauTrack.Siegel
