module

public import TauTrack.Zeros.EisensteinConstantTerm
public import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Tactic

/-!
# The Fourier expansion of the completed Eisenstein series

For `z = x + i y` and `Re s > 1`:

  `Λ(z, s) = 2 ξ(2s) y^s + 2 ξ(2s − 1) y^{1−s}
      + 8 √y ∑_{m ≥ 1} m^{s − 1/2} σ_{1−2s}(m) K_{s − 1/2}(2π m y) cos(2π m x)`

(`completedEisenstein_fourier`), where `σ_{1−2s}(m) = ∑_{d ∣ m} d^{1−2s}`, `ξ` is Mathlib's
`completedRiemannZeta` and `K` is `besselK`.

`EisensteinConstantTerm.lean` gives the constant term and a sum over the pairs `(c, n)` with
`c, n ≠ 0`. Here that sum is regrouped:

* `tsum_int_prod_eq_tsum_pnat_prod`: a sum over `(c, n) ∈ ℤ²` of a function vanishing on the axes
  is the sum over `(a, b)`, `a, b ≥ 1`, of the four terms `(±a, ±b)`.
* `eisFourierOsc_four`: the four terms add up to
  `8 √y (b/a)^{s − 1/2} K_{s − 1/2}(2π y a b) cos(2π x a b)` (`eisFourierPair`).
* `tsum_pnat_prod_eq_tsum_divisorsAntidiagonal`: a sum over `(a, b)` is the sum over `m = a b` of
  the sum over the factorisations of `m` (Mathlib's `sigmaAntidiagonalEquivProd`).
* `sum_eisFourierPair`: `∑_{a b = m} (b/a)^{s − 1/2} = m^{s − 1/2} ∑_{d ∣ m} d^{1−2s}`.

Batch S27(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane
open scoped Real

namespace TauTrack

/-! ## From `ℤ²` to pairs of positive integers -/

theorem summable_pnat_signs {F : ℤ × ℤ → ℂ} (hF : Summable F) (ε δ : ℤ → ℤ)
    (hε : Function.Injective ε) (hδ : Function.Injective δ) :
    Summable fun q : ℕ+ × ℕ+ => F (ε (q.1 : ℤ), δ (q.2 : ℤ)) := by
  refine hF.comp_injective (i := fun q : ℕ+ × ℕ+ => (ε (q.1 : ℤ), δ (q.2 : ℤ))) ?_
  intro q q' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (PNat.coe_injective (Nat.cast_injective (hε h.1)))
    (PNat.coe_injective (Nat.cast_injective (hδ h.2)))

/-- A sum over `ℤ²` of a function vanishing on the two axes, as a sum over pairs of positive
integers of the four terms `(±a, ±b)`. -/
theorem tsum_int_prod_eq_tsum_pnat_prod {F : ℤ × ℤ → ℂ} (hF : Summable F)
    (h1 : ∀ n, F (0, n) = 0) (h2 : ∀ c, F (c, 0) = 0) :
    ∑' p, F p = ∑' q : ℕ+ × ℕ+, (F ((q.1 : ℤ), (q.2 : ℤ)) + F ((q.1 : ℤ), -(q.2 : ℤ)) +
      F (-(q.1 : ℤ), (q.2 : ℤ)) + F (-(q.1 : ℤ), -(q.2 : ℤ))) := by
  have hpp : Summable fun q : ℕ+ × ℕ+ => F ((q.1 : ℤ), (q.2 : ℤ)) :=
    summable_pnat_signs hF id id Function.injective_id Function.injective_id
  have hpm : Summable fun q : ℕ+ × ℕ+ => F ((q.1 : ℤ), -(q.2 : ℤ)) :=
    summable_pnat_signs hF id Neg.neg Function.injective_id neg_injective
  have hmp : Summable fun q : ℕ+ × ℕ+ => F (-(q.1 : ℤ), (q.2 : ℤ)) :=
    summable_pnat_signs hF Neg.neg id neg_injective Function.injective_id
  have hmm : Summable fun q : ℕ+ × ℕ+ => F (-(q.1 : ℤ), -(q.2 : ℤ)) :=
    summable_pnat_signs hF Neg.neg Neg.neg neg_injective neg_injective
  have hin : ∀ c : ℤ, ∑' n : ℤ, F (c, n) =
      ∑' b : ℕ+, F (c, (b : ℤ)) + ∑' b : ℕ+, F (c, -(b : ℤ)) := by
    intro c
    have h := tsum_int_eq_zero_add_tsum_pnat (f := fun n => F (c, n)) (hF.prod_factor c)
    rw [h, h2 c, zero_add]
  have hout := tsum_int_eq_zero_add_tsum_pnat (f := fun c => ∑' n : ℤ, F (c, n)) hF.prod
  have h0 : ∑' n : ℤ, F (0, n) = 0 := by simp [h1]
  have e1 : ∑' a : ℕ+, (∑' b : ℕ+, F ((a : ℤ), (b : ℤ)) + ∑' b : ℕ+, F ((a : ℤ), -(b : ℤ))) =
      ∑' q : ℕ+ × ℕ+, F ((q.1 : ℤ), (q.2 : ℤ)) + ∑' q : ℕ+ × ℕ+, F ((q.1 : ℤ), -(q.2 : ℤ)) := by
    rw [hpp.tsum_prod, hpm.tsum_prod]
    exact Summable.tsum_add hpp.prod hpm.prod
  have e2 : ∑' a : ℕ+, (∑' b : ℕ+, F (-(a : ℤ), (b : ℤ)) + ∑' b : ℕ+, F (-(a : ℤ), -(b : ℤ))) =
      ∑' q : ℕ+ × ℕ+, F (-(q.1 : ℤ), (q.2 : ℤ)) + ∑' q : ℕ+ × ℕ+, F (-(q.1 : ℤ), -(q.2 : ℤ)) := by
    rw [hmp.tsum_prod, hmm.tsum_prod]
    exact Summable.tsum_add hmp.prod hmm.prod
  rw [hF.tsum_prod, hout, h0, zero_add]
  simp_rw [hin]
  rw [e1, e2, ((hpp.add hpm).add hmp).tsum_add hmm, (hpp.add hpm).tsum_add hmp,
    hpp.tsum_add hpm]
  ring

/-! ## The four terms `(±a, ±b)` -/

/-- `8 √y (b/a)^{s − 1/2} K_{s − 1/2}(2π y a b) cos(2π x a b)`. -/
noncomputable def eisFourierPair (z : ℍ) (s : ℂ) (a b : ℕ) : ℂ :=
  8 * (Real.sqrt z.im : ℝ) * (((b : ℝ) / (a : ℝ) : ℝ) : ℂ) ^ (s - 1 / 2) *
    besselK (s - 1 / 2) (2 * π * z.im * a * b) * (Real.cos (2 * π * z.re * a * b) : ℝ)

theorem eisPhase_four (z : ℍ) (a b : ℕ) :
    eisPhase z a b + eisPhase z a (-b) + eisPhase z (-a) b + eisPhase z (-a) (-b) =
      4 * (Real.cos (2 * π * z.re * a * b) : ℝ) := by
  have e1 : eisPhase z a b =
      Complex.exp (-((2 * π * z.re * a * b : ℝ) : ℂ) * Complex.I) := by
    unfold eisPhase
    congr 1
    push_cast
    ring
  have e2 : eisPhase z a (-b) =
      Complex.exp (((2 * π * z.re * a * b : ℝ) : ℂ) * Complex.I) := by
    unfold eisPhase
    congr 1
    push_cast
    ring
  have e3 : eisPhase z (-a) b =
      Complex.exp (((2 * π * z.re * a * b : ℝ) : ℂ) * Complex.I) := by
    unfold eisPhase
    congr 1
    push_cast
    ring
  have e4 : eisPhase z (-a) (-b) =
      Complex.exp (-((2 * π * z.re * a * b : ℝ) : ℂ) * Complex.I) := by
    unfold eisPhase
    congr 1
    push_cast
    ring
  rw [e1, e2, e3, e4, Complex.ofReal_cos, Complex.cos]
  ring

theorem four_terms_aux (A X K φ₁ φ₂ φ₃ φ₄ C : ℂ) (h : φ₁ + φ₂ + φ₃ + φ₄ = 4 * C) :
    A * φ₁ * (2 * X * K) + A * φ₂ * (2 * X * K) + A * φ₃ * (2 * X * K) + A * φ₄ * (2 * X * K) =
      8 * A * X * K * C := by
  linear_combination (A * (2 * X * K)) * h

/-- The four terms `(±a, ±b)` add up to `eisFourierPair`. -/
theorem eisFourierOsc_four (z : ℍ) (s : ℂ) (a b : ℕ+) :
    eisFourierOsc z s ((a : ℤ), (b : ℤ)) + eisFourierOsc z s ((a : ℤ), -(b : ℤ)) +
      eisFourierOsc z s (-(a : ℤ), (b : ℤ)) + eisFourierOsc z s (-(a : ℤ), -(b : ℤ)) =
      eisFourierPair z s a b := by
  have ha : ((a : ℕ) : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
  have hb : ((b : ℕ) : ℤ) ≠ 0 := by exact_mod_cast b.ne_zero
  simp only [eisFourierOsc, eisFourierCoeff, ha, hb, neg_eq_zero, or_self, ↓reduceIte,
    Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
  exact four_terms_aux _ _ _ _ _ _ _ _ (eisPhase_four z a b)

/-! ## From pairs to divisors -/

/-- A sum over pairs `(a, b)` of positive integers, regrouped by the product `m = a b`. -/
theorem tsum_pnat_prod_eq_tsum_divisorsAntidiagonal {W : ℕ → ℕ → ℂ}
    (hW : Summable fun q : ℕ+ × ℕ+ => W q.1 q.2) :
    ∑' q : ℕ+ × ℕ+, W q.1 q.2 =
      ∑' m : ℕ+, ∑ x ∈ (m : ℕ).divisorsAntidiagonal, W x.1 x.2 := by
  have hS := sigmaAntidiagonalEquivProd.summable_iff.mpr hW
  have h1 := hS.tsum_sigma
  rw [← sigmaAntidiagonalEquivProd.tsum_eq]
  refine h1.trans (tsum_congr fun m => ?_)
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact (m : ℕ).divisorsAntidiagonal.sum_attach fun x : ℕ × ℕ => W x.1 x.2

theorem div_cpow_of_mul_eq {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = m) (ν : ℂ) :
    ((b / a : ℝ) : ℂ) ^ ν = (m : ℂ) ^ ν * (a : ℂ) ^ (-ν + -ν) := by
  have hm : 0 < m := hab ▸ mul_pos ha hb
  have e : b / a = m * (a * a)⁻¹ := by
    rw [← hab]
    field_simp
  have harg : ((a * a : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [e, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hm.le (by positivity),
    Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le ha.le, Complex.cpow_add _ _ ha0, Complex.cpow_neg,
    mul_inv]

/-- `∑_{a b = m} (term) = 8 √y m^{s − 1/2} σ_{1−2s}(m) K_{s − 1/2}(2π m y) cos(2π m x)`. -/
theorem sum_eisFourierPair (z : ℍ) (s : ℂ) (m : ℕ+) :
    ∑ x ∈ (m : ℕ).divisorsAntidiagonal, eisFourierPair z s x.1 x.2 =
      8 * (Real.sqrt z.im : ℝ) * (((m : ℕ) : ℂ) ^ (s - 1 / 2) *
        ∑ d ∈ (m : ℕ).divisors, (d : ℂ) ^ (1 - 2 * s)) *
        besselK (s - 1 / 2) (2 * π * z.im * (m : ℕ)) *
        (Real.cos (2 * π * z.re * (m : ℕ)) : ℝ) := by
  have key : ∀ x ∈ (m : ℕ).divisorsAntidiagonal, eisFourierPair z s x.1 x.2 =
      (8 * (Real.sqrt z.im : ℝ) * besselK (s - 1 / 2) (2 * π * z.im * (m : ℕ)) *
        (Real.cos (2 * π * z.re * (m : ℕ)) : ℝ) * ((m : ℕ) : ℂ) ^ (s - 1 / 2)) *
        (x.1 : ℂ) ^ (1 - 2 * s) := by
    intro x hx
    obtain ⟨hmul, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := fun h => hm0 (by rw [← hmul, h, zero_mul])
    have hx2 : x.2 ≠ 0 := fun h => hm0 (by rw [← hmul, h, mul_zero])
    have ha : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx1
    have hb : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx2
    have hcast : (x.1 : ℝ) * (x.2 : ℝ) = ((m : ℕ) : ℝ) := by exact_mod_cast hmul
    have e1 : 2 * π * z.im * (x.1 : ℝ) * (x.2 : ℝ) = 2 * π * z.im * ((m : ℕ) : ℝ) := by
      rw [← hcast]
      ring
    have e2 : 2 * π * z.re * (x.1 : ℝ) * (x.2 : ℝ) = 2 * π * z.re * ((m : ℕ) : ℝ) := by
      rw [← hcast]
      ring
    have e3 : -(s - 1 / 2) + -(s - 1 / 2) = 1 - 2 * s := by ring
    unfold eisFourierPair
    rw [e1, e2, div_cpow_of_mul_eq ha hb hcast, e3, Complex.ofReal_natCast, Complex.ofReal_natCast]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal (f := fun a _ => (a : ℂ) ^ (1 - 2 * s))]
  ring

/-! ## The Fourier expansion -/

theorem tsum_eisFourierOsc (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    ∑' p : ℤ × ℤ, eisFourierOsc z s p =
      ∑' m : ℕ+, 8 * (Real.sqrt z.im : ℝ) * (((m : ℕ) : ℂ) ^ (s - 1 / 2) *
        ∑ d ∈ (m : ℕ).divisors, (d : ℂ) ^ (1 - 2 * s)) *
        besselK (s - 1 / 2) (2 * π * z.im * (m : ℕ)) *
        (Real.cos (2 * π * z.re * (m : ℕ)) : ℝ) := by
  have hO := (hasSum_eisFourierOsc z hs).summable
  have hW : Summable fun q : ℕ+ × ℕ+ => eisFourierPair z s q.1 q.2 := by
    have h := (((summable_pnat_signs hO id id Function.injective_id Function.injective_id).add
      (summable_pnat_signs hO id Neg.neg Function.injective_id neg_injective)).add
      (summable_pnat_signs hO Neg.neg id neg_injective Function.injective_id)).add
      (summable_pnat_signs hO Neg.neg Neg.neg neg_injective neg_injective)
    exact h.congr fun q => eisFourierOsc_four z s q.1 q.2
  rw [tsum_int_prod_eq_tsum_pnat_prod hO (fun n => by simp [eisFourierOsc])
    (fun c => by simp [eisFourierOsc])]
  simp_rw [eisFourierOsc_four]
  rw [tsum_pnat_prod_eq_tsum_divisorsAntidiagonal (W := eisFourierPair z s) hW]
  exact tsum_congr fun m => sum_eisFourierPair z s m

/-- **The Fourier expansion of the completed Eisenstein series**: for `Re s > 1`,

`Λ(z, s) = 2 ξ(2s) y^s + 2 ξ(2s − 1) y^{1−s}
    + ∑_{m ≥ 1} 8 √y m^{s − 1/2} σ_{1−2s}(m) K_{s − 1/2}(2π m y) cos(2π m x)`. -/
theorem completedEisenstein_fourier (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completedEisenstein z s = 2 * completedRiemannZeta (2 * s) * (z.im : ℂ) ^ s +
      2 * completedRiemannZeta (2 * s - 1) * (z.im : ℂ) ^ (1 - s) +
      ∑' m : ℕ+, 8 * (Real.sqrt z.im : ℝ) * (((m : ℕ) : ℂ) ^ (s - 1 / 2) *
        ∑ d ∈ (m : ℕ).divisors, (d : ℂ) ^ (1 - 2 * s)) *
        besselK (s - 1 / 2) (2 * π * z.im * (m : ℕ)) *
        (Real.cos (2 * π * z.re * (m : ℕ)) : ℝ) := by
  rw [completedEisenstein_eq_constantTerm_add z hs, tsum_eisFourierOsc z hs]

end TauTrack
