module

public import TauTrack.Zeros.EisensteinFourier
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.PSeriesComplex
import Mathlib.Tactic

/-!
# The constant term of the completed Eisenstein series

`EisensteinFourier.lean` writes `Λ(z, s)`, `Re s > 1`, as a sum over pairs `(c, n) ∈ ℤ²`. The
pairs with `c = 0` and the pairs with `n = 0` do not depend on `x = Re z`; they sum to

  `2 ξ(2s) y^s + 2 ξ(2s − 1) y^{1−s}`,   `ξ(s) = π^{−s/2} Γ(s/2) ζ(s)`

(Mathlib's `completedRiemannZeta`). The remaining pairs carry the phases `e^{−2π i x c n}`.

* `hasSum_int_natAbs_cpow`: `∑_{n ≠ 0} |n|^{−v} = 2 ζ(v)`.
* `completedRiemannZeta_two_mul`: `ξ(2w) = π^{−w} Γ(w) ζ(2w)`.
* `eisFourierOsc`: the term `(c, n)` for `c, n ≠ 0`, and `0` otherwise.
* `hasSum_eisFourierOsc`, `completedEisenstein_eq_constantTerm_add`:
  **`Λ(z, s) = 2 ξ(2s) y^s + 2 ξ(2s − 1) y^{1−s} + ∑_{c, n ≠ 0} (term)`** for `Re s > 1`.

Batch S27(c) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane Filter Set MeasureTheory
open scoped Real Topology

namespace TauTrack

/-! ## Sums over the nonzero integers -/

/-- `∑_{n ≠ 0} |n|^{−v} = 2 ζ(v)` for `Re v > 1`. -/
theorem hasSum_int_natAbs_cpow {v : ℂ} (hv : 1 < v.re) :
    HasSum (fun n : ℤ => if n = 0 then 0 else 1 / ((n.natAbs : ℂ)) ^ v)
      (2 * riemannZeta v) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
    linarith
  have hsum : Summable fun k : ℕ => 1 / (k : ℂ) ^ v := Complex.summable_one_div_nat_cpow.mpr hv
  have hsum2 : Summable fun k : ℕ => 1 / ((k : ℂ) + 1) ^ v := by
    simpa using (summable_nat_add_iff 1).mpr hsum
  have h1 : HasSum (fun k : ℕ => 1 / (k : ℂ) ^ v) (riemannZeta v) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hv]
    exact hsum.hasSum
  have h2 : HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ v) (riemannZeta v) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hv]
    exact hsum2.hasSum
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert h1 using 1
    funext k
    by_cases hk : k = 0
    · simp [hk, hv0]
    · simp [hk]
  · convert h2 using 1
    funext k
    have h0 : (-((k : ℤ) + 1)) ≠ 0 := by omega
    have h3 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    simp only [h0, ↓reduceIte, h3]
    push_cast
    rfl

/-- `(1/(A n²))^w = A^{−w} |n|^{−2w}` for `A > 0` and an integer `n ≠ 0`. -/
theorem one_div_mul_sq_cpow {A : ℝ} (hA : 0 < A) {n : ℤ} (hn : n ≠ 0) (w : ℂ) :
    (1 / ((A * (n : ℝ) ^ 2 : ℝ) : ℂ)) ^ w =
      (A : ℂ) ^ (-w) * (1 / ((n.natAbs : ℂ)) ^ (2 * w)) := by
  have hm : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) * (n.natAbs : ℝ) := by
    rw [← sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hm0 : ((n.natAbs : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have harg : ((A * ((n.natAbs : ℝ) * (n.natAbs : ℝ)) : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [hsq, one_div, Complex.inv_cpow _ _ harg, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hA.le (by positivity), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hm.le hm.le, Complex.cpow_neg, two_mul,
    Complex.cpow_add _ _ hm0, Complex.ofReal_natCast, one_div, mul_inv]

/-- `(p/q)^{−w} = p^{−w} q^w` for `p, q > 0`. -/
theorem div_cpow_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (w : ℂ) :
    ((p / q : ℝ) : ℂ) ^ (-w) = (p : ℂ) ^ (-w) * (q : ℂ) ^ w := by
  have harg : ((q : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hq.le]
    exact Real.pi_ne_zero.symm
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp.le (inv_nonneg.mpr hq.le),
    Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg (q : ℂ), inv_inv]

/-- `ξ(2w) = π^{−w} Γ(w) ζ(2w)` for `Re w > 0`. -/
theorem completedRiemannZeta_two_mul {w : ℂ} (hw : 0 < w.re) :
    completedRiemannZeta (2 * w) = (π : ℂ) ^ (-w) * Complex.Gamma w * riemannZeta (2 * w) := by
  have h2 : 2 * w ≠ 0 := by
    intro h
    have : w = 0 := by simpa using h
    simp [this] at hw
  have hG : Complex.Gammaℝ (2 * w) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using hw)
  have e : Complex.Gammaℝ (2 * w) = (π : ℂ) ^ (-w) * Complex.Gamma w := by
    rw [Complex.Gammaℝ_def]
    congr 2 <;> ring
  rw [riemannZeta_def_of_ne_zero h2, ← e]
  field_simp

/-! ## The constant term -/

/-- The term `(c, n)` of the Fourier expansion for `c, n ≠ 0`, and `0` if `c = 0` or `n = 0`. -/
noncomputable def eisFourierOsc (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else eisFourierCoeff z s p

/-- The pairs `(0, n)` sum to `2 π^{−s} Γ(s) ζ(2s) y^s`. -/
theorem hasSum_eisFourierCoeff_zero_left (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => if p.1 = 0 then eisFourierCoeff z s p else 0)
      (2 * (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) * (z.im : ℂ) ^ s) := by
  have hy := z.im_pos
  have h0 : HasSum (fun n : ℤ => eisFourierCoeff z s (0, n))
      (2 * (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) * (z.im : ℂ) ^ s) := by
    have h := (hasSum_int_natAbs_cpow (v := 2 * s) (by simp; linarith)).mul_left
      ((π : ℂ) ^ (-s) * (z.im : ℂ) ^ s * Complex.Gamma s)
    convert h using 1
    · funext n
      by_cases hn : n = 0
      · simp [eisFourierCoeff, hn]
      · have e : π * (n : ℝ) ^ 2 / z.im = π / z.im * (n : ℝ) ^ 2 := by ring
        simp only [eisFourierCoeff, hn, ↓reduceIte]
        rw [e, one_div_mul_sq_cpow (div_pos Real.pi_pos hy) hn, div_cpow_neg Real.pi_pos hy]
        ring
    · ring
  refine (Function.Injective.hasSum_iff (g := fun n : ℤ => ((0 : ℤ), n))
    (fun a b h => by simpa using h) (fun p hp => ?_)).mp h0
  have hp1 : p.1 ≠ 0 := fun h => hp ⟨p.2, by rw [← h]⟩
  simp [hp1]

/-- The pairs `(c, 0)`, `c ≠ 0`, sum to `2 π^{−(s − 1/2)} Γ(s − 1/2) ζ(2s − 1) y^{1−s}`. -/
theorem hasSum_eisFourierCoeff_zero_right (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => if p.2 = 0 then (if p.1 = 0 then 0 else eisFourierCoeff z s p)
        else 0)
      (2 * (π : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) * riemannZeta (2 * s - 1) *
        (z.im : ℂ) ^ (1 - s)) := by
  have hy := z.im_pos
  have hyC : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hsqrt : ((Real.sqrt z.im : ℝ) : ℂ) * (z.im : ℂ) ^ (-(s - 1 / 2)) = (z.im : ℂ) ^ (1 - s) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le, ← Complex.cpow_add _ _ hyC]
    congr 1
    push_cast
    ring
  have h0 : HasSum (fun c : ℤ => if c = 0 then 0 else eisFourierCoeff z s (c, 0))
      (2 * (π : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) * riemannZeta (2 * s - 1) *
        (z.im : ℂ) ^ (1 - s)) := by
    have e2 : 2 * (s - 1 / 2) = 2 * s - 1 := by ring
    have h := (hasSum_int_natAbs_cpow (v := 2 * s - 1) (by simp; linarith)).mul_left
      ((π : ℂ) ^ (-(s - 1 / 2)) * (z.im : ℂ) ^ (1 - s) * Complex.Gamma (s - 1 / 2))
    convert h using 1
    · funext c
      by_cases hc : c = 0
      · simp [hc]
      · simp only [eisFourierCoeff, hc, ↓reduceIte]
        rw [one_div_mul_sq_cpow (mul_pos Real.pi_pos hy) hc, e2, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hy.le, ← hsqrt]
        ring
    · ring
  refine (Function.Injective.hasSum_iff (g := fun c : ℤ => (c, (0 : ℤ)))
    (fun a b h => by simpa using h) (fun p hp => ?_)).mp ?_
  · have hp2 : p.2 ≠ 0 := fun h => hp ⟨p.1, by rw [← h]⟩
    simp [hp2]
  · convert h0 using 1
    funext c
    simp

/-- **The oscillating part**: the pairs with `c, n ≠ 0` sum to `Λ(z, s)` minus the constant
term. -/
theorem hasSum_eisFourierOsc (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (eisFourierOsc z s) (completedEisenstein z s -
      2 * (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) * (z.im : ℂ) ^ s -
      2 * (π : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) * riemannZeta (2 * s - 1) *
        (z.im : ℂ) ^ (1 - s)) := by
  have h := ((hasSum_eisFourierCoeff z hs).sub (hasSum_eisFourierCoeff_zero_left z hs)).sub
    (hasSum_eisFourierCoeff_zero_right z hs)
  convert h using 1
  funext p
  by_cases h1 : p.1 = 0
  · simp [eisFourierOsc, h1]
  · by_cases h2 : p.2 = 0
    · simp [eisFourierOsc, h1, h2]
    · simp [eisFourierOsc, h1, h2]

/-- **The Fourier expansion with its constant term**: for `Re s > 1`,
`Λ(z, s) = 2 ξ(2s) y^s + 2 ξ(2s − 1) y^{1−s} + ∑_{c, n ≠ 0} (term)`. -/
theorem completedEisenstein_eq_constantTerm_add (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completedEisenstein z s = 2 * completedRiemannZeta (2 * s) * (z.im : ℂ) ^ s +
      2 * completedRiemannZeta (2 * s - 1) * (z.im : ℂ) ^ (1 - s) +
      ∑' p : ℤ × ℤ, eisFourierOsc z s p := by
  have e2 : 2 * s - 1 = 2 * (s - 1 / 2) := by ring
  have h1 := completedRiemannZeta_two_mul (w := s) (by linarith)
  have h2 := completedRiemannZeta_two_mul (w := s - 1 / 2) (by rw [sub_half_re]; linarith)
  rw [← e2] at h2
  rw [(hasSum_eisFourierOsc z hs).tsum_eq, h1, h2]
  ring

end TauTrack
