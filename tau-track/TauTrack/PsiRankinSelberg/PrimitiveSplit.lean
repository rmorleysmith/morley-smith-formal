module

public import TauTrack.PsiRankinSelberg.CosetPairs
public import TauTrack.PsiRankinSelberg.TwistFE
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The weight-one series of level `N` splits as `L(2s − 1, χ)` times a sum over primitive pairs

S69 stage 4(c) (`docs/S69-RANKIN-SELBERG-P.md`). For a Dirichlet character `χ` modulo `M` put

  `T(c, d) = [M ∣ c] χ(d) P(c, d) Q(c, d)^{−s}`   (`shimuraTerm`),

with `P(c, d) = c z̄ + d`, `Q(c, d) = |cz + d|²/y` (`TwistTheta.pf`, `qf`). Then
`T(n v) = χ(n) n^{1−2s} T(v)`: if `χ(n) ≠ 0` then `n` is prime to `M`, so `M ∣ nc ⟺ M ∣ c`
(`shimuraTerm_nsmul`). Sorting the nonzero vectors by their greatest common divisor
(Mathlib's `gammaSetDivGcdSigmaEquiv`, as in `Zeros/CoprimeEisenstein`),

  `Σ_{v ∈ ℤ²} T(v) = L(2s − 1, χ) · Σ_{(c, d) = 1, M ∣ c} T(c, d)`   (`tsum_shimuraTerm_eq`),

for `Re s > 3/2`. The generic step is `tsum_eq_mul_tsum_primitive`.

The character must be taken modulo the level `M` itself: with `χ₋₄` modulo 4 at level `144`, a
gcd divisible by 3 would break `M ∣ nc ⟺ M ∣ c`. So `L(2s − 1, χ)` is the `L`-function of `χ₋₄`
lifted to modulus 144, `L(2s − 1, χ₋₄)(1 + 3^{1−2s})`.
-/

@[expose] public section

open Complex EisensteinSeries
open scoped UpperHalfPlane

namespace TauTrack.PsiRankinSelberg.PrimitiveSplit

open TwistTheta

/-- **Sort by the greatest common divisor.** If `T(n v) = a(n) T(v)`, `T(0) = 0`, `a(0) = 0` and
`T` is summable, then `Σ_v T(v) = (Σ_n a(n)) Σ_{v primitive} T(v)`. -/
theorem tsum_eq_mul_tsum_primitive (T : (Fin 2 → ℤ) → ℂ) (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (hT0 : T 0 = 0) (hT : ∀ (n : ℕ) (x : Fin 2 → ℤ), T (n • x) = a n * T x)
    (hsum : Summable T) :
    ∑' v, T v = (∑' n, a n) * ∑' x : gammaSet 1 1 0, T x := by
  have hsumm : Summable fun v : Σ r : ℕ, gammaSet 1 r 0 => T v.2 :=
    (gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr hsum).congr fun v => by simp
  rw [← gammaSetDivGcdSigmaEquiv.symm.tsum_eq]
  simp_rw [gammaSetDivGcdSigmaEquiv_symm_eq]
  rw [hsumm.tsum_sigma, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : ∀ v : gammaSet 1 0 0, T v = 0 := fun v => by
      have hv : (v : Fin 2 → ℤ) = 0 := by
        have h := v.2.2
        rw [Int.gcd_eq_zero_iff] at h
        funext i
        fin_cases i
        · exact h.1
        · exact h.2
      rw [hv, hT0]
    simp [h0, ha0]
  · have : NeZero n := ⟨hn⟩
    rw [← (gammaSetDivGcdEquiv n).tsum_eq (fun v : gammaSet 1 1 0 => T v), ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [gammaSetDivGcdEquiv_eq, ← hT, ← gammaSet_eq_gcd_mul_divIntMap v.2]

variable (z : ℍ) {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ)

/-- `T(c, d) = [M ∣ c] χ(d) P(c, d) Q(c, d)^{−s}`. -/
noncomputable def shimuraTerm (v : Fin 2 → ℤ) : ℂ :=
  if (M : ℤ) ∣ v 0 then χ (v 1) * pf z (v 0) (v 1) / ((qf z (v 0) (v 1) : ℝ) : ℂ) ^ s else 0

/-- `χ(n) n / (n²)^s`, which is `χ(n) n^{1−2s}` (`shimuraCoeff_eq_term`). -/
noncomputable def shimuraCoeff (n : ℕ) : ℂ := χ n * n / (((n : ℝ) ^ 2 : ℝ) : ℂ) ^ s

theorem shimuraTerm_zero : shimuraTerm z χ s 0 = 0 := by
  simp [shimuraTerm, TwistFE.pf_zero]

theorem coprime_of_chi_ne_zero {n : ℕ} (h : χ n ≠ 0) : Nat.Coprime n M := by
  have hu : IsUnit (n : ZMod M) := by
    by_contra hu
    exact h (χ.map_nonunit hu)
  exact (ZMod.isUnit_iff_coprime n M).mp hu

/-- **Homogeneity**: `T(n v) = χ(n) n (n²)^{−s} T(v)`. -/
theorem shimuraTerm_nsmul (n : ℕ) (x : Fin 2 → ℤ) :
    shimuraTerm z χ s (n • x) = shimuraCoeff χ s n * shimuraTerm z χ s x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [shimuraCoeff, shimuraTerm_zero]
  have hx : ∀ i, (n • x) i = (n : ℤ) * x i := fun i ↦ by simp
  by_cases hχ : χ n = 0
  · have : χ (((n : ℤ) * x 1 : ℤ) : ZMod M) = 0 := by
      rw [Int.cast_mul, map_mul, Int.cast_natCast, hχ, zero_mul]
    simp [shimuraTerm, shimuraCoeff, hx, hχ]
  have hcop : IsCoprime (n : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (coprime_of_chi_ne_zero χ hχ)
  have hdvd : (M : ℤ) ∣ (n : ℤ) * x 0 ↔ (M : ℤ) ∣ x 0 :=
    ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩
  unfold shimuraTerm
  simp only [hx, hdvd]
  split_ifs with h
  · have hq : qf z (((n : ℤ) * x 0 : ℤ) : ℝ) (((n : ℤ) * x 1 : ℤ) : ℝ) =
        (n : ℝ) ^ 2 * qf z (x 0) (x 1) := by
      push_cast
      exact qf_mul z _ _ _
    have hp : pf z (((n : ℤ) * x 0 : ℤ) : ℝ) (((n : ℤ) * x 1 : ℤ) : ℝ) =
        (n : ℂ) * pf z (x 0) (x 1) := by
      push_cast
      rw [pf_mul]
      push_cast
      ring
    rw [hq, hp, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by positivity), Int.cast_mul, map_mul, Int.cast_natCast, shimuraCoeff,
      show χ n * χ (x 1 : ZMod M) * (n * pf z (x 0) (x 1)) =
        (χ n * n) * (χ (x 1 : ZMod M) * pf z (x 0) (x 1)) by ring, mul_div_mul_comm]
  · rw [mul_zero]

/-- `(n²)^s = n^{2s}` for `n ≥ 1`. -/
theorem natSq_cpow {n : ℕ} (hn : n ≠ 0) : (((n : ℝ) ^ 2 : ℝ) : ℂ) ^ s = (n : ℂ) ^ (2 * s) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have him : (Complex.log (n : ℂ)).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le, Complex.ofReal_im]
  rw [show (((n : ℝ) ^ 2 : ℝ) : ℂ) = ((n : ℝ) : ℂ) ^ (2 : ℂ) by norm_cast,
    ← Complex.cpow_mul]
  · norm_cast
  · simp [him, Real.pi_pos]
  · simp [him, Real.pi_pos.le]

/-- **The coefficients are the terms of `L(2s − 1, χ)`.** -/
theorem shimuraCoeff_eq_term (n : ℕ) :
    shimuraCoeff χ s n = LSeries.term (fun m ↦ χ m) (2 * s - 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [shimuraCoeff]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [shimuraCoeff, LSeries.term_of_ne_zero hn, natSq_cpow s hn,
    Complex.cpow_sub _ _ hn', Complex.cpow_one]
  field_simp

theorem fin2_eq (v : Fin 2 → ℤ) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

theorem epsteinTerm_eq_qf (t : ℝ) (v : Fin 2 → ℤ) :
    epsteinTerm t z v = qf z (v 0) (v 1) ^ (-t) := by
  rw [epsteinTerm_eq_rpow, TwistFE.qf_eq_epsteinForm, fin2_eq]

/-- `‖T(v)‖ ≤ √y · y^{σ'}/|cz + d|^{2σ'}` with `σ' = Re s − 1/2`. -/
theorem norm_shimuraTerm_le (v : Fin 2 → ℤ) :
    ‖shimuraTerm z χ s v‖ ≤ Real.sqrt z.im * epsteinTerm (s.re - 1 / 2) z v := by
  have hR : 0 ≤ Real.sqrt z.im * epsteinTerm (s.re - 1 / 2) z v :=
    mul_nonneg (Real.sqrt_nonneg _) (epsteinTerm_nonneg _ _ _)
  by_cases hv : v = 0
  · subst hv
    rw [shimuraTerm_zero, norm_zero]
    exact hR
  have hp : ((v 0, v 1) : ℤ × ℤ) ≠ 0 := by
    intro h
    apply hv
    rw [← fin2_eq v, show v 0 = 0 from congrArg Prod.fst h, show v 1 = 0 from congrArg Prod.snd h]
    simp
  have hq : 0 < qf z (v 0) (v 1) := by
    have h := TwistFE.qf_pos z hp
    simpa only using h
  rw [epsteinTerm_eq_qf]
  by_cases hM : (M : ℤ) ∣ v 0
  · have e : shimuraTerm z χ s v =
        χ (v 1 : ZMod M) * pf z (v 0) (v 1) / ((qf z (v 0) (v 1) : ℝ) : ℂ) ^ s := by
      unfold shimuraTerm; simp only [hM, ↓reduceIte]
    have h1 : ‖χ (v 1 : ZMod M)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hrp : qf z (v 0) (v 1) ^ (1 / 2 : ℝ) / qf z (v 0) (v 1) ^ s.re =
        qf z (v 0) (v 1) ^ (-(s.re - 1 / 2)) := by
      rw [← Real.rpow_sub hq]
      ring_nf
    rw [e, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, TwistFE.norm_pf_eq,
      mul_div_assoc, mul_div_assoc, hrp]
    calc ‖χ (v 1 : ZMod M)‖ * (Real.sqrt z.im * qf z (v 0) (v 1) ^ (-(s.re - 1 / 2)))
        ≤ 1 * (Real.sqrt z.im * qf z (v 0) (v 1) ^ (-(s.re - 1 / 2))) := by
          gcongr
      _ = _ := one_mul _
  · have e : shimuraTerm z χ s v = 0 := by unfold shimuraTerm; simp only [hM, ↓reduceIte]
    rw [e, norm_zero, ← epsteinTerm_eq_qf]
    exact hR

theorem summable_shimuraTerm (hs : 3 / 2 < s.re) : Summable (shimuraTerm z χ s) :=
  Summable.of_norm_bounded ((summable_epsteinTerm (by linarith) z).mul_left _)
    (norm_shimuraTerm_le z χ s)

/-- **The primitive decomposition**: for `Re s > 3/2`,
`Σ_{v ∈ ℤ²} [M ∣ c] χ(d) P Q^{−s} = L(2s − 1, χ) · Σ_{(c, d) = 1, M ∣ c} χ(d) P Q^{−s}`. -/
theorem tsum_shimuraTerm_eq (hs : 3 / 2 < s.re) :
    ∑' v, shimuraTerm z χ s v =
      LSeries (fun m ↦ χ m) (2 * s - 1) *
        ∑' v : CosetPairs.PairsN M, shimuraTerm z χ s (v.1 : Fin 2 → ℤ) := by
  rw [tsum_eq_mul_tsum_primitive _ _ (by simp [shimuraCoeff]) (shimuraTerm_zero z χ s)
    (shimuraTerm_nsmul z χ s) (summable_shimuraTerm z χ s hs)]
  congr 1
  · exact tsum_congr fun n ↦ shimuraCoeff_eq_term χ s n
  · refine (tsum_subtype_eq_of_support_subset (s := {v : gammaSet 1 1 0 | (M : ℤ) ∣ v.1 0})
      (f := fun v : gammaSet 1 1 0 ↦ shimuraTerm z χ s v) fun v hv ↦ ?_).symm
    by_contra h
    exact hv (by unfold shimuraTerm; rw [ite_eq_right_iff]; exact fun h' ↦ absurd h' h)

end TauTrack.PsiRankinSelberg.PrimitiveSplit
