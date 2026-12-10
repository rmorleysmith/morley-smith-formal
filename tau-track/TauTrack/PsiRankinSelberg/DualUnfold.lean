module

public import TauTrack.PsiRankinSelberg.DualEtaIds

/-!
# The orbit of `0`: the dual series at `−1/u` and the unfolding

S69 stage 5(c), Lean piece (e) (`docs/S69-RANKIN-SELBERG-P.md`), for the orbit of the cusp `0`.

**The series.** Under `z = W₁₄₄u` the point `144z` is `−1/u`, and `E_{φ₀}(−1/u) = ū^{−1} E_Ψ(u)`
with `Ψ(c, d) = φ₀(−d, c)` (`wSeries_smul` at `S`). The pairs of `Ψ` are `12 · (c, d)` with
`48 ∣ c`, `c/(36d) ∈ ℤ₍₃₎`, and weight `3456 i χ₋₄(−d)(1 − 3[3 ∣ d])` (`psi0'_eq`). Write `x = 3^{1−2s}`.
The weight `ψ` at `12v` satisfies `ψ(3w) = −ψ(w) + 3ψ_A(w)`, `ψ_A` its part with `3 ∤ d`
(`psi0'_three_mul`), and `ψ_A = −3456 i [144 ∣ c] η(d)` (`psi0'_A`). Sorting the pairs by whether
`3 ∣ d` (`tsum_recursion_three`):

  `(1 + 3^{1−2s}) E_Ψ(u, s) = −3456 i · 12^{1−2s} (1 + 3^{2−2s}) · Σ_{144 ∣ c} η(d) (c ū + d) Q^{−s}`

(`wSeries_psi0_eq`), with the Shimura series of level 144 and character `η` on the right. So
`E_Ψ` is `L(2s − 1, χ₋₄)(1 + 3^{2−2s})` times the primitive series, as in the plan, without
dividing by an `L`-value.
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.PsiRankinSelberg.DualUnfold

open TauTrack TauTrack.PsiRankinSelberg TwistTheta TwistFE ShimuraLink ShimuraUnfold PairingWeight
  ShimuraInputs ShimuraContinuation DualWeight DualSeries NormalizerSubst F1Form F1Shifts
  Eta26Form DualDropH ShimuraKernel DualOrbits PrimitiveSplit EisensteinDual

/-! ### `ℤ₍₃₎`-ratios -/

theorem inZ3_mul_iff {k : ℤ} (hk : k ≠ 0) (x y : ℤ) : InZ3 (k * x) (k * y) ↔ InZ3 x y := by
  constructor
  · rintro ⟨m, n, hn, h⟩
    exact ⟨m, n, hn, mul_left_cancel₀ hk (by linear_combination h)⟩
  · rintro ⟨m, n, hn, h⟩
    exact ⟨m, n, hn, by linear_combination k * h⟩

theorem inZ3_neg_iff (x y : ℤ) : InZ3 x (-y) ↔ InZ3 x y := by
  constructor
  · rintro ⟨m, n, hn, h⟩
    exact ⟨-m, n, hn, by linear_combination h⟩
  · rintro ⟨m, n, hn, h⟩
    exact ⟨-m, n, hn, by linear_combination h⟩

/-- If `x/(9y) ∈ ℤ₍₃₎` and `y ≠ 0` then `9 ∣ x`; more precisely `3^{v₃(y)+2} ∣ x`. -/
theorem pow_dvd_of_inZ3 {x d : ℤ} (hd : d ≠ 0) (h : InZ3 x (36 * d)) :
    ∃ a : ℕ, (3 : ℤ) ^ (a + 2) ∣ x ∧ ∃ d' : ℤ, ¬ (3 : ℤ) ∣ d' ∧ d = 3 ^ a * d' := by
  obtain ⟨a, d', hd', rfl⟩ := exists_three_pow_mul hd
  have h4 : ¬ (3 : ℤ) ∣ 4 * d' := by
    intro h3
    rcases Int.prime_three.dvd_or_dvd h3 with h | h
    · norm_num at h
    · exact hd' h
  have e : 36 * (3 ^ a * d') = 3 ^ (a + 2) * (4 * d') := by ring
  rw [e, inZ3_pow_mul_iff h4] at h
  exact ⟨a, h, d', hd', rfl⟩

/-! ### The Gauss sum at an integer multiple of `12` -/

/-- **`G(12K) = 24 i χ₋₄(K)(1 − 3[3 ∣ K])`** for every integer `K`. -/
theorem gaussEta_twelve_int (K : ℤ) :
    gaussEta ((12 * K : ℤ) : ZMod 144) =
      24 * I * (chiFour (K : ZMod 4) * (if (3 : ℤ) ∣ K then -2 else 1)) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg K (by norm_num : (12 : ℤ) ≠ 0))
  have hm12 : m < 12 := by omega
  have hcast : ((12 * K : ℤ) : ZMod 144) = ((12 * m : ℕ) : ZMod 144) := by
    have : (12 * K : ℤ) = ((12 * m : ℕ) : ℤ) + 144 * (K / 12) := by push_cast; omega
    rw [this]
    push_cast
    rw [show (144 : ZMod 144) = 0 from rfl]
    ring
  rw [hcast, gaussEta_twelve_mul, gaussTab, Nat.mod_eq_of_lt hm12, chiFour_natCast_eq,
    chiFour_intCast_eq]
  have h2 : (K % 2 = 0) ↔ m % 2 = 0 := by omega
  have h4 : (K % 4 = 1) ↔ m % 4 = 1 := by omega
  have h3 : ((3 : ℤ) ∣ K) ↔ 3 ∣ m := by omega
  simp only [h2, h4, h3]

/-! ### The weight at `−1/u` -/

/-- **`Ψ(c, d) = φ₀(−d, c)`**, the weight of the orbit of `0` after `Z ↦ −1/Z`. -/
noncomputable def psi0 (p : ℤ × ℤ) : ℂ := phi0 (-p.2, p.1)

/-- `Ψ` at `12v`. -/
noncomputable def psi0' (v : ℤ × ℤ) : ℂ := psi0 (12 * v.1, 12 * v.2)

theorem norm_psi0_le (p : ℤ × ℤ) : ‖psi0 p‖ ≤ dualBound := norm_phi0_le _

theorem norm_psi0'_le (v : ℤ × ℤ) : ‖psi0' v‖ ≤ dualBound := norm_phi0_le _

theorem twelve_mul_ediv_twelve (c : ℤ) : (12 * c) / 144 = c / 12 := by
  rw [show (144 : ℤ) = 12 * 12 by norm_num, Int.mul_ediv_mul_of_pos _ _ (by norm_num)]

open Classical in
/-- **The weight in closed form**: `ψ(c, d) = 3456 i χ₋₄(−d)(1 − 3[3 ∣ d])` on `48 ∣ c`,
`c/(36d) ∈ ℤ₍₃₎`, and `0` elsewhere. -/
theorem psi0'_eq (c d : ℤ) :
    psi0' (c, d) = if (48 : ℤ) ∣ c ∧ InZ3 c (36 * d) then
      3456 * I * (chiFour ((-d : ℤ) : ZMod 4) * (if (3 : ℤ) ∣ d then -2 else 1)) else 0 := by
  have e1 : (-(12 * d)) / 12 = -d := by
    rw [show -(12 * d) = 12 * (-d) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  have eG : gaussEta ((-(12 * d) : ℤ) : ZMod 144) =
      24 * I * (chiFour ((-d : ℤ) : ZMod 4) * (if (3 : ℤ) ∣ d then -2 else 1)) := by
    rw [show -(12 * d) = 12 * (-d) by ring, gaussEta_twelve_int]
    simp only [Int.dvd_neg]
  simp only [psi0', psi0, phi0, Z0, e1, twelve_mul_ediv_twelve]
  rw [dualPhi_eq]
  simp only [eG]
  by_cases h12 : (12 : ℤ) ∣ c
  · obtain ⟨e, rfl⟩ := h12
    have he : (12 * e) / 12 = e := Int.mul_ediv_cancel_left _ (by norm_num)
    have hz : ((12 * (12 * e) : ℤ) : ZMod 144) = 0 := by
      rw [show 12 * (12 * e) = 144 * e by ring]
      push_cast
      rw [show (144 : ZMod 144) = 0 from rfl, zero_mul]
    have hiff : ((4 : ℤ) ∣ e ∧ InZ3 e (3 * -d)) ↔ ((48 : ℤ) ∣ 12 * e ∧ InZ3 (12 * e) (36 * d)) := by
      rw [show (36 : ℤ) * d = 12 * (3 * d) by ring, inZ3_mul_iff (by norm_num),
        show (3 : ℤ) * -d = -(3 * d) by ring, inZ3_neg_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    simp only [he, hz, ↓reduceIte, hiff]
    split_ifs <;> ring
  · have h48 : ¬ ((48 : ℤ) ∣ c ∧ InZ3 c (36 * d)) := fun h ↦ h12 (by omega)
    have hz : ((12 * c : ℤ) : ZMod 144) ≠ 0 := by
      intro h
      apply h12
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 144).mp h
      exact ⟨t, by omega⟩
    simp only [h48, hz, ↓reduceIte]
    split_ifs <;> ring

open Classical in
/-- **The part with `3 ∤ d`** is `−3456 i [144 ∣ c] η(d)`. -/
theorem psi0'_A (c d : ℤ) :
    (if (3 : ℤ) ∣ d then 0 else psi0' (c, d)) =
      -3456 * I * (if (144 : ℤ) ∣ c then etaShimura (d : ZMod 144) else 0) := by
  rw [psi0'_eq, etaShimura_intCast]
  by_cases h3 : (3 : ℤ) ∣ d
  · simp [h3]
  have hiff : ((48 : ℤ) ∣ c ∧ InZ3 c (36 * d)) ↔ (144 : ℤ) ∣ c := by
    have h4 : ¬ (3 : ℤ) ∣ 4 * d := by
      intro h
      rcases Int.prime_three.dvd_or_dvd h with h | h
      · norm_num at h
      · exact h3 h
    rw [show (36 : ℤ) * d = 3 ^ 2 * (4 * d) by ring, inZ3_pow_mul_iff h4]
    constructor
    · rintro ⟨h1, h2⟩; norm_num at h2; omega
    · intro h; exact ⟨by omega, by norm_num; omega⟩
  have hneg : chiFour ((-d : ℤ) : ZMod 4) = -chiFour (d : ZMod 4) := by
    rw [Int.cast_neg, show -(d : ZMod 4) = (-1) * (d : ZMod 4) by ring, map_mul]
    rw [show ((-1 : ZMod 4)) = ((3 : ℤ) : ZMod 4) by decide, chiFour_intCast_eq]
    norm_num
  simp only [h3, ↓reduceIte, hiff, hneg]
  split_ifs <;> ring

/-- **The recursion under `v ↦ 3v`**: `ψ(3w) = −ψ(w) + 3ψ_A(w)`. -/
theorem psi0'_three_mul (c d : ℤ) :
    psi0' (3 * c, 3 * d) = -psi0' (c, d) + 3 * (if (3 : ℤ) ∣ d then 0 else psi0' (c, d)) := by
  rw [psi0'_eq, psi0'_eq]
  by_cases hd2 : (2 : ℤ) ∣ d
  · have h0 : ∀ e : ℤ, (2 : ℤ) ∣ e → chiFour (e : ZMod 4) = 0 := fun e he ↦ by
      rw [chiFour_intCast_eq]; simp [show e % 2 = 0 by omega]
    rw [h0 (-(3 * d)) (by omega), h0 (-d) (by omega)]
    simp
  have hd : d ≠ 0 := by rintro rfl; exact hd2 (dvd_zero _)
  have hchi : chiFour ((-(3 * d) : ℤ) : ZMod 4) = -chiFour ((-d : ℤ) : ZMod 4) := by
    rw [show (-(3 * d) : ℤ) = 3 * (-d) by ring, Int.cast_mul, map_mul]
    rw [show ((3 : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) from rfl, chiFour_intCast_eq]
    norm_num
  have hiff : ((48 : ℤ) ∣ 3 * c ∧ InZ3 (3 * c) (36 * (3 * d))) ↔
      ((48 : ℤ) ∣ c ∧ InZ3 c (36 * d)) := by
    rw [show (36 : ℤ) * (3 * d) = 3 * (36 * d) by ring, inZ3_mul_iff (by norm_num)]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, -⟩ := pow_dvd_of_inZ3 hd h2
      have h9 : (9 : ℤ) ∣ c := by
        have := (pow_dvd_pow (3 : ℤ) (by omega : 2 ≤ a + 2)).trans ha
        norm_num at this
        exact this
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have h33 : (3 : ℤ) ∣ 3 * d := dvd_mul_right 3 d
  by_cases hC : (48 : ℤ) ∣ c ∧ InZ3 c (36 * d)
  · have hC' := hiff.mpr hC
    simp only [hC.1, hC.2, hC'.1, hC'.2, and_self, h33, ↓reduceIte, hchi]
    split_ifs <;> ring
  · have hC' := mt hiff.mp hC
    simp only [hC, hC', ↓reduceIte]
    split_ifs <;> ring

/-- **A nonzero pair with `3 ∣ d` has `3 ∣ c`.** -/
theorem three_dvd_of_psi0' {c d : ℤ} (h3 : (3 : ℤ) ∣ d) (h : psi0' (c, d) ≠ 0) : (3 : ℤ) ∣ c := by
  rw [psi0'_eq] at h
  by_cases hd : d = 0
  · subst hd
    have h0 : chiFour ((0 : ℤ) : ZMod 4) = 0 := by rw [chiFour_intCast_eq]; simp
    simp only [neg_zero, h0] at h
    simp at h
  by_cases hc : (48 : ℤ) ∣ c ∧ InZ3 c (36 * d)
  · obtain ⟨a, ha, -⟩ := pow_dvd_of_inZ3 hd hc.2
    exact (dvd_pow_self 3 (by omega : a + 2 ≠ 0)).trans ha
  · simp [hc] at h

/-- **The support of `Ψ`**: `Ψ(p) ≠ 0` only at `p = 12v`. -/
theorem psi0_support {p : ℤ × ℤ} (h : psi0 p ≠ 0) : ∃ v : ℤ × ℤ, p = (12 * v.1, 12 * v.2) := by
  have h' : dualPhi (-p.2, p.1) ≠ 0 := by
    intro h0
    apply h
    simp only [psi0, phi0, h0, ite_self]
  obtain ⟨c₁, D, -, hcd⟩ := dualPhi_support h'
  have h1 : p.2 = 12 * (-c₁) := by have := congrArg Prod.fst hcd; simp at this; linarith
  have h2 : p.1 = 12 * (12 * D) := by have := congrArg Prod.snd hcd; simp at this; linarith
  exact ⟨(12 * D, -c₁), Prod.ext h2 h1⟩

/-! ### The series -/

/-- One term `(c ū + d) Q_u(c, d)^{−s}`. -/
noncomputable def tT (u : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  pf u p.1 p.2 / ((qf u p.1 p.2 : ℝ) : ℂ) ^ s

/-- The scaling factor `m (m²)^{−s} = m^{1−2s}`. -/
noncomputable def scl (m : ℕ) (s : ℂ) : ℂ := (m : ℂ) / ((((m : ℝ) ^ 2 : ℝ) : ℂ) ^ s)

theorem tT_scale (m : ℕ) (u : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    tT u s ((m : ℤ) * p.1, (m : ℤ) * p.2) = scl m s * tT u s p := by
  unfold tT scl
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [pf_mul, qf_mul, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by positivity)]
  push_cast
  rw [mul_div_mul_comm]

theorem wSeries_eq_tsum (Φ : ℤ × ℤ → ℂ) (u : ℍ) (s : ℂ) :
    wSeries Φ u s = ∑' p, Φ p * tT u s p := by
  unfold wSeries tT
  exact tsum_congr fun p ↦ mul_div_assoc _ _ _

/-- The point `u/144`. -/
noncomputable def divPt (u : ℍ) : ℍ :=
  ⟨(u : ℂ) / 144, by
    rw [Complex.div_ofNat_im]
    exact div_pos u.im_pos (by norm_num)⟩

theorem scalePt_divPt (u : ℍ) : scalePt 144 (divPt u) = u := by
  apply UpperHalfPlane.ext
  change ((144 : ℕ) : ℂ) * ((u : ℂ) / 144) = u
  push_cast
  field_simp

theorem summable_tT {Φ : ℤ × ℤ → ℂ} {B : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) {s : ℂ}
    (hs : 3 / 2 < s.re) (u : ℍ) : Summable fun p ↦ Φ p * tT u s p := by
  have h := summable_wTerm hΦ hs (divPt u)
  rw [scalePt_divPt] at h
  simpa only [tT, mul_div_assoc] using h

/-- The map `v ↦ mv`. -/
def scaleVec (m : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (m * v.1, m * v.2)

theorem scaleVec_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (scaleVec m) := by
  intro v w h
  simp only [scaleVec, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hm h.1) (mul_left_cancel₀ hm h.2)

open Classical in
/-- **Sorting by `3 ∣ d`.** If `ψ(3w) = −ψ(w) + κψ_A(w)` and every nonzero pair with `3 ∣ d` has
`3 ∣ c`, then `(1 + 3^{1−2s}) Σ ψ T = (1 + κ · 3^{1−2s}) Σ ψ_A T`. -/
theorem tsum_recursion_three {ψ : ℤ × ℤ → ℂ} {B : ℝ} (hb : ∀ v, ‖ψ v‖ ≤ B) (κ : ℂ)
    (h2 : ∀ c d : ℤ, (3 : ℤ) ∣ d → ψ (c, d) ≠ 0 → (3 : ℤ) ∣ c)
    (h3 : ∀ c d : ℤ, ψ (3 * c, 3 * d) = -ψ (c, d) + κ * (if (3 : ℤ) ∣ d then 0 else ψ (c, d)))
    {s : ℂ} (hs : 3 / 2 < s.re) (u : ℍ) :
    (1 + scl 3 s) * ∑' v, ψ v * tT u s v =
      (1 + κ * scl 3 s) * ∑' v, (if (3 : ℤ) ∣ v.2 then 0 else ψ v) * tT u s v := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  set A : ℤ × ℤ → ℂ := fun v ↦ if (3 : ℤ) ∣ v.2 then 0 else ψ v with hA
  set Bv : ℤ × ℤ → ℂ := fun v ↦ if (3 : ℤ) ∣ v.2 then ψ v else 0 with hBv
  have hbA : ∀ v, ‖A v‖ ≤ B := fun v ↦ by
    simp only [hA]; split_ifs
    · rw [norm_zero]; exact hB0
    · exact hb v
  have hbB : ∀ v, ‖Bv v‖ ≤ B := fun v ↦ by
    simp only [hBv]; split_ifs
    · exact hb v
    · rw [norm_zero]; exact hB0
  have sψ := summable_tT hb hs u
  have sA := summable_tT hbA hs u
  have sB := summable_tT hbB hs u
  have hsplit : ∑' v, ψ v * tT u s v = ∑' v, A v * tT u s v + ∑' v, Bv v * tT u s v := by
    rw [← sA.tsum_add sB]
    refine tsum_congr fun v ↦ ?_
    simp only [hA, hBv]
    split_ifs <;> ring
  have hsupp : Function.support (fun v ↦ Bv v * tT u s v) ⊆ Set.range (scaleVec 3) := by
    intro v hv
    have hv' : Bv v ≠ 0 := left_ne_zero_of_mul hv
    simp only [hBv] at hv'
    split_ifs at hv' with hd
    swap
    · exact absurd rfl hv'
    obtain ⟨c', hc'⟩ := h2 v.1 v.2 hd hv'
    obtain ⟨d', hd'⟩ := hd
    exact ⟨(c', d'), by simp only [scaleVec]; exact Prod.ext hc'.symm hd'.symm⟩
  have hre := (scaleVec_injective (by norm_num : (3 : ℤ) ≠ 0)).tsum_eq hsupp
  have hterm : ∀ w : ℤ × ℤ, Bv (scaleVec 3 w) * tT u s (scaleVec 3 w) =
      scl 3 s * (-(ψ w * tT u s w) + κ * (A w * tT u s w)) := by
    intro w
    have h33 : (3 : ℤ) ∣ 3 * w.2 := dvd_mul_right 3 w.2
    have e3 := tT_scale 3 u s w
    simp only [Nat.cast_ofNat] at e3
    simp only [hBv, hA, scaleVec, h33, ↓reduceIte, e3, h3]
    ring
  have hB : ∑' v, Bv v * tT u s v =
      scl 3 s * (-(∑' v, ψ v * tT u s v) + κ * ∑' v, A v * tT u s v) := by
    rw [← hre, tsum_congr hterm, tsum_mul_left, sψ.neg.tsum_add (sA.mul_left κ), tsum_neg,
      tsum_mul_left]
  have hE : ∑' v, ψ v * tT u s v = ∑' v, A v * tT u s v +
      scl 3 s * (-(∑' v, ψ v * tT u s v) + κ * ∑' v, A v * tT u s v) := by
    rw [← hB]; exact hsplit
  change (1 + scl 3 s) * _ = (1 + κ * scl 3 s) * ∑' v, A v * tT u s v
  linear_combination hE

/-- **The Shimura series as a sum over `ℤ²`.** -/
theorem tsum_shimuraTerm_prod (u : ℍ) (s : ℂ) :
    ∑' v, shimuraTerm u etaShimura s v =
      ∑' p : ℤ × ℤ, (if (144 : ℤ) ∣ p.1 then etaShimura (p.2 : ZMod 144) else 0) * tT u s p := by
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [finTwoArrowEquiv_symm_apply, shimuraTerm, tT, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
  split_ifs <;> simp [mul_div_assoc]

/-- **The series of the orbit of `0` at `u`**:
`(1 + 3^{1−2s}) E_Ψ(u, s) = 12^{1−2s}(1 + 3^{2−2s}) (−3456 i) Σ_{144 ∣ c} η(d)(cū + d) Q^{−s}`. -/
theorem wSeries_psi0_eq {s : ℂ} (hs : 3 / 2 < s.re) (u : ℍ) :
    (1 + scl 3 s) * wSeries psi0 u s =
      scl 12 s * (1 + 3 * scl 3 s) * (-3456 * I) * ∑' v, shimuraTerm u etaShimura s v := by
  have hsupp : Function.support (fun p ↦ psi0 p * tT u s p) ⊆ Set.range (scaleVec 12) := by
    intro p hp
    obtain ⟨v, hv⟩ := psi0_support (left_ne_zero_of_mul hp)
    exact ⟨v, hv.symm⟩
  have hre := (scaleVec_injective (by norm_num : (12 : ℤ) ≠ 0)).tsum_eq hsupp
  have h12 : wSeries psi0 u s = scl 12 s * ∑' v, psi0' v * tT u s v := by
    rw [wSeries_eq_tsum, ← hre, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    have e := tT_scale 12 u s v
    simp only [Nat.cast_ofNat] at e
    simp only [scaleVec, e, psi0']
    ring
  have hrec := tsum_recursion_three norm_psi0'_le 3
    (fun c d h3 h ↦ three_dvd_of_psi0' h3 h) psi0'_three_mul hs u
  have hA : ∑' v, (if (3 : ℤ) ∣ v.2 then 0 else psi0' v) * tT u s v =
      -3456 * I * ∑' v, shimuraTerm u etaShimura s v := by
    rw [tsum_shimuraTerm_prod, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    obtain ⟨c, d⟩ := v
    rw [psi0'_A]
    ring
  rw [h12, show (1 + scl 3 s) * (scl 12 s * ∑' v, psi0' v * tT u s v) =
    scl 12 s * ((1 + scl 3 s) * ∑' v, psi0' v * tT u s v) by ring, hrec, hA]
  ring

/-! ### Invariance of the orbit-`0` integrand -/

theorem vadd_smul_Gamma0 (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 144) (z : ℍ) :
    ((k : ℝ) / 12) +ᵥ (γ • z) = shiftConj (-k) γ hγ • (((k : ℝ) / 12) +ᵥ z) := by
  rw [← upperRightHom_smul_GL, ← upperRightHom_smul_GL, sl_moeb, sl_moeb, ← mul_smul, ← mul_smul]
  change (upperRightHom ((k : ℝ) / 12) * mapGL ℝ γ) • z = (mapGL ℝ (shiftConj (-k) γ hγ) * _) • z
  rw [upperRightHom_mul_mapGL k hγ]

/-- **A translate by `k/12` of a `Γ₀(144)`-invariant function is `Γ₀(144)`-invariant.** -/
theorem invariant_comp_vadd (k : ℤ) {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      F (((k : ℝ) / 12) +ᵥ (γ • z)) = F (((k : ℝ) / 12) +ᵥ z) := fun γ hγ z ↦ by
  rw [vadd_smul_Gamma0 k hγ, hF _ (shiftConj_mem (-k) hγ)]

/-- **The averaged integrand as a sum of translates** (the pointwise identity of piece (c)). -/
theorem dualIntegrand_shiftAvg_eq (Φ : ℤ × ℤ → ℂ) (m n : ℕ) (s : ℂ) (z : ℍ) :
    dualIntegrand f1G (shiftAvg m n eta26Form) Φ s z =
      ∑ j ∈ Finset.range n, dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s
        ((((-((m * j : ℕ) : ℤ) : ℤ) : ℝ) / 12) +ᵥ z) := by
  simp only [dualIntegrand_vadd, shear_shear_neg, pairing, UpperHalfPlane.vadd_im, f1G_vadd_neg]
  rw [dualIntegrand, pairing, shiftAvg, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, conj_exp_twelve]
  ring

/-- **The orbit-`0` integrand is `Γ₀(144)`-invariant.** -/
theorem dualIntegrand_shiftAvg_invariant {Φ : ℤ × ℤ → ℂ}
    (he : ∀ (t : ℤ) (γ : Gamma0 144) (u : ℤ × ℤ),
      chiAt chiF γ * conj (chiAt psi144 γ) * Φ (shear t (rowMul u (levelConj γ)⁻¹)) =
        Φ (shear t u)) (m n : ℕ) (s : ℂ) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      dualIntegrand f1G (shiftAvg m n eta26Form) Φ s (γ • z) =
        dualIntegrand f1G (shiftAvg m n eta26Form) Φ s z := fun γ hγ z ↦ by
  rw [dualIntegrand_shiftAvg_eq, dualIntegrand_shiftAvg_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact invariant_comp_vadd _ (dualIntegrand_g_invariant
    (Φ := fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) (he ((m * j : ℕ) : ℤ)) s) γ hγ z

/-! ### The orbit-`0` integrand at `W₁₄₄ u` -/

open DualEtaIds in
/-- **The Fricke dual of `A₀f₂`**, up to `24√3 i u³`:
`F′ = 10368 f₂(12u) + 1296 Q(3u) + 1152 f₂(4u) − 144 Q(u)` (`shiftAvg_one_twelve_frickePt`). -/
noncomputable def fDual (u : ℍ) : ℂ :=
  10368 * f2C (12 * u) + 1296 * qEta (3 * u) + 1152 * f2C (4 * u) - 144 * qEta u

/-- `g + h`, the Fricke dual of `g` (`f1G_frickePt`). -/
noncomputable def ghSum (u : ℍ) : ℂ := f1G u + f1H u

theorem scalePt_frickePt (u : ℍ) :
    scalePt 144 (EisensteinDual.negInvPt (scalePt 144 u)) = ModularGroup.S • u := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  change ((144 : ℕ) : ℂ) * ((EisensteinDual.negInvPt (scalePt 144 u) : ℍ) : ℂ) = (-(u : ℂ))⁻¹
  rw [EtaFricke.coe_frickePt]
  have hu : (u : ℂ) ≠ 0 := DualEtaIds.ne_zero_of_im_pos u.im_pos
  push_cast
  field_simp

theorem rowMul_S_inv (p : ℤ × ℤ) : rowMul p ModularGroup.S⁻¹ = (-p.2, p.1) := by
  simp [rowMul, ModularGroup.S]

theorem im_frickePt (u : ℍ) :
    (EisensteinDual.negInvPt (scalePt 144 u)).im = u.im / (144 * Complex.normSq u) := by
  change ((EisensteinDual.negInvPt (scalePt 144 u) : ℍ) : ℂ).im = _
  rw [EtaFricke.coe_frickePt]
  have hn : 0 < Complex.normSq (u : ℂ) := Complex.normSq_pos.mpr (DualEtaIds.ne_zero_of_im_pos u.im_pos)
  simp only [Complex.div_im, Complex.normSq_mul, Complex.mul_im, Complex.mul_re]
  simp only [Complex.neg_im, Complex.neg_re, Complex.one_im, Complex.one_re, Complex.natCast_re,
    Complex.natCast_im, Complex.normSq_natCast, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

/-- **The orbit-`0` integrand at `W₁₄₄ u`**: the powers of `u` cancel,
`D₀(Wu) = (i/6) (g + h)(u) \overline{F′(u)} y² E_Ψ(u, s)`. -/
theorem dualIntegrand_orbit0_frickePt (s : ℂ) (u : ℍ) :
    dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s
        (EisensteinDual.negInvPt (scalePt 144 u)) =
      I / 6 * (pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹ * wSeries psi0 u s) := by
  have hrow : (fun p ↦ phi0 (rowMul p ModularGroup.S⁻¹)) = psi0 := by
    funext p; rw [rowMul_S_inv]; rfl
  unfold dualIntegrand pairing
  rw [scalePt_frickePt, wSeries_smul, denom_S, hrow, DualEtaIds.f1G_frickePt, DualEtaIds.shiftAvg_one_twelve_frickePt,
    im_frickePt]
  have hu : (u : ℂ) ≠ 0 := DualEtaIds.ne_zero_of_im_pos u.im_pos
  have hy : (u.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.im_pos.ne'
  have hn : ((Complex.normSq (u : ℂ) : ℝ) : ℂ) = (u : ℂ) * conj (u : ℂ) := (Complex.mul_conj _).symm
  have hcu : conj (u : ℂ) ≠ 0 := (map_ne_zero _).mpr hu
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, ghSum, fDual]
  push_cast
  rw [hn]
  field_simp
  rw [h3]
  ring

/-- **The orbit-`0` integral after `W₁₄₄`**: for `Re s > 3/2`,
`(1 + 3^{1−2s}) J₀ = 576 · 12^{1−2s}(1 + 3^{2−2s}) ∫_{D₁₄₄} (g + h) \overline{F′} y³ · y^{−1} E(u, s)`,
`E` the Shimura series of level 144 with character `η`. -/
theorem integral_orbit0_eq {s : ℂ} (hs : 3 / 2 < s.re) :
    (1 + scl 3 s) * ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s z =
      576 * scl 12 s * (1 + 3 * scl 3 s) *
        ∫ u in domainN 144, pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹ *
          ∑' v, shimuraTerm u etaShimura s v := by
  rw [← setIntegral_domainN_comp_frickePt (dualIntegrand_shiftAvg_invariant phi0_shear_eigen 1 12 s),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only
  rw [dualIntegrand_orbit0_frickePt]
  have h := wSeries_psi0_eq hs u
  linear_combination (I / 6 * (pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹)) * h -
    576 * scl 12 s * (1 + 3 * scl 3 s) * (pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹) *
      (∑' v, shimuraTerm u etaShimura s v) * I_sq

/-! ### The Shimura integrand as a dual integrand -/

/-- The weight `(c, d) ↦ η(d)` of the Shimura series, read on `ℤ²`. -/
noncomputable def etaPhi (p : ℤ × ℤ) : ℂ := etaShimura (p.2 : ZMod 144)

theorem norm_etaPhi_le (p : ℤ × ℤ) : ‖etaPhi p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _

theorem etaShimura_sub_twelve_mul (x y : ℤ) :
    etaShimura (((x - 12 * y : ℤ)) : ZMod 144) = etaShimura (x : ZMod 144) := by
  rw [etaShimura_intCast, etaShimura_intCast]
  have h3 : (3 : ℤ) ∣ x - 12 * y ↔ (3 : ℤ) ∣ x := by omega
  have h4 : ((x - 12 * y : ℤ) : ZMod 4) = (x : ZMod 4) := by
    push_cast
    rw [show (12 : ZMod 4) = 0 from rfl]
    ring
  rw [h4]
  simp only [h3]

theorem etaPhi_shear (k : ℤ) (p : ℤ × ℤ) : etaPhi (p.1, p.2 - 12 * k * p.1) = etaPhi p := by
  unfold etaPhi
  rw [show p.2 - 12 * k * p.1 = p.2 - 12 * (k * p.1) by ring, etaShimura_sub_twelve_mul]

/-- **`η` is an eigen-weight**: `χ₁₂(γ) ψ̄(γ) η((c, d)γ'^{−1}) = η(d)`. -/
theorem etaPhi_eigen (γ : Gamma0 144) (u : ℤ × ℤ) :
    chiAt chiF γ * conj (chiAt psi144 γ) * etaPhi (rowMul u (levelConj γ)⁻¹) = etaPhi u := by
  have had := a_mul_d γ
  rw [chiAt_mul_conj, rowMul_levelConj_inv, toHomUnits_val]
  unfold etaPhi
  have h2 : ((u.2 * (γ : SL(2, ℤ)) 0 0 - 144 * (γ : SL(2, ℤ)) 0 1 * u.1 : ℤ) : ZMod 144) =
      (u.2 : ZMod 144) * (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod 144) := by
    push_cast
    rw [show (144 : ZMod 144) = 0 from rfl]
    ring
  simp only [h2, map_mul]
  rw [show etaShimura (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 144) *
      (etaShimura (u.2 : ZMod 144) * etaShimura (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod 144)) =
      etaShimura (u.2 : ZMod 144) * etaShimura ((((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod 144) *
        (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 144)) by rw [map_mul]; ring, had, map_one, mul_one]

/-- **The Shimura integrand is `144^{−s}` times the dual integrand of `η`.** -/
theorem shimura_eq_dual (F G : ℍ → ℂ) (s : ℂ) (u : ℍ) :
    pairing 2 F G u * ((u.im : ℂ))⁻¹ * ∑' v, shimuraTerm u etaShimura s v =
      ((144 : ℂ) ^ s)⁻¹ * dualIntegrand F G etaPhi s u := by
  rw [tsum_shimuraTerm_eq_twistSeries, dualIntegrand]
  change _ * (((((144 : ℕ) : ℂ)) ^ s)⁻¹ * wSeries etaPhi (scalePt 144 u) s) = _
  push_cast
  ring

theorem dualIntegrand_etaPhi_invariant {F G : ℍ → ℂ}
    (hF : F ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF)
    (hG : G ∈ functionCharSpace ((2 + 1 : ℕ) : ℤ) psi144) (s : ℂ) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      dualIntegrand F G etaPhi s (γ • z) = dualIntegrand F G etaPhi s z :=
  fun γ hγ z ↦ dualIntegrand_smul hF hG etaPhi_eigen s ⟨γ, hγ⟩ z

/-- The dual integrand of `η` at `u`, written out. -/
theorem dualIntegrand_etaPhi_eq (F G : ℍ → ℂ) (s : ℂ) (u : ℍ) :
    dualIntegrand F G etaPhi s u =
      F u * conj (G u) * ((u.im ^ (2 + 1) : ℝ) : ℂ) * ((u.im : ℂ))⁻¹ *
        wSeries etaPhi (scalePt 144 u) s := rfl

/-- The dual integrand of `η` at `u + k/12`: the weight is unchanged by the shear. -/
theorem dualIntegrand_etaPhi_vadd (F G : ℍ → ℂ) (s : ℂ) (k : ℤ) (u : ℍ) :
    dualIntegrand F G etaPhi s (((k : ℝ) / 12) +ᵥ u) =
      F (((k : ℝ) / 12) +ᵥ u) * conj (G (((k : ℝ) / 12) +ᵥ u)) * ((u.im ^ (2 + 1) : ℝ) : ℂ) *
        ((u.im : ℂ))⁻¹ * wSeries etaPhi (scalePt 144 u) s := by
  rw [dualIntegrand_vadd]
  simp only [etaPhi_shear, pairing, UpperHalfPlane.vadd_im]

/-! ### The phases -/

theorem exp_twelve_ne_one {m : ℕ} (hm : ¬ 12 ∣ m) : cexp (2 * π * I * (m : ℂ) / 12) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hm' : (m : ℂ) = 12 * n := by
    have := hn
    field_simp at this
    linear_combination this
  have : (m : ℤ) = 12 * n := by exact_mod_cast hm'
  omega

/-- **A phase `≠ 1` under a normalising translation kills the integral.** -/
theorem integral_eq_zero_of_phase {F : ℍ → ℂ}
    (hF : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ, F (γ • z) = F z) (k : ℤ) {c : ℂ} (hc : c ≠ 1)
    (h : ∀ z, F (((k : ℝ) / 12) +ᵥ z) = c * F z) :
    ∫ z in domainN 144, F z = 0 := by
  have e := setIntegral_domainN_comp_vadd k hF
  simp_rw [h] at e
  rw [integral_const_mul] at e
  have : (c - 1) * ∫ z in domainN 144, F z = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)

/-! ### `f₂(dz)` as cusp forms of level 144 -/

/-- **`f₂(dz)`** as a cusp form on `Γ₁(144)` (TauCeti's `V_d`), for `12d ∣ 144`. -/
noncomputable def f2s (d : ℕ) [NeZero d] (hd : d * 12 ∣ 144) :
    CuspForm ((Gamma1 144).map (mapGL ℝ)) (3 : ℤ) :=
  CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hd) eta26Form

open DualEtaIds in
theorem f2s_apply (d : ℕ) [NeZero d] (hd : d * 12 ∣ 144) (u : ℍ) :
    f2s d hd u = f2C ((d : ℂ) * u) := by
  rw [f2s, CuspForm.levelRaise_apply, eta26Form_eq_f2C, coe_scaleGL_smul]

theorem f2s_mem (d : ℕ) [NeZero d] (hd : d * 12 ∣ 144) :
    ⇑(f2s d hd) ∈ functionCharSpace ((2 + 1 : ℕ) : ℤ) psi144 :=
  (coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace 3 psi144 (f2s d hd)).mpr
    (CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hd eta26Char eta26Form_mem_cuspFormCharSpace)

open DualEtaIds in
/-- `f₂(d(u + k/12)) = f₂(du)` when `dk = 12`. -/
theorem f2s_vadd (d k : ℕ) [NeZero d] (hd : d * 12 ∣ 144) (hdk : d * k = 12) (u : ℍ) :
    f2s d hd (((k : ℤ) : ℝ) / 12 +ᵥ u) = f2s d hd u := by
  rw [f2s_apply, f2s_apply, UpperHalfPlane.coe_vadd]
  have e : (d : ℂ) * (((((k : ℤ) : ℝ) / 12 : ℝ) : ℂ) + u) = (d : ℂ) * u + ((1 : ℤ) : ℂ) := by
    have : ((d : ℂ) * k) = 12 := by exact_mod_cast hdk
    push_cast
    linear_combination this / 12
  rw [e, f2C_add_int]

/-- **The pieces `∫ g \overline{f₂(dz)}`, `∫ h \overline{f₂(dz)}` vanish** when `dk = 12` and the
phase of `F` under `u ↦ u + k/12` is not 1. -/
theorem integral_f2s_eq_zero {F : CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ)}
    (hF : ⇑F ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF) (d k : ℕ) [NeZero d] (hd : d * 12 ∣ 144)
    (hdk : d * k = 12) {c : ℂ} (hc : c ≠ 1)
    (hph : ∀ u, F (((k : ℤ) : ℝ) / 12 +ᵥ u) = c * F u) (s : ℂ) :
    ∫ u in domainN 144, dualIntegrand F (f2s d hd) etaPhi s u = 0 := by
  refine integral_eq_zero_of_phase (dualIntegrand_etaPhi_invariant hF (f2s_mem d hd) s) k hc
    fun u ↦ ?_
  rw [dualIntegrand_etaPhi_vadd, dualIntegrand_etaPhi_eq, hph, f2s_vadd d k hd hdk]
  ring

/-! ### The supports: only `−144 Q(u)` pairs with `g + h` -/

/-- `F(u) \overline{G(u + k/12)} y³ y^{−1} E_η(144u)`. -/
noncomputable def rShift (F G : ℍ → ℂ) (k : ℕ) (s : ℂ) (u : ℍ) : ℂ :=
  F u * conj (G (((k : ℤ) : ℝ) / 12 +ᵥ u)) * ((u.im ^ (2 + 1) : ℝ) : ℂ) * ((u.im : ℂ))⁻¹ *
    wSeries etaPhi (scalePt 144 u) s

/-- **A shifted piece is a translate**: if `F(u + k/12) = e F(u)`, `e ≠ 0`, then
`rShift F G k` is integrable and `∫ rShift F G k = e^{−1} ∫ F \overline{G} y² E_η`. -/
theorem rShift_integral {Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ'.IsArithmetic]
    {F : CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ)} (hF : ⇑F ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF)
    {G : CuspForm Γ' (3 : ℤ)} (hG : ⇑G ∈ functionCharSpace ((2 + 1 : ℕ) : ℤ) psi144)
    {s : ℂ} (hs : 3 / 2 < s.re) (k : ℕ) {e : ℂ} (he : e ≠ 0)
    (hph : ∀ u, F (((k : ℤ) : ℝ) / 12 +ᵥ u) = e * F u) :
    IntegrableOn (rShift F G k s) (domainN 144) ∧
      ∫ u in domainN 144, rShift F G k s u =
        e⁻¹ * ∫ u in domainN 144, dualIntegrand F G etaPhi s u := by
  have hinv := dualIntegrand_etaPhi_invariant hF hG s
  have hpt : rShift F G k s = fun u ↦ e⁻¹ * dualIntegrand F G etaPhi s (((k : ℤ) : ℝ) / 12 +ᵥ u) := by
    funext u
    rw [dualIntegrand_etaPhi_vadd, hph, rShift]
    field_simp
  rw [hpt]
  refine ⟨(integrableOn_domainN_comp_vadd k hinv
    (integrableOn_dualIntegrand F G norm_etaPhi_le hs)).const_mul _, ?_⟩
  rw [integral_const_mul, setIntegral_domainN_comp_vadd k hinv]

theorem f1G_vadd' (k : ℕ) (u : ℍ) :
    f1G (((k : ℤ) : ℝ) / 12 +ᵥ u) = cexp (2 * π * I * ((k * 1 : ℕ) : ℂ) / 12) * f1G u := by
  rw [Int.cast_natCast]; exact f1G_vadd k u

theorem f1H_vadd' (k : ℕ) (u : ℍ) :
    f1H (((k : ℤ) : ℝ) / 12 +ᵥ u) = cexp (2 * π * I * ((k * 5 : ℕ) : ℂ) / 12) * f1H u := by
  rw [Int.cast_natCast]; exact f1H_vadd k u

theorem exp_three_twelve : cexp (2 * π * I * ((3 * 1 : ℕ) : ℂ) / 12) = I := by
  have e : 2 * π * I * ((3 * 1 : ℕ) : ℂ) / 12 = π / 2 * I := by push_cast; ring
  rw [e, Complex.exp_pi_div_two_mul_I]

theorem exp_fifteen_twelve : cexp (2 * π * I * ((3 * 5 : ℕ) : ℂ) / 12) = I := by
  have e : 2 * π * I * ((3 * 5 : ℕ) : ℂ) / 12 = π / 2 * I + 2 * π * I := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_pi_div_two_mul_I]

open DualEtaIds in
/-- **`F′` pointwise**: the dual integrand of `(g + h, F′)` in terms of `f₂(12u)`, `f₂(4u)`,
`f₂(3(u + 1/12))` and `f₂(u + 1/4)` (`Q(w) = −i f₂(w + 1/4)`). -/
theorem dualIntegrand_fDual (s : ℂ) (u : ℍ) :
    dualIntegrand ghSum fDual etaPhi s u =
      10368 * (dualIntegrand f1G (f2s 12 (by norm_num)) etaPhi s u +
          dualIntegrand f1H (f2s 12 (by norm_num)) etaPhi s u) +
        1152 * (dualIntegrand f1G (f2s 4 (by norm_num)) etaPhi s u +
          dualIntegrand f1H (f2s 4 (by norm_num)) etaPhi s u) +
        1296 * I * (rShift f1G (f2s 3 (by norm_num)) 1 s u + rShift f1H (f2s 3 (by norm_num)) 1 s u) -
        144 * I * (rShift f1G eta26Form 3 s u + rShift f1H eta26Form 3 s u) := by
  simp only [dualIntegrand_etaPhi_eq, rShift, f2s_apply, eta26Form_vadd_eq, ghSum, fDual]
  have h3 : 0 < ((3 : ℂ) * u).im := by
    rw [Complex.mul_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, UpperHalfPlane.coe_im]
    linarith [u.im_pos]
  rw [qEta_eq h3, qEta_eq u.im_pos, UpperHalfPlane.coe_vadd]
  have e1 : (((3 : ℕ) : ℂ) * ((((((1 : ℕ) : ℤ) : ℝ) / 12 : ℝ) : ℂ) + (u : ℂ))) = 3 * u + 1 / 4 := by
    push_cast; ring
  have e2 : (u : ℂ) + ((((((3 : ℕ) : ℤ) : ℝ) / 12 : ℝ)) : ℂ) = u + 1 / 4 := by push_cast; ring
  rw [e1, e2]
  simp only [map_add, map_sub, map_mul, Complex.conj_I, map_ofNat, map_neg, Nat.cast_ofNat]
  ring

theorem exp_ne_one (m : ℕ) (hm : ¬ 12 ∣ m) : cexp (2 * π * I * (m : ℂ) / 12) ≠ 1 :=
  exp_twelve_ne_one hm

/-- **Only `−144 Q(u)` survives**: `∫ (g + h) \overline{F′} y² E_η = −144 ∫ (g + h) f̄₂ y² E_η`.
The pieces `f₂(12u)`, `f₂(4u)`, `f₂(3u + 1/4)` carry the phases `e(1/12)`, `e(5/12)`, `i`,
`e(1/3)`, `e(5/3)` under `u ↦ u + 1/12, 1/4, 1/3` (`integral_f2s_eq_zero`), and
`f₂(u + 1/4)` moves back to `f₂` with `(g + h)(u + 1/4) = i (g + h)(u)` (`rShift_integral`). -/
theorem integral_dualIntegrand_fDual {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ u in domainN 144, dualIntegrand ghSum fDual etaPhi s u =
      -144 * ∫ u in domainN 144, dualIntegrand ghSum eta26Form etaPhi s u := by
  have hG := f1G_mem_functionCharSpace
  have hH := f1H_mem_functionCharSpace
  have iA1 := integrableOn_dualIntegrand f1G (f2s 12 (by norm_num)) norm_etaPhi_le hs
  have iA2 := integrableOn_dualIntegrand f1H (f2s 12 (by norm_num)) norm_etaPhi_le hs
  have iA3 := integrableOn_dualIntegrand f1G (f2s 4 (by norm_num)) norm_etaPhi_le hs
  have iA4 := integrableOn_dualIntegrand f1H (f2s 4 (by norm_num)) norm_etaPhi_le hs
  have zA1 := integral_f2s_eq_zero hG 12 1 (by norm_num) (by norm_num)
    (exp_ne_one (1 * 1) (by norm_num)) (f1G_vadd' 1) s
  have zA2 := integral_f2s_eq_zero hH 12 1 (by norm_num) (by norm_num)
    (exp_ne_one (1 * 5) (by norm_num)) (f1H_vadd' 1) s
  have zA3 := integral_f2s_eq_zero hG 4 3 (by norm_num) (by norm_num)
    (exp_ne_one (3 * 1) (by norm_num)) (f1G_vadd' 3) s
  have zA4 := integral_f2s_eq_zero hH 4 3 (by norm_num) (by norm_num)
    (exp_ne_one (3 * 5) (by norm_num)) (f1H_vadd' 3) s
  have zB1 := integral_f2s_eq_zero hG 3 4 (by norm_num) (by norm_num)
    (exp_ne_one (4 * 1) (by norm_num)) (f1G_vadd' 4) s
  have zB2 := integral_f2s_eq_zero hH 3 4 (by norm_num) (by norm_num)
    (exp_ne_one (4 * 5) (by norm_num)) (f1H_vadd' 4) s
  obtain ⟨iR1, eR1⟩ := rShift_integral hG (f2s_mem 3 (by norm_num)) hs 1 (Complex.exp_ne_zero _)
    (f1G_vadd' 1)
  obtain ⟨iR2, eR2⟩ := rShift_integral hH (f2s_mem 3 (by norm_num)) hs 1 (Complex.exp_ne_zero _)
    (f1H_vadd' 1)
  obtain ⟨iR3, eR3⟩ := rShift_integral hG eta26Form_mem_functionCharSpace hs 3 I_ne_zero
    (fun u ↦ by rw [f1G_vadd', exp_three_twelve])
  obtain ⟨iR4, eR4⟩ := rShift_integral hH eta26Form_mem_functionCharSpace hs 3 I_ne_zero
    (fun u ↦ by rw [f1H_vadd', exp_fifteen_twelve])
  rw [integral_congr_ae (Filter.Eventually.of_forall (dualIntegrand_fDual s))]
  set A1 := dualIntegrand f1G (f2s 12 (by norm_num)) etaPhi s
  set A2 := dualIntegrand f1H (f2s 12 (by norm_num)) etaPhi s
  set A3 := dualIntegrand f1G (f2s 4 (by norm_num)) etaPhi s
  set A4 := dualIntegrand f1H (f2s 4 (by norm_num)) etaPhi s
  set R1 := rShift f1G (f2s 3 (by norm_num)) 1 s
  set R2 := rShift f1H (f2s 3 (by norm_num)) 1 s
  set R3 := rShift f1G eta26Form 3 s
  set R4 := rShift f1H eta26Form 3 s
  have j1 : IntegrableOn (fun u ↦ 10368 * (A1 u + A2 u)) (domainN 144) := (iA1.add iA2).const_mul _
  have j2 : IntegrableOn (fun u ↦ 1152 * (A3 u + A4 u)) (domainN 144) := (iA3.add iA4).const_mul _
  have j3 : IntegrableOn (fun u ↦ 1296 * I * (R1 u + R2 u)) (domainN 144) :=
    (iR1.add iR2).const_mul _
  have j4 : IntegrableOn (fun u ↦ 144 * I * (R3 u + R4 u)) (domainN 144) :=
    (iR3.add iR4).const_mul _
  have j12 : IntegrableOn (fun u ↦ 10368 * (A1 u + A2 u) + 1152 * (A3 u + A4 u)) (domainN 144) :=
    j1.add j2
  have j123 : IntegrableOn (fun u ↦ 10368 * (A1 u + A2 u) + 1152 * (A3 u + A4 u) +
      1296 * I * (R1 u + R2 u)) (domainN 144) := j12.add j3
  rw [integral_sub j123 j4, integral_add j12 j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add iA1 iA2, integral_add iA3 iA4, integral_add iR1 iR2, integral_add iR3 iR4,
    zA1, zA2, zA3, zA4, eR1, eR2, zB1, zB2, eR3, eR4]
  have hsum : (fun u ↦ dualIntegrand ghSum eta26Form etaPhi s u) =
      fun u ↦ dualIntegrand f1G eta26Form etaPhi s u + dualIntegrand f1H eta26Form etaPhi s u := by
    funext u
    simp only [dualIntegrand_etaPhi_eq, ghSum]
    ring
  rw [hsum, integral_add (integrableOn_dualIntegrand f1G eta26Form norm_etaPhi_le hs)
    (integrableOn_dualIntegrand f1H eta26Form norm_etaPhi_le hs)]
  field_simp
  ring

/-- **The same for the Shimura integrand.** -/
theorem integral_fDual_shimura {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ u in domainN 144, pairing 2 ghSum fDual u * ((u.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm u etaShimura s v =
      -144 * ∫ u in domainN 144, pairing 2 ghSum eta26Form u * ((u.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm u etaShimura s v := by
  simp_rw [shimura_eq_dual]
  rw [integral_const_mul, integral_const_mul, integral_dualIntegrand_fDual hs]
  ring

/-! ### The orbit of `0`: the unfolding -/

theorem ghSum_eq : ghSum = ⇑(f1G + f1H) := by
  funext u
  simp [ghSum]

theorem gh_mem : ⇑(f1G + f1H) ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF := by
  rw [FunLike.coe_add]
  exact Submodule.add_mem _ f1G_mem_functionCharSpace f1H_mem_functionCharSpace

/-- **Shimura's unfolding for `(g + h, f₂)`** at level 144 with character `η`, `Re s > 5/2`. -/
theorem integral_shimura_gh_f2 {s : ℂ} (hs : 5 / 2 < s.re) :
    ∫ z in domainN 144, pairing 2 ghSum eta26Form z * ((z.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm z etaShimura s v =
      2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 (f1G + f1H)).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1)) := by
  have e : s + ((2 : ℕ) : ℂ) - 1 = s + 1 := by push_cast; ring
  have h := integral_shimura_eq (N := 144) (k := 2) gh_mem
    eta26Form_mem_functionCharSpace
    (isQSeries_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) (f1G + f1H))
    (isQSeries_cuspForm (one_mem_strictPeriods (width_Gamma1 12)) eta26Form)
    (qExpansion_coeff_zero_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) (f1G + f1H))
    etaShimura etaShimura_unit (by linarith)
    (lintegral_shimuraG_ne_top_of_width (k := 2) (width_Gamma1 144) (width_Gamma1 12)
      (f1G + f1H) eta26Form hs)
    (summable_shimura_coeff (k := 2) (width_Gamma1 144) (width_Gamma1 12) (f1G + f1H)
      eta26Form hs)
  rw [e] at h
  rw [ghSum_eq]
  exact h

/-- **The orbit of `0`** (piece (e)): for `Re s > 5/2`,
`(1 + 3^{1−2s}) J₀ = −82944 · 12^{1−2s}(1 + 3^{2−2s}) · 2 L(2s − 1, η) Σ cₙ b̄ₙ (4πn)^{−s−1} Γ(s + 1)`,
with `cₙ` the coefficients of `g + h` and `bₙ` those of `f₂`. -/
theorem integral_orbit0 {s : ℂ} (hs : 5 / 2 < s.re) :
    (1 + scl 3 s) * ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s z =
      -82944 * scl 12 s * (1 + 3 * scl 3 s) *
        (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
          ∑' n : ℕ, (qExpansion 1 (f1G + f1H)).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
            ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1))) := by
  rw [integral_orbit0_eq (by linarith), integral_fDual_shimura (by linarith),
    integral_shimura_gh_f2 hs]
  ring

/-! ### The orbit of `1/36`: the weight at `σu` -/

theorem inZ3_sub_three_iff (x y : ℤ) : InZ3 x (y - 3 * x) ↔ InZ3 x y := by
  have h := inZ3_iff_of_det (x := x) (y := y) (P := 1) (Q := 0) (R := -3) (T := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℤ) * x + 0 * y = x by ring, show (-3 : ℤ) * x + 1 * y = y - 3 * x by ring] at h
  exact h

theorem inZ3_of_not_three_dvd (x : ℤ) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) : InZ3 x y :=
  ⟨x, y, hy, by ring⟩

theorem inZ3_iff_of_not_three_dvd {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) (y : ℤ) :
    InZ3 x y ↔ ¬ (3 : ℤ) ∣ y := by
  refine ⟨fun ⟨m, n, hn, h⟩ h3 ↦ ?_, inZ3_of_not_three_dvd x⟩
  have : (3 : ℤ) ∣ x * n := h ▸ dvd_mul_of_dvd_left h3 m
  rcases Int.prime_three.dvd_or_dvd this with h' | h'
  · exact hx h'
  · exact hn h'

/-- **The weight of the orbit of `1/36` read at `σu`**: `ψ₁(c, d) = φ₁(c − 36d, 144d)`. -/
noncomputable def psi1 (v : ℤ × ℤ) : ℂ := phi1 (v.1 - 36 * v.2, 144 * v.2)

theorem norm_psi1_le (v : ℤ × ℤ) : ‖psi1 v‖ ≤ dualBound := norm_phi1_le _

theorem chiFour_sub_of_four_dvd {e : ℤ} (he : (4 : ℤ) ∣ e) (d : ℤ) :
    chiFour ((e - 3 * d : ℤ) : ZMod 4) = chiFour (d : ZMod 4) := by
  rw [chiFour_intCast_eq, chiFour_intCast_eq]
  have h2 : ((e - 3 * d) % 2 = 0) ↔ d % 2 = 0 := by omega
  have h4 : ((e - 3 * d) % 4 = 1) ↔ d % 4 = 1 := by omega
  simp only [h2, h4]

open Classical in
/-- **`ψ₁` in closed form**: `−6912 i χ₋₄(d)` on `48 ∣ c`, `(c/12)/d ∉ ℤ₍₃₎`, `0` elsewhere. -/
theorem psi1_eq (c d : ℤ) :
    psi1 (c, d) = if (48 : ℤ) ∣ c ∧ ¬ InZ3 d (c / 12) then -6912 * I * chiFour (d : ZMod 4)
      else 0 := by
  have h144 : (144 * d) / 144 = d := Int.mul_ediv_cancel_left _ (by norm_num)
  have hz : ((144 * d : ℤ) : ZMod 144) = 0 := by
    push_cast; rw [show (144 : ZMod 144) = 0 from rfl, zero_mul]
  simp only [psi1, phi1, Z1, h144]
  rw [dualPhi_eq]
  simp only [hz, ↓reduceIte]
  by_cases h12 : (12 : ℤ) ∣ c
  · obtain ⟨e, rfl⟩ := h12
    have he : (12 * e - 36 * d) / 12 = e - 3 * d := by
      rw [show 12 * e - 36 * d = 12 * (e - 3 * d) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    have he' : (12 * e) / 12 = e := Int.mul_ediv_cancel_left _ (by norm_num)
    rw [he, he', show 12 * e - 36 * d = 12 * (e - 3 * d) by ring, gaussEta_twelve_int,
      inZ3_sub_three_iff]
    have hiff : ((4 : ℤ) ∣ e - 3 * d + 3 * d ∧ ¬ InZ3 d e) ↔ ((48 : ℤ) ∣ 12 * e ∧ ¬ InZ3 d e) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    by_cases hC : (48 : ℤ) ∣ 12 * e ∧ ¬ InZ3 d e
    · have hC' := hiff.mpr hC
      have h3e : (3 : ℤ) ∣ e := by
        by_contra h3
        exact hC.2 (inZ3_of_not_three_dvd d h3)
      have h3 : (3 : ℤ) ∣ e - 3 * d := dvd_sub h3e (dvd_mul_right 3 d)
      have h4 : (4 : ℤ) ∣ e := by omega
      simp only [hC.1, hC.2, hC'.1, not_false_eq_true, and_self, ↓reduceIte, h3,
        chiFour_sub_of_four_dvd h4]
      ring
    · have hC' := mt hiff.mp hC
      simp only [hC, hC', ↓reduceIte]
  · have h48 : ¬ ((48 : ℤ) ∣ c ∧ ¬ InZ3 d (c / 12)) := fun h ↦ h12 (by omega)
    have hG : gaussEta ((c - 36 * d : ℤ) : ZMod 144) = 0 := by
      rw [gaussEta_intCast]
      have : ¬ (12 : ℤ) ∣ c - 36 * d := fun h ↦ h12 (by omega)
      simp [this]
    simp only [h48, hG, mul_zero, ite_self, ↓reduceIte]

open Classical in
theorem psi1_A (c d : ℤ) :
    (if (3 : ℤ) ∣ d then 0 else psi1 (c, d)) =
      -6912 * I * (if (144 : ℤ) ∣ c then etaShimura (d : ZMod 144) else 0) := by
  rw [psi1_eq, etaShimura_intCast]
  by_cases h3 : (3 : ℤ) ∣ d
  · simp [h3]
  have hiff : ((48 : ℤ) ∣ c ∧ ¬ InZ3 d (c / 12)) ↔ (144 : ℤ) ∣ c := by
    rw [inZ3_iff_of_not_three_dvd h3, not_not]
    omega
  simp only [h3, ↓reduceIte, hiff]
  split_ifs <;> ring

theorem psi1_three_mul (c d : ℤ) :
    psi1 (3 * c, 3 * d) = -psi1 (c, d) + 0 * (if (3 : ℤ) ∣ d then 0 else psi1 (c, d)) := by
  rw [zero_mul, add_zero, psi1_eq, psi1_eq]
  have hchi : chiFour ((3 * d : ℤ) : ZMod 4) = -chiFour (d : ZMod 4) := by
    rw [Int.cast_mul, map_mul, show ((3 : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) from rfl,
      chiFour_intCast_eq]
    norm_num
  by_cases h48 : (48 : ℤ) ∣ c
  · obtain ⟨m, rfl⟩ := h48
    have e1 : 3 * (48 * m) / 12 = 3 * (4 * m) := by
      rw [show 3 * (48 * m) = 12 * (3 * (4 * m)) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    have e2 : 48 * m / 12 = 4 * m := by
      rw [show 48 * m = 12 * (4 * m) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hd : (48 : ℤ) ∣ 3 * (48 * m) := ⟨3 * m, by ring⟩
    have hd' : (48 : ℤ) ∣ 48 * m := ⟨m, rfl⟩
    rw [e1, e2, inZ3_mul_iff (by norm_num)]
    simp only [hchi]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  · have hL : ¬ ((48 : ℤ) ∣ 3 * c ∧ ¬ InZ3 (3 * d) (3 * c / 12)) := by
      rintro ⟨h1, h2⟩
      apply h2
      refine inZ3_of_not_three_dvd _ ?_
      omega
    have hR : ¬ ((48 : ℤ) ∣ c ∧ ¬ InZ3 d (c / 12)) := fun h ↦ h48 h.1
    simp only [hL, hR, ↓reduceIte, neg_zero]

theorem three_dvd_of_psi1 {c d : ℤ} (_h3 : (3 : ℤ) ∣ d) (h : psi1 (c, d) ≠ 0) : (3 : ℤ) ∣ c := by
  rw [psi1_eq] at h
  by_cases hC : (48 : ℤ) ∣ c ∧ ¬ InZ3 d (c / 12)
  · have h3' : (3 : ℤ) ∣ c / 12 := by
      by_contra h'
      exact hC.2 (inZ3_of_not_three_dvd d h')
    omega
  · simp [hC] at h

/-! ### The orbit of `1/36`: the series at `144σu` -/

open DualEtaIds in
theorem coe_scalePt_sigma (u : ℍ) :
    ((scalePt 144 (sigma36 • u) : ℍ) : ℂ) = 144 * u / (36 * u + 1) := by
  change ((144 : ℕ) : ℂ) * ((sigma36 • u : ℍ) : ℂ) = _
  rw [coe_sigma36_smul]
  push_cast
  ring

open DualEtaIds in
theorem lin_sigma (u : ℍ) (c d : ℤ) :
    (c : ℂ) * ((scalePt 144 (sigma36 • u) : ℍ) : ℂ) + d =
      (((144 * c + 36 * d : ℤ) : ℂ) * u + d) / (36 * u + 1) := by
  have hB : (36 * (u : ℂ) + 1) ≠ 0 := thirtysix_mul_add_one_ne_zero u.im_pos
  rw [coe_scalePt_sigma, eq_div_iff hB, add_mul, mul_assoc, div_mul_cancel₀ _ hB]
  push_cast
  ring

theorem pf_sigma (u : ℍ) (c d : ℤ) :
    pf (scalePt 144 (DualEtaIds.sigma36 • u)) c d =
      pf u ((144 * c + 36 * d : ℤ) : ℝ) (d : ℝ) / conj (36 * (u : ℂ) + 1) := by
  rw [pf_eq_conj, pf_eq_conj, lin_sigma, map_div₀]

theorem im_scalePt_sigma (u : ℍ) :
    (scalePt 144 (DualEtaIds.sigma36 • u)).im = 144 * u.im / Complex.normSq (36 * (u : ℂ) + 1) := by
  change ((scalePt 144 (DualEtaIds.sigma36 • u) : ℍ) : ℂ).im = _
  have hB : (36 * (u : ℂ) + 1) ≠ 0 := DualEtaIds.thirtysix_mul_add_one_ne_zero u.im_pos
  rw [coe_scalePt_sigma, Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.one_re, Complex.one_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.one_re, Complex.one_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  have hn : 0 < (36 * u.re + 1) * (36 * u.re + 1) + 36 * u.im * (36 * u.im) := by
    nlinarith [u.im_pos]
  field_simp
  ring

theorem qf_sigma (u : ℍ) (c d : ℤ) :
    qf u ((144 * c + 36 * d : ℤ) : ℝ) (d : ℝ) =
      144 * qf (scalePt 144 (DualEtaIds.sigma36 • u)) c d := by
  have hB : (36 * (u : ℂ) + 1) ≠ 0 := DualEtaIds.thirtysix_mul_add_one_ne_zero u.im_pos
  have hn : 0 < Complex.normSq (36 * (u : ℂ) + 1) := Complex.normSq_pos.mpr hB
  have h1 := qf_eq_normSq u (144 * c + 36 * d) d
  have h2 := qf_eq_normSq (scalePt 144 (DualEtaIds.sigma36 • u)) c d
  push_cast at h1 h2 ⊢
  rw [h1, h2, lin_sigma, Complex.normSq_div, im_scalePt_sigma]
  push_cast
  have hy := u.im_pos
  field_simp

/-- The map `(c, d) ↦ (144c + 36d, d)`. -/
def jMap (p : ℤ × ℤ) : ℤ × ℤ := (144 * p.1 + 36 * p.2, p.2)

theorem jMap_injective : Function.Injective jMap := by
  intro p q h
  simp only [jMap, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

open Classical in
/-- **`φ₁` carried to the pairs at `u`**: `Ψ₁(144c + 36d, d) = φ₁(c, d)`. -/
noncomputable def Psi1 (p : ℤ × ℤ) : ℂ :=
  if (144 : ℤ) ∣ p.1 - 36 * p.2 then phi1 ((p.1 - 36 * p.2) / 144, p.2) else 0

theorem Psi1_jMap (p : ℤ × ℤ) : Psi1 (jMap p) = phi1 p := by
  have h : 144 * p.1 + 36 * p.2 - 36 * p.2 = 144 * p.1 := by ring
  simp only [Psi1, jMap, h, dvd_mul_right, ↓reduceIte,
    Int.mul_ediv_cancel_left _ (by norm_num : (144 : ℤ) ≠ 0)]

/-- **The series of the orbit of `1/36` at `144σu`**:
`E_{φ₁}(144σu, s) = \overline{(36u + 1)}^{−1} 144^s Σ Ψ₁(c, d)(cū + d) Q_u(c, d)^{−s}`. -/
theorem wSeries_phi1_sigma (s : ℂ) (u : ℍ) :
    wSeries phi1 (scalePt 144 (DualEtaIds.sigma36 • u)) s =
      (conj (36 * (u : ℂ) + 1))⁻¹ * (144 : ℂ) ^ s * ∑' p, Psi1 p * tT u s p := by
  have hsupp : Function.support (fun p ↦ Psi1 p * tT u s p) ⊆ Set.range jMap := by
    intro p hp
    have h := left_ne_zero_of_mul hp
    simp only [Psi1] at h
    split_ifs at h with h144
    · obtain ⟨c, hc⟩ := h144
      exact ⟨(c, p.2), Prod.ext (by simp only [jMap]; omega) rfl⟩
    · exact absurd rfl h
  have hB : conj (36 * (u : ℂ) + 1) ≠ 0 :=
    (map_ne_zero _).mpr (DualEtaIds.thirtysix_mul_add_one_ne_zero u.im_pos)
  have h144 : (144 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  rw [wSeries, ← jMap_injective.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [Psi1_jMap, tT]
  simp only [jMap]
  rw [qf_sigma, pf_sigma, Complex.ofReal_mul, Complex.ofReal_mul_cpow (by norm_num)]
  push_cast
  field_simp

theorem Psi1_scale (w : ℤ × ℤ) : Psi1 ((144 : ℤ) * w.1, (144 : ℤ) * w.2) = psi1 w := by
  have h : 144 * w.1 - 36 * (144 * w.2) = 144 * (w.1 - 36 * w.2) := by ring
  simp only [Psi1, h, dvd_mul_right, ↓reduceIte,
    Int.mul_ediv_cancel_left _ (by norm_num : (144 : ℤ) ≠ 0), psi1]

theorem Psi1_support {p : ℤ × ℤ} (h : Psi1 p ≠ 0) : ∃ w : ℤ × ℤ, p = scaleVec 144 w := by
  simp only [Psi1] at h
  split_ifs at h with h144
  · have h' : dualPhi ((p.1 - 36 * p.2) / 144, p.2) ≠ 0 := by
      intro h0; apply h; simp only [phi1, h0, ite_self]
    obtain ⟨c₁, D, -, hcd⟩ := dualPhi_support h'
    have h2 : p.2 = 144 * D := by have := congrArg Prod.snd hcd; simpa using this
    have h1 : (p.1 - 36 * p.2) / 144 = 12 * c₁ := by have := congrArg Prod.fst hcd; simpa using this
    obtain ⟨k, hk⟩ := h144
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)] at h1
    exact ⟨(k + 36 * D, D), Prod.ext (by simp only [scaleVec]; omega) (by simp only [scaleVec]; omega)⟩
  · exact absurd rfl h

/-- **The series of the orbit of `1/36` at `u`**:
`(1 + 3^{1−2s}) Σ Ψ₁ T = −6912 i · 144^{1−2s} Σ_{144 ∣ c} η(d)(cū + d) Q^{−s}`. -/
theorem tsum_Psi1_eq {s : ℂ} (hs : 3 / 2 < s.re) (u : ℍ) :
    (1 + scl 3 s) * ∑' p, Psi1 p * tT u s p =
      scl 144 s * (-6912 * I) * ∑' v, shimuraTerm u etaShimura s v := by
  have hsupp : Function.support (fun p ↦ Psi1 p * tT u s p) ⊆ Set.range (scaleVec 144) := by
    intro p hp
    obtain ⟨w, hw⟩ := Psi1_support (left_ne_zero_of_mul hp)
    exact ⟨w, hw.symm⟩
  have hre := (scaleVec_injective (by norm_num : (144 : ℤ) ≠ 0)).tsum_eq hsupp
  have h144 : ∑' p, Psi1 p * tT u s p = scl 144 s * ∑' w, psi1 w * tT u s w := by
    rw [← hre, ← tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    have e := tT_scale 144 u s w
    simp only [Nat.cast_ofNat] at e
    simp only [scaleVec, e, Psi1_scale]
    ring
  have hrec := tsum_recursion_three norm_psi1_le 0
    (fun c d h3 h ↦ three_dvd_of_psi1 h3 h) psi1_three_mul hs u
  have hA : ∑' v, (if (3 : ℤ) ∣ v.2 then 0 else psi1 v) * tT u s v =
      -6912 * I * ∑' v, shimuraTerm u etaShimura s v := by
    rw [tsum_shimuraTerm_prod, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    obtain ⟨c, d⟩ := v
    rw [psi1_A]
    ring
  rw [h144, show (1 + scl 3 s) * (scl 144 s * ∑' w, psi1 w * tT u s w) =
    scl 144 s * ((1 + scl 3 s) * ∑' w, psi1 w * tT u s w) by ring, hrec, hA]
  ring

/-! ### The orbit of `1/36`: the unfolding -/

open DualEtaIds in
/-- `F″ = f₂ + 8i f₂(4u)`, with `A₁f₂(σu) = 2(36u + 1)³ F″(u)` (`shiftAvg_three_four_sigma`). -/
noncomputable def fDual1 (u : ℍ) : ℂ := f2C u + 8 * I * f2C (4 * u)

theorem denom_sigma36 (u : ℍ) : denom DualEtaIds.sigma36 u = 36 * (u : ℂ) + 1 := by
  rw [ModularGroup.denom_apply]
  simp [DualEtaIds.sigma36]

/-- **The orbit-`1/36` integrand at `σu`**: the powers of `36u + 1` cancel,
`D₁(σu) = −2i · 144^s · g(u) \overline{F″(u)} y² Σ Ψ₁ T`. -/
theorem dualIntegrand_orbit1_sigma (s : ℂ) (u : ℍ) :
    dualIntegrand f1G (shiftAvg 3 4 eta26Form) phi1 s (DualEtaIds.sigma36 • u) =
      -2 * I * (144 : ℂ) ^ s *
        (pairing 2 f1G fDual1 u * ((u.im : ℂ))⁻¹ * ∑' p, Psi1 p * tT u s p) := by
  have hB : (36 * (u : ℂ) + 1) ≠ 0 := DualEtaIds.thirtysix_mul_add_one_ne_zero u.im_pos
  have hcB : conj (36 * (u : ℂ) + 1) ≠ 0 := (map_ne_zero _).mpr hB
  have hn : ((Complex.normSq (36 * (u : ℂ) + 1) : ℝ) : ℂ) =
      (36 * (u : ℂ) + 1) * conj (36 * (u : ℂ) + 1) := (Complex.mul_conj _).symm
  have hy : (u.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.im_pos.ne'
  unfold dualIntegrand pairing
  rw [wSeries_phi1_sigma, DualEtaIds.f1G_sigma, DualEtaIds.shiftAvg_three_four_sigma,
    ModularGroup.im_smul_eq_div_normSq, denom_sigma36]
  simp only [map_mul, map_pow, map_add, Complex.conj_I, map_ofNat, map_one, fDual1]
  push_cast
  rw [hn]
  field_simp
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

/-- **The orbit-`1/36` integral after `σ`**: for `Re s > 3/2`,
`(1 + 3^{1−2s}) J₁ = −13824 · 144^s · 144^{1−2s} ∫_{D₁₄₄} g \overline{F″} y³ · y^{−1} E(u, s)`. -/
theorem integral_orbit1_eq {s : ℂ} (hs : 3 / 2 < s.re) :
    (1 + scl 3 s) * ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 3 4 eta26Form) phi1 s z =
      -13824 * (144 : ℂ) ^ s * scl 144 s *
        ∫ u in domainN 144, pairing 2 f1G fDual1 u * ((u.im : ℂ))⁻¹ *
          ∑' v, shimuraTerm u etaShimura s v := by
  rw [← setIntegral_domainN_comp_Gamma0_12 DualEtaIds.sigma36_mem_Gamma0
      (dualIntegrand_shiftAvg_invariant phi1_shear_eigen 3 4 s),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only
  rw [dualIntegrand_orbit1_sigma]
  have h := tsum_Psi1_eq hs u
  linear_combination (-2 * I * (144 : ℂ) ^ s * (pairing 2 f1G fDual1 u * ((u.im : ℂ))⁻¹)) * h +
    13824 * (144 : ℂ) ^ s * scl 144 s * (pairing 2 f1G fDual1 u * ((u.im : ℂ))⁻¹) *
      (∑' v, shimuraTerm u etaShimura s v) * I_sq

/-- **Only `f₂` survives in `F″`**: the piece `8i f₂(4u)` carries the phase `i` under
`u ↦ u + 1/4`. -/
theorem integral_fDual1_shimura {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ u in domainN 144, pairing 2 f1G fDual1 u * ((u.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm u etaShimura s v =
      ∫ u in domainN 144, pairing 2 f1G eta26Form u * ((u.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm u etaShimura s v := by
  have hpt : ∀ u, dualIntegrand f1G fDual1 etaPhi s u =
      dualIntegrand f1G eta26Form etaPhi s u +
        (-8 * I) * dualIntegrand f1G (f2s 4 (by norm_num)) etaPhi s u := by
    intro u
    simp only [dualIntegrand_etaPhi_eq, fDual1, f2s_apply, DualEtaIds.eta26Form_eq_f2C, map_add,
      map_mul, Complex.conj_I, map_ofNat, Nat.cast_ofNat]
    ring
  have i1 := integrableOn_dualIntegrand f1G eta26Form norm_etaPhi_le hs
  have i2 := integrableOn_dualIntegrand f1G (f2s 4 (by norm_num)) norm_etaPhi_le hs
  have i2' : IntegrableOn (fun u ↦ (-8 * I) * dualIntegrand f1G (f2s 4 (by norm_num)) etaPhi s u)
      (domainN 144) := i2.const_mul _
  have z := integral_f2s_eq_zero f1G_mem_functionCharSpace 4 3 (by norm_num) (by norm_num)
      (exp_ne_one (3 * 1) (by norm_num)) (f1G_vadd' 3) s
  have hD : ∫ u in domainN 144, dualIntegrand f1G fDual1 etaPhi s u =
      ∫ u in domainN 144, dualIntegrand f1G eta26Form etaPhi s u := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i1 i2',
      integral_const_mul, z, mul_zero, add_zero]
  simp_rw [shimura_eq_dual]
  rw [integral_const_mul, integral_const_mul, hD]

/-- **Shimura's unfolding for `(g, f₂)`** at level 144 with character `η`, `Re s > 5/2`. -/
theorem integral_shimura_g_f2 {s : ℂ} (hs : 5 / 2 < s.re) :
    ∫ z in domainN 144, pairing 2 f1G eta26Form z * ((z.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm z etaShimura s v =
      2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 f1G).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1)) := by
  have e : s + ((2 : ℕ) : ℂ) - 1 = s + 1 := by push_cast; ring
  have h := integral_shimura_eq (N := 144) (k := 2) f1G_mem_functionCharSpace
    eta26Form_mem_functionCharSpace
    (isQSeries_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) f1G)
    (isQSeries_cuspForm (one_mem_strictPeriods (width_Gamma1 12)) eta26Form)
    (qExpansion_coeff_zero_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) f1G)
    etaShimura etaShimura_unit (by linarith)
    (lintegral_shimuraG_ne_top_of_width (k := 2) (width_Gamma1 144) (width_Gamma1 12)
      f1G eta26Form hs)
    (summable_shimura_coeff (k := 2) (width_Gamma1 144) (width_Gamma1 12) f1G eta26Form hs)
  rw [e] at h
  exact h

/-- **The orbit of `1/36`** (piece (e)): for `Re s > 5/2`,
`(1 + 3^{1−2s}) J₁ = −13824 · 144^s · 144^{1−2s} · 2 L(2s − 1, η) Σ aₙ(g) b̄ₙ (4πn)^{−s−1} Γ(s + 1)`. -/
theorem integral_orbit1 {s : ℂ} (hs : 5 / 2 < s.re) :
    (1 + scl 3 s) * ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 3 4 eta26Form) phi1 s z =
      -13824 * (144 : ℂ) ^ s * scl 144 s *
        (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
          ∑' n : ℕ, (qExpansion 1 f1G).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
            ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1))) := by
  rw [integral_orbit1_eq (by linarith), integral_fDual1_shimura (by linarith),
    integral_shimura_g_f2 hs]

/-! ### The dual integral -/

/-- **The dual integral unfolded** (pieces (b)–(e)): for `Re s > 5/2`,
`(1 + 3^{1−2s}) ∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s)` is the orbit-`0` term with `g + h` plus the
orbit-`1/36` term with `g`, each `2 L(2s − 1, η)` times a Rankin–Selberg sum against `f₂`. -/
theorem integral_dual_unfolded {s : ℂ} (hs : 5 / 2 < s.re) :
    (1 + scl 3 s) * ∫ z in domainN 144, dualIntegrand f1Form eta26Form dualPhi s z =
      -82944 * scl 12 s * (1 + 3 * scl 3 s) *
          (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
            ∑' n : ℕ, (qExpansion 1 (f1G + f1H)).coeff n *
              conj ((qExpansion 1 eta26Form).coeff n) *
                ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1))) +
        -13824 * (144 : ℂ) ^ s * scl 144 s *
          (2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
            ∑' n : ℕ, (qExpansion 1 f1G).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
              ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1))) := by
  rw [integral_dual_f1_orbits (by linarith), mul_add, integral_orbit0 hs, integral_orbit1 hs]

end TauTrack.PsiRankinSelberg.DualUnfold
