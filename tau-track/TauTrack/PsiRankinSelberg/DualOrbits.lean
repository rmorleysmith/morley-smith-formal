module

public import TauTrack.PsiRankinSelberg.DualDropH

/-!
# The dual series by cusp orbit

S69 stage 5(c), Lean piece (c) (`docs/S69-RANKIN-SELBERG-P.md`). After piece (b) the dual
integral is `∫_{D₁₄₄} g f̄₂ y² E'(144z, s)`, where `E'` is the series of the dual weight
`φ_η'(c, d) = 144 [144 ∣ d] G(c)` (`DualDropH.dualPhi`). In the coordinates of `z` its pairs are
`(12c₁, D)` with `c₁` odd (`dualPhi_support`), and they fall into two classes, the cusps of
`Γ₀(144)` in the `T^{1/12}`-orbits of `0` and of `1/36`:

* `v₃(c₁) ≤ v₃(D)`: twelve translates `D ↦ D − kc₁` (`k < 12`) of the base set
  `Z0 c₁ D : 4 ∣ D ∧ D/(3c₁) ∈ ℤ₍₃₎`, i.e. `12 · 3^{v₃(c₁)} ∣ D`;
* `v₃(c₁) > v₃(D)`: four translates `D ↦ D − 3jc₁` (`j < 4`) of the base set
  `Z1 c₁ D : 4 ∣ c₁ + 3D ∧ D/c₁ ∉ ℤ₍₃₎`.

Every pair lies in exactly one translate (`card_Z0_add_card_Z1`: the residue of the shift is
forced mod 4 by `c₁` odd, and mod 3 by `v₃`), so `φ_η' = Σ_k φ₀(shear k) + Σ_j φ₁(shear 3j)`
(`dualPhi_eq_orbits`). Each base set is stable under `Γ₀(144)` (`Z0_iff`, `Z1_iff`: the condition
`x/y ∈ ℤ₍₃₎` is carried by any integral matrix with `3 ∣ r`, `3 ∤ t`, `inZ3_map`), so each
piece is again an eigen-weight (`phi0_shear_eigen`, `phi1_shear_eigen`).

**The result** (`integral_dual_g_orbits`, with piece (b) `integral_dual_f1_orbits`): moving each
translate back by `z ↦ z − k/12` (a normaliser of `Γ₀(144)`) and using `g(z − k/12) = e(−k/12)g(z)`,

  `∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s) = ∫_{D₁₄₄} g \overline{A₀f₂} y² E_{φ₀}(144z, s)
    + ∫_{D₁₄₄} g \overline{A₁f₂} y² E_{φ₁}(144z, s)`

for `Re s > 3/2`, with `A₀f₂ = Σ_{k<12} e(k/12) f₂(z − k/12)` (twelve times the part of `f₂` on
`n ≡ 1 (12)`) and `A₁f₂ = Σ_{j<4} e(j/4) f₂(z − j/4)` (four times the part on `n ≡ 1 (4)`)
(`shiftAvg`). The series is linear in bounded weights (`wSeries_add`, `wSeries_finsetSum`).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.PsiRankinSelberg.DualOrbits

open TauTrack TauTrack.PsiRankinSelberg TwistTheta TwistFE ShimuraLink ShimuraUnfold PairingWeight
  ShimuraInputs ShimuraContinuation DualWeight DualSeries NormalizerSubst F1Form F1Shifts
  Eta26Form DualDropH ShimuraKernel

/-! ### `x / y ∈ ℤ₍₃₎` -/

/-- **`x / y ∈ ℤ₍₃₎`**: `x/y = m/n` with `3 ∤ n`. For `y = 3^a y'`, `3 ∤ y'`, this is
`3^a ∣ x` (`inZ3_pow_mul_iff`). -/
def InZ3 (x y : ℤ) : Prop := ∃ m n : ℤ, ¬ (3 : ℤ) ∣ n ∧ x * n = y * m

theorem not_three_dvd_add {r t m n : ℤ} (hr : (3 : ℤ) ∣ r) (ht : ¬ (3 : ℤ) ∣ t)
    (hn : ¬ (3 : ℤ) ∣ n) : ¬ (3 : ℤ) ∣ r * m + t * n := by
  intro h
  have h' : (3 : ℤ) ∣ t * n := by
    have := dvd_sub h (dvd_mul_of_dvd_left hr m)
    simpa using this
  rcases Int.prime_three.dvd_or_dvd h' with h1 | h1
  · exact ht h1
  · exact hn h1

/-- **An integral matrix with `3 ∣ r`, `3 ∤ t` carries `ℤ₍₃₎`-ratios.** -/
theorem inZ3_map {x y : ℤ} (p q r t : ℤ) (hr : (3 : ℤ) ∣ r) (ht : ¬ (3 : ℤ) ∣ t)
    (h : InZ3 x y) : InZ3 (p * x + q * y) (r * x + t * y) := by
  obtain ⟨m, n, hn, hxy⟩ := h
  exact ⟨p * m + q * n, r * m + t * n, not_three_dvd_add hr ht hn,
    by linear_combination (p * t - q * r) * hxy⟩

theorem inZ3_iff_of_det {x y P Q R T : ℤ} (hdet : P * T - Q * R = 1) (hR : (3 : ℤ) ∣ R)
    (hP : ¬ (3 : ℤ) ∣ P) (hT : ¬ (3 : ℤ) ∣ T) :
    InZ3 (P * x + Q * y) (R * x + T * y) ↔ InZ3 x y := by
  refine ⟨fun h ↦ ?_, inZ3_map P Q R T hR hT⟩
  have h' := inZ3_map T (-Q) (-R) P (dvd_neg.mpr hR) hP h
  have e1 : T * (P * x + Q * y) + -Q * (R * x + T * y) = x := by linear_combination x * hdet
  have e2 : -R * (P * x + Q * y) + P * (R * x + T * y) = y := by linear_combination y * hdet
  rwa [e1, e2] at h'

theorem four_dvd_iff_of_det {x y P Q R T : ℤ} (hdet : P * T - Q * R = 1) (hQ : (4 : ℤ) ∣ Q) :
    (4 : ℤ) ∣ P * x + Q * y ↔ (4 : ℤ) ∣ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ dvd_add (dvd_mul_of_dvd_right h P) (dvd_mul_of_dvd_left hQ y)⟩
  have e : x = T * (P * x + Q * y) - Q * (R * x + T * y) := by linear_combination (-x) * hdet
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right h T) (dvd_mul_of_dvd_left hQ _)

theorem inZ3_pow_mul_iff {c' : ℤ} (hc : ¬ (3 : ℤ) ∣ c') (a : ℕ) (x : ℤ) :
    InZ3 x (3 ^ a * c') ↔ (3 : ℤ) ^ a ∣ x := by
  constructor
  · rintro ⟨m, n, hn, hxy⟩
    have h1 : (3 : ℤ) ^ a ∣ x * n := ⟨c' * m, by rw [hxy]; ring⟩
    have hcop : IsCoprime ((3 : ℤ) ^ a) n :=
      ((Int.prime_three.coprime_iff_not_dvd).mpr hn).pow_left
    exact hcop.dvd_of_dvd_mul_right h1
  · rintro ⟨t, rfl⟩
    exact ⟨t, c', hc, by ring⟩

theorem exists_three_pow_mul {c : ℤ} (hc : c ≠ 0) :
    ∃ (a : ℕ) (c' : ℤ), ¬ (3 : ℤ) ∣ c' ∧ c = 3 ^ a * c' := by
  have hfin : FiniteMultiplicity (3 : ℤ) c := Int.finiteMultiplicity_iff.mpr ⟨by norm_num, hc⟩
  obtain ⟨c', h1, h2⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, c', h2, h1⟩

/-! ### The two base sets -/

/-- Base of the orbit of `0`: `4 ∣ D` and `D/(3c₁) ∈ ℤ₍₃₎`. -/
def Z0 (c₁ D : ℤ) : Prop := (4 : ℤ) ∣ D ∧ InZ3 D (3 * c₁)

/-- Base of the orbit of `1/36`: `4 ∣ c₁ + 3D` and `D/c₁ ∉ ℤ₍₃₎`. -/
def Z1 (c₁ D : ℤ) : Prop := (4 : ℤ) ∣ c₁ + 3 * D ∧ ¬ InZ3 D c₁

/-! ### Counting the translates -/

theorem crt_card_twelve (r s : ZMod 4) (r' s' : ZMod 3) (hs : s = 1 ∨ s = 3) (hs' : s' ≠ 0) :
    ((Finset.range 12).filter fun k : ℕ ↦
      r - (k : ZMod 4) * s = 0 ∧ r' - (k : ZMod 3) * s' = 0).card = 1 := by
  revert r s r' s'
  decide

theorem crt_card_four (r s : ZMod 4) (hs : s = 1 ∨ s = 3) :
    ((Finset.range 4).filter fun j : ℕ ↦ s + 3 * (r - 3 * (j : ZMod 4) * s) = 0).card = 1 := by
  revert r s
  decide

theorem zmod4_of_odd {c : ℤ} (hc : ¬ (2 : ℤ) ∣ c) : (c : ZMod 4) = 1 ∨ (c : ZMod 4) = 3 := by
  have h : c % 4 = 1 ∨ c % 4 = 3 := by omega
  rw [← ZMod.intCast_mod c 4]
  rcases h with h | h
  · left; rw [show c % ((4 : ℕ) : ℤ) = 1 by exact_mod_cast h]; rfl
  · right; rw [show c % ((4 : ℕ) : ℤ) = 3 by exact_mod_cast h]; rfl

theorem four_dvd_iff_zmod (x : ℤ) : (4 : ℤ) ∣ x ↔ (x : ZMod 4) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem three_dvd_iff_zmod (x : ℤ) : (3 : ℤ) ∣ x ↔ (x : ZMod 3) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

open Classical in
/-- **Every pair lies in exactly one translate.** For `c₁` odd and any `D`, exactly one of
`D − kc₁` (`k < 12`) lies in `Z0`, or exactly one of `D − 3jc₁` (`j < 4`) lies in `Z1`. -/
theorem card_Z0_add_card_Z1 {c₁ : ℤ} (hc : ¬ (2 : ℤ) ∣ c₁) (D : ℤ) :
    ((Finset.range 12).filter fun k : ℕ ↦ Z0 c₁ (D - k * c₁)).card +
      ((Finset.range 4).filter fun j : ℕ ↦ Z1 c₁ (D - 3 * j * c₁)).card = 1 := by
  have hc0 : c₁ ≠ 0 := by rintro rfl; exact hc (dvd_zero 2)
  obtain ⟨a, c', hc', hc₁⟩ := exists_three_pow_mul hc0
  have hs := zmod4_of_odd hc
  have hZ0 : ∀ k : ℕ, Z0 c₁ (D - k * c₁) ↔
      (4 : ℤ) ∣ D - k * c₁ ∧ (3 : ℤ) ^ (a + 1) ∣ D - k * c₁ := by
    intro k
    rw [Z0, show 3 * c₁ = 3 ^ (a + 1) * c' by rw [hc₁]; ring, inZ3_pow_mul_iff hc']
  have hj : ∀ j : ℕ, (3 : ℤ) ^ a ∣ 3 * j * c₁ := fun j ↦ ⟨3 * j * c', by rw [hc₁]; ring⟩
  have hZ1 : ∀ j : ℕ, Z1 c₁ (D - 3 * j * c₁) ↔
      (4 : ℤ) ∣ c₁ + 3 * (D - 3 * j * c₁) ∧ ¬ (3 : ℤ) ^ a ∣ D := by
    intro j
    rw [Z1, hc₁, inZ3_pow_mul_iff hc', ← hc₁]
    refine and_congr Iff.rfl (not_congr ⟨fun h ↦ ?_, fun h ↦ dvd_sub h (hj j)⟩)
    simpa using dvd_add h (hj j)
  by_cases hA : (3 : ℤ) ^ a ∣ D
  · have h2 : ((Finset.range 4).filter fun j : ℕ ↦ Z1 c₁ (D - 3 * j * c₁)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      exact ((hZ1 j).mp h).2 hA
    rw [h2, add_zero]
    obtain ⟨D₀, hD₀⟩ := hA
    have hfilt : ((Finset.range 12).filter fun k : ℕ ↦ Z0 c₁ (D - k * c₁)) =
        (Finset.range 12).filter fun k : ℕ ↦ (D : ZMod 4) - (k : ZMod 4) * (c₁ : ZMod 4) = 0 ∧
          (D₀ : ZMod 3) - (k : ZMod 3) * (c' : ZMod 3) = 0 := by
      refine Finset.filter_congr fun k _ ↦ ?_
      rw [hZ0 k]
      have e : D - k * c₁ = 3 ^ a * (D₀ - k * c') := by rw [hD₀, hc₁]; ring
      rw [show D - k * c₁ = 3 ^ a * (D₀ - k * c') from e, pow_succ,
        mul_dvd_mul_iff_left (pow_ne_zero a (by norm_num : (3 : ℤ) ≠ 0)), ← e,
        four_dvd_iff_zmod, three_dvd_iff_zmod]
      push_cast
      rfl
    rw [hfilt]
    refine crt_card_twelve _ _ _ _ hs ?_
    rwa [ne_eq, ← three_dvd_iff_zmod]
  · have h1 : ((Finset.range 12).filter fun k : ℕ ↦ Z0 c₁ (D - k * c₁)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ h
      have h3 := ((hZ0 k).mp h).2
      have h4 : (3 : ℤ) ^ a ∣ D - k * c₁ := (pow_dvd_pow 3 (Nat.le_succ a)).trans h3
      have h5 : (3 : ℤ) ^ a ∣ k * c₁ := ⟨k * c', by rw [hc₁]; ring⟩
      exact hA (by simpa using dvd_add h4 h5)
    rw [h1, zero_add]
    have hfilt : ((Finset.range 4).filter fun j : ℕ ↦ Z1 c₁ (D - 3 * j * c₁)) =
        (Finset.range 4).filter fun j : ℕ ↦
          (c₁ : ZMod 4) + 3 * ((D : ZMod 4) - 3 * (j : ZMod 4) * (c₁ : ZMod 4)) = 0 := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rw [hZ1 j, four_dvd_iff_zmod]
      push_cast
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hA⟩⟩
    rw [hfilt]
    exact crt_card_four _ _ hs

/-! ### The support of the dual weight -/

theorem gaussEta_twelve_mul_even {K : ℤ} (hK : (2 : ℤ) ∣ K) :
    gaussEta ((12 * K : ℤ) : ZMod 144) = 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg K (by norm_num : (12 : ℤ) ≠ 0))
  have hcast : ((12 * K : ℤ) : ZMod 144) = ((12 * m : ℕ) : ZMod 144) := by
    have : (12 * K : ℤ) = ((12 * m : ℕ) : ℤ) + 144 * (K / 12) := by push_cast; omega
    rw [this]
    push_cast
    rw [show (144 : ZMod 144) = 0 from rfl]
    ring
  rw [hcast, gaussEta_twelve_mul, gaussTab, chiFour_natCast_eq]
  have : m % 12 % 2 = 0 := by omega
  simp [this]

/-- **The support of `φ_η'`**: `(12c₁, 144D)` with `c₁` odd. -/
theorem dualPhi_support {u : ℤ × ℤ} (h : dualPhi u ≠ 0) :
    ∃ c₁ D : ℤ, ¬ (2 : ℤ) ∣ c₁ ∧ u = (12 * c₁, 144 * D) := by
  rw [dualPhi_eq] at h
  have h2 : ((u.2 : ℤ) : ZMod 144) = 0 := by
    by_contra h'
    simp [h'] at h
  have hG : gaussEta (u.1 : ZMod 144) ≠ 0 := fun h' ↦ h (by rw [h', mul_zero])
  have h12 : (12 : ℤ) ∣ u.1 := by
    by_contra h'
    rw [gaussEta_intCast] at hG
    simp [h'] at hG
  obtain ⟨c₁, hc₁⟩ := h12
  obtain ⟨D, hD⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 144).mp h2
  refine ⟨c₁, D, fun hc ↦ hG ?_, Prod.ext hc₁ (by rw [hD]; norm_num)⟩
  rw [hc₁]
  exact gaussEta_twelve_mul_even hc

/-! ### The decomposition -/

/-- The shear of the weights under `z ↦ z + t/12`. -/
def shear (t : ℤ) (u : ℤ × ℤ) : ℤ × ℤ := (u.1, u.2 - 12 * t * u.1)

open Classical in
/-- The weight of the orbit of `0`, at its base. -/
noncomputable def phi0 (u : ℤ × ℤ) : ℂ := if Z0 (u.1 / 12) (u.2 / 144) then dualPhi u else 0

open Classical in
/-- The weight of the orbit of `1/36`, at its base. -/
noncomputable def phi1 (u : ℤ × ℤ) : ℂ := if Z1 (u.1 / 12) (u.2 / 144) then dualPhi u else 0

theorem dualPhi_shear' (t : ℤ) (u : ℤ × ℤ) : dualPhi (shear t u) = dualPhi u :=
  dualPhi_shear t u

theorem shear_coords (t c₁ D : ℤ) :
    (shear t (12 * c₁, 144 * D)).1 / 12 = c₁ ∧ (shear t (12 * c₁, 144 * D)).2 / 144 = D - t * c₁ := by
  refine ⟨Int.mul_ediv_cancel_left c₁ (by norm_num), ?_⟩
  rw [shear, show 144 * D - 12 * t * (12 * c₁) = 144 * (D - t * c₁) by ring]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

open Classical in
/-- **`φ_η' = Σ_{k < 12} φ₀(shear k) + Σ_{j < 4} φ₁(shear 3j)`.** -/
theorem dualPhi_eq_orbits (u : ℤ × ℤ) :
    dualPhi u = ∑ k ∈ Finset.range 12, phi0 (shear k u) +
      ∑ j ∈ Finset.range 4, phi1 (shear (3 * j) u) := by
  by_cases h0 : dualPhi u = 0
  · simp [phi0, phi1, dualPhi_shear', h0]
  obtain ⟨c₁, D, hc, rfl⟩ := dualPhi_support h0
  set X := dualPhi (12 * c₁, 144 * D)
  have hs0 : ∀ k : ℕ, phi0 (shear k (12 * c₁, 144 * D)) =
      if Z0 c₁ (D - k * c₁) then X else 0 := by
    intro k
    rw [phi0, (shear_coords k c₁ D).1, (shear_coords k c₁ D).2, dualPhi_shear']
  have hs1 : ∀ j : ℕ, phi1 (shear (3 * j) (12 * c₁, 144 * D)) =
      if Z1 c₁ (D - 3 * j * c₁) then X else 0 := by
    intro j
    rw [phi1, (shear_coords _ c₁ D).1, (shear_coords _ c₁ D).2, dualPhi_shear']
  rw [Finset.sum_congr rfl fun k _ ↦ hs0 k, Finset.sum_congr rfl fun j _ ↦ hs1 j,
    Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  rw [← add_mul, ← Nat.cast_add, card_Z0_add_card_Z1 hc D, Nat.cast_one, one_mul]

/-! ### Stability under `Γ₀(144)` -/

theorem Z0_iff {a b c δ : ℤ} (hdet : a * δ - b * (144 * c) = 1) (h12 : (12 : ℤ) ∣ δ - a)
    (k c₁ D : ℤ) :
    Z0 (c₁ * δ - 12 * D * c) (D * a - 12 * b * c₁ - k * (c₁ * δ - 12 * D * c)) ↔
      Z0 c₁ (D - k * c₁) := by
  obtain ⟨t, ht⟩ := h12
  set P := a + 12 * k * c
  set Q := 4 * (k ^ 2 * c - k * t - b)
  set R := -36 * c
  set T := δ - 12 * k * c
  have hdet' : P * T - Q * R = 1 := by linear_combination hdet + (12 * k * c) * ht
  have hx : D * a - 12 * b * c₁ - k * (c₁ * δ - 12 * D * c) = P * (D - k * c₁) + Q * (3 * c₁) := by
    linear_combination (-(k * c₁)) * ht
  have hy : 3 * (c₁ * δ - 12 * D * c) = R * (D - k * c₁) + T * (3 * c₁) := by ring
  have hR : (3 : ℤ) ∣ R := ⟨-12 * c, by ring⟩
  have hP : ¬ (3 : ℤ) ∣ P := fun h ↦ by
    have := dvd_sub (dvd_mul_of_dvd_left h T) (dvd_mul_of_dvd_right hR Q)
    rw [hdet'] at this
    norm_num at this
  have hT : ¬ (3 : ℤ) ∣ T := fun h ↦ by
    have := dvd_sub (dvd_mul_of_dvd_right h P) (dvd_mul_of_dvd_right hR Q)
    rw [hdet'] at this
    norm_num at this
  rw [Z0, Z0, hx, hy, four_dvd_iff_of_det hdet' ⟨k ^ 2 * c - k * t - b, rfl⟩,
    inZ3_iff_of_det hdet' hR hP hT]

theorem Z1_iff {a b c δ : ℤ} (hdet : a * δ - b * (144 * c) = 1) (h12 : (12 : ℤ) ∣ δ - a)
    (k c₁ D : ℤ) :
    Z1 (c₁ * δ - 12 * D * c) (D * a - 12 * b * c₁ - k * (c₁ * δ - 12 * D * c)) ↔
      Z1 c₁ (D - k * c₁) := by
  obtain ⟨t, ht⟩ := h12
  set P := a + 12 * k * c
  set Q := 12 * (k ^ 2 * c - k * t - b)
  set R := -12 * c
  set T := δ - 12 * k * c
  have hdet' : P * T - Q * R = 1 := by linear_combination hdet + (12 * k * c) * ht
  have hx : D * a - 12 * b * c₁ - k * (c₁ * δ - 12 * D * c) = P * (D - k * c₁) + Q * c₁ := by
    linear_combination (-(k * c₁)) * ht
  have hy : c₁ * δ - 12 * D * c = R * (D - k * c₁) + T * c₁ := by ring
  have hR : (3 : ℤ) ∣ R := ⟨-4 * c, by ring⟩
  have hP : ¬ (3 : ℤ) ∣ P := fun h ↦ by
    have := dvd_sub (dvd_mul_of_dvd_left h T) (dvd_mul_of_dvd_right hR Q)
    rw [hdet'] at this
    norm_num at this
  have hT : ¬ (3 : ℤ) ∣ T := fun h ↦ by
    have := dvd_sub (dvd_mul_of_dvd_right h P) (dvd_mul_of_dvd_right hR Q)
    rw [hdet'] at this
    norm_num at this
  set w := c₁ + 3 * (D - k * c₁)
  set E := (-3 * c + 9 * k * c) * (D - k * c₁) + (3 * t - 3 * k * c + 9 * (k ^ 2 * c - k * t - b)) * c₁
  have hw : (c₁ * δ - 12 * D * c) + 3 * (D * a - 12 * b * c₁ - k * (c₁ * δ - 12 * D * c)) =
      a * w + 4 * E := by
    linear_combination (c₁ - 3 * k * c₁) * ht
  have h4 : (4 : ℤ) ∣ a * w + 4 * E ↔ (4 : ℤ) ∣ w := by
    rw [dvd_add_left (dvd_mul_right 4 E)]
    refine ⟨fun h ↦ ?_, fun h ↦ dvd_mul_of_dvd_right h a⟩
    have e : w = δ * (a * w) - 4 * (36 * b * c * w) := by linear_combination (-w) * hdet
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h δ) (dvd_mul_right 4 _)
  rw [Z1, Z1, hw, h4]
  refine and_congr Iff.rfl (not_congr ?_)
  rw [hx, hy, inZ3_iff_of_det hdet' hR hP hT]


/-! ### Eigen-weights -/

theorem rowMul_entries (γ : Gamma0 144) (c₁ D : ℤ) :
    rowMul (12 * c₁, 144 * D) (levelConj γ)⁻¹ =
      (12 * (c₁ * (γ : SL(2, ℤ)) 1 1 - 12 * D * (levelConj γ) 1 0),
        144 * (D * (γ : SL(2, ℤ)) 0 0 - 12 * (γ : SL(2, ℤ)) 0 1 * c₁)) := by
  rw [rowMul_levelConj_inv]
  ext <;> simp only <;> ring

theorem det_entries (γ : Gamma0 144) :
    (γ : SL(2, ℤ)) 0 0 * (γ : SL(2, ℤ)) 1 1 -
      (γ : SL(2, ℤ)) 0 1 * (144 * (levelConj γ) 1 0) = 1 := by
  have hdet := (γ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two, lowerLeft_levelConj γ] at hdet
  exact hdet

/-- **The orbit of `0` is an eigen-weight**, at every translate. -/
theorem phi0_shear_eigen (k : ℤ) (γ : Gamma0 144) (u : ℤ × ℤ) :
    chiAt chiF γ * conj (chiAt psi144 γ) * phi0 (shear k (rowMul u (levelConj γ)⁻¹)) =
      phi0 (shear k u) := by
  have hE := dualPhi_eigen γ u
  unfold phi0
  rw [dualPhi_shear', dualPhi_shear', mul_ite, mul_zero, hE]
  by_cases h0 : dualPhi u = 0
  · simp [h0]
  obtain ⟨c₁, D, -, rfl⟩ := dualPhi_support h0
  rw [rowMul_entries, (shear_coords k _ _).1, (shear_coords k _ _).2, (shear_coords k c₁ D).1,
    (shear_coords k c₁ D).2, Z0_iff (det_entries γ) (twelve_dvd_sub γ.2) k c₁ D]

/-- **The orbit of `1/36` is an eigen-weight**, at every translate. -/
theorem phi1_shear_eigen (k : ℤ) (γ : Gamma0 144) (u : ℤ × ℤ) :
    chiAt chiF γ * conj (chiAt psi144 γ) * phi1 (shear k (rowMul u (levelConj γ)⁻¹)) =
      phi1 (shear k u) := by
  have hE := dualPhi_eigen γ u
  unfold phi1
  rw [dualPhi_shear', dualPhi_shear', mul_ite, mul_zero, hE]
  by_cases h0 : dualPhi u = 0
  · simp [h0]
  obtain ⟨c₁, D, -, rfl⟩ := dualPhi_support h0
  rw [rowMul_entries, (shear_coords k _ _).1, (shear_coords k _ _).2, (shear_coords k c₁ D).1,
    (shear_coords k c₁ D).2, Z1_iff (det_entries γ) (twelve_dvd_sub γ.2) k c₁ D]

/-! ### Linearity of the series -/

/-- The bound for the dual weight. -/
noncomputable def dualBound : ℝ := ∑ w, ‖symplFT etaWeight w‖

theorem norm_phi0_le (u : ℤ × ℤ) : ‖phi0 u‖ ≤ dualBound := by
  unfold phi0
  split_ifs
  · exact norm_dualPhi_le u
  · rw [norm_zero]; exact (norm_nonneg _).trans (norm_dualPhi_le 0)

theorem norm_phi1_le (u : ℤ × ℤ) : ‖phi1 u‖ ≤ dualBound := by
  unfold phi1
  split_ifs
  · exact norm_dualPhi_le u
  · rw [norm_zero]; exact (norm_nonneg _).trans (norm_dualPhi_le 0)

theorem summable_wTerm {Φ : ℤ × ℤ → ℂ} {B : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) {s : ℂ}
    (hs : 3 / 2 < s.re) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      Φ p * pf (scalePt 144 z) p.1 p.2 / ((qf (scalePt 144 z) p.1 p.2 : ℝ) : ℂ) ^ s := by
  have hσ : 1 < s.re - 1 / 2 := by linarith
  have hsumE := (summable_epsteinTerm hσ z).comp_injective
    (injective_vecMul_scale (N := 144) (1 : SL(2, ℤ)))
  have hbound := norm_wTerm_le hΦ s 1 z
  simp only [one_smul] at hbound
  exact Summable.of_norm_bounded (hsumE.mul_left _) hbound

theorem wSeries_add {Φ Ψ : ℤ × ℤ → ℂ} {B C : ℝ} (hΦ : ∀ p, ‖Φ p‖ ≤ B) (hΨ : ∀ p, ‖Ψ p‖ ≤ C)
    {s : ℂ} (hs : 3 / 2 < s.re) (z : ℍ) :
    wSeries (fun p ↦ Φ p + Ψ p) (scalePt 144 z) s =
      wSeries Φ (scalePt 144 z) s + wSeries Ψ (scalePt 144 z) s := by
  unfold wSeries
  rw [← (summable_wTerm hΦ hs z).tsum_add (summable_wTerm hΨ hs z)]
  congr 1
  funext p
  ring

theorem wSeries_finsetSum {ι : Type*} (S : Finset ι) {Φ : ι → ℤ × ℤ → ℂ} {B : ℝ}
    (hΦ : ∀ i p, ‖Φ i p‖ ≤ B) {s : ℂ} (hs : 3 / 2 < s.re) (z : ℍ) :
    wSeries (fun p ↦ ∑ i ∈ S, Φ i p) (scalePt 144 z) s =
      ∑ i ∈ S, wSeries (Φ i) (scalePt 144 z) s := by
  unfold wSeries
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_wTerm (hΦ i) hs z]
  congr 1
  funext p
  rw [Finset.sum_mul, Finset.sum_div]

theorem norm_sum_le_card {ι : Type*} (S : Finset ι) {Φ : ι → ℤ × ℤ → ℂ} {B : ℝ}
    (hΦ : ∀ i p, ‖Φ i p‖ ≤ B) (p : ℤ × ℤ) : ‖∑ i ∈ S, Φ i p‖ ≤ S.card * B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ S, ‖Φ i p‖ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ ↦ hΦ i p
    _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The dual integrand by orbits**, pointwise. -/
theorem dualIntegrand_orbits (F G : ℍ → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) (z : ℍ) :
    dualIntegrand F G dualPhi s z =
      ∑ k ∈ Finset.range 12, dualIntegrand F G (fun u ↦ phi0 (shear ((1 * k : ℕ) : ℤ) u)) s z +
        ∑ j ∈ Finset.range 4, dualIntegrand F G (fun u ↦ phi1 (shear ((3 * j : ℕ) : ℤ) u)) s z := by
  have hΦ : dualPhi = fun u ↦ (∑ k ∈ Finset.range 12, phi0 (shear ((1 * k : ℕ) : ℤ) u)) +
      ∑ j ∈ Finset.range 4, phi1 (shear ((3 * j : ℕ) : ℤ) u) := by
    funext u
    rw [dualPhi_eq_orbits u]
    push_cast
    simp only [one_mul]
  have h0 : ∀ (k : ℕ) p, ‖phi0 (shear ((1 * k : ℕ) : ℤ) p)‖ ≤ dualBound :=
    fun _ _ ↦ norm_phi0_le _
  have h1 : ∀ (j : ℕ) p, ‖phi1 (shear ((3 * j : ℕ) : ℤ) p)‖ ≤ dualBound :=
    fun _ _ ↦ norm_phi1_le _
  unfold dualIntegrand
  rw [hΦ, wSeries_add (norm_sum_le_card _ h0) (norm_sum_le_card _ h1) hs,
    wSeries_finsetSum _ h0 hs, wSeries_finsetSum _ h1 hs, mul_add, Finset.mul_sum, Finset.mul_sum]


/-! ### Moving each translate back -/

/-- **The twisted average** `Σ_{j < n} e(mj/12) f(z − mj/12)`. -/
noncomputable def shiftAvg (m n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ j ∈ Finset.range n, cexp (2 * π * I * ((m * j : ℕ) : ℂ) / 12) *
    f ((((-((m * j : ℕ) : ℤ) : ℤ) : ℝ) / 12) +ᵥ z)

theorem vadd_neg_vadd (k : ℕ) (z : ℍ) :
    ((k : ℝ) / 12) +ᵥ ((((-(k : ℤ) : ℤ) : ℝ) / 12) +ᵥ z) = z := by
  rw [vadd_vadd, show (k : ℝ) / 12 + (((-(k : ℤ) : ℤ) : ℝ) / 12) = 0 by push_cast; ring,
    zero_vadd]

theorem f1G_vadd_neg (k : ℕ) (z : ℍ) :
    f1G ((((-(k : ℤ) : ℤ) : ℝ) / 12) +ᵥ z) = cexp (-(2 * π * I * (k : ℂ) / 12)) * f1G z := by
  have h := f1G_vadd k ((((-(k : ℤ) : ℤ) : ℝ) / 12) +ᵥ z)
  rw [vadd_neg_vadd] at h
  rw [h, ← mul_assoc, ← Complex.exp_add,
    show -(2 * π * I * (k : ℂ) / 12) + 2 * π * I * ((k * 1 : ℕ) : ℂ) / 12 = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

theorem conj_exp_twelve (k : ℕ) :
    conj (cexp (2 * π * I * (k : ℂ) / 12)) = cexp (-(2 * π * I * (k : ℂ) / 12)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem shear_shear_neg (t : ℤ) (u : ℤ × ℤ) : shear t (u.1, u.2 - 12 * -t * u.1) = u := by
  unfold shear
  exact Prod.ext rfl (by simp only; ring)

theorem dualIntegrand_g_invariant {Φ : ℤ × ℤ → ℂ}
    (hΦ : ∀ γ : Gamma0 144, ∀ u,
      chiAt chiF γ * conj (chiAt psi144 γ) * Φ (rowMul u (levelConj γ)⁻¹) = Φ u) (s : ℂ) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      dualIntegrand f1G eta26Form Φ s (γ • z) = dualIntegrand f1G eta26Form Φ s z :=
  fun γ hγ z ↦ dualIntegrand_smul f1G_mem_functionCharSpace eta26Form_mem_functionCharSpace hΦ s
    ⟨γ, hγ⟩ z

/-- **Each translate moved back.** The `n` translates by `mj/12` of an eigen-weight `Φ`
integrate to one integral against the twisted average of `f₂`, since `g(z − k/12) = e(−k/12)g(z)`. -/
theorem sum_integral_translates {Φ : ℤ × ℤ → ℂ} (hb : ∀ u, ‖Φ u‖ ≤ dualBound)
    (he : ∀ (t : ℤ) (γ : Gamma0 144) (u : ℤ × ℤ),
      chiAt chiF γ * conj (chiAt psi144 γ) * Φ (shear t (rowMul u (levelConj γ)⁻¹)) =
        Φ (shear t u))
    (m n : ℕ) {s : ℂ} (hs : 3 / 2 < s.re) :
    ∑ j ∈ Finset.range n, ∫ z in domainN 144,
        dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s z =
      ∫ z in domainN 144, dualIntegrand f1G (shiftAvg m n eta26Form) Φ s z := by
  have hinv : ∀ j : ℕ, ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s (γ • z) =
        dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s z :=
    fun j ↦ dualIntegrand_g_invariant (Φ := fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u))
      (he ((m * j : ℕ) : ℤ)) s
  have hint : ∀ j : ℕ, IntegrableOn
      (dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s) (domainN 144) :=
    fun j ↦ integrableOn_dualIntegrand f1G eta26Form (fun u ↦ hb _) hs
  rw [Finset.sum_congr rfl fun j _ ↦
    (setIntegral_domainN_comp_vadd (-((m * j : ℕ) : ℤ)) (hinv j)).symm]
  rw [← integral_finsetSum (f := fun (j : ℕ) z ↦
      dualIntegrand f1G eta26Form (fun u ↦ Φ (shear ((m * j : ℕ) : ℤ) u)) s
        ((((-((m * j : ℕ) : ℤ) : ℤ) : ℝ) / 12) +ᵥ z)) _
      fun j _ ↦ integrableOn_domainN_comp_vadd _ (hinv j) (hint j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  simp only [dualIntegrand_vadd, shear_shear_neg, pairing, UpperHalfPlane.vadd_im, f1G_vadd_neg]
  rw [dualIntegrand, pairing, shiftAvg, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, conj_exp_twelve]
  ring

/-- **The dual integral by cusp orbits** (piece (c)): for `Re s > 3/2`,
`∫_{D₁₄₄} g f̄₂ y² E'(144z) = ∫_{D₁₄₄} g \overline{A₀f₂} y² E_{φ₀}(144z) +
∫_{D₁₄₄} g \overline{A₁f₂} y² E_{φ₁}(144z)`, with `A₀f₂ = Σ_{k<12} e(k/12) f₂(z − k/12)` and
`A₁f₂ = Σ_{j<4} e(j/4) f₂(z − j/4)`. -/
theorem integral_dual_g_orbits {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ z in domainN 144, dualIntegrand f1G eta26Form dualPhi s z =
      (∫ z in domainN 144, dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s z) +
        ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 3 4 eta26Form) phi1 s z := by
  have h0 : ∀ k : ℕ, IntegrableOn
      (dualIntegrand f1G eta26Form (fun u ↦ phi0 (shear ((1 * k : ℕ) : ℤ) u)) s) (domainN 144) :=
    fun k ↦ integrableOn_dualIntegrand f1G eta26Form (fun u ↦ norm_phi0_le _) hs
  have h1 : ∀ j : ℕ, IntegrableOn
      (dualIntegrand f1G eta26Form (fun u ↦ phi1 (shear ((3 * j : ℕ) : ℤ) u)) s) (domainN 144) :=
    fun j ↦ integrableOn_dualIntegrand f1G eta26Form (fun u ↦ norm_phi1_le _) hs
  simp_rw [dualIntegrand_orbits f1G eta26Form hs]
  rw [integral_add (integrable_finsetSum _ fun k _ ↦ h0 k)
      (integrable_finsetSum _ fun j _ ↦ h1 j),
    integral_finsetSum _ fun k _ ↦ h0 k, integral_finsetSum _ fun j _ ↦ h1 j,
    sum_integral_translates norm_phi0_le phi0_shear_eigen 1 12 hs,
    sum_integral_translates norm_phi1_le phi1_shear_eigen 3 4 hs]

/-- **Pieces (b) and (c) together**: the dual integral of `f₁` by cusp orbits. -/
theorem integral_dual_f1_orbits {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ z in domainN 144, dualIntegrand f1Form eta26Form dualPhi s z =
      (∫ z in domainN 144, dualIntegrand f1G (shiftAvg 1 12 eta26Form) phi0 s z) +
        ∫ z in domainN 144, dualIntegrand f1G (shiftAvg 3 4 eta26Form) phi1 s z := by
  rw [integral_dual_f1_eq_g hs, integral_dual_g_orbits hs]

end TauTrack.PsiRankinSelberg.DualOrbits
