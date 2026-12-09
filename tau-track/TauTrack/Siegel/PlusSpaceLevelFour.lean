module

public import TauTrack.Siegel.PlusSpaceFricke

/-!
# The image at index four: `J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))`

The first index that is not squarefree. Mod `16` the squares of `μ mod 8` fall into the classes
`{0, 4}`, `{±1}`, `{±2}`, `{±3}`, and the class `{0, 4}` holds two orbits of `μ ↦ −μ`, so the theta
components `F_0`, `F_4` cannot be read off from `h` by cutting it to a class. They are separated by the
Fricke component (`PlusSpaceFricke.lean`):

  `F_0(σ) = h(−1/16σ) / (8 C(σ))`,   `F_4 = 2 h_0 − F_0`,   `F_μ = h_μ` otherwise.

This family has the class sums of `h` (`cStar_fourComp`), so its defect
`X(σ) = F(−1/σ) − C(σ) S F(σ)` satisfies the relations of `Γ₀(16)`: `Σ_μ e(−aμ²/16) X_μ = 0` for odd
`a` (`sum_phase4N_sDefectOf_eq`, transferred from `h`), and `Σ_μ X_μ = 0` by the choice of `F_0`
(`sum_sDefectOf`). On even vectors of `ℤ/8` these relations at `a = 1, 3, 9, 11` and `a = 0` kill every
class sum of `X` (`classSums_four`). The `S²` argument (`sDefectOf_eq_zero`) and the separation
property at index four (`sepProperty_four`) then give `X = 0`, the `S`-law of the family.

So `φ = Σ_μ F_μ θ_μ` is a Jacobi cusp form with `c*(φ) = h` (`exists_jacobiForm_of_plusCuspFormLevel_four`),
and `φ ↦ h` is injective on all of `J^cusp_{k,4}` (`toFun_eq_of_cStar_eq_four`, from
`toFun_eq_of_cStar_eq_of_sep`). At `N = 4` there are no Atkin–Lehner involutions besides `μ ↦ −μ`, so
this is the full isomorphism `J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))` for even `k ≥ 4`; the calibration is
`scripts/numerics/s72_plus_space_composite.py` (dimension `2 = 2` at `k = 10`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

/-! ## Sums over `ℤ/8` -/

theorem sum_zmod_eight (f : ZMod (2 * 4) → ℂ) :
    ∑ μ : ZMod (2 * 4), f μ = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show (Finset.univ : Finset (ZMod (2 * 4))) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem zmod_eight_cases (μ : ZMod (2 * 4)) :
    μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 ∨ μ = 4 ∨ μ = 5 ∨ μ = 6 ∨ μ = 7 := by
  revert μ
  decide

theorem zmod_eight_vals :
    ((0 : ZMod (2 * 4)).val : ℤ) = 0 ∧ ((1 : ZMod (2 * 4)).val : ℤ) = 1 ∧
    ((2 : ZMod (2 * 4)).val : ℤ) = 2 ∧ ((3 : ZMod (2 * 4)).val : ℤ) = 3 ∧
    ((4 : ZMod (2 * 4)).val : ℤ) = 4 ∧ ((5 : ZMod (2 * 4)).val : ℤ) = 5 ∧
    ((6 : ZMod (2 * 4)).val : ℤ) = 6 ∧ ((7 : ZMod (2 * 4)).val : ℤ) = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An even vector on `ℤ/8`: `x₅ = x₃`, `x₆ = x₂`, `x₇ = x₁`. -/
theorem even_eight {x : ZMod (2 * 4) → ℂ} (hx : ∀ μ, x (-μ) = x μ) :
    x 5 = x 3 ∧ x 6 = x 2 ∧ x 7 = x 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := hx 3; rwa [show (-3 : ZMod (2 * 4)) = 5 by decide] at this
  · have := hx 2; rwa [show (-2 : ZMod (2 * 4)) = 6 by decide] at this
  · have := hx 1; rwa [show (-1 : ZMod (2 * 4)) = 7 by decide] at this

theorem phase4N_four_zero : phase4N 4 0 = 1 := by simp [phase4N]

theorem phase4N_four_sub_eight (x : ℤ) : phase4N 4 (x - 8) = -phase4N 4 x := by
  have h8 : phase4N 4 (-8) = -1 := by
    have := phase4N_neg_two_mul (N := 4) 1
    simpa using this
  rw [sub_eq_add_neg, phase4N_add, h8, mul_neg_one]

theorem phase4N_four_congr {x y : ℤ} (h : (16 : ℤ) ∣ x - y) : phase4N 4 x = phase4N 4 y :=
  phase4N_congr 4 (by simpa using h)

/-- **The `Γ₀(16)` relation at odd `a` on an even vector**:
`Σ_μ e(−aμ²/16) X_μ = (X₀ + X₄) + 2e(−4a/16) X₂ + 2e(−a/16)(X₁ − X₃)`. -/
theorem sum_phase4N_four_odd {X : ZMod (2 * 4) → ℂ} (hX : ∀ μ, X (-μ) = X μ) {a : ℤ} (ha : Odd a) :
    ∑ μ : ZMod (2 * 4), phase4N 4 (-a * (μ.val : ℤ) ^ 2) * X μ =
      (X 0 + X 4) + 2 * phase4N 4 (-4 * a) * X 2 + 2 * phase4N 4 (-a) * (X 1 - X 3) := by
  obtain ⟨e5, e6, e7⟩ := even_eight hX
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := zmod_eight_vals
  obtain ⟨b, rfl⟩ := ha
  have h8 : phase4N 4 (-(2 * b + 1) * 9) = -phase4N 4 (-(2 * b + 1)) := by
    rw [← phase4N_four_sub_eight]
    exact phase4N_four_congr ⟨-b, by ring⟩
  have p0 : phase4N 4 (-(2 * b + 1) * 0 ^ 2) = 1 := by simp [phase4N]
  have p1 : phase4N 4 (-(2 * b + 1) * 1 ^ 2) = phase4N 4 (-(2 * b + 1)) := by ring_nf
  have p2 : phase4N 4 (-(2 * b + 1) * 2 ^ 2) = phase4N 4 (-4 * (2 * b + 1)) := by ring_nf
  have p3 : phase4N 4 (-(2 * b + 1) * 3 ^ 2) = -phase4N 4 (-(2 * b + 1)) := by
    rw [← h8]; ring_nf
  have p4 : phase4N 4 (-(2 * b + 1) * 4 ^ 2) = 1 := by
    rw [← phase4N_four_zero]; exact phase4N_four_congr ⟨-(2 * b + 1), by ring⟩
  have p5 : phase4N 4 (-(2 * b + 1) * 5 ^ 2) = -phase4N 4 (-(2 * b + 1)) := by
    rw [← h8]; exact phase4N_four_congr ⟨-(2 * b + 1), by ring⟩
  have p6 : phase4N 4 (-(2 * b + 1) * 6 ^ 2) = phase4N 4 (-4 * (2 * b + 1)) :=
    phase4N_four_congr ⟨-2 * (2 * b + 1), by ring⟩
  have p7 : phase4N 4 (-(2 * b + 1) * 7 ^ 2) = phase4N 4 (-(2 * b + 1)) :=
    phase4N_four_congr ⟨-3 * (2 * b + 1), by ring⟩
  rw [sum_zmod_eight, v0, v1, v2, v3, v4, v5, v6, v7, p0, p1, p2, p3, p4, p5, p6, p7, e5, e6, e7]
  ring

/-- **The class sums at index four** of an even vector satisfying the relations of `Γ₀(16)` at odd
`a` and the relation at `a = 0` all vanish. -/
theorem classSums_four {X : ZMod (2 * 4) → ℂ} (hX : ∀ μ, X (-μ) = X μ)
    (hU : ∀ a : ℤ, IsCoprime a (4 * ((4 : ℕ) : ℤ)) →
      ∑ μ : ZMod (2 * 4), phase4N 4 (-a * (μ.val : ℤ) ^ 2) * X μ = 0)
    (hF : ∑ μ : ZMod (2 * 4), X μ = 0) :
    X 0 + X 4 = 0 ∧ X 1 = 0 ∧ X 2 = 0 ∧ X 3 = 0 := by
  obtain ⟨e5, e6, e7⟩ := even_eight hX
  have cop : ∀ a : ℤ, Int.gcd a 16 = 1 → IsCoprime a (4 * ((4 : ℕ) : ℤ)) := fun a h ↦
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using h)
  have hR : ∀ a : ℤ, Odd a → Int.gcd a 16 = 1 →
      (X 0 + X 4) + 2 * phase4N 4 (-4 * a) * X 2 + 2 * phase4N 4 (-a) * (X 1 - X 3) = 0 :=
    fun a ho hg ↦ (sum_phase4N_four_odd hX ho).symm.trans (hU a (cop a hg))
  have r1 := hR 1 ⟨0, by norm_num⟩ (by norm_num)
  have r9 := hR 9 ⟨4, by norm_num⟩ (by norm_num)
  have r3 := hR 3 ⟨1, by norm_num⟩ (by norm_num)
  have r11 := hR 11 ⟨5, by norm_num⟩ (by norm_num)
  set u := phase4N 4 (-1) with hu
  set u' := phase4N 4 (-3) with hu'
  set v := phase4N 4 (-4) with hv
  have q9 : phase4N 4 (-9) = -u := by
    rw [hu, ← phase4N_four_sub_eight]; norm_num
  have q36 : phase4N 4 (-4 * 9) = v := phase4N_four_congr ⟨-2, by norm_num⟩
  have q12 : phase4N 4 (-4 * 3) = -v := by
    rw [hv, ← phase4N_four_sub_eight]; norm_num
  have q44 : phase4N 4 (-4 * 11) = -v := by
    rw [← q12]; exact phase4N_four_congr ⟨-2, by norm_num⟩
  have q11 : phase4N 4 (-11) = -u' := by
    rw [hu', ← phase4N_four_sub_eight]; norm_num
  rw [show (-4 * (1 : ℤ)) = -4 by norm_num] at r1
  rw [q36, q9] at r9
  rw [q12] at r3
  rw [q44, q11] at r11
  have hP : X 0 + X 4 = 0 := by linear_combination (r1 + r9 + r3 + r11) / 4
  have hv0 : v ≠ 0 := phase4N_ne_zero 4 _
  have hu0 : u ≠ 0 := phase4N_ne_zero 4 _
  have h2 : X 2 = 0 := by
    have : v * X 2 = 0 := by linear_combination (r1 + r9 - r3 - r11) / 8
    exact (mul_eq_zero.mp this).resolve_left hv0
  have h13 : X 1 = X 3 := by
    have : u * (X 1 - X 3) = 0 := by linear_combination (r1 - r9) / 4
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu0)
  have hF' : (X 0 + X 4) + 2 * X 1 + 2 * X 2 + 2 * X 3 = 0 := by
    rw [sum_zmod_eight, e5, e6, e7] at hF
    linear_combination hF
  refine ⟨hP, ?_, h2, ?_⟩
  · linear_combination hF' / 4 - hP / 4 - h2 / 2 + h13 / 2
  · linear_combination hF' / 4 - hP / 4 - h2 / 2 - h13 / 2

/-- The class sums `Σ_{μ² ≡ μ₀² (16)} x_μ` of a vector on `ℤ/8`. -/
theorem sqClassSum_four (x : ZMod (2 * 4) → ℂ) :
    sqClassSum 4 x 0 = x 0 + x 4 ∧ sqClassSum 4 x 1 = x 1 + x 7 ∧
      sqClassSum 4 x 2 = x 2 + x 6 ∧ sqClassSum 4 x 3 = x 3 + x 5 ∧
      sqClassSum 4 x 4 = x 0 + x 4 ∧ sqClassSum 4 x 5 = x 3 + x 5 ∧
      sqClassSum 4 x 6 = x 2 + x 6 ∧ sqClassSum 4 x 7 = x 1 + x 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold sqClassSum
    rw [sum_zmod_eight]
    simp (config := {decide := true})

theorem sqClassSum_four_eq_zero {x : ZMod (2 * 4) → ℂ} (hx : ∀ μ, x (-μ) = x μ)
    (h0 : x 0 + x 4 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) (μ₀ : ZMod (2 * 4)) :
    sqClassSum 4 x μ₀ = 0 := by
  obtain ⟨e5, e6, e7⟩ := even_eight hx
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := sqClassSum_four x
  rcases zmod_eight_cases μ₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [s0, h0]
  · rw [s1, e7, h1, add_zero]
  · rw [s2, e6, h2, add_zero]
  · rw [s3, e5, h3, add_zero]
  · rw [s4, h0]
  · rw [s5, e5, h3, add_zero]
  · rw [s6, e6, h2, add_zero]
  · rw [s7, e7, h1, add_zero]

/-- **The separation property at index four.** An even `x` on `ℤ/8` with vanishing class sums is
`(x₀, 0, 0, 0, −x₀, 0, 0, 0)`, and its transform has class sum `4x₀` on `{±1}`. -/
theorem sepProperty_four : SepProperty 4 := by
  intro x hx hP hPF μ
  obtain ⟨e5, e6, e7⟩ := even_eight hx
  obtain ⟨s0, s1, s2, s3, -, -, -, -⟩ := sqClassSum_four x
  have h0 : x 0 + x 4 = 0 := s0 ▸ hP 0
  have h1 : x 1 = 0 := by have := s1 ▸ hP 1; rw [e7] at this; linear_combination this / 2
  have h2 : x 2 = 0 := by have := s2 ▸ hP 2; rw [e6] at this; linear_combination this / 2
  have h3 : x 3 = 0 := by have := s3 ▸ hP 3; rw [e5] at this; linear_combination this / 2
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := zmod_eight_vals
  have hm8 : phase4N 4 8 = -1 := by
    have := phase4N_four_sub_eight 16
    rw [phase4N_four_congr (x := 16) (y := 0) ⟨1, by norm_num⟩, phase4N_four_zero] at this
    simpa using this
  have hz1 : zFourier 4 x 1 = x 0 - x 4 := by
    unfold zFourier
    rw [sum_zmod_eight, v0, v1, v2, v3, v4, v5, v6, v7, e5, e6, e7, h1, h2, h3]
    simp only [mul_zero, phase4N_four_zero, add_zero, one_mul]
    rw [show (2 * 1 * 4 : ℤ) = 8 by norm_num, hm8]
    ring
  have hz7 : zFourier 4 x 7 = x 0 - x 4 := by
    unfold zFourier
    rw [sum_zmod_eight, v0, v1, v2, v3, v4, v5, v6, v7, e5, e6, e7, h1, h2, h3]
    simp only [mul_zero, phase4N_four_zero, add_zero, one_mul]
    rw [phase4N_four_congr (x := 2 * 7 * 4) (y := 8) ⟨3, by norm_num⟩, hm8]
    ring
  have hF1 := (sqClassSum_four (zFourier 4 x)).2.1 ▸ hPF 1
  rw [hz1, hz7] at hF1
  have hx0 : x 0 = 0 := by linear_combination hF1 / 4 + h0 / 2
  have hx4 : x 4 = 0 := by linear_combination h0 - hx0
  rcases zmod_eight_cases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx0
  · exact h1
  · exact h2
  · exact h3
  · exact hx4
  · rw [e5, h3]
  · rw [e6, h2]
  · rw [e7, h1]

/-! ## The components at index four -/

theorem qsummable_two_mul_sub {a b : ℤ → ℂ} (ha : QSummable a) (hb : QSummable b) :
    QSummable (fun D ↦ 2 * a D - b D) := by
  intro y hy
  refine Summable.of_nonneg_of_le (fun D ↦ by positivity) (fun D ↦ ?_)
    (((ha y hy).mul_left 2).add (hb y hy))
  have h := norm_sub_le (2 * a D) (b D)
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at h
  have he := Real.exp_pos (-(2 * π * D * y))
  calc ‖2 * a D - b D‖ * Real.exp (-(2 * π * D * y))
      ≤ (2 * ‖a D‖ + ‖b D‖) * Real.exp (-(2 * π * D * y)) := mul_le_mul_of_nonneg_right h he.le
    _ = _ := by ring

theorem ite_levelPart {N : ℕ} [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) (D : ℤ) :
    (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then levelPart N b μ D else 0) = levelPart N b μ D := by
  unfold levelPart
  split_ifs <;> rfl

namespace PlusCuspFormLevel

theorem sum_levelPart {N : ℕ} [NeZero N] {k : ℤ} (H : PlusCuspFormLevel N k) (D : ℤ) :
    ∑ μ : ZMod (2 * N), levelPart N H.coeff μ D = H.coeff D := by
  by_cases hD : H.coeff D = 0
  · simp [levelPart, hD]
  obtain ⟨μ₀, h0⟩ := H.coeff_plus D hD
  calc ∑ μ : ZMod (2 * N), levelPart N H.coeff μ D
      = H.coeff D * ∑ μ : ZMod (2 * N),
          (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        unfold levelPart
        split_ifs <;> ring
    _ = H.coeff D := by rw [sum_inv_rootCount N h0, mul_one]

variable {k : ℤ} (H : PlusCuspFormLevel 4 k)

/-- **The family at index four**: `b_0` from the Fricke component, `b_4 = 2 b_{h,0} − b_0`, and the
class cut `b_{h,μ}` of `h` otherwise. -/
noncomputable def fourFamily (μ : ZMod (2 * 4)) (D : ℤ) : ℂ :=
  if μ = 0 then H.frickeFamily D
  else if μ = 4 then 2 * levelPart 4 H.coeff 0 D - H.frickeFamily D
  else levelPart 4 H.coeff μ D

theorem fourFamily_zero : H.fourFamily 0 = H.frickeFamily := by
  funext D
  simp [fourFamily]

theorem fourFamily_four :
    H.fourFamily 4 = fun D ↦ 2 * levelPart 4 H.coeff 0 D - H.frickeFamily D := by
  funext D
  simp only [fourFamily, show (4 : ZMod (2 * 4)) ≠ 0 by decide, ↓reduceIte]

theorem fourFamily_of_ne {μ : ZMod (2 * 4)} (h0 : μ ≠ 0) (h4 : μ ≠ 4) :
    H.fourFamily μ = levelPart 4 H.coeff μ := by
  funext D
  simp only [fourFamily, h0, h4, ↓reduceIte]

theorem not_dvd_of_emod {D : ℤ} {μ : ZMod (2 * 4)} (hμ : ((μ.val : ℤ) ^ 2) % 16 = 0)
    (h : (D + (μ.val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) ≠ 0) : ¬ (4 * ((4 : ℕ) : ℤ)) ∣ D := by
  intro hd
  apply h
  push_cast at hd ⊢
  rw [Int.add_emod, Int.emod_eq_zero_of_dvd hd, hμ]
  rfl

/-- **The components at index four.** -/
noncomputable def fourComp (hk : Even k) : CompData 4 where
  b := H.fourFamily
  qsummable := fun μ ↦ by
    unfold fourFamily
    split_ifs
    · exact H.qsummable_frickeFamily hk
    · exact qsummable_two_mul_sub (qsummable_levelPart 4 H.qsummable 0) (H.qsummable_frickeFamily hk)
    · exact qsummable_levelPart 4 H.qsummable μ
  nonpos := fun μ D hD ↦ by
    unfold fourFamily
    split_ifs
    · exact H.frickeFamily_nonpos D hD
    · rw [levelPart_nonpos 4 H.coeff_nonpos 0 D hD, H.frickeFamily_nonpos D hD]
      ring
    · exact levelPart_nonpos 4 H.coeff_nonpos μ D hD
  support := fun μ D h ↦ by
    unfold fourFamily
    split_ifs with h0 h4
    · subst h0
      exact H.frickeFamily_eq_zero (not_dvd_of_emod (by rfl) h)
    · subst h4
      have hnd := not_dvd_of_emod (by rfl) h
      have hl : levelPart 4 H.coeff 0 D = 0 := by
        unfold levelPart
        have : ¬ (D + ((0 : ZMod (2 * 4)).val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0 := fun h' ↦
          hnd (by simpa using Int.dvd_of_emod_eq_zero h')
        simp only [this, ↓reduceIte]
      rw [hl, H.frickeFamily_eq_zero hnd]
      ring
    · unfold levelPart
      simp only [h, ↓reduceIte]
  neg := fun μ ↦ by
    by_cases h0 : μ = 0
    · subst h0
      simp
    by_cases h4 : μ = 4
    · subst h4
      rw [show (-4 : ZMod (2 * 4)) = 4 by decide]
    have h0' : -μ ≠ 0 := neg_ne_zero.mpr h0
    have h4' : -μ ≠ 4 := fun h ↦ h4 (by rw [← neg_neg μ, h]; decide)
    rw [H.fourFamily_of_ne h0' h4', H.fourFamily_of_ne h0 h4, levelPart_neg]

/-- **`F` has the class sums of `h`**: `c*(F) = h`. -/
theorem cStar_fourComp (hk : Even k) (D : ℤ) : cStar 4 (H.fourComp hk).jc D = H.coeff D := by
  obtain ⟨v0, -, -, -, v4, -, -, -⟩ := zmod_eight_vals
  rw [CompData.cStar_jc, ← H.sum_levelPart D, sum_zmod_eight, sum_zmod_eight]
  have hb : ∀ μ : ZMod (2 * 4), μ ≠ 0 → μ ≠ 4 →
      (if (D + (μ.val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0 then (H.fourComp hk).b μ D else 0) =
        levelPart 4 H.coeff μ D := fun μ h0 h4 ↦ by
    show (if _ then H.fourFamily μ D else 0) = _
    rw [H.fourFamily_of_ne h0 h4]
    exact ite_levelPart _ μ D
  rw [hb 1 (by decide) (by decide), hb 2 (by decide) (by decide), hb 3 (by decide) (by decide),
    hb 5 (by decide) (by decide), hb 6 (by decide) (by decide), hb 7 (by decide) (by decide)]
  have hl4 : levelPart 4 H.coeff 4 = levelPart 4 H.coeff 0 :=
    levelPart_congr 4 H.coeff (by rw [v4, v0]; norm_num)
  have h04 : (if (D + ((0 : ZMod (2 * 4)).val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0 then
      (H.fourComp hk).b 0 D else 0) +
      (if (D + ((4 : ZMod (2 * 4)).val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0 then
      (H.fourComp hk).b 4 D else 0) = levelPart 4 H.coeff 0 D + levelPart 4 H.coeff 4 D := by
    show (if _ then H.fourFamily 0 D else 0) + (if _ then H.fourFamily 4 D else 0) = _
    rw [H.fourFamily_zero, H.fourFamily_four, hl4]
    have hiff : (D + ((4 : ZMod (2 * 4)).val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0 ↔
        (D + ((0 : ZMod (2 * 4)).val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0 := by
      rw [v4, v0]
      push_cast
      rw [show D + 16 = D + 1 * 16 by ring, Int.add_mul_emod_self_right, add_zero]
    rw [if_congr hiff rfl rfl]
    by_cases hc : (D + ((0 : ZMod (2 * 4)).val : ℤ) ^ 2) % (4 * ((4 : ℕ) : ℤ)) = 0
    · simp only [hc, ↓reduceIte]
      ring
    · have hl : levelPart 4 H.coeff 0 D = 0 := by
        unfold levelPart
        simp only [hc, ↓reduceIte]
      simp only [hc, ↓reduceIte, hl]
  linear_combination h04

/-- **The twisted sums of `F` are those of `h`**: both are `h((x + t)/16)`. -/
theorem twisted_fourComp (hk : Even k) (t : ℤ) (x : ℂ) (hx : 0 < x.im) :
    ∑ μ : ZMod (2 * 4), phase4N 4 (-t * (μ.val : ℤ) ^ 2) * (H.fourComp hk).comp μ x =
      ∑ μ : ZMod (2 * 4), phase4N 4 (-t * (μ.val : ℤ) ^ 2) * H.hComp μ x := by
  rw [← (H.fourComp hk).qser_cStar_add_div hx t, ← H.qser_add_div hx t]
  congr 1
  funext D
  exact H.cStar_fourComp hk D

theorem comp_zero_fourComp (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    (H.fourComp hk).comp 0 σ = H.frickeComp σ := by
  rw [H.frickeComp_eq_qser hk hσ]
  unfold CompData.comp
  show qser (H.fourFamily 0) _ = _
  rw [H.fourFamily_zero]

/-- **The relation at `a = 0`** holds by the choice of `F_0`. -/
theorem sum_sDefectOf_fourComp (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    ∑ μ : ZMod (2 * 4), sDefectOf 4 k (H.fourComp hk).comp σ μ = 0 := by
  have hx := im_neg_inv_pos_level hσ
  have h0 := (H.fourComp hk).qser_cStar_add_div hx 0
  simp only [Int.cast_zero, add_zero, neg_zero, zero_mul, phase4N_four_zero, one_mul] at h0
  rw [sum_sDefectOf, ← h0, H.comp_zero_fourComp hk hσ]
  have hq : qser (cStar 4 (H.fourComp hk).jc) = qser H.coeff := by
    congr 1
    funext D
    exact H.cStar_fourComp hk D
  rw [hq]
  unfold frickeComp
  have hC := sFactorLevel_ne_zero (N := 4) (k := k) hσ
  field_simp
  push_cast
  ring

/-- **The `S`-law of the family at index four.** -/
theorem sLaw_fourComp (hk : Even k) : (H.fourComp hk).SLaw k := by
  set F := H.fourComp hk
  have hG : ∀ μ, F.comp (-μ) = F.comp μ := F.comp_neg
  have hP : ∀ σ : ℂ, 0 < σ.im → ∀ μ₀, sqClassSum 4 (sDefectOf 4 k F.comp σ) μ₀ = 0 := by
    intro σ hσ μ₀
    have hX : ∀ μ, sDefectOf 4 k F.comp σ (-μ) = sDefectOf 4 k F.comp σ μ :=
      fun μ ↦ sDefectOf_neg hG σ μ
    have hU : ∀ a : ℤ, IsCoprime a (4 * ((4 : ℕ) : ℤ)) →
        ∑ μ : ZMod (2 * 4), phase4N 4 (-a * (μ.val : ℤ) ^ 2) * sDefectOf 4 k F.comp σ μ = 0 :=
      fun a ha ↦ (sum_phase4N_sDefectOf_eq (H.twisted_fourComp hk) ha hσ).trans
        (H.sum_phase4N_sDefect hk hσ a ha)
    obtain ⟨h0, h1, h2, h3⟩ := classSums_four hX hU (H.sum_sDefectOf_fourComp hk hσ)
    exact sqClassSum_four_eq_zero hX h0 h1 h2 h3 μ₀
  intro τ hτ μ
  exact sub_eq_zero.mp (sDefectOf_eq_zero sepProperty_four hk hG hP hτ μ)

end PlusCuspFormLevel


/-! ## The isomorphism at index four -/

variable {k : ℤ}

/-- `h ↦ φ ↦ h` is the identity at index four. -/
theorem toPlusCuspFormLevel_fourComp_coeff {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (hk : Even k)
    (H : PlusCuspFormLevel 4 k) :
    (toPlusCuspFormLevel 4 hkm hm ((H.fourComp hk).toJacobiForm (H.sLaw_fourComp hk))
      (fun _ hτ z ↦ (H.fourComp hk).hasSum_jacobiFun hτ z)
      (fun _ _ h ↦ (H.fourComp hk).jc_eq_zero h)).coeff = H.coeff := by
  funext D
  exact H.cStar_fourComp hk D

/-- **`φ ↦ h` is injective on `J^cusp_{k,4}`**, all of it. -/
theorem toFun_eq_of_cStar_eq_four (hk : Even k) (φ φ' : JacobiForm k 4) {c c' : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ'.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * ((4 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → c n r = 0)
    (hcusp' : ∀ n r : ℤ, 4 * ((4 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → c' n r = 0)
    (h : ∀ D : ℤ, cStar 4 c D = cStar 4 c' D) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = φ'.toFun τ z :=
  toFun_eq_of_cStar_eq_of_sep sepProperty_four hk φ φ' hc hc' hcusp hcusp' h hτ z

/-- **`φ ↦ h ↦ φ` is the identity on `J^cusp_{k,4}`.** -/
theorem toJacobiForm_toPlusCuspFormLevel_four {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (hk : Even k)
    (φ : JacobiForm k 4) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * ((4 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → c n r = 0) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    (((toPlusCuspFormLevel 4 hkm hm φ hc hcusp).fourComp hk).toJacobiForm
      ((toPlusCuspFormLevel 4 hkm hm φ hc hcusp).sLaw_fourComp hk)).toFun τ z = φ.toFun τ z := by
  set H := toPlusCuspFormLevel 4 hkm hm φ hc hcusp
  set F := H.fourComp hk
  refine toFun_eq_of_cStar_eq_four hk _ φ (fun _ hτ' z' ↦ F.hasSum_jacobiFun hτ' z') hc
    (fun _ _ h ↦ F.jc_eq_zero h) hcusp (fun D ↦ ?_) hτ z
  rw [H.cStar_fourComp hk D]
  rfl

/-- **The image at index four**: every `h ∈ S⁺_{k−½}(Γ₀(16))`, `k = 2m ≥ 4`, is `c*` of a Jacobi cusp
form of weight `k` and index `4`. With `toJacobiForm_toPlusCuspFormLevel_four`,
`J^cusp_{k,4} ≅ S⁺_{k−½}(Γ₀(16))`. -/
theorem exists_jacobiForm_of_plusCuspFormLevel_four {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    (hk : Even k) (H : PlusCuspFormLevel 4 k) :
    ∃ (φ : JacobiForm k 4) (c : ℤ → ℤ → ℂ)
      (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
        HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
          (φ.toFun τ z))
      (hcusp : ∀ n r : ℤ, 4 * ((4 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → c n r = 0),
      (toPlusCuspFormLevel 4 hkm hm φ hc hcusp).coeff = H.coeff :=
  ⟨_, _, _, _, toPlusCuspFormLevel_fourComp_coeff hkm hm hk H⟩

end TauTrack.Siegel.PlusSpace
