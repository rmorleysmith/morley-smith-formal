import TauTrack.CauchyDirichlet.Basic
import TauTrack.LatticeLadder.CubicSystem
import Mathlib.Tactic

/-!
# Formal Rankin–Cohen brackets on `q`-series and the third rung at `ρ`

For `f, g : R⟦X⟧` and `thetaD f = q · f'`, the formal `n`-th Rankin–Cohen bracket of weights
`(k, l)` is

  `rcBracket k l n f g = ∑_{r=0}^n (-1)^r · C(n + k - 1, n - r) · C(n + l - 1, r) · (θ^r f) · (θ^{n-r} g)`.

For `n = 1` this is `k · f · θg − l · θf · g` (`rcBracket_one`), satisfying antisymmetry and scaling
`[V_d f, V_d g]₁ = d · V_d [f, g]₁`.

Applied to the cubic CM ladder at `ρ` from `TauTrack.LatticeLadder.CubicSystem`:
with `a(x) = Θ_hex`, `G₀(x) = P(x³)³ / P(x)`, and `F₀(q) = q · G₀(q³) = ∑_{α ∈ 1 + 3ℤ[ω]} q^{N(α)}`,

  `[a(q³), F₀]₁ = q · P(q³)⁸ = η(3z)⁸ = F₃`

(`rcBracket_one_thetaHex_F0_eq_eta9Series`), a short derivation inside the cubic algebra of
`LatticeLadder/CubicSystem.lean` (from `thetaD_thetaHex` and `thetaHex_sq`). It identifies `η(3z)⁸` as a bracket of
two weight-one theta series; it does not reprove `rung_three` (`LatticeLadder/AtRhoRungThree.lean`), which identifies
`η(3z)⁸` with the lattice sum `Σ_{α ∈ 1 + 3ℤ[ω]} α³ q^{N(α)}`, and the corollary
`two_mul_coeff_rcBracket_eq_rung_three` uses `rung_three`.

The brackets are Rankin's (1956) and Cohen's (1975); `a`, `b`, `c` and their identities are those of
J. M. Borwein, P. B. Borwein and F. G. Garvan. No novelty is claimed.
-/

open PowerSeries Finset

namespace TauTrack.CauchyDirichlet

section Bracket

variable {R : Type*} [CommRing R]

/-- Euler derivation `θ f = q · f'` on `R⟦X⟧`. -/
noncomputable def thetaD (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => (n : R) * coeff n f

@[simp] theorem coeff_thetaD (n : ℕ) (f : R⟦X⟧) :
    coeff n (thetaD f) = (n : R) * coeff n f := coeff_mk _ _

theorem thetaD_eq_S56 (f : ℤ⟦X⟧) : thetaD f = TauTrack.LatticeLadder.thetaD f := by
  ext n; simp [TauTrack.LatticeLadder.coeff_thetaD]

@[simp] theorem thetaD_zero : thetaD (0 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp] theorem thetaD_one : thetaD (1 : R⟦X⟧) = 0 := by
  ext n
  cases n <;> simp

@[simp] theorem thetaD_X : thetaD (X : R⟦X⟧) = X := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [coeff_X, hn]

theorem thetaD_add (f g : R⟦X⟧) : thetaD (f + g) = thetaD f + thetaD g := by
  ext n; simp [mul_add]

theorem thetaD_sub (f g : R⟦X⟧) : thetaD (f - g) = thetaD f - thetaD g := by
  ext n; simp [mul_sub]

theorem thetaD_smul (c : R) (f : R⟦X⟧) : thetaD (c • f) = c • thetaD f := by
  ext n; simp; ring

theorem thetaD_mul (f g : R⟦X⟧) : thetaD (f * g) = thetaD f * g + f * thetaD g := by
  ext n
  rw [coeff_thetaD, map_add, coeff_mul, coeff_mul, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  rw [coeff_thetaD, coeff_thetaD, ← hp']
  push_cast
  ring

theorem V_smul (d : ℕ) (c : R) (f : R⟦X⟧) : V d (c • f) = c • V d f := by
  ext n
  simp only [coeff_V, coeff_smul, smul_eq_mul]
  split_ifs <;> simp

/-- `θ (V_d f) = d · V_d (θ f)`. -/
theorem thetaD_V {d : ℕ} (hd : d ≠ 0) (f : R⟦X⟧) :
    thetaD (V d f) = (d : R) • V d (thetaD f) := by
  ext n
  rw [coeff_thetaD, coeff_V, coeff_smul, coeff_V, smul_eq_mul]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      coeff_thetaD]
    push_cast
    ring
  · simp [h]

/-- Formal `n`-th Rankin–Cohen bracket of weights `(k, l)` on `R⟦X⟧`. -/
noncomputable def rcBracket (k l n : ℕ) (f g : R⟦X⟧) : R⟦X⟧ :=
  ∑ r ∈ Finset.range (n + 1),
    ((((-1 : ℤ) ^ r * ((n + k - 1).choose (n - r) * (n + l - 1).choose r : ℕ) : ℤ) : R) •
      ((thetaD^[r] f) * (thetaD^[n - r] g)))

theorem rcBracket_zero (k l : ℕ) (f g : R⟦X⟧) : rcBracket k l 0 f g = f * g := by
  simp [rcBracket]

theorem rcBracket_one (k l : ℕ) (f g : R⟦X⟧) :
    rcBracket k l 1 f g = (k : R) • (f * thetaD g) - (l : R) • (thetaD f * g) := by
  rw [rcBracket, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg, neg_smul]

theorem rcBracket_one_antisymm (k l : ℕ) (f g : R⟦X⟧) :
    rcBracket l k 1 g f = -rcBracket k l 1 f g := by
  rw [rcBracket_one, rcBracket_one]
  ext n
  simp [mul_comm, sub_eq_add_neg]

theorem rcBracket_one_self (k : ℕ) (f : R⟦X⟧) : rcBracket k k 1 f f = 0 := by
  rw [rcBracket_one, mul_comm (thetaD f) f, sub_self]

theorem rcBracket_one_V (k l : ℕ) {d : ℕ} (hd : d ≠ 0) (f g : R⟦X⟧) :
    rcBracket k l 1 (V d f) (V d g) = (d : R) • V d (rcBracket k l 1 f g) := by
  rw [rcBracket_one, rcBracket_one, thetaD_V hd, thetaD_V hd]
  have hsub : V d ((k : R) • (f * thetaD g) - (l : R) • (thetaD f * g)) =
      (k : R) • (V d f * V d (thetaD g)) - (l : R) • (V d (thetaD f) * V d g) := by
    rw [V_eq_expand hd, map_sub]
    simp_rw [← V_eq_expand hd, V_smul, V_mul hd]
  rw [hsub]
  ext n
  simp [smul_eq_mul]
  ring

end Bracket

/-! ## The third rung at `ρ`: `[a(q³), F₀]₁ = η(3z)⁸ = F₃` -/

section CMLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.LatticeLadder

private theorem three_ne : (3 : ℕ) ≠ 0 := by norm_num

private noncomputable abbrev P := pentagonalSeries ℤ
private noncomputable abbrev P₃ := expand 3 three_ne (pentagonalSeries ℤ)
private noncomputable abbrev Θ := thetaHex
private noncomputable abbrev S := sigmaS
private noncomputable abbrev S₃ := expand 3 three_ne sigmaS

/-- The pentagonal series is a unit in `ℤ⟦X⟧` since its constant term is `1`. -/
theorem pentagonalSeries_isUnit : IsUnit P :=
  isUnit_iff_constantCoeff.mpr (by rw [TauTrack.LatticeLadder.constantCoeff_pent]; exact isUnit_one)

/-- `G₀(x) = P(x³)³ / P(x)` in `ℤ⟦X⟧`. -/
noncomputable def G0Series : ℤ⟦X⟧ :=
  P₃ ^ 3 * ((pentagonalSeries_isUnit.unit⁻¹ : Units ℤ⟦X⟧) : ℤ⟦X⟧)

/-- `F₀(q) = q · G₀(q³) = ∑_{α ∈ 1 + 3ℤ[ω]} q^{N(α)}`. -/
noncomputable def F0Series : ℤ⟦X⟧ :=
  X * V 3 G0Series

theorem G0Series_mul_pent : G0Series * P = P₃ ^ 3 := by
  calc G0Series * P
      = P₃ ^ 3 * (((pentagonalSeries_isUnit.unit⁻¹ : Units ℤ⟦X⟧) : ℤ⟦X⟧) *
          (pentagonalSeries_isUnit.unit : ℤ⟦X⟧)) := by rw [G0Series, mul_assoc]; rfl
    _ = P₃ ^ 3 * 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = P₃ ^ 3 := mul_one _

theorem thetaD_G0Series_mul_pent : thetaD G0Series * P = P₃ ^ 3 * (S - 9 * S₃) := by
  have hd := congrArg thetaD G0Series_mul_pent
  have hp : thetaD P = -(P * S) := by rw [thetaD_eq_S56]; exact thetaD_pent'
  have hp3 : thetaD P₃ = -(3 * (P₃ * S₃)) := by rw [thetaD_eq_S56]; exact thetaD_pent_three'
  have hc : thetaD (P₃ ^ 3) = 3 * P₃ ^ 2 * thetaD P₃ := by
    rw [pow_three, thetaD_mul, thetaD_mul]
    ring
  rw [thetaD_mul, hp, hc, hp3] at hd
  linear_combination hd + S * G0Series_mul_pent

/-- In the `x = q³` variable, the weight-`(1, 1)` bracket shifts to
`a(x)·G₀(x) + 3·(a(x)·θG₀(x) − θa(x)·G₀(x)) = P(x)⁸`. -/
theorem rcBracket_thetaHex_G0_x :
    Θ * G0Series + 3 * (Θ * thetaD G0Series - thetaD Θ * G0Series) = P ^ 8 := by
  have h4 : (4 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have h0 := congrArg (constantCoeff (R := ℤ)) h
    have hc4 : (4 : ℤ⟦X⟧) = C 4 := rfl
    rw [hc4, constantCoeff_C, map_zero] at h0
    omega
  have hne : (4 * P * P₃ ^ 3 : ℤ⟦X⟧) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 pentagonalSeries_ne_zero)
      (pow_ne_zero 3 (expand_ne_zero_pent 3 three_ne))
  refine mul_left_cancel₀ hne ?_
  have hDa : 12 * thetaD Θ * P₃ ^ 3 = Θ * (1 - 24 * S) * P₃ ^ 3 + 3 * Θ ^ 3 * P₃ ^ 3 - 4 * P ^ 9 := by
    simpa [thetaD_eq_S56] using thetaD_thetaHex
  have hA : Θ ^ 2 = 1 + 12 * S - 36 * S₃ := thetaHex_sq
  have hG := G0Series_mul_pent
  have hdG := thetaD_G0Series_mul_pent
  linear_combination (4 * Θ * P₃ ^ 3 - 12 * P₃ ^ 3 * thetaD Θ) * hG +
    12 * Θ * P₃ ^ 3 * hdG - P₃ ^ 3 * hDa - 3 * Θ * P₃ ^ 6 * hA

/-- **The first Rankin–Cohen bracket `[a(q³), F₀]₁` equals `η(3z)⁸ = q · P(q³)⁸`.** -/
theorem rcBracket_one_thetaHex_F0_eq_eta9Series :
    rcBracket 1 1 1 (V 3 Θ) F0Series = eta9Series := by
  have hV3 : ∀ f : ℤ⟦X⟧, V 3 f = expand 3 three_ne f :=
    fun f => V_eq_expand three_ne f
  have hrc : rcBracket 1 1 1 (V 3 Θ) F0Series =
      V 3 Θ * thetaD F0Series - thetaD (V 3 Θ) * F0Series := by
    rw [rcBracket_one]
    ext n; simp
  have hdF0 : thetaD F0Series = X * V 3 G0Series + X * (3 * V 3 (thetaD G0Series)) := by
    rw [F0Series, thetaD_mul, thetaD_X, thetaD_V three_ne G0Series]
    exact congrArg (X * V 3 G0Series + ·) (congrArg (X * ·) (by ext n; simp))
  have hdTh : thetaD (V 3 Θ) = 3 * V 3 (thetaD Θ) := by
    rw [thetaD_V three_ne Θ]
    ext n; simp
  rw [hrc, hdF0, hdTh, F0Series]
  have hP8 := congrArg (V 3) rcBracket_thetaHex_G0_x
  simp only [hV3, map_add, map_sub, map_mul, map_pow, map_ofNat] at hP8
  simp only [← hV3] at hP8
  have e : V 3 Θ * (X * V 3 G0Series + X * (3 * V 3 (thetaD G0Series))) -
      3 * V 3 (thetaD Θ) * (X * V 3 G0Series) =
      X * (V 3 Θ * V 3 G0Series + 3 * (V 3 Θ * V 3 (thetaD G0Series) - V 3 (thetaD Θ) * V 3 G0Series)) := by
    ring
  rw [e, hP8, eta9Series, ← hV3]

/-- Coefficient-wise corollary: twice the `N`-th coefficient of `[a(q³), F₀]₁` is `rung 3 N`. -/
theorem two_mul_coeff_rcBracket_eq_rung_three (N : ℕ) :
    2 * coeff N (rcBracket 1 1 1 (V 3 Θ) F0Series) = rung 3 N := by
  rw [rcBracket_one_thetaHex_F0_eq_eta9Series, rung_three]

end CMLadder

end TauTrack.CauchyDirichlet
