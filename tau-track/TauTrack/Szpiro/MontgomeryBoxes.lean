module

public import TauTrack.Szpiro.MontgomeryLattice
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Montgomery's theorem: the six-term inequality away from `ρ + 1`

This file proves `SixTermFar` (`sixTermFar`), the last input of
`TauTrack.Szpiro.MontgomeryLattice`. With it, Montgomery's theorem (Montgomery 1988, *Minimal
theta functions*: the hexagonal lattice minimises `Θ(t)` among lattices of covolume one, for every
`t > 0`) holds with no named input (`montgomeryThetaMinimal`), and so do the
Rankin–Cassels–Ennola–Diananda minimum of the Epstein zeta function at `ρ`
(`epsteinMinimalAtRho`) and the maximum of `y⁶|Δ(τ)|` at `ρ` from the Kronecker limit formula
(`im_pow_six_mul_norm_discriminant_max`); `Szpiro/MontgomeryDeligne.lean` of the workshop
repository (morley-smith-workshop) adds the value at `ρ` (`im_pow_six_mul_norm_discriminant_le_rho`)
and Deligne's minimum of the stable Faltings height at `27a3` (`stableFaltingsHeight_E27Q_minimal`).

The domain of `SixTermFar` is the compact set of `(x, y)` with `0 ≤ x ≤ 1/2`, `x² + y² ≥ 1`,
`√3/2 ≤ y < 131/100` and `(1 − x)²/y + y − 2/√3 > 7/20`. It is covered by 85 boxes (19 lemmas
`sixTermFar_part*` and a case tree in `sixTermFar`; 9 further boxes lie in the region
`sixTerm_one_near` treats and 3 miss the domain). On a box `[x₀, x₁] × [y_e, y₁]`
(`sixTerm_box`) each of the three exponents is bounded below at one corner, since
`1/y`, `x²/y + y` and `(1 − x)²/y + y` are monotone in `x` and monotone or convex in `y`
(`div_add_le_of_ends`); `exp` is bounded below by `(1 + z + z²/2 + z³/6)⁴` at `z = W/4`
(`cub_pow_four_le_exp`), and the quadratic `(21/40)(π/y)((y − √3/2)² + (x − 1/2)²)` above. Each box
is then one rational inequality, checked by `norm_num`, with `π` between `3.141592` and `3.141593`
and `√3` between `1.7320508` and `1.7320509`. The smallest ratio of the two sides, `1.457`, is at
`τ = i`. The cover is produced by bisection with exact rational arithmetic
(numerical witness: section 7b of `scripts/numerics/szpiro_montgomery_lattice.py`).
-/

@[expose] public section

open UpperHalfPlane
open scoped Real

namespace TauTrack.Szpiro

/-! ### Bounds on one box -/

/-- The cubic Taylor polynomial of `exp`. -/
noncomputable def cub (z : ℝ) : ℝ := 1 + z + z ^ 2 / 2 + z ^ 3 / 6

/-- `e^W ≥ (1 + z + z²/2 + z³/6)⁴` at `z = W/4`, when the base is nonnegative. -/
theorem cub_pow_four_le_exp {W : ℝ} (h : 0 ≤ cub (W / 4)) : cub (W / 4) ^ 4 ≤ Real.exp W := by
  have h1 : cub (W / 4) ≤ Real.exp (W / 4) := cubic_le_exp (W / 4)
  calc cub (W / 4) ^ 4 ≤ Real.exp (W / 4) ^ 4 := pow_le_pow_left₀ h h1 4
    _ = Real.exp W := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- `√3 > 1.7320508`. -/
theorem sqrt_three_gt_d7 : (1.7320508 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- `√3 < 1.7320509`. -/
theorem sqrt_three_lt_d7 : √3 < (1.7320509 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `2/√3 ≥ 1.1547004`. -/
theorem two_div_sqrt_three_ge : (1.1547004 : ℝ) ≤ 2 / √3 := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sqrt_three_lt_d7]

/-- **Convexity of `y ↦ A/y + y`** on `[a, b] ⊂ (0, ∞)`: a bound at both ends holds between. -/
theorem div_add_le_of_ends {A K a b y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b)
    (h1 : A / a + a ≤ K) (h2 : A / b + b ≤ K) : A / y + y ≤ K := by
  have hy : 0 < y := ha.trans_le hay
  have hb : 0 < b := hy.trans_le hyb
  have e1 : A + a ^ 2 ≤ K * a := by
    have : A / a ≤ K - a := by linarith
    rw [div_le_iff₀ ha] at this; nlinarith
  have e2 : A + b ^ 2 ≤ K * b := by
    have : A / b ≤ K - b := by linarith
    rw [div_le_iff₀ hb] at this; nlinarith
  have key : A + y ^ 2 ≤ K * y := by
    rcases eq_or_lt_of_le (hay.trans hyb) with hab | hab
    · have : y = a := le_antisymm (hab ▸ hyb) hay
      rw [this]; exact e1
    · have hid : (b - a) * (A + y ^ 2 - K * y) = (b - y) * (A + a ^ 2 - K * a) +
          (y - a) * (A + b ^ 2 - K * b) + (b - a) * ((y - a) * (y - b)) := by ring
      have t1 : (b - y) * (A + a ^ 2 - K * a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have t2 : (y - a) * (A + b ^ 2 - K * b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have t3 : (b - a) * ((y - a) * (y - b)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      by_contra hcon
      replace hcon := not_le.1 hcon
      have := mul_pos (sub_pos.2 hab) (by linarith : 0 < A + y ^ 2 - K * y)
      linarith
  have : A / y ≤ K - y := by rw [div_le_iff₀ hy]; nlinarith
  linarith

/-- The first exponent `π(2/√3 − 1/y)` on `y ≥ y_e`. -/
theorem box_w1 {y ye W1 : ℝ} (hye0 : 0 < ye) (hc : ye ≤ y)
    (hW1a : W1 ≤ 3.141592 * (1.1547004 - 1 / ye)) (hW1b : W1 ≤ 3.141593 * (1.1547004 - 1 / ye)) :
    W1 ≤ π * (2 / √3 - 1 / y) := by
  have hpl := Real.pi_gt_d6
  have hph := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hcl := two_div_sqrt_three_ge
  have hd1 : 1.1547004 - 1 / ye ≤ 2 / √3 - 1 / y := by
    have : 1 / y ≤ 1 / ye := one_div_le_one_div_of_le hye0 hc
    linarith
  have : W1 ≤ π * (1.1547004 - 1 / ye) := by
    rcases le_total 0 (1.1547004 - 1 / ye : ℝ) with hs | hs
    · nlinarith [mul_nonneg (sub_nonneg.2 hpl.le) hs]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hph.le) hs]
  nlinarith [mul_le_mul_of_nonneg_left hd1 hpi.le]

/-- `−πb ≥ W` from `b ≤ B` and `W ≤ −πB` at both ends of the bracket for `π`. -/
theorem box_neg {b B W : ℝ} (hb : b ≤ B) (hWa : W ≤ -(3.141592 * B))
    (hWb : W ≤ -(3.141593 * B)) : W ≤ -(π * b) := by
  have hpl := Real.pi_gt_d6
  have hph := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have : W ≤ -(π * B) := by
    rcases le_total 0 B with hs | hs
    · nlinarith [mul_nonneg (sub_nonneg.2 hph.le) hs]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hpl.le) hs]
  nlinarith [mul_le_mul_of_nonneg_left hb hpi.le]

/-- `x²/y + y − 2/√3` at the corner `(x₁, y₁)`. -/
theorem box_b2 {x y x1 y1 B2 : ℝ} (hx : 0 ≤ x) (hb : x ≤ x1) (h1 : x1 ≤ 1 / 2)
    (hy : 0.86 ≤ y) (hd : y ≤ y1) (hB2 : x1 ^ 2 / y1 + y1 - 1.1547004 ≤ B2) :
    x ^ 2 / y + y - 2 / √3 ≤ B2 := by
  have hcl := two_div_sqrt_three_ge
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y1 := by linarith
  have e1 : x ^ 2 / y ≤ x1 ^ 2 / y :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hb 2) hy0.le
  have e2 : x1 ^ 2 / y - x1 ^ 2 / y1 ≤ y1 - y := by
    rw [div_sub_div _ _ hy0.ne' hy1.ne', div_le_iff₀ (by positivity)]
    have : x1 ^ 2 ≤ y * y1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 this)]
  linarith

/-- `(1 − x)²/y + y − 2/√3` at `x₀`, by convexity in `y`. -/
theorem box_b3 {x y x0 ye y1 B3 : ℝ} (ha : x0 ≤ x) (hx1 : x ≤ 1) (hye0 : 0 < ye) (hc : ye ≤ y)
    (hd : y ≤ y1) (hB3a : (1 - x0) ^ 2 / ye + ye - 1.1547004 ≤ B3)
    (hB3b : (1 - x0) ^ 2 / y1 + y1 - 1.1547004 ≤ B3) :
    (1 - x) ^ 2 / y + y - 2 / √3 ≤ B3 := by
  have hcl := two_div_sqrt_three_ge
  have hy0 : 0 < y := hye0.trans_le hc
  have e1 : (1 - x) ^ 2 / y ≤ (1 - x0) ^ 2 / y :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hy0.le
  have f1 : (1 - x0) ^ 2 / ye + ye ≤ B3 + 1.1547004 := by linarith
  have f2 : (1 - x0) ^ 2 / y1 + y1 ≤ B3 + 1.1547004 := by linarith
  have e2 := div_add_le_of_ends hye0 hc hd f1 f2
  linarith

/-- The quadratic side at `x₀`, by convexity in `y`. -/
theorem box_quad {x y x0 ye y1 M : ℝ} (ha : x0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hye0 : 0 < ye) (hc : ye ≤ y) (hd : y ≤ y1) (hMa : (1 - x0 + x0 ^ 2) / ye + ye ≤ M)
    (hMb : (1 - x0 + x0 ^ 2) / y1 + y1 ≤ M) :
    21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
      21 / 40 * 3.141593 * (M - 1.7320508) := by
  have hy : 0 < y := hye0.trans_le hc
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hph := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hr := sqrt_three_gt_d7
  have iQ : (y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2 = y * ((1 - x + x ^ 2) / y + y - √3) := by
    field_simp
    linear_combination h3
  have hT0 : 0 ≤ (1 - x + x ^ 2) / y + y - √3 := by
    have : 0 ≤ y * ((1 - x + x ^ 2) / y + y - √3) := by rw [← iQ]; positivity
    by_contra hneg
    have := mul_neg_of_pos_of_neg hy (not_le.1 hneg)
    linarith
  have hT : (1 - x + x ^ 2) / y + y ≤ M := by
    have e1 : (1 - x + x ^ 2) / y ≤ (1 - x0 + x0 ^ 2) / y :=
      div_le_div_of_nonneg_right (by nlinarith) hy.le
    have e2 := div_add_le_of_ends hye0 hc hd hMa hMb
    linarith
  rw [iQ]
  have e : 21 / 40 * (π / y) * (y * ((1 - x + x ^ 2) / y + y - √3)) =
      21 / 40 * π * ((1 - x + x ^ 2) / y + y - √3) := by field_simp
  rw [e]
  have := mul_le_mul hph.le (by linarith : (1 - x + x ^ 2) / y + y - √3 ≤ M - 1.7320508)
    hT0 (by norm_num)
  nlinarith

/-- The six-term inequality at `t = 1` at the point `(x, y)`. -/
def SixTermAt (x y : ℝ) : Prop :=
  21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
    2 * Real.exp (π * (2 / √3 - 1 / y)) + 2 * Real.exp (-(π * (x ^ 2 / y + y - 2 / √3))) +
      2 * Real.exp (-(π * ((1 - x) ^ 2 / y + y - 2 / √3))) - 6

/-- **One box** `[x₀, x₁] × [y_e, y₁]`: corner bounds for the three exponents and the quadratic,
and one rational inequality between them. -/
theorem sixTerm_box {x y : ℝ} (x0 x1 ye y1 B2 B3 M W1 W2 W3 : ℝ)
    (ha : x0 ≤ x) (hb : x ≤ x1) (hc : ye ≤ y) (hd : y ≤ y1)
    (hnum : 0 ≤ x0 ∧ x1 ≤ 1 / 2 ∧ 0.86 ≤ ye ∧
      x1 ^ 2 / y1 + y1 - 1.1547004 ≤ B2 ∧
      (1 - x0) ^ 2 / ye + ye - 1.1547004 ≤ B3 ∧ (1 - x0) ^ 2 / y1 + y1 - 1.1547004 ≤ B3 ∧
      (1 - x0 + x0 ^ 2) / ye + ye ≤ M ∧ (1 - x0 + x0 ^ 2) / y1 + y1 ≤ M ∧
      W1 ≤ 3.141592 * (1.1547004 - 1 / ye) ∧ W1 ≤ 3.141593 * (1.1547004 - 1 / ye) ∧
      W2 ≤ -(3.141592 * B2) ∧ W2 ≤ -(3.141593 * B2) ∧
      W3 ≤ -(3.141592 * B3) ∧ W3 ≤ -(3.141593 * B3) ∧
      0 ≤ cub (W1 / 4) ∧ 0 ≤ cub (W2 / 4) ∧ 0 ≤ cub (W3 / 4) ∧
      21 / 40 * 3.141593 * (M - 1.7320508) ≤
        2 * (cub (W1 / 4) ^ 4 + cub (W2 / 4) ^ 4 + cub (W3 / 4) ^ 4 - 3)) :
    SixTermAt x y := by
  obtain ⟨h0, h1, hye, hB2, hB3a, hB3b, hMa, hMb, hW1a, hW1b, hW2a, hW2b, hW3a, hW3b,
    hP1, hP2, hP3, hcert⟩ := hnum
  have hye0 : (0 : ℝ) < ye := by linarith only [hye]
  have hx : 0 ≤ x := h0.trans ha
  have hw1 := box_w1 hye0 hc hW1a hW1b
  have hw2 := box_neg (box_b2 hx hb h1 (by linarith only [hye, hc]) hd hB2) hW2a hW2b
  have hw3 := box_neg (box_b3 ha (by linarith only [hb, h1]) hye0 hc hd hB3a hB3b) hW3a hW3b
  have hL := box_quad ha (by linarith only [hb, h1]) hye0 hc hd hMa hMb
  have k1 := (cub_pow_four_le_exp hP1).trans (Real.exp_le_exp.2 hw1)
  have k2 := (cub_pow_four_le_exp hP2).trans (Real.exp_le_exp.2 hw2)
  have k3 := (cub_pow_four_le_exp hP3).trans (Real.exp_le_exp.2 hw3)
  unfold SixTermAt
  linarith only [hL, hcert, k1, k2, k3]

/-- A box inside `(1 − x)²/y + y − 2/√3 ≤ 7/20` misses the domain of `SixTermFar`. -/
theorem box_near {x y x0 ye y1 B3 : ℝ} (ha : x0 ≤ x) (hx1 : x ≤ 1 / 2) (hc : ye ≤ y)
    (hd : y ≤ y1)
    (hnum : 0 < ye ∧ (1 - x0) ^ 2 / ye + ye - 1.1547004 ≤ B3 ∧
      (1 - x0) ^ 2 / y1 + y1 - 1.1547004 ≤ B3 ∧ B3 ≤ 7 / 20)
    (hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) : False := by
  obtain ⟨h0, h1, h2, h3⟩ := hnum
  have := box_b3 ha (by linarith) h0 hc hd h1 h2
  linarith

/-- A box below the arc `x² + y² = 1` misses the domain. -/
theorem box_empty {x y x1 y1 : ℝ} (hx : 0 ≤ x) (hb : x ≤ x1) (hy : 0 < y) (hd : y ≤ y1)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (hnum : x1 ^ 2 + y1 ^ 2 < 1) : False := by
  nlinarith [mul_le_mul hb hb hx (hx.trans hb), mul_le_mul hd hd hy.le (hy.le.trans hd)]

/-- On the domain, `y ≥ y_e` whenever `y_e² ≤ 1 − x₁²` (the arc). -/
theorem box_ye {x y x1 ye : ℝ} (hx : 0 ≤ x) (hb : x ≤ x1) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (hnum : 0 ≤ ye ∧ ye ^ 2 ≤ 1 - x1 ^ 2) : ye ≤ y := by
  obtain ⟨h0, h1⟩ := hnum
  have : x ^ 2 ≤ x1 ^ 2 := pow_le_pow_left₀ hx hb 2
  exact (pow_le_pow_iff_left₀ h0 hy.le two_ne_zero).1 (by linarith)

/-! ### The cover -/

theorem sixTermFar_part0 {x y : ℝ} (ha : 0 ≤ x) (hb : x ≤ 0.03125) (_hc : 0.9725 ≤ y)
    (hd : y ≤ 1.02875) (hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.000625 with h | h
  · replace hd : y ≤ 1.000625 := h
    exact sixTerm_box 0 0.03125 0.999511 1.000625 (-0.153099) 0.8453
      2.000001 0.484468 0.480974 (-2.655589) ha hb
      (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
  · replace hc : 1.000625 ≤ y := h.le
    rcases le_or_gt x 0.015625 with h | h
    · replace hb : x ≤ 0.015625 := h
      rcases le_or_gt y 1.0146875 with h | h
      · replace hd : y ≤ 1.0146875 := h
        exact sixTerm_box 0 0.015625 1.000625 1.0146875 (-0.139772) 0.845513
          2.000213 0.487967 0.439106 (-2.656258) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.0146875 ≤ y := h.le
        exact sixTerm_box 0 0.015625 1.0146875 1.02875 (-0.125713) 0.846104
          2.000804 0.531479 0.394938 (-2.658115) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.015625 ≤ x := h.le
      rcases le_or_gt y 1.0146875 with h | h
      · replace hd : y ≤ 1.0146875 := h
        exact sixTerm_box 0.015625 0.03125 1.000625 1.0146875 (-0.13905) 0.814956
          1.985055 0.487967 0.436838 (-2.560261) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.0146875 ≤ y := h.le
        exact sixTerm_box 0.015625 0.03125 1.0146875 1.02875 (-0.125001) 0.815964
          1.985853 0.531479 0.392702 (-2.563427) ha hb
          hc hd (by norm_num [cub])

theorem sixTermFar_part1 {x y : ℝ} (ha : 0.03125 ≤ x) (hb : x ≤ 0.0625) (_hc : 0.9725 ≤ y)
    (hd : y ≤ 1.02875) (hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.000625 with h | h
  · replace hd : y ≤ 1.000625 := h
    exact sixTerm_box 0.03125 0.0625 0.998044 1.000625 (-0.150171) 0.783815
      1.969746 0.479848 0.471776 (-2.462428) ha hb
      (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
  · replace hc : 1.000625 ≤ y := h.le
    rcases le_or_gt x 0.046875 with h | h
    · replace hb : x ≤ 0.046875 := h
      rcases le_or_gt y 1.0146875 with h | h
      · replace hd : y ≤ 1.0146875 := h
        exact sixTerm_box 0.03125 0.046875 1.000625 1.0146875 (-0.137847) 0.78488
          1.970378 0.487967 0.433059 (-2.465774) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.0146875 ≤ y := h.le
        exact sixTerm_box 0.03125 0.046875 1.0146875 1.02875 (-0.123814) 0.786299
          1.971377 0.531479 0.388973 (-2.470232) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.046875 ≤ x := h.le
      exact sixTerm_box 0.046875 0.0625 1.000625 1.02875 (-0.122153) 0.757109
        1.957375 0.487967 0.383754 (-2.378529) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part2 {x y : ℝ} (ha : 0 ≤ x) (hb : x ≤ 0.0625) (hc : 1.02875 ≤ y)
    (hd : y ≤ 1.085) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.03125 with h | h
  · replace hb : x ≤ 0.03125 := h
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      rcases le_or_gt x 0.015625 with h | h
      · replace hb : x ≤ 0.015625 := h
        rcases le_or_gt y 1.0428125 with h | h
        · replace hd : y ≤ 1.0428125 := h
          exact sixTerm_box 0 0.015625 1.02875 1.0428125 (-0.111653) 0.847058
            2.001758 0.573802 0.350768 (-2.661112) ha hb
            hc hd (by norm_num [cub])
        · replace hc : 1.0428125 ≤ y := h.le
          exact sixTerm_box 0 0.015625 1.0428125 1.056875 (-0.097594) 0.848361
            2.003061 0.614983 0.3066 (-2.665205) ha hb
            hc hd (by norm_num [cub])
      · replace ha : 0.015625 ≤ x := h.le
        rcases le_or_gt y 1.0428125 with h | h
        · replace hd : y ≤ 1.0428125 := h
          exact sixTerm_box 0.015625 0.03125 1.02875 1.0428125 (-0.110951) 0.817325
            1.987009 0.573802 0.348562 (-2.567703) ha hb
            hc hd (by norm_num [cub])
        · replace hc : 1.0428125 ≤ y := h.le
          exact sixTerm_box 0.015625 0.03125 1.0428125 1.056875 (-0.096901) 0.819023
            1.988508 0.614983 0.304423 (-2.573037) ha hb
            hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0 0.03125 1.056875 1.085 (-0.0688) 0.851959
        2.006659 0.655068 0.216141 (-2.676509) ha hb
        hc hd (by norm_num [cub])
  · replace ha : 0.03125 ≤ x := h.le
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      rcases le_or_gt x 0.046875 with h | h
      · replace hb : x ≤ 0.046875 := h
        exact sixTerm_box 0.03125 0.046875 1.02875 1.056875 (-0.095746) 0.790148
          1.974417 0.573802 0.300794 (-2.482324) ha hb
          hc hd (by norm_num [cub])
      · replace ha : 0.046875 ≤ x := h.le
        exact sixTerm_box 0.046875 0.0625 1.02875 1.056875 (-0.094129) 0.761735
          1.960788 0.573802 0.295714 (-2.393062) ha hb
          hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.03125 0.0625 1.056875 1.085 (-0.0661) 0.795255
        1.978758 0.655068 0.207659 (-2.498368) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part3 {x y : ℝ} (ha : 0.0625 ≤ x) (hb : x ≤ 0.125) (_hc : 0.9725 ≤ y)
    (hd : y ≤ 1.02875) (hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.09375 with h | h
  · replace hb : x ≤ 0.09375 := h
    rcases le_or_gt y 1.000625 with h | h
    · replace hd : y ≤ 1.000625 := h
      exact sixTerm_box 0.0625 0.09375 0.995595 1.000625 (-0.145291) 0.724282
        1.941444 0.472105 0.456445 (-2.2754) ha hb
        (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
    · replace hc : 1.000625 ≤ y := h.le
      rcases le_or_gt x 0.078125 with h | h
      · replace hb : x ≤ 0.078125 := h
        exact sixTerm_box 0.0625 0.078125 1.000625 1.02875 (-0.120017) 0.728394
          1.943848 0.487967 0.377044 (-2.288318) ha hb
          hc hd (by norm_num [cub])
      · replace ha : 0.078125 ≤ x := h.le
        exact sixTerm_box 0.078125 0.09375 1.000625 1.02875 (-0.117406) 0.700153
          1.930795 0.487967 0.368841 (-2.199596) ha hb
          hc hd (by norm_num [cub])
  · replace ha : 0.09375 ≤ x := h.le
    rcases le_or_gt y 1.000625 with h | h
    · replace hd : y ≤ 1.000625 := h
      exact sixTerm_box 0.09375 0.125 0.992156 1.000625 (-0.13846) 0.666701
        1.915093 0.461168 0.434984 (-2.094504) ha hb
        (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
    · replace hc : 1.000625 ≤ y := h.le
      exact sixTerm_box 0.09375 0.125 1.000625 1.02875 (-0.110762) 0.672387
        1.918217 0.487967 0.347969 (-2.112367) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part4 {x y : ℝ} (ha : 0.0625 ≤ x) (hb : x ≤ 0.125) (hc : 1.02875 ≤ y)
    (hd : y ≤ 1.085) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.09375 with h | h
  · replace hb : x ≤ 0.09375 := h
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      exact sixTerm_box 0.0625 0.09375 1.02875 1.056875 (-0.089509) 0.733784
        1.947621 0.573802 0.2812 (-2.305251) ha hb
        hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.0625 0.09375 1.056875 1.085 (-0.061599) 0.740352
        1.952656 0.655068 0.193518 (-2.325885) ha hb
        hc hd (by norm_num [cub])
  · replace ha : 0.09375 ≤ x := h.le
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      exact sixTerm_box 0.09375 0.125 1.02875 1.056875 (-0.083041) 0.679267
        1.922672 0.573802 0.26088 (-2.133981) ha hb
        hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.09375 0.125 1.056875 1.085 (-0.055299) 0.687249
        1.928354 0.655068 0.173726 (-2.159057) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part5 {x y : ℝ} (_ha : 0.125 ≤ x) (hb : x ≤ 0.25) (_hc : 0.86 ≤ y)
    (hd : y ≤ 0.9725) (hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.1875 with h | h
  · replace hb : x ≤ 0.1875 := h
    exact (box_empty hx hb hy hd hn (by norm_num)).elim
  · replace ha : 0.1875 ≤ x := h.le
    exact sixTerm_box 0.1875 0.25 0.968245 0.9725 (-0.117933) 0.496624
      1.844126 0.382972 0.370497 (-1.560191) ha hb
      (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])

theorem sixTermFar_part6 {x y : ℝ} (ha : 0.125 ≤ x) (hb : x ≤ 0.1875) (_hc : 0.9725 ≤ y)
    (hd : y ≤ 1.085) (hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.02875 with h | h
  · replace hd : y ≤ 1.02875 := h
    rcases le_or_gt x 0.15625 with h | h
    · replace hb : x ≤ 0.15625 := h
      rcases le_or_gt y 1.000625 with h | h
      · replace hd : y ≤ 1.000625 := h
        exact sixTerm_box 0.125 0.15625 0.987717 1.000625 (-0.129676) 0.611072
          1.890694 0.446937 0.407389 (-1.91974) ha hb
          (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
      · replace hc : 1.000625 ≤ y := h.le
        exact sixTerm_box 0.125 0.15625 1.000625 1.02875 (-0.102218) 0.618279
          1.894486 0.487967 0.321127 (-1.942381) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.15625 ≤ x := h.le
      rcases le_or_gt y 1.000625 with h | h
      · replace hd : y ≤ 1.000625 := h
        exact sixTerm_box 0.15625 0.1875 0.982264 1.000625 (-0.118941) 0.557394
          1.868247 0.42928 0.373664 (-1.751106) ha hb
          (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
      · replace hc : 1.000625 ≤ y := h.le
        exact sixTerm_box 0.15625 0.1875 1.000625 1.02875 (-0.091776) 0.566069
          1.872652 0.487967 0.288322 (-1.778359) ha hb
          hc hd (by norm_num [cub])
  · replace hc : 1.02875 ≤ y := h.le
    rcases le_or_gt x 0.15625 with h | h
    · replace hb : x ≤ 0.15625 := h
      rcases le_or_gt y 1.056875 with h | h
      · replace hd : y ≤ 1.056875 := h
        exact sixTerm_box 0.125 0.15625 1.02875 1.056875 (-0.074725) 0.626599
          1.899572 0.573802 0.234755 (-1.96852) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.056875 ≤ y := h.le
        exact sixTerm_box 0.125 0.15625 1.056875 1.085 (-0.047198) 0.635945
          1.905853 0.655068 0.148276 (-1.997881) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.15625 ≤ x := h.le
      rcases le_or_gt y 1.056875 with h | h
      · replace hd : y ≤ 1.056875 := h
        exact sixTerm_box 0.15625 0.1875 1.02875 1.056875 (-0.064561) 0.575778
          1.87832 0.573802 0.202824 (-1.808861) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.056875 ≤ y := h.le
        exact sixTerm_box 0.15625 0.1875 1.056875 1.085 (-0.037298) 0.586442
          1.885152 0.655068 0.117175 (-1.842363) ha hb
          hc hd (by norm_num [cub])

theorem sixTermFar_part7 {x y : ℝ} (ha : 0.1875 ≤ x) (hb : x ≤ 0.25) (hc : 0.9725 ≤ y)
    (hd : y ≤ 1.02875) (hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.21875 with h | h
  · replace hb : x ≤ 0.21875 := h
    rcases le_or_gt y 1.000625 with h | h
    · replace hd : y ≤ 1.000625 := h
      exact sixTerm_box 0.1875 0.21875 0.97578 1.000625 (-0.106253) 0.505669
        1.847752 0.408027 0.333803 (-1.588607) ha hb
        (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
    · replace hc : 1.000625 ≤ y := h.le
      exact sixTerm_box 0.1875 0.21875 1.000625 1.02875 (-0.079436) 0.515757
        1.852718 0.487967 0.249555 (-1.620299) ha hb
        hc hd (by norm_num [cub])
  · replace ha : 0.21875 ≤ x := h.le
    rcases le_or_gt y 1.000625 with h | h
    · replace hd : y ≤ 1.000625 := h
      rcases le_or_gt x 0.234375 with h | h
      · replace hb : x ≤ 0.234375 := h
        exact sixTerm_box 0.21875 0.234375 0.9725 1.000625 (-0.099178) 0.455895
          1.829209 0.397168 0.311576 (-1.432237) ha hb
          hc hd (by norm_num [cub])
      · replace ha : 0.234375 ≤ x := h.le
        exact sixTerm_box 0.234375 0.25 0.9725 1.000625 (-0.091614) 0.431741
          1.82067 0.397168 0.287813 (-1.356355) ha hb
          hc hd (by norm_num [cub])
    · replace hc : 1.000625 ≤ y := h.le
      exact sixTerm_box 0.21875 0.25 1.000625 1.02875 (-0.065197) 0.467344
        1.834682 0.487967 0.204822 (-1.468205) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part8 {x y : ℝ} (ha : 0.1875 ≤ x) (hb : x ≤ 0.25) (hc : 1.02875 ≤ y)
    (hd : y ≤ 1.085) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.21875 with h | h
  · replace hb : x ≤ 0.21875 := h
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      exact sixTerm_box 0.1875 0.21875 1.02875 1.056875 (-0.052548) 0.526805
        1.858916 0.573802 0.165084 (-1.655007) ha hb
        hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.1875 0.21875 1.056875 1.085 (-0.025597) 0.538739
        1.86625 0.655068 0.080415 (-1.692499) ha hb
        hc hd (by norm_num [cub])
  · replace ha : 0.21875 ≤ x := h.le
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      exact sixTerm_box 0.21875 0.25 1.02875 1.056875 (-0.038688) 0.479681
        1.84136 0.573802 0.121541 (-1.506963) ha hb
        hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.21875 0.25 1.056875 1.085 (-0.012096) 0.492836
        1.849149 0.655068 0.038 (-1.548291) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part9 {x y : ℝ} (ha : 0 ≤ x) (hb : x ≤ 0.0625) (hc : 1.085 ≤ y)
    (hd : y ≤ 1.1975) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.14125 with h | h
  · replace hd : y ≤ 1.14125 := h
    rcases le_or_gt x 0.03125 with h | h
    · replace hb : x ≤ 0.03125 := h
      rcases le_or_gt y 1.113125 with h | h
      · replace hd : y ≤ 1.113125 := h
        exact sixTerm_box 0 0.03125 1.085 1.113125 (-0.040698) 0.856797
          2.011497 0.732121 0.127856 (-2.691708) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.113125 ≤ y := h.le
        exact sixTerm_box 0 0.03125 1.113125 1.14125 (-0.012594) 0.862782
          2.017483 0.80528 0.039565 (-2.71051) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.03125 ≤ x := h.le
      rcases le_or_gt y 1.113125 with h | h
      · replace hd : y ≤ 1.113125 := h
        exact sixTerm_box 0.03125 0.0625 1.085 1.113125 (-0.038066) 0.801526
          1.9843 0.732121 0.119587 (-2.518069) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.113125 ≤ y := h.le
        exact sixTerm_box 0.03125 0.0625 1.113125 1.14125 (-0.010027) 0.808873
          1.990956 0.80528 0.0315 (-2.54115) ha hb
          hc hd (by norm_num [cub])
  · replace hc : 1.14125 ≤ y := h.le
    exact sixTerm_box 0 0.0625 1.14125 1.1975 0.046062 0.877873
      2.032574 0.874833 (-0.144709) (-2.75792) ha hb
      hc hd (by norm_num [cub])

theorem sixTermFar_part10 {x y : ℝ} (ha : 0.0625 ≤ x) (hb : x ≤ 0.125) (hc : 1.085 ≤ y)
    (hd : y ≤ 1.1975) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.14125 with h | h
  · replace hd : y ≤ 1.14125 := h
    rcases le_or_gt x 0.09375 with h | h
    · replace hb : x ≤ 0.09375 := h
      rcases le_or_gt y 1.113125 with h | h
      · replace hd : y ≤ 1.113125 := h
        exact sixTerm_box 0.0625 0.09375 1.085 1.113125 (-0.033679) 0.74801
          1.958858 0.732121 0.105805 (-2.349943) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.113125 ≤ y := h.le
        exact sixTerm_box 0.0625 0.09375 1.113125 1.14125 (-0.005749) 0.756676
          1.966141 0.80528 0.018061 (-2.377169) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.09375 ≤ x := h.le
      exact sixTerm_box 0.09375 0.125 1.085 1.14125 0.000241 0.70619
        1.943037 0.732121 (-0.000758) (-2.218562) ha hb
        hc hd (by norm_num [cub])
  · replace hc : 1.14125 ≤ y := h.le
    exact sixTerm_box 0.0625 0.125 1.14125 1.1975 0.055848 0.776751
      1.983644 0.874833 (-0.175452) (-2.440236) ha hb
      hc hd (by norm_num [cub])

theorem sixTermFar_part11 {x y : ℝ} (ha : 0.125 ≤ x) (hb : x ≤ 0.25) (hc : 1.085 ≤ y)
    (hd : y ≤ 1.31) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.1975 with h | h
  · replace hd : y ≤ 1.1975 := h
    rcases le_or_gt x 0.1875 with h | h
    · replace hb : x ≤ 0.1875 := h
      rcases le_or_gt y 1.14125 with h | h
      · replace hd : y ≤ 1.14125 := h
        rcases le_or_gt x 0.15625 with h | h
        · replace hb : x ≤ 0.15625 := h
          exact sixTerm_box 0.125 0.15625 1.085 1.14125 0.007942 0.657415
            1.921645 0.732121 (-0.024951) (-2.065331) ha hb
            hc hd (by norm_num [cub])
        · replace ha : 0.15625 ≤ x := h.le
          exact sixTerm_box 0.15625 0.1875 1.085 1.14125 0.017355 0.610352
            1.901964 0.732121 (-0.054523) (-1.917478) ha hb
            hc hd (by norm_num [cub])
      · replace hc : 1.14125 ≤ y := h.le
        exact sixTerm_box 0.125 0.1875 1.14125 1.1975 0.072158 0.682153
          1.941237 0.874833 (-0.226692) (-2.143048) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.1875 ≤ x := h.le
      rcases le_or_gt y 1.14125 with h | h
      · replace hd : y ≤ 1.14125 := h
        exact sixTerm_box 0.1875 0.25 1.085 1.14125 0.041315 0.565
          1.883994 0.732121 (-0.129795) (-1.775001) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 1.14125 ≤ y := h.le
        exact sixTerm_box 0.1875 0.25 1.14125 1.1975 0.094992 0.594079
          1.905355 0.874833 (-0.298427) (-1.866355) ha hb
          hc hd (by norm_num [cub])
  · replace hc : 1.1975 ≤ y := h.le
    exact sixTerm_box 0.125 0.25 1.1975 1.31 0.20301 0.739747
      1.989867 1.004138 (-0.637775) (-2.323984) ha hb
      hc hd (by norm_num [cub])

theorem sixTermFar_part12 {x y : ℝ} (ha : 0.25 ≤ x) (hb : x ≤ 0.375) (_hc : 0.86 ≤ y)
    (hd : y ≤ 0.9725) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (hy : 0 < y)
    (hn : 1 ≤ x ^ 2 + y ^ 2) (hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.3125 with h | h
  · replace hb : x ≤ 0.3125 := h
    rcases le_or_gt y 0.91625 with h | h
    · replace hd : y ≤ 0.91625 := h
      exact (box_empty hx hb hy hd hn (by norm_num)).elim
    · replace hc : 0.91625 ≤ y := h.le
      rcases le_or_gt x 0.28125 with h | h
      · replace hb : x ≤ 0.28125 := h
        exact sixTerm_box 0.25 0.28125 0.959634 0.9725 (-0.100862) 0.396206
          1.807976 0.353857 0.316867 (-1.244718) ha hb
          (box_ye hx hb hy hn (by norm_num)) hd (by norm_num [cub])
      · replace ha : 0.28125 ≤ x := h.le
        exact (box_near ha hx2 (box_ye hx hb hy hn (by norm_num)) hd (ye := 0.949917) (y1 := 0.9725)
          (B3 := 0.34901) (by norm_num) hfar).elim
  · replace ha : 0.3125 ≤ x := h.le
    exact (box_near ha hx2 (box_ye hx hb hy hn (by norm_num)) hd (ye := 0.927024) (y1 := 0.9725)
      (B3 := 0.303822) (by norm_num) hfar).elim

theorem sixTermFar_part13 {x y : ℝ} (ha : 0.25 ≤ x) (hb : x ≤ 0.28125) (hc : 0.9725 ≤ y)
    (hd : y ≤ 1.02875) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.000625 with h | h
  · replace hd : y ≤ 1.000625 := h
    rcases le_or_gt x 0.265625 with h | h
    · replace hb : x ≤ 0.265625 := h
      rcases le_or_gt y 0.9865625 with h | h
      · replace hd : y ≤ 0.9865625 := h
        exact sixTerm_box 0.25 0.265625 0.9725 0.9865625 (-0.09662) 0.402024
          1.81013 0.397168 0.30354 (-1.262996) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 0.9865625 ≤ y := h.le
        exact sixTerm_box 0.25 0.265625 0.9865625 1.000625 (-0.083562) 0.408074
          1.812618 0.443215 0.262517 (-1.282003) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.265625 ≤ x := h.le
      rcases le_or_gt y 0.9865625 with h | h
      · replace hd : y ≤ 0.9865625 := h
        exact sixTerm_box 0.265625 0.28125 0.9725 0.9865625 (-0.087958) 0.378515
          1.802458 0.397168 0.276328 (-1.189141) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 0.9865625 ≤ y := h.le
        exact sixTerm_box 0.265625 0.28125 0.9865625 1.000625 (-0.075023) 0.384895
          1.805054 0.443215 0.235691 (-1.209184) ha hb
          hc hd (by norm_num [cub])
  · replace hc : 1.000625 ≤ y := h.le
    rcases le_or_gt x 0.265625 with h | h
    · replace hb : x ≤ 0.265625 := h
      exact sixTerm_box 0.25 0.265625 1.000625 1.02875 (-0.057365) 0.42083
        1.818544 0.487967 0.180217 (-1.322077) ha hb
        hc hd (by norm_num [cub])
    · replace ha : 0.265625 ≤ x := h.le
      exact sixTerm_box 0.265625 0.28125 1.000625 1.02875 (-0.049059) 0.398285
        1.811187 0.487967 0.154123 (-1.25125) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part14 {x y : ℝ} (ha : 0.28125 ≤ x) (hb : x ≤ 0.3125) (hc : 0.9725 ≤ y)
    (hd : y ≤ 1.02875) (_hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.000625 with h | h
  · replace hd : y ≤ 1.000625 := h
    rcases le_or_gt x 0.296875 with h | h
    · replace hb : x ≤ 0.296875 := h
      rcases le_or_gt y 0.9865625 with h | h
      · replace hd : y ≤ 0.9865625 := h
        exact sixTerm_box 0.28125 0.296875 0.9725 0.9865625 (-0.078802) 0.355501
          1.795282 0.397168 0.247563 (-1.11684) ha hb
          hc hd (by norm_num [cub])
      · replace hc : 0.9865625 ≤ y := h.le
        exact sixTerm_box 0.28125 0.296875 0.9865625 1.000625 (-0.065995) 0.362204
          1.797979 0.443215 0.207329 (-1.137898) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.296875 ≤ x := h.le
      exact (box_near ha hx2 hc hd (ye := 0.9725) (y1 := 1.000625)
        (B3 := 0.340001) (by norm_num) hfar).elim
  · replace hc : 1.000625 ≤ y := h.le
    rcases le_or_gt x 0.296875 with h | h
    · replace hb : x ≤ 0.296875 := h
      exact sixTerm_box 0.28125 0.296875 1.000625 1.02875 (-0.040278) 0.376214
        1.804305 0.487967 0.126537 (-1.181912) ha hb
        hc hd (by norm_num [cub])
    · replace ha : 0.296875 ≤ x := h.le
      exact sixTerm_box 0.296875 0.3125 1.000625 1.02875 (-0.031023) 0.354619
        1.797897 0.487967 0.097461 (-1.114069) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part15 {x y : ℝ} (ha : 0.25 ≤ x) (hb : x ≤ 0.3125) (hc : 1.02875 ≤ y)
    (hd : y ≤ 1.085) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt x 0.28125 with h | h
  · replace hb : x ≤ 0.28125 := h
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      exact sixTerm_box 0.25 0.28125 1.02875 1.056875 (-0.02298) 0.434405
        1.825651 0.573802 0.072193 (-1.364724) ha hb
        hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.25 0.28125 1.056875 1.085 0.003205 0.448733
        1.833848 0.655068 (-0.010069) (-1.409737) ha hb
        hc hd (by norm_num [cub])
  · replace ha : 0.28125 ≤ x := h.le
    rcases le_or_gt y 1.056875 with h | h
    · replace hd : y ≤ 1.056875 := h
      exact sixTerm_box 0.28125 0.3125 1.02875 1.056875 (-0.005424) 0.390976
        1.811791 0.573802 0.017039 (-1.228288) ha hb
        hc hd (by norm_num [cub])
    · replace hc : 1.056875 ≤ y := h.le
      exact sixTerm_box 0.28125 0.3125 1.056875 1.085 0.020306 0.406431
        1.820348 0.655068 (-0.063794) (-1.276841) ha hb
        hc hd (by norm_num [cub])

theorem sixTermFar_part16 {x y : ℝ} (ha : 0.3125 ≤ x) (_hb : x ≤ 0.375) (hc : 0.9725 ≤ y)
    (hd : y ≤ 1.085) (_hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.02875 with h | h
  · replace hd : y ≤ 1.02875 := h
    exact (box_near ha hx2 hc hd (ye := 0.9725) (y1 := 1.02875)
      (B3 := 0.333497) (by norm_num) hfar).elim
  · replace hc : 1.02875 ≤ y := h.le
    rcases le_or_gt x 0.34375 with h | h
    · replace hb : x ≤ 0.34375 := h
      rcases le_or_gt y 1.056875 with h | h
      · replace hd : y ≤ 1.056875 := h
        exact (box_near ha hx2 hc hd (ye := 1.02875) (y1 := 1.056875)
          (B3 := 0.349396) (by norm_num) hfar).elim
      · replace hc : 1.056875 ≤ y := h.le
        exact sixTerm_box 0.3125 0.34375 1.056875 1.085 0.039207 0.365928
          1.808647 0.655068 (-0.123173) (-1.149597) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.34375 ≤ x := h.le
      exact (box_near ha hx2 hc hd (ye := 1.02875) (y1 := 1.085)
        (B3 := 0.327226) (by norm_num) hfar).elim

theorem sixTermFar_part17 {x y : ℝ} (ha : 0.25 ≤ x) (hb : x ≤ 0.375) (hc : 1.085 ≤ y)
    (hd : y ≤ 1.31) (_hx : 0 ≤ x) (_hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (_hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.1975 with h | h
  · replace hd : y ≤ 1.1975 := h
    rcases le_or_gt x 0.3125 with h | h
    · replace hb : x ≤ 0.3125 := h
      rcases le_or_gt y 1.14125 with h | h
      · replace hd : y ≤ 1.14125 := h
        rcases le_or_gt x 0.28125 with h | h
        · replace hb : x ≤ 0.28125 := h
          exact sixTerm_box 0.25 0.28125 1.085 1.14125 0.055861 0.479431
            1.853189 0.732121 (-0.175493) (-1.506178) ha hb
            hc hd (by norm_num [cub])
        · replace ha : 0.28125 ≤ x := h.le
          exact sixTerm_box 0.28125 0.3125 1.085 1.14125 0.07212 0.439213
            1.840354 0.732121 (-0.226572) (-1.379829) ha hb
            hc hd (by norm_num [cub])
      · replace hc : 1.14125 ≤ y := h.le
        exact sixTerm_box 0.25 0.3125 1.14125 1.1975 0.12435 0.512529
          1.875997 0.874833 (-0.390658) (-1.610158) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.3125 ≤ x := h.le
      rcases le_or_gt y 1.14125 with h | h
      · replace hd : y ≤ 1.14125 := h
        rcases le_or_gt x 0.34375 with h | h
        · replace hb : x ≤ 0.34375 := h
          exact sixTerm_box 0.3125 0.34375 1.085 1.14125 0.090089 0.400707
            1.82923 0.732121 (-0.283023) (-1.258859) ha hb
            hc hd (by norm_num [cub])
        · replace ha : 0.34375 ≤ x := h.le
          exact sixTerm_box 0.34375 0.375 1.085 1.14125 0.10977 0.363912
            1.819817 0.732121 (-0.344853) (-1.143264) ha hb
            hc hd (by norm_num [cub])
      · replace hc : 1.14125 ≤ y := h.le
        exact sixTerm_box 0.3125 0.375 1.14125 1.1975 0.160232 0.437503
          1.853163 0.874833 (-0.503384) (-1.374457) ha hb
          hc hd (by norm_num [cub])
  · replace hc : 1.1975 ≤ y := h.le
    exact sixTerm_box 0.25 0.375 1.1975 1.31 0.262647 0.584689
      1.93023 1.004138 (-0.82513) (-1.836855) ha hb
      hc hd (by norm_num [cub])

theorem sixTermFar_part18 {x y : ℝ} (ha : 0.375 ≤ x) (hb : x ≤ 0.5) (hc : 1.085 ≤ y)
    (hd : y ≤ 1.31) (_hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (_hy : 0 < y)
    (_hn : 1 ≤ x ^ 2 + y ^ 2) (hfar : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :
    SixTermAt x y := by
  rcases le_or_gt y 1.1975 with h | h
  · replace hd : y ≤ 1.1975 := h
    rcases le_or_gt x 0.4375 with h | h
    · replace hb : x ≤ 0.4375 := h
      rcases le_or_gt y 1.14125 with h | h
      · replace hd : y ≤ 1.14125 := h
        exact (box_near ha hx2 hc hd (ye := 1.085) (y1 := 1.14125)
          (B3 := 0.328828) (by norm_num) hfar).elim
      · replace hc : 1.14125 ≤ y := h.le
        exact sixTerm_box 0.375 0.4375 1.14125 1.1975 0.202638 0.369001
          1.836853 0.874833 (-0.636607) (-1.159251) ha hb
          hc hd (by norm_num [cub])
    · replace ha : 0.4375 ≤ x := h.le
      exact (box_near ha hx2 hc hd (ye := 1.085) (y1 := 1.1975)
        (B3 := 0.307022) (by norm_num) hfar).elim
  · replace hc : 1.1975 ≤ y := h.le
    exact sixTerm_box 0.375 0.5 1.1975 1.31 0.34614 0.453487
      1.894447 1.004138 (-1.087432) (-1.424672) ha hb
      hc hd (by norm_num [cub])

/-- **`SixTermFar` holds**: the six-term inequality at `t = 1` on the compact set away from
`ρ + 1`, by the cover with 85 boxes. -/
theorem sixTermFar : SixTermFar := by
  intro x y hx hx2 hy0 hy1 hn hfar
  show SixTermAt x y
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy0
  have ha : (0 : ℝ) ≤ x := hx
  have hb : x ≤ 0.5 := by linarith
  have hc : (0.86 : ℝ) ≤ y := by linarith [sqrt_three_gt_d7]
  have hd : y ≤ 1.31 := by linarith
  rcases le_or_gt x 0.25 with h | h
  · replace hb : x ≤ 0.25 := h
    rcases le_or_gt y 1.085 with h | h
    · replace hd : y ≤ 1.085 := h
      rcases le_or_gt x 0.125 with h | h
      · replace hb : x ≤ 0.125 := h
        rcases le_or_gt y 0.9725 with h | h
        · replace hd : y ≤ 0.9725 := h
          exact (box_empty hx hb hy hd hn (by norm_num)).elim
        · replace hc : 0.9725 ≤ y := h.le
          rcases le_or_gt x 0.0625 with h | h
          · replace hb : x ≤ 0.0625 := h
            rcases le_or_gt y 1.02875 with h | h
            · replace hd : y ≤ 1.02875 := h
              rcases le_or_gt x 0.03125 with h | h
              · replace hb : x ≤ 0.03125 := h
                exact sixTermFar_part0 ha hb hc hd hx hx2 hy hn hfar
              · replace ha : 0.03125 ≤ x := h.le
                exact sixTermFar_part1 ha hb hc hd hx hx2 hy hn hfar
            · replace hc : 1.02875 ≤ y := h.le
              exact sixTermFar_part2 ha hb hc hd hx hx2 hy hn hfar
          · replace ha : 0.0625 ≤ x := h.le
            rcases le_or_gt y 1.02875 with h | h
            · replace hd : y ≤ 1.02875 := h
              exact sixTermFar_part3 ha hb hc hd hx hx2 hy hn hfar
            · replace hc : 1.02875 ≤ y := h.le
              exact sixTermFar_part4 ha hb hc hd hx hx2 hy hn hfar
      · replace ha : 0.125 ≤ x := h.le
        rcases le_or_gt y 0.9725 with h | h
        · replace hd : y ≤ 0.9725 := h
          exact sixTermFar_part5 ha hb hc hd hx hx2 hy hn hfar
        · replace hc : 0.9725 ≤ y := h.le
          rcases le_or_gt x 0.1875 with h | h
          · replace hb : x ≤ 0.1875 := h
            exact sixTermFar_part6 ha hb hc hd hx hx2 hy hn hfar
          · replace ha : 0.1875 ≤ x := h.le
            rcases le_or_gt y 1.02875 with h | h
            · replace hd : y ≤ 1.02875 := h
              exact sixTermFar_part7 ha hb hc hd hx hx2 hy hn hfar
            · replace hc : 1.02875 ≤ y := h.le
              exact sixTermFar_part8 ha hb hc hd hx hx2 hy hn hfar
    · replace hc : 1.085 ≤ y := h.le
      rcases le_or_gt x 0.125 with h | h
      · replace hb : x ≤ 0.125 := h
        rcases le_or_gt y 1.1975 with h | h
        · replace hd : y ≤ 1.1975 := h
          rcases le_or_gt x 0.0625 with h | h
          · replace hb : x ≤ 0.0625 := h
            exact sixTermFar_part9 ha hb hc hd hx hx2 hy hn hfar
          · replace ha : 0.0625 ≤ x := h.le
            exact sixTermFar_part10 ha hb hc hd hx hx2 hy hn hfar
        · replace hc : 1.1975 ≤ y := h.le
          exact sixTerm_box 0 0.125 1.1975 1.31 0.167228 0.918659
            2.073359 1.004138 (-0.525363) (-2.886053) ha hb
            hc hd (by norm_num [cub])
      · replace ha : 0.125 ≤ x := h.le
        exact sixTermFar_part11 ha hb hc hd hx hx2 hy hn hfar
  · replace ha : 0.25 ≤ x := h.le
    rcases le_or_gt y 1.085 with h | h
    · replace hd : y ≤ 1.085 := h
      rcases le_or_gt x 0.375 with h | h
      · replace hb : x ≤ 0.375 := h
        rcases le_or_gt y 0.9725 with h | h
        · replace hd : y ≤ 0.9725 := h
          exact sixTermFar_part12 ha hb hc hd hx hx2 hy hn hfar
        · replace hc : 0.9725 ≤ y := h.le
          rcases le_or_gt x 0.3125 with h | h
          · replace hb : x ≤ 0.3125 := h
            rcases le_or_gt y 1.02875 with h | h
            · replace hd : y ≤ 1.02875 := h
              rcases le_or_gt x 0.28125 with h | h
              · replace hb : x ≤ 0.28125 := h
                exact sixTermFar_part13 ha hb hc hd hx hx2 hy hn hfar
              · replace ha : 0.28125 ≤ x := h.le
                exact sixTermFar_part14 ha hb hc hd hx hx2 hy hn hfar
            · replace hc : 1.02875 ≤ y := h.le
              exact sixTermFar_part15 ha hb hc hd hx hx2 hy hn hfar
          · replace ha : 0.3125 ≤ x := h.le
            exact sixTermFar_part16 ha hb hc hd hx hx2 hy hn hfar
      · replace ha : 0.375 ≤ x := h.le
        exact (box_near ha hx2 (box_ye hx hb hy hn (by norm_num)) hd (ye := 0.866025) (y1 := 1.085)
          (B3 := 0.290323) (by norm_num) hfar).elim
    · replace hc : 1.085 ≤ y := h.le
      rcases le_or_gt x 0.375 with h | h
      · replace hb : x ≤ 0.375 := h
        exact sixTermFar_part17 ha hb hc hd hx hx2 hy hn hfar
      · replace ha : 0.375 ≤ x := h.le
        exact sixTermFar_part18 ha hb hc hd hx hx2 hy hn hfar

/-! ### Consequences with no named input -/

/-- **The six-term inequality** for all `t ≥ 1` on the compact piece. -/
theorem sixTermInequality : SixTermInequality := sixTermInequality_of_far sixTermFar

/-- **Montgomery's theorem on the compact part of the fundamental domain.** -/
theorem montgomeryCompact : MontgomeryCompact := montgomeryCompact_of_sixTermFar sixTermFar

/-- **Montgomery's theorem** (Montgomery 1988): `Θ_ρ(t) ≤ Θ_τ(t)` for every `τ ∈ ℍ` and `t > 0`;
the hexagonal lattice has the smallest theta function among lattices of covolume one. -/
theorem montgomeryThetaMinimal : MontgomeryThetaMinimal :=
  montgomeryThetaMinimal_of_compact montgomeryCompact

/-- **The Epstein zeta function is smallest at the hexagonal lattice** for `s > 1` (Rankin 1953,
Cassels 1959, Ennola 1964, Diananda 1964). -/
theorem epsteinMinimalAtRho : EpsteinMinimalAtRho :=
  epsteinMinimalAtRho_of_compact montgomeryCompact

/-- **The maximum of `y⁶|Δ(τ)|` is at `ρ`**: `y⁶|Δ(τ)| ≤ (Im ρ)⁶|Δ(ρ)|` for every `τ ∈ ℍ`
(Kronecker's limit formula). The value `(3Γ(1/3)⁶/(32π⁴))⁶` at `ρ` is
`im_pow_six_mul_norm_discriminant_le_rho` in `Szpiro/MontgomeryDeligne.lean` of the workshop
repository. -/
theorem im_pow_six_mul_norm_discriminant_max (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤
      UpperHalfPlane.ρ.im ^ 6 * ‖ModularForm.discriminant UpperHalfPlane.ρ‖ :=
  im_pow_six_mul_norm_discriminant_le_at_ρ epsteinMinimalAtRho τ

end TauTrack.Szpiro
