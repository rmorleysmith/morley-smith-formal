module

public import TauTrack.BirchSwinnertonDyerCM.CentralValue27FermatSeries
public import TauTrack.LatticeLadder.CubicSystem
public import TauTrack.BirchSwinnertonDyerCM.CentralValue27
public import TauTrack.BirchSwinnertonDyerCM.CentralValue27Defs

/-!
# The central value of `27a3`: the Fermat side

`docs/batches/S56-central-value-27.md`, route F, steps F4–F8. With `P = ∏(1 − xⁿ)`, `P₃ = P(x³)` and
`a = Θ_hex` evaluated on `(0, 1)` (`rev`), and the cubic theta functions `b = P³/P₃`,
`c³ = 27x·P₃⁹/P³` of J. M. and P. B. Borwein:

* `fermat_deriv_series`: `θ(b)·a − b·θ(a) = −9x·P₃⁸` (denominators cleared), from (Da), (C1) and
  `a² = 1 + 12S − 36S(x³)` of `LatticeLadder/CubicSystem.lean`;
* `fermatX = b/a`, `hasDerivAt_fermatX`: its derivative is `−9P₃⁸/a²`;
* `one_sub_fermatX_cube`: `1 − X³ = 27x·P₃⁹/(P³a³)`, the cubic identity on the interval;
* `fermatX_image`: `X` maps `(0, 1)` onto `(0, 1)` (`X(0) = 1`, `X ≤ (1 − x)²`, strictly decreasing);
* `integrand_eq`: `|X′|·(1 − X³)^{−2/3} = x^{−2/3}·P²P₃²`;
* **`fermatSide`**: `∫₀¹ x^{−2/3}·P(x)²P(x³)² dx = ∫₀¹ dX/(1 − X³)^{2/3}`, by Mathlib's
  `integral_image_eq_integral_abs_deriv_smul`.

`Conv`, `conv_tac` and the `rev_*'` lemmas evaluate polynomial identities among convergent series at a
real point.
-/

@[expose] public section

open PowerSeries Filter Topology MeasureTheory Set

namespace TauTrack.BirchSwinnertonDyerCM

open TauTrack.LatticeLadder

open TauTrack TauTrack.ParityDescent TauTrack.EtaQuotients TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

local notation "P" => pentagonalSeries ℤ
local notation "P₃" => expand 3 (three_ne_zero) (pentagonalSeries ℤ)
local notation "Θ" => thetaHex

/-! ### F4: the functions on the interval -/

theorem coeff_thetaHex_nonneg (n : ℕ) : 0 ≤ coeff n thetaHex := by
  rw [coeff_thetaHex]
  exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ zero_le_one

theorem coeff_zero_thetaHex : coeff 0 thetaHex = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_thetaHex

theorem abs_coeff_thetaHex_le (n : ℕ) : |coeff n thetaHex| ≤ 6 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_thetaHex]
    norm_num
  · rw [coeff_thetaHex_eq_six_mul hn.ne', abs_mul]
    have h1 : |∑ d ∈ n.divisors, chi3 d| ≤ n := by
      calc |∑ d ∈ n.divisors, chi3 d| ≤ ∑ d ∈ n.divisors, |chi3 d| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ n.divisors, (1 : ℤ) := Finset.sum_le_sum fun d _ ↦ by
            unfold chi3
            split_ifs <;> simp
        _ = (n.divisors.card : ℤ) := by simp
        _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
    rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)]
    linarith

/-- The sum of `Θ_hex` on the disc. -/
noncomputable def hexFun (q : ℂ) : ℂ := ∑' n : ℕ, (thetaHex.coeff n : ℂ) * q ^ n

theorem rep_thetaHex : Rep thetaHex hexFun := by
  intro q hq
  refine ⟨?_, rfl⟩
  have hs : Summable fun n : ℕ ↦ (6 * (n : ℝ) + 1) * ‖q‖ ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖) (by simpa using hq)
    have h0 := summable_geometric_of_lt_one (norm_nonneg q) hq
    refine ((h1.mul_left 6).add h0).congr fun n ↦ ?_
    simp only [pow_one]
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  have h := abs_coeff_thetaHex_le n
  rw [Complex.norm_intCast]
  exact_mod_cast h

theorem rep_P3 : Rep P₃ (fun q ↦ ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) :=
  rep_expand Rep.euler 3 three_ne_zero

/-- The Euler product at a real point. -/
noncomputable def eulerR (x : ℝ) : ℝ := ∏' n : ℕ, (1 - x ^ (n + 1))

theorem multipliable_eulerR {x : ℝ} (hx : |x| < 1) :
    Multipliable fun n : ℕ ↦ 1 - x ^ (n + 1) := by
  apply multipliable_one_sub_of_summable
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (abs_nonneg x) hx)

theorem ofReal_eulerR {x : ℝ} (hx : |x| < 1) :
    (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) = ((eulerR x : ℝ) : ℂ) := by
  have hm := ((multipliable_eulerR hx).hasProd.map Complex.ofRealHom
    Complex.continuous_ofReal).tprod_eq
  simp only [Function.comp_def, map_sub, map_one, map_pow, Complex.ofRealHom_eq_coe] at hm
  rw [eulerR]
  exact hm

theorem rev_pent {x : ℝ} (hx : |x| < 1) : rev P x = eulerR x := by
  have h := rep_ofReal_rev Rep.euler hx
  beta_reduce at h
  rw [ofReal_eulerR hx] at h
  exact_mod_cast h.symm

theorem abs_cube_lt_one {x : ℝ} (hx : |x| < 1) : |x ^ 3| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)

theorem rev_P3 {x : ℝ} (hx : |x| < 1) : rev P₃ x = eulerR (x ^ 3) := by
  have h := rep_ofReal_rev rep_P3 hx
  beta_reduce at h
  have h2 := ofReal_eulerR (abs_cube_lt_one hx)
  push_cast at h2
  rw [h2] at h
  exact_mod_cast h.symm

theorem eulerR_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 ≤ eulerR x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  refine ge_of_tendsto' (multipliable_eulerR hx).hasProd.tendsto_prod_nat fun N ↦ ?_
  exact Finset.prod_nonneg fun n _ ↦ by
    have := pow_le_one₀ h0 h1.le (n := n + 1)
    linarith

theorem eulerR_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : eulerR x ≤ 1 := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  refine le_of_tendsto' (multipliable_eulerR hx).hasProd.tendsto_prod_nat fun N ↦ ?_
  refine Finset.prod_le_one₀ (fun n _ ↦ ?_) fun n _ ↦ ?_
  · have := pow_le_one₀ h0 h1.le (n := n + 1)
    linarith
  · have := pow_nonneg h0 (n + 1)
    linarith

theorem eulerR_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < eulerR x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  have hne : eulerR x ≠ 0 := by
    have h := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -x ^ (n + 1)) (fun n ↦ ?_) ?_
    · simpa [eulerR, sub_eq_add_neg] using h
    · have := pow_lt_one₀ h0 h1 (n := n + 1) (by omega)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (abs_nonneg x) hx)
  exact lt_of_le_of_ne (eulerR_nonneg h0 h1) (Ne.symm hne)

/-- `∏(1 − xⁿ)³ ≤ (1 − x)²·∏(1 − x³ⁿ)`: termwise `(1 − t)³ ≤ 1 − t³`. -/
theorem eulerR_cube_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    eulerR x ^ 3 ≤ (1 - x) ^ 2 * eulerR (x ^ 3) := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  have hx3 := abs_cube_lt_one hx
  have key : ∀ N : ℕ, (∏ n ∈ Finset.range (N + 1), (1 - x ^ (n + 1))) ^ 3 ≤
      (1 - x) ^ 2 * ∏ n ∈ Finset.range (N + 1), (1 - (x ^ 3) ^ (n + 1)) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, pow_one]
      nlinarith [mul_nonneg (sq_nonneg (1 - x)) (mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.mpr h1.le))),
        mul_nonneg (sq_nonneg (1 - x)) h0, sq_nonneg (1 - x)]
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ (fun n ↦ 1 - (x ^ 3) ^ (n + 1)), mul_pow,
        ← mul_assoc]
      have ht0 : 0 ≤ x ^ (N + 1 + 1) := pow_nonneg h0 _
      have ht1 : x ^ (N + 1 + 1) ≤ 1 := pow_le_one₀ h0 h1.le
      have hpow : (x ^ 3) ^ (N + 1 + 1) = (x ^ (N + 1 + 1)) ^ 3 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow]
      refine mul_le_mul ih ?_ (pow_nonneg (by linarith) 3) ?_
      · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
      · refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun n _ ↦ ?_)
        have := pow_le_one₀ (pow_nonneg h0 3) (pow_le_one₀ h0 h1.le) (n := n + 1)
        linarith
  have hL : Tendsto (fun N : ℕ ↦ (∏ n ∈ Finset.range (N + 1), (1 - x ^ (n + 1))) ^ 3) atTop
      (𝓝 (eulerR x ^ 3)) :=
    (((multipliable_eulerR hx).hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)).pow 3
  have hR : Tendsto (fun N : ℕ ↦ (1 - x) ^ 2 *
      ∏ n ∈ Finset.range (N + 1), (1 - (x ^ 3) ^ (n + 1))) atTop
      (𝓝 ((1 - x) ^ 2 * eulerR (x ^ 3))) :=
    (((multipliable_eulerR hx3).hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)).const_mul _
  exact le_of_tendsto_of_tendsto' hL hR key

theorem one_le_rev_thetaHex {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ rev Θ x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg h0]
  have hs := rep_summable_rev rep_thetaHex hx
  have h := hs.le_tsum 0 fun n _ ↦ mul_nonneg (by exact_mod_cast coeff_thetaHex_nonneg n)
    (pow_nonneg h0 n)
  rw [rev]
  refine le_of_eq_of_le ?_ h
  simp [coeff_zero_thetaHex]

/-! ### F6 as a series identity: `x·(b/a)′ = −9x·P₃⁸/a²` with denominators cleared -/

/-- With `b = P³/P₃`: `θ(b)·a − b·θ(a) = −9x·P₃⁸`, times `P₃²`. From (Da), (C1) and
`a² = 1 + 12S − 36S(x³)`. -/
theorem fermat_deriv_series :
    (3 * P ^ 2 * thetaD P * P₃ - P ^ 3 * thetaD P₃) * Θ - P ^ 3 * P₃ * thetaD Θ =
      -(9 * X * P₃ ^ 10) := by
  have hDa := thetaD_thetaHex
  have hC := cubic_identity
  have hsq := thetaHex_sq
  have c27 : (C 27 : ℤ⟦X⟧) = 27 := by simp
  rw [c27] at hC
  have hne : (12 * P₃ ^ 2 : ℤ⟦X⟧) ≠ 0 :=
    mul_ne_zero (fun h ↦ by
      have := congrArg constantCoeff h
      rw [map_ofNat, map_zero] at this
      norm_num at this)
      (pow_ne_zero 2 (expand_ne_zero_pent 3 three_ne_zero))
  refine mul_left_cancel₀ hne ?_
  rw [thetaD_pent', thetaD_pent_three']
  linear_combination (-P ^ 3) * hDa - 4 * hC + (P ^ 3 * P₃ ^ 3 * Θ) * hsq

/-! ### Convergent series and their sums at real points -/

/-- `A` is represented by some function on the open unit disc. -/
def Conv (A : ℤ⟦X⟧) : Prop := ∃ F, Rep A F

theorem Conv.mul {A B : ℤ⟦X⟧} (hA : Conv A) (hB : Conv B) : Conv (A * B) :=
  ⟨_, hA.choose_spec.mul hB.choose_spec⟩

theorem Conv.add {A B : ℤ⟦X⟧} (hA : Conv A) (hB : Conv B) : Conv (A + B) :=
  ⟨_, rep_add hA.choose_spec hB.choose_spec⟩

theorem Conv.const (c : ℤ) : Conv (C c : ℤ⟦X⟧) := ⟨_, rep_const c⟩

theorem Conv.one : Conv (1 : ℤ⟦X⟧) := by
  have h := Conv.const 1
  rwa [map_one] at h

theorem Conv.ofNat (n : ℕ) [n.AtLeastTwo] : Conv (OfNat.ofNat n : ℤ⟦X⟧) := by
  have h := Conv.const n
  rwa [map_natCast] at h

theorem Conv.neg {A : ℤ⟦X⟧} (hA : Conv A) : Conv (-A) := by
  have h : -A = C (-1) * A := by simp
  rw [h]
  exact (Conv.const _).mul hA

theorem Conv.sub {A B : ℤ⟦X⟧} (hA : Conv A) (hB : Conv B) : Conv (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem Conv.pow {A : ℤ⟦X⟧} (hA : Conv A) (k : ℕ) : Conv (A ^ k) := by
  induction k with
  | zero => simpa using Conv.one
  | succ k ih => rw [pow_succ]; exact ih.mul hA

theorem Conv.thetaD {A : ℤ⟦X⟧} (hA : Conv A) : Conv (thetaD A) := ⟨_, rep_thetaD hA.choose_spec⟩

theorem conv_X : Conv (X : ℤ⟦X⟧) := ⟨_, Rep.var⟩
theorem conv_P : Conv P := ⟨_, Rep.euler⟩
theorem conv_P3 : Conv P₃ := ⟨_, rep_P3⟩
theorem conv_Θ : Conv Θ := ⟨_, rep_thetaHex⟩

theorem rev_mul' {A B : ℤ⟦X⟧} {x : ℝ} (hA : Conv A) (hB : Conv B) (hx : |x| < 1) :
    rev (A * B) x = rev A x * rev B x := rep_rev_mul hA.choose_spec hB.choose_spec hx

theorem rev_add' {A B : ℤ⟦X⟧} {x : ℝ} (hA : Conv A) (hB : Conv B) (hx : |x| < 1) :
    rev (A + B) x = rev A x + rev B x := rep_rev_add hA.choose_spec hB.choose_spec hx

theorem rev_one {x : ℝ} (hx : |x| < 1) : rev (1 : ℤ⟦X⟧) x = 1 := by
  have h := rev_C 1 hx
  rwa [map_one, Int.cast_one] at h

theorem rev_ofNat (n : ℕ) [n.AtLeastTwo] {x : ℝ} (hx : |x| < 1) :
    rev (OfNat.ofNat n : ℤ⟦X⟧) x = OfNat.ofNat n := by
  have h := rev_C n hx
  rw [map_natCast, Int.cast_natCast] at h
  exact h

theorem rev_neg' {A : ℤ⟦X⟧} {x : ℝ} (hA : Conv A) (hx : |x| < 1) : rev (-A) x = -rev A x := by
  have h : -A = C (-1) * A := by simp
  rw [h, rev_mul' (Conv.const _) hA hx, rev_C _ hx]
  simp

theorem rev_sub' {A B : ℤ⟦X⟧} {x : ℝ} (hA : Conv A) (hB : Conv B) (hx : |x| < 1) :
    rev (A - B) x = rev A x - rev B x := by
  rw [sub_eq_add_neg, rev_add' hA hB.neg hx, rev_neg' hB hx, sub_eq_add_neg]

theorem rev_pow' {A : ℤ⟦X⟧} {x : ℝ} (hA : Conv A) (k : ℕ) (hx : |x| < 1) :
    rev (A ^ k) x = rev A x ^ k := by
  induction k with
  | zero => simpa using rev_one hx
  | succ k ih => rw [pow_succ, rev_mul' (hA.pow k) hA hx, ih, pow_succ]

/-- Discharges `Conv` side goals built from `X`, `P`, `P₃`, `Θ`, constants, `θ`, `+`, `−`, `·`. -/
macro "conv_tac" : tactic =>
  `(tactic| first
    | assumption
    | repeat' first
        | exact conv_X | exact conv_P | exact conv_P3 | exact conv_Θ | exact Conv.one
        | exact Conv.ofNat _ | exact Conv.const _
        | apply Conv.mul | apply Conv.add | apply Conv.sub | apply Conv.neg | apply Conv.pow
        | apply Conv.thetaD)

/-! ### The real identities -/

theorem abs_lt_one_of {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : |x| < 1 := by
  rwa [abs_of_nonneg h0]

/-- (C1) on the interval: `a³p³p₃³ = p¹² + 27x·p₃¹²`. -/
theorem cubic_real {x : ℝ} (hx : |x| < 1) :
    rev Θ x ^ 3 * rev P x ^ 3 * rev P₃ x ^ 3 = rev P x ^ 12 + 27 * x * rev P₃ x ^ 12 := by
  have h := congrArg (fun A ↦ rev A x) cubic_identity
  simp (disch := conv_tac) only [rev_mul', rev_add', rev_pow', rev_C _ hx, rev_X hx] at h
  push_cast at h
  exact h

theorem deriv_real {x : ℝ} (hx : |x| < 1) :
    (3 * rev P x ^ 2 * rev (thetaD P) x * rev P₃ x - rev P x ^ 3 * rev (thetaD P₃) x) * rev Θ x -
        rev P x ^ 3 * rev P₃ x * rev (thetaD Θ) x = -(9 * x * rev P₃ x ^ 10) := by
  have h := congrArg (fun A ↦ rev A x) fermat_deriv_series
  have c3 : (3 : ℤ⟦X⟧) = C 3 := by simp
  have c9 : (9 : ℤ⟦X⟧) = C 9 := by simp
  simp only [c3, c9] at h
  simp (disch := conv_tac) only [rev_mul', rev_sub', rev_neg', rev_pow', rev_C _ hx, rev_X hx] at h
  push_cast at h
  exact h

theorem fermatG_eq {x : ℝ} (hx : |x| < 1) : fermatG x = rev P x ^ 2 * rev P₃ x ^ 2 := by
  show rev fermatSeries x = _
  rw [fermatSeries]
  simp (disch := conv_tac) only [rev_mul', rev_pow']

/-! ### F6, F7: the function `X = b/a` on `(0, 1)` -/

/-- `X = b/a = P³/(P₃·a)` on the real interval. -/
noncomputable def fermatX (x : ℝ) : ℝ := rev P x ^ 3 / (rev P₃ x * rev Θ x)

/-- Its derivative, `−9P₃⁸/a²`. -/
noncomputable def fermatX' (x : ℝ) : ℝ := -(9 * rev P₃ x ^ 8 / rev Θ x ^ 2)

theorem rev_P_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev P x := by
  rw [rev_pent (abs_lt_one_of h0 h1)]
  exact eulerR_pos h0 h1

theorem rev_P3_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev P₃ x := by
  rw [rev_P3 (abs_lt_one_of h0 h1)]
  exact eulerR_pos (pow_nonneg h0 3) (pow_lt_one₀ h0 h1 (by norm_num))

theorem rev_Θ_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev Θ x :=
  lt_of_lt_of_le one_pos (one_le_rev_thetaHex h0 h1)

theorem hasDerivAt_fermatX {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt fermatX (fermatX' x) x := by
  have hx' := abs_lt_one_of hx.1.le hx.2
  obtain ⟨dP, edP⟩ := rep_hasDerivAt_rev Rep.euler hx'
  obtain ⟨d3, ed3⟩ := rep_hasDerivAt_rev rep_P3 hx'
  obtain ⟨dA, edA⟩ := rep_hasDerivAt_rev rep_thetaHex hx'
  have hp := rev_P_pos hx.1.le hx.2
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := rev_Θ_pos hx.1.le hx.2
  have hden : rev P₃ x * rev Θ x ≠ 0 := (mul_pos h3 ha).ne'
  have hd := (dP.pow 3).div (d3.mul dA) hden
  refine (show HasDerivAt fermatX _ x from hd).congr_deriv ?_
  have key := deriv_real hx'
  rw [← edP, ← ed3, ← edA] at key
  refine mul_left_cancel₀ hx.1.ne' ?_
  unfold fermatX'
  simp only [Pi.mul_apply, Pi.pow_apply]
  norm_num
  field_simp
  linear_combination key

theorem fermatX'_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : fermatX' x < 0 := by
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := rev_Θ_pos hx.1.le hx.2
  unfold fermatX'
  have : 0 < 9 * rev P₃ x ^ 8 / rev Θ x ^ 2 := by positivity
  linarith

theorem fermatX_strictAntiOn : StrictAntiOn fermatX (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx ↦ (hasDerivAt_fermatX hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_fermatX hx).deriv]
  exact fermatX'_neg hx

theorem fermatX_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < fermatX x := by
  have hp := rev_P_pos hx.1.le hx.2
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := rev_Θ_pos hx.1.le hx.2
  unfold fermatX
  positivity

/-- `1 − X³ = 27x·P₃⁹/(P³a³)`. -/
theorem one_sub_fermatX_cube {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 - fermatX x ^ 3 = 27 * x * rev P₃ x ^ 9 / (rev P x ^ 3 * rev Θ x ^ 3) := by
  have hp := rev_P_pos hx.1.le hx.2
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := rev_Θ_pos hx.1.le hx.2
  have hC := cubic_real (abs_lt_one_of hx.1.le hx.2)
  unfold fermatX
  field_simp
  linear_combination hC

theorem fermatX_lt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : fermatX x < 1 := by
  have hp := rev_P_pos hx.1.le hx.2
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := rev_Θ_pos hx.1.le hx.2
  have h := one_sub_fermatX_cube hx
  have hpos : 0 < 27 * x * rev P₃ x ^ 9 / (rev P x ^ 3 * rev Θ x ^ 3) := by
    have := hx.1
    positivity
  have hc : fermatX x ^ 3 < 1 := by linarith
  exact (pow_lt_one_iff_of_nonneg (fermatX_pos hx).le (by norm_num)).mp hc

/-- `X ≤ (1 − x)²`: termwise `(1 − t)³ ≤ 1 − t³` and `a ≥ 1`. -/
theorem fermatX_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : fermatX x ≤ (1 - x) ^ 2 := by
  have hx' := abs_lt_one_of hx.1.le hx.2
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := one_le_rev_thetaHex hx.1.le hx.2
  have hcube := eulerR_cube_le hx.1.le hx.2
  rw [← rev_pent hx', ← rev_P3 hx'] at hcube
  unfold fermatX
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ (1 - x) ^ 2 * rev P₃ x := by positivity
  nlinarith

theorem fermatX_zero : fermatX 0 = 1 := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  unfold fermatX
  rw [rev_zero, rev_zero, rev_zero, LatticeLadder.constantCoeff_pent, constantCoeff_expand, LatticeLadder.constantCoeff_pent,
    constantCoeff_thetaHex]
  norm_num

theorem continuousAt_fermatX_zero : ContinuousAt fermatX 0 := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  have hp := rep_continuousAt_rev Rep.euler h0
  have h3 := rep_continuousAt_rev rep_P3 h0
  have ha := rep_continuousAt_rev rep_thetaHex h0
  have hne : rev P₃ 0 * rev Θ 0 ≠ 0 := by
    rw [rev_zero, rev_zero, constantCoeff_expand, LatticeLadder.constantCoeff_pent, constantCoeff_thetaHex]
    norm_num
  exact (hp.pow 3).div (h3.mul ha) hne

/-- F7: `X` maps `(0, 1)` onto `(0, 1)`. -/
theorem fermatX_image : fermatX '' Ioo 0 1 = Ioo 0 1 := by
  refine Subset.antisymm ?_ fun s hs ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fermatX_pos hx, fermatX_lt_one hx⟩
  have ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), s < fermatX x :=
    (continuousAt_fermatX_zero.eventually (lt_mem_nhds (by rw [fermatX_zero]; exact hs.2))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨x₁, hx₁s, hx₁⟩ := (ev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set x₂ := max x₁ (1 - s / 2) with hx₂def
  have hx₂ : x₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hx₁.1 (le_max_left _ _), max_lt hx₁.2 (by linarith [hs.1])⟩
  have hX2 : fermatX x₂ < s := by
    have h1 := fermatX_le hx₂
    have h2 : 1 - x₂ ≤ s / 2 := by have := le_max_right x₁ (1 - s / 2); linarith
    have h3 : 0 < 1 - x₂ := by linarith [hx₂.2]
    have h4 : (1 - x₂) ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ h3.le h2 2
    nlinarith [hs.1, hs.2]
  have hcont : ContinuousOn fermatX (Icc x₁ x₂) := fun y hy ↦
    (hasDerivAt_fermatX ⟨lt_of_lt_of_le hx₁.1 hy.1, lt_of_le_of_lt hy.2 hx₂.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcs⟩ := intermediate_value_Icc' (le_max_left _ _) hcont ⟨hX2.le, hx₁s.le⟩
  exact ⟨c, ⟨lt_of_lt_of_le hx₁.1 hc.1, lt_of_le_of_lt hc.2 hx₂.2⟩, hcs⟩

/-! ### F8: the change of variables -/

theorem rpow_cube_two_thirds {y : ℝ} (hy : 0 ≤ y) : (y ^ 3) ^ (2 / 3 : ℝ) = y ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num

theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem rpow_neg_two_thirds {x : ℝ} (hx : 0 ≤ x) : x ^ (-(2 / 3) : ℝ) = ((x ^ (1 / 3 : ℝ)) ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The integrands agree: `|X′|·(1 − X³)^{−2/3} = x^{−2/3}·G(x)`. -/
theorem integrand_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |fermatX' x| • ((1 - fermatX x ^ 3) ^ (2 / 3 : ℝ))⁻¹ = x ^ (-(2 / 3) : ℝ) * fermatG x := by
  have hx' := abs_lt_one_of hx.1.le hx.2
  have hp := rev_P_pos hx.1.le hx.2
  have h3 := rev_P3_pos hx.1.le hx.2
  have ha := rev_Θ_pos hx.1.le hx.2
  set u := x ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx.1 _
  have hu3 : u ^ 3 = x := cube_root_cube hx.1.le
  have hY : 1 - fermatX x ^ 3 = (3 * u * rev P₃ x ^ 3 / (rev P x * rev Θ x)) ^ 3 := by
    rw [one_sub_fermatX_cube hx, ← hu3]
    field_simp
    ring
  rw [hY, rpow_cube_two_thirds (by positivity), rpow_neg_two_thirds hx.1.le, ← hu,
    fermatG_eq hx', smul_eq_mul, abs_of_neg (fermatX'_neg hx)]
  unfold fermatX'
  field_simp
  ring

theorem fermatX_injOn : InjOn fermatX (Ioo 0 1) := fermatX_strictAntiOn.injOn

/-- **F8**: `∫₀¹ x^{−2/3}·G(x) dx = ∫₀¹ ds/(1 − s³)^{2/3}`. -/
theorem fermatSide : FermatSide := by
  unfold FermatSide
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hasDerivAt_fermatX hx).hasDerivWithinAt) fermatX_injOn
    (fun s : ℝ ↦ ((1 - s ^ 3) ^ (2 / 3 : ℝ))⁻¹)
  rw [fermatX_image] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (integrand_eq hx).symm

end TauTrack.BirchSwinnertonDyerCM
