module

public import TauTrack.ParityDescent.ParityObstruction11
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT

/-!
# The parity method on a curve of `j = 0`: `y² + y = x³`

`E : y² + y = x³` (Cremona's 27a3), a curve with `j = 0`, 3-isogenous to the Fermat
cubic `x³ + y³ = 1`. Completing the square gives the model `y² = f(x) = x³ + 1/4`, and `β = 2T`
satisfies `β³ = −2`: the algebra `A = ℚ[T]⧸(f)` of the 2-descent is `ℚ(∛2)`.

In `ℚ(∛2)` the element `1 + β` is a unit of norm `−1`, so `η = −(1 + β)` has norm `1`. As for 11a3
(`ParityDescent/Rank11.lean`), the descent leaves two classes of square norm, `1` and `[η]`. For
`s = U + Vβ + Wβ²`,

`−(1 + β)·s² = iii − ii·β − i·β²`, with

* `i   = V² + 2UV + 2UW − 2W²`,
* `ii  = U² + 2UV − 4VW − 2W²`,
* `iii = 2V² + 4UW − U² + 4VW`.

* `no_rat_cube_point`: `i = 0`, `ii = 1/2` has no rational solution: a descent at 2, modulo 4.
* `no_rat_cube_one`: `i = 0`, `ii = 0`, `iii = 1` has no rational solution: a descent at 5,
  modulo 5 (modulo powers of 2 this system has solutions).
* `cubeEta_mul_sq_ne_point`: **`x − T ≠ η·s²` for every rational `x` and every `s` in `A`**: no
  rational point of the curve has the class `[η]`.
* `cubeEta_mul_sq_ne_one`: **`η` is not a square in `A`**.

The count of the unramified classes of `ℚ(∛2)` and the rank 0 of the curve are in
`ParityDescent/Rank27.lean` (`card_selmerGroupA_empty_curve27a3Model`, `finrank_point_curve27a3`).
S52 queue row 6 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.ParityDescent

/-! ### The two finite checks -/

/-- Modulo 4, the equations of a point with class `η` force every coordinate to be even. -/
theorem even_of_cube_point_mod_four : ∀ a b c d : ZMod 4,
    b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 = 0 →
    2 * (a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2) = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- Modulo 5, the equations of "`η` is a square" force every coordinate to vanish. -/
theorem zero_of_cube_one_mod_five : ∀ a b c d : ZMod 5,
    b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 = 0 →
    a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 →
    2 * b ^ 2 + 4 * a * c - a ^ 2 + 4 * b * c = d ^ 2 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  decide +kernel

private theorem exists_eq_two_mul' {a : ℤ} (h : (2 : ZMod 4) * (a : ZMod 4) = 0) :
    ∃ a' : ℤ, a = 2 * a' := by
  have h4 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp h4
  exact ⟨k, by omega⟩

private theorem exists_eq_five_mul {a : ℤ} (h : (a : ZMod 5) = 0) : ∃ a' : ℤ, a = 5 * a' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h
  exact ⟨k, by omega⟩

/-! ### The two descents -/

/-- **The descent at 2 for a point.** In integers, `i = 0` and `2·ii = d²` force `d = 0`. -/
theorem int_cube_point_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 = 0 →
    2 * (a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2) = d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    push_cast at e1 e2
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_cube_point_mod_four _ _ _ _ e1 e2
    obtain ⟨a', rfl⟩ := exists_eq_two_mul' ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul' hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul' hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul' hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_)
    · linarith
    · linarith

/-- **The descent at 5 for the trivial class.** In integers, `i = 0`, `ii = 0` and `iii = d²`
force `d = 0`. -/
theorem int_cube_one_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 = 0 →
    a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 →
    2 * b ^ 2 + 4 * a * c - a ^ 2 + 4 * b * c = d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2 h3
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 5) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 5) h2
    have e3 := congrArg (Int.cast : ℤ → ZMod 5) h3
    push_cast at e1 e2 e3
    obtain ⟨ha, hb, hc, hd'⟩ := zero_of_cube_one_mod_five _ _ _ _ e1 e2 e3
    obtain ⟨a', rfl⟩ := exists_eq_five_mul ha
    obtain ⟨b', rfl⟩ := exists_eq_five_mul hb
    obtain ⟨c', rfl⟩ := exists_eq_five_mul hc
    obtain ⟨d', rfl⟩ := exists_eq_five_mul hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h5 : (5 : ℤ).natAbs = 5 := rfl
      rw [← hn, Int.natAbs_mul, h5]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_ ?_)
    · linarith
    · linarith
    · linarith

/-- **No rational point has class `η`**: the system `i = 0`, `ii = 1/2` has no rational
solution. -/
theorem no_rat_cube_point (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2 = 0)
    (h2 : U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2 = 1 / 2) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_cube_point_descent _ a b c d rfl ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((2 * (a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2) : ℤ) : ℚ) = ((d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination 2 * (d : ℚ) ^ 2 * h2
    exact_mod_cast this

/-- **`η` is not a square**: the system `i = 0`, `ii = 0`, `iii = 1` has no rational solution. -/
theorem no_rat_cube_one (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2 = 0)
    (h2 : U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2 = 0)
    (h3 : 2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W = 1) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_cube_one_descent _ a b c d rfl ?_ ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h2
    exact_mod_cast this
  · have : ((2 * b ^ 2 + 4 * a * c - a ^ 2 + 4 * b * c : ℤ) : ℚ) = ((d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h3
    exact_mod_cast this

/-! ### The model `y² = x³ + 1/4` and its algebra `ℚ(∛2)` -/

/-- The model `y² = x³ + 1/4` of 27a3 (`y² + y = x³` after `y ↦ y − 1/2`). -/
abbrev curve27a3Model : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1 / 4⟩

theorem f_curve27a3Model : curve27a3Model.toAffine.f = X ^ 3 + C (1 / 4) := by
  simp only [Affine.f, map_zero, zero_mul, add_zero]

local notation "𝐀" => curve27a3Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve27a3Model.toAffine.f

/-- `4T³ + 1 = 0`: with `β = 2T`, `β³ = −2`. -/
theorem root_A_curve27a3Model_eq : 4 * 𝐓 ^ 3 + 1 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C (1 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve27a3Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, aeval_C] at h
  have h4 : (4 : 𝐀) * algebraMap ℚ 𝐀 (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h4

/-- The unit `η = −(1 + 2T) = −(1 + β)` of `A`, with inverse `1 − β + β²`. -/
noncomputable def cubeEta : curve27a3Model.toAffine.Aˣ where
  val := -(1 + 2 * 𝐓)
  inv := 1 - 2 * 𝐓 + 4 * 𝐓 ^ 2
  val_inv := by linear_combination (-2) * root_A_curve27a3Model_eq
  inv_val := by linear_combination (-2) * root_A_curve27a3Model_eq

theorem val_cubeEta : (cubeEta : 𝐀) = -(1 + 2 * 𝐓) := rfl

/-- Every element of `A` is `U + Vβ + Wβ²` with `β = 2T` and rational `U`, `V`, `W`. -/
theorem exists_cube_coords (s : 𝐀) : ∃ U V W : ℚ,
    s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * (2 * 𝐓) + algebraMap ℚ 𝐀 W * (2 * 𝐓) ^ 2 := by
  have hmonic := curve27a3Model.toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk curve27a3Model.toAffine.f (p %ₘ curve27a3Model.toAffine.f) =
      AdjoinRoot.mk curve27a3Model.toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk curve27a3Model.toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ curve27a3Model.toAffine.f).degree ≤ 2 := by
    have h1 : curve27a3Model.toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f curve27a3Model.toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ curve27a3Model.toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : ℚ,
      p %ₘ curve27a3Model.toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0, c1 / 2, c2 / 4, ?_⟩
  rw [← hs, hq]
  have h2 : algebraMap ℚ 𝐀 (c1 / 2) * 2 = algebraMap ℚ 𝐀 c1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]
    congr 1
    ring
  have h4 : algebraMap ℚ 𝐀 (c2 / 4) * 4 = algebraMap ℚ 𝐀 c2 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]
    congr 1
    ring
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [AdjoinRoot.algebraMap_eq] at h2 h4
  linear_combination -𝐓 * h2 - 𝐓 ^ 2 * h4

/-- `1`, `β`, `β²` are linearly independent over `ℚ` in `A`. -/
theorem cube_coords_eq_zero (c0 c1 c2 : ℚ)
    (h : algebraMap ℚ 𝐀 c0 + algebraMap ℚ 𝐀 c1 * (2 * 𝐓) + algebraMap ℚ 𝐀 c2 * (2 * 𝐓) ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hpoly : AdjoinRoot.mk curve27a3Model.toAffine.f
      (C (4 * c2) * X ^ 2 + C (2 * c1) * X + C c0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
      map_ofNat]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : ℚ[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **`η·s²` in coordinates.** With `s = U + Vβ + Wβ²`, `−(1 + β)·s² = iii − ii·β − i·β²`. -/
theorem cubeEta_mul_sq_coords (U V W : ℚ) (s : 𝐀)
    (hs : s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * (2 * 𝐓) + algebraMap ℚ 𝐀 W * (2 * 𝐓) ^ 2) :
    -(1 + 2 * 𝐓) * s ^ 2 =
      algebraMap ℚ 𝐀 (2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W) +
      algebraMap ℚ 𝐀 (-(U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2)) * (2 * 𝐓) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap ℚ 𝐀 U = u
  generalize algebraMap ℚ 𝐀 V = v
  generalize algebraMap ℚ 𝐀 W = w
  linear_combination (2 * (-(2 * v * w + v ^ 2 + 2 * u * w) - (w ^ 2 + 2 * v * w) * (2 * 𝐓) -
    w ^ 2 * (2 * 𝐓) ^ 2)) * root_A_curve27a3Model_eq

/-- **No rational `x` has `x − T = η·s²`.** -/
theorem cubeEta_mul_sq_ne_point (s : 𝐀) (x : ℚ) :
    -(1 + 2 * 𝐓) * s ^ 2 ≠ algebraMap ℚ 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_cube_coords s
  have hk := cubeEta_mul_sq_coords U V W s hs
  rw [h] at hk
  have half : algebraMap ℚ 𝐀 (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]
    norm_num
  have hz : algebraMap ℚ 𝐀 (2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W - x) +
      algebraMap ℚ 𝐀 (-(U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2) + 1 / 2) * (2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2)) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk + 𝐓 * half
  obtain ⟨-, h1, h2⟩ := cube_coords_eq_zero _ _ _ hz
  exact no_rat_cube_point U V W (by linear_combination -h2) (by linear_combination -h1)

/-- **`η` is not a square: `1 ≠ η·s²`.** -/
theorem cubeEta_mul_sq_ne_one (s : 𝐀) : -(1 + 2 * 𝐓) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_cube_coords s
  have hk := cubeEta_mul_sq_coords U V W s hs
  rw [h] at hk
  have hz : algebraMap ℚ 𝐀 (2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W - 1) +
      algebraMap ℚ 𝐀 (-(U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2)) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := cube_coords_eq_zero _ _ _ hz
  exact no_rat_cube_one U V W (by linear_combination -h2) (by linear_combination -h1)
    (by linear_combination h0)

end TauTrack.ParityDescent
