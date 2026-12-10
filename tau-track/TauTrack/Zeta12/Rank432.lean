module

public import TauTrack.ParityDescent.Rank27
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# `y² = x³ − 16` has rank 0: the twist of 27a3 by `χ₋₄`

`E_ρ : y² + y = x³` (27a3) is `y² = x³ + 16` after `(x, y) ↦ (4x, 8y + 4)`. Its quadratic twist by
`χ₋₄` (`d = −1`) is `E' : y² = x³ − 16`, of conductor `432 = 2⁴·3³`; the twist by `χ₁₂` (`d = 3`),
`y² = x³ + 432`, has the same `L`-function, because `χ₁₂ = χ₋₄χ₋₃` and the twist by `χ₋₃` is
invisible on `E_ρ` (`Zeta12/Twists.lean`). So `E'` is the new curve on the `χ₋₄` and `χ₁₂` rows of
the `ℚ(ζ₁₂)` table for `E_ρ`.

The model `W : y² = x³ − 1/4` (`(x, y) ↦ (x/4, y/8)`, `u = 2`) has the same 2-descent algebra as
27a3: `γ = −2T` satisfies `γ³ = −2`, so `A = ℚ(∛2)` and S52's `Cubic108` applies as it stands, with
`γ` in the place of S52's `β = 2T`. The descent is `ParityDescent/Rank27.lean` with one change:

* the unit `η = −(1 + γ) = 2T − 1` has norm 1, and a point of class `[η]` would solve
  `i = 0`, `2·ii = −d²` (S52's `i`, `ii` in the coordinates `s = U + Vγ + Wγ²`). Modulo 4 this
  forces every coordinate to be even, so there is no such point: a descent at 2
  (`no_rat_cube_point_neg`; S52's was `2·ii = d²`).

* `range_μ_curve432Model_eq_bot`: **the image of the descent map is trivial**.
* `finrank_point_curve432`: **`rank E'(ℚ) = 0`**.

Numerics (PARI, `scripts/numerics/zeta12_bsd_twists.py`): `L(E', 1) = 1.5299540370…`, `E'(ℚ)_tors = 0`,
Tamagawa product 1, analytic `Ш = 1`.

Credits: the descent and `ℚ(∛2)` are S52's (`Rank27`, `ParityCube`, `Cubic108`). ZETA12 BSD lead.
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.Descent (placesAboveTwo valuation_two_of_notMem NormClass)
open TauTrack.ParityDescent (placesAboveThree valuation_three_of_notMem exists_common_denominator
  no_rat_cube_one eq_one_or_eq_of_card_le_two)
open scoped NumberField

namespace TauTrack.Zeta12

/-! ### The descent at 2 for the twisted point system -/

/-- Modulo 4, `i = 0` and `2·ii = −d²` force every coordinate to be even. -/
theorem even_of_cube_point_neg_mod_four : ∀ a b c d : ZMod 4,
    b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 = 0 →
    2 * (a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2) = -d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

private theorem exists_eq_two_mul_four {a : ℤ} (h : (2 : ZMod 4) * (a : ZMod 4) = 0) :
    ∃ a' : ℤ, a = 2 * a' := by
  have h4 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp h4
  exact ⟨k, by omega⟩

/-- **The descent at 2.** In integers, `i = 0` and `2·ii = −d²` force `d = 0`. -/
theorem int_cube_point_neg_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 = 0 →
    2 * (a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2) = -d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    push_cast at e1 e2
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_cube_point_neg_mod_four _ _ _ _ e1 e2
    obtain ⟨a', rfl⟩ := exists_eq_two_mul_four ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul_four hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul_four hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul_four hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_)
    · linarith
    · linarith

/-- **No rational point of `y² = x³ − 1/4` has class `η`**: `i = 0`, `ii = −1/2` has no rational
solution. -/
theorem no_rat_cube_point_neg (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2 = 0)
    (h2 : U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2 = -1 / 2) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_cube_point_neg_descent _ a b c d rfl ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c - 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((2 * (a ^ 2 + 2 * a * b - 4 * b * c - 2 * c ^ 2) : ℤ) : ℚ) = ((-d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination 2 * (d : ℚ) ^ 2 * h2
    exact_mod_cast this

/-! ### The model `y² = x³ − 1/4` and its algebra `ℚ(∛2)` -/

/-- The model `y² = x³ − 1/4` of `y² = x³ − 16` (after `(x, y) ↦ (x/4, y/8)`). -/
abbrev curve432Model : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -1 / 4⟩

theorem f_curve432Model : curve432Model.toAffine.f = X ^ 3 + C (-1 / 4) := by
  simp only [Affine.f, map_zero, zero_mul, add_zero]

local notation "𝐀" => curve432Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve432Model.toAffine.f

/-- `4T³ − 1 = 0`: with `γ = −2T`, `γ³ = −2`. -/
theorem root_A_curve432Model_eq : 4 * 𝐓 ^ 3 - 1 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C (-1 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve432Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, aeval_C] at h
  have h4 : (4 : 𝐀) * algebraMap ℚ 𝐀 (-1 / 4) = -1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h4

/-- The unit `η = −(1 − 2T) = −(1 + γ)` of `A`, with inverse `1 − γ + γ²`. -/
noncomputable def cubeEta432 : curve432Model.toAffine.Aˣ where
  val := -(1 + -2 * 𝐓)
  inv := 1 - -2 * 𝐓 + 4 * 𝐓 ^ 2
  val_inv := by linear_combination 2 * root_A_curve432Model_eq
  inv_val := by linear_combination 2 * root_A_curve432Model_eq

theorem val_cubeEta432 : (cubeEta432 : 𝐀) = -(1 + -2 * 𝐓) := rfl

/-- Every element of `A` is `U + Vγ + Wγ²` with `γ = −2T` and rational `U`, `V`, `W`. -/
theorem exists_cube_coords432 (s : 𝐀) : ∃ U V W : ℚ,
    s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * (-2 * 𝐓) + algebraMap ℚ 𝐀 W * (-2 * 𝐓) ^ 2 := by
  have hmonic := curve432Model.toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk curve432Model.toAffine.f (p %ₘ curve432Model.toAffine.f) =
      AdjoinRoot.mk curve432Model.toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk curve432Model.toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ curve432Model.toAffine.f).degree ≤ 2 := by
    have h1 : curve432Model.toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f curve432Model.toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ curve432Model.toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : ℚ,
      p %ₘ curve432Model.toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0, -(c1 / 2), c2 / 4, ?_⟩
  rw [← hs, hq]
  have h2 : algebraMap ℚ 𝐀 (c1 / 2) * 2 = algebraMap ℚ 𝐀 c1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]
    congr 1
    ring
  have h4 : algebraMap ℚ 𝐀 (c2 / 4) * 4 = algebraMap ℚ 𝐀 c2 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]
    congr 1
    ring
  simp only [map_add, map_mul, map_pow, map_neg, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [AdjoinRoot.algebraMap_eq] at h2 h4
  linear_combination -𝐓 * h2 - 𝐓 ^ 2 * h4

/-- `1`, `γ`, `γ²` are linearly independent over `ℚ` in `A`. -/
theorem cube_coords_eq_zero432 (c0 c1 c2 : ℚ)
    (h : algebraMap ℚ 𝐀 c0 + algebraMap ℚ 𝐀 c1 * (-2 * 𝐓) + algebraMap ℚ 𝐀 c2 * (-2 * 𝐓) ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hpoly : AdjoinRoot.mk curve432Model.toAffine.f
      (C (4 * c2) * X ^ 2 + C (-2 * c1) * X + C c0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, map_neg, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq, map_ofNat]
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

/-- **`η·s²` in coordinates.** With `s = U + Vγ + Wγ²`, `−(1 + γ)·s² = iii − ii·γ − i·γ²`. -/
theorem cubeEta432_mul_sq_coords (U V W : ℚ) (s : 𝐀)
    (hs : s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * (-2 * 𝐓) + algebraMap ℚ 𝐀 W * (-2 * 𝐓) ^ 2) :
    -(1 + -2 * 𝐓) * s ^ 2 =
      algebraMap ℚ 𝐀 (2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W) +
      algebraMap ℚ 𝐀 (-(U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (-2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2)) * (-2 * 𝐓) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap ℚ 𝐀 U = u
  generalize algebraMap ℚ 𝐀 V = v
  generalize algebraMap ℚ 𝐀 W = w
  linear_combination (-2 * (-(2 * v * w + v ^ 2 + 2 * u * w) - (w ^ 2 + 2 * v * w) * (-2 * 𝐓) -
    w ^ 2 * (-2 * 𝐓) ^ 2)) * root_A_curve432Model_eq

/-- **No rational `x` has `x − T = η·s²`.** -/
theorem cubeEta432_mul_sq_ne_point (s : 𝐀) (x : ℚ) :
    -(1 + -2 * 𝐓) * s ^ 2 ≠ algebraMap ℚ 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_cube_coords432 s
  have hk := cubeEta432_mul_sq_coords U V W s hs
  rw [h] at hk
  have half : algebraMap ℚ 𝐀 (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]
    norm_num
  have hz : algebraMap ℚ 𝐀 (2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W - x) +
      algebraMap ℚ 𝐀 (-(U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2) - 1 / 2) * (-2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2)) * (-2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk + 𝐓 * half
  obtain ⟨-, h1, h2⟩ := cube_coords_eq_zero432 _ _ _ hz
  exact no_rat_cube_point_neg U V W (by linear_combination -h2) (by linear_combination -h1)

/-- **`η` is not a square: `1 ≠ η·s²`.** -/
theorem cubeEta432_mul_sq_ne_one (s : 𝐀) : -(1 + -2 * 𝐓) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_cube_coords432 s
  have hk := cubeEta432_mul_sq_coords U V W s hs
  rw [h] at hk
  have hz : algebraMap ℚ 𝐀 (2 * V ^ 2 + 4 * U * W - U ^ 2 + 4 * V * W - 1) +
      algebraMap ℚ 𝐀 (-(U ^ 2 + 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (-2 * 𝐓) +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W - 2 * W ^ 2)) * (-2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := cube_coords_eq_zero432 _ _ _ hz
  exact no_rat_cube_one U V W (by linear_combination -h2) (by linear_combination -h1)
    (by linear_combination h0)



/-! ### The curve `y² = x³ − 16` and the model `y² = x³ − 1/4` -/

/-- The curve `y² = x³ − 16`, the twist of 27a3 by `χ₋₄` (conductor 432 = 2⁴·3³). -/
abbrev curve432 : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, -16⟩

instance : curve432Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve432Model : curve432Model.Δ = -27 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve432Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve432Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `(x, y) ↦ (x/4, y/8)` (`u = 2`, `r = s = t = 0`) from `y² = x³ − 16`. -/
def variableChange432 : VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩

theorem variableChange432_smul : variableChange432 • curve432.baseChange ℚ = curve432Model := by
  ext <;> simp [variableChange432, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve432] <;> norm_num

theorem discr_f_curve432Model : curve432Model.toAffine.f.discr = -(27 / 16) := by
  rw [f_curve432Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C]

/-! ### The cubic field: `f` is irreducible and `γ = −2T` is a root of `X³ + 2` -/

private theorem irreducible_map_cubic108' :
    Irreducible ((X ^ 3 + 2 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h7 := congrArg (Int.cast : ℤ → ZMod 7) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h7
    generalize (m : ZMod 7) = y at h7
    revert y
    decide

/-- `X³ + 2` is irreducible over `ℤ` (no root modulo 7, and Gauss's lemma). -/

theorem irreducible_cubic108_int' : Irreducible (X ^ 3 + 2 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 + 2 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic108'

/-- `X³ + 2` is irreducible over `ℚ`. -/
theorem irreducible_cubic108_rat' : Irreducible (X ^ 3 + 2 : ℚ[X]) := by
  simpa using irreducible_map_cubic108'

/-- `f` has no rational root: a root `x` would give the root `−2x` of `X³ + 2`. -/
theorem eval_f_curve432Model_ne_zero (x : ℚ) : curve432Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve432Model]
  intro hx
  have hroot : IsRoot (X ^ 3 + 2 : ℚ[X]) (-2 * x) := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C, eval_ofNat] at hx ⊢
    linear_combination (-8) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic108_rat' hroot)
  have h3 : (X ^ 3 + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f = X³ − 1/4` is irreducible over `ℚ`. -/

theorem irreducible_f_curve432Model : Irreducible curve432Model.toAffine.f := by
  have hd : curve432Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve432Model_ne_zero x hx

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve432Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve432Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve432Model p.dvd

theorem coe_factor_curve432Model (p : curve432Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C (-1 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve432Model

instance (p : curve432Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve432Model_eq (p : curve432Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - 1 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 + C (-1 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve432Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp at h
  linear_combination h

/-- **The generator `γ = −2T` of the field factor**, an integer of minimal polynomial `X³ + 2` that
generates the field: the hypotheses of `Cubic108`. -/

theorem exists_generator_curve432Model (p : curve432Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = -2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve432Model_eq p
  have hri : _root_.IsIntegral ℤ (-2 * r) := ⟨X ^ 3 + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_pow, aeval_X, map_ofNat]
    linear_combination (-8) * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨-2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = -2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination (-8) * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic108_int'
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = ((-2)⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℚ (AdjoinRoot (p : ℚ[X]))) 2,
        ← map_neg, ← map_mul]
      norm_num
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified, at 2 and at 3 too -/

theorem valuation_a₂_curve432Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve432Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]
  exact zero_le

theorem valuation_a₄_curve432Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve432Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]
  exact zero_le

theorem valuation_a₆_curve432Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve432Model.toAffine.a₆ = 1 := by
  change v.valuation ℚ (-1 / 4) = 1
  rw [neg_div, Valuation.map_neg, one_div, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, valuation_two_of_notMem hv,
    one_pow, inv_one]

/-- Away from 2 and 3 the discriminant `−27/16` of `f` is a unit. -/
theorem valuation_discr_curve432Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (h2 : v ∉ placesAboveTwo) (h3 : v ∉ placesAboveThree) :
    v.valuation ℚ curve432Model.toAffine.f.discr = 1 := by
  rw [discr_f_curve432Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (27 : ℚ) = 3 ^ 3 by norm_num, map_pow, valuation_three_of_notMem h3,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem h2, one_pow, one_pow,
    inv_one, mul_one]


/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_curve432Model (p : curve432Model.toAffine.f.Factors) :
    IsIntegralClosure (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve432Model (p : curve432Model.toAffine.f.Factors) :
    curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve432Model (p : curve432Model.toAffine.f.Factors)
    (b : curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve432Model p b) =
      algebraMap (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring**, for `ℚ(∛2)`. -/
theorem two_dvd_of_mem_primesAboveTwo_curve432Model (p : curve432Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : HeightOneSpectrum.under (𝓞 ℚ) w ∈ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by

  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve432Model p
  let e := factorEquivCurve432Model p
  have he := algebraMap_factorEquivCurve432Model p
  have h2w : (2 : curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveTwo, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := TauTrack.ParityDescent.Cubic108.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.Descent.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, TauTrack.ParityDescent.Cubic108.norm_generator hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (TauTrack.ParityDescent.Cubic108.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- **The parity at 3**: `(1 − γ)` is the only prime above 3 and has norm 3. -/
theorem two_dvd_of_mem_primesAboveThree_curve432Model (p : curve432Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : HeightOneSpectrum.under (𝓞 ℚ) w ∈ placesAboveThree)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve432Model p
  let e := factorEquivCurve432Model p
  have he := algebraMap_factorEquivCurve432Model p
  have h3w : (3 : curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (3 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff, placesAboveThree, Set.mem_setOf_eq] using hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm (1 - θ)} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h3 : (3 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h3w
      rwa [map_ofNat] at h
    have hspan := TauTrack.ParityDescent.Cubic108.eq_span_one_sub_of_three_mem hmin hgen hP h3
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm (1 - θ)} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.ParityDescent.two_dvd_toAdd_valuationOfNeZero_of_isSquare 3 w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 3 (Algebra.norm ℚ ((1 - θ : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, TauTrack.ParityDescent.Cubic108.norm_one_sub_generator hmin hgen,
      show ((3 : ℤ) : ℚ) = (3 : ℚ) by norm_num]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {1 - θ} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 3 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact TauTrack.ParityDescent.Cubic108.not_three_dvd_norm_of_notMem_span_one_sub hmin hgen ha' (by exact_mod_cast h)


/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_curve432Model (u : curve432Model.toAffine.Aˣ)
    (hN : curve432Model.toAffine.normM (u : curve432Model.toAffine.M) = 1)
    (p : curve432Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve432Model.toAffine.f_ne_zero
      curve432Model.toAffine.squarefree_f p (u : curve432Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve432Model.toAffine.f_ne_zero
    curve432Model.toAffine.squarefree_f (u : curve432Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm


open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_curve432Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve432Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve432Model.toAffine.selmerGroup₂_le_selmerGroupA Loc
    (S := placesAboveTwo ∪ placesAboveThree)
    (fun v _ ↦ valuation_a₂_curve432Model v)
    (fun v _ ↦ valuation_a₄_curve432Model v)
    (fun v hv ↦ (valuation_a₆_curve432Model_of_notMem fun h ↦ hv (Or.inl h)).le)
    (fun v hv ↦ by
      rw [valuation_discr_curve432Model_of_notMem (fun h ↦ hv (Or.inl h))
        (fun h ↦ hv (Or.inr h)), ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by norm_num)) hm
  have hN := ((curve432Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (placesAboveTwo ∪ placesAboveThree)
  · have hw' : HeightOneSpectrum.under (𝓞 ℚ) w ∈ placesAboveTwo ∪ placesAboveThree := by
      simpa only [HeightOneSpectrum.mem_primesAbove_iff] using hw
    rcases hw' with h | h
    · exact two_dvd_of_mem_primesAboveTwo_curve432Model p w h _
        (by simpa using isSquare_norm_projFactor_curve432Model u hN p)
    · exact two_dvd_of_mem_primesAboveThree_curve432Model p w h _
        (by simpa using isSquare_norm_projFactor_curve432Model u hN p)
  · exact hSp w hw


/-! ### `#A(∅, 2) = 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic108`). -/
theorem card_selmerGroupA_empty_curve432Model :
    Nat.card (curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve432Model (default : curve432Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (TauTrack.ParityDescent.Cubic108.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (TauTrack.ParityDescent.Cubic108.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The unit `η = −(1 − 2T)` -/


/-- `N(−(1 − 2T)) = (−2)³ · f(1/2) = 1`. -/
theorem norm_cubeEta432 : Algebra.norm ℚ (cubeEta432 : 𝐀) = 1 := by
  have h : (cubeEta432 : 𝐀) = algebraMap ℚ 𝐀 (-2) *
      (AdjoinRoot.of curve432Model.toAffine.f (1 / 2) - 𝐓) := by
    rw [val_cubeEta432, ← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul,
      show (-2 : ℚ) * (1 / 2) = -1 by norm_num]
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hfin : finrank ℚ 𝐀 = 3 := by
    rw [(AdjoinRoot.powerBasis curve432Model.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_f]
  rw [h, map_mul, Algebra.norm_algebraMap, hfin,
    AdjoinRoot.norm_algebraMap_sub_root curve432Model.toAffine.monic_f, f_curve432Model]
  norm_num

/-- `η` is a unit of the ring of integers, so its class is unramified everywhere. -/
theorem cubeEta432_mem_selmerGroupA :
    ((cubeEta432 : curve432Model.toAffine.Aˣ) : curve432Model.toAffine.M) ∈
      curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve432Model p
  have hθ' : algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) θ =
      -2 * AdjoinRoot.root (p : ℚ[X]) := hθ
  have heq := TauTrack.ParityDescent.Cubic108.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨-(1 + θ), 1 - θ + θ ^ 2, by linear_combination (-1) * heq, by linear_combination (-1) * heq⟩
  have hb : Units.map (algebraMap (curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve432Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve432Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve432Model.toAffine.f_ne_zero
        curve432Model.toAffine.squarefree_f p).toRingHom.toMonoidHom cubeEta432 := by
    ext
    have hroot := AdjoinRoot.projFactor_mk curve432Model.toAffine.f_ne_zero
      curve432Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    have hproj : AdjoinRoot.projFactor curve432Model.toAffine.f_ne_zero
        curve432Model.toAffine.squarefree_f p (-(1 + -2 * 𝐓)) =
        -(1 + -2 * AdjoinRoot.root (p : ℚ[X])) := by
      simp only [map_neg, map_add, map_mul, map_ofNat, map_one, hroot]
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquivCurve432Model, RingEquiv.apply_symm_apply, val_cubeEta432]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (-(1 + θ)) = _
    rw [map_neg, map_add, map_one, hθ']
    exact hproj.symm
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2


/-! ### The descent image is trivial -/

/-- The class of `η` is not trivial. -/
theorem cubeEta432_ne_one : ((cubeEta432 : curve432Model.toAffine.Aˣ) : curve432Model.toAffine.M) ≠ 1 := by
  intro h
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h
  obtain ⟨z, hz⟩ := h
  have hu : (cubeEta432 : 𝐀) * ((cubeEta432⁻¹ : curve432Model.toAffine.Aˣ) : 𝐀) = 1 := Units.mul_inv _
  have key : (cubeEta432 : 𝐀) * (z * ((cubeEta432⁻¹ : curve432Model.toAffine.Aˣ) : 𝐀)) ^ 2 = 1 := by
    rw [mul_pow, hz]
    linear_combination ((cubeEta432 : 𝐀) * ((cubeEta432⁻¹ : curve432Model.toAffine.Aˣ) : 𝐀) + 1) * hu
  exact cubeEta432_mul_sq_ne_one _ key

open scoped Classical in
/-- **The class of `η` is not the class of a rational point.** -/
theorem cubeEta432_notMem_range_μ [DecidableEq ℚ] :
    ((cubeEta432 : curve432Model.toAffine.Aˣ) : curve432Model.toAffine.M) ∉
      (μ (W := curve432Model.toAffine)).range := by
  rintro ⟨P, hP⟩
  have hP' : curve432Model.toAffine.μ₀ (Multiplicative.toAdd P) =
      ((cubeEta432 : curve432Model.toAffine.Aˣ) : curve432Model.toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    exact cubeEta432_ne_one hP'.symm
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_curve432Model_ne_zero x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : (cubeEta432 : curve432Model.toAffine.Aˣ) =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_curve432Model_ne_zero x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_curve432Model_ne_zero x)).unit)⁻¹ *
            cubeEta432 := hz
      rw [hz', mul_inv_cancel_left]
    have hval := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, val_cubeEta432, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hval
    refine cubeEta432_mul_sq_ne_point ((z⁻¹ : curve432Model.toAffine.Aˣ) : 𝐀) x ?_
    rw [hval, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]


open scoped Classical in
/-- **An unramified class of square norm is `1` or `[η]`.** `A(∅, 2)` has four elements, the norm
class is non-trivial at `−1`, so its kernel has at most two, and `1 ≠ [η]` lie in it. -/
theorem eq_one_or_eq_cubeEta432 {m : curve432Model.toAffine.M}
    (hmA : m ∈ curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve432Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((cubeEta432 : curve432Model.toAffine.Aˣ) : curve432Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve432Model
  have : Finite (curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve432Model.toAffine.normM.domRestrict
      (curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve432Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve432Model.toAffine.normM (QuotientGroup.mk (-1 : curve432Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
          Set NormClass) := by
      intro x hx
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Subgroup.one_mem _
      · exact ⟨n, rfl⟩
    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)
    rw [Set.ncard_coe_finset, hs] at h
    rwa [← Nat.card_coe_set_eq] at h
  have hmul := Subgroup.card_ker_mul_card_range
    (G := curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  -- the class of `η` in the kernel
  let e : φ.ker := ⟨⟨_, cubeEta432_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]
    change curve432Model.toAffine.normM (cubeEta432 : curve432Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_cubeEta432]⟩⟩
  have he : e ≠ 1 := fun h ↦ cubeEta432_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve432Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by
    rw [MonoidHom.mem_ker]
    exact hN⟩
  rcases eq_one_or_eq_of_card_le_two hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve432Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve432Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve432Model.toAffine.M)) h)

open scoped Classical in
/-- **The image of the descent map of `y² = x³ − 16` is trivial**: every rational point is twice a rational
point. A class in the image is unramified and of square norm, so it is `1` or `[η]`; and `[η]` is
not the class of a point. -/
theorem range_μ_curve432Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve432Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve432Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rcases eq_one_or_eq_cubeEta432 (selmerGroup₂_curve432Model_le_selmerGroupA_empty _ hSel)
    ((curve432Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp hSel).1 with h | h
  · exact h
  · exact absurd (h ▸ hm) (@cubeEta432_notMem_range_μ fun a b ↦ Classical.propDecidable (a = b))

/-! ### The rank -/

/-- The points of the model and of `y² = x³ − 16` correspond under `(x, y) ↦ (x/4, y/8)`. -/
noncomputable def pointEquiv432 :
    curve432Model.toAffine.Point ≃+ (curve432.baseChange ℚ).toAffine.Point := by
  rw [← variableChange432_smul]
  exact Point.addEquivVariableChange (curve432.baseChange ℚ) variableChange432

/-- The rank of the model is 0, whichever decidable equality the group law uses. -/
theorem finrank_point_curve432Model [inst : DecidableEq ℚ] :
    finrank ℤ curve432Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve432Model.toAffine.Point :=
    fg_point_of_numberField (W := curve432Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve432Model.toAffine.card_range_μ
  rw [@range_μ_curve432Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

/-- **The rank of `y² = x³ − 16` over `ℚ` is 0.** -/
theorem finrank_point_curve432 :
    finrank ℤ (curve432.baseChange ℚ).toAffine.Point = 0 := by
  rw [← pointEquiv432.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve432Model



end TauTrack.Zeta12
