module

public import TauTrack.ParityDescent.Rank27
public import TauTrack.ParityDescent.Descent27Valuation

/-!
# The 2-descent of 27a3: the class of `ε = ∛2 − 1` fails the local condition at 2

Over any field `L ⊇ ℚ` with a valuation `v`, `v(2) = exp(−1)` (in the application, `ℚ₂` as the
completion of `ℚ` at 2), the class of `η = ε = −1 − 2T` in the étale algebra `L[T]⧸(T³ + 1/4)` is not
the image of an `L`-point of `y² = x³ + 1/4`:

* the image of `O` is `1`, and `ε·w² = 1` is impossible;
* the image of `(x, y)` is `x − T` (`x³ + 1/4 ≠ 0` by valuation parity), and `ε·w² = x − T` is
  impossible.

With `t = −2T` (`t³ = 2`, `ε = t − 1`) and `w = A + Bt + Ct²`, the coefficients of `ε·w²` give
the two quadratic equations of `ParityDescent/Descent27Valuation.lean` in `(A, −2B, 4C)`, which have no solution
of the required shape for a valuation with `v(2) = exp(−1)` (`not_Q2_and_Q1_eq_two`,
`not_Q2_and_Q1_eq_zero`).

Headline: `cubeEta_notMem_localCondition`. The model `y² = x³ + 1/4` (`curve27a3Model`) and the
unit `η = −(1 + 2T)` (`cubeEta`) are S52's (`ParityDescent/ParityCube.lean`, `ParityDescent/Rank27.lean`).

S56, the 2-descent of 27a3 (`docs/batches/S56-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero

namespace TauTrack.ParityDescent.Descent27

open TauTrack.ParityDescent

section Cubic

variable {L : Type*} [Field L] [CharZero L] {f : L[X]} (hf : f = X ^ 3 + C (1 / 4 : L))
include hf

local notation "α" => algebraMap L (AdjoinRoot f)
local notation "r" => AdjoinRoot.root f

omit [CharZero L] in
theorem natDegree_cubic : f.natDegree = 3 := by rw [hf]; compute_degree!

omit [CharZero L] in
theorem monic_cubic : f.Monic := by rw [hf]; monicity!

omit [CharZero L] in
/-- Every element of `L[T]⧸(f)` is `a + bT + cT²`. -/
theorem exists_coords (y : AdjoinRoot f) :
    ∃ a b c : L, y = α a + α b * r + α c * r ^ 2 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  have hm := monic_cubic hf
  set g := p %ₘ f with hg
  have hpg : AdjoinRoot.mk f p = AdjoinRoot.mk f g := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ f, by rw [hg, modByMonic_eq_sub_mul_div p f]; ring⟩
  have hdeg : g.natDegree < 3 := by
    rw [← natDegree_cubic hf]
    refine natDegree_modByMonic_lt p hm fun h1 => ?_
    have := natDegree_cubic hf
    rw [h1, natDegree_one] at this
    norm_num at this
  have hgform : g = C (g.coeff 0) + C (g.coeff 1) * X + C (g.coeff 2) * X ^ 2 := by
    ext n
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  refine ⟨g.coeff 0, g.coeff 1, g.coeff 2, ?_⟩
  rw [hpg]
  conv_lhs => rw [hgform]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq]

omit [CharZero L] in
/-- `1, T, T²` are independent over `L`. -/
theorem coords_eq_zero {a b c : L} (h : α a + α b * r + α c * r ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' : AdjoinRoot.mk f (C a + C b * X + C c * X ^ 2) = 0 := by
    simpa only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq] using h
  rw [AdjoinRoot.mk_eq_zero] at h'
  have h0 : C a + C b * X + C c * X ^ 2 = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt h' ?_
    rw [natDegree_cubic hf]
    exact lt_of_le_of_lt (by compute_degree) (by norm_num)
  have e0 := congrArg (fun q : L[X] => q.coeff 0) h0
  have e1 := congrArg (fun q : L[X] => q.coeff 1) h0
  have e2 := congrArg (fun q : L[X] => q.coeff 2) h0
  simp at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-- In `t = −2T`: every element is `A + Bt + Ct²`. -/
theorem exists_coords_t (y : AdjoinRoot f) :
    ∃ A B C' : L, y = α A + α B * (-2 * r) + α C' * (-2 * r) ^ 2 := by
  obtain ⟨a, b, c, rfl⟩ := exists_coords hf y
  refine ⟨a, -b / 2, c / 4, ?_⟩
  have h1 : α (-b / 2) * (-2) = α b := by
    rw [← map_ofNat α 2, ← map_neg, ← map_mul]
    congr 1
    ring
  have h2 : α (c / 4) * 4 = α c := by
    rw [← map_ofNat α 4, ← map_mul]
    congr 1
    ring
  linear_combination (-r) * h1 - r ^ 2 * h2

/-- In `t = −2T`: `1, t, t²` are independent. -/
theorem coords_t_eq_zero {A B C' : L}
    (h : α A + α B * (-2 * r) + α C' * (-2 * r) ^ 2 = 0) : A = 0 ∧ B = 0 ∧ C' = 0 := by
  have h' : α A + α (-2 * B) * r + α (4 * C') * r ^ 2 = 0 := by
    rw [← h]
    simp only [map_mul, map_neg, map_ofNat]
    ring
  obtain ⟨h1, h2, h3⟩ := coords_eq_zero hf h'
  refine ⟨h1, ?_, ?_⟩
  · simpa using h2
  · simpa using h3

/-- `t = −2T` satisfies `t³ = 2`. -/
theorem t_cube : (-2 * r) ^ 3 = 2 := by
  have h : aeval r (X ^ 3 + C (1 / 4 : L)) = 0 := by
    rw [← hf, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [map_add, map_pow, aeval_X, aeval_C] at h
  have hq : α (1 / 4) * 8 = 2 := by
    rw [← map_ofNat α 8, ← map_mul, show (1 / 4 : L) * 8 = 2 by norm_num, map_ofNat]
  linear_combination (-8) * h + hq

variable (v : Valuation L ℤᵐ⁰) (hv2 : v 2 = exp (-1))
include hv2

/-- **`ε·w² ≠ x − T`.** -/
theorem eps_mul_sq_ne_sub (x : L) (w : AdjoinRoot f) : (-1 - 2 * r) * w ^ 2 ≠ α x - r := by
  intro h
  obtain ⟨A, B, C', rfl⟩ := exists_coords_t hf w
  have ht := t_cube hf
  have h2 : 2 * (((-2 * r) - 1) * (α A + α B * (-2 * r) + α C' * (-2 * r) ^ 2) ^ 2) =
      2 * α x + (-2 * r) := by
    rw [show (-2 * r) - 1 = -1 - 2 * r by ring, h]
    ring
  have hz : α (2 * (2 * (B ^ 2 + 2 * A * C') - (A ^ 2 + 4 * B * C')) - 2 * x) +
      α (2 * ((A ^ 2 + 4 * B * C') - (2 * A * B + 2 * C' ^ 2)) - 1) * (-2 * r) +
      α (2 * ((2 * A * B + 2 * C' ^ 2) - (B ^ 2 + 2 * A * C'))) * (-2 * r) ^ 2 = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    linear_combination h2 - (2 * (((-2 * r) - 1) * (2 * α B * α C' + α C' ^ 2 * (-2 * r)) +
      (α B ^ 2 + 2 * α A * α C'))) * ht
  obtain ⟨-, hc1, hc2⟩ := coords_t_eq_zero hf hz
  exact not_Q2_and_Q1_eq_two v hv2 (a := A) (b := -2 * B) (c := 4 * C')
    (by linear_combination 4 * hc2) (by linear_combination 2 * hc1 + 2 * hc2)

/-- **`ε·w² ≠ 1`.** -/
theorem eps_mul_sq_ne_one (w : AdjoinRoot f) : (-1 - 2 * r) * w ^ 2 ≠ 1 := by
  intro h
  obtain ⟨A, B, C', rfl⟩ := exists_coords_t hf w
  have ht := t_cube hf
  have h2 : ((-2 * r) - 1) * (α A + α B * (-2 * r) + α C' * (-2 * r) ^ 2) ^ 2 = 1 := by
    rw [show (-2 * r) - 1 = -1 - 2 * r by ring, h]
  have hz : α (2 * (B ^ 2 + 2 * A * C') - (A ^ 2 + 4 * B * C') - 1) +
      α ((A ^ 2 + 4 * B * C') - (2 * A * B + 2 * C' ^ 2)) * (-2 * r) +
      α ((2 * A * B + 2 * C' ^ 2) - (B ^ 2 + 2 * A * C')) * (-2 * r) ^ 2 = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    linear_combination h2 - ((((-2 * r) - 1) * (2 * α B * α C' + α C' ^ 2 * (-2 * r)) +
      (α B ^ 2 + 2 * α A * α C'))) * ht
  obtain ⟨hc0, hc1, hc2⟩ := coords_t_eq_zero hf hz
  refine not_Q2_and_Q1_eq_zero v hv2 (a := A) (b := -2 * B) (c := 4 * C') ?_
    (by linear_combination 8 * hc2) (by linear_combination 4 * hc1 + 4 * hc2)
  by_contra hne
  push Not at hne
  obtain ⟨hA, hB, hC⟩ := hne
  have hB' : B = 0 := by simpa using hB
  have hC' : C' = 0 := by simpa using hC
  rw [hA, hB', hC'] at hc0
  norm_num at hc0

end Cubic

/-- `x³ + 1/4 ≠ 0` when `v(2) = exp(−1)`: `3·v(x)` is never `2`. -/
theorem cube_add_quarter_ne_zero {L : Type*} [Field L] [CharZero L] (v : Valuation L ℤᵐ⁰)
    (hv2 : v 2 = exp (-1)) (x : L) : x ^ 3 + 1 / 4 ≠ 0 := by
  intro h
  have hx : x ^ 3 * (2 * 2) = -1 := by linear_combination 4 * h
  have hv := congrArg v hx
  rw [map_mul, map_pow, map_mul, hv2, Valuation.map_neg, map_one] at hv
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [h0] at hv
    simp at hv
  · rw [← exp_log h0, ← exp_nsmul, ← exp_add, ← exp_add, ← exp_zero, exp_inj] at hv
    simp only [nsmul_eq_mul] at hv
    omega

/-- **The class of `η = −(1 + 2T) = ∛2 − 1` fails the local condition at 2**: over a field
`L ⊇ ℚ` with a valuation `v(2) = exp(−1)`, it is not the image of an `L`-point of
`y² = x³ + 1/4`. (`η` is S52's `cubeEta`; with `θ = −2T`, `θ³ = 2`, it is `θ − 1`.) -/
theorem cubeEta_notMem_localCondition (L : Type*) [Field L] [Algebra ℚ L]
    (v : Valuation L ℤᵐ⁰) (hv2 : v 2 = exp (-1)) :
    (TauTrack.ParityDescent.cubeEta : TauTrack.ParityDescent.curve27a3Model.toAffine.M) ∉
      TauTrack.ParityDescent.curve27a3Model.toAffine.localCondition L := by
  classical
  have : CharZero L := algebraRat.charZero L
  have hf : (TauTrack.ParityDescent.curve27a3Model⁄L).toAffine.f = X ^ 3 + C (1 / 4 : L) := by
    rw [baseChange_f, TauTrack.ParityDescent.f_curve27a3Model]
    simp
  rw [mem_localCondition_iff, localRes_mk]
  rintro ⟨P, hP⟩
  obtain ⟨Q, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply] at hP
  set εL := Units.map (TauTrack.ParityDescent.curve27a3Model.toAffine.mapA L).toMonoidHom
    TauTrack.ParityDescent.cubeEta with hεL
  have hε : (εL : (TauTrack.ParityDescent.curve27a3Model⁄L).toAffine.A) =
      -1 - 2 * AdjoinRoot.root (TauTrack.ParityDescent.curve27a3Model⁄L).toAffine.f := by
    change TauTrack.ParityDescent.curve27a3Model.toAffine.mapA L (-(1 + 2 * AdjoinRoot.root _)) = _
    rw [← AdjoinRoot.mk_X, map_neg, map_add, map_one, map_mul, map_ofNat, mapA_mk,
      Polynomial.map_X, AdjoinRoot.mk_X]
    ring
  cases Q with
  | zero =>
    rw [← Point.zero_def, μ₀_zero, eq_comm, QuotientGroup.eq_one_iff] at hP
    obtain ⟨w, hw⟩ := hP
    rw [powMonoidHom_apply] at hw
    have hu : εL * (w⁻¹) ^ 2 = 1 := by rw [← hw]; group
    have hu' := congrArg Units.val hu
    rw [Units.val_mul, Units.val_pow_eq_pow_val, hε, Units.val_one] at hu'
    exact eps_mul_sq_ne_one hf v hv2 _ hu'
  | some x y h =>
    have hx : (TauTrack.ParityDescent.curve27a3Model⁄L).toAffine.f.eval x ≠ 0 := by
      rw [hf]
      simpa using cube_add_quarter_ne_zero v hv2 x
    rw [μ₀_some, μX_of_eval_f_ne_zero hx, QuotientGroup.eq] at hP
    obtain ⟨w, hw⟩ := hP
    rw [powMonoidHom_apply] at hw
    set u := (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit
    have hu : εL * (w⁻¹) ^ 2 = u := by rw [inv_pow, hw]; group
    have hu' := congrArg Units.val hu
    rw [Units.val_mul, Units.val_pow_eq_pow_val, hε, IsUnit.unit_spec, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq] at hu'
    exact eps_mul_sq_ne_sub hf v hv2 x _ hu'

end TauTrack.ParityDescent.Descent27
