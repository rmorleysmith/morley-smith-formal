module

public import TauTrack.ParityDescent.Selmer11
public import TauTrack.ParityDescent.CubicCoords
public import TauTrack.Descent.Rank37
import TauCeti.Algebra.Group.PowMonoidHom

/-!
# 37a1: the cut at the real place, replaced by parity at 2

S51 stage 9(c) bounded the 2-Selmer group of `W : y² = x³ − x + 1/4` (37a1) by 2 using the real
numbers: on the four unramified classes of square norm, the sign at the smallest real root removes
`t = θ − 1` and its product with the class of `(0, 0)`. Here the same two classes are removed at
the prime 2, by the method of `Rank11`.

* In the coordinates `4s = U + Vθ + Wθ²` (`θ = 2T`, `θ³ − 4θ + 2 = 0`),
  `16(θ − 1)s² = r₀ + r₁θ + r₂θ²` with three quadratic forms, and "`x − T = t·s²`" is `r₂ = 0`,
  `r₁ = −8`. Modulo 4, in lowest terms, there is no solution (`no_point37_of_valuationSubring`).
* `unitT37_notMem_localCondition`: `[t]` fails the local condition at 2.
* The other class needs no computation: the local condition is a subgroup and contains the class
  of the point `(0, 0)`, so it contains `t·μ(0, 0)` only if it contains `t`.
* `card_selmerGroup₂_curve37Model_le_two_anyLoc`: **`#Sel₂(W/ℚ) ≤ 2` for every family of
  auxiliary local conditions**; no real place is used. `card_selmerGroup₂_curve37Model_eq_two_anyLoc`.

S52 step 1(d) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.Descent
open scoped NumberField

namespace TauTrack.ParityDescent

/-! ### The two systems for the class `t` -/

/-- Modulo 4, the equations of a point with class `t` force every coordinate to be even. -/
theorem even_of_point37_mod_four : ∀ a b c d : ZMod 4,
    -6 * c ^ 2 + 8 * b * c - b ^ 2 - 2 * a * c + 2 * a * b = 0 →
    2 * (18 * c ^ 2 - 12 * b * c + 4 * b ^ 2 + 8 * a * c - 2 * a * b + a ^ 2) + d ^ 2 = 0 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- Modulo 4, the equations of "`t` is a square" force every coordinate to be even. -/
theorem even_of_one37_mod_four : ∀ a b c d : ZMod 4,
    -6 * c ^ 2 + 8 * b * c - b ^ 2 - 2 * a * c + 2 * a * b = 0 →
    18 * c ^ 2 - 12 * b * c + 4 * b ^ 2 + 8 * a * c - 2 * a * b + a ^ 2 = 0 →
    -8 * c ^ 2 + 4 * b * c - 2 * b ^ 2 - 4 * a * c - a ^ 2 = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

section ValuationSubring

variable {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- No point with class `t` over a field whose valuation ring reduces modulo 4. -/
theorem no_point37_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h1 : -6 * W ^ 2 + 8 * V * W - V ^ 2 - 2 * U * W + 2 * U * V = 0)
    (h2 : 2 * (18 * W ^ 2 - 12 * V * W + 4 * V ^ 2 + 8 * U * W - 2 * U * V + U ^ 2) + D ^ 2 = 0) :
    False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : -6 * c ^ 2 + 8 * b * c - b ^ 2 - 2 * a * c + 2 * a * b = 0 := by
    apply Subtype.ext
    push_cast
    change -6 * (W * t) ^ 2 + 8 * (V * t) * (W * t) - (V * t) ^ 2 - 2 * (U * t) * (W * t) +
      2 * (U * t) * (V * t) = 0
    linear_combination t ^ 2 * h1
  have e2 : 2 * (18 * c ^ 2 - 12 * b * c + 4 * b ^ 2 + 8 * a * c - 2 * a * b + a ^ 2) + d ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change 2 * (18 * (W * t) ^ 2 - 12 * (V * t) * (W * t) + 4 * (V * t) ^ 2 + 8 * (U * t) * (W * t) -
      2 * (U * t) * (V * t) + (U * t) ^ 2) + (D * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_point37_mod_four _ _ _ _ E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

/-- `t` is not a square over a field whose valuation ring reduces modulo 4. -/
theorem no_one37_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h1 : -6 * W ^ 2 + 8 * V * W - V ^ 2 - 2 * U * W + 2 * U * V = 0)
    (h2 : 18 * W ^ 2 - 12 * V * W + 4 * V ^ 2 + 8 * U * W - 2 * U * V + U ^ 2 = 0)
    (h3 : -8 * W ^ 2 + 4 * V * W - 2 * V ^ 2 - 4 * U * W - U ^ 2 = D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : -6 * c ^ 2 + 8 * b * c - b ^ 2 - 2 * a * c + 2 * a * b = 0 := by
    apply Subtype.ext
    push_cast
    change -6 * (W * t) ^ 2 + 8 * (V * t) * (W * t) - (V * t) ^ 2 - 2 * (U * t) * (W * t) +
      2 * (U * t) * (V * t) = 0
    linear_combination t ^ 2 * h1
  have e2 : 18 * c ^ 2 - 12 * b * c + 4 * b ^ 2 + 8 * a * c - 2 * a * b + a ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change 18 * (W * t) ^ 2 - 12 * (V * t) * (W * t) + 4 * (V * t) ^ 2 + 8 * (U * t) * (W * t) -
      2 * (U * t) * (V * t) + (U * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have e3 : -8 * c ^ 2 + 4 * b * c - 2 * b ^ 2 - 4 * a * c - a ^ 2 = d ^ 2 := by
    apply Subtype.ext
    push_cast
    change -8 * (W * t) ^ 2 + 4 * (V * t) * (W * t) - 2 * (V * t) ^ 2 - 4 * (U * t) * (W * t) -
      (U * t) ^ 2 = (D * t) ^ 2
    linear_combination t ^ 2 * h3
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  have E3 := congrArg ρ e3
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at E1 E2 E3
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_one37_mod_four _ _ _ _ E1 E2 E3
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

/-- The cubic `θ³ − 4θ + 2` has no root in a field whose valuation ring reduces modulo 4. -/
theorem cubic148_ne_zero_of_valuationSubring (h2 : (2 : L) ≠ 0) (β : L) :
    β ^ 3 - 4 * β + 2 ≠ 0 := by
  intro h
  have key1 : ∀ z : ZMod 4, z ^ 3 - 4 * z + 2 ≠ 0 := by decide
  have key2 : ∀ z : ZMod 4, 1 - 4 * z ^ 2 + 2 * z ^ 3 ≠ 0 := by decide
  rcases O.mem_or_inv_mem β with hβ | hβ
  · let b : O := ⟨β, hβ⟩
    have e : b ^ 3 - 4 * b + 2 = 0 := by
      apply Subtype.ext
      push_cast
      exact h
    have E := congrArg ρ e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E
    exact key1 _ E
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      apply h2
      linear_combination h
    let g : O := ⟨β⁻¹, hβ⟩
    have e : 1 - 4 * g ^ 2 + 2 * g ^ 3 = 0 := by
      apply Subtype.ext
      push_cast
      change 1 - 4 * β⁻¹ ^ 2 + 2 * β⁻¹ ^ 3 = 0
      field_simp
      linear_combination h
    have E := congrArg ρ e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one] at E
    exact key2 _ E

end ValuationSubring

/-! ### The local condition at a field with a valuation ring reducing modulo 4 -/

section Local

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (curve37Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve37Model.baseChange L).toAffine.f

theorem f_curve37Model_baseChange :
    (curve37Model.baseChange L).toAffine.f = X ^ 3 - X + C (algebraMap ℚ L (1 / 4)) := by
  rw [baseChange_f, f_curve37Model]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

theorem root_A37_baseChange_eq : 4 * 𝐓 ^ 3 - 4 * 𝐓 + 1 = 0 := by
  have h : aeval 𝐓 (X ^ 3 - X + C (algebraMap ℚ L (1 / 4)) : L[X]) = 0 := by
    rw [← f_curve37Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at h
  have h4 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (1 / 4)) = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h4

/-- `(θ − 1)·s²` in coordinates, over `L`. -/
theorem t_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : 4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * (2 * 𝐓) + algebraMap L 𝐀 W * (2 * 𝐓) ^ 2) :
    16 * ((2 * 𝐓 - 1) * s ^ 2) =
      algebraMap L 𝐀 (-8 * W ^ 2 + 4 * V * W - 2 * V ^ 2 - 4 * U * W - U ^ 2) +
      algebraMap L 𝐀 (18 * W ^ 2 - 12 * V * W + 4 * V ^ 2 + 8 * U * W - 2 * U * V + U ^ 2) * (2 * 𝐓) +
      algebraMap L 𝐀 (-6 * W ^ 2 + 8 * V * W - V ^ 2 - 2 * U * W + 2 * U * V) * (2 * 𝐓) ^ 2 := by
  have h16 : 16 * ((2 * 𝐓 - 1) * s ^ 2) = (2 * 𝐓 - 1) * (4 * s) ^ 2 := by ring
  rw [h16, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination (2 * ((4 * w ^ 2 - 2 * v * w + v ^ 2 + 2 * u * w) +
    (-w ^ 2 + 2 * v * w) * (2 * 𝐓) + w ^ 2 * (2 * 𝐓) ^ 2)) * root_A37_baseChange_eq L

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- Over `L`, no `x` has `x − T = t·s²`. -/
theorem t_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (2 * 𝐓 - 1) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  have : CharZero L := algebraRat.charZero L
  obtain ⟨U, V, W, hs⟩ := exists_coords_cubic (monic_f _) (natDegree_f _) s
  have hk := t_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (-8 * W ^ 2 + 4 * V * W - 2 * V ^ 2 - 4 * U * W - U ^ 2 - 16 * x) +
      algebraMap L 𝐀 (18 * W ^ 2 - 12 * V * W + 4 * V ^ 2 + 8 * U * W - 2 * U * V + U ^ 2 + 8) *
        (2 * 𝐓) +
      algebraMap L 𝐀 (-6 * W ^ 2 + 8 * V * W - V ^ 2 - 2 * U * W + 2 * U * V) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_cubic (natDegree_f _) _ _ _ hz
  exact no_point37_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (1 / 16) * h2) (by linear_combination (1 / 8) * h1)

/-- Over `L`, `t` is not a square. -/
theorem t_mul_sq_ne_one_baseChange (s : 𝐀) : (2 * 𝐓 - 1) * s ^ 2 ≠ 1 := by
  intro h
  have : CharZero L := algebraRat.charZero L
  obtain ⟨U, V, W, hs⟩ := exists_coords_cubic (monic_f _) (natDegree_f _) s
  have hk := t_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (-8 * W ^ 2 + 4 * V * W - 2 * V ^ 2 - 4 * U * W - U ^ 2 - 16) +
      algebraMap L 𝐀 (18 * W ^ 2 - 12 * V * W + 4 * V ^ 2 + 8 * U * W - 2 * U * V + U ^ 2) * (2 * 𝐓) +
      algebraMap L 𝐀 (-6 * W ^ 2 + 8 * V * W - V ^ 2 - 2 * U * W + 2 * U * V) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_cubic (natDegree_f _) _ _ _ hz
  exact no_one37_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (1 / 16) * h2) (by linear_combination (1 / 16) * h1)
    (by linear_combination (1 / 16) * h0)

/-- Over `L`, `f` has no root. -/
theorem eval_f37_baseChange_ne_zero (x : L) :
    (curve37Model.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve37Model_baseChange]
  intro hx
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C] at hx
  have h4 : (4 : L) * algebraMap ℚ L (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  refine cubic148_ne_zero_of_valuationSubring O ρ two_ne_zero (2 * x) ?_
  linear_combination 8 * hx - 2 * h4

open scoped Classical in
/-- **The class of `t = θ − 1` fails the local condition at `L`.** -/
theorem unitT37_notMem_localCondition :
    ((unitT37 : curve37Model.toAffine.Aˣ) : curve37Model.toAffine.M) ∉
      curve37Model.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  have hroot : curve37Model.toAffine.mapA L (AdjoinRoot.root curve37Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have hval : ((Units.map (curve37Model.toAffine.mapA L).toMonoidHom unitT37 : 𝐀ˣ) : 𝐀) =
      2 * 𝐓 - 1 := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitT37, map_sub,
      map_mul, map_ofNat, map_one, hroot]
  set uL : 𝐀ˣ := Units.map (curve37Model.toAffine.mapA L).toMonoidHom unitT37 with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve37Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve37Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve37Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact t_mul_sq_ne_one_baseChange O ρ _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f37_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f37_baseChange_ne_zero O ρ x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f37_baseChange_ne_zero O ρ x)).unit)⁻¹ * uL := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine t_mul_sq_ne_point_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end Local

/-! ### The Selmer group, with no real place -/

open scoped Classical in
/-- **`#Sel₂(W/ℚ) ≤ 2` for 37a1, for every family of auxiliary local conditions.** The unramified
classes form a group of order 8; those of square norm miss `−1`, so there are at most 4; the
Selmer classes among them miss `t`, which fails at 2, so there are at most 2. -/
theorem card_selmerGroup₂_curve37Model_le_two_anyLoc {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 2 := by
  have hA := card_selmerGroupA_empty_curve37Model
  have : Finite (curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  -- the unramified classes of square norm
  let N : Subgroup curve37Model.toAffine.M :=
    curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ⊓ (curve37Model.toAffine.normM).ker
  have hNA : N ≤ curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := inf_le_left
  have hN : 2 * Nat.card N ≤ Nat.card (curve37Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) := by
    refine two_mul_card_le_of_notMem hNA (curve37Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅) ?_
    intro h
    have h1 : curve37Model.toAffine.normM (QuotientGroup.mk (-1 : curve37Model.toAffine.Aˣ)) = 1 :=
      MonoidHom.mem_ker.mp h.2
    rw [normM_neg_one, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have : Finite N := Finite.of_injective _ (Subgroup.inclusion_injective hNA)
  have hSN : curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤ N := fun m hm ↦
    ⟨selmerGroup₂_curve37Model_le_selmerGroupA_empty Loc hm,
      MonoidHom.mem_ker.mpr ((curve37Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1⟩
  have htN : ((unitT37 : curve37Model.toAffine.Aˣ) : curve37Model.toAffine.M) ∈ N := by
    refine ⟨unitT37_mem_selmerGroupA, MonoidHom.mem_ker.mpr ?_⟩
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_unitT37]⟩
  have htS : ((unitT37 : curve37Model.toAffine.Aˣ) : curve37Model.toAffine.M) ∉
      curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := fun h ↦
    @unitT37_notMem_localCondition _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
      (placeTwo.adicCompletionIntegers ℚ) reductionModFour
      (((curve37Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp h).2.1 placeTwo)
  have hS := two_mul_card_le_of_notMem hSN htN htS
  rw [hA] at hN
  omega

open scoped Classical in
/-- **`#Sel₂(W/ℚ) = 2` for 37a1, for every family of auxiliary local conditions.** -/
theorem card_selmerGroup₂_curve37Model_eq_two_anyLoc {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (curve37Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 2 := by
  refine le_antisymm (card_selmerGroup₂_curve37Model_le_two_anyLoc Loc) ?_
  have h := curve37Model.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [@card_ker_nsmul_two_curve37Model fun a b ↦ Classical.propDecidable (a = b), mul_one,
    @finrank_point_curve37Model fun a b ↦ Classical.propDecidable (a = b)] at h
  simpa using h

end TauTrack.ParityDescent
