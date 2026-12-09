module

public import TauTrack.ParityDescent.Rank11
public import TauTrack.Descent.ShaTwo
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.Group.PowMonoidHom

/-!
# The 2-Selmer group of 11a3 is trivial, and `Ш(11a3)[2] = 0`

`ParityDescent/Rank11.lean` shows that the class `[η]` is not the class of a *rational* point. The Selmer group
asks for more: `[η]` must fail to be the class of a point over some completion. It fails at 2.

* Over any field `L ⊇ ℚ` with a valuation ring `O` and a ring homomorphism `ρ : O → ℤ/4`
  (for `ℚ₂`: `ℤ₂ → ℤ/4`), the coordinates of `Rank11` work unchanged, and the two systems of
  `ParityObstruction` have no solution (`no_point_of_valuationSubring`, `no_one_of_valuationSubring`):
  scale the unknowns to be integral with one of them `1`, and reduce modulo 4.
* `unitEta_notMem_localCondition`: `[η]` is not in the local condition at such an `L`.
* `selmerGroup₂_curve11a3Model_eq_bot`: **`Sel₂(W/ℚ) = 1`**, with `L` the completion of `ℚ` at 2
  (Mathlib's `PadicInt.adicCompletionIntegersEquiv` and `PadicInt.toZModPow`).
* `sha_torsionBy_two_curve11a3Model`: **`Ш(W/ℚ)[2] = 0`** for TauCeti's `Ш`, by S51's
  `ShaTwo.sha_torsionBy_two_eq_bot`.

S52 step 1(c) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open scoped NumberField

namespace TauTrack.ParityDescent

section Local

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (curve11a3Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve11a3Model.baseChange L).toAffine.f

theorem f_curve11a3Model_baseChange :
    (curve11a3Model.baseChange L).toAffine.f = X ^ 3 - X ^ 2 + C (algebraMap ℚ L (1 / 4)) := by
  rw [baseChange_f, f_curve11a3Model]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

theorem root_A_baseChange_eq : 4 * 𝐓 ^ 3 - 4 * 𝐓 ^ 2 + 1 = 0 := by
  have h : aeval 𝐓 (X ^ 3 - X ^ 2 + C (algebraMap ℚ L (1 / 4)) : L[X]) = 0 := by
    rw [← f_curve11a3Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at h
  have h4 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (1 / 4)) = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h4

/-- Coordinates over `L`: `4s = U + Vβ + Wβ²` with `β = 2T`. -/
theorem exists_coords_baseChange (s : 𝐀) : ∃ U V W : L,
    4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * (2 * 𝐓) + algebraMap L 𝐀 W * (2 * 𝐓) ^ 2 := by
  have hmonic := (curve11a3Model.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (curve11a3Model.baseChange L).toAffine.f
        (p %ₘ (curve11a3Model.baseChange L).toAffine.f) =
      AdjoinRoot.mk (curve11a3Model.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (curve11a3Model.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (curve11a3Model.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (curve11a3Model.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (curve11a3Model.baseChange L).toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ (curve11a3Model.baseChange L).toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (curve11a3Model.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨4 * c0, 2 * c1, c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
    map_ofNat]
  ring

/-- `1`, `β`, `β²` are linearly independent over `L`. -/
theorem coords_eq_zero_baseChange (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * (2 * 𝐓) + algebraMap L 𝐀 c2 * (2 * 𝐓) ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hpoly : AdjoinRoot.mk (curve11a3Model.baseChange L).toAffine.f
      (C (4 * c2) * X ^ 2 + C (2 * c1) * X + C c0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
      map_ofNat]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- `(1 − β)·s²` in coordinates, over `L`. -/
theorem eta_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : 4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * (2 * 𝐓) + algebraMap L 𝐀 W * (2 * 𝐓) ^ 2) :
    16 * ((1 - 2 * 𝐓) * s ^ 2) =
      algebraMap L 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W) +
      algebraMap L 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (2 * 𝐓) +
      algebraMap L 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * (2 * 𝐓) ^ 2 := by
  have h16 : 16 * ((1 - 2 * 𝐓) * s ^ 2) = (1 - 2 * 𝐓) * (4 * s) ^ 2 := by ring
  rw [h16, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination (2 * ((-2 * w ^ 2 - 2 * v * w - v ^ 2 - 2 * u * w) +
    (-w ^ 2 - 2 * v * w) * (2 * 𝐓) + (-w ^ 2) * (2 * 𝐓) ^ 2)) * root_A_baseChange_eq L

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- Over `L`, no `x` has `x − T = η·s²`. -/
theorem eta_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (1 - 2 * 𝐓) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16 * x) +
      algebraMap L 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2) + 8) * (2 * 𝐓) +
      algebraMap L 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  have : CharZero L := algebraRat.charZero L
  exact no_point_of_valuationSubring O ρ (U / 2) (V / 2) (W / 2) 1 one_ne_zero
    (by linear_combination (-1 / 4) * h2) (by linear_combination (-1 / 4) * h1)

/-- Over `L`, `η` is not a square. -/
theorem eta_mul_sq_ne_one_baseChange (s : 𝐀) : (1 - 2 * 𝐓) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange L s
  have hk := eta_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16) +
      algebraMap L 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * (2 * 𝐓) +
      algebraMap L 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange L _ _ _ hz
  have : CharZero L := algebraRat.charZero L
  exact no_one_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (-1 / 16) * h2) (by linear_combination (-1 / 16) * h1)
    (by linear_combination (1 / 16) * h0)

/-- Over `L`, `f` has no root. -/
theorem eval_f_baseChange_ne_zero (x : L) :
    (curve11a3Model.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve11a3Model_baseChange]
  intro hx
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C] at hx
  have h4 : (4 : L) * algebraMap ℚ L (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  refine cubic44_ne_zero_of_valuationSubring O ρ two_ne_zero (2 * x) ?_
  linear_combination 8 * hx - 2 * h4

open scoped Classical in
/-- **The class of `η` fails the local condition at `L`.** -/
theorem unitEta_notMem_localCondition :
    ((unitEta : curve11a3Model.toAffine.Aˣ) : curve11a3Model.toAffine.M) ∉
      curve11a3Model.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  have hroot : curve11a3Model.toAffine.mapA L (AdjoinRoot.root curve11a3Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have hval : ((Units.map (curve11a3Model.toAffine.mapA L).toMonoidHom unitEta : 𝐀ˣ) : 𝐀) =
      1 - 2 * 𝐓 := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitEta, map_sub,
      map_mul, map_ofNat, map_one, hroot]
  set uL : 𝐀ˣ := Units.map (curve11a3Model.toAffine.mapA L).toMonoidHom unitEta with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve11a3Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve11a3Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve11a3Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact eta_mul_sq_ne_one_baseChange O ρ _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_baseChange_ne_zero O ρ x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_baseChange_ne_zero O ρ x)).unit)⁻¹ * uL := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine eta_mul_sq_ne_point_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end Local

/-! ### The completion of `ℚ` at 2 -/

/-- The place 2 of `ℚ`. -/
noncomputable def placeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

/-- Reduction modulo 4 on the integers of the completion of `ℚ` at 2: `ℤ₂ → ℤ/4`. -/
noncomputable def reductionModFour : placeTwo.adicCompletionIntegers ℚ →+* ZMod 4 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 2 = 4)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 2)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

open scoped Classical in
/-- **The 2-Selmer group of the model of 11a3 is trivial**, for every family `Loc` of auxiliary
local conditions: a Selmer class is unramified and of square norm, so it is `1` or `[η]`, and
`[η]` fails the local condition at 2. -/
theorem selmerGroup₂_curve11a3Model_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve11a3Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (curve11a3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  rcases eq_one_or_eq_unitEta (selmerGroup₂_curve11a3Model_le_selmerGroupA_empty Loc hm) hm'.1
    with h | h
  · exact h
  · exact absurd (h ▸ hm'.2.1 placeTwo)
      (@unitEta_notMem_localCondition _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
        (placeTwo.adicCompletionIntegers ℚ) reductionModFour)

/-- `W(ℚ)[2]` is trivial, whichever decidable equality the group law is built from: the descent image
is trivial, and `#(im μ) = 2^rank · #W(ℚ)[2]`. -/
theorem card_ker_nsmul_two_curve11a3Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve11a3Model.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG curve11a3Model.toAffine.Point :=
    fg_point_of_numberField (W := curve11a3Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve11a3Model.toAffine.card_range_μ
  rw [@range_μ_curve11a3Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

/-- **`Ш(11a3)[2] = 0`**, for the model `y² = x³ − x² + 1/4`: `#Sel₂ = 1` leaves no room. -/
theorem sha_torsionBy_two_curve11a3Model : AddSubgroup.torsionBy curve11a3Model.sha 2 = ⊥ := by
  refine TauTrack.Descent.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_curve11a3Model_eq_bot, Subgroup.card_bot, finrank_point_curve11a3Model,
    card_ker_nsmul_two_curve11a3Model]
  norm_num

end TauTrack.ParityDescent
