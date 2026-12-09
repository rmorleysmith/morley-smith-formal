module

public import TauTrack.Zeta12.RankTwistSum

/-!
# Solution: rank over a quadratic extension, and rank 0 over `ℚ(ζ₁₂)`

Restates `Challenge.lean` and proves it from `TauTrack.Zeta12.RankTwistSum`.

* `rank_short_twist` is `rank_point_eq_add_rank_quadraticTwist` (the sum map
  `E(K) × Eᴸ(K) → E(L)` has kernel and cokernel killed by 2) with the twist made explicit
  (`rank_point_quadraticTwist_eq_of_sq_eq`, `rtsScaleTwo_smul_quadraticTwistOf`).
* For `ℚ(ζ₁₂)`, the workshop proves rank 0 over the tower `ℚ(i)(√−3)`, built as
  `ℚ(i)[X]/(X² + 3)` (`rank_point_curve32a_of_sq_eq_neg_one_of_sq_eq_neg_three`). Here
  `ζ ↦ i(1 − √−3)/2` gives a `ℚ`-algebra map `ℚ(ζ₁₂) → ℚ(i)(√−3)` (the minimal polynomial of `ζ`
  is `X⁴ − X² + 1`), which is injective, and so is the map it induces on points; so the rank over
  `ℚ(ζ₁₂)` is at most the rank over the tower, which is 0.
-/

@[expose] public section

open WeierstrassCurve Module Polynomial TauTrack.Zeta12

universe u

namespace QuadraticTwistRank

theorem rank_short_twist {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [DecidableEq K] [DecidableEq L] (hL : Module.finrank K L = 2)
    (h2 : (2 : K) ≠ 0) (a b d : K) {z : L} (hz : z ∉ Set.range (algebraMap K L))
    (hz2 : z ^ 2 = algebraMap K L d) :
    Module.rank ℤ ((⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).baseChange L).toAffine.Point =
      Module.rank ℤ (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K).toAffine.Point +
        Module.rank ℤ (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve K).toAffine.Point := by
  haveI : Algebra.IsQuadraticExtension K L := { finrank_eq_two' := hL }
  rw [rank_point_eq_add_rank_quadraticTwist, rts_baseChange_self,
    rank_point_quadraticTwist_eq_of_sq_eq _ hz hz2]
  congr 1
  rw [← rts_rank_point_smul _ (rtsScaleTwo h2), rtsScaleTwo_smul_quadraticTwistOf]

/-! ### `ℚ(ζ₁₂)` embeds in the tower `ℚ(i)(√−3)` -/

local notation "Kc" => CyclotomicField 12 ℚ

instance isCyclotomicExtension12 : IsCyclotomicExtension {12} ℚ Kc :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

theorem zeta_spec12 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 12 ℚ Kc) 12 :=
  IsCyclotomicExtension.zeta_spec 12 ℚ Kc

/-- `ζ⁴ − ζ² + 1 = 0`. -/
theorem zeta_rel12 :
    (IsCyclotomicExtension.zeta 12 ℚ Kc) ^ 4 - (IsCyclotomicExtension.zeta 12 ℚ Kc) ^ 2 + 1 = 0 := by
  set ζ := IsCyclotomicExtension.zeta 12 ℚ Kc
  have hζ := zeta_spec12
  have h6 : ζ ^ 6 = -1 :=
    (hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have h2 : ζ ^ 2 + 1 ≠ 0 := by
    intro h
    have h4 : ζ ^ 4 = 1 := by linear_combination (ζ ^ 2 - 1) * h
    have := hζ.dvd_of_pow_eq_one 4 h4
    norm_num at this
  have : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by linear_combination h6
  exact (mul_eq_zero.mp this).resolve_left h2

/-- The minimal polynomial of `ζ₁₂` over `ℚ` is `X⁴ − X² + 1`. -/
theorem minpoly_zeta12 :
    minpoly ℚ (IsCyclotomicExtension.zeta 12 ℚ Kc) = X ^ 4 - X ^ 2 + 1 := by
  have hmon : (X ^ 4 - X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 4 - X ^ 2 + 1 : ℚ[X]).natDegree = 4 := by compute_degree!
  have hdvd : minpoly ℚ (IsCyclotomicExtension.zeta 12 ℚ Kc) ∣ X ^ 4 - X ^ 2 + 1 :=
    minpoly.dvd ℚ _ (by simp [zeta_rel12])
  have hmin : (minpoly ℚ (IsCyclotomicExtension.zeta 12 ℚ Kc)).natDegree = 4 := by
    rw [← cyclotomic_eq_minpoly_rat zeta_spec12 (by norm_num), natDegree_cyclotomic]
    decide
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ (IsCyclotomicExtension.zeta 12 ℚ Kc)))
    hmon hdvd (by rw [hdeg, hmin])).symm

/-- `i(1 − √−3)/2`, a root of `X⁴ − X² + 1` in the tower. -/
noncomputable def zetaTower : QZeta12 :=
  algebraMap QiBase QZeta12 rtsI * (1 - AdjoinRoot.root (X ^ 2 - C (-3 : QiBase))) / 2

theorem zetaTower_rel : zetaTower ^ 4 - zetaTower ^ 2 + 1 = 0 := by
  have hI : (algebraMap QiBase QZeta12 rtsI) ^ 2 + 1 = 0 := by
    rw [← map_pow, rtsI_sq]; simp
  have hS : (AdjoinRoot.root (X ^ 2 - C (-3 : QiBase)) : QZeta12) ^ 2 + 3 = 0 := by
    rw [rts_sq_root_QZeta12]; ring
  set i := algebraMap QiBase QZeta12 rtsI
  set s := (AdjoinRoot.root (X ^ 2 - C (-3 : QiBase)) : QZeta12)
  unfold zetaTower
  linear_combination ((s - 1) ^ 2 * (i ^ 2 * s ^ 2 - 2 * i ^ 2 * s + i ^ 2 - s ^ 2 + 2 * s - 5) / 16) * hI +
    ((s ^ 2 - 4 * s + 7) / 16) * hS

/-- The `ℚ`-algebra map `ℚ(ζ₁₂) → ℚ(i)(√−3)`, `ζ ↦ i(1 − √−3)/2`. -/
noncomputable def toTower : Kc →ₐ[ℚ] QZeta12 :=
  (zetaTower_spec12.powerBasis ℚ).lift zetaTower (by
    rw [IsPrimitiveRoot.powerBasis_gen, minpoly_zeta12]
    simp [zetaTower_rel])
where zetaTower_spec12 := zeta_spec12

theorem rank_le_tower (W : WeierstrassCurve ℚ) [DecidableEq Kc] [DecidableEq QZeta12] :
    Module.rank ℤ (W.baseChange Kc).toAffine.Point ≤
      Module.rank ℤ (W.baseChange QZeta12).toAffine.Point :=
  LinearMap.rank_le_of_injective (Affine.Point.map (W' := W) toTower).toIntLinearMap
    (Affine.Point.map_injective (W' := W) toTower)

open Classical in
theorem finrank_curve32a :
    finrank ℤ ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).baseChange
      (CyclotomicField 12 ℚ)).toAffine.Point = 0 := by
  have h0 := rank_point_curve32a_of_sq_eq_neg_one_of_sq_eq_neg_three (K := QiBase) (L := QZeta12)
    rtsI_sq rts_sq_root_QZeta12
  have h := rank_le_tower (curve32a.baseChange ℚ)
  rw [rts_baseChange_baseChange (K := ℚ) (L := QZeta12), h0,
    show curve32a.baseChange ℚ = ⟨0, 0, 0, -1, 0⟩ by ext <;> simp [curve32a]] at h
  exact finrank_eq_zero_of_rank_eq_zero (le_antisymm h zero_le)

open Classical in
theorem finrank_curve27a3 :
    finrank ℤ ((⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve ℚ).baseChange
      (CyclotomicField 12 ℚ)).toAffine.Point = 0 := by
  have h0 := rank_point_curve27a3_of_sq_eq_neg_one_of_sq_eq_neg_three (K := QiBase) (L := QZeta12)
    rtsI_sq rts_sq_root_QZeta12
  have h := rank_le_tower (TauTrack.ParityDescent.curve27a3.baseChange ℚ)
  rw [rts_baseChange_baseChange (K := ℚ) (L := QZeta12), h0,
    show TauTrack.ParityDescent.curve27a3.baseChange ℚ = ⟨0, 0, 1, 0, 0⟩ by
      ext <;> simp [TauTrack.ParityDescent.curve27a3]] at h
  exact finrank_eq_zero_of_rank_eq_zero (le_antisymm h zero_le)

end QuadraticTwistRank
