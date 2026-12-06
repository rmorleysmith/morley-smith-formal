module

public import TauTrack.RankinSelberg.Unfolding
public import TauTrack.Zeros.CoprimeEisenstein
import Mathlib.Tactic

/-!
# The sum over `PSL(2, ℤ)/Γ∞` is half the sum over coprime pairs

For `γ ∈ SL(2, ℤ)` with bottom row `(c, d)`, `Im(γ z) = y/|c z + d|²`. Sending a coprime pair
`v = (c, d)` to the coset of `γ_v⁻¹`, for any `γ_v` with bottom row `v`, is a two-to-one map from
coprime pairs onto `PSL(2, ℤ)/Γ∞` whose fibres are `{v, −v}` (`cosetOfPair_eq_iff`). Hence

`∑_{γ ∈ PSL(2, ℤ)/Γ∞} Im(γ⁻¹ z)^σ = ½ ∑_{gcd(c, d) = 1} y^σ/|c z + d|^{2σ} = ½ E(z, σ)`

(`two_mul_tsum_imPow_coset`, as extended nonnegative reals), with `E(z, σ)` the coprime Eisenstein
series of `Zeros/CoprimeEisenstein.lean`.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, step 4).
-/

@[expose] public section

open MeasureTheory UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup EisensteinSeries
open scoped MatrixGroups Pointwise ENNReal

namespace TauTrack.RankinSelberg

/-- A matrix of `SL(2, ℤ)` with `c = 0` lies in `Γ∞` (as an element of `PSL(2, ℤ)`). -/
theorem mem_GammaInf_of_c_eq_zero {g : SL(2, ℤ)} (hc : g 1 0 = 0) :
    ((g : PSL(2, ℤ))) ∈ GammaInf := by
  have had := g.det_coe
  replace had : g 0 0 * g 1 1 = 1 := by rw [Matrix.det_fin_two, hc] at had; lia
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with (⟨ha, hd⟩ | ⟨ha, hd⟩)
  · have hg : g = T ^ g 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    rw [hg, QuotientGroup.mk_zpow]
    exact Subgroup.zpow_mem_zpowers _ _
  · have hg : g = -T ^ (-(g 0 1)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    have hneg : ((-1 : SL(2, ℤ)) : PSL(2, ℤ)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        ((Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one).mpr (Or.inr rfl))
    rw [hg, ← neg_one_mul, QuotientGroup.mk_mul, hneg, one_mul, QuotientGroup.mk_zpow]
    exact Subgroup.zpow_mem_zpowers _ _

/-- On a coset, `Im(γ⁻¹ z)` does not depend on the representative. -/
theorem imPow_out_inv_smul (σ : ℝ) (z : ℍ) (g : PSL(2, ℤ)) :
    imPow σ ((((g : PSL(2, ℤ) ⧸ GammaInf).out : PSL(2, ℤ)))⁻¹ • z) = imPow σ (g⁻¹ • z) := by
  obtain ⟨⟨h, hh⟩, hout⟩ := QuotientGroup.mk_out_eq_mul GammaInf g
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rw [hout, mul_inv_rev, mul_smul, ← zpow_neg, Tpsl_zpow_smul, imPow, imPow, vadd_im]

/-- The bottom row of `T^m δ` is that of `δ`. -/
theorem T_zpow_mul_row_one (m : ℤ) (δ : SL(2, ℤ)) :
    (((T ^ m * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1) = (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
  ext j
  simp

theorem coset_inv_eq_of_row_eq {γ δ : SL(2, ℤ)}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 = (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 ∨
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 = -(δ : Matrix (Fin 2) (Fin 2) ℤ) 1) :
    (((γ : PSL(2, ℤ))⁻¹ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ GammaInf) =
      (((δ : PSL(2, ℤ))⁻¹ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ GammaInf) := by
  rw [QuotientGroup.eq, inv_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  refine mem_GammaInf_of_c_eq_zero (g := γ * δ⁻¹) ?_
  have hc : ((γ * δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      γ 1 0 * δ 1 1 - γ 1 1 * δ 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  change ((γ * δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
  rw [hc]
  rcases h with h | h
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [h0, h1]
    ring
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.neg_apply] at h0 h1
    rw [h0, h1]
    ring

theorem row_eq_of_coset_inv_eq {γ δ : SL(2, ℤ)}
    (h : (((γ : PSL(2, ℤ))⁻¹ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ GammaInf) =
      (((δ : PSL(2, ℤ))⁻¹ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ GammaInf)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 = (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 ∨
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 = -(δ : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
  rw [QuotientGroup.eq, inv_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [Tpsl, ← QuotientGroup.mk_zpow, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hm
  have e : γ = T ^ m * ((T ^ m)⁻¹ * (γ * δ⁻¹)) * δ := by group
  rcases hm with hm | hm
  · left
    rw [e, hm, mul_one, T_zpow_mul_row_one]
  · right
    rw [e, hm, mul_neg_one, neg_mul]
    ext j
    have := congrFun (T_zpow_mul_row_one m δ) j
    simp only [Matrix.SpecialLinearGroup.coe_neg, Pi.neg_apply, Matrix.neg_apply] at this ⊢
    rw [this]

/-! ## Coprime pairs and cosets -/

/-- The coprime pairs `(c, d)`. -/
abbrev Pairs : Type := ↥(gammaSet 1 1 0)

theorem isCoprime_pair (v : Pairs) : IsCoprime ((v : Fin 2 → ℤ) 0) ((v : Fin 2 → ℤ) 1) :=
  Int.isCoprime_iff_gcd_eq_one.mpr ((gammaSet_one_mem_iff 1 _).mp v.2)

/-- A matrix of `SL(2, ℤ)` with bottom row `v`. -/
noncomputable def pairLift (v : Pairs) : SL(2, ℤ) := (bottom_row_surj (isCoprime_pair v)).choose

theorem pairLift_row (v : Pairs) :
    ((pairLift v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 = v :=
  (bottom_row_surj (isCoprime_pair v)).choose_spec.2

/-- The coset `γ_v⁻¹ Γ∞` of a coprime pair. -/
noncomputable def cosetOfPair (v : Pairs) : PSL(2, ℤ) ⧸ GammaInf :=
  (((pairLift v : PSL(2, ℤ))⁻¹ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ GammaInf)

theorem cosetOfPair_eq_iff (v w : Pairs) :
    cosetOfPair v = cosetOfPair w ↔ (v : Fin 2 → ℤ) = w ∨ (v : Fin 2 → ℤ) = -w := by
  constructor
  · intro h
    have := row_eq_of_coset_inv_eq h
    rwa [pairLift_row, pairLift_row] at this
  · intro h
    refine coset_inv_eq_of_row_eq ?_
    rwa [pairLift_row, pairLift_row]

/-- `−v`. -/
def negPair (v : Pairs) : Pairs :=
  ⟨-(v : Fin 2 → ℤ), by
    rw [gammaSet_one_mem_iff 1]
    simpa [Int.gcd_neg] using (gammaSet_one_mem_iff 1 _).mp v.2⟩

theorem negPair_ne (v : Pairs) : negPair v ≠ v := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  simp only [negPair, Pi.neg_apply] at h0 h1
  have hv := (gammaSet_one_mem_iff 1 _).mp v.2
  rw [show (v : Fin 2 → ℤ) 0 = 0 by omega, show (v : Fin 2 → ℤ) 1 = 0 by omega] at hv
  simp at hv

theorem isCoprime_row_one (g : SL(2, ℤ)) :
    IsCoprime ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) :=
  ⟨-g 0 1, g 0 0, by have := g.det_coe; rw [Matrix.det_fin_two] at this; linear_combination this⟩

theorem exists_cosetOfPair_eq (q : PSL(2, ℤ) ⧸ GammaInf) : ∃ v, cosetOfPair v = q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
  have hv : ((g'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 ∈ gammaSet 1 1 0 := by
    rw [gammaSet_one_mem_iff 1]
    exact Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_row_one _)
  refine ⟨⟨_, hv⟩, ?_⟩
  have hinv : (((g'⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)))⁻¹ = (g' : PSL(2, ℤ)) := by
    rw [← QuotientGroup.mk_inv, inv_inv]
  rw [cosetOfPair, coset_inv_eq_of_row_eq (δ := g'⁻¹) (Or.inl (pairLift_row _)), hinv]

theorem cosetOfPair_preimage (v : Pairs) :
    cosetOfPair ⁻¹' {cosetOfPair v} = ({v, negPair v} : Set Pairs) := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, cosetOfPair_eq_iff,
    Subtype.ext_iff, negPair]

/-- **Each coset is the image of exactly two coprime pairs**, so the sum over the pairs is twice
the sum over the cosets. -/
theorem tsum_cosetOfPair (f : PSL(2, ℤ) ⧸ GammaInf → ℝ≥0∞) :
    ∑' v : Pairs, f (cosetOfPair v) = 2 * ∑' q, f q := by
  rw [← tsum_fiberwise (fun v ↦ f (cosetOfPair v)) cosetOfPair, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨v, rfl⟩ := exists_cosetOfPair_eq q
  rw [cosetOfPair_preimage, tsum_insert (f := fun x ↦ f (cosetOfPair x))
      (by simpa using (negPair_ne v).symm),
    tsum_singleton (negPair v) (fun x ↦ f (cosetOfPair x))]
  have h : cosetOfPair (negPair v) = cosetOfPair v :=
    (cosetOfPair_eq_iff _ _).mpr (Or.inr rfl)
  rw [h, two_mul]

theorem imPow_cosetOfPair (σ : ℝ) (z : ℍ) (v : Pairs) :
    imPow σ ((((cosetOfPair v).out : PSL(2, ℤ)))⁻¹ • z) = ENNReal.ofReal (epsteinTerm σ z v) := by
  rw [cosetOfPair, imPow_out_inv_smul, inv_inv, imPow, pslMk_smul, ← epsteinTerm_bottomRow]
  congr 2
  exact pairLift_row v

/-- **The coset sum is half the coprime Eisenstein series**:
`2 ∑_{γ ∈ PSL(2, ℤ)/Γ∞} Im(γ⁻¹ z)^σ = E(z, σ)` for `σ > 1`. -/
theorem two_mul_tsum_imPow_coset {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    2 * ∑' q : PSL(2, ℤ) ⧸ GammaInf, imPow σ (((q.out : PSL(2, ℤ)))⁻¹ • z) =
      ENNReal.ofReal (coprimeEisenstein σ z) := by
  rw [← tsum_cosetOfPair (fun q ↦ imPow σ (((q.out : PSL(2, ℤ)))⁻¹ • z))]
  simp only [imPow_cosetOfPair]
  rw [coprimeEisenstein, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ epsteinTerm_nonneg _ _ _)
    ((summable_epsteinTerm hσ z).subtype _)]

end TauTrack.RankinSelberg
