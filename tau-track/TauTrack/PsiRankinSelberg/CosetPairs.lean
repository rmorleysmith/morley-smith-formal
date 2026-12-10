module

public import TauTrack.PsiRankinSelberg.UnfoldGamma0
public import TauTrack.RankinSelberg.CosetSum

/-!
# `Γ̄₀(N)/Γ∞` and the primitive pairs `(c, d)` with `N ∣ c`

S69 stage 4(b) (`docs/S69-RANKIN-SELBERG-P.md`). For a coprime pair `v = (c, d)` with `N ∣ c`,
any `γ_v ∈ SL(2, ℤ)` with bottom row `v` lies in `Γ₀(N)`, and `v ↦ γ_v⁻¹ Γ∞` (`cosetN`) is a
two-to-one map onto `Γ̄₀(N)/Γ∞` with fibres `{v, −v}` (`cosetN_eq_iff`, `exists_cosetN_eq`). The
cosets of `Γ∞` in `Γ̄₀(N)` are compared with those in `PSL(2, ℤ)` (`mk_eq_iff`), so the level-one
work of `RankinSelberg/CosetSum.lean` carries over. Hence, for a `1`-periodic `G`,

  `Σ_{p ∈ Γ̄₀(N)/Γ∞} G(p⁻¹ z) = ½ Σ_{(c, d) = 1, N ∣ c} G(γ_{(c,d)} z)`

(`tsum_coset_eq_half_pairs` for `G ≥ 0`, `tsum_coset_eq_half_pairs_complex` for complex `G` with a
summable pair series). This is the coset sum of the unfolding at `Γ₀(N)` (`UnfoldGamma0`).
-/

@[expose] public section

open MeasureTheory UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup EisensteinSeries
open TauTrack.RankinSelberg TauTrack.PsiRankinSelberg.UnfoldGamma0 CongruenceSubgroup
open scoped MatrixGroups Pointwise ENNReal

namespace TauTrack.PsiRankinSelberg.CosetPairs

variable {H : Subgroup PSL(2, ℤ)}

/-- Cosets of `Γ∞` in `H` are cosets of `Γ∞` in `PSL(2, ℤ)`. -/
theorem mk_eq_iff (a b : H) :
    (a : H ⧸ GammaInf.subgroupOf H) = b ↔
      ((a : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ GammaInf) = (b : PSL(2, ℤ)) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp

/-- **A `1`-periodic function reads a coset of `Γ∞` in `H` through any representative.** -/
theorem out_inv_smul {α : Type*} {G : ℍ → α} (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z)
    (h : H) (z : ℍ) :
    G ((((h : H ⧸ GammaInf.subgroupOf H).out : H))⁻¹ • z) = G (((h : PSL(2, ℤ)))⁻¹ • z) := by
  obtain ⟨⟨t, ht⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (GammaInf.subgroupOf H) h
  rw [hout]
  rw [Subgroup.mem_subgroupOf] at ht
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ht
  simp only [Subgroup.smul_def, mul_inv_rev, Subgroup.coe_inv, mul_smul]
  rw [← hm, ← zpow_neg, Tpsl_zpow_smul, hG]

variable (N : ℕ)

/-- The coprime pairs `(c, d)` with `N ∣ c`. -/
abbrev PairsN : Type := {v : Pairs // (N : ℤ) ∣ (v : Fin 2 → ℤ) 0}

variable {N}

theorem pairLift_mem (v : PairsN N) : pairLift v.1 ∈ Gamma0 N := by
  rw [Gamma0_mem, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)]
  have h := congrFun (pairLift_row v.1) 0
  exact h ▸ v.2

theorem pairLift_inv_mem (v : PairsN N) :
    ((pairLift v.1 : PSL(2, ℤ)))⁻¹ ∈ Gamma0bar N :=
  inv_mem (Subgroup.mem_map.mpr ⟨_, pairLift_mem v, rfl⟩)

/-- **The coset `γ_v⁻¹ Γ∞` in `Γ̄₀(N)/Γ∞`** of a pair with `N ∣ c`. -/
noncomputable def cosetN (v : PairsN N) : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N) :=
  ((⟨_, pairLift_inv_mem v⟩ : Gamma0bar N) : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N))

theorem cosetN_eq_iff (v w : PairsN N) :
    cosetN v = cosetN w ↔ (v.1 : Fin 2 → ℤ) = w.1 ∨ (v.1 : Fin 2 → ℤ) = -w.1 := by
  rw [cosetN, cosetN, mk_eq_iff]
  exact cosetOfPair_eq_iff v.1 w.1

/-- `−v`. -/
def negPairN (v : PairsN N) : PairsN N :=
  ⟨negPair v.1, by simpa [negPair] using v.2⟩

theorem negPairN_ne (v : PairsN N) : negPairN v ≠ v := fun h ↦
  negPair_ne v.1 (congrArg Subtype.val h)

theorem exists_cosetN_eq (q : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N)) :
    ∃ v, cosetN v = q := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g', hg', hgh⟩ := Subgroup.mem_map.mp h.2
  have hv : ((g'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 ∈ gammaSet 1 1 0 := by
    rw [gammaSet_one_mem_iff 1]
    exact Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_row_one _)
  have hdvd : (N : ℤ) ∣ (⟨_, hv⟩ : Pairs).1 0 := by
    have h10 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg')
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using h10
  refine ⟨⟨⟨_, hv⟩, hdvd⟩, ?_⟩
  rw [cosetN, mk_eq_iff]
  have hinv : (((g'⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)))⁻¹ = (h : PSL(2, ℤ)) := by
    rw [← QuotientGroup.mk_inv, inv_inv]
    exact hgh
  rw [show (((⟨_, pairLift_inv_mem ⟨⟨_, hv⟩, hdvd⟩⟩ : Gamma0bar N) : PSL(2, ℤ))) =
      ((pairLift ⟨_, hv⟩ : PSL(2, ℤ)))⁻¹ from rfl,
    coset_inv_eq_of_row_eq (δ := g'⁻¹) (Or.inl (pairLift_row _)), hinv]

theorem cosetN_preimage (v : PairsN N) :
    cosetN ⁻¹' {cosetN v} = ({v, negPairN v} : Set (PairsN N)) := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, cosetN_eq_iff,
    Subtype.ext_iff, negPairN, negPair]

theorem cosetN_negPairN (v : PairsN N) : cosetN (negPairN v) = cosetN v :=
  (cosetN_eq_iff _ _).mpr (Or.inr (by simp [negPairN, negPair]))

/-- **Each coset of `Γ∞` in `Γ̄₀(N)` comes from exactly two pairs**, nonnegative form. -/
theorem tsum_cosetN (f : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N) → ℝ≥0∞) :
    ∑' v : PairsN N, f (cosetN v) = 2 * ∑' q, f q := by
  rw [← tsum_fiberwise (fun v ↦ f (cosetN v)) cosetN, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨v, rfl⟩ := exists_cosetN_eq q
  rw [cosetN_preimage, tsum_insert (f := fun x ↦ f (cosetN x))
      (by simpa using (negPairN_ne v).symm),
    tsum_singleton (negPairN v) (fun x ↦ f (cosetN x)), cosetN_negPairN, two_mul]

/-- The same, for a complex `f` whose pair series is summable. -/
theorem tsum_cosetN_complex (f : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N) → ℂ)
    (hf : Summable fun v : PairsN N ↦ f (cosetN v)) :
    ∑' v : PairsN N, f (cosetN v) = 2 * ∑' q, f q := by
  classical
  rw [← (hf.hasSum.tsum_fiberwise cosetN).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨v, rfl⟩ := exists_cosetN_eq q
  rw [cosetN_preimage, ← Finset.coe_pair, Finset.tsum_subtype' _ (fun x ↦ f (cosetN x)),
    Finset.sum_pair (negPairN_ne v).symm, cosetN_negPairN, two_mul]

/-- The coset of a pair, read by a `1`-periodic function: `G((γ_v⁻¹ Γ∞)⁻¹ z) = G(γ_v z)`. -/
theorem out_inv_smul_cosetN {α : Type*} {G : ℍ → α}
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (v : PairsN N) (z : ℍ) :
    G ((((cosetN v).out : Gamma0bar N))⁻¹ • z) = G (pairLift v.1 • z) := by
  rw [cosetN, out_inv_smul hG]
  simp only [inv_inv, pslMk_smul]

/-- **The coset sum of the unfolding at `Γ₀(N)` as a sum over pairs**, nonnegative form:
`Σ_{p ∈ Γ̄₀(N)/Γ∞} G(p⁻¹ z) = ½ Σ_{(c, d) = 1, N ∣ c} G(γ_{(c,d)} z)`. -/
theorem tsum_coset_eq_half_pairs {G : ℍ → ℝ≥0∞}
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (z : ℍ) :
    2 * ∑' p : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N),
        G (((p.out : Gamma0bar N))⁻¹ • z) =
      ∑' v : PairsN N, G (pairLift v.1 • z) := by
  rw [← tsum_cosetN (fun p ↦ G (((p.out : Gamma0bar N))⁻¹ • z))]
  simp only [out_inv_smul_cosetN hG]

/-- The same for complex `G`, when the pair series is summable. -/
theorem tsum_coset_eq_half_pairs_complex {G : ℍ → ℂ}
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (z : ℍ)
    (hs : Summable fun v : PairsN N ↦ G (pairLift v.1 • z)) :
    2 * ∑' p : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N),
        G (((p.out : Gamma0bar N))⁻¹ • z) =
      ∑' v : PairsN N, G (pairLift v.1 • z) := by
  rw [← tsum_cosetN_complex (fun p ↦ G (((p.out : Gamma0bar N))⁻¹ • z))
    (by simpa only [out_inv_smul_cosetN hG] using hs)]
  simp only [out_inv_smul_cosetN hG]

end TauTrack.PsiRankinSelberg.CosetPairs
