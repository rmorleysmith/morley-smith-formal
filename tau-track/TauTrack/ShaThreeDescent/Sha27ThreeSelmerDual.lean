module

public import TauTrack.ShaThreeDescent.Sha27ThreeSelmerKummer
public import TauTrack.ShaThreeDescent.Sha27ThreeKummerGroup

/-!
# `Sel_φ̂(27a1) = 0`

S56, Ш[3] batch (stage D). For `φ = phi27 : E → E'` (27a3 → 27a1) and any
family `τ` of embeddings of separable closures into the completions of `ℚ` (the indexing of
TauCeti's global Selmer theory), the `φ̂`-Selmer group vanishes.

Let `c ∈ Sel_φ̂`.

* By B1c, `ε_* c` is the Kummer class of some `a ∈ ℚˣ` with `[a] ∈ ℚ({3}, 3)`, and by B1d
  `a = 3^k·d³` with `k < 3`.
* At the place 3 the local condition `H¹_φ̂(ℚ₃)` is trivial (C4c), so `c` restricts to `0` in
  `H¹(ℚ₃, E'[φ̂])`. Across the commuting square of B1b, the restriction of `ε_* c` to
  `H¹(ℚ₃, μ₃)` is then `0`, so `a` is a cube in `ℚ₃` (TauCeti `explicitMap1_kummerMap`,
  `kummerMap_eq_one_iff`).
* `3^k = (b/d)³` in `ℚ₃` gives `−k = 3·v(b/d)` for the normalised valuation (`v(3) = exp(−1)`), so
  `k = 0`. Hence `a = d³`, `ε_* c = 0`, and `c = 0` since `ε_*` is an isomorphism.

Worked example: the class of `a = 3` would restrict to the Kummer class of `3` in `ℚ₃`, which is
nontrivial because `v(3) = −1` is not divisible by 3, against the trivial local condition at 3.

## Main results

* `eq_zero_of_pow_three_eq_three_pow`: in `ℚ₃`, `y³ = 3^k` with `k < 3` forces `k = 0`.
* `selmerGroup_dual_phi27_eq_bot`: **`Sel_φ̂ = 0`**.
* `shafarevichTateGroupKer_dual_phi27_eq_bot`: **`Ш(E')[φ̂] = 0`**.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM TauTrack.ParityDescent

open TauTrack.ParityDescent TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent TauCeti.Isogeny

attribute [-instance] DivisionRing.toRatAlgebra

/-- **`3` and `9` are not cubes in `ℚ₃`**: `y³ = 3^k` with `k < 3` forces `k = 0`. -/
theorem eq_zero_of_pow_three_eq_three_pow {k : ℕ} (hk : k < 3) {y : placeThree.adicCompletion ℚ}
    (hy : y ^ 3 = 3 ^ k) : k = 0 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : (3 : placeThree.adicCompletion ℚ) ^ k ≠ 0 := pow_ne_zero _ three_ne_zero
    exact this (by rw [← hy]; ring)
  have hv : Valued.v y ^ 3 = WithZero.exp (-1 : ℤ) ^ k := by
    rw [← map_pow, hy, map_pow, valued_three_placeThree]
  have hv0 : Valued.v y ≠ 0 := (map_ne_zero _).2 hy0
  have hlog := congrArg WithZero.log hv
  rw [WithZero.log_pow, WithZero.log_pow, WithZero.log_exp] at hlog
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hlog
  omega

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ̂ = 0`** for `φ = phi27 : 27a3 → 27a1`. -/
theorem selmerGroup_dual_phi27_eq_bot : phi27.dual.selmerGroup τ = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro c hc
  rw [AddSubgroup.mem_bot]
  set L := placeThree.adicCompletion ℚ
  -- the Kummer class `ε_* c = κ(a)`, `a = 3^k d³`
  obtain ⟨a, ha, hac⟩ := exists_kummer_of_mem_selmerGroup_dual τ hc
  rw [degree_phi27] at ha
  obtain ⟨k, hk, d, hd⟩ := exists_eq_three_pow_mul_cube_of_mem_selmerGroup ha
  -- the restriction of `c` to `ℚ₃` is `0`
  have hloc : phi27.dual.kerRes (L := L) (τ (.inl placeThree)) c ∈
      (phi27.dual.baseChange L).localKummerCondition :=
    (phi27.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc
      (.inl placeThree)
  have hbot : (phi27.dual.baseChange L).localKummerCondition = ⊥ :=
    AddSubgroup.eq_bot_of_card_eq _ natCard_localKummerCondition_dual_phi27_placeThree
  rw [hbot, AddSubgroup.mem_bot] at hloc
  -- so the restriction of `ε_* c` to `ℚ₃` is `0`
  have hres := explicitMap1_explicitCoeff1_conj (absoluteGaloisGroupMap (τ (.inl placeThree)))
    (phi27.dual.kerCoeffBaseChange (τ (.inl placeThree)))
    (phi27.dual.kerCoeffBaseChange_smul (τ (.inl placeThree)))
    (kerCoeffBaseChange_dual_phi27_bijective L (τ (.inl placeThree)))
    (kummerCoeffBaseChange phi27.degree (τ (.inl placeThree)))
    (kummerCoeffBaseChange_smul phi27.degree (τ (.inl placeThree))) muThree c
  rw [← kerRes_eq_explicitMap1, hloc, map_zero, ← h1WeilDualAt_apply (hgen := zmultiples_kerGen), ← hac,
    explicitMap1_kummerMap] at hres
  -- so `a` is a cube in `ℚ₃`
  have hcube := (kummerMap_eq_one_iff _ _).1 (toAdd_eq_zero.1 hres)
  obtain ⟨b, hb⟩ := hcube
  rw [degree_phi27] at hb
  have hb' : ((b : L) / algebraMap ℚ L d) ^ 3 = 3 ^ k := by
    have h1 : ((b : L)) ^ 3 = algebraMap ℚ L a := by
      have := congrArg Units.val hb
      simpa using this
    have hd0 : algebraMap ℚ L d ≠ 0 := by simp
    rw [div_pow, h1, hd, map_mul, map_pow, map_pow, map_ofNat]
    field_simp
  have hk0 := eq_zero_of_pow_three_eq_three_pow hk hb'
  -- so `a = d³` and `c = 0`
  subst hk0
  have hka : kummerMap ℚ phi27.degree isUnit_degree_phi27 a = 1 := by
    rw [kummerMap_eq_one_iff]
    refine ⟨d, ?_⟩
    rw [degree_phi27]
    ext
    simpa using hd.symm
  rw [hka, toAdd_one] at hac
  exact h1MuThree.injective (by rw [← hac, map_zero])

/-- **`Ш(E')[φ̂] = 0`**: TauCeti's `selmerShaMap : Sel_φ̂ → Ш(E')[φ̂]` is surjective
(`selmerShaMap_surjective`) and its source is `0`. -/
theorem shafarevichTateGroupKer_dual_phi27_eq_bot : phi27.dual.shafarevichTateGroupKer τ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨s, hs⟩ := phi27.dual.selmerShaMap_surjective τ ⟨x, hx⟩
  have hs0 : s = 0 := Subtype.ext (by
    have h : (s : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi27.dual).KerCoeff) ∈
        (⊥ : AddSubgroup _) := selmerGroup_dual_phi27_eq_bot τ ▸ s.property
    exact AddSubgroup.mem_bot.1 h)
  rw [hs0, map_zero] at hs
  rw [AddSubgroup.mem_bot]
  exact (congrArg Subtype.val hs).symm

end TauTrack.ShaThreeDescent.Sha27Three
