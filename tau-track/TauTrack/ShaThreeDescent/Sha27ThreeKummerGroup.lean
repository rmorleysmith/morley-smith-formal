module

public import TauTrack.ShaThreeDescent.Sha27ThreeAdic
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
public import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The Kummer group `ℚ({3}, 3) = {[1], [3], [9]}`

S56, Ш[3] batch (stage B1d). The Selmer group `ℚ({3}, 3)` of Mathlib
(`IsDedekindDomain.selmerGroup`, the classes in `ℚˣ/ℚˣ³` whose valuation is divisible by 3 at every
prime `v ≠ 3` of `𝓞 ℚ`) has the three classes of `1, 3, 9`.

* The class group of `𝓞 ℚ` is trivial (TauCeti's `IsPrincipalIdealRing (𝓞 ℚ)`), so by TauCeti's
  exact sequence (`selmerGroup.exists_mul_pow_mem_unit`) a representative `a` becomes a
  `{3}`-unit `a·c³`.
* A rational `{3}`-unit is `±3^z` (TauCeti `mem_sUnits_rat_iff_eq_sign_mul_prod`).
* `−1 = (−1)³` and `3^z = 3^(z mod 3)·(3^(z div 3))³`.

Worked example: `a = −24 = 3·(−2)³` has class `[3]`.

## Main results

* `exists_eq_three_pow_mul_cube_of_mem_selmerGroup`: `[a] ∈ ℚ({3}, 3)` ⇒ `a = 3^k·d³` with `k < 3`.
* `mk_three_pow_mem_selmerGroup`: conversely `[3^k] ∈ ℚ({3}, 3)`.
-/

@[expose] public section

open IsDedekindDomain NumberField

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM

open Rat.HeightOneSpectrum

/-- `{placeThree}` is the set of primes of `𝓞 ℚ` lying over `3`. -/
theorem singleton_placeThree_eq :
    ({placeThree} : Set (HeightOneSpectrum (𝓞 ℚ))) =
      {v | (primesEquiv v : ℕ) ∈ (({3} : Finset ℕ) : Set ℕ)} := by
  ext v
  have hp : primesEquiv placeThree = (⟨3, Nat.prime_three⟩ : Nat.Primes) :=
    Equiv.apply_symm_apply _ _
  simp only [Set.mem_singleton_iff, Finset.coe_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    exact congrArg Subtype.val hp
  · intro h
    exact primesEquiv.injective (Subtype.ext (h.trans (congrArg Subtype.val hp).symm))

theorem closure_classGroupMk_placeThree :
    Subgroup.closure (HeightOneSpectrum.classGroupMk '' ({placeThree} : Set _)) = ⊤ := by
  have : Subsingleton (ClassGroup (𝓞 ℚ)) := by
    let _ : Fintype (ClassGroup (𝓞 ℚ)) := instFintypeClassGroupOfIsPrincipalIdealRing
    exact Fintype.card_le_one_iff_subsingleton.1 card_classGroup_eq_one.le
  exact eq_top_iff.2 fun x _ ↦ Subsingleton.elim x 1 ▸ one_mem _

/-- **`ℚ({3}, 3) ⊆ {[1], [3], [9]}`**: a representative of a class in `ℚ({3}, 3)` is `3^k` times a
cube, with `k < 3`. -/
theorem exists_eq_three_pow_mul_cube_of_mem_selmerGroup {a : ℚˣ}
    (ha : (QuotientGroup.mk a : ℚˣ ⧸ (powMonoidHom 3 : ℚˣ →* ℚˣ).range) ∈
      selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := {placeThree}) (n := 3)) :
    ∃ k : ℕ, k < 3 ∧ ∃ d : ℚˣ, (a : ℚ) = 3 ^ k * (d : ℚ) ^ 3 := by
  obtain ⟨c, hc⟩ := selmerGroup.exists_mul_pow_mem_unit ℚ {placeThree} 3
    closure_classGroupMk_placeThree ha
  rw [singleton_placeThree_eq] at hc
  obtain ⟨ε, z, hz⟩ := (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod
    (S := ({3} : Finset ℕ)) (by simp [Nat.prime_three])).1 hc
  set t : (({3} : Finset ℕ) : Type) := ⟨3, Finset.mem_singleton_self 3⟩
  have hprod : ∏ p : (({3} : Finset ℕ) : Type), ((p : ℕ) : ℚ) ^ z p = (3 : ℚ) ^ z t := by
    rw [Fintype.prod_subsingleton _ t]; simp [t]
  rw [hprod] at hz
  have hε : ((ε : ℤ) : ℚ) = ((ε : ℤ) : ℚ) ^ 3 := by
    rcases Int.units_eq_one_or ε with h | h <;> norm_num [h]
  have h3 : (3 : ℚ) ^ z t = 3 ^ (z t % 3).toNat * ((3 : ℚ) ^ (z t / 3)) ^ 3 := by
    have hnn : 0 ≤ z t % 3 := Int.emod_nonneg _ (by norm_num)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_natCast, ← zpow_mul, ← zpow_add₀
      (by norm_num)]
    congr 1
    push_cast
    omega
  have hc0 : (c : ℚ) ≠ 0 := c.ne_zero
  refine ⟨(z t % 3).toNat, by omega, Units.mk0 (((ε : ℤ) : ℚ) * 3 ^ (z t / 3) / c)
    (by simp [hc0, zpow_ne_zero, ε.ne_zero]), ?_⟩
  simp only [Units.val_mk0]
  have hz' : (a : ℚ) * (c : ℚ) ^ 3 = ((ε : ℤ) : ℚ) * 3 ^ z t := by simpa using hz
  rw [div_pow, mul_pow, ← hε]
  field_simp
  rw [hz', h3]
  ring

/-- `3` as a unit of `ℚ`. -/
noncomputable def threeUnit : ℚˣ := Units.mk0 3 (by norm_num)

@[simp] theorem coe_threeUnit : (threeUnit : ℚ) = 3 := rfl

/-- **`[3^k] ∈ ℚ({3}, 3)`**: `3` is a unit at every prime `v ≠ 3`. -/
theorem mk_three_pow_mem_selmerGroup (k : ℕ) :
    (QuotientGroup.mk (threeUnit ^ k) : ℚˣ ⧸ (powMonoidHom 3 : ℚˣ →* ℚˣ).range) ∈
      selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := {placeThree}) (n := 3) := by
  have hu : threeUnit ^ k ∈ Set.unit ({placeThree} : Set (HeightOneSpectrum (𝓞 ℚ))) ℚ := by
    rw [singleton_placeThree_eq]
    refine (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod (S := ({3} : Finset ℕ))
      (by simp [Nat.prime_three])).2 ⟨1, fun _ ↦ k, ?_⟩
    rw [Fintype.prod_subsingleton _ ⟨3, Finset.mem_singleton_self 3⟩]
    simp
  rw [← selmerGroup.coe_fromSUnit (K := ℚ) (S := {placeThree}) (n := 3) ⟨_, hu⟩]
  exact (selmerGroup.fromSUnit ℚ {placeThree} 3 ⟨_, hu⟩).property

end TauTrack.ShaThreeDescent.Sha27Three
