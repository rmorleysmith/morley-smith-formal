module

public import TauTrack.BirchSwinnertonDyerCM.Curve27Local
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients

/-!
# No cube roots of unity in `ℚ₃` but 1

S56, Ш[3] batch (stage C3b). The 3-adic valuation of `−3` is odd, so `−3` is not
a square in `ℚ₃`; a primitive cube root of unity `ζ` would give `(2ζ + 1)² = −3`. Hence `μ₃(ℚ₃) = 1`,
and the Galois-invariant elements of TauCeti's coefficient module `KummerCoeff ℚ₃ 3 = μ₃(ℚ₃ˢ)` are
trivial (`mem_H0_kummerCoeff_iff`).

## Main results

* `not_exists_sq_eq_neg_three`: `−3` is not a square in `ℚ₃`.
* `eq_one_of_pow_three_eq_one`: `x³ = 1` in `ℚ₃` forces `x = 1`.
* `eq_zero_of_mem_H0_kummerCoeff_three`: the invariants of `μ₃(ℚ₃ˢ)` are trivial.
-/

@[expose] public section

open IsDedekindDomain TauCeti TauCeti.ContCohomology

namespace TauTrack.ShaThreeDescent.Sha27Three

open TauTrack.BirchSwinnertonDyerCM

open TauTrack.BirchSwinnertonDyerCM TauTrack.ShaThreeDescent

/-- **`−3` is not a square in `ℚ₃`**: its valuation `exp (−1)` is not a square in `ℤᵐ⁰`. -/
theorem not_exists_sq_eq_neg_three :
    ¬ ∃ y : primeThree.adicCompletion ℚ, y ^ 2 = -3 := by
  rintro ⟨y, hy⟩
  have h3 : Valued.v (3 : primeThree.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
    have := valued_three
    rwa [map_ofNat] at this
  have hy0 : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  have hv : Valued.v y ^ 2 = WithZero.exp (-1 : ℤ) := by
    rw [← map_pow, hy, Valuation.map_neg, h3]
  have hne : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  rw [← WithZero.exp_log hne, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hv
  push_cast at hv
  omega

/-- **The only cube root of unity in `ℚ₃` is 1.** -/
theorem eq_one_of_pow_three_eq_one {x : primeThree.adicCompletion ℚ} (hx : x ^ 3 = 1) : x = 1 := by
  by_contra h1
  have hq : x ^ 2 + x + 1 = 0 := by
    have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  exact not_exists_sq_eq_neg_three ⟨2 * x + 1, by linear_combination 4 * hq⟩

/-- **The Galois invariants of `μ₃(ℚ₃ˢ)` are trivial.** -/
theorem eq_zero_of_mem_H0_kummerCoeff_three {x : KummerCoeff (primeThree.adicCompletion ℚ) 3}
    (hx : x ∈ H0 (AbsoluteGaloisGroup (primeThree.adicCompletion ℚ))
      (KummerCoeff (primeThree.adicCompletion ℚ) 3)) : x = 0 := by
  obtain ⟨a, ha⟩ := (mem_H0_kummerCoeff_iff 3).1 hx
  have ha1 : a = 1 := by
    apply Subtype.ext
    apply Units.ext
    apply eq_one_of_pow_three_eq_one
    have := (mem_rootsOfUnity 3 (a : (primeThree.adicCompletion ℚ)ˣ)).1 a.property
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  rw [ha1, map_one] at ha
  exact Additive.toMul.injective ha.symm

end TauTrack.ShaThreeDescent.Sha27Three
