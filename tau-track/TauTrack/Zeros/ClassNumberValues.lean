module

public import TauTrack.Zeros.IdealCount
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Ramification
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import Mathlib.Tactic

/-!
# Values `L(1, χ)` from the class number formula

The values, first checked numerically in June 2026, as theorems.

* `LFunction_chiFour_one`: **`L(1, χ₋₄) = π/4`** (`ℚ(i)`: `h = 1`, `w = 4`, `D = −4`).
* `LFunction_chiThree_one`: **`L(1, χ₋₃) = π/(3√3)`** (`ℚ(ρ)`: `h = 1`, `w = 6`, `D = −3`).
* `LFunction_one_of_natAbs_discr_le_nine`: for an imaginary quadratic field `K` of discriminant
  `D ≠ −3, −4` with `|D| ≤ 9`, **`L(1, χ_D) = π/√|D|`**; in particular `π/√7` for `D = −7`
  (`LFunction_one_of_discr_eq_neg_seven`).
* `LFunction_one_sqrt_two`: for `K = ℚ(√2)`, **`L(1, χ₈) = log(1 + √2)/√2`** (real quadratic:
  `h = 1`, regulator `log(1 + √2)`, `D = 8`).

Everything rests on TauCeti: the class number formula `h = w √|D| L(1, χ_D)/(2π)` for imaginary
quadratic fields, `Res_{s=1} ζ_K = L(1, χ_D)`, the Minkowski bound (class number one for
`|D| ≤ 9`), and the regulator of `ℚ(√2)`. For `ℚ(i)` and `ℚ(ρ)` the fields are the cyclotomic
fields and the characters are the concrete `χ₄` and the quadratic character modulo `3`. For
`D = −7` and `D = 8` the statement is for any field with the stated property, with TauCeti's
character `χ_D` of its discriminant; such a field is not constructed here.

The TauCeti declarations used are
`TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_eq_neg_four`,
`…_of_discr_eq_neg_three` and `…_of_discr_ne` (the class number formula),
`TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one`,
`TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine` and
`TauCeti.NumberField.Sqrt2.regulator_eq_log_one_add_sqrt_two`.

Batch S22(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open NumberField Module Polynomial
open TauCeti.Multiquadratic

namespace TauTrack

/-- The character of a fundamental discriminant equal to `−4` is `chiFour`, on `L`-functions. -/
theorem LFunction_fundamentalDiscriminantChar_neg_four {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D)
    (h : D = -4) (s : ℂ) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) s =
      chiFour.LFunction s := by
  subst h
  have e : ((fundamentalDiscriminantChar (-4) hD).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ 4) = chiFour := by
    ext a
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (a : ZMod (-4 : ℤ).natAbs)
    simp only [chiFour, MulChar.ringHomComp_apply]
    rw [← hn]
    congr 1
    exact fundamentalDiscriminantChar_neg_four n
  exact congrArg (fun χ : DirichletCharacter ℂ 4 => χ.LFunction s) e

/-- The character of a fundamental discriminant equal to `−3` is `chiThree`, on `L`-functions. -/
theorem LFunction_fundamentalDiscriminantChar_neg_three {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D)
    (h : D = -3) (s : ℂ) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) s =
      chiThree.LFunction s := by
  subst h
  have e : ((fundamentalDiscriminantChar (-3) hD).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ 3) = chiThree := by
    ext a
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (a : ZMod (-3 : ℤ).natAbs)
    simp only [chiThree, MulChar.ringHomComp_apply]
    rw [← hn]
    congr 1
    rw [fundamentalDiscriminantChar_neg_three hD n, legendreSym]
  exact congrArg (fun χ : DirichletCharacter ℂ 3 => χ.LFunction s) e

theorem LFunction_chiFour_one_aux (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] : chiFour.LFunction 1 = (Real.pi : ℂ) / 4 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have : IsTotallyComplex K :=
    TauCeti.NumberField.GaussianRationals.isTotallyComplex hζ.minpoly_toInteger_eq_X_sq_add_one
  have hpid : IsPrincipalIdealRing (𝓞 K) := TauCeti.isPrincipalIdealRing_ringOfIntegers_four K
  have hcl : classNumber K = 1 := classNumber_eq_one_iff.mpr hpid
  have h := TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_eq_neg_four
    (finrank_gaussian K) (discr_gaussian K)
  rw [hcl, LFunction_fundamentalDiscriminantChar_neg_four _ (discr_gaussian K)] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Nat.cast_one, eq_div_iff hπ] at h
  linear_combination (-(1 : ℂ) / 4) * h

/-- **`L(1, χ₋₄) = π/4`** (Leibniz), from the class number formula for `ℚ(i)`. -/
theorem LFunction_chiFour_one : chiFour.LFunction 1 = (Real.pi : ℂ) / 4 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact LFunction_chiFour_one_aux (CyclotomicField 4 ℚ)

theorem LFunction_chiThree_one_aux (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] :
    chiThree.LFunction 1 = (Real.pi : ℂ) / (3 * (Real.sqrt 3 : ℂ)) := by
  have : IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
  have hpid : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  have hcl : classNumber K = 1 := classNumber_eq_one_iff.mpr hpid
  have h := TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_eq_neg_three
    (finrank_eisenstein K) (discr_eisenstein K)
  rw [hcl, LFunction_fundamentalDiscriminantChar_neg_three _ (discr_eisenstein K)] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Nat.cast_one, eq_div_iff hπ] at h
  rw [eq_div_iff (mul_ne_zero (by norm_num) h3)]
  linear_combination -h

/-- **`L(1, χ₋₃) = π/(3√3)`**, from the class number formula for `ℚ(ρ)`. -/
theorem LFunction_chiThree_one :
    chiThree.LFunction 1 = (Real.pi : ℂ) / (3 * (Real.sqrt 3 : ℂ)) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact LFunction_chiThree_one_aux (CyclotomicField 3 ℚ)

section General

variable {K : Type*} [Field K] [NumberField K]

/-- **`L(1, χ_D) = π/√|D|`** for an imaginary quadratic field of discriminant `D ≠ −3, −4` with
`|D| ≤ 9` (class number one by Minkowski's bound, two units). -/
theorem LFunction_one_of_natAbs_discr_le_nine [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (h3 : discr K ≠ -3) (h4 : discr K ≠ -4)
    (h9 : (discr K).natAbs ≤ 9) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)).ringHomComp
          (Int.castRingHom ℂ)) 1 =
      (Real.pi : ℂ) / (Real.sqrt |(discr K : ℝ)| : ℂ) := by
  have hpid : IsPrincipalIdealRing (𝓞 K) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hK h9
  have hcl : classNumber K = 1 := classNumber_eq_one_iff.mpr hpid
  have h := TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_ne hK h3 h4
  rw [hcl] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD : (Real.sqrt |(discr K : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  rw [Nat.cast_one, eq_div_iff hπ] at h
  rw [eq_div_iff hD]
  linear_combination -h

/-- **`L(1, χ₋₇) = π/√7`** for a quadratic field of discriminant `−7`. -/
theorem LFunction_one_of_discr_eq_neg_seven [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (h7 : discr K = -7) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)).ringHomComp
          (Int.castRingHom ℂ)) 1 = (Real.pi : ℂ) / (Real.sqrt 7 : ℂ) := by
  rw [LFunction_one_of_natAbs_discr_le_nine hK (by rw [h7]; norm_num) (by rw [h7]; norm_num)
    (by rw [h7]; norm_num), h7]
  norm_num

end General

section SqrtTwo

open NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- **`L(1, χ₈) = log(1 + √2)/√2`** for `K = ℚ(√2)`: the residue of `ζ_K` at `1` is
`2² · h · R/(w √D)` with `h = 1`, `R = log(1 + √2)`, `w = 2`, `D = 8`. -/
theorem LFunction_one_sqrt_two (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr
          (TauCeti.NumberField.Sqrt2.finrank_eq_two hmin hgen))).ringHomComp
          (Int.castRingHom ℂ)) 1 =
      ((Real.log (1 + Real.sqrt 2) / Real.sqrt 2 : ℝ) : ℂ) := by
  have hK := TauCeti.NumberField.Sqrt2.finrank_eq_two hmin hgen
  have hd : discr K = 8 := TauCeti.NumberField.Sqrt2.discr_eq_eight hmin hgen
  have hreal : IsTotallyReal K :=
    IsTotallyReal.of_zero_lt_discr (by rw [hd]; norm_num) (by rw [hK]; norm_num)
  have hr2 : nrComplexPlaces K = 0 := nrComplexPlaces_eq_zero_iff.mpr hreal
  have hr1 : nrRealPlaces K = 2 := by rw [← IsTotallyReal.finrank, hK]
  have hpid : IsPrincipalIdealRing (𝓞 K) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hK
      (by rw [hd]; norm_num)
  have hcl : classNumber K = 1 := classNumber_eq_one_iff.mpr hpid
  have hw : Units.torsionOrder K = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hK, hd]
    norm_num
  have hreg := TauCeti.NumberField.Sqrt2.regulator_eq_log_one_add_sqrt_two hmin hgen
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [← TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hK, dedekindZeta_residue_def,
    hr1, hr2, hreg, hcl, hw, hd]
  congr 1
  have e : |((8 : ℤ) : ℝ)| = 8 := by norm_num
  rw [e, h8]
  push_cast
  field_simp

end SqrtTwo

end TauTrack
