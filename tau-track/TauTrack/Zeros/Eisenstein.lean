module

public import TauTrack.SerreDerivative.Hessian
public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
import Mathlib.Tactic

/-!
# The zeros of `E₄` and `E₆`

`ρ = e^{2πi/3}` and `i` are the two elliptic points of `SL(2, ℤ)`.

* `E₄_eq_zero_iff`: **`E₄(z) = 0` if and only if `z` is in the orbit of `ρ`.**
* `E₆_eq_zero_iff`: **`E₆(z) = 0` if and only if `z` is in the orbit of `i`.**
* `im_smul_ρ`, `im_smul_I`: for `γ = (a b; c d)`,
  `Im(γ·ρ) = (√3/2) / (c² − c d + d²)` and `Im(γ·i) = 1 / (c² + d²)`.
* `exists_E₄_zero_im_iff`: **the heights of the zeros of `E₄` are the numbers
  `(√3/2) / (c² − c d + d²)` with `c, d` coprime**; `c² − c d + d²` is the norm of the Eisenstein
  integer `c ρ + d`.
* `exists_E₆_zero_im_iff`: **the heights of the zeros of `E₆` are the numbers `1 / (c² + d²)`
  with `c, d` coprime**; `c² + d²` is the norm of the Gaussian integer `c i + d`.

Together with `SerreDerivative/Hessian.lean` (all these zeros are simple) this describes the
divisors of `E₄` and `E₆` completely.

## Proof

TauCeti's valence formula (`valence_formula`) for a nonzero form of weight `k`:

  `N + (1/2) ord_i + (1/3) ord_ρ + ord_∞ = k/12`,

with `N` the sum of the orders over the other orbits, all four terms integers `≥ 0`.

* `k = 4`: multiply by 6: `6N + 3 ord_i + 2 ord_ρ + 6 ord_∞ = 2`, so `ord_ρ ≠ 0`
  (otherwise the left side is divisible by 3).
* `k = 6`: `6N + 3 ord_i + 2 ord_ρ + 6 ord_∞ = 3`, so `ord_i` is odd.
* No other zeros: an orbit of elliptic order `e` carries no zero when `k e < 12` (TauCeti,
  `orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve`). For `E₄` this
  excludes every orbit but that of `ρ`. For `E₆` it excludes the orbits with `e = 1`, and the
  orbit of `ρ` is excluded because `E₄` vanishes there and `E₄`, `E₆` have no common zero.

Batch S21(a) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries Derivative MulAction
open TauCeti TauCeti.ModularForm TauCeti.ModularGroup
open scoped MatrixGroups Modular Manifold

namespace TauTrack

/-! ## Heights of the points of the two elliptic orbits -/

/-- `Im(γ·ρ) = (√3/2) / (c² − c d + d²)`. -/
theorem im_smul_ρ (γ : SL(2, ℤ)) :
    (γ • ρ).im = (Real.sqrt 3 / 2) /
      ((γ 1 0 : ℝ) ^ 2 - (γ 1 0 : ℝ) * (γ 1 1 : ℝ) + (γ 1 1 : ℝ) ^ 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : (ρ : ℂ).re = -1 / 2 := rfl
  have him : (ρ : ℂ).im = Real.sqrt 3 / 2 := rfl
  have him' : ρ.im = Real.sqrt 3 / 2 := rfl
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, him']
  congr 1
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, hre, him]
  ring_nf
  rw [h3]
  ring

/-- `Im(γ·i) = 1 / (c² + d²)`. -/
theorem im_smul_I (γ : SL(2, ℤ)) :
    (γ • (I : ℍ)).im = 1 / ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, UpperHalfPlane.I_im]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

/-! ## The zero sets -/

theorem E₄_ne_zero_fun : (⇑E₄ : ℍ → ℂ) ≠ 0 := by
  intro h
  have h1 := hessian_E₄ I
  have hD : D (⇑E₄ : ℍ → ℂ) = 0 := by
    rw [h]
    exact normalizedDerivOfComplex_const 0
  have h2 : E₄ I = 0 := congrFun h I
  rw [hD, h2] at h1
  exact discriminant_ne_zero I (by simpa using h1.symm)

theorem E₆_ne_zero_fun : (⇑E₆ : ℍ → ℂ) ≠ 0 := by
  intro h
  have h6 : E₆ ρ = 0 := congrFun h ρ
  have hD : D (⇑E₆ : ℍ → ℂ) ρ = 0 := by
    rw [h]
    exact congrFun (normalizedDerivOfComplex_const 0) ρ
  exact D_E₆_ne_zero_of_E₆_eq_zero h6 hD

/-- Arithmetic of the valence formula in weight 4: the order at `ρ` is not zero. -/
theorem valence_aux_four (N a b c : ℤ)
    (h : (N : ℂ) + 1 / 2 * (a : ℂ) + 1 / 3 * (b : ℂ) + (c : ℂ) = ((4 : ℤ) : ℂ) / 12) : b ≠ 0 := by
  have h1 : ((6 * N + 3 * a + 2 * b + 6 * c : ℤ) : ℂ) = ((2 : ℤ) : ℂ) := by
    push_cast at h ⊢
    linear_combination 6 * h
  have h2 : 6 * N + 3 * a + 2 * b + 6 * c = 2 := by exact_mod_cast h1
  omega

/-- Arithmetic of the valence formula in weight 6: the order at `i` is not zero. -/
theorem valence_aux_six (N a b c : ℤ)
    (h : (N : ℂ) + 1 / 2 * (a : ℂ) + 1 / 3 * (b : ℂ) + (c : ℂ) = ((6 : ℤ) : ℂ) / 12) : a ≠ 0 := by
  have h1 : ((6 * N + 3 * a + 2 * b + 6 * c : ℤ) : ℂ) = ((3 : ℤ) : ℂ) := by
    push_cast at h ⊢
    linear_combination 6 * h
  have h2 : 6 * N + 3 * a + 2 * b + 6 * c = 3 := by exact_mod_cast h1
  omega

/-- **`E₄(ρ) = 0`.** -/
theorem E₄_ρ : E₄ ρ = 0 := by
  by_contra h
  exact valence_aux_four _ _ _ _ (valence_formula E₄ E₄_ne_zero_fun)
    ((orderOfVanishingAt_eq_zero_iff E₄.holo' E₄_ne_zero_fun).mpr h)

/-- **`E₆(i) = 0`.** -/
theorem E₆_I : E₆ I = 0 := by
  by_contra h
  exact valence_aux_six _ _ _ _ (valence_formula E₆ E₆_ne_zero_fun)
    ((orderOfVanishingAt_eq_zero_iff E₆.holo' E₆_ne_zero_fun).mpr h)

/-- Membership in an orbit, in terms of the orbit space. -/
theorem mk_eq_mk_iff_exists_smul (z w : ℍ) :
    (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' w ↔
      ∃ γ : SL(2, ℤ), γ • w = z :=
  Quotient.eq''

/-- **The zeros of `E₄` are the points of the orbit of `ρ`.** -/
theorem E₄_eq_zero_iff (z : ℍ) : E₄ z = 0 ↔ ∃ γ : SL(2, ℤ), γ • ρ = z := by
  set q : orbitRel.Quotient SL(2, ℤ) ℍ := Quotient.mk'' z with hq
  have hord : orderOfVanishingOnOrbit E₄ q = orderOfVanishingAt (⇑E₄) z :=
    orderOfVanishingOnOrbit_mk E₄ z
  constructor
  · intro h
    by_contra hne
    have hqρ : q ≠ Quotient.mk'' ρ := fun e => hne ((mk_eq_mk_iff_exists_smul z ρ).mp e)
    have he : ellipticOrder q ≤ 2 := by
      by_cases hI : q = Quotient.mk'' I
      · rw [hI, ellipticOrder_I]
      · rw [ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hI hqρ]
        norm_num
    have he' : ((ellipticOrder q : ℕ) : ℤ) ≤ 2 := by exact_mod_cast he
    have h0 := orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve E₄ (q := q)
      (by linarith)
    rw [hord] at h0
    exact (orderOfVanishingAt_eq_zero_iff E₄.holo' E₄_ne_zero_fun).mp h0 h
  · intro h
    have e : q = Quotient.mk'' ρ := (mk_eq_mk_iff_exists_smul z ρ).mpr h
    by_contra hz
    have h0 := (orderOfVanishingAt_eq_zero_iff E₄.holo' E₄_ne_zero_fun).mpr hz
    have h1 : orderOfVanishingOnOrbit E₄ q = 0 := hord.trans h0
    rw [e, orderOfVanishingOnOrbit_mk] at h1
    exact (orderOfVanishingAt_eq_zero_iff E₄.holo' E₄_ne_zero_fun).mp h1 E₄_ρ

/-- **The zeros of `E₆` are the points of the orbit of `i`.** -/
theorem E₆_eq_zero_iff (z : ℍ) : E₆ z = 0 ↔ ∃ γ : SL(2, ℤ), γ • (I : ℍ) = z := by
  set q : orbitRel.Quotient SL(2, ℤ) ℍ := Quotient.mk'' z with hq
  have hord : orderOfVanishingOnOrbit E₆ q = orderOfVanishingAt (⇑E₆) z :=
    orderOfVanishingOnOrbit_mk E₆ z
  constructor
  · intro h
    by_contra hne
    have hqI : q ≠ Quotient.mk'' I := fun e => hne ((mk_eq_mk_iff_exists_smul z I).mp e)
    have hqρ : q ≠ Quotient.mk'' ρ := fun e =>
      E₄_ne_zero_of_E₆_eq_zero h ((E₄_eq_zero_iff z).mpr ((mk_eq_mk_iff_exists_smul z ρ).mp e))
    have he := ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hqI hqρ
    have h0 := orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve E₆ (q := q)
      (by rw [he]; norm_num)
    rw [hord] at h0
    exact (orderOfVanishingAt_eq_zero_iff E₆.holo' E₆_ne_zero_fun).mp h0 h
  · intro h
    have e : q = Quotient.mk'' I := (mk_eq_mk_iff_exists_smul z I).mpr h
    by_contra hz
    have h0 := (orderOfVanishingAt_eq_zero_iff E₆.holo' E₆_ne_zero_fun).mpr hz
    have h1 : orderOfVanishingOnOrbit E₆ q = 0 := hord.trans h0
    rw [e, orderOfVanishingOnOrbit_mk] at h1
    exact (orderOfVanishingAt_eq_zero_iff E₆.holo' E₆_ne_zero_fun).mp h1 E₆_I

/-! ## The heights of the zeros -/

/-- **The heights of the zeros of `E₄`** are the numbers `(√3/2) / (c² − c d + d²)` with `c, d`
coprime integers. -/
theorem exists_E₄_zero_im_iff (y : ℝ) :
    (∃ z : ℍ, E₄ z = 0 ∧ z.im = y) ↔
      ∃ c d : ℤ, IsCoprime c d ∧
        y = (Real.sqrt 3 / 2) / ((c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨γ, rfl⟩ := (E₄_eq_zero_iff z).mp hz
    exact ⟨γ 1 0, γ 1 1, ModularGroup.bottom_row_coprime γ, im_smul_ρ γ⟩
  · rintro ⟨c, d, hcd, rfl⟩
    obtain ⟨γ, -, hγ⟩ := ModularGroup.bottom_row_surj (R := ℤ) (show ![c, d] ∈ _ from hcd)
    have h0 : γ 1 0 = c := congrFun hγ 0
    have h1 : γ 1 1 = d := congrFun hγ 1
    exact ⟨γ • ρ, (E₄_eq_zero_iff _).mpr ⟨γ, rfl⟩, by rw [im_smul_ρ, h0, h1]⟩

/-- **The heights of the zeros of `E₆`** are the numbers `1 / (c² + d²)` with `c, d` coprime
integers. -/
theorem exists_E₆_zero_im_iff (y : ℝ) :
    (∃ z : ℍ, E₆ z = 0 ∧ z.im = y) ↔
      ∃ c d : ℤ, IsCoprime c d ∧ y = 1 / ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨γ, rfl⟩ := (E₆_eq_zero_iff z).mp hz
    exact ⟨γ 1 0, γ 1 1, ModularGroup.bottom_row_coprime γ, im_smul_I γ⟩
  · rintro ⟨c, d, hcd, rfl⟩
    obtain ⟨γ, -, hγ⟩ := ModularGroup.bottom_row_surj (R := ℤ) (show ![c, d] ∈ _ from hcd)
    have h0 : γ 1 0 = c := congrFun hγ 0
    have h1 : γ 1 1 = d := congrFun hγ 1
    exact ⟨γ • (I : ℍ), (E₆_eq_zero_iff _).mpr ⟨γ, rfl⟩, by rw [im_smul_I, h0, h1]⟩

end TauTrack
