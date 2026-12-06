module

public import TauTrack.Manin.Level11Lattice
public import TauTrack.Manin.Level11Twist
import Mathlib.Tactic

/-!
# The twist of the level-11 newform by the character mod 3

Let `χ` be the nontrivial Dirichlet character mod 3 (the quadratic character of `ℚ(√−3)`,
odd). Birch–Manin (`gaussSum_mul_twistL_eq`, `Level11Twist.lean`) gives

  `g(χ) L(f ⊗ χ, 1) = 2πi (∫₀^{1/3} f − ∫₀^{2/3} f)`,

and the Manin symbols of `Level11Order.lean` evaluate the two integrals:
`∫₀^{1/3} f = 5I₀ + w` (the path `(1 0; 3 1)`) and `∫₀^{2/3} f = −w` (through `1/2`). So the right
side is `2πi (5I₀ + 2w) = 2πi · 2 Re w`, using `I₀ = iκ` and `Im w = −5κ/2`. With
`Re w ≠ 0` (`Level11Lattice.lean`) and `|g(χ)| = √3`:

  `L(f ⊗ χ, 1) ≠ 0` and `|L(f ⊗ χ, 1)| = 4π |Re w| / √3`.

Numerically `Re w = 0.23217787565…` and `L(f ⊗ χ, 1) = 1.6845…`
(`scripts/numerics/level11_twists.py`, the case `d = −3`); the numbers are not used.

The nonvanishing comes from the lattice property alone: an odd twist sees the real part of the
periods, an even twist the imaginary part. The value of `g(χ) = i√3` (sign included) is not
needed, only its absolute value (Mathlib's `norm_gaussSum_stdAddChar`).

Part of S35(i) in `docs/ROADMAP.md`.
-/

@[expose] public section

open Complex OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-- `∫₀^{1/3} f = 5I₀ + w`: the path `(1 0; 3 1)` from `0` to `1/3`, row `(3 : 1) = (1 : 4)`. -/
theorem cuspIntegral_zero_one_third :
    cuspIntegral eta11Form 𝟎 ((1 / 3 : ℚ) : OnePoint ℚ) =
      5 * cuspIntegral eta11Form 𝟎 ∞ + x 3 := by
  rw [← x_values.2.2.2.2.2.2.2.2.1,
    ← sym_eq_of_dvd_sub (mk2 1 0 3 1 (by ring)) 4 (by norm_num), sym,
    mapGL_smul_infty', mapGL_smul_zero']
  norm_num

/-- `∫₀^{2/3} f = −w`: through `1/2`, with `∫₀^{1/2} f = x 6 = 5I₀` and
`∫_{1/2}^{2/3} f = x 8 = −5I₀ − w` (the path `(2 1; 3 2)`). -/
theorem cuspIntegral_zero_two_thirds :
    cuspIntegral eta11Form 𝟎 ((2 / 3 : ℚ) : OnePoint ℚ) = -x 3 := by
  have h1 : cuspIntegral eta11Form 𝟎 ((1 / 2 : ℚ) : OnePoint ℚ) = x 6 := by
    rw [← sym_eq_of_dvd_sub (mk2 1 0 2 1 (by ring)) 6 (by norm_num), sym,
      mapGL_smul_infty', mapGL_smul_zero']
    norm_num
  have h2 : cuspIntegral eta11Form ((1 / 2 : ℚ) : OnePoint ℚ) ((2 / 3 : ℚ) : OnePoint ℚ) =
      x 8 := by
    rw [← sym_eq_of_dvd_sub (mk2 2 1 3 2 (by ring)) 8 (by norm_num), sym,
      mapGL_smul_infty', mapGL_smul_zero']
    norm_num
  rw [← cuspIntegral_add_adjacent' (Γ := Γ₁₁) eta11Form 𝟎 ((1 / 2 : ℚ) : OnePoint ℚ), h1, h2,
    x_values.2.2.2.2.1, x_values.2.2.2.2.2.2.2.2.2.1]
  ring

/-- `5I₀ + 2w = 2 Re w`. -/
theorem five_mul_add_two_mul_x_three :
    5 * cuspIntegral eta11Form 𝟎 ∞ + 2 * x 3 = 2 * ((x 3).re : ℂ) := by
  rw [cuspIntegral_zero_infty_eq]
  apply Complex.ext
  · simp
  · simp [im_x_three]
    ring

section Character

variable (ψ : DirichletCharacter ℂ 3)

/-- A nontrivial character mod the prime 3 is primitive. -/
theorem isPrimitive_of_ne_one (hψ : ψ ≠ 1) : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have h1 : ψ.conductor ≠ 1 := fun h ↦ hψ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
  rcases (Nat.dvd_prime Nat.prime_three).mp (DirichletCharacter.conductor_dvd_level ψ) with h | h
  · exact absurd h h1
  · exact h

/-- The nontrivial character mod 3 takes the value `−1` at `2`. -/
theorem apply_two_of_ne_one (hψ : ψ ≠ 1) : ψ 2 = -1 := by
  have hsq : ψ 2 * ψ 2 = 1 := by
    rw [← map_mul, show (2 : ZMod 3) * 2 = 1 from rfl, map_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · refine absurd ?_ hψ
    rw [MulChar.eq_one_iff]
    intro u
    have hu : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by decide
    rcases hu u with hu | hu <;> simp [hu, h]
  · exact h

/-- **The Manin-symbol sum for the character mod 3**: `∑_a χ(a) ∫₀^{a/3} f = 5I₀ + 2w`. -/
theorem sum_cuspIntegral_three (hψ : ψ ≠ 1) :
    ∑ a : ZMod 3, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) =
      5 * cuspIntegral eta11Form 𝟎 ∞ + 2 * x 3 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have c1 : cuspOf (1 : ZMod 3) = 1 / 3 := by
    simp [cuspOf, ZMod.val_one]
  have c2 : cuspOf (2 : ZMod 3) = 2 / 3 := by
    simp only [cuspOf]
    rw [show ZMod.val (2 : ZMod 3) = 2 from rfl]
    norm_num
  rw [c1, c2, cuspIntegral_zero_one_third, cuspIntegral_zero_two_thirds,
    apply_two_of_ne_one ψ hψ, map_one, MulChar.map_zero]
  ring

/-- **Birch–Manin for the character mod 3**: `g(χ) L(f ⊗ χ⁻¹, 1) = 2πi · 2 Re w`. -/
theorem gaussSum_mul_twistL_three (hψ : ψ ≠ 1) :
    gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹ = 2 * π * I * (2 * ((x 3).re : ℂ)) := by
  rw [gaussSum_mul_twistL_eq (isPrimitive_of_ne_one ψ hψ) hψ, sum_cuspIntegral_three ψ hψ,
    five_mul_add_two_mul_x_three]

/-- **`|L(f ⊗ χ, 1)| = 4π |Re w| / √3`** for the nontrivial character `χ` mod 3. -/
theorem norm_twistL_three (hψ : ψ ≠ 1) :
    ‖twistL ψ‖ = 4 * π * |(x 3).re| / √3 := by
  have hψ' : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have h := congrArg norm (gaussSum_mul_twistL_three ψ⁻¹ hψ')
  rw [inv_inv, norm_mul,
    DirichletCharacter.norm_gaussSum_stdAddChar (isPrimitive_of_ne_one ψ⁻¹ hψ')] at h
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [Nat.cast_ofNat] at h
  rw [eq_div_iff h3.ne', mul_comm, h]
  simp [abs_of_pos Real.pi_pos]
  ring

/-- **`L(f ⊗ χ, 1) ≠ 0`** for the nontrivial character `χ` mod 3, as Mathlib's `L`-function of
TauCeti's twist `f ⊗ χ` (level `Γ₁(99)`) at `s = 1`. -/
theorem L_twistForm_three_ne_zero (hψ : ψ ≠ 1) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (twistForm ψ) 1 ≠ 0 := by
  rw [← twistL_eq_L, ← norm_ne_zero_iff, norm_twistL_three ψ hψ]
  have := re_x_three_ne_zero
  positivity

end Character

end TauTrack.Manin
