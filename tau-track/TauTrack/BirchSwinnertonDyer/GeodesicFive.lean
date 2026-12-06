module

public import TauTrack.Manin.Level11TwistThree
public import TauTrack.Manin.Level11EichlerShimura
import Mathlib.Tactic

/-!
# The closed geodesic of discriminant 5 on `X₀(11)`: its period, and the law `P² = g(χ)·L(f, 1)·L(f ⊗ χ, 1)`

The form `Q = [11, 7, 1]` (`11x² + 7xy + y²`, discriminant `5`) has the automorph `γ = (−2 −1; 11 5) ∈ Γ₀(11)`, of trace
`3` (Pell: `3² − 5·1² = 4`). Its fixed points on the real line are the roots `(−7 ± √5)/22` of `Q`, and the semicircle
joining them maps to a closed geodesic on `X₀(11)` (`scripts/numerics/geodesic_periods_11a.py`, S48 stage 8(c)).

* `geodesicFive_form`, `geodesicFive_fixed`, `geodesicFive_roots`: `γ` preserves `Q`; its fixed points are the roots
  of `Q`; they satisfy `(22z + 7)² = 5`.
* `period11_geodesicFive`: **the period of `f = η(z)²η(11z)²` round the geodesic is `−5·I₀`**, `I₀ = ∫₀^{i∞} f`. In the
  normalisation `2πi∫`: it is `5·L(f, 1) = Ω`, the real period (`two_pi_I_mul_period11_geodesicFive`).
* `cuspIntegral_zero_one_fifth`, `…_two_fifths`, `…_three_fifths`, `…_four_fifths`: the Manin symbols of the four
  cusps `a/5`: `−5I₀`, `10I₀ + w`, `5I₀ − w`, `−5I₀`.
* `gaussSum_mul_twistL_five`: **Birch–Manin for the quadratic character `χ` mod 5**:
  `g(χ)·L(f ⊗ χ, 1) = 2πi·(−25·I₀) = 25·L(f, 1)`.
* `geodesicFive_law`: **`(2πi·period)² = L(f, 1)·g(χ)·L(f ⊗ χ, 1)`**. Since `g(χ) = √5` for this character
  (Gauss; `|g(χ)| = √5` is in Mathlib), this is `P₅² = √5·L(f, 1)·L(f ⊗ χ₅, 1)`: the law that the script tests for
  thirteen discriminants, proved here for `D = 5`.

The character is any `ψ : DirichletCharacter ℂ 5` with `ψ 2 = −1`; then `ψ` is the quadratic character of `ℚ(√5)`.
-/

@[expose] public section

open Complex OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups ModularForm Real ComplexConjugate

namespace TauTrack.Manin

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ### The automorph of `[11, 7, 1]` -/

/-- The automorph `(−2 −1; 11 5)` of the form `11x² + 7xy + y²` of discriminant 5. -/
def geodesicFive : SL(2, ℤ) := mk2 (-2) (-1) 11 5 (by norm_num)

theorem geodesicFive_mem : geodesicFive ∈ Gamma0 11 :=
  mem_Gamma0_of_dvd (by simp [geodesicFive])

/-- `γ` preserves the form `Q(x, y) = 11x² + 7xy + y²`. -/
theorem geodesicFive_form (x y : ℤ) :
    11 * (-2 * x - y) ^ 2 + 7 * (-2 * x - y) * (11 * x + 5 * y) + (11 * x + 5 * y) ^ 2 =
      11 * x ^ 2 + 7 * x * y + y ^ 2 := by
  ring

/-- The fixed points of `z ↦ (−2z − 1)/(11z + 5)` are the roots of `11z² + 7z + 1`. -/
theorem geodesicFive_fixed (z : ℂ) (hz : 11 * z + 5 ≠ 0) :
    (-2 * z - 1) / (11 * z + 5) = z ↔ 11 * z ^ 2 + 7 * z + 1 = 0 := by
  rw [div_eq_iff hz]
  constructor <;> intro h <;> linear_combination -h

/-- The roots of `Q` are the real quadratic numbers with `(22z + 7)² = 5`. -/
theorem geodesicFive_roots (z : ℂ) : 11 * z ^ 2 + 7 * z + 1 = 0 ↔ (22 * z + 7) ^ 2 = 5 := by
  constructor
  · intro h
    linear_combination 44 * h
  · intro h
    linear_combination (1 / 44 : ℂ) * h

/-! ### Its period -/

/-- The inverse of `γ₀ = (6 1; 11 2)`. -/
def gamma0ElevenInv : SL(2, ℤ) := mk2 2 (-1) (-11) 6 (by norm_num)

theorem gamma0Eleven_mul_inv : gamma0Eleven * gamma0ElevenInv = 1 := by
  decide

/-- **The period of `f` round the closed geodesic of discriminant 5 is `−5·I₀`.** The geodesic's matrix has the same
cusp `γ∞ = −2/11` as `γ₀⁻¹`, and the period of `γ₀` is `5I₀` (S36). -/
theorem period11_geodesicFive :
    period11 geodesicFive = -(5 * cuspIntegral eta11Form 𝟎 ∞) := by
  have hcusp : mapGL ℚ geodesicFive • (∞ : OnePoint ℚ) = mapGL ℚ gamma0ElevenInv • ∞ := by
    rw [mapGL_smul_infty', mapGL_smul_infty']
    simp [geodesicFive, gamma0ElevenInv, mk2]
    norm_num
  have h2 : period11 geodesicFive = period11 gamma0ElevenInv := by
    rw [period11, period11, hcusp]
  have h3 := period11_mul (γ := gamma0Eleven) (δ := gamma0ElevenInv) gamma0Eleven_mem
  rw [gamma0Eleven_mul_inv, period11_one] at h3
  rw [h2, five_mul_cuspIntegral]
  linear_combination -h3

/-- The same period lies in the period lattice. -/
theorem period11_geodesicFive_mem : period11 geodesicFive ∈ periodLattice11 :=
  period11_mem geodesicFive_mem

/-- In the normalisation `2πi∫`: **the period of the geodesic is `5·L(f, 1)`**, the real period `Ω`. -/
theorem two_pi_I_mul_period11_geodesicFive :
    2 * π * I * period11 geodesicFive =
      5 * ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1 := by
  rw [period11_geodesicFive, cuspIntegral_zero_infty_eq_L]
  have h : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-! ### The four cusps `a/5` -/

/-- `∫₀^{1/5} f = −5I₀`: the path `(1 0; 5 1)`, row `(5 : 1) = (1 : 9)`. -/
theorem cuspIntegral_zero_one_fifth :
    cuspIntegral eta11Form 𝟎 ((1 / 5 : ℚ) : OnePoint ℚ) = -5 * cuspIntegral eta11Form 𝟎 ∞ := by
  rw [← x_values.2.2.2.2.2.2.1,
    ← sym_eq_of_dvd_sub (mk2 1 0 5 1 (by ring)) 9 (by norm_num), sym,
    mapGL_smul_infty', mapGL_smul_zero']
  norm_num

theorem cuspIntegral_zero_one_half :
    cuspIntegral eta11Form 𝟎 ((1 / 2 : ℚ) : OnePoint ℚ) = x 6 := by
  rw [← sym_eq_of_dvd_sub (mk2 1 0 2 1 (by ring)) 6 (by norm_num), sym,
    mapGL_smul_infty', mapGL_smul_zero']
  norm_num

/-- `∫₀^{2/5} f = 10I₀ + w`: through `1/2`, with `∫_{1/2}^{2/5} f = x 4` (the path `(−2 1; −5 2)`). -/
theorem cuspIntegral_zero_two_fifths :
    cuspIntegral eta11Form 𝟎 ((2 / 5 : ℚ) : OnePoint ℚ) =
      10 * cuspIntegral eta11Form 𝟎 ∞ + x 3 := by
  have h2 : cuspIntegral eta11Form ((1 / 2 : ℚ) : OnePoint ℚ) ((2 / 5 : ℚ) : OnePoint ℚ) =
      x 4 := by
    rw [← sym_eq_of_dvd_sub (mk2 (-2) 1 (-5) 2 (by ring)) 4 (by norm_num), sym,
      mapGL_smul_infty', mapGL_smul_zero']
    norm_num
  rw [← cuspIntegral_add_adjacent' (Γ := Γ₁₁) eta11Form 𝟎 ((1 / 2 : ℚ) : OnePoint ℚ),
    cuspIntegral_zero_one_half, h2, x_values.2.2.2.2.1, x_values.2.2.2.2.2.2.2.2.1]
  ring

/-- `∫₀^{3/5} f = 5I₀ − w`: through `1/2`, with `∫_{1/2}^{3/5} f = x 7` (the path `(3 1; 5 2)`). -/
theorem cuspIntegral_zero_three_fifths :
    cuspIntegral eta11Form 𝟎 ((3 / 5 : ℚ) : OnePoint ℚ) =
      5 * cuspIntegral eta11Form 𝟎 ∞ - x 3 := by
  have h2 : cuspIntegral eta11Form ((1 / 2 : ℚ) : OnePoint ℚ) ((3 / 5 : ℚ) : OnePoint ℚ) =
      x 7 := by
    rw [← sym_eq_of_dvd_sub (mk2 3 1 5 2 (by ring)) 7 (by norm_num), sym,
      mapGL_smul_infty', mapGL_smul_zero']
    norm_num
  rw [← cuspIntegral_add_adjacent' (Γ := Γ₁₁) eta11Form 𝟎 ((1 / 2 : ℚ) : OnePoint ℚ),
    cuspIntegral_zero_one_half, h2, x_values.2.2.2.2.1, x_values.2.2.2.2.2.2.2.1]
  ring

/-- `∫₀^{4/5} f = −5I₀`: through `1`, with `∫₀^{1} f = x 1 = 0` and `∫_{1}^{4/5} f = x 2` (the path `(−4 1; −5 1)`). -/
theorem cuspIntegral_zero_four_fifths :
    cuspIntegral eta11Form 𝟎 ((4 / 5 : ℚ) : OnePoint ℚ) = -5 * cuspIntegral eta11Form 𝟎 ∞ := by
  have h1 : cuspIntegral eta11Form 𝟎 ((1 : ℚ) : OnePoint ℚ) = x 1 := by
    rw [← sym_eq_of_dvd_sub (mk2 1 0 1 1 (by ring)) 1 (by norm_num), sym,
      mapGL_smul_infty', mapGL_smul_zero']
    norm_num
  have h2 : cuspIntegral eta11Form ((1 : ℚ) : OnePoint ℚ) ((4 / 5 : ℚ) : OnePoint ℚ) = x 2 := by
    rw [← sym_eq_of_dvd_sub (mk2 (-4) 1 (-5) 1 (by ring)) 2 (by norm_num), sym,
      mapGL_smul_infty', mapGL_smul_zero']
    norm_num
  rw [← cuspIntegral_add_adjacent' (Γ := Γ₁₁) eta11Form 𝟎 ((1 : ℚ) : OnePoint ℚ), h1, h2,
    x_values.2.1, x_values.2.2.2.2.2.1]
  ring

/-! ### The quadratic character mod 5 and the law -/

section Character

variable (ψ : DirichletCharacter ℂ 5)

theorem ne_one_of_apply_two (h2 : ψ 2 = -1) : ψ ≠ 1 := by
  intro h
  rw [h] at h2
  have hu : IsUnit (2 : ZMod 5) := by decide
  rw [MulChar.one_apply hu] at h2
  norm_num at h2

/-- A nontrivial character mod the prime 5 is primitive. -/
theorem isPrimitive_five_of_ne_one (hψ : ψ ≠ 1) : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have h1 : ψ.conductor ≠ 1 := fun h ↦ hψ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
  rcases (Nat.dvd_prime Nat.prime_five).mp (DirichletCharacter.conductor_dvd_level ψ) with h | h
  · exact absurd h h1
  · exact h

/-- **The Manin-symbol sum for the quadratic character mod 5**: `∑_a χ(a) ∫₀^{a/5} f = −25·I₀`. -/
theorem sum_cuspIntegral_five (h2 : ψ 2 = -1) :
    ∑ a : ZMod 5, ψ a * cuspIntegral eta11Form 𝟎 ((cuspOf a : ℚ) : OnePoint ℚ) =
      -25 * cuspIntegral eta11Form 𝟎 ∞ := by
  have h4 : ψ 4 = 1 := by
    rw [show (4 : ZMod 5) = 2 * 2 from rfl, map_mul, h2]
    norm_num
  have h3 : ψ 3 = -1 := by
    rw [show (3 : ZMod 5) = 2 * 4 from rfl, map_mul, h2, h4]
    norm_num
  have h0 : ψ 0 = 0 := MulChar.map_nonunit ψ (by decide)
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have c1 : cuspOf (1 : ZMod 5) = 1 / 5 := by
    simp only [cuspOf]
    rw [show ZMod.val (1 : ZMod 5) = 1 from rfl]
    norm_num
  have c2 : cuspOf (2 : ZMod 5) = 2 / 5 := by
    simp only [cuspOf]
    rw [show ZMod.val (2 : ZMod 5) = 2 from rfl]
    norm_num
  have c3 : cuspOf (3 : ZMod 5) = 3 / 5 := by
    simp only [cuspOf]
    rw [show ZMod.val (3 : ZMod 5) = 3 from rfl]
    norm_num
  have c4 : cuspOf (4 : ZMod 5) = 4 / 5 := by
    simp only [cuspOf]
    rw [show ZMod.val (4 : ZMod 5) = 4 from rfl]
    norm_num
  rw [c1, c2, c3, c4, cuspIntegral_zero_one_fifth, cuspIntegral_zero_two_fifths,
    cuspIntegral_zero_three_fifths, cuspIntegral_zero_four_fifths, h2, h3, h4, map_one, h0]
  ring

/-- **Birch–Manin for the quadratic character mod 5**: `g(χ)·L(f ⊗ χ⁻¹, 1) = 2πi·(−25·I₀)`. -/
theorem gaussSum_mul_twistL_five (h2 : ψ 2 = -1) :
    gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹ =
      2 * π * I * (-25 * cuspIntegral eta11Form 𝟎 ∞) := by
  have hψ := ne_one_of_apply_two ψ h2
  rw [gaussSum_mul_twistL_eq (isPrimitive_five_of_ne_one ψ hψ) hψ, sum_cuspIntegral_five ψ h2]

/-- The same value, through `L(f, 1)`: `g(χ)·L(f ⊗ χ⁻¹, 1) = 25·L(f, 1)`. -/
theorem gaussSum_mul_twistL_five_eq_L (h2 : ψ 2 = -1) :
    gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹ =
      25 * ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1 := by
  rw [gaussSum_mul_twistL_five ψ h2, cuspIntegral_zero_infty_eq_L]
  have h : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-- **The law at `D = 5`**: the square of the period of the closed geodesic is
`L(f, 1)·g(χ)·L(f ⊗ χ, 1)`, for the quadratic character `χ` mod 5. With `g(χ) = √5`:
`P₅² = √5·L(f, 1)·L(f ⊗ χ₅, 1)`. -/
theorem geodesicFive_law (h2 : ψ 2 = -1) :
    (2 * π * I * period11 geodesicFive) ^ 2 =
      ModularForm.L (by norm_num : (0 : ℤ) < 2) eta11Form 1 *
        (gaussSum ψ ZMod.stdAddChar * twistL ψ⁻¹) := by
  rw [two_pi_I_mul_period11_geodesicFive, gaussSum_mul_twistL_five_eq_L ψ h2]
  ring

end Character

end TauTrack.Manin
