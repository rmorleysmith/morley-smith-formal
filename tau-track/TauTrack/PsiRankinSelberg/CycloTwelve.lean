module

public import Mathlib
public import TauTrack.PsiRankinSelberg.HeckeSplit

/-!
# The ring `ℤ[ζ₁₂]` in coordinates

S69, `L(ψ)` over the ideals of `ℤ[ζ₁₂]` (`docs/S69-RANKIN-SELBERG-P.md`, stage 5(d), the ideal
layer). Here `K = ℚ(ζ₁₂)` is Mathlib's `CyclotomicField 12 ℚ` and `ζ` its chosen primitive root,
seen in `𝓞 K`.

* **Coordinates.** `ζ⁴ = ζ² − 1` (`zeta_rel`), so `𝓞 K = ℤ[ζ]` has the basis `1, ζ, ζ², ζ³`
  (`basis4`, from Mathlib's integral power basis); `coord c = c₀ + c₁ζ + c₂ζ² + c₃ζ³` is a
  bijection (`coordEquiv`) and products are polynomial in coordinates (`coord_mul`).
* **Galois conjugates.** `σ_t : ζ ↦ ζᵗ` for `t = 5, 7, 11` in coordinates (`gal5`, `gal7`,
  `gal11`; `coord_gal5` etc. give `Σ cⱼζ^{jt}`).
* **Relative norms.** `π·σ₅(π) = a + b·ζ³` with `(a, b) = normI π` and `π·σ₇(π) = c + d·ζ⁴` with
  `(c, d) = normRho π` (`coord_mul_gal5`, `coord_mul_gal7`), the norm maps of `HeckeSplit` to
  `ℚ(i)` (`i = ζ³`) and `ℚ(ρ)` (`ρ = ζ⁴`).
* **The norm.** `π σ₅(π) σ₇(π) σ₁₁(π) = N(π) = a² + b²` (`coord_prod_gal`), and Mathlib's
  `Algebra.norm ℤ` is the same number (`norm_coord`, the determinant of multiplication); hence
  `N((π)) = a² + b²` (`absNorm_span_coord`).
* **Class number one.** `|disc K| = 144 < (4π²/3)²`, so `𝓞 K` is a principal ideal ring by
  Minkowski's bound (`isPrincipalIdealRing`).
-/

@[expose] public section

open NumberField Ideal Polynomial

namespace TauTrack.PsiRankinSelberg.CycloTwelve

open TauTrack.PsiRankinSelberg.HeckeSplit

/-- `K = ℚ(ζ₁₂)`. -/
abbrev Kz := CyclotomicField 12 ℚ

instance : NeZero (12 : ℕ) := ⟨by norm_num⟩

instance : NeZero ((12 : ℕ) : ℚ) := ⟨by norm_num⟩

instance isCyclotomicExtension_Kz : IsCyclotomicExtension {12} ℚ Kz :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

theorem hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 12 ℚ Kz) 12 :=
  IsCyclotomicExtension.zeta_spec 12 ℚ Kz

/-- `ζ₁₂` in `𝓞 K`. -/
noncomputable def ζ : 𝓞 Kz := hζ.toInteger

theorem zeta_prim : IsPrimitiveRoot ζ 12 := hζ.toInteger_isPrimitiveRoot

theorem zeta_rel : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
  have h6 : ζ ^ 6 = -1 := (zeta_prim.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have h2 : ζ ^ 2 + 1 ≠ 0 := by
    intro h
    have h4 : ζ ^ 4 = 1 := by linear_combination (ζ ^ 2 - 1) * h
    have := zeta_prim.dvd_of_pow_eq_one 4 h4
    norm_num at this
  have : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by linear_combination h6
  exact (mul_eq_zero.mp this).resolve_left h2

theorem zeta_six : ζ ^ 6 = -1 := by linear_combination (ζ ^ 2 + 1) * zeta_rel

theorem zeta_twelve : ζ ^ 12 = 1 := zeta_prim.pow_eq_one

/-! ### Coordinates -/

/-- `c₀ + c₁ζ + c₂ζ² + c₃ζ³`. -/
noncomputable def coord (c : Fin 4 → ℤ) : 𝓞 Kz :=
  (c 0 : 𝓞 Kz) + c 1 * ζ + c 2 * ζ ^ 2 + c 3 * ζ ^ 3

theorem totient_twelve : Nat.totient 12 = 4 := by decide

theorem pb_dim : hζ.integralPowerBasis.dim = 4 := by
  rw [IsPrimitiveRoot.integralPowerBasis_dim, totient_twelve]

/-- The basis `1, ζ, ζ², ζ³` of `𝓞 K`. -/
noncomputable def basis4 : Module.Basis (Fin 4) ℤ (𝓞 Kz) :=
  hζ.integralPowerBasis.basis.reindex (finCongr pb_dim)

theorem basis4_apply (j : Fin 4) : basis4 j = ζ ^ (j : ℕ) := by
  rw [basis4, Module.Basis.reindex_apply, PowerBasis.coe_basis, IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

theorem coord_eq (c : Fin 4 → ℤ) : coord c = basis4.equivFun.symm c := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_four]
  simp only [basis4_apply, zsmul_eq_mul, coord]
  norm_num

/-- **The coordinates** of `𝓞 K` in the basis `1, ζ, ζ², ζ³`. -/
noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ 𝓞 Kz where
  toFun := coord
  invFun := basis4.equivFun
  left_inv c := by rw [coord_eq]; exact basis4.equivFun.apply_symm_apply c
  right_inv x := by rw [coord_eq]; exact basis4.equivFun.symm_apply_apply x

theorem coordEquiv_apply (c : Fin 4 → ℤ) : coordEquiv c = coord c := rfl

theorem coord_surjective (x : 𝓞 Kz) : ∃ c, coord c = x := coordEquiv.surjective x

theorem repr_coord (c : Fin 4 → ℤ) (i : Fin 4) : basis4.repr (coord c) i = c i := by
  rw [coord_eq, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Multiplication in coordinates. -/
def mulC (c d : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![c 0 * d 0 - c 1 * d 3 - c 2 * d 2 - c 3 * d 1 - c 3 * d 3,
    c 0 * d 1 + c 1 * d 0 - c 2 * d 3 - c 3 * d 2,
    c 0 * d 2 + c 1 * d 1 + c 1 * d 3 + c 2 * d 0 + c 2 * d 2 + c 3 * d 1,
    c 0 * d 3 + c 1 * d 2 + c 2 * d 1 + c 2 * d 3 + c 3 * d 0 + c 3 * d 2]

theorem coord_mul (c d : Fin 4 → ℤ) : coord c * coord d = coord (mulC c d) := by
  simp only [coord, mulC, Matrix.cons_val]
  push_cast
  linear_combination ((c 1 : 𝓞 Kz) * d 3 + c 2 * d 2 + c 3 * d 1 + c 3 * d 3 * ζ ^ 2 + c 3 * d 3 +
    ζ * (c 2 * d 3 + c 3 * d 2)) * zeta_rel

theorem coord_one : coord ![1, 0, 0, 0] = 1 := by simp [coord]

theorem coord_intCast (n : ℤ) : coord ![n, 0, 0, 0] = (n : 𝓞 Kz) := by simp [coord]

/-! ### Galois conjugates -/

/-- `σ₅ : ζ ↦ ζ⁵`. -/
def gal5 (c : Fin 4 → ℤ) : Fin 4 → ℤ := ![c 0 + c 2, -c 1, -c 2, c 1 + c 3]

/-- `σ₇ : ζ ↦ ζ⁷`. -/
def gal7 (c : Fin 4 → ℤ) : Fin 4 → ℤ := ![c 0, -c 1, c 2, -c 3]

/-- `σ₁₁ : ζ ↦ ζ¹¹`. -/
def gal11 (c : Fin 4 → ℤ) : Fin 4 → ℤ := ![c 0 + c 2, c 1, -c 2, -c 1 - c 3]

theorem coord_gal5 (c : Fin 4 → ℤ) :
    coord (gal5 c) = c 0 + c 1 * ζ ^ 5 + c 2 * ζ ^ 10 + c 3 * ζ ^ 15 := by
  simp only [coord, gal5, Matrix.cons_val]
  push_cast
  linear_combination (-((c 1 : 𝓞 Kz) * ζ + c 2 * ζ ^ 6 + c 2 * ζ ^ 4 - c 2 + c 3 * ζ ^ 11 +
    c 3 * ζ ^ 9 - c 3 * ζ ^ 5 - c 3 * ζ ^ 3)) * zeta_rel

theorem coord_gal7 (c : Fin 4 → ℤ) :
    coord (gal7 c) = c 0 + c 1 * ζ ^ 7 + c 2 * ζ ^ 14 + c 3 * ζ ^ 21 := by
  simp only [coord, gal7, Matrix.cons_val]
  push_cast
  linear_combination (-(ζ * (ζ ^ 2 + 1) * ((c 1 : 𝓞 Kz) + c 2 * ζ ^ 7 - c 2 * ζ + c 3 * ζ ^ 14 -
    c 3 * ζ ^ 8 + c 3 * ζ ^ 2))) * zeta_rel

theorem coord_gal11 (c : Fin 4 → ℤ) :
    coord (gal11 c) = c 0 + c 1 * ζ ^ 11 + c 2 * ζ ^ 22 + c 3 * ζ ^ 33 := by
  simp only [coord, gal11, Matrix.cons_val]
  push_cast
  linear_combination (-((c 1 : 𝓞 Kz) * ζ ^ 7 + c 1 * ζ ^ 5 - c 1 * ζ + c 2 * ζ ^ 18 +
    c 2 * ζ ^ 16 - c 2 * ζ ^ 12 - c 2 * ζ ^ 10 + c 2 * ζ ^ 6 + c 2 * ζ ^ 4 - c 2 + c 3 * ζ ^ 29 +
    c 3 * ζ ^ 27 - c 3 * ζ ^ 23 - c 3 * ζ ^ 21 + c 3 * ζ ^ 17 + c 3 * ζ ^ 15 - c 3 * ζ ^ 11 -
    c 3 * ζ ^ 9 + c 3 * ζ ^ 5 + c 3 * ζ ^ 3)) * zeta_rel

theorem gal5_gal7 (c : Fin 4 → ℤ) : gal5 (gal7 c) = gal11 c := by
  ext j; fin_cases j <;> simp [gal5, gal7, gal11] <;> ring

theorem gal7_gal5 (c : Fin 4 → ℤ) : gal7 (gal5 c) = gal11 c := by
  ext j; fin_cases j <;> simp [gal5, gal7, gal11] <;> ring

theorem gal5_gal5 (c : Fin 4 → ℤ) : gal5 (gal5 c) = c := by
  ext j; fin_cases j <;> simp [gal5] <;> ring

theorem gal7_gal7 (c : Fin 4 → ℤ) : gal7 (gal7 c) = c := by
  ext j; fin_cases j <;> simp [gal7]

theorem gal11_gal11 (c : Fin 4 → ℤ) : gal11 (gal11 c) = c := by
  ext j; fin_cases j <;> simp [gal11] <;> ring

theorem gal5_gal11 (c : Fin 4 → ℤ) : gal5 (gal11 c) = gal7 c := by
  ext j; fin_cases j <;> simp [gal5, gal7, gal11] <;> ring

theorem gal7_gal11 (c : Fin 4 → ℤ) : gal7 (gal11 c) = gal5 c := by
  ext j; fin_cases j <;> simp [gal5, gal7, gal11] <;> ring

theorem gal11_gal5 (c : Fin 4 → ℤ) : gal11 (gal5 c) = gal7 c := by
  ext j; fin_cases j <;> simp [gal5, gal7, gal11] <;> ring

theorem gal11_gal7 (c : Fin 4 → ℤ) : gal11 (gal7 c) = gal5 c := by
  ext j; fin_cases j <;> simp [gal5, gal7, gal11] <;> ring

/-! ### Relative norms -/

/-- `a + b·i` with `i = ζ³`. -/
noncomputable def embI (v : ℤ × ℤ) : 𝓞 Kz := (v.1 : 𝓞 Kz) + v.2 * ζ ^ 3

/-- `c + d·ρ` with `ρ = ζ⁴`. -/
noncomputable def embRho (v : ℤ × ℤ) : 𝓞 Kz := (v.1 : 𝓞 Kz) + v.2 * ζ ^ 4

/-- **`N_{K/ℚ(i)}`**: `π·σ₅(π) = a + b·i`. -/
theorem coord_mul_gal5 (c : Fin 4 → ℤ) : coord c * coord (gal5 c) = embI (normI c) := by
  rw [coord_mul]
  simp only [coord, mulC, gal5, embI, normI, Matrix.cons_val]
  push_cast
  ring

/-- **`N_{K/ℚ(ρ)}`**: `π·σ₇(π) = c + d·ρ`. -/
theorem coord_mul_gal7 (c : Fin 4 → ℤ) : coord c * coord (gal7 c) = embRho (normRho c) := by
  rw [coord_mul]
  simp only [coord, mulC, gal7, embRho, normRho, Matrix.cons_val]
  push_cast
  linear_combination (-(2 * (c 0 : 𝓞 Kz) * c 2 - c 1 ^ 2 - 2 * c 1 * c 3 + c 2 ^ 2)) * zeta_rel

theorem normI_gal5 (c : Fin 4 → ℤ) : normI (gal5 c) = normI c := by
  simp only [normI, gal5, Matrix.cons_val, Prod.mk.injEq]
  constructor <;> ring

theorem normI_gal7 (c : Fin 4 → ℤ) : normI (gal7 c) = ((normI c).1, -(normI c).2) := by
  simp only [normI, gal7, Matrix.cons_val, Prod.mk.injEq]
  constructor <;> ring

theorem normI_gal11 (c : Fin 4 → ℤ) : normI (gal11 c) = ((normI c).1, -(normI c).2) := by
  rw [← gal5_gal7, normI_gal5, normI_gal7]

/-- `ρ̄ = −1 − ρ`: conjugation in the coordinates `c + dρ`. -/
def conjRho (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - v.2, -v.2)

theorem normRho_gal7 (c : Fin 4 → ℤ) : normRho (gal7 c) = normRho c := by
  simp only [normRho, gal7, Matrix.cons_val, Prod.mk.injEq]
  constructor <;> ring

theorem normRho_gal5 (c : Fin 4 → ℤ) : normRho (gal5 c) = conjRho (normRho c) := by
  simp only [normRho, gal5, conjRho, Matrix.cons_val, Prod.mk.injEq]
  constructor <;> ring

theorem normRho_gal11 (c : Fin 4 → ℤ) : normRho (gal11 c) = conjRho (normRho c) := by
  rw [← gal7_gal5, normRho_gal7, normRho_gal5]

/-! ### The norm -/

/-- `N(π) = a² + b²`, the norm of `N_{K/ℚ(i)}π = a + bi`. -/
def normC (c : Fin 4 → ℤ) : ℤ := (normI c).1 ^ 2 + (normI c).2 ^ 2

theorem normC_nonneg (c : Fin 4 → ℤ) : 0 ≤ normC c := by unfold normC; positivity

theorem normC_gal5 (c : Fin 4 → ℤ) : normC (gal5 c) = normC c := by
  rw [normC, normC, normI_gal5]

theorem normC_gal7 (c : Fin 4 → ℤ) : normC (gal7 c) = normC c := by
  rw [normC, normC, normI_gal7]; ring

theorem normC_gal11 (c : Fin 4 → ℤ) : normC (gal11 c) = normC c := by
  rw [normC, normC, normI_gal11]; ring

theorem normC_mulC (c d : Fin 4 → ℤ) : normC (mulC c d) = normC c * normC d := by
  simp only [normC, normI, mulC, Matrix.cons_val]
  ring

/-- `N(π) = π σ₅(π) σ₇(π) σ₁₁(π)`. -/
theorem coord_prod_gal (c : Fin 4 → ℤ) :
    coord c * coord (gal5 c) * (coord (gal7 c) * coord (gal11 c)) = (normC c : 𝓞 Kz) := by
  rw [coord_mul_gal5, ← gal5_gal7, coord_mul_gal5, normI_gal7, embI, embI, normC]
  push_cast
  linear_combination (-((normI c).2 : 𝓞 Kz) ^ 2) * zeta_six

theorem leftMulMatrix_coord (c : Fin 4 → ℤ) :
    Algebra.leftMulMatrix basis4 (coord c) =
      !![c 0, -c 3, -c 2, -c 1 - c 3; c 1, c 0, -c 3, -c 2; c 2, c 1 + c 3, c 0 + c 2, c 1;
        c 3, c 2, c 1 + c 3, c 0 + c 2] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, basis4_apply]
  have hj : ζ ^ (j : ℕ) = coord (Pi.single j 1) := by
    fin_cases j <;> simp [coord]
  rw [hj, coord_mul, repr_coord]
  fin_cases i <;> fin_cases j <;> simp [mulC] <;> ring

/-- **The norm in coordinates**: `N_{K/ℚ}(π) = a² + b²`. -/
theorem norm_coord (c : Fin 4 → ℤ) : Algebra.norm ℤ (coord c) = normC c := by
  rw [Algebra.norm_eq_matrix_det basis4, leftMulMatrix_coord, Matrix.det_succ_row_zero,
    Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix, normC, normI]
  ring

theorem absNorm_span_coord (c : Fin 4 → ℤ) :
    absNorm (span {coord c}) = (normC c).toNat := by
  rw [absNorm_span_singleton, norm_coord]
  have := normC_nonneg c
  omega

/-! ### Class number one -/

theorem finrank_Kz : Module.finrank ℚ Kz = 4 := by
  rw [IsCyclotomicExtension.finrank (n := 12) Kz (cyclotomic.irreducible_rat (by norm_num)),
    totient_twelve]

theorem nrComplexPlaces_Kz : InfinitePlace.nrComplexPlaces Kz = 2 := by
  rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 12, totient_twelve]

theorem discr_Kz : discr Kz = 144 := by
  rw [IsCyclotomicExtension.Rat.discr 12 Kz, totient_twelve]
  rw [show Nat.primeFactors 12 = {2, 3} by decide +kernel]
  norm_num

/-- **`ℤ[ζ₁₂]` is a principal ideal ring**: Minkowski's bound, `144 < (4π²/3)²`. -/
instance isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 Kz) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [discr_Kz, finrank_Kz, nrComplexPlaces_Kz]
  have hπ := Real.pi_gt_three
  have h9 : 9 < Real.pi ^ 2 := by nlinarith
  norm_num
  rw [show 2 * (Real.pi / 4) ^ 2 * (32 / 3) = 4 / 3 * Real.pi ^ 2 by ring]
  nlinarith

end TauTrack.PsiRankinSelberg.CycloTwelve
