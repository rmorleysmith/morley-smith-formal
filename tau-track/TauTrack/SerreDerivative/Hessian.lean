module

public import TauTrack.SerreDerivative.Sl2
import Mathlib.Tactic

/-!
# The second derivative and the modular Hessian

`D = (2πi)⁻¹ d/dz`, and `L` is the Lie derivative along Ramanujan's vector field on
`ℂ[X₀, X₁, X₂]` (`X₀, X₁, X₂` standing for `E₂, E₄, E₆`), so that `D(P(E₂, E₄, E₆)) =
(L P)(E₂, E₄, E₆)`.

For a form `f` of weight `k` the **modular Hessian** is

  `H_k(f) = k · f · D²f − (k + 1) · (Df)²`.

It is the second Rankin–Cohen bracket of `f` with itself, up to a constant factor.

## Polynomial statements

* `lowering_hessianPoly`: if `δ P = 0` and `W P = k P` (`P` is a polynomial in `E₄, E₆` alone,
  of weight `k`), then `δ (H_k P) = 0`: **the Hessian of a modular form does not involve `E₂`**,
  although `D P` and `D² P` do. The proof uses only the `sl₂` relations of `Sl2.lean`:
  `δ L P = −k P`, `δ L² P = −(2k + 2) L P`, and the two contributions cancel.
* `weight_hessianPoly`: `W (H_k P) = (2k + 4) H_k P`.

## The Eisenstein series

* `D_D_E₄`, `D_D_E₆`: the second derivatives
  `D²E₄ = (5/36)(E₂²E₄ − 2E₂E₆ + E₄²)`, `D²E₆ = (7/24)(E₂²E₆ − 2E₂E₄² + E₄E₆)`.
* `hessian_E₄`: **`4 E₄ D²E₄ − 5 (DE₄)² = 960 Δ`**.
* `hessian_E₆`: **`6 E₆ D²E₆ − 7 (DE₆)² = −3024 E₄ Δ`**.

## Consequences (`Δ` has no zeros)

* `D_E₄_ne_zero_of_E₄_eq_zero`, `D_E₆_ne_zero_of_E₆_eq_zero`: **the zeros of `E₄` and of `E₆`
  are simple**.
* `D_D_E₄_ne_zero_of_D_E₄_eq_zero`: **every critical point of `E₄` is non-degenerate**: where
  `DE₄ = 0`, both `E₄ ≠ 0` and `D²E₄ ≠ 0`.
* `E₄_ne_zero_of_E₆_eq_zero`: `E₄` and `E₆` have no common zero.

The identity `H(E₄) = 960 Δ` is classical: it is `[E₄, E₄]₂ = 4800 Δ` for the second Rankin–Cohen
bracket (Zagier 1994, as quoted in arXiv:1912.12809; reference found by search and not read in
full, see `docs/PROOF-OUTLINES.md`, S23(a)). From Mathlib: Ramanujan's formulas (through `D_aeval`
of `Basic.lean`), `discriminant_eq_E₄_cube_sub_E₆_sq` and `discriminant_ne_zero`.

Batch S23(a) (`docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open UpperHalfPlane ModularForm EisensteinSeries Derivative MvPolynomial
open scoped Manifold

namespace TauTrack

set_option linter.unusedSimpArgs false

/-- The modular Hessian `k · P · L²P − (k + 1) · (L P)²` of a polynomial of weight `k`. -/
noncomputable def hessianPoly (k : ℂ) (P : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  C k * (P * ramanujanDerivation (ramanujanDerivation P)) -
    C (k + 1) * ramanujanDerivation P ^ 2

/-- `δ L = L δ − W`. -/
theorem lowering_ramanujan (P : MvPolynomial (Fin 3) ℂ) :
    loweringDerivation (ramanujanDerivation P) =
      ramanujanDerivation (loweringDerivation P) - weightDerivation P := by
  have h := DFunLike.congr_fun lie_ramanujan_lowering P
  rw [Derivation.commutator_apply] at h
  rw [← h]
  ring

/-- `W L = L W + 2 L`. -/
theorem weight_ramanujan (P : MvPolynomial (Fin 3) ℂ) :
    weightDerivation (ramanujanDerivation P) =
      ramanujanDerivation (weightDerivation P) + 2 * ramanujanDerivation P := by
  have h := DFunLike.congr_fun lie_weight_ramanujan P
  rw [Derivation.commutator_apply, smul_apply, nsmul_eq_mul] at h
  push_cast at h
  linear_combination h

variable {k : ℂ} {P : MvPolynomial (Fin 3) ℂ}

theorem ramanujan_C_mul (a : ℂ) (Q : MvPolynomial (Fin 3) ℂ) :
    ramanujanDerivation (C a * Q) = C a * ramanujanDerivation Q := by
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]

/-- `L` raises the weight by `2`. -/
theorem weight_ramanujan_of_weight (hW : weightDerivation P = C k * P) :
    weightDerivation (ramanujanDerivation P) = C (k + 2) * ramanujanDerivation P := by
  rw [weight_ramanujan, hW, ramanujan_C_mul, C_add]
  have : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  rw [this]
  ring

/-- `δ L P = −k P` for `P` of weight `k` without `E₂`. -/
theorem lowering_ramanujan_of_weight (hδ : loweringDerivation P = 0)
    (hW : weightDerivation P = C k * P) :
    loweringDerivation (ramanujanDerivation P) = -(C k * P) := by
  rw [lowering_ramanujan, hδ, map_zero, hW, zero_sub]

/-- `δ L² P = −(2k + 2) L P`. -/
theorem lowering_ramanujan_ramanujan_of_weight (hδ : loweringDerivation P = 0)
    (hW : weightDerivation P = C k * P) :
    loweringDerivation (ramanujanDerivation (ramanujanDerivation P)) =
      -(C (2 * k + 2) * ramanujanDerivation P) := by
  rw [lowering_ramanujan, lowering_ramanujan_of_weight hδ hW, map_neg, ramanujan_C_mul,
    weight_ramanujan_of_weight hW]
  have h2 : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  simp only [C_add, C_mul, h2]
  ring

/-- **The Hessian of a modular form does not involve `E₂`.** -/
theorem lowering_hessianPoly (hδ : loweringDerivation P = 0)
    (hW : weightDerivation P = C k * P) : loweringDerivation (hessianPoly k P) = 0 := by
  have h2 : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  have h1' : (C (1 : ℂ) : MvPolynomial (Fin 3) ℂ) = 1 := C_1
  simp only [hessianPoly, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivation_C,
    hδ, lowering_ramanujan_of_weight hδ hW, lowering_ramanujan_ramanujan_of_weight hδ hW]
  simp only [smul_eq_mul, nsmul_eq_mul, C_add, C_mul, h2, h1']
  push_cast
  ring

/-- **The Hessian of a form of weight `k` has weight `2k + 4`.** -/
theorem weight_hessianPoly (hW : weightDerivation P = C k * P) :
    weightDerivation (hessianPoly k P) = C (2 * k + 4) * hessianPoly k P := by
  have h2 : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  have h4 : (C (4 : ℂ) : MvPolynomial (Fin 3) ℂ) = 4 := map_ofNat C 4
  have h1' : (C (1 : ℂ) : MvPolynomial (Fin 3) ℂ) = 1 := C_1
  have hL := weight_ramanujan_of_weight hW
  have hLL : weightDerivation (ramanujanDerivation (ramanujanDerivation P)) =
      C (k + 2 + 2) * ramanujanDerivation (ramanujanDerivation P) :=
    weight_ramanujan_of_weight hL
  simp only [hessianPoly, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivation_C,
    hW, hL, hLL]
  simp only [smul_eq_mul, nsmul_eq_mul, C_add, C_mul, h2, h4, h1']
  push_cast
  ring

/-! ## The Eisenstein series -/

theorem E₄_eq_aeval : (⇑E₄ : ℍ → ℂ) = aeval eisensteinTriple (X 1 : MvPolynomial (Fin 3) ℂ) := by
  rw [aeval_X]
  rfl

theorem E₆_eq_aeval : (⇑E₆ : ℍ → ℂ) = aeval eisensteinTriple (X 2 : MvPolynomial (Fin 3) ℂ) := by
  rw [aeval_X]
  rfl

theorem D_E₄_apply (z : ℍ) : D (⇑E₄ : ℍ → ℂ) z = 3⁻¹ * (E2 z * E₄ z - E₆ z) := by
  rw [normalizedDerivOfComplex_E₄]
  simp

theorem D_E₆_apply (z : ℍ) : D (⇑E₆ : ℍ → ℂ) z = 2⁻¹ * (E2 z * E₆ z - E₄ z ^ 2) := by
  rw [normalizedDerivOfComplex_E₆]
  simp

/-- **The second derivative of `E₄`**: `D²E₄ = (5/36)(E₂²E₄ − 2E₂E₆ + E₄²)`. -/
theorem D_D_E₄ (z : ℍ) :
    D (D (⇑E₄ : ℍ → ℂ)) z = 5 / 36 * (E2 z ^ 2 * E₄ z - 2 * E2 z * E₆ z + E₄ z ^ 2) := by
  rw [E₄_eq_aeval, D_aeval, D_aeval]
  simp [ramanujanDerivation, ramanujanField, mkDerivation_X, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_C, eisensteinTriple, Pi.algebraMap_apply]
  ring

/-- **The second derivative of `E₆`**: `D²E₆ = (7/24)(E₂²E₆ − 2E₂E₄² + E₄E₆)`. -/
theorem D_D_E₆ (z : ℍ) :
    D (D (⇑E₆ : ℍ → ℂ)) z = 7 / 24 * (E2 z ^ 2 * E₆ z - 2 * E2 z * E₄ z ^ 2 + E₄ z * E₆ z) := by
  rw [E₆_eq_aeval, D_aeval, D_aeval]
  simp [ramanujanDerivation, ramanujanField, mkDerivation_X, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_C, eisensteinTriple, Pi.algebraMap_apply]
  ring

/-- **The Hessian of `E₄` is `960 Δ`.** -/
theorem hessian_E₄ (z : ℍ) :
    4 * E₄ z * D (D (⇑E₄ : ℍ → ℂ)) z - 5 * D (⇑E₄ : ℍ → ℂ) z ^ 2 = 960 * discriminant z := by
  rw [D_D_E₄, D_E₄_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-- **The Hessian of `E₆` is `−3024 E₄ Δ`.** -/
theorem hessian_E₆ (z : ℍ) :
    6 * E₆ z * D (D (⇑E₆ : ℍ → ℂ)) z - 7 * D (⇑E₆ : ℍ → ℂ) z ^ 2 =
      -3024 * (E₄ z * discriminant z) := by
  rw [D_D_E₆, D_E₆_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-! ## Consequences -/

/-- **The zeros of `E₄` are simple.** -/
theorem D_E₄_ne_zero_of_E₄_eq_zero {z : ℍ} (h : E₄ z = 0) : D (⇑E₄ : ℍ → ℂ) z ≠ 0 := by
  intro h'
  have := hessian_E₄ z
  rw [h, h'] at this
  exact discriminant_ne_zero z (by simpa using this.symm)

/-- **Every critical point of `E₄` is non-degenerate**, and `E₄` does not vanish there. -/
theorem D_D_E₄_ne_zero_of_D_E₄_eq_zero {z : ℍ} (h : D (⇑E₄ : ℍ → ℂ) z = 0) :
    E₄ z ≠ 0 ∧ D (D (⇑E₄ : ℍ → ℂ)) z ≠ 0 := by
  have key := hessian_E₄ z
  rw [h] at key
  have hne : 4 * E₄ z * D (D (⇑E₄ : ℍ → ℂ)) z ≠ 0 := by
    intro h0
    rw [h0] at key
    exact discriminant_ne_zero z (by simpa using key.symm)
  exact ⟨fun h0 => hne (by rw [h0]; ring), fun h0 => hne (by rw [h0]; ring)⟩

/-- `E₄` and `E₆` have no common zero. -/
theorem E₄_ne_zero_of_E₆_eq_zero {z : ℍ} (h : E₆ z = 0) : E₄ z ≠ 0 := by
  intro h4
  have := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [h, h4] at this
  exact discriminant_ne_zero z (by simpa using this)

/-- **The zeros of `E₆` are simple.** -/
theorem D_E₆_ne_zero_of_E₆_eq_zero {z : ℍ} (h : E₆ z = 0) : D (⇑E₆ : ℍ → ℂ) z ≠ 0 := by
  intro h'
  have key := hessian_E₆ z
  rw [h, h'] at key
  have h0 : E₄ z * discriminant z = 0 := by
    have : -3024 * (E₄ z * discriminant z) = 0 := by rw [← key]; ring
    simpa using this
  rcases mul_eq_zero.mp h0 with h4 | hΔ
  · exact E₄_ne_zero_of_E₆_eq_zero h h4
  · exact discriminant_ne_zero z hΔ

end TauTrack
