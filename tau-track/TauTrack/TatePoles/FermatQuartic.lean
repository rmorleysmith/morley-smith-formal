module

public import TauTrack.TatePoles.PoleCount
public import TauTrack.TatePoles.TensorEuler
public import TauTrack.HeckeCharacters.GaussianPsi
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic

/-!
# The Fermat quartic: the pole of `L(NS ⊗ NS, s)`

For `X : x⁴ + y⁴ + z⁴ + w⁴ = 0`, `Gal(ℚ(ζ₈)/ℚ) ≅ (ℤ/8)ˣ` acts on `NS(X) ⊗ ℚ` (rank 20, spanned by
the 48 lines) through the characters `1, χ₋₄, χ₈, χ₋₈` with multiplicities `5, 3, 6, 6`
(`scripts/numerics/fermat_quartic_ns.py`, stage 1). Frobenius at `p ∤ 2` acts on `NS` by
`p · χ(p)`, so `L(NS, s) = ∏_i L(s − 1, χ_i)` and `L(NS ⊗ NS, s) = ∏_{i,j} L(s − 2, χ_i χ_j)`.

* `chi8`, `chiM8`, `chiM4 = chi8 · chiM8`: the characters `χ₈`, `χ₋₈`, `χ₋₄` mod `8` (from
  Mathlib's `ZMod.χ₈`, `ZMod.χ₈'`).
* `nsChars_mul_eq_one_iff`: the four characters are distinct and quadratic, so
  `χ_a χ_b = 1 ↔ a = b`.
* `card_nsPairs`: **`#{(i, j) : χ_i χ_j = 1} = 5² + 3² + 6² + 6² = 106`**.
* `hasPoleOfOrder_prod_nsChar`: **`∏_{i,j} L(s, χ_i χ_j)` has a pole of order 106 at `s = 1`**, and
  `hasPoleOfOrder_prod_nsChar_shift`: `L(NS ⊗ NS, s)` has a pole of order 106 at `s = 3`. The Lean
  statements are about the product of Dirichlet `L`-functions with the multiplicities `5, 3, 6, 6`; that
  these are the multiplicities in `NS(X) ⊗ ℚ` is from `scripts/numerics/fermat_quartic_ns.py`.

**`T ⊗ T`** (stage 4b). `T` is the transcendental part of `H²(X)`: Frobenius at odd `p` has trace
`a_p(η(4z)⁶) = ψ(π) + ψ(π̄)` (split `p = ππ̄`) or `0` (inert `p`), and determinant `χ₋₄(p) p²`.

* `tensorCharPoly_of_gaussSign_ne_zero`: **at a split prime, `det(1 − X Frob | T ⊗ T) = (1 − ψ(π)²X)(1 − ψ(π̄)²X) ·
  (1 − p²X)²`**;
* `tensorCharPoly_of_odd`: **at an inert prime, `= (1 − ψ((p))² X²) · (1 − p²X)(1 + p²X)`**.

These are the Euler factors of `L(ψ², s) ζ(s − 2) L(χ₋₄, s − 2)`
(`scripts/numerics/fermat_tensor_euler.py` checks both sides independently for all odd `p < 2000`).
Only `ζ(s − 2)` has a pole at `s = 3`: one algebraic class in `T ⊗ T`, the `T`-part of the diagonal.

The 106 classes are the products `D ⊗ D′` of Galois-averaged line classes in the same isotypic
component. Over `ℚ` the full pole of `L(H⁴(X × X), s)` at `s = 3` adds `2` (the point classes
`pt × X`, `X × pt`) and `1` from `T ⊗ T` (stage 4b), for `109`.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open Filter Topology

namespace TauTrack.TatePoles.FermatQuartic

open TauTrack.HeckeCharacters

/-- `χ₈`, the character of `ℚ(√2)`, as a Dirichlet character mod 8. -/
noncomputable def chi8 : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

/-- `χ₋₈`, the character of `ℚ(√−2)`, mod 8. -/
noncomputable def chiM8 : DirichletCharacter ℂ 8 := ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

/-- `χ₋₄ = χ₈ χ₋₈`, the character of `ℚ(i)`, at level 8. -/
noncomputable def chiM4 : DirichletCharacter ℂ 8 := chi8 * chiM8

theorem chi8_apply (a : ZMod 8) : chi8 a = (ZMod.χ₈ a : ℂ) := rfl

theorem chiM8_apply (a : ZMod 8) : chiM8 a = (ZMod.χ₈' a : ℂ) := rfl

theorem chi8_three : chi8 3 = -1 := by
  rw [chi8_apply, show ZMod.χ₈ 3 = -1 by decide]
  simp

theorem chi8_five : chi8 5 = -1 := by
  rw [chi8_apply, show ZMod.χ₈ 5 = -1 by decide]
  simp

theorem chiM8_three : chiM8 3 = 1 := by
  rw [chiM8_apply, show ZMod.χ₈' 3 = 1 by decide]
  simp

theorem chiM8_five : chiM8 5 = -1 := by
  rw [chiM8_apply, show ZMod.χ₈' 5 = -1 by decide]
  simp

theorem one_three : (1 : DirichletCharacter ℂ 8) 3 = 1 :=
  MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩)

theorem one_five : (1 : DirichletCharacter ℂ 8) 5 = 1 :=
  MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩)

/-- The characters of `(ℤ/8)ˣ`: `1, χ₋₄, χ₈, χ₋₈`. -/
noncomputable def nsChars : Fin 4 → DirichletCharacter ℂ 8 := ![1, chiM4, chi8, chiM8]

theorem chi8_sq : chi8 ^ 2 = 1 := (ZMod.isQuadratic_χ₈.comp _).sq_eq_one

theorem chiM8_sq : chiM8 ^ 2 = 1 := (ZMod.isQuadratic_χ₈'.comp _).sq_eq_one

theorem nsChars_sq (a : Fin 4) : nsChars a ^ 2 = 1 := by
  fin_cases a
  · simp [nsChars]
  · simp only [nsChars, chiM4, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_pow, chi8_sq, chiM8_sq, one_mul]
  · exact chi8_sq
  · exact chiM8_sq

set_option linter.unusedTactic false in
/-- The values at `3` and `5` separate the four characters. -/
theorem nsChars_injective : Function.Injective nsChars := by
  intro a b h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 8 ↦ χ 3) h
  have h5 := congrArg (fun χ : DirichletCharacter ℂ 8 ↦ χ 5) h
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | (norm_num [nsChars, chiM4, MulChar.mul_apply, chi8_three, chi8_five, chiM8_three,
        chiM8_five, one_three, one_five] at h3; done)
    | (norm_num [nsChars, chiM4, MulChar.mul_apply, chi8_three, chi8_five, chiM8_three,
        chiM8_five, one_three, one_five] at h5; done)

/-- **`χ_a χ_b = 1 ↔ a = b`**: the four characters are quadratic and distinct. -/
theorem nsChars_mul_eq_one_iff (a b : Fin 4) : nsChars a * nsChars b = 1 ↔ a = b := by
  have hsq : nsChars a * nsChars a = 1 := by rw [← sq, nsChars_sq]
  constructor
  · intro h
    apply nsChars_injective
    rw [← inv_eq_of_mul_eq_one_right hsq, inv_eq_of_mul_eq_one_right h]
  · rintro rfl
    exact hsq

/-- The isotypic class of the `i`-th basis vector of `NS`: multiplicities `5, 3, 6, 6`. -/
def nsClass (i : Fin 20) : Fin 4 :=
  if i.val < 5 then 0 else if i.val < 8 then 1 else if i.val < 14 then 2 else 3

/-- The character of Frobenius (divided by `p`) on the `i`-th vector of a Galois-adapted basis of
`NS(X) ⊗ ℚ`. -/
noncomputable def nsChar (i : Fin 20) : DirichletCharacter ℂ 8 := nsChars (nsClass i)

theorem card_nsClass_pairs :
    ((Finset.univ : Finset (Fin 20 × Fin 20)).filter fun p ↦ nsClass p.1 = nsClass p.2).card =
      106 := by
  decide

open scoped Classical in
/-- **`#{(i, j) : χ_i χ_j = 1} = 5² + 3² + 6² + 6² = 106`.** -/
theorem card_nsPairs :
    ((Finset.univ : Finset (Fin 20 × Fin 20)).filter fun p ↦ nsChar p.1 * nsChar p.2 = 1).card =
      106 := by
  rw [← card_nsClass_pairs]
  congr 1
  exact Finset.filter_congr fun p _ ↦ nsChars_mul_eq_one_iff _ _

/-- **`∏_{i,j} L(s, χ_i χ_j)` has a pole of order `106` at `s = 1`.** -/
theorem hasPoleOfOrder_prod_nsChar :
    HasPoleOfOrder (fun s ↦ ∏ p : Fin 20 × Fin 20, (nsChar p.1 * nsChar p.2).LFunction s) 1
      106 := by
  have h := hasPoleOfOrder_prod_LFunction (Finset.univ : Finset (Fin 20 × Fin 20))
    (fun p ↦ nsChar p.1 * nsChar p.2)
  convert h using 1
  exact card_nsPairs.symm

/-- **`L(NS ⊗ NS, s) = ∏_{i,j} L(s − 2, χ_i χ_j)` has a pole of order `106` at `s = 3`.** -/
theorem hasPoleOfOrder_prod_nsChar_shift :
    HasPoleOfOrder (fun s ↦ ∏ p : Fin 20 × Fin 20, (nsChar p.1 * nsChar p.2).LFunction (s - 2))
      3 106 := by
  have h := hasPoleOfOrder_prod_nsChar.comp_sub 2
  norm_num at h
  exact h

/-! ## `T ⊗ T` -/

open Polynomial

/-- **`T ⊗ T` at a split prime** `p = N(π)`, `π` prime to `2`: trace `ψ(π) + ψ(π̄)`, determinant
`p²`, and `det(1 − X Frob | T ⊗ T) = (1 − ψ(π)²X)(1 − ψ(π̄)²X) · (1 − p²X)(1 − χ₋₄(p) p²X)` with
`χ₋₄(p) = 1`: the Euler factor of `L(ψ², s) ζ(s − 2) L(χ₋₄, s − 2)`. -/
theorem tensorCharPoly_of_gaussSign_ne_zero {π : GaussianInt} (h : gaussSign π ≠ 0) :
    tensorCharPoly (psiGauss π + psiGauss (star π)) (((π.norm : ℤ) : ℂ) ^ 2) =
      ((1 - C (psiGauss π ^ 2) * X) * (1 - C (psiGauss (star π) ^ 2) * X)) *
        ((1 - C (((π.norm : ℤ) : ℂ) ^ 2) * X) * (1 - C (((π.norm : ℤ) : ℂ) ^ 2) * X)) := by
  rw [← psiGauss_mul_star h, tensorCharPoly_eq_prod]
  ring

/-- **`T ⊗ T` at an inert prime** `p`: trace `0`, determinant `χ₋₄(p) p² = −p²`, and
`det(1 − X Frob | T ⊗ T) = (1 − ψ((p))² X²) · (1 − p²X)(1 + p²X)`, where `(p)` has norm `p²` and
`ψ((p)) = p²`: the Euler factor of `L(ψ², s) ζ(s − 2) L(χ₋₄, s − 2)`. -/
theorem tensorCharPoly_of_odd {p : ℤ} (hp : Odd p) :
    tensorCharPoly (0 : ℂ) (-(p : ℂ) ^ 2) =
      (1 - C (psiGauss (p : GaussianInt) ^ 2) * X ^ 2) *
        ((1 - C ((p : ℂ) ^ 2) * X) * (1 + C ((p : ℂ) ^ 2) * X)) := by
  rw [psiGauss_intCast_of_odd hp]
  unfold tensorCharPoly
  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  ring

end TauTrack.TatePoles.FermatQuartic
