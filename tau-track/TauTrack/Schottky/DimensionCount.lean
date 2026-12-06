module

public import TauTrack.Siegel.FourierExpansion
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-!
# The count behind "after three": `dim ℍ_g = g(g + 1)/2` against Riemann's `3g − 3`

A point of the Siegel upper half-space `ℍ_g` is a symmetric complex `g × g` matrix (with positive definite
imaginary part, an open condition). So `ℍ_g` is an open subset of the space of symmetric matrices, whose
dimension is the number of entries on and above the diagonal:

* `symMatrices n K`: the symmetric matrices, a subspace of `Matrix n n K`.
* `symMatricesEquiv`: **a symmetric matrix is a function on unordered pairs `{i, j}`** (`Sym2 n`).
* `finrank_symMatrices`: its dimension is `(card n + 1).choose 2`; `finrank_symMatrices_fin`: `g(g + 1)/2`
  for `n = Fin g` (`siegelDim g`).
* `siegel_mem_symMatrices`: every `Z ∈ ℍ_g` lies in it, and `ℍ_g` is not empty (`i·1`).

Riemann counted `3g − 3` moduli for curves of genus `g ≥ 2` (`curveModuli`, a definition with its source in the
docstring). The Jacobian of a curve is a point of `ℍ_g` up to `Sp(2g, ℤ)`, so the Jacobians can fill `ℍ_g` only if
`3g − 3 ≥ g(g + 1)/2`:

* `two_mul_schottkyDefect`: **`2·(g(g + 1)/2 − (3g − 3)) = (g − 2)(g − 3)`** for `g ≥ 1`;
* `schottkyDefect_eq_zero_iff`: the defect is `0` exactly for `g = 2, 3` (among `g ≥ 2`);
* `schottkyDefect_pos`: it is positive from `g = 4` on; `schottkyDefect_four`: `1` (a hypersurface: the Schottky
  form), `schottkyDefect_five`: `3`.

Batch S44 (`docs/batches/S44-progress.md`).
-/

@[expose] public section

namespace TauTrack.Schottky

open Matrix

section Symmetric

variable (n : Type*) (K : Type*) [Field K]

/-- The symmetric `n × n` matrices over `K`. -/
def symMatrices : Submodule K (Matrix n n K) where
  carrier := {A | A.IsSymm}
  add_mem' ha hb := ha.add hb
  zero_mem' := isSymm_zero
  smul_mem' c _ hA := hA.smul c

theorem mem_symMatrices {A : Matrix n n K} : A ∈ symMatrices n K ↔ A.IsSymm := Iff.rfl

/-- **A symmetric matrix is a function on unordered pairs** `{i, j}`: its entry `A i j = A j i`. -/
def symMatricesEquiv : symMatrices n K ≃ₗ[K] (Sym2 n → K) where
  toFun A := Sym2.lift ⟨fun i j => A.1 i j, fun i j => (A.2.apply i j).symm⟩
  map_add' A B := by
    funext s
    induction s using Sym2.ind with
    | h i j => simp [Sym2.lift_mk]
  map_smul' c A := by
    funext s
    induction s using Sym2.ind with
    | h i j => simp [Sym2.lift_mk]
  invFun f := ⟨Matrix.of fun i j => f s(i, j), IsSymm.ext fun i j => by simp [Sym2.eq_swap]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp [Sym2.lift_mk]
  right_inv f := by
    funext s
    induction s using Sym2.ind with
    | h i j => simp [Sym2.lift_mk]

/-- **The dimension of the symmetric matrices** is the number of unordered pairs, `(card n + 1).choose 2`. -/
theorem finrank_symMatrices [Fintype n] :
    Module.finrank K (symMatrices n K) = (Fintype.card n + 1).choose 2 := by
  rw [(symMatricesEquiv n K).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card]

end Symmetric

/-- `dim ℍ_g = g(g + 1)/2`. -/
def siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2

theorem finrank_symMatrices_fin (g : ℕ) :
    Module.finrank ℂ (symMatrices (Fin g) ℂ) = siegelDim g := by
  rw [finrank_symMatrices, Fintype.card_fin, Nat.choose_two_right, siegelDim, Nat.add_sub_cancel,
    mul_comm]

/-- **Every point of `ℍ_g` is a symmetric matrix**; `ℍ_g` is an open subset of `symMatrices (Fin g) ℂ` (the
openness of the positivity condition is not formalised here). -/
theorem siegel_mem_symMatrices {g : ℕ} (Z : TauTrack.Siegel.SiegelUpperHalfSpace (Fin g)) :
    Z.1 ∈ symMatrices (Fin g) ℂ :=
  Z.2.1

/-- `ℍ_g` is not empty: it contains `i·1`. -/
theorem siegel_nonempty (g : ℕ) : Nonempty (TauTrack.Siegel.SiegelUpperHalfSpace (Fin g)) :=
  ⟨⟨(Complex.I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ), TauTrack.Siegel.isSiegel_basePoint⟩⟩

/-- **Riemann's count**: a curve of genus `g ≥ 2` has `3g − 3` moduli (Riemann 1857; e.g. Harris–Morrison,
*Moduli of Curves*, Ch. 1). For `g = 1` the count is `1` (the modulus `τ`), not `3·1 − 3 = 0`. -/
def curveModuli (g : ℕ) : ℕ := 3 * g - 3

/-- The defect `dim ℍ_g − dim M_g`, as an integer. -/
def schottkyDefect (g : ℕ) : ℤ := (siegelDim g : ℤ) - (curveModuli g : ℤ)

theorem two_mul_siegelDim (g : ℕ) : 2 * siegelDim g = g * (g + 1) := by
  rw [siegelDim]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self g).two_dvd

/-- **`2·(g(g + 1)/2 − (3g − 3)) = (g − 2)(g − 3)`** for `g ≥ 1`. -/
theorem two_mul_schottkyDefect {g : ℕ} (hg : 1 ≤ g) :
    2 * schottkyDefect g = ((g : ℤ) - 2) * ((g : ℤ) - 3) := by
  have h := two_mul_siegelDim g
  have h' : (2 * siegelDim g : ℤ) = (g : ℤ) * (g + 1) := by exact_mod_cast h
  have h3 : ((curveModuli g : ℕ) : ℤ) = 3 * (g : ℤ) - 3 := by
    rw [curveModuli, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [schottkyDefect, mul_sub, h', h3]
  ring

/-- **The Jacobians fill `ℍ_g` dimensionally exactly for `g = 2, 3`** (among `g ≥ 2`). -/
theorem schottkyDefect_eq_zero_iff {g : ℕ} (hg : 2 ≤ g) :
    schottkyDefect g = 0 ↔ g = 2 ∨ g = 3 := by
  have h := two_mul_schottkyDefect (g := g) (by omega)
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with h2 | h3
    · left; omega
    · right; omega
  · rintro (rfl | rfl) <;> decide

/-- **From `g = 4` on, the Jacobians are a proper subvariety**: the defect is positive. -/
theorem schottkyDefect_pos {g : ℕ} (hg : 4 ≤ g) : 0 < schottkyDefect g := by
  have h := two_mul_schottkyDefect (g := g) (by omega)
  have hpos : 0 < ((g : ℤ) - 2) * ((g : ℤ) - 3) := by
    apply mul_pos <;> omega
  omega

/-- At `g = 4` the defect is `1`: the Jacobians form a hypersurface (cut out by the Schottky form). -/
theorem schottkyDefect_four : schottkyDefect 4 = 1 := by decide

/-- At `g = 5` the defect is `3`. -/
theorem schottkyDefect_five : schottkyDefect 5 = 3 := by decide

/-- The table for `g = 1, …, 5`: `dim ℍ_g = 1, 3, 6, 10, 15`, `3g − 3 = 0, 3, 6, 9, 12`. -/
theorem siegelDim_table :
    (siegelDim 1, siegelDim 2, siegelDim 3, siegelDim 4, siegelDim 5) = (1, 3, 6, 10, 15) ∧
      (curveModuli 1, curveModuli 2, curveModuli 3, curveModuli 4, curveModuli 5) = (0, 3, 6, 9, 12) := by
  decide

end TauTrack.Schottky
