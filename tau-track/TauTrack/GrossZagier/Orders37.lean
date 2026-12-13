module

public import TauTrack.GrossZagier.Embeddings
public import Mathlib.Tactic

/-!
# The two maximal orders of the quaternion algebra `(−2, −37)`, and their `D`-embeddings

`B = (−2, −37)` over `ℚ`, Mathlib's `ℍ[ℚ, −2, 0, −37]`: `i² = −2`, `j² = −37`, `k = ij = −ji`.
It is ramified exactly at 37 and at infinity. Its maximal orders fall into two conjugacy classes
(the type number at 37 is 2), and the three left ideal classes of a maximal order have right
orders `R₁`, `R₂`, `R₃ ≅ R₂`.

* `basisR1 = (1, i, (2 − i + k)/4, (1 − i + j)/2)` and
  `basisR2 = (1, (4 + 3i − 2j − k)/8, (−7i − 2j + k)/8, (2 − 3i − k)/4)`, with `ofCoord b x`
  the element with integer coordinates `x` (`GrossZagier/Embeddings`).
* `R1`, `R2 : Subring B37`: **both lattices are rings** (`ofCoord_mul_R1`, `ofCoord_mul_R2`, by
  their structure constants).
* `two_mul_nrd_R1`: **`2·nrd` on `R₁` is the quadratic form of `gramA`**, and
  `two_mul_nrd_R2`: **on `R₂` it is that of `gramC`** (the S52 lattices). Their determinant
  `37²` says that the reduced discriminant is 37, so both orders are maximal (`[memory]`, Vignéras
  III.5); `gramA` has vectors with `Q = 4` and `gramC` has none, so they are not conjugate.
* `two_mul_re_R1`, `two_mul_re_R2`: the reduced trace in coordinates.
* The reduced norm of `(−2, −37)` is `nrd q = t² + 2x² + 37y² + 74z²` (`Embeddings.nrd`); the
  `D`-embeddings into either order are `embSet basisR1 D`, `embSet basisR2 D`, characterized by
  `root_iff` (`GrossZagier/Embeddings`).

The orders are found by `[script]` (`g0/orders37b.py`: Pizer's order for `p ≡ 5 mod 8` and the right
order of a left ideal of norm 2, matched to the Gram matrices of S52). Optimal embeddings and their
role are Eichler's and Gross's (*Heights and special values of L-series*, 1987, §§ 1–3,
`[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Quaternion

namespace TauTrack.GrossZagier

open TauTrack.LevelThirtySeven

/-- The quaternion algebra `(−2, −37)` over `ℚ`. -/
abbrev B37 := ℍ[ℚ, -2, 0, -37]

/-! ## The order `R₁` -/

/-- The basis `1, i, (2 − i + k)/4, (1 − i + j)/2` of `R₁`. -/
def basisR1 : Fin 4 → B37 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨1 / 2, -1 / 2, 1 / 2, 0⟩]

theorem ofCoord_R1 (x : Fin 4 → ℤ) :
    ofCoord basisR1 x = ⟨x 0 + x 2 / 2 + x 3 / 2, x 1 - x 2 / 4 - x 3 / 2, x 3 / 2, x 2 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR1] <;> ring

/-- The structure constants of `R₁`. -/
def mulR1 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 2 * x 1 * y 1 + x 1 * y 2 - 5 * x 2 * y 2 + 2 * x 3 * y 1 - x 3 * y 2 -
      10 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 1 * y 3 + x 2 * y 1 - 5 * x 2 * y 3 + 5 * x 3 * y 2,
    x 0 * y 2 + 2 * x 1 * y 3 + x 2 * y 0 + x 2 * y 2 - 2 * x 3 * y 1 + x 3 * y 2,
    x 0 * y 3 - x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + x 3 * y 2 + x 3 * y 3]

theorem ofCoord_mul_R1 (x y : Fin 4 → ℤ) :
    ofCoord basisR1 x * ofCoord basisR1 y = ofCoord basisR1 (mulR1 x y) := by
  rw [ofCoord_R1, ofCoord_R1, ofCoord_R1]
  ext <;> simp [mulR1] <;> ring

theorem ofCoord_one_R1 : ofCoord basisR1 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_R1]
  ext <;> simp

/-- **`R₁` is a subring of `(−2, −37)`.** -/
def R1 : Subring B37 where
  carrier := Set.range (ofCoord basisR1)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR1 x y, (ofCoord_mul_R1 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_R1⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `R₁` is the quadratic form of `gramA`.** -/
theorem two_mul_nrd_R1 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR1 x) = qf gramA.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R1]
  simp [nrd, qf, gramA]
  ring

/-- The reduced trace on `R₁`: `tr = 2·re = 2x₀ + x₂ + x₃`, the first row of `gramA`. -/
theorem two_mul_re_R1 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisR1 x).re = ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_R1]
  push_cast
  ring

/-! ## The order `R₂` -/

/-- The basis `1, (4 + 3i − 2j − k)/8, (−7i − 2j + k)/8, (2 − 3i − k)/4` of `R₂`. -/
def basisR2 : Fin 4 → B37 :=
  ![⟨1, 0, 0, 0⟩, ⟨1 / 2, 3 / 8, -1 / 4, -1 / 8⟩, ⟨0, -7 / 8, -1 / 4, 1 / 8⟩,
    ⟨1 / 2, -3 / 4, 0, -1 / 4⟩]

theorem ofCoord_R2 (x : Fin 4 → ℤ) :
    ofCoord basisR2 x = ⟨x 0 + x 1 / 2 + x 3 / 2, 3 * x 1 / 8 - 7 * x 2 / 8 - 3 * x 3 / 4,
      -(x 1 / 4) - x 2 / 4, -(x 1 / 8) + x 2 / 8 - x 3 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR2] <;> ring

/-- The structure constants of `R₂`. -/
def mulR2 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 4 * x 1 * y 1 - x 1 * y 2 - 2 * x 1 * y 3 - 5 * x 2 * y 2 - 2 * x 3 * y 1 +
      2 * x 3 * y 2 - 6 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 1 * y 1 - x 1 * y 2 + x 1 * y 3 + x 2 * y 1 + 3 * x 2 * y 3 -
      3 * x 3 * y 2,
    x 0 * y 2 + x 1 * y 2 - 2 * x 1 * y 3 + x 2 * y 0 + 2 * x 3 * y 1 + x 3 * y 2,
    x 0 * y 3 + 2 * x 1 * y 2 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 + x 3 * y 1 + x 3 * y 2 +
      x 3 * y 3]

theorem ofCoord_mul_R2 (x y : Fin 4 → ℤ) :
    ofCoord basisR2 x * ofCoord basisR2 y = ofCoord basisR2 (mulR2 x y) := by
  rw [ofCoord_R2, ofCoord_R2, ofCoord_R2]
  ext <;> simp [mulR2] <;> ring

theorem ofCoord_one_R2 : ofCoord basisR2 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_R2]
  ext <;> simp

/-- **`R₂` is a subring of `(−2, −37)`.** -/
def R2 : Subring B37 where
  carrier := Set.range (ofCoord basisR2)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR2 x y, (ofCoord_mul_R2 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_R2⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `R₂` is the quadratic form of `gramC`.** -/
theorem two_mul_nrd_R2 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR2 x) = qf gramC.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R2]
  simp [nrd, qf, gramC]
  ring

/-- The reduced trace on `R₂`: `tr = 2x₀ + x₁ + x₃`, the first row of `gramC`. -/
theorem two_mul_re_R2 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisR2 x).re = ((2 * x 0 + x 1 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_R2]
  push_cast
  ring

end TauTrack.GrossZagier
