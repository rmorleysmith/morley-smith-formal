module

public import TauTrack.GrossZagier.Embeddings
public import TauTrack.GrossZagier.Brandt11
public import Mathlib.Tactic

/-!
# The two maximal orders of the quaternion algebra `(−1, −11)`

`B = (−1, −11)` over `ℚ`, Mathlib's `ℍ[ℚ, −1, 0, −11]`: `i² = −1`, `j² = −11`, `k = ij`, with
reduced norm `nrd q = t² + x² + 11y² + 11z²`. It is ramified exactly at 11 and at infinity. A
maximal order has two left ideal classes, with right orders `O₁ ∋ i` and `O₂ ∋ ω`, `ω³ = 1`.

* `basisO1 = (1, i, (1 + j)/2, (i + k)/2)` and
  `basisO2 = (1, (−2 − i + k)/4, (−1 − 2i + j)/2, (3i + 2j + k)/4)`.
* `O1`, `O2 : Subring B11`: **both lattices are rings** (`ofCoord_mul_O1`, `ofCoord_mul_O2`, by
  their structure constants).
* `two_mul_nrd_O1`, `two_mul_nrd_O2`: **`2·nrd` on `Oᵢ` is the quadratic form of `gram1`,
  `gram2`** (`GrossZagier/Brandt11`). Their determinant `11²` says that the reduced discriminant is
  11, so both orders are maximal (`[memory]`, Vignéras III.5); `gram1` has 4 vectors with
  `Q = 2` (the units `±1, ±i`) and `gram2` has 6 (`±1, ±ω, ±ω²`), so they are not conjugate.
* `two_mul_re_O1`, `two_mul_re_O2`: the reduced trace in coordinates, `2x₀ + x₂` and
  `2x₀ − x₁ − x₂`, the first rows of `gram1` and `gram2`.

The `D`-embeddings into `Oᵢ` are `embSet basisO1 D`, `embSet basisO2 D` (`GrossZagier/Embeddings`),
counted in `GrossPoints11`. The orders are found by `[script]` (`g0/orders11.py`: the order
`ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` and the right order of a left ideal of norm 2; `g0/mulgen11.py`
for the structure constants). Maximal orders of `B_{p,∞}` are Ibukiyama's and Pizer's
(`[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Quaternion

namespace TauTrack.GrossZagier

open TauTrack.LevelThirtySeven TauTrack.ManinSymbols

/-- The quaternion algebra `(−1, −11)` over `ℚ`. -/
abbrev B11 := ℍ[ℚ, -1, 0, -11]

/-! ## The order `O₁` -/

/-- The basis `1, i, (1 + j)/2, (i + k)/2` of `O₁`. -/
def basisO1 : Fin 4 → B11 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1 / 2, 0, 1 / 2, 0⟩, ⟨0, 1 / 2, 0, 1 / 2⟩]

theorem ofCoord_O1 (x : Fin 4 → ℤ) :
    ofCoord basisO1 x = ⟨x 0 + x 2 / 2, x 1 + x 3 / 2, x 2 / 2, x 3 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisO1] <;> ring

/-- The structure constants of `O₁`. -/
def mulO1 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - 3 * x 2 * y 2 - x 3 * y 1 - 3 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 1 + 3 * x 2 * y 3 - 3 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 + x 3 * y 2]

theorem ofCoord_mul_O1 (x y : Fin 4 → ℤ) :
    ofCoord basisO1 x * ofCoord basisO1 y = ofCoord basisO1 (mulO1 x y) := by
  rw [ofCoord_O1, ofCoord_O1, ofCoord_O1]
  ext <;> simp [mulO1] <;> ring

theorem ofCoord_one_O1 : ofCoord basisO1 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_O1]
  ext <;> simp

/-- **`O₁` is a subring of `(−1, −11)`.** -/
def O1 : Subring B11 where
  carrier := Set.range (ofCoord basisO1)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulO1 x y, (ofCoord_mul_O1 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_O1⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `O₁` is the quadratic form of `gram1`.** -/
theorem two_mul_nrd_O1 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisO1 x) = qf gram1.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_O1]
  simp [nrd, qf, gram1]
  ring

/-- The reduced trace on `O₁`: `tr = 2·re = 2x₀ + x₂`. -/
theorem two_mul_re_O1 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisO1 x).re = ((2 * x 0 + x 2 : ℤ) : ℚ) := by
  rw [ofCoord_O1]
  push_cast
  ring

/-! ## The order `O₂` -/

/-- The basis `1, (−2 − i + k)/4, (−1 − 2i + j)/2, (3i + 2j + k)/4` of `O₂`. -/
def basisO2 : Fin 4 → B11 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨-1 / 2, -1, 1 / 2, 0⟩, ⟨0, 3 / 4, 1 / 2, 1 / 4⟩]

theorem ofCoord_O2 (x : Fin 4 → ℤ) :
    ofCoord basisO2 x = ⟨x 0 - x 1 / 2 - x 2 / 2, -(x 1 / 4) - x 2 + 3 * x 3 / 4,
      x 2 / 2 + x 3 / 2, x 1 / 4 + x 3 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisO2] <;> ring

/-- The structure constants of `O₂`. -/
def mulO2 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - x 2 * y 1 - 4 * x 2 * y 2 - 4 * x 2 * y 3 - x 3 * y 1 -
      4 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 1 - x 2 * y 1 - 4 * x 2 * y 3 + 4 * x 3 * y 2,
    x 0 * y 2 + x 1 * y 3 + x 2 * y 0 - x 2 * y 1 - x 2 * y 2 - x 3 * y 1,
    x 0 * y 3 - x 1 * y 2 - x 1 * y 3 + x 2 * y 1 + x 3 * y 0 - x 3 * y 2]

theorem ofCoord_mul_O2 (x y : Fin 4 → ℤ) :
    ofCoord basisO2 x * ofCoord basisO2 y = ofCoord basisO2 (mulO2 x y) := by
  rw [ofCoord_O2, ofCoord_O2, ofCoord_O2]
  ext <;> simp [mulO2] <;> ring

theorem ofCoord_one_O2 : ofCoord basisO2 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_O2]
  ext <;> simp

/-- **`O₂` is a subring of `(−1, −11)`.** -/
def O2 : Subring B11 where
  carrier := Set.range (ofCoord basisO2)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulO2 x y, (ofCoord_mul_O2 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_O2⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `O₂` is the quadratic form of `gram2`.** -/
theorem two_mul_nrd_O2 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisO2 x) = qf gram2.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_O2]
  simp [nrd, qf, gram2]
  ring

/-- The reduced trace on `O₂`: `tr = 2x₀ − x₁ − x₂`. -/
theorem two_mul_re_O2 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisO2 x).re = ((2 * x 0 - x 1 - x 2 : ℤ) : ℚ) := by
  rw [ofCoord_O2]
  push_cast
  ring

/-- **`ω = (−2 − i + k)/4 ∈ O₂` is a primitive cube root of unity**: `ω² + ω + 1 = 0` (trace
`−1`, norm `1`). -/
theorem cube_root_of_unity_O2 :
    ofCoord basisO2 ![0, 1, 0, 0] * ofCoord basisO2 ![0, 1, 0, 0] +
      ofCoord basisO2 ![0, 1, 0, 0] + 1 = 0 := by
  rw [ofCoord_O2]
  ext <;> simp <;> norm_num

end TauTrack.GrossZagier
