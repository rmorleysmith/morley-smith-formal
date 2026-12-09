module

public import TauTrack.ExteriorBridge.MaskWedge

/-!
# The relation among the three pairings on `E⁴`: the first Bianchi identity

On `E⁴`, `H¹ = ℚ⁸` with basis `x₀, y₀, …, x₃, y₃` in positions `0, …, 7`. For `j < k` the class
`ω_{jk} = x_j ∧ y_k + x_k ∧ y_j` is the class of the reduced diagonal of the factors `j` and `k`
(S51). Four factors can be split into two pairs in three ways, giving three products of degree 4.

* `basis_mul_basis_of`: the product of two basis vectors, with the data supplied.
* `bianchi_algebra`: **`ω₀₁ω₂₃ + ω₀₂ω₁₃ + ω₀₃ω₁₂ = 0`** in the exterior algebra of `ℚ⁸`.
* `omega`, `bianchi`: the same in `⋀⁴ ℚ⁸`, for TauCeti's `exteriorPower.wedge`.

Step 4's count `20 = n²(n² − 1)/12` is the number of components of a
Riemann tensor in four dimensions, and this relation has the form of its first Bianchi identity
(the unpublished notes on physical parallels, A23). S52 queue row 10 (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open TauCeti

namespace TauTrack.ExteriorBridge

local notation "𝐄" => Module.Basis.ExteriorAlgebra (Pi.basisFun ℚ (Fin 8))

/-- The product of two basis vectors of the exterior algebra of `ℚ⁸`, with disjointness, the
union and the number of inversions supplied. -/
theorem basis_mul_basis_of {S T U : Finset (Fin 8)} {n : ℕ} (hd : Disjoint S T) (hU : S ∪ T = U)
    (hn : inversions S T = n) : 𝐄 S * 𝐄 T = (-1 : ℚ) ^ n • 𝐄 U := by
  rw [basis_mul_basis, if_pos hd, hU, hn]

/-- **The first Bianchi identity for the three pairings**, in the exterior algebra:
`ω₀₁ω₂₃ + ω₀₂ω₁₃ + ω₀₃ω₁₂ = 0`, with `ω_{jk} = x_j ∧ y_k + x_k ∧ y_j = e_{2j,2k+1} − e_{2j+1,2k}`. -/
theorem bianchi_algebra :
    (𝐄 {0, 3} - 𝐄 {1, 2}) * (𝐄 {4, 7} - 𝐄 {5, 6}) +
      (𝐄 {0, 5} - 𝐄 {1, 4}) * (𝐄 {2, 7} - 𝐄 {3, 6}) +
      (𝐄 {0, 7} - 𝐄 {1, 6}) * (𝐄 {2, 5} - 𝐄 {3, 4}) = 0 := by
  simp only [sub_mul, mul_sub]
  rw [basis_mul_basis_of (S := {0, 3}) (T := {4, 7}) (U := {0, 3, 4, 7}) (n := 0)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {0, 3}) (T := {5, 6}) (U := {0, 3, 5, 6}) (n := 0)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {1, 2}) (T := {4, 7}) (U := {1, 2, 4, 7}) (n := 0)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {1, 2}) (T := {5, 6}) (U := {1, 2, 5, 6}) (n := 0)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {0, 5}) (T := {2, 7}) (U := {0, 2, 5, 7}) (n := 1)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {0, 5}) (T := {3, 6}) (U := {0, 3, 5, 6}) (n := 1)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {1, 4}) (T := {2, 7}) (U := {1, 2, 4, 7}) (n := 1)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {1, 4}) (T := {3, 6}) (U := {1, 3, 4, 6}) (n := 1)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {0, 7}) (T := {2, 5}) (U := {0, 2, 5, 7}) (n := 2)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {0, 7}) (T := {3, 4}) (U := {0, 3, 4, 7}) (n := 2)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {1, 6}) (T := {2, 5}) (U := {1, 2, 5, 6}) (n := 2)
      (by decide) (by decide) (by decide),
    basis_mul_basis_of (S := {1, 6}) (T := {3, 4}) (U := {1, 3, 4, 6}) (n := 2)
      (by decide) (by decide) (by decide)]
  module

/-- `ω_{jk} = x_j ∧ y_k + x_k ∧ y_j` in `⋀² ℚ⁸`, written `e_{a,b} − e_{c,e}` with `a = 2j`,
`b = 2k + 1`, `c = 2j + 1`, `e = 2k`. -/
noncomputable def omega (a b c e : Fin 8) (hab : a < b) (hce : c < e) : ⋀[ℚ]^2 (Fin 8 → ℚ) :=
  pairVec a b hab - pairVec c e hce

theorem coe_omega (a b c e : Fin 8) (hab : a < b) (hce : c < e) :
    ((omega a b c e hab hce : ⋀[ℚ]^2 (Fin 8 → ℚ)) : ExteriorAlgebra ℚ (Fin 8 → ℚ)) =
      𝐄 {a, b} - 𝐄 {c, e} := by
  rw [omega, Submodule.coe_sub, pairVec, pairVec, coe_basis_exteriorPower, coe_basis_exteriorPower]

/-- **The first Bianchi identity in `⋀⁴ ℚ⁸`**: `ω₀₁ ∧ ω₂₃ + ω₀₂ ∧ ω₁₃ + ω₀₃ ∧ ω₁₂ = 0`. -/
theorem bianchi :
    exteriorPower.wedge ℚ (Fin 8 → ℚ) 2 2 (omega 0 3 1 2 (by decide) (by decide))
        (omega 4 7 5 6 (by decide) (by decide)) +
      exteriorPower.wedge ℚ (Fin 8 → ℚ) 2 2 (omega 0 5 1 4 (by decide) (by decide))
        (omega 2 7 3 6 (by decide) (by decide)) +
      exteriorPower.wedge ℚ (Fin 8 → ℚ) 2 2 (omega 0 7 1 6 (by decide) (by decide))
        (omega 2 5 3 4 (by decide) (by decide)) = 0 := by
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_add, exteriorPower.coe_wedge, exteriorPower.coe_wedge,
    exteriorPower.coe_wedge, coe_omega, coe_omega, coe_omega, coe_omega, coe_omega, coe_omega]
  exact bianchi_algebra

end TauTrack.ExteriorBridge
