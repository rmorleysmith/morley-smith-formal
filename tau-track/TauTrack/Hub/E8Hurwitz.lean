module

public import Mathlib.Algebra.QuaternionBasis
public import TauCeti.NumberTheory.Quaternion.Order.Hurwitz
public import TauTrack.Hub.FrameComplex

/-!
# Hurwitz quaternions on `E₈`

The `E₈` lattice, written on its simple roots (Gram matrix `C` = Mathlib's `CartanMatrix.E 8`), is a
module over the Hurwitz order `𝒪 = ℤω + ℤi + ℤj + ℤk`, `ω = (1 + i + j + k)/2` (Tau Ceti's
`TauCeti.QuaternionAlgebra.hurwitzOrder`), and the action is compatible with the form. With `I` the
complex structure of the `E₈` frame (`SiegelCayley.e8Gauss`, Varley's fourfold) and one integer
matrix `J`:

* `e8J_mul_self`, `e8J_mul_e8I`, `e8J_isometry`, `two_smul_e8W`: `J² = −1`, `JI = −IJ`, `J` an
  isometry, and `(1 + I + J + IJ)/2` integral. All by `decide`.
* `e8Quat`: the algebra map `ℍ[ℚ] → M₈(ℚ)`, `i ↦ I`, `j ↦ J` (Mathlib's `QuaternionAlgebra.Basis`).
* `e8Quat_mem_hurwitzOrder`, `e8Hurwitz`, `toQ_e8Hurwitz`: **`𝒪` acts on `E₈` by integer
  matrices**, as a ring map `𝒪 → M₈(ℤ)`.
* `transpose_e8Quat_mul`: **`ρ(x)ᵀ C = C ρ(x̄)`**. The adjoint for the `E₈` form is the canonical
  involution, so for `E ⊗ E₈` the Rosati involution restricts to it on `ℍ`: Albert's type III
  (`E ⊗ E₈` lies on a 6-dimensional type III family of eightfolds;
  the unpublished review of 2026-12-04).
* `e8Quat_similitude`, `e8Quat_isometry`: `ρ(x)ᵀ C ρ(x) = N(x) C`; the units act by isometries.
* `e8HurwitzFrame_mul_inv`: **`E₈ = 𝒪e₁ ⊕ 𝒪e₂`** for two roots `e₁, e₂`: the eight vectors `q eₛ`
  (`q = ω, i, j, k`) are a `ℤ`-basis.
* `e8Biq_mul_self`, `e8Biq_isometry`, `e8Biq_comm_e8Quat`: **a commuting square root of `−1`**, an
  isometry `c` with `c² = −1` commuting with all of `ρ(ℍ)`. So `ℍ ⊗ ℚ(c)` acts on `E₈ ⊗ ℚ`: the
  biquaternion structure.
* `swapBlocks_mul_self`, `swapBlocks_comm`, `swapBlocks_isometry`: on `E₈ ⊕ E₈` with the diagonal
  action, the swap is an isometry with square `+1` commuting with everything diagonal: the split
  unit, giving `ℍ ⊕ ℍ`.

The commutant of `ρ(𝒪)` in `Aut(E₈)` has order 1920, with 140 square roots of `−1` and 12 of `+1`
(including `±1`): `scripts/numerics/e8_hurwitz.py` (exact; not in Lean). `I` and `J` were found by a
search over the roots (CS-FRAMES §11.22 has the same facts by PARI). The commutant is the Hermitian
automorphism group `2^{1+4}_−.Alt₅` of `E₈` over `𝒪` (Nebe's lattice catalogue, entry E8H).

`E₈ = 𝒪e₁ ⊕ 𝒪e₂` is an isomorphism of `𝒪`-modules, not of Hermitian lattices: `E₈` is the unique
`P`-modular Hermitian `𝒪`-lattice of rank 2, `P = (1 + i)𝒪` (Bachoc–Nebe, Exp. Math. 6 (1997), §3),
while `𝒪 ⊥ 𝒪` is `D₄ ⊕ D₄`.

Classical: the Hurwitz order and `E₈` (Hurwitz 1919; Coxeter; Conway–Sloane, *SPLAG*);
Bachoc–Nebe for the Hermitian structure; Albert's classification and type III (Mumford,
*Abelian varieties*, §21).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.E8Hurwitz

open Matrix TauCeti.QuaternionAlgebra
open scoped Quaternion

/-- Mathlib's Cartan matrix of `E₈` (Bourbaki's labelling), the Gram matrix of the simple roots. -/
local notation "C₈" => CartanMatrix.E 8

/-! ## The units `I, J, K, W` on the simple roots -/

/-- `I`: the complex structure of the `E₈` frame (`SiegelCayley.e8Gauss`, Varley's fourfold). -/
abbrev e8I : Matrix (Fin 8) (Fin 8) ℤ := SiegelCayley.e8Gauss

/-- `J`: a second complex structure on `E₈`, anticommuting with `I`. -/
def e8J : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 2, -1, 1, -1, 0, -1;
    -1, 1, 3, -2, 1, -1, -1, 0;
    -2, 1, 4, -3, 2, -1, -1, -1;
    -3, 2, 6, -4, 2, -1, -2, -1;
    -2, 2, 4, -3, 2, -1, -2, -1;
    -1, 2, 3, -3, 2, -1, -1, -1;
    -1, 1, 2, -2, 2, -1, -1, 0;
    0, 0, 1, -1, 1, 0, -1, 0]

/-- `K = IJ`. -/
def e8K : Matrix (Fin 8) (Fin 8) ℤ := e8I * e8J

/-- `W = (1 + I + J + K)/2`, the image of the Hurwitz unit `ω = (1 + i + j + k)/2`. -/
def e8W : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 1, -1, 1, -2;
    -1, 1, 1, -1, 2, -2, 1, -2;
    -1, 0, 1, -1, 3, -2, 1, -3;
    -2, 1, 1, -1, 4, -3, 1, -4;
    -1, 1, 0, -1, 4, -3, 1, -3;
    -1, 1, 0, -1, 3, -2, 1, -2;
    -1, 0, 0, 0, 2, -2, 1, -1;
    0, 0, 0, 0, 1, -1, 0, 0]

theorem e8J_mul_self : e8J * e8J = -1 := by decide

theorem e8J_mul_e8I : e8J * e8I = -e8K := by decide

theorem e8J_isometry : e8Jᵀ * C₈ * e8J = C₈ := by decide

/-- **`W` is integral**: `2W = 1 + I + J + K`. -/
theorem two_smul_e8W : (2 : ℤ) • e8W = 1 + e8I + e8J + e8K := by decide

/-- `Iᵀ C = −C I`: an isometry squaring to `−1` is skew for the form. -/
theorem e8I_transpose_mul : e8Iᵀ * C₈ = -(C₈ * e8I) := by decide

theorem e8J_transpose_mul : e8Jᵀ * C₈ = -(C₈ * e8J) := by decide

theorem e8K_transpose_mul : e8Kᵀ * C₈ = -(C₈ * e8K) := by decide

/-! ## The algebra map `ℍ[ℚ] → M₈(ℚ)` -/

/-- Integer matrices as rational matrices. -/
abbrev toQ : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix

/-- The quaternion basis `I, J, K` of `M₈(ℚ)`: `I² = J² = −1`, `IJ = K = −JI`. -/
def e8QuatBasis : QuaternionAlgebra.Basis (Matrix (Fin 8) (Fin 8) ℚ) (-1 : ℚ) 0 (-1) where
  i := toQ e8I
  j := toQ e8J
  k := toQ e8K
  i_mul_i := by
    rw [← map_mul, SiegelCayley.e8Gauss_mul_self, map_neg, map_one]; simp
  j_mul_j := by rw [← map_mul, e8J_mul_self, map_neg, map_one]; simp
  i_mul_j := by rw [← map_mul]; rfl
  j_mul_i := by rw [← map_mul, e8J_mul_e8I, map_neg]; simp

/-- **Hamilton's quaternions act on `E₈ ⊗ ℚ`**: the algebra map `ℍ[ℚ] → M₈(ℚ)` with `i ↦ I`, `j ↦ J`. -/
noncomputable def e8Quat : ℍ[ℚ,-1,-1] →ₐ[ℚ] Matrix (Fin 8) (Fin 8) ℚ := e8QuatBasis.liftHom

theorem e8Quat_apply (x : ℍ[ℚ,-1,-1]) :
    e8Quat x = x.re • (1 : Matrix (Fin 8) (Fin 8) ℚ) + x.imI • toQ e8I + x.imJ • toQ e8J +
      x.imK • toQ e8K := by
  simp [e8Quat, QuaternionAlgebra.Basis.lift, e8QuatBasis, Algebra.algebraMap_eq_smul_one]

theorem toQ_zsmul (a : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : toQ (a • M) = (a : ℚ) • toQ M := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

theorem toQ_transpose (M : Matrix (Fin 8) (Fin 8) ℤ) : toQ Mᵀ = (toQ M)ᵀ := by
  ext i j; simp

theorem toQ_e8W : toQ e8W = (1 / 2 : ℚ) • (1 + toQ e8I + toQ e8J + toQ e8K) := by
  have h := congrArg toQ two_smul_e8W
  rw [toQ_zsmul, map_add, map_add, map_add, map_one] at h
  rw [← h, smul_smul]; norm_num

/-! ## The Hurwitz order acts integrally, by similitudes -/

/-- **The Hurwitz order acts on `E₈` by integer matrices**: for `x = aω + bi + cj + dk` the image is
`aW + bI + cJ + dK`. -/
theorem e8Quat_mem_hurwitzOrder {x : ℍ[ℚ,-1,-1]} (hx : x ∈ hurwitzOrder) :
    ∃ M : Matrix (Fin 8) (Fin 8) ℤ, e8Quat x = toQ M := by
  obtain ⟨a, b, c, d, rfl⟩ := mem_hurwitzOrder_iff_exists.mp hx
  refine ⟨a • e8W + b • e8I + c • e8J + d • e8K, ?_⟩
  rw [e8Quat_apply]
  simp only [map_add, toQ_zsmul, toQ_e8W]
  module

theorem toQ_injective : Function.Injective toQ := fun M N h => by
  ext i j
  have := congrFun (congrFun h i) j
  simpa using this

/-- **The Hurwitz order acts on `E₈`**: a ring map `𝒪 → M₈(ℤ)` lifting `ρ`. -/
noncomputable def e8Hurwitz : hurwitzOrder →+* Matrix (Fin 8) (Fin 8) ℤ where
  toFun x := (e8Quat_mem_hurwitzOrder x.2).choose
  map_one' := toQ_injective <| by
    rw [← (e8Quat_mem_hurwitzOrder (1 : hurwitzOrder).2).choose_spec]; simp
  map_mul' x y := toQ_injective <| by
    rw [← (e8Quat_mem_hurwitzOrder (x * y).2).choose_spec, map_mul,
      ← (e8Quat_mem_hurwitzOrder x.2).choose_spec, ← (e8Quat_mem_hurwitzOrder y.2).choose_spec]
    simp
  map_zero' := toQ_injective <| by
    rw [← (e8Quat_mem_hurwitzOrder (0 : hurwitzOrder).2).choose_spec]; simp
  map_add' x y := toQ_injective <| by
    rw [← (e8Quat_mem_hurwitzOrder (x + y).2).choose_spec, map_add,
      ← (e8Quat_mem_hurwitzOrder x.2).choose_spec, ← (e8Quat_mem_hurwitzOrder y.2).choose_spec]
    simp

theorem toQ_e8Hurwitz (x : hurwitzOrder) : toQ (e8Hurwitz x) = e8Quat x :=
  ((e8Quat_mem_hurwitzOrder x.2).choose_spec).symm

/-- **The adjoint of `x` for the `E₈` form is `x̄`**: `ρ(x)ᵀ C = C ρ(x̄)`. So the Rosati involution
restricts to the canonical involution of the quaternions. -/
theorem transpose_e8Quat_mul (x : ℍ[ℚ,-1,-1]) :
    (e8Quat x)ᵀ * toQ C₈ = toQ C₈ * e8Quat (star x) := by
  have hI : (toQ e8I)ᵀ * toQ C₈ = -(toQ C₈ * toQ e8I) := by
    rw [← toQ_transpose, ← map_mul, e8I_transpose_mul, map_neg, map_mul]
  have hJ : (toQ e8J)ᵀ * toQ C₈ = -(toQ C₈ * toQ e8J) := by
    rw [← toQ_transpose, ← map_mul, e8J_transpose_mul, map_neg, map_mul]
  have hK : (toQ e8K)ᵀ * toQ C₈ = -(toQ C₈ * toQ e8K) := by
    rw [← toQ_transpose, ← map_mul, e8K_transpose_mul, map_neg, map_mul]
  rw [e8Quat_apply, e8Quat_apply]
  simp only [transpose_add, transpose_smul, transpose_one, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, hI, hJ, hK, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  module

/-- **Quaternions act on `E₈` by similitudes**: `ρ(x)ᵀ C ρ(x) = N(x) C`, with `N(x)` the reduced
norm. -/
theorem e8Quat_similitude (x : ℍ[ℚ,-1,-1]) :
    (e8Quat x)ᵀ * toQ C₈ * e8Quat x =
      (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) • toQ C₈ := by
  have hre : (star x * x).re = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by simp; ring
  have hx : star x * x = algebraMap ℚ ℍ[ℚ,-1,-1] (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) := by
    rw [QuaternionAlgebra.star_mul_eq_coe, hre]; rfl
  rw [transpose_e8Quat_mul, mul_assoc, ← map_mul, hx, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- **The units of norm one act by isometries of `E₈`.** -/
theorem e8Quat_isometry {x : ℍ[ℚ,-1,-1]} (hx : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1) :
    (e8Quat x)ᵀ * toQ C₈ * e8Quat x = toQ C₈ := by
  rw [e8Quat_similitude, hx, one_smul]

/-! ## `E₈` is free of rank two over the Hurwitz order -/

/-- A root of `E₈` (coefficients on the simple roots). -/
def e8RootOne : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 1]

/-- A second root. -/
def e8RootTwo : Fin 8 → ℤ := ![1, 1, 1, 2, 1, 1, 0, 0]

theorem e8RootOne_norm : e8RootOne ⬝ᵥ (C₈ *ᵥ e8RootOne) = 2 := by decide

theorem e8RootTwo_norm : e8RootTwo ⬝ᵥ (C₈ *ᵥ e8RootTwo) = 2 := by decide

/-- The columns `ω e₁, i e₁, j e₁, k e₁, ω e₂, i e₂, j e₂, k e₂`. -/
def e8HurwitzFrame : Matrix (Fin 8) (Fin 8) ℤ :=
  of fun r s => ![e8W *ᵥ e8RootOne, e8I *ᵥ e8RootOne, e8J *ᵥ e8RootOne, e8K *ᵥ e8RootOne,
    e8W *ᵥ e8RootTwo, e8I *ᵥ e8RootTwo, e8J *ᵥ e8RootTwo, e8K *ᵥ e8RootTwo] s r

/-- Its inverse. -/
def e8HurwitzFrameInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, -1, 1, -1, 0, 1, 1;
    0, 0, 1, -1, 0, 1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, -1;
    1, 0, 0, -1, 1, 0, 0, -1;
    2, 0, -2, 1, -1, 1, 0, -1;
    0, 0, 1, -1, 1, -1, 0, 1;
    -1, 0, 1, -1, 1, 0, -1, 1;
    -1, -1, 1, 0, 1, -1, 0, 0]

/-- **`E₈ = 𝒪 e₁ ⊕ 𝒪 e₂`**: the eight vectors `q eₛ` (`q ∈ {ω, i, j, k}`) are a `ℤ`-basis of `E₈`. -/
theorem e8HurwitzFrame_mul_inv : e8HurwitzFrame * e8HurwitzFrameInv = 1 := by decide

theorem e8HurwitzFrame_inv_mul : e8HurwitzFrameInv * e8HurwitzFrame = 1 := by decide

/-! ## A commuting square root of `−1`: the biquaternion structure -/

/-- `c`: an isometry of `E₈` commuting with `I` and `J`, with `c² = −1`. -/
def e8Biq : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, -1, 1, 1, -2, 2;
    0, 0, 0, -1, 2, 0, -3, 3;
    0, 0, 0, -2, 3, 1, -4, 3;
    0, 0, 0, -3, 5, 0, -5, 5;
    0, 1, 0, -3, 4, 0, -4, 4;
    -1, 1, 0, -2, 3, 0, -3, 3;
    -1, 1, 1, -2, 2, 0, -2, 2;
    -1, 0, 1, -1, 1, 0, -1, 1]

theorem e8Biq_mul_self : e8Biq * e8Biq = -1 := by decide

theorem e8Biq_isometry : e8Biqᵀ * C₈ * e8Biq = C₈ := by decide

theorem e8Biq_comm_e8I : e8Biq * e8I = e8I * e8Biq := by decide

theorem e8Biq_comm_e8J : e8Biq * e8J = e8J * e8Biq := by decide

/-- **`c` commutes with every quaternion**, so `ℍ` and `ℚ(c)` generate `ℍ ⊗ ℚ(i)` inside `M₈(ℚ)`. -/
theorem e8Biq_comm_e8Quat (x : ℍ[ℚ,-1,-1]) : toQ e8Biq * e8Quat x = e8Quat x * toQ e8Biq := by
  have hK : e8Biq * e8K = e8K * e8Biq := by
    rw [e8K, ← mul_assoc, e8Biq_comm_e8I, mul_assoc, e8Biq_comm_e8J, mul_assoc]
  rw [e8Quat_apply]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← map_mul,
    e8Biq_comm_e8I, e8Biq_comm_e8J, hK]

/-! ## `E₈ ⊕ E₈`: the swap is a split unit -/

/-- The swap of the two summands. -/
def swapBlocks (R : Type*) [Ring R] : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) R := fromBlocks 0 1 1 0

theorem swapBlocks_mul_self (R : Type*) [Ring R] : swapBlocks R * swapBlocks R = 1 := by
  simp [swapBlocks, fromBlocks_multiply, ← fromBlocks_one]

/-- **The swap commutes with the diagonal action** of any matrix, in particular of `ρ(ℍ)` and `c`. -/
theorem swapBlocks_comm {R : Type*} [Ring R] (M : Matrix (Fin 8) (Fin 8) R) :
    swapBlocks R * fromBlocks M 0 0 M = fromBlocks M 0 0 M * swapBlocks R := by
  simp [swapBlocks, fromBlocks_multiply]

/-- **The swap is an isometry of `E₈ ⊕ E₈`.** -/
theorem swapBlocks_isometry :
    (swapBlocks ℤ)ᵀ * fromBlocks C₈ 0 0 C₈ * swapBlocks ℤ = fromBlocks C₈ 0 0 C₈ := by
  simp [swapBlocks, fromBlocks_transpose, fromBlocks_multiply]

end TauTrack.Hub.E8Hurwitz
