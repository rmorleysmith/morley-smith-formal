module

public import Mathlib.Data.Matrix.Block
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

/-!
# The Gaussian Leech frame: data and certificates

Beauville's Gaussian Leech lattice (`i = ε_S π` with `π ∈ M₂₄` of type `2¹²` and `S` a dodecad,
arXiv:1112.2843, Example 2) in a symplectic basis `λ = (λ', λ'') ∈ ℤ¹² ⊕ ℤ¹²`: the Gram matrix of
the basis is the frame `G = (A, B; Bᵀ, D)` (`leechFrame`), and `y = R λ ∈ ℤ²⁴` are its coordinates in
the standard model `√8 Λ ⊂ ℤ²⁴` built from the extended Golay code in Tau Ceti's coordinates
(`TauCeti.BinaryGolay.generator`), so that `Rᵀ R = 8 G`.

The theta-constant computation (drafted in `tau-track/parked/LeechTheta.lean`, not built) uses
these integer facts, all checked by `decide +kernel`:

* `Rᵀ R = 8G`, `R M₈ = M₈ R = 8` (`leechM8 = 8 R⁻¹`);
* `Rᵀ N R = 64 J` with `J = (0 1; 0 0)` and `N + Nᵀ = 8M`, so that the sign
  `λ'·λ'' + m'·λ'' + m''·λ'` is the quadratic form `(yᵀ N y + 16 h·y)/64` in the Golay coordinates
  (`leechHh*_cert`);
* an involution `T` (`T² = 1`, `Tᵀ G T = G`) that changes the sign by `r·λ` mod `2`, `r` the first
  row of `R` (`leechT_cert`, `leechW*_cert`);
* the parity facts: every row of `R` is `r` mod `2`, `generator · R ≡ 0` mod `4`, `1ᵀ R ≡ 4r` mod `8`,
  `M₈ = m 1ᵀ + 2X` with `X ≡ V · generator` and `M ≡ P + V' · generator` mod `2` (`P` the shift
  `j ↦ j + 12`);
* the period point: `2D⁻¹` is integral, `D (2D⁻¹ Bᵀ) = 2Bᵀ`, `2D⁻¹ Bᵀ` is symmetric,
  `4A = 2(2D⁻¹) + (2D⁻¹Bᵀ) D (2D⁻¹Bᵀ)`, and `16 (2D⁻¹) = (R'' 2D⁻¹)ᵀ (R'' 2D⁻¹)`.

The literals were produced and checked by `scripts/numerics/frames_leech.py`. Account in
`docs/CS-FRAMES.md` §11.21.
-/

@[expose] public section

namespace TauTrack.Hub.LeechFrame

open Matrix TauCeti.BinaryGolay

/-- A vector on `Fin 24` read on `Fin 12 ⊕ Fin 12` (`λ = (λ', λ'')`). -/
def leechVec (v : Fin 24 → ℤ) : Fin 12 ⊕ Fin 12 → ℤ := fun b => v (finSumFinEquiv b)

/-- `J = (0 1; 0 0)`: `λᵀ J λ = λ'·λ''`. -/
def leechJ : Matrix (Fin 12 ⊕ Fin 12) (Fin 12 ⊕ Fin 12) ℤ := fromBlocks 0 1 0 0

/-- `(0 1; 1 0)`: `m ⬝ swap λ = m'·λ'' + m''·λ'`. -/
def leechSwap : Matrix (Fin 12 ⊕ Fin 12) (Fin 12 ⊕ Fin 12) ℤ := fromBlocks 0 1 1 0

/-- The shift `j ↦ j + 12` of the Golay coordinates, as a matrix over `ZMod 2`. -/
def leechShift : Matrix (Fin 24) (Fin 24) (ZMod 2) := of fun i j => if j = i + 12 then 1 else 0

/-- The Golay generator `[I | B]` as an integer `0/1` matrix. -/
def leechGenZ : Matrix (Fin 12) (Fin 24) ℤ := of fun i j => ((generator i j).val : ℤ)


/-- The coordinates `y = R λ` of the frame basis in `ℤ²⁴`: `Rᵀ R = 8 G`. -/
def leechR₀ : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 1, 1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    12, 11, 11, 10, 10, 14, 12, 14, 6, 8, 10, 16, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2;
    2, 1, -1, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 1, -1, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4, 1, 3, 2, 4, 4, 2, 2, 2, 2, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2;
    0, 1, 1, 2, 4, 4, 0, 0, 2, 2, 2, 2, 0, 4, -4, 0, 0, 0, 0, 0, 0, 2, 2, 2;
    -2, -1, -1, 0, -2, 0, 2, 2, 2, -2, 2, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, -2, -2;
    -2, -7, -5, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -1, -2, -2, 2, 2, 0, 0, -2, 2, 2, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, -2, -2;
    0, 1, -1, -2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, -2, -2;
    -2, -1, 1, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, -2, -2;
    0, 1, 1, 0, -2, 2, 2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, -2, -2;
    -2, -1, -1, 0, -2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, -2, -2;
    0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, -1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2;
    0, 1, 1, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2;
    -2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, -1, -1, -2, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2;
    0, 1, 1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `R` with columns indexed by `Fin 12 ⊕ Fin 12`. -/
def leechR : Matrix (Fin 24) (Fin 12 ⊕ Fin 12) ℤ :=
  of fun i b => leechR₀ i (finSumFinEquiv b)

/-- `8 R⁻¹`. -/
def leechM8₀ : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 4, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, -4;
    -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0;
    -2, -2, -2, -2, 0, -2, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, -2, -2, -2, 0, -2;
    2, 2, 2, 2, 0, -2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, -2, -2, 2, 0, 2;
    2, 2, 2, 2, 0, 2, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, -2, -2, 2, 0, 2;
    0, -2, 0, -2, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 12, -2, -2, 4, 0, -2, 2, 0;
    1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 11, -1, -1, 1, 1, -1, 7, 1;
    -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 11, 1, 1, 3, 1, -1, 5, -1;
    -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 10, 0, 0, 2, 2, 0, -2, -2;
    0, 0, -2, -2, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 10, 0, 0, 4, 4, -2, -2, -2;
    2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 14, 0, 0, 4, 4, 0, -2, 2;
    2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 12, 0, 0, 2, 0, 2, -2, 2;
    2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 14, 0, 0, 2, 0, 2, -2, 0;
    0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 2, 2, 2, -2, 0;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 8, 2, 2, 2, 2, -2, 0, -2;
    0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 2, 0, 4, 2, 2, -2, 2;
    2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 2, 4, 2, 2, -2, 2]

/-- `8 R⁻¹` with rows indexed by `Fin 12 ⊕ Fin 12`. -/
def leechM8 : Matrix (Fin 12 ⊕ Fin 12) (Fin 24) ℤ :=
  of fun b j => leechM8₀ (finSumFinEquiv b) j

/-- The upper left block of the Gaussian Leech frame. -/
def leechA : Matrix (Fin 12) (Fin 12) ℤ :=
  !![24, 20, 19, 16, 18, 22, 18, 20, 9, 13, 15, 24;
    20, 24, 21, 12, 13, 19, 15, 17, 7, 11, 12, 21;
    19, 21, 22, 14, 15, 20, 15, 18, 8, 13, 14, 22;
    16, 12, 14, 16, 16, 19, 15, 18, 9, 12, 14, 21;
    18, 13, 15, 16, 20, 21, 15, 18, 9, 14, 15, 22;
    22, 19, 20, 19, 21, 32, 24, 27, 14, 15, 22, 33;
    18, 15, 15, 15, 15, 24, 22, 23, 11, 11, 18, 27;
    20, 17, 18, 18, 18, 27, 23, 28, 12, 14, 20, 31;
    9, 7, 8, 9, 9, 14, 11, 12, 8, 6, 10, 15;
    13, 11, 13, 12, 14, 15, 11, 14, 6, 12, 11, 17;
    15, 12, 14, 14, 15, 22, 18, 20, 10, 11, 18, 24;
    24, 21, 22, 21, 22, 33, 27, 31, 15, 17, 24, 38]

/-- The upper right block of the Gaussian Leech frame. -/
def leechB : Matrix (Fin 12) (Fin 12) ℤ :=
  !![8, 6, 6, 5, 6, 6, 5, 6, 5, 2, 6, 6;
    6, 6, 5, 5, 6, 6, 5, 6, 5, 3, 3, 4;
    7, 6, 5, 5, 5, 5, 6, 6, 5, 3, 4, 5;
    6, 6, 4, 5, 4, 4, 5, 5, 5, 2, 5, 5;
    7, 7, 3, 4, 4, 5, 5, 4, 4, 2, 7, 7;
    9, 9, 5, 7, 8, 8, 8, 8, 7, 8, 3, 4;
    7, 6, 6, 7, 7, 7, 6, 7, 6, 6, 2, 1;
    8, 7, 7, 8, 7, 8, 8, 7, 8, 6, 2, 2;
    4, 4, 2, 4, 3, 3, 3, 4, 3, 4, 1, 2;
    5, 5, 3, 3, 3, 4, 4, 3, 4, 1, 5, 5;
    7, 6, 4, 6, 6, 5, 6, 5, 5, 6, 3, 2;
    10, 9, 7, 9, 9, 9, 8, 8, 9, 8, 3, 4]

/-- The lower right block of the Gaussian Leech frame. -/
def leechD : Matrix (Fin 12) (Fin 12) ℤ :=
  !![4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    2, 4, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    2, 0, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0;
    2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 0, 0;
    2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 0, 0;
    2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 0, 0;
    2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 0, 0;
    2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 0, 0;
    2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 0, 0;
    2, 2, 0, 2, 2, 2, 2, 2, 2, 6, -2, -2;
    2, 2, 0, 0, 0, 0, 0, 0, 0, -2, 6, 4;
    2, 2, 0, 0, 0, 0, 0, 0, 0, -2, 4, 6]

/-- `2 D⁻¹`. -/
def leechDinv2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![4, 4, 1, -1, -1, -1, -1, -1, -1, -2, -2, -2;
    4, 15, 10, -4, -4, -4, -4, -4, -4, -1, -4, -4;
    1, 10, 9, -3, -3, -3, -3, -3, -3, 1, -2, -2;
    -1, -4, -3, 2, 1, 1, 1, 1, 1, 0, 1, 1;
    -1, -4, -3, 1, 2, 1, 1, 1, 1, 0, 1, 1;
    -1, -4, -3, 1, 1, 2, 1, 1, 1, 0, 1, 1;
    -1, -4, -3, 1, 1, 1, 2, 1, 1, 0, 1, 1;
    -1, -4, -3, 1, 1, 1, 1, 2, 1, 0, 1, 1;
    -1, -4, -3, 1, 1, 1, 1, 1, 2, 0, 1, 1;
    -2, -1, 1, 0, 0, 0, 0, 0, 0, 2, 1, 1;
    -2, -4, -2, 1, 1, 1, 1, 1, 1, 1, 2, 1;
    -2, -4, -2, 1, 1, 1, 1, 1, 1, 1, 1, 2]

/-- **The Gaussian Leech frame** `G = (A, B; Bᵀ, D)`, the Gram matrix of `R/√8`. -/
def leechFrame : Matrix (Fin 12 ⊕ Fin 12) (Fin 12 ⊕ Fin 12) ℤ :=
  fromBlocks leechA leechB leechBᵀ leechD

/-- `N = M₈'ᵀ M₈''`, so that `Rᵀ N R = 64 J`. -/
def leechN : Matrix (Fin 24) (Fin 24) ℤ :=
  !![-4, -4, -4, 4, 0, 4, -4, 0, 0, 0, 4, 0, -8, 0, 0, 0, -20, 0, 0, -4, -12, 12, 0, 4;
    -4, 4, -4, 4, 0, -4, 4, 0, 0, 0, 4, 0, 0, -8, 0, 0, -12, 0, 0, 4, 4, 4, 0, 4;
    -4, -4, 4, -4, 0, 4, 4, 0, 0, 0, 4, 0, 0, 0, -8, 0, -20, 0, 0, 4, 4, 4, 0, 12;
    4, 4, -4, 4, 0, 4, -4, 0, 0, 0, 4, 0, 0, 0, 0, -8, 12, 0, 0, 4, -4, 4, 0, 12;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4, -4, 4, 4, 0, -4, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, -4, -8, 0, -4, -4, 4, 0, 4;
    -4, 4, 4, -4, 0, 4, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, -28, 0, -8, -4, -4, 4, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4, 4, 4, 4, 0, 4, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 36, 0, 0, 12, 4, 12, -8, 12;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -20, -12, -20, 12, -8, -4, -28, 0, 0, 0, 36, 0, 0, 0, 0, 0, -468, 0, 0, -116, -68, -4, 0, -4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -4, 4, 4, 4, 0, -4, -4, -8, 0, 0, 12, 0, 0, 0, 0, 0, -116, 0, 0, -36, -12, 4, 0, -4;
    -12, 4, 4, -4, 0, -4, -4, 0, -8, 0, 4, 0, 0, 0, 0, 0, -68, 0, 0, -12, -12, -4, 0, -12;
    12, 4, 4, 4, 0, 4, 4, 0, 0, -8, 12, 0, 0, 0, 0, 0, -4, 0, 0, 4, -4, 12, 0, 20;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4, 4, 12, 12, 0, 4, 4, 0, 0, 0, 12, -8, 0, 0, 0, 0, -4, 0, 0, -4, -12, 20, 0, 20]

/-- `M = (N + Nᵀ)/8`. -/
def leechM : Matrix (Fin 24) (Fin 24) ℤ :=
  !![-1, -1, -1, 1, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, -5, 0, 0, -1, -3, 3, 0, 1;
    -1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, -3, 0, 0, 1, 1, 1, 0, 1;
    -1, -1, 1, -1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -5, 0, 0, 1, 1, 1, 0, 3;
    1, 1, -1, 1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 3, 0, 0, 1, -1, 1, 0, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    1, -1, 1, 1, 0, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0, -1, -1, 1, 0, 1;
    -1, 1, 1, -1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -7, 0, -1, -1, -1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0, 3, 1, 3, -1, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -5, -3, -5, 3, -1, -1, -7, 0, 0, 0, 9, 0, 0, 0, 0, 0, -117, 0, 0, -29, -17, -1, 0, -1;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, 1, 1, 0, -1, -1, -1, 0, 0, 3, 0, 0, 0, 0, 0, -29, 0, 0, -9, -3, 1, 0, -1;
    -3, 1, 1, -1, 0, -1, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, -17, 0, 0, -3, -3, -1, 0, -3;
    3, 1, 1, 1, 0, 1, 1, 0, 0, -1, 3, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1, 3, 0, 5;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 3, 3, 0, 1, 1, 0, 0, 0, 3, -1, 0, 0, 0, 0, -1, 0, 0, -1, -3, 5, 0, 5]

/-- The involution `T = M₈ S_C R / 8` for the octad sign change `S_C`. -/
def leechT₀ : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 1, -1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1;
    -1, 0, 0, -1, -1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, -2, -1;
    -1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, -1;
    0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, -1, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 1, 1;
    1, 0, -1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1, 1;
    0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    -1, -1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0]

/-- The involution `T` on `ℤ¹² ⊕ ℤ¹²`. -/
def leechT : Matrix (Fin 12 ⊕ Fin 12) (Fin 12 ⊕ Fin 12) ℤ :=
  of fun a b => leechT₀ (finSumFinEquiv a) (finSumFinEquiv b)

/-- Half the strictly upper part of `U + Uᵀ`, `U = Tᵀ J T − J`. -/
def leechB1₀ : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, -2, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `leechB1₀` on `Fin 12 ⊕ Fin 12`. -/
def leechB1 : Matrix (Fin 12 ⊕ Fin 12) (Fin 12 ⊕ Fin 12) ℤ :=
  of fun a b => leechB1₀ (finSumFinEquiv a) (finSumFinEquiv b)

/-- The diagonal of `U = Tᵀ J T − J`. -/
def leechDU : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![-1, 0, -2, 0, 0, 1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The first row of `R`; every row of `R` is congruent to it mod `2`. -/
def leechRow : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 1, 1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `M₈ = m 1ᵀ + 2X`: the parity vector `m`. -/
def leechMv : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `X = (M₈ − m 1ᵀ)/2`. -/
def leechX₀ : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -2;
    -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1, 0, -1;
    1, 1, 1, 1, 0, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 1;
    1, 1, 1, 1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 1;
    0, -1, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 6, -1, -1, 2, 0, -1, 1, 0;
    0, -1, 0, -1, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, 5, -1, -1, 0, 0, -1, 3, 0;
    -1, 0, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, 5, 0, 0, 1, 0, -1, 2, -1;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 5, 0, 0, 1, 1, 0, -1, -1;
    0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 5, 0, 0, 2, 2, -1, -1, -1;
    1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 2, 2, 0, -1, 1;
    1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 0, 0, 1, 0, 1, -1, 1;
    1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 0, 1, 0, 1, -1, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 1, 1, 1, -1, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 4, 1, 1, 1, 1, -1, 0, -1;
    0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 2, 1, 1, -1, 1;
    1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 1, 2, 1, 1, -1, 1]

/-- `X` with rows indexed by `Fin 12 ⊕ Fin 12`. -/
def leechX : Matrix (Fin 12 ⊕ Fin 12) (Fin 24) ℤ :=
  of fun b j => leechX₀ (finSumFinEquiv b) j

/-- `X mod 2 = V · generator`. -/
def leechV₀ : Matrix (Fin 24) (Fin 12) (ZMod 2) :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0;
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1;
    1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1;
    1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]

/-- `V` with rows indexed by `Fin 12 ⊕ Fin 12`. -/
def leechV : Matrix (Fin 12 ⊕ Fin 12) (Fin 12) (ZMod 2) :=
  of fun b i => leechV₀ (finSumFinEquiv b) i

/-- `M mod 2 = P + V' · generator`, `P` the shift by `12`. -/
def leechVp : Matrix (Fin 24) (Fin 12) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0]

/-- The characteristic `(0, e₉)`, `|θ|²` in the ratio `4`. -/
def leechCharFour : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- `M₈ᵀ (swap m) = 2 h` for `m = leechCharFour`. -/
def leechHhFour : Fin 24 → ℤ :=
  ![-1, -1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1, 0, -1]

/-- `(diag M + h) mod 2` for `m = leechCharFour`. -/
def leechUbFour : Fin 24 → ZMod 2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `(d_U + Tᵀ (swap m) − swap m − r)/2` for `m = leechCharFour`. -/
def leechWFour : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The characteristic `(0, e₁₁)`, ratio `2`. -/
def leechCharTwo : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- `M₈ᵀ (swap m) = 2 h` for `m = leechCharTwo`. -/
def leechHhTwo : Fin 24 → ℤ :=
  ![1, 1, 1, 1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 1]

/-- `(diag M + h) mod 2` for `m = leechCharTwo`. -/
def leechUbTwo : Fin 24 → ZMod 2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `(d_U + Tᵀ (swap m) − swap m − r)/2` for `m = leechCharTwo`. -/
def leechWTwo : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, -1, -2, 0, 0, 2, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The characteristic `(e₄, e₁₀)`, ratio `1`. -/
def leechCharOne : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- `M₈ᵀ (swap m) = 2 h` for `m = leechCharOne`. -/
def leechHhOne : Fin 24 → ℤ :=
  ![1, 1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, -1, 0]

/-- `(diag M + h) mod 2` for `m = leechCharOne`. -/
def leechUbOne : Fin 24 → ZMod 2 :=
  ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1]

/-- `(d_U + Tᵀ (swap m) − swap m − r)/2` for `m = leechCharOne`. -/
def leechWOne : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![-1, -1, -2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The characteristic `(0, e₀ + e₉)`, ratio `0`. -/
def leechCharZero : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- `M₈ᵀ (swap m) = 2 h` for `m = leechCharZero`. -/
def leechHhZero : Fin 24 → ℤ :=
  ![-1, -1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -3, 0, 0, -3, -1, -1, 0, -1]

/-- `(diag M + h) mod 2` for `m = leechCharZero`. -/
def leechUbZero : Fin 24 → ZMod 2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `(d_U + Tᵀ (swap m) − swap m − r)/2` for `m = leechCharZero`. -/
def leechWZero : Fin 12 ⊕ Fin 12 → ℤ :=
  leechVec ![0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The columns of `R` belonging to `λ''`. -/
def leechRpp : Matrix (Fin 24) (Fin 12) ℤ := of fun i j => leechR i (.inr j)

/-- The strictly upper part of `M`. -/
def leechMu : Matrix (Fin 24) (Fin 24) ℤ := of fun i j => if i < j then leechM i j else 0

/-! ## Certificates -/

theorem leechR_gram : leechRᵀ * leechR = (8 : ℤ) • leechFrame := by decide +kernel

theorem leechR_mul_M8 : leechR * leechM8 = (8 : ℤ) • 1 := by decide +kernel

theorem leechM8_mul_R : leechM8 * leechR = (8 : ℤ) • 1 := by decide +kernel

theorem leechN_cert : leechRᵀ * leechN * leechR = (64 : ℤ) • leechJ := by decide +kernel

theorem leechN_add_transpose : leechN + leechNᵀ = (8 : ℤ) • leechM := by decide +kernel

theorem leechM_transpose : leechMᵀ = leechM := by decide +kernel

theorem leechM_split : leechM + leechMᵀ =
    ((2 : ℤ) • leechMu + diagonal fun j => leechM j j) +
      ((2 : ℤ) • leechMu + diagonal fun j => leechM j j)ᵀ := by
  decide +kernel

theorem leechT_mul_self : leechT * leechT = 1 := by decide +kernel

theorem leechT_gram : leechTᵀ * leechFrame * leechT = leechFrame := by decide +kernel

theorem leechT_cert : (leechTᵀ * leechJ * leechT - leechJ) + (leechTᵀ * leechJ * leechT - leechJ)ᵀ =
    ((2 : ℤ) • leechB1 + diagonal leechDU) + ((2 : ℤ) • leechB1 + diagonal leechDU)ᵀ := by
  decide +kernel

theorem leechRow_eq : ∀ b, leechRow b = leechR 0 b := by decide +kernel

theorem leechR_row : ∀ i b, (leechR i b - leechRow b) % 2 = 0 := by decide +kernel

def golayBlock (i j : Fin 12) : ZMod 2 :=
  if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else
    if (i.val + j.val - 2) % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) then 1 else 0

def golayGen : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  fun i ↦ Fin.append ((1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) i) (golayBlock i)

theorem golayGen_eq : golayGen = generator := by
  unfold golayGen
  rw [generator_def]
  have hb : golayBlock = block := by ext i j; simp [golayBlock, block_apply]
  rw [hb]

private def leechGenZ' : Matrix (Fin 12) (Fin 24) ℤ := of fun i j => ((golayGen i j).val : ℤ)

private theorem leechGenZ_eq : leechGenZ = leechGenZ' := by
  simp only [leechGenZ, leechGenZ', golayGen_eq]

theorem leechGenZ_mul_R : ∀ i b, (leechGenZ * leechR) i b % 4 = 0 := by
  rw [leechGenZ_eq]; decide +kernel

theorem leechR_colSum : ∀ b, (∑ i, leechR i b - 4 * leechRow b) % 8 = 0 := by decide +kernel

theorem leechM8_eq : leechM8 = (of fun b _ => leechMv b) + (2 : ℤ) • leechX := by decide +kernel

theorem leechX_mod_two : leechX.map (Int.cast : ℤ → ZMod 2) = leechV * generator := by
  rw [← golayGen_eq]; decide +kernel

theorem leechM_mod_two : leechM.map (Int.cast : ℤ → ZMod 2) = leechShift + leechVp * generator := by
  rw [← golayGen_eq]; decide +kernel

theorem leechD_transpose : leechDᵀ = leechD := by decide +kernel

theorem leechDinv2_mul_D : leechDinv2 * leechD = (2 : ℤ) • 1 := by decide +kernel

theorem leechD_mul_Dinv2_Bt : leechD * (leechDinv2 * leechBᵀ) = (2 : ℤ) • leechBᵀ := by
  decide +kernel

theorem leechDinv2Bt_transpose : (leechDinv2 * leechBᵀ)ᵀ = leechDinv2 * leechBᵀ := by decide +kernel

theorem leechA_cert : (4 : ℤ) • leechA =
    (2 : ℤ) • leechDinv2 + leechDinv2 * leechBᵀ * leechD * (leechDinv2 * leechBᵀ) := by
  decide +kernel

theorem leechDinv2_gram :
    (16 : ℤ) • leechDinv2 = (leechRpp * leechDinv2)ᵀ * (leechRpp * leechDinv2) := by
  decide +kernel


theorem leechHhFour_cert : leechM8ᵀ *ᵥ (leechSwap *ᵥ leechCharFour) = (2 : ℤ) • leechHhFour := by
  decide +kernel

theorem leechUbFour_cert : leechUbFour = fun j => ((leechM j j + leechHhFour j : ℤ) : ZMod 2) := by
  decide +kernel

theorem leechWFour_cert : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ leechCharFour) - leechSwap *ᵥ leechCharFour - leechRow =
    (2 : ℤ) • leechWFour := by
  decide +kernel

theorem leechHhTwo_cert : leechM8ᵀ *ᵥ (leechSwap *ᵥ leechCharTwo) = (2 : ℤ) • leechHhTwo := by
  decide +kernel

theorem leechUbTwo_cert : leechUbTwo = fun j => ((leechM j j + leechHhTwo j : ℤ) : ZMod 2) := by
  decide +kernel

theorem leechWTwo_cert : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ leechCharTwo) - leechSwap *ᵥ leechCharTwo - leechRow =
    (2 : ℤ) • leechWTwo := by
  decide +kernel

theorem leechHhOne_cert : leechM8ᵀ *ᵥ (leechSwap *ᵥ leechCharOne) = (2 : ℤ) • leechHhOne := by
  decide +kernel

theorem leechUbOne_cert : leechUbOne = fun j => ((leechM j j + leechHhOne j : ℤ) : ZMod 2) := by
  decide +kernel

theorem leechWOne_cert : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ leechCharOne) - leechSwap *ᵥ leechCharOne - leechRow =
    (2 : ℤ) • leechWOne := by
  decide +kernel

theorem leechHhZero_cert : leechM8ᵀ *ᵥ (leechSwap *ᵥ leechCharZero) = (2 : ℤ) • leechHhZero := by
  decide +kernel

theorem leechUbZero_cert : leechUbZero = fun j => ((leechM j j + leechHhZero j : ℤ) : ZMod 2) := by
  decide +kernel

theorem leechWZero_cert : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ leechCharZero) - leechSwap *ᵥ leechCharZero - leechRow =
    (2 : ℤ) • leechWZero := by
  decide +kernel

end TauTrack.Hub.LeechFrame
