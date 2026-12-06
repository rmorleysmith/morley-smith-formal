module

public import TauTrack.Siegel.ComplexStructure
import Mathlib.Tactic

/-!
# The symplectic group permutes the complex structures `J_Z`

For `Z` in the Siegel upper half-space write `φ_Z (x, y) = x + Z y`, the map `ℝⁿ ⊕ ℝⁿ → ℂⁿ` that
turns `J_Z` into multiplication by `i`. For `γ = (A B; C D)` in `Sp(2n, ℝ)` put

  `g_γ = (Dᵀ Bᵀ; Cᵀ Aᵀ) = σ γᵀ σ`,  `σ = (0 1; 1 0)`.

Then `φ_Z ∘ g_γ = (C Z + D)ᵀ ∘ φ_{γ Z}`. Since `(C Z + D)ᵀ` is complex linear, `g_γ` carries the
complex structure of `γ Z` to that of `Z`:

  `g_γ J_{γ Z} = J_Z g_γ`.

* `periodMatrix Z`: the complex matrix `(1 Z; 0 0)` of `φ_Z`.
* `periodMatrix_mul_complexStructureOf`: `φ_Z ∘ J_Z = i · φ_Z`.
* `periodMatrix_mul_cx_injective`: a real matrix is determined by its composite with `φ_Z`.
* `periodMatrix_mul_periodAction`: `φ_Z ∘ g_γ = (C Z + D)ᵀ ∘ φ_{γ Z}`.
* `periodAction_mul_complexStructureOf_act`: `g_γ J_{γ Z} = J_Z g_γ`.
* `periodAction_mem_symplecticGroup`, `periodAction_mul`: `g_γ` is symplectic and
  `g_{γ γ'} = g_{γ'} g_γ`.
* `complexStructureOf_act`: `J_{γ Z} = h J_Z h⁻¹` with `h = ε γ ε`, `ε = diag(1, −1)`.

Batch S11(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex structure `J_Z` on `ℝⁿ ⊕ ℝⁿ` of a complex matrix `Z = X + iY`. -/
noncomputable def complexStructureOf (Z : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  complexStructure (Z.map Complex.re) (Z.map Complex.im)

/-- The matrix `(1 Z; 0 0)` of the map `(x, y) ↦ x + Z y`. -/
noncomputable def periodMatrix (Z : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 Z 0 0

theorem cx_re_add_im (Z : Matrix n n ℂ) :
    cx (Z.map Complex.re) + Complex.I • cx (Z.map Complex.im) = Z := by
  ext i j
  change ((Z i j).re : ℂ) + Complex.I * ((Z i j).im : ℂ) = Z i j
  rw [mul_comm]
  exact Complex.re_add_im (Z i j)

theorem cx_neg (A : Matrix n n ℝ) : cx (-A) = -cx A := by ext i j; simp [cx]

theorem cx_fromBlocks (A B C D : Matrix n n ℝ) :
    cx (fromBlocks A B C D) = fromBlocks (cx A) (cx B) (cx C) (cx D) := by
  simp only [cx, fromBlocks_map]

theorem cx_add_I_smul_eq_zero {A B : Matrix n n ℝ} (h : cx A + Complex.I • cx B = 0) :
    A = 0 ∧ B = 0 := by
  have h' : ∀ i j, A i j = 0 ∧ B i j = 0 := by
    intro i j
    have hij : ((A i j : ℝ) : ℂ) + Complex.I * ((B i j : ℝ) : ℂ) = 0 :=
      congrFun (congrFun h i) j
    have hre := congrArg Complex.re hij
    have him := congrArg Complex.im hij
    simp at hre him
    exact ⟨hre, him⟩
  exact ⟨by ext i j; exact (h' i j).1, by ext i j; exact (h' i j).2⟩

/-- `φ_Z ∘ J_Z = i · φ_Z`: under `(x, y) ↦ x + Z y` the matrix `J_Z` is multiplication by `i`. -/
theorem periodMatrix_mul_complexStructureOf {Z : Matrix n n ℂ}
    (hY : IsUnit (Z.map Complex.im).det) :
    periodMatrix Z * cx (complexStructureOf Z) = Complex.I • periodMatrix Z := by
  have hYP : cx (Z.map Complex.im) * cx (Z.map Complex.im)⁻¹ = 1 := by
    rw [← cx_mul, mul_nonsing_inv _ hY, cx_one]
  have hZ := cx_re_add_im Z
  rw [periodMatrix, complexStructureOf, complexStructure, cx_fromBlocks, fromBlocks_multiply,
    fromBlocks_smul]
  simp only [cx_neg, cx_sub, cx_mul, Matrix.one_mul, Matrix.zero_mul, add_zero, smul_zero]
  generalize cx (Z.map Complex.re) = X at hZ ⊢
  generalize cx (Z.map Complex.im)⁻¹ = P at hYP ⊢
  generalize cx (Z.map Complex.im) = Y at hZ hYP ⊢
  subst hZ
  have h1 : -(X * P) + (X + Complex.I • Y) * P = Complex.I • (1 : Matrix n n ℂ) := by
    rw [add_mul, smul_mul_assoc, hYP]
    abel
  have h2 : -Y - X * P * X + (X + Complex.I • Y) * (P * X) = Complex.I • (X + Complex.I • Y) := by
    rw [add_mul, smul_mul_assoc, ← Matrix.mul_assoc Y, hYP, Matrix.one_mul, smul_add, smul_smul,
      Complex.I_mul_I, ← Matrix.mul_assoc]
    simp only [neg_smul, one_smul]
    abel
  rw [h1, h2]

/-- A real matrix `N` is determined by `φ_Z ∘ N`, when `Im Z` is invertible. -/
theorem periodMatrix_mul_cx_injective {Z : Matrix n n ℂ} (hY : IsUnit (Z.map Complex.im).det)
    {N N' : Matrix (n ⊕ n) (n ⊕ n) ℝ} (h : periodMatrix Z * cx N = periodMatrix Z * cx N') :
    N = N' := by
  have hz : periodMatrix Z * cx (N - N') = 0 := by rw [cx_sub, Matrix.mul_sub, h, sub_self]
  rw [← sub_eq_zero]
  generalize N - N' = K at hz
  rw [← fromBlocks_toBlocks K] at hz ⊢
  generalize K.toBlocks₁₁ = K11 at hz ⊢
  generalize K.toBlocks₁₂ = K12 at hz ⊢
  generalize K.toBlocks₂₁ = K21 at hz ⊢
  generalize K.toBlocks₂₂ = K22 at hz ⊢
  rw [periodMatrix, cx_fromBlocks, fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hz
  obtain ⟨hz1, hz2, -, -⟩ := hz
  have hPY : (Z.map Complex.im)⁻¹ * Z.map Complex.im = 1 := nonsing_inv_mul _ hY
  have aux : ∀ K1 K2 : Matrix n n ℝ, 1 * cx K1 + Z * cx K2 = 0 → K1 = 0 ∧ K2 = 0 := by
    intro K1 K2 hK
    have e : 1 * cx K1 + Z * cx K2 =
        cx (K1 + Z.map Complex.re * K2) + Complex.I • cx (Z.map Complex.im * K2) := by
      conv_lhs => rw [← cx_re_add_im Z]
      rw [cx_add, cx_mul, cx_mul, Matrix.one_mul, add_mul, smul_mul_assoc]
      abel
    rw [e] at hK
    obtain ⟨ha, hb⟩ := cx_add_I_smul_eq_zero hK
    have hK2 : K2 = 0 := by
      calc K2 = (Z.map Complex.im)⁻¹ * (Z.map Complex.im * K2) := by
            rw [← Matrix.mul_assoc, hPY, Matrix.one_mul]
        _ = 0 := by rw [hb, Matrix.mul_zero]
    refine ⟨?_, hK2⟩
    rwa [hK2, Matrix.mul_zero, add_zero] at ha
  obtain ⟨h11, h21⟩ := aux K11 K21 hz1
  obtain ⟨h12, h22⟩ := aux K12 K22 hz2
  rw [h11, h12, h21, h22, fromBlocks_zero]

/-! ## The matrix `g_γ` -/

/-- The swap `σ = (0 1; 1 0)` of the two halves of `ℝⁿ ⊕ ℝⁿ`. -/
def swapMatrix (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 1 1 0

/-- The sign change `ε = diag(1, −1)`. -/
def signMatrix (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 (-1)

/-- `g_γ = σ γᵀ σ`; in blocks `(Dᵀ Bᵀ; Cᵀ Aᵀ)` for `γ = (A B; C D)`. -/
def periodAction (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  swapMatrix n * Mᵀ * swapMatrix n

theorem swapMatrix_mul_self : swapMatrix n * swapMatrix n = 1 := by
  simp [swapMatrix, fromBlocks_multiply, fromBlocks_one]

theorem signMatrix_mul_self : signMatrix n * signMatrix n = 1 := by
  simp [signMatrix, fromBlocks_multiply, fromBlocks_one]

theorem swapMatrix_mul_J_mul_swapMatrix : swapMatrix n * J n ℝ * swapMatrix n = -J n ℝ := by
  simp [swapMatrix, J, fromBlocks_multiply, fromBlocks_neg]

theorem swapMatrix_mul_J : swapMatrix n * J n ℝ = signMatrix n := by
  simp [swapMatrix, signMatrix, J, fromBlocks_multiply]

theorem swapMatrix_mul_signMatrix : swapMatrix n * signMatrix n = J n ℝ := by
  simp [swapMatrix, signMatrix, J, fromBlocks_multiply]

theorem transpose_swapMatrix : (swapMatrix n)ᵀ = swapMatrix n := by
  simp [swapMatrix, fromBlocks_transpose]

theorem periodAction_eq_fromBlocks (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    periodAction M =
      fromBlocks M.toBlocks₂₂ᵀ M.toBlocks₁₂ᵀ M.toBlocks₂₁ᵀ M.toBlocks₁₁ᵀ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [periodAction, swapMatrix, fromBlocks_transpose, fromBlocks_multiply]

/-- `g_{γ γ'} = g_{γ'} g_γ`. -/
theorem periodAction_mul (M N : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    periodAction (M * N) = periodAction N * periodAction M := by
  rw [periodAction, periodAction, periodAction, transpose_mul]
  calc swapMatrix n * (Nᵀ * Mᵀ) * swapMatrix n
      = swapMatrix n * Nᵀ * 1 * Mᵀ * swapMatrix n := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = swapMatrix n * Nᵀ * swapMatrix n * (swapMatrix n * Mᵀ * swapMatrix n) := by
        rw [← swapMatrix_mul_self]; simp only [Matrix.mul_assoc]

theorem periodAction_one : periodAction (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  rw [periodAction, transpose_one, Matrix.mul_one, swapMatrix_mul_self]

/-- `g_γ` is symplectic when `γ` is. -/
theorem periodAction_mem_symplecticGroup {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) : periodAction M ∈ symplecticGroup n ℝ := by
  have h := SymplecticGroup.mem_iff'.mp hM
  rw [SymplecticGroup.mem_iff, periodAction, transpose_mul, transpose_mul, transpose_transpose,
    transpose_swapMatrix]
  calc swapMatrix n * Mᵀ * swapMatrix n * J n ℝ * (swapMatrix n * (M * swapMatrix n))
      = swapMatrix n * Mᵀ * (swapMatrix n * J n ℝ * swapMatrix n) * M * swapMatrix n := by
        simp only [Matrix.mul_assoc]
    _ = -(swapMatrix n * (Mᵀ * J n ℝ * M) * swapMatrix n) := by
        rw [swapMatrix_mul_J_mul_swapMatrix]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = J n ℝ := by rw [h, swapMatrix_mul_J_mul_swapMatrix, neg_neg]

/-- `g_γ · (ε γ ε) = 1` for symplectic `γ`. -/
theorem periodAction_mul_signConj {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) :
    periodAction M * (signMatrix n * M * signMatrix n) = 1 := by
  have h := SymplecticGroup.mem_iff'.mp hM
  rw [periodAction]
  calc swapMatrix n * Mᵀ * swapMatrix n * (signMatrix n * M * signMatrix n)
      = swapMatrix n * (Mᵀ * (swapMatrix n * signMatrix n) * M) * signMatrix n := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [swapMatrix_mul_signMatrix, h, swapMatrix_mul_J, signMatrix_mul_self]

/-! ## Equivariance -/

/-- `φ_Z ∘ g_γ = (C Z + D)ᵀ ∘ φ_{γ Z}`. -/
theorem periodMatrix_mul_periodAction {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    periodMatrix Z * cx (periodAction M) =
      fromBlocks (den M Z)ᵀ 0 0 0 * periodMatrix (act M Z) := by
  obtain ⟨r1, r2, r3⟩ := block_relations hM
  have hk : (den M Z)ᵀ * num M Z = (num M Z)ᵀ * den M Z :=
    key_transpose _ _ _ _ Z r1 r2 r3 hZ.1
  have hdet : IsUnit (den M Z).det := (isUnit_iff_isUnit_det _).mp (isUnit_den hM hZ)
  have hact : (den M Z)ᵀ * act M Z = (num M Z)ᵀ := by
    rw [act, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hZs : Zᵀ = Z := hZ.1
  rw [periodAction_eq_fromBlocks, periodMatrix, periodMatrix, cx_fromBlocks, fromBlocks_multiply,
    fromBlocks_multiply, hact]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
    num, den, transpose_add, transpose_mul, hZs, cx_transpose]
  congr 1 <;> abel

/-- **Equivariance.** `g_γ J_{γ Z} = J_Z g_γ`: the matrix `g_γ` carries the complex structure of
`γ Z` to the complex structure of `Z`. -/
theorem periodAction_mul_complexStructureOf_act {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    periodAction M * complexStructureOf (act M Z) = complexStructureOf Z * periodAction M := by
  have hY : IsUnit (Z.map Complex.im).det := hZ.2.det_pos.ne'.isUnit
  have hY' : IsUnit ((act M Z).map Complex.im).det := (isSiegel_act hM hZ).2.det_pos.ne'.isUnit
  apply periodMatrix_mul_cx_injective hY
  rw [cx_mul, cx_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, periodMatrix_mul_periodAction hM hZ,
    Matrix.mul_assoc, periodMatrix_mul_complexStructureOf hY',
    periodMatrix_mul_complexStructureOf hY, Matrix.mul_smul, Matrix.smul_mul,
    periodMatrix_mul_periodAction hM hZ]

/-- **`J_{γ Z} = h J_Z h⁻¹`** with `h = ε γ ε` and `h⁻¹ = g_γ`. -/
theorem complexStructureOf_act {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : IsSiegel Z) :
    complexStructureOf (act M Z) =
      signMatrix n * M * signMatrix n * complexStructureOf Z * periodAction M := by
  have h1 := periodAction_mul_signConj hM
  have h2 : signMatrix n * M * signMatrix n * periodAction M = 1 := mul_eq_one_comm.mp h1
  calc complexStructureOf (act M Z)
      = signMatrix n * M * signMatrix n * (periodAction M * complexStructureOf (act M Z)) := by
        rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = _ := by
        rw [periodAction_mul_complexStructureOf_act hM hZ]
        simp only [Matrix.mul_assoc]

/-- The equivariance on the Siegel upper half-space, for the action of `Sp(2n, ℝ)`. -/
theorem complexStructureOf_smul (γ : symplecticGroup n ℝ) (Z : SiegelUpperHalfSpace n) :
    periodAction γ.1 * complexStructureOf (γ • Z).1 = complexStructureOf Z.1 * periodAction γ.1 :=
  periodAction_mul_complexStructureOf_act γ.2 Z.2

end TauTrack.Siegel
