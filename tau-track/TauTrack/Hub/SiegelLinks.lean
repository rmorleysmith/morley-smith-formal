module

public import TauTrack.Hub.SiegelCayley

/-!
# Link-ups of the genus-`g` Cayley frame

Continuing `SiegelCayley` (`P̃ = (A + D) + i(B − C)`, `Q̃ = (A − D) − i(B + C)`, `E = Q̃Q̃ᴴ`):

* **Hecke multipliers.** `mul_J_mul_transpose_iff`, `cayley_relations_iff_mul`: `P̃P̃ᴴ − Q̃Q̃ᴴ = 4m` and
  `P̃Q̃ᵀ = Q̃P̃ᵀ` hold exactly when `MJMᵀ = mJ`, the similitudes of multiplier `m` (Hecke double cosets).
  `liouville_frame`: Liouville's map `(u, v) ↦ (u − v, u + v)` of `LiouvilleTwelve` is the genus-one
  frame of multiplier `2` with `Q̃ = 0` and `P̃ = 2(1 − i)`: multiplication by a Gaussian prime above `2`.
* **Cartan projection.** `energy_eq_gram`: for `M ∈ Sp(2g, ℤ)` with Gram matrix `S = MMᵀ`,
  `E = (S₁₁ + S₂₂ − 2) + i(S₁₂ − S₂₁)`. `gram_mul_J_gram`: `S · (J S Jᵀ) = 1`, so `J S Jᵀ = S⁻¹`, and
  `gram_add_inv`: `S + S⁻¹ = (X, Y; −Y, X)` with `E + 2 = X + iY`. Hence the eigenvalues of `E` are
  `λ + λ⁻¹ − 2 = 4 sinh² t` over the eigenvalues `λ = e^{2t}` of `S`: `E` is the vector-valued
  distance from `iI_g` to `M(iI_g)`.
* **The stabiliser.** `stabiliser_iff`: `M ∈ Sp(2g, ℤ)` has `Q̃ = 0` exactly when
  `M = (X Y; −Y X)` with `U = X + iY` unitary over `ℤ[i]` (`UUᴴ = 1`): `Sp(2g, ℤ) ∩ U(g) = U_g(ℤ[i])`.
* **Invariance.** `Qt_mul_unitary`, `energy_mul_unitary`: `Q̃(MU) = Q̃(M)Ū` and `E(MU) = E(M)`, so `E`
  is a function of the point `M(iI_g)`. `Qt_unitary_mul`, `energy_unitary_mul`: `E(UM) = U E(M) Uᴴ`.
* `energy_isHermitian`, `Pt_Pt_eq`: `E` is Hermitian and `P̃P̃ᴴ = 4 + E`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mk_one : (1 : Matrix n n GaussianInt) = mk 1 0 := by
  ext i j <;> by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem mk_zero : (0 : Matrix n n GaussianInt) = mk 0 0 := by
  ext i j <;> rfl

theorem mk_intSmul_one (c : ℤ) : (c : GaussianInt) • (1 : Matrix n n GaussianInt) = mk (c • 1) 0 := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
  · simp only [Matrix.smul_apply, Matrix.one_apply, mk_apply, smul_eq_mul]
    split_ifs <;> simp

/-! ### Hecke multipliers -/

/-- Block form of `MJMᵀ = mJ` (`J = (0, −1; 1, 0)`). -/
theorem mul_J_mul_transpose_iff (A B C D : Matrix n n ℤ) (m : ℤ) :
    fromBlocks A B C D * Matrix.J n ℤ * (fromBlocks A B C D)ᵀ = m • Matrix.J n ℤ ↔
      (A * Dᵀ - B * Cᵀ = m • 1 ∧ A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ) := by
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul,
    mul_zero, mul_one, zero_add, add_zero, mul_neg, smul_zero, smul_neg, fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← neg_inj, ← h2]; noncomm_ring
    · exact (eq_of_sub_eq_zero (by rw [← h1]; noncomm_ring)).symm
    · exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← h4]; noncomm_ring)
  · rintro ⟨hX, hu, hv⟩
    have hXt : D * Aᵀ - C * Bᵀ = m • 1 := by
      have := congrArg transpose hX
      simpa [transpose_sub, transpose_mul, transpose_smul, transpose_one] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [neg_mul, hu]; abel
    · rw [← hX]; noncomm_ring
    · rw [← hXt]; noncomm_ring
    · rw [neg_mul, hv]; abel

theorem two_smul_aux_mul (X : Matrix n n ℤ) (m : ℤ) :
    ((2 : ℤ) • X + (2 : ℤ) • Xᵀ = (4 * m) • 1 ∧ (2 : ℤ) • Xᵀ - (2 : ℤ) • X = 0) ↔ X = m • 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    ext i j
    have a := congrFun (congrFun h1 i) j
    have b := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
      Matrix.zero_apply, Matrix.one_apply] at a b ⊢
    split_ifs at a ⊢ <;> omega
  · rintro rfl
    refine ⟨?_, by simp [transpose_smul]⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, transpose_smul, transpose_one,
      Matrix.one_apply]
    split_ifs <;> ring

/-- **The Cayley relations with multiplier `m`.** -/
theorem cayley_relations_iff_mul (A B C D : Matrix n n ℤ) (m : ℤ) :
    (Pt A B C D * (Pt A B C D)ᴴ - Qt A B C D * (Qt A B C D)ᴴ = ((4 * m : ℤ) : GaussianInt) • 1 ∧
        Pt A B C D * (Qt A B C D)ᵀ = Qt A B C D * (Pt A B C D)ᵀ) ↔
      fromBlocks A B C D * Matrix.J n ℤ * (fromBlocks A B C D)ᵀ = m • Matrix.J n ℤ := by
  have hT : D * Aᵀ - C * Bᵀ = (A * Dᵀ - B * Cᵀ)ᵀ := by
    simp [transpose_sub, transpose_mul]
  rw [mul_J_mul_transpose_iff, ← sub_eq_zero (a := Pt A B C D * _), Pt_Pt_sub_Qt_Qt, Pt_Qt_sub_Qt_Pt,
    mk_intSmul_one, mk_zero, mk_inj, mk_inj, hT]
  have e1 := two_smul_aux_mul (A * Dᵀ - B * Cᵀ) m
  have e2 := two_smul_aux' (B * Aᵀ - A * Bᵀ) (C * Dᵀ - D * Cᵀ)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨u, v⟩ := e2.1 ⟨h2, h4⟩
    exact ⟨e1.1 ⟨h1, h3⟩, (sub_eq_zero.1 u).symm, sub_eq_zero.1 v⟩
  · rintro ⟨hX, hu, hv⟩
    obtain ⟨a, b⟩ := e1.2 hX
    obtain ⟨c, d⟩ := e2.2 ⟨sub_eq_zero.2 hu.symm, sub_eq_zero.2 hv⟩
    exact ⟨⟨a, c⟩, b, d⟩

/-- **Liouville's map is a multiplier-2 frame of energy zero.** `(u, v) ↦ (u − v, u + v)`, i.e.
`(1 −1; 1 1)` in genus one, has multiplier `2`, `Q̃ = 0` and `P̃ = 2(1 − i)`. -/
theorem liouville_frame :
    fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) (-1) 1 1 * Matrix.J (Fin 1) ℤ *
        (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) (-1) 1 1)ᵀ = (2 : ℤ) • Matrix.J (Fin 1) ℤ ∧
      Pt (1 : Matrix (Fin 1) (Fin 1) ℤ) (-1) 1 1 = (⟨2, -2⟩ : GaussianInt) • 1 ∧
      Qt (1 : Matrix (Fin 1) (Fin 1) ℤ) (-1) 1 1 = 0 := by
  refine ⟨(mul_J_mul_transpose_iff _ _ _ _ 2).2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp
  · simp
  · simp
  · refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;> fin_cases i <;> fin_cases j <;>
      simp [Pt, Matrix.smul_apply] <;> norm_num
  · refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp [Qt]

/-! ### The energy matrix as the Gram matrix: the Cartan projection -/

/-- **`E = (S₁₁ + S₂₂ − 2) + i(S₁₂ − S₂₁)`** with `S = MMᵀ`. -/
theorem energy_eq_gram (A B C D : Matrix n n ℤ) (hX : A * Dᵀ - B * Cᵀ = 1)
    (hu : A * Bᵀ = B * Aᵀ) (hv : C * Dᵀ = D * Cᵀ) :
    Qt A B C D * (Qt A B C D)ᴴ =
      mk ((A * Aᵀ + B * Bᵀ) + (C * Cᵀ + D * Dᵀ) - 2) ((A * Cᵀ + B * Dᵀ) - (C * Aᵀ + D * Bᵀ)) := by
  have hXt : D * Aᵀ - C * Bᵀ = 1 := by
    have := congrArg transpose hX
    simpa [transpose_sub, transpose_mul] using this
  rw [Qt, mk_conjTranspose, mk_mul, mk_inj, ← one_add_one_eq_two]
  simp only [transpose_add, transpose_sub, transpose_neg]
  constructor
  · rw [← sub_eq_zero]
    have : (A - D) * (Aᵀ - Dᵀ) - -(B + C) * -(-(Bᵀ + Cᵀ)) -
        ((A * Aᵀ + B * Bᵀ) + (C * Cᵀ + D * Dᵀ) - (1 + 1)) =
        -((A * Dᵀ - B * Cᵀ) - 1) - ((D * Aᵀ - C * Bᵀ) - 1) := by noncomm_ring
    rw [this, hX, hXt]; simp
  · rw [← sub_eq_zero]
    have : (A - D) * -(-(Bᵀ + Cᵀ)) + -(B + C) * (Aᵀ - Dᵀ) -
        ((A * Cᵀ + B * Dᵀ) - (C * Aᵀ + D * Bᵀ)) = (A * Bᵀ - B * Aᵀ) + (C * Dᵀ - D * Cᵀ) := by
      noncomm_ring
    rw [this, hu, hv]; simp

/-- The Gram matrix in blocks. -/
theorem gram_fromBlocks (A B C D : Matrix n n ℤ) :
    fromBlocks A B C D * (fromBlocks A B C D)ᵀ =
      fromBlocks (A * Aᵀ + B * Bᵀ) (A * Cᵀ + B * Dᵀ) (C * Aᵀ + D * Bᵀ) (C * Cᵀ + D * Dᵀ) := by
  rw [fromBlocks_transpose, fromBlocks_multiply]

/-- **`J S Jᵀ = S⁻¹`** for the Gram matrix `S = MMᵀ` of a symplectic `M`. -/
theorem gram_mul_J_gram {M : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hM : M ∈ symplecticGroup n ℤ) :
    (M * Mᵀ) * (Matrix.J n ℤ * (M * Mᵀ) * (Matrix.J n ℤ)ᵀ) = 1 := by
  have h1 : Mᵀ * Matrix.J n ℤ * M = Matrix.J n ℤ := SymplecticGroup.mem_iff'.1 hM
  have h2 : M * Matrix.J n ℤ * Mᵀ = Matrix.J n ℤ := SymplecticGroup.mem_iff.1 hM
  have hJ : Matrix.J n ℤ * (Matrix.J n ℤ)ᵀ = 1 := by
    rw [Matrix.J_transpose, mul_neg, Matrix.J_squared, neg_neg]
  calc (M * Mᵀ) * (Matrix.J n ℤ * (M * Mᵀ) * (Matrix.J n ℤ)ᵀ)
      = M * (Mᵀ * Matrix.J n ℤ * M) * Mᵀ * (Matrix.J n ℤ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, h2, hJ]

/-- **`S + S⁻¹ = (X, Y; −Y, X)`** with `X = S₁₁ + S₂₂`, `Y = S₁₂ − S₂₁`; by `energy_eq_gram`,
`E + 2 = X + iY`. -/
theorem gram_add_inv (A B C D : Matrix n n ℤ) :
    fromBlocks A B C D * (fromBlocks A B C D)ᵀ +
        Matrix.J n ℤ * (fromBlocks A B C D * (fromBlocks A B C D)ᵀ) *
          (Matrix.J n ℤ)ᵀ =
      fromBlocks ((A * Aᵀ + B * Bᵀ) + (C * Cᵀ + D * Dᵀ)) ((A * Cᵀ + B * Dᵀ) - (C * Aᵀ + D * Bᵀ))
        ((C * Aᵀ + D * Bᵀ) - (A * Cᵀ + B * Dᵀ)) ((A * Aᵀ + B * Bᵀ) + (C * Cᵀ + D * Dᵀ)) := by
  rw [gram_fromBlocks, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_add]
  simp only [transpose_zero, transpose_neg, transpose_one, mul_zero, zero_mul, mul_one, one_mul,
    mul_neg, neg_mul, zero_add, add_zero, neg_zero, neg_neg]
  congr 1; abel

/-! ### The stabiliser of `iI_g` -/

/-- **`Sp(2g, ℤ) ∩ U(g) = U_g(ℤ[i])`.** `M ∈ Sp(2g, ℤ)` has `Q̃ = 0` exactly when `M = (X Y; −Y X)` with
`X + iY` unitary. -/
theorem stabiliser_iff (A B C D : Matrix n n ℤ) :
    (fromBlocks A B C D ∈ symplecticGroup n ℤ ∧ Qt A B C D = 0) ↔
      (D = A ∧ C = -B ∧ mk A B * (mk A B)ᴴ = 1) := by
  rw [mem_symplecticGroup_iff, Qt, mk_zero, mk_inj, mk_conjTranspose, mk_mul, mk_one, mk_inj]
  constructor
  · rintro ⟨⟨hX, hu, -⟩, hq1, hq2⟩
    have hD : D = A := (sub_eq_zero.1 hq1).symm
    have hC : C = -B := by rw [neg_eq_zero] at hq2; exact eq_neg_of_add_eq_zero_right hq2
    rw [hD, hC] at hX
    refine ⟨hD, hC, by simpa [transpose_neg] using hX, ?_⟩
    rw [mul_neg, hu]; abel
  · rintro ⟨hD, hC, h1, h2⟩
    have hAB : A * Bᵀ = B * Aᵀ := by
      rw [mul_neg] at h2; exact (neg_add_eq_zero.1 h2)
    subst hD hC
    refine ⟨⟨by simpa [transpose_neg] using h1, hAB, ?_⟩, by simp, by simp⟩
    simp only [transpose_neg, neg_mul, mul_neg, hAB]

/-! ### Invariance of the energy -/

/-- **Right action of the stabiliser.** With `k = (X Y; −Y X)`, `Q̃(Mk) = Q̃(M)·Ū`. -/
theorem Qt_mul_unitary (A B C D X Y : Matrix n n ℤ) :
    Qt (A * X + B * -Y) (A * Y + B * X) (C * X + D * -Y) (C * Y + D * X) =
      Qt A B C D * (mk X Y).map star := by
  rw [Qt, Qt, mk_map_star, mk_mul, mk_inj]
  constructor <;> noncomm_ring

/-- **The energy is a function of the point `M(iI_g)`.** `E(Mk) = E(M)` for `k` in the stabiliser. -/
theorem energy_mul_unitary (A B C D X Y : Matrix n n ℤ) (hU : mk X Y * (mk X Y)ᴴ = 1) :
    Qt (A * X + B * -Y) (A * Y + B * X) (C * X + D * -Y) (C * Y + D * X) *
        (Qt (A * X + B * -Y) (A * Y + B * X) (C * X + D * -Y) (C * Y + D * X))ᴴ =
      Qt A B C D * (Qt A B C D)ᴴ := by
  have hbar : (mk X Y).map star * ((mk X Y).map star)ᴴ = 1 := by
    rw [mk_conjTranspose, mk_mul, mk_one, mk_inj] at hU
    rw [mk_map_star, mk_conjTranspose, mk_mul, mk_one, mk_inj]
    obtain ⟨h1, h2⟩ := hU
    simp only [transpose_neg, mul_neg, neg_mul, neg_neg, sub_neg_eq_add] at h1 h2 ⊢
    constructor
    · exact h1
    · rw [← neg_eq_zero, ← h2]; abel
  rw [Qt_mul_unitary, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((mk X Y).map star),
    hbar, Matrix.one_mul]

/-- **Left action of the stabiliser.** With `k = (X Y; −Y X)`, `Q̃(kM) = U·Q̃(M)`. -/
theorem Qt_unitary_mul (A B C D X Y : Matrix n n ℤ) :
    Qt (X * A + Y * C) (X * B + Y * D) (-Y * A + X * C) (-Y * B + X * D) = mk X Y * Qt A B C D := by
  rw [Qt, Qt, mk_mul, mk_inj]
  constructor <;> noncomm_ring

/-- `E(kM) = U E(M) Uᴴ`. -/
theorem energy_unitary_mul (A B C D X Y : Matrix n n ℤ) :
    Qt (X * A + Y * C) (X * B + Y * D) (-Y * A + X * C) (-Y * B + X * D) *
        (Qt (X * A + Y * C) (X * B + Y * D) (-Y * A + X * C) (-Y * B + X * D))ᴴ =
      mk X Y * (Qt A B C D * (Qt A B C D)ᴴ) * (mk X Y)ᴴ := by
  rw [Qt_unitary_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The energy matrix is Hermitian. -/
theorem energy_isHermitian (A B C D : Matrix n n ℤ) : (Qt A B C D * (Qt A B C D)ᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- `P̃P̃ᴴ = 4 + E` on `Sp(2g, ℤ)`. -/
theorem Pt_Pt_eq (A B C D : Matrix n n ℤ) (h : fromBlocks A B C D ∈ symplecticGroup n ℤ) :
    Pt A B C D * (Pt A B C D)ᴴ = 4 + Qt A B C D * (Qt A B C D)ᴴ := by
  rw [mem_symplecticGroup_iff, ← cayley_relations_iff] at h
  rw [← h.1]; abel

end TauTrack.Hub.SiegelCayley
