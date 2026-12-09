module

public import TauTrack.SiegelEisenstein.LagrangianHeckeSum

/-!
# The Hecke kernels of the non-split sum: modularity and convergence

`LagrangianHeckeSum` wrote the corrected `τ²` coefficient of the degree-2 Plücker series of weight
`k` as `Σ_{x ≠ 0} (k + 1)(2k − 1) x² K_{k+2, x²}(z, w)`, with
`K_{κ,n}(z, w) = Σ_{M prim, det M = n} L_M(z, w)^{−κ}` and
`L_M(z, w) = M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀ = (z, 1) · M P · (w, 1)ᵀ`, `P = !![0, 1; 1, 0]`.
This file starts the spectral side.

* `pairM_smul_right`, `pairM_smul_left`: `L_M(z, g w) (cw + d) = L_{M·PgP}(z, w)` and
  `L_M(g z, w) (cz + d) = L_{gᵀM}(z, w)` for `g ∈ SL(2, ℤ)`.
* `primMatsRight`, `primMatsLeft`: right and left multiplication by a determinant-one integral
  matrix permute the primitive matrices of determinant `n`.
* `heckeKernel_smul_right`, `heckeKernel_smul_left`: **`K_{κ,n}` is modular of weight `κ` in each
  variable**: `K(z, g w) = (cw + d)^κ K(z, w)` and `K(g z, w) = (cz + d)^κ K(z, w)`.
* `summable_heckeKernel`: **for `κ > 6` and `n = x² ≠ 0` the kernel converges absolutely**, by
  `fiberEquiv` and the lower bound `‖L_p‖ ≥ c‖p‖` on Plücker points.

In Zagier's coordinates `(a, b, c, d) = (M₁₁, M₁₀, M₀₁, M₀₀)`, `L_M = c zw + d z + a w + b` with
`ad − bc = n`, and the sum over all (not only primitive) matrices is the kernel `ω_n` of Zagier
(1977, "Modular forms whose Fourier coefficients involve zeta-functions of quadratic fields",
§5). Its spectral expansion, `ω_n = C_κ n^{1−κ} Σ_f a_f(n) f(z) f(w) / (f, f)` with
`C_κ = (−1)^{κ/2} π / (2^{κ−3}(κ − 1))`, is checked numerically at `κ = 12` in
`scripts/numerics/hecke_kernel_spectral.py`; with it the corrected `τ²` coefficient becomes
`2(k + 1)(2k − 1) C_{k+2} / (ζ(k) ζ(2k − 2)) · Σ_f L(Sym² f, 2k) f(z) f(w) / (f, f)`.

## Status (29 Nov 2026)

Done: the transformation laws, the reindexing equivalences, modularity in both variables, absolute
convergence at `n = x²`, `κ > 6`.

Open (the route is in the unpublished plan of S62, item (g⁗)):
* holomorphy and cuspidality of `K(·, w)` (holomorphy: as for `holPl`, by locally uniform bounds;
  cuspidality: `K(z, w) → 0` as `Im z → ∞`, which needs a bound uniform in `Re z`, not yet tried);
* the unfolding of `⟨f, K(·, −w̄)⟩` over `SL(2, ℤ)` cosets, and the reproducing integral
  `∫_ℍ f(z) ((w − z̄)/2i)^{−κ} y^κ dμ(z) = (4π/(κ − 1)) f(w)`, neither in Mathlib, TauCeti nor the
  corpus (octo, and grep of
  "reproducing", "Bergman", "Poincar", 29 Nov 2026); TauCeti has the Petersson product and the
  orthonormal eigenbasis (`exists_peterssonOrthonormalBasis_eigenformAwayFromLevel`);
* the Möbius step `K_{κ,n} = Σ_{d² ∣ n} μ(d) d^{−κ} ω_{n/d²}` and the Dirichlet series
  `Σ_y a_f(y²) y^{−s} = L(Sym² f, s) / ζ(2s − 2κ + 2)`, against `RankinSelberg/SymSquare`.
-/

@[expose] public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace TauTrack.Siegel
/-- The pairing `L_M(z, w) = M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀ = (z, 1) M P (w, 1)ᵀ`, `P = !![0,1;1,0]`. -/
def pairM (M : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : ℂ :=
  (M 0 1 : ℂ) * (z * w) + M 0 0 * z + M 1 1 * w + M 1 0

/-- The right action used for `w`: `M ↦ M · (P g P)`. -/
def rightMat (g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ := !![g 1 1, g 1 0; g 0 1, g 0 0]

theorem det_SL (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2; rw [Matrix.det_fin_two] at this; exact this

theorem denom_SL_ne_zero (g : SL(2, ℤ)) (w : ℍ) : (g 1 0 : ℂ) * w + g 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with h0 | h0
  · rw [h0] at h; simp at h
    have := det_SL g; rw [h0, h] at this; simp at this
  · exact (ne_of_gt w.im_pos) h0

theorem coe_smul_SL (g : SL(2, ℤ)) (w : ℍ) :
    ((g • w : ℍ) : ℂ) = ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1) := by
  rw [coe_specialLinearGroup_apply]; simp

theorem pairM_smul_right (M : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) (z : ℂ) (w : ℍ) :
    pairM M z ((g • w : ℍ) : ℂ) = pairM (M * rightMat g) z w / ((g 1 0 : ℂ) * w + g 1 1) := by
  have hj := denom_SL_ne_zero g w
  have hu : ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1) * ((g 1 0 : ℂ) * w + g 1 1) =
      (g 0 0 : ℂ) * w + g 0 1 := div_mul_cancel₀ _ hj
  rw [coe_smul_SL, eq_div_iff hj]
  simp only [pairM, rightMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  linear_combination ((M 0 1 : ℂ) * z + M 1 1) * hu

theorem pairM_smul_left (M : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) (z : ℍ) (w : ℂ) :
    pairM M ((g • z : ℍ) : ℂ) w = pairM ((g : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M) z w /
      ((g 1 0 : ℂ) * z + g 1 1) := by
  have hj := denom_SL_ne_zero g z
  have hu : ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) * ((g 1 0 : ℂ) * z + g 1 1) =
      (g 0 0 : ℂ) * z + g 0 1 := div_mul_cancel₀ _ hj
  rw [coe_smul_SL, eq_div_iff hj]
  simp only [pairM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  push_cast
  linear_combination ((M 0 1 : ℂ) * w + M 0 0) * hu

/-- Divisibility of every entry passes to products. -/
theorem isPrimMat_of_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (h : IsPrimMat (A * B)) : IsPrimMat A ∧
    IsPrimMat B := by
  constructor
  · intro p hp ⟨h1, h2, h3, h4⟩
    refine h p hp ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨dvd_add (h1.mul_right _) (h2.mul_right _), dvd_add (h1.mul_right _) (h2.mul_right _),
      dvd_add (h3.mul_right _) (h4.mul_right _), dvd_add (h3.mul_right _) (h4.mul_right _)⟩
  · intro p hp ⟨h1, h2, h3, h4⟩
    refine h p hp ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨dvd_add (h1.mul_left _) (h3.mul_left _), dvd_add (h2.mul_left _) (h4.mul_left _),
      dvd_add (h1.mul_left _) (h3.mul_left _), dvd_add (h2.mul_left _) (h4.mul_left _)⟩

theorem det_eq_one_of_mul {N N' : Matrix (Fin 2) (Fin 2) ℤ} (h : N * N' = 1) (hN : 0 < N.det) :
    N.det = 1 := by
  have := congrArg det h; rw [det_mul, det_one] at this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h1 | h1 <;> omega

theorem mul_mem_primMats {n : ℤ} {M N N' : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = n ∧ IsPrimMat M)
    (h : N * N' = 1) (hN : N.det = 1) : (M * N).det = n ∧ IsPrimMat (M * N) :=
  ⟨by rw [det_mul, hM.1, hN, mul_one],
    (isPrimMat_of_mul (A := M * N) (B := N') (by rw [mul_assoc, h, mul_one]; exact hM.2)).1⟩

theorem mul_mem_primMats_left {n : ℤ} {M N N' : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = n ∧ IsPrimMat M)
    (h : N' * N = 1) (hN : N.det = 1) : (N * M).det = n ∧ IsPrimMat (N * M) :=
  ⟨by rw [det_mul, hM.1, hN, one_mul],
    (isPrimMat_of_mul (A := N') (B := N * M) (by rw [← mul_assoc, h, one_mul]; exact hM.2)).2⟩

/-- An integral matrix of determinant `1` permutes the primitive matrices of determinant `n` from
the right. -/
def primMatsRight (n : ℤ) {N N' : Matrix (Fin 2) (Fin 2) ℤ} (h : N * N' = 1) (h' : N' * N = 1)
    (hN : N.det = 1) (hN' : N'.det = 1) : primMats n ≃ primMats n where
  toFun M := ⟨M.1 * N, mul_mem_primMats M.2 h hN⟩
  invFun M := ⟨M.1 * N', mul_mem_primMats M.2 h' hN'⟩
  left_inv M := Subtype.ext (by simp [mul_assoc, h])
  right_inv M := Subtype.ext (by simp [mul_assoc, h'])

/-- The same from the left. -/
def primMatsLeft (n : ℤ) {N N' : Matrix (Fin 2) (Fin 2) ℤ} (h : N * N' = 1) (h' : N' * N = 1)
    (hN : N.det = 1) (hN' : N'.det = 1) : primMats n ≃ primMats n where
  toFun M := ⟨N * M.1, mul_mem_primMats_left M.2 h' hN⟩
  invFun M := ⟨N' * M.1, mul_mem_primMats_left M.2 h hN'⟩
  left_inv M := Subtype.ext (by simp [← mul_assoc, h'])
  right_inv M := Subtype.ext (by simp [← mul_assoc, h])

theorem rightMat_mul (g h : SL(2, ℤ)) : rightMat g * rightMat h = rightMat (g * h) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rightMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul] <;> ring

theorem rightMat_one : rightMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rightMat]

theorem det_rightMat (g : SL(2, ℤ)) : (rightMat g).det = 1 := by
  rw [rightMat, Matrix.det_fin_two_of]; linarith [det_SL g]

theorem rightMat_inv (g : SL(2, ℤ)) : rightMat g * rightMat g⁻¹ = 1 := by
  rw [rightMat_mul, mul_inv_cancel, rightMat_one]

theorem rightMat_inv' (g : SL(2, ℤ)) : rightMat g⁻¹ * rightMat g = 1 := by
  rw [rightMat_mul, inv_mul_cancel, rightMat_one]

theorem transpose_inv (g : SL(2, ℤ)) :
    (g : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]

theorem transpose_inv' (g : SL(2, ℤ)) :
    ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]

theorem div_zpow_neg (a j : ℂ) (κ : ℕ) : (a / j) ^ (-(κ : ℤ)) = j ^ κ * a ^ (-(κ : ℤ)) := by
  rw [div_eq_mul_inv, mul_zpow, _root_.inv_zpow', neg_neg, zpow_natCast, mul_comm]

theorem heckeKernel_eq (κ : ℕ) (n : ℤ) (z w : ℂ) :
    heckeKernel κ n z w = ∑' M : primMats n, pairM M.1 z w ^ (-(κ : ℤ)) := rfl

/-- **The Hecke kernel is modular of weight `κ` in `w`**: `K(z, g w) = (cw + d)^κ K(z, w)` for
`g ∈ SL(2, ℤ)`, by reindexing `M ↦ M · (P g P)`. -/
theorem heckeKernel_smul_right (κ : ℕ) (n : ℤ) (z : ℂ) (g : SL(2, ℤ)) (w : ℍ) :
    heckeKernel κ n z (g • w : ℍ) = ((g 1 0 : ℂ) * w + g 1 1) ^ κ * heckeKernel κ n z w := by
  let e := primMatsRight n (rightMat_inv g) (rightMat_inv' g) (det_rightMat g) (det_rightMat g⁻¹)
  rw [heckeKernel_eq, heckeKernel_eq, ← e.symm.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  rw [pairM_smul_right, div_zpow_neg]
  congr 3
  show M.1 * rightMat g⁻¹ * rightMat g = M.1
  rw [mul_assoc, rightMat_inv', mul_one]

/-- **The Hecke kernel is modular of weight `κ` in `z`**, by reindexing `M ↦ gᵀ M`. -/
theorem heckeKernel_smul_left (κ : ℕ) (n : ℤ) (g : SL(2, ℤ)) (z : ℍ) (w : ℂ) :
    heckeKernel κ n (g • z : ℍ) w = ((g 1 0 : ℂ) * z + g 1 1) ^ κ * heckeKernel κ n z w := by
  let e := primMatsLeft n (transpose_inv g) (transpose_inv' g)
    (by rw [det_transpose]; exact g.2) (by rw [det_transpose]; exact (g⁻¹).2)
  rw [heckeKernel_eq, heckeKernel_eq, ← e.symm.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  rw [pairM_smul_left, div_zpow_neg]
  congr 3
  show (g : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * M.1) = M.1
  rw [← mul_assoc, transpose_inv, one_mul]

/-- **The Hecke kernel converges absolutely** for `κ > 6` and `n = x²`, `x ≠ 0`, by the fibre
bijection with the Plücker points over `x`. -/
theorem summable_heckeKernel {κ : ℕ} (hκ : 6 < κ) {x : ℤ} (hx : x ≠ 0) (z w : ℍ) :
    Summable fun M : primMats (x ^ 2) ↦ ‖pairM M.1 z w ^ (-(κ : ℤ))‖ := by
  obtain ⟨c, hc, hlow⟩ := exists_lower_Lfun z w
  have hP : Summable fun p : pluckerSet 2 ↦ ‖Lfun p.1 z 0 w ^ (-(κ : ℤ))‖ := by
    refine (summable_bound hκ c).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hl := hlow p.1 p.2
    have hN := castv_ne_zero p.2 (diagZ z w)
    have hpos : 0 < c * ‖castv p.1‖ := mul_pos hc hN
    rw [norm_zpow, _root_.zpow_neg, zpow_natCast, Real.rpow_neg hN.le, Real.rpow_natCast, ← mul_inv,
      ← mul_pow]
    exact inv_anti₀ (pow_pos hpos κ) (pow_le_pow_left₀ hpos.le hl κ)
  have hF : Summable fun p : {p : pluckerSet 2 // qx p.1 = x} ↦ ‖Lfun p.1.1 z 0 w ^ (-(κ : ℤ))‖ :=
    hP.subtype fun p : pluckerSet 2 ↦ qx p.1 = x
  rw [← (fiberEquiv hx).summable_iff]
  refine hF.congr fun p ↦ ?_
  simp only [Function.comp_apply, fiberEquiv]
  rw [Lfun_heckeMp]
  rfl

end TauTrack.Siegel
