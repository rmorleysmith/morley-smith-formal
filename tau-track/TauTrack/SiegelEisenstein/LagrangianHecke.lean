module

public import TauTrack.SiegelEisenstein.LagrangianNonSplitSum
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors

/-!
# The non-split Lagrangians grouped by Hecke double coset

A non-split Lagrangian of `ℤ⁴ = ℤ² ⊕ ℤ²` has `x = p₀₂ ≠ 0` and a Hecke matrix
`M = (b a; d c)` of determinant `x²` (`heckeM`, `det_heckeM`). Here the non-split part of the
genus-two orbit sum at `diag(z, w)` is sorted by `x`, and each `x` is one double coset.

* `rowPair_eq`: `A Dᵀ − B Cᵀ = 1` for `γ = (A B; C D) ∈ Sp(4, ℤ)`; `bezout_poly`, `exists_bezout`:
  **the Plücker point of a Lagrangian bottom row is primitive** (Cauchy–Binet on
  `det(A Dᵀ − B Cᵀ) = 1`).
* `isUnit_of_dvd_heckeM`, `heckeM_prim`: **the Hecke matrix is primitive** (a common divisor `e`
  of `a, b, c, d` has `e² ∣ x²`, so it divides every Plücker coordinate).
* `plX_mul_splitSp`: **equivariance**: `γ ↦ γ · (γ₁, γ₂)` fixes `x` and sends
  `M ↦ γ₁ᵀ M (S γ₂ S)`; `heckeM_mul_swap`: every `A M B` is reached.
* `plucker_ext`, `plucker_eq_of_heckeM_eq`: `(x, M)` determines the Plücker point.
* `exists_SL_mul_diag_mul`: a primitive integral matrix of determinant `n > 0` is
  `A · diag(1, n) · B`, `A, B ∈ SL(2, ℤ)` (TauCeti's
  `HeckeRing.GL2.mem_doubleCoset_natDiagGL_of_primitive`, Shimura 3.32–3.33, at level 1).
* `nonsplit_orbit`: **the non-split Lagrangians with a given `x ≠ 0` form one
  `SL(2, ℤ) × SL(2, ℤ)`-orbit**; `gammaX`, `gammaX_coords`: it contains
  `γ_x = (0 −1; 1 S)`, `S = (0 x; x 0)`, with `M = (0 1; −x² 0)`.
* `heckeM_surj`: **their Hecke matrices are exactly the primitive matrices of determinant `x²`**,
  the double coset `SL(2, ℤ) diag(1, x²) SL(2, ℤ)`.
* `Lfun_plucker_heckeM`: `⟨p, π(diag(z, w))⟩ = M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀`.

So the non-split part of `hasSum_heat` is
`(k + 1)(2k − 1) Σ_{x ≠ 0} x² Σ_{M prim, det M = x²} (M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀)^{−k−2}`:
for each `x`, a sum over the primitive Hecke double coset of degree `x²`. This has the shape of the
classical holomorphic kernel of a Hecke operator, whose Petersson product with a cusp form `f` in
one variable gives `f | T` in the other (to be matched with the literature).

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* Not shown: the sum over Lagrangians rewritten as a sum over `x` and primitive `M` (an `Equiv`
  between `{p ∈ pluckerSet 2 | x(p) = x}` and the primitive matrices of determinant `x²`; both
  directions are here as `plucker_eq_of_heckeM_eq` and `heckeM_surj`). Easy to moderate.
* Not shown: the converse of `pt5_splitSp` (`x = 0` ⇒ split). By `heckeM_prim`, `M` is then a
  primitive rank-one matrix, an outer product of coprime vectors. Moderate.
* Not shown: the spectral side, `⟨kernel, f⟩ ∝ f | T(x²)` and `Σ λ_f(x²) x^{−s} ↔ L(Sym² f)`.
  TauCeti has the Petersson product, level-one Hecke operators and a Petersson-orthonormal
  eigenbasis (`Petersson/`, `LevelOne/Hecke.lean`, `LevelOne/Eigenbasis.lean`); the corpus has
  Rankin–Selberg and the symmetric square (`RankinSelberg/`). Hard but now within reach.
-/

@[expose] public section

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.Siegel

open DegreeOne

/-- `(A Dᵀ − B Cᵀ)_{ab}` for `γ = (A B; C D)`. -/
def rowPair (γ : symplecticGroup (Fin 2) ℤ) (a b : Fin 2) : ℤ :=
  γ.1 (Sum.inl a) (Sum.inl 0) * γ.1 (Sum.inr b) (Sum.inr 0) +
    γ.1 (Sum.inl a) (Sum.inl 1) * γ.1 (Sum.inr b) (Sum.inr 1) -
    γ.1 (Sum.inl a) (Sum.inr 0) * γ.1 (Sum.inr b) (Sum.inl 0) -
    γ.1 (Sum.inl a) (Sum.inr 1) * γ.1 (Sum.inr b) (Sum.inl 1)

/-- **`A Dᵀ − B Cᵀ = 1`**, from `γ J γᵀ = J`. -/
theorem rowPair_eq (γ : symplecticGroup (Fin 2) ℤ) (a b : Fin 2) :
    rowPair γ a b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (SymplecticGroup.mem_iff.mp γ.2) (Sum.inl a)) (Sum.inr b)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, transpose_apply,
    Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂] at h
  rw [rowPair]
  fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> linarith

/-- Cauchy–Binet for `det(A Dᵀ − B Cᵀ)`, as a polynomial identity. -/
theorem bezout_poly (A00 A01 B00 B01 A10 A11 B10 B11 C00 C01 D00 D01 C10 C11 D10 D11 : ℤ)
    (e00 : A00 * D00 + A01 * D01 - B00 * C00 - B01 * C01 = 1)
    (e11 : A10 * D10 + A11 * D11 - B10 * C10 - B11 * C11 = 1)
    (e01 : A00 * D10 + A01 * D11 - B00 * C10 - B01 * C11 = 0) :
    (B00 * B11 - B01 * B10) * (C00 * C11 - C01 * C10) +
      (A00 * B10 - B00 * A10) * (C00 * D10 - D00 * C10) +
      (A01 * B10 - B00 * A11) * (C00 * D11 - D01 * C10) +
      (A00 * B11 - B01 * A10) * (C01 * D10 - D00 * C11) +
      (A01 * B11 - B01 * A11) * (C01 * D11 - D01 * C11) +
      (A00 * A11 - A01 * A10) * (D00 * D11 - D01 * D10) = 1 := by
  linear_combination (A10 * D10 + A11 * D11 - B10 * C10 - B11 * C11) * e00 + e11 -
    (A10 * D00 + A11 * D01 - B10 * C00 - B11 * C01) * e01

/-- **The Plücker point of a Lagrangian bottom row is primitive**: an integral combination of its
coordinates is `1` (Cauchy–Binet on `det(A Dᵀ − B Cᵀ) = 1`). -/
theorem exists_bezout (γ : symplecticGroup (Fin 2) ℤ) :
    ∃ u : Fin 6 → ℤ, u 0 * pl2 γ 0 1 (by decide) + u 1 * pl2 γ 0 2 (by decide) +
      u 2 * pl2 γ 0 3 (by decide) + u 3 * pl2 γ 1 2 (by decide) +
      u 4 * pl2 γ 1 3 (by decide) + u 5 * pl2 γ 2 3 (by decide) = 1 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pl2_entries γ
  have e00 := rowPair_eq γ 0 0
  have e01 := rowPair_eq γ 0 1
  have e11 := rowPair_eq γ 1 1
  simp only [rowPair, Fin.isValue, ite_true] at e00 e11
  simp only [rowPair, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ite_false] at e01
  have := bezout_poly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e00 e11 e01
  exact ⟨![_, _, _, _, _, _], by
    rw [h01, h02, h03, h12, h13, h23]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    exact this⟩

/-- **A primitive integral matrix of determinant `n > 0` is `A · diag(1, n) · B` with
`A, B ∈ SL(2, ℤ)`** (Shimura 3.32–3.33, from TauCeti's
`HeckeRing.GL2.mem_doubleCoset_natDiagGL_of_primitive` at level 1). -/
theorem exists_SL_mul_diag_mul {M : Matrix (Fin 2) (Fin 2) ℤ} {n : ℕ} (hn : 0 < n)
    (hdet : M.det = n)
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧
      (p : ℤ) ∣ M 1 1)) :
    ∃ A B : SL(2, ℤ), M = (A : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, (n : ℤ)] * B := by
  have hdetQ : (M.map (Int.cast : ℤ → ℚ)).det = (n : ℚ) := by
    have := (Int.castRingHom ℚ).map_det M
    rw [RingHom.mapMatrix_apply] at this
    rw [show M.map (Int.cast : ℤ → ℚ) = M.map (Int.castRingHom ℚ) from rfl, ← this, hdet]
    simp
  set x : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero (M.map (Int.cast : ℤ → ℚ))
    (by rw [hdetQ]; exact_mod_cast hn.ne')
  have hx : (x : Matrix (Fin 2) (Fin 2) ℚ) = M.map (Int.cast : ℤ → ℚ) := rfl
  have hmem := HeckeRing.GL2.mem_doubleCoset_natDiagGL_of_primitive 1 n x M hx
    (one_dvd _) (Int.gcd_one_right _) (by rw [hx, hdetQ]) hprim
  obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  obtain ⟨α, -, rfl⟩ := Subgroup.mem_map.mp ha
  obtain ⟨β, -, rfl⟩ := Subgroup.mem_map.mp hb
  refine ⟨α, β, ?_⟩
  have h := congrArg (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ)) hab
  simp only [Units.val_mul, hx, Matrix.SpecialLinearGroup.mapGL_coe_matrix] at h
  rw [HeckeRing.GLn.natDiagGL_coe _ _ (by intro i; fin_cases i <;> simp [hn])] at h
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  show M.map (Int.cast : ℤ → ℚ) = ((α : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, (n : ℤ)] * β).map Int.cast
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal, algebraMap_int_eq,
      SpecialLinearGroup.map_apply_coe]
  
/-! ## The Hecke matrix of a Lagrangian -/

/-- The Hecke matrix `(b a; d c)` of a Lagrangian: `det = x²`. -/
noncomputable def heckeM (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![plB γ, plA γ; plD γ, plC γ]

theorem det_heckeM (γ : symplecticGroup (Fin 2) ℤ) : (heckeM γ).det = plX γ ^ 2 := by
  rw [heckeM, det_fin_two_of]; linarith [plA_mul_plD_sub γ]

/-- **The Hecke matrix is primitive**: a common divisor of `a, b, c, d` is a unit. Its square
divides `ad − bc = −x²`, so it divides `x`, and then all six Plücker coordinates (`exists_bezout`). -/
theorem isUnit_of_dvd_heckeM (γ : symplecticGroup (Fin 2) ℤ) {e : ℤ} (ha : e ∣ plA γ)
    (hb : e ∣ plB γ) (hc : e ∣ plC γ) (hd : e ∣ plD γ) : IsUnit e := by
  have hx : e ∣ plX γ := by
    have h2 : e ^ 2 ∣ plX γ ^ 2 := by
      have : e ^ 2 ∣ plA γ * plD γ - plB γ * plC γ := by
        rw [sq]; exact dvd_sub (mul_dvd_mul ha hd) (mul_dvd_mul hb hc)
      rw [plA_mul_plD_sub, dvd_neg] at this; exact this
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp h2
  have h13 : pl2 γ 1 3 (by decide) = -plX γ := by
    have := pl2_isotropic γ; rw [plX]; linarith
  obtain ⟨u, hu⟩ := exists_bezout γ
  apply isUnit_of_dvd_one
  rw [← hu]
  have hc' : e ∣ pl2 γ 1 2 (by decide) := by
    have : pl2 γ 1 2 (by decide) = -plC γ := by rw [plC]; ring
    rw [this]; exact dvd_neg.mpr hc
  rw [h13]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right ha _)
    (dvd_mul_of_dvd_right hx _)) (dvd_mul_of_dvd_right hb _)) (dvd_mul_of_dvd_right hc' _))
    (dvd_mul_of_dvd_right (dvd_neg.mpr hx) _)) (dvd_mul_of_dvd_right hd _)

theorem heckeM_prim (γ : symplecticGroup (Fin 2) ℤ) (p : ℕ) (hp : p.Prime) :
    ¬((p : ℤ) ∣ heckeM γ 0 0 ∧ (p : ℤ) ∣ heckeM γ 0 1 ∧ (p : ℤ) ∣ heckeM γ 1 0 ∧
      (p : ℤ) ∣ heckeM γ 1 1) := by
  rintro ⟨h1, h2, h3, h4⟩
  simp only [heckeM, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Fin.isValue] at h1 h2 h3 h4
  have := isUnit_of_dvd_heckeM γ h2 h1 h4 h3
  rw [Int.isUnit_iff] at this
  rcases this with h | h <;> [exact hp.one_lt.ne' (by exact_mod_cast h); omega]

/-! ## Equivariance under `SL(2, ℤ) × SL(2, ℤ)` -/

theorem splitSp_entries (γ₁ γ₂ : SL(2, ℤ)) (i k : Fin 2) :
    (splitSp γ₁ γ₂).1 (Sum.inl i) (Sum.inl k) = (if i = k then ![γ₁ 0 0, γ₂ 0 0] i else 0) ∧
    (splitSp γ₁ γ₂).1 (Sum.inl i) (Sum.inr k) = (if i = k then ![γ₁ 0 1, γ₂ 0 1] i else 0) ∧
    (splitSp γ₁ γ₂).1 (Sum.inr i) (Sum.inl k) = (if i = k then ![γ₁ 1 0, γ₂ 1 0] i else 0) ∧
    (splitSp γ₁ γ₂).1 (Sum.inr i) (Sum.inr k) = (if i = k then ![γ₁ 1 1, γ₂ 1 1] i else 0) := by
  simp [splitSp, diagonal_apply]

/-- **Equivariance**: right multiplication by `(γ₁, γ₂)` fixes `x` and moves the Hecke matrix by
`M ↦ γ₁ᵀ M (S γ₂ S)`, `S = (0 1; 1 0)`. -/
theorem plX_mul_splitSp (γ : symplecticGroup (Fin 2) ℤ) (γ₁ γ₂ : SL(2, ℤ)) :
    plX (γ * splitSp γ₁ γ₂) = plX γ ∧
    heckeM (γ * splitSp γ₁ γ₂) = (γ₁ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * heckeM γ *
      !![γ₂ 1 1, γ₂ 1 0; γ₂ 0 1, γ₂ 0 0] := by
  have d1 : γ₁ 0 0 * γ₁ 1 1 - γ₁ 0 1 * γ₁ 1 0 = 1 := by
    have := γ₁.det_coe; rw [det_fin_two] at this; exact this
  have d2 : γ₂ 0 0 * γ₂ 1 1 - γ₂ 0 1 * γ₂ 1 0 = 1 := by
    have := γ₂.det_coe; rw [det_fin_two] at this; exact this
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pl2_entries (γ * splitSp γ₁ γ₂)
  obtain ⟨g01, g02, g03, g12, g13, g23⟩ := pl2_entries γ
  have hm : ∀ r k, (γ * splitSp γ₁ γ₂).1 r k = ∑ l, γ.1 r l * (splitSp γ₁ γ₂).1 l k := fun r k ↦
    show (γ.1 * (splitSp γ₁ γ₂).1) r k = _ from Matrix.mul_apply
  simp only [hm, Fintype.sum_sum_type, Fin.sum_univ_two, splitSp_entries] at h01 h02 h03 h12 h13 h23
  simp only [Fin.isValue, ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ite_false, mul_zero, add_zero, zero_add, cons_val_zero, cons_val_one] at h01 h02 h03 h12 h13 h23
  refine ⟨?_, ?_⟩
  · rw [plX, h02, plX, g02]
    linear_combination (γ.1 (Sum.inr 0) (Sum.inl 0) * γ.1 (Sum.inr 1) (Sum.inr 0) -
      γ.1 (Sum.inr 0) (Sum.inr 0) * γ.1 (Sum.inr 1) (Sum.inl 0)) * d1
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [heckeM, plA, plB, plC, plD, h01, h03, h12, h23, g01, g03, g12, g23,
        Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, of_apply, cons_val', cons_val_zero,
        cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.zero_eta,
        Fin.mk_one]
      ring

/-! ## The coordinates determine the Plücker point -/

theorem plucker_ext {γ γ' : symplecticGroup (Fin 2) ℤ}
    (h : ∀ i j : Fin 4, ∀ hij : i < j, pl2 γ i j hij.ne = pl2 γ' i j hij.ne) :
    plucker γ.1 = plucker γ'.1 := by
  funext J
  obtain ⟨i, j, hij, hJ⟩ := Finset.card_eq_two.mp J.2
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rw [show J = ⟨{i, j}, Finset.card_pair hij⟩ from Subtype.ext hJ]
    exact h i j h1
  · rw [show J = ⟨{j, i}, Finset.card_pair h1.ne⟩ from Subtype.ext (hJ.trans (Finset.pair_comm i j))]
    exact h j i h1

/-- **`(x, M)` determines the Lagrangian**: equal `x` and equal Hecke matrices give equal Plücker
points. -/
theorem plucker_eq_of_heckeM_eq {γ γ' : symplecticGroup (Fin 2) ℤ} (hx : plX γ = plX γ')
    (hM : heckeM γ = heckeM γ') : plucker γ.1 = plucker γ'.1 := by
  have e := fun i j ↦ congrFun (congrFun hM i) j
  have hb : plB γ = plB γ' := by simpa [heckeM] using e 0 0
  have ha : plA γ = plA γ' := by simpa [heckeM] using e 0 1
  have hd : plD γ = plD γ' := by simpa [heckeM] using e 1 0
  have hc : plC γ = plC γ' := by simpa [heckeM] using e 1 1
  have i13 : ∀ g : symplecticGroup (Fin 2) ℤ, pl2 g 1 3 (by decide) = -plX g := fun g ↦ by
    have := pl2_isotropic g; rw [plX]; linarith
  apply plucker_ext
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact ha
  · exact hx
  · exact hb
  · have : pl2 γ 1 2 (by decide) = -plC γ := by rw [plC]; ring
    have h' : pl2 γ' 1 2 (by decide) = -plC γ' := by rw [plC]; ring
    exact this.trans (hc ▸ h'.symm)
  · exact (i13 γ).trans (hx ▸ (i13 γ').symm)
  · exact hd

/-! ## The orbit theorem -/

/-- `S γ S` for `S = (0 1; 1 0)`, as an element of `SL(2, ℤ)`. -/
def swapSL (B : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![B 1 1, B 1 0; B 0 1, B 0 0], by
    rw [det_fin_two_of]; have := B.det_coe; rw [det_fin_two] at this; linarith⟩

/-- The transpose, as an element of `SL(2, ℤ)`. -/
def transposeSL (A : SL(2, ℤ)) : SL(2, ℤ) := ⟨(A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ, by
  rw [det_transpose]; exact A.det_coe⟩

/-- **Moving the Hecke matrix**: for `A, B ∈ SL(2, ℤ)`, the Lagrangian `γ · (Aᵀ, SBS)` has the same
`x` and Hecke matrix `A M B`. -/
theorem heckeM_mul_swap (γ : symplecticGroup (Fin 2) ℤ) (A B : SL(2, ℤ)) :
    plX (γ * splitSp (transposeSL A) (swapSL B)) = plX γ ∧
    heckeM (γ * splitSp (transposeSL A) (swapSL B)) =
      (A : Matrix (Fin 2) (Fin 2) ℤ) * heckeM γ * B := by
  obtain ⟨h1, h2⟩ := plX_mul_splitSp γ (transposeSL A) (swapSL B)
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem natAbs_sq_cast (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  rw [Nat.cast_pow]; exact Int.natAbs_sq x

/-- **The non-split Lagrangians with a given `x ≠ 0` form one orbit of `SL(2, ℤ) × SL(2, ℤ)`.** -/
theorem nonsplit_orbit {γ γ' : symplecticGroup (Fin 2) ℤ} (hx : plX γ = plX γ')
    (h0 : plX γ ≠ 0) : ∃ γ₁ γ₂ : SL(2, ℤ), plucker (γ * splitSp γ₁ γ₂).1 = plucker γ'.1 := by
  set n := (plX γ).natAbs ^ 2
  have hn : 0 < n := by positivity
  have hd : (heckeM γ).det = n := by rw [det_heckeM, natAbs_sq_cast]
  have hd' : (heckeM γ').det = n := by rw [det_heckeM, ← hx, natAbs_sq_cast]
  obtain ⟨A, B, hAB⟩ := exists_SL_mul_diag_mul hn hd (heckeM_prim γ)
  obtain ⟨A', B', hAB'⟩ := exists_SL_mul_diag_mul hn hd' (heckeM_prim γ')
  -- `M' = (A' A⁻¹) M (B⁻¹ B')`
  set P : SL(2, ℤ) := A' * A⁻¹
  set Q : SL(2, ℤ) := B⁻¹ * B'
  have hPA : (P : Matrix (Fin 2) (Fin 2) ℤ) * A = A' := by
    rw [← Matrix.SpecialLinearGroup.coe_mul]; simp [P]
  have hBQ : (B : Matrix (Fin 2) (Fin 2) ℤ) * Q = B' := by
    rw [← Matrix.SpecialLinearGroup.coe_mul]; simp [Q]
  have hPQ : heckeM γ' = (P : Matrix (Fin 2) (Fin 2) ℤ) * heckeM γ * Q := by
    rw [hAB', ← hPA, ← hBQ, hAB]; simp only [Matrix.mul_assoc]
  obtain ⟨h1, h2⟩ := heckeM_mul_swap γ P Q
  exact ⟨_, _, plucker_eq_of_heckeM_eq (h1.trans hx) (h2.trans hPQ.symm)⟩

/-- **Every primitive matrix of determinant `x²` is the Hecke matrix of a Lagrangian in the orbit
of `γ`**, for `x = x(γ) ≠ 0`. -/
theorem exists_split_heckeM_eq (γ : symplecticGroup (Fin 2) ℤ) (h0 : plX γ ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = plX γ ^ 2)
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧
      (p : ℤ) ∣ M 1 1)) :
    ∃ γ₁ γ₂ : SL(2, ℤ), plX (γ * splitSp γ₁ γ₂) = plX γ ∧ heckeM (γ * splitSp γ₁ γ₂) = M := by
  set n := (plX γ).natAbs ^ 2
  have hn : 0 < n := by positivity
  have hd : (heckeM γ).det = n := by rw [det_heckeM, natAbs_sq_cast]
  have hd' : M.det = n := by rw [hM, natAbs_sq_cast]
  obtain ⟨A, B, hAB⟩ := exists_SL_mul_diag_mul hn hd (heckeM_prim γ)
  obtain ⟨A', B', hAB'⟩ := exists_SL_mul_diag_mul hn hd' hprim
  set P : SL(2, ℤ) := A' * A⁻¹
  set Q : SL(2, ℤ) := B⁻¹ * B'
  have hPA : (P : Matrix (Fin 2) (Fin 2) ℤ) * A = A' := by
    rw [← Matrix.SpecialLinearGroup.coe_mul]; simp [P]
  have hBQ : (B : Matrix (Fin 2) (Fin 2) ℤ) * Q = B' := by
    rw [← Matrix.SpecialLinearGroup.coe_mul]; simp [Q]
  have hPQ : M = (P : Matrix (Fin 2) (Fin 2) ℤ) * heckeM γ * Q := by
    rw [hAB', ← hPA, ← hBQ, hAB]; simp only [Matrix.mul_assoc]
  obtain ⟨h1, h2⟩ := heckeM_mul_swap γ P Q
  exact ⟨_, _, h1, h2.trans hPQ.symm⟩

/-- The Lagrangian `γ_x = (0 −1; 1 S)`, `S = (0 x; x 0)`: bottom rows `(1 S)`, so
`det(CZ + D) = det(Z + S)`. -/
def gammaX (x : ℤ) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 0 (-1) 1 !![0, x; x, 0], by
    refine SymplecticGroup.fromBlocks_mem_iff.mpr ⟨by simp, ?_, by simp⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem gammaX_coords (x : ℤ) :
    plX (gammaX x) = x ∧ heckeM (gammaX x) = !![0, 1; -x ^ 2, 0] := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pl2_entries (gammaX x)
  have eC : ∀ r k, (gammaX x).1 (Sum.inr r) (Sum.inl k) = if r = k then 1 else 0 := by
    intro r k; simp only [gammaX, fromBlocks_apply₂₁]; exact Matrix.one_apply
  have eD : ∀ r k, (gammaX x).1 (Sum.inr r) (Sum.inr k) = !![0, x; x, 0] r k := by
    intro r k; simp [gammaX]
  dsimp only at h01 h02 h03 h12 h13 h23
  simp only [eC, eD] at h01 h02 h03 h12 h13 h23
  simp at h01 h02 h03 h12 h13 h23
  refine ⟨by rw [plX, h02], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [heckeM, plA, plB, plC, plD, h01, h03, h12, h23]; ring

/-- **The Hecke matrices of the non-split Lagrangians with a given `x ≠ 0` are exactly the
primitive integral matrices of determinant `x²`**, the Hecke double coset
`SL(2, ℤ) diag(1, x²) SL(2, ℤ)`; and those Lagrangians form a single `SL(2, ℤ) × SL(2, ℤ)`-orbit
(`nonsplit_orbit`), through `γ_x`. -/
theorem heckeM_surj {x : ℤ} (hx : x ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = x ^ 2)
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ M 0 0 ∧ (p : ℤ) ∣ M 0 1 ∧ (p : ℤ) ∣ M 1 0 ∧
      (p : ℤ) ∣ M 1 1)) :
    ∃ γ : symplecticGroup (Fin 2) ℤ, plX γ = x ∧ heckeM γ = M := by
  have h := (gammaX_coords x).1
  obtain ⟨γ₁, γ₂, h1, h2⟩ := exists_split_heckeM_eq (gammaX x) (by rw [h]; exact hx)
    (by rw [h]; exact hM) hprim
  exact ⟨_, h1.trans h, h2⟩


/-- **The pairing in terms of `(x, M)`**: at `diag(z, w)`,
`⟨p, π⟩ = M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀`, so the non-split part of `hasSum_heat` at a fixed `x` is
`x² Σ_M (M₀₁ zw + M₀₀ z + M₁₁ w + M₁₀)^{−k−2}` over the primitive `M` of determinant `x²`. -/
theorem Lfun_plucker_heckeM (γ : symplecticGroup (Fin 2) ℤ) (z w : ℂ) :
    Lfun (plucker γ.1) z 0 w =
      heckeM γ 0 1 * (z * w) + heckeM γ 0 0 * z + heckeM γ 1 1 * w + heckeM γ 1 0 := by
  rw [Lfun_plucker, j_coupled']
  simp [heckeM]

end TauTrack.Siegel
