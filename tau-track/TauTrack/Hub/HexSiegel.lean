module

public import TauTrack.Hub.HexCayley
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauTrack.Hub.SiegelCayley

/-!
# The hexagonal Cayley frame of `Sp(2g, ℤ)` at `ρ·I_g`

`HexCayley` in every genus. At the scalar point `ρI_g` the Cayley coordinates are entrywise the
genus-one ones, doubled into `ℤ[√−3]`:

  `Ã = (A − 2B + 2C − D) + (A + D)√−3`,   `B̃ = (−A + 2B + C + D) + (A + C − D)√−3`.

* `hex_relations_iff`: **`ÃÃᴴ − B̃B̃ᴴ = 12` and `ÃB̃ᵀ = B̃Ãᵀ` hold exactly on `Sp(2g, ℤ)`**. With
  `X = ADᵀ − BCᵀ`, `U = BAᵀ − ABᵀ`, `V = CDᵀ − DCᵀ`, the four parts are `6(X + Xᵀ)`,
  `4U − 4V − 2X + 2Xᵀ`, `6(X − Xᵀ) + 6V`, `−4U + 2(X − Xᵀ) − 2V` (`hex_AA_sub_BB`, `hex_AB_sub_BA`);
* `hexA_mul`, `hexB_mul`: `2√−3·Ã(MN) = ÃÃ' − B̃B̄̃'`, `2√−3·B̃(MN) = ÃB̃' − B̃Ā̃'`;
* `hex_injective`, `hex_surjective`: `M ↦ (Ã, B̃)` is a bijection from `Sp(2g, ℤ)` onto the pairs with
  the two relations, entries in `2ℤ[ρ]` and `3 ∣ Re(Ã + B̃)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.HexSiegel

open Matrix TauTrack.Hub.SiegelCayley

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `ℤ[√−3]`-matrix with parts `X`, `Y`. -/
def mkh (X Y : Matrix n n ℤ) : Matrix n n (ℤ√(-3)) := of fun i j => ⟨X i j, Y i j⟩

@[simp] theorem mkh_apply (X Y : Matrix n n ℤ) (i j : n) : mkh X Y i j = ⟨X i j, Y i j⟩ := rfl

theorem mkh_inj {X Y X' Y' : Matrix n n ℤ} : mkh X Y = mkh X' Y' ↔ X = X' ∧ Y = Y' := by
  constructor
  · intro h
    constructor <;> ext i j
    · exact congrArg Zsqrtd.re (congrFun (congrFun h i) j)
    · exact congrArg Zsqrtd.im (congrFun (congrFun h i) j)
  · rintro ⟨rfl, rfl⟩; rfl

theorem mkh_sub (X Y X' Y' : Matrix n n ℤ) : mkh X Y - mkh X' Y' = mkh (X - X') (Y - Y') := by
  ext i j <;> simp

/-- Real part as an additive map. -/
def reH : ℤ√(-3) →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := rfl
  map_add' := Zsqrtd.re_add

/-- `√−3`-part as an additive map. -/
def imH : ℤ√(-3) →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' := Zsqrtd.im_add

theorem mkh_mul (X Y X' Y' : Matrix n n ℤ) :
    mkh X Y * mkh X' Y' = mkh (X * X' - (3 : ℤ) • (Y * Y')) (X * Y' + Y * X') := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_
  · rw [Matrix.mul_apply, show ∀ s : ℤ√(-3), s.re = reH s from fun _ => rfl, map_sum]
    simp only [mkh_apply]
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    show Zsqrtd.re (_ * _) = _
    simp only [Zsqrtd.re_mul, smul_eq_mul]
    ring
  · rw [Matrix.mul_apply, show ∀ s : ℤ√(-3), s.im = imH s from fun _ => rfl, map_sum]
    simp only [mkh_apply]
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    show Zsqrtd.im (_ * _) = _
    simp only [Zsqrtd.im_mul]

theorem mkh_conjTranspose (X Y : Matrix n n ℤ) : (mkh X Y)ᴴ = mkh Xᵀ (-Yᵀ) := by
  ext i j <;> simp [conjTranspose_apply]

theorem mkh_transpose (X Y : Matrix n n ℤ) : (mkh X Y)ᵀ = mkh Xᵀ Yᵀ := by
  ext i j <;> simp

theorem mkh_map_star (X Y : Matrix n n ℤ) : (mkh X Y).map star = mkh X (-Y) := by
  ext i j <;> simp

theorem mkh_twelve : (12 : Matrix n n (ℤ√(-3))) = mkh 12 0 := by
  ext i j <;> by_cases h : i = j <;> simp [h, ofNat_apply]

theorem mkh_zero : (0 : Matrix n n (ℤ√(-3))) = mkh 0 0 := by
  ext i j <;> rfl

/-- `2√−3 · (X + Y√−3) = −6Y + 2X√−3`. -/
theorem mkh_two_sqrt (X Y : Matrix n n ℤ) :
    (⟨0, 2⟩ : ℤ√(-3)) • mkh X Y = mkh (-((6 : ℤ) • Y)) ((2 : ℤ) • X) := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
    simp only [Matrix.smul_apply, mkh_apply, smul_eq_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Matrix.neg_apply] <;> ring

/-- `Ã`. -/
def Ah (A B C D : Matrix n n ℤ) : Matrix n n (ℤ√(-3)) :=
  mkh (A - (2 : ℤ) • B + (2 : ℤ) • C - D) (A + D)

/-- `B̃`. -/
def Bh (A B C D : Matrix n n ℤ) : Matrix n n (ℤ√(-3)) :=
  mkh (-A + (2 : ℤ) • B + C + D) (A + C - D)

theorem hex_AA_sub_BB (A B C D : Matrix n n ℤ) :
    Ah A B C D * (Ah A B C D)ᴴ - Bh A B C D * (Bh A B C D)ᴴ =
      mkh ((6 : ℤ) • (A * Dᵀ - B * Cᵀ) + (6 : ℤ) • (D * Aᵀ - C * Bᵀ))
        ((4 : ℤ) • (B * Aᵀ - A * Bᵀ) - (4 : ℤ) • (C * Dᵀ - D * Cᵀ) - (2 : ℤ) • (A * Dᵀ - B * Cᵀ) +
          (2 : ℤ) • (D * Aᵀ - C * Bᵀ)) := by
  rw [Ah, Bh, mkh_conjTranspose, mkh_conjTranspose, mkh_mul, mkh_mul, mkh_sub, mkh_inj]
  simp only [transpose_add, transpose_sub, transpose_neg, transpose_smul]
  constructor <;> noncomm_ring

theorem hex_AB_sub_BA (A B C D : Matrix n n ℤ) :
    Ah A B C D * (Bh A B C D)ᵀ - Bh A B C D * (Ah A B C D)ᵀ =
      mkh ((6 : ℤ) • (A * Dᵀ - B * Cᵀ) - (6 : ℤ) • (D * Aᵀ - C * Bᵀ) + (6 : ℤ) • (C * Dᵀ - D * Cᵀ))
        (-(4 : ℤ) • (B * Aᵀ - A * Bᵀ) + (2 : ℤ) • (A * Dᵀ - B * Cᵀ) - (2 : ℤ) • (D * Aᵀ - C * Bᵀ) -
          (2 : ℤ) • (C * Dᵀ - D * Cᵀ)) := by
  rw [Ah, Bh, mkh_transpose, mkh_transpose, mkh_mul, mkh_mul, mkh_sub, mkh_inj]
  simp only [transpose_add, transpose_sub, transpose_neg, transpose_smul]
  constructor <;> noncomm_ring

theorem hex_aux (X U V : Matrix n n ℤ) :
    ((6 : ℤ) • X + (6 : ℤ) • Xᵀ = 12 ∧
        (4 : ℤ) • U - (4 : ℤ) • V - (2 : ℤ) • X + (2 : ℤ) • Xᵀ = 0 ∧
        (6 : ℤ) • X - (6 : ℤ) • Xᵀ + (6 : ℤ) • V = 0 ∧
        -(4 : ℤ) • U + (2 : ℤ) • X - (2 : ℤ) • Xᵀ - (2 : ℤ) • V = 0) ↔
      (X = 1 ∧ U = 0 ∧ V = 0) := by
  have h12 : (12 : Matrix n n ℤ) = diagonal fun _ => 12 := by
    ext i j; simp [ofNat_apply, diagonal_apply]
  rw [h12]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have key : ∀ i j, X i j = (1 : Matrix n n ℤ) i j ∧ U i j = 0 ∧ V i j = 0 := by
      intro i j
      have a := congrFun (congrFun h1 i) j
      have b := congrFun (congrFun h2 i) j
      have c := congrFun (congrFun h3 i) j
      have d := congrFun (congrFun h4 i) j
      have a' := congrFun (congrFun h1 j) i
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
        Matrix.zero_apply, diagonal_apply, Matrix.one_apply, Matrix.neg_apply, neg_smul] at a b c d a' ⊢
      split_ifs at a a' ⊢ with hij <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    exact ⟨by ext i j; exact (key i j).1, by ext i j; exact (key i j).2.1,
      by ext i j; exact (key i j).2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, by simp, by simp, by simp⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, transpose_one, diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num

/-- **The hexagonal Cayley relations are the symplectic relations, in every genus.** -/
theorem hex_relations_iff (A B C D : Matrix n n ℤ) :
    (Ah A B C D * (Ah A B C D)ᴴ - Bh A B C D * (Bh A B C D)ᴴ = 12 ∧
        Ah A B C D * (Bh A B C D)ᵀ = Bh A B C D * (Ah A B C D)ᵀ) ↔
      fromBlocks A B C D ∈ symplecticGroup n ℤ := by
  have hT : D * Aᵀ - C * Bᵀ = (A * Dᵀ - B * Cᵀ)ᵀ := by
    simp [transpose_sub, transpose_mul]
  rw [mem_symplecticGroup_iff, ← sub_eq_zero (a := Ah A B C D * _), hex_AA_sub_BB, hex_AB_sub_BA,
    mkh_twelve, mkh_zero, mkh_inj, mkh_inj, hT]
  have e := hex_aux (A * Dᵀ - B * Cᵀ) (B * Aᵀ - A * Bᵀ) (C * Dᵀ - D * Cᵀ)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨hX, hu, hv⟩ := e.1 ⟨h1, h2, h3, h4⟩
    exact ⟨hX, (sub_eq_zero.1 hu).symm, sub_eq_zero.1 hv⟩
  · rintro ⟨hX, hu, hv⟩
    obtain ⟨h1, h2, h3, h4⟩ := e.2 ⟨hX, sub_eq_zero.2 hu.symm, sub_eq_zero.2 hv⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- **Group law.** `2√−3·Ã(MN) = ÃÃ' − B̃B̄̃'`. -/
theorem hexA_mul (A B C D A' B' C' D' : Matrix n n ℤ) :
    (⟨0, 2⟩ : ℤ√(-3)) •
        Ah (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') =
      Ah A B C D * Ah A' B' C' D' - Bh A B C D * (Bh A' B' C' D').map star := by
  rw [Ah, Ah, Ah, Bh, Bh, mkh_map_star, mkh_mul, mkh_mul, mkh_sub, mkh_two_sqrt, mkh_inj]
  constructor <;> noncomm_ring

/-- **Group law.** `2√−3·B̃(MN) = ÃB̃' − B̃Ā̃'`. -/
theorem hexB_mul (A B C D A' B' C' D' : Matrix n n ℤ) :
    (⟨0, 2⟩ : ℤ√(-3)) •
        Bh (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') =
      Ah A B C D * Bh A' B' C' D' - Bh A B C D * (Ah A' B' C' D').map star := by
  rw [Ah, Ah, Bh, Bh, Bh, mkh_map_star, mkh_mul, mkh_mul, mkh_sub, mkh_two_sqrt, mkh_inj]
  constructor <;> noncomm_ring

/-- **Injectivity.** -/
theorem hex_injective {A B C D A' B' C' D' : Matrix n n ℤ}
    (hA : Ah A B C D = Ah A' B' C' D') (hB : Bh A B C D = Bh A' B' C' D') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  rw [Ah, Ah, mkh_inj] at hA
  rw [Bh, Bh, mkh_inj] at hB
  obtain ⟨h1, h2⟩ := hA
  obtain ⟨h3, h4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
  · have a := congrFun (congrFun h1 i) j
    have b := congrFun (congrFun h2 i) j
    have c := congrFun (congrFun h3 i) j
    have d := congrFun (congrFun h4 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul] at a b c d
    omega

/-- **Every admissible pair is a hexagonal Cayley image**: `ÃÃᴴ − B̃B̃ᴴ = 12`, `ÃB̃ᵀ = B̃Ãᵀ`, entries of
`Ã`, `B̃` in `2ℤ[ρ]` (real and `√−3` parts of equal parity) and `3 ∣ Re(Ã + B̃)` entrywise. -/
theorem hex_surjective (P Q : Matrix n n (ℤ√(-3))) (hrel : P * Pᴴ - Q * Qᴴ = 12)
    (hsym : P * Qᵀ = Q * Pᵀ) (hP : ∀ i j, Even ((P i j).re + (P i j).im))
    (hQ : ∀ i j, Even ((Q i j).re + (Q i j).im)) (h3 : ∀ i j, 3 ∣ (P i j).re + (Q i j).re) :
    ∃ A B C D : Matrix n n ℤ, fromBlocks A B C D ∈ symplecticGroup n ℤ ∧
      Ah A B C D = P ∧ Bh A B C D = Q := by
  set C : Matrix n n ℤ := of fun i j => ((P i j).re + (Q i j).re) / 3
  set A : Matrix n n ℤ := of fun i j => ((P i j).im + (Q i j).im - C i j) / 2
  set D : Matrix n n ℤ := of fun i j => (P i j).im - A i j
  set B : Matrix n n ℤ := of fun i j => ((Q i j).re + A i j - C i j - D i j) / 2
  have key : ∀ i j, A i j - 2 * B i j + 2 * C i j - D i j = (P i j).re ∧ A i j + D i j = (P i j).im ∧
      -A i j + 2 * B i j + C i j + D i j = (Q i j).re ∧ A i j + C i j - D i j = (Q i j).im := by
    intro i j
    obtain ⟨p, hp⟩ := hP i j
    obtain ⟨q, hq⟩ := hQ i j
    obtain ⟨c, hc⟩ := h3 i j
    simp only [A, B, C, D, of_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hA : Ah A B C D = P := by
    refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
      simp only [Ah, mkh_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · exact (key i j).1
    · exact (key i j).2.1
  have hB : Bh A B C D = Q := by
    refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
      simp only [Bh, mkh_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.neg_apply]
    · exact (key i j).2.2.1
    · exact (key i j).2.2.2
  refine ⟨A, B, C, D, ?_, hA, hB⟩
  rw [← hex_relations_iff, hA, hB]
  exact ⟨hrel, hsym⟩

end TauTrack.Hub.HexSiegel
