module

public import TauTrack.Hub.CayleyFrame
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The Cayley transform of `Sp(2g, ℤ)` at `i·I_g`: Gaussian matrix pairs

The Cayley transform `W = (Z − iI)(Z + iI)⁻¹` of Siegel's upper half space conjugates
`M = (A B; C D) ∈ Sp(2g, ℝ)` to `[[P, Q], [Q̄, P̄]]`, with

  `2P = (A + D) + i(B − C)`,   `2Q = (A − D) − i(B + C)`.

For `M ∈ Sp(2g, ℤ)` the doubled matrices `P̃ = 2P`, `Q̃ = 2Q` are `g × g` matrices over `ℤ[i]`. This is
`CayleyFrame` (`g = 1`) in every genus. We prove:

* `cayley_relations_iff`: for integer blocks, `P̃P̃ᴴ − Q̃Q̃ᴴ = 4` and `P̃Q̃ᵀ = Q̃P̃ᵀ` hold exactly when
  `ADᵀ − BCᵀ = 1`, `ABᵀ = BAᵀ`, `CDᵀ = DCᵀ`, i.e. (`mem_symplecticGroup_iff`) when
  `fromBlocks A B C D ∈ Sp(2g, ℤ)`;
* `P_mul`, `Q_mul`: the group law `2P̃(MN) = P̃P̃' + Q̃ Q̄̃'`, `2Q̃(MN) = P̃Q̃' + Q̃ P̄̃'`;
* `P_sub_conj_Q`: `P̃ − Q̄̃ = 2(D − iC)`, so `P̃ ≡ Q̄̃ (mod 2)`;
* `cayley_injective`, `cayley_surjective`: `M ↦ (P̃, Q̃)` is a bijection from `Sp(2g, ℤ)` onto the pairs
  of Gaussian `g × g` matrices with `P̃P̃ᴴ − Q̃Q̃ᴴ = 4`, `P̃Q̃ᵀ = Q̃P̃ᵀ`, `P̃ ≡ Q̄̃ (mod 2)`;
* `Pt_diagonal`, `Qt_diagonal`, `energy_diagonal`: on `SL₂(ℤ)^g ⊂ Sp(2g, ℤ)` the coordinates are the
  genus-one `A(γ_k)`, `B(γ_k)` on the diagonal and `E = diag(N(B(γ_k)))`;
* `trace_energy`: the frame energy `tr(Q̃Q̃ᴴ) = Σ M_{kl}² − 2g` (at `g = 1`, `N(B) = ‖γ‖² − 2 =
  2 cosh d(i, γi) − 2`).

The energy matrix `E = Q̃Q̃ᴴ` is a positive semi-definite Hermitian `ℤ[i]`-matrix with `P̃P̃ᴴ = 4 + E`:
the genus-`g` frame count is graded by Hermitian forms over `ℤ[i]`, the index set of Hermitian modular
forms of degree `g` over `ℚ(i)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

variable {n : Type*}

/-- The Gaussian matrix with real part `X` and imaginary part `Y`. -/
def mk (X Y : Matrix n n ℤ) : Matrix n n GaussianInt := of fun i j => ⟨X i j, Y i j⟩

@[simp] theorem mk_apply (X Y : Matrix n n ℤ) (i j : n) : mk X Y i j = ⟨X i j, Y i j⟩ := rfl

theorem mk_inj {X Y X' Y' : Matrix n n ℤ} : mk X Y = mk X' Y' ↔ X = X' ∧ Y = Y' := by
  constructor
  · intro h
    constructor <;> ext i j
    · exact congrArg Zsqrtd.re (congrFun (congrFun h i) j)
    · exact congrArg Zsqrtd.im (congrFun (congrFun h i) j)
  · rintro ⟨rfl, rfl⟩; rfl

theorem mk_add (X Y X' Y' : Matrix n n ℤ) : mk X Y + mk X' Y' = mk (X + X') (Y + Y') := by
  ext i j <;> simp

theorem mk_sub (X Y X' Y' : Matrix n n ℤ) : mk X Y - mk X' Y' = mk (X - X') (Y - Y') := by
  ext i j <;> simp

variable [Fintype n] [DecidableEq n]

/-- Real part as an additive map. -/
def reHom : GaussianInt →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := rfl
  map_add' := Zsqrtd.re_add

/-- Imaginary part as an additive map. -/
def imHom : GaussianInt →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' := Zsqrtd.im_add

theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum reHom f s

theorem im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := map_sum imHom f s

theorem mk_mul (X Y X' Y' : Matrix n n ℤ) :
    mk X Y * mk X' Y' = mk (X * X' - Y * Y') (X * Y' + Y * X') := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_
  · rw [Matrix.mul_apply, re_sum]
    simp only [mk_apply]
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Zsqrtd.re_mul]
    ring
  · rw [Matrix.mul_apply, im_sum]
    simp only [mk_apply]
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Zsqrtd.im_mul]

theorem mk_conjTranspose (X Y : Matrix n n ℤ) : (mk X Y)ᴴ = mk Xᵀ (-Yᵀ) := by
  ext i j <;> simp [conjTranspose_apply]

theorem mk_transpose (X Y : Matrix n n ℤ) : (mk X Y)ᵀ = mk Xᵀ Yᵀ := by
  ext i j <;> simp

theorem mk_map_star (X Y : Matrix n n ℤ) : (mk X Y).map star = mk X (-Y) := by
  ext i j <;> simp

theorem mk_ofNat (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : Matrix n n GaussianInt) = mk (OfNat.ofNat k) 0 := by
  ext i j <;> by_cases h : i = j <;> simp [h, ofNat_apply]

theorem mk_smul_two (X Y : Matrix n n ℤ) :
    (2 : GaussianInt) • mk X Y = mk ((2 : ℤ) • X) ((2 : ℤ) • Y) := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
    simp only [Matrix.smul_apply, mk_apply, smul_eq_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] <;> push_cast <;> ring

/-- The doubled Cayley coordinate `P̃ = (A + D) + i(B − C)`. -/
def Pt (A B C D : Matrix n n ℤ) : Matrix n n GaussianInt := mk (A + D) (B - C)

/-- The doubled Cayley coordinate `Q̃ = (A − D) − i(B + C)`. -/
def Qt (A B C D : Matrix n n ℤ) : Matrix n n GaussianInt := mk (A - D) (-(B + C))

theorem Pt_Pt_sub_Qt_Qt (A B C D : Matrix n n ℤ) :
    Pt A B C D * (Pt A B C D)ᴴ - Qt A B C D * (Qt A B C D)ᴴ =
      mk ((2 : ℤ) • (A * Dᵀ - B * Cᵀ) + (2 : ℤ) • (D * Aᵀ - C * Bᵀ))
        ((2 : ℤ) • (B * Aᵀ - A * Bᵀ) - (2 : ℤ) • (C * Dᵀ - D * Cᵀ)) := by
  rw [Pt, Qt, mk_conjTranspose, mk_conjTranspose, mk_mul, mk_mul, mk_sub, mk_inj]
  simp only [transpose_add, transpose_sub, transpose_neg]
  constructor <;> noncomm_ring

theorem Pt_Qt_sub_Qt_Pt (A B C D : Matrix n n ℤ) :
    Pt A B C D * (Qt A B C D)ᵀ - Qt A B C D * (Pt A B C D)ᵀ =
      mk ((2 : ℤ) • (D * Aᵀ - C * Bᵀ) - (2 : ℤ) • (A * Dᵀ - B * Cᵀ))
        ((2 : ℤ) • (B * Aᵀ - A * Bᵀ) + (2 : ℤ) • (C * Dᵀ - D * Cᵀ)) := by
  rw [Pt, Qt, mk_transpose, mk_transpose, mk_mul, mk_mul, mk_sub, mk_inj]
  simp only [transpose_add, transpose_sub, transpose_neg]
  constructor <;> noncomm_ring

theorem four_eq_diagonal : (4 : Matrix n n ℤ) = diagonal fun _ => 4 := by
  ext i j; simp [ofNat_apply, diagonal_apply]

theorem two_smul_aux (X : Matrix n n ℤ) :
    ((2 : ℤ) • X + (2 : ℤ) • Xᵀ = 4 ∧ (2 : ℤ) • Xᵀ - (2 : ℤ) • X = 0) ↔ X = 1 := by
  rw [four_eq_diagonal]
  constructor
  · rintro ⟨h1, h2⟩
    ext i j
    have a := congrFun (congrFun h1 i) j
    have b := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
      Matrix.zero_apply, diagonal_apply, Matrix.one_apply] at a b ⊢
    split_ifs at a ⊢ <;> omega
  · rintro rfl
    refine ⟨?_, by simp⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, transpose_one, diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num

theorem two_smul_aux' (U V : Matrix n n ℤ) :
    ((2 : ℤ) • U - (2 : ℤ) • V = 0 ∧ (2 : ℤ) • U + (2 : ℤ) • V = 0) ↔ U = 0 ∧ V = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> ext i j <;>
    · have a := congrFun (congrFun h1 i) j
      have b := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at a b ⊢
      omega
  · rintro ⟨rfl, rfl⟩; simp

/-- **The Cayley relations are the symplectic relations.** -/
theorem cayley_relations_iff (A B C D : Matrix n n ℤ) :
    (Pt A B C D * (Pt A B C D)ᴴ - Qt A B C D * (Qt A B C D)ᴴ = 4 ∧
        Pt A B C D * (Qt A B C D)ᵀ = Qt A B C D * (Pt A B C D)ᵀ) ↔
      (A * Dᵀ - B * Cᵀ = 1 ∧ A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ) := by
  have hT : D * Aᵀ - C * Bᵀ = (A * Dᵀ - B * Cᵀ)ᵀ := by
    simp [transpose_sub, transpose_mul]
  rw [← sub_eq_zero (a := Pt A B C D * _), Pt_Pt_sub_Qt_Qt, Pt_Qt_sub_Qt_Pt, mk_ofNat,
    show (0 : Matrix n n GaussianInt) = mk 0 0 by ext i j <;> rfl, mk_inj, mk_inj, hT]
  have e1 := two_smul_aux (A * Dᵀ - B * Cᵀ)
  have e2 := two_smul_aux' (B * Aᵀ - A * Bᵀ) (C * Dᵀ - D * Cᵀ)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨u, v⟩ := e2.1 ⟨h2, h4⟩
    exact ⟨e1.1 ⟨h1, h3⟩, (sub_eq_zero.1 u).symm, sub_eq_zero.1 v⟩
  · rintro ⟨hX, hu, hv⟩
    obtain ⟨a, b⟩ := e1.2 hX
    obtain ⟨c, d⟩ := e2.2 ⟨sub_eq_zero.2 hu.symm, sub_eq_zero.2 hv⟩
    exact ⟨⟨a, c⟩, b, d⟩

/-- Block form of Mathlib's `Sp(2g)` (with `J = (0, −1; 1, 0)`). -/
theorem mem_symplecticGroup_iff (A B C D : Matrix n n ℤ) :
    fromBlocks A B C D ∈ symplecticGroup n ℤ ↔
      (A * Dᵀ - B * Cᵀ = 1 ∧ A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ) := by
  rw [← SymplecticGroup.transpose_mem_iff, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_transpose]
  tauto

/-- **Group law.** `2P̃(MN) = P̃P̃' + Q̃ Q̄̃'`. -/
theorem P_mul (A B C D A' B' C' D' : Matrix n n ℤ) :
    (2 : GaussianInt) • Pt (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') =
      Pt A B C D * Pt A' B' C' D' + Qt A B C D * (Qt A' B' C' D').map star := by
  rw [Pt, Pt, Pt, Qt, Qt, mk_map_star, mk_mul, mk_mul, mk_add, mk_smul_two, mk_inj]
  constructor <;> noncomm_ring

/-- **Group law.** `2Q̃(MN) = P̃Q̃' + Q̃ P̄̃'`. -/
theorem Q_mul (A B C D A' B' C' D' : Matrix n n ℤ) :
    (2 : GaussianInt) • Qt (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') =
      Pt A B C D * Qt A' B' C' D' + Qt A B C D * (Pt A' B' C' D').map star := by
  rw [Pt, Pt, Qt, Qt, Qt, mk_map_star, mk_mul, mk_mul, mk_add, mk_smul_two, mk_inj]
  constructor <;> noncomm_ring

/-- **Congruence.** `P̃ − Q̄̃ = 2(D − iC)`. -/
theorem P_sub_conj_Q (A B C D : Matrix n n ℤ) :
    Pt A B C D - (Qt A B C D).map star = (2 : GaussianInt) • mk D (-C) := by
  rw [Pt, Qt, mk_map_star, mk_sub, mk_smul_two, mk_inj]
  constructor <;> noncomm_ring

/-- **Injectivity.** The blocks are recovered from `(P̃, Q̃)`. -/
theorem cayley_injective {A B C D A' B' C' D' : Matrix n n ℤ}
    (hP : Pt A B C D = Pt A' B' C' D') (hQ : Qt A B C D = Qt A' B' C' D') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  rw [Pt, Pt, mk_inj] at hP
  rw [Qt, Qt, mk_inj] at hQ
  obtain ⟨h1, h2⟩ := hP
  obtain ⟨h3, h4⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
  · have a := congrFun (congrFun h1 i) j
    have b := congrFun (congrFun h2 i) j
    have c := congrFun (congrFun h3 i) j
    have d := congrFun (congrFun h4 i) j
    simp at a b c d; omega

/-- **Every admissible pair is a Cayley image.** A pair of Gaussian `g × g` matrices with
`P̃P̃ᴴ − Q̃Q̃ᴴ = 4`, `P̃Q̃ᵀ = Q̃P̃ᵀ` and `P̃ ≡ Q̄̃ (mod 2)` comes from a unique `M ∈ Sp(2g, ℤ)`. -/
theorem cayley_surjective (P Q : Matrix n n GaussianInt) (hrel : P * Pᴴ - Q * Qᴴ = 4)
    (hsym : P * Qᵀ = Q * Pᵀ) (hre : ∀ i j, Even ((P i j).re + (Q i j).re))
    (him : ∀ i j, Even ((P i j).im + (Q i j).im)) :
    ∃ A B C D : Matrix n n ℤ, fromBlocks A B C D ∈ symplecticGroup n ℤ ∧
      Pt A B C D = P ∧ Qt A B C D = Q := by
  set A : Matrix n n ℤ := of fun i j => ((P i j).re + (Q i j).re) / 2
  set D : Matrix n n ℤ := of fun i j => ((P i j).re - (Q i j).re) / 2
  set B : Matrix n n ℤ := of fun i j => ((P i j).im - (Q i j).im) / 2
  set C : Matrix n n ℤ := of fun i j => (-(P i j).im - (Q i j).im) / 2
  have hP : Pt A B C D = P := by
    refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
    · obtain ⟨k, hk⟩ := hre i j
      obtain ⟨l, hl⟩ := him i j
      simp only [Pt, mk_apply, Matrix.add_apply, Matrix.sub_apply, A, B, C, D, of_apply]
      omega
  have hQ : Qt A B C D = Q := by
    refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
    · obtain ⟨k, hk⟩ := hre i j
      obtain ⟨l, hl⟩ := him i j
      simp only [Qt, mk_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, A, B, C, D,
        of_apply]
      omega
  refine ⟨A, B, C, D, ?_, hP, hQ⟩
  rw [mem_symplecticGroup_iff, ← cayley_relations_iff, hP, hQ]
  exact ⟨hrel, hsym⟩

/-- **Frame energy is the Frobenius norm.** For `M = (A B; C D) ∈ Sp(2g, ℤ)`,
`tr(Q̃Q̃ᴴ) = Σ M_{kl}² − 2g`. At `g = 1` this is `N(B) = ‖γ‖² − 2 = 2 cosh d(i, γi) − 2`. -/
theorem trace_energy (A B C D : Matrix n n ℤ) (hX : A * Dᵀ - B * Cᵀ = 1) :
    (trace (Qt A B C D * (Qt A B C D)ᴴ)).re =
      ∑ i, ∑ j, (A i j ^ 2 + B i j ^ 2 + C i j ^ 2 + D i j ^ 2) - 2 * Fintype.card n := by
  have ht : ∑ i, ∑ j, (A i j * D i j - B i j * C i j) = Fintype.card n := by
    have h := congrArg trace hX
    rw [trace_sub, trace_one] at h
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply] at h
    rw [← h]
    simp only [Finset.sum_sub_distrib]
  rw [Qt, mk_conjTranspose, mk_mul, trace, re_sum]
  simp only [diag_apply, mk_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply,
    Matrix.neg_apply, Matrix.add_apply]
  rw [← ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Genus one inside genus `g`: the diagonal `SL₂(ℤ)^g ⊂ Sp(2g, ℤ)` -/

section Diagonal

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- On block-diagonal `M = diag(γ_k)`, `P̃` is the diagonal of the genus-one `A(γ_k)` of `CayleyFrame`. -/
theorem Pt_diagonal (γ : n → SL2) :
    Pt (diagonal fun k => γ k 0 0) (diagonal fun k => γ k 0 1) (diagonal fun k => γ k 1 0)
      (diagonal fun k => γ k 1 1) = diagonal fun k => CayleyFrame.A (γ k) := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
    by_cases h : i = j <;> simp [Pt, h, CayleyFrame.A]

/-- On block-diagonal `M = diag(γ_k)`, `Q̃` is the diagonal of the genus-one `B(γ_k)`. -/
theorem Qt_diagonal (γ : n → SL2) :
    Qt (diagonal fun k => γ k 0 0) (diagonal fun k => γ k 0 1) (diagonal fun k => γ k 1 0)
      (diagonal fun k => γ k 1 1) = diagonal fun k => CayleyFrame.B (γ k) := by
  refine Matrix.ext fun i j => Zsqrtd.ext ?_ ?_ <;>
    by_cases h : i = j <;> simp [Qt, h, CayleyFrame.B]

/-- **The split.** On `SL₂(ℤ)^g` the energy matrix is diagonal, `E = diag(N(B(γ_k)))`: the
off-diagonal entries of `E = Q̃Q̃ᴴ` are exactly what the diagonal subgroup cannot see. -/
theorem energy_diagonal (γ : n → SL2) :
    Qt (diagonal fun k => γ k 0 0) (diagonal fun k => γ k 0 1) (diagonal fun k => γ k 1 0)
        (diagonal fun k => γ k 1 1) *
      (Qt (diagonal fun k => γ k 0 0) (diagonal fun k => γ k 0 1) (diagonal fun k => γ k 1 0)
        (diagonal fun k => γ k 1 1))ᴴ =
      diagonal fun k => ((CayleyFrame.B (γ k)).norm : GaussianInt) := by
  rw [Qt_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext k
  rw [Zsqrtd.norm_eq_mul_conj]
  rfl

end Diagonal

end TauTrack.Hub.SiegelCayley
