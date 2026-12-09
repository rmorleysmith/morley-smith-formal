module

public import TauTrack.Hub.EnergyCount

/-!
# Realised frames of block energies, and `N(E_a ⊕ E_b) = C(a + b, a)·N(E_a)·N(E_b)`

If `M ∈ Sp(2g, ℤ)` has a block energy `E_a ⊕ E_b` and a block frame `𝒱_a ⊕ 𝒱_b`, its Gram matrix
`S = MMᵀ` does not couple the two parts. The rows of `M` are a basis of `ℤ^{2g}` split into two orthogonal
families. Each unit vector `e_j` has norm 1, so it lies in one of the two spans: **the columns of `M` split
too.** This is the decomposition of the standard lattice `ℤⁿ` into orthogonal summands, which are spanned
by the unit vectors they contain. The symplectic form keeps each pair of columns `(x_j, y_j)` on one side,
the two sides have the sizes `2a` and `2b`, and after a permutation of `ℤ^g` (an element of the
stabiliser) `M` is a block sum of `M_a ∈ Sp(2a, ℤ)` and `M_b ∈ Sp(2b, ℤ)`.

* `gram_side`: a block energy with a block frame gives a Gram matrix not coupling the two parts;
* `col_split`: for `NM = 1` and a Gram matrix not coupling the parts, every column of `M` vanishes on
  one of the two families of rows;
* `card_le_of_split`: a family of rows supported on a set of columns has at most that many rows (rank);
* `exists_side_diagonal`: the column permutation, which keeps `M` symplectic and `MMᵀ` unchanged;
* `mem_realFrames_of_fromBlocks`: **if `𝒱_a ⊕ 𝒱_b` is a realised frame of `E_a ⊕ E_b`, then `𝒱_a` is a
  realised frame of `E_a`** (and `𝒱_b` of `E_b`);
* `realFrames_fromBlocks`: with no common eigenvalue, the realised frames of `E_a ⊕ E_b` are exactly the
  block sums of realised frames;
* `ncard_energyFibre_fromBlocks`: **`N(E_a ⊕ E_b) = C(a + b, a)·N(E_a)·N(E_b)`** for every split
  `g = a + b` and energies with no common eigenvalue.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SiegelCayley

open Matrix

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dotProduct_gram (M : Matrix ι ι ℤ) (u v : ι → ℤ) :
    (u ᵥ* M) ⬝ᵥ (v ᵥ* M) = u ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by
  rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]

theorem mulVec_vecMul_gram (M : Matrix ι ι ℤ) (v : ι → ℤ) : M *ᵥ (v ᵥ* M) = (M * Mᵀ) *ᵥ v := by
  rw [← mulVec_transpose, mulVec_mulVec]

theorem dotProduct_mulVec_eq_zero_of_support (p : ι → Bool) {S : Matrix ι ι ℤ}
    (hS : ∀ k l, p k ≠ p l → S k l = 0) {u v : ι → ℤ} {b : Bool} (hu : ∀ k, p k ≠ b → u k = 0)
    (hv : ∀ l, p l = b → v l = 0) : u ⬝ᵥ (S *ᵥ v) = 0 := by
  simp only [dotProduct, mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : p k = b
  · rw [Finset.sum_eq_zero fun l _ => ?_, mul_zero]
    by_cases hl : p l = b
    · rw [hv l hl, mul_zero]
    · rw [hS k l (by rw [hk]; exact Ne.symm hl), zero_mul]
  · rw [hu k hk, zero_mul]

theorem dotProduct_self_nonneg' (x : ι → ℤ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- **The columns split.** If `NM = 1` and `S = MMᵀ` does not couple rows with different `p`, every
column of `M` vanishes on all rows with `p = false` or on all rows with `p = true`. -/
theorem col_split (p : ι → Bool) {M N : Matrix ι ι ℤ} (hNM : N * M = 1)
    (hS : ∀ k l, p k ≠ p l → (M * Mᵀ) k l = 0) (j : ι) :
    (∀ k, p k = false → M k j = 0) ∨ (∀ k, p k = true → M k j = 0) := by
  set c : ι → ℤ := fun k => N j k
  set ca : ι → ℤ := fun k => if p k = true then c k else 0
  set cb : ι → ℤ := fun k => if p k = true then 0 else c k
  have hc : c = ca + cb := by
    ext k; simp only [ca, cb, Pi.add_apply]; split_ifs <;> simp
  set e : ι → ℤ := Pi.single j 1
  have hce : c ᵥ* M = e := by
    ext l
    have := congrFun (congrFun hNM j) l
    rw [one_eq_pi_single] at this
    simpa [vecMul, dotProduct, Matrix.mul_apply, c, e] using this
  have hee : e ⬝ᵥ e = 1 := by simp [e, dotProduct_single]
  have hMe : ∀ k, (M *ᵥ e) k = M k j := fun k => by simp [e]
  set xa := ca ᵥ* M
  set xb := cb ᵥ* M
  have hx : xa + xb = e := by rw [← add_vecMul, ← hc, hce]
  have hua : ∀ k, p k ≠ true → ca k = 0 := fun k hk => by simp [ca, hk]
  have hva : ∀ l, p l = true → cb l = 0 := fun l hl => by simp [cb, hl]
  have hub : ∀ k, p k ≠ false → cb k = 0 := fun k hk => by
    simp only [ne_eq, Bool.not_eq_false] at hk; simp [cb, hk]
  have hvb : ∀ l, p l = false → ca l = 0 := fun l hl => by simp [ca, hl]
  have hab : xa ⬝ᵥ xb = 0 := by
    rw [dotProduct_gram]; exact dotProduct_mulVec_eq_zero_of_support p hS hua hva
  have hba : xb ⬝ᵥ xa = 0 := by
    rw [dotProduct_gram]; exact dotProduct_mulVec_eq_zero_of_support p hS hub hvb
  have hsum : xa ⬝ᵥ xa + xb ⬝ᵥ xb = 1 := by
    rw [← hee, ← hx, add_dotProduct, dotProduct_add, dotProduct_add, hab, hba]; ring
  have h1 := dotProduct_self_nonneg' xa
  have h2 := dotProduct_self_nonneg' xb
  have hcase : xa ⬝ᵥ xa = 0 ∨ xb ⬝ᵥ xb = 0 := by omega
  rcases hcase with h | h
  · right
    have hxa : xa = 0 := dotProduct_self_eq_zero.mp h
    intro k hk
    rw [← hMe k, ← hx, hxa, zero_add, mulVec_vecMul_gram]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : p l = true
    · rw [hva l hl, mul_zero]
    · rw [hS k l (by rw [hk]; exact Ne.symm hl), zero_mul]
  · left
    have hxb : xb = 0 := dotProduct_self_eq_zero.mp h
    intro k hk
    rw [← hMe k, ← hx, hxb, add_zero, mulVec_vecMul_gram]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : p l = false
    · rw [hvb l hl, mul_zero]
    · rw [hS k l (by rw [hk]; exact Ne.symm hl), zero_mul]

/-- **Rows supported on a set of columns are at most that many.** If `MN = 1` and the rows with
`p = true` vanish outside the columns `q`, there are at most `#q` such rows. -/
theorem card_le_of_split (p : ι → Bool) (q : ι → Prop) [DecidablePred q] {M N : Matrix ι ι ℤ}
    (hMN : M * N = 1) (hz : ∀ k j, p k = true → ¬ q j → M k j = 0) :
    Fintype.card {k // p k = true} ≤ Fintype.card {j // q j} := by
  set R : Matrix {k // p k = true} {j // q j} ℤ := M.submatrix Subtype.val Subtype.val
  set R' : Matrix {j // q j} {k // p k = true} ℤ := N.submatrix Subtype.val Subtype.val
  have hRR : R * R' = 1 := by
    ext k k'
    have h := congrFun (congrFun hMN k.1) k'.1
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype q] at h
    have h0 : ∑ i : {x // ¬ q x}, M k.1 i * N i k'.1 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hz k.1 j.1 k.2 j.2, zero_mul]
    rw [h0, add_zero] at h
    rw [Matrix.mul_apply]
    simp only [R, R', submatrix_apply]
    rw [h]
    by_cases hkk : k = k'
    · subst hkk; simp
    · rw [one_apply_ne hkk, one_apply_ne (fun e => hkk (Subtype.ext e))]
  calc Fintype.card {k // p k = true} = (1 : Matrix {k // p k = true} {k // p k = true} ℤ).rank :=
        (rank_one).symm
    _ = (R * R').rank := by rw [hRR]
    _ ≤ R.rank := rank_mul_le_left R R'
    _ ≤ Fintype.card {j // q j} := rank_le_card_width R

end Split

section BlockSplit

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Which part of `ℤ^{2(a + b)}` an index belongs to: `true` for the `a`-part. -/
def side (k : (m ⊕ n) ⊕ (m ⊕ n)) : Bool := (Sum.elim id id k).isLeft

theorem entries_zero_of_Pt_Qt {X Y Z W : Matrix (m ⊕ n) (m ⊕ n) ℤ} {x y : m ⊕ n}
    (hP : Pt X Y Z W x y = 0) (hQ : Qt X Y Z W x y = 0) :
    X x y = 0 ∧ Y x y = 0 ∧ Z x y = 0 ∧ W x y = 0 := by
  have h1 := congrArg Zsqrtd.re hP
  have h2 := congrArg Zsqrtd.im hP
  have h3 := congrArg Zsqrtd.re hQ
  have h4 := congrArg Zsqrtd.im hQ
  simp [Pt, Qt, mk] at h1 h2 h3 h4
  omega

/-- **The Gram matrix of a block energy with a block frame does not couple the two parts.** -/
theorem gram_side {M : Matrix ((m ⊕ n) ⊕ (m ⊕ n)) ((m ⊕ n) ⊕ (m ⊕ n)) ℤ}
    (hM : M ∈ symplecticGroup (m ⊕ n) ℤ) {Ea Va : Matrix m m GaussianInt}
    {Eb Vb : Matrix n n GaussianInt} (hE : energyM M = fromBlocks Ea 0 0 Eb)
    (hV : VtM M = fromBlocks Va 0 0 Vb) (k l : (m ⊕ n) ⊕ (m ⊕ n)) (hkl : side k ≠ side l) :
    (M * Mᵀ) k l = 0 := by
  rw [← fromBlocks_toBlocks M] at hM
  have hP := Pt_gram hM
  have hQ := Qt_gram hM
  rw [show Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      (Qt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)ᴴ = energyM M from rfl, hE] at hP
  rw [show Vt M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = VtM M from rfl, hV] at hQ
  have hoff : ∀ x y : m ⊕ n, x.isLeft ≠ y.isLeft →
      (M.toBlocks₁₁ * M.toBlocks₁₁ᵀ + M.toBlocks₁₂ * M.toBlocks₁₂ᵀ) x y = 0 ∧
      (M.toBlocks₁₁ * M.toBlocks₂₁ᵀ + M.toBlocks₁₂ * M.toBlocks₂₂ᵀ) x y = 0 ∧
      (M.toBlocks₂₁ * M.toBlocks₁₁ᵀ + M.toBlocks₂₂ * M.toBlocks₁₂ᵀ) x y = 0 ∧
      (M.toBlocks₂₁ * M.toBlocks₂₁ᵀ + M.toBlocks₂₂ * M.toBlocks₂₂ᵀ) x y = 0 := by
    intro x y hxy
    apply entries_zero_of_Pt_Qt
    · rw [hP]; rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.ofNat_apply] at hxy ⊢
    · rw [hQ]; rcases x with i | i <;> rcases y with j | j <;> simp at hxy ⊢
  rw [← fromBlocks_toBlocks M, gram_fromBlocks]
  rcases k with x | x <;> rcases l with y | y <;>
    simp only [side, Sum.elim_inl, Sum.elim_inr, id] at hkl
  · exact (hoff x y hkl).1
  · exact (hoff x y hkl).2.1
  · exact (hoff x y hkl).2.2.1
  · exact (hoff x y hkl).2.2.2

theorem J_side {k l : (m ⊕ n) ⊕ (m ⊕ n)} (h : Matrix.J (m ⊕ n) ℤ k l ≠ 0) : side k = side l := by
  have key : ∀ x y : m ⊕ n, (1 : Matrix (m ⊕ n) (m ⊕ n) ℤ) x y ≠ 0 → x.isLeft = y.isLeft := by
    intro x y h
    by_cases hxy : x = y
    · rw [hxy]
    · exact absurd (one_apply_ne hxy) h
  rcases k with x | x <;> rcases l with y | y <;> simp [Matrix.J, side] at h ⊢ <;> exact key x y h

/-- **Columns of the two parts are not paired by `J`.** -/
theorem J_eq_zero_of_types {M : Matrix ((m ⊕ n) ⊕ (m ⊕ n)) ((m ⊕ n) ⊕ (m ⊕ n)) ℤ}
    (hM : M ∈ symplecticGroup (m ⊕ n) ℤ) {j j' : (m ⊕ n) ⊕ (m ⊕ n)}
    (hj : ∀ k, side k = false → M k j = 0) (hj' : ∀ k, side k = true → M k j' = 0) :
    Matrix.J (m ⊕ n) ℤ j j' = 0 := by
  have h := congrFun (congrFun (SymplecticGroup.mem_iff'.1 hM) j) j'
  rw [← h, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [transpose_apply]
  by_cases hk : side k = true
  · by_cases hJ : Matrix.J (m ⊕ n) ℤ k l = 0
    · rw [hJ, mul_zero, zero_mul]
    · rw [hj' l (by rw [← J_side hJ]; exact hk), mul_zero]
  · rw [hj k (by simpa using hk), zero_mul, zero_mul]

end BlockSplit

section Permute

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A column with entries in both parts is impossible for an invertible matrix whose columns split. -/
theorem col_not_both {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (p : ι → Bool)
    (j : ι) (ha : ∀ k, p k = false → M k j = 0) (hb : ∀ k, p k = true → M k j = 0) : False := by
  have h := congrFun (congrFun hNM j) j
  rw [one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_] at h
  · exact zero_ne_one h
  · cases hk : p k
    · rw [ha k hk, mul_zero]
    · rw [hb k hk, mul_zero]

theorem card_subtype_sum_elim {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    Fintype.card {k // P k} = Fintype.card {a // P (Sum.inl a)} + Fintype.card {b // P (Sum.inr b)} := by
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]

theorem J_submatrix_sumMap (e : m ⊕ n ≃ m ⊕ n) :
    (Matrix.J (m ⊕ n) ℤ).submatrix (Sum.map e e) (Sum.map e e) = Matrix.J (m ⊕ n) ℤ := by
  simp [Matrix.J, submatrix_neg, submatrix_one_equiv]

theorem submatrix_mem_symplecticGroup {M : Matrix ((m ⊕ n) ⊕ (m ⊕ n)) ((m ⊕ n) ⊕ (m ⊕ n)) ℤ}
    (hM : M ∈ symplecticGroup (m ⊕ n) ℤ) (e : m ⊕ n ≃ m ⊕ n) :
    M.submatrix id (Sum.map e e) ∈ symplecticGroup (m ⊕ n) ℤ := by
  have hb : Function.Bijective (Sum.map e e) := (Equiv.sumCongr e e).bijective
  rw [SymplecticGroup.mem_iff] at hM ⊢
  calc M.submatrix id (Sum.map e e) * Matrix.J (m ⊕ n) ℤ * (M.submatrix id (Sum.map e e))ᵀ
      = M.submatrix id (Sum.map e e) * (Matrix.J (m ⊕ n) ℤ).submatrix (Sum.map e e) (Sum.map e e) *
          Mᵀ.submatrix (Sum.map e e) id := by rw [transpose_submatrix, J_submatrix_sumMap]
    _ = (M * Matrix.J (m ⊕ n) ℤ * Mᵀ).submatrix id id := by
          rw [submatrix_mul _ _ _ _ _ hb, submatrix_mul _ _ _ _ _ hb]
    _ = Matrix.J (m ⊕ n) ℤ := by rw [submatrix_id_id, hM]

theorem submatrix_gram (M : Matrix ((m ⊕ n) ⊕ (m ⊕ n)) ((m ⊕ n) ⊕ (m ⊕ n)) ℤ) (e : m ⊕ n ≃ m ⊕ n) :
    M.submatrix id (Sum.map e e) * (M.submatrix id (Sum.map e e))ᵀ = M * Mᵀ := by
  have hb : Function.Bijective (Sum.map e e) := (Equiv.sumCongr e e).bijective
  rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ hb, submatrix_id_id]

/-- **The columns of a symplectic matrix with uncoupled Gram matrix can be permuted, preserving the
symplectic form and the Gram matrix, so that the matrix does not couple the two parts.** -/
theorem exists_side_diagonal {M : Matrix ((m ⊕ n) ⊕ (m ⊕ n)) ((m ⊕ n) ⊕ (m ⊕ n)) ℤ}
    (hM : M ∈ symplecticGroup (m ⊕ n) ℤ) (hS : ∀ k l, side k ≠ side l → (M * Mᵀ) k l = 0) :
    ∃ M' ∈ symplecticGroup (m ⊕ n) ℤ, M' * M'ᵀ = M * Mᵀ ∧
      ∀ k c, side k ≠ side c → M' k c = 0 := by
  classical
  set A : symplecticGroup (m ⊕ n) ℤ := ⟨M, hM⟩
  have hNM : (A⁻¹ : symplecticGroup (m ⊕ n) ℤ).1 * M = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have hMN : M * (A⁻¹ : symplecticGroup (m ⊕ n) ℤ).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  set aT : (m ⊕ n) ⊕ (m ⊕ n) → Prop := fun j => ∀ k, side k = false → M k j = 0 with haT
  have hb : ∀ j, ¬ aT j → ∀ k, side k = true → M k j = 0 := fun j h =>
    (col_split side hNM hS j).resolve_left h
  have pair : ∀ x, aT (Sum.inl x) ↔ aT (Sum.inr x) := by
    intro x
    constructor
    · intro h; by_contra h'
      have := J_eq_zero_of_types hM h (hb _ h')
      simp [Matrix.J] at this
    · intro h; by_contra h'
      have := J_eq_zero_of_types hM h (hb _ h')
      simp [Matrix.J] at this
  have c1 : Fintype.card {k : (m ⊕ n) ⊕ (m ⊕ n) // side k = true} ≤ Fintype.card {j // aT j} :=
    card_le_of_split side aT hMN fun k j hk hj => hb j hj k hk
  have c2 : Fintype.card {k : (m ⊕ n) ⊕ (m ⊕ n) // (!side k) = true} ≤
      Fintype.card {j // ¬ aT j} :=
    card_le_of_split (fun k => !side k) (fun j => ¬ aT j) hMN fun k j hk hj =>
      (not_not.1 hj) k (by simpa using hk)
  have e2 : Fintype.card {k : (m ⊕ n) ⊕ (m ⊕ n) // (!side k) = true} =
      Fintype.card {k : (m ⊕ n) ⊕ (m ⊕ n) // ¬ side k = true} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun k => by simp)
  have t1 := Fintype.card_subtype_compl (fun k : (m ⊕ n) ⊕ (m ⊕ n) => side k = true)
  have t2 := Fintype.card_subtype_compl aT
  have l1 := Fintype.card_subtype_le (fun k : (m ⊕ n) ⊕ (m ⊕ n) => side k = true)
  have l2 := Fintype.card_subtype_le aT
  have hside : Fintype.card {k : (m ⊕ n) ⊕ (m ⊕ n) // side k = true} =
      Fintype.card m + Fintype.card m := by
    simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
    simp [side]
  have haT : Fintype.card {j // aT j} =
      Fintype.card {x // aT (Sum.inl x)} + Fintype.card {x // aT (Sum.inl x)} := by
    rw [card_subtype_sum_elim]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => (pair x).symm)
  have hT : Fintype.card {x // aT (Sum.inl x)} = Fintype.card m := by omega
  have hTc : Fintype.card {x // ¬ aT (Sum.inl x)} = Fintype.card n := by
    rw [Fintype.card_subtype_compl, hT, Fintype.card_sum]; omega
  let e : m ⊕ n ≃ m ⊕ n := (Equiv.sumCongr (Fintype.equivOfCardEq hT.symm)
    (Fintype.equivOfCardEq hTc.symm)).trans (Equiv.sumCompl fun x => aT (Sum.inl x))
  have he1 : ∀ i, aT (Sum.inl (e (Sum.inl i))) := fun i => (Fintype.equivOfCardEq hT.symm i).2
  have he2 : ∀ j, ¬ aT (Sum.inl (e (Sum.inr j))) := fun j => (Fintype.equivOfCardEq hTc.symm j).2
  have sideT : ∀ (k : (m ⊕ n) ⊕ (m ⊕ n)) (b : Bool), side k ≠ b → side k = !b :=
    fun _ _ h => Bool.eq_not_of_ne h
  refine ⟨M.submatrix id (Sum.map e e), submatrix_mem_symplecticGroup hM e, submatrix_gram M e, ?_⟩
  intro k c hkc
  rw [submatrix_apply, id]
  rcases c with (i | j) | (i | j)
  · exact he1 i k (sideT k _ hkc)
  · exact hb _ (he2 j) k (sideT k _ hkc)
  · exact (pair _).1 (he1 i) k (sideT k _ hkc)
  · exact hb _ (fun h => he2 j ((pair _).2 h)) k (sideT k _ hkc)

end Permute

section Realise

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem energyM_fromBlocks {g : Type*} [Fintype g] (A B C D : Matrix g g ℤ) :
    energyM (fromBlocks A B C D) = Qt A B C D * (Qt A B C D)ᴴ := by
  rw [energyM, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]

theorem VtM_fromBlocks {g : Type*} [Fintype g] (A B C D : Matrix g g ℤ) :
    VtM (fromBlocks A B C D) = Vt A B C D := by
  rw [VtM, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]

/-- The converse of `mem_symplecticGroup_blocks`: a block sum is symplectic only if both summands are. -/
theorem mem_symplecticGroup_blocks_iff {Aa Ba Ca Da : Matrix m m ℤ} {Ab Bb Cb Db : Matrix n n ℤ} :
    fromBlocks (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb)
        (fromBlocks Da 0 0 Db) ∈ symplecticGroup (m ⊕ n) ℤ ↔
      fromBlocks Aa Ba Ca Da ∈ symplecticGroup m ℤ ∧ fromBlocks Ab Bb Cb Db ∈ symplecticGroup n ℤ := by
  rw [mem_symplecticGroup_iff, mem_symplecticGroup_iff, mem_symplecticGroup_iff]
  simp only [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, fromBlocks_sub_diag, ← fromBlocks_one, fromBlocks_inj,
    true_and]
  tauto

/-- A matrix that does not couple the two parts is a block sum. -/
theorem exists_blocks_of_side {M : Matrix ((m ⊕ n) ⊕ (m ⊕ n)) ((m ⊕ n) ⊕ (m ⊕ n)) ℤ}
    (hd : ∀ k c, side k ≠ side c → M k c = 0) :
    ∃ (Aa Ba Ca Da : Matrix m m ℤ) (Ab Bb Cb Db : Matrix n n ℤ),
      M = fromBlocks (fromBlocks Aa 0 0 Ab) (fromBlocks Ba 0 0 Bb) (fromBlocks Ca 0 0 Cb)
        (fromBlocks Da 0 0 Db) := by
  refine ⟨fun i i' => M (.inl (.inl i)) (.inl (.inl i')), fun i i' => M (.inl (.inl i)) (.inr (.inl i')),
    fun i i' => M (.inr (.inl i)) (.inl (.inl i')), fun i i' => M (.inr (.inl i)) (.inr (.inl i')),
    fun j j' => M (.inl (.inr j)) (.inl (.inr j')), fun j j' => M (.inl (.inr j)) (.inr (.inr j')),
    fun j j' => M (.inr (.inr j)) (.inl (.inr j')), fun j j' => M (.inr (.inr j)) (.inr (.inr j')), ?_⟩
  ext ((i | j) | (i | j)) ((i' | j') | (i' | j')) <;> first | rfl | exact hd _ _ (by simp [side])

/-- **Eichler's step for `ℤ^{2g}`: if a block frame of a block energy is realised, each block is.** -/
theorem mem_realFrames_of_fromBlocks {Ea Va : Matrix m m GaussianInt} {Eb Vb : Matrix n n GaussianInt}
    (h : fromBlocks Va 0 0 Vb ∈ realFrames (fromBlocks Ea 0 0 Eb)) :
    Va ∈ realFrames Ea ∧ Vb ∈ realFrames Eb := by
  obtain ⟨M, hM, hE, hV⟩ := h
  obtain ⟨M', hM', hG, hd⟩ := exists_side_diagonal hM (gram_side hM hE hV)
  obtain ⟨hE', hV'⟩ := (energyM_VtM_eq_iff hM' hM).2 hG
  rw [hE] at hE'
  rw [hV] at hV'
  obtain ⟨Aa, Ba, Ca, Da, Ab, Bb, Cb, Db, rfl⟩ := exists_blocks_of_side hd
  rw [mem_symplecticGroup_blocks_iff] at hM'
  rw [energyM_fromBlocks, energy_blocks, fromBlocks_inj] at hE'
  rw [VtM_fromBlocks, Vt_blocks, fromBlocks_inj] at hV'
  exact ⟨⟨_, hM'.1, by rw [energyM_fromBlocks, hE'.1], by rw [VtM_fromBlocks, hV'.1]⟩,
    ⟨_, hM'.2, by rw [energyM_fromBlocks, hE'.2.2.2], by rw [VtM_fromBlocks, hV'.2.2.2]⟩⟩

/-- **With no common eigenvalue, the realised frames of `E_a ⊕ E_b` are exactly the block sums of
realised frames.** -/
theorem realFrames_fromBlocks {Ea : Matrix m m GaussianInt} {Eb : Matrix n n GaussianInt}
    (hAB : (Polynomial.aeval (Eb.map star) Ea.charpoly).det ≠ 0) :
    realFrames (fromBlocks Ea 0 0 Eb) =
      (fun p : Matrix m m GaussianInt × Matrix n n GaussianInt => fromBlocks p.1 0 0 p.2) ''
        (realFrames Ea ×ˢ realFrames Eb) := by
  refine subset_antisymm (fun V hV => ?_) (realFrames_fromBlocks_between hAB).1
  obtain ⟨⟨Va, Vb⟩, -, rfl⟩ := (realFrames_fromBlocks_between hAB).2 hV
  exact ⟨(Va, Vb), mem_realFrames_of_fromBlocks hV, rfl⟩

/-- **The block count: `N(E_a ⊕ E_b) = C(a + b, a) · N(E_a) · N(E_b)`** when `E_a` and `Ē_b` have no
common eigenvalue. -/
theorem ncard_energyFibre_fromBlocks {Ea : Matrix m m GaussianInt} {Eb : Matrix n n GaussianInt}
    (hAB : (Polynomial.aeval (Eb.map star) Ea.charpoly).det ≠ 0) :
    (energyFibre (fromBlocks Ea 0 0 Eb)).ncard =
      (Fintype.card m + Fintype.card n).choose (Fintype.card m) * (energyFibre Ea).ncard *
        (energyFibre Eb).ncard := by
  have inj : Function.Injective
      (fun p : Matrix m m GaussianInt × Matrix n n GaussianInt => fromBlocks p.1 0 0 p.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [fromBlocks_inj] at h
    simp [h.1, h.2.2.2]
  rw [ncard_energyFibre, ncard_energyFibre, ncard_energyFibre, realFrames_fromBlocks hAB,
    Set.ncard_image_of_injective _ inj, Set.ncard_prod, Fintype.card_sum, Nat.choose_symm_add,
    ← Nat.add_choose_mul_factorial_mul_factorial, pow_add]
  ring

end Realise

end TauTrack.Hub.SiegelCayley
