module

public import TauTrack.SingularSeries.GenusHyperbolic
public import Mathlib.FieldTheory.ChevalleyWarning

/-!
# S65: every good form climbs — the normal form for the rank sums

The hyperbolic step of SingularSeries/GenusHyperbolic reaches every nondegenerate quadratic form over `𝔽_p`:

* `P_A` depends only on the quadratic form `Q_A` (`rankPoly_congr_quadF`) and is invariant
  under change of basis (`rankPoly_congr_mat`);
* in three or more variables `Q_A` has a nonzero zero (Chevalley–Warning, `exists_isotropic`);
* a nonzero zero of a nondegenerate form splits off a hyperbolic plane (`split_hyperbolic`).

Hence (`rankPoly_normal`) for every nondegenerate `A` on `n` variables there are `w` and `a ≤ 2`
with `2w + a = n` and `P_A(X) = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X) · B_a(p^w X)`,
`B_0 = 1`, `B_1(Y) = 1 − Y`, `B_2(Y) = (1 − Y)(1 − pY)`; at a good prime this is the local Siegel
series of every `A` (`siegel_poly_normal`).
-/

@[expose] public section

open Matrix Finset

namespace TauTrack.Siegel

section Invariance

variable {p : ℕ} [hp : Fact p.Prime]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `Q_A(v) = Σ A_ij v_i v_j` on any finite index type. -/
def quadF (A : Matrix ι ι (ZMod p)) (v : ι → ZMod p) : ZMod p := ∑ i, ∑ j, A i j * (v i * v j)

omit [DecidableEq ι] in
theorem quadF_eq_dot (A : Matrix ι ι (ZMod p)) (v : ι → ZMod p) : quadF A v = v ⬝ᵥ (A *ᵥ v) := by
  simp only [quadF, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq ι] in
theorem quadF_add (A : Matrix ι ι (ZMod p)) (x y : ι → ZMod p) :
    quadF A (x + y) = quadF A x + quadF A y + (x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x)) := by
  simp only [quadF_eq_dot, mulVec_add, dotProduct_add, add_dotProduct]
  ring

omit [DecidableEq ι] in
theorem quadF_smul (A : Matrix ι ι (ZMod p)) (c : ZMod p) (x : ι → ZMod p) :
    quadF A (c • x) = c ^ 2 * quadF A x := by
  simp only [quadF_eq_dot, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **Matrices with the same quadratic form pair equally with every symmetric matrix**
(`p = 2` included: symmetric matrices are spanned by the `vvᵀ`). -/
theorem pairF_eq_of_quadF {A A' : Matrix ι ι (ZMod p)} (h : ∀ v, quadF A v = quadF A' v)
    {S : Matrix ι ι (ZMod p)} (hS : S.IsSymm) : pairF A S = pairF A' S := by
  set D := A - A' with hD
  have hq : ∀ v, quadF D v = 0 := by
    intro v
    have : quadF D v = quadF A v - quadF A' v := by
      simp only [quadF, hD, Matrix.sub_apply, sub_mul, sum_sub_distrib]
    rw [this, h v, sub_self]
  have hsd : ∀ i j, Pi.single i (1 : ZMod p) ⬝ᵥ (D *ᵥ Pi.single j 1) = D i j := by
    intro i j
    simp [mulVec, dotProduct, Pi.single_apply]
  have hdiag : ∀ i, D i i = 0 := by
    intro i
    rw [← hsd, ← quadF_eq_dot, hq]
  have hoff : ∀ i j, D i j + D j i = 0 := by
    intro i j
    have := hq (Pi.single i 1 + Pi.single j 1)
    rw [quadF_add, hq, hq, hsd, hsd] at this
    simpa using this
  have hDS : pairF D S = 0 := by
    unfold pairF
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun x _ ↦ (x.2, x.1)) ?_ ?_ (fun _ _ ↦ mem_product.mpr
      ⟨mem_univ _, mem_univ _⟩) (fun _ _ ↦ rfl)
    · intro x _
      rw [show S x.2 x.1 = S x.1 x.2 from hS.apply x.1 x.2]
      linear_combination S x.1 x.2 * hoff x.1 x.2
    · intro x _ hx hxx
      apply hx
      have : x.1 = x.2 := (Prod.ext_iff.mp hxx).1.symm
      rw [this, hdiag, zero_mul]
  have : pairF A S = pairF A' S + pairF D S := by
    simp only [pairF, hD, Matrix.sub_apply, sub_mul, sum_sub_distrib]
    ring
  rw [this, hDS, add_zero]

/-- **`P_A` depends only on the quadratic form `Q_A`.** -/
theorem rankPoly_congr_quadF {A A' : Matrix ι ι (ZMod p)} (h : ∀ v, quadF A v = quadF A' v)
    (X : ℂ) : rankPoly A X = rankPoly A' X := by
  classical
  unfold rankPoly
  refine sum_congr rfl fun S hS ↦ ?_
  rw [pairF_eq_of_quadF h (mem_filter.mp hS).2]

omit [DecidableEq ι] in
theorem pairF_eq_trace (A S : Matrix ι ι (ZMod p)) : pairF A S = trace (Aᵀ * S) := by
  simp only [pairF, trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] [DecidableEq κ] in
theorem pairF_congr (A : Matrix ι ι (ZMod p)) (g : Matrix ι κ (ZMod p)) (S : Matrix κ κ (ZMod p)) :
    pairF (gᵀ * A * g) S = pairF A (g * S * gᵀ) := by
  rw [pairF_eq_trace, pairF_eq_trace, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem rank_congr_of_inv {g : Matrix ι κ (ZMod p)} {h : Matrix κ ι (ZMod p)} (hhg : h * g = 1)
    (S : Matrix κ κ (ZMod p)) : (g * S * gᵀ).rank = S.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have e : S = h * (g * S * gᵀ) * hᵀ := by
      rw [show h * (g * S * gᵀ) * hᵀ = (h * g) * S * (h * g)ᵀ by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]]
      rw [hhg, Matrix.one_mul, transpose_one, Matrix.mul_one]
    conv_lhs => rw [e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- **`P_A` is invariant under change of basis**: `P_{gᵀAg} = P_A` for invertible `g` (here
rectangular, so that the index types may differ). -/
theorem rankPoly_congr_mat (A : Matrix ι ι (ZMod p)) {g : Matrix ι κ (ZMod p)}
    {h : Matrix κ ι (ZMod p)} (hgh : g * h = 1) (hhg : h * g = 1) (X : ℂ) :
    rankPoly (gᵀ * A * g) X = rankPoly A X := by
  classical
  unfold rankPoly
  refine Finset.sum_nbij' (fun S ↦ g * S * gᵀ) (fun T ↦ h * T * hᵀ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    unfold Matrix.IsSymm at hS ⊢
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    unfold Matrix.IsSymm at hT ⊢
    rw [transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  · intro S _
    rw [show h * (g * S * gᵀ) * hᵀ = (h * g) * S * (h * g)ᵀ by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]]
    rw [hhg, Matrix.one_mul, transpose_one, Matrix.mul_one]
  · intro T _
    rw [show g * (h * T * hᵀ) * gᵀ = (g * h) * T * (g * h)ᵀ by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]]
    rw [hgh, Matrix.one_mul, transpose_one, Matrix.mul_one]
  · intro S _
    rw [pairF_congr, rank_congr_of_inv hhg]

end Invariance

/-! ## A nonzero zero in three or more variables -/

section Isotropic

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

open MvPolynomial in
/-- **Chevalley–Warning**: a quadratic form in at least three variables over `𝔽_p` has a nonzero
zero. -/
theorem exists_isotropic (A : Matrix ι ι (ZMod p)) (h : 3 ≤ Fintype.card ι) :
    ∃ v : ι → ZMod p, v ≠ 0 ∧ quadF A v = 0 := by
  classical
  set f : MvPolynomial ι (ZMod p) := ∑ i, ∑ j, C (A i j) * (X i * X j) with hf
  have hdeg : f.totalDegree < Fintype.card ι := by
    have : f.totalDegree ≤ 2 := by
      rw [hf]
      refine totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  have hev : ∀ x, eval x f = quadF A x := by
    intro x
    simp [hf, quadF, map_sum]
  have hdvd := char_dvd_card_solutions (K := ZMod p) p hdeg
  by_contra hne
  push Not at hne
  have h1 : Fintype.card {x : ι → ZMod p // eval x f = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by rw [hev]; simp [quadF]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    rw [hev] at hy
    by_contra hy0
    exact hne y (fun e ↦ hy0 (Subtype.ext e)) hy
  rw [h1] at hdvd
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp hdvd)

end Isotropic

/-! ## Splitting off a hyperbolic plane -/

section Split

variable {p : ℕ} [hp : Fact p.Prime]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The polar form `B(x, y) = Q(x + y) − Q(x) − Q(y)`. -/
def polF (A : Matrix ι ι (ZMod p)) (x y : ι → ZMod p) : ZMod p :=
  x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x)

/-- `Q_A` is nondegenerate: its polar form has no kernel. -/
def Nondeg (A : Matrix ι ι (ZMod p)) : Prop := ∀ x, (∀ y, polF A x y = 0) → x = 0

omit [DecidableEq ι] in
theorem quadF_add_polF (A : Matrix ι ι (ZMod p)) (x y : ι → ZMod p) :
    quadF A (x + y) = quadF A x + quadF A y + polF A x y := quadF_add A x y

omit [DecidableEq ι] in
theorem polF_comm (A : Matrix ι ι (ZMod p)) (x y : ι → ZMod p) : polF A x y = polF A y x :=
  add_comm _ _

omit [DecidableEq ι] in
theorem polF_self (A : Matrix ι ι (ZMod p)) (x : ι → ZMod p) : polF A x x = 2 * quadF A x := by
  rw [polF, quadF_eq_dot]; ring

omit [DecidableEq ι] in
theorem polF_add_left (A : Matrix ι ι (ZMod p)) (x x' y : ι → ZMod p) :
    polF A (x + x') y = polF A x y + polF A x' y := by
  simp only [polF, add_dotProduct, mulVec_add, dotProduct_add]; ring

omit [DecidableEq ι] in
theorem polF_smul_left (A : Matrix ι ι (ZMod p)) (c : ZMod p) (x y : ι → ZMod p) :
    polF A (c • x) y = c * polF A x y := by
  simp only [polF, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

/-- `x ↦ B(x, y)` as a linear map. -/
def polL (A : Matrix ι ι (ZMod p)) (y : ι → ZMod p) : (ι → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun x := polF A x y
  map_add' x x' := polF_add_left A x x' y
  map_smul' c x := by rw [polF_smul_left, RingHom.id_apply, smul_eq_mul]

omit [DecidableEq ι] in
theorem polL_apply (A : Matrix ι ι (ZMod p)) (x y : ι → ZMod p) : polL A y x = polF A x y := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem quadF_congr (A : Matrix ι ι (ZMod p)) (g : Matrix ι κ (ZMod p)) (y : κ → ZMod p) :
    quadF (gᵀ * A * g) y = quadF A (g *ᵥ y) := by
  rw [quadF_eq_dot, quadF_eq_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

omit [DecidableEq ι] [DecidableEq κ] in
theorem polF_congr (A : Matrix ι ι (ZMod p)) (g : Matrix ι κ (ZMod p)) (x y : κ → ZMod p) :
    polF (gᵀ * A * g) x y = polF A (g *ᵥ x) (g *ᵥ y) := by
  simp only [polF, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq κ] in
theorem quadF_hyp_block (AW : Matrix κ κ (ZMod p)) (y : Fin 2 ⊕ κ → ZMod p) :
    quadF (fromBlocks (hypF p) 0 0 AW) y = y (Sum.inl 0) * y (Sum.inl 1) +
      quadF AW (fun k ↦ y (Sum.inr k)) := by
  simp [quadF, Fintype.sum_sum_type, hypF, hypA, Fin.sum_univ_two]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem mulVec_cols (c : κ → ι → ZMod p) (y : κ → ZMod p) :
    (Matrix.of fun i k ↦ c k i) *ᵥ y = ∑ k, y k • c k := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **A nonzero zero splits off a hyperbolic plane**: if `Q_A` is nondegenerate and `Q_A(v) = 0`,
`v ≠ 0`, then `Q_A ≅ x₁x₂ ⊥ Q_W` with `Q_W` nondegenerate in two fewer variables, and
`P_A = P_{H ⊥ A_W}`. -/
theorem split_hyperbolic (A : Matrix ι ι (ZMod p)) (hA : Nondeg A) {v : ι → ZMod p}
    (hv0 : v ≠ 0) (hv : quadF A v = 0) :
    ∃ (m : ℕ) (AW : Matrix (Fin m) (Fin m) (ZMod p)), m + 2 = Fintype.card ι ∧ Nondeg AW ∧
      (∀ X, rankPoly A X = rankPoly (fromBlocks (hypF p) 0 0 AW) X) ∧
      ∃ (g : Matrix ι (Fin 2 ⊕ Fin m) (ZMod p)) (h : Matrix (Fin 2 ⊕ Fin m) ι (ZMod p)),
        h * g = 1 ∧ ∀ y, quadF A (g *ᵥ y) = quadF (fromBlocks (hypF p) 0 0 AW) y := by
  classical
  -- a partner `u` with `B(v, u) = 1`, then `u'` isotropic
  obtain ⟨y, hy⟩ : ∃ y, polF A v y ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (hA v h)
  obtain ⟨u, hvu⟩ : ∃ u, polF A u v = 1 :=
    ⟨(polF A v y)⁻¹ • y, by rw [polF_smul_left, polF_comm A y v, inv_mul_cancel₀ hy]⟩
  have hvv : polF A v v = 0 := by rw [polF_self, hv, mul_zero]
  obtain ⟨u', hu'v, hu'q⟩ : ∃ u', polF A u' v = 1 ∧ quadF A u' = 0 := by
    refine ⟨u + (-quadF A u) • v, ?_, ?_⟩
    · rw [polF_add_left, polF_smul_left, hvv, mul_zero, add_zero, hvu]
    · rw [quadF_add_polF, quadF_smul, hv, polF_comm A u, polF_smul_left, polF_comm A v u, hvu]
      ring
  have hvu' : polF A v u' = 1 := by rw [polF_comm, hu'v]
  have hu'u' : polF A u' u' = 0 := by rw [polF_self, hu'q, mul_zero]
  -- the orthogonal complement `W` and a basis of it
  set W : Submodule (ZMod p) (ι → ZMod p) :=
    LinearMap.ker (polL A v) ⊓ LinearMap.ker (polL A u') with hWdef
  have memW : ∀ x, x ∈ W ↔ polF A x v = 0 ∧ polF A x u' = 0 := by
    intro x
    simp [hWdef, Submodule.mem_inf, LinearMap.mem_ker, polL_apply]
  set m := Module.finrank (ZMod p) W
  set fb := Module.finBasis (ZMod p) W
  have hfbW : ∀ k, polF A (fb k : ι → ZMod p) v = 0 ∧ polF A (fb k : ι → ZMod p) u' = 0 :=
    fun k ↦ (memW _).mp (fb k).2
  have hfbli : LinearIndependent (ZMod p) fun k ↦ (fb k : ι → ZMod p) :=
    fb.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  set colv : Fin 2 ⊕ Fin m → (ι → ZMod p) := Sum.elim ![v, u'] fun k ↦ (fb k : ι → ZMod p)
    with hcolv
  -- `colv` is a basis
  have hli : LinearIndependent (ZMod p) colv := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hc
    simp only [hcolv, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc
    have e1 := congrArg (polL A u') hc
    have e2 := congrArg (polL A v) hc
    simp only [map_add, map_smul, map_sum, map_zero, polL_apply, smul_eq_mul, hvu', hu'u',
      (hfbW _).2, (hfbW _).1, hvv, hu'v, mul_zero, mul_one, sum_const_zero, add_zero,
      zero_add] at e1 e2
    rw [e1, e2, zero_smul, zero_smul, zero_add, zero_add] at hc
    have hk := (Fintype.linearIndependent_iff.mp hfbli) (fun k ↦ c (Sum.inr k)) hc
    rintro (j | k)
    · fin_cases j
      · exact e1
      · exact e2
    · exact hk k
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range colv) := by
    intro x _
    set w := x + (-polF A x u') • v + (-polF A x v) • u' with hw
    have hwW : w ∈ W := by
      rw [memW, hw]
      simp only [polF_add_left, polF_smul_left, hvv, hu'v, hvu', hu'u']
      constructor <;> ring
    have hx : x = polF A x u' • v + polF A x v • u' + w := by
      rw [hw]; simp only [neg_smul]; abel
    rw [hx]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 1, rfl⟩)
    · have e := fb.sum_repr ⟨w, hwW⟩
      have : w = ((∑ k, fb.repr ⟨w, hwW⟩ k • fb k : W) : ι → ZMod p) := by rw [e]
      rw [this, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun k _ ↦ by
        rw [Submodule.coe_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
  set b := Module.Basis.mk hli hsp
  have hb : ∀ c, b c = colv c := fun c ↦ Module.Basis.mk_apply hli hsp c
  -- the change of basis
  set g : Matrix ι (Fin 2 ⊕ Fin m) (ZMod p) := (Pi.basisFun (ZMod p) ι).toMatrix b
  set h : Matrix (Fin 2 ⊕ Fin m) ι (ZMod p) := b.toMatrix (Pi.basisFun (ZMod p) ι)
  have hgh : g * h = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hhg : h * g = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hg : g = Matrix.of fun i c ↦ colv c i := by
    ext i c
    simp [g, Module.Basis.toMatrix_apply, hb]
  set gW : Matrix ι (Fin m) (ZMod p) := Matrix.of fun i k ↦ (fb k : ι → ZMod p) i
  set AW := gWᵀ * A * gW
  have hgWW : ∀ z, gW *ᵥ z ∈ W := by
    intro z
    rw [show gW *ᵥ z = ∑ k, z k • (fb k : ι → ZMod p) from mulVec_cols _ z]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (fb k).2
  have hQ : ∀ y, quadF A (g *ᵥ y) = quadF (fromBlocks (hypF p) 0 0 AW) y := by
    intro y
    rw [quadF_hyp_block, quadF_congr, hg, mulVec_cols, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    simp only [hcolv, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    set w := ∑ k, y (Sum.inr k) • (fb k : ι → ZMod p) with hwdef
    have hwW : polF A w v = 0 ∧ polF A w u' = 0 := by
      rw [← memW, hwdef]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (fb k).2
    have hgw : gW *ᵥ (fun k ↦ y (Sum.inr k)) = w := mulVec_cols _ _
    rw [hgw, quadF_add_polF, quadF_add_polF, quadF_smul, quadF_smul, hv, hu'q]
    have e1 : polF A (y (Sum.inl 0) • v) (y (Sum.inl 1) • u') = y (Sum.inl 0) * y (Sum.inl 1) := by
      rw [polF_smul_left, polF_comm, polF_smul_left, hu'v]; ring
    have e2 : polF A (y (Sum.inl 0) • v + y (Sum.inl 1) • u') w = 0 := by
      rw [polF_add_left, polF_smul_left, polF_smul_left, polF_comm A v w, polF_comm A u' w, hwW.1,
        hwW.2]
      ring
    rw [e1, e2]
    ring
  refine ⟨m, AW, ?_, ?_, fun X ↦ ?_, g, h, hhg, hQ⟩
  · have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at h1
    omega
  · intro z hz
    have hx0 : gW *ᵥ z = 0 := by
      apply hA
      intro y
      have hy := b.sum_repr y
      rw [← hy, polF_comm, ← polL_apply, map_sum]
      refine sum_eq_zero fun c _ ↦ ?_
      rw [map_smul, polL_apply, hb, smul_eq_mul]
      rcases c with j | k
      · have hWz := (memW _).mp (hgWW z)
        fin_cases j
        · simp only [hcolv, Sum.elim_inl]
          simp [polF_comm A v, hWz.1]
        · simp only [hcolv, Sum.elim_inl]
          simp [polF_comm A u', hWz.2]
      · simp only [hcolv, Sum.elim_inr]
        have hk : gW *ᵥ Pi.single k 1 = (fb k : ι → ZMod p) := by
          rw [mulVec_cols]
          simp [Pi.single_apply]
        rw [← hk, polF_comm, ← polF_congr, hz, mul_zero]
    rw [show gW *ᵥ z = ∑ k, z k • (fb k : ι → ZMod p) from mulVec_cols _ z] at hx0
    exact funext (Fintype.linearIndependent_iff.mp hfbli z hx0)
  · rw [← rankPoly_congr_mat A hgh hhg X]
    exact rankPoly_congr_quadF (fun y ↦ by rw [quadF_congr]; exact hQ y) X

end Split

/-! ## The normal form and the closed form for every good form -/

section Normal

variable {p : ℕ} [hp : Fact p.Prime]

theorem polF_eq_dot {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod p)) (x y : ι → ZMod p) :
    polF A x y = y ⬝ᵥ ((A + Aᵀ) *ᵥ x) := by
  rw [polF, add_mulVec, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    add_comm]

/-- At a good prime the reduction of `A` is nondegenerate. -/
theorem nondeg_of_good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    Nondeg (A.map (Int.cast : ℤ → ZMod p)) := by
  intro x hx
  by_contra hx0
  set M := A.map (Int.cast : ℤ → ZMod p) + (A.map (Int.cast : ℤ → ZMod p))ᵀ
  have hMx : M *ᵥ x = 0 := by
    ext i
    have := hx (Pi.single i 1)
    rw [polF_eq_dot, single_dotProduct, one_mul] at this
    exact this
  have hdet : M.det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hMx⟩
  apply hA
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hdet]
  have : M = (A + Aᵀ).map (Int.castRingHom (ZMod p)) := by
    simp [M, Matrix.map_add, transpose_map]
  rw [this]
  exact RingHom.map_det (Int.castRingHom (ZMod p)) (A + Aᵀ)

/-- Conversely a nondegenerate form over `𝔽_p` lifts to a good integral one. -/
theorem good_of_nondeg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Nondeg (A.map (Int.cast : ℤ → ZMod p))) : ¬ (p : ℤ) ∣ (A + Aᵀ).det := by
  intro hd
  set M := A.map (Int.cast : ℤ → ZMod p) + (A.map (Int.cast : ℤ → ZMod p))ᵀ
  have hM : M = (A + Aᵀ).map (Int.castRingHom (ZMod p)) := by
    simp [M, Matrix.map_add, transpose_map]
  have hdet : M.det = 0 := by
    rw [hM]
    exact (RingHom.map_det (Int.castRingHom (ZMod p)) (A + Aᵀ)).symm.trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hx0 (hA x fun y ↦ by rw [polF_eq_dot]; exact (congrArg (y ⬝ᵥ ·) hx).trans (dotProduct_zero y))

theorem map_lift {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    (A.map fun x ↦ ((x.val : ℕ) : ℤ)).map (Int.cast : ℤ → ZMod p) = A := by
  ext i j
  simp

/-- The base polynomials: `B_0 = 1`, `B_1(Y) = 1 − Y`, `B_2(Y) = (1 − Y)(1 − pY)`. -/
noncomputable def baseP (p a : ℕ) (Y : ℂ) : ℂ :=
  if a = 0 then 1 else if a = 1 then 1 - Y else (1 - Y) * (1 - p * Y)

/-- The climbing product `Π_{i<w} (1 − p^i X)(1 + p^{i+1} X)`. -/
noncomputable def climbP (p w : ℕ) (X : ℂ) : ℂ :=
  ∏ i ∈ range w, (1 - (p : ℂ) ^ i * X) * (1 + (p : ℂ) ^ (i + 1) * X)

omit hp in
theorem climbP_succ (a w : ℕ) (X : ℂ) :
    (1 - X) * (1 + p * X) * (climbP p w (p * X) * baseP p a ((p : ℂ) ^ w * (p * X))) =
      climbP p (w + 1) X * baseP p a ((p : ℂ) ^ (w + 1) * X) := by
  unfold climbP
  rw [prod_range_succ', show (p : ℂ) ^ w * (p * X) = p ^ (w + 1) * X by ring]
  rw [show ∏ i ∈ range w, (1 - (p : ℂ) ^ i * (p * X)) * (1 + (p : ℂ) ^ (i + 1) * (p * X)) =
      ∏ i ∈ range w, (1 - (p : ℂ) ^ (i + 1) * X) * (1 + (p : ℂ) ^ (i + 1 + 1) * X) from
    prod_congr rfl fun i _ ↦ by ring]
  simp only [pow_zero, one_mul, zero_add, pow_one]
  ring

/-- **The normal form**: for every nondegenerate `A` in `n` variables over `𝔽_p` (every prime,
`p = 2` included) there are `w` and `a ≤ 2` with `2w + a = n` and
`P_A(X) = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X) · B_a(p^w X)`. -/
theorem rankPoly_normal (n : ℕ) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), Nondeg A →
      ∃ w a, a ≤ 2 ∧ 2 * w + a = n ∧
        ∀ X, rankPoly A X = climbP p w X * baseP p a ((p : ℂ) ^ w * X) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA
  by_cases hiso : ∃ v, v ≠ 0 ∧ quadF A v = 0
  · obtain ⟨v, hv0, hv⟩ := hiso
    obtain ⟨m, AW, hm, hAW, hP, -⟩ := split_hyperbolic A hA hv0 hv
    rw [Fintype.card_fin] at hm
    obtain ⟨w, a, ha, hwa, hPW⟩ := ih m (by omega) AW hAW
    refine ⟨w + 1, a, ha, by omega, fun X ↦ ?_⟩
    rw [hP, rankPoly_hyp, hPW, climbP_succ]
  · push Not at hiso
    have hn : n ≤ 2 := by
      by_contra h
      obtain ⟨v, hv0, hv⟩ := exists_isotropic A (by rw [Fintype.card_fin]; omega)
      exact hiso v hv0 hv
    interval_cases n
    · refine ⟨0, 0, by norm_num, rfl, fun X ↦ ?_⟩
      rw [rankPoly_empty]
      simp [climbP, baseP]
    · refine ⟨0, 1, by norm_num, rfl, fun X ↦ ?_⟩
      have hA' := hA
      rw [← map_lift A] at hA' ⊢
      rw [rankPoly_dim_one _ (good_of_nondeg _ hA')]
      simp [climbP, baseP]
    · refine ⟨0, 2, le_rfl, rfl, fun X ↦ ?_⟩
      have hA' := hA
      rw [← map_lift A] at hA' ⊢
      rw [rankPoly_aniso _ (good_of_nondeg _ hA') (by
        rw [map_lift]
        intro v hv
        by_contra h
        exact hiso v h hv)]
      simp [climbP, baseP]

/-- **The local Siegel series of every good form climbs**: at a prime `p ∤ det(A + Aᵀ)`,
`1 + Σ_{j=1}^{n} c_j X^j = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X) · B_a(p^w X)` with `2w + a = n`,
`a ≤ 2`. -/
theorem siegel_poly_normal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    ∃ w a, a ≤ 2 ∧ 2 * w + a = n ∧ ∀ X : ℂ,
      1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) * X ^ (j + 1) =
        climbP p w X * baseP p a ((p : ℂ) ^ w * X) := by
  obtain ⟨w, a, ha, hwa, hP⟩ := rankPoly_normal n _ (nondeg_of_good (p := p) A hA)
  exact ⟨w, a, ha, hwa, fun X ↦ by rw [siegel_poly_eq_rankPoly A hA, hP]⟩
/-- **Odd degree** `n = 2k + 1`: `1 + Σ c_j X^j = (1 − X) Π_{i=1}^{k} (1 − p^{2i} X²)` at every good
prime (Katsurada's good factor). -/
theorem siegel_poly_odd {n k : ℕ} (hn : n = 2 * k + 1) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) (X : ℂ) :
    1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) * X ^ (j + 1) =
      (1 - X) * ∏ i ∈ range k, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  obtain ⟨w, a, ha, hwa, hP⟩ := siegel_poly_normal A hA
  have ha1 : a = 1 := by omega
  have hwk : w = k := by omega
  subst ha1 hwk
  rw [hP, baseP, ite_eq_right_of_eq_false _ _ (eq_false one_ne_zero), ite_eq_left_of_eq_true _ _ (eq_true rfl),
    climbP, prod_climb_odd]

/-- **Even degree** `n = 2k + 2`: `1 + Σ c_j X^j = (1 − X)(1 + ε p^{k+1} X) Π_{i=1}^{k} (1 − p^{2i} X²)`
with `ε = ±1` (`+1` split, `−1` non-split) at every good prime (Katsurada's good factor). -/
theorem siegel_poly_even {n k : ℕ} (hn : n = 2 * k + 2) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ X : ℂ,
      1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) * X ^ (j + 1) =
        (1 - X) * (1 + ε * (p : ℂ) ^ (k + 1) * X) *
          ∏ i ∈ range k, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  obtain ⟨w, a, ha, hwa, hP⟩ := siegel_poly_normal A hA
  rcases (by omega : a = 0 ∧ w = k + 1 ∨ a = 2 ∧ w = k) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨1, Or.inl rfl, fun X ↦ ?_⟩
    rw [hP, baseP, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, climbP, prod_range_succ]
    linear_combination (1 + (p : ℂ) ^ (k + 1) * X) * prod_climb_odd (p := p) k X
  · refine ⟨-1, Or.inr rfl, fun X ↦ ?_⟩
    rw [hP, baseP, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)), climbP]
    linear_combination (1 - (p : ℂ) ^ (w + 1) * X) * prod_climb_odd (p := p) w X

end Normal

end TauTrack.Siegel
