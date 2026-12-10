module

public import TauTrack.SingularSeries.GenusClimb

/-!
# S65: the rank sums climb by hyperbolic planes

For a matrix `A` over `𝔽_p` indexed by any finite type, put

  `P_A(X) = Σ_{S symmetric} e(⟨A, S⟩/p) X^{rank S}`,   `⟨A, S⟩ = Σ A_ij S_ij`.

At a good prime its coefficients are the Siegel coefficients `c_j` (SingularSeries/GenusClimb). Here:

* **The hyperbolic step** (`rankPoly_hyp`): for every `A'` and every prime `p`,
  `P_{H ⊥ A'}(X) = (1 − X)(1 + pX) · P_{A'}(pX)`, with `H = x₁x₂` the hyperbolic plane.

The proof sums over the border `N` of `S = [[M, N], [Nᵀ, S']]`:
* a row of `N` that is not orthogonal to `ker S'` lets a congruence shift `M_01` and cancels
  (`border_eq_zero`);
* otherwise `N = RS'`, a congruence clears the border, and the rank splits as
  `rank(M − RS'Rᵀ) + rank S'` (`border_of_range`);
* the border sum is `|im S'| = p^{rank S'}` (`border_sum`).

Climbing (`rankPoly_stack`): `w` hyperbolic planes over any kernel `A₀` give
`P_{H^w ⊥ A₀}(X) = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X) · P_{A₀}(p^w X)`. With the base cases
`P = 1` (no kernel), `1 − X` (dimension one) and `(1 − X)(1 − pX)` (anisotropic plane), this is
Katsurada's good factor in every degree (`rankPoly_stack_odd`, `rankPoly_stack_split`,
`rankPoly_stack_nonsplit`), and `siegel_poly_eq_rankPoly` identifies `P_A` with the local Siegel
series `1 + Σ c_j X^j` at a good prime.
-/

@[expose] public section

open Matrix Finset Complex
open scoped Real

namespace TauTrack.Siegel

section General

variable {p : ℕ} [hp : Fact p.Prime]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `⟨A, S⟩ = Σ A_ij S_ij` over `𝔽_p`. -/
def pairF (A S : Matrix ι ι (ZMod p)) : ZMod p := ∑ i, ∑ j, A i j * S i j

open Classical in
/-- `P_A(X) = Σ_{S symmetric} e(⟨A, S⟩/p) X^{rank S}`. -/
noncomputable def rankPoly (A : Matrix ι ι (ZMod p)) (X : ℂ) : ℂ :=
  ∑ S ∈ (univ.filter fun S : Matrix ι ι (ZMod p) ↦ S.IsSymm),
    (ZMod.stdAddChar (pairF A S) : ℂ) * X ^ S.rank

open Classical in
/-- `|S 𝔽_pⁿ| = p^{rank S}` for any finite index types. -/
theorem card_image_mulVec {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m ι (ZMod p)) :
    #(univ.image fun x : ι → ZMod p ↦ S *ᵥ x) = p ^ S.rank := by
  rw [← finrank_range_mulVecLin]
  calc #(univ.image fun x : ι → ZMod p ↦ S *ᵥ x)
        = Fintype.card (LinearMap.range S.mulVecLin) :=
          (Fintype.card_of_subtype _ fun y ↦ by simp [LinearMap.mem_range]).symm
    _ = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) (LinearMap.range S.mulVecLin) :=
          Module.card_eq_pow_finrank
    _ = _ := by rw [ZMod.card]

/-- The rank of a block-diagonal matrix is the sum of the ranks. -/
theorem rank_fromBlocks_diag (D : Matrix ι ι (ZMod p)) (E : Matrix κ κ (ZMod p)) :
    (fromBlocks D 0 0 E).rank = D.rank + E.rank := by
  classical
  have h : #(univ.image fun x : ι ⊕ κ → ZMod p ↦ fromBlocks D 0 0 E *ᵥ x) =
      #(univ.image fun x : ι → ZMod p ↦ D *ᵥ x) * #(univ.image fun x : κ → ZMod p ↦ E *ᵥ x) := by
    rw [← Finset.card_product]
    let e := Equiv.sumArrowEquivProdArrow ι κ (ZMod p)
    have hmap : (univ.image fun x : ι ⊕ κ → ZMod p ↦ fromBlocks D 0 0 E *ᵥ x).map e.toEmbedding =
        (univ.image fun x : ι → ZMod p ↦ D *ᵥ x) ×ˢ (univ.image fun x : κ → ZMod p ↦ E *ᵥ x) := by
      ext ⟨u, v⟩
      simp only [mem_map, mem_image, mem_univ, true_and, mem_product, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, hx⟩
        have h1 : (fromBlocks D 0 0 E *ᵥ x) ∘ Sum.inl = u := congrArg Prod.fst hx
        have h2 : (fromBlocks D 0 0 E *ᵥ x) ∘ Sum.inr = v := congrArg Prod.snd hx
        refine ⟨⟨x ∘ Sum.inl, ?_⟩, ⟨x ∘ Sum.inr, ?_⟩⟩
        · rw [← h1]; funext i; simp [fromBlocks_mulVec]
        · rw [← h2]; funext i; simp [fromBlocks_mulVec]
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨_, ⟨Sum.elim a b, rfl⟩, Prod.ext ?_ ?_⟩
        · change (fromBlocks D 0 0 E *ᵥ Sum.elim a b) ∘ Sum.inl = u
          rw [← ha]; funext i; simp [fromBlocks_mulVec]
        · change (fromBlocks D 0 0 E *ᵥ Sum.elim a b) ∘ Sum.inr = v
          rw [← hb]; funext i; simp [fromBlocks_mulVec]
    rw [← hmap, card_map]
  rw [card_image_mulVec, card_image_mulVec, card_image_mulVec, ← pow_add] at h
  exact Nat.pow_right_injective hp.out.two_le h

/-- Congruence keeps the rank. -/
theorem rank_congr (S g : Matrix ι ι (ZMod p)) (hg : IsUnit g.det) :
    (g * S * gᵀ).rank = S.rank := by
  rw [rank_mul_eq_left_of_isUnit_det gᵀ _ (by rwa [det_transpose]),
    rank_mul_eq_right_of_isUnit_det g S hg]

/-- **The range of a symmetric matrix is the orthogonal of its kernel.** -/
theorem mem_range_of_perp_ker {S : Matrix κ κ (ZMod p)} (hS : S.IsSymm) {x : κ → ZMod p}
    (hx : ∀ q, S *ᵥ q = 0 → q ⬝ᵥ x = 0) : ∃ r, S *ᵥ r = x := by
  let φ : Module.Dual (ZMod p) (κ → ZMod p) :=
    { toFun := fun y ↦ x ⬝ᵥ y
      map_add' := fun a b ↦ dotProduct_add x a b
      map_smul' := fun c a ↦ by simp [dotProduct_smul] }
  have hφ : φ ∈ (LinearMap.ker S.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [LinearMap.mem_ker, mulVecLin_apply] at hw
    change x ⬝ᵥ w = 0
    rw [dotProduct_comm]
    exact hx w hw
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨χ, hχ⟩ := hφ
  refine ⟨fun i ↦ χ (Pi.single i 1), ?_⟩
  funext k
  have h1 := LinearMap.congr_fun hχ (Pi.single k 1)
  simp only [LinearMap.dualMap_apply, mulVecLin_apply] at h1
  change χ (S *ᵥ Pi.single k 1) = x ⬝ᵥ Pi.single k 1 at h1
  rw [dotProduct_single, mul_one, mulVec_single_one] at h1
  rw [← h1]
  have : S.col k = ∑ i, S k i • Pi.single i 1 := by
    funext j
    simp only [col_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    exact hS.apply k j
  rw [this, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct]

end General

/-! ## The border of a bordered symmetric matrix -/

section Border

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem isUnit_det_unipotent (P : Matrix (Fin 2) κ (ZMod p)) :
    IsUnit (fromBlocks (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) P 0 (1 : Matrix κ κ (ZMod p))).det := by
  rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
  exact isUnit_one

/-- A congruence by `[[1, P], [0, 1]]` with `S'Pᵀ = 0` moves `M` to `M + PNᵀ + NPᵀ` and keeps the
rank. -/
theorem rank_bord_shift {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (N P : Matrix (Fin 2) κ (ZMod p)) (hP : S' * Pᵀ = 0) :
    (fromBlocks (M + (P * Nᵀ + N * Pᵀ)) N Nᵀ S').rank = (fromBlocks M N Nᵀ S').rank := by
  have hPS : P * S' = 0 := by
    have := congrArg transpose hP
    rwa [transpose_mul, transpose_transpose, hS.eq, transpose_zero] at this
  have e : fromBlocks (M + (P * Nᵀ + N * Pᵀ)) N Nᵀ S' =
      fromBlocks 1 P 0 1 * fromBlocks M N Nᵀ S' * (fromBlocks 1 P 0 1)ᵀ := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.mul_one, Matrix.mul_zero, add_zero,
      transpose_one, transpose_zero, hPS, hP]
    exact ⟨by rw [add_assoc], trivial, trivial, trivial⟩
  rw [e, rank_congr _ _ (isUnit_det_unipotent P)]

/-- If `N = RS'`, a congruence clears the border: the rank is `rank(M − RS'Rᵀ) + rank S'`. -/
theorem rank_bord_clear {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (R : Matrix (Fin 2) κ (ZMod p)) :
    (fromBlocks M (R * S') (R * S')ᵀ S').rank = (M - R * S' * Rᵀ).rank + S'.rank := by
  have e : fromBlocks (M - R * S' * Rᵀ) 0 0 S' =
      fromBlocks 1 (-R) 0 1 * fromBlocks M (R * S') (R * S')ᵀ S' * (fromBlocks 1 (-R) 0 1)ᵀ := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.mul_one, Matrix.mul_zero,
      transpose_one, transpose_zero, transpose_neg, transpose_mul, hS.eq, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_, trivial⟩
    · abel_nf; simp
    · abel
    · abel
  rw [← rank_fromBlocks_diag, e, rank_congr _ _ (isUnit_det_unipotent (-R))]

open Classical in
/-- The `2 × 2` symmetric matrices. -/
noncomputable def sym2 (p : ℕ) [Fact p.Prime] : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  univ.filter fun M ↦ M.IsSymm

/-- The hyperbolic plane's own sum `Σ_{M ∈ Sym₂} e(M₀₁/p) X^{rank M}`. -/
noncomputable def hypBase (p : ℕ) [Fact p.Prime] (X : ℂ) : ℂ :=
  ∑ M ∈ sym2 p, (ZMod.stdAddChar (M 0 1) : ℂ) * X ^ M.rank

/-- **A border row not orthogonal to `ker S'` cancels the sum over `M`.** -/
theorem border_eq_zero {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (X : ℂ)
    (N : Matrix (Fin 2) κ (ZMod p)) {q : κ → ZMod p} (hq : S' *ᵥ q = 0)
    (hqn : q ⬝ᵥ N 1 ≠ 0 ∨ N 0 ⬝ᵥ q ≠ 0) :
    ∑ M ∈ sym2 p, (ZMod.stdAddChar (M 0 1) : ℂ) * X ^ (fromBlocks M N Nᵀ S').rank = 0 := by
  obtain ⟨P, hP, hΔ⟩ : ∃ P : Matrix (Fin 2) κ (ZMod p), S' * Pᵀ = 0 ∧ (P * Nᵀ + N * Pᵀ) 0 1 ≠ 0 := by
    have hcol : ∀ j : Fin 2, S' * (Matrix.of fun a k ↦ if a = j then q k else 0)ᵀ = 0 := by
      intro j
      ext k a
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
      by_cases ha : a = j
      · simpa [ha, mulVec, dotProduct] using congrFun hq k
      · simp [ha]
    rcases hqn with h | h
    · refine ⟨Matrix.of fun a k ↦ if a = 0 then q k else 0, hcol 0, ?_⟩
      simpa [Matrix.mul_apply, dotProduct] using h
    · refine ⟨Matrix.of fun a k ↦ if a = 1 then q k else 0, hcol 1, ?_⟩
      simpa [Matrix.mul_apply, dotProduct] using h
  set Δ := P * Nᵀ + N * Pᵀ with hΔdef
  have hΔs : Δ.IsSymm := by
    unfold Matrix.IsSymm
    rw [hΔdef, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      add_comm]
  refine sum_eq_zero_of_bij_shift _ _ (fun M ↦ M + Δ) (fun M ↦ M - Δ) ?_ ?_ ?_ ?_
    (stdAddChar_ne_one hΔ) ?_
  · intro M hM
    simp only [sym2, mem_filter, mem_univ, true_and] at hM ⊢
    exact hM.add hΔs
  · intro M hM
    simp only [sym2, mem_filter, mem_univ, true_and] at hM ⊢
    exact hM.sub hΔs
  · intro M _; simp
  · intro M _; simp
  · intro M _
    simp only [Matrix.add_apply, AddChar.map_add_eq_mul]
    rw [rank_bord_shift hS M N P hP]
    ring

/-- **A border in the range clears**: if `N = RS'`, the sum over `M` is
`e((RS'Rᵀ)₀₁/p) X^{rank S'}` times the hyperbolic plane's own sum. -/
theorem border_of_range {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (X : ℂ)
    (R : Matrix (Fin 2) κ (ZMod p)) :
    ∑ M ∈ sym2 p, (ZMod.stdAddChar (M 0 1) : ℂ) * X ^ (fromBlocks M (R * S') (R * S')ᵀ S').rank =
      ZMod.stdAddChar ((R * S' * Rᵀ) 0 1) * X ^ S'.rank * hypBase p X := by
  set C := R * S' * Rᵀ with hC
  have hCs : C.IsSymm := by
    unfold Matrix.IsSymm
    rw [hC, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  simp only [rank_bord_clear hS]
  unfold hypBase
  rw [mul_sum]
  refine Finset.sum_nbij' (fun M ↦ M - C) (fun M ↦ M + C) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    simp only [sym2, mem_filter, mem_univ, true_and] at hM ⊢
    exact hM.sub hCs
  · intro M hM
    simp only [sym2, mem_filter, mem_univ, true_and] at hM ⊢
    exact hM.add hCs
  · intro M _; simp
  · intro M _; simp
  · intro M _
    simp only [Matrix.sub_apply]
    rw [show M 0 1 = (M 0 1 - C 0 1) + C 0 1 by ring, AddChar.map_add_eq_mul, pow_add]
    simp only [add_sub_cancel_right]
    ring

/-- The isotropic vectors of the hyperbolic plane `x₁x₂`: `2(p − 1)` nonzero ones. -/
theorem card_hyp_iso :
    #((univ.filter fun v : Fin 2 → ZMod p ↦ v ≠ 0).filter fun v ↦ v 0 * v 1 = 0) = 2 * (p - 1) := by
  classical
  rw [Finset.filter_filter, Finset.card_filter,
    ← (piFinTwoEquiv fun _ ↦ ZMod p).symm.sum_comp, Fintype.sum_prod_type]
  have hz : ∀ a b : ZMod p, ((piFinTwoEquiv fun _ ↦ ZMod p).symm (a, b) ≠ 0 ∧
      (piFinTwoEquiv fun _ ↦ ZMod p).symm (a, b) 0 * (piFinTwoEquiv fun _ ↦ ZMod p).symm (a, b) 1 = 0) ↔
      (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
    intro a b
    simp only [piFinTwoEquiv_symm_apply, ne_eq, funext_iff, Pi.zero_apply, mul_eq_zero]
    rw [Fin.forall_fin_two]
    simp only [Fin.cons_zero, Fin.cons_one]
    tauto
  simp only [hz]
  rw [Fintype.sum_eq_add_sum_compl 0]
  have h1 : ∑ b : ZMod p, (if (0:ZMod p) = 0 ∧ b ≠ 0 ∨ (0:ZMod p) ≠ 0 ∧ b = 0 then 1 else 0) = p - 1 := by
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    rw [← Finset.card_filter, Finset.filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]
  have h2 : ∀ a ∈ ({0}ᶜ : Finset (ZMod p)),
      ∑ b : ZMod p, (if a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = 0 then 1 else 0) = 1 := by
    intro a ha
    have ha' : a ≠ 0 := by simpa using ha
    simp only [ha', false_and, ne_eq, not_false_eq_true, true_and, false_or]
    rw [Fintype.sum_ite_eq']
  rw [h1, sum_congr rfl h2, sum_const, smul_eq_mul, mul_one, card_compl, card_singleton,
    ZMod.card]
  omega

/-- The coefficient matrix `!![0, 1; 0, 0]` of the hyperbolic plane `x₁x₂`. -/
def hypA : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

theorem hypA_good : ¬ (p : ℤ) ∣ (hypA + hypAᵀ).det := by
  have : (hypA + hypAᵀ).det = -1 := by
    rw [show hypA + hypAᵀ = !![0, 1; 1, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> rfl, det_fin_two_of]
    norm_num
  rw [this, dvd_neg]
  intro h
  have h' : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h'))

theorem pairQ_hypA (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : pairQ hypA M = M 0 1 := by
  simp [pairQ, hypA, Fin.sum_univ_two]

theorem rankSum_hypA_one : rankSum hypA p 1 = p - 1 := by
  classical
  have h := siegelCoeff_one_rule (p := p) hypA hypA_good
  have hq : ∀ v : Fin 2 → ZMod p, quadA (hypA.map (Int.cast : ℤ → ZMod p)) v = v 0 * v 1 := by
    intro v; simp [quadA, hypA, Fin.sum_univ_two]
  simp only [hq] at h
  rw [card_hyp_iso, siegelCoeff_eq_rankSum hypA hypA_good le_rfl] at h
  have hp1 : (1 : ℕ) ≤ p := hp.out.one_lt.le
  push_cast [hp1] at h
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')
  apply mul_left_cancel₀ hne
  rw [h]; ring

theorem rankSum_hypA_two : rankSum hypA p 2 = -p := by
  have h := sum_rankSum_eq_zero (p := p) hypA hypA_good (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rankSum_zero,
    rankSum_hypA_one] at h
  linear_combination h

/-- **The hyperbolic plane's own sum**: `Σ_{M ∈ Sym₂(𝔽_p)} e(M₀₁/p) X^{rank M} = (1 − X)(1 + pX)`. -/
theorem hypBase_eq (X : ℂ) : hypBase p X = (1 - X) * (1 + p * X) := by
  classical
  have e : hypBase p X = ∑ j ∈ range 3, rankSum hypA p j * X ^ j := by
    unfold hypBase rankSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := Matrix.rank) (t := range 3)
      fun S _ ↦ mem_range.mpr (by have := rank_le_width S; omega)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_mul]
    refine sum_congr (by rfl) fun M hM ↦ ?_
    rw [(mem_filter.mp hM).2, pairQ_hypA]
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rankSum_zero,
    rankSum_hypA_one, rankSum_hypA_two]
  ring

end Border

/-! ## The border sum -/

section BorderSum

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem dot_mulVec_symm {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (r y : κ → ZMod p) :
    r ⬝ᵥ (S' *ᵥ y) = (S' *ᵥ r) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

open Classical in
/-- **Characters on the range of a symmetric matrix**: `y ↦ e(r·y/p)` is trivial on `im S'` exactly
when `S'r = 0`. -/
theorem sum_range_char {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (r : κ → ZMod p) :
    ∑ w ∈ univ.image (S' *ᵥ ·), (ZMod.stdAddChar (r ⬝ᵥ w) : ℂ) =
      if S' *ᵥ r = 0 then (p : ℂ) ^ S'.rank else 0 := by
  split_ifs with h
  · have : ∀ w ∈ univ.image (S' *ᵥ ·), (ZMod.stdAddChar (r ⬝ᵥ w) : ℂ) = 1 := by
      intro w hw
      obtain ⟨y, -, rfl⟩ := mem_image.mp hw
      rw [dot_mulVec_symm hS, h, zero_dotProduct, AddChar.map_zero_eq_one]
    rw [sum_congr rfl this, sum_const, card_image_mulVec, nsmul_eq_mul, mul_one, Nat.cast_pow]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hz : r ⬝ᵥ (S' *ᵥ Pi.single k 1) ≠ 0 := by
      rw [dot_mulVec_symm hS, dotProduct_single, mul_one]
      simpa using hk
    refine sum_eq_zero_of_bij_shift _ _ (fun w ↦ w + S' *ᵥ Pi.single k 1)
      (fun w ↦ w - S' *ᵥ Pi.single k 1) ?_ ?_ ?_ ?_ (stdAddChar_ne_one hz) ?_
    · intro w hw
      obtain ⟨y, -, rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨y + Pi.single k 1, mem_univ _, by rw [mulVec_add]⟩
    · intro w hw
      obtain ⟨y, -, rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨y - Pi.single k 1, mem_univ _, by rw [mulVec_sub]⟩
    · intro w _; simp
    · intro w _; simp
    · intro w _
      rw [dotProduct_add, AddChar.map_add_eq_mul, mul_comm]

open Classical in
/-- A chosen preimage under `S'` (zero off the range). -/
noncomputable def preim (S' : Matrix κ κ (ZMod p)) (u : κ → ZMod p) : κ → ZMod p :=
  if h : ∃ r, S' *ᵥ r = u then h.choose else 0

theorem mulVec_preim {S' : Matrix κ κ (ZMod p)} {u : κ → ZMod p} (h : ∃ r, S' *ᵥ r = u) :
    S' *ᵥ preim S' u = u := by
  unfold preim
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

open Classical in
/-- **The sum over `M` for a fixed border `N = (u, w)`.** -/
theorem border_pair {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (X : ℂ) (u w : κ → ZMod p) :
    ∑ M ∈ sym2 p, (ZMod.stdAddChar (M 0 1) : ℂ) *
        X ^ (fromBlocks M (Matrix.of ![u, w]) (Matrix.of ![u, w])ᵀ S').rank =
      if (∃ r, S' *ᵥ r = u) ∧ (∃ r, S' *ᵥ r = w) then
        ZMod.stdAddChar (preim S' w ⬝ᵥ u) * X ^ S'.rank * hypBase p X else 0 := by
  split_ifs with h
  · obtain ⟨hu, hw⟩ := h
    have hrow : ∀ v : κ → ZMod p, (∃ r, S' *ᵥ r = v) → ∀ k, v k = ∑ l, preim S' v l * S' l k := by
      intro v hv k
      conv_lhs => rw [← mulVec_preim hv]
      simp only [mulVec, dotProduct]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [mul_comm]
      congr 1
      exact hS.apply l k
    set R : Matrix (Fin 2) κ (ZMod p) := Matrix.of ![preim S' u, preim S' w] with hR
    have hN : Matrix.of ![u, w] = R * S' := by
      ext a k
      fin_cases a
      · simp only [hR, Matrix.mul_apply, Matrix.of_apply]
        simpa using hrow u hu k
      · simp only [hR, Matrix.mul_apply, Matrix.of_apply]
        simpa using hrow w hw k
    have hval : (R * S' * Rᵀ) 0 1 = preim S' w ⬝ᵥ u := by
      rw [Matrix.mul_apply, ← hN]
      simp only [hR, Matrix.of_apply, transpose_apply, dotProduct]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hN, border_of_range hS X R, hval]
  · have hne : ∃ q, S' *ᵥ q = 0 ∧ (q ⬝ᵥ w ≠ 0 ∨ u ⬝ᵥ q ≠ 0) := by
      by_contra hc
      push Not at hc
      apply h
      exact ⟨mem_range_of_perp_ker hS fun q hq ↦ by rw [dotProduct_comm]; exact (hc q hq).2,
        mem_range_of_perp_ker hS fun q hq ↦ (hc q hq).1⟩
    obtain ⟨q, hq, hqn⟩ := hne
    exact border_eq_zero hS X _ hq hqn

/-- **The border sum**: `Σ_{N, M} e(M₀₁/p) X^{rank [[M, N], [Nᵀ, S']]} = (pX)^{rank S'} · (1 − X)(1 + pX)`
(the last factor as `hypBase`). -/
theorem border_sum {S' : Matrix κ κ (ZMod p)} (hS : S'.IsSymm) (X : ℂ) :
    ∑ N : Matrix (Fin 2) κ (ZMod p), ∑ M ∈ sym2 p,
        (ZMod.stdAddChar (M 0 1) : ℂ) * X ^ (fromBlocks M N Nᵀ S').rank =
      (p : ℂ) ^ S'.rank * X ^ S'.rank * hypBase p X := by
  classical
  have e : ∀ f : Matrix (Fin 2) κ (ZMod p) → ℂ,
      ∑ N, f N = ∑ u : κ → ZMod p, ∑ w : κ → ZMod p, f (Matrix.of ![u, w]) := by
    intro f
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ κ → ZMod p) _ _ fun N ↦ ?_
    congr 1
    ext a k
    fin_cases a <;> rfl
  rw [e (fun N ↦ ∑ M ∈ sym2 p, (ZMod.stdAddChar (M 0 1) : ℂ) * X ^ (fromBlocks M N Nᵀ S').rank)]
  simp only [border_pair hS X]
  rw [Finset.sum_comm]
  have hw : ∀ w : κ → ZMod p, (∑ u : κ → ZMod p,
      if (∃ r, S' *ᵥ r = u) ∧ (∃ r, S' *ᵥ r = w) then
        (ZMod.stdAddChar (preim S' w ⬝ᵥ u) : ℂ) * X ^ S'.rank * hypBase p X else 0) =
      if w = 0 then (p : ℂ) ^ S'.rank * X ^ S'.rank * hypBase p X else 0 := by
    intro w
    by_cases hw : ∃ r, S' *ᵥ r = w
    · simp only [hw, and_true]
      have hf : (univ.filter fun u : κ → ZMod p ↦ ∃ r, S' *ᵥ r = u) = univ.image (S' *ᵥ ·) := by
        ext u; simp
      rw [← Finset.sum_filter, hf, ← sum_mul, ← sum_mul, sum_range_char hS, mulVec_preim hw]
      split_ifs <;> simp
    · have : w ≠ 0 := fun h0 ↦ hw ⟨0, by rw [h0, mulVec_zero]⟩
      simp [hw, this]
  rw [sum_congr rfl fun w _ ↦ hw w]
  simp

end BorderSum

/-! ## The hyperbolic step -/

section Step

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The hyperbolic plane `x₁x₂` over `𝔽_p`. -/
def hypF (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := hypA.map (Int.cast : ℤ → ZMod p)

omit [DecidableEq κ] in
theorem pairF_hyp_block (A' : Matrix κ κ (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (N : Matrix (Fin 2) κ (ZMod p)) (S' : Matrix κ κ (ZMod p)) :
    pairF (fromBlocks (hypF p) 0 0 A') (fromBlocks M N Nᵀ S') = M 0 1 + pairF A' S' := by
  simp [pairF, Fintype.sum_sum_type, hypF, hypA, Fin.sum_univ_two]

open Classical in
/-- **The hyperbolic step**: `P_{H ⊥ A'}(X) = (1 − X)(1 + pX) · P_{A'}(pX)` for every `A'` and every
prime `p` (`p = 2` and degenerate `A'` included). -/
theorem rankPoly_hyp (A' : Matrix κ κ (ZMod p)) (X : ℂ) :
    rankPoly (fromBlocks (hypF p) 0 0 A') X = (1 - X) * (1 + p * X) * rankPoly A' (p * X) := by
  set symK := (univ.filter fun S : Matrix κ κ (ZMod p) ↦ S.IsSymm)
  have e : rankPoly (fromBlocks (hypF p) 0 0 A') X =
      ∑ x ∈ symK ×ˢ ((univ : Finset (Matrix (Fin 2) κ (ZMod p))) ×ˢ sym2 p),
        (ZMod.stdAddChar (pairF (fromBlocks (hypF p) 0 0 A')
          (fromBlocks x.2.2 x.2.1 x.2.1ᵀ x.1)) : ℂ) *
          X ^ (fromBlocks x.2.2 x.2.1 x.2.1ᵀ x.1).rank := by
    unfold rankPoly
    symm
    refine Finset.sum_nbij' (fun x ↦ fromBlocks x.2.2 x.2.1 x.2.1ᵀ x.1)
      (fun S ↦ (S.toBlocks₂₂, S.toBlocks₁₂, S.toBlocks₁₁)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [symK, sym2, mem_product, mem_filter, mem_univ, true_and] at hx
      simp only [mem_filter, mem_univ, true_and]
      exact IsSymm.fromBlocks hx.2 rfl hx.1
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      rw [← fromBlocks_toBlocks S, isSymm_fromBlocks_iff] at hS
      simp only [symK, sym2, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨hS.2.2.2, hS.1⟩
    · intro x _
      simp
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      have h := hS
      rw [← fromBlocks_toBlocks S, isSymm_fromBlocks_iff] at h
      simp only
      rw [h.2.1]
      exact fromBlocks_toBlocks S
  rw [e, Finset.sum_product, mul_comm, ← hypBase_eq, rankPoly, sum_mul]
  refine sum_congr rfl fun S' hS' ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hS'
  rw [Finset.sum_product]
  simp only [pairF_hyp_block, AddChar.map_add_eq_mul]
  have : ∀ N : Matrix (Fin 2) κ (ZMod p), ∑ M ∈ sym2 p,
      (ZMod.stdAddChar (M 0 1) : ℂ) * ZMod.stdAddChar (pairF A' S') *
        X ^ (fromBlocks M N Nᵀ S').rank =
      ZMod.stdAddChar (pairF A' S') * ∑ M ∈ sym2 p,
        (ZMod.stdAddChar (M 0 1) : ℂ) * X ^ (fromBlocks M N Nᵀ S').rank := by
    intro N
    rw [mul_sum]
    exact sum_congr rfl fun M _ ↦ by ring
  rw [sum_congr rfl fun N _ ↦ this N, ← mul_sum, border_sum hS' X, mul_pow]
  ring

end Step

/-! ## The link to the Siegel coefficients and the base cases -/

section Base

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem pairF_map (A : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) (ZMod p)) :
    pairF (A.map (Int.cast : ℤ → ZMod p)) S = pairQ A S := rfl

/-- `P_A(X) = Σ_j R_j X^j` with `R_j` the rank sums of SingularSeries/GenusClimb. -/
theorem rankPoly_eq_rankSum (A : Matrix (Fin n) (Fin n) ℤ) (X : ℂ) :
    rankPoly (A.map (Int.cast : ℤ → ZMod p)) X = ∑ j ∈ range (n + 1), rankSum A p j * X ^ j := by
  classical
  unfold rankPoly rankSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := Matrix.rank) (t := range (n + 1))
    fun S _ ↦ mem_range.mpr (by have := rank_le_width S; omega)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  refine sum_congr (by rfl) fun M hM ↦ ?_
  rw [(mem_filter.mp hM).2, pairF_map]

/-- **The local Siegel series at a good prime is `P_A`**:
`1 + Σ_{j=1}^{n} c_j X^j = P_A(X)`. -/
theorem siegel_poly_eq_rankPoly (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    (X : ℂ) :
    1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) * X ^ (j + 1) =
      rankPoly (A.map (Int.cast : ℤ → ZMod p)) X := by
  rw [rankPoly_eq_rankSum, sum_range_succ', rankSum_zero, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun j _ ↦ by rw [siegelCoeff_eq_rankSum A hA (by omega)]

omit hp in
theorem rankPoly_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] [Fact p.Prime]
    (A : Matrix ι ι (ZMod p)) (X : ℂ) : rankPoly A X = 1 := by
  classical
  unfold rankPoly
  have : (univ.filter fun S : Matrix ι ι (ZMod p) ↦ S.IsSymm) = {0} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ ↦ Matrix.ext fun i ↦ isEmptyElim i, fun h ↦ h ▸ isSymm_zero⟩
  rw [this, sum_singleton]
  simp [pairF]

/-- **Dimension one**: `P_A(X) = 1 − X` at a good prime. -/
theorem rankPoly_dim_one (A : Matrix (Fin 1) (Fin 1) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) (X : ℂ) :
    rankPoly (A.map (Int.cast : ℤ → ZMod p)) X = 1 - X := by
  have h := sum_rankSum_eq_zero (p := p) A hA (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, rankSum_zero] at h
  rw [rankPoly_eq_rankSum]
  simp only [sum_range_succ, sum_range_zero, zero_add, rankSum_zero, pow_zero, pow_one]
  linear_combination X * h

/-- **An anisotropic plane**: `P_A(X) = (1 − X)(1 − pX)` at a good prime when `Q_A` has no
nonzero zero. -/
theorem rankPoly_aniso (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    (hiso : ∀ v : Fin 2 → ZMod p, quadA (A.map (Int.cast : ℤ → ZMod p)) v = 0 → v = 0) (X : ℂ) :
    rankPoly (A.map (Int.cast : ℤ → ZMod p)) X = (1 - X) * (1 - p * X) := by
  classical
  have h1 := siegelCoeff_one_rule (p := p) A hA
  have hc : ((univ.filter fun v : Fin 2 → ZMod p ↦ v ≠ 0).filter
      fun v ↦ quadA (A.map (Int.cast : ℤ → ZMod p)) v = 0) = ∅ := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    exact fun hv h0 ↦ hv (hiso v h0)
  rw [hc, card_empty, siegelCoeff_eq_rankSum A hA le_rfl] at h1
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')
  have hR1 : rankSum A p 1 = -(p + 1) := by
    apply mul_left_cancel₀ hne
    rw [h1]; push_cast; ring
  have h := sum_rankSum_eq_zero (p := p) A hA (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, rankSum_zero, hR1] at h
  rw [rankPoly_eq_rankSum]
  simp only [sum_range_succ, sum_range_zero, zero_add, rankSum_zero, hR1, pow_zero, pow_one]
  linear_combination X ^ 2 * h

end Base

/-! ## Climbing: `w` hyperbolic planes over a kernel -/

section Climb

universe u

/-- The index type of `H^w ⊥ κ`. -/
def StackIdx (κ : Type u) : ℕ → Type u
  | 0 => κ
  | w + 1 => Fin 2 ⊕ StackIdx κ w

instance instFintypeStackIdx (κ : Type u) [Fintype κ] : ∀ w, Fintype (StackIdx κ w)
  | 0 => inferInstanceAs (Fintype κ)
  | w + 1 =>
    letI := instFintypeStackIdx κ w
    inferInstanceAs (Fintype (Fin 2 ⊕ StackIdx κ w))

instance instDecEqStackIdx (κ : Type u) [DecidableEq κ] : ∀ w, DecidableEq (StackIdx κ w)
  | 0 => inferInstanceAs (DecidableEq κ)
  | w + 1 =>
    letI := instDecEqStackIdx κ w
    inferInstanceAs (DecidableEq (Fin 2 ⊕ StackIdx κ w))

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- `H^w ⊥ A₀`: `w` hyperbolic planes stacked on `A₀`. -/
def stack (A₀ : Matrix κ κ (ZMod p)) : (w : ℕ) → Matrix (StackIdx κ w) (StackIdx κ w) (ZMod p)
  | 0 => A₀
  | w + 1 => fromBlocks (hypF p) 0 0 (stack A₀ w)

/-- **Climbing all degrees by one step**:
`P_{H^w ⊥ A₀}(X) = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X) · P_{A₀}(p^w X)`, for every `A₀` and every
prime `p`. -/
theorem rankPoly_stack (A₀ : Matrix κ κ (ZMod p)) (w : ℕ) (X : ℂ) :
    rankPoly (stack A₀ w) X =
      (∏ i ∈ range w, (1 - (p : ℂ) ^ i * X) * (1 + (p : ℂ) ^ (i + 1) * X)) *
        rankPoly A₀ ((p : ℂ) ^ w * X) := by
  induction w generalizing X with
  | zero =>
    simp only [range_zero, prod_empty, one_mul, pow_zero]
    rfl
  | succ w ih =>
    show rankPoly (fromBlocks (hypF p) 0 0 (stack A₀ w)) X = _
    rw [rankPoly_hyp, ih, prod_range_succ']
    simp only [pow_zero, one_mul, zero_add, pow_one]
    rw [show (p : ℂ) ^ w * (p * X) = p ^ (w + 1) * X by ring]
    rw [show ∏ i ∈ range w, (1 - (p : ℂ) ^ i * (p * X)) * (1 + (p : ℂ) ^ (i + 1) * (p * X)) =
        ∏ i ∈ range w, (1 - (p : ℂ) ^ (i + 1) * X) * (1 + (p : ℂ) ^ (i + 1 + 1) * X) from
      prod_congr rfl fun i _ ↦ by ring]
    ring

omit hp in
theorem prod_climb_odd (w : ℕ) (X : ℂ) :
    (∏ i ∈ range w, (1 - (p : ℂ) ^ i * X) * (1 + (p : ℂ) ^ (i + 1) * X)) * (1 - (p : ℂ) ^ w * X) =
      (1 - X) * ∏ i ∈ range w, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [prod_range_succ, prod_range_succ]
    linear_combination (1 + (p : ℂ) ^ (w + 1) * X) * (1 - (p : ℂ) ^ (w + 1) * X) * ih

/-- **Odd degree** `n = 2w + 1` (kernel of dimension one) at a good prime:
`P(X) = (1 − X) Π_{i=1}^{w} (1 − p^{2i} X²)`. -/
theorem rankPoly_stack_odd (A₀ : Matrix (Fin 1) (Fin 1) ℤ) (hA : ¬ (p : ℤ) ∣ (A₀ + A₀ᵀ).det)
    (w : ℕ) (X : ℂ) :
    rankPoly (stack (A₀.map (Int.cast : ℤ → ZMod p)) w) X =
      (1 - X) * ∏ i ∈ range w, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  rw [rankPoly_stack, rankPoly_dim_one A₀ hA, prod_climb_odd]

/-- **Even degree, split** `n = 2w` (no kernel): `P(X) = Π_{i<w} (1 − p^i X)(1 + p^{i+1} X)`;
for `w ≥ 1` this is `(1 − X)(1 + p^w X) Π_{i=1}^{w−1} (1 − p^{2i} X²)`. -/
theorem rankPoly_stack_split {ε : Type u} [Fintype ε] [DecidableEq ε] [IsEmpty ε]
    (A₀ : Matrix ε ε (ZMod p)) (w : ℕ) (X : ℂ) :
    rankPoly (stack A₀ (w + 1)) X =
      (1 - X) * (1 + (p : ℂ) ^ (w + 1) * X) * ∏ i ∈ range w, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  rw [rankPoly_stack, rankPoly_empty, mul_one, prod_range_succ]
  linear_combination (1 + (p : ℂ) ^ (w + 1) * X) * prod_climb_odd (p := p) w X

/-- **Even degree, non-split** `n = 2w + 2` (anisotropic plane as kernel) at a good prime:
`P(X) = (1 − X)(1 − p^{w+1} X) Π_{i=1}^{w} (1 − p^{2i} X²)`. -/
theorem rankPoly_stack_nonsplit (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬ (p : ℤ) ∣ (A₀ + A₀ᵀ).det)
    (hiso : ∀ v : Fin 2 → ZMod p, quadA (A₀.map (Int.cast : ℤ → ZMod p)) v = 0 → v = 0)
    (w : ℕ) (X : ℂ) :
    rankPoly (stack (A₀.map (Int.cast : ℤ → ZMod p)) w) X =
      (1 - X) * (1 - (p : ℂ) ^ (w + 1) * X) *
        ∏ i ∈ range w, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  rw [rankPoly_stack, rankPoly_aniso A₀ hA hiso]
  linear_combination (1 - (p : ℂ) ^ (w + 1) * X) * prod_climb_odd (p := p) w X

end Climb

end TauTrack.Siegel
