module

public import TauTrack.HodgeStructures.IsotropicLine
public import TauCeti.Geometry.Hodge.Prod
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Tactic

/-!
# The 404 Hodge classes of `X × X` from Künneth pieces

For the Fermat quartic `X` (a K3 surface), Künneth and `H²(X, ℚ) = NS ⊕ T` give

`H⁴(X × X) = (H⁰ ⊗ H⁴ ⊕ H⁴ ⊗ H⁰) ⊕ NS ⊗ NS ⊕ (NS ⊗ T ⊕ T ⊗ NS) ⊕ T ⊗ T`,

of ranks `2 + 400 + 80 + 4 = 486 = b₄(X × X)`, and of Hodge types `(2,2)`, `(2,2)`, `(3,1) + (1,3)` and
`(4,0) + (2,2) + (0,4)`. This file builds a Hodge structure of each type, sums them with TauCeti's direct
sum, and counts Hodge classes: **`2 + 400 + 0 + 2 = 404`**.

* `mem_hodgeClasses_prod`, `hodgeClassesProdEquiv`: **the Hodge classes of a direct sum are the pairs of
  Hodge classes** (TauCeti's `prod_piece`).
* `pureHodgeStructure l k`: weight `2k`, all of type `(k,k)`; `hodgeClasses_pure_eq_top`: **every class is a
  Hodge class.**
* `offHodgeStructure l k`: weight `2k`, type `(k+1,k−1) + (k−1,k+1)`; `subsingleton_hodgeClasses_off`: **no
  Hodge classes.**
* `kunnethModel`: `pure (rank 2) ⊕ pure (rank 400) ⊕ off (rank 80) ⊕ hodgeTT` (stage 9(c)), weight 4.
  `finrank_hodgeClasses_kunnethModel`: **404**.
* `finrank_hodgeClasses_of_equiv_kunnethModel`: for any Hodge structure whose Hodge classes match the model's
  (the named hypothesis `hKunneth`, which packages the geometric input: Künneth, `H¹ = H³ = 0`,
  `H²(X, ℚ) = NS ⊕ T` with `NS` of rank 20 and type `(1,1)`, `T` the structure `hodgeT` of stage 9(c)),
  **the rank of the Hodge classes is 404**.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.FermatVarieties

open TauTrack.HodgeStructures

open TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-! ## Direct sums -/

section Prod

variable {V V' Vℂ V'ℂ : Type*} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ιℂ : V →ₗ[ℤ] Vℂ} {ι'ℂ : V' →ₗ[ℤ] V'ℂ}
  {hℂ : IsBaseChange ℂ ιℂ} {h'ℂ : IsBaseChange ℂ ι'ℂ} {n : ℤ}

/-- **The direct sum of two Hodge structures on lattices** (TauCeti's `HodgeStructureOn.prod`). -/
noncomputable def hsProd (hs : HodgeStructure hℂ n) (hs' : HodgeStructure h'ℂ n) :
    HodgeStructure (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) n :=
  hs.prod hs' (latticeConjugation_prodMap_toEquiv_apply hℂ h'ℂ)

/-- **Hodge classes of a direct sum are pairs of Hodge classes.** -/
theorem mem_hodgeClasses_prod (hs : HodgeStructure hℂ n) (hs' : HodgeStructure h'ℂ n) (k : ℤ)
    (x : V × V') :
    x ∈ hodgeClasses (hsProd hs hs') k ↔ x.1 ∈ hodgeClasses hs k ∧ x.2 ∈ hodgeClasses hs' k := by
  rw [mem_hodgeClasses, mem_hodgeClasses, mem_hodgeClasses]
  change (ιℂ.prodMap ι'ℂ) x ∈ (hs.prod hs' _).piece k ↔ _
  rw [HodgeStructureOn.prod_piece, Submodule.mem_prod, LinearMap.prodMap_apply]

/-- The Hodge classes of a direct sum as a product. -/
noncomputable def hodgeClassesProdEquiv (hs : HodgeStructure hℂ n) (hs' : HodgeStructure h'ℂ n)
    (k : ℤ) : hodgeClasses (hsProd hs hs') k ≃ₗ[ℤ] hodgeClasses hs k × hodgeClasses hs' k where
  toFun x := (⟨x.1.1, ((mem_hodgeClasses_prod hs hs' k x.1).mp x.2).1⟩,
    ⟨x.1.2, ((mem_hodgeClasses_prod hs hs' k x.1).mp x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), (mem_hodgeClasses_prod hs hs' k _).mpr ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Prod

variable {l : Type*} [Fintype l]

/-! ## Pure type `(k,k)` -/

/-- The filtration of weight `2k` with everything in `F^k`. -/
noncomputable def pureF (l : Type*) (k : ℕ) (p : ℤ) : Submodule ℂ (ComplexSpace l) :=
  if p ≤ k then ⊤ else ⊥

/-- **A Hodge structure of weight `2k`, all of type `(k,k)`.** -/
noncomputable def pureHodgeStructure (l : Type*) [Fintype l] (k : ℕ) :
    HodgeStructure (isBaseChange_latticeToComplex l) (2 * (k : ℤ)) where
  F := pureF l k
  F_antitone := by
    intro p q hpq
    simp only [pureF]
    split_ifs <;> first | exact le_top | exact bot_le | omega
  F_top := ⟨k, by simp [pureF]⟩
  opposed p := by
    rcases le_or_gt p k with h | h
    · rw [show pureF l k p = ⊤ by simp [pureF, h],
        show pureF l k (2 * k + 1 - p) = ⊥ by simp [pureF]; omega, Submodule.map_bot]
      exact isCompl_top_bot
    · rw [show pureF l k p = ⊥ by simp [pureF]; omega,
        show pureF l k (2 * k + 1 - p) = ⊤ by simp [pureF]; omega, map_conj_top']
      exact isCompl_bot_top

/-- **Every lattice vector is a Hodge class.** -/
theorem hodgeClasses_pure_eq_top (k : ℕ) : hodgeClasses (pureHodgeStructure l k) k = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_hodgeClasses_iff_F _ (by ring)]
  change _ ∈ pureF l k k
  simp [pureF]

/-- The Hodge classes of the pure structure are the whole lattice. -/
noncomputable def pureEquiv (k : ℕ) :
    hodgeClasses (pureHodgeStructure l k) k ≃ₗ[ℤ] StandardWeightOne.Lattice l :=
  (LinearEquiv.ofEq _ ⊤ (hodgeClasses_pure_eq_top k)).trans Submodule.topEquiv

/-! ## Type `(k+1, k−1) + (k−1, k+1)` -/

/-- `v ↦ (v_{inr j} − i v_{inl j})_j`; its kernel `A` is `H^{k+1,k−1}`. -/
noncomputable def phiA (l : Type*) : ComplexSpace l →ₗ[ℂ] (l → ℂ) where
  toFun v j := v (inr j) - I * v (inl j)
  map_add' x y := by funext j; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `v ↦ (v_{inr j} + i v_{inl j})_j`; its kernel is the conjugate `Ā`. -/
noncomputable def phiB (l : Type*) : ComplexSpace l →ₗ[ℂ] (l → ℂ) where
  toFun v j := v (inr j) + I * v (inl j)
  map_add' x y := by funext j; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype l] in
theorem mem_ker_phiA (v : ComplexSpace l) :
    v ∈ LinearMap.ker (phiA l) ↔ ∀ j, v (inr j) = I * v (inl j) := by
  simp only [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun j ↦ sub_eq_zero

omit [Fintype l] in
theorem mem_ker_phiB (v : ComplexSpace l) :
    v ∈ LinearMap.ker (phiB l) ↔ ∀ j, v (inr j) = -I * v (inl j) := by
  simp only [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun j ↦ by
    change v (inr j) + I * v (inl j) = 0 ↔ _
    constructor <;> intro h <;> linear_combination h

theorem map_conj_kerA :
    (LinearMap.ker (phiA l)).map
        (latticeConjugation (isBaseChange_latticeToComplex l)).toEquiv.toLinearMap =
      LinearMap.ker (phiB l) := by
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, latticeConjugation_std_apply',
    mem_ker_phiA, mem_ker_phiB]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    simp only [Pi.star_apply, hy j, star_mul', Complex.star_def, Complex.conj_I]
  · intro hz
    refine ⟨star z, fun j ↦ ?_, star_star z⟩
    simp only [Pi.star_apply, hz j, star_mul', Complex.star_def, Complex.conj_I, map_neg]
    ring

omit [Fintype l] in
theorem isCompl_kerA_kerB : IsCompl (LinearMap.ker (phiA l)) (LinearMap.ker (phiB l)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hA hB
    rw [mem_ker_phiA] at hA
    rw [mem_ker_phiB] at hB
    have hl : ∀ j, v (inl j) = 0 := fun j ↦ by
      have h := (hA j).symm.trans (hB j)
      have h2 : (2 * I) * v (inl j) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by simp)
    funext i
    rcases i with j | j
    · exact hl j
    · rw [hA j, hl j, mul_zero]; rfl
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨Sum.elim (fun j ↦ (v (inl j) - I * v (inr j)) / 2)
        (fun j ↦ I * ((v (inl j) - I * v (inr j)) / 2)), ?_,
      Sum.elim (fun j ↦ (v (inl j) + I * v (inr j)) / 2)
        (fun j ↦ -I * ((v (inl j) + I * v (inr j)) / 2)), ?_, ?_⟩
    · rw [mem_ker_phiA]; intro j; rfl
    · rw [mem_ker_phiB]; intro j; rfl
    · funext i
      rcases i with j | j
      · simp only [Pi.add_apply, Sum.elim_inl]; ring
      · simp only [Pi.add_apply, Sum.elim_inr]
        ring_nf
        rw [I_sq]
        ring

/-- The filtration of weight `2k` with `F^k = F^{k+1} = A`. -/
noncomputable def offF (l : Type*) (k : ℕ) (p : ℤ) : Submodule ℂ (ComplexSpace l) :=
  if p ≤ (k : ℤ) - 1 then ⊤ else if p ≤ k + 1 then LinearMap.ker (phiA l) else ⊥

/-- **A Hodge structure of weight `2k` and type `(k+1,k−1) + (k−1,k+1)`.** -/
noncomputable def offHodgeStructure (l : Type*) [Fintype l] (k : ℕ) :
    HodgeStructure (isBaseChange_latticeToComplex l) (2 * (k : ℤ)) where
  F := offF l k
  F_antitone := by
    intro p q hpq
    simp only [offF]
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  F_top := ⟨(k : ℤ) - 1, by simp [offF]⟩
  opposed p := by
    simp only [offF]
    rcases le_or_gt p ((k : ℤ) - 1) with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), Submodule.map_bot]
      exact isCompl_top_bot
    rcases le_or_gt p ((k : ℤ) + 1) with h2 | h2
    · rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega),
        map_conj_kerA]
      exact isCompl_kerA_kerB
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), map_conj_top']
      exact isCompl_bot_top

/-- **No Hodge classes of type `(k,k)`.** -/
theorem mem_hodgeClasses_off (k : ℕ) {x : StandardWeightOne.Lattice l}
    (hx : x ∈ hodgeClasses (offHodgeStructure l k) k) : x = 0 := by
  rw [mem_hodgeClasses_iff_F _ (by ring)] at hx
  change _ ∈ offF l k k at hx
  rw [show offF l k k = LinearMap.ker (phiA l) by simp [offF], mem_ker_phiA] at hx
  funext i
  have h (j : l) := hx j
  simp only [latticeToComplex_apply] at h
  rcases i with j | j
  · have him := congrArg Complex.im (h j)
    simp only [Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      zero_mul, one_mul, zero_add] at him
    change x (inl j) = 0
    exact_mod_cast him.symm
  · have hre := congrArg Complex.re (h j)
    simp only [Complex.intCast_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re,
      zero_mul, one_mul, sub_zero] at hre
    change x (inr j) = 0
    exact_mod_cast hre

theorem subsingleton_hodgeClasses_off (k : ℕ) :
    Subsingleton (hodgeClasses (offHodgeStructure l k) k) :=
  ⟨fun a b ↦ Subtype.ext ((mem_hodgeClasses_off k a.2).trans (mem_hodgeClasses_off k b.2).symm)⟩

/-! ## The Künneth model of `H⁴(X × X)` and the count -/

/-- **The Künneth model**: `H⁰⊗H⁴ ⊕ H⁴⊗H⁰` (pure, rank 2), `NS ⊗ NS` (pure, rank 400),
`NS ⊗ T ⊕ T ⊗ NS` (type `(3,1) + (1,3)`, rank 80), `T ⊗ T` (stage 9(c), rank 4); weight 4. -/
noncomputable def kunnethModel :=
  hsProd (hsProd (hsProd (pureHodgeStructure (Fin 1) 2) (pureHodgeStructure (Fin 200) 2))
    (offHodgeStructure (Fin 40) 2)) hodgeTT

/-- The Hodge classes of the model as a free module. -/
noncomputable def kunnethEquiv : hodgeClasses kunnethModel 2 ≃ₗ[ℤ]
    ((StandardWeightOne.Lattice (Fin 1) × StandardWeightOne.Lattice (Fin 200)) × (Fin 0 → ℤ)) ×
      (Fin 2 → ℤ) := by
  haveI := subsingleton_hodgeClasses_off (l := Fin 40) 2
  exact (hodgeClassesProdEquiv _ _ 2).trans
    (LinearEquiv.prodCongr
      ((hodgeClassesProdEquiv _ _ 2).trans
        (LinearEquiv.prodCongr
          ((hodgeClassesProdEquiv _ _ 2).trans (LinearEquiv.prodCongr (pureEquiv 2) (pureEquiv 2)))
          (LinearEquiv.ofSubsingleton _ _)))
      hodgeClassesTTEquiv)

/-- **The Künneth model has 404 independent Hodge classes: `2 + 400 + 0 + 2`.** -/
theorem finrank_hodgeClasses_kunnethModel :
    Module.finrank ℤ (hodgeClasses kunnethModel 2) = 404 := by
  rw [kunnethEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
  simp

/-- **`404` Hodge classes on `X × X`**, given the geometric input `hKunneth`: an isomorphism between the
Hodge classes of `H⁴(X × X)` and those of the Künneth model (Künneth, `H¹(X) = H³(X) = 0`,
`H²(X, ℚ) = NS ⊕ T` with `NS` of rank 20 and type `(1,1)`, and `T` the structure `hodgeT`). -/
theorem finrank_hodgeClasses_of_equiv_kunnethModel {V Vℂ : Type*} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (H : HodgeStructure hℂ n)
    (hKunneth : hodgeClasses H 2 ≃ₗ[ℤ] hodgeClasses kunnethModel 2) :
    Module.finrank ℤ (hodgeClasses H 2) = 404 := by
  rw [hKunneth.finrank_eq, finrank_hodgeClasses_kunnethModel]

end TauTrack.FermatVarieties
