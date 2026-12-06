module

public import TauTrack.HodgeOnPowers.ProductIntersection
public import TauCeti.Geometry.Hodge.WeightOne.EllipticEndomorphisms
import Mathlib.Tactic

/-!
# `ρ(E × E) = 4` exactly when `τ` is quadratic; conjugation on the classes

Two statements about where the top rung of the cycle ladder sits.

## The rank of `End(E)`

`End(E_τ) = Hom(E_τ, E_τ)` is the lattice of `(a, b, c, d)` with `(a + bτ)τ = c + dτ`, that is
`bτ² + (a − d)τ − c = 0`. It always contains the identity `(1, 0, 0, 1)`.

* `IsQuadratic τ`: `Aτ² + Bτ + C = 0` for integers with `A ≠ 0`.
* `finrank_homLattice_self_of_not_isQuadratic`: if `τ` is not quadratic, `End(E) = ℤ`, of rank 1.
* `finrank_homLattice_self_of_isQuadratic`: if it is, `End(E)` has rank 2 (it contains `Aτ`).
* `finrank_homLattice_self_eq_two_iff`, `finrank_hodgeClasses_self_eq_four_iff`: **`ρ(E × E) = 4` iff `τ` is
  quadratic**; `finrank_hodgeClasses_self`: otherwise `ρ(E × E) = 3`. This is complex multiplication, read on the
  Picard number.
* `gram_quadratic`, `det_gram_quadratic`: the two fibres with `D_1` and `D_{(0, A, −C, −B)}` have Gram determinant
  **`B² − 4AC`**, an identity for all integers `A, B, C`. When `Aτ² + Bτ + C = 0` with `gcd(A, B, C) = 1` these four
  classes span the Hodge lattice (`End = ℤ[Aτ]`, `[hand]`; no Lean lemma states the basis), and the determinant is
  the discriminant of the equation (`−4` at `τ = i`); for a non-primitive equation they span a sublattice (`2τ² + 2`
  gives `−16`).
* `mem_ellipticHodgeEndomorphisms_of_mem_homLattice`: the number `α = a + bτ` of an element of our lattice lies in
  TauCeti's `ellipticHodgeEndomorphisms τ`, the `ℚ`-algebra of rational Hodge endomorphisms (`ℚ`, or `ℚ(τ)` in the
  quadratic case). Our lattice maps into it.

## Conjugation

For `τ = ti`, `τ′ = si` the lattices `ℤ + τℤ` are stable under complex conjugation, and both curves are defined over
`ℝ`. Conjugation acts on `H₁` by `e₁ ↦ −e₁`, `e₃ ↦ e₃` (and the same on `e₂, e₄`), so on `Λ²` by the signs
`+, −, −, +, −, −` on `e₁₂, e₁₃, e₁₄, e₃₄, e₂₄, e₂₃`. It reverses the orientation of every complex curve; the action on
classes of divisors is minus that (the Tate twist), `conjClass`: it changes the signs of `e₁₂` and `e₃₄`.

* `conjClass_conjClass`, `inter_conjClass`: an involution and an isometry.
* `conjClass_graphClass`: **`Γ_α ↦ Γ_ᾱ`**, with `ᾱ = (a, −b, −c, d)` (`conjHom`); the fibres are fixed.
* `conjClass_mem_hodgeClasses`: it preserves the Hodge classes of `E_{ti} × E_{si}`.
* On `E_i × E_i`: `conjClass_classDiag` (the diagonal is fixed), `conjClass_classGraphI`
  (**`Γ_i ↦ 2[E × 0] + 2[0 × E] − Γ_i`**), `fixedHodgeEquiv`, `finrank_fixedHodge`: **the Hodge classes fixed by
  conjugation have rank 3**, spanned by the two fibres and the diagonal (`fixedHodge_eq_span`). Three of the four
  curves' classes are real, and the fourth needs `i`.

S51 stage 5(c) (`docs/batches/S51-progress.md`). Stage 3 asserted the same numbers by script.
-/

@[expose] public section

namespace TauTrack.HodgeOnPowers

open TauTrack.HodgeStructures TauTrack.CyclesOnTori TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-! ### The rank of `End(E)` -/

/-- `τ` satisfies an integer quadratic equation. -/
def IsQuadratic (τ : ℂ) : Prop := ∃ A B C : ℤ, A ≠ 0 ∧ (A : ℂ) * τ ^ 2 + B * τ + C = 0

/-- The identity is an endomorphism. -/
theorem idHom_mem (τ : ℂ) : ![1, 0, 0, 1] ∈ homLattice τ τ := by
  simp [mem_homLattice]

theorem one_le_finrank_homLattice_self (τ : ℂ) : 1 ≤ Module.finrank ℤ (homLattice τ τ) := by
  let f : ℤ →ₗ[ℤ] homLattice τ τ := LinearMap.toSpanSingleton ℤ _ ⟨![1, 0, 0, 1], idHom_mem τ⟩
  have hf : Function.Injective f := by
    intro m n h
    have h0 := congrArg (fun v : homLattice τ τ => v.1 0) h
    simpa [f, LinearMap.toSpanSingleton_apply] using h0
  simpa using LinearMap.finrank_le_finrank_of_injective hf

variable {τ : ℂ}

/-- Without a quadratic relation every endomorphism is an integer. -/
theorem eq_of_mem_homLattice_self_of_not_isQuadratic (hτ : τ.im ≠ 0) (hq : ¬ IsQuadratic τ) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ) : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = v 0 := by
  have h := mem_homLattice.mp hv
  have hb : v 1 = 0 := by
    by_contra hb
    exact hq ⟨v 1, v 0 - v 3, -v 2, hb, by push_cast; linear_combination h⟩
  rw [hb] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  have hd : ((v 0 - v 3 : ℤ) : ℂ) * τ = (v 2 : ℂ) := by push_cast; linear_combination h
  have him := congrArg Complex.im hd
  simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
  have h03 : v 0 - v 3 = 0 := by
    have : ((v 0 - v 3 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ
    exact_mod_cast this
  refine ⟨hb, ?_, by omega⟩
  rw [h03] at hd
  simp only [Int.cast_zero, zero_mul] at hd
  exact_mod_cast hd.symm

/-- `End(E) ≅ ℤ` when `τ` is not quadratic. -/
noncomputable def homLatticeSelfEquiv (hτ : τ.im ≠ 0) (hq : ¬ IsQuadratic τ) : homLattice τ τ ≃ₗ[ℤ] ℤ where
  toFun v := v.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun n := ⟨![n, 0, 0, n], by simp [mem_homLattice]⟩
  left_inv v := by
    obtain ⟨hb, hc, hd⟩ := eq_of_mem_homLattice_self_of_not_isQuadratic hτ hq v.2
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact hb.symm
    · exact hc.symm
    · exact hd.symm
  right_inv n := rfl

/-- **Without complex multiplication `End(E)` has rank 1.** -/
theorem finrank_homLattice_self_of_not_isQuadratic (hτ : τ.im ≠ 0) (hq : ¬ IsQuadratic τ) :
    Module.finrank ℤ (homLattice τ τ) = 1 := by
  rw [(homLatticeSelfEquiv hτ hq).finrank_eq, Module.finrank_self]

/-- A quadratic relation `Aτ² + Bτ + C = 0` gives the endomorphism `α = Aτ`: `(0, A, −C, −B)`. -/
theorem quadHom_mem {A B C : ℤ} (h : (A : ℂ) * τ ^ 2 + B * τ + C = 0) : ![0, A, -C, -B] ∈ homLattice τ τ := by
  rw [mem_homLattice]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, Int.cast_neg]
  linear_combination h

/-- **With complex multiplication `End(E)` has rank 2.** -/
theorem finrank_homLattice_self_of_isQuadratic (hτ : τ.im ≠ 0) (hq : IsQuadratic τ) :
    Module.finrank ℤ (homLattice τ τ) = 2 := by
  obtain ⟨A, B, C, hA, h⟩ := hq
  refine le_antisymm (finrank_homLattice_le_two hτ) ?_
  let f : (Fin 2 → ℤ) →ₗ[ℤ] homLattice τ τ :=
    { toFun := fun w => ⟨w 0 • ![1, 0, 0, 1] + w 1 • ![0, A, -C, -B],
        Submodule.add_mem _ (Submodule.smul_mem _ _ (idHom_mem τ)) (Submodule.smul_mem _ _ (quadHom_mem h))⟩
      map_add' := fun u w => by
        apply Subtype.ext
        simp only [Pi.add_apply, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c w => by
        apply Subtype.ext
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, smul_add, mul_smul] }
  have hf : Function.Injective f := by
    intro u w huw
    have h0 := congrArg (fun v : homLattice τ τ => v.1 0) huw
    have h1 := congrArg (fun v : homLattice τ τ => v.1 1) huw
    simp [f] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1.resolve_right hA
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- **`End(E)` has rank 2 exactly when `τ` is quadratic.** -/
theorem finrank_homLattice_self_eq_two_iff (hτ : τ.im ≠ 0) :
    Module.finrank ℤ (homLattice τ τ) = 2 ↔ IsQuadratic τ := by
  constructor
  · intro h
    by_contra hq
    rw [finrank_homLattice_self_of_not_isQuadratic hτ hq] at h
    omega
  · exact finrank_homLattice_self_of_isQuadratic hτ

/-- **`ρ(E × E) = 4` exactly when `τ` is quadratic.** -/
theorem finrank_hodgeClasses_self_eq_four_iff (hτ : τ.im ≠ 0) :
    Module.finrank ℤ (hodgeClasses (hodgeProd τ τ hτ hτ) 1) = 4 ↔ IsQuadratic τ := by
  rw [finrank_hodgeClasses_prod, ← finrank_homLattice_self_eq_two_iff hτ]
  omega

/-- **`ρ(E × E)` is 3 or 4.** -/
theorem finrank_hodgeClasses_self (hτ : τ.im ≠ 0) :
    Module.finrank ℤ (hodgeClasses (hodgeProd τ τ hτ hτ) 1) = 3 ∨
      Module.finrank ℤ (hodgeClasses (hodgeProd τ τ hτ hτ) 1) = 4 := by
  rw [finrank_hodgeClasses_prod]
  by_cases hq : IsQuadratic τ
  · right
    rw [finrank_homLattice_self_of_isQuadratic hτ hq]
  · left
    rw [finrank_homLattice_self_of_not_isQuadratic hτ hq]

/-- Our lattice sits in TauCeti's algebra of rational Hodge endomorphisms: `α = a + bτ` preserves `ℚ + ℚτ`. -/
theorem mem_ellipticHodgeEndomorphisms_of_mem_homLattice {v : Fin 4 → ℤ} (hv : v ∈ homLattice τ τ) :
    (v 0 : ℂ) + v 1 * τ ∈ TauCeti.ellipticHodgeEndomorphisms τ := by
  rw [TauCeti.mem_ellipticHodgeEndomorphisms_iff]
  refine ⟨v 0, v 2, v 1, v 3, by push_cast; ring, ?_⟩
  have h := mem_homLattice.mp hv
  push_cast
  linear_combination h

/-- The Gram matrix of the two fibres, `D_1` and `D_{Aτ}`: a hyperbolic plane and the form `−B(·, ·)` on
`ℤ·1 ⊕ ℤ·Aτ`. -/
theorem gram_quadratic (A B C : ℤ) :
    gram ![classEx0, class0xE, reducedGraph ![1, 0, 0, 1], reducedGraph ![0, A, -C, -B]] =
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -2, B; 0, 0, B, -(2 * A * C)] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [gram, inter_classEx0_self, inter_class0xE_self, inter_classEx0_class0xE,
    inter_comm class0xE classEx0, inter_classEx0_reducedGraph, inter_class0xE_reducedGraph,
    inter_comm (reducedGraph _) classEx0, inter_comm (reducedGraph _) class0xE, inter_reducedGraph, polar]
  ring

/-- **The discriminant at `ρ = 4`**: the two fibres, `D_1` and `D_{(0, A, −C, −B)}` have Gram determinant
`B² − 4AC`, for all integers. For a primitive equation `Aτ² + Bτ + C = 0` this is the discriminant of the Hodge
lattice (`−4` for `τ = i`; the basis statement is `[hand]`). -/
theorem det_gram_quadratic (A B C : ℤ) :
    (gram ![classEx0, class0xE, reducedGraph ![1, 0, 0, 1], reducedGraph ![0, A, -C, -B]]).det =
      B ^ 2 - 4 * A * C := by
  rw [gram_quadratic]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-! ### Conjugation -/

/-- **Complex conjugation on classes of divisors** of `E_{ti} × E_{si}`: the signs of `e₁₂` and `e₃₄` change. -/
def conjClass : StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) where
  toFun x := Sum.elim ![-x (inl 0), x (inl 1), x (inl 2)] ![-x (inr 0), x (inr 1), x (inr 2)]
  map_add' x y := by
    funext i
    rcases i with j | j <;> fin_cases j
    all_goals simp
    all_goals ring
  map_smul' c x := by
    funext i
    rcases i with j | j <;> fin_cases j <;> simp

theorem conjClass_apply (x : StandardWeightOne.Lattice (Fin 3)) :
    conjClass x = Sum.elim ![-x (inl 0), x (inl 1), x (inl 2)] ![-x (inr 0), x (inr 1), x (inr 2)] := rfl

/-- Conjugation is an involution. -/
theorem conjClass_conjClass (x : StandardWeightOne.Lattice (Fin 3)) : conjClass (conjClass x) = x := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjClass_apply]

/-- Conjugation preserves intersection numbers. -/
theorem inter_conjClass (x y : StandardWeightOne.Lattice (Fin 3)) :
    inter (conjClass x) (conjClass y) = inter x y := by
  simp [inter_apply, conjClass_apply]

/-- `α ↦ ᾱ` on `Hom(E_{ti}, E_{si})`: `(a, b, c, d) ↦ (a, −b, −c, d)`. -/
def conjHom (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![v 0, -v 1, -v 2, v 3]

theorem degree_conjHom (v : Fin 4 → ℤ) : degree (conjHom v) = degree v := by
  simp [degree, conjHom]

theorem conjHom_mem {t s : ℝ} {v : Fin 4 → ℤ} (hv : v ∈ homLattice (t * I) (s * I)) :
    conjHom v ∈ homLattice (t * I) (s * I) := by
  rw [mem_homLattice_mul_I] at hv ⊢
  obtain ⟨h1, h2⟩ := hv
  simp only [conjHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_neg]
  exact ⟨by linarith, h2⟩

theorem conjClass_classEx0 : conjClass classEx0 = classEx0 := by
  rw [classEx0_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjClass_apply]

theorem conjClass_class0xE : conjClass class0xE = class0xE := by
  rw [class0xE_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjClass_apply]

/-- **Conjugation takes the graph of `α` to the graph of `ᾱ`.** -/
theorem conjClass_graphClass (v : Fin 4 → ℤ) : conjClass (graphClass v) = graphClass (conjHom v) := by
  rw [graphClass_eq, graphClass_eq, degree_conjHom]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjClass_apply, conjHom]

/-- Conjugation preserves the Hodge classes of `E_{ti} × E_{si}`. -/
theorem conjClass_mem_hodgeClasses {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0)
    {x : StandardWeightOne.Lattice (Fin 3)}
    (hx : x ∈ hodgeClasses (hodgeProd (t * I) (s * I) (im_mul_I_ne_zero ht) (im_mul_I_ne_zero hs)) 1) :
    conjClass x ∈ hodgeClasses (hodgeProd (t * I) (s * I) (im_mul_I_ne_zero ht) (im_mul_I_ne_zero hs)) 1 := by
  rw [mem_hodgeClasses_prod] at hx ⊢
  have hre := congrArg Complex.re hx
  have him := congrArg Complex.im hx
  simp at hre him
  apply Complex.ext
  · simp [conjClass_apply]
    linarith
  · simp [conjClass_apply]
    linarith

/-! ### `E_i × E_i`: three classes are real -/

theorem conjClass_classDiag : conjClass classDiag = classDiag := by
  have h : conjHom ![1, 0, 0, 1] = ![1, 0, 0, 1] := by
    funext i
    fin_cases i <;> simp [conjHom]
  rw [← graphClass_one, conjClass_graphClass, h]

/-- **`Γ_i ↦ 2[E × 0] + 2[0 × E] − Γ_i`**: the graph of `−i`. -/
theorem conjClass_classGraphI :
    conjClass classGraphI = (2 : ℤ) • classEx0 + (2 : ℤ) • class0xE - classGraphI := by
  rw [classGraphI_eq, classEx0_eq, class0xE_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [conjClass_apply]

/-- The Hodge classes of `E_i × E_i` fixed by conjugation. -/
noncomputable def fixedHodge : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  hodgeClasses hodgeI 1 ⊓ LinearMap.ker (conjClass - LinearMap.id)

theorem mem_fixedHodge (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ fixedHodge ↔ x (inl 0) = 0 ∧ x (inr 0) = 0 ∧ x (inl 2) = x (inr 2) := by
  rw [fixedHodge, Submodule.mem_inf, mem_hodgeClasses_omegaI, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h0 := congrFun h3 (inl 0)
    simp [conjClass_apply] at h0
    have h0' : x (inl 0) = 0 := by omega
    exact ⟨h0', by rw [← h1]; exact h0', h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by rw [h1, h2], h3⟩, ?_⟩
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [conjClass_apply, h1, h2]

/-- The fixed Hodge classes as `ℤ³`: `(x₁₃, x₂₄, x₁₄)`. -/
noncomputable def fixedHodgeEquiv : fixedHodge ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x.1 (inl 1), x.1 (inr 1), x.1 (inl 2)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun w := ⟨Sum.elim ![0, w 0, w 2] ![0, w 1, w 2], (mem_fixedHodge _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2, h3⟩ := (mem_fixedHodge x.1).mp x.2
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h1, h2, h3]
  right_inv w := by ext i; fin_cases i <;> rfl

/-- **Three of the four classes are real**: the Hodge classes of `E_i × E_i` fixed by conjugation have rank 3. -/
theorem finrank_fixedHodge : Module.finrank ℤ fixedHodge = 3 := by
  rw [fixedHodgeEquiv.finrank_eq, Module.finrank_fin_fun]

/-- They are spanned by the two fibres and the diagonal. -/
theorem fixedHodge_eq_span : fixedHodge = Submodule.span ℤ {classEx0, class0xE, classDiag} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_fixedHodge x).mp hx
    have hE : classEx0 ∈ Submodule.span ℤ ({classEx0, class0xE, classDiag} : Set _) :=
      Submodule.subset_span (by simp)
    have hE' : class0xE ∈ Submodule.span ℤ ({classEx0, class0xE, classDiag} : Set _) :=
      Submodule.subset_span (by simp)
    have hD : classDiag ∈ Submodule.span ℤ ({classEx0, class0xE, classDiag} : Set _) :=
      Submodule.subset_span (by simp)
    have hx' : x = (x (inl 1) - x (inl 2)) • classEx0 + (x (inr 1) - x (inl 2)) • class0xE +
        x (inl 2) • classDiag := by
      rw [← graphClass_one, graphClass_eq, classEx0_eq, class0xE_eq]
      funext i
      rcases i with j | j <;> fin_cases j <;> simp [h1, h2, ← h3, degree]
    rw [hx']
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE) (Submodule.smul_mem _ _ hE'))
      (Submodule.smul_mem _ _ hD)
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_fixedHodge _).mpr (by simp [classEx0_eq])
    · exact (mem_fixedHodge _).mpr (by simp [class0xE_eq])
    · rw [← graphClass_one, graphClass_eq]
      exact (mem_fixedHodge _).mpr (by simp)

end TauTrack.HodgeOnPowers
