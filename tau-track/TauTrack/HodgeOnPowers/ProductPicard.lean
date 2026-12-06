module

public import TauTrack.CyclesOnTori.Subtori
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# The Hodge classes of a product of two elliptic curves: `ρ(E × E′) = 2 + rank Hom(E, E′)`

`E = ℂ/(ℤ + τℤ)` and `E′ = ℂ/(ℤ + τ′ℤ)`, for any `τ, τ′` with non-zero imaginary part. `H₁(E × E′, ℤ) = ℤ⁴` with
S43's basis: `e₁, e₃` for `E` (`e₁ ↔ −τ`, `e₃ ↔ 1`) and `e₂, e₄` for `E′` (`e₂ ↔ −τ′`, `e₄ ↔ 1`). For `τ = τ′ = i` this
is S43's `E_i × E_i`, with `Je₁ = e₃`, `Je₂ = e₄`. The classes of real 2-tori live in `H₂ = Λ²ℤ⁴ = ℤ⁶`, with S42's
Plücker coordinates `12, 13, 14 | 34, 24, 23`.

* `omegaProd τ τ′ = (e₁ + τ̄e₃) ∧ (e₂ + τ̄′e₄)`: the generator of `Λ²` of the `i`-eigenspace of the complex structure.
  `hodgeProd τ τ′`: S42's Hodge structure of weight two on `Λ²ℤ⁴` with that `(2,0)`-line, a TauCeti `HodgeStructure`.
  At `τ = τ′ = i` it is S42's `omegaI` (`omegaProd_I`).
* `mem_hodgeClasses_prod`: **a class `x` is a Hodge class iff `ττ′x₁₂ − τx₁₄ + τ′x₂₃ + x₃₄ = 0`.** The coordinates
  `x₁₃` (the class of `E × 0`) and `x₂₄` (the class of `0 × E′`) are free.
* `homLattice τ τ′`: **`Hom(E, E′)`**, as the integers `(a, b, c, d)` with `(a + bτ′)·τ = c + dτ′`: multiplication by
  `α = a + bτ′` takes `1` to `a + bτ′` and `τ` to `c + dτ′`, so it maps the lattice `ℤ + τℤ` into `ℤ + τ′ℤ`.
* `graphClass v`: the class of the graph `{(z, αz)}`, the real 2-torus spanned by `e₁ + d e₂ − c e₄` and
  `e₃ − b e₂ + a e₄` (`graphClass_eq_pluckerZ`). It is `[E × 0] + deg α·[0 × E′] + D_α`, `deg α = ad − bc`, with
  `D_α = reducedGraph v` linear in `α`.
* `hodgeClassesProdEquiv`: **the Hodge classes are `ℤ[E × 0] ⊕ ℤ[0 × E′] ⊕ Hom(E, E′)`**, by `α ↦ D_α`.
* `finrank_hodgeClasses_prod`: **`ρ(E × E′) = 2 + rank Hom(E, E′)`.**
* `finrank_homLattice_le_two`, `finrank_hodgeClasses_prod_le`: `rank Hom ≤ 2`, so `2 ≤ ρ ≤ 4`.
* `integralHodgeConjectureFor_prod`: **the two fibres and the graphs of the homomorphisms span the Hodge classes
  over `ℤ`**: the integral Hodge conjecture in degree 2 for every product of two elliptic curves, which is classical
  (the Lefschetz `(1,1)` theorem, 1924), here in coordinates with explicit classes. It is a span identity in `Λ²ℤ⁴`:
  that `graphClass v` is the cycle class of the graph and that `homLattice` is `Hom` of the complex tori are `[hand]`
  (`graphClass_eq_pluckerZ` gives the Plücker vector). It generalises S43's `span_fourCurves_eq_hodgeClasses_hodgeI`.

The ladder (`homLattice_mul_I` and after): for `τ = ti`, `τ′ = si` with real `t, s`,

* `ρ(E_i × E_{√2 i}) = 2`: no map between the two curves (`finrank_hodgeClasses_two`);
* `ρ(E × E) = 3` for `E = E_{ti}`, `t² = √2`: only the integers (`finrank_hodgeClasses_three`);
* `ρ(E_i × E_i) = 4`: `End = ℤ[i]` (`finrank_hodgeClasses_four`);
* `ρ(E × E′) = 3` for `E′ = E_{5ti}`: `Hom = ℤ·α`, `α = 5`, of degree 5 (`homLattice_five`, `degree_five`): the graph
  of a 5-isogeny.

As in S43, "algebraic" is a statement about classes of subtori (the library search is recorded in
`HodgeStructures/HodgeConjectureFor.lean`). S51 stage 5(a) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeOnPowers

open TauTrack.HodgeStructures TauTrack.CyclesOnTori TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum
open scoped ComplexConjugate

/-! ### The Hodge structure -/

/-- `Ω(τ, τ′) = (e₁ + τ̄e₃) ∧ (e₂ + τ̄′e₄) = e₁₂ + τ̄′e₁₄ − τ̄e₂₃ + τ̄τ̄′e₃₄`. -/
noncomputable def omegaProd (τ τ' : ℂ) : ComplexSpace (Fin 3) :=
  Sum.elim ![1, 0, conj τ'] ![conj τ * conj τ', 0, -conj τ]

/-- At `τ = τ′ = i` this is S42's `Ω₀`. -/
theorem omegaProd_I : omegaProd I I = omegaI := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [omegaProd, omegaI]

theorem wedge_omegaProd_self (τ τ' : ℂ) : wedgeWith (omegaProd τ τ') (omegaProd τ τ') = 0 := by
  simp [wedgeWith_apply, dualVec, omegaProd, pluckerSign, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring

theorem wedge_omegaProd_star (τ τ' : ℂ) :
    wedgeWith (omegaProd τ τ') (star (omegaProd τ τ')) = -4 * τ.im * τ'.im := by
  have h1 : conj τ = τ - 2 * τ.im * I := by
    apply Complex.ext
    · simp
    · simp; ring
  have h2 : conj τ' = τ' - 2 * τ'.im * I := by
    apply Complex.ext
    · simp
    · simp; ring
  simp [wedgeWith_apply, dualVec, omegaProd, pluckerSign, Fintype.sum_sum_type, Fin.sum_univ_three]
  rw [h1, h2]
  ring_nf
  rw [I_sq]
  ring

/-- **The Hodge structure of weight two on `Λ²H₁` of `E × E′`.** -/
noncomputable def hodgeProd (τ τ' : ℂ) (hτ : τ.im ≠ 0) (hτ' : τ'.im ≠ 0) :
    HodgeStructure (isBaseChange_latticeToComplex (Fin 3)) 2 :=
  k3HodgeStructure (omegaProd τ τ') (wedge_omegaProd_self τ τ') (by
    rw [wedge_omegaProd_star]
    simp [hτ, hτ'])

variable {τ τ' : ℂ} (hτ : τ.im ≠ 0) (hτ' : τ'.im ≠ 0)

/-- **The Hodge classes of `E × E′`: `ττ′x₁₂ − τx₁₄ + τ′x₂₃ + x₃₄ = 0`.** -/
theorem mem_hodgeClasses_prod (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ hodgeClasses (hodgeProd τ τ' hτ hτ') 1 ↔
      τ * τ' * x (inl 0) - τ * x (inl 2) + τ' * x (inr 2) + x (inr 0) = 0 := by
  unfold hodgeProd
  rw [mem_hodgeClasses_k3]
  simp only [wedgeWith_apply, dualVec, omegaProd, pluckerSign, Fintype.sum_sum_type,
    Fin.sum_univ_three, latticeToComplex_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have key : conj (τ * τ' * x (inl 0) - τ * x (inl 2) + τ' * x (inr 2) + x (inr 0)) =
      1 * (conj τ * conj τ') * (x (inl 0) : ℂ) + -1 * 0 * (x (inl 1) : ℂ) + 1 * -conj τ * (x (inl 2) : ℂ) +
        (1 * 1 * (x (inr 0) : ℂ) + -1 * 0 * (x (inr 1) : ℂ) + 1 * conj τ' * (x (inr 2) : ℂ)) := by
    simp only [map_add, map_sub, map_mul, map_intCast]
    ring
  rw [← key, map_eq_zero]

/-! ### `Hom(E, E′)` and the graphs -/

/-- **`Hom(E, E′)`**: the integers `(a, b, c, d)` with `(a + bτ′)·τ = c + dτ′`. -/
def homLattice (τ τ' : ℂ) : Submodule ℤ (Fin 4 → ℤ) where
  carrier := {v | ((v 0 : ℂ) + v 1 * τ') * τ = v 2 + v 3 * τ'}
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Int.cast_add] at hu hv ⊢
    linear_combination hu + hv
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Int.cast_mul] at hv ⊢
    linear_combination (c : ℂ) * hv

theorem mem_homLattice {τ τ' : ℂ} {v : Fin 4 → ℤ} :
    v ∈ homLattice τ τ' ↔ ((v 0 : ℂ) + v 1 * τ') * τ = v 2 + v 3 * τ' := Iff.rfl

/-- `D_α`, the part of the graph class orthogonal to the two fibres: `−b e₁₂ + a e₁₄ + d e₂₃ + c e₃₄`. It is linear
in `α`. -/
def reducedGraph (v : Fin 4 → ℤ) : StandardWeightOne.Lattice (Fin 3) :=
  Sum.elim ![-v 1, 0, v 0] ![v 2, 0, v 3]

/-- The degree of `α`: the determinant `ad − bc` of the map of lattices. -/
def degree (v : Fin 4 → ℤ) : ℤ := v 0 * v 3 - v 1 * v 2

/-- **The class of the graph of `α`**: `[E × 0] + deg α·[0 × E′] + D_α`. -/
def graphClass (v : Fin 4 → ℤ) : StandardWeightOne.Lattice (Fin 3) :=
  classEx0 + degree v • class0xE + reducedGraph v

/-- The graph class is the Plücker vector of the plane spanned by `(−τ, −ατ) = e₁ + d e₂ − c e₄` and
`(1, α) = e₃ − b e₂ + a e₄`: the homology class of the real 2-torus `{(z, αz)}`. -/
theorem graphClass_eq_pluckerZ (v : Fin 4 → ℤ) :
    graphClass v = pluckerZ (e₁ + v 3 • e₂ - v 2 • e₄) (e₃ - v 1 • e₂ + v 0 • e₄) := by
  funext i
  rcases i with j | j <;> fin_cases j
  all_goals simp [graphClass, reducedGraph, degree, classEx0, class0xE, pluckerZ, e₁, e₂, e₃, e₄]
  ring

theorem classEx0_mem_prod : classEx0 ∈ hodgeClasses (hodgeProd τ τ' hτ hτ') 1 := by
  rw [mem_hodgeClasses_prod]
  simp [classEx0, pluckerZ, e₁, e₃]

theorem class0xE_mem_prod : class0xE ∈ hodgeClasses (hodgeProd τ τ' hτ hτ') 1 := by
  rw [mem_hodgeClasses_prod]
  simp [class0xE, pluckerZ, e₂, e₄]

/-- **`D_α` is a Hodge class exactly when `α` is a homomorphism.** -/
theorem reducedGraph_mem_iff (v : Fin 4 → ℤ) :
    reducedGraph v ∈ hodgeClasses (hodgeProd τ τ' hτ hτ') 1 ↔ v ∈ homLattice τ τ' := by
  rw [mem_hodgeClasses_prod, mem_homLattice]
  simp only [reducedGraph, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_neg]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- **The graph of a homomorphism is a Hodge class.** -/
theorem graphClass_mem {v : Fin 4 → ℤ} (hv : v ∈ homLattice τ τ') :
    graphClass v ∈ hodgeClasses (hodgeProd τ τ' hτ hτ') 1 :=
  Submodule.add_mem _ (Submodule.add_mem _ (classEx0_mem_prod hτ hτ')
    (Submodule.smul_mem _ _ (class0xE_mem_prod hτ hτ'))) ((reducedGraph_mem_iff hτ hτ' v).mpr hv)

/-! ### The Hodge classes are `ℤ² ⊕ Hom(E, E′)` -/

/-- **The Hodge classes of `E × E′` are `ℤ[E × 0] ⊕ ℤ[0 × E′] ⊕ Hom(E, E′)`.** -/
noncomputable def hodgeClassesProdEquiv :
    hodgeClasses (hodgeProd τ τ' hτ hτ') 1 ≃ₗ[ℤ] (ℤ × ℤ) × homLattice τ τ' where
  toFun x := ((x.1 (inl 1), x.1 (inr 1)),
    ⟨![x.1 (inl 2), -x.1 (inl 0), x.1 (inr 0), x.1 (inr 2)], by
      have h := (mem_hodgeClasses_prod hτ hτ' x.1).mp x.2
      rw [mem_homLattice]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Int.cast_neg]
      linear_combination -h⟩)
  map_add' x y := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    fin_cases i
    · simp
    · simp; ring
    · simp
    · simp
  map_smul' c x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    fin_cases i <;> simp
  invFun y := ⟨Sum.elim ![-y.2.1 1, y.1.1, y.2.1 0] ![y.2.1 2, y.1.2, y.2.1 3], by
    have h := mem_homLattice.mp y.2.2
    rw [mem_hodgeClasses_prod]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Int.cast_neg]
    linear_combination -h⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp
  right_inv y := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    fin_cases i <;> simp

/-- **`ρ(E × E′) = 2 + rank Hom(E, E′)`.** -/
theorem finrank_hodgeClasses_prod :
    Module.finrank ℤ (hodgeClasses (hodgeProd τ τ' hτ hτ') 1) = 2 + Module.finrank ℤ (homLattice τ τ') := by
  rw [(hodgeClassesProdEquiv hτ hτ').finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]

/-- A homomorphism is determined by `α = a + bτ′`: `rank Hom(E, E′) ≤ 2`. -/
theorem finrank_homLattice_le_two (hτ' : τ'.im ≠ 0) : Module.finrank ℤ (homLattice τ τ') ≤ 2 := by
  let f : homLattice τ τ' →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v => ![v.1 0, v.1 1]
      map_add' := fun u v => by ext i; fin_cases i <;> rfl
      map_smul' := fun c v => by ext i; fin_cases i <;> rfl }
  have hf : Function.Injective f := by
    intro u v huv
    have h0 : u.1 0 = v.1 0 := congrFun huv 0
    have h1 : u.1 1 = v.1 1 := congrFun huv 1
    have hu := mem_homLattice.mp u.2
    have hv := mem_homLattice.mp v.2
    rw [h0, h1] at hu
    have hd : ((u.1 2 - v.1 2 : ℤ) : ℂ) + ((u.1 3 - v.1 3 : ℤ) : ℂ) * τ' = 0 := by
      push_cast
      linear_combination hv - hu
    have him := congrArg Complex.im hd
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im, zero_add] at him
    have h3 : u.1 3 = v.1 3 := by
      have : ((u.1 3 - v.1 3 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ'
      have h' : u.1 3 - v.1 3 = 0 := by exact_mod_cast this
      omega
    have h2 : u.1 2 = v.1 2 := by
      rw [h3] at hd
      simp only [sub_self, Int.cast_zero, zero_mul, add_zero] at hd
      have h' : u.1 2 - v.1 2 = 0 := by exact_mod_cast hd
      omega
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  calc Module.finrank ℤ (homLattice τ τ') ≤ Module.finrank ℤ (Fin 2 → ℤ) :=
        LinearMap.finrank_le_finrank_of_injective hf
    _ = 2 := by simp

/-- **`2 ≤ ρ(E × E′) ≤ 4`.** -/
theorem finrank_hodgeClasses_prod_le :
    2 ≤ Module.finrank ℤ (hodgeClasses (hodgeProd τ τ' hτ hτ') 1) ∧
      Module.finrank ℤ (hodgeClasses (hodgeProd τ τ' hτ hτ') 1) ≤ 4 := by
  rw [finrank_hodgeClasses_prod]
  have := finrank_homLattice_le_two (τ := τ) hτ'
  omega

/-! ### The integral Hodge conjecture in degree 2, with explicit cycles -/

/-- The span of the two fibres and the graphs of the homomorphisms. -/
def algProd (τ τ' : ℂ) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  Submodule.span ℤ ({classEx0, class0xE} ∪ graphClass '' (homLattice τ τ' : Set (Fin 4 → ℤ)))

/-- **The integral Hodge conjecture for `E × E′` in degree 2, with explicit classes** (classical: Lefschetz
`(1,1)`): the classes of `E × 0`, `0 × E′` and the graphs of the homomorphisms `E → E′` span the Hodge classes over
`ℤ`. The cycle-class reading of `graphClass` is `[hand]`. -/
theorem integralHodgeConjectureFor_prod :
    IntegralHodgeConjectureFor (hodgeProd τ τ' hτ hτ') 1 (algProd τ τ') := by
  apply le_antisymm
  · rw [algProd, Submodule.span_le]
    rintro x (hx | ⟨v, hv, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact classEx0_mem_prod hτ hτ'
      · exact class0xE_mem_prod hτ hτ'
    · exact graphClass_mem hτ hτ' hv
  · intro x hx
    set y := hodgeClassesProdEquiv hτ hτ' ⟨x, hx⟩ with hy
    have hE : classEx0 ∈ algProd τ τ' := Submodule.subset_span (Or.inl (by simp))
    have hE' : class0xE ∈ algProd τ τ' := Submodule.subset_span (Or.inl (by simp))
    have hG : graphClass y.2.1 ∈ algProd τ τ' := Submodule.subset_span (Or.inr ⟨y.2.1, y.2.2, rfl⟩)
    have hx' : x = (y.1.1 - 1) • classEx0 + (y.1.2 - degree y.2.1) • class0xE + graphClass y.2.1 := by
      funext i
      rcases i with j | j <;> fin_cases j <;>
        simp [hy, hodgeClassesProdEquiv, graphClass, reducedGraph, classEx0, class0xE, pluckerZ, e₁, e₂, e₃, e₄]
    rw [hx']
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE) (Submodule.smul_mem _ _ hE')) hG

/-! ### The ladder `ρ = 2, 3, 4`, and a 5-isogeny -/

/-- For `τ = ti`, `τ′ = si` with real `t, s`: `(a, b, c, d) ∈ Hom` iff `c = −b·s·t` and `a·t = d·s`. -/
theorem mem_homLattice_mul_I (t s : ℝ) (v : Fin 4 → ℤ) :
    v ∈ homLattice (t * I) (s * I) ↔ (v 2 : ℝ) = -(v 1 * s * t) ∧ (v 0 : ℝ) * t = v 3 * s := by
  rw [mem_homLattice]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · simp; linarith
    · simp; linarith

/-- An integer that is an integer multiple of `√2` is zero, and so is the multiplier. -/
theorem eq_zero_of_eq_mul_sqrt_two {m n : ℤ} (h : (m : ℝ) = n * Real.sqrt 2) : m = 0 ∧ n = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exact absurd h.symm ((irrational_sqrt_two.intCast_mul hn).ne_int m)

/-- The curve without complex multiplication used below: `τ = ti` with `t² = √2`. -/
noncomputable def tGen : ℝ := Real.sqrt (Real.sqrt 2)

theorem tGen_pos : 0 < tGen := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr two_pos)

theorem tGen_mul_self : tGen * tGen = Real.sqrt 2 := Real.mul_self_sqrt (Real.sqrt_nonneg 2)

theorem im_mul_I_ne_zero {t : ℝ} (ht : t ≠ 0) : ((t : ℂ) * I).im ≠ 0 := by simpa using ht

/-- **`Hom(E_i, E_{√2 i}) = 0`.** -/
theorem homLattice_I_sqrt_two : homLattice ((1 : ℝ) * I) ((Real.sqrt 2 : ℝ) * I) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨h1, h2⟩ := (mem_homLattice_mul_I 1 (Real.sqrt 2) v).mp hv
  have h1' : ((v 2 : ℤ) : ℝ) = ((-v 1 : ℤ) : ℝ) * Real.sqrt 2 := by push_cast; linarith
  have h2' : ((v 0 : ℤ) : ℝ) = ((v 3 : ℤ) : ℝ) * Real.sqrt 2 := by linarith
  obtain ⟨hc, hb⟩ := eq_zero_of_eq_mul_sqrt_two h1'
  obtain ⟨ha, hd⟩ := eq_zero_of_eq_mul_sqrt_two h2'
  funext i
  fin_cases i
  · exact ha
  · simpa using hb
  · exact hc
  · exact hd

/-- **`ρ(E_i × E_{√2 i}) = 2`**: two curves with no map between them. -/
theorem finrank_hodgeClasses_two :
    Module.finrank ℤ (hodgeClasses (hodgeProd ((1 : ℝ) * I) ((Real.sqrt 2 : ℝ) * I)
      (im_mul_I_ne_zero one_ne_zero) (im_mul_I_ne_zero (Real.sqrt_pos.mpr two_pos).ne')) 1) = 2 := by
  rw [finrank_hodgeClasses_prod, homLattice_I_sqrt_two, finrank_bot]

/-- `End(E)` for `E = E_{ti}`, `t² = √2`: the integers, `(a, 0, 0, a)`. -/
theorem mem_homLattice_tGen (v : Fin 4 → ℤ) :
    v ∈ homLattice ((tGen : ℝ) * I) ((tGen : ℝ) * I) ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 0 = v 3 := by
  rw [mem_homLattice_mul_I]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((v 2 : ℤ) : ℝ) = ((-v 1 : ℤ) : ℝ) * Real.sqrt 2 := by
      push_cast
      rw [← tGen_mul_self]
      linarith
    obtain ⟨hc, hb⟩ := eq_zero_of_eq_mul_sqrt_two h1'
    refine ⟨by simpa using hb, hc, ?_⟩
    have := mul_right_cancel₀ tGen_pos.ne' h2
    exact_mod_cast this
  · rintro ⟨hb, hc, ha⟩
    simp [hb, hc, ha]

/-- `End(E) ≅ ℤ` for that curve. -/
noncomputable def homLatticeTGenEquiv : homLattice ((tGen : ℝ) * I) ((tGen : ℝ) * I) ≃ₗ[ℤ] ℤ where
  toFun v := v.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun n := ⟨![n, 0, 0, n], (mem_homLattice_tGen _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv v := by
    obtain ⟨hb, hc, ha⟩ := (mem_homLattice_tGen v.1).mp v.2
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact hb.symm
    · exact hc.symm
    · exact ha
  right_inv n := rfl

/-- **`ρ(E × E) = 3`** for a curve whose only endomorphisms are the integers. -/
theorem finrank_hodgeClasses_three :
    Module.finrank ℤ (hodgeClasses (hodgeProd ((tGen : ℝ) * I) ((tGen : ℝ) * I)
      (im_mul_I_ne_zero tGen_pos.ne') (im_mul_I_ne_zero tGen_pos.ne')) 1) = 3 := by
  rw [finrank_hodgeClasses_prod, homLatticeTGenEquiv.finrank_eq, Module.finrank_self]

/-- `End(E_i) = ℤ[i]`: `(a, b, −b, a)`. -/
theorem mem_homLattice_I (v : Fin 4 → ℤ) :
    v ∈ homLattice ((1 : ℝ) * I) ((1 : ℝ) * I) ↔ v 2 = -v 1 ∧ v 0 = v 3 := by
  rw [mem_homLattice_mul_I]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (by linarith : (v 2 : ℝ) = -(v 1 : ℝ)),
      by exact_mod_cast (by linarith : (v 0 : ℝ) = (v 3 : ℝ))⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- `End(E_i) ≅ ℤ²`. -/
noncomputable def homLatticeIEquiv : homLattice ((1 : ℝ) * I) ((1 : ℝ) * I) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v.1 0, v.1 1]
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl
  invFun w := ⟨![w 0, w 1, -w 1, w 0], (mem_homLattice_I _).mpr ⟨rfl, rfl⟩⟩
  left_inv v := by
    obtain ⟨h1, h2⟩ := (mem_homLattice_I v.1).mp v.2
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h1.symm
    · exact h2
  right_inv w := by ext i; fin_cases i <;> rfl

/-- **`ρ(E_i × E_i) = 4`**: complex multiplication by `ℤ[i]`. -/
theorem finrank_hodgeClasses_four :
    Module.finrank ℤ (hodgeClasses (hodgeProd ((1 : ℝ) * I) ((1 : ℝ) * I)
      (im_mul_I_ne_zero one_ne_zero) (im_mul_I_ne_zero one_ne_zero)) 1) = 4 := by
  rw [finrank_hodgeClasses_prod, homLatticeIEquiv.finrank_eq, Module.finrank_fin_fun]

/-- `Hom(E, E′)` for `E = E_{ti}`, `E′ = E_{5ti}`, `t² = √2`: the multiples of `α = 5`, `(5d, 0, 0, d)`. -/
theorem mem_homLattice_five (v : Fin 4 → ℤ) :
    v ∈ homLattice ((tGen : ℝ) * I) (((5 * tGen : ℝ)) * I) ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 0 = 5 * v 3 := by
  rw [mem_homLattice_mul_I]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((v 2 : ℤ) : ℝ) = ((-(5 * v 1) : ℤ) : ℝ) * Real.sqrt 2 := by
      push_cast
      rw [← tGen_mul_self]
      linarith
    obtain ⟨hc, hb⟩ := eq_zero_of_eq_mul_sqrt_two h1'
    refine ⟨by omega, hc, ?_⟩
    have h2' : (v 0 : ℝ) * tGen = (5 * v 3 : ℝ) * tGen := by linarith
    have := mul_right_cancel₀ tGen_pos.ne' h2'
    exact_mod_cast this
  · rintro ⟨hb, hc, ha⟩
    simp [hb, hc, ha]
    ring

/-- **The 5-isogeny**: `Hom(E, E′) = ℤ·α` with `α = 5`, the vector `(5, 0, 0, 1)`. -/
theorem homLattice_five :
    homLattice ((tGen : ℝ) * I) (((5 * tGen : ℝ)) * I) = Submodule.span ℤ {![5, 0, 0, 1]} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨hb, hc, ha⟩ := (mem_homLattice_five v).mp hv
    rw [Submodule.mem_span_singleton]
    refine ⟨v 3, ?_⟩
    funext i
    fin_cases i
    · simp [ha, mul_comm]
    · simp [hb]
    · simp [hc]
    · simp
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (mem_homLattice_five _).mpr ⟨rfl, rfl, rfl⟩

/-- Its degree is 5. -/
theorem degree_five : degree ![5, 0, 0, 1] = 5 := by decide

/-- `Hom(E, E′) ≅ ℤ` for the 5-isogenous pair. -/
noncomputable def homLatticeFiveEquiv :
    homLattice ((tGen : ℝ) * I) (((5 * tGen : ℝ)) * I) ≃ₗ[ℤ] ℤ where
  toFun v := v.1 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun n := ⟨![5 * n, 0, 0, n], (mem_homLattice_five _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv v := by
    obtain ⟨hb, hc, ha⟩ := (mem_homLattice_five v.1).mp v.2
    apply Subtype.ext
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
    · rfl
  right_inv n := rfl

/-- **`ρ(E × E′) = 3`** for the 5-isogenous pair: the two fibres and the graph of the isogeny. -/
theorem finrank_hodgeClasses_fiveIsogeny :
    Module.finrank ℤ (hodgeClasses (hodgeProd ((tGen : ℝ) * I) (((5 * tGen : ℝ)) * I)
      (im_mul_I_ne_zero tGen_pos.ne') (im_mul_I_ne_zero (by have := tGen_pos; positivity))) 1) = 3 := by
  rw [finrank_hodgeClasses_prod, homLatticeFiveEquiv.finrank_eq, Module.finrank_self]

end TauTrack.HodgeOnPowers
