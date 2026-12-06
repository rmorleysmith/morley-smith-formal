module

public import TauTrack.HodgeStructures.HodgeClasses
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic

/-!
# The weight-two Hodge structure on `Λ²ℤ⁴`, and its Hodge classes at `Z = i·1₂`

`Λ²ℤ⁴` has the six Plücker coordinates `v₁₂, v₁₃, v₁₄, v₂₃, v₂₄, v₃₄` and the **wedge pairing**
`x ∧ y = x₁₂y₃₄ + x₃₄y₁₂ − x₁₃y₂₄ − x₂₄y₁₃ + x₁₄y₂₃ + x₂₃y₁₄` (the coefficient of `e₁∧e₂∧e₃∧e₄`). We index
the coordinates by TauCeti's standard lattice `ℤ^{Fin 3 ⊕ Fin 3}`, pairing each index with its
complement: `inl 0, inl 1, inl 2 = 12, 13, 14` and `inr 0, inr 1, inr 2 = 34, 24, 23`.

* `k3HodgeStructure Ω`: for `Ω ∈ Λ²ℂ⁴` with `Ω ∧ Ω = 0` and `Ω ∧ Ω̄ ≠ 0`, the **Hodge structure of weight two
  of K3 type** with `F² = ℂΩ` (`H^{2,0}`), `F¹ = Ω^⊥` for the wedge pairing. Opposedness at `p = 1, 2` is
  "a hyperplane and a line not in it are complementary".
* `mem_hodgeClasses_k3`: **its Hodge classes are the `x ∈ Λ²ℤ⁴` with `x ∧ Ω = 0`.**
* `omegaI`: `Ω₀ = e₁₂ − i e₁₄ + i e₂₃ − e₃₄`; `plucker_omega`: **`Ω₀ = ω₁ ∧ ω₂`** for the `i`-eigenvectors
  `ω₁ = e₁ − ie₃`, `ω₂ = e₂ − ie₄` of `J = Matrix.J (Fin 2) ℂ` (`J_mulVec_omega`), the complex structure
  of `Z = i·1₂` (our `complexStructure_zero_one`): `Ω₀` spans `Λ²H^{1,0}` of the abelian surface
  `ℂ²/(ℤ² + iℤ²) = E_i × E_i`.
* `mem_hodgeClasses_omegaI`: **the Hodge classes at `Z = i·1₂` are the `x` with `x₁₂ = x₃₄` and
  `x₁₄ = x₂₃`**; `hodgeClassesEquiv`, `finrank_hodgeClasses_omegaI`: **they form a lattice of rank 4**
  (the Néron–Severi rank of `E_i × E_i`).

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-- Signs of the wedge pairing: `e₁₂ ∧ e₃₄ = 1`, `e₁₃ ∧ e₂₄ = −1`, `e₁₄ ∧ e₂₃ = 1`. -/
def pluckerSign : Fin 3 → ℂ := ![1, -1, 1]

/-- The wedge partner of `Ω`: `y ↦ Ω ∧ y = ∑ dualVec Ω i · y i`. -/
def dualVec (Ω : ComplexSpace (Fin 3)) : ComplexSpace (Fin 3) :=
  Sum.elim (fun j ↦ pluckerSign j * Ω (inr j)) (fun j ↦ pluckerSign j * Ω (inl j))

/-- **The wedge pairing with `Ω`**, a linear functional on `Λ²ℂ⁴`. -/
noncomputable def wedgeWith (Ω : ComplexSpace (Fin 3)) : ComplexSpace (Fin 3) →ₗ[ℂ] ℂ where
  toFun y := ∑ i, dualVec Ω i * y i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem wedgeWith_apply (Ω y : ComplexSpace (Fin 3)) :
    wedgeWith Ω y = ∑ i, dualVec Ω i * y i := rfl

theorem pluckerSign_star (j : Fin 3) : star (pluckerSign j) = pluckerSign j := by
  fin_cases j <;> simp [pluckerSign]

/-- Conjugating the argument conjugates the pairing with the conjugate. -/
theorem wedgeWith_star (Ω y : ComplexSpace (Fin 3)) :
    wedgeWith Ω (star y) = star (wedgeWith (star Ω) y) := by
  simp only [wedgeWith_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with j | j <;>
    simp only [dualVec, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, star_mul', pluckerSign_star,
      star_star]

/-- A linear functional that does not vanish on `u` has a kernel complementary to `ℂu`. -/
theorem isCompl_ker_span {W : Type*} [AddCommGroup W] [Module ℂ W] (f : W →ₗ[ℂ] ℂ) {u : W}
    (hu : f u ≠ 0) : IsCompl (LinearMap.ker f) (ℂ ∙ u) := by
  have hsurj : Function.Surjective f := fun c ↦
    ⟨(c / f u) • u, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu]⟩
  exact Submodule.isCompl_span_singleton_of_isCoatom_of_notMem
    (LinearMap.isCoatom_ker_of_surjective hsurj) (by simpa using hu)

/-- The filtration: `⊤` in degrees `≤ 0`, `Ω^⊥` in degree 1, `ℂΩ` in degree 2, `0` above. -/
noncomputable def k3F (Ω : ComplexSpace (Fin 3)) (p : ℤ) : Submodule ℂ (ComplexSpace (Fin 3)) :=
  if p ≤ 0 then ⊤ else if p = 1 then LinearMap.ker (wedgeWith Ω) else if p = 2 then ℂ ∙ Ω else ⊥

theorem latticeConjugation_std_apply (z : ComplexSpace (Fin 3)) :
    (latticeConjugation (isBaseChange_latticeToComplex (Fin 3))).toEquiv z = star z := by
  rw [latticeConjugation_toEquiv_apply, latticeConj_apply]

theorem map_conj_span (Ω : ComplexSpace (Fin 3)) :
    (ℂ ∙ Ω).map (latticeConjugation (isBaseChange_latticeToComplex (Fin 3))).toEquiv.toLinearMap =
      ℂ ∙ star Ω := by
  rw [Submodule.map_span, Set.image_singleton]
  simp only [LinearEquiv.coe_coe, latticeConjugation_std_apply]

theorem map_conj_ker (Ω : ComplexSpace (Fin 3)) :
    (LinearMap.ker (wedgeWith Ω)).map
        (latticeConjugation (isBaseChange_latticeToComplex (Fin 3))).toEquiv.toLinearMap =
      LinearMap.ker (wedgeWith (star Ω)) := by
  ext z
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe,
    latticeConjugation_std_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [wedgeWith_star, star_star, hy, star_zero]
  · intro hz
    refine ⟨star z, ?_, star_star z⟩
    rw [wedgeWith_star, hz, star_zero]

theorem map_conj_top :
    (⊤ : Submodule ℂ (ComplexSpace (Fin 3))).map
        (latticeConjugation (isBaseChange_latticeToComplex (Fin 3))).toEquiv.toLinearMap = ⊤ :=
  by rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr (latticeConjugation _).toEquiv.surjective

/-- **The weight-two Hodge structure of K3 type on `Λ²ℤ⁴` defined by `Ω`.** -/
noncomputable def k3HodgeStructure (Ω : ComplexSpace (Fin 3)) (hiso : wedgeWith Ω Ω = 0)
    (hpos : wedgeWith Ω (star Ω) ≠ 0) :
    HodgeStructure (isBaseChange_latticeToComplex (Fin 3)) 2 where
  F := k3F Ω
  F_antitone := by
    have hle : (ℂ ∙ Ω) ≤ LinearMap.ker (wedgeWith Ω) := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hiso
    intro p q hpq
    simp only [k3F]
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | exact hle | omega
  F_top := ⟨0, by simp [k3F]⟩
  opposed p := by
    have hpos' : wedgeWith (star Ω) Ω ≠ 0 := by
      intro h
      apply hpos
      rw [wedgeWith_star, h, star_zero]
    simp only [k3F]
    rcases le_or_gt p 0 with h0 | h0
    · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Submodule.map_bot]
      exact isCompl_top_bot
    rcases eq_or_ne p 1 with rfl | h1
    · norm_num
      rw [map_conj_span]
      exact isCompl_ker_span _ hpos
    rcases eq_or_ne p 2 with rfl | h2
    · norm_num
      rw [map_conj_ker]
      exact (isCompl_ker_span _ hpos').symm
    · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega), map_conj_top]
      exact isCompl_bot_top

/-- **The Hodge classes of the K3-type structure: `x ∧ Ω = 0`.** -/
theorem mem_hodgeClasses_k3 (Ω : ComplexSpace (Fin 3)) (hiso : wedgeWith Ω Ω = 0)
    (hpos : wedgeWith Ω (star Ω) ≠ 0) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ hodgeClasses (k3HodgeStructure Ω hiso hpos) 1 ↔
      wedgeWith Ω (latticeToComplex (Fin 3) x) = 0 := by
  rw [mem_hodgeClasses_iff_F _ (by norm_num)]
  change latticeToComplex (Fin 3) x ∈ k3F Ω 1 ↔ _
  simp [k3F]

/-! ## The point `Z = i·1₂` -/

/-- `Ω₀ = e₁₂ − i e₁₄ + i e₂₃ − e₃₄` (`inl 0, inl 2, inr 2, inr 0 = 12, 14, 23, 34`). -/
noncomputable def omegaI : ComplexSpace (Fin 3) :=
  Sum.elim ![1, 0, -I] ![-1, 0, I]

theorem wedge_omegaI_self : wedgeWith omegaI omegaI = 0 := by
  simp [wedgeWith_apply, dualVec, omegaI, pluckerSign, Fintype.sum_sum_type, Fin.sum_univ_three]

theorem wedge_omegaI_star : wedgeWith omegaI (star omegaI) = -4 := by
  simp [wedgeWith_apply, dualVec, omegaI, pluckerSign, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring_nf

/-- **The weight-two Hodge structure on `Λ²H¹` of `E_i × E_i`.** -/
noncomputable def hodgeI : HodgeStructure (isBaseChange_latticeToComplex (Fin 3)) 2 :=
  k3HodgeStructure omegaI wedge_omegaI_self (by rw [wedge_omegaI_star]; norm_num)

/-- **At `Z = i·1₂` the Hodge classes are `x₁₂ = x₃₄`, `x₁₄ = x₂₃`.** -/
theorem mem_hodgeClasses_omegaI (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ hodgeClasses hodgeI 1 ↔ x (inl 0) = x (inr 0) ∧ x (inl 2) = x (inr 2) := by
  unfold hodgeI
  rw [mem_hodgeClasses_k3]
  simp only [wedgeWith_apply, dualVec, omegaI, pluckerSign, Fintype.sum_sum_type,
    Fin.sum_univ_three, latticeToComplex_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    constructor
    · have h' : (x (inl 0) : ℝ) = x (inr 0) := by linarith
      exact_mod_cast h'
    · have h' : (x (inl 2) : ℝ) = x (inr 2) := by linarith
      exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- The Hodge classes at `Z = i·1₂` as `ℤ⁴`: `(x₁₂, x₁₃, x₂₄, x₁₄)`. -/
noncomputable def hodgeClassesEquiv : hodgeClasses hodgeI 1 ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun x := ![x.1 (inl 0), x.1 (inl 1), x.1 (inr 1), x.1 (inl 2)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨Sum.elim ![v 0, v 1, v 3] ![v 0, v 2, v 3],
    (mem_hodgeClasses_omegaI _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := (mem_hodgeClasses_omegaI x.1).mp x.2
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h1, h2]
  right_inv v := by ext i; fin_cases i <;> rfl

/-- **The Hodge classes at `Z = i·1₂` form a lattice of rank 4.** -/
theorem finrank_hodgeClasses_omegaI : Module.finrank ℤ (hodgeClasses hodgeI 1) = 4 := by
  rw [hodgeClassesEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ## `Ω₀` is `Λ²` of the `i`-eigenspace of `J` -/

/-- The `i`-eigenvectors `ω₁ = e₁ − i e₃`, `ω₂ = e₂ − i e₄` (coordinates `1, 2, 3, 4 = inl 0, inl 1,
inr 0, inr 1` of `ℂ^{Fin 2 ⊕ Fin 2}`). -/
noncomputable def omega1 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![-I, 0]
noncomputable def omega2 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, -I]

/-- **`ω₁, ω₂` are `i`-eigenvectors of `J`**, the complex structure of `Z = i·1₂`
(`TauTrack.Siegel.complexStructure_zero_one`). -/
theorem J_mulVec_omega : (Matrix.J (Fin 2) ℂ).mulVec omega1 = I • omega1 ∧
    (Matrix.J (Fin 2) ℂ).mulVec omega2 = I • omega2 := by
  constructor <;> funext i <;> rcases i with j | j <;> fin_cases j <;>
    simp [Matrix.J, omega1, omega2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, Fin.sum_univ_two]

/-- The Plücker coordinates of `u ∧ v` in our indexing (`12, 13, 14 | 34, 24, 23`). -/
def plucker (u v : Fin 2 ⊕ Fin 2 → ℂ) : ComplexSpace (Fin 3) :=
  let c : Fin 4 → Fin 2 ⊕ Fin 2 := ![inl 0, inl 1, inr 0, inr 1]
  let w : Fin 4 → Fin 4 → ℂ := fun a b ↦ u (c a) * v (c b) - u (c b) * v (c a)
  Sum.elim ![w 0 1, w 0 2, w 0 3] ![w 2 3, w 1 3, w 1 2]

/-- **`Ω₀ = ω₁ ∧ ω₂`**: the `(2,0)` line of `Λ²` is `Λ²H^{1,0}`. -/
theorem plucker_omega : plucker omega1 omega2 = omegaI := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [plucker, omega1, omega2, omegaI]

end TauTrack.HodgeStructures
