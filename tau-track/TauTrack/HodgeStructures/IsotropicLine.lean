module

public import TauTrack.HodgeStructures.WeightTwoPlucker
import Mathlib.Tactic

/-!
# Hodge structures of weight `2w` with `h^{2w,0} = 1`, and the Hodge classes of `T ⊗ T`

On TauCeti's standard lattice `ℤ^{l ⊕ l}` with an integral symmetric form `G`, a vector `Ω ∈ ℂ^{l ⊕ l}` with
`⟨Ω, Ω⟩ = 0` and `⟨Ω, Ω̄⟩ ≠ 0` defines a Hodge structure of weight `2w` (`w ≥ 1`):

`F^p = ⊤ (p ≤ 0)`, `Ω^⊥ (1 ≤ p ≤ w)`, `ℂΩ (w < p ≤ 2w)`, `0 (p > 2w)`,

so `H^{2w,0} = ℂΩ`, `H^{0,2w} = ℂΩ̄`, and everything else sits in `H^{w,w}` (`isoHodgeStructure`). Its Hodge
classes of type `(w,w)` are **the lattice vectors orthogonal to `Ω`** (`mem_hodgeClasses_iso`). For
`w = 1` this is a Hodge structure of K3 type (stage 9(b) is a special case with the wedge form).

Instances (stage 9(c)):
* `hodgeT`: the rank-2 transcendental lattice `T` of the Fermat quartic (stage 7; the form `diag(8,8)` is
  replaced by its multiple `1`, which has the same orthogonals), weight 2, type `(2,0) + (0,2)`,
  `ω = e₁ + ie₂`. `hodgeClasses_T_eq_bot`: **`T` has no Hodge classes.** `iotaT_omega`: **the rotation
  `ι : e₁ ↦ e₂ ↦ −e₁` (complex multiplication by `i`) sends `ω` to `−iω`.**
* `hodgeTT`: `T ⊗ T` (coordinates `eₐ ⊗ e_b`), weight 4, `Ω = ω ⊗ ω` (`kron_omegaT`).
  `mem_hodgeClasses_TT`: **its Hodge classes are the `x` with `x₁₁ = x₂₂` and `x₂₁ = −x₁₂`**;
  `finrank_hodgeClasses_TT`: **they have rank 2**, spanned by `e₁⊗e₁ + e₂⊗e₂` (the identity of `T`) and
  `e₁⊗e₂ − e₂⊗e₁` (the complex multiplication `ι`), as in stage 7.

Batch S42 (`docs/batches/S42-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeStructures

open TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

variable {l : Type*} [Fintype l]

/-- **The pairing `⟨u, v⟩ = ∑ uᵢ Gᵢⱼ vⱼ`** with an integral matrix `G`, as a functional of `v`. -/
noncomputable def pairWith (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (u : ComplexSpace l) :
    ComplexSpace l →ₗ[ℂ] ℂ where
  toFun v := ∑ i, ∑ j, u i * (G i j : ℂ) * v j
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem pairWith_apply (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (u v : ComplexSpace l) :
    pairWith G u v = ∑ i, ∑ j, u i * (G i j : ℂ) * v j := rfl

theorem pairWith_star (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (u v : ComplexSpace l) :
    pairWith G u (star v) = star (pairWith G (star u) v) := by
  simp only [pairWith_apply, star_sum, star_mul', Pi.star_apply, Complex.star_def,
    Complex.conj_conj, map_intCast]

theorem pairWith_symm {G : Matrix (l ⊕ l) (l ⊕ l) ℤ} (hG : G.IsSymm) (u v : ComplexSpace l) :
    pairWith G u v = pairWith G v u := by
  rw [pairWith_apply, pairWith_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hG.apply i j]
  ring

theorem latticeConjugation_std_apply' (z : ComplexSpace l) :
    (latticeConjugation (isBaseChange_latticeToComplex l)).toEquiv z = star z := by
  rw [latticeConjugation_toEquiv_apply, latticeConj_apply]

theorem map_conj_span' (Ω : ComplexSpace l) :
    (ℂ ∙ Ω).map (latticeConjugation (isBaseChange_latticeToComplex l)).toEquiv.toLinearMap =
      ℂ ∙ star Ω := by
  rw [Submodule.map_span, Set.image_singleton]
  simp only [LinearEquiv.coe_coe, latticeConjugation_std_apply']

theorem map_conj_ker' (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (Ω : ComplexSpace l) :
    (LinearMap.ker (pairWith G Ω)).map
        (latticeConjugation (isBaseChange_latticeToComplex l)).toEquiv.toLinearMap =
      LinearMap.ker (pairWith G (star Ω)) := by
  ext z
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe,
    latticeConjugation_std_apply']
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [pairWith_star, star_star, hy, star_zero]
  · intro hz
    refine ⟨star z, ?_, star_star z⟩
    rw [pairWith_star, hz, star_zero]

theorem map_conj_top' :
    (⊤ : Submodule ℂ (ComplexSpace l)).map
        (latticeConjugation (isBaseChange_latticeToComplex l)).toEquiv.toLinearMap = ⊤ := by
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (latticeConjugation _).toEquiv.surjective

/-- The filtration of weight `2w` attached to `Ω`. -/
noncomputable def isoF (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (Ω : ComplexSpace l) (w : ℕ) (p : ℤ) :
    Submodule ℂ (ComplexSpace l) :=
  if p ≤ 0 then ⊤ else if p ≤ w then LinearMap.ker (pairWith G Ω)
    else if p ≤ 2 * w then ℂ ∙ Ω else ⊥

section Filtration

variable (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (Ω : ComplexSpace l) (w : ℕ)

theorem isoF_top {p : ℤ} (hp : p ≤ 0) : isoF G Ω w p = ⊤ := by
  simp [isoF, hp]

theorem isoF_ker {p : ℤ} (h0 : 0 < p) (hw : p ≤ w) : isoF G Ω w p = LinearMap.ker (pairWith G Ω) := by
  simp [isoF, show ¬ p ≤ 0 by omega, hw]

theorem isoF_span {p : ℤ} (hw : (w : ℤ) < p) (h2 : p ≤ 2 * w) : isoF G Ω w p = ℂ ∙ Ω := by
  simp [isoF, show ¬ p ≤ 0 by omega, show ¬ p ≤ (w : ℤ) by omega, h2]

theorem isoF_bot {p : ℤ} (h2 : 2 * (w : ℤ) < p) : isoF G Ω w p = ⊥ := by
  simp [isoF, show ¬ p ≤ 0 by omega, show ¬ p ≤ (w : ℤ) by omega, show ¬ p ≤ 2 * (w : ℤ) by omega]

end Filtration

/-- **The Hodge structure of weight `2w` with `H^{2w,0} = ℂΩ`.** -/
noncomputable def isoHodgeStructure (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (hG : G.IsSymm)
    (Ω : ComplexSpace l) (hiso : pairWith G Ω Ω = 0) (hpos : pairWith G Ω (star Ω) ≠ 0)
    (w : ℕ) (hw : 1 ≤ w) :
    HodgeStructure (isBaseChange_latticeToComplex l) (2 * w) where
  F := isoF G Ω w
  F_antitone := by
    have hle : (ℂ ∙ Ω) ≤ LinearMap.ker (pairWith G Ω) := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hiso
    intro p q hpq
    simp only [isoF]
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | exact hle | omega
  F_top := ⟨0, isoF_top G Ω w le_rfl⟩
  opposed p := by
    have hpos' : pairWith G (star Ω) Ω ≠ 0 := by rwa [pairWith_symm hG]
    have hw' : (1 : ℤ) ≤ w := by exact_mod_cast hw
    rcases le_or_gt p 0 with h0 | h0
    · rw [isoF_top G Ω w h0, isoF_bot G Ω w (by omega), Submodule.map_bot]
      exact isCompl_top_bot
    rcases le_or_gt p w with h1 | h1
    · rw [isoF_ker G Ω w h0 h1, isoF_span G Ω w (by omega) (by omega), map_conj_span']
      exact isCompl_ker_span _ hpos
    rcases le_or_gt p (2 * w) with h2 | h2
    · rw [isoF_span G Ω w h1 h2, isoF_ker G Ω w (by omega) (by omega), map_conj_ker']
      exact (isCompl_ker_span _ hpos').symm
    · rw [isoF_bot G Ω w h2, isoF_top G Ω w (by omega), map_conj_top']
      exact isCompl_bot_top

/-- **Its Hodge classes of type `(w,w)` are the lattice vectors orthogonal to `Ω`.** -/
theorem mem_hodgeClasses_iso (G : Matrix (l ⊕ l) (l ⊕ l) ℤ) (hG : G.IsSymm) (Ω : ComplexSpace l)
    (hiso : pairWith G Ω Ω = 0) (hpos : pairWith G Ω (star Ω) ≠ 0) (w : ℕ) (hw : 1 ≤ w)
    (x : StandardWeightOne.Lattice l) :
    x ∈ hodgeClasses (isoHodgeStructure G hG Ω hiso hpos w hw) w ↔
      pairWith G Ω (latticeToComplex l x) = 0 := by
  rw [mem_hodgeClasses_iff_F _ (by ring)]
  change latticeToComplex l x ∈ isoF G Ω w w ↔ _
  rw [isoF_ker G Ω w (by exact_mod_cast hw) le_rfl, LinearMap.mem_ker]

/-! ## The transcendental lattice `T` of the Fermat quartic -/

/-- `ω = e₁ + ie₂` on `T = ℤ^{Fin 1 ⊕ Fin 1}` (`e₁ = inl 0`, `e₂ = inr 0`). -/
noncomputable def omegaT : ComplexSpace (Fin 1) := Sum.elim ![1] ![I]

theorem pair_omegaT_self : pairWith 1 omegaT omegaT = 0 := by
  simp [pairWith_apply, omegaT, Fintype.sum_sum_type, Matrix.one_apply]

theorem pair_omegaT_star : pairWith 1 omegaT (star omegaT) = 2 := by
  simp [pairWith_apply, omegaT, Fintype.sum_sum_type, Matrix.one_apply]
  norm_num

/-- **`T` as a Hodge structure of weight 2 and type `(2,0) + (0,2)`.** -/
noncomputable def hodgeT :
    HodgeStructure (isBaseChange_latticeToComplex (Fin 1)) (2 * ((1 : ℕ) : ℤ)) :=
  isoHodgeStructure 1 (Matrix.isSymm_one) omegaT pair_omegaT_self
    (by rw [pair_omegaT_star]; norm_num) 1 le_rfl

/-- **`T` has no Hodge classes.** -/
theorem hodgeClasses_T_eq_bot : hodgeClasses hodgeT 1 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have h := (mem_hodgeClasses_iso _ _ _ _ _ 1 le_rfl x).mp hx
  simp [pairWith_apply, omegaT, Fintype.sum_sum_type, Matrix.one_apply] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  funext i
  rcases i with j | j <;> fin_cases j
  · exact_mod_cast hre
  · exact_mod_cast him

/-- **Complex multiplication by `i` on `T`**: the rotation `e₁ ↦ e₂ ↦ −e₁` sends `ω` to `−iω`. -/
noncomputable def iotaT (v : ComplexSpace (Fin 1)) : ComplexSpace (Fin 1) :=
  Sum.elim (fun _ ↦ -v (inr 0)) (fun _ ↦ v (inl 0))

theorem iotaT_omega : iotaT omegaT = -I • omegaT := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [iotaT, omegaT]

/-! ## `T ⊗ T` -/

/-- Coordinates `eₐ ⊗ e_b` of `T ⊗ T` on `ℤ^{Fin 2 ⊕ Fin 2}`: `inl 0, inl 1, inr 0, inr 1 = 11, 12, 21, 22`. -/
def kron (u v : ComplexSpace (Fin 1)) : ComplexSpace (Fin 2) :=
  Sum.elim ![u (inl 0) * v (inl 0), u (inl 0) * v (inr 0)]
    ![u (inr 0) * v (inl 0), u (inr 0) * v (inr 0)]

/-- `Ω = ω ⊗ ω = e₁₁ + i e₁₂ + i e₂₁ − e₂₂`. -/
noncomputable def omegaTT : ComplexSpace (Fin 2) := Sum.elim ![1, I] ![I, -1]

theorem kron_omegaT : kron omegaT omegaT = omegaTT := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [kron, omegaT, omegaTT]

theorem pair_omegaTT_self : pairWith 1 omegaTT omegaTT = 0 := by
  simp [pairWith_apply, omegaTT, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

theorem pair_omegaTT_star : pairWith 1 omegaTT (star omegaTT) = 4 := by
  simp [pairWith_apply, omegaTT, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  norm_num

/-- **`T ⊗ T` as a Hodge structure of weight 4**, `H^{4,0} = ℂ(ω ⊗ ω)`. -/
noncomputable def hodgeTT :
    HodgeStructure (isBaseChange_latticeToComplex (Fin 2)) (2 * ((2 : ℕ) : ℤ)) :=
  isoHodgeStructure 1 (Matrix.isSymm_one) omegaTT pair_omegaTT_self
    (by rw [pair_omegaTT_star]; norm_num) 2 (by norm_num)

/-- **The Hodge classes of `T ⊗ T`: `x₁₁ = x₂₂` and `x₂₁ = −x₁₂`.** -/
theorem mem_hodgeClasses_TT (x : StandardWeightOne.Lattice (Fin 2)) :
    x ∈ hodgeClasses hodgeTT 2 ↔ x (inl 0) = x (inr 1) ∧ x (inr 0) = -x (inl 1) := by
  refine (mem_hodgeClasses_iso 1 Matrix.isSymm_one omegaTT pair_omegaTT_self
    (by rw [pair_omegaTT_star]; norm_num) 2 (by norm_num) x).trans ?_
  simp only [pairWith_apply, omegaTT, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
    latticeToComplex_apply]
  simp
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    constructor
    · have h' : (x (inl 0) : ℝ) = x (inr 1) := by linarith
      exact_mod_cast h'
    · have h' : (x (inr 0) : ℝ) = -x (inl 1) := by linarith
      exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    push_cast
    ring

/-- The Hodge classes of `T ⊗ T` as `ℤ²`: `m (e₁⊗e₁ + e₂⊗e₂) + n (e₁⊗e₂ − e₂⊗e₁) ↦ (m, n)`. -/
noncomputable def hodgeClassesTTEquiv : hodgeClasses hodgeTT 2 ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.1 (inl 0), x.1 (inl 1)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨Sum.elim ![v 0, v 1] ![-v 1, v 0], (mem_hodgeClasses_TT _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := (mem_hodgeClasses_TT x.1).mp x.2
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h1, h2]
  right_inv v := by ext i; fin_cases i <;> rfl

/-- **The Hodge classes of `T ⊗ T` have rank 2.** -/
theorem finrank_hodgeClasses_TT : Module.finrank ℤ (hodgeClasses hodgeTT 2) = 2 := by
  rw [hodgeClassesTTEquiv.finrank_eq, Module.finrank_fin_fun]

end TauTrack.HodgeStructures
