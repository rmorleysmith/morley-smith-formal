module

public import TauTrack.Siegel.Theta

/-!
# The orthogonal group of the lattice acts on the theta series

The set `Lⁿ` of `n`-tuples of lattice vectors carries two commuting actions:

* the orthogonal group `O(L)` of the lattice (isometries of the ambient space that map `L` onto
  itself) acts on the vectors;
* `GL(n, ℤ)` acts on the index of the tuple (`tupleMul`).

The Gram matrix `(⟪x_i, x_j⟫)` is unchanged by the first and conjugated by the second. So every
term of the theta series is invariant under `O(L)`, while the series transforms under the Siegel
modular group through the second action. This is the elementary shape of the pair
`(O(L), Sp(2n))`.

* `latticeOrthogonalGroup L`: the group `O(L)`.
* `orthAct g x`: the action of `g ∈ O(L)` on a tuple.
* `gramL_orthAct`, `thetaTerm_orthAct`: the Gram matrix and the theta term are invariant.
* `orthAct_tupleMul`: the two actions commute.
* `siegelTheta_map_isometry`: isometric lattices have the same theta series in every degree.

Batch S15(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real RealInnerProductSpace

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal group `O(L)` of a lattice: the linear isometries `g` of the ambient space
with `g(L) = L`. -/
def latticeOrthogonalGroup (L : Submodule ℤ E) : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {g | ∀ v, g v ∈ L ↔ v ∈ L}
  mul_mem' {g h} hg hh v := by
    change g (h v) ∈ L ↔ v ∈ L
    rw [hg, hh]
  one_mem' v := Iff.rfl
  inv_mem' {g} hg v := by
    have h := hg (g⁻¹ v)
    have e : g (g⁻¹ v) = v := g.apply_symm_apply v
    rw [e] at h
    exact h.symm

theorem mem_latticeOrthogonalGroup {L : Submodule ℤ E} {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ latticeOrthogonalGroup L ↔ ∀ v, g v ∈ L ↔ v ∈ L := Iff.rfl

/-- `−1` lies in `O(L)`. -/
theorem neg_mem_latticeOrthogonalGroup (L : Submodule ℤ E) :
    LinearIsometryEquiv.neg ℝ ∈ latticeOrthogonalGroup L := by
  intro v
  simp

/-- The action of `g ∈ O(L)` on a tuple of lattice vectors. -/
def orthAct {L : Submodule ℤ E} (g : latticeOrthogonalGroup L) (x : n → L) : n → L :=
  fun i => ⟨g.1 (x i), (g.2 _).mpr (x i).2⟩

@[simp] theorem coe_orthAct {L : Submodule ℤ E} (g : latticeOrthogonalGroup L) (x : n → L)
    (i : n) : ((orthAct g x i : L) : E) = g.1 (x i) := rfl

theorem orthAct_one {L : Submodule ℤ E} (x : n → L) : orthAct 1 x = x := rfl

theorem orthAct_mul {L : Submodule ℤ E} (g h : latticeOrthogonalGroup L) (x : n → L) :
    orthAct (g * h) x = orthAct g (orthAct h x) := rfl

/-- The Gram matrix of a tuple is invariant under `O(L)`. -/
theorem gramL_orthAct {L : Submodule ℤ E} (g : latticeOrthogonalGroup L) (x : n → L) :
    gramL (orthAct g x) = gramL x := by
  ext i j
  simp only [gramL_apply, coe_orthAct, LinearIsometryEquiv.inner_map_map]

/-- Every term of the theta series is invariant under `O(L)`. -/
theorem thetaTerm_orthAct {L : Submodule ℤ E} (g : latticeOrthogonalGroup L) (x : n → L)
    (Z : Matrix n n ℂ) : thetaTerm (orthAct g x) Z = thetaTerm x Z := by
  rw [thetaTerm, thetaTerm, gramL_orthAct]

/-- The actions of `O(L)` and of integral matrices on `Lⁿ` commute. -/
theorem orthAct_tupleMul {L : Submodule ℤ E} (g : latticeOrthogonalGroup L) (x : n → L)
    (U : Matrix n n ℤ) : orthAct g (tupleMul x U) = tupleMul (orthAct g x) U := by
  funext j
  apply Subtype.ext
  simp only [coe_orthAct, tupleMul, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul]

/-- **Isometric lattices have the same theta series**, in every degree. -/
theorem siegelTheta_map_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) (Z : Matrix n n ℂ) :
    siegelTheta (L.map ((g.toLinearEquiv : E →ₗ[ℝ] F).restrictScalars ℤ)) Z = siegelTheta L Z := by
  set f : E →ₗ[ℤ] F := (g.toLinearEquiv : E →ₗ[ℝ] F).restrictScalars ℤ with hf
  have hinj : Function.Injective f := g.injective
  let e : (n → L) ≃ (n → L.map f) :=
    Equiv.piCongrRight fun _ => (Submodule.equivMapOfInjective f hinj L).toEquiv
  unfold siegelTheta
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [thetaTerm, thetaTerm]
  have hG : gramL (e x) = gramL x := by
    ext i j
    simp only [gramL_apply]
    have hi : ∀ i, ((e x i : L.map f) : F) = g (x i) := fun i => rfl
    rw [hi, hi, LinearIsometryEquiv.inner_map_map]
  rw [hG]

end TauTrack.Siegel
