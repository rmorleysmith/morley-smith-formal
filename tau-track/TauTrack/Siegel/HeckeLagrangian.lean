module

public import TauTrack.Siegel.HeckeCosets
import Mathlib.Tactic

/-!
# The cosets of `T(m)` are Lagrangian submodules of `(ℤ/m)^{2n}`

Let `ω(x, y) = x J yᵀ` be the symplectic form on `(ℤ/m)^{2n}` (`omegaMod`). For `γ ∈ O(m)` let
`L(γ)` be the row space of `γ` modulo `m` (`Sim.rowSpace`).

* `Sim.mem_rowSpace_iff_omegaMod`: **`L(γ)` is its own orthogonal complement**: `y ∈ L(γ)` if and
  only if `ω(y, z) = 0` for every `z ∈ L(γ)`. For `m = p` prime this says that `L(γ)` is a
  Lagrangian subspace of `𝔽_p^{2n}`.
* `Sim.mk_eq_mk_iff_rowSpace_eq`: **`Γγ = Γγ'` if and only if `L(γ) = L(γ')`.**
* `HeckeQuot.lagrangian`, `HeckeQuot.lagrangian_injective`: so `Γγ ↦ L(γ)` is an injection of
  `Sp(2n, ℤ) \ O(m)` into the self-orthogonal submodules of `(ℤ/m)^{2n}`.
* `Sim.rowSpace_mulRight`: right multiplication by `g ∈ Sp(2n, ℤ)` on cosets is the linear
  action of `g` modulo `m` on these submodules.

The proofs use only the two relations `γ J γᵀ = m J` and `γᵀ J γ = m J`:

* `ω(xγ', yγ) = x (γ' J γᵀ) yᵀ`, so the coset criterion `γ' J γᵀ ≡ 0` of `HeckeCosets.lean` says
  exactly that `L(γ')` is orthogonal to `L(γ)`; with `γ' = γ` it says `L(γ)` is isotropic.
* If `y` is orthogonal to `L(γ)`, lift `y` to an integral vector `X`. Then `X J γᵀ = m w` for
  an integral `w`, and multiplying by `J γ` gives `−m X = m (w J) γ`, so `X = −(w J) γ` is an
  integral combination of the rows of `γ`.

Not proved here: that every self-orthogonal submodule which is free of rank `n` arises (for `m`
prime this is surjectivity onto the Lagrangian subspaces of `𝔽_p^{2n}`). At `m = p` the
linear-algebra half is now proved: every Lagrangian of `𝔽_p^{2n}` is spanned by the bottom rows
of a matrix in `Sp(2n, 𝔽_p)` (`completeSp`, `Dickson.lean`). The remaining half is to lift that
matrix to `Sp(2n, ℤ)` (strong approximation), which is open and has not been tried. For
composite `m` nothing has been tried.


Batch S19(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- The symplectic form `ω(x, y) = x J yᵀ` on `(ℤ/m)^{2n}`. -/
def omegaMod (m : ℕ) (x y : n ⊕ n → ZMod m) : ZMod m := x ⬝ᵥ (J n (ZMod m) *ᵥ y)

namespace Sim

/-- `γ` modulo `m`. -/
def red (γ : Sim n m) : Matrix (n ⊕ n) (n ⊕ n) (ZMod m) := γ.1.map (Int.castRingHom (ZMod m))

/-- `L(γ)`: the row space of `γ` modulo `m`. -/
def rowSpace (γ : Sim n m) : Submodule (ZMod m) (n ⊕ n → ZMod m) :=
  LinearMap.range (Matrix.vecMulLinear γ.red)

theorem mem_rowSpace {γ : Sim n m} {y : n ⊕ n → ZMod m} :
    y ∈ γ.rowSpace ↔ ∃ x, x ᵥ* γ.red = y := by
  simp [rowSpace, LinearMap.mem_range]

/-- `ω(xγ', yγ) = x (γ' J γᵀ) yᵀ`. -/
theorem omegaMod_vecMul (γ γ' : Sim n m) (x y : n ⊕ n → ZMod m) :
    omegaMod m (x ᵥ* γ'.red) (y ᵥ* γ.red) =
      x ⬝ᵥ ((γ'.1 * J n ℤ * γ.1ᵀ).map (Int.castRingHom (ZMod m)) *ᵥ y) := by
  have hJ : (J n ℤ).map (Int.castRingHom (ZMod m)) = J n (ZMod m) :=
    map_J (l := n) (R := ℤ) (Int.castRingHom (ZMod m))
  rw [omegaMod, red, red, Matrix.map_mul, Matrix.map_mul, hJ, transpose_map,
    ← mulVec_transpose (γ.1.map (Int.castRingHom (ZMod m))) y, ← dotProduct_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- The coset criterion as orthogonality: `Γγ = Γγ'` if and only if `L(γ')` is orthogonal to
`L(γ)`. -/
theorem mk_eq_mk_iff_omegaMod [NeZero m] (γ γ' : Sim n m) :
    Sim.mk γ = Sim.mk γ' ↔ ∀ x y, omegaMod m (x ᵥ* γ'.red) (y ᵥ* γ.red) = 0 := by
  rw [mk_eq_mk_iff_dvd]
  constructor
  · intro h x y
    have h0 : (γ'.1 * J n ℤ * γ.1ᵀ).map (Int.castRingHom (ZMod m)) = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.zero_apply, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
    rw [omegaMod_vecMul, h0, zero_mulVec, dotProduct_zero]
  · intro h i j
    have h1 := h (Pi.single i 1) (Pi.single j 1)
    rw [omegaMod_vecMul, mulVec_single_one, single_one_dotProduct] at h1
    simp only [Matrix.col_apply, Matrix.map_apply, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1

/-- `L(γ)` is isotropic. -/
theorem omegaMod_rowSpace [NeZero m] (γ : Sim n m) {y z : n ⊕ n → ZMod m}
    (hy : y ∈ γ.rowSpace) (hz : z ∈ γ.rowSpace) : omegaMod m y z = 0 := by
  obtain ⟨x, rfl⟩ := mem_rowSpace.mp hy
  obtain ⟨x', rfl⟩ := mem_rowSpace.mp hz
  exact (mk_eq_mk_iff_omegaMod γ γ).mp rfl x x'

/-- A vector orthogonal to `L(γ)` lies in `L(γ)`. -/
theorem mem_rowSpace_of_omegaMod [NeZero m] (γ : Sim n m) {y : n ⊕ n → ZMod m}
    (h : ∀ z ∈ γ.rowSpace, omegaMod m y z = 0) : y ∈ γ.rowSpace := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hJ : (J n ℤ).map (Int.castRingHom (ZMod m)) = J n (ZMod m) :=
    map_J (l := n) (R := ℤ) (Int.castRingHom (ZMod m))
  -- an integral lift of `y`
  obtain ⟨X, hX⟩ : ∃ X : n ⊕ n → ℤ, (Int.castRingHom (ZMod m)) ∘ X = y :=
    ⟨fun i => (ZMod.intCast_surjective (y i)).choose, funext fun i => by
      simpa using (ZMod.intCast_surjective (y i)).choose_spec⟩
  -- `X J γᵀ ≡ 0`
  have hd : ∀ j, (m : ℤ) ∣ (X ᵥ* (J n ℤ * γ.1ᵀ)) j := by
    intro j
    have h1 := h (Pi.single j 1 ᵥ* γ.red) (mem_rowSpace.mpr ⟨_, rfl⟩)
    rw [omegaMod, ← mulVec_transpose γ.red, mulVec_mulVec, mulVec_single_one,
      ← hX] at h1
    have h2 := RingHom.map_vecMul (Int.castRingHom (ZMod m)) (J n ℤ * γ.1ᵀ) X j
    rw [Matrix.map_mul, hJ, transpose_map] at h2
    have h3 : (Int.castRingHom (ZMod m)) ((X ᵥ* (J n ℤ * γ.1ᵀ)) j) = 0 := by
      rw [h2, ← h1]
      rfl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h3)
  set w : n ⊕ n → ℤ := fun j => (X ᵥ* (J n ℤ * γ.1ᵀ)) j / (m : ℤ) with hw
  have hw' : X ᵥ* (J n ℤ * γ.1ᵀ) = (m : ℤ) • w := by
    funext j
    simp only [hw, Pi.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hd j)]
  -- `X = −(w J) γ`
  have hXw : X = (-(w ᵥ* J n ℤ)) ᵥ* γ.1 := by
    apply smul_right_injective _ hm
    change (m : ℤ) • X = (m : ℤ) • ((-(w ᵥ* J n ℤ)) ᵥ* γ.1)
    have e : J n ℤ * γ.1ᵀ * (J n ℤ * γ.1) = -((m : ℤ) • 1) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc γ.1ᵀ, γ.transpose_rel, Matrix.mul_smul, J_squared]
      simp
    have h2 : (X ᵥ* (J n ℤ * γ.1ᵀ)) ᵥ* (J n ℤ * γ.1) = -((m : ℤ) • X) := by
      rw [vecMul_vecMul, e, vecMul_neg, vecMul_smul, vecMul_one]
    rw [hw', smul_vecMul, ← vecMul_vecMul] at h2
    rw [neg_vecMul, smul_neg, h2, neg_neg]
  refine mem_rowSpace.mpr ⟨(Int.castRingHom (ZMod m)) ∘ (-(w ᵥ* J n ℤ)), ?_⟩
  rw [← hX]
  funext i
  have h4 := RingHom.map_vecMul (Int.castRingHom (ZMod m)) γ.1 (-(w ᵥ* J n ℤ)) i
  rw [← hXw] at h4
  exact h4.symm

/-- **`L(γ)` is its own orthogonal complement.** -/
theorem mem_rowSpace_iff_omegaMod [NeZero m] (γ : Sim n m) (y : n ⊕ n → ZMod m) :
    y ∈ γ.rowSpace ↔ ∀ z ∈ γ.rowSpace, omegaMod m y z = 0 :=
  ⟨fun hy _ hz => γ.omegaMod_rowSpace hy hz, γ.mem_rowSpace_of_omegaMod⟩

theorem mk_eq_mk_iff_rowSpace_le [NeZero m] (γ γ' : Sim n m) :
    Sim.mk γ = Sim.mk γ' ↔ γ'.rowSpace ≤ γ.rowSpace := by
  rw [mk_eq_mk_iff_omegaMod]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := mem_rowSpace.mp hy
    refine γ.mem_rowSpace_of_omegaMod fun z hz => ?_
    obtain ⟨x', rfl⟩ := mem_rowSpace.mp hz
    exact h x x'
  · intro h x y
    exact γ.omegaMod_rowSpace (h (mem_rowSpace.mpr ⟨x, rfl⟩)) (mem_rowSpace.mpr ⟨y, rfl⟩)

/-- **`Γγ = Γγ'` if and only if `γ` and `γ'` have the same row space modulo `m`.** -/
theorem mk_eq_mk_iff_rowSpace_eq [NeZero m] (γ γ' : Sim n m) :
    Sim.mk γ = Sim.mk γ' ↔ γ.rowSpace = γ'.rowSpace :=
  ⟨fun h => le_antisymm ((mk_eq_mk_iff_rowSpace_le γ' γ).mp h.symm)
    ((mk_eq_mk_iff_rowSpace_le γ γ').mp h),
   fun h => (mk_eq_mk_iff_rowSpace_le γ γ').mpr h.ge⟩

/-- Right multiplication by `g ∈ Sp(2n, ℤ)` moves the row space by `g` modulo `m`. -/
theorem rowSpace_mulRight (γ : Sim n m) (g : symplecticGroup n ℤ) :
    (γ.mulRight g).rowSpace =
      γ.rowSpace.map (Matrix.vecMulLinear (g.1.map (Int.castRingHom (ZMod m)))) := by
  have e : (γ.mulRight g).red = γ.red * g.1.map (Int.castRingHom (ZMod m)) := by
    rw [red, red, mulRight_val, Matrix.map_mul]
  ext y
  simp only [mem_rowSpace, Submodule.mem_map, Matrix.vecMulLinear_apply, e]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* γ.red, ⟨x, rfl⟩, vecMul_vecMul _ _ _⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (vecMul_vecMul _ _ _).symm⟩

end Sim

/-- The self-orthogonal submodule `L(γ)` of `(ℤ/m)^{2n}` attached to the coset `Γγ`. -/
def HeckeQuot.lagrangian [NeZero m] (q : HeckeQuot n m) : Submodule (ZMod m) (n ⊕ n → ZMod m) :=
  Quotient.liftOn q Sim.rowSpace fun γ γ' h =>
    (Sim.mk_eq_mk_iff_rowSpace_eq γ γ').mp (Quotient.sound h)

theorem HeckeQuot.lagrangian_mk [NeZero m] (γ : Sim n m) :
    (Sim.mk γ).lagrangian = γ.rowSpace := rfl

/-- **Distinct cosets have distinct row spaces modulo `m`.** -/
theorem HeckeQuot.lagrangian_injective [NeZero m] :
    Function.Injective (HeckeQuot.lagrangian (n := n) (m := m)) := by
  intro q q' h
  induction q using Quotient.inductionOn with
  | _ γ =>
    induction q' using Quotient.inductionOn with
    | _ γ' => exact (Sim.mk_eq_mk_iff_rowSpace_eq γ γ').mpr h

/-- **The submodule of a coset is its own orthogonal complement.** -/
theorem HeckeQuot.mem_lagrangian_iff [NeZero m] (q : HeckeQuot n m) (y : n ⊕ n → ZMod m) :
    y ∈ q.lagrangian ↔ ∀ z ∈ q.lagrangian, omegaMod m y z = 0 := by
  induction q using Quotient.inductionOn with
  | _ γ => exact γ.mem_rowSpace_iff_omegaMod y

end TauTrack.Siegel
