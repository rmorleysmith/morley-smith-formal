module

public import TauTrack.Siegel.Theta

/-!
# The Fourier expansion of the theta series in degree `n`

Grouping the tuples `x ∈ Lⁿ` by their Gram matrix `T = G(x)` gives

  `Θ_L^{(n)}(Z) = ∑_T r_L(T) · exp(π i · tr(T Z))`,

where `r_L(T)` is the number of tuples with Gram matrix `T` (the representation number).

* `repNumber L T`: the number of `x ∈ Lⁿ` with `G(x) = T`.
* `finite_gramL_fiber`: there are finitely many such tuples.
* `siegelTheta_eq_tsum_repNumber`: the Fourier expansion.
* `repNumber_zero`: the constant coefficient is `1`; so `Θ_L` is never a cusp form.
* `posSemidef_of_repNumber_ne_zero`: only positive semidefinite `T` occur.

Batch S4, theta case (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real RealInnerProductSpace ComplexOrder MatrixOrder

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exponential `exp(π i · tr(T Z))` attached to a real matrix `T`. -/
noncomputable def fourierTerm (T : Matrix n n ℝ) (Z : Matrix n n ℂ) : ℂ :=
  cexp (π * I * (cx T * Z).trace)

theorem thetaTerm_eq_fourierTerm {L : Submodule ℤ E} (x : n → L) (Z : Matrix n n ℂ) :
    thetaTerm x Z = fourierTerm (gramL x) Z := rfl

/-- The representation number: how many tuples of `Lⁿ` have Gram matrix `T`. -/
noncomputable def repNumber (L : Submodule ℤ E) (T : Matrix n n ℝ) : ℕ :=
  Nat.card {x : n → L // gramL x = T}

/-- Only finitely many tuples of lattice vectors have a given Gram matrix. -/
theorem finite_gramL_fiber (L : Submodule ℤ E) [DiscreteTopology L] (T : Matrix n n ℝ) :
    Finite {x : n → L // gramL x = T} := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have hZ : (((I : ℂ) • (1 : Matrix n n ℂ)).map Complex.im).PosDef := by
    have : ((I : ℂ) • (1 : Matrix n n ℂ)).map Complex.im = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]; exact Matrix.PosDef.one
  have hs := (summable_norm_thetaTerm L hZ).comp_injective
    (Subtype.val_injective (p := fun x : n → L => gramL x = T))
  have hconst : (fun x : {x : n → L // gramL x = T} => ‖thetaTerm x.1 (I • (1 : Matrix n n ℂ))‖)
      = fun _ => ‖fourierTerm T (I • (1 : Matrix n n ℂ))‖ := by
    funext x; rw [thetaTerm_eq_fourierTerm, x.2]
  rw [Function.comp_def, hconst, summable_const_iff] at hs
  exact (Complex.exp_ne_zero _) (norm_eq_zero.mp hs)

/-- The Fourier expansion of the theta series: `Θ_L(Z) = ∑_T r_L(T) · exp(π i · tr(T Z))`.
The sum is over all real matrices; `r_L(T)` vanishes unless `T` is a Gram matrix of `L`. -/
theorem siegelTheta_eq_tsum_repNumber (L : Submodule ℤ E) [DiscreteTopology L]
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    siegelTheta L Z = ∑' T : Matrix n n ℝ, (repNumber L T : ℂ) * fourierTerm T Z := by
  have hs := summable_thetaTerm L hZ
  let e := Equiv.sigmaFiberEquiv (gramL (n := n) (L := L))
  rw [siegelTheta, ← e.tsum_eq]
  have hs' : Summable fun c : (Σ T : Matrix n n ℝ, {x : n → L // gramL x = T}) =>
      thetaTerm (e c) Z := e.summable_iff.mpr hs
  rw [hs'.tsum_sigma' (fun T => ?_)]
  · refine tsum_congr fun T => ?_
    have : (fun c : {x : n → L // gramL x = T} => thetaTerm (e ⟨T, c⟩) Z)
        = fun _ => fourierTerm T Z := by
      funext c; rw [thetaTerm_eq_fourierTerm]; exact congrArg (fourierTerm · Z) c.2
    rw [this, tsum_const, repNumber, nsmul_eq_mul]
  · have := finite_gramL_fiber L T
    exact Summable.of_finite

/-- A tuple has Gram matrix zero only if it is zero. -/
theorem gramL_eq_zero_iff {L : Submodule ℤ E} (x : n → L) : gramL x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have := congrFun (congrFun h i) i
    simpa using this
  · rintro rfl
    ext i j; simp

/-- The constant Fourier coefficient of a theta series is `1`: only the zero tuple has Gram
matrix zero. In particular a theta series is never a cusp form. -/
theorem repNumber_zero (L : Submodule ℤ E) : repNumber L (0 : Matrix n n ℝ) = 1 := by
  rw [repNumber, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (((gramL_eq_zero_iff a.1).mp a.2).trans
    ((gramL_eq_zero_iff b.1).mp b.2).symm)⟩, ⟨⟨0, (gramL_eq_zero_iff 0).mpr rfl⟩⟩⟩

/-- Only positive semidefinite matrices occur in the Fourier expansion. -/
theorem posSemidef_of_repNumber_ne_zero {L : Submodule ℤ E} {T : Matrix n n ℝ}
    (h : repNumber L T ≠ 0) : T.PosSemidef := by
  rw [repNumber] at h
  have hne : Nonempty {x : n → L // gramL x = T} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact h Nat.card_of_isEmpty
  obtain ⟨x, rfl⟩ := hne
  exact posSemidef_gramL x

end TauTrack.Siegel
