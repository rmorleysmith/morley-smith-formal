module

public import TauTrack.Siegel.ThetaModular
public import TauTrack.Siegel.ThetaFourier
public import TauTrack.Siegel.CuspForm
import Mathlib.Tactic

/-!
# The Fourier coefficients of a theta series are the representation numbers

For an even unimodular lattice `L` of rank `2k` and the Siegel modular form `Θ_L` of degree `n`:

  `a(M) = r_L(M) = #{x ∈ Lⁿ : (⟪x_i, x_j⟫) = M}`   (`coeff_thetaModularForm`).

This joins the general Fourier expansion (`FourierExpansion.lean`) to the expansion of the theta
series computed directly (`ThetaFourier.lean`), through uniqueness of the coefficients. Since
`r_L(0) = 1`, a theta series is not a cusp form (`not_isCusp_thetaModularForm`).

Batch S4, follow-up (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public noncomputable section

open Matrix Complex Module
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

/-- Summing over the fibres of a map with finite fibres: if `∑_a φ(g a) = s` then
`∑_b #g⁻¹(b) · φ(b) = s`. -/
theorem hasSum_fiber {α β A : Type*} [AddCommMonoid A] [TopologicalSpace A] [T3Space A]
    [ContinuousAdd A] (g : α → β) (hfin : ∀ b, Finite {a // g a = b}) (φ : β → A) {s : A}
    (h : HasSum (fun a => φ (g a)) s) : HasSum (fun b => Nat.card {a // g a = b} • φ b) s := by
  let e := Equiv.sigmaFiberEquiv g
  have h' : HasSum (fun c : Σ b, {a // g a = b} => φ (g (e c))) s := (e.hasSum_iff).mpr h
  refine h'.sigma fun b => ?_
  have : (fun c : {a // g a = b} => φ (g (e ⟨b, c⟩))) = fun _ => φ b := by
    funext c
    exact congrArg φ c.2
  rw [this]
  have := hfin b
  have := Fintype.ofFinite {a // g a = b}
  convert hasSum_fintype (fun _ : {a // g a = b} => φ b) using 1
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- The term of the theta series at a tuple with integral Gram matrix `M`. -/
theorem thetaTerm_eq_of_gramL {x : n → L} {M : Matrix n n ℤ}
    (hx : gramL x = M.map (Int.cast : ℤ → ℝ)) (P : Matrix n n ℂ) :
    thetaTerm x P = cexp (π * I * fpair M P) := by
  have hs : M.IsSymm := by
    have h := gramL_transpose x
    rw [hx, ← Matrix.transpose_map] at h
    exact Matrix.map_injective Int.cast_injective h
  rw [thetaTerm, hx, cx_map_intCast, fpair_eq_trace, ← ci_transpose, hs.eq]
  rfl

/-- The representation number vanishes at a matrix that is not symmetric. -/
theorem repNumber_eq_zero_of_not_isSymm {M : Matrix n n ℤ} (hM : ¬ M.IsSymm) :
    repNumber L (M.map (Int.cast : ℤ → ℝ)) = 0 := by
  rw [repNumber]
  have : IsEmpty {x : n → L // gramL x = M.map (Int.cast : ℤ → ℝ)} := by
    refine ⟨fun x => hM ?_⟩
    have h := gramL_transpose x.1
    rw [x.2, ← Matrix.transpose_map] at h
    exact Matrix.map_injective Int.cast_injective h
  exact Nat.card_of_isEmpty

/-- The theta series of an even lattice as a sum over integral Gram matrices, for a general
summand `φ`. -/
theorem hasSum_repNumber {A : Type*} [AddCommMonoid A] [TopologicalSpace A] [T3Space A]
    [ContinuousAdd A] (hL : ZLattice.IsEven L) (φ : Matrix n n ℤ → A) (ψ : (n → L) → A)
    (hψ : ∀ (x : n → L) (M : Matrix n n ℤ), gramL x = M.map (Int.cast : ℤ → ℝ) → ψ x = φ M)
    {s : A} (h : HasSum ψ s) :
    HasSum (fun M : Matrix n n ℤ => repNumber L (M.map (Int.cast : ℤ → ℝ)) • φ M) s := by
  choose g _ _ hg using exists_int_gramL (n := n) hL
  have hiff : ∀ (x : n → L) (M : Matrix n n ℤ),
      g x = M ↔ gramL x = M.map (Int.cast : ℤ → ℝ) := by
    intro x M
    rw [hg x]
    exact (Matrix.map_injective Int.cast_injective).eq_iff.symm
  have hfin : ∀ M : Matrix n n ℤ, Finite {x : n → L // g x = M} := fun M =>
    have := finite_gramL_fiber L (M.map (Int.cast : ℤ → ℝ))
    Finite.of_equiv _ (Equiv.subtypeEquivRight fun x => hiff x M).symm
  have h1 : HasSum (fun x : n → L => φ (g x)) s := by
    convert h using 1
    funext x
    exact (hψ x (g x) (hg x)).symm
  have h2 := hasSum_fiber g hfin φ h1
  convert h2 using 1
  funext M
  rw [repNumber]
  exact congrArg (· • φ M) (Nat.card_congr (Equiv.subtypeEquivRight fun x => hiff x M)).symm

/-- **The Fourier coefficients of the theta series of an even unimodular lattice are its
representation numbers.** -/
theorem coeff_thetaModularForm (hL : ZLattice.IsEven L) (hU : ZLattice.IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) (M : Matrix n n ℤ) :
    (thetaModularForm (n := n) hL hU hk).coeff M =
      (repNumber L (M.map (Int.cast : ℤ → ℝ)) : ℂ) := by
  have hP : ∀ {P : Matrix n n ℂ}, IsSiegel P →
      HasSum (fun M : Matrix n n ℤ =>
        (repNumber L (M.map (Int.cast : ℤ → ℝ)) : ℂ) * cexp (π * I * fpair M P))
        (siegelTheta L P) := by
    intro P hP
    have h := hasSum_repNumber hL (fun M : Matrix n n ℤ => cexp (π * I * fpair M P))
      (fun x : n → L => thetaTerm x P) (fun x M hx => thetaTerm_eq_of_gramL hx P)
      (summable_thetaTerm L hP.2).hasSum
    rw [siegelTheta]
    simpa only [nsmul_eq_mul] using h
  refine (thetaModularForm (n := n) hL hU hk).coeff_eq_of_hasSum
    (b := fun M => (repNumber L (M.map (Int.cast : ℤ → ℝ)) : ℂ)) ?_ isSiegel_basePoint ?_ ?_ M
  · intro M hM
    rw [repNumber_eq_zero_of_not_isSymm hM, Nat.cast_zero]
  · have h := hasSum_repNumber hL
      (fun M : Matrix n n ℤ => ‖cexp (π * I * fpair M (I • (1 : Matrix n n ℂ)))‖)
      (fun x : n → L => ‖thetaTerm x (I • (1 : Matrix n n ℂ))‖)
      (fun x M hx => by rw [thetaTerm_eq_of_gramL hx])
      (summable_norm_thetaTerm L (isSiegel_basePoint (n := n)).2).hasSum
    refine h.summable.congr fun M => ?_
    rw [norm_mul, Complex.norm_natCast, nsmul_eq_mul]
  · intro x
    rw [slice_eq _ isSiegel_basePoint]
    exact hP (isSiegel_add_cx isSiegel_basePoint (symOf_isSymm x))

/-- A theta series is not a cusp form: its constant coefficient is `1`. -/
theorem not_isCusp_thetaModularForm [Nonempty n] (hL : ZLattice.IsEven L)
    (hU : ZLattice.IsUnimodular L) (hk : finrank ℝ E = 2 * k) :
    ¬ (thetaModularForm (n := n) hL hU hk).IsCusp := by
  intro h
  have h0 := h.coeff_zero_eq
  rw [coeff_thetaModularForm, Matrix.map_zero _ Int.cast_zero, repNumber_zero] at h0
  simp at h0

end TauTrack.Siegel
