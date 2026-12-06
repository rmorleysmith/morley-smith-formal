module

public import TauTrack.Siegel.FourierUnique
public import TauTrack.Siegel.GradedRing
import Mathlib.Tactic

/-!
# Siegel cusp forms

The Fourier coefficient `F ↦ a_F(M)` is linear in `F` (`SiegelModularForm.coeffₗ`); this is read
off from uniqueness of the Fourier expansion. A **cusp form** is a Siegel modular form whose
coefficients vanish at every `M` that is not positive definite (`SiegelModularForm.IsCusp`). The
cusp forms of weight `k` are a subspace (`cuspSubmodule`).

Batch S4, follow-up; S9(d), first half (Siegel track, `docs/ROADMAP.md`; outline in
`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

namespace SiegelModularForm

theorem coeff_add (F G : SiegelModularForm n k) (M : Matrix n n ℤ) :
    (F + G).coeff M = F.coeff M + G.coeff M := by
  refine (F + G).coeff_eq_of_hasSum (b := fun M => F.coeff M + G.coeff M) ?_ isSiegel_basePoint
    ?_ ?_ M
  · intro M hM
    rw [F.coeff_eq_zero_of_not_isSymm hM, G.coeff_eq_zero_of_not_isSymm hM, add_zero]
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun M => ?_)
      ((F.summable_norm_fourier isSiegel_basePoint).add
        (G.summable_norm_fourier isSiegel_basePoint))
    rw [add_mul]
    exact norm_add_le _ _
  · intro x
    have hP := isSiegel_add_cx (isSiegel_basePoint (n := n)) (symOf_isSymm x)
    rw [slice_eq _ isSiegel_basePoint]
    have h := (F.hasSum_fourier ⟨_, hP⟩).add (G.hasSum_fourier ⟨_, hP⟩)
    change HasSum _ (F ⟨_, hP⟩ + G ⟨_, hP⟩)
    simpa only [add_mul] using h

theorem coeff_smul (c : ℂ) (F : SiegelModularForm n k) (M : Matrix n n ℤ) :
    (c • F).coeff M = c * F.coeff M := by
  refine (c • F).coeff_eq_of_hasSum (b := fun M => c * F.coeff M) ?_ isSiegel_basePoint ?_ ?_ M
  · intro M hM
    rw [F.coeff_eq_zero_of_not_isSymm hM, mul_zero]
  · have h := (F.summable_norm_fourier (isSiegel_basePoint (n := n))).mul_left ‖c‖
    refine h.congr fun M => ?_
    change ‖c‖ * ‖F.coeff M * cexp (π * I * fpair M (I • (1 : Matrix n n ℂ)))‖ =
      ‖c * F.coeff M * cexp (π * I * fpair M (I • (1 : Matrix n n ℂ)))‖
    rw [mul_assoc c, norm_mul c]
  · intro x
    have hP := isSiegel_add_cx (isSiegel_basePoint (n := n)) (symOf_isSymm x)
    rw [slice_eq _ isSiegel_basePoint]
    have h := (F.hasSum_fourier ⟨_, hP⟩).mul_left c
    change HasSum _ (c * F ⟨_, hP⟩)
    simpa only [mul_assoc] using h

/-- The Fourier coefficient at `M` as a linear functional. -/
noncomputable def coeffₗ (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) (M : Matrix n n ℤ) :
    SiegelModularForm n k →ₗ[ℂ] ℂ where
  toFun F := F.coeff M
  map_add' F G := coeff_add F G M
  map_smul' c F := coeff_smul c F M

theorem coeff_zero (M : Matrix n n ℤ) : (0 : SiegelModularForm n k).coeff M = 0 :=
  (coeffₗ n k M).map_zero

/-- **A Siegel cusp form**: the Fourier coefficients vanish at every matrix that is not positive
definite. -/
def IsCusp (F : SiegelModularForm n k) : Prop :=
  ∀ M : Matrix n n ℤ, ¬ (M.map (Int.cast : ℤ → ℝ)).PosDef → F.coeff M = 0

end SiegelModularForm

/-- **The space of Siegel cusp forms of degree `n` and weight `k`.** -/
def cuspSubmodule (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) :
    Submodule ℂ (SiegelModularForm n k) where
  carrier := {F | F.IsCusp}
  zero_mem' := fun M _ => SiegelModularForm.coeff_zero M
  add_mem' := by
    intro F G hF hG M hM
    rw [SiegelModularForm.coeff_add, hF M hM, hG M hM, add_zero]
  smul_mem' := by
    intro c F hF M hM
    rw [SiegelModularForm.coeff_smul, hF M hM, mul_zero]

theorem mem_cuspSubmodule {F : SiegelModularForm n k} : F ∈ cuspSubmodule n k ↔ F.IsCusp :=
  Iff.rfl

/-- The constant coefficient of a cusp form vanishes (in positive degree). -/
theorem SiegelModularForm.IsCusp.coeff_zero_eq [Nonempty n] {F : SiegelModularForm n k}
    (hF : F.IsCusp) : F.coeff 0 = 0 := by
  refine hF 0 fun h => ?_
  obtain ⟨i⟩ := ‹Nonempty n›
  have := h.diag_pos (i := i)
  simp at this

end TauTrack.Siegel
