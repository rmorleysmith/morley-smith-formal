module

public import TauTrack.Siegel.SiegelPhiNForm
public import TauTrack.Siegel.GradedRing
public import TauTrack.Siegel.FourierUnique
import Mathlib.Tactic

/-!
# Siegel's `Φ` operator in every degree: a ring homomorphism, its coefficients, its kernel

For `F` of degree `n + 1` (`SiegelModularForm.phi`, `SiegelPhiNForm.lean`):

* `phi_add`, `phi_smul`, `phi_zero`, `phiₗ`: `Φ` is linear; `phi_mul`: **`Φ(FG) = Φ(F)Φ(G)`**; `phi_const`:
  `Φ(c) = c`. Each is a statement about limits: `Φ` is `lim_{t→∞} F(diag(Z, it))`, and limits of sums and products
  are sums and products of limits.
* `coeff_phi`: **the Fourier coefficients of `ΦF` are `a_{ΦF}(M) = a_F(diag(M, 0))`** (uniqueness of the expansion,
  `coeff_eq_of_hasSum`).
* `phi_eq_zero_of_isCusp`: **a cusp form is killed by `Φ`**: `diag(M, 0)` is never positive definite.
* `coeff_eq_zero_of_phi_eq_zero`: if `ΦF = 0`, every coefficient `a_F(M)` with zero corner vanishes.
* `isCusp_of_phi_eq_zero`: **if `ΦF = 0` then `F` is a cusp form**, given that every singular positive
  semidefinite integral `M` is `GL(n + 1, ℤ)`-equivalent to a matrix with zero corner (`CornerCompletion`, a
  statement about primitive vectors, proved in degree two by Bézout in `SiegelPhiCusp.lean`). With it:
  `ker Φ = cusp forms` (`phi_eq_zero_iff_isCusp`).

S46 stage 1(c) (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Matrix Complex Filter Topology
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k l : ℤ}

namespace SiegelModularForm

/-! ## Linearity and products, through the limit formula -/

theorem phi_eq_of_tendsto (F : SiegelModularForm (n ⊕ Fin 1) k) (Z : SiegelUpperHalfSpace n) {c : ℂ}
    (h : Tendsto (fun t : ℝ => F (pinch Z t)) atTop (𝓝 c)) : F.phi Z = c :=
  tendsto_nhds_unique (F.tendsto_phi Z) h

theorem phi_add (F G : SiegelModularForm (n ⊕ Fin 1) k) : (F + G).phi = F.phi + G.phi := by
  ext Z
  rw [coe_add, Pi.add_apply]
  refine phi_eq_of_tendsto _ Z ?_
  simpa using (F.tendsto_phi Z).add (G.tendsto_phi Z)

theorem phi_smul (c : ℂ) (F : SiegelModularForm (n ⊕ Fin 1) k) : (c • F).phi = c • F.phi := by
  ext Z
  rw [coe_smul, Pi.smul_apply, smul_eq_mul]
  refine phi_eq_of_tendsto _ Z ?_
  simpa using (F.tendsto_phi Z).const_mul c

theorem phi_zero : (0 : SiegelModularForm (n ⊕ Fin 1) k).phi = 0 := by
  ext Z
  rw [coe_zero, Pi.zero_apply]
  exact phi_eq_of_tendsto _ Z (by simp)

/-- **`Φ` as a linear map** `M_k^{(n+1)} → M_k^{(n)}`. -/
noncomputable def phiₗ (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) :
    SiegelModularForm (n ⊕ Fin 1) k →ₗ[ℂ] SiegelModularForm n k where
  toFun F := F.phi
  map_add' := phi_add
  map_smul' := phi_smul

/-- **`Φ` is multiplicative**: `Φ(FG) = Φ(F)Φ(G)`. -/
theorem phi_mul (F : SiegelModularForm (n ⊕ Fin 1) k) (G : SiegelModularForm (n ⊕ Fin 1) l) :
    (F.mul G).phi = F.phi.mul G.phi := by
  ext Z
  rw [coe_mul, Pi.mul_apply]
  refine phi_eq_of_tendsto _ Z ?_
  simpa using (F.tendsto_phi Z).mul (G.tendsto_phi Z)

/-- **`Φ(c) = c`.** -/
theorem phi_const (c : ℂ) : (const (n ⊕ Fin 1) c).phi = const n c := by
  ext Z
  rw [coe_const]
  exact phi_eq_of_tendsto _ Z (by simp)

/-! ## The Fourier coefficients of `ΦF` -/

/-- The term of `ΦF` at `W` is the term of `F` of index `diag(M, 0)` at the pinch. -/
theorem term_padZero_pinch (F : SiegelModularForm (n ⊕ Fin 1) k) (W : SiegelUpperHalfSpace n) (M : Matrix n n ℤ) :
    F.coeff (padZero M) * cexp (π * I * fpair M W.1) =
      F.coeff (padZero M) * cexp (π * I * fpair (padZero M) (pinch W 1).1) := by
  rw [term_pinch]
  simp [corner, padZero]

theorem summable_norm_phiTerm (F : SiegelModularForm (n ⊕ Fin 1) k) (W : SiegelUpperHalfSpace n) :
    Summable fun M : Matrix n n ℤ => ‖F.coeff (padZero M) * cexp (π * I * fpair M W.1)‖ := by
  have h := (F.summable_norm_fourier (pinch W 1).2).comp_injective padZero_injective
  refine h.congr fun M => ?_
  simp only [Function.comp_apply]
  rw [term_padZero_pinch]

/-- **The Fourier coefficients of `ΦF`**: `a_{ΦF}(M) = a_F(diag(M, 0))`. -/
theorem coeff_phi (F : SiegelModularForm (n ⊕ Fin 1) k) (M : Matrix n n ℤ) :
    F.phi.coeff M = F.coeff (padZero M) := by
  have hZ := isSiegel_I_smul_cx (n := n) PosDef.one
  refine F.phi.coeff_eq_of_hasSum (b := fun M => F.coeff (padZero M)) (fun M hM => ?_) hZ
    (summable_norm_phiTerm F ⟨_, hZ⟩) (fun x => ?_) M
  · refine F.coeff_eq_zero_of_not_isSymm fun h => hM ?_
    exact isSymm_of_padZero h
  · rw [slice_eq _ hZ x]
    have hW := isSiegel_add_cx hZ (symOf_isSymm x)
    exact (summable_norm_phiTerm F ⟨_, hW⟩).of_norm.hasSum

/-! ## The kernel -/

theorem not_posDef_padZero (M : Matrix n n ℤ) : ¬ ((padZero M).map (Int.cast : ℤ → ℝ)).PosDef := by
  intro h
  have hv : (Pi.single (Sum.inr 0) 1 : n ⊕ Fin 1 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 (Sum.inr 0)
    simp at this
  have := h.dotProduct_mulVec_pos hv
  simp [padZero, dotProduct, mulVec, Pi.single_apply] at this

/-- **A cusp form is killed by `Φ`.** -/
theorem phi_eq_zero_of_isCusp {F : SiegelModularForm (n ⊕ Fin 1) k} (hF : F.IsCusp) : F.phi = 0 := by
  ext Z
  rw [phi_apply, coe_zero, Pi.zero_apply]
  refine (tsum_congr fun M => ?_).trans tsum_zero
  rw [hF _ (not_posDef_padZero M), zero_mul]

/-- If `ΦF = 0`, the coefficients `a_F(diag(M, 0))` vanish. -/
theorem coeff_padZero_eq_zero {F : SiegelModularForm (n ⊕ Fin 1) k} (h : F.phi = 0) (M : Matrix n n ℤ) :
    F.coeff (padZero M) = 0 := by
  rw [← coeff_phi, h, coeff_zero]

/-- If `ΦF = 0`, every coefficient with zero corner vanishes. -/
theorem coeff_eq_zero_of_phi_eq_zero {F : SiegelModularForm (n ⊕ Fin 1) k} (h : F.phi = 0)
    {M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ} (hc : corner M = 0) : F.coeff M = 0 := by
  by_contra h0
  have := F.eq_padZero_of_coeff_ne_zero h0 hc
  rw [this] at h0
  exact h0 (coeff_padZero_eq_zero h _)

end SiegelModularForm

/-- **The corner completion property in degree `n + 1`**: every positive semidefinite, non-definite integral
matrix `M` is carried by some `V ∈ GL(n + 1, ℤ)` to `VᵀMV` with zero corner. (Equivalently: a primitive integral
vector in the kernel of `M` is the last column of a unimodular matrix.) -/
def CornerCompletion (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ M : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ, (M.map (Int.cast : ℤ → ℝ)).PosSemidef →
    ¬ (M.map (Int.cast : ℤ → ℝ)).PosDef →
      ∃ U V : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℤ, V * U = 1 ∧ corner (Vᵀ * M * V) = 0

namespace SiegelModularForm

/-- **If `ΦF = 0`, then `F` is a cusp form**, given the corner completion property. -/
theorem isCusp_of_phi_eq_zero (hcc : CornerCompletion n) {F : SiegelModularForm (n ⊕ Fin 1) k}
    (h : F.phi = 0) : F.IsCusp := by
  intro M hM
  by_contra h0
  have hP := F.posSemidef_of_coeff_ne_zero h0
  obtain ⟨U, V, hVU, hc⟩ := hcc M hP hM
  have h1 := coeff_eq_zero_of_phi_eq_zero h hc
  rw [F.coeff_conj U V hVU M] at h1
  have hdet : (V.det : ℂ) ≠ 0 := by
    have h2 : V.det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h3 | h3 <;> rw [h3] <;> norm_num
  exact h0 ((mul_eq_zero.1 h1).resolve_left (zpow_ne_zero _ hdet))

/-- **`ker Φ = cusp forms`**, given the corner completion property. -/
theorem phi_eq_zero_iff_isCusp (hcc : CornerCompletion n) (F : SiegelModularForm (n ⊕ Fin 1) k) :
    F.phi = 0 ↔ F.IsCusp :=
  ⟨isCusp_of_phi_eq_zero hcc, phi_eq_zero_of_isCusp⟩

end SiegelModularForm

end TauTrack.Siegel
