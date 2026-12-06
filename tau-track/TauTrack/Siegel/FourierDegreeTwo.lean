module

public import TauTrack.Siegel.FourierUnique
import Mathlib.Tactic

/-!
# The Fourier expansion in degree two, indexed by triples `(n, r, m)`

For a Siegel modular form `F` of degree two write `Z = (τ z; z τ')`. Then

  `F(Z) = ∑_{(n, r, m) ∈ ℤ³} A(n, r, m) e^{2πi(nτ + rz + mτ')}`,

where `A(n, r, m) = F.coeff₂ (n, r, m)` is the coefficient of the matrix `(2n r; r 2m)` in the
expansion of `FourierExpansion.lean` (`hasSum_coeff₂`). Only symmetric matrices with even diagonal
have a non-zero coefficient, and those are exactly the matrices `(2n r; r 2m)`.

`coeff₂_eq_of_hasSum`: if `G(Z) = ∑ b(n, r, m) e^{2πi(nτ + rz + mτ')}` at every point, then
`b` is the coefficient function of `G` (from `FourierUnique.lean`).

Batch S18(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

variable {k : ℤ}

/-- The matrix `(2n r; r 2m)` of the triple `(n, r, m)`. -/
def triMatrix (t : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2 * t.1, t.2.1; t.2.1, 2 * t.2.2]

theorem triMatrix_injective : Function.Injective triMatrix := by
  rintro ⟨n, r, m⟩ ⟨n', r', m'⟩ h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [triMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one] at h00 h01 h11
  have e1 : n = n' := by omega
  have e3 : m = m' := by omega
  rw [e1, h01, e3]

theorem triMatrix_isSymm (t : ℤ × ℤ × ℤ) : (triMatrix t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triMatrix]

theorem mem_range_triMatrix {M : Matrix (Fin 2) (Fin 2) ℤ} (hs : M.IsSymm) (h0 : Even (M 0 0))
    (h1 : Even (M 1 1)) : M ∈ Set.range triMatrix := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨c, hc⟩ := h1
  refine ⟨(a, M 0 1, c), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triMatrix, ha, hc, two_mul]
  exact hs.apply 1 0

/-- `e^{2πi(nτ + rz + mτ')}` for `Z = (τ z; z τ')`. -/
noncomputable def qexp (t : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  cexp (2 * π * I * (t.1 * Z 0 0 + t.2.1 * Z 0 1 + t.2.2 * Z 1 1))

theorem cexp_fpair_triMatrix (t : ℤ × ℤ × ℤ) {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm) :
    cexp (π * I * fpair (triMatrix t) Z) = qexp t Z := by
  have h10 : Z 1 0 = Z 0 1 := hZ.apply 0 1
  rw [qexp]
  congr 1
  simp [fpair, Fin.sum_univ_two, triMatrix, h10]
  ring

/-- `A(n, r, m)`: the Fourier coefficient of a Siegel modular form of degree two at the matrix
`(2n r; r 2m)`. -/
noncomputable def SiegelModularForm.coeff₂ (F : SiegelModularForm (Fin 2) k) (t : ℤ × ℤ × ℤ) : ℂ :=
  F.coeff (triMatrix t)

/-- **The Fourier expansion in degree two**: `F(Z) = ∑ A(n, r, m) e^{2πi(nτ + rz + mτ')}`. -/
theorem SiegelModularForm.hasSum_coeff₂ (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun t => F.coeff₂ t * qexp t Z.1) (F Z) := by
  have h := F.hasSum_fourier Z
  have hf : ∀ M ∉ Set.range triMatrix, F.coeff M * cexp (π * I * fpair M Z.1) = 0 := by
    intro M hM
    by_contra h0
    have hc : F.coeff M ≠ 0 := left_ne_zero_of_mul h0
    exact hM (mem_range_triMatrix (F.isSymm_of_coeff_ne_zero hc) (F.even_of_coeff_ne_zero hc 0)
      (F.even_of_coeff_ne_zero hc 1))
  have h2 := (triMatrix_injective.hasSum_iff hf).mpr h
  convert h2 using 1
  funext t
  simp only [Function.comp_apply, SiegelModularForm.coeff₂]
  rw [cexp_fpair_triMatrix t Z.2.1]

/-- **Uniqueness of the coefficients `A(n, r, m)`.** -/
theorem SiegelModularForm.coeff₂_eq_of_hasSum (G : SiegelModularForm (Fin 2) k)
    {b : ℤ × ℤ × ℤ → ℂ}
    (h : ∀ Z : SiegelUpperHalfSpace (Fin 2), HasSum (fun t => b t * qexp t Z.1) (G Z))
    (t : ℤ × ℤ × ℤ) : G.coeff₂ t = b t := by
  classical
  let b' : Matrix (Fin 2) (Fin 2) ℤ → ℂ := Function.extend triMatrix b 0
  have hb't : ∀ t, b' (triMatrix t) = b t := fun t => triMatrix_injective.extend_apply b 0 t
  have hb'0 : ∀ M, M ∉ Set.range triMatrix → b' M = 0 := fun M hM => by
    change Function.extend triMatrix b 0 M = 0
    rw [Function.extend_apply' _ _ _ (by simpa using hM)]
    rfl
  have hb : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ M.IsSymm → b' M = 0 := fun M hM =>
    hb'0 M (by rintro ⟨t, rfl⟩; exact hM (triMatrix_isSymm t))
  have hP : ∀ Z : SiegelUpperHalfSpace (Fin 2),
      HasSum (fun M => b' M * cexp (π * I * fpair M Z.1)) (G Z) := by
    intro Z
    refine (triMatrix_injective.hasSum_iff (fun M hM => by rw [hb'0 M hM, zero_mul])).mp ?_
    convert h Z using 1
    funext t
    simp only [Function.comp_apply]
    rw [hb't, cexp_fpair_triMatrix t Z.2.1]
  have huniq := G.coeff_eq_of_hasSum hb isSiegel_basePoint
    (summable_norm_iff.mpr (hP ⟨_, isSiegel_basePoint⟩).summable)
    (fun x => by
      rw [slice_eq G isSiegel_basePoint]
      exact hP ⟨_, isSiegel_add_cx isSiegel_basePoint (symOf_isSymm x)⟩) (triMatrix t)
  rw [SiegelModularForm.coeff₂, huniq, hb't]

end TauTrack.Siegel
