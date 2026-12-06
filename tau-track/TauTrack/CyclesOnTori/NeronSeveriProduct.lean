module

public import TauTrack.HodgeStructures.SiegelHOneZero
import Mathlib.Tactic

/-!
# The abelian surfaces `E_i × E_{Ni}`: Néron–Severi lattice and transcendental lattice

For `N ≥ 1` the Siegel point `Z_N = diag(i, Ni)` (`siegelPointN`) gives the abelian surface
`A_N = E_i × E_{Ni}`. We compute `Λ²` of TauCeti's weight-one Hodge structure `siegelHodgeStructure Z_N`
on `ℤ⁴ = ℤ^{Fin 2 ⊕ Fin 2}` (S42 9(b) did this at `Z = i·1₂`):

* `omegaN_mem_F_one`: **`ω₁ = e₁ − ie₃` and `ω₂ = N e₂ − ie₄` span `H^{1,0}(siegelHodgeStructure Z_N)`**, and
  `plucker_omegaN`: **`ω₁ ∧ ω₂ = Ω_N = N e₁₂ − i e₁₄ + Ni e₂₃ − e₃₄`** (`omegaN`; `omegaN_one`: S42's `Ω₀`).
  `hodgeN` is the weight-two Hodge structure on `Λ²ℤ⁴` with `(2,0)`-line `ℂΩ_N` (S42's `k3HodgeStructure`).
* `mem_hodgeClasses_N`: **the Hodge classes (the Néron–Severi lattice of `A_N`) are the `x` with
  `x₁₂ = N x₃₄` and `x₂₃ = N x₁₄`**; `finrank_hodgeClasses_N`: rank 4.
* `wedgeZ`: the integral wedge pairing on `Λ²ℤ⁴`. `tN₁ = e₃₄ − N e₁₂`, `tN₂ = e₁₄ − N e₂₃`.
  `perp_hodgeClasses_iff`: **the transcendental lattice `T(A_N)` (the orthogonal complement of the
  Hodge classes) is `ℤ tN₁ ⊕ ℤ tN₂`**; `wedgeZ_tN`: its Gram matrix under the wedge pairing is
  `diag(−2N, −2N)`. The intersection form of the complex surface is `−wedgeZ` (the complex orientation
  `e₁, e₃, e₂, e₄` is odd against `e₁, e₂, e₃, e₄`; script `shioda_inose.py`), so `T(A_N) ≅ diag(2N, 2N)`.
  `omegaN_eq_T`: **`Ω_N = −(tN₁ + i tN₂)`**: the period of `T(A_N)` is `[1 : i]`, the CM point.
* `N = 4`: `T(E_i × E_{4i}) ≅ diag(8, 8)`, the transcendental lattice of the Fermat quartic (S42 stage 7):
  the Shioda–Inose partner (Schütt, Ex. 7). `N = 2`: `T(E_i × E_{2i}) ≅ diag(4, 4)`, which the Kummer
  construction doubles to `diag(8, 8)`: `X = Km(E_i × E_{2i})`. `N = 1`: `E_i × E_i`, `diag(2, 2)`.

Batch S43 (`docs/batches/S43-progress.md`).
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures TauTrack.Siegel TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum Matrix

/-! ## The Siegel point `diag(i, Ni)` and its `H^{1,0}` -/

/-- **The Siegel point `Z_N = diag(i, Ni)`**, the period matrix of `E_i × E_{Ni}`. -/
noncomputable def siegelPointN (N : ℕ) (hN : 0 < N) : SiegelUpperHalfSpace (Fin 2) :=
  ⟨Matrix.diagonal ![I, (N : ℂ) * I], ⟨Matrix.isSymm_diagonal _, by
    rw [Matrix.diagonal_map (by simp), Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hN]⟩⟩

theorem complexStructure_siegelPointN (N : ℕ) (hN : 0 < N) :
    complexStructure ((siegelPointN N hN).1.map Complex.re) ((siegelPointN N hN).1.map Complex.im) =
      fromBlocks 0 (-Matrix.diagonal ![1, (N : ℝ)]) (Matrix.diagonal ![1, (N : ℝ)⁻¹]) 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hre : (siegelPointN N hN).1.map Complex.re = 0 := by
    rw [siegelPointN, Matrix.diagonal_map (by simp)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have him : (siegelPointN N hN).1.map Complex.im = Matrix.diagonal ![1, (N : ℝ)] := by
    rw [siegelPointN, Matrix.diagonal_map (by simp)]
    congr 1
    funext i
    fin_cases i <;> simp
  have hinv : (Matrix.diagonal ![1, (N : ℝ)])⁻¹ = Matrix.diagonal ![1, (N : ℝ)⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hN']
  rw [hre, him, complexStructure, hinv]
  simp

/-- `ω₁ = e₁ − i e₃` (S42's `omega1`) and `ω₂ = N e₂ − i e₄`. -/
noncomputable def omegaN₂ (N : ℕ) : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, (N : ℂ)] ![0, -I]

/-- **`ω₁, ω₂ ∈ H^{1,0}(siegelHodgeStructure (diag(i, Ni)))`.** -/
theorem omegaN_mem_F_one (N : ℕ) (hN : 0 < N) :
    omega1 ∈ (siegelHodgeStructure (siegelPointN N hN)).F 1 ∧
      omegaN₂ N ∈ (siegelHodgeStructure (siegelPointN N hN)).F 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mem_F_one_siegel_iff, mem_F_one_siegel_iff, complexStructure_siegelPointN]
  constructor <;> funext i <;> rcases i with j | j <;> fin_cases j <;>
    simp [omega1, omegaN₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
      Fin.sum_univ_two, Matrix.diagonal, hN', mul_comm]

/-- `Ω_N = N e₁₂ − i e₁₄ + Ni e₂₃ − e₃₄` (coordinates `12, 13, 14 | 34, 24, 23`). -/
noncomputable def omegaN (N : ℕ) : ComplexSpace (Fin 3) :=
  Sum.elim ![(N : ℂ), 0, -I] ![-1, 0, (N : ℂ) * I]

/-- **`Ω_N = ω₁ ∧ ω₂`**: the `(2,0)`-line of `Λ²` of `siegelHodgeStructure (diag(i, Ni))`. -/
theorem plucker_omegaN (N : ℕ) : plucker omega1 (omegaN₂ N) = omegaN N := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [plucker, omega1, omegaN₂, omegaN, mul_comm]

/-- At `N = 1`, S42's `Ω₀`. -/
theorem omegaN_one : omegaN 1 = omegaI := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [omegaN, omegaI]

theorem wedge_omegaN_self (N : ℕ) : wedgeWith (omegaN N) (omegaN N) = 0 := by
  simp [wedgeWith_apply, dualVec, omegaN, pluckerSign, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring_nf
  rw [I_sq]
  ring

theorem wedge_omegaN_star (N : ℕ) : wedgeWith (omegaN N) (star (omegaN N)) = -4 * (N : ℂ) := by
  simp [wedgeWith_apply, dualVec, omegaN, pluckerSign, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring_nf
  rw [I_sq]
  ring

/-- **The weight-two Hodge structure on `H²(E_i × E_{Ni}) = Λ²ℤ⁴`.** -/
noncomputable def hodgeN (N : ℕ) (hN : 0 < N) :
    HodgeStructure (isBaseChange_latticeToComplex (Fin 3)) 2 :=
  k3HodgeStructure (omegaN N) (wedge_omegaN_self N) (by
    rw [wedge_omegaN_star]
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simpa using this)

/-! ## The Néron–Severi lattice -/

/-- **The Hodge classes of `E_i × E_{Ni}`: `x₁₂ = N x₃₄` and `x₂₃ = N x₁₄`.** -/
theorem mem_hodgeClasses_N (N : ℕ) (hN : 0 < N) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ hodgeClasses (hodgeN N hN) 1 ↔ x (inl 0) = N * x (inr 0) ∧ x (inr 2) = N * x (inl 2) := by
  unfold hodgeN
  rw [mem_hodgeClasses_k3]
  simp only [wedgeWith_apply, dualVec, omegaN, pluckerSign, Fintype.sum_sum_type,
    Fin.sum_univ_three, latticeToComplex_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    constructor
    · have h' : (x (inl 0) : ℝ) = N * x (inr 0) := by linarith
      exact_mod_cast h'
    · have h' : (x (inr 2) : ℝ) = N * x (inl 2) := by linarith
      exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    have h1' : ((x (inl 0) : ℤ) : ℂ) = (N : ℂ) * (x (inr 0) : ℂ) := by exact_mod_cast h1
    have h2' : ((x (inr 2) : ℤ) : ℂ) = (N : ℂ) * (x (inl 2) : ℂ) := by exact_mod_cast h2
    rw [h1', h2']
    ring

/-- The Hodge classes of `E_i × E_{Ni}` as `ℤ⁴`: `(x₃₄, x₁₃, x₂₄, x₁₄)`. -/
noncomputable def hodgeClassesNEquiv (N : ℕ) (hN : 0 < N) :
    hodgeClasses (hodgeN N hN) 1 ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun x := ![x.1 (inr 0), x.1 (inl 1), x.1 (inr 1), x.1 (inl 2)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨Sum.elim ![N * v 0, v 1, v 3] ![v 0, v 2, N * v 3],
    (mem_hodgeClasses_N N hN _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := (mem_hodgeClasses_N N hN x.1).mp x.2
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h1, h2]
  right_inv v := by ext i; fin_cases i <;> rfl

/-- **The Néron–Severi lattice of `E_i × E_{Ni}` has rank 4.** -/
theorem finrank_hodgeClasses_N (N : ℕ) (hN : 0 < N) :
    Module.finrank ℤ (hodgeClasses (hodgeN N hN) 1) = 4 := by
  rw [(hodgeClassesNEquiv N hN).finrank_eq, Module.finrank_fin_fun]

/-! ## The transcendental lattice -/

/-- The integral wedge pairing on `Λ²ℤ⁴`: the coefficient of `e₁ ∧ e₂ ∧ e₃ ∧ e₄` in `x ∧ y`. -/
def wedgeZ (x y : StandardWeightOne.Lattice (Fin 3)) : ℤ :=
  ∑ j : Fin 3, (![1, -1, 1] : Fin 3 → ℤ) j * (x (inl j) * y (inr j) + x (inr j) * y (inl j))

/-- `tN₁ = e₃₄ − N e₁₂`. -/
def tN₁ (N : ℕ) : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![-(N : ℤ), 0, 0] ![1, 0, 0]
/-- `tN₂ = e₁₄ − N e₂₃`. -/
def tN₂ (N : ℕ) : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![0, 0, 1] ![0, 0, -(N : ℤ)]

/-- **The Gram matrix of `T(E_i × E_{Ni})` under the wedge pairing is `diag(−2N, −2N)`.** -/
theorem wedgeZ_tN (N : ℕ) :
    wedgeZ (tN₁ N) (tN₁ N) = -2 * N ∧ wedgeZ (tN₂ N) (tN₂ N) = -2 * N ∧
      wedgeZ (tN₁ N) (tN₂ N) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [wedgeZ, tN₁, tN₂, Fin.sum_univ_three] <;> ring

/-- **The transcendental lattice of `E_i × E_{Ni}`**: `y` is orthogonal to every Hodge class iff
`y = y₃₄ tN₁ + y₁₄ tN₂`. -/
theorem perp_hodgeClasses_iff (N : ℕ) (hN : 0 < N) (y : StandardWeightOne.Lattice (Fin 3)) :
    (∀ x ∈ hodgeClasses (hodgeN N hN) 1, wedgeZ x y = 0) ↔
      y = y (inr 0) • tN₁ N + y (inl 2) • tN₂ N := by
  constructor
  · intro h
    have mem (v : StandardWeightOne.Lattice (Fin 3)) (h1 : v (inl 0) = N * v (inr 0))
        (h2 : v (inr 2) = N * v (inl 2)) : v ∈ hodgeClasses (hodgeN N hN) 1 :=
      (mem_hodgeClasses_N N hN v).mpr ⟨h1, h2⟩
    -- test against `e₁₃`, `e₂₄`, `N e₁₂ + e₃₄`, `e₁₄ + N e₂₃`
    have a := h (Sum.elim ![0, 1, 0] ![0, 0, 0]) (mem _ (by simp) (by simp))
    have b := h (Sum.elim ![0, 0, 0] ![0, 1, 0]) (mem _ (by simp) (by simp))
    have c := h (Sum.elim ![(N : ℤ), 0, 0] ![1, 0, 0]) (mem _ (by simp) (by simp))
    have d := h (Sum.elim ![0, 0, 1] ![0, 0, (N : ℤ)]) (mem _ (by simp) (by simp))
    simp [wedgeZ, Fin.sum_univ_three] at a b c d
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [tN₁, tN₂] <;> linarith
  · intro hy x hx
    obtain ⟨h1, h2⟩ := (mem_hodgeClasses_N N hN x).mp hx
    rw [hy]
    simp [wedgeZ, tN₁, tN₂, Fin.sum_univ_three, h1, h2]
    ring

/-- **`Ω_N = −(tN₁ + i tN₂)`**: the `(2,0)`-line lies in `T ⊗ ℂ`, at the CM point `[1 : i]`. -/
theorem omegaN_eq_T (N : ℕ) (k : Fin 3 ⊕ Fin 3) :
    omegaN N k = -(((tN₁ N k : ℤ) : ℂ) + I * ((tN₂ N k : ℤ) : ℂ)) := by
  rcases k with j | j <;> fin_cases j <;> simp [omegaN, tN₁, tN₂, mul_comm]

/-- **`N = 4`: `T(E_i × E_{4i})` has Gram `diag(−8, −8)` under `wedgeZ`, i.e. `diag(8, 8)` for the
intersection form: the transcendental lattice of the Fermat quartic** (Shioda–Inose). -/
theorem wedgeZ_tN_four :
    wedgeZ (tN₁ 4) (tN₁ 4) = -8 ∧ wedgeZ (tN₂ 4) (tN₂ 4) = -8 ∧ wedgeZ (tN₁ 4) (tN₂ 4) = 0 := by
  have h := wedgeZ_tN 4
  norm_num at h
  exact h

/-- **`N = 2`: `T(E_i × E_{2i})` is `diag(4, 4)` for the intersection form**; the Kummer construction
multiplies the form by 2, giving `diag(8, 8)` again: `X = Km(E_i × E_{2i})`. -/
theorem wedgeZ_tN_two :
    wedgeZ (tN₁ 2) (tN₁ 2) = -4 ∧ wedgeZ (tN₂ 2) (tN₂ 2) = -4 ∧ wedgeZ (tN₁ 2) (tN₂ 2) = 0 := by
  have h := wedgeZ_tN 2
  norm_num at h
  exact h

end TauTrack.CyclesOnTori
