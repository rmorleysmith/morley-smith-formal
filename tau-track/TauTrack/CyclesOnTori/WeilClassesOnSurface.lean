module

public import TauTrack.CyclesOnTori.Subtori
import Mathlib.Tactic

/-!
# Weil classes in dimension 2: the signature decides, and the four curves give them

Let `ℚ(i)` act on `H₁(E_i × E_i) = ℤ⁴` by `M = (i, −i)`: multiplication by `i` on the first factor and by `−i`
on the second (`Mz`: `e₁ ↦ e₃ ↦ −e₁`, `e₂ ↦ −e₄`, `e₄ ↦ e₂`). Its `i`-eigenspace `W₊` in `ℂ⁴` is spanned by
`ω₁ = e₁ − ie₃ ∈ H^{1,0}` and `ω̄₂ = e₂ + ie₄ ∈ H^{0,1}` (`Mc_omega1`, `Mc_omegaBar2`): **signature `(1, 1)`**.
The **Weil classes** are the real and imaginary parts of the `ℚ(i)`-determinant `ω₁ ∧ ω̄₂` of `W₊`:

* `plucker_weil`: `ω₁ ∧ ω̄₂ = weilRe + i·weilIm`, `weilRe = e₁₂ + e₃₄`, `weilIm = e₁₄ + e₂₃`.
* `weilRe_mem`, `weilIm_mem`: **both are Hodge classes** (type `(1,0) + (0,1) = (1,1)`).
* `weilRe_eq`, `weilIm_eq`: **the four curves give them**:
  `weilRe = [E × 0] + [0 × E] − [Γ_i]` and `weilIm = [Δ] − [E × 0] − [0 × E]`.
* Contrast, signature `(2, 0)` (`M = (i, i)`, whose `W₊` is `H^{1,0}`): the determinant is `Ω₀ = ω₁ ∧ ω₂`, of
  type `(2,0)`, and its real and imaginary parts `e₁₂ − e₃₄`, `e₂₃ − e₁₄` are **not** Hodge classes
  (`omegaI_re_not_mem`, `omegaI_im_not_mem`).

On an abelian fourfold the same construction (`ℚ(i)` of signature `(2, 2)`, the determinant `Λ⁴W₊`) gives the
Weil classes of S43 stage 6; there, for a general member of the family, they are not products of divisors
(script `weil_classes.py`).

The Weil classes are Weil's (1977, `[source, S]`; `docs/batches/S43-progress.md`, stage 6). That the Hodge classes of
`hodgeI` are `v₁₂ = v₃₄`, `v₁₄ = v₂₃` is `mem_hodgeClasses_omegaI` (S42 9(b)).

Batch S43, stage 6 (`docs/batches/S43-progress.md`).
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures

open TauTrack.HodgeStructures TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-- `M = (i, −i)` on `H₁(E_i × E_i) = ℤ⁴`: `e₁ ↦ e₃`, `e₃ ↦ −e₁`, `e₂ ↦ −e₄`, `e₄ ↦ e₂`. -/
def Mz (v : Fin 2 ⊕ Fin 2 → ℤ) : Fin 2 ⊕ Fin 2 → ℤ :=
  Sum.elim ![-v (inr 0), v (inr 1)] ![v (inl 0), -v (inl 1)]

theorem Mz_Mz (v : Fin 2 ⊕ Fin 2 → ℤ) : Mz (Mz v) = -v := by
  funext i; rcases i with j | j <;> fin_cases j <;> simp [Mz]

/-- `M` commutes with the complex structure `J` of `Z = i·1₂`: it is a symmetry of `E_i × E_i`. -/
theorem Mz_Jz (v : Fin 2 ⊕ Fin 2 → ℤ) : Mz (Jz v) = Jz (Mz v) := by
  funext i; rcases i with j | j <;> fin_cases j <;> simp [Mz, Jz]

/-- `M` on `ℂ⁴`. -/
def Mc (v : Fin 2 ⊕ Fin 2 → ℂ) : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim ![-v (inr 0), v (inr 1)] ![v (inl 0), -v (inl 1)]

/-- `ω̄₂ = e₂ + ie₄`, the conjugate of S42's `ω₂`. -/
noncomputable def omegaBar2 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![0, I]

theorem omegaBar2_eq_star : omegaBar2 = star omega2 := by
  funext i; rcases i with j | j <;> fin_cases j <;> simp [omegaBar2, omega2]

/-- **`ω₁` and `ω̄₂` are `i`-eigenvectors of `M`**: `W₊ = ℂω₁ ⊕ ℂω̄₂`, one vector in `H^{1,0}` and one in
`H^{0,1}`. -/
theorem Mc_omega1 : Mc omega1 = I • omega1 := by
  funext i; rcases i with j | j <;> fin_cases j <;> simp [Mc, omega1]

theorem Mc_omegaBar2 : Mc omegaBar2 = I • omegaBar2 := by
  funext i; rcases i with j | j <;> fin_cases j <;> simp [Mc, omegaBar2]

/-- `e₁₂ + e₃₄`. -/
def weilRe : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![1, 0, 0] ![1, 0, 0]
/-- `e₁₄ + e₂₃`. -/
def weilIm : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![0, 0, 1] ![0, 0, 1]

/-- **The `ℚ(i)`-determinant of `W₊`**: `ω₁ ∧ ω̄₂ = weilRe + i·weilIm`. -/
theorem plucker_weil (k : Fin 3 ⊕ Fin 3) :
    plucker omega1 omegaBar2 k = ((weilRe k : ℤ) : ℂ) + I * ((weilIm k : ℤ) : ℂ) := by
  rcases k with j | j <;> fin_cases j <;> simp [plucker, omega1, omegaBar2, weilRe, weilIm]

/-- **The Weil classes of signature `(1,1)` are Hodge classes.** -/
theorem weilRe_mem : weilRe ∈ hodgeClasses hodgeI 1 :=
  (mem_hodgeClasses_omegaI _).mpr ⟨rfl, rfl⟩

theorem weilIm_mem : weilIm ∈ hodgeClasses hodgeI 1 :=
  (mem_hodgeClasses_omegaI _).mpr ⟨rfl, rfl⟩

/-- **The four curves give the Weil classes**: `weilRe = [E × 0] + [0 × E] − [Γ_i]`. -/
theorem weilRe_eq : weilRe = classEx0 + class0xE - classGraphI := by
  rw [classGraphI_eq]
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

/-- `weilIm = [Δ] − [E × 0] − [0 × E]`. -/
theorem weilIm_eq : weilIm = classDiag - classEx0 - class0xE := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

/-- **Signature `(2, 0)`**: the determinant `Ω₀ = ω₁ ∧ ω₂` (S42's `plucker_omega`) has real part `e₁₂ − e₃₄`,
which is not a Hodge class. -/
theorem omegaI_re_not_mem :
    (Sum.elim ![1, 0, 0] ![-1, 0, 0] : StandardWeightOne.Lattice (Fin 3)) ∉ hodgeClasses hodgeI 1 := by
  rw [mem_hodgeClasses_omegaI]
  simp

/-- The imaginary part `e₂₃ − e₁₄` of `Ω₀` is not a Hodge class either. -/
theorem omegaI_im_not_mem :
    (Sum.elim ![0, 0, -1] ![0, 0, 1] : StandardWeightOne.Lattice (Fin 3)) ∉ hodgeClasses hodgeI 1 := by
  rw [mem_hodgeClasses_omegaI]
  simp

theorem omegaI_re_im (k : Fin 3 ⊕ Fin 3) :
    omegaI k = (((Sum.elim ![1, 0, 0] ![-1, 0, 0] : StandardWeightOne.Lattice (Fin 3)) k : ℤ) : ℂ) +
      I * (((Sum.elim ![0, 0, -1] ![0, 0, 1] : StandardWeightOne.Lattice (Fin 3)) k : ℤ) : ℂ) := by
  rcases k with j | j <;> fin_cases j <;> simp [omegaI]

end TauTrack.CyclesOnTori
