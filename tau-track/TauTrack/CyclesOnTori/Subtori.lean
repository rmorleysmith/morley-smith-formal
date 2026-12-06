module

public import TauTrack.HodgeStructures.HodgeConjectureFor
public import TauTrack.HodgeStructures.WeightTwoPlucker
import Mathlib.Tactic

/-!
# Cycle classes of subtori of `E_i × E_i`, and the span of the Hodge classes in `Λ²ℤ⁴`

`A = ℂ²/(ℤ² + iℤ²) = E_i × E_i` has `H₁(A, ℤ) = ℤ⁴` (basis `e₁, e₂, e₃, e₄`, the coordinates
`inl 0, inl 1, inr 0, inr 1`) and complex structure `J` (`J e₁ = e₃`, `J e₂ = e₄`, `J² = −1`; this is
`Matrix.J`, the complex structure of the Siegel point `Z = i·1₂`, S42 9(b)). A rank-2 sublattice
`span(u, v) ⊂ ℤ⁴` is a real 2-torus in `A`, and its homology class in `H₂(A, ℤ) = Λ²ℤ⁴` is the **Plücker
vector** `u ∧ v` (`pluckerZ u v`, coordinates `v₁₂, v₁₃, v₁₄ | v₃₄, v₂₄, v₂₃` as in S42 9(b)).

* `Jz`, `mulVec_J_eq_Jz`, `Jz_Jz`: `J` on `ℤ⁴`, and `J² = −1`.
* `pluckerZ_Jz_mem`: **a complex line gives a Hodge class**: `u ∧ Ju` is a Hodge class of `hodgeI` for
  every `u` (`v₁₂ = v₃₄ = bc − ad`, `v₁₄ = v₂₃ = ab + cd` for `u = (a, b, c, d)`).
* `pluckerZ_mem_of_Jz_mem_span`: **a `J`-stable plane gives a Hodge class**: if `u ≠ 0` and `Ju` lies in
  `span(u, v)`, then `u ∧ v` is a Hodge class (`u ∧ Ju = β (u ∧ v)` with `β ≠ 0` because `J² = −1`; then
  saturation of the Hodge classes, S42 9(a)). A `J`-stable rank-2 sublattice is a complex subtorus, an
  elliptic curve in `A`, so its class is algebraic.
* `pluckerZ_e₁_e₂_not_mem`: a real 2-torus that is not complex (`span(e₁, e₂)`) has a class that is not
  Hodge.
* `classEx0`, `class0xE`, `classDiag`, `classGraphI`: the classes of `E × 0`, `0 × E`, the diagonal and the
  graph of multiplication by `i`. `span_fourCurves_eq_hodgeClasses_hodgeI`: **they span the Hodge classes over
  `ℤ`**: the integral Hodge conjecture (here the Lefschetz `(1,1)` theorem) for `E_i × E_i`, with explicit
  cycles.

Batch S43 (`docs/batches/S43-progress.md`).
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures

open TauTrack.HodgeStructures TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum

/-- The complex structure `J` of `E_i × E_i` on `H₁ = ℤ⁴`: `(Ju)_{inl} = −u_{inr}`, `(Ju)_{inr} = u_{inl}`. -/
def Jz (u : Fin 2 ⊕ Fin 2 → ℤ) : Fin 2 ⊕ Fin 2 → ℤ :=
  Sum.elim (fun j ↦ -u (inr j)) (fun j ↦ u (inl j))

/-- `Jz` is `Matrix.J`, the complex structure of `Z = i·1₂`. -/
theorem mulVec_J_eq_Jz (u : Fin 2 ⊕ Fin 2 → ℤ) : (Matrix.J (Fin 2) ℤ).mulVec u = Jz u := by
  funext i
  rcases i with j | j <;> fin_cases j <;>
    simp [Matrix.J, Jz, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
      Fin.sum_univ_two]

theorem Jz_Jz (u : Fin 2 ⊕ Fin 2 → ℤ) : Jz (Jz u) = -u := by
  funext i
  rcases i with j | j <;> simp [Jz]

/-- **The Plücker vector `u ∧ v ∈ Λ²ℤ⁴`**, the class of the real 2-torus `span(u, v)`, in the coordinates
`12, 13, 14 | 34, 24, 23` of S42 9(b). -/
def pluckerZ (u v : Fin 2 ⊕ Fin 2 → ℤ) : StandardWeightOne.Lattice (Fin 3) :=
  let c : Fin 4 → Fin 2 ⊕ Fin 2 := ![inl 0, inl 1, inr 0, inr 1]
  let w : Fin 4 → Fin 4 → ℤ := fun a b ↦ u (c a) * v (c b) - u (c b) * v (c a)
  Sum.elim ![w 0 1, w 0 2, w 0 3] ![w 2 3, w 1 3, w 1 2]

/-- `u ∧ (αu + βv) = β (u ∧ v)`. -/
theorem pluckerZ_comb (u v : Fin 2 ⊕ Fin 2 → ℤ) (α β : ℤ) :
    pluckerZ u (α • u + β • v) = β • pluckerZ u v := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [pluckerZ] <;> ring

/-- **A complex line gives a Hodge class**: `u ∧ Ju` satisfies `v₁₂ = v₃₄` and `v₁₄ = v₂₃`. -/
theorem pluckerZ_Jz_mem (u : Fin 2 ⊕ Fin 2 → ℤ) : pluckerZ u (Jz u) ∈ hodgeClasses hodgeI 1 := by
  rw [mem_hodgeClasses_omegaI]
  constructor <;> simp [pluckerZ, Jz] <;> ring

/-- **A `J`-stable plane gives a Hodge class**: if `u ≠ 0` and `Ju ∈ span(u, v)`, the class `u ∧ v` of the
complex subtorus `span(u, v)` is a Hodge class. -/
theorem pluckerZ_mem_of_Jz_mem_span {u v : Fin 2 ⊕ Fin 2 → ℤ} (hu : u ≠ 0) {α β : ℤ}
    (hJ : Jz u = α • u + β • v) : pluckerZ u v ∈ hodgeClasses hodgeI 1 := by
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hJ
    -- `J(Ju) = α (Ju) = α² u` and `J(Ju) = −u`, so `(α² + 1) u = 0`
    have h2 : Jz (α • u) = α • Jz u := by
      funext i
      rcases i with j | j <;> simp [Jz]
    have h3 := Jz_Jz u
    rw [hJ, h2, hJ, smul_smul] at h3
    apply hu
    funext i
    have hi := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hi
    have : (α * α + 1) * u i = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · nlinarith [sq_nonneg α]
    · exact h
  have h := pluckerZ_Jz_mem u
  rw [hJ, pluckerZ_comb] at h
  exact mem_hodgeClasses_of_smul hodgeI hβ h

/-- `e₁`, `e₂`, `e₃ = J e₁`, `e₄ = J e₂`. -/
def e₁ : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim ![1, 0] ![0, 0]
def e₂ : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim ![0, 1] ![0, 0]
def e₃ : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim ![0, 0] ![1, 0]
def e₄ : Fin 2 ⊕ Fin 2 → ℤ := Sum.elim ![0, 0] ![0, 1]

/-- **A real torus that is not complex**: `span(e₁, e₂)` (the "real directions" of both factors) has
class `e₁₂`, with `v₁₂ = 1 ≠ 0 = v₃₄`: not a Hodge class. -/
theorem pluckerZ_e₁_e₂_not_mem : pluckerZ e₁ e₂ ∉ hodgeClasses hodgeI 1 := by
  rw [mem_hodgeClasses_omegaI]
  simp [pluckerZ, e₁, e₂]

/-- The class of `E × 0 = span(e₁, e₃)`. -/
def classEx0 : StandardWeightOne.Lattice (Fin 3) := pluckerZ e₁ e₃
/-- The class of `0 × E = span(e₂, e₄)`. -/
def class0xE : StandardWeightOne.Lattice (Fin 3) := pluckerZ e₂ e₄
/-- The class of the diagonal `{(z, z)} = span(e₁ + e₂, e₃ + e₄)`. -/
def classDiag : StandardWeightOne.Lattice (Fin 3) := pluckerZ (e₁ + e₂) (e₃ + e₄)
/-- The class of the graph of `i`, `{(z, iz)} = span(e₁ + e₄, e₃ − e₂)`. -/
def classGraphI : StandardWeightOne.Lattice (Fin 3) := pluckerZ (e₁ + e₄) (e₃ - e₂)

/-- Each of the four is `u ∧ Ju`. -/
theorem Jz_e₁ : Jz e₁ = e₃ := by funext i; rcases i with j | j <;> fin_cases j <;> rfl
theorem Jz_e₂ : Jz e₂ = e₄ := by funext i; rcases i with j | j <;> fin_cases j <;> rfl
theorem Jz_e₁_add_e₂ : Jz (e₁ + e₂) = e₃ + e₄ := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl
theorem Jz_e₁_add_e₄ : Jz (e₁ + e₄) = e₃ - e₂ := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

theorem classEx0_mem : classEx0 ∈ hodgeClasses hodgeI 1 := by
  rw [classEx0, ← Jz_e₁]; exact pluckerZ_Jz_mem _
theorem class0xE_mem : class0xE ∈ hodgeClasses hodgeI 1 := by
  rw [class0xE, ← Jz_e₂]; exact pluckerZ_Jz_mem _
theorem classDiag_mem : classDiag ∈ hodgeClasses hodgeI 1 := by
  rw [classDiag, ← Jz_e₁_add_e₂]; exact pluckerZ_Jz_mem _
theorem classGraphI_mem : classGraphI ∈ hodgeClasses hodgeI 1 := by
  rw [classGraphI, ← Jz_e₁_add_e₄]; exact pluckerZ_Jz_mem _

/-- The worked example: the graph of `i` is `e₁₃ − e₁₂ − e₃₄ + e₂₄`. -/
theorem classGraphI_eq : classGraphI = Sum.elim ![-1, 1, 0] ![-1, 1, 0] := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

/-- The span of the four subtori. -/
def algEiEi : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  Submodule.span ℤ {classEx0, class0xE, classDiag, classGraphI}

/-- **The integral Hodge conjecture for `E_i × E_i`, with explicit cycles**: the classes of `E × 0`,
`0 × E`, the diagonal and the graph of `i` span the Hodge classes over `ℤ`. In the coordinates
`(p, q, r, s) = (v₁₂, v₁₃, v₂₄, v₁₄)` a Hodge class is
`x = (q + p − s)[E × 0] + (r + p − s)[0 × E] + s[Δ] − p[Γ_i]`. -/
theorem span_fourCurves_eq_hodgeClasses_hodgeI : IntegralHodgeConjectureFor hodgeI 1 algEiEi := by
  apply le_antisymm
  · rw [algEiEi, Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact classEx0_mem
    · exact class0xE_mem
    · exact classDiag_mem
    · exact classGraphI_mem
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_hodgeClasses_omegaI x).mp hx
    set p := x (inl 0)
    set q := x (inl 1)
    set r := x (inr 1)
    set s := x (inl 2)
    have hx : x = (q + p - s) • classEx0 + (r + p - s) • class0xE + s • classDiag +
        (-p) • classGraphI := by
      funext i
      rcases i with j | j <;> fin_cases j <;>
        simp [classEx0, class0xE, classDiag, classGraphI, pluckerZ, e₁, e₂, e₃, e₄] <;> omega
    rw [hx, algEiEi]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

/-- The same span identity over `ℚ`: the model of the rational Hodge conjecture for `E_i × E_i` in degree 2. No
cycle class map is formalised; the identification of `algEiEi` with cycle classes is by hand. -/
theorem span_fourCurves_rational_hodgeClasses_hodgeI : HodgeConjectureFor hodgeI 1 algEiEi :=
  span_fourCurves_eq_hodgeClasses_hodgeI.hodgeConjectureFor

end TauTrack.CyclesOnTori
