module

public import TauTrack.CyclesOnTori.Subtori
import Mathlib.Tactic

/-!
# The minimal class on a product of elliptic curves, and the four curves

On a principally polarised abelian variety `(A, θ)` of dimension `g` the **minimal class** is `γ_θ = θ^{g−1}/(g−1)!`; it
is an integral Hodge class of degree `θ·γ_θ = g`. On a product of elliptic curves `E₁ × ⋯ × E_g` with the product
polarisation, `θ = ω₁ + ⋯ + ω_g` with `ω_i = pr_i^*[pt]` the class of the divisor `{x_i = 0}`, and `ω_i² = 0` (two points on
an elliptic curve can be moved apart). So `θ^m` is computed by the following ring identity.

* `pow_sum_eq_factorial_mul_esymm`: **for commuting elements with `x_i² = 0`, `(∑ x_i)^m = m!·e_m(x)`**, `e_m` the
  elementary symmetric polynomial (`esymmF`).
* `pow_sum_eq_factorial_mul_prod`: `(∑ x_i)^g = g!·∏ x_i` (so `θ^g/g! = ω₁⋯ω_g`, the class of a point: `deg θ^g = g!`).
* Hence `γ_θ = θ^{g−1}/(g−1)! = e_{g−1}(ω) = ∑_i ∏_{j≠i} ω_j`, the sum of the classes of the `g` **axis curves**
  `0 × ⋯ × E_i × ⋯ × 0`: **on a product of elliptic curves the minimal class is effective** (the product case of the
  Matsusaka–Ran criterion). The identification of `∏_{j≠i} ω_j` with the class of the `i`-th axis curve is standard
  (`[hand]`, `docs/batches/S46-progress.md` stage 5).

**The four curves, in S43's coordinates** (`TauTrack/CyclesOnTori/Subtori.lean`: `H₂(E_i × E_i, ℤ) = Λ²ℤ⁴`, Plücker coordinates
`v₁₂, v₁₃, v₁₄ | v₃₄, v₂₄, v₂₃`, with `e₁, e₃` spanning `H₁` of the first factor and `e₂, e₄` the second):

* `thetaEiEi`: the polarisation class `e₁ ∧ e₃ + e₂ ∧ e₄`; `thetaEiEi_eq`: **`θ = [E × 0] + [0 × E]`**, so for `g = 2` the
  minimal class `γ_θ = θ` is the sum of the two block curves; it lies in S43's span of the four curves (`thetaEiEi_mem`).
* `blockPart`, `crossPart`: the coordinates `v₁₃, v₂₄` (inside one factor) and `v₁₂, v₁₄, v₃₄, v₂₃` (one index from each
  factor: the Künneth part `H¹(E) ⊗ H¹(E)`, which contains `Hom(E, E)`).
* `classDiag_eq`, `classGraphI_eq'`: **`[Δ] = θ + δ_Δ` and `[Γ_i] = θ + δ_Γ`** with `δ_Δ = e₁₄ + e₂₃`, `δ_Γ = −e₁₂ − e₃₄`
  purely cross; `blockPart_four_curves`, `crossPart_four_curves`, `cross_independent`: the block and cross parts of the
  four curves, and the cross parts are independent. The two block classes carry `θ`,
  the theta side of the split; the diagonal and the graph of `i` differ from `θ` exactly by the cross terms, the Hodge side.

S46 stage 5 (`docs/batches/S46-progress.md`).
-/

@[expose] public section

open Finset

namespace TauTrack.CyclesOnTori

set_option linter.unusedSectionVars false

/-! ## The ring identity -/

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric polynomial `e_m(x) = ∑_{t ⊆ s, |t| = m} ∏_{i ∈ t} x_i`. -/
def esymmF (s : Finset ι) (x : ι → R) (m : ℕ) : R := ∑ t ∈ s.powersetCard m, ∏ i ∈ t, x i

theorem esymmF_zero (s : Finset ι) (x : ι → R) : esymmF s x 0 = 1 := by
  simp [esymmF]

theorem esymmF_empty_succ (x : ι → R) (m : ℕ) : esymmF ∅ x (m + 1) = 0 := by
  rw [esymmF, powersetCard_eq_empty.2 (by simp), sum_empty]

/-- `e_{m+1}(s ∪ {a}) = e_{m+1}(s) + x_a e_m(s)` for `a ∉ s`. -/
theorem esymmF_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (x : ι → R) (m : ℕ) :
    esymmF (insert a s) x (m + 1) = esymmF s x (m + 1) + x a * esymmF s x m := by
  rw [esymmF, powersetCard_succ_insert ha, sum_union, sum_image, esymmF, esymmF, mul_sum]
  · congr 1
    refine sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha (mem_powersetCard.1 ht |>.1 h)
    rw [prod_insert hat]
  · intro t ht u hu h
    have hat : a ∉ t := fun h' => ha (mem_powersetCard.1 ht |>.1 h')
    have hau : a ∉ u := fun h' => ha (mem_powersetCard.1 hu |>.1 h')
    have := congrArg (fun w => w.erase a) h
    simpa [erase_insert hat, erase_insert hau] using this
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, -, rfl⟩ := mem_image.1 ht'
    exact ha ((mem_powersetCard.1 ht).1 (mem_insert_self a u))

/-- `(S + y)^{m+1} = S^{m+1} + (m + 1) S^m y` when `y² = 0`. -/
theorem add_pow_succ_of_sq_eq_zero (S y : R) (hy : y ^ 2 = 0) (m : ℕ) :
    (S + y) ^ (m + 1) = S ^ (m + 1) + (m + 1) * S ^ m * y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    push_cast
    have : y * y = 0 := by rw [← sq]; exact hy
    linear_combination (↑m + 1) * S ^ m * this

/-- **`(∑ x_i)^m = m!·e_m(x)` for `x_i² = 0`.** -/
theorem pow_sum_eq_factorial_mul_esymm (s : Finset ι) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) (m : ℕ) :
    (∑ i ∈ s, x i) ^ m = m.factorial * esymmF s x m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp [esymmF_zero]
    | succ m => simp [esymmF_empty_succ]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, x i ^ 2 = 0 := fun i hi => hx i (mem_insert_of_mem hi)
    cases m with
    | zero => simp [esymmF_zero]
    | succ m =>
      rw [sum_insert ha, add_comm (x a), add_pow_succ_of_sq_eq_zero _ _ (hx a (mem_insert_self a s)),
        ih hs, ih hs, esymmF_insert ha, Nat.factorial_succ]
      push_cast
      ring

/-- **`(∑ x_i)^g = g!·∏ x_i`**: `θ^g/g!` is the class of a point. -/
theorem pow_sum_eq_factorial_mul_prod (s : Finset ι) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) :
    (∑ i ∈ s, x i) ^ s.card = s.card.factorial * ∏ i ∈ s, x i := by
  rw [pow_sum_eq_factorial_mul_esymm s x hx, esymmF, powersetCard_self, sum_singleton]

/-! ## The four curves in S43's coordinates -/

open TauTrack.HodgeStructures TauTrack.CyclesOnTori TauCeti.Hodge

/-- The polarisation class `e₁ ∧ e₃ + e₂ ∧ e₄` of `E_i × E_i` (coordinates `v₁₂, v₁₃, v₁₄ | v₃₄, v₂₄, v₂₃`). -/
def thetaEiEi : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![0, 1, 0] ![0, 1, 0]

/-- **`θ = [E × 0] + [0 × E]`**: for `g = 2` the minimal class is the sum of the two block curves. -/
theorem thetaEiEi_eq : thetaEiEi = classEx0 + class0xE := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

theorem thetaEiEi_mem : thetaEiEi ∈ algEiEi := by
  rw [thetaEiEi_eq]
  exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

/-- The block coordinates `v₁₃, v₂₄` (inside one factor), the rest set to zero. -/
def blockPart (v : StandardWeightOne.Lattice (Fin 3)) : StandardWeightOne.Lattice (Fin 3) :=
  Sum.elim ![0, v (Sum.inl 1), 0] ![0, v (Sum.inr 1), 0]

/-- The cross coordinates `v₁₂, v₁₄, v₃₄, v₂₃` (one index from each factor). -/
def crossPart (v : StandardWeightOne.Lattice (Fin 3)) : StandardWeightOne.Lattice (Fin 3) :=
  Sum.elim ![v (Sum.inl 0), 0, v (Sum.inl 2)] ![v (Sum.inr 0), 0, v (Sum.inr 2)]

theorem blockPart_add_crossPart (v : StandardWeightOne.Lattice (Fin 3)) : blockPart v + crossPart v = v := by
  funext i; rcases i with j | j <;> fin_cases j <;> simp [blockPart, crossPart]

/-- The cross part of the diagonal, `e₁₄ + e₂₃`. -/
def deltaDiag : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![0, 0, 1] ![0, 0, 1]

/-- The cross part of the graph of `i`, `−e₁₂ − e₃₄`. -/
def deltaGraph : StandardWeightOne.Lattice (Fin 3) := Sum.elim ![-1, 0, 0] ![-1, 0, 0]

/-- **`[Δ] = θ + δ_Δ`.** -/
theorem classDiag_eq : classDiag = thetaEiEi + deltaDiag := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

/-- **`[Γ_i] = θ + δ_Γ`.** -/
theorem classGraphI_eq' : classGraphI = thetaEiEi + deltaGraph := by
  funext i; rcases i with j | j <;> fin_cases j <;> rfl

/-- The block curves are pure block classes; the diagonal and the graph have block part `θ`. -/
theorem blockPart_four_curves :
    blockPart classEx0 = classEx0 ∧ blockPart class0xE = class0xE ∧
      blockPart classDiag = thetaEiEi ∧ blockPart classGraphI = thetaEiEi := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> rcases i with j | j <;> fin_cases j <;> rfl

/-- The cross parts: zero for the block curves, `δ_Δ` and `δ_Γ` for the diagonal and the graph. -/
theorem crossPart_four_curves :
    crossPart classEx0 = 0 ∧ crossPart class0xE = 0 ∧
      crossPart classDiag = deltaDiag ∧ crossPart classGraphI = deltaGraph := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> rcases i with j | j <;> fin_cases j <;> rfl

/-- **The two cross parts are independent**: `a δ_Δ + b δ_Γ = 0` only for `a = b = 0`. -/
theorem cross_independent (a b : ℤ) (h : a • deltaDiag + b • deltaGraph = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrFun h (Sum.inl 2)
  have h2 := congrFun h (Sum.inl 0)
  simp [deltaDiag, deltaGraph] at h1 h2
  exact ⟨h1, h2⟩

end TauTrack.CyclesOnTori
