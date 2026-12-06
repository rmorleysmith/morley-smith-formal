module

public import TauTrack.HodgeOnPowers.ProductPicard
public import TauTrack.CyclesOnTori.NeronSeveriProduct
import Mathlib.Tactic

/-!
# The intersection form on the Hodge classes of `E × E′`: `U ⊕ (Hom(E, E′), −2·deg)`

On an abelian surface two classes of `H₂ = Λ²H₁` have an intersection number, the coefficient of their wedge in
`Λ⁴H₁ = ℤ` read against the complex orientation `e₁ ∧ e₃ ∧ e₂ ∧ e₄` (for `τ, τ′` in the upper half-plane; for other
non-real `τ, τ′` the orientation may be the opposite one). With S43's integral wedge pairing `wedgeZ` (the
coefficient of `e₁ ∧ e₂ ∧ e₃ ∧ e₄`) this is `inter x y = −wedgeZ x y`.

Stage 5(a) wrote a Hodge class of `E × E′` as `p[E × 0] + q[0 × E′] + D_α`, `α ∈ Hom(E, E′)`. Here:

* `inter_decomp`: **`(p, q, α)·(p′, q′, β) = pq′ + qp′ − B(α, β)`**, `B(α, β) = deg(α + β) − deg α − deg β`
  (`polar`, `polar_eq`). So the lattice of Hodge classes is `U ⊕ (Hom(E, E′), −2·deg)`: a hyperbolic plane spanned
  by the two fibres, and `Hom` with minus twice the degree (`inter_reducedGraph_self`).
* `inter_graphClass`: **`Γ_α · Γ_β = deg(α − β)`**; `inter_classEx0_graphClass`: `(E × 0)·Γ_α = deg α`;
  `inter_class0xE_graphClass`: `(0 × E′)·Γ_α = 1`; `inter_graphClass_self`: `Γ_α² = 0`.
* `degree_mul_im`: **`deg α · Im τ′ = |α|² · Im τ`**; `degree_pos`: for `τ, τ′` in the upper half-plane a non-zero
  homomorphism has positive degree. So the form is negative definite on `Hom` (`inter_reducedGraph_self_neg`); with
  `inter_decomp` the lattice has signature `(1, ρ − 1)` (`[hand]`; no Lean statement gives the signature), the Hodge
  index theorem on `E × E′`.
* The Gram determinants of the ladder: `det_gram_fibres` (`−1`, `ρ = 2`); `det_gram_graph` (**`2·deg α`** for the
  two fibres and one graph, `ρ = 3`): `det_gram_diag` (2, the diagonal) and `det_gram_five` (10, the 5-isogeny);
  `det_gram_fourCurves` (**`−4`** for S43's four curves, `ρ = 4`). The signs are `(−1)^{ρ−1}`.
* `graphClass_one`, `graphClass_I`: the graphs of `1` and `i` are S43's `classDiag` and `classGraphI`;
  `gram_fourCurves`: their Gram matrix, `[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]` (S47 has it in the real
  exterior algebra; the determinant was `[script]` there).

S51 stage 5(b) (`docs/batches/S51-progress.md`).
-/

@[expose] public section

namespace TauTrack.HodgeOnPowers

open TauTrack.HodgeStructures TauTrack.CyclesOnTori TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-! ### The intersection number -/

/-- **The intersection number** of two classes in `Λ²ℤ⁴`, in the complex orientation `e₁ ∧ e₃ ∧ e₂ ∧ e₄`. -/
def inter (x y : StandardWeightOne.Lattice (Fin 3)) : ℤ := -wedgeZ x y

/-- `x·y = x₁₃y₂₄ + x₂₄y₁₃ − x₁₂y₃₄ − x₃₄y₁₂ − x₁₄y₂₃ − x₂₃y₁₄`. -/
theorem inter_apply (x y : StandardWeightOne.Lattice (Fin 3)) :
    inter x y = x (inl 1) * y (inr 1) + x (inr 1) * y (inl 1) - (x (inl 0) * y (inr 0) + x (inr 0) * y (inl 0)) -
      (x (inl 2) * y (inr 2) + x (inr 2) * y (inl 2)) := by
  simp [inter, wedgeZ, Fin.sum_univ_three]
  ring

theorem inter_comm (x y : StandardWeightOne.Lattice (Fin 3)) : inter x y = inter y x := by
  simp only [inter_apply]
  ring

theorem classEx0_eq : classEx0 = Sum.elim ![0, 1, 0] ![0, 0, 0] := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

theorem class0xE_eq : class0xE = Sum.elim ![0, 0, 0] ![0, 1, 0] := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

/-- The graph class in coordinates: `−b e₁₂ + e₁₃ + a e₁₄ + c e₃₄ + deg α · e₂₄ + d e₂₃`. -/
theorem graphClass_eq (v : Fin 4 → ℤ) :
    graphClass v = Sum.elim ![-v 1, 1, v 0] ![v 2, degree v, v 3] := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [graphClass, reducedGraph, classEx0_eq, class0xE_eq]

/-! ### The form is `U ⊕ (Hom, −2·deg)` -/

/-- `B(α, β) = ad′ + a′d − bc′ − b′c`, the polarisation of the degree. -/
def polar (u v : Fin 4 → ℤ) : ℤ := u 0 * v 3 + v 0 * u 3 - u 1 * v 2 - v 1 * u 2

theorem polar_eq (u v : Fin 4 → ℤ) : polar u v = degree (u + v) - degree u - degree v := by
  simp only [polar, degree, Pi.add_apply]
  ring

theorem polar_self (v : Fin 4 → ℤ) : polar v v = 2 * degree v := by
  simp only [polar, degree]
  ring

theorem degree_sub (u v : Fin 4 → ℤ) : degree (u - v) = degree u + degree v - polar u v := by
  simp only [polar, degree, Pi.sub_apply]
  ring

theorem inter_classEx0_class0xE : inter classEx0 class0xE = 1 := by
  simp [inter_apply, classEx0_eq, class0xE_eq]

theorem inter_classEx0_self : inter classEx0 classEx0 = 0 := by
  simp [inter_apply, classEx0_eq]

theorem inter_class0xE_self : inter class0xE class0xE = 0 := by
  simp [inter_apply, class0xE_eq]

/-- The two fibres are orthogonal to every `D_α`. -/
theorem inter_classEx0_reducedGraph (v : Fin 4 → ℤ) : inter classEx0 (reducedGraph v) = 0 := by
  simp [inter_apply, classEx0_eq, reducedGraph]

theorem inter_class0xE_reducedGraph (v : Fin 4 → ℤ) : inter class0xE (reducedGraph v) = 0 := by
  simp [inter_apply, class0xE_eq, reducedGraph]

/-- **`D_α · D_β = −B(α, β)`.** -/
theorem inter_reducedGraph (u v : Fin 4 → ℤ) : inter (reducedGraph u) (reducedGraph v) = -polar u v := by
  simp [inter_apply, reducedGraph, polar]
  ring

/-- **`D_α² = −2·deg α`.** -/
theorem inter_reducedGraph_self (v : Fin 4 → ℤ) : inter (reducedGraph v) (reducedGraph v) = -2 * degree v := by
  rw [inter_reducedGraph, polar_self]
  ring

/-- **The intersection form on the Hodge classes is `U ⊕ (Hom, −B)`**:
`(p, q, α)·(p′, q′, β) = pq′ + qp′ − B(α, β)`. -/
theorem inter_decomp (p q p' q' : ℤ) (u v : Fin 4 → ℤ) :
    inter (p • classEx0 + q • class0xE + reducedGraph u) (p' • classEx0 + q' • class0xE + reducedGraph v) =
      p * q' + q * p' - polar u v := by
  simp [inter_apply, classEx0_eq, class0xE_eq, reducedGraph, polar]
  ring

/-- **`(E × 0) · Γ_α = deg α`**: the fibre over a point of `E′` meets the graph in the points of a fibre of `α`. -/
theorem inter_classEx0_graphClass (v : Fin 4 → ℤ) : inter classEx0 (graphClass v) = degree v := by
  simp [inter_apply, classEx0_eq, graphClass_eq]

/-- **`(0 × E′) · Γ_α = 1`.** -/
theorem inter_class0xE_graphClass (v : Fin 4 → ℤ) : inter class0xE (graphClass v) = 1 := by
  simp [inter_apply, class0xE_eq, graphClass_eq]

/-- **`Γ_α · Γ_β = deg(α − β)`**: the two graphs meet where `α` and `β` agree. -/
theorem inter_graphClass (u v : Fin 4 → ℤ) : inter (graphClass u) (graphClass v) = degree (u - v) := by
  simp [inter_apply, graphClass_eq, degree]
  ring

/-- **`Γ_α² = 0`**: a curve of genus 1 on an abelian surface. -/
theorem inter_graphClass_self (v : Fin 4 → ℤ) : inter (graphClass v) (graphClass v) = 0 := by
  rw [inter_graphClass, sub_self]
  simp [degree]

/-! ### The degree is positive: the Hodge index theorem -/

/-- **`deg α · Im τ′ = |α|² · Im τ`**: multiplication by `α` scales areas by `|α|²`. -/
theorem degree_mul_im {τ τ' : ℂ} {v : Fin 4 → ℤ} (hv : v ∈ homLattice τ τ') :
    (degree v : ℝ) * τ'.im = Complex.normSq ((v 0 : ℂ) + v 1 * τ') * τ.im := by
  have h := mem_homLattice.mp hv
  -- the imaginary part of `conj α · (α τ) = conj α · (c + d τ′)`
  have h1 : (starRingEnd ℂ ((v 0 : ℂ) + v 1 * τ') * (((v 0 : ℂ) + v 1 * τ') * τ)).im =
      Complex.normSq ((v 0 : ℂ) + v 1 * τ') * τ.im := by
    rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
    simp
  rw [h] at h1
  rw [← h1]
  simp [degree]
  ring

/-- **A non-zero homomorphism has positive degree** (for `τ, τ′` in the upper half-plane). -/
theorem degree_pos {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) {v : Fin 4 → ℤ} (hv : v ∈ homLattice τ τ')
    (hv0 : v ≠ 0) : 0 < degree v := by
  have hα : (v 0 : ℂ) + v 1 * τ' ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add, zero_im] at him
    have h1 : v 1 = 0 := by
      have : (v 1 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ'.ne'
      exact_mod_cast this
    have h0' : v 0 = 0 := by
      rw [h1] at h0
      simp only [Int.cast_zero, zero_mul, add_zero] at h0
      exact_mod_cast h0
    have h := mem_homLattice.mp hv
    rw [h0', h1] at h
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    have him2 := congrArg Complex.im h
    simp only [zero_im, add_im, intCast_im, mul_im, intCast_re, zero_add] at him2
    have h3 : v 3 = 0 := by
      have hz : (v 3 : ℝ) * τ'.im = 0 := by linarith
      have : (v 3 : ℝ) = 0 := (mul_eq_zero.mp hz).resolve_right hτ'.ne'
      exact_mod_cast this
    have h2 : v 2 = 0 := by
      rw [h3] at h
      simp only [Int.cast_zero, zero_mul, add_zero] at h
      exact_mod_cast h.symm
    apply hv0
    funext i
    fin_cases i
    · exact h0'
    · exact h1
    · exact h2
    · exact h3
  have hpos : 0 < (degree v : ℝ) * τ'.im := by
    rw [degree_mul_im hv]
    exact mul_pos (Complex.normSq_pos.mpr hα) hτ
  have : (0 : ℝ) < degree v := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hτ'.le
    linarith
  exact_mod_cast this

/-- **The form is negative definite on `Hom(E, E′)`**: `D_α² < 0` for `α ≠ 0`. With the hyperbolic plane of the two
fibres the signature is `(1, ρ − 1)`. -/
theorem inter_reducedGraph_self_neg {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) {v : Fin 4 → ℤ}
    (hv : v ∈ homLattice τ τ') (hv0 : v ≠ 0) : inter (reducedGraph v) (reducedGraph v) < 0 := by
  rw [inter_reducedGraph_self]
  have := degree_pos hτ hτ' hv hv0
  linarith

/-! ### Gram determinants -/

/-- The Gram matrix of a family of classes. -/
def gram {n : ℕ} (c : Fin n → StandardWeightOne.Lattice (Fin 3)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => inter (c i) (c j)

theorem gram_fibres : gram ![classEx0, class0xE] = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, inter_classEx0_self, inter_class0xE_self, inter_classEx0_class0xE,
      inter_comm class0xE classEx0]

/-- **`ρ = 2`: the hyperbolic plane, of determinant `−1`.** -/
theorem det_gram_fibres : (gram ![classEx0, class0xE]).det = -1 := by
  rw [gram_fibres, Matrix.det_fin_two_of]
  norm_num

theorem gram_graph (v : Fin 4 → ℤ) :
    gram ![classEx0, class0xE, graphClass v] = !![0, 1, degree v; 1, 0, 1; degree v, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, inter_classEx0_self, inter_class0xE_self, inter_classEx0_class0xE, inter_comm class0xE classEx0,
      inter_classEx0_graphClass, inter_class0xE_graphClass, inter_comm (graphClass v), inter_graphClass_self]

/-- **`ρ = 3`: the two fibres and the graph of `α` have Gram determinant `2·deg α`.** -/
theorem det_gram_graph (v : Fin 4 → ℤ) : (gram ![classEx0, class0xE, graphClass v]).det = 2 * degree v := by
  rw [gram_graph, Matrix.det_fin_three]
  simp
  ring

/-- The diagonal: determinant 2. -/
theorem det_gram_diag : (gram ![classEx0, class0xE, graphClass ![1, 0, 0, 1]]).det = 2 := by
  rw [det_gram_graph]
  decide

/-- **The graph of the 5-isogeny: determinant `10 = 2·5`.** -/
theorem det_gram_five : (gram ![classEx0, class0xE, graphClass ![5, 0, 0, 1]]).det = 10 := by
  rw [det_gram_graph, degree_five]
  norm_num

/-- The graph of `1` is S43's diagonal. -/
theorem graphClass_one : graphClass ![1, 0, 0, 1] = classDiag := by
  rw [graphClass_eq_pluckerZ, classDiag]
  congr 1 <;> funext i <;> rcases i with j | j <;> fin_cases j <;> simp [e₁, e₂, e₃, e₄]

/-- The graph of `i` (`α = i`: `(a, b, c, d) = (0, 1, −1, 0)`) is S43's `classGraphI`. -/
theorem graphClass_I : graphClass ![0, 1, -1, 0] = classGraphI := by
  rw [graphClass_eq_pluckerZ, classGraphI]
  congr 1 <;> funext i <;> rcases i with j | j <;> fin_cases j <;> simp [e₁, e₂, e₃, e₄]

/-- **The Gram matrix of S43's four curves** `E × 0`, `0 × E`, `Δ`, `Γ_i`. -/
theorem gram_fourCurves :
    gram ![classEx0, class0xE, classDiag, classGraphI] = !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 2; 1, 1, 2, 0] := by
  rw [← graphClass_one, ← graphClass_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, inter_classEx0_self, inter_class0xE_self, inter_classEx0_class0xE, inter_comm class0xE classEx0,
      inter_classEx0_graphClass, inter_class0xE_graphClass, inter_comm (graphClass _) classEx0,
      inter_comm (graphClass _) class0xE, inter_graphClass, degree]

/-- **`ρ = 4`: the four curves have Gram determinant `−4`.** -/
theorem det_gram_fourCurves : (gram ![classEx0, class0xE, classDiag, classGraphI]).det = -4 := by
  rw [gram_fourCurves]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

end TauTrack.HodgeOnPowers
