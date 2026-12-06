module

public import TauTrack.HodgeStructures.DeligneCircle
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-!
# Degenerations of cycles: which subtorus classes the monodromy fixes

Near a boundary point (a cusp) of a family of abelian varieties, going once round the boundary acts on `H₁` by the
**monodromy** `T = 1 + N`, where `N` is nilpotent with `N² = 0` (the Picard–Lefschetz transvections of S46 stage 6(a)).
The **monodromy weight filtration** on weight one is `W₀ = Im N ⊆ W₁ = ker N ⊆ W₂ = H₁`, and `N` induces
`Gr₂ = H₁/ker N ≅ Im N = Gr₀`. A cycle class of the nearby fibres can only survive into the limit (as a Hodge class of the
limiting mixed Hodge structure) if it is monodromy invariant (Deligne's theorem of the fixed part, `[source, S]`).

For the class of a subtorus this is a statement about subspaces:

* `range_le_ker`, `grEquiv`: `W₀ ⊆ W₁` and `N : Gr₂ ≅ Gr₀`.
* `ιMulti_ne_zero_of_linearIndependent`: the wedge `w₁ ∧ ⋯ ∧ w_k` of independent vectors is non-zero (from Mathlib's
  linear independence of the `ιMulti` family).
* `mem_span_of_ι_mul_ιMulti_eq_zero`: if `v ∧ w₁ ∧ ⋯ ∧ w_k = 0` with `w` independent, then `v ∈ span w`.
* `alternatingMap_comp_eq_det_smul`: `f(g ∘ v) = det g · f(v)` for an alternating map of top degree, with values in any
  vector space (tested against linear functionals, then `Basis.det_comp`).
* `det_one_add_of_sq_eq_zero`: `det(1 + M) = 1` when `M² = 0` (the characteristic polynomial of a nilpotent map is
  `X^n`).
* `map_ιMulti_of_mapsTo`, `mapsTo_of_map_ιMulti`, `map_ιMulti_eq_iff`: **the class `w₁ ∧ ⋯ ∧ w_k` of the span `W` of
  independent vectors is fixed by `Λ(1 + N)` iff `N(W) ⊆ W`.** (`⇐` uses `N² = 0` through the determinant; `⇒` holds for
  every linear `N`.)
* `pinchA`, `pinchB` and the instances: S46 stage 6(a) as theorems on `E_i × E_i`. Under the pinch of the second factor
  (`N e₄ = e₂`) the block curves `E × 0`, `0 × E` keep their classes and the diagonal `Δ` and the graph `Γ_i` do not;
  under the simultaneous pinch (`N e₃ = e₁`, `N e₄ = e₂`) the blocks and `Δ` keep theirs and `Γ_i` does not. The
  polarisation `θ = [E × 0] + [0 × E]` is fixed by both.

The weights (that the surviving classes have weight 2 and the invariant cross classes weight 1) stay `[script]`
(`scripts/numerics/pinch_four_curves.py`). S47 stage 6 (`docs/batches/S47-progress.md`).
-/

@[expose] public section

namespace TauTrack.CyclesOnTori

open TauTrack.HodgeStructures

open ExteriorAlgebra Submodule

section General

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-! ## The weight filtration of a nilpotent `N` with `N² = 0` -/

/-- `W₀ = Im N ⊆ W₁ = ker N` when `N² = 0`. -/
theorem range_le_ker {N : V →ₗ[K] V} (hN : N ∘ₗ N = 0) : LinearMap.range N ≤ LinearMap.ker N := by
  rintro _ ⟨x, rfl⟩
  simpa using congrArg (fun f : V →ₗ[K] V => f x) hN

/-- `N` induces `Gr₂ = V ⧸ ker N ≅ Im N = Gr₀`. -/
noncomputable def grEquiv (N : V →ₗ[K] V) : (V ⧸ LinearMap.ker N) ≃ₗ[K] LinearMap.range N :=
  N.quotKerEquivRange

/-- The monodromy `T = 1 + N` is invertible, with inverse `1 − N`. -/
theorem one_add_mul_one_sub {N : V →ₗ[K] V} (hN : N ∘ₗ N = 0) : (1 + N) * (1 - N) = 1 := by
  have h : N * N = 0 := hN
  rw [add_mul, one_mul, mul_sub, mul_one, h, sub_zero, sub_add_cancel]

/-! ## Wedges of independent vectors -/

/-- The wedge of linearly independent vectors is non-zero. -/
theorem ιMulti_ne_zero_of_linearIndependent {k : ℕ} {w : Fin k → V} (hw : LinearIndependent K w) :
    ιMulti K k w ≠ 0 := by
  have h := (exteriorPower.ιMulti_family_linearIndependent_field (n := k) hw).ne_zero
    (Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin k)).toOrderEmbedding)
  intro h0
  apply h
  rw [exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  ext1
  simpa using h0

/-- If `v ∧ w₁ ∧ ⋯ ∧ w_k = 0` and the `w_j` are independent, then `v ∈ span w`. -/
theorem mem_span_of_ι_mul_ιMulti_eq_zero {k : ℕ} {w : Fin k → V} (hw : LinearIndependent K w) {v : V}
    (h : ι K v * ιMulti K k w = 0) : v ∈ span K (Set.range w) := by
  by_contra hv
  apply ιMulti_ne_zero_of_linearIndependent (hw.finCons hv)
  rw [ιMulti_succ_apply]
  simpa [Matrix.vecTail, Function.comp_def] using h

/-- `w_j ∧ w₁ ∧ ⋯ ∧ w_k = 0`: a repeated vector. -/
theorem ι_mul_ιMulti_self {k : ℕ} (w : Fin k → V) (j : Fin k) : ι K (w j) * ιMulti K k w = 0 := by
  have h := (ιMulti K (k + 1)).map_eq_zero_of_eq (Fin.cons (w j) w : Fin (k + 1) → V) (i := 0) (j := j.succ)
    (by simp) (Fin.succ_ne_zero j).symm
  rw [ιMulti_succ_apply] at h
  simpa [Matrix.vecTail, Function.comp_def] using h

/-! ## Top-degree alternating maps and the determinant -/

/-- **`f(g ∘ v) = det g · f(v)`** for an alternating map of top degree on `W`, with values in any vector space. -/
theorem alternatingMap_comp_eq_det_smul {W P : Type*} [AddCommGroup W] [Module K W] [AddCommGroup P]
    [Module K P] {k : ℕ} (b : Module.Basis (Fin k) K W) (f : W [⋀^Fin k]→ₗ[K] P) (g : W →ₗ[K] W)
    (v : Fin k → W) : f (g ∘ v) = LinearMap.det g • f v := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h := (φ.compAlternatingMap f).eq_smul_basis_det b
  have h1 := congrArg (fun F => F (g ∘ v)) h
  have h2 := congrArg (fun F => F v) h
  simp only [LinearMap.compAlternatingMap_apply, smul_apply, smul_eq_mul,
    Module.Basis.det_comp] at h1 h2
  rw [map_sub, map_smul, h1, h2, smul_eq_mul]
  ring

/-- **`det(1 + M) = 1` when `M² = 0`.** -/
theorem det_one_add_of_sq_eq_zero {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (M : W →ₗ[K] W) (hM : M * M = 0) : LinearMap.det (1 + M) = 1 := by
  have hnil : IsNilpotent (-M) := ⟨2, by rw [pow_two, neg_mul_neg, hM]⟩
  have hc := hnil.charpoly_eq_X_pow_finrank
  have he := LinearMap.eval_charpoly (-M) (1 : K)
  rw [hc, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one, sub_neg_eq_add] at he
  exact he.symm

/-! ## Monodromy on subtorus classes -/

/-- **`⇐`: if `N` maps `W = span w` into itself (and `N² = 0`), the monodromy `1 + N` fixes `w₁ ∧ ⋯ ∧ w_k`.** -/
theorem map_ιMulti_of_mapsTo {N : V →ₗ[K] V} (hN : N ∘ₗ N = 0) {k : ℕ} {w : Fin k → V}
    (hW : ∀ j, N (w j) ∈ span K (Set.range w)) :
    ExteriorAlgebra.map (1 + N) (ιMulti K k w) = ιMulti K k w := by
  by_cases hw : LinearIndependent K w
  · set W := span K (Set.range w)
    have hNW : ∀ x ∈ W, N x ∈ W := by
      intro x hx
      have hle : W.map N ≤ W := (Submodule.map_span_le N _ W).2 (by rintro _ ⟨j, rfl⟩; exact hW j)
      exact hle (Submodule.mem_map_of_mem hx)
    have hTW : ∀ x ∈ W, (1 + N) x ∈ W := fun x hx => by
      simpa using W.add_mem hx (hNW x hx)
    let b : Module.Basis (Fin k) K W := Module.Basis.span hw
    have : Module.Finite K W := Module.Finite.of_basis b
    let N' : W →ₗ[K] W := N.restrict hNW
    let T' : W →ₗ[K] W := (1 + N).restrict hTW
    have hT' : T' = 1 + N' := by
      ext x
      simp [T', N', LinearMap.restrict_apply]
    have hN' : N' * N' = 0 := by
      ext x
      simpa [N', LinearMap.restrict_apply] using congrArg (fun f : V →ₗ[K] V => f x) hN
    have hdet : LinearMap.det T' = 1 := by rw [hT']; exact det_one_add_of_sq_eq_zero N' hN'
    let f := (ιMulti K k).compLinearMap W.subtype
    have hb : ⇑W.subtype ∘ ⇑b = w := by
      funext i
      simp [b, Module.Basis.span_apply hw i]
    have hTb : ⇑W.subtype ∘ (⇑T' ∘ ⇑b) = ⇑(1 + N) ∘ w := by
      funext i
      simp [T', LinearMap.restrict_apply, b, Module.Basis.span_apply hw i]
    rw [map_apply_ιMulti, ← hTb, ← hb]
    change f (T' ∘ b) = f b
    rw [alternatingMap_comp_eq_det_smul b f T' b, hdet, one_smul]
  · rw [(ιMulti K k).map_linearDependent w hw, map_zero]

/-- **`⇒`: if the monodromy fixes `w₁ ∧ ⋯ ∧ w_k` with `w` independent, then `N` maps `span w` into itself.** Holds for
every linear `N`. -/
theorem mapsTo_of_map_ιMulti {N : V →ₗ[K] V} {k : ℕ} {w : Fin k → V} (hw : LinearIndependent K w)
    (h : ExteriorAlgebra.map (1 + N) (ιMulti K k w) = ιMulti K k w) (j : Fin k) :
    N (w j) ∈ span K (Set.range w) := by
  apply mem_span_of_ι_mul_ιMulti_eq_zero hw
  have h1 := ι_mul_ιMulti_self (K := K) w j
  have h2 := congrArg (ExteriorAlgebra.map (1 + N)) h1
  rw [map_mul, map_apply_ι, h, map_zero, LinearMap.add_apply, one_apply_eq_self, map_add, add_mul, h1,
    zero_add] at h2
  exact h2

/-- **The monodromy fixes the class of `W = span w` (independent `w`) iff `N(W) ⊆ W`.** -/
theorem map_ιMulti_eq_iff {N : V →ₗ[K] V} (hN : N ∘ₗ N = 0) {k : ℕ} {w : Fin k → V}
    (hw : LinearIndependent K w) :
    ExteriorAlgebra.map (1 + N) (ιMulti K k w) = ιMulti K k w ↔ ∀ j, N (w j) ∈ span K (Set.range w) :=
  ⟨mapsTo_of_map_ιMulti hw, map_ιMulti_of_mapsTo hN⟩

end General

/-! ## S46 stage 6(a) as theorems: the four curves under two pinches -/

/-- The pinch of the second factor (`B = diag(0, 1)`): `N e₄ = e₂`, `N e₁ = N e₂ = N e₃ = 0`. -/
noncomputable def pinchA : V4 →ₗ[ℝ] V4 := (LinearMap.proj (Sum.inr 1)).smulRight (e4 (.inl 1))

/-- The simultaneous pinch (`B = 1`): `N e₃ = e₁`, `N e₄ = e₂`, `N e₁ = N e₂ = 0`. -/
noncomputable def pinchB : V4 →ₗ[ℝ] V4 :=
  (LinearMap.proj (Sum.inr 0)).smulRight (e4 (.inl 0)) + (LinearMap.proj (Sum.inr 1)).smulRight (e4 (.inl 1))

theorem pinchA_apply (v : V4) : pinchA v = v (.inr 1) • e4 (.inl 1) := rfl

theorem pinchB_apply (v : V4) : pinchB v = v (.inr 0) • e4 (.inl 0) + v (.inr 1) • e4 (.inl 1) := rfl

theorem pinchA_sq : pinchA ∘ₗ pinchA = 0 :=
  LinearMap.ext fun v => by funext i; simp [pinchA_apply, e4]

theorem pinchB_sq : pinchB ∘ₗ pinchB = 0 :=
  LinearMap.ext fun v => by funext i; simp [pinchB_apply, e4]

/-- The class `x ∧ y` of the plane spanned by `x, y`, as a two-fold wedge. -/
theorem ιMulti_two (x y : V4) : ιMulti ℝ 2 ![x, y] = ι ℝ x * ι ℝ y := by
  simp [ιMulti_succ_apply, Matrix.vecTail]

/-- `![x, y]` is independent when `x = (1, 0)`, `y = (0, 1)` on two coordinates `a, b`. -/
theorem linearIndependent_pair_of_coords {x y : V4} (a b : Fin 2 ⊕ Fin 2) (hxa : x a = 1) (hya : y a = 0)
    (hxb : x b = 0) (hyb : y b = 1) : LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ha := congrFun hst a
  have hb := congrFun hst b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxa, hya, hxb, hyb, mul_one, mul_zero, add_zero,
    zero_add, Pi.zero_apply] at ha hb
  exact ⟨ha, hb⟩

/-- `z ∉ span(x, y)` when `x = (1, 0)`, `y = (0, 1)` on coordinates `a, b`, `z_a = z_b = 0` and `z_c ≠ 0`: the
coordinates `a, b` force both coefficients to vanish. -/
theorem not_mem_span_pair_of_coords {x y z : V4} (a b c : Fin 2 ⊕ Fin 2) (hxa : x a = 1) (hya : y a = 0)
    (hxb : x b = 0) (hyb : y b = 1) (hza : z a = 0) (hzb : z b = 0) (hzc : z c ≠ 0) :
    z ∉ span ℝ (Set.range ![x, y]) := by
  intro hz
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  rw [Fin.sum_univ_two] at hs
  have ha := congrFun hs a
  have hb := congrFun hs b
  have hc := congrFun hs c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hxa, hya, hza, hxb, hyb, hzb, mul_one, mul_zero, add_zero, zero_add] at ha hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ha, hb, zero_mul, add_zero] at hc
  exact hzc hc.symm

section Instances

local notation "e₁" => e4 (Sum.inl 0)
local notation "e₂" => e4 (Sum.inl 1)
local notation "e₃" => e4 (Sum.inr 0)
local notation "e₄" => e4 (Sum.inr 1)

/-- `N(e₁ + e₄) = e₂` lies outside `span(e₁ + e₄, e₃ − e₂)`: the graph `Γ_i` is never preserved. -/
theorem e₂_not_mem_span_graph : e₂ ∉ span ℝ (Set.range ![e₁ + e₄, e₃ - e₂]) :=
  not_mem_span_pair_of_coords (.inl 0) (.inr 0) (.inl 1) (by simp [e4]) (by simp [e4]) (by simp [e4])
    (by simp [e4]) (by simp [e4]) (by simp [e4]) (by simp [e4])

theorem linearIndependent_graph : LinearIndependent ℝ ![e₁ + e₄, e₃ - e₂] :=
  linearIndependent_pair_of_coords (.inl 0) (.inr 0) (by simp [e4]) (by simp [e4]) (by simp [e4])
    (by simp [e4])

theorem linearIndependent_diag : LinearIndependent ℝ ![e₁ + e₂, e₃ + e₄] :=
  linearIndependent_pair_of_coords (.inl 0) (.inr 0) (by simp [e4]) (by simp [e4]) (by simp [e4])
    (by simp [e4])

/-- **Pinch A (the second factor): the block curves `E × 0` and `0 × E` keep their classes.** -/
theorem pinchA_blocks :
    ExteriorAlgebra.map (1 + pinchA) (ιMulti ℝ 2 ![e₁, e₃]) = ιMulti ℝ 2 ![e₁, e₃] ∧
    ExteriorAlgebra.map (1 + pinchA) (ιMulti ℝ 2 ![e₂, e₄]) = ιMulti ℝ 2 ![e₂, e₄] := by
  refine ⟨map_ιMulti_of_mapsTo pinchA_sq (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
    map_ιMulti_of_mapsTo pinchA_sq (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · have : pinchA (![e₁, e₃] 0) = 0 := by simp [pinchA_apply, e4]
    rw [this]; exact zero_mem _
  · have : pinchA (![e₁, e₃] 1) = 0 := by simp [pinchA_apply, e4]
    rw [this]; exact zero_mem _
  · have : pinchA (![e₂, e₄] 0) = 0 := by simp [pinchA_apply, e4]
    rw [this]; exact zero_mem _
  · have : pinchA (![e₂, e₄] 1) = ![e₂, e₄] 0 := by simp [pinchA_apply, e4]
    rw [this]; exact subset_span ⟨0, rfl⟩

/-- **Pinch A: the diagonal `Δ` and the graph `Γ_i` do not keep their classes.** -/
theorem pinchA_graphs :
    ExteriorAlgebra.map (1 + pinchA) (ιMulti ℝ 2 ![e₁ + e₂, e₃ + e₄]) ≠ ιMulti ℝ 2 ![e₁ + e₂, e₃ + e₄] ∧
    ExteriorAlgebra.map (1 + pinchA) (ιMulti ℝ 2 ![e₁ + e₄, e₃ - e₂]) ≠ ιMulti ℝ 2 ![e₁ + e₄, e₃ - e₂] := by
  constructor
  · intro h
    have hm := mapsTo_of_map_ιMulti linearIndependent_diag h 1
    have hz : pinchA (![e₁ + e₂, e₃ + e₄] 1) = e₂ := by
      simp [pinchA_apply, e4]
    rw [hz] at hm
    exact not_mem_span_pair_of_coords (.inl 0) (.inr 0) (.inl 1) (by simp [e4]) (by simp [e4])
      (by simp [e4]) (by simp [e4]) (by simp [e4]) (by simp [e4]) (by simp [e4]) hm
  · intro h
    have hm := mapsTo_of_map_ιMulti linearIndependent_graph h 0
    have hz : pinchA (![e₁ + e₄, e₃ - e₂] 0) = e₂ := by
      simp [pinchA_apply, e4]
    rw [hz] at hm
    exact e₂_not_mem_span_graph hm

/-- **Pinch B (both factors together): the blocks and the diagonal `Δ` keep their classes.** -/
theorem pinchB_blocks_diag :
    ExteriorAlgebra.map (1 + pinchB) (ιMulti ℝ 2 ![e₁, e₃]) = ιMulti ℝ 2 ![e₁, e₃] ∧
    ExteriorAlgebra.map (1 + pinchB) (ιMulti ℝ 2 ![e₂, e₄]) = ιMulti ℝ 2 ![e₂, e₄] ∧
    ExteriorAlgebra.map (1 + pinchB) (ιMulti ℝ 2 ![e₁ + e₂, e₃ + e₄]) = ιMulti ℝ 2 ![e₁ + e₂, e₃ + e₄] := by
  refine ⟨map_ιMulti_of_mapsTo pinchB_sq (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
    map_ιMulti_of_mapsTo pinchB_sq (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
    map_ιMulti_of_mapsTo pinchB_sq (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · have : pinchB (![e₁, e₃] 0) = 0 := by simp [pinchB_apply, e4]
    rw [this]; exact zero_mem _
  · have : pinchB (![e₁, e₃] 1) = ![e₁, e₃] 0 := by simp [pinchB_apply, e4]
    rw [this]; exact subset_span ⟨0, rfl⟩
  · have : pinchB (![e₂, e₄] 0) = 0 := by simp [pinchB_apply, e4]
    rw [this]; exact zero_mem _
  · have : pinchB (![e₂, e₄] 1) = ![e₂, e₄] 0 := by simp [pinchB_apply, e4]
    rw [this]; exact subset_span ⟨0, rfl⟩
  · have : pinchB (![e₁ + e₂, e₃ + e₄] 0) = 0 := by simp [pinchB_apply, e4]
    rw [this]; exact zero_mem _
  · have : pinchB (![e₁ + e₂, e₃ + e₄] 1) = ![e₁ + e₂, e₃ + e₄] 0 := by
      simp [pinchB_apply, e4]
    rw [this]; exact subset_span ⟨0, rfl⟩

/-- **Pinch B: the graph `Γ_i` does not keep its class.** -/
theorem pinchB_graph :
    ExteriorAlgebra.map (1 + pinchB) (ιMulti ℝ 2 ![e₁ + e₄, e₃ - e₂]) ≠ ιMulti ℝ 2 ![e₁ + e₄, e₃ - e₂] := by
  intro h
  have hm := mapsTo_of_map_ιMulti linearIndependent_graph h 0
  have hz : pinchB (![e₁ + e₄, e₃ - e₂] 0) = e₂ := by
    simp [pinchB_apply, e4]
  rw [hz] at hm
  exact e₂_not_mem_span_graph hm

/-- **The polarisation `θ = [E × 0] + [0 × E]` is fixed by both pinches.** -/
theorem theta_fixed :
    ExteriorAlgebra.map (1 + pinchA) (ιMulti ℝ 2 ![e₁, e₃] + ιMulti ℝ 2 ![e₂, e₄]) =
      ιMulti ℝ 2 ![e₁, e₃] + ιMulti ℝ 2 ![e₂, e₄] ∧
    ExteriorAlgebra.map (1 + pinchB) (ιMulti ℝ 2 ![e₁, e₃] + ιMulti ℝ 2 ![e₂, e₄]) =
      ιMulti ℝ 2 ![e₁, e₃] + ιMulti ℝ 2 ![e₂, e₄] := by
  refine ⟨?_, ?_⟩
  · rw [map_add, pinchA_blocks.1, pinchA_blocks.2]
  · rw [map_add, pinchB_blocks_diag.1, pinchB_blocks_diag.2.1]

end Instances

end TauTrack.CyclesOnTori
