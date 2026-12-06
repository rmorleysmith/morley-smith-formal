module

public import TauTrack.WeilClasses.SpinorModule
public import TauTrack.CyclesOnTori.MinimalClass
import Mathlib.Tactic

/-!
# The pure spinor `exp(ω)`, its annihilator, the `K`-structure, and `Λ^{2n}W = Ωⁿ/n!`

The linear algebra of Markman's construction (the unpublished plan of S48; `scripts/numerics/markman_spinors.py`), over any
commutative ring `R` and for every `n`. `M = H¹(X)`, `M* = H¹(X̂)`, `ΛM = H*(X)` is the spinor module of
`WeilClasses/SpinorModule.lean`, and `V = M* × M`.

**The pure spinor.** For a list of pairs `(a_i, b_i)` of vectors of `M`, `ω = Σ a_i ∧ b_i` and
`expWedge = ∏ (1 + a_i ∧ b_i) = exp(ω)`.

* `contractLeft_expWedge`: `δ ⌟ exp(ω) = (δ ⌟ ω) ∧ exp(ω)`, with `δ ⌟ ω = Σ δ(a_i) b_i − δ(b_i) a_i` (`contrMap`).
* `spinorGen_expWedge`: **`exp(ω)` is killed by `(δ, −δ ⌟ ω)` for every `δ ∈ M*`.**
* `dual_contrMap_swap`, `dualProd_graph_expWedge`: the graph `W = {(δ, −δ ⌟ ω)}` is isotropic.
* `spinorGen_expWedge_scale`: with `t·ω` in place of `ω`: `exp(tω)` is killed by `(δ, −t·(δ ⌟ ω))`. For `t² = −d` and
  `ω = Θ` this is Markman's `exp(√−d·Θ)`.
* `spinorGen_expTheta`: for `Θ = Σ x_i ∧ y_i` with dual vectors `∂x_j`, `∂y_j`: `exp(tΘ)` is killed by `∂x_j − t·y_j` and
  `∂y_j + t·x_j`.

**The `K`-structure.** For `f : M* → M` skew and invertible (`f = (· ⌟ Θ)`), `η(δ, x) = (−f⁻¹x, d·fδ)`:

* `etaMap_etaMap`: `η² = −d`.
* `dualProd_etaMap`: the pairing scales by `d`.
* `etaMap_graph`: if `t² = −d`, `η = t` on the graph `{(δ, −t·fδ)}`.

**The top power.** In any exterior algebra `ΛV`:

* `wedgePair_commute`, `wedgePair_mul_self`: products of two vectors commute and square to zero.
* `sum_wedgePair_pow`: **`(Σ_{i<n} a_i ∧ b_i)ⁿ = n!·(a₁ ∧ b₁ ∧ ⋯ ∧ a_n ∧ b_n)`** (from S46's divided powers, in the
  commutative subalgebra the terms generate).
* `wedge_graph`: `(p − t·s) ∧ (q + t·r) = p ∧ q + t·(p ∧ r + q ∧ s) + t²·(r ∧ s)`.
* `weil_top`: **`(B + t·π + t²·A)ⁿ = n!·∏_i (p_i − t·s_i) ∧ (q_i + t·r_i)`**, with `B = Σ p_i ∧ q_i`,
  `π = Σ (p_i ∧ r_i + q_i ∧ s_i)`, `A = Σ r_i ∧ s_i`. With `p, q` the dual basis and `r, s` a symplectic basis, and
  `t² = −d`: `Ω = B − dA + tπ` and `Λ^{2n}W = Ωⁿ/n!`. Its real and imaginary parts are the Weil classes of `X × X̂`.

Not here: the spinor square `T(ℓ, ℓ) = 4ⁿΩⁿ/n!` (`[script]`, `n ≤ 3`).

S48 stage 6(b) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open ExteriorAlgebra

namespace TauTrack.WeilClasses

open scoped IsMulCommutative

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

local notation:70 δ " ⌟ " s:71 => (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm _ _)) δ) s

/-! ### The pure spinor `exp(ω)` -/

/-- `exp(ω) = ∏ (1 + a_i ∧ b_i)` for `ω = Σ a_i ∧ b_i`, given as a list of pairs. -/
def expWedge : List (M × M) → ExteriorAlgebra R M
  | [] => 1
  | p :: l => (1 + ι R p.1 * ι R p.2) * expWedge l

@[simp]
theorem expWedge_nil : expWedge R ([] : List (M × M)) = 1 :=
  rfl

theorem expWedge_cons (a b : M) (l : List (M × M)) :
    expWedge R ((a, b) :: l) = (1 + ι R a * ι R b) * expWedge R l :=
  rfl

/-- `δ ↦ δ ⌟ ω = Σ δ(a_i) b_i − δ(b_i) a_i`, a linear map `M* → M`. -/
def contrMap : List (M × M) → (Module.Dual R M →ₗ[R] M)
  | [] => 0
  | p :: l => (Module.Dual.eval R M p.1).smulRight p.2 - (Module.Dual.eval R M p.2).smulRight p.1 +
      contrMap l

@[simp]
theorem contrMap_nil : contrMap R ([] : List (M × M)) = 0 :=
  rfl

theorem contrMap_cons_apply (a b : M) (l : List (M × M)) (δ : Module.Dual R M) :
    contrMap R ((a, b) :: l) δ = δ a • b - δ b • a + contrMap R l δ :=
  rfl

variable {R}

/-- Three vectors: `z ∧ (x ∧ y) = (x ∧ y) ∧ z`. -/
theorem ι_mul_ι_mul_comm (x y z : M) : ι R z * (ι R x * ι R y) = ι R x * ι R y * ι R z := by
  have hzx : ι R z * ι R x = -(ι R x * ι R z) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap z x)
  have hzy : ι R z * ι R y = -(ι R y * ι R z) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap z y)
  rw [← mul_assoc, hzx, neg_mul, mul_assoc, hzy, mul_neg, neg_neg, mul_assoc]

/-- **`δ ⌟ exp(ω) = (δ ⌟ ω) ∧ exp(ω)`.** -/
theorem contractLeft_expWedge (δ : Module.Dual R M) (l : List (M × M)) :
    δ ⌟ (expWedge R l) = ι R (contrMap R l δ) * expWedge R l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [expWedge_cons, contrMap_cons_apply]
    have haa : ι R a * ι R a = 0 := ι_sq_zero a
    have hbb : ι R b * ι R b = 0 := ι_sq_zero b
    have hba : ι R b * ι R a = -(ι R a * ι R b) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap b a)
    generalize expWedge R l = s at ih ⊢
    generalize contrMap R l δ = m at ih ⊢
    have T1 : ι R b * (ι R a * (ι R b * s)) = 0 := by
      rw [← mul_assoc (ι R b) (ι R a), hba, neg_mul, mul_assoc, ← mul_assoc (ι R b) (ι R b), hbb,
        zero_mul, mul_zero, neg_zero]
    have T2 : ι R a * (ι R a * (ι R b * s)) = 0 := by rw [← mul_assoc, haa, zero_mul]
    have T3 : ι R m * (ι R a * (ι R b * s)) = ι R a * (ι R b * (ι R m * s)) := by
      calc ι R m * (ι R a * (ι R b * s)) = ι R m * (ι R a * ι R b) * s := by simp only [mul_assoc]
        _ = ι R a * ι R b * ι R m * s := by rw [ι_mul_ι_mul_comm]
        _ = ι R a * (ι R b * (ι R m * s)) := by simp only [mul_assoc]
    rw [add_mul, one_mul, map_add, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, ih]
    simp only [map_add, map_sub, map_smul, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
      mul_smul_comm, T1, T2, T3, smul_zero]
    module

/-- **The pure spinor `exp(ω)` is killed by `(δ, −δ ⌟ ω)`**, for every `δ ∈ M*`. -/
theorem spinorGen_expWedge (δ : Module.Dual R M) (l : List (M × M)) :
    spinorGen (δ, -(contrMap R l δ)) (expWedge R l) = 0 := by
  rw [spinorGen_apply]
  dsimp only
  rw [contractLeft_expWedge, map_neg, neg_mul, neg_add_cancel]

/-- `δ ↦ δ ⌟ ω` is skew: `δ(δ′ ⌟ ω) = −δ′(δ ⌟ ω)`. -/
theorem dual_contrMap_swap (δ δ' : Module.Dual R M) (l : List (M × M)) :
    δ (contrMap R l δ') = -(δ' (contrMap R l δ)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [contrMap_cons_apply, map_add, map_sub, map_smul, smul_eq_mul, ih]
    ring

theorem dual_contrMap_self (δ : Module.Dual R M) (l : List (M × M)) : δ (contrMap R l δ) = 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [contrMap_cons_apply, map_add, map_sub, map_smul, smul_eq_mul, ih]
    ring

/-- **The graph `W = {(δ, −δ ⌟ ω)}` is isotropic** for the hyperbolic form. -/
theorem dualProd_graph_expWedge (δ : Module.Dual R M) (l : List (M × M)) :
    QuadraticForm.dualProd R M (δ, -(contrMap R l δ)) = 0 := by
  simp [QuadraticForm.dualProd_apply, dual_contrMap_self]

/-- The list of `ω` scaled by `t`: `(t·a_i, b_i)`. -/
def scaleList (t : R) (l : List (M × M)) : List (M × M) :=
  l.map fun p => (t • p.1, p.2)

theorem scaleList_cons (t : R) (a b : M) (l : List (M × M)) :
    scaleList t ((a, b) :: l) = (t • a, b) :: scaleList t l :=
  rfl

theorem contrMap_scaleList_apply (t : R) (l : List (M × M)) (δ : Module.Dual R M) :
    contrMap R (scaleList t l) δ = t • contrMap R l δ := by
  induction l with
  | nil => simp [scaleList]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [scaleList_cons, contrMap_cons_apply, contrMap_cons_apply, ih, map_smul, smul_eq_mul]
    module

/-- **`exp(t·ω)` is killed by `(δ, −t·(δ ⌟ ω))`.** For `t² = −d`, `ω = Θ`: the pure spinor `exp(√−d·Θ)` and its
maximal isotropic subspace. -/
theorem spinorGen_expWedge_scale (t : R) (δ : Module.Dual R M) (l : List (M × M)) :
    spinorGen (δ, -(t • contrMap R l δ)) (expWedge R (scaleList t l)) = 0 := by
  rw [← contrMap_scaleList_apply]
  exact spinorGen_expWedge δ _

/-! ### A symplectic basis: the vectors `∂x_j − t·y_j`, `∂y_j + t·x_j` -/

/-- For `ω = Σ x_i ∧ y_i`: `δ ⌟ ω = Σ δ(x_i) y_i − δ(y_i) x_i`. -/
theorem contrMap_ofFn_apply {n : ℕ} (x y : Fin n → M) (δ : Module.Dual R M) :
    contrMap R (List.ofFn fun i => (x i, y i)) δ = ∑ i, (δ (x i) • y i - δ (y i) • x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, contrMap_cons_apply, ih, Fin.sum_univ_succ]

/-- **With `Θ = Σ x_i ∧ y_i` and dual vectors `∂x_j`, `∂y_j`: `exp(tΘ)` is killed by `∂x_j − t·y_j` and by
`∂y_j + t·x_j`.** These are the vectors `p_j − t·s_j`, `q_j + t·r_j` of `weil_top`. -/
theorem spinorGen_expTheta {n : ℕ} (t : R) (x y : Fin n → M) (dx dy : Fin n → Module.Dual R M)
    (hxx : ∀ i j, dx j (x i) = if i = j then 1 else 0) (hxy : ∀ i j, dx j (y i) = 0)
    (hyx : ∀ i j, dy j (x i) = 0) (hyy : ∀ i j, dy j (y i) = if i = j then 1 else 0) (j : Fin n) :
    spinorGen (dx j, -(t • y j)) (expWedge R (scaleList t (List.ofFn fun i => (x i, y i)))) = 0 ∧
      spinorGen (dy j, t • x j) (expWedge R (scaleList t (List.ofFn fun i => (x i, y i)))) = 0 := by
  have h1 : contrMap R (List.ofFn fun i => (x i, y i)) (dx j) = y j := by
    rw [contrMap_ofFn_apply]
    simp [hxx, hxy]
  have h2 : contrMap R (List.ofFn fun i => (x i, y i)) (dy j) = -x j := by
    rw [contrMap_ofFn_apply]
    simp [hyx, hyy]
  constructor
  · have h := spinorGen_expWedge_scale t (dx j) (List.ofFn fun i => (x i, y i))
    rwa [h1] at h
  · have h := spinorGen_expWedge_scale t (dy j) (List.ofFn fun i => (x i, y i))
    rwa [h2, smul_neg, neg_neg] at h

/-! ### The `K`-structure -/

/-- `η(δ, x) = (−g x, d·f δ)`: the action of `√−d` on `V = M* × M`, for `f : M* → M` with inverse `g`. -/
def etaMap (d : R) (f : Module.Dual R M →ₗ[R] M) (g : M →ₗ[R] Module.Dual R M) :
    (Module.Dual R M × M) →ₗ[R] (Module.Dual R M × M) :=
  LinearMap.prod (-(g ∘ₗ LinearMap.snd R (Module.Dual R M) M))
    (d • (f ∘ₗ LinearMap.fst R (Module.Dual R M) M))

@[simp]
theorem etaMap_apply (d : R) (f : Module.Dual R M →ₗ[R] M) (g : M →ₗ[R] Module.Dual R M)
    (p : Module.Dual R M × M) : etaMap d f g p = (-(g p.2), d • f p.1) :=
  rfl

variable {d : R} {f : Module.Dual R M →ₗ[R] M} {g : M →ₗ[R] Module.Dual R M}

/-- **`η² = −d`.** -/
theorem etaMap_etaMap (hfg : ∀ x, f (g x) = x) (hgf : ∀ δ, g (f δ) = δ) (p : Module.Dual R M × M) :
    etaMap d f g (etaMap d f g p) = -(d • p) := by
  refine Prod.ext ?_ ?_
  · simp [hgf]
  · simp [hfg]

/-- **The pairing scales by `d`**: `Q(ηv) = d·Q(v)`, when `f` is skew. -/
theorem dualProd_etaMap (hfg : ∀ x, f (g x) = x) (hskew : ∀ δ δ' : Module.Dual R M, δ (f δ') = -(δ' (f δ)))
    (p : Module.Dual R M × M) :
    QuadraticForm.dualProd R M (etaMap d f g p) = d * QuadraticForm.dualProd R M p := by
  simp only [QuadraticForm.dualProd_apply, etaMap_apply, LinearMap.neg_apply, map_smul, smul_eq_mul,
    hskew (g p.2) p.1, hfg]
  ring

/-- **`η = t` on the graph `{(δ, −t·fδ)}`**, when `t² = −d`: the graph is the `√−d`-eigenspace `W`. -/
theorem etaMap_graph (hgf : ∀ δ, g (f δ) = δ) {t : R} (ht : t * t = -d) (δ : Module.Dual R M) :
    etaMap d f g (δ, -(t • f δ)) = t • (δ, -(t • f δ)) := by
  refine Prod.ext ?_ ?_
  · simp [hgf]
  · simp only [etaMap_apply, Prod.smul_snd, smul_neg, smul_smul, ht, neg_smul, neg_neg]

/-! ### The top power: `Λ^{2n}W = Ωⁿ/n!` -/

section Top

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Products of two vectors commute in the exterior algebra. -/
theorem wedgePair_commute (a b c e : V) : Commute (ι R a * ι R b) (ι R c * ι R e) := by
  unfold Commute SemiconjBy
  calc ι R a * ι R b * (ι R c * ι R e) = ι R a * ι R b * ι R c * ι R e := by rw [← mul_assoc]
    _ = ι R c * (ι R a * ι R b) * ι R e := by rw [ι_mul_ι_mul_comm a b c]
    _ = ι R c * (ι R a * ι R b * ι R e) := by rw [mul_assoc]
    _ = ι R c * (ι R e * (ι R a * ι R b)) := by rw [ι_mul_ι_mul_comm a b e]
    _ = ι R c * ι R e * (ι R a * ι R b) := by rw [mul_assoc]

/-- A product of two vectors squares to zero. -/
theorem wedgePair_mul_self (a b : V) : ι R a * ι R b * (ι R a * ι R b) = 0 := by
  have hba : ι R b * ι R a = -(ι R a * ι R b) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap b a)
  have haa : ι R a * ι R a = 0 := ι_sq_zero a
  calc ι R a * ι R b * (ι R a * ι R b) = ι R a * (ι R b * ι R a) * ι R b := by simp only [mul_assoc]
    _ = -(ι R a * ι R a * ι R b * ι R b) := by rw [hba]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by rw [haa, zero_mul, zero_mul, neg_zero]

/-- **`(Σ_{i<n} a_i ∧ b_i)ⁿ = n!·(a₁ ∧ b₁ ∧ ⋯ ∧ a_n ∧ b_n)`.** -/
theorem sum_wedgePair_pow {n : ℕ} (a b : Fin n → V) :
    (∑ i, ι R (a i) * ι R (b i)) ^ n =
      (n.factorial : ExteriorAlgebra R V) * (List.ofFn fun i => ι R (a i) * ι R (b i)).prod := by
  classical
  let ν : Fin n → ExteriorAlgebra R V := fun i => ι R (a i) * ι R (b i)
  have hcomm : (Set.range ν).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact wedgePair_commute _ _ _ _
  have hA : IsMulCommutative (Algebra.adjoin R (Set.range ν)) := Algebra.isMulCommutative_adjoin R hcomm
  let ν' : Fin n → Algebra.adjoin R (Set.range ν) := fun i => ⟨ν i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hsq : ∀ i ∈ (Finset.univ : Finset (Fin n)), ν' i ^ 2 = 0 := by
    intro i _
    apply Subtype.ext
    simp only [ν', sq, ZeroMemClass.coe_zero]
    exact wedgePair_mul_self _ _
  have h := TauTrack.CyclesOnTori.pow_sum_eq_factorial_mul_prod (Finset.univ : Finset (Fin n)) ν' hsq
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h2 := congrArg (Algebra.adjoin R (Set.range ν)).val h
  have hprod : (Algebra.adjoin R (Set.range ν)).val (∏ i, ν' i) = (List.ofFn ν).prod := by
    rw [← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  simp only [map_pow, map_sum, map_mul, map_natCast, hprod] at h2
  exact h2

/-- `(p − t·s) ∧ (q + t·r) = p ∧ q + t·(p ∧ r + q ∧ s) + t²·(r ∧ s)`. -/
theorem wedge_graph (t : R) (p q r s : V) :
    ι R (p - t • s) * ι R (q + t • r) =
      ι R p * ι R q + t • (ι R p * ι R r + ι R q * ι R s) + (t * t) • (ι R r * ι R s) := by
  have hsq : ι R s * ι R q = -(ι R q * ι R s) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap s q)
  have hsr : ι R s * ι R r = -(ι R r * ι R s) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap s r)
  simp only [map_sub, map_add, map_smul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsq, hsr,
    smul_neg]
  module

/-- **`Ωⁿ = n!·Λ^{2n}W`**, with `Ω = B + t·π + t²·A` and `W` spanned by `p_i − t·s_i`, `q_i + t·r_i`. -/
theorem weil_top (t : R) {n : ℕ} (p q r s : Fin n → V) :
    (∑ i, ι R (p i) * ι R (q i) + t • ∑ i, (ι R (p i) * ι R (r i) + ι R (q i) * ι R (s i)) +
        (t * t) • ∑ i, ι R (r i) * ι R (s i)) ^ n =
      (n.factorial : ExteriorAlgebra R V) *
        (List.ofFn fun i => ι R (p i - t • s i) * ι R (q i + t • r i)).prod := by
  rw [← sum_wedgePair_pow]
  congr 1
  simp only [wedge_graph, Finset.sum_add_distrib, Finset.smul_sum, smul_add]

end Top

end TauTrack.WeilClasses
