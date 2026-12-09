module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Matrix.Basis

/-!
# Ribet's lemma by the lattice walk

Lattice walks (`docs/LATTICE-WALKS.md` §4, `docs/PROOF-OUTLINES.md`). Let `O` be a discrete valuation ring with
uniformiser `ϖ` and residue field `k`, `G` a monoid and `ρ : G →* M₂(O)` with upper-triangular
reduction, `ρ̄ = (ā b̄; 0 d̄)`. If `ρ(G)` spans `E₀₁` over the fraction field (true when
`K[ρ(G)] = M₂(K)`), some `G`-stable lattice has reduction a **non-split** extension with the same
diagonal: Ribet's lemma (Invent. Math. 34 (1976), Prop. 2.1), here without his hypothesis
`ā ≠ d̄`, as in Bellaïche's generalisation (Rend. Sem. Mat. Univ. Padova 109 (2003)), and without
any topology or completeness. TauCeti's `TauCeti.exists_stable_lattice_nonsplit_reduction` is
Ribet's form (distinct characters, compact `G`, henselian `O`), proved by Hensel's lemma at an
element where the characters differ.

The route here is a walk along the lattices `P_{n,Y}O²`, `P_{n,Y} = (ϖⁿ Y; 0 1)`, tracked by one
quadratic per group element:

* `defect Y M = M₀₁ + Y(M₀₀ − M₁₁) − M₁₀Y²`: the line `(Y, 1)` is `M`-stable iff it vanishes; it is
  `O`-linear in `M`.
* `Good ρ ϖ n Y`: `ϖⁿ ∣ defect Y (ρ g)` for every `g`. Then `walkRep` is `ρ` on the lattice
  `P_{n,Y}O²` (`conj_walkRep`: `ρ g · P = P · walkRep g`), with entries
  `(a − Yc, Q/ϖⁿ; ϖⁿc, cY + d)`.
* `good_succ`: if the reduction at depth `n` is split, `β̄ = x̄(d̄ − ā)`, then `Y + ϖⁿx` is good at
  depth `n + 1`.
* `pow_dvd_of_good`: if `Y` is good at depth `n`, then `ϖⁿ` divides `defect Y` on the whole `O`-span
  of `ρ(G)`, so `ϖⁿ ∣ b` when `b • E₀₁` lies in it.
* `ribet_lemma`: hence the walk stops at a non-split lattice, with diagonal `ā, d̄`.
* `ribet_lemma_swap`: the other order, diagonal `d̄, ā`, from `b • E₁₀` in the span.
* `ribet_lemma_both`: both orders, when the span has full rank.
* `exists_smul_mem_span_of_span_eq_top`, `ribet_lemma_of_span_eq_top`: the full-rank hypothesis
  follows from `K[ρ(G)] = M₂(K)` (clearing denominators), so both orders hold for `ρ ⊗ K`
  absolutely irreducible.
* `exists_triangular`, `ribet_lemma_of_stable_line`: the usual hypothesis. If `ρ̄` fixes a line with
  character `χ`, a change of basis in `GL₂(O)` makes it triangular, and both non-split orders
  follow: `χ` as sub, and `χ` as quotient.
* `resSplit_iff`: `ResSplit σ` says the reduced matrices share an eigenvector `(x̄, 1)` off `k e₀`;
  so "not split" means `k e₀` is the only stable line of the reduction.
* `iwahori`, `principal`: witnesses. The Iwahori monoid `{M : ϖ ∣ M₁₀}` and the principal congruence
  monoid `{M ≡ 1 (mod ϖ)}` satisfy every hypothesis. In the second both residual characters are
  trivial, which Ribet's form excludes; `principal_ribet` is the resulting non-split extension of
  `1` by `1`.
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.RibetWalk

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type*} [Monoid G]

local notation "M₂" => Matrix (Fin 2) (Fin 2) O

/-! ## Matrices with nonzero determinant cancel -/

omit [IsDiscreteValuationRing O] in
theorem cancel_left {P X Y : M₂} (hP : P.det ≠ 0) (h : P * X = P * Y) : X = Y := by
  have h' := congrArg (P.adjugate * ·) h
  simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h'
  ext i j
  have := congrFun (congrFun h' i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hP this

/-- A function `f` with `ρ g · P = P · f g` and `det P ≠ 0` is multiplicative: it is `ρ` on the
lattice `P O²`. -/
def conjHom (ρ : G →* M₂) {P : M₂} (hP : P.det ≠ 0) (f : G → M₂)
    (hf : ∀ g, ρ g * P = P * f g) : G →* M₂ where
  toFun := f
  map_one' := cancel_left hP (by rw [← hf, map_one, Matrix.one_mul, Matrix.mul_one])
  map_mul' g h := cancel_left hP <| by
    rw [← hf, map_mul, Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]

omit [IsDiscreteValuationRing O] in
@[simp]
theorem conjHom_apply (ρ : G →* M₂) {P : M₂} (hP : P.det ≠ 0) (f : G → M₂)
    (hf : ∀ g, ρ g * P = P * f g) (g : G) : conjHom ρ hP f hf g = f g := rfl

/-! ## The defect quadratic -/

/-- `Q_M(Y) = M₀₁ + Y(M₀₀ − M₁₁) − M₁₀Y²`, linear in `M`. -/
def defect (Y : O) : M₂ →ₗ[O] O where
  toFun M := M 0 1 + Y * (M 0 0 - M 1 1) - M 1 0 * Y ^ 2
  map_add' M N := by simp only [Matrix.add_apply]; ring
  map_smul' r M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem defect_apply (Y : O) (M : M₂) :
    defect Y M = M 0 1 + Y * (M 0 0 - M 1 1) - M 1 0 * Y ^ 2 := rfl

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The line through `(Y, 1)` is `M`-stable exactly when `Q_M(Y) = 0`. -/
theorem defect_eq_zero_iff (Y : O) (M : M₂) :
    defect Y M = 0 ↔ ∃ t : O, M *ᵥ ![Y, 1] = t • ![Y, 1] := by
  rw [defect_apply]
  constructor
  · intro h
    refine ⟨M 1 0 * Y + M 1 1, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination h
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    linear_combination h0 - Y * h1

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem defect_single (Y : O) : defect Y (single (0 : Fin 2) (1 : Fin 2) (1 : O)) = 1 := by
  simp [defect_apply, single]

/-! ## The walk -/

/-- `Y` is good at depth `n`: `ϖⁿ ∣ Q_g(Y)` for every `g`, so that the lattice spanned by `ϖⁿe₀`
and `Ye₀ + e₁` is stable. -/
def Good (ρ : G →* M₂) (ϖ : O) (n : ℕ) (Y : O) : Prop := ∀ g, ϖ ^ n ∣ defect Y (ρ g)

/-- The lattice matrix `P_{n,Y} = (ϖⁿ Y; 0 1)`. -/
def latMat (ϖ : O) (n : ℕ) (Y : O) : M₂ := !![ϖ ^ n, Y; 0, 1]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_latMat (n : ℕ) (Y : O) : (latMat ϖ n Y).det = ϖ ^ n := by
  simp [latMat, det_fin_two_of]

/-- The entries of `ρ` on the lattice `P_{n,Y}O²`. -/
noncomputable def walkFun (ρ : G →* M₂) (n : ℕ) (Y : O) (hY : Good ρ ϖ n Y) (g : G) : M₂ :=
  !![ρ g 0 0 - Y * ρ g 1 0, (hY g).choose; ϖ ^ n * ρ g 1 0, ρ g 1 0 * Y + ρ g 1 1]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem conj_walkFun (ρ : G →* M₂) (n : ℕ) (Y : O) (hY : Good ρ ϖ n Y) (g : G) :
    ρ g * latMat ϖ n Y = latMat ϖ n Y * walkFun ρ n Y hY g := by
  have hc : ρ g 0 1 + Y * (ρ g 0 0 - ρ g 1 1) - ρ g 1 0 * Y ^ 2 = ϖ ^ n * (hY g).choose :=
    (hY g).choose_spec
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkFun, latMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hc

/-- **`ρ` on the lattice `P_{n,Y}O²`.** -/
noncomputable def walkRep (hϖ : Irreducible ϖ) (ρ : G →* M₂) (n : ℕ) (Y : O)
    (hY : Good ρ ϖ n Y) : G →* M₂ :=
  conjHom ρ (by rw [det_latMat]; exact pow_ne_zero n hϖ.ne_zero) (walkFun ρ n Y hY)
    (conj_walkFun ρ n Y hY)

omit [IsDiscreteValuationRing O] in
theorem conj_walkRep (hϖ : Irreducible ϖ) (ρ : G →* M₂) (n : ℕ) (Y : O) (hY : Good ρ ϖ n Y)
    (g : G) : ρ g * latMat ϖ n Y = latMat ϖ n Y * walkRep hϖ ρ n Y hY g :=
  conj_walkFun ρ n Y hY g

/-- The reduction of `σ` is a split extension: `β̄ = x̄(d̄ − ā)` for one `x̄ ∈ k`, equivalently
(conjugating by `(1 x̄; 0 1)`) the line `(x̄, 1)` is a stable complement of the line `e₀`. -/
def ResSplit (σ : G →* M₂) : Prop :=
  ∃ x : ResidueField O, ∀ g,
    residue O (σ g 0 1) = x * (residue O (σ g 1 1) - residue O (σ g 0 0))

theorem residue_eq_zero_of_dvd (hϖ : Irreducible ϖ) {x : O} (h : ϖ ∣ x) : residue O x = 0 := by
  rw [residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  exact Ideal.mem_span_singleton.mpr h

theorem dvd_of_residue_eq_zero (hϖ : Irreducible ϖ) {x : O} (h : residue O x = 0) : ϖ ∣ x := by
  rw [residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ] at h
  exact Ideal.mem_span_singleton.mp h

/-- **Split, read in `k²`.** For `σ` with upper-triangular reduction, `ResSplit σ` says exactly that
the reduced matrices have a common eigenvector `(x̄, 1)` off the line `k e₀`. So `¬ ResSplit σ` says
that `k e₀` is the only line of `k²` stable under the reduction: the extension does not split. -/
theorem resSplit_iff (hϖ : Irreducible ϖ) (σ : G →* M₂) (hc : ∀ g, ϖ ∣ σ g 1 0) :
    ResSplit σ ↔ ∃ x : ResidueField O, ∀ g, ∃ t : ResidueField O,
      (σ g).map (residue O) *ᵥ ![x, 1] = t • ![x, 1] := by
  unfold ResSplit
  refine exists_congr fun x => forall_congr' fun g => ?_
  rw [← defect_eq_zero_iff, defect_apply]
  simp only [Matrix.map_apply, residue_eq_zero_of_dvd hϖ (hc g)]
  constructor <;> intro h <;> linear_combination h

/-- **One step deeper.** If the reduction at depth `n` splits, `Y + ϖⁿx` is good at depth `n + 1`
for any lift `x` of `x̄`. -/
theorem good_succ (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0) {n : ℕ} {Y : O}
    (hY : Good ρ ϖ n Y) (hs : ResSplit (walkRep hϖ ρ n Y hY)) : ∃ Y', Good ρ ϖ (n + 1) Y' := by
  obtain ⟨x', hx⟩ := hs
  obtain ⟨x, rfl⟩ := residue_surjective x'
  refine ⟨Y + ϖ ^ n * x, fun g => ?_⟩
  have hQ : ρ g 0 1 + Y * (ρ g 0 0 - ρ g 1 1) - ρ g 1 0 * Y ^ 2 = ϖ ^ n * (hY g).choose :=
    (hY g).choose_spec
  have h := hx g
  simp only [walkRep, conjHom_apply, walkFun, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at h
  rw [← map_sub, ← map_mul, ← sub_eq_zero, ← map_sub] at h
  obtain ⟨r, hr⟩ := dvd_of_residue_eq_zero hϖ h
  obtain ⟨c₀, hc₀⟩ := hc g
  refine ⟨r - ϖ ^ n * c₀ * x ^ 2, ?_⟩
  rw [defect_apply]
  linear_combination hQ + ϖ ^ n * hr - ϖ ^ n * ϖ ^ n * x ^ 2 * hc₀

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The walk is bounded by the span.** If `Y` is good at depth `n` and `b • E₀₁` lies in the
`O`-span of `ρ(G)`, then `ϖⁿ ∣ b`. -/
theorem pow_dvd_of_good (ρ : G →* M₂) {n : ℕ} {Y b : O} (hY : Good ρ ϖ n Y)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ϖ ^ n ∣ b := by
  have hle : Submodule.span O (Set.range ρ) ≤
      Submodule.comap (defect Y) (Ideal.span {ϖ ^ n}) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hY g)
  have := hle hspan
  rw [Submodule.mem_comap, LinearMap.map_smul, defect_single, smul_eq_mul, mul_one] at this
  exact Ideal.mem_span_singleton.mp this

/-- A nonzero element is not divisible by every power of `ϖ`. -/
theorem exists_not_pow_dvd (hϖ : Irreducible ϖ) {b : O} (hb : b ≠ 0) : ∃ m, ¬ ϖ ^ m ∣ b := by
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
  refine ⟨k + 1, fun h => hϖ.not_isUnit ?_⟩
  rw [pow_succ, mul_comm (ϖ ^ k)] at h
  exact isUnit_of_dvd_unit ((mul_dvd_mul_iff_right (pow_ne_zero k hϖ.ne_zero)).mp h) u.isUnit

/-- **The walk stops at a non-split lattice.** -/
theorem exists_good_not_split (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ n Y, ∃ hY : Good ρ ϖ n Y, ¬ ResSplit (walkRep hϖ ρ n Y hY) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ n, ∃ Y, Good ρ ϖ n Y := by
    intro n
    induction n with
    | zero => exact ⟨0, fun g => by simp⟩
    | succ n ih =>
      obtain ⟨Y, hY⟩ := ih
      exact good_succ hϖ ρ hc hY (hcon n Y hY)
  obtain ⟨m, hm⟩ := exists_not_pow_dvd hϖ hb
  obtain ⟨Y, hY⟩ := hall m
  exact hm (pow_dvd_of_good ρ hY hspan)

/-! ## Ribet's lemma -/

/-- **Ribet's lemma** (Ribet 1976, Prop. 2.1; Bellaïche 2003 without `ā ≠ d̄`). Let `ρ : G → M₂(O)`
have upper-triangular reduction (`ϖ ∣ c_g`) and let `b • E₀₁` lie in the `O`-span of `ρ(G)` for
some `b ≠ 0`. Then on some lattice `P O²` (`det P ≠ 0`, `ρ g · P = P · σ g`) the reduction of `ρ`
is still upper triangular with the same diagonal characters `ā, d̄`, and is **not split**. -/
theorem ribet_lemma (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0)
    (hspan : b • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = residue O (ρ g 0 0) ∧
        residue O (σ g 1 1) = residue O (ρ g 1 1)) ∧
      ¬ ResSplit σ := by
  obtain ⟨n, Y, hY, hns⟩ := exists_good_not_split hϖ ρ hc hb hspan
  refine ⟨latMat ϖ n Y, walkRep hϖ ρ n Y hY, by rw [det_latMat]; exact pow_ne_zero n hϖ.ne_zero,
    conj_walkRep hϖ ρ n Y hY, fun g => ?_, hns⟩
  have hc0 := residue_eq_zero_of_dvd hϖ (hc g)
  refine ⟨?_, ?_, ?_⟩
  · simpa [walkRep, conjHom_apply, walkFun] using dvd_mul_of_dvd_right (hc g) (ϖ ^ n)
  · simp [walkRep, conjHom_apply, walkFun, hc0]
  · simp [walkRep, conjHom_apply, walkFun, hc0]

/-! ## The other order -/

/-- `adj(P)·M·P`, as a linear map. -/
def conjLin (P : M₂) : M₂ →ₗ[O] M₂ := (LinearMap.mulLeft O P.adjugate).comp (LinearMap.mulRight O P)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem conjLin_apply (P M : M₂) : conjLin P M = P.adjugate * (M * P) := rfl

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The span transfers along a change of lattice: `adj(P)·span(ρ)·P ⊆ span(σ)`. -/
theorem conjLin_mem_span {ρ σ : G →* M₂} {P : M₂} (h : ∀ g, ρ g * P = P * σ g) {M : M₂}
    (hM : M ∈ Submodule.span O (Set.range ρ)) :
    conjLin P M ∈ Submodule.span O (Set.range σ) := by
  have hle : Submodule.span O (Set.range ρ) ≤ (Submodule.span O (Set.range σ)).comap (conjLin P) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, conjLin_apply, h, ← Matrix.mul_assoc, adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  exact hle hM

/-- `P₀ = (0 1; ϖ 0)`: the lattice `ϖe₀ ⊕ e₁` with its basis vectors swapped. -/
def swapMat (ϖ : O) : M₂ := !![0, 1; ϖ, 0]

/-- `ρ` on the lattice `P₀O²`: `(d, c/ϖ; ϖb, a)`. -/
noncomputable def swapFun (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0) (g : G) : M₂ :=
  !![ρ g 1 1, (hc g).choose; ϖ * ρ g 0 1, ρ g 0 0]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem conj_swapFun (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0) (g : G) :
    ρ g * swapMat ϖ = swapMat ϖ * swapFun ρ hc g := by
  have h := (hc g).choose_spec
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapFun, swapMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h

/-- **Ribet's lemma, the other order.** If `b • E₁₀` lies in the `O`-span of `ρ(G)` for some
`b ≠ 0`, some lattice has non-split upper-triangular reduction with diagonal `d̄, ā`. -/
theorem ribet_lemma_swap (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0)
    (hspan : b • single (1 : Fin 2) (0 : Fin 2) (1 : O) ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = residue O (ρ g 1 1) ∧
        residue O (σ g 1 1) = residue O (ρ g 0 0)) ∧
      ¬ ResSplit σ := by
  have hdet : (swapMat ϖ).det ≠ 0 := by
    simp [swapMat, det_fin_two_of, hϖ.ne_zero]
  set ρ₂ := conjHom ρ hdet (swapFun ρ hc) (conj_swapFun ρ hc)
  have hc₂ : ∀ g, ϖ ∣ ρ₂ g 1 0 := fun g => by simp [ρ₂, swapFun]
  have hspan₂ : (-b) • single (0 : Fin 2) (1 : Fin 2) (1 : O) ∈
      Submodule.span O (Set.range ρ₂) := by
    have := conjLin_mem_span (ρ := ρ) (σ := ρ₂) (conj_swapFun ρ hc) hspan
    convert this using 1
    rw [conjLin_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapMat, single, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨P, σ, hP, hρσ, hdiag, hns⟩ := ribet_lemma hϖ ρ₂ hc₂ (neg_ne_zero.mpr hb) hspan₂
  refine ⟨swapMat ϖ * P, σ, by rw [det_mul]; exact mul_ne_zero hdet hP, fun g => ?_,
    fun g => ?_, hns⟩
  · calc ρ g * (swapMat ϖ * P) = (ρ g * swapMat ϖ) * P := (Matrix.mul_assoc _ _ _).symm
      _ = swapMat ϖ * (ρ₂ g * P) := by
        simp only [ρ₂, conjHom_apply]
        rw [conj_swapFun ρ hc g, Matrix.mul_assoc]
      _ = swapMat ϖ * P * σ g := by rw [hρσ g, Matrix.mul_assoc]
  · obtain ⟨h1, h2, h3⟩ := hdiag g
    exact ⟨h1, by simpa [ρ₂, swapFun] using h2, by simpa [ρ₂, swapFun] using h3⟩

/-- **Ribet's lemma, both orders.** If the `O`-span of `ρ(G)` has full rank (`b • M` lies in it for
every `M`, some `b ≠ 0`; equivalently `K[ρ(G)] = M₂(K)`), then lattices with non-split reduction
exist in both orders: diagonal `ā, d̄` and diagonal `d̄, ā`. -/
theorem ribet_lemma_both (hϖ : Irreducible ϖ) (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    {b : O} (hb : b ≠ 0) (hspan : ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ)) :
    (∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = residue O (ρ g 0 0) ∧
        residue O (σ g 1 1) = residue O (ρ g 1 1)) ∧ ¬ ResSplit σ) ∧
    (∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = residue O (ρ g 1 1) ∧
        residue O (σ g 1 1) = residue O (ρ g 0 0)) ∧ ¬ ResSplit σ) :=
  ⟨ribet_lemma hϖ ρ hc hb (hspan _), ribet_lemma_swap hϖ ρ hc hb (hspan _)⟩

/-! ## The hypothesis over the fraction field -/

/-- **Clearing denominators.** If `ρ(G)` spans `M₂(K)` over the fraction field `K`
(`K[ρ(G)] = M₂(K)`), then `b • M` lies in the `O`-span of `ρ(G)` for one `b ≠ 0` and every `M`. -/
theorem exists_smul_mem_span_of_span_eq_top (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] (ρ : G →* M₂)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    ∃ b : O, b ≠ 0 ∧ ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ) := by
  have hc : ∀ ij : Fin 2 × Fin 2, ∃ c : G →₀ K,
      (c.sum fun g a => a • (ρ g).map (algebraMap O K)) = single ij.1 ij.2 (1 : K) := fun ij =>
    Finsupp.mem_span_range_iff_exists_finsupp.mp (h ▸ Submodule.mem_top)
  choose c hc using hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O)
    (Finset.univ.sigma fun ij => (c ij).support) (fun p => c p.1 p.2)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, ?_⟩
  have hunit : ∀ ij : Fin 2 × Fin 2,
      (b : O) • single ij.1 ij.2 (1 : O) ∈ Submodule.span O (Set.range ρ) := by
    intro ij
    have hα : ∀ g ∈ (c ij).support, ∃ a : O, algebraMap O K a = (b : O) • c ij g := fun g hg =>
      hb ⟨ij, g⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hg⟩)
    choose! α hα using hα
    have hmem : ∑ g ∈ (c ij).support, α g • ρ g ∈ Submodule.span O (Set.range ρ) :=
      Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    convert hmem using 1
    apply Matrix.map_injective (IsFractionRing.injective O K)
    ext i j
    have hij := congrFun (congrFun (hc ij) i) j
    simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul] at hij
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_sum,
      map_mul]
    rw [Finset.sum_congr rfl fun g hg => by rw [hα g hg]]
    simp only [Algebra.smul_def, mul_assoc, ← Finset.mul_sum, hij]
    by_cases hi : ij.1 = i ∧ ij.2 = j
    · obtain ⟨rfl, rfl⟩ := hi
      simp
    · simp [Matrix.single, hi]
  intro M
  rw [matrix_eq_sum_single M, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hE : single i j (M i j) = M i j • single i j (1 : O) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hE, smul_comm]
  exact Submodule.smul_mem _ _ (hunit (i, j))

/-- **Ribet's lemma for `K[ρ(G)] = M₂(K)`** (that is, `ρ ⊗ K` absolutely irreducible): for an
integral `ρ` with upper-triangular reduction, lattices with non-split reduction exist in both
orders. -/
theorem ribet_lemma_of_span_eq_top (hϖ : Irreducible ϖ) (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] (ρ : G →* M₂) (hc : ∀ g, ϖ ∣ ρ g 1 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    (∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = residue O (ρ g 0 0) ∧
        residue O (σ g 1 1) = residue O (ρ g 1 1)) ∧ ¬ ResSplit σ) ∧
    (∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = residue O (ρ g 1 1) ∧
        residue O (σ g 1 1) = residue O (ρ g 0 0)) ∧ ¬ ResSplit σ) := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  exact ribet_lemma_both hϖ ρ hc hb hspan

/-! ## From a residual stable line -/

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Full rank of the span transfers along a change of lattice, with `b ↦ b·det(P)²`. -/
theorem fullRank_conj {ρ σ : G →* M₂} {P : M₂} (h : ∀ g, ρ g * P = P * σ g) {b : O}
    (hspan : ∀ M : M₂, b • M ∈ Submodule.span O (Set.range ρ)) (M : M₂) :
    (b * P.det ^ 2) • M ∈ Submodule.span O (Set.range σ) := by
  have := conjLin_mem_span h (hspan (P * M * P.adjugate))
  have e : P.adjugate * (P * M * P.adjugate * P) = P.det ^ 2 • M := by
    calc P.adjugate * (P * M * P.adjugate * P)
        = (P.adjugate * P) * M * (P.adjugate * P) := by simp only [Matrix.mul_assoc]
      _ = P.det ^ 2 • M := by
        rw [adjugate_mul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
          pow_two]
  convert this using 1
  rw [conjLin_apply, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul]

/-- The matrix `(1 0; y 1)`. -/
def lowerMat (y : O) : M₂ := !![1, 0; y, 1]

/-- The matrix `(0 1; 1 0)`. -/
def flipMat : M₂ := !![0, 1; 1, 0]

/-- **Triangular reduction from a stable line.** If the reduction of `ρ` has an eigenvector
`v ≠ 0` with eigenvalue `χ g`, a change of basis in `GL₂(O)` makes the reduction upper triangular
with `χ` in the corner: `ρ g · P = P · τ g`, `det P` a unit, `ϖ ∣ τ_{10}`, `τ̄_{00} = χ`. -/
theorem exists_triangular (hϖ : Irreducible ϖ) (ρ : G →* M₂) {v : Fin 2 → ResidueField O}
    (hv : v ≠ 0) (χ : G → ResidueField O)
    (hχ : ∀ g, (ρ g).map (residue O) *ᵥ v = χ g • v) :
    ∃ (P : M₂) (τ : G →* M₂), IsUnit P.det ∧ (∀ g, ρ g * P = P * τ g) ∧
      ∀ g, ϖ ∣ τ g 1 0 ∧ residue O (τ g 0 0) = χ g := by
  have hχ0 : ∀ g, residue O (ρ g 0 0) * v 0 + residue O (ρ g 0 1) * v 1 = χ g * v 0 := fun g => by
    have := congrFun (hχ g) 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have hχ1 : ∀ g, residue O (ρ g 1 0) * v 0 + residue O (ρ g 1 1) * v 1 = χ g * v 1 := fun g => by
    have := congrFun (hχ g) 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  by_cases h0 : v 0 = 0
  · -- the line is `k e₁`: swap the basis
    have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
    have hdet : (flipMat : M₂).det ≠ 0 := by simp [flipMat, det_fin_two_of]
    let τ := conjHom ρ hdet (fun g => !![ρ g 1 1, ρ g 1 0; ρ g 0 1, ρ g 0 0]) fun g => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨flipMat, τ, by simp [flipMat, det_fin_two_of], fun g => ?_, fun g => ⟨?_, ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [τ, flipMat, Matrix.mul_apply, Fin.sum_univ_two]
    · apply dvd_of_residue_eq_zero hϖ
      have := hχ0 g
      simp only [h0, mul_zero, zero_add] at this
      simpa [τ] using (mul_eq_zero.mp this).resolve_right h1
    · have := hχ1 g
      simp only [h0, mul_zero, zero_add] at this
      simpa [τ] using mul_right_cancel₀ h1 this
  · -- the line is `k(1, ȳ)`: shear
    obtain ⟨y, hy⟩ := residue_surjective (v 1 * (v 0)⁻¹)
    have hyv : residue O y * v 0 = v 1 := by rw [hy, mul_assoc, inv_mul_cancel₀ h0, mul_one]
    have hdet : (lowerMat y : M₂).det ≠ 0 := by simp [lowerMat, det_fin_two_of]
    let τ := conjHom ρ hdet (fun g => !![ρ g 0 0 + ρ g 0 1 * y, ρ g 0 1;
        ρ g 1 0 + ρ g 1 1 * y - y * (ρ g 0 0 + ρ g 0 1 * y), ρ g 1 1 - y * ρ g 0 1]) fun g => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lowerMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hcorner : ∀ g, residue O (ρ g 0 0) + residue O (ρ g 0 1) * residue O y = χ g := fun g =>
      mul_right_cancel₀ h0 (by linear_combination hχ0 g + residue O (ρ g 0 1) * hyv)
    refine ⟨lowerMat y, τ, by simp [lowerMat, det_fin_two_of], fun g => ?_, fun g => ⟨?_, ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [τ, lowerMat, Matrix.mul_apply, Fin.sum_univ_two]
    · apply dvd_of_residue_eq_zero hϖ
      simp only [τ, conjHom_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
        empty_val', cons_val_fin_one, map_sub, map_add, map_mul, hcorner g]
      refine mul_right_cancel₀ h0 ?_
      linear_combination hχ1 g + (residue O (ρ g 1 1) - χ g) * hyv
    · simpa [τ] using hcorner g

/-- **Ribet's lemma from a residual stable line.** Let `ρ : G → M₂(O)` with `K[ρ(G)] = M₂(K)`, and
let the reduction `ρ̄` fix a line `k v` with character `χ`. Then some lattice has non-split
upper-triangular reduction with `χ` as sub, and some lattice has non-split upper-triangular
reduction with `χ` as quotient. -/
theorem ribet_lemma_of_stable_line (hϖ : Irreducible ϖ) (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] (ρ : G →* M₂)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤)
    {v : Fin 2 → ResidueField O} (hv : v ≠ 0) (χ : G → ResidueField O)
    (hχ : ∀ g, (ρ g).map (residue O) *ᵥ v = χ g • v) :
    (∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = χ g) ∧ ¬ ResSplit σ) ∧
    (∃ (P : M₂) (σ : G →* M₂), P.det ≠ 0 ∧ (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 1 1) = χ g) ∧ ¬ ResSplit σ) := by
  obtain ⟨P₁, τ, hP₁, hρτ, hτ⟩ := exists_triangular hϖ ρ hv χ hχ
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  have hb' : b * P₁.det ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 hP₁.ne_zero)
  obtain ⟨⟨P, σ, hP, hτσ, hσ, hns⟩, ⟨P', σ', hP', hτσ', hσ', hns'⟩⟩ :=
    ribet_lemma_both hϖ τ (fun g => (hτ g).1) hb' (fullRank_conj hρτ hspan)
  refine ⟨⟨P₁ * P, σ, by rw [det_mul]; exact mul_ne_zero hP₁.ne_zero hP, fun g => ?_,
      fun g => ⟨(hσ g).1, (hσ g).2.1.trans (hτ g).2⟩, hns⟩,
    ⟨P₁ * P', σ', by rw [det_mul]; exact mul_ne_zero hP₁.ne_zero hP', fun g => ?_,
      fun g => ⟨(hσ' g).1, (hσ' g).2.2.trans (hτ g).2⟩, hns'⟩⟩
  · rw [← Matrix.mul_assoc, hρτ, Matrix.mul_assoc, hτσ, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hρτ, Matrix.mul_assoc, hτσ', Matrix.mul_assoc]

/-! ## Witnesses -/

/-- The Iwahori monoid `{M : ϖ ∣ M₁₀}`. -/
def iwahori (ϖ : O) : Submonoid M₂ where
  carrier := {M | ϖ ∣ M 1 0}
  one_mem' := by simp
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact dvd_add (dvd_mul_of_dvd_left hM _) (dvd_mul_of_dvd_right hN _)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **Witness 1.** The inclusion of the Iwahori monoid satisfies every hypothesis of
`ribet_lemma_both`, with `b = ϖ`. -/
theorem iwahori_hyps (hϖ : Irreducible ϖ) :
    (∀ g, ϖ ∣ (iwahori ϖ).subtype g 1 0) ∧ ϖ ≠ 0 ∧
      ∀ M : M₂, ϖ • M ∈ Submodule.span O (Set.range (iwahori ϖ).subtype) :=
  ⟨fun g => g.2, hϖ.ne_zero, fun M => Submodule.subset_span
    ⟨⟨ϖ • M, show ϖ ∣ (ϖ • M) 1 0 by simp⟩, rfl⟩⟩

/-- The principal congruence monoid `{M : M ≡ 1 (mod ϖ)}`. -/
def principal (ϖ : O) : Submonoid M₂ where
  carrier := {M | ∀ i j, ϖ ∣ M i j - (1 : M₂) i j}
  one_mem' := by simp
  mul_mem' {M N} hM hN := by
    intro i j
    obtain ⟨A, hA⟩ : ∃ A : M₂, M = 1 + ϖ • A :=
      ⟨of fun i j => (hM i j).choose, by
        ext i j; have := (hM i j).choose_spec; simp; linear_combination this⟩
    obtain ⟨B, hB⟩ : ∃ B : M₂, N = 1 + ϖ • B :=
      ⟨of fun i j => (hN i j).choose, by
        ext i j; have := (hN i j).choose_spec; simp; linear_combination this⟩
    subst hA hB
    refine ⟨A i j + B i j + ϖ * (A * B) i j, ?_⟩
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Witness 2: equal characters.** The inclusion of the principal congruence monoid satisfies
every hypothesis of `ribet_lemma_both` with `b = ϖ`, and both residual characters are trivial
(`ā = d̄ = 1`): Ribet's lemma still produces non-split lattices, unipotent extensions of `1` by `1`. -/
theorem principal_hyps (hϖ : Irreducible ϖ) :
    (∀ g, ϖ ∣ (principal ϖ).subtype g 1 0) ∧
      (∀ g, residue O ((principal ϖ).subtype g 0 0) = 1 ∧
        residue O ((principal ϖ).subtype g 1 1) = 1) ∧ ϖ ≠ 0 ∧
      ∀ M : M₂, ϖ • M ∈ Submodule.span O (Set.range (principal ϖ).subtype) := by
  refine ⟨fun g => by simpa using g.2 1 0, fun g => ⟨?_, ?_⟩, hϖ.ne_zero, fun M => ?_⟩
  · have := residue_eq_zero_of_dvd hϖ (g.2 0 0)
    simpa [sub_eq_zero] using this
  · have := residue_eq_zero_of_dvd hϖ (g.2 1 1)
    simpa [sub_eq_zero] using this
  · have h1 : (1 : M₂) ∈ Submodule.span O (Set.range (principal ϖ).subtype) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h2 : 1 + ϖ • M ∈ Submodule.span O (Set.range (principal ϖ).subtype) :=
      Submodule.subset_span ⟨⟨1 + ϖ • M, fun i j => ⟨M i j, by simp⟩⟩, rfl⟩
    simpa using Submodule.sub_mem _ h2 h1

/-- **Equal characters, concretely.** For the principal congruence monoid some lattice has
reduction a non-split extension of the trivial character by itself, `(1 β̄; 0 1)` with `β̄` not of
the form `x̄·0`, that is, `β̄ ≠ 0`. -/
theorem principal_ribet (hϖ : Irreducible ϖ) :
    ∃ (P : M₂) (σ : (principal ϖ) →* M₂), P.det ≠ 0 ∧
      (∀ g, (principal ϖ).subtype g * P = P * σ g) ∧
      (∀ g, ϖ ∣ σ g 1 0 ∧ residue O (σ g 0 0) = 1 ∧ residue O (σ g 1 1) = 1) ∧
      ¬ ResSplit σ := by
  obtain ⟨hc, hdiag, hϖ0, hspan⟩ := principal_hyps hϖ
  obtain ⟨P, σ, hP, hρσ, hσ, hns⟩ := ribet_lemma hϖ _ hc hϖ0 (hspan _)
  refine ⟨P, σ, hP, hρσ, fun g => ?_, hns⟩
  obtain ⟨h1, h2, h3⟩ := hσ g
  exact ⟨h1, h2.trans (hdiag g).1, h3.trans (hdiag g).2⟩

end TauTrack.LatticeWalks.RibetWalk
