module

public import TauTrack.LatticeWalks.RibetWalk
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ribet's lemma for the Siegel parabolic: the walk in genus two

Lattice walks (`docs/LATTICE-WALKS.md` §5, `docs/PROOF-OUTLINES.md`), the block version of `LatticeWalks/RibetWalk.lean`.
Matrices over `n ⊕ m` are split into blocks `M = (A B; C D)`. A block upper-triangular reduction
(`C̄ = 0`) is a representation with a sub of rank `|n|`; for `GSp₂ₗ` (`n = m = l`) and the
Siegel parabolic this is a Lagrangian sub.

* `riccati Y M = B + A·Y − Y·D − Y·C·Y`: the graph of `Y` (the column span of `(Y; 1)`) is
  `M`-stable iff it vanishes, i.e. iff `Y` is a fixed point of the Möbius action
  `Z ↦ (AZ + B)(CZ + D)⁻¹`. For `|n| = |m| = 1` it is the defect quadratic of `RibetWalk`. It is
  `O`-linear in `M`, and quadratic in `Y`: a matrix Riccati equation.
* `latMat ϖ e Y = (ϖᵉ·1 Y; 0 1)`, `Good ρ ϖ e Y`: `ϖᵉ` divides `riccati Y (ρ g)` for every `g`.
  Then `walkRep` is `ρ` on the lattice `latMat · O^{n ⊕ m}`, with blocks
  `(A − YC, R/ϖᵉ; ϖᵉC, CY + D)`.
* `ResSplit σ`: the reduction `(Ā β̄; 0 D̄)` has a stable complement, the graph of some `X̄`:
  `β̄ + ĀX̄ − X̄D̄ = 0` for every `g` (a Sylvester equation).
* `good_succ_of`: a lift `X` of a solution gives `Y + ϖᵉX`, good at depth `e + 1`.
* `pow_dvd_of_good`: if `b • (0 E_{ij}; 0 0)` lies in the `O`-span of `ρ(G)`, a good `Y` at depth
  `e` forces `ϖᵉ ∣ b`; so the walk stops (`exists_good_not_split`).
* `block_ribet`: **Ribet's lemma in block form.**
* Symplectic part: for `ρ` into `GSp₂ₗ(O)` (`ρᵀJρ = ν·J`) the walk stays in `GSp₂ₗ` when `Y` is
  symmetric, and only then (`latMat_symplectic`, `latMat_symplectic_iff`, `symplectic_of_conj`).
  The splitting equation is transpose invariant (`transpose_solves`), so for `2 ≠ 0` in `k` a
  solution can be averaged to a symmetric one, and the walk through symmetric `Y` stops only where
  no complement exists at all: `siegel_ribet`.
* `exists_smul_mem_span_of_span_eq_top`, `block_ribet_of_span_eq_top`,
  `siegel_ribet_of_span_eq_top`: the span hypothesis follows from `K[ρ(G)] = M(K)` (`ρ ⊗ K`
  absolutely irreducible), by clearing denominators as in `RibetWalk`.
* `siegelMonoid`: the Siegel congruence monoid `{M ∈ Sp₂ₗ(O) : C̄ = 0}` satisfies every
  hypothesis (`siegel_ribet_witness`).

Every complement of `kⁿ ⊕ 0` in `kⁿ ⊕ kᵐ` is the graph of some `X̄`, so `¬ ResSplit σ` says the
reduction is a **non-split** extension of the quotient (block `D̄`) by the sub (block `Ā`). In the
symplectic case the sub is Lagrangian and the quotient is its dual twisted by `ν̄`
(`D̄ᵀĀ = ν̄`, `walkFun_reduced`).
-/

@[expose] public section

open IsLocalRing Matrix

namespace TauTrack.LatticeWalks.SiegelWalk

open TauTrack.LatticeWalks.RibetWalk (residue_eq_zero_of_dvd dvd_of_residue_eq_zero exists_not_pow_dvd)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
variable {G : Type*} [Monoid G]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-! ## Matrices with nonzero determinant cancel -/

omit [IsDiscreteValuationRing O] in
theorem cancel_left {ι : Type*} [Fintype ι] [DecidableEq ι] {P X Y : Matrix ι ι O}
    (hP : P.det ≠ 0) (h : P * X = P * Y) : X = Y := by
  have h' := congrArg (P.adjugate * ·) h
  simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h'
  ext i j
  have := congrFun (congrFun h' i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hP this

omit [IsDiscreteValuationRing O] in
/-- `f` with `ρ g · P = P · f g` is again a representation. -/
def conjHom {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι O) {P : Matrix ι ι O}
    (hP : P.det ≠ 0) (f : G → Matrix ι ι O) (hf : ∀ g, ρ g * P = P * f g) :
    G →* Matrix ι ι O where
  toFun := f
  map_one' := cancel_left hP (by rw [← hf, map_one, Matrix.one_mul, Matrix.mul_one])
  map_mul' g h := cancel_left hP <| by
    rw [← hf, map_mul, Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]

omit [IsDiscreteValuationRing O] in
@[simp]
theorem conjHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι O)
    {P : Matrix ι ι O} (hP : P.det ≠ 0) (f : G → Matrix ι ι O) (hf : ∀ g, ρ g * P = P * f g)
    (g : G) : conjHom ρ hP f hf g = f g := rfl

/-! ## Residues of matrices -/

/-- A matrix with zero reduction is `ϖ` times a matrix. -/
theorem exists_smul_of_map_eq_zero (hϖ : Irreducible ϖ) {ι κ : Type*} {M : Matrix ι κ O}
    (h : M.map (residue O) = 0) : ∃ M₀ : Matrix ι κ O, M = ϖ • M₀ := by
  choose f hf using fun i j => dvd_of_residue_eq_zero hϖ (by simpa using congrFun (congrFun h i) j)
  exact ⟨of f, by ext i j; simp [hf]⟩

/-- The reduction of `ϖ • M` is zero. -/
theorem map_smul_eq_zero (hϖ : Irreducible ϖ) {ι κ : Type*} (M : Matrix ι κ O) :
    (ϖ • M).map (residue O) = 0 := by
  ext i j
  simp [residue_eq_zero_of_dvd hϖ (dvd_refl ϖ)]

/-- The lift of a residual matrix along a fixed section of `residue`; it commutes with transposes,
so symmetric matrices lift to symmetric matrices. -/
noncomputable def lift {ι κ : Type*} (X : Matrix ι κ (ResidueField O)) : Matrix ι κ O :=
  X.map (Function.surjInv residue_surjective)

@[simp]
theorem map_lift {ι κ : Type*} (X : Matrix ι κ (ResidueField O)) :
    (lift X).map (residue O) = X := by
  ext i j
  simp [lift, Function.surjInv_eq]

theorem lift_transpose {ι κ : Type*} (X : Matrix ι κ (ResidueField O)) :
    (lift X)ᵀ = lift Xᵀ := by
  simp [lift, transpose_map]

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq n] [DecidableEq m] in
/-- Reduction of the Sylvester expression. -/
theorem map_sylvester {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (B : Matrix n m R)
    (A : Matrix n n R) (X : Matrix n m R) (D : Matrix m m R) :
    (B + A * X - X * D).map f = B.map f + A.map f * X.map f - X.map f * D.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

/-! ## The Riccati defect -/

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq n] [DecidableEq m] in
/-- **The Riccati defect** `B + A·Y − Y·D − Y·C·Y` of `M = (A B; C D)` at `Y`. -/
def riccati (Y : Matrix n m O) : Matrix (n ⊕ m) (n ⊕ m) O →ₗ[O] Matrix n m O where
  toFun M := M.toBlocks₁₂ + M.toBlocks₁₁ * Y - Y * M.toBlocks₂₂ - Y * M.toBlocks₂₁ * Y
  map_add' M N := by
    have h₁₁ : (M + N).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ := rfl
    have h₁₂ : (M + N).toBlocks₁₂ = M.toBlocks₁₂ + N.toBlocks₁₂ := rfl
    have h₂₁ : (M + N).toBlocks₂₁ = M.toBlocks₂₁ + N.toBlocks₂₁ := rfl
    have h₂₂ : (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := rfl
    rw [h₁₁, h₁₂, h₂₁, h₂₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c M := by
    have h₁₁ : (c • M).toBlocks₁₁ = c • M.toBlocks₁₁ := rfl
    have h₁₂ : (c • M).toBlocks₁₂ = c • M.toBlocks₁₂ := rfl
    have h₂₁ : (c • M).toBlocks₂₁ = c • M.toBlocks₂₁ := rfl
    have h₂₂ : (c • M).toBlocks₂₂ = c • M.toBlocks₂₂ := rfl
    rw [h₁₁, h₁₂, h₂₁, h₂₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]
    module

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq n] [DecidableEq m] in
theorem riccati_apply (Y : Matrix n m O) (M : Matrix (n ⊕ m) (n ⊕ m) O) :
    riccati Y M = M.toBlocks₁₂ + M.toBlocks₁₁ * Y - Y * M.toBlocks₂₂ - Y * M.toBlocks₂₁ * Y :=
  rfl

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq n] in
/-- `riccati Y M = 0` iff the graph of `Y` is `M`-stable: `M (Y; 1) = (Y; 1) T` for some `T`. -/
theorem riccati_eq_zero_iff (Y : Matrix n m O) (M : Matrix (n ⊕ m) (n ⊕ m) O) :
    riccati Y M = 0 ↔ ∃ T : Matrix m m O, M * fromBlocks 0 Y 0 1 = fromBlocks 0 Y 0 1 *
      fromBlocks 0 0 0 T := by
  rw [← fromBlocks_toBlocks M]
  simp only [riccati_apply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, fromBlocks_multiply, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul, fromBlocks_inj, true_and]
  constructor
  · intro h
    refine ⟨M.toBlocks₂₁ * Y + M.toBlocks₂₂, ?_, rfl⟩
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    rw [sub_eq_zero] at h
    rw [← h]
    abel
  · rintro ⟨T, h1, h2⟩
    rw [← h2, Matrix.mul_add, ← Matrix.mul_assoc] at h1
    rw [add_comm M.toBlocks₁₂, h1]
    abel

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem riccati_single (Y : Matrix n m O) (i₀ : n) (j₀ : m) :
    riccati Y (fromBlocks 0 (single i₀ j₀ 1) 0 0) = single i₀ j₀ 1 := by
  simp [riccati_apply]

/-! ## The walk -/

/-- `Y` is **good at depth `e`**: `ϖᵉ` divides every Riccati defect. -/
def Good (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O) (ϖ : O) (e : ℕ) (Y : Matrix n m O) : Prop :=
  ∀ g, ∃ β : Matrix n m O, riccati Y (ρ g) = ϖ ^ e • β

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem good_zero (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O) (Y : Matrix n m O) : Good ρ ϖ 0 Y :=
  fun g => ⟨riccati Y (ρ g), by rw [pow_zero, one_smul]⟩

/-- The lattice matrix `(ϖᵉ·1 Y; 0 1)`. -/
def latMat (ϖ : O) (e : ℕ) (Y : Matrix n m O) : Matrix (n ⊕ m) (n ⊕ m) O :=
  fromBlocks (ϖ ^ e • 1) Y 0 1

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem det_latMat (e : ℕ) (Y : Matrix n m O) :
    (latMat ϖ e Y).det = (ϖ ^ e) ^ Fintype.card n := by
  rw [latMat, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_one, mul_one]

omit [IsDiscreteValuationRing O] in
theorem det_latMat_ne_zero (hϖ : Irreducible ϖ) (e : ℕ) (Y : Matrix n m O) :
    (latMat ϖ e Y).det ≠ 0 := by
  rw [det_latMat]
  exact pow_ne_zero _ (pow_ne_zero _ hϖ.ne_zero)

/-- The walk: `ρ` on the lattice `latMat ϖ e Y · O^{n ⊕ m}`. -/
noncomputable def walkFun (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O) {e : ℕ} {Y : Matrix n m O}
    (hY : Good ρ ϖ e Y) (g : G) : Matrix (n ⊕ m) (n ⊕ m) O :=
  fromBlocks ((ρ g).toBlocks₁₁ - Y * (ρ g).toBlocks₂₁) (hY g).choose
    (ϖ ^ e • (ρ g).toBlocks₂₁) ((ρ g).toBlocks₂₁ * Y + (ρ g).toBlocks₂₂)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem conj_walkFun (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O) {e : ℕ} {Y : Matrix n m O}
    (hY : Good ρ ϖ e Y) (g : G) : ρ g * latMat ϖ e Y = latMat ϖ e Y * walkFun ρ hY g := by
  have hβ : riccati Y (ρ g) = ϖ ^ e • (hY g).choose := (hY g).choose_spec
  unfold walkFun
  generalize (hY g).choose = β at hβ ⊢
  rw [riccati_apply] at hβ
  conv_lhs => rw [← fromBlocks_toBlocks (ρ g)]
  rw [latMat, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      add_zero, Matrix.mul_sub]
    module
  · rw [Matrix.smul_mul, Matrix.one_mul, ← hβ, Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc]
    abel
  · simp
  · simp

/-- The walk is a representation. -/
noncomputable def walkRep (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O) {e : ℕ}
    {Y : Matrix n m O} (hY : Good ρ ϖ e Y) : G →* Matrix (n ⊕ m) (n ⊕ m) O :=
  conjHom ρ (det_latMat_ne_zero hϖ e Y) (walkFun ρ hY) (conj_walkFun ρ hY)

/-- **Split.** The reduction of `σ` has the stable complement `graph X̄`. -/
def ResSplit (σ : G → Matrix (n ⊕ m) (n ⊕ m) O) : Prop :=
  ∃ X : Matrix n m (ResidueField O), ∀ g,
    (σ g).toBlocks₁₂.map (residue O) + (σ g).toBlocks₁₁.map (residue O) * X -
      X * (σ g).toBlocks₂₂.map (residue O) = 0

/-- **One step of the walk.** If `X` solves the splitting equation of the walk at depth `e` modulo
`ϖ`, then `Y + ϖᵉX` is good at depth `e + 1`. -/
theorem good_succ_of (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix n m O}
    (hY : Good ρ ϖ e Y) {X : Matrix n m O}
    (hX : ∀ g, ((walkFun ρ hY g).toBlocks₁₂ + (walkFun ρ hY g).toBlocks₁₁ * X -
      X * (walkFun ρ hY g).toBlocks₂₂).map (residue O) = 0) :
    Good ρ ϖ (e + 1) (Y + ϖ ^ e • X) := by
  intro g
  obtain ⟨T, hT⟩ := exists_smul_of_map_eq_zero hϖ (hX g)
  obtain ⟨C₀, hC⟩ := exists_smul_of_map_eq_zero hϖ (hc g)
  have hβ : riccati Y (ρ g) = ϖ ^ e • (hY g).choose := (hY g).choose_spec
  simp only [walkFun, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at hT
  generalize (hY g).choose = β at hβ hT
  refine ⟨T - ϖ ^ e • (X * C₀ * X), ?_⟩
  rw [riccati_apply] at hβ ⊢
  rw [hC] at hβ hT ⊢
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc] at hβ hT ⊢
  linear_combination (norm := module) hβ + ϖ ^ e • hT

/-- If the walk at depth `e` splits, the walk continues to depth `e + 1`. -/
theorem good_succ (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix n m O}
    (hY : Good ρ ϖ e Y) {X : Matrix n m (ResidueField O)}
    (hX : ∀ g, (walkFun ρ hY g).toBlocks₁₂.map (residue O) +
      (walkFun ρ hY g).toBlocks₁₁.map (residue O) * X -
      X * (walkFun ρ hY g).toBlocks₂₂.map (residue O) = 0) :
    Good ρ ϖ (e + 1) (Y + ϖ ^ e • lift X) :=
  good_succ_of hϖ ρ hc hY fun g => by rw [map_sylvester, map_lift, hX g]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The walk is bounded by the span.** If `Y` is good at depth `e` and `b • (0 E_{i₀j₀}; 0 0)`
lies in the `O`-span of `ρ(G)`, then `ϖᵉ ∣ b`. -/
theorem pow_dvd_of_good (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O) {e : ℕ} {Y : Matrix n m O}
    (hY : Good ρ ϖ e Y) {b : O} (i₀ : n) (j₀ : m)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ϖ ^ e ∣ b := by
  have hle : Submodule.span O (Set.range ρ) ≤ Submodule.comap (riccati Y)
      (LinearMap.range ((ϖ ^ e) • LinearMap.id : Matrix n m O →ₗ[O] Matrix n m O)) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨β, hβ⟩ := hY g
    exact ⟨β, by simp [hβ]⟩
  obtain ⟨T, hT⟩ := hle hspan
  rw [LinearMap.map_smul, riccati_single] at hT
  have := congrFun (congrFun hT i₀) j₀
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Matrix.smul_apply, smul_eq_mul,
    single_apply_same, mul_one] at this
  exact ⟨T i₀ j₀, this.symm⟩

/-- **The walk stops.** Given a property `Q` of the base points, true at `0` and carried along each
split step, some good `Y` with `Q Y` has a non-split walk. -/
theorem exists_good_not_split (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    {Q : Matrix n m O → Prop} (hQ : Q 0)
    (hstep : ∀ e Y, Q Y → ∀ hY : Good ρ ϖ e Y, ResSplit (walkFun ρ hY) →
      ∃ Y', Q Y' ∧ Good ρ ϖ (e + 1) Y')
    {b : O} (hb : b ≠ 0) (i₀ : n) (j₀ : m)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ∃ e Y, Q Y ∧ ∃ hY : Good ρ ϖ e Y, ¬ ResSplit (walkFun ρ hY) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ e, ∃ Y, Q Y ∧ Good ρ ϖ e Y := by
    intro e
    induction e with
    | zero => exact ⟨0, hQ, good_zero ρ 0⟩
    | succ e ih =>
      obtain ⟨Y, hQY, hY⟩ := ih
      exact hstep e Y hQY hY (hcon e Y hQY hY)
  obtain ⟨k, hk⟩ := exists_not_pow_dvd hϖ hb
  obtain ⟨Y, -, hY⟩ := hall k
  exact hk (pow_dvd_of_good ρ hY i₀ j₀ hspan)

/-- The blocks of the walk, reduced: the lower-left block stays `0` and the diagonal blocks keep
their reductions. -/
theorem walkFun_blocks (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix n m O}
    (hY : Good ρ ϖ e Y) (g : G) :
    (walkFun ρ hY g).toBlocks₂₁.map (residue O) = 0 ∧
      (walkFun ρ hY g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
      (walkFun ρ hY g).toBlocks₂₂.map (residue O) = (ρ g).toBlocks₂₂.map (residue O) := by
  obtain ⟨C₀, hC⟩ := exists_smul_of_map_eq_zero hϖ (hc g)
  simp only [walkFun, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, hC]
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_smul, mul_comm, ← smul_smul]
    exact map_smul_eq_zero hϖ _
  · rw [Matrix.mul_smul, sub_eq_add_neg, ← neg_smul]
    ext i j
    have := congrFun (congrFun (map_smul_eq_zero hϖ (-(Y * C₀))) i) j
    simp only [map_apply, Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, neg_mul, mul_neg, map_neg, Matrix.zero_apply] at this ⊢
    rw [this, add_zero]
  · rw [Matrix.smul_mul]
    ext i j
    have := congrFun (congrFun (map_smul_eq_zero hϖ (C₀ * Y)) i) j
    simp only [map_apply, Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at this ⊢
    rw [this, zero_add]

/-- **Ribet's lemma, block form.** Let `ρ : G → M_{n ⊕ m}(O)` have block upper-triangular
reduction and let `b • (0 E_{i₀j₀}; 0 0)` lie in the `O`-span of `ρ(G)` for some `b ≠ 0`. Then on
some lattice `P O^{n ⊕ m}` (`det P ≠ 0`, `ρ g · P = P · σ g`) the reduction of `ρ` is still block
upper triangular with the same diagonal blocks, and has **no stable complement** of the form
`graph X̄`. -/
theorem block_ribet (hϖ : Irreducible ϖ) (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ : n) (j₀ : m)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ∃ (P : Matrix (n ⊕ m) (n ⊕ m) O) (σ : G →* Matrix (n ⊕ m) (n ⊕ m) O), P.det ≠ 0 ∧
      (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
        (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
        (σ g).toBlocks₂₂.map (residue O) = (ρ g).toBlocks₂₂.map (residue O)) ∧
      ¬ ResSplit σ := by
  obtain ⟨e, Y, -, hY, hns⟩ := exists_good_not_split hϖ ρ (Q := fun _ => True) trivial
    (fun e Y _ hY ⟨X, hX⟩ => ⟨_, trivial, good_succ hϖ ρ hc hY hX⟩) hb i₀ j₀ hspan
  exact ⟨latMat ϖ e Y, walkRep hϖ ρ hY, det_latMat_ne_zero hϖ e Y, conj_walkFun ρ hY,
    walkFun_blocks hϖ ρ hc hY, hns⟩

/-! ## The symplectic walk -/

section Symplectic

variable {l : Type*} [Fintype l] [DecidableEq l]

omit [Fintype l] in
/-- The blocks of a symplectic similitude `Mᵀ J M = c J`, `M = (A B; C D)`:
`DᵀA − BᵀC = c`, `AᵀD − CᵀB = c` and `DᵀB = BᵀD`. -/
theorem symplectic_blocks [Fintype l] {R : Type*} [CommRing R] {M : Matrix (l ⊕ l) (l ⊕ l) R}
    {c : R} (h : Mᵀ * J l R * M = c • J l R) :
    M.toBlocks₂₂ᵀ * M.toBlocks₁₁ - M.toBlocks₁₂ᵀ * M.toBlocks₂₁ = c • 1 ∧
      M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = c • 1 ∧
      M.toBlocks₂₂ᵀ * M.toBlocks₁₂ = M.toBlocks₁₂ᵀ * M.toBlocks₂₂ := by
  rw [← fromBlocks_toBlocks M, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_smul, fromBlocks_inj] at h
  obtain ⟨-, h12, h21, h22⟩ := h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, Matrix.neg_mul,
    smul_zero, smul_neg] at h12 h21 h22
  refine ⟨?_, ?_, ?_⟩
  · rw [← h21]
    abel
  · rw [← neg_inj, ← h12]
    abel
  · rw [← sub_eq_zero, ← h22]
    abel

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The lattice of a symmetric `Y` is a similitude**: `PᵀJP = ϖᵉJ` for `P = latMat ϖ e Y`. -/
theorem latMat_symplectic (e : ℕ) {Y : Matrix l l O} (hY : Yᵀ = Y) :
    (latMat ϖ e Y)ᵀ * J l O * latMat ϖ e Y = ϖ ^ e • J l O := by
  simp [latMat, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, hY]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The converse: the lattice of `Y` is a similitude only for symmetric `Y`. -/
theorem latMat_symplectic_iff (e : ℕ) (Y : Matrix l l O) :
    (latMat ϖ e Y)ᵀ * J l O * latMat ϖ e Y = ϖ ^ e • J l O ↔ Yᵀ = Y := by
  refine ⟨fun h => ?_, latMat_symplectic e⟩
  have h22 := congrArg Matrix.toBlocks₂₂ h
  simp [latMat, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] at h22
  rw [← sub_eq_add_neg, sub_eq_zero] at h22
  exact h22.symm

omit [IsDiscreteValuationRing O] in
/-- **Conjugates of similitudes.** If `ρ g · P = P · σ g`, `P` is a similitude with factor `d ≠ 0`
and `ρ g` one with factor `c`, then so is `σ g`. -/
theorem symplectic_of_conj {P M N : Matrix (l ⊕ l) (l ⊕ l) O} {c d : O} (hd : d ≠ 0)
    (hP : Pᵀ * J l O * P = d • J l O) (hM : Mᵀ * J l O * M = c • J l O) (h : M * P = P * N) :
    Nᵀ * J l O * N = c • J l O := by
  have key : d • (Nᵀ * J l O * N) = d • (c • J l O) := by
    calc d • (Nᵀ * J l O * N) = Nᵀ * (Pᵀ * J l O * P) * N := by
          rw [hP, Matrix.mul_smul, Matrix.smul_mul]
      _ = (P * N)ᵀ * J l O * (P * N) := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (M * P)ᵀ * J l O * (M * P) := by rw [h]
      _ = Pᵀ * (Mᵀ * J l O * M) * P := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = d • (c • J l O) := by
          rw [hM, Matrix.mul_smul, Matrix.smul_mul, hP, smul_comm]
  ext i j
  have := congrFun (congrFun key i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hd this

/-- **The splitting equation is transpose invariant.** Over a field, for a block upper-triangular
similitude (`AᵀD = DᵀA = c ≠ 0`, `DᵀB = BᵀD`), if `X` solves `B + AX − XD = 0` then so does `Xᵀ`.
Geometrically, `graph Xᵀ` is the symplectic orthogonal of `graph X`, and the orthogonal of a stable
complement of the Lagrangian sub is again a stable complement. -/
theorem transpose_solves {k : Type*} [Field k] {A D B X : Matrix l l k} {c : k} (hc : c ≠ 0)
    (h1 : Aᵀ * D = c • 1) (h2 : Dᵀ * A = c • 1) (h3 : Dᵀ * B = Bᵀ * D)
    (hX : B + A * X - X * D = 0) : B + A * Xᵀ - Xᵀ * D = 0 := by
  have hB : B = X * D - A * X := by
    rw [← sub_eq_zero, ← hX]
    abel
  have hL : c⁻¹ • A * Dᵀ = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_smul, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have key : Dᵀ * (B + A * Xᵀ - Xᵀ * D) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_add, h3, ← Matrix.mul_assoc Dᵀ A Xᵀ, h2, hB, transpose_sub,
      transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc Xᵀ Aᵀ D, h1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  calc B + A * Xᵀ - Xᵀ * D = (c⁻¹ • A * Dᵀ) * (B + A * Xᵀ - Xᵀ * D) := by
        rw [hL, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, key, Matrix.mul_zero]

omit [DecidableEq l] in
/-- The average of two solutions is a solution (`2 ≠ 0`). -/
theorem average_solves {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {A D B X X' : Matrix l l k}
    (hX : B + A * X - X * D = 0) (hX' : B + A * X' - X' * D = 0) :
    B + A * ((2 : k)⁻¹ • (X + X')) - ((2 : k)⁻¹ • (X + X')) * D = 0 := by
  have h : (2 : k)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  linear_combination (norm := module) (2 : k)⁻¹ • hX + (2 : k)⁻¹ • hX' - h • B

omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq l] in
theorem map_transpose_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P Q : Matrix l l R) : (Pᵀ * Q).map f = (P.map f)ᵀ * Q.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

omit [IsDomain O] [IsDiscreteValuationRing O] [Fintype l] in
theorem map_smul_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R) :
    (c • (1 : Matrix l l R)).map f = f c • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- **The reduced relations of the symplectic walk.** For symmetric `Y`, the walk is a similitude
with the same factor, and its reduction `(Ā β̄; 0 D̄)` satisfies `ĀᵀD̄ = D̄ᵀĀ = ν̄`,
`D̄ᵀβ̄ = β̄ᵀD̄`. -/
theorem walkFun_reduced (hϖ : Irreducible ϖ) (ρ : G →* Matrix (l ⊕ l) (l ⊕ l) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * J l O * ρ g = (ν g : O) • J l O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix l l O} (hYs : Yᵀ = Y)
    (hY : Good ρ ϖ e Y) (g : G) :
    (walkFun ρ hY g)ᵀ * J l O * walkFun ρ hY g = (ν g : O) • J l O ∧
    ((walkFun ρ hY g).toBlocks₁₁.map (residue O))ᵀ * (walkFun ρ hY g).toBlocks₂₂.map (residue O) =
      residue O (ν g) • 1 ∧
    ((walkFun ρ hY g).toBlocks₂₂.map (residue O))ᵀ * (walkFun ρ hY g).toBlocks₁₁.map (residue O) =
      residue O (ν g) • 1 ∧
    ((walkFun ρ hY g).toBlocks₂₂.map (residue O))ᵀ * (walkFun ρ hY g).toBlocks₁₂.map (residue O) =
      ((walkFun ρ hY g).toBlocks₁₂.map (residue O))ᵀ *
        (walkFun ρ hY g).toBlocks₂₂.map (residue O) := by
  have hS := symplectic_of_conj (pow_ne_zero e hϖ.ne_zero) (latMat_symplectic e hYs) (hsym g)
    (conj_walkFun ρ hY g)
  obtain ⟨r1, r2, r3⟩ := symplectic_blocks hS
  have hC := (walkFun_blocks hϖ ρ hc hY g).1
  refine ⟨hS, ?_, ?_, ?_⟩
  · have := congrArg (·.map (residue O)) r2
    simp only [Matrix.map_sub _ (map_sub _), map_transpose_mul, map_smul_one, hC,
      transpose_zero, Matrix.zero_mul, sub_zero] at this
    exact this
  · have := congrArg (·.map (residue O)) r1
    simp only [Matrix.map_sub _ (map_sub _), map_transpose_mul, map_smul_one, hC,
      Matrix.mul_zero, sub_zero] at this
    exact this
  · have := congrArg (·.map (residue O)) r3
    simp only [map_transpose_mul] at this
    exact this

/-- **One symplectic step.** If the walk at a symmetric `Y` splits, it continues at a symmetric
`Y'` one level deeper: a solution `X̄` gives the symmetric solution `(X̄ + X̄ᵀ)/2`. -/
theorem symplectic_step (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    (ρ : G →* Matrix (l ⊕ l) (l ⊕ l) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * J l O * ρ g = (ν g : O) • J l O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {e : ℕ} {Y : Matrix l l O} (hYs : Yᵀ = Y)
    (hY : Good ρ ϖ e Y) (hs : ResSplit (walkFun ρ hY)) :
    ∃ Y', Y'ᵀ = Y' ∧ Good ρ ϖ (e + 1) Y' := by
  obtain ⟨X, hX⟩ := hs
  refine ⟨Y + ϖ ^ e • lift ((2 : ResidueField O)⁻¹ • (X + Xᵀ)), ?_,
    good_succ hϖ ρ hc hY fun g => ?_⟩
  · rw [transpose_add, transpose_smul, lift_transpose, hYs, transpose_smul, transpose_add,
      transpose_transpose, add_comm Xᵀ]
  · obtain ⟨-, r1, r2, r3⟩ := walkFun_reduced hϖ ρ ν hsym hc hYs hY g
    have hν : residue O (ν g : O) ≠ 0 := ((ν g).isUnit.map (residue O)).ne_zero
    exact average_solves h2 (hX g) (transpose_solves hν r1 r2 r3 (hX g))

/-- **Ribet's lemma for the Siegel parabolic.** Let `ρ : G → GSp₂ₗ(O)` (`ρᵀJρ = ν·J`, `ν` unit
valued) have reduction in the Siegel parabolic (`C̄ = 0`: a stable Lagrangian), let
`b • (0 E_{i₀j₀}; 0 0)` lie in the `O`-span of `ρ(G)` for some `b ≠ 0`, and let `2 ≠ 0` in `k`.
Then there is a symmetric `Y` whose lattice `P = latMat ϖ e Y` is a similitude (`PᵀJP = ϖᵉJ`),
and on it `ρ` is again in `GSp₂ₗ(O)` with the same `ν`, its reduction is again in the Siegel
parabolic with the same diagonal blocks, and it has **no stable complement** of the form
`graph X̄` (symmetric or not). -/
theorem siegel_ribet (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    (ρ : G →* Matrix (l ⊕ l) (l ⊕ l) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * J l O * ρ g = (ν g : O) • J l O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0) {b : O} (hb : b ≠ 0) (i₀ j₀ : l)
    (hspan : b • fromBlocks 0 (single i₀ j₀ 1) 0 0 ∈ Submodule.span O (Set.range ρ)) :
    ∃ (e : ℕ) (Y : Matrix l l O) (σ : G →* Matrix (l ⊕ l) (l ⊕ l) O),
      Yᵀ = Y ∧ (latMat ϖ e Y)ᵀ * J l O * latMat ϖ e Y = ϖ ^ e • J l O ∧
      (∀ g, ρ g * latMat ϖ e Y = latMat ϖ e Y * σ g) ∧
      (∀ g, (σ g)ᵀ * J l O * σ g = (ν g : O) • J l O) ∧
      (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
        (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
        (σ g).toBlocks₂₂.map (residue O) = (ρ g).toBlocks₂₂.map (residue O)) ∧
      ¬ ResSplit σ := by
  obtain ⟨e, Y, hYs, hY, hns⟩ := exists_good_not_split hϖ ρ (Q := fun Y => Yᵀ = Y)
    transpose_zero (fun e Y hYs hY hs => symplectic_step hϖ h2 ρ ν hsym hc hYs hY hs) hb i₀ j₀
    hspan
  exact ⟨e, Y, walkRep hϖ ρ hY, hYs, latMat_symplectic e hYs, conj_walkFun ρ hY,
    fun g => (walkFun_reduced hϖ ρ ν hsym hc hYs hY g).1, walkFun_blocks hϖ ρ hc hY, hns⟩

/-! ## The hypothesis over the fraction field -/

omit [IsDiscreteValuationRing O] in
/-- **Clearing denominators**, any size (`RibetWalk.exists_smul_mem_span_of_span_eq_top` for
`M₂`). If `ρ(G)` spans `M_ι(K)` over the fraction field `K`, then `b • M` lies in the `O`-span of
`ρ(G)` for one `b ≠ 0` and every `M`. -/
theorem exists_smul_mem_span_of_span_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] (ρ : G →* Matrix ι ι O)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    ∃ b : O, b ≠ 0 ∧ ∀ M : Matrix ι ι O, b • M ∈ Submodule.span O (Set.range ρ) := by
  have hc : ∀ ij : ι × ι, ∃ c : G →₀ K,
      (c.sum fun g a => a • (ρ g).map (algebraMap O K)) = single ij.1 ij.2 (1 : K) := fun ij =>
    Finsupp.mem_span_range_iff_exists_finsupp.mp (h ▸ Submodule.mem_top)
  choose c hc using hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O)
    (Finset.univ.sigma fun ij => (c ij).support) (fun p => c p.1 p.2)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, ?_⟩
  have hunit : ∀ ij : ι × ι,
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

/-- **Ribet's lemma, block form, for `K[ρ(G)] = M(K)`** (`ρ ⊗ K` absolutely irreducible). -/
theorem block_ribet_of_span_eq_top (hϖ : Irreducible ϖ) (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] [Nonempty n] [Nonempty m] (ρ : G →* Matrix (n ⊕ m) (n ⊕ m) O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    ∃ (P : Matrix (n ⊕ m) (n ⊕ m) O) (σ : G →* Matrix (n ⊕ m) (n ⊕ m) O), P.det ≠ 0 ∧
      (∀ g, ρ g * P = P * σ g) ∧
      (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
        (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
        (σ g).toBlocks₂₂.map (residue O) = (ρ g).toBlocks₂₂.map (residue O)) ∧
      ¬ ResSplit σ := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨j⟩ := ‹Nonempty m›
  exact block_ribet hϖ ρ hc hb i j (hspan _)

/-- **Ribet's lemma for the Siegel parabolic, `K[ρ(G)] = M₂ₗ(K)`** (`ρ ⊗ K` absolutely
irreducible): the conclusion of `siegel_ribet` holds with no span hypothesis. -/
theorem siegel_ribet_of_span_eq_top (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0)
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] [Nonempty l]
    (ρ : G →* Matrix (l ⊕ l) (l ⊕ l) O) (ν : G → Oˣ)
    (hsym : ∀ g, (ρ g)ᵀ * J l O * ρ g = (ν g : O) • J l O)
    (hc : ∀ g, (ρ g).toBlocks₂₁.map (residue O) = 0)
    (h : Submodule.span K (Set.range fun g => (ρ g).map (algebraMap O K)) = ⊤) :
    ∃ (e : ℕ) (Y : Matrix l l O) (σ : G →* Matrix (l ⊕ l) (l ⊕ l) O),
      Yᵀ = Y ∧ (latMat ϖ e Y)ᵀ * J l O * latMat ϖ e Y = ϖ ^ e • J l O ∧
      (∀ g, ρ g * latMat ϖ e Y = latMat ϖ e Y * σ g) ∧
      (∀ g, (σ g)ᵀ * J l O * σ g = (ν g : O) • J l O) ∧
      (∀ g, (σ g).toBlocks₂₁.map (residue O) = 0 ∧
        (σ g).toBlocks₁₁.map (residue O) = (ρ g).toBlocks₁₁.map (residue O) ∧
        (σ g).toBlocks₂₂.map (residue O) = (ρ g).toBlocks₂₂.map (residue O)) ∧
      ¬ ResSplit σ := by
  obtain ⟨b, hb, hspan⟩ := exists_smul_mem_span_of_span_eq_top K ρ h
  obtain ⟨i⟩ := ‹Nonempty l›
  exact siegel_ribet hϖ h2 ρ ν hsym hc hb i i (hspan _)

/-! ## Witness: the Siegel congruence monoid -/

variable (O l) in
/-- **The Siegel congruence monoid** `{M ∈ Sp₂ₗ(O) : C̄ = 0}`, the monoid behind `Γ₀⁽ˡ⁾(ϖ)`. -/
def siegelMonoid : Submonoid (Matrix (l ⊕ l) (l ⊕ l) O) where
  carrier := {M | Mᵀ * J l O * M = J l O ∧ M.toBlocks₂₁.map (residue O) = 0}
  one_mem' := ⟨by simp, by ext i j; simp [toBlocks₂₁]⟩
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_⟩
    · calc (M * N)ᵀ * J l O * (M * N) = Nᵀ * (Mᵀ * J l O * M) * N := by
            rw [transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = J l O := by rw [hM.1, hN.1]
    · have e : (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
        conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N]
        rw [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
      rw [e, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hM.2, hN.2,
        Matrix.zero_mul, Matrix.mul_zero, add_zero]

omit [IsDomain O] [IsDiscreteValuationRing O] [Fintype l] in
theorem transpose_single_self (i : l) : (single i i (1 : O))ᵀ = single i i 1 := by
  ext a b
  simp only [transpose_apply, single_apply]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]

/-- **The Siegel congruence monoid satisfies every hypothesis** of `siegel_ribet`, with `ν = 1` and
`b = 1`: `(1 E_{ii}; 0 1)` lies in it. -/
theorem siegelMonoid_hyps (i : l) :
    (∀ g : siegelMonoid O l, ((siegelMonoid O l).subtype g)ᵀ * J l O *
      (siegelMonoid O l).subtype g = ((1 : Oˣ) : O) • J l O) ∧
    (∀ g : siegelMonoid O l, ((siegelMonoid O l).subtype g).toBlocks₂₁.map (residue O) = 0) ∧
    (1 : O) • fromBlocks 0 (single i i 1) 0 0 ∈
      Submodule.span O (Set.range (siegelMonoid O l).subtype) := by
  refine ⟨fun g => by simpa using g.2.1, fun g => g.2.2, ?_⟩
  have hmem : fromBlocks 1 (single i i (1 : O)) 0 1 ∈ siegelMonoid O l := by
    refine ⟨?_, by simp⟩
    have := latMat_symplectic (ϖ := (1 : O)) 0 (transpose_single_self i)
    simpa [latMat] using this
  have h1 : fromBlocks 0 (single i i (1 : O)) 0 0 =
      fromBlocks 1 (single i i 1) 0 1 - (1 : Matrix (l ⊕ l) (l ⊕ l) O) := by
    rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  rw [one_smul, h1]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩)
    (Submodule.subset_span ⟨1, by simp⟩)

/-- **The Siegel witness.** For `2 ≠ 0` in `k`, the Siegel congruence monoid has a lattice
`latMat ϖ e Y`, `Y` symmetric, on which it acts symplectically with **non-split** reduction in
the Siegel parabolic. -/
theorem siegel_ribet_witness (hϖ : Irreducible ϖ) (h2 : (2 : ResidueField O) ≠ 0) (i : l) :
    ∃ (e : ℕ) (Y : Matrix l l O) (σ : siegelMonoid O l →* Matrix (l ⊕ l) (l ⊕ l) O),
      Yᵀ = Y ∧ (∀ g, (siegelMonoid O l).subtype g * latMat ϖ e Y = latMat ϖ e Y * σ g) ∧
      (∀ g, (σ g)ᵀ * J l O * σ g = J l O) ∧ ¬ ResSplit σ := by
  obtain ⟨hsym, hc, hspan⟩ := siegelMonoid_hyps (O := O) i
  obtain ⟨e, Y, σ, hYs, -, hconj, hσ, -, hns⟩ := siegel_ribet hϖ h2 _ (fun _ => 1) hsym hc
    one_ne_zero i i hspan
  exact ⟨e, Y, σ, hYs, hconj, fun g => by simpa using hσ g, hns⟩

end Symplectic

end TauTrack.LatticeWalks.SiegelWalk
