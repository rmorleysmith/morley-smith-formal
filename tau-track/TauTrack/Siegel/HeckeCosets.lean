module

public import TauTrack.Siegel.Hecke
public import TauTrack.Siegel.FourierUnique
import Mathlib.Tactic

/-!
# Left cosets of `Sp(2n, ℤ)` in `O(m)`: a criterion, and triangular elements

`O(m) = Sim n m` is the set of integral `γ` with `γ J γᵀ = m J`, and `Γ = Sp(2n, ℤ)`.

* `Sim.mk_eq_mk_iff_dvd`: **`Γγ = Γγ'` if and only if every entry of `γ' J γᵀ` is divisible by
  `m`.** Indeed `γ⁻¹ = −J γᵀ J / m`, so `γ' γ⁻¹ = −(γ' J γᵀ) J / m`, and an integral `g` with
  `g γ = γ'` is automatically symplectic (`Sim.exists_smul_eq_of_mul`).
* `Sim.tri A B D`: the element `(A B; 0 D)` of `O(m)`, for `A Dᵀ = m` and `A Bᵀ = B Aᵀ`.
* `Sim.exists_tri`: every coset is the coset of some `Sim.tri A B D`
  (from `Sim.exists_smul_toBlocks₂₁_eq_zero`).
* `Sim.mk_tri_eq_mk_tri_iff`: for triangular elements the criterion reads
  `A' Dᵀ ≡ 0`, `D' Aᵀ ≡ 0`, `B' Aᵀ ≡ A' Bᵀ` modulo `m`, entry by entry.
* `j_of_blocks`, `smul_val_of_blocks`: for `γ = (A B; 0 D)`, `j(γ/√m, Z) = m^{−n/2} det D` and
  `(γ/√m) · Z = (A Z + B) Aᵀ / m`.

Batch S18(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

namespace Sim

/-- If every entry of `γ' J γᵀ` is divisible by `m`, then `Γγ = Γγ'`. -/
theorem mk_eq_mk_of_dvd [NeZero m] (γ γ' : Sim n m)
    (h : ∀ i j, (m : ℤ) ∣ (γ'.1 * J n ℤ * γ.1ᵀ) i j) : Sim.mk γ = Sim.mk γ' := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  set G : Matrix (n ⊕ n) (n ⊕ n) ℤ :=
    Matrix.of fun i j => (γ'.1 * J n ℤ * γ.1ᵀ) i j / (m : ℤ) with hG
  have hGm : γ'.1 * J n ℤ * γ.1ᵀ = (m : ℤ) • G := by
    ext i j
    simp only [hG, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (h i j)]
  have hmul : (-(G * J n ℤ)) * γ.1 = γ'.1 := by
    apply smul_right_injective _ hm
    change (m : ℤ) • (-(G * J n ℤ) * γ.1) = (m : ℤ) • γ'.1
    calc (m : ℤ) • (-(G * J n ℤ) * γ.1) = -(((m : ℤ) • G) * J n ℤ * γ.1) := by
          simp only [Matrix.neg_mul, smul_neg, Matrix.smul_mul]
      _ = -(γ'.1 * J n ℤ * (γ.1ᵀ * J n ℤ * γ.1)) := by
          rw [← hGm]; simp only [Matrix.mul_assoc]
      _ = (m : ℤ) • γ'.1 := by
          rw [γ.transpose_rel, Matrix.mul_smul, Matrix.mul_assoc, J_squared]
          simp
  obtain ⟨g, hg⟩ := exists_smul_eq_of_mul γ γ' _ hmul
  rw [← hg, Sim.mk_smul]

/-- If `Γγ = Γγ'`, every entry of `γ' J γᵀ` is divisible by `m`. -/
theorem dvd_of_mk_eq_mk {γ γ' : Sim n m} (h : Sim.mk γ = Sim.mk γ') (i j : n ⊕ n) :
    (m : ℤ) ∣ (γ'.1 * J n ℤ * γ.1ᵀ) i j := by
  obtain ⟨g, hg⟩ : ∃ g : symplecticGroup n ℤ, g • γ = γ' := by
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g γ'⟩
  have e : γ'.1 * J n ℤ * γ.1ᵀ = (m : ℤ) • (g.1 * J n ℤ) := by
    rw [← hg, smul_val, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ.1, γ.2,
      Matrix.mul_smul]
  rw [e]
  exact ⟨(g.1 * J n ℤ) i j, rfl⟩

/-- **The coset criterion**: `Γγ = Γγ'` if and only if `γ' J γᵀ ≡ 0` modulo `m`. -/
theorem mk_eq_mk_iff_dvd [NeZero m] (γ γ' : Sim n m) :
    Sim.mk γ = Sim.mk γ' ↔ ∀ i j, (m : ℤ) ∣ (γ'.1 * J n ℤ * γ.1ᵀ) i j :=
  ⟨fun h i j => dvd_of_mk_eq_mk h i j, mk_eq_mk_of_dvd γ γ'⟩

/-! ## Triangular elements -/

/-- `(A' B'; 0 D') J (A B; 0 D)ᵀ = (B' Aᵀ − A' Bᵀ, −A' Dᵀ; D' Aᵀ, 0)`. -/
theorem fromBlocks_mul_J_mul_transpose (A B D A' B' D' : Matrix n n ℤ) :
    fromBlocks A' B' 0 D' * J n ℤ * (fromBlocks A B 0 D)ᵀ =
      fromBlocks (B' * Aᵀ - A' * Bᵀ) (-(A' * Dᵀ)) (D' * Aᵀ) 0 := by
  rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [sub_eq_add_neg]

/-- The element `(A B; 0 D)` of `O(m)`. -/
def tri (A B D : Matrix n n ℤ) (h1 : A * Dᵀ = (m : ℤ) • 1) (h2 : A * Bᵀ = B * Aᵀ) : Sim n m :=
  ⟨fromBlocks A B 0 D, by
    have h3 : D * Aᵀ = (m : ℤ) • 1 := by
      have := congrArg transpose h1
      rwa [transpose_mul, transpose_transpose, transpose_smul, transpose_one] at this
    rw [fromBlocks_mul_J_mul_transpose, h1, h2, sub_self, h3, J, fromBlocks_smul]
    simp⟩

theorem tri_val (A B D : Matrix n n ℤ) (h1 : A * Dᵀ = (m : ℤ) • 1) (h2 : A * Bᵀ = B * Aᵀ) :
    (tri A B D h1 h2).1 = fromBlocks A B 0 D := rfl

/-- An element of `O(m)` with vanishing lower left block is a `Sim.tri`. -/
theorem eq_tri_of_toBlocks₂₁ {γ : Sim n m} (hC : γ.1.toBlocks₂₁ = 0) :
    ∃ h1 h2, γ = tri γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₂ h1 h2 := by
  obtain ⟨X, hX⟩ := γ
  change X.toBlocks₂₁ = 0 at hC
  have hXe : X = fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ 0 X.toBlocks₂₂ := by
    rw [← hC, fromBlocks_toBlocks]
  have key : fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ 0 X.toBlocks₂₂ * J n ℤ *
      (fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ 0 X.toBlocks₂₂)ᵀ = (m : ℤ) • J n ℤ := by
    rw [← hXe]; exact hX
  rw [fromBlocks_mul_J_mul_transpose, J, fromBlocks_smul] at key
  obtain ⟨e11, e12, -, -⟩ := fromBlocks_inj.mp key
  have h1 : X.toBlocks₁₁ * X.toBlocks₂₂ᵀ = (m : ℤ) • 1 := by
    have := neg_eq_iff_eq_neg.mp e12
    simpa using this
  have h2 : X.toBlocks₁₁ * X.toBlocks₁₂ᵀ = X.toBlocks₁₂ * X.toBlocks₁₁ᵀ :=
    (sub_eq_zero.mp (by simpa using e11)).symm
  exact ⟨h1, h2, Subtype.ext hXe⟩

/-- **Every coset is the coset of a triangular element.** -/
theorem exists_tri [NeZero m] (q : HeckeQuot n m) :
    ∃ (A B D : Matrix n n ℤ) (h1 : A * Dᵀ = (m : ℤ) • 1) (h2 : A * Bᵀ = B * Aᵀ),
      q = Sim.mk (tri A B D h1 h2) := by
  induction q using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨g, hg⟩ := γ.exists_smul_toBlocks₂₁_eq_zero
    obtain ⟨h1, h2, e⟩ := eq_tri_of_toBlocks₂₁ hg
    exact ⟨_, _, _, h1, h2, by rw [← e]; exact (Sim.mk_smul g γ).symm⟩

/-- The coset criterion for elements with vanishing lower left block. -/
theorem mk_eq_mk_iff_of_blocks [NeZero m] (γ γ' : Sim n m) {A B D A' B' D' : Matrix n n ℤ}
    (hγ : γ.1 = fromBlocks A B 0 D) (hγ' : γ'.1 = fromBlocks A' B' 0 D') :
    Sim.mk γ = Sim.mk γ' ↔
      (∀ i j, (m : ℤ) ∣ (A' * Dᵀ) i j) ∧ (∀ i j, (m : ℤ) ∣ (D' * Aᵀ) i j) ∧
        ∀ i j, (m : ℤ) ∣ (B' * Aᵀ - A' * Bᵀ) i j := by
  rw [mk_eq_mk_iff_dvd, hγ, hγ', fromBlocks_mul_J_mul_transpose]
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have := h (Sum.inl i) (Sum.inr j)
      simpa using this
    · simpa using h (Sum.inr i) (Sum.inl j)
    · simpa using h (Sum.inl i) (Sum.inl j)
  · rintro ⟨ha, hb, hc⟩ (i | i) (j | j)
    · simpa using hc i j
    · simpa using ha i j
    · simpa using hb i j
    · simp

/-- The coset criterion for triangular elements. -/
theorem mk_tri_eq_mk_tri_iff [NeZero m] (A B D A' B' D' : Matrix n n ℤ)
    (h1 : A * Dᵀ = (m : ℤ) • 1) (h2 : A * Bᵀ = B * Aᵀ)
    (h1' : A' * D'ᵀ = (m : ℤ) • 1) (h2' : A' * B'ᵀ = B' * A'ᵀ) :
    Sim.mk (tri A B D h1 h2) = Sim.mk (tri A' B' D' h1' h2') ↔
      (∀ i j, (m : ℤ) ∣ (A' * Dᵀ) i j) ∧ (∀ i j, (m : ℤ) ∣ (D' * Aᵀ) i j) ∧
        ∀ i j, (m : ℤ) ∣ (B' * Aᵀ - A' * Bᵀ) i j :=
  mk_eq_mk_iff_of_blocks _ _ rfl rfl

end Sim

/-! ## The automorphy factor and the action of a triangular element -/

theorem cx_toReal_toBlocks₁₁ [NeZero m] (γ : Sim n m) :
    cx γ.toReal.1.toBlocks₁₁ = ((Real.sqrt m : ℝ) : ℂ)⁻¹ • ci γ.1.toBlocks₁₁ := by
  ext i j
  simp [Sim.toReal_val, cx, ci, toBlocks₁₁]

theorem cx_toReal_toBlocks₁₂ [NeZero m] (γ : Sim n m) :
    cx γ.toReal.1.toBlocks₁₂ = ((Real.sqrt m : ℝ) : ℂ)⁻¹ • ci γ.1.toBlocks₁₂ := by
  ext i j
  simp [Sim.toReal_val, cx, ci, toBlocks₁₂]

theorem cx_toReal_toBlocks₂₂ [NeZero m] (γ : Sim n m) :
    cx γ.toReal.1.toBlocks₂₂ = ((Real.sqrt m : ℝ) : ℂ)⁻¹ • ci γ.1.toBlocks₂₂ := by
  ext i j
  simp [Sim.toReal_val, cx, ci, toBlocks₂₂]

theorem sqrt_inv_mul_sqrt_inv (m : ℕ) [NeZero m] :
    ((Real.sqrt m : ℝ) : ℂ)⁻¹ * ((Real.sqrt m : ℝ) : ℂ)⁻¹ = (m : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m)]
  simp

/-- `j(γ/√m, Z) = (√m)^{−n} det D` for `γ = (A B; 0 D)`. -/
theorem j_of_blocks [NeZero m] (γ : Sim n m) {A B D : Matrix n n ℤ}
    (hγ : γ.1 = fromBlocks A B 0 D) (Z : Matrix n n ℂ) :
    j γ.toReal.1 Z = ((Real.sqrt m : ℝ) : ℂ)⁻¹ ^ Fintype.card n * (D.det : ℂ) := by
  have h0 : γ.1.toBlocks₂₁ = 0 := by rw [hγ, toBlocks_fromBlocks₂₁]
  rw [j_of_toBlocks₂₁ (Sim.toReal_toBlocks₂₁ h0), cx_toReal_toBlocks₂₂, hγ,
    toBlocks_fromBlocks₂₂, det_smul, ci, ← Int.cast_det]

/-- `(γ/√m) · Z = (A Z + B) Aᵀ / m` for `γ = (A B; 0 D)`. -/
theorem smul_val_of_blocks [NeZero m] (γ : Sim n m) {A B D : Matrix n n ℤ}
    (hγ : γ.1 = fromBlocks A B 0 D) (Z : SiegelUpperHalfSpace n) :
    (γ.toReal • Z).1 = (m : ℂ)⁻¹ • ((ci A * Z.1 + ci B) * (ci A)ᵀ) := by
  have h0 : γ.1.toBlocks₂₁ = 0 := by rw [hγ, toBlocks_fromBlocks₂₁]
  rw [smul_val, act_of_toBlocks₂₁ γ.toReal.2 (Sim.toReal_toBlocks₂₁ h0),
    cx_toReal_toBlocks₁₁, cx_toReal_toBlocks₁₂, hγ, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, transpose_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sqrt_inv_mul_sqrt_inv]

/-- The term of the coset of `γ = (A B; 0 D)` in a Hecke sum. -/
theorem heckeTerm_of_blocks [NeZero m] {k : ℤ} (F : SiegelModularForm n k) (γ : Sim n m)
    {A B D : Matrix n n ℤ} (hγ : γ.1 = fromBlocks A B 0 D) (Z : SiegelUpperHalfSpace n) :
    heckeTerm F (Sim.mk γ) Z =
      (((Real.sqrt m : ℝ) : ℂ)⁻¹ ^ Fintype.card n * (D.det : ℂ)) ^ (-k) * F (γ.toReal • Z) := by
  rw [heckeTerm_mk_apply, j_of_blocks γ hγ]

end TauTrack.Siegel
