module

public import TauTrack.WeilClasses.HodgeOnProduct
public import TauTrack.WeilSeed.Member
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-!
# `X × X̂` in `K`-coordinates: S47's member `seedP Z`

S48 stage 6(d) (`WeilClasses/HodgeOnProduct.lean`) works on `X × X̂` in its own coordinates: `V = M* ⊕ M = ℝ^{(n ⊕ n) ⊕ (n ⊕ n)}` with
the complex structure `dualJ M` and the action `η = etaMat n d` of `√−d`. S47 (`WeilClasses/Family.lean`) works in
`K`-coordinates: `V = ℂ^{p+q}`, `√−d` acting as `√d·i`, and the members `Jfam p q P`. This file is the bridge.

* `kMat d`: **the `K`-coordinates** `Φ(x, m) = m − i√d·Jx` of `V = M* ⊕ M`, as a complex `(n ⊕ n) × V` matrix.
* `kMat_mul_eta`: **`Φ ∘ η = i√d·Φ`** (`d ≥ 0`): `Φ` turns the action of `√−d` into multiplication by `√d·i`.
* `kMat_mul_dualJ`: **`Φ ∘ J_{X × X̂} = M ∘ Φ`** when `M² = −1` and `M` preserves the symplectic form. In
  `K`-coordinates the complex structure of `X × X̂` is the real matrix `M` itself, acting on `ℂ^{n ⊕ n}`.
* `kMat_mulVec_injective`: `Φ` is injective for `d > 0` (real dimension `4n` on both sides, so an isomorphism).
* `lefAct_kLinear_det_one`: **`g ∈ Sp(M)`, acting by `(x, m) ↦ (g^{-T}x, gm)`, commutes with `√−d`, is `g` in
  `K`-coordinates, and has `K`-determinant 1.** Hence (`[hand]`: the `K`-volume form is multiplied by the
  `K`-determinant) it fixes the Weil classes; this group contains the Lefschetz group of `X × X̂` for every `Z`
  (`[hand]`), so by Milne's theorem (J. S. Milne, "Lefschetz classes on abelian varieties", Duke Math. J. 96 (1999),
  `[memory]`) the Weil classes of the seed are Lefschetz classes. A shorter route needs no Milne: S48's `weil_mem` puts
  the Weil classes of `WeilClasses/HodgeOnProduct.lean` in `ℝ[A, B, π]`, and `A`, `B`, `π` are divisor classes (`[hand]`).
* `seed_member`: **for `d > 0`, `X × X̂` with its `ℚ(√−d)`-action is S47's member `seedP Z`**: `Φ` is injective
  (an isomorphism of real `4k`-dimensional spaces), `Φ ∘ η = i√d·Φ` and `Φ ∘ J_{X × X̂} = Jfam k k (seedP Z) ∘ Φ`, with
  `det (seedP Z)` a unit. That `Φ` carries the Weil classes of `WeilClasses/HodgeOnProduct.lean` to the `weilRe/weilIm` of
  `WeilSeed/MarkmanShape.lean` is `[script]`
  (S48 stage 6(a)), not Lean.

Nothing here makes a class algebraic. S51 stage 13 (`docs/batches/S51-progress.md`).
-/

@[expose] public section

namespace TauTrack.WeilSeed

open Matrix Complex TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.WeilClasses TauTrack.Siegel

/-! ### The `K`-coordinates of `M* ⊕ M` -/

section KCoord

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The `K`-coordinates** `Φ(x, m) = m − i√d·Jx` of `V = M* ⊕ M`. -/
noncomputable def kMat (d : ℝ) : Matrix (n ⊕ n) ((n ⊕ n) ⊕ (n ⊕ n)) ℂ :=
  fromCols ((-(I * (Real.sqrt d : ℂ))) • cx (J n ℝ)) 1

theorem smul_fromCols' {m n₁ n₂ : Type*} (c : ℂ) (A : Matrix m n₁ ℂ) (B : Matrix m n₂ ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> rfl

theorem cx_J_mul_cx_J : cx (J n ℝ) * cx (J n ℝ) = -1 := by
  rw [← cx_mul, J_squared, cx_neg, cx_one]

theorem cx_smul (c : ℝ) (A : Matrix n n ℝ) : cx (c • A) = (c : ℂ) • cx A := by
  ext i j; simp [cx]

/-- **`Φ ∘ η = i√d·Φ`**: in `K`-coordinates, `η = √−d` acts as multiplication by `√d·i`. -/
theorem kMat_mul_eta {d : ℝ} (hd : 0 ≤ d) :
    kMat (n := n) d * (TauTrack.WeilClasses.etaMat n d).map Complex.ofReal = (I * (Real.sqrt d : ℂ)) • kMat (n := n) d := by
  have hs : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = d := by
    rw [← ofReal_mul, Real.mul_self_sqrt hd]
  rw [kMat, TauTrack.WeilClasses.etaMat, cx_fromBlocks, fromCols_mul_fromBlocks, smul_fromCols', cx_smul, cx_zero]
  congr 1
  · rw [Matrix.mul_zero, zero_add, Matrix.one_mul, smul_smul]
    congr 1
    linear_combination -hs + ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)) * I_mul_I
  · rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, cx_J_mul_cx_J, smul_neg, ← neg_smul, neg_neg]

/-- **`Φ ∘ J_{X × X̂} = M ∘ Φ`**: in `K`-coordinates the complex structure `dualJ M` of `X × X̂` is the real matrix `M`
acting on `ℂ^{n ⊕ n}`, when `M² = −1` and `M` preserves the symplectic form. -/
theorem kMat_mul_dualJ {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M * M = -1) (hinv : Mᵀ * J n ℝ * M = J n ℝ) (d : ℝ) :
    kMat (n := n) d * (TauTrack.WeilClasses.dualJ M).map Complex.ofReal = cx M * kMat (n := n) d := by
  have h1 : M * J n ℝ * Mᵀ = J n ℝ := SymplecticGroup.mem_iff.1 (SymplecticGroup.mem_iff'.2 hinv)
  have h2 : -(J n ℝ * Mᵀ) = M * J n ℝ := by
    have := congrArg (fun X => M * X) h1
    simp only [← Matrix.mul_assoc, hM, Matrix.neg_mul, Matrix.one_mul] at this
    exact this
  rw [kMat, TauTrack.WeilClasses.dualJ, cx_fromBlocks, fromCols_mul_fromBlocks, mul_fromCols, cx_zero, cx_neg]
  congr 1
  · rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, ← cx_mul, ← cx_mul, ← cx_neg,
      h2]
  · rw [Matrix.mul_zero, zero_add, Matrix.one_mul, Matrix.mul_one]

/-- **`Φ` is injective** for `d > 0`: from `m − i√d·Jx = 0` with `x`, `m` real, `m = 0` and `Jx = 0`, so `x = 0`. -/
theorem kMat_mulVec_injective {d : ℝ} (hd : 0 < d) :
    Function.Injective fun v : (n ⊕ n) ⊕ (n ⊕ n) → ℝ => kMat (n := n) d *ᵥ (fun k => (v k : ℂ)) := by
  intro v w h
  have hsq : (Real.sqrt d) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  -- the two real parts of `Φ v`, as real vectors
  have key : ∀ u : (n ⊕ n) ⊕ (n ⊕ n) → ℝ, ∀ j,
      (kMat (n := n) d *ᵥ (fun k => (u k : ℂ))) j =
        ((u (Sum.inr j) : ℝ) : ℂ) - I * ((Real.sqrt d * (J n ℝ *ᵥ (fun k => u (Sum.inl k))) j : ℝ) : ℂ) := by
    intro u j
    rw [kMat, fromCols_mulVec]
    simp only [Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, one_mulVec]
    have : (cx (J n ℝ) *ᵥ fun k => ((u (Sum.inl k) : ℝ) : ℂ)) j =
        (((J n ℝ *ᵥ fun k => u (Sum.inl k)) j : ℝ) : ℂ) := by
      simp [cx, mulVec, dotProduct]
    simp only [Function.comp_def, this]
    push_cast
    ring
  have hre : ∀ j, v (Sum.inr j) = w (Sum.inr j) := by
    intro j
    have := congrArg Complex.re (congrFun h j)
    simp only [key] at this
    simpa using this
  have him : ∀ j, (J n ℝ *ᵥ fun k => v (Sum.inl k)) j = (J n ℝ *ᵥ fun k => w (Sum.inl k)) j := by
    intro j
    have := congrArg Complex.im (congrFun h j)
    simp only [key] at this
    simp at this
    rcases this with h' | h'
    · exact h'
    · exact absurd h' hsq
  have hJ : (J n ℝ *ᵥ fun k => v (Sum.inl k)) = (J n ℝ *ᵥ fun k => w (Sum.inl k)) := funext him
  have hx : (fun k => v (Sum.inl k)) = (fun k => w (Sum.inl k)) := by
    have := congrArg (fun y => J n ℝ *ᵥ y) hJ
    simp only [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, neg_inj] at this
    exact this
  funext k
  rcases k with k | k
  · exact congrFun hx k
  · exact hre k

/-! ### The seed's Lefschetz group fixes the Weil classes

`g ∈ Sp(M)` acts on `X × X̂` by `(x, m) ↦ (g^{-T}x, gm)`. The three facts below say that this action commutes with
`√−d`, that in `K`-coordinates it is the real matrix `g`, and that its `K`-determinant is `det g = 1`. The `K`-volume
form `Ω` (whose real and imaginary parts are the Weil classes) is multiplied by the `K`-determinant, so `Re Ω`, `Im Ω`
are fixed by `Sp(M)` acting diagonally. That group contains the Lefschetz group of `X × X̂` for every `Z`, which is
the input to Milne's theorem (Lefschetz classes are the invariants of the Lefschetz group). -/

/-- The action of `g` on `V = M* ⊕ M`: `(x, m) ↦ (g^{-T}x, gm)`. -/
noncomputable def lefAct (g : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) ((n ⊕ n) ⊕ (n ⊕ n)) ℝ :=
  fromBlocks (g⁻¹)ᵀ 0 0 g

theorem J_mul_inv_transpose {g : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hg : g ∈ symplecticGroup n ℝ) :
    J n ℝ * (g⁻¹)ᵀ = g * J n ℝ := by
  have hu : IsUnit gᵀ.det := by rw [det_transpose]; exact SymplecticGroup.symplectic_det hg
  have h := SymplecticGroup.mem_iff.1 hg
  rw [transpose_nonsing_inv]
  calc J n ℝ * (gᵀ)⁻¹ = g * J n ℝ * gᵀ * (gᵀ)⁻¹ := by rw [h]
    _ = g * J n ℝ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

theorem J_mul_eq_inv_transpose_mul {g : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hg : g ∈ symplecticGroup n ℝ) :
    J n ℝ * g = (g⁻¹)ᵀ * J n ℝ := by
  have hu : IsUnit gᵀ.det := by rw [det_transpose]; exact SymplecticGroup.symplectic_det hg
  have h := SymplecticGroup.mem_iff'.1 hg
  rw [transpose_nonsing_inv]
  calc J n ℝ * g = (gᵀ)⁻¹ * (gᵀ * J n ℝ * g) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = (gᵀ)⁻¹ * J n ℝ := by rw [h]

/-- `g ∈ Sp(M)` commutes with `√−d` on `X × X̂`. -/
theorem etaMat_comm_lefAct {g : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hg : g ∈ symplecticGroup n ℝ) (d : ℝ) :
    TauTrack.WeilClasses.etaMat n d * lefAct g = lefAct g * TauTrack.WeilClasses.etaMat n d := by
  rw [TauTrack.WeilClasses.etaMat, lefAct, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    J_mul_inv_transpose hg, J_mul_eq_inv_transpose_mul hg, smul_zero]

/-- In `K`-coordinates, `g ∈ Sp(M)` acting on `X × X̂` is the real matrix `g`. -/
theorem kMat_mul_lefAct {g : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hg : g ∈ symplecticGroup n ℝ) (d : ℝ) :
    kMat (n := n) d * (lefAct g).map Complex.ofReal = cx g * kMat (n := n) d := by
  rw [kMat, lefAct, cx_fromBlocks, fromCols_mul_fromBlocks, mul_fromCols, cx_zero]
  congr 1
  · rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, ← cx_mul, ← cx_mul, J_mul_inv_transpose hg]
  · rw [Matrix.mul_zero, zero_add, Matrix.one_mul, Matrix.mul_one]

/-- **`Sp(M)` acts on `X × X̂` `K`-linearly with `K`-determinant 1**: it commutes with `√−d`, it is the real matrix
`g` in `K`-coordinates, and `det g = 1`. So it fixes the `K`-volume form, whose real and imaginary parts are the Weil
classes. -/
theorem lefAct_kLinear_det_one {g : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hg : g ∈ symplecticGroup n ℝ) (d : ℝ) :
    TauTrack.WeilClasses.etaMat n d * lefAct g = lefAct g * TauTrack.WeilClasses.etaMat n d ∧
      kMat (n := n) d * (lefAct g).map Complex.ofReal = cx g * kMat (n := n) d ∧ (cx g).det = 1 := by
  refine ⟨etaMat_comm_lefAct hg d, kMat_mul_lefAct hg d, ?_⟩
  rw [det_cx, SymplecticGroup.det_eq_one hg, ofReal_one]

end KCoord

section Seed

variable {k : ℕ}

/-- **The seed `X × X̂`, with its `ℚ(√−d)`-action, is S47's member `seedP Z`** (`d > 0`). The `K`-coordinates `Φ`
are injective, in them `η = √−d` is `√d·i`, and the complex structure of `X × X̂` is `Jfam k k (seedP Z)`, a member
of signature `(k, k)` with invertible `seedP Z`. -/
theorem seed_member (Z : SiegelUpperHalfSpace (Fin k)) {d : ℝ} (hd : 0 < d) :
    Function.Injective (fun v : (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k) → ℝ =>
      kMat (n := Fin k) d *ᵥ (fun j => (v j : ℂ))) ∧
    IsUnit (seedP Z).det ∧
      kMat (n := Fin k) d * (TauTrack.WeilClasses.etaMat (Fin k) d).map Complex.ofReal =
        (I * (Real.sqrt d : ℂ)) • kMat (n := Fin k) d ∧
      kMat (n := Fin k) d * (TauTrack.WeilClasses.dualJ (TauTrack.CyclesOnTori.siegelJ Z)).map Complex.ofReal =
        Jfam k k (seedP Z) * kMat (n := Fin k) d := by
  refine ⟨kMat_mulVec_injective hd, isUnit_det_seedP Z, kMat_mul_eta hd.le, ?_⟩
  rw [jfam_seedP]
  exact kMat_mul_dualJ (TauTrack.WeilClasses.siegelJ_mul_self Z) (TauTrack.WeilClasses.siegelJ_symplectic Z) d

end Seed

end TauTrack.WeilSeed
