module

public import TauTrack.Siegel.Generation
import Mathlib.Tactic

/-!
# Triangular representatives for integral matrices of similitude `m`

`exists_mul_toBlocks₂₁_eq_zero`: if `γ` is an integral `2n × 2n` matrix with `γᵀ J γ = m J`,
then there is `h ∈ Sp(2n, ℤ)` such that `h γ = (A B; 0 D)`, that is, the lower left block of
`h γ` vanishes. (van der Geer, *Siegel modular forms*, arXiv:math/0605346, Lemma 16.1, states
this for `m ≠ 0`; the proof below does not need `m ≠ 0`.)

## Proof

Only the first `n` columns `V i = γ e_i` matter, and of the hypothesis only that they are
pairwise orthogonal for the symplectic form (`V i ⬝ J V i' = 0`).

`Generation.clear_aux` is an induction on the number of indices *not* in a set `s` of "frozen"
indices. The invariant for `s` is

  `e_j ∈ W^{⊥⊥}` for all `j ∈ s`,

where `W` is the span of the columns and `⊥` is taken for the ordinary dot product: every
integral `u` with `u ⬝ V i = 0` for all `i` has `u ⬝ e_j = 0`.

* If every column already has zero lower half, we are done.
* Otherwise take a column `v = V i = (a, c)` with `c ≠ 0`. Because `J v` is orthogonal to all
  columns, the invariant gives `c j = 0` for `j ∈ s`.
* `reach_clear` (the Euclidean descent of `Generation.lean`, which fixes `e_j` for `j ∈ s`)
  moves `v` to `(a', 0)`, and `GLReach.descent` then moves it to `(b, 0)` where `b` has at most
  one non-zero entry outside `s`. Let `h` be the element of `Sp(2n, ℤ)` used; it fixes `e_j` for
  `j ∈ s`.
* `b` has a non-zero entry `b l`, `l ∉ s`: otherwise `(b, 0)` is a combination of the `e_j`,
  `j ∈ s`, so it is fixed by `h`, so `v = (b, 0)`, contradicting `c ≠ 0`.
* The invariant holds for `insert l s` and the columns `h V i`: for `j ∈ s` because `h` fixes
  `e_j`; for `l` because `h v = ∑_{j ∈ s} b j e_j + b l e_l` and `b l ≠ 0`.

When `s` is everything, the second step shows that every column has zero lower half.

Batch S18(a) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Generation

theorem elim_eq_sum (b : n → ℤ) : (Sum.elim b 0 : n ⊕ n → ℤ) = ∑ j, b j • e j := by
  ext x
  rcases x with x | x
  · simp [e, Finset.sum_apply, Pi.single_apply]
  · simp [e, Finset.sum_apply]

theorem dotProduct_e (u : n ⊕ n → ℤ) (j : n) : u ⬝ᵥ e j = u (Sum.inl j) := by
  rw [e_eq_single, dotProduct_single_one]

theorem J_mulVec_elim (a c : n → ℤ) : J n ℤ *ᵥ Sum.elim a c = Sum.elim (-c) a := by
  rw [J, fromBlocks_mulVec]
  simp [neg_mulVec]

/-- Elements of `Sp(2n, ℤ)` preserve the symplectic form. -/
theorem dot_J_mulVec (h : symplecticGroup n ℤ) (v w : n ⊕ n → ℤ) :
    (h.1 *ᵥ v) ⬝ᵥ (J n ℤ *ᵥ (h.1 *ᵥ w)) = v ⬝ᵥ (J n ℤ *ᵥ w) := by
  have hJ : h.1ᵀ * J n ℤ * h.1 = J n ℤ := SymplecticGroup.mem_iff'.mp h.2
  rw [← vecMul_transpose h.1 v, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hJ]

/-- The induction behind `exists_mul_toBlocks₂₁_eq_zero`; see the file header. -/
theorem clear_aux : ∀ (N : ℕ) (s : Finset n) (V : n → n ⊕ n → ℤ), sᶜ.card = N →
    (∀ i i', V i ⬝ᵥ (J n ℤ *ᵥ V i') = 0) →
    (∀ j ∈ s, ∀ u : n ⊕ n → ℤ, (∀ i, u ⬝ᵥ V i = 0) → u ⬝ᵥ e j = 0) →
    ∃ h : symplecticGroup n ℤ, ∀ i x, (h.1 *ᵥ V i) (Sum.inr x) = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s V hN hiso hP
    by_cases hdone : ∀ i x, V i (Sum.inr x) = 0
    · exact ⟨1, fun i x => by rw [Submonoid.coe_one, one_mulVec]; exact hdone i x⟩
    push Not at hdone
    obtain ⟨i, x₀, hx₀⟩ := hdone
    have hV : V i = Sum.elim (V i ∘ Sum.inl) (V i ∘ Sum.inr) := (Sum.elim_comp_inl_inr (V i)).symm
    have hcs : ∀ j ∈ s, (V i ∘ Sum.inr) j = 0 := by
      intro j hj
      have h1 := hP j hj (J n ℤ *ᵥ V i) (fun i' => by rw [dotProduct_comm]; exact hiso i' i)
      rw [dotProduct_e, hV, J_mulVec_elim] at h1
      simpa using h1
    obtain ⟨a', c', hr, hc0, hcx⟩ := reach_clear s sᶜ (by simp) (V i ∘ Sum.inl) (V i ∘ Sum.inr)
    have hc' : c' = 0 := by
      funext x
      by_cases hx : x ∈ s
      · rw [hcx x (by simpa using hx), hcs x hx]; rfl
      · exact hc0 x (by simpa using hx)
    subst hc'
    obtain ⟨b, ⟨U, hU, rfl⟩, hb2⟩ := GLReach.descent s a'
    have hr2 := hr.trans (reach_U U hU a' 0)
    rw [mulVec_zero, ← hV] at hr2
    obtain ⟨h, hh, hv⟩ := hr2
    have hfix : ∀ j ∈ s, h.1 *ᵥ e j = e j := hh.2
    obtain ⟨l, hl, hbl⟩ : ∃ l, l ∉ s ∧ (U.1 *ᵥ a') l ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : h.1 *ᵥ (Sum.elim (U.1 *ᵥ a') 0) = Sum.elim (U.1 *ᵥ a') 0 := by
        rw [elim_eq_sum, mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ s
        · rw [mulVec_smul, hfix j hj]
        · rw [hall j hj, zero_smul, mulVec_zero]
      have h2 : V i = Sum.elim (U.1 *ᵥ a') 0 := by
        have := congrArg (fun w => (h⁻¹).1 *ᵥ w) (hv.trans h1.symm)
        simpa only [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
          one_mulVec] using this
      exact hx₀ (by rw [h2]; rfl)
    have hbz : ∀ x, x ∉ s → x ≠ l → (U.1 *ᵥ a') x = 0 := fun x hx hxl =>
      (hb2 x hx l hl hxl).resolve_right hbl
    have hcard : (insert l s)ᶜ.card < N := by
      rw [← hN]
      exact Finset.card_lt_card (Finset.compl_ssubset_compl.mpr (Finset.ssubset_insert hl))
    have hP' : ∀ j ∈ s, ∀ u : n ⊕ n → ℤ, (∀ i', u ⬝ᵥ (h.1 *ᵥ V i') = 0) → u ⬝ᵥ e j = 0 := by
      intro j hj u hu
      have h1 := hP j hj (u ᵥ* h.1) (fun i' => by rw [← dotProduct_mulVec]; exact hu i')
      rwa [← dotProduct_mulVec, hfix j hj] at h1
    obtain ⟨h', hh'⟩ := ih _ hcard (insert l s) (fun i' => h.1 *ᵥ V i') rfl
      (fun i₁ i₂ => by rw [dot_J_mulVec]; exact hiso i₁ i₂)
      (by
        intro j hj u hu
        rcases Finset.mem_insert.mp hj with hjl | hj
        · rw [hjl]
          have h1 := hu i
          rw [hv, elim_eq_sum, dotProduct_sum, Finset.sum_eq_single l] at h1
          · rw [dotProduct_smul, smul_eq_mul] at h1
            exact (mul_eq_zero.mp h1).resolve_left hbl
          · intro x _ hxl
            by_cases hx : x ∈ s
            · rw [dotProduct_smul, hP' x hx u hu, smul_zero]
            · rw [hbz x hx hxl, zero_smul, dotProduct_zero]
          · intro hl'
            exact absurd (Finset.mem_univ l) hl'
        · exact hP' j hj u hu)
    exact ⟨h' * h, fun i' x => by rw [Submonoid.coe_mul, ← mulVec_mulVec]; exact hh' i' x⟩

end Generation

/-- **Triangular representatives.** An integral matrix `γ` with `γᵀ J γ = m J` can be multiplied
on the left by an element of `Sp(2n, ℤ)` so that its lower left block vanishes. -/
theorem exists_mul_toBlocks₂₁_eq_zero {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ} {m : ℤ}
    (hγ : γᵀ * J n ℤ * γ = m • J n ℤ) :
    ∃ h : symplecticGroup n ℤ, (h.1 * γ).toBlocks₂₁ = 0 := by
  have hiso : ∀ i i', (γ *ᵥ Generation.e i) ⬝ᵥ (J n ℤ *ᵥ (γ *ᵥ Generation.e i')) = 0 := by
    intro i i'
    rw [← vecMul_transpose γ (Generation.e i), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      hγ, smul_mulVec, dotProduct_smul,
      show Generation.e i' = Sum.elim (Pi.single i' 1) 0 from rfl, Generation.J_mulVec_elim,
      dotProduct_comm, Generation.dotProduct_e]
    simp
  obtain ⟨h, hh⟩ := Generation.clear_aux _ ∅ (fun i => γ *ᵥ Generation.e i) rfl hiso (by simp)
  refine ⟨h, ?_⟩
  ext x i
  have := hh i x
  rw [mulVec_mulVec, Generation.mulVec_e] at this
  exact this

end TauTrack.Siegel
