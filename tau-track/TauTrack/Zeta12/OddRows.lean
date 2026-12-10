module

public import TauTrack.Zeta12.AllGenera

/-!
# `H^n(E^a)` in every degree: the Hodge rows and the CM forms `f_{ψ^j}`

`AllGenera.lean` treats the classes `e_R ∧ f_S` with `|R| = |S|` (the Hodge classes). Here we keep
all of `H^n(E^a) = Λⁿ(H¹)^{⊕a}`: its basis is `e_R ∧ f_S` with `|R| + |S| = n`. At a split prime
`𝔭 = (π)` of the CM field the class `e_R ∧ f_S` is an eigenvector with eigenvalue
`ψ(π)^{|R|} ψ̄(π)^{|S|} = p^{min} · ψ(π)^{±j}`, `j = ||R| − |S||`; at an inert prime Frobenius
swaps `R ↔ S`. So the block `{|R| = r, |S| = s}` together with its swap `{|R| = s, |S| = r}`
carries the Galois representation of the CM newform `f_{ψ^j}` (weight `j + 1`), Tate-twisted,
`C(a, r)·C(a, s)` times, and the diagonal block `r = s` carries the Hodge rows of `AllGenera`.

* `card_cohIdx`: `#{(R, S) : |R| + |S| = n} = C(2a, n)`, the Betti number (Vandermonde).
* `card_cohIdx_eq_sum`: the same count block by block, `Σ_{r+s=n} C(a,r)·C(a,s)`.
* `dim_split`: **`C(2a, n) = [n even]·C(a, n/2)² + 2·Σ_{s<r, r+s=n} C(a,r)·C(a,s)`**: the Hodge
  block plus each CM form `f_{ψ^{r−s}}` with multiplicity `C(a,r)·C(a,s)`, of dimension 2.
* `swap_fixed_eq_empty_of_odd`: **in odd degree an inert Frobenius fixes no basis class**, so its
  trace on `H^n(E^a)` is 0; every piece of odd cohomology is a CM form, never a Hodge row.
* `swap_fixed_both_eq_empty_of_odd`: the same on `E_i^a × E_ρ^b` for a prime inert in both
  `ℚ(i)` and `ℚ(√−3)` (`p ≡ 11 mod 12`).

Reading (not formalised here): the `L`-function of `H^n(E^a)` is `∏ L(f_{ψ^{r−s}}, s − s₀)^{C(a,r)C(a,s)}` times the
Hodge rows; its centre (`n` odd) is the centre of each `f_{ψ^j}`. The central orders are the
analytic side of the Beilinson–Bloch conjecture for these varieties (the BSD conjecture when
`n = 1`); `scripts/numerics/zeta12_psi_central.py` computes them exactly by modular symbols.
-/

@[expose] public section

namespace TauTrack.Zeta12

open Finset

/-- The basis `{(R, S) : |R| + |S| = n}` of `H^n(E^a)`. -/
def cohIdx (a n : ℕ) : Finset (Finset (Fin a) × Finset (Fin a)) :=
  (univ ×ˢ univ).filter fun x ↦ x.1.card + x.2.card = n

/-- The block `{|R| = r, |S| = s}`: `C(a, r)·C(a, s)` classes of character `ψ^r ψ̄^s`. -/
def psiBlock (a r s : ℕ) : Finset (Finset (Fin a) × Finset (Fin a)) :=
  (univ.powersetCard r) ×ˢ (univ.powersetCard s)

theorem card_psiBlock (a r s : ℕ) : (psiBlock a r s).card = a.choose r * a.choose s := by
  rw [psiBlock, card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]

theorem card_cohIdx_eq_sum (a n : ℕ) :
    (cohIdx a n).card = ∑ rs ∈ antidiagonal n, a.choose rs.1 * a.choose rs.2 := by
  rw [card_eq_sum_card_fiberwise (f := fun x ↦ (x.1.card, x.2.card)) (t := antidiagonal n)]
  · refine sum_congr rfl fun rs hrs ↦ ?_
    rw [← card_psiBlock]
    congr 1
    ext ⟨R, S⟩
    simp only [cohIdx, psiBlock, mem_filter, mem_product, mem_univ, true_and, mem_powersetCard,
      subset_univ, Prod.ext_iff]
    rw [HasAntidiagonal.mem_antidiagonal] at hrs
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2, hrs], h1, h2⟩
  · intro x hx
    simp only [cohIdx, coe_filter, Set.mem_ofPred_eq] at hx
    simpa [HasAntidiagonal.mem_antidiagonal] using hx.2

/-- **The Betti number**: `dim H^n(E^a) = C(2a, n)`. -/
theorem card_cohIdx (a n : ℕ) : (cohIdx a n).card = (2 * a).choose n := by
  rw [card_cohIdx_eq_sum, two_mul, Nat.add_choose_eq]

/-- **In odd degree an inert Frobenius fixes no basis class**: `(R, S) ↦ (S, R)` has no fixed
point with `|R| + |S|` odd. -/
theorem swap_fixed_eq_empty_of_odd (a n : ℕ) (hn : Odd n) :
    (cohIdx a n).filter (fun x ↦ x.1 = x.2) = ∅ := by
  refine filter_eq_empty_iff.mpr fun x hx hxe ↦ ?_
  simp only [cohIdx, mem_filter] at hx
  rw [hxe] at hx
  exact (Nat.not_even_iff_odd.mpr hn) ⟨x.2.card, hx.2.symm⟩

/-- The basis of `H^n(E_i^a × E_ρ^b)`: `(R, S, U, V)` with `|R| + |S| + |U| + |V| = n`. -/
def cohIdx₂ (a b n : ℕ) :
    Finset ((Finset (Fin a) × Finset (Fin a)) × (Finset (Fin b) × Finset (Fin b))) :=
  (univ ×ˢ univ).filter fun x ↦ x.1.1.card + x.1.2.card + x.2.1.card + x.2.2.card = n

/-- **At a prime inert in both CM fields, odd cohomology of `E_i^a × E_ρ^b` has trace 0**: the
double swap has no fixed basis class. -/
theorem swap_fixed_both_eq_empty_of_odd (a b n : ℕ) (hn : Odd n) :
    (cohIdx₂ a b n).filter (fun x ↦ x.1.1 = x.1.2 ∧ x.2.1 = x.2.2) = ∅ := by
  refine filter_eq_empty_iff.mpr fun x hx hxe ↦ ?_
  simp only [cohIdx₂, mem_filter] at hx
  rw [hxe.1, hxe.2] at hx
  exact (Nat.not_even_iff_odd.mpr hn) ⟨x.1.2.card + x.2.2.card, by omega⟩

/-- **The split of `H^n(E^a)`**: the diagonal (Hodge) block plus two blocks, swapped by an inert
Frobenius, for each CM form `f_{ψ^{r−s}}`, `s < r`. -/
theorem dim_split (a n : ℕ) :
    (2 * a).choose n =
      (if Even n then a.choose (n / 2) ^ 2 else 0) +
        2 * ∑ rs ∈ (antidiagonal n).filter (fun rs ↦ rs.2 < rs.1),
          a.choose rs.1 * a.choose rs.2 := by
  rw [← card_cohIdx, card_cohIdx_eq_sum]
  set g : ℕ × ℕ → ℕ := fun rs ↦ a.choose rs.1 * a.choose rs.2
  have hsymm : ∑ rs ∈ (antidiagonal n).filter (fun rs ↦ rs.1 < rs.2), g rs =
      ∑ rs ∈ (antidiagonal n).filter (fun rs ↦ rs.2 < rs.1), g rs := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · intro rs h; simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at h ⊢
      exact ⟨by rw [Prod.fst_swap, Prod.snd_swap, add_comm, h.1], h.2⟩
    · intro rs h; simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at h ⊢
      exact ⟨by rw [Prod.fst_swap, Prod.snd_swap, add_comm, h.1], h.2⟩
    · intro rs _; simp [g, mul_comm]
  have hdiag : ∑ rs ∈ (antidiagonal n).filter (fun rs ↦ rs.1 = rs.2), g rs =
      if Even n then a.choose (n / 2) ^ 2 else 0 := by
    split_ifs with he
    · obtain ⟨m, rfl⟩ := he
      have : (antidiagonal (m + m)).filter (fun rs ↦ rs.1 = rs.2) = {(m, m)} := by
        ext ⟨r, s⟩
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_singleton, Prod.mk.injEq]
        omega
      rw [this, sum_singleton]
      simp [g, sq, show (m + m) / 2 = m by omega]
    · refine sum_eq_zero fun rs h ↦ ?_
      simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at h
      exact absurd ⟨rs.1, by omega⟩ he
  rw [← hdiag, two_mul]
  nth_rewrite 2 [← hsymm]
  rw [← sum_filter_add_sum_filter_not (antidiagonal n) (fun rs ↦ rs.1 = rs.2),
    ← sum_filter_add_sum_filter_not ((antidiagonal n).filter fun rs ↦ ¬rs.1 = rs.2)
      (fun rs ↦ rs.2 < rs.1), filter_filter, filter_filter]
  congr 2
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext rs; simp only [mem_filter]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by omega, h'⟩
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext rs; simp only [mem_filter]; constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by omega, by omega⟩

end TauTrack.Zeta12
