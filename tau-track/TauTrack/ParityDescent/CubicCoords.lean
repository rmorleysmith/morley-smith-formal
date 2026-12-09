module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
public import Mathlib.Tactic

/-!
# Coordinates in a cubic algebra, and a counting lemma

For a monic cubic `g` over a field `L`, every element `s` of `L[T]⧸(g)` has
`4s = U + Vθ + Wθ²` with `θ = 2T`, and `1`, `θ`, `θ²` are independent. These are the coordinates
in which the descent classes of the curves `y² + y = cubic` become pairs of quadrics
(`Rank11`, `Selmer11`, `Parity37`).

`two_mul_card_le_of_notMem`: a subgroup `H ≤ N` that misses an element of `N` has at most half
its size.

S52 step 1(d) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Polynomial

namespace TauTrack.ParityDescent

variable {L : Type*} [Field L] {g : L[X]}

/-- Coordinates in a cubic algebra: `4s = U + Vθ + Wθ²`, `θ = 2T`. -/
theorem exists_coords_cubic (hg : g.Monic) (hd : g.natDegree = 3) (s : AdjoinRoot g) :
    ∃ U V W : L, 4 * s = algebraMap L (AdjoinRoot g) U +
      algebraMap L (AdjoinRoot g) V * (2 * AdjoinRoot.root g) +
      algebraMap L (AdjoinRoot g) W * (2 * AdjoinRoot.root g) ^ 2 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk g (p %ₘ g) = AdjoinRoot.mk g p := by
    have h := AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ g).degree ≤ 2 := by
    have h1 : g ≠ 1 := fun h ↦ by
      rw [h, natDegree_one] at hd
      exact absurd hd (by norm_num)
    have h := natDegree_modByMonic_lt p hg h1
    rw [hd] at h
    have h2 : (p %ₘ g).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L, p %ₘ g = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨4 * c0, 2 * c1, c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
    map_ofNat]
  ring

/-- `1`, `θ`, `θ²` are linearly independent in a cubic algebra. -/
theorem coords_eq_zero_cubic [CharZero L] (hd : g.natDegree = 3) (c0 c1 c2 : L)
    (h : algebraMap L (AdjoinRoot g) c0 + algebraMap L (AdjoinRoot g) c1 * (2 * AdjoinRoot.root g) +
      algebraMap L (AdjoinRoot g) c2 * (2 * AdjoinRoot.root g) ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hpoly : AdjoinRoot.mk g (C (4 * c2) * X ^ 2 + C (2 * c1) * X + C c0) = 0 := by
    rw [← h]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
      map_ofNat]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [hd]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **A subgroup that misses an element has at most half the size**: for `H ≤ N` and `t ∈ N`,
`t ∉ H`, the cosets `H` and `tH` are disjoint in `N`. -/
theorem two_mul_card_le_of_notMem {G : Type*} [Group G] {H N : Subgroup G} [Finite N] (hHN : H ≤ N)
    {t : G} (htN : t ∈ N) (htH : t ∉ H) : 2 * Nat.card H ≤ Nat.card N := by
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHN)
  let f : H ⊕ H → N := Sum.elim (fun h ↦ ⟨h, hHN h.2⟩) (fun h ↦ ⟨t * h, N.mul_mem htN (hHN h.2)⟩)
  have hf : Function.Injective f := by
    rintro (h | h) (h' | h') e
    · have e' : (h : G) = h' := congrArg (fun x : N ↦ (x : G)) e
      exact congrArg Sum.inl (Subtype.ext e')
    · exfalso
      have e' : (h : G) = t * h' := congrArg (fun x : N ↦ (x : G)) e
      exact htH (by
        have : t = h * (h' : G)⁻¹ := by rw [e', mul_inv_cancel_right]
        rw [this]
        exact H.mul_mem h.2 (H.inv_mem h'.2))
    · exfalso
      have e' : t * (h : G) = h' := congrArg (fun x : N ↦ (x : G)) e
      exact htH (by
        have : t = h' * (h : G)⁻¹ := by rw [← e', mul_inv_cancel_right]
        rw [this]
        exact H.mul_mem h'.2 (H.inv_mem h.2))
    · have e' : t * (h : G) = t * h' := congrArg (fun x : N ↦ (x : G)) e
      exact congrArg Sum.inr (Subtype.ext (mul_left_cancel e'))
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at h
  omega

end TauTrack.ParityDescent
