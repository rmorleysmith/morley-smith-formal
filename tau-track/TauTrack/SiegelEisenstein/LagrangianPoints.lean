module

public import TauTrack.Siegel.Dickson


/-!
# The `𝔽_p`-points of the Lagrangian Grassmannian (S62 stage (g))

The local side of the Lagrangian orbit sum (`SiegelEisenstein/LagrangianEpstein.lean`): its index set is
`LG(N, 2N)(ℚ)`, and here are the points of `LG(N, 2N)` over `𝔽_p`.

* `LagrangianSub p N`: the subspaces `L ⊆ 𝔽_p^{2N}` of dimension `N` with `L ⊆ L^⊥`.
* `frameSpan`, `frameFiberEquiv`: a full isotropic frame (Dickson's `IsoFrame`) spans a Lagrangian,
  and the frames spanning `L` are the ordered bases of `L`.
* `natCard_isoFrame_eq_mul`: `#frames = #LG · ∏_{i<N}(p^N − p^i)`.
* `natCard_lagrangianSub`: **`#LG(N, 2N)(𝔽_p) = ∏_{k=1}^{N} (p^k + 1)`**, from Dickson's frame count
  `∏_{i<N}(p^{2N−i} − p^i)` and `p^{2N−i} − p^i = (p^{N−i} + 1)(p^N − p^i)`.
* `natCard_lagrangianSub_eq_sum`: **`#LG(𝔽_p) = Σ_{S ⊆ {1,…,N}} p^{ΣS}`**, one cell for each subset.

For `N = 1` this is `#ℙ¹(𝔽_p) = p + 1`; for `N = 2`, `(p + 1)(p² + 1)`, the count of a smooth
quadric threefold. Read as a Hasse–Weil zeta function, `ζ_{LG(N)}(s) = ∏_{S} ζ(s − ΣS)`: every
cohomology class is algebraic (a Schubert cell), the `2j`-th Betti number counts the `S` with
`ΣS = j`, and the point count alone gives all of it. No étale cohomology is needed.

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* The Hasse–Weil zeta `∏_S ζ(s − ΣS)` is a reading of the count, not a Lean statement over
  `ℚ`. Easy as a formal Euler product once `LG` is given as a scheme; Mathlib has no
  Lagrangian Grassmannian scheme. Medium.
* Not shown: that Dickson's local densities of the Siegel Eisenstein series are these counts. The
  densities are in `Siegel/Tamagawa.lean`; the bridge `#Sp(2N, 𝔽_p) = #LG · #P(𝔽_p)` would
  connect them. Easy to moderate.
-/

@[expose] public section

open Matrix Submodule

namespace TauTrack.Siegel

section LagrangianGrassmannian

variable {p : ℕ} [Fact p.Prime] {N : ℕ}

/-- The Lagrangian subspaces of `𝔽_p^{2N}`: the `𝔽_p`-points of the Lagrangian Grassmannian
`LG(N, 2N)`. -/
abbrev LagrangianSub (p N : ℕ) : Type :=
  {L : Submodule (ZMod p) (Fin N ⊕ Fin N → ZMod p) //
    Module.finrank (ZMod p) L = N ∧ L ≤ orth L}

instance : Finite (LagrangianSub p N) := by
  unfold LagrangianSub
  have : Finite (Submodule (ZMod p) (Fin N ⊕ Fin N → ZMod p)) :=
    Finite.of_injective (fun L : Submodule (ZMod p) _ ↦ (L : Set (Fin N ⊕ Fin N → ZMod p)))
      SetLike.coe_injective
  exact Subtype.finite

/-- A full isotropic frame spans a Lagrangian. -/
noncomputable def frameSpan (f : IsoFrame p N N) : LagrangianSub p N :=
  ⟨span (ZMod p) (Set.range f.1), by rw [finrank_span_eq_card f.2.1, Fintype.card_fin],
    span_le_orth f.2.2⟩

/-- The frames spanning a given Lagrangian are its ordered bases. -/
noncomputable def frameFiberEquiv (L : LagrangianSub p N) :
    {f : IsoFrame p N N // frameSpan f = L} ≃ {g : Fin N → L.1 // LinearIndependent (ZMod p) g} where
  toFun f := ⟨fun i ↦ ⟨f.1.1 i, (congrArg Subtype.val f.2) ▸ subset_span ⟨i, rfl⟩⟩,
    LinearIndependent.of_comp L.1.subtype f.1.2.1⟩
  invFun g := ⟨⟨fun i ↦ (g.1 i : Fin N ⊕ Fin N → ZMod p), g.2.map' L.1.subtype L.1.ker_subtype,
      fun i j ↦ L.2.2 (g.1 i).2 _ (g.1 j).2⟩, by
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
    · exact span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (g.1 i).2)
    · exact ((finrank_span_eq_card (g.2.map' L.1.subtype L.1.ker_subtype)).trans
        (Fintype.card_fin N)).trans L.2.1.symm⟩
  left_inv f := Subtype.ext (Subtype.ext rfl)
  right_inv g := Subtype.ext (funext fun i ↦ Subtype.ext rfl)

theorem natCard_frameFiber (L : LagrangianSub p N) :
    Nat.card {f : IsoFrame p N N // frameSpan f = L} = ∏ i ∈ Finset.range N, (p ^ N - p ^ i) := by
  rw [Nat.card_congr (frameFiberEquiv L), card_linearIndependent (by rw [L.2.1]), ZMod.card,
    L.2.1, Fin.prod_univ_eq_prod_range (fun i ↦ p ^ N - p ^ i)]

theorem natCard_isoFrame_eq_mul :
    Nat.card (IsoFrame p N N) =
      Nat.card (LagrangianSub p N) * ∏ i ∈ Finset.range N, (p ^ N - p ^ i) := by
  have := Fintype.ofFinite (LagrangianSub p N)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (frameSpan (p := p) (N := N))), Nat.card_sigma]
  simp_rw [natCard_frameFiber]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

theorem sub_eq_mul_sub {i : ℕ} (hi : i ≤ N) :
    p ^ (2 * N - i) - p ^ i = (p ^ (N - i) + 1) * (p ^ N - p ^ i) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 : p ^ i ≤ p ^ N := Nat.pow_le_pow_right hp hi
  have h2 : p ^ i ≤ p ^ (2 * N - i) := Nat.pow_le_pow_right hp (by omega)
  have e : (p : ℤ) ^ (2 * N - i) = p ^ (N - i) * p ^ N := by rw [← pow_add]; congr 1; omega
  have e' : (p : ℤ) ^ N = p ^ (N - i) * p ^ i := by rw [← pow_add]; congr 1; omega
  zify [h1, h2]
  rw [e, e']
  ring

/-- **The number of Lagrangian subspaces of `𝔽_p^{2N}` is `∏_{k=1}^{N} (p^k + 1)`.** -/
theorem natCard_lagrangianSub :
    Nat.card (LagrangianSub p N) = ∏ k ∈ Finset.range N, (p ^ (k + 1) + 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hpos : 0 < ∏ i ∈ Finset.range N, (p ^ N - p ^ i) :=
    Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right hp (Finset.mem_range.mp hi))
  have h := natCard_isoFrame_eq_mul (p := p) (N := N)
  rw [natCard_isoFrame, Finset.prod_congr rfl fun i hi ↦
    sub_eq_mul_sub (p := p) (Finset.mem_range.mp hi).le, Finset.prod_mul_distrib] at h
  have h' := Nat.eq_of_mul_eq_mul_right hpos h
  rw [← h', ← Finset.prod_range_reflect]
  exact Finset.prod_congr rfl fun i hi ↦ by
    have := Finset.mem_range.mp hi; congr 2; omega

/-- **The cells of `LG(N, 2N)`**: `#LG(𝔽_p) = Σ_{S ⊆ {1, …, N}} p^{ΣS}`, one Schubert cell of
dimension `ΣS` for each subset. So the Hasse–Weil zeta function of `LG(N, 2N)` over `ℚ` is
`∏_S ζ(s − ΣS)`, and its `2j`-th Betti number is the number of `S` with `ΣS = j`. -/
theorem natCard_lagrangianSub_eq_sum :
    Nat.card (LagrangianSub p N) =
      ∑ S ∈ (Finset.range N).powerset, p ^ (∑ k ∈ S, (k + 1)) := by
  rw [natCard_lagrangianSub, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]

end LagrangianGrassmannian

end TauTrack.Siegel
