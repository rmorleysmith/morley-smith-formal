module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

/-!
# Orders of poles of products of Dirichlet L-functions

* `HasPoleOfOrder F s₀ k`: `(s − s₀)^k F(s)` tends to a nonzero limit as `s → s₀`, `s ≠ s₀`;
  `HasPoleOfOrder.unique`: the order is unique; `HasPoleOfOrder.comp_sub`: shifting `s`.
* `hasPoleOfOrder_prod_LFunction`: **for Dirichlet characters `χ_i` mod `N`, `∏_{i ∈ S} L(s, χ_i)`
  has a pole of order exactly `#{i ∈ S : χ_i = 1}` at `s = 1`**. The trivial characters give simple
  poles with residue `∏_{p ∣ N} (1 − p⁻¹) ≠ 0` (Mathlib's `LFunctionTrivChar_residue_one`); every
  other factor is holomorphic and nonzero at `s = 1` (Mathlib's `LFunction_apply_one_ne_zero`,
  the theorem behind Dirichlet's theorem on primes in progressions).
* `hasPoleOfOrder_prod_pairs`: **for two families, `∏_{(i, j)} L(s, χ_i χ′_j)` has a pole of order
  `∑_i #{j : χ′_j = χ̄_i}`**, i.e. `∑_χ m_χ m′_{χ̄}` in terms of multiplicities.

This is the counting step for the pole of `L(V ⊗ V′, s)` when `V` and `V′` are sums of Dirichlet
characters (Artin motives of abelian type): the order is the dimension of the invariants
`(V ⊗ V′)^{Gal}`, as the Tate conjecture predicts for algebraic cycles.

Batch S41 (`docs/batches/S41-progress.md`).
-/

@[expose] public section

open Filter Topology

namespace TauTrack.TatePoles

/-- `F` has a pole of order exactly `k` at `s₀`: `(s − s₀)^k F(s)` has a nonzero limit. -/
def HasPoleOfOrder (F : ℂ → ℂ) (s₀ : ℂ) (k : ℕ) : Prop :=
  ∃ c ≠ 0, Tendsto (fun s ↦ (s - s₀) ^ k * F s) (𝓝[≠] s₀) (𝓝 c)

theorem HasPoleOfOrder.false_of_lt {F : ℂ → ℂ} {s₀ : ℂ} {k l : ℕ} (hk : HasPoleOfOrder F s₀ k)
    (hl : HasPoleOfOrder F s₀ l) (hkl : k < l) : False := by
  obtain ⟨c, -, hck⟩ := hk
  obtain ⟨d, hd, hdl⟩ := hl
  have h0 : Tendsto (fun s : ℂ ↦ (s - s₀) ^ (l - k)) (𝓝[≠] s₀) (𝓝 0) := by
    have h : Tendsto (fun s : ℂ ↦ (s - s₀) ^ (l - k)) (𝓝 s₀) (𝓝 ((s₀ - s₀) ^ (l - k))) :=
      ((continuous_id.sub continuous_const).pow (l - k)).tendsto s₀
    rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hkl)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := h0.mul hck
  rw [zero_mul] at h1
  have h2 : (fun s ↦ (s - s₀) ^ (l - k) * ((s - s₀) ^ k * F s)) =
      fun s ↦ (s - s₀) ^ l * F s := by
    funext s
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkl.le]
  rw [h2] at h1
  exact hd (tendsto_nhds_unique hdl h1)

/-- **The order of a pole is unique.** -/
theorem HasPoleOfOrder.unique {F : ℂ → ℂ} {s₀ : ℂ} {k l : ℕ} (hk : HasPoleOfOrder F s₀ k)
    (hl : HasPoleOfOrder F s₀ l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact (hk.false_of_lt hl h).elim
  · exact h
  · exact (hl.false_of_lt hk h).elim

/-- Shifting the variable moves the pole: if `F` has a pole of order `k` at `s₀`, then
`s ↦ F(s − a)` has one at `s₀ + a`. -/
theorem HasPoleOfOrder.comp_sub {F : ℂ → ℂ} {s₀ : ℂ} {k : ℕ} (h : HasPoleOfOrder F s₀ k)
    (a : ℂ) : HasPoleOfOrder (fun s ↦ F (s - a)) (s₀ + a) k := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  have ht : Tendsto (fun s : ℂ ↦ s - a) (𝓝[≠] (s₀ + a)) (𝓝[≠] s₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h' : Tendsto (fun s : ℂ ↦ s - a) (𝓝 (s₀ + a)) (𝓝 (s₀ + a - a)) :=
        (continuous_id.sub continuous_const).tendsto (s₀ + a)
      rw [add_sub_cancel_right] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro hmem
      apply hs
      have : s - a = s₀ := hmem
      rw [Set.mem_singleton_iff, ← this]
      ring
  refine (h.comp ht).congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply]
  rw [show s - a - s₀ = s - (s₀ + a) by ring]

variable {N : ℕ} [NeZero N] {ι κ : Type*}

omit [NeZero N] in
/-- The residue `∏_{p ∣ N} (1 − p⁻¹)` of `L(s, 1_N)` at `s = 1` is nonzero. -/
theorem prod_one_sub_inv_ne_zero : (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp h
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℂ)⁻¹ = 1 := by linear_combination -h
  rw [inv_eq_one] at h1
  norm_cast at h1
  omega

open scoped Classical in
/-- **Pole counting.** `∏_{i ∈ S} L(s, χ_i)` has a pole of order exactly `#{i ∈ S : χ_i = 1}` at
`s = 1`, with leading coefficient `(∏_{p ∣ N} (1 − p⁻¹))^{#} ∏_{χ_i ≠ 1} L(1, χ_i)`. -/
theorem hasPoleOfOrder_prod_LFunction (S : Finset ι) (χ : ι → DirichletCharacter ℂ N) :
    HasPoleOfOrder (fun s ↦ ∏ i ∈ S, (χ i).LFunction s) 1 (S.filter (fun i ↦ χ i = 1)).card := by
  refine ⟨(∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) ^ (S.filter (fun i ↦ χ i = 1)).card *
    ∏ i ∈ S.filter (fun i ↦ ¬ χ i = 1), (χ i).LFunction 1, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ prod_one_sub_inv_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦
        DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hi).2)
  · have h1 : Tendsto (fun s ↦ ∏ i ∈ S.filter (fun i ↦ χ i = 1), ((s - 1) * (χ i).LFunction s))
        (𝓝[≠] 1) (𝓝 (∏ _i ∈ S.filter (fun i ↦ χ i = 1),
          ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹))) := by
      refine tendsto_finsetProd _ fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
      exact DirichletCharacter.LFunctionTrivChar_residue_one
    have h2 : Tendsto (fun s ↦ ∏ i ∈ S.filter (fun i ↦ ¬ χ i = 1), (χ i).LFunction s) (𝓝[≠] 1)
        (𝓝 (∏ i ∈ S.filter (fun i ↦ ¬ χ i = 1), (χ i).LFunction 1)) := by
      refine tendsto_finsetProd _ fun i hi ↦ ?_
      exact ((DirichletCharacter.differentiable_LFunction
        (Finset.mem_filter.mp hi).2).continuous.tendsto 1).mono_left nhdsWithin_le_nhds
    rw [Finset.prod_const] at h1
    refine (h1.mul h2).congr' (Eventually.of_forall fun s ↦ ?_)
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc,
      Finset.prod_filter_mul_prod_filter_not]

open scoped Classical in
/-- **Pole counting for pairs**: `∏_{(i, j) ∈ S × T} L(s, χ_i χ′_j)` has a pole of order
`∑_{i ∈ S} #{j ∈ T : χ′_j = χ̄_i}` at `s = 1`. -/
theorem hasPoleOfOrder_prod_pairs (S : Finset ι) (T : Finset κ) (χ : ι → DirichletCharacter ℂ N)
    (χ' : κ → DirichletCharacter ℂ N) :
    HasPoleOfOrder (fun s ↦ ∏ p ∈ S ×ˢ T, (χ p.1 * χ' p.2).LFunction s) 1
      (∑ i ∈ S, (T.filter (fun j ↦ χ' j = (χ i)⁻¹)).card) := by
  have h := hasPoleOfOrder_prod_LFunction (S ×ˢ T) (fun p ↦ χ p.1 * χ' p.2)
  convert h using 1
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_eq_one_iff_eq_inv']

end TauTrack.TatePoles
