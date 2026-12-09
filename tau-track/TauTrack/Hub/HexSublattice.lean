module

public import TauTrack.Hub.HexFrameCount

/-!
# `ℤ[√−3]` inside `ℤ[ρ]`: `3·#{x² + 3y² = N} = r(N) + 2·r(N/4)`

The order `ℤ[√−3]` has index `2` in `ℤ[ρ]` and contains `2ℤ[ρ]`. Modulo `2`, `ℤ[ρ]/2 = 𝔽₄`, the order
is the prime field `𝔽₂ ⊂ 𝔽₄`, and multiplication by `ρ` permutes the three non-zero classes `1 → ρ → ρ² → 1`.
So among the elements of norm `N` outside `2ℤ[ρ]` exactly one third lie in `ℤ[√−3]`, and

  `3·#{x² + 3y² = N} = #{z ∈ ℤ[ρ] : N z = N} + 2·#{z ∈ ℤ[ρ] : N z = N/4}`,

i.e. `3φ(q)φ(q³) = a(q) + 2a(q⁴)` for the theta series `a(q) = Σ q^{m² + mn + n²}` (Borwein–Borwein). With
`r(N) = 6(1 ⋆ χ₋₃)(N)` (`TauTrack.LatticeCounts.Lattice.card_hex`) this is
`#{x² + 3y² = N} = 2(1 ⋆ χ₋₃)(N) + 4(1 ⋆ χ₋₃)(N/4)`.

In the doubled coordinates of `HexFrameCount` (`z = x + yρ ↔ (U, V) = (2x − y, y)`, `U² + 3V² = 4N`) the
class of `z` modulo `2` is the pair of parities of `x = (U + V)/2` and `y = V`, and multiplication by `ρ`
is `rotRho`.

This is the weight-one half of Liouville's formula for `x² + y² + 3z² + 3w²` (CS-FRAMES §7): squaring,
Liouville's formula is equivalent to this identity together with
`a(q)² − 2a(q)a(q⁴) − 3a(q²)² + 4a(q⁴)² = 0`.
-/

@[expose] public section

namespace TauTrack.Hub.HexSublattice

open TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.Hub.HexFrameCount

/-- The class of `(U, V) ∈ hexSq N` modulo `2`: the parities of `x = (U + V)/2` and `y = V`. -/
def cls (N : ℤ) (a b : ℤ) : Set (ℤ × ℤ) :=
  {w | w ∈ hexSq N ∧ ((w.1 + w.2) / 2) % 2 = a ∧ w.2 % 2 = b}

theorem rotRho_cls {N : ℤ} {w : ℤ × ℤ} (hw : w ∈ hexSq N) :
    ((rotRho w).1 + (rotRho w).2) / 2 = -w.2 ∧ (rotRho w).2 = (w.1 + w.2) / 2 - w.2 := by
  have hp := hex_parity hw
  rw [Int.even_iff] at hp
  simp only [rotRho]
  omega

theorem rotRho_bijOn_cls {N : ℤ} {a b a' b' : ℤ} (hmap : ∀ x y : ℤ, x % 2 = a → y % 2 = b →
    (-y) % 2 = a' ∧ (x - y) % 2 = b') (hback : ∀ x y : ℤ, (-y) % 2 = a' → (x - y) % 2 = b' →
    x % 2 = a ∧ y % 2 = b) :
    Set.BijOn rotRho (cls N a b) (cls N a' b') := by
  refine ⟨?_, (rotRho_bijOn N).injOn.mono fun w hw => hw.1, ?_⟩
  · rintro w ⟨hw, h1, h2⟩
    obtain ⟨e1, e2⟩ := rotRho_cls hw
    refine ⟨(rotRho_bijOn N).mapsTo hw, ?_, ?_⟩
    · rw [e1]; exact (hmap _ _ h1 h2).1
    · rw [e2]; exact (hmap _ _ h1 h2).2
  · rintro v ⟨hv, h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := (rotRho_bijOn N).surjOn hv
    obtain ⟨e1, e2⟩ := rotRho_cls hw
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨w, ⟨hw, hback _ _ h1 h2⟩, rfl⟩

theorem cls_finite (N a b : ℤ) : (cls N a b).Finite := (hexSq_finite N).subset fun _ h => h.1

theorem ncard_cls_eq {N : ℤ} :
    (cls N 0 1).ncard = (cls N 1 0).ncard ∧ (cls N 1 1).ncard = (cls N 1 0).ncard := by
  have h1 : Set.BijOn rotRho (cls N 1 0) (cls N 0 1) :=
    rotRho_bijOn_cls (fun x y hx hy => by omega) (fun x y hx hy => by omega)
  have h2 : Set.BijOn rotRho (cls N 0 1) (cls N 1 1) :=
    rotRho_bijOn_cls (fun x y hx hy => by omega) (fun x y hx hy => by omega)
  constructor
  · rw [← h1.image_eq, h1.injOn.ncard_image]
  · rw [← h2.image_eq, h2.injOn.ncard_image, ← h1.image_eq, h1.injOn.ncard_image]

/-- `x² + 3y² = N`. -/
def normThree (N : ℤ) : Set (ℤ × ℤ) := {v | v.1 ^ 2 + 3 * v.2 ^ 2 = N}

theorem hexSq_split (N : ℤ) :
    hexSq N = (cls N 0 0 ∪ cls N 1 0) ∪ (cls N 0 1 ∪ cls N 1 1) := by
  ext w
  simp only [cls, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases Int.emod_two_eq_zero_or_one ((w.1 + w.2) / 2) with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one w.2 with h2 | h2 <;> simp [h, h1, h2]
  · rintro (((⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩))) <;> exact h

/-- **The class count.** `#hexSq N = 3·#(V even) − 2·#(class 0)`. -/
theorem ncard_hexSq_eq (N : ℤ) :
    (hexSq N).ncard + 2 * (cls N 0 0).ncard = 3 * ((cls N 0 0).ncard + (cls N 1 0).ncard) := by
  have hd : ∀ a b a' b', (a ≠ a' ∨ b ≠ b') → Disjoint (cls N a b) (cls N a' b') := by
    intro a b a' b' h
    rw [Set.disjoint_left]
    rintro w ⟨-, h1, h2⟩ ⟨-, h3, h4⟩
    omega
  have f := cls_finite N
  rw [hexSq_split, Set.ncard_union_eq _ ((f 0 0).union (f 1 0)) ((f 0 1).union (f 1 1)),
    Set.ncard_union_eq (hd 0 0 1 0 (by omega)) (f 0 0) (f 1 0),
    Set.ncard_union_eq (hd 0 1 1 1 (by omega)) (f 0 1) (f 1 1), ncard_cls_eq.1, ncard_cls_eq.2]
  · ring
  · rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hd _ _ _ _ (by omega), hd _ _ _ _ (by omega)⟩, hd _ _ _ _ (by omega),
      hd _ _ _ _ (by omega)⟩

/-- The `V`-even part of `hexSq N` is `ℤ[√−3]`: `(U, V) = (2x, 2y)`. -/
theorem bijOn_normThree (N : ℤ) :
    Set.BijOn (fun v : ℤ × ℤ => (2 * v.1, 2 * v.2)) (normThree N) (cls N 0 0 ∪ cls N 1 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ h
    simp only [normThree, Set.mem_ofPred_eq] at h
    have hm : (2 * x, 2 * y) ∈ hexSq N := by
      simp only [hexSq, Set.mem_ofPred_eq]; linear_combination 4 * h
    simp only [cls, Set.mem_union, Set.mem_ofPred_eq]
    rcases Int.emod_two_eq_zero_or_one ((2 * x + 2 * y) / 2) with h1 | h1
    · exact Or.inl ⟨hm, h1, by omega⟩
    · exact Or.inr ⟨hm, h1, by omega⟩
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - e
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨U, V⟩ h
    have hw : (U, V) ∈ hexSq N := by rcases h with h | h <;> exact h.1
    have hp := hex_parity hw
    rw [Int.even_iff] at hp
    have hV : V % 2 = 0 := by rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h
    refine ⟨(U / 2, V / 2), ?_, ?_⟩
    · simp only [hexSq, Set.mem_ofPred_eq] at hw
      simp only [normThree, Set.mem_ofPred_eq]
      obtain ⟨p, rfl⟩ : ∃ p, U = 2 * p := ⟨U / 2, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, V = 2 * r := ⟨V / 2, by omega⟩
      rw [show 2 * p / 2 = p by omega, show 2 * r / 2 = r by omega]
      exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination hw)
    · simp only [Prod.mk.injEq]
      omega

/-- Class `0` (`2ℤ[ρ]`) is `hexSq (N/4)`, doubled. -/
theorem bijOn_quarter (m : ℤ) :
    Set.BijOn (fun v : ℤ × ℤ => (2 * v.1, 2 * v.2)) (hexSq m) (cls (4 * m) 0 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨U, V⟩ h
    have hp := hex_parity h
    rw [Int.even_iff] at hp
    simp only [hexSq, Set.mem_ofPred_eq] at h
    refine ⟨?_, ?_, ?_⟩
    · simp only [hexSq, Set.mem_ofPred_eq]; linear_combination 4 * h
    · dsimp only at hp ⊢; omega
    · dsimp only; omega
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - e
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨U, V⟩ ⟨hw, h1, h2⟩
    have hp := hex_parity hw
    rw [Int.even_iff] at hp
    dsimp only at h1 h2 hp
    simp only [hexSq, Set.mem_ofPred_eq] at hw
    obtain ⟨p, rfl⟩ : ∃ p, U = 2 * p := ⟨U / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, V = 2 * r := ⟨V / 2, by omega⟩
    refine ⟨(p, r), ?_, rfl⟩
    simp only [hexSq, Set.mem_ofPred_eq]
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination hw)

theorem cls_zero_eq_empty {N : ℤ} (hN : ¬ 4 ∣ N) : cls N 0 0 = ∅ := by
  ext ⟨U, V⟩
  simp only [cls, hexSq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, h1, h2⟩
  apply hN
  have hp := hex_parity h
  rw [Int.even_iff] at hp
  obtain ⟨r, rfl⟩ : ∃ r, V = 2 * r := ⟨V / 2, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, U = 2 * p := ⟨U / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, p + r = 2 * t := ⟨(p + r) / 2, by omega⟩
  have hp' : p = 2 * t - r := by omega
  subst hp'
  refine ⟨t ^ 2 - t * r + r ^ 2, ?_⟩
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination -h)

/-- **`3φ(q)φ(q³) = a(q) + 2a(q⁴)`, as counts.** For `4 ∣ N`,
`3·#{x² + 3y² = N} = #{U² + 3V² = 4N} + 2·#{U² + 3V² = N}`; otherwise `3·#{x² + 3y² = N} = #{U² + 3V² = 4N}`. -/
theorem three_mul_ncard_normThree (N : ℤ) :
    3 * (normThree N).ncard = (hexSq N).ncard + 2 * (if 4 ∣ N then (hexSq (N / 4)).ncard else 0) := by
  have e1 := ncard_hexSq_eq N
  have hN3 : (normThree N).ncard = (cls N 0 0 ∪ cls N 1 0).ncard := by
    rw [← (bijOn_normThree N).image_eq, (bijOn_normThree N).injOn.ncard_image]
  have hd : Disjoint (cls N 0 0) (cls N 1 0) := by
    rw [Set.disjoint_left]; rintro w ⟨-, h1, -⟩ ⟨-, h3, -⟩; omega
  have hE : (cls N 0 0 ∪ cls N 1 0).ncard = (cls N 0 0).ncard + (cls N 1 0).ncard :=
    Set.ncard_union_eq hd (cls_finite N 0 0) (cls_finite N 1 0)
  have hc : (cls N 0 0).ncard = if 4 ∣ N then (hexSq (N / 4)).ncard else 0 := by
    split_ifs with h4
    · obtain ⟨m, rfl⟩ := h4
      rw [← (bijOn_quarter m).image_eq, (bijOn_quarter m).injOn.ncard_image,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    · rw [cls_zero_eq_empty h4, Set.ncard_empty]
  rw [hN3, hE, ← hc]
  omega

/-- **`x² + 3y² = N` has `2(1 ⋆ χ₋₃)(N) + 4(1 ⋆ χ₋₃)(N/4)` solutions** (the second term only for `4 ∣ N`). -/
theorem ncard_normThree_divisors (N : ℕ) (hN : N ≠ 0) :
    ((normThree N).ncard : ℤ) = 2 * (∑ d ∈ N.divisors, chi3 d) +
      if 4 ∣ N then 4 * ∑ d ∈ (N / 4).divisors, chi3 d else 0 := by
  have h := three_mul_ncard_normThree (N : ℤ)
  have h6 := card_hexSq N hN
  rw [Nat.card_coe_set_eq] at h6
  have hcast := congrArg (fun m : ℕ => (m : ℤ)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast
  rw [h6] at hcast
  by_cases h4 : 4 ∣ N
  · have h4' : (4 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h4
    rw [ite_eq_left h4'] at hcast
    rw [ite_eq_left h4]
    have hq : (N : ℤ) / 4 = ((N / 4 : ℕ) : ℤ) := by push_cast; rfl
    have hq0 : N / 4 ≠ 0 := by omega
    have h6' := card_hexSq (N / 4) hq0
    rw [Nat.card_coe_set_eq] at h6'
    rw [hq, h6'] at hcast
    linarith
  · have h4' : ¬ (4 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h4
    rw [ite_eq_right h4'] at hcast
    rw [ite_eq_right h4]
    push_cast at hcast
    linarith

end TauTrack.Hub.HexSublattice
