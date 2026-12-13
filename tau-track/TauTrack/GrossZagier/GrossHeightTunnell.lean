module

public import TauTrack.GrossZagier.TunnellQuaternions
public import TauTrack.GrossZagier.GrossGenus
public import TauTrack.GrossZagier.GrossTraceLocal
public import TauTrack.HurwitzQuaternions.HurwitzGauss
public import TauTrack.HurwitzQuaternions.ThreeSquaresMod8
public import TauTrack.HurwitzQuaternions.HurwitzEichler
public import Mathlib.Tactic

/-!
# Gross Proposition 6.4 at level 32 and Tunnell's weight-3/2 coefficients

This file proves Gross (1987), Proposition 6.4 for `B₂ = (−1, −1)` and the level-32 Pizer
orders `R₁, R₂` (connected by `I₁₂`) for every squarefree `n : ℕ` with `n % 8 = 3`.
-/

@[expose] public section

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries NumberField
open scoped MatrixGroups BigOperators NumberField

namespace TauTrack.GrossZagier.GrossHeightTunnell

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.GrossZagier.GrossGenus TauTrack.GrossZagier.GrossTraceLocal
  TauTrack.HurwitzQuaternions.HurwitzGauss TauTrack.HurwitzQuaternions.HurwitzEichler TauTrack.HurwitzQuaternions.ThreeSquaresMod8
  TauTrack.HurwitzQuaternions.HurwitzClassOne TauTrack.HurwitzQuaternions.HurwitzEmbeddings TauTrack.GrossZagier.QuadraticTwistChar

/-! ## Section 1: Fundamental discriminant, `r₃(n) = 4(e₁(n) + 3 e₂(n))`, and `m = 0` -/

/-- For squarefree `n ≡ 3 (mod 8)`, `-n` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg_of_squarefree_mod8 {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3) : Int.IsFundamentalDiscr (-(n : ℤ)) :=
  fundamental_of_mod_eight hn_sq hn8

private lemma not_isSquare_rat_neg {n : ℕ} (hn : 0 < n) :
    ¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have hneg : ((-(n : ℤ) : ℤ) : ℚ) < 0 := by exact_mod_cast (by omega : -(n : ℤ) < 0)
  linarith

private lemma not_isSquare_int_neg {n : ℕ} (hn : 0 < n) :
    ¬ IsSquare (-(n : ℤ)) := by
  rintro ⟨r, hr⟩
  have h0 : 0 ≤ r * r := mul_self_nonneg r
  omega

/-- For `n ≡ 3 (mod 8)`, `r₃(n) = 4 * (e₁(n) + 3 * e₂(n))`. -/
theorem r3_eq_four_mul_e1_add_three_e2 {n : ℕ} (hn8 : n % 8 = 3) :
    TauTrack.HurwitzQuaternions.LatticeShells.r3 n = 4 * (e1 n + 3 * e2 n) := by
  classical
  have hpos : 0 < n := by omega
  -- `r3 n` is the ncard of `{v : ℤ × ℤ × ℤ | v.1^2 + v.2.1^2 + v.2.2^2 = n}`.
  let S_all : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n}
  let S_mod4 : Set (ℤ × ℤ × ℤ) :=
    {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2.1 % 4 = 1 ∧ v.2.2 % 4 = 1}
  have hfin_all : S_all.Finite := by
    have hbox : ∀ v ∈ S_all, v ∈
        (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n :
          Finset (ℤ × ℤ × ℤ)) := by
      intro ⟨x, y, z⟩ h
      simp only [S_all, Set.mem_ofPred_eq] at h
      simp only [Finset.mem_product, Finset.mem_Icc]
      have hx : x ^ 2 ≤ n := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hy : y ^ 2 ≤ n := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hz : z ^ 2 ≤ n := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hxn : -(n : ℤ) ≤ x ∧ x ≤ n := ⟨by nlinarith, by nlinarith⟩
      have hyn : -(n : ℤ) ≤ y ∧ y ≤ n := ⟨by nlinarith, by nlinarith⟩
      have hzn : -(n : ℤ) ≤ z ∧ z ≤ n := ⟨by nlinarith, by nlinarith⟩
      exact ⟨hxn, hyn, hzn⟩
    exact ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ
      Finset.Icc (-(n : ℤ)) n).finite_toSet).subset hbox
  have hfin_mod4 : S_mod4.Finite := hfin_all.subset fun _ hv ↦ hv.1
  have hr3_eq : TauTrack.HurwitzQuaternions.LatticeShells.r3 n = S_all.ncard := by
    rw [TauTrack.HurwitzQuaternions.LatticeShells.r3, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun v _ ↦ (v 0, v 1, v 2)) ?_ ?_ ?_
    · intro v hv
      have hv' := TauTrack.HurwitzQuaternions.LatticeShells.mem_shell_iff.mp (Finset.mem_coe.mp hv)
      have he := normSq_int v
      rw [hv'] at he
      exact_mod_cast he.symm
    · intro v₁ v₂ _ _ h
      simp only [Prod.mk.injEq] at h
      funext i; fin_cases i <;> tauto
    · rintro ⟨x, y, z⟩ h
      refine ⟨![x, y, z], ?_, rfl⟩
      rw [Finset.mem_coe, TauTrack.HurwitzQuaternions.LatticeShells.mem_shell_iff]
      have he := normSq_int ![x, y, z]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at he
      exact_mod_cast (he.trans h)
  -- Partition `S_all` by signs `(±1, ±1, ±1)` into 8 copies of `S_mod4`.
  have h_signs : S_all.ncard = 8 * S_mod4.ncard := by
    let signs : Set (ℤ × ℤ × ℤ) :=
      {(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
       (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)}
    have hsigns_fin : signs.Finite := by simp [signs]
    have hsigns_card : signs.ncard = 8 := by
      rw [show signs = ↑({(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
        (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)} : Finset (ℤ × ℤ × ℤ)) by simp [signs]]
      rw [Set.ncard_coe_finset]
      decide
    rw [← hsigns_card, ← Set.ncard_prod]
    refine Set.ncard_congr
      (fun v _ ↦ ((if v.1 % 4 = 1 then (1 : ℤ) else -1,
                    if v.2.1 % 4 = 1 then (1 : ℤ) else -1,
                    if v.2.2 % 4 = 1 then (1 : ℤ) else -1),
                   ((if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.1,
                    (if v.2.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.1,
                    (if v.2.2 % 4 = 1 then (1 : ℤ) else -1) * v.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ h
      have h' : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := h
      obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq h' (by omega)
      refine ⟨?_, ?_⟩
      · simp only [signs, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases eq_or_ne (x % 4) 1 with hx1 | hx1 <;>
          rcases eq_or_ne (y % 4) 1 with hy1 | hy1 <;>
          rcases eq_or_ne (z % 4) 1 with hz1 | hz1 <;> simp [hx1, hy1, hz1]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only
          split_ifs <;> linear_combination h'
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
    · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨hs1, hs2, hs3⟩, hv1, hv2, hv3⟩ := h
      rw [hs1] at hv1; rw [hs2] at hv2; rw [hs3] at hv3
      have hsq : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ a b : ℤ, s * a = s * b → a = b := by
        rintro s (rfl | rfl) a b hab <;> omega
      have h1 : x₁ = x₂ := hsq _ (by split_ifs <;> simp) _ _ hv1
      have h2 : y₁ = y₂ := hsq _ (by split_ifs <;> simp) _ _ hv2
      have h3 : z₁ = z₂ := hsq _ (by split_ifs <;> simp) _ _ hv3
      subst h1; subst h2; subst h3; rfl
    · rintro ⟨⟨s1, s2, s3⟩, ⟨x, y, z⟩⟩ ⟨hs, hsum, hx, hy, hz⟩
      dsimp only at hsum hx hy hz
      have hs1 : s1 = 1 ∨ s1 = -1 := by
        simp only [signs, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hs2 : s2 = 1 ∨ s2 = -1 := by
        simp only [signs, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
          ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
      have hs3 : s3 = 1 ∨ s3 = -1 := by
        simp only [signs, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      refine ⟨(s1 * x, s2 * y, s3 * z), ?_, ?_⟩
      · simp only [S_all, Set.mem_ofPred_eq]
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
          linear_combination hsum
      · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
          simp only [one_mul, neg_mul, Prod.mk.injEq] <;>
          refine ⟨⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
            by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
  -- Now relate `S_mod4` to `setMod8Eq n` and `setMod8Shift n`.
  rw [e1_eq_ncard_mod8 hn8, e2_eq_ncard_mod8 hn8, hr3_eq, h_signs]
  let E1_mod4 : Set (ℤ × ℤ × ℤ) := S_mod4 ∩ setMod8Eq n
  let E2_0 : Set (ℤ × ℤ × ℤ) :=
    {v ∈ S_mod4 | v.1 % 8 = v.2.1 % 8 ∧ v.2.1 % 8 = (v.2.2 + 4) % 8}
  let E2_1 : Set (ℤ × ℤ × ℤ) :=
    {v ∈ S_mod4 | v.2.1 % 8 = v.2.2 % 8 ∧ v.2.2 % 8 = (v.1 + 4) % 8}
  let E2_2 : Set (ℤ × ℤ × ℤ) :=
    {v ∈ S_mod4 | v.2.2 % 8 = v.1 % 8 ∧ v.1 % 8 = (v.2.1 + 4) % 8}
  have he1_half : (setMod8Eq n).ncard = 2 * E1_mod4.ncard := by
    let pm : Set ℤ := {1, -1}
    have hpm_card : pm.ncard = 2 := by
      rw [show pm = ↑({1, -1} : Finset ℤ) by simp [pm], Set.ncard_coe_finset]; decide
    rw [← hpm_card, ← Set.ncard_prod]
    refine Set.ncard_congr
      (fun v _ ↦ (if v.1 % 4 = 1 then (1 : ℤ) else -1,
                   ((if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.1,
                    (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.1,
                    (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsum, hxy, hyz⟩
      obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsum (by omega)
      dsimp only at hxy hyz
      refine ⟨?_, ?_⟩
      · simp only [pm, Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> simp
      · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · dsimp only; split_ifs <;> linear_combination hsum
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> linear_combination hsum
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
    · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hs, hv1, hv2, hv3⟩ := h
      rw [hs] at hv1 hv2 hv3
      rcases (by split_ifs <;> simp : (if x₁ % 4 = 1 then (1 : ℤ) else -1) = 1 ∨
        (if x₁ % 4 = 1 then (1 : ℤ) else -1) = -1) with h' | h'
      · rw [hs] at h'; rw [h', one_mul, one_mul] at hv1 hv2 hv3
        simp only [Prod.mk.injEq]; exact ⟨hv1, hv2, hv3⟩
      · rw [hs] at h'; rw [h'] at hv1 hv2 hv3
        simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨s, ⟨x, y, z⟩⟩ ⟨hs, hE1⟩
      dsimp only [pm, Set.mem_insert_iff, Set.mem_singleton_iff, E1_mod4, S_mod4, setMod8Eq,
        Set.mem_inter_iff, Set.mem_ofPred_eq] at hs hE1
      obtain ⟨⟨hsum, hx, hy, hz⟩, _, hxy, hyz⟩ := hE1
      dsimp only at hx hy hz hxy hyz
      refine ⟨(s * x, s * y, s * z), ⟨?_, ?_, ?_⟩, ?_⟩
      · rcases hs with rfl | rfl <;> linear_combination hsum
      · rcases hs with rfl | rfl <;> dsimp only <;> omega
      · rcases hs with rfl | rfl <;> dsimp only <;> omega
      · rcases hs with rfl | rfl
        · simp only [one_mul, Prod.mk.injEq]
          refine ⟨by split_ifs; omega, ?_, ?_, ?_⟩; all_goals (split_ifs; omega)
        · simp only [neg_mul, Prod.mk.injEq]
          refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
            by split_ifs <;> omega⟩
  have he2_half : (setMod8Shift n).ncard = 2 * E2_0.ncard := by
    let pm : Set ℤ := {1, -1}
    have hpm_card : pm.ncard = 2 := by
      rw [show pm = ↑({1, -1} : Finset ℤ) by simp [pm], Set.ncard_coe_finset]; decide
    rw [← hpm_card, ← Set.ncard_prod]
    refine Set.ncard_congr
      (fun v _ ↦ (if v.1 % 4 = 1 then (1 : ℤ) else -1,
                   ((if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.1,
                    (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.1,
                    (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsum, hxy, hyz⟩
      obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsum (by omega)
      dsimp only at hxy hyz
      refine ⟨?_, ?_⟩
      · simp only [pm, Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> simp
      · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · dsimp only; split_ifs <;> linear_combination hsum
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
        · dsimp only; split_ifs <;> omega
    · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hs, hv1, hv2, hv3⟩ := h
      rw [hs] at hv1 hv2 hv3
      rcases (by split_ifs <;> simp : (if x₁ % 4 = 1 then (1 : ℤ) else -1) = 1 ∨
        (if x₁ % 4 = 1 then (1 : ℤ) else -1) = -1) with h' | h'
      · rw [hs] at h'; rw [h', one_mul, one_mul] at hv1 hv2 hv3
        simp only [Prod.mk.injEq]; exact ⟨hv1, hv2, hv3⟩
      · rw [hs] at h'; rw [h'] at hv1 hv2 hv3
        simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨s, ⟨x, y, z⟩⟩ ⟨hs, hE2⟩
      dsimp only [pm, Set.mem_insert_iff, Set.mem_singleton_iff, E2_0, S_mod4,
        Set.mem_ofPred_eq] at hs hE2
      obtain ⟨⟨hsum, hx, hy, hz⟩, hxy, hyz⟩ := hE2
      refine ⟨(s * x, s * y, s * z), ?_, ?_⟩
      · simp only [setMod8Shift, Set.mem_ofPred_eq]
        rcases hs with rfl | rfl
        · exact ⟨by linear_combination hsum, by omega, by omega⟩
        · exact ⟨by linear_combination hsum, by omega, by omega⟩
      · rcases hs with rfl | rfl
        · simp only [one_mul, Prod.mk.injEq]
          refine ⟨by split_ifs; omega, ?_, ?_, ?_⟩; all_goals (split_ifs; omega)
        · simp only [neg_mul, Prod.mk.injEq]
          refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
            by split_ifs <;> omega⟩
  have he2_1 : E2_1.ncard = E2_0.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.1, v.2.2, v.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨⟨hsum, hx, hy, hz⟩, hyz, hzx⟩
      exact ⟨⟨by linear_combination hsum, hy, hz, hx⟩, hyz, hzx⟩
    · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> tauto
    · rintro ⟨x, y, z⟩ ⟨⟨hsum, hx, hy, hz⟩, hxy, hyz⟩
      exact ⟨(z, x, y), ⟨⟨by linear_combination hsum, hz, hx, hy⟩, hxy, hyz⟩, rfl⟩
  have he2_2 : E2_2.ncard = E2_0.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.2, v.1, v.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨⟨hsum, hx, hy, hz⟩, hzx, hxy⟩
      exact ⟨⟨by linear_combination hsum, hz, hx, hy⟩, hzx, hxy⟩
    · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> tauto
    · rintro ⟨x, y, z⟩ ⟨⟨hsum, hx, hy, hz⟩, hxy, hyz⟩
      exact ⟨(y, z, x), ⟨⟨by linear_combination hsum, hy, hz, hx⟩, hxy, hyz⟩, rfl⟩
  have hS_mod4_eq : S_mod4 = E1_mod4 ∪ (E2_0 ∪ (E2_1 ∪ E2_2)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_union, Set.mem_inter_iff, E1_mod4, E2_0, E2_1, E2_2, S_mod4, setMod8Eq,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsum, hx, hy, hz⟩
      have hx8 : x % 8 = 1 ∨ x % 8 = 5 := by omega
      have hy8 : y % 8 = 1 ∨ y % 8 = 5 := by omega
      have hz8 : z % 8 = 1 ∨ z % 8 = 5 := by omega
      rcases hx8 with hx8 | hx8 <;> rcases hy8 with hy8 | hy8 <;> rcases hz8 with hz8 | hz8
      · left; exact ⟨⟨hsum, hx, hy, hz⟩, hsum, by omega, by omega⟩
      · right; left; exact ⟨⟨hsum, hx, hy, hz⟩, by omega, by omega⟩
      · right; right; right; exact ⟨⟨hsum, hx, hy, hz⟩, by omega, by omega⟩
      · right; right; left; exact ⟨⟨hsum, hx, hy, hz⟩, by omega, by omega⟩
      · right; right; left; exact ⟨⟨hsum, hx, hy, hz⟩, by omega, by omega⟩
      · right; right; right; exact ⟨⟨hsum, hx, hy, hz⟩, by omega, by omega⟩
      · right; left; exact ⟨⟨hsum, hx, hy, hz⟩, by omega, by omega⟩
      · left; exact ⟨⟨hsum, hx, hy, hz⟩, hsum, by omega, by omega⟩
    · rintro (h | h | h | h) <;> exact h.1
  have hdisj01 : Disjoint E2_0 E2_1 := by
    rw [Set.disjoint_left]; rintro ⟨x, y, z⟩ h0 h1
    dsimp only [E2_0, E2_1, Set.mem_ofPred_eq] at h0 h1; omega
  have hdisj02 : Disjoint E2_0 E2_2 := by
    rw [Set.disjoint_left]; rintro ⟨x, y, z⟩ h0 h2
    dsimp only [E2_0, E2_2, Set.mem_ofPred_eq] at h0 h2; omega
  have hdisj12 : Disjoint E2_1 E2_2 := by
    rw [Set.disjoint_left]; rintro ⟨x, y, z⟩ h1 h2
    dsimp only [E2_1, E2_2, Set.mem_ofPred_eq] at h1 h2; omega
  have hdisjE1 : Disjoint E1_mod4 (E2_0 ∪ (E2_1 ∪ E2_2)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩ hE1 (h | h | h)
    · dsimp only [E1_mod4, setMod8Eq, Set.mem_inter_iff, Set.mem_ofPred_eq] at hE1
      obtain ⟨_, _, hxy, hyz⟩ := hE1
      dsimp only [E2_0, Set.mem_ofPred_eq] at h; dsimp only at hxy hyz h; omega
    · dsimp only [E1_mod4, setMod8Eq, Set.mem_inter_iff, Set.mem_ofPred_eq] at hE1
      obtain ⟨_, _, hxy, hyz⟩ := hE1
      dsimp only [E2_1, Set.mem_ofPred_eq] at h; dsimp only at hxy hyz h; omega
    · dsimp only [E1_mod4, setMod8Eq, Set.mem_inter_iff, Set.mem_ofPred_eq] at hE1
      obtain ⟨_, _, hxy, hyz⟩ := hE1
      dsimp only [E2_2, Set.mem_ofPred_eq] at h; dsimp only at hxy hyz h; omega
  have hfinE1 : E1_mod4.Finite := hfin_mod4.subset Set.inter_subset_left
  have hfinE20 : E2_0.Finite := hfin_mod4.subset fun _ h ↦ h.1
  have hfinE21 : E2_1.Finite := hfin_mod4.subset fun _ h ↦ h.1
  have hfinE22 : E2_2.Finite := hfin_mod4.subset fun _ h ↦ h.1
  have hcard_mod4 : S_mod4.ncard = E1_mod4.ncard + 3 * E2_0.ncard := by
    rw [hS_mod4_eq, Set.ncard_union_eq hdisjE1 hfinE1 (hfinE20.union (hfinE21.union hfinE22)),
      Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩) hfinE20
        (hfinE21.union hfinE22),
      Set.ncard_union_eq hdisj12 hfinE21 hfinE22, he2_1, he2_2]
    ring
  rw [hcard_mod4, he1_half, he2_half]
  ring

/-- For squarefree `n ≡ 3 (mod 8)`, `e₁(n) / 6 + e₂(n) / 2 = 2 * thetaKConstTerm hD_fund`. -/
theorem e1_div_six_add_e2_div_two {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) :
    let : NeZero (-(n : ℤ)).natAbs := ⟨by omega⟩
    (e1 n : ℂ) / 6 + (e2 n : ℂ) / 2 = 2 * thetaKConstTerm hD_fund := by
  let : NeZero (-(n : ℤ)).natAbs := ⟨by omega⟩
  have hn_pos : 0 < n := by omega
  have hD_neg : -(n : ℤ) < 0 := by omega
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg hn_pos⟩
  let : Fact (¬ IsSquare (-(n : ℤ))) := ⟨not_isSquare_int_neg hn_pos⟩
  have hr3_ne : TauTrack.HurwitzQuaternions.LatticeShells.r3 n ≠ 0 :=
    r3_ne_zero_of_mod_eight_three hn8
  have hr3_gauss : (TauTrack.HurwitzQuaternions.LatticeShells.r3 n : ℚ) = 24 * TauCeti.hurwitzClassNumber n :=
    r3_eq_of_mod_eight_three hn_sq hn8 hr3_ne
  have hr3_e : TauTrack.HurwitzQuaternions.LatticeShells.r3 n = 4 * (e1 n + 3 * e2 n) :=
    r3_eq_four_mul_e1_add_three_e2 hn8
  have hH : TauCeti.hurwitzClassNumber n =
      2 * (TauCeti.primitiveReducedForms n).card /
        (if n = 3 then 6 else if n = 4 then 4 else 2 : ℚ) :=
    hurwitzClassNumber_of_fundamental hn_pos.ne' hD_fund
  have hcnf := classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
  have hcard_u : Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))ˣ =
      if n = 3 then 6 else 2 := by
    rw [card_units_O_D hD_neg hD_fund]
    split_ifs with h3 h4 <;> omega
  have hK_cl : NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) =
      (TauCeti.primitiveReducedForms n).card := by
    have hK2 : Module.finrank ℚ (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) = 2 :=
      QuadraticAlgebra.finrank_eq_two _ _
    have hdiscr : NumberField.discr (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) = -(n : ℤ) :=
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
    exact TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq
      hK2 hdiscr
  have hsum_q : ((e1 n : ℚ) / 6 + (e2 n : ℚ) / 2) =
      2 * ((NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) : ℚ) /
        (if n = 3 then 6 else 2 : ℚ)) := by
    have h4 : (4 * (e1 n + 3 * e2 n) : ℚ) = 24 * TauCeti.hurwitzClassNumber n := by
      exact_mod_cast hr3_e ▸ hr3_gauss
    rw [hH, ← hK_cl] at h4
    have hif : (if n = 3 then 6 else if n = 4 then 4 else 2 : ℚ) =
        (if n = 3 then 6 else 2 : ℚ) := by
      split_ifs with h3 h4' <;> first | rfl | omega
    rw [hif] at h4
    by_cases h3 : n = 3 <;> simp only [h3, ↓reduceIte] at h4 ⊢ <;> linarith
  have hsum_c : (e1 n : ℂ) / 6 + (e2 n : ℂ) / 2 =
      2 * ((NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) : ℂ) /
        ((Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))ˣ : ℕ) : ℂ)) := by
    rw [hcard_u]
    by_cases h3 : n = 3
    · simp only [h3, ↓reduceIte] at hsum_q ⊢
      have hsum_c' := congrArg (Rat.cast : ℚ → ℂ) hsum_q
      push_cast at hsum_c' ⊢
      exact hsum_c'
    · simp only [h3, ↓reduceIte] at hsum_q ⊢
      have hsum_c' := congrArg (Rat.cast : ℚ → ℂ) hsum_q
      push_cast at hsum_c' ⊢
      exact hsum_c'
  rw [hsum_c, hcnf]
  rfl

/-- **Gross Prop. 6.4 at `m = 0`** for every squarefree `n ≡ 3 (mod 8)`. -/
theorem coeff32_zero_grossTheta32_eq_grossTraceRHS {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3) (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) :
    let : NeZero (-(n : ℤ)).natAbs := ⟨by omega⟩
    coeff32 0 (((if n = 3 then (3 : ℂ) else 1) ^ 2)⁻¹ •
      grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1) / 6)
        ((e2 n : ℚ) * (if n = 3 then 3 else 1) / 2)) =
      grossTraceRHS 32 hD_fund 0 := by
  let : NeZero (-(n : ℤ)).natAbs := ⟨by omega⟩
  rw [map_smul, grossTheta32, map_add, map_add, map_smul, map_smul, map_smul,
    coeff32_thetaForm, coeff32_thetaForm, coeff32_thetaForm]
  have h0_R1 : gramR1.lattice.representationNumber 0 = 1 := by
    simpa [shellsR1] using shells_gramR1 0 (by decide)
  have h0_R2 : gramR2.lattice.representationNumber 0 = 1 := by
    simpa [shellsR2] using shells_gramR2 0 (by decide)
  have h0_I12 : gramI12.lattice.representationNumber 0 = 1 := by
    simpa [shellsI12] using shells_gramI12 0 (by decide)
  simp only [Nat.cast_zero, mul_zero, h0_R1, h0_R2, h0_I12, Nat.cast_one, smul_eq_mul,
    mul_one, grossTraceRHS, ↓reduceIte]
  have hsum := e1_div_six_add_e2_div_two hn_sq hn8 hD_fund
  have hsum' : thetaKConstTerm hD_fund = 1 / 2 * ((e1 n : ℂ) / 6 + (e2 n : ℂ) / 2) := by
    linear_combination -hsum / 2
  rw [hsum']
  push_cast
  split_ifs <;> ring

/-! ## Section 2: Orders, bimodules, oriented embeddings, and the orthogonal splitting -/

/-- `R₁` (for `i = 0`) and `R₂` (for `i = 1`). -/
def ord (i : Fin 2) : Subalgebra ℤ B2 := if i = 0 then R1 else R2

/-- The `(ord i, ord j)`-bimodule `I_{ij}`: `R₁, star I₁₂, I₁₂, R₂`. -/
def bimod (i j : Fin 2) : Set B2 :=
  match i, j with
  | 0, 0 => (R1 : Set B2)
  | 0, 1 => star '' (I12 : Set B2)
  | 1, 0 => (I12 : Set B2)
  | 1, 1 => (R2 : Set B2)

lemma star_mem_R1_pub {q : B2} (hq : q ∈ R1) : star q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp <;> ring

lemma star_mem_R2_pub {q : B2} (hq : q ∈ R2) : star q ∈ R2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R2, ofCoord_R2]
  ext <;> simp <;> ring

lemma ord_le_hurwitz (i : Fin 2) : ord i ≤ hurwitz := by
  fin_cases i
  · exact R1_le_hurwitz
  · exact R2_le_hurwitz

lemma bimod_le_hurwitz (i j : Fin 2) : bimod i j ⊆ (hurwitz : Set B2) := by
  fin_cases i <;> fin_cases j
  · exact R1_le_hurwitz
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, hc⟩ := I12_le_hurwitz hq
    rw [← hc]
    refine ⟨![c 0 + c 3, -c 1, -c 2, -c 3], ?_⟩
    rw [ofCoord_hurB, ofCoord_hurB]
    ext <;> simp <;> ring
  · exact I12_le_hurwitz
  · exact R2_le_hurwitz

lemma ord_mul_bimod_mem {i j : Fin 2} {a b : B2} (ha : a ∈ ord i) (hb : b ∈ bimod i j) :
    a * b ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact R1.mul_mem ha hb
  · rcases hb with ⟨q, hq, rfl⟩
    refine ⟨q * star a, I12_mul_R1_mem hq (star_mem_R1_pub ha), ?_⟩
    simp [star_mul]
  · exact R2_mul_I12_mem ha hb
  · exact R2.mul_mem ha hb

lemma bimod_mul_ord_mem {i j : Fin 2} {a b : B2} (ha : a ∈ bimod i j) (hb : b ∈ ord j) :
    a * b ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact R1.mul_mem ha hb
  · rcases ha with ⟨q, hq, rfl⟩
    refine ⟨star b * q, R2_mul_I12_mem (star_mem_R2_pub hb) hq, ?_⟩
    simp [star_mul]
  · exact I12_mul_R1_mem ha hb
  · exact R2.mul_mem ha hb

lemma bimod_add_mem {i j : Fin 2} {a b : B2} (ha : a ∈ bimod i j) (hb : b ∈ bimod i j) :
    a + b ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact R1.add_mem ha hb
  · rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact ⟨x + y, I12.add_mem hx hy, by simp⟩
  · exact I12.add_mem ha hb
  · exact R2.add_mem ha hb

lemma bimod_sub_mem {i j : Fin 2} {a b : B2} (ha : a ∈ bimod i j) (hb : b ∈ bimod i j) :
    a - b ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact R1.sub_mem ha hb
  · rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact ⟨x - y, I12.sub_mem hx hy, by simp⟩
  · exact I12.sub_mem ha hb
  · exact R2.sub_mem ha hb

lemma bimod_zsmul_mem {i j : Fin 2} (c : ℤ) {a : B2} (ha : a ∈ bimod i j) :
    c • a ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact R1.smul_mem ha c
  · rcases ha with ⟨x, hx, rfl⟩
    refine ⟨c • x, zsmul_mem hx c, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Quaternion.star_smul]
  · exact zsmul_mem ha c
  · exact R2.smul_mem ha c

/-- The pure-imaginary element `sqD D q = 2 q - D` satisfying `(sqD D q)^2 = D`. -/
def sqD (D : ℤ) (q : B2) : B2 := (2 : ℚ) • q - ((D : ℚ) : B2)

/-- Embeddings of `O_D` into `ord i`, as elements of `ord i`. -/
def Emb (D : ℤ) (i : Fin 2) : Set B2 :=
  {q ∈ (ord i : Set B2) | q * q - (D : ℚ) • q + (((D ^ 2 - D) / 4 : ℚ) : B2) = 0}

lemma sqD_sq {D : ℤ} {i : Fin 2} {q : B2} (hq : q ∈ Emb D i) :
    sqD D q * sqD D q = ((D : ℚ) : B2) := by
  have h := hq.2
  simp only [sqD]
  have hre := congrArg QuaternionAlgebra.re h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp at hre hi hj hk
  ext <;> simp <;> linarith

lemma sqD_re {D : ℤ} (hD : D < 0) {i : Fin 2} {q : B2} (hq : q ∈ Emb D i) :
    (sqD D q).re = 0 := by
  have hrt := (root_iff q (by exact_mod_cast hD : (D : ℚ) < 0)).mp hq.2
  simp [sqD, hrt.1]

lemma nrd_sqD {D : ℤ} (hD : D < 0) {i : Fin 2} {q : B2} (hq : q ∈ Emb D i) :
    nrd (sqD D q) = -D := by
  have hsq := sqD_sq hq
  have hre := sqD_re hD hq
  have hstar : star (sqD D q) = -sqD D q := by
    ext <;> simp [hre]
  have hn := mul_star_eq_nrd (sqD D q)
  rw [hstar, mul_neg, hsq] at hn
  have hre_eq := congrArg QuaternionAlgebra.re hn
  simp at hre_eq
  linarith

/-- Positive orientation on `Emb (-n) i`: `(sqD (-n) q).imI ≡ 1 (mod 4)`. -/
def orientPos (n : ℕ) (q : B2) : Prop :=
  ∃ z : ℤ, (sqD (-(n : ℤ)) q).imI = z ∧ z % 4 = 1

/-- Positively oriented embeddings of `O_{-n}` into `ord i`. -/
def EmbPos (n : ℕ) (i : Fin 2) : Set B2 :=
  {q ∈ Emb (-(n : ℤ)) i | orientPos n q}

/-- The bimodule orthogonal projection `b_+ = (b + (1/D) sqD(q₁) * b * sqD(q₂)) / 2`. -/
def bPlus (D : ℤ) (q₁ q₂ b : B2) : B2 :=
  (1 / 2 : ℚ) • (b + (1 / (D : ℚ)) • (sqD D q₁ * b * sqD D q₂))

/-- The bimodule orthogonal projection `b_- = (b - (1/D) sqD(q₁) * b * sqD(q₂)) / 2`. -/
def bMinus (D : ℤ) (q₁ q₂ b : B2) : B2 :=
  (1 / 2 : ℚ) • (b - (1 / (D : ℚ)) • (sqD D q₁ * b * sqD D q₂))

lemma bPlus_add_bMinus (D : ℤ) (q₁ q₂ b : B2) :
    bPlus D q₁ q₂ b + bMinus D q₁ q₂ b = b := by
  simp only [bPlus, bMinus, ← smul_add]
  ext <;> simp <;> ring

lemma nrd_bPlus_add_bMinus {D : ℤ} (hD : D < 0) {i j : Fin 2} {q₁ q₂ : B2}
    (hq₁ : q₁ ∈ Emb D i) (hq₂ : q₂ ∈ Emb D j) (b : B2) :
    nrd (bPlus D q₁ q₂ b) + nrd (bMinus D q₁ q₂ b) = nrd b := by
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne
  have h1 := nrd_sqD hD hq₁
  have h2 := nrd_sqD hD hq₂
  have hre1 := sqD_re hD hq₁
  have hre2 := sqD_re hD hq₂
  set s₁ := sqD D q₁
  set s₂ := sqD D q₂
  have hs1 : star s₁ = -s₁ := by ext <;> simp [hre1]
  have hs2 : star s₂ = -s₂ := by ext <;> simp [hre2]
  have hn_mul : ∀ x y : B2, nrd (x * y) = nrd x * nrd y := by
    intro x y; simp [nrd]; ring
  have hn_smul : ∀ (c : ℚ) (x : B2), nrd (c • x) = c ^ 2 * nrd x := by
    intro c x; simp [nrd]; ring
  have hn_add_sub : ∀ x y : B2, nrd (x + y) + nrd (x - y) = 2 * (nrd x + nrd y) := by
    intro x y; simp [nrd]; ring
  have hn_prod : nrd ((1 / (D : ℚ)) • (sqD D q₁ * b * sqD D q₂)) = nrd b := by
    change nrd ((1 / (D : ℚ)) • (s₁ * b * s₂)) = nrd b
    rw [hn_smul, hn_mul, hn_mul, h1, h2]
    field_simp [hD0]
  rw [hn_smul] at hn_prod
  simp only [bPlus, bMinus, hn_smul, ← mul_add, hn_add_sub]
  linarith

lemma D_smul_bPlus_mem {D : ℤ} (hD_odd : D % 2 = 1 ∨ D % 2 = -1) {i j : Fin 2} {q₁ q₂ b : B2}
    (hq₁ : q₁ ∈ Emb D i) (hq₂ : q₂ ∈ Emb D j) (hb : b ∈ bimod i j) :
    (D : ℚ) • bPlus D q₁ q₂ b ∈ bimod i j := by
  have hD0 : (D : ℚ) ≠ 0 := by
    intro h; have h' : D = 0 := by exact_mod_cast h
    omega
  have hsq : (D : ℚ) • bPlus D q₁ q₂ b =
      (2 : ℤ) • (q₁ * b * q₂) - D • (q₁ * b + b * q₂) + ((D ^ 2 + D) / 2 : ℤ) • b := by
    have h2div : (((D ^ 2 + D) / 2 : ℤ) : ℚ) = ((D : ℚ) ^ 2 + D) / 2 := by
      have hev : (2 : ℤ) ∣ D ^ 2 + D := by
        obtain ⟨k, hk⟩ := Int.even_mul_succ_self D
        exact ⟨k, by linear_combination hk⟩
      obtain ⟨k, hk⟩ := hev
      rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hk' : (D : ℚ) ^ 2 + D = 2 * k := by exact_mod_cast hk
      linear_combination -hk' / 2
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      h2div]
    simp only [bPlus, sqD]
    ext <;> simp <;> field_simp [hD0] <;> ring
  rw [hsq]
  refine bimod_add_mem (bimod_sub_mem (bimod_zsmul_mem 2 ?_) (bimod_zsmul_mem D ?_))
    (bimod_zsmul_mem _ hb)
  · exact bimod_mul_ord_mem (ord_mul_bimod_mem hq₁.1 hb) hq₂.1
  · exact bimod_add_mem (ord_mul_bimod_mem hq₁.1 hb) (bimod_mul_ord_mem hb hq₂.1)

lemma D_smul_bMinus_mem {D : ℤ} (hD_odd : D % 2 = 1 ∨ D % 2 = -1) {i j : Fin 2} {q₁ q₂ b : B2}
    (hq₁ : q₁ ∈ Emb D i) (hq₂ : q₂ ∈ Emb D j) (hb : b ∈ bimod i j) :
    (D : ℚ) • bMinus D q₁ q₂ b ∈ bimod i j := by
  have h : (D : ℚ) • bMinus D q₁ q₂ b = D • b - (D : ℚ) • bPlus D q₁ q₂ b := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    nth_rw 2 [← bPlus_add_bMinus D q₁ q₂ b]
    rw [smul_add]
    abel
  rw [h]
  exact bimod_sub_mem (bimod_zsmul_mem D hb) (D_smul_bPlus_mem hD_odd hq₁ hq₂ hb)

lemma nrd_nonneg (q : B2) : 0 ≤ nrd q := by
  simp only [nrd]
  nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

lemma nrd_mul_B2' (a b : B2) : nrd (a * b) = nrd a * nrd b := by
  simp [nrd]; ring

lemma nrd_star_B2 (a : B2) : nrd (star a) = nrd a := by
  simp [nrd]

lemma nrd_bPlus_eq_nat {n : ℕ} (hn_odd : n % 2 = 1) {i j : Fin 2} {q₁ q₂ b : B2}
    (hq₁ : q₁ ∈ Emb (-(n : ℤ)) i) (hq₂ : q₂ ∈ Emb (-(n : ℤ)) j) (hb : b ∈ bimod i j) :
    ∃ n₁ : ℕ, (n : ℚ) * nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = n₁ := by
  have hn_pos : (0 : ℤ) < n := by omega
  have hD : (-(n : ℤ) : ℚ) < 0 := by exact_mod_cast (by omega : -(n : ℤ) < 0)
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hb_hur : b ∈ hurwitz := bimod_le_hurwitz i j hb
  have hq₁_hur : q₁ ∈ hurwitz := ord_le_hurwitz i hq₁.1
  have hq₂_hur : q₂ ∈ hurwitz := ord_le_hurwitz j hq₂.1
  have hsb_hur : star b ∈ hurwitz := by
    obtain ⟨c, hc⟩ := hb_hur
    rw [← hc]
    refine ⟨![c 0 + c 3, -c 1, -c 2, -c 3], ?_⟩
    rw [ofCoord_hurB, ofCoord_hurB]
    ext <;> simp <;> ring
  have hprod_hur : b * q₂ * star b * q₁ ∈ hurwitz :=
    hurwitz.mul_mem (hurwitz.mul_mem (hurwitz.mul_mem hb_hur hq₂_hur) hsb_hur) hq₁_hur
  obtain ⟨c, hc⟩ := hprod_hur
  have hre_int : 2 * (b * q₂ * star b * q₁).re = ((2 * c 0 + c 3 : ℤ) : ℚ) := by
    rw [← hc]
    exact twice_re c
  obtain ⟨m, hm⟩ := exists_nrd_eq_nat hb_hur
  have hrt1 := (root_iff q₁ hD).mp hq₁.2
  have hrt2 := (root_iff q₂ hD).mp hq₂.2
  push_cast at hrt1 hrt2
  have hre1 : q₁.re = -(n : ℚ) / 2 := by linarith [hrt1.1]
  have hre2 : q₂.re = -(n : ℚ) / 2 := by linarith [hrt2.1]
  have hformula : (n : ℚ) * nrd (bPlus (-(n : ℤ)) q₁ q₂ b) =
      (((n : ℤ) ^ 2 + n) / 2 : ℤ) * (m : ℚ) - 2 * (b * q₂ * star b * q₁).re := by
    have h2div : ((((n : ℤ) ^ 2 + n) / 2 : ℤ) : ℚ) = ((n : ℚ) ^ 2 + n) / 2 := by
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n : ℤ)
      have hk' : (n : ℤ) ^ 2 + n = 2 * k := by linear_combination hk
      rw [hk', Int.mul_ediv_cancel_left _ (by norm_num)]
      have hk'' : (n : ℚ) ^ 2 + n = 2 * k := by exact_mod_cast hk'
      linarith
    have hsq1 : q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 = (n : ℚ) / 4 := by
      have hn1 := hrt1.2
      simp only [nrd] at hn1
      have hre1sq : q₁.re ^ 2 = (n : ℚ) ^ 2 / 4 := by rw [hre1]; ring
      linarith
    have hsq2 : q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2 = (n : ℚ) / 4 := by
      have hn2 := hrt2.2
      simp only [nrd] at hn2
      have hre2sq : q₂.re ^ 2 = (n : ℚ) ^ 2 / 4 := by rw [hre2]; ring
      linarith
    rw [h2div, ← hm]
    simp only [bPlus, sqD, nrd]
    simp [hre1, hre2]
    field_simp [hn0]
    linear_combination (16 * (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2) *
      (q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2)) * hsq1 +
      (4 * (n : ℚ) * (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2)) * hsq2
  rw [hformula, hre_int]
  set z : ℤ := ((n : ℤ) ^ 2 + n) / 2 * (m : ℤ) - (2 * c 0 + c 3)
  have hz_cast : ((((n : ℤ) ^ 2 + n) / 2 : ℤ) : ℚ) * (m : ℚ) - ((2 * c 0 + c 3 : ℤ) : ℚ) =
      (z : ℚ) := by
    simp [z]
  rw [hz_cast]
  have hz_nonneg : 0 ≤ z := by
    have hnn : 0 ≤ (n : ℚ) * nrd (bPlus (-(n : ℤ)) q₁ q₂ b) :=
      mul_nonneg (Nat.cast_nonneg n) (nrd_nonneg _)
    rw [hformula, hre_int, hz_cast] at hnn
    exact_mod_cast hnn
  refine ⟨z.toNat, ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm

private lemma dvd_128_nrd_R1_unified (a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ r s m₀ : ℤ) (cb : Fin 4 → ℤ)
    (ha₁ : a₁ % 4 = 1) (ha₂ : a₂ % 4 = 1)
    (hm₀ : m₀ = 3 * a₁ * a₂ + 8 * r + 16 * s)
    (hsu : s % 2 = (u₁ + u₂ + u₃) % 2)
    (hsv : (s + r) % 2 = (v₁ + v₂ + v₃) % 2) :
    let sq₁ : B2 := ⟨0, (a₁ + 8 * u₁ : ℤ), (a₁ + 8 * u₂ : ℤ), (a₁ + 8 * u₃ : ℤ)⟩
    let sq₂ : B2 := ⟨0, (a₂ + 8 * v₁ : ℤ), (a₂ + 8 * v₂ : ℤ), (a₂ + 8 * v₃ : ℤ)⟩
    let b := ofCoord basisR1 cb
    let z := ((m₀ : ℚ) : B2) * b + sq₁ * b * sq₂
    ∃ k : ℤ, nrd z = (128 * k : ℤ) := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, a₁ = 4 * k₁ + 1 := ⟨a₁ / 4, by omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℤ, a₂ = 4 * k₂ + 1 := ⟨a₂ / 4, by omega⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℤ, u₃ = s - u₁ - u₂ + 2 * t₁ := ⟨(u₁ + u₂ + u₃ - s) / 2, by omega⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℤ, v₃ = s + r - v₁ - v₂ + 2 * t₂ :=
    ⟨(v₁ + v₂ + v₃ - s - r) / 2, by omega⟩
  dsimp only
  set ijk : B2 := ⟨0, 1, 1, 1⟩
  set u : B2 := ⟨0, (u₁ : ℚ), (u₂ : ℚ), (u₃ : ℚ)⟩
  set v : B2 := ⟨0, (v₁ : ℚ), (v₂ : ℚ), (v₃ : ℚ)⟩
  set b := ofCoord basisR1 cb
  set Y : B2 := (cb 2 : ℚ) • ⟨0, 2, -1, -1⟩ + (cb 3 : ℚ) • ⟨0, -1, 2, -1⟩
  set b₀ : B2 := ((cb 0 : ℚ) : B2) + (cb 1 : ℚ) • omega
  set h_rem : B2 := (cb 2 : ℚ) • ⟨0, 1, 0, 0⟩ + (cb 3 : ℚ) • ⟨0, 0, 1, 0⟩
  set w_int : B2 := Y + ijk * b₀ * v + u * b₀ * ijk + (r : ℚ) • b₀
  set w_even : B2 := (s : ℚ) • b + (2 * r : ℚ) • h_rem +
    (2 * k₁ + 2 * k₂ + 8 * k₁ * k₂) • Y +
    ((2 * k₁ : ℚ) • (ijk * b₀ * v) + (2 * k₂ : ℚ) • (u * b₀ * ijk)) +
    (4 : ℚ) • (u * b * v) +
    ((2 * (a₁ : ℚ)) • (ijk * h_rem * v) + (2 * (a₂ : ℚ)) • (u * h_rem * ijk))
  set w : B2 := w_int + (2 : ℚ) • w_even
  have hz_eq : ((m₀ : ℚ) : B2) * b +
      ⟨0, (a₁ + 8 * u₁ : ℤ), (a₁ + 8 * u₂ : ℤ), (a₁ + 8 * u₃ : ℤ)⟩ * b *
      ⟨0, (a₂ + 8 * v₁ : ℤ), (a₂ + 8 * v₂ : ℤ), (a₂ + 8 * v₃ : ℤ)⟩ = (8 : ℚ) • w := by
    have ha₁' : (a₁ : ℚ) = 4 * k₁ + 1 := by exact_mod_cast hk₁
    have ha₂' : (a₂ : ℚ) = 4 * k₂ + 1 := by exact_mod_cast hk₂
    have hm₀' : (m₀ : ℚ) = 3 * a₁ * a₂ + 8 * r + 16 * s := by exact_mod_cast hm₀
    ext <;> simp [w, w_int, w_even, Y, b₀, h_rem, b, ofCoord_R1, ijk, u, v, omega,
      hm₀', ha₁', ha₂'] <;> ring
  -- Now show `w_int` has integer coordinates summing to an even integer, and `w_even ∈ hurwitz`.
  have hw_int_coords : ∃ c₀ c₁ c₂ c₃ : ℤ,
      w_int = ⟨(c₀ : ℚ), (c₁ : ℚ), (c₂ : ℚ), (c₃ : ℚ)⟩ ∧ 2 ∣ (c₀ + c₁ + c₂ + c₃) := by
    have ht₁' : (u₃ : ℚ) = s - u₁ - u₂ + 2 * t₁ := by exact_mod_cast ht₁
    have ht₂' : (v₃ : ℚ) = s + r - v₁ - v₂ + 2 * t₂ := by exact_mod_cast ht₂
    refine ⟨cb 0 * (-u₁ - u₂ - u₃ - v₁ - v₂ - v₃ + r) + cb 1 * (s + t₁ + t₂),
            2 * cb 2 - cb 3 - cb 0 * (u₃ - u₂ + v₂ - v₃) +
              cb 1 * (-2 * u₁ - u₂ + t₁ - v₁ + v₂ - t₂),
            -cb 2 + 2 * cb 3 - cb 0 * (u₁ - u₃ + v₃ - v₁) +
              cb 1 * (u₁ - u₂ - t₁ - v₁ - 2 * v₂ + t₂ + r),
            -cb 2 - cb 3 - cb 0 * (u₂ - u₁ + v₁ - v₂) +
              cb 1 * (u₁ + 2 * u₂ - 3 * s - 3 * t₁ + 2 * v₁ + v₂ - 3 * t₂ - r), ?_, ?_⟩
    · ext <;> simp [w_int, Y, b₀, ijk, u, v, omega, ht₁', ht₂'] <;> ring
    · refine ⟨-(cb 0 * (s + t₁ + t₂)) - cb 1 * (s + t₁ + t₂), ?_⟩
      rw [ht₁, ht₂]; ring
  obtain ⟨c₀, c₁, c₂, c₃, hw_int_eq, hc_even⟩ := hw_int_coords
  have hw_even_hur : w_even ∈ hurwitz := by
    have hb_hur : b ∈ hurwitz := R1_le_hurwitz ⟨cb, rfl⟩
    have hb₀_hur : b₀ ∈ hurwitz := hurwitz.add_mem
      (by convert hurwitz.algebraMap_mem (cb 0); ext <;> simp)
      (by rw [Int.cast_smul_eq_zsmul ℚ]; exact hurwitz.smul_mem omega_mem_hurwitz (cb 1))
    have hY_hur : Y ∈ hurwitz := by
      refine hurwitz.add_mem (hurwitz.smul_mem ?_ (cb 2)) (hurwitz.smul_mem ?_ (cb 3))
      · exact mem_hurwitz_of_int 0 2 (-1) (-1)
      · exact mem_hurwitz_of_int 0 (-1) 2 (-1)
    have hijk_hur : ijk ∈ hurwitz := mem_hurwitz_of_int 0 1 1 1
    have hu_hur : u ∈ hurwitz := mem_hurwitz_of_int 0 u₁ u₂ u₃
    have hv_hur : v ∈ hurwitz := mem_hurwitz_of_int 0 v₁ v₂ v₃
    have h_rem_hur : h_rem ∈ hurwitz := hurwitz.add_mem
      (hurwitz.smul_mem (mem_hurwitz_of_int 0 1 0 0) (cb 2))
      (hurwitz.smul_mem (mem_hurwitz_of_int 0 0 1 0) (cb 3))
    have hsmul_int : ∀ (c : ℤ) (q : B2), (c : ℚ) • q = c • q := fun c q ↦
      Int.cast_smul_eq_zsmul ℚ c q
    refine hurwitz.add_mem (hurwitz.add_mem (hurwitz.add_mem (hurwitz.add_mem
      (hurwitz.add_mem ?_ ?_) ?_) ?_) ?_) ?_
    · exact hurwitz.smul_mem hb_hur s
    · rw [show (2 * (r : ℚ)) = ((2 * r : ℤ) : ℚ) by push_cast; ring, hsmul_int]
      exact hurwitz.smul_mem h_rem_hur (2 * r)
    · exact hurwitz.smul_mem hY_hur _
    · rw [show (2 * (k₁ : ℚ)) = ((2 * k₁ : ℤ) : ℚ) by push_cast; ring,
          show (2 * (k₂ : ℚ)) = ((2 * k₂ : ℤ) : ℚ) by push_cast; ring, hsmul_int, hsmul_int]
      exact hurwitz.add_mem
        (hurwitz.smul_mem (hurwitz.mul_mem (hurwitz.mul_mem hijk_hur hb₀_hur) hv_hur) (2 * k₁))
        (hurwitz.smul_mem (hurwitz.mul_mem (hurwitz.mul_mem hu_hur hb₀_hur) hijk_hur) (2 * k₂))
    · exact hurwitz.smul_mem (hurwitz.mul_mem (hurwitz.mul_mem hu_hur hb_hur) hv_hur) 4
    · rw [show (2 * (a₁ : ℚ)) = ((2 * a₁ : ℤ) : ℚ) by push_cast; ring,
          show (2 * (a₂ : ℚ)) = ((2 * a₂ : ℤ) : ℚ) by push_cast; ring, hsmul_int, hsmul_int]
      exact hurwitz.add_mem
        (hurwitz.smul_mem (hurwitz.mul_mem (hurwitz.mul_mem hijk_hur h_rem_hur) hv_hur) (2 * a₁))
        (hurwitz.smul_mem (hurwitz.mul_mem (hurwitz.mul_mem hu_hur h_rem_hur) hijk_hur) (2 * a₂))
  obtain ⟨ce, hce⟩ := hw_even_hur
  have hw_int_hur : w_int ∈ hurwitz := by
    rw [hw_int_eq]; exact mem_hurwitz_of_int c₀ c₁ c₂ c₃
  obtain ⟨ci, hci⟩ := hw_int_hur
  have hnrd_w_int : nrd w_int = (((c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℤ) : ℚ)) := by
    rw [hw_int_eq]; simp [nrd]
  have heven_sq : (2 : ℤ) ∣ c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
    obtain ⟨m, hm⟩ := hc_even
    have hmod : (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) - (c₀ + c₁ + c₂ + c₃) =
        2 * (c₀ * (c₀ - 1) / 2 + c₁ * (c₁ - 1) / 2 + c₂ * (c₂ - 1) / 2 + c₃ * (c₃ - 1) / 2) := by
      have e0 := Int.even_mul_pred_self c₀
      have e1 := Int.even_mul_pred_self c₁
      have e2 := Int.even_mul_pred_self c₂
      have e3 := Int.even_mul_pred_self c₃
      obtain ⟨k0, hk0⟩ := e0; obtain ⟨k1, hk1⟩ := e1
      obtain ⟨k2, hk2⟩ := e2; obtain ⟨k3, hk3⟩ := e3
      rw [show c₀ * (c₀ - 1) = 2 * k0 by linarith, show c₁ * (c₁ - 1) = 2 * k1 by linarith,
          show c₂ * (c₂ - 1) = 2 * k2 by linarith, show c₃ * (c₃ - 1) = 2 * k3 by linarith]
      simp only [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
      linarith
    exact ⟨m + (c₀ * (c₀ - 1) / 2 + c₁ * (c₁ - 1) / 2 + c₂ * (c₂ - 1) / 2 + c₃ * (c₃ - 1) / 2),
      by linarith⟩
  have hw_even_hur' : w_even ∈ hurwitz := ⟨ce, hce⟩
  have hstar_even : star w_even ∈ hurwitz := by
    rw [← hce]
    refine ⟨![ce 0 + ce 3, -ce 1, -ce 2, -ce 3], ?_⟩
    rw [ofCoord_hurB, ofCoord_hurB]; ext <;> simp <;> ring
  have hcross_hur : w_int * star w_even ∈ hurwitz := hurwitz.mul_mem ⟨ci, hci⟩ hstar_even
  obtain ⟨cc, hcc⟩ := hcross_hur
  have htr_cross : 2 * (w_int * star w_even).re = ((2 * cc 0 + cc 3 : ℤ) : ℚ) := by
    rw [← hcc]; exact twice_re cc
  obtain ⟨m_even, hm_even⟩ := exists_nrd_eq_nat hw_even_hur'
  obtain ⟨k_int, hk_int⟩ := heven_sq
  have hnrd_w : nrd w = ((k_int + 2 * (m_even : ℤ) + (2 * cc 0 + cc 3) : ℤ) : ℚ) * 2 := by
    have hsplit : nrd (w_int + (2 : ℚ) • w_even) =
        nrd w_int + 4 * nrd w_even + 2 * (2 * (w_int * star w_even).re) := by
      simp [nrd]; ring
    change nrd (w_int + (2 : ℚ) • w_even) = _
    rw [hsplit, hnrd_w_int, hm_even, htr_cross, hk_int]
    push_cast
    ring
  rw [hz_eq]
  refine ⟨k_int + 2 * (m_even : ℤ) + (2 * cc 0 + cc 3), ?_⟩
  have hn8 : nrd ((8 : ℚ) • w) = 64 * nrd w := by simp [nrd]; ring
  rw [hn8, hnrd_w]
  push_cast
  ring

private lemma sqD_coords_R1 {n : ℕ} (hn8 : n % 8 = 3) {q : B2} (hq : q ∈ EmbPos n 0) :
    ∃ a u₁ u₂ u₃ s : ℤ, a % 4 = 1 ∧
      sqD (-(n : ℤ)) q = ⟨0, (a + 8 * u₁ : ℤ), (a + 8 * u₂ : ℤ), (a + 8 * u₃ : ℤ)⟩ ∧
      (n : ℤ) = 3 * a ^ 2 + 16 * s ∧ s % 2 = (u₁ + u₂ + u₃) % 2 := by
  have hq_R1 : q ∈ R1 := hq.1.1
  obtain ⟨x, hx⟩ := hq_R1
  have hD_int : -(n : ℤ) < 0 := by omega
  have hD : (-(n : ℤ) : ℚ) < 0 := by exact_mod_cast hD_int
  have hre : (sqD (-(n : ℤ)) q).re = 0 := sqD_re hD_int hq.1
  have hsq_eq : sqD (-(n : ℤ)) q =
      ⟨0, ((x 1 + 8 * x 2 : ℤ) : ℚ), ((x 1 + 8 * x 3 : ℤ) : ℚ), ((x 1 : ℤ) : ℚ)⟩ := by
    have h1 : (sqD (-(n : ℤ)) q).imI = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by
      rw [← hx, sqD, ofCoord_R1]; simp; ring
    have h2 : (sqD (-(n : ℤ)) q).imJ = ((x 1 + 8 * x 3 : ℤ) : ℚ) := by
      rw [← hx, sqD, ofCoord_R1]; simp; ring
    have h3 : (sqD (-(n : ℤ)) q).imK = ((x 1 : ℤ) : ℚ) := by
      rw [← hx, sqD, ofCoord_R1]; simp; ring
    ext
    · exact hre
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨z, hz1, hz4⟩ := hq.2
  have hz_eq : (z : ℚ) = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by
    rw [← hz1, hsq_eq]
  have hz_int : z = x 1 + 8 * x 2 := by exact_mod_cast hz_eq
  have hx1_mod4 : x 1 % 4 = 1 := by omega
  have hnrd : nrd (sqD (-(n : ℤ)) q) = (n : ℚ) := by
    rw [nrd_sqD hD_int hq.1]; push_cast; ring
  have hn_int : (n : ℤ) = (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 := by
    rw [hsq_eq, nrd] at hnrd
    dsimp only at hnrd
    have hnrd' : (((x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = (n : ℚ) := by
      push_cast at hnrd ⊢; linarith
    exact_mod_cast hnrd'.symm
  have hs_div : (16 : ℤ) ∣ (n : ℤ) - 3 * x 1 ^ 2 := by
    refine ⟨x 1 * (x 2 + x 3) + 4 * (x 2 ^ 2 + x 3 ^ 2), ?_⟩
    linear_combination hn_int
  obtain ⟨s, hs⟩ := hs_div
  have hs_mod : s % 2 = (x 2 + x 3 + 0) % 2 := by
    have h16 : 16 * s = 16 * (x 1 * (x 2 + x 3) + 4 * (x 2 ^ 2 + x 3 ^ 2)) := by
      linarith [hn_int, hs]
    have hs_eq : s = x 1 * (x 2 + x 3) + 4 * (x 2 ^ 2 + x 3 ^ 2) := by linarith
    have hx1_odd : x 1 % 2 = 1 := by omega
    rw [hs_eq]
    have hmul : (x 1 * (x 2 + x 3)) % 2 = (x 2 + x 3) % 2 := by
      rw [Int.mul_emod, hx1_odd, one_mul, Int.emod_emod]
    omega
  exact ⟨x 1, x 2, x 3, 0, s, hx1_mod4, by simpa using hsq_eq, by linarith, hs_mod⟩

private lemma sqD_coords_R2_conj {n : ℕ} (hn8 : n % 8 = 3) {q : B2} (hq : q ∈ EmbPos n 1) :
    ∃ a u₁ u₂ u₃ s : ℤ, a % 4 = 1 ∧
      star gConj * sqD (-(n : ℤ)) q * gConj =
        ⟨0, (a + 8 * u₁ : ℤ), (a + 8 * u₂ : ℤ), (a + 8 * u₃ : ℤ)⟩ ∧
      25 * (n : ℤ) = 3 * a ^ 2 + 16 * s ∧ s % 2 = (u₁ + u₂ + u₃) % 2 := by
  have hD_int : -(n : ℤ) < 0 := by omega
  have hD : (-(n : ℤ) : ℚ) < 0 := by exact_mod_cast hD_int
  have hq''_R1 : star gConj * q * gConj ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hq.1.1).2
  obtain ⟨x, hx⟩ := hq''_R1
  have hsq_rel : star gConj * sqD (-(n : ℤ)) q * gConj =
      (2 : ℚ) • (star gConj * q * gConj) + (5 * (n : ℤ) : ℚ) • (1 : B2) := by
    simp only [sqD]
    ext <;> simp [gConj] <;> ring
  have hre : (star gConj * sqD (-(n : ℤ)) q * gConj).re = 0 := by
    have hre0 := sqD_re hD_int hq.1
    have : (star gConj * sqD (-(n : ℤ)) q * gConj).re = 5 * (sqD (-(n : ℤ)) q).re := by
      simp [gConj]; ring
    rw [this, hre0, mul_zero]
  have hsq_eq : star gConj * sqD (-(n : ℤ)) q * gConj =
      ⟨0, ((x 1 + 8 * x 2 : ℤ) : ℚ), ((x 1 + 8 * x 3 : ℤ) : ℚ), ((x 1 : ℤ) : ℚ)⟩ := by
    have h1 : (star gConj * sqD (-(n : ℤ)) q * gConj).imI = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by
      rw [hsq_rel, ← hx, ofCoord_R1]; simp; ring
    have h2 : (star gConj * sqD (-(n : ℤ)) q * gConj).imJ = ((x 1 + 8 * x 3 : ℤ) : ℚ) := by
      rw [hsq_rel, ← hx, ofCoord_R1]; simp; ring
    have h3 : (star gConj * sqD (-(n : ℤ)) q * gConj).imK = ((x 1 : ℤ) : ℚ) := by
      rw [hsq_rel, ← hx, ofCoord_R1]; simp; ring
    ext
    · exact hre
    · exact h1
    · exact h2
    · exact h3
  have hsq_inv : sqD (-(n : ℤ)) q =
      (1 / 25 : ℚ) • (gConj * (star gConj * sqD (-(n : ℤ)) q * gConj) * star gConj) := by
    ext <;> simp [gConj] <;> ring
  have himI_rel : 25 * (sqD (-(n : ℤ)) q).imI =
      -3 * (star gConj * sqD (-(n : ℤ)) q * gConj).imI -
        4 * (star gConj * sqD (-(n : ℤ)) q * gConj).imJ := by
    nth_rw 1 [hsq_inv]; simp [gConj]; ring
  obtain ⟨z, hz1, hz4⟩ := hq.2
  have h25z : 25 * z = -3 * (x 1 + 8 * x 2) - 4 * (x 1 + 8 * x 3) := by
    have hq_eq : (25 * (z : ℚ)) = ((-3 * (x 1 + 8 * x 2) - 4 * (x 1 + 8 * x 3) : ℤ) : ℚ) := by
      rw [← hz1, himI_rel, hsq_eq]; push_cast; ring
    exact_mod_cast hq_eq
  have hx1_mod4 : x 1 % 4 = 1 := by omega
  have hnrd : nrd (star gConj * sqD (-(n : ℤ)) q * gConj) = 25 * (n : ℚ) := by
    rw [nrd_mul_B2', nrd_mul_B2', nrd_sqD hD_int hq.1,
      show nrd (star gConj) = 5 by simp [nrd, gConj]; norm_num,
      show nrd gConj = 5 by simp [nrd, gConj]; norm_num]
    push_cast; ring
  have hn_int : 25 * (n : ℤ) = (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 := by
    rw [hsq_eq, nrd] at hnrd
    dsimp only at hnrd
    have hnrd' : (((x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) =
        (25 * (n : ℤ) : ℚ) := by
      push_cast at hnrd ⊢; linarith
    exact_mod_cast hnrd'.symm
  have hs_div : (16 : ℤ) ∣ 25 * (n : ℤ) - 3 * x 1 ^ 2 := by
    refine ⟨x 1 * (x 2 + x 3) + 4 * (x 2 ^ 2 + x 3 ^ 2), ?_⟩
    linear_combination hn_int
  obtain ⟨s, hs⟩ := hs_div
  have hs_mod : s % 2 = (x 2 + x 3 + 0) % 2 := by
    have h16 : 16 * s = 16 * (x 1 * (x 2 + x 3) + 4 * (x 2 ^ 2 + x 3 ^ 2)) := by
      linarith [hn_int, hs]
    have hs_eq : s = x 1 * (x 2 + x 3) + 4 * (x 2 ^ 2 + x 3 ^ 2) := by linarith
    have hx1_odd : x 1 % 2 = 1 := by omega
    rw [hs_eq]
    have hmul : (x 1 * (x 2 + x 3)) % 2 = (x 2 + x 3) % 2 := by
      rw [Int.mul_emod, hx1_odd, one_mul, Int.emod_emod]
    omega
  exact ⟨x 1, x 2, x 3, 0, s, hx1_mod4, by simpa using hsq_eq, by linarith, hs_mod⟩

lemma nrd_bMinus_eq_32_mul_nat {n : ℕ} (hn8 : n % 8 = 3) {i j : Fin 2} {q₁ q₂ b : B2}
    (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j) (hb : b ∈ bimod i j) :
    ∃ n₂ : ℕ, (n : ℚ) * nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * n₂ := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hD_int : -(n : ℤ) < 0 := by omega
  have hD : (-(n : ℤ) : ℚ) < 0 := by exact_mod_cast hD_int
  have hcore_gen : ∀ {m₀ m₁ m₂ a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ s₁ s₂ : ℤ} {b₀ : B2}
      {sq₁ sq₂ : B2},
      b₀ ∈ R1 → a₁ % 4 = 1 → a₂ % 4 = 1 →
      sq₁ = ⟨0, (a₁ + 8 * u₁ : ℤ), (a₁ + 8 * u₂ : ℤ), (a₁ + 8 * u₃ : ℤ)⟩ →
      sq₂ = ⟨0, (a₂ + 8 * v₁ : ℤ), (a₂ + 8 * v₂ : ℤ), (a₂ + 8 * v₃ : ℤ)⟩ →
      m₁ = 3 * a₁ ^ 2 + 16 * s₁ → m₂ = 3 * a₂ ^ 2 + 16 * s₂ →
      s₁ % 2 = (u₁ + u₂ + u₃) % 2 → s₂ % 2 = (v₁ + v₂ + v₃) % 2 →
      (∃ w : ℤ, m₀ = 3 * a₁ * a₂ + 8 * w ∧ w % 2 = (s₁ + s₂) % 2) →
      ∃ k : ℤ, nrd ((m₀ : ℚ) • b₀ + sq₁ * b₀ * sq₂) = (128 * k : ℤ) := by
    rintro m₀ m₁ m₂ a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ s₁ s₂ b₀ sq₁ sq₂ hb₀ ha₁ ha₂ hsq₁ hsq₂ hm₁ hm₂
      hsu₁ hsu₂ ⟨w, hw, hw_mod⟩
    obtain ⟨cb, rfl⟩ := hb₀
    have hres := dvd_128_nrd_R1_unified a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ (w - 2 * s₁) s₁ m₀ cb
      ha₁ ha₂ (by linarith) hsu₁ (by omega)
    rw [← hsq₁, ← hsq₂] at hres
    simpa [Int.cast_smul_eq_zsmul ℚ] using hres
  have h8_diff : ∀ {m a b : ℤ}, a % 4 = 1 → b % 4 = 1 → (16 : ℤ) ∣ 3 * (a ^ 2 - b ^ 2) →
      (8 : ℤ) ∣ a - b := by
    intro m a b ha hb hdiv
    rcases (by omega : a % 8 = 1 ∨ a % 8 = 5) with ha8 | ha8 <;>
      rcases (by omega : b % 8 = 1 ∨ b % 8 = 5) with hb8 | hb8
    · exact ⟨(a - b) / 8, by omega⟩
    · exfalso
      obtain ⟨qa, hqa⟩ : ∃ q : ℤ, a = 8 * q + 1 := ⟨a / 8, by omega⟩
      obtain ⟨qb, hqb⟩ : ∃ q : ℤ, b = 8 * q + 5 := ⟨b / 8, by omega⟩
      obtain ⟨t, ht⟩ := hdiv
      have : 3 * (a ^ 2 - b ^ 2) = 16 * (12 * qa ^ 2 + 3 * qa - 12 * qb ^ 2 -
          15 * qb - 5) + 8 := by rw [hqa, hqb]; ring
      omega
    · exfalso
      obtain ⟨qa, hqa⟩ : ∃ q : ℤ, a = 8 * q + 5 := ⟨a / 8, by omega⟩
      obtain ⟨qb, hqb⟩ : ∃ q : ℤ, b = 8 * q + 1 := ⟨b / 8, by omega⟩
      obtain ⟨t, ht⟩ := hdiv
      have : 3 * (a ^ 2 - b ^ 2) = 16 * (12 * qa ^ 2 + 15 * qa - 12 * qb ^ 2 -
          3 * qb + 4) + 8 := by rw [hqa, hqb]; ring
      omega
    · exact ⟨(a - b) / 8, by omega⟩
  have hcore00 : ∀ {p₁ p₂ b₀ : B2}, p₁ ∈ EmbPos n 0 → p₂ ∈ EmbPos n 0 → b₀ ∈ R1 →
      ∃ k : ℤ, nrd ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) =
        (128 * k : ℤ) := by
    intro p₁ p₂ b₀ hp₁ hp₂ hb₀
    obtain ⟨a₁, u₁, u₂, u₃, s₁, ha₁, hsq₁, hn₁, hsu₁⟩ := sqD_coords_R1 hn8 hp₁
    obtain ⟨a₂, v₁, v₂, v₃, s₂, ha₂, hsq₂, hn₂, hsu₂⟩ := sqD_coords_R1 hn8 hp₂
    have hd_div : (8 : ℤ) ∣ a₁ - a₂ :=
      h8_diff ha₁ ha₂ ⟨s₂ - s₁, by linarith⟩ (m := 0)
    obtain ⟨d, hd⟩ := hd_div
    refine hcore_gen hb₀ ha₁ ha₂ hsq₁ hsq₂ hn₁ hn₂ hsu₁ hsu₂
      ⟨s₁ + s₂ + 12 * d ^ 2, ?_, by omega⟩
    have ha12 : a₁ ^ 2 + a₂ ^ 2 = 2 * a₁ * a₂ + 64 * d ^ 2 := by
      linear_combination (a₁ - a₂ + 8 * d) * hd
    linarith [hn₁, hn₂, ha12]
  have h128_to_32 : ∀ {p₁ p₂ b₀ : B2}, p₁ ∈ EmbPos n i → p₂ ∈ EmbPos n j → b₀ ∈ bimod i j →
      (∃ k : ℤ, nrd ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) =
        (128 * k : ℤ)) →
      ∃ n₂ : ℕ, (n : ℚ) * nrd (bMinus (-(n : ℤ)) p₁ p₂ b₀) = 32 * n₂ := by
    rintro p₁ p₂ b₀ hp₁ hp₂ hb₀ ⟨k, hk⟩
    have hbm : (n : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ =
        (1 / 2 : ℚ) • ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) := by
      simp only [bMinus]
      ext <;> (simp; field_simp [hn0])
    have hn_bm : (n : ℚ) ^ 2 * nrd (bMinus (-(n : ℤ)) p₁ p₂ b₀) =
        (1 / 4 : ℚ) * nrd ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) := by
      have hn_smul : ∀ (c : ℚ) (x : B2), nrd (c • x) = c ^ 2 * nrd x := fun c x ↦ by
        simp [nrd]; ring
      have := congrArg nrd hbm
      rw [hn_smul, hn_smul] at this
      linarith
    rw [hk] at hn_bm
    have hdiv_n : (n : ℚ) * nrd (bMinus (-(n : ℤ)) p₁ p₂ b₀) = 32 * ((k : ℚ) / (n : ℚ)) := by
      push_cast at hn_bm
      field_simp [hn0] at hn_bm ⊢
      linarith
    have hk_div : (n : ℤ) ∣ k := by
      have hb_hur := bimod_le_hurwitz i j hb₀
      obtain ⟨mb, hmb⟩ := exists_nrd_eq_nat hb_hur
      obtain ⟨n1, hn1⟩ := nrd_bPlus_eq_nat (by omega : n % 2 = 1) hp₁.1 hp₂.1 hb₀
      have hsum := nrd_bPlus_add_bMinus hD_int hp₁.1 hp₂.1 b₀
      have hbm_int : (n : ℚ) * nrd (bMinus (-(n : ℤ)) p₁ p₂ b₀) =
          (((n : ℤ) * (mb : ℤ) - (n1 : ℤ) : ℤ) : ℚ) := by
        push_cast
        linear_combination (n : ℚ) * hsum + (n : ℚ) * hmb - hn1
      have h32k : (n : ℤ) * ((n : ℤ) * (mb : ℤ) - (n1 : ℤ)) = 32 * k := by
        have hq : (((n : ℤ) * ((n : ℤ) * (mb : ℤ) - (n1 : ℤ)) : ℤ) : ℚ) = (32 * k : ℚ) := by
          field_simp [hn0] at hdiv_n
          have h1 : (n : ℚ) * ((n : ℚ) * nrd (bMinus (-(n : ℤ)) p₁ p₂ b₀)) = 32 * (k : ℚ) := by
            rw [← hdiv_n]; ring
          rw [hbm_int] at h1
          push_cast at h1 ⊢
          exact h1
        exact_mod_cast hq
      have hcop : IsCoprime (32 : ℤ) (n : ℤ) := by
        have hn_odd : (n : ℤ) % 2 = 1 := by omega
        have h2 : IsCoprime (2 : ℤ) (n : ℤ) := ⟨-((n : ℤ) / 2), 1, by omega⟩
        simpa [show (32 : ℤ) = 2 ^ 5 by norm_num] using h2.pow_left (m := 5)
      exact hcop.symm.dvd_of_dvd_mul_left ⟨(n : ℤ) * (mb : ℤ) - (n1 : ℤ), h32k.symm⟩
    obtain ⟨m₂, rfl⟩ := hk_div
    have hm2_nn : 0 ≤ m₂ := by
      have := mul_nonneg (Nat.cast_nonneg n) (nrd_nonneg (bMinus (-(n : ℤ)) p₁ p₂ b₀))
      rw [hdiv_n] at this
      have hm2q : (0 : ℚ) ≤ 32 * (m₂ : ℚ) := by
        calc (0 : ℚ) ≤ 32 * (((n : ℤ) * m₂ : ℤ) : ℚ) / (n : ℚ) := by
              rw [mul_div_assoc]; exact this
          _ = 32 * (m₂ : ℚ) := by push_cast; field_simp [hn0]
      exact_mod_cast (by linarith : (0 : ℚ) ≤ m₂)
    refine ⟨m₂.toNat, ?_⟩
    rw [hdiv_n, ← Int.cast_natCast (R := ℚ) m₂.toNat, Int.toNat_of_nonneg hm2_nn]
    push_cast
    field_simp [hn0]
  have h10 : ∀ {p₁ p₂ b₀ : B2}, p₁ ∈ EmbPos n 1 → p₂ ∈ EmbPos n 0 → b₀ ∈ (I12 : Set B2) →
      ∃ k : ℤ, nrd ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) =
        (128 * k : ℤ) := by
    intro p₁ p₂ b₀ hp₁ hp₂ hb₀
    let b₀' : B2 := star gConj * b₀
    have hb₀' : b₀' ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hb₀).2
    obtain ⟨a₁, u₁, u₂, u₃, s₁, ha₁, hsq₁, hn₁, hsu₁⟩ := sqD_coords_R2_conj hn8 hp₁
    obtain ⟨a₂, v₁, v₂, v₃, s₂, ha₂, hsq₂, hn₂, hsu₂⟩ := sqD_coords_R1 hn8 hp₂
    have ha₂5 : (5 * a₂) % 4 = 1 := by omega
    have hd_div : (8 : ℤ) ∣ a₁ - 5 * a₂ :=
      h8_diff ha₁ ha₂5 ⟨25 * s₂ - s₁, by linarith⟩ (m := 0)
    obtain ⟨d, hd⟩ := hd_div
    have hw_div : (8 : ℤ) ∣ 5 * (n : ℤ) - 3 * a₁ * a₂ := by
      have h5 : 5 * (5 * (n : ℤ) - 3 * a₁ * a₂) = 8 * (s₁ + 25 * s₂ + 12 * d ^ 2) := by
        have ha12 : a₁ ^ 2 + 25 * a₂ ^ 2 = 10 * a₁ * a₂ + 64 * d ^ 2 := by
          linear_combination (a₁ - 5 * a₂ + 8 * d) * hd
        linarith [hn₁, hn₂, ha12]
      have hcop58 : IsCoprime (5 : ℤ) 8 := ⟨-3, 2, by norm_num⟩
      exact hcop58.symm.dvd_of_dvd_mul_left ⟨s₁ + 25 * s₂ + 12 * d ^ 2, h5⟩
    obtain ⟨w, hw⟩ := hw_div
    have hw_mod : w % 2 = (s₁ + s₂) % 2 := by
      have h5w : 5 * w = s₁ + 25 * s₂ + 12 * d ^ 2 := by
        have ha12 : a₁ ^ 2 + 25 * a₂ ^ 2 = 10 * a₁ * a₂ + 64 * d ^ 2 := by
          linear_combination (a₁ - 5 * a₂ + 8 * d) * hd
        linarith [hn₁, hn₂, ha12, hw]
      omega
    obtain ⟨k', hk'⟩ := hcore_gen (m₀ := 5 * (n : ℤ)) hb₀' ha₁ ha₂ hsq₁ hsq₂ hn₁ hn₂ hsu₁ hsu₂
      ⟨w, by linarith, hw_mod⟩
    have hmul_rel : ((5 * (n : ℤ) : ℤ) : ℚ) • b₀' +
          (star gConj * sqD (-(n : ℤ)) p₁ * gConj) * b₀' * sqD (-(n : ℤ)) p₂ =
        (5 : ℚ) • (star gConj * ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂)) := by
      let c5 : B2 := ⟨5, 0, 0, 0⟩
      have hgs : gConj * star gConj = c5 := by ext <;> simp [gConj, c5]; norm_num
      have h5 : ∀ x : B2, x * c5 = (5 : ℚ) • x := by
        intro x; ext <;> (simp [c5]; ring)
      simp only [b₀']
      calc ((5 * (n : ℤ) : ℤ) : ℚ) • (star gConj * b₀) +
              (star gConj * sqD (-(n : ℤ)) p₁ * gConj) * (star gConj * b₀) * sqD (-(n : ℤ)) p₂
          = (5 : ℚ) • (star gConj * ((n : ℚ) • b₀)) +
              star gConj * sqD (-(n : ℤ)) p₁ * (gConj * star gConj) * b₀ * sqD (-(n : ℤ)) p₂ := by
              push_cast; simp only [mul_assoc, mul_smul_comm, smul_smul]
        _ = (5 : ℚ) • (star gConj * ((n : ℚ) • b₀)) +
              star gConj * sqD (-(n : ℤ)) p₁ * c5 * b₀ * sqD (-(n : ℤ)) p₂ := by
              rw [hgs]
        _ = (5 : ℚ) • (star gConj * ((n : ℚ) • b₀)) +
              (5 : ℚ) • (star gConj * (sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂)) := by
              rw [h5, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (sqD (-(n : ℤ)) p₁)]
        _ = (5 : ℚ) • (star gConj * ((n : ℚ) • b₀ +
              sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂)) := by
              rw [← smul_add, ← mul_add]
    have hnrd_eq : nrd (((5 * (n : ℤ) : ℤ) : ℚ) • b₀' +
          (star gConj * sqD (-(n : ℤ)) p₁ * gConj) * b₀' * sqD (-(n : ℤ)) p₂) =
        125 * nrd ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) := by
      rw [hmul_rel]
      have hn5 : ∀ x : B2, nrd ((5 : ℚ) • x) = 25 * nrd x := by
        intro x; simp [nrd]; ring
      rw [hn5, nrd_mul_B2', show nrd (star gConj) = 5 by simp [nrd, gConj]; norm_num]
      ring
    have h_int : ∃ z : ℤ, nrd ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) =
        (z : ℚ) := by
      have hb₀_hur : b₀ ∈ hurwitz := I12_le_hurwitz hb₀
      have h1_hur : sqD (-(n : ℤ)) p₁ ∈ hurwitz := by
        simp only [sqD]
        refine hurwitz.sub_mem (hurwitz.smul_mem (ord_le_hurwitz 1 hp₁.1.1) 2) ?_
        convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
      have h2_hur : sqD (-(n : ℤ)) p₂ ∈ hurwitz := by
        simp only [sqD]
        refine hurwitz.sub_mem (hurwitz.smul_mem (ord_le_hurwitz 0 hp₂.1.1) 2) ?_
        convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
      have hz_hur : (n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂ ∈ hurwitz := by
        refine hurwitz.add_mem ?_ (hurwitz.mul_mem (hurwitz.mul_mem h1_hur hb₀_hur) h2_hur)
        have : (n : ℚ) • b₀ = (n : ℤ) • b₀ := by rw [← Int.cast_smul_eq_zsmul ℚ]; simp
        rw [this]
        exact hurwitz.smul_mem hb₀_hur (n : ℤ)
      obtain ⟨m, hm⟩ := exists_nrd_eq_nat hz_hur
      exact ⟨(m : ℤ), by push_cast; exact hm⟩
    obtain ⟨z, hz⟩ := h_int
    have h125z : 125 * z = 128 * k' := by
      have hq : ((125 * z : ℤ) : ℚ) = ((128 * k' : ℤ) : ℚ) := by
        push_cast; rw [← hz, ← hnrd_eq, hk']; push_cast; ring
      exact_mod_cast hq
    have hcop125 : IsCoprime (125 : ℤ) 128 := ⟨-43, 42, by norm_num⟩
    have h128_dvd : (128 : ℤ) ∣ z := hcop125.symm.dvd_of_dvd_mul_left ⟨k', h125z⟩
    obtain ⟨k, rfl⟩ := h128_dvd
    exact ⟨k, by rw [hz]⟩
  fin_cases i <;> fin_cases j
  · exact h128_to_32 hq₁ hq₂ hb (hcore00 hq₁ hq₂ hb)
  · rcases hb with ⟨b', hb', rfl⟩
    obtain ⟨k, hk⟩ := h10 hq₂ hq₁ hb'
    refine h128_to_32 hq₁ hq₂ ⟨b', hb', rfl⟩ ⟨k, ?_⟩
    have hs1 : star (sqD (-(n : ℤ)) q₁) = -sqD (-(n : ℤ)) q₁ := by
      have hre := sqD_re hD_int hq₁.1; ext <;> simp [hre]
    have hs2 : star (sqD (-(n : ℤ)) q₂) = -sqD (-(n : ℤ)) q₂ := by
      have hre := sqD_re hD_int hq₂.1; ext <;> simp [hre]
    have hstar : star ((n : ℚ) • star b' + sqD (-(n : ℤ)) q₁ * star b' * sqD (-(n : ℤ)) q₂) =
        (n : ℚ) • b' + sqD (-(n : ℤ)) q₂ * b' * sqD (-(n : ℤ)) q₁ := by
      simp only [star_add, Quaternion.star_smul, star_mul, star_star, hs1, hs2]
      simp [mul_assoc]
    rw [← nrd_star_B2, hstar]
    exact hk
  · exact h128_to_32 hq₁ hq₂ hb (h10 hq₁ hq₂ hb)
  · -- `(1, 1)`
    let b'' : B2 := star gConj * b * gConj
    have hb'' : b'' ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hb).2
    obtain ⟨a₁, u₁, u₂, u₃, s₁, ha₁, hsq₁, hn₁, hsu₁⟩ := sqD_coords_R2_conj hn8 hq₁
    obtain ⟨a₂, v₁, v₂, v₃, s₂, ha₂, hsq₂, hn₂, hsu₂⟩ := sqD_coords_R2_conj hn8 hq₂
    have hd_div : (8 : ℤ) ∣ a₁ - a₂ :=
      h8_diff ha₁ ha₂ ⟨s₂ - s₁, by linarith⟩ (m := 0)
    obtain ⟨d, hd⟩ := hd_div
    have hm₀_eq : 25 * (n : ℤ) = 3 * a₁ * a₂ + 8 * (s₁ + s₂ + 12 * d ^ 2) := by
      have ha12 : a₁ ^ 2 + a₂ ^ 2 = 2 * a₁ * a₂ + 64 * d ^ 2 := by
        linear_combination (a₁ - a₂ + 8 * d) * hd
      linarith [hn₁, hn₂, ha12]
    obtain ⟨k', hk'⟩ := hcore_gen (m₀ := 25 * (n : ℤ)) hb'' ha₁ ha₂ hsq₁ hsq₂ hn₁ hn₂ hsu₁ hsu₂
      ⟨s₁ + s₂ + 12 * d ^ 2, hm₀_eq, by omega⟩
    have hmul_rel : ((25 * (n : ℤ) : ℤ) : ℚ) • b'' +
          (star gConj * sqD (-(n : ℤ)) q₁ * gConj) * b'' *
            (star gConj * sqD (-(n : ℤ)) q₂ * gConj) =
        (25 : ℚ) • (star gConj * ((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) *
          gConj) := by
      have hconj_mul : ∀ x y : B2,
          (star gConj * x * gConj) * (star gConj * y * gConj) =
            (5 : ℚ) • (star gConj * (x * y) * gConj) := by
        intro x y; ext <;> simp [gConj] <;> ring
      simp only [b'']
      rw [hconj_mul, smul_mul_assoc, hconj_mul, smul_smul,
        show ((25 * (n : ℤ) : ℤ) : ℚ) = (25 : ℚ) * (n : ℚ) by push_cast; ring,
        ← smul_smul, show (5 : ℚ) * (5 : ℚ) = 25 by norm_num, ← smul_add]
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_assoc]
    have hnrd_eq : nrd (((25 * (n : ℤ) : ℤ) : ℚ) • b'' +
          (star gConj * sqD (-(n : ℤ)) q₁ * gConj) * b'' *
            (star gConj * sqD (-(n : ℤ)) q₂ * gConj)) =
        15625 * nrd ((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) := by
      rw [hmul_rel]
      have hn25 : ∀ x : B2, nrd ((25 : ℚ) • x) = 625 * nrd x := by
        intro x; simp [nrd]; ring
      rw [hn25, nrd_mul_B2', nrd_mul_B2',
        show nrd (star gConj) = 5 by simp [nrd, gConj]; norm_num,
        show nrd gConj = 5 by simp [nrd, gConj]; norm_num]
      ring
    have h_int : ∃ z : ℤ, nrd ((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) =
        (z : ℚ) := by
      have hb_hur : b ∈ hurwitz := R2_le_hurwitz hb
      have h1_hur : sqD (-(n : ℤ)) q₁ ∈ hurwitz := by
        simp only [sqD]
        refine hurwitz.sub_mem (hurwitz.smul_mem (ord_le_hurwitz 1 hq₁.1.1) 2) ?_
        convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
      have h2_hur : sqD (-(n : ℤ)) q₂ ∈ hurwitz := by
        simp only [sqD]
        refine hurwitz.sub_mem (hurwitz.smul_mem (ord_le_hurwitz 1 hq₂.1.1) 2) ?_
        convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
      have hz_hur : (n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂ ∈ hurwitz := by
        refine hurwitz.add_mem ?_ (hurwitz.mul_mem (hurwitz.mul_mem h1_hur hb_hur) h2_hur)
        have : (n : ℚ) • b = (n : ℤ) • b := by rw [← Int.cast_smul_eq_zsmul ℚ]; simp
        rw [this]
        exact hurwitz.smul_mem hb_hur (n : ℤ)
      obtain ⟨m, hm⟩ := exists_nrd_eq_nat hz_hur
      exact ⟨(m : ℤ), by push_cast; exact hm⟩
    obtain ⟨z, hz⟩ := h_int
    have h15625z : 15625 * z = 128 * k' := by
      have hq : ((15625 * z : ℤ) : ℚ) = ((128 * k' : ℤ) : ℚ) := by
        push_cast; rw [← hz, ← hnrd_eq, hk']; push_cast; rfl
      exact_mod_cast hq
    have hcop15625 : IsCoprime (15625 : ℤ) 128 := ⟨57, -6958, by norm_num⟩
    have h128_dvd : (128 : ℤ) ∣ z := hcop15625.symm.dvd_of_dvd_mul_left ⟨k', h15625z⟩
    obtain ⟨k, rfl⟩ := h128_dvd
    exact h128_to_32 hq₁ hq₂ hb ⟨k, by rw [hz]⟩

/-! ## Section 3: Representation numbers, `EmbPos` counts, and `coeff32` expansion -/

private lemma embPos0_ncard {n : ℕ} (hn8 : n % 8 = 3) :
    (EmbPos n 0).Finite ∧ 2 * (EmbPos n 0).ncard = e1 n := by
  let E1 : Set (ℤ × ℤ × ℤ) :=
    {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ) ∧
      v.1 % 4 = 1 ∧ v.1 % 8 = v.2.1 % 8 ∧ v.2.1 % 8 = v.2.2 % 8}
  have hfin_sphere : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ)}.Finite := by
    refine ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod
      ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod
       (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset ?_
    rintro ⟨x, y, z⟩ h
    change x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) at h
    have hbound : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ t ∧ t ≤ (n : ℤ) := by
      intro t ht
      have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      rcases le_total t 0 with ht0 | ht0
      · exact ⟨by nlinarith, by linarith⟩
      · exact ⟨by linarith, by nlinarith⟩
    exact ⟨hbound x (by nlinarith [sq_nonneg y, sq_nonneg z]),
           hbound y (by nlinarith [sq_nonneg x, sq_nonneg z]),
           hbound z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
  have hfin_E1 : E1.Finite := hfin_sphere.subset fun _ h ↦ h.1
  have hD_int : -(n : ℤ) < 0 := by omega
  let f : B2 → ℤ × ℤ × ℤ := fun q ↦
    ((sqD (-(n : ℤ)) q).imI.num, (sqD (-(n : ℤ)) q).imJ.num, (sqD (-(n : ℤ)) q).imK.num)
  have hf_map : ∀ {q : B2}, q ∈ EmbPos n 0 → f q ∈ E1 := by
    intro q hq
    obtain ⟨a, u₁, u₂, u₃, s, ha, hsq, hn, _⟩ := sqD_coords_R1 hn8 hq
    have hsum : (a + 8 * u₁) ^ 2 + (a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 = (n : ℤ) := by
      have hnrd := nrd_sqD hD_int hq.1
      rw [hsq, nrd] at hnrd; dsimp only at hnrd
      have hq' : (((a + 8 * u₁) ^ 2 + (a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 : ℤ) : ℚ) = (n : ℚ) := by
        push_cast at hnrd ⊢; linarith
      exact_mod_cast hq'
    have hf_eq : f q = (a + 8 * u₁, a + 8 * u₂, a + 8 * u₃) := by
      simp only [f, hsq]; rfl
    have hm1 : (a + 8 * u₁) % 4 = 1 := by omega
    have hm2 : (a + 8 * u₁) % 8 = (a + 8 * u₂) % 8 := by omega
    have hm3 : (a + 8 * u₂) % 8 = (a + 8 * u₃) % 8 := by omega
    rw [hf_eq]
    exact ⟨hsum, hm1, hm2, hm3⟩
  have hf_inj : Set.InjOn f (EmbPos n 0) := by
    intro q₁ hq₁ q₂ hq₂ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨a₁, u₁, u₂, u₃, _, _, hsq₁, _, _⟩ := sqD_coords_R1 hn8 hq₁
    obtain ⟨a₂, v₁, v₂, v₃, _, _, hsq₂, _, _⟩ := sqD_coords_R1 hn8 hq₂
    simp only [hsq₁, hsq₂] at h
    norm_cast at h
    have h1' : a₁ + 8 * u₁ = a₂ + 8 * v₁ := by simpa [Rat.num_intCast] using h.1
    have h2' : a₁ + 8 * u₂ = a₂ + 8 * v₂ := by simpa [Rat.num_intCast] using h.2.1
    have h3' : a₁ + 8 * u₃ = a₂ + 8 * v₃ := by simpa [Rat.num_intCast] using h.2.2
    have h1 : (sqD (-(n : ℤ)) q₁).imI = (sqD (-(n : ℤ)) q₂).imI := by
      rw [hsq₁, hsq₂]; dsimp only; exact_mod_cast h1'
    have h2 : (sqD (-(n : ℤ)) q₁).imJ = (sqD (-(n : ℤ)) q₂).imJ := by
      rw [hsq₁, hsq₂]; dsimp only; exact_mod_cast h2'
    have h3 : (sqD (-(n : ℤ)) q₁).imK = (sqD (-(n : ℤ)) q₂).imK := by
      rw [hsq₁, hsq₂]; dsimp only; exact_mod_cast h3'
    have hsq_eq : sqD (-(n : ℤ)) q₁ = sqD (-(n : ℤ)) q₂ := by
      ext
      · rw [sqD_re hD_int hq₁.1, sqD_re hD_int hq₂.1]
      · exact h1
      · exact h2
      · exact h3
    simp only [sqD] at hsq_eq
    ext
    · have := congrArg QuaternionAlgebra.re hsq_eq; simp at this; linarith
    · have := congrArg QuaternionAlgebra.imI hsq_eq; simp at this; linarith
    · have := congrArg QuaternionAlgebra.imJ hsq_eq; simp at this; linarith
    · have := congrArg QuaternionAlgebra.imK hsq_eq; simp at this; linarith
  have hbij : (EmbPos n 0).ncard = E1.ncard := by
    refine Set.ncard_congr (fun q _ ↦ f q) (fun _ hq ↦ hf_map hq)
      (fun _ _ ha hb h ↦ hf_inj ha hb h) ?_
    rintro ⟨x, y, z⟩ ⟨hsum, hx4, hxy, hyz⟩
    dsimp only at hsum hx4 hxy hyz
    have hz_odd : z % 2 = 1 := by omega
    have hn_odd : (n : ℤ) % 2 = 1 := by omega
    let q : B2 := ofCoord basisR1 ![(z - (n : ℤ)) / 2, z, (x - z) / 8, (y - z) / 8]
    have hq_R1 : q ∈ R1 := ⟨_, rfl⟩
    have hsq : sqD (-(n : ℤ)) q = ⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ := by
      have hc0 : 2 * ((z - (n : ℤ)) / 2) - z + (n : ℤ) = 0 := by omega
      have hc2 : z + 8 * ((x - z) / 8) = x := by omega
      have hc3 : z + 8 * ((y - z) / 8) = y := by omega
      have hc0q : (2 : ℚ) * (((z - (n : ℤ)) / 2 : ℤ) : ℚ) - z + (n : ℚ) = 0 := by exact_mod_cast hc0
      have hc2q : (z : ℚ) + 8 * (((x - z) / 8 : ℤ) : ℚ) = x := by exact_mod_cast hc2
      have hc3q : (z : ℚ) + 8 * (((y - z) / 8 : ℤ) : ℚ) = y := by exact_mod_cast hc3
      simp [q, sqD, ofCoord_R1]
      ext <;> simp <;> linarith
    have hq_emb : q ∈ Emb (-(n : ℤ)) 0 := by
      refine ⟨hq_R1, (root_iff q (by exact_mod_cast hD_int : (-(n : ℤ) : ℚ) < 0)).mpr ?_⟩
      have hre : q.re = -(n : ℚ) / 2 := by
        have := congrArg QuaternionAlgebra.re hsq
        simp [sqD] at this; linarith
      have hnrd : nrd q = ((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 := by
        have hns : nrd (sqD (-(n : ℤ)) q) = (n : ℚ) := by
          rw [hsq]; simp only [nrd]
          linarith [show (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 = (n : ℚ) by exact_mod_cast hsum]
        have hq_sq : nrd (sqD (-(n : ℤ)) q) = 4 * nrd q - (n : ℚ) ^ 2 := by
          simp only [sqD, nrd]; simp [hre]; ring
        push_cast; linarith
      exact ⟨by rw [hre]; push_cast; ring, by rw [hnrd]⟩
    refine ⟨q, ⟨hq_emb, ⟨x, by rw [hsq], hx4⟩⟩, ?_⟩
    simp only [f, hsq]; rfl
  have hfin_emb : (EmbPos n 0).Finite :=
    Set.Finite.of_finite_image (hfin_E1.subset fun _ ⟨_, hq, h⟩ ↦ h ▸ hf_map hq) hf_inj
  have he1_half : (setMod8Eq n).ncard = 2 * E1.ncard := by
    let pm : Set ℤ := {1, -1}
    have hpm_card : pm.ncard = 2 := by
      rw [show pm = ↑({1, -1} : Finset ℤ) by simp [pm], Set.ncard_coe_finset]; decide
    rw [← hpm_card, ← Set.ncard_prod]
    refine Set.ncard_congr
      (fun v _ ↦ (if v.1 % 4 = 1 then (1 : ℤ) else -1,
                   ((if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.1,
                    (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.1,
                    (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsum, hxy, hyz⟩
      obtain ⟨hx, _, _⟩ := odd_of_sum_sq hsum (by omega)
      dsimp only at hxy hyz
      refine ⟨by split_ifs <;> simp [pm], ⟨?_, ?_, ?_, ?_⟩⟩
      · dsimp only; split_ifs <;> linear_combination hsum
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs <;> omega
    · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hs, hv1, hv2, hv3⟩ := h
      rw [hs] at hv1 hv2 hv3
      rcases (by split_ifs <;> simp : (if x₁ % 4 = 1 then (1 : ℤ) else -1) = 1 ∨
        (if x₁ % 4 = 1 then (1 : ℤ) else -1) = -1) with h' | h'
      · rw [hs] at h'; rw [h', one_mul, one_mul] at hv1 hv2 hv3
        simp only [Prod.mk.injEq]; exact ⟨hv1, hv2, hv3⟩
      · rw [hs] at h'; rw [h'] at hv1 hv2 hv3
        simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨s, ⟨x, y, z⟩⟩ ⟨hs, hE1⟩
      dsimp only [pm, Set.mem_insert_iff, Set.mem_singleton_iff, E1, Set.mem_ofPred_eq] at hs hE1
      obtain ⟨hsum, hx4, hxy, hyz⟩ := hE1
      refine ⟨(s * x, s * y, s * z), ⟨?_, ?_, ?_⟩, ?_⟩
      · rcases hs with rfl | rfl <;> linear_combination hsum
      · rcases hs with rfl | rfl <;> dsimp only <;> omega
      · rcases hs with rfl | rfl <;> dsimp only <;> omega
      · rcases hs with rfl | rfl
        · simp only [one_mul, Prod.mk.injEq]
          exact ⟨by split_ifs; omega, by split_ifs; omega, by split_ifs; omega,
            by split_ifs; omega⟩
        · simp only [neg_mul, Prod.mk.injEq]
          exact ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
            by split_ifs <;> omega⟩
  refine ⟨hfin_emb, ?_⟩
  rw [hbij, ← he1_half, e1_eq_ncard_mod8 hn8]

private lemma mem_R2_of_E2 {n x y z : ℤ} (hn2 : n % 2 = 1) (hx2 : x % 2 = 1)
    (hy2 : y % 2 = 1) (hz2 : z % 2 = 1) (hx4 : x % 4 = 1) (hxy : x % 8 = y % 8)
    (hyz4 : y % 4 = z % 4) (hyz8 : y % 8 ≠ z % 8) :
    (1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - (n : ℚ) • (1 : B2)) ∈ R2 := by
  let q : B2 := (1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - (n : ℚ) • (1 : B2))
  have hlem2 : ∀ u v : ℤ, u % 2 = v % 2 → ((u - v) / 2) * 2 + v = u := by
    intro u v huv; omega
  have hlem8 : ∀ u v : ℤ, u % 8 = v % 8 → v + 8 * ((u - v) / 8) = u := by
    intro u v huv; omega
  have hq_hur : q ∈ hurwitz := by
    have hhur4 : ∀ a b c d : ℤ,
        ofCoord hurB ![a, b, c, d] = ⟨a + d / 2, b + d / 2, c + d / 2, d / 2⟩ := by
      intro a b c d; rw [ofCoord_hurB]; ext <;> simp
    refine ⟨![(-n - z) / 2, (x - z) / 2, (y - z) / 2, z], ?_⟩
    rw [hhur4]
    have h1 := hlem2 (-n) z (by omega)
    have h2 := hlem2 x z (by omega)
    have h3 := hlem2 y z (by omega)
    have h1q : (((-n - z) / 2 : ℤ) : ℚ) * 2 + z = -n := by exact_mod_cast h1
    have h2q : (((x - z) / 2 : ℤ) : ℚ) * 2 + z = x := by exact_mod_cast h2
    have h3q : (((y - z) / 2 : ℤ) : ℚ) * 2 + z = y := by exact_mod_cast h3
    simp only [q]; ext <;> simp <;> linarith
  have hconj_R1 : star gConj * q * gConj ∈ R1 := by
    have hr14 : ∀ a b c d : ℤ,
        ofCoord basisR1 ![a, b, c, d] =
          ⟨a - b / 2, b / 2 + 4 * c, b / 2 + 4 * d, b / 2⟩ := by
      intro a b c d; rw [ofCoord_R1]; ext <;> simp
    refine ⟨![(5 * z - 5 * n) / 2, 5 * z,
      (-3 * x + 4 * y - 5 * z) / 8, (-4 * x - 3 * y - 5 * z) / 8], ?_⟩
    rw [hr14]
    have hc0 : 2 * ((5 * z - 5 * n) / 2) - 5 * z = -5 * n := by
      have := hlem2 (5 * z) (5 * n) (by omega); linarith
    have hc1 := hlem8 (-3 * x + 4 * y) (5 * z) (by omega)
    have hc2 := hlem8 (-4 * x - 3 * y) (5 * z) (by omega)
    have hc0q : 2 * (((5 * z - 5 * n) / 2 : ℤ) : ℚ) - 5 * z = -5 * n := by exact_mod_cast hc0
    have hc1q : 5 * (z : ℚ) + 8 * (((-3 * x + 4 * y - 5 * z) / 8 : ℤ) : ℚ) = -3 * x + 4 * y := by
      exact_mod_cast hc1
    have hc2q : 5 * (z : ℚ) + 8 * (((-4 * x - 3 * y - 5 * z) / 8 : ℤ) : ℚ) = -4 * x - 3 * y := by
      exact_mod_cast hc2
    have hconj_q : star gConj * q * gConj =
        ⟨-5 * (n : ℚ) / 2, (-3 * x + 4 * y) / 2, (-4 * x - 3 * y) / 2, 5 * z / 2⟩ := by
      simp only [q]; ext <;> simp [gConj] <;> ring
    rw [hconj_q]
    ext
    · dsimp only; push_cast; linarith
    · dsimp only; push_cast; linarith
    · dsimp only; push_cast; linarith
    · dsimp only; push_cast; linarith
  exact mem_R2_iff_conj_mem_R1.mpr ⟨hq_hur, hconj_R1⟩

private lemma sqD_half (n x y z : ℤ) :
    sqD (-n) ((1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - (n : ℚ) • (1 : B2))) =
      ⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ := by
  simp only [sqD]; ext <;> simp

private lemma emb_half (n x y z : ℤ) (hsum : x ^ 2 + y ^ 2 + z ^ 2 = n) :
    let q : B2 := (1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - (n : ℚ) • (1 : B2))
    q * q - ((-n : ℤ) : ℚ) • q + ((((-n : ℤ) ^ 2 - (-n : ℤ)) / 4 : ℚ) : B2) = 0 := by
  intro q
  have hsumq : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 = (n : ℚ) := by exact_mod_cast hsum
  ext
  · simp [q]; linear_combination -hsumq / 4
  · simp [q]; ring
  · simp [q]; ring
  · simp [q]; ring

private lemma he2_half_ncard {n : ℕ} (hn8 : n % 8 = 3) :
    let E2 : Set (ℤ × ℤ × ℤ) :=
      {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ) ∧
        v.1 % 4 = 1 ∧ v.1 % 8 = v.2.1 % 8 ∧ v.2.1 % 4 = v.2.2 % 4 ∧ v.2.1 % 8 ≠ v.2.2 % 8}
    (setMod8Shift n).ncard = 2 * E2.ncard := by
  intro E2
  let pm : Set ℤ := {1, -1}
  have hpm_card : pm.ncard = 2 := by
    rw [show pm = ↑({1, -1} : Finset ℤ) by simp [pm], Set.ncard_coe_finset]; decide
  rw [← hpm_card, ← Set.ncard_prod]
  refine Set.ncard_congr
    (fun v _ ↦ (if v.1 % 4 = 1 then (1 : ℤ) else -1,
                 ((if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.1,
                  (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.1,
                  (if v.1 % 4 = 1 then (1 : ℤ) else -1) * v.2.2))) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨hsum, hxy, hyz⟩
    obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsum (by omega)
    dsimp only at hxy hyz
    refine ⟨by split_ifs <;> simp [pm], ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only; split_ifs <;> linear_combination hsum
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
  · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hs, hv1, hv2, hv3⟩ := h
    rw [hs] at hv1 hv2 hv3
    rcases (by split_ifs <;> simp : (if x₁ % 4 = 1 then (1 : ℤ) else -1) = 1 ∨
      (if x₁ % 4 = 1 then (1 : ℤ) else -1) = -1) with h' | h'
    · rw [hs] at h'; rw [h', one_mul, one_mul] at hv1 hv2 hv3
      simp only [Prod.mk.injEq]; exact ⟨hv1, hv2, hv3⟩
    · rw [hs] at h'; rw [h'] at hv1 hv2 hv3
      simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨s, ⟨x, y, z⟩⟩ ⟨hs, hE2⟩
    dsimp only [pm, Set.mem_insert_iff, Set.mem_singleton_iff, E2, Set.mem_ofPred_eq] at hs hE2
    obtain ⟨hsum, hx4, hxy, hyz4, hyz8⟩ := hE2
    refine ⟨(s * x, s * y, s * z), ?_, ?_⟩
    · simp only [setMod8Shift, Set.mem_ofPred_eq]
      rcases hs with rfl | rfl
      · exact ⟨by linear_combination hsum, by omega, by omega⟩
      · exact ⟨by linear_combination hsum, by omega, by omega⟩
    · rcases hs with rfl | rfl
      · simp only [one_mul, Prod.mk.injEq]
        refine ⟨by split_ifs; omega, by split_ifs; omega, by split_ifs; omega,
          by split_ifs; omega⟩
      · simp only [neg_mul, Prod.mk.injEq]
        refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
          by split_ifs <;> omega⟩

private lemma embPos1_ncard {n : ℕ} (hn8 : n % 8 = 3) :
    (EmbPos n 1).Finite ∧ 2 * (EmbPos n 1).ncard = e2 n := by
  let E2 : Set (ℤ × ℤ × ℤ) :=
    {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ) ∧
      v.1 % 4 = 1 ∧ v.1 % 8 = v.2.1 % 8 ∧ v.2.1 % 4 = v.2.2 % 4 ∧ v.2.1 % 8 ≠ v.2.2 % 8}
  have hfin_sphere : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ)}.Finite := by
    refine ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod
      ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod
       (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset ?_
    rintro ⟨x, y, z⟩ h
    change x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) at h
    have hbound : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ t ∧ t ≤ (n : ℤ) := by
      intro t ht
      have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      rcases le_total t 0 with ht0 | ht0
      · exact ⟨by nlinarith, by linarith⟩
      · exact ⟨by linarith, by nlinarith⟩
    exact ⟨hbound x (by nlinarith [sq_nonneg y, sq_nonneg z]),
           hbound y (by nlinarith [sq_nonneg x, sq_nonneg z]),
           hbound z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
  have hfin_E2 : E2.Finite := hfin_sphere.subset fun _ h ↦ h.1
  have hD_int : -(n : ℤ) < 0 := by omega
  let f : B2 → ℤ × ℤ × ℤ := fun q ↦
    ((sqD (-(n : ℤ)) q).imI.num, (sqD (-(n : ℤ)) q).imJ.num, (sqD (-(n : ℤ)) q).imK.num)
  have him_E2 : ∀ {q : B2}, q ∈ EmbPos n 1 →
      ∃ x y z : ℤ, sqD (-(n : ℤ)) q = ⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ ∧ (x, y, z) ∈ E2 := by
    intro q hq
    obtain ⟨a, u₁, u₂, u₃, s, ha, hsq_conj, hn, _⟩ := sqD_coords_R2_conj hn8 hq
    have hq_hur : q ∈ hurwitz := ord_le_hurwitz 1 hq.1.1
    have hsq_hur : sqD (-(n : ℤ)) q ∈ hurwitz := by
      simp only [sqD]
      refine hurwitz.sub_mem (hurwitz.smul_mem hq_hur 2) ?_
      convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
    obtain ⟨c, hc⟩ := hsq_hur
    have hre0 : (sqD (-(n : ℤ)) q).re = 0 := sqD_re hD_int hq.1
    have hc3_even : (2 : ℤ) ∣ c 3 := by
      have hre_c : (2 * c 0 + c 3 : ℤ) = 0 := by
        have hq' : ((2 * c 0 + c 3 : ℤ) : ℚ) = 0 := by
          rw [← twice_re c, hc, hre0, mul_zero]
        exact_mod_cast hq'
      exact ⟨-c 0, by omega⟩
    obtain ⟨m, hm⟩ := hc3_even
    obtain ⟨x, y, z, hsq_xyz⟩ : ∃ x y z : ℤ,
        sqD (-(n : ℤ)) q = ⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ := by
      refine ⟨c 1 + m, c 2 + m, m, ?_⟩
      rw [← hc, ofCoord_hurB]
      have hc0 : c 0 = -m := by
        have hq' : ((2 * c 0 + c 3 : ℤ) : ℚ) = 0 := by
          rw [← twice_re c, hc, hre0, mul_zero]
        have : 2 * c 0 + c 3 = 0 := by exact_mod_cast hq'
        omega
      ext <;> simp [hc0, hm]
    have hsum : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
      have hnrd := nrd_sqD hD_int hq.1
      rw [hsq_xyz, nrd] at hnrd; dsimp only at hnrd
      have hq' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ℚ) = (n : ℚ) := by
        push_cast at hnrd ⊢; linarith
      exact_mod_cast hq'
    have hconj_eq : star gConj * sqD (-(n : ℤ)) q * gConj =
        ⟨0, ((-3 * x + 4 * y : ℤ) : ℚ), ((-4 * x - 3 * y : ℤ) : ℚ), ((5 * z : ℤ) : ℚ)⟩ := by
      rw [hsq_xyz]; ext <;> simp [gConj] <;> ring
    have hcoords : (-3 * x + 4 * y = a + 8 * u₁) ∧ (-4 * x - 3 * y = a + 8 * u₂) ∧
        (5 * z = a + 8 * u₃) := by
      rw [hconj_eq] at hsq_conj
      have h1 := congrArg QuaternionAlgebra.imI hsq_conj
      have h2 := congrArg QuaternionAlgebra.imJ hsq_conj
      have h3 := congrArg QuaternionAlgebra.imK hsq_conj
      dsimp only at h1 h2 h3
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
    obtain ⟨zx, hzx1, hzx4⟩ := hq.2
    have hx_eq : x = zx := by
      have : (x : ℚ) = (zx : ℚ) := by rw [← hzx1, hsq_xyz]
      exact_mod_cast this
    obtain ⟨hx_odd, hy_odd, hz_odd⟩ := odd_of_sum_sq hsum (by omega)
    have hxy_rel : x + 7 * y = 8 * (u₁ - u₂) := by linarith [hcoords.1, hcoords.2.1]
    have hxy8 : x % 8 = y % 8 := by omega
    have hxz_rel : -3 * x + 4 * y - 5 * z = 8 * (u₁ - u₃) := by linarith [hcoords.1, hcoords.2.2]
    have hx4 : x % 4 = 1 := by rw [hx_eq]; exact hzx4
    have hyz_shift : y % 4 = z % 4 ∧ y % 8 ≠ z % 8 := by
      have hlem : ∀ x y z u₁ u₃ : ℤ, x % 4 = 1 → x % 8 = y % 8 → y % 2 = 1 →
          -3 * x + 4 * y - 5 * z = 8 * (u₁ - u₃) → y % 4 = z % 4 ∧ y % 8 ≠ z % 8 := by
        intro x' y' z' u₁' u₃' hx4' hxy' hy' hrel'
        omega
      exact hlem x y z u₁ u₃ hx4 hxy8 hy_odd hxz_rel
    exact ⟨x, y, z, hsq_xyz, hsum, hx4, hxy8, hyz_shift.1, hyz_shift.2⟩
  have hf_inj : Set.InjOn f (EmbPos n 1) := by
    intro q₁ hq₁ q₂ hq₂ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨x₁, y₁, z₁, hsq₁, _⟩ := him_E2 hq₁
    obtain ⟨x₂, y₂, z₂, hsq₂, _⟩ := him_E2 hq₂
    simp only [hsq₁, hsq₂] at h
    have h1' : x₁ = x₂ := by simpa [Rat.num_intCast] using h.1
    have h2' : y₁ = y₂ := by simpa [Rat.num_intCast] using h.2.1
    have h3' : z₁ = z₂ := by simpa [Rat.num_intCast] using h.2.2
    have h1 : (sqD (-(n : ℤ)) q₁).imI = (sqD (-(n : ℤ)) q₂).imI := by
      rw [hsq₁, hsq₂]; dsimp only; exact_mod_cast h1'
    have h2 : (sqD (-(n : ℤ)) q₁).imJ = (sqD (-(n : ℤ)) q₂).imJ := by
      rw [hsq₁, hsq₂]; dsimp only; exact_mod_cast h2'
    have h3 : (sqD (-(n : ℤ)) q₁).imK = (sqD (-(n : ℤ)) q₂).imK := by
      rw [hsq₁, hsq₂]; dsimp only; exact_mod_cast h3'
    have hsq_eq : sqD (-(n : ℤ)) q₁ = sqD (-(n : ℤ)) q₂ := by
      ext
      · rw [sqD_re hD_int hq₁.1, sqD_re hD_int hq₂.1]
      · exact h1
      · exact h2
      · exact h3
    simp only [sqD] at hsq_eq
    ext
    · have := congrArg QuaternionAlgebra.re hsq_eq; simp at this; linarith
    · have := congrArg QuaternionAlgebra.imI hsq_eq; simp at this; linarith
    · have := congrArg QuaternionAlgebra.imJ hsq_eq; simp at this; linarith
    · have := congrArg QuaternionAlgebra.imK hsq_eq; simp at this; linarith
  have hbij : (EmbPos n 1).ncard = E2.ncard := by
    refine Set.ncard_congr (fun q _ ↦ f q) ?_ (fun _ _ ha hb h ↦ hf_inj ha hb h) ?_
    · intro q hq
      obtain ⟨x, y, z, hsq, hE2⟩ := him_E2 hq
      simpa [f, hsq] using hE2
    · rintro ⟨x, y, z⟩ ⟨hsum, hx4, hxy, hyz4, hyz8⟩
      dsimp only at hsum hx4 hxy hyz4 hyz8
      obtain ⟨hx_odd, hy_odd, hz_odd⟩ := odd_of_sum_sq hsum (by omega)
      have hn_odd : (n : ℤ) % 2 = 1 := by omega
      let q : B2 := (1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - ((n : ℤ) : ℚ) • (1 : B2))
      have hq_R2 : q ∈ R2 := mem_R2_of_E2 hn_odd hx_odd hy_odd hz_odd hx4 hxy hyz4 hyz8
      have hsq : sqD (-(n : ℤ)) q = ⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ := sqD_half (n : ℤ) x y z
      have hq_emb : q ∈ Emb (-(n : ℤ)) 1 := ⟨hq_R2, emb_half (n : ℤ) x y z hsum⟩
      refine ⟨q, ⟨hq_emb, ⟨x, by rw [hsq], hx4⟩⟩, ?_⟩
      simp only [f, hsq]; rfl
  have hfin_emb : (EmbPos n 1).Finite := by
    refine Set.Finite.of_finite_image (hfin_E2.subset ?_) hf_inj
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, y, z, hsq, hE2⟩ := him_E2 hq
    simpa [f, hsq] using hE2
  refine ⟨hfin_emb, ?_⟩
  rw [hbij, ← he2_half_ncard hn8, e2_eq_ncard_mod8 hn8]

private lemma repNum_eq_ncard_of_basis (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm)
    (bas : Fin 4 → B2) (S : Set B2)
    (hrange : Set.range (ofCoord bas) = S) (hinj : Function.Injective (ofCoord bas))
    (hnorm : ∀ x : Fin 4 → ℤ,
      (2 * nrd (ofCoord bas x) : ℚ) = ((dotProduct (Matrix.vecMul x G) x : ℤ) : ℚ))
    (m : ℕ) :
    (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).representationNumber
      (2 * m) = {b ∈ S | nrd b = m}.ncard := by
  let L := TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG
  rw [TauCeti.IntegralLattice.representationNumber_def]
  let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv G hG
  refine Set.ncard_congr (fun v _ ↦ ofCoord bas (e.symm v)) ?_ ?_ ?_
  · intro v hv
    let x := e.symm v
    have hx_eq : (v : Fin 4 → ℚ) = fun j ↦ (x j : ℚ) := by
      have hve := congrArg (fun z : L ↦ (z : Fin 4 → ℚ)) (e.apply_symm_apply v)
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply] at hve
      exact hve.symm
    have hnv : L.norm (v : Fin 4 → ℚ) = 2 * (m : ℚ) :=
      (TauCeti.IntegralLattice.mem_vectorsOfNorm ..).mp hv
    rw [show L.norm (v : Fin 4 → ℚ) = (2 * nrd (ofCoord bas x) : ℚ) by
      change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).norm
        (v : Fin 4 → ℚ) = _
      rw [hx_eq, TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hnorm x]] at hnv
    refine ⟨?_, by linarith⟩
    rw [← hrange]
    exact ⟨x, rfl⟩
  · intro v₁ v₂ _ _ h
    have hx := hinj h
    have hx' := congrArg e hx
    simp only [e.apply_symm_apply] at hx'
    exact hx'
  · rintro b ⟨hbS, hnb⟩
    rw [← hrange] at hbS
    obtain ⟨x, rfl⟩ := hbS
    refine ⟨e x, (TauCeti.IntegralLattice.mem_vectorsOfNorm ..).mpr ?_, by simp [e]⟩
    rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
      TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hnorm x, hnb]

private lemma gramR1_repNum_eq (m : ℕ) :
    gramR1.lattice.representationNumber (2 * m) = {b ∈ bimod 0 0 | nrd b = m}.ncard := by
  refine repNum_eq_ncard_of_basis gramR1.G gramR1.symm basisR1Red (bimod 0 0) ?_ ?_ ?_ m
  · exact range_ofCoord_basisR1Red
  · intro x y h
    have h1 := congrArg QuaternionAlgebra.re h
    have h2 := congrArg QuaternionAlgebra.imI h
    have h3 := congrArg QuaternionAlgebra.imJ h
    have h4 := congrArg QuaternionAlgebra.imK h
    simp [ofCoord, Fin.sum_univ_four, basisR1Red] at h1 h2 h3 h4
    ext i; fin_cases i <;> [exact_mod_cast (by linarith : (x 0 : ℚ) = y 0);
                            exact_mod_cast (by linarith : (x 1 : ℚ) = y 1);
                            exact_mod_cast (by linarith : (x 2 : ℚ) = y 2);
                            exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)]
  · intro x
    rw [two_mul_nrd_R1Red x]
    simp [TauTrack.LevelThirtySeven.qf, gramR1, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    ring

private lemma gramR2_repNum_eq (m : ℕ) :
    gramR2.lattice.representationNumber (2 * m) = {b ∈ bimod 1 1 | nrd b = m}.ncard := by
  refine repNum_eq_ncard_of_basis gramR2.G gramR2.symm basisR2Red (bimod 1 1) ?_ ?_ ?_ m
  · exact range_ofCoord_basisR2Red
  · intro x y h
    have h1 := congrArg QuaternionAlgebra.re h
    have h2 := congrArg QuaternionAlgebra.imI h
    have h3 := congrArg QuaternionAlgebra.imJ h
    have h4 := congrArg QuaternionAlgebra.imK h
    simp [ofCoord, Fin.sum_univ_four, basisR2Red] at h1 h2 h3 h4
    ext i; fin_cases i <;> [exact_mod_cast (by linarith : (x 0 : ℚ) = y 0);
                            exact_mod_cast (by linarith : (x 1 : ℚ) = y 1);
                            exact_mod_cast (by linarith : (x 2 : ℚ) = y 2);
                            exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)]
  · intro x
    rw [two_mul_nrd_R2Red x]
    simp [TauTrack.LevelThirtySeven.qf, gramR2, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    ring

private lemma gramI12_repNum_eq (m : ℕ) :
    gramI12.lattice.representationNumber (2 * m) = {b ∈ bimod 1 0 | nrd b = m}.ncard := by
  refine repNum_eq_ncard_of_basis gramI12.G gramI12.symm basisI12 (bimod 1 0) rfl ?_ ?_ m
  · intro x y h
    have h1 := congrArg QuaternionAlgebra.re h
    have h2 := congrArg QuaternionAlgebra.imI h
    have h3 := congrArg QuaternionAlgebra.imJ h
    have h4 := congrArg QuaternionAlgebra.imK h
    simp [ofCoord, Fin.sum_univ_four, basisI12] at h1 h2 h3 h4
    ext i; fin_cases i <;> [exact_mod_cast (by linarith : (x 0 : ℚ) = y 0);
                            exact_mod_cast (by linarith : (x 1 : ℚ) = y 1);
                            exact_mod_cast (by linarith : (x 2 : ℚ) = y 2);
                            exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)]
  · intro x
    rw [two_mul_nrd_I12 x]
    simp [TauTrack.LevelThirtySeven.qf, gramI12, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    ring

private lemma bimod01_ncard_eq_10 (m : ℕ) :
    {b ∈ bimod 0 1 | nrd b = m}.ncard = {b ∈ bimod 1 0 | nrd b = m}.ncard := by
  refine Set.ncard_congr (fun b _ ↦ star b) ?_ ?_ ?_
  · rintro b ⟨⟨b', hb', rfl⟩, hnb⟩
    refine ⟨by simpa [bimod] using hb', ?_⟩
    simpa [nrd_star_B2] using hnb
  · intro b₁ b₂ _ _ h
    simpa using congrArg star h
  · rintro b ⟨hb, hnb⟩
    refine ⟨star b, ⟨⟨b, hb, rfl⟩, ?_⟩, star_star b⟩
    rwa [nrd_star_B2]

private lemma bimod_shell_finite (i j : Fin 2) (m : ℕ) :
    {b ∈ bimod i j | nrd b = m}.Finite := by
  let I : Set ℤ := Set.Icc (-(4 * (m : ℤ) + 1)) (4 * (m : ℤ) + 1)
  have hB : {c : Fin 4 → ℤ | ∀ k, c k ∈ I}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _
  have hhur : {b ∈ (hurwitz : Set B2) | nrd b = (m : ℚ)}.Finite := by
    refine (hB.image (ofCoord hurB)).subset ?_
    rintro b ⟨⟨c, rfl⟩, hnb⟩
    refine ⟨c, ?_, rfl⟩
    have h4 : (2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 =
        4 * (m : ℤ) := by
      have hq : (((2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 +
          (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 : ℤ) : ℚ) = 4 * (m : ℚ) := by
        rw [← hnb, ofCoord_hurB, nrd]; push_cast; ring
      exact_mod_cast hq
    have hc3 : c 3 ^ 2 ≤ 4 * (m : ℤ) := by
      nlinarith [sq_nonneg (2 * c 0 + c 3), sq_nonneg (2 * c 1 + c 3), sq_nonneg (2 * c 2 + c 3)]
    have hc0 : (2 * c 0 + c 3) ^ 2 ≤ 4 * (m : ℤ) := by
      nlinarith [sq_nonneg (c 3), sq_nonneg (2 * c 1 + c 3), sq_nonneg (2 * c 2 + c 3)]
    have hc1 : (2 * c 1 + c 3) ^ 2 ≤ 4 * (m : ℤ) := by
      nlinarith [sq_nonneg (c 3), sq_nonneg (2 * c 0 + c 3), sq_nonneg (2 * c 2 + c 3)]
    have hc2 : (2 * c 2 + c 3) ^ 2 ≤ 4 * (m : ℤ) := by
      nlinarith [sq_nonneg (c 3), sq_nonneg (2 * c 0 + c 3), sq_nonneg (2 * c 1 + c 3)]
    have hb_abs : ∀ z : ℤ, z ^ 2 ≤ 4 * (m : ℤ) →
        -(4 * (m : ℤ) + 1) ≤ z ∧ z ≤ 4 * (m : ℤ) + 1 := by
      intro z hz
      rcases le_total z 0 with hz0 | hz0
      · exact ⟨by nlinarith, by linarith⟩
      · exact ⟨by linarith, by nlinarith⟩
    have b3 := hb_abs (c 3) hc3
    have b0 := hb_abs (2 * c 0 + c 3) hc0
    have b1 := hb_abs (2 * c 1 + c 3) hc1
    have b2 := hb_abs (2 * c 2 + c 3) hc2
    intro k
    fin_cases k <;> dsimp <;> simp only [I, Set.mem_Icc] <;> constructor <;> omega
  exact hhur.subset fun b hb ↦ ⟨bimod_le_hurwitz i j hb.1, hb.2⟩

private def wOrd (i : Fin 2) : ℕ := if i = 0 then 3 else 1

private lemma coeff32_grossTheta32_eq_sum_bimod {n : ℕ} (hn8 : n % 8 = 3) (m : ℕ) :
    let u : ℕ := if n = 3 then 3 else 1
    coeff32 m (((u : ℂ) ^ 2)⁻¹ •
      grossTheta32 ((e1 n : ℚ) * u / 6) ((e2 n : ℚ) * u / 2)) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (1 / (2 * (wOrd i : ℂ) * (wOrd j : ℂ))) *
          (((EmbPos n i) ×ˢ (EmbPos n j) ×ˢ {b ∈ bimod i j | nrd b = (m : ℚ)}).ncard : ℂ) := by
  intro u
  rw [map_smul, grossTheta32, map_add, map_add, map_smul, map_smul, map_smul,
    coeff32_thetaForm, coeff32_thetaForm, coeff32_thetaForm,
    gramR1_repNum_eq m, gramR2_repNum_eq m, gramI12_repNum_eq m]
  obtain ⟨hfin0, he1⟩ := embPos0_ncard hn8
  obtain ⟨hfin1, he2⟩ := embPos1_ncard hn8
  have he1_c : (e1 n : ℂ) = 2 * ((EmbPos n 0).ncard : ℂ) := by exact_mod_cast he1.symm
  have he2_c : (e2 n : ℂ) = 2 * ((EmbPos n 1).ncard : ℂ) := by exact_mod_cast he2.symm
  simp only [Fin.sum_univ_two, wOrd]
  rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_prod, Set.ncard_prod, Set.ncard_prod, Set.ncard_prod]
  rw [bimod01_ncard_eq_10 m]
  push_cast
  rw [he1_c, he2_c]
  have hu0 : (u : ℂ) ≠ 0 := by simp [u]; split_ifs <;> norm_num
  simp only [smul_eq_mul, inv_eq_one_div]
  field_simp [hu0]
  ring

/-! ## Section 4: `Cl(K)`-action on oriented optimal embeddings -/

section ClKAction

private lemma four_zsmul_mem_R1 {q : B2} (hq : q ∈ hurwitz) : (4 : ℤ) • q ∈ R1 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![4 * c 0 + 4 * c 3, 4 * c 3, c 1, c 2], ?_⟩
  rw [ofCoord_R1, ← Int.cast_smul_eq_zsmul ℚ, ofCoord_hurB]
  ext <;> simp <;> ring

private lemma star_mem_hurwitz {q : B2} (hq : q ∈ hurwitz) : star q ∈ hurwitz := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 + c 3, -c 1, -c 2, -c 3], ?_⟩
  rw [ofCoord_hurB, ofCoord_hurB]; ext <;> simp <;> ring

private lemma gConj_mem_hurwitz : gConj ∈ hurwitz := by
  have h : gConj = ⟨(1 : ℤ), (0 : ℤ), (0 : ℤ), (2 : ℤ)⟩ := by ext <;> simp [gConj]
  rw [h]; exact mem_hurwitz_of_int 1 0 0 2

private lemma four_zsmul_mem_bimod (i j : Fin 2) {q : B2} (hq : q ∈ hurwitz) :
    (4 : ℤ) • q ∈ bimod i j := by
  have hg : gConj ∈ hurwitz := gConj_mem_hurwitz
  have hsg : star gConj ∈ hurwitz := star_mem_hurwitz hg
  fin_cases i <;> fin_cases j <;> dsimp [bimod]
  · exact four_zsmul_mem_R1 hq
  · refine ⟨(4 : ℤ) • star q, ?_, by rw [← Int.cast_smul_eq_zsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ, Quaternion.star_smul, star_star]⟩
    simp only [SetLike.mem_coe]
    rw [mem_I12_iff_star_mul_mem_R1]
    refine ⟨hurwitz.smul_mem (star_mem_hurwitz hq) 4, ?_⟩
    rw [mul_smul_comm]
    exact four_zsmul_mem_R1 (hurwitz.mul_mem hsg (star_mem_hurwitz hq))
  · simp only [SetLike.mem_coe]
    rw [mem_I12_iff_star_mul_mem_R1]
    refine ⟨hurwitz.smul_mem hq 4, ?_⟩
    rw [mul_smul_comm]
    exact four_zsmul_mem_R1 (hurwitz.mul_mem hsg hq)
  · simp only [SetLike.mem_coe]
    rw [mem_R2_iff_conj_mem_R1]
    refine ⟨hurwitz.smul_mem hq 4, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc]
    exact four_zsmul_mem_R1 (hurwitz.mul_mem (hurwitz.mul_mem hsg hq) hg)

private lemma mem_bimod_of_odd_zsmul {i j : Fin 2} {m : ℤ} (hm : Odd m) {q : B2}
    (hq : q ∈ hurwitz) (hmq : m • q ∈ bimod i j) : q ∈ bimod i j := by
  have h4 : (4 : ℤ) • q ∈ bimod i j := four_zsmul_mem_bimod i j hq
  obtain ⟨k, rfl⟩ := hm
  have hbez : (1 - 2 * k : ℤ) • ((2 * k + 1 : ℤ) • q) + (k ^ 2 : ℤ) • ((4 : ℤ) • q) = q := by
    rw [smul_smul, smul_smul, ← add_smul]
    have h1 : (1 - 2 * k) * (2 * k + 1) + k ^ 2 * 4 = 1 := by ring
    rw [h1, one_zsmul]
  rw [← hbez]
  exact bimod_add_mem (bimod_zsmul_mem _ hmq) (bimod_zsmul_mem _ h4)

private lemma mem_ord_of_odd_zsmul {i : Fin 2} {m : ℤ} (hm : Odd m) {q : B2}
    (hq : q ∈ hurwitz) (hmq : m • q ∈ ord i) : q ∈ ord i := by
  fin_cases i
  · exact mem_bimod_of_odd_zsmul (i := 0) (j := 0) hm hq hmq
  · exact mem_bimod_of_odd_zsmul (i := 1) (j := 1) hm hq hmq

private lemma bimod_mul_bimod_mem {i j k : Fin 2} {a b : B2}
    (ha : a ∈ bimod i j) (hb : b ∈ bimod j k) : a * b ∈ bimod i k := by
  have hg : gConj ∈ hurwitz := gConj_mem_hurwitz
  have hsg : star gConj ∈ hurwitz := star_mem_hurwitz hg
  have h5' : gConj * star gConj = (5 : B2) := by
    ext <;> simp [gConj, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]; norm_num
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [bimod]
  · exact R1.mul_mem ha hb
  · exact ord_mul_bimod_mem (i := 0) (j := 1) ha hb
  · rcases ha with ⟨y, hy, rfl⟩
    have hhur : star y * b ∈ hurwitz :=
      hurwitz.mul_mem (bimod_le_hurwitz 0 1 ⟨y, hy, rfl⟩) (bimod_le_hurwitz 1 0 hb)
    have h5mem : (5 : ℤ) • (star y * b) ∈ R1 := by
      change y ∈ I12 at hy
      change b ∈ I12 at hb
      rw [mem_I12_iff_star_mul_mem_R1] at hy hb
      have hsy_g : star y * gConj ∈ R1 := by
        simpa [star_mul, star_star] using star_mem_R1_pub hy.2
      have h5eq : (5 : ℤ) • (star y * b) = (star y * gConj) * (star gConj * b) := by
        calc (5 : ℤ) • (star y * b) = star y * (5 : B2) * b := by
              rw [← Int.cast_smul_eq_zsmul ℚ]
              ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
                QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> ring
          _ = star y * (gConj * star gConj) * b := by rw [← h5']
          _ = (star y * gConj) * (star gConj * b) := by simp only [mul_assoc]
      rw [h5eq]
      exact R1.mul_mem hsy_g hb.2
    exact mem_bimod_of_odd_zsmul (i := 0) (j := 0) (m := 5) ⟨2, rfl⟩ hhur h5mem
  · exact bimod_mul_ord_mem (i := 0) (j := 1) ha hb
  · exact bimod_mul_ord_mem (i := 1) (j := 0) ha hb
  · simp only [SetLike.mem_coe]
    rw [mem_R2_iff_conj_mem_R1]
    refine ⟨hurwitz.mul_mem (bimod_le_hurwitz 1 0 ha) (bimod_le_hurwitz 0 1 hb), ?_⟩
    rcases hb with ⟨y, hy, rfl⟩
    change a ∈ I12 at ha
    change y ∈ I12 at hy
    rw [mem_I12_iff_star_mul_mem_R1] at ha hy
    have hsy_g : star y * gConj ∈ R1 := by
      simpa [star_mul, star_star] using star_mem_R1_pub hy.2
    have hassoc : star gConj * (a * star y) * gConj = (star gConj * a) * (star y * gConj) := by
      simp only [mul_assoc]
    rw [hassoc]
    exact R1.mul_mem ha.2 hsy_g
  · exact ord_mul_bimod_mem (i := 1) (j := 0) ha hb
  · exact R2.mul_mem ha hb

private lemma hurwitz_nrd_nonneg (x : B2) : 0 ≤ nrd x := by
  simp only [nrd]
  nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

private lemma hurwitz_nrd_pos_iff (x : B2) : 0 < nrd x ↔ x ≠ 0 := by
  constructor
  · intro hx h0; subst h0; simp [nrd] at hx
  · intro hx
    rcases lt_or_eq_of_le (hurwitz_nrd_nonneg x) with h | h
    · exact h
    · exfalso; apply hx
      have h0 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0 := by
        simpa [nrd] using h.symm
      have hre : x.re = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
      have hi : x.imI = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg x.imK]
      have hj : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imK]
      have hk : x.imK = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ]
      ext <;> simp [hre, hi, hj, hk]

private lemma hurwitz_nrd_nat {x : B2} (hx : x ∈ hurwitz) : ∃ m : ℕ, nrd x = m := by
  obtain ⟨c, rfl⟩ := hx
  have h4 : (4 : ℚ) * nrd (ofCoord hurB c) =
      (((2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 : ℤ) : ℚ) := by
    rw [ofCoord_hurB, nrd]; push_cast; ring
  have h4div : (4 : ℤ) ∣
      (2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 :=
    ⟨c 0 ^ 2 + c 0 * c 3 + c 1 ^ 2 + c 1 * c 3 + c 2 ^ 2 + c 2 * c 3 + c 3 ^ 2, by ring⟩
  obtain ⟨k, hk⟩ := h4div
  have hk0 : 0 ≤ k := by
    have : 0 ≤ (2 * c 0 + c 3) ^ 2 + (2 * c 1 + c 3) ^ 2 + (2 * c 2 + c 3) ^ 2 + c 3 ^ 2 := by
      nlinarith [sq_nonneg (2 * c 0 + c 3), sq_nonneg (2 * c 1 + c 3),
        sq_nonneg (2 * c 2 + c 3), sq_nonneg (c 3)]
    linarith
  refine ⟨k.toNat, ?_⟩
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have : nrd (ofCoord hurB c) = ((k : ℤ) : ℚ) := by
    rw [hk] at h4; push_cast at h4; linarith
  rw [this, ← hk']; norm_cast

private lemma hurwitz_left_euclidean {a b : B2} (ha : a ∈ hurwitz) (hb : b ∈ hurwitz)
    (hb0 : b ≠ 0) :
    ∃ q r : B2, q ∈ hurwitz ∧ r ∈ hurwitz ∧ a = b * q + r ∧ nrd r < nrd b := by
  have hnb : 0 < nrd b := (hurwitz_nrd_pos_iff b).mpr hb0
  let x : B2 := (nrd b)⁻¹ • (star b * a)
  have hbx : b * x = a := by
    have hmul : b * star b = ((nrd b : ℚ) : B2) := mul_star_eq_nrd b
    calc b * x = (nrd b)⁻¹ • ((b * star b) * a) := by
          simp only [x, Algebra.mul_smul_comm, mul_assoc]
      _ = (nrd b)⁻¹ • (((nrd b : ℚ) : B2) * a) := by rw [hmul]
      _ = a := by
          have hnb0 : nrd b ≠ 0 := hnb.ne'
          ext <;> simp [hnb0]
  have hround : ∀ t : ℚ, ∃ z : ℤ, |t - z| ≤ 1 / 2 := by
    intro t
    refine ⟨round t, ?_⟩
    simpa [abs_sub_comm] using abs_sub_round t
  obtain ⟨c₀, hc₀⟩ := hround x.re
  obtain ⟨c₁, hc₁⟩ := hround x.imI
  obtain ⟨c₂, hc₂⟩ := hround x.imJ
  obtain ⟨c₃, hc₃⟩ := hround x.imK
  let c : B2 := ⟨c₀, c₁, c₂, c₃⟩
  have hc_hur : c ∈ hurwitz := mem_hurwitz_of_int c₀ c₁ c₂ c₃
  have hdiff_le : nrd (x - c) ≤ 1 := by
    have h0 : (x.re - c₀) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₀).1 (abs_le.mp hc₀).2; norm_num at this ⊢; linarith
    have h1 : (x.imI - c₁) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₁).1 (abs_le.mp hc₁).2; norm_num at this ⊢; linarith
    have h2 : (x.imJ - c₂) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₂).1 (abs_le.mp hc₂).2; norm_num at this ⊢; linarith
    have h3 : (x.imK - c₃) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hc₃).1 (abs_le.mp hc₃).2; norm_num at this ⊢; linarith
    simp only [nrd, c]
    simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
    linarith
  rcases lt_or_eq_of_le hdiff_le with hlt | heq
  · refine ⟨c, a - b * c, hc_hur, hurwitz.sub_mem ha (hurwitz.mul_mem hb hc_hur), by abel, ?_⟩
    have hr_eq : a - b * c = b * (x - c) := by rw [mul_sub, hbx]
    rw [hr_eq, nrd_mul_B2']
    exact mul_lt_of_lt_one_right hnb hlt
  · have hhalf : ∀ t : ℚ, ∀ z : ℤ, |t - z| ≤ 1 / 2 → (t - z) ^ 2 ≤ 1 / 4 := by
      intro t z ht
      have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
      norm_num at this ⊢; linarith
    have h0' := hhalf x.re c₀ hc₀
    have h1' := hhalf x.imI c₁ hc₁
    have h2' := hhalf x.imJ c₂ hc₂
    have h3' := hhalf x.imK c₃ hc₃
    simp only [nrd, c, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub] at heq
    have he0 : (x.re - c₀) ^ 2 = 1 / 4 := by linarith
    have he1 : (x.imI - c₁) ^ 2 = 1 / 4 := by linarith
    have he2 : (x.imJ - c₂) ^ 2 = 1 / 4 := by linarith
    have he3 : (x.imK - c₃) ^ 2 = 1 / 4 := by linarith
    have hpm : ∀ t : ℚ, t ^ 2 = 1 / 4 → ∃ k : ℤ, t = (k : ℚ) + 1 / 2 := by
      intro t ht
      have hfac : (t - 1 / 2) * (t + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact ⟨0, by linarith⟩
      · exact ⟨-1, by push_cast; linarith⟩
    obtain ⟨k0, dk0⟩ := hpm (x.re - c₀) he0
    obtain ⟨k1, dk1⟩ := hpm (x.imI - c₁) he1
    obtain ⟨k2, dk2⟩ := hpm (x.imJ - c₂) he2
    obtain ⟨k3, dk3⟩ := hpm (x.imK - c₃) he3
    have hdiff_hur : x - c ∈ hurwitz := by
      refine ⟨![k0 - k3, k1 - k3, k2 - k3, 2 * k3 + 1], ?_⟩
      rw [ofCoord_hurB]
      ext <;> simp [c, dk0, dk1, dk2, dk3] <;> ring
    have hx_hur : x ∈ hurwitz := (add_sub_cancel c x) ▸ hurwitz.add_mem hc_hur hdiff_hur
    exact ⟨x, 0, hx_hur, hurwitz.zero_mem, by rw [hbx, add_zero], by simpa [nrd] using hnb⟩

private lemma hurwitz_right_ideal_two {a b : B2} (ha : a ∈ hurwitz) (hb : b ∈ hurwitz) :
    ∃ g : B2, g ∈ hurwitz ∧
      (∀ x, (∃ u v : B2, u ∈ hurwitz ∧ v ∈ hurwitz ∧ x = a * u + b * v) ↔
        ∃ w : B2, w ∈ hurwitz ∧ x = g * w) := by
  obtain ⟨na, hna⟩ := hurwitz_nrd_nat ha
  obtain ⟨nb, hnb⟩ := hurwitz_nrd_nat hb
  suffices h : ∀ (N : ℕ) (a b : B2), a ∈ hurwitz → b ∈ hurwitz →
      nrd a + nrd b = (N : ℚ) →
      ∃ g : B2, g ∈ hurwitz ∧
        (∀ x, (∃ u v : B2, u ∈ hurwitz ∧ v ∈ hurwitz ∧ x = a * u + b * v) ↔
          ∃ w : B2, w ∈ hurwitz ∧ x = g * w) from
    h (na + nb) a b ha hb (by rw [hna, hnb]; push_cast; ring)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b ha hb hN
    by_cases hb0 : b = 0
    · refine ⟨a, ha, fun x ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨u, v, hu, _, rfl⟩; exact ⟨u, hu, by simp [hb0]⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, 0, hw, hurwitz.zero_mem, by simp [hb0]⟩
    · by_cases ha0 : a = 0
      · refine ⟨b, hb, fun x ↦ ⟨?_, ?_⟩⟩
        · rintro ⟨u, v, _, hv, rfl⟩; exact ⟨v, hv, by simp [ha0]⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨0, w, hurwitz.zero_mem, hw, by simp [ha0]⟩
      · obtain ⟨na', hna'⟩ := hurwitz_nrd_nat ha
        obtain ⟨nb', hnb'⟩ := hurwitz_nrd_nat hb
        rcases le_or_gt (nrd b) (nrd a) with hle | hgt
        · obtain ⟨q, r, hq, hr, hab, hlt⟩ := hurwitz_left_euclidean ha hb hb0
          obtain ⟨nr, hnr⟩ := hurwitz_nrd_nat hr
          have hlt_n : nb' + nr < N := by
            have : (nb' + nr : ℚ) < (N : ℚ) := by linarith
            exact_mod_cast this
          obtain ⟨g, hg, hiff⟩ := ih (nb' + nr) hlt_n b r hb hr (by rw [hnb', hnr]; push_cast; ring)
          refine ⟨g, hg, fun x ↦ ?_⟩
          rw [← hiff x]
          constructor
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨q * u + v, u, hurwitz.add_mem (hurwitz.mul_mem hq hu) hv, hu, ?_⟩
            rw [hab]; noncomm_ring
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨v, u - q * v, hv, hurwitz.sub_mem hu (hurwitz.mul_mem hq hv), ?_⟩
            rw [hab]; noncomm_ring
        · obtain ⟨q, r, hq, hr, hba, hlt⟩ := hurwitz_left_euclidean hb ha ha0
          obtain ⟨nr, hnr⟩ := hurwitz_nrd_nat hr
          have hlt_n : na' + nr < N := by
            have : (na' + nr : ℚ) < (N : ℚ) := by linarith
            exact_mod_cast this
          obtain ⟨g, hg, hiff⟩ := ih (na' + nr) hlt_n a r ha hr (by rw [hna', hnr]; push_cast; ring)
          refine ⟨g, hg, fun x ↦ ?_⟩
          rw [← hiff x]
          constructor
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨u + q * v, v, hurwitz.add_mem hu (hurwitz.mul_mem hq hv), hv, ?_⟩
            rw [hba]; noncomm_ring
          · rintro ⟨u, v, hu, hv, rfl⟩
            refine ⟨u - q * v, v, hurwitz.sub_mem hu (hurwitz.mul_mem hq hv), hv, ?_⟩
            rw [hba]; noncomm_ring

private lemma hurwitz_right_ideal_finset (s : Finset B2) (hs : ∀ y ∈ s, y ∈ hurwitz) :
    ∃ g : B2, g ∈ hurwitz ∧
      (∀ x, (∃ c : B2 → B2, (∀ y ∈ s, c y ∈ hurwitz) ∧ x = ∑ y ∈ s, y * c y) ↔
        ∃ w : B2, w ∈ hurwitz ∧ x = g * w) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, hurwitz.zero_mem, fun x ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨c, _, rfl⟩; exact ⟨0, hurwitz.zero_mem, by simp⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert a s has ih =>
    have ha : a ∈ hurwitz := hs a (Finset.mem_insert_self a s)
    obtain ⟨g₀, hg₀, hiff₀⟩ := ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨g, hg, hiff⟩ := hurwitz_right_ideal_two ha hg₀
    refine ⟨g, hg, fun x ↦ ?_⟩
    rw [← hiff x]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [Finset.sum_insert has]
      have hsub : ∃ w, w ∈ hurwitz ∧ ∑ y ∈ s, y * c y = g₀ * w :=
        (hiff₀ _).mp ⟨c, fun y hy ↦ hc y (Finset.mem_insert_of_mem hy), rfl⟩
      obtain ⟨w, hw, hw_eq⟩ := hsub
      exact ⟨c a, w, hc a (Finset.mem_insert_self a s), hw, by rw [hw_eq]⟩
    · rintro ⟨u, v, hu, hv, rfl⟩
      obtain ⟨c, hc, hc_eq⟩ := (hiff₀ (g₀ * v)).mpr ⟨v, hv, rfl⟩
      refine ⟨fun y ↦ if y = a then u else c y, fun y hy ↦ ?_, ?_⟩
      · by_cases hya : y = a
        · subst hya; simpa using hu
        · simp only [hya, ↓reduceIte]
          exact hc y ((Finset.mem_insert.mp hy).resolve_left hya)
      · rw [Finset.sum_insert has]; dsimp only
        rw [ite_eq_left rfl, hc_eq]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [ne_of_mem_of_not_mem hy has, ↓reduceIte]

private noncomputable def embAlgHom (D : ℤ) (q : B2)
    (hq : sqD D q * sqD D q = ((D : ℚ) : B2)) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B2 where
  toFun x := ((x.re : ℚ) : B2) + x.im • sqD D q
  map_one' := by
    change (((1 : QuadraticAlgebra ℚ (D : ℚ) 0).re : ℚ) : B2) +
      (1 : QuadraticAlgebra ℚ (D : ℚ) 0).im • sqD D q = 1
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    change (((x * y).re : ℚ) : B2) + (x * y).im • sqD D q = _
    have hre : (x * y).re = x.re * y.re + (D : ℚ) * (x.im * y.im) := by
      simp [QuadraticAlgebra.re_mul]; ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := by
      simp [QuadraticAlgebra.im_mul]
    rw [hre, him]
    have hsmul_sq : (x.im • sqD D q) * (y.im • sqD D q) =
        ((D : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq, smul_smul]
      ext <;> simp; ring
    have hcross1 : ((x.re : ℚ) : B2) * (y.im • sqD D q) = (x.re * y.im) • sqD D q := by
      rw [Algebra.mul_smul_comm]
      ext <;> simp <;> ring
    have hcross2 : (x.im • sqD D q) * ((y.re : ℚ) : B2) = (x.im * y.re) • sqD D q := by
      rw [Algebra.smul_mul_assoc]
      ext <;> simp <;> ring
    have hre_mul : ((x.re * y.re + (D : ℚ) * (x.im * y.im) : ℚ) : B2) =
        ((x.re : ℚ) : B2) * ((y.re : ℚ) : B2) + ((D : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      ext <;> simp
    rw [mul_add, add_mul, add_mul, hsmul_sq, hcross1, hcross2, hre_mul, add_smul]
    abel
  map_zero' := by simp
  map_add' x y := by
    change (((x + y).re : ℚ) : B2) + (x + y).im • sqD D q = _
    simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ext <;> simp <;> ring
  commutes' r := by ext <;> simp

private lemma one_add_omega_div_two_eq (D : ℤ) [Fact (¬ IsSquare (D : ℚ))] :
    (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (D : ℚ) 0)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
  refine div_eq_of_eq_mul (two_ne_zero : (2 : QuadraticAlgebra ℚ (D : ℚ) 0) ≠ 0) ?_
  rw [mul_two]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num

private lemma embAlgHom_omega_half {D : ℤ} (hD : D < 0) {i : Fin 2} {q : B2} (hq : q ∈ Emb D i) :
    let : Fact (¬ IsSquare (D : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
      have : (0 : ℚ) ≤ r * r := mul_self_nonneg r
      have : (D : ℚ) < 0 := by exact_mod_cast hD
      linarith⟩
    embAlgHom D q (sqD_sq hq) ((1 + QuadraticAlgebra.omega) / 2) =
      q + (((1 - D : ℤ) / 2 : ℚ) : B2) := by
  intro _
  simp only [embAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [one_add_omega_div_two_eq]
  simp only [sqD]
  ext <;> simp; ring

private lemma isIntegral_quadratic_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (x : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    IsIntegral ℤ x ↔
      ∃ a b : ℤ, x = (a : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) +
        (b : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) * ((1 + QuadraticAlgebra.omega) / 2) := by
  let D : ℤ := -(n : ℤ)
  have hD_neg : D < 0 := by dsimp [D]; omega
  have hD_mod : D % 4 = 1 := by dsimp [D]; omega
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
    have : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    have : (D : ℚ) < 0 := by exact_mod_cast hD_neg
    linarith⟩
  constructor
  · intro hx
    have htr := QuadraticAlgebra.trace_mem_range_of_isIntegral hx
    have hnm := QuadraticAlgebra.norm_mem_range_of_isIntegral hx
    obtain ⟨t, ht⟩ := htr
    obtain ⟨m, hm⟩ := hnm
    have htr_eq : QuadraticAlgebra.trace x = 2 * x.re := by
      simp [QuadraticAlgebra.trace]
    have hnm_eq : QuadraticAlgebra.norm x = x.re ^ 2 - (D : ℚ) * x.im ^ 2 := by
      rw [QuadraticAlgebra.norm_def]; dsimp [D]; ring
    have h2re : 2 * x.re = (t : ℚ) := by
      have : ((t : ℤ) : ℚ) = algebraMap ℤ ℚ t := rfl
      linarith [ht]
    have h4re : 4 * x.re ^ 2 = (t : ℚ) ^ 2 := by
      linear_combination (2 * x.re + t) * h2re
    have hnm' : x.re ^ 2 - (D : ℚ) * x.im ^ 2 = (m : ℚ) := by
      rw [← hnm_eq, ← hm]; rfl
    have h4nm : (t : ℚ) ^ 2 - 4 * (D : ℚ) * x.im ^ 2 = 4 * (m : ℚ) := by
      linarith
    have him_int : ∃ b : ℤ, 2 * x.im = (b : ℚ) := by
      have hsq_q : (2 * x.im) ^ 2 * (n : ℚ) = ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        have hDn : (D : ℚ) = -(n : ℚ) := by push_cast [D]; ring
        rw [hDn] at h4nm
        push_cast; linear_combination h4nm
      set r := 2 * x.im
      have hnum : (r.num : ℚ) ^ 2 * (n : ℚ) = (r.den : ℚ) ^ 2 * ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        rw [hr] at hsq_q
        field_simp [hden] at hsq_q
        linarith
      have hnum_z : r.num ^ 2 * (n : ℤ) = (r.den : ℤ) ^ 2 * (4 * m - t ^ 2) := by
        exact_mod_cast hnum
      have hden_dvd : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * (n : ℤ) := ⟨4 * m - t ^ 2, by linarith⟩
      have hcop : IsCoprime ((r.den : ℤ) ^ 2) (r.num ^ 2) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using r.reduced.symm.pow 2 2)
      have hden_dvd_n : (r.den : ℤ) ^ 2 ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_left hden_dvd
      have hden_nat : r.den ^ 2 ∣ n := Int.natCast_dvd_natCast.mp hden_dvd_n
      have hden1 : r.den = 1 := by
        by_contra hne
        have hp : ∃ p, p.Prime ∧ p ∣ r.den := Nat.exists_prime_and_dvd hne
        obtain ⟨p, hp, hpd⟩ := hp
        exact hp.not_isUnit (hn_sq p (sq p ▸ (pow_dvd_pow_of_dvd hpd 2).trans hden_nat))
      refine ⟨r.num, ?_⟩
      have : r = (r.num : ℚ) := by
        rw [← Rat.num_div_den r, hden1]; simp
      exact this
    obtain ⟨b, hb⟩ := him_int
    have hpar : (2 : ℤ) ∣ t - b := by
      have hq : ((t ^ 2 - D * b ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
        push_cast
        have hb2 : 4 * (D : ℚ) * x.im ^ 2 = (D : ℚ) * (b : ℚ) ^ 2 := by
          linear_combination (D : ℚ) * (2 * x.im + b) * hb
        linarith
      have hz : t ^ 2 - D * b ^ 2 = 4 * m := by exact_mod_cast hq
      have hmod2 : (t - b) % 2 = 0 := by
        have htb : (t ^ 2 - b ^ 2) % 2 = 0 := by
          have : t ^ 2 - b ^ 2 = (t ^ 2 - D * b ^ 2) + (D - 1) * b ^ 2 := by ring
          rw [this, hz]
          have hDm1 : (D - 1) % 2 = 0 := by dsimp [D]; omega
          have hterm : ((D - 1) * b ^ 2) % 2 = 0 := by rw [Int.mul_emod, hDm1]; simp
          omega
        have : (t - b) * (t + b) % 2 = 0 := by
          have hsq : (t - b) * (t + b) = t ^ 2 - b ^ 2 := by ring
          rw [hsq, htb]
        have hsum_diff : (t + b) % 2 = (t - b) % 2 := by omega
        have : ((t - b) * (t - b)) % 2 = 0 := by
          calc ((t - b) * (t - b)) % 2 = ((t - b) % 2 * ((t - b) % 2)) % 2 := by rw [Int.mul_emod]
            _ = ((t - b) % 2 * ((t + b) % 2)) % 2 := by rw [hsum_diff]
            _ = ((t - b) * (t + b)) % 2 := by rw [← Int.mul_emod]
            _ = 0 := this
        rcases Int.emod_two_eq_zero_or_one (t - b) with h0 | h1
        · exact h0
        · rw [Int.mul_emod, h1] at this; norm_num at this
      exact Int.dvd_of_emod_eq_zero hmod2
    obtain ⟨a, ha⟩ := hpar
    have : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := inferInstanceAs (Fact (¬ IsSquare (D : ℚ)))
    have h1w : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
        ⟨1 / 2, 1 / 2⟩ := one_add_omega_div_two_eq (-(n : ℤ))
    refine ⟨a, b, ?_⟩
    rw [h1w]
    have haq : (t : ℚ) - b = 2 * a := by exact_mod_cast ha
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast]
      linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, zero_mul, add_zero]
      linarith
  · rintro ⟨a, b, rfl⟩
    refine IsIntegral.add (isIntegral_intCast a) (IsIntegral.mul (isIntegral_intCast b) ?_)
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ((1 - D) / 4 : ℤ), ?_, ?_⟩
    · monicity!
    · have h4 : (D : ℚ) = 1 - 4 * (((1 - D) / 4 : ℤ) : ℚ) := by
        have hdiv : (4 : ℤ) ∣ 1 - D := by omega
        have : (((1 - D) / 4 : ℤ) : ℚ) * 4 = (1 - D : ℚ) := by
          exact_mod_cast Int.ediv_mul_cancel hdiv
        linarith
      have : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := inferInstanceAs (Fact (¬ IsSquare (D : ℚ)))
      have h1w : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
          ⟨1 / 2, 1 / 2⟩ := one_add_omega_div_two_eq (-(n : ℤ))
      rw [h1w]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          pow_two, QuadraticAlgebra.re_intCast, eq_intCast, QuadraticAlgebra.re_zero]
        have hDn : (D : ℚ) = -((n : ℤ) : ℚ) := Int.cast_neg n
        rw [← hDn]
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          pow_two, QuadraticAlgebra.im_intCast, eq_intCast, QuadraticAlgebra.im_zero]
        ring

private lemma rat_mem_hurwitz_iff (r : ℚ) : (r : B2) ∈ hurwitz ↔ ∃ z : ℤ, r = z := by
  constructor
  · rintro ⟨c, hc⟩
    have hr : ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := rfl
    have hk : (ofCoord hurB c).imK = ((r : ℚ) : B2).imK := congrArg QuaternionAlgebra.imK hc
    have hre : (ofCoord hurB c).re = ((r : ℚ) : B2).re := congrArg QuaternionAlgebra.re hc
    rw [ofCoord_hurB, hr] at hk hre
    dsimp only at hk hre
    have hc3 : c 3 = 0 := by
      have : (c 3 : ℚ) = 0 := by linarith
      exact_mod_cast this
    refine ⟨c 0, ?_⟩
    rw [hc3] at hre
    simpa using hre.symm
  · rintro ⟨z, rfl⟩
    exact hurwitz.algebraMap_mem z

private lemma embAlgHom_mem_ord {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    embAlgHom (-(n : ℤ)) q (sqD_sq hq) (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ∈ ord i := by
  have hint : IsIntegral ℤ (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :=
    (NumberField.RingOfIntegers.isIntegral α).algebraMap
  obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 _).mp hint
  rw [hab]
  erw [map_add, map_mul, map_intCast, map_intCast]
  have h1w_eq : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
      ⟨1 / 2, 1 / 2⟩ := by
    refine div_eq_of_eq_mul (two_ne_zero : (2 : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ≠ 0) ?_
    rw [mul_two]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
  have h_eval_half : (((({ re := (1 : ℚ) / 2, im := 1 / 2 } : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).re : ℚ) : B2) +
      ({ re := (1 : ℚ) / 2, im := 1 / 2 } : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).im • sqD (-(n : ℤ)) q) =
      q + (((1 - -(n : ℤ) : ℤ) / 2 : ℚ) : B2) := by
    rw [sqD]
    ext <;> simp; ring
  simp only [embAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h1w_eq, h_eval_half]
  have hmem_int : ∀ z : ℤ, ((z : ℚ) : B2) ∈ ord i := fun z ↦ by
    have : ((z : ℚ) : B2) = algebraMap ℤ B2 z := rfl
    rw [this]; exact (ord i).algebraMap_mem z
  have hdiv : (2 : ℤ) ∣ 1 - -(n : ℤ) := by omega
  have hhalf_mem : (((1 - -(n : ℤ) : ℤ) / 2 : ℚ) : B2) ∈ ord i := by
    have hq_eq : ((1 - -(n : ℤ) : ℤ) / 2 : ℚ) = (((1 - -(n : ℤ)) / 2 : ℤ) : ℚ) := by
      have hmul : (((1 - -(n : ℤ)) / 2 : ℤ) : ℚ) * 2 = ((1 - -(n : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast Int.ediv_mul_cancel hdiv
      linarith
    rw [hq_eq]
    exact hmem_int _
  exact (ord i).add_mem (hmem_int a) ((ord i).mul_mem (hmem_int b) ((ord i).add_mem hq.1 hhalf_mem))

private lemma embAlgHom_mem_hurwitz_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (x : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    embAlgHom (-(n : ℤ)) q (sqD_sq hq) x ∈ hurwitz ↔ IsIntegral ℤ x := by
  constructor
  · intro hy
    set y := embAlgHom (-(n : ℤ)) q (sqD_sq hq) x
    have hD_neg : (-(n : ℤ) : ℤ) < 0 := by omega
    have hre_sqD : (sqD (-(n : ℤ)) q).re = 0 := sqD_re hD_neg hq
    have hstar_sqD : star (sqD (-(n : ℤ)) q) = -sqD (-(n : ℤ)) q := by
      ext <;> simp [hre_sqD]
    have hy_add : y + star y = ((2 * x.re : ℚ) : B2) := by
      change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q) +
        star (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q) = ((2 * x.re : ℚ) : B2)
      rw [star_add, Quaternion.star_smul, hstar_sqD, star_ratCast]
      ext <;> simp; ring
    have h2re_hur : ((2 * x.re : ℚ) : B2) ∈ hurwitz := by
      rw [← hy_add]; exact hurwitz.add_mem hy (star_mem_hurwitz hy)
    obtain ⟨t, ht⟩ := (rat_mem_hurwitz_iff (2 * x.re)).mp h2re_hur
    obtain ⟨m, hm⟩ := hurwitz_nrd_nat hy
    have hnrd_y : nrd y = x.re ^ 2 - ((-(n : ℤ) : ℤ) : ℚ) * x.im ^ 2 := by
      have hn_sqD : nrd (sqD (-(n : ℤ)) q) = -((-(n : ℤ) : ℤ) : ℚ) := nrd_sqD hD_neg hq
      have hre_y : y.re = x.re := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).re = x.re
        simp [hre_sqD]
      have himI_y : y.imI = x.im * (sqD (-(n : ℤ)) q).imI := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).imI = _
        simp
      have himJ_y : y.imJ = x.im * (sqD (-(n : ℤ)) q).imJ := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).imJ = _
        simp
      have himK_y : y.imK = x.im * (sqD (-(n : ℤ)) q).imK := by
        change (((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q).imK = _
        simp
      simp only [nrd, hre_y, himI_y, himJ_y, himK_y]
      simp only [nrd, hre_sqD, zero_pow two_ne_zero] at hn_sqD
      nlinarith
    -- Now `2 * x.re = t` and `x.re^2 + n * x.im^2 = m` gives `IsIntegral ℤ x`!
    have h2re : 2 * x.re = (t : ℚ) := ht
    have h4re : 4 * x.re ^ 2 = (t : ℚ) ^ 2 := by linear_combination (2 * x.re + t) * h2re
    have h4nm : (t : ℚ) ^ 2 + 4 * (n : ℚ) * x.im ^ 2 = 4 * (m : ℚ) := by
      have hm' : x.re ^ 2 + (n : ℚ) * x.im ^ 2 = (m : ℚ) := by
        rw [← hm, hnrd_y]; push_cast; ring
      linarith
    have him_int : ∃ b : ℤ, 2 * x.im = (b : ℚ) := by
      have hsq_q : (2 * x.im) ^ 2 * (n : ℚ) = ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        push_cast; linear_combination h4nm
      set r := 2 * x.im
      have hnum : (r.num : ℚ) ^ 2 * (n : ℚ) = (r.den : ℚ) ^ 2 * ((4 * m - t ^ 2 : ℤ) : ℚ) := by
        have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        rw [hr] at hsq_q; field_simp [hden] at hsq_q; linarith
      have hnum_z : r.num ^ 2 * (n : ℤ) = (r.den : ℤ) ^ 2 * (4 * m - t ^ 2) := by
        exact_mod_cast hnum
      have hden_dvd : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * (n : ℤ) := ⟨4 * m - t ^ 2, by linarith⟩
      have hcop : IsCoprime ((r.den : ℤ) ^ 2) (r.num ^ 2) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using r.reduced.symm.pow 2 2)
      have hden_nat : r.den ^ 2 ∣ n :=
        Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left hden_dvd)
      have hden1 : r.den = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact hp.not_isUnit (hn_sq p (sq p ▸ (pow_dvd_pow_of_dvd hpd 2).trans hden_nat))
      refine ⟨r.num, ?_⟩
      rw [← Rat.num_div_den r, hden1]; simp
    obtain ⟨b, hb⟩ := him_int
    have hpar : (2 : ℤ) ∣ t - b := by
      have hq : ((t ^ 2 + (n : ℤ) * b ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
        push_cast
        have hb2 : 4 * (n : ℚ) * x.im ^ 2 = (n : ℚ) * (b : ℚ) ^ 2 := by
          linear_combination (n : ℚ) * (2 * x.im + b) * hb
        linarith
      have hz : t ^ 2 + (n : ℤ) * b ^ 2 = 4 * m := by exact_mod_cast hq
      have hmod2 : (t - b) % 2 = 0 := by
        have htb : (t ^ 2 - b ^ 2) % 2 = 0 := by
          have : t ^ 2 - b ^ 2 = (t ^ 2 + (n : ℤ) * b ^ 2) - (n + 1 : ℤ) * b ^ 2 := by ring
          rw [this, hz]
          have hn1 : ((n + 1 : ℤ)) % 2 = 0 := by omega
          have hterm : ((n + 1 : ℤ) * b ^ 2) % 2 = 0 := by rw [Int.mul_emod, hn1]; simp
          omega
        have : (t - b) * (t + b) % 2 = 0 := by
          have hsq : (t - b) * (t + b) = t ^ 2 - b ^ 2 := by ring
          rw [hsq, htb]
        have hsum_diff : (t + b) % 2 = (t - b) % 2 := by omega
        have : ((t - b) * (t - b)) % 2 = 0 := by
          calc ((t - b) * (t - b)) % 2 = ((t - b) % 2 * ((t - b) % 2)) % 2 := by rw [Int.mul_emod]
            _ = ((t - b) % 2 * ((t + b) % 2)) % 2 := by rw [hsum_diff]
            _ = ((t - b) * (t + b)) % 2 := by rw [← Int.mul_emod]
            _ = 0 := this
        rcases Int.emod_two_eq_zero_or_one (t - b) with h0 | h1
        · exact h0
        · rw [Int.mul_emod, h1] at this; norm_num at this
      exact Int.dvd_of_emod_eq_zero hmod2
    obtain ⟨a, ha⟩ := hpar
    have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
      have h1 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
      have h2 : ((-(n : ℤ) : ℤ) : ℚ) < 0 := by exact_mod_cast (by omega : -(n : ℤ) < 0)
      linarith⟩
    have h1w : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) / 2 =
        ⟨1 / 2, 1 / 2⟩ := one_add_omega_div_two_eq (-(n : ℤ))
    refine (isIntegral_quadratic_iff hn_sq hn8 x).mpr ⟨a, b, ?_⟩
    rw [h1w]
    have haq : (t : ℚ) - b = 2 * a := by exact_mod_cast ha
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast]
      linarith
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, zero_mul, add_zero]
      linarith
  · intro hx
    have hmem := embAlgHom_mem_ord hn_sq hn8 hq ⟨x, hx⟩
    exact ord_le_hurwitz i hmem

private lemma span_two_isPrime {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}).IsPrime := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
    have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := by
      simpa using (inferInstance : Fact (¬ IsSquare (-(n : ℤ) : ℚ)))
    exact one_add_omega_div_two_eq (-(n : ℤ))
  have hmem_span : ∀ α : 𝓞 K, α ∈ Ideal.span {(2 : 𝓞 K)} ↔
      ∃ a b : ℤ, (α : K) = ((2 * a : ℤ) : K) + ((2 * b : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2) := by
    intro α
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (γ : K)).mp
        (NumberField.RingOfIntegers.isIntegral γ).algebraMap
      refine ⟨a, b, ?_⟩
      have hα : (α : K) = 2 * (γ : K) := by
        have := congrArg (algebraMap (𝓞 K) K) hγ
        exact this
      rw [hα, hab]; push_cast; ring
    · rintro ⟨a, b, hα⟩
      have hint : IsIntegral ℤ ((a : K) + (b : K) * ((1 + QuadraticAlgebra.omega) / 2)) :=
        (isIntegral_quadratic_iff hn_sq hn8 _).mpr ⟨a, b, rfl⟩
      refine ⟨⟨_, hint⟩, ?_⟩
      ext1
      change (α : K) = 2 * ((a : K) + (b : K) * ((1 + QuadraticAlgebra.omega) / 2))
      rw [hα]; push_cast; ring
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K)} := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := (hmem_span 1).mp h1
    change (1 : K) = _ at hab
    rw [h1w] at hab
    have him := congrArg QuadraticAlgebra.im hab
    have hre := congrArg QuadraticAlgebra.re hab
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast] at hre
    rw [QuadraticAlgebra.im_one, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.im_intCast] at him
    dsimp only at hre him
    push_cast at hre him
    have hb0 : b = 0 := by
      have : ((b : ℤ) : ℚ) = 0 := by linarith
      exact_mod_cast this
    have ha : (2 * a : ℤ) = 1 := by
      have : ((2 * a : ℤ) : ℚ) = 1 := by rw [hb0] at hre; push_cast at hre ⊢; linarith
      exact_mod_cast this
    omega
  · intro α β hαβ
    obtain ⟨a₁, b₁, ha₁⟩ := (isIntegral_quadratic_iff hn_sq hn8 (α : K)).mp
      (NumberField.RingOfIntegers.isIntegral α).algebraMap
    obtain ⟨a₂, b₂, ha₂⟩ := (isIntegral_quadratic_iff hn_sq hn8 (β : K)).mp
      (NumberField.RingOfIntegers.isIntegral β).algebraMap
    obtain ⟨c, d, hcd⟩ := (hmem_span (α * β)).mp hαβ
    have hmul : (α : K) * (β : K) =
        ((2 * c : ℤ) : K) + ((2 * d : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2) := by
      simpa using hcd
    rw [ha₁, ha₂, h1w] at hmul
    have hre := congrArg QuadraticAlgebra.re hmul
    have him := congrArg QuadraticAlgebra.im hmul
    have hrhs_re : (((2 * c : ℤ) : K) + ((2 * d : ℤ) : K) * ⟨1 / 2, 1 / 2⟩).re =
        (2 * c : ℚ) + (2 * d : ℚ) * (1 / 2) := by
      rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      dsimp only; push_cast; ring
    have hrhs_im : (((2 * c : ℤ) : K) + ((2 * d : ℤ) : K) * ⟨1 / 2, 1 / 2⟩).im =
        (2 * d : ℚ) * (1 / 2) := by
      rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_intCast]
      dsimp only; push_cast; ring
    rw [hrhs_re] at hre
    rw [hrhs_im] at him
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      zero_mul, add_zero] at hre him
    have hq_re : (4 * a₁ * a₂ + 2 * a₁ * b₂ + 2 * b₁ * a₂ + b₁ * b₂ * (1 - (n : ℤ)) : ℤ) =
        8 * c + 4 * d := by
      have hre' : ((4 * a₁ * a₂ + 2 * a₁ * b₂ + 2 * b₁ * a₂ + b₁ * b₂ * (1 - (n : ℤ)) : ℤ) : ℚ) =
          ((8 * c + 4 * d : ℤ) : ℚ) := by
        push_cast at hre ⊢; linarith
      exact_mod_cast hre'
    have hq_im : (2 * a₁ * b₂ + 2 * b₁ * a₂ + 2 * b₁ * b₂ : ℤ) = 4 * d := by
      have him' : ((2 * a₁ * b₂ + 2 * b₁ * a₂ + 2 * b₁ * b₂ : ℤ) : ℚ) = ((4 * d : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast him'
    have hmod_re : (a₁ * a₂ + b₁ * b₂) % 2 = 0 := by
      have hk : (8 : ℤ) ∣ 4 * a₁ * a₂ - b₁ * b₂ * (n + 1 : ℤ) := by
        have : 4 * a₁ * a₂ - b₁ * b₂ * (n + 1 : ℤ) =
            (4 * a₁ * a₂ + 2 * a₁ * b₂ + 2 * b₁ * a₂ + b₁ * b₂ * (1 - (n : ℤ))) -
            (2 * a₁ * b₂ + 2 * b₁ * a₂ + 2 * b₁ * b₂) := by ring
        rw [this, hq_re, hq_im]
        exact ⟨c, by ring⟩
      obtain ⟨k, hk⟩ := hk
      have hn1_odd : ((n + 1 : ℤ) / 4) % 2 = 1 := by omega
      have h4div : (n + 1 : ℤ) = 4 * ((n + 1 : ℤ) / 4) := by omega
      rw [h4div] at hk
      have hmod2' : (a₁ * a₂ - b₁ * b₂ * ((n + 1 : ℤ) / 4)) = 2 * k := by linarith
      have hmul2 : (b₁ * b₂ * ((n + 1 : ℤ) / 4)) % 2 = (b₁ * b₂) % 2 := by
        rw [Int.mul_emod, hn1_odd]; simp
      omega
    have hmod_im : (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) % 2 = 0 :=
      Int.emod_eq_zero_of_dvd ⟨d, by linarith⟩
    rcases Int.emod_two_eq_zero_or_one a₁ with ha1 | ha1 <;>
    rcases Int.emod_two_eq_zero_or_one b₁ with hb1 | hb1 <;>
    rcases Int.emod_two_eq_zero_or_one a₂ with ha2 | ha2 <;>
    rcases Int.emod_two_eq_zero_or_one b₂ with hb2 | hb2
    all_goals
      try
        (left; rw [hmem_span]; refine ⟨a₁ / 2, b₁ / 2, ?_⟩; rw [ha₁]
         have ha1' : (2 * (a₁ / 2) : ℤ) = a₁ := by omega
         have hb1' : (2 * (b₁ / 2) : ℤ) = b₁ := by omega
         rw [ha1', hb1'])
      try
        (right; rw [hmem_span]; refine ⟨a₂ / 2, b₂ / 2, ?_⟩; rw [ha₂]
         have ha2' : (2 * (a₂ / 2) : ℤ) = a₂ := by omega
         have hb2' : (2 * (b₂ / 2) : ℤ) = b₂ := by omega
         rw [ha2', hb2'])
    -- For the remaining impossible cases where neither is (0,0) mod 2:
    all_goals
      exfalso
      have hre_0 : (a₁ * a₂ + b₁ * b₂) % 2 = (a₁ % 2 * (a₂ % 2) + b₁ % 2 * (b₂ % 2)) % 2 := by
        simp [Int.add_emod, Int.mul_emod]
      have him_0 : (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) % 2 =
          (a₁ % 2 * (b₂ % 2) + b₁ % 2 * (a₂ % 2) + b₁ % 2 * (b₂ % 2)) % 2 := by
        simp [Int.add_emod, Int.mul_emod]
      rw [ha1, hb1, ha2, hb2] at hre_0 him_0
      omega

private lemma odd_norm_rep_of_classGroup {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))),
      ClassGroup.mk0 I = A ∧ Odd (Ideal.absNorm I.1) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let p₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hp₂_prime : p₂.IsPrime := span_two_isPrime hn_sq hn8
  have hp₂_ne : p₂ ≠ ⊥ := by
    dsimp [p₂]
    rw [Ideal.span_singleton_eq_bot]
    norm_num
  have hp₂_norm : 1 < Ideal.absNorm p₂ := by
    have h2ne : (2 : 𝓞 K) ≠ 0 := by norm_num
    have hn2 : Ideal.absNorm p₂ = (Algebra.norm ℤ (2 : 𝓞 K)).natAbs :=
      Ideal.absNorm_span_singleton 2
    have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
      have h2eq : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := rfl
      rw [h2eq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this
        exact_mod_cast this
      rw [hfin]; norm_num
    rw [hn2, hnorm2]; norm_num
  suffices h : ∀ (m : ℕ) (I : nonZeroDivisors (Ideal (𝓞 K))),
      Ideal.absNorm (I : Ideal (𝓞 K)) = m →
      ClassGroup.mk0 I = A →
      ∃ J : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 J = A ∧ Odd (Ideal.absNorm (J : Ideal (𝓞 K))) by
    obtain ⟨I₀, hI₀⟩ := ClassGroup.mk0_surjective A
    exact h (Ideal.absNorm (I₀ : Ideal (𝓞 K))) I₀ rfl hI₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm hIA
    by_cases hodd : Odd (Ideal.absNorm (I : Ideal (𝓞 K)))
    · exact ⟨I, hIA, hodd⟩
    · have h2dvd : 2 ∣ Ideal.absNorm (I : Ideal (𝓞 K)) :=
        even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
      have hprod : (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).prod =
          (I : Ideal (𝓞 K)) := by
        obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne
        have hu1 : u = 1 := Subsingleton.elim u 1
        simpa [hu1] using hu
      have hnorm_prod : Ideal.absNorm (I : Ideal (𝓞 K)) =
          ((UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).map Ideal.absNorm).prod := by
        conv_lhs => rw [← hprod, map_multiset_prod]
      rw [hnorm_prod] at h2dvd
      have hmult : ∀ M : Multiset (Ideal (𝓞 K)), 2 ∣ (M.map Ideal.absNorm).prod →
          ∃ 𝔭 ∈ M, 2 ∣ Ideal.absNorm 𝔭 := by
        intro M hM
        induction M using Multiset.induction with
        | empty => simp at hM
        | @cons a M ihM =>
          rw [Multiset.map_cons, Multiset.prod_cons] at hM
          rcases Nat.prime_two.dvd_mul.mp hM with ha | hM'
          · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
          · obtain ⟨𝔭, h𝔭, h2⟩ := ihM hM'
            exact ⟨𝔭, Multiset.mem_cons_of_mem h𝔭, h2⟩
      obtain ⟨𝔭, h𝔭_mem, hq2⟩ := hmult _ h2dvd
      have h𝔭_prime : 𝔭.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭_mem)
      have h2_mem_𝔭 : (2 : 𝓞 K) ∈ 𝔭 := by
        have hcard : 2 ∣ Nat.card (𝓞 K ⧸ 𝔭) := by
          rw [← Ideal.absNorm_eq_natCard]
          exact hq2
        have h𝔭_ne : 𝔭 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭_mem).ne_zero
        have h𝔭_pos : Ideal.absNorm 𝔭 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne
        have : Finite (𝓞 K ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
          rw [← Ideal.absNorm_eq_natCard]; exact h𝔭_pos)
        have := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
        rw [Nat.card_eq_fintype_card] at hcard
        obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hcard
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp at hx
        have h2x : (2 : 𝓞 K ⧸ 𝔭) * x = 0 := by
          rw [show (2 : 𝓞 K ⧸ 𝔭) * x = 2 • x by rw [nsmul_eq_mul, Nat.cast_ofNat],
            ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
        have : IsDomain (𝓞 K ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
        rcases mul_eq_zero.mp h2x with h20 | hx0'
        · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h20)
        · exact absurd hx0' hx0
      have hp₂_le : p₂ ≤ 𝔭 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2_mem_𝔭)
      have hp₂_max : p₂.IsMaximal := hp₂_prime.isMaximal hp₂_ne
      have hp₂_eq : p₂ = 𝔭 := hp₂_max.eq_of_le h𝔭_prime.ne_top hp₂_le
      have hp₂_dvd : p₂ ∣ (I : Ideal (𝓞 K)) := by
        rw [hp₂_eq]
        exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔭_mem
      obtain ⟨J, hJ⟩ := hp₂_dvd
      have hJ_ne : J ≠ ⊥ := by
        intro h0; subst h0; simp at hJ; exact hI_ne hJ
      let J₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩
      have hJ_norm : Ideal.absNorm J < m := by
        have hmul_norm : Ideal.absNorm (I : Ideal (𝓞 K)) = Ideal.absNorm p₂ * Ideal.absNorm J := by
          rw [hJ, map_mul]
        have hJ_pos : 0 < Ideal.absNorm J :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ_ne)
        rw [hm] at hmul_norm
        nlinarith
      have hJ_class : ClassGroup.mk0 J₀ = A := by
        rw [← hIA]
        have hmk : ClassGroup.mk0 I = ClassGroup.mk0 ⟨p₂, mem_nonZeroDivisors_of_ne_zero hp₂_ne⟩ *
            ClassGroup.mk0 J₀ := by
          rw [← map_mul]; congr 1; ext1; exact hJ
        have hp₂_one : ClassGroup.mk0 ⟨p₂, mem_nonZeroDivisors_of_ne_zero hp₂_ne⟩ = 1 :=
          (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hp₂_ne)).mpr ⟨⟨2, rfl⟩⟩
        rw [hmk, hp₂_one, one_mul]
      exact ih (Ideal.absNorm J) hJ_norm J₀ rfl hJ_class

private lemma R2_unit_eq_pm_one {u : B2} (hu : u ∈ R2) (hnu : nrd u = 1) :
    u = 1 ∨ u = -1 := by
  obtain ⟨x, rfl⟩ := hu
  have h4 : (2 * x 0 - x 1) ^ 2 + (-3 * x 1 + 8 * x 2) ^ 2 +
      (-3 * x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 4 := by
    have hq : (((2 * x 0 - x 1) ^ 2 + (-3 * x 1 + 8 * x 2) ^ 2 +
        (-3 * x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = 4 := by
      have := hnu; rw [ofCoord_R2, nrd] at this; push_cast; linarith
    exact_mod_cast hq
  have hx1_le : x 1 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (-3 * x 1 + 8 * x 2),
      sq_nonneg (-3 * x 1 + 8 * x 3)]
  have hx1_bd : -2 ≤ x 1 ∧ x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h2_bd : (-3 * x 1 + 8 * x 2) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 3)]
  have h3_bd : (-3 * x 1 + 8 * x 3) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 2)]
  have h0_bd : (2 * x 0 - x 1) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 2), sq_nonneg (-3 * x 1 + 8 * x 3)]
  have hx2_bd : -1 ≤ x 2 ∧ x 2 ≤ 1 := by
    have : -2 ≤ -3 * x 1 + 8 * x 2 ∧ -3 * x 1 + 8 * x 2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hx3_bd : -1 ≤ x 3 ∧ x 3 ≤ 1 := by
    have : -2 ≤ -3 * x 1 + 8 * x 3 ∧ -3 * x 1 + 8 * x 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hx0_bd : -2 ≤ x 0 ∧ x 0 ≤ 2 := by
    have : -2 ≤ 2 * x 0 - x 1 ∧ 2 * x 0 - x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hx1_0 : x 1 = 0 := by
    rcases hx1_bd with ⟨h1, h2⟩
    interval_cases h : x 1 <;> rcases hx2_bd with ⟨a2, b2⟩ <;> interval_cases h2' : x 2 <;>
      first | rfl | nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (-3 * x 1 + 8 * x 3)]
  have hx2_0 : x 2 = 0 := by
    rw [hx1_0] at h2_bd
    rcases hx2_bd with ⟨a2, b2⟩; interval_cases x 2 <;> first | rfl | norm_num at h2_bd
  have hx3_0 : x 3 = 0 := by
    rw [hx1_0] at h3_bd
    rcases hx3_bd with ⟨a3, b3⟩; interval_cases x 3 <;> first | rfl | norm_num at h3_bd
  rw [hx1_0, hx2_0, hx3_0] at h4
  have hx0_pm : x 0 = 1 ∨ x 0 = -1 := by
    rcases hx0_bd with ⟨a0, b0⟩; interval_cases x 0 <;> norm_num at h4 <;> simp
  rcases hx0_pm with h | h
  · left; rw [ofCoord_R2, hx1_0, hx2_0, hx3_0, h]; ext <;> simp
  · right; rw [ofCoord_R2, hx1_0, hx2_0, hx3_0, h]; ext <;> simp

private noncomputable def omR1 : B2 := ofCoord basisR1 ![0, 1, 0, 0]

private lemma omR1_mem : omR1 ∈ R1 := ⟨![0, 1, 0, 0], rfl⟩

private lemma omR1_nrd : nrd omR1 = 1 := by
  rw [omR1, ofCoord_R1, nrd]; norm_num

private lemma omR1_cube : omR1 * omR1 * omR1 = 1 := by
  rw [omR1, ofCoord_R1]; ext <;> simp <;> norm_num

private lemma R1_unit_eq {u : B2} (hu : u ∈ R1) (hnu : nrd u = 1) :
    u = 1 ∨ u = -1 ∨ u = omR1 ∨ u = -omR1 ∨ u = omR1 * omR1 ∨ u = -(omR1 * omR1) := by
  obtain ⟨x, rfl⟩ := hu
  have h4 : (2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 +
      (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 4 := by
    have hq : (((2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 +
        (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = 4 := by
      have := hnu; rw [ofCoord_R1, nrd] at this; push_cast; linarith
    exact_mod_cast hq
  have hx1_le : x 1 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1 + 8 * x 2), sq_nonneg (x 1 + 8 * x 3)]
  have h2_le : (x 1 + 8 * x 2) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (x 1 + 8 * x 3)]
  have h3_le : (x 1 + 8 * x 3) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1), sq_nonneg (x 1 + 8 * x 2)]
  have h0_le : (2 * x 0 - x 1) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 + 8 * x 2), sq_nonneg (x 1 + 8 * x 3)]
  have hx1_bd : -2 ≤ x 1 ∧ x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h2_bd : -2 ≤ x 1 + 8 * x 2 ∧ x 1 + 8 * x 2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h3_bd : -2 ≤ x 1 + 8 * x 3 ∧ x 1 + 8 * x 3 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h0_bd : -2 ≤ 2 * x 0 - x 1 ∧ 2 * x 0 - x 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hx2_0 : x 2 = 0 := by omega
  have hx3_0 : x 3 = 0 := by omega
  rw [hx2_0, hx3_0] at h4
  have hx0_bd : -2 ≤ x 0 ∧ x 0 ≤ 2 := by omega
  rcases hx1_bd with ⟨a1, b1⟩
  rcases hx0_bd with ⟨a0, b0⟩
  interval_cases hx1v : x 1 <;> interval_cases hx0v : x 0 <;> norm_num at h4
  · right; right; right; right; left
    rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp <;> norm_num
  · right; right; right; left; rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]
    ext <;> simp <;> norm_num
  · right; left; rw [ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp
  · left; rw [ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp
  · right; right; left; rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp
  · right; right; right; right; right
    rw [omR1, ofCoord_R1, ofCoord_R1, hx0v, hx1v, hx2_0, hx3_0]; ext <;> simp <;> norm_num

private lemma unit_mul_embPos_mem {n : ℕ} {i : Fin 2} {q u : B2}
    (hq : q ∈ EmbPos n i) (hu : u ∈ ord i) (hnu : nrd u = 1) :
    u * q * star u ∈ EmbPos n i := by
  have hstar_u : star u ∈ ord i := by
    fin_cases i
    · exact star_mem_R1_pub hu
    · exact star_mem_R2_pub hu
  have hustar : u * star u = 1 := by
    have := mul_star_eq_nrd u; rw [hnu] at this; exact this
  have hstaru : star u * u = 1 := by
    have := nrd_star_B2 u
    have h1 := mul_star_eq_nrd (star u)
    rw [this, hnu, star_star] at h1
    exact h1
  refine ⟨⟨(ord i).mul_mem ((ord i).mul_mem hu hq.1.1) hstar_u, ?_⟩, ?_⟩
  · have hq2 := hq.1.2
    have hmul_u : (u * q * star u) * (u * q * star u) = u * (q * q) * star u := by
      calc (u * q * star u) * (u * q * star u)
          = u * q * (star u * u) * q * star u := by simp only [mul_assoc]
        _ = u * (q * q) * star u := by rw [hstaru, mul_one]; simp only [mul_assoc]
    have hsmul_u : (((-(n : ℤ) : ℤ) : ℚ)) • (u * q * star u) =
        u * ((((-(n : ℤ) : ℤ) : ℚ)) • q) * star u := by
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hconst_u : ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) =
        u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * star u := by
      have hc : ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * u =
          u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) := by
        ext <;> simp <;> ring
      calc ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2)
          = ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * (u * star u) := by
            rw [hustar, mul_one]
        _ = (u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2)) * star u := by
            rw [← mul_assoc, hc]
    have hq2' : q * q - (((-(n : ℤ) : ℤ) : ℚ)) • q +
        ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) = 0 := by
      convert hq2 using 2
    rw [hmul_u, hsmul_u, hconst_u]
    calc u * (q * q) * star u - u * ((((-(n : ℤ) : ℤ) : ℚ)) • q) * star u +
          u * ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2) * star u
        = u * (q * q - (((-(n : ℤ) : ℤ) : ℚ)) • q +
            ((((-(n : ℤ) : ℤ) ^ 2 - (-(n : ℤ) : ℤ)) / 4 : ℚ) : B2)) * star u := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
      _ = u * 0 * star u := by rw [hq2']
      _ = 0 := by simp
  · have hsq_conj : sqD (-(n : ℤ)) (u * q * star u) = u * sqD (-(n : ℤ)) q * star u := by
      simp only [sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hc : u * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        have hcomm : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u = u * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          ext <;> simp <;> ring
        calc u * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u
            = (((-(n : ℤ) : ℤ) : ℚ) : B2) * u * star u := by rw [← hcomm]
          _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) * (u * star u) := mul_assoc _ _ _
          _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by rw [hustar, mul_one]
      rw [hc]
    dsimp only [orientPos]
    rw [hsq_conj]
    obtain ⟨z, hz, hz4⟩ := hq.2
    fin_cases i
    · obtain ⟨x, hx⟩ := hq.1.1
      have himI : (sqD (-(n : ℤ)) q).imI = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have himJ : (sqD (-(n : ℤ)) q).imJ = ((x 1 + 8 * x 3 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have himK : (sqD (-(n : ℤ)) q).imK = ((x 1 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have hz_eq : z = x 1 + 8 * x 2 := by
        have : (z : ℚ) = ((x 1 + 8 * x 2 : ℤ) : ℚ) := by linarith
        exact_mod_cast this
      have hx1_4 : x 1 % 4 = 1 := by omega
      have hj4 : (x 1 + 8 * x 3) % 4 = 1 := by omega
      have hconj_om : (omR1 * sqD (-(n : ℤ)) q * star omR1).imI = (sqD (-(n : ℤ)) q).imJ := by
        rw [omR1, ofCoord_R1]
        simp [sqD]
        ring
      have hconj_om2 :
          ((omR1 * omR1) * sqD (-(n : ℤ)) q * star (omR1 * omR1)).imI = (sqD (-(n : ℤ)) q).imK := by
        rw [omR1, ofCoord_R1]; simp [sqD]; ring
      rcases R1_unit_eq hu hnu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨z, by simpa using hz, hz4⟩
      · exact ⟨z, by simpa using hz, hz4⟩
      · exact ⟨x 1 + 8 * x 3, by rw [hconj_om, himJ], hj4⟩
      · exact ⟨x 1 + 8 * x 3, by
          have hneg : (-omR1) * sqD (-(n : ℤ)) q * star (-omR1) =
              omR1 * sqD (-(n : ℤ)) q * star omR1 := by simp
          rw [hneg, hconj_om, himJ], hj4⟩
      · exact ⟨x 1, by rw [hconj_om2, himK], hx1_4⟩
      · exact ⟨x 1, by
          have hneg : (-(omR1 * omR1)) * sqD (-(n : ℤ)) q * star (-(omR1 * omR1)) =
              (omR1 * omR1) * sqD (-(n : ℤ)) q * star (omR1 * omR1) := by simp
          rw [hneg, hconj_om2, himK], hx1_4⟩
    · rcases R2_unit_eq_pm_one hu hnu with rfl | rfl
      · exact ⟨z, by simpa using hz, hz4⟩
      · exact ⟨z, by simpa using hz, hz4⟩

private def EmbPosEquiv (n : ℕ) : Setoid (Σ i : Fin 2, EmbPos n i) where
  r a b := a.1 = b.1 ∧ ∃ u ∈ ord a.1, nrd u = 1 ∧ u * a.2.1 * star u = b.2.1
  iseqv :=
    { refl := fun a ↦ ⟨rfl, 1, (ord a.1).one_mem, by simp [nrd], by simp⟩
      symm := by
        rintro ⟨i, q₁⟩ ⟨j, q₂⟩ ⟨rfl, u, hu, hnu, hconj⟩
        have hsu : star u ∈ ord i := by
          fin_cases i
          · exact star_mem_R1_pub hu
          · exact star_mem_R2_pub hu
        have hnsu : nrd (star u) = 1 := by rw [nrd_star_B2, hnu]
        have hu1 : u * star u = 1 := by have := mul_star_eq_nrd u; rw [hnu] at this; exact this
        have hu2 : star u * u = 1 := by
          have := mul_star_eq_nrd (star u); rw [hnsu, star_star] at this; exact this
        refine ⟨rfl, star u, hsu, hnsu, ?_⟩
        calc star u * q₂.1 * star (star u) = star u * (u * q₁.1 * star u) * u := by
              rw [← hconj, star_star]
          _ = (star u * u) * q₁.1 * (star u * u) := by simp only [mul_assoc]
          _ = q₁.1 := by rw [hu2, one_mul, mul_one]
      trans := by
        rintro ⟨i, q₁⟩ ⟨j, q₂⟩ ⟨k, q₃⟩ ⟨rfl, u₁, hu₁, hnu₁, hc₁⟩ ⟨rfl, u₂, hu₂, hnu₂, hc₂⟩
        refine ⟨rfl, u₂ * u₁, (ord i).mul_mem hu₂ hu₁, by rw [nrd_mul_B2', hnu₂, hnu₁, mul_one], ?_⟩
        calc (u₂ * u₁) * q₁.1 * star (u₂ * u₁)
            = u₂ * (u₁ * q₁.1 * star u₁) * star u₂ := by rw [star_mul]; simp only [mul_assoc]
          _ = q₃.1 := by rw [hc₁, hc₂] }

private def X (n : ℕ) : Type := Quotient (EmbPosEquiv n)

private lemma embPos_finite_of_mod8 {n : ℕ} (hn8 : n % 8 = 3) (i : Fin 2) :
    (EmbPos n i).Finite := by
  fin_cases i
  · exact (embPos0_ncard hn8).1
  · exact (embPos1_ncard hn8).1

private lemma X_finite {n : ℕ} (hn8 : n % 8 = 3) : Finite (X n) := by
  have : ∀ i : Fin 2, Finite (EmbPos n i) := fun i ↦ (embPos_finite_of_mod8 hn8 i).to_subtype
  have : Finite (Σ i : Fin 2, EmbPos n i) := Finite.instSigma
  exact Quotient.finite (EmbPosEquiv n)

private lemma classNumber_quadratic_congr {a b : ℚ} (h : a = b)
    [Fact (∀ r : ℚ, r ^ 2 ≠ a + 0 * r)] [Fact (∀ r : ℚ, r ^ 2 ≠ b + 0 * r)] :
    NumberField.classNumber (QuadraticAlgebra ℚ a 0) =
      NumberField.classNumber (QuadraticAlgebra ℚ b 0) := by
  subst h; congr!

private lemma natCard_X_eq_classNumber {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    Nat.card (X n) = NumberField.classNumber (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) := by
  have : Finite (X n) := X_finite hn8
  let f : (i : Fin 2) → EmbPos n i → X n := fun i q ↦ Quotient.mk (EmbPosEquiv n) ⟨i, q⟩
  let X0 : Set (X n) := Set.range (f 0)
  let X1 : Set (X n) := Set.range (f 1)
  have hdisj : Disjoint X0 X1 := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨q0, rfl⟩, ⟨q1, hq⟩⟩
    have := (Quotient.eq (r := EmbPosEquiv n)).mp hq
    exact absurd this.1.symm Fin.zero_ne_one
  have huniv : X0 ∪ X1 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    induction x using Quotient.ind with
    | _ a =>
      rcases a with ⟨i, q⟩
      fin_cases i
      · left; exact ⟨q, rfl⟩
      · right; exact ⟨q, rfl⟩
  have hcard_sum : Nat.card (X n) = X0.ncard + X1.ncard := by
    rw [← Set.ncard_univ (α := X n), ← huniv, Set.ncard_union_eq hdisj
      (Set.toFinite X0) (Set.toFinite X1)]
  have hX1_card : X1.ncard = (EmbPos n 1).ncard := by
    have hinj : Function.Injective (f 1) := by
      rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
      have heq := (Quotient.eq (r := EmbPosEquiv n)).mp h
      obtain ⟨_, u, hu, hnu, hconj⟩ := heq
      rcases R2_unit_eq_pm_one hu hnu with rfl | rfl <;>
        · simp only [one_mul, mul_one, star_one, neg_mul, mul_neg, star_neg, neg_neg] at hconj
          exact Subtype.ext hconj
    have : Finite (EmbPos n 1) := (embPos1_ncard hn8).1.to_subtype
    have h1 : X1 = Set.range (f 1) := rfl
    rw [h1, Set.ncard_range_of_injective hinj, ← Set.ncard_univ (α := EmbPos n 1)]
    exact Set.ncard_congr (fun x _ ↦ x.1) (fun x _ ↦ x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩)
  have heq_cls := e1_div_six_add_e2_div_two hn_sq hn8 (isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
  have he1 := (embPos0_ncard hn8).2
  have he2 := (embPos1_ncard hn8).2
  by_cases hn3 : n = 3
  · subst hn3
    have hr3_3 : TauTrack.HurwitzQuaternions.LatticeShells.r3 3 = 8 := by
      rw [TauTrack.HurwitzQuaternions.LatticeShells.r3]
      let g3 : (Fin 3 → Bool) → (Fin 3 → ℤ) :=
        fun s i ↦ if s i then (1 : ℤ) else -1
      have hginj : Function.Injective g3 := by
        intro s₁ s₂ h
        ext i
        have hi := congrFun h i
        by_cases h1 : s₁ i <;> by_cases h2 : s₂ i <;> simp_all [g3]
      have hsub : TauTrack.HurwitzQuaternions.LatticeShells.shell 3 = Finset.univ.image g3 := by
        ext k
        rw [TauTrack.HurwitzQuaternions.LatticeShells.shell, Finset.mem_filter, Finset.mem_image]
        constructor
        · intro ⟨_, hk_norm⟩
          rw [TauTrack.HurwitzQuaternions.LatticeShells.normSq] at hk_norm
          have hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 3 := by
            have hz : ((∑ i : Fin 3, (k i).natAbs ^ 2 : ℕ) : ℤ) = 3 := by exact_mod_cast hk_norm
            simpa [Fin.sum_univ_three, sq_abs] using hz
          have h3sq_1 : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 3 → x = 1 ∨ x = -1 := by
            intro x y z h
            have hx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg y, sq_nonneg z],
              by nlinarith [sq_nonneg y, sq_nonneg z]⟩
            have hy : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith [sq_nonneg x, sq_nonneg z],
              by nlinarith [sq_nonneg x, sq_nonneg z]⟩
            have hz' : -1 ≤ z ∧ z ≤ 1 := ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
              by nlinarith [sq_nonneg x, sq_nonneg y]⟩
            rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl
            · right; rfl
            · rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl <;>
              rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl <;>
              norm_num at h
            · left; rfl
          have h1 : ∀ i : Fin 3, k i = 1 ∨ k i = -1 := fun i ↦ by
            fin_cases i
            · exact h3sq_1 (k 0) (k 1) (k 2) hsq
            · exact h3sq_1 (k 1) (k 0) (k 2) (by linarith)
            · exact h3sq_1 (k 2) (k 0) (k 1) (by linarith)
          refine ⟨fun i ↦ decide (k i = 1), Finset.mem_univ _, funext fun i ↦ ?_⟩
          rcases h1 i with hi | hi <;> simp [g3, hi]
        · rintro ⟨s, _, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [TauTrack.HurwitzQuaternions.LatticeShells.box, Fintype.mem_piFinset]
            intro i
            rw [Finset.mem_Icc]
            have hsqrt : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt.mpr (by norm_num)
            by_cases hs : s i <;> simp [g3, hs] <;> omega
          · have hsq1 : ∀ i : Fin 3, (g3 s i).natAbs ^ 2 = 1 := fun i ↦ by
              by_cases hs : s i <;> simp [g3, hs]
            rw [TauTrack.HurwitzQuaternions.LatticeShells.normSq]
            simp [hsq1]
      rw [hsub, Finset.card_image_of_injective _ hginj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hr3_eq := r3_eq_four_mul_e1_add_three_e2 hn8
    have he1_val : e1 3 = 2 := by omega
    have he2_val : e2 3 = 0 := by omega
    have h0_1 : (EmbPos 3 0).ncard = 1 := by omega
    have h1_0 : (EmbPos 3 1).ncard = 0 := by omega
    have hX1_0 : X1.ncard = 0 := by rw [hX1_card, h1_0]
    have hX0_1 : X0.ncard = 1 := by
      obtain ⟨q0, hq0⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (EmbPos 3 0).ncard ≠ 0)
      have hsub : X0 ⊆ {f 0 ⟨q0, hq0⟩} := by
        rintro x ⟨⟨q, hq⟩, rfl⟩
        have hqq0 : q = q0 := by
          by_contra hne
          have h2 : 2 ≤ (EmbPos 3 0).ncard := by
            have hfin := (embPos0_ncard hn8).1
            have : ({q, q0} : Set B2) ⊆ EmbPos 3 0 := by
              rintro y (rfl | rfl) <;> assumption
            have := Set.ncard_le_ncard this hfin
            rw [Set.ncard_pair hne] at this
            exact this
          omega
        subst hqq0; rfl
      have hne : X0.Nonempty := ⟨f 0 ⟨q0, hq0⟩, ⟨⟨q0, hq0⟩, rfl⟩⟩
      have hle : X0.ncard ≤ 1 := by
        simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
      have hge : 1 ≤ X0.ncard := hne.ncard_pos
      omega
    have hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
    let : NeZero (-(3 : ℤ)).natAbs := ⟨by decide⟩
    let : Fact (¬ IsSquare ((-(3 : ℤ) : ℤ) : ℚ)) := ⟨by
      convert ‹Fact (¬ IsSquare (-(3 : ℤ) : ℚ))›.elim using 2
      push_cast; rfl⟩
    have hcnf := classNumber_div_card_units_eq_rK_zero (by omega : -(3 : ℤ) < 0) hD3
    have hcard_u : Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(3 : ℤ) : ℤ) : ℚ) 0))ˣ = 6 := by
      rw [card_units_O_D (by omega : -(3 : ℤ) < 0) hD3]; simp
    have hcls_c : (NumberField.classNumber (QuadraticAlgebra ℚ ((-(3 : ℤ) : ℤ) : ℚ) 0) : ℂ) = 1 := by
      have heq_c : (e1 3 : ℂ) / 6 + (e2 3 : ℂ) / 2 = 2 * thetaKConstTerm hD3 := by
        convert heq_cls
      dsimp only [thetaKConstTerm] at heq_c
      rw [he1_val, he2_val, ← hcnf, hcard_u] at heq_c
      norm_num at heq_c
      linear_combination -3 * heq_c
    have hcls_nat : NumberField.classNumber (QuadraticAlgebra ℚ ((-(3 : ℤ) : ℤ) : ℚ) 0) = 1 := by
      exact_mod_cast hcls_c
    rw [hcard_sum, hX0_1, hX1_0]
    exact ((classNumber_quadratic_congr (by push_cast; rfl)).symm.trans hcls_nat).symm
  · have hfree : ∀ q ∈ EmbPos n 0, omR1 * q * star omR1 ≠ q := by
      intro q hq heq
      have hD_neg : -(n : ℤ) < 0 := by omega
      have hsq_eq : omR1 * sqD (-(n : ℤ)) q * star omR1 = sqD (-(n : ℤ)) q := by
        have h1 : sqD (-(n : ℤ)) (omR1 * q * star omR1) = omR1 * sqD (-(n : ℤ)) q * star omR1 := by
          simp only [sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have hc : omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star omR1 =
              (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have hustar : omR1 * star omR1 = 1 := by
              have := mul_star_eq_nrd omR1; rw [omR1_nrd] at this; exact this
            have hcomm : (((-(n : ℤ) : ℤ) : ℚ) : B2) * omR1 =
                omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
              ext <;> simp <;> ring
            calc omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star omR1
                = (((-(n : ℤ) : ℤ) : ℚ) : B2) * omR1 * star omR1 := by rw [← hcomm]
              _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) * (omR1 * star omR1) := mul_assoc _ _ _
              _ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by rw [hustar, mul_one]
          rw [hc]
        rw [← h1, heq]
      have him_eq : (sqD (-(n : ℤ)) q).imI = (sqD (-(n : ℤ)) q).imJ := by
        have := congrArg QuaternionAlgebra.imI hsq_eq
        have hconj_om : (omR1 * sqD (-(n : ℤ)) q * star omR1).imI = (sqD (-(n : ℤ)) q).imJ := by
          rw [omR1, ofCoord_R1]
          simp [sqD]
          ring
        rw [hconj_om] at this; exact this.symm
      have him_eq2 : (sqD (-(n : ℤ)) q).imJ = (sqD (-(n : ℤ)) q).imK := by
        have := congrArg QuaternionAlgebra.imJ hsq_eq
        have hconj_omJ : (omR1 * sqD (-(n : ℤ)) q * star omR1).imJ = (sqD (-(n : ℤ)) q).imK := by
          rw [omR1, ofCoord_R1]
          simp [sqD]
          ring
        rw [hconj_omJ] at this; exact this.symm
      obtain ⟨x, hx⟩ := hq.1.1
      have hk : (sqD (-(n : ℤ)) q).imK = ((x 1 : ℤ) : ℚ) := by
        rw [← hx, sqD, ofCoord_R1]; simp; ring
      have hnrd := nrd_sqD hD_neg hq.1
      have hre := sqD_re hD_neg hq.1
      have h3sq : 3 * ((x 1 : ℤ) : ℚ) ^ 2 = (n : ℚ) := by
        have h1 : nrd (sqD (-(n : ℤ)) q) = (sqD (-(n : ℤ)) q).imI ^ 2 +
            (sqD (-(n : ℤ)) q).imJ ^ 2 + (sqD (-(n : ℤ)) q).imK ^ 2 := by
          simp [nrd, hre]
        rw [him_eq, him_eq2, hk] at h1
        rw [h1] at hnrd
        push_cast at hnrd ⊢; linarith
      have h3sq_nat : 3 * (x 1).natAbs ^ 2 = n := by
        have h3z : 3 * x 1 ^ 2 = (n : ℤ) := by exact_mod_cast h3sq
        zify; simpa [sq_abs] using h3z
      have hsq_dvd : (x 1).natAbs * (x 1).natAbs ∣ n := ⟨3, by nlinarith⟩
      have hx1_1 : (x 1).natAbs = 1 := by
        by_contra h1
        exact Nat.isUnit_iff.not.mpr h1 (hn_sq (x 1).natAbs hsq_dvd)
      rw [hx1_1] at h3sq_nat
      omega
    have hX0_card : 3 * X0.ncard = (EmbPos n 0).ncard := by
      have hfree2 : ∀ q ∈ EmbPos n 0, (omR1 * omR1) * q * star (omR1 * omR1) ≠ q := by
        intro q hq heq
        apply hfree q hq
        have hustar : omR1 * star omR1 = 1 := by
          have := mul_star_eq_nrd omR1; rw [omR1_nrd] at this; exact this
        have hstar_om : star omR1 = omR1 * omR1 := by
          calc star omR1 = (omR1 * omR1 * omR1) * star omR1 := by rw [omR1_cube, one_mul]
            _ = omR1 * omR1 * (omR1 * star omR1) := by simp only [mul_assoc]
            _ = omR1 * omR1 := by rw [hustar, mul_one]
        have heq' : star omR1 * q * omR1 = q := by
          rw [← hstar_om, star_star] at heq
          exact heq
        calc omR1 * q * star omR1 = omR1 * (star omR1 * q * omR1) * star omR1 := by rw [heq']
          _ = (omR1 * star omR1) * q * (omR1 * star omR1) := by simp only [mul_assoc]
          _ = q := by rw [hustar, one_mul, mul_one]
      let g : X n × Fin 3 → B2 := fun ⟨x, k⟩ ↦
        let qx := (Quotient.out x).2.1
        match k with
        | 0 => qx
        | 1 => omR1 * qx * star omR1
        | 2 => (omR1 * omR1) * qx * star (omR1 * omR1)
      have hq_out : ∀ x ∈ X0, (Quotient.out x).1 = 0 := by
        rintro x ⟨q₀, rfl⟩
        exact ((Quotient.eq (r := EmbPosEquiv n)).mp (Quotient.out_eq (f 0 q₀))).1
      have hqx_mem : ∀ x ∈ X0, (Quotient.out x).2.1 ∈ EmbPos n 0 := by
        intro x hx
        have h0 := hq_out x hx
        cases h_out : Quotient.out x with
        | mk fst snd =>
          rw [h_out] at h0; dsimp only at h0; subst h0; exact snd.2
      have hg_mem : ∀ x ∈ X0, ∀ k : Fin 3, g (x, k) ∈ EmbPos n 0 := by
        rintro x hx k
        have hqx := hqx_mem x hx
        fin_cases k
        · exact hqx
        · exact unit_mul_embPos_mem hqx omR1_mem omR1_nrd
        · exact unit_mul_embPos_mem hqx (R1.mul_mem omR1_mem omR1_mem)
            (by rw [nrd_mul_B2', omR1_nrd, mul_one])
      have hg_mk : ∀ (x : X n) (hx : x ∈ X0) (k : Fin 3),
          Quotient.mk (EmbPosEquiv n) ⟨0, g (x, k), hg_mem x hx k⟩ = x := by
        intro x hx k
        have hq_eq : x = Quotient.mk (EmbPosEquiv n) (Quotient.out x) := (Quotient.out_eq x).symm
        conv_rhs => rw [hq_eq]
        apply Quotient.sound
        refine ⟨(hq_out x hx).symm, ?_⟩
        fin_cases k
        · exact ⟨1, (ord 0).one_mem, by simp [nrd], by simp [g]⟩
        · refine ⟨omR1 * omR1, R1.mul_mem omR1_mem omR1_mem,
            by rw [nrd_mul_B2', omR1_nrd, mul_one], ?_⟩
          dsimp only [g]
          have hstar3 : star omR1 * star (omR1 * omR1) = 1 := by
            rw [← star_mul, omR1_cube, star_one]
          calc (omR1 * omR1) * (omR1 * (Quotient.out x).2.1 * star omR1) * star (omR1 * omR1)
              = (omR1 * omR1 * omR1) * (Quotient.out x).2.1 *
                  (star omR1 * star (omR1 * omR1)) := by simp only [mul_assoc]
            _ = (Quotient.out x).2.1 := by rw [omR1_cube, hstar3, one_mul, mul_one]
        · refine ⟨omR1, omR1_mem, omR1_nrd, ?_⟩
          dsimp only [g]
          have hstar3 : star (omR1 * omR1) * star omR1 = 1 := by
            rw [← star_mul, ← mul_assoc, omR1_cube, star_one]
          calc omR1 * ((omR1 * omR1) * (Quotient.out x).2.1 * star (omR1 * omR1)) * star omR1
              = (omR1 * omR1 * omR1) * (Quotient.out x).2.1 *
                  (star (omR1 * omR1) * star omR1) := by simp only [mul_assoc]
            _ = (Quotient.out x).2.1 := by rw [omR1_cube, hstar3, one_mul, mul_one]
      have hnc : (X0 ×ˢ (Set.univ : Set (Fin 3))).ncard = (EmbPos n 0).ncard := by
        refine Set.ncard_congr (fun p _ ↦ g p) ?_ ?_ ?_
        · rintro ⟨x, k⟩ ⟨hx, _⟩; exact hg_mem x hx k
        · rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩ hge
          have hx12 : x₁ = x₂ := by
            have h1 := hg_mk x₁ hx₁ k₁
            have h2 := hg_mk x₂ hx₂ k₂
            rw [← h1, ← h2]
            congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hge))
          subst hx12
          have hqx := hqx_mem x₁ hx₁
          have h12 : ∀ q ∈ EmbPos n 0, omR1 * q * star omR1 = (omR1 * omR1) * q * star (omR1 * omR1) →
              False := by
            intro q hq heq
            apply hfree q hq
            have hstaru : star omR1 * omR1 = 1 := by
              have := mul_star_eq_nrd (star omR1); rw [nrd_star_B2, omR1_nrd, star_star] at this
              exact this
            have lhs_eq : star omR1 * ((omR1 * omR1) * q * star (omR1 * omR1)) * omR1 =
                omR1 * q * star omR1 := by
              rw [star_mul]
              calc star omR1 * (omR1 * omR1 * q * (star omR1 * star omR1)) * omR1
                  = (star omR1 * omR1) * (omR1 * q * star omR1) * (star omR1 * omR1) := by
                    simp only [mul_assoc]
                _ = omR1 * q * star omR1 := by rw [hstaru, one_mul, mul_one]
            calc omR1 * q * star omR1
                = star omR1 * ((omR1 * omR1) * q * star (omR1 * omR1)) * omR1 := lhs_eq.symm
              _ = star omR1 * (omR1 * q * star omR1) * omR1 := by rw [← heq]
              _ = (star omR1 * omR1) * q * (star omR1 * omR1) := by simp only [mul_assoc]
              _ = q := by rw [hstaru, one_mul, mul_one]
          fin_cases k₁ <;> fin_cases k₂
          · rfl
          · exact absurd hge.symm (hfree _ hqx)
          · exact absurd hge.symm (hfree2 _ hqx)
          · exact absurd hge (hfree _ hqx)
          · rfl
          · exact absurd hge (h12 _ hqx)
          · exact absurd hge (hfree2 _ hqx)
          · exact absurd hge.symm (h12 _ hqx)
          · rfl
        · intro q hq
          let x : X n := f 0 ⟨q, hq⟩
          have hx : x ∈ X0 := ⟨⟨q, hq⟩, rfl⟩
          have heq := (Quotient.eq (r := EmbPosEquiv n)).mp (Quotient.out_eq x)
          obtain ⟨hi0, u, hu, hnu, hconj⟩ := heq
          have hi0' : (Quotient.out x).1 = 0 := hq_out x hx
          rw [hi0'] at hu
          rcases R1_unit_eq hu hnu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨(x, 0), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 0), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 1), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 1), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 2), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
          · exact ⟨(x, 2), ⟨hx, Set.mem_univ _⟩, by simpa [g] using hconj⟩
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin] at hnc
      linarith
    have hDn : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
    let : NeZero (-(n : ℤ)).natAbs := ⟨by omega⟩
    let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨by
      convert ‹Fact (¬ IsSquare (-(n : ℤ) : ℚ))›.elim using 2
      push_cast; rfl⟩
    have hcnf := classNumber_div_card_units_eq_rK_zero (by omega : -(n : ℤ) < 0) hDn
    have hcard_u : Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))ˣ = 2 := by
      rw [card_units_O_D (by omega : -(n : ℤ) < 0) hDn]; split_ifs <;> omega
    have hcls : (NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) : ℂ) =
        (Nat.card (X n) : ℂ) := by
      have heq_c : (e1 n : ℂ) / 6 + (e2 n : ℂ) / 2 = 2 * thetaKConstTerm hDn := by
        convert heq_cls
      dsimp only [thetaKConstTerm] at heq_c
      rw [← hcnf, hcard_u] at heq_c
      norm_num at heq_c
      have he1_c : (e1 n : ℂ) = 2 * ((EmbPos n 0).ncard : ℂ) := by exact_mod_cast he1.symm
      have he2_c : (e2 n : ℂ) = 2 * ((EmbPos n 1).ncard : ℂ) := by exact_mod_cast he2.symm
      have hcard_c : (Nat.card (X n) : ℂ) = (X0.ncard : ℂ) + (X1.ncard : ℂ) := by
        exact_mod_cast hcard_sum
      have hX0_c : 3 * (X0.ncard : ℂ) = ((EmbPos n 0).ncard : ℂ) := by exact_mod_cast hX0_card
      have hX1_c : (X1.ncard : ℂ) = ((EmbPos n 1).ncard : ℂ) := by exact_mod_cast hX1_card
      linear_combination -heq_c - hcard_c + (1 / 6 : ℂ) * he1_c + (1 / 2 : ℂ) * he2_c -
        (1 / 3 : ℂ) * hX0_c - hX1_c
    have hcls_nat : NumberField.classNumber (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0) =
        Nat.card (X n) := by exact_mod_cast hcls
    exact hcls_nat.symm.trans (classNumber_quadratic_congr (by push_cast; rfl)).symm

private lemma four_zsmul_mem_ord (i : Fin 2) {q : B2} (hq : q ∈ hurwitz) :
    (4 : ℤ) • q ∈ ord i := by
  fin_cases i
  · exact four_zsmul_mem_bimod 0 0 hq
  · exact four_zsmul_mem_bimod 1 1 hq

private lemma star_mem_ord {i : Fin 2} {q : B2} (hq : q ∈ ord i) : star q ∈ ord i := by
  fin_cases i
  · exact star_mem_R1_pub hq
  · exact star_mem_R2_pub hq

private lemma star_mem_bimod {i j : Fin 2} {q : B2} (hq : q ∈ bimod i j) :
    star q ∈ bimod j i := by
  fin_cases i <;> fin_cases j <;> dsimp [bimod] at hq ⊢
  · exact star_mem_R1_pub hq
  · rcases hq with ⟨x, hx, rfl⟩; simpa using hx
  · exact ⟨q, hq, rfl⟩
  · exact star_mem_R2_pub hq

private lemma R1_nrd_ne_five {q : B2} (hq : q ∈ R1) : nrd q ≠ 5 := by
  obtain ⟨x, rfl⟩ := hq
  intro h5
  have hn : (2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 = 20 := by
    have hq5 : nrd (ofCoord basisR1 x) = 5 := h5
    rw [ofCoord_R1] at hq5
    have hq5' : ((x 0 : ℚ) - (x 1 : ℚ) / 2) ^ 2 + ((x 1 : ℚ) / 2 + 4 * x 2) ^ 2 +
        ((x 1 : ℚ) / 2 + 4 * x 3) ^ 2 + ((x 1 : ℚ) / 2) ^ 2 = 5 := by
      simpa [nrd] using hq5
    exact_mod_cast (by push_cast; linear_combination 4 * hq5' :
      (((2 * x 0 - x 1) ^ 2 + (x 1 + 8 * x 2) ^ 2 + (x 1 + 8 * x 3) ^ 2 + x 1 ^ 2 : ℤ) : ℚ) = 20)
  have hx1_le : -4 ≤ x 1 ∧ x 1 ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1 + 8 * x 2), sq_nonneg (x 1 + 8 * x 3)]
  rcases (by omega : x 1 = -4 ∨ x 1 = -3 ∨ x 1 = -2 ∨ x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 ∨ x 1 = 3 ∨ x 1 = 4) with
    h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hn
  · have h2 : (-4 + 8 * x 2) ^ 2 ≥ 16 := by
      have : -4 + 8 * x 2 ≥ 4 ∨ -4 + 8 * x 2 ≤ -4 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (-4 + 8 * x 3) ^ 2 ≥ 16 := by
      have : -4 + 8 * x 3 ≥ 4 ∨ -4 + 8 * x 3 ≤ -4 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - -4)]
  · have h2 : (-3 + 8 * x 2) ^ 2 ≥ 9 := by
      have : -3 + 8 * x 2 ≥ 3 ∨ -3 + 8 * x 2 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (-3 + 8 * x 3) ^ 2 ≥ 9 := by
      have : -3 + 8 * x 3 ≥ 3 ∨ -3 + 8 * x 3 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - -3)]
  · have h2 : (-2 + 8 * x 2) ^ 2 ≥ 4 := by
      have : -2 + 8 * x 2 ≥ 2 ∨ -2 + 8 * x 2 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (-2 + 8 * x 3) ^ 2 ≥ 4 := by
      have : -2 + 8 * x 3 ≥ 2 ∨ -2 + 8 * x 3 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h0 : (2 * x 0 - -2) ^ 2 ≤ 8 := by linarith
    have hx0 : -2 ≤ x 0 ∧ x 0 ≤ 0 := by constructor <;> nlinarith
    rcases (by omega : x 0 = -2 ∨ x 0 = -1 ∨ x 0 = 0) with h0' | h0' | h0' <;> rw [h0'] at hn
    · have : (-2 + 8 * x 2) ^ 2 + (-2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (-2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (-2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ -2 + 8 * x 3 ∧ -2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (-2 + 8 * x 3) <;> norm_num at h8
    · have : (-2 + 8 * x 2) ^ 2 + (-2 + 8 * x 3) ^ 2 = 16 := by linarith
      have : (-2 + 8 * x 2) ^ 2 ≤ 12 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h12 : (-2 + 8 * x 3) ^ 2 = 12 := by linarith
      have hb : -3 ≤ -2 + 8 * x 3 ∧ -2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (-2 + 8 * x 3) <;> norm_num at h12
    · have : (-2 + 8 * x 2) ^ 2 + (-2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (-2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (-2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ -2 + 8 * x 3 ∧ -2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (-2 + 8 * x 3) <;> norm_num at h8
  · have h2 : (-1 + 8 * x 2) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - -1), sq_nonneg (-1 + 8 * x 3)]
    have h3 : (-1 + 8 * x 3) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - -1), sq_nonneg (-1 + 8 * x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [hx2, hx3] at hn
    have h17 : (2 * x 0 - -1) ^ 2 = 17 := by linarith
    have hb : -4 ≤ 2 * x 0 - -1 ∧ 2 * x 0 - -1 ≤ 4 := by constructor <;> nlinarith
    rcases hb with ⟨_, _⟩; interval_cases (2 * x 0 - -1) <;> norm_num at h17
  · have h2 : (8 * x 2) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 0), sq_nonneg (0 + 8 * x 3)]
    have h3 : (8 * x 3) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 0), sq_nonneg (0 + 8 * x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [hx2, hx3] at hn
    have hx0 : -2 ≤ x 0 ∧ x 0 ≤ 2 := by constructor <;> nlinarith
    rcases (by omega : x 0 = -2 ∨ x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) with
      h0' | h0' | h0' | h0' | h0' <;> rw [h0'] at hn <;> norm_num at hn
  · have h2 : (1 + 8 * x 2) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 1), sq_nonneg (1 + 8 * x 3)]
    have h3 : (1 + 8 * x 3) ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * x 0 - 1), sq_nonneg (1 + 8 * x 2)]
    have hx2 : x 2 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    rw [hx2, hx3] at hn
    have h17 : (2 * x 0 - 1) ^ 2 = 17 := by linarith
    have hb : -4 ≤ 2 * x 0 - 1 ∧ 2 * x 0 - 1 ≤ 4 := by constructor <;> nlinarith
    rcases hb with ⟨_, _⟩; interval_cases (2 * x 0 - 1) <;> norm_num at h17
  · have h2 : (2 + 8 * x 2) ^ 2 ≥ 4 := by
      have : 2 + 8 * x 2 ≥ 2 ∨ 2 + 8 * x 2 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (2 + 8 * x 3) ^ 2 ≥ 4 := by
      have : 2 + 8 * x 3 ≥ 2 ∨ 2 + 8 * x 3 ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have h0 : (2 * x 0 - 2) ^ 2 ≤ 8 := by linarith
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 2 := by constructor <;> nlinarith
    rcases (by omega : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) with h0' | h0' | h0' <;> rw [h0'] at hn
    · have : (2 + 8 * x 2) ^ 2 + (2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ 2 + 8 * x 3 ∧ 2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (2 + 8 * x 3) <;> norm_num at h8
    · have : (2 + 8 * x 2) ^ 2 + (2 + 8 * x 3) ^ 2 = 16 := by linarith
      have : (2 + 8 * x 2) ^ 2 ≤ 12 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h12 : (2 + 8 * x 3) ^ 2 = 12 := by linarith
      have hb : -3 ≤ 2 + 8 * x 3 ∧ 2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (2 + 8 * x 3) <;> norm_num at h12
    · have : (2 + 8 * x 2) ^ 2 + (2 + 8 * x 3) ^ 2 = 12 := by linarith
      have : (2 + 8 * x 2) ^ 2 ≤ 8 := by linarith
      have : x 2 = 0 := by nlinarith
      rw [‹x 2 = 0›] at hn
      have h8 : (2 + 8 * x 3) ^ 2 = 8 := by linarith
      have hb : -3 ≤ 2 + 8 * x 3 ∧ 2 + 8 * x 3 ≤ 3 := by constructor <;> nlinarith
      rcases hb with ⟨_, _⟩; interval_cases (2 + 8 * x 3) <;> norm_num at h8
  · have h2 : (3 + 8 * x 2) ^ 2 ≥ 9 := by
      have : 3 + 8 * x 2 ≥ 3 ∨ 3 + 8 * x 2 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    have h3 : (3 + 8 * x 3) ^ 2 ≥ 9 := by
      have : 3 + 8 * x 3 ≥ 3 ∨ 3 + 8 * x 3 ≤ -3 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - 3)]
  · have h2 : (4 + 8 * x 2) ^ 2 ≥ 16 := by
      have : 4 + 8 * x 2 ≥ 4 ∨ 4 + 8 * x 2 ≤ -4 := by omega
      rcases this with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * x 0 - 4), sq_nonneg (4 + 8 * x 3)]

private lemma zsmul_one_B2 (k : ℤ) : (k : ℤ) • (1 : B2) = ⟨(k : ℚ), 0, 0, 0⟩ := by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul, mul_one, mul_zero]

private lemma rat_smul_one_B2 (r : ℚ) : r • (1 : B2) = ⟨r, 0, 0, 0⟩ := by
  ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul, mul_one, mul_zero]

private lemma coe_mul_OK {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K) :
    ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := rfl

private lemma coe_add_OK {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K) :
    ((a + b : 𝓞 K) : K) = (a : K) + (b : K) := rfl

private lemma gConj_mem_I12 : gConj ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1]
  refine ⟨gConj_mem_hurwitz, ?_⟩
  have h5 : star gConj * gConj = (5 : ℤ) • (1 : B2) := by
    rw [zsmul_one_B2]; ext <;> simp [gConj]; norm_num
  rw [h5]
  exact R1.smul_mem R1.one_mem 5

private lemma bimod_mul_hurwitz_one (i j : Fin 2) :
    ∃ S : Finset (B2 × B2), (∀ p ∈ S, p.1 ∈ bimod i j ∧ p.2 ∈ hurwitz) ∧
      ∑ p ∈ S, p.1 * p.2 = 1 := by
  classical
  have h4_mem : (4 : ℤ) • (1 : B2) ∈ bimod i j := four_zsmul_mem_bimod i j hurwitz.one_mem
  fin_cases i <;> fin_cases j
  · refine ⟨{(1, 1)}, fun p hp ↦ ?_, by simp⟩
    simp only [Finset.mem_singleton] at hp; subst hp
    exact ⟨R1.one_mem, hurwitz.one_mem⟩
  · refine ⟨{(star gConj, (-3 : ℤ) • gConj), ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2))}, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨⟨gConj, gConj_mem_I12, rfl⟩, hurwitz.smul_mem gConj_mem_hurwitz _⟩
      · exact ⟨h4_mem, hurwitz.smul_mem hurwitz.one_mem 4⟩
    · have hne : (star gConj, (-3 : ℤ) • gConj) ≠ ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2)) := fun h ↦ by
        have := congrArg (fun p : B2 × B2 ↦ p.1.imK) h
        rw [zsmul_one_B2] at this
        simp [gConj] at this
      rw [Finset.sum_pair hne, zsmul_one_B2, ← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp [gConj] <;> norm_num
  · refine ⟨{(gConj, (-3 : ℤ) • star gConj), ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2))}, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨gConj_mem_I12, hurwitz.smul_mem (star_mem_hurwitz gConj_mem_hurwitz) _⟩
      · exact ⟨h4_mem, hurwitz.smul_mem hurwitz.one_mem 4⟩
    · have hne : (gConj, (-3 : ℤ) • star gConj) ≠ ((4 : ℤ) • (1 : B2), (4 : ℤ) • (1 : B2)) := fun h ↦ by
        have := congrArg (fun p : B2 × B2 ↦ p.1.imK) h
        rw [zsmul_one_B2] at this
        simp [gConj] at this
      rw [Finset.sum_pair hne, zsmul_one_B2, ← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp [gConj] <;> norm_num
  · refine ⟨{(1, 1)}, fun p hp ↦ ?_, by simp⟩
    simp only [Finset.mem_singleton] at hp; subst hp
    exact ⟨R2.one_mem, hurwitz.one_mem⟩

private lemma left_mul_bimod_mem_ord {i j : Fin 2} {w : B2} (hw_hur : w ∈ hurwitz)
    (hw_bimod : ∀ c ∈ bimod j i, w * c ∈ bimod j i) : w ∈ ord j := by
  fin_cases i <;> fin_cases j
  · simpa [ord, bimod] using hw_bimod 1 R1.one_mem
  · have hwg : w * gConj ∈ I12 := hw_bimod gConj gConj_mem_I12
    rw [mem_I12_iff_star_mul_mem_R1] at hwg
    change w ∈ R2
    rw [mem_R2_iff_conj_mem_R1]
    exact ⟨hw_hur, by simpa [mul_assoc] using hwg.2⟩
  · have hwsg : w * star gConj ∈ bimod 0 1 := hw_bimod (star gConj) ⟨gConj, gConj_mem_I12, rfl⟩
    rcases hwsg with ⟨x, hx, hxeq⟩
    have hx_eq : x = gConj * star w := by
      have := congrArg star hxeq
      simpa [star_mul] using this
    change x ∈ I12 at hx
    rw [hx_eq, mem_I12_iff_star_mul_mem_R1] at hx
    have h5 : (5 : ℤ) • star w ∈ R1 := by
      have h5eq : star gConj * (gConj * star w) = (5 : ℤ) • star w := by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        ext <;> simp [gConj] <;> ring
      rw [← h5eq]; exact hx.2
    change w ∈ R1
    simpa using star_mem_R1_pub (show star w ∈ R1 from
      mem_ord_of_odd_zsmul (i := 0) ⟨2, by ring⟩ (star_mem_hurwitz hw_hur) h5)
  · simpa [ord, bimod] using hw_bimod 1 R2.one_mem

private lemma bimod_eq_mul_bimod_unique {i j₁ j₂ : Fin 2} {w : B2}
    (hw : ∀ b, b ∈ bimod j₁ i ↔ ∃ c ∈ bimod j₂ i, w * c = b) :
    j₁ = j₂ ∧ w ∈ ord j₂ ∧ nrd w = 1 := by
  obtain ⟨S₂, hS₂_mem, hS₂_sum⟩ := bimod_mul_hurwitz_one j₂ i
  have hw_hur : w ∈ hurwitz := by
    have h1 : w = ∑ p ∈ S₂, (w * p.1) * p.2 := by
      have : ∑ p ∈ S₂, w * p.1 * p.2 = w * ∑ p ∈ S₂, p.1 * p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [mul_assoc]
      rw [this, hS₂_sum, mul_one]
    rw [h1]
    refine hurwitz.sum_mem fun p hp ↦ ?_
    have hwp : w * p.1 ∈ bimod j₁ i := (hw _).mpr ⟨p.1, (hS₂_mem p hp).1, rfl⟩
    exact hurwitz.mul_mem (bimod_le_hurwitz j₁ i hwp) (hS₂_mem p hp).2
  obtain ⟨S₁, hS₁_mem, hS₁_sum⟩ := bimod_mul_hurwitz_one j₁ i
  have hwinv : ∃ h ∈ hurwitz, w * h = 1 := by
    choose c hc_mem hc_eq using fun p (hp : p ∈ S₁) ↦ (hw p.1).mp (hS₁_mem p hp).1
    refine ⟨∑ p ∈ S₁.attach, c p.1 p.2 * p.1.2,
      hurwitz.sum_mem fun p _ ↦ hurwitz.mul_mem
        (bimod_le_hurwitz j₂ i (hc_mem p.1 p.2)) (hS₁_mem p.1 p.2).2, ?_⟩
    rw [Finset.mul_sum]
    calc ∑ p ∈ S₁.attach, w * (c p.1 p.2 * p.1.2)
        = ∑ p ∈ S₁.attach, (w * c p.1 p.2) * p.1.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← mul_assoc]
      _ = ∑ p ∈ S₁.attach, p.1.1 * p.1.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [hc_eq p.1 p.2]
      _ = ∑ p ∈ S₁, p.1 * p.2 := Finset.sum_attach S₁ (fun p ↦ p.1 * p.2)
      _ = 1 := hS₁_sum
  obtain ⟨h, hh_hur, hwh⟩ := hwinv
  have hnw : nrd w = 1 := by
    have hprod : nrd w * nrd h = 1 := by rw [← nrd_mul_B2', hwh]; simp [nrd]
    obtain ⟨mw, hmw⟩ := hurwitz_nrd_nat hw_hur
    obtain ⟨mh, hmh⟩ := hurwitz_nrd_nat hh_hur
    have h1 : mw * mh = 1 := by
      have : ((mw * mh : ℕ) : ℚ) = 1 := by
        push_cast; rw [← hmw, ← hmh]; exact hprod
      exact_mod_cast this
    have hmw1 : mw = 1 := Nat.eq_one_of_mul_eq_one_right h1
    rw [hmw, hmw1]; norm_num
  have hj : j₁ = j₂ := by
    by_contra hne
    have hunit_I12 : ∃ u ∈ I12, nrd u = 1 := by
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> try exact absurd rfl hne
      · obtain ⟨c, hc, hcw⟩ := (hw 1).mp R1.one_mem
        exact ⟨c, hc, by
          have : nrd w * nrd c = 1 := by rw [← nrd_mul_B2', hcw]; simp [nrd]
          rw [hnw, one_mul] at this; exact this⟩
      · exact ⟨w, by simpa [bimod] using (hw (w * 1)).mpr ⟨1, R1.one_mem, rfl⟩, hnw⟩
      · rcases (hw (w * 1)).mpr ⟨1, R2.one_mem, rfl⟩ with ⟨x, hx, hxw⟩
        exact ⟨x, hx, by rw [← nrd_star_B2, hxw, mul_one, hnw]⟩
      · obtain ⟨c, hc, hcw⟩ := (hw 1).mp R2.one_mem
        rcases hc with ⟨x, hx, rfl⟩
        have hnc : nrd (star x) = 1 := by
          have : nrd w * nrd (star x) = 1 := by rw [← nrd_mul_B2', hcw]; simp [nrd]
          rw [hnw, one_mul] at this; exact this
        exact ⟨x, hx, by rwa [nrd_star_B2] at hnc⟩
    obtain ⟨u, hu, hnu⟩ := hunit_I12
    have hsg_u : star gConj * u ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hu).2
    have hn5 : nrd (star gConj * u) = 5 := by
      have h5 : nrd (star gConj) = 5 := by simp [nrd, gConj]; norm_num
      rw [nrd_mul_B2', h5, hnu, mul_one]
    exact R1_nrd_ne_five hsg_u hn5
  subst hj
  refine ⟨rfl, left_mul_bimod_mem_ord hw_hur fun c hc ↦ (hw (w * c)).mpr ⟨c, hc, rfl⟩, hnw⟩

private lemma R1_conj_imI_mod4 {y v : B2} (hy : y ∈ R1) (hv : v ∈ R1) (hvre : v.re = 0) :
    ∃ k : ℤ, (star y * v * y).imI - nrd y * v.imI = 4 * k := by
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hv
  have hz0 : z 1 = 2 * z 0 := by
    have hre : ((z 0 : ℚ) - (z 1 : ℚ) / 2) = 0 := by
      simpa [ofCoord_R1] using hvre
    have : (z 1 : ℚ) = 2 * z 0 := by linarith
    exact_mod_cast this
  let k : ℤ := -32 * c 3 ^ 2 * z 2 - 8 * c 3 ^ 2 * z 0 + 32 * c 2 * c 3 * z 3 +
    8 * c 2 * c 3 * z 0 + 4 * c 1 * c 3 * z 3 - 8 * c 1 * c 3 * z 2 +
    4 * c 1 * c 2 * z 3 + 2 * c 1 * c 2 * z 0 - c 1 ^ 2 * z 2 -
    2 * c 0 * c 3 * z 0 + c 0 * c 1 * z 3
  refine ⟨k, ?_⟩
  have hk_rat : (star (ofCoord basisR1 c) * ofCoord basisR1 z * ofCoord basisR1 c).imI -
      nrd (ofCoord basisR1 c) * (ofCoord basisR1 z).imI = ((4 * k : ℤ) : ℚ) := by
    rw [ofCoord_R1, ofCoord_R1]
    have hz0' : (z 1 : ℚ) = 2 * z 0 := by exact_mod_cast hz0
    simp only [k, nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    push_cast
    rw [hz0']
    ring
  push_cast at hk_rat ⊢
  exact hk_rat

private lemma R2_conj_imI_of_R1 {w : B2} (hw : w ∈ R2) (hwre : w.re = 0) :
    ∃ k : ℤ, (star gConj * w * gConj).imI - 5 * w.imI = 4 * k := by
  obtain ⟨z, rfl⟩ := hw
  have hz0 : z 1 = 2 * z 0 := by
    have hre : ((z 0 : ℚ) - (z 1 : ℚ) / 2) = 0 := by
      simpa [ofCoord_R2] using hwre
    have : (z 1 : ℚ) = 2 * z 0 := by linarith
    exact_mod_cast this
  refine ⟨3 * z 0 - 8 * z 2 + 4 * z 3, ?_⟩
  have hk_rat : (star gConj * ofCoord basisR2 z * gConj).imI -
      5 * (ofCoord basisR2 z).imI = ((4 * (3 * z 0 - 8 * z 2 + 4 * z 3) : ℤ) : ℚ) := by
    rw [ofCoord_R2]
    have hz0' : (z 1 : ℚ) = 2 * z 0 := by exact_mod_cast hz0
    simp only [gConj, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    push_cast
    rw [hz0']
    ring
  push_cast at hk_rat ⊢
  exact hk_rat

private lemma bimod_conj_imI_mod4 {n : ℕ} {i j : Fin 2} {y q : B2}
    (hy : y ∈ bimod i j) (hq : q ∈ Emb (-(n : ℤ)) i) :
    ∃ k : ℤ, (star y * sqD (-(n : ℤ)) q * y).imI -
      nrd y * (sqD (-(n : ℤ)) q).imI = 4 * k := by
  have hD_neg : -(n : ℤ) < 0 ∨ n = 0 := by omega
  have hv_re : (sqD (-(n : ℤ)) q).re = 0 := by
    rcases hD_neg with hlt | rfl
    · exact sqD_re hlt hq
    · have h0 := congrArg QuaternionAlgebra.re hq.2
      have hrt := hq.2
      have hre := congrArg QuaternionAlgebra.re (sqD_sq hq)
      -- Wait: if n = 0, q^2 = 0, sqD 0 q = 2q, (2q)^2 = 0 so (2q).re = 0 too!
      have hq2 := sqD_sq hq
      simp only [Nat.cast_zero, neg_zero, Int.cast_zero] at hq2 ⊢
      have hre_q := congrArg QuaternionAlgebra.re hrt
      have hi_q := congrArg QuaternionAlgebra.imI hrt
      have hj_q := congrArg QuaternionAlgebra.imJ hrt
      have hk_q := congrArg QuaternionAlgebra.imK hrt
      simp at hre_q hi_q hj_q hk_q
      have : q.re = 0 := by
        by_contra hre0
        have hi0 : q.imI = 0 := by
          have : 2 * q.re * q.imI = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre0)
        have hj0 : q.imJ = 0 := by
          have : 2 * q.re * q.imJ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre0)
        have hk0 : q.imK = 0 := by
          have : 2 * q.re * q.imK = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hre0)
        rw [hi0, hj0, hk0] at hre_q
        exact hre0 (by nlinarith)
      simp [sqD, this]
  have hv_ord : sqD (-(n : ℤ)) q ∈ ord i := by
    have h2q : (2 : ℤ) • q ∈ ord i := (ord i).smul_mem hq.1 2
    have hn_ord : ((n : ℤ) : B2) ∈ ord i := by
      have : ((n : ℤ) : B2) = algebraMap ℤ B2 (n : ℤ) := rfl
      rw [this]; exact (ord i).algebraMap_mem (n : ℤ)
    have heq : sqD (-(n : ℤ)) q = (2 : ℤ) • q + ((n : ℤ) : B2) := by
      simp only [sqD, Int.cast_neg, Int.cast_natCast]
      rw [← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp
    rw [heq]
    exact (ord i).add_mem h2q hn_ord
  have hw_ord : star y * sqD (-(n : ℤ)) q * y ∈ ord j := by
    have hord_eq : ∀ k : Fin 2, (ord k : Set B2) = bimod k k := fun k ↦ by fin_cases k <;> rfl
    change star y * sqD (-(n : ℤ)) q * y ∈ (ord j : Set B2)
    rw [hord_eq j]
    have hv_b : sqD (-(n : ℤ)) q ∈ bimod i i := by rw [← hord_eq i]; exact hv_ord
    exact bimod_mul_bimod_mem (bimod_mul_bimod_mem (star_mem_bimod hy) hv_b) hy
  have hw_re : (star y * sqD (-(n : ℤ)) q * y).re = 0 := by
    have hsq_re : ∀ v : B2, v.re = 0 → (star y * v * y).re = 0 := fun v hv ↦ by
      have hsv : star v = -v := by ext <;> simp [hv]
      have hsym : star (star y * v * y) = -(star y * v * y) := by
        simp [star_mul, hsv, mul_assoc]
      have hre := congrArg QuaternionAlgebra.re hsym
      simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hre; linarith
    exact hsq_re _ hv_re
  have h5g : gConj * star gConj = (5 : ℚ) • (1 : B2) := by
    rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
  have h5sg : star gConj * gConj = (5 : ℚ) • (1 : B2) := by
    rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
  have hn5 : nrd gConj = 5 := by simp [nrd, gConj]; norm_num
  have hnsg : nrd (star gConj) = 5 := by rw [nrd_star_B2, hn5]
  have him_int : ∀ {i₀ : Fin 2} {w : B2}, w ∈ ord i₀ → w.re = 0 → ∃ z : ℤ, w.imI = z := by
    intro i₀ w hw hwre
    fin_cases i₀
    · obtain ⟨x, rfl⟩ := hw; exact ⟨x 0 + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R1] using hwre
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [ofCoord_R1, hx1]; simp⟩
    · obtain ⟨x, rfl⟩ := hw; exact ⟨-(3 * x 0) + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R2] using hwre
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [ofCoord_R2, hx1]; simp; ring⟩
  obtain ⟨zv, hzv⟩ := him_int hv_ord hv_re
  obtain ⟨zw, hzw⟩ := him_int hw_ord hw_re
  obtain ⟨ny, hny⟩ := hurwitz_nrd_nat (bimod_le_hurwitz i j hy)
  set v := sqD (-(n : ℤ)) q
  set w := star y * v * y
  fin_cases i <;> fin_cases j
  · exact R1_conj_imI_mod4 hy hv_ord hv_re
  · rcases hy with ⟨b, hb, rfl⟩
    have hb_mem := mem_I12_iff_star_mul_mem_R1.mp hb
    set y₁ : B2 := star gConj * b
    have hy₁ : y₁ ∈ R1 := hb_mem.2
    have hsy₁ : star y₁ ∈ R1 := star_mem_R1_pub hy₁
    obtain ⟨k₁, hk₁⟩ := R1_conj_imI_mod4 hsy₁ hv_ord hv_re
    obtain ⟨k₂, hk₂⟩ := R2_conj_imI_of_R1 hw_ord hw_re
    have hsy₁_conj : star (star y₁) * v * star y₁ = star gConj * w * gConj := by
      simp only [y₁, w, star_star, star_mul, mul_assoc]
    have hn_y₁ : nrd (star y₁) = 5 * nrd (star b) := by
      rw [nrd_star_B2, nrd_mul_B2', hnsg, nrd_star_B2]
    rw [hsy₁_conj, hn_y₁] at hk₁
    have hdiff : 5 * (zw - (ny : ℤ) * zv) = 4 * (k₁ - k₂) := by
      have : ((5 * (zw - (ny : ℤ) * zv) : ℤ) : ℚ) = ((4 * (k₁ - k₂) : ℤ) : ℚ) := by
        push_cast; rw [← hzw, ← hzv, ← hny]; linarith
      exact_mod_cast this
    refine ⟨k₁ - k₂ - (zw - (ny : ℤ) * zv), ?_⟩
    have : w.imI - nrd (star b) * v.imI = ((zw - (ny : ℤ) * zv : ℤ) : ℚ) := by
      push_cast; rw [← hzw, ← hzv, ← hny]
    rw [this]; exact_mod_cast (by linarith : zw - (ny : ℤ) * zv = 4 * (k₁ - k₂ - (zw - (ny : ℤ) * zv)))
  · have hy_mem := mem_I12_iff_star_mul_mem_R1.mp hy
    set y₁ : B2 := star gConj * y
    set v₁ : B2 := star gConj * v * gConj
    have hv₁_ord : v₁ ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hv_ord).2
    have hv₁_re : v₁.re = 0 := by
      have hsv : star v = -v := by ext <;> simp [hv_re]
      have hsym : star v₁ = -v₁ := by simp [v₁, star_mul, hsv, mul_assoc]
      have hre := congrArg QuaternionAlgebra.re hsym
      simp at hre; linarith
    obtain ⟨k₁, hk₁⟩ := R1_conj_imI_mod4 hy_mem.2 hv₁_ord hv₁_re
    obtain ⟨k₂, hk₂⟩ := R2_conj_imI_of_R1 hv_ord hv_re
    have hconj_eq : star y₁ * v₁ * y₁ = (25 : ℤ) • w := by
      calc star y₁ * v₁ * y₁
          = star y * (gConj * star gConj) * v * (gConj * star gConj) * y := by
            simp only [y₁, v₁, star_mul, star_star, mul_assoc]
        _ = star y * ((5 : ℚ) • (1 : B2)) * v * ((5 : ℚ) • (1 : B2)) * y := by
            rw [h5g]
        _ = (25 : ℤ) • (star y * v * y) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
              smul_smul, ← Int.cast_smul_eq_zsmul ℚ]; norm_num
    have hn_y₁ : nrd y₁ = 5 * nrd y := by dsimp only [y₁]; rw [nrd_mul_B2', hnsg]
    rw [hconj_eq, hn_y₁] at hk₁
    have him25 : ((25 : ℤ) • w).imI = 25 * w.imI := by
      rw [← Int.cast_smul_eq_zsmul ℚ]; simp
    rw [him25] at hk₁
    have hdiff : 25 * (zw - (ny : ℤ) * zv) = 4 * (k₁ + 5 * (ny : ℤ) * k₂) := by
      have : ((25 * (zw - (ny : ℤ) * zv) : ℤ) : ℚ) = ((4 * (k₁ + 5 * (ny : ℤ) * k₂) : ℤ) : ℚ) := by
        push_cast; rw [← hzw, ← hzv, ← hny]
        linear_combination hk₁ + 5 * (nrd y) * hk₂
      exact_mod_cast this
    refine ⟨k₁ + 5 * (ny : ℤ) * k₂ - 6 * (zw - (ny : ℤ) * zv), ?_⟩
    have : w.imI - nrd y * v.imI = ((zw - (ny : ℤ) * zv : ℤ) : ℚ) := by
      push_cast; rw [← hzw, ← hzv, ← hny]
    rw [this]; exact_mod_cast (by linarith :
      zw - (ny : ℤ) * zv = 4 * (k₁ + 5 * (ny : ℤ) * k₂ - 6 * (zw - (ny : ℤ) * zv)))
  · set y₁ : B2 := star gConj * y * gConj
    set v₁ : B2 := star gConj * v * gConj
    have hy₁_ord : y₁ ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hy).2
    have hv₁_ord : v₁ ∈ R1 := (mem_R2_iff_conj_mem_R1.mp hv_ord).2
    have hv₁_re : v₁.re = 0 := by
      have hsv : star v = -v := by ext <;> simp [hv_re]
      have hsym : star v₁ = -v₁ := by simp [v₁, star_mul, hsv, mul_assoc]
      have hre := congrArg QuaternionAlgebra.re hsym
      simp at hre; linarith
    obtain ⟨k₁, hk₁⟩ := R1_conj_imI_mod4 hy₁_ord hv₁_ord hv₁_re
    obtain ⟨k₂, hk₂⟩ := R2_conj_imI_of_R1 hw_ord hw_re
    obtain ⟨k₃, hk₃⟩ := R2_conj_imI_of_R1 hv_ord hv_re
    have hconj_eq : star y₁ * v₁ * y₁ = (25 : ℤ) • (star gConj * w * gConj) := by
      calc star y₁ * v₁ * y₁
          = star gConj * star y * (gConj * star gConj) * v * (gConj * star gConj) * y * gConj := by
            simp only [y₁, v₁, star_mul, star_star, mul_assoc]
        _ = star gConj * star y * ((5 : ℚ) • (1 : B2)) * v * ((5 : ℚ) • (1 : B2)) * y * gConj := by
            rw [h5g]
        _ = (25 : ℤ) • (star gConj * w * gConj) := by
            simp only [w, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
              smul_smul, ← Int.cast_smul_eq_zsmul ℚ, mul_assoc]; norm_num
    have hn_y₁ : nrd y₁ = 25 * nrd y := by
      dsimp only [y₁]; rw [nrd_mul_B2', nrd_mul_B2', hnsg, hn5]; ring
    rw [hconj_eq, hn_y₁] at hk₁
    have him25 : ((25 : ℤ) • (star gConj * w * gConj)).imI = 25 * (star gConj * w * gConj).imI := by
      rw [← Int.cast_smul_eq_zsmul ℚ]; simp
    rw [him25] at hk₁
    have hdiff : 125 * (zw - (ny : ℤ) * zv) = 4 * (k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃) := by
      have : ((125 * (zw - (ny : ℤ) * zv) : ℤ) : ℚ) =
          ((4 * (k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃) : ℤ) : ℚ) := by
        push_cast; rw [← hzw, ← hzv, ← hny]
        linear_combination hk₁ - 25 * hk₂ + 25 * (nrd y) * hk₃
      exact_mod_cast this
    refine ⟨k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃ - 31 * (zw - (ny : ℤ) * zv), ?_⟩
    have : w.imI - nrd y * v.imI = ((zw - (ny : ℤ) * zv : ℤ) : ℚ) := by
      push_cast; rw [← hzw, ← hzv, ← hny]
    rw [this]; exact_mod_cast (by linarith :
      zw - (ny : ℤ) * zv = 4 * (k₁ - 25 * k₂ + 25 * (ny : ℤ) * k₃ - 31 * (zw - (ny : ℤ) * zv)))

private lemma smul_eq_mul_rat_B2 (r : ℚ) (q : B2) : r • q = ((r : ℚ) : B2) * q := by
  ext <;> simp

private lemma embPos_conj_of_bimod {n : ℕ} (hn8 : n % 8 = 3) {i j : Fin 2} {y q : B2}
    (hy : y ∈ bimod i j) (hny_odd : ∃ m : ℤ, nrd y = 2 * m + 1)
    (hq : q ∈ EmbPos n i)
    (hq'_ord : (nrd y)⁻¹ • (star y * q * y) ∈ ord j) :
    (nrd y)⁻¹ • (star y * q * y) ∈ EmbPos n j := by
  obtain ⟨m, hm⟩ := hny_odd
  have hny_ne : nrd y ≠ 0 := by rw [hm]; intro h; exact absurd (by exact_mod_cast h : 2 * m + 1 = 0) (by omega)
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
    have := mul_star_eq_nrd (star y)
    rwa [nrd_star_B2, star_star] at this
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hq' : (nrd y)⁻¹ • (star y * q * y) ∈ Emb (-(n : ℤ)) j := by
    refine ⟨hq'_ord, ?_⟩
    set q' := (nrd y)⁻¹ • (star y * q * y)
    have hmul : q' * q' = (nrd y)⁻¹ • (star y * (q * q) * y) := by
      simp only [q', Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      have h1 : (star y * q * y) * (star y * q * y) = star y * (q * ((nrd y : ℚ) : B2) * q) * y := by
        calc (star y * q * y) * (star y * q * y)
            = star y * q * (y * star y) * q * y := by simp only [mul_assoc]
          _ = star y * (q * ((nrd y : ℚ) : B2) * q) * y := by rw [hy_sy]; simp only [mul_assoc]
      have hcomm : ((nrd y : ℚ) : B2) * q = q * ((nrd y : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [h1, ← hcomm, ← mul_assoc _ q q, ← smul_eq_mul_rat_B2]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
      congr 1; field_simp [hny_ne]
    have hsmul : (-(n : ℤ) : ℚ) • q' = (nrd y)⁻¹ • (star y * ((-(n : ℤ) : ℚ) • q) * y) := by
      simp only [q', smul_smul, mul_comm (-(n : ℤ) : ℚ) (nrd y)⁻¹]
      rw [← smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hconst : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) =
        (nrd y)⁻¹ • (star y * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * y) := by
      have hcomm : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * star y =
          star y * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by
        ext <;> simp <;> ring
      have hcomm2 : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ((nrd y : ℚ) : B2) =
          ((nrd y : ℚ) : B2) * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by
        ext <;> simp; ring
      rw [← hcomm, mul_assoc, hsy_y, hcomm2, ← smul_eq_mul_rat_B2, smul_smul,
        inv_mul_cancel₀ hny_ne, one_smul]
    have hq2 : q * q - (-(n : ℤ) : ℚ) • q +
        ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0 := hq.1.2
    show q' * q' - (-(n : ℤ) : ℚ) • q' +
      ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0
    rw [hmul, hsmul, hconst, ← smul_sub, ← smul_add]
    have hlin : star y * (q * q) * y - star y * ((-(n : ℤ) : ℚ) • q) * y +
        star y * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * y =
        star y * (q * q - (-(n : ℤ) : ℚ) • q +
          ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2)) * y := by
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
    rw [hlin, hq2, mul_zero, zero_mul, smul_zero]
  refine ⟨hq', ?_⟩
  have hsq_eq : nrd y • sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y)) =
      star y * sqD (-(n : ℤ)) q * y := by
    simp only [sqD, smul_sub, smul_smul]
    have hcomm : ∀ (r : ℚ), ((r : ℚ) : B2) * star y = star y * ((r : ℚ) : B2) := fun r ↦ by
      ext <;> simp <;> ring
    have hcomm2 : ∀ (r : ℚ), ((r : ℚ) : B2) * ((nrd y : ℚ) : B2) =
        ((nrd y : ℚ) : B2) * ((r : ℚ) : B2) := fun r ↦ by
      ext <;> simp; ring
    have hterm : ∀ (r : ℚ), star y * ((r : ℚ) : B2) * y = nrd y • ((r : ℚ) : B2) := fun r ↦ by
      rw [← hcomm, mul_assoc, hsy_y, hcomm2, ← smul_eq_mul_rat_B2]
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hterm]
    congr 1; congr 1; field_simp
  have hq'_sq_ord : sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y)) ∈ ord j := by
    have h2q : (2 : ℤ) • ((nrd y)⁻¹ • (star y * q * y)) ∈ ord j := (ord j).smul_mem hq'_ord 2
    have hn_ord : ((n : ℤ) : B2) ∈ ord j := by
      have : ((n : ℤ) : B2) = algebraMap ℤ B2 (n : ℤ) := rfl
      rw [this]; exact (ord j).algebraMap_mem (n : ℤ)
    have heq : sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y)) =
        (2 : ℤ) • ((nrd y)⁻¹ • (star y * q * y)) + ((n : ℤ) : B2) := by
      simp only [sqD, Int.cast_neg, Int.cast_natCast]
      rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
    rw [heq]; exact (ord j).add_mem h2q hn_ord
  have hq'_re : (sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y))).re = 0 :=
    sqD_re (by omega : -(n : ℤ) < 0) hq'
  have him_int : ∃ z' : ℤ, (sqD (-(n : ℤ)) ((nrd y)⁻¹ • (star y * q * y))).imI = z' := by
    fin_cases j
    · obtain ⟨x, hx⟩ := hq'_sq_ord; exact ⟨x 0 + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R1, ← hx] using hq'_re
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [← hx, ofCoord_R1]; simp [hx1]⟩
    · obtain ⟨x, hx⟩ := hq'_sq_ord; exact ⟨-(3 * x 0) + 4 * x 2, by
        have hre : ((x 0 : ℚ) - (x 1 : ℚ) / 2) = 0 := by simpa [ofCoord_R2, ← hx] using hq'_re
        have hx1 : (x 1 : ℚ) = 2 * x 0 := by linarith
        rw [← hx, ofCoord_R2]; simp [hx1]; ring⟩
  obtain ⟨z', hz'⟩ := him_int
  obtain ⟨z, hz, hz4⟩ := hq.2
  obtain ⟨k, hk⟩ := bimod_conj_imI_mod4 hy hq.1
  have him_rel : (star y * sqD (-(n : ℤ)) q * y).imI = nrd y * z' := by
    rw [← hsq_eq]; simp [hz']
  have hmod : (2 * m + 1) * z' - (2 * m + 1) * z = 4 * k := by
    have : (((2 * m + 1) * z' - (2 * m + 1) * z : ℤ) : ℚ) = ((4 * k : ℤ) : ℚ) := by
      push_cast; rw [← hm, ← hz, ← him_rel]; exact hk
    exact_mod_cast this
  refine ⟨z', hz', ?_⟩
  have hmul_odd : (2 * m + 1) * (z' - z) = 4 * k := by linarith
  have h4_dvd : (4 : ℤ) ∣ z' - z := by
    have hcop : IsCoprime (2 * m + 1 : ℤ) 4 := ⟨1 - 2 * m, m ^ 2, by ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left ⟨k, hmul_odd⟩
  omega

private noncomputable def embNeg (n : ℕ) (q : B2)
    (hq : sqD (-(n : ℤ)) q * sqD (-(n : ℤ)) q = ((-(n : ℤ) : ℤ) : ℚ)) :
    QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0 →ₐ[ℚ] B2 where
  toFun x := ((x.re : ℚ) : B2) + x.im • sqD (-(n : ℤ)) q
  map_one' := by
    change (((1 : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).re : ℚ) : B2) +
      (1 : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0).im • sqD (-(n : ℤ)) q = 1
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    change (((x * y).re : ℚ) : B2) + (x * y).im • sqD (-(n : ℤ)) q = _
    have hre : (x * y).re = x.re * y.re + ((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) := by
      simp [QuadraticAlgebra.re_mul]; push_cast; ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := by
      simp [QuadraticAlgebra.im_mul]
    rw [hre, him]
    have hsmul_sq : (x.im • sqD (-(n : ℤ)) q) * (y.im • sqD (-(n : ℤ)) q) =
        (((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq, smul_smul]
      ext <;> simp; ring
    have hcross1 : ((x.re : ℚ) : B2) * (y.im • sqD (-(n : ℤ)) q) =
        (x.re * y.im) • sqD (-(n : ℤ)) q := by
      rw [Algebra.mul_smul_comm]; ext <;> simp <;> ring
    have hcross2 : (x.im • sqD (-(n : ℤ)) q) * ((y.re : ℚ) : B2) =
        (x.im * y.re) • sqD (-(n : ℤ)) q := by
      rw [Algebra.smul_mul_assoc]; ext <;> simp <;> ring
    have hre_mul : ((x.re * y.re + ((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) : ℚ) : B2) =
        ((x.re : ℚ) : B2) * ((y.re : ℚ) : B2) +
        (((-(n : ℤ) : ℤ) : ℚ) * (x.im * y.im) : ℚ) • (1 : B2) := by
      ext <;> simp
    rw [mul_add, add_mul, add_mul, hsmul_sq, hcross1, hcross2, hre_mul, add_smul]
    abel
  map_zero' := by simp
  map_add' x y := by
    change (((x + y).re : ℚ) : B2) + (x + y).im • sqD (-(n : ℤ)) q = _
    simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ext <;> simp <;> ring
  commutes' r := by ext <;> simp

private lemma embNeg_mem_ord {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    embNeg n q (sqD_sq hq) α ∈ ord i := by
  have h : embNeg n q (sqD_sq hq) α = embAlgHom (-(n : ℤ)) q (sqD_sq hq) (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) := rfl
  rw [h]
  exact embAlgHom_mem_ord hn_sq hn8 hq α

private lemma embNeg_mem_hurwitz_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (x : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    embNeg n q (sqD_sq hq) x ∈ hurwitz ↔ IsIntegral ℤ x :=
  embAlgHom_mem_hurwitz_iff hn_sq hn8 hq x

private lemma embNeg_omega_half {n : ℕ} (hn : 0 < n)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i) :
    embNeg n q (sqD_sq hq) ((1 + QuadraticAlgebra.omega) / 2) =
      q + (((1 - -(n : ℤ) : ℤ) / 2 : ℚ) : B2) :=
  embAlgHom_omega_half (by omega : -(n : ℤ) < 0) hq

private lemma embNeg_mem_range_int {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i) :
    ∃ α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0), embNeg n q (sqD_sq hq) α = q := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  let c : ℚ := (((1 - -(n : ℤ)) / 2 : ℤ) : ℚ)
  let αK : K := (1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K c
  have hα_eval : φ αK = q := by
    change φ ((1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K c) = q
    rw [map_sub, embNeg_omega_half (by omega : 0 < n) hq, AlgHom.commutes]
    have hc : ((1 - -(n : ℤ) : ℤ) / 2 : ℚ) = c := by
      have hdiv : (2 : ℤ) ∣ 1 - -(n : ℤ) := by omega
      have : c * 2 = ((1 - -(n : ℤ) : ℤ) : ℚ) := by
        dsimp only [c]; exact_mod_cast Int.ediv_mul_cancel hdiv
      linarith
    rw [hc]
    change q + ((c : ℚ) : B2) - ((c : ℚ) : B2) = q
    exact add_sub_cancel_right q ((c : ℚ) : B2)
  have hα_int : IsIntegral ℤ αK := (embNeg_mem_hurwitz_iff hn_sq hn8 hq αK).mp
    (by rw [hα_eval]; exact ord_le_hurwitz i hq.1)
  exact ⟨⟨αK, hα_int⟩, hα_eval⟩

private def J_of_ideal {n : ℕ} {i : Fin 2} (q : B2) (hq : q ∈ Emb (-(n : ℤ)) i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) : Set B2 :=
  {z : B2 | ∃ S : Finset (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) × B2),
    (∀ p ∈ S, p.1 ∈ I ∧ p.2 ∈ hurwitz) ∧
      z = ∑ p ∈ S, embNeg n q (sqD_sq hq) p.1 * p.2}

private lemma ideal_bimod_rep {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (hI_odd : Odd (Ideal.absNorm I.1)) :
    ∃ (j : Fin 2) (y : B2), y ∈ bimod i j ∧ (∃ m : ℤ, nrd y = 2 * m + 1) ∧
      (∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ h ∈ hurwitz, z = y * h) ∧
      (∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq I.1 ↔ ∃ b ∈ bimod j i, z = y * b) ∧
      (∀ α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0),
        (nrd y)⁻¹ • (star y * embNeg n q (sqD_sq hq) α * y) ∈ ord j) := by
  classical
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  obtain ⟨s₀, hs₀⟩ := (inferInstance : IsNoetherian (𝓞 K) (𝓞 K)).noetherian I.1
  have hs₀_mem : ∀ a ∈ s₀, a ∈ I.1 := fun a ha ↦ by rw [← hs₀]; exact Ideal.subset_span ha
  let s : Finset B2 := s₀.image (fun a : 𝓞 K ↦ φ a)
  have hs_hur : ∀ x ∈ s, x ∈ hurwitz := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq a)
  obtain ⟨g, hg_hur, hg_eq⟩ := hurwitz_right_ideal_finset s hs_hur
  have hJ_eq : ∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ w ∈ hurwitz, z = g * w := by
    intro z
    rw [← hg_eq]
    constructor
    · rintro ⟨S, hS_mem, rfl⟩
      have hterm : ∀ p ∈ S, ∃ c : B2 → B2, (∀ y ∈ s, c y ∈ hurwitz) ∧
          φ p.1 * p.2 = ∑ y ∈ s, y * c y := by
        intro ⟨a, h⟩ hp
        have haI : a ∈ Submodule.span (𝓞 K) (s₀ : Set (𝓞 K)) := by rw [hs₀]; exact (hS_mem _ hp).1
        rw [Submodule.mem_span_finset] at haI
        obtain ⟨f, _, hf⟩ := haI
        have ha_eq : φ a * h =
            ∑ b ∈ s₀, φ b * (φ (f b) * h) := by
          have hsum_coe : (a : K) = ∑ b ∈ s₀, (f b : K) * (b : K) := by
            rw [← hf]
            exact (map_sum (algebraMap (𝓞 K) K) (fun b ↦ f b • b) s₀).trans
              (Finset.sum_congr rfl fun _ _ ↦ rfl)
          rw [hsum_coe, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_comm (f b : K) (b : K), map_mul, mul_assoc]
        refine ⟨fun y ↦ ∑ b ∈ s₀.filter (fun b : 𝓞 K ↦ φ b = y),
          φ (f b) * h, fun y _ ↦ hurwitz.sum_mem fun b _ ↦
            hurwitz.mul_mem (ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq _)) (hS_mem _ hp).2, ?_⟩
        rw [ha_eq]
        have hsum := Finset.sum_fiberwise_of_maps_to (s := s₀) (t := s)
          (g := fun b : 𝓞 K ↦ φ b) (fun b hb ↦ Finset.mem_image_of_mem _ hb)
          (fun b ↦ φ b * (φ (f b) * h))
        rw [← hsum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [(Finset.mem_filter.mp hb).2]
      choose c hc_hur hc_eq using hterm
      refine ⟨fun y ↦ ∑ p ∈ S.attach, c p.1 p.2 y,
        fun y hy ↦ hurwitz.sum_mem fun p _ ↦ hc_hur p.1 p.2 y hy, ?_⟩
      calc ∑ p ∈ S, φ p.1 * p.2
          = ∑ p ∈ S.attach, φ p.1.1 * p.1.2 := (Finset.sum_attach S _).symm
        _ = ∑ p ∈ S.attach, ∑ y ∈ s, y * c p.1 p.2 y :=
            Finset.sum_congr rfl fun p _ ↦ hc_eq p.1 p.2
        _ = ∑ y ∈ s, ∑ p ∈ S.attach, y * c p.1 p.2 y := Finset.sum_comm
        _ = ∑ y ∈ s, y * ∑ p ∈ S.attach, c p.1 p.2 y :=
            Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    · rintro ⟨c, hc_hur, rfl⟩
      classical
      have hs_choose : ∀ y ∈ s, ∃ a ∈ I.1, φ a = y := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact ⟨a, hs₀_mem a ha, rfl⟩
      choose a ha_mem ha_eq using hs_choose
      refine ⟨s.attach.image (fun y ↦ (a y.1 y.2, c y.1)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨y, _, rfl⟩ := hp
        exact ⟨ha_mem y.1 y.2, hc_hur y.1 y.2⟩
      · have hinj : Function.Injective (fun y : {y // y ∈ s} ↦ (a y.1 y.2, c y.1)) := by
          intro y₁ y₂ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg (fun x : 𝓞 K ↦ φ x) h1
          rw [ha_eq y₁.1 y₁.2, ha_eq y₂.1 y₂.2] at h2
          exact Subtype.ext h2
        rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ hinj h)]
        symm
        calc ∑ y ∈ s.attach, φ (a y.1 y.2) * c y.1
            = ∑ y ∈ s.attach, y.1 * c y.1 :=
              Finset.sum_congr rfl fun y _ ↦ by rw [ha_eq y.1 y.2]
          _ = ∑ y ∈ s, y * c y := Finset.sum_attach s (fun y ↦ y * c y)
  have hN_mem : ((Ideal.absNorm I.1 : ℤ) : B2) ∈ J_of_ideal q hq I.1 := by
    refine ⟨{((Ideal.absNorm I.1 : 𝓞 K), 1)}, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hp; subst hp
      exact ⟨Ideal.absNorm_mem I.1, hurwitz.one_mem⟩
    · simp only [Finset.sum_singleton, mul_one]
      have h1 : (Ideal.absNorm I.1 : 𝓞 K) = algebraMap ℤ (𝓞 K) (Ideal.absNorm I.1 : ℤ) := rfl
      rw [h1]
      symm
      change φ ((Ideal.absNorm I.1 : ℤ) : K) = _
      rw [map_intCast]
  obtain ⟨wN, hwN_hur, hwN_eq⟩ := (hJ_eq _).mp hN_mem
  have hg_odd : ∃ m : ℤ, nrd g = 2 * m + 1 := by
    obtain ⟨mg, hmg⟩ := hurwitz_nrd_nat hg_hur
    obtain ⟨mw, hmw⟩ := hurwitz_nrd_nat hwN_hur
    have hN2 : mg * mw = Ideal.absNorm I.1 ^ 2 := by
      have hnrd : nrd (((Ideal.absNorm I.1 : ℤ) : B2)) = nrd (g * wN) := congrArg nrd hwN_eq
      rw [nrd_mul_B2'] at hnrd
      have h1 : nrd (((Ideal.absNorm I.1 : ℤ) : B2)) = ((Ideal.absNorm I.1 ^ 2 : ℕ) : ℚ) := by
        simp [nrd]
      rw [h1, hmg, hmw] at hnrd
      exact_mod_cast (by push_cast at hnrd ⊢; exact hnrd.symm :
        ((mg * mw : ℕ) : ℚ) = ((Ideal.absNorm I.1 ^ 2 : ℕ) : ℚ))
    have hmg_odd : Odd mg := by
      have : Odd (Ideal.absNorm I.1 ^ 2) := hI_odd.pow
      rw [← hN2] at this
      exact (Nat.odd_mul.mp this).1
    obtain ⟨m, hm⟩ := hmg_odd
    exact ⟨m, by rw [hmg, hm]; push_cast; ring⟩
  have hn5 : nrd gConj = 5 := by simp [nrd, gConj]; norm_num
  have hnsg : nrd (star gConj) = 5 := by rw [nrd_star_B2, hn5]
  have hstep2 : ∃ (j : Fin 2) (y : B2), y ∈ bimod i j ∧ (∃ m : ℤ, nrd y = 2 * m + 1) ∧
      (∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ h ∈ hurwitz, z = y * h) := by
    fin_cases i
    · rcases rightIdealOf_two_classes (star_mem_hurwitz hg_hur)
        (by rwa [nrd_star_B2]) with ⟨u, hu_hur, hnu, hu_eq⟩ | ⟨u, hu_hur, hnu, hu_eq⟩
      · have hsu_g : star u * star g ∈ R1 := by
          have hmem : star g ∈ rightIdealOf (star g) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨r, hr, hr_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hr_eq, ← mul_assoc, hus, one_mul]; exact hr
        have hgu_R1 : g * u ∈ R1 := by
          have := star_mem_R1_pub hsu_g
          simpa [star_mul, star_star] using this
        refine ⟨0, g * u, hgu_R1, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
      · have hsu_g : star u * star g ∈ I12 := by
          have hmem : star g ∈ rightIdealOf (star g) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨b, hb, hb_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hb_eq, ← mul_assoc, hus, one_mul]; exact hb
        have hgu_bimod : g * u ∈ bimod 0 1 := by
          refine ⟨star u * star g, hsu_g, ?_⟩
          simp [star_mul, star_star]
        refine ⟨1, g * u, hgu_bimod, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
    · have hsg_hur : star gConj * g ∈ hurwitz :=
        hurwitz.mul_mem (star_mem_hurwitz gConj_mem_hurwitz) hg_hur
      have hsg_odd : ∃ m : ℤ, nrd (star (star gConj * g)) = 2 * m + 1 := by
        obtain ⟨m, hm⟩ := hg_odd
        refine ⟨5 * m + 2, ?_⟩
        rw [nrd_star_B2, nrd_mul_B2', hnsg, hm]; push_cast; ring
      rcases rightIdealOf_two_classes (star_mem_hurwitz hsg_hur) hsg_odd with
          ⟨u, hu_hur, hnu, hu_eq⟩ | ⟨u, hu_hur, hnu, hu_eq⟩
      · have hmem_R1 : star u * star (star gConj * g) ∈ R1 := by
          have hmem : star (star gConj * g) ∈ rightIdealOf (star (star gConj * g)) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨r, hr, hr_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hr_eq, ← mul_assoc, hus, one_mul]; exact hr
        have hgu_I12 : g * u ∈ I12 := by
          rw [mem_I12_iff_star_mul_mem_R1]
          refine ⟨hurwitz.mul_mem hg_hur hu_hur, ?_⟩
          have heq : star gConj * (g * u) = star (star u * star (star gConj * g)) := by
            simp [star_mul, star_star, mul_assoc]
          rw [heq]; exact star_mem_R1_pub hmem_R1
        refine ⟨0, g * u, hgu_I12, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
      · have hmem_I12 : star u * star (star gConj * g) ∈ I12 := by
          have hmem : star (star gConj * g) ∈ rightIdealOf (star (star gConj * g)) :=
            ⟨1, R1.one_mem, 0, hurwitz.zero_mem, by simp⟩
          rw [hu_eq] at hmem
          rcases hmem with ⟨b, hb, hb_eq⟩
          have hus : star u * u = 1 := by
            have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
          rw [← hb_eq, ← mul_assoc, hus, one_mul]; exact hb
        have hgu_R2 : g * u ∈ R2 := by
          rw [mem_R2_iff_conj_mem_R1]
          refine ⟨hurwitz.mul_mem hg_hur hu_hur, ?_⟩
          have h1 := (mem_I12_iff_star_mul_mem_R1.mp hmem_I12).2
          have h2 : star gConj * (g * u) * gConj = star (star gConj * (star u * star (star gConj * g))) := by
            simp [star_mul, star_star, mul_assoc]
          rw [h2]; exact star_mem_R1_pub h1
        refine ⟨1, g * u, hgu_R2, ?_, ?_⟩
        · obtain ⟨m, hm⟩ := hg_odd
          exact ⟨m, by rw [nrd_mul_B2', hnu, mul_one, hm]⟩
        · intro z; rw [hJ_eq]
          have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
          constructor
          · rintro ⟨h, hh, rfl⟩
            exact ⟨star u * h, hurwitz.mul_mem (star_mem_hurwitz hu_hur) hh, by
              rw [mul_assoc, ← mul_assoc u, hus, one_mul]⟩
          · rintro ⟨h, hh, rfl⟩
            exact ⟨u * h, hurwitz.mul_mem hu_hur hh, by rw [mul_assoc]⟩
  obtain ⟨j, y, hy_bimod, ⟨m, hny⟩, hy_J⟩ := hstep2
  have hord_inter : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq I.1 ↔ ∃ b ∈ bimod j i, z = y * b := by
    have hord_eq : ∀ k : Fin 2, (ord k : Set B2) = bimod k k := fun k ↦ by fin_cases k <;> rfl
    intro z
    constructor
    · rintro ⟨hz_ord, hz_J⟩
      obtain ⟨h, hh_hur, rfl⟩ := (hy_J z).mp hz_J
      have hsy_z : star y * (y * h) ∈ bimod j i := by
        have hz_b : y * h ∈ bimod i i := by rw [← hord_eq i]; exact hz_ord
        exact bimod_mul_bimod_mem (star_mem_bimod hy_bimod) hz_b
      have hny_h : (2 * m + 1 : ℤ) • h ∈ bimod j i := by
        have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
          have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
        have heq : (2 * m + 1 : ℤ) • h = star y * (y * h) := by
          rw [← mul_assoc, hsy_y, hny, ← Int.cast_smul_eq_zsmul ℚ]
          ext <;> simp
        rw [heq]; exact hsy_z
      exact ⟨h, mem_bimod_of_odd_zsmul ⟨m, rfl⟩ hh_hur hny_h, rfl⟩
    · rintro ⟨b, hb_bimod, rfl⟩
      have h1 : y * b ∈ ord i := by
        change y * b ∈ (ord i : Set B2); rw [hord_eq i]; exact bimod_mul_bimod_mem hy_bimod hb_bimod
      exact ⟨h1, (hy_J _).mpr ⟨b, bimod_le_hurwitz j i hb_bimod, rfl⟩⟩
  refine ⟨j, y, hy_bimod, ⟨m, hny⟩, hy_J, hord_inter, ?_⟩
  intro α
  set α' := (nrd y)⁻¹ • (star y * φ α * y)
  have hny_ne : nrd y ≠ 0 := by rw [hny]; intro h; exact absurd (by exact_mod_cast h : 2 * m + 1 = 0) (by omega)
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hα_J : ∀ z ∈ J_of_ideal q hq I.1, φ α * z ∈ J_of_ideal q hq I.1 := by
    rintro z ⟨S, hS_mem, rfl⟩
    by_cases hα0 : α = 0
    · refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
      simp [φ, hα0]
    · have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (α * p.1, p.2)) := by
        intro p₁ p₂ h
        dsimp only at h
        exact Prod.ext (mul_left_cancel₀ hα0 (Prod.mk.inj h).1) (Prod.mk.inj h).2
      refine ⟨S.image (fun p ↦ (α * p.1, p.2)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact ⟨I.1.mul_mem_left α (hS_mem p₀ hp₀).1, (hS_mem p₀ hp₀).2⟩
      · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only
        rw [coe_mul_OK, map_mul, mul_assoc]
  have hα'_hur : α' ∈ hurwitz := by
    have hy_J' : y ∈ J_of_ideal q hq I.1 := (hy_J y).mpr ⟨1, hurwitz.one_mem, (mul_one y).symm⟩
    obtain ⟨h, hh_hur, hh_eq⟩ := (hy_J _).mp (hα_J y hy_J')
    have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
      have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
    have hα'_eq : α' = h := by
      have := congrArg (fun z ↦ (nrd y)⁻¹ • (star y * z)) hh_eq
      rw [← mul_assoc, ← mul_assoc, hsy_y, ← smul_eq_mul_rat_B2, smul_smul,
        inv_mul_cancel₀ hny_ne, one_smul] at this
      exact this
    rwa [hα'_eq]
  refine left_mul_bimod_mem_ord (i := i) hα'_hur fun b hb ↦ ?_
  have hyb_mem : y * b ∈ ord i ∧ y * b ∈ J_of_ideal q hq I.1 :=
    (hord_inter (y * b)).mpr ⟨b, hb, rfl⟩
  have hprod_mem : φ α * (y * b) ∈ ord i ∧
      φ α * (y * b) ∈ J_of_ideal q hq I.1 :=
    ⟨(ord i).mul_mem (embAlgHom_mem_ord hn_sq hn8 hq α) hyb_mem.1, hα_J _ hyb_mem.2⟩
  obtain ⟨b', hb'_bimod, hb'_eq⟩ := (hord_inter _).mp hprod_mem
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
    have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
  have hα'b_eq : α' * b = b' := by
    have := congrArg (fun z ↦ (nrd y)⁻¹ • (star y * z)) hb'_eq
    rw [← mul_assoc (star y) y b', hsy_y, ← smul_eq_mul_rat_B2, smul_smul,
      inv_mul_cancel₀ hny_ne, one_smul] at this
    rw [← this]; simp only [α', Algebra.smul_mul_assoc, mul_assoc]
  rwa [hα'b_eq]

private lemma div_two_mem_of_odd_norm_ideal_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {I₁ I₂ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))}
    (hI₁ : Odd (Ideal.absNorm I₁.1)) (hI₂ : Odd (Ideal.absNorm I₂.1))
    (hcls : ClassGroup.mk0 I₁ = ClassGroup.mk0 I₂) :
    ∃ (α₁ α₂ : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)),
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      Odd (Algebra.norm ℤ α₁).natAbs ∧ Odd (Algebra.norm ℤ α₂).natAbs ∧
      Ideal.span {α₁} * I₁.1 = Ideal.span {α₂} * I₂.1 := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  rw [ClassGroup.mk0_eq_mk0_iff] at hcls
  obtain ⟨α₁, α₂, hα₁_ne, hα₂_ne, hspan_eq⟩ := hcls
  suffices h : ∀ (N : ℕ) (α₁ α₂ : 𝓞 K), (Algebra.norm ℤ α₁).natAbs = N →
      α₁ ≠ 0 → α₂ ≠ 0 → Ideal.span {α₁} * I₁.1 = Ideal.span {α₂} * I₂.1 →
      ∃ (β₁ β₂ : 𝓞 K), β₁ ≠ 0 ∧ β₂ ≠ 0 ∧
        Odd (Algebra.norm ℤ β₁).natAbs ∧ Odd (Algebra.norm ℤ β₂).natAbs ∧
        Ideal.span {β₁} * I₁.1 = Ideal.span {β₂} * I₂.1 from
    h _ α₁ α₂ rfl hα₁_ne hα₂_ne hspan_eq
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α₁ α₂ hN hα₁ hα₂ hsp
    have hnorm_eq : (Algebra.norm ℤ α₁).natAbs * Ideal.absNorm I₁.1 =
        (Algebra.norm ℤ α₂).natAbs * Ideal.absNorm I₂.1 := by
      have h1 := congrArg Ideal.absNorm hsp
      simp only [map_mul, Ideal.absNorm_span_singleton] at h1
      exact h1
    by_cases hodd : Odd (Algebra.norm ℤ α₁).natAbs
    · have hodd₂ : Odd (Algebra.norm ℤ α₂).natAbs := by
        have hprod_odd : Odd ((Algebra.norm ℤ α₁).natAbs * Ideal.absNorm I₁.1) :=
          hodd.mul hI₁
        rw [hnorm_eq] at hprod_odd
        exact (Nat.odd_mul.mp hprod_odd).1
      exact ⟨α₁, α₂, hα₁, hα₂, hodd, hodd₂, hsp⟩
    · have heven₁ : 2 ∣ (Algebra.norm ℤ α₁).natAbs := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have heven₂ : 2 ∣ (Algebra.norm ℤ α₂).natAbs := by
        have h2 : 2 ∣ (Algebra.norm ℤ α₂).natAbs * Ideal.absNorm I₂.1 := by
          rw [← hnorm_eq]; exact dvd_mul_of_dvd_left heven₁ _
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
        · exact h
        · rcases h with ⟨k, hk⟩; rcases hI₂ with ⟨j, hj⟩; omega
      have hdvd2 : ∀ α : 𝓞 K, 2 ∣ (Algebra.norm ℤ α).natAbs → ∃ β : 𝓞 K, α = 2 * β := by
        intro α h2α
        obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (α : K)).mp
          (NumberField.RingOfIntegers.isIntegral α).algebraMap
        have hnorm_val : Algebra.norm ℤ α = a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4) := by
          have hq : QuadraticAlgebra.norm (α : K) =
              ((a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4) : ℤ) : ℚ) := by
            rw [QuadraticAlgebra.norm_def, hab]
            have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
              rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
              dsimp only [K]
              ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
                QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
                QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
            rw [h1w]
            simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
              QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
              QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
            have h4 : (4 : ℤ) ∣ 1 + (n : ℤ) := by omega
            have h4q : (((1 + (n : ℤ)) / 4 : ℤ) : ℚ) * 4 = 1 + (n : ℚ) := by
              exact_mod_cast Int.ediv_mul_cancel h4
            push_cast; linear_combination -(b : ℚ) ^ 2 / 4 * h4q
          have hn_eq : ((Algebra.norm ℤ α : ℤ) : ℚ) = QuadraticAlgebra.norm (α : K) := by
            rw [Algebra.coe_norm_int, Algebra.norm_quadraticAlgebra_apply]
          exact_mod_cast (hn_eq.trans hq)
        have h2_int : (2 : ℤ) ∣ a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4) := by
          rw [← hnorm_val]
          have : (2 : ℤ) ∣ ((Algebra.norm ℤ α).natAbs : ℤ) := Int.natCast_dvd_natCast.mpr h2α
          exact Int.dvd_natAbs.mp this
        have hodd_q : ((1 + (n : ℤ)) / 4) % 2 = 1 := by omega
        have ha2 : a % 2 = 0 ∧ b % 2 = 0 := by
          have hmod : (a ^ 2 + a * b + b ^ 2 * ((1 + (n : ℤ)) / 4)) % 2 = 0 :=
            Int.emod_eq_zero_of_dvd h2_int
          rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
          rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
          simp [Int.add_emod, Int.mul_emod, pow_two, ha, hb, hodd_q] at hmod ⊢
        refine ⟨⟨((a / 2 : ℤ) : K) + ((b / 2 : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2),
          (isIntegral_quadratic_iff hn_sq hn8 _).mpr ⟨a / 2, b / 2, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change (α : K) = 2 * (((a / 2 : ℤ) : K) + ((b / 2 : ℤ) : K) * ((1 + QuadraticAlgebra.omega) / 2))
        rw [hab]
        have ha' : (a : K) = 2 * ((a / 2 : ℤ) : K) := by
          have : a = 2 * (a / 2) := by omega
          exact_mod_cast this
        have hb' : (b : K) = 2 * ((b / 2 : ℤ) : K) := by
          have : b = 2 * (b / 2) := by omega
          exact_mod_cast this
        rw [ha', hb']; ring
      obtain ⟨β₁, rfl⟩ := hdvd2 α₁ heven₁
      obtain ⟨β₂, rfl⟩ := hdvd2 α₂ heven₂
      have hβ₁ : β₁ ≠ 0 := right_ne_zero_of_mul hα₁
      have hβ₂ : β₂ ≠ 0 := right_ne_zero_of_mul hα₂
      have hsp' : Ideal.span {β₁} * I₁.1 = Ideal.span {β₂} * I₂.1 := by
        have h2ne : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot]; norm_num
        have hmul2 : Ideal.span {(2 : 𝓞 K)} * (Ideal.span {β₁} * I₁.1) =
            Ideal.span {(2 : 𝓞 K)} * (Ideal.span {β₂} * I₂.1) := by
          rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton,
            ← mul_assoc, Ideal.span_singleton_mul_span_singleton]
          exact hsp
        exact mul_left_cancel₀ h2ne hmul2
      have hlt : (Algebra.norm ℤ β₁).natAbs < N := by
        rw [← hN, map_mul]
        have hnorm2 : (Algebra.norm ℤ (2 : 𝓞 K)).natAbs = 4 := by
          have h2eq : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := rfl
          rw [h2eq, Algebra.norm_algebraMap]
          have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
            have := NumberField.RingOfIntegers.rank K
            rw [QuadraticAlgebra.finrank_eq_two] at this
            exact_mod_cast this
          rw [hfin]; norm_num
        rw [Int.natAbs_mul, hnorm2]
        have hpos : 0 < (Algebra.norm ℤ β₁).natAbs := by
          rw [Int.natAbs_pos, Algebra.norm_ne_zero_iff]
          exact hβ₁
        omega
      exact ih (Algebra.norm ℤ β₁).natAbs hlt β₁ β₂ rfl hβ₁ hβ₂ hsp'

private lemma centralizer_emb_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q y : B2}
    (hq : q ∈ Emb (-(n : ℤ)) i) (hy : y ∈ ord i) (hcomm : y * q = q * y) :
    ∃ α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0),
      embNeg n q (sqD_sq hq) α = y := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  set v := sqD (-(n : ℤ)) q
  have hv_comm : y * v = v * y := by
    simp only [v, sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hcomm]
    have hc : ∀ (r : ℚ), y * ((r : ℚ) : B2) = ((r : ℚ) : B2) * y := fun r ↦ by
      ext <;> simp <;> ring
    rw [hc]
  have hv_re : v.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq
  have hv2 : v * v = ((-(n : ℤ) : ℚ) : B2) := sqD_sq hq
  let a : ℚ := y.re
  let b : ℚ := -((y * v).re) / (n : ℚ)
  let w : B2 := y - ((a : ℚ) : B2) - b • v
  have hw_re : w.re = 0 := by
    simp [w, a, hv_re]
  have hwv_re : (w * v).re = 0 := by
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [w, sub_mul, Algebra.smul_mul_assoc, hv2]
    have h1 : (((a : ℚ) : B2) * v).re = 0 := by
      simp [hv_re]
    have h2 : (b • (((-(n : ℤ) : ℚ) : B2))).re = b * (-(n : ℤ) : ℚ) := by simp
    simp only [QuaternionAlgebra.re_sub, h1, sub_zero, h2, b]
    push_cast; field_simp; ring
  have hw_comm : w * v = v * w := by
    simp only [w, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hv_comm]
    have hc : ((a : ℚ) : B2) * v = v * ((a : ℚ) : B2) := by ext <;> simp <;> ring
    rw [hc]
  have hw_anti : w * v = -(v * w) := by
    have hstar_pure : ∀ x : B2, x.re = 0 → star x = -x := fun x hx ↦ by ext <;> simp [hx]
    have hsw : star w = -w := hstar_pure w hw_re
    have hsv : star v = -v := hstar_pure v hv_re
    have hswv : star (w * v) = -(w * v) := hstar_pure (w * v) hwv_re
    rw [star_mul, hsw, hsv, neg_mul_neg] at hswv
    calc w * v = -(-(w * v)) := (neg_neg _).symm
      _ = -(v * w) := by rw [← hswv]
  have hwv_zero : w * v = 0 := by
    have h2 : (2 : ℚ) • (w * v) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hw_anti, ← hw_comm]
      exact add_neg_cancel _
    have := congrArg ((1 / 2 : ℚ) • ·) h2
    simpa [smul_smul] using this
  have hw_zero : w = 0 := by
    have h1 : w * (v * v) = 0 := by rw [← mul_assoc, hwv_zero, zero_mul]
    have hc : w * ((-(n : ℤ) : ℚ) : B2) = ((-(n : ℤ) : ℚ) : B2) * w := by ext <;> simp <;> ring
    rw [hv2, hc, ← smul_eq_mul_rat_B2] at h1
    have hne : (-(n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)
    have := congrArg (( (-(n : ℤ) : ℚ) )⁻¹ • ·) h1
    exact (by simpa [smul_smul, hne] using this : n = 0 ∨ w = 0).resolve_left (by omega)
  have hy_eq : y = ((a : ℚ) : B2) + b • v := by
    have h1 : y - ((a : ℚ) : B2) = b • v := sub_eq_zero.mp hw_zero
    have h2 : y = b • v + ((a : ℚ) : B2) := eq_add_of_sub_eq h1
    rw [h2, add_comm]
  let αK : K := ⟨a, b⟩
  have hα_eval : embNeg n q (sqD_sq hq) αK = y := by
    change ((αK.re : ℚ) : B2) + αK.im • v = y
    exact hy_eq.symm
  have hα_int : IsIntegral ℤ αK := (embNeg_mem_hurwitz_iff hn_sq hn8 hq αK).mp
    (by rw [hα_eval]; exact ord_le_hurwitz i hy)
  exact ⟨⟨αK, hα_int⟩, hα_eval⟩

private lemma embAlgHom_ideal_mul_hurwitz_eq_one {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    {𝔠 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}
    (h1 : (1 : B2) ∈ J_of_ideal q hq 𝔠) : 𝔠 = ⊤ := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  by_contra hne_top
  have h𝔠_ne_bot : 𝔠 ≠ ⊥ := by
    intro hbot
    rcases h1 with ⟨S, hS, hsum⟩
    have h0 : ∑ p ∈ S, φ p.1 * p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have : p.1 = 0 := by rw [hbot] at hS; exact (hS p hp).1
      simp [φ, this]
    rw [h0] at hsum; exact one_ne_zero hsum
  obtain ⟨𝔭, h𝔭_max, h𝔠_le⟩ := Ideal.exists_le_maximal 𝔠 hne_top
  have h𝔭_prime := h𝔭_max.isPrime
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h ↦ h𝔠_ne_bot (le_antisymm (h ▸ h𝔠_le) bot_le)
  have hN_pos : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
  have hN_gt1 : 1 < Ideal.absNorm 𝔭 := by
    by_contra hle
    have h1' : Ideal.absNorm 𝔭 = 1 := by omega
    exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp h1')
  have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔭 := ⟨Ideal.absNorm 𝔭, hN_gt1, Ideal.absNorm_mem 𝔭⟩
  classical
  let p := Nat.find hex
  have hp_spec := Nat.find_spec hex
  have hp_gt1 : 1 < p := hp_spec.1
  have hp_mem : (p : 𝓞 K) ∈ 𝔭 := hp_spec.2
  have hp_prime : p.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_gt1, fun d hd1 hd_lt hdvd ↦ ?_⟩
    obtain ⟨m, hm⟩ := hdvd
    have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔭 := by
      have : (p : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
      rwa [← this]
    rcases h𝔭_prime.mem_or_mem hmul with h | h
    · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
    · have hm1 : 1 < m := by nlinarith
      have hm_lt : m < p := by nlinarith
      exact Nat.find_min hex hm_lt ⟨hm1, h⟩
  have hp_dvd : 𝔭 ∣ Ideal.span {(p : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
  obtain ⟨𝔮, h𝔮⟩ := hp_dvd
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mul_bot] at h𝔮
    have : (p : 𝓞 K) = 0 := Ideal.span_singleton_eq_bot.mp h𝔮
    have : p = 0 := by exact_mod_cast this
    omega
  by_cases h𝔮_top : 𝔮 = ⊤
  · rw [h𝔮_top, Ideal.mul_top] at h𝔮
    have h𝔠_le_p : 𝔠 ≤ Ideal.span {(p : 𝓞 K)} := h𝔮 ▸ h𝔠_le
    rcases h1 with ⟨S, hS_mem, hsum⟩
    have hmem_p : ∀ a ∈ 𝔠, ∃ r : 𝓞 K, a = (p : 𝓞 K) * r := fun a ha ↦ by
      have ha' := h𝔠_le_p ha
      rw [Ideal.mem_span_singleton] at ha'
      exact ha'
    choose r hr using fun a (ha : a ∈ 𝔠) ↦ hmem_p a ha
    have hp_eq : (1 : B2) = ((p : ℚ) : B2) *
        ∑ s ∈ S.attach, φ (r s.1.1 (hS_mem s.1 s.2).1) * s.1.2 := by
      rw [hsum, Finset.mul_sum, ← Finset.sum_attach S (fun s ↦ φ s.1 * s.2)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs1 := hr s.1.1 (hS_mem s.1 s.2).1
      conv_lhs => rw [hs1]
      rw [coe_mul_OK, map_mul, mul_assoc]
      congr 1
      change φ ((p : ℤ) : K) = ((p : ℚ) : B2)
      rw [map_intCast]; norm_cast
    have hsum_hur : (∑ s ∈ S.attach, φ (r s.1.1 (hS_mem s.1 s.2).1) * s.1.2) ∈ hurwitz :=
      hurwitz.sum_mem fun s _ ↦ hurwitz.mul_mem
        (ord_le_hurwitz i (embAlgHom_mem_ord hn_sq hn8 hq _)) (hS_mem s.1 s.2).2
    obtain ⟨mh, hmh⟩ := hurwitz_nrd_nat hsum_hur
    have hn1 : ((p : ℚ) ^ 2) * (mh : ℚ) = 1 := by
      have := congrArg nrd hp_eq
      rw [nrd_mul_B2', hmh] at this
      have hp_nrd : nrd ((p : ℚ) : B2) = (p : ℚ) ^ 2 := by simp [nrd]
      rw [hp_nrd] at this
      simpa [nrd] using this.symm
    have hn1_nat : p ^ 2 * mh = 1 := by exact_mod_cast hn1
    have hp1 : p = 1 := by
      have hp2 : p ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_right hn1_nat
      nlinarith
    omega
  · rcases h1 with ⟨S, hS_mem, hsum⟩
    have h𝔮_le : 𝔮 ≤ Ideal.span {(p : 𝓞 K)} := by
      intro b hb
      have hbp : ∀ s ∈ S, ∃ r : 𝓞 K, b * s.1 = (p : 𝓞 K) * r := by
        intro s hs
        have hmem : b * s.1 ∈ 𝔮 * 𝔭 := Ideal.mul_mem_mul hb (h𝔠_le (hS_mem s hs).1)
        rw [mul_comm, ← h𝔮, Ideal.mem_span_singleton] at hmem
        exact hmem
      choose r hr using hbp
      have hφb : φ b = ((p : ℚ) : B2) *
          ∑ s ∈ S.attach, φ (r s.1 s.2) * s.1.2 := by
        calc φ b = φ b * 1 := (mul_one _).symm
          _ = φ b * ∑ s ∈ S, φ s.1 * s.2 := by rw [← hsum]
          _ = ∑ s ∈ S.attach, φ b * (φ s.1.1 * s.1.2) := by
              rw [Finset.mul_sum, ← Finset.sum_attach S]
          _ = ∑ s ∈ S.attach, φ (b * s.1.1) * s.1.2 := by
              refine Finset.sum_congr rfl fun s _ ↦ by rw [← mul_assoc, ← map_mul]
          _ = ∑ s ∈ S.attach, ((p : ℚ) : B2) * (φ (r s.1 s.2) * s.1.2) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← coe_mul_OK, hr s.1 s.2, coe_mul_OK, map_mul, mul_assoc]
              congr 1
              change φ ((p : ℤ) : K) = _
              rw [map_intCast]; norm_cast
          _ = ((p : ℚ) : B2) * ∑ s ∈ S.attach, φ (r s.1 s.2) * s.1.2 :=
              (Finset.mul_sum _ _ _).symm
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hdiv_hur : φ (((p : ℚ)⁻¹ : ℚ) • (b : K)) ∈ hurwitz := by
        rw [map_smul, hφb, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
        exact hurwitz.sum_mem fun s _ ↦ hurwitz.mul_mem
          (ord_le_hurwitz i (embAlgHom_mem_ord hn_sq hn8 hq _)) (hS_mem s.1 s.2).2
      have hdiv_int : IsIntegral ℤ (((p : ℚ)⁻¹ : ℚ) • (b : K)) :=
        (embAlgHom_mem_hurwitz_iff hn_sq hn8 hq _).mp hdiv_hur
      refine Ideal.mem_span_singleton.mpr ⟨⟨((p : ℚ)⁻¹ : ℚ) • (b : K), hdiv_int⟩, ?_⟩
      apply Subtype.ext
      change (b : K) = (p : K) * (((p : ℚ)⁻¹ : ℚ) • (b : K))
      rw [Algebra.smul_def]
      have h1' : (p : K) * (algebraMap ℚ K (p : ℚ)⁻¹ * (b : K)) = (b : K) := by
        rw [← mul_assoc]
        have : (p : K) = algebraMap ℚ K (p : ℚ) := by norm_cast
        rw [this, ← map_mul, mul_inv_cancel₀ hp_ne, map_one, one_mul]
      exact h1'.symm
    have h𝔮_eq : 𝔮 = 𝔭 * 𝔮 := le_antisymm (h𝔮 ▸ h𝔮_le) Ideal.mul_le_right
    have h𝔭_top : 𝔭 = ⊤ := by
      have : ⊤ * 𝔮 = 𝔭 * 𝔮 := by rw [Ideal.top_mul, ← h𝔮_eq]
      exact (mul_right_cancel₀ h𝔮_ne_bot this).symm
    exact h𝔭_max.ne_top h𝔭_top

private lemma ideal_bimod_rep_unique {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {i : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ Emb (-(n : ℤ)) i) (hq₂ : q₂ ∈ Emb (-(n : ℤ)) i)
    {u : B2} (hu : u ∈ ord i) (hnu : nrd u = 1) (hconj : u * q₁ * star u = q₂)
    {I₁ I₂ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))}
    (hI₁ : Odd (Ideal.absNorm I₁.1)) (hI₂ : Odd (Ideal.absNorm I₂.1))
    (hcls : ClassGroup.mk0 I₁ = ClassGroup.mk0 I₂)
    {j₁ j₂ : Fin 2} {y₁ y₂ : B2}
    (hny₁ : ∃ m : ℤ, nrd y₁ = 2 * m + 1)
    (hJ₁ : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q₁ hq₁ I₁.1 ↔ ∃ b ∈ bimod j₁ i, z = y₁ * b)
    (hny₂ : ∃ m : ℤ, nrd y₂ = 2 * m + 1)
    (hJ₂ : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q₂ hq₂ I₂.1 ↔ ∃ b ∈ bimod j₂ i, z = y₂ * b) :
    j₁ = j₂ ∧ ∃ w ∈ ord j₂, nrd w = 1 ∧
      w * ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) * star w = (nrd y₂)⁻¹ • (star y₂ * q₂ * y₂) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ₁ := embNeg n q₁ (sqD_sq hq₁)
  let φ₂ := embNeg n q₂ (sqD_sq hq₂)
  obtain ⟨α₁, α₂, hα₁, hα₂, hodd₁, hodd₂, hsp⟩ :=
    div_two_mem_of_odd_norm_ideal_eq hn_sq hn8 hI₁ hI₂ hcls
  have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
  have hsu : star u * u = 1 := by
    have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
  have hφ_conj : ∀ α : K, φ₂ α = u * φ₁ α * star u := by
    intro α
    have hsq_eq : sqD (-(n : ℤ)) q₂ = u * sqD (-(n : ℤ)) q₁ * star u := by
      simp only [sqD, ← hconj, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hc : ∀ (r : ℚ), u * ((r : ℚ) : B2) * star u = ((r : ℚ) : B2) := fun r ↦ by
        have hcomm : ((r : ℚ) : B2) * u = u * ((r : ℚ) : B2) := by ext <;> simp <;> ring
        rw [← hcomm, mul_assoc, hus, mul_one]
      rw [hc]
    change ((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q₂ =
      u * (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q₁) * star u
    rw [hsq_eq, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hc : u * ((α.re : ℚ) : B2) * star u = ((α.re : ℚ) : B2) := by
      have hcomm : ((α.re : ℚ) : B2) * u = u * ((α.re : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [← hcomm, mul_assoc, hus, mul_one]
    rw [hc]
  have hsp_mem : ∀ (α : 𝓞 K) (I : Ideal (𝓞 K)) (x : 𝓞 K),
      x ∈ Ideal.span {α} * I ↔ ∃ b ∈ I, x = α * b := fun α I x ↦ by
    constructor
    · intro hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨r, rfl⟩ := ha
        exact ⟨r * b, I.mul_mem_left r hb, by ring⟩
      · rintro _ _ ⟨bx, hbx, rfl⟩ ⟨by_, hby, rfl⟩
        exact ⟨bx + by_, I.add_mem hbx hby, by ring⟩
    · rintro ⟨b, hb, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb
  have hord_span : ∀ (q : B2) (hq : q ∈ Emb (-(n : ℤ)) i) (I : Ideal (𝓞 K)) (α : 𝓞 K),
      Odd (Algebra.norm ℤ α).natAbs →
      ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq (Ideal.span {α} * I) ↔
        ∃ z₀, (z₀ ∈ ord i ∧ z₀ ∈ J_of_ideal q hq I) ∧
          z = embNeg n q (sqD_sq hq) α * z₀ := by
    intro q hq I α hodd z
    let φ := embNeg n q (sqD_sq hq)
    have hα_ord : φ α ∈ ord i := embAlgHom_mem_ord hn_sq hn8 hq α
    have hα_nrd : nrd (φ α) = (Algebra.norm ℤ α : ℚ) := by
      have hre_sqD : (sqD (-(n : ℤ)) q).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq
      have hstar_sqD : star (sqD (-(n : ℤ)) q) = -sqD (-(n : ℤ)) q := by
        ext <;> simp [hre_sqD]
      have hnrd_φ : nrd (φ α) = (α : K).re ^ 2 - (-(n : ℤ) : ℚ) * (α : K).im ^ 2 := by
        have hsq : sqD (-(n : ℤ)) q * sqD (-(n : ℤ)) q = ((-(n : ℤ) : ℚ) : B2) := sqD_sq hq
        have hstar_φ : star (φ α) = (((α : K).re : ℚ) : B2) - (α : K).im • sqD (-(n : ℤ)) q := by
          change star ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q) = _
          ext <;> simp [hre_sqD]
        have hmul : φ α * star (φ α) =
            (((α : K).re ^ 2 - (-(n : ℤ) : ℚ) * (α : K).im ^ 2 : ℚ) : B2) := by
          change ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q) * _ = _
          rw [hstar_φ]
          simp only [add_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq]
          ext <;> simp <;> ring
        have h := congrArg QuaternionAlgebra.re hmul
        rw [mul_star_eq_nrd] at h
        simpa using h
      have h2 : ((Algebra.norm ℤ α : ℤ) : ℚ) = (α : K).re ^ 2 - (-(n : ℤ) : ℚ) * (α : K).im ^ 2 := by
        rw [Algebra.coe_norm_int, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
        ring
      rw [hnrd_φ, h2]
    constructor
    · rintro ⟨hz_ord, S, hS_mem, rfl⟩
      choose b hb_mem hb_eq using fun p (hp : p ∈ S) ↦ (hsp_mem α I p.1).mp (hS_mem p hp).1
      classical
      let z₀ : B2 := ∑ p ∈ S.attach, φ (b p.1 p.2) * p.1.2
      have hz₀_J : z₀ ∈ J_of_ideal q hq I := by
        have hinj : Function.Injective (fun p : {p // p ∈ S} ↦ (b p.1 p.2, p.1.2)) := by
          intro p₁ p₂ h
          dsimp only at h
          have h1 : α * b p₁.1 p₁.2 = α * b p₂.1 p₂.2 := congrArg (α * ·) (Prod.mk.inj h).1
          rw [← hb_eq p₁.1 p₁.2, ← hb_eq p₂.1 p₂.2] at h1
          exact Subtype.ext (Prod.ext h1 (Prod.mk.inj h).2)
        refine ⟨S.attach.image (fun p ↦ (b p.1 p.2, p.1.2)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, _, rfl⟩ := hp
          exact ⟨hb_mem p₀.1 p₀.2, (hS_mem p₀.1 p₀.2).2⟩
        · dsimp only [z₀]; rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
      have hz_eq : ∑ p ∈ S, φ p.1 * p.2 = φ α * z₀ := by
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hb_eq p.1 p.2, coe_mul_OK, map_mul, mul_assoc]
      have hz₀_hur : z₀ ∈ hurwitz := hurwitz.sum_mem fun p _ ↦
        hurwitz.mul_mem (ord_le_hurwitz i (embAlgHom_mem_ord hn_sq hn8 hq _)) (hS_mem p.1 p.2).2
      have hstar_z : star (φ α) * (φ α * z₀) ∈ ord i := by
        rw [← hz_eq]
        exact (ord i).mul_mem (star_mem_ord hα_ord) hz_ord
      have hnm_z : (Algebra.norm ℤ α) • z₀ ∈ ord i := by
        have h1 : star (φ α) * φ α = ((nrd (φ α) : ℚ) : B2) := by
          have := mul_star_eq_nrd (star (φ α)); rwa [nrd_star_B2, star_star] at this
        have h2 : (Algebra.norm ℤ α) • z₀ = star (φ α) * (φ α * z₀) := by
          rw [← mul_assoc, h1, hα_nrd, ← Int.cast_smul_eq_zsmul ℚ]
          ext <;> simp
        rw [h2]; exact hstar_z
      have hz₀_ord : z₀ ∈ ord i := by
        have hodd' : Odd (Algebra.norm ℤ α) := by
          rcases hodd with ⟨k, hk⟩
          rw [Int.odd_iff]; omega
        exact mem_ord_of_odd_zsmul hodd' hz₀_hur hnm_z
      exact ⟨z₀, ⟨hz₀_ord, hz₀_J⟩, hz_eq⟩
    · rintro ⟨z₀, ⟨hz₀_ord, S, hS_mem, rfl⟩, rfl⟩
      refine ⟨(ord i).mul_mem hα_ord hz₀_ord, ?_⟩
      by_cases hα0 : α = 0
      · refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
        simp [hα0]
      · classical
        have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (α * p.1, p.2)) := by
          intro p₁ p₂ h
          dsimp only at h
          exact Prod.ext (mul_left_cancel₀ hα0 (Prod.mk.inj h).1) (Prod.mk.inj h).2
        refine ⟨S.image (fun p ↦ (α * p.1, p.2)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact ⟨(hsp_mem α I (α * p₀.1)).mpr ⟨p₀.1, (hS_mem p₀ hp₀).1, rfl⟩, (hS_mem p₀ hp₀).2⟩
        · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only
          rw [coe_mul_OK, map_mul, mul_assoc]
  have hJ_u : ∀ (I : Ideal (𝓞 K)) (z : B2), (z ∈ ord i ∧ z ∈ J_of_ideal q₂ hq₂ I) ↔
      ∃ z₀, (z₀ ∈ ord i ∧ z₀ ∈ J_of_ideal q₁ hq₁ I) ∧ z = u * z₀ * star u := by
    intro I z
    constructor
    · rintro ⟨hz_ord, S, hS_mem, rfl⟩
      refine ⟨∑ p ∈ S, φ₁ p.1 * (star u * p.2 * u), ⟨?_, ?_⟩, ?_⟩
      · have hsum_eq : ∑ p ∈ S, φ₁ p.1 * (star u * p.2 * u) =
            star u * (∑ p ∈ S, φ₂ p.1 * p.2) * u := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hφ_conj]
          calc φ₁ p.1 * (star u * p.2 * u)
              = (star u * u) * φ₁ p.1 * (star u * p.2 * u) := by rw [hsu, one_mul]
            _ = star u * ((u * φ₁ p.1 * star u) * p.2) * u := by simp only [mul_assoc]
        rw [hsum_eq]
        exact (ord i).mul_mem ((ord i).mul_mem (star_mem_ord hu) hz_ord) hu
      · classical
        have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (p.1, star u * p.2 * u)) := by
          intro p₁ p₂ h
          dsimp only at h
          have h2 : star u * p₁.2 * u = star u * p₂.2 * u := (Prod.mk.inj h).2
          have h2' := congrArg (fun x ↦ u * x * star u) h2
          have hl : ∀ x : B2, u * (star u * x * u) * star u = x := fun x ↦ by
            calc u * (star u * x * u) * star u
                = (u * star u) * x * (u * star u) := by simp only [mul_assoc]
              _ = x := by rw [hus, one_mul, mul_one]
          rw [hl, hl] at h2'
          exact Prod.ext (Prod.mk.inj h).1 h2'
        refine ⟨S.image (fun p ↦ (p.1, star u * p.2 * u)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact ⟨(hS_mem p₀ hp₀).1, hurwitz.mul_mem (hurwitz.mul_mem
            (ord_le_hurwitz i (star_mem_ord hu)) (hS_mem p₀ hp₀).2) (ord_le_hurwitz i hu)⟩
        · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hφ_conj]
        symm
        calc u * (φ₁ p.1 * (star u * p.2 * u)) * star u
            = (u * φ₁ p.1 * star u) * p.2 * (u * star u) := by simp only [mul_assoc]
          _ = (u * φ₁ p.1 * star u) * p.2 := by rw [hus, mul_one]
    · rintro ⟨z₀, ⟨hz₀_ord, S, hS_mem, rfl⟩, rfl⟩
      refine ⟨(ord i).mul_mem ((ord i).mul_mem hu hz₀_ord) (star_mem_ord hu), ?_⟩
      classical
      have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (p.1, u * p.2 * star u)) := by
        intro p₁ p₂ h
        dsimp only at h
        have h2 : u * p₁.2 * star u = u * p₂.2 * star u := (Prod.mk.inj h).2
        have h2' := congrArg (fun x ↦ star u * x * u) h2
        have hl : ∀ x : B2, star u * (u * x * star u) * u = x := fun x ↦ by
          calc star u * (u * x * star u) * u
              = (star u * u) * x * (star u * u) := by simp only [mul_assoc]
            _ = x := by rw [hsu, one_mul, mul_one]
        rw [hl, hl] at h2'
        exact Prod.ext (Prod.mk.inj h).1 h2'
      refine ⟨S.image (fun p ↦ (p.1, u * p.2 * star u)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact ⟨(hS_mem p₀ hp₀).1, hurwitz.mul_mem (hurwitz.mul_mem
          (ord_le_hurwitz i hu) (hS_mem p₀ hp₀).2) (ord_le_hurwitz i (star_mem_ord hu))⟩
      · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hφ_conj]
        calc u * (φ₁ p.1 * p.2) * star u
            = u * φ₁ p.1 * (star u * u) * p.2 * star u := by rw [hsu, mul_one]; simp only [mul_assoc]
          _ = (u * φ₁ p.1 * star u) * (u * p.2 * star u) := by simp only [mul_assoc]
  let a₁ : B2 := u * φ₁ α₁ * y₁
  let a₂ : B2 := φ₂ α₂ * y₂
  have hna₁_ne : nrd a₁ ≠ 0 := by
    obtain ⟨m₁, hm₁⟩ := hny₁
    have hny₁_ne : nrd y₁ ≠ 0 := by rw [hm₁]; intro h; exact absurd (by exact_mod_cast h : 2 * m₁ + 1 = 0) (by omega)
    have hφα₁_ne : nrd (φ₁ α₁) ≠ 0 := by
      intro h0
      have : φ₁ α₁ = 0 := by
        have h := mul_star_eq_nrd (φ₁ α₁); rw [h0] at h
        have hre := congrArg QuaternionAlgebra.re h
        simp [nrd] at h0
        have : (φ₁ α₁).re = 0 ∧ (φ₁ α₁).imI = 0 ∧ (φ₁ α₁).imJ = 0 ∧ (φ₁ α₁).imK = 0 :=
          ⟨by nlinarith [sq_nonneg (φ₁ α₁).imI, sq_nonneg (φ₁ α₁).imJ, sq_nonneg (φ₁ α₁).imK],
           by nlinarith [sq_nonneg (φ₁ α₁).re, sq_nonneg (φ₁ α₁).imJ, sq_nonneg (φ₁ α₁).imK],
           by nlinarith [sq_nonneg (φ₁ α₁).re, sq_nonneg (φ₁ α₁).imI, sq_nonneg (φ₁ α₁).imK],
           by nlinarith [sq_nonneg (φ₁ α₁).re, sq_nonneg (φ₁ α₁).imI, sq_nonneg (φ₁ α₁).imJ]⟩
        ext <;> simp [this]
      exact hα₁ (Subtype.ext (φ₁.injective (this.trans (map_zero φ₁).symm)))
    simp only [a₁, nrd_mul_B2', hnu, one_mul]
    exact mul_ne_zero hφα₁_ne hny₁_ne
  have hsa₁_a₁ : star a₁ * a₁ = ((nrd a₁ : ℚ) : B2) := by
    have := mul_star_eq_nrd (star a₁); rwa [nrd_star_B2, star_star] at this
  let w : B2 := (nrd a₁)⁻¹ • (star a₁ * a₂)
  have hlat : ∀ b, b ∈ bimod j₁ i ↔ ∃ c ∈ bimod j₂ i, w * c = b := by
    have hmul_right_B2 : ∀ (x y z : B2), z ≠ 0 → x * z = y * z → x = y := fun x y z hz h ↦ by
      have hnz : nrd z ≠ 0 := by
        intro h0
        simp [nrd] at h0
        have : z.re = 0 ∧ z.imI = 0 ∧ z.imJ = 0 ∧ z.imK = 0 :=
          ⟨by nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK],
           by nlinarith [sq_nonneg z.re, sq_nonneg z.imJ, sq_nonneg z.imK],
           by nlinarith [sq_nonneg z.re, sq_nonneg z.imI, sq_nonneg z.imK],
           by nlinarith [sq_nonneg z.re, sq_nonneg z.imI, sq_nonneg z.imJ]⟩
        exact hz (by ext <;> simp [this])
      have hzs : z * star z = ((nrd z : ℚ) : B2) := mul_star_eq_nrd z
      have h' := congrArg (· * star z) h
      have hc : ∀ a : B2, a * ((nrd z : ℚ) : B2) = ((nrd z : ℚ) : B2) * a := fun a ↦ by
        ext <;> simp <;> ring
      rw [mul_assoc, mul_assoc, hzs, hc x, hc y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h'
      have h'' := congrArg ((nrd z)⁻¹ • ·) h'
      simpa [smul_smul, hnz] using h''
    have hJ_right_mul : ∀ (q : B2) (hq : q ∈ Emb (-(n : ℤ)) i) (I : Ideal (𝓞 K)) (z : B2),
        z ∈ J_of_ideal q hq I → ∀ r ∈ hurwitz, z * r ∈ J_of_ideal q hq I := by
      rintro q hq I z ⟨S, hS_mem, rfl⟩ r hr
      by_cases hr0 : r = 0
      · refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
        simp [hr0]
      · classical
        have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (p.1, p.2 * r)) := by
          intro p₁ p₂ h
          dsimp only at h
          exact Prod.ext (Prod.mk.inj h).1 (hmul_right_B2 _ _ r hr0 (Prod.mk.inj h).2)
        refine ⟨S.image (fun p ↦ (p.1, p.2 * r)), ?_, ?_⟩
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact ⟨(hS_mem p₀ hp₀).1, hurwitz.mul_mem (hS_mem p₀ hp₀).2 hr⟩
        · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h), Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [mul_assoc]
    have ha₁_a₂ : ∀ z, (∃ b ∈ bimod j₁ i, a₁ * b = z) ↔ ∃ c ∈ bimod j₂ i, a₂ * c = z := by
      intro z
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hz₁ : φ₁ α₁ * (y₁ * b) ∈ ord i ∧ φ₁ α₁ * (y₁ * b) ∈ J_of_ideal q₁ hq₁ (Ideal.span {α₁} * I₁.1) :=
          (hord_span q₁ hq₁ I₁.1 α₁ hodd₁ _).mpr ⟨y₁ * b, (hJ₁ _).mpr ⟨b, hb, rfl⟩, rfl⟩
        have hz₂ : u * (φ₁ α₁ * (y₁ * b)) * star u ∈ ord i ∧
            u * (φ₁ α₁ * (y₁ * b)) * star u ∈ J_of_ideal q₂ hq₂ (Ideal.span {α₁} * I₁.1) :=
          (hJ_u (Ideal.span {α₁} * I₁.1) _).mpr ⟨_, hz₁, rfl⟩
        rw [hsp] at hz₂
        have hz₃ : a₁ * b ∈ ord i ∧ a₁ * b ∈ J_of_ideal q₂ hq₂ (Ideal.span {α₂} * I₂.1) := by
          have heq : a₁ * b = (u * (φ₁ α₁ * (y₁ * b)) * star u) * u := by
            calc a₁ * b = u * (φ₁ α₁ * (y₁ * b)) * (star u * u) := by
                  rw [hsu, mul_one]; simp only [a₁, mul_assoc]
              _ = (u * (φ₁ α₁ * (y₁ * b)) * star u) * u := by simp only [mul_assoc]
          rw [heq]
          exact ⟨(ord i).mul_mem hz₂.1 hu, hJ_right_mul q₂ hq₂ _ _ hz₂.2 u (ord_le_hurwitz i hu)⟩
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := (hord_span q₂ hq₂ I₂.1 α₂ hodd₂ _).mp hz₃
        obtain ⟨c, hc, hc_eq⟩ := (hJ₂ z₀).mp hz₀_mem
        exact ⟨c, hc, by rw [hz₀_eq, hc_eq]; simp only [a₂, φ₂, mul_assoc]; rfl⟩
      · rintro ⟨c, hc, rfl⟩
        have hz₁ : a₂ * c ∈ ord i ∧ a₂ * c ∈ J_of_ideal q₂ hq₂ (Ideal.span {α₂} * I₂.1) :=
          (hord_span q₂ hq₂ I₂.1 α₂ hodd₂ _).mpr ⟨y₂ * c, (hJ₂ _).mpr ⟨c, hc, rfl⟩,
            by simp only [a₂, φ₂, mul_assoc]; rfl⟩
        rw [← hsp] at hz₁
        obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := (hJ_u (Ideal.span {α₁} * I₁.1) _).mp hz₁
        obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := (hord_span q₁ hq₁ I₁.1 α₁ hodd₁ z₀).mp hz₀_mem
        obtain ⟨b, hb, hb_eq⟩ := (hJ₁ z₁).mp hz₁_mem
        refine ⟨b * star u, bimod_mul_ord_mem hb (star_mem_ord hu), ?_⟩
        rw [hz₀_eq, hz₁_eq, hb_eq]
        simp only [a₁, φ₁, mul_assoc]; rfl
    intro b
    constructor
    · intro hb
      obtain ⟨c, hc, hce⟩ := (ha₁_a₂ (a₁ * b)).mp ⟨b, hb, rfl⟩
      refine ⟨c, hc, ?_⟩
      have := congrArg (fun x ↦ (nrd a₁)⁻¹ • (star a₁ * x)) hce
      rw [← mul_assoc (star a₁) a₁ b, hsa₁_a₁, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hna₁_ne,
        one_smul] at this
      simpa only [w, Algebra.smul_mul_assoc, mul_assoc] using this
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨b', hb', hb'e⟩ := (ha₁_a₂ (a₂ * c)).mpr ⟨c, hc, rfl⟩
      have hwc : w * c = b' := by
        have := congrArg (fun x ↦ (nrd a₁)⁻¹ • (star a₁ * x)) hb'e
        rw [← mul_assoc, hsa₁_a₁, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hna₁_ne,
          one_smul] at this
        simpa only [w, Algebra.smul_mul_assoc, mul_assoc] using this.symm
      rwa [hwc]
  obtain ⟨hj, hw_ord, hnw⟩ := bimod_eq_mul_bimod_unique hlat
  subst hj
  have ha₁_w : a₁ * w = a₂ := by
    have ha₁_sy : a₁ * star a₁ = ((nrd a₁ : ℚ) : B2) := mul_star_eq_nrd a₁
    simp only [w, Algebra.mul_smul_comm, ← mul_assoc, ha₁_sy]
    rw [← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hna₁_ne, one_smul]
  have hq_comm₁ : φ₁ α₁ * q₁ = q₁ * φ₁ α₁ := by
    have hq_emb : q₁ = φ₁ ((1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K ((1 - -(n : ℤ) : ℤ) / 2 : ℚ)) := by
      have h1w := embNeg_omega_half (by omega : 0 < n) hq₁
      rw [map_sub, h1w, AlgHom.commutes]
      exact (add_sub_cancel_right q₁ _).symm
    rw [hq_emb, ← map_mul, ← map_mul, mul_comm]
  have ha₁_q : star a₁ * q₂ * a₁ = nrd a₁ • ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) := by
    have hy₁_sy : y₁ * star y₁ = ((nrd y₁ : ℚ) : B2) := mul_star_eq_nrd y₁
    have hsy₁_y₁ : star y₁ * y₁ = ((nrd y₁ : ℚ) : B2) := by
      have := mul_star_eq_nrd (star y₁); rwa [nrd_star_B2, star_star] at this
    have hstar_φ₁_φ₁ : star (φ₁ α₁) * φ₁ α₁ = ((nrd (φ₁ α₁) : ℚ) : B2) := by
      have := mul_star_eq_nrd (star (φ₁ α₁)); rwa [nrd_star_B2, star_star] at this
    obtain ⟨m₁, hm₁⟩ := hny₁
    have hny₁_ne : nrd y₁ ≠ 0 := by rw [hm₁]; intro h; exact absurd (by exact_mod_cast h : 2 * m₁ + 1 = 0) (by omega)
    calc star a₁ * q₂ * a₁
        = star y₁ * star (φ₁ α₁) * star u * (u * q₁ * star u) * (u * φ₁ α₁ * y₁) := by
          simp only [a₁, star_mul, hconj, mul_assoc]
      _ = star y₁ * (star (φ₁ α₁) * q₁ * φ₁ α₁) * y₁ := by
          calc star y₁ * star (φ₁ α₁) * star u * (u * q₁ * star u) * (u * φ₁ α₁ * y₁)
              = star y₁ * star (φ₁ α₁) * (star u * u) * q₁ * (star u * u) * φ₁ α₁ * y₁ := by
                simp only [mul_assoc]
            _ = star y₁ * (star (φ₁ α₁) * q₁ * φ₁ α₁) * y₁ := by
                rw [hsu, mul_one, mul_one]; simp only [mul_assoc]
      _ = star y₁ * (nrd (φ₁ α₁) • q₁) * y₁ := by
          rw [mul_assoc (star (φ₁ α₁)) q₁ (φ₁ α₁), ← hq_comm₁, ← mul_assoc (star (φ₁ α₁)),
            hstar_φ₁_φ₁, ← smul_eq_mul_rat_B2]
      _ = (nrd (φ₁ α₁) * nrd y₁) • ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
            mul_assoc (nrd (φ₁ α₁)) (nrd y₁), mul_inv_cancel₀ hny₁_ne, mul_one]
      _ = nrd a₁ • ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) := by
          simp only [a₁, nrd_mul_B2', hnu, one_mul]
  have ha₂_q : star a₂ * q₂ * a₂ = nrd a₂ • ((nrd y₂)⁻¹ • (star y₂ * q₂ * y₂)) := by
    have hq_comm₂ : φ₂ α₂ * q₂ = q₂ * φ₂ α₂ := by
      have hq_emb : q₂ = φ₂ ((1 + QuadraticAlgebra.omega) / 2 - algebraMap ℚ K ((1 - -(n : ℤ) : ℤ) / 2 : ℚ)) := by
        have h1w := embNeg_omega_half (by omega : 0 < n) hq₂
        rw [map_sub, h1w, AlgHom.commutes]
        exact (add_sub_cancel_right q₂ _).symm
      rw [hq_emb, ← map_mul, ← map_mul, mul_comm]
    have hstar_φ₂_φ₂ : star (φ₂ α₂) * φ₂ α₂ = ((nrd (φ₂ α₂) : ℚ) : B2) := by
      have := mul_star_eq_nrd (star (φ₂ α₂)); rwa [nrd_star_B2, star_star] at this
    obtain ⟨m₂, hm₂⟩ := hny₂
    have hny₂_ne : nrd y₂ ≠ 0 := by rw [hm₂]; intro h; exact absurd (by exact_mod_cast h : 2 * m₂ + 1 = 0) (by omega)
    calc star a₂ * q₂ * a₂
        = star y₂ * (star (φ₂ α₂) * q₂ * φ₂ α₂) * y₂ := by
          simp only [a₂, star_mul, mul_assoc]
      _ = star y₂ * (nrd (φ₂ α₂) • q₂) * y₂ := by
          rw [mul_assoc (star (φ₂ α₂)) q₂ (φ₂ α₂), ← hq_comm₂, ← mul_assoc (star (φ₂ α₂)),
            hstar_φ₂_φ₂, ← smul_eq_mul_rat_B2]
      _ = (nrd (φ₂ α₂) * nrd y₂) • ((nrd y₂)⁻¹ • (star y₂ * q₂ * y₂)) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
            mul_assoc (nrd (φ₂ α₂)) (nrd y₂), mul_inv_cancel₀ hny₂_ne, mul_one]
      _ = nrd a₂ • ((nrd y₂)⁻¹ • (star y₂ * q₂ * y₂)) := by
          simp only [a₂, nrd_mul_B2']
  have hna_eq : nrd a₂ = nrd a₁ := by rw [← ha₁_w, nrd_mul_B2', hnw, mul_one]
  have hLHS : star a₂ * q₂ * a₂ = nrd a₁ • (star w * ((nrd y₁)⁻¹ • (star y₁ * q₁ * y₁)) * w) := by
    have h1 : star a₂ * q₂ * a₂ = star w * (star a₁ * q₂ * a₁) * w := by
      conv_lhs => rw [← ha₁_w]
      rw [star_mul]
      simp only [mul_assoc]
    rw [h1, ha₁_q, Algebra.mul_smul_comm (nrd a₁) (star w), Algebra.smul_mul_assoc]
  rw [hna_eq, hLHS] at ha₂_q
  have hcancel := congrArg ((nrd a₁)⁻¹ • ·) ha₂_q
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hna₁_ne, one_smul, one_smul] at hcancel
  refine ⟨rfl, star w, star_mem_ord hw_ord, by rwa [nrd_star_B2], ?_⟩
  simpa [star_star] using hcancel

private lemma J_of_ideal_add {n : ℕ} {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} {z₁ z₂ : B2}
    (hz₁ : z₁ ∈ J_of_ideal q hq I) (hz₂ : z₂ ∈ J_of_ideal q hq I) :
    z₁ + z₂ ∈ J_of_ideal q hq I := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  rcases hz₁ with ⟨S₁, hS₁, rfl⟩
  rcases hz₂ with ⟨S₂, hS₂, rfl⟩
  classical
  let A : Finset (𝓞 K) := S₁.image Prod.fst ∪ S₂.image Prod.fst
  let c : 𝓞 K → B2 := fun a ↦
    (∑ p ∈ S₁.filter (fun p ↦ p.1 = a), p.2) +
    (∑ p ∈ S₂.filter (fun p ↦ p.1 = a), p.2)
  have hc_hur : ∀ a, c a ∈ hurwitz := fun a ↦ hurwitz.add_mem
    (hurwitz.sum_mem fun p hp ↦ (hS₁ p (Finset.mem_filter.mp hp).1).2)
    (hurwitz.sum_mem fun p hp ↦ (hS₂ p (Finset.mem_filter.mp hp).1).2)
  have hA_mem : ∀ a ∈ A, a ∈ I := by
    intro a ha
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at ha
    rcases ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hS₁ p hp).1
    · exact (hS₂ p hp).1
  have hinj : Function.Injective (fun a : 𝓞 K ↦ (a, c a)) := fun _ _ h ↦ congrArg Prod.fst h
  refine ⟨A.image (fun a ↦ (a, c a)), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨hA_mem a ha, hc_hur a⟩
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsum1 : ∑ p ∈ S₁, φ p.1 * p.2 = ∑ a ∈ A, φ a * ∑ p ∈ S₁.filter (fun p ↦ p.1 = a), p.2 := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := S₁) (t := A) (g := Prod.fst)
        (fun p hp ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) (fun p ↦ φ p.1 * p.2)
      rw [← hf]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hsum2 : ∑ p ∈ S₂, φ p.1 * p.2 = ∑ a ∈ A, φ a * ∑ p ∈ S₂.filter (fun p ↦ p.1 = a), p.2 := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := S₂) (t := A) (g := Prod.fst)
        (fun p hp ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)) (fun p ↦ φ p.1 * p.2)
      rw [← hf]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ (mul_add (φ a) _ _).symm

private lemma J_of_ideal_sum {n : ℕ} {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}
    {ι : Type*} (s : Finset ι) (f : ι → B2) (hf : ∀ x ∈ s, f x ∈ J_of_ideal q hq I) :
    ∑ x ∈ s, f x ∈ J_of_ideal q hq I := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact J_of_ideal_add hq (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma clKAct_rep_exists {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) :
    ∃ (j : Fin 2) (q' : B2), q' ∈ EmbPos n j ∧
      ∃ (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
        (y : B2),
        ClassGroup.mk0 I = A ∧ Odd (Ideal.absNorm I.1) ∧
        y ∈ bimod (Quotient.out x).1 j ∧ (∃ m : ℤ, nrd y = 2 * m + 1) ∧
        (∀ z, z ∈ ord (Quotient.out x).1 ∧ z ∈ J_of_ideal (Quotient.out x).2.1 (Quotient.out x).2.2.1 I.1 ↔
          ∃ b ∈ bimod j (Quotient.out x).1, z = y * b) ∧
        q' = (nrd y)⁻¹ • (star y * (Quotient.out x).2.1 * y) := by
  let I := (odd_norm_rep_of_classGroup hn_sq hn8 A).choose
  have hI_cls : ClassGroup.mk0 I = A := (odd_norm_rep_of_classGroup hn_sq hn8 A).choose_spec.1
  have hI_odd : Odd (Ideal.absNorm I.1) := (odd_norm_rep_of_classGroup hn_sq hn8 A).choose_spec.2
  let a := Quotient.out x
  obtain ⟨j, y, hy_bimod, hny_odd, _, hJ, hord⟩ := ideal_bimod_rep hn_sq hn8 a.2.2.1 I hI_odd
  have hq'_mem : (nrd y)⁻¹ • (star y * a.2.1 * y) ∈ EmbPos n j := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 a.2.2.1
    have hq'_ord : (nrd y)⁻¹ • (star y * a.2.1 * y) ∈ ord j := by
      have h1 := hord αq
      rw [hαq] at h1
      exact h1
    exact embPos_conj_of_bimod hn8 hy_bimod hny_odd a.2.2 hq'_ord
  exact ⟨j, (nrd y)⁻¹ • (star y * a.2.1 * y), hq'_mem, I, y, hI_cls, hI_odd, hy_bimod, hny_odd, hJ, rfl⟩

private noncomputable def clKAct {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) : X n :=
  let h := clKAct_rep_exists hn_sq hn8 A x
  Quotient.mk (EmbPosEquiv n) ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

private lemma clKAct_eq_of_rep_aux {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {a b : Σ i : Fin 2, EmbPos n i} (hab : EmbPosEquiv n a b)
    {I I₀ : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))}
    (hI_cls : ClassGroup.mk0 I = ClassGroup.mk0 I₀)
    (hI_odd : Odd (Ideal.absNorm I.1)) (hI₀_odd : Odd (Ideal.absNorm I₀.1))
    {j j₀ : Fin 2} {y y₀ : B2}
    (hny : ∃ m : ℤ, nrd y = 2 * m + 1) (hny₀ : ∃ m : ℤ, nrd y₀ = 2 * m + 1)
    (hJ : ∀ z, z ∈ ord a.1 ∧ z ∈ J_of_ideal a.2.1 a.2.2.1 I.1 ↔ ∃ c ∈ bimod j a.1, z = y * c)
    (hJ₀ : ∀ z, z ∈ ord b.1 ∧ z ∈ J_of_ideal b.2.1 b.2.2.1 I₀.1 ↔ ∃ c ∈ bimod j₀ b.1, z = y₀ * c)
    {q₀ : B2} (hq₀_mem : q₀ ∈ EmbPos n j₀)
    (hq₀_eq : q₀ = (nrd y₀)⁻¹ • (star y₀ * b.2.1 * y₀))
    (hq' : (nrd y)⁻¹ • (star y * a.2.1 * y) ∈ EmbPos n j) :
    Quotient.mk (EmbPosEquiv n) ⟨j₀, q₀, hq₀_mem⟩ =
      Quotient.mk (EmbPosEquiv n) ⟨j, (nrd y)⁻¹ • (star y * a.2.1 * y), hq'⟩ := by
  rcases a with ⟨i, q, hq⟩
  rcases b with ⟨i', q', hq'_a⟩
  rcases hab with ⟨hi_eq, u, hu, hnu, hconj⟩
  dsimp only at hi_eq
  subst hi_eq
  obtain ⟨hj, w, hw_ord, hnw, hw_conj⟩ :=
    ideal_bimod_rep_unique hn_sq hn8 hq.1 hq'_a.1 hu hnu hconj hI_odd hI₀_odd
      hI_cls hny hJ hny₀ hJ₀
  apply Quotient.sound
  refine ⟨hj.symm, ?_⟩
  subst hj
  change ∃ w ∈ ord j, nrd w = 1 ∧ w * q₀ * star w = (nrd y)⁻¹ • (star y * q * y)
  rw [hq₀_eq]
  refine ⟨star w, star_mem_ord hw_ord, by rwa [nrd_star_B2], ?_⟩
  have hsw : star w * w = 1 := by
    have := mul_star_eq_nrd (star w); rwa [nrd_star_B2, hnw, star_star] at this
  calc star w * ((nrd y₀)⁻¹ • (star y₀ * q' * y₀)) * star (star w)
      = star w * (w * ((nrd y)⁻¹ • (star y * q * y)) * star w) * w := by rw [← hw_conj, star_star]
    _ = (star w * w) * ((nrd y)⁻¹ • (star y * q * y)) * (star w * w) := by simp only [mul_assoc]
    _ = (nrd y)⁻¹ • (star y * q * y) := by rw [hsw, one_mul, mul_one]

private lemma clKAct_eq_of_rep {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))
    {i : Fin 2} {q : B2} (hq : q ∈ EmbPos n i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (hI_cls : ClassGroup.mk0 I = A) (hI_odd : Odd (Ideal.absNorm I.1))
    {j : Fin 2} {y : B2} (hny : ∃ m : ℤ, nrd y = 2 * m + 1)
    (hJ : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq.1 I.1 ↔ ∃ b ∈ bimod j i, z = y * b)
    (hq' : (nrd y)⁻¹ • (star y * q * y) ∈ EmbPos n j) :
    clKAct hn_sq hn8 A (Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩) =
      Quotient.mk (EmbPosEquiv n) ⟨j, (nrd y)⁻¹ • (star y * q * y), hq'⟩ := by
  dsimp only [clKAct]
  set h := clKAct_rep_exists hn_sq hn8 A (Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩)
  obtain ⟨hq₀_mem, I₀, y₀, hI₀_cls, hI₀_odd, _, hny₀, hJ₀, hq₀_eq⟩ := h.choose_spec.choose_spec
  have ha_eq : EmbPosEquiv n ⟨i, q, hq⟩ (Quotient.out (Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩)) :=
    (Quotient.eq (r := EmbPosEquiv n)).mp (Quotient.out_eq _).symm
  exact clKAct_eq_of_rep_aux hn_sq hn8 ha_eq (hI_cls.trans hI₀_cls.symm) hI_odd hI₀_odd
    hny hny₀ hJ hJ₀ hq₀_mem hq₀_eq hq'

private lemma clKAct_one {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (x : X n) :
    clKAct hn_sq hn8 1 x = x := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    have h1_odd : Odd (Ideal.absNorm (1 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))) := by
      simp
    have h1_mem : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq.1 1 ↔ ∃ b ∈ bimod i i, z = 1 * b := by
      intro z
      have hord_i : bimod i i = ord i := by fin_cases i <;> rfl
      rw [hord_i]
      constructor
      · rintro ⟨hz, _⟩; exact ⟨z, hz, (one_mul z).symm⟩
      · rintro ⟨b, hb, rfl⟩
        refine ⟨by simpa using hb, ⟨{(1, b)}, fun p hp ↦ ?_, by simp⟩⟩
        simp only [Finset.mem_singleton] at hp; subst hp
        exact ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top, ord_le_hurwitz i hb⟩
    have hq'_eq : (nrd (1 : B2))⁻¹ • (star (1 : B2) * q * 1) = q := by simp [nrd]
    have hq' : (nrd (1 : B2))⁻¹ • (star (1 : B2) * q * 1) ∈ EmbPos n i := by rwa [hq'_eq]
    rw [clKAct_eq_of_rep hn_sq hn8 1 hq 1 (map_one ClassGroup.mk0) h1_odd
      ⟨0, by simp [nrd]⟩ h1_mem hq']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hq'_eq))

private lemma clKAct_mul {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) :
    clKAct hn_sq hn8 (A * B) x = clKAct hn_sq hn8 A (clKAct hn_sq hn8 B x) := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    obtain ⟨IB, hIB_cls, hIB_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 B
    obtain ⟨IA, hIA_cls, hIA_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    obtain ⟨j, yB, hyB_bimod, ⟨mB, hnyB⟩, hJB_hur, hJB_ord, hord_B⟩ :=
      ideal_bimod_rep hn_sq hn8 hq.1 IB hIB_odd
    set q' := (nrd yB)⁻¹ • (star yB * q * yB)
    have hq'_mem : q' ∈ EmbPos n j := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
      exact embPos_conj_of_bimod hn8 hyB_bimod ⟨mB, hnyB⟩ hq (by rw [← hαq]; exact hord_B αq)
    obtain ⟨k, yA, hyA_bimod, ⟨mA, hnyA⟩, hJA_hur, hJA_ord, hord_A⟩ :=
      ideal_bimod_rep hn_sq hn8 hq'_mem.1 IA hIA_odd
    set q'' := (nrd yA)⁻¹ • (star yA * q' * yA)
    have hq''_mem : q'' ∈ EmbPos n k := by
      obtain ⟨αq', hαq'⟩ := embNeg_mem_range_int hn_sq hn8 hq'_mem.1
      exact embPos_conj_of_bimod hn8 hyA_bimod ⟨mA, hnyA⟩ hq'_mem (by rw [← hαq']; exact hord_A αq')
    rw [clKAct_eq_of_rep hn_sq hn8 B hq IB hIB_cls hIB_odd ⟨mB, hnyB⟩ hJB_ord hq'_mem]
    rw [clKAct_eq_of_rep hn_sq hn8 A hq'_mem IA hIA_cls hIA_odd ⟨mA, hnyA⟩ hJA_ord hq''_mem]
    set yAB := yB * yA
    have hyAB_bimod : yAB ∈ bimod i k := bimod_mul_bimod_mem hyB_bimod hyA_bimod
    have hnyAB : ∃ m : ℤ, nrd yAB = 2 * m + 1 :=
      ⟨2 * mB * mA + mB + mA, by simp only [yAB, nrd_mul_B2', hnyB, hnyA]; push_cast; ring⟩
    have hq''_eq : (nrd yAB)⁻¹ • (star yAB * q * yAB) = q'' := by
      simp only [q'', q', yAB, star_mul, nrd_mul_B2', mul_inv]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
      congr 1
      ring
    have hq''_mem' : (nrd yAB)⁻¹ • (star yAB * q * yAB) ∈ EmbPos n k := by rwa [hq''_eq]
    have hIAB_cls : ClassGroup.mk0 (IA * IB) = A * B := by rw [map_mul, hIA_cls, hIB_cls]
    have hIAB_odd : Odd (Ideal.absNorm (IA * IB).1) := by
      change Odd (Ideal.absNorm (IA.1 * IB.1))
      rw [map_mul]; exact hIA_odd.mul hIB_odd
    have hJAB_hur : ∀ z, z ∈ J_of_ideal q hq.1 (IA * IB).1 ↔ ∃ h ∈ hurwitz, z = yAB * h := by
      let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
      let φ := embNeg n q (sqD_sq hq.1)
      let φ' := embNeg n q' (sqD_sq hq'_mem.1)
      have hnyB_ne : nrd yB ≠ 0 := by
        rw [hnyB]; intro h; exact absurd (by exact_mod_cast h : 2 * mB + 1 = 0) (by omega)
      have hyB_syB : yB * star yB = ((nrd yB : ℚ) : B2) := mul_star_eq_nrd yB
      have hsyB_yB : star yB * yB = ((nrd yB : ℚ) : B2) := by
        have := mul_star_eq_nrd (star yB); rwa [nrd_star_B2, star_star] at this
      have hφ_conj : ∀ α : K, φ α * yB = yB * φ' α := by
        intro α
        have hsq_eq : sqD (-(n : ℤ)) q * yB = yB * sqD (-(n : ℤ)) q' := by
          have hsq' : nrd yB • sqD (-(n : ℤ)) q' = star yB * sqD (-(n : ℤ)) q * yB := by
            simp only [q', sqD, smul_sub, smul_smul]
            have hc : ∀ (r : ℚ) (v : B2), ((r : ℚ) : B2) * v = v * ((r : ℚ) : B2) := fun r v ↦ by
              ext <;> simp <;> ring
            have hterm : ∀ (r : ℚ), star yB * ((r : ℚ) : B2) * yB = nrd yB • ((r : ℚ) : B2) := fun r ↦ by
              rw [← hc r (star yB), mul_assoc, hsyB_yB, hc r ((nrd yB : ℚ) : B2), ← smul_eq_mul_rat_B2]
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [hterm]
            congr 1; congr 1; field_simp
          have h1 := congrArg (yB * ·) hsq'
          rw [Algebra.mul_smul_comm, ← mul_assoc yB, ← mul_assoc yB, hyB_syB,
            ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc] at h1
          have h2 := congrArg ((nrd yB)⁻¹ • ·) h1
          simpa [smul_smul, hnyB_ne, mul_assoc] using h2.symm
        change (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q) * yB =
          yB * (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q')
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq_eq]
        have hc : ((α.re : ℚ) : B2) * yB = yB * ((α.re : ℚ) : B2) := by
          ext <;> simp <;> ring
        rw [hc]
      intro z
      constructor
      · rintro ⟨S, hS_mem, rfl⟩
        have hterm : ∀ p ∈ S, ∃ h ∈ hurwitz, φ p.1 * p.2 = yAB * h := by
          intro p hp
          have hp1 : p.1 ∈ IA.1 * IB.1 := (hS_mem p hp).1
          have hsub : ∀ x ∈ IA.1 * IB.1, ∀ h ∈ hurwitz, ∃ h' ∈ hurwitz, φ x * h = yAB * h' := by
            intro x hx
            refine Submodule.mul_induction_on hx ?_ ?_
            · intro a ha b hb h hh
              have hb_J : φ b * h ∈ J_of_ideal q hq.1 IB.1 :=
                ⟨{(b, h)}, fun p' hp' ↦ by simp only [Finset.mem_singleton] at hp'; subst hp'; exact ⟨hb, hh⟩, by simp [φ]⟩
              obtain ⟨hb', hhb', hb'_eq⟩ := (hJB_hur _).mp hb_J
              have ha_J : φ' a * hb' ∈ J_of_ideal q' hq'_mem.1 IA.1 :=
                ⟨{(a, hb')}, fun p' hp' ↦ by simp only [Finset.mem_singleton] at hp'; subst hp'; exact ⟨ha, hhb'⟩, by simp [φ']⟩
              obtain ⟨h', hh', h'_eq⟩ := (hJA_hur _).mp ha_J
              refine ⟨h', hh', ?_⟩
              calc φ (a * b) * h = φ a * (φ b * h) := by rw [map_mul, mul_assoc]
                _ = φ a * (yB * hb') := by rw [hb'_eq]
                _ = yB * (φ' a * hb') := by rw [← mul_assoc, hφ_conj, mul_assoc]
                _ = yAB * h' := by rw [h'_eq, mul_assoc]
            · intro x y hx' hy' h hh
              obtain ⟨h₁, hh₁, heq₁⟩ := hx' h hh
              obtain ⟨h₂, hh₂, heq₂⟩ := hy' h hh
              exact ⟨h₁ + h₂, hurwitz.add_mem hh₁ hh₂, by
                rw [coe_add_OK, map_add, add_mul, heq₁, heq₂, mul_add]⟩
          exact hsub p.1 hp1 p.2 (hS_mem p hp).2
        choose h hh_hur hh_eq using hterm
        refine ⟨∑ p ∈ S.attach, h p.1 p.2, hurwitz.sum_mem fun p _ ↦ hh_hur p.1 p.2, ?_⟩
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun p _ ↦ hh_eq p.1 p.2
      · rintro ⟨h, hh_hur, rfl⟩
        have hyA_J : yA ∈ J_of_ideal q' hq'_mem.1 IA.1 :=
          (hJA_hur yA).mpr ⟨1, hurwitz.one_mem, (mul_one yA).symm⟩
        obtain ⟨SA, hSA_mem, hSA_eq⟩ := hyA_J
        have hyB_J : yB ∈ J_of_ideal q hq.1 IB.1 :=
          (hJB_hur yB).mpr ⟨1, hurwitz.one_mem, (mul_one yB).symm⟩
        obtain ⟨SB, hSB_mem, hSB_eq⟩ := hyB_J
        have heq_sum : yAB * h = ∑ pA ∈ SA, ∑ pB ∈ SB, φ (pA.1 * pB.1) * (pB.2 * (pA.2 * h)) := by
          calc yAB * h = yB * (∑ pA ∈ SA, φ' pA.1 * pA.2) * h := by rw [← hSA_eq]
            _ = ∑ pA ∈ SA, (yB * φ' pA.1) * (pA.2 * h) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun pA _ ↦ by simp only [mul_assoc]
            _ = ∑ pA ∈ SA, φ pA.1 * (yB * (pA.2 * h)) := by
                refine Finset.sum_congr rfl fun pA _ ↦ by rw [← hφ_conj, mul_assoc]
            _ = ∑ pA ∈ SA, φ pA.1 * ((∑ pB ∈ SB, φ pB.1 * pB.2) * (pA.2 * h)) := by
                rw [← hSB_eq]
            _ = ∑ pA ∈ SA, ∑ pB ∈ SB, φ (pA.1 * pB.1) * (pB.2 * (pA.2 * h)) := by
                refine Finset.sum_congr rfl fun pA _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun pB _ ↦ by
                  rw [map_mul, mul_assoc, mul_assoc]
        rw [heq_sum]
        refine J_of_ideal_sum hq.1 SA _ fun pA hpA ↦ J_of_ideal_sum hq.1 SB _ fun pB hpB ↦ ?_
        refine ⟨{(pA.1 * pB.1, pB.2 * (pA.2 * h))}, fun p hp ↦ ?_, by simp [φ]⟩
        simp only [Finset.mem_singleton] at hp; subst hp
        exact ⟨Ideal.mul_mem_mul (hSA_mem pA hpA).1 (hSB_mem pB hpB).1,
          hurwitz.mul_mem (hSB_mem pB hpB).2 (hurwitz.mul_mem (hSA_mem pA hpA).2 hh_hur)⟩
    have hJAB_ord : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q hq.1 (IA * IB).1 ↔
        ∃ b ∈ bimod k i, z = yAB * b := by
      intro z
      constructor
      · rintro ⟨hz_ord, hz_J⟩
        obtain ⟨h, hh_hur, rfl⟩ := (hJAB_hur z).mp hz_J
        have hsy_z : star yAB * (yAB * h) ∈ bimod k i := by
          have hz_bimod : yAB * h ∈ bimod i i := by fin_cases i <;> exact hz_ord
          exact bimod_mul_bimod_mem (star_mem_bimod hyAB_bimod) hz_bimod
        obtain ⟨mAB, hmAB⟩ := hnyAB
        have hny_h : (2 * mAB + 1 : ℤ) • h ∈ bimod k i := by
          have hsy_y : star yAB * yAB = ((nrd yAB : ℚ) : B2) := by
            have := mul_star_eq_nrd (star yAB); rwa [nrd_star_B2, star_star] at this
          have heq : (2 * mAB + 1 : ℤ) • h = star yAB * (yAB * h) := by
            rw [← mul_assoc, hsy_y, hmAB, ← Int.cast_smul_eq_zsmul ℚ]
            ext <;> simp
          rw [heq]; exact hsy_z
        exact ⟨h, mem_bimod_of_odd_zsmul ⟨mAB, rfl⟩ hh_hur hny_h, rfl⟩
      · rintro ⟨b, hb_bimod, rfl⟩
        exact ⟨by fin_cases i <;> exact bimod_mul_bimod_mem hyAB_bimod hb_bimod,
          (hJAB_hur _).mpr ⟨b, bimod_le_hurwitz k i hb_bimod, rfl⟩⟩
    rw [clKAct_eq_of_rep hn_sq hn8 (A * B) hq (IA * IB) hIAB_cls hIAB_odd hnyAB hJAB_ord hq''_mem']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hq''_eq))

private lemma clKAct_free {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} {x : X n}
    (hfix : clKAct hn_sq hn8 A x = x) : A = 1 := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    obtain ⟨I, hI_cls, hI_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    obtain ⟨j, y, hy_bimod, ⟨m, hny⟩, hJ_hur, hJ_ord, hord⟩ :=
      ideal_bimod_rep hn_sq hn8 hq.1 I hI_odd
    set q' := (nrd y)⁻¹ • (star y * q * y)
    have hq'_mem : q' ∈ EmbPos n j := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
      exact embPos_conj_of_bimod hn8 hy_bimod ⟨m, hny⟩ hq (by rw [← hαq]; exact hord αq)
    rw [clKAct_eq_of_rep hn_sq hn8 A hq I hI_cls hI_odd ⟨m, hny⟩ hJ_ord hq'_mem] at hfix
    have heq := (Quotient.eq (r := EmbPosEquiv n)).mp hfix
    obtain ⟨hj, u, hu, hnu, hconj⟩ := heq
    dsimp only at hj; subst hj
    set y' := y * star u
    have hy'_ord : y' ∈ ord j := by
      have hu_bimod : star u ∈ bimod j j := by fin_cases j <;> exact star_mem_ord hu
      have h1 := bimod_mul_bimod_mem hy_bimod hu_bimod
      fin_cases j <;> exact h1
    have hny_ne : nrd y ≠ 0 := by rw [hny]; intro h; exact absurd (by exact_mod_cast h : 2 * m + 1 = 0) (by omega)
    have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
    have hsu : star u * u = 1 := by
      have := mul_star_eq_nrd (star u); rwa [nrd_star_B2, hnu, star_star] at this
    have hy'_comm : y' * q = q * y' := by
      have h1 : u * q' * star u = q := hconj
      have h2 : q * y = y * q' := by
        symm
        calc y * q' = y * ((nrd y)⁻¹ • (star y * q * y)) := rfl
          _ = (nrd y)⁻¹ • ((y * star y) * q * y) := by
              simp only [Algebra.mul_smul_comm, mul_assoc]
          _ = (nrd y)⁻¹ • (nrd y • (q * y)) := by
              rw [hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc]
          _ = q * y := by rw [smul_smul, inv_mul_cancel₀ hny_ne, one_smul]
      calc y' * q = y * star u * (u * q' * star u) := by rw [h1]
        _ = y * (star u * u) * q' * star u := by simp only [mul_assoc]
        _ = y * q' * star u := by rw [hsu, mul_one]
        _ = q * y' := by rw [← h2, mul_assoc]
    obtain ⟨α, hα_eq⟩ := centralizer_emb_eq hn_sq hn8 hq.1 hy'_ord hy'_comm
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    let φ := embNeg n q (sqD_sq hq.1)
    have hα_ne : α ≠ 0 := by
      intro h0
      have hy'0 : y' = 0 := by rw [← hα_eq, h0]; simp 
      have : nrd y' = 0 := by rw [hy'0]; simp [nrd]
      have hn' : nrd y' = nrd y := by simp only [y', nrd_mul_B2', nrd_star_B2, hnu, mul_one]
      exact hny_ne (hn' ▸ this)
    have hJ_y' : ∀ z, z ∈ J_of_ideal q hq.1 I.1 ↔ ∃ h ∈ hurwitz, z = y' * h := by
      intro z; rw [hJ_hur]
      have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hnu]; simp
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨u * h, hurwitz.mul_mem (ord_le_hurwitz j hu) hh, by
          simp only [y', mul_assoc]; rw [← mul_assoc (star u), hsu, one_mul]⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨star u * h, hurwitz.mul_mem (ord_le_hurwitz j (star_mem_ord hu)) hh, by
          simp only [y', mul_assoc]⟩
    have hI_le : I.1 ≤ Ideal.span {α} := by
      intro b hb
      have hb_J : φ b ∈ J_of_ideal q hq.1 I.1 :=
        ⟨{(b, 1)}, fun p hp ↦ (by
          simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hb, hurwitz.one_mem⟩), by simp [φ]⟩
      obtain ⟨h, hh_hur, hh_eq⟩ := (hJ_y' _).mp hb_J
      rw [← hα_eq] at hh_eq
      have hdiv_eq : φ (((α : K)⁻¹ : K) * (b : K)) = h := by
        have hα_ne_K : (α : K) ≠ 0 := Subtype.coe_ne_coe.mpr hα_ne
        have hmul0 : φ α * (φ (((α : K)⁻¹ : K) * (b : K)) - h) = 0 := by
          rw [mul_sub, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hα_ne_K, one_mul, hh_eq, sub_self]
        have hφα_ne : φ α ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext (φ.injective (h0.trans (map_zero φ).symm)))
        have hnz : nrd (φ α) ≠ 0 := by
          intro h0
          simp [nrd] at h0
          have : (φ α).re = 0 ∧ (φ α).imI = 0 ∧ (φ α).imJ = 0 ∧ (φ α).imK = 0 :=
            ⟨by nlinarith [sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ]⟩
          exact hφα_ne (by ext <;> simp [this])
        have hstar_mul := congrArg (star (φ α) * ·) hmul0
        have h1 : star (φ α) * φ α = ((nrd (φ α) : ℚ) : B2) := by
          have := mul_star_eq_nrd (star (φ α)); rwa [nrd_star_B2, star_star] at this
        rw [← mul_assoc, h1, ← smul_eq_mul_rat_B2, mul_zero] at hstar_mul
        have h2 := congrArg ((nrd (φ α))⁻¹ • ·) hstar_mul
        simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at h2
        exact sub_eq_zero.mp h2
      have hdiv_int : IsIntegral ℤ (((α : K)⁻¹ : K) * (b : K)) :=
        (embNeg_mem_hurwitz_iff hn_sq hn8 hq.1 _).mp (hdiv_eq ▸ hh_hur)
      refine Ideal.mem_span_singleton.mpr ⟨⟨((α : K)⁻¹ : K) * (b : K), hdiv_int⟩, ?_⟩
      apply Subtype.ext
      change (b : K) = (α : K) * (((α : K)⁻¹ : K) * (b : K))
      have hα_ne_K : (α : K) ≠ 0 := Subtype.coe_ne_coe.mpr hα_ne
      rw [← mul_assoc, mul_inv_cancel₀ hα_ne_K, one_mul]
    obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr hI_le
    have hy'_in_J : y' ∈ J_of_ideal q hq.1 I.1 :=
      (hJ_y' y').mpr ⟨1, hurwitz.one_mem, (mul_one y').symm⟩
    rw [h𝔠] at hy'_in_J
    have h1_in_J : (1 : B2) ∈ J_of_ideal q hq.1 𝔠 := by
      rcases hy'_in_J with ⟨S, hS_mem, hsum⟩
      have hsp_mem : ∀ x, x ∈ Ideal.span {α} * 𝔠 ↔ ∃ b ∈ 𝔠, x = α * b := fun x ↦ by
        constructor
        · intro hx
          refine Submodule.mul_induction_on hx ?_ ?_
          · intro a ha b hb; rw [Ideal.mem_span_singleton] at ha; obtain ⟨r, rfl⟩ := ha
            exact ⟨r * b, 𝔠.mul_mem_left r hb, by ring⟩
          · rintro _ _ ⟨bx, hbx, rfl⟩ ⟨by_, hby, rfl⟩; exact ⟨bx + by_, 𝔠.add_mem hbx hby, by ring⟩
        · rintro ⟨b, hb, rfl⟩; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb
      choose b hb_mem hb_eq using fun p (hp : p ∈ S) ↦ (hsp_mem p.1).mp (hS_mem p hp).1
      classical
      have hinj : Function.Injective (fun p : {p // p ∈ S} ↦ (b p.1 p.2, p.1.2)) := by
        intro p₁ p₂ h
        dsimp only at h
        have h1 : α * b p₁.1 p₁.2 = α * b p₂.1 p₂.2 := congrArg (α * ·) (Prod.mk.inj h).1
        rw [← hb_eq p₁.1 p₁.2, ← hb_eq p₂.1 p₂.2] at h1
        exact Subtype.ext (Prod.ext h1 (Prod.mk.inj h).2)
      refine ⟨S.attach.image (fun p ↦ (b p.1 p.2, p.1.2)), ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨p₀, _, rfl⟩ := hp
        exact ⟨hb_mem p₀.1 p₀.2, (hS_mem p₀.1 p₀.2).2⟩
      · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hinj h)]
        have hmul_eq : φ α * (∑ p ∈ S.attach, φ (b p.1 p.2) * p.1.2) = φ α * 1 := by
          rw [mul_one, Finset.mul_sum]
          conv_rhs => rw [hα_eq, hsum, ← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hb_eq p.1 p.2, coe_mul_OK, map_mul, mul_assoc]
        have hφα_ne : φ α ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext (φ.injective (h0.trans (map_zero φ).symm)))
        have hnz : nrd (φ α) ≠ 0 := by
          intro h0
          simp [nrd] at h0
          have : (φ α).re = 0 ∧ (φ α).imI = 0 ∧ (φ α).imJ = 0 ∧ (φ α).imK = 0 :=
            ⟨by nlinarith [sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imJ, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imK],
             by nlinarith [sq_nonneg (φ α).re, sq_nonneg (φ α).imI, sq_nonneg (φ α).imJ]⟩
          exact hφα_ne (by ext <;> simp [this])
        have h1 : star (φ α) * φ α = ((nrd (φ α) : ℚ) : B2) := by
          have := mul_star_eq_nrd (star (φ α)); rwa [nrd_star_B2, star_star] at this
        have hstar_mul := congrArg (star (φ α) * ·) hmul_eq
        rw [← mul_assoc, ← mul_assoc, h1, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at hstar_mul
        have h2 := congrArg ((nrd (φ α))⁻¹ • ·) hstar_mul
        simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h2
        exact h2.symm
    have h𝔠_top : 𝔠 = ⊤ := embAlgHom_ideal_mul_hurwitz_eq_one hn_sq hn8 hq.1 h1_in_J
    rw [h𝔠_top, Ideal.mul_top] at h𝔠
    rw [← hI_cls, ClassGroup.mk0_eq_one_iff]
    exact ⟨α, h𝔠⟩

private noncomputable def clK_equiv_X {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (x₀ : X n) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ≃ X n := by
  let f : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) → X n :=
    fun A ↦ clKAct hn_sq hn8 A x₀
  have hinj : Function.Injective f := by
    intro A B hAB
    have h1 : clKAct hn_sq hn8 (A⁻¹ * B) x₀ = x₀ := by
      rw [clKAct_mul]
      change clKAct hn_sq hn8 A⁻¹ (f B) = x₀
      rw [← hAB]
      dsimp only [f]
      rw [← clKAct_mul, inv_mul_cancel, clKAct_one]
    have h2 : A⁻¹ * B = 1 := clKAct_free hn_sq hn8 h1
    exact inv_mul_eq_one.mp h2
  haveI : Finite (X n) := X_finite hn8
  haveI : Fintype (X n) := Fintype.ofFinite (X n)
  have hcard : Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) =
      Fintype.card (X n) := by
    have h := natCard_X_eq_classNumber hn_sq hn8
    rw [NumberField.classNumber, Nat.card_eq_fintype_card] at h
    exact h.symm
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

end ClKAction

/-! ## Section 5: Gross Proposition 6.4 at level 32 -/

section GrossProp64

private lemma grossTheta32_scale (n : ℕ) :
    ((if n = 3 then (3 : ℂ) else 1) ^ 2)⁻¹ •
      grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1) / 6)
        ((e2 n : ℚ) * (if n = 3 then 3 else 1) / 2) =
      grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) := by
  ext τ
  simp only [grossTheta32, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  split_ifs <;> ring

private def w0AL : B2 := ⟨0, 1, -1, 0⟩
private def WAL : B2 := ⟨0, 4, -4, 0⟩
private def WinvAL : B2 := ⟨0, -1 / 8, 1 / 8, 0⟩

private lemma WAL_mul_WinvAL : WAL * WinvAL = 1 := by
  ext <;> simp [WAL, WinvAL] <;> norm_num

private lemma WinvAL_mul_WAL : WinvAL * WAL = 1 := by
  ext <;> simp [WAL, WinvAL] <;> norm_num

private lemma nrd_w0AL : nrd w0AL = 2 := by
  simp [nrd, w0AL]; norm_num

private lemma nrd_WAL : nrd WAL = 32 := by
  simp [nrd, WAL]; norm_num

private lemma nrd_WinvAL : nrd WinvAL = 1 / 32 := by
  simp [nrd, WinvAL]; norm_num

private lemma WAL_mem_ord (i : Fin 2) : WAL ∈ ord i := by
  fin_cases i
  · refine ⟨![0, 0, 1, -1], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [WAL]
  · refine ⟨![0, 0, 1, -1], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [WAL]

private def conjW0 (q : B2) : B2 := (1 / 2 : ℚ) • (star w0AL * q * w0AL)

private lemma conjW0_eq (q : B2) : conjW0 q = ⟨q.re, -q.imJ, -q.imI, -q.imK⟩ := by
  ext <;> simp [conjW0, w0AL] <;> ring

private lemma conjW0_invol (q : B2) : conjW0 (conjW0 q) = q := by
  ext <;> simp [conjW0_eq]

private lemma conjW0_mul (a b : B2) : conjW0 (a * b) = conjW0 a * conjW0 b := by
  ext <;> simp [conjW0_eq] <;> ring

private lemma conjW0_add (a b : B2) : conjW0 (a + b) = conjW0 a + conjW0 b := by
  ext <;> simp [conjW0_eq] <;> ring

private lemma conjW0_star (a : B2) : conjW0 (star a) = star (conjW0 a) := by
  ext <;> simp [conjW0_eq]

private lemma nrd_conjW0 (a : B2) : nrd (conjW0 a) = nrd a := by
  simp [nrd, conjW0_eq]; ring

private lemma conjW0_mem_hurwitz {q : B2} (hq : q ∈ hurwitz) : conjW0 q ∈ hurwitz := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 + c 3, -c 2, -c 1, -c 3], ?_⟩
  rw [ofCoord_hurB, ofCoord_hurB, conjW0_eq]
  ext <;> simp <;> ring

private lemma conjW0_mem_R1 {q : B2} (hq : q ∈ R1) : conjW0 q ∈ R1 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 - c 1, -c 1, -c 3, -c 2], ?_⟩
  rw [ofCoord_R1, ofCoord_R1, conjW0_eq]
  ext <;> simp <;> ring

private lemma conjW0_mem_R2 {q : B2} (hq : q ∈ R2) : conjW0 q ∈ R2 := by
  obtain ⟨c, rfl⟩ := hq
  refine ⟨![c 0 - c 1, -c 1, -c 3, -c 2], ?_⟩
  rw [ofCoord_R2, ofCoord_R2, conjW0_eq]
  ext <;> simp <;> ring

private lemma conjW0_mem_I12 {q : B2} (hq : q ∈ I12) : conjW0 q ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1] at hq ⊢
  refine ⟨conjW0_mem_hurwitz hq.1, ?_⟩
  have h5 : (5 : ℤ) • (star gConj * conjW0 q) ∈ R1 := by
    have hsg2 : star gConj * star gConj ∈ R1 := by
      refine ⟨![-7, -8, 1, 1], ?_⟩
      rw [ofCoord_R1]; ext <;> simp [gConj] <;> norm_num
    have hprod : (star gConj * star gConj) * conjW0 (star gConj * q) ∈ R1 :=
      R1.mul_mem hsg2 (conjW0_mem_R1 hq.2)
    have heq : (star gConj * star gConj) * conjW0 (star gConj * q) =
        (5 : ℤ) • (star gConj * conjW0 q) := by
      rw [← Int.cast_smul_eq_zsmul ℚ]
      ext <;> simp [conjW0_eq, gConj] <;> ring
    rwa [← heq]
  exact mem_ord_of_odd_zsmul (i := 0) ⟨2, by ring⟩
    (hurwitz.mul_mem (star_mem_hurwitz gConj_mem_hurwitz) (conjW0_mem_hurwitz hq.1)) h5

private lemma conjW0_mem_bimod {i j : Fin 2} {q : B2} (hq : q ∈ bimod i j) :
    conjW0 q ∈ bimod i j := by
  fin_cases i <;> fin_cases j
  · exact conjW0_mem_R1 hq
  · rcases hq with ⟨x, hx, rfl⟩
    exact ⟨conjW0 x, conjW0_mem_I12 hx, (conjW0_star x).symm⟩
  · exact conjW0_mem_I12 hq
  · exact conjW0_mem_R2 hq

private lemma conjW0_mem_ord {i : Fin 2} {q : B2} (hq : q ∈ ord i) : conjW0 q ∈ ord i := by
  fin_cases i
  · exact conjW0_mem_R1 hq
  · exact conjW0_mem_R2 hq

private def tauEmb (q : B2) : B2 := conjW0 (star q)

private lemma tauEmb_eq (q : B2) : tauEmb q = ⟨q.re, q.imJ, q.imI, q.imK⟩ := by
  ext <;> simp [tauEmb, conjW0_eq]

private lemma tauEmb_invol (q : B2) : tauEmb (tauEmb q) = q := by
  ext <;> simp [tauEmb_eq]

private lemma sqD_tauEmb {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    sqD D (tauEmb q) = -conjW0 (sqD D q) := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [sqD, tauEmb_eq, conjW0_eq]; linarith

private lemma tauEmb_mem_EmbPos {n : ℕ} {i : Fin 2} {q : B2} (hq : q ∈ EmbPos n i) :
    tauEmb q ∈ EmbPos n i := by
  have hord : tauEmb q ∈ ord i := conjW0_mem_ord (star_mem_ord hq.1.1)
  have hsq : tauEmb q * tauEmb q - ((-(n : ℤ) : ℤ) : ℚ) • tauEmb q +
      ((((-(n : ℤ) : ℤ) : ℚ) ^ 2 - ((-(n : ℤ) : ℤ) : ℚ)) / 4 : ℚ) = 0 := by
    have h1 := congrArg (fun x ↦ conjW0 (star x)) hq.1.2
    have h2 : conjW0 (star (q * q - ((-(n : ℤ) : ℤ) : ℚ) • q +
        ((((-(n : ℤ) : ℤ) : ℚ) ^ 2 - ((-(n : ℤ) : ℤ) : ℚ)) / 4 : ℚ))) =
        tauEmb q * tauEmb q - ((-(n : ℤ) : ℤ) : ℚ) • tauEmb q +
        ((((-(n : ℤ) : ℤ) : ℚ) ^ 2 - ((-(n : ℤ) : ℤ) : ℚ)) / 4 : ℚ) := by
      ext <;> simp [tauEmb_eq, conjW0_eq] <;> ring
    rw [h2] at h1
    simpa [conjW0_eq] using h1
  refine ⟨⟨hord, hsq⟩, ?_⟩
  obtain ⟨z, hz, hz4⟩ := hq.2
  have him_eq : (sqD (-(n : ℤ)) (tauEmb q)).imI = (sqD (-(n : ℤ)) q).imJ := by
    simp [sqD, tauEmb_eq]
  have hdiff4 : ∃ k : ℤ, (sqD (-(n : ℤ)) q).imJ - (sqD (-(n : ℤ)) q).imI = 4 * k := by
    have hq_ord := hq.1.1
    fin_cases i
    · obtain ⟨c, rfl⟩ := hq_ord
      exact ⟨2 * (c 3 - c 2), by rw [ofCoord_R1]; simp [sqD]; ring⟩
    · obtain ⟨c, rfl⟩ := hq_ord
      exact ⟨2 * (c 3 - c 2), by rw [ofCoord_R2]; simp [sqD]; ring⟩
  obtain ⟨k, hk⟩ := hdiff4
  refine ⟨z + 4 * k, ?_, by omega⟩
  rw [him_eq]; push_cast; linarith

private lemma WAL_mul_sqD_tauEmb {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    WAL * sqD D (tauEmb q) = -sqD D q * WAL := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [WAL, sqD, tauEmb_eq] <;> linarith

private lemma sqD_mul_WinvAL {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    -sqD D q * WinvAL = WinvAL * sqD D (tauEmb q) := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [WinvAL, sqD, tauEmb_eq] <;> linarith

private lemma embNeg_tauEmb {n : ℕ} (hn : 0 < n) {i : Fin 2} {q : B2} (hq : q ∈ EmbPos n i)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :
    embNeg n (tauEmb q) (sqD_sq (tauEmb_mem_EmbPos hq).1) α =
      conjW0 (embNeg n q (sqD_sq hq.1) (star α)) := by
  change ((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) (tauEmb q) =
    conjW0 (((((star α).re : ℚ) : B2) + (star α).im • sqD (-(n : ℤ)) q))
  rw [sqD_tauEmb (sqD_re (by omega : -(n : ℤ) < 0) hq.1)]
  ext <;> simp [conjW0_eq]

set_option maxHeartbeats 800000 in
private lemma bMinus_mul_Winv_mem_R1_basis (t u1 u2 u3 v1 v2 k : ℤ) (idx : Fin 4) :
    let a : ℤ := 4 * t + 1
    let v3 : ℤ := u1 + u2 + u3 - v1 - v2 + 4 * k
    let sq1 : B2 := ⟨0, ((a + 8 * u1 : ℤ) : ℚ), ((a + 8 * u2 : ℤ) : ℚ), ((a + 8 * u3 : ℤ) : ℚ)⟩
    let sq2 : B2 := ⟨0, ((a + 8 * v1 : ℤ) : ℚ), ((a + 8 * v2 : ℤ) : ℚ), ((a + 8 * v3 : ℤ) : ℚ)⟩
    let m0 : ℚ := (((a + 8 * u1) ^ 2 + (a + 8 * u2) ^ 2 + (a + 8 * u3) ^ 2 +
      ((a + 8 * v1) ^ 2 + (a + 8 * v2) ^ 2 + (a + 8 * v3) ^ 2) : ℤ) : ℚ) / 2
    (1 / 16 : ℚ) • ((m0 • basisR1 idx + sq1 * basisR1 idx * sq2) * w0AL) ∈ R1 := by
  intro a v3 sq1 sq2 m0
  fin_cases idx
  · refine ⟨![-4 * k + 2 * v2 + v1 + 8 * u3 * v2 + -2 * u2 + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + -(u1) + -8 * u1 * u2 + -16 * t * k + 8 * t * v2 + 4 * t * v1 + -8 * t * u2 + -4 * t * u1,
      v2 + -(v1) + 8 * u3 * v2 + -8 * u3 * v1 + -(u2) + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + u1 + 32 * u1 * k + -8 * u1 * v2 + -8 * u1 * v1 + 8 * u1 * u3 + 8 * u1 ^ 2 + 4 * t * v2 + -4 * t * v1 + -4 * t * u2 + 4 * t * u1,
      8 * k ^ 2 + -4 * v2 * k + v2 ^ 2 + -4 * v1 * k + v1 * v2 + v1 ^ 2 + -(u3 * v2) + u3 * v1 + 8 * u2 * k + -3 * u2 * v2 + -3 * u2 * v1 + u2 * u3 + 2 * u2 ^ 2 + u1 * v2 + -(u1 * v1) + -(u1 * u3) + u1 * u2,
      -8 * k ^ 2 + 4 * v2 * k + -(v2 ^ 2) + 4 * v1 * k + -(v1 * v2) + -(v1 ^ 2) + -(u3 * v2) + u3 * v1 + u2 * v2 + -(u2 * v1) + u2 * u3 + -8 * u1 * k + 3 * u1 * v2 + 3 * u1 * v1 + -(u1 * u3) + -(u1 * u2) + -2 * u1 ^ 2], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![-32 * k ^ 2 + -(v2) + 16 * v2 * k + -4 * v2 ^ 2 + v1 + 16 * v1 * k + -4 * v1 * v2 + -4 * v1 ^ 2 + -(u3) + -32 * u3 * k + 4 * u3 * v2 + 12 * u3 * v1 + -8 * u3 ^ 2 + -4 * u2 * v2 + 4 * u2 * v1 + -4 * u2 * u3 + u1 + 4 * u1 * v2 + 4 * u1 * v1 + -4 * u1 * u3 + 4 * u1 * u2 + -4 * t * v2 + 4 * t * v1 + -4 * t * u3 + 4 * t * u1,
      -4 * k + -64 * k ^ 2 + v2 + 32 * v2 * k + -8 * v2 ^ 2 + 2 * v1 + 32 * v1 * k + -8 * v1 * v2 + -8 * v1 ^ 2 + -2 * u3 + -64 * u3 * k + 16 * u3 * v2 + 24 * u3 * v1 + -16 * u3 ^ 2 + 8 * u2 * v1 + -8 * u2 * u3 + -(u1) + -32 * u1 * k + 16 * u1 * v2 + 8 * u1 * v1 + -16 * u1 * u3 + -8 * u1 ^ 2 + -16 * t * k + 4 * t * v2 + 8 * t * v1 + -8 * t * u3 + -4 * t * u1,
      8 * k ^ 2 + -4 * v2 * k + v2 ^ 2 + -4 * v1 * k + v1 * v2 + v1 ^ 2 + 8 * u3 * k + -3 * u3 * v2 + -3 * u3 * v1 + 2 * u3 ^ 2 + u2 * v2 + -(u2 * v1) + u2 * u3 + -(u1 * v2) + u1 * v1 + u1 * u3 + -(u1 * u2),
      16 * k ^ 2 + -8 * v2 * k + 2 * v2 ^ 2 + -8 * v1 * k + 2 * v1 * v2 + 2 * v1 ^ 2 + 8 * u3 * k + -2 * u3 * v2 + -4 * u3 * v1 + 2 * u3 ^ 2 + 8 * u1 * k + -4 * u1 * v2 + -2 * u1 * v1 + 2 * u1 * u3 + 2 * u1 ^ 2], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![-2 + -32 * k + -256 * k ^ 2 + 128 * v2 * k + -32 * v2 ^ 2 + 8 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -16 * u2 + -128 * u2 * k + 32 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -8 * u1 + -128 * u1 * k + 32 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -16 * t + -128 * t * k + 32 * t * v1 + -64 * t * u3 + -64 * t * u2 + -32 * t * u1 + -32 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + 4 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 12 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -12 * u2 + -128 * u2 * k + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -4 * u1 + -128 * u1 * k + 64 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + 16 * t * v2 + 48 * t * v1 + -64 * t * u3 + -48 * t * u2 + -16 * t * u1 + -16 * t ^ 2,
      4 * k + 32 * k ^ 2 + -(v2) + -16 * v2 * k + 4 * v2 ^ 2 + -2 * v1 + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -12 * u3 * v2 + -12 * u3 * v1 + 8 * u3 ^ 2 + 2 * u2 + 32 * u2 * k + -4 * u2 * v2 + -12 * u2 * v1 + 12 * u2 * u3 + 8 * u2 ^ 2 + -4 * u1 * v2 + -4 * u1 * v1 + 4 * u1 * u3 + 4 * u1 * u2 + 16 * t * k + -4 * t * v2 + -8 * t * v1 + 4 * t * u3 + 8 * t * u2,
      32 * k ^ 2 + v2 + -16 * v2 * k + 4 * v2 ^ 2 + -(v1) + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -4 * u3 * v2 + -12 * u3 * v1 + 8 * u3 ^ 2 + 4 * u2 * v2 + -4 * u2 * v1 + 4 * u2 * u3 + -(u1) + -4 * u1 * v2 + -4 * u1 * v1 + 4 * u1 * u3 + -4 * u1 * u2 + 4 * t * v2 + -4 * t * v1 + 4 * t * u3 + -4 * t * u1], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![1 + 4 * v2 + 4 * v1 + 4 * u2 + 32 * u2 * v1 + 4 * u1 + 32 * u1 * v2 + 8 * t + 16 * t * v2 + 16 * t * v1 + 16 * t * u2 + 16 * t * u1 + 16 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + 12 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 4 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -4 * u2 + -128 * u2 * k + 64 * u2 * v2 + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -12 * u1 + -128 * u1 * k + 64 * u1 * v2 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + 48 * t * v2 + 16 * t * v1 + -64 * t * u3 + -16 * t * u2 + -48 * t * u1 + -16 * t ^ 2,
      32 * k ^ 2 + -(v2) + -16 * v2 * k + 4 * v2 ^ 2 + v1 + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -12 * u3 * v2 + -4 * u3 * v1 + 8 * u3 ^ 2 + -(u2) + -4 * u2 * v2 + -4 * u2 * v1 + 4 * u2 * u3 + -4 * u1 * v2 + 4 * u1 * v1 + 4 * u1 * u3 + -4 * u1 * u2 + -4 * t * v2 + 4 * t * v1 + 4 * t * u3 + -4 * t * u2,
      4 * k + 32 * k ^ 2 + -2 * v2 + -16 * v2 * k + 4 * v2 ^ 2 + -(v1) + -16 * v1 * k + 4 * v1 * v2 + 4 * v1 ^ 2 + u3 + 32 * u3 * k + -12 * u3 * v2 + -12 * u3 * v1 + 8 * u3 ^ 2 + -4 * u2 * v2 + -4 * u2 * v1 + 4 * u2 * u3 + 2 * u1 + 32 * u1 * k + -12 * u1 * v2 + -4 * u1 * v1 + 12 * u1 * u3 + 4 * u1 * u2 + 8 * u1 ^ 2 + 16 * t * k + -8 * t * v2 + -4 * t * v1 + 4 * t * u3 + 8 * t * u1], ?_⟩
    rw [ofCoord_R1]; ext <;> simp [basisR1, TunnellQuaternions.omega, sq1, sq2, m0, w0AL, v3, a] <;> ring

set_option maxHeartbeats 800000 in
private lemma bMinus_mul_Winv_mem_R2_basis (t u1 u2 u3 v1 v2 k : ℤ) (idx : Fin 4) :
    let a : ℤ := 4 * t + 1
    let v3 : ℤ := u1 + u2 + u3 - v1 - v2 + 4 * k
    let sq1 : B2 := ⟨0, ((-3 * a + 8 * u1 : ℤ) : ℚ), ((-3 * a + 8 * u2 : ℤ) : ℚ), ((a + 8 * u3 : ℤ) : ℚ)⟩
    let sq2 : B2 := ⟨0, ((-3 * a + 8 * v1 : ℤ) : ℚ), ((-3 * a + 8 * v2 : ℤ) : ℚ), ((a + 8 * v3 : ℤ) : ℚ)⟩
    let m0 : ℚ := (((-3 * a + 8 * u1) ^ 2 + (-3 * a + 8 * u2) ^ 2 + (a + 8 * u3) ^ 2 +
      ((-3 * a + 8 * v1) ^ 2 + (-3 * a + 8 * v2) ^ 2 + (a + 8 * v3) ^ 2) : ℤ) : ℚ) / 2
    (1 / 16 : ℚ) • ((m0 • basisR2 idx + sq1 * basisR2 idx * sq2) * w0AL) ∈ R2 := by
  intro a v3 sq1 sq2 m0
  fin_cases idx
  · refine ⟨![12 * k + -2 * v2 + -3 * v1 + 8 * u3 * v2 + 2 * u2 + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + 3 * u1 + -8 * u1 * u2 + 48 * t * k + -8 * t * v2 + -12 * t * v1 + 8 * t * u2 + 12 * t * u1,
      v2 + -(v1) + 8 * u3 * v2 + -8 * u3 * v1 + -(u2) + -32 * u2 * k + 8 * u2 * v2 + 8 * u2 * v1 + -8 * u2 * u3 + -8 * u2 ^ 2 + u1 + 32 * u1 * k + -8 * u1 * v2 + -8 * u1 * v1 + 8 * u1 * u3 + 8 * u1 ^ 2 + 4 * t * v2 + -4 * t * v1 + -4 * t * u2 + 4 * t * u1,
      8 * k ^ 2 + -4 * v2 * k + v2 ^ 2 + -4 * v1 * k + v1 * v2 + v1 ^ 2 + 3 * u3 * v2 + -3 * u3 * v1 + -8 * u2 * k + u2 * v2 + u2 * v1 + -3 * u2 * u3 + -2 * u2 ^ 2 + 16 * u1 * k + -3 * u1 * v2 + -5 * u1 * v1 + 3 * u1 * u3 + u1 * u2 + 4 * u1 ^ 2,
      -8 * k ^ 2 + 4 * v2 * k + -(v2 ^ 2) + 4 * v1 * k + -(v1 * v2) + -(v1 ^ 2) + 3 * u3 * v2 + -3 * u3 * v1 + -16 * u2 * k + 5 * u2 * v2 + 3 * u2 * v1 + -3 * u2 * u3 + -4 * u2 ^ 2 + 8 * u1 * k + -(u1 * v2) + -(u1 * v1) + 3 * u1 * u3 + -(u1 * u2) + 2 * u1 ^ 2], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![96 * k ^ 2 + -5 * v2 + -48 * v2 * k + 12 * v2 ^ 2 + 5 * v1 + -48 * v1 * k + 12 * v1 * v2 + 12 * v1 ^ 2 + 3 * u3 + 96 * u3 * k + -28 * u3 * v2 + -20 * u3 * v1 + 24 * u3 ^ 2 + -4 * u2 + 64 * u2 * k + -4 * u2 * v2 + -28 * u2 * v1 + 28 * u2 * u3 + 16 * u2 ^ 2 + 5 * u1 + 64 * u1 * k + -28 * u1 * v2 + -28 * u1 * v1 + 28 * u1 * u3 + 20 * u1 * u2 + 16 * u1 ^ 2 + -20 * t * v2 + 20 * t * v1 + 12 * t * u3 + -16 * t * u2 + 20 * t * u1,
      12 * k + 192 * k ^ 2 + -3 * v2 + -96 * v2 * k + 24 * v2 ^ 2 + -2 * v1 + -96 * v1 * k + 24 * v1 * v2 + 24 * v1 ^ 2 + 6 * u3 + 192 * u3 * k + -48 * u3 * v2 + -40 * u3 * v1 + 48 * u3 ^ 2 + 4 * u2 + 128 * u2 * k + -32 * u2 * v2 + -56 * u2 * v1 + 56 * u2 * u3 + 32 * u2 ^ 2 + 3 * u1 + 96 * u1 * k + -48 * u1 * v2 + -24 * u1 * v1 + 48 * u1 * u3 + 32 * u1 * u2 + 24 * u1 ^ 2 + 48 * t * k + -12 * t * v2 + -8 * t * v1 + 24 * t * u3 + 16 * t * u2 + 12 * t * u1,
      72 * k ^ 2 + -36 * v2 * k + 9 * v2 ^ 2 + -36 * v1 * k + 9 * v1 * v2 + 9 * v1 ^ 2 + 72 * u3 * k + -15 * u3 * v2 + -15 * u3 * v1 + 18 * u3 ^ 2 + 48 * u2 * k + -11 * u2 * v2 + -21 * u2 * v1 + 21 * u2 * u3 + 12 * u2 ^ 2 + 48 * u1 * k + -21 * u1 * v2 + -11 * u1 * v1 + 21 * u1 * u3 + 15 * u1 * u2 + 12 * u1 ^ 2,
      80 * k ^ 2 + -40 * v2 * k + 10 * v2 ^ 2 + -40 * v1 * k + 10 * v1 * v2 + 10 * v1 ^ 2 + 72 * u3 * k + -18 * u3 * v2 + -12 * u3 * v1 + 18 * u3 ^ 2 + 64 * u2 * k + -16 * u2 * v2 + -24 * u2 * v1 + 24 * u2 * u3 + 16 * u2 ^ 2 + 40 * u1 * k + -20 * u1 * v2 + -10 * u1 * v1 + 18 * u1 * u3 + 16 * u1 * u2 + 10 * u1 ^ 2], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![-10 + -32 * k + -256 * k ^ 2 + 32 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 8 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + 16 * u2 + -128 * u2 * k + 32 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -8 * u1 + -128 * u1 * k + 32 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -80 * t + -128 * t * k + 128 * t * v2 + 32 * t * v1 + -64 * t * u3 + 64 * t * u2 + -32 * t * u1 + -160 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + 20 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + -4 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + 4 * u2 + -128 * u2 * k + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + -20 * u1 + -128 * u1 * k + 64 * u1 * v2 + 64 * u1 * v1 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + 80 * t * v2 + -16 * t * v1 + -64 * t * u3 + 16 * t * u2 + -80 * t * u1 + -16 * t ^ 2,
      -12 * k + -96 * k ^ 2 + 7 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + -2 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 20 * u3 * v2 + 20 * u3 * v1 + -24 * u3 ^ 2 + 2 * u2 + -32 * u2 * k + -4 * u2 * v2 + 20 * u2 * v1 + -20 * u2 * u3 + -8 * u2 ^ 2 + -8 * u1 + -64 * u1 * k + 28 * u1 * v2 + 28 * u1 * v1 + -28 * u1 * u3 + -12 * u1 * u2 + -16 * u1 ^ 2 + -48 * t * k + 28 * t * v2 + -8 * t * v1 + -12 * t * u3 + 8 * t * u2 + -32 * t * u1,
      -96 * k ^ 2 + 5 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + -5 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 28 * u3 * v2 + 20 * u3 * v1 + -24 * u3 ^ 2 + 4 * u2 + -64 * u2 * k + 4 * u2 * v2 + 28 * u2 * v1 + -28 * u2 * u3 + -16 * u2 ^ 2 + -5 * u1 + -64 * u1 * k + 28 * u1 * v2 + 28 * u1 * v1 + -28 * u1 * u3 + -20 * u1 * u2 + -16 * u1 ^ 2 + 20 * t * v2 + -20 * t * v1 + -12 * t * u3 + 16 * t * u2 + -20 * t * u1], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring
  · refine ⟨![9 + -12 * v2 + -12 * v1 + -12 * u2 + 32 * u2 * v1 + -12 * u1 + 32 * u1 * v2 + 72 * t + -48 * t * v2 + -48 * t * v1 + -48 * t * u2 + -48 * t * u1 + 144 * t ^ 2,
      -1 + -32 * k + -256 * k ^ 2 + -4 * v2 + 128 * v2 * k + -32 * v2 ^ 2 + 20 * v1 + 128 * v1 * k + -32 * v1 * v2 + -32 * v1 ^ 2 + -16 * u3 + -256 * u3 * k + 64 * u3 * v2 + 64 * u3 * v1 + -64 * u3 ^ 2 + -20 * u2 + -128 * u2 * k + 64 * u2 * v2 + 64 * u2 * v1 + -64 * u2 * u3 + -32 * u2 ^ 2 + 4 * u1 + -128 * u1 * k + 64 * u1 * v2 + -64 * u1 * u3 + -32 * u1 * u2 + -32 * u1 ^ 2 + -8 * t + -128 * t * k + -16 * t * v2 + 80 * t * v1 + -64 * t * u3 + -80 * t * u2 + 16 * t * u1 + -16 * t ^ 2,
      -96 * k ^ 2 + -5 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + 5 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 20 * u3 * v2 + 28 * u3 * v1 + -24 * u3 ^ 2 + -5 * u2 + -64 * u2 * k + 28 * u2 * v2 + 28 * u2 * v1 + -28 * u2 * u3 + -16 * u2 ^ 2 + 4 * u1 + -64 * u1 * k + 28 * u1 * v2 + 4 * u1 * v1 + -28 * u1 * u3 + -20 * u1 * u2 + -16 * u1 ^ 2 + -20 * t * v2 + 20 * t * v1 + -12 * t * u3 + -20 * t * u2 + 16 * t * u1,
      -12 * k + -96 * k ^ 2 + -2 * v2 + 48 * v2 * k + -12 * v2 ^ 2 + 7 * v1 + 48 * v1 * k + -12 * v1 * v2 + -12 * v1 ^ 2 + -3 * u3 + -96 * u3 * k + 20 * u3 * v2 + 20 * u3 * v1 + -24 * u3 ^ 2 + -8 * u2 + -64 * u2 * k + 28 * u2 * v2 + 28 * u2 * v1 + -28 * u2 * u3 + -16 * u2 ^ 2 + 2 * u1 + -32 * u1 * k + 20 * u1 * v2 + -4 * u1 * v1 + -20 * u1 * u3 + -12 * u1 * u2 + -8 * u1 ^ 2 + -48 * t * k + -8 * t * v2 + 28 * t * v1 + -12 * t * u3 + -32 * t * u2 + 8 * t * u1], ?_⟩
    rw [ofCoord_R2]; ext <;> simp [basisR2, sq1, sq2, m0, w0AL, v3, a] <;> ring

private lemma bMinus_mul_Winv_mem_R1_gen {m0 : ℤ} {a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ : ℤ} {sq₁ sq₂ b : B2}
    (hb : b ∈ R1) (ha₁ : a₁ % 4 = 1) (ha₂ : a₂ % 4 = 1)
    (hsq₁ : sq₁ = ⟨0, ((a₁ + 8 * u₁ : ℤ) : ℚ), ((a₁ + 8 * u₂ : ℤ) : ℚ), ((a₁ + 8 * u₃ : ℤ) : ℚ)⟩)
    (hsq₂ : sq₂ = ⟨0, ((a₂ + 8 * v₁ : ℤ) : ℚ), ((a₂ + 8 * v₂ : ℤ) : ℚ), ((a₂ + 8 * v₃ : ℤ) : ℚ)⟩)
    (hm₁ : m0 = (a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2)
    (hm₂ : m0 = (a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2) :
    (1 / 16 : ℚ) • (((m0 : ℚ) • b + sq₁ * b * sq₂) * w0AL) ∈ R1 := by
  have hd8 : (8 : ℤ) ∣ a₂ - a₁ := by
    have h16 : (16 : ℤ) ∣ 3 * (a₂ ^ 2 - a₁ ^ 2) := by
      refine ⟨(a₁ * (u₁ + u₂ + u₃) - a₂ * (v₁ + v₂ + v₃)) +
        4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2), ?_⟩
      linarith
    rcases (by omega : a₁ % 8 = 1 ∨ a₁ % 8 = 5) with h1 | h1 <;>
    rcases (by omega : a₂ % 8 = 1 ∨ a₂ % 8 = 5) with h2 | h2
    · exact ⟨(a₂ - a₁) / 8, by omega⟩
    · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 1 := ⟨a₁ / 8, by omega⟩
      obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 5 := ⟨a₂ / 8, by omega⟩
      obtain ⟨r, hr⟩ := h16
      have : 3 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (12 * q2 ^ 2 + 15 * q2 - 12 * q1 ^ 2 - 3 * q1 + 4) + 8 := by
        rw [hq1, hq2]; ring
      omega
    · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 5 := ⟨a₁ / 8, by omega⟩
      obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 1 := ⟨a₂ / 8, by omega⟩
      obtain ⟨r, hr⟩ := h16
      have : 3 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (12 * q2 ^ 2 + 3 * q2 - 12 * q1 ^ 2 - 15 * q1 - 5) + 8 := by
        rw [hq1, hq2]; ring
      omega
    · exact ⟨(a₂ - a₁) / 8, by omega⟩
  obtain ⟨d, hd⟩ := hd8
  have ha₂_eq : a₂ = a₁ + 8 * d := by linarith
  set v₁' := v₁ + d; set v₂' := v₂ + d; set v₃' := v₃ + d
  have hsq₂' : sq₂ = ⟨0, ((a₁ + 8 * v₁' : ℤ) : ℚ), ((a₁ + 8 * v₂' : ℤ) : ℚ), ((a₁ + 8 * v₃' : ℤ) : ℚ)⟩ := by
    rw [hsq₂, ha₂_eq]; ext <;> simp [v₁', v₂', v₃'] <;> ring
  have hm₂' : m0 = (a₁ + 8 * v₁') ^ 2 + (a₁ + 8 * v₂') ^ 2 + (a₁ + 8 * v₃') ^ 2 := by
    rw [hm₂, ha₂_eq]; dsimp only [v₁', v₂', v₃']; ring
  have hmod4 : (4 : ℤ) ∣ v₃' - (u₁ + u₂ + u₃ - v₁' - v₂') := by
    have h64 : (64 : ℤ) ∣ 16 * a₁ * (v₁' + v₂' + v₃' - (u₁ + u₂ + u₃)) := by
      refine ⟨u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁' ^ 2 - v₂' ^ 2 - v₃' ^ 2, ?_⟩
      linarith
    obtain ⟨r, hr⟩ := h64
    have h4a : (4 : ℤ) ∣ a₁ * (v₁' + v₂' + v₃' - (u₁ + u₂ + u₃)) := ⟨r, by linarith⟩
    have hcop : IsCoprime (4 : ℤ) a₁ := ⟨-(a₁ / 4), 1, by omega⟩
    have h4' := hcop.dvd_of_dvd_mul_left h4a
    obtain ⟨k, hk⟩ := h4'
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hmod4
  have hv₃'_eq : v₃' = u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℤ, a₁ = 4 * t + 1 := ⟨a₁ / 4, by omega⟩
  have hm0_avg : (m0 : ℚ) = (((4 * t + 1 + 8 * u₁) ^ 2 + (4 * t + 1 + 8 * u₂) ^ 2 +
      (4 * t + 1 + 8 * u₃) ^ 2 + ((4 * t + 1 + 8 * v₁') ^ 2 + (4 * t + 1 + 8 * v₂') ^ 2 +
      (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) / 2 := by
    have h2 : 2 * m0 = (4 * t + 1 + 8 * u₁) ^ 2 + (4 * t + 1 + 8 * u₂) ^ 2 +
        (4 * t + 1 + 8 * u₃) ^ 2 + ((4 * t + 1 + 8 * v₁') ^ 2 + (4 * t + 1 + 8 * v₂') ^ 2 +
        (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) := by
      rw [← hv₃'_eq, ← ht]; linarith
    have h2q : (2 : ℚ) * (m0 : ℚ) = (((4 * t + 1 + 8 * u₁) ^ 2 + (4 * t + 1 + 8 * u₂) ^ 2 +
        (4 * t + 1 + 8 * u₃) ^ 2 + ((4 * t + 1 + 8 * v₁') ^ 2 + (4 * t + 1 + 8 * v₂') ^ 2 +
        (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) := by exact_mod_cast h2
    linarith
  obtain ⟨cb, rfl⟩ := hb
  have hlin : (1 / 16 : ℚ) • (((m0 : ℚ) • ofCoord basisR1 cb + sq₁ * ofCoord basisR1 cb * sq₂) * w0AL) =
      ∑ idx : Fin 4, cb idx • ((1 / 16 : ℚ) • (((m0 : ℚ) • basisR1 idx + sq₁ * basisR1 idx * sq₂) * w0AL)) := by
    simp only [ofCoord, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_smul]
    rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [add_mul, smul_add, Algebra.smul_mul_assoc, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hlin]
  refine R1.sum_mem fun idx _ ↦ R1.smul_mem ?_ (cb idx)
  rw [hm0_avg, hsq₁, hsq₂', ht, hv₃'_eq]
  exact bMinus_mul_Winv_mem_R1_basis t u₁ u₂ u₃ v₁' v₂' k idx

private lemma D_bMinus_mul_Winv_mem_bimod {n : ℕ} (hn8 : n % 8 = 3) {i j : Fin 2}
    {q₁ q₂ b : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j) (hb : b ∈ bimod i j) :
    (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) ∈ bimod i j := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hD_bm : (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) =
      (1 / 16 : ℚ) • (((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) * w0AL) := by
    have hbm : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) q₁ q₂ b =
        (-1 / 2 : ℚ) • ((n : ℚ) • b + sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂) := by
      simp only [bMinus, Int.cast_neg, Int.cast_natCast, smul_smul, smul_add, smul_sub]
      have h1 : -(n : ℚ) * (1 / 2) = -1 / 2 * (n : ℚ) := by ring
      have h2 : -(n : ℚ) * (1 / 2 * (1 / -(n : ℚ))) = 1 / 2 := by field_simp
      rw [h1, h2]; ext <;> simp <;> ring
    rw [← Algebra.smul_mul_assoc, hbm, Algebra.smul_mul_assoc]
    have hw : (-1 / 2 : ℚ) • WinvAL = (1 / 16 : ℚ) • w0AL := by
      ext <;> simp [WinvAL, w0AL] <;> norm_num
    rw [← Algebra.mul_smul_comm, hw, Algebra.mul_smul_comm]
  have hcore10 : ∀ {p₁ p₂ b₀ : B2}, p₁ ∈ EmbPos n 1 → p₂ ∈ EmbPos n 0 → b₀ ∈ I12 →
      (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) p₁ p₂ b₀ * WinvAL) ∈ I12 := by
    intro p₁ p₂ b₀ hp₁ hp₂ hb₀
    set x := (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) p₁ p₂ b₀ * WinvAL)
    have h16x : (16 : ℤ) • x ∈ hurwitz := by
      have hbm_mem : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ ∈ bimod 1 0 := by
        have := D_smul_bMinus_mem (by omega : -(n : ℤ) % 2 = 1 ∨ -(n : ℤ) % 2 = -1) hp₁.1 hp₂.1 hb₀
        simpa [← Int.cast_smul_eq_zsmul ℚ] using this
      have hbm_hur : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ ∈ hurwitz :=
        bimod_le_hurwitz 1 0 hbm_mem
      have heq : (16 : ℤ) • x = (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ * (-(2 : ℤ) • w0AL) := by
        dsimp only [x]
        rw [← Algebra.smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
          ← Algebra.mul_smul_comm]
        congr 1; ext <;> simp [WinvAL, w0AL] <;> norm_num
      rw [heq]
      have hw0_hur : w0AL ∈ hurwitz := ⟨![0, 1, -1, 0], by rw [ofCoord_hurB]; ext <;> simp [w0AL]⟩
      exact hurwitz.mul_mem hbm_hur (hurwitz.smul_mem hw0_hur (-2))
    obtain ⟨a₁, u₁, u₂, u₃, s₁, ha₁, hsq₁, hm₁, _⟩ := sqD_coords_R2_conj hn8 hp₁
    obtain ⟨a₂, v₁, v₂, v₃, s₂, ha₂, hsq₂, hm₂, _⟩ := sqD_coords_R1 hn8 hp₂
    have hsg_b₀ : star gConj * b₀ ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hb₀).2
    have h5sq₂ : (5 : ℚ) • sqD (-(n : ℤ)) p₂ =
        ⟨0, (((5 * a₂) + 8 * (5 * v₁) : ℤ) : ℚ), (((5 * a₂) + 8 * (5 * v₂) : ℤ) : ℚ),
          (((5 * a₂) + 8 * (5 * v₃) : ℤ) : ℚ)⟩ := by
      rw [hsq₂]; ext <;> simp <;> ring
    have hn_sq₁ : 25 * (n : ℤ) = (a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 := by
      have h1 : nrd (star gConj * sqD (-(n : ℤ)) p₁ * gConj) = 25 * (n : ℚ) := by
        rw [nrd_mul_B2', nrd_mul_B2', nrd_sqD (by omega : -(n : ℤ) < 0) hp₁.1,
          show nrd (star gConj) = 5 by simp [nrd, gConj]; norm_num,
          show nrd gConj = 5 by simp [nrd, gConj]; norm_num]
        push_cast; ring
      rw [hsq₁, nrd] at h1; dsimp only at h1
      exact_mod_cast (by push_cast at h1 ⊢; linarith :
        ((25 * (n : ℤ) : ℤ) : ℚ) = (((a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 : ℤ) : ℚ))
    have hn_sq₂ : 25 * (n : ℤ) =
        (5 * a₂ + 8 * (5 * v₁)) ^ 2 + (5 * a₂ + 8 * (5 * v₂)) ^ 2 + (5 * a₂ + 8 * (5 * v₃)) ^ 2 := by
      have h1 : nrd (sqD (-(n : ℤ)) p₂) = (n : ℚ) := by
        rw [nrd_sqD (by omega : -(n : ℤ) < 0) hp₂.1]; push_cast; ring
      rw [hsq₂, nrd] at h1; dsimp only at h1
      have h1' : (n : ℤ) = (a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 := by
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((n : ℤ) : ℚ) = (((a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 : ℤ) : ℚ))
      linear_combination 25 * h1'
    have hR1 := bMinus_mul_Winv_mem_R1_gen hsg_b₀ ha₁ (by omega : 5 * a₂ % 4 = 1)
      hsq₁ h5sq₂ hn_sq₁ hn_sq₂
    have h25_eq : (25 : ℤ) • (star gConj * x) =
        (1 / 16 : ℚ) • ((((25 * (n : ℤ) : ℤ) : ℚ) • (star gConj * b₀) +
          (star gConj * sqD (-(n : ℤ)) p₁ * gConj) * (star gConj * b₀) * ((5 : ℚ) • sqD (-(n : ℤ)) p₂)) * w0AL) := by
      have hbm_x : x = (1 / 16 : ℚ) • (((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) * w0AL) := by
        dsimp only [x]
        have hbm : (-(n : ℤ) : ℚ) • bMinus (-(n : ℤ)) p₁ p₂ b₀ =
            (-1 / 2 : ℚ) • ((n : ℚ) • b₀ + sqD (-(n : ℤ)) p₁ * b₀ * sqD (-(n : ℤ)) p₂) := by
          simp only [bMinus, Int.cast_neg, Int.cast_natCast, smul_smul, smul_add, smul_sub]
          have h1 : -(n : ℚ) * (1 / 2) = -1 / 2 * (n : ℚ) := by ring
          have h2 : -(n : ℚ) * (1 / 2 * (1 / -(n : ℚ))) = 1 / 2 := by field_simp
          rw [h1, h2]; ext <;> simp <;> ring
        rw [← Algebra.smul_mul_assoc, hbm, Algebra.smul_mul_assoc]
        have hw : (-1 / 2 : ℚ) • WinvAL = (1 / 16 : ℚ) • w0AL := by
          ext <;> simp [WinvAL, w0AL] <;> norm_num
        rw [← Algebra.mul_smul_comm, hw, Algebra.mul_smul_comm]
      have h5g : gConj * star gConj = (5 : ℚ) • (1 : B2) := by
        rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
      rw [hbm_x, ← Int.cast_smul_eq_zsmul ℚ]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, smul_smul,
        mul_assoc, ← mul_assoc gConj (star gConj), h5g, one_mul]
      push_cast; simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have h25_R1 : (25 : ℤ) • (star gConj * x) ∈ R1 := by rw [h25_eq]; exact hR1
    have h125_hur : (125 : ℤ) • x ∈ hurwitz := by
      have heq : (125 : ℤ) • x = gConj * ((25 : ℤ) • (star gConj * x)) := by
        have h5g : gConj * star gConj = (5 : ℚ) • (1 : B2) := by
          rw [rat_smul_one_B2]; ext <;> simp [gConj]; norm_num
        calc (125 : ℤ) • x = ((5 : ℚ) * (25 : ℚ)) • x := by
              rw [← Int.cast_smul_eq_zsmul ℚ]; congr 1; norm_num
          _ = (5 : ℚ) • ((25 : ℚ) • x) := by rw [mul_smul]
          _ = (gConj * star gConj) * ((25 : ℚ) • x) := by
              rw [h5g, Algebra.smul_mul_assoc, one_mul]
          _ = gConj * ((25 : ℤ) • (star gConj * x)) := by
              rw [mul_assoc, Algebra.mul_smul_comm]; congr 1
      rw [heq]; exact hurwitz.mul_mem gConj_mem_hurwitz (R1_le_hurwitz h25_R1)
    have hx_hur : x ∈ hurwitz := by
      have hlin : x = (5 : ℤ) • ((125 : ℤ) • x) + (-39 : ℤ) • ((16 : ℤ) • x) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have h1 : (5 : ℤ) * 125 + (-39 : ℤ) * 16 = 1 := by norm_num
        rw [h1, one_zsmul]
      rw [hlin]
      exact hurwitz.add_mem (hurwitz.smul_mem h125_hur 5) (hurwitz.smul_mem h16x (-39))
    rw [mem_I12_iff_star_mul_mem_R1]
    exact ⟨hx_hur, mem_ord_of_odd_zsmul (i := 0) ⟨12, by ring⟩
      (hurwitz.mul_mem (star_mem_hurwitz gConj_mem_hurwitz) hx_hur) h25_R1⟩
  fin_cases i <;> fin_cases j
  · rw [hD_bm]
    obtain ⟨a₁, u₁, u₂, u₃, _, ha₁, hsq₁, _, _⟩ := sqD_coords_R1 hn8 hq₁
    obtain ⟨a₂, v₁, v₂, v₃, _, ha₂, hsq₂, _, _⟩ := sqD_coords_R1 hn8 hq₂
    have hm₁ : (n : ℤ) = (a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 := by
      have h1 := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1
      rw [hsq₁, nrd] at h1; dsimp only at h1
      exact_mod_cast (by push_cast at h1 ⊢; linarith :
        ((n : ℤ) : ℚ) = (((a₁ + 8 * u₁) ^ 2 + (a₁ + 8 * u₂) ^ 2 + (a₁ + 8 * u₃) ^ 2 : ℤ) : ℚ))
    have hm₂ : (n : ℤ) = (a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 := by
      have h1 := nrd_sqD (by omega : -(n : ℤ) < 0) hq₂.1
      rw [hsq₂, nrd] at h1; dsimp only at h1
      exact_mod_cast (by push_cast at h1 ⊢; linarith :
        ((n : ℤ) : ℚ) = (((a₂ + 8 * v₁) ^ 2 + (a₂ + 8 * v₂) ^ 2 + (a₂ + 8 * v₃) ^ 2 : ℤ) : ℚ))
    exact bMinus_mul_Winv_mem_R1_gen hb ha₁ ha₂ hsq₁ hsq₂ hm₁ hm₂
  · -- `(0, 1)`: reduce to `(1, 0)` via `star` + `conjW0`!
    rcases hb with ⟨b₀, hb₀, rfl⟩
    have hres := hcore10 hq₂ hq₁ hb₀
    have hconj := conjW0_mem_I12 hres
    refine ⟨-conjW0 ((-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₂ q₁ b₀ * WinvAL)),
      I12.neg_mem hconj, ?_⟩
    have h1 : star (-conjW0 ((-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₂ q₁ b₀ * WinvAL))) =
        (-(n : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ (star b₀) * WinvAL) := by
      have hsv₁ : star (sqD (-(n : ℤ)) q₁) = -sqD (-(n : ℤ)) q₁ := by
        ext <;> simp [sqD_re (by omega : -(n : ℤ) < 0) hq₁.1]
      have hsv₂ : star (sqD (-(n : ℤ)) q₂) = -sqD (-(n : ℤ)) q₂ := by
        ext <;> simp [sqD_re (by omega : -(n : ℤ) < 0) hq₂.1]
      have hsb : star (bMinus (-(n : ℤ)) q₂ q₁ b₀) = bMinus (-(n : ℤ)) q₁ q₂ (star b₀) := by
        simp only [bMinus, Quaternion.star_smul, star_sub, star_mul, hsv₁, hsv₂,
          neg_mul, mul_neg, neg_neg, mul_assoc]
      have hcw : ∀ x : B2, star (-conjW0 (x * WinvAL)) = star x * WinvAL := fun x ↦ by
        ext <;> simp [conjW0_eq, WinvAL] <;> ring
      rw [← Algebra.smul_mul_assoc, hcw, Quaternion.star_smul, hsb, Algebra.smul_mul_assoc]
    exact h1
  · exact hcore10 hq₁ hq₂ hb
  · -- `(1, 1)` (`R2`): use `bMinus_mul_Winv_mem_R2_basis` directly!
    rw [hD_bm]
    have hcoords_R2 : ∀ {p : B2}, p ∈ EmbPos n 1 →
        ∃ a u₁ u₂ u₃ : ℤ, a % 4 = 1 ∧
          sqD (-(n : ℤ)) p = ⟨0, ((-3 * a + 8 * u₁ : ℤ) : ℚ), ((-3 * a + 8 * u₂ : ℤ) : ℚ), ((a + 8 * u₃ : ℤ) : ℚ)⟩ ∧
          (n : ℤ) = (-3 * a + 8 * u₁) ^ 2 + (-3 * a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 := by
      intro p hp
      obtain ⟨x, hx⟩ := hp.1.1
      have hre := sqD_re (by omega : -(n : ℤ) < 0) hp.1
      have hx0 : (x 0 : ℚ) = (x 1 : ℚ) / 2 - (n : ℚ) / 2 := by
        have : (2 * ((x 0 : ℚ) - (x 1 : ℚ) / 2) - (-(n : ℤ) : ℚ)) = 0 := by
          simpa [sqD, ← hx, ofCoord_R2] using hre
        push_cast at this; linarith
      have hsq : sqD (-(n : ℤ)) p = ⟨0, ((-3 * x 1 + 8 * x 2 : ℤ) : ℚ),
          ((-3 * x 1 + 8 * x 3 : ℤ) : ℚ), ((x 1 : ℤ) : ℚ)⟩ := by
        ext
        · exact hre
        · rw [← hx, ofCoord_R2]; simp [sqD]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD]; ring
      obtain ⟨z, hz, hz4⟩ := hp.2
      have hx1_mod4 : x 1 % 4 = 1 := by
        have : (-3 * x 1 + 8 * x 2 : ℤ) = z := by
          exact_mod_cast (by rw [← hz, hsq] : ((-3 * x 1 + 8 * x 2 : ℤ) : ℚ) = (z : ℚ))
        omega
      have hn_eq : (n : ℤ) = (-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1 + 8 * 0) ^ 2 := by
        have h1 := nrd_sqD (by omega : -(n : ℤ) < 0) hp.1
        rw [hsq, nrd] at h1; dsimp only at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((n : ℤ) : ℚ) = (((-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1 + 8 * 0) ^ 2 : ℤ) : ℚ))
      exact ⟨x 1, x 2, x 3, 0, hx1_mod4, by simpa using hsq, hn_eq⟩
    obtain ⟨a₁, u₁, u₂, u₃, ha₁, hsq₁, hm₁⟩ := hcoords_R2 hq₁
    obtain ⟨a₂, v₁, v₂, v₃, ha₂, hsq₂, hm₂⟩ := hcoords_R2 hq₂
    have hd8 : (8 : ℤ) ∣ a₂ - a₁ := by
      have h16 : (16 : ℤ) ∣ 19 * (a₂ ^ 2 - a₁ ^ 2) := by
        refine ⟨(a₁ * (-3 * u₁ - 3 * u₂ + u₃) - a₂ * (-3 * v₁ - 3 * v₂ + v₃)) +
          4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2), ?_⟩
        linarith
      rcases (by omega : a₁ % 8 = 1 ∨ a₁ % 8 = 5) with h1 | h1 <;>
      rcases (by omega : a₂ % 8 = 1 ∨ a₂ % 8 = 5) with h2 | h2
      · exact ⟨(a₂ - a₁) / 8, by omega⟩
      · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 1 := ⟨a₁ / 8, by omega⟩
        obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 5 := ⟨a₂ / 8, by omega⟩
        obtain ⟨r, hr⟩ := h16
        have : 19 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (76 * q2 ^ 2 + 95 * q2 - 76 * q1 ^ 2 - 19 * q1 + 28) + 8 := by
          rw [hq1, hq2]; ring
        omega
      · exfalso; obtain ⟨q1, hq1⟩ : ∃ q, a₁ = 8 * q + 5 := ⟨a₁ / 8, by omega⟩
        obtain ⟨q2, hq2⟩ : ∃ q, a₂ = 8 * q + 1 := ⟨a₂ / 8, by omega⟩
        obtain ⟨r, hr⟩ := h16
        have : 19 * (a₂ ^ 2 - a₁ ^ 2) = 16 * (76 * q2 ^ 2 + 19 * q2 - 76 * q1 ^ 2 - 95 * q1 - 29) + 8 := by
          rw [hq1, hq2]; ring
        omega
      · exact ⟨(a₂ - a₁) / 8, by omega⟩
    obtain ⟨d, hd⟩ := hd8
    have ha₂_eq : a₂ = a₁ + 8 * d := by linarith
    set v₁' := v₁ - 3 * d; set v₂' := v₂ - 3 * d; set v₃' := v₃ + d
    have hsq₂' : sqD (-(n : ℤ)) q₂ =
        ⟨0, ((-3 * a₁ + 8 * v₁' : ℤ) : ℚ), ((-3 * a₁ + 8 * v₂' : ℤ) : ℚ), ((a₁ + 8 * v₃' : ℤ) : ℚ)⟩ := by
      rw [hsq₂, ha₂_eq]; ext <;> simp [v₁', v₂', v₃'] <;> ring
    have hm₂' : (n : ℤ) = (-3 * a₁ + 8 * v₁') ^ 2 + (-3 * a₁ + 8 * v₂') ^ 2 + (a₁ + 8 * v₃') ^ 2 := by
      rw [hm₂, ha₂_eq]; dsimp only [v₁', v₂', v₃']; ring
    have hmod4 : (4 : ℤ) ∣ v₃' - (u₁ + u₂ + u₃ - v₁' - v₂') := by
      have h64 : (64 : ℤ) ∣ 16 * a₁ * (-3 * v₁' - 3 * v₂' + v₃' - (-3 * u₁ - 3 * u₂ + u₃)) := by
        refine ⟨u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - v₁' ^ 2 - v₂' ^ 2 - v₃' ^ 2, ?_⟩
        linarith
      obtain ⟨r, hr⟩ := h64
      have h4a : (4 : ℤ) ∣ a₁ * (-3 * v₁' - 3 * v₂' + v₃' - (-3 * u₁ - 3 * u₂ + u₃)) := ⟨r, by linarith⟩
      have hcop : IsCoprime (4 : ℤ) a₁ := ⟨-(a₁ / 4), 1, by omega⟩
      obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left h4a
      exact ⟨k + (v₁' + v₂' - u₁ - u₂), by linarith⟩
    obtain ⟨k, hk⟩ := hmod4
    have hv₃'_eq : v₃' = u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℤ, a₁ = 4 * t + 1 := ⟨a₁ / 4, by omega⟩
    have hm0_avg : (n : ℚ) = (((-3 * (4 * t + 1) + 8 * u₁) ^ 2 + (-3 * (4 * t + 1) + 8 * u₂) ^ 2 +
        (4 * t + 1 + 8 * u₃) ^ 2 + ((-3 * (4 * t + 1) + 8 * v₁') ^ 2 + (-3 * (4 * t + 1) + 8 * v₂') ^ 2 +
        (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) / 2 := by
      have h2 : 2 * (n : ℤ) = (-3 * (4 * t + 1) + 8 * u₁) ^ 2 + (-3 * (4 * t + 1) + 8 * u₂) ^ 2 +
          (4 * t + 1 + 8 * u₃) ^ 2 + ((-3 * (4 * t + 1) + 8 * v₁') ^ 2 + (-3 * (4 * t + 1) + 8 * v₂') ^ 2 +
          (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) := by
        rw [← hv₃'_eq, ← ht]; linarith
      have h2q : (2 : ℚ) * (n : ℚ) = (((-3 * (4 * t + 1) + 8 * u₁) ^ 2 + (-3 * (4 * t + 1) + 8 * u₂) ^ 2 +
          (4 * t + 1 + 8 * u₃) ^ 2 + ((-3 * (4 * t + 1) + 8 * v₁') ^ 2 + (-3 * (4 * t + 1) + 8 * v₂') ^ 2 +
          (4 * t + 1 + 8 * (u₁ + u₂ + u₃ - v₁' - v₂' + 4 * k)) ^ 2) : ℤ) : ℚ) := by exact_mod_cast h2
      linarith
    obtain ⟨cb, rfl⟩ := hb
    have hlin : (1 / 16 : ℚ) • (((n : ℚ) • ofCoord basisR2 cb +
        sqD (-(n : ℤ)) q₁ * ofCoord basisR2 cb * sqD (-(n : ℤ)) q₂) * w0AL) =
        ∑ idx : Fin 4, cb idx • ((1 / 16 : ℚ) • (((n : ℚ) • basisR2 idx +
          sqD (-(n : ℤ)) q₁ * basisR2 idx * sqD (-(n : ℤ)) q₂) * w0AL)) := by
      simp only [ofCoord, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul,
        ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_smul]
      rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [add_mul, smul_add, Algebra.smul_mul_assoc, smul_smul]
      congr 1 <;> congr 1 <;> ring
    rw [hlin]
    refine R2.sum_mem fun idx _ ↦ R2.smul_mem ?_ (cb idx)
    rw [hm0_avg, hsq₁, hsq₂', ht, hv₃'_eq]
    exact bMinus_mul_Winv_mem_R2_basis t u₁ u₂ u₃ v₁' v₂' k idx

private def tauX (n : ℕ) : X n → X n :=
  Quotient.lift (fun a ↦ Quotient.mk (EmbPosEquiv n) ⟨a.1, tauEmb a.2.1, tauEmb_mem_EmbPos a.2.2⟩) <| by
    rintro ⟨i, q₁, hq₁⟩ ⟨j, q₂, hq₂⟩ ⟨hij, u, hu, hnu, hconj⟩
    dsimp only at hij hconj
    subst hij
    apply Quotient.sound
    refine ⟨rfl, conjW0 u, conjW0_mem_ord hu, by rwa [nrd_conjW0], ?_⟩
    change conjW0 u * tauEmb q₁ * star (conjW0 u) = tauEmb q₂
    rw [← conjW0_star, tauEmb, tauEmb, ← conjW0_mul, ← conjW0_mul]
    congr 1
    have h1 := congrArg star hconj
    simpa [star_mul, star_star, mul_assoc] using h1

private lemma tauX_invol (n : ℕ) (x : X n) : tauX n (tauX n x) = x := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    apply Quotient.sound
    refine ⟨rfl, 1, (ord i).one_mem, by simp [nrd], ?_⟩
    simp [tauEmb_invol]

private noncomputable def starOK {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ≃+* 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) :=
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hstar_int : ∀ x : K, IsIntegral ℤ x → IsIntegral ℤ (star x) := fun x hx ↦ by
    obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 x).mp hx
    rw [isIntegral_quadratic_iff hn_sq hn8]
    refine ⟨a + b, -b, ?_⟩
    rw [hab]
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w]
    dsimp only [K]
    ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.star_mk,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; ring
  { toFun := fun α ↦ ⟨star (α : K), hstar_int α (NumberField.RingOfIntegers.isIntegral α).algebraMap⟩
    invFun := fun α ↦ ⟨star (α : K), hstar_int α (NumberField.RingOfIntegers.isIntegral α).algebraMap⟩
    left_inv := fun α ↦ Subtype.ext (star_star (α : K))
    right_inv := fun α ↦ Subtype.ext (star_star (α : K))
    map_mul' := fun α β ↦ Subtype.ext (by
      change star ((α : K) * (β : K)) = star (α : K) * star (β : K)
      rw [star_mul, mul_comm])
    map_add' := fun α β ↦ Subtype.ext (by
      change star ((α : K) + (β : K)) = star (α : K) + star (β : K)
      rw [star_add]) }

private lemma coe_starOK {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    ((starOK hn_sq hn8 α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
      QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) = star (α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) := rfl

private lemma starOK_invol {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    starOK hn_sq hn8 (starOK hn_sq hn8 α) = α :=
  Subtype.ext (star_star _)

private noncomputable def starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :=
  I.map (starOK hn_sq hn8).toRingHom

private lemma mem_starIdeal_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    α ∈ starIdeal hn_sq hn8 I ↔ starOK hn_sq hn8 α ∈ I := by
  unfold starIdeal
  rw [Ideal.mem_map_iff_of_surjective (starOK hn_sq hn8).toRingHom (starOK hn_sq hn8).surjective]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    change starOK hn_sq hn8 (starOK hn_sq hn8 β) ∈ I
    rwa [starOK_invol]
  · intro h
    exact ⟨starOK hn_sq hn8 α, h, (starOK hn_sq hn8).right_inv α⟩

private lemma starIdeal_mul {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I J : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    starIdeal hn_sq hn8 (I * J) = starIdeal hn_sq hn8 I * starIdeal hn_sq hn8 J :=
  Ideal.map_mul _ I J

private lemma starIdeal_span_int {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (m : ℕ) :
    starIdeal hn_sq hn8 (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}) =
      Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} := by
  simp only [starIdeal, Ideal.map_span, Set.image_singleton, map_natCast]

private lemma absNorm_starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    Ideal.absNorm (starIdeal hn_sq hn8 I) = Ideal.absNorm I := by
  let e := starOK hn_sq hn8
  let qEquiv : (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ⧸ I) ≃+*
      (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0) ⧸ starIdeal hn_sq hn8 I) :=
    Ideal.quotientEquiv I (starIdeal hn_sq hn8 I) e rfl
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  exact (Nat.card_congr qEquiv.toEquiv).symm

private lemma mul_starIdeal_prime {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    {𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))}
    (h𝔭_ne : 𝔭 ≠ ⊥) (h𝔭_prime : 𝔭.IsPrime) :
    𝔭 * starIdeal hn_sq hn8 𝔭 = Ideal.span {(Ideal.absNorm 𝔭 : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have h𝔭_max : 𝔭.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne
  have hN_pos : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne)
  have hN_gt1 : 1 < Ideal.absNorm 𝔭 := by
    by_contra hle
    exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
  have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔭 := ⟨Ideal.absNorm 𝔭, hN_gt1, Ideal.absNorm_mem 𝔭⟩
  classical
  let p := Nat.find hex
  have hp_spec := Nat.find_spec hex
  have hp_gt1 : 1 < p := hp_spec.1
  have hp_mem : (p : 𝓞 K) ∈ 𝔭 := hp_spec.2
  have hp_prime : p.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_gt1, fun d hd1 hd_lt hdvd ↦ ?_⟩
    obtain ⟨m, hm⟩ := hdvd
    have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔭 := by
      have : (p : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
      rwa [← this]
    rcases h𝔭_prime.mem_or_mem hmul with h | h
    · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
    · have hm1 : 1 < m := by nlinarith
      have hm_lt : m < p := by nlinarith
      exact Nat.find_min hex hm_lt ⟨hm1, h⟩
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hpeq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by norm_cast
    rw [hpeq, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
      have := NumberField.RingOfIntegers.rank K
      rw [QuadraticAlgebra.finrank_eq_two] at this
      exact_mod_cast this
    rw [hfin]; simp
  obtain ⟨𝔮, h𝔮⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
  have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    have := congrArg Ideal.absNorm h𝔮
    rw [map_mul, hnorm_p] at this
    exact this.symm
  have hdvd_p2 : Ideal.absNorm 𝔭 ∣ p ^ 2 := ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩
  rcases (Nat.dvd_prime_pow hp_prime).mp hdvd_p2 with ⟨k, hk_le, hk_eq⟩
  have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
  have hisPrime_of_norm : ∀ (I : Ideal (𝓞 K)), Ideal.absNorm I = p → I.IsPrime := by
    intro I hInorm
    have hI_ne_top : I ≠ ⊤ := by
      intro ht; rw [ht, Ideal.absNorm_top] at hInorm; exact hp_prime.ne_one hInorm.symm
    refine Ideal.IsMaximal.isPrime ⟨⟨hI_ne_top, fun J hIJ ↦ ?_⟩⟩
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hIJ.le
    have hmul := congrArg Ideal.absNorm hL
    rw [map_mul, hInorm] at hmul
    rcases (Nat.dvd_prime hp_prime).mp ⟨Ideal.absNorm L, hmul⟩ with h1 | h2
    · exact Ideal.absNorm_eq_one_iff.mp h1
    · exfalso
      have hL1 : Ideal.absNorm L = 1 := by rw [h2] at hmul; nlinarith [hp_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
      exact hIJ.ne hL
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · simp only [pow_one] at hk_eq
    have h𝔮_norm : Ideal.absNorm 𝔮 = p := by
      rw [hk_eq] at hprod_norm; nlinarith [hp_prime.two_le]
    have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
      intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮_norm; exact hp_prime.ne_zero h𝔮_norm.symm
    have h𝔮_prime : 𝔮.IsPrime := hisPrime_of_norm 𝔮 h𝔮_norm
    have hstar_ne : starIdeal hn_sq hn8 𝔭 ≠ ⊥ := by
      intro hb; have := absNorm_starIdeal hn_sq hn8 𝔭
      rw [hb, Ideal.absNorm_bot, hk_eq] at this; exact hp_prime.ne_zero this.symm
    have hstar_dvd : starIdeal hn_sq hn8 𝔭 ∣ 𝔭 * 𝔮 := by
      rw [← h𝔮, ← starIdeal_span_int hn_sq hn8 p, h𝔮, starIdeal_mul]
      exact dvd_mul_right _ _
    have hstar_prime : (starIdeal hn_sq hn8 𝔭).IsPrime :=
      hisPrime_of_norm (starIdeal hn_sq hn8 𝔭) (by rw [absNorm_starIdeal, hk_eq])
    rw [Ideal.dvd_iff_le] at hstar_dvd
    rcases hstar_prime.mul_le.mp hstar_dvd with hle | hle
    · have heq : starIdeal hn_sq hn8 𝔭 = 𝔭 :=
        le_antisymm ((h𝔭_prime.isMaximal h𝔭_ne).eq_of_le hstar_prime.ne_top hle).symm.le hle
      by_cases h𝔭𝔮 : 𝔭 = 𝔮
      · rw [heq, hk_eq, h𝔮, h𝔭𝔮]
      · exfalso
        have hcop : 𝔭 + 𝔮 = ⊤ := by
          by_contra hne
          have h1 : 𝔭 = 𝔭 + 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le hne le_sup_left
          have h2 : 𝔮 ≤ 𝔭 := h1.symm ▸ le_sup_right
          exact h𝔭𝔮 ((h𝔮_prime.isMaximal h𝔮_ne_bot).eq_of_le h𝔭_prime.ne_top h2).symm
        -- Actually simpler: `𝔭` and `𝔮` are distinct maximal ideals, so `𝔭 ⊓ 𝔮 = 𝔭 * 𝔮 = (p)`!
        have hinf : 𝔭 ⊓ 𝔮 = Ideal.span {(p : 𝓞 K)} := by
          rw [h𝔮]
          exact le_antisymm (by
            have h1 : (𝔭 ⊓ 𝔮) * (𝔭 + 𝔮) ≤ 𝔭 * 𝔮 := by
              rw [mul_add]
              exact sup_le (by rw [mul_comm]; exact Ideal.mul_mono_right inf_le_right)
                (Ideal.mul_mono_left inf_le_left)
            rw [hcop, Ideal.mul_top] at h1; exact h1) (le_inf Ideal.mul_le_left Ideal.mul_le_right)
        -- For every `x ∈ 𝓞 K`, `x - starOK x ∈ 𝔭` AND `∈ 𝔮`, because `|𝓞 K / 𝔭| = p`!
        have hfix_mod : ∀ (𝔓 : Ideal (𝓞 K)), Ideal.absNorm 𝔓 = p →
            starIdeal hn_sq hn8 𝔓 = 𝔓 → ∀ x : 𝓞 K, x - starOK hn_sq hn8 x ∈ 𝔓 := by
          intro 𝔓 hPnorm hPstar x
          have hcard : Nat.card (𝓞 K ⧸ 𝔓) = p := by rw [← hPnorm, Ideal.absNorm_apply]; rfl
          have : Finite (𝓞 K ⧸ 𝔓) := Nat.finite_of_card_ne_zero (hcard ▸ hp_prime.ne_zero)
          have : Fintype (𝓞 K ⧸ 𝔓) := Fintype.ofFinite _
          -- In `𝓞 K / 𝔓` of prime size `p`, `ℤ → 𝓞 K / 𝔓` is surjective!
          have hsurj : Function.Surjective (Int.cast : ℤ → 𝓞 K ⧸ 𝔓) := by
            have hchar : (p : 𝓞 K ⧸ 𝔓) = 0 := by
              have hmem : (p : 𝓞 K) ∈ 𝔓 := by rw [← hPnorm]; exact Ideal.absNorm_mem 𝔓
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
            have hinj : Function.Injective (fun k : Fin p ↦ ((k : ℕ) : 𝓞 K ⧸ 𝔓)) := by
              intro a b hab
              by_contra hne
              have hd : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) ∈ 𝔓 := by
                have hsub : ((a : ℤ) - (b : ℤ) : 𝓞 K) ∈ 𝔓 := by
                  rw [← Ideal.Quotient.eq_zero_iff_mem]; push_cast; exact sub_eq_zero.mpr hab
                rcases le_total (a : ℤ) (b : ℤ) with hle | hle
                · have hneg : ((b : ℤ) - (a : ℤ) : 𝓞 K) ∈ 𝔓 := by
                    simpa using 𝔓.neg_mem hsub
                  have : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) = ((b : ℤ) - (a : ℤ) : 𝓞 K) := by
                    have hba : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
                    have hcast : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) =
                        (((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) : 𝓞 K) := (Int.cast_natCast _).symm
                    rw [hcast, hba]; push_cast; rfl
                  rwa [this]
                · have : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) = ((a : ℤ) - (b : ℤ) : 𝓞 K) := by
                    have hab' : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
                    have hcast : ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : 𝓞 K) =
                        (((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℤ) : 𝓞 K) := (Int.cast_natCast _).symm
                    rw [hcast, hab']; push_cast; rfl
                  rwa [this]
              set d := Int.natAbs ((a : ℤ) - (b : ℤ))
              have hd_pos : 0 < d := by omega
              have hd_lt : d < p := by omega
              have hcop_dp : Nat.Coprime d p := ((hp_prime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
              have h1_mem : (1 : 𝓞 K) ∈ 𝔓 := by
                have hbez := Nat.gcd_eq_gcd_ab d p
                rw [hcop_dp.gcd_eq_one] at hbez
                have h1eq : (1 : 𝓞 K) = (d : 𝓞 K) * (Nat.gcdA d p : 𝓞 K) + (p : 𝓞 K) * (Nat.gcdB d p : 𝓞 K) := by
                  exact_mod_cast hbez
                rw [h1eq]
                exact 𝔓.add_mem (𝔓.mul_mem_right _ hd)
                  (𝔓.mul_mem_right _ (by rw [← hPnorm]; exact Ideal.absNorm_mem 𝔓))
              have htop : 𝔓 = ⊤ := Ideal.eq_top_of_isUnit_mem 𝔓 h1_mem isUnit_one
              rw [htop, Ideal.absNorm_top] at hPnorm; exact hp_prime.ne_one hPnorm.symm
            have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
              rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
            intro y
            obtain ⟨k, hk⟩ := hbij.2 y
            exact ⟨(k : ℕ), by simpa using hk⟩
          obtain ⟨m, hm⟩ := hsurj (Ideal.Quotient.mk 𝔓 x)
          have hxm : x - (m : 𝓞 K) ∈ 𝔓 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, hm, sub_self]
          have hxm_star : starOK hn_sq hn8 x - (m : 𝓞 K) ∈ 𝔓 := by
            have h1 : starOK hn_sq hn8 (x - (m : 𝓞 K)) ∈ starIdeal hn_sq hn8 𝔓 :=
              Ideal.mem_map_of_mem _ hxm
            rw [hPstar, map_sub, map_intCast] at h1
            exact h1
          have hdiff : x - starOK hn_sq hn8 x = (x - (m : 𝓞 K)) - (starOK hn_sq hn8 x - (m : 𝓞 K)) := by ring
          rw [hdiff]; exact 𝔓.sub_mem hxm hxm_star
        have h𝔮_star : starIdeal hn_sq hn8 𝔮 = 𝔮 := by
          have h1 : 𝔭 * starIdeal hn_sq hn8 𝔮 = 𝔭 * 𝔮 := by
            rw [← heq, ← starIdeal_mul, ← h𝔮, starIdeal_span_int, h𝔮, heq]
          exact mul_left_cancel₀ h𝔭_ne h1
        let ω_half : 𝓞 K := ⟨(1 + (QuadraticAlgebra.omega : K)) / 2,
          (isIntegral_quadratic_iff hn_sq hn8 _).mpr ⟨0, 1, by simp⟩⟩
        have hmem_p : ω_half - starOK hn_sq hn8 ω_half ∈ Ideal.span {(p : 𝓞 K)} := by
          rw [← hinf]
          exact ⟨hfix_mod 𝔭 hk_eq heq ω_half, hfix_mod 𝔮 h𝔮_norm h𝔮_star ω_half⟩
        rw [Ideal.mem_span_singleton] at hmem_p
        obtain ⟨r, hr⟩ := hmem_p
        obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (r : K)).mp
          (NumberField.RingOfIntegers.isIntegral r).algebraMap
        have hcoe := congrArg (fun z : 𝓞 K ↦ (z : K)) hr
        have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
          rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
          dsimp only [K]
          ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
            QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
        have him := congrArg QuadraticAlgebra.im hcoe
        change ((ω_half : K) - star (ω_half : K)).im = ((p : K) * (r : K)).im at him
        rw [hab] at him
        have hωim : ((ω_half : K) - star (ω_half : K)).im = 1 := by
          change ((1 + (QuadraticAlgebra.omega : K)) / 2 - star ((1 + (QuadraticAlgebra.omega : K)) / 2)).im = 1
          rw [h1w]; simp; norm_num
        have hrim : ((p : K) * ((a : K) + (b : K) * ((1 + (QuadraticAlgebra.omega : K)) / 2))).im =
            (p : ℚ) * (b : ℚ) / 2 := by
          rw [h1w, mul_add]
          dsimp only [K]
          simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
            QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast]; ring
        rw [hωim, hrim] at him
        have hpb : (p : ℤ) * b = 2 := by
          exact_mod_cast (by push_cast; linarith : (((p : ℤ) * b : ℤ) : ℚ) = ((2 : ℤ) : ℚ))
        have hp2 : p = 2 := by
          have hdvd : (p : ℤ) ∣ 2 := ⟨b, hpb.symm⟩
          have hdvd' : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd' with h1 | h2
          · exact absurd h1 hp_prime.ne_one
          · exact h2
        -- `p = 2` means `ω_half - star ω_half = ω = 2 * r`, impossible by comparing `.re` and `.im`!
        have hre := congrArg QuadraticAlgebra.re hcoe
        change ((ω_half : K) - star (ω_half : K)).re = ((p : K) * (r : K)).re at hre
        rw [hab, hp2] at hre
        have hωre : ((ω_half : K) - star (ω_half : K)).re = 0 := by
          change ((1 + (QuadraticAlgebra.omega : K)) / 2 - star ((1 + (QuadraticAlgebra.omega : K)) / 2)).re = 0
          rw [h1w]; simp
        have hrre : (((2 : ℕ) : K) * ((a : K) + (b : K) * ((1 + (QuadraticAlgebra.omega : K)) / 2))).re =
            2 * (a : ℚ) + (b : ℚ) := by
          rw [h1w, mul_add]
          dsimp only [K]
          simp only [Nat.cast_ofNat, two_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
            QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
          ring
        rw [hωre, hrre] at hre
        have h2ab : 2 * a + b = 0 := by
          exact_mod_cast (by push_cast; linarith : ((2 * a + b : ℤ) : ℚ) = ((0 : ℤ) : ℚ))
        rw [hp2] at hpb
        omega
    · have heq : starIdeal hn_sq hn8 𝔭 = 𝔮 :=
        le_antisymm ((h𝔮_prime.isMaximal h𝔮_ne_bot).eq_of_le hstar_prime.ne_top hle).symm.le hle
      rw [heq, hk_eq, ← h𝔮]
  · have h𝔮1 : Ideal.absNorm 𝔮 = 1 := by
      rw [hk_eq] at hprod_norm; nlinarith [hp_prime.two_le]
    have h𝔮_top : 𝔮 = ⊤ := Ideal.absNorm_eq_one_iff.mp h𝔮1
    rw [h𝔮_top, Ideal.mul_top] at h𝔮
    rw [hk_eq, ← h𝔮, starIdeal_span_int, Ideal.span_singleton_mul_span_singleton]
    apply congrArg (fun x : 𝓞 K ↦ Ideal.span {x})
    push_cast
    ring

private lemma mul_starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (hI : I ≠ ⊥) :
    I * starIdeal hn_sq hn8 I = Ideal.span {(Ideal.absNorm I : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))} := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) I ?_ ?_ ?_ hI
  · intro h; exact absurd Submodule.zero_eq_bot h
  · intro u hu _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have htop : starIdeal hn_sq hn8 ⊤ = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (by
        have h1 : starOK hn_sq hn8 1 ∈ starIdeal hn_sq hn8 ⊤ := Ideal.mem_map_of_mem _ Submodule.mem_top
        rwa [map_one] at h1) isUnit_one
    rw [htop, Ideal.top_mul, Ideal.absNorm_top, Nat.cast_one, Ideal.span_singleton_one]
  · intro a p ha hp ih _
    have hp_ne : p ≠ ⊥ := hp.ne_zero
    have hp_prime : p.IsPrime := Ideal.isPrime_of_prime hp
    rw [starIdeal_mul, map_mul, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton]
    calc p * a * (starIdeal hn_sq hn8 p * starIdeal hn_sq hn8 a)
        = (p * starIdeal hn_sq hn8 p) * (a * starIdeal hn_sq hn8 a) := by ring
      _ = Ideal.span {(Ideal.absNorm p : 𝓞 K)} * Ideal.span {(Ideal.absNorm a : 𝓞 K)} := by
          rw [mul_starIdeal_prime hn_sq hn8 hp_ne hp_prime, ih ha]

private lemma classGroup_mk0_starIdeal {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))) :
    let I' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :=
      ⟨starIdeal hn_sq hn8 I.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
        rw [Submodule.zero_eq_bot] at hb; rw [hb, Ideal.absNorm_bot] at this
        exact nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp this.symm))⟩
    ClassGroup.mk0 I' = (ClassGroup.mk0 I)⁻¹ := by
  intro I'
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact ⟨(Ideal.absNorm I.1 : 𝓞 _), mul_starIdeal hn_sq hn8 I.1 (nonZeroDivisors.ne_zero I.2)⟩

private lemma tauX_clKAct {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (x : X n) :
    tauX n (clKAct hn_sq hn8 A x) = clKAct hn_sq hn8 A⁻¹ (tauX n x) := by
  induction x using Quotient.ind with
  | _ a =>
    rcases a with ⟨i, q, hq⟩
    obtain ⟨I, hI_cls, hI_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    obtain ⟨j, y, hy_bimod, ⟨m, hny⟩, _, hJ_ord, hord⟩ := ideal_bimod_rep hn_sq hn8 hq.1 I hI_odd
    set q' := (nrd y)⁻¹ • (star y * q * y)
    have hq'_mem : q' ∈ EmbPos n j := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
      exact embPos_conj_of_bimod hn8 hy_bimod ⟨m, hny⟩ hq (by rw [← hαq]; exact hord αq)
    rw [clKAct_eq_of_rep hn_sq hn8 A hq I hI_cls hI_odd ⟨m, hny⟩ hJ_ord hq'_mem]
    let I' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :=
      ⟨starIdeal hn_sq hn8 I.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
        rw [Submodule.zero_eq_bot] at hb; rw [hb, Ideal.absNorm_bot] at this
        exact nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp this.symm))⟩
    have hI'_cls : ClassGroup.mk0 I' = A⁻¹ := by
      rw [← hI_cls]; exact classGroup_mk0_starIdeal hn_sq hn8 I
    have hI'_odd : Odd (Ideal.absNorm I'.1) := by
      change Odd (Ideal.absNorm (starIdeal hn_sq hn8 I.1))
      rw [absNorm_starIdeal]; exact hI_odd
    have hny' : ∃ m' : ℤ, nrd (conjW0 y) = 2 * m' + 1 := ⟨m, by rw [nrd_conjW0, hny]⟩
    have hJ'_ord : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal (tauEmb q) (tauEmb_mem_EmbPos hq).1 I'.1 ↔
        ∃ b ∈ bimod j i, z = conjW0 y * b := by
      intro z
      have hconj_J : z ∈ J_of_ideal (tauEmb q) (tauEmb_mem_EmbPos hq).1 I'.1 ↔
          conjW0 z ∈ J_of_ideal q hq.1 I.1 := by
        let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
        let φ := embNeg n q (sqD_sq hq.1)
        let φ' := embNeg n (tauEmb q) (sqD_sq (tauEmb_mem_EmbPos hq).1)
        constructor
        · rintro ⟨S, hS, rfl⟩
          classical
          have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)) := by
            intro p₁ p₂ h; dsimp only at h
            exact Prod.ext ((starOK hn_sq hn8).injective (Prod.mk.inj h).1)
              (by have := congrArg conjW0 (Prod.mk.inj h).2; simpa [conjW0_invol] using this)
          refine ⟨S.image (fun p ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)), ?_, ?_⟩
          · intro p hp; rw [Finset.mem_image] at hp; obtain ⟨p₀, hp₀, rfl⟩ := hp
            exact ⟨(mem_starIdeal_iff hn_sq hn8 I.1 p₀.1).mp (hS p₀ hp₀).1,
              conjW0_mem_hurwitz (hS p₀ hp₀).2⟩
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
            have hcw_sum : ∀ (s : Finset (𝓞 K × B2)) (f : 𝓞 K × B2 → B2),
                conjW0 (∑ p ∈ s, f p) = ∑ p ∈ s, conjW0 (f p) := fun s f ↦ by
              induction s using Finset.induction with
              | empty => simp [conjW0_eq]
              | @insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, conjW0_add, ih]
            rw [hcw_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only
            rw [conjW0_mul, embNeg_tauEmb (by omega : 0 < n) hq, conjW0_invol, coe_starOK]
        · rintro ⟨S, hS, hz⟩
          classical
          have hinj : Function.Injective (fun p : 𝓞 K × B2 ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)) := by
            intro p₁ p₂ h; dsimp only at h
            exact Prod.ext ((starOK hn_sq hn8).injective (Prod.mk.inj h).1)
              (by have := congrArg conjW0 (Prod.mk.inj h).2; simpa [conjW0_invol] using this)
          refine ⟨S.image (fun p ↦ (starOK hn_sq hn8 p.1, conjW0 p.2)), ?_, ?_⟩
          · intro p hp; rw [Finset.mem_image] at hp; obtain ⟨p₀, hp₀, rfl⟩ := hp
            exact ⟨(mem_starIdeal_iff hn_sq hn8 I.1 _).mpr (by
              dsimp only; rw [starOK_invol]; exact (hS p₀ hp₀).1),
              conjW0_mem_hurwitz (hS p₀ hp₀).2⟩
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
            have hz' := congrArg conjW0 hz
            rw [conjW0_invol] at hz'
            rw [hz']
            have hcw_sum : ∀ (s : Finset (𝓞 K × B2)) (f : 𝓞 K × B2 → B2),
                conjW0 (∑ p ∈ s, f p) = ∑ p ∈ s, conjW0 (f p) := fun s f ↦ by
              induction s using Finset.induction with
              | empty => simp [conjW0_eq]
              | @insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, conjW0_add, ih]
            rw [hcw_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only
            rw [conjW0_mul, embNeg_tauEmb (by omega : 0 < n) hq, coe_starOK, star_star]
      constructor
      · rintro ⟨hz_ord, hz_J⟩
        obtain ⟨b, hb, hbe⟩ := (hJ_ord (conjW0 z)).mp ⟨conjW0_mem_ord hz_ord, hconj_J.mp hz_J⟩
        refine ⟨conjW0 b, conjW0_mem_bimod hb, ?_⟩
        have := congrArg conjW0 hbe
        rw [conjW0_invol, conjW0_mul] at this
        exact this
      · rintro ⟨b, hb, rfl⟩
        have h1 : conjW0 (conjW0 y * b) = y * conjW0 b := by rw [conjW0_mul, conjW0_invol]
        have h2 := (hJ_ord (conjW0 (conjW0 y * b))).mpr ⟨conjW0 b, conjW0_mem_bimod hb, h1⟩
        exact ⟨by simpa [conjW0_invol] using conjW0_mem_ord h2.1, hconj_J.mpr h2.2⟩
    have hq'_tau_eq : (nrd (conjW0 y))⁻¹ • (star (conjW0 y) * tauEmb q * conjW0 y) = tauEmb q' := by
      rw [nrd_conjW0, ← conjW0_star, tauEmb, tauEmb, ← conjW0_mul, ← conjW0_mul]
      have hcw_smul : ∀ (r : ℚ) (v : B2), conjW0 (r • v) = r • conjW0 v := fun r v ↦ by
        ext <;> simp [conjW0_eq]
      rw [← hcw_smul]
      congr 1
      simp only [q', Quaternion.star_smul, star_mul, star_star, mul_assoc]
    have hq'_tau_mem : (nrd (conjW0 y))⁻¹ • (star (conjW0 y) * tauEmb q * conjW0 y) ∈ EmbPos n j := by
      rw [hq'_tau_eq]; exact tauEmb_mem_EmbPos hq'_mem
    change Quotient.mk (EmbPosEquiv n) ⟨j, tauEmb q', tauEmb_mem_EmbPos hq'_mem⟩ =
      clKAct hn_sq hn8 A⁻¹ (Quotient.mk (EmbPosEquiv n) ⟨i, tauEmb q, tauEmb_mem_EmbPos hq⟩)
    rw [clKAct_eq_of_rep hn_sq hn8 A⁻¹ (tauEmb_mem_EmbPos hq) I' hI'_cls hI'_odd hny' hJ'_ord hq'_tau_mem]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hq'_tau_eq.symm))

private lemma mem_ideal_iff_embNeg_mem_J {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (α : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) :
    embNeg n q (sqD_sq hq) α ∈ J_of_ideal q hq I.1 ↔ α ∈ I.1 := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  constructor
  · intro hαJ
    have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
    have hN_pos : 0 < Ideal.absNorm I.1 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
    have hN_ne : (Ideal.absNorm I.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hmul_le : starIdeal hn_sq hn8 I.1 * Ideal.span {α} ≤ starIdeal hn_sq hn8 I.1 * I.1 := by
      rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      suffices hxa : x * α ∈ starIdeal hn_sq hn8 I.1 * I.1 by
        rw [← mul_assoc]; exact Ideal.mul_mem_right r _ hxa
      rw [mul_comm, mul_starIdeal hn_sq hn8 I.1 hI_ne, Ideal.mem_span_singleton]
      rcases hαJ with ⟨S, hS, hsum⟩
      have hxα_eq : φ ((x * α : 𝓞 K) : K) = ((Ideal.absNorm I.1 : ℚ) : B2) *
          ∑ p ∈ S.attach, φ (((Ideal.mem_span_singleton.mp (by
            have hmem : x * p.1.1 ∈ Ideal.span {(Ideal.absNorm I.1 : 𝓞 K)} := by
              rw [← mul_starIdeal hn_sq hn8 I.1 hI_ne, mul_comm]
              exact Ideal.mul_mem_mul hx (hS p.1 p.2).1
            exact hmem)).choose : 𝓞 K) : K) * p.1.2 := by
        rw [coe_mul_OK, map_mul, hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmem : x * p.1.1 ∈ Ideal.span {(Ideal.absNorm I.1 : 𝓞 K)} := by
          rw [← mul_starIdeal hn_sq hn8 I.1 hI_ne, mul_comm]
          exact Ideal.mul_mem_mul hx (hS p.1 p.2).1
        have hspec := (Ideal.mem_span_singleton.mp hmem).choose_spec
        rw [← mul_assoc, ← map_mul, ← coe_mul_OK]
        conv_lhs => rw [hspec]
        rw [coe_mul_OK, map_mul, mul_assoc]
        congr 1
        change φ ((Ideal.absNorm I.1 : ℤ) : K) = _
        rw [map_intCast]; norm_cast
      have hdiv_hur : φ (((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K)) ∈ hurwitz := by
        rw [map_smul, hxα_eq, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
        exact hurwitz.sum_mem fun p _ ↦ hurwitz.mul_mem
          (ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq _)) (hS p.1 p.2).2
      have hdiv_int : IsIntegral ℤ (((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K)) :=
        (embNeg_mem_hurwitz_iff hn_sq hn8 hq _).mp hdiv_hur
      refine ⟨⟨((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K), hdiv_int⟩, ?_⟩
      apply Subtype.ext
      change ((x * α : 𝓞 K) : K) = (Ideal.absNorm I.1 : K) * (((Ideal.absNorm I.1 : ℚ)⁻¹ : ℚ) • ((x * α : 𝓞 K) : K))
      rw [Algebra.smul_def, ← mul_assoc]
      have : (Ideal.absNorm I.1 : K) = algebraMap ℚ K (Ideal.absNorm I.1 : ℚ) := by norm_cast
      rw [this, ← map_mul, mul_inv_cancel₀ hN_ne, map_one, one_mul]
    have hstar_ne : starIdeal hn_sq hn8 I.1 ≠ ⊥ := by
      intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
      rw [hb, Ideal.absNorm_bot] at this
      exact hI_ne (Ideal.absNorm_eq_zero_iff.mp this.symm)
    have hle : Ideal.span {α} ≤ I.1 := by
      rw [← Ideal.dvd_iff_le] at hmul_le ⊢
      obtain ⟨c, hc⟩ := hmul_le
      refine ⟨c, mul_left_cancel₀ hstar_ne ?_⟩
      rw [← mul_assoc]; exact hc
    exact hle (Ideal.subset_span rfl)
  · intro hα
    exact ⟨{(α, 1)}, fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hα, hurwitz.one_mem⟩, by simp ⟩

private lemma nrd_ideal_bimod_rep {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i : Fin 2} {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (hI_odd : Odd (Ideal.absNorm I.1)) {y : B2}
    (hy_J : ∀ z, z ∈ J_of_ideal q hq I.1 ↔ ∃ h ∈ hurwitz, z = y * h) :
    nrd y = (Ideal.absNorm I.1 : ℚ) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q (sqD_sq hq)
  -- First note `y ∈ hurwitz` and `nrd y` is unique for `I` (independent of `y`!).
  have hy_hur : y ∈ hurwitz := by
    obtain ⟨S, hS, hsum⟩ := (hy_J y).mpr ⟨1, hurwitz.one_mem, (mul_one y).symm⟩
    rw [hsum]
    exact hurwitz.sum_mem fun p hp ↦
      hurwitz.mul_mem (ord_le_hurwitz i (embNeg_mem_ord hn_sq hn8 hq p.1)) (hS p hp).2
  -- Prove by prime factorization of `I.1` (generalizing `i, q, hq, y`)!
  suffices h : ∀ (J : Ideal (𝓞 K)), J ≠ ⊥ → Odd (Ideal.absNorm J) →
      ∀ (i₀ : Fin 2) (q₀ : B2) (hq₀ : q₀ ∈ Emb (-(n : ℤ)) i₀) (y₀ : B2),
      (∀ z, z ∈ J_of_ideal q₀ hq₀ J ↔ ∃ h ∈ hurwitz, z = y₀ * h) →
      nrd y₀ = (Ideal.absNorm J : ℚ) from
    h I.1 (nonZeroDivisors.ne_zero I.2) hI_odd i q hq y hy_J
  intro J hJ_ne hJ_odd
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ_ne hJ_odd
  · intro u hu _ _ i₀ q₀ hq₀ y₀ hy₀_J
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    rw [Ideal.absNorm_top, Nat.cast_one]
    have h1_mem : (1 : B2) ∈ J_of_ideal q₀ hq₀ ⊤ :=
      ⟨{(1, 1)}, fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨Submodule.mem_top, hurwitz.one_mem⟩, by simp⟩
    obtain ⟨h, hh_hur, hh_eq⟩ := (hy₀_J 1).mp h1_mem
    have hy₀_hur : y₀ ∈ hurwitz := by
      obtain ⟨S, hS, hsum⟩ := (hy₀_J y₀).mpr ⟨1, hurwitz.one_mem, (mul_one y₀).symm⟩
      rw [hsum]; exact hurwitz.sum_mem fun p hp ↦
        hurwitz.mul_mem (ord_le_hurwitz i₀ (embNeg_mem_ord hn_sq hn8 hq₀ p.1)) (hS p hp).2
    obtain ⟨my, hmy⟩ := hurwitz_nrd_nat hy₀_hur
    obtain ⟨mh, hmh⟩ := hurwitz_nrd_nat hh_hur
    have hprod : nrd y₀ * nrd h = 1 := by rw [← nrd_mul_B2', ← hh_eq]; simp [nrd]
    have h1 : my * mh = 1 := by
      exact_mod_cast (by push_cast; rw [← hmy, ← hmh]; exact hprod : ((my * mh : ℕ) : ℚ) = 1)
    rw [hmy, Nat.eq_one_of_mul_eq_one_right h1]; norm_num
  · intro a p ha hp ih _ hpa_odd i₀ q₀ hq₀ y₀ hy₀_J
    have hpa_norm : Ideal.absNorm (p * a) = Ideal.absNorm p * Ideal.absNorm a := map_mul _ p a
    rw [hpa_norm] at hpa_odd
    have hp_odd : Odd (Ideal.absNorm p) := (Nat.odd_mul.mp hpa_odd).1
    have ha_odd : Odd (Ideal.absNorm a) := (Nat.odd_mul.mp hpa_odd).2
    have hp_ne : p ≠ ⊥ := hp.ne_zero
    have hp_prime : p.IsPrime := Ideal.isPrime_of_prime hp
    -- Factor `J_of_ideal q₀ hq₀ (p * a)` via `ideal_bimod_rep` for `a` and `p`!
    obtain ⟨j₁, ya, hya_bimod, ⟨ma, hnya⟩, hJa_hur, _, hord_a⟩ :=
      ideal_bimod_rep hn_sq hn8 hq₀ ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ ha_odd
    have hnya_val : nrd ya = (Ideal.absNorm a : ℚ) := ih ha ha_odd i₀ q₀ hq₀ ya hJa_hur
    -- Note `qa := (nrd ya)⁻¹ • (star ya * q₀ * ya) ∈ Emb (-n) j₁`!
    set qa := (nrd ya)⁻¹ • (star ya * q₀ * ya)
    have hnya_ne : nrd ya ≠ 0 := by rw [hnya]; intro h; exact absurd (by exact_mod_cast h : 2 * ma + 1 = 0) (by omega)
    have hqa_emb : qa ∈ Emb (-(n : ℤ)) j₁ := by
      obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₀
      have hqa_ord : qa ∈ ord j₁ := by
        have h1 := hord_a αq; rw [hαq] at h1; exact h1
      have hsy_y : star ya * ya = ((nrd ya : ℚ) : B2) := by
        have := mul_star_eq_nrd (star ya); rwa [nrd_star_B2, star_star] at this
      have hy_sy : ya * star ya = ((nrd ya : ℚ) : B2) := mul_star_eq_nrd ya
      refine ⟨hqa_ord, ?_⟩
      have hmul : qa * qa = (nrd ya)⁻¹ • (star ya * (q₀ * q₀) * ya) := by
        simp only [qa, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
        have h1 : (star ya * q₀ * ya) * (star ya * q₀ * ya) = star ya * (q₀ * ((nrd ya : ℚ) : B2) * q₀) * ya := by
          calc (star ya * q₀ * ya) * (star ya * q₀ * ya)
              = star ya * q₀ * (ya * star ya) * q₀ * ya := by simp only [mul_assoc]
            _ = star ya * (q₀ * ((nrd ya : ℚ) : B2) * q₀) * ya := by rw [hy_sy]; simp only [mul_assoc]
        have hcomm : ((nrd ya : ℚ) : B2) * q₀ = q₀ * ((nrd ya : ℚ) : B2) := by ext <;> simp <;> ring
        rw [h1, ← hcomm, ← mul_assoc _ q₀ q₀, ← smul_eq_mul_rat_B2]
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
        congr 1; field_simp [hnya_ne]
      have hsmul : (-(n : ℤ) : ℚ) • qa = (nrd ya)⁻¹ • (star ya * ((-(n : ℤ) : ℚ) • q₀) * ya) := by
        simp only [qa, smul_smul, mul_comm (-(n : ℤ) : ℚ) (nrd ya)⁻¹]
        rw [← smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hconst : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) =
          (nrd ya)⁻¹ • (star ya * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ya) := by
        have hcomm : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * star ya =
            star ya * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by ext <;> simp <;> ring
        have hcomm2 : ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ((nrd ya : ℚ) : B2) =
            ((nrd ya : ℚ) : B2) * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) := by ext <;> simp; ring
        rw [← hcomm, mul_assoc, hsy_y, hcomm2, ← smul_eq_mul_rat_B2, smul_smul,
          inv_mul_cancel₀ hnya_ne, one_smul]
      show qa * qa - (-(n : ℤ) : ℚ) • qa + ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0
      rw [hmul, hsmul, hconst, ← smul_sub, ← smul_add]
      have hlin : star ya * (q₀ * q₀) * ya - star ya * ((-(n : ℤ) : ℚ) • q₀) * ya +
          star ya * ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) * ya =
          star ya * (q₀ * q₀ - (-(n : ℤ) : ℚ) • q₀ +
            ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2)) * ya := by
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
      have hq0_eq : q₀ * q₀ - (-(n : ℤ) : ℚ) • q₀ +
          ((((-(n : ℤ) : ℚ) ^ 2 - (-(n : ℤ) : ℚ)) / 4 : ℚ) : B2) = 0 := by
        simpa [Int.cast_neg, Int.cast_natCast] using hq₀.2
      rw [hlin, hq0_eq, mul_zero, zero_mul, smul_zero]
    obtain ⟨_, yp, hyp_bimod, ⟨mp, hnyp⟩, hJp_hur, _, _⟩ :=
      ideal_bimod_rep hn_sq hn8 hqa_emb ⟨p, mem_nonZeroDivisors_of_ne_zero hp_ne⟩ hp_odd
    -- Step 1: Show `nrd yp = Ideal.absNorm p` for prime ideal `p`!
    have hnyp_val : nrd yp = (Ideal.absNorm p : ℚ) := by
      have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne
      have hN_pos : 0 < Ideal.absNorm p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
      have hN_gt1 : 1 < Ideal.absNorm p := by
        by_contra hle; exact hp_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
      have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ p := ⟨Ideal.absNorm p, hN_gt1, Ideal.absNorm_mem p⟩
      let q_pr := Nat.find hex
      have hq_spec := Nat.find_spec hex
      have hq_prime : q_pr.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
        obtain ⟨m, hm⟩ := hdvd
        have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ p := by
          have : (q_pr : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
          rw [← this]; exact hq_spec.2
        rcases hp_prime.mem_or_mem hmul with h | h
        · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
        · have hm1 : 1 < m := by nlinarith
          have hm_lt : m < q_pr := by nlinarith
          exact Nat.find_min hex hm_lt ⟨hm1, h⟩
      have hq_mem_J : ((q_pr : ℤ) : B2) ∈ J_of_ideal qa hqa_emb p := by
        refine ⟨{((q_pr : 𝓞 K), 1)}, fun r hr ↦ by
          simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hq_spec.2, hurwitz.one_mem⟩, ?_⟩
        simp only [Finset.sum_singleton, mul_one]
        symm
        change embNeg n qa (sqD_sq hqa_emb) ((q_pr : ℤ) : K) = _
        rw [map_intCast]
      obtain ⟨wq, hwq_hur, hwq_eq⟩ := (hJp_hur _).mp hq_mem_J
      obtain ⟨myp, hmyp⟩ := hurwitz_nrd_nat (bimod_le_hurwitz _ _ hyp_bimod)
      obtain ⟨mwq, hmwq⟩ := hurwitz_nrd_nat hwq_hur
      have hprod_q : myp * mwq = q_pr ^ 2 := by
        have h1 := congrArg nrd hwq_eq
        rw [nrd_mul_B2', hmyp, hmwq] at h1
        have h2 : nrd ((q_pr : ℤ) : B2) = ((q_pr ^ 2 : ℕ) : ℚ) := by simp [nrd]
        rw [h2] at h1
        exact_mod_cast (by push_cast at h1 ⊢; exact h1.symm : ((myp * mwq : ℕ) : ℚ) = ((q_pr ^ 2 : ℕ) : ℚ))
      have hdvd_q2 : myp ∣ q_pr ^ 2 := ⟨mwq, hprod_q.symm⟩
      have hmyp_ne1 : myp ≠ 1 := by
        intro h1
        have hn1 : nrd yp = 1 := by rw [hmyp, h1]; norm_num
        have h1_in : (1 : B2) ∈ J_of_ideal qa hqa_emb p := (hJp_hur 1).mpr
          ⟨star yp, star_mem_hurwitz (bimod_le_hurwitz _ _ hyp_bimod), by rw [mul_star_eq_nrd, hn1]; simp⟩
        exact hp_max.ne_top (embAlgHom_ideal_mul_hurwitz_eq_one hn_sq hn8 hqa_emb h1_in)
      have hnorm_q : Ideal.absNorm (Ideal.span {(q_pr : 𝓞 K)}) = q_pr ^ 2 := by
        rw [Ideal.absNorm_span_singleton]
        have hpeq : (q_pr : 𝓞 K) = algebraMap ℤ (𝓞 K) (q_pr : ℤ) := by norm_cast
        rw [hpeq, Algebra.norm_algebraMap]
        have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
          have := NumberField.RingOfIntegers.rank K
          rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
        rw [hfin]; simp
      have hNp_dvd : Ideal.absNorm p ∣ q_pr ^ 2 := by
        obtain ⟨r, hr⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
        have := congrArg Ideal.absNorm hr; rw [map_mul, hnorm_q] at this
        exact ⟨Ideal.absNorm r, this⟩
      rcases (Nat.dvd_prime_pow hq_prime).mp hdvd_q2 with ⟨k₁, hk₁_le, hk₁_eq⟩
      rcases (Nat.dvd_prime_pow hq_prime).mp hNp_dvd with ⟨k₂, hk₂_le, hk₂_eq⟩
      have hk₁_ne0 : k₁ ≠ 0 := by intro h0; rw [h0] at hk₁_eq; exact hmyp_ne1 hk₁_eq
      have hk₂_ne0 : k₂ ≠ 0 := by intro h0; rw [h0, pow_zero] at hk₂_eq; omega
      rcases (by omega : k₁ = 1 ∨ k₁ = 2) with rfl | rfl <;>
      rcases (by omega : k₂ = 1 ∨ k₂ = 2) with rfl | rfl
      · rw [hmyp, hk₁_eq, hk₂_eq]
      · -- `absNorm p = q_pr^2`, so `p = Ideal.span {q_pr}`, hence `yp ∈ q_pr * hurwitz`, so `q_pr^2 ∣ myp`!
        exfalso
        obtain ⟨r, hr⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
        have hr1 : Ideal.absNorm r = 1 := by
          have := congrArg Ideal.absNorm hr; rw [map_mul, hnorm_q, hk₂_eq] at this
          nlinarith [hq_prime.two_le]
        rw [Ideal.absNorm_eq_one_iff.mp hr1, Ideal.mul_top] at hr
        have hyp_J : yp ∈ J_of_ideal qa hqa_emb p := (hJp_hur yp).mpr ⟨1, hurwitz.one_mem, (mul_one yp).symm⟩
        rw [← hr] at hyp_J
        rcases hyp_J with ⟨S, hS, hsum⟩
        have hdiv_hur : ((q_pr : ℚ)⁻¹ : ℚ) • yp ∈ hurwitz := by
          have hq_ne : (q_pr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have hsum_q : yp = ((q_pr : ℚ) : B2) * ∑ s ∈ S.attach,
              embNeg n qa (sqD_sq hqa_emb) (Ideal.mem_span_singleton.mp (hS s.1 s.2).1).choose * s.1.2 := by
            rw [hsum, Finset.mul_sum, ← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hspec := (Ideal.mem_span_singleton.mp (hS s.1 s.2).1).choose_spec
            conv_lhs => rw [hspec]
            rw [coe_mul_OK, map_mul, mul_assoc]
            congr 1; change embNeg n qa (sqD_sq hqa_emb) ((q_pr : ℤ) : K) = _; rw [map_intCast]; norm_cast
          rw [hsum_q, ← smul_eq_mul_rat_B2, smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
          exact hurwitz.sum_mem fun s _ ↦ hurwitz.mul_mem
            (ord_le_hurwitz j₁ (embNeg_mem_ord hn_sq hn8 hqa_emb _)) (hS s.1 s.2).2
        obtain ⟨md, hmd⟩ := hurwitz_nrd_nat hdiv_hur
        have hq2_eq : myp = q_pr ^ 2 * md := by
          have h1 : nrd (((q_pr : ℚ)⁻¹ : ℚ) • yp) = (q_pr : ℚ)⁻¹ ^ 2 * nrd yp := by
            simp [nrd]; ring
          rw [hmd, hmyp] at h1
          have hq_ne : (q_pr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have h2 : (myp : ℚ) = (q_pr : ℚ) ^ 2 * (md : ℚ) := by field_simp [hq_ne] at h1; linarith
          exact_mod_cast h2
        rw [hk₁_eq, pow_one] at hq2_eq
        have hmd_pos : 0 < md := by
          rcases Nat.eq_zero_or_pos md with rfl | hpos
          · simp at hq2_eq; exact absurd hq2_eq hq_prime.ne_zero
          · exact hpos
        nlinarith [hq_prime.two_le]
      · -- `myp = q_pr^2`, `absNorm p = q_pr`: then `mwq = 1`, so `p ≤ (q_pr)`, contradicting `absNorm p = q_pr < q_pr^2`!
        exfalso
        have hmwq1 : mwq = 1 := by rw [hk₁_eq] at hprod_q; nlinarith [hq_prime.two_le]
        have hnwq : nrd wq = 1 := by rw [hmwq, hmwq1]; norm_num
        have hp_le : p ≤ Ideal.span {(q_pr : 𝓞 K)} := by
          intro α hα
          have hα_J : embNeg n qa (sqD_sq hqa_emb) α ∈ J_of_ideal qa hqa_emb p :=
            (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hqa_emb ⟨p, mem_nonZeroDivisors_of_ne_zero hp_ne⟩ α).mpr hα
          obtain ⟨h, hh_hur, hh_eq⟩ := (hJp_hur _).mp hα_J
          have hq_ne : (q_pr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have hyp_eq : yp = ((q_pr : ℚ) : B2) * star wq := by
            have := congrArg (· * star wq) hwq_eq
            rw [mul_assoc, mul_star_eq_nrd, hnwq] at this
            simpa using this.symm
          have hdiv_hur : embNeg n qa (sqD_sq hqa_emb) (((q_pr : ℚ)⁻¹ : ℚ) • (α : K)) ∈ hurwitz := by
            rw [map_smul, hh_eq, hyp_eq, mul_assoc, ← smul_eq_mul_rat_B2, smul_smul,
              inv_mul_cancel₀ hq_ne, one_smul]
            exact hurwitz.mul_mem (star_mem_hurwitz hwq_hur) hh_hur
          have hdiv_int : IsIntegral ℤ (((q_pr : ℚ)⁻¹ : ℚ) • (α : K)) :=
            (embNeg_mem_hurwitz_iff hn_sq hn8 hqa_emb _).mp hdiv_hur
          refine Ideal.mem_span_singleton.mpr ⟨⟨((q_pr : ℚ)⁻¹ : ℚ) • (α : K), hdiv_int⟩, ?_⟩
          apply Subtype.ext
          change (α : K) = (q_pr : K) * (((q_pr : ℚ)⁻¹ : ℚ) • (α : K))
          rw [Algebra.smul_def, ← mul_assoc]
          have : (q_pr : K) = algebraMap ℚ K (q_pr : ℚ) := by norm_cast
          rw [this, ← map_mul, mul_inv_cancel₀ hq_ne, map_one, one_mul]
        obtain ⟨r, hr⟩ := Ideal.dvd_iff_le.mpr hp_le
        have := congrArg Ideal.absNorm hr
        rw [map_mul, hnorm_q, hk₂_eq, pow_one] at this
        have hr0 : Ideal.absNorm r ≠ 0 := by intro h0; rw [h0, mul_zero] at this; exact hq_prime.ne_zero this
        have hr_pos : 0 < Ideal.absNorm r := Nat.pos_of_ne_zero hr0
        nlinarith [hq_prime.two_le]
      · rw [hmyp, hk₁_eq, hk₂_eq]
    -- Step 2: `J_of_ideal q₀ hq₀ (p * a) = (ya * yp) * hurwitz`, so `nrd y₀ = nrd (ya * yp)`!
    have hJpa_hur : ∀ z, z ∈ J_of_ideal q₀ hq₀ (p * a) ↔ ∃ h ∈ hurwitz, z = (ya * yp) * h := by
      have hφ_conj : ∀ α : K, embNeg n q₀ (sqD_sq hq₀) α * ya = ya * embNeg n qa (sqD_sq hqa_emb) α := by
        intro α
        have hsy_y : star ya * ya = ((nrd ya : ℚ) : B2) := by
          have := mul_star_eq_nrd (star ya); rwa [nrd_star_B2, star_star] at this
        have hy_sy : ya * star ya = ((nrd ya : ℚ) : B2) := mul_star_eq_nrd ya
        have hsq_eq : sqD (-(n : ℤ)) q₀ * ya = ya * sqD (-(n : ℤ)) qa := by
          have hsq' : nrd ya • sqD (-(n : ℤ)) qa = star ya * sqD (-(n : ℤ)) q₀ * ya := by
            simp only [qa, sqD, smul_sub, smul_smul]
            have hc : ∀ (r : ℚ) (v : B2), ((r : ℚ) : B2) * v = v * ((r : ℚ) : B2) := fun r v ↦ by
              ext <;> simp <;> ring
            have hterm : ∀ (r : ℚ), star ya * ((r : ℚ) : B2) * ya = nrd ya • ((r : ℚ) : B2) := fun r ↦ by
              rw [← hc r (star ya), mul_assoc, hsy_y, hc r ((nrd ya : ℚ) : B2), ← smul_eq_mul_rat_B2]
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [hterm]
            congr 1; congr 1; field_simp
          have h1 := congrArg (ya * ·) hsq'
          rw [Algebra.mul_smul_comm, ← mul_assoc ya, ← mul_assoc ya, hy_sy,
            ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc] at h1
          have h2 := congrArg ((nrd ya)⁻¹ • ·) h1
          simpa [smul_smul, hnya_ne, mul_assoc] using h2.symm
        change (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) q₀) * ya =
          ya * (((α.re : ℚ) : B2) + α.im • sqD (-(n : ℤ)) qa)
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq_eq]
        have hc : ((α.re : ℚ) : B2) * ya = ya * ((α.re : ℚ) : B2) := by ext <;> simp <;> ring
        rw [hc]
      intro z
      constructor
      · rintro ⟨S, hS_mem, rfl⟩
        have hterm : ∀ s ∈ S, ∃ h ∈ hurwitz, embNeg n q₀ (sqD_sq hq₀) s.1 * s.2 = (ya * yp) * h := by
          intro s hs
          have hsub : ∀ x ∈ p * a, ∀ h ∈ hurwitz, ∃ h' ∈ hurwitz,
              embNeg n q₀ (sqD_sq hq₀) x * h = (ya * yp) * h' := by
            intro x hx
            refine Submodule.mul_induction_on hx ?_ ?_
            · intro c hc d hd h hh
              have hd_J : embNeg n q₀ (sqD_sq hq₀) d * h ∈ J_of_ideal q₀ hq₀ a :=
                ⟨{(d, h)}, fun r hr ↦ by simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hd, hh⟩,
                  by rw [Finset.sum_singleton]⟩
              obtain ⟨hb', hhb', hb'_eq⟩ := (hJa_hur _).mp hd_J
              have hc_J : embNeg n qa (sqD_sq hqa_emb) c * hb' ∈ J_of_ideal qa hqa_emb p :=
                ⟨{(c, hb')}, fun r hr ↦ by simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hc, hhb'⟩,
                  by rw [Finset.sum_singleton]⟩
              obtain ⟨h', hh', h'_eq⟩ := (hJp_hur _).mp hc_J
              refine ⟨h', hh', ?_⟩
              calc embNeg n q₀ (sqD_sq hq₀) (c * d) * h
                  = embNeg n q₀ (sqD_sq hq₀) c * (embNeg n q₀ (sqD_sq hq₀) d * h) := by rw [map_mul, mul_assoc]
                _ = embNeg n q₀ (sqD_sq hq₀) c * (ya * hb') := by rw [hb'_eq]
                _ = ya * (embNeg n qa (sqD_sq hqa_emb) c * hb') := by rw [← mul_assoc, hφ_conj, mul_assoc]
                _ = (ya * yp) * h' := by rw [h'_eq, mul_assoc]
            · intro x₁ x₂ hx₁ hx₂ h hh
              obtain ⟨h₁, hh₁, heq₁⟩ := hx₁ h hh
              obtain ⟨h₂, hh₂, heq₂⟩ := hx₂ h hh
              exact ⟨h₁ + h₂, hurwitz.add_mem hh₁ hh₂, by rw [coe_add_OK, map_add, add_mul, heq₁, heq₂, mul_add]⟩
          exact hsub s.1 (hS_mem s hs).1 s.2 (hS_mem s hs).2
        choose h hh_hur hh_eq using hterm
        refine ⟨∑ s ∈ S.attach, h s.1 s.2, hurwitz.sum_mem fun s _ ↦ hh_hur s.1 s.2, ?_⟩
        rw [Finset.mul_sum, ← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun s _ ↦ hh_eq s.1 s.2
      · rintro ⟨h, hh_hur, rfl⟩
        obtain ⟨Sp, hSp_mem, hSp_eq⟩ := (hJp_hur yp).mpr ⟨1, hurwitz.one_mem, (mul_one yp).symm⟩
        obtain ⟨Sa, hSa_mem, hSa_eq⟩ := (hJa_hur ya).mpr ⟨1, hurwitz.one_mem, (mul_one ya).symm⟩
        have heq_sum : (ya * yp) * h = ∑ r₁ ∈ Sp, ∑ r₂ ∈ Sa,
            embNeg n q₀ (sqD_sq hq₀) (r₁.1 * r₂.1) * (r₂.2 * (r₁.2 * h)) := by
          calc (ya * yp) * h = ya * (∑ r₁ ∈ Sp, embNeg n qa (sqD_sq hqa_emb) r₁.1 * r₁.2) * h := by rw [← hSp_eq]
            _ = ∑ r₁ ∈ Sp, (ya * embNeg n qa (sqD_sq hqa_emb) r₁.1) * (r₁.2 * h) := by
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
            _ = ∑ r₁ ∈ Sp, embNeg n q₀ (sqD_sq hq₀) r₁.1 * (ya * (r₁.2 * h)) := by
                refine Finset.sum_congr rfl fun _ _ ↦ by rw [← hφ_conj, mul_assoc]
            _ = ∑ r₁ ∈ Sp, embNeg n q₀ (sqD_sq hq₀) r₁.1 * ((∑ r₂ ∈ Sa, embNeg n q₀ (sqD_sq hq₀) r₂.1 * r₂.2) * (r₁.2 * h)) := by
                rw [← hSa_eq]
            _ = ∑ r₁ ∈ Sp, ∑ r₂ ∈ Sa, embNeg n q₀ (sqD_sq hq₀) (r₁.1 * r₂.1) * (r₂.2 * (r₁.2 * h)) := by
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc, mul_assoc]
        rw [heq_sum]
        refine J_of_ideal_sum hq₀ Sp _ fun r₁ hr₁ ↦ J_of_ideal_sum hq₀ Sa _ fun r₂ hr₂ ↦ ?_
        refine ⟨{(r₁.1 * r₂.1, r₂.2 * (r₁.2 * h))}, fun r hr ↦ ?_, by simp⟩
        simp only [Finset.mem_singleton] at hr; subst hr
        exact ⟨Ideal.mul_mem_mul (hSp_mem r₁ hr₁).1 (hSa_mem r₂ hr₂).1,
          hurwitz.mul_mem (hSa_mem r₂ hr₂).2 (hurwitz.mul_mem (hSp_mem r₁ hr₁).2 hh_hur)⟩
    -- Compare `y₀` and `ya * yp`: they generate the same right Hurwitz ideal, so `nrd y₀ = nrd (ya * yp)`!
    obtain ⟨h₁, hh₁_hur, hh₁_eq⟩ := (hy₀_J (ya * yp)).mp ((hJpa_hur (ya * yp)).mpr ⟨1, hurwitz.one_mem, (mul_one _).symm⟩)
    obtain ⟨h₂, hh₂_hur, hh₂_eq⟩ := (hJpa_hur y₀).mp ((hy₀_J y₀).mpr ⟨1, hurwitz.one_mem, (mul_one _).symm⟩)
    have hprod_eq : nrd (ya * yp) = nrd y₀ * nrd h₁ := by rw [← nrd_mul_B2', ← hh₁_eq]
    have hprod_eq2 : nrd y₀ = nrd (ya * yp) * nrd h₂ := by rw [← nrd_mul_B2', ← hh₂_eq]
    have hny_pos : 0 < nrd (ya * yp) := by
      rw [nrd_mul_B2', hnya_val, hnyp_val]
      have h1 : 0 < Ideal.absNorm a := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha)
      have h2 : 0 < Ideal.absNorm p := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
      positivity
    have hh12 : nrd h₁ * nrd h₂ = 1 := by
      have : nrd (ya * yp) * (nrd h₁ * nrd h₂) = nrd (ya * yp) * 1 := by
        calc nrd (ya * yp) * (nrd h₁ * nrd h₂) = (nrd (ya * yp) * nrd h₂) * nrd h₁ := by ring
          _ = nrd y₀ * nrd h₁ := by rw [← hprod_eq2]
          _ = nrd (ya * yp) * 1 := by rw [← hprod_eq, mul_one]
      exact mul_left_cancel₀ hny_pos.ne' this
    obtain ⟨m1, hm1⟩ := hurwitz_nrd_nat hh₁_hur
    obtain ⟨m2, hm2⟩ := hurwitz_nrd_nat hh₂_hur
    have hm12 : m1 * m2 = 1 := by
      exact_mod_cast (by push_cast; rw [← hm1, ← hm2]; exact hh12 : ((m1 * m2 : ℕ) : ℚ) = 1)
    have hnh1 : nrd h₁ = 1 := by rw [hm1, Nat.eq_one_of_mul_eq_one_right hm12]; norm_num
    rw [hnh1, mul_one] at hprod_eq
    rw [← hprod_eq, nrd_mul_B2', hnya_val, hnyp_val, hpa_norm, Nat.cast_mul, mul_comm]

/-! ### Section 5c-1: Fiber rewrite, intertwining count, and boundary sums -/

private lemma card_units_quadratic_congr {d₁ d₂ : ℚ}
    [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (h : d₁ = d₂) :
    Nat.card (𝓞 (QuadraticAlgebra ℚ d₁ 0))ˣ = Nat.card (𝓞 (QuadraticAlgebra ℚ d₂ 0))ˣ := by
  subst h; rfl

private lemma card_units_OK {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ = if n = 3 then 6 else 2 := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
    isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  have h := card_units_O_D hD_neg hD_fund
  rw [card_units_quadratic_congr (by push_cast; rfl : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ)), h]
  split_ifs with h1 h2 h3 <;> omega

private lemma fiber_embPos_ncard {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (x : X n) :
    {q : B2 | ∃ hq : q ∈ EmbPos n x.out.1,
      Quotient.mk (EmbPosEquiv n) ⟨x.out.1, q, hq⟩ = x}.ncard *
      Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ = 2 * wOrd x.out.1 := by
  rw [card_units_OK hn_sq hn8]
  set i := x.out.1
  set q₀ := x.out.2.1
  have hq₀ : q₀ ∈ EmbPos n i := x.out.2.2
  have hx_eq : Quotient.mk (EmbPosEquiv n) ⟨i, q₀, hq₀⟩ = x := Quotient.out_eq x
  set F : Set B2 := {q : B2 | ∃ hq : q ∈ EmbPos n i, Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩ = x}
  rcases (by omega : i = 0 ∨ i = 1) with hi | hi
  · -- `i = 0` (`R1`), `wOrd 0 = 3`
    have hF_rw : F.ncard * (if n = 3 then 6 else 2) = 2 * wOrd i ↔
        F.ncard * (if n = 3 then 6 else 2) = 6 := by rw [hi]; simp [wOrd]
    rw [hF_rw]
    have hq₀' : q₀ ∈ EmbPos n 0 := hi ▸ hq₀
    by_cases hn3 : n = 3
    · subst hn3
      simp only [↓reduceIte]
      have hsub : F = {q₀} := by
        ext q
        constructor
        · rintro ⟨hq, _⟩
          have hq' : q ∈ EmbPos 3 0 := hi ▸ hq
          have hsq_one : ∀ p ∈ EmbPos 3 0, sqD (-(3 : ℤ)) p = ⟨0, 1, 1, 1⟩ := by
            intro p hp
            obtain ⟨a, u₁, u₂, u₃, _, ha, hsq, _, _⟩ := sqD_coords_R1 (by decide : 3 % 8 = 3) hp
            have hnrd := nrd_sqD (by omega : -(3 : ℤ) < 0) hp.1
            have hsq' : sqD (-(3 : ℤ)) p = ⟨0, ((a + 8 * u₁ : ℤ) : ℚ), ((a + 8 * u₂ : ℤ) : ℚ), ((a + 8 * u₃ : ℤ) : ℚ)⟩ := hsq
            rw [hsq', nrd] at hnrd; dsimp only at hnrd
            have h3 : (a + 8 * u₁) ^ 2 + (a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 = 3 := by
              exact_mod_cast (by push_cast at hnrd ⊢; linarith :
                (((a + 8 * u₁) ^ 2 + (a + 8 * u₂) ^ 2 + (a + 8 * u₃) ^ 2 : ℤ) : ℚ) = 3)
            have hc1 : a + 8 * u₁ = 1 := by
              have hle : (a + 8 * u₁) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a + 8 * u₂), sq_nonneg (a + 8 * u₃)]
              have hb : -1 ≤ a + 8 * u₁ ∧ a + 8 * u₁ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              omega
            have hc2 : a + 8 * u₂ = 1 := by
              have hle : (a + 8 * u₂) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a + 8 * u₁), sq_nonneg (a + 8 * u₃)]
              have hb : -1 ≤ a + 8 * u₂ ∧ a + 8 * u₂ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              omega
            have hc3 : a + 8 * u₃ = 1 := by
              have hle : (a + 8 * u₃) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a + 8 * u₁), sq_nonneg (a + 8 * u₂)]
              have hb : -1 ≤ a + 8 * u₃ ∧ a + 8 * u₃ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              omega
            change sqD (-(3 : ℤ)) p = _
            rw [hsq']; simp only [hc1, hc2, hc3]; ext <;> simp
          have hsq_eq : sqD (-(3 : ℤ)) q = sqD (-(3 : ℤ)) q₀ :=
            (hsq_one q hq').trans (hsq_one q₀ hq₀').symm
          simp only [sqD] at hsq_eq
          have h2 : (2 : ℚ) • q = (2 : ℚ) • q₀ := by
            have := congrArg (· + (((-(3 : ℤ) : ℤ) : ℚ) : B2)) hsq_eq
            simpa [sub_add_cancel] using this
          have := congrArg ((2 : ℚ)⁻¹ • ·) h2
          simpa [smul_smul] using this
        · rintro rfl; exact ⟨hq₀, hx_eq⟩
      rw [hsub, Set.ncard_singleton]
    · simp only [hn3, ↓reduceIte]
      have hfree : ∀ q ∈ EmbPos n 0, omR1 * q * star omR1 ≠ q := by
        intro q hq heq
        have hD_neg : -(n : ℤ) < 0 := by omega
        have hsq_eq : omR1 * sqD (-(n : ℤ)) q * star omR1 = sqD (-(n : ℤ)) q := by
          have h1 : sqD (-(n : ℤ)) (omR1 * q * star omR1) = omR1 * sqD (-(n : ℤ)) q * star omR1 := by
            simp only [sqD, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            have hc : omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) * star omR1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
              have hcomm : omR1 * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * omR1 := by
                ext <;> simp <;> ring
              rw [hcomm, mul_assoc, mul_star_eq_nrd, omR1_nrd]; simp
            rw [hc]
          rw [← h1, heq]
        obtain ⟨a, u₁, u₂, u₃, _, ha, hsq, _, _⟩ := sqD_coords_R1 hn8 hq
        have hom : omR1 = ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
          rw [omR1, ofCoord_R1]; ext <;> simp; norm_num
        rw [hsq, hom] at hsq_eq
        have h1 := congrArg QuaternionAlgebra.imI hsq_eq
        have h2 := congrArg QuaternionAlgebra.imJ hsq_eq
        have h3 := congrArg QuaternionAlgebra.imK hsq_eq
        simp at h1 h2 h3
        have hu12 : a + 8 * u₁ = a + 8 * u₂ := by
          exact_mod_cast (by push_cast at h1 h2 h3 ⊢; linarith : ((a + 8 * u₁ : ℤ) : ℚ) = ((a + 8 * u₂ : ℤ) : ℚ))
        have hu23 : a + 8 * u₂ = a + 8 * u₃ := by
          exact_mod_cast (by push_cast at h1 h2 h3 ⊢; linarith : ((a + 8 * u₂ : ℤ) : ℚ) = ((a + 8 * u₃ : ℤ) : ℚ))
        have hnrd := nrd_sqD hD_neg hq.1
        rw [hsq, nrd] at hnrd; dsimp only at hnrd
        have hn_eq : (n : ℤ) = 3 * (a + 8 * u₁) ^ 2 := by
          have : ((n : ℤ) : ℚ) = ((3 * (a + 8 * u₁) ^ 2 : ℤ) : ℚ) := by
            have h12q : ((a + 8 * u₁ : ℤ) : ℚ) = ((a + 8 * u₂ : ℤ) : ℚ) := by exact_mod_cast hu12
            have h23q : ((a + 8 * u₂ : ℤ) : ℚ) = ((a + 8 * u₃ : ℤ) : ℚ) := by exact_mod_cast hu23
            rw [← h23q, ← h12q] at hnrd
            push_cast at hnrd ⊢
            linarith
          exact_mod_cast this
        have hsq_dvd : ((a + 8 * u₁).natAbs) ^ 2 ∣ n := by
          have : (n : ℤ) = 3 * ((a + 8 * u₁).natAbs : ℤ) ^ 2 := by rw [hn_eq, Int.natAbs_sq]
          exact ⟨3, by exact_mod_cast (by linarith : (n : ℤ) = ((a + 8 * u₁).natAbs : ℤ) ^ 2 * 3)⟩
        have h1unit : (a + 8 * u₁).natAbs = 1 := by
          have := hn_sq (a + 8 * u₁).natAbs (by simpa [sq] using hsq_dvd)
          exact Nat.isUnit_iff.mp this
        have hsq1 : (a + 8 * u₁) ^ 2 = 1 := by
          rw [← Int.natAbs_sq, h1unit]; norm_num
        rw [hsq1] at hn_eq
        exact hn3 (by omega)
      have hconj_emb : ∀ u ∈ R1, nrd u = 1 → ∀ q ∈ EmbPos n 0, u * q * star u ∈ EmbPos n 0 := by
        intro u hu hnu q hq
        have hsu : star u ∈ bimod 0 0 := star_mem_ord (i := 0) hu
        have hnsu : ∃ m : ℤ, nrd (star u) = 2 * m + 1 := ⟨0, by rw [nrd_star_B2, hnu]; norm_num⟩
        have hord : (nrd (star u))⁻¹ • (star (star u) * q * star u) ∈ ord 0 := by
          rw [nrd_star_B2, hnu, inv_one, one_smul, star_star]
          exact (ord 0).mul_mem ((ord 0).mul_mem hu hq.1.1) (star_mem_ord (i := 0) hu)
        have h := embPos_conj_of_bimod hn8 hsu hnsu hq hord
        simpa [nrd_star_B2, hnu, star_star] using h
      let g : Fin 3 → B2 := fun k ↦ omR1 ^ (k : ℕ) * q₀ * star (omR1 ^ (k : ℕ))
      have hg_inj : Function.Injective g := by
        intro a b hab
        have h3 : omR1 ^ 3 = 1 := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, omR1_cube]
        have hconj_pow : ∀ k : ℕ, omR1 ^ k * q₀ * star (omR1 ^ k) ∈ EmbPos n 0 := by
          intro k
          have hnu : nrd (omR1 ^ k) = 1 := by
            induction k with
            | zero => simp [nrd]
            | succ k ih => simp [pow_succ, nrd_mul_B2', ih, omR1_nrd]
          have hu : omR1 ^ k ∈ R1 := R1.pow_mem omR1_mem k
          exact hconj_emb _ hu hnu q₀ hq₀'
        fin_cases a <;> fin_cases b
        · rfl
        · exfalso; exact hfree q₀ hq₀' (by simpa [g] using hab.symm)
        · exfalso
          have h1 := congrArg (fun z ↦ omR1 * z * star omR1) hab
          have hstep : omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1 = q₀ := by
            have h1' : omR1 * omR1 ^ 2 = 1 := by rw [pow_two, ← mul_assoc, omR1_cube]
            have h2' : star (omR1 ^ 2) * star omR1 = 1 := by rw [← star_mul, h1', star_one]
            calc omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1
                = (omR1 * omR1 ^ 2) * q₀ * (star (omR1 ^ 2) * star omR1) := by simp only [mul_assoc]
              _ = q₀ := by rw [h1', h2', one_mul, mul_one]
          simp only [g, pow_zero, one_mul, star_one, mul_one] at h1
          rw [hstep] at h1
          exact hfree q₀ hq₀' h1
        · exfalso; exact hfree q₀ hq₀' (by simpa [g] using hab)
        · rfl
        · exfalso; exact hfree (g 1) (hconj_pow 1) (by
            have h12 : omR1 * g 1 * star omR1 = g 2 := by
              change omR1 * (omR1 ^ 1 * q₀ * star (omR1 ^ 1)) * star omR1 = omR1 ^ 2 * q₀ * star (omR1 ^ 2)
              simp only [pow_one, pow_two, star_mul, mul_assoc]
            rw [h12]; exact hab.symm)
        · exfalso
          have h1 := congrArg (fun z ↦ omR1 * z * star omR1) hab
          have hstep : omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1 = q₀ := by
            have h1' : omR1 * omR1 ^ 2 = 1 := by rw [pow_two, ← mul_assoc, omR1_cube]
            have h2' : star (omR1 ^ 2) * star omR1 = 1 := by rw [← star_mul, h1', star_one]
            calc omR1 * (omR1 ^ 2 * q₀ * star (omR1 ^ 2)) * star omR1
                = (omR1 * omR1 ^ 2) * q₀ * (star (omR1 ^ 2) * star omR1) := by simp only [mul_assoc]
              _ = q₀ := by rw [h1', h2', one_mul, mul_one]
          simp only [g, pow_zero, one_mul, star_one, mul_one] at h1
          rw [hstep] at h1
          exact hfree q₀ hq₀' h1.symm
        · exfalso; exact hfree (g 1) (hconj_pow 1) (by
            have h12 : omR1 * g 1 * star omR1 = g 2 := by
              change omR1 * (omR1 ^ 1 * q₀ * star (omR1 ^ 1)) * star omR1 = omR1 ^ 2 * q₀ * star (omR1 ^ 2)
              simp only [pow_one, pow_two, star_mul, mul_assoc]
            rw [h12]; exact hab)
        · rfl
      have hF_eq : F = Set.range g := by
        ext q
        constructor
        · rintro ⟨hq, hqx⟩
          rw [← hx_eq] at hqx
          obtain ⟨_, u, hu, hnu, hconj⟩ := Quotient.exact hqx
          dsimp only at hconj
          have hconj' : star u * q₀ * u = q := by
            have hsu : star u * u = 1 := by
              have := mul_star_eq_nrd (star u); rw [nrd_star_B2, star_star, hnu] at this; simpa using this
            calc star u * q₀ * u = (star u * u) * q * (star u * u) := by
                  rw [← hconj]; simp only [mul_assoc]
              _ = q := by rw [hsu, one_mul, mul_one]
          have hsu_mem : star u ∈ R1 := by
            have hu0 : u ∈ ord 0 := hi ▸ hu
            exact star_mem_ord (i := 0) hu0
          have hnsu : nrd (star u) = 1 := by rw [nrd_star_B2, hnu]
          rcases R1_unit_eq hsu_mem hnsu with h1 | h1 | h1 | h1 | h1 | h1
          · refine ⟨0, ?_⟩
            have hu_eq : u = 1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨0, ?_⟩
            have hu_eq : u = -1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨1, ?_⟩
            have hu_eq : u = star omR1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨1, ?_⟩
            have hu_eq : u = -star omR1 := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g]
          · refine ⟨2, ?_⟩
            have hu_eq : u = star (omR1 * omR1) := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g, pow_two]
          · refine ⟨2, ?_⟩
            have hu_eq : u = -star (omR1 * omR1) := by have := congrArg star h1; simpa using this
            rw [← hconj', h1, hu_eq]; simp [g, pow_two]
        · rintro ⟨k, rfl⟩
          have hu : omR1 ^ (k : ℕ) ∈ R1 := R1.pow_mem omR1_mem _
          have hnu : nrd (omR1 ^ (k : ℕ)) = 1 := by
            induction (k : ℕ) with
            | zero => simp [nrd]
            | succ m ih => rw [pow_succ, nrd_mul_B2', ih, omR1_nrd, one_mul]
          have hmem : g k ∈ EmbPos n i := hi ▸ hconj_emb _ hu hnu q₀ hq₀'
          refine ⟨hmem, ?_⟩
          rw [← hx_eq]
          apply Quotient.sound
          refine ⟨rfl, star (omR1 ^ (k : ℕ)), ?_, by rwa [nrd_star_B2], ?_⟩
          · show star (omR1 ^ (k : ℕ)) ∈ ord i; rw [hi]; exact star_mem_ord (i := 0) hu
          · dsimp only [g]
            have hsu : star (omR1 ^ (k : ℕ)) * omR1 ^ (k : ℕ) = 1 := by
              have := mul_star_eq_nrd (star (omR1 ^ (k : ℕ))); rw [nrd_star_B2, star_star, hnu] at this; simpa using this
            calc star (omR1 ^ (k : ℕ)) * (omR1 ^ (k : ℕ) * q₀ * star (omR1 ^ (k : ℕ))) * star (star (omR1 ^ (k : ℕ)))
                = (star (omR1 ^ (k : ℕ)) * omR1 ^ (k : ℕ)) * q₀ * (star (omR1 ^ (k : ℕ)) * omR1 ^ (k : ℕ)) := by
                  rw [star_star]; simp only [mul_assoc]
              _ = q₀ := by rw [hsu, one_mul, mul_one]
      rw [hF_eq, Set.ncard_range_of_injective hg_inj, Nat.card_fin]
  · -- `i = 1` (`R2`), `wOrd 1 = 1`
    have hF_rw : F.ncard * (if n = 3 then 6 else 2) = 2 * wOrd i ↔
        F.ncard * (if n = 3 then 6 else 2) = 2 := by rw [hi]; simp [wOrd]
    rw [hF_rw]
    have hq₀' : q₀ ∈ EmbPos n 1 := hi ▸ hq₀
    have hn3 : n ≠ 3 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hq₀'.1.1
      have hre := sqD_re (by omega : -(3 : ℤ) < 0) hq₀'.1
      have hsq : sqD (-(3 : ℤ)) q₀ = ⟨0, ((-3 * x 1 + 8 * x 2 : ℤ) : ℚ),
          ((-3 * x 1 + 8 * x 3 : ℤ) : ℚ), ((x 1 : ℤ) : ℚ)⟩ := by
        have h3B : (3 : B2) = ⟨3, 0, 0, 0⟩ := by
          change algebraMap ℚ B2 3 = ⟨3, 0, 0, 0⟩
          ext <;> simp
        ext
        · exact hre
        · rw [← hx, ofCoord_R2]; simp [sqD, h3B]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD, h3B]; ring
        · rw [← hx, ofCoord_R2]; simp [sqD, h3B]; ring
      have hnrd := nrd_sqD (by omega : -(3 : ℤ) < 0) hq₀'.1
      rw [hsq, nrd] at hnrd; dsimp only at hnrd
      have h3 : (-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1) ^ 2 = 3 := by
        exact_mod_cast (by push_cast at hnrd ⊢; linarith :
          (((-3 * x 1 + 8 * x 2) ^ 2 + (-3 * x 1 + 8 * x 3) ^ 2 + (x 1) ^ 2 : ℤ) : ℚ) = 3)
      have h1 : x 1 ^ 2 ≤ 3 := by nlinarith [sq_nonneg (-3 * x 1 + 8 * x 2), sq_nonneg (-3 * x 1 + 8 * x 3)]
      have h2 : (-3 * x 1 + 8 * x 2) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 3)]
      have h2' : (-3 * x 1 + 8 * x 3) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (x 1), sq_nonneg (-3 * x 1 + 8 * x 2)]
      have h3' : -1 ≤ x 1 ∧ x 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h4 : -1 ≤ -3 * x 1 + 8 * x 2 ∧ -3 * x 1 + 8 * x 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h5 : -1 ≤ -3 * x 1 + 8 * x 3 ∧ -3 * x 1 + 8 * x 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hx1_ne0 : x 1 ≠ 0 := by
        intro h0; rw [h0] at h3 h4 h5
        have : x 2 = 0 := by omega
        have : x 3 = 0 := by omega
        rw [‹x 2 = 0›, ‹x 3 = 0›] at h3; norm_num at h3
      omega
    simp only [hn3, ↓reduceIte]
    have hF_eq : F = {q₀} := by
      ext q
      constructor
      · rintro ⟨hq, hqx⟩
        rw [← hx_eq] at hqx
        obtain ⟨_, u, hu, hnu, hconj⟩ := Quotient.exact hqx
        dsimp only at hconj
        have hu1 : u ∈ R2 := by
          have : u ∈ ord 1 := hi ▸ hu
          exact this
        rcases R2_unit_eq_pm_one hu1 hnu with rfl | rfl <;>
          · simp only [one_mul, mul_one, star_one, neg_mul, mul_neg, star_neg, neg_neg] at hconj
            exact hconj
      · rintro rfl; exact ⟨hq₀, hx_eq⟩
    rw [hF_eq, Set.ncard_singleton]

private lemma coeff32_eq_sum_X_X {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (m : ℕ) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    coeff32 m (grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2)) =
      (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
        ∑ x₁ : X n, ∑ x₂ : X n,
          ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) := by
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  have hsc : grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) =
      (((if n = 3 then 3 else 1 : ℕ) : ℂ) ^ 2)⁻¹ •
        grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1 : ℕ) / 6)
          ((e2 n : ℚ) * (if n = 3 then 3 else 1 : ℕ) / 2) := by
    rw [← grossTheta32_scale n]; split_ifs <;> simp
  rw [hsc, coeff32_grossTheta32_eq_sum_bimod hn8 m]
  set wK : ℕ := Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ
  have hwK_pos : 0 < wK := by rw [show wK = if n = 3 then 6 else 2 from card_units_OK hn_sq hn8]; split_ifs <;> omega
  have hwK_ne : (wK : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  -- For each `i : Fin 2`, partition `EmbPos n i` into fibers over `{x : X n | x.out.1 = i}`.
  have hpart : ∀ i : Fin 2, ((EmbPos n i).ncard : ℂ) =
      ((2 * wOrd i : ℂ) / (wK : ℂ)) * ((Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card : ℂ) := by
    intro i
    have hfin_i : (EmbPos n i).Finite := by
      fin_cases i
      · exact (embPos0_ncard hn8).1
      · exact (embPos1_ncard hn8).1
    have hEq : (EmbPos n i).ncard * wK = (Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card * (2 * wOrd i) := by
      let S_i : Finset (X n) := Finset.univ.filter (fun x : X n ↦ x.out.1 = i)
      let fib : X n → Set B2 := fun x ↦
        {q : B2 | ∃ hq : q ∈ EmbPos n i, Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩ = x}
      have hdisj : Set.PairwiseDisjoint (S_i : Set (X n)) fib := by
        intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro q ⟨hq₁, rfl⟩ ⟨hq₂, h2⟩
        exact hne h2
      have hunion : EmbPos n i = ⋃ x ∈ (S_i : Set (X n)), fib x := by
        ext q
        simp only [Set.mem_iUnion, fib, Set.mem_ofPred, Finset.mem_coe, S_i, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hq
          set x := Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩
          have hx_i : x.out.1 = i := (Quotient.exact (Quotient.out_eq x)).1
          exact ⟨x, hx_i, hq, rfl⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      have hncard_sum : (EmbPos n i).ncard = ∑ x ∈ S_i, (fib x).ncard := by
        classical
        rw [hunion]
        have hfin_fib : ∀ x ∈ S_i, (fib x).Finite := fun x _ ↦
          hfin_i.subset fun q ⟨hq, _⟩ ↦ hq
        have hbi : ∀ (s : Finset (X n)), Set.PairwiseDisjoint (s : Set (X n)) fib →
            (∀ x ∈ s, (fib x).Finite) → (⋃ x ∈ (s : Set (X n)), fib x).ncard = ∑ x ∈ s, (fib x).ncard := by
          intro s
          induction s using Finset.induction with
          | empty => intros; simp
          | @insert a s ha ih =>
            intro hdisj' hfin'
            rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
            have hdisj_a : Disjoint (fib a) (⋃ x ∈ (s : Set (X n)), fib x) := by
              rw [Set.disjoint_iUnion₂_right]
              intro x hx
              exact hdisj' (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
                (fun h ↦ ha (h ▸ Finset.mem_coe.mp hx))
            have hfin_u : (⋃ x ∈ (s : Set (X n)), fib x).Finite :=
              s.finite_toSet.biUnion fun x hx ↦ hfin' x (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
            rw [Set.ncard_union_eq hdisj_a (hfin' a (Finset.mem_insert_self a s)) hfin_u,
              ih (hdisj'.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
                (fun x hx ↦ hfin' x (Finset.mem_insert_of_mem hx))]
        exact hbi S_i hdisj hfin_fib
      rw [hncard_sum, Finset.sum_mul]
      have hterm : ∀ x ∈ S_i, (fib x).ncard * wK = 2 * wOrd i := by
        intro x hx
        have hx_i : x.out.1 = i := (Finset.mem_filter.mp hx).2
        have h := fiber_embPos_ncard hn_sq hn8 x
        rw [hx_i] at h
        exact h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hEq_c : ((EmbPos n i).ncard : ℂ) * (wK : ℂ) =
        ((Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card : ℂ) * (2 * (wOrd i : ℂ)) := by
      exact_mod_cast hEq
    field_simp [hwK_ne]
    linear_combination hEq_c
  have hterm_ij : ∀ i j : Fin 2,
      (1 / (2 * (wOrd i : ℂ) * (wOrd j : ℂ))) *
        (((EmbPos n i) ×ˢ (EmbPos n j) ×ˢ {b ∈ bimod i j | nrd b = (m : ℚ)}).ncard : ℂ) =
      (2 / (wK : ℂ) ^ 2) *
        ∑ x₁ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = i),
          ∑ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
            ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) := by
    intro i j
    rw [Set.ncard_prod, Set.ncard_prod]
    push_cast
    rw [hpart i, hpart j]
    have hwi : (wOrd i : ℂ) ≠ 0 := by fin_cases i <;> simp [wOrd]
    have hwj : (wOrd j : ℂ) ≠ 0 := by fin_cases j <;> simp [wOrd]
    have hsum_const : ∑ x₁ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = i),
        ∑ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
          ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
        ((Finset.univ.filter (fun x : X n ↦ x.out.1 = i)).card : ℂ) *
        ((Finset.univ.filter (fun x : X n ↦ x.out.1 = j)).card : ℂ) *
        ({b ∈ bimod i j | nrd b = (m : ℚ)}.ncard : ℂ) := by
      have h1 : ∀ x₁ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = i),
          ∑ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
            ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
          ((Finset.univ.filter (fun x : X n ↦ x.out.1 = j)).card : ℂ) *
            ({b ∈ bimod i j | nrd b = (m : ℚ)}.ncard : ℂ) := by
        intro x₁ hx₁
        have h1' : x₁.out.1 = i := (Finset.mem_filter.mp hx₁).2
        have h2 : ∀ x₂ ∈ Finset.univ.filter (fun x : X n ↦ x.out.1 = j),
            ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
              ({b ∈ bimod i j | nrd b = (m : ℚ)}.ncard : ℂ) := by
          intro x₂ hx₂
          rw [h1', (Finset.mem_filter.mp hx₂).2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_const]
    field_simp [hwi, hwj, hwK_ne]
  simp_rw [hterm_ij, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : X n ↦ x.out.1)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  exact Finset.sum_fiberwise_of_maps_to (g := fun x : X n ↦ x.out.1)
    (fun _ _ ↦ Finset.mem_univ _) _

open Classical in
private noncomputable def idealClassCountNeg {n : ℕ} [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (m : ℕ) : ℕ :=
  ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) m).filter
    (fun I ↦ ClassGroup.mk0 I = A)).card

private noncomputable def classGroupNegEquivD_aux {d₁ d₂ : ℚ}
    [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (h : d₁ = d₂) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ d₁ 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ d₂ 0)) := by
  subst h; exact MulEquiv.refl _

private noncomputable def classGroupNegEquivD {n : ℕ}
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))] :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0)) :=
  classGroupNegEquivD_aux (by push_cast; rfl)

private lemma idealClassCountNeg_eq {n : ℕ}
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (m : ℕ) :
    idealClassCountNeg A m = idealClassCount (D := -(n : ℤ)) (classGroupNegEquivD A) m := by
  have h : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  classical
  have hgen : ∀ (d₁ d₂ : ℚ) [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (heq : d₁ = d₂)
      (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ d₁ 0))),
      ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ d₁ 0)) m).filter
        (fun I ↦ ClassGroup.mk0 I = A)).card =
      ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ d₂ 0)) m).filter
        (fun I ↦ ClassGroup.mk0 I = classGroupNegEquivD_aux heq A)).card := by
    intro d₁ d₂ _ _ heq A; subst heq; rfl
  exact hgen _ _ h A

private lemma idealClassCountNeg_inv {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) (m : ℕ) :
    idealClassCountNeg A⁻¹ m = idealClassCountNeg A m := by
  classical
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  simp only [idealClassCountNeg]
  let f : nonZeroDivisors (Ideal (𝓞 K)) → nonZeroDivisors (Ideal (𝓞 K)) := fun I ↦
    ⟨starIdeal hn_sq hn8 I.1, mem_nonZeroDivisors_of_ne_zero (by
      intro hb; have := absNorm_starIdeal hn_sq hn8 I.1
      rw [Submodule.zero_eq_bot] at hb; rw [hb, Ideal.absNorm_bot] at this
      exact nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp this.symm))⟩
  have hf_invol : ∀ I, f (f I) = I := by
    intro I; apply Subtype.ext; ext α
    change α ∈ starIdeal hn_sq hn8 (starIdeal hn_sq hn8 I.1) ↔ α ∈ I.1
    rw [mem_starIdeal_iff, mem_starIdeal_iff, starOK_invol]
  refine Finset.card_bij (fun I _ ↦ f I) ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Ideal.mem_absNormFiber] at hI ⊢
    exact ⟨by change Ideal.absNorm (starIdeal hn_sq hn8 I.1) = m; rw [absNorm_starIdeal, hI.1],
      by rw [classGroup_mk0_starIdeal hn_sq hn8 I, hI.2, inv_inv]⟩
  · intro I₁ _ I₂ _ h
    have := congrArg f h; rwa [hf_invol, hf_invol] at this
  · intro I hI
    refine ⟨f I, ?_, hf_invol I⟩
    simp only [Finset.mem_filter, Ideal.mem_absNormFiber] at hI ⊢
    exact ⟨by change Ideal.absNorm (starIdeal hn_sq hn8 I.1) = m; rw [absNorm_starIdeal, hI.1],
      by rw [classGroup_mk0_starIdeal hn_sq hn8 I, hI.2]⟩

private lemma comm_sqD_iff_mem_range_embNeg {n : ℕ} (hn_pos : 0 < n) {i : Fin 2}
    {q : B2} (hq : q ∈ Emb (-(n : ℤ)) i) (z : B2) :
    sqD (-(n : ℤ)) q * z = z * sqD (-(n : ℤ)) q ↔
      ∃ α : QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0, embNeg n q (sqD_sq hq) α = z := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let v := sqD (-(n : ℤ)) q
  have hv_re : v.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq
  have hv_sq : v * v = ((-(n : ℤ) : ℚ) : B2) := sqD_sq hq
  constructor
  · intro hcomm
    let w : B2 := z - ((z.re : ℚ) : B2)
    have hw_re : w.re = 0 := by simp [w]
    have hv_star : star v = -v := by ext <;> simp [hv_re]
    have hw_star : star w = -w := by ext <;> simp [hw_re]
    have hvw_comm : v * w = w * v := by
      have hc : v * ((z.re : ℚ) : B2) = ((z.re : ℚ) : B2) * v := by ext <;> simp <;> ring
      dsimp only [w]
      rw [mul_sub, sub_mul, hc]
      exact congrArg (· - ((z.re : ℚ) : B2) * v) hcomm
    have hvw_star : star (v * w) = v * w := by
      rw [star_mul, hw_star, hv_star, neg_mul, mul_neg, neg_neg, ← hvw_comm]
    have hvw_rat : v * w = (((v * w).re : ℚ) : B2) := by
      have hi := congrArg QuaternionAlgebra.imI hvw_star
      have hj := congrArg QuaternionAlgebra.imJ hvw_star
      have hk := congrArg QuaternionAlgebra.imK hvw_star
      simp at hi hj hk
      ext
      · simp
      · simp; linarith
      · simp; linarith
      · simp; linarith
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hw_eq : w = (-(v * w).re / (n : ℚ)) • v := by
      have h1 := congrArg (v * ·) hvw_rat
      rw [← mul_assoc, hv_sq, ← smul_eq_mul_rat_B2] at h1
      have h2 : v * (((v * w).re : ℚ) : B2) = (v * w).re • v := by
        rw [show v * (((v * w).re : ℚ) : B2) = (((v * w).re : ℚ) : B2) * v by ext <;> simp <;> ring,
          ← smul_eq_mul_rat_B2]
      rw [h2] at h1
      have h3 := congrArg ((-(n : ℚ))⁻¹ • ·) h1
      simp only [Int.cast_natCast, smul_smul] at h3
      have hinv : (-(n : ℚ))⁻¹ * -(n : ℚ) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hn_ne)
      rw [hinv, one_smul] at h3
      exact h3.trans (by congr 1; ring)
    refine ⟨⟨z.re, -(v * w).re / (n : ℚ)⟩, ?_⟩
    change ((z.re : ℚ) : B2) + (-(v * w).re / (n : ℚ)) • v = z
    rw [← hw_eq]; simp [w]
  · rintro ⟨α, rfl⟩
    change v * (((α.re : ℚ) : B2) + α.im • v) = (((α.re : ℚ) : B2) + α.im • v) * v
    rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hc : v * ((α.re : ℚ) : B2) = ((α.re : ℚ) : B2) * v := by ext <;> simp <;> ring
    rw [hc]

private lemma card_intertwining_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i j : Fin 2} {q₁ q₂ : B2}
    (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)))
    (hA : clKAct hn_sq hn8 A (Quotient.mk (EmbPosEquiv n) ⟨i, q₁, hq₁⟩) =
      Quotient.mk (EmbPosEquiv n) ⟨j, q₂, hq₂⟩)
    {m : ℕ} (hm : 0 < m) :
    {b ∈ bimod i j | nrd b = (m : ℚ) ∧ q₁ * b = b * q₂}.ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ * idealClassCountNeg A m := by
  classical
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q₁ (sqD_sq hq₁.1)
  have hn_pos : 0 < n := by omega
  obtain ⟨I₀, hI₀_cls, hI₀_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd
  have hny₀_val : nrd y₀ = (Ideal.absNorm I₀.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd hJ₀_hur
  set q' := (nrd y₀)⁻¹ • (star y₀ * q₁ * y₀)
  have hq'_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₁.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq₁ (by rw [← hαq]; exact hord₀ αq)
  rw [clKAct_eq_of_rep hn_sq hn8 A hq₁ I₀ hI₀_cls hI₀_odd ⟨m₀, hny₀⟩ hJ₀_ord hq'_mem] at hA
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact hA
  dsimp only at hj_eq hu₀_conj
  subst hj_eq
  let y : B2 := y₀ * star u₀
  have hny_eq : nrd y = (Ideal.absNorm I₀.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hny₀_val, hnu₀, mul_one]
  have hny_pos : 0 < nrd y := by
    rw [hny_eq]
    have hI₀_ne : I₀.1 ≠ ⊥ := nonZeroDivisors.ne_zero I₀.2
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI₀_ne))
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := by
    have := mul_star_eq_nrd (star y); rwa [nrd_star_B2, star_star] at this
  have hq₁y : q₁ * y = y * q₂ := by
    have hny₀_ne : nrd y₀ ≠ 0 := by rw [hny₀_val, ← hny_eq]; exact hny_pos.ne'
    have h1 : star y * q₁ * y = nrd y • q₂ := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q₁ * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_ne, one_smul]
      calc star y * q₁ * y = (u₀ * star y₀) * q₁ * (y₀ * star u₀) := by simp [y, star_mul, hsu]
        _ = u₀ * (star y₀ * q₁ * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd y • q₂ := by rw [hu₀_conj, hny_eq, hny₀_val]
    have h2 := congrArg (y * ·) h1
    rw [← mul_assoc y, ← mul_assoc y, hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd y)⁻¹ • ·) h2
    simpa [smul_smul, hny_pos.ne', mul_assoc] using h3
  have hJ_ord : ∀ z, z ∈ ord i ∧ z ∈ J_of_ideal q₁ hq₁.1 I₀.1 ↔ ∃ c ∈ bimod j₀ i, z = y * c := by
    intro z
    rw [hJ₀_ord]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨u₀ * c, ord_mul_bimod_mem hu₀_ord hc, ?_⟩
      have hsu : star u₀ * u₀ = 1 := by
        have := mul_star_eq_nrd (star u₀); rw [nrd_star_B2, star_star, hnu₀] at this; simpa using this
      simp only [y, mul_assoc, ← mul_assoc (star u₀) u₀, hsu, one_mul]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨star u₀ * c, ord_mul_bimod_mem (star_mem_ord hu₀_ord) hc, by simp only [y, mul_assoc]⟩
  rw [← idealClassCountNeg_inv hn_sq hn8 A m]
  set Sb : Set B2 := {b ∈ bimod i j₀ | nrd b = (m : ℚ) ∧ q₁ * b = b * q₂}
  set SI : Finset (nonZeroDivisors (Ideal (𝓞 K))) :=
    (Ideal.absNormFiber (𝓞 K) m).filter (fun I ↦ ClassGroup.mk0 I = A⁻¹)
  change Sb.ncard = Nat.card (𝓞 K)ˣ * SI.card
  -- Every `b ∈ Sb` gives a unique `α ∈ I₀.1` with `φ α = y * star b` and `absNorm (span {α}) = absNorm I₀ * m`!
  have hb_to_α : ∀ b ∈ Sb, ∃ α : 𝓞 K, α ∈ I₀.1 ∧ φ α = y * star b ∧
      Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
    intro b ⟨hb_bimod, hnb, hqb⟩
    have hsb : star b ∈ bimod j₀ i := star_mem_bimod hb_bimod
    have hyb_mem := (hJ_ord (y * star b)).mpr ⟨star b, hsb, rfl⟩
    have hcomm_q : q₁ * (y * star b) = (y * star b) * q₁ := by
      have hsb_q : star b * q₁ = q₂ * star b := by
        have h1 := congrArg star hqb
        simp only [star_mul] at h1
        have htr₁ : q₁ + star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
          simp [sqD] at this
          ext <;> simp; linarith
        have htr₂ : q₂ + star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1
          simp [sqD] at this
          ext <;> simp; linarith
        have hsq₁ : star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₁ := eq_sub_of_add_eq' htr₁
        have hsq₂ : star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₂ := eq_sub_of_add_eq' htr₂
        rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
        have hc : star b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star b := by ext <;> simp <;> ring
        rw [hc] at h1
        have := congrArg (fun z ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star b - z) h1
        simpa using this
      rw [← mul_assoc q₁ y (star b), hq₁y, mul_assoc y q₂ (star b), ← hsb_q, ← mul_assoc y (star b) q₁]
    have hcomm_sq : sqD (-(n : ℤ)) q₁ * (y * star b) = (y * star b) * sqD (-(n : ℤ)) q₁ := by
      simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm_q]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * (y * star b) = (y * star b) * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [hc]
    obtain ⟨αK, hαK⟩ := (comm_sqD_iff_mem_range_embNeg hn_pos hq₁.1 _).mp hcomm_sq
    have hα_int : IsIntegral ℤ αK :=
      (embNeg_mem_hurwitz_iff hn_sq hn8 hq₁.1 αK).mp (by rw [hαK]; exact ord_le_hurwitz i hyb_mem.1)
    let α : 𝓞 K := ⟨αK, hα_int⟩
    have hα_I₀ : α ∈ I₀.1 := (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ α).mp
      (by change φ αK ∈ J_of_ideal q₁ hq₁.1 I₀.1; rw [hαK]; exact hyb_mem.2)
    have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
      rw [Ideal.absNorm_span_singleton]
      have hφ_nrd_gen : ∀ α : 𝓞 K, nrd (φ α) = (Algebra.norm ℤ α : ℚ) := by
        intro α
        have hv_re : (sqD (-(n : ℤ)) q₁).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
        have hv_nrd : nrd (sqD (-(n : ℤ)) q₁) = (n : ℚ) := by
          have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1; push_cast at this; linarith
        have hcoe_q : ∀ r : ℚ, ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := fun r ↦ by ext <;> simp
        have hφ_nrd : nrd (φ α) = (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
          change nrd ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q₁) = _
          rw [hcoe_q]
          simp only [nrd, hv_re, zero_pow two_ne_zero] at hv_nrd ⊢
          simp [hv_re]
          linear_combination ((α : K).im ^ 2) * hv_nrd
        rw [hφ_nrd]
        have h1 := Algebra.coe_norm_int α
        have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (α : K)
        have h3 := QuadraticAlgebra.norm_def (α : K)
        have h1' : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := h1
        rw [h1', h2, h3]; push_cast; ring
      have hnrd_α : nrd (φ α) = (Algebra.norm ℤ α : ℚ) := hφ_nrd_gen α
      have hprod : (Algebra.norm ℤ α : ℚ) = (Ideal.absNorm I₀.1 : ℚ) * (m : ℚ) := by
        rw [← hnrd_α]
        change nrd (φ αK) = _
        rw [hαK, nrd_mul_B2', nrd_star_B2, hny_eq, hnb]
      have hprod_z : Algebra.norm ℤ α = (Ideal.absNorm I₀.1 * m : ℕ) := by
        exact_mod_cast (by push_cast; exact hprod : (Algebra.norm ℤ α : ℚ) = ((Ideal.absNorm I₀.1 * m : ℕ) : ℚ))
      rw [hprod_z, Int.natAbs_natCast]
    exact ⟨α, hα_I₀, hαK, hα_norm⟩
  -- For each `I ∈ SI`, `I₀ * I` is principal: choose a generator `α_I`!
  have hgen : ∀ I ∈ SI, ∃ α : 𝓞 K, I₀.1 * I.1 = Ideal.span {α} := by
    intro I hI
    have hcls : ClassGroup.mk0 (I₀ * I) = 1 := by
      rw [map_mul, hI₀_cls, (Finset.mem_filter.mp hI).2, mul_inv_cancel]
    rw [ClassGroup.mk0_eq_one_iff] at hcls
    obtain ⟨α, hα⟩ := hcls
    exact ⟨α, hα⟩
  choose αI hαI using hgen
  -- Build a bijection `(SI × (𝓞 K)ˣ) ≃ Sb`!
  have hcard_Sb : Sb.ncard = (SI.card * Nat.card (𝓞 K)ˣ) := by
    have : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [card_units_OK hn_sq hn8]; split_ifs <;> omega)
    have : Fintype (𝓞 K)ˣ := Fintype.ofFinite (𝓞 K)ˣ
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe, ← Fintype.card_prod,
      ← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := ↥SI × (𝓞 K)ˣ)]
    symm
    -- Map `(I, u) ↦ star c` where `y * c = φ (αI I * u)`!
    have hmap_ex : ∀ p : ↥SI × (𝓞 K)ˣ, ∃ b ∈ Sb, y * star b = φ (αI p.1.1 p.1.2 * (p.2 : 𝓞 K)) := by
      intro ⟨⟨I, hI⟩, u⟩
      set α := αI I hI * (u : 𝓞 K)
      have hα_span : Ideal.span {α} = I₀.1 * I.1 := by
        rw [hαI I hI]
        exact Ideal.span_singleton_mul_right_unit u.isUnit _
      have hα_I₀ : α ∈ I₀.1 := by
        have hle : Ideal.span {α} ≤ I₀.1 := by rw [hα_span]; exact Ideal.mul_le_left
        exact hle (Ideal.subset_span rfl)
      have hφ_mem : φ α ∈ ord i ∧ φ α ∈ J_of_ideal q₁ hq₁.1 I₀.1 :=
        ⟨embNeg_mem_ord hn_sq hn8 hq₁.1 α, (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ α).mpr hα_I₀⟩
      obtain ⟨c, hc_bimod, hc_eq⟩ := (hJ_ord (φ α)).mp hφ_mem
      refine ⟨star c, ⟨star_mem_bimod hc_bimod, ?_, ?_⟩, by rw [star_star]; exact hc_eq.symm⟩
      · -- `nrd (star c) = m`
        have hN_α : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
          rw [hα_span, map_mul, (Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI).1)]
        have hnrd_α : nrd (φ α) = (Ideal.absNorm I₀.1 : ℚ) * (m : ℚ) := by
          have hv_re : (sqD (-(n : ℤ)) q₁).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
          have hv_nrd : nrd (sqD (-(n : ℤ)) q₁) = (n : ℚ) := by
            have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1; push_cast at this; linarith
          have hcoe_q : ∀ r : ℚ, ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := fun r ↦ by ext <;> simp
          have hφ_nrd : nrd (φ α) = (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
            change nrd ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q₁) = _
            rw [hcoe_q]
            simp only [nrd, hv_re, zero_pow two_ne_zero] at hv_nrd ⊢
            simp [hv_re]
            linear_combination ((α : K).im ^ 2) * hv_nrd
          have h1 := Algebra.coe_norm_int α
          have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (α : K)
          have h3 := QuadraticAlgebra.norm_def (α : K)
          have h4 : (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 = (Algebra.norm ℤ α : ℚ) := by
            have h1' : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := h1
            rw [h1', h2, h3]; push_cast; ring
          have h5 : (0 : ℚ) ≤ (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
            have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
            nlinarith [sq_nonneg (α : K).re, sq_nonneg (α : K).im]
          have h6 : 0 ≤ Algebra.norm ℤ α := by exact_mod_cast (h4 ▸ h5)
          have h7 : Ideal.absNorm (Ideal.span {α}) = (Algebra.norm ℤ α).natAbs := Ideal.absNorm_span_singleton α
          have h8 : (Algebra.norm ℤ α : ℚ) = (Ideal.absNorm (Ideal.span {α}) : ℚ) := by
            rw [h7]
            have h9 : ((Algebra.norm ℤ α).natAbs : ℤ) = Algebra.norm ℤ α := Int.natAbs_of_nonneg h6
            rw [← Int.cast_natCast (Algebra.norm ℤ α).natAbs, h9]
          rw [hφ_nrd, h4, h8, hN_α, Nat.cast_mul]
        rw [hc_eq, nrd_mul_B2', hny_eq] at hnrd_α
        rw [nrd_star_B2]
        exact mul_left_cancel₀ (by linarith [hny_pos, hny_eq] : (Ideal.absNorm I₀.1 : ℚ) ≠ 0) hnrd_α
      · -- `q₁ * star c = star c * q₂`
        have hcomm : q₁ * (y * c) = (y * c) * q₁ := by
          rw [← hc_eq]
          have := (comm_sqD_iff_mem_range_embNeg hn_pos hq₁.1 (φ α)).mpr ⟨(α : K), rfl⟩
          simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at this
          have hcc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * φ α = φ α * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hcc] at this
          have h2 : (2 : ℚ) • (q₁ * φ α) = (2 : ℚ) • (φ α * q₁) := by
            have h' := congrArg (· + φ α * (((-(n : ℤ) : ℤ) : ℚ) : B2)) this
            simpa [sub_add_cancel] using h'
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
          simpa [smul_smul] using h3
        have hcq : c * q₁ = q₂ * c := by
          have h1 : y * (q₂ * c) = y * (c * q₁) := by
            rw [← mul_assoc, ← hq₁y, mul_assoc, hcomm, mul_assoc]
          have h2 := congrArg (star y * ·) h1
          rw [← mul_assoc (star y) y, ← mul_assoc (star y) y, hsy_y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h2
          have h3 := congrArg ((nrd y)⁻¹ • ·) h2
          simpa [smul_smul, hny_pos.ne'] using h3.symm
        have h1 := congrArg star hcq
        simp only [star_mul] at h1
        have htr₁ : q₁ + star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1; simp [sqD] at this; ext <;> simp; linarith
        have htr₂ : q₂ + star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
          have := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1; simp [sqD] at this; ext <;> simp; linarith
        have hsq₁ : star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₁ := eq_sub_of_add_eq' htr₁
        have hsq₂ : star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₂ := eq_sub_of_add_eq' htr₂
        rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
        have hcc : star c * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star c := by ext <;> simp <;> ring
        rw [hcc] at h1
        have := congrArg (fun z ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star c - z) h1
        simpa using this
    choose g hg_mem hg_eq using hmap_ex
    refine Set.ncard_congr (fun p _ ↦ g p) (fun p _ ↦ hg_mem p) ?_ ?_
    · intro p₁ p₂ _ _ hgp
      have hφ_eq : φ (αI p₁.1.1 p₁.1.2 * (p₁.2 : 𝓞 K)) = φ (αI p₂.1.1 p₂.1.2 * (p₂.2 : 𝓞 K)) := by
        rw [← hg_eq p₁, ← hg_eq p₂, hgp]
      have hα_eq : αI p₁.1.1 p₁.1.2 * (p₁.2 : 𝓞 K) = αI p₂.1.1 p₂.1.2 * (p₂.2 : 𝓞 K) :=
        Subtype.ext (RingHom.injective φ.toRingHom hφ_eq)
      have hI_eq : p₁.1 = p₂.1 := by
        apply Subtype.ext; apply Subtype.ext
        have h1 : I₀.1 * p₁.1.1.1 = I₀.1 * p₂.1.1.1 := by
          calc I₀.1 * p₁.1.1.1 = Ideal.span {αI p₁.1.1 p₁.1.2} := hαI p₁.1.1 p₁.1.2
            _ = Ideal.span {αI p₁.1.1 p₁.1.2 * (p₁.2 : 𝓞 K)} :=
                (Ideal.span_singleton_mul_right_unit p₁.2.isUnit _).symm
            _ = Ideal.span {αI p₂.1.1 p₂.1.2 * (p₂.2 : 𝓞 K)} := by rw [hα_eq]
            _ = Ideal.span {αI p₂.1.1 p₂.1.2} :=
                Ideal.span_singleton_mul_right_unit p₂.2.isUnit _
            _ = I₀.1 * p₂.1.1.1 := (hαI p₂.1.1 p₂.1.2).symm
        exact mul_left_cancel₀ (nonZeroDivisors.ne_zero I₀.2) h1
      rcases p₁ with ⟨I₁, u₁⟩; rcases p₂ with ⟨I₂, u₂⟩
      dsimp only at hI_eq hα_eq
      subst hI_eq
      have hα_ne0 : αI I₁.1 I₁.2 ≠ 0 := by
        intro h0
        have h1 := hαI I₁.1 I₁.2
        rw [h0, Ideal.span_singleton_zero] at h1
        have h2 := congrArg Ideal.absNorm h1
        rw [map_mul, Ideal.absNorm_bot, Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp I₁.2).1] at h2
        have hI₀_pos : 0 < Ideal.absNorm I₀.1 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2))
        nlinarith
      exact Prod.ext rfl (Units.ext (mul_left_cancel₀ hα_ne0 hα_eq))
    · intro b hb
      obtain ⟨α, hα_I₀, hα_eq, hα_norm⟩ := hb_to_α b hb
      obtain ⟨I, hI_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_I₀))
      have hI_norm : Ideal.absNorm I = m := by
        have h1 := congrArg Ideal.absNorm hI_eq
        rw [map_mul, hα_norm] at h1
        have hI₀_pos : 0 < Ideal.absNorm I₀.1 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2))
        exact mul_left_cancel₀ hI₀_pos.ne' h1.symm
      have hI_ne : I ≠ ⊥ := by
        intro hb'; rw [hb', Ideal.absNorm_bot] at hI_norm; omega
      let I' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩
      have hI'_cls : ClassGroup.mk0 I' = A⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← hI₀_cls, ← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨α, hI_eq.symm⟩
      have hI'_mem : I' ∈ SI := Finset.mem_filter.mpr ⟨Ideal.mem_absNormFiber.mpr hI_norm, hI'_cls⟩
      have hspan_eq : Ideal.span {α} = Ideal.span {αI I' hI'_mem} := by
        rw [hI_eq]; exact hαI I' hI'_mem
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
      refine ⟨(⟨I', hI'_mem⟩, u), Set.mem_univ _, ?_⟩
      have h1 : y * star (g (⟨I', hI'_mem⟩, u)) = y * star b := by
        rw [hg_eq]
        dsimp only
        have h1' : (αI I' hI'_mem : K) * ((u : 𝓞 K) : K) = (α : K) := by exact_mod_cast hu
        rw [h1']
        exact hα_eq
      have h2 := congrArg (star y * ·) h1
      rw [← mul_assoc (star y) y, ← mul_assoc (star y) y, hsy_y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h2
      have h3 := congrArg ((nrd y)⁻¹ • ·) h2
      simp only [smul_smul, inv_mul_cancel₀ hny_pos.ne', one_smul] at h3
      have h4 := congrArg star h3
      simpa [star_star] using h4
  rw [hcard_Sb, mul_comm]

private lemma sum_idealClassCountNeg_eq_rK {n : ℕ} (_hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] (m : ℕ) :
    ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)),
      (idealClassCountNeg A m : ℂ) = RankinSelbergOne.rK hD_fund m := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  simp_rw [idealClassCountNeg_eq]
  change ∑ x, (idealClassCount (D := -(n : ℤ)) (classGroupNegEquivD.toEquiv x) m : ℂ) = _
  rw [Equiv.sum_comp classGroupNegEquivD.toEquiv
    (fun A ↦ (idealClassCount (D := -(n : ℤ)) A m : ℂ))]
  have h := sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund (Finset.empty_subset _) m
  dsimp only at h
  have h1 : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0)),
      (genusCharClassGroup hD_neg hD_fund (Finset.empty_subset _) A : ℂ) *
        (idealClassCount (D := -(n : ℤ)) A m : ℂ) =
        (idealClassCount (D := -(n : ℤ)) A m : ℂ) := by
    intro A
    rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund (Finset.empty_subset _)]
    have h1' : (∏ P : ↥(∅ : Finset ℤ), genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr ((Finset.empty_subset _) P.2))) = 1 := Finset.prod_empty
    rw [h1', MonoidHom.one_apply]
    simp
  simp_rw [h1] at h
  rw [h]
  have hprod_empty : (∏ P ∈ (∅ : Finset ℤ), P) = 1 := Finset.prod_empty
  have hprod_all : (∏ Q ∈ primeDiscrsOf hD_fund \ ∅, Q) = -(n : ℤ) := by
    rw [Finset.sdiff_empty, primeDiscrsOf_prod hD_fund]
  convert rGenus_one_left hD_fund m using 2

private lemma sum_boundary_n2_zero {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {m : ℕ} (hm : 0 < m) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
      2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m := by
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hX_nonempty : Nonempty (X n) := by
    have hcard : Nat.card (X n) = NumberField.classNumber K := natCard_X_eq_classNumber hn_sq hn8
    have hpos : 0 < Nat.card (X n) := by rw [hcard]; exact Fintype.card_pos
    exact Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨x₀⟩ := hX_nonempty
  let eX := clK_equiv_X hn_sq hn8 x₀
  have hterm : ∀ A B : ClassGroup (𝓞 K),
      ({b ∈ bimod (eX A).out.1 (eX B).out.1 |
        nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0}.ncard : ℂ) =
      (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B * A⁻¹) m : ℂ) := by
    intro A B
    have hset : {b ∈ bimod (eX A).out.1 (eX B).out.1 |
        nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0} =
        {b ∈ bimod (eX A).out.1 (eX B).out.1 |
          nrd b = (m : ℚ) ∧ (eX A).out.2.1 * b = b * (eX B).out.2.1} := by
      ext b
      simp only [Set.mem_ofPred, and_congr_right_iff]
      intro _ _
      have hn0 : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)
      have hcomm_iff : bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0 ↔
          sqD (-(n : ℤ)) (eX A).out.2.1 * b = b * sqD (-(n : ℤ)) (eX B).out.2.1 := by
        have h1 : bMinus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0 ↔
            sqD (-(n : ℤ)) (eX A).out.2.1 * b * sqD (-(n : ℤ)) (eX B).out.2.1 =
              ((-(n : ℤ) : ℤ) : ℚ) • b := by
          simp only [bMinus]
          constructor
          · intro h0
            have h2 := congrArg ((2 : ℚ) • ·) h0
            simp only [smul_smul, smul_zero, mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul] at h2
            have h3 := sub_eq_zero.mp h2
            have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ) • ·) h3
            simp only [smul_smul, mul_one_div_cancel hn0, one_smul] at h4
            exact h4.symm
          · intro heq
            rw [heq, smul_smul, one_div_mul_cancel hn0, one_smul, sub_self, smul_zero]
        rw [h1]
        have hsqB : sqD (-(n : ℤ)) (eX B).out.2.1 * sqD (-(n : ℤ)) (eX B).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) :=
          sqD_sq (eX B).out.2.2.1
        constructor
        · intro heq
          have h2 := congrArg (· * sqD (-(n : ℤ)) (eX B).out.2.1) heq
          rw [mul_assoc, hsqB, Algebra.smul_mul_assoc] at h2
          have hcomm_r : ∀ v : B2, v * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * v := fun v ↦ by
            ext <;> simp <;> ring
          rw [hcomm_r, ← smul_eq_mul_rat_B2] at h2
          have h3 := congrArg ((((-(n : ℤ) : ℤ) : ℚ))⁻¹ • ·) h2
          simp only [smul_smul, inv_mul_cancel₀ hn0, one_smul] at h3
          exact h3
        · intro heq
          rw [heq, mul_assoc, hsqB]
          rw [show b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b by ext <;> simp <;> ring,
            ← smul_eq_mul_rat_B2]
      rw [hcomm_iff]
      simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * b = b * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
      rw [hc]
      constructor
      · intro h
        have h2 : (2 : ℚ) • ((eX A).out.2.1 * b) = (2 : ℚ) • (b * (eX B).out.2.1) := by
          have h' := congrArg (· + b * (((-(n : ℤ) : ℤ) : ℚ) : B2)) h
          simpa [sub_add_cancel] using h'
        have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
        simpa [smul_smul] using h3
      · intro h; rw [h]
    rw [hset]
    have hact : clKAct hn_sq hn8 (B * A⁻¹) (Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩) =
        Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, (eX B).out.2.1, (eX B).out.2.2⟩ := by
      have hA_out : Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩ = eX A :=
        Quotient.out_eq (eX A)
      have hB_out : Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, (eX B).out.2.1, (eX B).out.2.2⟩ = eX B :=
        Quotient.out_eq (eX B)
      rw [hA_out, hB_out]
      change clKAct hn_sq hn8 (B * A⁻¹) (clKAct hn_sq hn8 A x₀) = clKAct hn_sq hn8 B x₀
      rw [← clKAct_mul, inv_mul_cancel_right]
    exact_mod_cast card_intertwining_eq hn_sq hn8 (eX A).out.2.2 (eX B).out.2.2 (B * A⁻¹) hact hm
  have hreindex : ∑ x₁ : X n, ∑ x₂ : X n,
      ({b ∈ bimod x₁.out.1 x₂.out.1 |
        nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
      ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
        (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B * A⁻¹) m : ℂ) := by
    rw [← Equiv.sum_comp eX]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Equiv.sum_comp eX]
    exact Finset.sum_congr rfl fun B _ ↦ hterm A B
  rw [hreindex]
  have hinner : ∀ A : ClassGroup (𝓞 K),
      ∑ B : ClassGroup (𝓞 K), (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B * A⁻¹) m : ℂ) =
        (Nat.card (𝓞 K)ˣ : ℂ) * RankinSelbergOne.rK hD_fund m := by
    intro A
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_idealClassCountNeg_eq_rK hn_sq hn8 hD_fund m]
    exact Equiv.sum_comp (Equiv.mulRight A⁻¹) (fun C ↦ (idealClassCountNeg C m : ℂ))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcnf := classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
  let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  have heq_d : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have hcnf' : (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) =
      -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
    rw [classNumber_quadratic_congr heq_d, card_units_quadratic_congr heq_d]
    exact hcnf
  have hcard_cls : (Fintype.card (ClassGroup (𝓞 K)) : ℂ) = (NumberField.classNumber K : ℂ) := by
    rw [NumberField.classNumber]
  rw [hcard_cls]
  have hwK_ne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by
    rw [card_units_OK hn_sq hn8]; split_ifs <;> norm_num
  dsimp only [thetaKConstTerm]
  rw [← hcnf']
  dsimp only [K] at hwK_ne ⊢
  field_simp [hwK_ne]

private lemma sum_boundary_n1_zero {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {m : ℕ} (hm : 0 < m) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
      if 32 ∣ m then 2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / 32) else 0 := by
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hbij_W : ∀ {i j : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j),
      {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) q₁ q₂ b = 0}.ncard =
        if 32 ∣ m then
          {u ∈ bimod i j | nrd u = ((m / 32 : ℕ) : ℚ) ∧ q₁ * u = u * tauEmb q₂}.ncard
        else 0 := by
    intro i j q₁ q₂ hq₁ hq₂
    have hW_mem : WAL ∈ ord j := WAL_mem_ord j
    have hW_nrd : nrd WAL = 32 := nrd_WAL
    have hWinv_nrd : nrd WinvAL = 1 / 32 := by simp [nrd, WinvAL]; norm_num
    have hW_mul_inv : WAL * WinvAL = 1 := WAL_mul_WinvAL
    have hWinv_mul : WinvAL * WAL = 1 := WinvAL_mul_WAL
    have hW_conj_sqD : WAL * sqD (-(n : ℤ)) (tauEmb q₂) = -sqD (-(n : ℤ)) q₂ * WAL := by
      have := WAL_mul_sqD_tauEmb (sqD_re hD_neg hq₂.1)
      simpa [neg_mul] using this
    have hn0 : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -(n : ℤ) ≠ 0)
    have hbp_iff : ∀ b : B2, bPlus (-(n : ℤ)) q₁ q₂ b = 0 ↔
        sqD (-(n : ℤ)) q₁ * (b * WinvAL) = (b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) := by
      intro b
      have h1 : bPlus (-(n : ℤ)) q₁ q₂ b = 0 ↔
          sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂ = -(((-(n : ℤ) : ℤ) : ℚ) • b) := by
        simp only [bPlus]
        constructor
        · intro h0
          have h2 := congrArg ((2 : ℚ) • ·) h0
          simp only [smul_smul, smul_zero, mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul] at h2
          have h3 := eq_neg_of_add_eq_zero_right h2
          have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ) • ·) h3
          simp only [smul_neg, smul_smul, mul_one_div_cancel hn0, one_smul] at h4
          exact h4
        · intro heq
          rw [heq, smul_neg, smul_smul, one_div_mul_cancel hn0, one_smul, add_neg_cancel, smul_zero]
      rw [h1]
      have h2 : sqD (-(n : ℤ)) q₁ * b * sqD (-(n : ℤ)) q₂ = -(((-(n : ℤ) : ℤ) : ℚ) • b) ↔
          sqD (-(n : ℤ)) q₁ * b = -(b * sqD (-(n : ℤ)) q₂) := by
        have hsq2 : sqD (-(n : ℤ)) q₂ * sqD (-(n : ℤ)) q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := sqD_sq hq₂.1
        constructor
        · intro heq
          have h' := congrArg (· * sqD (-(n : ℤ)) q₂) heq
          rw [mul_assoc, hsq2, neg_mul, Algebra.smul_mul_assoc] at h'
          have hc : ∀ v : B2, v * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * v := fun v ↦ by
            ext <;> simp <;> ring
          rw [hc, ← smul_eq_mul_rat_B2, ← smul_neg] at h'
          have h'' := congrArg ((((-(n : ℤ) : ℤ) : ℚ))⁻¹ • ·) h'
          simp only [smul_smul, inv_mul_cancel₀ hn0, one_smul] at h''
          exact h''
        · intro heq
          rw [heq, neg_mul, mul_assoc, hsq2]
          rw [show b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b by ext <;> simp <;> ring,
            ← smul_eq_mul_rat_B2]
      rw [h2]
      have hW_conj2 : -sqD (-(n : ℤ)) q₂ * WinvAL = WinvAL * sqD (-(n : ℤ)) (tauEmb q₂) := by
        have hre := sqD_re hD_neg hq₂.1
        simp [sqD] at hre
        ext <;> simp [sqD, tauEmb, conjW0_eq, WinvAL] <;> linarith
      constructor
      · intro heq
        calc sqD (-(n : ℤ)) q₁ * (b * WinvAL) = (sqD (-(n : ℤ)) q₁ * b) * WinvAL := by rw [mul_assoc]
          _ = -(b * sqD (-(n : ℤ)) q₂) * WinvAL := by rw [heq]
          _ = b * (-sqD (-(n : ℤ)) q₂ * WinvAL) := by simp only [neg_mul, mul_neg, mul_assoc]
          _ = (b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) := by rw [hW_conj2, mul_assoc]
      · intro heq
        have h' := congrArg (· * WAL) heq
        calc sqD (-(n : ℤ)) q₁ * b = sqD (-(n : ℤ)) q₁ * (b * WinvAL) * WAL := by
              simp only [mul_assoc, hWinv_mul, mul_one]
          _ = (b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) * WAL := h'
          _ = b * (WinvAL * sqD (-(n : ℤ)) (tauEmb q₂)) * WAL := by simp only [mul_assoc]
          _ = b * (-sqD (-(n : ℤ)) q₂ * WinvAL) * WAL := by rw [← hW_conj2]
          _ = -(b * sqD (-(n : ℤ)) q₂) := by
              simp only [neg_mul, mul_neg, mul_assoc, hWinv_mul, mul_one]
    have hu_mem_bimod : ∀ {b : B2}, b ∈ bimod i j → bPlus (-(n : ℤ)) q₁ q₂ b = 0 → b * WinvAL ∈ bimod i j := by
      intro b hb hbp0
      have hbm_eq : bMinus (-(n : ℤ)) q₁ q₂ b = b := by
        have hsum := bPlus_add_bMinus (-(n : ℤ)) q₁ q₂ b
        rw [hbp0, zero_add] at hsum; exact hsum
      have hn_mem : (n : ℤ) • (b * WinvAL) ∈ bimod i j := by
        have hD := D_bMinus_mul_Winv_mem_bimod hn8 hq₁ hq₂ hb
        rw [hbm_eq] at hD
        have hneg : (n : ℤ) • (b * WinvAL) = (-1 : ℤ) • (((-(n : ℤ) : ℤ) : ℚ) • (b * WinvAL)) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]; push_cast; ring_nf
        rw [hneg]
        exact bimod_zsmul_mem (-1) hD
      have h32_mem : (32 : ℤ) • (b * WinvAL) ∈ bimod i j := by
        have h32eq : (32 : ℤ) • (b * WinvAL) = b * star WAL := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
          congr 1; ext <;> simp [WinvAL, WAL] <;> norm_num
        rw [h32eq]
        exact bimod_mul_ord_mem hb (star_mem_ord hW_mem)
      have hcop : Nat.Coprime n 32 := by
        exact Nat.Coprime.pow_right 5 (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)))
      have hbez := Nat.gcd_eq_gcd_ab n 32
      rw [hcop.gcd_eq_one] at hbez
      have hlin : b * WinvAL = (Nat.gcdA n 32 : ℤ) • ((n : ℤ) • (b * WinvAL)) +
          (Nat.gcdB n 32 : ℤ) • ((32 : ℤ) • (b * WinvAL)) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have h1 : Nat.gcdA n 32 * (n : ℤ) + Nat.gcdB n 32 * 32 = 1 := by
          have hbez' : (1 : ℤ) = (n : ℤ) * Nat.gcdA n 32 + 32 * Nat.gcdB n 32 := by exact_mod_cast hbez
          linarith
        rw [h1, one_zsmul]
      rw [hlin]
      exact bimod_add_mem (bimod_zsmul_mem _ hn_mem) (bimod_zsmul_mem _ h32_mem)
    split_ifs with h32
    · refine Set.ncard_congr (fun b _ ↦ b * WinvAL) ?_ ?_ ?_
      · rintro b ⟨hb, hnb, hbp0⟩
        refine ⟨hu_mem_bimod hb hbp0, ?_, ?_⟩
        · rw [nrd_mul_B2', hnb, hWinv_nrd]
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 32)]
          push_cast; ring
        · have hcomm := (hbp_iff b).mp hbp0
          simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at hcomm
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * (b * WinvAL) = (b * WinvAL) * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            ext <;> simp <;> ring
          rw [hc] at hcomm
          have h2 : (2 : ℚ) • (q₁ * (b * WinvAL)) = (2 : ℚ) • ((b * WinvAL) * tauEmb q₂) := by
            have h' := congrArg (· + (b * WinvAL) * (((-(n : ℤ) : ℤ) : ℚ) : B2)) hcomm
            simpa [sub_add_cancel] using h'
          have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
          simpa [smul_smul] using h3
      · intro b₁ b₂ _ _ heq
        have h1 := congrArg (· * WAL) heq
        simpa [mul_assoc, hWinv_mul] using h1
      · rintro u ⟨hu, hnu, hqu⟩
        refine ⟨u * WAL, ⟨bimod_mul_ord_mem hu hW_mem, ?_, ?_⟩, by rw [mul_assoc, hW_mul_inv, mul_one]⟩
        · rw [nrd_mul_B2', hnu, hW_nrd]
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 32)]
          push_cast; ring
        · rw [hbp_iff, mul_assoc, hW_mul_inv, mul_one]
          simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hqu]
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u = u * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hc]
    · rw [Set.ncard_eq_zero ((bimod_shell_finite i j m).subset
          (fun b (hb : b ∈ {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) q₁ q₂ b = 0}) ↦ ⟨hb.1, hb.2.1⟩))]
      ext b; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hb, hnb, hbp0⟩
      have hu := hu_mem_bimod hb hbp0
      obtain ⟨k, hk⟩ := hurwitz_nrd_nat (bimod_le_hurwitz i j hu)
      have h1 : (k : ℚ) = (m : ℚ) / 32 := by
        rw [← hk, nrd_mul_B2', hnb, hWinv_nrd]; ring
      have h2 : m = 32 * k := by exact_mod_cast (by linarith : (m : ℚ) = 32 * (k : ℚ))
      exact h32 ⟨k, h2⟩
  split_ifs with h32
  · have hm32_pos : 0 < m / 32 := by obtain ⟨k, rfl⟩ := h32; omega
    have hX_nonempty : Nonempty (X n) := by
      have hcard : Nat.card (X n) = NumberField.classNumber K := natCard_X_eq_classNumber hn_sq hn8
      exact Nat.card_pos_iff.mp (hcard ▸ Fintype.card_pos) |>.1
    obtain ⟨x₀⟩ := hX_nonempty
    let eX := clK_equiv_X hn_sq hn8 x₀
    let C_W : ClassGroup (𝓞 K) := eX.symm (tauX n x₀)
    have htau_eX : ∀ B : ClassGroup (𝓞 K), tauX n (eX B) = eX (B⁻¹ * C_W) := by
      intro B
      change tauX n (clKAct hn_sq hn8 B x₀) = clKAct hn_sq hn8 (B⁻¹ * C_W) x₀
      rw [tauX_clKAct, clKAct_mul]
      congr 1
      exact (eX.apply_symm_apply (tauX n x₀)).symm
    have hterm : ∀ A B : ClassGroup (𝓞 K),
        ({b ∈ bimod (eX A).out.1 (eX B).out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) (eX A).out.2.1 (eX B).out.2.1 b = 0}.ncard : ℂ) =
        (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B⁻¹ * C_W * A⁻¹) (m / 32) : ℂ) := by
      intro A B
      rw [hbij_W (eX A).out.2.2 (eX B).out.2.2, ite_eq_left h32]
      have hact : clKAct hn_sq hn8 (B⁻¹ * C_W * A⁻¹)
          (Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩) =
          Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, tauEmb (eX B).out.2.1, tauEmb_mem_EmbPos (eX B).out.2.2⟩ := by
        have hA_out : Quotient.mk (EmbPosEquiv n) ⟨(eX A).out.1, (eX A).out.2.1, (eX A).out.2.2⟩ = eX A :=
          Quotient.out_eq (eX A)
        have hmk : Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, tauEmb (eX B).out.2.1, tauEmb_mem_EmbPos (eX B).out.2.2⟩ =
            tauX n (eX B) := by
          have hB_out : Quotient.mk (EmbPosEquiv n) ⟨(eX B).out.1, (eX B).out.2.1, (eX B).out.2.2⟩ = eX B :=
            Quotient.out_eq (eX B)
          conv_rhs => rw [← hB_out]
          rfl
        rw [hA_out, hmk, htau_eX B]
        change clKAct hn_sq hn8 (B⁻¹ * C_W * A⁻¹) (clKAct hn_sq hn8 A x₀) = clKAct hn_sq hn8 (B⁻¹ * C_W) x₀
        rw [← clKAct_mul, inv_mul_cancel_right]
      exact_mod_cast card_intertwining_eq hn_sq hn8 (eX A).out.2.2
        (tauEmb_mem_EmbPos (eX B).out.2.2) (B⁻¹ * C_W * A⁻¹) hact hm32_pos
    have hreindex : ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) =
        ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
          (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B⁻¹ * C_W * A⁻¹) (m / 32) : ℂ) := by
      rw [← Equiv.sum_comp eX]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Equiv.sum_comp eX]
      exact Finset.sum_congr rfl fun B _ ↦ hterm A B
    rw [hreindex]
    have hinner : ∀ A : ClassGroup (𝓞 K),
        ∑ B : ClassGroup (𝓞 K), (Nat.card (𝓞 K)ˣ : ℂ) * (idealClassCountNeg (B⁻¹ * C_W * A⁻¹) (m / 32) : ℂ) =
          (Nat.card (𝓞 K)ˣ : ℂ) * RankinSelbergOne.rK hD_fund (m / 32) := by
      intro A
      rw [← Finset.mul_sum]
      congr 1
      rw [← sum_idealClassCountNeg_eq_rK hn_sq hn8 hD_fund (m / 32)]
      let eB : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
        (Equiv.inv (ClassGroup (𝓞 K))).trans (Equiv.mulRight (C_W * A⁻¹))
      have heB : ∀ B, eB B = B⁻¹ * C_W * A⁻¹ := fun B ↦ by simp [eB, mul_assoc]
      simp_rw [← heB]
      exact Equiv.sum_comp eB (fun C ↦ (idealClassCountNeg C (m / 32) : ℂ))
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcnf := classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
    let : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
    have heq_d : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    have hcnf' : (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) =
        -((chiD hD_fund).generalizedBernoulli 1) / 2 := by
      rw [classNumber_quadratic_congr heq_d, card_units_quadratic_congr heq_d]
      exact hcnf
    have hcard_cls : (Fintype.card (ClassGroup (𝓞 K)) : ℂ) = (NumberField.classNumber K : ℂ) := by
      rw [NumberField.classNumber]
    rw [hcard_cls]
    have hwK_ne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by
      rw [card_units_OK hn_sq hn8]; split_ifs <;> norm_num
    dsimp only [thetaKConstTerm]
    rw [← hcnf']
    dsimp only [K] at hwK_ne ⊢
    field_simp [hwK_ne]
  · have hzero : ∀ x₁ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) = 0 := by
      intro x₁ x₂
      rw [hbij_W x₁.out.2.2 x₂.out.2.2, ite_eq_right h32, Nat.cast_zero]
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]

/-! ### Section 5c-2: Genus characters of ideals and of `C_W` -/

private lemma primeDiscrsOf_odd_props {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund) :
    let p := primeOfPrimeDiscr P
    p.Prime ∧ Odd p ∧ P.natAbs = p ∧ p ∣ n := by
  have hP_pd : Multiquadratic.IsPrimeDiscriminant P := isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hP_dvd_D : P ∣ -(n : ℤ) := by
    rw [← primeDiscrsOf_prod hD_fund]
    exact Finset.dvd_prod_of_mem id hP
  have hP_natAbs_dvd : P.natAbs ∣ n := by
    have := Int.natAbs_dvd_natAbs.mpr hP_dvd_D
    simpa [Int.natAbs_neg] using this
  have hp_prime : (primeOfPrimeDiscr P).Prime := primeOfPrimeDiscr_prime hP_pd
  obtain ⟨k, hk1, hk_eq⟩ := exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hp_dvd_n : primeOfPrimeDiscr P ∣ n := by
    have hd : primeOfPrimeDiscr P ∣ P.natAbs := by
      rw [hk_eq]; exact dvd_pow_self _ (by omega)
    exact dvd_trans hd hP_natAbs_dvd
  have hp_odd : Odd (primeOfPrimeDiscr P) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h2 : 2 ∣ primeOfPrimeDiscr P := even_iff_two_dvd.mp hev
    have h2n : 2 ∣ n := dvd_trans h2 hp_dvd_n
    omega
  have hk1_eq : k = 1 := by
    by_contra hne
    have h2k : 2 ≤ k := by omega
    have hp2 : primeOfPrimeDiscr P ^ 2 ∣ P.natAbs := by
      rw [hk_eq]; exact pow_dvd_pow _ h2k
    have hp2_n : primeOfPrimeDiscr P ^ 2 ∣ n := dvd_trans hp2 hP_natAbs_dvd
    have hu : IsUnit (primeOfPrimeDiscr P) := hn_sq (primeOfPrimeDiscr P) (by simpa [sq] using hp2_n)
    exact hp_prime.ne_one (Nat.isUnit_iff.mp hu)
  have hnatAbs : P.natAbs = primeOfPrimeDiscr P := by rw [hk_eq, hk1_eq, pow_one]
  exact ⟨hp_prime, hp_odd, hnatAbs, hp_dvd_n⟩

private lemma chiD_sq_eq_one_of_coprime {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) {a : ℤ} (hcop : Nat.Coprime a.natAbs D.natAbs) :
    (chiD hD a) ^ 2 = 1 := by
  have h1 : chiD hD a = (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD a : ℂ) := by
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [h1]
  have hu : IsUnit (a : ZMod D.natAbs) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod D.natAbs), ZMod.isUnit_iff_coprime]
    have hcop_z : IsCoprime a (D.natAbs : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hval : Nat.Coprime (a : ZMod D.natAbs).val D.natAbs := by
      have hmod : ((a : ZMod D.natAbs).val : ℤ) ≡ a [ZMOD (D.natAbs : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      have hcop' : IsCoprime ((a : ZMod D.natAbs).val : ℤ) (D.natAbs : ℤ) := by
        obtain ⟨k, hk⟩ := hmod.symm.dvd
        obtain ⟨u, v, huv⟩ := hcop_z
        refine ⟨u, v - u * k, ?_⟩
        linear_combination huv + u * hk
      simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_abs] using hcop'
    exact hval
  obtain ⟨u, hu_eq⟩ := hu
  have hunit : IsUnit (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD (u : ZMod D.natAbs)) :=
    u.isUnit.map (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).toMonoidHom
  rcases Int.isUnit_iff.mp hunit with hval | hval
  · rw [← hu_eq, hval]; norm_num
  · rw [← hu_eq, hval]; norm_num

set_option maxHeartbeats 800000 in
private lemma genusChar_mk0_eq_chiD {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))))
    (hcop : Nat.Coprime (Ideal.absNorm I.1) (primeOfPrimeDiscr P)) :
    let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
    (genusCharClassGroup (by omega : -(n : ℤ) < 0) hD_fund
      (Finset.singleton_subset_iff.mpr hP) (ClassGroup.mk0 I) : ℂ) =
      chiD hP_fund (Ideal.absNorm I.1) := by
  intro hP_fund
  let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hD_neg : -(n : ℤ) < 0 := by omega
  obtain ⟨hp_prime, hp_odd, hP_natAbs, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
  let K := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  let : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := ⟨by
    have h : (-(n : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    rw [h]; exact ‹Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))›.elim⟩
  let χP : ClassGroup (𝓞 K) →* ℤˣ :=
    genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
  suffices h : ∀ (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥),
      Nat.Coprime (Ideal.absNorm J) (primeOfPrimeDiscr P) →
      (χP (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) : ℂ) =
        chiD hP_fund (Ideal.absNorm J) by
    exact h I.1 (nonZeroDivisors.ne_zero I.2) hcop
  intro J hJ hJ_cop
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ hJ_cop
  · intro u hu _ _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have hmk : ClassGroup.mk0 (⟨⊤, mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp⟩
    rw [hmk, map_one, Ideal.absNorm_top]; simp
  · intro a 𝔮 ha h𝔮 ih _ hqa_cop
    have h𝔮_ne : 𝔮 ≠ ⊥ := h𝔮.ne_zero
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
    rw [map_mul] at hqa_cop ⊢
    have h𝔮_cop : Nat.Coprime (Ideal.absNorm 𝔮) (primeOfPrimeDiscr P) := (Nat.coprime_mul_iff_left.mp hqa_cop).1
    have ha_cop : Nat.Coprime (Ideal.absNorm a) (primeOfPrimeDiscr P) := (Nat.coprime_mul_iff_left.mp hqa_cop).2
    have hmk_mul : ClassGroup.mk0 (⟨𝔮 * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔮_ne ha)⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) =
        ClassGroup.mk0 ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ *
        ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ := by
      rw [← map_mul]; rfl
    rw [hmk_mul, map_mul, Units.val_mul, Int.cast_mul, Nat.cast_mul, map_mul, ih ha ha_cop]
    congr 1
    -- Base case: prime ideal `𝔮` with `Nat.Coprime (Ideal.absNorm 𝔮) p`!
    have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
    have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
      by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by
        have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne); omega))
    have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    have hq_prime : q.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
      obtain ⟨m, hm⟩ := hdvd
      have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔮 := by
        have : (q : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
        rw [← this]; exact hq_spec.2
      rcases h𝔮_prime.mem_or_mem hmul with h | h
      · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
      · have hm1 : 1 < m := by nlinarith
        have hm_lt : m < q := by nlinarith
        exact Nat.find_min hex hm_lt ⟨hm1, h⟩
    have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hpeq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by norm_cast
      rw [hpeq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
      rw [hfin]; simp
    obtain ⟨𝔮', h𝔮'⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
    have hprod_norm : Ideal.absNorm 𝔮 * Ideal.absNorm 𝔮' = q ^ 2 := by
      have := congrArg Ideal.absNorm h𝔮'; rw [map_mul, hnorm_q] at this; exact this.symm
    rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮', hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · -- `Ideal.absNorm 𝔮 = q` (split or ramified at `q ≠ p`)!
      rw [pow_one] at hk_eq
      have h𝔮'_norm : Ideal.absNorm 𝔮' = q := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      have h𝔮'_ne : 𝔮' ≠ ⊥ := by intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮'_norm; exact hq_prime.ne_zero h𝔮'_norm.symm
      have hqp_ne : q ≠ primeOfPrimeDiscr P := by
        intro heq; rw [hk_eq, heq, Nat.coprime_self] at h𝔮_cop
        exact hp_prime.ne_one h𝔮_cop
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes hq_prime hp_prime).mpr hqp_ne
      -- Every ideal `L` of norm `q` equals `𝔮` or `𝔮'`!
      have hfiber_q : ∀ L : nonZeroDivisors (Ideal (𝓞 K)), Ideal.absNorm L.1 = q →
          L.1 = 𝔮 ∨ L.1 = 𝔮' := by
        intro L hLq
        have hL_ne : L.1 ≠ ⊥ := by
          intro hb; rw [hb, Ideal.absNorm_bot] at hLq; exact hq_prime.ne_zero hLq.symm
        have hq_mem : (q : 𝓞 K) ∈ L.1 := by rw [← hLq]; exact Ideal.absNorm_mem L.1
        have hdvd : L.1 ∣ 𝔮 * 𝔮' := by
          rw [← h𝔮']; exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
        have hL_ne_top : L.1 ≠ ⊤ := by intro ht; rw [ht, Ideal.absNorm_top] at hLq; exact hq_prime.ne_one hLq.symm
        have hL_prime : L.1.IsPrime := by
          refine Ideal.IsMaximal.isPrime ⟨⟨hL_ne_top, fun M hLM ↦ ?_⟩⟩
          obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hLM.le
          have hm := congrArg Ideal.absNorm hN; rw [map_mul, hLq] at hm
          rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
          · exact Ideal.absNorm_eq_one_iff.mp h1
          · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
            rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hLM.ne hN
        rw [Ideal.dvd_iff_le] at hdvd
        rcases hL_prime.mul_le.mp hdvd with hle | hle
        · left; exact ((h𝔮_prime.isMaximal h𝔮_ne).eq_of_le hL_prime.ne_top hle).symm
        · have h𝔮'_ne_top : 𝔮' ≠ ⊤ := by intro ht; rw [ht, Ideal.absNorm_top] at h𝔮'_norm; exact hq_prime.ne_one h𝔮'_norm.symm
          have h𝔮'_prime : 𝔮'.IsPrime := by
            refine Ideal.IsMaximal.isPrime ⟨⟨h𝔮'_ne_top, fun M hM ↦ ?_⟩⟩
            obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hM.le
            have hm := congrArg Ideal.absNorm hN; rw [map_mul, h𝔮'_norm] at hm
            rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
            · exact Ideal.absNorm_eq_one_iff.mp h1
            · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
              rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hM.ne hN
          right; exact ((h𝔮'_prime.isMaximal h𝔮'_ne).eq_of_le hL_prime.ne_top hle).symm
      -- Moreover `ClassGroup.mk0 𝔮' = (ClassGroup.mk0 𝔮)⁻¹`, so `χP [𝔮'] = χP [𝔮]`!
      let 𝔮₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩
      let 𝔮'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮', mem_nonZeroDivisors_of_ne_zero h𝔮'_ne⟩
      have hχ_eq : χP (ClassGroup.mk0 𝔮'₀) = χP (ClassGroup.mk0 𝔮₀) := by
        have h1 : ClassGroup.mk0 𝔮₀ * ClassGroup.mk0 𝔮'₀ = 1 := by
          rw [← map_mul, ClassGroup.mk0_eq_one_iff]
          exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
        have h2 : ClassGroup.mk0 𝔮'₀ = (ClassGroup.mk0 𝔮₀)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [h2, map_inv]
        rcases Int.units_eq_one_or (χP (ClassGroup.mk0 𝔮₀)) with hv | hv <;> simp [hv]
      -- Now evaluate `sum_genusChar_idealClassCount_eq_rGenus` for `S = {P}` at `q`!
      have hgen := sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) q
      dsimp only at hgen
      have hlhs : ∑ A : ClassGroup (𝓞 K),
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) *
            (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
        have hfib : ∀ A : ClassGroup (𝓞 K),
            (χP A : ℂ) * (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
              ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
                (χP (ClassGroup.mk0 L) : ℂ) := by
          intro A
          rw [idealClassCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          rw [Finset.mem_filter] at hL; simp [hL.2]
        change ∑ A : ClassGroup (𝓞 K), (χP A : ℂ) * (idealClassCount (D := -(n : ℤ)) A q : ℂ) = _
        simp_rw [hfib]
        have hfw : ∑ A : ClassGroup (𝓞 K),
            ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
              (χP (ClassGroup.mk0 L) : ℂ) =
            ∑ L ∈ Ideal.absNormFiber (𝓞 K) q, (χP (ClassGroup.mk0 L) : ℂ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hfw]
        have hconst : ∀ L ∈ Ideal.absNormFiber (𝓞 K) q,
            (χP (ClassGroup.mk0 L) : ℂ) = (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
          intro L hL
          rcases hfiber_q L (Ideal.mem_absNormFiber.mp hL) with h1 | h1
          · have : L = 𝔮₀ := Subtype.ext h1; rw [this]
          · have : L = 𝔮'₀ := Subtype.ext h1; rw [this, hχ_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      -- Compute `rGenus P (D/P) q = chiD P q + chiD (D/P) q`!
      set D₁ := ∏ Q ∈ ({P} : Finset ℤ), Q
      set D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ {P}, Q
      have h₁_fund := isFundamentalDiscr_prod_subset hD_fund (Finset.singleton_subset_iff.mpr hP)
      have h₂_fund := isFundamentalDiscr_prod_subset hD_fund
        (Finset.sdiff_subset (s := primeDiscrsOf hD_fund) (t := {P}))
      let : NeZero D₁.natAbs := neZero_natAbs_of_isFundamentalDiscr h₁_fund
      let : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr h₂_fund
      have hP_prod : D₁ = P := Finset.prod_singleton _ _
      have hrG_q : rGenus D₁ D₂ h₁_fund h₂_fund q = chiD hP_fund q + chiD h₂_fund q := by
        rw [rGenus, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp only [Nat.div_one, Nat.div_self hq_prime.pos, Nat.cast_one, map_one, one_mul, mul_one]
        have hcongr : chiD h₁_fund q = chiD hP_fund q := by
          have : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
              (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂) (_ : E₁ = E₂),
              chiD h₁ q = chiD h₂ q := by
            rintro E₁ E₂ _ _ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hP_prod
        rw [hcongr, add_comm]
      have hgen' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          chiD hP_fund q + chiD h₂_fund q := by
        rw [← hlhs, ← hrG_q]; exact hgen
      -- Also compute `rK hD_fund q = 1 + chiD hD_fund q = (absNormFiber q).card`!
      have hcard_rK : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + chiD hD_fund q := by
        have h1 := sum_idealClassCountNeg_eq_rK hn_sq hn8 hD_fund q
        simp_rw [idealClassCountNeg_eq] at h1
        change ∑ x, (idealClassCount (D := -(n : ℤ)) (classGroupNegEquivD.toEquiv x) q : ℂ) = _ at h1
        rw [Equiv.sum_comp classGroupNegEquivD.toEquiv
          (fun A ↦ (idealClassCount (D := -(n : ℤ)) A q : ℂ))] at h1
        have hsum_card : ∑ A : ClassGroup (𝓞 K), (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
            ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) := by
          have hfib : ∀ A : ClassGroup (𝓞 K), (idealClassCount (D := -(n : ℤ)) A q : ℂ) =
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) := by
            intro A
            change (((Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A)).card : ℂ) = _
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            simp only [Nat.cast_one]
          simp_rw [hfib]
          have hfw : ∑ A : ClassGroup (𝓞 K),
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) =
              ∑ _ ∈ Ideal.absNormFiber (𝓞 K) q, (1 : ℂ) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
          rw [hfw, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_card] at h1
        rw [h1, RankinSelbergOne.rK, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp
      have hcop_P_D₂ : IsCoprime P D₂ := by
        have := isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP)
        rwa [Finset.prod_singleton] at this
      have hPD₂ : P * D₂ = -(n : ℤ) := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D₂ = ∏ Q ∈ primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, primeDiscrsOf_prod hD_fund] at h1
      have hchi_mul : chiD hD_fund (q : ℤ) = chiD hP_fund (q : ℤ) * chiD h₂_fund (q : ℤ) := by
        have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund h₂_fund hcop_P_D₂ (q : ℤ)
        have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund (q : ℤ) =
            TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * D₂) (hP_fund.mul h₂_fund hcop_P_D₂) (q : ℤ) := by
          have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
              (_ : E₁ = E₂),
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (q : ℤ) =
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (q : ℤ) := by
            rintro E₁ E₂ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hPD₂.symm
        simp only [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        rw [← Int.cast_mul]
        congr 1
        exact hcongr.trans hmul
      have hchiP_sq : (chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      have hcard_pos : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) ≠ 0 := by
        have hmem : 𝔮₀ ∈ Ideal.absNormFiber (𝓞 K) q := Ideal.mem_absNormFiber.mpr hk_eq
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨𝔮₀, hmem⟩).ne'
      have hmagic : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * chiD hP_fund (q : ℤ) =
          chiD hP_fund (q : ℤ) + chiD h₂_fund (q : ℤ) := by
        have hcr : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + chiD hD_fund (q : ℤ) := by
          simpa using hcard_rK
        rw [hcr, hchi_mul]
        linear_combination (chiD h₂_fund (q : ℤ)) * hchiP_sq
      have hmul_eq : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * chiD hP_fund (q : ℤ) := by
        have hgen'' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
            chiD hP_fund (q : ℤ) + chiD h₂_fund (q : ℤ) := by simpa using hgen'
        exact hgen''.trans hmagic.symm
      rw [hk_eq]
      have hres := mul_left_cancel₀ hcard_pos hmul_eq
      simpa using hres
    · -- `Ideal.absNorm 𝔮 = q^2`: `𝔮 = Ideal.span {q}` is principal!
      have h𝔮'1 : Ideal.absNorm 𝔮' = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮'1, Ideal.mul_top] at h𝔮'
      have hmk1 : ClassGroup.mk0 (⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
      rw [hmk1, map_one, Units.val_one, Int.cast_one, hk_eq, Nat.cast_pow, map_pow]
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hk_eq] at h𝔮_cop
        have h1 := Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) h𝔮_cop
        rwa [hP_natAbs]
      have hsq : (chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      simpa using hsq.symm

private lemma ramifiedPrimeOfDvd {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    ∃ (𝔭 J₀ : nonZeroDivisors (Ideal (𝓞 K))),
      𝔭.1.IsPrime ∧ Ideal.absNorm 𝔭.1 = p ∧ 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 K)} ∧
      Ideal.absNorm J₀.1 = n / p ∧ Odd (Ideal.absNorm J₀.1) ∧ Nat.Coprime (Ideal.absNorm J₀.1) p ∧
      ClassGroup.mk0 J₀ = ClassGroup.mk0 𝔭 := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
    rw [isIntegral_quadratic_iff hn_sq hn8]
    refine ⟨-1, 2, ?_⟩
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w]
    ext <;> simp [two_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg
      ] <;> norm_num
  let ωK : 𝓞 K := ⟨QuadraticAlgebra.omega, hω_int⟩
  have hω_sq : ωK * ωK = -((n : ℕ) : 𝓞 K) := by
    apply Subtype.ext
    change (QuadraticAlgebra.omega : K) * (QuadraticAlgebra.omega : K) = -((n : ℕ) : K)
    dsimp only [K]
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  have hω_norm : Ideal.absNorm (Ideal.span {ωK}) = n := by
    rw [Ideal.absNorm_span_singleton]
    have h1 := Algebra.coe_norm_int ωK
    have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (ωK : K)
    have h3 := QuadraticAlgebra.norm_def (ωK : K)
    have h4 : (Algebra.norm ℤ ωK : ℚ) = (n : ℚ) := by
      have h1' : (Algebra.norm ℤ ωK : ℚ) = Algebra.norm ℚ (ωK : K) := h1
      rw [h1', h2, h3]
      change (QuadraticAlgebra.omega : K).re * (QuadraticAlgebra.omega : K).re +
        0 * (QuadraticAlgebra.omega : K).re * (QuadraticAlgebra.omega : K).im -
        (-(n : ℤ) : ℚ) * (QuadraticAlgebra.omega : K).im * (QuadraticAlgebra.omega : K).im = (n : ℚ)
      simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    have h5 : Algebra.norm ℤ ωK = (n : ℤ) := by exact_mod_cast h4
    rw [h5, Int.natAbs_natCast]
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hpeq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by norm_cast
    rw [hpeq, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
      have := NumberField.RingOfIntegers.rank K
      rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
    rw [hfin]; simp
  have hp_span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hnorm_p; exact pow_ne_zero 2 hp.ne_zero hnorm_p.symm
  have hp_span_ne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro h; rw [h, Ideal.absNorm_top] at hnorm_p; nlinarith [hp.two_le]
  obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) hp_span_ne_top
  have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
  have h𝔭_ne : 𝔭 ≠ ⊥ := by
    intro h
    have hle' : Ideal.span {(p : 𝓞 K)} ≤ ⊥ := h ▸ h𝔭_le
    exact hp_span_ne_bot (le_bot_iff.mp hle')
  obtain ⟨𝔮, h𝔮⟩ := Ideal.dvd_iff_le.mpr h𝔭_le
  have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    have := congrArg Ideal.absNorm h𝔮; rw [map_mul, hnorm_p] at this; exact this.symm
  have hω_mem_𝔭 : ωK ∈ 𝔭 := by
    have hsq_mem : ωK * ωK ∈ 𝔭 := by
      rw [hω_sq]
      obtain ⟨k, hk⟩ := hpn
      have hnk : ((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
      have : -((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (-(k : 𝓞 K)) := by rw [hnk]; ring
      rw [this]
      exact 𝔭.mul_mem_right _ (h𝔭_le (Ideal.subset_span rfl))
    rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
  have hω_not_span_p : ωK ∉ Ideal.span {(p : 𝓞 K)} := by
    intro hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have h1 := congrArg (fun z : 𝓞 K ↦ (z : K)) hr
    obtain ⟨a, b, hab⟩ := (isIntegral_quadratic_iff hn_sq hn8 (r : K)).mp
      (NumberField.RingOfIntegers.isIntegral r).algebraMap
    have him := congrArg QuadraticAlgebra.im h1
    change (QuadraticAlgebra.omega : K).im = ((p : K) * (r : K)).im at him
    rw [hab] at him
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w, mul_add] at him
    dsimp only [K] at him
    simp [QuadraticAlgebra.im_omega, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast] at him
    have hpb : (p : ℤ) * b = 2 := by
      exact_mod_cast (by push_cast; linarith : (((p : ℤ) * b : ℤ) : ℚ) = ((2 : ℤ) : ℚ))
    have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp ⟨b, hpb.symm⟩
    have h2n : 2 ∣ n := dvd_trans (by
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · exact absurd h1 hp.ne_one
      · rw [h2]) hpn
    omega
  have h𝔭_norm : Ideal.absNorm 𝔭 = p := by
    rcases (Nat.dvd_prime_pow hp).mp ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk_eq
      exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp hk_eq)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simpa using hk_eq
    · exfalso
      have h𝔮1 : Ideal.absNorm 𝔮 = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hp.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮1, Ideal.mul_top] at h𝔮
      exact hω_not_span_p (h𝔮 ▸ hω_mem_𝔭)
  have hstar_𝔭 : starIdeal hn_sq hn8 𝔭 = 𝔭 := by
    have hle : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≤ 𝔭 :=
      sup_le h𝔭_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω_mem_𝔭))
    have hne_top : starIdeal hn_sq hn8 𝔭 ≠ ⊤ := by
      intro ht; have := absNorm_starIdeal hn_sq hn8 𝔭
      rw [ht, Ideal.absNorm_top, h𝔭_norm] at this; exact hp.ne_one this.symm
    have hstar_le : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≤ starIdeal hn_sq hn8 𝔭 := by
      refine sup_le ?_ ?_
      · rw [← starIdeal_span_int hn_sq hn8 p]
        exact Ideal.map_mono (f := (starOK hn_sq hn8).toRingHom) h𝔭_le
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change ωK ∈ starIdeal hn_sq hn8 𝔭
        rw [mem_starIdeal_iff]
        have hst : starOK hn_sq hn8 ωK = -ωK := by
          apply Subtype.ext; change star (QuadraticAlgebra.omega : K) = -(QuadraticAlgebra.omega : K)
          ext <;> simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        rw [hst]; exact 𝔭.neg_mem hω_mem_𝔭
    have hnot_p : Ideal.span {(p : 𝓞 K)} < Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hω_not_span_p (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have heq_sum : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} = 𝔭 := by
      obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
      obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : Ideal.span {(p : 𝓞 K)} ≤ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK})
      have hm1 := congrArg Ideal.absNorm hL; rw [map_mul, h𝔭_norm] at hm1
      have hm2 := congrArg Ideal.absNorm hM; rw [map_mul, hnorm_p] at hm2
      have hsum_ne_top : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≠ ⊤ := fun ht ↦ h𝔭_max.ne_top (top_le_iff.mp (ht ▸ hle))
      have hsum_ne_bot : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK} ≠ ⊥ := by
        intro hb
        have hle' : Ideal.span {(p : 𝓞 K)} ≤ ⊥ := hb ▸ le_sup_left
        exact hp_span_ne_bot (le_bot_iff.mp hle')
      have hsum_gt1 : 1 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) := by
        by_contra h1
        have hpos : 0 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hsum_ne_bot)
        exact hsum_ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
      have hL1 : Ideal.absNorm L = 1 := by
        have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) ∣ p ^ 2 := ⟨Ideal.absNorm M, hm2⟩
        have h3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {ωK}) ≠ p ^ 2 := by
          intro heq
          have hM1 : Ideal.absNorm M = 1 := by rw [heq] at hm2; nlinarith [hp.two_le]
          rw [Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top] at hM
          exact hnot_p.ne hM
        rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨r, hr_le, hr_eq⟩
        have hr1 : r = 1 := by
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
          · rw [pow_zero] at hr_eq; omega
          · rfl
          · exact absurd hr_eq h3
        rw [hr1, pow_one] at hr_eq
        rw [hr_eq] at hm1; nlinarith [hp.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
      exact hL
    rw [heq_sum] at hstar_le
    exact (h𝔭_max.eq_of_le hne_top hstar_le).symm
  have h𝔭_sq : 𝔭 * 𝔭 = Ideal.span {(p : 𝓞 K)} := by
    have := mul_starIdeal_prime hn_sq hn8 h𝔭_ne h𝔭_prime
    rwa [hstar_𝔭, h𝔭_norm] at this
  obtain ⟨J₀, hJ₀⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω_mem_𝔭))
  have hJ₀_norm : Ideal.absNorm J₀ = n / p := by
    have hm := congrArg Ideal.absNorm hJ₀
    rw [map_mul, hω_norm, h𝔭_norm] at hm
    obtain ⟨k, hk⟩ := hpn
    have hdiv : n / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
    rw [hdiv]
    have hm' : p * k = p * Ideal.absNorm J₀ := hk.symm.trans hm
    exact mul_left_cancel₀ hp.ne_zero hm'.symm
  have hJ₀_ne : J₀ ≠ ⊥ := by
    intro hb; rw [hb, Ideal.absNorm_bot] at hJ₀_norm
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.mul_div_cancel_left k hp.pos] at hJ₀_norm
    have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    exact hk0 hJ₀_norm.symm
  have hJ₀_odd : Odd (Ideal.absNorm J₀) := by
    rw [hJ₀_norm]
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.mul_div_cancel_left k hp.pos]
    have : Odd n := ⟨n / 2, by omega⟩
    rw [hk] at this
    exact (Nat.odd_mul.mp this).2
  have hJ₀_cop : Nat.Coprime (Ideal.absNorm J₀) p := by
    rw [hJ₀_norm]
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.mul_div_cancel_left k hp.pos] at hdvd
    obtain ⟨r, rfl⟩ := hdvd
    have hp2 : p * p ∣ n := ⟨r, by rw [hk]; ring⟩
    exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2))
  let 𝔭₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭_ne⟩
  let J₀' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩
  have hcls_eq : ClassGroup.mk0 J₀' = ClassGroup.mk0 𝔭₀ := by
    have h1 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 J₀' = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨ωK, hJ₀.symm⟩
    have h2 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 𝔭₀ = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
    exact mul_left_cancel (h1.trans h2.symm)
  exact ⟨𝔭₀, J₀', h𝔭_prime, h𝔭_norm, h𝔭_sq, hJ₀_norm, hJ₀_odd, hJ₀_cop, hcls_eq⟩

private lemma odd_coprime_rep_of_classGroup {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))),
      ClassGroup.mk0 I = A ∧ Odd (Ideal.absNorm I.1) ∧ Nat.Coprime (Ideal.absNorm I.1) p := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  obtain ⟨𝔭, J₀, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, hJ₀_odd, hJ₀_cop, hcls_eq⟩ :=
    ramifiedPrimeOfDvd hn_sq hn8 hp hpn
  have : Fact p.Prime := ⟨hp⟩
  have h𝔭_ne_bot : 𝔭.1 ≠ ⊥ := by
    intro hb; rw [hb, Ideal.absNorm_bot] at h𝔭_norm; exact hp.ne_zero h𝔭_norm.symm
  have h𝔭_dvd_of_norm : ∀ (L : Ideal (𝓞 K)), L ≠ ⊥ → p ∣ Ideal.absNorm L → 𝔭.1 ∣ L := by
    intro L hL_ne hpL
    have hprod : (UniqueFactorizationMonoid.normalizedFactors L).prod = L := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hL_ne
      have hu1 : u = 1 := Subsingleton.elim u 1
      simpa [hu1] using hu
    have hnp : Ideal.absNorm L =
        ((UniqueFactorizationMonoid.normalizedFactors L).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    rw [hnp] at hpL
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpL
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have hcard : p ∣ Nat.card (𝓞 K ⧸ 𝔮) := by rw [← Ideal.absNorm_eq_natCard]; exact hpq
      have h𝔮_pos : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
      have : Finite (𝓞 K ⧸ 𝔮) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact h𝔮_pos)
      have := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
      rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ 𝔮) p hcard
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp only [addOrderOf_zero] at hx; exact hp.ne_one hx.symm
      have hpx : (p : 𝓞 K ⧸ 𝔮) * x = 0 := by
        rw [show (p : 𝓞 K ⧸ 𝔮) * x = p • x by rw [nsmul_eq_mul],
          ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
      have : IsDomain (𝓞 K ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
      rcases mul_eq_zero.mp hpx with hp0 | hx0'
      · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hp0)
      · exact absurd hx0' hx0
    have hle : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_le : 𝔭.1 ≤ 𝔮 := by rcases h𝔮_prime.mul_le.mp hle with h | h <;> exact h
    have h𝔭_eq : 𝔭.1 = 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne_bot).eq_of_le h𝔮_prime.ne_top h𝔭_le
    rw [h𝔭_eq]
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem
  suffices h : ∀ (m : ℕ) (I : nonZeroDivisors (Ideal (𝓞 K))),
      Ideal.absNorm I.1 = m → ClassGroup.mk0 I = A → Odd (Ideal.absNorm I.1) →
      ∃ L : nonZeroDivisors (Ideal (𝓞 K)),
        ClassGroup.mk0 L = A ∧ Odd (Ideal.absNorm L.1) ∧ Nat.Coprime (Ideal.absNorm L.1) p by
    obtain ⟨I₀, hI₀_cls, hI₀_odd⟩ := odd_norm_rep_of_classGroup hn_sq hn8 A
    exact h (Ideal.absNorm I₀.1) I₀ rfl hI₀_cls hI₀_odd
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm hIA hI_odd
    by_cases hpdvd : p ∣ Ideal.absNorm I.1
    · have hI_ne : I.1 ≠ ⊥ := by
        intro hb; rw [hb, Ideal.absNorm_bot] at hI_odd; exact absurd hI_odd (by decide)
      obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I.1 hI_ne hpdvd
      have hI'_ne : I' ≠ ⊥ := by intro hb; rw [hb, Ideal.mul_bot] at hI'; exact hI_ne hI'
      let I'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I', mem_nonZeroDivisors_of_ne_zero hI'_ne⟩
      have hI'_norm_mul : Ideal.absNorm I.1 = p * Ideal.absNorm I' := by
        rw [hI', map_mul, h𝔭_norm]
      have hI'_odd : Odd (Ideal.absNorm I') := by
        rw [hI'_norm_mul] at hI_odd; exact (Nat.odd_mul.mp hI_odd).2
      by_cases hp_dvd' : p ∣ Ideal.absNorm I'
      · obtain ⟨I'', hI''⟩ := h𝔭_dvd_of_norm I' hI'_ne hp_dvd'
        have hI''_ne : I'' ≠ ⊥ := by intro hb; rw [hb, Ideal.mul_bot] at hI''; exact hI'_ne hI''
        let I''₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I'', mem_nonZeroDivisors_of_ne_zero hI''_ne⟩
        have hI''_norm_mul : Ideal.absNorm I' = p * Ideal.absNorm I'' := by
          rw [hI'', map_mul, h𝔭_norm]
        have hI''_lt : Ideal.absNorm I'' < m := by
          have hpos : 0 < Ideal.absNorm I'' := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI''_ne)
          rw [hm] at hI'_norm_mul; nlinarith [hp.two_le]
        have hI''_cls : ClassGroup.mk0 I''₀ = A := by
          have h1 : I = 𝔭 * 𝔭 * I''₀ := by
            apply Subtype.ext; change I.1 = 𝔭.1 * 𝔭.1 * I''; rw [hI', hI'', mul_assoc]
          have h2 : ClassGroup.mk0 (𝔭 * 𝔭) = 1 := by
            rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
          rw [← hIA, h1, map_mul, h2, one_mul]
        have hI''_odd : Odd (Ideal.absNorm I'') := by
          rw [hI''_norm_mul] at hI'_odd; exact (Nat.odd_mul.mp hI'_odd).2
        exact ih (Ideal.absNorm I'') hI''_lt I''₀ rfl hI''_cls hI''_odd
      · refine ⟨J₀ * I'₀, ?_, ?_, ?_⟩
        · rw [map_mul, hcls_eq, ← map_mul]
          have : 𝔭 * I'₀ = I := Subtype.ext hI'.symm
          rw [this, hIA]
        · change Odd (Ideal.absNorm (J₀.1 * I'))
          rw [map_mul]; exact hJ₀_odd.mul hI'_odd
        · change Nat.Coprime (Ideal.absNorm (J₀.1 * I')) p
          rw [map_mul]
          exact hJ₀_cop.mul_left (hp.coprime_iff_not_dvd.mpr hp_dvd').symm
    · exact ⟨I, hIA, hI_odd, (hp.coprime_iff_not_dvd.mpr hpdvd).symm⟩

private lemma genusChar_CW_eq_chiD_neg32 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (x₀ : X n) {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund) :
    let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
    let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
    (genusCharClassGroup (by omega : -(n : ℤ) < 0) hD_fund
      (Finset.singleton_subset_iff.mpr hP) (classGroupNegEquivD C_W) : ℂ) =
      chiD hP_fund (-32 : ℤ) := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hP_pd := isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hP_fund := hP_pd.isFundamentalDiscr
  let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
  obtain ⟨hp_prime, hp_odd, hP_natAbs, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
  set p := primeOfPrimeDiscr P
  set C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
  obtain ⟨I_W, hIW_cls, hIW_odd, hIW_cop⟩ := odd_coprime_rep_of_classGroup hn_sq hn8 hp_prime hp_dvd_n C_W
  -- Represent `I_W` at `x₀.out = (i₀, q₀)`: get `y_W ∈ bimod i₀ i₀` with `nrd y_W = N(I_W)` and `q₀ * y_W = y_W * tauEmb q₀`!
  set i₀ := x₀.out.1
  set q₀ := x₀.out.2.1
  have hq₀ : q₀ ∈ EmbPos n i₀ := x₀.out.2.2
  have hx₀_out : Quotient.mk (EmbPosEquiv n) ⟨i₀, q₀, hq₀⟩ = x₀ := Quotient.out_eq x₀
  have hact_W : clKAct hn_sq hn8 C_W (Quotient.mk (EmbPosEquiv n) ⟨i₀, q₀, hq₀⟩) =
      Quotient.mk (EmbPosEquiv n) ⟨i₀, tauEmb q₀, tauEmb_mem_EmbPos hq₀⟩ := by
    rw [hx₀_out]
    have htau : tauX n x₀ = Quotient.mk (EmbPosEquiv n) ⟨i₀, tauEmb q₀, tauEmb_mem_EmbPos hq₀⟩ := by
      conv_lhs => rw [← hx₀_out]
      rfl
    rw [← htau]
    exact (clK_equiv_X hn_sq hn8 x₀).apply_symm_apply (tauX n x₀)
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq₀.1 I_W hIW_odd
  have hny₀_val : nrd y₀ = (Ideal.absNorm I_W.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq₀.1 I_W hIW_odd hJ₀_hur
  set q' := (nrd y₀)⁻¹ • (star y₀ * q₀ * y₀)
  have hq'_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₀.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq₀ (by rw [← hαq]; exact hord₀ αq)
  rw [clKAct_eq_of_rep hn_sq hn8 C_W hq₀ I_W hIW_cls hIW_odd ⟨m₀, hny₀⟩ hJ₀_ord hq'_mem] at hact_W
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact hact_W
  dsimp only at hj_eq hu₀_conj
  let y_W : B2 := y₀ * star u₀
  have hyW_hur : y_W ∈ hurwitz :=
    hurwitz.mul_mem (bimod_le_hurwitz i₀ j₀ hy₀_bimod) (ord_le_hurwitz j₀ (star_mem_ord hu₀_ord))
  have hnyW : nrd y_W = (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hny₀_val, hnu₀, mul_one]
  have hnyW_pos : 0 < nrd y_W := by
    rw [hnyW]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I_W.2)))
  have hq₀_yW : q₀ * y_W = y_W * tauEmb q₀ := by
    have hny₀_ne : nrd y₀ ≠ 0 := by rw [hny₀_val, ← hnyW]; exact hnyW_pos.ne'
    have h1 : star y_W * q₀ * y_W = nrd y_W • tauEmb q₀ := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q₀ * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_ne, one_smul]
      calc star y_W * q₀ * y_W = (u₀ * star y₀) * q₀ * (y₀ * star u₀) := by simp [y_W, star_mul, hsu]
        _ = u₀ * (star y₀ * q₀ * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd y_W • tauEmb q₀ := by rw [hu₀_conj, hnyW, hny₀_val]
    have hy_sy : y_W * star y_W = ((nrd y_W : ℚ) : B2) := mul_star_eq_nrd y_W
    have h2 := congrArg (y_W * ·) h1
    rw [← mul_assoc y_W, ← mul_assoc y_W, hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd y_W)⁻¹ • ·) h2
    simpa [smul_smul, hnyW_pos.ne', mul_assoc] using h3
  -- Set `z := y_W * star w0AL`: `nrd z = 2 * N(I_W)` and `v₀ * z = -z * v₀`!
  set v₀ := sqD (-(n : ℤ)) q₀
  set z : B2 := y_W * star w0AL
  have hz_hur : z ∈ hurwitz := hurwitz.mul_mem hyW_hur
    (star_mem_hurwitz ⟨![0, 1, -1, 0], by rw [ofCoord_hurB]; ext <;> simp [w0AL]⟩)
  have hnz : nrd z = 2 * (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hnyW, show nrd w0AL = 2 by simp [nrd, w0AL]; norm_num]; ring
  have hv₀_re : v₀.re = 0 := sqD_re hD_neg hq₀.1
  have hv₀_z : v₀ * z = -(z * v₀) := by
    have hv₀_yW : v₀ * y_W = y_W * sqD (-(n : ℤ)) (tauEmb q₀) := by
      simp only [v₀, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq₀_yW]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * y_W = y_W * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
      rw [hc]
    have hw_sq : sqD (-(n : ℤ)) (tauEmb q₀) * star w0AL = -(star w0AL * v₀) := by
      have hre := hv₀_re; simp [v₀, sqD] at hre
      ext <;> simp [v₀, sqD, tauEmb, conjW0_eq, w0AL] <;> linarith
    calc v₀ * z = (v₀ * y_W) * star w0AL := by rw [mul_assoc]
      _ = y_W * (sqD (-(n : ℤ)) (tauEmb q₀) * star w0AL) := by rw [hv₀_yW, mul_assoc]
      _ = -(z * v₀) := by rw [hw_sq, mul_neg]; dsimp only [z, y_W]; simp only [mul_assoc]
  have hz_re : z.re = 0 := by
    have hsum0 : v₀ * z + z * v₀ = 0 := by rw [hv₀_z, neg_add_cancel]
    have hi := congrArg QuaternionAlgebra.imI hsum0
    have hj := congrArg QuaternionAlgebra.imJ hsum0
    have hk := congrArg QuaternionAlgebra.imK hsum0
    simp [hv₀_re] at hi hj hk
    have hv_nrd : v₀.imI ^ 2 + v₀.imJ ^ 2 + v₀.imK ^ 2 = (n : ℚ) := by
      have h1 : nrd v₀ = -(-(n : ℤ) : ℚ) := nrd_sqD hD_neg hq₀.1
      rw [nrd, hv₀_re] at h1
      push_cast at h1; linarith
    have hsq_z : z.re ^ 2 * (n : ℚ) = 0 := by
      rw [← hv_nrd]
      have h1 : z.re * v₀.imI = 0 := by linarith
      have h2 : z.re * v₀.imJ = 0 := by linarith
      have h3 : z.re * v₀.imK = 0 := by linarith
      linear_combination (z.re * v₀.imI) * h1 + (z.re * v₀.imJ) * h2 + (z.re * v₀.imK) * h3
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_z).resolve_right hn0)
  have hv₀_int : ∃ a b c : ℤ, v₀ = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    have hv_hur : v₀ ∈ hurwitz := by
      have hq_hur := ord_le_hurwitz i₀ hq₀.1.1
      simp only [v₀, sqD]
      refine hurwitz.sub_mem (hurwitz.smul_mem hq_hur 2) ?_
      convert hurwitz.algebraMap_mem (-(n : ℤ)); ext <;> simp
    obtain ⟨cc, hcc⟩ := hv_hur
    have hre_c : 2 * cc 0 + cc 3 = 0 := by
      have : ((2 * cc 0 + cc 3 : ℤ) : ℚ) = 0 := by rw [← twice_re cc, hcc, hv₀_re, mul_zero]
      exact_mod_cast this
    refine ⟨cc 1 - cc 0, cc 2 - cc 0, -cc 0, ?_⟩
    rw [← hcc, ofCoord_hurB]
    have hc3 : cc 3 = -2 * cc 0 := by omega
    ext <;> simp [hc3] <;> ring
  have h2z_int : ∃ d e f : ℤ, (2 : ℚ) • z = ⟨0, (d : ℚ), (e : ℚ), (f : ℚ)⟩ := by
    obtain ⟨cc, hcc⟩ := hz_hur
    refine ⟨2 * cc 1 + cc 3, 2 * cc 2 + cc 3, cc 3, ?_⟩
    rw [← hcc, ofCoord_hurB]
    have hre_c : 2 * cc 0 + cc 3 = 0 := by
      have : ((2 * cc 0 + cc 3 : ℤ) : ℚ) = 0 := by rw [← twice_re cc, hcc, hz_re, mul_zero]
      exact_mod_cast this
    have hreq : (2 * cc 0 + cc 3 : ℚ) = 0 := by exact_mod_cast hre_c
    ext <;> simp <;> linarith
  obtain ⟨a, b, c, hv₀_abc⟩ := hv₀_int
  obtain ⟨d, e, f, h2z_def⟩ := h2z_int
  have habc_sum : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) := by
    have h1 := nrd_sqD hD_neg hq₀.1
    rw [← show v₀ = sqD (-(n : ℤ)) q₀ from rfl, hv₀_abc, nrd] at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℚ) = ((n : ℤ) : ℚ))
  have hdef_sum : d ^ 2 + e ^ 2 + f ^ 2 = 8 * (Ideal.absNorm I_W.1 : ℤ) := by
    have h1 : nrd ((2 : ℚ) • z) = 4 * nrd z := by simp [nrd]; ring
    rw [h2z_def, nrd, hnz] at h1; dsimp only at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((d ^ 2 + e ^ 2 + f ^ 2 : ℤ) : ℚ) = ((8 * (Ideal.absNorm I_W.1 : ℤ) : ℤ) : ℚ))
  have horth : a * d + b * e + c * f = 0 := by
    have hsum0 : v₀ * ((2 : ℚ) • z) + ((2 : ℚ) • z) * v₀ = 0 := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, hv₀_z, neg_add_cancel, smul_zero]
    have hre := congrArg QuaternionAlgebra.re hsum0
    rw [hv₀_abc, h2z_def] at hre; simp at hre
    exact_mod_cast (by push_cast; linarith : ((a * d + b * e + c * f : ℤ) : ℚ) = 0)
  -- Since `n` is squarefree and `p ∣ n`, not all of `a, b, c` are divisible by `p`!
  have hnot_all : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c) := by
    rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩
    have hp2 : (p : ℤ) ^ 2 ∣ (n : ℤ) := ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by linarith⟩
    have hp2_n : p * p ∣ n := by
      have : ((p * p : ℕ) : ℤ) ∣ (n : ℤ) := by push_cast; simpa [sq] using hp2
      exact Int.natCast_dvd_natCast.mp this
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2_n))
  -- From the 1-line `ring` identity, get `x, y : ℤ` with `¬ (p : ℤ) ∣ x` and `(p : ℤ) ∣ x^2 * (8 * N(I_W)) + y^2`!
  have hcong : ∃ x y : ℤ, ¬ ((p : ℤ) ∣ x) ∧ (p : ℤ) ∣ x ^ 2 * (8 * (Ideal.absNorm I_W.1 : ℤ)) + y ^ 2 := by
    have hpn_z : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_n
    by_cases ha : (p : ℤ) ∣ a
    · by_cases hb : (p : ℤ) ∣ b
      · have hc : ¬ (p : ℤ) ∣ c := fun hc ↦ hnot_all ⟨ha, hb, hc⟩
        refine ⟨c, b * d - a * e, hc, ?_⟩
        have hid : c ^ 2 * (d ^ 2 + e ^ 2 + f ^ 2) + (b * d - a * e) ^ 2 =
            (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2) +
              (a * d + b * e + c * f) * (c * f - a * d - b * e) := by ring
        rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
        rw [hid]; exact dvd_mul_of_dvd_left hpn_z _
      · refine ⟨b, a * f - c * d, hb, ?_⟩
        have hid : b ^ 2 * (d ^ 2 + e ^ 2 + f ^ 2) + (a * f - c * d) ^ 2 =
            (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + f ^ 2) +
              (a * d + b * e + c * f) * (b * e - a * d - c * f) := by ring
        rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
        rw [hid]; exact dvd_mul_of_dvd_left hpn_z _
    · refine ⟨a, c * e - b * f, ha, ?_⟩
      have hid : a ^ 2 * (d ^ 2 + e ^ 2 + f ^ 2) + (c * e - b * f) ^ 2 =
          (a ^ 2 + b ^ 2 + c ^ 2) * (e ^ 2 + f ^ 2) +
            (a * d + b * e + c * f) * (a * d - b * e - c * f) := by ring
      rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
      rw [hid]; exact dvd_mul_of_dvd_left hpn_z _
  obtain ⟨x, y, hx_ndvd, hdvd_xy⟩ := hcong
  -- Apply `chiD hP_fund` to `(-8 * N(I_W)) * x^2 ≡ y^2 (mod p)`!
  have hmod : (((-8 * (Ideal.absNorm I_W.1 : ℤ)) * x ^ 2 : ℤ) : ZMod P.natAbs) =
      ((y ^ 2 : ℤ) : ZMod P.natAbs) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, hP_natAbs]
    obtain ⟨k, hk⟩ := hdvd_xy
    exact ⟨k, by linarith⟩
  have hchi_eq := congrArg (chiD hP_fund) hmod
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
    map_mul, map_pow] at hchi_eq
  have hx_cop : Nat.Coprime x.natAbs P.natAbs := by
    rw [hP_natAbs]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h ↦ hx_ndvd (Int.natCast_dvd.mpr h)).symm
  have hp_ndvd_2 : ¬ p ∣ 2 := by
    intro h2
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
    · exact hp_prime.ne_one h1
    · rw [h2'] at hp_odd; exact absurd hp_odd (by decide)
  have h8_cop : Nat.Coprime (8 : ℤ).natAbs P.natAbs := by
    rw [hP_natAbs]
    have h2 : Nat.Coprime 2 p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_2).symm
    exact Nat.Coprime.pow_left 3 h2
  have hN_cop : Nat.Coprime (Ideal.absNorm I_W.1 : ℤ).natAbs P.natAbs := by
    rw [Int.natAbs_natCast, hP_natAbs]; exact hIW_cop
  have hy_cop : Nat.Coprime y.natAbs P.natAbs := by
    rw [hP_natAbs]
    refine (hp_prime.coprime_iff_not_dvd.mpr fun hy ↦ ?_).symm
    have hy_z : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hy
    have hprod_dvd : (p : ℤ) ∣ x ^ 2 * (8 * (Ideal.absNorm I_W.1 : ℤ)) := by
      obtain ⟨k, hk⟩ := hdvd_xy
      obtain ⟨r, rfl⟩ := hy_z
      exact ⟨k - (p : ℤ) * r ^ 2, by linarith⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int.dvd_or_dvd hprod_dvd with hx2 | h8N
    · rcases hp_int.dvd_or_dvd (by simpa [sq] using hx2) with hx' | hx' <;> exact hx_ndvd hx'
    · rcases hp_int.dvd_or_dvd h8N with h8 | hN
      · have h8' : p ∣ 8 := Int.natCast_dvd_natCast.mp h8
        exact hp_ndvd_2 (hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8'))
      · have hN' : p ∣ Ideal.absNorm I_W.1 := Int.natCast_dvd_natCast.mp hN
        exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hIW_cop.symm ▸ Nat.dvd_gcd dvd_rfl hN'))
  have hx_sq : (chiD hP_fund x) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hx_cop
  have hy_sq : (chiD hP_fund y) ^ 2 = 1 := chiD_sq_eq_one_of_coprime hP_fund hy_cop
  have hneg8_sq : (chiD hP_fund (-8 : ℤ)) ^ 2 = 1 :=
    chiD_sq_eq_one_of_coprime hP_fund (by simpa [Int.natAbs_neg] using h8_cop)
  have h2_sq : (chiD hP_fund (2 : ℤ)) ^ 2 = 1 :=
    chiD_sq_eq_one_of_coprime hP_fund (by
      rw [hP_natAbs]; exact (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_2).symm)
  -- `chiD (-8) * chiD (N(I_W)) * 1 = 1` ⇒ `chiD (N(I_W)) = chiD (-8) = chiD (-32)`!
  have hchi_IW : chiD hP_fund (Ideal.absNorm I_W.1) = chiD hP_fund (-32 : ℤ) := by
    have hprod1 : chiD hP_fund (-8 : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1) = 1 := by
      have h1 : chiD hP_fund (-8 : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1) * (chiD hP_fund x) ^ 2 =
          (chiD hP_fund y) ^ 2 := by
        simpa [map_neg, map_ofNat] using hchi_eq
      rw [hx_sq, hy_sq, mul_one] at h1; exact h1
    have h32 : chiD hP_fund (-32 : ℤ) = chiD hP_fund (-8 : ℤ) := by
      have : (-32 : ℤ) = (2 : ℤ) ^ 2 * (-8 : ℤ) := by norm_num
      rw [this, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
      have : chiD hP_fund ((2 : ℤ) : ZMod P.natAbs) ^ 2 = 1 := h2_sq
      rw [this, one_mul]
    rw [h32]
    calc chiD hP_fund (Ideal.absNorm I_W.1)
        = (chiD hP_fund (-8 : ℤ)) ^ 2 * chiD hP_fund (Ideal.absNorm I_W.1) := by rw [hneg8_sq, one_mul]
      _ = chiD hP_fund (-8 : ℤ) * (chiD hP_fund (-8 : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
      _ = chiD hP_fund (-8 : ℤ) := by rw [hprod1, mul_one]
  -- Finally transport `I_W` across `classGroupNegEquivD` and apply `genusChar_mk0_eq_chiD`!
  have htrans : ∃ I_W' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))),
      ClassGroup.mk0 I_W' = classGroupNegEquivD C_W ∧ Ideal.absNorm I_W'.1 = Ideal.absNorm I_W.1 := by
    have hgen : ∀ (d₁ d₂ : ℚ) [Fact (¬ IsSquare d₁)] [Fact (¬ IsSquare d₂)] (heq : d₁ = d₂)
        (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ d₁ 0))))
        (C : ClassGroup (𝓞 (QuadraticAlgebra ℚ d₁ 0))),
        ClassGroup.mk0 I = C →
        ∃ I' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ d₂ 0))),
          ClassGroup.mk0 I' = classGroupNegEquivD_aux heq C ∧ Ideal.absNorm I'.1 = Ideal.absNorm I.1 := by
      intro d₁ d₂ _ _ heq I C hC; subst heq; exact ⟨I, hC, rfl⟩
    exact hgen _ _ (by push_cast; rfl) I_W C_W hIW_cls
  obtain ⟨I_W', hIW'_cls, hIW'_norm⟩ := htrans
  dsimp only
  rw [← hIW'_cls, genusChar_mk0_eq_chiD hn_sq hn8 hD_fund hP I_W' (hIW'_norm ▸ hIW_cop), hIW'_norm, hchi_IW]

private lemma monoidHom_prod_apply {α G H : Type*} [CommGroup G] [CommGroup H]
    (s : Finset α) (f : α → G →* H) (x : G) :
    (∏ a ∈ s, f a) x = ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma isSquare_iff_forall_genusChar_eq_one {n : ℕ} (_hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0))) :
    IsSquare A ↔ ∀ P (hP : P ∈ primeDiscrsOf hD_fund),
      genusCharClassGroup (by omega : -(n : ℤ) < 0) hD_fund
        (Finset.singleton_subset_iff.mpr hP) A = 1 := by
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hsum := sum_genusCharClassGroup_powerset_eq hD_neg hD_fund A
  have hprod : ∑ S ∈ (primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then (genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) =
      ∏ P ∈ primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := Finset.mem_powerset.mp hS
    rw [dite_eq_left hS', genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS']
    have heval : (∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr (hS' P.property))) A =
        ∏ P : ↥S, genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr (hS' P.property)) A :=
      monoidHom_prod_apply Finset.univ _ A
    rw [heval, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [dite_eq_left (hS' P.2)]
  rw [hprod] at hsum
  constructor
  · intro hsq P hP
    rw [ite_eq_left hsq] at hsum
    by_contra hne
    have hm1 : genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = -1 := by
      rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) A) with h1 | hm1
      · exact absurd h1 hne
      · exact hm1
    have h0 : ∏ Q ∈ primeDiscrsOf hD_fund,
        (1 + if hQ : Q ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) A : ℂ) else 0) = 0 := by
      refine Finset.prod_eq_zero hP ?_
      rw [dite_eq_left hP, hm1]; norm_num
    rw [h0] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum.symm
  · intro hall
    have h2t : ∏ P ∈ primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) =
        (2 : ℂ) ^ (primeDiscrsOf hD_fund).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      rw [dite_eq_left hP, hall P hP]; norm_num
    rw [h2t] at hsum
    by_contra hnsq
    rw [ite_eq_right hnsq] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum

set_option maxHeartbeats 600000 in
open Classical in
private lemma grossTraceInterior_eq_sum_classPairs {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] [Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ))]
    (x₀ : X n) {m : ℕ} (_hm : 0 < m) :
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
    grossTraceInterior 32 hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * n - 1)).filter (fun n₁ ↦ 32 ∣ m * n - n₁),
        let n₂ := (m * n - n₁) / 32
        let T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
        (2 : ℂ) ^ T.card *
          ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
            if IsSquare (C₁ * C₂ * C_W⁻¹) then
              (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)
            else 0 := by
  classical
  have hD_neg : -(n : ℤ) < 0 := by omega
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let KD := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
  let C_WD : ClassGroup (𝓞 KD) := classGroupNegEquivD C_W
  dsimp only [grossTraceInterior]
  have hnatAbs : (-(n : ℤ)).natAbs = n := by simp
  simp_rw [hnatAbs]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  set n₂ := (m * n - n₁) / 32
  have hn12_eq : n₁ + 32 * n₂ = m * n := by
    have hmul : 32 * n₂ = m * n - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  set T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
  have hpow_eq : (primeDiscrsOf hD_fund).powerset.filter (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁) =
      T.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, T]
    constructor
    · rintro ⟨hS, hall⟩ P hPS
      exact Finset.mem_filter.mpr ⟨hS hPS, hall P hPS⟩
    · intro hS
      exact ⟨fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).1,
        fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).2⟩
  rw [hpow_eq]
  -- For each `S ∈ T.powerset`, rewrite `chiD D₁ (-32) * rGenus D₁ D₂ n₁ * rGenus D₁ D₂ n₂` as a sum over `C₁, C₂`!
  have hS_term : ∀ S ∈ T.powerset,
      (if hS : S ⊆ primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-(32 : ℕ) : ℤ) *
          rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₁ *
          rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
            (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
      else 0) =
      ∑ C₁ : ClassGroup (𝓞 KD), ∑ C₂ : ClassGroup (𝓞 KD),
        (idealClassCount (D := -(n : ℤ)) C₁ n₁ : ℂ) * (idealClassCount (D := -(n : ℤ)) C₂ n₂ : ℂ) *
          (if hS : S ⊆ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_WD) : ℂ) else 0) := by
    intro S hST
    have hS : S ⊆ primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
    rw [dite_eq_left hS]
    simp_rw [dite_eq_left hS]
    -- Show `chiD (D₁) (-32) = genusCharClassGroup hS C_WD`!
    have hchi_CW : let D₁ := ∏ P ∈ S, P
        letI : NeZero D₁.natAbs :=
          neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
        chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-32 : ℤ) =
          (genusCharClassGroup hD_neg hD_fund hS C_WD : ℂ) := by
      -- Prove by `Finset.induction` on `S` (generalizing `hS`)!
      have hind : ∀ (S₀ : Finset ℤ) (hS₀ : S₀ ⊆ primeDiscrsOf hD_fund),
          let D₁ := ∏ P ∈ S₀, P
          letI : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS₀)
          chiD (isFundamentalDiscr_prod_subset hD_fund hS₀) (-32 : ℤ) =
            (genusCharClassGroup hD_neg hD_fund hS₀ C_WD : ℂ) := by
        intro S₀
        induction S₀ using Finset.induction with
        | empty =>
          intro hS₀
          dsimp only
          rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀]
          simp only [Finset.univ_eq_empty, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, Int.cast_one]
          have h1 : (∏ P ∈ (∅ : Finset ℤ), P) = 1 := Finset.prod_empty
          have hcongr : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : E = 1),
              chiD hE (-32 : ℤ) = 1 := by
            rintro E _ hE rfl
            rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
            simp [DirichletCharacter.modOne_eq_one']
          exact hcongr _ _ h1
        | @insert P S₀ hP_not ih =>
          intro hS₀
          have hP : P ∈ primeDiscrsOf hD_fund := hS₀ (Finset.mem_insert_self P S₀)
          have hS₀' : S₀ ⊆ primeDiscrsOf hD_fund := (Finset.subset_insert P S₀).trans hS₀
          have hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
          have hS₀_fund := isFundamentalDiscr_prod_subset hD_fund hS₀'
          have hcop : IsCoprime P (∏ Q ∈ S₀, Q) := by
            refine IsCoprime.prod_right fun Q hQ ↦ ?_
            exact isCoprime_of_mem_primeDiscrsOf hD_fund hP (hS₀' hQ) (fun heq ↦ hP_not (heq ▸ hQ))
          have hprod : ∏ Q ∈ insert P S₀, Q = P * ∏ Q ∈ S₀, Q := Finset.prod_insert hP_not
          let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
          let : NeZero (∏ Q ∈ S₀, Q).natAbs := neZero_natAbs_of_isFundamentalDiscr hS₀_fund
          have hchi_mul : chiD (isFundamentalDiscr_prod_subset hD_fund hS₀) (-32 : ℤ) =
              chiD hP_fund (-32 : ℤ) * chiD hS₀_fund (-32 : ℤ) := by
            have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund hS₀_fund hcop (-32 : ℤ)
            have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar (∏ Q ∈ insert P S₀, Q)
                (isFundamentalDiscr_prod_subset hD_fund hS₀) (-32 : ℤ) =
                TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * ∏ Q ∈ S₀, Q)
                  (hP_fund.mul hS₀_fund hcop) (-32 : ℤ) := by
              have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
                  (_ : E₁ = E₂),
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (-32 : ℤ) =
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (-32 : ℤ) := by
                rintro E₁ E₂ h₁ h₂ rfl; rfl
              exact this _ _ _ _ hprod
            rw [chiD, chiD, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, hcongr, hmul, Int.cast_mul]
          rw [hchi_mul, ih hS₀', ← genusChar_CW_eq_chiD_neg32 hn_sq hn8 hD_fund x₀ hP]
          rw [genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀,
            genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀']
          have heval1 : (∏ x : ↥(insert P S₀),
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2))) C_WD =
              ∏ x : ↥(insert P S₀),
                genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2)) C_WD :=
            monoidHom_prod_apply Finset.univ _ C_WD
          have heval2 : (∏ x : ↥S₀,
              genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2))) C_WD =
              ∏ x : ↥S₀,
                genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2)) C_WD :=
            monoidHom_prod_apply Finset.univ _ C_WD
          rw [heval1, heval2, Units.coe_prod, Units.coe_prod, Int.cast_prod, Int.cast_prod]
          have h1 : ∏ x ∈ insert P S₀,
              (if hx : x ∈ primeDiscrsOf hD_fund then
                (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) =
              (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) C_WD : ℂ) *
              ∏ x ∈ S₀,
                (if hx : x ∈ primeDiscrsOf hD_fund then
                  (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) := by
            rw [Finset.prod_insert hP_not, dite_eq_left hP]
          have h2 : ∏ x : ↥(insert P S₀),
              (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2)) C_WD : ℂ) =
              ∏ x ∈ insert P S₀,
                (if hx : x ∈ primeDiscrsOf hD_fund then
                  (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort (insert P S₀)]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀ x.2)]
          have h3 : ∏ x : ↥S₀,
              (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2)) C_WD : ℂ) =
              ∏ x ∈ S₀,
                (if hx : x ∈ primeDiscrsOf hD_fund then
                  (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_WD : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort S₀]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀' x.2)]
          rw [h2, h3, h1]
      exact hind S hS
    dsimp only at hchi_CW
    rw [show (-(32 : ℕ) : ℤ) = (-32 : ℤ) by norm_num]
    rw [hchi_CW, ← sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₁,
      ← sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₂]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₂ _ ↦ ?_
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl hS_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := T.powerset)]
  -- Transport `C₁, C₂` from `ClassGroup (𝓞 KD)` to `ClassGroup (𝓞 K)`!
  have htrans_sum : ∑ C₁ : ClassGroup (𝓞 KD), ∑ C₂ : ClassGroup (𝓞 KD),
      ∑ S ∈ T.powerset,
        (idealClassCount (D := -(n : ℤ)) C₁ n₁ : ℂ) * (idealClassCount (D := -(n : ℤ)) C₂ n₂ : ℂ) *
          (if hS : S ⊆ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_WD) : ℂ) else 0) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 KD), ∑ C₂ : ClassGroup (𝓞 KD),
          if IsSquare (C₁ * C₂ * C_WD⁻¹) then
            (idealClassCount (D := -(n : ℤ)) C₁ n₁ : ℂ) * (idealClassCount (D := -(n : ℤ)) C₂ n₂ : ℂ)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    -- Compute `∑ S ∈ T.powerset, χ_S(C₁ * C₂ * C_WD) = ∏ P ∈ T, (1 + χ_P(C₁ * C₂ * C_WD))`!
    have hprod_T : ∑ S ∈ T.powerset,
        (if hS : S ⊆ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_WD) : ℂ) else 0) =
        ∏ P ∈ T, (1 + if hP : P ∈ primeDiscrsOf hD_fund then
          (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) : ℂ) else 0) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hST ↦ ?_
      have hS : S ⊆ primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
      rw [dite_eq_left hS, genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS,
        monoidHom_prod_apply, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun P _ ↦ by rw [dite_eq_left (hS P.2)]
    rw [hprod_T]
    by_cases hzero : idealClassCount (D := -(n : ℤ)) C₁ n₁ = 0 ∨ idealClassCount (D := -(n : ℤ)) C₂ n₂ = 0
    · rcases hzero with h | h <;> simp [h]
    · push Not at hzero
      obtain ⟨h1_ne, h2_ne⟩ := hzero
      -- There exist ideals `I₁ ∈ C₁` of norm `n₁` and `I₂ ∈ C₂` of norm `n₂`!
      obtain ⟨I₁, hI₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1_ne)
      obtain ⟨I₂, hI₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2_ne)
      have hI₁_norm : Ideal.absNorm I₁.1 = n₁ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₁).1
      have hI₁_cls : ClassGroup.mk0 I₁ = C₁ := (Finset.mem_filter.mp hI₁).2
      have hI₂_norm : Ideal.absNorm I₂.1 = n₂ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₂).1
      have hI₂_cls : ClassGroup.mk0 I₂ = C₂ := (Finset.mem_filter.mp hI₂).2
      -- For every `P ∈ primeDiscrsOf hD_fund \ T`, `χ_P(C₁ * C₂ * C_WD) = 1` automatically!
      have hnotT_one : ∀ P (hP : P ∈ primeDiscrsOf hD_fund), P ∉ T →
          genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) = 1 := by
        intro P hP hP_notT
        obtain ⟨hp_prime, hp_odd, hP_natAbs, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
        have hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
        let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
        have hp_ndvd_n1 : ¬ primeOfPrimeDiscr P ∣ n₁ := fun h ↦ hP_notT (Finset.mem_filter.mpr ⟨hP, h⟩)
        have hcop_n1 : Nat.Coprime n₁ (primeOfPrimeDiscr P) := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n1).symm
        have hp_ndvd_n2 : ¬ primeOfPrimeDiscr P ∣ n₂ := by
          intro h2
          have hpn1 : primeOfPrimeDiscr P ∣ n₁ := by
            have h1 : primeOfPrimeDiscr P ∣ m * n := dvd_mul_of_dvd_right hp_dvd_n m
            have h2' : primeOfPrimeDiscr P ∣ 32 * n₂ := dvd_mul_of_dvd_right h2 32
            rw [← hn12_eq] at h1
            exact (Nat.dvd_add_left h2').mp h1
          exact hp_ndvd_n1 hpn1
        have hcop_n2 : Nat.Coprime n₂ (primeOfPrimeDiscr P) := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n2).symm
        have hval_c : (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
            (C₁ * C₂ * C_WD) : ℂ) = 1 := by
          rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
            ← hI₁_cls, ← hI₂_cls,
            genusChar_mk0_eq_chiD hn_sq hn8 hD_fund hP I₁ (hI₁_norm ▸ hcop_n1),
            genusChar_mk0_eq_chiD hn_sq hn8 hD_fund hP I₂ (hI₂_norm ▸ hcop_n2),
            genusChar_CW_eq_chiD_neg32 hn_sq hn8 hD_fund x₀ hP, hI₁_norm, hI₂_norm]
          -- `n₁ * n₂ * (-32) ≡ n₁^2 (mod p)`!
          have hmod : (((n₁ : ℤ) * (n₂ : ℤ) * (-32 : ℤ) : ℤ) : ZMod P.natAbs) =
              (((n₁ : ℤ) ^ 2 : ℤ) : ZMod P.natAbs) := by
            rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, hP_natAbs]
            have h1 : (n₁ : ℤ) + 32 * (n₂ : ℤ) = (m : ℤ) * (n : ℤ) := by exact_mod_cast hn12_eq
            have hpn_z : (primeOfPrimeDiscr P : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_n
            obtain ⟨k, hk⟩ := hpn_z
            refine ⟨(n₁ : ℤ) * (m : ℤ) * k, ?_⟩
            linear_combination (n₁ : ℤ) * h1 + (n₁ : ℤ) * (m : ℤ) * hk
          have hchi_eq := congrArg (chiD hP_fund) hmod
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow] at hchi_eq
          have hchi_sq : (chiD hP_fund (n₁ : ℤ)) ^ 2 = 1 :=
            chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast, hP_natAbs]; exact hcop_n1)
          have hchi_eq' : chiD hP_fund n₁ * chiD hP_fund n₂ * chiD hP_fund (-32 : ℤ) =
              (chiD hP_fund (n₁ : ℤ)) ^ 2 := by simpa using hchi_eq
          rw [hchi_eq', hchi_sq]
        rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD)) with h1 | hm1
        · exact h1
        · rw [hm1] at hval_c; norm_num at hval_c
      -- Note `IsSquare (C₁ * C₂ * C_WD⁻¹) ↔ IsSquare (C₁ * C₂ * C_WD)`!
      have hsq_inv : IsSquare (C₁ * C₂ * C_WD⁻¹) ↔ IsSquare (C₁ * C₂ * C_WD) := by
        constructor
        · rintro ⟨x, hx⟩; refine ⟨x * C_WD, ?_⟩
          calc C₁ * C₂ * C_WD = (C₁ * C₂ * C_WD⁻¹) * (C_WD * C_WD) := by group
            _ = (x * x) * (C_WD * C_WD) := by rw [hx]
            _ = (x * C_WD) * (x * C_WD) := mul_mul_mul_comm x x C_WD C_WD
        · rintro ⟨x, hx⟩; refine ⟨x * C_WD⁻¹, ?_⟩
          calc C₁ * C₂ * C_WD⁻¹ = (C₁ * C₂ * C_WD) * (C_WD⁻¹ * C_WD⁻¹) := by group
            _ = (x * x) * (C_WD⁻¹ * C_WD⁻¹) := by rw [hx]
            _ = (x * C_WD⁻¹) * (x * C_WD⁻¹) := mul_mul_mul_comm x x C_WD⁻¹ C_WD⁻¹
      by_cases hsq : IsSquare (C₁ * C₂ * C_WD⁻¹)
      · rw [ite_eq_left hsq]
        have hall := (isSquare_iff_forall_genusChar_eq_one hn_sq hn8 hD_fund _).mp (hsq_inv.mp hsq)
        have hprod_val : ∏ P ∈ T, (1 + if hP : P ∈ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) : ℂ) else 0) =
            (2 : ℂ) ^ T.card := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun P hPT ↦ ?_
          have hP := (Finset.mem_filter.mp hPT).1
          rw [dite_eq_left hP, hall P hP]; norm_num
        rw [hprod_val, mul_comm]
      · rw [ite_eq_right hsq]
        have hall : ¬ ∀ P (hP : P ∈ primeDiscrsOf hD_fund),
            genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) = 1 :=
          fun h ↦ hsq (hsq_inv.mpr ((isSquare_iff_forall_genusChar_eq_one hn_sq hn8 hD_fund _).mpr h))
        push Not at hall
        obtain ⟨P, hP, hne⟩ := hall
        have hPT : P ∈ T := by
          by_contra hnotT
          exact hne (hnotT_one P hP hnotT)
        have hm1 : genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD) = -1 := by
          rcases Int.units_eq_one_or (genusCharClassGroup hD_neg hD_fund
            (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_WD)) with h1 | hm1
          · exact absurd h1 hne
          · exact hm1
        have hprod_0 : ∏ Q ∈ T, (1 + if hQ : Q ∈ primeDiscrsOf hD_fund then
            (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) (C₁ * C₂ * C_WD) : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero hPT ?_
          rw [dite_eq_left hP, hm1]; norm_num
        rw [hprod_0, mul_zero, mul_zero]
  rw [htrans_sum]
  congr 1

/-! ### Section 5c-3: Two-torsion cardinality, local gluing, and interior sum -/

open Classical in
private lemma two_mul_card_twoTorsion_eq_two_pow {n : ℕ} (_hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] :
    2 * (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ↦
      g * g = 1)).card = 2 ^ (primeDiscrsOf hD_fund).card := by
  classical
  have hD_neg : -(n : ℤ) < 0 := by omega
  have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg (by omega)⟩
  let KD := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ KD = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : NumberField.IsTotallyComplex KD :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have : Fact (¬ IsSquare (-(n : ℤ))) := ⟨by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    omega⟩
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (K := KD) hK
  have hprod : ∏ P ∈ primeDiscrsOf hD_fund, P = TauCeti.Multiquadratic.fundamentalDiscriminant d := by
    rw [primeDiscrsOf_prod hD_fund]
    have h1 : NumberField.discr KD = -(n : ℤ) :=
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
    have h2 : NumberField.discr KD = TauCeti.Multiquadratic.fundamentalDiscriminant d :=
      TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    exact h1.symm.trans h2
  have hcard := TauCeti.Multiquadratic.card_genusFiber_mul_two_pow hmin hgen hsf
    (fun _ hP ↦ isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP) hprod
    (0 : NumberField.NarrowClassGroup.ElementaryTwoQuotient KD)
  set GD := ClassGroup (𝓞 KD)
  let e : NumberField.NarrowClassGroup KD ≃* GD := NumberField.NarrowClassGroup.toClassGroupEquiv
  have hcardG : Nat.card (NumberField.NarrowClassGroup KD) = Fintype.card GD := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  let sqHom : GD →* GD :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
  have hcard_sq : Nat.card {A : NumberField.NarrowClassGroup KD //
      TauCeti.elementaryTwoQuotientMk A = 0} = Fintype.card sqHom.range := by
    have heq : {A : NumberField.NarrowClassGroup KD // TauCeti.elementaryTwoQuotientMk A = 0} ≃
        sqHom.range :=
      { toFun := fun ⟨A, hA⟩ ↦
          ⟨e A, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff] at hA
            obtain ⟨B, hB⟩ := hA
            exact ⟨e B, by show e B * e B = e A; rw [← map_mul, ← hB]⟩⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨e.symm g, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
            obtain ⟨x, hx⟩ := hg
            exact ⟨e.symm x, by show e.symm g = e.symm x * e.symm x; rw [← map_mul]; exact congrArg e.symm hx.symm⟩⟩
        left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (e.symm_apply_apply A)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.apply_symm_apply g) }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  rw [hcardG, hcard_sq] at hcard
  have hker_mul : Fintype.card sqHom.range * Fintype.card sqHom.ker = Fintype.card GD := by
    have hq := Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [← hq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      mul_comm, ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index sqHom.ker
  have hrange_pos : 0 < Fintype.card sqHom.range := Fintype.card_pos_iff.mpr ⟨⟨1, 1, mul_one 1⟩⟩
  have hker_eq : Fintype.card sqHom.ker = 2 ^ ((primeDiscrsOf hD_fund).card - 1) :=
    mul_left_cancel₀ hrange_pos.ne' (hker_mul.trans hcard.symm)
  have hfilt_eq : (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0)) ↦
      g * g = 1)).card = Fintype.card sqHom.ker := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨classGroupNegEquivD g, by
          show classGroupNegEquivD g * classGroupNegEquivD g = 1
          rw [← map_mul, (Finset.mem_filter.mp hg).2, map_one]⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨classGroupNegEquivD.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← map_mul]; change classGroupNegEquivD.symm (sqHom g) = 1; rw [hg, map_one]⟩⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (classGroupNegEquivD.symm_apply_apply g)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (classGroupNegEquivD.apply_symm_apply g) }
  have ht_pos : 1 ≤ (primeDiscrsOf hD_fund).card := by
    by_contra h0
    have hempty : primeDiscrsOf hD_fund = ∅ := Finset.card_eq_zero.mp (by omega)
    have hprod1 := primeDiscrsOf_prod hD_fund
    rw [hempty, Finset.prod_empty] at hprod1
    omega
  rw [hfilt_eq, hker_eq, ← pow_succ', Nat.sub_add_cancel ht_pos]

private lemma star_mul_self_eq_nrd (x : B2) : star x * x = (nrd x : B2) := by
  have h := mul_star_eq_nrd (star x)
  rw [star_star, nrd_star_B2] at h
  exact h

private lemma ofCoord_hurB (w : Fin 4 → ℤ) :
    ofCoord hurB w = ⟨(w 0 : ℚ) + (w 3 : ℚ) / 2, (w 1 : ℚ) + (w 3 : ℚ) / 2,
      (w 2 : ℚ) + (w 3 : ℚ) / 2, (w 3 : ℚ) / 2⟩ := by
  simp only [ofCoord, Fin.sum_univ_four, hurB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ext <;> simp <;> ring

private lemma interior_gluing_p_dvd_n1 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {i j : Fin 2} {q₁ q₂ : B2}
    (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    {u : B2} (hu_bimod : u ∈ bimod i j) (hu_comm : q₁ * u = u * q₂)
    {m : ℕ} (hu_nrd : nrd u = (m : ℚ)) (hpm : p ∣ m) :
    ∃ z ∈ hurwitz, sqD (-(n : ℤ)) q₁ * u = (p : ℤ) • z := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hu0 : u = 0 := by
      have h0 : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 0 := by
        simpa [nrd] using hu_nrd
      ext <;> simp <;> nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
    exact ⟨0, hurwitz.zero_mem, by rw [hu0, mul_zero, smul_zero]⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := by omega
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let φ := embNeg n q₁ (sqD_sq hq₁.1)
  let x₁ : X n := Quotient.mk (EmbPosEquiv n) ⟨i, q₁, hq₁⟩
  let x₂ : X n := Quotient.mk (EmbPosEquiv n) ⟨j, q₂, hq₂⟩
  let A : ClassGroup (𝓞 K) := (clK_equiv_X hn_sq hn8 x₁).symm x₂
  have hact : clKAct hn_sq hn8 A x₁ = x₂ := (clK_equiv_X hn_sq hn8 x₁).apply_symm_apply x₂
  obtain ⟨I₀, hI₀_cls, hI₀_odd, _⟩ := odd_coprime_rep_of_classGroup hn_sq hn8 hp hpn A
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd
  have hny₀_eq : nrd y₀ = (Ideal.absNorm I₀.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq₁.1 I₀ hI₀_odd hJ₀_hur
  set q' := (nrd y₀)⁻¹ • (star y₀ * q₁ * y₀)
  have hconj_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq₁.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq₁ (by rw [← hαq]; exact hord₀ αq)
  rw [clKAct_eq_of_rep hn_sq hn8 A hq₁ I₀ hI₀_cls hI₀_odd ⟨m₀, hny₀⟩ hJ₀_ord hconj_mem] at hact
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact hact
  dsimp only at hj_eq hu₀_conj
  subst hj_eq
  let y : B2 := y₀ * star u₀
  have hny_eq : nrd y = (Ideal.absNorm I₀.1 : ℚ) := by
    rw [nrd_mul_B2', nrd_star_B2, hny₀_eq, hnu₀, mul_one]
  have hny_pos : 0 < nrd y := by
    rw [hny_eq]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2)))
  have hy_sy : y * star y = ((nrd y : ℚ) : B2) := mul_star_eq_nrd y
  have hsy_y : star y * y = ((nrd y : ℚ) : B2) := star_mul_self_eq_nrd y
  have hq₁y : q₁ * y = y * q₂ := by
    have hny₀_ne : nrd y₀ ≠ 0 := by rw [hny₀_eq, ← hny_eq]; exact hny_pos.ne'
    have h1 : star y * q₁ * y = nrd y • q₂ := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q₁ * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_ne, one_smul]
      calc star y * q₁ * y = (u₀ * star y₀) * q₁ * (y₀ * star u₀) := by simp [y, star_mul, hsu]
        _ = u₀ * (star y₀ * q₁ * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd y • q₂ := by rw [hu₀_conj, hny_eq, hny₀_eq]
    have h2 := congrArg (y * ·) h1
    rw [← mul_assoc y, ← mul_assoc y, hy_sy, ← smul_eq_mul_rat_B2, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd y)⁻¹ • ·) h2
    simpa [smul_smul, hny_pos.ne', mul_assoc] using h3
  have hJ_ord : ∀ z, (z ∈ ord i ∧ z ∈ J_of_ideal q₁ hq₁.1 I₀.1) ↔ ∃ c ∈ bimod j₀ i, z = y * c := by
    intro z
    rw [hJ₀_ord z]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨u₀ * c, ord_mul_bimod_mem hu₀_ord hc, ?_⟩
      have hsu : star u₀ * u₀ = 1 := by rw [star_mul_self_eq_nrd, hnu₀]; simp
      calc y₀ * c = y₀ * ((star u₀ * u₀) * c) := by rw [hsu, one_mul]
        _ = y * (u₀ * c) := by simp only [y, mul_assoc]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨star u₀ * c, ord_mul_bimod_mem (star_mem_ord hu₀_ord) hc, by simp only [y, mul_assoc]⟩
  -- Now `y * star u ∈ ord i ∩ J_of_ideal q₁ I₀.1` and commutes with `q₁`
  have hsu_bimod : star u ∈ bimod j₀ i := star_mem_bimod hu_bimod
  have hyu_mem : y * star u ∈ ord i ∧ y * star u ∈ J_of_ideal q₁ hq₁.1 I₀.1 :=
    (hJ_ord (y * star u)).mpr ⟨star u, hsu_bimod, rfl⟩
  have hcomm_q : q₁ * (y * star u) = (y * star u) * q₁ := by
    have hsu_q : star u * q₁ = q₂ * star u := by
      have h1 := congrArg star hu_comm
      simp only [star_mul] at h1
      have htr₁ : q₁ + star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        have := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1; simp [sqD] at this; ext <;> simp; linarith
      have htr₂ : q₂ + star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        have := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1; simp [sqD] at this; ext <;> simp; linarith
      have hsq₁ : star q₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₁ := eq_sub_of_add_eq' htr₁
      have hsq₂ : star q₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) - q₂ := eq_sub_of_add_eq' htr₂
      rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
      have hc : star u * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u := by
        ext <;> simp <;> ring
      rw [hc] at h1
      have := congrArg (fun z ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star u - z) h1
      simpa using this
    rw [← mul_assoc q₁ y (star u), hq₁y, mul_assoc y q₂ (star u), ← hsu_q, ← mul_assoc y (star u) q₁]
  have hcomm_sq : sqD (-(n : ℤ)) q₁ * (y * star u) = (y * star u) * sqD (-(n : ℤ)) q₁ := by
    simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm_q]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * (y * star u) = (y * star u) * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  obtain ⟨αK, hαK⟩ := (comm_sqD_iff_mem_range_embNeg hn_pos hq₁.1 _).mp hcomm_sq
  have hα_int : IsIntegral ℤ αK :=
    (embNeg_mem_hurwitz_iff hn_sq hn8 hq₁.1 αK).mp (by rw [hαK]; exact ord_le_hurwitz i hyu_mem.1)
  let α : 𝓞 K := ⟨αK, hα_int⟩
  have hα_I₀ : α ∈ I₀.1 := (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ α).mp
    (by change φ αK ∈ J_of_ideal q₁ hq₁.1 I₀.1; rw [hαK]; exact hyu_mem.2)
  obtain ⟨I, hI_eq⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_I₀))
  have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm I₀.1 * m := by
    rw [Ideal.absNorm_span_singleton]
    have hv_re : (sqD (-(n : ℤ)) q₁).re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
    have hv_nrd : nrd (sqD (-(n : ℤ)) q₁) = (n : ℚ) := by
      have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₁.1; push_cast at this; linarith
    have hcoe_q : ∀ r : ℚ, ((r : ℚ) : B2) = ⟨r, 0, 0, 0⟩ := fun r ↦ by ext <;> simp
    have hφ_nrd : nrd (φ α) = (α : K).re ^ 2 + (n : ℚ) * (α : K).im ^ 2 := by
      change nrd ((((α : K).re : ℚ) : B2) + (α : K).im • sqD (-(n : ℤ)) q₁) = _
      rw [hcoe_q]
      simp only [nrd, hv_re, zero_pow two_ne_zero] at hv_nrd ⊢
      simp [hv_re]
      linear_combination ((α : K).im ^ 2) * hv_nrd
    have h1 := Algebra.coe_norm_int α
    have h2 := Algebra.norm_quadraticAlgebra_apply (a := (-(n : ℤ) : ℚ)) (b := 0) (α : K)
    have h3 := QuadraticAlgebra.norm_def (α : K)
    have h1' : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := h1
    have hnorm_eq : nrd (φ α) = (Algebra.norm ℤ α : ℚ) := by
      rw [hφ_nrd, h1', h2, h3]; push_cast; ring
    have hprod : (Algebra.norm ℤ α : ℚ) = (Ideal.absNorm I₀.1 : ℚ) * (m : ℚ) := by
      rw [← hnorm_eq]
      change nrd (φ αK) = _
      rw [hαK, nrd_mul_B2', nrd_star_B2, hny_eq, hu_nrd]
    have hprod_z : Algebra.norm ℤ α = (Ideal.absNorm I₀.1 * m : ℕ) := by
      exact_mod_cast (by push_cast; exact hprod : (Algebra.norm ℤ α : ℚ) = ((Ideal.absNorm I₀.1 * m : ℕ) : ℚ))
    rw [hprod_z, Int.natAbs_natCast]
  have hI_norm : Ideal.absNorm I = m := by
    have h1 := congrArg Ideal.absNorm hI_eq
    rw [map_mul, hα_norm] at h1
    have hI₀_pos : 0 < Ideal.absNorm I₀.1 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I₀.2))
    exact mul_left_cancel₀ hI₀_pos.ne' h1.symm
  have hI_ne : I ≠ ⊥ := by intro hb; rw [hb, Ideal.absNorm_bot] at hI_norm; omega
  -- Use `ramifiedPrimeOfDvd` to show `𝔭 ∣ I` and `(p) * I₀ ∣ (ωK * α)`!
  obtain ⟨𝔭, _, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, _, _, _⟩ := ramifiedPrimeOfDvd hn_sq hn8 hp hpn
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  have h𝔭_dvd_I : 𝔭.1 ∣ I := by
    have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
      obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne
      have hv1 : v = 1 := Subsingleton.elim v 1
      simpa [hv1] using hv
    have hnp : Ideal.absNorm I =
        ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    have hpI : p ∣ Ideal.absNorm I := hI_norm ▸ hpm
    rw [hnp] at hpI
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpI
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have hN_mem : (Ideal.absNorm 𝔮 : 𝓞 K) ∈ 𝔮 := Ideal.absNorm_mem 𝔮
      obtain ⟨k, hk⟩ := hpq
      have hdiv : (Ideal.absNorm 𝔮 : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
      rw [hdiv] at hN_mem
      have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
      have : Fact p.Prime := ⟨hp⟩
      rcases h𝔮_prime.mem_or_mem hN_mem with hp' | hk'
      · exact hp'
      · -- `k ∈ 𝔮`, wait: `Ideal.absNorm 𝔮` is a power of the prime below `𝔮`!
        have hN_ne0 : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
        have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
          by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
        have hex : ∃ r : ℕ, 1 < r ∧ (r : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
        let r := Nat.find hex
        have hr_spec := Nat.find_spec hex
        have hr_prime : r.Prime := by
          rw [Nat.prime_def_lt']
          refine ⟨hr_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
          obtain ⟨s, hs⟩ := hdvd
          have hmul : (d : 𝓞 K) * (s : 𝓞 K) ∈ 𝔮 := by
            have : (r : 𝓞 K) = (d : 𝓞 K) * (s : 𝓞 K) := by exact_mod_cast hs
            rw [← this]; exact hr_spec.2
          rcases h𝔮_prime.mem_or_mem hmul with h | h
          · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
          · have hs1 : 1 < s := by nlinarith [hr_spec.1, hd1, hd_lt]
            have hsr : s < r := by nlinarith [hr_spec.1, hd1, hd_lt]
            exact Nat.find_min hex hsr ⟨hs1, h⟩
        have hr_norm : Ideal.absNorm (Ideal.span {(r : 𝓞 K)}) = r ^ 2 := by
          rw [Ideal.absNorm_span_singleton]
          have hre : (r : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) := by norm_cast
          rw [hre, Algebra.norm_algebraMap]
          have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
            have := NumberField.RingOfIntegers.rank K
            rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
          rw [hfin]; simp
        obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr_spec.2))
        have hprod' := congrArg Ideal.absNorm hL; rw [map_mul, hr_norm] at hprod'
        have hdvd_r2 : Ideal.absNorm 𝔮 ∣ r ^ 2 := ⟨Ideal.absNorm L, hprod'⟩
        have hpr : p ∣ r := hp.dvd_of_dvd_pow (dvd_trans ⟨k, hk⟩ hdvd_r2)
        have heq_pr : p = r := (Nat.dvd_prime hr_prime).mp hpr |>.resolve_left hp.ne_one
        rw [heq_pr]; exact hr_spec.2
    have h𝔭_le_𝔮 : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by
      rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_eq_𝔮 : 𝔭.1 = 𝔮 := by
      rcases h𝔮_prime.mul_le.mp h𝔭_le_𝔮 with h | h <;>
        exact (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le h𝔮_prime.ne_top h
    rw [h𝔭_eq_𝔮, ← hprod]
    exact Multiset.dvd_prod h𝔮_mem
  -- Now `ωK ∈ 𝔭.1` (since `ωK * ωK = -n ∈ (p) = 𝔭.1 * 𝔭.1 ⊆ 𝔭.1`)!
  have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
    rw [isIntegral_quadratic_iff hn_sq hn8]
    refine ⟨-1, 2, ?_⟩
    have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
      rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
    rw [h1w]
    ext <;> simp [two_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg
      ] <;> norm_num
  let ωK : 𝓞 K := ⟨QuadraticAlgebra.omega, hω_int⟩
  have hω_mem_𝔭 : ωK ∈ 𝔭.1 := by
    have hω_sq : ωK * ωK = -(n : 𝓞 K) := by
      apply Subtype.ext; change (QuadraticAlgebra.omega : K) * QuadraticAlgebra.omega = -(n : K)
      dsimp only [K]
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
    have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
      have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
      exact this (Ideal.subset_span rfl)
    have hsq_mem : ωK * ωK ∈ 𝔭.1 := by
      rw [hω_sq]
      obtain ⟨k, hk⟩ := hpn
      have : -((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (-(k : 𝓞 K)) := by
        have hnk : ((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
        rw [hnk]; ring
      rw [this]; exact 𝔭.1.mul_mem_right _ hp_mem
    rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
  -- Therefore `(p) * I₀ ∣ (ωK * α)`!
  obtain ⟨I', hI'⟩ := h𝔭_dvd_I
  have hωα_mem : ωK * α ∈ Ideal.span {(p : 𝓞 K)} * I₀.1 := by
    have hle : Ideal.span {ωK * α} ≤ Ideal.span {(p : 𝓞 K)} * I₀.1 := by
      rw [← Ideal.span_singleton_mul_span_singleton, hI_eq, hI', ← h𝔭_sq]
      calc Ideal.span {ωK} * (I₀.1 * (𝔭.1 * I'))
          = (Ideal.span {ωK} * 𝔭.1) * I₀.1 * I' := by ring
        _ ≤ (𝔭.1 * 𝔭.1) * I₀.1 * ⊤ :=
            Ideal.mul_mono
              (Ideal.mul_mono_left (Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hω_mem_𝔭))))
              le_top
        _ = (𝔭.1 * 𝔭.1) * I₀.1 := Ideal.mul_top _
    exact hle (Ideal.subset_span rfl)
  -- Since `Ideal.span {p} * I₀ = p • I₀`, write `ωK * α = p * β` with `β ∈ I₀.1`!
  have hβ_ex : ∃ β ∈ I₀.1, ωK * α = (p : 𝓞 K) * β := by
    have hsub : Ideal.span {(p : 𝓞 K)} * I₀.1 ≤ Submodule.map (LinearMap.mulLeft (𝓞 K) (p : 𝓞 K)) I₀.1 := by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨r * b, I₀.1.mul_mem_left r hb, ?_⟩
      change (p : 𝓞 K) * (r * b) = (p : 𝓞 K) * r * b
      ring
    obtain ⟨β, hβ_I₀, hβ_eq⟩ := hsub hωα_mem
    exact ⟨β, hβ_I₀, hβ_eq.symm⟩
  obtain ⟨β, hβ_I₀, hβ_eq⟩ := hβ_ex
  have hφβ_mem : φ β ∈ ord i ∧ φ β ∈ J_of_ideal q₁ hq₁.1 I₀.1 :=
    ⟨embNeg_mem_ord hn_sq hn8 hq₁.1 β, (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq₁.1 I₀ β).mpr hβ_I₀⟩
  obtain ⟨c, hc_bimod, hc_eq⟩ := (hJ_ord (φ β)).mp hφβ_mem
  have hφ_eq : sqD (-(n : ℤ)) q₁ * (y * star u) = (p : ℤ) • (y * c) := by
    have h1 := congrArg (fun z : 𝓞 K ↦ φ (z : K)) hβ_eq
    simp only [map_mul, map_natCast] at h1
    have hφω : φ (ωK : K) = sqD (-(n : ℤ)) q₁ := by
      change ((((QuadraticAlgebra.omega : K).re : ℚ) : B2) +
        (QuadraticAlgebra.omega : K).im • sqD (-(n : ℤ)) q₁) = _
      simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    rw [hφω] at h1
    change sqD (-(n : ℤ)) q₁ * φ αK = ((p : ℕ) : B2) * φ (β : K) at h1
    rw [hαK, hc_eq] at h1
    rw [h1]
    ext <;> simp
  -- Cancel `y` on the left using `sqD (-n) q₁ * y = y * sqD (-n) q₂`!
  have hsq_y : sqD (-(n : ℤ)) q₁ * y = y * sqD (-(n : ℤ)) q₂ := by
    simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hq₁y]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * y = y * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  have hy_cancel : y * (sqD (-(n : ℤ)) q₂ * star u) = y * ((p : ℤ) • c) := by
    rw [← mul_assoc, ← hsq_y, mul_assoc, hφ_eq, Algebra.mul_smul_comm]
  have h2 := congrArg (star y * ·) hy_cancel
  rw [← mul_assoc (star y) y, ← mul_assoc (star y) y, hsy_y, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h2
  have h3 := congrArg ((nrd y)⁻¹ • ·) h2
  simp only [smul_smul, inv_mul_cancel₀ hny_pos.ne', one_smul] at h3
  -- Take `star` of `sqD (-n) q₂ * star u = p • c`!
  have h4 := congrArg star h3
  simp only [star_mul, star_star, star_zsmul] at h4
  have hstar_v₂ : star (sqD (-(n : ℤ)) q₂) = -sqD (-(n : ℤ)) q₂ := by
    have hre := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1
    ext <;> simp [hre]
  rw [hstar_v₂, mul_neg] at h4
  have hsq_u : sqD (-(n : ℤ)) q₁ * u = u * sqD (-(n : ℤ)) q₂ := by
    simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu_comm]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u = u * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  refine ⟨-star c, hurwitz.neg_mem (star_mem_hurwitz (bimod_le_hurwitz j₀ i hc_bimod)), ?_⟩
  rw [hsq_u, smul_neg, ← h4, neg_neg]

private lemma sqD_tauEmb_mul_WAL {D : ℤ} {q : B2} (hre : (sqD D q).re = 0) :
    sqD D (tauEmb q) * WAL = -WAL * sqD D q := by
  have hre' : 2 * q.re = (D : ℚ) := by
    have : 2 * q.re - (D : ℚ) = 0 := by simpa [sqD] using hre
    linarith
  ext <;> simp [WAL, sqD, tauEmb_eq] <;> linarith

private lemma interior_gluing_p_not_dvd_n1 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {i j : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    {u₁ u₂ : B2} (hu₁ : u₁ ∈ bimod i j) (hu₂ : u₂ ∈ bimod i j)
    (hc₁ : q₁ * u₁ = u₁ * q₂) (hc₂ : q₁ * u₂ = u₂ * tauEmb q₂)
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = (n₁ : ℚ)) (hn₂ : nrd u₂ = (n₂ : ℚ))
    (hsum : n₁ + 32 * n₂ = m * n) (hp_ndvd : ¬ p ∣ n₁) :
    ∃! ε : Bool, ∃ z ∈ hurwitz,
      sqD (-(n : ℤ)) q₁ * (u₁ + (if ε then (1 : ℤ) else -1) • (u₂ * WAL)) = (p : ℤ) • z := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := by
    rintro rfl; omega
  have h2_ne_zmod : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp_odd h2
  have hn1_ne_zmod : (n₁ : ZMod p) ≠ 0 := by
    intro h0; exact hp_ndvd ((ZMod.natCast_eq_zero_iff n₁ p).mp h0)
  set v₁ := sqD (-(n : ℤ)) q₁
  set v₂ := sqD (-(n : ℤ)) q₂
  set r := star u₁ * (u₂ * WAL)
  have hv₁_re : v₁.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₁.1
  have hv₂_re : v₂.re = 0 := sqD_re (by omega : -(n : ℤ) < 0) hq₂.1
  have hv₂_nrd : nrd v₂ = (n : ℚ) := by
    have := nrd_sqD (by omega : -(n : ℤ) < 0) hq₂.1; push_cast at this; linarith
  -- `v₂` has integer coordinates `(0, a, b, c)` with `a^2 + b^2 + c^2 = n`
  have hv₂_int : ∃ a b c : ℤ, v₂ = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    have hq₂_hur : q₂ ∈ hurwitz := ord_le_hurwitz j hq₂.1.1
    obtain ⟨w, hw⟩ := hq₂_hur
    have h2q : ∃ x₀ x₁ x₂ x₃ : ℤ, (2 : ℚ) • q₂ = ⟨x₀, x₁, x₂, x₃⟩ := by
      have h2w : (2 : ℚ) • q₂ = ⟨2 * (w 0 : ℚ) + w 3, 2 * w 1 + w 3, 2 * w 2 + w 3, w 3⟩ := by
        rw [← hw, ofCoord_hurB]; ext <;> simp <;> ring
      exact ⟨2 * w 0 + w 3, 2 * w 1 + w 3, 2 * w 2 + w 3, w 3, by rw [h2w]; push_cast; rfl⟩
    obtain ⟨x₀, x₁, x₂, x₃, hx⟩ := h2q
    refine ⟨x₁, x₂, x₃, ?_⟩
    ext
    · exact hv₂_re
    · simp [v₂, sqD, hx]
    · simp [v₂, sqD, hx]
    · simp [v₂, sqD, hx]
  obtain ⟨a, b, c, hv₂_eq⟩ := hv₂_int
  have habc_sq : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) := by
    have : ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℚ) = ((n : ℤ) : ℚ) := by
      rw [hv₂_eq, nrd] at hv₂_nrd; push_cast at hv₂_nrd ⊢; linarith
    exact_mod_cast this
  have habc_nz : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨ha0, hb0, hc0⟩ := hall
    have ha_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hb_dvd : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    have hc_dvd : (p : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
    obtain ⟨a', rfl⟩ := ha_dvd; obtain ⟨b', rfl⟩ := hb_dvd; obtain ⟨c', rfl⟩ := hc_dvd
    have hp2_z : (p : ℤ) * (p : ℤ) ∣ (n : ℤ) :=
      ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by rw [← habc_sq]; ring⟩
    have hp2 : p * p ∣ n := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2_z)
    exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2))
  -- Intertwining relations: `v₁ * u₁ = u₁ * v₂` and `v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂`
  have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := by
    simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
    have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
      ext <;> simp <;> ring
    rw [hc]
  have hv₁u₂ : v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂ := by
    have h1 : v₁ * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb q₂) := by
      simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₂]
      have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₂ = u₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
        ext <;> simp <;> ring
      rw [hc]
    have h2 : sqD (-(n : ℤ)) (tauEmb q₂) * WAL = -WAL * v₂ :=
      sqD_tauEmb_mul_WAL hv₂_re
    calc v₁ * (u₂ * WAL) = (v₁ * u₂) * WAL := (mul_assoc _ _ _).symm
      _ = u₂ * (sqD (-(n : ℤ)) (tauEmb q₂) * WAL) := by rw [h1, mul_assoc]
      _ = u₂ * (-WAL * v₂) := by rw [h2]
      _ = -(u₂ * WAL) * v₂ := by simp only [mul_neg, neg_mul, mul_assoc]
  have hsu₁_v₁ : star u₁ * v₁ = v₂ * star u₁ := by
    have h1 := congrArg star hv₁u₁
    simp only [star_mul] at h1
    have hsv₁ : star v₁ = -v₁ := by ext <;> simp [hv₁_re]
    have hsv₂ : star v₂ = -v₂ := by ext <;> simp [hv₂_re]
    rw [hsv₁, hsv₂, mul_neg, neg_mul] at h1
    exact neg_inj.mp h1
  have hv₂r_anti : v₂ * r = -r * v₂ := by
    calc v₂ * r = (v₂ * star u₁) * (u₂ * WAL) := by simp only [r, mul_assoc]
      _ = (star u₁ * v₁) * (u₂ * WAL) := by rw [← hsu₁_v₁]
      _ = star u₁ * (v₁ * (u₂ * WAL)) := mul_assoc _ _ _
      _ = star u₁ * (-(u₂ * WAL) * v₂) := by rw [hv₁u₂]
      _ = -r * v₂ := by simp only [r, mul_neg, neg_mul, mul_assoc]
  have hr_hur : r ∈ hurwitz :=
    hurwitz.mul_mem (star_mem_hurwitz (bimod_le_hurwitz i j hu₁))
      (hurwitz.mul_mem (bimod_le_hurwitz i j hu₂) (ord_le_hurwitz j (WAL_mem_ord j)))
  have h2r_int : ∃ d e f : ℤ, (2 : ℚ) • r = ⟨0, (d : ℚ), (e : ℚ), (f : ℚ)⟩ := by
    obtain ⟨w, hw⟩ := hr_hur
    have hre_r : r.re = 0 := by
      have hsum0 : v₂ * r + r * v₂ = 0 := by rw [hv₂r_anti, neg_mul, neg_add_cancel]
      have h1 := congrArg QuaternionAlgebra.imI hsum0
      have h2 := congrArg QuaternionAlgebra.imJ hsum0
      have h3 := congrArg QuaternionAlgebra.imK hsum0
      rw [hv₂_eq] at h1 h2 h3
      simp at h1 h2 h3
      have hsq_pos : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = (n : ℚ) := by exact_mod_cast habc_sq
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htot : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2) * r.re = 0 := by
        linear_combination (a : ℚ) / 2 * h1 + (b : ℚ) / 2 * h2 + (c : ℚ) / 2 * h3
      rw [hsq_pos] at htot
      exact (mul_eq_zero.mp htot).resolve_left hn_ne
    have h2r : (2 : ℚ) • r = ⟨2 * (w 0 : ℚ) + w 3, 2 * w 1 + w 3, 2 * w 2 + w 3, w 3⟩ := by
      rw [← hw, ofCoord_hurB]; ext <;> simp <;> ring
    refine ⟨2 * w 1 + w 3, 2 * w 2 + w 3, w 3, ?_⟩
    ext
    · simp [hre_r]
    · rw [h2r]; push_cast; rfl
    · rw [h2r]; push_cast; rfl
    · rw [h2r]
  obtain ⟨d, e, f, h2r_eq⟩ := h2r_int
  have hdot : a * d + b * e + c * f = 0 := by
    have hsum0 : v₂ * ((2 : ℚ) • r) + ((2 : ℚ) • r) * v₂ = 0 := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hv₂r_anti]; simp
    have hre0 := congrArg QuaternionAlgebra.re hsum0
    rw [hv₂_eq, h2r_eq] at hre0; simp at hre0
    exact_mod_cast (by push_cast; linarith : ((a * d + b * e + c * f : ℤ) : ℚ) = 0)
  have hdef_sq : d ^ 2 + e ^ 2 + f ^ 2 = 4 * (32 * (n₁ : ℤ) * (n₂ : ℤ)) := by
    have hnrd_2r : nrd ((2 : ℚ) • r) = 4 * (32 * (n₁ : ℚ) * (n₂ : ℚ)) := by
      have hnrd_r : nrd r = 32 * (n₁ : ℚ) * (n₂ : ℚ) := by
        simp only [r, nrd_mul_B2', nrd_star_B2, hn₁, hn₂, nrd_WAL]; ring
      rw [← hnrd_r]; simp [nrd]; ring
    rw [h2r_eq, nrd] at hnrd_2r; dsimp only at hnrd_2r
    exact_mod_cast (by push_cast at hnrd_2r ⊢; linarith :
      ((d ^ 2 + e ^ 2 + f ^ 2 : ℤ) : ℚ) = ((4 * (32 * (n₁ : ℤ) * (n₂ : ℤ)) : ℤ) : ℚ))
  -- Compute `v₂ * (2 • r) = ⟨0, b*f - c*e, c*d - a*f, a*e - b*d⟩` and show it's `λ • v₂ (mod p)`!
  have hcross_eq : v₂ * ((2 : ℚ) • r) = ⟨0, ((b * f - c * e : ℤ) : ℚ),
      ((c * d - a * f : ℤ) : ℚ), ((a * e - b * d : ℤ) : ℚ)⟩ := by
    rw [hv₂_eq, h2r_eq]
    have hdot_q : (a : ℚ) * d + b * e + c * f = 0 := by exact_mod_cast hdot
    ext <;> simp <;> linarith
  have habc_mod : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2) = 0 := by
    have h1 : ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ZMod p) = ((n : ℤ) : ZMod p) := by rw [habc_sq]
    have h2 : ((n : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hpn
    simpa using h1.trans h2
  have hdot_mod : (a : ZMod p) * d + b * e + c * f = 0 := by
    have h1 : ((a * d + b * e + c * f : ℤ) : ZMod p) = 0 := by rw [hdot]; simp
    simpa using h1
  have hdef_mod : (d : ZMod p) ^ 2 + (e : ZMod p) ^ 2 + (f : ZMod p) ^ 2 = -((2 * (n₁ : ZMod p)) ^ 2) := by
    have h1 : ((d ^ 2 + e ^ 2 + f ^ 2 : ℤ) : ZMod p) = ((4 * (32 * (n₁ : ℤ) * (n₂ : ℤ)) : ℤ) : ZMod p) := by
      rw [hdef_sq]
    have hsum_z : (n₁ : ℤ) + 32 * (n₂ : ℤ) = (m : ℤ) * (n : ℤ) := by exact_mod_cast hsum
    have hsum_m : (n₁ : ZMod p) + 32 * (n₂ : ZMod p) = 0 := by
      have : (((n₁ : ℤ) + 32 * (n₂ : ℤ) : ℤ) : ZMod p) = (((m : ℤ) * (n : ℤ) : ℤ) : ZMod p) := by rw [hsum_z]
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      simpa [hn0] using this
    have h32 : (32 : ZMod p) * (n₂ : ZMod p) = -(n₁ : ZMod p) := eq_neg_of_add_eq_zero_right hsum_m
    push_cast at h1
    rw [h1]
    linear_combination (4 * (n₁ : ZMod p)) * h32
  set wx : ZMod p := (b : ZMod p) * f - c * e
  set wy : ZMod p := (c : ZMod p) * d - a * f
  set wz : ZMod p := (a : ZMod p) * e - b * d
  have hprop1 : (a : ZMod p) * wy - b * wx = 0 := by
    linear_combination (c : ZMod p) * hdot_mod - (f : ZMod p) * habc_mod
  have hprop2 : (a : ZMod p) * wz - c * wx = 0 := by
    linear_combination -(b : ZMod p) * hdot_mod + (e : ZMod p) * habc_mod
  have hprop3 : (b : ZMod p) * wz - c * wy = 0 := by
    linear_combination (a : ZMod p) * hdot_mod - (d : ZMod p) * habc_mod
  have hlam_ex : ∃ lam : ZMod p, wx = lam * a ∧ wy = lam * b ∧ wz = lam * c := by
    rcases habc_nz with ha | hb | hc
    · refine ⟨wx * (a : ZMod p)⁻¹, ?_, ?_, ?_⟩
      · field_simp [ha]
      · have h1 : (a : ZMod p) * wy = (b : ZMod p) * wx := sub_eq_zero.mp hprop1
        apply mul_left_cancel₀ ha; rw [h1]; field_simp [ha]
      · have h2 : (a : ZMod p) * wz = (c : ZMod p) * wx := sub_eq_zero.mp hprop2
        apply mul_left_cancel₀ ha; rw [h2]; field_simp [ha]
    · refine ⟨wy * (b : ZMod p)⁻¹, ?_, ?_, ?_⟩
      · have h1 : (a : ZMod p) * wy = (b : ZMod p) * wx := sub_eq_zero.mp hprop1
        apply mul_left_cancel₀ hb; rw [← h1]; field_simp [hb]
      · field_simp [hb]
      · have h3 : (b : ZMod p) * wz = (c : ZMod p) * wy := sub_eq_zero.mp hprop3
        apply mul_left_cancel₀ hb; rw [h3]; field_simp [hb]
    · refine ⟨wz * (c : ZMod p)⁻¹, ?_, ?_, ?_⟩
      · have h2 : (a : ZMod p) * wz = (c : ZMod p) * wx := sub_eq_zero.mp hprop2
        apply mul_left_cancel₀ hc; rw [← h2]; field_simp [hc]
      · have h3 : (b : ZMod p) * wz = (c : ZMod p) * wy := sub_eq_zero.mp hprop3
        apply mul_left_cancel₀ hc; rw [← h3]; field_simp [hc]
      · field_simp [hc]
  obtain ⟨lam, hwx, hwy, hwz⟩ := hlam_ex
  -- Compute `lam^2 = (2 * n₁)^2` by crossing `(wx, wy, wz)` with `(d, e, f)`!
  have hlam_sq : lam ^ 2 = (2 * (n₁ : ZMod p)) ^ 2 := by
    have hcx : wy * f - wz * e = ((2 * (n₁ : ZMod p)) ^ 2) * a := by
      linear_combination (d : ZMod p) * hdot_mod - (a : ZMod p) * hdef_mod
    have hcy : wz * d - wx * f = ((2 * (n₁ : ZMod p)) ^ 2) * b := by
      linear_combination (e : ZMod p) * hdot_mod - (b : ZMod p) * hdef_mod
    have hcz : wx * e - wy * d = ((2 * (n₁ : ZMod p)) ^ 2) * c := by
      linear_combination (f : ZMod p) * hdot_mod - (c : ZMod p) * hdef_mod
    have hcx' : wy * f - wz * e = lam ^ 2 * a := by
      rw [hwy, hwz]; linear_combination lam * hwx
    have hcy' : wz * d - wx * f = lam ^ 2 * b := by
      rw [hwz, hwx]; linear_combination lam * hwy
    have hcz' : wx * e - wy * d = lam ^ 2 * c := by
      rw [hwx, hwy]; linear_combination lam * hwz
    rcases habc_nz with ha | hb | hc
    · exact mul_right_cancel₀ ha (hcx'.symm.trans hcx)
    · exact mul_right_cancel₀ hb (hcy'.symm.trans hcy)
    · exact mul_right_cancel₀ hc (hcz'.symm.trans hcz)
  -- Equivalence: `v₁ * (u₁ + s • (u₂ * WAL)) ∈ p • hurwitz ↔ (2 * n₁ + s * lam = 0 in ZMod p)`!
  have hiff : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ((∃ z ∈ hurwitz, v₁ * (u₁ + s • (u₂ * WAL)) = (p : ℤ) • z) ↔
        2 * (n₁ : ZMod p) + (s : ZMod p) * lam = 0) := by
    intro s hs
    have hkey : (2 : ℚ) • (star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))) =
        ⟨0, (((2 * (n₁ : ℤ) * a + s * (b * f - c * e) : ℤ) : ℚ)),
          (((2 * (n₁ : ℤ) * b + s * (c * d - a * f) : ℤ) : ℚ)),
          (((2 * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ))⟩ := by
      have h1 : star u₁ * (v₁ * (u₁ + s • (u₂ * WAL))) = (n₁ : ℚ) • v₂ + s • (v₂ * r) := by
        calc star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))
            = (star u₁ * v₁) * (u₁ + s • (u₂ * WAL)) := (mul_assoc _ _ _).symm
          _ = (v₂ * star u₁) * (u₁ + s • (u₂ * WAL)) := by rw [hsu₁_v₁]
          _ = v₂ * (star u₁ * u₁ + s • (star u₁ * (u₂ * WAL))) := by
                rw [mul_assoc, mul_add, Algebra.mul_smul_comm]
          _ = v₂ * ((n₁ : ℚ) • (1 : B2) + s • r) := by
                rw [star_mul_self_eq_nrd, hn₁]
                congr 1; congr 1
                have hn1B : ((n₁ : ℚ) : B2) = ⟨(n₁ : ℚ), 0, 0, 0⟩ := by ext <;> simp
                rw [hn1B]; ext <;> simp
          _ = (n₁ : ℚ) • v₂ + s • (v₂ * r) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
      rw [h1, smul_add, smul_smul, smul_comm (2 : ℚ) s, ← Algebra.mul_smul_comm, hcross_eq, hv₂_eq]
      ext <;> simp
    constructor
    · rintro ⟨z, hz_hur, hz_eq⟩
      obtain ⟨w, hw⟩ := hurwitz.mul_mem (star_mem_hurwitz (bimod_le_hurwitz i j hu₁)) hz_hur
      have h2sz : (2 : ℚ) • (star u₁ * z) = ⟨((2 * w 0 + w 3 : ℤ) : ℚ),
          ((2 * w 1 + w 3 : ℤ) : ℚ), ((2 * w 2 + w 3 : ℤ) : ℚ), ((w 3 : ℤ) : ℚ)⟩ := by
        rw [← hw, ofCoord_hurB]; ext <;> simp <;> ring
      have heq_p : (2 : ℚ) • (star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))) =
          (p : ℤ) • ((2 : ℚ) • (star u₁ * z)) := by
        rw [hz_eq, Algebra.mul_smul_comm, smul_comm]
      rw [hkey, h2sz] at heq_p
      have hx : (2 * (n₁ : ZMod p) * a + s * (b * f - c * e)) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imI heq_p; simp at h1
        have h1z : 2 * (n₁ : ℤ) * a + s * (b * f - c * e) = (p : ℤ) * (2 * w 1 + w 3) := by
          exact_mod_cast (by push_cast; linarith :
            ((2 * (n₁ : ℤ) * a + s * (b * f - c * e) : ℤ) : ℚ) = (((p : ℤ) * (2 * w 1 + w 3) : ℤ) : ℚ))
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨2 * w 1 + w 3, h1z⟩
      have hy : (2 * (n₁ : ZMod p) * b + s * (c * d - a * f)) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imJ heq_p; simp at h1
        have h1z : 2 * (n₁ : ℤ) * b + s * (c * d - a * f) = (p : ℤ) * (2 * w 2 + w 3) := by
          exact_mod_cast (by push_cast; linarith :
            ((2 * (n₁ : ℤ) * b + s * (c * d - a * f) : ℤ) : ℚ) = (((p : ℤ) * (2 * w 2 + w 3) : ℤ) : ℚ))
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨2 * w 2 + w 3, h1z⟩
      have hz' : (2 * (n₁ : ZMod p) * c + s * (a * e - b * d)) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imK heq_p; simp at h1
        have h1z : 2 * (n₁ : ℤ) * c + s * (a * e - b * d) = (p : ℤ) * (w 3) := by
          exact_mod_cast (by push_cast; linarith :
            ((2 * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ) = (((p : ℤ) * w 3 : ℤ) : ℚ))
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ⟨w 3, h1z⟩
      rcases habc_nz with ha | hb | hc
      · apply mul_right_cancel₀ ha
        simpa [wx, hwx, add_mul, mul_assoc] using hx
      · apply mul_right_cancel₀ hb
        simpa [wy, hwy, add_mul, mul_assoc] using hy
      · apply mul_right_cancel₀ hc
        simpa [wz, hwz, add_mul, mul_assoc] using hz'
    · intro h0
      have hdvd1 : (p : ℤ) ∣ 2 * (n₁ : ℤ) * a + s * (b * f - c * e) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (2 * (n₁ : ZMod p) * a + s * wx) = (2 * (n₁ : ZMod p) + s * lam) * a := by
          rw [hwx]; ring
        rw [this, h0, zero_mul]
      have hdvd2 : (p : ℤ) ∣ 2 * (n₁ : ℤ) * b + s * (c * d - a * f) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (2 * (n₁ : ZMod p) * b + s * wy) = (2 * (n₁ : ZMod p) + s * lam) * b := by
          rw [hwy]; ring
        rw [this, h0, zero_mul]
      have hdvd3 : (p : ℤ) ∣ 2 * (n₁ : ℤ) * c + s * (a * e - b * d) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (2 * (n₁ : ZMod p) * c + s * wz) = (2 * (n₁ : ZMod p) + s * lam) * c := by
          rw [hwz]; ring
        rw [this, h0, zero_mul]
      obtain ⟨t₁, ht₁⟩ := hdvd1; obtain ⟨t₂, ht₂⟩ := hdvd2; obtain ⟨t₃, ht₃⟩ := hdvd3
      let t : B2 := ⟨0, (t₁ : ℚ), (t₂ : ℚ), (t₃ : ℚ)⟩
      have ht_hur : t ∈ hurwitz := ⟨![-t₃, t₁ - t₃, t₂ - t₃, 2 * t₃], by
        rw [ofCoord_hurB]; ext <;> simp [t]⟩
      have h2t : (2 : ℚ) • (star u₁ * (v₁ * (u₁ + s • (u₂ * WAL)))) = (p : ℤ) • t := by
        rw [hkey, ht₁, ht₂, ht₃]; ext <;> simp [t]
      set W := v₁ * (u₁ + s • (u₂ * WAL))
      have hW_hur : W ∈ hurwitz := by
        have hv₁_hur : v₁ ∈ hurwitz := by
          have hq₁_hur : q₁ ∈ hurwitz := ord_le_hurwitz i hq₁.1.1
          have h2q : (2 : ℚ) • q₁ ∈ hurwitz := by
            simpa [show (2 : ℚ) • q₁ = (2 : ℤ) • q₁ by norm_cast] using hurwitz.zsmul_mem hq₁_hur 2
          have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := by
            refine ⟨![-(n : ℤ), 0, 0, 0], ?_⟩
            rw [ofCoord_hurB]; ext <;> simp
          exact hurwitz.sub_mem h2q hD
        exact hurwitz.mul_mem hv₁_hur
          (hurwitz.add_mem (bimod_le_hurwitz i j hu₁)
            (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz i j hu₂)
              (ord_le_hurwitz j (WAL_mem_ord j))) s))
      have h2n1W : ((2 * n₁ : ℕ) : ℤ) • W = (p : ℤ) • (u₁ * t) := by
        have h1 := congrArg (u₁ * ·) h2t
        rw [Algebra.mul_smul_comm, ← mul_assoc, mul_star_eq_nrd, hn₁, Algebra.mul_smul_comm] at h1
        have h2 : ((2 * n₁ : ℕ) : ℤ) • W = (2 : ℚ) • (((n₁ : ℚ) : B2) * W) := by
          rw [← smul_eq_mul_rat_B2, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
          congr 1; push_cast; ring
        rw [h2]; exact h1
      have hcop : Nat.Coprime (2 * n₁) p := by
        refine Nat.Coprime.mul_left ?_ (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
        exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp_odd)
      have hcop_z : IsCoprime ((2 * n₁ : ℕ) : ℤ) (p : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcop)
      obtain ⟨x, y, hxy⟩ := hcop_z
      refine ⟨x • (u₁ * t) + y • W,
        hurwitz.add_mem (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz i j hu₁) ht_hur) x)
          (hurwitz.zsmul_mem hW_hur y), ?_⟩
      calc W = (1 : ℤ) • W := (one_zsmul W).symm
        _ = (x * ((2 * n₁ : ℕ) : ℤ) + y * (p : ℤ)) • W := by rw [hxy]
        _ = x • (((2 * n₁ : ℕ) : ℤ) • W) + y • ((p : ℤ) • W) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = x • ((p : ℤ) • (u₁ * t)) + y • ((p : ℤ) • W) := by rw [h2n1W]
        _ = (p : ℤ) • (x • (u₁ * t) + y • W) := by rw [smul_add, smul_comm x, smul_comm y]
  -- Since `lam^2 = (2 * n₁)^2` and `2 * n₁ ≠ 0` in `ZMod p`, `lam = -2 * n₁` or `lam = 2 * n₁` exclusively!
  have h2n1_ne : 2 * (n₁ : ZMod p) ≠ 0 := mul_ne_zero h2_ne_zmod hn1_ne_zmod
  have h4n1_ne : 2 * (n₁ : ZMod p) + 2 * (n₁ : ZMod p) ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero h2_ne_zmod h2n1_ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hpos | hneg
  · refine ⟨false, ?_, ?_⟩
    · exact (hiff (-1) (Or.inr rfl)).mpr (by rw [hpos]; simp)
    · intro ε hε
      cases ε
      · rfl
      · exfalso
        have h0 := (hiff 1 (Or.inl rfl)).mp (by simpa using hε)
        rw [hpos] at h0; simp at h0; exact h4n1_ne h0
  · refine ⟨true, ?_, ?_⟩
    · exact (hiff 1 (Or.inl rfl)).mpr (by rw [hneg]; simp)
    · intro ε hε
      cases ε
      · exfalso
        have h0 := (hiff (-1) (Or.inr rfl)).mp (by simpa using hε)
        rw [hneg] at h0; simp at h0; exact h4n1_ne h0
      · rfl

private lemma conjW0_mul_WAL (z : B2) : conjW0 z * WAL = WAL * z := by
  ext <;> simp [conjW0_eq, WAL] <;> ring

private lemma mem_hurwitz_div_of_dvd_primes {n : ℕ} (hn_pos : 0 < n) (hn_sq : Squarefree n)
    {W : B2} (hW : W ∈ hurwitz)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ n → ∃ z ∈ hurwitz, W = (p : ℤ) • z) :
    ∃ z ∈ hurwitz, W = (n : ℤ) • z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨W, hW, by simp⟩
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    have hpn : n.minFac ∣ n := Nat.minFac_dvd n
    obtain ⟨k, hk⟩ := hpn
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hk_lt : k < n := by
      have := hp.two_le; nlinarith
    have hk_sq : Squarefree k := Squarefree.squarefree_of_dvd ⟨n.minFac, hk.trans (mul_comm _ _)⟩ hn_sq
    have hcop : Nat.Coprime n.minFac k := by
      refine hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      obtain ⟨r, hr⟩ := hd
      have hp2 : n.minFac * n.minFac ∣ n := ⟨r, calc n = n.minFac * k := hk
        _ = n.minFac * (n.minFac * r) := by rw [hr]
        _ = n.minFac * n.minFac * r := (mul_assoc _ _ _).symm⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq n.minFac hp2))
    obtain ⟨z₁, hz₁_hur, hz₁_eq⟩ := hdvd n.minFac hp ⟨k, hk⟩
    obtain ⟨z₂, hz₂_hur, hz₂_eq⟩ := ih k hk_lt hk_pos hk_sq fun q hq hqk ↦
      hdvd q hq (dvd_trans hqk ⟨n.minFac, hk.trans (mul_comm _ _)⟩)
    have hcop_z : IsCoprime (n.minFac : ℤ) (k : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop)
    obtain ⟨a, b, hab⟩ := hcop_z
    refine ⟨a • z₂ + b • z₁,
      hurwitz.add_mem (hurwitz.zsmul_mem hz₂_hur a) (hurwitz.zsmul_mem hz₁_hur b), ?_⟩
    calc W = (1 : ℤ) • W := (one_zsmul W).symm
      _ = (a * (n.minFac : ℤ) + b * (k : ℤ)) • W := by rw [hab]
      _ = a • ((n.minFac : ℤ) • W) + b • ((k : ℤ) • W) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = a • ((n.minFac : ℤ) • ((k : ℤ) • z₂)) + b • ((k : ℤ) • ((n.minFac : ℤ) • z₁)) := by
            congr 1
            · rw [hz₂_eq]
            · rw [hz₁_eq]
      _ = ((n.minFac : ℤ) * (k : ℤ)) • (a • z₂ + b • z₁) := by
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
            congr 1 <;> congr 1 <;> ring
      _ = (n : ℤ) • (a • z₂ + b • z₁) := by rw [← Nat.cast_mul, ← hk]

set_option maxHeartbeats 600000 in
private lemma gluing_ncard_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {i j : Fin 2} {q₁ q₂ : B2} (hq₁ : q₁ ∈ EmbPos n i) (hq₂ : q₂ ∈ EmbPos n j)
    {m n₁ n₂ : ℕ} (hsum : n₁ + 32 * n₂ = m * n) :
    {b ∈ bimod i j | nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ)}.ncard =
    {p : B2 × B2 | p.1 ∈ bimod i j ∧ p.2 ∈ bimod i j ∧
      q₁ * p.1 = p.1 * q₂ ∧ q₁ * p.2 = p.2 * tauEmb q₂ ∧
      nrd p.1 = (n₁ : ℚ) ∧ nrd p.2 = (n₂ : ℚ) ∧
      ∀ pr : ℕ, pr.Prime → pr ∣ n →
        ∃ z ∈ hurwitz, sqD (-(n : ℤ)) q₁ * (p.1 + p.2 * WAL) = (pr : ℤ) • z}.ncard := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hD_neg : -(n : ℤ) < 0 := by omega
  set v₁ := sqD (-(n : ℤ)) q₁
  set v₂ := sqD (-(n : ℤ)) q₂
  have hv₁_sq : v₁ * v₁ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := sqD_sq hq₁.1
  have hv₂_sq : v₂ * v₂ = (((-(n : ℤ) : ℤ) : ℚ) : B2) := sqD_sq hq₂.1
  have hv₁_nrd : nrd v₁ = (n : ℚ) := by have := nrd_sqD hD_neg hq₁.1; push_cast at this; linarith
  have hv₁_re : v₁.re = 0 := sqD_re hD_neg hq₁.1
  have hv₂_re : v₂.re = 0 := sqD_re hD_neg hq₂.1
  have hD_comm : ∀ x : B2, (((-(n : ℤ) : ℤ) : ℚ) : B2) * x = x * (((-(n : ℤ) : ℤ) : ℚ) : B2) := fun x ↦ by
    ext <;> simp <;> ring
  have hcomm_sq_iff : ∀ (u : B2) (q' : B2), (q₁ * u = u * q') ↔ (v₁ * u = u * sqD (-(n : ℤ)) q') := by
    intro u q'
    constructor
    · intro h
      simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, hD_comm]
    · intro h
      simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_comm] at h
      have h2 := congrArg (· + u * (((-(n : ℤ) : ℤ) : ℚ) : B2)) h
      simp only [sub_add_cancel] at h2
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
      simpa [smul_smul] using h3
  have hv₁_bPlus_comm : ∀ b : B2, v₁ * bPlus (-(n : ℤ)) q₁ q₂ b = bPlus (-(n : ℤ)) q₁ q₂ b * v₂ := by
    intro b
    simp only [bPlus, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_assoc]
    change (1 / 2 : ℚ) • (v₁ * b + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * (b * v₂)))) =
      (1 / 2 : ℚ) • (b * v₂ + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (b * (v₂ * v₂))))
    rw [← mul_assoc v₁ v₁, hv₁_sq, hv₂_sq, ← smul_eq_mul_rat_B2]
    have h1 : b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b := (hD_comm b).symm
    rw [h1, ← smul_eq_mul_rat_B2, Algebra.mul_smul_comm]
    simp only [smul_smul, one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
      one_smul, add_comm]
  have hv₁_bMinus_anti : ∀ b : B2, v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = -(bMinus (-(n : ℤ)) q₁ q₂ b * v₂) := by
    intro b
    simp only [bMinus, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
    change (1 / 2 : ℚ) • (v₁ * b - (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * (b * v₂)))) =
      -((1 / 2 : ℚ) • (b * v₂ - (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (b * (v₂ * v₂)))))
    rw [← mul_assoc v₁ v₁, hv₁_sq, hv₂_sq, ← smul_eq_mul_rat_B2]
    have h1 : b * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * b := (hD_comm b).symm
    rw [h1, ← smul_eq_mul_rat_B2, Algebra.mul_smul_comm]
    simp only [smul_smul, one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
      one_smul]
    rw [← smul_neg, neg_sub]
  have hv₁_hur : v₁ ∈ hurwitz := by
    have hq₁_hur : q₁ ∈ hurwitz := ord_le_hurwitz i hq₁.1.1
    have h2q : (2 : ℚ) • q₁ ∈ hurwitz := by
      simpa [show (2 : ℚ) • q₁ = (2 : ℤ) • q₁ by norm_cast] using hurwitz.zsmul_mem hq₁_hur 2
    have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := ⟨![-(n : ℤ), 0, 0, 0], by rw [ofCoord_hurB]; ext <;> simp⟩
    exact hurwitz.sub_mem h2q hD
  have hv₁_ord : v₁ ∈ ord i := by
    have h2q : (2 : ℚ) • q₁ ∈ ord i := by
      simpa [show (2 : ℚ) • q₁ = (2 : ℤ) • q₁ by norm_cast] using (ord i).zsmul_mem hq₁.1.1 2
    have hD : ((-(n : ℤ) : ℤ) : B2) ∈ ord i := by
      have hD_eq : ((-(n : ℤ) : ℤ) : B2) = (-(n : ℤ)) • (1 : B2) := by ext <;> simp
      rw [hD_eq]; exact
        (ord i).zsmul_mem (ord i).one_mem (-(n : ℤ))
    exact (ord i).sub_mem h2q hD
  -- Map `b ↦ (v₁ * bPlus, v₁ * bMinus * WinvAL)`!
  refine Set.ncard_congr
    (fun b _ ↦ (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b, v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)) ?_ ?_ ?_
  · rintro b ⟨hb, hnb, hnbp⟩
    have hbp_mem : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b ∈ bimod i j := by
      have h1 : (n : ℤ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) ∈ bimod i j := by
        have hD := D_smul_bPlus_mem (D := -(n : ℤ)) (by omega) hq₁.1 hq₂.1 hb
        have hneg : (n : ℤ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) =
            (-1 : ℤ) • (v₁ * (((-(n : ℤ) : ℤ) : ℚ) • bPlus (-(n : ℤ)) q₁ q₂ b)) := by
          rw [Algebra.mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
          push_cast; ring_nf
        rw [hneg]; exact bimod_zsmul_mem (-1) (ord_mul_bimod_mem hv₁_ord hD)
      -- Wait: `v₁ * bPlus = (1/2) • (v₁ * b + b * v₂)` = `q₁ * b + b * q₂ + n • b ∈ bimod i j` directly!!
      have hdirect : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b = q₁ * b + b * q₂ + (n : ℤ) • b := by
        have h2 : (2 : ℚ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) = v₁ * b + b * v₂ := by
          simp only [bPlus, Algebra.mul_smul_comm, mul_add, smul_add, smul_smul,
            mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
          have h1 : (2 : ℚ) * (1 / 2 * (1 / ((-(n : ℤ) : ℤ) : ℚ))) = 1 / ((-(n : ℤ) : ℤ) : ℚ) := by ring
          rw [h1]
          change v₁ * b + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * b * v₂)) = v₁ * b + b * v₂
          rw [← mul_assoc v₁ (v₁ * b), ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2,
            Algebra.smul_mul_assoc, smul_smul,
            one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
            one_smul]
        have h3 : v₁ * b + b * v₂ = (2 : ℚ) • (q₁ * b + b * q₂ + (n : ℤ) • b) := by
          have hD_eq : (((-(n : ℤ) : ℤ) : ℚ) : B2) * b = (-(n : ℤ)) • b := by
            ext <;> simp
          simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hD_comm, smul_add]
          ext <;> simp <;> ring
        have h4 := congrArg ((2 : ℚ)⁻¹ • ·) (h2.trans h3)
        simpa [smul_smul] using h4
      rw [hdirect]
      exact bimod_add_mem (bimod_add_mem (ord_mul_bimod_mem hq₁.1.1 hb) (bimod_mul_ord_mem hb hq₂.1.1))
        (bimod_zsmul_mem n hb)
    have hbm_mem : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL ∈ bimod i j := by
      have hn_mem : (n : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) ∈ bimod i j := by
        have hD := D_bMinus_mul_Winv_mem_bimod hn8 hq₁ hq₂ hb
        have hneg : (n : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) =
            (-1 : ℤ) • (v₁ * (((-(n : ℤ) : ℤ) : ℚ) • (bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL))) := by
          rw [Algebra.mul_smul_comm, ← mul_assoc, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
            smul_smul]
          push_cast; ring_nf
        rw [hneg]; exact bimod_zsmul_mem (-1) (ord_mul_bimod_mem hv₁_ord hD)
      have h32_mem : (32 : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) ∈ bimod i j := by
        have hdirect : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = q₁ * b - b * q₂ := by
          have h2 : (2 : ℚ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b) = v₁ * b - b * v₂ := by
            simp only [bMinus, Algebra.mul_smul_comm, mul_sub, smul_sub, smul_smul,
              mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
            have h1 : (2 : ℚ) * (1 / 2 * (1 / ((-(n : ℤ) : ℤ) : ℚ))) = 1 / ((-(n : ℤ) : ℤ) : ℚ) := by ring
            rw [h1]
            change v₁ * b - (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * b * v₂)) = v₁ * b - b * v₂
            rw [← mul_assoc v₁ (v₁ * b), ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2,
              Algebra.smul_mul_assoc, smul_smul,
              one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
              one_smul]
          have h3 : v₁ * b - b * v₂ = (2 : ℚ) • (q₁ * b - b * q₂) := by
            simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_comm]
            ext <;> simp <;> ring
          have h4 := congrArg ((2 : ℚ)⁻¹ • ·) (h2.trans h3)
          simpa [smul_smul] using h4
        have h32eq : (32 : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) =
            (q₁ * b - b * q₂) * star WAL := by
          rw [hdirect, ← Int.cast_smul_eq_zsmul ℚ, ← Algebra.mul_smul_comm]
          congr 1; ext <;> simp [WinvAL, WAL] <;> norm_num
        rw [h32eq]
        exact bimod_mul_ord_mem (bimod_sub_mem (ord_mul_bimod_mem hq₁.1.1 hb) (bimod_mul_ord_mem hb hq₂.1.1))
          (star_mem_ord (WAL_mem_ord j))
      have hcop : Nat.Coprime n 32 :=
        Nat.Coprime.pow_right 5 (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)))
      have hbez := Nat.gcd_eq_gcd_ab n 32
      rw [hcop.gcd_eq_one] at hbez
      have hlin : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL =
          (Nat.gcdA n 32 : ℤ) • ((n : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)) +
          (Nat.gcdB n 32 : ℤ) • ((32 : ℤ) • (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)) := by
        rw [smul_smul, smul_smul, ← add_smul]
        have h1 : Nat.gcdA n 32 * (n : ℤ) + Nat.gcdB n 32 * 32 = 1 := by
          have hbez' : (1 : ℤ) = (n : ℤ) * Nat.gcdA n 32 + 32 * Nat.gcdB n 32 := by exact_mod_cast hbez
          linarith
        rw [h1, one_zsmul]
      rw [hlin]
      exact bimod_add_mem (bimod_zsmul_mem _ hn_mem) (bimod_zsmul_mem _ h32_mem)
    refine ⟨hbp_mem, hbm_mem, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcomm_sq_iff]
      calc v₁ * (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b)
          = v₁ * (bPlus (-(n : ℤ)) q₁ q₂ b * v₂) := by rw [hv₁_bPlus_comm b]
        _ = (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) * v₂ := (mul_assoc _ _ _).symm
    · rw [hcomm_sq_iff]
      calc v₁ * (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL)
          = (v₁ * (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b)) * WinvAL := by simp only [mul_assoc]
        _ = (v₁ * -(bMinus (-(n : ℤ)) q₁ q₂ b * v₂)) * WinvAL := by rw [hv₁_bMinus_anti b]
        _ = (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b) * (-v₂ * WinvAL) := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b) * (WinvAL * sqD (-(n : ℤ)) (tauEmb q₂)) := by
              rw [show -v₂ * WinvAL = WinvAL * sqD (-(n : ℤ)) (tauEmb q₂) from sqD_mul_WinvAL hv₂_re]
        _ = (v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL) * sqD (-(n : ℤ)) (tauEmb q₂) := (mul_assoc _ _ _).symm
    · rw [nrd_mul_B2', hv₁_nrd, hnbp]; field_simp [hn_ne]
    · have hadd := nrd_bPlus_add_bMinus hD_neg hq₁.1 hq₂.1 b
      rw [hnb, hnbp] at hadd
      have hnbm : nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * (n₂ : ℚ) / (n : ℚ) := by
        have hsum_q : (n₁ : ℚ) + 32 * (n₂ : ℚ) = (m : ℚ) * (n : ℚ) := by exact_mod_cast hsum
        field_simp [hn_ne] at hadd ⊢; linarith
      rw [nrd_mul_B2', nrd_mul_B2', hv₁_nrd, hnbm, nrd_WinvAL]
      field_simp [hn_ne]
    · intro pr _ hprn
      obtain ⟨k, hk⟩ := hprn
      have hW_eq : v₁ * (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL * WAL) =
          (-(n : ℤ)) • b := by
        rw [mul_assoc _ WinvAL WAL, WinvAL_mul_WAL, mul_one, ← mul_add, bPlus_add_bMinus, ← mul_assoc, hv₁_sq,
          ← smul_eq_mul_rat_B2]
        ext <;> simp
      refine ⟨-(k : ℤ) • b, hurwitz.zsmul_mem (bimod_le_hurwitz i j hb) (-(k : ℤ)), ?_⟩
      rw [hW_eq, smul_smul, hk]; push_cast; ring_nf
  · intro b₁ b₂ _ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun p ↦ p.2 * WAL) heq
    dsimp only at h1 h2
    rw [mul_assoc _ WinvAL WAL, mul_assoc _ WinvAL WAL, WinvAL_mul_WAL, mul_one, mul_one] at h2
    have hsum_b : v₁ * b₁ = v₁ * b₂ := by
      calc v₁ * b₁ = v₁ * (bPlus (-(n : ℤ)) q₁ q₂ b₁ + bMinus (-(n : ℤ)) q₁ q₂ b₁) := by rw [bPlus_add_bMinus]
        _ = v₁ * bPlus (-(n : ℤ)) q₁ q₂ b₁ + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b₁ := mul_add _ _ _
        _ = v₁ * bPlus (-(n : ℤ)) q₁ q₂ b₂ + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b₂ := by rw [h1, h2]
        _ = v₁ * (bPlus (-(n : ℤ)) q₁ q₂ b₂ + bMinus (-(n : ℤ)) q₁ q₂ b₂) := (mul_add _ _ _).symm
        _ = v₁ * b₂ := by rw [bPlus_add_bMinus]
    have h3 := congrArg (v₁ * ·) hsum_b
    rw [← mul_assoc, ← mul_assoc, hv₁_sq, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h3
    have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ)⁻¹ • ·) h3
    simpa [smul_smul, hn_ne] using h4
  · rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂, hc₁, hc₂, hn₁, hn₂, hdvd⟩
    set W := v₁ * (u₁ + u₂ * WAL)
    have hW_bimod : W ∈ bimod i j :=
      ord_mul_bimod_mem hv₁_ord (bimod_add_mem hu₁ (bimod_mul_ord_mem hu₂ (WAL_mem_ord j)))
    obtain ⟨z, hz_hur, hz_eq⟩ := mem_hurwitz_div_of_dvd_primes hn_pos hn_sq
      (bimod_le_hurwitz i j hW_bimod) hdvd
    let b : B2 := -z
    have hb_bimod : b ∈ bimod i j := by
      refine mem_bimod_of_odd_zsmul (m := (n : ℤ)) ⟨n / 2, by omega⟩ (hurwitz.neg_mem hz_hur) ?_
      rw [smul_neg, ← hz_eq]
      simpa using bimod_zsmul_mem (-1) hW_bimod
    have hv₁b : v₁ * b = u₁ + u₂ * WAL := by
      have h1 : (n : ℤ) • (v₁ * b) = (n : ℤ) • (u₁ + u₂ * WAL) := by
        calc (n : ℤ) • (v₁ * b) = v₁ * ((n : ℤ) • (-z)) := (Algebra.mul_smul_comm _ _ _).symm
          _ = v₁ * (-W) := by rw [smul_neg, ← hz_eq]
          _ = -(v₁ * (v₁ * (u₁ + u₂ * WAL))) := by rw [mul_neg]
          _ = -((v₁ * v₁) * (u₁ + u₂ * WAL)) := by rw [mul_assoc]
          _ = -(((-(n : ℤ) : ℤ) : ℚ) • (u₁ + u₂ * WAL)) := by rw [hv₁_sq, ← smul_eq_mul_rat_B2]
          _ = (n : ℤ) • (u₁ + u₂ * WAL) := by
                rw [← Int.cast_smul_eq_zsmul ℚ, ← _root_.neg_smul]; congr 1; push_cast; ring
      have h2 : (n : ℚ) • (v₁ * b) = (n : ℚ) • (u₁ + u₂ * WAL) := by
        simpa [← Int.cast_smul_eq_zsmul ℚ] using h1
      have h3 := congrArg ((n : ℚ)⁻¹ • ·) h2
      simpa [smul_smul, hn_ne] using h3
    have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := (hcomm_sq_iff u₁ q₂).mp hc₁
    have hv₁u₂ : v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂ := by
      have h1 : v₁ * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb q₂) := (hcomm_sq_iff u₂ (tauEmb q₂)).mp hc₂
      have h2 : sqD (-(n : ℤ)) (tauEmb q₂) * WAL = -WAL * v₂ := sqD_tauEmb_mul_WAL hv₂_re
      calc v₁ * (u₂ * WAL) = (v₁ * u₂) * WAL := (mul_assoc _ _ _).symm
        _ = u₂ * (sqD (-(n : ℤ)) (tauEmb q₂) * WAL) := by rw [h1, mul_assoc]
        _ = -(u₂ * WAL) * v₂ := by rw [h2]; simp only [mul_neg, neg_mul, mul_assoc]
    have hbp_eq : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b = u₁ := by
      have h2 : (2 : ℚ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) = (2 : ℚ) • u₁ := by
        have hl : (2 : ℚ) • (v₁ * bPlus (-(n : ℤ)) q₁ q₂ b) = v₁ * b + b * v₂ := by
          simp only [bPlus, Algebra.mul_smul_comm, mul_add, smul_add, smul_smul,
            mul_one_div_cancel (two_ne_zero : (2 : ℚ) ≠ 0), one_smul]
          have h1 : (2 : ℚ) * (1 / 2 * (1 / ((-(n : ℤ) : ℤ) : ℚ))) = 1 / ((-(n : ℤ) : ℤ) : ℚ) := by ring
          rw [h1]
          change v₁ * b + (1 / ((-(n : ℤ) : ℤ) : ℚ)) • (v₁ * (v₁ * b * v₂)) = v₁ * b + b * v₂
          rw [← mul_assoc v₁ (v₁ * b), ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2,
            Algebra.smul_mul_assoc, smul_smul,
            one_div_mul_cancel (by exact_mod_cast (by omega : -(n : ℤ) ≠ 0) : ((-(n : ℤ) : ℤ) : ℚ) ≠ 0),
            one_smul]
        have hbv₂ : b * v₂ = u₁ - u₂ * WAL := by
          have h1 : v₁ * (b * v₂) = v₁ * (u₁ - u₂ * WAL) := by
            have hanti : (u₂ * WAL) * v₂ = -(v₁ * (u₂ * WAL)) := by
              rw [hv₁u₂]; simp only [neg_mul, neg_neg]
            calc v₁ * (b * v₂) = (v₁ * b) * v₂ := (mul_assoc _ _ _).symm
              _ = (u₁ + u₂ * WAL) * v₂ := by rw [hv₁b]
              _ = u₁ * v₂ + (u₂ * WAL) * v₂ := add_mul _ _ _
              _ = v₁ * u₁ - v₁ * (u₂ * WAL) := by rw [← hv₁u₁, hanti, sub_eq_add_neg]
              _ = v₁ * (u₁ - u₂ * WAL) := (mul_sub _ _ _).symm
          have h3 := congrArg (v₁ * ·) h1
          rw [← mul_assoc v₁ v₁, ← mul_assoc v₁ v₁, hv₁_sq, ← smul_eq_mul_rat_B2, ← smul_eq_mul_rat_B2] at h3
          have h4 := congrArg (((-(n : ℤ) : ℤ) : ℚ)⁻¹ • ·) h3
          simpa [smul_smul, hn_ne] using h4
        rw [hl, hv₁b, hbv₂]; ext <;> simp <;> ring
      have h3 := congrArg ((2 : ℚ)⁻¹ • ·) h2
      simpa [smul_smul] using h3
    have hbm_eq : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b * WinvAL = u₂ := by
      have h1 : v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = u₂ * WAL := by
        have hsum_v : v₁ * bPlus (-(n : ℤ)) q₁ q₂ b + v₁ * bMinus (-(n : ℤ)) q₁ q₂ b = u₁ + u₂ * WAL := by
          rw [← mul_add, bPlus_add_bMinus, hv₁b]
        rw [hbp_eq] at hsum_v
        exact add_left_cancel hsum_v
      rw [h1, mul_assoc, WAL_mul_WinvAL, mul_one]
    have hnbp : nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ) := by
      have h1 := congrArg nrd hbp_eq
      rw [nrd_mul_B2', hv₁_nrd, hn₁] at h1
      field_simp [hn_ne]; linarith
    have hnbm : nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * (n₂ : ℚ) / (n : ℚ) := by
      have h1 := congrArg nrd hbm_eq
      rw [nrd_mul_B2', nrd_mul_B2', hv₁_nrd, nrd_WinvAL, hn₂] at h1
      field_simp [hn_ne] at h1 ⊢; linarith
    have hnb : nrd b = (m : ℚ) := by
      have hadd := nrd_bPlus_add_bMinus hD_neg hq₁.1 hq₂.1 b
      rw [hnbp, hnbm] at hadd
      have hsum_q : (n₁ : ℚ) + 32 * (n₂ : ℚ) = (m : ℚ) * (n : ℚ) := by exact_mod_cast hsum
      have hdiv : (n₁ : ℚ) / (n : ℚ) + 32 * (n₂ : ℚ) / (n : ℚ) = (m : ℚ) := by
        field_simp [hn_ne]; linarith
      linarith
    exact ⟨b, ⟨hb_bimod, hnb, hnbp⟩, Prod.ext hbp_eq hbm_eq⟩

set_option maxHeartbeats 600000 in
private lemma ramified_rep_of_embPos {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))] {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (𝔭 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))))
    (h𝔭_prime : 𝔭.1.IsPrime) (h𝔭_norm : Ideal.absNorm 𝔭.1 = p)
    (h𝔭_sq : 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))})
    (x : X n) :
    let x' := clKAct hn_sq hn8 (ClassGroup.mk0 𝔭) x
    ∃ z ∈ bimod x.out.1 x'.out.1,
      nrd z = (p : ℚ) ∧
      x.out.2.1 * z = z * x'.out.2.1 ∧
      (∀ w, w ∈ J_of_ideal x.out.2.1 x.out.2.2.1 𝔭.1 ↔ ∃ c ∈ hurwitz, w = z * c) ∧
      (∃ t ∈ hurwitz, sqD (-(n : ℤ)) x.out.2.1 = z * t) := by
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  have hp_odd : Odd (Ideal.absNorm 𝔭.1) := by
    rw [h𝔭_norm]
    have hp2 : p ≠ 2 := by rintro rfl; omega
    exact hp.odd_of_ne_two hp2
  set i := x.out.1
  set q := x.out.2.1
  have hq : q ∈ EmbPos n i := x.out.2.2
  set x' := clKAct hn_sq hn8 (ClassGroup.mk0 𝔭) x
  obtain ⟨j₀, y₀, hy₀_bimod, ⟨m₀, hny₀⟩, hJ₀_hur, hJ₀_ord, hord₀⟩ :=
    ideal_bimod_rep hn_sq hn8 hq.1 𝔭 hp_odd
  have hny₀_eq : nrd y₀ = (Ideal.absNorm 𝔭.1 : ℚ) :=
    nrd_ideal_bimod_rep hn_sq hn8 hq.1 𝔭 hp_odd hJ₀_hur
  have hny₀_p : nrd y₀ = (p : ℚ) := by rw [hny₀_eq, h𝔭_norm]
  have hny₀_pos : 0 < nrd y₀ := by rw [hny₀_p]; exact Nat.cast_pos.mpr hp.pos
  set q' := (nrd y₀)⁻¹ • (star y₀ * q * y₀)
  have hconj_mem : q' ∈ EmbPos n j₀ := by
    obtain ⟨αq, hαq⟩ := embNeg_mem_range_int hn_sq hn8 hq.1
    exact embPos_conj_of_bimod hn8 hy₀_bimod ⟨m₀, hny₀⟩ hq (by rw [← hαq]; exact hord₀ αq)
  have hact_eq : Quotient.mk (EmbPosEquiv n) ⟨j₀, q', hconj_mem⟩ = x' := by
    have hx_eq : Quotient.mk (EmbPosEquiv n) ⟨i, q, hq⟩ = x := Quotient.out_eq x
    rw [show x' = clKAct hn_sq hn8 (ClassGroup.mk0 𝔭) x from rfl, ← hx_eq]
    exact (clKAct_eq_of_rep hn_sq hn8 (ClassGroup.mk0 𝔭) hq 𝔭 rfl hp_odd ⟨m₀, hny₀⟩ hJ₀_ord hconj_mem).symm
  have hx'_eq : Quotient.mk (EmbPosEquiv n) ⟨x'.out.1, x'.out.2.1, x'.out.2.2⟩ = x' := Quotient.out_eq x'
  obtain ⟨hj_eq, u₀, hu₀_ord, hnu₀, hu₀_conj⟩ := Quotient.exact (hact_eq.trans hx'_eq.symm)
  dsimp only at hj_eq hu₀_conj
  let z : B2 := y₀ * star u₀
  have hz_bimod : z ∈ bimod i x'.out.1 := by
    rw [← hj_eq]; exact bimod_mul_ord_mem hy₀_bimod (star_mem_ord hu₀_ord)
  have hnz : nrd z = (p : ℚ) := by rw [nrd_mul_B2', nrd_star_B2, hny₀_p, hnu₀, mul_one]
  have hqz : q * z = z * x'.out.2.1 := by
    have h1 : star z * q * z = nrd z • x'.out.2.1 := by
      have hsu : star (star u₀) = u₀ := star_star u₀
      have hq'eq : nrd y₀ • q' = star y₀ * q * y₀ := by
        simp only [q', smul_smul, mul_inv_cancel₀ hny₀_pos.ne', one_smul]
      calc star z * q * z = (u₀ * star y₀) * q * (y₀ * star u₀) := by simp [z, star_mul, hsu]
        _ = u₀ * (star y₀ * q * y₀) * star u₀ := by simp only [mul_assoc]
        _ = u₀ * (nrd y₀ • q') * star u₀ := by rw [hq'eq]
        _ = nrd y₀ • (u₀ * q' * star u₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = nrd z • x'.out.2.1 := by rw [hu₀_conj, hnz, hny₀_p]
    have hz_sz : z * star z = ((nrd z : ℚ) : B2) := mul_star_eq_nrd z
    have h2 := congrArg (z * ·) h1
    rw [← mul_assoc z, ← mul_assoc z, hz_sz, ← smul_eq_mul_rat_B2,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm] at h2
    have h3 := congrArg ((nrd z)⁻¹ • ·) h2
    simpa [smul_smul, show nrd z ≠ 0 by rw [hnz]; exact Nat.cast_ne_zero.mpr hp.ne_zero, mul_assoc] using h3
  have hJ_hur : ∀ w, w ∈ J_of_ideal q hq.1 𝔭.1 ↔ ∃ c ∈ hurwitz, w = z * c := by
    intro w
    rw [hJ₀_hur w]
    have hu₀_hur : u₀ ∈ hurwitz := ord_le_hurwitz j₀ hu₀_ord
    have hsu : star u₀ * u₀ = 1 := by rw [star_mul_self_eq_nrd, hnu₀]; simp
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨u₀ * c, hurwitz.mul_mem hu₀_hur hc, by
        calc y₀ * c = y₀ * ((star u₀ * u₀) * c) := by rw [hsu, one_mul]
          _ = z * (u₀ * c) := by simp only [z, mul_assoc]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨star u₀ * c, hurwitz.mul_mem (star_mem_hurwitz hu₀_hur) hc, by simp only [z, mul_assoc]⟩
  have hv_mem : ∃ t ∈ hurwitz, sqD (-(n : ℤ)) q = z * t := by
    rw [← hJ_hur]
    have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : K) := by
      rw [isIntegral_quadratic_iff hn_sq hn8]
      refine ⟨-1, 2, ?_⟩
      have h1w : (1 + (QuadraticAlgebra.omega : K)) / 2 = ⟨1 / 2, 1 / 2⟩ := by
        rw [div_eq_iff (two_ne_zero : (2 : K) ≠ 0), mul_two]
        dsimp only [K]
        ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> norm_num
      rw [h1w]
      ext <;> simp [two_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg
        ] <;> norm_num
    let ωK : 𝓞 K := ⟨QuadraticAlgebra.omega, hω_int⟩
    have hω_mem : ωK ∈ 𝔭.1 := by
      have hω_sq : ωK * ωK = -(n : 𝓞 K) := by
        apply Subtype.ext; change (QuadraticAlgebra.omega : K) * QuadraticAlgebra.omega = -(n : K)
        dsimp only [K]
        ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
        have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
        exact this (Ideal.subset_span rfl)
      have hsq_mem : ωK * ωK ∈ 𝔭.1 := by
        rw [hω_sq]
        obtain ⟨k, hk⟩ := hpn
        have : -((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (-(k : 𝓞 K)) := by
          have hnk : ((n : ℕ) : 𝓞 K) = (p : 𝓞 K) * (k : 𝓞 K) := by exact_mod_cast hk
          rw [hnk]; ring
        rw [this]; exact 𝔭.1.mul_mem_right _ hp_mem
      rcases h𝔭_prime.mem_or_mem hsq_mem with h | h <;> exact h
    have hφω : embNeg n q (sqD_sq hq.1) (ωK : K) = sqD (-(n : ℤ)) q := by
      change ((((QuadraticAlgebra.omega : K).re : ℚ) : B2) +
        (QuadraticAlgebra.omega : K).im • sqD (-(n : ℤ)) q) = _
      simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    rw [← hφω]
    exact (mem_ideal_iff_embNeg_mem_J hn_sq hn8 hq.1 𝔭 ωK).mpr hω_mem
  exact ⟨z, hz_bimod, hnz, hqz, hJ_hur, hv_mem⟩

set_option maxHeartbeats 1200000 in
open Classical in
private lemma interior_sum_eq_classPairs {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs]
    [Fact (¬ IsSquare (-(n : ℤ) : ℚ))]
    (x₀ : X n) {m n₁ : ℕ} (_hm : 0 < m)
    (hn₁ : n₁ ∈ (Finset.Icc 1 (m * n - 1)).filter (fun n₁ ↦ 32 ∣ m * n - n₁)) :
    letI : Finite (X n) := X_finite hn8
    letI : Fintype (X n) := Fintype.ofFinite (X n)
    let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
    let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
    let n₂ := (m * n - n₁) / 32
    let T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
    (2 / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2) *
      ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
          if IsSquare (C₁ * C₂ * C_W⁻¹) then
            (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)
          else 0 := by
  classical
  let : Finite (X n) := X_finite hn8
  let : Fintype (X n) := Fintype.ofFinite (X n)
  let K := QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0
  let C_W := (clK_equiv_X hn_sq hn8 x₀).symm (tauX n x₀)
  set n₂ := (m * n - n₁) / 32
  set T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
  set S_notT := primeDiscrsOf hD_fund \ T
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  have hn_pos : 0 < n := by omega
  have hD_neg : -(n : ℤ) < 0 := by omega
  have hn₁_pos : 0 < n₁ := by omega
  have hsum : n₁ + 32 * n₂ = m * n := by
    have hmul : 32 * n₂ = m * n - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  have hn₂_pos : 0 < n₂ := by
    by_contra h0; push Not at h0; have : n₂ = 0 := by omega
    rw [this, mul_zero, add_zero] at hsum; omega
  let eX := clK_equiv_X hn_sq hn8 x₀
  set wK : ℕ := Nat.card (𝓞 K)ˣ
  have hwK_pos : 0 < wK := by rw [show wK = if n = 3 then 6 else 2 from card_units_OK hn_sq hn8]; split_ifs <;> omega
  have hwK_ne : (wK : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  -- Reindex `(x₁, x₂)` by `(A, B) ∈ Cl(K) × Cl(K)` and group by `(C₁, C₂) = (B * A⁻¹, B⁻¹ * C_W * A⁻¹)`!
  have hreindex : ∑ x₁ : X n, ∑ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 |
          nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        ∑ p ∈ (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
            (fun p ↦ p.2 * p.1⁻¹ = C₁ ∧ p.2⁻¹ * C_W * p.1⁻¹ = C₂),
          ({b ∈ bimod (eX p.1).out.1 (eX p.2).out.1 |
            nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) (eX p.1).out.2.1 (eX p.2).out.2.1 b) =
              (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) := by
    rw [← Equiv.sum_comp eX]
    simp_rw [← Equiv.sum_comp eX]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦ (p.2 * p.1⁻¹, p.2⁻¹ * C_W * p.1⁻¹))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    congr 1
  dsimp only
  rw [hreindex, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  set Fiber := (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
    (fun p ↦ p.2 * p.1⁻¹ = C₁ ∧ p.2⁻¹ * C_W * p.1⁻¹ = C₂)
  by_cases hsq : IsSquare (C₁ * C₂ * C_W⁻¹)
  · rw [ite_eq_left hsq]
    obtain ⟨r, hr⟩ := hsq
    let A₀ : ClassGroup (𝓞 K) := r⁻¹
    let B₀ : ClassGroup (𝓞 K) := C₁ * r⁻¹
    have hB₀A₀ : B₀ * A₀⁻¹ = C₁ := by simp [A₀, B₀]
    have hB₀CW : B₀⁻¹ * C_W * A₀⁻¹ = C₂ := by
      have h1 : r * r = C₁ * C₂ * C_W⁻¹ := hr.symm
      calc B₀⁻¹ * C_W * A₀⁻¹ = C₁⁻¹ * (r * r) * C_W := by
            simp only [A₀, B₀, mul_inv_rev, inv_inv, mul_assoc, mul_comm]
        _ = C₁⁻¹ * (C₁ * C₂ * C_W⁻¹) * C_W := by rw [h1]
        _ = C₂ := by
            simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    set G2 := (Finset.univ : Finset (ClassGroup (𝓞 K))).filter (fun g ↦ g * g = 1)
    have hFiber_eq : Fiber = G2.image (fun g ↦ (g * A₀, g * B₀)) := by
      ext ⟨A, B⟩
      simp only [Fiber, G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨A * A₀⁻¹, ?_, ?_⟩
        · have hB : B = C₁ * A := by rw [← h1]; simp only [mul_assoc, inv_mul_cancel, mul_one]
          have hA2 : A * A = A₀ * A₀ := by
            have h3 : B⁻¹ * C_W * A⁻¹ = B₀⁻¹ * C_W * A₀⁻¹ := h2.trans hB₀CW.symm
            rw [hB] at h3
            have hB0 : B₀ = C₁ * A₀ := by rw [← hB₀A₀]; simp only [mul_assoc, inv_mul_cancel, mul_one]
            rw [hB0] at h3
            have h4 : (A * A)⁻¹ = (A₀ * A₀)⁻¹ := by
              calc (A * A)⁻¹ = C₁ * C_W⁻¹ * ((C₁ * A)⁻¹ * C_W * A⁻¹) := by
                    simp [mul_assoc, mul_left_comm, mul_comm]
                _ = C₁ * C_W⁻¹ * ((C₁ * A₀)⁻¹ * C_W * A₀⁻¹) := by rw [h3]
                _ = (A₀ * A₀)⁻¹ := by
                    simp [mul_assoc, mul_left_comm, mul_comm]
            exact inv_injective h4
          calc (A * A₀⁻¹) * (A * A₀⁻¹) = (A * A) * (A₀ * A₀)⁻¹ := by
                simp [mul_assoc, mul_left_comm, mul_comm]
            _ = (A₀ * A₀) * (A₀ * A₀)⁻¹ := by rw [hA2]
            _ = 1 := mul_inv_cancel _
        · ext
          · simp [mul_assoc]
          · dsimp only
            calc A * A₀⁻¹ * B₀ = A * (B₀ * A₀⁻¹) := by simp [mul_left_comm, mul_comm]
              _ = A * C₁ := by rw [hB₀A₀]
              _ = B := by rw [← h1]; simp 
      · rintro ⟨g, hg, hAB⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAB
        constructor
        · calc g * B₀ * (g * A₀)⁻¹ = (g * B₀) * (g⁻¹ * A₀⁻¹) := by rw [mul_inv_rev, mul_comm A₀⁻¹]
            _ = (g * g⁻¹) * (B₀ * A₀⁻¹) := mul_mul_mul_comm g B₀ g⁻¹ A₀⁻¹
            _ = C₁ := by rw [mul_inv_cancel, one_mul, hB₀A₀]
        · calc (g * B₀)⁻¹ * C_W * (g * A₀)⁻¹ = (g * g)⁻¹ * (B₀⁻¹ * C_W * A₀⁻¹) := by
                simp [mul_assoc, mul_left_comm, mul_comm]
            _ = 1⁻¹ * C₂ := by rw [hg, hB₀CW]
            _ = C₂ := by simp
    have hinj_G2 : Set.InjOn (fun g : ClassGroup (𝓞 K) ↦ (g * A₀, g * B₀)) (G2 : Set (ClassGroup (𝓞 K))) := by
      intro g₁ _ g₂ _ h
      exact mul_right_cancel (Prod.mk.inj h).1
    rw [hFiber_eq, Finset.sum_image hinj_G2]
    -- Rewrite each fiber term using `gluing_ncard_eq`!
    let Uset : ClassGroup (𝓞 K) → Set (B2 × B2) := fun g ↦
      let x₁ := eX (g * A₀)
      let x₂ := eX (g * B₀)
      {p : B2 × B2 | p.1 ∈ bimod x₁.out.1 x₂.out.1 ∧ p.2 ∈ bimod x₁.out.1 x₂.out.1 ∧
        x₁.out.2.1 * p.1 = p.1 * x₂.out.2.1 ∧ x₁.out.2.1 * p.2 = p.2 * tauEmb x₂.out.2.1 ∧
        nrd p.1 = (n₁ : ℚ) ∧ nrd p.2 = (n₂ : ℚ)}
    let GlueSet : ClassGroup (𝓞 K) → Set (B2 × B2) := fun g ↦
      let x₁ := eX (g * A₀)
      {p ∈ Uset g | ∀ pr : ℕ, pr.Prime → pr ∣ n →
        ∃ z ∈ hurwitz, sqD (-(n : ℤ)) x₁.out.2.1 * (p.1 + p.2 * WAL) = (pr : ℤ) • z}
    have hglue_rw : ∀ g ∈ G2,
        ({b ∈ bimod (eX (g * A₀)).out.1 (eX (g * B₀)).out.1 |
          nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) (eX (g * A₀)).out.2.1 (eX (g * B₀)).out.2.1 b) =
            (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
        ((GlueSet g).ncard : ℂ) := by
      intro g _
      have hnat := gluing_ncard_eq hn_sq hn8 (eX (g * A₀)).out.2.2 (eX (g * B₀)).out.2.2 hsum
      have hset_eq : {p : B2 × B2 | p.1 ∈ bimod (eX (g * A₀)).out.1 (eX (g * B₀)).out.1 ∧
          p.2 ∈ bimod (eX (g * A₀)).out.1 (eX (g * B₀)).out.1 ∧
          (eX (g * A₀)).out.2.1 * p.1 = p.1 * (eX (g * B₀)).out.2.1 ∧
          (eX (g * A₀)).out.2.1 * p.2 = p.2 * tauEmb (eX (g * B₀)).out.2.1 ∧
          nrd p.1 = (n₁ : ℚ) ∧ nrd p.2 = (n₂ : ℚ) ∧
          ∀ pr : ℕ, pr.Prime → pr ∣ n →
            ∃ z ∈ hurwitz, sqD (-(n : ℤ)) (eX (g * A₀)).out.2.1 * (p.1 + p.2 * WAL) = (pr : ℤ) • z} =
          GlueSet g := by
        ext ⟨u₁, u₂⟩; simp [GlueSet, Uset]; tauto
      rw [hset_eq] at hnat
      exact_mod_cast hnat
    rw [Finset.sum_congr rfl hglue_rw]
    -- Show `Uset g` is finite and has cardinality `wK^2 * c(C₁, n₁) * c(C₂, n₂)`!
    have hU_card : ∀ g ∈ G2, (Uset g).Finite ∧
        (Uset g).ncard = wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂ := by
      intro g hg
      set x₁ := eX (g * A₀)
      set x₂ := eX (g * B₀)
      have hU_prod : Uset g =
          {u₁ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₁ = (n₁ : ℚ) ∧ x₁.out.2.1 * u₁ = u₁ * x₂.out.2.1} ×ˢ
          {u₂ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₂ = (n₂ : ℚ) ∧ x₁.out.2.1 * u₂ = u₂ * tauEmb x₂.out.2.1} := by
        ext ⟨u₁, u₂⟩; simp [Uset]; tauto
      have hfin1 : {u₁ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₁ = (n₁ : ℚ) ∧ x₁.out.2.1 * u₁ = u₁ * x₂.out.2.1}.Finite :=
        (bimod_shell_finite x₁.out.1 x₂.out.1 n₁).subset fun u hu ↦ ⟨hu.1, hu.2.1⟩
      have hfin2 : {u₂ ∈ bimod x₁.out.1 x₂.out.1 | nrd u₂ = (n₂ : ℚ) ∧ x₁.out.2.1 * u₂ = u₂ * tauEmb x₂.out.2.1}.Finite :=
        (bimod_shell_finite x₁.out.1 x₂.out.1 n₂).subset fun u hu ↦ ⟨hu.1, hu.2.1⟩
      refine ⟨hU_prod ▸ hfin1.prod hfin2, ?_⟩
      rw [hU_prod, Set.ncard_prod]
      have hact1 : clKAct hn_sq hn8 C₁ x₁ = x₂ := by
        show clKAct hn_sq hn8 C₁ (clKAct hn_sq hn8 (g * A₀) x₀) = clKAct hn_sq hn8 (g * B₀) x₀
        rw [← clKAct_mul, ← hB₀A₀]; congr 1
        simp [mul_assoc, mul_left_comm, mul_comm]
      have hact2 : clKAct hn_sq hn8 C₂ x₁ = tauX n x₂ := by
        show clKAct hn_sq hn8 C₂ (clKAct hn_sq hn8 (g * A₀) x₀) = tauX n (clKAct hn_sq hn8 (g * B₀) x₀)
        rw [← clKAct_mul, tauX_clKAct]
        have htau0 : tauX n x₀ = clKAct hn_sq hn8 C_W x₀ := (clK_equiv_X hn_sq hn8 x₀).apply_symm_apply _ |>.symm
        rw [htau0, ← clKAct_mul]
        congr 1
        have hg2 : g * g = 1 := (Finset.mem_filter.mp hg).2
        have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_left hg2).symm
        calc C₂ * (g * A₀) = (B₀⁻¹ * C_W * A₀⁻¹) * (g * A₀) := by rw [← hB₀CW]
          _ = (g * B₀⁻¹ * C_W) * (A₀⁻¹ * A₀) := by ac_rfl
          _ = (g * B₀)⁻¹ * C_W := by rw [inv_mul_cancel, mul_one, mul_inv_rev g B₀, hg_inv]; ac_rfl
      have hx1_out : Quotient.mk (EmbPosEquiv n) x₁.out = x₁ := Quotient.out_eq x₁
      have hx2_out : Quotient.mk (EmbPosEquiv n) x₂.out = x₂ := Quotient.out_eq x₂
      have hc1 := card_intertwining_eq hn_sq hn8 x₁.out.2.2 x₂.out.2.2 C₁
        (by rwa [hx1_out, hx2_out]) hn₁_pos
      have htau_q : Quotient.mk (EmbPosEquiv n) ⟨x₂.out.1, tauEmb x₂.out.2.1, tauEmb_mem_EmbPos x₂.out.2.2⟩ =
          tauX n x₂ := by
        conv_rhs => rw [← hx2_out]
        rfl
      have hc2 := card_intertwining_eq hn_sq hn8 x₁.out.2.2 (tauEmb_mem_EmbPos x₂.out.2.2) C₂
        (by rw [hx1_out, htau_q]; exact hact2) hn₂_pos
      rw [hc1, hc2]; ring
    -- Build the finite total type `All := Σ g : ↥G2, ↥(Uset g.1)` and the sign pattern `sig : All → (↥S_notT → Bool)`!
    let All := Σ g : ↥G2, ↥(Uset g.1)
    have : ∀ g : ↥G2, Finite ↥(Uset g.1) := fun g ↦ (hU_card g.1 g.2).1.to_subtype
    have : Finite All := inferInstance
    let : Fintype All := Fintype.ofFinite All
    -- For each `P ∈ S_notT`, extract the unique sign `ε ∈ Bool` from `interior_gluing_p_not_dvd_n1`!
    have hsig_uniq : ∀ (a : All) (P : ↥S_notT),
        ∃! ε : Bool, ∃ z ∈ hurwitz,
          sqD (-(n : ℤ)) (eX (a.1.1 * A₀)).out.2.1 *
            (a.2.1.1 + (if ε then (1 : ℤ) else -1) • (a.2.1.2 * WAL)) =
            ((primeOfPrimeDiscr P.1 : ℕ) : ℤ) • z := by
      intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨P, hP_sdiff⟩
      have hP : P ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP_sdiff).1
      have hP_notT : P ∉ T := (Finset.mem_sdiff.mp hP_sdiff).2
      obtain ⟨hp_prime, _, _, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
      have hp_ndvd : ¬ primeOfPrimeDiscr P ∣ n₁ := fun h ↦ hP_notT (Finset.mem_filter.mpr ⟨hP, h⟩)
      exact interior_gluing_p_not_dvd_n1 hn_sq hn8 (eX (g * A₀)).out.2.2 (eX (g * B₀)).out.2.2
        hp_prime hp_dvd_n hu₁ hu₂ hc₁ hc₂ hn₁' hn₂' hsum hp_ndvd
    let sig : All → (↥S_notT → Bool) := fun a P ↦ (hsig_uniq a P).choose
    have hsig_spec : ∀ (a : All) (P : ↥S_notT),
        ∃ z ∈ hurwitz,
          sqD (-(n : ℤ)) (eX (a.1.1 * A₀)).out.2.1 *
            (a.2.1.1 + (if sig a P then (1 : ℤ) else -1) • (a.2.1.2 * WAL)) =
            ((primeOfPrimeDiscr P.1 : ℕ) : ℤ) • z :=
      fun a P ↦ (hsig_uniq a P).choose_spec.1
    have hsig_eq : ∀ (a : All) (P : ↥S_notT) (ε : Bool),
        (∃ z ∈ hurwitz,
          sqD (-(n : ℤ)) (eX (a.1.1 * A₀)).out.2.1 *
            (a.2.1.1 + (if ε then (1 : ℤ) else -1) • (a.2.1.2 * WAL)) =
            ((primeOfPrimeDiscr P.1 : ℕ) : ℤ) • z) →
        sig a P = ε :=
      fun a P ε hε ↦ ((hsig_uniq a P).choose_spec.2 ε hε).symm
    -- Show `∑ g ∈ G2, (GlueSet g).ncard = #{a : All | sig a = fun _ ↦ true}`!
    have hglue_iff : ∀ a : All, a.2.1 ∈ GlueSet a.1.1 ↔ sig a = fun _ ↦ true := by
      intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩
      constructor
      · intro hgl
        funext ⟨P, hP_sdiff⟩
        have hP : P ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP_sdiff).1
        obtain ⟨hp_prime, _, _, hp_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
        refine hsig_eq _ _ true ?_
        simpa using hgl.2 (primeOfPrimeDiscr P) hp_prime hp_dvd_n
      · intro htrue
        refine ⟨hu, fun pr hpr hprn ↦ ?_⟩
        by_cases hpr1 : pr ∣ n₁
        · -- `pr ∣ n₁` ⇒ `pr ∣ n₂` as well, so `interior_gluing_p_dvd_n1` handles both terms!
          have hpr2 : pr ∣ n₂ := by
            have h1 : pr ∣ 32 * n₂ := by
              have hmn : pr ∣ m * n := dvd_mul_of_dvd_right hprn m
              rw [← hsum] at hmn
              exact (Nat.dvd_add_right hpr1).mp hmn
            have hpr_odd : pr ≠ 2 := by rintro rfl; omega
            have hcop32 : Nat.Coprime pr 32 :=
              Nat.Coprime.pow_right 5 ((Nat.coprime_primes hpr Nat.prime_two).mpr hpr_odd)
            exact hcop32.dvd_of_dvd_mul_left h1
          obtain ⟨z₁, hz₁_hur, hz₁_eq⟩ := interior_gluing_p_dvd_n1 hn_sq hn8
            (eX (g * A₀)).out.2.2 (eX (g * B₀)).out.2.2 hpr hprn hu.1 hu.2.2.1 hu.2.2.2.2.1 hpr1
          obtain ⟨z₂, hz₂_hur, hz₂_eq⟩ := interior_gluing_p_dvd_n1 hn_sq hn8
            (eX (g * A₀)).out.2.2 (tauEmb_mem_EmbPos (eX (g * B₀)).out.2.2) hpr hprn
            hu.2.1 hu.2.2.2.1 hu.2.2.2.2.2 hpr2
          refine ⟨z₁ + z₂ * WAL,
            hurwitz.add_mem hz₁_hur (hurwitz.mul_mem hz₂_hur (ord_le_hurwitz 0 (WAL_mem_ord 0))), ?_⟩
          rw [mul_add, ← mul_assoc, hz₁_eq, hz₂_eq, Algebra.smul_mul_assoc, smul_add]
        · -- `¬ pr ∣ n₁`: find `P ∈ S_notT` with `primeOfPrimeDiscr P = pr`!
          have hP_ex : ∃ P ∈ primeDiscrsOf hD_fund, primeOfPrimeDiscr P = pr := by
            have hpr_dvd_D : (pr : ℤ) ∣ ∏ P ∈ primeDiscrsOf hD_fund, P := by
              rw [primeDiscrsOf_prod hD_fund]; exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hprn)
            have hpr_z : Prime (pr : ℤ) := Nat.prime_iff_prime_int.mp hpr
            have hfin_dvd : ∀ s : Finset ℤ, (pr : ℤ) ∣ ∏ P ∈ s, P → ∃ P ∈ s, (pr : ℤ) ∣ P := by
              intro s
              induction s using Finset.induction with
              | empty =>
                intro h; simp at h
                exact absurd (Int.natCast_dvd_natCast.mp h) hpr.not_dvd_one
              | @insert a s ha ih =>
                intro h; rw [Finset.prod_insert ha] at h
                rcases hpr_z.dvd_or_dvd h with h1 | h2
                · exact ⟨a, Finset.mem_insert_self a s, h1⟩
                · obtain ⟨P, hP, hprP⟩ := ih h2; exact ⟨P, Finset.mem_insert_of_mem hP, hprP⟩
            obtain ⟨P, hP, hprP⟩ := hfin_dvd _ hpr_dvd_D
            obtain ⟨hq_prime, _, hP_natAbs, _⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP
            have hdvd_nat : pr ∣ primeOfPrimeDiscr P := by
              rw [← hP_natAbs]; exact Int.natCast_dvd.mp hprP
            have heq : pr = primeOfPrimeDiscr P := (Nat.dvd_prime hq_prime).mp hdvd_nat |>.resolve_left hpr.ne_one
            exact ⟨P, hP, heq.symm⟩
          obtain ⟨P, hP, hP_eq⟩ := hP_ex
          have hP_sdiff : P ∈ S_notT := Finset.mem_sdiff.mpr ⟨hP, fun hT ↦ hpr1 (hP_eq ▸ (Finset.mem_filter.mp hT).2)⟩
          have hspec := hsig_spec ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩ ⟨P, hP_sdiff⟩
          have hval : sig ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩ ⟨P, hP_sdiff⟩ = true := congrFun htrue ⟨P, hP_sdiff⟩
          rw [hval, hP_eq] at hspec
          simpa using hspec
    have hsum_glue_eq : ∑ g ∈ G2, (GlueSet g).ncard =
        (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have h1 : ∀ g : ↥G2, (GlueSet g.1).ncard =
          (Finset.univ.filter (fun a : All ↦ a.1 = g ∧ sig a = fun _ ↦ true)).card := by
        intro g
        have hfin_gl : (GlueSet g.1).Finite := (hU_card g.1 g.2).1.subset fun _ h ↦ h.1
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr
          (fun p hp ↦ (⟨g, ⟨p, hp.1⟩⟩ : All))
          (fun p hp ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hglue_iff ⟨g, ⟨p, hp.1⟩⟩).mp hp)
          (fun p₁ p₂ _ _ h ↦ by cases h; rfl)
          (fun a ha ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases a with ⟨g', ⟨p, hp⟩⟩
            dsimp only at ha
            obtain ⟨hg_eq, hsig⟩ := ha
            subst hg_eq
            exact ⟨p, (hglue_iff ⟨g', ⟨p, hp⟩⟩).mpr hsig, rfl⟩)
      rw [← Finset.sum_coe_sort G2]
      simp_rw [h1]
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        exact hne ((Finset.mem_filter.mp ha₁).2.1.symm.trans (Finset.mem_filter.mp ha₂).2.1)
    -- Construct the sign-flip injection `T_{P₀}` for each `P₀ ∈ S_notT`!
    have hflip_le : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card ≤
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro ⟨P₀, hP₀_sdiff⟩ σ
      have hP₀ : P₀ ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP₀_sdiff).1
      obtain ⟨hp₀_prime, hp₀_odd, _, hp₀_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP₀
      set p₀ := primeOfPrimeDiscr P₀
      have hp₀_ne0 : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀_prime.ne_zero
      obtain ⟨𝔭₀, _, h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq, _, _, _, _⟩ :=
        ramifiedPrimeOfDvd hn_sq hn8 hp₀_prime hp₀_dvd_n
      have h𝔭₀_ne : 𝔭₀.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭₀.2
      have hstar_𝔭₀ : starIdeal hn_sq hn8 𝔭₀.1 = 𝔭₀.1 := by
        have hst : 𝔭₀.1 * starIdeal hn_sq hn8 𝔭₀.1 = 𝔭₀.1 * 𝔭₀.1 := by
          rw [mul_starIdeal_prime hn_sq hn8 h𝔭₀_ne h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq]
        exact mul_left_cancel₀ h𝔭₀_ne hst
      let g₀ : ClassGroup (𝓞 K) := ClassGroup.mk0 𝔭₀
      have hg₀_sq : g₀ * g₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p₀ : 𝓞 K), h𝔭₀_sq⟩
      -- Choose `z_of x` representing `𝔭₀` at every `x : X n`!
      have hz_ex : ∀ x : X n,
          let x' := clKAct hn_sq hn8 g₀ x
          ∃ z ∈ bimod x.out.1 x'.out.1,
            nrd z = (p₀ : ℚ) ∧
            x.out.2.1 * z = z * x'.out.2.1 ∧
            (∀ w, w ∈ J_of_ideal x.out.2.1 x.out.2.2.1 𝔭₀.1 ↔ ∃ c ∈ hurwitz, w = z * c) ∧
            (∃ t ∈ hurwitz, sqD (-(n : ℤ)) x.out.2.1 = z * t) :=
        fun x ↦ ramified_rep_of_embPos hn_sq hn8 hp₀_prime hp₀_dvd_n 𝔭₀ h𝔭₀_prime h𝔭₀_norm h𝔭₀_sq x
      choose z_of hz_bimod hz_nrd hz_comm hz_J hz_t using hz_ex
      -- Define `T_map : All → All`!
      have hT_ex : ∀ a : All,
          let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
          let z₁ := z_of (eX (a.1.1 * A₀))
          let z₂ := z_of (eX (a.1.1 * B₀))
          let u₁' := (p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.1 * z₂)
          let u₂' := (p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.2 * conjW0 z₂)
          (u₁', u₂') ∈ Uset g'.1 := by
        intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        dsimp only
        set x₁ := eX (g * A₀)
        set x₂ := eX (g * B₀)
        set z₁ := z_of x₁
        set z₂ := z_of x₂
        have hx₁' : clKAct hn_sq hn8 g₀ x₁ = eX (g₀ * g * A₀) := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * A₀) x₀) = clKAct hn_sq hn8 (g₀ * g * A₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hx₂' : clKAct hn_sq hn8 g₀ x₂ = eX (g₀ * g * B₀) := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * B₀) x₀) = clKAct hn_sq hn8 (g₀ * g * B₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hz₁_b : z₁ ∈ bimod x₁.out.1 (eX (g₀ * g * A₀)).out.1 := hx₁' ▸ hz_bimod x₁
        have hz₂_b : z₂ ∈ bimod x₂.out.1 (eX (g₀ * g * B₀)).out.1 := hx₂' ▸ hz_bimod x₂
        have hz₁_c : x₁.out.2.1 * z₁ = z₁ * (eX (g₀ * g * A₀)).out.2.1 := hx₁' ▸ hz_comm x₁
        have hz₂_c : x₂.out.2.1 * z₂ = z₂ * (eX (g₀ * g * B₀)).out.2.1 := hx₂' ▸ hz_comm x₂
        have hnz₁ : nrd z₁ = (p₀ : ℚ) := hz_nrd x₁
        have hnz₂ : nrd z₂ = (p₀ : ℚ) := hz_nrd x₂
        have hu₁_ne0 : u₁ ≠ 0 := by
          intro h0; rw [h0] at hn₁'; simp [nrd] at hn₁'
          exact hn₁_pos.ne' (by exact_mod_cast hn₁'.symm)
        have hu₂_ne0 : u₂ ≠ 0 := by
          intro h0; rw [h0] at hn₂'; simp [nrd] at hn₂'
          exact hn₂_pos.ne' (by exact_mod_cast hn₂'.symm)
        -- Show `u₁ * z₂ ∈ J_of_ideal q₁ 𝔭₀` ⇒ `u₁' ∈ hurwitz` ⇒ `u₁' ∈ bimod`!
        have hu₁'_hur : (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂) ∈ hurwitz := by
          have hz₂_J : z₂ ∈ J_of_ideal x₂.out.2.1 x₂.out.2.2.1 𝔭₀.1 :=
            (hz_J x₂ z₂).mpr ⟨1, hurwitz.one_mem, (mul_one z₂).symm⟩
          obtain ⟨S, hS_mem, hz₂_sum⟩ := hz₂_J
          have hu₁_J : u₁ * z₂ ∈ J_of_ideal x₁.out.2.1 x₁.out.2.2.1 𝔭₀.1 := by
            have hmul_left_inj : ∀ a b : B2, u₁ * a = u₁ * b → a = b := by
              intro a b hab
              have h1 := congrArg (star u₁ * ·) hab
              rw [← mul_assoc, ← mul_assoc, star_mul_self_eq_nrd, hn₁', ← smul_eq_mul_rat_B2,
                ← smul_eq_mul_rat_B2] at h1
              have h2 := congrArg ((n₁ : ℚ)⁻¹ • ·) h1
              simpa [smul_smul, (Nat.cast_ne_zero.mpr hn₁_pos.ne' : (n₁ : ℚ) ≠ 0)] using h2
            refine ⟨S.image (fun p ↦ (p.1, u₁ * p.2)), ?_, ?_⟩
            · intro p hp
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
              exact ⟨(hS_mem q hq).1, hurwitz.mul_mem (bimod_le_hurwitz _ _ hu₁) (hS_mem q hq).2⟩
            · rw [Finset.sum_image (fun a _ b _ h ↦ Prod.ext (Prod.mk.inj h).1 (hmul_left_inj _ _ (Prod.mk.inj h).2))]
              rw [hz₂_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              -- `u₁ * embNeg q₂ p.1 = embNeg q₁ p.1 * u₁`
              have hv_comm : sqD (-(n : ℤ)) x₁.out.2.1 * u₁ = u₁ * sqD (-(n : ℤ)) x₂.out.2.1 := by
                simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
                  ext <;> simp <;> ring
                rw [hc]
              change u₁ * ((((p.1 : K).re : ℚ) : B2) + (p.1 : K).im • sqD (-(n : ℤ)) x₂.out.2.1) =
                ((((p.1 : K).re : ℚ) : B2) + (p.1 : K).im • sqD (-(n : ℤ)) x₁.out.2.1) * u₁
              rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hv_comm]
              congr 1; ext <;> simp <;> ring
          obtain ⟨w, hw_hur, hw_eq⟩ := (hz_J x₁ (u₁ * z₂)).mp hu₁_J
          have heq : (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂) = w := by
            rw [mul_assoc, hw_eq, ← mul_assoc, star_mul_self_eq_nrd, hnz₁, ← smul_eq_mul_rat_B2,
              smul_smul, inv_mul_cancel₀ hp₀_ne0, one_smul]
          rw [heq]; exact hw_hur
        have hu₁'_bimod : (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂) ∈
            bimod (eX (g₀ * g * A₀)).out.1 (eX (g₀ * g * B₀)).out.1 := by
          refine mem_bimod_of_odd_zsmul (m := (p₀ : ℤ)) (by exact_mod_cast hp₀_odd) hu₁'_hur ?_
          have h1 : (p₀ : ℤ) • ((p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂)) = star z₁ * u₁ * z₂ := by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul]
          rw [h1]
          exact bimod_mul_bimod_mem (bimod_mul_bimod_mem (star_mem_bimod hz₁_b) hu₁) hz₂_b
        -- Show `u₂ * conjW0 z₂ ∈ J_of_ideal q₁ 𝔭₀` ⇒ `u₂' ∈ hurwitz` ⇒ `u₂' ∈ bimod`!
        have hu₂'_hur : (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂) ∈ hurwitz := by
          have hz₂_J : z₂ ∈ J_of_ideal x₂.out.2.1 x₂.out.2.2.1 𝔭₀.1 :=
            (hz_J x₂ z₂).mpr ⟨1, hurwitz.one_mem, (mul_one z₂).symm⟩
          obtain ⟨S, hS_mem, hz₂_sum⟩ := hz₂_J
          have hu₂_J : u₂ * conjW0 z₂ ∈ J_of_ideal x₁.out.2.1 x₁.out.2.2.1 𝔭₀.1 := by
            have hmul_left_inj : ∀ a b : B2, u₂ * conjW0 a = u₂ * conjW0 b → a = b := by
              intro a b hab
              have h1 := congrArg (star u₂ * ·) hab
              rw [← mul_assoc, ← mul_assoc, star_mul_self_eq_nrd, hn₂', ← smul_eq_mul_rat_B2,
                ← smul_eq_mul_rat_B2] at h1
              have h2 := congrArg ((n₂ : ℚ)⁻¹ • ·) h1
              simp only [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn₂_pos.ne' : (n₂ : ℚ) ≠ 0),
                one_smul] at h2
              have h3 := congrArg conjW0 h2
              simpa [conjW0_invol] using h3
            refine ⟨S.image (fun p ↦ (starOK hn_sq hn8 p.1, u₂ * conjW0 p.2)), ?_, ?_⟩
            · intro p hp
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
              refine ⟨?_, hurwitz.mul_mem (bimod_le_hurwitz _ _ hu₂) (conjW0_mem_hurwitz (hS_mem q hq).2)⟩
              have hmem : starOK hn_sq hn8 q.1 ∈ starIdeal hn_sq hn8 𝔭₀.1 := by
                rw [mem_starIdeal_iff]
                have hst2 : starOK hn_sq hn8 (starOK hn_sq hn8 q.1) = q.1 := Subtype.ext (star_star (q.1 : K))
                rw [hst2]; exact (hS_mem q hq).1
              rwa [hstar_𝔭₀] at hmem
            · rw [Finset.sum_image (fun a _ b _ h ↦ Prod.ext
                ((starOK hn_sq hn8).injective (Prod.mk.inj h).1) (hmul_left_inj _ _ (Prod.mk.inj h).2))]
              have hconj_sum : conjW0 z₂ = ∑ p ∈ S, conjW0 (embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) p.1) * conjW0 p.2 := by
                rw [hz₂_sum]
                have hadd : ∀ s : Finset (𝓞 K × B2),
                    conjW0 (∑ p ∈ s, embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) p.1 * p.2) =
                      ∑ p ∈ s, conjW0 (embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) p.1) * conjW0 p.2 := by
                  intro s
                  induction s using Finset.induction with
                  | empty => simp [conjW0_eq]
                  | @insert a s ha ih =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha, conjW0_add, conjW0_mul, ih]
                exact hadd S
              rw [hconj_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              -- `u₂ * conjW0 (embNeg q₂ p.1) = embNeg q₁ (starOK p.1) * u₂`
              have hemb_tau : conjW0 (embNeg n x₂.out.2.1 (sqD_sq x₂.out.2.2.1) (p.1 : K)) =
                  embNeg n (tauEmb x₂.out.2.1) (sqD_sq (tauEmb_mem_EmbPos x₂.out.2.2).1) ((starOK hn_sq hn8 p.1 : 𝓞 K) : K) := by
                have h1 := embNeg_tauEmb hn_pos x₂.out.2.2 ((starOK hn_sq hn8 p.1 : 𝓞 K) : K)
                have h2 : star (((starOK hn_sq hn8 p.1 : 𝓞 K) : K)) = (p.1 : K) := by
                  change star (star (p.1 : K)) = (p.1 : K); exact star_star _
                rw [h2] at h1
                exact h1.symm
              rw [hemb_tau]
              have hv_comm : sqD (-(n : ℤ)) x₁.out.2.1 * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) := by
                simp only [sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₂]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₂ = u₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
                  ext <;> simp <;> ring
                rw [hc]
              change u₂ * (((((starOK hn_sq hn8 p.1 : 𝓞 K) : K).re : ℚ) : B2) +
                ((starOK hn_sq hn8 p.1 : 𝓞 K) : K).im • sqD (-(n : ℤ)) (tauEmb x₂.out.2.1)) =
                (((((starOK hn_sq hn8 p.1 : 𝓞 K) : K).re : ℚ) : B2) +
                ((starOK hn_sq hn8 p.1 : 𝓞 K) : K).im • sqD (-(n : ℤ)) x₁.out.2.1) * u₂
              rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hv_comm]
              congr 1; ext <;> simp <;> ring
          obtain ⟨w, hw_hur, hw_eq⟩ := (hz_J x₁ (u₂ * conjW0 z₂)).mp hu₂_J
          have heq : (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂) = w := by
            rw [mul_assoc, hw_eq, ← mul_assoc, star_mul_self_eq_nrd, hnz₁, ← smul_eq_mul_rat_B2,
              smul_smul, inv_mul_cancel₀ hp₀_ne0, one_smul]
          rw [heq]; exact hw_hur
        have hu₂'_bimod : (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂) ∈
            bimod (eX (g₀ * g * A₀)).out.1 (eX (g₀ * g * B₀)).out.1 := by
          refine mem_bimod_of_odd_zsmul (m := (p₀ : ℤ)) (by exact_mod_cast hp₀_odd) hu₂'_hur ?_
          have h1 : (p₀ : ℤ) • ((p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂)) = star z₁ * u₂ * conjW0 z₂ := by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul]
          rw [h1]
          exact bimod_mul_bimod_mem (bimod_mul_bimod_mem (star_mem_bimod hz₁_b) hu₂) (conjW0_mem_bimod hz₂_b)
        -- Check intertwining and norms of `u₁', u₂'`!
        have hq₁'_sz₁ : (eX (g₀ * g * A₀)).out.2.1 * star z₁ = star z₁ * x₁.out.2.1 := by
          have h1 := congrArg star hz₁_c
          simp only [star_mul] at h1
          have htr₁ : x₁.out.2.1 + star x₁.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg x₁.out.2.2.1; simp [sqD] at this; ext <;> simp; linarith
          have htr₂ : (eX (g₀ * g * A₀)).out.2.1 + star (eX (g₀ * g * A₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg (eX (g₀ * g * A₀)).out.2.2.1; simp [sqD] at this; ext <;> simp; push_cast; linarith
          have hsq₁ : star x₁.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - x₁.out.2.1 := eq_sub_of_add_eq' htr₁
          have hsq₂ : star (eX (g₀ * g * A₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - (eX (g₀ * g * A₀)).out.2.1 := eq_sub_of_add_eq' htr₂
          rw [hsq₁, hsq₂, mul_sub, sub_mul] at h1
          have hcc : star z₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * star z₁ := by
            ext <;> simp <;> ring
          rw [hcc] at h1
          have := congrArg (fun w ↦ (((-(n : ℤ) : ℤ) : ℚ) : B2) * star z₁ - w) h1
          simpa using this.symm
        have htau_cz₂ : tauEmb x₂.out.2.1 * conjW0 z₂ = conjW0 z₂ * tauEmb (eX (g₀ * g * B₀)).out.2.1 := by
          have h1 := congrArg (fun w ↦ conjW0 (star w)) hz₂_c
          simp only [star_mul, conjW0_mul] at h1
          have htr₁ : x₂.out.2.1 + star x₂.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg x₂.out.2.2.1; simp [sqD] at this; ext <;> simp; linarith
          have htr₂ : (eX (g₀ * g * B₀)).out.2.1 + star (eX (g₀ * g * B₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) := by
            have := sqD_re hD_neg (eX (g₀ * g * B₀)).out.2.2.1; simp [sqD] at this; ext <;> simp; push_cast; linarith
          have h2 : tauEmb x₂.out.2.1 * conjW0 z₂ = conjW0 (star x₂.out.2.1 * z₂) := by
            rw [tauEmb, conjW0_mul]
          have h3 : conjW0 z₂ * tauEmb (eX (g₀ * g * B₀)).out.2.1 = conjW0 (z₂ * star (eX (g₀ * g * B₀)).out.2.1) := by
            rw [tauEmb, conjW0_mul]
          rw [h2, h3]
          congr 1
          have hsq₁ : star x₂.out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - x₂.out.2.1 := eq_sub_of_add_eq' htr₁
          have hsq₂ : star (eX (g₀ * g * B₀)).out.2.1 = (((-(n : ℤ) : ℤ) : ℚ) : B2) - (eX (g₀ * g * B₀)).out.2.1 := eq_sub_of_add_eq' htr₂
          rw [hsq₁, hsq₂, sub_mul, mul_sub, hz₂_c]
          have hcc : z₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) = (((-(n : ℤ) : ℤ) : ℚ) : B2) * z₂ := by
            ext <;> simp <;> ring
          rw [hcc]
        refine ⟨hu₁'_bimod, hu₂'_bimod, ?_, ?_, ?_, ?_⟩
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          congr 1
          calc (eX (g₀ * g * A₀)).out.2.1 * (star z₁ * u₁ * z₂)
              = ((eX (g₀ * g * A₀)).out.2.1 * star z₁) * u₁ * z₂ := by simp only [mul_assoc]
            _ = (star z₁ * x₁.out.2.1) * u₁ * z₂ := by rw [hq₁'_sz₁]
            _ = star z₁ * (x₁.out.2.1 * u₁) * z₂ := by simp only [mul_assoc]
            _ = star z₁ * (u₁ * x₂.out.2.1) * z₂ := by rw [hc₁]
            _ = star z₁ * u₁ * (x₂.out.2.1 * z₂) := by simp only [mul_assoc]
            _ = star z₁ * u₁ * z₂ * (eX (g₀ * g * B₀)).out.2.1 := by rw [hz₂_c]; simp only [mul_assoc]
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          congr 1
          calc (eX (g₀ * g * A₀)).out.2.1 * (star z₁ * u₂ * conjW0 z₂)
              = ((eX (g₀ * g * A₀)).out.2.1 * star z₁) * u₂ * conjW0 z₂ := by simp only [mul_assoc]
            _ = (star z₁ * x₁.out.2.1) * u₂ * conjW0 z₂ := by rw [hq₁'_sz₁]
            _ = star z₁ * (x₁.out.2.1 * u₂) * conjW0 z₂ := by simp only [mul_assoc]
            _ = star z₁ * (u₂ * tauEmb x₂.out.2.1) * conjW0 z₂ := by rw [hc₂]
            _ = star z₁ * u₂ * (tauEmb x₂.out.2.1 * conjW0 z₂) := by simp only [mul_assoc]
            _ = star z₁ * u₂ * conjW0 z₂ * tauEmb (eX (g₀ * g * B₀)).out.2.1 := by rw [htau_cz₂]; simp only [mul_assoc]
        · have hn_smul : ∀ (c : ℚ) (x : B2), nrd (c • x) = c ^ 2 * nrd x := fun c x ↦ by simp [nrd]; ring
          rw [hn_smul, nrd_mul_B2', nrd_mul_B2', nrd_star_B2, hnz₁, hn₁', hnz₂]
          field_simp [hp₀_ne0]
        · have hn_smul : ∀ (c : ℚ) (x : B2), nrd (c • x) = c ^ 2 * nrd x := fun c x ↦ by simp [nrd]; ring
          rw [hn_smul, nrd_mul_B2', nrd_mul_B2', nrd_star_B2, nrd_conjW0, hnz₁, hn₂', hnz₂]
          field_simp [hp₀_ne0]
      let T_map : All → All := fun a ↦
        let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
          calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
            _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
        let z₁ := z_of (eX (a.1.1 * A₀))
        let z₂ := z_of (eX (a.1.1 * B₀))
        ⟨g', ⟨((p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.1 * z₂), (p₀ : ℚ)⁻¹ • (star z₁ * a.2.1.2 * conjW0 z₂)), hT_ex a⟩⟩
      -- `T_map` is injective!
      have hT_inj : Function.Injective T_map := by
        intro a₁ a₂ hT
        have hg_eq : a₁.1 = a₂.1 := by
          have h1 := congrArg (fun a : All ↦ a.1.1) hT
          dsimp only [T_map] at h1
          exact Subtype.ext (mul_left_cancel h1)
        rcases a₁ with ⟨g, ⟨⟨u₁, u₂⟩, hu⟩⟩
        rcases a₂ with ⟨g', ⟨⟨v₁, v₂⟩, hv⟩⟩
        dsimp only at hg_eq
        subst hg_eq
        have hpair : ((p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * u₁ * z_of (eX (g.1 * B₀))),
            (p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * u₂ * conjW0 (z_of (eX (g.1 * B₀))))) =
            ((p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * v₁ * z_of (eX (g.1 * B₀))),
            (p₀ : ℚ)⁻¹ • (star (z_of (eX (g.1 * A₀))) * v₂ * conjW0 (z_of (eX (g.1 * B₀))))) := by
          have h1 := congrArg (fun a : All ↦ a.2.1) hT
          exact h1
        set z₁ := z_of (eX (g.1 * A₀))
        set z₂ := z_of (eX (g.1 * B₀))
        have hnz₁ : nrd z₁ = (p₀ : ℚ) := hz_nrd _
        have hnz₂ : nrd z₂ = (p₀ : ℚ) := hz_nrd _
        have hcancel : ∀ (w₁ w₂ c : B2), nrd c = (p₀ : ℚ) →
            (p₀ : ℚ)⁻¹ • (star z₁ * w₁ * c) = (p₀ : ℚ)⁻¹ • (star z₁ * w₂ * c) → w₁ = w₂ := by
          intro w₁ w₂ c hnc heq
          have h1 := congrArg ((p₀ : ℚ) • ·) heq
          simp only [smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul] at h1
          have h2 := congrArg (fun x ↦ z₁ * x * star c) h1
          simp only [← mul_assoc] at h2
          have h3 : z₁ * star z₁ = (p₀ : ℚ) • (1 : B2) := by
            rw [mul_star_eq_nrd, hnz₁]; ext <;> simp
          have h4 : c * star c = (p₀ : ℚ) • (1 : B2) := by
            rw [mul_star_eq_nrd, hnc]; ext <;> simp
          have h5 : ∀ w : B2, z₁ * star z₁ * w * c * star c = ((p₀ : ℚ) * (p₀ : ℚ)) • w := by
            intro w
            rw [mul_assoc (z₁ * star z₁ * w) c (star c), h3, h4, Algebra.smul_mul_assoc, one_mul,
              Algebra.mul_smul_comm, mul_one, smul_smul]
          rw [h5 w₁, h5 w₂] at h2
          have h6 := congrArg (((p₀ : ℚ) * (p₀ : ℚ))⁻¹ • ·) h2
          have hinv : ((p₀ : ℚ) * (p₀ : ℚ))⁻¹ * ((p₀ : ℚ) * (p₀ : ℚ)) = 1 :=
            inv_mul_cancel₀ (mul_ne_zero hp₀_ne0 hp₀_ne0)
          simp only [smul_smul, hinv, one_smul] at h6
          exact h6
        have hu1v1 := hcancel u₁ v₁ z₂ hnz₂ (Prod.mk.inj hpair).1
        have hu2v2 := hcancel u₂ v₂ (conjW0 z₂) (by rw [nrd_conjW0, hnz₂]) (Prod.mk.inj hpair).2
        subst hu1v1; subst hu2v2; rfl
      -- `T_map` flips `sig` at `P₀` and preserves `sig` at all `Q ≠ P₀`!
      have hT_sig : ∀ a : All, sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩) := by
        intro a
        rcases a with ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        set x₁ := eX (g * A₀)
        set x₂ := eX (g * B₀)
        set x₁' := eX (g₀ * g * A₀)
        set x₂' := eX (g₀ * g * B₀)
        set z₁ := z_of x₁
        set z₂ := z_of x₂
        have hx₁' : clKAct hn_sq hn8 g₀ x₁ = x₁' := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * A₀) x₀) = clKAct hn_sq hn8 (g₀ * g * A₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hx₂' : clKAct hn_sq hn8 g₀ x₂ = x₂' := by
          show clKAct hn_sq hn8 g₀ (clKAct hn_sq hn8 (g * B₀) x₀) = clKAct hn_sq hn8 (g₀ * g * B₀) x₀
          rw [← clKAct_mul, mul_assoc]
        have hz₁_b : z₁ ∈ bimod x₁.out.1 x₁'.out.1 := hx₁' ▸ hz_bimod x₁
        have hz₂_b : z₂ ∈ bimod x₂.out.1 x₂'.out.1 := hx₂' ▸ hz_bimod x₂
        have hz₁_c : x₁.out.2.1 * z₁ = z₁ * x₁'.out.2.1 := hx₁' ▸ hz_comm x₁
        have hz₂_c : x₂.out.2.1 * z₂ = z₂ * x₂'.out.2.1 := hx₂' ▸ hz_comm x₂
        have hnz₁ : nrd z₁ = (p₀ : ℚ) := hz_nrd x₁
        have hnz₂ : nrd z₂ = (p₀ : ℚ) := hz_nrd x₂
        set v₁ := sqD (-(n : ℤ)) x₁.out.2.1
        set v₂ := sqD (-(n : ℤ)) x₂.out.2.1
        set v₁' := sqD (-(n : ℤ)) x₁'.out.2.1
        set v₂' := sqD (-(n : ℤ)) x₂'.out.2.1
        set u₁' := (p₀ : ℚ)⁻¹ • (star z₁ * u₁ * z₂)
        set u₂' := (p₀ : ℚ)⁻¹ • (star z₁ * u₂ * conjW0 z₂)
        have hv₁_z₁ : v₁ * z₁ = z₁ * v₁' := by
          simp only [v₁, v₁', sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz₁_c]
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * z₁ = z₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hc]
        have hv₂_z₂ : v₂ * z₂ = z₂ * v₂' := by
          simp only [v₂, v₂', sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz₂_c]
          have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * z₂ = z₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
          rw [hc]
        have hv₁'_sz₁ : v₁' * star z₁ = star z₁ * v₁ := by
          have h1 := congrArg star hv₁_z₁
          simp only [star_mul] at h1
          have hsv₁ : star v₁ = -v₁ := by have hre := sqD_re hD_neg x₁.out.2.2.1; ext <;> simp [v₁, hre]
          have hsv₁' : star v₁' = -v₁' := by have hre := sqD_re hD_neg x₁'.out.2.2.1; ext <;> simp [v₁', hre]
          rw [hsv₁, hsv₁', mul_neg, neg_mul] at h1
          exact (neg_inj.mp h1).symm
        -- For any sign `s : ℤ`, `v₁' * (u₁' + s • (u₂' * WAL)) = (p₀ : ℚ)⁻¹ • (star z₁ * (v₁ * (u₁ + s • (u₂ * WAL))) * z₂)`!
        have hW_conj : ∀ s : ℤ,
            v₁' * (u₁' + s • (u₂' * WAL)) =
              (p₀ : ℚ)⁻¹ • (star z₁ * (v₁ * (u₁ + s • (u₂ * WAL))) * z₂) := by
          intro s
          have h1 : u₁' + s • (u₂' * WAL) = (p₀ : ℚ)⁻¹ • (star z₁ * (u₁ + s • (u₂ * WAL)) * z₂) := by
            simp only [u₁', u₂', Algebra.smul_mul_assoc, mul_assoc, conjW0_mul_WAL]
            rw [smul_comm s (p₀ : ℚ)⁻¹, ← smul_add]
            congr 1
            rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
          rw [h1, Algebra.mul_smul_comm, ← mul_assoc, ← mul_assoc, hv₁'_sz₁]
          simp only [mul_assoc]
        funext ⟨Q, hQ_sdiff⟩
        by_cases hQP : Q = P₀
        · -- Case `Q = P₀`: flip sign via our 6-line `v₂ = z₂ * t`, `v₂' = t * z₂` proof!
          have hQ_eq : (⟨Q, hQ_sdiff⟩ : ↥S_notT) = ⟨P₀, hP₀_sdiff⟩ := Subtype.ext hQP
          rw [hQ_eq, Function.update_self]
          set ε := sig ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨P₀, hP₀_sdiff⟩
          obtain ⟨w₀, hw₀_hur, hw₀_eq⟩ := hsig_spec ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨P₀, hP₀_sdiff⟩
          dsimp only at hw₀_eq
          -- We prove `v₁' * (u₁' + (-s) • (u₂' * WAL)) ∈ p₀ • hurwitz` where `s = if ε then 1 else -1`!
          refine hsig_eq _ _ (!ε) ?_
          set s : ℤ := if ε then 1 else -1
          have hns_eq : (if !ε then (1 : ℤ) else -1) = -s := by cases hε : ε <;> simp [s, hε]
          rw [hns_eq]
          -- Multiply `hw₀_eq` on the left by `star u₁`: `n₁ • v₂ + s • (v₂ * r) = p₀ • (star u₁ * w₀)`!
          set r := star u₁ * (u₂ * WAL)
          set r' := star u₁' * (u₂' * WAL)
          have hr'_eq : r' = (p₀ : ℚ)⁻¹ • (star z₂ * r * z₂) := by
            simp only [r', r, u₁', u₂', Quaternion.star_smul, star_mul, star_star, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, smul_smul, mul_assoc, conjW0_mul_WAL]
            have hz₁z₁ : z₁ * star z₁ = (p₀ : ℚ) • (1 : B2) := by rw [mul_star_eq_nrd, hnz₁]; ext <;> simp
            have hmid : star z₂ * (star u₁ * (z₁ * (star z₁ * (u₂ * (WAL * z₂))))) =
                (p₀ : ℚ) • (star z₂ * (star u₁ * (u₂ * (WAL * z₂)))) := by
              rw [← mul_assoc z₁ (star z₁), hz₁z₁, Algebra.smul_mul_assoc, one_mul,
                Algebra.mul_smul_comm, Algebra.mul_smul_comm]
            rw [hmid, smul_smul]
            congr 1
            field_simp [hp₀_ne0]
          obtain ⟨t, ht_hur, ht_eq⟩ := hz_t x₂
          have hv₂'_eq : v₂' = t * z₂ := by
            have ht_eq' : v₂ = z₂ * t := ht_eq
            have h1 : z₂ * v₂' = z₂ * (t * z₂) := by rw [← hv₂_z₂, ht_eq', mul_assoc]
            have h2 := congrArg (star z₂ * ·) h1
            rw [← mul_assoc, ← mul_assoc, star_mul_self_eq_nrd, hnz₂, ← smul_eq_mul_rat_B2,
              ← smul_eq_mul_rat_B2] at h2
            have h3 := congrArg ((p₀ : ℚ)⁻¹ • ·) h2
            simpa [smul_smul, hp₀_ne0] using h3
          have hnt : nrd t = ((n / p₀ : ℕ) : ℚ) := by
            have h1 := congrArg nrd ht_eq
            have hv₂_nrd : nrd v₂ = (n : ℚ) := by have := nrd_sqD hD_neg x₂.out.2.2.1; push_cast at this; linarith
            rw [hv₂_nrd, nrd_mul_B2', hnz₂] at h1
            obtain ⟨k, hk⟩ := hp₀_dvd_n
            rw [hk, Nat.mul_div_cancel_left k hp₀_prime.pos]
            have h1' : (p₀ : ℚ) * nrd t = (p₀ : ℚ) * (k : ℚ) := by
              have hnk : (n : ℚ) = (p₀ : ℚ) * (k : ℚ) := by exact_mod_cast hk
              linarith
            exact mul_left_cancel₀ hp₀_ne0 h1'
          have hvr_anti : v₂ * r = -r * v₂ := by
            have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := by
              simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
              have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
              rw [hc]
            have hv₁u₂ : v₁ * (u₂ * WAL) = -(u₂ * WAL) * v₂ := by
              have h1 : v₁ * u₂ = u₂ * sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) := by
                simp only [v₁, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₂]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₂ = u₂ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
                rw [hc]
              have h2 : sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) * WAL = -WAL * v₂ :=
                sqD_tauEmb_mul_WAL (sqD_re hD_neg x₂.out.2.2.1)
              calc v₁ * (u₂ * WAL) = (v₁ * u₂) * WAL := (mul_assoc _ _ _).symm
                _ = u₂ * (sqD (-(n : ℤ)) (tauEmb x₂.out.2.1) * WAL) := by rw [h1, mul_assoc]
                _ = -(u₂ * WAL) * v₂ := by rw [h2]; simp only [mul_neg, neg_mul, mul_assoc]
            have hsu₁_v₁ : star u₁ * v₁ = v₂ * star u₁ := by
              have h1 := congrArg star hv₁u₁
              simp only [star_mul] at h1
              have hsv₁ : star v₁ = -v₁ := by have hre := sqD_re hD_neg x₁.out.2.2.1; ext <;> simp [v₁, hre]
              have hsv₂ : star v₂ = -v₂ := by have hre := sqD_re hD_neg x₂.out.2.2.1; ext <;> simp [v₂, hre]
              rw [hsv₁, hsv₂, mul_neg, neg_mul] at h1
              exact neg_inj.mp h1
            calc v₂ * r = (v₂ * star u₁) * (u₂ * WAL) := by simp only [r, mul_assoc]
              _ = star u₁ * (v₁ * (u₂ * WAL)) := by rw [← hsu₁_v₁, mul_assoc]
              _ = -r * v₂ := by rw [hv₁u₂]; simp only [r, mul_neg, neg_mul, mul_assoc]
          have hkey1 : (n₁ : ℤ) • v₂ + s • (v₂ * r) = (p₀ : ℤ) • (star u₁ * w₀) := by
            have h1 := congrArg (star u₁ * ·) hw₀_eq
            rw [Algebra.mul_smul_comm] at h1
            have hsu₁_v₁ : star u₁ * v₁ = v₂ * star u₁ := by
              have hv₁u₁ : v₁ * u₁ = u₁ * v₂ := by
                simp only [v₁, v₂, sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc₁]
                have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁ = u₁ * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
                rw [hc]
              have h' := congrArg star hv₁u₁; simp only [star_mul] at h'
              have hsv₁ : star v₁ = -v₁ := by have hre := sqD_re hD_neg x₁.out.2.2.1; ext <;> simp [v₁, hre]
              have hsv₂ : star v₂ = -v₂ := by have hre := sqD_re hD_neg x₂.out.2.2.1; ext <;> simp [v₂, hre]
              rw [hsv₁, hsv₂, mul_neg, neg_mul] at h'; exact neg_inj.mp h'
            calc (n₁ : ℤ) • v₂ + s • (v₂ * r)
                = v₂ * ((n₁ : ℚ) • (1 : B2) + s • r) := by
                    rw [mul_add, Algebra.mul_smul_comm, mul_one, mul_smul_comm,
                      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
              _ = v₂ * (star u₁ * u₁ + s • (star u₁ * (u₂ * WAL))) := by
                    have h1' : (n₁ : ℚ) • (1 : B2) = star u₁ * u₁ := by
                      rw [star_mul_self_eq_nrd, hn₁']; ext <;> simp
                    rw [h1']
              _ = (v₂ * star u₁) * (u₁ + s • (u₂ * WAL)) := by
                    rw [← Algebra.mul_smul_comm, ← mul_add, ← mul_assoc]
              _ = star u₁ * (v₁ * (u₁ + s • (u₂ * WAL))) := by rw [← hsu₁_v₁, mul_assoc]
              _ = (p₀ : ℤ) • (star u₁ * w₀) := h1
          -- Now apply our 6-line `t * (...) * star t` identity!
          have hv₂'r'_eq : v₂' * r' = t * r * z₂ := by
            rw [hv₂'_eq, hr'_eq, Algebra.mul_smul_comm]
            have hz₂z₂ : z₂ * star z₂ = (p₀ : ℚ) • (1 : B2) := by rw [mul_star_eq_nrd, hnz₂]; ext <;> simp
            calc (p₀ : ℚ)⁻¹ • (t * z₂ * (star z₂ * r * z₂))
                = (p₀ : ℚ)⁻¹ • (t * (z₂ * star z₂) * r * z₂) := by simp only [mul_assoc]
              _ = (p₀ : ℚ)⁻¹ • ((p₀ : ℚ) • (t * r * z₂)) := by
                    rw [hz₂z₂, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
              _ = t * r * z₂ := by rw [smul_smul, inv_mul_cancel₀ hp₀_ne0, one_smul]
          have hkey2 : ((n / p₀ : ℕ) : ℤ) • ((n₁ : ℤ) • v₂' + (-s) • (v₂' * r')) =
              (p₀ : ℤ) • (t * (star u₁ * w₀) * star t) := by
            have hstep : (n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t)) = (p₀ : ℤ) • (star u₁ * w₀) := by
              rw [← ht_eq, ← hkey1, hvr_anti, neg_mul, smul_neg, sub_eq_add_neg]
            have hmul := congrArg (fun w ↦ t * w * star t) hstep
            have ht_st : t * star t = ((n / p₀ : ℕ) : ℤ) • (1 : B2) := by
              have hcast : ((n / p₀ : ℕ) : ℚ) = (((n / p₀ : ℕ) : ℤ) : ℚ) := by push_cast; rfl
              rw [mul_star_eq_nrd, hnt, hcast]; ext <;> simp
            have h1 : t * ((n₁ : ℤ) • (z₂ * t) - s • (r * (z₂ * t))) * star t =
                ((n / p₀ : ℕ) : ℤ) • ((n₁ : ℤ) • v₂' + (-s) • (v₂' * r')) := by
              rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
              have ha : t * (z₂ * t) * star t = ((n / p₀ : ℕ) : ℤ) • v₂' := by
                calc t * (z₂ * t) * star t = (t * z₂) * (t * star t) := by simp only [mul_assoc]
                  _ = v₂' * (((n / p₀ : ℕ) : ℤ) • (1 : B2)) := by rw [← hv₂'_eq, ht_st]
                  _ = ((n / p₀ : ℕ) : ℤ) • v₂' := by rw [Algebra.mul_smul_comm, mul_one]
              have hb : t * (r * (z₂ * t)) * star t = ((n / p₀ : ℕ) : ℤ) • (v₂' * r') := by
                calc t * (r * (z₂ * t)) * star t = (t * r * z₂) * (t * star t) := by simp only [mul_assoc]
                  _ = (v₂' * r') * (((n / p₀ : ℕ) : ℤ) • (1 : B2)) := by rw [← hv₂'r'_eq, ht_st]
                  _ = ((n / p₀ : ℕ) : ℤ) • (v₂' * r') := by rw [Algebra.mul_smul_comm, mul_one]
              rw [ha, hb, smul_comm (n₁ : ℤ), smul_comm s, ← smul_sub, sub_eq_add_neg, ← _root_.neg_smul]
            rw [h1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hmul
            exact hmul
          -- Now multiply on the left by `u₁'` to get `((n / p₀) * n₁) • W' = p₀ • (u₁' * t * star u₁ * w₀ * star t)`!
          set W' := v₁' * (u₁' + (-s) • (u₂' * WAL))
          have hU' := hT_ex ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
          dsimp only at hU'
          have hsu₁'_W' : star u₁' * W' = (n₁ : ℤ) • v₂' + (-s) • (v₂' * r') := by
            have hc1' : x₁'.out.2.1 * u₁' = u₁' * x₂'.out.2.1 := hU'.2.2.1
            have hn1' : nrd u₁' = (n₁ : ℚ) := hU'.2.2.2.2.1
            have hv₁'u₁' : v₁' * u₁' = u₁' * v₂' := by
              simp only [v₁', v₂', sqD, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hc1']
              have hc : (((-(n : ℤ) : ℤ) : ℚ) : B2) * u₁' = u₁' * (((-(n : ℤ) : ℤ) : ℚ) : B2) := by ext <;> simp <;> ring
              rw [hc]
            have hsu₁'_v₁' : star u₁' * v₁' = v₂' * star u₁' := by
              have h' := congrArg star hv₁'u₁'; simp only [star_mul] at h'
              have hsv₁' : star v₁' = -v₁' := by have hre := sqD_re hD_neg x₁'.out.2.2.1; ext <;> simp [v₁', hre]
              have hsv₂' : star v₂' = -v₂' := by have hre := sqD_re hD_neg x₂'.out.2.2.1; ext <;> simp [v₂', hre]
              rw [hsv₁', hsv₂', mul_neg, neg_mul] at h'; exact neg_inj.mp h'
            calc star u₁' * W' = (star u₁' * v₁') * (u₁' + (-s) • (u₂' * WAL)) := (mul_assoc _ _ _).symm
              _ = v₂' * (star u₁' * (u₁' + (-s) • (u₂' * WAL))) := by rw [hsu₁'_v₁', mul_assoc]
              _ = v₂' * (star u₁' * u₁' + (-s) • (star u₁' * (u₂' * WAL))) := by
                    congr 1; rw [mul_add]; congr 1; ext <;> simp <;> ring
              _ = v₂' * ((n₁ : ℤ) • (1 : B2) + (-s) • r') := by
                    have h1' : star u₁' * u₁' = (n₁ : ℤ) • (1 : B2) := by
                      rw [star_mul_self_eq_nrd, hn1']; ext <;> simp
                    rw [h1']
              _ = (n₁ : ℤ) • v₂' + (-s) • (v₂' * r') := by
                    rw [mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
          have hW'_hur : W' ∈ hurwitz := by
            have hv₁'_hur : v₁' ∈ hurwitz := by
              have h2q : (2 : ℚ) • x₁'.out.2.1 ∈ hurwitz := by
                simpa [show (2 : ℚ) • x₁'.out.2.1 = (2 : ℤ) • x₁'.out.2.1 by norm_cast] using
                  hurwitz.zsmul_mem (ord_le_hurwitz _ x₁'.out.2.2.1.1) 2
              have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := ⟨![-(n : ℤ), 0, 0, 0], by rw [ofCoord_hurB]; ext <;> simp⟩
              exact hurwitz.sub_mem h2q hD
            exact hurwitz.mul_mem hv₁'_hur
              (hurwitz.add_mem (bimod_le_hurwitz _ _ hU'.1)
                (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz _ _ hU'.2.1)
                  (ord_le_hurwitz 0 (WAL_mem_ord 0))) (-s)))
          have hprod_W' : (((n / p₀) * n₁ : ℕ) : ℤ) • W' =
              (p₀ : ℤ) • (u₁' * (t * (star u₁ * w₀) * star t)) := by
            have h1 := congrArg (u₁' * ·) (hsu₁'_W' ▸ hkey2)
            rw [Algebra.mul_smul_comm, ← mul_assoc, mul_star_eq_nrd, hU'.2.2.2.2.1, Algebra.mul_smul_comm] at h1
            have h2 : (((n / p₀) * n₁ : ℕ) : ℤ) • W' = ((n / p₀ : ℕ) : ℤ) • (((n₁ : ℚ) : B2) * W') := by
              rw [← smul_eq_mul_rat_B2, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
              congr 1; push_cast; ring
            rw [h2]; exact h1
          have hcop_np : Nat.Coprime (n / p₀) p₀ := by
            refine (hp₀_prime.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
            obtain ⟨k, hk⟩ := hp₀_dvd_n
            rw [hk, Nat.mul_div_cancel_left k hp₀_prime.pos] at hd
            obtain ⟨r, rfl⟩ := hd
            exact hp₀_prime.ne_one (Nat.isUnit_iff.mp (hn_sq p₀ ⟨r, by rw [hk]; ring⟩))
          have hp₀_ndvd_n1 : ¬ p₀ ∣ n₁ := fun h ↦
            (Finset.mem_sdiff.mp hP₀_sdiff).2 (Finset.mem_filter.mpr ⟨hP₀, h⟩)
          have hcop_tot : Nat.Coprime ((n / p₀) * n₁) p₀ :=
            hcop_np.mul_left (hp₀_prime.coprime_iff_not_dvd.mpr hp₀_ndvd_n1).symm
          have hcop_tot_z : IsCoprime (((n / p₀) * n₁ : ℕ) : ℤ) (p₀ : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop_tot)
          obtain ⟨a_bez, b_bez, hab⟩ := hcop_tot_z
          refine ⟨a_bez • (u₁' * (t * (star u₁ * w₀) * star t)) + b_bez • W',
            hurwitz.add_mem
              (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz _ _ hU'.1)
                (hurwitz.mul_mem (hurwitz.mul_mem ht_hur
                  (hurwitz.mul_mem (star_mem_hurwitz (bimod_le_hurwitz _ _ hu₁)) hw₀_hur))
                  (star_mem_hurwitz ht_hur))) a_bez)
              (hurwitz.zsmul_mem hW'_hur b_bez), ?_⟩
          calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
            _ = (a_bez * (((n / p₀) * n₁ : ℕ) : ℤ) + b_bez * (p₀ : ℤ)) • W' := by rw [hab]
            _ = a_bez • ((((n / p₀) * n₁ : ℕ) : ℤ) • W') + b_bez • ((p₀ : ℤ) • W') := by
                  rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (p₀ : ℤ) • (a_bez • (u₁' * (t * (star u₁ * w₀) * star t)) + b_bez • W') := by
                  rw [hprod_W', smul_add, smul_comm a_bez, smul_comm b_bez]
        · -- Case `Q ≠ P₀`: `p₀` is coprime to `q = primeOfPrimeDiscr Q`, so `sig` is preserved!
          have hQ_ne : (⟨Q, hQ_sdiff⟩ : ↥S_notT) ≠ ⟨P₀, hP₀_sdiff⟩ := fun h ↦ hQP (congrArg Subtype.val h)
          rw [Function.update_of_ne hQ_ne]
          have hQ : Q ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hQ_sdiff).1
          obtain ⟨hq_prime, _, hQ_natAbs, hq_dvd_n⟩ := primeDiscrsOf_odd_props hn_sq hn8 hD_fund hQ
          set q := primeOfPrimeDiscr Q
          set ε := sig ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨Q, hQ_sdiff⟩
          obtain ⟨w₀, hw₀_hur, hw₀_eq⟩ := hsig_spec ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩ ⟨Q, hQ_sdiff⟩
          dsimp only at hw₀_eq
          refine hsig_eq _ _ ε ?_
          set s : ℤ := if ε then 1 else -1
          set W' := v₁' * (u₁' + s • (u₂' * WAL))
          have hU' := hT_ex ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
          dsimp only at hU'
          have hW'_hur : W' ∈ hurwitz := by
            have hv₁'_hur : v₁' ∈ hurwitz := by
              have h2q : (2 : ℚ) • x₁'.out.2.1 ∈ hurwitz := by
                simpa [show (2 : ℚ) • x₁'.out.2.1 = (2 : ℤ) • x₁'.out.2.1 by norm_cast] using
                  hurwitz.zsmul_mem (ord_le_hurwitz _ x₁'.out.2.2.1.1) 2
              have hD : ((-(n : ℤ) : ℤ) : B2) ∈ hurwitz := ⟨![-(n : ℤ), 0, 0, 0], by rw [ofCoord_hurB]; ext <;> simp⟩
              exact hurwitz.sub_mem h2q hD
            exact hurwitz.mul_mem hv₁'_hur
              (hurwitz.add_mem (bimod_le_hurwitz _ _ hU'.1)
                (hurwitz.zsmul_mem (hurwitz.mul_mem (bimod_le_hurwitz _ _ hU'.2.1)
                  (ord_le_hurwitz 0 (WAL_mem_ord 0))) s))
          have hp₀_W' : (p₀ : ℤ) • W' = (q : ℤ) • (star z₁ * w₀ * z₂) := by
            have h1 : W' = (p₀ : ℚ)⁻¹ • (star z₁ * (v₁ * (u₁ + s • (u₂ * WAL))) * z₂) := hW_conj s
            have h2 := congrArg ((p₀ : ℚ) • ·) h1
            simp only [smul_smul, mul_inv_cancel₀ hp₀_ne0, one_smul] at h2
            rw [hw₀_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h2
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, h2]
          have hcop_pq : Nat.Coprime p₀ q := by
            have hcop_PQ : IsCoprime P₀ Q := isCoprime_of_mem_primeDiscrsOf hD_fund hP₀ hQ (Ne.symm hQP)
            have hP₀_abs := (primeDiscrsOf_odd_props hn_sq hn8 hD_fund hP₀).2.2.1
            have := Int.isCoprime_iff_nat_coprime.mp hcop_PQ
            rwa [hP₀_abs, hQ_natAbs] at this
          have hcop_pq_z : IsCoprime (p₀ : ℤ) (q : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop_pq)
          obtain ⟨a_bez, b_bez, hab⟩ := hcop_pq_z
          refine ⟨a_bez • (star z₁ * w₀ * z₂) + b_bez • W',
            hurwitz.add_mem
              (hurwitz.zsmul_mem (hurwitz.mul_mem (hurwitz.mul_mem
                (star_mem_hurwitz (bimod_le_hurwitz _ _ hz₁_b)) hw₀_hur)
                (bimod_le_hurwitz _ _ hz₂_b)) a_bez)
              (hurwitz.zsmul_mem hW'_hur b_bez), ?_⟩
          calc W' = (1 : ℤ) • W' := (one_zsmul W').symm
            _ = (a_bez * (p₀ : ℤ) + b_bez * (q : ℤ)) • W' := by rw [hab]
            _ = a_bez • ((p₀ : ℤ) • W') + b_bez • ((q : ℤ) • W') := by
                  rw [add_zsmul, mul_zsmul, mul_zsmul]
            _ = (q : ℤ) • (a_bez • (star z₁ * w₀ * z₂) + b_bez • W') := by
                  rw [hp₀_W', smul_add, smul_comm a_bez, smul_comm b_bez]
      -- Apply `Finset.card_le_card_of_injOn`!
      refine Finset.card_le_card_of_injOn T_map ?_ (fun a₁ _ a₂ _ h ↦ hT_inj h)
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hT_sig a, ha]
    -- Hence ALL sign-pattern fibers have EQUAL cardinality!
    have hfib_eq : ∀ σ : ↥S_notT → Bool,
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hflip_eq : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
        intro P₀ σ
        refine le_antisymm (hflip_le P₀ σ) ?_
        have h2 := hflip_le P₀ (Function.update σ P₀ !(σ P₀))
        have hinv : Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
            (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)) = σ := by
          funext Q
          by_cases hQ : Q = P₀
          · subst hQ; simp
          · simp [Function.update_of_ne hQ]
        have h2' : (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ (Bool.not (σ P₀)))).card ≤
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
              (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)))).card := h2
        rw [hinv] at h2'
        exact h2'
      -- Induct on the number of coordinates where `σ P ≠ true`!
      have hind : ∀ (s : Finset ↥S_notT) (σ : ↥S_notT → Bool),
          (∀ P, σ P = false → P ∈ s) →
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro σ hσ
          have htrue : σ = fun _ ↦ true := by
            funext P
            cases h : σ P
            · exact absurd (hσ P h) (Finset.notMem_empty P)
            · rfl
          rw [htrue]
        | @insert P₀ s hP₀_not ih =>
          intro σ hσ
          by_cases hval : σ P₀ = true
          · refine ih σ fun P hPf ↦ ?_
            rcases Finset.mem_insert.mp (hσ P hPf) with rfl | hs
            · rw [hval] at hPf; exact absurd hPf (by decide)
            · exact hs
          · have hfalse : σ P₀ = false := Bool.eq_false_iff.mpr hval
            rw [hflip_eq P₀ σ]
            refine ih (Function.update σ P₀ !(σ P₀)) fun P hPf ↦ ?_
            by_cases hP : P = P₀
            · subst hP; simp [hfalse] at hPf
            · rw [Function.update_of_ne hP] at hPf
              exact (Finset.mem_insert.mp (hσ P hPf)).resolve_left hP
      exact fun σ ↦ hind Finset.univ σ (fun _ _ ↦ Finset.mem_univ _)
    -- Sum over all `2^|S_notT|` sign patterns `σ`!
    have htotal : Fintype.card All =
        2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hpart : Fintype.card All =
          ∑ σ : ↥S_notT → Bool, (Finset.univ.filter (fun a : All ↦ sig a = σ)).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro σ₁ _ σ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      rw [hpart, Finset.sum_congr rfl fun σ _ ↦ hfib_eq σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul]
    have hAll_card : Fintype.card All =
        G2.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
      let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ Fintype.ofFinite ↥(Uset g.1)
      have hF : Fintype.card All = ∑ g : ↥G2, Fintype.card ↥(Uset g.1) := by
        convert Fintype.card_sigma
      have hterm'' : ∀ g : ↥G2, Fintype.card ↥(Uset g.1) =
          wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂ := by
        intro g
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact (hU_card g.1 g.2).2
      rw [hF, Finset.sum_congr rfl fun g _ ↦ hterm'' g, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul]
    -- Combine `2 * G2.card = 2^t = 2^|T| * 2^|S_notT|`!
    have h2G2 : 2 * G2.card = 2 ^ (primeDiscrsOf hD_fund).card :=
      two_mul_card_twoTorsion_eq_two_pow hn_sq hn8 hD_fund
    have hpow_split : (primeDiscrsOf hD_fund).card = T.card + S_notT.card := by
      have hsub : T ⊆ primeDiscrsOf hD_fund := Finset.filter_subset _ _
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change (primeDiscrsOf hD_fund).card = T.card + (primeDiscrsOf hD_fund \ T).card
      omega
    have hglue_nat : 2 * (∑ g ∈ G2, (GlueSet g).ncard) =
        2 ^ T.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
      have h1 : 2 ^ S_notT.card * (2 * ∑ g ∈ G2, (GlueSet g).ncard) =
          2 ^ S_notT.card * (2 ^ T.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂)) := by
        calc 2 ^ S_notT.card * (2 * ∑ g ∈ G2, (GlueSet g).ncard)
            = 2 * (2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card) := by
                rw [hsum_glue_eq]; ring
          _ = 2 * Fintype.card All := by rw [htotal]
          _ = (2 * G2.card) * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
                rw [hAll_card]; ring
          _ = 2 ^ (T.card + S_notT.card) * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂) := by
                rw [h2G2, hpow_split]
          _ = 2 ^ S_notT.card * (2 ^ T.card * (wK ^ 2 * idealClassCountNeg C₁ n₁ * idealClassCountNeg C₂ n₂)) := by
                rw [pow_add]; ring
      exact mul_left_cancel₀ (pow_ne_zero S_notT.card (by decide : 2 ≠ 0)) h1
    have hglue_c : (2 : ℂ) * (∑ g ∈ G2, ((GlueSet g).ncard : ℂ)) =
        (2 : ℂ) ^ T.card * ((wK : ℂ) ^ 2 * (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hglue_nat
    change (2 / (wK : ℂ) ^ 2) * ∑ g ∈ G2, ((GlueSet g).ncard : ℂ) = _
    field_simp [hwK_ne]
    calc (2 : ℂ) * ∑ g ∈ G2, ((GlueSet g).ncard : ℂ)
        = (2 : ℂ) ^ T.card * ((wK : ℂ) ^ 2 * (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ)) := hglue_c
      _ = (wK : ℂ) ^ 2 * (2 : ℂ) ^ T.card * (idealClassCountNeg C₁ n₁ : ℂ) * (idealClassCountNeg C₂ n₂ : ℂ) := by ring
  · -- `¬ IsSquare (C₁ * C₂ * C_W⁻¹)`: `Fiber` is empty!
    rw [ite_eq_right hsq, mul_zero]
    have hempty : Fiber = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hAB
      simp only [Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      apply hsq
      refine ⟨A⁻¹, ?_⟩
      calc C₁ * C₂ * C_W⁻¹ = (B * A⁻¹) * (B⁻¹ * C_W * A⁻¹) * C_W⁻¹ := by rw [hAB.1, hAB.2]
        _ = (B * B⁻¹) * (C_W * C_W⁻¹) * (A⁻¹ * A⁻¹) := by ac_rfl
        _ = A⁻¹ * A⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    rw [hempty, Finset.sum_empty, mul_zero]

end GrossProp64

/-! ## Section 5d: Public headline theorem (Gross 1987, Proposition 6.4 at level 32) -/

/-- **Gross (1987), Proposition 6.4 at level `N = 32`** for all squarefree `n ≡ 3 (mod 8)`:
the `m`-th Fourier coefficient of the weight-3/2 Gross theta series `grossTheta32 (e₁(n)/6) (e₂(n)/2)`
equals the global trace formula `grossTraceRHS 32 hD_fund m`. -/
theorem coeff32_grossTheta32_eq_grossTraceRHS {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3) (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)))
    [NeZero (-(n : ℤ)).natAbs] (m : ℕ) :
    coeff32 m (grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2)) =
      grossTraceRHS 32 hD_fund m := by
  by_cases hm0 : m = 0
  · subst hm0
    have hsc : grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) =
        (((if n = 3 then (3 : ℂ) else 1) ^ 2)⁻¹ •
          grossTheta32 ((e1 n : ℚ) * (if n = 3 then 3 else 1) / 6)
            ((e2 n : ℚ) * (if n = 3 then 3 else 1) / 2)) :=
      (grossTheta32_scale n).symm
    rw [hsc]
    have h0 := coeff32_zero_grossTheta32_eq_grossTraceRHS hn_sq hn8 hD_fund
    convert h0
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hn_pos : 0 < n := by omega
    have hD_neg : -(n : ℤ) < 0 := by omega
    have : Fact (¬ IsSquare (-(n : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg hn_pos⟩
    have : Fact (¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ)) := ⟨not_isSquare_rat_neg hn_pos⟩
    let : Finite (X n) := X_finite hn8
    let : Fintype (X n) := Fintype.ofFinite (X n)
    have hX_nonempty : Nonempty (X n) := by
      have hcard := natCard_X_eq_classNumber hn_sq hn8
      have hpos : 0 < Nat.card (X n) := by rw [hcard]; exact Fintype.card_pos
      exact (Nat.card_pos_iff.mp hpos).1
    obtain ⟨x₀⟩ := hX_nonempty
    rw [coeff32_eq_sum_X_X hn_sq hn8 m]
    -- Partition `{b ∈ bimod i j | nrd b = m}` into `bMinus = 0`, `bPlus = 0`, and interior `n₁`!
    set I_int := (Finset.Icc 1 (m * n - 1)).filter (fun n₁ ↦ 32 ∣ m * n - n₁)
    have hpart_b : ∀ x₁ x₂ : X n,
        ({b ∈ bimod x₁.out.1 x₂.out.1 | nrd b = (m : ℚ)}.ncard : ℂ) =
          ({b ∈ bimod x₁.out.1 x₂.out.1 |
            nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) +
          ({b ∈ bimod x₁.out.1 x₂.out.1 |
            nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b = 0}.ncard : ℂ) +
          ∑ n₁ ∈ I_int,
            ({b ∈ bimod x₁.out.1 x₂.out.1 |
              nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) := by
      intro x₁ x₂
      set i := x₁.out.1; set j := x₂.out.1
      set q₁ := x₁.out.2.1; set q₂ := x₂.out.2.1
      set S := {b ∈ bimod i j | nrd b = (m : ℚ)}
      set S0 := {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bMinus (-(n : ℤ)) q₁ q₂ b = 0}
      set S1 := {b ∈ bimod i j | nrd b = (m : ℚ) ∧ bPlus (-(n : ℤ)) q₁ q₂ b = 0}
      set Sint : ℕ → Set B2 := fun n₁ ↦
        {b ∈ bimod i j | nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ)}
      have hfinS : S.Finite := bimod_shell_finite i j m
      have hS_nat : S.ncard = S0.ncard + S1.ncard + ∑ n₁ ∈ I_int, (Sint n₁).ncard := by
        -- Show `S = S0 ∪ S1 ∪ ⋃ n₁ ∈ I_int, Sint n₁`, pairwise disjoint!
        have hdisj01 : Disjoint S0 S1 := by
          rw [Set.disjoint_left]
          rintro b ⟨hb, hnb, hbm0⟩ ⟨_, _, hbp0⟩
          have hb0 : b = 0 := by rw [← bPlus_add_bMinus (-(n : ℤ)) q₁ q₂ b, hbp0, hbm0, add_zero]
          rw [hb0] at hnb; simp [nrd] at hnb; exact hm0 (by exact_mod_cast hnb.symm)
        have hdisj_int : Set.PairwiseDisjoint (I_int : Set ℕ) Sint := by
          intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          rintro x ⟨_, _, hxa⟩ ⟨_, _, hxb⟩
          have h1 : (a : ℚ) / (n : ℚ) = (b : ℚ) / (n : ℚ) := hxa.symm.trans hxb
          have h2 : (a : ℚ) = (b : ℚ) := by
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            field_simp [hn_ne] at h1; linarith
          exact hab (by exact_mod_cast h2)
        have hdisj0_int : Disjoint S0 (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁) := by
          rw [Set.disjoint_iUnion₂_right]
          intro n₁ hn₁
          rw [Set.disjoint_left]
          rintro b ⟨_, hnb, hbm0⟩ ⟨_, _, hnbp⟩
          have hbp : bPlus (-(n : ℤ)) q₁ q₂ b = b := by
            have h := bPlus_add_bMinus (-(n : ℤ)) q₁ q₂ b; rw [hbm0, add_zero] at h; exact h
          rw [hbp, hnb] at hnbp
          have h1 : (n₁ : ℚ) = (m : ℚ) * (n : ℚ) := by
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            field_simp [hn_ne] at hnbp; linarith
          have h2 : n₁ = m * n := by exact_mod_cast (by push_cast; exact h1 : (n₁ : ℚ) = ((m * n : ℕ) : ℚ))
          have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1).2
          have : 1 ≤ m * n := Nat.mul_pos hm_pos hn_pos
          omega
        have hdisj1_int : Disjoint S1 (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁) := by
          rw [Set.disjoint_iUnion₂_right]
          intro n₁ hn₁
          rw [Set.disjoint_left]
          rintro b ⟨_, _, hbp0⟩ ⟨_, _, hnbp⟩
          rw [hbp0] at hnbp; simp [nrd] at hnbp
          have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have h1 : (n₁ : ℚ) = 0 := by field_simp [hn_ne] at hnbp; linarith
          have h2 : n₁ = 0 := by exact_mod_cast h1
          have hge := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1).1
          omega
        have hunion : S = S0 ∪ S1 ∪ ⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁ := by
          ext b
          simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe]
          constructor
          · rintro ⟨hb, hnb⟩
            obtain ⟨n₁, hn₁_eq⟩ := nrd_bPlus_eq_nat (by omega) x₁.out.2.2.1 x₂.out.2.2.1 hb
            obtain ⟨n₂, hn₂_eq⟩ := nrd_bMinus_eq_32_mul_nat hn8 x₁.out.2.2 x₂.out.2.2 hb
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            have hn₁_div : nrd (bPlus (-(n : ℤ)) q₁ q₂ b) = (n₁ : ℚ) / (n : ℚ) :=
              eq_div_of_mul_eq hn_ne (by rw [mul_comm]; exact hn₁_eq)
            have hn₂_div : nrd (bMinus (-(n : ℤ)) q₁ q₂ b) = 32 * (n₂ : ℚ) / (n : ℚ) :=
              eq_div_of_mul_eq hn_ne (by rw [mul_comm]; exact hn₂_eq)
            have hadd := nrd_bPlus_add_bMinus hD_neg x₁.out.2.2.1 x₂.out.2.2.1 b
            rw [hnb, hn₁_div, hn₂_div] at hadd
            have hsum_nat : n₁ + 32 * n₂ = m * n := by
              have hq : ((n₁ + 32 * n₂ : ℕ) : ℚ) = ((m * n : ℕ) : ℚ) := by
                push_cast; field_simp [hn_ne] at hadd; linarith
              exact_mod_cast hq
            by_cases hn₂0 : n₂ = 0
            · left; left; refine ⟨hb, hnb, ?_⟩
              rw [hn₂0] at hn₂_div; simp at hn₂_div
              have h0 : (bMinus (-(n : ℤ)) q₁ q₂ b).re ^ 2 + (bMinus (-(n : ℤ)) q₁ q₂ b).imI ^ 2 +
                  (bMinus (-(n : ℤ)) q₁ q₂ b).imJ ^ 2 + (bMinus (-(n : ℤ)) q₁ q₂ b).imK ^ 2 = 0 := by
                simpa [nrd] using hn₂_div
              ext <;> simp <;> nlinarith [sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).re,
                sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).imI,
                sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).imJ,
                sq_nonneg (bMinus (-(n : ℤ)) q₁ q₂ b).imK]
            · by_cases hn₁0 : n₁ = 0
              · left; right; refine ⟨hb, hnb, ?_⟩
                rw [hn₁0] at hn₁_div; simp at hn₁_div
                have h0 : (bPlus (-(n : ℤ)) q₁ q₂ b).re ^ 2 + (bPlus (-(n : ℤ)) q₁ q₂ b).imI ^ 2 +
                    (bPlus (-(n : ℤ)) q₁ q₂ b).imJ ^ 2 + (bPlus (-(n : ℤ)) q₁ q₂ b).imK ^ 2 = 0 := by
                  simpa [nrd] using hn₁_div
                ext <;> simp <;> nlinarith [sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).re,
                  sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).imI,
                  sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).imJ,
                  sq_nonneg (bPlus (-(n : ℤ)) q₁ q₂ b).imK]
              · right
                refine ⟨n₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨n₂, by omega⟩⟩,
                  hb, hnb, hn₁_div⟩
          · rintro ((⟨hb, hnb, _⟩ | ⟨hb, hnb, _⟩) | ⟨_, _, hb, hnb, _⟩) <;> exact ⟨hb, hnb⟩
        have hfin0 : S0.Finite := hfinS.subset fun _ h ↦ ⟨h.1, h.2.1⟩
        have hfin1 : S1.Finite := hfinS.subset fun _ h ↦ ⟨h.1, h.2.1⟩
        have hfin_int : ∀ n₁ ∈ I_int, (Sint n₁).Finite := fun _ _ ↦ hfinS.subset fun _ h ↦ ⟨h.1, h.2.1⟩
        have hfin_u : (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁).Finite :=
          I_int.finite_toSet.biUnion fun n₁ hn₁ ↦ hfin_int n₁ (Finset.mem_coe.mp hn₁)
        have hncard_u : (⋃ n₁ ∈ (I_int : Set ℕ), Sint n₁).ncard = ∑ n₁ ∈ I_int, (Sint n₁).ncard := by
          have hbi : ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) Sint →
              (∀ k ∈ s, (Sint k).Finite) → (⋃ k ∈ (s : Set ℕ), Sint k).ncard = ∑ k ∈ s, (Sint k).ncard := by
            intro s
            induction s using Finset.induction with
            | empty => intros; simp
            | @insert a s ha ih =>
              intro hd hf
              rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
              have hd_a : Disjoint (Sint a) (⋃ k ∈ (s : Set ℕ), Sint k) := by
                rw [Set.disjoint_iUnion₂_right]
                intro k hk
                exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
                  (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hk)))
                  (fun h ↦ ha (h ▸ Finset.mem_coe.mp hk))
              have hfu : (⋃ k ∈ (s : Set ℕ), Sint k).Finite :=
                s.finite_toSet.biUnion fun k hk ↦ hf k (Finset.mem_insert_of_mem (Finset.mem_coe.mp hk))
              rw [Set.ncard_union_eq hd_a (hf a (Finset.mem_insert_self a s)) hfu,
                ih (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
                  (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]
          exact hbi I_int hdisj_int hfin_int
        rw [hunion, Set.ncard_union_eq (Disjoint.union_left hdisj0_int hdisj1_int) (hfin0.union hfin1) hfin_u,
          Set.ncard_union_eq hdisj01 hfin0 hfin1, hncard_u]
      exact_mod_cast hS_nat
    simp_rw [hpart_b, Finset.sum_add_distrib, mul_add]
    rw [sum_boundary_n2_zero hn_sq hn8 hD_fund hm_pos,
      sum_boundary_n1_zero hn_sq hn8 hD_fund hm_pos]
    rw [grossTraceRHS, ite_eq_right hm0]
    congr 1
    -- Swap `∑ x₁, ∑ x₂, ∑ n₁ ∈ I_int` to `∑ n₁ ∈ I_int, ∑ x₁, ∑ x₂` and apply `interior_sum_eq_classPairs`!
    have hswap : (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
        ∑ x₁ : X n, ∑ x₂ : X n, ∑ n₁ ∈ I_int,
          ({b ∈ bimod x₁.out.1 x₂.out.1 |
            nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) =
        ∑ n₁ ∈ I_int,
          (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (-(n : ℤ) : ℚ) 0))ˣ : ℂ) ^ 2) *
            ∑ x₁ : X n, ∑ x₂ : X n,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) := by
      rw [← Finset.mul_sum]
      congr 1
      calc ∑ x₁ : X n, ∑ x₂ : X n, ∑ n₁ ∈ I_int,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ)
          = ∑ x₁ : X n, ∑ n₁ ∈ I_int, ∑ x₂ : X n,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ n₁ ∈ I_int, ∑ x₁ : X n, ∑ x₂ : X n,
              ({b ∈ bimod x₁.out.1 x₂.out.1 |
                nrd b = (m : ℚ) ∧ nrd (bPlus (-(n : ℤ)) x₁.out.2.1 x₂.out.2.1 b) = (n₁ : ℚ) / (n : ℚ)}.ncard : ℂ) :=
              Finset.sum_comm
    rw [hswap, grossTraceInterior_eq_sum_classPairs hn_sq hn8 hD_fund x₀ hm_pos]
    exact Finset.sum_congr rfl fun n₁ hn₁ ↦
      interior_sum_eq_classPairs hn_sq hn8 hD_fund x₀ hm_pos hn₁

end TauTrack.GrossZagier.GrossHeightTunnell
