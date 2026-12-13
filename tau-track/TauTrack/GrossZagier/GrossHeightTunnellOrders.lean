module

public import TauTrack.GrossZagier.TunnellQuaternions
public import TauTrack.GrossZagier.GrossGenus
public import TauTrack.GrossZagier.GrossTraceLocal
public import TauTrack.HurwitzQuaternions.HurwitzGauss
public import TauTrack.HurwitzQuaternions.ThreeSquaresMod8
public import TauTrack.HurwitzQuaternions.HurwitzEichler
public import Mathlib.Tactic

/-!
# Level-32 Pizer orders, bimodules, oriented embeddings, and `coeff32` expansion

Part 1 of the level-32 Gross Proposition 6.4 proof (`GrossHeightTunnell`):
fundamental discriminant `-n` for squarefree `n ≡ 3 (mod 8)`, the three-squares relation
`r₃(n) = 4(e₁(n) + 3 e₂(n))`, level-32 Pizer orders `R₁, R₂` and connecting bimodules,
oriented optimal embeddings `EmbPos`, orthogonal splitting, and the `coeff32` sum over bimodules.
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

lemma not_isSquare_rat_neg {n : ℕ} (hn : 0 < n) :
    ¬ IsSquare ((-(n : ℤ) : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have hneg : ((-(n : ℤ) : ℤ) : ℚ) < 0 := by exact_mod_cast (by omega : -(n : ℤ) < 0)
  linarith

lemma not_isSquare_int_neg {n : ℕ} (hn : 0 < n) :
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

lemma dvd_128_nrd_R1_unified (a₁ a₂ u₁ u₂ u₃ v₁ v₂ v₃ r s m₀ : ℤ) (cb : Fin 4 → ℤ)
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

lemma sqD_coords_R1 {n : ℕ} (hn8 : n % 8 = 3) {q : B2} (hq : q ∈ EmbPos n 0) :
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

lemma sqD_coords_R2_conj {n : ℕ} (hn8 : n % 8 = 3) {q : B2} (hq : q ∈ EmbPos n 1) :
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

lemma embPos0_ncard {n : ℕ} (hn8 : n % 8 = 3) :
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

lemma mem_R2_of_E2 {n x y z : ℤ} (hn2 : n % 2 = 1) (hx2 : x % 2 = 1)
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

lemma sqD_half (n x y z : ℤ) :
    sqD (-n) ((1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - (n : ℚ) • (1 : B2))) =
      ⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ := by
  simp only [sqD]; ext <;> simp

lemma emb_half (n x y z : ℤ) (hsum : x ^ 2 + y ^ 2 + z ^ 2 = n) :
    let q : B2 := (1 / 2 : ℚ) • (⟨0, (x : ℚ), (y : ℚ), (z : ℚ)⟩ - (n : ℚ) • (1 : B2))
    q * q - ((-n : ℤ) : ℚ) • q + ((((-n : ℤ) ^ 2 - (-n : ℤ)) / 4 : ℚ) : B2) = 0 := by
  intro q
  have hsumq : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 = (n : ℚ) := by exact_mod_cast hsum
  ext
  · simp [q]; linear_combination -hsumq / 4
  · simp [q]; ring
  · simp [q]; ring
  · simp [q]; ring

lemma he2_half_ncard {n : ℕ} (hn8 : n % 8 = 3) :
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

lemma embPos1_ncard {n : ℕ} (hn8 : n % 8 = 3) :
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

lemma repNum_eq_ncard_of_basis (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm)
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

lemma gramR1_repNum_eq (m : ℕ) :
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

lemma gramR2_repNum_eq (m : ℕ) :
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

lemma gramI12_repNum_eq (m : ℕ) :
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

lemma bimod01_ncard_eq_10 (m : ℕ) :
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

lemma bimod_shell_finite (i j : Fin 2) (m : ℕ) :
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

def wOrd (i : Fin 2) : ℕ := if i = 0 then 3 else 1

lemma coeff32_grossTheta32_eq_sum_bimod {n : ℕ} (hn8 : n % 8 = 3) (m : ℕ) :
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

end TauTrack.GrossZagier.GrossHeightTunnell
