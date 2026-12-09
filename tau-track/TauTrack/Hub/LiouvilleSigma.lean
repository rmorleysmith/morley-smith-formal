module

public import TauTrack.Hub.LiouvilleTwelve
public import TauTrack.LatticeLadder.CubicSystem

/-!
# Liouville's formula for `x² + y² + 3z² + 3w²` with divisor sums

`three_mul_ncard_Q` (`LiouvilleTwelve`) gives `3·#Q(n) = #T(n) − 2·#T(n/2) + 4·#T(n/4)`, where `T(m)` counts
`ℤ[ρ]²` by norm. Here `#T(m)` is the `m`-th coefficient of `a(q)²` (`a = Θ_hex`), and S56's
`thetaHex_sq` (`a² = 1 + 12S − 36S(x³)`) gives `#T(m) = 12σ(m) − 36σ(m/3)`. So, for `n ≥ 1`,

  `#{x² + y² + 3z² + 3w² = n} = 4σ(n) − 8σ(n/2) − 12σ(n/3) + 16σ(n/4) + 24σ(n/6) − 48σ(n/12)`

(Liouville), where `σ(n/d) = 0` unless `d ∣ n` (`liouville_twelve`).
-/

@[expose] public section

namespace TauTrack.Hub.LiouvilleTwelve

open PowerSeries Finset TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.LatticeLadder TauTrack.Hub.HexFrameCount

/-- `σ(n/d)`, zero unless `d ∣ n`. -/
def sig (d n : ℕ) : ℤ := if d ∣ n then ∑ e ∈ (n / d).divisors, (e : ℤ) else 0

/-- Elements of `ℤ[ρ]` of norm `i`. -/
def Nset (i : ℤ) : Set (ℤ × ℤ) := {z | Nm z = i}

theorem Nset_finite (i : ℤ) : (Nset i).Finite := by
  refine ((Set.finite_Icc (-(2 * i)) (2 * i)).prod (Set.finite_Icc (-(2 * i)) (2 * i))).subset ?_
  rintro ⟨x, y⟩ h
  simp only [Nset, Set.mem_ofPred_eq] at h
  have h1 := sq_le_two_Nm (x, y)
  simp only [h] at h1
  have := Int.le_self_sq x; have := Int.le_self_sq y
  have := Int.le_self_sq (-x); have := Int.le_self_sq (-y)
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- `#{Nm z = N}` is the `N`-th coefficient of `Θ_hex`: `(x, y) ↦ (2x − y, y)`. -/
theorem ncard_Nset (N : ℕ) : ((Nset N).ncard : ℤ) = coeff N thetaHex := by
  have hb : Set.BijOn (fun z : ℤ × ℤ => (2 * z.1 - z.2, z.2)) (Nset N) (hexSq N) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ h
      simp only [Nset, Set.mem_ofPred_eq, Nm] at h
      simp only [hexSq, Set.mem_ofPred_eq]
      rw [← h]; ring
    · rintro ⟨x, y⟩ - ⟨x', y'⟩ - e
      simp only [Prod.mk.injEq] at e ⊢
      omega
    · rintro ⟨X, Y⟩ h
      simp only [hexSq, Set.mem_ofPred_eq] at h
      have hp := hex_parity h
      rw [Int.even_iff] at hp
      obtain ⟨x, hx⟩ : ∃ x, X + Y = 2 * x := ⟨(X + Y) / 2, by omega⟩
      refine ⟨(x, Y), ?_, ?_⟩
      · simp only [Nset, Set.mem_ofPred_eq, Nm]
        have hX : X = 2 * x - Y := by omega
        subst hX
        exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination h)
      · refine Prod.ext ?_ rfl
        dsimp only
        omega
  have hn : (Nset N).ncard = (hexSq N).ncard := by
    rw [← hb.image_eq, hb.injOn.ncard_image]
  rw [coeff_thetaHex, hn, ← finsum_one, Nat.cast_finsum_mem (hexSq_finite _)]
  simp only [Nat.cast_one]
  rfl

/-- **Convolution.** `#T(m) = Σ_{i + j = m} #{Nm = i}·#{Nm = j}`. -/
theorem card_Tf_eq_sum (m : ℕ) :
    ((Tf m).card : ℤ) = ∑ ij ∈ antidiagonal m, ((Nset ij.1).ncard : ℤ) * (Nset ij.2).ncard := by
  have hset : Tf m = (antidiagonal m).biUnion
      (fun ij => (Nset_finite ij.1).toFinset ×ˢ (Nset_finite ij.2).toFinset) := by
    ext ⟨z, w⟩
    simp only [mem_Tf, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product,
      Set.Finite.mem_toFinset, Nset, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 := Nm_nonneg z
      have h2 := Nm_nonneg w
      refine ⟨((Nm z).toNat, (Nm w).toNat), ?_, ?_, ?_⟩ <;> simp <;> omega
    · rintro ⟨⟨i, j⟩, hij, h1, h2⟩
      simp only at hij h1 h2
      rw [h1, h2]; exact_mod_cast hij
  rw [hset, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Finset.card_product, Nat.cast_mul, Set.ncard_eq_toFinset_card _ (Nset_finite _),
      Set.ncard_eq_toFinset_card _ (Nset_finite _)]
  · intro ij hij kl hkl hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨z, w⟩ h1 h2
    simp only [Finset.mem_product, Set.Finite.mem_toFinset, Nset, Set.mem_ofPred_eq] at h1 h2
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hij hkl
    apply hne
    have e1 : ij.1 = kl.1 := by exact_mod_cast h1.1.symm.trans h2.1
    exact Prod.ext e1 (by omega)

/-- **`#T(m) = 12σ(m) − 36σ(m/3)`** for `m ≥ 1`, from `a² = 1 + 12S − 36S(x³)`. -/
theorem card_Tf_sigma {m : ℕ} (hm : m ≠ 0) :
    ((Tf m).card : ℤ) = 12 * sig 1 m - 36 * sig 3 m := by
  rw [card_Tf_eq_sum]
  have h := congrArg (coeff m) thetaHex_sq
  rw [pow_two, coeff_mul] at h
  simp_rw [ncard_Nset]
  rw [h]
  simp only [map_add, map_sub, coeff_one, ite_eq_right hm]
  rw [show (12 : ℤ⟦X⟧) = C 12 by rfl, show (36 : ℤ⟦X⟧) = C 36 by rfl, coeff_C_mul, coeff_C_mul,
    coeff_expand, coeff_sigmaS, sig, sig]
  simp only [one_dvd, ite_true, Nat.div_one]
  split_ifs with h3
  · rw [coeff_sigmaS]; ring
  · ring

theorem sig_comp {n d e : ℕ} :
    (if d ∣ n then sig e (n / d) else 0) = sig (d * e) n := by
  unfold sig
  by_cases hd : d ∣ n
  · rw [ite_eq_left hd]
    by_cases he : e ∣ n / d
    · have hde : d * e ∣ n := (Nat.dvd_div_iff_mul_dvd hd).1 he
      rw [ite_eq_left he, ite_eq_left hde, Nat.div_div_eq_div_mul]
    · have hde : ¬ d * e ∣ n := fun h => he ((Nat.dvd_div_iff_mul_dvd hd).2 h)
      rw [ite_eq_right he, ite_eq_right hde]
  · have hde : ¬ d * e ∣ n := fun h => hd (dvd_trans (dvd_mul_right d e) h)
    rw [ite_eq_right hd, ite_eq_right hde]

/-- **Liouville's formula.** For `n ≥ 1`,
`#{x² + y² + 3z² + 3w² = n} = 4σ(n) − 8σ(n/2) − 12σ(n/3) + 16σ(n/4) + 24σ(n/6) − 48σ(n/12)`. -/
theorem liouville_twelve {n : ℕ} (hn : n ≠ 0) :
    ((Q n).ncard : ℤ) = 4 * sig 1 n - 8 * sig 2 n - 12 * sig 3 n + 16 * sig 4 n + 24 * sig 6 n -
      48 * sig 12 n := by
  have h := three_mul_ncard_Q n
  have hc := congrArg (fun k : ℕ => (k : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
  have e2 : (if (2 : ℤ) ∣ (n : ℤ) then ((Tf ((n : ℤ) / 2)).card : ℤ) else 0) =
      if 2 ∣ n then 12 * sig 1 (n / 2) - 36 * sig 3 (n / 2) else 0 := by
    by_cases h2 : 2 ∣ n
    · rw [ite_eq_left (by exact_mod_cast h2), ite_eq_left h2, show (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) by push_cast; rfl,
        card_Tf_sigma (by omega)]
    · rw [ite_eq_right (by exact_mod_cast h2), ite_eq_right h2]
  have e4 : (if (4 : ℤ) ∣ (n : ℤ) then ((Tf ((n : ℤ) / 4)).card : ℤ) else 0) =
      if 4 ∣ n then 12 * sig 1 (n / 4) - 36 * sig 3 (n / 4) else 0 := by
    by_cases h4 : 4 ∣ n
    · rw [ite_eq_left (by exact_mod_cast h4), ite_eq_left h4, show (n : ℤ) / 4 = ((n / 4 : ℕ) : ℤ) by push_cast; rfl,
        card_Tf_sigma (by omega)]
    · rw [ite_eq_right (by exact_mod_cast h4), ite_eq_right h4]
  have c2 : (if 2 ∣ n then 12 * sig 1 (n / 2) - 36 * sig 3 (n / 2) else 0) =
      12 * sig 2 n - 36 * sig 6 n := by
    have a := sig_comp (n := n) (d := 2) (e := 1)
    have b := sig_comp (n := n) (d := 2) (e := 3)
    split_ifs at a b ⊢ with h2
    · rw [a, b]
    · rw [← a, ← b]; ring
  have c4 : (if 4 ∣ n then 12 * sig 1 (n / 4) - 36 * sig 3 (n / 4) else 0) =
      12 * sig 4 n - 36 * sig 12 n := by
    have a := sig_comp (n := n) (d := 4) (e := 1)
    have b := sig_comp (n := n) (d := 4) (e := 3)
    split_ifs at a b ⊢ with h4
    · rw [a, b]
    · rw [← a, ← b]; ring
  have hT := card_Tf_sigma hn
  push_cast at hc
  rw [e2, e4, c2, c4, hT] at hc
  linarith

end TauTrack.Hub.LiouvilleTwelve
