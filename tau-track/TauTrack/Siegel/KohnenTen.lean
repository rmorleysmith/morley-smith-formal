module

public import TauTrack.Siegel.JacobiDimOne

/-!
# `χ₁₀` is a Hecke eigenform: Kohnen's relation for `φ_{10,1}`, unconditionally

`hecke_chiTen` (in `PhiTenForm.lean`) gave `T(p)χ₁₀ = (a + p⁹ + p⁸)χ₁₀` once the coefficients
`c₀(N)` of `φ_{10,1}` satisfy Kohnen's `T(p²)` relation with eigenvalue `a`. Here that relation is
proved, for every prime `p`, from `J^cusp_{10,1} = ℂ φ_{10,1}` (`JacobiDimOne.lean`).

* `heckeRHS_maassA_one`: the coefficient of `T(p)F` at `(n, r, 1)`, for `F` with Maass coefficients
  `A = maassA k c`, is Kohnen's operator on `c` at `D = 4n − r²` plus `(p^{k−1} + p^{k−2}) c(D)`.
  Only the divisors `1, p` of `(pn, pr, p)` and of the neighbours `((n + rv + v²)/p, r + 2v, p)`
  occur; the neighbours are counted by `rootNum = 1 + (−D/p)` and `epsNum` (`MaassHecke.lean`).
* The first Fourier–Jacobi coefficient of `T(p)χ₁₀` is a Jacobi form of weight 10 and index 1 with
  these coefficients, so by dimension one they are `λ_p` times those of `φ_{10,1}`.
* **`kohnenEigen_phiC0`**: `c₀(p²N) + (−N/p) p⁸ c₀(N) + p¹⁷ c₀(N/p²) = a_p c₀(N)` with
  `a_p = c₀(3p²) + (−3/p) p⁸`.
* **`hecke_chiTen_eigen`**: **`T(p)χ₁₀ = (c₀(3p²) + (−3/p) p⁸ + p⁸ + p⁹) χ₁₀`** for every prime `p`.

`a_p` is the eigenvalue of the weight-18 newform attached to `φ_{10,1}` by the Shimura–Kohnen
correspondence (`a_2 = c₀(12) − 2⁸ = −528`). Credits: Maass (1979), Andrianov (1979),
Eichler–Zagier (1985) §6, Kohnen (1980).
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

/-- **Hecke at `m = 1` on Maass coefficients**, with no eigen hypothesis. -/
theorem heckeRHS_maassA_one {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) (hc4 : DiscSupported c)
    (n r : ℤ) :
    heckeRHS k p (maassA k c) n r 1 =
      c ((p : ℤ) ^ 2 * (4 * n - r ^ 2)) +
        (kronDisc (-(4 * n - r ^ 2)) p : ℂ) * (p : ℂ) ^ (k - 2) * c (4 * n - r ^ 2) +
        (p : ℂ) ^ (2 * k - 3) *
          (if (p : ℤ) ^ 2 ∣ 4 * n - r ^ 2 then c ((4 * n - r ^ 2) / (p : ℤ) ^ 2) else 0) +
        ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) * c (4 * n - r ^ 2) := by
  have hP0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprim : ¬ ((p : ℤ) ∣ n ∧ (p : ℤ) ∣ r ∧ (p : ℤ) ∣ 1) :=
    fun h ↦ (Nat.prime_iff_prime_int.mp hp).not_dvd_one h.2.2
  have hg' : Nat.Coprime p 1 := Nat.coprime_one_right p
  have hH : ∀ e : ℕ, Nat.Coprime p e → (Dvd3 (e : ℤ) (n, r, 1) ↔ e ∣ 1) := by
    intro e _
    constructor
    · intro h
      have : ((e : ℤ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h.2.2
      exact Int.natCast_dvd_natCast.mp this
    · intro h
      rw [Nat.dvd_one.mp h]
      simpa using dvd3_one (n, r, 1)
  have hT1 : maassA k c ((p : ℤ) * ((p : ℤ) ^ 0 * n), (p : ℤ) * ((p : ℤ) ^ 0 * r),
      (p : ℤ) * ((p : ℤ) ^ 0 * 1)) =
      ∑ e ∈ (1 : ℕ).divisors, ∑ i ∈ Finset.range (0 + 2), if i ≤ 0 + 1 then
        (e : ℂ) ^ (k - 1) * ((p : ℂ) ^ (k - 1)) ^ i *
          c ((p : ℤ) ^ (2 * (0 + 1 - i)) * (disc3 (n, r, 1) / (e : ℤ) ^ 2)) else 0 := by
    have h : ∀ x : ℤ, (p : ℤ) * ((p : ℤ) ^ 0 * x) = (p : ℤ) ^ (0 + 1) * x := fun x ↦ by ring
    rw [h, h, h]
    exact maassA_scaled hp k c hprim hg' hH 0 (0 + 1) le_rfl
  have e0 : heckeRHS k p (maassA k c) n r 1 =
      heckeRHS k p (maassA k c) ((p : ℤ) ^ 0 * n) ((p : ℤ) ^ 0 * r) ((p : ℤ) ^ 0 * 1) := by
    simp only [pow_zero, one_mul]
  rw [e0]
  unfold heckeRHS
  rw [hT1, T2_eq hp k c hprim hg' hH 0, add_assoc, nb_sum hp k c hprim hg' hH 0]
  rw [Nat.divisors_one, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [cntN_eq hp hprim 0 0 (by norm_num), cntN_eq hp hprim 0 1 (by norm_num)]
  norm_num
  have hd : disc3 (n, r, 1) = 4 * n - r ^ 2 := by unfold disc3; ring
  have hroot : (rootNum p n r 1 : ℂ) = 1 + (kronDisc (r ^ 2 - 4 * n) p : ℂ) := by
    have := rootNum_eq hp hprim
    rw [show r ^ 2 - 4 * n * 1 = r ^ 2 - 4 * n by ring] at this
    exact_mod_cast this
  have heps : (epsNum p n r 1 : ℂ) * c ((4 * n - r ^ 2) / (p : ℤ) ^ 2) =
      if (p : ℤ) ^ 2 ∣ 4 * n - r ^ 2 then c ((4 * n - r ^ 2) / (p : ℤ) ^ 2) else 0 := by
    by_cases hdiv : (p : ℤ) ^ 2 ∣ 4 * n - r ^ 2
    · rw [if_pos hdiv]
      by_cases hz : c ((4 * n - r ^ 2) / (p : ℤ) ^ 2) = 0
      · rw [hz, mul_zero]
      · have hm4 : (4 * n - r ^ 2) / (p : ℤ) ^ 2 % 4 = 0 ∨
            (4 * n - r ^ 2) / (p : ℤ) ^ 2 % 4 = 3 := by
          by_contra hcon; apply hz; apply hc4; omega
        have hε : epsNum p n r 1 = 1 :=
          epsNum_eq_one hp hprim (by simpa using hdiv) (by simpa using hm4)
        rw [hε]; simp
    · rw [if_neg hdiv]
      have hε : epsNum p n r 1 = 0 := by
        by_contra hne
        exact hdiv (by simpa using sq_dvd_disc_of_epsNum hne)
      rw [hε]; simp
  have hpow : (p : ℂ) ^ (k - 2) * (p : ℂ) ^ (k - 1) = (p : ℂ) ^ (2 * k - 3) := by
    rw [← zpow_add₀ hp0]; congr 1; ring
  rw [hd, hroot]
  have h2 : (p : ℂ) ^ (k - 2) * (epsNum p n r 1 : ℂ) *
      ((p : ℂ) ^ (k - 1) * c ((4 * n - r ^ 2) / (p : ℤ) ^ 2)) =
      (p : ℂ) ^ (2 * k - 3) * ((epsNum p n r 1 : ℂ) * c ((4 * n - r ^ 2) / (p : ℤ) ^ 2)) := by
    rw [← hpow]; ring
  rw [h2, heps]
  split_ifs <;> ring

/-- At `m = 1` the lift's coefficients `maassG` (zero unless `n > 0`) may be replaced by `maassA`. -/
theorem heckeRHS_maassG_one {p : ℕ} (hp : p.Prime) (k : ℤ) (c : ℤ → ℂ) (hneg : ∀ N ≤ 0, c N = 0)
    (n r : ℤ) : heckeRHS k p (maassG k c) n r 1 = heckeRHS k p (maassA k c) n r 1 := by
  have hPpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn1 : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  have hAz : ∀ t, disc3 t ≤ 0 → maassA k c t = 0 := fun t ht ↦
    maassA_eq_zero_of_disc_nonpos k hneg ht
  have hGz : ∀ t, disc3 t ≤ 0 → maassG k c t = 0 := fun t ht ↦ by
    unfold maassG; split_ifs
    · exact hAz t ht
    · rfl
  by_cases hD : disc3 (n, r, 1) ≤ 0
  · rw [heckeRHS_eq_zero hp k _ hGz hD, heckeRHS_eq_zero hp k _ hAz hD]
  push Not at hD
  have hD' : 0 < 4 * n * 1 - r ^ 2 := hD
  have hn : 0 < n := by nlinarith [sq_nonneg r]
  unfold heckeRHS
  have h1 : maassG k c ((p : ℤ) * n, (p : ℤ) * r, (p : ℤ) * 1) =
      maassA k c ((p : ℤ) * n, (p : ℤ) * r, (p : ℤ) * 1) := by
    unfold maassG; rw [if_pos (mul_pos hPpos hn)]
  rw [h1]
  simp only [hn1, and_false, if_false]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · unfold maassG
    rw [if_pos ((pos_ediv_iff hPpos h).mpr ((pos_iff_of_disc_pos hD' v).mpr hn))]
  · rfl

/-- `c₀'(N)`: Kohnen's `T(p²)` on `c₀ = c₀^{φ_{10,1}}` at `N`, plus `(p⁹ + p⁸) c₀(N)`; the
coefficients of the first Fourier–Jacobi coefficient of `T(p)χ₁₀`. -/
noncomputable def kohnenTen (p : ℕ) (N : ℤ) : ℂ :=
  discPart phiC0 ((p : ℤ) ^ 2 * N) +
    (kronDisc (-N) p : ℂ) * (p : ℂ) ^ ((10 : ℤ) - 2) * discPart phiC0 N +
    (p : ℂ) ^ (2 * (10 : ℤ) - 3) *
      (if (p : ℤ) ^ 2 ∣ N then discPart phiC0 (N / (p : ℤ) ^ 2) else 0) +
    ((p : ℂ) ^ ((10 : ℤ) - 1) + (p : ℂ) ^ ((10 : ℤ) - 2)) * discPart phiC0 N

/-- **The first Fourier–Jacobi coefficient of `T(p)χ₁₀`** has coefficients `c₀'(4n − r²)`. -/
theorem coeff_hecke_chiTen_one {p : ℕ} [NeZero p] (hp : p.Prime) (n r : ℤ) :
    (hecke 10 p chiTen).coeff (fjMatrix 1 n r) = jc (kohnenTen p) n r := by
  have e : (hecke 10 p chiTen).coeff (fjMatrix 1 n r) = (hecke 10 p chiTen).coeff₂ (n, r, 1) := rfl
  rw [e, coeff₂_hecke_eq_heckeRHS hp, show chiTen.coeff₂ = maassG 10 (discPart phiC0) from
    funext coeff₂_chiTen, heckeRHS_maassG_one hp _ _ (discPart_neg phiC0_nonpos),
    heckeRHS_maassA_one hp _ _ (discSupported_discPart _)]
  rfl

theorem kohnenTen_nonpos (p : ℕ) : ∀ N ≤ 0, kohnenTen p N = 0 := by
  intro N hN
  have hz := discPart_neg phiC0_nonpos
  have hp2 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
  unfold kohnenTen
  rw [hz _ (mul_nonpos_of_nonneg_of_nonpos hp2 hN), hz N hN]
  split_ifs with h
  · rcases eq_or_lt_of_le hp2 with h0 | h0
    · rw [← h0, Int.ediv_zero, hz 0 le_rfl]; simp
    · rw [hz _ (Int.ediv_nonpos_of_nonpos_of_neg hN h0)]; simp
  · simp

/-- **Dimension one applied to `T(p)χ₁₀`**: `c₀' = c₀'(3) · c₀`. -/
theorem kohnenTen_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → kohnenTen p N = kohnenTen p 3 * phiC0 N := by
  refine jacobi_ten_one_eq ((hecke 10 p chiTen).fourierJacobi 1) (fun τ hτ z ↦ ?_)
    (kohnenTen_nonpos p)
  have h := hasSum_fjCoeff (hecke 10 p chiTen) 1 hτ z
  simp only [coeff_hecke_chiTen_one hp] at h
  exact h

/-- **Kohnen's relation for `φ_{10,1}`**, at every prime. -/
theorem kohnenEigen_phiC0 {p : ℕ} [NeZero p] (hp : p.Prime) :
    KohnenEigen p 10 (discPart phiC0)
      (kohnenTen p 3 - (p : ℂ) ^ ((10 : ℤ) - 1) - (p : ℂ) ^ ((10 : ℤ) - 2)) := by
  intro N hN
  have h := kohnenTen_eq hp N hN
  have hd : discPart phiC0 N = phiC0 N := by unfold discPart; rw [if_pos hN]
  generalize kohnenTen p 3 = K at h ⊢
  unfold kohnenTen at h
  rw [hd] at h ⊢
  linear_combination h

/-- **`T(p)χ₁₀ = c₀'(3) χ₁₀`** for every prime `p`. -/
theorem hecke_chiTen_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke 10 p chiTen = kohnenTen p 3 • chiTen := by
  rw [hecke_chiTen hp _ (kohnenEigen_phiC0 hp), sub_sub, add_assoc, sub_add_cancel]

theorem kohnenTen_three {p : ℕ} (hp : p.Prime) :
    kohnenTen p 3 = phiC0 ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ 8 +
      (p : ℂ) ^ 8 + (p : ℂ) ^ 9 := by
  have h2 : 2 ≤ p := hp.two_le
  have hndvd : ¬ (p : ℤ) ^ 2 ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast h2
      nlinarith
    omega
  have hm : ((p : ℤ) ^ 2 * 3) % 4 = 0 ∨ ((p : ℤ) ^ 2 * 3) % 4 = 3 := by
    rcases sq_mod_four (p : ℤ) with h | h <;> omega
  unfold kohnenTen
  rw [if_neg hndvd]
  simp only [discPart, if_pos hm, show (3 : ℤ) % 4 = 3 by norm_num, or_true, ite_true, phiC0_three]
  norm_num
  ring

/-- **The Saito–Kurokawa eigenvalue of `χ₁₀`**, unconditionally:
`T(p)χ₁₀ = (c₀(3p²) + (−3/p) p⁸ + p⁸ + p⁹) χ₁₀`. -/
theorem hecke_chiTen_eigen {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke 10 p chiTen = (phiC0 ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ 8 +
      (p : ℂ) ^ 8 + (p : ℂ) ^ 9) • chiTen := by
  rw [hecke_chiTen_eq hp, kohnenTen_three hp]

end TauTrack.Siegel
