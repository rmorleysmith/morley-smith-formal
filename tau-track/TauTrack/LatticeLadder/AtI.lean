module

public import TauTrack.LatticeCounts.TwoSquares
public import TauTrack.CMCurves.KunnethTrace16
public import TauTrack.LatticeLadder.AtRho

/-!
# The ladder at `i`: `Σ αᵏ·q^{N(α)}` over the lattice points of `y² = x³ − x`

The lattice points are `α = −m + 2k·i ∈ ℤ[i]` with `m ≡ 2k − 1 (mod 4)` (the normalisation of
`gauss32`), of trace `−2m` and norm `N = m² + 4k²` (`gaussFibre N`). As at `ρ` (`LatticeLadder/AtRho.lean`),

`rungI k N = Σ_{α of norm N} (αᵏ + ᾱᵏ) = Σ t_k(−2m, N)`,

twice the `N`-th coefficient of `F_k = Σ_α αᵏ q^{N(α)}`.

* `rungI_one`: **`F₁ = η(4z)²η(8z)²`** at every `N`: the lattice-series form of the curve
  (`eta32Series_eq_theta`: Jacobi's series times Gauss's), sorted by the parity of `a + t`.
* `rungI_prime`, `rungI_of_mod_four`: at a prime `p = m² + 4k²`, `rungI k p = 2·t_k(−2m, p)`; every
  rung vanishes off `N ≡ 1 (mod 4)`.
* `rungI_two`: **`F₂ = η(4z)⁶`** at every `N`: Jacobi's series squared, sorted into the four parity
  classes of the plane. (`rungI_two_prime` is the same at the primes, from S54.)
* `rungI_frobenius`: **for a prime `p ≡ 1 (mod 4)` there is `π ∈ ℂ` with `π + π̄ = a_p(E_i)`,
  `π·π̄ = p`, and `[q^p]F_k = πᵏ + π̄ᵏ` for every `k`.**

The sorting of `a_pᵏ` by rung, `pow_eq_rungs`, holds for any trace and norm and applies here
unchanged. S56 stage 2 (the unpublished plan of S56).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

/-- The points `α = −m + 2k·i` of norm `N` with `m ≡ 2k − 1 (mod 4)`. -/
def gaussFibre (N : ℤ) : Set (ℤ × ℤ) :=
  {v | v.1 ^ 2 + 4 * v.2 ^ 2 = N ∧ (v.1 + 1 - 2 * v.2) % 4 = 0}

theorem gaussFibre_finite (N : ℤ) : (gaussFibre N).Finite := by
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨A, B⟩ hv
  simp only [gaussFibre, Set.mem_ofPred_eq] at hv
  obtain ⟨hv, -⟩ := hv
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
      sq_nonneg A, sq_nonneg B]

/-- `Σ (αᵏ + ᾱᵏ)` over the points of norm `N`. -/
noncomputable def rungI (k N : ℕ) : ℤ := ∑ᶠ v ∈ gaussFibre N, tr k (-(2 * v.1)) N

theorem gaussFibre_eq_empty {N : ℕ} (hN : N % 4 ≠ 1) : gaussFibre N = ∅ := by
  ext ⟨m, k⟩
  simp only [gaussFibre, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hv, h4⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨(m - 1) / 2, by omega⟩
  have : (N : ℤ) = 4 * (j ^ 2 + j + k ^ 2) + 1 := by linarith
  omega

theorem rungI_of_mod_four (k : ℕ) {N : ℕ} (hN : N % 4 ≠ 1) : rungI k N = 0 := by
  rw [rungI, gaussFibre_eq_empty hN, finsum_mem_empty]

/-- The fibre at a prime: the two points `(m, ±k)`. -/
theorem gaussFibre_prime {p : ℕ} (hp : p.Prime) {m k : ℤ} (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) : gaussFibre p = {(m, k), (m, -k)} ∧ k ≠ 0 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hpz.not_isSquare ⟨m, by linarith⟩
  refine ⟨?_, hk0⟩
  ext ⟨m', k'⟩
  simp only [gaussFibre, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hv, h4⟩
    have hM : m' = m := gauss32_unique hp h hv.symm hm (Int.dvd_of_emod_eq_zero h4)
    rw [hM] at hv
    have hK : k' ^ 2 = k ^ 2 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hK with hK | hK
    · exact Or.inl ⟨hM, hK⟩
    · exact Or.inr ⟨hM, hK⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by linarith, by omega⟩
    · exact ⟨by linarith, by omega⟩

/-- **Every rung at a prime** `p = m² + 4k²`, `m ≡ 2k − 1 (mod 4)`. -/
theorem rungI_prime (j : ℕ) {p : ℕ} (hp : p.Prime) {m k : ℤ} (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) : rungI j p = 2 * tr j (-(2 * m)) p := by
  obtain ⟨hG, hk0⟩ := gaussFibre_prime hp h hm
  rw [rungI, hG, finsum_mem_pair (by intro h; rw [Prod.mk.injEq] at h; omega)]
  ring

/-- **The first rung is the curve**: `F₁ = η(4z)²η(8z)²`, at every `N`. -/
theorem rungI_one (N : ℕ) : rungI 1 N = 2 * coeff N eta32Series := by
  have h8 : ∀ v, 0 ≤ ((8 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have h4 : ∀ v, 0 ≤ ((4 : ℕ) : ℤ) * Lattice.sq v := fun v ↦
    mul_nonneg (by norm_num) (sq_nonneg' v)
  have f8 := finFib_mul 8 (by norm_num) finFib_tri
  have f4 := finFib_mul 4 (by norm_num) finFib_sq
  have hser : eta32Series = -ser (fun p : ℤ × ℤ ↦ ((1 : ℕ) : ℤ) +
      (((8 : ℕ) : ℤ) * tri p.1 + ((4 : ℕ) : ℤ) * Lattice.sq p.2))
      (fun p ↦ sg p.1 * p.1 * sg p.2) := by
    rw [eta32Series_eq_theta, thetaSigned_eq, thetaS, ← map_pow, pentagonalSeries_pow_three,
      map_neg, expand_ser 8 (by norm_num) _ _ tri_nonneg,
      expand_ser 4 (by norm_num) _ _ sq_nonneg', mul_assoc, neg_mul, mul_neg,
      ser_mul _ _ _ _ h8 h4 f8 f4, ← pow_one (X : ℤ⟦X⟧),
      X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (h8 _) (h4 _))]
  rw [hser, map_neg, coeff_ser]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  set S := {v : ℤ × ℤ | 1 + (8 * tri v.1 + 4 * Lattice.sq v.2) = (N : ℤ)} with hS
  have hSf : S.Finite := by
    refine (finFib_prod _ _ h8 h4 f8 f4 ((N : ℤ) - 1)).subset fun v hv ↦ ?_
    simp only [hS, Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    omega
  have hGf := gaussFibre_finite N
  have s := finsum_mem_split2 hSf (fun v ↦ v.1 + v.2) (fun v ↦ sg v.1 * v.1 * sg v.2)
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 0}, sg v.1 * v.1 * sg v.2 =
      ∑ᶠ v ∈ gaussFibre N, (v.1 + 1) / 2 := by
    refine finsum_mem_bij (fun v ↦ (2 * v.1 - 1, v.2)) (fun v ↦ ((v.1 + 1) / 2, v.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, t⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      unfold Lattice.sq at hv
      exact ⟨by linarith [two_mul_tri a], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a - 1 := ⟨(m + 1) / 2, by omega⟩
      rw [show (2 * a - 1 + 1) / 2 = a by omega]
      refine ⟨?_, by omega⟩
      unfold Lattice.sq
      linarith [two_mul_tri a]
    · rintro ⟨a, t⟩ _
      show ((2 * a - 1 + 1) / 2, t) = (a, t)
      rw [show (2 * a - 1 + 1) / 2 = a by omega]
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      show (2 * ((m + 1) / 2) - 1, k) = (m, k)
      rw [show 2 * ((m + 1) / 2) - 1 = m by omega]
    · rintro ⟨a, t⟩ hv
      obtain ⟨-, hp⟩ := hv
      simp only [Set.mem_ofPred_eq] at hp
      show sg a * a * sg t = (2 * a - 1 + 1) / 2
      rw [show (2 * a - 1 + 1) / 2 = a by omega, sg_eq_of_even (by omega : (a - (-t)) % 2 = 0),
        sg_neg]
      linear_combination a * sg_mul_self t
  have b1 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 1}, sg v.1 * v.1 * sg v.2 =
      ∑ᶠ v ∈ gaussFibre N, -((1 - v.1) / 2) := by
    refine finsum_mem_bij (fun v ↦ (1 - 2 * v.1, v.2)) (fun v ↦ ((1 - v.1) / 2, v.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, t⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      unfold Lattice.sq at hv
      exact ⟨by linarith [two_mul_tri a], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨a, rfl⟩ : ∃ a, m = 1 - 2 * a := ⟨(1 - m) / 2, by omega⟩
      rw [show (1 - (1 - 2 * a)) / 2 = a by omega]
      refine ⟨?_, by omega⟩
      unfold Lattice.sq
      linarith [two_mul_tri a]
    · rintro ⟨a, t⟩ _
      show ((1 - (1 - 2 * a)) / 2, t) = (a, t)
      rw [show (1 - (1 - 2 * a)) / 2 = a by omega]
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      show (1 - 2 * ((1 - m) / 2), k) = (m, k)
      rw [show 1 - 2 * ((1 - m) / 2) = m by omega]
    · rintro ⟨a, t⟩ hv
      obtain ⟨-, hp⟩ := hv
      simp only [Set.mem_ofPred_eq] at hp
      show sg a * a * sg t = -((1 - (1 - 2 * a)) / 2)
      rw [show (1 - (1 - 2 * a)) / 2 = a by omega,
        sg_eq_neg_of_odd (by omega : (a - (-t)) % 2 = 1), sg_neg]
      linear_combination (-a) * sg_mul_self t
  rw [s, b0, b1, ← finsum_mem_add_distrib hGf, rungI, ← finsum_mem_neg_distrib _ hGf,
    mul_finsum_mem]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [gaussFibre, Set.mem_ofPred_eq] at hv
  simp only [tr]
  omega

/-- The second rung at the primes: `F₂ = η(4z)⁶`. -/
theorem rungI_two_prime {p : ℕ} (hp : p.Prime) {m k : ℤ} (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) : rungI 2 p = 2 * coeff p eta16Series := by
  have hodd : Odd m := by
    obtain ⟨w, hw⟩ := hm
    exact ⟨k + 2 * w - 1, by linarith⟩
  rw [rungI_prime 2 hp h hm, coeff_eta16Series_prime hp h hodd]
  simp only [tr]
  linear_combination (-4 : ℤ) * h

/-- **The second rung at `i` is `η(4z)⁶`**, at every `N`: `Σ α²·q^{N(α)} = η(4z)⁶`.

`η(4z)⁶ = q·J(q⁴)²` with Jacobi's `J = P³`, the plane `(a, b)` with weight `(−1)^{a+b}ab`. The four
parity classes of `(a, b)` are four copies of the lattice points: `(a + b − 1, (a − b)/2)` and its
mirror for `a + b` even, `(±(a − b), (a + b − 1)/2)` for `a + b` odd. The weights add to
`m² − 4k² − 2k`, and `Σ k = 0`. -/
theorem rungI_two (N : ℕ) : rungI 2 N = 2 * coeff N eta16Series := by
  have h4 : ∀ v, 0 ≤ ((4 : ℕ) : ℤ) * tri v := fun v ↦ mul_nonneg (by norm_num) (tri_nonneg v)
  have f4 := finFib_mul 4 (by norm_num) finFib_tri
  have h6 : (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 6 =
      expand 4 (by norm_num) (pentagonalSeries ℤ ^ 3) *
        expand 4 (by norm_num) (pentagonalSeries ℤ ^ 3) := by
    rw [map_pow]; ring
  have hser : eta16Series = ser (fun p : ℤ × ℤ ↦ ((1 : ℕ) : ℤ) +
      (((4 : ℕ) : ℤ) * tri p.1 + ((4 : ℕ) : ℤ) * tri p.2))
      (fun p ↦ sg p.1 * p.1 * (sg p.2 * p.2)) := by
    rw [eta16Series, h6, pentagonalSeries_pow_three, map_neg, neg_mul_neg,
      expand_ser 4 (by norm_num) _ _ tri_nonneg, ser_mul _ _ _ _ h4 h4 f4 f4,
      ← pow_one (X : ℤ⟦X⟧), X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (h4 _) (h4 _))]
  rw [hser, coeff_ser]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  set S := {v : ℤ × ℤ | 1 + (4 * tri v.1 + 4 * tri v.2) = (N : ℤ)} with hS
  have hSf : S.Finite := by
    refine (finFib_prod _ _ h4 h4 f4 f4 ((N : ℤ) - 1)).subset fun v hv ↦ ?_
    simp only [hS, Set.mem_ofPred_eq, Nat.cast_ofNat] at hv ⊢
    omega
  have hGf := gaussFibre_finite N
  have s := finsum_mem_split2 hSf (fun v ↦ v.1) (fun v ↦ sg v.1 * v.1 * (sg v.2 * v.2))
  have s0 := finsum_mem_split2
    (hSf.subset Set.inter_subset_left : (S ∩ {v | v.1 % 2 = 0}).Finite) (fun v ↦ v.2)
    (fun v ↦ sg v.1 * v.1 * (sg v.2 * v.2))
  have s1 := finsum_mem_split2
    (hSf.subset Set.inter_subset_left : (S ∩ {v | v.1 % 2 = 1}).Finite) (fun v ↦ v.2)
    (fun v ↦ sg v.1 * v.1 * (sg v.2 * v.2))
  beta_reduce at s s0 s1
  have sgE : ∀ c : ℤ, sg (2 * c) = 1 := sg_two_mul
  have sgO : ∀ c : ℤ, sg (2 * c + 1) = -1 := fun c ↦ by rw [sg_add_one, sg_two_mul]
  have bEE : ∑ᶠ v ∈ S ∩ {v | v.1 % 2 = 0} ∩ {v | v.2 % 2 = 0}, sg v.1 * v.1 * (sg v.2 * v.2) =
      ∑ᶠ v ∈ gaussFibre N, ((v.1 + 1) / 2 + v.2) * ((v.1 + 1) / 2 - v.2) := by
    refine finsum_mem_bij (fun v ↦ (v.1 + v.2 - 1, (v.1 - v.2) / 2))
      (fun v ↦ ((v.1 + 1) / 2 + v.2, (v.1 + 1) / 2 - v.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
      rw [show (2 * c - 2 * d) / 2 = c - d by omega]
      exact ⟨by linarith [two_mul_tri (2 * c), two_mul_tri (2 * d)], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j - 1 := ⟨(m + 1) / 2, by omega⟩
      rw [show (2 * j - 1 + 1) / 2 = j by omega]
      exact ⟨⟨by linarith [two_mul_tri (j + k), two_mul_tri (j - k)], by omega⟩, by omega⟩
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨-, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
      simp only
      rw [sgE, sgE, show (2 * c + 2 * d - 1 + 1) / 2 = c + d by omega,
        show (2 * c - 2 * d) / 2 = c - d by omega]
      ring
  have bOO : ∑ᶠ v ∈ S ∩ {v | v.1 % 2 = 1} ∩ {v | v.2 % 2 = 1}, sg v.1 * v.1 * (sg v.2 * v.2) =
      ∑ᶠ v ∈ gaussFibre N, ((1 - v.1) / 2 + v.2) * ((1 - v.1) / 2 - v.2) := by
    refine finsum_mem_bij (fun v ↦ (1 - v.1 - v.2, (v.1 - v.2) / 2))
      (fun v ↦ ((1 - v.1) / 2 + v.2, (1 - v.1) / 2 - v.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c + 1 := ⟨(a - 1) / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d + 1 := ⟨(b - 1) / 2, by omega⟩
      rw [show (2 * c + 1 - (2 * d + 1)) / 2 = c - d by omega]
      exact ⟨by linarith [two_mul_tri (2 * c + 1), two_mul_tri (2 * d + 1)], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨j, rfl⟩ : ∃ j, m = 1 - 2 * j := ⟨(1 - m) / 2, by omega⟩
      rw [show (1 - (1 - 2 * j)) / 2 = j by omega]
      exact ⟨⟨by linarith [two_mul_tri (j + k), two_mul_tri (j - k)], by omega⟩, by omega⟩
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨-, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c + 1 := ⟨(a - 1) / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d + 1 := ⟨(b - 1) / 2, by omega⟩
      simp only
      rw [sgO, sgO, show (1 - (1 - (2 * c + 1) - (2 * d + 1))) / 2 = c + d + 1 by omega,
        show (2 * c + 1 - (2 * d + 1)) / 2 = c - d by omega]
      ring
  have bEO : ∑ᶠ v ∈ S ∩ {v | v.1 % 2 = 0} ∩ {v | v.2 % 2 = 1}, sg v.1 * v.1 * (sg v.2 * v.2) =
      ∑ᶠ v ∈ gaussFibre N, -(((v.1 + 2 * v.2 + 1) / 2) * ((2 * v.2 + 1 - v.1) / 2)) := by
    refine finsum_mem_bij (fun v ↦ (v.1 - v.2, (v.1 + v.2 - 1) / 2))
      (fun v ↦ ((v.1 + 2 * v.2 + 1) / 2, (2 * v.2 + 1 - v.1) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d + 1 := ⟨(b - 1) / 2, by omega⟩
      rw [show (2 * c + (2 * d + 1) - 1) / 2 = c + d by omega]
      exact ⟨by linarith [two_mul_tri (2 * c), two_mul_tri (2 * d + 1)], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * k - 1 + 4 * j := ⟨(m + 1 - 2 * k) / 4, by omega⟩
      rw [show (2 * k - 1 + 4 * j + 2 * k + 1) / 2 = 2 * k + 2 * j by omega,
        show (2 * k + 1 - (2 * k - 1 + 4 * j)) / 2 = 1 - 2 * j by omega]
      exact ⟨⟨by linarith [two_mul_tri (2 * k + 2 * j), two_mul_tri (1 - 2 * j)], by omega⟩,
        by omega⟩
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨-, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d + 1 := ⟨(b - 1) / 2, by omega⟩
      simp only
      rw [sgE, sgO, show (2 * c + (2 * d + 1) - 1) / 2 = c + d by omega,
        show (2 * c - (2 * d + 1) + 2 * (c + d) + 1) / 2 = 2 * c by omega,
        show (2 * (c + d) + 1 - (2 * c - (2 * d + 1))) / 2 = 2 * d + 1 by omega]
      ring
  have bOE : ∑ᶠ v ∈ S ∩ {v | v.1 % 2 = 1} ∩ {v | v.2 % 2 = 0}, sg v.1 * v.1 * (sg v.2 * v.2) =
      ∑ᶠ v ∈ gaussFibre N, -(((2 * v.2 + 1 - v.1) / 2) * ((v.1 + 2 * v.2 + 1) / 2)) := by
    refine finsum_mem_bij (fun v ↦ (v.2 - v.1, (v.1 + v.2 - 1) / 2))
      (fun v ↦ ((2 * v.2 + 1 - v.1) / 2, (v.1 + 2 * v.2 + 1) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c + 1 := ⟨(a - 1) / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
      rw [show (2 * c + 1 + 2 * d - 1) / 2 = c + d by omega]
      exact ⟨by linarith [two_mul_tri (2 * c + 1), two_mul_tri (2 * d)], by omega⟩
    · rintro ⟨m, k⟩ hv
      simp only [hS, gaussFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h4'⟩ := hv
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * k - 1 + 4 * j := ⟨(m + 1 - 2 * k) / 4, by omega⟩
      rw [show (2 * k - 1 + 4 * j + 2 * k + 1) / 2 = 2 * k + 2 * j by omega,
        show (2 * k + 1 - (2 * k - 1 + 4 * j)) / 2 = 1 - 2 * j by omega]
      exact ⟨⟨by linarith [two_mul_tri (2 * k + 2 * j), two_mul_tri (1 - 2 * j)], by omega⟩,
        by omega⟩
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨-, ha⟩, hb⟩ := hv
      obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c + 1 := ⟨(a - 1) / 2, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
      simp only
      rw [sgO, sgE, show (2 * c + 1 + 2 * d - 1) / 2 = c + d by omega,
        show (2 * (c + d) + 1 - (2 * d - (2 * c + 1))) / 2 = 2 * c + 1 by omega,
        show (2 * d - (2 * c + 1) + 2 * (c + d) + 1) / 2 = 2 * d by omega]
      ring
  have hk0 : ∑ᶠ v ∈ gaussFibre N, v.2 = 0 := by
    refine finsum_mem_involution hGf (fun v ↦ (v.1, -v.2)) ?_ ?_ ?_
    · rintro ⟨m, k⟩ hv
      simp only [gaussFibre, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linarith [hv.1], by omega⟩
    · rintro ⟨m, k⟩ _
      simp
    · rintro ⟨m, k⟩ _
      rfl
  have hpt : ∀ v ∈ gaussFibre N, tr 2 (-(2 * v.1)) N =
      2 * (((v.1 + 1) / 2 + v.2) * ((v.1 + 1) / 2 - v.2)) +
        2 * (((1 - v.1) / 2 + v.2) * ((1 - v.1) / 2 - v.2)) +
        2 * -(((v.1 + 2 * v.2 + 1) / 2) * ((2 * v.2 + 1 - v.1) / 2)) +
        2 * -(((2 * v.2 + 1 - v.1) / 2) * ((v.1 + 2 * v.2 + 1) / 2)) + 4 * v.2 := by
    rintro ⟨m, k⟩ hv
    simp only [gaussFibre, Set.mem_ofPred_eq] at hv
    obtain ⟨hv, h4'⟩ := hv
    obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j - 1 := ⟨(m + 1) / 2, by omega⟩
    simp only [tr]
    rw [show (2 * j - 1 + 1) / 2 = j by omega, show (1 - (2 * j - 1)) / 2 = 1 - j by omega,
      show (2 * j - 1 + 2 * k + 1) / 2 = j + k by omega,
      show (2 * k + 1 - (2 * j - 1)) / 2 = k + 1 - j by omega]
    linear_combination (2 : ℤ) * hv
  have key : ∑ᶠ v ∈ gaussFibre N, tr 2 (-(2 * v.1)) N =
      2 * ∑ᶠ v ∈ gaussFibre N, ((v.1 + 1) / 2 + v.2) * ((v.1 + 1) / 2 - v.2) +
        2 * ∑ᶠ v ∈ gaussFibre N, ((1 - v.1) / 2 + v.2) * ((1 - v.1) / 2 - v.2) +
        2 * ∑ᶠ v ∈ gaussFibre N, -(((v.1 + 2 * v.2 + 1) / 2) * ((2 * v.2 + 1 - v.1) / 2)) +
        2 * ∑ᶠ v ∈ gaussFibre N, -(((2 * v.2 + 1 - v.1) / 2) * ((v.1 + 2 * v.2 + 1) / 2)) +
        4 * ∑ᶠ v ∈ gaussFibre N, v.2 := by
    rw [mul_finsum_mem, mul_finsum_mem, mul_finsum_mem, mul_finsum_mem, mul_finsum_mem,
      ← finsum_mem_add_distrib hGf, ← finsum_mem_add_distrib hGf, ← finsum_mem_add_distrib hGf,
      ← finsum_mem_add_distrib hGf]
    exact finsum_mem_congr rfl hpt
  rw [rungI, key, hk0, ← bEE, ← bOO, ← bEO, ← bOE, s, s0, s1]
  ring

/-- **The lattice point is Frobenius, at `i`.** For a prime `p ≡ 1 (mod 4)` there is `π ∈ ℂ` with
`π + π̄ = a_p(E_i)`, `π·π̄ = p`, and `rungI j p = 2(πʲ + π̄ʲ)` for every `j`. -/
theorem rungI_frobenius (p : ℕ) [hp : Fact p.Prime] (h4 : 4 ∣ p - 1) :
    ∃ π : ℂ, π + (starRingEnd ℂ) π = ((curve32 (ZMod p)).frobeniusTrace : ℂ) ∧
      π * (starRingEnd ℂ) π = p ∧
      ∀ j : ℕ, (rungI j p : ℂ) = 2 * (π ^ j + (starRingEnd ℂ) π ^ j) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨m, k, ha, hq, hm⟩ := gauss32 (F := ZMod p) (by rw [hcard]; exact h4)
  rw [hcard] at hq
  set π : ℂ := -(m : ℂ) + 2 * k * Complex.I with hπ
  have hconj : (starRingEnd ℂ) π = -(m : ℂ) - 2 * k * Complex.I := by
    rw [hπ]
    simp only [map_add, map_neg, map_mul, map_intCast, Complex.conj_I, map_ofNat]
    ring
  have hsum : π + (starRingEnd ℂ) π = ((-(2 * m) : ℤ) : ℂ) := by
    rw [hconj, hπ]; push_cast; ring
  have hprod : π * (starRingEnd ℂ) π = (p : ℂ) := by
    have hq' : (p : ℂ) = (m : ℂ) ^ 2 + 4 * (k : ℂ) ^ 2 := by exact_mod_cast hq
    rw [hconj, hπ, hq']
    linear_combination (-4 * (k : ℂ) ^ 2) * Complex.I_sq
  refine ⟨π, by rw [hsum, ha], hprod, fun j ↦ ?_⟩
  rw [rungI_prime j hp.out hq hm]
  push_cast
  rw [← tr_eq_pow π ((starRingEnd ℂ) π) (-(2 * m)) p hsum.symm (by rw [hprod]; norm_cast)]

end TauTrack.LatticeLadder
