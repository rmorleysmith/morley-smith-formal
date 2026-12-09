module

public import TauTrack.CMCurves.KunnethTrace27

/-!
# The ladder at `ρ`: `Σ_{α ≡ 1 (mod 3)} αᵏ·q^{N(α)}` for every `k`

The lattice points are `α = (A + B√−27)/2 ∈ 1 + 3ℤ[ω]`, with trace `A` and norm
`N = (A² + 27B²)/4` (`heckeFibre N`, `CMCurves/KunnethTrace27.lean`). For every `k`,

`rung k N = Σ_{α of norm N} (αᵏ + ᾱᵏ)`,

where `αᵏ + ᾱᵏ = tr k A N` is the integer polynomial in the trace and the norm given by
`t₀ = 2`, `t₁ = A`, `t_{k+2} = A·t_{k+1} − N·t_k` (`tr`, `tr_eq_pow`). Since the set of points is
stable under conjugation, `rung k N = 2·Σ_α αᵏ`: twice the `N`-th coefficient of the `k`-th rung
`F_k = Σ_α αᵏ q^{N(α)}`.

* `rung_one`, `rung_two`: `F₁ = η(3z)²η(9z)²` (the curve) and `F₂ = η(3z)²η(9z)²·Θ_hex(3z)` (the
  surface `E × E`), from S54.
* `rung_prime`: **at a prime `p` with `4p = a² + 27d²`, `a ≡ 2 (mod 3)`, `rung k p = 2·t_k(a, p)`**;
  `rung_of_mod_three`: `rung k N = 0` unless `N ≡ 1 (mod 3)`.
* `rung_frobenius`: **for a prime `p ≡ 1 (mod 3)` there is `π ∈ ℂ` with `π + π̄ = a_p(E_ρ)`,
  `π·π̄ = p`, and for every `k`, the `p`-th coefficient of `F_k` is `πᵏ + π̄ᵏ`** (as
  `rung k p = 2(πᵏ + π̄ᵏ)`); `frobenius_pow`: `a_pᵏ = Σ_j C(k, j)·πʲ·π̄^{k−j}`, the trace on
  `H¹(E)^{⊗k}` (Künneth), whose terms with `2j = k` are the `C(k, k/2)` classes with eigenvalue
  `p^{k/2}` and whose other terms pair off into the rungs `k − 2j`.

S56 stage 1(a), (b) (the unpublished plan of S56).
-/

@[expose] public section

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.CMCurves.Lattice

/-- `t_k(A, N) = αᵏ + ᾱᵏ` for `α + ᾱ = A`, `α·ᾱ = N`. -/
def tr : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 2
  | 1, A, _ => A
  | k + 2, A, N => A * tr (k + 1) A N - N * tr k A N

theorem tr_eq_pow {R : Type*} [CommRing R] (u v : R) (A N : ℤ) (hA : (A : R) = u + v)
    (hN : (N : R) = u * v) : ∀ k : ℕ, (tr k A N : R) = u ^ k + v ^ k
  | 0 => by simp [tr]; norm_num
  | 1 => by simp [tr, hA]
  | k + 2 => by
    have h1 := tr_eq_pow u v A N hA hN (k + 1)
    have h0 := tr_eq_pow u v A N hA hN k
    rw [tr]
    push_cast
    rw [h1, h0, hA, hN]
    ring

/-- `Σ (αᵏ + ᾱᵏ)` over the points `α ∈ 1 + 3ℤ[ω]` of norm `N`. -/
noncomputable def rung (k N : ℕ) : ℤ := ∑ᶠ v ∈ heckeFibre N, tr k v.1 N

/-- The first rung is the curve: `F₁ = η(3z)²η(9z)²`. -/
theorem rung_one (N : ℕ) : rung 1 N = 2 * coeff N eta27Series := by
  rw [two_mul_coeff_eta27Series_hecke]
  rfl

/-- The second rung is the surface: `F₂ = η(3z)²η(9z)²·Θ_hex(3z)`. -/
theorem rung_two (N : ℕ) : rung 2 N = 2 * coeff N eta27HexSeries := by
  have h := four_mul_coeff_eta27HexSeries N
  have h2 : ∑ᶠ v ∈ heckeFibre N, (v.1 ^ 2 - 27 * v.2 ^ 2) = 2 * rung 2 N := by
    rw [rung, mul_finsum_mem]
    refine finsum_mem_congr rfl fun v hv ↦ ?_
    simp only [heckeFibre, Set.mem_ofPred_eq] at hv
    simp only [tr]
    linarith [hv.1]
  rw [h2] at h
  linarith

theorem heckeFibre_eq_empty {N : ℕ} (hN : N % 3 ≠ 1) : heckeFibre N = ∅ := by
  ext ⟨A, B⟩
  simp only [heckeFibre, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hv, h3⟩
  obtain ⟨k, rfl⟩ : ∃ k, A = 3 * k + 2 := ⟨A / 3, by omega⟩
  have : 4 * (N : ℤ) = 3 * (3 * k ^ 2 + 4 * k + 9 * B ^ 2 + 1) + 1 := by linarith
  omega

/-- Every rung vanishes unless `N ≡ 1 (mod 3)`. -/
theorem rung_of_mod_three (k : ℕ) {N : ℕ} (hN : N % 3 ≠ 1) : rung k N = 0 := by
  rw [rung, heckeFibre_eq_empty hN, finsum_mem_empty]

/-- **Every rung at a prime**: `rung k p = 2·t_k(a, p)` for `4p = a² + 27d²`, `a ≡ 2 (mod 3)`. -/
theorem rung_prime (k : ℕ) {p : ℕ} (hp : p.Prime) {a d : ℤ}
    (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2) (ha : (3 : ℤ) ∣ a - 2) :
    rung k p = 2 * tr k a p := by
  obtain ⟨hH, hd0⟩ := heckeFibre_prime hp h ha
  rw [rung, hH, finsum_mem_pair (by intro h; rw [Prod.mk.injEq] at h; omega)]
  ring

/-- **The lattice point is Frobenius.** For a prime `p ≡ 1 (mod 3)` there is `π ∈ ℂ` with
`π + π̄ = a_p`, `π·π̄ = p`, and `rung k p = 2(πᵏ + π̄ᵏ)` for every `k`. -/
theorem rung_frobenius (p : ℕ) [hp : Fact p.Prime] (h3 : 3 ∣ p - 1) :
    ∃ π : ℂ, π + (starRingEnd ℂ) π = ((curve27 (ZMod p)).frobeniusTrace : ℂ) ∧
      π * (starRingEnd ℂ) π = p ∧
      ∀ k : ℕ, (rung k p : ℂ) = 2 * (π ^ k + (starRingEnd ℂ) π ^ k) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [hcard]; exact h3)
  rw [hcard] at hd
  set a := (curve27 (ZMod p)).frobeniusTrace with ha_def
  have hs : (Real.sqrt 27 : ℂ) ^ 2 = 27 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set π : ℂ := ((a : ℂ) + d * Real.sqrt 27 * Complex.I) / 2 with hπ
  have hconj : (starRingEnd ℂ) π = ((a : ℂ) - d * Real.sqrt 27 * Complex.I) / 2 := by
    rw [hπ]
    simp only [map_div₀, map_add, map_mul, map_intCast, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    ring
  have hsum : π + (starRingEnd ℂ) π = (a : ℂ) := by rw [hconj, hπ]; ring
  have hprod : π * (starRingEnd ℂ) π = (p : ℂ) := by
    have hd' : (4 : ℂ) * p = (a : ℂ) ^ 2 + 27 * (d : ℂ) ^ 2 := by exact_mod_cast hd
    rw [hconj, hπ]
    have : ((a : ℂ) + d * Real.sqrt 27 * Complex.I) / 2 *
        (((a : ℂ) - d * Real.sqrt 27 * Complex.I) / 2) =
        ((a : ℂ) ^ 2 - (d : ℂ) ^ 2 * (Real.sqrt 27 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
    rw [this, hs, Complex.I_sq]
    linear_combination (-1 / 4 : ℂ) * hd'
  refine ⟨π, hsum, hprod, fun k ↦ ?_⟩
  rw [rung_prime k hp.out hd ha]
  push_cast
  rw [tr_eq_pow π ((starRingEnd ℂ) π) a p hsum.symm (by rw [hprod]; norm_cast)]

/-- The trace of Frobenius on `H¹(E)^{⊗k}` in the lattice point: `a_pᵏ = Σ_j C(k, j) πʲ π̄^{k−j}`
whenever `π + π̄ = a_p`. -/
theorem frobenius_pow (a π π' : ℂ) (h : π + π' = a) (k : ℕ) :
    a ^ k = ∑ j ∈ range (k + 1), π ^ j * π' ^ (k - j) * (k.choose j : ℂ) := by
  rw [← h, add_pow]

/-- The middle terms: `πʲ·π̄ʲ = pʲ`. There are `C(2j, j)` of them in `a_p^{2j}`. -/
theorem middle_term (π π' p : ℂ) (h : π * π' = p) (j : ℕ) : π ^ j * π' ^ j = p ^ j := by
  rw [← mul_pow, h]

/-- **The binomial theorem sorted by rung**: for `u, v` in a commutative ring,
`(u + v)ᵏ = Σ_{2j < k} C(k, j)·(uv)ʲ·(u^{k−2j} + v^{k−2j}) + [k even]·C(k, k/2)·(uv)^{k/2}`. -/
theorem add_pow_rungs {R : Type*} [CommRing R] (u v : R) (k : ℕ) :
    (u + v) ^ k = ∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j < k),
        (k.choose j : R) * (u * v) ^ j * (u ^ (k - 2 * j) + v ^ (k - 2 * j)) +
      (if Even k then (k.choose (k / 2) : R) * (u * v) ^ (k / 2) else 0) := by
  rw [add_pow]
  set f : ℕ → R := fun j ↦ u ^ j * v ^ (k - j) * (k.choose j : R) with hf
  have h1 := sum_filter_add_sum_filter_not (range (k + 1)) (fun j ↦ 2 * j < k) f
  have h2 := sum_filter_add_sum_filter_not ((range (k + 1)).filter (fun j ↦ ¬ 2 * j < k))
    (fun j ↦ 2 * j = k) f
  rw [← h1, ← h2]
  -- the upper half, reflected
  have hup : ∑ j ∈ ((range (k + 1)).filter (fun j ↦ ¬ 2 * j < k)).filter (fun j ↦ ¬ 2 * j = k), f j =
      ∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j < k), u ^ (k - j) * v ^ j * (k.choose j : R) := by
    refine sum_nbij' (fun j ↦ k - j) (fun j ↦ k - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      have hjk : j ≤ k := by omega
      simp only [hf]
      rw [Nat.choose_symm hjk, Nat.sub_sub_self hjk]
  -- the middle term
  have hmid : ∑ j ∈ ((range (k + 1)).filter (fun j ↦ ¬ 2 * j < k)).filter (fun j ↦ 2 * j = k), f j =
      if Even k then (k.choose (k / 2) : R) * (u * v) ^ (k / 2) else 0 := by
    by_cases hk : Even k
    · obtain ⟨m, rfl⟩ := hk
      have hset : ((range (m + m + 1)).filter (fun j ↦ ¬ 2 * j < m + m)).filter
          (fun j ↦ 2 * j = m + m) = {m} := by
        ext j
        simp only [mem_filter, mem_range, mem_singleton]
        omega
      rw [hset, sum_singleton, if_pos ⟨m, rfl⟩]
      simp only [hf]
      rw [show (m + m) / 2 = m by omega, show m + m - m = m by omega, mul_pow]
      ring
    · have hset : ((range (k + 1)).filter (fun j ↦ ¬ 2 * j < k)).filter (fun j ↦ 2 * j = k) = ∅ := by
        ext j
        simp only [mem_filter, mem_range, notMem_empty, iff_false]
        rintro ⟨-, h⟩
        exact hk ⟨j, by omega⟩
      rw [hset, sum_empty, if_neg hk]
  rw [hup, hmid, add_comm (ite _ _ _), ← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [mem_filter, mem_range] at hj
  simp only [hf]
  have e1 : k - j = j + (k - 2 * j) := by omega
  rw [e1, pow_add, pow_add, mul_pow]
  ring

/-- **The trace on `H¹(E)^{⊗k}` sorted by rung**, in integers: for any trace `a` and norm `p`,
`aᵏ = Σ_{2j < k} C(k, j)·pʲ·t_{k−2j}(a, p) + [k even]·C(k, k/2)·p^{k/2}`. The last term is the
`C(k, k/2)` classes on which Frobenius acts by `p^{k/2}`; the others are the rungs `k − 2j`. -/
theorem pow_eq_rungs (a p : ℤ) (k : ℕ) :
    a ^ k = ∑ j ∈ (range (k + 1)).filter (fun j ↦ 2 * j < k),
        (k.choose j : ℤ) * p ^ j * tr (k - 2 * j) a p +
      (if Even k then (k.choose (k / 2) : ℤ) * p ^ (k / 2) else 0) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare ((a : ℂ) ^ 2 - 4 * p)
  set u : ℂ := ((a : ℂ) + z) / 2
  set v : ℂ := ((a : ℂ) - z) / 2
  have hA : (a : ℂ) = u + v := by simp only [u, v]; ring
  have hN : (p : ℂ) = u * v := by
    simp only [u, v]
    linear_combination (-1 / 4 : ℂ) * hz
  apply Int.cast_injective (α := ℂ)
  have := add_pow_rungs u v k
  rw [← hA, ← hN] at this
  push_cast
  rw [this]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [tr_eq_pow u v a p hA hN]

end TauTrack.LatticeLadder
