module

public import TauTrack.LatticeCounts.TwoSquares
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting the square frame at energy `n`

For `γ = (a b; c d) ∈ SL₂(ℤ)` put `x = a − d`, `y = b + c`, `u = a + d`, `v = b − c`. Then
`u² + v² − x² − y² = 4(ad − bc) = 4`, and conversely any `(x, y, u, v)` with `x² + y² = n`,
`u² + v² = n + 4`, `x ≡ u` and `y ≡ v (mod 2)` comes from exactly one `γ`. So the number of `γ`
with frame energy `(a − d)² + (b + c)² = n` is

* `r₂(n)·r₂(n + 4)` for even `n` (the parities match by themselves),
* `r₂(n)·r₂(n + 4)/2` for `n ≡ 1 (mod 4)` (swapping `u, v` exchanges matched and unmatched pairs),
* `0` for `n ≡ 3 (mod 4)`,

and with Jacobi's `r₂(N) = 4·Σ_{d ∣ N} χ₋₄(d)` (`TauTrack.LatticeCounts.Lattice.card_two_squares`) the count is
`16·(1 ⋆ χ₋₄)(n)·(1 ⋆ χ₋₄)(n + 4)` for even `n ≥ 2`: a product of two coefficients of the
weight-one Eisenstein series of `ℚ(i)`.

Since `a² + b² + c² + d² = n + 2` and `a² + b² + c² + d² = 2 cosh d(i, γ i)`, this is the
hyperbolic lattice-point count of `SL₂(ℤ)` around the CM point `i`, sorted by distance.
-/

@[expose] public section

namespace TauTrack.Hub.FrameCount

open TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice

/-- Quadruples `(a, b, c, d)` with `ad − bc = 1` and frame energy `(a − d)² + (b + c)² = n`. -/
def frames (n : ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g | g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ (g.1 - g.2.2.2) ^ 2 + (g.2.1 + g.2.2.1) ^ 2 = n}

/-- Representations of `n` as a sum of two squares. -/
def twoSq (n : ℤ) : Set (ℤ × ℤ) := {v | v.1 ^ 2 + v.2 ^ 2 = n}

/-- Pairs of representations of `n` and `n + 4` with matching parities. -/
def matched (n : ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {w | w.1 ∈ twoSq n ∧ w.2 ∈ twoSq (n + 4) ∧ Even (w.1.1 + w.2.1) ∧ Even (w.1.2 + w.2.2)}

/-- The frame coordinates `(x, y, u, v) = (a − d, b + c, a + d, b − c)` are a bijection. -/
def framesEquiv (n : ℤ) : frames n ≃ matched n where
  toFun g := ⟨((g.1.1 - g.1.2.2.2, g.1.2.1 + g.1.2.2.1), (g.1.1 + g.1.2.2.2, g.1.2.1 - g.1.2.2.1)), by
    obtain ⟨⟨a, b, c, d⟩, h1, h2⟩ := g
    refine ⟨h2, ?_, ⟨a, by ring⟩, ⟨b, by ring⟩⟩
    show (a + d) ^ 2 + (b - c) ^ 2 = n + 4
    linear_combination 4 * h1 + h2⟩
  invFun w := ⟨((w.1.2.1 + w.1.1.1) / 2, (w.1.1.2 + w.1.2.2) / 2, (w.1.1.2 - w.1.2.2) / 2,
      (w.1.2.1 - w.1.1.1) / 2), by
    obtain ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, h1, h2, ⟨k, hk⟩, ⟨m, hm⟩⟩ := w
    simp only [twoSq, Set.mem_ofPred_eq] at h1 h2 hk hm
    have hx : x = 2 * k - u := by omega
    have hy : y = 2 * m - v := by omega
    subst hx hy
    have ea : (u + (2 * k - u)) / 2 = k := by omega
    have eb : (2 * m - v + v) / 2 = m := by omega
    have ec : (2 * m - v - v) / 2 = m - v := by omega
    have ed : (u - (2 * k - u)) / 2 = u - k := by omega
    simp only [frames, Set.mem_ofPred_eq, ea, eb, ec, ed]
    refine ⟨?_, by rw [← h1]; ring⟩
    have h4 : 4 * (k * (u - k) - m * (m - v)) = 4 * 1 := by linear_combination h2 - h1
    omega⟩
  left_inv := by
    rintro ⟨⟨a, b, c, d⟩, h⟩
    refine Subtype.ext ?_
    dsimp only
    simp only [Prod.mk.injEq]
    omega
  right_inv := by
    rintro ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, h1, h2, ⟨k, hk⟩, ⟨m, hm⟩⟩
    dsimp only at hk hm
    refine Subtype.ext ?_
    dsimp only
    simp only [Prod.mk.injEq]
    omega

theorem twoSq_finite (n : ℤ) : (twoSq n).Finite := by
  refine ((Set.finite_Icc (-n) n).prod (Set.finite_Icc (-n) n)).subset ?_
  rintro ⟨x, y⟩ h
  simp only [twoSq, Set.mem_ofPred_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  have := Int.le_self_sq x; have := Int.le_self_sq y
  have := Int.le_self_sq (-x); have := Int.le_self_sq (-y)
  have := sq_nonneg x; have := sq_nonneg y
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- A square is congruent modulo `4` to its residue modulo `2`. -/
theorem sq_emod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · have e : (2 * k) ^ 2 = 0 + 4 * k ^ 2 := by ring
    rw [e, Int.add_mul_emod_self_left]
    omega
  · have e : (2 * k + 1) ^ 2 = 1 + 4 * (k ^ 2 + k) := by ring
    rw [e, Int.add_mul_emod_self_left]
    omega

/-- Parities of two representations, for even `n` (they match) and for `n ≡ 1 (mod 4)`. -/
theorem parities {n x y u v : ℤ} (h1 : x ^ 2 + y ^ 2 = n) (h2 : u ^ 2 + v ^ 2 = n + 4) :
    (n % 2 = 0 → Even (x + u) ∧ Even (y + v)) ∧
      (n % 4 = 1 → (Even (x + u) ↔ Even (y + v)) ∧ (Even (x + u) ↔ ¬ Even (x + v)) ∧
        (Even (y + v) ↔ ¬ Even (y + u))) ∧ n % 4 ≠ 3 := by
  have e1 := sq_emod_four x
  have e2 := sq_emod_four y
  have e3 := sq_emod_four u
  have e4 := sq_emod_four v
  simp only [Int.even_iff]
  generalize x ^ 2 = X at *
  generalize y ^ 2 = Y at *
  generalize u ^ 2 = U at *
  generalize v ^ 2 = V at *
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
  rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
  rcases Int.emod_two_eq_zero_or_one v with hv | hv <;>
  omega

/-- For even `n` the parities match by themselves. -/
theorem matched_eq_prod_of_even {n : ℤ} (hn : Even n) : matched n = twoSq n ×ˢ twoSq (n + 4) := by
  ext ⟨⟨x, y⟩, ⟨u, v⟩⟩
  simp only [matched, twoSq, Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, (parities h1 h2).1 (Int.even_iff.1 hn)⟩

/-- For `n ≡ 1 (mod 4)` the pairs split into matched pairs and their `(u, v)`-swaps. -/
noncomputable def prodEquivSum {n : ℤ} (hn : n % 4 = 1) :
    (twoSq n ×ˢ twoSq (n + 4) : Set _) ≃ matched n ⊕ matched n where
  toFun w :=
    if h : Even (w.1.1.1 + w.1.2.1) then
      Sum.inl ⟨w.1, w.2.1, w.2.2, h, ((parities w.2.1 w.2.2).2.1 hn).1.1 h⟩
    else
      Sum.inr ⟨((w.1.1.1, w.1.1.2), (w.1.2.2, w.1.2.1)), w.2.1, by
        have := w.2.2
        simp only [twoSq, Set.mem_ofPred_eq] at this ⊢
        linarith, by
        have := (parities w.2.1 w.2.2).2.1 hn
        exact ⟨by tauto, by tauto⟩⟩
  invFun s := match s with
    | Sum.inl m => ⟨m.1, m.2.1, m.2.2.1⟩
    | Sum.inr m => ⟨((m.1.1.1, m.1.1.2), (m.1.2.2, m.1.2.1)), m.2.1, by
        have := m.2.2.1
        simp only [twoSq, Set.mem_ofPred_eq] at this ⊢
        linarith⟩
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, h1, h2⟩
    by_cases h : Even (x + u) <;> simp [h]
  right_inv := by
    rintro (⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, h1, h2, h3, h4⟩ | ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, h1, h2, h3, h4⟩)
    · simp [h3]
    · have h2' : v ^ 2 + u ^ 2 = n + 4 := by
        simp only [twoSq, Set.mem_ofPred_eq] at h2; linarith
      have := ((parities h1 h2').2.1 hn).2.1
      have hn3 : ¬ Even (x + v) := by tauto
      simp [hn3]

theorem frames_eq_empty {n : ℤ} (hn : n % 4 = 3) : frames n = ∅ := by
  ext ⟨a, b, c, d⟩
  simp only [frames, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have h2' : (a + d) ^ 2 + (b - c) ^ 2 = n + 4 := by linear_combination 4 * h1 + h2
  exact (parities h2 h2').2.2 hn

theorem card_frames_even {n : ℤ} (hn : Even n) :
    Nat.card (frames n) = Nat.card (twoSq n) * Nat.card (twoSq (n + 4)) := by
  rw [Nat.card_congr (framesEquiv n), matched_eq_prod_of_even hn, Nat.card_congr (Equiv.Set.prod _ _),
    Nat.card_prod]

theorem card_frames_one_mod_four {n : ℤ} (hn : n % 4 = 1) :
    2 * Nat.card (frames n) = Nat.card (twoSq n) * Nat.card (twoSq (n + 4)) := by
  have hf : Finite (matched n) :=
    (((twoSq_finite n).prod (twoSq_finite (n + 4))).subset fun w (hw : w ∈ matched n) => ⟨hw.1, hw.2.1⟩).to_subtype
  rw [← Nat.card_prod, ← Nat.card_congr (Equiv.Set.prod _ _), Nat.card_congr (prodEquivSum hn),
    Nat.card_sum, Nat.card_congr (framesEquiv n)]
  ring

theorem card_twoSq (N : ℕ) (hN : N ≠ 0) :
    (Nat.card (twoSq N) : ℤ) = 4 * ∑ d ∈ N.divisors, chi4 d := by
  rw [← card_two_squares hN, Nat.card_coe_set_eq, ← finsum_one, Nat.cast_finsum_mem (twoSq_finite _)]
  simp [twoSq]

/-- **Frame count, even energy.** For even `n ≥ 2`, the number of `γ ∈ SL₂(ℤ)` (as quadruples)
with `(a − d)² + (b + c)² = n` is `16·(1 ⋆ χ₋₄)(n)·(1 ⋆ χ₋₄)(n + 4)`. -/
theorem card_frames_even_divisors {n : ℕ} (hn : Even n) (h0 : n ≠ 0) :
    (Nat.card (frames n) : ℤ) =
      16 * (∑ d ∈ n.divisors, chi4 d) * ∑ d ∈ (n + 4).divisors, chi4 d := by
  have := card_frames_even (n := (n : ℤ)) (by exact_mod_cast hn.natCast)
  rw [this, Nat.cast_mul, card_twoSq n h0, show ((n : ℤ) + 4) = ((n + 4 : ℕ) : ℤ) by push_cast; ring,
    card_twoSq (n + 4) (by omega)]
  ring

/-- **Frame count, odd energy.** For `n ≡ 1 (mod 4)` the count is `8·(1 ⋆ χ₋₄)(n)·(1 ⋆ χ₋₄)(n + 4)`. -/
theorem card_frames_one_mod_four_divisors {n : ℕ} (hn : n % 4 = 1) :
    (Nat.card (frames n) : ℤ) =
      8 * (∑ d ∈ n.divisors, chi4 d) * ∑ d ∈ (n + 4).divisors, chi4 d := by
  have := card_frames_one_mod_four (n := (n : ℤ)) (by omega)
  have h := congrArg (fun m : ℕ => (m : ℤ)) this
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [card_twoSq n (by omega), show ((n : ℤ) + 4) = ((n + 4 : ℕ) : ℤ) by push_cast; ring,
    card_twoSq (n + 4) (by omega)] at h
  linarith

theorem card_frames_three_mod_four {n : ℤ} (hn : n % 4 = 3) : Nat.card (frames n) = 0 := by
  rw [frames_eq_empty hn]; simp

/-- `SL₂(ℤ)` matrices of frame energy `n`. -/
abbrev framesSL (n : ℤ) :=
  {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // (γ 0 0 - γ 1 1) ^ 2 + (γ 0 1 + γ 1 0) ^ 2 = n}

/-- Matrices and quadruples. -/
def framesSLEquiv (n : ℤ) : framesSL n ≃ frames n where
  toFun γ := ⟨(γ.1 0 0, γ.1 0 1, γ.1 1 0, γ.1 1 1), by
    have := γ.1.2
    rw [Matrix.det_fin_two] at this
    exact ⟨this, γ.2⟩⟩
  invFun g := ⟨⟨!![g.1.1, g.1.2.1; g.1.2.2.1, g.1.2.2.2], by
    rw [Matrix.det_fin_two_of]; exact g.2.1⟩, by simpa using g.2.2⟩
  left_inv γ := by
    apply Subtype.ext; apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv g := rfl

/-- **Square frame count.** The number of `γ = (a b; c d) ∈ SL₂(ℤ)` with
`(a − d)² + (b + c)² = n` is `16·(1 ⋆ χ₋₄)(n)·(1 ⋆ χ₋₄)(n + 4)` for even `n ≥ 2`,
`8·(1 ⋆ χ₋₄)(n)·(1 ⋆ χ₋₄)(n + 4)` for `n ≡ 1 (mod 4)`, and `0` for `n ≡ 3 (mod 4)`. -/
theorem card_framesSL (n : ℕ) (h0 : n ≠ 0) :
    (Nat.card (framesSL n) : ℤ) =
      (if n % 4 = 3 then 0 else if n % 2 = 0 then 16 else 8) *
        (∑ d ∈ n.divisors, chi4 d) * ∑ d ∈ (n + 4).divisors, chi4 d := by
  rw [Nat.card_congr (framesSLEquiv n)]
  rcases Nat.even_or_odd n with he | ho
  · have : n % 4 ≠ 3 := by obtain ⟨k, rfl⟩ := he; omega
    rw [ite_eq_right this, ite_eq_left (Nat.even_iff.1 he), card_frames_even_divisors he h0]
  · rcases (by obtain ⟨k, rfl⟩ := ho; omega : n % 4 = 1 ∨ n % 4 = 3) with h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), card_frames_one_mod_four_divisors h]
    · rw [ite_eq_left h, card_frames_three_mod_four (n := (n : ℤ)) (by omega)]
      simp


/-! ### Lattice moments and the weighted frame sum

The weight-`k` Bergman kernel of `SL₂(ℤ)` at the CM point `i` is `Σ_γ ᾱ(γ)^{−k}`, where
`2α = (a + d) + i(b − c)`. Its arithmetic side groups by frame energy. -/

/-- The `k`-th moment `Σ_{u² + v² = N} (u + vi)^k`, the `N`-th coefficient of `4θ_k`. -/
noncomputable def latticeMoment (k : ℕ) (N : ℤ) : ℂ :=
  ∑ᶠ w ∈ twoSq N, ((w.1 : ℂ) + w.2 * Complex.I) ^ k

theorem I_pow_ne_one {k : ℕ} (hk : ¬ 4 ∣ k) : Complex.I ^ k ≠ 1 := by
  rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h0 : k % 4 ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  generalize k % 4 = r at h4 h0
  interval_cases r
  · exact absurd rfl h0
  all_goals norm_num [Complex.ext_iff, pow_succ]

/-- **Moments vanish off `4 ∣ k`.** Multiplication by `i` permutes the representations of `N`, so
the moment equals `i^k` times itself. This is the lattice side of `f(i) = 0` for `k ≡ 2 (mod 4)`. -/
theorem latticeMoment_eq_zero {k : ℕ} (hk : ¬ 4 ∣ k) (N : ℤ) : latticeMoment k N = 0 := by
  set S := latticeMoment k N with hS
  have hrot : S = Complex.I ^ k * S := by
    rw [hS, latticeMoment, mul_finsum_mem]
    refine finsum_mem_eq_of_bijOn (fun w : ℤ × ℤ => (w.2, -w.1)) ⟨?_, ?_, ?_⟩ ?_
    · rintro ⟨u, v⟩ h
      simp only [twoSq, Set.mem_ofPred_eq] at h ⊢
      linarith
    · rintro ⟨u, v⟩ - ⟨u', v'⟩ - h
      simp only [Prod.mk.injEq, neg_inj] at h
      simp [h.1, h.2]
    · rintro ⟨u, v⟩ h
      refine ⟨(-v, u), ?_, by simp⟩
      simp only [twoSq, Set.mem_ofPred_eq] at h ⊢
      linarith
    · rintro ⟨u, v⟩ -
      have e : (u : ℂ) + v * Complex.I = Complex.I * ((v : ℂ) + ((-u : ℤ) : ℂ) * Complex.I) := by
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      simp only
      rw [e, mul_pow]
  have : (1 - Complex.I ^ k) * S = 0 := by linear_combination hrot
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm (I_pow_ne_one hk)
  · exact h

/-- The frame map `(a, b, c, d) ↦ ((a − d, b + c), (a + d, b − c))` on the ambient type. -/
def frameMap (g : ℤ × ℤ × ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((g.1 - g.2.2.2, g.2.1 + g.2.2.1), (g.1 + g.2.2.2, g.2.1 - g.2.2.1))

theorem frameMap_bijOn (n : ℤ) : Set.BijOn frameMap (frames n) (matched n) := by
  refine ⟨fun g hg => ((framesEquiv n) ⟨g, hg⟩).2, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ - ⟨a', b', c', d'⟩ - h
    simp only [frameMap, Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  · intro w hw
    exact ⟨((framesEquiv n).symm ⟨w, hw⟩).1, ((framesEquiv n).symm ⟨w, hw⟩).2,
      congrArg Subtype.val ((framesEquiv n).apply_symm_apply ⟨w, hw⟩)⟩

/-- The weighted sum over all pairs of representations factors. -/
theorem sum_prod_twoSq (n : ℤ) (k : ℕ) :
    ∑ᶠ w ∈ twoSq n ×ˢ twoSq (n + 4), ((w.2.1 : ℂ) + w.2.2 * Complex.I) ^ k =
      (Nat.card (twoSq n) : ℂ) * latticeMoment k (n + 4) := by
  have h1 := twoSq_finite n
  have h2 := twoSq_finite (n + 4)
  rw [finsum_mem_eq_finite_toFinset_sum _ (h1.prod h2), latticeMoment,
    finsum_mem_eq_finite_toFinset_sum _ h2, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ h1]
  rw [show (h1.prod h2).toFinset = h1.toFinset ×ˢ h2.toFinset by ext; simp, Finset.sum_product]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The frame sum moved to matched pairs. -/
theorem frame_sum_eq_matched (n : ℤ) (k : ℕ) :
    ∑ᶠ g ∈ frames n, (((g.1 + g.2.2.2 : ℤ) : ℂ) + ((g.2.1 - g.2.2.1 : ℤ) : ℂ) * Complex.I) ^ k =
      ∑ᶠ w ∈ matched n, ((w.2.1 : ℂ) + w.2.2 * Complex.I) ^ k :=
  finsum_mem_eq_of_bijOn
    (f := fun g : ℤ × ℤ × ℤ × ℤ => (((g.1 + g.2.2.2 : ℤ) : ℂ) + ((g.2.1 - g.2.2.1 : ℤ) : ℂ) * Complex.I) ^ k)
    (g := fun w : (ℤ × ℤ) × (ℤ × ℤ) => ((w.2.1 : ℂ) + w.2.2 * Complex.I) ^ k)
    frameMap (frameMap_bijOn n) (fun _ _ => rfl)

/-- **Weighted frame sum, even energy.** For even `n`, summing `(2α)^k = ((a + d) + (b − c)i)^k`
over the matrices of frame energy `n` gives `r₂(n)` times the `k`-th moment at `n + 4`: one energy
shell of the Bergman kernel at `i` is a product of an Eisenstein coefficient and a CM coefficient. -/
theorem frame_moment_even {n : ℤ} (hn : Even n) (k : ℕ) :
    ∑ᶠ g ∈ frames n, (((g.1 + g.2.2.2 : ℤ) : ℂ) + ((g.2.1 - g.2.2.1 : ℤ) : ℂ) * Complex.I) ^ k =
      (Nat.card (twoSq n) : ℂ) * latticeMoment k (n + 4) := by
  rw [frame_sum_eq_matched, matched_eq_prod_of_even hn, sum_prod_twoSq]

/-- Swapping `x ↔ y` in the first representation. -/
def swapFirst (w : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := ((w.1.2, w.1.1), w.2)

theorem swapFirst_bijOn {n : ℤ} (hn : n % 4 = 1) :
    Set.BijOn swapFirst (matched n) (twoSq n ×ˢ twoSq (n + 4) \ matched n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨h1, h2, h3, h4⟩
    simp only [twoSq, Set.mem_ofPred_eq] at h1 h2
    have P := (parities h1 h2).2.1 hn
    dsimp only at h3 h4
    refine ⟨⟨show y ^ 2 + x ^ 2 = n by linarith, h2⟩, ?_⟩
    rintro ⟨-, -, h5, h6⟩
    dsimp only [swapFirst] at h5 h6
    tauto
  · rintro ⟨⟨x, y⟩, w⟩ - ⟨⟨x', y'⟩, w'⟩ - h
    simp only [swapFirst, Prod.mk.injEq] at h
    simp [h.1.1, h.1.2, h.2]
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨⟨h1, h2⟩, hm⟩
    simp only [twoSq, Set.mem_ofPred_eq] at h1 h2
    have P := (parities h1 h2).2.1 hn
    refine ⟨((y, x), (u, v)), ⟨show y ^ 2 + x ^ 2 = n by linarith, h2, ?_, ?_⟩, rfl⟩
    · have : ¬ (Even (x + u) ∧ Even (y + v)) := fun h => hm ⟨h1, h2, h⟩
      show Even (y + u); tauto
    · have : ¬ (Even (x + u) ∧ Even (y + v)) := fun h => hm ⟨h1, h2, h⟩
      show Even (x + v); tauto

/-- **Weighted frame sum, `n ≡ 1 (mod 4)`.** Twice the sum of `(2α)^k` over the matrices of frame
energy `n` is `r₂(n)` times the `k`-th moment at `n + 4`: the swap `x ↔ y` exchanges matched and
unmatched pairs. -/
theorem frame_moment_one_mod_four {n : ℤ} (hn : n % 4 = 1) (k : ℕ) :
    2 * ∑ᶠ g ∈ frames n, (((g.1 + g.2.2.2 : ℤ) : ℂ) + ((g.2.1 - g.2.2.1 : ℤ) : ℂ) * Complex.I) ^ k =
      (Nat.card (twoSq n) : ℂ) * latticeMoment k (n + 4) := by
  set G := fun w : (ℤ × ℤ) × (ℤ × ℤ) => ((w.2.1 : ℂ) + w.2.2 * Complex.I) ^ k with hG
  have hsub : matched n ⊆ twoSq n ×ˢ twoSq (n + 4) := fun w hw => ⟨hw.1, hw.2.1⟩
  have hfin : (twoSq n ×ˢ twoSq (n + 4)).Finite := (twoSq_finite n).prod (twoSq_finite _)
  have hswap : ∑ᶠ w ∈ matched n, G w = ∑ᶠ w ∈ twoSq n ×ˢ twoSq (n + 4) \ matched n, G w :=
    finsum_mem_eq_of_bijOn swapFirst (swapFirst_bijOn hn) (fun _ _ => rfl)
  have hU : twoSq n ×ˢ twoSq (n + 4) = matched n ∪ (twoSq n ×ˢ twoSq (n + 4) \ matched n) :=
    (Set.union_sdiff_cancel hsub).symm
  rw [frame_sum_eq_matched, ← sum_prod_twoSq, hU,
    finsum_mem_union Set.disjoint_sdiff_right (hfin.subset hsub) (hfin.subset Set.sdiff_subset),
    ← hswap, two_mul]
end TauTrack.Hub.FrameCount
