module

public import TauTrack.Hub.HexCayley
public import TauTrack.Hub.FrameCount
public import TauTrack.LatticeCounts.LambertChi3

/-!
# Counting the hexagonal frame at energy `n`

The hexagonal twin of `FrameCount`. For `γ = (a b; c d)` the doubled Cayley coordinates at `ρ`
(`HexCayley`) are

  `B̃ = X + Y√−3`, `(X, Y) = (−a + 2b + c + d, a + c − d)`,
  `Ã = U + V√−3`, `(U, V) = (a − 2b + 2c − d, a + d)`,

with `X² + 3Y² = 4n` (the hexagonal frame energy `n = N_{ℤ[ρ]}(√−3 β)`) and `U² + 3V² = 4(n + 3)`.
Conversely every such quadruple with `3 ∣ U + X` comes from exactly one `γ`: the parities are
automatic (`X² + 3Y² ≡ 0 (mod 4)` forces `X ≡ Y (mod 2)`). So the number of `γ` with hexagonal energy
`n` is

* `r(n)·r(n + 3)` for `3 ∣ n` (then `3 ∣ X` and `3 ∣ U`),
* `r(n)·r(n + 3)/2` for `n ≡ 1 (mod 3)` (`X ↦ −X` exchanges `U ≡ −X` and `U ≡ X (mod 3)`),
* `0` for `n ≡ 2 (mod 3)`,

where `r(N) = #{X² + 3Y² = 4N} = 6·(1 ⋆ χ₋₃)(N)` (`TauTrack.LatticeCounts.Lattice.card_hex`). The pattern is the one at `i`
with `(2, 4, χ₋₄)` replaced by `(√−3, 3, χ₋₃)`. Weighting by `Ã^k` gives the energy shells of the
weight-`k` Bergman kernel at `ρ`: `r(n)` times the `k`-th hexagonal moment at `n + 3`, and the moments
vanish unless `6 ∣ k` (`hexMoment_eq_zero_of_odd`, `hexMoment_eq_zero_of_not_three_dvd`).
-/

@[expose] public section

namespace TauTrack.Hub.HexFrameCount

open TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.Hub.FrameCount

/-- Quadruples with `ad − bc = 1` and hexagonal frame energy `n`: `(−a+2b+c+d)² + 3(a+c−d)² = 4n`. -/
def hexFrames (n : ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g | g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧
    (-g.1 + 2 * g.2.1 + g.2.2.1 + g.2.2.2) ^ 2 + 3 * (g.1 + g.2.2.1 - g.2.2.2) ^ 2 = 4 * n}

/-- Doubled Eisenstein integers of norm `n`: `X² + 3Y² = 4n`. -/
def hexSq (n : ℤ) : Set (ℤ × ℤ) := {v | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * n}

/-- Pairs of representations of `n` and `n + 3` with `3 ∣ U + X`. -/
def hexMatched (n : ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {w | w.1 ∈ hexSq n ∧ w.2 ∈ hexSq (n + 3) ∧ 3 ∣ w.1.1 + w.2.1}

/-- The hexagonal frame map `γ ↦ (B̃, Ã)`. -/
def hexMap (g : ℤ × ℤ × ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((-g.1 + 2 * g.2.1 + g.2.2.1 + g.2.2.2, g.1 + g.2.2.1 - g.2.2.2),
    (g.1 - 2 * g.2.1 + 2 * g.2.2.1 - g.2.2.2, g.1 + g.2.2.2))

theorem hex_parity {x y n : ℤ} (h : x ^ 2 + 3 * y ^ 2 = 4 * n) : Even (x + y) := by
  have e1 := sq_emod_four x
  have e2 := sq_emod_four y
  rw [Int.even_iff]
  generalize x ^ 2 = X at *
  generalize y ^ 2 = Y at *
  omega

/-- A square is `0` or `1` modulo `3`, according as `3` divides it. -/
theorem sq_emod_three (x : ℤ) : x ^ 2 % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;> simp [h]

theorem hexFrames_bijOn (n : ℤ) : Set.BijOn hexMap (hexFrames n) (hexMatched n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨h1, h2⟩
    refine ⟨h2, ?_, ⟨c, by simp only [hexMap]; ring⟩⟩
    show (a - 2 * b + 2 * c - d) ^ 2 + 3 * (a + d) ^ 2 = 4 * (n + 3)
    linear_combination 12 * h1 + h2
  · rintro ⟨a, b, c, d⟩ - ⟨a', b', c', d'⟩ - h
    simp only [hexMap, Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨⟨X, Y⟩, ⟨U, V⟩⟩ ⟨h1, h2, ⟨c, hc⟩⟩
    simp only [hexSq, Set.mem_ofPred_eq] at h1 h2 hc
    have p1 := hex_parity h1
    have p2 := hex_parity h2
    rw [Int.even_iff] at p1 p2
    obtain ⟨a, ha⟩ : ∃ a, V + Y - c = 2 * a := ⟨(V + Y - c) / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, X + a - c - (V - a) = 2 * b := ⟨(X + a - c - (V - a)) / 2, by omega⟩
    have eX : X = -a + 2 * b + c + (V - a) := by omega
    have eY : Y = a + c - (V - a) := by omega
    have eU : U = a - 2 * b + 2 * c - (V - a) := by omega
    refine ⟨(a, b, c, V - a), ⟨?_, ?_⟩, ?_⟩
    · show a * (V - a) - b * c = 1
      have h12 : 12 * (a * (V - a) - b * c) = 12 * 1 := by
        rw [eX, eY] at h1; rw [eU] at h2
        linear_combination h2 - h1
      exact mul_left_cancel₀ (by norm_num) h12
    · show (-a + 2 * b + c + (V - a)) ^ 2 + 3 * (a + c - (V - a)) ^ 2 = 4 * n
      rw [← eX, ← eY]; exact h1
    · simp only [hexMap, Prod.mk.injEq]
      omega

theorem hexSq_finite (n : ℤ) : (hexSq n).Finite := by
  refine ((Set.finite_Icc (-(4 * n)) (4 * n)).prod (Set.finite_Icc (-(4 * n)) (4 * n))).subset ?_
  rintro ⟨x, y⟩ h
  simp only [hexSq, Set.mem_ofPred_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  have := Int.le_self_sq x; have := Int.le_self_sq y
  have := Int.le_self_sq (-x); have := Int.le_self_sq (-y)
  have := sq_nonneg x; have := sq_nonneg y
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem dvd_three_of_hexSq {n x y : ℤ} (h : x ^ 2 + 3 * y ^ 2 = 4 * n) (hn : n % 3 = 0) :
    3 ∣ x := by
  have e := sq_emod_three x
  have : x ^ 2 % 3 = 0 := by omega
  rw [e] at this
  split_ifs at this with hx
  · exact Int.dvd_of_emod_eq_zero hx
  · omega

theorem not_dvd_three_of_hexSq {n x y : ℤ} (h : x ^ 2 + 3 * y ^ 2 = 4 * n) (hn : n % 3 = 1) :
    x % 3 ≠ 0 := by
  intro hx
  have e := sq_emod_three x
  simp only [hx, ite_true] at e
  omega

theorem hexSq_eq_empty {n : ℤ} (hn : n % 3 = 2) : hexSq n = ∅ := by
  ext ⟨x, y⟩
  simp only [hexSq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have e := sq_emod_three x
  split_ifs at e <;> omega

theorem hexMatched_eq_prod {n : ℤ} (hn : n % 3 = 0) :
    hexMatched n = hexSq n ×ˢ hexSq (n + 3) := by
  ext ⟨⟨x, y⟩, ⟨u, v⟩⟩
  simp only [hexMatched, hexSq, Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, dvd_add (dvd_three_of_hexSq h1 hn) (dvd_three_of_hexSq h2 (by omega))⟩

/-- Negating `X`. -/
def negFirst (w : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := ((-w.1.1, w.1.2), w.2)

theorem negFirst_bijOn {n : ℤ} (hn : n % 3 = 1) :
    Set.BijOn negFirst (hexMatched n) (hexSq n ×ˢ hexSq (n + 3) \ hexMatched n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨h1, h2, h3⟩
    simp only [hexSq, Set.mem_ofPred_eq] at h1 h2
    have hx := not_dvd_three_of_hexSq h1 hn
    refine ⟨⟨show (-x) ^ 2 + 3 * y ^ 2 = 4 * n by linarith, h2⟩, ?_⟩
    rintro ⟨-, -, h4⟩
    dsimp only [negFirst] at h3 h4
    omega
  · rintro ⟨⟨x, y⟩, w⟩ - ⟨⟨x', y'⟩, w'⟩ - h
    simp only [negFirst, Prod.mk.injEq, neg_inj] at h
    simp [h.1.1, h.1.2, h.2]
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨⟨h1, h2⟩, hm⟩
    simp only [hexSq, Set.mem_ofPred_eq] at h1 h2
    have hx := not_dvd_three_of_hexSq h1 hn
    have hu := not_dvd_three_of_hexSq h2 (by omega)
    have h3 : ¬ 3 ∣ x + u := fun h => hm ⟨h1, h2, h⟩
    refine ⟨((-x, y), (u, v)), ⟨show (-x) ^ 2 + 3 * y ^ 2 = 4 * n by linarith, h2, ?_⟩, ?_⟩
    · show 3 ∣ -x + u
      rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h4 | h4 <;>
      rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h5 | h5 <;> omega
    · simp [negFirst]

theorem card_hexFrames_three_dvd {n : ℤ} (hn : n % 3 = 0) :
    Nat.card (hexFrames n) = Nat.card (hexSq n) * Nat.card (hexSq (n + 3)) := by
  rw [Nat.card_congr (hexFrames_bijOn n).equiv, hexMatched_eq_prod hn,
    Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

theorem card_hexFrames_one_mod_three {n : ℤ} (hn : n % 3 = 1) :
    2 * Nat.card (hexFrames n) = Nat.card (hexSq n) * Nat.card (hexSq (n + 3)) := by
  have hsub : hexMatched n ⊆ hexSq n ×ˢ hexSq (n + 3) := fun w hw => ⟨hw.1, hw.2.1⟩
  have hfin : (hexSq n ×ˢ hexSq (n + 3)).Finite := (hexSq_finite n).prod (hexSq_finite _)
  have e1 := Set.ncard_union_eq (Set.disjoint_sdiff_right (s := hexMatched n))
    (hfin.subset hsub) (hfin.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel hsub, ← (negFirst_bijOn hn).image_eq,
    (negFirst_bijOn hn).injOn.ncard_image] at e1
  rw [Nat.card_congr (hexFrames_bijOn n).equiv, ← Nat.card_prod,
    ← Nat.card_congr (Equiv.Set.prod _ _), Nat.card_coe_set_eq, Nat.card_coe_set_eq, e1]
  ring

theorem card_hexFrames_two_mod_three {n : ℤ} (hn : n % 3 = 2) : Nat.card (hexFrames n) = 0 := by
  rw [Nat.card_congr (hexFrames_bijOn n).equiv]
  have : hexMatched n = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, -⟩
    rw [hexSq_eq_empty hn] at h1
    exact h1
  rw [this]; simp

theorem card_hexSq (N : ℕ) (hN : N ≠ 0) :
    (Nat.card (hexSq N) : ℤ) = 6 * ∑ d ∈ N.divisors, chi3 d := by
  rw [← card_hex hN, Nat.card_coe_set_eq, ← finsum_one, Nat.cast_finsum_mem (hexSq_finite _)]
  simp [hexSq]

/-- `SL₂(ℤ)` matrices of hexagonal frame energy `n`. -/
abbrev hexFramesSL (n : ℤ) :=
  {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ //
    (-γ 0 0 + 2 * γ 0 1 + γ 1 0 + γ 1 1) ^ 2 + 3 * (γ 0 0 + γ 1 0 - γ 1 1) ^ 2 = 4 * n}

def hexFramesSLEquiv (n : ℤ) : hexFramesSL n ≃ hexFrames n where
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

/-- **Hexagonal frame count.** The number of `γ ∈ SL₂(ℤ)` of hexagonal frame energy `n ≥ 1`
(`N_{ℤ[ρ]}(√−3 β) = n`, i.e. `cosh d(ρ, γρ) = 1 + 2n/3`) is `36·(1 ⋆ χ₋₃)(n)·(1 ⋆ χ₋₃)(n + 3)` for
`3 ∣ n`, `18·(1 ⋆ χ₋₃)(n)·(1 ⋆ χ₋₃)(n + 3)` for `n ≡ 1 (mod 3)`, and `0` for `n ≡ 2 (mod 3)`. -/
theorem card_hexFramesSL (n : ℕ) (h0 : n ≠ 0) :
    (Nat.card (hexFramesSL n) : ℤ) =
      (if n % 3 = 2 then 0 else if n % 3 = 0 then 36 else 18) *
        (∑ d ∈ n.divisors, chi3 d) * ∑ d ∈ (n + 3).divisors, chi3 d := by
  rw [Nat.card_congr (hexFramesSLEquiv n)]
  have e3 : ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) := by push_cast; ring
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left h,
      card_hexFrames_three_dvd (n := (n : ℤ)) (by omega), Nat.cast_mul, card_hexSq n h0, e3,
      card_hexSq (n + 3) (by omega)]
    ring
  · have := card_hexFrames_one_mod_three (n := (n : ℤ)) (by omega)
    have h' := congrArg (fun m : ℕ => (m : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h'
    rw [card_hexSq n h0, e3, card_hexSq (n + 3) (by omega)] at h'
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith
  · rw [ite_eq_left h, card_hexFrames_two_mod_three (n := (n : ℤ)) (by omega)]
    simp


/-! ### Hexagonal moments and the weighted frame sum at `ρ` -/

/-- The embedding `(U, V) ↦ U + V√−3` of the doubled Eisenstein integers into `ℂ`. -/
noncomputable def emb (w : ℤ × ℤ) : ℂ := (w.1 : ℂ) + w.2 * (Real.sqrt 3 * Complex.I)

/-- The `k`-th hexagonal moment `Σ_{U² + 3V² = 4N} (U + V√−3)^k`: `2^k` times the `N`-th coefficient of
the CM theta series `Σ_{x ∈ ℤ[ρ]} x^k q^{Nx}`. -/
noncomputable def hexMoment (k : ℕ) (N : ℤ) : ℂ := ∑ᶠ w ∈ hexSq N, emb w ^ k

/-- `ρ = (−1 + √−3)/2` in `ℂ`. -/
noncomputable def rhoC : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

theorem sqrt3_mul_I_sq : (Real.sqrt 3 * Complex.I) ^ 2 = -3 := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast; ring

theorem rhoC_pow_three : rhoC ^ 3 = 1 := by
  have h := sqrt3_mul_I_sq
  rw [rhoC]
  generalize Real.sqrt 3 * Complex.I = s at h ⊢
  linear_combination ((s - 3) / 8) * h

theorem rhoC_pow_ne_one {k : ℕ} (hk : ¬ 3 ∣ k) : rhoC ^ k ≠ 1 := by
  rw [← Nat.div_add_mod k 3, pow_add, pow_mul, rhoC_pow_three, one_pow, one_mul]
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h0 : k % 3 ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  generalize k % 3 = r at h3 h0
  have hre : ∀ z : ℂ, z.re ≠ 1 → z ≠ 1 := fun z hz h => hz (by rw [h]; simp)
  have hs : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  interval_cases r
  · exact absurd rfl h0
  · apply hre; simp [rhoC]; norm_num
  · apply hre; simp [rhoC, pow_two]; rw [hs]; norm_num

/-- Multiplication by `ρ` on doubled coordinates: `(U, V) ↦ ((−U − 3V)/2, (U − V)/2)`. -/
def rotRho (w : ℤ × ℤ) : ℤ × ℤ := ((-w.1 - 3 * w.2) / 2, (w.1 - w.2) / 2)

theorem emb_rotRho {N : ℤ} {w : ℤ × ℤ} (hw : w ∈ hexSq N) : emb (rotRho w) = rhoC * emb w := by
  obtain ⟨U, V⟩ := w
  have hp := hex_parity hw
  rw [Int.even_iff] at hp
  dsimp only at hp
  obtain ⟨p, hp1⟩ : ∃ p, -U - 3 * V = 2 * p := ⟨(-U - 3 * V) / 2, by omega⟩
  obtain ⟨q, hq1⟩ : ∃ q, U - V = 2 * q := ⟨(U - V) / 2, by omega⟩
  have e1 : (-U - 3 * V) / 2 = p := by omega
  have e2 : (U - V) / 2 = q := by omega
  simp only [emb, rotRho, e1, e2, rhoC]
  have cp : (p : ℂ) = (-(U : ℂ) - 3 * V) / 2 := by
    have := congrArg (fun m : ℤ => (m : ℂ)) hp1; push_cast at this; linear_combination -this / 2
  have cq : (q : ℂ) = ((U : ℂ) - V) / 2 := by
    have := congrArg (fun m : ℤ => (m : ℂ)) hq1; push_cast at this; linear_combination -this / 2
  rw [cp, cq]
  have h := sqrt3_mul_I_sq
  generalize Real.sqrt 3 * Complex.I = s at h ⊢
  linear_combination (-(V : ℂ) / 2) * h

theorem rotRho_bijOn (N : ℤ) : Set.BijOn rotRho (hexSq N) (hexSq N) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨U, V⟩ h
    have hp := hex_parity h
    rw [Int.even_iff] at hp
    dsimp only at hp
    simp only [hexSq, Set.mem_ofPred_eq, rotRho] at h ⊢
    obtain ⟨p, hp1⟩ : ∃ p, -U - 3 * V = 2 * p := ⟨(-U - 3 * V) / 2, by omega⟩
    obtain ⟨q, hq1⟩ : ∃ q, U - V = 2 * q := ⟨(U - V) / 2, by omega⟩
    rw [show (-U - 3 * V) / 2 = p by omega, show (U - V) / 2 = q by omega]
    have e : 4 * (p ^ 2 + 3 * q ^ 2) = 4 * (4 * N) := by
      rw [show 4 * (p ^ 2 + 3 * q ^ 2) = (2 * p) ^ 2 + 3 * (2 * q) ^ 2 by ring, ← hp1, ← hq1]
      linear_combination 4 * h
    exact mul_left_cancel₀ (by norm_num) e
  · rintro ⟨U, V⟩ h ⟨U', V'⟩ h' e
    have hp := hex_parity h
    have hp' := hex_parity h'
    rw [Int.even_iff] at hp hp'
    dsimp only at hp hp'
    simp only [rotRho, Prod.mk.injEq] at e
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨U, V⟩ h
    have hp := hex_parity h
    rw [Int.even_iff] at hp
    dsimp only at hp
    obtain ⟨p, hp1⟩ : ∃ p, -U + 3 * V = 2 * p := ⟨(-U + 3 * V) / 2, by omega⟩
    obtain ⟨q, hq1⟩ : ∃ q, -U - V = 2 * q := ⟨(-U - V) / 2, by omega⟩
    refine ⟨(p, q), ?_, ?_⟩
    · simp only [hexSq, Set.mem_ofPred_eq] at h ⊢
      have e : 4 * (p ^ 2 + 3 * q ^ 2) = 4 * (4 * N) := by
        rw [show 4 * (p ^ 2 + 3 * q ^ 2) = (2 * p) ^ 2 + 3 * (2 * q) ^ 2 by ring, ← hp1, ← hq1]
        linear_combination 4 * h
      exact mul_left_cancel₀ (by norm_num) e
    · simp only [rotRho, Prod.mk.injEq]
      omega

/-- **Hexagonal moments vanish off `3 ∣ k`.** Multiplication by `ρ` permutes the representations. -/
theorem hexMoment_eq_zero_of_not_three_dvd {k : ℕ} (hk : ¬ 3 ∣ k) (N : ℤ) : hexMoment k N = 0 := by
  set S := hexMoment k N with hS
  have hrot : S = rhoC ^ k * S := by
    rw [hS, hexMoment, mul_finsum_mem]
    symm
    refine finsum_mem_eq_of_bijOn rotRho (rotRho_bijOn N) ?_
    intro w hw
    rw [emb_rotRho hw, mul_pow]
  have : (1 - rhoC ^ k) * S = 0 := by linear_combination hrot
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm (rhoC_pow_ne_one hk)
  · exact h

/-- **Hexagonal moments vanish for odd `k`.** Negation permutes the representations. -/
theorem hexMoment_eq_zero_of_odd {k : ℕ} (hk : Odd k) (N : ℤ) : hexMoment k N = 0 := by
  set S := hexMoment k N with hS
  have hneg : S = -S := by
    rw [hS, hexMoment, ← finsum_mem_neg_distrib _ (hexSq_finite N)]
    symm
    refine finsum_mem_eq_of_bijOn (fun w : ℤ × ℤ => (-w.1, -w.2)) ⟨?_, ?_, ?_⟩ ?_
    · rintro ⟨U, V⟩ h
      simp only [hexSq, Set.mem_ofPred_eq] at h ⊢
      linarith
    · rintro ⟨U, V⟩ - ⟨U', V'⟩ - e
      simp only [Prod.mk.injEq, neg_inj] at e
      simp [e.1, e.2]
    · rintro ⟨U, V⟩ h
      refine ⟨(-U, -V), ?_, by simp⟩
      simp only [hexSq, Set.mem_ofPred_eq] at h ⊢
      linarith
    · rintro ⟨U, V⟩ -
      simp only [emb]
      push_cast
      rw [show -(U : ℂ) + -(V : ℂ) * (Real.sqrt 3 * Complex.I) =
        -((U : ℂ) + V * (Real.sqrt 3 * Complex.I)) by ring, neg_pow, hk.neg_one_pow]
      ring
  have : (2 : ℂ) * S = 0 := by linear_combination hneg
  simpa using this

/-- The weighted sum over all pairs factors. -/
theorem sum_prod_hexSq (n : ℤ) (k : ℕ) :
    ∑ᶠ w ∈ hexSq n ×ˢ hexSq (n + 3), emb w.2 ^ k = (Nat.card (hexSq n) : ℂ) * hexMoment k (n + 3) := by
  have h1 := hexSq_finite n
  have h2 := hexSq_finite (n + 3)
  rw [finsum_mem_eq_finite_toFinset_sum _ (h1.prod h2), hexMoment,
    finsum_mem_eq_finite_toFinset_sum _ h2, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ h1]
  rw [show (h1.prod h2).toFinset = h1.toFinset ×ˢ h2.toFinset by ext; simp, Finset.sum_product]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The weight `Ã(γ)^k` of a quadruple. -/
noncomputable def hexWeight (k : ℕ) (g : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  emb (g.1 - 2 * g.2.1 + 2 * g.2.2.1 - g.2.2.2, g.1 + g.2.2.2) ^ k

theorem hexFrame_sum_eq_matched (n : ℤ) (k : ℕ) :
    ∑ᶠ g ∈ hexFrames n, hexWeight k g = ∑ᶠ w ∈ hexMatched n, emb w.2 ^ k :=
  finsum_mem_eq_of_bijOn (f := hexWeight k) (g := fun w : (ℤ × ℤ) × (ℤ × ℤ) => emb w.2 ^ k)
    hexMap (hexFrames_bijOn n) (fun _ _ => rfl)

/-- **Weighted hexagonal frame sum, `3 ∣ n`.** Summing `Ã(γ)^k` over the matrices of hexagonal
energy `n` gives `r(n)` times the `k`-th hexagonal moment at `n + 3`. -/
theorem hexFrame_moment_three_dvd {n : ℤ} (hn : n % 3 = 0) (k : ℕ) :
    ∑ᶠ g ∈ hexFrames n, hexWeight k g = (Nat.card (hexSq n) : ℂ) * hexMoment k (n + 3) := by
  rw [hexFrame_sum_eq_matched, hexMatched_eq_prod hn, sum_prod_hexSq]

/-- **Weighted hexagonal frame sum, `n ≡ 1 (mod 3)`.** Twice the sum is `r(n)` times the moment. -/
theorem hexFrame_moment_one_mod_three {n : ℤ} (hn : n % 3 = 1) (k : ℕ) :
    2 * ∑ᶠ g ∈ hexFrames n, hexWeight k g = (Nat.card (hexSq n) : ℂ) * hexMoment k (n + 3) := by
  set G := fun w : (ℤ × ℤ) × (ℤ × ℤ) => emb w.2 ^ k with hG
  have hsub : hexMatched n ⊆ hexSq n ×ˢ hexSq (n + 3) := fun w hw => ⟨hw.1, hw.2.1⟩
  have hfin : (hexSq n ×ˢ hexSq (n + 3)).Finite := (hexSq_finite n).prod (hexSq_finite _)
  have hswap : ∑ᶠ w ∈ hexMatched n, G w = ∑ᶠ w ∈ hexSq n ×ˢ hexSq (n + 3) \ hexMatched n, G w :=
    finsum_mem_eq_of_bijOn negFirst (negFirst_bijOn hn) (fun _ _ => rfl)
  have hU : hexSq n ×ˢ hexSq (n + 3) = hexMatched n ∪ (hexSq n ×ˢ hexSq (n + 3) \ hexMatched n) :=
    (Set.union_sdiff_cancel hsub).symm
  rw [hexFrame_sum_eq_matched, ← sum_prod_hexSq, hU,
    finsum_mem_union Set.disjoint_sdiff_right (hfin.subset hsub) (hfin.subset Set.sdiff_subset),
    ← hswap, two_mul]

end TauTrack.Hub.HexFrameCount
