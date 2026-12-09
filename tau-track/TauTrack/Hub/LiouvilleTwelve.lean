module

public import TauTrack.Hub.HexSublattice

/-!
# Liouville's formula for `x² + y² + 3z² + 3w²`, by classes modulo `2` in `ℤ[ρ]²`

Write `z = x + yρ ∈ ℤ[ρ]` with norm `Nm(x, y) = x² − xy + y²`, and let `T(n)` be the pairs
`(z₁, z₂) ∈ ℤ[ρ]²` with `Nm z₁ + Nm z₂ = n` (the lattice `A₂ ⊕ A₂`). Sort them by their classes in
`(ℤ[ρ]/2)² = 𝔽₄²`, the class of `x + yρ` being the parities of `(x, y)`.

* Rotating `z₁` or `z₂` alone by `ρ` (`rot (x, y) = (−y, x − y)`) preserves `T(n)` and cycles the
  non-zero classes of that component. So the nine classes with both components non-zero have one size
  `t`, the three with `z₂ ≡ 0` one size `s₁`, and the three with `z₁ ≡ 0` one size `s₂`.
* The isotropic line `z₁ ≡ z₂` is the image of `T(n/2)` under `(u, v) ↦ (u + v, u − v)` (the matrix
  `[[1, 1], [1, −1]]`, with `N(u + v) + N(u − v) = 2(N u + N v)`): a similitude of norm `2` of
  `A₂ ⊕ A₂` onto its sublattice `{z₁ ≡ z₂ mod 2}`. Hence `#T(n/2) = F₀ + 3t`.
* The class `0` is `2·T(n/4)`, of size `F₀`.
* `ℤ[√−3]² ⊂ ℤ[ρ]²` is `y₁, y₂` even, i.e. the classes in `𝔽₂²`, of size `F₀ + s₁ + s₂ + t`; and
  `x + 2kρ = (x − k) + k√−3` has norm `(x − k)² + 3k²`.

Since `#T(n) = F₀ + 3s₁ + 3s₂ + 9t`, eliminating gives

  `3·#{x² + y² + 3z² + 3w² = n} = #T(n) − 2·#T(n/2) + 4·#T(n/4)`   (`three_mul_ncard_Q`),

and with `#T(m) = 12σ(m) − 36σ(m/3)` (S56 `thetaHex_sq`, `a² = 1 + 12S − 36S(x³)`) this is Liouville's

  `#{x² + y² + 3z² + 3w² = n} = 4σ(n) − 8σ(n/2) − 12σ(n/3) + 16σ(n/4) + 24σ(n/6) − 48σ(n/12)`.
-/

@[expose] public section

namespace TauTrack.Hub.LiouvilleTwelve

/-- The norm `x² − xy + y²` of `x + yρ`. -/
def Nm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

/-- Pairs in `ℤ[ρ]²` of total norm `n`. -/
def T (n : ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) := {p | Nm p.1 + Nm p.2 = n}

/-- The class modulo `2`. -/
def cl (z : ℤ × ℤ) : ℤ × ℤ := (z.1 % 2, z.2 % 2)

/-- Multiplication by `ρ`: `(x + yρ)ρ = −y + (x − y)ρ`. -/
def rot (z : ℤ × ℤ) : ℤ × ℤ := (-z.2, z.1 - z.2)

/-- Its inverse, multiplication by `ρ²`. -/
def rotInv (z : ℤ × ℤ) : ℤ × ℤ := (z.2 - z.1, -z.1)

theorem Nm_rot (z : ℤ × ℤ) : Nm (rot z) = Nm z := by simp only [Nm, rot]; ring

theorem Nm_rotInv (z : ℤ × ℤ) : Nm (rotInv z) = Nm z := by simp only [Nm, rotInv]; ring

theorem rot_rotInv (z : ℤ × ℤ) : rot (rotInv z) = z := by simp [rot, rotInv]

theorem rotInv_rot (z : ℤ × ℤ) : rotInv (rot z) = z := by simp [rot, rotInv]

theorem Nm_nonneg (z : ℤ × ℤ) : 0 ≤ Nm z := by
  simp only [Nm]; nlinarith [sq_nonneg (z.1 - z.2), sq_nonneg z.1, sq_nonneg z.2]

theorem sq_le_two_Nm (z : ℤ × ℤ) : z.1 ^ 2 ≤ 2 * Nm z ∧ z.2 ^ 2 ≤ 2 * Nm z := by
  simp only [Nm]
  constructor <;> nlinarith [sq_nonneg (z.1 - 2 * z.2), sq_nonneg (2 * z.1 - z.2)]

theorem T_finite (n : ℤ) : (T n).Finite := by
  have hbox : T n ⊆ (Set.Icc (-(2 * n)) (2 * n) ×ˢ Set.Icc (-(2 * n)) (2 * n)) ×ˢ
      (Set.Icc (-(2 * n)) (2 * n) ×ˢ Set.Icc (-(2 * n)) (2 * n)) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [T, Set.mem_ofPred_eq] at h
    have h1 := sq_le_two_Nm (a, b)
    have h2 := sq_le_two_Nm (c, d)
    have n1 := Nm_nonneg (a, b)
    have n2 := Nm_nonneg (c, d)
    simp only at h1 h2
    have := Int.le_self_sq a; have := Int.le_self_sq b
    have := Int.le_self_sq c; have := Int.le_self_sq d
    have := Int.le_self_sq (-a); have := Int.le_self_sq (-b)
    have := Int.le_self_sq (-c); have := Int.le_self_sq (-d)
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  exact ((((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))).subset hbox

/-- The finite set `T(n)`. -/
noncomputable def Tf (n : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (T_finite n).toFinset

theorem mem_Tf {n : ℤ} {p : (ℤ × ℤ) × (ℤ × ℤ)} : p ∈ Tf n ↔ Nm p.1 + Nm p.2 = n := by
  simp [Tf, T]

/-- The number of pairs of `T(n)` in the class `(c₁, c₂)`. -/
noncomputable def F (n : ℤ) (c₁ c₂ : ℤ × ℤ) : ℕ :=
  ((Tf n).filter fun p => cl p.1 = c₁ ∧ cl p.2 = c₂).card

/-- Rotating the first component: class `(a, b) ↦ (b, a + b)`. -/
theorem F_rot_left (n : ℤ) {a b : ℤ} (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2) (c : ℤ × ℤ) :
    F n (a, b) c = F n (b, (a + b) % 2) c := by
  unfold F
  refine Finset.card_nbij' (fun p => (rot p.1, p.2)) (fun p => (rotInv p.1, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, w⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Tf, cl, Prod.mk.injEq] at hp ⊢
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hp
    refine ⟨by rw [Nm_rot]; exact h1, ⟨?_, ?_⟩, h4⟩ <;> simp only [rot] <;> omega
  · rintro ⟨⟨x, y⟩, w⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Tf, cl, Prod.mk.injEq] at hp ⊢
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hp
    refine ⟨by rw [Nm_rotInv]; exact h1, ⟨?_, ?_⟩, h4⟩ <;> simp only [rotInv] <;> omega
  · rintro ⟨z, w⟩ -; simp [rotInv_rot]
  · rintro ⟨z, w⟩ -; simp [rot_rotInv]

/-- Rotating the second component. -/
theorem F_rot_right (n : ℤ) {a b : ℤ} (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2) (c : ℤ × ℤ) :
    F n c (a, b) = F n c (b, (a + b) % 2) := by
  unfold F
  refine Finset.card_nbij' (fun p => (p.1, rot p.2)) (fun p => (p.1, rotInv p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨w, ⟨x, y⟩⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Tf, cl, Prod.mk.injEq] at hp ⊢
    obtain ⟨h1, h4, ⟨h2, h3⟩⟩ := hp
    refine ⟨by rw [Nm_rot]; exact h1, h4, ⟨?_, ?_⟩⟩ <;> simp only [rot] <;> omega
  · rintro ⟨w, ⟨x, y⟩⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Tf, cl, Prod.mk.injEq] at hp ⊢
    obtain ⟨h1, h4, ⟨h2, h3⟩⟩ := hp
    refine ⟨by rw [Nm_rotInv]; exact h1, h4, ⟨?_, ?_⟩⟩ <;> simp only [rotInv] <;> omega
  · rintro ⟨w, z⟩ -; simp [rotInv_rot]
  · rintro ⟨w, z⟩ -; simp [rot_rotInv]

/-- The four classes. -/
def C4 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

theorem cl_mem_C4 (z : ℤ × ℤ) : cl z ∈ C4 := by
  simp only [C4, cl, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Fibrewise count of `T(n)` by a class-valued function. -/
theorem card_filter_eq_sum {n : ℤ} (Q : (ℤ × ℤ) × (ℤ × ℤ) → Prop) [DecidablePred Q]
    (D : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hD : ∀ p ∈ Tf n, Q p ↔ (cl p.1, cl p.2) ∈ D) :
    ((Tf n).filter Q).card = ∑ c ∈ D, F n c.1 c.2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (cl p.1, cl p.2)) (t := D)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    unfold F
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, by rw [← h2], by rw [← h2]⟩
    · rintro ⟨h1, h2, h3⟩
      have e : (cl p.1, cl p.2) = c := Prod.ext h2 h3
      exact ⟨⟨h1, (hD p h1).2 (e ▸ hc)⟩, e⟩
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    exact (hD p hp.1).1 hp.2


/-- The rotations make the non-zero classes of each component equal in size. -/
theorem F_left_eq (n : ℤ) (c : ℤ × ℤ) : F n (0, 1) c = F n (1, 0) c ∧ F n (1, 1) c = F n (1, 0) c := by
  have h1 := F_rot_left n (a := 1) (b := 0) (by norm_num) (by norm_num) c
  have h2 := F_rot_left n (a := 0) (b := 1) (by norm_num) (by norm_num) c
  norm_num at h1 h2
  exact ⟨h1.symm, by rw [← h2, ← h1]⟩

theorem F_right_eq (n : ℤ) (c : ℤ × ℤ) : F n c (0, 1) = F n c (1, 0) ∧ F n c (1, 1) = F n c (1, 0) := by
  have h1 := F_rot_right n (a := 1) (b := 0) (by norm_num) (by norm_num) c
  have h2 := F_rot_right n (a := 0) (b := 1) (by norm_num) (by norm_num) c
  norm_num at h1 h2
  exact ⟨h1.symm, by rw [← h2, ← h1]⟩

/-- `#T(n) = F₀ + 3s₁ + 3s₂ + 9t`. -/
theorem card_Tf (n : ℤ) :
    (Tf n).card = F n (0, 0) (0, 0) + 3 * F n (1, 0) (0, 0) + 3 * F n (0, 0) (1, 0) +
      9 * F n (1, 0) (1, 0) := by
  have h := card_filter_eq_sum (n := n) (fun _ => True) (C4 ×ˢ C4)
    (fun p _ => by simp [cl_mem_C4])
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  rw [h, Finset.sum_product]
  simp [C4, Finset.sum_insert, Finset.sum_singleton]
  have l0 := F_left_eq n (0, 0); have l1 := F_left_eq n (1, 0)
  have l2 := F_left_eq n (0, 1); have l3 := F_left_eq n (1, 1)
  have r0 := F_right_eq n (0, 0); have r1 := F_right_eq n (1, 0)
  omega

/-- The isotropic line `z₁ ≡ z₂`: `#{p ∈ T(n) : cl z₁ = cl z₂} = F₀ + 3t`. -/
theorem card_diag (n : ℤ) :
    ((Tf n).filter fun p => cl p.1 = cl p.2).card = F n (0, 0) (0, 0) + 3 * F n (1, 0) (1, 0) := by
  rw [card_filter_eq_sum (n := n) _ {((0, 0), (0, 0)), ((1, 0), (1, 0)), ((0, 1), (0, 1)), ((1, 1), (1, 1))}]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have l1 := F_left_eq n (1, 0); have l2 := F_left_eq n (0, 1); have l3 := F_left_eq n (1, 1)
    have r1 := F_right_eq n (1, 0)
    dsimp only
    omega
  · intro p _
    have h1 := cl_mem_C4 p.1
    have h2 := cl_mem_C4 p.2
    simp only [C4, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp [h1, h2]

/-- The `ℤ[√−3]²` part `y₁, y₂` even: `F₀ + s₁ + s₂ + t`. -/
theorem card_even (n : ℤ) :
    ((Tf n).filter fun p => p.1.2 % 2 = 0 ∧ p.2.2 % 2 = 0).card =
      F n (0, 0) (0, 0) + F n (1, 0) (0, 0) + F n (0, 0) (1, 0) + F n (1, 0) (1, 0) := by
  rw [card_filter_eq_sum (n := n) _ {((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0))}]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only
    ring
  · intro p _
    have h1 := cl_mem_C4 p.1
    have h2 := cl_mem_C4 p.2
    simp only [C4, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, cl]
    simp only [cl, Prod.mk.injEq] at h1 h2
    omega

theorem Nm_add_Nm_sub (u v : ℤ × ℤ) :
    Nm (u.1 + v.1, u.2 + v.2) + Nm (u.1 - v.1, u.2 - v.2) = 2 * (Nm u + Nm v) := by
  simp only [Nm]; ring

/-- **A norm-doubling similitude onto the isotropic line.** `(u, v) ↦ (u + v, u − v)` is a
bijection from `T(m)` onto the isotropic line `{cl z₁ = cl z₂}` of `T(2m)`. -/
theorem card_diag_two_mul (m : ℤ) :
    ((Tf (2 * m)).filter fun p => cl p.1 = cl p.2).card = (Tf m).card := by
  symm
  refine Finset.card_nbij' (fun p => ((p.1.1 + p.2.1, p.1.2 + p.2.2), (p.1.1 - p.2.1, p.1.2 - p.2.2)))
    (fun p => (((p.1.1 + p.2.1) / 2, (p.1.2 + p.2.2) / 2), ((p.1.1 - p.2.1) / 2, (p.1.2 - p.2.2) / 2)))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_coe, mem_Tf, Finset.coe_filter, Set.mem_ofPred_eq, cl, Prod.mk.injEq] at hp ⊢
    refine ⟨?_, by omega, by omega⟩
    have := Nm_add_Nm_sub (a, b) (c, d)
    simp only at this
    rw [this, hp]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_coe, mem_Tf, Finset.coe_filter, Set.mem_ofPred_eq, cl, Prod.mk.injEq] at hp ⊢
    obtain ⟨h, h1, h2⟩ := hp
    obtain ⟨u1, hu1⟩ : ∃ u, a + c = 2 * u := ⟨(a + c) / 2, by omega⟩
    obtain ⟨u2, hu2⟩ : ∃ u, b + d = 2 * u := ⟨(b + d) / 2, by omega⟩
    obtain ⟨v1, hv1⟩ : ∃ v, a - c = 2 * v := ⟨(a - c) / 2, by omega⟩
    obtain ⟨v2, hv2⟩ : ∃ v, b - d = 2 * v := ⟨(b - d) / 2, by omega⟩
    rw [hu1, hu2, hv1, hv2, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]
    have ha : a = u1 + v1 := by omega
    have hb : b = u2 + v2 := by omega
    have hc : c = u1 - v1 := by omega
    have hd : d = u2 - v2 := by omega
    subst ha hb hc hd
    have := Nm_add_Nm_sub (u1, u2) (v1, v2)
    simp only at this
    linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ -
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [mem_Tf, Finset.coe_filter, Set.mem_ofPred_eq, cl, Prod.mk.injEq] at hp
    simp only [Prod.mk.injEq]
    omega

theorem Nm_emod_two (z : ℤ × ℤ) : (Nm z) % 2 = if cl z = (0, 0) then 0 else 1 := by
  obtain ⟨x, y⟩ := z
  simp only [Nm, cl, Prod.mk.injEq, pow_two]
  rw [Int.add_emod, Int.sub_emod, Int.mul_emod x x, Int.mul_emod x y, Int.mul_emod y y]
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h1 | h1 <;>
  rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h2 | h2 <;> simp [h1, h2]

/-- On odd `n` the isotropic line is empty. -/
theorem card_diag_odd {n : ℤ} (hn : n % 2 = 1) :
    ((Tf n).filter fun p => cl p.1 = cl p.2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp he
  rw [mem_Tf] at hp
  have h1 := Nm_emod_two p.1
  have h2 := Nm_emod_two p.2
  rw [he] at h1
  split_ifs at h1 h2 <;> omega


/-- Class `0` is `2·T(m)` when `n = 4m`. -/
theorem F_zero_four_mul (m : ℤ) : F (4 * m) (0, 0) (0, 0) = (Tf m).card := by
  unfold F
  symm
  refine Finset.card_nbij' (fun p => ((2 * p.1.1, 2 * p.1.2), (2 * p.2.1, 2 * p.2.2)))
    (fun p => ((p.1.1 / 2, p.1.2 / 2), (p.2.1 / 2, p.2.2 / 2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_coe, mem_Tf, Finset.coe_filter, Set.mem_ofPred_eq, cl, Prod.mk.injEq] at hp ⊢
    refine ⟨?_, ⟨by omega, by omega⟩, by omega, by omega⟩
    simp only [Nm] at hp ⊢
    linear_combination 4 * hp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_coe, mem_Tf, Finset.coe_filter, Set.mem_ofPred_eq, cl, Prod.mk.injEq] at hp ⊢
    obtain ⟨h, ⟨h1, h2⟩, h3, h4⟩ := hp
    obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    simp only [Int.mul_ediv_cancel_left _ (two_ne_zero : (2 : ℤ) ≠ 0)]
    simp only [Nm] at h ⊢
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination h)
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ -
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, cl, Prod.mk.injEq] at hp
    simp only [Prod.mk.injEq]
    omega

theorem F_zero_of_not_dvd {n : ℤ} (hn : ¬ 4 ∣ n) : F n (0, 0) (0, 0) = 0 := by
  unfold F
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp ⟨h1, h2⟩
  simp only [mem_Tf, cl, Prod.mk.injEq] at hp h1 h2
  apply hn
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
  exact ⟨Nm (a', b') + Nm (c', d'), by rw [← hp]; simp only [Nm]; ring⟩

/-- `x² + y² + 3z² + 3w² = n`, as `((x, z), (y, w))`. -/
def Q (n : ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {v | v.1.1 ^ 2 + 3 * v.1.2 ^ 2 + (v.2.1 ^ 2 + 3 * v.2.2 ^ 2) = n}

/-- `ℤ[√−3]² ⊂ ℤ[ρ]²`: `(p, k) ↦ p + k + 2kρ = p + k√−3`. -/
theorem ncard_Q (n : ℤ) :
    (Q n).ncard = ((Tf n).filter fun p => p.1.2 % 2 = 0 ∧ p.2.2 % 2 = 0).card := by
  rw [← Set.ncard_coe_finset]
  have hb : Set.BijOn (fun v : (ℤ × ℤ) × (ℤ × ℤ) =>
      ((v.1.1 + v.1.2, 2 * v.1.2), (v.2.1 + v.2.2, 2 * v.2.2))) (Q n)
      ↑((Tf n).filter fun p => p.1.2 % 2 = 0 ∧ p.2.2 % 2 = 0) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨p, k⟩, ⟨q, l⟩⟩ h
      simp only [Q, Set.mem_ofPred_eq] at h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Tf]
      refine ⟨?_, by omega, by omega⟩
      simp only [Nm]; rw [← h]; ring
    · rintro ⟨⟨p, k⟩, ⟨q, l⟩⟩ - ⟨⟨p', k'⟩, ⟨q', l'⟩⟩ - e
      simp only [Prod.mk.injEq] at e ⊢
      omega
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Tf] at hp
      obtain ⟨h, h1, h2⟩ := hp
      obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l, d = 2 * l := ⟨d / 2, by omega⟩
      refine ⟨((a - k, k), (c - l, l)), ?_, by simp⟩
      simp only [Q, Set.mem_ofPred_eq]
      rw [← h]; simp only [Nm]; ring
  rw [← hb.image_eq, hb.injOn.ncard_image]

/-- **Liouville's formula, lattice form.**
`3·#{x² + y² + 3z² + 3w² = n} + 2·#T(n/2) = #T(n) + 4·#T(n/4)`, the terms `T(n/2)`, `T(n/4)` present
only when `2 ∣ n`, `4 ∣ n`; `T(m)` counts `ℤ[ρ]²` (`A₂ ⊕ A₂`) by norm. -/
theorem three_mul_ncard_Q (n : ℤ) :
    3 * (Q n).ncard + 2 * (if 2 ∣ n then (Tf (n / 2)).card else 0) =
      (Tf n).card + 4 * (if 4 ∣ n then (Tf (n / 4)).card else 0) := by
  have hT := card_Tf n
  have hE := card_even n
  have hD := card_diag n
  rw [ncard_Q, hE, hT]
  have h2 : (if 2 ∣ n then (Tf (n / 2)).card else 0) = F n (0, 0) (0, 0) + 3 * F n (1, 0) (1, 0) := by
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [← hD, card_diag_two_mul, Int.mul_ediv_cancel_left _ (by norm_num)]
    · rw [← hD, card_diag_odd (by omega)]
  have h4 : (if 4 ∣ n then (Tf (n / 4)).card else 0) = F n (0, 0) (0, 0) := by
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [F_zero_four_mul, Int.mul_ediv_cancel_left _ (by norm_num)]
    · rw [F_zero_of_not_dvd h]
  rw [h2, h4]
  ring

end TauTrack.Hub.LiouvilleTwelve
