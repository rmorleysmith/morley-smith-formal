module

public import TauTrack.CMCurves.LatticeSeries

/-!
# Three theta identities behind `η(3z)²η(9z)²`

With `P = Σ_c (−1)^c x^{c(3c−1)/2}` (Euler), `φ = Σ_{t ∈ ℤ} x^{t²}`, `ψ = Σ_{u ∈ ℤ} x^{u(u+1)}` and

`A₁ = Σ_{m ∈ ℤ} (3m + 1) x^{3m² + 2m}`, `A₂ = Σ_{m ∈ ℤ} (6m + 1) x^{3m² + m}`,

* `pent_sq_mul_phi`: **`P²·φ = A₂`**;
* `pent_sq_mul_psi`: **`P²·ψ = 2A₁`**;
* `two_mul_pent_three_sq`: **`2·P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)`**.

The first two come from Jacobi's identity `P³ = −Σ (−1)^a a x^{a(a−1)/2}`
(`pentagonalSeries_pow_three`): multiplied by `φ` (resp. `ψ`), the theta series of `ℤ²` with the
weight `(−1)^a a` collapses onto the product of `P` with `A₂` (resp. `A₁`). On the fibre of each
exponent the weight `a` is split as `(a + b) − b`; the part `(−1)^a b` cancels under `a ↦ 1 − a`,
and the points of `ℤ²` are sorted by `a + b (mod 3)`: two classes are images of `ℤ²` under linear
maps that carry the exponent of `P·A` to that of `J·φ` (resp. `J·ψ`), and on the third an
involution of `ℤ²` reverses the sign. The third identity sorts the points of three theta series of
`ℤ²` by parity and by residues mod `3` and matches the classes by linear bijections.

Together (`pent_sq_mul_pent_three_sq`):

**`2·P²·P(x³)² = 2·A₁·φ(x⁹) − x²·A₂·ψ(x⁹)`**,

which with `x = q³` is the `q`-expansion of `η(3z)²η(9z)²` as a difference of two theta series
with linear weights: those of the lattices with norm forms `(3n + 1)² + 27t²` and
`(6n + 1)² + 27(2w + 1)²`, both of discriminant `−27` (`CMCurves/Modularity27.lean`).

S54 strand C, stage 4 at level 27 (CS-C4-27 in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves.Lattice

variable {ι κ : Type*}

/-! ### Fibre sums: bijections, involutions, splitting by a residue -/

theorem finsum_mem_bij {s : Set ι} {t : Set κ} {f : ι → ℤ} {g : κ → ℤ} (e : ι → κ) (e' : κ → ι)
    (h1 : ∀ x ∈ s, e x ∈ t) (h2 : ∀ y ∈ t, e' y ∈ s) (h3 : ∀ x ∈ s, e' (e x) = x)
    (h4 : ∀ y ∈ t, e (e' y) = y) (hw : ∀ x ∈ s, f x = g (e x)) :
    ∑ᶠ x ∈ s, f x = ∑ᶠ y ∈ t, g y :=
  finsum_mem_eq_of_bijOn e (Set.InvOn.bijOn ⟨h3, h4⟩ h1 h2) hw

/-- A sign-reversing involution of a finite set kills the sum. -/
theorem finsum_mem_involution {s : Set ι} (hs : s.Finite) {w : ι → ℤ} (σ : ι → ι)
    (hmem : ∀ v ∈ s, σ v ∈ s) (hinv : ∀ v ∈ s, σ (σ v) = v) (hw : ∀ v ∈ s, w (σ v) = -w v) :
    ∑ᶠ v ∈ s, w v = 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  refine Finset.sum_involution (fun v _ ↦ σ v) (fun v hv ↦ ?_) (fun v hv hne ↦ ?_)
    (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [hw v (hs.mem_toFinset.mp hv)]; ring
  · intro h
    have := hw v (hs.mem_toFinset.mp hv)
    rw [h] at this
    exact hne (by omega)
  · exact hs.mem_toFinset.mpr (hmem v (hs.mem_toFinset.mp hv))
  · exact hinv v (hs.mem_toFinset.mp hv)

theorem finsum_mem_split2 {s : Set ι} (hs : s.Finite) (k : ι → ℤ) (w : ι → ℤ) :
    ∑ᶠ v ∈ s, w v =
      ∑ᶠ v ∈ s ∩ {v | k v % 2 = 0}, w v + ∑ᶠ v ∈ s ∩ {v | k v % 2 = 1}, w v := by
  have h : s = s ∩ {v | k v % 2 = 0} ∪ s ∩ {v | k v % 2 = 1} := by
    ext v
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases Int.emod_two_eq_zero_or_one (k v) with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (⟨hv, -⟩ | ⟨hv, -⟩) <;> exact hv
  conv_lhs => rw [h]
  refine finsum_mem_union ?_ (hs.subset Set.inter_subset_left) (hs.subset Set.inter_subset_left)
  refine Set.disjoint_left.mpr fun v h1 h2 ↦ ?_
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  simp only [Set.mem_ofPred_eq] at h1 h2
  omega

theorem finsum_mem_split3 {s : Set ι} (hs : s.Finite) (k : ι → ℤ) (w : ι → ℤ) :
    ∑ᶠ v ∈ s, w v =
      ∑ᶠ v ∈ s ∩ {v | k v % 3 = 0}, w v + ∑ᶠ v ∈ s ∩ {v | k v % 3 = 1}, w v +
        ∑ᶠ v ∈ s ∩ {v | k v % 3 = 2}, w v := by
  have h : s = (s ∩ {v | k v % 3 = 0} ∪ s ∩ {v | k v % 3 = 1}) ∪ s ∩ {v | k v % 3 = 2} := by
    ext v
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hv
      have : k v % 3 = 0 ∨ k v % 3 = 1 ∨ k v % 3 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
    · rintro ((⟨hv, -⟩ | ⟨hv, -⟩) | ⟨hv, -⟩) <;> exact hv
  have fin : ∀ j : ℤ, (s ∩ {v | k v % 3 = j}).Finite := fun j ↦ hs.subset Set.inter_subset_left
  conv_lhs => rw [h]
  rw [finsum_mem_union ?_ ((fin 0).union (fin 1)) (fin 2),
    finsum_mem_union ?_ (fin 0) (fin 1)]
  · refine Set.disjoint_left.mpr fun v h1 h2 ↦ ?_
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  · refine Set.disjoint_left.mpr fun v h1 h2 ↦ ?_
    obtain ⟨-, h2⟩ := h2
    simp only [Set.mem_ofPred_eq] at h2
    rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp only [Set.mem_ofPred_eq] at h1 <;> omega

/-! ### Signs by parity -/

theorem sg_eq_of_even {x y : ℤ} (h : (x - y) % 2 = 0) : sg x = sg y := by
  obtain ⟨k, hk⟩ : ∃ k, x = y + 2 * k := ⟨(x - y) / 2, by omega⟩
  rw [hk, sg_add, sg_two_mul, mul_one]

theorem sg_eq_neg_of_odd {x y : ℤ} (h : (x - y) % 2 = 1) : sg x = -sg y := by
  obtain ⟨k, hk⟩ : ∃ k, x = y + 2 * k + 1 := ⟨(x - y) / 2, by omega⟩
  rw [hk, sg_add_one, sg_add, sg_two_mul, mul_one]

/-! ### The one-dimensional exponents -/

/-- `t²`. -/
def sq (t : ℤ) : ℤ := t ^ 2

/-- `u(u + 1)`. -/
def ob (u : ℤ) : ℤ := u * (u + 1)

/-- `3m² + 2m`. -/
def a1e (m : ℤ) : ℤ := 3 * m ^ 2 + 2 * m

/-- `3m² + m`. -/
def a2e (m : ℤ) : ℤ := 3 * m ^ 2 + m

theorem sq_nonneg' (t : ℤ) : 0 ≤ sq t := sq_nonneg t

theorem ob_nonneg (u : ℤ) : 0 ≤ ob u := by
  unfold ob; rcases le_or_gt 0 u with h | h <;> nlinarith

theorem a1e_nonneg (m : ℤ) : 0 ≤ a1e m := by
  unfold a1e; rcases le_or_gt 0 m with h | h <;> nlinarith

theorem a2e_nonneg (m : ℤ) : 0 ≤ a2e m := by
  unfold a2e; rcases le_or_gt 0 m with h | h <;> nlinarith

theorem finFib_sq : FinFib sq := finFib_of_bound _ fun t ↦ by
  unfold sq
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (t - 1)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (t + 1)]

theorem finFib_ob : FinFib ob := finFib_of_bound _ fun u ↦ by
  unfold ob
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (u + 1)]

theorem finFib_a1e : FinFib a1e := finFib_of_bound _ fun m ↦ by
  unfold a1e
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

theorem finFib_a2e : FinFib a2e := finFib_of_bound _ fun m ↦ by
  unfold a2e
  rcases le_or_gt 0 m with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

theorem finFib_mul (d : ℕ) (hd : d ≠ 0) {e : ι → ℤ} (hf : FinFib e) :
    FinFib (fun v ↦ (d : ℤ) * e v) := by
  intro N
  refine (hf (N / d)).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [← hv, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd)]

theorem ser_const_mul (c : ℤ) (e : ι → ℤ) (w : ι → ℤ) (hf : FinFib e) :
    ser e (fun v ↦ c * w v) = C c * ser e w := by
  ext N
  rw [coeff_C_mul, coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf _), mul_sum]

theorem ser_congr_exp {e e' : ι → ℤ} (w : ι → ℤ) (h : ∀ v, e v = e' v) : ser e w = ser e' w := by
  rw [show e = e' from funext h]

theorem tri_one_sub (a : ℤ) : tri (1 - a) = tri a := by
  have h1 := two_mul_tri (1 - a)
  have h2 := two_mul_tri a
  linarith

/-! ### The series -/

/-- `φ = Σ_{t ∈ ℤ} X^{t²}`. -/
noncomputable def phi : ℤ⟦X⟧ := ser sq fun _ ↦ 1

/-- `ψ = Σ_{u ∈ ℤ} X^{u(u+1)}`. -/
noncomputable def psi : ℤ⟦X⟧ := ser ob fun _ ↦ 1

/-- `A₁ = Σ_{m ∈ ℤ} (3m + 1) X^{3m² + 2m}`. -/
noncomputable def A1 : ℤ⟦X⟧ := ser a1e fun m ↦ 3 * m + 1

/-- `A₂ = Σ_{m ∈ ℤ} (6m + 1) X^{3m² + m}`. -/
noncomputable def A2 : ℤ⟦X⟧ := ser a2e fun m ↦ 6 * m + 1

/-! ### `J·φ = −P·A₂` on each fibre -/

theorem fibre_phi (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | tri v.1 + sq v.2 = N}, sg v.1 * v.1 =
      ∑ᶠ v ∈ {v : ℤ × ℤ | pen v.1 + a2e v.2 = N}, -(sg v.1 * (6 * v.2 + 1)) := by
  set S := {v : ℤ × ℤ | tri v.1 + sq v.2 = N} with hS
  set T := {v : ℤ × ℤ | pen v.1 + a2e v.2 = N} with hT
  have hSf : S.Finite := finFib_prod tri sq tri_nonneg sq_nonneg' finFib_tri finFib_sq N
  have hTf : T.Finite := finFib_prod pen a2e pen_nonneg a2e_nonneg finFib_pen finFib_a2e N
  have e1 : ∑ᶠ v ∈ S, sg v.1 * v.1 =
      ∑ᶠ v ∈ S, sg v.1 * (v.1 + v.2) - ∑ᶠ v ∈ S, sg v.1 * v.2 := by
    rw [← finsum_mem_sub_distrib _ _ hSf]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  have e2 : ∑ᶠ v ∈ S, sg v.1 * v.2 = 0 := by
    refine finsum_mem_involution hSf (fun v ↦ (1 - v.1, v.2)) (fun v hv ↦ ?_) (fun v _ ↦ ?_)
      (fun v _ ↦ ?_)
    · simp only [hS, Set.mem_ofPred_eq] at hv ⊢
      rw [tri_one_sub]; exact hv
    · simp
    · simp only
      rw [sg_eq_neg_of_odd (by omega : ((1 - v.1) - v.1) % 2 = 1)]; ring
  have e3 := finsum_mem_split3 hSf (fun v ↦ v.1 + v.2) (fun v ↦ sg v.1 * (v.1 + v.2))
  beta_reduce at e3
  have c0 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 3 = 0}, sg v.1 * (v.1 + v.2) =
      ∑ᶠ v ∈ T, sg v.1 * (-3 * v.2) := by
    symm
    refine finsum_mem_bij (fun v ↦ (v.1 - 2 * v.2, -v.2 - v.1))
      (fun v ↦ (v.1 - 2 * ((v.1 + v.2) / 3), -((v.1 + v.2) / 3))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, m⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold sq a2e at *
      linarith [two_mul_tri (c - 2 * m), two_mul_pen c]
    · rintro ⟨a, b⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, a + b = 3 * q := ⟨(a + b) / 3, by omega⟩
      rw [show (a + b) / 3 = q by omega]
      obtain rfl : b = 3 * q - a := by omega
      unfold sq a2e at *
      linarith [two_mul_tri a, two_mul_pen (a - 2 * q)]
    · rintro ⟨c, m⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨c, m⟩ _
      simp only
      rw [sg_eq_of_even (by omega : ((c - 2 * m) - c) % 2 = 0)]; ring_nf
  have c1 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 3 = 1}, sg v.1 * (v.1 + v.2) =
      ∑ᶠ v ∈ T, -(sg v.1 * (3 * v.2 + 1)) := by
    symm
    refine finsum_mem_bij (fun v ↦ (2 * v.2 + 1 - v.1, v.2 + v.1))
      (fun v ↦ (v.2 - (v.1 + v.2 - 1) / 3, (v.1 + v.2 - 1) / 3)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, m⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold sq a2e at *
      linarith [two_mul_tri (2 * m + 1 - c), two_mul_pen c]
    · rintro ⟨a, b⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, a + b = 3 * q + 1 := ⟨(a + b) / 3, by omega⟩
      rw [show (a + b - 1) / 3 = q by omega]
      obtain rfl : a = 3 * q + 1 - b := by omega
      unfold sq a2e at *
      linarith [two_mul_tri (3 * q + 1 - b), two_mul_pen (b - q)]
    · rintro ⟨c, m⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨c, m⟩ _
      simp only
      rw [sg_eq_neg_of_odd (by omega : ((2 * m + 1 - c) - c) % 2 = 1)]; ring_nf
  have c2 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 3 = 2}, sg v.1 * (v.1 + v.2) = 0 := by
    refine finsum_mem_involution (hSf.subset Set.inter_subset_left)
      (fun v ↦ ((v.1 + 4 * v.2 + 1) / 3, (2 * v.1 - v.2 - 1) / 3)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      obtain ⟨a', ha'⟩ : ∃ a', a + 4 * b + 1 = 3 * a' := ⟨(a + 4 * b + 1) / 3, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', 2 * a - b - 1 = 3 * b' := ⟨(2 * a - b - 1) / 3, by omega⟩
      rw [show (a + 4 * b + 1) / 3 = a' by omega, show (2 * a - b - 1) / 3 = b' by omega]
      refine ⟨?_, by omega⟩
      obtain rfl : a = 3 * a' - 4 * b - 1 := by omega
      obtain rfl : b' = 2 * a' - 3 * b - 1 := by omega
      unfold sq at *
      linarith [two_mul_tri a', two_mul_tri (3 * a' - 4 * b - 1)]
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨-, h3⟩ := hv
      simp only
      rw [sg_eq_neg_of_odd (by omega : ((a + 4 * b + 1) / 3 - a) % 2 = 1),
        show (a + 4 * b + 1) / 3 + (2 * a - b - 1) / 3 = a + b by omega]
      ring
  rw [e1, e2, sub_zero, e3, c0, c1, c2, add_zero, ← finsum_mem_add_distrib hTf]
  exact finsum_mem_congr rfl fun v _ ↦ by ring

/-! ### `J·ψ = −2P·A₁` on each fibre -/

theorem fibre_psi (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | tri v.1 + ob v.2 = N}, sg v.1 * v.1 =
      ∑ᶠ v ∈ {v : ℤ × ℤ | pen v.1 + a1e v.2 = N}, -2 * (sg v.1 * (3 * v.2 + 1)) := by
  set S := {v : ℤ × ℤ | tri v.1 + ob v.2 = N} with hS
  set T := {v : ℤ × ℤ | pen v.1 + a1e v.2 = N} with hT
  have hSf : S.Finite := finFib_prod tri ob tri_nonneg ob_nonneg finFib_tri finFib_ob N
  have hTf : T.Finite := finFib_prod pen a1e pen_nonneg a1e_nonneg finFib_pen finFib_a1e N
  have e1 : ∑ᶠ v ∈ S, sg v.1 * v.1 =
      ∑ᶠ v ∈ S, sg v.1 * (v.1 + v.2) - ∑ᶠ v ∈ S, sg v.1 * v.2 := by
    rw [← finsum_mem_sub_distrib _ _ hSf]
    exact finsum_mem_congr rfl fun v _ ↦ by ring
  have e2 : ∑ᶠ v ∈ S, sg v.1 * v.2 = 0 := by
    refine finsum_mem_involution hSf (fun v ↦ (1 - v.1, v.2)) (fun v hv ↦ ?_) (fun v _ ↦ ?_)
      (fun v _ ↦ ?_)
    · simp only [hS, Set.mem_ofPred_eq] at hv ⊢
      rw [tri_one_sub]; exact hv
    · simp
    · simp only
      rw [sg_eq_neg_of_odd (by omega : ((1 - v.1) - v.1) % 2 = 1)]; ring
  have e3 := finsum_mem_split3 hSf (fun v ↦ v.1 + v.2) (fun v ↦ sg v.1 * (v.1 + v.2))
  beta_reduce at e3
  have c0 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 3 = 0}, sg v.1 * (v.1 + v.2) = 0 := by
    refine finsum_mem_involution (hSf.subset Set.inter_subset_left)
      (fun v ↦ ((v.1 + 4 * v.2 + 3) / 3, (2 * v.1 - v.2 - 3) / 3)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      obtain ⟨a', ha'⟩ : ∃ a', a + 4 * b + 3 = 3 * a' := ⟨(a + 4 * b + 3) / 3, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', 2 * a - b - 3 = 3 * b' := ⟨(2 * a - b - 3) / 3, by omega⟩
      rw [show (a + 4 * b + 3) / 3 = a' by omega, show (2 * a - b - 3) / 3 = b' by omega]
      refine ⟨?_, by omega⟩
      obtain rfl : a = 3 * a' - 4 * b - 3 := by omega
      obtain rfl : b' = 2 * a' - 3 * b - 3 := by omega
      unfold ob at *
      linarith [two_mul_tri a', two_mul_tri (3 * a' - 4 * b - 3)]
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨-, h3⟩ := hv
      simp only
      rw [sg_eq_neg_of_odd (by omega : ((a + 4 * b + 3) / 3 - a) % 2 = 1),
        show (a + 4 * b + 3) / 3 + (2 * a - b - 3) / 3 = a + b by omega]
      ring
  have c1 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 3 = 1}, sg v.1 * (v.1 + v.2) =
      ∑ᶠ v ∈ T, -(sg v.1 * (3 * v.2 + 1)) := by
    symm
    refine finsum_mem_bij (fun v ↦ (v.1 + 2 * v.2 + 1, v.2 - v.1))
      (fun v ↦ ((v.1 + v.2 - 1) / 3 - v.2, (v.1 + v.2 - 1) / 3)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, m⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold ob a1e at *
      linarith [two_mul_tri (c + 2 * m + 1), two_mul_pen c]
    · rintro ⟨a, b⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, a + b = 3 * q + 1 := ⟨(a + b) / 3, by omega⟩
      rw [show (a + b - 1) / 3 = q by omega]
      obtain rfl : a = 3 * q + 1 - b := by omega
      unfold ob a1e at *
      linarith [two_mul_tri (3 * q + 1 - b), two_mul_pen (q - b)]
    · rintro ⟨c, m⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨c, m⟩ _
      simp only
      rw [sg_eq_neg_of_odd (by omega : ((c + 2 * m + 1) - c) % 2 = 1)]; ring_nf
  have c2 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 3 = 2}, sg v.1 * (v.1 + v.2) =
      ∑ᶠ v ∈ T, -(sg v.1 * (3 * v.2 + 1)) := by
    symm
    refine finsum_mem_bij (fun v ↦ (-v.1 - 2 * v.2, v.1 - v.2 - 1))
      (fun v ↦ (v.2 + 1 - (v.1 + v.2 + 1) / 3, -((v.1 + v.2 + 1) / 3))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, m⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold ob a1e at *
      linarith [two_mul_tri (-c - 2 * m), two_mul_pen c]
    · rintro ⟨a, b⟩ hv
      simp only [hT, hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h3⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, a + b + 1 = 3 * q := ⟨(a + b + 1) / 3, by omega⟩
      rw [show (a + b + 1) / 3 = q by omega]
      obtain rfl : a = 3 * q - 1 - b := by omega
      unfold ob a1e at *
      linarith [two_mul_tri (3 * q - 1 - b), two_mul_pen (b + 1 - q)]
    · rintro ⟨c, m⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨c, m⟩ _
      simp only
      rw [sg_eq_of_even (by omega : ((-c - 2 * m) - c) % 2 = 0)]; ring_nf
  rw [e1, e2, sub_zero, e3, c0, c1, c2, zero_add, ← finsum_mem_add_distrib hTf]
  exact finsum_mem_congr rfl fun v _ ↦ by ring

/-! ### `2·P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)` on each fibre -/

theorem fibre_three (N : ℤ) :
    2 * ∑ᶠ v ∈ {v : ℤ × ℤ | 3 * pen v.1 + 3 * pen v.2 = N}, sg v.1 * sg v.2 =
      ∑ᶠ v ∈ {v : ℤ × ℤ | ob v.1 + 9 * sq v.2 = N}, (1 : ℤ) -
        ∑ᶠ v ∈ {v : ℤ × ℤ | 2 + (sq v.1 + 9 * ob v.2) = N}, (1 : ℤ) := by
  set S := {v : ℤ × ℤ | 3 * pen v.1 + 3 * pen v.2 = N} with hS
  set R := {v : ℤ × ℤ | ob v.1 + 9 * sq v.2 = N} with hR
  set R' := {v : ℤ × ℤ | 2 + (sq v.1 + 9 * ob v.2) = N} with hR'
  have h3 : ∀ v, 0 ≤ 3 * pen v := fun v ↦ mul_nonneg (by norm_num) (pen_nonneg v)
  have h9s : ∀ v, 0 ≤ 9 * sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  have h9o : ∀ v, 0 ≤ 9 * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  have hSf : S.Finite := finFib_prod _ _ h3 h3 (finFib_mul 3 (by norm_num) finFib_pen)
    (finFib_mul 3 (by norm_num) finFib_pen) N
  have hRf : R.Finite :=
    finFib_prod _ _ ob_nonneg h9s finFib_ob (finFib_mul 9 (by norm_num) finFib_sq) N
  have hR'f : R'.Finite := by
    refine (finFib_prod _ _ sq_nonneg' h9o finFib_sq (finFib_mul 9 (by norm_num) finFib_ob)
      (N - 2)).subset fun v hv ↦ ?_
    simp only [hR', Set.mem_ofPred_eq] at hv ⊢
    omega
  set Ev := S ∩ {v | (v.1 + v.2) % 2 = 0}
  set Od := S ∩ {v | (v.1 + v.2) % 2 = 1}
  -- the left side: even points count `+1`, odd points `−1`
  have s1 : ∑ᶠ v ∈ S, sg v.1 * sg v.2 = ∑ᶠ v ∈ Ev, (1 : ℤ) - ∑ᶠ v ∈ Od, (1 : ℤ) := by
    rw [finsum_mem_split2 hSf (fun v ↦ v.1 + v.2), sub_eq_add_neg,
      ← finsum_mem_neg_distrib _ (hSf.subset Set.inter_subset_left)]
    congr 1
    · refine finsum_mem_congr rfl fun v hv ↦ ?_
      obtain ⟨-, hv⟩ := hv
      simp only [Set.mem_ofPred_eq] at hv
      rw [sg_eq_of_even (by omega : (v.1 - (-v.2)) % 2 = 0), sg_neg, sg_mul_self]
    · refine finsum_mem_congr rfl fun v hv ↦ ?_
      obtain ⟨-, hv⟩ := hv
      simp only [Set.mem_ofPred_eq] at hv
      rw [sg_eq_neg_of_odd (by omega : (v.1 - (-v.2)) % 2 = 1), sg_neg, neg_mul, sg_mul_self]
  -- `R`: residues of `u` mod 3
  have r := finsum_mem_split3 hRf (fun v ↦ v.1) (fun _ ↦ (1 : ℤ))
  have r' := finsum_mem_split3 hR'f (fun v ↦ v.1) (fun _ ↦ (1 : ℤ))
  beta_reduce at r r'
  have b1 : ∑ᶠ v ∈ Ev, (1 : ℤ) = ∑ᶠ v ∈ R ∩ {v | v.1 % 3 = 0}, (1 : ℤ) := by
    refine finsum_mem_bij (fun v ↦ (-3 * ((v.1 + v.2) / 2), (v.1 - v.2) / 2))
      (fun v ↦ (-(v.1 / 3) + v.2, -(v.1 / 3) - v.2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨n, m⟩ hv
      simp only [Ev, hS, hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨j, hj⟩ : ∃ j, n + m = 2 * j := ⟨(n + m) / 2, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, n - m = 2 * t := ⟨(n - m) / 2, by omega⟩
      rw [show (n + m) / 2 = j by omega, show (n - m) / 2 = t by omega]
      refine ⟨?_, by omega⟩
      obtain rfl : n = j + t := by omega
      obtain rfl : m = j - t := by omega
      unfold ob sq
      linarith [two_mul_pen (j + t), two_mul_pen (j - t)]
    · rintro ⟨u, t⟩ hv
      simp only [Ev, hS, hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, u = 3 * q := ⟨u / 3, by omega⟩
      rw [show u / 3 = q by omega]
      refine ⟨?_, by omega⟩
      subst hq
      unfold ob sq at hv
      linarith [two_mul_pen (-q + t), two_mul_pen (-q - t)]
    · rintro ⟨n, m⟩ hv
      simp only [Ev, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨u, t⟩ hv
      simp only [hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
  have b2 : ∑ᶠ v ∈ Ev, (1 : ℤ) = ∑ᶠ v ∈ R ∩ {v | v.1 % 3 = 2}, (1 : ℤ) := by
    refine finsum_mem_bij (fun v ↦ (3 * ((v.1 + v.2) / 2) - 1, (v.1 - v.2) / 2))
      (fun v ↦ ((v.1 + 1) / 3 + v.2, (v.1 + 1) / 3 - v.2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨n, m⟩ hv
      simp only [Ev, hS, hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨j, hj⟩ : ∃ j, n + m = 2 * j := ⟨(n + m) / 2, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, n - m = 2 * t := ⟨(n - m) / 2, by omega⟩
      rw [show (n + m) / 2 = j by omega, show (n - m) / 2 = t by omega]
      refine ⟨?_, by omega⟩
      obtain rfl : n = j + t := by omega
      obtain rfl : m = j - t := by omega
      unfold ob sq
      linarith [two_mul_pen (j + t), two_mul_pen (j - t)]
    · rintro ⟨u, t⟩ hv
      simp only [Ev, hS, hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, u = 3 * q - 1 := ⟨(u + 1) / 3, by omega⟩
      rw [show (u + 1) / 3 = q by omega]
      refine ⟨?_, by omega⟩
      subst hq
      unfold ob sq at hv
      linarith [two_mul_pen (q + t), two_mul_pen (q - t)]
    · rintro ⟨n, m⟩ hv
      simp only [Ev, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨u, t⟩ hv
      simp only [hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
  have b3 : ∑ᶠ v ∈ Od, (1 : ℤ) = ∑ᶠ v ∈ R' ∩ {v | v.1 % 3 = 1}, (1 : ℤ) := by
    refine finsum_mem_bij (fun v ↦ (3 * ((v.1 + v.2 - 1) / 2) + 1, (v.1 - v.2 - 1) / 2))
      (fun v ↦ ((v.1 - 1) / 3 + v.2 + 1, (v.1 - 1) / 3 - v.2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨n, m⟩ hv
      simp only [Od, hS, hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨i, hi⟩ : ∃ i, n + m = 2 * i + 1 := ⟨(n + m) / 2, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, n - m = 2 * w + 1 := ⟨(n - m) / 2, by omega⟩
      rw [show (n + m - 1) / 2 = i by omega, show (n - m - 1) / 2 = w by omega]
      refine ⟨?_, by omega⟩
      obtain rfl : n = i + w + 1 := by omega
      obtain rfl : m = i - w := by omega
      unfold ob sq
      linarith [two_mul_pen (i + w + 1), two_mul_pen (i - w)]
    · rintro ⟨s, w⟩ hv
      simp only [Od, hS, hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, s = 3 * q + 1 := ⟨s / 3, by omega⟩
      rw [show (s - 1) / 3 = q by omega]
      refine ⟨?_, by omega⟩
      subst hq
      unfold ob sq at hv
      linarith [two_mul_pen (q + w + 1), two_mul_pen (q - w)]
    · rintro ⟨n, m⟩ hv
      simp only [Od, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨s, w⟩ hv
      simp only [hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
  have b4 : ∑ᶠ v ∈ Od, (1 : ℤ) = ∑ᶠ v ∈ R' ∩ {v | v.1 % 3 = 2}, (1 : ℤ) := by
    refine finsum_mem_bij (fun v ↦ (-(3 * ((v.1 + v.2 - 1) / 2) + 1), (v.1 - v.2 - 1) / 2))
      (fun v ↦ ((-v.1 - 1) / 3 + v.2 + 1, (-v.1 - 1) / 3 - v.2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨n, m⟩ hv
      simp only [Od, hS, hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨i, hi⟩ : ∃ i, n + m = 2 * i + 1 := ⟨(n + m) / 2, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, n - m = 2 * w + 1 := ⟨(n - m) / 2, by omega⟩
      rw [show (n + m - 1) / 2 = i by omega, show (n - m - 1) / 2 = w by omega]
      refine ⟨?_, by omega⟩
      obtain rfl : n = i + w + 1 := by omega
      obtain rfl : m = i - w := by omega
      unfold ob sq
      linarith [two_mul_pen (i + w + 1), two_mul_pen (i - w)]
    · rintro ⟨s, w⟩ hv
      simp only [Od, hS, hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, s = -(3 * q + 1) := ⟨(-s - 1) / 3, by omega⟩
      rw [show (-s - 1) / 3 = q by omega]
      refine ⟨?_, by omega⟩
      subst hq
      unfold ob sq at hv
      linarith [two_mul_pen (q + w + 1), two_mul_pen (q - w)]
    · rintro ⟨n, m⟩ hv
      simp only [Od, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨s, w⟩ hv
      simp only [hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
  have b5 : ∑ᶠ v ∈ R' ∩ {v | v.1 % 3 = 0}, (1 : ℤ) = ∑ᶠ v ∈ R ∩ {v | v.1 % 3 = 1}, (1 : ℤ) := by
    refine finsum_mem_bij (fun v ↦ (3 * v.2 + 1, v.1 / 3)) (fun v ↦ (3 * v.2, (v.1 - 1) / 3))
      ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨s, w⟩ hv
      simp only [hR, hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, s = 3 * q := ⟨s / 3, by omega⟩
      rw [show s / 3 = q by omega]
      refine ⟨?_, by omega⟩
      subst hq
      unfold ob sq at *
      linarith
    · rintro ⟨u, t⟩ hv
      simp only [hR, hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨q, hq⟩ : ∃ q, u = 3 * q + 1 := ⟨u / 3, by omega⟩
      rw [show (u - 1) / 3 = q by omega]
      refine ⟨?_, by omega⟩
      subst hq
      unfold ob sq at *
      linarith
    · rintro ⟨s, w⟩ hv
      simp only [hR', Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨u, t⟩ hv
      simp only [hR, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
  rw [s1, r, r', ← b1, ← b2, ← b3, ← b4, b5]
  ring

/-! ### The identities of power series -/

theorem pentagonalSeries_ne_zero : pentagonalSeries ℤ ≠ 0 := by
  intro h
  have := congrArg (coeff (pentagonal 0)) h
  rw [coeff_pentagonalSeries_pentagonal, map_zero] at this
  simp at this

/-- `J·φ = −P·A₂`, with `J = Σ (−1)^a a X^{a(a−1)/2}`. -/
theorem jac_mul_phi : ser tri (fun a ↦ sg a * a) * phi = -(pentagonalSeries ℤ * A2) := by
  rw [pentagonalSeries_eq_ser, phi, A2, ser_mul _ _ _ _ tri_nonneg sq_nonneg' finFib_tri finFib_sq,
    ser_mul _ _ _ _ pen_nonneg a2e_nonneg finFib_pen finFib_a2e,
    ← ser_neg _ _ (finFib_prod _ _ pen_nonneg a2e_nonneg finFib_pen finFib_a2e)]
  ext N
  rw [coeff_ser, coeff_ser]
  simp only [mul_one]
  exact fibre_phi N

/-- `J·ψ = −2P·A₁`. -/
theorem jac_mul_psi : ser tri (fun a ↦ sg a * a) * psi = C (-2) * (pentagonalSeries ℤ * A1) := by
  rw [pentagonalSeries_eq_ser, psi, A1, ser_mul _ _ _ _ tri_nonneg ob_nonneg finFib_tri finFib_ob,
    ser_mul _ _ _ _ pen_nonneg a1e_nonneg finFib_pen finFib_a1e,
    ← ser_const_mul _ _ _ (finFib_prod _ _ pen_nonneg a1e_nonneg finFib_pen finFib_a1e)]
  ext N
  rw [coeff_ser, coeff_ser]
  simp only [mul_one]
  exact fibre_psi N

theorem jac_eq : ser tri (fun a ↦ sg a * a) = -(pentagonalSeries ℤ ^ 3) := by
  rw [pentagonalSeries_pow_three, neg_neg]

/-- **`P²·φ = A₂`**: `∏(1 − xⁿ)²·Σ_t x^{t²} = Σ_m (6m + 1) x^{3m² + m}`. -/
theorem pent_sq_mul_phi : pentagonalSeries ℤ ^ 2 * phi = A2 := by
  have h := jac_mul_phi
  rw [jac_eq] at h
  have h2 : pentagonalSeries ℤ * (pentagonalSeries ℤ ^ 2 * phi - A2) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 pentagonalSeries_ne_zero
  · exact sub_eq_zero.mp h3

/-- **`P²·ψ = 2A₁`**: `∏(1 − xⁿ)²·Σ_u x^{u(u+1)} = 2Σ_m (3m + 1) x^{3m² + 2m}`. -/
theorem pent_sq_mul_psi : pentagonalSeries ℤ ^ 2 * psi = C 2 * A1 := by
  have h := jac_mul_psi
  rw [jac_eq, map_neg] at h
  have h2 : pentagonalSeries ℤ * (pentagonalSeries ℤ ^ 2 * psi - C 2 * A1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 pentagonalSeries_ne_zero
  · exact sub_eq_zero.mp h3

/-- **`2·P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)`**. -/
theorem two_mul_pent_three_sq :
    C 2 * (expand 3 (by norm_num) (pentagonalSeries ℤ)) ^ 2 =
      psi * expand 9 (by norm_num) phi - X ^ 2 * (phi * expand 9 (by norm_num) psi) := by
  have h3 : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * pen v := fun v ↦ mul_nonneg (by norm_num) (pen_nonneg v)
  have h9s : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  have h9o : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  have f3 := finFib_mul 3 (by norm_num) finFib_pen
  have f9s := finFib_mul 9 (by norm_num) finFib_sq
  have f9o := finFib_mul 9 (by norm_num) finFib_ob
  rw [pentagonalSeries_eq_ser, phi, psi, expand_ser 3 (by norm_num) _ _ pen_nonneg,
    expand_ser 9 (by norm_num) _ _ sq_nonneg', expand_ser 9 (by norm_num) _ _ ob_nonneg,
    pow_two (ser (fun v : ℤ ↦ ((3 : ℕ) : ℤ) * pen v) sg),
    ser_mul _ _ _ _ h3 h3 f3 f3, ser_mul _ _ _ _ ob_nonneg h9s finFib_ob f9s,
    ser_mul _ _ _ _ sq_nonneg' h9o finFib_sq f9o,
    X_pow_mul_ser 2 _ _ (fun v ↦ add_nonneg (sq_nonneg' _) (h9o _)),
    ← ser_const_mul _ _ _ (finFib_prod _ _ h3 h3 f3 f3)]
  ext N
  rw [map_sub, coeff_ser, coeff_ser, coeff_ser]
  simp only [mul_one, Nat.cast_ofNat]
  rw [← mul_finsum_mem]
  exact fibre_three N

/-- **`2·P²·P(x³)² = 2·A₁·φ(x⁹) − x²·A₂·ψ(x⁹)`**. -/
theorem pent_sq_mul_pent_three_sq :
    C 2 * (pentagonalSeries ℤ ^ 2 * (expand 3 (by norm_num) (pentagonalSeries ℤ)) ^ 2) =
      C 2 * (A1 * expand 9 (by norm_num) phi) - X ^ 2 * (A2 * expand 9 (by norm_num) psi) := by
  calc C 2 * (pentagonalSeries ℤ ^ 2 * (expand 3 (by norm_num) (pentagonalSeries ℤ)) ^ 2)
      = pentagonalSeries ℤ ^ 2 * (C 2 * (expand 3 (by norm_num) (pentagonalSeries ℤ)) ^ 2) := by
        ring
    _ = pentagonalSeries ℤ ^ 2 *
          (psi * expand 9 (by norm_num) phi - X ^ 2 * (phi * expand 9 (by norm_num) psi)) := by
        rw [two_mul_pent_three_sq]
    _ = (pentagonalSeries ℤ ^ 2 * psi) * expand 9 (by norm_num) phi -
          X ^ 2 * ((pentagonalSeries ℤ ^ 2 * phi) * expand 9 (by norm_num) psi) := by ring
    _ = _ := by rw [pent_sq_mul_psi, pent_sq_mul_phi, mul_assoc]

end TauTrack.CMCurves.Lattice
