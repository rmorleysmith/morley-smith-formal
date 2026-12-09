module

public import TauTrack.Hub.RootConfig
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.D8Plus.Isometry

/-!
# The roots of `D₁₆⁺` and `D₈⁺ = E₈`

TauCeti's `checkerboardPlusLattice m` is `D_m⁺`: the checkerboard lattice `D_m` with the spinor
coset `(½)^m + D_m` adjoined. For `m = 8` it is isometric to `E₈` (TauCeti's
`typeE₈IsometryD8Plus`); for `m = 16` it is `D₁₆⁺`. This file codes their roots by finite types,
in doubled coordinates `ρ₂ = 2x`, so that inner products become integer sums:

* `IntCode m`: the `2m(m − 1)` roots `±eᵢ ± eⱼ` of `D_m`;
* `HalfCode`: the 128 roots `(±½)⁸` with an even number of minus signs;
* `codingD16`: the 480 roots of `D₁₆⁺` are the integral ones (a spinor vector has norm
  `m/4 = 4` there);
* `codingE8`: the 240 roots of `E₈ = D₈⁺`, 112 integral and 128 half.

`form_half` computes the form: `⟨u/2, v/2⟩ = (Σ uᵢ vᵢ)/4`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.CheckerboardRoots

open TauCeti TauCeti.IntegralLattice TauTrack.Hub.RootConfig

/-! ## Codes and doubled coordinates -/

/-- `true ↦ 1`, `false ↦ −1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

theorem sgn_eq_one_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

theorem sgn_injective : Function.Injective sgn := by
  intro a b h; cases a <;> cases b <;> simp_all [sgn]

/-- Codes `(i, j, s, t)`, `i < j`, of the roots `±eᵢ ± eⱼ` of `D_m`. -/
abbrev IntCode (m : ℕ) := {q : Fin m × Fin m × Bool × Bool // q.1 < q.2.1}

/-- Doubled coordinates of the root with code `q`. -/
def ρ₂I {m : ℕ} (q : IntCode m) (l : Fin m) : ℤ :=
  (if l = q.1.1 then 2 * sgn q.1.2.2.1 else 0) + (if l = q.1.2.1 then 2 * sgn q.1.2.2.2 else 0)

/-- `4⟨ρ a, v/2⟩` for an integral code `a`: two terms. -/
def ip4I {m : ℕ} (a : IntCode m) (v : Fin m → ℤ) : ℤ :=
  2 * sgn a.1.2.2.1 * v a.1.1 + 2 * sgn a.1.2.2.2 * v a.1.2.1

theorem sum_ρ₂I_mul {m : ℕ} (a : IntCode m) (v : Fin m → ℤ) :
    ∑ l, ρ₂I a l * v l = ip4I a v := by
  simp only [ρ₂I, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ip4I]

theorem ρ₂I_fst {m : ℕ} (q : IntCode m) : ρ₂I q q.1.1 = 2 * sgn q.1.2.2.1 := by
  simp [ρ₂I, (ne_of_lt q.2)]

theorem ρ₂I_snd {m : ℕ} (q : IntCode m) : ρ₂I q q.1.2.1 = 2 * sgn q.1.2.2.2 := by
  simp [ρ₂I, (ne_of_lt q.2).symm]

theorem ρ₂I_other {m : ℕ} (q : IntCode m) {l : Fin m} (h1 : l ≠ q.1.1) (h2 : l ≠ q.1.2.1) :
    ρ₂I q l = 0 := by
  simp [ρ₂I, h1, h2]

theorem ip4I_self {m : ℕ} (q : IntCode m) : ip4I q (ρ₂I q) = 8 := by
  rw [ip4I, ρ₂I_fst, ρ₂I_snd]
  have h1 := sgn_mul_self q.1.2.2.1
  have h2 := sgn_mul_self q.1.2.2.2
  linear_combination 4 * h1 + 4 * h2

theorem ρ₂I_ne_zero_iff {m : ℕ} (q : IntCode m) (l : Fin m) :
    ρ₂I q l ≠ 0 ↔ l = q.1.1 ∨ l = q.1.2.1 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (ρ₂I_other q h'.1 h'.2)
  · rintro (rfl | rfl)
    · rw [ρ₂I_fst]; rcases sgn_eq_one_or q.1.2.2.1 with h | h <;> rw [h] <;> norm_num
    · rw [ρ₂I_snd]; rcases sgn_eq_one_or q.1.2.2.2 with h | h <;> rw [h] <;> norm_num

theorem ρ₂I_injective {m : ℕ} : Function.Injective (ρ₂I (m := m)) := by
  intro q q' h
  have hs : ∀ l, (l = q.1.1 ∨ l = q.1.2.1) ↔ (l = q'.1.1 ∨ l = q'.1.2.1) := fun l => by
    rw [← ρ₂I_ne_zero_iff, ← ρ₂I_ne_zero_iff, h]
  have h1 := (hs q.1.1).1 (Or.inl rfl)
  have h2 := (hs q.1.2.1).1 (Or.inr rfl)
  have h3 := (hs q'.1.1).2 (Or.inl rfl)
  have h4 := (hs q'.1.2.1).2 (Or.inr rfl)
  have hq := q.2
  have hq' := q'.2
  have hi : q.1.1 = q'.1.1 := by
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> first | exact h1 | exact h3.symm |
      (rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;>
        simp only [Fin.lt_def] at hq hq' <;> simp only [Fin.ext_iff] at * <;> omega)
  have hj : q.1.2.1 = q'.1.2.1 := by
    rcases h2 with h2 | h2
    · exfalso; rw [← hi] at h2; exact absurd h2 (ne_of_lt hq).symm
    · exact h2
  have hs1 : q.1.2.2.1 = q'.1.2.2.1 := by
    have := congrFun h q.1.1
    rw [ρ₂I_fst, hi, ρ₂I_fst] at this
    exact sgn_injective (by linarith)
  have hs2 : q.1.2.2.2 = q'.1.2.2.2 := by
    have := congrFun h q.1.2.1
    rw [ρ₂I_snd, hj, ρ₂I_snd] at this
    exact sgn_injective (by linarith)
  obtain ⟨⟨a, b, c, d⟩, _⟩ := q
  obtain ⟨⟨a', b', c', d'⟩, _⟩ := q'
  simp only at hi hj hs1 hs2
  subst hi hj hs1 hs2
  rfl

/-- **An integer vector of norm 2 is `±eᵢ ± eⱼ`.** -/
theorem exists_intCode {m : ℕ} (v : Fin m → ℤ) (h : ∑ l, v l * v l = 2) :
    ∃ q : IntCode m, ∀ l, ρ₂I q l = 2 * v l := by
  have hle : ∀ l, v l * v l ≤ 2 := fun l =>
    h ▸ Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ l)
  have hv : ∀ l, v l = 0 ∨ v l = 1 ∨ v l = -1 := fun l => by
    have := hle l
    have h1 : -1 ≤ v l := by nlinarith
    have h2 : v l ≤ 1 := by nlinarith
    omega
  set S := Finset.univ.filter (fun l => v l ≠ 0) with hSdef
  have hS : S.card = 2 := by
    have : ∑ l, v l * v l = ∑ l, if v l ≠ 0 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun l _ => by rcases hv l with h | h | h <;> simp [h]
    rw [Finset.sum_boole, h] at this
    exact_mod_cast this.symm
  obtain ⟨a, b, hab, hSab⟩ : ∃ a b : Fin m, a < b ∧ S = {a, b} := by
    obtain ⟨a, b, hne, hS2⟩ := Finset.card_eq_two.1 hS
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, b, hlt, hS2⟩
    · exact ⟨b, a, hlt, by rw [hS2, Finset.pair_comm]⟩
  have hmem : ∀ l, v l ≠ 0 ↔ l = a ∨ l = b := fun l => by
    have := congrArg (l ∈ ·) hSab
    simpa [hSdef] using this
  have hsg : ∀ l, v l ≠ 0 → sgn (decide (v l = 1)) = v l := fun l hl => by
    rcases hv l with h | h | h
    · exact absurd h hl
    · simp [h, sgn]
    · simp [h, sgn]
  refine ⟨⟨(a, b, decide (v a = 1), decide (v b = 1)), hab⟩, fun l => ?_⟩
  by_cases hla : l = a
  · subst hla
    have := ρ₂I_fst (⟨(l, b, decide (v l = 1), decide (v b = 1)), hab⟩ : IntCode m)
    simp only at this
    rw [this, hsg l ((hmem l).2 (Or.inl rfl))]
  by_cases hlb : l = b
  · subst hlb
    have := ρ₂I_snd (⟨(a, l, decide (v a = 1), decide (v l = 1)), hab⟩ : IntCode m)
    simp only at this
    rw [this, hsg l ((hmem l).2 (Or.inr rfl))]
  · rw [ρ₂I_other _ hla hlb]
    have : ¬ v l ≠ 0 := fun h => by rcases (hmem l).1 h with h | h <;> contradiction
    push Not at this
    rw [this]; ring

/-! ## Half codes: the spinor coset of `D₈⁺` -/

/-- Sign vectors with an even number of `false` (minus) signs: the roots `(±½)⁸` of `D₈⁺`. -/
abbrev HalfCode := {s : Fin 8 → Bool // Even (Finset.univ.filter fun l => s l = false).card}

/-- Doubled coordinates of a half root. -/
def ρ₂H (s : HalfCode) (l : Fin 8) : ℤ := sgn (s.1 l)

theorem ρ₂H_injective : Function.Injective ρ₂H := fun _ _ h =>
  Subtype.ext (funext fun l => sgn_injective (congrFun h l))

/-- **A norm-2 vector of the spinor coset is `(±½)⁸` with an even number of minus signs.** In
doubled coordinates `2w + 1`, `w` integral with even sum. -/
theorem exists_halfCode (w : Fin 8 → ℤ) (hw : Even (∑ l, w l))
    (h : ∑ l, (2 * w l + 1) * (2 * w l + 1) = 8) :
    ∃ s : HalfCode, ∀ l, ρ₂H s l = 2 * w l + 1 := by
  have hnn : ∀ l ∈ Finset.univ, 0 ≤ (2 * w l + 1) * (2 * w l + 1) - 1 := fun l _ => by
    have : 0 ≤ w l * (w l + 1) := by
      rcases le_or_gt 0 (w l) with h0 | h0
      · positivity
      · have : w l + 1 ≤ 0 := by omega
        nlinarith
    nlinarith
  have hsum : ∑ l, ((2 * w l + 1) * (2 * w l + 1) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, h]; simp
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
  have hw01 : ∀ l, w l = 0 ∨ w l = -1 := fun l => by
    have := h0 l (Finset.mem_univ l)
    have : w l * (w l + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hfilter : (Finset.univ.filter fun l => decide (w l = 0) = false) =
      Finset.univ.filter fun l => w l ≠ 0 := by
    ext l; simp
  have hsumw : ∑ l, w l = -((Finset.univ.filter fun l => w l ≠ 0).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hw01 l with h | h <;> simp [h]
  refine ⟨⟨fun l => decide (w l = 0), ?_⟩, fun l => ?_⟩
  · rw [hfilter]
    rw [hsumw, even_neg] at hw
    exact_mod_cast hw
  · rcases hw01 l with h | h <;> simp [ρ₂H, sgn, h]

/-! ## The codes of `E₈ = D₈⁺` -/

/-- Codes of the 240 roots of `D₈⁺`: 112 integral and 128 half. -/
abbrev E8Code := IntCode 8 ⊕ HalfCode

/-- Doubled coordinates of the root with an `E₈` code. -/
def ρ₂E : E8Code → Fin 8 → ℤ
  | .inl q => ρ₂I q
  | .inr s => ρ₂H s

theorem ρ₂E_injective : Function.Injective ρ₂E := by
  intro a b h
  rcases a with q | s <;> rcases b with q' | s'
  · exact congrArg Sum.inl (ρ₂I_injective h)
  · exfalso
    have h1 := congrFun h q.1.1
    simp only [ρ₂E, ρ₂I_fst, ρ₂H] at h1
    rcases sgn_eq_one_or q.1.2.2.1 with h2 | h2 <;> rcases sgn_eq_one_or (s'.1 q.1.1) with h3 | h3 <;>
      omega
  · exfalso
    have h1 := congrFun h q'.1.1
    simp only [ρ₂E, ρ₂I_fst, ρ₂H] at h1
    rcases sgn_eq_one_or q'.1.2.2.1 with h2 | h2 <;> rcases sgn_eq_one_or (s.1 q'.1.1) with h3 | h3 <;>
      omega
  · exact congrArg Sum.inr (ρ₂H_injective h)

/-! ## Rational vectors and the form -/

/-- The rational vector with doubled coordinates `v`. -/
def half {m : ℕ} (v : Fin m → ℤ) : Fin m → ℚ := fun l => (v l : ℚ) / 2

theorem half_injective {m : ℕ} : Function.Injective (half (m := m)) := fun u v h =>
  funext fun l => by have := congrFun h l; simp only [half] at this; exact_mod_cast (by linarith : (u l : ℚ) = v l)

theorem form_half {m : ℕ} (hm : 8 ∣ m) (u v : Fin m → ℤ) :
    (checkerboardPlusLattice m hm).form (half u) (half v) = ((∑ l, u l * v l : ℤ) : ℚ) / 4 := by
  rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [half]; push_cast; ring

theorem mem_carrier_iff {m : ℕ} (hm : 8 ∣ m) (x : Fin m → ℚ) :
    x ∈ (checkerboardPlusLattice m hm).carrier ↔
      x ∈ (checkerboardLattice m).carrier ∨ x - checkerboardSpinor m ∈ (checkerboardLattice m).carrier := by
  rw [checkerboardPlusLattice_carrier]
  exact mem_checkerboardPlusCarrier_iff m (even_iff_two_dvd.mpr (dvd_trans (by decide) hm)) x

/-- The integer vector `±eᵢ ± eⱼ`. -/
def vI {m : ℕ} (q : IntCode m) (l : Fin m) : ℤ :=
  (if l = q.1.1 then sgn q.1.2.2.1 else 0) + (if l = q.1.2.1 then sgn q.1.2.2.2 else 0)

theorem half_ρ₂I {m : ℕ} (q : IntCode m) : half (ρ₂I q) = fun l => (vI q l : ℚ) := by
  funext l; simp only [half, ρ₂I, vI]; split_ifs <;> push_cast <;> ring

theorem half_ρ₂I_mem {m : ℕ} (hm : 8 ∣ m) (q : IntCode m) :
    half (ρ₂I q) ∈ (checkerboardPlusLattice m hm).carrier := by
  rw [mem_carrier_iff, half_ρ₂I]
  left
  rw [mem_checkerboardLattice_carrier_iff]
  refine ⟨fun l => ⟨vI q l, rfl⟩, ?_⟩
  have hs : ∑ l, (vI q l : ℚ) = sgn q.1.2.2.1 + sgn q.1.2.2.2 := by
    simp only [vI]; push_cast
    rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
  rw [hs]
  rcases q with ⟨⟨i, j, s, t⟩, _⟩
  cases s <;> cases t
  · exact ⟨-1, by simp [sgn]; norm_num⟩
  · exact ⟨0, by simp [sgn]⟩
  · exact ⟨0, by simp [sgn]⟩
  · exact ⟨1, by simp [sgn]; norm_num⟩

theorem half_ρ₂H_mem (h8 : 8 ∣ 8) (s : HalfCode) :
    half (ρ₂H s) ∈ (checkerboardPlusLattice 8 h8).carrier := by
  rw [mem_carrier_iff]
  right
  rw [mem_checkerboardLattice_carrier_iff]
  have hz : ∀ l, half (ρ₂H s) l - checkerboardSpinor 8 l = ((if s.1 l then 0 else -1 : ℤ) : ℚ) := by
    intro l; simp only [half, ρ₂H, sgn, checkerboardSpinor_apply]; split_ifs <;> norm_num
  refine ⟨fun l => ⟨_, by rw [Pi.sub_apply, hz l]⟩, ?_⟩
  obtain ⟨k, hk⟩ := s.2
  refine ⟨-(k : ℤ), ?_⟩
  simp only [Pi.sub_apply, hz]
  have : ∑ l, ((if s.1 l then 0 else -1 : ℤ) : ℚ) =
      -((Finset.univ.filter fun l => s.1 l = false).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases s.1 l <;> simp
  rw [this, hk]; push_cast; ring

/-! ## The root codings -/

/-- **The roots of `D₁₆⁺` are coded by `IntCode 16`** (beyond rank 8 there are no half roots). -/
def codingD16 : RootCoding (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (IntCode (8 * 2)) where
  ρ q := half (ρ₂I q)
  mem q := half_ρ₂I_mem _ q
  norm q := by rw [form_half, sum_ρ₂I_mul, ip4I_self]; norm_num
  inj := half_injective.comp ρ₂I_injective
  surj x hx h2 := by
    have hD := mem_checkerboardLattice_carrier_of_mem_vectorsOfNorm_two (8 * 2) (dvd_mul_right 8 2)
      (by norm_num) (x := ⟨x, hx⟩) (by rw [mem_vectorsOfNorm, norm_apply]; exact h2)
    rw [mem_checkerboardLattice_carrier_iff] at hD
    choose v hv using hD.1
    have hx' : x = fun l => (v l : ℚ) := funext hv
    have hn : ∑ l, v l * v l = 2 := by
      rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply] at h2
      simp only [hx'] at h2
      exact_mod_cast h2
    obtain ⟨q, hq⟩ := exists_intCode v hn
    refine ⟨q, funext fun l => ?_⟩
    simp only [half, hq, hx']; push_cast; ring

/-- **The roots of `D₈⁺ = E₈` are coded by `E8Code`.** -/
def codingE8 (h8 : 8 ∣ 8) : RootCoding (checkerboardPlusLattice 8 h8) E8Code where
  ρ c := half (ρ₂E c)
  mem c := by
    rcases c with q | s
    · exact half_ρ₂I_mem h8 q
    · exact half_ρ₂H_mem h8 s
  norm c := by
    rw [form_half]
    rcases c with q | s
    · simp only [ρ₂E]; rw [sum_ρ₂I_mul, ip4I_self]; norm_num
    · simp only [ρ₂E, ρ₂H, sgn_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
  inj := half_injective.comp ρ₂E_injective
  surj x hx h2 := by
    have hform : ∀ y : Fin 8 → ℚ, (checkerboardPlusLattice 8 h8).form y y = ∑ l, y l * y l := fun y => by
      rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply]
    rw [hform] at h2
    rcases (mem_carrier_iff h8 x).1 hx with hD | hS
    · rw [mem_checkerboardLattice_carrier_iff] at hD
      choose v hv using hD.1
      have hx' : x = fun l => (v l : ℚ) := funext hv
      have hn : ∑ l, v l * v l = 2 := by simp only [hx'] at h2; exact_mod_cast h2
      obtain ⟨q, hq⟩ := exists_intCode v hn
      refine ⟨.inl q, funext fun l => ?_⟩
      simp only [half, ρ₂E, hq, hx']; push_cast; ring
    · rw [mem_checkerboardLattice_carrier_iff] at hS
      choose w hw using hS.1
      obtain ⟨k, hk⟩ := hS.2
      have hx' : x = fun l => (w l : ℚ) + 1 / 2 := funext fun l => by
        have := hw l; simp only [Pi.sub_apply, checkerboardSpinor_apply] at this; linarith
      have hev : Even (∑ l, w l) := ⟨k, by
        have h4 : ∑ l, (w l : ℚ) = 2 * k := by
          rw [← hk]; refine Finset.sum_congr rfl fun l _ => ?_; rw [hw l]
        have h3 : ((∑ l, w l : ℤ) : ℚ) = ((k + k : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast h3⟩
      have hn : ∑ l, (2 * w l + 1) * (2 * w l + 1) = 8 := by
        simp only [hx'] at h2
        have h3 : ((∑ l, (2 * w l + 1) * (2 * w l + 1) : ℤ) : ℚ) =
            4 * ∑ l, ((w l : ℚ) + 1 / 2) * ((w l : ℚ) + 1 / 2) := by
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h2] at h3
        have h4 : ((∑ l, (2 * w l + 1) * (2 * w l + 1) : ℤ) : ℚ) = ((8 : ℤ) : ℚ) := by
          rw [h3]; norm_num
        exact_mod_cast h4
      obtain ⟨s, hs⟩ := exists_halfCode w hev hn
      refine ⟨.inr s, funext fun l => ?_⟩
      simp only [half, ρ₂E, hs, hx']; push_cast; ring

end TauTrack.Hub.CheckerboardRoots
