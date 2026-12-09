module

public import TauTrack.PsiRankinSelberg.ThetaCoeffs
public import TauTrack.CMCurves.Level27Series

/-!
# `f₁` as four products of one-variable theta series

S69 stage 1(d) (`docs/S69-RANKIN-SELBERG-P.md`, script `scripts/numerics/zeta12_f1_eta.py`). The
theta series of the Gaussian weight `g₁(α) = ω₁(α)ᾱ` (`ThetaCoeffs.coeffA`) takes values in
`ℤ[ζ₈]`, `ζ₈ = w³`. Its four coordinates in the basis `1, ζ₈, ζ₈², ζ₈³` are lattice series
over `ℤ²` with exponent `a² + b²` (`cSer t`), and

  `C₀ = F₁ + 2F₂`,   `2C₁ = 2C₃ = F₃ − F₁ + 2F₄ − 2F₂`,   `C₂ = 0`,

where, with `E(z) = Σ_{m ∈ ℤ} (3m + 1) q^{(3m+1)²}` (`eSer`) and `θ(z) = Σ_{t ∈ ℤ} q^{t²}` (`phi`),

  `F₁ = E(z)θ(36z)`,  `F₂ = E(4z)θ(9z)`,  `F₃ = E(z)θ(4z)`,  `F₄ = E(4z)θ(z)`.

So `2aₙ = 2c_n(F₁ + 2F₂) + c_n(F₃ − F₁ + 2F₄ − 2F₂)(w³ + w⁹)` (`two_mul_coeffA`), with
`w³ + w⁹ = ζ₈ + ζ₈³ = √−2`: **`f₁ = g + √−2·h`** with `g`, `h` integer combinations of the `F_i`.

**The proof is by symmetry, with no bijection of lattice points.** Every term is a lattice series
over `ℤ²` with exponent `a² + b²`, and a weight of the form `A(a, b)·a + B(a, b)·b` with `A`, `B`
depending only on `a`, `b mod 12` (`tw`). The eight symmetries `(a, b) ↦ (±a, ±b), (±b, ±a)` of
`a² + b²` do not change a lattice series (`ser_comp_symm`), so `8·ser w = ser (Σ_σ w∘σ)`
(`eight_mul_ser`). The averaged weight is again of the same form, with tables `symA`, `symB`; and
the tables of the two sides agree at every residue pair (`decide` over `144` pairs,
`tables_g`, `tables_h1`, `tables_h3`, `tables_c2`).

The products `F_i` are lattice series over `ℤ²` in other coordinates (`(m, t) ↦ (3m + 1, 6t)` for
`F₁`, …); `ser_embed` moves them to `a² + b²`.
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.PsiRankinSelberg.F1Lattice

open TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.LatticeLadder TauTrack.PsiRankinSelberg.HeckeSplit
  TauTrack.PsiRankinSelberg.ThetaCoeffs TauTrack.PsiRankinSelberg.HeckeLadder

local notation "ℤ[i]" => GaussianInt

/-! ### Lattice series: sums, symmetries, embeddings -/

section General

variable {ι κ : Type*}

theorem ser_add {e : ι → ℤ} (hf : FinFib e) (w w' : ι → ℤ) :
    ser e (fun v ↦ w v + w' v) = ser e w + ser e w' := by
  ext N
  rw [map_add, coeff_ser, coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf _), finsum_mem_eq_finite_toFinset_sum _ (hf _),
    sum_add_distrib]

theorem ser_sub {e : ι → ℤ} (hf : FinFib e) (w w' : ι → ℤ) :
    ser e (fun v ↦ w v - w' v) = ser e w - ser e w' := by
  ext N
  rw [map_sub, coeff_ser, coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf _), finsum_mem_eq_finite_toFinset_sum _ (hf _),
    sum_sub_distrib]

theorem ser_zero (e : ι → ℤ) : ser e (fun _ ↦ 0) = 0 := by
  ext N
  rw [coeff_ser, map_zero]
  simp

/-- A symmetry of the exponent does not change a lattice series. -/
theorem ser_comp_symm (e : ι → ℤ) (w : ι → ℤ) (σ : ι → ι) (σ' : ι → ι)
    (h1 : ∀ v, σ' (σ v) = v) (h2 : ∀ v, σ (σ' v) = v) (he : ∀ v, e (σ v) = e v) :
    ser e (fun v ↦ w (σ v)) = ser e w := by
  ext N
  rw [coeff_ser, coeff_ser]
  refine finsum_mem_bij σ σ' (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x _ ↦ h1 x) (fun y _ ↦ h2 y)
    (fun x _ ↦ rfl)
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [he, hx]
  · simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [← he, h2, hy]

/-- An injective map that carries the exponent and the weight, the target weight vanishing off
its image, identifies the two lattice series. -/
theorem ser_embed (φ : ι → κ) (hφ : Function.Injective φ) (e : ι → ℤ) (w : ι → ℤ) (e' : κ → ℤ)
    (w' : κ → ℤ) (hf : FinFib e) (hf' : FinFib e') (he : ∀ v, e' (φ v) = e v)
    (hw : ∀ v, w' (φ v) = w v) (h0 : ∀ u, (∀ v, φ v ≠ u) → w' u = 0) : ser e w = ser e' w' := by
  classical
  ext N
  rw [coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf' _)]
  refine sum_bij_ne_zero (fun v _ _ ↦ φ v) (fun v hv _ ↦ ?_) (fun v _ _ v' _ _ h ↦ hφ h)
    (fun u hu hne ↦ ?_) (fun v _ _ ↦ (hw v).symm)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv ⊢
    rw [he, hv]
  · by_contra hc
    push Not at hc
    apply hne
    refine h0 u fun v hv ↦ ?_
    have hmem : v ∈ (hf N).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← he, hv]
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
      exact hu
    exact hc v hmem (by rw [← hw v, hv]; exact hne) hv

end General

/-! ### The exponent `a² + b²` and its eight symmetries -/

/-- The exponent `a² + b²`. -/
def nrm2 (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

theorem nrm2_nonneg (v : ℤ × ℤ) : 0 ≤ nrm2 v := by unfold nrm2; positivity

theorem finFib_nrm2 : FinFib nrm2 := by
  have h := finFib_prod sq sq sq_nonneg' sq_nonneg' finFib_sq finFib_sq
  intro N
  refine (h N).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, nrm2, Lattice.sq] at hv ⊢
  exact hv

/-- The eight symmetries of `a² + b²`. -/
def symm8 : Fin 8 → ℤ × ℤ → ℤ × ℤ
  | 0 => fun v ↦ (v.1, v.2)
  | 1 => fun v ↦ (-v.1, v.2)
  | 2 => fun v ↦ (v.1, -v.2)
  | 3 => fun v ↦ (-v.1, -v.2)
  | 4 => fun v ↦ (v.2, v.1)
  | 5 => fun v ↦ (-v.2, v.1)
  | 6 => fun v ↦ (v.2, -v.1)
  | 7 => fun v ↦ (-v.2, -v.1)

/-- The inverse symmetries. -/
def symm8' : Fin 8 → ℤ × ℤ → ℤ × ℤ
  | 0 => fun v ↦ (v.1, v.2)
  | 1 => fun v ↦ (-v.1, v.2)
  | 2 => fun v ↦ (v.1, -v.2)
  | 3 => fun v ↦ (-v.1, -v.2)
  | 4 => fun v ↦ (v.2, v.1)
  | 5 => fun v ↦ (v.2, -v.1)
  | 6 => fun v ↦ (-v.2, v.1)
  | 7 => fun v ↦ (-v.2, -v.1)

theorem ser_symm8 (w : ℤ × ℤ → ℤ) (k : Fin 8) : ser nrm2 (fun v ↦ w (symm8 k v)) = ser nrm2 w := by
  refine ser_comp_symm nrm2 w (symm8 k) (symm8' k) ?_ ?_ ?_ <;> intro v <;>
    fin_cases k <;> simp [symm8, symm8', nrm2] <;> ring

/-- **`8·ser w = ser (Σ_σ w∘σ)`.** -/
theorem eight_mul_ser (w : ℤ × ℤ → ℤ) :
    C 8 * ser nrm2 w = ser nrm2 (fun v ↦ ∑ k : Fin 8, w (symm8 k v)) := by
  have h : ∀ s : Finset (Fin 8), ser nrm2 (fun v ↦ ∑ k ∈ s, w (symm8 k v)) = (s.card : ℤ⟦X⟧) * ser nrm2 w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ser_zero]
    | insert k s hk ih =>
      simp only [sum_insert hk]
      rw [ser_add finFib_nrm2, ih, ser_symm8, card_insert_of_notMem hk]
      push_cast
      ring
  rw [h, card_univ, Fintype.card_fin]
  simp [map_ofNat]

/-! ### Weights from tables modulo 12 -/

/-- The residue of `a` modulo 12, as a natural number. -/
def res (a : ℤ) : ℕ := (a % 12).toNat

theorem res_lt (a : ℤ) : res a < 12 := by unfold res; omega

theorem res_neg (a : ℤ) : res (-a) = (12 - res a) % 12 := by unfold res; omega

/-- The weight `A(a, b)·a + B(a, b)·b` with `A`, `B` read from tables modulo 12. -/
def tw (A B : ℕ → ℕ → ℤ) (v : ℤ × ℤ) : ℤ := A (res v.1) (res v.2) * v.1 + B (res v.1) (res v.2) * v.2

/-- `−r mod 12`. -/
def nr (r : ℕ) : ℕ := (12 - r) % 12

/-- The coefficient of `a` in the averaged weight. -/
def symA (A B : ℕ → ℕ → ℤ) (r s : ℕ) : ℤ :=
  A r s - A (nr r) s + A r (nr s) - A (nr r) (nr s) + B s r + B (nr s) r - B s (nr r) - B (nr s) (nr r)

/-- The coefficient of `b` in the averaged weight. -/
def symB (A B : ℕ → ℕ → ℤ) (r s : ℕ) : ℤ :=
  B r s + B (nr r) s - B r (nr s) - B (nr r) (nr s) + A s r - A (nr s) r + A s (nr r) - A (nr s) (nr r)

theorem sum_symm8_tw (A B : ℕ → ℕ → ℤ) (v : ℤ × ℤ) :
    ∑ k : Fin 8, tw A B (symm8 k v) =
      symA A B (res v.1) (res v.2) * v.1 + symB A B (res v.1) (res v.2) * v.2 := by
  simp only [Fin.sum_univ_eight, symm8, tw, res_neg, symA, symB, nr]
  ring

/-- Two table weights with the same averaged tables have the same lattice series. -/
theorem ser_tw_eq {A B A' B' : ℕ → ℕ → ℤ}
    (h : ∀ r < 12, ∀ s < 12, symA A B r s = symA A' B' r s ∧ symB A B r s = symB A' B' r s) :
    ser nrm2 (tw A B) = ser nrm2 (tw A' B') := by
  have h8 : C 8 * ser nrm2 (tw A B) = C 8 * ser nrm2 (tw A' B') := by
    rw [eight_mul_ser, eight_mul_ser]
    refine ser_congr fun v ↦ ?_
    rw [sum_symm8_tw, sum_symm8_tw, (h _ (res_lt _) _ (res_lt _)).1, (h _ (res_lt _) _ (res_lt _)).2]
  refine mul_left_cancel₀ ?_ h8
  rw [Ne, ← map_zero C]
  exact fun h ↦ by simpa using C_injective h

/-! ### The tables -/

/-- The coordinate of `ζ₈^k` at `ζ₈^t` (`ζ₈⁴ = −1`). -/
def zc (k t : ℕ) : ℤ := if k % 4 = t then (if k % 8 < 4 then 1 else -1) else 0

/-- `ω₁ = ζ₈^L` at `a + bi` with `a ≡ r`, `b ≡ s mod 12` (`logF9` of `HeckeSplit`). -/
def Lnat (r s : ℕ) : ℕ := [0, 0, 4, 6, 1, 7, 2, 3, 5].getD (r % 3 + 3 * (s % 3)) 0

/-- `a + bi` primary and prime to 3, read modulo 12. -/
def primB (r s : ℕ) : Bool :=
  r % 2 == 1 && s % 2 == 0 && (r + s) % 4 == 1 && !(r % 3 == 0 && s % 3 == 0)

/-- The coefficient of `a` in the `t`-th coordinate of `ω₁(α)ᾱ = ζ₈^L(a − b ζ₈²)`. -/
def TA (t r s : ℕ) : ℤ := if primB r s then zc (Lnat r s) t else 0

/-- The coefficient of `b` in the `t`-th coordinate of `ω₁(α)ᾱ`. -/
def TB (t r s : ℕ) : ℤ := if primB r s then -zc (Lnat r s + 2) t else 0

def b2z (b : Bool) : ℤ := if b then 1 else 0

/-- `F₁ = E(z)θ(36z)`: `a ≡ 1 (3)`, `6 ∣ b`, weight `a`. -/
def GA (r s : ℕ) : ℤ := b2z (r % 3 == 1 && s % 6 == 0)

/-- `2F₂ = 2E(4z)θ(9z)`: `3 ∣ a`, `b ≡ 2 (6)`, weight `b`. -/
def GB (r s : ℕ) : ℤ := b2z (r % 3 == 0 && s % 6 == 2)

/-- `F₃ − F₁`, `F₃ = E(z)θ(4z)`: `a ≡ 1 (3)`, `2 ∣ b`, weight `a`. -/
def HA (r s : ℕ) : ℤ := b2z (r % 3 == 1 && s % 2 == 0) - GA r s

/-- `2F₄ − 2F₂`, `F₄ = E(4z)θ(z)`: `b ≡ 2 (6)`, weight `b`. -/
def HB (r s : ℕ) : ℤ := b2z (s % 6 == 2) - GB r s

def Z0 (_ _ : ℕ) : ℤ := 0

/-- **The coordinate `1`**: the averaged tables of `C₀` and `F₁ + 2F₂` agree. -/
theorem tables_g : ∀ r < 12, ∀ s < 12,
    symA (TA 0) (TB 0) r s = symA GA GB r s ∧ symB (TA 0) (TB 0) r s = symB GA GB r s := by
  decide

/-- **The coordinate `ζ₈`**: `2C₁` against `F₃ − F₁ + 2F₄ − 2F₂`. -/
theorem tables_h1 : ∀ r < 12, ∀ s < 12,
    symA (fun r s ↦ 2 * TA 1 r s) (fun r s ↦ 2 * TB 1 r s) r s = symA HA HB r s ∧
      symB (fun r s ↦ 2 * TA 1 r s) (fun r s ↦ 2 * TB 1 r s) r s = symB HA HB r s := by
  decide

/-- **The coordinate `ζ₈³`**: `2C₃` against the same. -/
theorem tables_h3 : ∀ r < 12, ∀ s < 12,
    symA (fun r s ↦ 2 * TA 3 r s) (fun r s ↦ 2 * TB 3 r s) r s = symA HA HB r s ∧
      symB (fun r s ↦ 2 * TA 3 r s) (fun r s ↦ 2 * TB 3 r s) r s = symB HA HB r s := by
  decide

/-- **The coordinate `ζ₈² = i`** vanishes. -/
theorem tables_c2 : ∀ r < 12, ∀ s < 12,
    symA (TA 2) (TB 2) r s = symA Z0 Z0 r s ∧ symB (TA 2) (TB 2) r s = symB Z0 Z0 r s := by
  decide

/-! ### The four coordinates as lattice series -/

/-- The `t`-th coordinate of `f₁`: `Σ_{a + bi primary} coord_t(ω₁(a + bi)(a − bi)) X^{a² + b²}`. -/
noncomputable def cSer (t : ℕ) : ℤ⟦X⟧ := ser nrm2 (tw (TA t) (TB t))

theorem tw_two_mul (A B : ℕ → ℕ → ℤ) (v : ℤ × ℤ) :
    2 * tw A B v = tw (fun r s ↦ 2 * A r s) (fun r s ↦ 2 * B r s) v := by
  unfold tw; ring

theorem cSer_zero : cSer 0 = ser nrm2 (tw GA GB) := ser_tw_eq tables_g

theorem two_mul_cSer_one : C 2 * cSer 1 = ser nrm2 (tw HA HB) := by
  rw [cSer, ← ser_const_mul 2 _ _ finFib_nrm2]
  rw [ser_congr (tw_two_mul (TA 1) (TB 1))]
  exact ser_tw_eq tables_h1

theorem two_mul_cSer_three : C 2 * cSer 3 = ser nrm2 (tw HA HB) := by
  rw [cSer, ← ser_const_mul 2 _ _ finFib_nrm2]
  rw [ser_congr (tw_two_mul (TA 3) (TB 3))]
  exact ser_tw_eq tables_h3

theorem cSer_two : cSer 2 = 0 := by
  rw [cSer, ser_tw_eq tables_c2]
  have h : tw Z0 Z0 = fun _ ↦ 0 := by funext v; simp [tw, Z0]
  rw [h]; exact ser_zero nrm2

/-! ### The products `E(dz)θ(d'z)` -/

/-- `E(z) = Σ_{m ∈ ℤ} (3m + 1) q^{(3m+1)²} = Σ_{n ≥ 1} χ₋₃(n) n q^{n²}`. -/
noncomputable def eSer : ℤ⟦X⟧ := ser (fun m : ℤ ↦ (3 * m + 1) ^ 2) (fun m ↦ 3 * m + 1)

theorem finFib_e : FinFib (fun m : ℤ ↦ (3 * m + 1) ^ 2) :=
  finFib_of_bound _ fun m ↦ by
    rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

theorem e_nonneg (m : ℤ) : 0 ≤ (3 * m + 1) ^ 2 := sq_nonneg _

noncomputable def F1ser : ℤ⟦X⟧ := eSer * expand 36 (by norm_num) phi
noncomputable def F2ser : ℤ⟦X⟧ := expand 4 (by norm_num) eSer * expand 9 (by norm_num) phi
noncomputable def F3ser : ℤ⟦X⟧ := eSer * expand 4 (by norm_num) phi
noncomputable def F4ser : ℤ⟦X⟧ := expand 4 (by norm_num) eSer * phi

theorem res_mod3 (a : ℤ) : res a % 3 = (a % 3).toNat := by unfold res; omega
theorem res_mod2 (a : ℤ) : res a % 2 = (a % 2).toNat := by unfold res; omega
theorem res_mod6 (a : ℤ) : res a % 6 = (a % 6).toNat := by unfold res; omega

theorem GA_res (a b : ℤ) : GA (res a) (res b) = if a % 3 = 1 ∧ b % 6 = 0 then 1 else 0 := by
  unfold GA b2z
  rw [res_mod3, res_mod6]
  simp only [Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem GB_res (a b : ℤ) : GB (res a) (res b) = if a % 3 = 0 ∧ b % 6 = 2 then 1 else 0 := by
  unfold GB b2z
  rw [res_mod3, res_mod6]
  simp only [Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem A3_res (a b : ℤ) :
    b2z (res a % 3 == 1 && res b % 2 == 0) = if a % 3 = 1 ∧ b % 2 = 0 then 1 else 0 := by
  unfold b2z
  rw [res_mod3, res_mod2]
  simp only [Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem B4_res (b : ℤ) : b2z (res b % 6 == 2) = if b % 6 = 2 then 1 else 0 := by
  unfold b2z
  rw [res_mod6]
  simp only [beq_iff_eq]
  split_ifs <;> omega

theorem finFib_d (d : ℕ) (hd : d ≠ 0) : FinFib (fun t : ℤ ↦ (d : ℤ) * Lattice.sq t) :=
  finFib_mul d hd finFib_sq

theorem d_nonneg (d : ℕ) (t : ℤ) : 0 ≤ (d : ℤ) * Lattice.sq t := mul_nonneg (by positivity) (sq_nonneg' t)

theorem de_nonneg (d : ℕ) (m : ℤ) : 0 ≤ (d : ℤ) * (3 * m + 1) ^ 2 := by positivity

theorem finFib_de (d : ℕ) (hd : d ≠ 0) : FinFib (fun m : ℤ ↦ (d : ℤ) * (3 * m + 1) ^ 2) :=
  finFib_mul d hd finFib_e

/-- `F₁` on `ℤ²`: `(m, t) ↦ (3m + 1, 6t)`. -/
theorem F1ser_eq : F1ser = ser nrm2 (fun v ↦ (if v.1 % 3 = 1 ∧ v.2 % 6 = 0 then 1 else 0) * v.1) := by
  rw [F1ser, eSer, phi, expand_ser 36 _ _ _ sq_nonneg',
    ser_mul _ _ _ _ e_nonneg (d_nonneg _) finFib_e (finFib_d 36 (by norm_num))]
  refine ser_embed (fun p : ℤ × ℤ ↦ (3 * p.1 + 1, 6 * p.2)) ?_ _ _ _ _
    (finFib_prod _ _ e_nonneg (d_nonneg _) finFib_e
      (finFib_d 36 (by norm_num))) finFib_nrm2 (fun p ↦ ?_) (fun p ↦ ?_) (fun u hu ↦ ?_)
  · rintro ⟨m, t⟩ ⟨m', t'⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp only <;> omega
  · simp only [nrm2, Lattice.sq]; push_cast; ring
  · simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]; · ring
    rintro ⟨h1, h2⟩
    exact hu ((u.1 - 1) / 3, u.2 / 6) (by ext <;> simp only <;> omega)

/-- `2F₂` on `ℤ²`: `(m, t) ↦ (3t, 2(3m + 1))`. -/
theorem two_mul_F2ser_eq :
    C 2 * F2ser = ser nrm2 (fun v ↦ (if v.1 % 3 = 0 ∧ v.2 % 6 = 2 then 1 else 0) * v.2) := by
  rw [F2ser, eSer, phi, expand_ser 4 _ _ _ e_nonneg, expand_ser 9 _ _ _ sq_nonneg',
    ser_mul _ _ _ _ (de_nonneg _) (d_nonneg _)
      (finFib_de 4 (by norm_num)) (finFib_d 9 (by norm_num)),
    ← ser_const_mul 2 _ _ (finFib_prod _ _ (de_nonneg _)
      (d_nonneg _) (finFib_de 4 (by norm_num)) (finFib_d 9 (by norm_num)))]
  refine ser_embed (fun p : ℤ × ℤ ↦ (3 * p.2, 2 * (3 * p.1 + 1))) ?_ _ _ _ _
    (finFib_prod _ _ (de_nonneg _) (d_nonneg _)
      (finFib_de 4 (by norm_num)) (finFib_d 9 (by norm_num))) finFib_nrm2 (fun p ↦ ?_) (fun p ↦ ?_)
    (fun u hu ↦ ?_)
  · rintro ⟨m, t⟩ ⟨m', t'⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp only <;> omega
  · simp only [nrm2, Lattice.sq]; push_cast; ring
  · simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]; · ring
    rintro ⟨h1, h2⟩
    exact hu ((u.2 - 2) / 6, u.1 / 3) (by ext <;> simp only <;> omega)

/-- `F₃` on `ℤ²`: `(m, t) ↦ (3m + 1, 2t)`. -/
theorem F3ser_eq : F3ser = ser nrm2 (fun v ↦ (if v.1 % 3 = 1 ∧ v.2 % 2 = 0 then 1 else 0) * v.1) := by
  rw [F3ser, eSer, phi, expand_ser 4 _ _ _ sq_nonneg',
    ser_mul _ _ _ _ e_nonneg (d_nonneg _) finFib_e (finFib_d 4 (by norm_num))]
  refine ser_embed (fun p : ℤ × ℤ ↦ (3 * p.1 + 1, 2 * p.2)) ?_ _ _ _ _
    (finFib_prod _ _ e_nonneg (d_nonneg _) finFib_e
      (finFib_d 4 (by norm_num))) finFib_nrm2 (fun p ↦ ?_) (fun p ↦ ?_) (fun u hu ↦ ?_)
  · rintro ⟨m, t⟩ ⟨m', t'⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp only <;> omega
  · simp only [nrm2, Lattice.sq]; push_cast; ring
  · simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]; · ring
    rintro ⟨h1, h2⟩
    exact hu ((u.1 - 1) / 3, u.2 / 2) (by ext <;> simp only <;> omega)

/-- `2F₄` on `ℤ²`: `(m, t) ↦ (t, 2(3m + 1))`. -/
theorem two_mul_F4ser_eq : C 2 * F4ser = ser nrm2 (fun v ↦ (if v.2 % 6 = 2 then 1 else 0) * v.2) := by
  rw [F4ser, eSer, phi, expand_ser 4 _ _ _ e_nonneg,
    ser_mul _ _ _ _ (de_nonneg _) sq_nonneg' (finFib_de 4 (by norm_num)) finFib_sq,
    ← ser_const_mul 2 _ _ (finFib_prod _ _ (de_nonneg _) sq_nonneg'
      (finFib_de 4 (by norm_num)) finFib_sq)]
  refine ser_embed (fun p : ℤ × ℤ ↦ (p.2, 2 * (3 * p.1 + 1))) ?_ _ _ _ _
    (finFib_prod _ _ (de_nonneg _) sq_nonneg' (finFib_de 4 (by norm_num)) finFib_sq)
    finFib_nrm2 (fun p ↦ ?_) (fun p ↦ ?_) (fun u hu ↦ ?_)
  · rintro ⟨m, t⟩ ⟨m', t'⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp only <;> omega
  · simp only [nrm2, Lattice.sq]; push_cast; ring
  · simp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]; · ring
    intro h
    exact hu ((u.2 - 2) / 6, u.1) (by ext <;> simp only; omega)

/-- **`C₀ = F₁ + 2F₂`.** -/
theorem cSer_zero_eq : cSer 0 = F1ser + C 2 * F2ser := by
  rw [cSer_zero, F1ser_eq, two_mul_F2ser_eq, ← ser_add finFib_nrm2]
  refine ser_congr fun v ↦ ?_
  rw [tw, GA_res, GB_res]

/-- **`2C₁ = F₃ − F₁ + 2F₄ − 2F₂`.** -/
theorem two_mul_cSer_one_eq : C 2 * cSer 1 = F3ser - F1ser + (C 2 * F4ser - C 2 * F2ser) := by
  rw [two_mul_cSer_one, F1ser_eq, two_mul_F2ser_eq, F3ser_eq, two_mul_F4ser_eq,
    ← ser_sub finFib_nrm2, ← ser_sub finFib_nrm2, ← ser_add finFib_nrm2]
  refine ser_congr fun v ↦ ?_
  rw [tw, HA, HB, GA_res, GB_res, A3_res, B4_res]
  ring

theorem two_mul_cSer_three_eq : C 2 * cSer 3 = C 2 * cSer 1 := by
  rw [two_mul_cSer_three, two_mul_cSer_one]

theorem cSer_three : cSer 3 = cSer 1 :=
  mul_left_cancel₀ (fun h : (C 2 : ℤ⟦X⟧) = 0 ↦ by have := congrArg (coeff 0) h; rw [coeff_zero_C, map_zero] at this; norm_num at this) (by rw [two_mul_cSer_three, two_mul_cSer_one])

/-! ### The link with `coeffA` -/

section Link

variable {R : Type*} [CommRing R] (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0)

include hw in
/-- `ζ₈^k` in the basis `1, ζ₈, ζ₈², ζ₈³`, `ζ₈ = w³`. -/
theorem zc_sum : ∀ k < 10, w ^ (3 * k) = ∑ t : Fin 4, (zc k t : R) * w ^ (3 * (t : ℕ)) := by
  have h12 := w12 w hw
  intro k hk
  interval_cases k <;> simp [Fin.sum_univ_four, zc]
  · linear_combination h12
  · linear_combination w ^ 3 * h12
  · linear_combination w ^ 6 * h12
  · linear_combination w ^ 9 * h12
  · linear_combination (w ^ 12 - 1) * h12
  · linear_combination w ^ 3 * (w ^ 12 - 1) * h12

theorem Lnat_lt (r s : ℕ) : Lnat r s < 8 := by
  unfold Lnat
  have : r % 3 + 3 * (s % 3) < 9 := by omega
  generalize r % 3 + 3 * (s % 3) = i at this
  interval_cases i <;> decide

theorem primB_iff (a b : ℤ) : primB (res a) (res b) = true ↔
    a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 ∧ ¬(a % 3 = 0 ∧ b % 3 = 0) := by
  unfold primB res
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨by omega, by omega, by omega, ?_⟩
    rintro ⟨h5, h6⟩
    rcases h4 with h4 | h4 <;> exact h4 (by omega)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    by_cases h5 : a % 3 = 0
    · exact Or.inr (fun h ↦ h4 ⟨h5, by omega⟩)
    · exact Or.inl (fun h ↦ h5 (by omega))

theorem val_res (a : ℤ) : ((a : ZMod 3).val : ℕ) = res a % 3 := by
  have h := ZMod.val_intCast (n := 3) a
  unfold res
  omega

theorem resI_eq_zero_iff (α : ℤ[i]) : resI α = 0 ↔ α.re % 3 = 0 ∧ α.im % 3 = 0 := by
  rw [resI, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

theorem logF9_resI (α : ℤ[i]) : logF9 (resI α) = Lnat (res α.re) (res α.im) := by
  rw [logF9, Lnat, resI, val_res, val_res]

/-- The weight of `ℤ²` read in the basis `1, ζ₈, ζ₈², ζ₈³`. -/
noncomputable def Wt (v : ℤ × ℤ) : R := ∑ t : Fin 4, ((tw (TA t) (TB t) v : ℤ) : R) * w ^ (3 * (t : ℕ))

open Classical in
theorem Wt_eq (α : ℤ[i]) : Wt w (α.re, α.im) = if Primary α then g1 w hw α else 0 := by
  by_cases hc : primB (res α.re) (res α.im) = true
  · have hc' := (primB_iff _ _).mp hc
    have hP : Primary α := by unfold Primary; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP), g1_apply, omega1,
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hc'.2.2.2 ((resI_eq_zero_iff α).mp h))),
      logF9_resI, conjI]
    have hL := Lnat_lt (res α.re) (res α.im)
    set L := Lnat (res α.re) (res α.im)
    have e1 := zc_sum w hw L (by omega)
    have e2 := zc_sum w hw (L + 2) (by omega)
    have hW : Wt w (α.re, α.im) = (α.re : R) * ∑ t : Fin 4, (zc L t : R) * w ^ (3 * (t : ℕ)) -
        (α.im : R) * ∑ t : Fin 4, (zc (L + 2) t : R) * w ^ (3 * (t : ℕ)) := by
      simp only [Wt, tw, TA, TB, hc, ite_true, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      push_cast
      ring
    rw [hW, ← e1, ← e2]
    ring
  · have hA : ∀ t, TA t (res α.re) (res α.im) = 0 := fun t ↦ by simp [TA, hc]
    have hB : ∀ t, TB t (res α.re) (res α.im) = 0 := fun t ↦ by simp [TB, hc]
    have h0 : Wt w (α.re, α.im) = 0 := by simp [Wt, tw, hA, hB]
    rw [h0]
    by_cases hP : Primary α
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hP), g1_apply, omega1]
      have h3 : resI α = 0 := by
        rw [resI_eq_zero_iff]
        unfold Primary at hP
        rw [primB_iff] at hc
        omega
      simp [h3]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]

theorem coeff_cSer (n : ℕ) (t : ℕ) :
    coeff n (cSer t) = ∑ v ∈ (finFib_nrm2 n).toFinset, tw (TA t) (TB t) v := by
  rw [cSer, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (finFib_nrm2 n)]

/-- **`aₙ` in the basis `1, ζ₈, ζ₈², ζ₈³`**: the coordinates are the coefficients of `cSer t`. -/
theorem coeffA_eq_sum (n : ℕ) :
    coeffA w hw (n : ℤ) = ∑ t : Fin 4, ((coeff n (cSer t) : ℤ) : R) * w ^ (3 * (t : ℕ)) := by
  simp only [coeff_cSer, Int.cast_sum, sum_mul]
  rw [sum_comm]
  change cW ladderGauss (g1 w hw) n = ∑ v ∈ (finFib_nrm2 n).toFinset, Wt w v
  rw [cW]
  refine sum_bij_ne_zero (fun α _ _ ↦ (α.re, α.im)) ?_ ?_ ?_ ?_
  · intro α hα _
    obtain ⟨h1, -⟩ := ladderGauss.mem_fib.mp hα
    have h : α.re ^ 2 + α.im ^ 2 = n := ladderGauss.nrm_eq h1
    rw [Set.Finite.mem_toFinset]
    exact h
  · intro α _ _ β _ _ h
    simp only [Prod.mk.injEq] at h
    exact Zsqrtd.ext h.1 h.2
  · rintro ⟨a, b⟩ hv hW
    rw [Set.Finite.mem_toFinset] at hv
    have hW' := Wt_eq w hw ⟨a, b⟩
    simp only at hW'
    by_cases hP : Primary (⟨a, b⟩ : ℤ[i])
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hW'
      refine ⟨⟨a, b⟩, ladderGauss.mem_fib.mpr ⟨?_, (ladderGauss_primary _).mpr hP⟩, ?_, rfl⟩
      · rw [ladderGauss.mul_star]
        simp only [Set.mem_ofPred_eq, nrm2] at hv
        exact congrArg _ hv
      · rwa [← hW']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)] at hW'
      exact absurd hW' hW
  · intro α hα _
    have hP := (ladderGauss_primary α).mp (ladderGauss.mem_fib.mp hα).2
    rw [Wt_eq w hw, ite_eq_left_of_eq_true _ _ (eq_true hP)]

/-- **`f₁ = g + √−2·h`**: `2aₙ = 2c_n(F₁ + 2F₂) + c_n(F₃ − F₁ + 2F₄ − 2F₂)(w³ + w⁹)`. -/
theorem two_mul_coeffA (n : ℕ) :
    2 * coeffA w hw (n : ℤ) = 2 * ((coeff n (F1ser + C 2 * F2ser) : ℤ) : R) +
      ((coeff n (F3ser - F1ser + (C 2 * F4ser - C 2 * F2ser)) : ℤ) : R) * (w ^ 3 + w ^ 9) := by
  rw [coeffA_eq_sum, Fin.sum_univ_four, ← cSer_zero_eq, ← two_mul_cSer_one_eq]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, cSer_two, cSer_three, map_zero, coeff_C_mul]
  push_cast
  ring

end Link

end TauTrack.PsiRankinSelberg.F1Lattice
