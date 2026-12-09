module

public import TauTrack.ManinSymbols.HeckeTwo

/-!
# The linear system of Manin symbols at a prime level

For a weight-2 cusp form `f` on `Γ₀(N)`, `N` an odd prime, with `T₂ f = λ f`, the symbols `R(c : d)`
satisfy three families of linear relations, one of each kind at every point of the projective line
over `ℤ/N`:

* `two_term_rowSym`: `R(d : −c) + R(c : d) = 0`;
* `three_term_rowSym`: `R(c : d) + R(−d : c + d) + R(c + d : −c) = 0`;
* `hecke_two_rowSym` (`HeckeTwo.lean`):
  `R(c : 2d) + R(2c : d) + R(2c : c + d) + R(c + d : 2d) = λ·R(c : d)`.

Here they are stated at the standard points `(1 : t)` and `(0 : 1)`, with integer entries, in the
form a certificate checker can use.

* `cuspIntegral_eq_zero_of_certificate`: if a list of such relations (`Line`), with integer
  multipliers and correct indices, adds up to `D` times the symbol of `(0 : 1)` with `D ≠ 0`, then
  `∫₀^{i∞} f = 0`.

The two- and three-term relations are Manin's (`sym_mul_S`, `sym_add_add` in `Manin/LevelN.lean`,
with the reference there).

S52 step 2(c) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.ManinSymbols

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

variable {N : ℕ} (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) [Fact N.Prime]

/-- The symbol of a pair of integers, read modulo `N`. -/
noncomputable abbrev intSym (u v : ℤ) : ℂ := rowSym f (u : ZMod N) (v : ZMod N)

/-- **The two-term relation** on row symbols: `R(d : −c) = −R(c : d)`. -/
theorem two_term_rowSym (g : SL(2, ℤ)) :
    intSym f (g 1 1) (-(g 1 0)) + intSym f (g 1 0) (g 1 1) = 0 := by
  have h := sym_mul_S f g
  rw [sym_eq_rowSym, sym_eq_rowSym] at h
  have e10 : (g * ModularGroup.S) 1 0 = g 1 1 := by
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : (g * ModularGroup.S) 1 1 = -(g 1 0) := by
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e10, e11] at h
  rw [intSym, intSym, h, neg_add_cancel]

variable [NeZero N]

/-- **The three-term relation** on row symbols: `R(c : d) + R(−d : c + d) + R(c + d : −c) = 0`. -/
theorem three_term_rowSym (g : SL(2, ℤ)) :
    intSym f (g 1 0) (g 1 1) + intSym f (-(g 1 1)) (g 1 0 + g 1 1) +
      intSym f (g 1 0 + g 1 1) (-(g 1 0)) = 0 := by
  let A : SL(2, ℤ) := mkSL 0 1 (-1) 1 (by norm_num)
  let B : SL(2, ℤ) := mkSL 1 (-1) 1 0 (by norm_num)
  have hB0 : mapGL ℚ B • 𝟎 = ∞ := by
    rw [mapGL_smul_zero']
    simp [B]
  have hBi : mapGL ℚ B • (∞ : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
    rw [mapGL_smul_infty']
    simp [B]
  have hA0 : mapGL ℚ A • 𝟎 = ((1 : ℚ) : OnePoint ℚ) := by
    rw [mapGL_smul_zero']
    simp [A]
  have hAi : mapGL ℚ A • (∞ : OnePoint ℚ) = 𝟎 := by
    rw [mapGL_smul_infty']
    simp [A]
  have h := sym_add_add f (g₁ := g) (g₂ := g * A) (g₃ := g * B)
    (by rw [map_mul, mul_smul, hB0])
    (by rw [map_mul, mul_smul, hA0, map_mul, mul_smul, hBi])
    (by rw [map_mul, mul_smul, hAi])
  rw [sym_eq_rowSym, sym_eq_rowSym, sym_eq_rowSym] at h
  have a10 : (g * A) 1 0 = -(g 1 1) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [A]
  have a11 : (g * A) 1 1 = g 1 0 + g 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [A]
  have b10 : (g * B) 1 0 = g 1 0 + g 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [B]
  have b11 : (g * B) 1 1 = -(g 1 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [B]
  rw [a10, a11, b10, b11] at h
  exact h

/-- `T₂` on row symbols, with integer entries. -/
theorem hecke_intSym (hN2 : N ≠ 2) {ev : ℂ}
    (hT : heckeTCuspNat (N := N) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) = ev • res f)
    (g : SL(2, ℤ)) :
    intSym f (g 1 0) (2 * g 1 1) + intSym f (2 * g 1 0) (g 1 1) +
      intSym f (2 * g 1 0) (g 1 0 + g 1 1) + intSym f (g 1 0 + g 1 1) (2 * g 1 1) -
      ev * intSym f (g 1 0) (g 1 1) = 0 := by
  have h := hecke_two_rowSym f hN2 hT g
  unfold intSym
  push_cast
  rw [h]
  ring

/-! ### Standard unknowns and indices -/

/-- **The standard unknowns**: `stdSym j` is the symbol of `(1 : j)` for `j < N`, and `stdSym N` is the
symbol of `(0 : 1)`, the integral `∫₀^{i∞} f`. -/
noncomputable def stdSym (j : ℕ) : ℂ := if j = N then intSym f 0 1 else intSym f 1 j

/-- `valid N u v j`: the pair `(u, v)` is not `(0, 0)` modulo `N`, and `j` is the standard index of
the point `(u : v)`: `N` if `u ≡ 0`, and otherwise the `j < N` with `u·j ≡ v`. -/
def valid (N : ℕ) (u v : ℤ) (j : ℕ) : Bool :=
  !(u % N == 0 && v % N == 0) &&
    (if u % N == 0 then j == N else decide (j < N) && (u * j - v) % N == 0)

omit [NeZero N] in
/-- A valid index names the symbol. -/
theorem intSym_eq_stdSym {u v : ℤ} {j : ℕ} (h : valid N u v j = true) :
    intSym f u v = stdSym f j := by
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : N.Prime).ne_zero
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    ne_eq] at h
  obtain ⟨hne, hj⟩ := h
  by_cases hu : u % N = 0
  · have hv : v % N ≠ 0 := by
      rcases hne with h | h
      · exact absurd hu h
      · exact h
    simp only [hu, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hj
    have hu0 : (u : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero hu)
    have hv0 : (v : ZMod N) ≠ 0 := fun h0 ↦
      hv (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
    rw [stdSym, if_pos hj, intSym, intSym, hu0]
    have h := rowSym_mul f (v : ZMod N) hv0 0 1
    rw [mul_zero, mul_one] at h
    rw [h]
    simp
  · have hne' : (u % (N : ℤ) == 0) = false := by simpa using hu
    simp only [hne', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hj
    obtain ⟨hjN, hmod⟩ := hj
    have hu0 : (u : ZMod N) ≠ 0 := fun h0 ↦
      hu (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
    have hv : (v : ZMod N) = (u : ZMod N) * (j : ZMod N) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (u * j - v) N).mpr (Int.dvd_of_emod_eq_zero hmod)
      push_cast at h
      exact (sub_eq_zero.mp h).symm
    rw [stdSym, if_neg (Nat.ne_of_lt hjN), intSym, intSym, hv]
    have h := rowSym_mul f (u : ZMod N) hu0 1 (j : ZMod N)
    rw [mul_one] at h
    rw [h]
    simp

/-- The bottom row of the standard point `p`: `(1, p)` for `p ≠ N`, and `(0, 1)` for `p = N`. -/
def ptC (N p : ℕ) : ℤ := if p = N then 0 else 1

/-- The second entry of the bottom row of the standard point `p`. -/
def ptD (N p : ℕ) : ℤ := if p = N then 1 else p

omit [Fact N.Prime] [NeZero N] in
theorem exists_bottom (p : ℕ) : ∃ g : SL(2, ℤ), g 1 0 = ptC N p ∧ g 1 1 = ptD N p := by
  by_cases hp : p = N
  · exact ⟨1, by simp [ptC, hp], by simp [ptD, hp]⟩
  · exact ⟨rowMat p, by simp [ptC, hp], by simp [ptD, hp]⟩

/-! ### Certificate lines -/

/-- One line of a certificate: a relation at a standard point `p`, with a multiplier `m` and the
claimed standard indices of its terms. -/
inductive Line where
  | S (p : ℕ) (m : ℤ) (j1 j2 : ℕ)
  | T (p : ℕ) (m : ℤ) (j1 j2 j3 : ℕ)
  | H (p : ℕ) (m : ℤ) (j1 j2 j3 j4 j5 : ℕ)

/-- The claimed indices of a line are correct. -/
def Line.ok (N : ℕ) : Line → Bool
  | .S p _ j1 j2 => valid N (ptD N p) (-(ptC N p)) j1 && valid N (ptC N p) (ptD N p) j2
  | .T p _ j1 j2 j3 => valid N (ptC N p) (ptD N p) j1 &&
      valid N (-(ptD N p)) (ptC N p + ptD N p) j2 && valid N (ptC N p + ptD N p) (-(ptC N p)) j3
  | .H p _ j1 j2 j3 j4 j5 => valid N (ptC N p) (2 * ptD N p) j1 && valid N (2 * ptC N p) (ptD N p) j2 &&
      valid N (2 * ptC N p) (ptC N p + ptD N p) j3 && valid N (ptC N p + ptD N p) (2 * ptD N p) j4 &&
      valid N (ptC N p) (ptD N p) j5

/-- The linear form of a line, for the eigenvalue `e`: a list of (index, coefficient). -/
def Line.form (e : ℤ) : Line → List (ℕ × ℤ)
  | .S _ m j1 j2 => [(j1, m), (j2, m)]
  | .T _ m j1 j2 j3 => [(j1, m), (j2, m), (j3, m)]
  | .H _ m j1 j2 j3 j4 j5 => [(j1, m), (j2, m), (j3, m), (j4, m), (j5, -(e * m))]

/-- The value of a linear form on a family of unknowns. -/
def evalForm (Y : ℕ → ℂ) (l : List (ℕ × ℤ)) : ℂ := (l.map fun q ↦ (q.2 : ℂ) * Y q.1).sum

/-- The coefficient of the unknown `i` in a linear form. -/
def coeffAt (l : List (ℕ × ℤ)) (i : ℕ) : ℤ := (l.map fun q ↦ if q.1 = i then q.2 else 0).sum

/-- **A correct line vanishes on the symbols** of an eigenform with `T₂ f = e f`. -/
theorem Line.evalForm_eq_zero (hN2 : N ≠ 2) {e : ℤ}
    (hT : heckeTCuspNat (N := N) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) = (e : ℂ) • res f)
    (l : Line) (hl : l.ok N = true) : evalForm (stdSym f) (l.form e) = 0 := by
  cases l with
  | S p m j1 j2 =>
    obtain ⟨g, hc, hd⟩ := exists_bottom (N := N) p
    simp only [Line.ok, Bool.and_eq_true] at hl
    have h := two_term_rowSym f g
    rw [hc, hd, intSym_eq_stdSym f hl.1, intSym_eq_stdSym f hl.2] at h
    simp only [Line.form, evalForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination (m : ℂ) * h
  | T p m j1 j2 j3 =>
    obtain ⟨g, hc, hd⟩ := exists_bottom (N := N) p
    simp only [Line.ok, Bool.and_eq_true] at hl
    have h := three_term_rowSym f g
    rw [hc, hd, intSym_eq_stdSym f hl.1.1, intSym_eq_stdSym f hl.1.2, intSym_eq_stdSym f hl.2] at h
    simp only [Line.form, evalForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination (m : ℂ) * h
  | H p m j1 j2 j3 j4 j5 =>
    obtain ⟨g, hc, hd⟩ := exists_bottom (N := N) p
    simp only [Line.ok, Bool.and_eq_true] at hl
    have h := hecke_intSym f hN2 hT g
    rw [hc, hd, intSym_eq_stdSym f hl.1.1.1.1, intSym_eq_stdSym f hl.1.1.1.2,
      intSym_eq_stdSym f hl.1.1.2, intSym_eq_stdSym f hl.1.2, intSym_eq_stdSym f hl.2] at h
    simp only [Line.form, evalForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linear_combination (m : ℂ) * h

omit [Fact N.Prime] [NeZero N] in
theorem evalForm_append (Y : ℕ → ℂ) (l₁ l₂ : List (ℕ × ℤ)) :
    evalForm Y (l₁ ++ l₂) = evalForm Y l₁ + evalForm Y l₂ := by
  simp [evalForm]

omit [Fact N.Prime] [NeZero N] in
/-- A linear form is the sum of its coefficients against the unknowns. -/
theorem evalForm_eq_sum (Y : ℕ → ℂ) (M : ℕ) (l : List (ℕ × ℤ)) (hl : ∀ q ∈ l, q.1 < M) :
    evalForm Y l = ∑ i ∈ Finset.range M, (coeffAt l i : ℂ) * Y i := by
  induction l with
  | nil => simp [evalForm, coeffAt]
  | cons q l ih =>
    have hq := hl q (List.mem_cons_self)
    have ih' := ih fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)
    have e1 : evalForm Y (q :: l) = (q.2 : ℂ) * Y q.1 + evalForm Y l := by simp [evalForm]
    have e2 : ∀ i, coeffAt (q :: l) i = (if q.1 = i then q.2 else 0) + coeffAt l i := by
      intro i
      simp [coeffAt]
    rw [e1, ih']
    simp only [e2, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro h
      exact absurd (Finset.mem_range.mpr hq) h

/-- **The certificate theorem.** If every line of a certificate is correct, every index is at most
`N`, and the lines add up to `D` times the unknown of `(0 : 1)` with `D ≠ 0`, then
`∫₀^{i∞} f = 0`. -/
theorem cuspIntegral_eq_zero_of_certificate (hN2 : N ≠ 2) {e : ℤ}
    (hT : heckeTCuspNat (N := N) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) = (e : ℂ) • res f)
    (cert : List Line) (D : ℤ) (hD : D ≠ 0) (hok : ∀ l ∈ cert, l.ok N = true)
    (hidx : ∀ q ∈ cert.flatMap (Line.form e), q.1 < N + 1)
    (hsum : ∀ i < N + 1, coeffAt (cert.flatMap (Line.form e)) i = if i = N then D else 0) :
    cuspIntegral f 𝟎 ∞ = 0 := by
  have hzero : evalForm (stdSym f) (cert.flatMap (Line.form e)) = 0 := by
    clear hidx hsum
    induction cert with
    | nil => simp [evalForm]
    | cons l cert ih =>
      rw [List.flatMap_cons, evalForm_append,
        Line.evalForm_eq_zero f hN2 hT l (hok l List.mem_cons_self),
        ih fun l' hl' ↦ hok l' (List.mem_cons_of_mem _ hl'), add_zero]
  rw [evalForm_eq_sum (stdSym f) (N + 1) _ hidx, Finset.sum_eq_single N] at hzero
  · rw [hsum N (Nat.lt_succ_self N), if_pos rfl] at hzero
    have hY : stdSym f N = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd (by exact_mod_cast h) hD
      · exact h
    rw [stdSym, if_pos rfl, intSym] at hY
    have h1 : rowSym f ((0 : ℤ) : ZMod N) ((1 : ℤ) : ZMod N) = LevelN.sym f 1 := by
      have := sym_eq_rowSym f (1 : SL(2, ℤ))
      simpa using this.symm
    rw [h1, sym_one] at hY
    exact hY
  · intro i hi hne
    rw [hsum i (Finset.mem_range.mp hi), if_neg hne]
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

end TauTrack.ManinSymbols
