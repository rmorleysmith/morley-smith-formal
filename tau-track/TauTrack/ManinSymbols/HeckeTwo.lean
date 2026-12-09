module

public import TauTrack.ManinSymbols.HeckeRelation
public import TauTrack.Manin.Level11Order

/-!
# `T₂` on Manin symbols

For a weight-2 cusp form `f` on `Γ₀(N)`, `N` an odd prime, with `T₂ f = λ f`, and the symbols
`R(c : d) = ∫_{g0}^{g∞} f` (`g ∈ SL₂(ℤ)` with bottom row `(c, d)`):

`λ·R(c : d) = R(c : 2d) + R(2c : d) + R(2c : c + d) + R(c + d : 2d)`.

The three Hecke matrices send the path `{g0, g∞}` to the paths of three integer matrices of
determinant 2. Such a matrix `M = (p q; r s)` has rank 1 modulo 2:

* first column even: `M{0, ∞}` is the path of `(p/2 q; r/2 s)`, with bottom row `(r/2 : s)`;
* second column even: the path of `(p q/2; r s/2)`, with bottom row `(r : s/2)`;
* columns congruent and odd: the path splits at the cusp `(p + q)/(r + s)` into the paths of
  `((p+q)/2 q; (r+s)/2 s)` and `(p (p+q)/2; r (r+s)/2)`.

Among the three matrices each case occurs once, which gives the four terms.

The formula is `hecke_two_rowSym`; the three cases are `path_of_col_one_even`,
`path_of_col_two_even` and `path_of_cols_congr`. The formula is Merel's (the Heilbronn matrices at
2; Merel 1994 and Stein's book, §8.3: attribution from memory, `docs/batches/S52-progress.md`). The proof
here derives it from `hecke_cuspIntegral` (`HeckeRelation.lean`).

S52 step 2(b) (`docs/batches/S52-progress.md`).
-/

@[expose] public section

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti TauCeti.ModularSymbols
open TauTrack.Manin TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Real

namespace TauTrack.ManinSymbols

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ### Cusps from columns -/

/-- The image of `∞` depends only on the first column, up to scaling. -/
theorem smul_infty_eq_of_col {G G' : GL (Fin 2) ℚ} {k : ℚ} (hk : k ≠ 0)
    (h0 : G 0 0 = k * G' 0 0) (h1 : G 1 0 = k * G' 1 0) :
    G • (∞ : OnePoint ℚ) = G' • (∞ : OnePoint ℚ) := by
  rw [smul_infty_eq_ite, smul_infty_eq_ite, h0, h1]
  by_cases h : G' 1 0 = 0
  · simp [h]
  · simp only [mul_eq_zero, hk, h, or_self, ↓reduceIte]
    rw [mul_div_mul_left _ _ hk]

/-- The image of `0` depends only on the second column, up to scaling. -/
theorem smul_zero_eq_of_col {G G' : GL (Fin 2) ℚ} {k : ℚ} (hk : k ≠ 0)
    (h0 : G 0 1 = k * G' 0 1) (h1 : G 1 1 = k * G' 1 1) : G • 𝟎 = G' • 𝟎 := by
  rw [smul_some_eq_ite, smul_some_eq_ite]
  simp only [mul_zero, zero_add, h0, h1]
  by_cases h : G' 1 1 = 0
  · simp [h]
  · simp only [mul_eq_zero, hk, h, or_self, ↓reduceIte]
    rw [mul_div_mul_left _ _ hk]

/-- If the first column of `G` is the second column of `G'`, up to scaling, then `G ∞ = G' 0`. -/
theorem smul_infty_eq_smul_zero_of_col {G G' : GL (Fin 2) ℚ} {k : ℚ} (hk : k ≠ 0)
    (h0 : G 0 0 = k * G' 0 1) (h1 : G 1 0 = k * G' 1 1) : G • (∞ : OnePoint ℚ) = G' • 𝟎 := by
  rw [smul_infty_eq_ite, smul_some_eq_ite, h0, h1]
  simp only [mul_zero, zero_add]
  by_cases h : G' 1 1 = 0
  · simp [h]
  · simp only [mul_eq_zero, hk, h, or_self, ↓reduceIte]
    rw [mul_div_mul_left _ _ hk]

variable {N : ℕ} (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

/-- A path whose ends are those of the symbol of `h`. -/
theorem cuspIntegral_eq_sym {G : GL (Fin 2) ℚ} {h : SL(2, ℤ)}
    (h0 : G • 𝟎 = mapGL ℚ h • 𝟎) (hi : G • (∞ : OnePoint ℚ) = mapGL ℚ h • ∞) :
    cuspIntegral f (G • 𝟎) (G • ∞) = LevelN.sym f h := by
  rw [LevelN.sym, h0, hi]

/-- A path that splits into the symbols of `h₁` and `h₂`. -/
theorem cuspIntegral_eq_sym_add_sym [NeZero N] {G : GL (Fin 2) ℚ} {h₁ h₂ : SL(2, ℤ)}
    (h0 : G • 𝟎 = mapGL ℚ h₁ • 𝟎) (hm : mapGL ℚ h₁ • (∞ : OnePoint ℚ) = mapGL ℚ h₂ • 𝟎)
    (hi : G • (∞ : OnePoint ℚ) = mapGL ℚ h₂ • ∞) :
    cuspIntegral f (G • 𝟎) (G • ∞) = LevelN.sym f h₁ + LevelN.sym f h₂ := by
  rw [LevelN.sym, LevelN.sym, h0, hi, hm]
  exact (cuspIntegral_add_adjacent' (Γ := (Gamma0 N).map (mapGL ℝ)) f _ _ _).symm

/-! ### Symbols as a function on the projective line over `ℤ/N` -/

section Row

variable [Fact N.Prime]

/-- **The symbol of a point `(c : d)` of the projective line over `ℤ/N`**, `N` prime: the standard
symbol of `(1 : d/c)` if `c ≠ 0`, and `∫₀^{i∞} f` at `(0 : 1)`. -/
noncomputable def rowSym (c d : ZMod N) : ℂ :=
  if c = 0 then LevelN.sym f 1 else LevelN.sym f (rowMat ((d / c).val : ℤ))

/-- The symbol of `h` is the symbol of its bottom row. -/
theorem sym_eq_rowSym (h : SL(2, ℤ)) :
    LevelN.sym f h = rowSym f ((h 1 0 : ℤ) : ZMod N) ((h 1 1 : ℤ) : ZMod N) := by
  rw [rowSym]
  split_ifs with hc
  · exact sym_eq_one f ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  · refine sym_eq_rowMat f ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hc, sub_self]

/-- Scaling the row does not change the symbol. -/
theorem rowSym_mul (k : ZMod N) (hk : k ≠ 0) (c d : ZMod N) :
    rowSym f (k * c) (k * d) = rowSym f c d := by
  rw [rowSym, rowSym]
  by_cases hc : c = 0
  · simp [hc]
  · simp only [mul_eq_zero, hk, hc, or_self, ↓reduceIte]
    rw [mul_div_mul_left _ _ hk]

/-! ### The path of an integer matrix of determinant 2 -/

/-- The matrix `(a b; c d)` of determinant 1, as an element of `SL₂(ℤ)`. -/
def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

@[simp] theorem mkSL_zero_zero (a b c d : ℤ) (h : a * d - b * c = 1) : mkSL a b c d h 0 0 = a := rfl
@[simp] theorem mkSL_zero_one (a b c d : ℤ) (h : a * d - b * c = 1) : mkSL a b c d h 0 1 = b := rfl
@[simp] theorem mkSL_one_zero (a b c d : ℤ) (h : a * d - b * c = 1) : mkSL a b c d h 1 0 = c := rfl
@[simp] theorem mkSL_one_one (a b c d : ℤ) (h : a * d - b * c = 1) : mkSL a b c d h 1 1 = d := rfl

variable (hN2 : N ≠ 2)

include hN2

theorem two_ne_zero_zmod : (2 : ZMod N) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hN2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

/-- **First column even.** The path of `(2p′ q; 2r′ s)` is the symbol of `(p′ q; r′ s)`. -/
theorem path_of_col_one_even {G : GL (Fin 2) ℚ} {p' q r' s : ℤ} (hdet : p' * s - q * r' = 1)
    (h00 : G 0 0 = 2 * p') (h01 : G 0 1 = q) (h10 : G 1 0 = 2 * r') (h11 : G 1 1 = s) :
    cuspIntegral f (G • 𝟎) (G • ∞) = rowSym f (2 * r' : ℤ) (2 * s : ℤ) := by
  rw [cuspIntegral_eq_sym f (h := mkSL p' q r' s hdet)
      (smul_zero_eq_of_col one_ne_zero (by rw [h01, mapGL_apply, mkSL_zero_one, one_mul])
        (by rw [h11, mapGL_apply, mkSL_one_one, one_mul]))
      (smul_infty_eq_of_col two_ne_zero (by rw [h00, mapGL_apply, mkSL_zero_zero])
        (by rw [h10, mapGL_apply, mkSL_one_zero])),
    sym_eq_rowSym, mkSL_one_zero, mkSL_one_one]
  have h := rowSym_mul f (2 : ZMod N) (two_ne_zero_zmod hN2) (r' : ZMod N) (s : ZMod N)
  push_cast
  exact h.symm

/-- **Second column even.** The path of `(p 2q′; r 2s′)` is the symbol of `(p q′; r s′)`. -/
theorem path_of_col_two_even {G : GL (Fin 2) ℚ} {p q' r s' : ℤ} (hdet : p * s' - q' * r = 1)
    (h00 : G 0 0 = p) (h01 : G 0 1 = 2 * q') (h10 : G 1 0 = r) (h11 : G 1 1 = 2 * s') :
    cuspIntegral f (G • 𝟎) (G • ∞) = rowSym f (2 * r : ℤ) (2 * s' : ℤ) := by
  rw [cuspIntegral_eq_sym f (h := mkSL p q' r s' hdet)
      (smul_zero_eq_of_col two_ne_zero (by rw [h01, mapGL_apply, mkSL_zero_one])
        (by rw [h11, mapGL_apply, mkSL_one_one]))
      (smul_infty_eq_of_col one_ne_zero (by rw [h00, mapGL_apply, mkSL_zero_zero, one_mul])
        (by rw [h10, mapGL_apply, mkSL_one_zero, one_mul])),
    sym_eq_rowSym, mkSL_one_zero, mkSL_one_one]
  have h := rowSym_mul f (2 : ZMod N) (two_ne_zero_zmod hN2) (r : ZMod N) (s' : ZMod N)
  push_cast
  exact h.symm

/-- **Columns congruent and odd.** The path of `(p q; r s)` with `p + q = 2u`, `r + s = 2v` splits at
the cusp `u/v` into the symbols of `(u q; v s)` and `(p u; r v)`. -/
theorem path_of_cols_congr [NeZero N] {G : GL (Fin 2) ℚ} {p q r s u v : ℤ} (hdet : p * s - q * r = 2)
    (hu : p + q = 2 * u) (hv : r + s = 2 * v)
    (h00 : G 0 0 = p) (h01 : G 0 1 = q) (h10 : G 1 0 = r) (h11 : G 1 1 = s) :
    cuspIntegral f (G • 𝟎) (G • ∞) =
      rowSym f (2 * v : ℤ) (2 * s : ℤ) + rowSym f (2 * r : ℤ) (2 * v : ℤ) := by
  have hd1 : u * s - q * v = 1 := by
    have : 2 * (u * s - q * v) = 2 := by linear_combination hdet - s * hu + q * hv
    linarith
  have hd2 : p * v - u * r = 1 := by
    have : 2 * (p * v - u * r) = 2 := by linear_combination hdet - p * hv + r * hu
    linarith
  rw [cuspIntegral_eq_sym_add_sym f (h₁ := mkSL u q v s hd1) (h₂ := mkSL p u r v hd2)
      (smul_zero_eq_of_col one_ne_zero (by rw [h01, mapGL_apply, mkSL_zero_one, one_mul])
        (by rw [h11, mapGL_apply, mkSL_one_one, one_mul]))
      (smul_infty_eq_smul_zero_of_col one_ne_zero
        (by rw [mapGL_apply, mapGL_apply, mkSL_zero_zero, mkSL_zero_one, one_mul])
        (by rw [mapGL_apply, mapGL_apply, mkSL_one_zero, mkSL_one_one, one_mul]))
      (smul_infty_eq_of_col one_ne_zero (by rw [h00, mapGL_apply, mkSL_zero_zero, one_mul])
        (by rw [h10, mapGL_apply, mkSL_one_zero, one_mul])),
    sym_eq_rowSym, sym_eq_rowSym, mkSL_one_zero, mkSL_one_one, mkSL_one_zero, mkSL_one_one]
  have h1 := rowSym_mul f (2 : ZMod N) (two_ne_zero_zmod hN2) (v : ZMod N) (s : ZMod N)
  have h2 := rowSym_mul f (2 : ZMod N) (two_ne_zero_zmod hN2) (r : ZMod N) (v : ZMod N)
  push_cast
  rw [h1, h2]

/-! ### The three Hecke matrices at 2 -/

omit hN2 in
theorem heckeRep_two_none_coe :
    ((heckeRep 2 Option.none : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 0; 0, 1] := by
  rw [heckeRep, natDiagGL_coe 2 ![2, 1] (fun i ↦ by fin_cases i <;> simp)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

omit hN2 in
theorem heckeRep_two_some_coe (j : Fin 2) :
    ((heckeRep 2 (Option.some j) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, ((j : ℕ) : ℚ); 0, 2] := by
  rw [heckeRep, coe_upperTriRep]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

omit hN2 in
/-- The entries of `diag(2, 1)·g`. -/
theorem heckeRep_two_none_mul_apply (g : SL(2, ℤ)) :
    (heckeRep 2 Option.none * mapGL ℚ g) 0 0 = 2 * (g 0 0 : ℚ) ∧
    (heckeRep 2 Option.none * mapGL ℚ g) 0 1 = 2 * (g 0 1 : ℚ) ∧
    (heckeRep 2 Option.none * mapGL ℚ g) 1 0 = (g 1 0 : ℚ) ∧
    (heckeRep 2 Option.none * mapGL ℚ g) 1 1 = (g 1 1 : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.GeneralLinearGroup.coe_mul, heckeRep_two_none_coe, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [mapGL_apply]

omit hN2 in
/-- The entries of `(1 j; 0 2)·g`. -/
theorem heckeRep_two_some_mul_apply (j : Fin 2) (g : SL(2, ℤ)) :
    (heckeRep 2 (Option.some j) * mapGL ℚ g) 0 0 = (g 0 0 : ℚ) + ((j : ℕ) : ℚ) * g 1 0 ∧
    (heckeRep 2 (Option.some j) * mapGL ℚ g) 0 1 = (g 0 1 : ℚ) + ((j : ℕ) : ℚ) * g 1 1 ∧
    (heckeRep 2 (Option.some j) * mapGL ℚ g) 1 0 = 2 * (g 1 0 : ℚ) ∧
    (heckeRep 2 (Option.some j) * mapGL ℚ g) 1 1 = 2 * (g 1 1 : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.GeneralLinearGroup.coe_mul, heckeRep_two_some_coe, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [mapGL_apply]

variable [NeZero N]

/-- The path of `(2a 2b; c d)`, by the parity of `c` and `d`. -/
theorem path_diag {G : GL (Fin 2) ℚ} {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (h00 : G 0 0 = 2 * (a : ℚ)) (h01 : G 0 1 = 2 * (b : ℚ)) (h10 : G 1 0 = (c : ℚ))
    (h11 : G 1 1 = (d : ℚ)) :
    (c % 2 = 0 → cuspIntegral f (G • 𝟎) (G • ∞) = rowSym f (c : ZMod N) (2 * d)) ∧
    (d % 2 = 0 → cuspIntegral f (G • 𝟎) (G • ∞) = rowSym f (2 * c : ZMod N) d) ∧
    (c % 2 = 1 → d % 2 = 1 → cuspIntegral f (G • 𝟎) (G • ∞) =
      rowSym f (c + d : ZMod N) (2 * d) + rowSym f (2 * c : ZMod N) (c + d)) := by
  refine ⟨fun hc ↦ ?_, fun hd ↦ ?_, fun hc hd ↦ ?_⟩
  · obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    have h := path_of_col_one_even f hN2 (G := G) (p' := a) (q := 2 * b) (r' := c') (s := d)
      (by linear_combination hdet) h00 (by rw [h01]; push_cast; rfl) (by rw [h10]; push_cast; rfl) h11
    rw [h]
    push_cast
    rfl
  · obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    have h := path_of_col_two_even f hN2 (G := G) (p := 2 * a) (q' := b) (r := c) (s' := d')
      (by linear_combination hdet) (by rw [h00]; push_cast; rfl) h01 h10 (by rw [h11]; push_cast; rfl)
    rw [h]
    push_cast
    rfl
  · obtain ⟨v, hv⟩ : ∃ v, c + d = 2 * v := ⟨(c + d) / 2, by omega⟩
    have h := path_of_cols_congr f hN2 (G := G) (p := 2 * a) (q := 2 * b) (r := c) (s := d)
      (u := a + b) (v := v) (by linear_combination 2 * hdet) (by ring) hv
      (by rw [h00]; push_cast; rfl) (by rw [h01]; push_cast; rfl) h10 h11
    rw [h]
    have hv' : (2 : ZMod N) * (v : ZMod N) = (c : ZMod N) + d := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod N) hv.symm
    push_cast
    rw [hv']

/-- The path of `(A B; 2c 2d)`, by the parity of `A` and `B`. -/
theorem path_upper {G : GL (Fin 2) ℚ} {A B c d : ℤ} (hdet : A * d - B * c = 1)
    (h00 : G 0 0 = (A : ℚ)) (h01 : G 0 1 = (B : ℚ)) (h10 : G 1 0 = 2 * (c : ℚ))
    (h11 : G 1 1 = 2 * (d : ℚ)) :
    (A % 2 = 0 → cuspIntegral f (G • 𝟎) (G • ∞) = rowSym f (c : ZMod N) (2 * d)) ∧
    (B % 2 = 0 → cuspIntegral f (G • 𝟎) (G • ∞) = rowSym f (2 * c : ZMod N) d) ∧
    (A % 2 = 1 → B % 2 = 1 → cuspIntegral f (G • 𝟎) (G • ∞) =
      rowSym f (c + d : ZMod N) (2 * d) + rowSym f (2 * c : ZMod N) (c + d)) := by
  have h2 := two_ne_zero_zmod (N := N) hN2
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_, fun hA hB ↦ ?_⟩
  · obtain ⟨A', rfl⟩ : ∃ A', A = 2 * A' := ⟨A / 2, by omega⟩
    have h := path_of_col_one_even f hN2 (G := G) (p' := A') (q := B) (r' := c) (s := 2 * d)
      (by linear_combination hdet) (by rw [h00]; push_cast; rfl) h01 h10 (by rw [h11]; push_cast; rfl)
    rw [h]
    push_cast
    exact rowSym_mul f 2 h2 (c : ZMod N) (2 * d)
  · obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
    have h := path_of_col_two_even f hN2 (G := G) (p := A) (q' := B') (r := 2 * c) (s' := d)
      (by linear_combination hdet) h00 (by rw [h01]; push_cast; rfl) (by rw [h10]; push_cast; rfl) h11
    rw [h]
    push_cast
    exact rowSym_mul f 2 h2 (2 * c : ZMod N) d
  · obtain ⟨u, hu⟩ : ∃ u, A + B = 2 * u := ⟨(A + B) / 2, by omega⟩
    have h := path_of_cols_congr f hN2 (G := G) (p := A) (q := B) (r := 2 * c) (s := 2 * d)
      (u := u) (v := c + d) (by linear_combination 2 * hdet) hu (by ring) h00 h01
      (by rw [h10]; push_cast; rfl) (by rw [h11]; push_cast; rfl)
    rw [h]
    push_cast
    rw [rowSym_mul f 2 h2 (c + d : ZMod N) (2 * d), rowSym_mul f 2 h2 (2 * c : ZMod N) (c + d)]

/-- **`T₂` on Manin symbols.** For a weight-2 cusp form `f` on `Γ₀(N)`, `N` an odd prime, with
`T₂ f = λ f`, and `(c, d)` the bottom row of any `g ∈ SL₂(ℤ)`:
`λ·R(c : d) = R(c : 2d) + R(2c : d) + R(2c : c + d) + R(c + d : 2d)`. -/
theorem hecke_two_rowSym {ev : ℂ}
    (hT : heckeTCuspNat (N := N) 2 2 (_hn := ⟨Nat.prime_two.ne_zero⟩) (res f) = ev • res f)
    (g : SL(2, ℤ)) :
    ev * rowSym f ((g 1 0 : ℤ) : ZMod N) ((g 1 1 : ℤ) : ZMod N) =
      rowSym f ((g 1 0 : ℤ) : ZMod N) (2 * ((g 1 1 : ℤ) : ZMod N)) +
      rowSym f (2 * ((g 1 0 : ℤ) : ZMod N)) ((g 1 1 : ℤ) : ZMod N) +
      rowSym f (2 * ((g 1 0 : ℤ) : ZMod N)) (((g 1 0 : ℤ) : ZMod N) + ((g 1 1 : ℤ) : ZMod N)) +
      rowSym f (((g 1 0 : ℤ) : ZMod N) + ((g 1 1 : ℤ) : ZMod N)) (2 * ((g 1 1 : ℤ) : ZMod N)) := by
  have hpN : ¬ 2 ∣ N := fun h ↦
    hN2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h).symm
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have H := hecke_cuspIntegral f Nat.prime_two hpN hT (mapGL ℚ g • 𝟎) (mapGL ℚ g • ∞)
  rw [Fintype.sum_option, Fin.sum_univ_two] at H
  simp only [← mul_smul] at H
  have hL : cuspIntegral f (mapGL ℚ g • 𝟎) (mapGL ℚ g • ∞) =
      rowSym f ((g 1 0 : ℤ) : ZMod N) ((g 1 1 : ℤ) : ZMod N) := sym_eq_rowSym f g
  obtain ⟨n00, n01, n10, n11⟩ := heckeRep_two_none_mul_apply g
  obtain ⟨z00, z01, z10, z11⟩ := heckeRep_two_some_mul_apply 0 g
  obtain ⟨o00, o01, o10, o11⟩ := heckeRep_two_some_mul_apply 1 g
  have D := path_diag f hN2 hdet n00 n01 n10 n11
  have U0 := path_upper f hN2 (A := g 0 0) (B := g 0 1) hdet (by simpa using z00) (by simpa using z01)
    z10 z11
  have U1 := path_upper f hN2 (A := g 0 0 + g 1 0) (B := g 0 1 + g 1 1) (by linear_combination hdet)
    (by rw [o00]; push_cast; simp) (by rw [o01]; push_cast; simp) o10 o11
  have hodd : ¬ Even (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
    rw [hdet]
    decide
  rw [hL] at H
  rcases Int.emod_two_eq_zero_or_one (g 0 0) with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one (g 0 1) with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one (g 1 0) with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one (g 1 1) with hd | hd <;>
  first
  | (exfalso
     simp only [Int.even_sub, Int.even_mul] at hodd
     simp [Int.even_iff, ha, hb, hc, hd] at hodd
     done)
  | (first
      | rw [D.1 (by omega)] at H
      | rw [D.2.1 (by omega)] at H
      | rw [D.2.2 (by omega) (by omega)] at H
     first
      | rw [U0.1 (by omega)] at H
      | rw [U0.2.1 (by omega)] at H
      | rw [U0.2.2 (by omega) (by omega)] at H
     first
      | rw [U1.1 (by omega)] at H
      | rw [U1.2.1 (by omega)] at H
      | rw [U1.2.2 (by omega) (by omega)] at H
     linear_combination H)

end Row

end TauTrack.ManinSymbols
