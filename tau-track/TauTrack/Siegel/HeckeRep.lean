module

public import TauTrack.Siegel.HeckeCosets
import Mathlib.Tactic

/-!
# The left cosets of `Sp(4, ℤ)` in `O(p)`, for `p` prime

In degree two and for `p` prime, `Γ \ O(p)` has exactly `p³ + p² + p + 1` elements, the cosets of

* `rep₀`: `(p 0; 0 1)` (one);
* `rep₁ a b c`: `(1 S; 0 p)` with `S = (a b; b c)`, `0 ≤ a, b, c < p` (`p³`);
* `rep₂ a`: `(A B; 0 D)` with `A = diag(1, p)`, `B = diag(a, 0)`, `D = diag(p, 1)`, `0 ≤ a < p`
  (`p`);
* `rep₃ b a`: `(A B; 0 D)` with `A = (p 0; −b 1)`, `B = diag(0, a)`, `D = (1 b; 0 p)`,
  `0 ≤ a, b < p` (`p²`).

`heckeRepEquiv : HeckeRep p ≃ HeckeQuot (Fin 2) p` is this statement. (The list agrees, up to the
choice of representatives in the third family, with Colman, Ghitza, Ryan, arXiv:1806.01612,
Proposition 8.)

## Proof

Both directions use the criterion of `HeckeCosets.lean`: `(A B; 0 D)` and `(A' B'; 0 D')` are in
the same coset if and only if `A' Dᵀ`, `D' Aᵀ` and `B' Aᵀ − A' Bᵀ` vanish modulo `p`.

*Distinct.* For two different representatives one entry of these matrices is `1`, or a difference
of two parameters.

*Exhaustive.* Every coset has a triangular element `(A B; 0 D)`, with `A Dᵀ = p` and `A Bᵀ`
symmetric. Reduce `A` modulo `p`:

* `A ≡ 0`: the coset of `rep₀`;
* `det A ≢ 0`: then `D ≡ 0`, and the coset is that of `rep₁` with `S ≡ A⁻¹ B`, which is symmetric;
* second column of `A` is `≡ 0` but `A ≢ 0`: then the first column of `D` is `≡ 0`, the first
  column of `B` is `≡ a ·` (first column of `A`) for one `a`, and the coset is that of `rep₂ a`;
* second column `≢ 0` and `det A ≡ 0`: then the first column of `A` is `≡ −b ·` (second column)
  for one `b`, and the coset is that of `rep₃ b a` for one `a`.

In geometric terms (`HeckeLagrangian.lean`): the row space of `γ` modulo `p` depends only on the
coset, determines it, and is its own orthogonal complement, so the cosets inject into the
Lagrangian planes of `𝔽_p⁴`, of which there are `(p + 1)(p² + 1) = p³ + p² + p + 1` (this count
of planes is not formalised).

Batch S18(b) (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `diag(p, p, 1, 1)`. -/
def rep₀ (p : ℕ) : Sim (Fin 2) p :=
  Sim.tri !![(p : ℤ), 0; 0, p] !![0, 0; 0, 0] !![1, 0; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `(1 S; 0 p)` with `S = (a b; b c)`. -/
def rep₁ (p : ℕ) (a b c : ℤ) : Sim (Fin 2) p :=
  Sim.tri !![1, 0; 0, 1] !![a, b; b, c] !![(p : ℤ), 0; 0, p]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `(A B; 0 D)` with `A = diag(1, p)`, `B = diag(a, 0)`, `D = diag(p, 1)`. -/
def rep₂ (p : ℕ) (a : ℤ) : Sim (Fin 2) p :=
  Sim.tri !![1, 0; 0, (p : ℤ)] !![a, 0; 0, 0] !![(p : ℤ), 0; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `(A B; 0 D)` with `A = (p 0; −b 1)`, `B = diag(0, a)`, `D = (1 b; 0 p)`. -/
def rep₃ (p : ℕ) (b a : ℤ) : Sim (Fin 2) p :=
  Sim.tri !![(p : ℤ), 0; -b, 1] !![0, 0; 0, a] !![1, b; 0, (p : ℤ)]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The index set of the representatives: `1 + p³ + p + p²` elements. -/
abbrev HeckeRep (p : ℕ) : Type := Unit ⊕ (Fin p × Fin p × Fin p) ⊕ Fin p ⊕ (Fin p × Fin p)

/-- The representatives. -/
def heckeRep (p : ℕ) : HeckeRep p → Sim (Fin 2) p
  | Sum.inl _ => rep₀ p
  | Sum.inr (Sum.inl (a, b, c)) => rep₁ p a b c
  | Sum.inr (Sum.inr (Sum.inl a)) => rep₂ p a
  | Sum.inr (Sum.inr (Sum.inr (b, a))) => rep₃ p b a

theorem fin_eq_of_dvd_sub {p : ℕ} {a a' : Fin p} (h : (p : ℤ) ∣ ((a' : ℕ) : ℤ) - ((a : ℕ) : ℤ)) :
    a = a' := by
  have h1 : |((a' : ℕ) : ℤ) - ((a : ℕ) : ℤ)| < (p : ℤ) := by
    have := a.2
    have := a'.2
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h h1
  exact Fin.ext (by omega)

theorem mk_heckeRep_injective {p : ℕ} [NeZero p] (hp : p.Prime) :
    Function.Injective fun x : HeckeRep p => Sim.mk (heckeRep p x) := by
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h
    have h' : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h
    exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h'))
  have key : ∀ x y : HeckeRep p, Sim.mk (heckeRep p x) = Sim.mk (heckeRep p y) → x = y := by
    rintro (_ | ⟨a, b, c⟩ | a | ⟨b, a⟩) (_ | ⟨a', b', c'⟩ | a' | ⟨b', a'⟩) h
    · rfl
    all_goals
      obtain ⟨c1, c2, c3⟩ := (Sim.mk_eq_mk_iff_of_blocks _ _ rfl rfl).mp h
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 0 0) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 0 0) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 1 1) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c2 0 0) hp1
    · have e1 := c3 0 0
      have e2 := c3 0 1
      have e3 := c3 1 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, Function.swap] at e1 e2 e3
      rw [fin_eq_of_dvd_sub e1, fin_eq_of_dvd_sub e2, fin_eq_of_dvd_sub e3]
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c2 1 1) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c2 0 0) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c2 0 0) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 1 1) hp1
    · have e1 := c3 0 0
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, Function.swap] at e1
      rw [fin_eq_of_dvd_sub e1]
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 1 1) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c2 1 1) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 0 0) hp1
    · exact absurd (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using c1 0 0) hp1
    · have e1 := c1 1 0
      have e2 := c3 1 1
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, Function.swap] at e1 e2
      have hb : b = b' := (fin_eq_of_dvd_sub (by rw [sub_eq_neg_add]; exact e1)).symm
      rw [hb, fin_eq_of_dvd_sub e2]
  exact fun x y h => key x y h

theorem exists_mul_of_cross {K : Type*} [Field K] {x y v w : K} (h : ¬ (x = 0 ∧ y = 0))
    (hc : x * w = v * y) : ∃ u, v = u * x ∧ w = u * y := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => h ⟨hx, hy⟩
    refine ⟨w / y, ?_, by field_simp⟩
    have h0 : v * y = 0 := by rw [← hc, hx, zero_mul]
    rcases mul_eq_zero.mp h0 with h' | h'
    · rw [h', hx, mul_zero]
    · exact absurd h' hy
  · refine ⟨v / x, by field_simp, ?_⟩
    field_simp
    linear_combination hc

theorem eq_zero_of_pair {K : Type*} [Field K] {x y z : K} (h : ¬ (x = 0 ∧ y = 0))
    (h1 : x * z = 0) (h2 : y * z = 0) : z = 0 := by
  by_contra hz
  exact h ⟨(mul_eq_zero.mp h1).resolve_right hz, (mul_eq_zero.mp h2).resolve_right hz⟩

/-- **Every coset of `Sp(4, ℤ)` in `O(p)` is the coset of one of the representatives.** -/
theorem exists_heckeRep {p : ℕ} [NeZero p] (hp : p.Prime) (q : HeckeQuot (Fin 2) p) :
    ∃ x : HeckeRep p, Sim.mk (heckeRep p x) = q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, B, D, h1, h2, rfl⟩ := Sim.exists_tri q
  have hdvd : ∀ x : ℤ, ((x : ℤ) : ZMod p) = 0 → (p : ℤ) ∣ x := fun x hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  have E1 : A 0 0 * D 0 0 + A 0 1 * D 0 1 = p := by
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have E2 : A 0 0 * D 1 0 + A 0 1 * D 1 1 = 0 := by
    have := congrFun (congrFun h1 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have E3 : A 1 0 * D 0 0 + A 1 1 * D 0 1 = 0 := by
    have := congrFun (congrFun h1 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have E4 : A 1 0 * D 1 0 + A 1 1 * D 1 1 = p := by
    have := congrFun (congrFun h1 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have E5 : A 0 0 * B 1 0 + A 0 1 * B 1 1 = B 0 0 * A 1 0 + B 0 1 * A 1 1 := by
    have := congrFun (congrFun h2 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have e1 : (A 0 0 : ZMod p) * D 0 0 + A 0 1 * D 0 1 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) E1
    simpa using this
  have e2 : (A 0 0 : ZMod p) * D 1 0 + A 0 1 * D 1 1 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) E2
    simpa using this
  have e3 : (A 1 0 : ZMod p) * D 0 0 + A 1 1 * D 0 1 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) E3
    simpa using this
  have e4 : (A 1 0 : ZMod p) * D 1 0 + A 1 1 * D 1 1 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) E4
    simpa using this
  have e5 : (A 0 0 : ZMod p) * B 1 0 + A 0 1 * B 1 1 = B 0 0 * A 1 0 + B 0 1 * A 1 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) E5
    simpa using this
  by_cases hc2 : (A 0 1 : ZMod p) = 0 ∧ (A 1 1 : ZMod p) = 0
  · obtain ⟨h01, h11⟩ := hc2
    rw [h01, zero_mul, add_zero] at e1 e2
    rw [h11, zero_mul, add_zero] at e3 e4
    rw [h01, h11, zero_mul, add_zero, mul_zero, add_zero] at e5
    by_cases hc1 : (A 0 0 : ZMod p) = 0 ∧ (A 1 0 : ZMod p) = 0
    · -- `A ≡ 0`
      obtain ⟨h00, h10⟩ := hc1
      refine ⟨Sum.inl (), (Sim.mk_eq_mk_iff_of_blocks _ _ rfl rfl).mpr ⟨?_, ?_, ?_⟩⟩
      all_goals
        intro i j
        apply hdvd
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]
    · -- second column of `A` vanishes, `A ≢ 0`
      have hd00 : (D 0 0 : ZMod p) = 0 := eq_zero_of_pair hc1 e1 e3
      have hd10 : (D 1 0 : ZMod p) = 0 := eq_zero_of_pair hc1 e2 e4
      obtain ⟨s, hs0, hs1⟩ := exists_mul_of_cross hc1 e5
      refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨s.val, ZMod.val_lt s⟩)),
        (Sim.mk_eq_mk_iff_of_blocks _ _ rfl rfl).mpr ⟨?_, ?_, ?_⟩⟩
      all_goals
        intro i j
        apply hdvd
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01, h11, hd00,
            hd10, hs0, hs1]
      all_goals ring
  · by_cases hdet : (A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0 = 0
    · -- second column of `A` does not vanish, `det A ≡ 0`
      have hcross : (A 0 1 : ZMod p) * (-(A 1 0 : ZMod p)) = (-(A 0 0 : ZMod p)) * A 1 1 := by
        linear_combination hdet
      obtain ⟨t, ht0, ht1⟩ := exists_mul_of_cross hc2 hcross
      have ha00 : (A 0 0 : ZMod p) = -(t * A 0 1) := by linear_combination (-1 : ZMod p) * ht0
      have ha10 : (A 1 0 : ZMod p) = -(t * A 1 1) := by linear_combination (-1 : ZMod p) * ht1
      have hd01 : (D 0 1 : ZMod p) = t * D 0 0 := by
        have := eq_zero_of_pair hc2 (z := (D 0 1 : ZMod p) - t * D 0 0)
          (by linear_combination e1 + (D 0 0 : ZMod p) * ht0)
          (by linear_combination e3 + (D 0 0 : ZMod p) * ht1)
        linear_combination this
      have hd11 : (D 1 1 : ZMod p) = t * D 1 0 := by
        have := eq_zero_of_pair hc2 (z := (D 1 1 : ZMod p) - t * D 1 0)
          (by linear_combination e2 + (D 1 0 : ZMod p) * ht0)
          (by linear_combination e4 + (D 1 0 : ZMod p) * ht1)
        linear_combination this
      have hcross' : (A 0 1 : ZMod p) * ((B 1 1 : ZMod p) - t * B 1 0) =
          ((B 0 1 : ZMod p) - t * B 0 0) * A 1 1 := by
        linear_combination e5 - (B 0 0 : ZMod p) * ht1 + (B 1 0 : ZMod p) * ht0
      obtain ⟨u, hu0, hu1⟩ := exists_mul_of_cross hc2 hcross'
      have hb01 : (B 0 1 : ZMod p) = t * B 0 0 + u * A 0 1 := by linear_combination hu0
      have hb11 : (B 1 1 : ZMod p) = t * B 1 0 + u * A 1 1 := by linear_combination hu1
      refine ⟨Sum.inr (Sum.inr (Sum.inr (⟨t.val, ZMod.val_lt t⟩, ⟨u.val, ZMod.val_lt u⟩))),
        (Sim.mk_eq_mk_iff_of_blocks _ _ rfl rfl).mpr ⟨?_, ?_, ?_⟩⟩
      all_goals
        intro i j
        apply hdvd
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha00, ha10, hd01,
            hd11, hb01, hb11]
      all_goals ring
    · -- `det A ≢ 0`
      have hδ : (A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0 ≠ 0 := hdet
      have hd00 : (D 0 0 : ZMod p) = 0 := by
        have : ((A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0) * D 0 0 = 0 := by
          linear_combination (A 1 1 : ZMod p) * e1 - (A 0 1 : ZMod p) * e3
        exact (mul_eq_zero.mp this).resolve_left hδ
      have hd01 : (D 0 1 : ZMod p) = 0 := by
        have : ((A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0) * D 0 1 = 0 := by
          linear_combination (A 0 0 : ZMod p) * e3 - (A 1 0 : ZMod p) * e1
        exact (mul_eq_zero.mp this).resolve_left hδ
      have hd10 : (D 1 0 : ZMod p) = 0 := by
        have : ((A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0) * D 1 0 = 0 := by
          linear_combination (A 1 1 : ZMod p) * e2 - (A 0 1 : ZMod p) * e4
        exact (mul_eq_zero.mp this).resolve_left hδ
      have hd11 : (D 1 1 : ZMod p) = 0 := by
        have : ((A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0) * D 1 1 = 0 := by
          linear_combination (A 0 0 : ZMod p) * e4 - (A 1 0 : ZMod p) * e2
        exact (mul_eq_zero.mp this).resolve_left hδ
      obtain ⟨sa, sb, sc, f00, f01, f10, f11⟩ : ∃ sa sb sc : ZMod p,
          (B 0 0 : ZMod p) = A 0 0 * sa + A 0 1 * sb ∧ (B 0 1 : ZMod p) = A 0 0 * sb + A 0 1 * sc ∧
          (B 1 0 : ZMod p) = A 1 0 * sa + A 1 1 * sb ∧
          (B 1 1 : ZMod p) = A 1 0 * sb + A 1 1 * sc := by
        obtain ⟨δi, hδi⟩ : ∃ δi : ZMod p,
            ((A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0) * δi = 1 := ⟨_, mul_inv_cancel₀ hδ⟩
        refine ⟨((A 1 1 : ZMod p) * B 0 0 - A 0 1 * B 1 0) * δi,
          ((A 1 1 : ZMod p) * B 0 1 - A 0 1 * B 1 1) * δi,
          ((A 0 0 : ZMod p) * B 1 1 - A 1 0 * B 0 1) * δi, ?_, ?_, ?_, ?_⟩
        · linear_combination (-(B 0 0 : ZMod p)) * hδi + δi * (A 0 1 : ZMod p) * e5
        · linear_combination (-(B 0 1 : ZMod p)) * hδi
        · linear_combination (-(B 1 0 : ZMod p)) * hδi + δi * (A 1 1 : ZMod p) * e5
        · linear_combination (-(B 1 1 : ZMod p)) * hδi
      refine ⟨Sum.inr (Sum.inl (⟨sa.val, ZMod.val_lt sa⟩, ⟨sb.val, ZMod.val_lt sb⟩,
        ⟨sc.val, ZMod.val_lt sc⟩)), (Sim.mk_eq_mk_iff_of_blocks _ _ rfl rfl).mpr ⟨?_, ?_, ?_⟩⟩
      all_goals
        intro i j
        apply hdvd
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hd00, hd01, hd10,
            hd11, f00, f01, f10, f11]

/-- **The left cosets of `Sp(4, ℤ)` in `O(p)`, `p` prime, are those of the `p³ + p² + p + 1`
representatives.** -/
noncomputable def heckeRepEquiv {p : ℕ} [NeZero p] (hp : p.Prime) :
    HeckeRep p ≃ HeckeQuot (Fin 2) p :=
  Equiv.ofBijective (fun x => Sim.mk (heckeRep p x)) ⟨mk_heckeRep_injective hp, exists_heckeRep hp⟩

/-- `Sp(4, ℤ) \ O(p)` has `p³ + p² + p + 1` elements: the degree of `T(p)`. -/
theorem card_heckeQuot {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (HeckeQuot (Fin 2) p) = p ^ 3 + p ^ 2 + p + 1 := by
  rw [← Fintype.card_congr (heckeRepEquiv hp)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- The Hecke sum over `O(p)`, written with the representatives. -/
theorem heckeSum_eq_sum_rep {p : ℕ} [NeZero p] (hp : p.Prime) {k : ℤ}
    (F : SiegelModularForm (Fin 2) k) (Z : SiegelUpperHalfSpace (Fin 2)) :
    heckeSum p F Z = heckeTerm F (Sim.mk (rep₀ p)) Z +
      (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, heckeTerm F (Sim.mk (rep₁ p a b c)) Z) +
      (∑ a : Fin p, heckeTerm F (Sim.mk (rep₂ p a)) Z) +
      ∑ b : Fin p, ∑ a : Fin p, heckeTerm F (Sim.mk (rep₃ p b a)) Z := by
  rw [heckeSum_apply, ← (heckeRepEquiv hp).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, heckeRepEquiv, Equiv.ofBijective_apply,
    heckeRep, Finset.univ_unique, Finset.sum_singleton]
  ring

end TauTrack.Siegel
