module

public import TauTrack.Siegel.PlusSpaceLevelImage
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Fundamental-Discriminant Characters and Their Exact Quadratic Gauss Sums

Standalone character and Gauss-sum foundation for quadratic twists `f ⊗ χ_D` across all
fundamental discriminants `D`:

* `chiD hD`: Tau Ceti's primitive quadratic Kronecker Dirichlet character
  `fundamentalDiscriminantCharCast ℂ D hD : DirichletCharacter ℂ D.natAbs`, together with root-number
  evaluations at `-2` (`chiD_neg_two`, `chiD_neg_two_of_neg`), `isFundamentalDiscr_neg`, and finite
  character-sum helpers (`sum_mulChar_eq_sum_units`, `apply_mul_self_of_isQuadratic`).
* `gaussSum_chiD_all` and `gaussSum_chiD`: Gauss's exact sign evaluation
  `gaussSum (chiD hD) ZMod.stdAddChar = (if D < 0 then I else 1) * √|D|` for every fundamental
  discriminant `D` (in particular `√|D| * I` whenever `D < 0`), proved by prime-discriminant
  factorization (`Int.IsFundamentalDiscr.exists_finset_primeDiscriminant`), Chinese Remainder
  Theorem multiplicativity with Kronecker quadratic reciprocity, finite evaluations at
  `P ∈ {-4, 8, -8}`, and odd-prime evaluation from `Siegel.PlusSpace.gauss4N_one`.
-/

@[expose] public section

open Complex TauCeti TauCeti.Multiquadratic
open scoped Real

namespace TauTrack.GrossZagier.QuadraticTwistChar

/-! ## Generic multiplicative character helpers on `ZMod r` -/

section Units

variable {r : ℕ}

/-- A sum against a multiplicative character only sees the units. -/
theorem sum_mulChar_eq_sum_units [NeZero r] (χ : MulChar (ZMod r) ℂ) (G : ZMod r → ℂ) :
    ∑ a, χ a * G a = ∑ u : (ZMod r)ˣ, χ u * G u := by
  classical
  have hsub : Finset.univ.map ⟨((↑) : (ZMod r)ˣ → ZMod r), Units.val_injective⟩ ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (f := fun a ↦ χ a * G a) ?_, Finset.sum_map]
  · rfl
  · intro a _ ha
    have hna : ¬ IsUnit a := fun h ↦ ha (Finset.mem_map.mpr ⟨h.unit, Finset.mem_univ _, rfl⟩)
    rw [MulChar.map_nonunit χ hna, zero_mul]

/-- A quadratic character takes values `±1` on units, so `χ u * χ u = 1`. -/
theorem apply_mul_self_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    (u : (ZMod r)ˣ) : χ u * χ u = 1 := by
  have h1 : χ u * χ ↑u⁻¹ = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rcases hχ u with h | h | h
  · rw [h, zero_mul] at h1
    exact absurd h1 zero_ne_one
  · rw [h, one_mul]
  · rw [h]
    norm_num

end Units

/-! ## Fundamental-discriminant Kronecker character `chiD` -/

/-- The Kronecker character `χ_D = (D/·)` of a fundamental discriminant, with complex values, at
level `|D|` (Tau Ceti's `fundamentalDiscriminantCharCast`). -/
noncomputable abbrev chiD {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    DirichletCharacter ℂ D.natAbs :=
  fundamentalDiscriminantCharCast ℂ D hD

/-- `χ_D(−2) = sign(D) · χ₈(D)`. -/
theorem chiD_neg_two {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    chiD hD (-2) = (D.sign : ℂ) * (ZMod.χ₈ (D : ZMod 8) : ℂ) := by
  rw [show (-2 : ZMod D.natAbs) = (-1) * 2 by ring, map_mul]
  simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
    fundamentalDiscriminantChar_two]

theorem coprime_two_natAbs {D : ℤ} (hodd : Odd D) : Nat.Coprime 2 D.natAbs :=
  (Nat.coprime_two_left).mpr (Int.natAbs_odd.mpr hodd)

/-- For `D = −t`, `t ≡ 3 (mod 4)`: `χ_D(−2)` is `+1` if `t ≡ 3 (mod 8)` and `−1` if
`t ≡ 7 (mod 8)`. -/
theorem chiD_neg_two_of_neg {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) (ht : t % 4 = 3) :
    chiD hD (-2) = if t % 8 = 7 then -1 else 1 := by
  rw [chiD_neg_two]
  have hsign : (-(t : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  have h8 := ZMod.χ₈_int_eq_if_mod_eight (-(t : ℤ))
  push_cast at h8 ⊢
  rw [hsign, h8]
  split_ifs <;> first | omega | norm_num

/-- `−t` is a fundamental discriminant for squarefree `t ≡ 3 (mod 4)`. -/
theorem isFundamentalDiscr_neg {t : ℕ} (ht : t % 4 = 3) (hsq : Squarefree t) :
    Int.IsFundamentalDiscr (-(t : ℤ)) :=
  Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inl ⟨by omega, (Int.squarefree_natCast.mpr hsq).neg⟩)

/-! ## Additive character `e(n / m)` and odd-prime Gauss sum via `gauss4N_one` -/

private noncomputable def eRat (m : ℕ) (n : ℤ) : ℂ :=
  cexp (2 * π * I * (n : ℂ) / m)

private theorem eRat_zero (m : ℕ) : eRat m 0 = 1 := by
  simp [eRat]

private theorem eRat_add (m : ℕ) (a b : ℤ) : eRat m (a + b) = eRat m a * eRat m b := by
  unfold eRat
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eRat_mul_self {m : ℕ} (hm : m ≠ 0) (k : ℤ) : eRat m (m * k) = 1 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold eRat
  have h : 2 * π * I * (((m : ℤ) * k : ℤ) : ℂ) / m = (k : ℂ) * (2 * π * I) := by
    push_cast
    field_simp [hmC]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem eRat_add_mul {m : ℕ} (hm : m ≠ 0) (a k : ℤ) : eRat m (a + m * k) = eRat m a := by
  rw [eRat_add, eRat_mul_self hm, mul_one]

private theorem eRat_congr {m : ℕ} (hm : m ≠ 0) {a b : ℤ} (h : (a : ZMod m) = (b : ZMod m)) :
    eRat m a = eRat m b := by
  have hd : (m : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp h.symm
  obtain ⟨k, hk⟩ := hd
  have hab : a = b + m * k := by linarith
  rw [hab, eRat_add_mul hm]

private theorem eRat_eq_one_iff {m : ℕ} (hm : 0 < m) (a : ℤ) : eRat m a = 1 ↔ (m : ℤ) ∣ a := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold eRat
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (a : ℂ) / m = k := by
      have h2pi : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      apply mul_left_cancel₀ h2pi
      calc 2 * π * I * ((a : ℂ) / m) = 2 * π * I * a / m := by ring
        _ = k * (2 * π * I) := hk
        _ = 2 * π * I * k := by ring
    have h2 : (a : ℂ) = (m : ℂ) * k := by
      have := congrArg (· * (m : ℂ)) h1
      simpa [div_mul_cancel₀ _ hmC, mul_comm] using this
    exact ⟨k, by exact_mod_cast h2⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp [hmC]

private theorem sum_eRat_zmod {m : ℕ} [NeZero m] (a : ℤ) :
    ∑ x : ZMod m, eRat m (a * x.val) = if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hd : (m : ℤ) ∣ a
  · simp only [hd, ↓reduceIte]
    have hterm : ∀ x : ZMod m, eRat m (a * x.val) = 1 := fun x ↦ by
      obtain ⟨k, rfl⟩ := hd
      rw [mul_assoc]
      exact eRat_mul_self hm.ne' _
    simp_rw [hterm]
    simp
  · simp only [hd, ↓reduceIte]
    have hne : eRat m a ≠ 1 := (eRat_eq_one_iff hm a).not.mpr hd
    have hshift : eRat m a * ∑ x : ZMod m, eRat m (a * x.val) =
        ∑ x : ZMod m, eRat m (a * x.val) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        (Equiv.sum_comp (Equiv.addLeft (1 : ZMod m))
          (fun x : ZMod m ↦ eRat m (a * x.val)))
      rw [← eRat_add]
      refine eRat_congr hm.ne' ?_
      change ((a + a * (x.val : ℤ) : ℤ) : ZMod m) = ((a * ((1 + x).val : ℤ) : ℤ) : ZMod m)
      push_cast
      simp [mul_add]
    have h0 : (eRat m a - 1) * ∑ x : ZMod m, eRat m (a * x.val) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- Coprime linear bijection `ZMod m × ZMod n ≃ ZMod (m * n)`, `(x, y) ↦ n * x + m * y`. -/
private noncomputable def zmodCoprimeEquiv {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) : ZMod m × ZMod n ≃ ZMod (m * n) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  refine Equiv.ofBijective
    (fun q : ZMod m × ZMod n ↦ ((n : ZMod (m * n)) * q.1.val + (m : ZMod (m * n)) * q.2.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩)
  intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  have hd : ((m * n : ℕ) : ℤ) ∣
      ((n : ℤ) * x1.val + (m : ℤ) * y1.val) - ((n : ℤ) * x2.val + (m : ℤ) * y2.val) := by
    have h' : (((n : ℤ) * x1.val + (m : ℤ) * y1.val : ℤ) : ZMod (m * n)) =
        (((n : ℤ) * x2.val + (m : ℤ) * y2.val : ℤ) : ZMod (m * n)) := by
      simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (m * n)).mp h'.symm
  obtain ⟨k, hk⟩ := hd
  have hx : x1 = x2 := by
    have hmx : (m : ℤ) ∣ (n : ℤ) * ((x1.val : ℤ) - x2.val) :=
      ⟨(n : ℤ) * k - ((y1.val : ℤ) - y2.val), by push_cast at hk; linarith⟩
    have hcopZ : IsCoprime (m : ℤ) n := by exact_mod_cast hcop.isCoprime
    obtain ⟨r, hr⟩ := hcopZ.dvd_of_dvd_mul_left hmx
    have hlt1 := ZMod.val_lt x1
    have hlt2 := ZMod.val_lt x2
    have h0 : (x1.val : ℤ) - x2.val = 0 := by
      rcases lt_trichotomy r 0 with hneg | rfl | hpos <;> nlinarith
    exact ZMod.val_injective m (by omega)
  have hy : y1 = y2 := by
    have hny : (n : ℤ) ∣ (m : ℤ) * ((y1.val : ℤ) - y2.val) :=
      ⟨(m : ℤ) * k - ((x1.val : ℤ) - x2.val), by push_cast at hk; linarith⟩
    have hcopZ : IsCoprime (n : ℤ) m := by exact_mod_cast hcop.symm.isCoprime
    obtain ⟨r, hr⟩ := hcopZ.dvd_of_dvd_mul_left hny
    have hlt1 := ZMod.val_lt y1
    have hlt2 := ZMod.val_lt y2
    have h0 : (y1.val : ℤ) - y2.val = 0 := by
      rcases lt_trichotomy r 0 with hneg | rfl | hpos <;> nlinarith
    exact ZMod.val_injective n (by omega)
  exact Prod.ext hx hy

private theorem cexp_pi_mul_odd_div_two (p : ℕ) (hodd : Odd p) :
    cexp (2 * π * I * (p : ℂ) / 4) = if p % 4 = 1 then I else -I := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  rcases hp4 with h1 | h3
  · simp only [h1, ↓reduceIte]
    have hdiv : (p : ℂ) = 4 * ((p / 4 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : p = 4 * (p / 4) + 1)
    rw [hdiv, show 2 * π * I * (4 * ((p / 4 : ℕ) : ℂ) + 1) / 4 =
        ((p / 4 : ℕ) : ℂ) * (2 * π * I) + π / 2 * I by ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_div_two_mul_I]
  · simp only [show p % 4 ≠ 1 by omega, ↓reduceIte]
    have hdiv : (p : ℂ) = 4 * ((p / 4 : ℕ) : ℂ) + 3 := by
      exact_mod_cast (by omega : p = 4 * (p / 4) + 3)
    rw [hdiv, show 2 * π * I * (4 * ((p / 4 : ℕ) : ℂ) + 3) / 4 =
        ((p / 4 + 1 : ℕ) : ℂ) * (2 * π * I) + -(π / 2) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      show -(π / 2 : ℂ) * I = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]

private theorem sum_eRat_sq_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∑ y : ZMod n, eRat n ((y.val : ℤ) ^ 2) =
      (if n % 4 = 1 then (1 : ℂ) else I) * (Real.sqrt n : ℂ) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hcop : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hodd
  have hG : ∑ μ : ZMod (2 * n), cexp (2 * π * I * ((μ.val : ℂ) ^ 2 / (4 * n))) =
      (1 + I) * (Real.sqrt n : ℂ) := by
    rw [← TauTrack.Siegel.PlusSpace.gauss4N_one (N := n)]
    unfold TauTrack.Siegel.PlusSpace.gauss4N TauTrack.Siegel.PlusSpace.phase4N
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    push_cast
    ring
  let eqv : ZMod 2 × ZMod n ≃ ZMod (2 * n) := zmodCoprimeEquiv hcop
  have hbij : ∑ μ : ZMod (2 * n), cexp (2 * π * I * ((μ.val : ℂ) ^ 2 / (4 * n))) =
      ∑ q : ZMod 2 × ZMod n, cexp (2 * π * I * (((eqv q).val : ℂ) ^ 2 / (4 * n))) :=
    (Equiv.sum_comp eqv _).symm
  have hterm : ∀ q : ZMod 2 × ZMod n,
      cexp (2 * π * I * (((eqv q).val : ℂ) ^ 2 / (4 * n))) =
        cexp (2 * π * I * ((n : ℂ) * (q.1.val : ℂ) ^ 2) / 4) * eRat n ((q.2.val : ℤ) ^ 2) := by
    intro ⟨e, y⟩
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    set m : ℕ := (eqv (e, y)).val
    have hm : (m : ZMod (2 * n)) = ((n : ZMod (2 * n)) * e.val + 2 * y.val : ZMod (2 * n)) := by
      simp [m, eqv, zmodCoprimeEquiv]
    have hd : (2 * n : ℤ) ∣ (m : ℤ) - (2 * y.val + n * e.val) := by
      have h' : ((m : ℤ) : ZMod (2 * n)) =
          ((2 * (y.val : ℤ) + n * e.val : ℤ) : ZMod (2 * n)) := by
        rw [show ((2 * (y.val : ℤ) + n * e.val : ℤ) : ZMod (2 * n)) =
          (n : ZMod (2 * n)) * e.val + 2 * y.val by push_cast; ring]
        simpa [Int.cast_natCast] using hm
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * n)).mp h'.symm
    obtain ⟨k, hk⟩ := hd
    have hsq : (m : ℤ) ^ 2 = (2 * (y.val : ℤ) + n * e.val) ^ 2 +
        4 * (n : ℤ) * (k * (2 * y.val + n * e.val + n * k)) := by
      have hm_eq : (m : ℤ) = (2 * y.val + n * e.val) + 2 * n * k := by linarith
      rw [hm_eq]
      ring
    have hexp : 2 * π * I * ((m : ℂ) ^ 2 / (4 * n)) =
        2 * π * I * ((n : ℂ) * (e.val : ℂ) ^ 2) / 4 +
        2 * π * I * (((y.val : ℤ) ^ 2 : ℤ) : ℂ) / n +
        ((k * (2 * y.val + n * e.val + n * k) + (y.val : ℤ) * e.val : ℤ) : ℂ) *
          (2 * π * I) := by
      have hsqC : ((m : ℂ) ^ 2) = (2 * (y.val : ℂ) + n * e.val) ^ 2 +
          4 * (n : ℂ) * ((k : ℂ) * (2 * y.val + n * e.val + n * k)) := by
        exact_mod_cast hsq
      rw [hsqC]
      push_cast
      field_simp [hnC]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, eRat]
  rw [hbij] at hG
  simp_rw [hterm] at hG
  rw [Fintype.sum_prod_type] at hG
  dsimp only at hG
  simp_rw [← Finset.mul_sum] at hG
  rw [← Finset.sum_mul] at hG
  have hesum : ∑ e : ZMod 2, cexp (2 * π * I * ((n : ℂ) * (e.val : ℂ) ^ 2) / 4) =
      1 + if n % 4 = 1 then I else -I := by
    change ∑ e : Fin 2, cexp (2 * π * I * ((n : ℂ) * (e.val : ℂ) ^ 2) / 4) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div,
      Complex.exp_zero, Fin.val_one, Nat.cast_one, one_pow, mul_one]
    rw [cexp_pi_mul_odd_div_two n hodd]
  rw [hesum] at hG
  by_cases h1 : n % 4 = 1
  · simp only [h1, ↓reduceIte] at hG ⊢
    have hne : (1 + I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      norm_num at this
    exact mul_left_cancel₀ hne (by linear_combination hG)
  · simp only [h1, ↓reduceIte] at hG ⊢
    have hne : (1 - I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      norm_num at this
    have h1I : (1 + I : ℂ) = (1 - I) * I := by linear_combination I_sq
    rw [← sub_eq_add_neg, h1I] at hG
    exact mul_left_cancel₀ hne (by linear_combination hG)

private theorem card_sq_eq_zmod_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x).card : ℂ) =
      1 + (jacobiSym x.val p : ℂ) := by
  have hp_prime : p.Prime := Fact.out
  rw [(jacobiSym.legendreSym.to_jacobiSym p x.val).symm]
  by_cases hx0 : x = 0
  · subst hx0
    have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (0 : ZMod p)) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton]
    simp [legendreSym.at_zero]
  · have hx_cast : ((x.val : ℤ) : ZMod p) = x := by simp
    by_cases hsq : IsSquare x
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by rintro rfl; exact hx0 (by simpa using hr)
      have hrne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        have h20 : (2 : ZMod p) ≠ 0 := fun h2 ↦
          hp ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)))
        exact (mul_eq_zero.mp h2r).elim h20 hr0
      have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hrne,
        (legendreSym.eq_one_iff p (by rwa [hx_cast])).mpr (by rw [hx_cast]; exact ⟨r, hr⟩)]
      norm_num
    · have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, Finset.card_empty, (legendreSym.eq_neg_one_iff p).mpr (by rwa [hx_cast])]
      norm_num

private theorem quadGaussP_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∑ x : ZMod p, (jacobiSym x.val p : ℂ) * eRat p x.val) =
      (if p % 4 = 1 then (1 : ℂ) else I) * (Real.sqrt p : ℂ) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have h1 : ∑ y : ZMod p, eRat p ((y.val : ℤ) ^ 2) =
      ∑ x : ZMod p, (1 + (jacobiSym x.val p : ℂ)) * eRat p x.val := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod p))) (t := (Finset.univ : Finset (ZMod p)))
      (g := fun y : ZMod p ↦ y ^ 2) (f := fun y : ZMod p ↦ eRat p ((y.val : ℤ) ^ 2))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = x),
        eRat p ((y.val : ℤ) ^ 2) = eRat p x.val := fun y hy ↦
      eRat_congr hp_prime.ne_zero (by simpa using (Finset.mem_filter.mp hy).2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_sq_eq_zmod_prime hp x]
  have h0 : ∑ x : ZMod p, eRat p x.val = 0 := by
    have h := sum_eRat_zmod (m := p) 1
    simp only [one_mul] at h
    have hndvd : ¬ ((p : ℤ) ∣ 1) := fun hd ↦ by
      have := Int.le_of_dvd zero_lt_one hd
      have := hp_prime.two_le
      omega
    simpa [hndvd] using h
  rw [← sum_eRat_sq_odd hodd, h1]
  simp_rw [add_mul, one_mul]
  rw [Finset.sum_add_distrib, h0, zero_add]

/-! ## Kronecker Gauss sums, CRT multiplicativity, and `gaussSum_chiD` -/

private noncomputable def kroneckerGaussSumN (D : ℤ) (N : ℕ) [NeZero N] : ℂ :=
  ∑ a : ZMod N, (kroneckerSym D a.val : ℂ) * eRat N a.val

private theorem kroneckerSym_reciprocity_coprime {P Q : ℤ}
    (hP : P ≡ 0 [ZMOD 4] ∨ P ≡ 1 [ZMOD 4]) (hQ : Q ≡ 0 [ZMOD 4] ∨ Q ≡ 1 [ZMOD 4])
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hcop : Nat.Coprime P.natAbs Q.natAbs) :
    kroneckerSym P Q.natAbs * kroneckerSym Q P.natAbs = if P < 0 ∧ Q < 0 then -1 else 1 := by
  have aux : ∀ {A B : ℤ}, A ≡ 1 [ZMOD 4] → A ≠ 0 → B ≠ 0 →
      Nat.Coprime A.natAbs B.natAbs →
      kroneckerSym A B.natAbs * kroneckerSym B A.natAbs =
        if A < 0 ∧ B < 0 then -1 else 1 := by
    intro A B hA1 hA0 hB0 hcopAB
    have hA4 : A % 4 = 1 := hA1.eq.trans (by norm_num)
    have hAodd : Odd A.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    rw [kroneckerSym_eq_jacobiSym_natAbs hA1, kroneckerSym_eq_jacobiSym B hAodd]
    have hBj : jacobiSym B A.natAbs = jacobiSym B.sign A.natAbs * jacobiSym (B.natAbs : ℤ) A.natAbs := by
      conv_lhs => rw [← Int.sign_mul_natAbs B]
      exact jacobiSym.mul_left B.sign (B.natAbs : ℤ) A.natAbs
    rw [hBj]
    have hsq : jacobiSym (B.natAbs : ℤ) A.natAbs ^ 2 = 1 :=
      jacobiSym.sq_one hcopAB.symm.gcd_eq_one
    have hmul : jacobiSym (B.natAbs : ℤ) A.natAbs *
        (jacobiSym B.sign A.natAbs * jacobiSym (B.natAbs : ℤ) A.natAbs) =
        jacobiSym B.sign A.natAbs := by
      calc jacobiSym (B.natAbs : ℤ) A.natAbs *
              (jacobiSym B.sign A.natAbs * jacobiSym (B.natAbs : ℤ) A.natAbs)
          = jacobiSym B.sign A.natAbs * jacobiSym (B.natAbs : ℤ) A.natAbs ^ 2 := by ring
        _ = jacobiSym B.sign A.natAbs := by rw [hsq, mul_one]
    rw [hmul]
    rcases lt_trichotomy B 0 with hBneg | rfl | hBpos
    · rw [Int.sign_eq_neg_one_of_neg hBneg, jacobiSym.at_neg_one hAodd]
      rcases lt_trichotomy A 0 with hAneg | rfl | hApos
      · have hAn : A.natAbs % 4 = 3 := by omega
        rw [ZMod.χ₄_nat_three_mod_four hAn]
        simp [hAneg, hBneg]
      · exact absurd rfl hA0
      · have hAp : A.natAbs % 4 = 1 := by omega
        rw [ZMod.χ₄_nat_one_mod_four hAp]
        simp [not_lt.mpr hApos.le, hBneg]
    · exact absurd rfl hB0
    · rw [Int.sign_eq_one_of_pos hBpos, jacobiSym.one_left]
      simp [not_lt.mpr hBpos.le]
  rcases hP with hP04 | hP14
  · rcases hQ with hQ04 | hQ14
    · exfalso
      have h2P : 2 ∣ P.natAbs := by
        have : (4 : ℤ) ∣ P := Int.modEq_zero_iff_dvd.mp hP04
        omega
      have h2Q : 2 ∣ Q.natAbs := by
        have : (4 : ℤ) ∣ Q := Int.modEq_zero_iff_dvd.mp hQ04
        omega
      exact Nat.not_coprime_of_dvd_of_dvd one_lt_two h2P h2Q hcop
    · rw [mul_comm, aux hQ14 hQ0 hP0 hcop.symm]
      by_cases h1 : P < 0 <;> by_cases h2 : Q < 0 <;> simp [h1, h2]
  · exact aux hP14 hP0 hQ0 hcop

private theorem modEq_four_mul {P Q : ℤ}
    (hP : P ≡ 0 [ZMOD 4] ∨ P ≡ 1 [ZMOD 4]) (hQ : Q ≡ 0 [ZMOD 4] ∨ Q ≡ 1 [ZMOD 4]) :
    P * Q ≡ 0 [ZMOD 4] ∨ P * Q ≡ 1 [ZMOD 4] := by
  rcases hP with h1 | h1 <;> rcases hQ with h2 | h2
  · exact .inl ((h1.mul h2).trans (by norm_num))
  · exact .inl ((h1.mul h2).trans (by norm_num))
  · exact .inl ((h1.mul h2).trans (by norm_num))
  · exact .inr ((h1.mul h2).trans (by norm_num))

private theorem kroneckerGaussSumN_mul {P Q : ℤ} {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hm : P.natAbs = m) (hn : Q.natAbs = n)
    (hP : P ≡ 0 [ZMOD 4] ∨ P ≡ 1 [ZMOD 4]) (hQ : Q ≡ 0 [ZMOD 4] ∨ Q ≡ 1 [ZMOD 4])
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hcop : Nat.Coprime m n) :
    kroneckerGaussSumN (P * Q) (m * n) =
      (if P < 0 ∧ Q < 0 then (-1 : ℂ) else 1) *
        kroneckerGaussSumN P m * kroneckerGaussSumN Q n := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hn0 : n ≠ 0 := NeZero.ne n
  have hPQ_abs : (P * Q).natAbs = m * n := by rw [Int.natAbs_mul, hm, hn]
  have hPQ4 := modEq_four_mul hP hQ
  have hPne1 : P ≠ -1 := by rintro rfl; rcases hP with h | h <;> revert h <;> decide
  have hQne1 : Q ≠ -1 := by rintro rfl; rcases hQ with h | h <;> revert h <;> decide
  unfold kroneckerGaussSumN
  rw [← Equiv.sum_comp (zmodCoprimeEquiv hcop)]
  have hterm : ∀ q : ZMod m × ZMod n,
      (kroneckerSym (P * Q) ((zmodCoprimeEquiv hcop q).val : ℤ) : ℂ) *
          eRat (m * n) ((zmodCoprimeEquiv hcop q).val : ℤ) =
        ((kroneckerSym P n * kroneckerSym Q m : ℤ) : ℂ) *
          ((kroneckerSym P q.1.val : ℂ) * eRat m q.1.val) *
          ((kroneckerSym Q q.2.val : ℂ) * eRat n q.2.val) := by
    intro ⟨x, y⟩
    set z := zmodCoprimeEquiv hcop (x, y)
    set c : ℤ := (n : ℤ) * x.val + (m : ℤ) * y.val
    have hzc : ((z.val : ℤ) : ZMod (m * n)) = (c : ZMod (m * n)) := by
      simp [z, c, zmodCoprimeEquiv]
    have hmod_mn : (z.val : ℤ) ≡ c [ZMOD ((m * n : ℕ) : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ (m * n)).mp hzc
    have he : eRat (m * n) z.val = eRat m x.val * eRat n y.val := by
      rw [eRat_congr (mul_ne_zero hm0 hn0) hzc]
      unfold eRat
      rw [← Complex.exp_add]
      congr 1
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      simp only [c]
      push_cast
      field_simp [hmC, hnC]
    have hkPQ : kroneckerSym (P * Q) z.val =
        (kroneckerSym P n * kroneckerSym Q m) * kroneckerSym P x.val * kroneckerSym Q y.val := by
      have hmod' : (z.val : ℤ) % (P * Q) = c % (P * Q) := by
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
        rw [← Int.natAbs_dvd, hPQ_abs]
        exact hmod_mn.symm.dvd
      rw [kroneckerSym_mod_right' hPQ4 hmod', kroneckerSym_mul_left hP0 hQ0]
      have hcm : c % P = ((n : ℤ) * x.val) % P := by
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
        rw [← Int.natAbs_dvd, hm]
        exact ⟨y.val, by simp [c]⟩
      have hcn : c % Q = ((m : ℤ) * y.val) % Q := by
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
        rw [← Int.natAbs_dvd, hn]
        exact ⟨x.val, by simp [c]⟩
      rw [kroneckerSym_mod_right' hP hcm, kroneckerSym_mod_right' hQ hcn,
        kroneckerSym_mul_right_of_ne_neg_one hPne1,
        kroneckerSym_mul_right_of_ne_neg_one hQne1]
      ring
    rw [he, hkPQ]
    push_cast
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc]
  have hcopPQ : Nat.Coprime P.natAbs Q.natAbs := by rwa [hm, hn]
  have hrec := kroneckerSym_reciprocity_coprime hP hQ hP0 hQ0 hcopPQ
  rw [hm, hn] at hrec
  rw [← Finset.sum_mul, hrec]
  by_cases h : P < 0 ∧ Q < 0 <;> simp [h]

private theorem eRat8_one : eRat 8 1 = (√2 / 2 : ℝ) + (√2 / 2 : ℝ) * I := by
  have hEq : eRat 8 1 = TauTrack.Siegel.PlusSpace.phase4N 2 1 := by
    unfold eRat TauTrack.Siegel.PlusSpace.phase4N
    congr 1; push_cast; ring
  rw [hEq]
  obtain ⟨hre, him⟩ := TauTrack.Siegel.PlusSpace.phase4N_two_one_re_im
  apply Complex.ext <;> simp [hre, him]

private theorem kroneckerGaussSumN_neg_four :
    kroneckerGaussSumN (-4) 4 = I * (Real.sqrt (4 : ℝ) : ℂ) := by
  change ∑ x : Fin 4, (kroneckerSym (-4) x.val : ℂ) * eRat 4 x.val = _
  simp_rw [← primeDiscriminantCharFun_eq_kroneckerSym isPrimeDiscriminant_neg_four,
    primeDiscriminantCharFun_neg_four]
  rw [Fin.sum_univ_four]
  have hk0 : ZMod.χ₄ (((0 : Fin 4).val : ℤ) : ZMod 4) = 0 := by decide
  have hk1 : ZMod.χ₄ (((1 : Fin 4).val : ℤ) : ZMod 4) = 1 := by decide
  have hk2 : ZMod.χ₄ (((2 : Fin 4).val : ℤ) : ZMod 4) = 0 := by decide
  have hk3 : ZMod.χ₄ (((3 : Fin 4).val : ℤ) : ZMod 4) = -1 := by decide
  rw [hk0, hk1, hk2, hk3]
  have he1 : eRat 4 1 = I := by
    unfold eRat
    rw [show 2 * π * I * ((1 : ℤ) : ℂ) / (4 : ℕ) = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have he3 : eRat 4 3 = -I := by
    have h13 : eRat 4 (1 + 3) = eRat 4 1 * eRat 4 3 := eRat_add 4 1 3
    have h4 : eRat 4 (1 + 3) = 1 := by
      simpa using eRat_mul_self (m := 4) (by norm_num) 1
    rw [h4, he1] at h13
    linear_combination I * h13 + eRat 4 3 * I_sq
  have hs4 : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  change (0 : ℤ) * _ + (1 : ℤ) * eRat 4 1 + (0 : ℤ) * _ + (-1 : ℤ) * eRat 4 3 = _
  rw [he1, he3, hs4]
  push_cast
  ring

private theorem eRat8_vals :
    eRat 8 3 = -(√2 / 2 : ℝ) + (√2 / 2 : ℝ) * I ∧
    eRat 8 5 = -eRat 8 1 ∧
    eRat 8 7 = -eRat 8 3 := by
  have he4 : eRat 8 4 = -1 := by
    unfold eRat
    rw [show 2 * π * I * ((4 : ℤ) : ℂ) / (8 : ℕ) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have he2 : eRat 8 2 = I := by
    unfold eRat
    rw [show 2 * π * I * ((2 : ℤ) : ℂ) / (8 : ℕ) = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have he3 : eRat 8 3 = -(√2 / 2 : ℝ) + (√2 / 2 : ℝ) * I := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, eRat_add, eRat8_one, he2]
    linear_combination ((√2 / 2 : ℝ) : ℂ) * I_sq
  have he5 : eRat 8 5 = -eRat 8 1 := by
    rw [show (5 : ℤ) = 1 + 4 by norm_num, eRat_add, he4]
    ring
  have he7 : eRat 8 7 = -eRat 8 3 := by
    rw [show (7 : ℤ) = 3 + 4 by norm_num, eRat_add, he4]
    ring
  exact ⟨he3, he5, he7⟩

private theorem kroneckerGaussSumN_eight :
    kroneckerGaussSumN 8 8 = 1 * (Real.sqrt (8 : ℝ) : ℂ) := by
  change ∑ x : Fin 8, (kroneckerSym 8 x.val : ℂ) * eRat 8 x.val = _
  simp_rw [← primeDiscriminantCharFun_eq_kroneckerSym isPrimeDiscriminant_eight,
    primeDiscriminantCharFun_eight]
  rw [Fin.sum_univ_eight]
  have hk0 : ZMod.χ₈ (((0 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk1 : ZMod.χ₈ (((1 : Fin 8).val : ℤ) : ZMod 8) = 1 := by decide
  have hk2 : ZMod.χ₈ (((2 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk3 : ZMod.χ₈ (((3 : Fin 8).val : ℤ) : ZMod 8) = -1 := by decide
  have hk4 : ZMod.χ₈ (((4 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk5 : ZMod.χ₈ (((5 : Fin 8).val : ℤ) : ZMod 8) = -1 := by decide
  have hk6 : ZMod.χ₈ (((6 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk7 : ZMod.χ₈ (((7 : Fin 8).val : ℤ) : ZMod 8) = 1 := by decide
  rw [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7]
  obtain ⟨he3, he5, he7⟩ := eRat8_vals
  have hs8 : (Real.sqrt (8 : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ) := by
    have h : Real.sqrt (8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    exact_mod_cast h
  change (0 : ℤ) * _ + (1 : ℤ) * eRat 8 1 + (0 : ℤ) * _ + (-1 : ℤ) * eRat 8 3 +
    (0 : ℤ) * _ + (-1 : ℤ) * eRat 8 5 + (0 : ℤ) * _ + (1 : ℤ) * eRat 8 7 = _
  rw [he5, he7, eRat8_one, he3, hs8]
  push_cast
  ring

private theorem kroneckerGaussSumN_neg_eight :
    kroneckerGaussSumN (-8) 8 = I * (Real.sqrt (8 : ℝ) : ℂ) := by
  change ∑ x : Fin 8, (kroneckerSym (-8) x.val : ℂ) * eRat 8 x.val = _
  simp_rw [← primeDiscriminantCharFun_eq_kroneckerSym isPrimeDiscriminant_neg_eight,
    primeDiscriminantCharFun_neg_eight]
  rw [Fin.sum_univ_eight]
  have hk0 : ZMod.χ₈' (((0 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk1 : ZMod.χ₈' (((1 : Fin 8).val : ℤ) : ZMod 8) = 1 := by decide
  have hk2 : ZMod.χ₈' (((2 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk3 : ZMod.χ₈' (((3 : Fin 8).val : ℤ) : ZMod 8) = 1 := by decide
  have hk4 : ZMod.χ₈' (((4 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk5 : ZMod.χ₈' (((5 : Fin 8).val : ℤ) : ZMod 8) = -1 := by decide
  have hk6 : ZMod.χ₈' (((6 : Fin 8).val : ℤ) : ZMod 8) = 0 := by decide
  have hk7 : ZMod.χ₈' (((7 : Fin 8).val : ℤ) : ZMod 8) = -1 := by decide
  rw [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7]
  obtain ⟨he3, he5, he7⟩ := eRat8_vals
  have hs8 : (Real.sqrt (8 : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ) := by
    have h : Real.sqrt (8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    exact_mod_cast h
  change (0 : ℤ) * _ + (1 : ℤ) * eRat 8 1 + (0 : ℤ) * _ + (1 : ℤ) * eRat 8 3 +
    (0 : ℤ) * _ + (-1 : ℤ) * eRat 8 5 + (0 : ℤ) * _ + (-1 : ℤ) * eRat 8 7 = _
  rw [he5, he7, eRat8_one, he3, hs8]
  push_cast
  ring

private theorem kroneckerGaussSumN_primeDiscriminant {P : ℤ} {N : ℕ} [NeZero N]
    (hP : IsPrimeDiscriminant P) (hN : P.natAbs = N) :
    kroneckerGaussSumN P N = (if P < 0 then I else 1) * (Real.sqrt N : ℂ) := by
  subst hN
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · rcases hev with rfl | rfl | rfl
    · simpa using kroneckerGaussSumN_neg_four
    · simpa using kroneckerGaussSumN_eight
    · simpa using kroneckerGaussSumN_neg_eight
  · have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hodd
    have hmod : oddPrimeDiscriminant p ≡ 1 [ZMOD 4] := by
      change oddPrimeDiscriminant p % 4 = 1 % 4
      rw [oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd]
      norm_num
    have hEqN : (oddPrimeDiscriminant p).natAbs = p := oddPrimeDiscriminant_natAbs p
    have hsum : kroneckerGaussSumN (oddPrimeDiscriminant p) (oddPrimeDiscriminant p).natAbs =
        ∑ x : ZMod p, (jacobiSym x.val p : ℂ) * eRat p x.val := by
      revert ‹NeZero (oddPrimeDiscriminant p).natAbs›
      rw [hEqN]
      intro _
      unfold kroneckerGaussSumN
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [kroneckerSym_eq_jacobiSym_natAbs hmod, hEqN]
    rw [hsum, hEqN, quadGaussP_eq p hp2]
    congr 1
    by_cases h1 : p % 4 = 1
    · rw [oddPrimeDiscriminant_of_mod_four_eq_one h1]
      have hnn : ¬ ((p : ℤ) < 0) := by omega
      simp [h1, hnn]
    · rw [oddPrimeDiscriminant_of_mod_four_ne_one h1]
      simp [h1, hp.pos]

private theorem isPrimeDiscriminant_modEq_four {P : ℤ} (hP : IsPrimeDiscriminant P) :
    P ≡ 0 [ZMOD 4] ∨ P ≡ 1 [ZMOD 4] := by
  rcases isPrimeDiscriminant_iff.mp hP with (rfl | rfl | rfl) | ⟨p, _, hodd, rfl⟩
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inl (by decide)
  · refine .inr ?_
    change oddPrimeDiscriminant p % 4 = 1 % 4
    rw [oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd]
    norm_num

private theorem kroneckerGaussSumN_prod_primeDiscriminant (s : Finset ℤ)
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ Q ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant Q → P = Q)
    {N : ℕ} [NeZero N] (hN : (∏ P ∈ s, P).natAbs = N) :
    kroneckerGaussSumN (∏ P ∈ s, P) N =
      (if (∏ P ∈ s, P) < 0 then I else 1) * (Real.sqrt N : ℂ) := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp only [Finset.prod_empty, Int.natAbs_one] at hN
    subst hN
    unfold kroneckerGaussSumN
    simp only [Finset.prod_empty, show ¬ ((1 : ℤ) < 0) by decide, ↓reduceIte,
      Nat.cast_one, Real.sqrt_one, ofReal_one, one_mul]
    rw [Finset.univ_unique, Finset.sum_singleton, kroneckerSym_one_left, Int.cast_one, one_mul]
    exact (eRat_eq_one_iff zero_lt_one _).mpr (one_dvd _)
  | insert P t hPt ih =>
    have hP : IsPrimeDiscriminant P := hs P (Finset.mem_insert_self P t)
    have ht : ∀ Q ∈ t, IsPrimeDiscriminant Q := fun Q hQ ↦ hs Q (Finset.mem_insert_of_mem hQ)
    have heven_t :
        ∀ Q ∈ t, ∀ R ∈ t, IsEvenPrimeDiscriminant Q → IsEvenPrimeDiscriminant R → Q = R :=
      fun Q hQ R hR hQe hRe ↦
        heven Q (Finset.mem_insert_of_mem hQ) R (Finset.mem_insert_of_mem hR) hQe hRe
    set Q := ∏ R ∈ t, R
    have hP0 : P ≠ 0 := hP.ne_zero
    have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R hR ↦ (ht R hR).ne_zero
    have : NeZero P.natAbs := ⟨Int.natAbs_ne_zero.mpr hP0⟩
    have : NeZero Q.natAbs := ⟨Int.natAbs_ne_zero.mpr hQ0⟩
    have hQ4 : Q ≡ 0 [ZMOD 4] ∨ Q ≡ 1 [ZMOD 4] :=
      Finset.prod_induction _ (fun x ↦ x ≡ 0 [ZMOD 4] ∨ x ≡ 1 [ZMOD 4])
        (fun _ _ ha hb ↦ modEq_four_mul ha hb) (.inr (by decide))
        (fun R hR ↦ isPrimeDiscriminant_modEq_four (ht R hR))
    have hcop : Nat.Coprime P.natAbs Q.natAbs := by
      have hcopZ : IsCoprime P Q :=
        IsCoprime.prod_right fun R hR ↦
          isCoprime_primeDiscriminant_of_ne_of_not_both_even hP (ht R hR)
            (fun hEq ↦ hPt (hEq ▸ hR))
            (fun ⟨hPe, hRe⟩ ↦ hPt (heven P (Finset.mem_insert_self P t)
              R (Finset.mem_insert_of_mem hR) hPe hRe ▸ hR))
      exact Int.isCoprime_iff_nat_coprime.mp hcopZ
    have hN' : P.natAbs * Q.natAbs = N := by
      rw [← Int.natAbs_mul, ← hN, Finset.prod_insert hPt]
    subst hN'
    rw [Finset.prod_insert hPt,
      kroneckerGaussSumN_mul rfl rfl (isPrimeDiscriminant_modEq_four hP) hQ4 hP0 hQ0 hcop,
      kroneckerGaussSumN_primeDiscriminant hP rfl, ih ht heven_t rfl]
    have hsqrt : (Real.sqrt P.natAbs : ℂ) * (Real.sqrt Q.natAbs : ℂ) =
        (Real.sqrt (P.natAbs * Q.natAbs : ℕ) : ℂ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ofReal_mul]
    have hsign : (if P < 0 ∧ Q < 0 then (-1 : ℂ) else 1) *
        (if P < 0 then I else 1) * (if Q < 0 then I else 1) =
        (if P * Q < 0 then I else 1) := by
      rcases lt_trichotomy P 0 with hPn | hPz | hPp
      · rcases lt_trichotomy Q 0 with hQn | hQz | hQp
        · have hpos : ¬ (P * Q < 0) := not_lt.mpr (mul_pos_of_neg_of_neg hPn hQn).le
          simp only [hPn, hQn, and_self, hpos, ↓reduceIte]
          linear_combination -I_sq
        · exact absurd hQz hQ0
        · have hneg : P * Q < 0 := mul_neg_of_neg_of_pos hPn hQp
          simp [hPn, not_lt.mpr hQp.le, hneg]
      · exact absurd hPz hP0
      · rcases lt_trichotomy Q 0 with hQn | hQz | hQp
        · have hneg : P * Q < 0 := mul_neg_of_pos_of_neg hPp hQn
          simp [not_lt.mpr hPp.le, hQn, hneg]
        · exact absurd hQz hQ0
        · have hpos : ¬ (P * Q < 0) := not_lt.mpr (mul_pos hPp hQp).le
          simp [not_lt.mpr hPp.le, not_lt.mpr hQp.le, hpos]
    calc (if P < 0 ∧ Q < 0 then (-1 : ℂ) else 1) *
            ((if P < 0 then I else 1) * (Real.sqrt P.natAbs : ℂ)) *
            ((if Q < 0 then I else 1) * (Real.sqrt Q.natAbs : ℂ))
        = ((if P < 0 ∧ Q < 0 then (-1 : ℂ) else 1) *
            (if P < 0 then I else 1) * (if Q < 0 then I else 1)) *
            ((Real.sqrt P.natAbs : ℂ) * (Real.sqrt Q.natAbs : ℂ)) := by ring
      _ = (if P * Q < 0 then I else 1) * (Real.sqrt (P.natAbs * Q.natAbs : ℕ) : ℂ) := by
          rw [hsign, hsqrt]

/-- **Exact quadratic Gauss sum for every fundamental discriminant `D` (positive or negative)**:
`∑_{a mod |D|} χ_D(a) e(a / |D|) = (if D < 0 then i else 1) · √|D|`. -/
theorem gaussSum_chiD_all {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) :
    _root_.gaussSum (chiD hD) (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) =
      (if D < 0 then I else 1) * (Real.sqrt D.natAbs : ℂ) := by
  have heq : _root_.gaussSum (chiD hD) (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) =
      kroneckerGaussSumN D D.natAbs := by
    unfold _root_.gaussSum kroneckerGaussSumN
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : a = ((a.val : ℤ) : ZMod D.natAbs) := by simp
    have hχ : chiD hD a = (kroneckerSym D a.val : ℂ) := by
      conv_lhs => rw [ha]
      rw [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast]
    have he : (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) a = eRat D.natAbs a.val := by
      conv_lhs => rw [ha]
      rw [ZMod.stdAddChar_coe (N := D.natAbs) (a.val : ℤ)]
      rfl
    rw [hχ, he]
  rw [heq]
  obtain ⟨s, hs, heven, hprod⟩ := hD.exists_finset_primeDiscriminant
  have hGs := kroneckerGaussSumN_prod_primeDiscriminant s hs heven (N := D.natAbs)
    (congrArg Int.natAbs hprod)
  rwa [hprod] at hGs

/-- **Exact quadratic Gauss sum for every negative fundamental discriminant `D < 0`**:
`∑_{a mod |D|} χ_D(a) e(a / |D|) = √|D| · i`. -/
theorem gaussSum_chiD {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    _root_.gaussSum (chiD hD) (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) =
      ((Real.sqrt D.natAbs : ℝ) : ℂ) * I := by
  rw [gaussSum_chiD_all hD, ite_eq_left_iff.mpr fun h ↦ absurd hDneg h, mul_comm]

end TauTrack.GrossZagier.QuadraticTwistChar
