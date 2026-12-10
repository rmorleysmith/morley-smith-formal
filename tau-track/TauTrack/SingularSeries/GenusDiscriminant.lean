module

public import TauTrack.SingularSeries.GenusNormalForm
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# S65: the sign of the even rung, and the points of the quadric

The normal form of SingularSeries/GenusNormalForm ends an even ladder in one of two ways: on the empty form
(`ε = +1`, split) or on an anisotropic plane (`ε = −1`). Here the ladder carries one more invariant,
the discriminant `disc A = (−1)^{⌊n/2⌋} det(A + Aᵀ)` up to squares:

* `A + Aᵀ` is determined by `Q_A` (`symm_eq_of_quadF`, every `p`);
* each hyperbolic rung multiplies `disc` by a nonzero square (`discF_split`);
* the empty form has `disc = 1`, and an anisotropic plane has `disc` a non-square when `p` is odd
  (`not_isSquare_discF_aniso`: a square root of `b² − 4ac` would factor the form).

So at an odd good prime the sign is the quadratic character,
`ε = ((−1)^{n/2} det 2T / p)` (`siegel_poly_even_legendre`), which is Katsurada's good factor in full.

The first coefficient of the ladder counts the zeros of `Q_A` (the Veronese rule
`siegelCoeff_one_rule` of SingularSeries/GenusClimb). Reading `c₁` off the closed form gives the number of
points of the quadric `Q_A = 0` over `𝔽_p` without Gauss sums, at every good prime, `p = 2`
included (`quadric_count_odd`, `quadric_count_even`), and with the Legendre symbol at odd `p`
(`quadric_count_legendre`).
-/

@[expose] public section

open Matrix Finset

namespace TauTrack.Siegel

section Disc

variable {p : ℕ} [hp : Fact p.Prime]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The Gram matrix `A + Aᵀ` is determined by `Q_A`**, at every `p`. -/
theorem symm_eq_of_quadF {A A' : Matrix ι ι (ZMod p)} (h : ∀ v, quadF A v = quadF A' v) :
    A + Aᵀ = A' + A'ᵀ := by
  have hpol : ∀ x y, polF A x y = polF A' x y := by
    intro x y
    have h1 := quadF_add_polF A x y
    have h2 := quadF_add_polF A' x y
    rw [h (x + y), h x, h y] at h1
    linear_combination h2 - h1
  ext i j
  have := hpol (Pi.single j 1) (Pi.single i 1)
  rw [polF_eq_dot, polF_eq_dot] at this
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- **The determinant moves by a nonzero square** under an invertible change of basis (here
rectangular, `e` identifying the index types). -/
theorem det_congr_rect (M : Matrix ι ι (ZMod p)) {g : Matrix ι κ (ZMod p)}
    {h : Matrix κ ι (ZMod p)} (hhg : h * g = 1) (e : κ ≃ ι) :
    ∃ c : ZMod p, c ≠ 0 ∧ (gᵀ * M * g).det = c ^ 2 * M.det := by
  set g' : Matrix ι ι (ZMod p) := g.submatrix id e.symm
  set h' : Matrix ι ι (ZMod p) := h.submatrix e.symm id
  have hh : h' * g' = 1 := by
    have : h' * g' = (h * g).submatrix e.symm e.symm := by
      ext i j
      simp [h', g', Matrix.mul_apply]
    rw [this, hhg, submatrix_one_equiv]
  have hc : g'.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hh
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  refine ⟨g'.det, hc, ?_⟩
  have e1 : (gᵀ * M * g).submatrix e.symm e.symm = g'ᵀ * M * g' := by
    ext i j
    simp [g', Matrix.mul_apply]
  rw [← det_submatrix_equiv_self e.symm, e1, det_mul, det_mul, det_transpose]
  ring

theorem det_hypF_symm : (hypF p + (hypF p)ᵀ).det = -1 := by
  rw [show hypF p + (hypF p)ᵀ = !![0, 1; 1, 0] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hypF, hypA], det_fin_two_of]
  ring

/-- The discriminant `disc A = (−1)^{⌊n/2⌋} det(A + Aᵀ)`, `n` the number of variables. -/
def discF (A : Matrix ι ι (ZMod p)) : ZMod p := (-1) ^ (Fintype.card ι / 2) * (A + Aᵀ).det

/-- **A hyperbolic rung multiplies the discriminant by a nonzero square.** -/
theorem discF_split {n m : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (AW : Matrix (Fin m) (Fin m) (ZMod p)) (hm : m + 2 = n)
    {g : Matrix (Fin n) (Fin 2 ⊕ Fin m) (ZMod p)} {h : Matrix (Fin 2 ⊕ Fin m) (Fin n) (ZMod p)}
    (hhg : h * g = 1) (hQ : ∀ y, quadF A (g *ᵥ y) = quadF (fromBlocks (hypF p) 0 0 AW) y) :
    ∃ c : ZMod p, c ≠ 0 ∧ discF AW = c ^ 2 * discF A := by
  have hS := symm_eq_of_quadF (A := gᵀ * A * g) (A' := fromBlocks (hypF p) 0 0 AW)
    fun y ↦ by rw [quadF_congr]; exact hQ y
  have hL : gᵀ * (A + Aᵀ) * g = gᵀ * A * g + (gᵀ * A * g)ᵀ := by
    simp [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
  have hR : fromBlocks (hypF p) 0 0 AW + (fromBlocks (hypF p) 0 0 AW)ᵀ =
      fromBlocks (hypF p + (hypF p)ᵀ) 0 0 (AW + AWᵀ) := by
    rw [fromBlocks_transpose, fromBlocks_add]
    simp
  obtain ⟨c, hc, hdet⟩ := det_congr_rect (A + Aᵀ) hhg
    (Fintype.equivOfCardEq (by simp; omega))
  rw [hL, hS, hR, det_fromBlocks_zero₂₁, det_hypF_symm] at hdet
  refine ⟨c, hc, ?_⟩
  simp only [discF, Fintype.card_fin]
  rw [show n / 2 = m / 2 + 1 by omega, pow_succ]
  linear_combination (-(-1 : ZMod p) ^ (m / 2)) * hdet

/-- **An anisotropic plane has a non-square discriminant** (`p` odd): if `b² − 4ac = s²` the
form `ax² + bxy + cy²` vanishes at `(s − b, 2a)`. -/
theorem not_isSquare_discF_aniso (hp2 : p ≠ 2) (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hiso : ∀ v, v ≠ 0 → quadF A v ≠ 0) : ¬ IsSquare (discF A) := by
  rintro ⟨s, hs⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2'
    have : p ∣ 2 := by exact_mod_cast h2'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  simp only [discF, Fintype.card_fin, det_fin_two, Matrix.add_apply, transpose_apply] at hs
  by_cases ha : A 0 0 = 0
  · apply hiso ![1, 0] (fun h ↦ by simpa using congrFun h 0)
    simp [quadF, Fin.sum_univ_two, ha]
  · apply hiso ![s - (A 0 1 + A 1 0), 2 * A 0 0]
      (fun h ↦ mul_ne_zero h2 ha (by simpa using congrFun h 1))
    simp only [quadF, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (-A 0 0) * hs

/-- **The normal form with its discriminant** (`p` odd): the ladder ends on the empty form exactly
when `disc A` is a square, and on an anisotropic plane exactly when it is not. -/
theorem rankPoly_normal_disc (hp2 : p ≠ 2) (n : ℕ) :
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), Nondeg A →
      ∃ w a, a ≤ 2 ∧ 2 * w + a = n ∧
        (∀ X, rankPoly A X = climbP p w X * baseP p a ((p : ℂ) ^ w * X)) ∧
        (a = 0 → IsSquare (discF A)) ∧ (a = 2 → ¬ IsSquare (discF A)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA
  by_cases hiso : ∃ v, v ≠ 0 ∧ quadF A v = 0
  · obtain ⟨v, hv0, hv⟩ := hiso
    obtain ⟨m, AW, hm, hAW, hP, g, h, hhg, hQ⟩ := split_hyperbolic A hA hv0 hv
    rw [Fintype.card_fin] at hm
    obtain ⟨w, a, ha, hwa, hPW, h0, h2⟩ := ih m (by omega) AW hAW
    obtain ⟨c, hc, hcd⟩ := discF_split A AW hm hhg hQ
    refine ⟨w + 1, a, ha, by omega, fun X ↦ ?_, fun ha0 ↦ ?_, fun ha2 hsq ↦ ?_⟩
    · rw [hP, rankPoly_hyp, hPW, climbP_succ]
    · obtain ⟨t, ht⟩ := h0 ha0
      refine ⟨t * c⁻¹, ?_⟩
      have := hcd.symm.trans ht
      field_simp
      linear_combination this
    · obtain ⟨t, ht⟩ := hsq
      exact h2 ha2 ⟨c * t, by rw [hcd, ht]; ring⟩
  · push Not at hiso
    have hn : n ≤ 2 := by
      by_contra h
      obtain ⟨v, hv0, hv⟩ := exists_isotropic A (by rw [Fintype.card_fin]; omega)
      exact hiso v hv0 hv
    interval_cases n
    · refine ⟨0, 0, by norm_num, rfl, fun X ↦ ?_, fun _ ↦ ⟨1, by simp [discF]⟩,
        fun h ↦ absurd h (by norm_num)⟩
      rw [rankPoly_empty]
      simp [climbP, baseP]
    · refine ⟨0, 1, by norm_num, rfl, fun X ↦ ?_, fun h ↦ absurd h (by norm_num),
        fun h ↦ absurd h (by norm_num)⟩
      have hA' := hA
      rw [← map_lift A] at hA' ⊢
      rw [rankPoly_dim_one _ (good_of_nondeg _ hA')]
      simp [climbP, baseP]
    · refine ⟨0, 2, le_rfl, rfl, fun X ↦ ?_, fun h ↦ absurd h (by norm_num),
        fun _ ↦ not_isSquare_discF_aniso hp2 A hiso⟩
      have hA' := hA
      rw [← map_lift A] at hA' ⊢
      rw [rankPoly_aniso _ (good_of_nondeg _ hA') (by
        rw [map_lift]
        intro v hv
        by_contra h
        exact hiso v h hv)]
      simp [climbP, baseP]

/-- The discriminant of the reduction is the reduction of `(−1)^{⌊n/2⌋} det(A + Aᵀ)`. -/
theorem discF_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    discF (A.map (Int.cast : ℤ → ZMod p)) = (((-1) ^ (n / 2) * (A + Aᵀ).det : ℤ) : ZMod p) := by
  have hM : A.map (Int.cast : ℤ → ZMod p) + (A.map (Int.cast : ℤ → ZMod p))ᵀ =
      (A + Aᵀ).map (Int.castRingHom (ZMod p)) := by
    simp [Matrix.map_add, transpose_map]
  rw [discF, Fintype.card_fin, hM, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  exact (RingHom.map_det (Int.castRingHom (ZMod p)) (A + Aᵀ)).symm

/-- **Katsurada's good factor in even degree, with its sign**: at an odd prime `p ∤ det(A + Aᵀ)`,
`n = 2k + 2`,
`1 + Σ c_j X^j = (1 − X)(1 + χ p^{k+1} X) Π_{i=1}^{k} (1 − p^{2i} X²)`,
`χ = ((−1)^{k+1} det(A + Aᵀ) / p)`. -/
theorem siegel_poly_even_legendre (hp2 : p ≠ 2) {n k : ℕ} (hn : n = 2 * k + 2)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) (X : ℂ) :
    1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) * X ^ (j + 1) =
      (1 - X) * (1 + (legendreSym p ((-1) ^ (k + 1) * (A + Aᵀ).det) : ℂ) * (p : ℂ) ^ (k + 1) * X) *
        ∏ i ∈ range k, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2) := by
  obtain ⟨w, a, ha, hwa, hP, h0, h2⟩ :=
    rankPoly_normal_disc hp2 n _ (nondeg_of_good (p := p) A hA)
  have hd := discF_map (p := p) A
  rw [show n / 2 = k + 1 by omega] at hd
  have hne : (((-1) ^ (k + 1) * (A + Aᵀ).det : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [siegel_poly_eq_rankPoly A hA, hP]
  rcases (by omega : a = 0 ∧ w = k + 1 ∨ a = 2 ∧ w = k) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hχ : legendreSym p ((-1) ^ (k + 1) * (A + Aᵀ).det) = 1 :=
      (legendreSym.eq_one_iff p hne).mpr (hd ▸ h0 rfl)
    rw [hχ, baseP, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, climbP, prod_range_succ]
    push_cast
    linear_combination (1 + (p : ℂ) ^ (k + 1) * X) * prod_climb_odd (p := p) k X
  · have hχ : legendreSym p ((-1) ^ (w + 1) * (A + Aᵀ).det) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (hd ▸ h2 rfl)
    rw [hχ, baseP, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)), climbP]
    push_cast
    linear_combination (1 - (p : ℂ) ^ (w + 1) * X) * prod_climb_odd (p := p) w X

end Disc

/-! ## The first coefficient: points of the quadric -/

section Count

open Polynomial in
/-- `c₁` read off a factor `(1 − X)(1 + βX) Π (1 − r_i X²)`. -/
theorem coeff_one_of_factor {n k : ℕ} (hn : 1 ≤ n) (c : ℕ → ℂ) (β : ℂ) (r : ℕ → ℂ)
    (h : ∀ X : ℂ, 1 + ∑ j ∈ range n, c (j + 1) * X ^ (j + 1) =
      (1 - X) * (1 + β * X) * ∏ i ∈ range k, (1 - r i * X ^ 2)) : c 1 = β - 1 := by
  obtain ⟨S, hS⟩ : ∃ S : ℂ[X], ∏ i ∈ range k, (1 - C (r i) * X ^ 2) = 1 + X ^ 2 * S := by
    refine Finset.prod_induction _ (fun q ↦ ∃ S : ℂ[X], q = 1 + X ^ 2 * S) ?_ ⟨0, by simp⟩
      fun i _ ↦ ⟨-C (r i), by ring⟩
    rintro a b ⟨Sa, rfl⟩ ⟨Sb, rfl⟩
    exact ⟨Sa + Sb + X ^ 2 * Sa * Sb, by ring⟩
  have hF : (1 + ∑ j ∈ range n, C (c (j + 1)) * X ^ (j + 1) : ℂ[X]) =
      (1 - X) * (1 + C β * X) * ∏ i ∈ range k, (1 - C (r i) * X ^ 2) :=
    Polynomial.funext fun x ↦ by
      simp only [eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
        eval_sub, eval_prod]
      exact h x
  rw [hS, show (1 - X) * (1 + C β * X) * (1 + X ^ 2 * S) =
      1 + C (β - 1) * X + X ^ 2 * (-C β + (1 - X) * (1 + C β * X) * S) by
    simp only [map_sub, map_one]; ring] at hF
  have := congrArg (fun q : ℂ[X] ↦ q.coeff 1) hF
  simp only [coeff_add, coeff_one, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_X_pow_mul', show ¬ (2 ≤ 1) by omega, ite_false, add_zero] at this
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (mem_range.mpr hn) h)] at this
  simpa using this

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The quadric in odd dimension** (every good `p`, `p = 2` included): a good form in
`n = 2k + 1` variables has `p^{2k} − 1` nonzero zeros over `𝔽_p`. -/
theorem quadric_count_odd {n k : ℕ} (hn : n = 2 * k + 1) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    (#((univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0).filter
        fun v ↦ quadA (A.map (Int.cast : ℤ → ZMod p)) v = 0) : ℂ) = (p : ℂ) ^ (2 * k) - 1 := by
  have h1 := coeff_one_of_factor (n := n) (k := k) (by omega) (fun j ↦ siegelCoeff A p j) 0
    (fun i ↦ (p : ℂ) ^ (2 * (i + 1))) fun X ↦ by
      rw [siegel_poly_odd hn A hA X]; ring
  have hr := siegelCoeff_one_rule A hA
  rw [h1] at hr
  have hpn : (p : ℂ) ^ n = (p : ℂ) ^ n := rfl
  conv_rhs at hpn => rw [hn]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp0
  linear_combination -hr + hpn

/-- **The quadric in even dimension** (every good `p`, `p = 2` included): a good form in
`n = 2k + 2` variables has `p^{2k+1} − 1 + ε (p − 1) p^k` nonzero zeros, with the same sign `ε` as
its local Siegel series. -/
theorem quadric_count_even {n k : ℕ} (hn : n = 2 * k + 2) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (∀ X : ℂ, 1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) * X ^ (j + 1) =
        (1 - X) * (1 + ε * (p : ℂ) ^ (k + 1) * X) *
          ∏ i ∈ range k, (1 - (p : ℂ) ^ (2 * (i + 1)) * X ^ 2)) ∧
      (#((univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0).filter
        fun v ↦ quadA (A.map (Int.cast : ℤ → ZMod p)) v = 0) : ℂ) =
        (p : ℂ) ^ (2 * k + 1) - 1 + ε * (p - 1) * (p : ℂ) ^ k := by
  obtain ⟨ε, hε, hP⟩ := siegel_poly_even hn A hA
  refine ⟨ε, hε, hP, ?_⟩
  have h1 := coeff_one_of_factor (n := n) (k := k) (by omega) (fun j ↦ siegelCoeff A p j) (ε * (p : ℂ) ^ (k + 1))
    (fun i ↦ (p : ℂ) ^ (2 * (i + 1))) hP
  have hr := siegelCoeff_one_rule A hA
  rw [h1] at hr
  have hpn : (p : ℂ) ^ n = (p : ℂ) ^ n := rfl
  conv_rhs at hpn => rw [hn]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp0
  linear_combination -hr + hpn

/-- **The classical count, from the ladder** (odd good `p`, `n = 2k + 2`): the quadric `Q_A = 0`
has `p^{2k+1} + χ (p^{k+1} − p^k)` points over `𝔽_p`, `χ = ((−1)^{k+1} det(A + Aᵀ) / p)`; here
counted as `p^{2k+1} − 1 + χ (p − 1) p^k` nonzero zeros. -/
theorem quadric_count_legendre (hp2 : p ≠ 2) {n k : ℕ} (hn : n = 2 * k + 2)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    (#((univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0).filter
        fun v ↦ quadA (A.map (Int.cast : ℤ → ZMod p)) v = 0) : ℂ) =
      (p : ℂ) ^ (2 * k + 1) - 1 +
        (legendreSym p ((-1) ^ (k + 1) * (A + Aᵀ).det) : ℂ) * (p - 1) * (p : ℂ) ^ k := by
  have h1 := coeff_one_of_factor (n := n) (k := k) (by omega) (fun j ↦ siegelCoeff A p j)
    ((legendreSym p ((-1) ^ (k + 1) * (A + Aᵀ).det) : ℂ) * (p : ℂ) ^ (k + 1))
    (fun i ↦ (p : ℂ) ^ (2 * (i + 1))) (siegel_poly_even_legendre hp2 hn A hA)
  have hr := siegelCoeff_one_rule A hA
  rw [h1] at hr
  have hpn : (p : ℂ) ^ n = (p : ℂ) ^ n := rfl
  conv_rhs at hpn => rw [hn]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp0
  linear_combination -hr + hpn

end Count

end TauTrack.Siegel
