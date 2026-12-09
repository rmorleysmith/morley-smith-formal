module

public import TauTrack.CMCurves.GaussIdentity
public import Mathlib.Data.Int.Interval

/-!
# Power series of lattice sums

For a map `e : ι → ℤ` (the exponent, a quadratic form on a lattice `ι = ℤ`, `ℤ × ℤ`, …) and a weight
`w : ι → ℤ`, `ser e w = Σ_v w(v)·X^{e(v)}`: the coefficient of `X^N` is the sum of `w` over the fibre
`{v | e v = N}` (`coeff_ser`). This is the form in which theta series of lattices, with or without a
harmonic weight, enter identities of power series:

* `ser_mul`: the product of two lattice series is the lattice series of the product lattice, with
  the sum of the exponents and the product of the weights (for non-negative exponents with finite
  fibres);
* `expand_ser`, `X_pow_mul_ser`: substituting `X ↦ X^d` multiplies the exponent by `d`, and
  multiplying by `X^c` adds `c`;
* `pentagonalSeries_eq_ser`: Euler's series `Σ_c (−1)^c X^{c(3c−1)/2}` (Mathlib's `pentagonalSeries`);
* `pentagonalSeries_pow_three`: **Jacobi's identity** `P³ = −Σ_{a ∈ ℤ} (−1)^a·a·X^{a(a−1)/2}`, from
  this library's finite triple product (`CMCurves/JacobiTripleSpecial.lean`, `jacobi_finite`) and Euler's theorem.

Identities between lattice series are then proved fibre by fibre, by bijections and sign-reversing
involutions between sets of lattice points (`CMCurves/Level27Series.lean`).

S54 strand C, stage 4 at level 27 (CS-C4-27 in `docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves.Lattice

/-! ### Signs and the two quadratic functions -/

/-- `(−1)^a` for an integer `a`. -/
def sg (a : ℤ) : ℤ := (a.negOnePow : ℤ)

@[simp] theorem sg_zero : sg 0 = 1 := by simp [sg, Int.negOnePow_zero]

theorem sg_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  simp [sg, Int.negOnePow_add]

@[simp] theorem sg_one : sg 1 = -1 := by simp [sg, Int.negOnePow_one]

theorem sg_neg (a : ℤ) : sg (-a) = sg a := by simp [sg, Int.negOnePow_neg]

theorem sg_two_mul (a : ℤ) : sg (2 * a) = 1 := by simp [sg, Int.negOnePow_two_mul]

theorem sg_mul_self (a : ℤ) : sg a * sg a = 1 := by
  rw [← sg_add, ← two_mul, sg_two_mul]

theorem sg_sub (a b : ℤ) : sg (a - b) = sg a * sg b := by
  rw [sub_eq_add_neg, sg_add, sg_neg]

theorem sg_add_one (a : ℤ) : sg (a + 1) = -sg a := by rw [sg_add, sg_one, mul_neg_one]

theorem sg_ne_zero (a : ℤ) : sg a ≠ 0 := by
  intro h; have := sg_mul_self a; rw [h, zero_mul] at this; exact zero_ne_one this

theorem sg_natCast (n : ℕ) : sg n = (-1) ^ n := Int.coe_negOnePow_natCast n

/-- The triangular function `a(a − 1)/2`. -/
def tri (a : ℤ) : ℤ := a * (a - 1) / 2

theorem two_mul_tri (a : ℤ) : 2 * tri a = a * (a - 1) := by
  unfold tri
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

/-- The pentagonal function `c(3c − 1)/2`. -/
def pen (c : ℤ) : ℤ := c * (3 * c - 1) / 2

theorem two_mul_pen (c : ℤ) : 2 * pen c = c * (3 * c - 1) := by
  unfold pen
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) - 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩

theorem tri_nonneg (a : ℤ) : 0 ≤ tri a := by
  have := two_mul_tri a
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem pen_nonneg (c : ℤ) : 0 ≤ pen c := by
  have := two_mul_pen c
  rcases le_or_gt c 0 with h | h <;> nlinarith

/-! ### Lattice series -/

variable {ι κ : Type*}

/-- The power series `Σ_v w(v) X^{e(v)}`: the coefficient of `X^N` is the sum of `w` over the fibre
`e = N`. -/
noncomputable def ser (e : ι → ℤ) (w : ι → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ᶠ v ∈ {v | e v = N}, w v

theorem coeff_ser (e : ι → ℤ) (w : ι → ℤ) (N : ℕ) :
    coeff N (ser e w) = ∑ᶠ v ∈ {v | e v = N}, w v := coeff_mk _ _

/-- The fibres of `e` are finite. -/
def FinFib (e : ι → ℤ) : Prop := ∀ N : ℤ, {v | e v = N}.Finite

theorem ser_congr {e : ι → ℤ} {w w' : ι → ℤ} (h : ∀ v, w v = w' v) : ser e w = ser e w' := by
  simp only [ser, funext h]

theorem ser_neg (e : ι → ℤ) (w : ι → ℤ) (hf : FinFib e) : ser e (fun v ↦ -w v) = -ser e w := by
  ext N
  rw [map_neg, coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf _), sum_neg_distrib]

/-- **The product of two lattice series.** -/
theorem ser_mul (e : ι → ℤ) (w : ι → ℤ) (e' : κ → ℤ) (w' : κ → ℤ)
    (he : ∀ v, 0 ≤ e v) (he' : ∀ u, 0 ≤ e' u) (hf : FinFib e) (hf' : FinFib e') :
    ser e w * ser e' w' =
      ser (fun p : ι × κ ↦ e p.1 + e' p.2) (fun p ↦ w p.1 * w' p.2) := by
  classical
  ext N
  rw [coeff_mul, coeff_ser]
  set F : ℕ × ℕ → Finset (ι × κ) := fun ij ↦ (hf ij.1).toFinset ×ˢ (hf' ij.2).toFinset with hF
  have hset : {p : ι × κ | e p.1 + e' p.2 = N} = ↑((antidiagonal N).biUnion F) := by
    ext p
    simp only [Set.mem_ofPred_eq, coe_biUnion, Set.mem_iUnion, mem_coe, mem_antidiagonal,
      hF, mem_product, Set.Finite.mem_toFinset, exists_prop, Prod.exists]
    constructor
    · intro h
      refine ⟨(e p.1).toNat, (e' p.2).toNat, ?_, ?_, ?_⟩
      · have := he p.1; have := he' p.2; omega
      · have := he p.1; omega
      · have := he' p.2; omega
    · rintro ⟨i, j, hij, hi, hj⟩
      rw [hi, hj]; exact_mod_cast hij
  rw [hset, finsum_mem_coe_finset, sum_biUnion]
  · refine sum_congr rfl fun ij _ ↦ ?_
    rw [coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
      finsum_mem_eq_finite_toFinset_sum _ (hf' _), sum_mul_sum, ← sum_product']
  · intro ij _ kl _ hne
    simp only [Function.onFun, hF]
    rw [Finset.disjoint_left]
    rintro p hp hp'
    simp only [mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp hp'
    apply hne
    ext
    · exact_mod_cast hp.1.symm.trans hp'.1
    · exact_mod_cast hp.2.symm.trans hp'.2

/-- Substituting `X ↦ X^d` multiplies the exponent by `d`. -/
theorem expand_ser (d : ℕ) (hd : d ≠ 0) (e : ι → ℤ) (w : ι → ℤ) (he : ∀ v, 0 ≤ e v) :
    expand d hd (ser e w) = ser (fun v ↦ d * e v) w := by
  ext N
  rw [coeff_expand, coeff_ser]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), coeff_ser]
    refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Set.mem_ofPred_eq, Nat.cast_mul]
    constructor
    · intro h; rw [h]
    · intro h; exact mul_left_cancel₀ (by exact_mod_cast hd) h
  · symm
    refine finsum_mem_of_eqOn_zero fun v hv ↦ ?_
    have hv' : (d : ℤ) * e v = N := by simpa using hv
    exfalso
    apply h
    have := he v
    refine ⟨(e v).toNat, ?_⟩
    have : ((N : ℕ) : ℤ) = d * (e v).toNat := by rw [← hv', Int.toNat_of_nonneg this]
    exact_mod_cast this

/-- Multiplying by `X^c` adds `c` to the exponent. -/
theorem X_pow_mul_ser (c : ℕ) (e : ι → ℤ) (w : ι → ℤ) (he : ∀ v, 0 ≤ e v) :
    X ^ c * ser e w = ser (fun v ↦ c + e v) w := by
  ext N
  rw [coeff_X_pow_mul', coeff_ser]
  split_ifs with h
  · rw [coeff_ser]
    refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Set.mem_ofPred_eq, Nat.cast_sub h]
    omega
  · symm
    refine finsum_mem_of_eqOn_zero fun v hv ↦ ?_
    have hv' : (c : ℤ) + e v = N := by simpa using hv
    exfalso
    have := he v
    omega

/-! ### Finite fibres -/

theorem finFib_of_bound (e : ℤ → ℤ) (hb : ∀ a, |a| ≤ e a + 1) : FinFib e := by
  intro N
  refine (Set.finite_Icc (-(N + 1)) (N + 1)).subset fun a ha ↦ ?_
  simp only [Set.mem_ofPred_eq] at ha
  have := hb a
  rw [ha] at this
  exact Set.mem_Icc.mpr (abs_le.mp this)

theorem finFib_nat_of_bound (e : ℕ → ℤ) (hb : ∀ a : ℕ, (a : ℤ) ≤ e a + 1) : FinFib e := by
  intro N
  refine (Set.finite_le_nat (N + 1).toNat).subset fun a ha ↦ ?_
  simp only [Set.mem_ofPred_eq] at ha ⊢
  have := hb a
  omega

theorem finFib_prod (e : ι → ℤ) (e' : κ → ℤ) (he : ∀ v, 0 ≤ e v) (he' : ∀ u, 0 ≤ e' u)
    (hf : FinFib e) (hf' : FinFib e') : FinFib (fun p : ι × κ ↦ e p.1 + e' p.2) := by
  intro N
  refine (((Set.finite_Icc 0 N).biUnion fun i _ ↦ hf i).prod
    ((Set.finite_Icc 0 N).biUnion fun j _ ↦ hf' j)).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp
  have h1 := he p.1
  have h2 := he' p.2
  simp only [Set.mem_prod, Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, exists_prop]
  exact ⟨⟨e p.1, ⟨h1, by omega⟩, rfl⟩, ⟨e' p.2, ⟨h2, by omega⟩, rfl⟩⟩

theorem abs_le_tri_add_one (a : ℤ) : |a| ≤ tri a + 1 := by
  have := two_mul_tri a
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (a - 1), sq_nonneg (a - 2)]
  · rw [abs_of_neg h]; nlinarith

theorem abs_le_pen_add_one (c : ℤ) : |c| ≤ pen c + 1 := by
  have := two_mul_pen c
  rcases le_or_gt 0 c with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (c - 1), sq_nonneg c]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (c + 1), sq_nonneg c]

theorem finFib_tri : FinFib tri := finFib_of_bound _ abs_le_tri_add_one

theorem finFib_pen : FinFib pen := finFib_of_bound _ abs_le_pen_add_one

/-! ### Euler's pentagonal series -/

/-- **Euler's series** `P = Σ_c (−1)^c X^{c(3c−1)/2}` as a lattice series on `ℤ`. -/
theorem pentagonalSeries_eq_ser : pentagonalSeries ℤ = ser pen sg := by
  ext n
  rw [coeff_ser]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    have hfib : {c | pen c = (pentagonal k : ℤ)} = {k} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hk : (pentagonal k : ℤ) = pen k := by
        rw [pentagonal_def]
        exact Int.toNat_of_nonneg (pen_nonneg k)
      rw [hk]
      constructor
      · intro h
        apply pentagonal_injective
        rw [pentagonal_def, pentagonal_def]
        exact congrArg Int.toNat h
      · rintro rfl; rfl
    rw [hfib, finsum_mem_singleton, coeff_pentagonalSeries_pentagonal]
    rfl
  · rw [coeff_pentagonalSeries_eq_zero ℤ hn]
    symm
    refine finsum_mem_of_eqOn_zero fun c hc ↦ ?_
    simp only [Set.mem_ofPred_eq] at hc
    exfalso
    apply hn
    refine ⟨c, ?_⟩
    rw [pentagonal_def]
    show (pen c).toNat = n
    rw [hc]; simp

/-! ### Jacobi's identity -/

open Triple in
/-- The theta side of Jacobi's identity for `x = X`, truncated. -/
noncomputable def jacSum (M : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ range (2 * (M + 1) + 1),
    (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ obDist M j)

open Triple in
theorem term_dvd1 (M j e : ℕ) (he : M + 1 ≤ e + 2 * (min j (2 * (M + 1) - j) + 1)) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣ X ^ e * U (X : ℤ⟦X⟧) M j - X ^ e := by
  obtain ⟨c, hc⟩ := dvd_U_sub_one (X : ℤ⟦X⟧) M j
  have : X ^ e * U (X : ℤ⟦X⟧) M j - X ^ e = X ^ (e + 2 * (min j (2 * (M + 1) - j) + 1)) * c := by
    rw [pow_add]
    linear_combination (X ^ e : ℤ⟦X⟧) * hc
  rw [this]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ he) _

open Triple in
theorem jacobi_cong1 (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (-1) ^ (M + 1) * (E (X : ℤ⟦X⟧) (2 * (M + 1)) * E X (M + 1) * E X M) - jacSum M := by
  rw [jacobi_finite (X : ℤ⟦X⟧) X_ne_zero M, jacSum, ← sum_sub_distrib]
  refine dvd_sum fun j hj ↦ ?_
  have hj' : j ≤ 2 * (M + 1) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← mul_sub, ← mul_sub]
  refine Dvd.dvd.mul_left (Dvd.dvd.mul_left (term_dvd1 M j _ ?_) _) _
  have h1 := natAbs_le_of_le hj'
  have h2 := obDist_ge M j
  nlinarith [sq_nonneg ((((j : ℤ) - (M + 1)).natAbs : ℤ) - 2),
    Nat.zero_le ((j : ℤ) - (M + 1)).natAbs]

open Triple in
/-- `P(X²)³ ≡ (−1)^{M+1}·(theta side) (mod X^{M+1})`. -/
theorem pent_cube_cong (M : ℕ) :
    (X : ℤ⟦X⟧) ^ (M + 1) ∣
      (expand 2 two_ne_zero (pentagonalSeries ℤ)) ^ 3 - (-1) ^ (M + 1) * jacSum M := by
  set I : Ideal ℤ⟦X⟧ := Ideal.span {(X : ℤ⟦X⟧) ^ (M + 1)} with hI
  set π := Ideal.Quotient.mk I with hπ
  have key : ∀ {a b : ℤ⟦X⟧} {n : ℕ}, M + 1 ≤ n → (X : ℤ⟦X⟧) ^ n ∣ a - b → π a = π b := by
    intro a b n hn h
    rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ hn).trans h
  set e2 := expand 2 two_ne_zero (pentagonalSeries ℤ) with he2
  have hE : ∀ n, (X : ℤ⟦X⟧) ^ (n + 1) ∣ e2 - E (X : ℤ⟦X⟧) n := fun n ↦ by
    rw [E_X]; exact expand_pent_trunc 2 two_ne_zero n
  have ha : π e2 = π (E X (2 * (M + 1))) := key (by omega) (hE _)
  have hb : π e2 = π (E X (M + 1)) := key (by omega) (hE _)
  have hc : π e2 = π (E X M) := key (by omega) (hE _)
  have hJ : π ((-1) ^ (M + 1) * (E (X : ℤ⟦X⟧) (2 * (M + 1)) * E X (M + 1) * E X M)) =
      π (jacSum M) := key le_rfl (jacobi_cong1 M)
  have goal : π (e2 ^ 3) = π ((-1) ^ (M + 1) * jacSum M) := by
    rw [map_mul (π) _ (jacSum M), ← hJ]
    simp only [map_mul, map_pow, map_neg, map_one, ← ha, ← hb, ← hc]
    have h1 : ((-1 : ℤ⟦X⟧ ⧸ I) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow, show ((-1 : ℤ⟦X⟧ ⧸ I) * -1) = 1 by ring, one_pow]
    linear_combination (-(π e2 ^ 3)) * h1
  rw [hπ, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at goal
  exact goal

open Triple in
theorem coeff_jacSum (M d : ℕ) :
    coeff d (jacSum M) = ∑ j ∈ range (2 * (M + 1) + 1),
      if obDist M j = d then ((j : ℤ) - (M + 1)) * (-1) ^ j else 0 := by
  rw [jacSum, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hc : ∀ v : ℤ, ((v : ℤ) : ℤ⟦X⟧) = C v := fun v ↦ (eq_intCast (C : ℤ →+* ℤ⟦X⟧) _).symm
  rw [show (((j : ℤ) - (M + 1) : ℤ) : ℤ⟦X⟧) * ((-1) ^ j * X ^ obDist M j) =
      C (((j : ℤ) - (M + 1)) * (-1) ^ j) * X ^ obDist M j by
    rw [hc, map_mul, map_pow, map_neg, map_one]; ring, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

open Triple in
/-- The finite theta sum is the fibre sum of `Σ (−1)^a a X^{a(a−1)}`, up to the sign `−(−1)^{M+1}`. -/
theorem jac_fibre (M d : ℕ) (hd : d ≤ M) :
    (∑ j ∈ range (2 * (M + 1) + 1),
      if obDist M j = d then ((j : ℤ) - (M + 1)) * (-1) ^ j else 0) =
      -(-1) ^ (M + 1) * ∑ᶠ a ∈ {a : ℤ | 2 * tri a = d}, sg a * a := by
  have hfin : {a : ℤ | 2 * tri a = d}.Finite := by
    refine (finFib_tri (d / 2 : ℕ)).subset fun a ha ↦ ?_
    simp only [Set.mem_ofPred_eq] at ha ⊢
    omega
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← sum_filter, mul_sum]
  refine sum_nbij' (fun j ↦ (M + 1 : ℤ) - j) (fun a ↦ ((M + 1 : ℤ) - a).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [two_mul_tri, ← hj.2, obDist]
    have h0 : (0 : ℤ) ≤ ((j : ℤ) - (M + 1)) * ((j : ℤ) - (M + 1) + 1) := by
      rcases le_or_gt 0 ((j : ℤ) - (M + 1)) with h | h <;> nlinarith
    rw [Int.natCast_natAbs, abs_of_nonneg h0]
    ring
  · intro a ha
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
    simp only [mem_filter, mem_range]
    rw [two_mul_tri] at ha
    have hb1 : a ≤ M + 1 := by nlinarith
    have hb2 : -(M + 1 : ℤ) ≤ a := by nlinarith
    refine ⟨by omega, ?_⟩
    rw [obDist]
    have hj : (((M + 1 : ℤ) - a).toNat : ℤ) = M + 1 - a := Int.toNat_of_nonneg (by omega)
    rw [hj]
    have : ((M + 1 - a : ℤ) - (M + 1)) * ((M + 1 - a : ℤ) - (M + 1) + 1) = a * (a - 1) := by ring
    rw [this, ha]
    simp
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp
  · intro a ha
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
    rw [two_mul_tri] at ha
    have hb1 : a ≤ M + 1 := by nlinarith
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    have hs : sg ((M + 1 : ℤ) - j) = (-1) ^ (M + 1) * (-1) ^ j := by
      rw [sg_sub, show ((M : ℤ) + 1) = ((M + 1 : ℕ) : ℤ) by push_cast; ring, sg_natCast,
        sg_natCast]
    rw [hs]
    have h1 : ((-1 : ℤ) ^ (M + 1)) * (-1) ^ (M + 1) = 1 := by
      rw [← mul_pow]; simp
    linear_combination (-(((j : ℤ) - (M + 1)) * (-1) ^ j)) * h1

/-- **Jacobi's identity**: `P³ = −Σ_{a ∈ ℤ} (−1)^a·a·X^{a(a−1)/2}`. -/
theorem pentagonalSeries_pow_three :
    pentagonalSeries ℤ ^ 3 = -ser tri (fun a ↦ sg a * a) := by
  ext n
  have h1 := (X_pow_dvd_iff.mp (pent_cube_cong (2 * n))) (2 * n) (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at h1
  have hm : ((-1 : ℤ⟦X⟧) ^ (2 * n + 1)) = C ((-1 : ℤ) ^ (2 * n + 1)) := by simp
  rw [hm, coeff_C_mul, coeff_jacSum, jac_fibre _ _ le_rfl] at h1
  have hL : coeff n (pentagonalSeries ℤ ^ 3) =
      coeff (2 * n) ((expand 2 two_ne_zero (pentagonalSeries ℤ)) ^ 3) := by
    rw [← map_pow, coeff_expand_mul]
  have hR : coeff n (-ser tri (fun a ↦ sg a * a)) =
      -∑ᶠ a ∈ {a : ℤ | 2 * tri a = ((2 * n : ℕ) : ℤ)}, sg a * a := by
    rw [map_neg, ← coeff_expand_mul 2 two_ne_zero, expand_ser 2 two_ne_zero _ _ tri_nonneg,
      coeff_ser]
    simp only [Nat.cast_ofNat]
  rw [hL, h1, hR]
  have hs : ((-1 : ℤ) ^ (2 * n + 1)) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [hs]
  ring

end TauTrack.CMCurves.Lattice
