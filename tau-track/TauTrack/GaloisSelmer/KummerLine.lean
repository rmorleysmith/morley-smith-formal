module

public import TauTrack.GaloisSelmer.KummerPlane
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The Selmer line inside the `ω⁻³` plane (S74 §3j)

`KummerPlane.lean` shows that `H¹(G_{ℚ,S}, κ(ω⁻³))` is a plane spanned by the Kummer classes
`c₁`, `c₂` of two `ω⁴`-eigen `S`-units `W₁`, `W₂` of `ℚ(μ_ℓ)`. This file locates the Selmer group
strict at `ℓ` inside it: if `W₂ W₁ˣ gˡ = 1 + ℓ (1 − ζ)² β(ζ) + ℓ² r(ζ)` with `β`, `r` integral, then
`[x c₁ + c₂]` is locally trivial at `ℓ`, and the strict Selmer group is the line it spans.

## Main results

* `eq_of_norm_pow_sub_one_lt`: in an ultrametric field with a primitive `ℓ`-th root `ζ`, a
  norm-preserving automorphism fixing `ζ` and `Vˡ` fixes `V` once `‖Vˡ − 1‖ < ‖1 − ζ‖ˡ`. This
  replaces Hensel's lemma for `U^{(1)ℓ} ⊇ U^{(ℓ+1)}`.
* `norm_sub_one_lt_of_eq`: `u = 1 + ℓ (1 − ζ)² b + ℓ² c` with `‖b‖, ‖c‖ ≤ 1` gives that bound.
* `lEval_lKummer`, `exists_kummerW_mul_pow_eq`: `kummerW` computed on lists of residues modulo `ℓ²`
  and `ζˡ − 1`, so that the congruence is a kernel `decide`.
* `exists_eq_coboundary_of_ker`: a cocycle vanishing on the kernel of a character of finite exponent
  `e`, `e ≠ 0` in `κ`, is a coboundary.
* `norm_natCast_lt_one_sepClosure`: `‖ℓ‖ < 1` on `ℚ_ℓˢ` for TauCeti's spectral norm.
* `charLocalRes_eq_zero_of_congr`: the Kummer class of such a `V` restricts to zero at `ℓ`.
* `selmerH1_strictAtCond_eq_zmultiples`: the strict Selmer group is `⟨[x c₁ + c₂]⟩`, of order `ℓ`.

The examples (`ℓ = 13`, `x = 3`; `ℓ = 61`, `x = 31`) are in `KummerLineData.lean`.
-/

@[expose] public section

open NumberField TauCeti TauCeti.RestrictedRamification TauCeti.ContCohomology IsDedekindDomain
  IsCyclotomicExtension.Rat
open scoped Pointwise IntermediateField

namespace TauTrack.GaloisSelmer

/-! ## Roots of unity in an ultrametric field -/

section Ultra

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

omit [IsUltrametricDist M] in
theorem norm_eq_one_of_pow_eq_one {μ : M} {n : ℕ} (hn : n ≠ 0) (h : μ ^ n = 1) : ‖μ‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this

theorem norm_one_sub_le_one {μ : M} (hμ : ‖μ‖ ≤ 1) : ‖1 - μ‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hμ])

/-- `‖1 − μ^k‖ ≤ ‖1 − μ‖` for `‖μ‖ ≤ 1`. -/
theorem norm_one_sub_pow_le {μ : M} (hμ : ‖μ‖ ≤ 1) (k : ℕ) : ‖1 - μ ^ k‖ ≤ ‖1 - μ‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hμ

/-- For a primitive `ℓ`-th root `ζ` and `k` prime to `ℓ`, `‖1 − ζ^k‖ = ‖1 − ζ‖`. -/
theorem norm_one_sub_pow_eq {ℓ : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ ℓ) (hℓ : ℓ ≠ 0) {k : ℕ}
    (hk : k.Coprime ℓ) : ‖1 - ζ ^ k‖ = ‖1 - ζ‖ := by
  have : NeZero ℓ := ⟨hℓ⟩
  have h1 : ‖ζ‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hℓ hζ.pow_eq_one).le
  refine le_antisymm (norm_one_sub_pow_le h1 k) ?_
  have hk' := hζ.pow_of_coprime k hk
  obtain ⟨i, -, hi⟩ := hk'.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have h2 : ‖ζ ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1
  calc ‖1 - ζ‖ = ‖1 - (ζ ^ k) ^ i‖ := by rw [hi]
    _ ≤ ‖1 - ζ ^ k‖ := norm_one_sub_pow_le h2 i

/-- **A Galois element fixing `ζ` fixes a root close to `1`.** Let `h` be a norm-preserving
automorphism of an ultrametric field fixing a primitive `ℓ`-th root `ζ`, `ℓ` prime. If `V^ℓ` is
fixed by `h` and `‖V^ℓ − 1‖ < ‖1 − ζ‖^ℓ`, then `h V = V`.

The `ℓ` roots `ζ^k` are at mutual distance `‖1 − ζ‖`; the product `∏ (V − ζ^k) = V^ℓ − 1` forces
one of them within `< ‖1 − ζ‖` of `V`, and `h V = ζ^j V` stays that close only for `j = 0`. -/
theorem eq_of_norm_pow_sub_one_lt {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : M} (hζ : IsPrimitiveRoot ζ ℓ)
    (h : M ≃+* M) (hh : ∀ x, ‖h x‖ = ‖x‖) (hhζ : h ζ = ζ) {V : M} (hV : h (V ^ ℓ) = V ^ ℓ)
    (hlt : ‖V ^ ℓ - 1‖ < ‖1 - ζ‖ ^ ℓ) : h V = V := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have : NeZero ℓ := ⟨hℓ0⟩
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hℓ0 hζ.pow_eq_one
  have hl1 : ‖1 - ζ‖ ≤ 1 := norm_one_sub_le_one hζ1.le
  -- one `ℓ`-th root of unity is within `‖1 − ζ‖` of `V`
  obtain ⟨μ, hμ, hVμ⟩ : ∃ μ ∈ Polynomial.nthRootsFinset ℓ (1 : M), ‖V - μ‖ < ‖1 - ζ‖ := by
    by_contra hcon
    push Not at hcon
    have hprod := hζ.pow_sub_pow_eq_prod_sub_mul V 1 hℓ.pos
    rw [one_pow] at hprod
    have : ‖1 - ζ‖ ^ ℓ ≤ ‖V ^ ℓ - 1‖ := by
      rw [hprod, norm_prod]
      calc ‖1 - ζ‖ ^ ℓ = ∏ _x ∈ Polynomial.nthRootsFinset ℓ (1 : M), ‖1 - ζ‖ := by
            rw [Finset.prod_const, hζ.card_nthRootsFinset]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x hx ↦ by
            simpa using hcon x hx
    exact (lt_irrefl _ (this.trans_lt hlt))
  have hμℓ : μ ^ ℓ = 1 := (Polynomial.mem_nthRootsFinset hℓ.pos 1).1 hμ
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμℓ
  have hμ1 : ‖ζ ^ i‖ = 1 := by rw [norm_pow, hζ1, one_pow]
  -- `‖V‖ = 1`
  have hV1 : ‖V‖ = 1 := by
    have hne : ‖V - ζ ^ i‖ ≠ ‖ζ ^ i‖ := by rw [hμ1]; exact (hVμ.trans_le hl1).ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel, hμ1, max_eq_right (hVμ.trans_le hl1).le] at this
    exact this
  have hV0 : V ≠ 0 := by rintro rfl; simp at hV1
  -- `h V = ζ^j V`
  have hpow : (h V / V) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, hV, div_self (pow_ne_zero _ hV0)]
  obtain ⟨j, hjℓ, hj⟩ := hζ.eq_pow_of_pow_eq_one hpow
  have hhV : h V = ζ ^ j * V := by rw [hj, div_mul_cancel₀ _ hV0]
  -- `h V` is as close to `ζ^i` as `V` is
  have hhμ : h (ζ ^ i) = ζ ^ i := by rw [map_pow, hhζ]
  have hclose : ‖h V - ζ ^ i‖ < ‖1 - ζ‖ := by
    rw [← hhμ, ← map_sub, hh]; exact hVμ
  have hdiff : ‖(ζ ^ j - 1) * V‖ < ‖1 - ζ‖ := by
    have : (ζ ^ j - 1) * V = (h V - ζ ^ i) + (ζ ^ i - V) := by rw [hhV]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hclose ?_)
    rw [norm_sub_rev]; exact hVμ
  rw [norm_mul, hV1, mul_one, norm_sub_rev] at hdiff
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hhV, pow_zero, one_mul]
  · have hcop : j.Coprime ℓ := (Nat.coprime_of_lt_prime hj0.ne' hjℓ hℓ).symm
    exact absurd (norm_one_sub_pow_eq hζ hℓ0 hcop) hdiff.ne

/-- `‖ℓ‖ = ‖1 − ζ‖^{ℓ−1}` for a primitive `ℓ`-th root `ζ`, `ℓ` prime. -/
theorem norm_natCast_eq_norm_one_sub_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : M}
    (hζ : IsPrimitiveRoot ζ ℓ) : ‖(ℓ : M)‖ = ‖1 - ζ‖ ^ (ℓ - 1) := by
  have hℓ' : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ.one_le
  have hζ' : IsPrimitiveRoot ζ (ℓ - 1 + 1) := hℓ' ▸ hζ
  have h := congrArg norm hζ'.prod_pow_sub_one_eq_order
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod] at h
  have hcast : ((ℓ - 1 : ℕ) : M) + 1 = (ℓ : M) := by
    rw [Nat.cast_sub hℓ.one_le, Nat.cast_one, sub_add_cancel]
  rw [hcast] at h
  rw [← h]
  symm
  calc ‖1 - ζ‖ ^ (ℓ - 1) = ∏ _k ∈ Finset.range (ℓ - 1), ‖1 - ζ‖ := by
        rw [Finset.prod_const, Finset.card_range]
    _ = _ := Finset.prod_congr rfl fun k hk ↦ ?_
  rw [norm_sub_rev (ζ ^ (k + 1))]
  have hk' : k + 1 < ℓ := by rw [Finset.mem_range] at hk; omega
  exact (norm_one_sub_pow_eq hζ hℓ.ne_zero
    (Nat.coprime_of_lt_prime k.succ_ne_zero hk' hℓ).symm).symm

/-- **The congruence `u ≡ 1 (mod ℓ(1 − ζ)²)` in norms.** If `u = 1 + ℓ(1 − ζ)²b + ℓ²c` with
`‖b‖, ‖c‖ ≤ 1` and `‖ℓ‖ < 1`, `ℓ` an odd prime, then `‖u − 1‖ < ‖1 − ζ‖^ℓ`. -/
theorem norm_sub_one_lt_of_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {ζ : M}
    (hζ : IsPrimitiveRoot ζ ℓ) (hℓ1 : ‖(ℓ : M)‖ < 1) {u b c : M} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hu : u = 1 + ℓ * (1 - ζ) ^ 2 * b + ℓ ^ 2 * c) : ‖u - 1‖ < ‖1 - ζ‖ ^ ℓ := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hN := norm_natCast_eq_norm_one_sub_pow hℓ hζ
  set r := ‖1 - ζ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (hζ.ne_one hℓ.one_lt).symm)
  have hr1 : r < 1 := by
    rw [hN] at hℓ1
    exact (pow_lt_one_iff_of_nonneg hr0.le (by omega)).1 hℓ1
  have e1 : ‖(ℓ : M) * (1 - ζ) ^ 2 * b‖ ≤ r ^ (ℓ + 1) := by
    rw [norm_mul, norm_mul, norm_pow, hN, ← hr, ← pow_add, show ℓ - 1 + 2 = ℓ + 1 by omega]
    exact mul_le_of_le_one_right (pow_nonneg hr0.le _) hb
  have e2 : ‖(ℓ : M) ^ 2 * c‖ ≤ r ^ (ℓ + 1) := by
    rw [norm_mul, norm_pow, hN, ← pow_mul]
    refine (mul_le_of_le_one_right (pow_nonneg hr0.le _) hc).trans ?_
    exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have : u - 1 = (ℓ : M) * (1 - ζ) ^ 2 * b + (ℓ : M) ^ 2 * c := by rw [hu]; ring
  rw [this]
  exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 e2)).trans_lt
    (pow_lt_pow_right_of_lt_one₀ hr0 hr1 (Nat.lt_succ_self ℓ))

end Ultra

/-! ## Arithmetic modulo `ℓ²` on coefficient lists

Elements of `𝓞 F₀ ⧸ (ℓ²)` are computed as lists of residues, cyclically modulo `x^ℓ − 1`, by
functions the kernel evaluates. `lEval` reads a list back as `∑ aᵢ tⁱ`. -/

section Lists

/-- Coefficientwise sum. -/
def lAdd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: lAdd as bs

/-- Scalar multiple. -/
def lSmul (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (c * a) :: lSmul c as

/-- Polynomial product. -/
def lMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => lAdd (lSmul a b) (0 :: lMul as b)

/-- Coefficients modulo `m`. -/
def lMod (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (a % m) :: lMod m as

/-- Fold modulo `x^n − 1`, `k` blocks deep. -/
def lFold (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => a
  | k + 1, a => lAdd (a.take n) (lFold n k (a.drop n))

/-- Product modulo `x^n − 1` and `m`. -/
def lMulMod (n m : ℕ) (a b : List ℕ) : List ℕ :=
  lMod m (lFold n 2 (lMul a b))

/-- `a^e` by squaring, `k` bits deep. -/
def lPow (n m : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => [1]
  | k + 1, a, e =>
    if e % 2 = 1 then lMulMod n m a (lPow n m k (lMulMod n m a a) (e / 2))
    else lPow n m k (lMulMod n m a a) (e / 2)

/-- The list of `P(x^c)` modulo `x^n − 1` and `m`. -/
def lSparse (n m : ℕ) (P : List (ℤ × ℕ)) (c : ℕ) : List ℕ :=
  P.foldr (fun p acc ↦ lAdd (List.replicate (p.2 * c % n) 0 ++ [(p.1 % (m : ℤ)).toNat]) acc) []

/-- The exponent `(c⁻¹)^a` of `kummerW`, as a natural number. -/
def lExpo (ℓ a c : ℕ) : ℕ := (((c : ZMod ℓ)⁻¹) ^ a).val

/-- `kummerW ℓ a P` as a list modulo `x^ℓ − 1` and `m`. -/
def lKummer (ℓ m a : ℕ) (P : List (ℤ × ℕ)) : List ℕ :=
  (List.range' 1 (ℓ - 1)).foldr
    (fun c acc ↦ lMulMod ℓ m (lPow ℓ m 8 (lSparse ℓ m P c) (lExpo ℓ a c)) acc) [1]

variable {R : Type*} [CommRing R]

/-- `∑ aᵢ tⁱ`. -/
def lEval (a : List ℕ) (t : R) : R :=
  a.foldr (fun (c : ℕ) (acc : R) ↦ (c : R) + t * acc) 0

@[simp] theorem lEval_nil (t : R) : lEval [] t = 0 := rfl

@[simp] theorem lEval_cons (c : ℕ) (a : List ℕ) (t : R) :
    lEval (c :: a) t = c + t * lEval a t := rfl

theorem lEval_lAdd (a b : List ℕ) (t : R) : lEval (lAdd a b) t = lEval a t + lEval b t := by
  induction a generalizing b with
  | nil => simp [lAdd]
  | cons x as ih =>
    cases b with
    | nil => simp [lAdd]
    | cons y bs => simp only [lAdd, lEval_cons, ih, Nat.cast_add]; ring

theorem lEval_lSmul (c : ℕ) (a : List ℕ) (t : R) : lEval (lSmul c a) t = c * lEval a t := by
  induction a with
  | nil => simp [lSmul]
  | cons x as ih => simp only [lSmul, lEval_cons, ih, Nat.cast_mul]; ring

theorem lEval_lMul (a b : List ℕ) (t : R) : lEval (lMul a b) t = lEval a t * lEval b t := by
  induction a with
  | nil => simp [lMul]
  | cons x as ih => simp only [lMul, lEval_lAdd, lEval_lSmul, lEval_cons, ih, Nat.cast_zero]; ring

theorem lEval_lMod {m : ℕ} (hm : (m : R) = 0) (a : List ℕ) (t : R) :
    lEval (lMod m a) t = lEval a t := by
  induction a with
  | nil => simp [lMod]
  | cons x as ih =>
    simp only [lMod, lEval_cons, ih]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div x m]
    rw [Nat.cast_add, Nat.cast_mul, hm, zero_mul, add_zero]

theorem lEval_append (a b : List ℕ) (t : R) :
    lEval (a ++ b) t = lEval a t + t ^ a.length * lEval b t := by
  induction a with
  | nil => simp
  | cons x as ih => simp only [List.cons_append, lEval_cons, ih, List.length_cons]; ring

theorem lEval_lFold {n : ℕ} {t : R} (ht : t ^ n = 1) (k : ℕ) (a : List ℕ) :
    lEval (lFold n k a) t = lEval a t := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [lFold, lEval_lAdd, ih]
    conv_rhs => rw [← List.take_append_drop n a]
    rw [lEval_append]
    rcases le_or_gt n a.length with h | h
    · rw [List.length_take_of_le h, ht, one_mul]
    · rw [List.drop_eq_nil_of_le h.le]; simp

theorem lEval_lMulMod {n m : ℕ} {t : R} (ht : t ^ n = 1) (hm : (m : R) = 0) (a b : List ℕ) :
    lEval (lMulMod n m a b) t = lEval a t * lEval b t := by
  rw [lMulMod, lEval_lMod hm, lEval_lFold ht, lEval_lMul]

theorem lEval_lPow {n m : ℕ} {t : R} (ht : t ^ n = 1) (hm : (m : R) = 0) (k : ℕ) (a : List ℕ)
    (e : ℕ) (he : e < 2 ^ k) : lEval (lPow n m k a e) t = lEval a t ^ e := by
  induction k generalizing a e with
  | zero =>
    have : e = 0 := by simpa using he
    subst this; simp [lPow]
  | succ k ih =>
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have hsq := lEval_lMulMod ht hm a a
    rw [lPow]
    split_ifs with hodd
    · rw [lEval_lMulMod ht hm, ih _ _ he2, hsq, ← pow_two, ← pow_mul, ← pow_succ']
      congr 1; omega
    · rw [ih _ _ he2, hsq, ← pow_two, ← pow_mul]
      congr 1; omega

theorem lEval_replicate_zero_append (k x : ℕ) (t : R) :
    lEval (List.replicate k 0 ++ [x]) t = t ^ k * x := by
  rw [lEval_append, List.length_replicate]
  have : lEval (List.replicate k 0) t = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [this]

theorem intCast_toNat_emod {m : ℕ} (hm0 : 0 < m) (hm : (m : R) = 0) (z : ℤ) :
    (((z % (m : ℤ)).toNat : ℕ) : R) = (z : R) := by
  have h0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm0.ne')
  have : (((z % (m : ℤ)).toNat : ℕ) : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg h0
  rw [← Int.cast_natCast, this, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hm,
    zero_mul, sub_zero]

theorem lEval_lSparse {n m : ℕ} {t : R} (ht : t ^ n = 1) (hm0 : 0 < m) (hm : (m : R) = 0)
    (P : List (ℤ × ℕ)) (c : ℕ) : lEval (lSparse n m P c) t = evalSparse P (t ^ c) := by
  induction P with
  | nil => simp [lSparse, evalSparse]
  | cons p P ih =>
    have ih' : lEval (lSparse n m P c) t = evalSparse P (t ^ c) := ih
    simp only [lSparse, List.foldr_cons] at ih' ⊢
    rw [lEval_lAdd, ih', lEval_replicate_zero_append, intCast_toNat_emod hm0 hm]
    simp only [evalSparse, List.map_cons, List.sum_cons]
    have hk : t ^ (p.2 * c % n) = (t ^ c) ^ p.2 := by
      rw [← pow_mul, mul_comm c p.2]
      conv_rhs => rw [← Nat.div_add_mod (p.2 * c) n, pow_add, pow_mul, ht, one_pow, one_mul]
    rw [hk]
    ring

theorem lEval_foldr_lKummer {ℓ m : ℕ} {t : R} (ht : t ^ ℓ = 1) (hm0 : 0 < m) (hm : (m : R) = 0)
    (a : ℕ) (P : List (ℤ × ℕ)) (hexp : ∀ c, lExpo ℓ a c < 2 ^ 8) (L : List ℕ) :
    lEval (L.foldr (fun c acc ↦ lMulMod ℓ m (lPow ℓ m 8 (lSparse ℓ m P c) (lExpo ℓ a c)) acc)
      [1]) t = (L.map fun c ↦ evalSparse P (t ^ c) ^ lExpo ℓ a c).prod := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.foldr_cons, lEval_lMulMod ht hm, lEval_lPow ht hm _ _ _ (hexp c),
      lEval_lSparse ht hm0 hm, ih, List.map_cons, List.prod_cons]

/-- The product defining `kummerW`, over the integers `1, …, ℓ − 1`. -/
theorem kummerW_eq_prod_range' {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (a : ℕ) (P : List (ℤ × ℕ)) (t : R) :
    kummerW ℓ a P t =
      ((List.range' 1 (ℓ - 1)).map fun c ↦ evalSparse P (t ^ c) ^ lExpo ℓ a c).prod := by
  have hIco : ((List.range' 1 (ℓ - 1)).map fun c ↦ evalSparse P (t ^ c) ^ lExpo ℓ a c).prod =
      ∏ c ∈ Finset.Ico 1 ℓ, evalSparse P (t ^ c) ^ lExpo ℓ a c := by
    rw [Finset.prod_eq_multiset_prod]
    rfl
  rw [hIco, kummerW]
  refine Finset.prod_nbij' (fun c ↦ (c : ZMod ℓ).val)
    (fun k ↦ if h : (k : ZMod ℓ) ≠ 0 then Units.mk0 _ h else 1) ?_ ?_ ?_ ?_ ?_
  · intro c _
    rw [Finset.mem_Ico]
    refine ⟨Nat.one_le_iff_ne_zero.2 ?_, ZMod.val_lt _⟩
    rw [Ne, ZMod.val_eq_zero]
    exact c.ne_zero
  · intro _ _; exact Finset.mem_univ _
  · intro c _
    have hc : (((c : ZMod ℓ).val : ℕ) : ZMod ℓ) ≠ 0 := by
      rw [ZMod.natCast_zmod_val]; exact c.ne_zero
    simp only [ne_eq, hc, not_false_eq_true, ↓reduceDIte]
    ext
    simp
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
    simp only [ne_eq, hk0, not_false_eq_true, ↓reduceDIte, Units.val_mk0]
    exact ZMod.val_natCast_of_lt hk.2
  · intro c _
    simp only [lExpo, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]

theorem lEval_lKummer {ℓ m : ℕ} [Fact ℓ.Prime] {t : R} (ht : t ^ ℓ = 1) (hm0 : 0 < m)
    (hm : (m : R) = 0) (hℓ : ℓ ≤ 2 ^ 8) (a : ℕ) (P : List (ℤ × ℕ)) :
    lEval (lKummer ℓ m a P) t = kummerW ℓ a P t := by
  rw [kummerW_eq_prod_range', lKummer]
  exact lEval_foldr_lKummer ht hm0 hm a P (fun c ↦ (ZMod.val_lt _).trans_le hℓ) _

end Lists

section Transfer

variable {R : Type*} [CommRing R]

theorem map_lEval {R' F : Type*} [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] (f : F)
    (a : List ℕ) (t : R) : f (lEval a t) = lEval a (f t) := by
  induction a with
  | nil => simp
  | cons c a ih => simp [ih]

theorem map_eval₂_int {R' : Type*} [CommRing R'] (f : R →+* R') (x : R) (r : Polynomial ℤ) :
    f (r.eval₂ (Int.castRingHom R) x) = r.eval₂ (Int.castRingHom R') (f x) := by
  rw [Polynomial.hom_eval₂, RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom R')]

/-- **The list identity read in a ring.** If the kernel-checked list identity holds, then in any
ring with `t ^ ℓ = 1` and `ℓ² = 0`, `W₂ W₁ˣ gˡ = 1 + ℓ (1 − t)² β(t)`. -/
theorem kummerW_mul_pow_eq_of_lists {ℓ m : ℕ} [Fact ℓ.Prime] {t : R} (ht : t ^ ℓ = 1)
    (hm0 : 0 < m) (hm : (m : R) = 0) (hℓ : ℓ < 2 ^ 6) {P₁ P₂ : List (ℤ × ℕ)} {x g d : ℕ}
    (hx : x < 2 ^ 6) (hd : d + 2 * ℓ = m) (β : List ℕ)
    (h : lMulMod ℓ m (lMulMod ℓ m (lKummer ℓ m 4 P₂) (lPow ℓ m 6 (lKummer ℓ m 4 P₁) x))
      (lPow ℓ m 6 [g] ℓ) = lMod m (lAdd [1] (lMulMod ℓ m [ℓ, d, ℓ] β))) :
    kummerW ℓ 4 P₂ t * kummerW ℓ 4 P₁ t ^ x * (g : R) ^ ℓ = 1 + ℓ * (1 - t) ^ 2 * lEval β t := by
  have h' := congrArg (fun L ↦ lEval L t) h
  have hℓ8 : ℓ ≤ 2 ^ 8 := by omega
  simp only [lEval_lMulMod ht hm, lEval_lPow ht hm _ _ _ hx, lEval_lPow ht hm _ _ _ hℓ,
    lEval_lKummer ht hm0 hm hℓ8, lEval_lMod hm, lEval_lAdd, lEval_cons, lEval_nil, mul_zero,
    add_zero] at h'
  have hd' : (d : R) = -(2 * ℓ) := by
    have := congrArg (Nat.cast : ℕ → R) hd
    push_cast at this
    rw [hm] at this
    linear_combination this
  rw [h', hd']
  ring

/-- **The same identity over `ℤ[X]`**, up to `Xˡ − 1` and `ℓ²`, evaluated at any `y` with
`yˡ = 1`: `W₂(y) W₁(y)ˣ gˡ = 1 + ℓ (1 − y)² β(y) + m · r(y)` for one integer polynomial `r`. -/
theorem exists_kummerW_mul_pow_eq {ℓ m : ℕ} [Fact ℓ.Prime] (hm0 : 0 < m) (hℓ : ℓ < 2 ^ 6)
    {P₁ P₂ : List (ℤ × ℕ)} {x g d : ℕ} (hx : x < 2 ^ 6) (hd : d + 2 * ℓ = m) (β : List ℕ)
    (h : lMulMod ℓ m (lMulMod ℓ m (lKummer ℓ m 4 P₂) (lPow ℓ m 6 (lKummer ℓ m 4 P₁) x))
      (lPow ℓ m 6 [g] ℓ) = lMod m (lAdd [1] (lMulMod ℓ m [ℓ, d, ℓ] β))) :
    ∃ r : Polynomial ℤ, ∀ {B : Type*} [CommRing B] (y : B), y ^ ℓ = 1 →
      kummerW ℓ 4 P₂ y * kummerW ℓ 4 P₁ y ^ x * (g : B) ^ ℓ =
        1 + ℓ * (1 - y) ^ 2 * lEval β y + m * r.eval₂ (Int.castRingHom B) y := by
  open Polynomial in
  set I : Ideal ℤ[X] := Ideal.span {X ^ ℓ - 1, (m : ℤ[X])}
  have ht : (Ideal.Quotient.mk I X) ^ ℓ = 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hm : ((m : ℕ) : ℤ[X] ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have key := kummerW_mul_pow_eq_of_lists ht hm0 hm hℓ hx hd β h
  rw [← map_kummerW, ← map_kummerW, ← map_lEval, ← map_natCast (Ideal.Quotient.mk I),
    ← map_natCast (Ideal.Quotient.mk I) ℓ, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    ← map_one (Ideal.Quotient.mk I), ← map_sub, ← map_pow, ← map_mul, ← map_mul, ← map_add,
    Ideal.Quotient.eq, Ideal.mem_span_pair] at key
  obtain ⟨a, b, hab⟩ := key
  refine ⟨b, fun {B} _ y hy ↦ ?_⟩
  set e := Polynomial.eval₂RingHom (Int.castRingHom B) y with he
  have hX : e X = y := Polynomial.eval₂_X _ _
  have := congrArg e hab
  rw [map_add, map_mul, map_mul, map_sub, map_pow, hX, map_one, hy, sub_self, mul_zero, zero_add,
    map_natCast, map_sub, map_mul, map_mul, map_pow, map_pow, map_kummerW, map_kummerW, hX,
    map_natCast, map_add, map_one, map_mul, map_mul, map_natCast, map_pow, map_sub, map_one, hX,
    map_lEval, hX, he, Polynomial.coe_eval₂RingHom] at this
  linear_combination -this

end Transfer

section Coboundary

variable {G H κ : Type*} [Group G] [CommGroup H] [Field κ] {ψ : G →* κ} {z : G → κ}

/-- **A cocycle vanishing on the kernel of a character of finite exponent is a coboundary.** If
`χ : G → H` lands in a commutative group, `χ(g)ᵉ = 1` with `e ≠ 0` in `κ`, and `z` vanishes on
`ker χ`, then `z(g) = ψ(g) x − x`. -/
theorem exists_eq_coboundary_of_ker (hz : ∀ g h, z (g * h) = z g + ψ g * z h) (χ : G →* H)
    (hzN : ∀ n, χ n = 1 → z n = 0) (e : ℕ) (he : ∀ g, χ g ^ e = 1) (he0 : (e : κ) ≠ 0) :
    ∃ x : κ, ∀ g, z g = ψ g * x - x := by
  by_cases hδ : ∃ δ, ψ δ ≠ 1
  · obtain ⟨δ, hδ⟩ := hδ
    refine exists_eq_coboundary_of_eq_zero hz (N := χ.ker) (fun n hn ↦ hzN n hn)
      (fun a b ↦ ?_) hδ
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (χ b)]
    exact inv_mul_cancel _
  · push Not at hδ
    refine ⟨0, fun g ↦ ?_⟩
    have hpow : ∀ k : ℕ, z (g ^ k) = k * z g := by
      intro k
      induction k with
      | zero => simp [cocycle_one_eq_zero hz]
      | succ k ih => rw [pow_succ, hz, hδ, one_mul, ih]; push_cast; ring
    have h0 := hpow e
    rw [hzN _ (by rw [map_pow, he])] at h0
    rw [mul_zero, sub_zero]
    exact (mul_eq_zero.1 h0.symm).resolve_left he0

end Coboundary

section LocalNorm

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

theorem norm_eval₂_int_le_one {y : M} (hy : ‖y‖ ≤ 1) (r : Polynomial ℤ) :
    ‖r.eval₂ (Int.castRingHom M) y‖ ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
  rw [eq_intCast, norm_mul, norm_pow]
  exact (mul_le_mul (IsUltrametricDist.norm_intCast_le_one M _) (pow_le_one₀ (norm_nonneg _) hy)
    (by positivity) zero_le_one).trans_eq (one_mul 1)

theorem norm_lEval_le_one {y : M} (hy : ‖y‖ ≤ 1) (β : List ℕ) : ‖lEval β y‖ ≤ 1 := by
  induction β with
  | nil => simp
  | cons c β ih =>
    rw [lEval_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (IsUltrametricDist.norm_natCast_le_one M c) ?_)
    rw [norm_mul]
    exact (mul_le_mul hy ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end LocalNorm

section AdicNorm

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

/-- **`‖ℓ‖ < 1` on `ℚ_ℓˢ`** for the spectral norm. -/
theorem norm_natCast_lt_one_sepClosure {v : HeightOneSpectrum (𝓞 ℚ)} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hv : natGen v = ℓ) :
    letI := algebraicExtensionNormedField (v.adicCompletion ℚ)
      (SeparableClosure (v.adicCompletion ℚ))
    ‖(ℓ : SeparableClosure (v.adicCompletion ℚ))‖ < 1 := by
  let := algebraicExtensionNormedField (v.adicCompletion ℚ)
    (SeparableClosure (v.adicCompletion ℚ))
  rw [← map_natCast (algebraMap (v.adicCompletion ℚ) (SeparableClosure (v.adicCompletion ℚ))),
    algebraicExtensionNormedField_norm_algebraMap]
  have hn : (ℓ : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  rw [normalizedAbsoluteValue_natCast _ ℓ hn]
  have hk : natCastValuation _ ℓ hn ≠ 0 := by
    rw [Ne, natCastValuation_eq_zero_iff, v.isUnit_natCast_integer_adicCompletion_iff, not_not,
      Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, hv]
    exact Ideal.mem_span_singleton_self _
  have h1 : ∀ (q : ℚ≥0) (k : ℕ), 1 < q → k ≠ 0 → ((q⁻¹ ^ k : ℚ≥0) : ℝ) < 1 := fun q k hq hk ↦ by
    have : q⁻¹ ^ k < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) hk
    exact_mod_cast this
  exact h1 _ _ (Nat.one_lt_cast.2 Finite.one_lt_card) hk

end AdicNorm

section LocalVanish

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {S} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F₀ : IntermediateField ℚ Ω}
  [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀]

/-- **A Kummer class whose radicand is `1` modulo `ℓ λ²` is trivial at `ℓ`.** Let `c` restrict on
`Gal(ℚˢ/F₀)` to the Kummer map of `V`, `Vˡ = w ∈ 𝓞 F₀`, and
`w = 1 + ℓ (1 − t)² β(t) + ℓ² r(t)` with `β`, `r` integral. Then `c` restricts to zero in
`H¹(ℚ_ℓ, κ(ψ))`: on `Gal(ℚ_ℓˢ/ℚ_ℓ(μ_ℓ))` the local root `τ V` is fixed (`eq_of_norm_pow_sub_one_lt`,
since `‖τ w − 1‖ < ‖1 − ζ‖ˡ`), and a cocycle vanishing on the kernel of `ω` is a coboundary. -/
theorem charLocalRes_eq_zero_of_congr (hℓ2 : ℓ ≠ 2) {t : 𝓞 F₀} (ht : IsPrimitiveRoot t ℓ)
    {κ : Type} [Field κ] [CharP κ ℓ] {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    (c : Z1 G_S (CharMod ψ)) {V : Ω} (hV0 : V ≠ 0) {w : 𝓞 F₀}
    (hVw : V ^ ℓ = algebraMap (𝓞 F₀) Ω w)
    (hc : ∀ n ∈ F₀.fixingSubgroup, (c : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ (algebraMap (𝓞 F₀) Ω t) V n))
    (β : List ℕ) (r : Polynomial ℤ)
    (hw : w = 1 + ℓ * (1 - t) ^ 2 * lEval β t + (ℓ : 𝓞 F₀) ^ 2 * r.eval₂ (Int.castRingHom _) t)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : natGen v = ℓ) (τ : SepClosureEmb ℚ v) :
    charLocalRes ψ (localToGaloisGroupS ℚ S v τ) (c : H1 G_S (CharMod ψ)) = 0 := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  set ι := algebraMap (𝓞 F₀) Ω with hιdef
  have hζ : IsPrimitiveRoot (ι t) ℓ := ht.map_of_injective algebraMap_ringOfIntegers_injective
  rw [charLocalRes_mk_eq_zero_iff]
  have hZ := mem_Z1_iff.1 c.2
  refine exists_eq_coboundary_of_ker
    (ψ := ψ.comp (localToGaloisGroupS ℚ S v τ : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* G_S))
    (z := fun d ↦ (show κ from c.1 (localToGaloisGroupS ℚ S v τ d)))
    (fun g h ↦ ?_) ((cycloCharMod ℚ ℓ).comp
      (sepClosureEmbMap τ : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* AbsoluteGaloisGroup ℚ))
    (fun d hd ↦ ?_) (ℓ - 1) (fun g ↦ ZMod.units_pow_card_sub_one_eq_one ℓ _) ?_
  · simp only [MonoidHom.comp_apply, map_mul]
    rw [hZ.2, CharMod.smul_def]
    exact add_comm _ _
  · set n := sepClosureEmbMap τ d with hndef
    have hn : n ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff_cycloCharMod (ℓ := ℓ)).2 hd
    have hfix : n V = V := by
      refine τ.injective ((sepClosureEmbMap_commutes τ d V).trans ?_)
      let K := v.adicCompletion ℚ
      let := algebraicExtensionNormedField K (SeparableClosure K)
      have := algebraicExtensionNormedField_isUltrametricDist K (SeparableClosure K)
      have hfixF : ∀ y ∈ F₀, d (τ y) = τ y := fun y hy ↦ by
        rw [← sepClosureEmbMap_commutes, ← hndef,
          (IntermediateField.mem_fixingSubgroup_iff F₀ n).1 hn y hy]
      have hζM : IsPrimitiveRoot (τ (ι t)) ℓ := hζ.map_of_injective τ.injective
      have hζ1 : ‖τ (ι t)‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hℓ.out.ne_zero hζM.pow_eq_one).le
      have hu : τ V ^ ℓ = 1 + ℓ * (1 - τ (ι t)) ^ 2 * lEval β (τ (ι t)) +
          (ℓ : SeparableClosure K) ^ 2 * r.eval₂ (Int.castRingHom _) (τ (ι t)) := by
        let f : 𝓞 F₀ →+* SeparableClosure K := (τ : Ω →+* SeparableClosure K).comp ι
        have hf : ∀ y, τ (ι y) = f y := fun _ ↦ rfl
        rw [← map_pow, hVw, hf, hf, hw, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
          map_pow, map_sub, map_one, map_natCast, map_lEval, map_eval₂_int]
      exact eq_of_norm_pow_sub_one_lt hℓ.out hζM d.toRingEquiv
        (fun x ↦ by
          rw [algebraicExtensionNormedField_norm_def, algebraicExtensionNormedField_norm_def]
          exact (@spectralNorm_eq_of_equiv K (normalizedNontriviallyNormedField K).toNormedField
            _ _ _ d x).symm)
        (hfixF _ (algebraMap_ringOfIntegers_mem t))
        (by rw [← map_pow, hVw]; exact hfixF _ (algebraMap_ringOfIntegers_mem w))
        (hu ▸ norm_sub_one_lt_of_eq hℓ.out hℓ2 hζM (norm_natCast_lt_one_sepClosure hℓ.out hv)
          (norm_lEval_le_one hζ1 β) (norm_eval₂_int_le_one hζ1 r) rfl)
    rw [localToGaloisGroupS_eq_restrictionS]
    show (show κ from c.1 (restrictionS ℚ Ω S n)) = 0
    rw [hc n hn, kummerLog, hfix, div_self hV0, kdlog_one hζ, map_zero]
  · rw [Nat.cast_sub hℓ.out.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
    exact neg_ne_zero.2 one_ne_zero

end LocalVanish

section Line

local notation "Ω" => SeparableClosure ℚ

local notation "natGen" => Rat.HeightOneSpectrum.natGenerator

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

local notation "G_S" => galoisGroupS ℚ (SeparableClosure ℚ) S

variable {S} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F₀ : IntermediateField ℚ Ω}
  [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀]

omit [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀] hℓ in
/-- Multiplying a radical by a nonzero rational integer does not change its Kummer map. -/
theorem kummerLog_mul_natCast {ζ X : Ω} {g : ℕ} (hg : (g : Ω) ≠ 0) (n : AbsoluteGaloisGroup ℚ) :
    kummerLog ℓ ζ (X * g) n = kummerLog ℓ ζ X n := by
  rw [kummerLog, kummerLog, map_mul, map_natCast, mul_div_mul_right _ _ hg]

omit [IsCyclotomicExtension {ℓ} ℚ F₀] [NumberField F₀] [IsGalois ℚ F₀] in
/-- A radical of an integer of `F₀` fixed by `Gal(ℚˢ/F₀)` is an integer of `F₀`. -/
theorem exists_pow_eq_of_forall_fixed {Y : Ω} {u : 𝓞 F₀} (hY : Y ^ ℓ = algebraMap (𝓞 F₀) Ω u)
    (hfix : ∀ n ∈ F₀.fixingSubgroup, n Y = Y) : ∃ y : 𝓞 F₀, y ^ ℓ = u := by
  have hYmem : Y ∈ F₀ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F₀, IntermediateField.mem_fixedField_iff]
    exact hfix
  set y₀ : F₀ := ⟨Y, hYmem⟩
  have hy₀ : y₀ ^ ℓ = algebraMap (𝓞 F₀) F₀ u := by
    apply (algebraMap F₀ Ω).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hY
  have hint : IsIntegral ℤ y₀ :=
    IsIntegral.of_pow hℓ.out.pos (hy₀ ▸ RingOfIntegers.isIntegral_coe _)
  exact ⟨⟨y₀, hint⟩, RingOfIntegers.ext
    ((map_pow (algebraMap (𝓞 F₀) F₀) ⟨y₀, hint⟩ ℓ).trans hy₀)⟩

/-- **The Selmer line.** Let `c₁`, `c₂` be Kummer cocycles of `W₁ = kummerW ℓ a P₁ t` and
`W₂ = kummerW ℓ a P₂ t`, independent modulo `ℓ`-th powers, and suppose
`W₂ W₁ˣ gˡ ≡ 1` modulo `ℓ λ²` in the explicit form `1 + ℓ (1 − t)² β(t) + ℓ² r(t)`. If the Selmer
group strict at `ℓ` has at most `ℓ` elements, it is the line spanned by `[x c₁ + c₂]`, and it has
exactly `ℓ` elements. -/
theorem selmerH1_strictAtCond_eq_zmultiples (hℓ2 : ℓ ≠ 2) {t : 𝓞 F₀} (ht : IsPrimitiveRoot t ℓ)
    {κ : Type} [Field κ] [CharP κ ℓ] {ψ : G_S →* κ} [ContinuousSMul G_S (CharMod ψ)]
    [Finite (H1 G_S (CharMod ψ))]
    (hψF₀ : ∀ n ∈ F₀.fixingSubgroup, ψ (restrictionS ℚ Ω S n) = 1)
    (τ : ∀ v, SepClosureEmb ℚ v)
    (hle : Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v))
      (strictAtCond S ℓ τ)) ≤ ℓ)
    {a : ℕ} {P₁ P₂ : List (ℤ × ℕ)}
    (hind : ∀ A B : ℕ, (∃ y : 𝓞 F₀, y ^ ℓ = kummerW ℓ a P₁ t ^ A * kummerW ℓ a P₂ t ^ B) →
      ℓ ∣ A ∧ ℓ ∣ B)
    {X₁ X₂ : Ω} (hX₁0 : X₁ ≠ 0) (hX₂0 : X₂ ≠ 0)
    (hX₁ : X₁ ^ ℓ = algebraMap (𝓞 F₀) Ω (kummerW ℓ a P₁ t))
    (hX₂ : X₂ ^ ℓ = algebraMap (𝓞 F₀) Ω (kummerW ℓ a P₂ t))
    (c₁ c₂ : Z1 G_S (CharMod ψ))
    (hc₁ : ∀ n ∈ F₀.fixingSubgroup, (c₁ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ (algebraMap (𝓞 F₀) Ω t) X₁ n))
    (hc₂ : ∀ n ∈ F₀.fixingSubgroup, (c₂ : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ (algebraMap (𝓞 F₀) Ω t) X₂ n))
    {x g : ℕ} (hg : g ≠ 0) (β : List ℕ) (r : Polynomial ℤ)
    (hw : kummerW ℓ a P₂ t * kummerW ℓ a P₁ t ^ x * (g : 𝓞 F₀) ^ ℓ =
      1 + ℓ * (1 - t) ^ 2 * lEval β t + (ℓ : 𝓞 F₀) ^ 2 * r.eval₂ (Int.castRingHom _) t) :
    selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ) =
      AddSubgroup.zmultiples ((x • c₁ + c₂ : Z1 G_S (CharMod ψ)) : H1 G_S (CharMod ψ)) ∧
    Nat.card (selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ)) = ℓ := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  set ι := algebraMap (𝓞 F₀) Ω with hιdef
  have hζ : IsPrimitiveRoot (ι t) ℓ := ht.map_of_injective algebraMap_ringOfIntegers_injective
  have hF₁ : X₁ ^ ℓ ∈ F₀ := hX₁ ▸ algebraMap_ringOfIntegers_mem _
  have hF₂ : X₂ ^ ℓ ∈ F₀ := hX₂ ▸ algebraMap_ringOfIntegers_mem _
  have hg0 : (g : Ω) ≠ 0 := Nat.cast_ne_zero.2 hg
  have hY0 : X₁ ^ x * X₂ ^ 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hX₁0) (pow_ne_zero _ hX₂0)
  set V := X₁ ^ x * X₂ ^ 1 * (g : Ω) with hVdef
  have hV0 : V ≠ 0 := mul_ne_zero hY0 hg0
  have hVw : V ^ ℓ = ι (kummerW ℓ a P₂ t * kummerW ℓ a P₁ t ^ x * (g : 𝓞 F₀) ^ ℓ) := by
    rw [hVdef, mul_pow, mul_pow, ← pow_mul, pow_one, mul_comm x ℓ, pow_mul, hX₁, hX₂, map_mul,
      map_mul, map_pow, map_pow, map_natCast]
    ring
  set c : Z1 G_S (CharMod ψ) := x • c₁ + c₂ with hcdef
  have hK : ∀ n ∈ F₀.fixingSubgroup, kummerLog ℓ (ι t) V n =
      x * kummerLog ℓ (ι t) X₁ n + 1 * kummerLog ℓ (ι t) X₂ n := fun n hn ↦ by
    rw [hVdef, kummerLog_mul_natCast hg0, kummerLog_mul_pow hζ hX₁0 hX₂0 hF₁ hF₂ hn]
    simp
  have hc : ∀ n ∈ F₀.fixingSubgroup, (c : G_S → CharMod ψ) (restrictionS ℚ Ω S n) =
      ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ (ι t) V n) := fun n hn ↦ by
    rw [hK n hn, hcdef]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply,
      hc₁ n hn, hc₂ n hn, map_add, map_mul, map_natCast, one_mul]
    change (x • (ZMod.castHom (dvd_refl ℓ) κ (kummerLog ℓ (ι t) X₁ n)) : κ) + _ = _
    rw [nsmul_eq_mul]
  have hmem : (c : H1 G_S (CharMod ψ)) ∈
      selmerH1 ψ (fun v ↦ localToGaloisGroupS ℚ S v (τ v)) (strictAtCond S ℓ τ) := by
    rw [mem_selmerH1_iff]
    intro v
    unfold strictAtCond
    split_ifs with hv
    · exact AddSubgroup.mem_bot.2
        (charLocalRes_eq_zero_of_congr hℓ2 ht c hV0 hVw hc β r hw hv (τ v))
    · exact AddSubgroup.mem_top _
  have hne : (c : H1 G_S (CharMod ψ)) ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 h0)
    have hfix : ∀ n ∈ F₀.fixingSubgroup, n (X₁ ^ x * X₂ ^ 1) = X₁ ^ x * X₂ ^ 1 := by
      intro n hn
      have e := hy (restrictionS ℚ Ω S n)
      rw [CharMod.smul_def, hψF₀ n hn, one_mul, sub_self, hc n hn] at e
      have hKV : kummerLog ℓ (ι t) V n = 0 :=
        (ZMod.castHom (dvd_refl ℓ) κ).injective (by rw [← e, map_zero]; rfl)
      rw [hVdef, kummerLog_mul_natCast hg0] at hKV
      have hYF : (X₁ ^ x * X₂ ^ 1) ^ ℓ ∈ F₀ := by
        rw [mul_pow, ← pow_mul, pow_one, mul_comm x ℓ, pow_mul]
        exact mul_mem (pow_mem hF₁ _) hF₂
      have hμ := kummer_ratio_pow_eq_one hY0 hYF hn
      rw [kummerLog, kdlog_eq_zero_iff hζ hμ, div_eq_one_iff_eq hY0] at hKV
      exact hKV
    obtain ⟨y₀, hy₀⟩ := exists_pow_eq_of_forall_fixed (u := kummerW ℓ a P₁ t ^ x *
      kummerW ℓ a P₂ t ^ 1) (by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm x ℓ, mul_comm 1 ℓ, pow_mul, pow_mul, hX₁, hX₂,
          map_mul, map_pow, map_pow]) hfix
    exact hℓ.out.one_lt.ne' (Nat.dvd_one.1 (hind x 1 ⟨y₀, hy₀⟩).2)
  have hcard := natCard_selmerH1_eq_of_mem hle hmem hne
  have hord : addOrderOf (c : H1 G_S (CharMod ψ)) = ℓ :=
    addOrderOf_eq_prime (nsmul_H1_charMod_eq_zero (κ := κ) ℓ _) hne
  refine ⟨(AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hmem) ?_).symm, hcard⟩
  rw [hcard, Nat.card_zmultiples, hord]

end Line

end TauTrack.GaloisSelmer
