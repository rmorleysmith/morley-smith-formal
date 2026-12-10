module

public import TauTrack.SingularSeries.GenusVeronese
public import TauTrack.SingularSeries.PluckerPrimePowers

/-!
# S65: climbing the prime powers in every degree

For a coefficient matrix `A ∈ M_n(ℤ)` (the quadratic form `Q_A(v) = Σ A_ij v_i v_j`, with even Gram
matrix `Ã = A + Aᵀ`) and a level `q`, put

  `W_q(w) = Σ_{S ∈ Sym_n(ℤ/q)} w(|S(ℤ/q)ⁿ|) · e(⟨A, S⟩/q)`,   `⟨A, S⟩ = Σ A_ij S_ij`,

for any weight `w : ℕ → ℂ`.  `|S(ℤ/q)ⁿ|` is Siegel's `ν(S/q)`, so taking `w` the indicator of
`p^j` at level `p^j` gives `c_j`, the coefficient of `X^j` in the local Siegel series `b_p(T, X)`.

At a good prime (`p ∤ det Ã`) the three moves of the genus-two climb (SingularSeries/PluckerPrimePowers)
work in every degree:

* **Hensel along a tangent.**  On the classes with `S ≢ 0 (mod p)`, at level `p^{r+1}` with `r ≥ 1`,
  the congruence `S ↦ gSgᵀ`, `g = 1 + p^r E_ik`, is the translation `S ↦ S + p^r(E_ik S + S E_ki)`;
  it keeps `ν` and multiplies the character by `e((ÃS̄)_ik / p) ≠ 1` (`hensel_sum`).
* **One level down.**  `S ≡ 0 (mod p)` is `S = pS'` with `ν(pS'/p^{r+1}) = ν(S'/p^r)` and the same
  character (`sum_red_zero`).
* So `W_{p^{r+1}} = W_{p^r}` for `r ≥ 1` (`siegelW_collapse`), and every power collapses to the
  prime (`siegelW_pow_eq_prime`), where `ν(S/p) = p^{rank S}` (`imCard_eq_pow_rank`).

Consequences (`siegelCoeff_eq_rankSum`, `siegelCoeff_eq_zero_of_lt`, `sum_rankSum_eq_zero`,
`siegelCoeff_one_rule`): `c_j` is the rank-`j` character sum over `Sym_n(𝔽_p)`; it vanishes for
`j > n`; `Σ_j c_j = 0`, i.e. `b_p(T, X)` has the factor `1 − X` in every degree; and `c_1` is the
genus-`n` prime rule `(p − 1)c_1 = p #{v ≠ 0 : Q_A(v) = 0} − (pⁿ − 1)` (SingularSeries/GenusVeronese).
-/

@[expose] public section

open Matrix Finset Complex
open scoped Real

namespace TauTrack.Siegel

/-! ## Sums over symmetric matrices at a level -/

section Level

variable {n : ℕ}

open Classical in
/-- The symmetric `n × n` matrices over `ℤ/q`. -/
noncomputable def symSet (q n : ℕ) [NeZero q] : Finset (Matrix (Fin n) (Fin n) (ZMod q)) :=
  univ.filter fun S ↦ S.IsSymm

open Classical in
/-- `ν(S/q) = |S (ℤ/q)ⁿ|`, the size of the image. -/
noncomputable def imCard {q : ℕ} [NeZero q] (S : Matrix (Fin n) (Fin n) (ZMod q)) : ℕ :=
  #(univ.image fun x : Fin n → ZMod q ↦ S *ᵥ x)

/-- `⟨A, S⟩ = Σ A_ij S_ij` at level `q`. -/
def pairQ {q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) (ZMod q)) : ZMod q :=
  ∑ i, ∑ j, (A i j : ZMod q) * S i j

/-- `W_q(w) = Σ_{S ∈ Sym_n(ℤ/q)} w(ν(S/q)) e(⟨A, S⟩/q)`. -/
noncomputable def siegelW (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) [NeZero q] (w : ℕ → ℂ) : ℂ :=
  ∑ S ∈ symSet q n, w (imCard S) * ZMod.stdAddChar (pairQ A S)

theorem siegelW_congr (A : Matrix (Fin n) (Fin n) ℤ) {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    (w : ℕ → ℂ) : siegelW A q w = siegelW A q' w := by
  subst h; rfl

theorem pairQ_add {q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (S T : Matrix (Fin n) (Fin n) (ZMod q)) :
    pairQ A (S + T) = pairQ A S + pairQ A T := by
  simp only [pairQ, Matrix.add_apply, mul_add, sum_add_distrib]

theorem pairQ_smul {q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : ZMod q)
    (S : Matrix (Fin n) (Fin n) (ZMod q)) : pairQ A (c • S) = c * pairQ A S := by
  simp only [pairQ, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **`ν` is a congruence invariant**: `ν(gSgᵀ) = ν(S)` for invertible `g`. -/
theorem imCard_congr {q : ℕ} [NeZero q] (S g h : Matrix (Fin n) (Fin n) (ZMod q))
    (hhg : h * g = 1) : imCard (g * S * gᵀ) = imCard S := by
  classical
  unfold imCard
  have hsurj : (univ.image fun x : Fin n → ZMod q ↦ gᵀ *ᵥ x) = univ := by
    refine Finset.image_univ_of_surjective fun y ↦ ⟨hᵀ *ᵥ y, ?_⟩
    rw [mulVec_mulVec, ← transpose_mul, hhg, transpose_one, one_mulVec]
  have e : (univ.image fun x : Fin n → ZMod q ↦ (g * S * gᵀ) *ᵥ x) =
      ((univ.image fun x : Fin n → ZMod q ↦ gᵀ *ᵥ x).image fun y ↦ S *ᵥ y).image
        fun z ↦ g *ᵥ z := by
    simp only [Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp_apply, mulVec_mulVec, Matrix.mul_assoc]
  rw [e, hsurj, Finset.card_image_of_injective]
  intro u v huv
  have := congrArg (fun z ↦ h *ᵥ z) huv
  simpa only [mulVec_mulVec, hhg, one_mulVec] using this

/-- The tangent `E_ik S + S E_ki` pairs with `A` to `(ÃS)_ik`. -/
theorem pairQ_tangent {q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {S : Matrix (Fin n) (Fin n) (ZMod q)}
    (hS : S.IsSymm) (i k : Fin n) :
    pairQ A (single i k 1 * S + S * (single i k 1)ᵀ) =
      ((A + Aᵀ).map (Int.cast : ℤ → ZMod q) * S) i k := by
  have hS' : ∀ a b, S a b = S b a := fun a b ↦ (hS.apply b a)
  have e1 : ∀ a b, (single i k (1 : ZMod q) * S) a b = if a = i then S k b else 0 := by
    intro a b
    by_cases ha : a = i
    · subst ha; simp [single_mul_apply_same]
    · simp [ha, single_mul_apply_of_ne]
  have e2 : ∀ a b, (S * (single i k (1 : ZMod q))ᵀ) a b = if b = i then S a k else 0 := by
    intro a b
    rw [transpose_single]
    by_cases hb : b = i
    · subst hb; simp [mul_single_apply_same]
    · simp [hb, mul_single_apply_of_ne]
  have h1 : pairQ A (single i k (1 : ZMod q) * S) = ∑ b, (A i b : ZMod q) * S b k := by
    unfold pairQ
    rw [Fintype.sum_eq_single i fun a ha ↦ by simp [e1, ha]]
    simp only [e1, ite_true]
    exact sum_congr rfl fun b _ ↦ by rw [hS' k b]
  have h2 : pairQ A (S * (single i k (1 : ZMod q))ᵀ) = ∑ b, (A b i : ZMod q) * S b k := by
    unfold pairQ
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_eq_single i fun b hb ↦ by simp [hb]]
    simp
  rw [pairQ_add, h1, h2, Matrix.mul_apply, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Int.cast_add]
  ring

theorem isSymm_tangent {q : ℕ} {S : Matrix (Fin n) (Fin n) (ZMod q)} (hS : S.IsSymm)
    (M : Matrix (Fin n) (Fin n) (ZMod q)) : (M * S + S * Mᵀ).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hS.eq, add_comm]

/-- A shift on a finset that multiplies the summand by `ζ ≠ 1` kills the sum. -/
theorem sum_eq_zero_of_bij_shift {α : Type*} (s : Finset α) (f : α → ℂ) (σ τ : α → α)
    (hσ : ∀ x ∈ s, σ x ∈ s) (hτ : ∀ x ∈ s, τ x ∈ s) (hστ : ∀ x ∈ s, σ (τ x) = x)
    (hτσ : ∀ x ∈ s, τ (σ x) = x) {ζ : ℂ} (hζ : ζ ≠ 1) (h : ∀ x ∈ s, f (σ x) = ζ * f x) :
    ∑ x ∈ s, f x = 0 := by
  have h1 : ∑ x ∈ s, f x = ζ * ∑ x ∈ s, f x := by
    calc ∑ x ∈ s, f x = ∑ x ∈ s, f (σ x) :=
          (Finset.sum_nbij' σ τ hσ hτ hτσ hστ fun _ _ ↦ rfl).symm
      _ = ∑ x ∈ s, ζ * f x := sum_congr rfl h
      _ = ζ * ∑ x ∈ s, f x := (mul_sum _ _ _).symm
  have : (1 - ζ) * ∑ x ∈ s, f x = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hζ))

end Level

/-! ## Characters across levels -/

section Chars

variable {p : ℕ} [hp : Fact p.Prime]

/-- `e(p^r x / p^{r+1}) = e(x̄ / p)`. -/
theorem char_pow_mul (r : ℕ) (x : ZMod (p ^ (r + 1))) :
    (ZMod.stdAddChar ((p : ZMod (p ^ (r + 1))) ^ r * x) : ℂ) =
      ZMod.stdAddChar (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p) x) := by
  obtain ⟨N, rfl⟩ : ∃ N : ℤ, (N : ZMod (p ^ (r + 1))) = x := ⟨(x.val : ℤ), by simp⟩
  have e : (p : ZMod (p ^ (r + 1))) ^ r * (N : ZMod (p ^ (r + 1))) = (((p : ℤ) ^ r * N : ℤ) : ZMod _) := by
    push_cast; ring
  rw [e, map_intCast (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)),
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  congr 1
  push_cast
  field_simp
  ring

/-- `e(pN / p^{r+1}) = e(N / p^r)`. -/
theorem char_up (r : ℕ) (N : ℤ) :
    (ZMod.stdAddChar ((((p : ℤ) * N : ℤ)) : ZMod (p ^ (r + 1))) : ℂ) =
      ZMod.stdAddChar ((N : ℤ) : ZMod (p ^ r)) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  congr 1
  push_cast
  field_simp
  ring

theorem stdAddChar_ne_one {x : ZMod p} (hx : x ≠ 0) : (ZMod.stdAddChar x : ℂ) ≠ 1 := by
  intro h
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h
  exact hx (ZMod.injective_stdAddChar (N := p) h)

end Chars

/-! ## Hensel along a tangent -/

section Hensel

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- Reduction `ℤ/p^{r+1} → 𝔽_p`. -/
noncomputable abbrev redH (p r : ℕ) : ZMod (p ^ (r + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)

theorem redH_p (r : ℕ) (hr : 1 ≤ r) : redH p r ((p : ZMod (p ^ (r + 1))) ^ r) = 0 := by
  rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega)]

omit hp in
theorem pow_mul_pow_eq_zero (r : ℕ) (hr : 1 ≤ r) :
    (p : ZMod (p ^ (r + 1))) ^ r * (p : ZMod (p ^ (r + 1))) ^ r = 0 := by
  have h0 : (p : ZMod (p ^ (r + 1))) ^ (r + 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  calc (p : ZMod (p ^ (r + 1))) ^ r * (p : ZMod (p ^ (r + 1))) ^ r
        = (p : ZMod (p ^ (r + 1))) ^ (r + 1) * (p : ZMod (p ^ (r + 1))) ^ (r - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
    _ = 0 := by rw [h0, zero_mul]

/-- The even Gram matrix modulo `p`. -/
noncomputable abbrev gramP (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  (A + Aᵀ).map (Int.cast : ℤ → ZMod p)

theorem isUnit_gramP {A : Matrix (Fin n) (Fin n) ℤ} (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    IsUnit (gramP p A).det := by
  rw [isUnit_iff_ne_zero]
  change ((Int.castRingHom (ZMod p)).mapMatrix (A + Aᵀ)).det ≠ 0
  rw [← RingHom.map_det, eq_intCast]
  exact fun h ↦ hA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

open Classical in
/-- **Hensel along a tangent, one fibre.**  At level `p^{r+1}`, `r ≥ 1`, the classes reducing to a
fixed `s ≠ 0` cancel: `g = 1 + p^r E_ik` moves `S` to `S + p^r(E_ik S + S E_ki)`, keeps `ν`, and
multiplies the character by `e((Ã s)_ik / p) ≠ 1`. -/
theorem hensel_fibre (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) {r : ℕ}
    (hr : 1 ≤ r) (w : ℕ → ℂ) {s : Matrix (Fin n) (Fin n) (ZMod p)} (hs : s ≠ 0) :
    ∑ S ∈ (symSet (p ^ (r + 1)) n).filter (fun S ↦ S.map (redH p r) = s),
      w (imCard S) * (ZMod.stdAddChar (pairQ A S) : ℂ) = 0 := by
  obtain ⟨i, k, hik⟩ : ∃ i k, (gramP p A * s) i k ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : gramP p A * s = 0 := Matrix.ext h
    apply hs
    calc s = (gramP p A)⁻¹ * (gramP p A * s) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_gramP hA), Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero]
  set c : ZMod (p ^ (r + 1)) := (p : ZMod (p ^ (r + 1))) ^ r with hc
  set M : Matrix (Fin n) (Fin n) (ZMod (p ^ (r + 1))) := single i k 1 with hM
  have hcc : c * c = 0 := pow_mul_pow_eq_zero r hr
  set Y : Matrix (Fin n) (Fin n) (ZMod (p ^ (r + 1))) → Matrix (Fin n) (Fin n) (ZMod (p ^ (r + 1))) :=
    fun S ↦ M * S + S * Mᵀ with hYdef
  have hY : ∀ (S T : Matrix (Fin n) (Fin n) (ZMod (p ^ (r + 1)))) (d : ZMod (p ^ (r + 1))),
      Y (S + d • T) = Y S + d • Y T := by
    intro S T d
    simp only [hYdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    abel
  have hmem : ∀ d : ZMod (p ^ (r + 1)), redH p r d = 0 →
      ∀ S ∈ (symSet (p ^ (r + 1)) n).filter (fun S ↦ S.map (redH p r) = s),
        S + d • Y S ∈ (symSet (p ^ (r + 1)) n).filter (fun S ↦ S.map (redH p r) = s) := by
    intro d hd S hS
    rw [mem_filter] at hS ⊢
    obtain ⟨hS1, hS2⟩ := hS
    simp only [symSet, mem_filter, mem_univ, true_and] at hS1 ⊢
    refine ⟨hS1.add ((isSymm_tangent hS1 M).smul d), ?_⟩
    rw [← hS2]
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
      hd, zero_mul, add_zero]
  have hc0 : redH p r c = 0 := redH_p r hr
  have hnc0 : redH p r (-c) = 0 := by rw [map_neg, hc0, neg_zero]
  refine sum_eq_zero_of_bij_shift _ _ (fun S ↦ S + c • Y S) (fun S ↦ S + (-c) • Y S)
    (hmem c hc0) (hmem (-c) hnc0) ?_ ?_ (ζ := ZMod.stdAddChar ((gramP p A * s) i k))
    (stdAddChar_ne_one hik) ?_
  · intro S _
    rw [hY, smul_add c, smul_smul, mul_neg, hcc, neg_zero, zero_smul, add_zero]
    simp only [hYdef, smul_add, neg_smul]
    abel
  · intro S _
    rw [hY, smul_add (-c), smul_smul, neg_mul, hcc, neg_zero, zero_smul, add_zero]
    simp only [hYdef, smul_add, neg_smul]
    abel
  · intro S hS
    rw [mem_filter] at hS
    obtain ⟨hS1, hS2⟩ := hS
    simp only [symSet, mem_filter, mem_univ, true_and] at hS1
    have hg : (1 + c • M) * S * (1 + c • M)ᵀ = S + c • Y S := by
      simp only [hYdef, transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, zero_smul,
        add_zero, smul_add]
      abel
    have key : ∀ a b : ZMod (p ^ (r + 1)),
        (1 + a • M) * (1 + b • M) = 1 + (a + b) • M + (a * b) • (M * M) := by
      intro a b
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_smul, add_smul, mul_comm b a]
      abel
    have hhg : (1 + (-c) • M) * (1 + c • M) = 1 := by
      rw [key, neg_add_cancel, zero_smul, add_zero, neg_mul, hcc, neg_zero, zero_smul, add_zero]
    have hν : imCard (S + c • Y S) = imCard S := by rw [← hg]; exact imCard_congr S _ _ hhg
    have hred : redH p r (((A + Aᵀ).map (Int.cast : ℤ → ZMod (p ^ (r + 1))) * S) i k) =
        (gramP p A * s) i k := by
      change (((A + Aᵀ).map (Int.cast : ℤ → ZMod (p ^ (r + 1))) * S).map (redH p r)) i k = _
      have hG : ((A + Aᵀ).map (Int.cast : ℤ → ZMod (p ^ (r + 1)))).map (redH p r) = gramP p A := by
        ext a b
        simp only [Matrix.map_apply, map_intCast]
      rw [Matrix.map_mul, ← hS2, hG]
    rw [hν, pairQ_add, pairQ_smul, hYdef, hM, pairQ_tangent A hS1, AddChar.map_add_eq_mul, hc,
      char_pow_mul, hred]
    ring

open Classical in
/-- **Hensel along a tangent**: at level `p^{r+1}`, `r ≥ 1`, the classes `S ≢ 0 (mod p)` cancel. -/
theorem hensel_sum (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) {r : ℕ}
    (hr : 1 ≤ r) (w : ℕ → ℂ) :
    ∑ S ∈ (symSet (p ^ (r + 1)) n).filter (fun S ↦ ¬ S.map (redH p r) = 0),
      w (imCard S) * (ZMod.stdAddChar (pairQ A S) : ℂ) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S ↦ S.map (redH p r))
    (t := univ.filter fun s ↦ s ≠ 0) (fun S hS ↦ by
      simp only [mem_filter] at hS ⊢; exact ⟨mem_univ _, hS.2⟩)]
  refine sum_eq_zero fun s hs ↦ ?_
  rw [mem_filter] at hs
  have hfc : ((symSet (p ^ (r + 1)) n).filter fun S ↦ ¬ S.map (redH p r) = 0 ∧ S.map (redH p r) = s) =
      (symSet (p ^ (r + 1)) n).filter fun S ↦ S.map (redH p r) = s :=
    Finset.filter_congr fun S _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hs.2, h⟩⟩
  rw [Finset.filter_filter, hfc]
  exact hensel_fibre A hA hr w hs.2

end Hensel

/-! ## One level down -/

section Down

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- Reduction `ℤ/p^{r+1} → ℤ/p^r`. -/
noncomputable abbrev redDn (p r : ℕ) : ZMod (p ^ (r + 1)) →+* ZMod (p ^ r) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))

omit hp in
theorem upP_natCast (r N : ℕ) : upP p r (N : ZMod (p ^ r)) = ((p * N : ℕ) : ZMod (p ^ (r + 1))) := by
  unfold upP
  rw [ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod]

theorem upP_add (r : ℕ) (a b : ZMod (p ^ r)) : upP p r (a + b) = upP p r a + upP p r b := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective b
  rw [← Nat.cast_add, upP_natCast, upP_natCast, upP_natCast]
  push_cast
  ring

omit hp in
theorem upP_zero (r : ℕ) : upP p r 0 = 0 := by
  simpa using upP_natCast (p := p) r 0

theorem upP_mul_red (r : ℕ) (a : ZMod (p ^ r)) (x : ZMod (p ^ (r + 1))) :
    upP p r a * x = upP p r (a * redDn p r x) := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ← Nat.cast_mul, upP_natCast, upP_natCast]
  push_cast
  ring

/-- `y ↦ p y` as an additive map `ℤ/p^r → ℤ/p^{r+1}`. -/
noncomputable def upHom (p r : ℕ) [Fact p.Prime] : ZMod (p ^ r) →+ ZMod (p ^ (r + 1)) where
  toFun := upP p r
  map_zero' := upP_zero r
  map_add' := upP_add r

theorem mulVec_up (r : ℕ) (S' : Matrix (Fin n) (Fin n) (ZMod (p ^ r))) (x : Fin n → ZMod (p ^ (r + 1))) :
    (S'.map (upP p r)) *ᵥ x = fun a ↦ upP p r ((S' *ᵥ fun b ↦ redDn p r (x b)) a) := by
  funext a
  simp only [mulVec, dotProduct, Matrix.map_apply, upP_mul_red]
  exact (map_sum (upHom p r) _ _).symm

open Classical in
/-- `ν(pS' / p^{r+1}) = ν(S' / p^r)`. -/
theorem imCard_up (r : ℕ) (S' : Matrix (Fin n) (Fin n) (ZMod (p ^ r))) :
    imCard (S'.map (upP p r)) = imCard S' := by
  unfold imCard
  have hsurj : (univ.image fun x : Fin n → ZMod (p ^ (r + 1)) ↦ fun b ↦ redDn p r (x b)) = univ := by
    refine Finset.image_univ_of_surjective fun y ↦ ⟨fun b ↦ ((y b).val : ZMod (p ^ (r + 1))), ?_⟩
    funext b
    simp only [map_natCast, ZMod.natCast_zmod_val]
  have e : (univ.image fun x ↦ (S'.map (upP p r)) *ᵥ x) =
      ((univ.image fun x : Fin n → ZMod (p ^ (r + 1)) ↦ fun b ↦ redDn p r (x b)).image
        fun y ↦ S' *ᵥ y).image fun z ↦ fun a ↦ upP p r (z a) := by
    simp only [Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp_apply, mulVec_up]
  rw [e, hsurj, Finset.card_image_of_injective]
  intro u v huv
  funext a
  have := congrArg (fun z ↦ downP p r (z a)) huv
  simpa only [downP_upP] using this

omit hp in
theorem pairQ_val {q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) (ZMod q)) :
    pairQ A S = ((∑ i, ∑ j, A i j * ((S i j).val : ℤ) : ℤ) : ZMod q) := by
  simp only [pairQ, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

omit hp in
theorem pairQ_up (A : Matrix (Fin n) (Fin n) ℤ) (r : ℕ) (S' : Matrix (Fin n) (Fin n) (ZMod (p ^ r))) :
    pairQ A (S'.map (upP p r)) =
      (((p : ℤ) * ∑ i, ∑ j, A i j * ((S' i j).val : ℤ) : ℤ) : ZMod (p ^ (r + 1))) := by
  simp only [pairQ, Matrix.map_apply, upP]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

open Classical in
/-- **One level down**: the classes `S ≡ 0 (mod p)` at level `p^{r+1}` are `pS'`, and they sum to
the whole of level `p^r`. -/
theorem sum_red_zero (A : Matrix (Fin n) (Fin n) ℤ) (r : ℕ) (w : ℕ → ℂ) :
    ∑ S ∈ (symSet (p ^ (r + 1)) n).filter (fun S ↦ S.map (redH p r) = 0),
      w (imCard S) * (ZMod.stdAddChar (pairQ A S) : ℂ) = siegelW A (p ^ r) w := by
  unfold siegelW
  symm
  refine Finset.sum_nbij' (fun S' ↦ S'.map (upP p r)) (fun S ↦ S.map (downP p r)) ?_ ?_ ?_ ?_ ?_
  · intro S' hS'
    simp only [symSet, mem_filter, mem_univ, true_and] at hS' ⊢
    refine ⟨hS'.map _, ?_⟩
    ext a b
    simp only [Matrix.map_apply, Matrix.zero_apply, ZMod.castHom_apply, ZMod.cast_eq_val, upP_val]
    push_cast
    simp
  · intro S hS
    simp only [symSet, mem_filter, mem_univ, true_and] at hS ⊢
    exact hS.1.map _
  · intro S' _
    ext a b
    simp [downP_upP]
  · intro S hS
    simp only [mem_filter] at hS
    ext a b
    simp only [Matrix.map_apply]
    apply upP_downP
    have := congrFun (congrFun hS.2 a) b
    simp only [Matrix.map_apply, Matrix.zero_apply, ZMod.castHom_apply, ZMod.cast_eq_val] at this
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  · intro S' _
    rw [imCard_up, pairQ_up, pairQ_val, char_up]

end Down


/-! ## The collapse and the coefficients -/

section Collapse

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

open Classical in
/-- **The climb collapses**: at a good prime, `W_{p^{r+1}} = W_{p^r}` for `r ≥ 1`, for every weight
`w` (Hensel on `S ≢ 0`, one level down on `S ≡ 0`). -/
theorem siegelW_collapse (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) {r : ℕ}
    (hr : 1 ≤ r) (w : ℕ → ℂ) : siegelW A (p ^ (r + 1)) w = siegelW A (p ^ r) w := by
  rw [← sum_red_zero A r w]
  unfold siegelW
  rw [← Finset.sum_filter_add_sum_filter_not (symSet (p ^ (r + 1)) n)
    (fun S ↦ S.map (redH p r) = 0), hensel_sum A hA hr w, add_zero]

/-- **Every power collapses to the prime**: `W_{p^r} = W_p` for `r ≥ 1` at a good prime. -/
theorem siegelW_pow_eq_prime (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    {r : ℕ} (hr : 1 ≤ r) (w : ℕ → ℂ) : siegelW A (p ^ r) w = siegelW A p w := by
  induction r, hr using Nat.le_induction with
  | base => exact siegelW_congr A (pow_one p) w
  | succ r hr ih => rw [siegelW_collapse A hA hr w, ih]

open Classical in
/-- **`ν(S/p) = p^{rank S}`** over `𝔽_p`. -/
theorem imCard_eq_pow_rank (S : Matrix (Fin n) (Fin n) (ZMod p)) : imCard S = p ^ S.rank := by
  unfold imCard
  rw [← finrank_range_mulVecLin]
  calc #(univ.image fun x : Fin n → ZMod p ↦ S *ᵥ x)
        = Fintype.card (LinearMap.range S.mulVecLin) :=
          (Fintype.card_of_subtype _ fun y ↦ by simp [LinearMap.mem_range]).symm
    _ = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) (LinearMap.range S.mulVecLin) :=
          Module.card_eq_pow_finrank
    _ = p ^ Module.finrank (ZMod p) (LinearMap.range S.mulVecLin) := by rw [ZMod.card]

omit hp in
theorem rank_eq_zero_iff_of_field {K : Type*} [Field K] (S : Matrix (Fin n) (Fin n) K) :
    S.rank = 0 ↔ S = 0 := by
  constructor
  · intro h
    rw [← finrank_range_mulVecLin] at h
    have h1 : LinearMap.range S.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    rw [LinearMap.range_eq_bot] at h1
    ext i j
    have := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, mulVec_single_one] using this
  · rintro rfl
    exact rank_zero

/-- `c_j`, the coefficient of `X^j` in the local Siegel series: `W_{p^j}` with weight `[ν = p^j]`. -/
noncomputable def siegelCoeff (A : Matrix (Fin n) (Fin n) ℤ) (p j : ℕ) [Fact p.Prime] : ℂ :=
  siegelW A (p ^ j) fun m ↦ if m = p ^ j then 1 else 0

open Classical in
/-- The rank-`j` character sum over `Sym_n(𝔽_p)`. -/
noncomputable def rankSum (A : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) [Fact p.Prime] (j : ℕ) : ℂ :=
  ∑ S ∈ (symSet p n).filter (fun S ↦ S.rank = j), (ZMod.stdAddChar (pairQ A S) : ℂ)

/-- **`c_j` is the rank-`j` sum over `Sym_n(𝔽_p)`** at a good prime, `j ≥ 1`. -/
theorem siegelCoeff_eq_rankSum (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    {j : ℕ} (hj : 1 ≤ j) : siegelCoeff A p j = rankSum A p j := by
  classical
  unfold siegelCoeff
  rw [siegelW_pow_eq_prime A hA hj, siegelW, rankSum, Finset.sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [imCard_eq_pow_rank]
  by_cases h : S.rank = j
  · simp [h]
  · have h' : p ^ S.rank ≠ p ^ j := fun e ↦ h ((pow_right_inj₀ hp.out.pos hp.out.one_lt.ne').mp e)
    simp [h, h']

/-- Ranks above `n` do not occur. -/
theorem rankSum_eq_zero_of_lt (A : Matrix (Fin n) (Fin n) ℤ) {j : ℕ} (hj : n < j) :
    rankSum A p j = 0 := by
  classical
  unfold rankSum
  rw [Finset.filter_false_of_mem fun S _ ↦ ne_of_lt (lt_of_le_of_lt (rank_le_width S) hj),
    sum_empty]

/-- **`c_j = 0` for `j > n`**: the local Siegel series has degree at most `n`. -/
theorem siegelCoeff_eq_zero_of_lt (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    {j : ℕ} (hj : n < j) : siegelCoeff A p j = 0 := by
  rw [siegelCoeff_eq_rankSum A hA (by omega), rankSum_eq_zero_of_lt A hj]

theorem rankSum_zero (A : Matrix (Fin n) (Fin n) ℤ) : rankSum A p 0 = 1 := by
  classical
  unfold rankSum
  have : (symSet p n).filter (fun S ↦ S.rank = 0) = {0} := by
    ext S
    simp only [symSet, mem_filter, mem_univ, true_and, mem_singleton, rank_eq_zero_iff_of_field]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isSymm_zero, h⟩⟩
  rw [this, sum_singleton]
  simp [pairQ]

/-- The character `S ↦ e(⟨A, S⟩/p)` is nontrivial on `Sym_n(𝔽_p)` at a good prime, so its sum
vanishes. -/
theorem sum_sym_char_eq_zero (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    (hn : 0 < n) : ∑ S ∈ symSet p n, (ZMod.stdAddChar (pairQ A S) : ℂ) = 0 := by
  obtain ⟨i, k, hik⟩ : ∃ i k, gramP p A i k ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : gramP p A = 0 := Matrix.ext h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hu := isUnit_gramP hA
    rw [h0, Matrix.det_zero] at hu
    exact not_isUnit_zero hu
  set E : Matrix (Fin n) (Fin n) (ZMod p) := single i k 1 * 1 + 1 * (single i k 1)ᵀ with hE
  have hEs : E.IsSymm := isSymm_tangent isSymm_one _
  have hpair : pairQ A E = gramP p A i k := by
    rw [hE, pairQ_tangent A isSymm_one, Matrix.mul_one]
  refine sum_eq_zero_of_bij_shift _ _ (fun S ↦ S + E) (fun S ↦ S - E) ?_ ?_ ?_ ?_
    (stdAddChar_ne_one hik) ?_
  · intro S hS
    simp only [symSet, mem_filter, mem_univ, true_and] at hS ⊢
    exact hS.add hEs
  · intro S hS
    simp only [symSet, mem_filter, mem_univ, true_and] at hS ⊢
    exact hS.sub hEs
  · intro S _
    simp
  · intro S _
    simp
  · intro S _
    rw [pairQ_add, AddChar.map_add_eq_mul, hpair, mul_comm]

/-- **`Σ_j c_j = 0`**: the rank sums over `Sym_n(𝔽_p)` add up to zero. -/
theorem sum_rankSum_eq_zero (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    (hn : 0 < n) : ∑ j ∈ range (n + 1), rankSum A p j = 0 := by
  classical
  unfold rankSum
  rw [Finset.sum_fiberwise_of_maps_to (g := Matrix.rank) (t := range (n + 1))
    fun S _ ↦ mem_range.mpr (by have := rank_le_width S; omega)]
  exact sum_sym_char_eq_zero A hA hn

/-- **The factor `1 − X` in every degree**: `b_p(T, 1) = 1 + Σ_{j=1}^{n} c_j = 0` at a good
prime. -/
theorem siegel_series_one (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det)
    (hn : 0 < n) : 1 + ∑ j ∈ range n, siegelCoeff A p (j + 1) = 0 := by
  have h := sum_rankSum_eq_zero A hA hn
  rw [Finset.sum_range_succ', rankSum_zero] at h
  rw [← h, add_comm]
  congr 1
  exact sum_congr rfl fun j _ ↦ siegelCoeff_eq_rankSum A hA (by omega)

/-- **The degree-one coefficient is the genus-`n` prime rule**:
`(p − 1) c_1 = p #{v ≠ 0 : Q_A(v) = 0} − (pⁿ − 1)` at a good prime. -/
theorem siegelCoeff_one_rule (A : Matrix (Fin n) (Fin n) ℤ) (hA : ¬ (p : ℤ) ∣ (A + Aᵀ).det) :
    ((p : ℂ) - 1) * siegelCoeff A p 1 =
      p * #((univ.filter fun v : Fin n → ZMod p ↦ v ≠ 0).filter
        fun v ↦ quadA (A.map (Int.cast : ℤ → ZMod p)) v = 0) - ((p : ℂ) ^ n - 1) := by
  classical
  rw [siegelCoeff_eq_rankSum A hA le_rfl, ← genus_prime_rule]
  congr 1
  unfold rankSum rankOneSym symSet
  rw [Finset.filter_filter]
  rfl

end Collapse

end TauTrack.Siegel
