module

public import TauTrack.HurwitzQuaternions.PallCount
public import TauTrack.Hub.TauTermByTerm
public import Mathlib.Tactic

/-!
# Gauss's three-squares formula on square classes (S73 §22)

Gauss's theorem (*Disquisitiones* art. 291–292, 1801) counts representations by three squares
through class numbers; in Hurwitz's normalisation it reads

  `r₃(n) = 12 (H(4n) − 2H(n))`

(Hurwitz 1885; Zagier's form of the weight-`3/2` Eisenstein series). This file proves that the
two sides obey the same laws on square classes, so that Gauss for **squarefree** `n` gives Gauss
for **every** `n`.

* `cohenAF_sq_mul`: Cohen's factor `c = (μχ) ⋆ σ₁` satisfies `c(p²m) = (p + 1)c(pm) − p c(m)`.
* **`hurwitz_rec_odd`**: Hurwitz's recursion for `H` at every odd prime,
  `H(p²N) = (p + 1 − (−N/p))H(N) − p H(N/p²)`, from Cohen's formula
  `H(n₀f²) = H(n₀)·c(f)` (`Hub.hurwitz_eq_hurwitz_mul_cohenAF`).
* **`hurwitz_sixteen`**: `H(16n) − 3H(4n) + 2H(n) = 0`.
* `gaussRHS_four_mul`, **`gaussRHS_rec_odd`**: `G(n) = 12(H(4n) − 2H(n))` obeys `G(4n) = G(n)` and
  the recursion that `r₃` obeys (`PallCount.hurwitzRecAt_prime`, `LatticeShells.r3_four_mul`).
* **`gauss_of_squarefree`**: Gauss for squarefree `n` implies Gauss for every `n`.
* `hurwitz_four_mul_of_mod_eight_seven`, `hurwitz_four_mul_of_mod_eight_three`:
  `H(4N) = 2H(N)` for `N ≡ 7` and `H(4N) = 4H(N)` for `N ≡ 3 (mod 8)`.
* **`gauss_of_squarefree_classical`**: the named input in Gauss's own shape, on squarefree `n`:
  `r₃(n) = 12H(4n)` for `n ≡ 1, 2 (mod 4)` and `r₃(n) = 24H(n)` for `n ≡ 3 (mod 8)`;
  the class `n ≡ 7 (mod 8)` is proved here (both sides vanish, Legendre).
* `gauss_squarefree_lt_32`: the named input holds for `n < 32` (`LatticeShells.r3_eq_hurwitz`).
-/

@[expose] public section

open Finset ArithmeticFunction

namespace TauTrack.HurwitzQuaternions.GaussSquareClass

open LatticeShells TauCeti TauCeti.Multiquadratic TauTrack.Hub

/-! ### Cohen's factor `c = (μχ) ⋆ σ₁` -/

section Cohen

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

theorem isMultiplicative_cohenAF : (cohenAF χ).IsMultiplicative := by
  rw [cohenAF, sigmaC]
  exact (isMultiplicative_moebius.intCast.pmul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (isMultiplicative_zeta.natCast.mul (isMultiplicative_powC 1))

/-- The local factor obeys the recursion of `(1 − X)(1 − pX)`. -/
theorem cohenAF_prime_pow_add_two {p : ℕ} (hp : p.Prime) (a : ℕ) :
    cohenAF χ (p ^ (a + 2)) =
      (p + 1) * cohenAF χ (p ^ (a + 1)) - p * cohenAF χ (p ^ a) := by
  simp only [cohenAF_prime_pow χ hp, Siegel.sigP, sum_range_succ]
  ring

theorem cohenAF_prime {p : ℕ} (hp : p.Prime) : cohenAF χ p = p + 1 - χ p := by
  have h := cohenAF_prime_pow χ hp 1
  simp only [pow_one, Siegel.sigP, sum_range_succ, sum_range_zero, pow_zero] at h
  rw [h]
  ring

theorem cohenAF_pow_mul {p : ℕ} (hp : p.Prime) {g : ℕ} (hg : ¬ p ∣ g) (k : ℕ) :
    cohenAF χ (p ^ k * g) = cohenAF χ (p ^ k) * cohenAF χ g :=
  (isMultiplicative_cohenAF χ).map_mul_of_coprime
    (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hg))

/-- **`c(p²m) = (p + 1)c(pm) − p c(m)`** for every `m ≠ 0`. -/
theorem cohenAF_sq_mul {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    cohenAF χ (p ^ 2 * m) = (p + 1) * cohenAF χ (p * m) - p * cohenAF χ m := by
  obtain ⟨v, g, hg, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have e1 : p ^ 2 * (p ^ v * g) = p ^ (v + 2) * g := by ring
  have e2 : p * (p ^ v * g) = p ^ (v + 1) * g := by ring
  rw [e1, e2, cohenAF_pow_mul χ hp hg, cohenAF_pow_mul χ hp hg, cohenAF_pow_mul χ hp hg,
    cohenAF_prime_pow_add_two χ hp]
  ring

theorem cohenAF_prime_mul {p : ℕ} (hp : p.Prime) {f : ℕ} (hf : ¬ p ∣ f) :
    cohenAF χ (p * f) = (p + 1 - χ p) * cohenAF χ f := by
  have h := cohenAF_pow_mul χ hp hf 1
  rw [pow_one] at h
  rw [h, cohenAF_prime χ hp]

end Cohen

/-! ### Square classes and fundamental discriminants -/

/-- Every `N > 0` with `−N ≡ 0, 1 (mod 4)` is `n₀f²` with `−n₀` a fundamental discriminant. -/
theorem exists_fund_decomp {N : ℕ} (hN : 0 < N) (h4 : N % 4 = 0 ∨ N % 4 = 3) :
    ∃ (n₀ f : ℕ) (_ : Int.IsFundamentalDiscr (-(n₀ : ℤ))), f ≠ 0 ∧ N = n₀ * f ^ 2 := by
  obtain ⟨f, D₀, hD, hEq⟩ :=
    Int.exists_isFundamentalDiscr_eq_sq_mul (D := -(N : ℤ)) (by omega) (by omega)
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hEq
    omega
  have hpos : (0 : ℤ) < (f : ℤ) ^ 2 := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hf) 2
  have hD0 : D₀ < 0 := by
    by_contra h
    push Not at h
    nlinarith
  lift -D₀ to ℕ using (by omega) with n₀ hn₀
  refine ⟨n₀, f, ?_, hf, ?_⟩
  · rwa [hn₀, neg_neg]
  · have : (N : ℤ) = n₀ * f ^ 2 := by rw [hn₀]; linear_combination -hEq
    exact_mod_cast this

theorem sq_mul_mod_four {p : ℕ} (hp : Odd p) (M : ℕ) : p ^ 2 * M % 4 = M % 4 := by
  obtain ⟨k, rfl⟩ := hp
  have : (2 * k + 1) ^ 2 * M = 4 * ((k ^ 2 + k) * M) + M := by ring
  omega

theorem sq_mod_eight {f : ℕ} (hf : ¬ 2 ∣ f) : f ^ 2 % 8 = 1 := by
  have h : f % 8 = 1 ∨ f % 8 = 3 ∨ f % 8 = 5 ∨ f % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h]

/-- Cohen's formula with the square factor not yet removed: `H(n₀g²) = H(n₀)c(g)` for `g ≠ 0`. -/
theorem hurwitz_cohen {n₀ : ℕ} (hD : Int.IsFundamentalDiscr (-(n₀ : ℤ))) {g : ℕ} (hg : g ≠ 0) :
    (hurwitzClassNumber (n₀ * g ^ 2) : ℂ) =
      hurwitzClassNumber n₀ * cohenAF (fundamentalDiscriminantCharCast ℂ (-(n₀ : ℤ)) hD) g := by
  have : NeZero g := ⟨hg⟩
  exact hurwitz_eq_hurwitz_mul_cohenAF hD g

/-- The value of the fundamental character at `2` through `χ₈`. -/
theorem charCast_two {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    fundamentalDiscriminantCharCast ℂ D hD 2 =
      ((if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1 : ℤ) : ℂ) := by
  have h := fundamentalDiscriminantChar_two hD
  rw [ZMod.χ₈_int_eq_if_mod_eight] at h
  rw [← h]
  exact fundamentalDiscriminantCharCast_apply hD 2

/-! ### Hurwitz's recursion for `H` at odd primes -/

section Odd

variable {p : ℕ} [hp : Fact p.Prime]

theorem jacobiSym_sq_mul {a : ℤ} {f : ℕ} (hf : ¬ p ∣ f) :
    jacobiSym (a * (f : ℤ) ^ 2) p = jacobiSym a p := by
  rw [jacobiSym.mul_left, jacobiSym.sq_one', mul_one]
  rw [Int.gcd_natCast_natCast]
  exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hf))

theorem jacobiSym_eq_zero_of_dvd {a : ℤ} (h : (p : ℤ) ∣ a) : jacobiSym a p = 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

/-- **Hurwitz's recursion for the class number at every odd prime**:
`H(p²N) = (p + 1 − (−N/p))H(N) − p H(N/p²)`, the second term only when `p² ∣ N`. -/
theorem hurwitz_rec_odd (hp2 : p ≠ 2) (N : ℕ) :
    hurwitzClassNumber (p ^ 2 * N) =
      ((p : ℚ) + 1 - jacobiSym (-(N : ℤ)) p) * hurwitzClassNumber N -
        if p ^ 2 ∣ N then (p : ℚ) * hurwitzClassNumber (N / p ^ 2) else 0 := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [jacobiSym.zero_left hp.out.one_lt]
    ring
  by_cases h4 : N % 4 = 1 ∨ N % 4 = 2
  · have h0 : ∀ M, M % 4 = 1 ∨ M % 4 = 2 → hurwitzClassNumber M = 0 :=
      fun M hM => hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two hM
    rw [h0 N h4, h0 (p ^ 2 * N) (by rw [sq_mul_mod_four hodd]; exact h4)]
    split_ifs with hd
    · obtain ⟨M, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (pow_pos hp.out.pos 2), h0 M (by
        rw [sq_mul_mod_four hodd] at h4; exact h4)]
      ring
    · ring
  obtain ⟨n₀, f, hD, hf, rfl⟩ := exists_fund_decomp hN (by omega)
  set χ := fundamentalDiscriminantCharCast ℂ (-(n₀ : ℤ)) hD
  by_cases hpf : p ∣ f
  · obtain ⟨f₁, rfl⟩ := hpf
    have hf₁ : f₁ ≠ 0 := by rintro rfl; simp at hf
    have hJ : jacobiSym (-((n₀ * (p * f₁) ^ 2 : ℕ) : ℤ)) p = 0 :=
      jacobiSym_eq_zero_of_dvd ⟨-(n₀ * p * f₁ ^ 2 : ℤ), by push_cast; ring⟩
    have hdvd : p ^ 2 ∣ n₀ * (p * f₁) ^ 2 := ⟨n₀ * f₁ ^ 2, by ring⟩
    have hdiv : n₀ * (p * f₁) ^ 2 / p ^ 2 = n₀ * f₁ ^ 2 := by
      rw [show n₀ * (p * f₁) ^ 2 = p ^ 2 * (n₀ * f₁ ^ 2) by ring,
        Nat.mul_div_cancel_left _ (pow_pos hp.out.pos 2)]
    rw [hJ, ite_eq_left hdvd, hdiv]
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [show p ^ 2 * (n₀ * (p * f₁) ^ 2) = n₀ * (p ^ 2 * f₁) ^ 2 by ring,
      hurwitz_cohen hD (mul_ne_zero (pow_ne_zero 2 hp.out.ne_zero) hf₁),
      hurwitz_cohen hD (mul_ne_zero hp.out.ne_zero hf₁), hurwitz_cohen hD hf₁,
      cohenAF_sq_mul χ hp.out hf₁]
    ring
  · have hndvd : ¬ p ^ 2 ∣ n₀ * f ^ 2 := by
      intro h
      have hcop : Nat.Coprime (p ^ 2) (f ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpf)
      have h2 : p ^ 2 ∣ n₀ := hcop.dvd_of_dvd_mul_right h
      apply hD.2.2 p hp.out hodd
      exact_mod_cast (Int.natCast_dvd_natCast.2 h2).neg_right
    have hJ : jacobiSym (-((n₀ * f ^ 2 : ℕ) : ℤ)) p = jacobiSym (-(n₀ : ℤ)) p := by
      rw [← jacobiSym_sq_mul (a := -(n₀ : ℤ)) hpf]
      push_cast
      ring_nf
    have hχ : χ p = (jacobiSym (-(n₀ : ℤ)) p : ℂ) := by
      rw [fundamentalDiscriminantCharCast_natCast_eq_legendreSym hD hp2,
        jacobiSym.legendreSym.to_jacobiSym]
    rw [hJ, ite_eq_right hndvd, sub_zero]
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [show p ^ 2 * (n₀ * f ^ 2) = n₀ * (p * f) ^ 2 by ring,
      hurwitz_cohen hD (mul_ne_zero hp.out.ne_zero hf), hurwitz_cohen hD hf,
      cohenAF_prime_mul χ hp.out hpf, hχ]
    ring

end Odd

/-! ### The law at `2` -/

/-- **`H(16n) − 3H(4n) + 2H(n) = 0`** for every `n`. -/
theorem hurwitz_sixteen (n : ℕ) :
    hurwitzClassNumber (16 * n) - 3 * hurwitzClassNumber (4 * n) +
      2 * hurwitzClassNumber n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    norm_num
  by_cases h4 : n % 4 = 1 ∨ n % 4 = 2
  · rw [hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two h4]
    obtain ⟨n₀, f, hD, hf, he⟩ := exists_fund_decomp (N := 4 * n) (by omega) (by omega)
    have hodd : ¬ 2 ∣ f := by
      rintro ⟨f₁, rfl⟩
      have hn' : n = n₀ * f₁ ^ 2 := by
        have : 4 * n = 4 * (n₀ * f₁ ^ 2) := by rw [he]; ring
        omega
      have hn₀ := hD.1
      have hm : n₀ % 4 = 0 ∨ n₀ % 4 = 3 := by omega
      rcases Nat.even_or_odd f₁ with ⟨g, rfl⟩ | hf₁
      · have : n₀ * (g + g) ^ 2 = 4 * (n₀ * g ^ 2) := by ring
        omega
      · have h1 : f₁ ^ 2 % 4 = 1 := by
          have := sq_mul_mod_four hf₁ 1
          simpa using this
        have : n₀ * f₁ ^ 2 % 4 = n₀ % 4 := by
          rw [Nat.mul_mod, h1, mul_one, Nat.mod_mod]
        omega
    have h4n₀ : 4 ∣ n₀ := by
      have hcop : Nat.Coprime 4 (f ^ 2) := by
        have : Nat.Coprime 2 f := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
        simpa using Nat.Coprime.pow 2 2 this
      exact hcop.dvd_of_dvd_mul_right ⟨n, by rw [← he]⟩
    have hχ2 : fundamentalDiscriminantCharCast ℂ (-(n₀ : ℤ)) hD 2 = 0 := by
      rw [charCast_two, ite_eq_left (by omega)]
      simp
    have e : 16 * n = n₀ * (2 * f) ^ 2 := by
      rw [show 16 * n = 4 * (4 * n) by ring, he]
      ring
    rw [e, he]
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [hurwitz_cohen hD (mul_ne_zero two_ne_zero hf), hurwitz_cohen hD hf,
      cohenAF_prime_mul _ Nat.prime_two hodd]
    push_cast
    rw [hχ2]
    ring
  · obtain ⟨n₀, f, hD, hf, rfl⟩ := exists_fund_decomp hn (by omega)
    rw [show 16 * (n₀ * f ^ 2) = n₀ * (2 ^ 2 * f) ^ 2 by ring,
      show 4 * (n₀ * f ^ 2) = n₀ * (2 * f) ^ 2 by ring]
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [hurwitz_cohen hD (mul_ne_zero (by norm_num) hf),
      hurwitz_cohen hD (mul_ne_zero two_ne_zero hf), hurwitz_cohen hD hf,
      show 4 * f = 2 ^ 2 * f by norm_num, cohenAF_sq_mul _ Nat.prime_two hf]
    push_cast
    ring

/-! ### Gauss's right-hand side -/

/-- **Gauss's right-hand side** `G(n) = 12(H(4n) − 2H(n))`. -/
noncomputable def gaussRHS (n : ℕ) : ℚ :=
  12 * (hurwitzClassNumber (4 * n) - 2 * hurwitzClassNumber n)

theorem gaussRHS_zero : gaussRHS 0 = 1 := by
  simp [gaussRHS]
  norm_num

/-- **`G(4n) = G(n)`**, matching `r₃(4n) = r₃(n)`. -/
theorem gaussRHS_four_mul (n : ℕ) : gaussRHS (4 * n) = gaussRHS n := by
  have h := hurwitz_sixteen n
  simp only [gaussRHS, show 4 * (4 * n) = 16 * n by ring]
  linarith

/-- **`G` obeys Hurwitz's recursion at every odd prime**, as `r₃` does. -/
theorem gaussRHS_rec_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    gaussRHS (p ^ 2 * n) =
      ((p : ℚ) + 1 - jacobiSym (-(n : ℤ)) p) * gaussRHS n -
        if p ^ 2 ∣ n then (p : ℚ) * gaussRHS (n / p ^ 2) else 0 := by
  have h2p : ¬ p ∣ 2 := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
  have hJ : jacobiSym (-((4 * n : ℕ) : ℤ)) p = jacobiSym (-(n : ℤ)) p := by
    rw [← jacobiSym_sq_mul (a := -(n : ℤ)) (f := 2) h2p]
    push_cast
    ring_nf
  have hcop : Nat.Coprime (p ^ 2) 4 := by
    have := Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h2p)
    simpa using this
  have hd4 : p ^ 2 ∣ 4 * n ↔ p ^ 2 ∣ n :=
    ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => h.mul_left 4⟩
  have h4 := hurwitz_rec_odd hp2 (4 * n)
  have h1 := hurwitz_rec_odd hp2 n
  rw [hJ] at h4
  simp only [gaussRHS, show 4 * (p ^ 2 * n) = p ^ 2 * (4 * n) by ring, h4, h1]
  by_cases hd : p ^ 2 ∣ n
  · simp only [hd4.2 hd, hd, ite_true, Nat.mul_div_assoc 4 hd]
    ring
  · simp only [mt hd4.1 hd, hd, ite_false]
    ring

/-! ### The reduction -/

/-- **Gauss for squarefree `n` gives Gauss for every `n`**: both sides obey `F(4n) = F(n)` and
Hurwitz's recursion at odd primes, and agree at `0`. -/
theorem gauss_of_squarefree (h : ∀ n, Squarefree n → (r3 n : ℚ) = gaussRHS n) (n : ℕ) :
    (r3 n : ℚ) = gaussRHS n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [r3_zero, gaussRHS_zero]
    norm_num
  by_cases hsq : Squarefree n
  · exact h n hsq
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨q, hq, hqq⟩ := hsq
  have hq' : q.Prime := hq
  obtain ⟨m, rfl⟩ := hqq
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hn
    · exact h
  have hq2 : 2 ≤ q := hq'.two_le
  have hlt : m < q * q * m := by
    have : 4 ≤ q * q := by nlinarith
    nlinarith
  by_cases h2 : q = 2
  · subst h2
    rw [show 2 * 2 * m = 4 * m by ring, r3_four_mul, gaussRHS_four_mul]
    exact ih m hlt
  have : Fact q.Prime := ⟨hq'⟩
  have hr := PallCount.hurwitzRecAt_prime (p := q) h2 m
  have hg := gaussRHS_rec_odd (p := q) h2 m
  unfold RayEuler.HurwitzRecAt at hr
  rw [show q * q * m = q ^ 2 * m by ring, hg]
  have hm' := ih m hlt
  by_cases hd : q ^ 2 ∣ m
  · rw [ite_eq_left hd] at hr ⊢
    have hlt' : m / q ^ 2 < q * q * m :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    have := congrArg (Int.cast : ℤ → ℚ) hr
    push_cast at this
    rw [this, hm', ih _ hlt']
  · rw [ite_eq_right hd] at hr ⊢
    have := congrArg (Int.cast : ℤ → ℚ) hr
    push_cast at this
    rw [this, hm']

/-! ### Gauss's three classes -/

/-- For `N ≡ 3 (mod 4)` the factor at `2` is `3 − χ₈(−N)`: `H(4N) = (3 − χ(2))H(N)`. -/
theorem hurwitz_four_mul_of_mod_four_three {N : ℕ} (hN : N % 4 = 3) :
    ∃ e : ℤ, (e = 1 ↔ (-(N : ℤ)) % 8 = 1) ∧ (e = -1 ↔ (-(N : ℤ)) % 8 = 5) ∧
      hurwitzClassNumber (4 * N) = (3 - e) * hurwitzClassNumber N := by
  obtain ⟨n₀, f, hD, hf, rfl⟩ := exists_fund_decomp (N := N) (by omega) (by omega)
  have hodd : ¬ 2 ∣ f := by
    rintro ⟨g, rfl⟩
    have : n₀ * (2 * g) ^ 2 = 4 * (n₀ * g ^ 2) := by ring
    omega
  have h8 : ((f : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast sq_mod_eight hodd
  have hmod : (-((n₀ * f ^ 2 : ℕ) : ℤ)) % 8 = (-(n₀ : ℤ)) % 8 := by
    push_cast
    rw [show -((n₀ : ℤ) * f ^ 2) = (f : ℤ) ^ 2 * (-(n₀ : ℤ)) by ring, Int.mul_emod, h8, one_mul,
      Int.emod_emod_of_dvd _ (by norm_num)]
  have hodd₀ : (-(n₀ : ℤ)) % 2 ≠ 0 := by
    intro h
    have : (n₀ * f ^ 2) % 2 = 0 := by
      rw [Nat.mul_mod]
      have : n₀ % 2 = 0 := by omega
      rw [this, zero_mul, Nat.zero_mod]
    omega
  refine ⟨if (-(n₀ : ℤ)) % 8 = 1 ∨ (-(n₀ : ℤ)) % 8 = 7 then 1 else -1, ?_, ?_, ?_⟩
  · rw [hmod]
    have h41 := hD.1
    by_cases h : (-(n₀ : ℤ)) % 8 = 1 ∨ (-(n₀ : ℤ)) % 8 = 7
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega
  · rw [hmod]
    have h41 := hD.1
    by_cases h : (-(n₀ : ℤ)) % 8 = 1 ∨ (-(n₀ : ℤ)) % 8 = 7
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega
  · apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [show 4 * (n₀ * f ^ 2) = n₀ * (2 * f) ^ 2 by ring,
      hurwitz_cohen hD (mul_ne_zero two_ne_zero hf),
      hurwitz_cohen hD hf, cohenAF_prime_mul _ Nat.prime_two hodd]
    push_cast
    rw [charCast_two, ite_eq_right hodd₀]
    split_ifs <;> push_cast <;> ring

/-- **`H(4N) = 2H(N)` for `N ≡ 7 (mod 8)`**. -/
theorem hurwitz_four_mul_of_mod_eight_seven {N : ℕ} (hN : N % 8 = 7) :
    hurwitzClassNumber (4 * N) = 2 * hurwitzClassNumber N := by
  obtain ⟨e, he1, -, h⟩ := hurwitz_four_mul_of_mod_four_three (N := N) (by omega)
  rw [h, he1.2 (by omega)]
  norm_num

/-- **`H(4N) = 4H(N)` for `N ≡ 3 (mod 8)`**. -/
theorem hurwitz_four_mul_of_mod_eight_three {N : ℕ} (hN : N % 8 = 3) :
    hurwitzClassNumber (4 * N) = 4 * hurwitzClassNumber N := by
  obtain ⟨e, -, he5, h⟩ := hurwitz_four_mul_of_mod_four_three (N := N) (by omega)
  rw [h, he5.2 (by omega)]
  norm_num

/-- **Gauss at `n ≡ 7 (mod 8)`**, every `n`: `r₃(n) = 0 = G(n)` (Legendre; `H(4n) = 2H(n)`). -/
theorem gauss_of_mod_eight_seven {n : ℕ} (hn : n % 8 = 7) : (r3 n : ℚ) = gaussRHS n := by
  rw [gaussRHS, hurwitz_four_mul_of_mod_eight_seven hn,
    show n = 8 * (n / 8) + 7 by omega, r3_eight_mul_add_seven]
  ring

/-- **The reduction in Gauss's own shape.** If, for squarefree `n`, `r₃(n) = 12H(4n)` when
`n ≡ 1, 2 (mod 4)` and `r₃(n) = 24H(n)` when `n ≡ 3 (mod 8)`, then `r₃(n) = 12(H(4n) − 2H(n))`
for every `n`. -/
theorem gauss_of_squarefree_classical
    (h12 : ∀ n, Squarefree n → (n % 4 = 1 ∨ n % 4 = 2) →
      (r3 n : ℚ) = 12 * hurwitzClassNumber (4 * n))
    (h3 : ∀ n, Squarefree n → n % 8 = 3 → (r3 n : ℚ) = 24 * hurwitzClassNumber n) (n : ℕ) :
    (r3 n : ℚ) = gaussRHS n := by
  refine gauss_of_squarefree (fun m hm => ?_) n
  have h4 : ¬ 4 ∣ m := fun h => by
    have := hm 2 (by simpa using h)
    simp at this
  by_cases h12' : m % 4 = 1 ∨ m % 4 = 2
  · rw [h12 m hm h12', gaussRHS, hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two h12']
    ring
  by_cases h3' : m % 8 = 3
  · rw [h3 m hm h3', gaussRHS, hurwitz_four_mul_of_mod_eight_three h3']
    ring
  exact gauss_of_mod_eight_seven (by omega)

/-- **The named input holds below `32`** (`LatticeShells.r3_eq_hurwitz`, by computation). -/
theorem gauss_squarefree_lt_32 {n : ℕ} (hn : n < 32) : (r3 n : ℚ) = gaussRHS n :=
  r3_eq_hurwitz hn

end TauTrack.HurwitzQuaternions.GaussSquareClass
