module

public import TauTrack.LatticeLadder.AtIMultiplicative
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The Euler factors of the rungs at `i`

`c_j(N) = Σ αʲ` over the primary Gaussian integers of norm `N` (`cG`, `LatticeLadder/AtIMultiplicative.lean`;
`rungI j N = 2·c_j(N)`). The fibre of a prime power, by unique factorisation at one prime in
Mathlib's `GaussianInt`:

* split prime `p ≡ 1 (mod 4)`, `p = π·π̄` with `π` primary: the fibre of `pᵉ` is the `e + 1`
  elements `πᵃ·π̄^{e−a}` (`cG_split`), so
  **`c_j(p^{e+2}) = c_j(p)·c_j(p^{e+1}) − pʲ·c_j(pᵉ)`** (`cG_split_pow`, `rungI_split_pow`): the local
  factor is `1/(1 − c_j(p)·T + pʲ·T²)`;
* inert prime `p ≡ 3 (mod 4)`: the fibre of `p^{2e}` is the single element `(−p)ᵉ`, that of
  `p^{2e+1}` is empty: **`c_j(p^{2e}) = (−p)^{ej}`**, `c_j(p^{2e+1}) = 0` (`cG_inert_even`,
  `cG_inert_odd`): the local factor is `1/(1 − (−p)ʲ·T²)`;
* `p = 2`: the fibre of `2ᵉ` is empty for `e ≥ 1` (`cG_two_pow`); `c_j(1) = 1` (`cG_one`).

`rungIFun j` is `N ↦ c_j(N) = rungI j N / 2` as an integer-valued arithmetic function;
`rungFun_isMultiplicative`: it is multiplicative, with the local values above
(`rungFun_split_pow`, `rungFun_inert_even`, `rungFun_inert_odd`, `rungFun_two_pow`).

The primes of `ℤ[i]` above an inert prime are Mathlib's
(`GaussianInt.prime_of_nat_prime_of_mod_four_eq_three`); the primary point above a split prime is
S54's `gauss32`. These are the Euler factors of Hecke's `L(ψʲ, s)` (classical); the statements here
are for the lattice sums of this library. S56 stage 4(d) (the unpublished plan of S56).
-/

@[expose] public section

open Finset

namespace TauTrack.LatticeLadder

open TauTrack.CMCurves TauTrack.LatticeCounts

local notation "ℤ[i]" => GaussianInt

theorem intCast_inj' {a b : ℤ} (h : (a : ℤ[i]) = b) : a = b := by
  have := congrArg Zsqrtd.re h
  rwa [Zsqrtd.re_intCast, Zsqrtd.re_intCast] at this

theorem primary_one : Primary (1 : ℤ[i]) := by
  unfold Primary
  rw [Zsqrtd.re_one, Zsqrtd.im_one]
  constructor <;> norm_num

theorem Primary.pow {a : ℤ[i]} (ha : Primary a) (n : ℕ) : Primary (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact primary_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

/-- The only primary element of norm 1 is 1. -/
theorem primary_unit {u : ℤ[i]} (hu : u * star u = 1) (hp : Primary u) : u = 1 := by
  obtain ⟨x, y⟩ := u
  have hn : x ^ 2 + y ^ 2 = 1 := by
    have := congrArg Zsqrtd.re hu
    rw [mul_star_eq, Zsqrtd.re_intCast, Zsqrtd.re_one] at this
    exact this
  obtain ⟨p1, p2⟩ := hp
  change (4 : ℤ) ∣ x - 1 + y at p1
  change (4 : ℤ) ∣ y - x + 1 at p2
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  interval_cases x <;> interval_cases y <;>
    first
    | (exfalso; revert hn; decide)
    | (exfalso; omega)
    | rfl

/-! ### The sum over a fibre given as a list -/

theorem cG_eq_sum {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → ℤ[i])
    (hf : ∀ a ∈ s, f a * star (f a) = (N : ℤ[i]) ∧ Primary (f a))
    (hinj : Set.InjOn f s)
    (hsurj : ∀ z : ℤ[i], z * star z = (N : ℤ[i]) → Primary z → ∃ a ∈ s, f a = z) (j : ℕ) :
    cG j N = ∑ a ∈ s, f a ^ j := by
  unfold cG
  symm
  refine sum_nbij (fun a ↦ (-(f a).re, (f a).im / 2)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_fib, toG_of_primary (hf a ha).2]
    exact hf a ha
  · intro a ha b hb hab
    have ha' := mem_coe.mp ha
    have hb' := mem_coe.mp hb
    apply hinj ha hb
    have := congrArg toG hab
    change toG (-(f a).re, (f a).im / 2) = toG (-(f b).re, (f b).im / 2) at this
    rwa [toG_of_primary (hf a ha').2, toG_of_primary (hf b hb').2] at this
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_fib.mp (mem_coe.mp hv)
    obtain ⟨a, ha, hfa⟩ := hsurj _ h1 h2
    refine ⟨a, mem_coe.mpr ha, toG_injective ?_⟩
    show toG (-(f a).re, (f a).im / 2) = toG v
    rw [toG_of_primary (hf a ha).2, hfa]
  · intro a ha
    rw [toG_of_primary (hf a ha).2]

theorem fib_eq_empty {N : ℕ} (h : N % 4 ≠ 1) : fib (N : ℤ) = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv ↦ ?_
  rw [fib, Set.Finite.mem_toFinset, gaussFibre_eq_empty h] at hv
  exact hv

theorem cG_of_mod_four (j : ℕ) {N : ℕ} (h : N % 4 ≠ 1) : cG j (N : ℤ) = 0 := by
  rw [cG, fib_eq_empty h, sum_empty]

/-- `c_j(1) = 1`: the fibre of 1 is the point 1. -/
theorem cG_one (j : ℕ) : cG j 1 = 1 := by
  have h := cG_eq_sum (N := 1) ({0} : Finset ℕ) (fun _ ↦ (1 : ℤ[i]))
    (fun _ _ ↦ ⟨by simp, primary_one⟩)
    (by intro a ha b hb _
        simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb])
    (by intro z hz hp
        exact ⟨0, mem_singleton_self 0, (primary_unit (by simpa using hz) hp).symm⟩) j
  rw [h]
  simp

/-! ### The prime 2 and the inert primes -/

theorem cG_two_pow (j e : ℕ) : cG j ((2 : ℤ) ^ (e + 1)) = 0 := by
  have h : (2 : ℕ) ^ (e + 1) % 4 ≠ 1 := by
    have : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
    omega
  have := cG_of_mod_four j h
  rwa [Nat.cast_pow] at this

theorem pow_odd_mod_four {p : ℕ} (h4 : p % 4 = 3) (e : ℕ) : p ^ (2 * e + 1) % 4 = 3 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, h4]
  norm_num

theorem cG_inert_odd {p : ℕ} (h4 : p % 4 = 3) (j e : ℕ) : cG j ((p : ℤ) ^ (2 * e + 1)) = 0 := by
  have := cG_of_mod_four j (N := p ^ (2 * e + 1)) (by rw [pow_odd_mod_four h4]; norm_num)
  rwa [Nat.cast_pow] at this

/-- A Gaussian integer of norm `p^{2e}`, `p` prime in `ℤ[i]`, is `pᵉ` times an element of
norm 1. -/
theorem inert_norm {p : ℕ} (hp : Prime (p : ℤ[i])) :
    ∀ (e : ℕ) (γ : ℤ[i]), γ * star γ = (p : ℤ[i]) ^ (2 * e) →
      ∃ δ : ℤ[i], γ = (p : ℤ[i]) ^ e * δ ∧ δ * star δ = 1 := by
  intro e
  induction e with
  | zero =>
    intro γ h
    exact ⟨γ, by simp, by simpa using h⟩
  | succ e ih =>
    intro γ h
    have hp0 : (p : ℤ[i]) ≠ 0 := hp.ne_zero
    have hdvd : (p : ℤ[i]) ∣ γ * star γ := by
      rw [h]
      exact dvd_pow_self _ (by omega)
    have hγ : (p : ℤ[i]) ∣ γ := by
      rcases hp.dvd_or_dvd hdvd with h1 | h1
      · exact h1
      · obtain ⟨c, hc⟩ := h1
        refine ⟨star c, ?_⟩
        have := congrArg star hc
        rw [star_star, star_mul', star_natCast] at this
        exact this
    obtain ⟨γ', rfl⟩ := hγ
    have h' : γ' * star γ' = (p : ℤ[i]) ^ (2 * e) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      rw [star_mul', star_natCast] at h
      rw [show 2 * (e + 1) = 2 * e + 2 by ring, pow_add] at h
      linear_combination h
    obtain ⟨δ, rfl, hδ⟩ := ih γ' h'
    exact ⟨δ, by rw [pow_succ]; ring, hδ⟩

/-- **Inert prime, even power**: the fibre of `p^{2e}` is the single point `(−p)ᵉ`. -/
theorem cG_inert_even (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (j e : ℕ) :
    cG j ((p : ℤ) ^ (2 * e)) = ((-(p : ℤ[i])) ^ e) ^ j := by
  have hprime := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4
  have hprim : Primary ((-(p : ℤ[i])) ^ e) := by
    refine Primary.pow ?_ e
    unfold Primary
    rw [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    constructor <;> omega
  have hsq : (-(p : ℤ[i])) ^ e * (-(p : ℤ[i])) ^ e = (p : ℤ[i]) ^ (2 * e) := by
    rw [← pow_add, ← two_mul, Even.neg_pow (even_two_mul e)]
  have hcast : (((p : ℤ) ^ (2 * e) : ℤ) : ℤ[i]) = (p : ℤ[i]) ^ (2 * e) := by norm_cast
  have h1 : ((-1 : ℤ[i]) ^ e) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h := cG_eq_sum (N := (p : ℤ) ^ (2 * e)) ({0} : Finset ℕ) (fun _ ↦ (-(p : ℤ[i])) ^ e)
    (fun _ _ ↦ ⟨by rw [star_pow, star_neg, star_natCast, hsq, hcast], hprim⟩)
    (by intro a ha b hb _
        simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb])
    (by intro z hz hpz
        refine ⟨0, mem_singleton_self 0, ?_⟩
        rw [hcast] at hz
        obtain ⟨δ, rfl, hδ⟩ := inert_norm hprime e z hz
        have hu : (-1 : ℤ[i]) ^ e * δ * star ((-1 : ℤ[i]) ^ e * δ) = 1 := by
          rw [star_mul', star_pow, star_neg, star_one]
          linear_combination ((-1 : ℤ[i]) ^ e) ^ 2 * hδ + h1
        have hz2 : (p : ℤ[i]) ^ e * δ = (-(p : ℤ[i])) ^ e * ((-1 : ℤ[i]) ^ e * δ) := by
          rw [neg_pow]
          linear_combination (-((p : ℤ[i]) ^ e * δ)) * h1
        rw [hz2] at hpz
        have hu1 := primary_unit hu (Primary.of_mul hpz hprim)
        show (-(p : ℤ[i])) ^ e = (p : ℤ[i]) ^ e * δ
        rw [hz2, hu1, mul_one]) j
  rw [h, sum_singleton]

/-! ### The split primes -/

section Split

variable {p : ℕ} {m k : ℤ}

/-- The primary point above a split prime: its norm, that it is primary and prime, and that it
does not divide its conjugate. -/
theorem split_setup (hp : p.Prime) (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) :
    toG (m, k) * star (toG (m, k)) = (p : ℤ[i]) ∧ Primary (toG (m, k)) ∧
      Prime (toG (m, k)) ∧ ¬ toG (m, k) ∣ star (toG (m, k)) := by
  have hmem := (mem_gaussFibre_iff (p : ℤ) (m, k)).mp ⟨h.symm, by omega⟩
  obtain ⟨hπ, hprim⟩ := hmem
  rw [Int.cast_natCast] at hπ
  have hp0 : (p : ℤ[i]) ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.re h0
    rw [Zsqrtd.re_natCast, Zsqrtd.re_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have hnorm : (toG (m, k)).norm = p := by
    rw [h]
    show -m * -m - -1 * (2 * k) * (2 * k) = _
    ring
  have hirr : Irreducible (toG (m, k)) := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr hu
      rw [hnorm] at this
      exact hp.one_lt.ne' (by exact_mod_cast this)
    · have hn : a.norm.natAbs * b.norm.natAbs = p := by
        rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hnorm, Int.natAbs_natCast]
      rcases hp.eq_one_or_self_of_dvd _ ⟨_, hn.symm⟩ with h1 | h1
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
      · right
        rw [h1] at hn
        exact Zsqrtd.norm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn, mul_one]))
  have hprime : Prime (toG (m, k)) := irreducible_iff_prime.mp hirr
  refine ⟨hπ, hprim, hprime, ?_⟩
  rintro ⟨c, hc⟩
  have hk0 := (gaussFibre_prime hp h hm).2
  have hc1 : c * star c = 1 := by
    apply mul_left_cancel₀ hp0
    have h2 : star (toG (m, k)) * star (star (toG (m, k))) = (p : ℤ[i]) := by
      rw [star_star, mul_comm]
      exact hπ
    rw [hc, star_mul'] at h2
    linear_combination h2 - (c * star c) * hπ
  have hcp : Primary c := Primary.of_mul (hc ▸ hprim.star) hprim
  have hc' := primary_unit hc1 hcp
  rw [hc', mul_one] at hc
  have := congrArg Zsqrtd.im hc
  rw [Zsqrtd.im_star] at this
  change -(2 * k) = 2 * k at this
  exact hk0 (by omega)

/-- A Gaussian integer of norm `pᵉ` is `πᵃ·π̄^{e−a}` times an element of norm 1. -/
theorem split_norm {π : ℤ[i]} (hπ : π * star π = (p : ℤ[i])) (hprime : Prime π)
    (hp0 : (p : ℤ[i]) ≠ 0) :
    ∀ (e : ℕ) (γ : ℤ[i]), γ * star γ = (p : ℤ[i]) ^ e →
      ∃ a ≤ e, ∃ u : ℤ[i], u * star u = 1 ∧ γ = u * π ^ a * star π ^ (e - a) := by
  intro e
  induction e with
  | zero =>
    intro γ h
    exact ⟨0, le_rfl, γ, by simpa using h, by simp⟩
  | succ e ih =>
    intro γ h
    have hdvd : π ∣ γ * star γ := by
      rw [h, pow_succ, ← hπ]
      exact ⟨(π * star π) ^ e * star π, by ring⟩
    rcases hprime.dvd_or_dvd hdvd with ⟨γ', rfl⟩ | ⟨c, hc⟩
    · have h' : γ' * star γ' = (p : ℤ[i]) ^ e := by
        apply mul_left_cancel₀ hp0
        rw [star_mul', pow_succ] at h
        linear_combination h - (γ' * star γ') * hπ
      obtain ⟨a, ha, u, hu, rfl⟩ := ih γ' h'
      refine ⟨a + 1, by omega, u, hu, ?_⟩
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    · have hγ : γ = star π * star c := by
        have := congrArg star hc
        rwa [star_star, star_mul'] at this
      have h' : star c * star (star c) = (p : ℤ[i]) ^ e := by
        apply mul_left_cancel₀ hp0
        rw [hγ, star_mul', star_star, star_star, pow_succ] at h
        rw [star_star]
        linear_combination h - (star c * c) * hπ
      obtain ⟨a, ha, u, hu, hc'⟩ := ih (star c) h'
      refine ⟨a, by omega, u, hu, ?_⟩
      rw [hγ, hc', Nat.sub_add_comm ha, pow_succ]
      ring

end Split

/-- The complete homogeneous sum `Σ_{a=0}^{e} xᵃ·y^{e−a}`. -/
def hsum {R : Type*} [CommRing R] (x y : R) (e : ℕ) : R := ∑ a ∈ range (e + 1), x ^ a * y ^ (e - a)

theorem hsum_succ {R : Type*} [CommRing R] (x y : R) (e : ℕ) :
    hsum x y (e + 1) = x * hsum x y e + y ^ (e + 1) := by
  unfold hsum
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  · simp

theorem hsum_one {R : Type*} [CommRing R] (x y : R) : hsum x y 1 = x + y := by
  simp [hsum, sum_range_succ, add_comm]

theorem hsum_rec {R : Type*} [CommRing R] (x y : R) (e : ℕ) :
    hsum x y (e + 2) = (x + y) * hsum x y (e + 1) - x * y * hsum x y e := by
  have h1 : hsum x y (e + 2) = x * hsum x y (e + 1) + y ^ (e + 2) := hsum_succ x y (e + 1)
  have h2 := hsum_succ x y e
  linear_combination h1 - y * h2

/-- **Split prime**: the fibre of `pᵉ` is `{πᵃ·π̄^{e−a} : 0 ≤ a ≤ e}`, so
`c_j(pᵉ) = Σ_a (πʲ)ᵃ·(π̄ʲ)^{e−a}`. -/
theorem cG_split {p : ℕ} {m k : ℤ} (hp : p.Prime) (h : (p : ℤ) = m ^ 2 + 4 * k ^ 2)
    (hm : (4 : ℤ) ∣ m + 1 - 2 * k) (j e : ℕ) :
    cG j ((p : ℤ) ^ e) = hsum (toG (m, k) ^ j) (star (toG (m, k)) ^ j) e := by
  obtain ⟨hπ, hprim, hprime, hnd⟩ := split_setup hp h hm
  generalize toG (m, k) = π at *
  have hπ0 : π ≠ 0 := hprime.ne_zero
  have hs0 : star π ≠ 0 := by
    intro h0
    apply hπ0
    simpa using congrArg star h0
  have hp0 : (p : ℤ[i]) ≠ 0 := by
    rw [← hπ]
    exact mul_ne_zero hπ0 hs0
  have hcast : (((p : ℤ) ^ e : ℤ) : ℤ[i]) = (p : ℤ[i]) ^ e := by norm_cast
  have key : ∀ a b, a < b → b ≤ e → π ^ a * star π ^ (e - a) ≠ π ^ b * star π ^ (e - b) := by
    intro a b hab hbe heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have e1 : e - a = (e - (a + d + 1)) + (d + 1) := by omega
    have e3 : π ^ (a + d + 1) = π ^ a * π ^ (d + 1) := by rw [← pow_add, add_assoc]
    rw [e1, pow_add, e3] at heq
    have h3 : star π ^ (d + 1) = π ^ (d + 1) := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hπ0)
        (pow_ne_zero (e - (a + d + 1)) hs0))
      linear_combination heq
    have hd : π ∣ star π ^ (d + 1) := by
      rw [h3]
      exact dvd_pow_self π (by omega)
    exact hnd (hprime.dvd_of_dvd_pow hd)
  rw [cG_eq_sum (N := (p : ℤ) ^ e) (range (e + 1)) (fun a ↦ π ^ a * star π ^ (e - a)) ?_ ?_ ?_ j]
  · unfold hsum
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, pow_right_comm π, pow_right_comm (star π)]
  · intro a ha
    have hae : a ≤ e := by
      have := mem_range.mp ha
      omega
    refine ⟨?_, (hprim.pow a).mul (hprim.star.pow _)⟩
    rw [star_mul', star_pow, star_pow, star_star]
    have e0 : π ^ a * star π ^ (e - a) * (star π ^ a * π ^ (e - a)) =
        (π * star π) ^ a * (π * star π) ^ (e - a) := by
      rw [mul_pow, mul_pow]
      ring
    rw [e0, hπ, ← pow_add, Nat.add_sub_cancel' hae, hcast]
  · intro a ha b hb hab
    have ha' := mem_range.mp (mem_coe.mp ha)
    have hb' := mem_range.mp (mem_coe.mp hb)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b hlt (by omega) hab
    · exact key b a hlt (by omega) hab.symm
  · intro z hz hpz
    rw [hcast] at hz
    obtain ⟨a, ha, u, hu, rfl⟩ := split_norm hπ hprime hp0 e z hz
    have hup : Primary u :=
      Primary.of_mul (a := π ^ a * star π ^ (e - a)) (by convert hpz using 1; ring)
        ((hprim.pow a).mul (hprim.star.pow _))
    have hu1 := primary_unit hu hup
    exact ⟨a, mem_range.mpr (by omega), by rw [hu1]; ring⟩

/-- **The local recurrence at a split prime**:
`c_j(p^{e+2}) = c_j(p)·c_j(p^{e+1}) − pʲ·c_j(pᵉ)`. -/
theorem cG_split_pow (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) (j e : ℕ) :
    cG j ((p : ℤ) ^ (e + 2)) =
      cG j (p : ℤ) * cG j ((p : ℤ) ^ (e + 1)) - (p : ℤ[i]) ^ j * cG j ((p : ℤ) ^ e) := by
  obtain ⟨m, k, -, h, hm⟩ := gauss32 (F := ZMod p) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at h
  have H := fun e ↦ cG_split hp.out h hm j e
  have hxy : toG (m, k) ^ j * star (toG (m, k)) ^ j = (p : ℤ[i]) ^ j := by
    rw [← mul_pow, (split_setup hp.out h hm).1]
  have h1 : cG j (p : ℤ) = toG (m, k) ^ j + star (toG (m, k)) ^ j := by
    have := H 1
    rwa [pow_one, hsum_one] at this
  rw [H (e + 2), H (e + 1), H e, h1, hsum_rec, hxy]

/-! ### The same for `rungI` -/

theorem rungI_at_one (j : ℕ) : rungI j 1 = 2 := by
  apply intCast_inj'
  rw [rungI_cast, Nat.cast_one, cG_one]
  norm_num

theorem rungI_two_pow (j e : ℕ) : rungI j (2 ^ (e + 1)) = 0 := by
  refine rungI_of_mod_four j ?_
  have : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
  omega

theorem rungI_inert_odd {p : ℕ} (h4 : p % 4 = 3) (j e : ℕ) : rungI j (p ^ (2 * e + 1)) = 0 :=
  rungI_of_mod_four j (by rw [pow_odd_mod_four h4]; norm_num)

/-- **Inert prime**: `rungI j (p^{2e}) = 2·(−p)^{ej}`. -/
theorem rungI_inert_even (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (j e : ℕ) :
    rungI j (p ^ (2 * e)) = 2 * (-(p : ℤ)) ^ (e * j) := by
  apply intCast_inj'
  have c := rungI_cast j (p ^ (2 * e))
  rw [Nat.cast_pow] at c
  rw [c, cG_inert_even p h4]
  push_cast
  ring

/-- **Split prime**: `2·rungI j (p^{e+2}) = rungI j p · rungI j (p^{e+1}) − 2pʲ·rungI j (pᵉ)`. -/
theorem rungI_split_pow (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (j e : ℕ) :
    2 * rungI j (p ^ (e + 2)) =
      rungI j p * rungI j (p ^ (e + 1)) - 2 * (p : ℤ) ^ j * rungI j (p ^ e) := by
  have c2 := rungI_cast j (p ^ (e + 2))
  have c1 := rungI_cast j (p ^ (e + 1))
  have c0 := rungI_cast j (p ^ e)
  have cp := rungI_cast j p
  rw [Nat.cast_pow] at c2 c1 c0
  have r := cG_split_pow p h4 j e
  apply intCast_inj'
  push_cast
  rw [c2, c1, c0, cp, r]
  ring

/-! ### The arithmetic function `N ↦ c_j(N)` -/

theorem cG_im (j N : ℕ) : (cG j (N : ℤ)).im = 0 := by
  have h := congrArg Zsqrtd.im (rungI_cast j N)
  rw [two_mul, Zsqrtd.im_intCast, Zsqrtd.im_add] at h
  omega

theorem cG_eq_cast (j N : ℕ) : cG j (N : ℤ) = (((cG j (N : ℤ)).re : ℤ) : ℤ[i]) :=
  Zsqrtd.ext (by rw [Zsqrtd.re_intCast]) (by rw [Zsqrtd.im_intCast, cG_im])

theorem rungI_eq_two_mul (j N : ℕ) : rungI j N = 2 * (cG j (N : ℤ)).re := by
  have h := congrArg Zsqrtd.re (rungI_cast j N)
  rw [two_mul, Zsqrtd.re_intCast, Zsqrtd.re_add] at h
  omega

/-- `N ↦ c_j(N) = Σ αʲ` over the lattice points of norm `N`, an integer; `rungI j N / 2`. -/
noncomputable def rungIFun (j : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ (cG j (n : ℤ)).re, by
    show (cG j ((0 : ℕ) : ℤ)).re = 0
    rw [cG_of_mod_four j (N := 0) (by norm_num)]
    rfl⟩

theorem rungFun_apply (j n : ℕ) : rungIFun j n = (cG j (n : ℤ)).re := rfl

theorem two_mul_rungFun (j n : ℕ) : 2 * rungIFun j n = rungI j n := (rungI_eq_two_mul j n).symm

/-- **`N ↦ rungI j N / 2` is a multiplicative arithmetic function**, for every `j`. -/
theorem rungFun_isMultiplicative (j : ℕ) : (rungIFun j).IsMultiplicative := by
  refine ⟨?_, fun {m n} h ↦ ?_⟩
  · show (cG j ((1 : ℕ) : ℤ)).re = 1
    rw [Nat.cast_one, cG_one]
    rfl
  · show (cG j ((m * n : ℕ) : ℤ)).re = (cG j (m : ℤ)).re * (cG j (n : ℤ)).re
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_mul, cG_of_mod_four j (N := 0) (by norm_num), Zsqrtd.re_zero, zero_mul]
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, cG j (m : ℤ) = (a : ℤ[i]) := ⟨_, cG_eq_cast j m⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, cG j (n : ℤ) = (b : ℤ[i]) := ⟨_, cG_eq_cast j n⟩
      rw [Nat.cast_mul, cG_mul (by exact_mod_cast hm) (Nat.isCoprime_iff_coprime.mpr h), ha, hb,
        ← Int.cast_mul, Zsqrtd.re_intCast, Zsqrtd.re_intCast, Zsqrtd.re_intCast]

theorem rungFun_two_pow (j e : ℕ) : rungIFun j (2 ^ (e + 1)) = 0 := by
  have := two_mul_rungFun j (2 ^ (e + 1))
  rw [rungI_two_pow] at this
  omega

theorem rungFun_inert_odd {p : ℕ} (h4 : p % 4 = 3) (j e : ℕ) :
    rungIFun j (p ^ (2 * e + 1)) = 0 := by
  have := two_mul_rungFun j (p ^ (2 * e + 1))
  rw [rungI_inert_odd h4] at this
  omega

theorem rungFun_inert_even (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (j e : ℕ) :
    rungIFun j (p ^ (2 * e)) = (-(p : ℤ)) ^ (e * j) := by
  have := two_mul_rungFun j (p ^ (2 * e))
  rw [rungI_inert_even p h4] at this
  omega

theorem rungFun_split_pow (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (j e : ℕ) :
    rungIFun j (p ^ (e + 2)) =
      rungIFun j p * rungIFun j (p ^ (e + 1)) - (p : ℤ) ^ j * rungIFun j (p ^ e) := by
  have h := rungI_split_pow p h4 j e
  simp only [← two_mul_rungFun] at h
  linarith

end TauTrack.LatticeLadder
