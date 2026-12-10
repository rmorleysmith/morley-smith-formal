module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic

/-!
# The ladder is multiplicative: one theorem for every rung and both tori

The argument of `LatticeLadder/AtIMultiplicative.lean` and `LatticeLadder/AtIEulerFactors.lean` (the rungs at `i`) with everything
that is special to `ℤ[i]` removed. A `LadderRing R` is a commutative domain of characteristic zero
with a conjugation `star`, together with

* an integer norm, `a * star a = (nrm a : R)`, `0 ≤ nrm a`;
* Bézout's identity (`bez`: any two elements have a common divisor that is a combination of them);
* a conductor `c ∣ star c`, with *primary* meaning `c ∣ a − 1`;
* the only primary element of norm 1 is 1 (`primary_unit`);
* a rational conductor `f`: primary elements have norm prime to `f`, and an element of norm prime to
  `f` has a primary associate (`exists_primary`);
* finitely many primary elements of each norm (`fin`).

The instances are `ℤ[i]` with `c = 2 + 2i`, `f = 2` (the torus `i`, `y² = x³ − x`) and `ℤ[ω]` with
`c = 3`, `f = 3` (the torus `ρ`, `y² + y = x³`, `LatticeLadder/AtRhoMultiplicative.lean`).

For `c_j(N) = Σ αʲ` over the primary `α` of norm `N` (`cS`), for every `j`:

* `cS_mul`: **`c_j(MN) = c_j(M)·c_j(N)` for coprime `M > 0`, `N`**: multiplication is a bijection
  `fibre(M) × fibre(N) → fibre(MN)` (`eq_of_mul_eq`, `exists_split`, both by Bézout);
* `cS_one`: `c_j(1) = 1`;
* `cS_of_not_coprime`: `c_j(N) = 0` when `N` is not prime to `f`;
* `cS_split`, `cS_split_rec`: at `p = π·π̄` with `π` primary and prime, `π ∤ π̄`, the fibre of `pᵉ`
  is `{πᵃπ̄^{e−a}}`, so **`c_j(p^{e+2}) = c_j(p)·c_j(p^{e+1}) − pʲ·c_j(pᵉ)`**;
* `cS_inert_even`, `cS_inert_odd`: at a rational prime `p` that stays prime, with primary associate
  `q = ε·p`: **`c_j(p^{2e}) = (qᵉ)ʲ`, `c_j(p^{2e+1}) = 0`**.

These are the Euler factors of the Dirichlet series of every rung. Also `prime_of_irreducible`,
`irreducible_of_nrm_prime` (a Bézout domain; an element of prime norm) and `not_dvd_star`, used by
the instances.

The multiplicativity of the coefficients of a Hecke character is classical (Hecke); the statement
here is for the lattice sums of this library, in one form for both tori.
-/

@[expose] public section

open Finset

namespace TauTrack.LatticeLadder

/-- The data on a ring of lattice points that make the rungs multiplicative. -/
structure LadderRing (R : Type*) [CommRing R] [IsDomain R] [CharZero R] [StarRing R] where
  /-- The norm. -/
  nrm : R → ℤ
  mul_star : ∀ a : R, a * star a = (nrm a : R)
  nrm_nonneg : ∀ a : R, 0 ≤ nrm a
  bez : ∀ x y : R, ∃ g a b : R, g ∣ x ∧ g ∣ y ∧ a * x + b * y = g
  /-- The conductor: `α` is primary when `c ∣ α − 1`. -/
  c : R
  c_dvd_star : c ∣ star c
  /-- The rational conductor. -/
  f : ℤ
  primary_unit : ∀ u : R, u * star u = 1 → c ∣ u - 1 → u = 1
  coprime_of_primary : ∀ a : R, c ∣ a - 1 → IsCoprime (nrm a) f
  exists_primary : ∀ g : R, IsCoprime (nrm g) f →
    ∃ u u' : R, u * u' = 1 ∧ u * star u = 1 ∧ c ∣ u * g - 1
  fin : ∀ N : ℤ, {a : R | a * star a = (N : R) ∧ c ∣ a - 1}.Finite

namespace LadderRing

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [StarRing R] (L : LadderRing R)

/-! ### The norm -/

theorem nrm_eq {a : R} {N : ℤ} (h : a * star a = (N : R)) : L.nrm a = N :=
  Int.cast_injective (by rw [← L.mul_star, h])

theorem nrm_mul (a b : R) : L.nrm (a * b) = L.nrm a * L.nrm b := by
  apply L.nrm_eq
  rw [star_mul', Int.cast_mul, ← L.mul_star, ← L.mul_star]
  ring

theorem nrm_one : L.nrm 1 = 1 := L.nrm_eq (by simp)

theorem nrm_intCast (n : ℤ) : L.nrm (n : R) = n ^ 2 := by
  apply L.nrm_eq
  rw [star_intCast]
  push_cast
  ring

theorem nrm_of_mul_eq_one {a b : R} (h : a * b = 1) : L.nrm a = 1 := by
  have h1 : L.nrm a * L.nrm b = 1 := by rw [← L.nrm_mul, h, L.nrm_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h2 | h2
  · exact h2
  · have := L.nrm_nonneg a
    omega

theorem isUnit_of_nrm_eq_one {a : R} (h : L.nrm a = 1) : IsUnit a :=
  ⟨⟨a, star a, by rw [L.mul_star, h, Int.cast_one], by rw [mul_comm, L.mul_star, h, Int.cast_one]⟩,
    rfl⟩

/-! ### Primary elements -/

/-- `α ≡ 1` modulo the conductor. -/
def Primary (a : R) : Prop := L.c ∣ a - 1

theorem primary_one : L.Primary 1 := by
  unfold Primary
  rw [sub_self]
  exact dvd_zero _

theorem primary_mul {a b : R} (ha : L.Primary a) (hb : L.Primary b) : L.Primary (a * b) := by
  unfold Primary at *
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hb a) ha

theorem primary_of_mul {a b : R} (hab : L.Primary (a * b)) (ha : L.Primary a) : L.Primary b := by
  unfold Primary at *
  have e : b - 1 = (a * b - 1) - (a - 1) * b := by ring
  rw [e]
  exact dvd_sub hab (Dvd.dvd.mul_right ha b)

theorem primary_star {a : R} (ha : L.Primary a) : L.Primary (star a) := by
  unfold Primary at *
  obtain ⟨d, hd⟩ := ha
  refine L.c_dvd_star.trans ⟨star d, ?_⟩
  rw [← star_mul', ← hd, star_sub, star_one]

theorem primary_pow {a : R} (ha : L.Primary a) (n : ℕ) : L.Primary (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact L.primary_one
  | succ n ih => rw [pow_succ]; exact L.primary_mul ih ha

/-! ### Primes -/

include L in
/-- In a Bézout domain an irreducible element is prime. -/
theorem prime_of_irreducible {q : R} (h : Irreducible q) : Prime q := by
  refine ⟨h.ne_zero, h.not_isUnit, fun x y hxy ↦ ?_⟩
  obtain ⟨g, a, b, ⟨k, hk⟩, hgx, hab⟩ := L.bez q x
  rcases h.isUnit_or_isUnit hk with hu | hu
  · right
    obtain ⟨g', hg'⟩ := hu.exists_right_inv
    obtain ⟨t, ht⟩ := hxy
    refine ⟨g' * (a * y + b * t), ?_⟩
    have e : y = g' * (g * y) := by linear_combination (-y) * hg'
    rw [← hab] at e
    linear_combination e + (g' * b) * ht
  · left
    obtain ⟨k', hk'⟩ := hu.exists_right_inv
    obtain ⟨t, ht⟩ := hgx
    exact ⟨k' * t, by linear_combination ht - (g * t) * hk' - (k' * t) * hk⟩

/-- An element whose norm is a rational prime is irreducible. -/
theorem irreducible_of_nrm_prime {π : R} {p : ℕ} (hp : p.Prime) (h : L.nrm π = p) :
    Irreducible π := by
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hu.exists_right_inv
    have := L.nrm_of_mul_eq_one hv
    rw [h] at this
    exact hp.one_lt.ne' (by exact_mod_cast this)
  · have hn : (L.nrm a).natAbs * (L.nrm b).natAbs = p := by
      rw [← Int.natAbs_mul, ← L.nrm_mul, ← hab, h, Int.natAbs_natCast]
    have ha := L.nrm_nonneg a
    have hb := L.nrm_nonneg b
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, hn.symm⟩ with h1 | h1
    · exact Or.inl (L.isUnit_of_nrm_eq_one (by omega))
    · right
      rw [h1] at hn
      have : (L.nrm b).natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn, mul_one])
      exact L.isUnit_of_nrm_eq_one (by omega)

/-- A primary element of non-zero rational norm that is not real does not divide its conjugate. -/
theorem not_dvd_star {π : R} {p : ℤ} (hp : p ≠ 0) (hπ : π * star π = (p : R))
    (hprim : L.Primary π) (hne : star π ≠ π) : ¬ π ∣ star π := by
  rintro ⟨d, hd⟩
  have hp0 : (p : R) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hd1 : d * star d = 1 := by
    apply mul_left_cancel₀ hp0
    have h2 : star π * star (star π) = (p : R) := by rw [star_star, mul_comm]; exact hπ
    rw [hd, star_mul'] at h2
    linear_combination h2 - (d * star d) * hπ
  have hdp : L.Primary d := L.primary_of_mul (hd ▸ L.primary_star hprim) hprim
  rw [L.primary_unit d hd1 hdp, mul_one] at hd
  exact hne hd

/-! ### The fibres and their sums -/

/-- The primary elements of norm `N`. -/
noncomputable def fib (N : ℤ) : Finset R := (L.fin N).toFinset

theorem mem_fib {N : ℤ} {a : R} : a ∈ L.fib N ↔ a * star a = (N : R) ∧ L.Primary a := by
  rw [fib, Set.Finite.mem_toFinset]
  rfl

/-- `c_j(N) = Σ αʲ` over the primary `α` of norm `N`. -/
noncomputable def cS (j : ℕ) (N : ℤ) : R := ∑ a ∈ L.fib N, a ^ j

/-- The sum over a fibre given as a list. -/
theorem cS_eq_sum {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ a ∈ s, f a * star (f a) = (N : R) ∧ L.Primary (f a)) (hinj : Set.InjOn f s)
    (hsurj : ∀ z : R, z * star z = (N : R) → L.Primary z → ∃ a ∈ s, f a = z) (j : ℕ) :
    L.cS j N = ∑ a ∈ s, f a ^ j := by
  unfold cS
  symm
  refine sum_nbij f ?_ hinj ?_ ?_
  · intro a ha
    exact L.mem_fib.mpr (hf a ha)
  · intro z hz
    obtain ⟨h1, h2⟩ := L.mem_fib.mp (mem_coe.mp hz)
    obtain ⟨a, ha, hfa⟩ := hsurj z h1 h2
    exact ⟨a, mem_coe.mpr ha, hfa⟩
  · intro a _
    rfl

/-- `c_j(1) = 1`. -/
theorem cS_one (j : ℕ) : L.cS j 1 = 1 := by
  have h := L.cS_eq_sum (N := 1) ({0} : Finset ℕ) (fun _ ↦ (1 : R))
    (fun _ _ ↦ ⟨by simp, L.primary_one⟩)
    (by intro a ha b hb _
        simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb])
    (by intro z hz hp
        exact ⟨0, mem_singleton_self 0, (L.primary_unit z (by simpa using hz) hp).symm⟩) j
  rw [h]
  simp

/-- `c_j(N) = 0` when `N` is not prime to the conductor. -/
theorem cS_of_not_coprime {N : ℤ} (h : ¬ IsCoprime N L.f) (j : ℕ) : L.cS j N = 0 := by
  unfold cS
  refine sum_eq_zero fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := L.mem_fib.mp ha
  exact absurd (L.nrm_eq h1 ▸ L.coprime_of_primary a h2) h

/-! ### Multiplication of fibres -/

/-- **Injectivity**: a primary divisor of given norm is determined by the product, for coprime
norms. -/
theorem eq_of_mul_eq {α α' β β' : R} {M N : ℤ} (hM : M ≠ 0)
    (hcop : IsCoprime (M : R) (N : R)) (hα : α * star α = M) (hα' : α' * star α' = M)
    (hβ' : β' * star β' = N) (pα : L.Primary α) (pα' : L.Primary α') (h : α * β = α' * β') :
    α = α' := by
  have hc : IsCoprime α β' :=
    (hcop.of_isCoprime_of_dvd_left ⟨star α, hα.symm⟩).of_isCoprime_of_dvd_right
      ⟨star β', hβ'.symm⟩
  have hd : α ∣ α' := hc.dvd_of_dvd_mul_right ⟨β, h.symm⟩
  obtain ⟨δ, rfl⟩ := hd
  have hδ : δ * star δ = 1 := by
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hM : (M : R) ≠ 0)
    rw [star_mul'] at hα'
    linear_combination hα' - (δ * star δ) * hα
  rw [L.primary_unit δ hδ (L.primary_of_mul pα' pα), mul_one]

include L in
/-- **Surjectivity**: an element of norm `M·N`, `M` and `N` coprime, has a divisor of norm `M`. -/
theorem exists_split {γ : R} {M N : ℤ} (hM : 0 < M) (hcop : IsCoprime M N)
    (h : γ * star γ = (M : R) * (N : R)) :
    ∃ g γ' : R, γ = g * γ' ∧ g * star g = (M : R) := by
  have hM0 : (M : R) ≠ 0 := Int.cast_ne_zero.mpr hM.ne'
  have hcopR : IsCoprime (M : R) (N : R) := by
    simpa using hcop.map (Int.castRingHom R)
  obtain ⟨g, A, B, ⟨γ', hγ'⟩, ⟨μ, hμ⟩, hb⟩ := L.bez γ (M : R)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hμ
    exact hM0 hμ
  have hsg0 : star g ≠ 0 := by
    intro h0
    exact hg0 (by simpa using congrArg star h0)
  have hco : IsCoprime γ' μ := by
    refine ⟨A, B, mul_left_cancel₀ hg0 ?_⟩
    linear_combination (-A) * hγ' + (-B) * hμ + hb
  have e1 : γ' * star g * star γ' = μ * (N : R) := by
    apply mul_left_cancel₀ hg0
    have h' := h
    rw [hγ', star_mul', hμ] at h'
    linear_combination h'
  have hsg : star g ∣ (M : R) := ⟨star μ, by rw [← star_mul', ← hμ, star_intCast]⟩
  have hd1 : star g ∣ μ :=
    (hcopR.of_isCoprime_of_dvd_left hsg).dvd_of_dvd_mul_right ⟨γ' * star γ', by rw [← e1]; ring⟩
  obtain ⟨ν, hν⟩ := hd1
  have e2 : γ' * star γ' = ν * (N : R) := by
    apply mul_left_cancel₀ hsg0
    rw [hν] at e1
    linear_combination e1
  have hco2 : IsCoprime γ' ν := hco.of_isCoprime_of_dvd_right ⟨star g, by rw [hν]; ring⟩
  have hd2 : ν ∣ star γ' := hco2.symm.dvd_of_dvd_mul_left ⟨(N : R), e2⟩
  have hMn : (M : R) = g * star g * ν := by rw [hμ, hν]; ring
  have hgg0 : g * star g ≠ 0 := mul_ne_zero hg0 hsg0
  have hνs : star ν = ν := by
    apply mul_left_cancel₀ hgg0
    have h1 := congrArg star hMn
    rw [star_intCast, star_mul', star_mul', star_star] at h1
    linear_combination hMn - h1
  have hd3 : ν ∣ γ' := by
    obtain ⟨c, hc⟩ := hd2
    refine ⟨star c, ?_⟩
    have := congrArg star hc
    rw [star_star, star_mul', hνs] at this
    exact this
  have hνu : IsUnit ν := isCoprime_self.mp (hco2.of_isCoprime_of_dvd_left hd3)
  obtain ⟨ν', hν'⟩ := hνu.exists_right_inv
  have hν1 : L.nrm ν = 1 := L.nrm_of_mul_eq_one hν'
  have hsq : M ^ 2 = L.nrm g ^ 2 := by
    have h1 : L.nrm (M : R) = L.nrm (g * star g * ν) := by rw [← hMn]
    rw [L.nrm_intCast, L.nrm_mul, hν1, mul_one, L.mul_star, L.nrm_intCast] at h1
    exact h1
  have hgn := L.nrm_nonneg g
  have hMg : L.nrm g = M := by nlinarith
  exact ⟨g, γ', hγ', by rw [L.mul_star, hMg]⟩

/-- **The sums of every rung are multiplicative**: `c_j(MN) = c_j(M)·c_j(N)` for coprime
`M > 0`, `N`. -/
theorem cS_mul {M N : ℤ} (hM : 0 < M) (hcop : IsCoprime M N) (j : ℕ) :
    L.cS j (M * N) = L.cS j M * L.cS j N := by
  have hcopR : IsCoprime (M : R) (N : R) := by
    simpa using hcop.map (Int.castRingHom R)
  have hM0 : (M : R) ≠ 0 := Int.cast_ne_zero.mpr hM.ne'
  unfold cS
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij (fun p ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha1, ha2⟩ := L.mem_fib.mp ha
    obtain ⟨hb1, hb2⟩ := L.mem_fib.mp hb
    rw [L.mem_fib, star_mul', Int.cast_mul]
    exact ⟨by linear_combination (b * star b) * ha1 + (M : R) * hb1, L.primary_mul ha2 hb2⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq hpq
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨ha', hb'⟩ := mem_product.mp (mem_coe.mp hq)
    obtain ⟨ha1, ha2⟩ := L.mem_fib.mp ha
    obtain ⟨ha1', ha2'⟩ := L.mem_fib.mp ha'
    obtain ⟨hb1', -⟩ := L.mem_fib.mp hb'
    have hprod : a * b = a' * b' := hpq
    have hA : a = a' := L.eq_of_mul_eq hM.ne' hcopR ha1 ha1' hb1' ha2 ha2' hprod
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at ha1
      exact hM0 ha1.symm
    have hB : b = b' := by
      rw [← hA] at hprod
      exact mul_left_cancel₀ ha0 hprod
    rw [Prod.mk.injEq]
    exact ⟨hA, hB⟩
  · intro c hc
    obtain ⟨hc1, hc2⟩ := L.mem_fib.mp (mem_coe.mp hc)
    have hc1' := hc1
    rw [Int.cast_mul] at hc1
    obtain ⟨g, γ', hγ, hg⟩ := L.exists_split hM hcop hc1
    have hcf : IsCoprime (L.nrm g) L.f := by
      have h1 := L.coprime_of_primary c hc2
      rw [L.nrm_eq hc1'] at h1
      rw [L.nrm_eq hg]
      exact h1.of_mul_left_left
    obtain ⟨u, u', huu, hus, hprim⟩ := L.exists_primary g hcf
    have hprim' : L.Primary (u * g) := hprim
    have hαβ : u * g * (u' * γ') = c := by
      rw [hγ]
      linear_combination (g * γ') * huu
    have hαn : u * g * star (u * g) = (M : R) := by
      rw [star_mul']
      linear_combination (g * star g) * hus + hg
    have hβprim : L.Primary (u' * γ') := L.primary_of_mul (by rw [hαβ]; exact hc2) hprim'
    have hβn : u' * γ' * star (u' * γ') = (N : R) := by
      apply mul_left_cancel₀ hM0
      have h3 : u * g * (u' * γ') * star (u * g * (u' * γ')) = (M : R) * (N : R) := by
        rw [hαβ]
        exact hc1
      rw [star_mul'] at h3
      linear_combination h3 - (u' * γ' * star (u' * γ')) * hαn
    refine ⟨(u * g, u' * γ'), ?_, hαβ⟩
    rw [mem_coe, mem_product, L.mem_fib, L.mem_fib]
    exact ⟨⟨hαn, hprim'⟩, ⟨hβn, hβprim⟩⟩
  · rintro ⟨a, b⟩ _
    exact (mul_pow a b j).symm

/-! ### The primes that stay prime -/

omit [CharZero R] in
/-- An element of norm `p^{2e}`, `p` prime in `R`, is `pᵉ` times an element of norm 1. -/
theorem inert_norm {p : ℕ} (hp : Prime (p : R)) :
    ∀ (e : ℕ) (γ : R), γ * star γ = (p : R) ^ (2 * e) →
      ∃ δ : R, γ = (p : R) ^ e * δ ∧ δ * star δ = 1 := by
  intro e
  induction e with
  | zero =>
    intro γ h
    exact ⟨γ, by simp, by simpa using h⟩
  | succ e ih =>
    intro γ h
    have hp0 : (p : R) ≠ 0 := hp.ne_zero
    have hdvd : (p : R) ∣ γ * star γ := by
      rw [h]
      exact dvd_pow_self _ (by omega)
    have hγ : (p : R) ∣ γ := by
      rcases hp.dvd_or_dvd hdvd with h1 | h1
      · exact h1
      · obtain ⟨c, hc⟩ := h1
        refine ⟨star c, ?_⟩
        have := congrArg star hc
        rw [star_star, star_mul', star_natCast] at this
        exact this
    obtain ⟨γ', rfl⟩ := hγ
    have h' : γ' * star γ' = (p : R) ^ (2 * e) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      rw [star_mul', star_natCast] at h
      rw [show 2 * (e + 1) = 2 * e + 2 by ring, pow_add] at h
      linear_combination h
    obtain ⟨δ, rfl, hδ⟩ := ih γ' h'
    exact ⟨δ, by rw [pow_succ]; ring, hδ⟩

omit [CharZero R] in
/-- No element has norm an odd power of a rational prime that stays prime. -/
theorem inert_odd_ne {p : ℕ} (hp : Prime (p : R)) :
    ∀ (e : ℕ) (γ : R), γ * star γ ≠ (p : R) ^ (2 * e + 1) := by
  intro e
  have hp0 : (p : R) ≠ 0 := hp.ne_zero
  have key : ∀ (n : ℕ) (γ : R), γ * star γ = (p : R) ^ (n + 1) →
      ∃ γ' : R, γ = (p : R) * γ' ∧ (p : R) * (γ' * star γ') = (p : R) ^ n := by
    intro n γ h
    have hdvd : (p : R) ∣ γ * star γ := by
      rw [h]
      exact dvd_pow_self _ (by omega)
    have hγ : (p : R) ∣ γ := by
      rcases hp.dvd_or_dvd hdvd with h1 | h1
      · exact h1
      · obtain ⟨c, hc⟩ := h1
        refine ⟨star c, ?_⟩
        have := congrArg star hc
        rw [star_star, star_mul', star_natCast] at this
        exact this
    obtain ⟨γ', rfl⟩ := hγ
    refine ⟨γ', rfl, mul_left_cancel₀ hp0 ?_⟩
    rw [star_mul', star_natCast, pow_succ] at h
    linear_combination h
  induction e with
  | zero =>
    intro γ h
    obtain ⟨γ', -, h'⟩ := key 0 γ (by simpa using h)
    rw [pow_zero] at h'
    exact hp.not_isUnit ⟨⟨(p : R), γ' * star γ', h', by rw [mul_comm]; exact h'⟩, rfl⟩
  | succ e ih =>
    intro γ h
    obtain ⟨γ', -, h'⟩ := key (2 * e + 2) γ (by rw [h]; ring_nf)
    refine ih γ' (mul_left_cancel₀ hp0 ?_)
    rw [h']
    ring

/-- **A prime that stays prime, even power**: the fibre of `p^{2e}` is the single point `qᵉ`,
`q` the primary associate of `p`. -/
theorem cS_inert_even {p : ℕ} (hp : Prime (p : R)) {q ε : R} (hq : L.Primary q)
    (hqε : q = ε * (p : R)) (hε : ε * star ε = 1) (j e : ℕ) :
    L.cS j ((p : ℤ) ^ (2 * e)) = (q ^ e) ^ j := by
  have hcast : (((p : ℤ) ^ (2 * e) : ℤ) : R) = (p : R) ^ (2 * e) := by norm_cast
  have hqq : q * star q = (p : R) ^ 2 := by
    rw [hqε, star_mul', star_natCast]
    linear_combination (p : R) ^ 2 * hε
  have hprim : L.Primary (q ^ e) := L.primary_pow hq e
  have h := L.cS_eq_sum (N := (p : ℤ) ^ (2 * e)) ({0} : Finset ℕ) (fun _ ↦ q ^ e)
    (fun _ _ ↦ ⟨by rw [star_pow, ← mul_pow, hqq, ← pow_mul, hcast], hprim⟩)
    (by intro a ha b hb _
        simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb])
    (by intro z hz hpz
        refine ⟨0, mem_singleton_self 0, ?_⟩
        rw [hcast] at hz
        obtain ⟨δ, rfl, hδ⟩ := inert_norm hp e z hz
        have hεe : (ε * star ε) ^ e = 1 := by rw [hε, one_pow]
        have hz2 : (p : R) ^ e * δ = q ^ e * (star ε ^ e * δ) := by
          rw [hqε, mul_pow]
          rw [mul_pow] at hεe
          linear_combination (-((p : R) ^ e * δ)) * hεe
        have hu : star ε ^ e * δ * star (star ε ^ e * δ) = 1 := by
          rw [star_mul', star_pow, star_star]
          rw [mul_pow] at hεe
          linear_combination (ε ^ e * star ε ^ e) * hδ + hεe
        rw [hz2] at hpz
        have hu1 := L.primary_unit _ hu (L.primary_of_mul hpz hprim)
        show q ^ e = (p : R) ^ e * δ
        rw [hz2, hu1, mul_one]) j
  rw [h, sum_singleton]

/-- **A prime that stays prime, odd power**: the fibre is empty. -/
theorem cS_inert_odd {p : ℕ} (hp : Prime (p : R)) (j e : ℕ) :
    L.cS j ((p : ℤ) ^ (2 * e + 1)) = 0 := by
  unfold cS
  refine sum_eq_zero fun a ha ↦ ?_
  obtain ⟨h1, -⟩ := L.mem_fib.mp ha
  exact absurd (by rw [h1]; norm_cast) (inert_odd_ne hp e a)

/-! ### The primes that split -/

omit [CharZero R] in
/-- An element of norm `pᵉ` is `πᵃ·π̄^{e−a}` times an element of norm 1. -/
theorem split_norm {p : ℕ} {π : R} (hπ : π * star π = (p : R)) (hprime : Prime π)
    (hp0 : (p : R) ≠ 0) :
    ∀ (e : ℕ) (γ : R), γ * star γ = (p : R) ^ e →
      ∃ a ≤ e, ∃ u : R, u * star u = 1 ∧ γ = u * π ^ a * star π ^ (e - a) := by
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
    · have h' : γ' * star γ' = (p : R) ^ e := by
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
      have h' : star c * star (star c) = (p : R) ^ e := by
        apply mul_left_cancel₀ hp0
        rw [hγ, star_mul', star_star, star_star, pow_succ] at h
        rw [star_star]
        linear_combination h - (star c * c) * hπ
      obtain ⟨a, ha, u, hu, hc'⟩ := ih (star c) h'
      refine ⟨a, by omega, u, hu, ?_⟩
      rw [hγ, hc', Nat.sub_add_comm ha, pow_succ]
      ring

/-- The complete homogeneous sum `Σ_{a=0}^{e} xᵃ·y^{e−a}`. -/
def hsum {S : Type*} [CommRing S] (x y : S) (e : ℕ) : S := ∑ a ∈ range (e + 1), x ^ a * y ^ (e - a)

theorem hsum_succ {S : Type*} [CommRing S] (x y : S) (e : ℕ) :
    hsum x y (e + 1) = x * hsum x y e + y ^ (e + 1) := by
  unfold hsum
  rw [sum_range_succ', mul_sum]
  congr 1
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  · simp

theorem hsum_one {S : Type*} [CommRing S] (x y : S) : hsum x y 1 = x + y := by
  simp [hsum, sum_range_succ, add_comm]

theorem hsum_rec {S : Type*} [CommRing S] (x y : S) (e : ℕ) :
    hsum x y (e + 2) = (x + y) * hsum x y (e + 1) - x * y * hsum x y e := by
  have h1 : hsum x y (e + 2) = x * hsum x y (e + 1) + y ^ (e + 2) := hsum_succ x y (e + 1)
  have h2 := hsum_succ x y e
  linear_combination h1 - y * h2

/-- **A prime that splits**: the fibre of `pᵉ` is `{πᵃ·π̄^{e−a} : 0 ≤ a ≤ e}`, so
`c_j(pᵉ) = Σ_a (πʲ)ᵃ·(π̄ʲ)^{e−a}`. -/
theorem cS_split {p : ℕ} {π : R} (hπ : π * star π = (p : R)) (hprim : L.Primary π)
    (hprime : Prime π) (hnd : ¬ π ∣ star π) (j e : ℕ) :
    L.cS j ((p : ℤ) ^ e) = hsum (π ^ j) (star π ^ j) e := by
  have hπ0 : π ≠ 0 := hprime.ne_zero
  have hs0 : star π ≠ 0 := by
    intro h0
    apply hπ0
    simpa using congrArg star h0
  have hp0 : (p : R) ≠ 0 := by
    rw [← hπ]
    exact mul_ne_zero hπ0 hs0
  have hcast : (((p : ℤ) ^ e : ℤ) : R) = (p : R) ^ e := by norm_cast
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
  rw [L.cS_eq_sum (N := (p : ℤ) ^ e) (range (e + 1)) (fun a ↦ π ^ a * star π ^ (e - a)) ?_ ?_ ?_ j]
  · unfold hsum
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, pow_right_comm π, pow_right_comm (star π)]
  · intro a ha
    have hae : a ≤ e := by
      have := mem_range.mp ha
      omega
    refine ⟨?_, L.primary_mul (L.primary_pow hprim a) (L.primary_pow (L.primary_star hprim) _)⟩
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
    have hup : L.Primary u :=
      L.primary_of_mul (a := π ^ a * star π ^ (e - a)) (by convert hpz using 1; ring)
        (L.primary_mul (L.primary_pow hprim a) (L.primary_pow (L.primary_star hprim) _))
    have hu1 := L.primary_unit u hu hup
    exact ⟨a, mem_range.mpr (by omega), by rw [hu1]; ring⟩

/-- **The Euler factor at a prime that splits**:
`c_j(p^{e+2}) = c_j(p)·c_j(p^{e+1}) − pʲ·c_j(pᵉ)`. -/
theorem cS_split_rec {p : ℕ} {π : R} (hπ : π * star π = (p : R)) (hprim : L.Primary π)
    (hprime : Prime π) (hnd : ¬ π ∣ star π) (j e : ℕ) :
    L.cS j ((p : ℤ) ^ (e + 2)) =
      L.cS j (p : ℤ) * L.cS j ((p : ℤ) ^ (e + 1)) - (p : R) ^ j * L.cS j ((p : ℤ) ^ e) := by
  have H := fun e ↦ L.cS_split hπ hprim hprime hnd j e
  have hxy : π ^ j * star π ^ j = (p : R) ^ j := by rw [← mul_pow, hπ]
  have h1 : L.cS j (p : ℤ) = π ^ j + star π ^ j := by
    have := H 1
    rwa [pow_one, hsum_one] at this
  rw [H (e + 2), H (e + 1), H e, h1, hsum_rec, hxy]

end LadderRing

end TauTrack.LatticeLadder
