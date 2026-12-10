module

public import TauTrack.LatticeLadder.Multiplicative
public import TauTrack.PsiRankinSelberg.LocalRankin

/-!
# Lattice sums of a multiplicative weight: Hecke sequences at every prime

S69 stage 1(c) (`docs/S69-RANKIN-SELBERG-P.md`). S56's `LatticeLadder/Multiplicative.lean` proves, for the sums
`c_j(N) = Σ αʲ` over the primary `α` of norm `N` in a `LadderRing` (`ℤ[i]` or `ℤ[ω]`), that they are
multiplicative and satisfy Hecke's recursion at the split and inert primes. Its fibre lemmas do not
depend on the weight `αʲ`. Here the weight is any monoid homomorphism `g : R →* S` into a
commutative ring:

  `c_g(N) = Σ_{α primary, Nα = N} g(α)`   (`cW`).

For the theta series of a Hecke character `Φ` (`g = Φ` on primary elements) this is the coefficient
of `q^N`, and:
* `cW_one`, `cW_mul`: `c_g(1) = 1` and `c_g(MN) = c_g(M)c_g(N)` for coprime `M > 0`, `N`;
* `cW_of_not_coprime`: `c_g(N) = 0` when `N` is not prime to the conductor;
* `cW_split`: at a split prime `p = ππ̄` (`π` primary), `c_g(pᵉ) = Σ_a g(π)ᵃ g(π̄)^{e−a}`, so
  **`c_g(pᵉ) = heckeSeq (g π + g π̄) (g π · g π̄) e`** (`cW_split_hecke`), the Hecke sequence of
  `PsiRankinSelberg/LocalRankin.lean` with Satake roots `g(π)`, `g(π̄)`;
* `cW_inert_even`, `cW_inert_odd`: at a prime that stays prime, with primary associate `q`,
  `c_g(p^{2e}) = g(q)ᵉ` and `c_g(p^{2e+1}) = 0`, so **`c_g(pᵉ) = heckeSeq 0 (−g q) e`**
  (`cW_inert_hecke`).

Hecke's theorem that the theta coefficients of a Grössencharakter are multiplicative is classical;
the statements here are for the lattice sums of the corpus, with the fibre lemmas of `LadderMul`.
-/

@[expose] public section

open Finset

namespace TauTrack.PsiRankinSelberg

open TauTrack.LatticeLadder TauTrack.LatticeLadder.LadderRing

theorem hsum_zero {S : Type*} [CommRing S] (x y : S) : hsum x y 0 = 1 := by
  simp [hsum]

/-- The complete homogeneous sums are the Hecke sequence of `(x + y, xy)`. -/
theorem hsum_eq_heckeSeq {S : Type*} [CommRing S] (x y : S) : ∀ e, hsum x y e = heckeSeq (x + y) (x * y) e
  | 0 => by rw [hsum_zero]; rfl
  | 1 => by rw [hsum_one]; rfl
  | e + 2 => by
    rw [hsum_rec, heckeSeq_add_two, hsum_eq_heckeSeq x y (e + 1), hsum_eq_heckeSeq x y e]

namespace HeckeLadder

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [StarRing R] (L : LadderRing R)
variable {S : Type*} [CommRing S] (g : R →* S)

/-- `c_g(N) = Σ g(α)` over the primary `α` of norm `N`. -/
noncomputable def cW (N : ℤ) : S := ∑ a ∈ L.fib N, g a

/-- The sum over a fibre given as a list. -/
theorem cW_eq_sum {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ a ∈ s, f a * star (f a) = (N : R) ∧ L.Primary (f a)) (hinj : Set.InjOn f s)
    (hsurj : ∀ z : R, z * star z = (N : R) → L.Primary z → ∃ a ∈ s, f a = z) :
    cW L g N = ∑ a ∈ s, g (f a) := by
  unfold cW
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

theorem cW_one : cW L g 1 = 1 := by
  have h := cW_eq_sum L g (N := 1) ({0} : Finset ℕ) (fun _ ↦ (1 : R))
    (fun _ _ ↦ ⟨by simp, L.primary_one⟩)
    (by intro a ha b hb _
        simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb])
    (by intro z hz hp
        exact ⟨0, mem_singleton_self 0, (L.primary_unit z (by simpa using hz) hp).symm⟩)
  rw [h]
  simp

theorem cW_of_not_coprime {N : ℤ} (h : ¬ IsCoprime N L.f) : cW L g N = 0 := by
  unfold cW
  refine sum_eq_zero fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := L.mem_fib.mp ha
  exact absurd (L.nrm_eq h1 ▸ L.coprime_of_primary a h2) h

/-- **Multiplicativity**: `c_g(MN) = c_g(M)·c_g(N)` for coprime `M > 0`, `N`. -/
theorem cW_mul {M N : ℤ} (hM : 0 < M) (hcop : IsCoprime M N) :
    cW L g (M * N) = cW L g M * cW L g N := by
  have hcopR : IsCoprime (M : R) (N : R) := by
    simpa using hcop.map (Int.castRingHom R)
  have hM0 : (M : R) ≠ 0 := Int.cast_ne_zero.mpr hM.ne'
  unfold cW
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
    obtain ⟨g', γ', hγ, hg⟩ := L.exists_split hM hcop hc1
    have hcf : IsCoprime (L.nrm g') L.f := by
      have h1 := L.coprime_of_primary c hc2
      rw [L.nrm_eq hc1'] at h1
      rw [L.nrm_eq hg]
      exact h1.of_mul_left_left
    obtain ⟨u, u', huu, hus, hprim⟩ := L.exists_primary g' hcf
    have hprim' : L.Primary (u * g') := hprim
    have hαβ : u * g' * (u' * γ') = c := by
      rw [hγ]
      linear_combination (g' * γ') * huu
    have hαn : u * g' * star (u * g') = (M : R) := by
      rw [star_mul']
      linear_combination (g' * star g') * hus + hg
    have hβprim : L.Primary (u' * γ') := L.primary_of_mul (by rw [hαβ]; exact hc2) hprim'
    have hβn : u' * γ' * star (u' * γ') = (N : R) := by
      apply mul_left_cancel₀ hM0
      have h3 : u * g' * (u' * γ') * star (u * g' * (u' * γ')) = (M : R) * (N : R) := by
        rw [hαβ]
        exact hc1
      rw [star_mul'] at h3
      linear_combination h3 - (u' * γ' * star (u' * γ')) * hαn
    refine ⟨(u * g', u' * γ'), ?_, hαβ⟩
    rw [mem_coe, mem_product, L.mem_fib, L.mem_fib]
    exact ⟨⟨hαn, hprim'⟩, ⟨hβn, hβprim⟩⟩
  · rintro ⟨a, b⟩ _
    exact (map_mul g a b).symm

/-- **A prime that stays prime, even power**: `c_g(p^{2e}) = g(q)ᵉ`, `q` the primary associate. -/
theorem cW_inert_even {p : ℕ} (hp : Prime (p : R)) {q ε : R} (hq : L.Primary q)
    (hqε : q = ε * (p : R)) (hε : ε * star ε = 1) (e : ℕ) :
    cW L g ((p : ℤ) ^ (2 * e)) = g q ^ e := by
  have hcast : (((p : ℤ) ^ (2 * e) : ℤ) : R) = (p : R) ^ (2 * e) := by norm_cast
  have hqq : q * star q = (p : R) ^ 2 := by
    rw [hqε, star_mul', star_natCast]
    linear_combination (p : R) ^ 2 * hε
  have hprim : L.Primary (q ^ e) := L.primary_pow hq e
  have h := cW_eq_sum L g (N := (p : ℤ) ^ (2 * e)) ({0} : Finset ℕ) (fun _ ↦ q ^ e)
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
        rw [hz2, hu1, mul_one])
  rw [h, sum_singleton, map_pow]

/-- **A prime that stays prime, odd power**: the fibre is empty. -/
theorem cW_inert_odd {p : ℕ} (hp : Prime (p : R)) (e : ℕ) :
    cW L g ((p : ℤ) ^ (2 * e + 1)) = 0 := by
  unfold cW
  refine sum_eq_zero fun a ha ↦ ?_
  obtain ⟨h1, -⟩ := L.mem_fib.mp ha
  exact absurd (by rw [h1]; norm_cast) (inert_odd_ne hp e a)

/-- **The inert prime as a Hecke sequence**: `c_g(pᵉ) = heckeSeq 0 (−g q) e`. -/
theorem cW_inert_hecke {p : ℕ} (hp : Prime (p : R)) {q ε : R} (hq : L.Primary q)
    (hqε : q = ε * (p : R)) (hε : ε * star ε = 1) : ∀ e,
    cW L g ((p : ℤ) ^ e) = heckeSeq 0 (-g q) e
  | 0 => by rw [pow_zero, cW_one]; rfl
  | 1 => by
    have := cW_inert_odd L g hp 0
    rw [mul_zero, zero_add] at this
    rw [this]; rfl
  | e + 2 => by
    rw [heckeSeq_add_two, ← cW_inert_hecke hp hq hqε hε e]
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 2 = 2 * (m + 1) by ring, show m + m = 2 * m by ring,
        cW_inert_even L g hp hq hqε hε, cW_inert_even L g hp hq hqε hε]
      ring
    · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, cW_inert_odd L g hp, cW_inert_odd L g hp]
      ring

/-- **A prime that splits**: `c_g(pᵉ) = Σ_a g(π)ᵃ g(π̄)^{e−a}`. -/
theorem cW_split {p : ℕ} {π : R} (hπ : π * star π = (p : R)) (hprim : L.Primary π)
    (hprime : Prime π) (hnd : ¬ π ∣ star π) (e : ℕ) :
    cW L g ((p : ℤ) ^ e) = hsum (g π) (g (star π)) e := by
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
  rw [cW_eq_sum L g (N := (p : ℤ) ^ e) (range (e + 1)) (fun a ↦ π ^ a * star π ^ (e - a)) ?_ ?_ ?_]
  · unfold hsum
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_pow, map_pow]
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

/-- **The split prime as a Hecke sequence**: `c_g(pᵉ) = heckeSeq (g π + g π̄) (g π · g π̄) e`. -/
theorem cW_split_hecke {p : ℕ} {π : R} (hπ : π * star π = (p : R)) (hprim : L.Primary π)
    (hprime : Prime π) (hnd : ¬ π ∣ star π) (e : ℕ) :
    cW L g ((p : ℤ) ^ e) = heckeSeq (g π + g (star π)) (g π * g (star π)) e := by
  rw [cW_split L g hπ hprim hprime hnd, hsum_eq_heckeSeq]

end HeckeLadder

end TauTrack.PsiRankinSelberg
