module

public import TauTrack.Hub.ConductorTower
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

/-!
# Hub: the Hurwitz class number is `h_K` times Cohen's tower

Let `K` be imaginary quadratic with discriminant `−n₀`, `n₀` squarefree (so `−n₀ ≡ 1 mod 4`), and
`w_K = 2`. For every prime `ℓ` and `a ≥ 0`,

`H(n₀ ℓ^{2a}) = h_K · (σ₁(ℓ^a) − χ(ℓ)σ₁(ℓ^{a−1}))`   (`hurwitz_eq_cohen`).

The proof follows the tower. By TauCeti, `H(D) = Σ_{g² ∣ D} 2h(D/g²)/w(D/g²)`
(`hurwitzClassNumber_eq_sum_card_primitiveReducedForms`). Here the `g` are exactly `ℓ^i` with `i ≤ a`
(`sq_dvd_iff`). Each `h(n₀ℓ^{2j})` is `#Pic(ℤ + ℓ^j O_K)`
(`card_pic_intAddMulOrder_eq_card_primitiveReducedForms`), and the tower of Picard groups sums to
Cohen's factor (`sum_card_pic_eq_cohen`, from Cox 7.24).

With `h_K = L(0, χ)` when `w_K = 2`, this is the identity behind `τ(p)` term by term
(`scripts/numerics/genus_one_tau_moment.py`, T4): each class number in the Eichler–Selberg sum is
an `L`-value times a Bell coefficient of `ζ(s)ζ(s − 1)/L(s, χ)`.

Credits: Hurwitz and Kronecker for `H`; Dedekind and Weber for orders; Cox, Theorem 7.24; Cohen
(1975). The forms-to-Picard bridge and the class number of orders are TauCeti's.
-/

@[expose] public section

open TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.NumberFieldOrder TauCeti.Multiquadratic

namespace TauTrack.Hub

/-- For squarefree `n₀` and a prime `ℓ`, the `g` with `g² ∣ n₀ℓ^{2a}` are exactly `ℓ^i`, `i ≤ a`. -/
theorem sq_dvd_iff {n₀ ℓ : ℕ} (hsq : Squarefree n₀) (hℓ : ℓ.Prime) (a g : ℕ) :
    g ^ 2 ∣ n₀ * ℓ ^ (2 * a) ↔ ∃ i ≤ a, g = ℓ ^ i := by
  constructor
  · intro h
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, zero_dvd_iff] at h
      exact mul_ne_zero hsq.ne_zero (pow_ne_zero _ hℓ.ne_zero) h
    obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg0 ℓ hℓ.one_lt.ne'
    have hcop : Nat.Coprime (m ^ 2) (ℓ ^ (2 * a)) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_comm.mp ((hℓ.coprime_iff_not_dvd).mpr hm)))
    have hm2 : m ^ 2 ∣ n₀ := by
      have : m ^ 2 ∣ n₀ * ℓ ^ (2 * a) := (Dvd.intro ((ℓ ^ v) ^ 2) (by ring)).trans h
      exact hcop.dvd_of_dvd_mul_right this
    have hm1 : m = 1 := by
      have := hsq m (by simpa [sq] using hm2)
      exact Nat.isUnit_iff.mp this
    subst hm1
    refine ⟨v, ?_, by simp⟩
    by_contra hv
    push_neg at hv
    have h' : ℓ ^ (2 * a) * ℓ ^ 2 ∣ ℓ ^ (2 * a) * n₀ := by
      have : ℓ ^ (2 * a) * ℓ ^ 2 ∣ (ℓ ^ v * 1) ^ 2 := by
        rw [mul_one, ← pow_mul, ← pow_add]
        exact pow_dvd_pow _ (by omega)
      exact this.trans (by rw [mul_comm (ℓ ^ (2 * a)) n₀]; exact h)
    have hl2 : ℓ ^ 2 ∣ n₀ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hℓ.pos _) h'
    have := hsq ℓ (by simpa [sq] using hl2)
    exact hℓ.ne_one (Nat.isUnit_iff.mp this)
  · rintro ⟨i, hi, rfl⟩
    rw [← pow_mul]
    exact (pow_dvd_pow ℓ (by omega)).trans (Dvd.intro_left _ rfl)

variable {K : Type*} [Field K] [NumberField K]

/-- **`H(n₀ℓ^{2a}) = h_K·(σ₁(ℓ^a) − χ(ℓ)σ₁(ℓ^{a−1}))`** for `K` of discriminant `−n₀`, `n₀`
squarefree and greater than `4`, `w_K = 2`. -/
theorem hurwitz_eq_cohen (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    (hw : NumberField.Units.torsionOrder K = 2) {n₀ : ℕ} (hn₀ : NumberField.discr K = -n₀)
    (hsq : Squarefree n₀) (h4 : 4 < n₀) {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) :
    (hurwitzClassNumber (n₀ * ℓ ^ (2 * a)) : ℂ) =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) *
        (Siegel.sigP ℓ (a + 1) -
          (fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ : ℂ) *
            Siegel.sigP ℓ a) := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hN : n₀ * ℓ ^ (2 * a) ≠ 0 :=
    mul_ne_zero (by omega) (pow_ne_zero _ hℓ.ne_zero)
  rw [← sum_card_pic_eq_cohen hK hw hℓ a, hurwitzClassNumber_eq_sum_card_primitiveReducedForms hN]
  -- the divisors `g` with `g² ∣ N` are the `ℓ^i`, `i ≤ a`
  have hS : (n₀ * ℓ ^ (2 * a)).divisors.filter (fun g ↦ g ^ 2 ∣ n₀ * ℓ ^ (2 * a)) =
      (Finset.range (a + 1)).map ⟨(ℓ ^ ·), Nat.pow_right_injective hℓ.two_le⟩ := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨i, hi, rfl⟩ := (sq_dvd_iff hsq hℓ a g).mp h
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have h := (sq_dvd_iff hsq hℓ a (ℓ ^ i)).mpr ⟨i, by omega, rfl⟩
      exact ⟨⟨(Dvd.intro _ (pow_two _).symm).trans h, hN⟩, h⟩
  rw [hS, Finset.sum_map]
  push_cast
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Function.Embedding.coeFn_mk]
  have hdiv : n₀ * ℓ ^ (2 * a) / (ℓ ^ (a + 1 - 1 - i)) ^ 2 = n₀ * ℓ ^ (2 * i) := by
    rw [← pow_mul, Nat.mul_div_assoc _ (pow_dvd_pow _ (by omega)), Nat.pow_div (by omega)
      hℓ.pos]
    congr 2; omega
  simp only [hdiv]
  have hbig : 4 < n₀ * ℓ ^ (2 * i) :=
    lt_of_lt_of_le h4 (Nat.le_mul_of_pos_right _ (pow_pos hℓ.pos _))
  rw [if_neg (by omega), if_neg (by omega)]
  have hpic := card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (f := ℓ ^ i)
    (n := n₀ * ℓ ^ (2 * i)) (by rw [hn₀]; push_cast; ring)
  rw [← hpic]
  ring

end TauTrack.Hub
