module

public import TauTrack.LatticeLadder.AtI
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The rungs at `i` are multiplicative on coprime norms

The lattice points of `y² = x³ − x` of norm `N` (`gaussFibre N`: `(m, k)` with `m² + 4k² = N`,
`m ≡ 2k − 1 (mod 4)`) are the Gaussian integers `α = −m + 2k·i` of norm `N` that are *primary*,
`α ≡ 1 (mod 2 + 2i)` (`mem_gaussFibre_iff`, `primary_iff`). Primary elements are closed under
multiplication and conjugation, and every Gaussian integer of odd norm has exactly one primary
associate. For coprime `M`, `N` multiplication is a bijection

`fibre(M) × fibre(N) → fibre(MN)`

(`eq_of_mul_eq` for injectivity, `exists_split` for surjectivity; both by Bézout in the Euclidean
domain `ℤ[i]`, Mathlib's `GaussianInt`). Hence, with `c_j(N) = Σ_{α ∈ fibre(N)} αʲ`
(`cG`, and `rungI j N = 2·c_j(N)` by `rungI_cast`):

* `cG_mul`: `c_j(MN) = c_j(M)·c_j(N)` for coprime `M > 0` and `N`, every `j`;
* `rungI_mul_coprime`: **`2·rungI j (M·N) = rungI j M · rungI j N`** for coprime `M`, `N`, every `j`.

With `rungI_prime` and `rungI_frobenius` (`LatticeLadder/AtI.lean`) this is the Euler product of the
Dirichlet series of every rung on the lattice side, with no modular forms. The values at prime
powers (`c_j(p^{e+1}) = c_j(p)c_j(p^e) − pʲc_j(p^{e−1})` at a split prime, `c_j(p^{2e}) = (−p)^{je}`
at an inert prime, `c_j(2^e) = 0`) are checked by `scripts/numerics/s56_multiplicative.py` and
proved in `LatticeLadder/AtIEulerFactors.lean`.

The multiplicativity of the coefficients of a Hecke character is classical (Hecke); the statement
here is for the lattice sums `rungI` of this library. S56 stage 4(d) (the unpublished plan of S56).
-/

@[expose] public section

open Finset

namespace TauTrack.LatticeLadder

local notation "ℤ[i]" => GaussianInt

/-- The lattice point `α = −m + 2k·i` of the pair `(m, k)`. -/
def toG (v : ℤ × ℤ) : ℤ[i] := ⟨-v.1, 2 * v.2⟩

theorem toG_injective : Function.Injective toG := by
  rintro ⟨m, k⟩ ⟨m', k'⟩ h
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp only [toG] at h1 h2
  rw [Prod.mk.injEq]
  constructor <;> omega

theorem mul_star_eq (a : ℤ[i]) : a * star a = ((a.re ^ 2 + a.im ^ 2 : ℤ) : ℤ[i]) :=
  Zsqrtd.ext
    (by rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast]; ring)
    (by rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_intCast]; ring)

theorem intCast_ne_zero' {M : ℤ} (h : M ≠ 0) : (M : ℤ[i]) ≠ 0 := by
  intro h0
  have := congrArg Zsqrtd.re h0
  rw [Zsqrtd.re_intCast, Zsqrtd.re_zero] at this
  exact h this

/-! ### Primary elements -/

/-- `α ≡ 1 (mod 2 + 2i)`, in coordinates. -/
def Primary (a : ℤ[i]) : Prop := (4 : ℤ) ∣ a.re - 1 + a.im ∧ (4 : ℤ) ∣ a.im - a.re + 1

theorem primary_iff (a : ℤ[i]) : Primary a ↔ (⟨2, 2⟩ : ℤ[i]) ∣ a - 1 := by
  constructor
  · rintro ⟨⟨c, hc⟩, ⟨e, he⟩⟩
    refine ⟨⟨c, e⟩, Zsqrtd.ext ?_ ?_⟩
    · rw [Zsqrtd.re_sub, Zsqrtd.re_one, Zsqrtd.re_mul]
      show a.re - 1 = 2 * c + -1 * 2 * e
      omega
    · rw [Zsqrtd.im_sub, Zsqrtd.im_one, Zsqrtd.im_mul]
      show a.im - 0 = 2 * e + 2 * c
      omega
  · rintro ⟨c, hc⟩
    have h1 := congrArg Zsqrtd.re hc
    have h2 := congrArg Zsqrtd.im hc
    rw [Zsqrtd.re_sub, Zsqrtd.re_one, Zsqrtd.re_mul] at h1
    rw [Zsqrtd.im_sub, Zsqrtd.im_one, Zsqrtd.im_mul] at h2
    change a.re - 1 = 2 * c.re + -1 * 2 * c.im at h1
    change a.im - 0 = 2 * c.im + 2 * c.re at h2
    exact ⟨⟨c.re, by omega⟩, ⟨c.im, by omega⟩⟩

theorem Primary.mul {a b : ℤ[i]} (ha : Primary a) (hb : Primary b) : Primary (a * b) := by
  rw [primary_iff] at *
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hb a) ha

theorem Primary.of_mul {a b : ℤ[i]} (hab : Primary (a * b)) (ha : Primary a) : Primary b := by
  rw [primary_iff] at *
  have e : b - 1 = (a * b - 1) - (a - 1) * b := by ring
  rw [e]
  exact dvd_sub hab (Dvd.dvd.mul_right ha b)

theorem Primary.star {a : ℤ[i]} (ha : Primary a) : Primary (star a) := by
  obtain ⟨h1, h2⟩ := ha
  unfold Primary
  rw [Zsqrtd.re_star, Zsqrtd.im_star]
  constructor <;> omega

/-- A Gaussian integer of odd norm has a primary associate. -/
theorem exists_unit_primary (g : ℤ[i]) (hodd : (g.re + g.im) % 2 = 1) :
    ∃ u u' : ℤ[i], u * u' = 1 ∧ u * star u = 1 ∧ Primary (u * g) := by
  have h1 : (g.re + g.im) % 4 = 1 ∨ (g.re + g.im) % 4 = 3 := by omega
  have h2 : (g.re - g.im) % 4 = 1 ∨ (g.re - g.im) % 4 = 3 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine ⟨1, 1, by decide, by decide, ?_⟩
    rw [one_mul]
    exact ⟨by omega, by omega⟩
  · refine ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide, ?_⟩
    unfold Primary
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
    show (4 : ℤ) ∣ 0 * g.re + -1 * -1 * g.im - 1 + (0 * g.im + -1 * g.re) ∧
      (4 : ℤ) ∣ 0 * g.im + -1 * g.re - (0 * g.re + -1 * -1 * g.im) + 1
    constructor <;> omega
  · refine ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide, ?_⟩
    unfold Primary
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
    show (4 : ℤ) ∣ 0 * g.re + -1 * 1 * g.im - 1 + (0 * g.im + 1 * g.re) ∧
      (4 : ℤ) ∣ 0 * g.im + 1 * g.re - (0 * g.re + -1 * 1 * g.im) + 1
    constructor <;> omega
  · refine ⟨-1, -1, by decide, by decide, ?_⟩
    unfold Primary
    rw [neg_one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
    constructor <;> omega

theorem sq_add_sq_mod_two (x y : ℤ) : (x ^ 2 + y ^ 2) % 2 = (x + y) % 2 := by
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self x
  obtain ⟨b, hb⟩ := Int.even_mul_pred_self y
  have key : x ^ 2 + y ^ 2 = x + y + 2 * (a + b) := by linear_combination ha + hb
  rw [key]
  omega

/-! ### The fibre as primary Gaussian integers -/

theorem mem_gaussFibre_iff (N : ℤ) (v : ℤ × ℤ) :
    v ∈ gaussFibre N ↔ toG v * star (toG v) = (N : ℤ[i]) ∧ Primary (toG v) := by
  change (v.1 ^ 2 + 4 * v.2 ^ 2 = N ∧ (v.1 + 1 - 2 * v.2) % 4 = 0) ↔ _
  rw [mul_star_eq]
  unfold Primary
  show _ ↔ (((-v.1) ^ 2 + (2 * v.2) ^ 2 : ℤ) : ℤ[i]) = (N : ℤ[i]) ∧
    ((4 : ℤ) ∣ -v.1 - 1 + 2 * v.2 ∧ (4 : ℤ) ∣ 2 * v.2 - -v.1 + 1)
  constructor
  · rintro ⟨h, h4⟩
    refine ⟨?_, by omega, by omega⟩
    rw [← h]
    congr 1
    ring
  · rintro ⟨h, h1, h2⟩
    have h' := congrArg Zsqrtd.re h
    rw [Zsqrtd.re_intCast, Zsqrtd.re_intCast] at h'
    exact ⟨by linear_combination h', by omega⟩

/-- A primary element is the point of a pair. -/
theorem toG_of_primary {z : ℤ[i]} (hz : Primary z) : toG (-z.re, z.im / 2) = z := by
  obtain ⟨h1, h2⟩ := hz
  refine Zsqrtd.ext ?_ ?_
  · show - -z.re = z.re
    omega
  · show 2 * (z.im / 2) = z.im
    omega

/-- The fibre as a finite set. -/
noncomputable def fib (N : ℤ) : Finset (ℤ × ℤ) := (gaussFibre_finite N).toFinset

theorem mem_fib {N : ℤ} {v : ℤ × ℤ} :
    v ∈ fib N ↔ toG v * star (toG v) = (N : ℤ[i]) ∧ Primary (toG v) := by
  rw [fib, Set.Finite.mem_toFinset, mem_gaussFibre_iff]

/-- `c_j(N) = Σ αʲ` over the lattice points of norm `N`. -/
noncomputable def cG (j : ℕ) (N : ℤ) : ℤ[i] := ∑ v ∈ fib N, toG v ^ j

/-- **`rungI j N = 2·c_j(N)`**: the sum of `αʲ` over the fibre is fixed by conjugation. -/
theorem rungI_cast (j N : ℕ) : ((rungI j N : ℤ) : ℤ[i]) = 2 * cG j (N : ℤ) := by
  rw [rungI, finsum_mem_eq_finite_toFinset_sum _ (gaussFibre_finite (N : ℤ)), Int.cast_sum]
  change ∑ v ∈ fib (N : ℤ), ((tr j (-(2 * v.1)) (N : ℤ) : ℤ) : ℤ[i]) = _
  have h1 : ∀ v ∈ fib (N : ℤ),
      ((tr j (-(2 * v.1)) (N : ℤ) : ℤ) : ℤ[i]) = toG v ^ j + star (toG v) ^ j := by
    intro v hv
    obtain ⟨hn, -⟩ := mem_fib.mp hv
    refine tr_eq_pow (toG v) (star (toG v)) _ _ (Zsqrtd.ext ?_ ?_) hn.symm j
    · rw [Zsqrtd.re_intCast, Zsqrtd.re_add, Zsqrtd.re_star]
      show -(2 * v.1) = -v.1 + -v.1
      ring
    · rw [Zsqrtd.im_intCast, Zsqrtd.im_add, Zsqrtd.im_star]
      show (0 : ℤ) = 2 * v.2 + -(2 * v.2)
      ring
  rw [sum_congr rfl h1, sum_add_distrib]
  have h2 : ∑ v ∈ fib (N : ℤ), star (toG v) ^ j = ∑ v ∈ fib (N : ℤ), toG v ^ j := by
    have hc : ∀ v : ℤ × ℤ, toG (v.1, -v.2) = star (toG v) := fun v ↦
      Zsqrtd.ext (by rw [Zsqrtd.re_star]; rfl)
        (by rw [Zsqrtd.im_star]; show 2 * -v.2 = -(2 * v.2); ring)
    have hm : ∀ v ∈ fib (N : ℤ), (v.1, -v.2) ∈ fib (N : ℤ) := by
      intro v hv
      obtain ⟨hn, hp⟩ := mem_fib.mp hv
      rw [mem_fib, hc, star_star]
      exact ⟨by rw [mul_comm]; exact hn, hp.star⟩
    refine sum_nbij' (fun v ↦ (v.1, -v.2)) (fun v ↦ (v.1, -v.2)) hm hm ?_ ?_ ?_
    · intro v _
      simp
    · intro v _
      simp
    · intro v _
      rw [hc]
  rw [h2, cG]
  ring

/-! ### Multiplication of fibres -/

/-- The product of two lattice points, in the coordinates `(m, k)`. -/
def mulP (a b : ℤ × ℤ) : ℤ × ℤ := (4 * a.2 * b.2 - a.1 * b.1, -(a.1 * b.2 + b.1 * a.2))

theorem toG_mulP (a b : ℤ × ℤ) : toG (mulP a b) = toG a * toG b :=
  Zsqrtd.ext
    (by rw [Zsqrtd.re_mul]
        show -(4 * a.2 * b.2 - a.1 * b.1) = -a.1 * -b.1 + -1 * (2 * a.2) * (2 * b.2)
        ring)
    (by rw [Zsqrtd.im_mul]
        show 2 * -(a.1 * b.2 + b.1 * a.2) = -a.1 * (2 * b.2) + 2 * a.2 * -b.1
        ring)

/-- **Injectivity**: a primary divisor of given norm is determined by the product, for coprime
norms. -/
theorem eq_of_mul_eq {α α' β β' : ℤ[i]} {M N : ℤ} (hM : M ≠ 0)
    (hcop : IsCoprime (M : ℤ[i]) (N : ℤ[i])) (hα : α * star α = M) (hα' : α' * star α' = M)
    (hβ' : β' * star β' = N) (pα : Primary α) (pα' : Primary α') (h : α * β = α' * β') :
    α = α' := by
  have hc : IsCoprime α β' :=
    (hcop.of_isCoprime_of_dvd_left ⟨star α, hα.symm⟩).of_isCoprime_of_dvd_right
      ⟨star β', hβ'.symm⟩
  have hd : α ∣ α' := hc.dvd_of_dvd_mul_right ⟨β, h.symm⟩
  obtain ⟨δ, rfl⟩ := hd
  have hδ : δ * star δ = 1 := by
    apply mul_left_cancel₀ (intCast_ne_zero' hM)
    rw [star_mul'] at hα'
    linear_combination hα' - (δ * star δ) * hα
  obtain ⟨x, y⟩ := δ
  have hn : x ^ 2 + y ^ 2 = 1 := by
    have := congrArg Zsqrtd.re hδ
    rw [mul_star_eq, Zsqrtd.re_intCast, Zsqrtd.re_one] at this
    exact this
  obtain ⟨p1, p2⟩ := pα
  obtain ⟨q1, q2⟩ := pα'
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at q1 q2
  change (4 : ℤ) ∣ α.re * x + -1 * α.im * y - 1 + (α.re * y + α.im * x) at q1
  change (4 : ℤ) ∣ α.re * y + α.im * x - (α.re * x + -1 * α.im * y) + 1 at q2
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  interval_cases x <;> interval_cases y <;>
    first
    | (exfalso; revert hn; decide)
    | (exfalso; omega)
    | exact (mul_one α).symm

/-- **Surjectivity**: a Gaussian integer of norm `M·N`, `M` and `N` coprime, has a divisor of
norm `M`. -/
theorem exists_split {γ : ℤ[i]} {M N : ℤ} (hM : 0 < M) (hcop : IsCoprime M N)
    (h : γ * star γ = (M : ℤ[i]) * (N : ℤ[i])) :
    ∃ g γ' : ℤ[i], γ = g * γ' ∧ g * star g = (M : ℤ[i]) := by
  have hM0 : (M : ℤ[i]) ≠ 0 := intCast_ne_zero' hM.ne'
  have hcopR : IsCoprime (M : ℤ[i]) (N : ℤ[i]) := by
    simpa using hcop.map (Int.castRingHom ℤ[i])
  obtain ⟨γ', hγ'⟩ := EuclideanDomain.gcd_dvd_left γ (M : ℤ[i])
  obtain ⟨μ, hμ⟩ := EuclideanDomain.gcd_dvd_right γ (M : ℤ[i])
  have hb := EuclideanDomain.gcd_eq_gcd_ab γ (M : ℤ[i])
  generalize EuclideanDomain.gcd γ (M : ℤ[i]) = g at hγ' hμ hb
  generalize EuclideanDomain.gcdA γ (M : ℤ[i]) = A at hb
  generalize EuclideanDomain.gcdB γ (M : ℤ[i]) = B at hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hμ
    exact hM0 hμ
  have hsg0 : star g ≠ 0 := by
    intro h0
    exact hg0 (by simpa using congrArg star h0)
  have hco : IsCoprime γ' μ := by
    refine ⟨A, B, mul_left_cancel₀ hg0 ?_⟩
    linear_combination (-A) * hγ' + (-B) * hμ - hb
  have e1 : γ' * star g * star γ' = μ * (N : ℤ[i]) := by
    apply mul_left_cancel₀ hg0
    have h' := h
    rw [hγ', star_mul', hμ] at h'
    linear_combination h'
  have hsg : star g ∣ (M : ℤ[i]) := ⟨star μ, by rw [← star_mul', ← hμ, star_intCast]⟩
  have hd1 : star g ∣ μ :=
    (hcopR.of_isCoprime_of_dvd_left hsg).dvd_of_dvd_mul_right ⟨γ' * star γ', by rw [← e1]; ring⟩
  obtain ⟨ν, hν⟩ := hd1
  have e2 : γ' * star γ' = ν * (N : ℤ[i]) := by
    apply mul_left_cancel₀ hsg0
    rw [hν] at e1
    linear_combination e1
  have hco2 : IsCoprime γ' ν := hco.of_isCoprime_of_dvd_right ⟨star g, by rw [hν]; ring⟩
  have hd2 : ν ∣ star γ' := hco2.symm.dvd_of_dvd_mul_left ⟨(N : ℤ[i]), e2⟩
  have hMn : (M : ℤ[i]) = g * star g * ν := by rw [hμ, hν]; ring
  rw [mul_star_eq] at hMn
  have hre := congrArg Zsqrtd.re hMn
  have him := congrArg Zsqrtd.im hMn
  rw [Zsqrtd.re_intCast, Zsqrtd.re_smul] at hre
  rw [Zsqrtd.im_intCast, Zsqrtd.im_smul] at him
  have hn0 : g.re ^ 2 + g.im ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hre
    omega
  have hνim : ν.im = 0 := by
    rcases mul_eq_zero.mp him.symm with h0 | h0
    · exact absurd h0 hn0
    · exact h0
  have hνs : star ν = ν := Zsqrtd.ext (Zsqrtd.re_star ν) (by rw [Zsqrtd.im_star, hνim]; rfl)
  have hd3 : ν ∣ γ' := by
    obtain ⟨c, hc⟩ := hd2
    refine ⟨star c, ?_⟩
    have := congrArg star hc
    rw [star_star, star_mul', hνs] at this
    exact this
  obtain ⟨a, b, hab⟩ := hco2.of_isCoprime_of_dvd_left hd3
  have hre1 := congrArg Zsqrtd.re hab
  rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_mul, hνim, Zsqrtd.re_one] at hre1
  have hmul : ν.re * (a.re + b.re) = 1 := by linear_combination hre1
  have hν1 : ν.re = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h1 | h1
    · exact h1
    · rw [h1] at hre
      nlinarith [sq_nonneg g.re, sq_nonneg g.im]
  have hν : ν = 1 := Zsqrtd.ext (by rw [hν1]; rfl) (by rw [hνim]; rfl)
  refine ⟨g, γ', hγ', ?_⟩
  rw [mul_star_eq, hMn, hν, mul_one]

/-- **The rungs' sums are multiplicative**: `c_j(MN) = c_j(M)·c_j(N)` for coprime `M > 0`, `N`. -/
theorem cG_mul {M N : ℤ} (hM : 0 < M) (hcop : IsCoprime M N) (j : ℕ) :
    cG j (M * N) = cG j M * cG j N := by
  have hcopR : IsCoprime (M : ℤ[i]) (N : ℤ[i]) := by
    simpa using hcop.map (Int.castRingHom ℤ[i])
  have hM0 : (M : ℤ[i]) ≠ 0 := intCast_ne_zero' hM.ne'
  unfold cG
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij (fun p ↦ mulP p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha1, ha2⟩ := mem_fib.mp ha
    obtain ⟨hb1, hb2⟩ := mem_fib.mp hb
    rw [mem_fib, toG_mulP, star_mul', Int.cast_mul]
    exact ⟨by linear_combination (toG b * star (toG b)) * ha1 + (M : ℤ[i]) * hb1, ha2.mul hb2⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq hpq
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨ha', hb'⟩ := mem_product.mp (mem_coe.mp hq)
    obtain ⟨ha1, ha2⟩ := mem_fib.mp ha
    obtain ⟨ha1', ha2'⟩ := mem_fib.mp ha'
    obtain ⟨hb1', -⟩ := mem_fib.mp hb'
    have hprod : toG a * toG b = toG a' * toG b' := by
      rw [← toG_mulP, ← toG_mulP]
      exact congrArg toG hpq
    have hA : toG a = toG a' := eq_of_mul_eq hM.ne' hcopR ha1 ha1' hb1' ha2 ha2' hprod
    have ha0 : toG a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha1
      exact hM0 ha1.symm
    have hB : toG b = toG b' := by
      rw [← hA] at hprod
      exact mul_left_cancel₀ ha0 hprod
    rw [Prod.mk.injEq]
    exact ⟨toG_injective hA, toG_injective hB⟩
  · intro c hc
    obtain ⟨hc1, hc2⟩ := mem_fib.mp (mem_coe.mp hc)
    rw [Int.cast_mul] at hc1
    obtain ⟨g, γ', hγ, hg⟩ := exists_split hM hcop hc1
    -- `M` is odd
    have hγodd : ((toG c).re + (toG c).im) % 2 = 1 := by
      obtain ⟨p1, p2⟩ := hc2
      omega
    have hMN : (toG c).re ^ 2 + (toG c).im ^ 2 = M * N := by
      have := congrArg Zsqrtd.re hc1
      rw [mul_star_eq, Zsqrtd.re_intCast, ← Int.cast_mul, Zsqrtd.re_intCast] at this
      exact this
    have hModd : M % 2 = 1 := by
      have h2 := sq_add_sq_mod_two (toG c).re (toG c).im
      rw [hMN, hγodd] at h2
      have : Odd (M * N) := Int.odd_iff.mpr h2
      exact Int.odd_iff.mp (Int.odd_mul.mp this).1
    have hgn : g.re ^ 2 + g.im ^ 2 = M := by
      have := congrArg Zsqrtd.re hg
      rw [mul_star_eq, Zsqrtd.re_intCast, Zsqrtd.re_intCast] at this
      exact this
    have hgodd : (g.re + g.im) % 2 = 1 := by
      rw [← sq_add_sq_mod_two, hgn]
      exact hModd
    obtain ⟨u, u', huu, hus, hprim⟩ := exists_unit_primary g hgodd
    have hαβ : u * g * (u' * γ') = toG c := by
      rw [hγ]
      linear_combination (g * γ') * huu
    have hαn : u * g * star (u * g) = (M : ℤ[i]) := by
      rw [star_mul']
      linear_combination (g * star g) * hus + hg
    have hβprim : Primary (u' * γ') := Primary.of_mul (by rw [hαβ]; exact hc2) hprim
    have hβn : u' * γ' * star (u' * γ') = (N : ℤ[i]) := by
      apply mul_left_cancel₀ hM0
      have h3 : u * g * (u' * γ') * star (u * g * (u' * γ')) = (M : ℤ[i]) * (N : ℤ[i]) := by
        rw [hαβ]
        exact hc1
      rw [star_mul'] at h3
      linear_combination h3 - (u' * γ' * star (u' * γ')) * hαn
    refine ⟨((-(u * g).re, (u * g).im / 2), (-(u' * γ').re, (u' * γ').im / 2)), ?_, ?_⟩
    · rw [mem_coe, mem_product, mem_fib, mem_fib, toG_of_primary hprim, toG_of_primary hβprim]
      exact ⟨⟨hαn, hprim⟩, ⟨hβn, hβprim⟩⟩
    · apply toG_injective
      rw [toG_mulP, toG_of_primary hprim, toG_of_primary hβprim, hαβ]
  · rintro ⟨a, b⟩ _
    rw [toG_mulP, mul_pow]

/-- **Every rung at `i` is multiplicative on coprime norms**:
`2·rungI j (M·N) = rungI j M · rungI j N`. -/
theorem rungI_mul_coprime (j : ℕ) {M N : ℕ} (h : Nat.Coprime M N) :
    2 * rungI j (M * N) = rungI j M * rungI j N := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [zero_mul, rungI_of_mod_four j (N := 0) (by norm_num)]
    ring
  have key : ((2 * rungI j (M * N) : ℤ) : ℤ[i]) = ((rungI j M * rungI j N : ℤ) : ℤ[i]) := by
    rw [Int.cast_mul, Int.cast_mul, rungI_cast, rungI_cast, rungI_cast, Nat.cast_mul,
      cG_mul (by exact_mod_cast hM) (Nat.isCoprime_iff_coprime.mpr h)]
    push_cast
    ring
  have := congrArg Zsqrtd.re key
  rw [Zsqrtd.re_intCast, Zsqrtd.re_intCast] at this
  exact this

end TauTrack.LatticeLadder
