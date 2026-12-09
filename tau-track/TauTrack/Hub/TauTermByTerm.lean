module

public import TauTrack.Hub.HurwitzGeneral
public import TauTrack.Hub.TauFromCurves
public import TauCeti.NumberTheory.QuadraticOrder.Field
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# Hub: `τ(p)` term by term

Write each discriminant in the Eichler–Selberg sum as `4p − t² = n₀ c²` with `−n₀` fundamental.
Then

`−2τ(p) − 2 = Σ_{t² < 4p} H(n₀) · ((μχ_{−n₀}) ⋆ σ₁)(c) · P₁₂(t, p)`   (`ramanujanTau_term_by_term`),

where `H(n₀) = 2h(−n₀)/w(−n₀) = L(0, χ_{−n₀})` and `(μχ) ⋆ σ₁` is the Dirichlet series
`ζ(s)ζ(s − 1)/L(s, χ)`. So every term of `τ(p)` is an `L`-value at `s = 0`, times a Bell coefficient
of the conductor tower, times a Chebyshev weight.

* `hurwitz_eq_hurwitz_mul_cohenAF`: `H(n₀f²) = H(n₀)·((μχ_{−n₀}) ⋆ σ₁)(f)` for every fundamental
  `−n₀ < 0` and every `f ≥ 1`. The statement has no field in it. The proof uses TauCeti's model
  `ℚ(√−n₀)`, whose discriminant is `−n₀` exactly when `−n₀` is fundamental
  (`QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr`), and `hurwitz_eq_cohenAF_of_imagQuadratic`.
* `exists_fundamental_decomposition`: the decompositions `4p − t² = n₀(t)c(t)²` exist
  (TauCeti's `Int.exists_isFundamentalDiscr_eq_sq_mul`). So the hypotheses of the main theorem can
  be met.

Credits: Eichler and Selberg for the trace formula, in TauCeti's Popa–Zagier form; Hurwitz and
Kronecker; Cox 7.24 in TauCeti; Cohen (1975); Dirichlet for `h = (w/2)·L(0, χ)`.
-/

@[expose] public section

open ArithmeticFunction TauCeti TauCeti.Multiquadratic

namespace TauTrack.Hub

/-- `cohenAF` at a fundamental discriminant depends only on the discriminant. -/
theorem cohenAF_fundamental_congr {D D' : ℤ} (h : D = D') (hD : Int.IsFundamentalDiscr D)
    (hD' : Int.IsFundamentalDiscr D') (f : ℕ) :
    cohenAF (fundamentalDiscriminantCharCast ℂ D hD) f =
      cohenAF (fundamentalDiscriminantCharCast ℂ D' hD') f := by
  subst h; rfl

theorem cohenAF_one {N : ℕ} (χ : DirichletCharacter ℂ N) : cohenAF χ 1 = 1 := by
  have := cohenAF_prime_pow χ Nat.prime_two 0
  simpa [Siegel.sigP] using this

/-- **`H(n₀f²) = H(n₀)·((μχ_{−n₀}) ⋆ σ₁)(f)`** for every fundamental discriminant `−n₀ < 0`. -/
theorem hurwitz_eq_hurwitz_mul_cohenAF {n₀ : ℕ} (hD : Int.IsFundamentalDiscr (-(n₀ : ℤ)))
    (f : ℕ) [NeZero f] :
    (hurwitzClassNumber (n₀ * f ^ 2) : ℂ) =
      hurwitzClassNumber n₀ * cohenAF (fundamentalDiscriminantCharCast ℂ (-(n₀ : ℤ)) hD) f := by
  have hn0 : n₀ ≠ 0 := by have := hD.ne_zero; omega
  haveI : NeZero n₀ := ⟨hn0⟩
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ ((-(n₀ : ℤ) : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  haveI : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ ((-(n₀ : ℤ) : ℤ) : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by
      have : (0 : ℚ) < n₀ := by exact_mod_cast Nat.pos_of_ne_zero hn0
      push_cast; linarith)
  have hdisc : NumberField.discr (QuadraticAlgebra ℚ ((-(n₀ : ℤ) : ℤ) : ℚ) 0) = -(n₀ : ℤ) :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD
  have hf := hurwitz_eq_cohenAF_of_imagQuadratic hK hdisc f
  have h1 := hurwitz_eq_cohenAF_of_imagQuadratic hK hdisc 1
  rw [cohenAF_one, mul_one, one_pow, mul_one] at h1
  rw [hf, h1]
  congr 1
  exact cohenAF_fundamental_congr hdisc _ _ f

/-- `4p` is not a square for a prime `p`. -/
theorem sq_ne_four_mul_prime {p : ℕ} (hp : p.Prime) (t : ℤ) : t ^ 2 ≠ 4 * (p : ℤ) := by
  intro h
  have h2 : (2 : ℤ) ∣ t := by
    have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * p, by rw [h]; ring⟩
    exact Int.Prime.dvd_pow' (by norm_num) this
  obtain ⟨s, rfl⟩ := h2
  have hs : (s.natAbs) * s.natAbs = p := by
    have : s ^ 2 = p := by nlinarith
    zify; rw [← this]; ring_nf; simp [sq_abs]
  rcases hp.eq_one_or_self_of_dvd s.natAbs ⟨s.natAbs, hs.symm⟩ with h1 | h1
  · rw [h1] at hs; exact hp.one_lt.ne' (by omega)
  · rw [h1] at hs
    have := hp.two_le
    nlinarith

/-- **The decompositions exist**: for a prime `p` there are `n₀, c : ℤ → ℕ` with `−n₀(t)`
fundamental for every `t` and `4p − t² = n₀(t)c(t)²` whenever `t² < 4p`. -/
theorem exists_fundamental_decomposition (p : ℕ) :
    ∃ n₀ c : ℤ → ℕ, (∀ t, Int.IsFundamentalDiscr (-(n₀ t : ℤ))) ∧
      ∀ t, t ^ 2 < 4 * (p : ℤ) → 4 * (p : ℤ) - t ^ 2 = n₀ t * (c t : ℤ) ^ 2 := by
  have h3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) := by decide +kernel
  have key : ∀ t : ℤ, ∃ m c : ℕ, Int.IsFundamentalDiscr (-(m : ℤ)) ∧
      (t ^ 2 < 4 * (p : ℤ) → 4 * (p : ℤ) - t ^ 2 = m * (c : ℤ) ^ 2) := by
    intro t
    by_cases ht : t ^ 2 < 4 * (p : ℤ)
    · have hmod : (t ^ 2 - 4 * (p : ℤ)) % 4 = 0 ∨ (t ^ 2 - 4 * (p : ℤ)) % 4 = 1 := by
        rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left
          have : (k + k) ^ 2 - 4 * (p : ℤ) = 4 * (k ^ 2 - p) := by ring
          omega
        · right
          have : (2 * k + 1) ^ 2 - 4 * (p : ℤ) = 4 * (k ^ 2 + k - p) + 1 := by ring
          omega
      obtain ⟨f, D₀, hD₀, hdec⟩ := Int.exists_isFundamentalDiscr_eq_sq_mul hmod (by omega)
      have hneg : D₀ < 0 := by
        rcases lt_trichotomy D₀ 0 with h | h | h
        · exact h
        · exact absurd h hD₀.ne_zero
        · nlinarith [sq_nonneg (f : ℤ)]
      refine ⟨(-D₀).toNat, f, ?_, fun _ ↦ ?_⟩
      · rwa [Int.toNat_of_nonneg (by omega), neg_neg]
      · rw [Int.toNat_of_nonneg (by omega)]; linarith
    · exact ⟨3, 0, h3, fun h ↦ absurd h ht⟩
  choose n₀ c hfund hdec using key
  exact ⟨n₀, c, hfund, hdec⟩

/-- **`τ(p)` term by term.** For a prime `p`, and decompositions `4p − t² = n₀(t)c(t)²` with
`−n₀(t)` fundamental,
`Σ_{t² ≤ 4p} H(n₀(t)) · ((μχ_{−n₀(t)}) ⋆ σ₁)(c(t)) · P₁₂(t, p) = −2τ(p) − 2`. -/
theorem ramanujanTau_term_by_term {p : ℕ} (hp : p.Prime) (n₀ c : ℤ → ℕ)
    (hfund : ∀ t, Int.IsFundamentalDiscr (-(n₀ t : ℤ)))
    (hdec : ∀ t, t ^ 2 < 4 * (p : ℤ) → 4 * (p : ℤ) - t ^ 2 = n₀ t * (c t : ℤ) ^ 2) :
    (∑ t ∈ (Finset.Icc (-4 * (p : ℤ)) (4 * p)).filter (fun t ↦ t ^ 2 ≤ 4 * (p : ℤ)),
        (hurwitzClassNumber (n₀ t) : ℂ) *
          cohenAF (fundamentalDiscriminantCharCast ℂ (-(n₀ t : ℤ)) (hfund t)) (c t) *
          (Polynomial.dickson 2 (p : ℂ) 10).eval (t : ℂ)) = -2 * (ramanujanTau p : ℂ) - 2 := by
  rw [← ramanujanTau_prime_classNumber_sum hp]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hle := (Finset.mem_filter.mp ht).2
  have hlt : t ^ 2 < 4 * (p : ℤ) := lt_of_le_of_ne hle (sq_ne_four_mul_prime hp t)
  have hd := hdec t hlt
  have hc : c t ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
    omega
  haveI : NeZero (c t) := ⟨hc⟩
  have hnat : (4 * (p : ℤ) - t ^ 2).toNat = n₀ t * c t ^ 2 := by
    rw [hd]; exact_mod_cast Int.toNat_natCast _
  rw [hnat, hurwitz_eq_hurwitz_mul_cohenAF (hfund t)]

end TauTrack.Hub
