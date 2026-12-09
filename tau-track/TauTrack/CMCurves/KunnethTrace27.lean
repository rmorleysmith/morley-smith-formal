module

public import TauTrack.CMCurves.Modularity27
public import TauTrack.CMCurves.KunnethTrace16
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Frobenius on `H²(E_ρ × E_ρ)` and the form `η(3z)²η(9z)²·Θ_hex(3z)`

For `E_ρ : y² + y = x³` and every prime `p ≠ 3`,

**`2p + a_p(E_ρ)² = 3p + (p/3)·p + c_p(F)`** (`kunnethTrace_curve27`), with

**`F = η(3z)²η(9z)²·Θ_hex(3z)`**, `Θ_hex(x) = Σ_{β ∈ ℤ[ω]} x^{N(β)}` the theta series of the hexagonal
lattice (`thetaHex`, `coeff_thetaHex`).

The left side is the trace of Frobenius on `H²(E_ρ × E_ρ)` (Künneth). On the right: `3p` for the
three Hodge classes defined over `ℚ` (`E × 0`, `0 × E`, the diagonal), `(p/3)·p = χ₋₃(p)·p` for the
fourth (the graph of multiplication by `ω`, defined over `ℚ(ω)`), and the `p`-th coefficient of `F`
for the transcendental part. So the Frobenius traces of the transcendental lattice of `E_ρ × E_ρ` at the
primes are the coefficients of the form of the curve multiplied by the theta series of the lattice of the curve.
The Lean statement is the identity of integers above; the reading on `H²` is Künneth, by hand.

* `eta27HexSeries_eq`: `F = q·A₂(q³)·A₂(q⁹) + 4q⁴·A₁(q³)·A₁(q⁹)`, from `P²φ = A₂` and `P²ψ = 2A₁`
  (`CMCurves/Level27Series.lean`): two theta series of the plane whose weight is a product of two linear
  forms.
* `four_mul_coeff_eta27HexSeries`: **`4c_F(N) = Σ (A² − 27B²)`** over `A² + 27B² = 4N`,
  `A ≡ 2 (mod 3)`. With `α = (A + B√−27)/2 ∈ 1 + 3ℤ[ω]` this is `c_F(N) = Σ α²`: the theta series
  of the same lattice points as for the curve (`two_mul_coeff_eta27Series_hecke`), with the weight
  `α²` in place of `α`.
* `coeff_eta27HexSeries_prime`: `c_F(p) = a² − 2p` for `4p = a² + 27d²`, `a ≡ 2 (mod 3)`, that is
  `π² + π̄²` for `π + π̄ = a`, `ππ̄ = p`; `coeff_eta27HexSeries_of_mod_three`: `c_F(N) = 0` unless
  `N ≡ 1 (mod 3)`.

S54 strand C, stage 6 at level 27 (`docs/batches/S54-progress.md`).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CMCurves

namespace Lattice

/-- The theta series of the hexagonal lattice, `Σ_{β ∈ ℤ[ω]} x^{N(β)} = φ(x)φ(x³) + x·ψ(x)ψ(x³)`:
the two terms are the points `(X + Y√−3)/2` with `X, Y` even and with `X, Y` odd. -/
noncomputable def thetaHex : ℤ⟦X⟧ :=
  phi * expand 3 (by norm_num) phi + X * (psi * expand 3 (by norm_num) psi)

/-- The points `(A, B)` with `A² + 27B² = 4N` and `A ≡ 2 (mod 3)`: the elements
`(A + B√−27)/2` of `1 + 3ℤ[ω]` of norm `N`. -/
def heckeFibre (N : ℤ) : Set (ℤ × ℤ) := {v | v.1 ^ 2 + 27 * v.2 ^ 2 = 4 * N ∧ v.1 % 3 = 2}

theorem heckeFibre_finite (N : ℤ) : (heckeFibre N).Finite := by
  refine ((Set.finite_Icc (-(4 * N)) (4 * N)).prod (Set.finite_Icc (-(4 * N)) (4 * N))).subset ?_
  rintro ⟨A, B⟩ hv
  simp only [heckeFibre, Set.mem_ofPred_eq] at hv
  obtain ⟨hv, -⟩ := hv
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
      sq_nonneg A, sq_nonneg B]

/-- In `A² + 27B² = 4N`, `A` and `B` have the same parity. -/
theorem parity_of_norm {A B N : ℤ} (h : A ^ 2 + 27 * B ^ 2 = 4 * N) : (A - B) % 2 = 0 := by
  rcases Int.even_or_odd' A with ⟨a, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' B with ⟨b, rfl | rfl⟩
  · omega
  · exfalso
    have : (4 : ℤ) ∣ 27 := ⟨N - a ^ 2 - 27 * b ^ 2 - 27 * b, by linarith⟩
    norm_num at this
  · exfalso
    have : (4 : ℤ) ∣ 1 := ⟨N - a ^ 2 - a - 27 * b ^ 2, by linarith⟩
    norm_num at this
  · omega

/-- The same for `X² + 3Y² = 4N`. -/
theorem parity_of_norm_three {X Y N : ℤ} (h : X ^ 2 + 3 * Y ^ 2 = 4 * N) : (X - Y) % 2 = 0 := by
  rcases Int.even_or_odd' X with ⟨a, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' Y with ⟨b, rfl | rfl⟩
  · omega
  · exfalso
    have : (4 : ℤ) ∣ 3 := ⟨N - a ^ 2 - 3 * b ^ 2 - 3 * b, by linarith⟩
    norm_num at this
  · exfalso
    have : (4 : ℤ) ∣ 1 := ⟨N - a ^ 2 - a - 3 * b ^ 2, by linarith⟩
    norm_num at this
  · omega

/-- **`thetaHex` counts the points of the hexagonal lattice**: its `N`-th coefficient is the number
of `(X, Y)` with `X² + 3Y² = 4N`, the elements `(X + Y√−3)/2` of `ℤ[ω]` of norm `N`. -/
theorem coeff_thetaHex (N : ℕ) :
    coeff N thetaHex = ∑ᶠ v ∈ {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * N}, (1 : ℤ) := by
  have h3s : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  have h3o : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  set K := {v : ℤ × ℤ | v.1 ^ 2 + 3 * v.2 ^ 2 = 4 * (N : ℤ)} with hK
  have hKf : K.Finite := by
    refine ((Set.finite_Icc (-(4 * (N : ℤ))) (4 * N)).prod
      (Set.finite_Icc (-(4 * (N : ℤ))) (4 * N))).subset ?_
    rintro ⟨A, B⟩ hv
    simp only [hK, Set.mem_ofPred_eq] at hv
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg (B - 1), sq_nonneg (B + 1),
        sq_nonneg A, sq_nonneg B]
  rw [thetaHex, phi, psi, expand_ser 3 (by norm_num) _ _ sq_nonneg',
    expand_ser 3 (by norm_num) _ _ ob_nonneg,
    ser_mul _ _ _ _ sq_nonneg' h3s finFib_sq (finFib_mul 3 (by norm_num) finFib_sq),
    ser_mul _ _ _ _ ob_nonneg h3o finFib_ob (finFib_mul 3 (by norm_num) finFib_ob),
    ← pow_one (X : ℤ⟦X⟧), X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (ob_nonneg _) (h3o _)),
    map_add, coeff_ser, coeff_ser]
  simp only [mul_one, Nat.cast_ofNat, Nat.cast_one]
  have s := finsum_mem_split2 hKf (fun v ↦ v.1) (fun _ ↦ (1 : ℤ))
  beta_reduce at s
  rw [s]
  congr 1
  · refine finsum_mem_bij (fun v ↦ (2 * v.1, 2 * v.2)) (fun v ↦ (v.1 / 2, v.2 / 2)) ?_ ?_ ?_ ?_
      fun _ _ ↦ rfl
    · rintro ⟨t, s⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold sq at hv
      exact ⟨by linarith, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨t, rfl⟩ : ∃ t, A = 2 * t := ⟨A / 2, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, B = 2 * s := ⟨B / 2, by omega⟩
      rw [show 2 * t / 2 = t by omega, show 2 * s / 2 = s by omega]
      unfold sq
      linarith
    · rintro ⟨t, s⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      simp only [Prod.mk.injEq]; omega
  · refine finsum_mem_bij (fun v ↦ (2 * v.1 + 1, 2 * v.2 + 1))
      (fun v ↦ ((v.1 - 1) / 2, (v.2 - 1) / 2)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨u, w⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold ob at hv
      exact ⟨by linarith, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      obtain ⟨u, rfl⟩ : ∃ u, A = 2 * u + 1 := ⟨(A - 1) / 2, by omega⟩
      obtain ⟨w, rfl⟩ : ∃ w, B = 2 * w + 1 := ⟨(B - 1) / 2, by omega⟩
      rw [show (2 * u + 1 - 1) / 2 = u by omega, show (2 * w + 1 - 1) / 2 = w by omega]
      unfold ob
      linarith
    · rintro ⟨u, w⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [hK, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨hv, h2⟩ := hv
      have hp := parity_of_norm_three hv
      simp only [Prod.mk.injEq]; omega

end Lattice

open TauTrack.CMCurves.Lattice

/-- The integer power series of `η(3z)²η(9z)²·Θ_hex(3z)`, of weight 3. -/
noncomputable def eta27HexSeries : ℤ⟦X⟧ := eta27Series * expand 3 (by norm_num) thetaHex

local notation "P" => pentagonalSeries ℤ

/-- **`F = q·A₂(q³)·A₂(q⁹) + 4q⁴·A₁(q³)·A₁(q⁹)`.** -/
theorem eta27HexSeries_eq :
    eta27HexSeries = X ^ 1 * (expand 3 (by norm_num) A2 * expand 9 (by norm_num) A2) +
      C 4 * (X ^ 4 * (expand 3 (by norm_num) A1 * expand 9 (by norm_num) A1)) := by
  have e9 : ∀ f : ℤ⟦X⟧, expand 3 (by norm_num) (expand 3 (by norm_num) f) =
      expand 9 (by norm_num) f := fun f ↦ (expand_mul 3 (by norm_num) 3 (by norm_num) f).symm
  have a3 : expand 3 (by norm_num) A2 =
      (expand 3 (by norm_num) P) ^ 2 * expand 3 (by norm_num) phi := by
    rw [← pent_sq_mul_phi, map_mul, map_pow]
  have a9 : expand 9 (by norm_num) A2 =
      (expand 9 (by norm_num) P) ^ 2 * expand 9 (by norm_num) phi := by
    rw [← pent_sq_mul_phi, map_mul, map_pow]
  have b3 : C 2 * expand 3 (by norm_num) A1 =
      (expand 3 (by norm_num) P) ^ 2 * expand 3 (by norm_num) psi := by
    rw [← map_pow, ← map_mul, pent_sq_mul_psi, map_mul, expand_C]
  have b9 : C 2 * expand 9 (by norm_num) A1 =
      (expand 9 (by norm_num) P) ^ 2 * expand 9 (by norm_num) psi := by
    rw [← map_pow, ← map_mul, pent_sq_mul_psi, map_mul, expand_C]
  have c4 : (C 4 : ℤ⟦X⟧) = C 2 * C 2 := by rw [← map_mul]; norm_num
  rw [eta27HexSeries, eta27Series, thetaHex, map_add, map_mul, map_mul, map_mul, expand_X, e9, e9,
    a3, a9, c4]
  linear_combination (-(X ^ 4 : ℤ⟦X⟧)) * (C 2 * expand 9 (by norm_num) A1 * b3 +
    (expand 3 (by norm_num) P) ^ 2 * expand 3 (by norm_num) psi * b9)

/-- **`η(3z)²η(9z)²·Θ_hex(3z) = Σ_{α ≡ 1 (mod 3)} α²·q^{N(α)}`**, in coordinates:
`4c_F(N) = Σ (A² − 27B²)` over `A² + 27B² = 4N`, `A ≡ 2 (mod 3)`. -/
theorem four_mul_coeff_eta27HexSeries (N : ℕ) :
    4 * coeff N eta27HexSeries = ∑ᶠ v ∈ heckeFibre N, (v.1 ^ 2 - 27 * v.2 ^ 2) := by
  have h3 : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * a2e v := fun v ↦ mul_nonneg (by norm_num) (a2e_nonneg v)
  have h9 : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * a2e v := fun v ↦ mul_nonneg (by norm_num) (a2e_nonneg v)
  have k3 : ∀ v, 0 ≤ ((3 : ℕ) : ℤ) * a1e v := fun v ↦ mul_nonneg (by norm_num) (a1e_nonneg v)
  have k9 : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * a1e v := fun v ↦ mul_nonneg (by norm_num) (a1e_nonneg v)
  have hHf := heckeFibre_finite N
  -- the mixed term cancels under `B ↦ −B`
  have hAB : ∑ᶠ v ∈ heckeFibre N, v.1 * v.2 = 0 := by
    refine finsum_mem_involution hHf (fun v ↦ (v.1, -v.2)) ?_ ?_ ?_
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linarith [hv.1], hv.2⟩
    · rintro ⟨A, B⟩ _
      simp
    · rintro ⟨A, B⟩ _
      simp
  have hsum : ∑ᶠ v ∈ heckeFibre N, (v.1 ^ 2 - 27 * v.2 ^ 2) =
      ∑ᶠ v ∈ heckeFibre N, (v.1 + 9 * v.2) * (v.1 - 3 * v.2) := by
    have : ∑ᶠ v ∈ heckeFibre N, (v.1 + 9 * v.2) * (v.1 - 3 * v.2) =
        ∑ᶠ v ∈ heckeFibre N, ((v.1 ^ 2 - 27 * v.2 ^ 2) + 6 * (v.1 * v.2)) :=
      finsum_mem_congr rfl fun v _ ↦ by ring
    rw [this, finsum_mem_add_distrib hHf, ← mul_finsum_mem, hAB, mul_zero, add_zero]
  rw [hsum, eta27HexSeries_eq, A1, A2, expand_ser 3 (by norm_num) _ _ a2e_nonneg,
    expand_ser 9 (by norm_num) _ _ a2e_nonneg, expand_ser 3 (by norm_num) _ _ a1e_nonneg,
    expand_ser 9 (by norm_num) _ _ a1e_nonneg,
    ser_mul _ _ _ _ h3 h9 (finFib_mul 3 (by norm_num) finFib_a2e)
      (finFib_mul 9 (by norm_num) finFib_a2e),
    ser_mul _ _ _ _ k3 k9 (finFib_mul 3 (by norm_num) finFib_a1e)
      (finFib_mul 9 (by norm_num) finFib_a1e),
    X_pow_mul_ser 1 _ _ (fun v ↦ add_nonneg (h3 _) (h9 _)),
    X_pow_mul_ser 4 _ _ (fun v ↦ add_nonneg (k3 _) (k9 _)),
    map_add, coeff_C_mul, coeff_ser, coeff_ser]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have s := finsum_mem_split2 hHf (fun v ↦ (v.1 - 3 * v.2) / 2)
    (fun v ↦ (v.1 + 9 * v.2) * (v.1 - 3 * v.2))
  beta_reduce at s
  have b1 : ∑ᶠ v ∈ heckeFibre N ∩ {v | (v.1 - 3 * v.2) / 2 % 2 = 1},
      (v.1 + 9 * v.2) * (v.1 - 3 * v.2) =
      4 * ∑ᶠ v ∈ {v : ℤ × ℤ | 1 + (3 * a2e v.1 + 9 * a2e v.2) = N},
        (6 * v.1 + 1) * (6 * v.2 + 1) := by
    rw [mul_finsum_mem]
    symm
    refine finsum_mem_bij (fun v ↦ (3 * v.1 + 9 * v.2 + 2, v.1 - v.2))
      (fun v ↦ (v.2 + (v.1 - 2 - 3 * v.2) / 12, (v.1 - 2 - 3 * v.2) / 12)) ?_ ?_ ?_ ?_
      fun v _ ↦ by simp only; ring
    · rintro ⟨m, n⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold a2e at hv
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨n, hn⟩ : ∃ n, A - 2 - 3 * B = 12 * n := ⟨(A - 2 - 3 * B) / 12, by omega⟩
      rw [show (A - 2 - 3 * B) / 12 = n by omega]
      obtain rfl : A = 12 * n + 2 + 3 * B := by omega
      unfold a2e
      linarith
    · rintro ⟨m, n⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      simp only [Prod.mk.injEq]; omega
  have b0 : ∑ᶠ v ∈ heckeFibre N ∩ {v | (v.1 - 3 * v.2) / 2 % 2 = 0},
      (v.1 + 9 * v.2) * (v.1 - 3 * v.2) =
      4 * (4 * ∑ᶠ v ∈ {v : ℤ × ℤ | 4 + (3 * a1e v.1 + 9 * a1e v.2) = N},
        (3 * v.1 + 1) * (3 * v.2 + 1)) := by
    rw [mul_finsum_mem, mul_finsum_mem]
    symm
    refine finsum_mem_bij (fun v ↦ (-3 * v.1 - 9 * v.2 - 4, v.2 - v.1))
      (fun v ↦ ((3 * v.2 - v.1 - 4) / 12 - v.2, (3 * v.2 - v.1 - 4) / 12)) ?_ ?_ ?_ ?_
      fun v _ ↦ by simp only; ring
    · rintro ⟨m, n⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      unfold a1e at hv
      exact ⟨⟨by linarith, by omega⟩, by omega⟩
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      obtain ⟨n, hn⟩ : ∃ n, 3 * B - A - 4 = 12 * n := ⟨(3 * B - A - 4) / 12, by omega⟩
      rw [show (3 * B - A - 4) / 12 = n by omega]
      obtain rfl : A = 3 * B - 4 - 12 * n := by omega
      unfold a1e
      linarith
    · rintro ⟨m, n⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨A, B⟩ hv
      simp only [heckeFibre, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      obtain ⟨⟨hv, h3'⟩, h2⟩ := hv
      have hp := parity_of_norm hv
      simp only [Prod.mk.injEq]; omega
  rw [s, b0, b1]
  ring

/-- The fibre at a prime: the two points `(a, ±d)`. -/
theorem heckeFibre_prime {p : ℕ} (hp : p.Prime) {a d : ℤ} (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2)
    (ha : (3 : ℤ) ∣ a - 2) : heckeFibre p = {(a, d), (a, -d)} ∧ d ≠ 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
    · exact hpz.not_isSquare ⟨k, by linarith⟩
    · have : (4 : ℤ) ∣ 1 := ⟨p - k ^ 2 - k, by linarith⟩
      norm_num at this
  refine ⟨?_, hd0⟩
  ext ⟨A, B⟩
  simp only [heckeFibre, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hv, h3⟩
    have hA : A = a := gauss27_unique hp hv.symm h ⟨(A - 2) / 3, by omega⟩ ha
    rw [hA] at hv
    have hB : B ^ 2 = d ^ 2 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hB with hB | hB
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr ⟨hA, hB⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by linarith, by omega⟩
    · exact ⟨by linarith, by omega⟩

/-- **`c_F(p) = a² − 2p`** for a prime `p` with `4p = a² + 27d²`, `a ≡ 2 (mod 3)`. -/
theorem coeff_eta27HexSeries_prime {p : ℕ} (hp : p.Prime) {a d : ℤ}
    (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2) (ha : (3 : ℤ) ∣ a - 2) :
    coeff p eta27HexSeries = a ^ 2 - 2 * p := by
  have h1 := four_mul_coeff_eta27HexSeries p
  obtain ⟨hH, hd0⟩ := heckeFibre_prime hp h ha
  rw [hH, finsum_mem_pair (by intro h; rw [Prod.mk.injEq] at h; omega)] at h1
  simp only at h1
  linarith

/-- `c_F(N) = 0` unless `N ≡ 1 (mod 3)`. -/
theorem coeff_eta27HexSeries_of_mod_three {N : ℕ} (hN : N % 3 ≠ 1) :
    coeff N eta27HexSeries = 0 := by
  have h1 := four_mul_coeff_eta27HexSeries N
  have hE : heckeFibre N = ∅ := by
    ext ⟨A, B⟩
    simp only [heckeFibre, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hv, h3⟩
    obtain ⟨k, rfl⟩ : ∃ k, A = 3 * k + 2 := ⟨A / 3, by omega⟩
    have : 4 * (N : ℤ) = 3 * (3 * k ^ 2 + 4 * k + 9 * B ^ 2 + 1) + 1 := by linarith
    omega
  rw [hE, finsum_mem_empty] at h1
  omega

/-- **Frobenius on `H²(E_ρ × E_ρ)`.** For every prime `p ≠ 3`:
`2p + a_p² = 3p + (p/3)·p + c_p(η(3z)²η(9z)²·Θ_hex(3z))`. -/
theorem kunnethTrace_curve27 (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) :
    2 * (p : ℤ) + (curve27 (ZMod p)).frobeniusTrace ^ 2 =
      3 * (p : ℤ) + legendreSym 3 p * p + coeff p eta27HexSeries := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h30 : p % 3 ≠ 0 := by
    intro h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
  have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 ((p : ℤ) % (3 : ℕ)) := legendreSym.mod 3 _
  by_cases h : 3 ∣ p - 1
  · obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [hcard]; exact h)
    rw [hcard] at hd
    have h1 : (p : ℤ) % (3 : ℕ) = 1 := by have := hp.out.two_le; omega
    rw [coeff_eta27HexSeries_prime hp.out hd ha, hmod, h1, legendreSym.at_one]
    ring
  · have h2 : (p : ℤ) % (3 : ℕ) = 2 := by have := hp.out.two_le; omega
    have hl : legendreSym 3 2 = -1 := by decide
    rw [frobeniusTrace_curve27_of_not_dvd (by rw [hcard]; exact h),
      coeff_eta27HexSeries_of_mod_three (by have := hp.out.two_le; omega), hmod, h2, hl]
    ring

/-- **The same shape at `i`**: `η(4z)⁶ = η(4z)²η(8z)²·θ(4z)²`, with `θ(x)² = Σ (−1)^{m+n} x^{m²+n²}`
the signed theta series of `ℤ[i]` (Gauss's identity `P² = P(x²)·θ`, `pent_sq_eq`). At both tori the
weight-3 form of the transcendental lattice of `E × E` is the form of the curve multiplied by a
theta series of the lattice of the curve. -/
theorem eta16Series_eq_eta32Series_mul :
    eta16Series = eta32Series * (expand 4 (by norm_num) thetaSigned) ^ 2 := by
  have h8 : expand 4 (by norm_num) (expand 2 two_ne_zero (pentagonalSeries ℤ)) =
      expand 8 (by norm_num) (pentagonalSeries ℤ) :=
    (expand_mul 4 (by norm_num) 2 two_ne_zero (pentagonalSeries ℤ)).symm
  have h := congrArg (expand 4 (by norm_num)) pent_sq_eq
  rw [map_pow, map_mul, h8] at h
  rw [eta16Series, eta32Series]
  linear_combination (X * (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 2 *
    ((expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 2 +
      expand 8 (by norm_num) (pentagonalSeries ℤ) * expand 4 (by norm_num) thetaSigned)) * h

end TauTrack.CMCurves
