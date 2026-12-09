module

public import TauTrack.Zeta12.GaloisRho
public import TauTrack.CMCurves.Gauss32
public import TauTrack.CMCurves.Gauss27

/-!
# `E_i × E_ρ`: two classes, and the `χ₁₂` row

ZETA12 task 2. The two CM curves `E_i : y² = x³ − x` (32a) and `E_ρ : y² + y = x³` (27a3) have
complex multiplication by different fields, so they are not isogenous and `Hom(E_i, E_ρ) = 0`.

## The classes

* `mem_NSiRho`: **the Hodge classes of `E_i × E_ρ` are `x₁₂ = x₁₄ = x₂₃ = x₃₄ = 0`**, spanned by
  `E × 0` and `0 × E` (`finrank_NSiRho = 2`). The proof is that `1, i, ρ, iρ` are linearly
  independent over `ℚ` (`int_lin_indep_i_rho`), which comes down to the irrationality of `√3`.
  Both classes are curves defined over `ℚ`, so Frobenius fixes them and the invariant rank is `2`
  over each of the four fields of the `ℚ(ζ₁₂)` table.

## The transcendental part

On `H¹(E_i) ⊗ H¹(E_ρ)`, Frobenius at `p ∤ 6` is modelled by the reversed characteristic
polynomial `mixedTensorCharPoly a b p = ∏ (1 − αᵢβⱼX)` (`mixedTensorCharPoly_eq_prod`: the
definition is the tensor product of the two `H¹` factors), where `a = a_p(E_i)` and `b = a_p(E_ρ)`.
Its trace is `ab`, so the trace of the Künneth model `h2Mixed` of `H²(E_i × E_ρ)` is `2p + ab`
(`coeff_one_h2Mixed`).

* `mixedTensorCharPoly_self`: when `a = b` it is S41's `tensorCharPoly`, the `E × E` case.
* `eval_inv_mixedTensorCharPoly`: **`det(1 − p⁻¹·Frob) = (a − b)²/p`**, so `p` is an eigenvalue of
  Frobenius exactly when `a = b`, that is when the reductions are isogenous over `𝔽_p` (Tate's
  isogeny theorem). Likewise `−p` is an eigenvalue exactly when `a = −b`.
* `trace_mul_eq_zero`: **`a_p(E_i)·a_p(E_ρ) = 0` unless `p ≡ 1 (mod 12)`.** The trace of the
  transcendental part lives on the primes that split completely in `ℚ(ζ₁₂)`.
* `sq_trace_eq_iff`: **`a_p(E_i)² = a_p(E_ρ)²` iff `p ≡ 11 (mod 12)`**, for every prime `p ≥ 5`.
  At `p ≡ 1` this uses `16k² ≠ 27d²` (from `p = m² + 4k²` and `4p = a² + 27d²`). At `p ≡ 5, 7`
  exactly one trace vanishes.
* `mixedTensorCharPoly_eleven`: at `p ≡ 11 (mod 12)` the factor is `(1 − pX)²(1 + pX)²`.
* `no_eigenvalue_pm_p_off_chi12`: off `p ≡ 11` neither `p` nor `−p` is an eigenvalue, so there is no
  Tate class of `H¹ ⊗ H¹` over `𝔽_p` or `𝔽_{p²}` (larger extensions, eigenvalue `ζp` with `ζ` a
  higher root of unity, are not covered).

So the `χ₁₂` row (`p ≡ 11`, where `χ₋₄ = χ₋₃ = −1`) is exactly where the two reductions become
isogenous, both supersingular, and `H¹ ⊗ H¹` gains two Frobenius-fixed classes over `𝔽_p`. Their
traces cancel (`p + p − p − p = 0`), and at the primes `p ≡ 1` that also split in `ℚ(√3)` there is
no eigenvalue `±p` at all. No class on the `χ₁₂` row lifts: the invariant rank over `ℚ(√3)` stays `2`.
-/

@[expose] public section

open Polynomial

namespace TauTrack.Zeta12

open TauTrack.TatePoles TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeLadder TauTrack.HodgeStructures TauTrack.CyclesOnTori TauTrack.HodgeOnPowers TauTrack.GaussianSurface
  TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Complex Sum

/-! ### `1, i, ρ, iρ` are independent -/

/-- `x² = 3y²` in integers forces `y = 0`: `√3` is irrational. -/
theorem eq_zero_of_sq_eq_three_mul_sq {x y : ℤ} (h : x ^ 2 = 3 * y ^ 2) : y = 0 := by
  by_contra hy
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  apply hirr
  refine ⟨|(x : ℚ) / y|, ?_⟩
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have h3 : (3 : ℝ) = |(x : ℝ) / y| ^ 2 := by
    rw [sq_abs, div_pow, eq_div_iff (pow_ne_zero 2 hy')]
    exact_mod_cast h.symm
  rw [h3, Real.sqrt_sq (abs_nonneg _)]
  push_cast
  rfl

/-- **`u + vi + wρ + ziρ = 0` with integer coefficients forces `u = v = w = z = 0`.** -/
theorem int_lin_indep_i_rho {u v w z : ℤ}
    (h : (u : ℂ) + v * I + w * rho + z * (I * rho) = 0) : u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [rho] at hre him
  set s := Real.sqrt 3 with hs
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- `u − w/2 − z s/2 = 0` and `v + w s/2 − z/2 = 0`
  have e1 : (2 * u - w : ℝ) = z * s := by linarith
  have e2 : (2 * v - z : ℝ) = -(w * s) := by linarith
  have h1 : (2 * u - w) ^ 2 = 3 * z ^ 2 := by
    have : ((2 * u - w : ℤ) : ℝ) ^ 2 = 3 * ((z : ℤ) : ℝ) ^ 2 := by
      push_cast; rw [e1, mul_pow, hs2]; ring
    exact_mod_cast this
  have h2 : (2 * v - z) ^ 2 = 3 * w ^ 2 := by
    have : ((2 * v - z : ℤ) : ℝ) ^ 2 = 3 * ((w : ℤ) : ℝ) ^ 2 := by
      push_cast; rw [e2, neg_sq, mul_pow, hs2]; ring
    exact_mod_cast this
  have hz := eq_zero_of_sq_eq_three_mul_sq h1
  have hw := eq_zero_of_sq_eq_three_mul_sq h2
  subst hz hw
  simp at h1 h2
  omega

/-! ### The Hodge classes of `E_i × E_ρ` -/

theorem I_im_ne_zero : I.im ≠ 0 := by simp

/-- `NS(E_i × E_ρ)`. -/
noncomputable abbrev NSiRho : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  hodgeClasses (hodgeProd I rho I_im_ne_zero rho_im_ne_zero) 1

/-- **`x ∈ NS(E_i × E_ρ)` iff `x₁₂ = x₁₄ = x₂₃ = x₃₄ = 0`.** -/
theorem mem_NSiRho (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ NSiRho ↔ x (inl 0) = 0 ∧ x (inl 2) = 0 ∧ x (inr 0) = 0 ∧ x (inr 2) = 0 := by
  rw [mem_hodgeClasses_prod]
  have key : I * rho * (x (inl 0) : ℂ) - I * x (inl 2) + rho * x (inr 2) + x (inr 0) =
      ((x (inr 0) : ℤ) : ℂ) + ((-x (inl 2) : ℤ) : ℂ) * I + ((x (inr 2) : ℤ) : ℂ) * rho +
        ((x (inl 0) : ℤ) : ℂ) * (I * rho) := by
    push_cast
    ring
  rw [key]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := int_lin_indep_i_rho h
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    simp

/-- The coordinates `(x₁₃, x₂₄)`. -/
noncomputable def nsiRhoEquiv : NSiRho ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.1 (inl 1), x.1 (inr 1)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun w := ⟨Sum.elim ![0, w 0, 0] ![0, w 1, 0], (mem_NSiRho _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2, h3, h4⟩ := (mem_NSiRho x.1).mp x.2
    apply Subtype.ext
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [h1, h2, h3, h4]
  right_inv w := by ext i; fin_cases i <;> rfl

/-- **`NS(E_i × E_ρ)` has rank `2`**: `Hom(E_i, E_ρ) = 0`. -/
theorem finrank_NSiRho : Module.finrank ℤ NSiRho = 2 := by
  rw [nsiRhoEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The two classes are `E × 0` and `0 × E`. -/
theorem NSiRho_eq_span : NSiRho = Submodule.span ℤ {classEx0, class0xE} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := (mem_NSiRho x).mp hx
    have hx' : x = x (inl 1) • classEx0 + x (inr 1) • class0xE := by
      rw [classEx0_eq, class0xE_eq]
      funext i
      rcases i with j | j <;> fin_cases j <;> simp [h1, h2, h3, h4]
    rw [hx']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_NSiRho]
    · rw [classEx0_eq]; simp
    · rw [class0xE_eq]; simp

/-! ### Frobenius on `H¹(E) ⊗ H¹(E')` -/

section Tensor

variable {R : Type*} [CommRing R]

/-- **`det(1 − X·Frob | H¹(E) ⊗ H¹(E'))`** for two curves with traces `a`, `b` and the same
determinant `d`: `1 − abX + (d(a² + b²) − 2d²)X² − abd²X³ + d⁴X⁴`. -/
noncomputable def mixedTensorCharPoly (a b d : R) : R[X] :=
  1 - C (a * b) * X + C (d * (a ^ 2 + b ^ 2) - 2 * d ^ 2) * X ^ 2 - C (a * b * d ^ 2) * X ^ 3 +
    C (d ^ 4) * X ^ 4

/-- **The roots are the products `αᵢβⱼ`.** -/
theorem mixedTensorCharPoly_eq_prod (α₁ α₂ β₁ β₂ : R) (h : α₁ * α₂ = β₁ * β₂) :
    mixedTensorCharPoly (α₁ + α₂) (β₁ + β₂) (α₁ * α₂) =
      (1 - C (α₁ * β₁) * X) * (1 - C (α₁ * β₂) * X) * (1 - C (α₂ * β₁) * X) *
        (1 - C (α₂ * β₂) * X) := by
  have hC : C α₁ * C α₂ = C β₁ * C β₂ := by rw [← map_mul, ← map_mul, h]
  simp only [mixedTensorCharPoly, map_mul, map_add, map_sub, map_pow, map_ofNat]
  set a1 := C α₁
  set a2 := C α₂
  set b1 := C β₁
  set b2 := C β₂
  linear_combination X ^ 2 * (X ^ 2 * a1 ^ 3 * a2 ^ 3 + X ^ 2 * a1 ^ 2 * a2 ^ 2 * b1 * b2 -
    X * a1 ^ 2 * a2 * b1 - X * a1 ^ 2 * a2 * b2 - X * a1 * a2 ^ 2 * b1 - X * a1 * a2 ^ 2 * b2 +
    a1 ^ 2 + a2 ^ 2) * hC

/-- When the traces agree it is S41's `E × E` polynomial. -/
theorem mixedTensorCharPoly_self (a d : R) : mixedTensorCharPoly a a d = tensorCharPoly a d := by
  simp only [mixedTensorCharPoly, tensorCharPoly, map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

/-- **`det(1 − X·Frob | H²(E × E'))`**, *defined* by the Künneth reading
`H²(E) ⊕ H¹ ⊗ H¹ ⊕ H²(E')`. -/
noncomputable def h2Mixed (a b d : R) : R[X] := (1 - C d * X) ^ 2 * mixedTensorCharPoly a b d

/-- **The trace on `H²(E × E')` is `2d + ab`**: minus the `X`-coefficient of `h2Mixed`. -/
theorem coeff_one_h2Mixed (a b d : R) : (h2Mixed a b d).coeff 1 = -(2 * d + a * b) := by
  have e : h2Mixed a b d = 1 - C (2 * d + a * b) * X + X ^ 2 *
      (C (d ^ 2 + 2 * d * a * b + d * (a ^ 2 + b ^ 2) - 2 * d ^ 2) -
        C (a * b * d ^ 2 + 2 * d * (d * (a ^ 2 + b ^ 2) - 2 * d ^ 2) + d ^ 2 * a * b) * X +
        C (d ^ 4 + 2 * d * a * b * d ^ 2 + d ^ 2 * (d * (a ^ 2 + b ^ 2) - 2 * d ^ 2)) * X ^ 2 -
        C (2 * d * d ^ 4 + d ^ 2 * a * b * d ^ 2) * X ^ 3 + C (d ^ 2 * d ^ 4) * X ^ 4) := by
    simp only [h2Mixed, mixedTensorCharPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [e]
  simp [coeff_one, coeff_X_pow_mul']

end Tensor

/-- **`p` is an eigenvalue of Frobenius on `H¹ ⊗ H¹` iff `a = b`**:
`det(1 − d⁻¹·Frob) = (a − b)²/d`. -/
theorem eval_inv_mixedTensorCharPoly {K : Type*} [Field K] (a b d : K) (hd : d ≠ 0) :
    (mixedTensorCharPoly a b d).eval d⁻¹ = (a - b) ^ 2 / d := by
  simp only [mixedTensorCharPoly, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

/-- **`−p` is an eigenvalue iff `a = −b`**: `det(1 + d⁻¹·Frob) = (a + b)²/d`. -/
theorem eval_neg_inv_mixedTensorCharPoly {K : Type*} [Field K] (a b d : K) (hd : d ≠ 0) :
    (mixedTensorCharPoly a b d).eval (-d⁻¹) = (a + b) ^ 2 / d := by
  simp only [mixedTensorCharPoly, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

/-! ### The traces of `E_i` and `E_ρ` on the rows of the table -/

section Traces

variable (p : ℕ) [hp : Fact p.Prime]

theorem trace32_split_ne_zero (h : p % 4 = 1) : (curve32 (ZMod p)).frobeniusTrace ≠ 0 := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨m, k, ha, hq, -⟩ := gauss32 (F := ZMod p) (by rw [hcard]; omega)
  rw [hcard] at hq
  rw [ha]
  intro h0
  have hm : m = 0 := by omega
  subst hm
  have h2 : (2 : ℤ) ∣ p := ⟨2 * k ^ 2, by rw [hq]; ring⟩
  have h2' : 2 ∣ p := by exact_mod_cast h2
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2'
  omega

theorem trace27_split_ne_zero (h : p % 3 = 1) : (curve27 (ZMod p)).frobeniusTrace ≠ 0 := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨d, -, h3⟩ := gauss27 (F := ZMod p) (by rw [hcard]; omega)
  intro h0
  rw [h0] at h3
  omega

/-- **`a_p(E_i)·a_p(E_ρ) = 0` unless `p ≡ 1 (mod 12)`.** -/
theorem trace_mul_eq_zero (h : p % 12 ≠ 1) :
    (curve32 (ZMod p)).frobeniusTrace * (curve27 (ZMod p)).frobeniusTrace = 0 := by
  by_cases h4 : p % 4 = 1
  · rw [frobeniusTrace_curve27_inert p (by omega), mul_zero]
  · rw [frobeniusTrace_curve32_inert p h4, zero_mul]

/-- **`a_p(E_i)² = a_p(E_ρ)²` iff `p ≡ 11 (mod 12)`**, for every prime `p ≥ 5`: the reductions are
isogenous over `𝔽_p` (or become so after the twist by `−1`) exactly on the `χ₁₂` row. -/
theorem sq_trace_eq_iff (h5 : 5 ≤ p) :
    (curve32 (ZMod p)).frobeniusTrace ^ 2 = (curve27 (ZMod p)).frobeniusTrace ^ 2 ↔
      p % 12 = 11 := by
  have h2 : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp (even_iff_two_dvd.mp he)
      omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := fun h0 ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  constructor
  · intro heq
    by_contra h11
    by_cases h4 : p % 4 = 1
    · by_cases h31 : p % 3 = 1
      · -- `p ≡ 1 (mod 12)`: `16k² = 27d²` is impossible
        have hcard : Fintype.card (ZMod p) = p := ZMod.card p
        obtain ⟨m, k, ha, hq, -⟩ := gauss32 (F := ZMod p) (by rw [hcard]; omega)
        obtain ⟨d, hd, -⟩ := gauss27 (F := ZMod p) (by rw [hcard]; omega)
        rw [hcard] at hq hd
        rw [ha] at heq
        have hk : (4 * k) ^ 2 = 3 * (3 * d) ^ 2 := by nlinarith
        have hd0 := eq_zero_of_sq_eq_three_mul_sq hk
        have hk0 : k = 0 := by
          rw [hd0] at hk
          have : (4 * k) ^ 2 = 0 := by simpa using hk
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          omega
        rw [hk0] at hq
        have hpm : p = m.natAbs ^ 2 := by
          have : (p : ℤ) = (m.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq, hq]; ring
          exact_mod_cast this
        exact Nat.Prime.not_prime_pow (le_refl 2) (hpm ▸ hp.out)
      · rw [frobeniusTrace_curve27_inert p h31] at heq
        exact trace32_split_ne_zero p h4 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by simpa using heq))
    · rw [frobeniusTrace_curve32_inert p h4] at heq
      have h31 : p % 3 = 1 := by omega
      exact trace27_split_ne_zero p h31
        (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by simpa using heq.symm))
  · intro h11
    rw [frobeniusTrace_curve32_inert p (by omega), frobeniusTrace_curve27_inert p (by omega)]

/-- **At `p ≡ 11 (mod 12)`, Frobenius on `H¹(E_i) ⊗ H¹(E_ρ)` has eigenvalues `p, p, −p, −p`.** -/
theorem mixedTensorCharPoly_eleven (h : p % 12 = 11) :
    mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace
      (p : ℤ) = (1 - C (p : ℤ) * X) ^ 2 * (1 + C (p : ℤ) * X) ^ 2 := by
  rw [frobeniusTrace_curve32_inert p (by omega), frobeniusTrace_curve27_inert p (by omega),
    mixedTensorCharPoly]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_zero, zero_mul, mul_zero]
  ring

/-- **No eigenvalue `±p` off the `χ₁₂` row**: for a prime `p ≥ 5` with `p ≢ 11 (mod 12)`, neither
`p` nor `−p` is an eigenvalue of Frobenius on `H¹(E_i) ⊗ H¹(E_ρ)`: no Tate class over `𝔽_p` or
`𝔽_{p²}`. -/
theorem no_eigenvalue_pm_p_off_chi12 (h5 : 5 ≤ p) (h : p % 12 ≠ 11) :
    ((mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace
        (p : ℤ)).map (Int.castRingHom ℚ)).eval (p : ℚ)⁻¹ ≠ 0 ∧
      ((mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace
        (p : ℤ)).map (Int.castRingHom ℚ)).eval (-(p : ℚ)⁻¹) ≠ 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hne : (curve32 (ZMod p)).frobeniusTrace ^ 2 ≠ (curve27 (ZMod p)).frobeniusTrace ^ 2 :=
    fun he ↦ h ((sq_trace_eq_iff p h5).mp he)
  have hmap : ∀ a b d : ℤ, (mixedTensorCharPoly a b d).map (Int.castRingHom ℚ) =
      mixedTensorCharPoly (a : ℚ) b d := by
    intro a b d
    simp only [mixedTensorCharPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat]
  rw [hmap, Int.cast_natCast, eval_inv_mixedTensorCharPoly _ _ _ hp0, eval_neg_inv_mixedTensorCharPoly _ _ _ hp0]
  constructor
  · refine div_ne_zero (pow_ne_zero _ fun h0 ↦ hne ?_) hp0
    have : (curve32 (ZMod p)).frobeniusTrace = (curve27 (ZMod p)).frobeniusTrace := by
      exact_mod_cast sub_eq_zero.mp h0
    rw [this]
  · refine div_ne_zero (pow_ne_zero _ fun h0 ↦ hne ?_) hp0
    have : (curve32 (ZMod p)).frobeniusTrace = -(curve27 (ZMod p)).frobeniusTrace := by
      exact_mod_cast eq_neg_of_add_eq_zero_left h0
    rw [this, neg_sq]

end Traces

end TauTrack.Zeta12
