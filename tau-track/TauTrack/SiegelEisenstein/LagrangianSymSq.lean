module

public import TauTrack.RankinSelberg.SymSquare

/-!
# S6: the `x`-sum of the Hecke kernels as a symmetric-square value

The spectral expansion of the primitive Hecke kernel (`LagrangianSpectral`, `LagrangianCusp`)
attaches to each normalised level-one eigenform `f` of weight `k` the coefficient
`primAF(x) = Σ_{d ∣ x} μ(d) d^{−k} (x/d)^{2−2k} a_f((x/d)²)` (the Möbius step
`K_{k,x²} = Σ_{d ∣ x} μ(d) d^{−k} ω_{(x/d)²}` composed with Zagier's `ω_m ↦ m^{1−k} a_f(m)`). This file
does the arithmetic of the sum over `x`, with the corpus's `symSq F`
(`RankinSelberg/SymSquare.lean`, Shimura's `L(Sym² f, s)` as an arithmetic function) and the Bell
series of `CauchyDirichlet/Bell.lean`.

* `powerSeries_even_of_recurrence`: for a Hecke recursion `c_{r+2} = a c_{r+1} − q c_r`, `c₀ = 1`,
  `c₁ = a`, the even part satisfies `(1 − (a² − 2q)X + q²X²) Σ_e c_{2e} X^e = 1 + qX`
  (`rec_even`: `c_{r+4} = (a² − 2q) c_{r+2} − q² c_r`).
* `sqAF F`, `n ↦ a(n²)`: multiplicative, and **`sqAF_eq`: `a(n²) = (L(Sym² f) ∗ ζ(2s − 2k + 2)^{−1})(n)`**
  in the Dirichlet algebra, by `eq_of_bellSeries_eq`: at `p` both Bell series are
  `(1 − q²X²)/((1 − (a_p² − 2q)X + q²X²)(1 − qX))`.
* `LSeries_sqAF_mul_riemannZeta`: **`Σ a(n²) n^{−s} · ζ(2s − 2k + 2) = L(Sym² f, s)`** for `Re s > k`
  (Shimura 1975).
* `primAF F` and `LSeries_primAF`: **`Σ_x primAF(x) x^{−s} · ζ(s + k) ζ(2s + 2k − 2) =
  L(Sym² f, s + 2k − 2)`** for `Re s > 2 − k`. At `s = −2j`:
  `Σ_x x^{2j} primAF(x) = L(Sym² f, 2k − 2 − 2j) / (ζ(k − 2j) ζ(2k − 4j − 2))`.

So, granted the spectral expansion (S3–S5), the corrected `τ²` coefficient of the weight-`k`
Plücker series is `2(k + 1)(2k − 1) C_{k+2} Σ_f L(Sym² f, 2k)/(ζ(k) ζ(2k − 2)) · f(z) f(w)/(f, f)`, `f` of
weight `k + 2` (`j = 1`), and the `τ⁰` non-split part carries `L(Sym² f, 2k − 2)` (`j = 0`, Garrett's
pullback formula).

Credits: Shimura (1975) for `Σ a(n²) n^{−s}`; Bell (1915); Zagier (1977) for the kernel `ω_m`;
Garrett (1984) for the pullback. The Bell-series and `Sym²` machinery is the corpus's. No novelty is
claimed.

## Status (29 Nov 2026)

Done: the arithmetic of S6. Not here: the Möbius step at the level of kernels
(`K = Σ μ(d) d^{−κ} ω`, which needs `ω_m` defined over all matrices of determinant `m`) and the
spectral input it feeds into (S3–S5).
-/

@[expose] public section

open PowerSeries ArithmeticFunction Complex
open TauTrack TauTrack.RankinSelberg HeckeRing.GL2

local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

namespace TauTrack.Siegel

/-- The even subsequence of a Hecke recursion satisfies the recursion of the squares:
`c_{r+4} = (a² − 2q) c_{r+2} − q² c_r`. -/
theorem rec_even {R : Type*} [CommRing R] (a q : R) (c : ℕ → R)
    (hrec : ∀ r, c (r + 2) = a * c (r + 1) - q * c r) (r : ℕ) :
    c (r + 4) = (a ^ 2 - 2 * q) * c (r + 2) - q ^ 2 * c r := by
  have h0 := hrec r; have h1 := hrec (r + 1); have h2 := hrec (r + 2)
  simp only [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega,
    show r + 2 + 2 = r + 4 by omega] at h0 h1 h2
  linear_combination h2 + a * h1 + q * h0

/-- **The Euler factor of `Σ a(n²) n^{−s}`**: for a Hecke recursion `c₀ = 1`, `c₁ = a`,
`c_{r+2} = a c_{r+1} − q c_r`, `(1 − (a² − 2q)X + q²X²) Σ_e c_{2e} X^e = 1 + qX`. -/
theorem powerSeries_even_of_recurrence {R : Type*} [CommRing R] (a q : R) (c : ℕ → R)
    (h0 : c 0 = 1) (h1 : c 1 = a) (hrec : ∀ r, c (r + 2) = a * c (r + 1) - q * c r) :
    (1 - C (a ^ 2 - 2 * q) * X + C (q ^ 2) * X ^ 2) * PowerSeries.mk (fun e ↦ c (2 * e)) =
      1 + C q * X := by
  set B := PowerSeries.mk (fun e ↦ c (2 * e))
  have e : (1 - C (a ^ 2 - 2 * q) * X + C (q ^ 2) * X ^ 2) * B =
      B - C (a ^ 2 - 2 * q) * (X ^ 1 * B) + C (q ^ 2) * (X ^ 2 * B) := by ring
  rw [e]
  have h2 := hrec 0
  simp only [zero_add] at h2
  have hrE := rec_even a q c hrec
  generalize hu : a ^ 2 - 2 * q = u at hrE
  generalize hv : q ^ 2 = v at hrE
  ext m
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_one, coeff_X, B, coeff_mk]
  rcases m with _ | _ | m
  · simp [h0]
  · simp [h0, h1, h2, ← hu]; ring
  · have := hrE (2 * m)
    simp only [show 2 * (m + 2) = 2 * m + 4 by ring,
      show 2 * (m + 1) = 2 * m + 2 by ring, show m + 2 - 2 = m by omega,
      show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 ≠ 0 by omega,
      show m + 2 ≠ 1 by omega, show m + 2 - 1 = m + 1 by omega]
    rw [this]; ring

variable {k : ℤ}

/-- `n ↦ a(n²)` for a level-one newform. -/
noncomputable def sqAF (F : Newform 1 k) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ eigenAF F (n ^ 2), by simp⟩

theorem sqAF_apply (F : Newform 1 k) (n : ℕ) : sqAF F n = eigenAF F (n ^ 2) := rfl

theorem isMultiplicative_sqAF (F : Newform 1 k) : (sqAF F).IsMultiplicative := by
  refine ⟨by rw [sqAF_apply, one_pow]; exact (isMultiplicative_eigenAF F).map_one,
    fun {m n} hmn ↦ ?_⟩
  rw [sqAF_apply, sqAF_apply, sqAF_apply, mul_pow,
    (isMultiplicative_eigenAF F).map_mul_of_coprime (hmn.pow 2 2)]

theorem bellSeries_sqAF (F : Newform 1 k) (p : ℕ) :
    bellSeries p (sqAF F) = PowerSeries.mk fun e ↦ eigenAF F (p ^ (2 * e)) := by
  ext e
  rw [coeff_bellSeries, sqAF_apply, coeff_mk, ← pow_mul, mul_comm]

theorem bellSeries_sqLift_pmul_moebius_powC {p : ℕ} (hp : p.Prime) (c : ℂ) :
    bellSeries p (sqLift (pmul μC (powC c))) = 1 - C ((p : ℂ) ^ c) * X ^ 2 := by
  ext r
  rw [coeff_bellSeries, sqLift_prime_pow _ hp, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  rcases r with _ | _ | _ | r
  · simp [powC_apply one_ne_zero]
  · simp
  · simp [pmul_apply, intCoe_apply, moebius_apply_prime hp, powC_apply hp.ne_zero]
  · have h3 : r + 1 + 1 + 1 ≠ 2 := by omega
    simp only [h3, ↓reduceIte, mul_zero, sub_zero, show r + 1 + 1 + 1 ≠ 0 by omega]
    split_ifs with he
    · rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega)]
      obtain ⟨j, hj⟩ := he
      simp only [show (r + 1 + 1 + 1) / 2 ≠ 1 by omega, ↓reduceIte]; simp
    · rfl

theorem isMultiplicative_symSq (F : Newform 1 k) : (symSq F).IsMultiplicative :=
  (((isMultiplicative_eigenAF F).pmul (isMultiplicative_eigenAF F)).mul
    (isMultiplicative_moebius.intCast.pmul (isMultiplicative_powC _))).mul
    (isMultiplicative_sqLift (isMultiplicative_powC _))

theorem pow_two_k (p : ℕ) : (p : ℂ) ^ (2 * ((k : ℂ) - 1)) = ((p : ℂ) ^ ((k : ℂ) - 1)) ^ 2 := by
  rw [← Complex.cpow_nat_mul]; push_cast; ring_nf

/-- **`a(n²)` in the Dirichlet algebra**: `n ↦ a(n²)` is `L(Sym² f)` times the inverse of
`ζ(2s − 2k + 2)`, i.e. `Σ a(n²) n^{−s} = L(Sym² f, s) / ζ(2s − 2k + 2)` coefficientwise (Shimura).
Proof: compare Bell series; at `p` the even part of `1/(1 − a_pX + qX²)` is
`(1 + qX)/(1 − (a_p² − 2q)X + q²X²)` (`powerSeries_even_of_recurrence`). -/
theorem sqAF_eq (F : Newform 1 k) :
    sqAF F = symSq F * sqLift (pmul μC (powC (2 * ((k : ℂ) - 1)))) := by
  refine eq_of_bellSeries_eq (isMultiplicative_sqAF F) ((isMultiplicative_symSq F).mul
    (isMultiplicative_sqLift (isMultiplicative_moebius.intCast.pmul (isMultiplicative_powC _))))
    fun p hp ↦ ?_
  set q := (p : ℂ) ^ ((k : ℂ) - 1) with hq
  have hA := powerSeries_even_of_recurrence (eigenAF F p) q (fun r ↦ eigenAF F (p ^ r))
    (by simp [(isMultiplicative_eigenAF F).map_one]) (by simp)
    (fun r ↦ eigenAF_prime_pow_add_two F hp r)
  have hS := bellSeries_symSq F hp
  rw [bellSeries_mul hp, bellSeries_sqLift_pmul_moebius_powC hp, bellSeries_sqAF, pow_two_k, ← hq]
  rw [← hq] at hS
  simp only [map_pow] at hA hS ⊢
  linear_combination (-(PowerSeries.mk fun e ↦ eigenAF F (p ^ (2 * e)))) * hS +
    bellSeries p (symSq F) * (1 - C q * X) * hA

theorem LSeriesSummable_symSq (hk : 0 < k) (F : Newform 1 k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ symSq F n) s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 < (s - ((k : ℂ) - 1)).re := by simp; linarith
  have h2 : 1 < (2 * s - 2 * ((k : ℂ) - 1)).re := by simp; linarith
  have sA := LSeriesSummable_eigenSqAF hk F hs
  have sM : LSeriesSummable (fun n ↦ pmul μC (powC ((k : ℂ) - 1)) n) s := by
    rw [LSeriesSummable_pmul_powC]
    exact (LSeriesSummable_moebius_iff.mpr h1).congr fun n ↦ by simp [intCoe_apply]
  have sG : LSeriesSummable (fun n ↦ sqLift (powC (2 * ((k : ℂ) - 1))) n) s := by
    rw [LSeriesSummable_sqLift]
    exact LSeriesSummable_powC h2
  exact LSeriesSummable_mul (LSeriesSummable_mul sA sM) sG

theorem LSeriesSummable_invZeta2 {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ sqLift (pmul μC (powC (2 * ((k : ℂ) - 1)))) n) s := by
  have h2 : 1 < (2 * s - 2 * ((k : ℂ) - 1)).re := by simp; linarith
  rw [LSeriesSummable_sqLift, LSeriesSummable_pmul_powC]
  exact (LSeriesSummable_moebius_iff.mpr h2).congr fun n ↦ by simp [intCoe_apply]

theorem riemannZeta_mul_LSeries_moebius {u : ℂ} (hu : 1 < u.re) :
    riemannZeta u * LSeries (fun n ↦ μC n) u = 1 := by
  rw [← LSeries_zeta_eq_riemannZeta hu]
  have := LSeries_zeta_mul_Lseries_moebius hu
  convert this using 2
  exact LSeries_congr (fun _ ↦ intCoe_apply) _

/-- **`Σ a(n²) n^{−s} · ζ(2s − 2k + 2) = L(Sym² f, s)`** for `Re s > k`. -/
theorem LSeries_sqAF_mul_riemannZeta (hk : 0 < k) (F : Newform 1 k) {s : ℂ}
    (hs : (k : ℝ) < s.re) :
    LSeries (fun n ↦ sqAF F n) s * riemannZeta (2 * s - 2 * k + 2) =
      LSeries (fun n ↦ symSq F n) s := by
  have h2 : 1 < (2 * s - 2 * ((k : ℂ) - 1)).re := by simp; linarith
  rw [sqAF_eq, LSeries_mul' (LSeriesSummable_symSq hk F hs) (LSeriesSummable_invZeta2 hs),
    LSeries_sqLift, LSeries_pmul_powC, show 2 * s - 2 * k + 2 = 2 * s - 2 * ((k : ℂ) - 1) by ring]
  linear_combination LSeries (fun n ↦ symSq F n) s * riemannZeta_mul_LSeries_moebius h2

/-! ## The primitive Hecke kernel's coefficients -/

/-- **The spectral coefficient of the primitive kernel at `x`** (up to `C_κ/(f, f)`):
`x ↦ Σ_{d ∣ x} μ(d) d^{−k} (x/d)^{2−2k} a((x/d)²)`, from `K_{κ,x²} = Σ_{d ∣ x} μ(d) d^{−κ} ω_{(x/d)²}`
and `ω_m ↦ m^{1−κ} a(m)`. -/
noncomputable def primAF (F : Newform 1 k) : ArithmeticFunction ℂ :=
  pmul μC (powC (-(k : ℂ))) * pmul (sqAF F) (powC (2 - 2 * (k : ℂ)))

theorem LSeriesSummable_sqAF (hk : 0 < k) (F : Newform 1 k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ sqAF F n) s := by
  rw [sqAF_eq]
  exact LSeriesSummable_mul (LSeriesSummable_symSq hk F hs) (LSeriesSummable_invZeta2 hs)

/-- **S6: the `x`-sum as a symmetric-square value.**
`Σ_x primAF(x) x^{−s} · ζ(s + k) ζ(2s + 2k − 2) = L(Sym² f, s + 2k − 2)` for `Re s > 2 − k`. At
`s = −2j` this is `Σ_x x^{2j} primAF(x) = L(Sym² f, 2k − 2 − 2j)/(ζ(k − 2j) ζ(2k − 4j − 2))`;
`j = 1` is the corrected `τ²` coefficient, `j = 0` the `τ⁰` non-split part (Garrett's pullback). -/
theorem LSeries_primAF (hk : 0 < k) (F : Newform 1 k) {s : ℂ} (hs : 2 - (k : ℝ) < s.re) :
    LSeries (fun n ↦ primAF F n) s * riemannZeta (s + k) * riemannZeta (2 * s + 2 * k - 2) =
      LSeries (fun n ↦ symSq F n) (s + 2 * k - 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : (k : ℝ) < (s + 2 * k - 2).re := by simp; linarith
  have h1 : 1 < (s - -(k : ℂ)).re := by simp; linarith
  have s1 : LSeriesSummable (fun n ↦ pmul μC (powC (-(k : ℂ))) n) s := by
    rw [LSeriesSummable_pmul_powC]
    exact (LSeriesSummable_moebius_iff.mpr h1).congr fun n ↦ by simp [intCoe_apply]
  have s2 : LSeriesSummable (fun n ↦ pmul (sqAF F) (powC (2 - 2 * (k : ℂ))) n) s := by
    rw [LSeriesSummable_pmul_powC, show s - (2 - 2 * (k : ℂ)) = s + 2 * k - 2 by ring]
    exact LSeriesSummable_sqAF hk F hu
  have hz := LSeries_sqAF_mul_riemannZeta hk F hu
  rw [show 2 * (s + 2 * k - 2) - 2 * k + 2 = 2 * s + 2 * k - 2 by ring] at hz
  rw [primAF, LSeries_mul' s1 s2, LSeries_pmul_powC, LSeries_pmul_powC,
    show s - (2 - 2 * (k : ℂ)) = s + 2 * k - 2 by ring, ← hz, show s - -(k : ℂ) = s + k by ring]
  have hμ := riemannZeta_mul_LSeries_moebius h1
  rw [show s - -(k : ℂ) = s + k by ring] at hμ
  linear_combination (LSeries (fun n ↦ sqAF F n) (s + 2 * k - 2) *
    riemannZeta (2 * s + 2 * k - 2)) * hμ

end TauTrack.Siegel
