module

public import TauTrack.Zeros.RealEisenstein
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import TauCeti.NumberTheory.LSeries.Zeta.Mul
public import TauCeti.NumberTheory.NumberField.Quadratic.Units
import Mathlib.Tactic

/-!
# Sums of two squares: Jacobi's count and the Epstein zeta function of `ℤ[i]`

* `card_absNorm_span_eq`: in a number field whose ring of integers is a principal ideal ring, the
  number of elements `α` with `N(α 𝓞) = n` is `(number of units) × (number of ideals of norm n)`.
* `card_sq_add_sq`: **Jacobi's two-square theorem**: for `n ≥ 1`, the number of `(a, b) ∈ ℤ²` with
  `a² + b² = n` is `4 ∑_{d ∣ n} χ₄(d)`.
* `tsum_sq_add_sq_rpow`: **`∑_{(c, d) ∈ ℤ²} (c² + d²)^{−s} = 4 ζ(s) L(s, χ₄)`** for real `s > 1`.
* `realEisenstein_I_eq`: `E*(i, s) = 4 ζ(s) L(s, χ₄)`.
* `realEisenstein_I_two`: **`E*(i, 2) = (2π²/3) L(2, χ₄)`**; `L(2, χ₄) = 1 − 1/9 + 1/25 − …` is
  Catalan's constant.

## Proof

The Gaussian integers `ℤ[i]` are realised as the ring of integers of a field `K` with
`IsCyclotomicExtension {4} ℚ K`. TauCeti provides: `𝓞 K` is a principal ideal ring; it has four
units; every element is `a + b i` with norm `a² + b²`; the discriminant is `−4`; the number of
ideals of norm `n` in a quadratic field of discriminant `D` is `∑_{d ∣ n} χ_D(d)`; and
`χ_{−4} = χ₄`. Every nonzero ideal has exactly as many generators as there are units, which gives
the count. The series is then regrouped by the value of `c² + d²` and compared with the Dirichlet
series of `ζ * χ₄`, which is `ζ(s) L(s, χ₄)`.

The TauCeti declarations used are `TauCeti.isPrincipalIdealRing_ringOfIntegers_four`,
`TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr`,
`TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors` (the count of ideals) and
`DirichletCharacter.LSeries_zetaMul`.

Batch S22(a), (b) (`docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open NumberField Ideal Module UpperHalfPlane
open TauCeti.Multiquadratic

namespace TauTrack

/-! ## Elements and ideals of a given norm -/

/-- The number of ideals of norm `n ≠ 0`, as a subtype of all ideals. -/
theorem card_ideal_absNorm_eq (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = TauCeti.dedekindZetaCoeff K n := by
  rw [← TauCeti.card_absNormFiber_eq_dedekindZetaCoeff K hn, ← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun I => Ideal.mem_absNormFiber).trans
    { toFun := fun I => ⟨I.1.1, I.2⟩
      invFun := fun I => ⟨⟨I.1, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
        exact fun hzero => hn (I.2.symm.trans hzero)⟩, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

/-- In a number field whose ring of integers is a principal ideal ring, the elements generating an
ideal of norm `n ≠ 0` are in bijection with pairs (ideal of norm `n`, unit). -/
theorem card_absNorm_span_eq {K : Type*} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {n : ℕ} (hn : n ≠ 0) :
    Nat.card {α : 𝓞 K // absNorm (span {α}) = n} =
      Nat.card (𝓞 K)ˣ * TauCeti.dedekindZetaCoeff K n := by
  rw [← card_ideal_absNorm_eq K hn, mul_comm, ← Nat.card_prod]
  symm
  have key : ∀ (I : Ideal (𝓞 K)) (u : (𝓞 K)ˣ),
      span {(u : 𝓞 K) * Submodule.IsPrincipal.generator I} = I := fun I u => by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, Ideal.span_singleton_generator]
  let f : {I : Ideal (𝓞 K) // absNorm I = n} × (𝓞 K)ˣ → {α : 𝓞 K // absNorm (span {α}) = n} :=
    fun p => ⟨(p.2 : 𝓞 K) * Submodule.IsPrincipal.generator p.1.1, by rw [key]; exact p.1.2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨⟨I, hI⟩, u⟩ ⟨⟨I', hI'⟩, u'⟩ h
    have h1 : (u : 𝓞 K) * Submodule.IsPrincipal.generator I =
        (u' : 𝓞 K) * Submodule.IsPrincipal.generator I' := congrArg Subtype.val h
    have hII : I = I' := by
      rw [← key I u, ← key I' u', h1]
    subst hII
    have hg : Submodule.IsPrincipal.generator I ≠ 0 := by
      intro h0
      have hbot : I = ⊥ := by
        rw [← Ideal.span_singleton_generator I, h0]
        simp
      rw [hbot] at hI
      simp at hI
      exact hn hI.symm
    have hu : (u : 𝓞 K) = u' := mul_right_cancel₀ hg h1
    rw [Units.ext hu]
  · rintro ⟨α, hα⟩
    have hassoc : Associated (Submodule.IsPrincipal.generator (span {α})) α :=
      Ideal.span_singleton_eq_span_singleton.mp (Ideal.span_singleton_generator _)
    obtain ⟨u, hu⟩ := hassoc
    exact ⟨⟨⟨span {α}, hα⟩, u⟩, Subtype.ext ((mul_comm _ _).trans hu)⟩

/-! ## The Gaussian integers in coordinates -/

section Gaussian

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- `(c, d) ↦ d + c i`. -/
noncomputable def gaussCoord (x : Fin 2 → ℤ) : 𝓞 K :=
  (x 1 : 𝓞 K) + (x 0 : 𝓞 K) * (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger

theorem norm_gaussCoord (x : Fin 2 → ℤ) :
    Algebra.norm ℤ (gaussCoord K x) = x 0 ^ 2 + x 1 ^ 2 := by
  unfold gaussCoord
  rw [(IsCyclotomicExtension.zeta_spec 4 ℚ K).norm_intCast_add_intCast_mul_toInteger_of_four]
  ring

theorem absNorm_span_gaussCoord (x : Fin 2 → ℤ) :
    (absNorm (span {gaussCoord K x}) : ℤ) = x 0 ^ 2 + x 1 ^ 2 := by
  rw [NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_four, norm_gaussCoord]

theorem gaussCoord_bijective : Function.Bijective (gaussCoord K) := by
  constructor
  · intro x y h
    have h0 : gaussCoord K (x - y) = 0 := by
      unfold gaussCoord at h ⊢
      simp only [Pi.sub_apply, Int.cast_sub]
      linear_combination h
    have hN := norm_gaussCoord K (x - y)
    rw [h0, Algebra.norm_zero] at hN
    simp only [Pi.sub_apply] at hN
    have e0 : x 0 - y 0 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have e1 : x 1 - y 1 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    funext i
    fin_cases i
    · exact sub_eq_zero.mp e0
    · exact sub_eq_zero.mp e1
  · intro α
    obtain ⟨a, b, hab⟩ :=
      (IsCyclotomicExtension.zeta_spec 4 ℚ K).exists_intCast_add_intCast_mul_toInteger_eq
        (by decide) α
    exact ⟨![b, a], by simpa [gaussCoord] using hab⟩

end Gaussian

/-- The character of a fundamental discriminant equal to `−4` is `χ₄`. -/
theorem fundamentalDiscriminantChar_eq_χ₄ {D : ℤ} (hD : Int.IsFundamentalDiscr D) (h : D = -4)
    (d : ℕ) : fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) = ZMod.χ₄ (d : ZMod 4) := by
  subst h
  have := fundamentalDiscriminantChar_neg_four (d : ℤ)
  simp only [Int.cast_natCast] at this
  exact this

theorem card_sq_add_sq_aux (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} : ℤ) =
      4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hmin := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hgen : Algebra.adjoin ℚ {(hζ.toInteger : K)} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hK : finrank ℚ K = 2 := TauCeti.NumberField.GaussianRationals.finrank_eq_two hmin hgen
  have hdisc : discr K = -4 := TauCeti.NumberField.GaussianRationals.discr_eq_neg_four hmin hgen
  have : IsTotallyComplex K := TauCeti.NumberField.GaussianRationals.isTotallyComplex hmin
  have : IsPrincipalIdealRing (𝓞 K) := TauCeti.isPrincipalIdealRing_ringOfIntegers_four K
  have hunits : Nat.card (𝓞 K)ˣ = 4 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, ite_eq_left hdisc]
  have hcard : Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} =
      Nat.card {α : 𝓞 K // absNorm (span {α}) = n} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (gaussCoord_bijective K))
      fun x => ?_)
    rw [Equiv.ofBijective_apply, ← absNorm_span_gaussCoord K x, Nat.cast_inj]
  rw [hcard, card_absNorm_span_eq hn, hunits, Nat.cast_mul,
    TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors hK hn]
  congr 1
  exact Finset.sum_congr rfl fun d _ => fundamentalDiscriminantChar_eq_χ₄ _ hdisc d

/-- **Jacobi's two-square theorem**: for `n ≥ 1`, the number of pairs `(a, b)` of integers with
`a² + b² = n` is `4 ∑_{d ∣ n} χ₄(d)`. -/
theorem card_sq_add_sq {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} : ℤ) =
      4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact card_sq_add_sq_aux (CyclotomicField 4 ℚ) hn

/-! ## The Epstein zeta function of the square lattice -/

/-- Regrouping a sum by the value of a function to `ℕ`. -/
theorem tsum_comp_eq_tsum_card_mul {α : Type*} (N : α → ℕ) (g : ℕ → ℝ)
    (hs : Summable fun a => g (N a)) :
    ∑' a, g (N a) = ∑' n, (Nat.card {a // N a = n} : ℝ) * g n := by
  rw [← (Equiv.sigmaFiberEquiv N).tsum_eq (fun a => g (N a))]
  have hs' : Summable fun p : (Σ n, {a // N a = n}) => g (N ((Equiv.sigmaFiberEquiv N) p)) :=
    (Equiv.sigmaFiberEquiv N).summable_iff.mpr hs
  rw [hs'.tsum_sigma]
  refine tsum_congr fun n => ?_
  have h : ∀ c : {a // N a = n}, g (N ((Equiv.sigmaFiberEquiv N) ⟨n, c⟩)) = g n := fun c => by
    simp [Equiv.sigmaFiberEquiv, c.2]
  simp_rw [h]
  rw [tsum_const, nsmul_eq_mul]

/-- `χ₄` as a complex Dirichlet character modulo `4`. -/
noncomputable def chiFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem zetaMul_chiFour (n : ℕ) :
    chiFour.zetaMul n = ((∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) : ℤ) : ℂ) := by
  simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [toArithmeticFunction, Nat.ne_of_gt (Nat.pos_of_mem_divisors hd), chiFour]

/-- **A lattice sum as a Dirichlet series.** If the number of `a` with `N a = n` is
`w ∑_{d ∣ n} χ(d)` for every `n ≥ 1`, then `∑_a N(a)^{−s} = w ζ(s) L(s, χ)` for real `s > 1`. -/
theorem tsum_natCast_rpow_eq {α : Type*} {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (N : α → ℕ) (w : ℂ)
    (hcard : ∀ n : ℕ, n ≠ 0 → (Nat.card {a // N a = n} : ℂ) = w * χ.zetaMul n)
    {s : ℝ} (hs : 1 < s) (hsum : Summable fun a => (N a : ℝ) ^ (-s)) :
    ((∑' a, (N a : ℝ) ^ (-s) : ℝ) : ℂ) = w * (riemannZeta s * χ.LFunction s) := by
  rw [tsum_comp_eq_tsum_card_mul N (fun n : ℕ => (n : ℝ) ^ (-s)) hsum, Complex.ofReal_tsum,
    ← DirichletCharacter.LSeries_zetaMul χ (by simpa using hs), LSeries, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero]
    simp only [CharP.cast_eq_zero, mul_zero]
    rw [Real.zero_rpow (by linarith)]
    simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, Complex.ofReal_natCast, hcard n hn,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg]
    simp only [Complex.ofReal_natCast]
    ring

/-- **`∑_{(c, d) ∈ ℤ²} (c² + d²)^{−s} = 4 ζ(s) L(s, χ₄)`** for real `s > 1`. -/
theorem tsum_sq_add_sq_rpow {s : ℝ} (hs : 1 < s) :
    ((∑' x : Fin 2 → ℤ, ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-s) : ℝ) : ℂ) =
      4 * (riemannZeta s * chiFour.LFunction s) := by
  set N : (Fin 2 → ℤ) → ℕ := fun x => (x 0 ^ 2 + x 1 ^ 2).natAbs with hN
  have hNint : ∀ x : Fin 2 → ℤ, ((N x : ℕ) : ℤ) = x 0 ^ 2 + x 1 ^ 2 := fun x =>
    Int.natAbs_of_nonneg (by positivity)
  have hNx : ∀ x : Fin 2 → ℤ, (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 = (N x : ℝ) := fun x => by
    have h2 : ((N x : ℕ) : ℝ) = ((x 0 ^ 2 + x 1 ^ 2 : ℤ) : ℝ) := by
      rw [← hNint x]
      push_cast
      rfl
    rw [h2]
    push_cast
    rfl
  have hsum : Summable fun x : Fin 2 → ℤ => (N x : ℝ) ^ (-s) := by
    refine (summable_epsteinTerm hs I).congr fun x => ?_
    rw [epsteinTerm_I, hNx]
  simp_rw [hNx]
  refine tsum_natCast_rpow_eq chiFour N 4 (fun n hn => ?_) hs hsum
  have hcardN : Nat.card {x : Fin 2 → ℤ // N x = n} =
      Nat.card {x : Fin 2 → ℤ // x 0 ^ 2 + x 1 ^ 2 = (n : ℤ)} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [← hNint x, Nat.cast_inj]
  have hJ := card_sq_add_sq hn
  rw [← hcardN] at hJ
  have := congrArg (fun t : ℤ => (t : ℂ)) hJ
  rw [zetaMul_chiFour]
  simpa using this

/-- **`E*(i, s) = 4 ζ(s) L(s, χ₄)`** for real `s > 1`. -/
theorem realEisenstein_I_eq {s : ℝ} (hs : 1 < s) :
    (realEisenstein s I : ℂ) = 4 * (riemannZeta s * chiFour.LFunction s) := by
  rw [realEisenstein_I, tsum_sq_add_sq_rpow hs]

/-- **`E*(i, 2) = (2π²/3) L(2, χ₄)`**, where `L(2, χ₄)` is Catalan's constant. -/
theorem realEisenstein_I_two :
    (realEisenstein 2 I : ℂ) = 2 * (Real.pi : ℂ) ^ 2 / 3 * chiFour.LFunction 2 := by
  have h := realEisenstein_I_eq (s := 2) (by norm_num)
  have e : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [e, riemannZeta_two] at h
  rw [h]
  ring

/-! ## Catalan's constant -/

theorem chiFour_natCast (n : ℕ) :
    chiFour (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl

/-- **`L(2, χ₄) = ∑_{k ≥ 0} (−1)^k / (2k + 1)²`**: the value `L(2, χ₄)` is Catalan's constant
`1 − 1/9 + 1/25 − 1/49 + …`. -/
theorem hasSum_LFunction_chiFour_two :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ) ^ 2) (chiFour.LFunction 2) := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hsum : Summable (LSeries.term (fun n => chiFour n) 2) :=
    chiFour.LSeriesSummable_of_one_lt_re hs
  have he : ∀ k : ℕ, LSeries.term (fun n => chiFour n) 2 (2 * k) = 0 := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero (by positivity)]
      have h0 : ZMod.χ₄ ((2 * k : ℕ) : ZMod 4) = 0 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
      rw [chiFour_natCast, h0]
      simp
  have ho : ∀ k : ℕ, LSeries.term (fun n => chiFour n) 2 (2 * k + 1) =
      (-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ) ^ 2 := fun k => by
    rw [LSeries.term_of_ne_zero (by omega)]
    have h1 : ZMod.χ₄ ((2 * k + 1 : ℕ) : ZMod 4) = (-1) ^ k := by
      rw [ZMod.χ₄_eq_neg_one_pow (by omega)]
      congr 1
      omega
    rw [chiFour_natCast, h1]
    push_cast
    congr 1
    norm_cast
  have hodd : HasSum (fun k : ℕ => LSeries.term (fun n => chiFour n) 2 (2 * k + 1))
      (chiFour.LFunction 2) := by
    have h1 : HasSum (fun k : ℕ => LSeries.term (fun n => chiFour n) 2 (2 * k)) 0 := by
      simp_rw [he]
      exact hasSum_zero
    have h2 := hsum.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simpa using h)
    have h3 := HasSum.even_add_odd h1 h2.hasSum
    rw [zero_add] at h3
    rw [chiFour.LFunction_eq_LSeries hs, LSeries, h3.tsum_eq]
    exact h2.hasSum
  simpa only [ho] using hodd

/-! ## The critical value `L(3, χ₄) = π³/32`, for comparison -/

theorem sin_pi_mul_natCast_div_two (n : ℕ) :
    Real.sin (Real.pi * n / 2) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have e : Real.pi * ((4 * q + r : ℕ) : ℝ) / 2 = Real.pi * r / 2 + q * (2 * Real.pi) := by
    push_cast
    ring
  have hmod : (4 * q + r) % 4 = r := by omega
  rw [e, Real.sin_add_nat_mul_two_pi, ZMod.χ₄_nat_mod_four, hmod]
  interval_cases r
  · simp
  · have : ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 := by decide
    rw [this]
    simp
  · have : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [this, show Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi by push_cast; ring, Real.sin_pi]
    simp
  · have : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
    rw [this, show Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    simp

/-- **`L(3, χ₄) = π³/32`** (from Mathlib's `hasSum_L_function_mod_four_eval_three`). At the odd
argument `3` the value is a rational multiple of a power of `π`; at the even argument `2` it is
Catalan's constant, for which no such formula is known. -/
theorem LFunction_chiFour_three : chiFour.LFunction 3 = (Real.pi : ℂ) ^ 3 / 32 := by
  have hs : (1 : ℝ) < (3 : ℂ).re := by norm_num
  rw [chiFour.LFunction_eq_LSeries hs, LSeries]
  have h := Complex.hasSum_ofReal.mpr hasSum_L_function_mod_four_eval_three
  have key : (fun n : ℕ => LSeries.term (fun n => chiFour n) 3 n) =
      fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 * Real.sin (Real.pi * n / 2) : ℝ) : ℂ) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, chiFour_natCast, sin_pi_mul_natCast_div_two]
      push_cast
      have e : ((n : ℂ)) ^ (3 : ℂ) = (n : ℂ) ^ 3 := by norm_cast
      rw [e]
      ring
  rw [key, h.tsum_eq]
  push_cast
  ring

/-! ## The trivial zero at `−1` -/

/-- `χ₄` is an odd character: `χ₄(−1) = −1`. -/
theorem chiFour_odd : chiFour.Odd := by
  have h : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [h]
  simp

/-- **`L(−1, χ₄) = 0`**: the trivial zero of an odd character at `−1`. (By the functional
equation, Catalan's constant is `(π/2) L′(−1, χ₄)`: `CatalanDerivative.lean`.) -/
theorem LFunction_chiFour_neg_one : chiFour.LFunction (-1) = 0 := by
  have h := chiFour_odd.LFunction_neg_two_mul_nat_sub_one 0
  simpa using h

end TauTrack
