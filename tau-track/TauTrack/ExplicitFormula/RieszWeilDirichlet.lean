module

public import TauTrack.ExplicitFormula.RieszConj
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ExplicitFormula
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
import Mathlib.Tactic

/-!
# Weil's explicit formula from the first Riesz formula, for Dirichlet characters (S75, route B′)

`S75/RieszWeil.lean` integrates TauCeti's first Riesz formula twice against a test function and
obtains Weil's explicit formula for `ζ` and `ζ_K`. There the zeros are symmetric under
`ρ ↦ 1 − ρ`, and the zero weight `W(x) = e^{−x/2} Σ_ρ m_ρ e^{ρx}/(ρ(1 − ρ))` is even.

For a primitive Dirichlet character `χ ≠ 1`, possibly complex, the functional equation relates
`ξ_χ(1 − s)` to `ξ_χ̄(s)`, and `ξ_χ̄(s) = conj ξ_χ(s̄)`. Joined, the zeros of `ξ_χ` are symmetric
under `ρ ↦ 1 − ρ̄`, with multiplicities. Reindexing the zero sum by this involution, and using
`(1 − ρ̄)ρ̄ = conj (ρ(1 − ρ))` and `e^{(1/2 − ρ̄)x} = conj e^{(1/2 − ρ)x}` for real `x`, the zero
weight is conj-even: `W(−x) = conj W(x)` (`rieszWeight_neg_conj`).

For `x ≥ 0` the Riesz formula gives `W(x) = e^{−x/2}(Σ_{n ≤ e^x} a(n)(e^x/n − 1) + E(e^x))`, the
ramps being Green kernels of `L = D² − 1/4`. For `x < 0` take conjugates: the prime coefficients
become `conj a(n)`. Pairing with `L u` gives, for every `u ∈ C²_c(ℝ, ℂ)`,
`Σ_ρ m_ρ û(ρ) = −Σ_n n^{−1/2} (a(n) u(log n) + conj a(n) u(−log n)) − ∫ B_E (L u)`,
with `B_E` the conj-even extension of `x ↦ e^{−x/2} E(e^x)` (`zeroSide_eq_of_riesz_conj`). The
conjugate prime side is PaperLib's `b = conj a`. For `a = χΛ` this is Weil's explicit formula for
`L(s, χ)` (`dirichlet_rieszWeil`), proved from TauCeti's Riesz formula with no further input.
GRH for `χ` enters only as a hypothesis, in the positivity statement
(`dirichlet_weil_positivity`).

## Main results

* `rieszWeight_neg_conj`: the zero weight is conj-even under `ρ ↦ 1 − ρ̄` symmetry.
* `zeroSide_eq_of_riesz_conj`: the generic step under the conjugate symmetry.
* `dirichlet_rieszWeil`: **Weil's explicit formula for `L(s, χ)`**, `χ ≠ 1` primitive.
* `re_eq_half_of_dirichletXi_eq_zero`, `dirichlet_weil_positivity`: under GRH for `χ`, the
  prime and archimedean side of `u ⋆ ũ` is `≥ 0`.

Classical: Dirichlet (1837) for `L(s, χ)`; Davenport, *Multiplicative Number Theory*, 3rd ed.,
ch. 9 for the functional equation, ch. 12 and 14 for the Hadamard product of `ξ_χ` and the
partial fractions of `L'/L(s, χ)`; Weil (1952) for the explicit formula as a distribution
identity.
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder

/-! ### The conj-even zero weight -/

section Generic

variable {f : ℂ → ℂ}

/-- **The zero weight is conj-even**: if the zeros are symmetric under `ρ ↦ 1 − ρ̄`, with
multiplicities, then `W(−x) = conj W(x)`. -/
theorem rieszWeight_neg_conj (hf : Differentiable ℂ f)
    (hsym : ∀ ρ, analyticOrderNatAt f (1 - conj ρ) = analyticOrderNatAt f ρ) (x : ℝ) :
    rieszWeight f (-x) = conj (rieszWeight f x) := by
  have hm : MeromorphicOn f univ := fun z _ ↦ (hf.analyticAt z).meromorphicAt
  have hd (ρ : ℂ) :
      MeromorphicOn.divisor f univ (1 - conj ρ) = MeromorphicOn.divisor f univ ρ := by
    rw [hm.divisor_eq_analyticOrderNatAt (hf.analyticAt _) (mem_univ _),
      hm.divisor_eq_analyticOrderNatAt (hf.analyticAt _) (mem_univ _), hsym]
  let S := (MeromorphicOn.divisor f univ).support
  have hmem (ρ : S) : 1 - conj (ρ : ℂ) ∈ S := by
    simpa only [S, Function.mem_support, hd] using ρ.2
  let e : S ≃ S :=
    { toFun := fun ρ ↦ ⟨1 - conj (ρ : ℂ), hmem ρ⟩
      invFun := fun ρ ↦ ⟨1 - conj (ρ : ℂ), hmem ρ⟩
      left_inv := fun ρ ↦ by ext; simp
      right_inv := fun ρ ↦ by ext; simp }
  rw [rieszWeight_eq_tsum, rieszWeight_eq_tsum, Complex.conj_tsum]
  refine Eq.trans ?_ (e.tsum_eq _)
  refine tsum_congr fun ρ ↦ ?_
  have h1 : conj ((1 - conj (ρ : ℂ)) * (1 - (1 - conj (ρ : ℂ)))) = ρ * (1 - ρ) := by
    simp only [map_mul, map_sub, map_one, conj_conj]
    ring
  have h2 : conj ((1 - conj (ρ : ℂ) - 1 / 2) * (x : ℂ)) = ((ρ : ℂ) - 1 / 2) * ((-x : ℝ) : ℂ) := by
    simp only [map_mul, map_sub, map_one, conj_conj, conj_ofReal, map_div₀, map_ofNat]
    push_cast
    ring
  show _ = conj (((MeromorphicOn.divisor f univ (1 - conj (ρ : ℂ))).toNat : ℂ) /
    ((1 - conj (ρ : ℂ)) * (1 - (1 - conj (ρ : ℂ)))) * cexp ((1 - conj (ρ : ℂ) - 1 / 2) * x))
  rw [hd, map_mul, map_div₀, map_natCast, ← Complex.exp_conj, h1, h2]

/-- The zero weight at `0` is real. -/
theorem conj_rieszWeight_zero (hf : Differentiable ℂ f)
    (hsym : ∀ ρ, analyticOrderNatAt f (1 - conj ρ) = analyticOrderNatAt f ρ) :
    conj (rieszWeight f 0) = rieszWeight f 0 := by
  simpa using (rieszWeight_neg_conj hf hsym 0).symm

end Generic

/-! ### The conj-even archimedean weight is continuous -/

/-- If `E(1)` is real, the conj-even extension of `x ↦ e^{−x/2} E(e^x)` is continuous. -/
theorem continuous_conjArchWeight {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1))
    (hE1 : conj (E 1) = E 1) : Continuous (conjArchWeight E) := by
  have hexp : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / 2) :=
    Complex.continuous_exp.comp (continuous_ofReal.neg.div_const 2)
  have hpos : ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / 2) * E (Real.exp x)) {x | 0 ≤ x} :=
    hexp.continuousOn.mul (hE.comp Real.continuous_exp.continuousOn
      fun x hx ↦ Real.one_le_exp hx)
  refine continuous_if_le continuous_const continuous_id hpos ?_ ?_
  · refine Complex.continuous_conj.comp_continuousOn ?_
    exact (hexp.comp continuous_neg).continuousOn.mul (hE.comp
      (Real.continuous_exp.comp continuous_neg).continuousOn
      fun x hx ↦ Real.one_le_exp (neg_nonneg.mpr hx))
  · rintro x rfl
    simp [hE1]

/-! ### From the Riesz formula to Weil's explicit formula, conjugate case -/

/-- The Green kernel is real. -/
theorem conj_greenKernel (t : ℝ) : conj (greenKernel t) = greenKernel t := by
  unfold greenKernel
  split_ifs <;> simp only [conj_ofReal, map_zero]

/-- `√n` is real. -/
theorem conj_natCast_cpow_half (n : ℕ) :
    conj ((n : ℂ) ^ (1 / 2 : ℂ)) = (n : ℂ) ^ (1 / 2 : ℂ) := by
  have h := Complex.ofReal_cpow (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (1 / 2)
  push_cast at h
  rw [← h, conj_ofReal]

/-- **Route B′, the generic step under `ρ ↦ 1 − ρ̄` symmetry.** If an entire `f` of order `< 2`,
with zeros in `0 < Re s < 1` symmetric under `ρ ↦ 1 − ρ̄`, satisfies the first Riesz formula
`Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) = Σ_{n ≤ y} a(n) (y/n − 1) + E(y)` for `y ≥ 1`, then for every test
function `Σ_ρ m_ρ û(ρ) = −Σ_n n^{−1/2} (a(n) u(log n) + conj a(n) u(−log n)) − ∫ B_E (L u)`,
with `B_E` the conj-even extension of `x ↦ e^{−x/2} E(e^x)`. -/
theorem zeroSide_eq_of_riesz_conj {f : ℂ → ℂ} {A : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Ioo 0 1)
    (hsym : ∀ ρ, analyticOrderNatAt f (1 - conj ρ) = analyticOrderNatAt f ρ)
    (a : ℕ → ℂ) {E : ℝ → ℂ} (hE : ContinuousOn E (Ici 1))
    (hriesz : ∀ y : ℝ, 1 ≤ y → rieszZeroSeries f y = rieszSum a y + E y)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide f u = -primeSide a (fun n ↦ conj (a n)) u - rieszArchConj E u := by
  obtain ⟨R₁, hR₁⟩ := exists_eq_zero_of_lt_abs hus
  obtain ⟨R₂, hR₂⟩ := exists_eq_zero_of_lt_abs (hasCompactSupport_weilLap hus)
  set N := ⌊Real.exp (max R₁ R₂)⌋₊
  have hL := continuous_weilLap hu
  have hLs := hasCompactSupport_weilLap hus
  have hE1 : conj (E 1) = E 1 := by
    have h0 := conj_rieszWeight_zero hf hsym
    rwa [rieszWeight, Real.exp_zero, hriesz 1 le_rfl, rieszSum_eq_zero_of_le_one a le_rfl,
      ofReal_zero, neg_zero, zero_div, Complex.exp_zero, one_mul, zero_add] at h0
  let k (n : ℕ) (x : ℝ) : ℂ :=
    a n / (n : ℂ) ^ (1 / 2 : ℂ) * (greenKernel (x - Real.log n) * weilLap u x) +
      conj (a n) / (n : ℂ) ^ (1 / 2 : ℂ) * (greenKernel (-x - Real.log n) * weilLap u x)
  let w (x : ℝ) : ℂ := conjArchWeight E x * weilLap u x
  have hW (x : ℝ) : rieszWeight f x * weilLap u x = ∑ n ∈ Finset.Icc 1 N, k n x + w x := by
    by_cases hx : R₂ < |x|
    · simp [k, w, hR₂ x hx]
    push Not at hx
    have hfl : ⌊Real.exp |x|⌋₊ ≤ N :=
      Nat.floor_le_floor (Real.exp_le_exp.mpr (hx.trans (le_max_right _ _)))
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hfl
      rw [rieszWeight, hriesz _ (Real.one_le_exp hx0), rieszSum_eq_sum_max_of_floor_le a hfl,
        mul_add, Finset.mul_sum, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        rw [mul_left_comm, cexp_mul_max_eq_greenKernel hn1]
        simp only [k]
        rw [greenKernel_of_nonpos (by linarith [Real.log_natCast_nonneg n] : -x - Real.log n ≤ 0)]
        ring
      · simp only [w, conjArchWeight, hx0, ↓reduceIte]
    · rw [abs_of_neg hx0] at hfl
      have hneg : rieszWeight f x = conj (rieszWeight f (-x)) := by
        simpa using rieszWeight_neg_conj hf hsym (-x)
      rw [hneg, rieszWeight, hriesz _ (Real.one_le_exp (neg_nonneg.mpr hx0.le)),
        rieszSum_eq_sum_max_of_floor_le a hfl, mul_add, Finset.mul_sum, map_add, map_sum,
        add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        rw [mul_left_comm, cexp_mul_max_eq_greenKernel hn1, map_mul, map_div₀, conj_greenKernel,
          conj_natCast_cpow_half]
        simp only [k]
        rw [greenKernel_of_nonpos (by linarith [Real.log_natCast_nonneg n] : x - Real.log n ≤ 0)]
        ring
      · simp only [w, conjArchWeight, not_le.mpr hx0, ↓reduceIte]
  have hk2 (n : ℕ) (σ : ℝ) :
      Integrable fun x : ℝ ↦ greenKernel (σ * x - Real.log n) * weilLap u x :=
    ((continuous_greenKernel.comp ((continuous_const.mul continuous_id).sub
      continuous_const)).mul hL).integrable_of_hasCompactSupport hLs.mul_left
  have h1 (n : ℕ) : Integrable fun x : ℝ ↦ greenKernel (x - Real.log n) * weilLap u x := by
    simpa only [one_mul] using hk2 n 1
  have h2 (n : ℕ) : Integrable fun x : ℝ ↦ greenKernel (-x - Real.log n) * weilLap u x := by
    simpa only [neg_one_mul] using hk2 n (-1)
  have hki (n : ℕ) : Integrable (k n) :=
    ((h1 n).const_mul _).add ((h2 n).const_mul _)
  have hwi : Integrable w :=
    ((continuous_conjArchWeight hE hE1).mul hL).integrable_of_hasCompactSupport hLs.mul_left
  have hint : ∫ x, rieszWeight f x * weilLap u x =
      (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℂ) ^ (1 / 2 : ℂ) * u (Real.log n) +
        conj (a n) / (n : ℂ) ^ (1 / 2 : ℂ) * u (-Real.log n))) + rieszArchConj E u := by
    simp_rw [hW]
    rw [integral_add (integrable_finsetSum _ fun n _ ↦ hki n) hwi,
      integral_finsetSum _ fun n _ ↦ hki n]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [k]
    rw [integral_add ((h1 n).const_mul _) ((h2 n).const_mul _), integral_const_mul,
      integral_const_mul, integral_greenKernel_mul_weilLap hu hus,
      integral_greenKernel_neg_mul_weilLap hu hus]
  have hprime : primeSide a (fun n ↦ conj (a n)) u =
      ∑ n ∈ Finset.Icc 1 N, (a n / (n : ℂ) ^ (1 / 2 : ℂ) * u (Real.log n) +
        conj (a n) / (n : ℂ) ^ (1 / 2 : ℂ) * u (-Real.log n)) := by
    rw [primeSide, tsum_eq_sum (s := Finset.Icc 1 N)]
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have hmN : N < m := by
        by_contra hle
        push Not at hle
        exact hm (Finset.mem_Icc.mpr ⟨hm0, hle⟩)
      have hlog : R₁ < Real.log m := by
        have hlt : Real.exp (max R₁ R₂) < m :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hmN)
        rw [Real.lt_log_iff_exp_lt (by positivity)]
        exact (Real.exp_le_exp.mpr (le_max_left _ _)).trans_lt hlt
      have h1 : u (Real.log m) = 0 := hR₁ _ (hlog.trans_le (le_abs_self _))
      have h2 : u (-Real.log m) = 0 :=
        hR₁ _ (by rw [abs_neg]; exact hlog.trans_le (le_abs_self _))
      simp [h1, h2]
  have hZ := integral_rieszWeight_mul_weilLap h hf hA hstrip hu hus
  rw [hint, ← hprime] at hZ
  linear_combination hZ

/-! ### Dirichlet characters -/

section Dirichlet

variable (χ : PrimitiveDirichletCharacter)

/-- The shape `archRieszMain` is continuous on `y ≥ 1`. -/
theorem continuousOn_archRieszMain (κ c : ℂ) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (archRieszMain κ c m δ) (Ici 1) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  exact ((continuous_const.mul continuous_ofReal).continuousOn.sub
    (continuousOn_rieszGammaCorrection hδ zero_lt_two)).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))

/-- TauCeti's first Riesz explicit formula for `χ ≠ 1` primitive, solved for the zero series of
`ξ_χ`. -/
theorem rieszZeroSeries_dirichletXi (hχ : χ ≠ 1) {y : ℝ} (hy : 1 ≤ y) :
    rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion y =
      rieszSum (fun n ↦ χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ)) y +
        archRieszMain (logDeriv χ.character.LFunction 1)
          (logDerivFinitePart χ.character.LFunction 0)
          ((meromorphicOrderAt χ.character.LFunction 0).untop₀ : ℝ)
          χ.character.gammaPoleOffset y := by
  have h := χ.rieszRemainder_eq_rieszZeroSide hχ hy
  rw [PrimitiveDirichletCharacter.rieszRemainder_of_ne_one hχ,
    DirichletCharacter.rieszZeroSide_def] at h
  rw [archRieszMain, ofReal_intCast]
  linear_combination -h

/-- The zeros of `ξ_χ` are symmetric under `ρ ↦ 1 − ρ̄`, with multiplicities. -/
theorem analyticOrderNatAt_dirichletXi_one_sub_conj (ρ : ℂ) :
    analyticOrderNatAt (dirichletData χ.character χ.isPrimitive).entireCompletion (1 - conj ρ) =
      analyticOrderNatAt (dirichletData χ.character χ.isPrimitive).entireCompletion ρ := by
  rw [analyticOrderNatAt, analyticOrderNatAt,
    analyticOrderAt_dirichletData_entireCompletion_one_sub_conj]

/-- **Weil's explicit formula for `L(s, χ)`, proved**: for `χ ≠ 1` primitive and every
`u ∈ C²_c(ℝ, ℂ)`, `Σ_ρ m_ρ û(ρ) = −Σ_n n^{−1/2} (χ(n)Λ(n) u(log n) + χ̄(n)Λ(n) u(−log n)) −
∫ B_E (L u)`, the zeros those of `ξ_χ` and `B_E` the conj-even archimedean weight. -/
theorem dirichlet_rieszWeil (hχ : χ ≠ 1) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    zeroSide (dirichletData χ.character χ.isPrimitive).entireCompletion u =
      -primeSide (fun n ↦ χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (fun n ↦ conj (χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))) u -
      rieszArchConj (archRieszMain (logDeriv χ.character.LFunction 1)
        (logDerivFinitePart χ.character.LFunction 0)
        ((meromorphicOrderAt χ.character.LFunction 0).untop₀ : ℝ)
        χ.character.gammaPoleOffset) u :=
  zeroSide_eq_of_riesz_conj (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive)
    (dirichletData_hasMeromorphicContinuation χ.character
      χ.isPrimitive).differentiable_entireCompletion
    (by norm_num)
    (fun _ hρ ↦ re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
    (analyticOrderNatAt_dirichletXi_one_sub_conj χ) _
    (continuousOn_archRieszMain _ _ _ χ.character.gammaPoleOffset_pos)
    (fun _ hy ↦ rieszZeroSeries_dirichletXi χ hχ hy) hu hus

/-- GRH for `χ` (TauCeti's `DirichletGRH`, about `L(s, χ)`) puts every zero of `ξ_χ` on the
line. -/
theorem re_eq_half_of_dirichletXi_eq_zero (hGRH : DirichletGRH χ.character) {ρ : ℂ}
    (hρ : (dirichletData χ.character χ.isPrimitive).entireCompletion ρ = 0) : ρ.re = 1 / 2 := by
  have hstrip :=
    re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ
  have hL := (dirichletData_entireCompletion_eq_zero_iff χ.character χ.isPrimitive
    hstrip.1).mp hρ
  refine hGRH.re_eq hstrip.1 (.inr fun h1 ↦ ?_) hL
  rw [h1, one_re] at hstrip
  exact lt_irrefl _ hstrip.2

/-- **E2 for `L(s, χ)`**: under GRH for `χ` (a hypothesis), the prime and archimedean side of
`u ⋆ ũ` is `≥ 0`. -/
theorem dirichlet_weil_positivity (hχ : χ ≠ 1) (hGRH : DirichletGRH χ.character) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    0 ≤ -primeSide (fun n ↦ χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (fun n ↦ conj (χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ)))
        (weilConv u (weilAdjoint u)) -
      rieszArchConj (archRieszMain (logDeriv χ.character.LFunction 1)
        (logDerivFinitePart χ.character.LFunction 0)
        ((meromorphicOrderAt χ.character.LFunction 0).untop₀ : ℝ)
        χ.character.gammaPoleOffset) (weilConv u (weilAdjoint u)) := by
  rw [← dirichlet_rieszWeil χ hχ (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ re_eq_half_of_dirichletXi_eq_zero χ hGRH hρ)
    hu.continuous hus

end Dirichlet

end TauTrack.ExplicitFormula
