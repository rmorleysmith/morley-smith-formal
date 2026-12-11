module

public import TauTrack.ExplicitFormula.ArchCompareDedekind
public import TauTrack.ExplicitFormula.RieszWeilDirichlet
public import TauTrack.ExplicitFormula.ArchByPartsDirichlet
public import TauTrack.ExplicitFormula.DirichletOrigin
import Mathlib.Tactic

/-!
# Weil's explicit formula for Dirichlet `L`-functions in PaperLib's shape, as a theorem (S75)

For a primitive Dirichlet character `χ ≠ 1` of conductor `N` and parity `a` (`0` even, `1` odd),
TauCeti's completion `N^{s/2} Γ_ℝ(s + a) L(s, χ)` is, up to a constant, PaperLib's
`Q^s Γ(s/2 + a/2) L(s, χ)` with `Q = (N/π)^{1/2}`, so the archimedean kernel is
`log(N/π) + ½(ψ(1/4 + a/2 + ir/2) + conj ψ(1/4 + a/2 + ir/2))` (`dirichletArchKernel`). There is no
pole. The prime side is `χ(n)Λ(n)` against `u(log n)` and its conjugate against `u(−log n)`.

Route B′ for `χ` (`S75/RieszWeilDirichlet.lean`) uses the conj-even weight, since the zeros are
symmetric under `ρ ↦ 1 − ρ̄`. Its archimedean term is evaluated by parts in
`S75/ArchByPartsDirichlet.lean`; a term `(c − c̄ − κ + κ̄) u′(0)` appears, with `κ = L'/L(1, χ)` and
`c` the finite part of `L'/L` at `0`. It vanishes because `c = −κ̄ + γ − log(N/2π)`
(`S75/DirichletOrigin.lean`), which is also what turns `κ` and `c` into PaperLib's `log(N/π)`.

* Odd `χ`: the rates agree with no shift (`2n + 3/2` on both sides), there is no zero at `0`, and
  the constants close by the alternating harmonic series `Σ(1/(2n+2) − 1/(2n+1)) = −log 2`.
* Even `χ`: the rates shift by one (`2n + 1/2` against `2n + 5/2`), as for `ζ`; the left-over
  `∫_0^∞ e^{−t/2} v` is absorbed by the zero of `L(·, χ)` at `0` (the term `−t e^{−t/2}`).

## Main results

* `hasSum_one_div_add_one_sub_neg_log_two`: `Σ_n (1/(n+1) − 1/(2n+1) − 1/(2n+2)) = −log 2`.
* `dirichletArchKernel`, `dirichletArchSide`, `DirichletExplicitFormula`: PaperLib's shape.
* `dirichletArchSide_eq`: the two archimedean forms agree.
* `dirichletExplicitFormula`: **Weil's explicit formula for every primitive `χ ≠ 1`.**
* `dirichlet_weil_positivity_paperLib`: under GRH for `χ` (a hypothesis), `W_χ(u ⋆ ũ) ≥ 0`.

Classical: Dirichlet (1837); Davenport, *Multiplicative Number Theory*, ch. 9 and 12; Weil (1952).
-/

@[expose] public section

namespace TauTrack.ExplicitFormula

open Complex MeasureTheory Set Filter Topology TauCeti TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder

/-- The alternating harmonic series: `Σ_n (1/(n+1) − 1/(2n+1) − 1/(2n+2)) = −log 2`. -/
theorem hasSum_one_div_add_one_sub_neg_log_two :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (2 * n + 1) - 1 / (2 * n + 2))
      (-Real.log 2) := by
  have hpart (K : ℕ) : ∑ n ∈ Finset.range K,
      (1 / ((n : ℝ) + 1) - 1 / (2 * n + 1) - 1 / (2 * n + 2)) =
        (harmonic K : ℝ) - harmonic (2 * K) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by ring,
        harmonic_succ K, harmonic_succ (2 * K + 1), harmonic_succ (2 * K)]
      push_cast
      ring
  have hval : ∀ᶠ K : ℕ in atTop, (harmonic K : ℝ) - harmonic (2 * K) =
      Real.eulerMascheroniSeq' K - Real.eulerMascheroniSeq' (2 * K) - Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : K ≠ 0 := by omega
    have h2K : 2 * K ≠ 0 := by omega
    simp only [Real.eulerMascheroniSeq', hK0, h2K, ite_false]
    push_cast
    rw [Real.log_mul two_ne_zero (by exact_mod_cast hK0)]
    ring
  have hlim : Tendsto (fun K : ℕ ↦ Real.eulerMascheroniSeq' K -
      Real.eulerMascheroniSeq' (2 * K) - Real.log 2) atTop
      (𝓝 (Real.eulerMascheroniConstant - Real.eulerMascheroniConstant - Real.log 2)) :=
    (Real.tendsto_eulerMascheroniSeq'.sub (Real.tendsto_eulerMascheroniSeq'.comp
      (tendsto_atTop_mono (fun K ↦ by dsimp only [id]; omega) tendsto_id))).sub_const _
  rw [sub_self, zero_sub] at hlim
  have hnn (n : ℕ) : 0 ≤ -(1 / ((n : ℝ) + 1) - 1 / (2 * n + 1) - 1 / (2 * n + 2)) := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [neg_nonneg, sub_sub, sub_nonpos, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := (hasSum_iff_tendsto_nat_of_nonneg hnn (Real.log 2)).mpr ?_
  · simpa only [neg_neg] using this.neg
  · simp_rw [Finset.sum_neg_distrib, hpart]
    simpa using (hlim.congr' (hval.mono fun K hK ↦ hK.symm)).neg

variable {N : ℕ} [NeZero N]

/-- The parity `a` of a Dirichlet character, `2 − δ`: `0` if even, `1` if odd. -/
noncomputable def dirichletParity (χ : DirichletCharacter ℂ N) : ℝ := 2 - χ.gammaPoleOffset

omit [NeZero N] in
theorem dirichletParity_nonneg (χ : DirichletCharacter ℂ N) : 0 ≤ dirichletParity χ / 2 := by
  rcases χ.even_or_odd with he | ho
  · rw [dirichletParity, χ.gammaPoleOffset_of_even he]; norm_num
  · rw [dirichletParity, χ.gammaPoleOffset_of_odd ho]; norm_num

/-- **PaperLib's archimedean kernel for `L(s, χ)`**: `2 log Q = log(N/π)` and one gamma factor
`Γ(s/2 + a/2)`. -/
noncomputable def dirichletArchKernel (χ : DirichletCharacter ℂ N) (r : ℝ) : ℂ :=
  ((Real.log N - Real.log Real.pi : ℝ) : ℂ) + gammaArchKernel (1 / 2) (dirichletParity χ / 2) r

/-- The archimedean term of `L(s, χ)`: `(1/2π) ∫ û(1/2 + ir) K_χ(r) dr`. -/
noncomputable def dirichletArchSide (χ : DirichletCharacter ℂ N) (u : ℝ → ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r * dirichletArchKernel χ r

omit [NeZero N] in
/-- PaperLib's term split into the constant `log(N/π) u(0)` and the gamma factor. -/
theorem dirichletArchSide_eq_add (χ : DirichletCharacter ℂ N) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    dirichletArchSide χ u = ((Real.log N - Real.log Real.pi : ℝ) : ℂ) * u 0 +
      1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) (dirichletParity χ / 2) r := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := integrable_critFourier hu hus
  have hgk := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2)
    (dirichletParity_nonneg χ) hu hus
  have hfun : (fun r ↦ critFourier u r * dirichletArchKernel χ r) = fun r ↦
      ((Real.log N - Real.log Real.pi : ℝ) : ℂ) * critFourier u r +
        critFourier u r * gammaArchKernel (1 / 2) (dirichletParity χ / 2) r := by
    ext r
    rw [dirichletArchKernel]
    ring
  rw [dirichletArchSide, hfun, integral_add (hg.const_mul _) hgk, integral_const_mul,
    integral_critFourier hu hus]
  field_simp

/-- **The two archimedean forms agree for `L(s, χ)`**: PaperLib's term is minus route B′'s
conj-even archimedean integral. The `u′(0)` term of the by-parts evaluation vanishes, and `κ`, `c`
become `log(N/π)`, by `c = −κ̄ + γ − log(N/2π)`. -/
theorem dirichletArchSide_eq (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    dirichletArchSide χ u = -rieszArchConj (archRieszMain (logDeriv χ.LFunction 1)
      (logDerivFinitePart χ.LFunction 0) ((meromorphicOrderAt χ.LFunction 0).untop₀ : ℝ)
      χ.gammaPoleOffset) u := by
  have hc := logDerivFinitePart_LFunction_zero_eq χ hχ hne
  set κ := logDeriv χ.LFunction 1
  set c := logDerivFinitePart χ.LFunction 0
  have hcc : conj c = -κ + Real.eulerMascheroniConstant - (Real.log (N / (2 * Real.pi)) : ℂ) := by
    rw [hc]
    simp only [map_sub, map_add, map_neg, Complex.conj_conj, Complex.conj_ofReal]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hlog : (Real.log (N / (2 * Real.pi)) : ℂ) =
      Real.log N - Real.log 2 - Real.log Real.pi := by
    rw [Real.log_div hN (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      Real.log_mul two_ne_zero Real.pi_ne_zero]
    push_cast
    ring
  rw [untop₀_meromorphicOrderAt_LFunction_zero_real χ hχ hne, dirichletArchSide_eq_add χ hu hus]
  rcases χ.even_or_odd with he | ho
  · -- even: the rates shift by one, the zero at `0` absorbs `∫ e^{−t/2} v`
    have ha : dirichletParity χ = 0 := by
      rw [dirichletParity, χ.gammaPoleOffset_of_even he]; norm_num
    rw [χ.gammaPoleOffset_of_even he, ha]
    have hP := hasSum_gammaArchSide (lam := 1 / 2) (mu := 0 / 2) (by norm_num) (by norm_num) hu hus
    have hP' := (hasSum_nat_add_iff' 1).mpr hP
    have hsh : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 0 / 2) / (1 / 2) + 1 / 2 = 2 + 2 * n + 1 / 2 :=
      fun n ↦ by push_cast; ring
    have h0 : (((0 : ℕ) : ℝ) + 0 / 2) / (1 / 2) + 1 / 2 = 1 / 2 := by norm_num
    simp only [hsh, Finset.sum_range_one, h0, one_div_mul_eq_div] at hP'
    have hsum := hP'.add
      (hasSum_rieszArchConj_archRieszMain κ c (2 - 1) (by norm_num : (0 : ℝ) < 2) hu hus)
    have hT := (Complex.hasSum_ofReal.mpr hasSum_neg_log_two).mul_left (u 0)
    have huniq := hsum.unique (by
      convert hT using 1
      ext n
      have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have h1' : 1 + (n : ℂ) ≠ 0 := by rw [add_comm]; exact h1
      push_cast
      field_simp
      ring)
    rw [hlog] at hc hcc
    push_cast at huniq hc hcc ⊢
    linear_combination huniq + (u 0 / 2 + deriv u 0) * hc + (u 0 / 2 - deriv u 0) * hcc
  · -- odd: no shift, no zero at `0`
    have ha : dirichletParity χ = 1 := by
      rw [dirichletParity, χ.gammaPoleOffset_of_odd ho]; norm_num
    rw [χ.gammaPoleOffset_of_odd ho, ha]
    have hP := hasSum_gammaArchSide (lam := 1 / 2) (mu := 1 / 2) (by norm_num) (by norm_num) hu hus
    have hsh : ∀ n : ℕ, ((n : ℝ) + 1 / 2) / (1 / 2) + 1 / 2 = 1 + 2 * n + 1 / 2 :=
      fun n ↦ by ring
    simp only [hsh] at hP
    have hsum := hP.add
      (hasSum_rieszArchConj_archRieszMain κ c (1 - 1) (by norm_num : (0 : ℝ) < 1) hu hus)
    have hT := (Complex.hasSum_ofReal.mpr hasSum_one_div_add_one_sub_neg_log_two).mul_left (u 0)
    have huniq := hsum.unique (by
      convert hT using 1
      ext n
      have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have h1' : 1 + (n : ℂ) ≠ 0 := by rw [add_comm]; exact h1
      have h2 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
      have h2' : 1 + 2 * (n : ℂ) ≠ 0 := by rw [add_comm]; exact h2
      have h3 : 2 * (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
      have h3' : 1 + 2 * (n : ℂ) + 1 ≠ 0 := by convert h3 using 1; ring
      have h3'' : 2 + (n : ℂ) * 2 ≠ 0 := by convert h3 using 1; ring
      push_cast
      field_simp
      ring)
    rw [hlog] at hc hcc
    push_cast at huniq hc hcc ⊢
    linear_combination huniq + (u 0 / 2 + deriv u 0) * hc + (u 0 / 2 - deriv u 0) * hcc

/-- **Weil's explicit formula for a primitive `χ ≠ 1` in PaperLib's shape**: zeros of the entire
completion, no polar term, the archimedean term, prime side `χΛ` and its conjugate. -/
def DirichletExplicitFormula (χ : PrimitiveDirichletCharacter) : Prop :=
  ExplicitFormulaFor (dirichletData χ.character χ.isPrimitive).entireCompletion (fun _ ↦ 0)
    (dirichletArchSide χ.character)
    (fun n ↦ χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))
    (fun n ↦ conj (χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ)))

/-- **Weil's explicit formula for every primitive Dirichlet character `χ ≠ 1`, real or complex, in
PaperLib's shape, is a theorem**: route B′ (`dirichlet_rieszWeil`) with the archimedean forms
matched (`dirichletArchSide_eq`). -/
theorem dirichletExplicitFormula (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    DirichletExplicitFormula χ := by
  unfold DirichletExplicitFormula ExplicitFormulaFor
  intro u hu hus
  have hne : χ.character ≠ 1 := fun h ↦ hχ (χ.character_eq_one_iff.mp h)
  have h := dirichletArchSide_eq χ.character χ.isPrimitive hne hu hus
  rw [dirichlet_rieszWeil χ hχ hu hus]
  simp only [zero_add]
  linear_combination -h

/-- **Weil positivity for `L(s, χ)` in PaperLib's shape, under GRH for `χ`** (a hypothesis):
`(1/2π) ∫ û(1/2 + ir) K_χ(r) dr − Σ n^{−1/2}(χΛ(n) u(log n) + conj(χΛ(n)) u(−log n)) ≥ 0` for
`u ⋆ ũ`. -/
theorem dirichlet_weil_positivity_paperLib (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1)
    (hGRH : DirichletGRH χ.character) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    0 ≤ dirichletArchSide χ.character (weilConv u (weilAdjoint u)) -
      primeSide (fun n ↦ χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (fun n ↦ conj (χ.character n * (ArithmeticFunction.vonMangoldt n : ℂ)))
        (weilConv u (weilAdjoint u)) := by
  have h := dirichletExplicitFormula χ hχ _ (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)
  simp only [zero_add] at h
  rw [← h]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ re_eq_half_of_dirichletXi_eq_zero χ hGRH hρ)
    hu.continuous hus

end TauTrack.ExplicitFormula
