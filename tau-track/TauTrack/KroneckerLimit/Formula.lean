module

public import TauTrack.KroneckerLimit.RowSum
public import TauTrack.KroneckerLimit.RowBound
public import TauTrack.Zeros.RealEisenstein
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Kronecker's first limit formula

For `z = x + iy` in the upper half-plane, the real-analytic Eisenstein series of the torus
`ℂ/(ℤ + ℤz)`, `E*(z, s) = Σ_{(c,d) ≠ 0} y^s/|cz + d|^{2s}` (`realEisenstein`), has a simple pole at
`s = 1` with residue `π`, and

**`E*(z, s) − π/(s − 1) → 2π(γ − log 2 − log(√y·|η(z)|²))`   as `s → 1⁺`**

(`tendsto_realEisenstein_sub_pole`). The constant term is Dedekind's eta at the torus. The statement
in this normalisation is recorded in `docs/batches/S45-progress.md` (stage 8(a)) from a secondary source
that cites Lang, *Elliptic Functions*, ch. 20, and Siegel's Tata lectures.

TauCeti `main` has the same theorem since 26 Nov 2026 (PR #46034, `UpperHalfPlane.tendsto_epsteinZeta_sub` in
`NumberTheory/ModularForms/DedekindEta/LimitFormula.lean`, adapted from grh-lean), by the same route; it is
not at the TauCeti commit pinned here (`522d48f`).

The proof reads the lattice row by row (CS-K in `docs/batches/S54-progress.md`):
1. `realEisenstein_eq_rows`: `E*(z, s) = 2y^sζ(2s) + 2Σ_{c ≥ 1} y^s·S_c(s)`, `S_c(s) = Σ_d |cz + d|^{−2s}`.
2. Each row is its integral plus a remainder (`KroneckerLimit/RowBound.lean`):
   `S_c(s) = (cy)^{1−2s}·B(½, s − ½) + R_c(s)`, `|R_c(s)| ≤ 2(cy)^{−2s}`.
3. `tsum_rows_eq`: the integrals add up to `y^{1−s}·B(½, s − ½)·ζ(2s − 1)`. Its Laurent expansion at
   `s = 1` is `π/(s − 1) + 2πγ − π log y − 2π log 2 + O(s − 1)`: `ζ(σ) − 1/(σ − 1) → γ` (Mathlib) and
   `B(½, s − ½)` has value `π` and derivative `−2π log 2` at `s = 1` (`hasDerivAt_betaHalf`, from
   Mathlib's `Γ'(1) = −γ` and `Γ'(½) = −√π(γ + 2 log 2)`).
4. `tendsto_tsum_rowRem`: the remainders converge to their values at `s = 1`, by Tannery's theorem.
5. At `s = 1` the remainders add up to `−2π log|η(z)| − π²y/6` (`tsum_row_excess`, `KroneckerLimit/RowSum.lean`).

The pieces: `π²y/3 + (2πγ − π log y − 2π log 2) + 2(−2π log|η| − π²y/6)`
`= 2π(γ − log 2 − log(√y·|η|²))`.

S54 strand K, K1 (the unpublished plan of S54).
-/

@[expose] public section

open Complex ModularForm Filter Topology
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.KroneckerLimit

/-! ### The real zeta function near `1` and at `2` -/

/-- `ζ(σ) = Σ_{n ≥ 1} n^{−σ}` for real `σ`. -/
noncomputable def zetaR (σ : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)

theorem summable_zetaR {σ : ℝ} (hσ : 1 < σ) : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
  simpa using h

theorem ofReal_zetaR {σ : ℝ} (hσ : 1 < σ) : (zetaR σ : ℂ) = riemannZeta σ := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), zetaR, Complex.ofReal_tsum]
  congr 1 with n
  rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.cpow_neg, one_div]
  push_cast
  rfl

/-- **`ζ(σ) − 1/(σ − 1) → γ` as `σ → 1⁺`**, for the real series. -/
theorem tendsto_zetaR_sub_one_div :
    Tendsto (fun σ : ℝ ↦ zetaR σ - 1 / (σ - 1)) (𝓝[>] 1) (𝓝 Real.eulerMascheroniConstant) := by
  have h := (Complex.continuous_re.tendsto _).comp
    ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right
  rw [Complex.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  simp only [Function.comp_apply, ← ofReal_zetaR hσ]
  rw [Complex.sub_re, Complex.ofReal_re]
  congr 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

/-- `ζ(2s) → π²/6` as `s → 1⁺`. -/
theorem tendsto_zetaR_two_mul :
    Tendsto (fun s : ℝ ↦ zetaR (2 * s)) (𝓝[>] 1) (𝓝 (π ^ 2 / 6)) := by
  have hc : ContinuousAt riemannZeta 2 :=
    (differentiableAt_riemannZeta (by norm_num)).continuousAt
  have h1 : Tendsto (fun s : ℝ ↦ (2 : ℂ) * s) (𝓝[>] 1) (𝓝 2) := by
    have h : Tendsto (fun s : ℝ ↦ (2 : ℂ) * s) (𝓝 1) (𝓝 2) := by
      have hc' : Continuous (fun s : ℝ ↦ (2 : ℂ) * s) := by fun_prop
      simpa using hc'.tendsto (1 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  have h2 := (Complex.continuous_re.tendsto _).comp (hc.tendsto.comp h1)
  rw [riemannZeta_two, show ((π : ℂ) ^ 2 / 6) = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < 2 * s := by have := hs.out; linarith
  have e := ofReal_zetaR hs'
  push_cast at e
  simp only [Function.comp_apply]
  rw [← e, Complex.ofReal_re]

/-! ### `B(½, s − ½)` near `s = 1` -/

/-- `B(½, s − ½) = Γ(½)Γ(s − ½)/Γ(s)`. -/
noncomputable def betaHalf (s : ℝ) : ℝ := ProbabilityTheory.beta (1 / 2) (s - 1 / 2)

theorem betaHalf_eq : betaHalf = fun s ↦ Real.Gamma (1 / 2) * Real.Gamma (s - 1 / 2) / Real.Gamma s := by
  funext s
  rw [betaHalf, ProbabilityTheory.beta, add_sub_cancel]

theorem betaHalf_one : betaHalf 1 = π := by
  rw [betaHalf_eq]
  norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]

/-- **`B(½, s − ½)` has derivative `−2π log 2` at `s = 1`.** -/
theorem hasDerivAt_betaHalf : HasDerivAt betaHalf (-(2 * π * Real.log 2)) 1 := by
  have hG1 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s - 1 / 2))
      (-√π * (Real.eulerMascheroniConstant + 2 * Real.log 2)) 1 := by
    apply HasDerivAt.comp_sub_const
    convert Real.hasDerivAt_Gamma_one_half using 1
    norm_num
  have h := (hG1.const_mul (Real.Gamma (1 / 2))).div Real.hasDerivAt_Gamma_one
    (by rw [Real.Gamma_one]; exact one_ne_zero)
  rw [betaHalf_eq]
  convert h using 1
  have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  linear_combination (2 * Real.log 2) * hπ

/-- The integral term `y^{1−s}·B(½, s − ½)`. -/
noncomputable def mainTerm (y s : ℝ) : ℝ := y ^ (1 - s) * betaHalf s

theorem mainTerm_one (y : ℝ) : mainTerm y 1 = π := by
  rw [mainTerm, sub_self, Real.rpow_zero, one_mul, betaHalf_one]

theorem hasDerivAt_mainTerm {y : ℝ} (hy : 0 < y) :
    HasDerivAt (mainTerm y) (-(π * Real.log y) - 2 * π * Real.log 2) 1 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ y ^ (1 - s)) (-Real.log y) 1 := by
    have h := (Real.hasStrictDerivAt_const_rpow hy (1 - 1)).hasDerivAt.comp 1
      ((hasDerivAt_id' (1 : ℝ)).const_sub 1)
    simp only [sub_self, Real.rpow_zero, one_mul, mul_neg, mul_one] at h
    exact h
  have h := h1.mul hasDerivAt_betaHalf
  unfold mainTerm
  convert h using 1
  rw [betaHalf_one, sub_self, Real.rpow_zero]
  ring

/-- **The Laurent constant of the integral terms**: `(y^{1−s}B(½, s − ½) − π)/(s − 1) →
`−π log y − 2π log 2`. -/
theorem tendsto_mainTerm_slope {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : ℝ ↦ (mainTerm y s - π) / (s - 1)) (𝓝[>] 1)
      (𝓝 (-(π * Real.log y) - 2 * π * Real.log 2)) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_mainTerm hy)).mono_left
    (nhdsWithin_mono (1 : ℝ) (show Set.Ioi (1 : ℝ) ⊆ {1}ᶜ from
      fun s hs ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hs)))
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  rw [slope_def_field, mainTerm_one]

theorem tendsto_mainTerm {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : ℝ ↦ mainTerm y s) (𝓝[>] 1) (𝓝 π) := by
  have h : Tendsto (mainTerm y) (𝓝[>] 1) (𝓝 (mainTerm y 1)) :=
    (hasDerivAt_mainTerm hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rwa [mainTerm_one] at h

/-! ### The rows of the torus -/

/-- The height `(c + 1)y` of the row `c + 1`. -/
noncomputable def rowA (z : ℍ) (c : ℕ) : ℝ := ((c : ℝ) + 1) * z.im

/-- The offset `(c + 1)x` of the row `c + 1`. -/
noncomputable def rowU (z : ℍ) (c : ℕ) : ℝ := ((c : ℝ) + 1) * z.re

theorem rowA_pos (z : ℍ) (c : ℕ) : 0 < rowA z c := mul_pos (by positivity) z.im_pos

/-- The row `c + 1` of `E*(z, s)` without the factor `y^s`: `Σ_d |(c + 1)z + d|^{−2s}`. -/
noncomputable def rowS (s : ℝ) (z : ℍ) (c : ℕ) : ℝ :=
  ∑' d : ℤ, rowFun s (rowU z c) (rowA z c) d

/-- The row minus its integral. -/
noncomputable def rowRem (s : ℝ) (z : ℍ) (c : ℕ) : ℝ :=
  rowS s z c - rowA z c ^ (1 - 2 * s) * betaHalf s

theorem normSq_row (z : ℍ) (c : ℕ) (d : ℤ) :
    ‖((c : ℂ) + 1) * z + d‖ ^ 2 = ((d : ℝ) + rowU z c) ^ 2 + rowA z c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, rowU, rowA]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  simp
  ring

theorem epsteinTerm_row (s : ℝ) (z : ℍ) (c : ℕ) (d : ℤ) :
    epsteinTerm s z ![(c : ℤ) + 1, d] = z.im ^ s * rowFun s (rowU z c) (rowA z c) d := by
  simp only [epsteinTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1
  rw [← sq_rpow_neg (norm_nonneg _) s, rowFun]
  congr 1
  push_cast
  exact normSq_row z c d

theorem epsteinTerm_neg_row (s : ℝ) (z : ℍ) (c d : ℤ) :
    epsteinTerm s z ![-c, d] = epsteinTerm s z ![c, -d] := by
  simp only [epsteinTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 2
  rw [← norm_neg]
  congr 1
  push_cast
  ring

/-- The lattice of the torus as a sum of rows. -/
theorem hasSum_rows {s : ℝ} (hs : 1 < s) (z : ℍ) :
    HasSum (fun c : ℤ ↦ ∑' d : ℤ, epsteinTerm s z ![c, d]) (realEisenstein s z) := by
  have h : HasSum (epsteinTerm s z) (realEisenstein s z) := (summable_epsteinTerm hs z).hasSum
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  have h' : HasSum (fun p : ℤ × ℤ ↦ epsteinTerm s z ![p.1, p.2]) (realEisenstein s z) := by
    convert h using 1
    funext p
    simp
  exact h'.prod_fiberwise fun c ↦ (h'.summable.prod_factor c).hasSum

/-- The row `c = 0`: `Σ_{d ≠ 0} y^s|d|^{−2s} = 2y^sζ(2s)`. -/
theorem hasSum_row_zero {s : ℝ} (hs : 1 < s) (z : ℍ) :
    HasSum (fun d : ℤ ↦ epsteinTerm s z ![0, d]) (2 * (z.im ^ s * zetaR (2 * s))) := by
  have hz : (fun d : ℤ ↦ epsteinTerm s z ![0, d]) =
      fun d : ℤ ↦ z.im ^ s * ‖(d : ℂ)‖ ^ (-(2 * s)) := by
    funext d
    simp [epsteinTerm]
  rw [hz]
  have hpos : ∀ n : ℕ, ‖(((n : ℤ) + 1 : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
    intro n
    rw [show (((n : ℤ) + 1 : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  have h1 : HasSum (fun n : ℕ ↦ z.im ^ s * ‖(((n : ℤ) + 1 : ℤ) : ℂ)‖ ^ (-(2 * s)))
      (z.im ^ s * zetaR (2 * s)) := by
    simp_rw [hpos]
    exact (summable_zetaR (by linarith : 1 < 2 * s)).hasSum.mul_left _
  have hneg : ∀ n : ℕ, ‖((-((n : ℤ) + 1) : ℤ) : ℂ)‖ = ‖(((n : ℤ) + 1 : ℤ) : ℂ)‖ := fun n ↦ by
    rw [Int.cast_neg, norm_neg]
  have h2 : HasSum (fun n : ℕ ↦ z.im ^ s * ‖((-((n : ℤ) + 1) : ℤ) : ℂ)‖ ^ (-(2 * s)))
      (z.im ^ s * zetaR (2 * s)) := by
    simp_rw [hneg]
    exact h1
  have h := HasSum.of_add_one_of_neg_add_one
    (f := fun d : ℤ ↦ z.im ^ s * ‖(d : ℂ)‖ ^ (-(2 * s))) h1 h2
  convert h using 1
  simp only [Int.cast_zero, norm_zero]
  rw [Real.zero_rpow (by linarith : -(2 * s) ≠ 0)]
  ring

/-- **The rows of `E*`**: `E*(z, s) = 2y^sζ(2s) + 2Σ_{c ≥ 1} y^s·S_c(s)` for `s > 1`. -/
theorem realEisenstein_eq_rows {s : ℝ} (hs : 1 < s) (z : ℍ) :
    realEisenstein s z = 2 * (z.im ^ s * zetaR (2 * s)) + 2 * ∑' c : ℕ, z.im ^ s * rowS s z c := by
  set G := fun c : ℤ ↦ ∑' d : ℤ, epsteinTerm s z ![c, d] with hG
  have hrows : HasSum G (realEisenstein s z) := hasSum_rows hs z
  have hpos : ∀ n : ℕ, G ((n : ℤ) + 1) = z.im ^ s * rowS s z n := by
    intro n
    simp only [hG, epsteinTerm_row, rowS, tsum_mul_left]
  have hneg : ∀ n : ℕ, G (-((n : ℤ) + 1)) = G ((n : ℤ) + 1) := by
    intro n
    simp only [hG]
    rw [← (Equiv.neg ℤ).tsum_eq (fun d ↦ epsteinTerm s z ![(n : ℤ) + 1, d])]
    apply tsum_congr
    intro d
    rw [epsteinTerm_neg_row]
    rfl
  have hzero : G 0 = 2 * (z.im ^ s * zetaR (2 * s)) := (hasSum_row_zero hs z).tsum_eq
  have hsum1 : Summable fun n : ℕ ↦ G ((n : ℤ) + 1) :=
    hrows.summable.comp_injective fun a b h ↦ by simpa using h
  have hsum2 : HasSum (fun n : ℕ ↦ G (-((n : ℤ) + 1))) (∑' n : ℕ, G ((n : ℤ) + 1)) := by
    simp_rw [hneg]
    exact hsum1.hasSum
  have h := hsum1.hasSum.of_add_one_of_neg_add_one hsum2
  rw [hrows.unique h, hzero]
  simp_rw [hpos]
  ring

/-! ### Integrals and remainders -/

theorem abs_rowRem_le {s : ℝ} (hs : 1 / 2 < s) (z : ℍ) (c : ℕ) :
    |rowRem s z c| ≤ 2 * rowA z c ^ (-(2 * s)) := by
  have h := abs_tsum_rowFun_sub_integral_le (rowA_pos z c) hs (rowU z c)
  rw [integral_rowFun (rowA_pos z c) hs] at h
  exact h

theorem rowA_rpow (z : ℍ) (c : ℕ) (r : ℝ) :
    rowA z c ^ r = ((c : ℝ) + 1) ^ r * z.im ^ r :=
  Real.mul_rpow (by positivity) z.im_pos.le

/-- `y^s·|R_c(s)| ≤ 2(y⁻¹)^s·c^{−2s}`. -/
theorem norm_rowRem_le {s : ℝ} (hs : 1 / 2 < s) (z : ℍ) (c : ℕ) :
    ‖z.im ^ s * rowRem s z c‖ ≤ 2 * (z.im⁻¹ ^ s * ((c : ℝ) + 1) ^ (-(2 * s))) := by
  have hy := z.im_pos
  have hys : 0 < z.im ^ s := Real.rpow_pos_of_pos hy s
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hys]
  have h := mul_le_mul_of_nonneg_left (abs_rowRem_le hs z c) hys.le
  refine h.trans (le_of_eq ?_)
  rw [rowA_rpow]
  have e : z.im ^ s * z.im ^ (-(2 * s)) = z.im⁻¹ ^ s := by
    rw [← Real.rpow_add hy, show s + -(2 * s) = -s by ring, Real.rpow_neg hy.le,
      Real.inv_rpow hy.le]
  linear_combination 2 * ((c : ℝ) + 1) ^ (-(2 * s)) * e

theorem summable_rowRem {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Summable fun c : ℕ ↦ z.im ^ s * rowRem s z c :=
  Summable.of_norm_bounded
    (((summable_zetaR (by linarith : 1 < 2 * s)).mul_left (z.im⁻¹ ^ s)).mul_left 2)
    (norm_rowRem_le (by linarith) z)

/-- **The integral terms add up to `y^{1−s}B(½, s − ½)ζ(2s − 1)`.** -/
theorem tsum_rows_eq {s : ℝ} (hs : 1 < s) (z : ℍ) :
    ∑' c : ℕ, z.im ^ s * rowS s z c =
      mainTerm z.im s * zetaR (2 * s - 1) + ∑' c : ℕ, z.im ^ s * rowRem s z c := by
  have hy := z.im_pos
  have hterm : ∀ c : ℕ, z.im ^ s * rowS s z c =
      ((c : ℝ) + 1) ^ (-(2 * s - 1)) * mainTerm z.im s + z.im ^ s * rowRem s z c := by
    intro c
    rw [rowRem, mainTerm, rowA_rpow]
    have e : z.im ^ s * z.im ^ (1 - 2 * s) = z.im ^ (1 - s) := by
      rw [← Real.rpow_add hy]; ring_nf
    rw [show -(2 * s - 1) = 1 - 2 * s by ring]
    linear_combination (((c : ℝ) + 1) ^ (1 - 2 * s) * betaHalf s) * e
  rw [tsum_congr hterm, Summable.tsum_add, tsum_mul_right]
  · rw [zetaR]; ring
  · exact (summable_zetaR (by linarith : 1 < 2 * s - 1)).mul_right _
  · exact summable_rowRem hs z

/-! ### `s → 1⁺`: Tannery's theorem for the remainders -/

theorem rpow_le_rpow_one_add_rpow_two {w s : ℝ} (hw : 0 ≤ w) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    w ^ s ≤ w ^ (1 : ℝ) + w ^ (2 : ℝ) := by
  rcases le_total w 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge' hw h zero_le_one h1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hw _))
  · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hw _))

theorem rowFun_le_one_add_two {s u a : ℝ} (ha : 0 < a) (h1 : 1 ≤ s) (h2 : s ≤ 2) (t : ℝ) :
    rowFun s u a t ≤ rowFun 1 u a t + rowFun 2 u a t := by
  have hb : 0 < (t + u) ^ 2 + a ^ 2 := by positivity
  have e : ∀ r : ℝ, rowFun r u a t = ((t + u) ^ 2 + a ^ 2)⁻¹ ^ r := fun r ↦ by
    rw [rowFun, Real.rpow_neg hb.le, Real.inv_rpow hb.le]
  rw [e, e, e]
  exact rpow_le_rpow_one_add_rpow_two (inv_nonneg.mpr hb.le) h1 h2

theorem tendsto_id_nhdsGT_one : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 1) (𝓝 1) :=
  (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Each row is continuous in `s` from the right at `1`. -/
theorem tendsto_rowS (z : ℍ) (c : ℕ) :
    Tendsto (fun s ↦ rowS s z c) (𝓝[>] 1) (𝓝 (rowS 1 z c)) := by
  have ha := rowA_pos z c
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun d : ℤ ↦ rowFun 1 (rowU z c) (rowA z c) d + rowFun 2 (rowU z c) (rowA z c) d)
    ((summable_rowFun ha (by norm_num) _).add (summable_rowFun ha (by norm_num) _)) ?_ ?_
  · intro d
    exact tendsto_const_nhds.rpow tendsto_id_nhdsGT_one.neg (Or.inl (by positivity))
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs d
    rw [Real.norm_eq_abs, abs_of_pos (rowFun_pos ha _)]
    exact rowFun_le_one_add_two ha hs.1.le hs.2 _

theorem tendsto_rowRem (z : ℍ) (c : ℕ) :
    Tendsto (fun s ↦ z.im ^ s * rowRem s z c) (𝓝[>] 1) (𝓝 (z.im * rowRem 1 z c)) := by
  have hy := z.im_pos
  have h1 : Tendsto (fun s : ℝ ↦ z.im ^ s) (𝓝[>] 1) (𝓝 (z.im ^ (1 : ℝ))) :=
    tendsto_const_nhds.rpow tendsto_id_nhdsGT_one (Or.inl hy.ne')
  have h2 : Tendsto (fun s : ℝ ↦ rowA z c ^ (1 - 2 * s)) (𝓝[>] 1)
      (𝓝 (rowA z c ^ (1 - 2 * (1 : ℝ)))) :=
    tendsto_const_nhds.rpow (tendsto_const_nhds.sub (tendsto_id_nhdsGT_one.const_mul 2))
      (Or.inl (rowA_pos z c).ne')
  have h3 : Tendsto betaHalf (𝓝[>] 1) (𝓝 (betaHalf 1)) :=
    hasDerivAt_betaHalf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := h1.mul ((tendsto_rowS z c).sub (h2.mul h3))
  rw [Real.rpow_one] at h
  exact h

/-- The remainders at `s = 1` are the excesses of `KroneckerLimit/RowSum.lean`. -/
theorem rowRem_one (z : ℍ) (c : ℕ) :
    z.im * rowRem 1 z c = (∑' d : ℤ, z.im / ‖((c : ℂ) + 1) * z + d‖ ^ 2) - π / (c + 1) := by
  have hy := z.im_pos
  rw [rowRem, rowS, mul_sub, ← tsum_mul_left, betaHalf_one]
  congr 1
  · apply tsum_congr
    intro d
    rw [rowFun, Real.rpow_neg_one, normSq_row, div_eq_mul_inv]
  · rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, Real.rpow_neg_one, rowA]
    field_simp

theorem tendsto_tsum_rowRem (z : ℍ) :
    Tendsto (fun s ↦ ∑' c : ℕ, z.im ^ s * rowRem s z c) (𝓝[>] 1)
      (𝓝 (-2 * π * Real.log ‖η (z : ℂ)‖ - π ^ 2 * z.im / 6)) := by
  have hy := z.im_pos
  have h := tendsto_tsum_of_dominated_convergence
    (bound := fun c : ℕ ↦ 2 * ((z.im⁻¹ ^ (1 : ℝ) + z.im⁻¹ ^ (2 : ℝ)) * ((c : ℝ) + 1) ^ (-(2 : ℝ))))
    (((summable_zetaR (by norm_num : (1 : ℝ) < 2)).mul_left _).mul_left 2)
    (tendsto_rowRem z) ?_
  · simp_rw [rowRem_one] at h
    rwa [tsum_row_excess] at h
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs c
    refine (norm_rowRem_le (by linarith [hs.1]) z c).trans ?_
    have hw := rpow_le_rpow_one_add_rpow_two (inv_nonneg.mpr hy.le) hs.1.le hs.2
    have hc : ((c : ℝ) + 1) ^ (-(2 * s)) ≤ ((c : ℝ) + 1) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)])
        (by linarith [hs.1])
    have h0 : 0 ≤ ((c : ℝ) + 1) ^ (-(2 * s)) := Real.rpow_nonneg (by positivity) _
    have h0' : 0 ≤ z.im⁻¹ ^ (1 : ℝ) + z.im⁻¹ ^ (2 : ℝ) := by positivity
    nlinarith [mul_le_mul hw hc h0 h0']

/-! ### Kronecker's first limit formula -/

/-- **Kronecker's first limit formula.** For `z = x + iy` in the upper half-plane,
`E*(z, s) − π/(s − 1) → 2π(γ − log 2 − log(√y·|η(z)|²))` as `s → 1⁺`. -/
theorem tendsto_realEisenstein_sub_pole (z : ℍ) :
    Tendsto (fun s : ℝ ↦ realEisenstein s z - π / (s - 1)) (𝓝[>] 1)
      (𝓝 (2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (Real.sqrt z.im * ‖η (z : ℂ)‖ ^ 2)))) := by
  have hy := z.im_pos
  set y := z.im with hy_def
  -- the pieces
  have hA : Tendsto (fun s : ℝ ↦ 2 * (y ^ s * zetaR (2 * s))) (𝓝[>] 1)
      (𝓝 (2 * (y ^ (1 : ℝ) * (π ^ 2 / 6)))) :=
    ((tendsto_const_nhds.rpow tendsto_id_nhdsGT_one (Or.inl hy.ne')).mul
      tendsto_zetaR_two_mul).const_mul 2
  have hσ : Tendsto (fun s : ℝ ↦ 2 * s - 1) (𝓝[>] 1) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := ((tendsto_id_nhdsGT_one.const_mul 2).sub_const 1)
      norm_num at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have := hs.out
      show 1 < 2 * s - 1
      linarith
  have hB : Tendsto (fun s : ℝ ↦ 2 * mainTerm y s * (zetaR (2 * s - 1) - 1 / ((2 * s - 1) - 1)))
      (𝓝[>] 1) (𝓝 (2 * π * Real.eulerMascheroniConstant)) :=
    ((tendsto_mainTerm hy).const_mul 2).mul (tendsto_zetaR_sub_one_div.comp hσ)
  have hC := tendsto_mainTerm_slope hy
  have hD := (tendsto_tsum_rowRem z).const_mul 2
  have hlim := (hA.add (hB.add hC)).add hD
  -- the value
  have hη : ‖η (z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (eta_ne_zero z.im_pos)
  have hval : 2 * (y ^ (1 : ℝ) * (π ^ 2 / 6)) +
      (2 * π * Real.eulerMascheroniConstant + (-(π * Real.log y) - 2 * π * Real.log 2)) +
      2 * (-2 * π * Real.log ‖η (z : ℂ)‖ - π ^ 2 * y / 6) =
      2 * π * (Real.eulerMascheroniConstant - Real.log 2 -
        Real.log (Real.sqrt y * ‖η (z : ℂ)‖ ^ 2)) := by
    rw [Real.rpow_one, Real.log_mul (Real.sqrt_pos.mpr hy).ne' (pow_ne_zero 2 hη),
      Real.log_sqrt hy.le, Real.log_pow]
    push_cast
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 1 < s := hs.out
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1.ne'
  have hne' : 2 * s - 1 - 1 ≠ 0 := by intro h; apply hne; linarith
  rw [realEisenstein_eq_rows hs1 z, tsum_rows_eq hs1 z]
  field_simp
  ring

end TauTrack.KroneckerLimit
