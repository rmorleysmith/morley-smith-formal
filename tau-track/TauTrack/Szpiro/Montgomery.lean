module

public import TauTrack.Szpiro.ArchimedeanTerm
public import TauTrack.RankinSelberg.Kernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Montgomery's minimal theta function and the Epstein minimum at `ρ`

**Theorem (Montgomery 1988, "Minimal theta functions", Glasgow Math. J. 30).** For every `t > 0`
the theta function `Θ_τ(t) = ∑_{(c,d) ∈ ℤ²} exp(−π t |cτ + d|² / Im τ)` of the lattice `ℤτ + ℤ`
is minimised over `τ ∈ ℍ` at the hexagonal point `ρ`. By the Mellin transform
`∫₀^∞ t^{s−1}(Θ_τ(t) − 1) dt = π^{−s} Γ(s) E*(τ, s)` it implies the minimum of the Epstein zeta
function at `ρ` for `s > 1` (Rankin 1953, Cassels 1959, Ennola 1964, Diananda 1964), which is
`EpsteinMinimalAtRho` of `TauTrack.Szpiro.ArchimedeanTerm`, and through Kronecker's first limit
formula the maximum of `(Im τ)⁶ |Δ(τ)|` at `ρ` and Deligne's minimum of the stable Faltings height
at `j = 0`.

## What is proved here

* `epsteinZeta_eq_realEisenstein`: TauCeti's `epsteinZeta` is the corpus's `realEisenstein`.
* `realEisenstein_le_of_epsteinTheta_le`: theta comparison for all `t > 0` gives Epstein
  comparison for `s > 1`, from the corpus Mellin identity
  `RankinSelberg.lintegral_rpow_mul_epsteinTheta`.
* The reductions: `SL(2, ℤ)`-invariance to the fundamental domain, Jacobi inversion
  `Θ(1/t) = t Θ(t)` to `t ≥ 1` (`epsteinTheta_le_of_one_le`), the reflection `τ ↦ −τ̄` to
  `Re τ ≥ 0` (`epsteinTheta_reflect`).
* The hexagonal norm `c² − cd + d²`: it never takes the value 2 and takes the value 1 exactly on
  the six units (`hexNorm_ne_two_and_mem`), which gives the upper bound
  `Θ_ρ(t) ≤ 1 + 6 e^{−2πt/√3} + e^{−3πt/√3} Θ_ρ(t/2)` (`epsteinTheta_rho_le`) and
  `Θ_ρ(2) ≤ 21/20` (`epsteinTheta_rho_two_le`).
* **Montgomery's theorem in the cusp** (`epsteinTheta_rho_le_of_three_halves_le_im`):
  `Θ_ρ(t) ≤ Θ_τ(t)` for all `t > 0` whenever `Im τ ≥ 3/2`, against the lower bound
  `Θ_τ(t) ≥ 1 + 2 e^{−πt/Im τ}` from the vectors `(0, ±1)`.
* Unconditional consequence in the cusp: `realEisenstein_rho_le_of_three_halves_le_im`; the
  bound `(Im τ)⁶ |Δ(τ)| ≤ (3 Γ(1/3)⁶ / (32 π⁴))⁶` for every `τ` whose orbit meets `Im ≥ 3/2`
  (`im_pow_six_mul_norm_discriminant_le_of_three_halves_le_im`) is in
  `Szpiro/MontgomeryDeligne.lean` of the workshop repository (morley-smith-workshop).

## The named input

`MontgomeryCompact` is Montgomery's theorem on the compact part of the fundamental domain,
`0 ≤ Re τ ≤ 1/2`, `|τ| ≥ 1`, `Im τ < 3/2`, for `t ≥ 1`. It splits into Montgomery's two steps,
`ThetaReToHalf` (`Θ_{x+iy}(t)` decreases in `0 ≤ x ≤ 1/2`, proved by Montgomery from Jacobi's
triple product) and `ThetaHalfLineMinimal` (`Θ_{1/2+iy}(t)` increases in `y ≥ √3/2`), with
`montgomeryCompact_of_steps`. From the input: `epsteinMinimalAtRho_of_compact` here, and
`im_pow_six_mul_norm_discriminant_le_of_compact` and `stableFaltingsHeight_E27Q_le_of_compact` in
`Szpiro/MontgomeryDeligne.lean` of the workshop repository (morley-smith-workshop).
Witness: `scripts/numerics/szpiro_montgomery_theta.py` (2880 points of the compact region,
relative margin `0.0015` away from `ρ`; 6720 points for the two steps).
-/

@[expose] public section

open Complex Filter Topology UpperHalfPlane MeasureTheory Set
open scoped Real MatrixGroups

namespace TauTrack.Szpiro

/-! ### TauCeti's Epstein zeta function is the corpus's `E*` -/

theorem epsteinZeta_eq_realEisenstein (τ : ℍ) {s : ℝ} (hs : s ≠ 0) :
    epsteinZeta τ s = realEisenstein s τ := by
  rw [epsteinZeta_def, realEisenstein,
    ← (finTwoArrowEquiv ℤ).symm.tsum_eq (epsteinTerm s τ)]
  refine tsum_congr fun p ↦ ?_
  simp only [finTwoArrowEquiv_symm_apply, epsteinTerm, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases eq_or_ne ‖(p.1 : ℂ) * τ + p.2‖ 0 with h0 | h0
  · have h2 : -(2 * s) ≠ 0 := by simpa using hs
    rw [h0]
    simp [Real.zero_rpow hs, Real.zero_rpow h2]
  · rw [Real.div_rpow τ.im_pos.le (sq_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    push_cast
    ring_nf

/-! ### The Mellin transform turns theta comparison into Epstein comparison -/

/-- If `Θ_z(t) ≤ Θ_w(t)` for all `t > 0`, then `E*(z, s) ≤ E*(w, s)` for `s > 1`: the Mellin
transform `∫₀^∞ t^{s−1}(Θ_z(t) − 1) dt = π^{−s} Γ(s) E*(z, s)` is monotone in the integrand. -/
theorem realEisenstein_le_of_epsteinTheta_le {z w : ℍ}
    (h : ∀ t : ℝ, 0 < t → epsteinTheta z t ≤ epsteinTheta w t) {s : ℝ} (hs : 1 < s) :
    realEisenstein s z ≤ realEisenstein s w := by
  have hle : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * (epsteinTheta z t - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * (epsteinTheta w t - 1)) :=
    setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith [h t ht]) (Real.rpow_nonneg (le_of_lt ht) _))
  rw [RankinSelberg.lintegral_rpow_mul_epsteinTheta z hs,
    RankinSelberg.lintegral_rpow_mul_epsteinTheta w hs] at hle
  have hpos : 0 < π ^ (-s) * Real.Gamma s :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hw0 : 0 ≤ π ^ (-s) * Real.Gamma s * realEisenstein s w :=
    mul_nonneg hpos.le (tsum_nonneg fun x ↦ epsteinTerm_nonneg _ _ _)
  exact le_of_mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff hw0).1 hle) hpos

/-! ### Montgomery's theorem as a named input, and its reductions -/

/-- **Montgomery's theorem** (Montgomery, *Minimal theta functions*, Glasgow Math. J. 30 (1988)):
for every `t > 0` the theta function `Θ_τ(t) = ∑ exp(−π t |cτ + d|²/y)` of the covolume-one lattice
`y^{−1/2}(ℤτ + ℤ)` is smallest at the hexagonal lattice, `τ = ρ`. -/
def MontgomeryThetaMinimal : Prop :=
  ∀ (τ : ℍ) (t : ℝ), 0 < t → epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t

/-- **Montgomery's theorem implies the Rankin–Cassels–Ennola–Diananda theorem** for `s > 1`. -/
theorem epsteinMinimalAtRho_of_montgomeryThetaMinimal (h : MontgomeryThetaMinimal) :
    EpsteinMinimalAtRho := by
  intro τ s hs
  rw [epsteinZeta_eq_realEisenstein _ (by linarith),
    epsteinZeta_eq_realEisenstein _ (by linarith)]
  exact realEisenstein_le_of_epsteinTheta_le (h τ) hs

/-- The inversion `Θ(1/t) = t Θ(t)` reduces a theta comparison to `t ≥ 1`. -/
theorem epsteinTheta_le_of_one_le {z w : ℍ}
    (h : ∀ t : ℝ, 1 ≤ t → epsteinTheta z t ≤ epsteinTheta w t) {t : ℝ} (ht : 0 < t) :
    epsteinTheta z t ≤ epsteinTheta w t := by
  rcases le_or_gt 1 t with h1 | h1
  · exact h t h1
  · have h' := h (1 / t) (by rw [le_div_iff₀ ht]; linarith)
    rw [epsteinTheta_inv z ht, epsteinTheta_inv w ht] at h'
    exact le_of_mul_le_mul_left h' ht

/-- `SL(2, ℤ)`-invariance and inversion reduce Montgomery's theorem to `τ ∈ 𝒟`, `t ≥ 1`. -/
theorem montgomeryThetaMinimal_of_fd
    (h : ∀ τ ∈ ModularGroup.fd, ∀ t : ℝ, 1 ≤ t →
      epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t) :
    MontgomeryThetaMinimal := by
  intro τ t ht
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  rw [← epsteinTheta_smul g τ]
  exact epsteinTheta_le_of_one_le (h _ hg) ht

/-! ### The hexagonal norm form -/

/-- The norm form `N(c, d) = c² − cd + d²` of `ℤ[ρ]`. -/
def hexNorm (x : Fin 2 → ℤ) : ℤ := x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2

theorem epsteinForm_rho (x : Fin 2 → ℤ) :
    epsteinForm UpperHalfPlane.ρ x = 2 / √3 * (hexNorm x : ℝ) := by
  have hre : UpperHalfPlane.ρ.re = -1 / 2 := rfl
  have him : UpperHalfPlane.ρ.im = √3 / 2 := rfl
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) < √3 := by positivity
  rw [epsteinForm_eq, hre, him, hexNorm]
  push_cast
  field_simp
  linear_combination (x 0 : ℝ) ^ 2 * h3

theorem four_mul_hexNorm (x : Fin 2 → ℤ) :
    4 * hexNorm x = (2 * x 1 - x 0) ^ 2 + 3 * x 0 ^ 2 := by
  unfold hexNorm
  ring

theorem four_mul_hexNorm' (x : Fin 2 → ℤ) :
    4 * hexNorm x = (2 * x 0 - x 1) ^ 2 + 3 * x 1 ^ 2 := by
  unfold hexNorm
  ring

theorem hexNorm_pos {x : Fin 2 → ℤ} (hx : x ≠ 0) : 0 < hexNorm x := by
  have h1 := four_mul_hexNorm x
  have h2 := four_mul_hexNorm' x
  by_contra hle'
  have hle := not_lt.1 hle'
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (2 * x 1 - x 0), sq_nonneg (x 0)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])

theorem abs_le_one_of_hexNorm_le_two {x : Fin 2 → ℤ} (h : hexNorm x ≤ 2) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  have h1 := four_mul_hexNorm x
  have h2 := four_mul_hexNorm' x
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (2 * x 1 - x 0)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (2 * x 0 - x 1)]

/-- The six units of `ℤ[ρ]`, the minimal vectors of the hexagonal lattice. -/
def hexUnits : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]}

theorem card_hexUnits : hexUnits.card = 6 := by decide

theorem hexNorm_ne_two_and_mem (x : Fin 2 → ℤ) :
    hexNorm x ≠ 2 ∧ (hexNorm x = 1 → x ∈ hexUnits) := by
  by_cases h : hexNorm x ≤ 2
  · obtain ⟨h0, h1⟩ := abs_le_one_of_hexNorm_le_two h
    obtain ⟨c, d, rfl⟩ : ∃ c d : ℤ, x = ![c, d] :=
      ⟨x 0, x 1, funext fun i ↦ by fin_cases i <;> rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [abs_le] at h0 h1
    obtain ⟨h0l, h0r⟩ := h0
    obtain ⟨h1l, h1r⟩ := h1
    unfold hexNorm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    interval_cases c <;> interval_cases d <;> decide
  · exact ⟨by omega, fun h1 ↦ absurd (h1 ▸ (by norm_num : (1 : ℤ) ≤ 2)) h⟩

/-! ### An upper bound for the hexagonal theta function -/

theorem exp_neg_le_inv_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x / 2 + (x / 2) ^ 2 / 2) ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x / 2)
  have hpos : 0 < 1 + x / 2 + (x / 2) ^ 2 / 2 := by positivity
  have hsq : (1 + x / 2 + (x / 2) ^ 2 / 2) ^ 2 ≤ Real.exp x := by
    rw [show x = x / 2 + x / 2 by ring, Real.exp_add, ← sq]
    rw [show x / 2 + x / 2 = x by ring]
    exact pow_le_pow_left₀ hpos.le h 2
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hsq

/-- **`Θ_ρ(t) ≤ 1 + 6 e^{−a} + e^{−3a/2} Θ_ρ(t/2)`**, `a = 2πt/√3`: the zero vector, the six units
(norm `1`), and every other vector, whose norm is at least `3` because `c² − cd + d² ≠ 2`. -/
theorem epsteinTheta_rho_le (t : ℝ) (ht : 0 < t) :
    epsteinTheta UpperHalfPlane.ρ t ≤ 1 + 6 * Real.exp (-(2 * π / √3) * t) +
      Real.exp (-(3 * π / √3) * t) * epsteinTheta UpperHalfPlane.ρ (t / 2) := by
  set a := 2 * π / √3 * t with ha
  have ha0 : 0 < a := by positivity
  have hS1 := summable_epsteinTheta_term UpperHalfPlane.ρ ht
  have hS2 := summable_epsteinTheta_term UpperHalfPlane.ρ (half_pos ht)
  have hS0 : Summable fun x : Fin 2 → ℤ ↦ if x = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq 0 1).summable
  have hSU : Summable fun x : Fin 2 → ℤ ↦ if x ∈ hexUnits then Real.exp (-a) else 0 :=
    summable_of_ne_finset_zero (s := hexUnits) fun x hx ↦ by simp [hx]
  have hterm : ∀ x : Fin 2 → ℤ, Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * t) =
      Real.exp (-(a * hexNorm x)) := by
    intro x
    rw [epsteinForm_rho, ha]
    ring_nf
  have hterm2 : ∀ x : Fin 2 → ℤ, Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * (t / 2)) =
      Real.exp (-(a * hexNorm x / 2)) := by
    intro x
    rw [epsteinForm_rho, ha]
    ring_nf
  have hpt : ∀ x : Fin 2 → ℤ, Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * t) ≤
      ((if x = 0 then (1 : ℝ) else 0) + (if x ∈ hexUnits then Real.exp (-a) else 0)) +
        Real.exp (-(3 * π / √3) * t) *
          Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * (t / 2)) := by
    intro x
    have hnn : 0 ≤ Real.exp (-(3 * π / √3) * t) *
        Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * (t / 2)) := by positivity
    have hi0 : (0 : ℝ) ≤ if x = 0 then 1 else 0 := by split_ifs <;> norm_num
    have hi1 : (0 : ℝ) ≤ if x ∈ hexUnits then Real.exp (-a) else 0 := by
      split_ifs <;> positivity
    by_cases hx : x = 0
    · have hl : Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * t) = 1 := by
        rw [hx, epsteinForm_zero]
        simp
      rw [hl]
      simp only [hx, ↓reduceIte]
      simp only [hx] at hi1 hnn
      linarith
    obtain ⟨hne2, hmem⟩ := hexNorm_ne_two_and_mem x
    have hpos := hexNorm_pos hx
    by_cases h1 : hexNorm x = 1
    · rw [hterm, h1]
      simp only [hmem h1, hx, ↓reduceIte, Int.cast_one, mul_one, zero_add]
      linarith
    · have h3 : (3 : ℝ) ≤ hexNorm x := by
        have : (3 : ℤ) ≤ hexNorm x := by omega
        exact_mod_cast this
      rw [hterm, hterm2, ← Real.exp_add]
      have : Real.exp (-(a * hexNorm x)) ≤
          Real.exp (-(3 * π / √3) * t + -(a * hexNorm x / 2)) := by
        apply Real.exp_le_exp.2
        have e : 3 * π / √3 * t = 3 / 2 * a := by rw [ha]; ring
        nlinarith
      linarith
  calc epsteinTheta UpperHalfPlane.ρ t
      ≤ ∑' x : Fin 2 → ℤ, (((if x = 0 then (1 : ℝ) else 0) +
          (if x ∈ hexUnits then Real.exp (-a) else 0)) + Real.exp (-(3 * π / √3) * t) *
            Real.exp (-π * epsteinForm UpperHalfPlane.ρ x * (t / 2))) :=
        hS1.tsum_le_tsum hpt ((hS0.add hSU).add (hS2.mul_left _))
    _ = 1 + 6 * Real.exp (-a) + Real.exp (-(3 * π / √3) * t) *
          epsteinTheta UpperHalfPlane.ρ (t / 2) := by
        rw [(hS0.add hSU).tsum_add (hS2.mul_left _), hS0.tsum_add hSU, tsum_ite_eq,
          tsum_mul_left, tsum_eq_sum (s := hexUnits) (fun x hx ↦ by simp [hx]),
          Finset.sum_ite_of_true (fun x hx ↦ hx), Finset.sum_const, card_hexUnits]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        rfl
    _ = _ := by rw [ha]; ring_nf

/-- `1 + 2 e^{−πt/y} ≤ Θ_τ(t)`: the vectors `0` and `(0, ±1)`. -/
theorem one_add_two_mul_exp_le_epsteinTheta (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    1 + 2 * Real.exp (-π * t / τ.im) ≤ epsteinTheta τ t := by
  have hS := summable_epsteinTheta_term τ ht
  have h := hS.sum_le_tsum ({0, ![0, 1], ![0, -1]} : Finset (Fin 2 → ℤ))
    (fun x _ ↦ (Real.exp_pos _).le)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    epsteinForm_zero, epsteinForm_zero_left, epsteinForm_zero_left] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring_nf
  rw [Real.exp_zero]
  ring

/-! ### Montgomery's theorem in the cusp `Im τ ≥ 3/2` -/

theorem sqrt_three_lt : √3 < 1.7321 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem lt_sqrt_three : 1.732 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem exp_neg_pi_div_sqrt_three_le : Real.exp (-(π / √3)) ≤ 1 / 4 := by
  have h3 := sqrt_three_lt
  have hπ := Real.pi_gt_d2
  have hk : 1.8 ≤ π / √3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc Real.exp (-(π / √3)) ≤ Real.exp (-1.8) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / (1 + 1.8 / 2 + (1.8 / 2) ^ 2 / 2) ^ 2 := exp_neg_le_inv_sq (by norm_num)
    _ ≤ 1 / 4 := by norm_num

theorem exp_mul_eq_pow (c : ℝ) (n : ℕ) : Real.exp (-c * n) = Real.exp (-c) ^ n := by
  rw [← Real.exp_natCast_mul]
  ring_nf

/-- `Θ_ρ(2) ≤ 21/20`, from `Θ_ρ(2) ≤ 1 + 6v⁴ + v⁶ Θ_ρ(1)`, `Θ_ρ(1) ≤ 1 + 6v² + 2v³ Θ_ρ(2)`,
`v = e^{−π/√3} ≤ 1/4`. -/
theorem epsteinTheta_rho_two_le : epsteinTheta UpperHalfPlane.ρ 2 ≤ 21 / 20 := by
  set v := Real.exp (-(π / √3)) with hv
  have hv0 : 0 ≤ v := (Real.exp_pos _).le
  have hv1 := exp_neg_pi_div_sqrt_three_le
  rw [← hv] at hv1
  have hB := epsteinTheta_rho_le 2 two_pos
  have hA := epsteinTheta_rho_le 1 one_pos
  have hinv := epsteinTheta_inv UpperHalfPlane.ρ (two_pos : (0 : ℝ) < 2)
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hB
  rw [show (1 : ℝ) / 2 = 1 / 2 by norm_num, hinv] at hA
  have e4 : Real.exp (-(2 * π / √3) * 2) = v ^ 4 := by
    rw [hv, ← exp_mul_eq_pow]; push_cast; ring_nf
  have e6 : Real.exp (-(3 * π / √3) * 2) = v ^ 6 := by
    rw [hv, ← exp_mul_eq_pow]; push_cast; ring_nf
  have e2 : Real.exp (-(2 * π / √3) * 1) = v ^ 2 := by
    rw [hv, ← exp_mul_eq_pow]; push_cast; ring_nf
  have e3 : Real.exp (-(3 * π / √3) * 1) = v ^ 3 := by
    rw [hv, ← exp_mul_eq_pow]; push_cast; ring_nf
  rw [e4, e6] at hB
  rw [e2, e3] at hA
  set A := epsteinTheta UpperHalfPlane.ρ 1
  set B := epsteinTheta UpperHalfPlane.ρ 2
  have hA0 : 0 ≤ A := by linarith [epsteinTheta_sub_one_nonneg UpperHalfPlane.ρ one_pos]
  have hB0 : 0 ≤ B := by linarith [epsteinTheta_sub_one_nonneg UpperHalfPlane.ρ two_pos]
  have p2 : v ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hv0 hv1 2
  have p3 : v ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hv0 hv1 3
  have p4 : v ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ hv0 hv1 4
  have p6 : v ^ 6 ≤ (1 / 4) ^ 6 := pow_le_pow_left₀ hv0 hv1 6
  have q6 : v ^ 6 * A ≤ (1 / 4) ^ 6 * A := mul_le_mul_of_nonneg_right p6 hA0
  have q3 : v ^ 3 * (2 * B) ≤ (1 / 4) ^ 3 * (2 * B) := mul_le_mul_of_nonneg_right p3 (by linarith)
  nlinarith

/-- `π(2/√3 − 2/3) ≥ 3/2` and `π(3/√3 − 2/3) ≥ 3`. -/
theorem exponent_bounds :
    3 / 2 ≤ 2 * π / √3 - 2 * π / 3 ∧ 3 ≤ 3 * π / √3 - 2 * π / 3 := by
  have h3 := sqrt_three_lt
  have h3' := lt_sqrt_three
  have hπ := Real.pi_gt_d2
  have hs : (0 : ℝ) < √3 := by positivity
  have hk : 0.5773 ≤ 1 / √3 := by
    rw [le_div_iff₀ hs]
    nlinarith
  have e1 : 2 * π / √3 - 2 * π / 3 = 2 * π * (1 / √3 - 1 / 3) := by ring
  have e2 : 3 * π / √3 - 2 * π / 3 = π * (3 * (1 / √3) - 2 / 3) := by ring
  rw [e1, e2]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]

/-- **Montgomery's inequality in the cusp**: if `Im τ ≥ 3/2` then `Θ_ρ(t) ≤ Θ_τ(t)` for `t ≥ 1`.
`Θ_τ(t) ≥ 1 + 2e^{−2πt/3}` from the vectors `(0, ±1)`, against
`Θ_ρ(t) ≤ 1 + 6e^{−2πt/√3} + (21/10) e^{−3πt/√3}`. -/
theorem epsteinTheta_rho_le_of_one_le {τ : ℍ} (hτ : 3 / 2 ≤ τ.im) {t : ℝ} (ht : 1 ≤ t) :
    epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t := by
  have ht0 : 0 < t := by linarith
  have hρ := epsteinTheta_rho_le t ht0
  have hhalf : epsteinTheta UpperHalfPlane.ρ (t / 2) ≤ 21 / 10 := by
    have h1 := RankinSelberg.epsteinTheta_anti UpperHalfPlane.ρ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 1 / 2 ≤ t / 2)
    have h2 := epsteinTheta_inv UpperHalfPlane.ρ (two_pos : (0 : ℝ) < 2)
    have h3 := epsteinTheta_rho_two_le
    linarith
  have hlow := one_add_two_mul_exp_le_epsteinTheta τ ht0
  obtain ⟨hc1, hc2⟩ := exponent_bounds
  set W := Real.exp (-(2 * π / 3) * t) with hW
  have hW0 : 0 < W := Real.exp_pos _
  have hWτ : W ≤ Real.exp (-π * t / τ.im) := by
    apply Real.exp_le_exp.2
    have hy := τ.im_pos
    rw [show -π * t / τ.im = -(π * t / τ.im) by ring, neg_mul, neg_le_neg_iff,
      div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ 2 * π / 3 * t)]
  have hE1 : Real.exp (-(2 * π / √3) * t) ≤ W * (1 / (1 + 3 / 4 + (3 / 4) ^ 2 / 2) ^ 2) := by
    rw [show -(2 * π / √3) * t = -(2 * π / 3) * t + -((2 * π / √3 - 2 * π / 3) * t) by ring,
      Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ hW0.le
    calc Real.exp (-((2 * π / √3 - 2 * π / 3) * t)) ≤ Real.exp (-(3 / 2)) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ ≤ _ := by
          have := exp_neg_le_inv_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)
          norm_num at this ⊢
          linarith
  have hE2 : Real.exp (-(3 * π / √3) * t) ≤ W * (1 / (1 + 3 / 2 + (3 / 2) ^ 2 / 2) ^ 2) := by
    rw [show -(3 * π / √3) * t = -(2 * π / 3) * t + -((3 * π / √3 - 2 * π / 3) * t) by ring,
      Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ hW0.le
    calc Real.exp (-((3 * π / √3 - 2 * π / 3) * t)) ≤ Real.exp (-3) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ ≤ _ := by
          have := exp_neg_le_inv_sq (by norm_num : (0 : ℝ) ≤ 3)
          norm_num at this ⊢
          linarith
  have hθ0 : 0 ≤ epsteinTheta UpperHalfPlane.ρ (t / 2) := by
    linarith [epsteinTheta_sub_one_nonneg UpperHalfPlane.ρ (half_pos ht0)]
  have hE2' : Real.exp (-(3 * π / √3) * t) * epsteinTheta UpperHalfPlane.ρ (t / 2) ≤
      W * (1 / (1 + 3 / 2 + (3 / 2) ^ 2 / 2) ^ 2) * (21 / 10) :=
    mul_le_mul hE2 hhalf hθ0 (by positivity)
  have c1 : (1 / (1 + 3 / 4 + (3 / 4) ^ 2 / 2) ^ 2 : ℝ) = 1024 / 4225 := by norm_num
  have c2 : (1 / (1 + 3 / 2 + (3 / 2) ^ 2 / 2) ^ 2 : ℝ) = 64 / 841 := by norm_num
  rw [c1] at hE1
  rw [c2] at hE2'
  linarith

/-- **Montgomery's inequality in the cusp, all `t > 0`.** -/
theorem epsteinTheta_rho_le_of_three_halves_le_im {τ : ℍ} (hτ : 3 / 2 ≤ τ.im) {t : ℝ}
    (ht : 0 < t) : epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t :=
  epsteinTheta_le_of_one_le (fun _ h1 ↦ epsteinTheta_rho_le_of_one_le hτ h1) ht

/-! ### The reflection `τ ↦ −τ̄` -/

/-- The reflection `x + iy ↦ −x + iy` of `ℍ`. -/
def reflect (τ : ℍ) : ℍ := ⟨⟨-τ.re, τ.im⟩, τ.im_pos⟩

@[simp] theorem reflect_re (τ : ℍ) : (reflect τ).re = -τ.re := rfl

@[simp] theorem reflect_im (τ : ℍ) : (reflect τ).im = τ.im := rfl

/-- `(c, d) ↦ (−c, d)`. -/
def negFst : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun x := ![-x 0, x 1]
  invFun x := ![-x 0, x 1]
  left_inv x := funext fun i ↦ by fin_cases i <;> simp
  right_inv x := funext fun i ↦ by fin_cases i <;> simp

theorem epsteinTheta_reflect (τ : ℍ) (t : ℝ) : epsteinTheta (reflect τ) t = epsteinTheta τ t := by
  unfold epsteinTheta
  rw [← negFst.tsum_eq (fun x ↦ Real.exp (-π * epsteinForm τ x * t))]
  refine tsum_congr fun x ↦ ?_
  rw [epsteinForm_eq, epsteinForm_eq]
  simp [negFst]

theorem reflect_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : reflect τ ∈ ModularGroup.fd := by
  obtain ⟨h1, h2⟩ := hτ
  refine ⟨?_, by rw [reflect_re, abs_neg]; exact h2⟩
  have e : Complex.normSq (reflect τ : ℂ) = Complex.normSq (τ : ℂ) := by
    change Complex.normSq ⟨-τ.re, τ.im⟩ = Complex.normSq (τ : ℂ)
    rw [Complex.normSq_mk, Complex.normSq_apply]
    change -τ.re * -τ.re + τ.im * τ.im = τ.re * τ.re + τ.im * τ.im
    ring
  rw [e]
  exact h1

/-! ### The remaining input: the compact part of the fundamental domain -/

/-- **Named input: Montgomery's theorem on the compact part of the fundamental domain.** For
`τ = x + iy` with `0 ≤ x ≤ 1/2`, `|τ| ≥ 1`, `y < 3/2` and every `t ≥ 1`,
`Θ_ρ(t) ≤ Θ_τ(t)`. True by Montgomery (1988). The cusp `y ≥ 3/2` is proved here
(`epsteinTheta_rho_le_of_one_le`); `t < 1` follows by inversion, `x < 0` by reflection and every
other `τ` by `SL(2, ℤ)`. Witness: `scripts/numerics/szpiro_montgomery_theta.py`. -/
def MontgomeryCompact : Prop :=
  ∀ τ ∈ ModularGroup.fd, 0 ≤ τ.re → τ.im < 3 / 2 → ∀ t : ℝ, 1 ≤ t →
    epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t

theorem montgomeryThetaMinimal_of_compact (h : MontgomeryCompact) : MontgomeryThetaMinimal := by
  refine montgomeryThetaMinimal_of_fd fun τ hτ t ht ↦ ?_
  rcases lt_or_ge τ.im (3 / 2) with hy | hy
  · rcases le_or_gt 0 τ.re with hx | hx
    · exact h τ hτ hx hy t ht
    · rw [← epsteinTheta_reflect τ t]
      exact h (reflect τ) (reflect_mem_fd hτ) (by simp; linarith) (by simpa using hy) t ht
  · exact epsteinTheta_rho_le_of_one_le hy ht

theorem epsteinMinimalAtRho_of_compact (h : MontgomeryCompact) : EpsteinMinimalAtRho :=
  epsteinMinimalAtRho_of_montgomeryThetaMinimal (montgomeryThetaMinimal_of_compact h)

/-! ### Unconditional consequences in the cusp -/

/-- `E*(ρ, s) ≤ E*(τ, s)` for `Im τ ≥ 3/2`, `s > 1`. -/
theorem realEisenstein_rho_le_of_three_halves_le_im {τ : ℍ} (hτ : 3 / 2 ≤ τ.im) {s : ℝ}
    (hs : 1 < s) : realEisenstein s UpperHalfPlane.ρ ≤ realEisenstein s τ :=
  realEisenstein_le_of_epsteinTheta_le (fun _ ht ↦ epsteinTheta_rho_le_of_three_halves_le_im hτ ht)
    hs

/-- Kronecker's limit formula for a single `τ`: if `E(ρ, s) ≤ E(τ, s)` for all `s > 1`, then
`log(4π y|η(τ)|⁴) ≤ log(4π y|η(ρ)|⁴)`. -/
theorem logPeriod_le_logPeriod_ρ_of_epsteinZeta_le {τ : ℍ}
    (h : ∀ s : ℝ, 1 < s → epsteinZeta UpperHalfPlane.ρ s ≤ epsteinZeta τ s) :
    logPeriod τ ≤ logPeriod UpperHalfPlane.ρ := by
  have hle := le_of_tendsto_of_tendsto (tendsto_epsteinZeta_sub UpperHalfPlane.ρ)
    (tendsto_epsteinZeta_sub τ)
    (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦ by linarith [h s hs])
  by_contra hc
  have := mul_lt_mul_of_pos_left (lt_of_not_ge hc) Real.pi_pos
  linarith

/-! ### Montgomery's two steps -/

/-- The point `x + iy` of `ℍ`. -/
def pt (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

/-- **Named input, Montgomery's first step**: on the compact part of the domain, moving `τ`
horizontally to the line `Re τ = 1/2` lowers the theta function. Montgomery proves that
`Θ_{x+iy}(t)` decreases in `0 ≤ x ≤ 1/2` (from Jacobi's triple product). -/
def ThetaReToHalf : Prop :=
  ∀ (x y : ℝ) (hy : 0 < y), 0 ≤ x → x ≤ 1 / 2 → √3 / 2 ≤ y → y < 3 / 2 → ∀ t : ℝ, 1 ≤ t →
    epsteinTheta (pt (1 / 2) y hy) t ≤ epsteinTheta (pt x y hy) t

/-- **Named input, Montgomery's second step**: on the segment `Re τ = 1/2`, `√3/2 ≤ Im τ < 3/2`,
the theta function is smallest at `ρ + 1`. Montgomery proves that `Θ_{1/2+iy}(t)` increases in
`y ≥ √3/2`. -/
def ThetaHalfLineMinimal : Prop :=
  ∀ (y : ℝ) (hy : 0 < y), √3 / 2 ≤ y → y < 3 / 2 → ∀ t : ℝ, 1 ≤ t →
    epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta (pt (1 / 2) y hy) t

theorem sqrt_three_div_two_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    √3 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hy := τ.im_pos
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3' := Real.sqrt_nonneg 3
  nlinarith

/-- Montgomery's two steps give the compact case. -/
theorem montgomeryCompact_of_steps (h1 : ThetaReToHalf) (h2 : ThetaHalfLineMinimal) :
    MontgomeryCompact := by
  intro τ hτ hx hy t ht
  have hy3 := sqrt_three_div_two_le_im_of_mem_fd hτ
  have hx2 : τ.re ≤ 1 / 2 := (abs_le.1 hτ.2).2
  have e : pt τ.re τ.im τ.im_pos = τ := rfl
  calc epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta (pt (1 / 2) τ.im τ.im_pos) t :=
        h2 _ _ hy3 hy t ht
    _ ≤ epsteinTheta (pt τ.re τ.im τ.im_pos) t := h1 _ _ _ hx hx2 hy3 hy t ht
    _ = epsteinTheta τ t := by rw [e]

end TauTrack.Szpiro
