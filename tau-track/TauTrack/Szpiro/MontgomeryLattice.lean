module

public import TauTrack.Szpiro.Montgomery
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Montgomery's theorem near the hexagonal lattice

Montgomery (1988, *Minimal theta functions*, Glasgow Math. J. 30) proved that among lattices of
covolume one the hexagonal lattice minimises `Θ_τ(t) = ∑_{v ∈ ℤ²} e^{−πtQ_τ(v)}` for every
`t > 0`. `TauTrack.Szpiro.Montgomery` proved the cusp `Im τ ≥ 3/2` and reduced Epstein minimality
at `ρ` (Rankin 1953, Cassels 1959, Ennola 1964, Diananda 1964), the maximum of `y⁶|Δ|` at `ρ`
(Kronecker limit formula) and Deligne's minimum of the stable Faltings height to the compact
piece `MontgomeryCompact`, with Montgomery's two steps `ThetaReToHalf` and `ThetaHalfLineMinimal`
as finer inputs. For `t ≥ 1` this file proves:

* **The lattice inequality at `ρ`** (`epsteinTheta_sub_rho_ge`). `Q_τ − Q_ρ` is a linear form in
  `(h, δ) = (Im τ − √3/2, Re τ + 1/2)` with quadratic remainder; the linear part averages to zero
  against the weights `e^{−πtQ_ρ}` by the rotation of order three and the reflection of the
  hexagonal lattice (`tsum_hexW_mul_eq_zero_of_rot`, `tsum_hexW_mul_eq_zero_of_refl`), the six
  units are kept exactly, and the vectors of norm `≥ 3` give a geometric tail. Hence
  `Θ_τ(t) ≥ Θ_ρ(t)` as soon as six exponentials beat a quadratic in `(h, δ)`
  (`epsteinTheta_rho_le_of_six`).
* **Montgomery's second step** (`thetaHalfLineMinimal`): on `Re τ = 1/2`, `√3/2 ≤ Im τ < 3/2`,
  the six-term inequality becomes the one-parameter inequality `line_ineq`, proved with the
  global bound `e^w ≥ 1 + w + w²/2 + w³/6` (`cubic_le_exp`). This discharges
  `ThetaHalfLineMinimal`; `ThetaReToHalf` alone now gives `MontgomeryCompact`.
* **The cusp from `Im τ ≥ 131/100`**, for every real part (`epsteinTheta_rho_le_of_im_ge`).
* **The six-term inequality** (`SixTermInequality`, which gives `MontgomeryCompact`) reduces to
  `t = 1` by convexity in `t` (`sixTerm_of_one`), and holds near `ρ + 1` (`sixTerm_one_near`) by
  Conway's topograph relation for the three values of `Q_τ` at a superbase.

The last step is `SixTermFar`: the six-term inequality at `t = 1` on a compact set of `(x, y)` at
positive distance from `ρ + 1`, an inequality between three explicit exponentials and a quadratic
in two real variables. Here it gives `montgomeryCompact_of_sixTermFar` and
`epsteinMinimalAtRho_of_sixTermFar` (the `y⁶|Δ|` and Faltings-height forms are in
`Szpiro/MontgomeryDeligne.lean` of the workshop repository); `TauTrack.Szpiro.MontgomeryBoxes`
proves it
(`sixTermFar`, a cover by 85 boxes), so that Montgomery's theorem and these consequences hold with
no named input. Numerical witness: `scripts/numerics/szpiro_montgomery_lattice.py`.
-/

@[expose] public section

open Complex Filter Topology UpperHalfPlane MeasureTheory Set
open scoped Real MatrixGroups

namespace TauTrack.Szpiro

/-! ### Two symmetries of the hexagonal lattice -/

/-- The rotation `(c, d) ↦ (d, d − c)` of order three (multiplication by a unit of `ℤ[ρ]`). -/
def hexRot : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := ![v 1, v 1 - v 0]
  invFun v := ![v 0 - v 1, v 0]
  left_inv v := funext fun i ↦ by fin_cases i <;> simp
  right_inv v := funext fun i ↦ by fin_cases i <;> simp

/-- The reflection `(c, d) ↦ (c, c − d)` (complex conjugation on `ℤ[ρ]`). -/
def hexRefl : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := ![v 0, v 0 - v 1]
  invFun v := ![v 0, v 0 - v 1]
  left_inv v := funext fun i ↦ by fin_cases i <;> simp
  right_inv v := funext fun i ↦ by fin_cases i <;> simp

@[simp] theorem hexRot_zero (v : Fin 2 → ℤ) : hexRot v 0 = v 1 := rfl
@[simp] theorem hexRot_one (v : Fin 2 → ℤ) : hexRot v 1 = v 1 - v 0 := rfl
@[simp] theorem hexRefl_zero (v : Fin 2 → ℤ) : hexRefl v 0 = v 0 := rfl
@[simp] theorem hexRefl_one (v : Fin 2 → ℤ) : hexRefl v 1 = v 0 - v 1 := rfl

theorem hexNorm_hexRot (v : Fin 2 → ℤ) : hexNorm (hexRot v) = hexNorm v := by
  simp only [hexNorm, hexRot_zero, hexRot_one]
  ring

theorem hexNorm_hexRefl (v : Fin 2 → ℤ) : hexNorm (hexRefl v) = hexNorm v := by
  simp only [hexNorm, hexRefl_zero, hexRefl_one]
  ring

/-! ### The weights of `Θ_ρ` -/

/-- The weight `e^{−π t Q_ρ(v)} = e^{−a N(v)}`, `a = 2πt/√3`, of the vector `v` in `Θ_ρ(t)`. -/
noncomputable def hexW (t : ℝ) (v : Fin 2 → ℤ) : ℝ :=
  Real.exp (-π * epsteinForm UpperHalfPlane.ρ v * t)

theorem hexW_eq (t : ℝ) (v : Fin 2 → ℤ) :
    hexW t v = Real.exp (-(2 * π / √3 * t) * hexNorm v) := by
  rw [hexW, epsteinForm_rho]
  ring_nf

theorem hexW_pos (t : ℝ) (v : Fin 2 → ℤ) : 0 < hexW t v := Real.exp_pos _

theorem hexW_hexRot (t : ℝ) (v : Fin 2 → ℤ) : hexW t (hexRot v) = hexW t v := by
  rw [hexW_eq, hexW_eq, hexNorm_hexRot]

theorem hexW_hexRefl (t : ℝ) (v : Fin 2 → ℤ) : hexW t (hexRefl v) = hexW t v := by
  rw [hexW_eq, hexW_eq, hexNorm_hexRefl]

theorem tsum_hexW (t : ℝ) : ∑' v, hexW t v = epsteinTheta UpperHalfPlane.ρ t := rfl

theorem summable_hexW {t : ℝ} (ht : 0 < t) : Summable (hexW t) :=
  summable_epsteinTheta_term UpperHalfPlane.ρ ht

/-- `N e^{−aN} ≤ (2/a) e^{−aN/2}`. -/
theorem hexW_mul_hexNorm_le {t : ℝ} (ht : 0 < t) (v : Fin 2 → ℤ) :
    hexW t v * hexNorm v ≤ √3 / (π * t) * hexW (t / 2) v := by
  rw [hexW_eq, hexW_eq]
  set N : ℝ := (hexNorm v : ℝ)
  set a := 2 * π / √3 * t with ha
  have ha0 : 0 < a := by positivity
  have h1 := Real.add_one_le_exp (a / 2 * N)
  have e1 : Real.exp (-(2 * π / √3 * (t / 2)) * N) = Real.exp (-a * N) * Real.exp (a / 2 * N) := by
    rw [← Real.exp_add, ha]
    ring_nf
  have e2 : √3 / (π * t) = 2 / a := by
    rw [ha]
    field_simp
  rw [e1, e2]
  have hE := Real.exp_pos (-a * N)
  have key : a / 2 * N * Real.exp (-a * N) ≤ Real.exp (a / 2 * N) * Real.exp (-a * N) :=
    mul_le_mul_of_nonneg_right (by linarith) hE.le
  rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
  nlinarith

/-- Weighted sums `∑ e^{−aN(v)} F(v)` with `|F| ≤ K N` converge. -/
theorem summable_hexW_mul {t : ℝ} (ht : 0 < t) {F : (Fin 2 → ℤ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ v, |F v| ≤ K * hexNorm v) : Summable fun v ↦ hexW t v * F v := by
  refine Summable.of_norm_bounded ((summable_hexW (half_pos ht)).mul_left (K * (√3 / (π * t))))
    fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hexW_pos t v)]
  calc hexW t v * |F v| ≤ hexW t v * (K * hexNorm v) :=
        mul_le_mul_of_nonneg_left (hF v) (hexW_pos t v).le
    _ = K * (hexW t v * hexNorm v) := by ring
    _ ≤ K * (√3 / (π * t) * hexW (t / 2) v) :=
        mul_le_mul_of_nonneg_left (hexW_mul_hexNorm_le ht v) hK
    _ = _ := by ring

/-- A weighted sum vanishes when the weight is `hexRot`-invariant and `F` sums to zero over every
orbit of the rotation. -/
theorem tsum_hexW_mul_eq_zero_of_rot {t : ℝ} {F : (Fin 2 → ℤ) → ℝ}
    (hF : ∀ v, F v + F (hexRot v) + F (hexRot (hexRot v)) = 0)
    (hs : Summable fun v ↦ hexW t v * F v) : ∑' v, hexW t v * F v = 0 := by
  have step : ∀ G : (Fin 2 → ℤ) → ℝ, Summable (fun v ↦ hexW t v * G v) →
      Summable (fun v ↦ hexW t v * G (hexRot v)) ∧
        ∑' v, hexW t v * G (hexRot v) = ∑' v, hexW t v * G v := by
    intro G hG
    have e : (fun v ↦ hexW t v * G (hexRot v)) = (fun v ↦ hexW t v * G v) ∘ hexRot := by
      funext v
      simp [hexW_hexRot]
    rw [e]
    exact ⟨hexRot.summable_iff.2 hG, hexRot.tsum_eq (fun v ↦ hexW t v * G v)⟩
  obtain ⟨s1, e1⟩ := step F hs
  obtain ⟨s2, e2⟩ := step (fun v ↦ F (hexRot v)) s1
  have hsum : ∑' v, (hexW t v * F v + hexW t v * F (hexRot v) +
      hexW t v * F (hexRot (hexRot v))) = 0 := by
    simp_rw [← mul_add, hF, mul_zero, tsum_zero]
  rw [(hs.add s1).tsum_add s2, hs.tsum_add s1, e2, e1] at hsum
  linarith

/-- A weighted sum vanishes when the weight is `hexRefl`-invariant and `F` is odd under it. -/
theorem tsum_hexW_mul_eq_zero_of_refl {t : ℝ} {F : (Fin 2 → ℤ) → ℝ}
    (hF : ∀ v, F (hexRefl v) = -F v) : ∑' v, hexW t v * F v = 0 := by
  have e : ∑' v, hexW t v * F (hexRefl v) = ∑' v, hexW t v * F v := by
    have e' : (fun v ↦ hexW t v * F (hexRefl v)) =
        fun v ↦ (fun w ↦ hexW t w * F w) (hexRefl v) := by
      funext v
      simp [hexW_hexRefl]
    rw [e']
    exact hexRefl.tsum_eq (fun w ↦ hexW t w * F w)
  simp_rw [hF, mul_neg, tsum_neg] at e
  linarith

/-! ### The six units -/

theorem sum_hexUnits {M : Type*} [AddCommMonoid M] (F : (Fin 2 → ℤ) → M) :
    ∑ v ∈ hexUnits, F v =
      F ![1, 0] + (F ![-1, 0] + (F ![0, 1] + (F ![0, -1] + (F ![1, 1] + F ![-1, -1])))) := by
  unfold hexUnits
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

theorem hexW_of_mem {t : ℝ} {v : Fin 2 → ℤ} (hv : v ∈ hexUnits) :
    hexW t v = Real.exp (-(2 * π / √3 * t)) := by
  rw [hexW_eq]
  have h1 : hexNorm v = 1 := by
    revert hv
    unfold hexUnits
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  rw [h1]
  simp

/-- The vectors outside the six units have norm `0` or at least `3`. -/
theorem three_le_hexNorm {v : Fin 2 → ℤ} (hv : v ∉ hexUnits) (h0 : v ≠ 0) : 3 ≤ hexNorm v := by
  obtain ⟨h2, h1⟩ := hexNorm_ne_two_and_mem v
  have hp := hexNorm_pos h0
  have h1' : hexNorm v ≠ 1 := fun h ↦ hv (h1 h)
  omega

/-- `N e^{−aN} ≤ 3 e^{−9a/4} e^{−aN/4}` for `N ≥ 3` and `t ≥ 1`. -/
theorem hexW_mul_hexNorm_le_of_three {t : ℝ} (ht : 1 ≤ t) {v : Fin 2 → ℤ} (hN : 3 ≤ hexNorm v) :
    hexW t v * hexNorm v ≤ 3 * Real.exp (-(9 / 4) * (2 * π / √3 * t)) * hexW (t / 4) v := by
  rw [hexW_eq, hexW_eq]
  have hN' : (3 : ℝ) ≤ (hexNorm v : ℝ) := by exact_mod_cast hN
  set N : ℝ := (hexNorm v : ℝ)
  set a := 2 * π / √3 * t with ha
  have hπ := Real.pi_gt_three
  have h3 := sqrt_three_lt
  have ha1 : 1 ≤ a := by
    rw [ha, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := Real.add_one_le_exp (3 * a / 4 * (N - 3))
  have key : N / 3 ≤ Real.exp (3 * a / 4 * (N - 3)) := by nlinarith
  have e1 : Real.exp (-(2 * π / √3 * (t / 4)) * N) * Real.exp (-(9 / 4) * a) =
      Real.exp (-a * N) * Real.exp (3 * a / 4 * (N - 3)) := by
    rw [← Real.exp_add, ← Real.exp_add, ha]
    ring_nf
  have hE := Real.exp_pos (-a * N)
  calc Real.exp (-a * N) * N = 3 * (Real.exp (-a * N) * (N / 3)) := by ring
    _ ≤ 3 * (Real.exp (-a * N) * Real.exp (3 * a / 4 * (N - 3))) := by gcongr
    _ = 3 * Real.exp (-(9 / 4) * a) * Real.exp (-(2 * π / √3 * (t / 4)) * N) := by
        rw [← e1]
        ring

/-! ### The linearisation at `ρ` -/

/-- **The form at `τ` against the form at `ρ`.** With `y = Im τ`, `h = y − √3/2`,
`δ = Re τ + 1/2`, `c = v₀` and `m = 2v₁ − v₀` (so that `4N(v) = m² + 3c²`),
`Q_τ(v) − Q_ρ(v) = h (c² − m²/3) + (δ/y) c m + (h² m²/3 + δ² c²)/y`. The first two terms are
linear in `(h, δ)` and average to zero over the rotation and the reflection of the lattice. -/
theorem epsteinForm_sub_rho (τ : ℍ) (v : Fin 2 → ℤ) :
    epsteinForm τ v - epsteinForm UpperHalfPlane.ρ v =
      (τ.im - √3 / 2) * ((v 0 : ℝ) ^ 2 - (2 * (v 1 : ℝ) - v 0) ^ 2 / 3) +
      (τ.re + 1 / 2) / τ.im * ((v 0 : ℝ) * (2 * (v 1 : ℝ) - v 0)) +
      ((τ.im - √3 / 2) ^ 2 * (2 * (v 1 : ℝ) - v 0) ^ 2 / 3 +
        (τ.re + 1 / 2) ^ 2 * (v 0 : ℝ) ^ 2) / τ.im := by
  have hre : UpperHalfPlane.ρ.re = -1 / 2 := rfl
  have him : UpperHalfPlane.ρ.im = √3 / 2 := rfl
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  have hy := τ.im_pos
  rw [epsteinForm_eq, epsteinForm_eq, hre, him]
  field_simp
  linear_combination (-8 * (v 0 : ℝ) * v 1 * τ.im + 2 * (v 0 : ℝ) ^ 2 * τ.im +
    8 * (v 1 : ℝ) ^ 2 * τ.im + 4 * (v 0 : ℝ) * v 1 * √3 - (v 0 : ℝ) ^ 2 * √3 -
    4 * (v 1 : ℝ) ^ 2 * √3) * h3

/-- Convexity of the exponential, term by term: `e^{−πtQ_τ} ≥ e^{−πtQ_ρ}(1 − πt(Q_τ − Q_ρ))`. -/
theorem hexW_mul_le_exp (τ : ℍ) (t : ℝ) (v : Fin 2 → ℤ) :
    hexW t v * (1 - π * t * (epsteinForm τ v - epsteinForm UpperHalfPlane.ρ v)) ≤
      Real.exp (-π * epsteinForm τ v * t) := by
  have h := Real.add_one_le_exp (-(π * t * (epsteinForm τ v - epsteinForm UpperHalfPlane.ρ v)))
  have e : Real.exp (-π * epsteinForm τ v * t) =
      hexW t v * Real.exp (-(π * t * (epsteinForm τ v - epsteinForm UpperHalfPlane.ρ v))) := by
    rw [hexW, ← Real.exp_add]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (hexW_pos t v).le

/-- **The lattice inequality at `ρ`.** For `t ≥ 1` and every `τ`, with `y = Im τ`,
`h = y − √3/2`, `δ = Re τ + 1/2` and `a = 2πt/√3`,
`Θ_τ(t) − Θ_ρ(t) ≥ ∑_{six units}(e^{−πtQ_τ(v)} − e^{−a}) − πt (4/y)(h² + δ²) e^{−9a/4} Θ_ρ(t/4)`.
Every vector is linearised at `ρ` except the six minimal ones, which are kept exactly; the linear
terms cancel by the symmetries of the hexagonal lattice, and the quadratic remainders of the
vectors of norm `N ≥ 3` are summed against `Θ_ρ(t/4)`. -/
theorem epsteinTheta_sub_rho_ge (τ : ℍ) {t : ℝ} (ht : 1 ≤ t) :
    (∑ v ∈ hexUnits, (Real.exp (-π * epsteinForm τ v * t) - hexW t v)) -
      π * t * (4 / τ.im * ((τ.im - √3 / 2) ^ 2 + (τ.re + 1 / 2) ^ 2) *
        Real.exp (-(9 / 4) * (2 * π / √3 * t)) * epsteinTheta UpperHalfPlane.ρ (t / 4)) ≤
      epsteinTheta τ t - epsteinTheta UpperHalfPlane.ρ t := by
  have ht0 : 0 < t := by linarith
  have hy : 0 < τ.im := τ.im_pos
  set y := τ.im with hy_def
  set h := y - √3 / 2 with hh
  set δ := τ.re + 1 / 2 with hδ
  set E := Real.exp (-(9 / 4) * (2 * π / √3 * t)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set fF : (Fin 2 → ℤ) → ℝ := fun v ↦ (v 0 : ℝ) ^ 2 - (2 * (v 1 : ℝ) - v 0) ^ 2 / 3 with hfF
  set cm : (Fin 2 → ℤ) → ℝ := fun v ↦ (v 0 : ℝ) * (2 * (v 1 : ℝ) - v 0) with hcm
  set Rf : (Fin 2 → ℤ) → ℝ := fun v ↦
    (h ^ 2 * (2 * (v 1 : ℝ) - v 0) ^ 2 / 3 + δ ^ 2 * (v 0 : ℝ) ^ 2) / y with hRf
  set e : (Fin 2 → ℤ) → ℝ := fun v ↦ Real.exp (-π * epsteinForm τ v * t) with he
  have hQ : ∀ v, epsteinForm τ v - epsteinForm UpperHalfPlane.ρ v =
      h * fF v + δ / y * cm v + Rf v := fun v ↦ epsteinForm_sub_rho τ v
  have h4 : ∀ v : Fin 2 → ℤ,
      (4 : ℝ) * hexNorm v = (2 * (v 1 : ℝ) - v 0) ^ 2 + 3 * (v 0 : ℝ) ^ 2 :=
    fun v ↦ by exact_mod_cast four_mul_hexNorm v
  -- summability of the weighted pieces
  have sF : Summable fun v ↦ hexW t v * fF v :=
    summable_hexW_mul ht0 (K := 8 / 3) (by norm_num) fun v ↦ by
      have := h4 v
      simp only [hfF]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v 0 : ℝ), sq_nonneg (2 * (v 1 : ℝ) - v 0)]
  have sC : Summable fun v ↦ hexW t v * cm v :=
    summable_hexW_mul ht0 (K := 8 / 3) (by norm_num) fun v ↦ by
      have := h4 v
      simp only [hcm]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((v 0 : ℝ) - (2 * (v 1 : ℝ) - v 0)),
        sq_nonneg ((v 0 : ℝ) + (2 * (v 1 : ℝ) - v 0))]
  have hR0 : ∀ v, 0 ≤ Rf v := fun v ↦ by simp only [hRf]; positivity
  have hRle : ∀ v, Rf v ≤ 4 / 3 * (h ^ 2 + δ ^ 2) / y * hexNorm v := fun v ↦ by
    have h4v := h4 v
    have hnum : h ^ 2 * (2 * (v 1 : ℝ) - v 0) ^ 2 / 3 + δ ^ 2 * (v 0 : ℝ) ^ 2 ≤
        4 / 3 * (h ^ 2 + δ ^ 2) * hexNorm v := by
      nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg (v 0 : ℝ)),
        mul_nonneg (sq_nonneg δ) (sq_nonneg (2 * (v 1 : ℝ) - v 0))]
    simp only [hRf]
    calc _ ≤ 4 / 3 * (h ^ 2 + δ ^ 2) * hexNorm v / y := div_le_div_of_nonneg_right hnum hy.le
      _ = _ := by ring
  have sR : Summable fun v ↦ hexW t v * Rf v :=
    summable_hexW_mul ht0 (K := 4 / 3 * (h ^ 2 + δ ^ 2) / y) (by positivity) fun v ↦ by
      rw [abs_of_nonneg (hR0 v)]
      exact hRle v
  -- the linear terms average to zero
  have Z1 : ∑' v, hexW t v * fF v = 0 :=
    tsum_hexW_mul_eq_zero_of_rot
      (fun v ↦ by simp only [hfF, hexRot_zero, hexRot_one]; push_cast; ring) sF
  have Z2 : ∑' v, hexW t v * cm v = 0 :=
    tsum_hexW_mul_eq_zero_of_refl (fun v ↦ by
      simp only [hcm, hexRefl_zero, hexRefl_one]; push_cast; ring)
  -- the comparison function: exact on the six units, linearised elsewhere
  set I : (Fin 2 → ℤ) → ℝ := fun v ↦ if v ∈ hexUnits then
    e v - hexW t v * (1 - π * t * (h * fF v + δ / y * cm v + Rf v)) else 0 with hI
  set g : (Fin 2 → ℤ) → ℝ := fun v ↦ hexW t v - π * t * h * (hexW t v * fF v) -
    π * t * (δ / y) * (hexW t v * cm v) - π * t * (hexW t v * Rf v) + I v with hg_def
  have hg : ∀ v, g v ≤ e v := by
    intro v
    have hb := hexW_mul_le_exp τ t v
    rw [hQ v] at hb
    simp only [hg_def, hI]
    split_ifs
    · linarith
    · simp only [he] at hb ⊢
      linarith
  have sI : Summable I := summable_of_ne_finset_zero (s := hexUnits) fun v hv ↦ by simp [hI, hv]
  have sg : Summable g :=
    ((((summable_hexW ht0).sub (sF.mul_left (π * t * h))).sub (sC.mul_left (π * t * (δ / y)))).sub
      (sR.mul_left (π * t))).add sI
  have se : Summable e := summable_epsteinTheta_term τ ht0
  have hle : ∑' v, g v ≤ epsteinTheta τ t := Summable.tsum_le_tsum hg sg se
  have hIsum : ∑' v, I v = ∑ v ∈ hexUnits,
      (e v - hexW t v * (1 - π * t * (h * fF v + δ / y * cm v + Rf v))) := by
    rw [tsum_eq_sum (s := hexUnits) fun v hv ↦ by simp [hI, hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hI, hv]
  have hgsum : ∑' v, g v = epsteinTheta UpperHalfPlane.ρ t - π * t * ∑' v, hexW t v * Rf v +
      ∑ v ∈ hexUnits, (e v - hexW t v * (1 - π * t * (h * fF v + δ / y * cm v + Rf v))) := by
    rw [hg_def]
    rw [Summable.tsum_add (((summable_hexW ht0).sub (sF.mul_left _)).sub (sC.mul_left _) |>.sub
      (sR.mul_left _)) sI, Summable.tsum_sub (((summable_hexW ht0).sub (sF.mul_left _)).sub
      (sC.mul_left _)) (sR.mul_left _), Summable.tsum_sub ((summable_hexW ht0).sub
      (sF.mul_left _)) (sC.mul_left _), Summable.tsum_sub (summable_hexW ht0) (sF.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, Z1, Z2, hIsum, tsum_hexW]
    ring
  -- the quadratic remainders outside the units
  set B : (Fin 2 → ℤ) → ℝ := fun v ↦ 4 / y * (h ^ 2 + δ ^ 2) * E * hexW (t / 4) v with hB_def
  have hB0 : ∀ v, 0 ≤ B v := fun v ↦ by
    have := (hexW_pos (t / 4) v).le
    positivity
  set J : (Fin 2 → ℤ) → ℝ := fun v ↦ if v ∈ hexUnits then hexW t v * Rf v else 0 with hJ
  have hB : ∀ v, hexW t v * Rf v ≤ J v + B v := by
    intro v
    by_cases hv : v ∈ hexUnits
    · simp only [hJ, hv, ↓reduceIte]
      linarith [hB0 v]
    simp only [hJ, hv, ↓reduceIte, zero_add]
    by_cases h0 : v = 0
    · have : Rf v = 0 := by simp [hRf, h0]
      rw [this, mul_zero]
      exact hB0 v
    have hN := three_le_hexNorm hv h0
    have hWN := hexW_mul_hexNorm_le_of_three ht hN
    have hK : 0 ≤ 4 / 3 * (h ^ 2 + δ ^ 2) / y := by positivity
    calc hexW t v * Rf v ≤ hexW t v * (4 / 3 * (h ^ 2 + δ ^ 2) / y * hexNorm v) :=
          mul_le_mul_of_nonneg_left (hRle v) (hexW_pos t v).le
      _ = 4 / 3 * (h ^ 2 + δ ^ 2) / y * (hexW t v * hexNorm v) := by ring
      _ ≤ 4 / 3 * (h ^ 2 + δ ^ 2) / y * (3 * E * hexW (t / 4) v) :=
          mul_le_mul_of_nonneg_left hWN hK
      _ = B v := by simp only [hB_def]; ring
  have sJ : Summable J := summable_of_ne_finset_zero (s := hexUnits) fun v hv ↦ by simp [hJ, hv]
  have sB : Summable B := (summable_hexW (by positivity : 0 < t / 4)).mul_left _
  have hJsum : ∑' v, J v = ∑ v ∈ hexUnits, hexW t v * Rf v := by
    rw [tsum_eq_sum (s := hexUnits) fun v hv ↦ by simp [hJ, hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hJ, hv]
  have hBsum : ∑' v, B v = 4 / y * (h ^ 2 + δ ^ 2) * E * epsteinTheta UpperHalfPlane.ρ (t / 4) := by
    rw [hB_def, tsum_mul_left, tsum_hexW]
  have hRsum : ∑' v, hexW t v * Rf v ≤
      (∑ v ∈ hexUnits, hexW t v * Rf v) + 4 / y * (h ^ 2 + δ ^ 2) * E *
        epsteinTheta UpperHalfPlane.ρ (t / 4) := by
    calc ∑' v, hexW t v * Rf v ≤ ∑' v, (J v + B v) := Summable.tsum_le_tsum hB sR (sJ.add sB)
      _ = _ := by rw [sJ.tsum_add sB, hJsum, hBsum]
  -- the linear terms vanish on the units as well
  have hS1L : ∑ v ∈ hexUnits, hexW t v * (h * fF v + δ / y * cm v) = 0 := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hexW_of_mem hv], ← Finset.mul_sum, sum_hexUnits]
    simp only [hfF, hcm, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hfin : ∑ v ∈ hexUnits, (e v - hexW t v * (1 - π * t * (h * fF v + δ / y * cm v + Rf v))) =
      ∑ v ∈ hexUnits, (e v - hexW t v) +
        π * t * ∑ v ∈ hexUnits, hexW t v * (h * fF v + δ / y * cm v) +
        π * t * ∑ v ∈ hexUnits, hexW t v * Rf v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hfin, hS1L] at hgsum
  have hpt : 0 ≤ π * t := by positivity
  have := mul_le_mul_of_nonneg_left hRsum hpt
  simp only [he] at hgsum
  nlinarith

/-! ### The six-term inequality -/

/-- `Θ_ρ(t/4) ≤ 21/5` for `t ≥ 1`: `Θ_ρ(t/4) ≤ Θ_ρ(1/4) = 4 Θ_ρ(4) ≤ 4 Θ_ρ(2)`. -/
theorem epsteinTheta_rho_quarter_le {t : ℝ} (ht : 1 ≤ t) :
    epsteinTheta UpperHalfPlane.ρ (t / 4) ≤ 21 / 5 := by
  have h1 := RankinSelberg.epsteinTheta_anti UpperHalfPlane.ρ (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith : 1 / 4 ≤ t / 4)
  have h2 := epsteinTheta_inv UpperHalfPlane.ρ (by norm_num : (0 : ℝ) < 4)
  have h3 := RankinSelberg.epsteinTheta_anti UpperHalfPlane.ρ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 4)
  have h4 := epsteinTheta_rho_two_le
  linarith

/-- `e^{−9a/4} ≤ e^{−a}/32` for `a = 2πt/√3`, `t ≥ 1`. -/
theorem exp_nine_quarters_le {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-(9 / 4) * (2 * π / √3 * t)) ≤ Real.exp (-(2 * π / √3 * t)) / 32 := by
  have hv := exp_neg_pi_div_sqrt_three_le
  have hk : 0 < π / √3 := by positivity
  have hhalf : Real.exp (-(π / √3 / 2)) ≤ 1 / 2 := by
    have e : Real.exp (-(π / √3 / 2)) ^ 2 = Real.exp (-(π / √3)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    nlinarith [Real.exp_pos (-(π / √3 / 2))]
  have h5 : Real.exp (-(5 / 4) * (2 * π / √3 * t)) ≤ 1 / 32 := by
    calc Real.exp (-(5 / 4) * (2 * π / √3 * t)) ≤ Real.exp (-(π / √3) * 2 + -(π / √3 / 2)) := by
          apply Real.exp_le_exp.2
          have := mul_nonneg hk.le (sub_nonneg.2 ht)
          have e : -(5 / 4) * (2 * π / √3 * t) = -(5 / 2) * (π / √3 * t) := by ring
          rw [e]
          nlinarith
      _ = Real.exp (-(π / √3)) ^ 2 * Real.exp (-(π / √3 / 2)) := by
          rw [Real.exp_add, ← Real.exp_natCast_mul]
          ring_nf
      _ ≤ (1 / 4) ^ 2 * (1 / 2) := by
          gcongr
      _ = 1 / 32 := by norm_num
  have e : Real.exp (-(9 / 4) * (2 * π / √3 * t)) =
      Real.exp (-(2 * π / √3 * t)) * Real.exp (-(5 / 4) * (2 * π / √3 * t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  have := Real.exp_pos (-(2 * π / √3 * t))
  nlinarith

/-- The six units at `τ`: `∑(e^{−πtQ_τ(v)} − e^{−a}) = e^{−a}(2e^{p} + 2e^{−q₁} + 2e^{−q₂} − 6)`,
with `p = πt(2/√3 − 1/y)`, `q₁ = πt(x²/y + y − 2/√3)`, `q₂ = πt((x+1)²/y + y − 2/√3)`. -/
theorem sum_hexUnits_exp_sub (τ : ℍ) (t : ℝ) :
    ∑ v ∈ hexUnits, (Real.exp (-π * epsteinForm τ v * t) - hexW t v) =
      Real.exp (-(2 * π / √3 * t)) *
        (2 * Real.exp (π * t * (2 / √3 - 1 / τ.im)) +
          2 * Real.exp (-(π * t * (τ.re ^ 2 / τ.im + τ.im - 2 / √3))) +
          2 * Real.exp (-(π * t * ((τ.re + 1) ^ 2 / τ.im + τ.im - 2 / √3))) - 6) := by
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun v hv ↦ hexW_of_mem (t := t) hv,
    Finset.sum_const, card_hexUnits, sum_hexUnits]
  simp only [epsteinForm_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring_nf
  simp only [← Real.exp_add]
  ring_nf

/-- **Six terms suffice.** If the six minimal vectors of `ρ` gain enough at `τ`,
`(21/40)(πt/y)(h² + δ²) ≤ 2e^{p} + 2e^{−q₁} + 2e^{−q₂} − 6`, then `Θ_ρ(t) ≤ Θ_τ(t)` (`t ≥ 1`). -/
theorem epsteinTheta_rho_le_of_six (τ : ℍ) {t : ℝ} (ht : 1 ≤ t)
    (hsix : 21 / 40 * (π * t / τ.im) * ((τ.im - √3 / 2) ^ 2 + (τ.re + 1 / 2) ^ 2) ≤
      2 * Real.exp (π * t * (2 / √3 - 1 / τ.im)) +
        2 * Real.exp (-(π * t * (τ.re ^ 2 / τ.im + τ.im - 2 / √3))) +
        2 * Real.exp (-(π * t * ((τ.re + 1) ^ 2 / τ.im + τ.im - 2 / √3))) - 6) :
    epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t := by
  have hlat := epsteinTheta_sub_rho_ge τ ht
  rw [sum_hexUnits_exp_sub] at hlat
  have hy := τ.im_pos
  set A := Real.exp (-(2 * π / √3 * t)) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set D := (τ.im - √3 / 2) ^ 2 + (τ.re + 1 / 2) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hE := exp_nine_quarters_le ht
  have hT := epsteinTheta_rho_quarter_le ht
  have hT0 : 0 ≤ epsteinTheta UpperHalfPlane.ρ (t / 4) := by
    linarith [epsteinTheta_sub_one_nonneg UpperHalfPlane.ρ (by linarith : (0 : ℝ) < t / 4)]
  have hK : 0 ≤ π * t * (4 / τ.im * D) := by positivity
  have htail : π * t * (4 / τ.im * D * Real.exp (-(9 / 4) * (2 * π / √3 * t)) *
      epsteinTheta UpperHalfPlane.ρ (t / 4)) ≤ A * (21 / 40 * (π * t / τ.im) * D) := by
    calc π * t * (4 / τ.im * D * Real.exp (-(9 / 4) * (2 * π / √3 * t)) *
          epsteinTheta UpperHalfPlane.ρ (t / 4)) =
          π * t * (4 / τ.im * D) * (Real.exp (-(9 / 4) * (2 * π / √3 * t)) *
            epsteinTheta UpperHalfPlane.ρ (t / 4)) := by ring
      _ ≤ π * t * (4 / τ.im * D) * (A / 32 * (21 / 5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE hT hT0 (by positivity)) hK
      _ = A * (21 / 40 * (π * t / τ.im) * D) := by ring
  have := mul_le_mul_of_nonneg_left hsix hA0.le
  linarith

/-! ### The line `Re τ = 1/2`: Montgomery's second step -/

/-- `e^w ≥ 1 + w + w²/2 + w³/6` for every real `w`. For `w < 0`: `z ↦ e^z(1 − z + z²/2 − z³/6)`
has derivative `−e^z z³/6 ≤ 0` on `z ≥ 0`. -/
theorem cubic_le_exp (w : ℝ) : 1 + w + w ^ 2 / 2 + w ^ 3 / 6 ≤ Real.exp w := by
  rcases le_or_gt 0 w with hw | hw
  · have h := Real.sum_le_exp_of_nonneg hw 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  · set G : ℝ → ℝ := fun z ↦ Real.exp z * (1 - z + z ^ 2 / 2 - z ^ 3 / 6) with hG
    have hd : ∀ z, HasDerivAt G (-(Real.exp z * z ^ 3 / 6)) z := by
      intro z
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z + z ^ 2 / 2 - z ^ 3 / 6) (-1 + z - z ^ 2 / 2) z := by
        have := (((hasDerivAt_id z).const_sub 1).add ((hasDerivAt_pow 2 z).div_const 2)).sub
          ((hasDerivAt_pow 3 z).div_const 6)
        convert this using 1
        · funext x
          simp
        · simp
          ring
      convert (Real.hasDerivAt_exp z).mul h1 using 1
      ring
    have hanti : AntitoneOn G (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun z _ ↦ (hd z).continuousAt.continuousWithinAt
      · exact fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hd z).deriv]
        have hz0 : 0 < z := hz
        have := Real.exp_pos z
        have : 0 ≤ z ^ 3 := by positivity
        nlinarith
    have h1 : G (-w) ≤ G 0 :=
      hanti (mem_Ici.2 le_rfl) (by simp only [mem_Ici]; linarith) (by linarith)
    simp only [hG] at h1
    have e : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos w).le
    norm_num at h2
    nlinarith [Real.exp_pos w, Real.exp_pos (-w)]

/-- **The line inequality.** For `1/2 ≤ l ≤ 21/20`, `p ≥ 0` and `(2π/√3)(l − 1/2) ≤ p(l + 1/4)`:
`(21/40)(l − 1/2) p ≤ 2e^p + 4e^{−lp} − 6`. -/
theorem line_ineq {p l : ℝ} (hl : 1 / 2 ≤ l) (hl2 : l ≤ 21 / 20) (hp : 0 ≤ p)
    (hpl : 2 * π / √3 * (l - 1 / 2) ≤ p * (l + 1 / 4)) :
    21 / 40 * ((l - 1 / 2) * p) ≤ 2 * Real.exp p + 4 * Real.exp (-(l * p)) - 6 := by
  have e1 := cubic_le_exp p
  have e2 := cubic_le_exp (-(l * p))
  have hk : 3.62 ≤ 2 * π / √3 := by
    have h3 := sqrt_three_lt
    have hπ := Real.pi_gt_d2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hε : 0 ≤ l - 1 / 2 := by linarith
  have hkε : 3.62 * (l - 1 / 2) ≤ p * (l + 1 / 4) :=
    le_trans (mul_le_mul_of_nonneg_right hk hε) hpl
  rcases le_or_gt p (5 / 4) with hp5 | hp5
  · have hB : 1.25 * (l + 1 / 4) ≤ 1 + 2 * l ^ 2 + p * (1 - 2 * l ^ 3) / 3 := by
      rcases le_or_gt (2 * l ^ 3) 1 with hc | hc
      · nlinarith [mul_nonneg hp (by linarith : (0 : ℝ) ≤ 1 - 2 * l ^ 3), sq_nonneg (l - 5 / 16)]
      · have h5 : 5 / 4 * (1 - 2 * l ^ 3) ≤ p * (1 - 2 * l ^ 3) := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 4 - p)
            (by linarith : (0 : ℝ) ≤ 2 * l ^ 3 - 1)]
        nlinarith [mul_nonneg hε (by linarith : (0 : ℝ) ≤ 21 / 20 - l),
          mul_nonneg (mul_nonneg hε (by linarith : (0 : ℝ) ≤ 21 / 20 - l))
            (by linarith : (0 : ℝ) ≤ l)]
    have key : 181 / 40 * (l - 1 / 2) ≤ p * (1 + 2 * l ^ 2 + p * (1 - 2 * l ^ 3) / 3) := by
      nlinarith [mul_le_mul_of_nonneg_left hB hp]
    have hpoly : 2 * (1 + p + p ^ 2 / 2 + p ^ 3 / 6) +
        4 * (1 + -(l * p) + (-(l * p)) ^ 2 / 2 + (-(l * p)) ^ 3 / 6) - 6 -
          21 / 40 * ((l - 1 / 2) * p) =
        p * (p * (1 + 2 * l ^ 2 + p * (1 - 2 * l ^ 3) / 3) - 181 / 40 * (l - 1 / 2)) := by ring
    nlinarith [mul_nonneg hp (sub_nonneg.2 key)]
  · have h1 : 21 / 40 * ((l - 1 / 2) * p) ≤ 21 / 40 * (11 / 20 * p) := by nlinarith
    have hq := Real.exp_pos (-(l * p))
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p - 5 / 4) (by linarith : (0 : ℝ) ≤ p - 5 / 4),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ p - 5 / 4)
        (by linarith : (0 : ℝ) ≤ p - 5 / 4)) hp]

/-- **Montgomery's second step on `Re τ = −1/2`**: `Θ_ρ(t) ≤ Θ_τ(t)` for `Re τ = −1/2`,
`√3/2 ≤ Im τ < 3/2`, `t ≥ 1`. On this line the six-term inequality reduces to the line
inequality with `l = (√3/2) y − 1/4`, `p = πt(2/√3 − 1/y)`, since `q₁ = q₂ = lp` and
`πt h²/y = (l − 1/2) p`. -/
theorem epsteinTheta_rho_le_of_re_eq {τ : ℍ} (hre : τ.re = -1 / 2) (hy0 : √3 / 2 ≤ τ.im)
    (hy1 : τ.im < 3 / 2) {t : ℝ} (ht : 1 ≤ t) :
    epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t := by
  apply epsteinTheta_rho_le_of_six τ ht
  set y := τ.im with hy_def
  have hy : 0 < y := τ.im_pos
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  have hs1 := sqrt_three_lt
  set l := y * √3 / 2 - 1 / 4 with hl
  set p := π * t * (2 / √3 - 1 / y) with hp
  have hq : π * t * ((-1 / 2) ^ 2 / y + y - 2 / √3) = l * p := by
    rw [hl, hp]
    field_simp
    linear_combination (8 * y) * h3
  have hq' : π * t * ((-1 / 2 + 1) ^ 2 / y + y - 2 / √3) = l * p := by
    rw [← hq]
    ring
  have hD : π * t / y * ((y - √3 / 2) ^ 2 + (-1 / 2 + 1 / 2) ^ 2) = (l - 1 / 2) * p := by
    rw [hl, hp]
    field_simp
    linear_combination (4 * √3 - 8 * y) * h3
  rw [hre, hq, hq', mul_assoc (21 / 40 : ℝ), hD]
  have hl1 : 1 / 2 ≤ l := by
    rw [hl]
    nlinarith
  have hl2 : l ≤ 21 / 20 := by
    rw [hl]
    nlinarith
  have hp0 : 0 ≤ p := by
    rw [hp]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, div_le_div_iff₀ hy hs]
    linarith
  have hpl : 2 * π / √3 * (l - 1 / 2) ≤ p * (l + 1 / 4) := by
    have e1 : p * (l + 1 / 4) = π * t * (y - √3 / 2) := by
      rw [hl, hp]
      field_simp
      ring
    have e2 : 2 * π / √3 * (l - 1 / 2) = π * (y - √3 / 2) := by
      rw [hl]
      field_simp
      linear_combination 4 * h3
    rw [e1, e2]
    have : 0 ≤ y - √3 / 2 := by linarith
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le this) (sub_nonneg.2 ht)]
  have := line_ineq hl1 hl2 hp0 hpl
  linarith

/-- **Montgomery's second step**, the named input `ThetaHalfLineMinimal`, proved. -/
theorem thetaHalfLineMinimal : ThetaHalfLineMinimal := by
  intro y hy hy0 hy1 t ht
  rw [← epsteinTheta_reflect (pt (1 / 2) y hy)]
  apply epsteinTheta_rho_le_of_re_eq _ _ _ ht
  · rw [reflect_re]
    show -(1 / 2 : ℝ) = -1 / 2
    norm_num
  · rw [reflect_im]
    exact hy0
  · rw [reflect_im]
    exact hy1

/-- **Montgomery's first step alone now suffices**: `ThetaReToHalf → MontgomeryCompact`. -/
theorem montgomeryCompact_of_reToHalf (h : ThetaReToHalf) : MontgomeryCompact :=
  montgomeryCompact_of_steps h thetaHalfLineMinimal

/-! ### The cusp down to `Im τ ≥ 1.31` -/

/-- **Montgomery's inequality for `Im τ ≥ 131/100`** (`t ≥ 1`): the two vectors `(0, ±1)` give
`Θ_τ(t) ≥ 1 + 2e^{−a}e^{p}` with `p = πt(2/√3 − 1/y) ≥ 1.228`, and `2e^p ≥ 6 + 2.1/4`. -/
theorem epsteinTheta_rho_le_of_im_ge {τ : ℍ} (hτ : 131 / 100 ≤ τ.im) {t : ℝ} (ht : 1 ≤ t) :
    epsteinTheta UpperHalfPlane.ρ t ≤ epsteinTheta τ t := by
  have ht0 : 0 < t := by linarith
  have hy := τ.im_pos
  have hρ := epsteinTheta_rho_le t ht0
  have hhalf : epsteinTheta UpperHalfPlane.ρ (t / 2) ≤ 21 / 10 := by
    have h1 := RankinSelberg.epsteinTheta_anti UpperHalfPlane.ρ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 1 / 2 ≤ t / 2)
    have h2 := epsteinTheta_inv UpperHalfPlane.ρ (two_pos : (0 : ℝ) < 2)
    have h3 := epsteinTheta_rho_two_le
    linarith
  have hθ0 : 0 ≤ epsteinTheta UpperHalfPlane.ρ (t / 2) := by
    linarith [epsteinTheta_sub_one_nonneg UpperHalfPlane.ρ (half_pos ht0)]
  have hlow := one_add_two_mul_exp_le_epsteinTheta τ ht0
  set A := Real.exp (-(2 * π / √3) * t) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set p := π * t * (2 / √3 - 1 / τ.im) with hp
  have hs1 := sqrt_three_lt
  have hπ := Real.pi_gt_d2
  have hs0 : (0 : ℝ) < √3 := by positivity
  have h2s : 1.1546 ≤ 2 / √3 := by
    rw [le_div_iff₀ hs0]
    nlinarith
  have h1y : 1 / τ.im ≤ 100 / 131 := by
    rw [div_le_div_iff₀ hy (by norm_num)]
    linarith
  have hp1 : 1.228 ≤ p := by
    have h0 : 0.3912 ≤ 2 / √3 - 1 / τ.im := by linarith
    have h1 : 0.3912 * 3.14 ≤ (2 / √3 - 1 / τ.im) * π :=
      mul_le_mul h0 hπ.le (by norm_num) (by linarith)
    have h2 : (2 / √3 - 1 / τ.im) * π ≤ (2 / √3 - 1 / τ.im) * π * t :=
      le_mul_of_one_le_right (by linarith) ht
    have e : p = (2 / √3 - 1 / τ.im) * π * t := by rw [hp]; ring
    rw [e]
    linarith
  have hep : 3.2625 ≤ Real.exp p := by
    have := cubic_le_exp p
    nlinarith
  have e1 : Real.exp (-π * t / τ.im) = A * Real.exp p := by
    rw [hA, hp, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (-(3 * π / √3) * t) = A * Real.exp (-(π / √3 * t)) := by
    rw [hA, ← Real.exp_add]
    ring_nf
  have hq : Real.exp (-(π / √3 * t)) ≤ 1 / 4 := by
    calc Real.exp (-(π / √3 * t)) ≤ Real.exp (-(π / √3)) := by
          apply Real.exp_le_exp.2
          have : 0 < π / √3 := by positivity
          nlinarith
      _ ≤ 1 / 4 := exp_neg_pi_div_sqrt_three_le
  rw [e1] at hlow
  rw [e2] at hρ
  have h3 : A * Real.exp (-(π / √3 * t)) * epsteinTheta UpperHalfPlane.ρ (t / 2) ≤
      A * (1 / 4) * (21 / 10) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq hA0.le) hhalf hθ0 (by positivity)
  nlinarith

/-! ### The six-term inequality on the compact piece -/

/-- **The six-term inequality.** For `0 ≤ x ≤ 1/2`, `√3/2 ≤ y < 131/100`, `x² + y² ≥ 1` and
`t ≥ 1`, with `p = πt(2/√3 − 1/y)`, `q₁ = πt(x²/y + y − 2/√3)`, `q₂ = πt((1 − x)²/y + y − 2/√3)`:
`(21/40)(πt/y)((y − √3/2)² + (x − 1/2)²) ≤ 2e^{p} + 2e^{−q₁} + 2e^{−q₂} − 6`.
The six minimal vectors of `ρ` must gain on the hexagonal value `6e^{−2πt/√3}` at least the
quadratic remainder of all longer vectors (`epsteinTheta_rho_le_of_six`, at `−x̄ + iy`). The left
side depends on `τ` only through the hyperbolic distance `d = d(τ, ρ + 1)`, as
`(21/40)·πt·√3(cosh d − 1)`. It follows from `SixTermFar`
(`sixTermInequality_of_far`). -/
def SixTermInequality : Prop :=
  ∀ x y t : ℝ, 0 ≤ x → x ≤ 1 / 2 → √3 / 2 ≤ y → y < 131 / 100 → 1 ≤ x ^ 2 + y ^ 2 → 1 ≤ t →
    21 / 40 * (π * t / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
      2 * Real.exp (π * t * (2 / √3 - 1 / y)) +
        2 * Real.exp (-(π * t * (x ^ 2 / y + y - 2 / √3))) +
        2 * Real.exp (-(π * t * ((1 - x) ^ 2 / y + y - 2 / √3))) - 6

/-- **The six-term inequality gives Montgomery's theorem on the compact part**, with the cusp
`Im τ ≥ 131/100` from `epsteinTheta_rho_le_of_im_ge` and the reflection `τ ↦ −τ̄`. -/
theorem montgomeryCompact_of_sixTerm (h : SixTermInequality) : MontgomeryCompact := by
  intro τ hτ hx hy t ht
  rcases le_or_gt (131 / 100) τ.im with hy' | hy'
  · exact epsteinTheta_rho_le_of_im_ge hy' ht
  have hy3 := sqrt_three_div_two_le_im_of_mem_fd hτ
  have hx2 : τ.re ≤ 1 / 2 := (abs_le.1 hτ.2).2
  have hn : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have := hτ.1
    rw [Complex.normSq_apply] at this
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this
    nlinarith
  rw [← epsteinTheta_reflect τ]
  apply epsteinTheta_rho_le_of_six (reflect τ) ht
  simp only [reflect_re, reflect_im]
  have e1 : (-τ.re) ^ 2 = τ.re ^ 2 := by ring
  have e2 : (-τ.re + 1) ^ 2 = (1 - τ.re) ^ 2 := by ring
  have e3 : (-τ.re + 1 / 2) ^ 2 = (τ.re - 1 / 2) ^ 2 := by ring
  rw [e1, e2, e3]
  exact h τ.re τ.im t hx hx2 hy3 hy' hn ht

/-! ### Reduction to `t = 1` -/

/-- **Convexity of `t ↦ e^{tu}`**: `t(e^u − 1) ≤ e^{tu} − 1` for `t ≥ 1` (the chord from `0`). -/
theorem mul_exp_sub_one_le (u : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    t * (Real.exp u - 1) ≤ Real.exp (t * u) - 1 := by
  have ht0 : 0 < t := by linarith
  have h := convexOn_exp.2 (Set.mem_univ (t * u)) (Set.mem_univ 0) (inv_nonneg.2 ht0.le)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ht)) (by ring : t⁻¹ + (1 - t⁻¹) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at h
  have h2 := mul_le_mul_of_nonneg_left h ht0.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul, mul_sub, mul_one,
    mul_inv_cancel₀ ht0.ne'] at h2
  linarith

/-- **The six-term inequality at `t ≥ 1` from `t = 1`.** The left side is linear in `t`; the right
side `2∑(e^{tu_i} − 1)` is convex in `t` and vanishes at `t = 0`. -/
theorem sixTerm_of_one {x y t : ℝ} (ht : 1 ≤ t)
    (h : 21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
      2 * Real.exp (π * (2 / √3 - 1 / y)) + 2 * Real.exp (-(π * (x ^ 2 / y + y - 2 / √3))) +
        2 * Real.exp (-(π * ((1 - x) ^ 2 / y + y - 2 / √3))) - 6) :
    21 / 40 * (π * t / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
      2 * Real.exp (π * t * (2 / √3 - 1 / y)) +
        2 * Real.exp (-(π * t * (x ^ 2 / y + y - 2 / √3))) +
        2 * Real.exp (-(π * t * ((1 - x) ^ 2 / y + y - 2 / √3))) - 6 := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have e1 : π * t * (2 / √3 - 1 / y) = t * (π * (2 / √3 - 1 / y)) := by ring
  have e2 : -(π * t * (x ^ 2 / y + y - 2 / √3)) = t * -(π * (x ^ 2 / y + y - 2 / √3)) := by
    ring
  have e3 : -(π * t * ((1 - x) ^ 2 / y + y - 2 / √3)) =
      t * -(π * ((1 - x) ^ 2 / y + y - 2 / √3)) := by ring
  have eL : 21 / 40 * (π * t / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) =
      t * (21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2)) := by ring
  rw [e1, e2, e3, eL]
  have k1 := mul_exp_sub_one_le (π * (2 / √3 - 1 / y)) ht
  have k2 := mul_exp_sub_one_le (-(π * (x ^ 2 / y + y - 2 / √3))) ht
  have k3 := mul_exp_sub_one_le (-(π * ((1 - x) ^ 2 / y + y - 2 / √3))) ht
  have := mul_le_mul_of_nonneg_left h ht0
  linarith

/-! ### Near `ρ + 1` -/

/-- **A quadratic lower bound**: `e^w − 1 ≥ w + (1/2 − 7π/120)w²` for `w ≥ −7π/20`, from
`cubic_le_exp`. -/
theorem exp_sub_one_ge_quad {w : ℝ} (hw : -(7 * π / 20) ≤ w) :
    w + (1 / 2 - 7 * π / 120) * w ^ 2 ≤ Real.exp w - 1 := by
  have h := cubic_le_exp w
  have : (1 / 2 - 7 * π / 120) * w ^ 2 ≤ w ^ 2 / 2 + w ^ 3 / 6 := by
    nlinarith [mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ w + 7 * π / 20)]
  linarith

/-- **The six-term inequality at `t = 1` near `ρ + 1`**: where `(1 − x)²/y + y − 2/√3 ≤ 7/20`
(this contains the whole line `x = 1/2` below `y = 131/100`). Put `b₁ = 1/y − 2/√3`,
`b₂ = x²/y + y − 2/√3`, `b₃ = (1 − x)²/y + y − 2/√3`: the values `aᵢ` of `Q_{x+iy}` at the
superbase `(0, 1), (1, 0), (1, −1)`, minus the hexagonal minimum `2/√3`. Conway's topograph
relation `2∑aᵢaⱼ − ∑aᵢ² = 4` (discriminant `−4`) becomes `∑bᵢ² = s²/2 + (2/√3)s` with
`s = ∑bᵢ = 2((y − √3/2)² + (x − 1/2)²)/y`, and the bound `e^w − 1 ≥ w + λ₀w²`
(`exp_sub_one_ge_quad`) gives the right side `≥ −2πs + 2λ₀π²(2/√3)s ≥ (21/80)πs`. -/
theorem sixTerm_one_near {x y : ℝ} (hx1 : x ≤ 1 / 2) (hy : √3 / 2 ≤ y)
    (hb : (1 - x) ^ 2 / y + y - 2 / √3 ≤ 7 / 20) :
    21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
      2 * Real.exp (π * (2 / √3 - 1 / y)) + 2 * Real.exp (-(π * (x ^ 2 / y + y - 2 / √3))) +
        2 * Real.exp (-(π * ((1 - x) ^ 2 / y + y - 2 / √3))) - 6 := by
  have hs3 : 0 < √3 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hpi := Real.pi_pos
  have hb1 : 1 / y - 2 / √3 ≤ 0 := by
    have : 1 / y ≤ 2 / √3 := by
      rw [div_le_div_iff₀ hy0 hs3]; nlinarith
    linarith
  have hb2 : x ^ 2 / y ≤ (1 - x) ^ 2 / y :=
    div_le_div_of_nonneg_right (by nlinarith) hy0.le
  have k1 := exp_sub_one_ge_quad (w := π * (2 / √3 - 1 / y)) (by nlinarith)
  have k2 := exp_sub_one_ge_quad (w := -(π * (x ^ 2 / y + y - 2 / √3))) (by nlinarith)
  have k3 := exp_sub_one_ge_quad (w := -(π * ((1 - x) ^ 2 / y + y - 2 / √3))) (by nlinarith)
  have iQ : (y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2 =
      y * (2 * ((1 - x + x ^ 2 + y ^ 2) / y - √3)) / 2 := by
    field_simp; linear_combination h3
  have i1 : π * (2 / √3 - 1 / y) + -(π * (x ^ 2 / y + y - 2 / √3)) +
      -(π * ((1 - x) ^ 2 / y + y - 2 / √3)) =
      -(π * (2 * ((1 - x + x ^ 2 + y ^ 2) / y - √3))) := by
    field_simp; linear_combination (-2 * y) * h3
  have i2 : (π * (2 / √3 - 1 / y)) ^ 2 + (-(π * (x ^ 2 / y + y - 2 / √3))) ^ 2 +
      (-(π * ((1 - x) ^ 2 / y + y - 2 / √3))) ^ 2 =
      π ^ 2 * ((2 * ((1 - x + x ^ 2 + y ^ 2) / y - √3)) ^ 2 / 2 +
        2 / √3 * (2 * ((1 - x + x ^ 2 + y ^ 2) / y - √3))) := by
    field_simp
    linear_combination (4 * y * √3 * (1 - x + x ^ 2) - 2 * y ^ 2 * (√3 ^ 2 + 2) +
      4 * y ^ 3 * √3) * h3
  set s := 2 * ((1 - x + x ^ 2 + y ^ 2) / y - √3) with hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ y * s / 2 := by rw [← iQ]; positivity
    nlinarith
  have hL : 21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) = 21 / 80 * π * s := by
    rw [iQ]; field_simp; ring
  rw [hL]
  have hl0 : 0.31625 ≤ 1 / 2 - 7 * π / 120 := by linarith [Real.pi_lt_d2]
  have hc : 3.6256 ≤ π * (2 / √3) := by
    rw [mul_div_assoc', le_div_iff₀ hs3]
    nlinarith [sqrt_three_lt, Real.pi_gt_d2]
  have hlam : 2263 / 2000 ≤ (1 / 2 - 7 * π / 120) * (π * (2 / √3)) := by
    have := mul_le_mul hl0 hc (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hprod := mul_le_mul_of_nonneg_right hlam (by positivity : 0 ≤ π * s)
  have hsq : 0 ≤ (1 / 2 - 7 * π / 120) * (π ^ 2 * s ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith [k1, k2, k3, i1, i2, hprod, hsq]

/-! ### The step away from `ρ + 1` -/

/-- **The six-term inequality away from `ρ + 1`.** At `t = 1`, for `0 ≤ x ≤ 1/2`,
`√3/2 ≤ y < 131/100`, `x² + y² ≥ 1` and `(1 − x)²/y + y − 2/√3 > 7/20`:
`(21/40)(π/y)((y − √3/2)² + (x − 1/2)²) ≤ 2e^{p} + 2e^{−q₁} + 2e^{−q₂} − 6` with
`p = π(2/√3 − 1/y)`, `q₁ = π(x²/y + y − 2/√3)`, `q₂ = π((1 − x)²/y + y − 2/√3)`.
An inequality between three explicit exponentials and a quadratic, in two real variables, on a
compact set at positive distance from `ρ + 1`. The smallest ratio of the two sides is `1.457`, at
`τ = i`. Proved as `sixTermFar` in `TauTrack.Szpiro.MontgomeryBoxes` by a cover with 85 boxes,
with Taylor bounds for `exp` at the box corners (numerical witness:
`scripts/numerics/szpiro_montgomery_lattice.py`). -/
def SixTermFar : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 / 2 → √3 / 2 ≤ y → y < 131 / 100 → 1 ≤ x ^ 2 + y ^ 2 →
    7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3 →
    21 / 40 * (π / y) * ((y - √3 / 2) ^ 2 + (x - 1 / 2) ^ 2) ≤
      2 * Real.exp (π * (2 / √3 - 1 / y)) + 2 * Real.exp (-(π * (x ^ 2 / y + y - 2 / √3))) +
        2 * Real.exp (-(π * ((1 - x) ^ 2 / y + y - 2 / √3))) - 6

/-- **`SixTermFar` gives the six-term inequality**: near `ρ + 1` by `sixTerm_one_near`, then all
`t ≥ 1` by `sixTerm_of_one`. -/
theorem sixTermInequality_of_far (h : SixTermFar) : SixTermInequality := by
  intro x y t hx0 hx1 hy hy1 hn ht
  apply sixTerm_of_one ht
  rcases le_or_gt ((1 - x) ^ 2 / y + y - 2 / √3) (7 / 20) with hb | hb
  · exact sixTerm_one_near hx1 hy hb
  · exact h x y hx0 hx1 hy hy1 hn hb

/-- **Montgomery's theorem on the compact part from `SixTermFar`.** -/
theorem montgomeryCompact_of_sixTermFar (h : SixTermFar) : MontgomeryCompact :=
  montgomeryCompact_of_sixTerm (sixTermInequality_of_far h)

/-- Under `SixTermFar`: **Epstein minimality at `ρ`** (`s > 1`; Rankin, Cassels, Ennola,
Diananda). -/
theorem epsteinMinimalAtRho_of_sixTermFar (h : SixTermFar) : EpsteinMinimalAtRho :=
  epsteinMinimalAtRho_of_compact (montgomeryCompact_of_sixTermFar h)

end TauTrack.Szpiro
