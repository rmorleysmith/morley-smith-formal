module

public import TauTrack.HurwitzQuaternions.LatticeShells
public import TauTrack.Siegel.HalfIntegralLaw
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic

/-!
# The heat trace of `T³` is `θ³` (S73 §10, L1)

The Fourier modes of `T³ = ℝ³/2πℤ³` are the points `k` of the lattice `ℤ³`. They are orthogonal
(Parseval), and the Laplacian acts diagonally with eigenvalue `−|k|²`. So the linear part of
Navier–Stokes, the heat flow `û_k(τ) = e^{−ν|k|²τ} û_k(0)`, is lattice theory, and its trace is a
theta series:

* `hasSum_theta`: `∑_{n ∈ ℤ} e^{−πtn²} = θ(it)`, for Mathlib's `jacobiTheta`.
* `hasSum_theta3`: **`∑_{k ∈ ℤ³} e^{−πt|k|²} = θ(it)³`**. The Gaussian factors over the three
  coordinates: the trace of the heat flow on `T³` is the cube of the trace on the circle.
* `hasSum_heatTrace`: `∑_{k ∈ ℤ³} e^{−ν|k|²τ} = θ(iντ/π)³`.
* `theta3_inv`: **`Θ(1/x) = x^{3/2} Θ(x)`** for `Θ(t) = θ(it)³`. This is Mathlib's
  `jacobiTheta_S_smul` (Poisson summation) cubed: weight `3/2` under `t ↦ 1/t`, and `ℤ³` is its
  own dual.
* `tendsto_rpow_mul_theta3`: **`t^{3/2} Θ(t) → 1` as `t → 0⁺`**. In the heat variables,
  `∑_k e^{−ν|k|²τ} ~ (π/ντ)^{3/2} = vol(T³)/(4πντ)^{3/2}`: Weyl's law for `T³`, read off from
  the inversion. Short times see the volume; long times see the lattice (`Θ(t) → 1`).
* `halfIntegralLaw_thetaCube`: `θ(z)³` (`θ(z) = ∑ q^{n²}`, `q = e^{2πiz}`) has weight `3/2` on
  `Γ₀(4)` with trivial character, from the corpus's theta monoid (`Siegel/HalfIntegralLaw`).
  The heat variable is `z = it/2`.

Classical: Jacobi (1829) for `θ` and its inversion; Weyl (1911) for the eigenvalue asymptotics,
whose heat-trace form on flat tori is Poisson summation. The weight-`3/2` law is the setting of
S76's open item on odd rank and `Mp₂(ℤ)` (main session, `TauTrack/Braiding/`).
-/

@[expose] public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace TauTrack.HurwitzQuaternions.LatticeHeat

open LatticeShells

/-- **The theta series of `ℤ³` on the imaginary axis**: `Θ(t) = θ(it)³`. -/
noncomputable def theta3 (t : ℝ) : ℂ := jacobiTheta (I * t) ^ 3

theorem im_I_mul {t : ℝ} (ht : 0 < t) : 0 < (I * (t : ℂ)).im := by simpa using ht

/-- **`∑_{n ∈ ℤ} e^{−πtn²} = θ(it)`.** -/
theorem hasSum_theta {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => ((Real.exp (-π * t * n ^ 2) : ℝ) : ℂ)) (jacobiTheta (I * t)) := by
  have h := hasSum_jacobiTheta₂_term 0 (im_I_mul ht)
  rw [← jacobiTheta_eq_jacobiTheta₂] at h
  convert h using 1
  funext n
  rw [jacobiTheta₂_term, ofReal_exp]
  congr 1
  push_cast
  linear_combination (-(π : ℂ) * n ^ 2 * t) * I_sq

theorem summable_norm_theta {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖((Real.exp (-π * t * n ^ 2) : ℝ) : ℂ)‖ := by
  simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Complex.summable_ofReal.mp (hasSum_theta ht).summable

/-- `ℤ³` as `(ℤ × ℤ) × ℤ`. -/
def waveEquiv : Wave ≃ (ℤ × ℤ) × ℤ where
  toFun k := ((k 0, k 1), k 2)
  invFun x := ![x.1.1, x.1.2, x.2]
  left_inv k := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

theorem ksq_eq (k : Wave) : ksq k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by
  simp [ksq, Fin.sum_univ_three]

theorem exp_ksq (t : ℝ) (k : Wave) :
    ((Real.exp (-π * t * ksq k) : ℝ) : ℂ) =
      ((Real.exp (-π * t * (k 0 : ℝ) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-π * t * (k 1 : ℝ) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-π * t * (k 2 : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add, ksq_eq]
  congr 2
  ring

/-- A sum over `ℤ` with summable norms, cubed, is the sum over `ℤ³` of the products. -/
theorem hasSum_cube {g : ℤ → ℂ} {a : ℂ} (hg : HasSum g a) (hgn : Summable fun n => ‖g n‖) :
    HasSum (fun k : Wave => g (k 0) * g (k 1) * g (k 2)) (a ^ 3) := by
  have h2 : HasSum (fun x : ℤ × ℤ => g x.1 * g x.2) (a * a) :=
    hg.mul hg (summable_mul_of_summable_norm hgn hgn)
  have h2n : Summable fun x : ℤ × ℤ => ‖g x.1 * g x.2‖ := Summable.mul_norm hgn hgn
  have h3 : HasSum (fun x : (ℤ × ℤ) × ℤ => g x.1.1 * g x.1.2 * g x.2) (a * a * a) :=
    h2.mul hg (summable_mul_of_summable_norm (f := fun x : ℤ × ℤ => g x.1 * g x.2) h2n hgn)
  rw [pow_three']
  exact (Equiv.hasSum_iff waveEquiv).mpr h3

/-- **`∑_{k ∈ ℤ³} e^{−πt|k|²} = θ(it)³`.** -/
theorem hasSum_theta3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : Wave => ((Real.exp (-π * t * ksq k) : ℝ) : ℂ)) (theta3 t) := by
  have h := hasSum_cube (hasSum_theta ht) (summable_norm_theta ht)
  have e : (fun k : Wave => ((Real.exp (-π * t * ksq k) : ℝ) : ℂ)) =
      fun k : Wave => ((Real.exp (-π * t * ((k 0 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-π * t * ((k 1 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-π * t * ((k 2 : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) := funext (exp_ksq t)
  rw [e, theta3]
  exact h

/-- **The heat trace**: `∑_{k ∈ ℤ³} e^{−ν|k|²τ} = θ(iντ/π)³`. -/
theorem hasSum_heatTrace {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    HasSum (fun k : Wave => ((Real.exp (-ν * τ * ksq k) : ℝ) : ℂ)) (theta3 (ν * τ / π)) := by
  convert hasSum_theta3 (div_pos (mul_pos hν hτ) Real.pi_pos) using 3 with k
  field_simp

/-- **`∑_{n ≥ 0} r₃(n) e^{−πtn} = θ(it)³`.** -/
theorem hasSum_r3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (r3 n : ℂ) * ((Real.exp (-π * t * n) : ℝ) : ℂ)) (theta3 t) := by
  refine hasSum_shells (φ := fun n => ((Real.exp (-π * t * n) : ℝ) : ℂ)) ?_
  convert hasSum_theta3 ht using 3 with k
  rw [ksq_eq_normSq]

/-! ### Inversion: weight `3/2` -/

/-- **`θ(i/x) = x^{1/2} θ(ix)`**, Mathlib's `jacobiTheta_S_smul` on the imaginary axis. -/
theorem jacobiTheta_I_inv {x : ℝ} (hx : 0 < x) :
    jacobiTheta (I * ((1 / x : ℝ) : ℂ)) = ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * jacobiTheta (I * x) := by
  have hτ := im_I_mul hx
  have h := jacobiTheta_S_smul ⟨I * x, hτ⟩
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have e1 : ((ModularGroup.S • (⟨I * x, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
      I * ((1 / x : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  have e2 : -I * ((⟨I * x, hτ⟩ : UpperHalfPlane) : ℂ) = x := by
    rw [UpperHalfPlane.coe_mk]
    linear_combination (-(x : ℂ)) * I_sq
  rw [e1, e2] at h
  rw [h, ofReal_cpow hx.le]
  push_cast
  rfl

/-- **`Θ(1/x) = x^{3/2} Θ(x)`**: the inversion of the theta series of `ℤ³`. -/
theorem theta3_inv {x : ℝ} (hx : 0 < x) :
    theta3 (1 / x) = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * theta3 x := by
  rw [theta3, theta3, jacobiTheta_I_inv hx, mul_pow, ← ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hx.le]
  norm_num

/-- `θ(iu) → 1` as `u → ∞`. -/
theorem tendsto_jacobiTheta_I_mul :
    Tendsto (fun u : ℝ => jacobiTheta (I * u)) atTop (𝓝 1) := by
  have hIm : Tendsto (fun u : ℝ => I * (u : ℂ)) atTop (comap im atTop) := by
    rw [tendsto_comap_iff]
    refine tendsto_id.congr' ?_
    filter_upwards with u
    simp
  have hO := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto hIm
  have hexp : Tendsto (fun u : ℝ => Real.exp (-π * (I * (u : ℂ)).im)) atTop (𝓝 0) := by
    have e : (fun u : ℝ => Real.exp (-π * (I * (u : ℂ)).im)) = fun u => Real.exp (-(π * u)) := by
      funext u
      simp
    rw [e]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have := hO.trans_tendsto hexp
  simpa using this.add_const 1

/-- **Weyl's law for `T³`**: `t^{3/2} Θ(t) → 1` as `t → 0⁺`. -/
theorem tendsto_rpow_mul_theta3 :
    Tendsto (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * theta3 t) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => theta3 (1 / t)) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_jacobiTheta_I_mul.pow 3).comp tendsto_inv_nhdsGT_zero
    simpa [theta3, Function.comp_def, one_div] using h
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact theta3_inv ht

/-! ### The weight-`3/2` law on `Γ₀(4)` -/

open TauTrack.Siegel.PlusSpace in
/-- **`θ(z)³` has weight `3/2` on `Γ₀(4)` with trivial character** (`θ(z) = jacobiTheta (2z)`). -/
theorem halfIntegralLaw_thetaCube :
    HalfIntegralLaw 4 3 1 (thetaScaled 1 * thetaScaled 1 * thetaScaled 1) := by
  have h1 := (halfIntegralLaw_thetaScaled 1).of_dvd (L' := 4) (by norm_num)
  refine (((h1.mul h1).mul h1).of_exp_eq (by norm_num)).congr_char fun γ _ ↦ ?_
  simp [TauCeti.kroneckerSym_one_left]

end TauTrack.HurwitzQuaternions.LatticeHeat
