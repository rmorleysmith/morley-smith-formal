module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

/-!
# Periodic functions on `ℝ^d` as functions on the torus

Mathlib's Fourier theory in several variables is stated for functions on
`UnitAddTorus d = (ℝ/ℤ)^d`. This file passes from a function `G` on `ℝ^d` that is periodic under
`ℤ^d` to a function on the torus.

* `torusMk`: the covering map `ℝ^d → (ℝ/ℤ)^d`; it is a quotient map (`isQuotientMap_torusMk`).
* `torusLift G`: the function on the torus, with `torusLift G (torusMk x) = G x`
  (`torusLift_torusMk`), continuous when `G` is (`continuous_torusLift`).
* `mFourierCoeff_torusLift`: its Fourier coefficients are integrals over the unit box,
  `∫ e^{−2πi ⟨m, x⟩} G(x) dx`.
* `hasSum_mFourier_of_summable`: if the coefficients are summable then
  `G(x) = ∑_m c_m e^{2πi ⟨m, x⟩}`.
* `mFourierCoeff_torusLift_add`: translating `G` by `b` multiplies the coefficient at `m` by
  `e^{2πi ⟨m, b⟩}` (invariance of Haar measure on the torus).
* `mFourierCoeff_torusLift_eq_of_hasSum`: if `G(x) = ∑_m c_m e^{2πi ⟨m, x⟩}` with `∑ ‖c_m‖`
  finite, then the `c_m` are the Fourier coefficients.

Batch S4, stage B.1 (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open scoped Real
open Complex MeasureTheory

/-- The measure on `ℝ / ℤ` of total mass 1, as in Mathlib's file on Fourier series on the torus. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace TauTrack

variable {d : Type*} [Fintype d]

set_option linter.unusedSectionVars false

/-- The covering map `ℝ^d → (ℝ/ℤ)^d`. -/
def torusMk (x : d → ℝ) : UnitAddTorus d := fun i => (x i : AddCircle (1 : ℝ))

theorem torusMk_eq_piMap :
    (torusMk : (d → ℝ) → UnitAddTorus d) =
      Pi.map fun _ : d => ((↑) : ℝ → AddCircle (1 : ℝ)) := rfl

theorem continuous_torusMk : Continuous (torusMk : (d → ℝ) → UnitAddTorus d) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem surjective_torusMk : Function.Surjective (torusMk : (d → ℝ) → UnitAddTorus d) := by
  rw [torusMk_eq_piMap]
  exact Function.Surjective.piMap fun _ => QuotientAddGroup.mk_surjective

theorem isOpenMap_torusMk : IsOpenMap (torusMk : (d → ℝ) → UnitAddTorus d) := by
  rw [torusMk_eq_piMap]
  exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem isQuotientMap_torusMk :
    Topology.IsQuotientMap (torusMk : (d → ℝ) → UnitAddTorus d) :=
  isOpenMap_torusMk.isQuotientMap continuous_torusMk surjective_torusMk

/-- Two points with the same image on the torus differ by an integer vector. -/
theorem exists_int_of_torusMk_eq {x y : d → ℝ} (h : torusMk x = torusMk y) :
    ∃ m : d → ℤ, y = x + fun i => (m i : ℝ) := by
  have hi : ∀ i, ∃ m : ℤ, (m : ℝ) = y i - x i := by
    intro i
    have h1 : ((y i - x i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact (congrFun h i).symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    exact ⟨m, by simpa using hm⟩
  choose m hm using hi
  refine ⟨m, funext fun i => ?_⟩
  rw [Pi.add_apply, hm i]
  ring

/-- The function on the torus defined by a function on `ℝ^d`. It is only meaningful when `G` is
periodic. -/
noncomputable def torusLift (G : (d → ℝ) → ℂ) (t : UnitAddTorus d) : ℂ :=
  G (Function.surjInv surjective_torusMk t)

theorem torusLift_torusMk {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (x : d → ℝ) :
    torusLift G (torusMk x) = G x := by
  have h := Function.surjInv_eq surjective_torusMk (torusMk x)
  obtain ⟨m, hm⟩ := exists_int_of_torusMk_eq h
  exact (hG _ m).symm.trans (congrArg G hm.symm)

theorem continuous_torusLift {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (hc : Continuous G) :
    Continuous (torusLift G) := by
  rw [isQuotientMap_torusMk.continuous_iff]
  have h : torusLift G ∘ torusMk = G := funext fun x => torusLift_torusMk hG x
  rw [h]
  exact hc

/-- The character `e^{2πi ⟨m, x⟩}` on the torus, at the image of `x`. -/
theorem mFourier_torusMk (m : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier m (torusMk x) = Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * x i) := by
  rw [Finset.mul_sum, Complex.exp_sum]
  change ∏ i, fourier (m i) ((x i : ℝ) : AddCircle (1 : ℝ)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- **The Fourier coefficients of a periodic function are integrals over the unit box.** -/
theorem mFourierCoeff_torusLift {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (m : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift G) m =
      ∫ x in {x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
        Complex.exp (-(2 * π * I * ∑ i, (m i : ℂ) * x i)) * G x := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral (torusLift G) m 0]
  simp only [Pi.zero_apply, zero_add]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change UnitAddTorus.mFourier (-m) (torusMk x) • torusLift G (torusMk x) = _
  rw [mFourier_torusMk, torusLift_torusMk hG, smul_eq_mul]
  congr 2
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **If the Fourier coefficients of a continuous periodic function are summable, its Fourier
series converges to it at every point.** -/
theorem hasSum_mFourier_of_summable {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (hc : Continuous G)
    (hs : Summable (UnitAddTorus.mFourierCoeff (torusLift G))) (x : d → ℝ) :
    HasSum (fun m : d → ℤ => UnitAddTorus.mFourierCoeff (torusLift G) m *
      Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * x i)) (G x) := by
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := ⟨torusLift G, continuous_torusLift hG hc⟩) hs (torusMk x)
  simp only [ContinuousMap.coe_mk, smul_eq_mul, mFourier_torusMk, torusLift_torusMk hG] at h
  exact h

/-! ## Translations -/

theorem torusMk_add (x y : d → ℝ) : torusMk (x + y) = torusMk x + torusMk y := rfl

theorem torusLift_add {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (b : d → ℝ)
    (t : UnitAddTorus d) :
    torusLift (fun x => G (x + b)) t = torusLift G (t + torusMk b) := by
  obtain ⟨x, rfl⟩ := surjective_torusMk t
  have hG' : ∀ (x : d → ℝ) (m : d → ℤ),
      (fun x => G (x + b)) (x + fun i => (m i : ℝ)) = (fun x => G (x + b)) x := by
    intro x m
    change G (x + (fun i => (m i : ℝ)) + b) = G (x + b)
    rw [add_right_comm]
    exact hG _ m
  rw [torusLift_torusMk hG', ← torusMk_add, torusLift_torusMk hG]

theorem mFourier_add_point (m : d → ℤ) (s t : UnitAddTorus d) :
    UnitAddTorus.mFourier m (s + t) = UnitAddTorus.mFourier m s * UnitAddTorus.mFourier m t := by
  change ∏ i, fourier (m i) (s i + t i) = (∏ i, fourier (m i) (s i)) * ∏ i, fourier (m i) (t i)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- **Translating a periodic function by `b` multiplies its Fourier coefficient at `m` by
`e^{2πi ⟨m, b⟩}`.** -/
theorem mFourierCoeff_torusLift_add {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (b : d → ℝ)
    (m : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift fun x => G (x + b)) m =
      Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * b i) *
        UnitAddTorus.mFourierCoeff (torusLift G) m := by
  unfold UnitAddTorus.mFourierCoeff
  have h1 : ∀ t : UnitAddTorus d,
      UnitAddTorus.mFourier (-m) t • torusLift (fun x => G (x + b)) t =
        Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * b i) *
          (fun s => UnitAddTorus.mFourier (-m) s • torusLift G s) (t + torusMk b) := by
    intro t
    have h2 : UnitAddTorus.mFourier m (torusMk b) * UnitAddTorus.mFourier (-m) (torusMk b) = 1 := by
      rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero]
      rfl
    rw [torusLift_add hG, ← mFourier_torusMk]
    simp only [smul_eq_mul]
    rw [mFourier_add_point]
    linear_combination (-(UnitAddTorus.mFourier (-m) t * torusLift G (t + torusMk b))) * h2
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self
    (fun s : UnitAddTorus d => UnitAddTorus.mFourier (-m) s • torusLift G s) (torusMk b)

/-! ## Bounds -/

/-- A Fourier coefficient is bounded by the supremum of the function. -/
theorem norm_mFourierCoeff_torusLift_le {G : (d → ℝ) → ℂ} {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B)
    (m : d → ℤ) : ‖UnitAddTorus.mFourierCoeff (torusLift G) m‖ ≤ B := by
  unfold UnitAddTorus.mFourierCoeff
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
    (f := fun t => UnitAddTorus.mFourier (-m) t • torusLift G t) (C := B)
    (Filter.Eventually.of_forall fun t => by
      rw [norm_smul]
      have h1 : ‖UnitAddTorus.mFourier (-m) t‖ ≤ 1 :=
        (ContinuousMap.norm_coe_le_norm _ t).trans_eq UnitAddTorus.mFourier_norm
      calc ‖UnitAddTorus.mFourier (-m) t‖ * ‖torusLift G t‖ ≤ 1 * B :=
            mul_le_mul h1 (hB _) (norm_nonneg _) zero_le_one
        _ = B := one_mul B)
  simpa using h

/-- A continuous periodic function is bounded. -/
theorem exists_bound_of_periodic {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (hc : Continuous G) :
    ∃ B : ℝ, ∀ x, ‖G x‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusLift hG hc).continuousOn
  refine ⟨B, fun x => ?_⟩
  have := hB (torusMk x) (Set.mem_univ _)
  rwa [torusLift_torusMk hG] at this

/-! ## Uniqueness of the coefficients -/

/-- **An absolutely convergent Fourier series determines its coefficients.** -/
theorem mFourierCoeff_eq_of_hasSum {f : C(UnitAddTorus d, ℂ)} {c : (d → ℤ) → ℂ}
    (hc : Summable fun m => ‖c m‖)
    (h : ∀ t, HasSum (fun m => c m • UnitAddTorus.mFourier m t) (f t)) (m₀ : d → ℤ) :
    UnitAddTorus.mFourierCoeff f m₀ = c m₀ := by
  classical
  have hsum : Summable fun m => c m • UnitAddTorus.mFourier (d := d) m := by
    refine Summable.of_norm ?_
    simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using hc
  have hg : HasSum (fun m => c m • UnitAddTorus.mFourier (d := d) m) f := by
    have h1 := hsum.hasSum
    have : (∑' m, c m • UnitAddTorus.mFourier (d := d) m) = f := by
      ext t
      have h2 := (ContinuousMap.evalCLM ℂ t).hasSum h1
      simp only [map_smul] at h2
      exact h2.unique (h t)
    rwa [this] at h1
  have hL := (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ).hasSum hg
  simp only [map_smul] at hL
  have hin := (innerSL ℂ (UnitAddTorus.mFourierLp (d := d) 2 m₀)).hasSum hL
  simp only [innerSL_apply_apply, inner_smul_right] at hin
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d)) m₀
  have hin' : HasSum (fun m => c m * if m₀ = m then (1 : ℂ) else 0)
      (inner ℂ (UnitAddTorus.mFourierLp (d := d) 2 m₀) (ContinuousMap.toLp 2 volume ℂ f)) := by
    convert hin using 2 with m
    rw [← horth m]
  have hval : inner ℂ (UnitAddTorus.mFourierLp (d := d) 2 m₀) (ContinuousMap.toLp 2 volume ℂ f) =
      UnitAddTorus.mFourierCoeff f m₀ := by
    rw [← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr,
      HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis]
  rw [hval] at hin'
  have hsingle : HasSum (fun m => c m * if m₀ = m then (1 : ℂ) else 0) (c m₀) := by
    convert hasSum_ite_eq m₀ (c m₀) using 2 with m
    by_cases hm : m = m₀
    · simp [hm]
    · simp [hm, Ne.symm hm]
  exact hin'.unique hsingle

/-- The same for a periodic function on `ℝ^d`: if `G(x) = ∑_m c_m e^{2πi ⟨m, x⟩}` with
`∑ |c_m| < ∞`, then the `c_m` are the Fourier coefficients of `G`. -/
theorem mFourierCoeff_torusLift_eq_of_hasSum {G : (d → ℝ) → ℂ}
    (hG : ∀ (x : d → ℝ) (m : d → ℤ), G (x + fun i => (m i : ℝ)) = G x) (hcont : Continuous G)
    {c : (d → ℤ) → ℂ} (hc : Summable fun m => ‖c m‖)
    (h : ∀ x, HasSum (fun m => c m * Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * x i)) (G x))
    (m₀ : d → ℤ) : UnitAddTorus.mFourierCoeff (torusLift G) m₀ = c m₀ := by
  refine mFourierCoeff_eq_of_hasSum (f := ⟨torusLift G, continuous_torusLift hG hcont⟩) hc
    (fun t => ?_) m₀
  obtain ⟨x, rfl⟩ := surjective_torusMk t
  simpa only [ContinuousMap.coe_mk, smul_eq_mul, mFourier_torusMk, torusLift_torusMk hG] using h x

/-- **Uniqueness of an expansion `∑_c α_c e^{πi c τ'}` on a horizontal line** `Im τ' = t`: two
absolutely convergent expansions of the same function have the same coefficients. -/
theorem eq_of_hasSum_cexp_int {α β : ℤ → ℂ} {g : ℝ → ℂ} (t : ℝ)
    (hαs : Summable fun c : ℤ => ‖α c * Complex.exp (π * I * (c * (t * I)))‖)
    (hβs : Summable fun c : ℤ => ‖β c * Complex.exp (π * I * (c * (t * I)))‖)
    (hα : ∀ x : ℝ, HasSum (fun c : ℤ => α c * Complex.exp (π * I * (c * (x + t * I)))) (g x))
    (hβ : ∀ x : ℝ, HasSum (fun c : ℤ => β c * Complex.exp (π * I * (c * (x + t * I)))) (g x))
    (c : ℤ) : α c = β c := by
  let δ : ℤ → ℂ := fun c => (α c - β c) * Complex.exp (π * I * (c * (t * I)))
  let e : (Unit → ℤ) ≃ ℤ := Equiv.funUnique Unit ℤ
  have he : ∀ m : Unit → ℤ, e m = m () := fun _ => rfl
  have hδs : Summable fun m : Unit → ℤ => ‖δ (e m)‖ := by
    refine (e.summable_iff (f := fun c => ‖δ c‖)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_) (hαs.add hβs)
    simp only [δ]
    rw [sub_mul]
    exact norm_sub_le _ _
  have hδ : ∀ y : Unit → ℝ, HasSum (fun m : Unit → ℤ =>
      δ (e m) * Complex.exp (2 * π * I * ∑ i, (m i : ℂ) * y i)) ((fun _ => 0 : (Unit → ℝ) → ℂ) y) := by
    intro y
    have h := (hα (2 * y ())).sub (hβ (2 * y ()))
    rw [sub_self] at h
    have h' : HasSum (fun c : ℤ => δ c * Complex.exp (2 * π * I * ((c : ℂ) * y ()))) 0 := by
      convert h using 1
      funext c
      simp only [δ]
      rw [← sub_mul, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have h'' := (e.hasSum_iff).mpr h'
    convert h'' using 1
    funext m
    simp only [Function.comp_apply, he, Finset.univ_unique, Finset.sum_singleton]
  have k1 := mFourierCoeff_torusLift_eq_of_hasSum (G := fun _ : Unit → ℝ => (0 : ℂ))
    (fun _ _ => rfl) continuous_const hδs hδ (e.symm c)
  have k2 := mFourierCoeff_torusLift_eq_of_hasSum (G := fun _ : Unit → ℝ => (0 : ℂ))
    (c := fun _ => 0) (fun _ _ => rfl) continuous_const (by simp)
    (fun y => by simp) (e.symm c)
  have h0 : δ c = 0 := by
    have := k1.symm.trans k2
    simpa using this
  have h1 : α c - β c = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
  exact sub_eq_zero.mp h1

end TauTrack
