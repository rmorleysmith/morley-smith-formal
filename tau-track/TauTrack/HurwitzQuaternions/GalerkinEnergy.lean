module

public import TauTrack.HurwitzQuaternions.LatticeShells
public import Mathlib
import Mathlib.Tactic

/-!
# Galerkin truncations on `T³`: the nonlinearity is energy-neutral (S73 F3)

S73-PLAN §2 (a) and §9.3, modelling only. A velocity field on `T³` with finitely many Fourier
modes `S ⊆ ℤ³` is `u(x) = ∑_{k ∈ S} û_k e^{ik·x}`, with `û_k ∈ ℂ³`. It is

* real: `û_{−k} = conj û_k`;
* divergence free: `k · û_k = 0`.

The Fourier coefficient of `(u·∇)u` at `k` is `B_k = ∑_p i (û_p · (k − p)) û_{k−p}` (`nonlin`).

* `pair_nonlin_eq_zero`: **`⟨B(u,u), u⟩ = ∑_{k ∈ S} B_k · conj û_k = 0`**. In Fourier variables this
  is a sum over triads `p + q + r = 0`; swapping `q ↔ r` (an involution of the index set,
  `Finset.sum_involution`) turns each term into `−` its partner because `û_p · (q + r) =
  −û_p · p = 0`.
* `leray`, `dot_leray`, `pair_leray_nonlin`: the Leray projection `P_k v = v − (k·v)/|k|² k` does
  not change the pairing with a divergence-free field, so the Galerkin nonlinearity `P_S B` is
  energy-neutral too.
* `hasDerivAt_energy`: **Leray's energy identity** for the Galerkin system
  `û_k' = −P_k B_k − ν|k|² û_k` (`k ∈ S`): `E' = −2ν ∑_{k ∈ S} |k|² |û_k|²`, `E = ∑ |û_k|²`.
  Reality and divergence-freeness along the flow are taken as part of a solution.

Classical source: J. Leray, Acta Math. 63 (1934); the triad form of energy conservation is standard
in turbulence theory (Kraichnan).
-/

@[expose] public section

open Finset Complex

namespace TauTrack.HurwitzQuaternions.GalerkinEnergy

/-- Wavevectors of `T³`. -/
abbrev Wave := LatticeShells.Wave

/-- Complex 3-vectors (Fourier coefficients of a velocity field). -/
abbrev Vec := Fin 3 → ℂ

/-- The bilinear dot product (no conjugation). -/
def dot (v w : Vec) : ℂ := ∑ i, v i * w i

/-- A wavevector as a complex vector. -/
def kc (k : Wave) : Vec := fun i => (k i : ℂ)

lemma dot_comm (v w : Vec) : dot v w = dot w v := by simp only [dot, mul_comm]

lemma dot_kc_add (v : Vec) (a b : Wave) : dot v (kc (a + b)) = dot v (kc a) + dot v (kc b) := by
  simp only [dot, kc, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]

lemma dot_kc_neg (v : Vec) (a : Wave) : dot v (kc (-a)) = -dot v (kc a) := by
  simp only [dot, kc, Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib]

lemma dot_zero_left (w : Vec) : dot 0 w = 0 := by simp [dot]

lemma dot_sum_mul (s : Finset Wave) (c : Wave → ℂ) (w : Wave → Vec) (v : Vec) :
    dot (fun i => ∑ p ∈ s, c p * w p i) v = ∑ p ∈ s, c p * dot (w p) v := by
  simp only [dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => by ring

lemma dot_sub_mul (w z v : Vec) (c : ℂ) :
    dot (fun i => w i - c * z i) v = dot w v - c * dot z v := by
  simp only [dot, sub_mul, sum_sub_distrib, Finset.mul_sum, mul_assoc]

lemma dot_kc_star (k : Wave) (v : Vec) : dot (kc k) (star v) = star (dot v (kc k)) := by
  simp only [dot, star_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [kc, mul_comm]

/-! ### Fields and the nonlinearity -/

/-- A Galerkin field on the modes `S`: supported in `S`, real, divergence free. -/
structure IsGalerkinField (S : Finset Wave) (u : Wave → Vec) : Prop where
  support : ∀ k ∉ S, u k = 0
  real : ∀ k, u (-k) = star (u k)
  divFree : ∀ k, dot (u k) (kc k) = 0

/-- The Fourier coefficient of `(u·∇)u` at `k`: `B_k = ∑_{p ∈ S} i (û_p · (k − p)) û_{k−p}`. -/
noncomputable def nonlin (S : Finset Wave) (u : Wave → Vec) (k : Wave) : Vec :=
  fun i => ∑ p ∈ S, I * dot (u p) (kc (k - p)) * u (k - p) i

/-- The `L²` pairing over the modes `S`: `⟨v, u⟩ = ∑_{k ∈ S} v_k · conj û_k`. -/
noncomputable def pair (S : Finset Wave) (v u : Wave → Vec) : ℂ :=
  ∑ k ∈ S, dot (v k) (star (u k))

/-- The triad term for `(k, p)`: modes `p`, `q = k − p`, `r = −k`, `p + q + r = 0`. -/
noncomputable def tri (u : Wave → Vec) (k p : Wave) : ℂ :=
  I * dot (u p) (kc (k - p)) * dot (u (k - p)) (u (-k))

variable {S : Finset Wave} {u : Wave → Vec}

lemma pair_nonlin_eq (hu : IsGalerkinField S u) :
    pair S (nonlin S u) u = ∑ k ∈ S, ∑ p ∈ S, tri u k p := by
  unfold pair
  refine sum_congr rfl fun k _ => ?_
  unfold nonlin
  rw [dot_sum_mul S (fun p => I * dot (u p) (kc (k - p))) (fun p => u (k - p)), ← hu.real]
  rfl

lemma tri_eq_zero (hu : IsGalerkinField S u) {k p : Wave} (h : p - k ∉ S) : tri u k p = 0 := by
  have : u (k - p) = 0 := by rw [← neg_sub p k, hu.real, hu.support _ h, star_zero]
  simp [tri, this, dot_zero_left]

/-- The swap `q ↔ r` sends a triad term to minus itself. -/
lemma tri_add_tri (hu : IsGalerkinField S u) (k p : Wave) : tri u k p + tri u (p - k) p = 0 := by
  have e1 : p - k - p = -k := by abel
  have e2 : -(p - k) = k - p := neg_sub p k
  have e3 : dot (u p) (kc (k - p)) + dot (u p) (kc (-k)) = 0 := by
    rw [← dot_kc_add, show k - p + -k = -p by abel, dot_kc_neg, hu.divFree p, neg_zero]
  simp only [tri, e1, e2]
  rw [dot_comm (u (-k)) (u (k - p))]
  linear_combination (I * dot (u (k - p)) (u (-k))) * e3

/-- The triad sum vanishes, by the involution `(k, p) ↦ (p − k, p)`. -/
theorem sum_tri_eq_zero (hu : IsGalerkinField S u) : ∑ k ∈ S, ∑ p ∈ S, tri u k p = 0 := by
  rw [← Finset.sum_product' (f := fun k p => tri u k p)]
  refine Finset.sum_involution (fun x _ => if x.2 - x.1 ∈ S then (x.2 - x.1, x.2) else x)
    ?_ ?_ ?_ ?_
  · rintro ⟨k, p⟩ _
    by_cases hm : p - k ∈ S
    · simp only [hm, ↓reduceIte]
      exact tri_add_tri hu k p
    · simp only [hm, ↓reduceIte, tri_eq_zero hu hm, add_zero]
  · rintro ⟨k, p⟩ _ hne heq
    dsimp only at hne
    by_cases hm : p - k ∈ S
    · simp only [hm, ↓reduceIte, Prod.mk.injEq, and_true] at heq
      have h2 := tri_add_tri hu k p
      rw [heq] at h2
      exact hne (by linear_combination h2 / 2)
    · exact hne (tri_eq_zero hu hm)
  · rintro ⟨k, p⟩ hx
    simp only [Finset.mem_product] at hx
    by_cases hm : p - k ∈ S
    · simp only [hm, ↓reduceIte, Finset.mem_product, true_and]
      exact hx.2
    · simp only [hm, ↓reduceIte, Finset.mem_product]
      exact hx
  · rintro ⟨k, p⟩ hx
    simp only [Finset.mem_product] at hx
    by_cases hm : p - k ∈ S
    · have : p - (p - k) = k := sub_sub_cancel p k
      simp only [hm, ↓reduceIte, this, hx.1]
    · simp only [hm, ↓reduceIte]

/-- **The nonlinearity is energy-neutral**: `⟨B(u,u), u⟩ = 0` for real divergence-free finite
Fourier sums. -/
theorem pair_nonlin_eq_zero (hu : IsGalerkinField S u) : pair S (nonlin S u) u = 0 := by
  rw [pair_nonlin_eq hu, sum_tri_eq_zero hu]

/-! ### The Leray projection -/

/-- The Leray projection at `k`: `P_k v = v − (k·v)/(k·k) k` (`P_0 = id`). -/
noncomputable def leray (k : Wave) (v : Vec) : Vec :=
  if k = 0 then v else fun i => v i - dot (kc k) v / dot (kc k) (kc k) * kc k i

lemma dot_leray {k : Wave} {v : Vec} (hk : dot v (kc k) = 0) (w : Vec) :
    dot (leray k w) (star v) = dot w (star v) := by
  unfold leray
  split_ifs with h0
  · rfl
  · rw [dot_sub_mul, dot_kc_star, hk, star_zero, mul_zero, sub_zero]

/-- The Galerkin nonlinearity `P_S B(u,u)` is energy-neutral. -/
theorem pair_leray_nonlin (hu : IsGalerkinField S u) :
    ∑ k ∈ S, dot (leray k (nonlin S u k)) (star (u k)) = 0 := by
  rw [sum_congr rfl fun k _ => dot_leray (hu.divFree k) (nonlin S u k)]
  exact pair_nonlin_eq_zero hu

/-! ### Leray's energy identity for the Galerkin system -/

/-- `|k|²`. -/
abbrev ksq := LatticeShells.ksq

/-- The Galerkin vector field `−P_k B_k − ν|k|² û_k`. -/
noncomputable def galerkinField (S : Finset Wave) (ν : ℝ) (u : Wave → Vec) (k : Wave) : Vec :=
  fun i => -leray k (nonlin S u k) i - ((ν * ksq k : ℝ) : ℂ) * u k i

/-- A solution of the Galerkin system on the modes `S`, real and divergence free at all times. -/
structure GalerkinSolution (S : Finset Wave) (ν : ℝ) (U : Wave → ℝ → Vec) : Prop where
  hasDerivAt : ∀ k ∈ S, ∀ i t,
    HasDerivAt (fun t => U k t i) (galerkinField S ν (fun k => U k t) k i) t
  field : ∀ t, IsGalerkinField S fun k => U k t

/-- The energy `∑_{k ∈ S} |û_k|²`. -/
noncomputable def energy (S : Finset Wave) (U : Wave → ℝ → Vec) (t : ℝ) : ℝ :=
  ∑ k ∈ S, ∑ i, ‖U k t i‖ ^ 2

lemma re_dot_star (v : Vec) : (dot v (star v)).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dot, re_sum, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.sq_norm]

/-- **Leray's energy identity** for Galerkin truncations: `E' = −2ν ∑_{k ∈ S} |k|² |û_k|²`. -/
theorem hasDerivAt_energy {ν : ℝ} {U : Wave → ℝ → Vec} (hs : GalerkinSolution S ν U) (t : ℝ) :
    HasDerivAt (energy S U) (-2 * ν * ∑ k ∈ S, ksq k * ∑ i, ‖U k t i‖ ^ 2) t := by
  have hd : HasDerivAt (energy S U)
      (∑ k ∈ S, ∑ i, 2 * inner ℝ (U k t i) (galerkinField S ν (fun k => U k t) k i)) t :=
    HasDerivAt.fun_sum fun k hk => HasDerivAt.fun_sum fun i _ => (hs.hasDerivAt k hk i t).norm_sq
  convert hd using 1
  have hu := hs.field t
  have h1 : ∀ k, ∑ i, 2 * inner ℝ (U k t i) (galerkinField S ν (fun k => U k t) k i) =
      2 * (dot (galerkinField S ν (fun k => U k t) k) (star (U k t))).re := by
    intro k
    simp only [Complex.inner, dot, re_sum, Finset.mul_sum, Pi.star_apply, Complex.star_def]
  have h2 : ∀ k, dot (galerkinField S ν (fun k => U k t) k) (star (U k t)) =
      -dot (leray k (nonlin S (fun k => U k t) k)) (star (U k t)) -
        ((ν * ksq k : ℝ) : ℂ) * dot (U k t) (star (U k t)) := by
    intro k
    simp only [galerkinField, dot, Finset.mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hA : ∑ k ∈ S, (dot (leray k (nonlin S (fun k => U k t) k)) (star (U k t))).re = 0 := by
    rw [← re_sum, pair_leray_nonlin hu, zero_re]
  have hk : ∀ k, ∑ i, 2 * inner ℝ (U k t i) (galerkinField S ν (fun k => U k t) k i) =
      -2 * (dot (leray k (nonlin S (fun k => U k t) k)) (star (U k t))).re -
        2 * ν * (ksq k * ∑ i, ‖U k t i‖ ^ 2) := by
    intro k
    rw [h1 k, h2 k, sub_re, neg_re, re_ofReal_mul, re_dot_star]
    ring
  rw [sum_congr rfl fun k _ => hk k, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA]
  ring

/-! ### A witness: the shear mode `u = (cos x₂, 0, 0)` -/

/-- The wavevector `e₂`. -/
def e₂ : Wave := ![0, 1, 0]

/-- The shear mode: `û_{±e₂} = (1/2, 0, 0)`. -/
noncomputable def shear (k : Wave) : Vec :=
  if k = e₂ ∨ k = -e₂ then ![1 / 2, 0, 0] else 0

lemma star_half : star (![1 / 2, 0, 0] : Vec) = ![1 / 2, 0, 0] := by
  funext i; fin_cases i <;> simp [Pi.star_apply]

theorem shear_isGalerkinField : IsGalerkinField {e₂, -e₂} shear where
  support k hk := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp [shear, hk]
  real k := by
    by_cases h : k = e₂ ∨ k = -e₂
    · have h' : -k = e₂ ∨ -k = -e₂ := by
        rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)
      simp only [shear, h, h', ↓reduceIte, star_half]
    · have h' : ¬(-k = e₂ ∨ -k = -e₂) := by
        rintro (h1 | h1)
        · exact h (Or.inr (by rw [← h1, neg_neg]))
        · exact h (Or.inl (neg_injective h1))
      simp only [shear, h, h', ↓reduceIte, star_zero]
  divFree k := by
    unfold shear
    split_ifs with h
    · rcases h with rfl | rfl <;> simp [dot, kc, e₂, Fin.sum_univ_three]
    · exact dot_zero_left _

end TauTrack.HurwitzQuaternions.GalerkinEnergy
