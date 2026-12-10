module

public import TauTrack.SiegelEisenstein.LagrangianNonSplit

/-!
# The corrected `τ²` coefficient of the weight-`k` Siegel Eisenstein series, summed

`SiegelEisenstein/LagrangianNonSplit.lean` computed, one Lagrangian at a time, the Taylor coefficients in the
off-diagonal period `τ` of `det(CZ + D)^{−k}`. Here the terms are summed.

* `pc`, `qa`, …, `qx`, `Lfun`: the Plücker coordinates of an index vector and the pairing
  `⟨p, π(z, τ, w)⟩ = a(zw − τ²) + bz + cw + d − 2xτ`; `Lfun_plucker`: it is `det(CZ + D)`.
* `holPl k z τ w = Σ_p ⟨p, π⟩^{−k}`: **the holomorphic genus-two Siegel Eisenstein series of weight
  `k` as a sum over Plücker points** (each coset of `P(ℤ)\Sp(4, ℤ)` gives a point up to sign).
* `exists_lower_Lfun`, `norm_Lfun_sub_le`, `exists_polydisc_bound`: `|⟨p, π⟩| ≥ C‖p‖` uniformly on
  a polydisc about `(z, 0, w)` (the base bound from the positive Plücker form of
  `SiegelEisenstein/LagrangianEpstein.lean`, then a perturbation).
* `norm_deriv_le_of_ball`, `hasSum_deriv_deriv`, `hasSum_deriv_mixed`: termwise second and mixed
  derivatives of a series of holomorphic functions under a summable bound (Cauchy's estimate and
  Mathlib's `Complex.hasSum_deriv_of_summable_norm`).
* `hasSum_heat`: **for `k > 6`,
  `½ ∂_τ² E_k − (1/k) ∂_z ∂_w E_k = (k + 1)(2k − 1) Σ_p x(p)² ⟨p, π(diag(z, w))⟩^{−k−2}` at `τ = 0`**,
  the series converging. Only non-split Lagrangians contribute, each weighted by `x²`, the degree of
  its Hecke correspondence.

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* `k > 6` comes from the sup-norm lattice sum over `ℤ⁶`; the true range is `k > 3`. Moderate (sum
  over the 5-dimensional cone instead).
* Not shown: that the corrected coefficient is a cusp form of weight `k + 2` in `z` and in `w`
  (modularity of each side; vanishing at the cusps). Moderate.
-/

@[expose] public section

open Filter Topology Metric

namespace TauTrack.Siegel

/-- **Cauchy's estimate on a smaller ball**: `‖f‖ ≤ C` on `ball t₀ R` gives `‖f′‖ ≤ 4C/R` on
`ball t₀ (R/2)`. -/
theorem norm_deriv_le_of_ball {f : ℂ → ℂ} {t₀ : ℂ} {R C : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball t₀ R)) (hb : ∀ t ∈ ball t₀ R, ‖f t‖ ≤ C) {t : ℂ}
    (ht : t ∈ ball t₀ (R / 2)) : ‖deriv f t‖ ≤ 4 * C / R := by
  have hsub : closedBall t (R / 4) ⊆ ball t₀ R := by
    intro u hu
    rw [mem_closedBall] at hu; rw [mem_ball] at ht ⊢
    linarith [dist_triangle u t t₀]
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := t) (R := R / 4) (C := C)
    (by positivity) (hf.diffContOnCl_ball hsub) fun u hu ↦
      hb u (hsub (sphere_subset_closedBall hu))
  calc ‖deriv f t‖ ≤ C / (R / 4) := this
    _ = 4 * C / R := by field_simp

/-- **Termwise second derivative**: if `‖F i‖ ≤ u i` on `ball t₀ R` with `Σ u i < ∞`, then
`(Σ F i)'' (t₀) = Σ (F i)''(t₀)`. -/
theorem hasSum_deriv_deriv {ι : Type*} {F : ι → ℂ → ℂ} {u : ι → ℝ} (hu : Summable u) {t₀ : ℂ}
    {R : ℝ} (hR : 0 < R) (hf : ∀ i, DifferentiableOn ℂ (F i) (ball t₀ R))
    (hb : ∀ i, ∀ t ∈ ball t₀ R, ‖F i t‖ ≤ u i) :
    HasSum (fun i ↦ deriv (deriv (F i)) t₀) (deriv (deriv (fun t ↦ ∑' i, F i t)) t₀) := by
  have h1 : ∀ t ∈ ball t₀ R, deriv (fun t ↦ ∑' i, F i t) t = ∑' i, deriv (F i) t := fun t ht ↦
    (Complex.hasSum_deriv_of_summable_norm hu hf isOpen_ball hb ht).tsum_eq.symm
  have hev : deriv (fun t ↦ ∑' i, F i t) =ᶠ[𝓝 t₀] fun t ↦ ∑' i, deriv (F i) t :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) h1
  rw [hev.deriv_eq]
  refine Complex.hasSum_deriv_of_summable_norm (U := ball t₀ (R / 2)) (hu.mul_left (4 / R))
    (fun i ↦ ((hf i).deriv isOpen_ball).mono (ball_subset_ball (by linarith))) isOpen_ball
    (fun i t ht ↦ ?_) (mem_ball_self (by linarith))
  have := norm_deriv_le_of_ball hR (hf i) (hb i) ht
  calc ‖deriv (F i) t‖ ≤ 4 * u i / R := this
    _ = 4 / R * u i := by ring

/-- **Termwise mixed derivative**: if `‖F i z' w'‖ ≤ u i` on `ball z R × ball w R`, each `F i z'`
is holomorphic on `ball w R`, and `z' ↦ ∂_w F i z' w` is holomorphic on `ball z R`, then
`∂_z ∂_w Σ F i = Σ ∂_z ∂_w F i` at `(z, w)`. -/
theorem hasSum_deriv_mixed {ι : Type*} {F : ι → ℂ → ℂ → ℂ} {u : ι → ℝ} (hu : Summable u)
    {z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ i, ∀ z' ∈ ball z R, DifferentiableOn ℂ (F i z') (ball w R))
    (hH : ∀ i, DifferentiableOn ℂ (fun z' ↦ deriv (F i z') w) (ball z R))
    (hb : ∀ i, ∀ z' ∈ ball z R, ∀ w' ∈ ball w R, ‖F i z' w'‖ ≤ u i) :
    HasSum (fun i ↦ deriv (fun z' ↦ deriv (F i z') w) z)
      (deriv (fun z' ↦ deriv (fun w' ↦ ∑' i, F i z' w') w) z) := by
  have h1 : ∀ z' ∈ ball z R, deriv (fun w' ↦ ∑' i, F i z' w') w = ∑' i, deriv (F i z') w :=
    fun z' hz' ↦ (Complex.hasSum_deriv_of_summable_norm hu (fun i ↦ hf i z' hz') isOpen_ball
      (fun i w' hw' ↦ hb i z' hz' w' hw') (mem_ball_self hR)).tsum_eq.symm
  have hev : (fun z' ↦ deriv (fun w' ↦ ∑' i, F i z' w') w) =ᶠ[𝓝 z]
      fun z' ↦ ∑' i, deriv (F i z') w :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) h1
  rw [hev.deriv_eq]
  refine Complex.hasSum_deriv_of_summable_norm (U := ball z R) (hu.mul_left (4 / R)) hH isOpen_ball
    (fun i z' hz' ↦ ?_) (mem_ball_self hR)
  have := norm_deriv_le_of_ball hR (hf i z' hz') (hb i z' hz') (mem_ball_self (by linarith))
  calc ‖deriv (F i z') w‖ ≤ 4 * u i / R := this
    _ = 4 / R * u i := by ring


/-! ## Plücker coordinates of an index vector and the weight-`k` sum -/

open Matrix UpperHalfPlane DegreeOne

/-- The coordinate `p_{ij}` of a vector indexed by 2-subsets of `Fin 4`. -/
def pc (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (i j : Fin 4) (h : i ≠ j) : ℤ :=
  p ⟨{i, j}, Finset.card_pair h⟩

/-- `a = p₀₁`. -/ def qa (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : ℤ := pc p 0 1 (by decide)
/-- `b = p₀₃`. -/ def qb (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : ℤ := pc p 0 3 (by decide)
/-- `c = −p₁₂`. -/ def qc (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : ℤ := -pc p 1 2 (by decide)
/-- `d = p₂₃`. -/ def qd (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : ℤ := pc p 2 3 (by decide)
/-- `x = p₀₂`. -/ def qx (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) : ℤ := pc p 0 2 (by decide)

/-- The pairing `⟨p, π(z, τ, w)⟩ = a(zw − τ²) + bz + cw + d − 2xτ`. -/
def Lfun (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (z τ w : ℂ) : ℂ :=
  (qa p : ℂ) * (z * w - τ ^ 2) + qb p * z + qc p * w + qd p - 2 * qx p * τ

theorem Lfun_plucker (γ : symplecticGroup (Fin 2) ℤ) (z τ w : ℂ) :
    Lfun (plucker γ.1) z τ w = j (ofInt γ).1 !![z, τ; τ, w] := by
  rw [j_coupled']; rfl

theorem rel_of_mem {p} (hp : p ∈ pluckerSet 2) : qa p * qd p - qb p * qc p = -qx p ^ 2 := by
  obtain ⟨γ, rfl⟩ := hp; exact plA_mul_plD_sub γ

theorem castv_ne_zero {p} (hp : p ∈ pluckerSet 2) (Z : SiegelUpperHalfSpace (Fin 2)) :
    0 < ‖castv p‖ := by
  have hq := pluckerQ_pos Z hp
  rcases (norm_nonneg (castv p)).lt_or_eq with h | h
  · exact h
  · have h0 : castv p = 0 := norm_eq_zero.mp h.symm
    have : pluckerQ Z p = 0 := by simp [pluckerQ, qInt, h0]
    linarith

theorem abs_pc_le (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (i j : Fin 4) (h : i ≠ j) :
    ‖((pc p i j h : ℤ) : ℂ)‖ ≤ ‖castv p‖ := by
  have := norm_le_pi_norm (castv p) ⟨{i, j}, Finset.card_pair h⟩
  simpa [castv, pc] using this

/-- **The lower bound at the base point**: `|⟨p, π(diag(z, w))⟩| ≥ c‖p‖` on Plücker points. -/
theorem exists_lower_Lfun (z w : ℍ) :
    ∃ c > 0, ∀ p ∈ pluckerSet 2, c * ‖castv p‖ ≤ ‖Lfun p z 0 w‖ := by
  obtain ⟨hR, -⟩ := (exists_factor (diagZ z w).2.2).choose_spec
  obtain ⟨μ, hμ, hb⟩ := exists_lower_bound (posDef_pluckerForm hR (X := (diagZ z w).1.map Complex.re))
  refine ⟨Real.sqrt (z.im * w.im * μ), by have := z.im_pos; have := w.im_pos; positivity, ?_⟩
  rintro p ⟨γ, rfl⟩
  have hle : μ * ‖castv (plucker γ.1)‖ ^ 2 ≤ pluckerQ (diagZ z w) (plucker γ.1) :=
    hb (castv (plucker γ.1))
  rw [pluckerQ_plucker, height_smul, height_diagZ, diagZ_val, one_div_div] at hle
  rw [Lfun_plucker]
  have hzw : 0 < z.im * w.im := mul_pos z.im_pos w.im_pos
  have hsq : (Real.sqrt (z.im * w.im * μ) * ‖castv (plucker γ.1)‖) ^ 2 ≤
      ‖j (ofInt γ).1 !![(z : ℂ), 0; 0, (w : ℂ)]‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq]
    rw [le_div_iff₀ hzw] at hle
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- **The perturbation bound**: on the polydisc of radius `r ≤ 1` about `(z, 0, w)`,
`|L(p) − L₀(p)| ≤ ‖p‖ · r(|z| + |w| + 6)`. -/
theorem norm_Lfun_sub_le (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) {z w z' τ w' : ℂ} {r : ℝ}
    (hr : r ≤ 1) (hz : ‖z' - z‖ < r) (hτ : ‖τ‖ < r) (hw : ‖w' - w‖ < r) :
    ‖Lfun p z' τ w' - Lfun p z 0 w‖ ≤ ‖castv p‖ * (r * (‖z‖ + ‖w‖ + 6)) := by
  have e : Lfun p z' τ w' - Lfun p z 0 w =
      (qa p : ℂ) * ((z' - z) * w' + z * (w' - w) - τ * τ) + qb p * (z' - z) + qc p * (w' - w)
        - 2 * qx p * τ := by unfold Lfun; ring
  have ha := abs_pc_le p 0 1 (by decide)
  have hb := abs_pc_le p 0 3 (by decide)
  have hc : ‖((qc p : ℤ) : ℂ)‖ ≤ ‖castv p‖ := by
    have := abs_pc_le p 1 2 (by decide); simpa [qc] using this
  have hd := abs_pc_le p 0 2 (by decide)
  have hN := norm_nonneg (castv p)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hτ.le
  have hw' : ‖w'‖ ≤ ‖w‖ + 1 := by
    have := norm_le_norm_add_norm_sub' w' w
    linarith [norm_sub_rev w' w]
  have hquad : ‖(z' - z) * w' + z * (w' - w) - τ * τ‖ ≤ r * (‖z‖ + ‖w‖ + 2) := by
    calc _ ≤ ‖z' - z‖ * ‖w'‖ + ‖z‖ * ‖w' - w‖ + ‖τ‖ * ‖τ‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          · exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          · rw [norm_mul]
      _ ≤ r * (‖w‖ + 1) + ‖z‖ * r + r * 1 := by
          gcongr
          · exact hτ.le.trans hr
      _ = r * (‖z‖ + ‖w‖ + 2) := by ring
  rw [e]
  calc _ ≤ ‖(qa p : ℂ)‖ * ‖(z' - z) * w' + z * (w' - w) - τ * τ‖ + ‖(qb p : ℂ)‖ * ‖z' - z‖
        + ‖(qc p : ℂ)‖ * ‖w' - w‖ + 2 * ‖(qx p : ℂ)‖ * ‖τ‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul (2 : ℂ), Complex.norm_two]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖castv p‖ * (r * (‖z‖ + ‖w‖ + 2)) + ‖castv p‖ * r + ‖castv p‖ * r
        + 2 * ‖castv p‖ * r := by
        gcongr
        all_goals first | exact ha | exact hb | exact (by simpa [qx] using hd)
    _ = ‖castv p‖ * (r * (‖z‖ + ‖w‖ + 6)) := by ring

/-- **A uniform lower bound on a polydisc** about `(z, 0, w)`: `|⟨p, π⟩| ≥ C‖p‖` for every Plücker
point. -/
theorem exists_polydisc_bound (z w : ℍ) :
    ∃ r > 0, r ≤ 1 ∧ ∃ C > 0, ∀ p ∈ pluckerSet 2, ∀ z' τ w' : ℂ, ‖z' - z‖ < r → ‖τ‖ < r →
      ‖w' - w‖ < r → C * ‖castv p‖ ≤ ‖Lfun p z' τ w'‖ := by
  obtain ⟨c, hc, hlow⟩ := exists_lower_Lfun z w
  set A : ℝ := ‖(z : ℂ)‖ + ‖(w : ℂ)‖ + 6
  have hA : 0 < A := by positivity
  refine ⟨min 1 (c / (2 * A)), lt_min one_pos (by positivity), min_le_left _ _, c / 2,
    by positivity, fun p hp z' τ w' hz hτ hw ↦ ?_⟩
  have h1 := norm_Lfun_sub_le p (min_le_left _ _) hz hτ hw
  have h2 : min 1 (c / (2 * A)) * A ≤ c / 2 := by
    calc min 1 (c / (2 * A)) * A ≤ c / (2 * A) * A := by gcongr; exact min_le_right _ _
      _ = c / 2 := by field_simp
  have h0 := hlow p hp
  have h3 := norm_sub_norm_le (Lfun p z 0 w) (Lfun p z' τ w')
  rw [norm_sub_rev] at h3
  have hN := norm_nonneg (castv p)
  nlinarith [mul_le_mul_of_nonneg_left h2 hN]

/-- **The holomorphic genus-two Siegel Eisenstein series of weight `k`, as a Plücker sum**:
`Σ_p ⟨p, π(Z)⟩^{−k}` at `Z = (z τ; τ w)`. -/
noncomputable def holPl (k : ℕ) (z τ w : ℂ) : ℂ :=
  ∑' p : pluckerSet 2, Lfun p.1 z τ w ^ (-(k : ℤ))

theorem summable_bound {k : ℕ} (hk : 6 < k) (C : ℝ) :
    Summable fun p : pluckerSet 2 ↦ (C ^ k)⁻¹ * ‖castv p.1‖ ^ (-(k : ℝ)) := by
  have h := (summable_norm_intVec_rpow (ι := Set.powersetCard (Fin (2 + 2)) 2) (r := -(k : ℝ))
    (by rw [card_pluckerIndex]; norm_num; exact_mod_cast hk)).subtype (· ∈ pluckerSet 2)
  exact h.mul_left _

theorem differentiable_Lfun_tau (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (z w : ℂ) :
    Differentiable ℂ fun τ ↦ Lfun p z τ w := by unfold Lfun; fun_prop

theorem differentiable_Lfun_w (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (z τ : ℂ) :
    Differentiable ℂ fun w ↦ Lfun p z τ w := by unfold Lfun; fun_prop

theorem differentiable_Lfun_z (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (τ w : ℂ) :
    Differentiable ℂ fun z ↦ Lfun p z τ w := by unfold Lfun; fun_prop

/-- **The corrected `τ²` coefficient, summed over Lagrangians.** For weight `k > 6` and
`z, w ∈ ℍ`, with `E_k = holPl k`:
`½ ∂_τ² E_k − (1/k) ∂_z ∂_w E_k = (k + 1)(2k − 1) Σ_p x(p)² ⟨p, π(diag(z, w))⟩^{−k−2}` at
`τ = 0`, the series converging. Split Lagrangians (`x = 0`) contribute nothing. -/
theorem hasSum_heat {k : ℕ} (hk : 6 < k) (z w : ℍ) :
    HasSum (fun p : pluckerSet 2 ↦
        ((k : ℂ) + 1) * (2 * k - 1) * (qx p.1 : ℂ) ^ 2 * Lfun p.1 z 0 w ^ (-(k : ℤ) - 2))
      (deriv (deriv (fun τ ↦ holPl k z τ w)) 0 / 2 -
        (1 / k) * deriv (fun z' ↦ deriv (fun w' ↦ holPl k z' 0 w') w) z) := by
  obtain ⟨r, hr, hr1, C, hC, hlow⟩ := exists_polydisc_bound z w
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hu := summable_bound hk C
  have hpos : ∀ p : pluckerSet 2, 0 < C * ‖castv p.1‖ := fun p ↦
    mul_pos hC (castv_ne_zero p.2 (diagZ z w))
  have hne : ∀ p : pluckerSet 2, ∀ z' τ w' : ℂ, ‖z' - z‖ < r → ‖τ‖ < r → ‖w' - w‖ < r →
      Lfun p.1 z' τ w' ≠ 0 := fun p z' τ w' h1 h2 h3 h ↦ by
    have := hlow p.1 p.2 z' τ w' h1 h2 h3
    rw [h, norm_zero] at this
    linarith [hpos p]
  have hb : ∀ p : pluckerSet 2, ∀ z' τ w' : ℂ, ‖z' - z‖ < r → ‖τ‖ < r → ‖w' - w‖ < r →
      ‖Lfun p.1 z' τ w' ^ (-(k : ℤ))‖ ≤ (C ^ k)⁻¹ * ‖castv p.1‖ ^ (-(k : ℝ)) :=
    fun p z' τ w' h1 h2 h3 ↦ by
    have hl := hlow p.1 p.2 z' τ w' h1 h2 h3
    have hN := castv_ne_zero p.2 (diagZ z w)
    rw [norm_zpow, _root_.zpow_neg, zpow_natCast, Real.rpow_neg hN.le, Real.rpow_natCast, ← mul_inv,
      ← mul_pow]
    exact inv_anti₀ (pow_pos (hpos p) k) (pow_le_pow_left₀ (hpos p).le hl k)
  have hr0 : ‖((z : ℂ) - z)‖ < r := by simpa using hr
  have hw0 : ‖((w : ℂ) - w)‖ < r := by simpa using hr
  -- the τ-direction
  have hτ := hasSum_deriv_deriv (F := fun (p : pluckerSet 2) τ ↦ Lfun p.1 z τ w ^ (-(k : ℤ)))
    hu hr (fun p τ hτ ↦ ((differentiable_Lfun_tau p.1 z w τ).zpow
      (Or.inl (hne p z τ w hr0 (mem_ball_zero_iff.mp hτ) hw0))).differentiableWithinAt)
    fun p τ hτ ↦ hb p z τ w hr0 (mem_ball_zero_iff.mp hτ) hw0
  -- the mixed direction
  have hH : ∀ p : pluckerSet 2, DifferentiableOn ℂ
      (fun z' ↦ deriv (fun w' ↦ Lfun p.1 z' 0 w' ^ (-(k : ℤ))) w) (ball (z : ℂ) r) := by
    intro p
    have hG : DifferentiableOn ℂ (fun z' ↦ ((-(k : ℤ) : ℤ) : ℂ) *
        Lfun p.1 z' 0 w ^ (-(k : ℤ) - 1) * ((qa p.1 : ℂ) * z' + qc p.1)) (ball (z : ℂ) r) :=
      fun z' hz' ↦ (((differentiable_Lfun_z p.1 0 w z').zpow (Or.inl (hne p z' 0 w
        (by simpa [dist_eq_norm] using hz') (by simpa using hr) hw0))).const_mul _ |>.mul
        (by fun_prop)).differentiableWithinAt
    refine hG.congr fun z' hz' ↦ ?_
    have hz'' : ‖z' - z‖ < r := by simpa [dist_eq_norm] using hz'
    have e : (fun w' ↦ Lfun p.1 z' 0 w' ^ (-(k : ℤ))) = fun w' ↦
        ((qb p.1 * z' + qd p.1 : ℂ) + (qa p.1 * z' + qc p.1) * w' + 0 * w' ^ 2) ^ (-(k : ℤ)) := by
      funext w'; congr 1; unfold Lfun; ring
    have hL : (qb p.1 * z' + qd p.1 : ℂ) + (qa p.1 * z' + qc p.1) * w + 0 * w ^ 2 =
        Lfun p.1 z' 0 w := by unfold Lfun; ring
    rw [e, deriv_quad_zpow _ _ _ _ (by rw [hL]; exact hne p z' 0 w hz'' (by simpa using hr) hw0),
      hL]
    ring
  have hmix := hasSum_deriv_mixed (F := fun (p : pluckerSet 2) z' w' ↦ Lfun p.1 z' 0 w' ^ (-(k : ℤ)))
    (z := z) (w := w) hu hr
    (fun p z' hz' w' hw' ↦ ((differentiable_Lfun_w p.1 z' 0 w').zpow (Or.inl (hne p z' 0 w'
      (by simpa [dist_eq_norm] using hz') (by simpa using hr)
      (by simpa [dist_eq_norm] using hw')))).differentiableWithinAt) hH
    fun p z' hz' w' hw' ↦ hb p z' 0 w' (by simpa [dist_eq_norm] using hz') (by simpa using hr)
      (by simpa [dist_eq_norm] using hw')
  have hsum := (hτ.div_const 2).sub (hmix.mul_left (1 / (k : ℂ)))
  convert hsum using 1
  · funext p
    have hrel : (qa p.1 : ℂ) * qd p.1 - qb p.1 * qc p.1 = -(qx p.1 : ℂ) ^ 2 := by
      exact_mod_cast rel_of_mem p.2
    have hL0 : (qa p.1 : ℂ) * z * w + qb p.1 * z + qc p.1 * w + qd p.1 = Lfun p.1 z 0 w := by
      unfold Lfun; ring
    have h0 : (qa p.1 : ℂ) * z * w + qb p.1 * z + qc p.1 * w + qd p.1 ≠ 0 := by
      rw [hL0]; exact hne p z 0 w hr0 (by simpa using hr) hw0
    have hh := heat_correction (qa p.1) (qb p.1) (qc p.1) (qd p.1) (qx p.1) hrel (-(k : ℤ))
      (by omega) z w h0
    rw [hL0] at hh
    have e1 : (1 / (((-(k : ℤ) : ℤ)) : ℂ)) = -(1 / (k : ℂ)) := by push_cast; ring
    rw [e1] at hh
    simp only [Lfun] at hh ⊢
    push_cast at hh ⊢
    linear_combination -hh
  · rfl

end TauTrack.Siegel
