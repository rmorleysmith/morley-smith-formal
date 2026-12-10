module

public import TauTrack.PsiRankinSelberg.ShimuraInputs

/-!
# The Eisenstein side of the functional equation: `E_η` through the level-4 series of `χ₋₄`

S69 stage 5(a) (`docs/S69-RANKIN-SELBERG-P.md`). Write `B(Z, s) = Σ_{(c,d) ∈ ℤ²} χ₋₄(d) P_Z(c,d)
Q_Z(c,d)^{−s}` (stage 3's `twistSeries` with `chiWeight`, `N = 4`) and `Λ_B(Z, s) = 4^s π^{−s} Γ(s)
B(Z, s)` (`completedTwist`). Three lattice-sum facts:

* **the 3-part of `η`** (`twistSeries_eta_eq`): `η = χ₋₄ · [3 ∤ d]` and `χ₋₄(3) = −1`, so
  `Σ η(d) P_Z Q_Z^{−s} = B(Z, s) + 3^{1−s} B(Z/3, s)` (from `P_Z(c, 3d) = 3 P_{Z/3}(c, d)`,
  `Q_Z(c, 3d) = 3 Q_{Z/3}(c, d)`);
* **the swap** (`twistSeries_negInv`): at `−1/Z`, `P_{−1/Z}(c, d) = P_Z(d, −c)/Z̄` and
  `Q_{−1/Z}(c, d) = Q_Z(d, −c)`, so the roles of `c` and `d` change;
* **the scale** (`twistSeries_cusp_eq`): `Σ_{4 ∣ c} χ₋₄(d) P_W Q_W^{−s} = 4^{−s} B(4W, s)`.

With stage 3's `completedTwist_chi_two_sub` they give the **`W₄` self-duality of `B`**
(`completedTwist_chi_W4`):

  `Λ_B(Z, 2 − s) = 2i Z̄ 4^{−s} Λ_B(−4/Z, s)`   for every `s`,

and for the level-144 series of the unfolding (`completedTwist_eta_two_sub`), with `Z = 144z`,

  `Λ_η(Z, 2 − s) = 36^{2−s} · 2i Z̄ 4^{−s} [Λ_B(−4/Z, s) + 3^{s−2} Λ_B(−12/Z, s)]`,

that is, the dual of `E_η(z, ·)` lives at the points `−1/(36z)` and `−1/(12z)`. The identities
for every `s` come from `Re s > 3/2` by the identity theorem, since all `Λ` are entire.
-/

@[expose] public section

open Complex
open scoped UpperHalfPlane ComplexConjugate Real

namespace TauTrack.PsiRankinSelberg.EisensteinDual

open TwistTheta TwistFE ShimuraInputs

/-! ### Points -/

/-- The point `rZ` for real `r > 0`. -/
noncomputable def rscalePt (r : ℝ) (hr : 0 < r) (Z : ℍ) : ℍ :=
  ⟨(r : ℂ) * Z, by simpa using mul_pos hr Z.im_pos⟩

theorem rscalePt_re {r : ℝ} (hr : 0 < r) (Z : ℍ) : (rscalePt r hr Z).re = r * Z.re := by
  change ((r : ℂ) * (Z : ℂ)).re = _
  simp

theorem rscalePt_im {r : ℝ} (hr : 0 < r) (Z : ℍ) : (rscalePt r hr Z).im = r * Z.im := by
  change ((r : ℂ) * (Z : ℂ)).im = _
  simp

theorem coe_rscalePt {r : ℝ} (hr : 0 < r) (Z : ℍ) : ((rscalePt r hr Z : ℍ) : ℂ) = r * Z := rfl

/-- The point `−1/Z`. -/
noncomputable def negInvPt (Z : ℍ) : ℍ := ⟨(-(Z : ℂ))⁻¹, Z.im_inv_neg_coe_pos⟩

theorem coe_negInvPt (Z : ℍ) : ((negInvPt Z : ℍ) : ℂ) = -(Z : ℂ)⁻¹ := by
  change (-(Z : ℂ))⁻¹ = _
  rw [inv_neg]

theorem negInvPt_re (Z : ℍ) : (negInvPt Z).re = -Z.re / (Z.re ^ 2 + Z.im ^ 2) := by
  change ((-(Z : ℂ))⁻¹).re = _
  rw [inv_neg]
  simp [Complex.inv_re, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem negInvPt_im (Z : ℍ) : (negInvPt Z).im = Z.im / (Z.re ^ 2 + Z.im ^ 2) := by
  change ((-(Z : ℂ))⁻¹).im = _
  rw [inv_neg]
  simp [Complex.inv_im, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-! ### `P` and `Q` under the three moves -/

theorem pf_three (Z : ℍ) (c d : ℝ) :
    pf Z c (3 * d) = 3 * pf (rscalePt (1 / 3) (by norm_num) Z) c d := by
  unfold pf
  rw [rscalePt_re, rscalePt_im]
  push_cast
  ring

theorem qf_three (Z : ℍ) (c d : ℝ) :
    qf Z c (3 * d) = 3 * qf (rscalePt (1 / 3) (by norm_num) Z) c d := by
  have hy := Z.im_pos.ne'
  unfold qf
  rw [rscalePt_re, rscalePt_im]
  field_simp

theorem pf_negInv (Z : ℍ) (c d : ℝ) : pf (negInvPt Z) c d = pf Z d (-c) / conj (Z : ℂ) := by
  have hZ : conj (Z : ℂ) ≠ 0 := (map_ne_zero _).mpr (UpperHalfPlane.ne_zero Z)
  rw [pf_eq, pf_eq, coe_negInvPt, map_neg, map_inv₀]
  field_simp
  push_cast
  ring

theorem qf_negInv (Z : ℍ) (c d : ℝ) : qf (negInvPt Z) c d = qf Z d (-c) := by
  have hy := Z.im_pos.ne'
  have hr : Z.re ^ 2 + Z.im ^ 2 ≠ 0 := by have := Z.im_pos; positivity
  unfold qf
  rw [negInvPt_re, negInvPt_im]
  field_simp
  ring

/-! ### Summability -/

variable {N : ℕ} [NeZero N]

/-- The terms of `twistSeries` are summable for `Re s > 3/2`. -/
theorem summable_twistTerm (Z : ℍ) (φ : ZMod N × ZMod N → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable fun p : ℤ × ℤ ↦
      φ ((p.1 : ZMod N), (p.2 : ZMod N)) * pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (π : ℂ) ^ (-s) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hNs : (N : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast NeZero.ne N))
  have h := ((hasSum_mellin_thetaFE Z φ hs).summable).mul_left
    (((π : ℂ) ^ (-s) * Gamma s * (N : ℂ) ^ s)⁻¹)
  refine h.congr fun p ↦ ?_
  rw [ofReal_div, div_cpow_ofReal_nonneg (qf_nonneg Z _ _) hN]
  rcases eq_or_ne (((qf Z p.1 p.2 : ℝ) : ℂ) ^ s) 0 with h0 | h0
  · rw [h0]
    simp
  · field_simp
    push_cast
    ring

/-! ### The swap `Z ↦ −1/Z` -/

omit [NeZero N] in
/-- **`E_φ(−1/Z, s) = Z̄^{−1} E_{φ∘rot}(Z, s)`** with `rot(c, d) = (−d, c)`. -/
theorem twistSeries_negInv (Z : ℍ) (φ : ZMod N × ZMod N → ℂ) (s : ℂ) :
    twistSeries (negInvPt Z) φ s =
      (conj (Z : ℂ))⁻¹ * twistSeries Z (fun r ↦ φ (-r.2, r.1)) s := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, -p.1)
      invFun := fun p ↦ (-p.2, p.1)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  rw [twistSeries, twistSeries, ← tsum_mul_left]
  refine Eq.trans ?_ (e.tsum_eq _)
  refine tsum_congr fun p ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [pf_negInv, qf_negInv]
  push_cast
  simp only [neg_neg]
  ring

/-! ### The scale `4 ∣ c` -/

/-- **`Σ_{4 ∣ c} χ₋₄(d) P_W Q_W^{−s} = 4^{−s} B(4W, s)`.** -/
theorem twistSeries_cusp_eq (W : ℍ) (s : ℂ) :
    twistSeries W (fun r : ZMod 4 × ZMod 4 ↦ if r.1 = 0 then chiFour r.2 else 0) s =
      ((4 : ℂ) ^ s)⁻¹ * twistSeries (rscalePt 4 (by norm_num) W) chiWeight s := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  let g : ℤ × ℤ → ℤ × ℤ := fun p ↦ (4 * p.1, p.2)
  have hg : Function.Injective g := by
    intro p q h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hsupp : Function.support (fun p : ℤ × ℤ ↦
      (if ((p.1 : ZMod 4), (p.2 : ZMod 4)).1 = 0 then chiFour ((p.1 : ZMod 4), (p.2 : ZMod 4)).2
        else 0) * pf W p.1 p.2 / ((qf W p.1 p.2 : ℝ) : ℂ) ^ s) ⊆ Set.range g := by
    intro p hp
    by_contra hr
    apply hp
    have h0 : ((p.1 : ℤ) : ZMod 4) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨c, hc⟩
      exact hr ⟨(c, p.2), Prod.ext (by simp only [g]; omega) rfl⟩
    simp only [h0, ↓reduceIte, zero_mul, zero_div]
  rw [twistSeries, twistSeries, ← hg.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have h0 : (((4 * p.1 : ℤ)) : ZMod 4) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _
  simp only [g, h0, ↓reduceIte, chiWeight]
  have hre := rscalePt_re h4 W
  have him := rscalePt_im h4 W
  rw [show ((4 * p.1 : ℤ) : ℝ) = 4 * (p.1 : ℝ) by push_cast; ring, pf_level W hre him,
    qf_level W h4 hre him, Complex.ofReal_mul, Complex.ofReal_mul_cpow h4.le]
  have h4s : ((4 : ℝ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  push_cast
  field_simp

/-! ### The 3-part of `η` -/

theorem chiFour_intCast_eq (d : ℤ) :
    chiFour (d : ZMod 4) = if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1 := by
  have h := ZMod.χ₄_int_eq_if_mod_four d
  simp only [chiFour]
  change ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℂ) = _
  rw [h]
  split_ifs <;> simp

/-- `η(d) = [3 ∤ d] χ₋₄(d)` on integers. -/
theorem etaShimura_intCast (d : ℤ) :
    ShimuraInputs.etaShimura (d : ZMod 144) =
      if (3 : ℤ) ∣ d then 0 else chiFour (d : ZMod 4) := by
  set n := (d : ZMod 144).val with hn
  have hcast : ((n : ℕ) : ZMod 144) = d := ZMod.natCast_zmod_val _
  have hmod : (n : ℤ) % 144 = d % 144 := by
    have h := (ZMod.intCast_eq_intCast_iff' (n : ℤ) d 144).mp (by push_cast; exact hcast)
    exact h
  rw [← hcast]
  have h3 : (3 : ℤ) ∣ d ↔ n % 3 = 0 := by omega
  have h4 : d % 4 = (n : ℤ) % 4 := by omega
  have h2 : d % 2 = (n : ℤ) % 2 := by omega
  rw [chiFour_intCast_eq, h4, h2]
  by_cases hc : n % 2 = 1 ∧ n % 3 ≠ 0
  · rw [ShimuraInputs.etaShimura_natCast hc.1 hc.2]
    have hd3 : ¬ (3 : ℤ) ∣ d := by rw [h3]; exact hc.2
    simp only [hd3, ↓reduceIte, ThetaCoeffs.chiM4]
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h | h
    · have e1 : (n : ℤ) % 2 = 1 := by omega
      have e2 : (n : ℤ) % 4 = 1 := by omega
      rw [h, e1, e2]
      simp
    · have e1 : (n : ℤ) % 2 = 1 := by omega
      have e2 : (n : ℤ) % 4 = 3 := by omega
      rw [h, e1, e2]
      simp
  · have hnc : ¬ Nat.Coprime n 6 := by
      intro hcop
      apply hc
      have hg : Nat.gcd n 6 = 1 := hcop
      constructor
      · by_contra h
        have h2n : 2 ∣ n := by omega
        have := Nat.dvd_gcd h2n (show 2 ∣ 6 by norm_num)
        rw [hg] at this
        omega
      · intro h0
        have h3n : 3 ∣ n := by omega
        have := Nat.dvd_gcd h3n (show 3 ∣ 6 by norm_num)
        rw [hg] at this
        omega
    rw [ShimuraInputs.etaShimura_natCast_eq_zero hnc]
    by_cases hd3 : (3 : ℤ) ∣ d
    · simp [hd3]
    · simp only [hd3, ↓reduceIte]
      have : n % 2 = 0 := by
        by_contra h
        exact hc ⟨by omega, by rw [← h3] at *; omega⟩
      have e1 : (n : ℤ) % 2 = 0 := by omega
      simp [e1]


/-- **`Σ η(d) P_Z Q_Z^{−s} = B(Z, s) + 3^{1−s} B(Z/3, s)`** for `Re s > 3/2`. -/
theorem twistSeries_eta_eq (Z : ℍ) {s : ℂ} (hs : 3 / 2 < s.re) :
    twistSeries Z (fun r : ZMod 144 × ZMod 144 ↦ ShimuraInputs.etaShimura r.2) s =
      twistSeries Z chiWeight s +
        (3 : ℂ) ^ (1 - s) * twistSeries (rscalePt (1 / 3) (by norm_num) Z) chiWeight s := by
  set Z3 := rscalePt (1 / 3) (by norm_num) Z
  set A : ℤ × ℤ → ℂ := fun p ↦
    chiWeight ((p.1 : ZMod 4), (p.2 : ZMod 4)) * pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s
  set C : ℤ × ℤ → ℂ := fun p ↦ if (3 : ℤ) ∣ p.2 then A p else 0
  have hA : Summable A := summable_twistTerm Z chiWeight hs
  have hC : Summable C := by
    refine Summable.of_norm_bounded hA.norm fun p ↦ ?_
    simp only [C]
    split_ifs <;> simp
  have hpt : ∀ p : ℤ × ℤ, ShimuraInputs.etaShimura ((p.2 : ℤ) : ZMod 144) * pf Z p.1 p.2 /
      ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s = A p - C p := by
    intro p
    rw [etaShimura_intCast]
    simp only [A, C, chiWeight]
    split_ifs <;> ring
  -- the 3-part
  let g : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1, 3 * q.2)
  have hg : Function.Injective g := by
    intro p q h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have hsupp : Function.support C ⊆ Set.range g := by
    intro p hp
    by_contra hr
    apply hp
    have : ¬ (3 : ℤ) ∣ p.2 := by
      rintro ⟨d, hd⟩
      exact hr ⟨(p.1, d), Prod.ext rfl (by simp only [g]; omega)⟩
    simp only [C, this, ↓reduceIte]
  have hC3 : ∑' p, C p = -((3 : ℂ) ^ (1 - s) * twistSeries Z3 chiWeight s) := by
    rw [← hg.tsum_eq hsupp, twistSeries, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun q ↦ ?_
    have h3 : (3 : ℤ) ∣ (g q).2 := dvd_mul_right _ _
    simp only [C, A, g, h3, ↓reduceIte, chiWeight]
    have hchi : chiFour (((3 * q.2 : ℤ)) : ZMod 4) = -chiFour ((q.2 : ℤ) : ZMod 4) := by
      push_cast
      rw [map_mul, chiFour_three]
      ring
    rw [hchi, show ((3 * q.2 : ℤ) : ℝ) = 3 * (q.2 : ℝ) by push_cast; ring, pf_three, qf_three,
      Complex.ofReal_mul, Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 3),
      Complex.cpow_sub _ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.cpow_one]
    have h3s : ((3 : ℝ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    push_cast at h3s ⊢
    field_simp
    rfl
  rw [twistSeries, tsum_congr hpt, hA.tsum_sub hC, hC3, sub_neg_eq_add]
  rfl

/-! ### Completed functions and the identity theorem -/

/-- Two entire functions that agree on a right half-plane agree everywhere. -/
theorem eq_of_eq_on_re_gt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (a : ℝ) (h : ∀ s : ℂ, a < s.re → f s = g s) (s : ℂ) : f s = g s := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have h2 : AnalyticOnNhd ℂ g Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  set z₀ : ℂ := ((a + 1 : ℝ) : ℂ)
  have hev : f =ᶠ[nhds z₀] g := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | a < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_,
        fun z hz ↦ h z hz⟩
    simp [z₀]
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ z₀) hev
    (Set.mem_univ s)

theorem differentiable_const_cpow {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun s ↦ c ^ f s :=
  fun s ↦ (hf s).const_cpow (Or.inl hc)

/-- **The `W₄` self-duality of `B`**: `Λ_B(Z, 2 − s) = 2i Z̄ 4^{−s} Λ_B(−4/Z, s)` for every `s`. -/
theorem completedTwist_chi_W4 (Z : ℍ) (s : ℂ) :
    completedTwist Z chiWeight (2 - s) = 2 * I * conj (Z : ℂ) * (4 : ℂ) ^ (-s) *
      completedTwist (rscalePt 4 (by norm_num) (negInvPt Z)) chiWeight s := by
  refine eq_of_eq_on_re_gt (f := fun s ↦ completedTwist Z chiWeight (2 - s))
    (g := fun s ↦ 2 * I * conj (Z : ℂ) * (4 : ℂ) ^ (-s) * completedTwist (rscalePt 4 (by norm_num) (negInvPt Z)) chiWeight s)
    ((differentiable_completedTwist Z chiWeight).comp (differentiable_const _ |>.sub
      differentiable_id))
    (((differentiable_const _).mul (differentiable_const_cpow (by norm_num)
      differentiable_id.neg)).mul (differentiable_completedTwist (rscalePt 4 (by norm_num) (negInvPt Z)) chiWeight))
    (3 / 2) (fun s hs ↦ ?_) s
  have hsw : twistSeries Z (fun w : ZMod 4 × ZMod 4 ↦ if w.2 = 0 then chiFour w.1 else 0) s =
      conj (Z : ℂ) * twistSeries (negInvPt Z)
        (fun r : ZMod 4 × ZMod 4 ↦ if r.1 = 0 then chiFour r.2 else 0) s := by
    rw [twistSeries_negInv]
    have hZ : conj (Z : ℂ) ≠ 0 := (map_ne_zero _).mpr (UpperHalfPlane.ne_zero Z)
    simp only [neg_eq_zero]
    field_simp
  have h8 : twistSeries Z (symplFT chiWeight) s =
      8 * I * twistSeries Z (fun w : ZMod 4 × ZMod 4 ↦ if w.2 = 0 then chiFour w.1 else 0) s := by
    rw [twistSeries, twistSeries, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [symplFT_chiWeight]
    ring
  rw [completedTwist_two_sub, completedTwist_eq Z _ hs, completedTwist_eq (rscalePt 4 (by norm_num) (negInvPt Z)) _ hs, h8, hsw,
    twistSeries_cusp_eq, Complex.cpow_neg (4 : ℂ) s]
  have h4s : (4 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  push_cast
  field_simp
  ring

/-- **`Λ_η(Z, s) = 36^s (Λ_B(Z, s) + 3^{1−s} Λ_B(Z/3, s))`** for every `s`. -/
theorem completedTwist_eta_eq (Z : ℍ) (s : ℂ) :
    completedTwist Z (fun r : ZMod 144 × ZMod 144 ↦ ShimuraInputs.etaShimura r.2) s =
      (36 : ℂ) ^ s * (completedTwist Z chiWeight s +
        (3 : ℂ) ^ (1 - s) * completedTwist (rscalePt (1 / 3) (by norm_num) Z) chiWeight s) := by
  set Z3 := rscalePt (1 / 3) (by norm_num) Z
  refine eq_of_eq_on_re_gt
    (f := fun s ↦ completedTwist Z
      (fun r : ZMod 144 × ZMod 144 ↦ ShimuraInputs.etaShimura r.2) s)
    (g := fun s ↦ (36 : ℂ) ^ s * (completedTwist Z chiWeight s +
        (3 : ℂ) ^ (1 - s) * completedTwist Z3 chiWeight s))
    (differentiable_completedTwist Z _)
    ((differentiable_const_cpow (by norm_num) differentiable_id).mul
      ((differentiable_completedTwist Z chiWeight).add
        ((differentiable_const_cpow (by norm_num) ((differentiable_const _).sub
          differentiable_id)).mul (differentiable_completedTwist Z3 chiWeight))))
    (3 / 2) (fun s hs ↦ ?_) s
  rw [completedTwist_eq Z _ hs, completedTwist_eq Z _ hs, completedTwist_eq Z3 _ hs,
    twistSeries_eta_eq Z hs]
  have h144 : ((144 : ℕ) : ℂ) ^ s = (36 : ℂ) ^ s * ((4 : ℕ) : ℂ) ^ s := by
    rw [show ((144 : ℕ) : ℂ) = ((36 : ℝ) : ℂ) * ((4 : ℕ) : ℂ) by push_cast; norm_num,
      Complex.ofReal_mul_cpow (by norm_num)]
    push_cast
    rfl
  rw [h144]
  ring

/-- **The functional equation of the level-144 series**: with `Z = 144z`,
`Λ_η(Z, 2 − s) = 36^{2−s} · 2i Z̄ 4^{−s} [Λ_B(−4/Z, s) + 3^{s−2} Λ_B(−12/Z, s)]`. -/
theorem completedTwist_eta_two_sub (Z : ℍ) (s : ℂ) :
    completedTwist Z (fun r : ZMod 144 × ZMod 144 ↦ ShimuraInputs.etaShimura r.2) (2 - s) =
      (36 : ℂ) ^ (2 - s) * (2 * I * conj (Z : ℂ) * (4 : ℂ) ^ (-s)) *
        (completedTwist (rscalePt 4 (by norm_num) (negInvPt Z)) chiWeight s +
          (3 : ℂ) ^ (s - 2) * completedTwist (rscalePt 4 (by norm_num)
            (negInvPt (rscalePt (1 / 3) (by norm_num) Z))) chiWeight s) := by
  rw [completedTwist_eta_eq, completedTwist_chi_W4, completedTwist_chi_W4,
    show (1 : ℂ) - (2 - s) = s - 1 by ring]
  have hconj : conj ((rscalePt (1 / 3) (by norm_num) Z : ℍ) : ℂ) = conj (Z : ℂ) / 3 := by
    rw [coe_rscalePt, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have h3 : (3 : ℂ) ^ (s - 1) = (3 : ℂ) ^ (s - 2) * 3 := by
    rw [show s - 1 = (s - 2) + 1 by ring, Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0),
      Complex.cpow_one]
  rw [hconj, h3]
  ring

/-- The dual points as complex numbers: `−4/Z` and `−12/Z`. -/
theorem coe_dualPt (Z : ℍ) :
    ((rscalePt 4 (by norm_num) (negInvPt Z) : ℍ) : ℂ) = -4 / Z := by
  rw [coe_rscalePt, coe_negInvPt]
  push_cast
  ring

theorem coe_dualPt3 (Z : ℍ) :
    ((rscalePt 4 (by norm_num) (negInvPt (rscalePt (1 / 3) (by norm_num) Z)) : ℍ) : ℂ) =
      -12 / Z := by
  have hZ : (Z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero Z
  rw [coe_rscalePt, coe_negInvPt, coe_rscalePt]
  push_cast
  field_simp
  ring

end TauTrack.PsiRankinSelberg.EisensteinDual
