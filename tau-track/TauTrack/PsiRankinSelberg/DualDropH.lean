module

public import TauTrack.PsiRankinSelberg.DualSeries
public import TauTrack.PsiRankinSelberg.F1Shifts

/-!
# The dual integral: `h` drops out

S69 stage 5(c), Lean piece (b) (`docs/S69-RANKIN-SELBERG-P.md`). The dual side of the functional
equation is the integral over `D₁₄₄` of `f₁ f̄₂ y² E'(144z, s)`, with `E'` the series of the dual
weight `φ_η'(c, d) = 144 [144 ∣ d] G(c)` (`dualPhi`, `DualWeight.symplFT_etaWeight`). Write
`f₁ = g + (√−2/2) h` with `g` on `n ≡ 1 (12)` and `h` on `n ≡ 5 (12)` (`F1Shifts`). Then

  `∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s) dμ = ∫_{D₁₄₄} g f̄₂ y² E'(144z, s) dμ`   (`integral_dual_f1_eq_g`)

for `Re s > 3/2`.

* **The weight is an eigen-weight** (`dualPhi_eigen`): for `γ ∈ Γ₀(144)`,
  `φ_η'((c, d)γ'^{−1}) = η̄(d) φ_η'(c, d)` (`G(xv) = η̄(v) G(x)`, `gaussEta_mul_unit`), so the
  `h`-integrand `P = h f̄₂ y² E'(144z, s)` is `Γ₀(144)`-invariant (`DualSeries.dualIntegrand_smul`);
  and it is unchanged by the shear `d ↦ d − 12kc` (`dualPhi_shear`: `G` lives on `12 ∣ c`).
* **`f₂` has no coefficient on `n ≡ 5 (12)`** (`coeff_eta26Series_five`: `2c_n` is a sum over
  `a² + 3b² = n`, empty for `n ≡ 2 (3)`), so `Σ_{k < 12} e(−5k/12) f₂(z + k/12) = 0`
  (`sum_shift_eq_zero_of_support`).
* **The average.** `P(z + k/12) = e(5k/12) h(z) \overline{f₂(z + k/12)} y² E'(144z, s)`; summing over
  `k` gives `0` pointwise, while each `∫_{D₁₄₄} P(z + k/12)` equals `∫_{D₁₄₄} P`
  (`NormalizerSubst.setIntegral_domainN_comp_vadd`). So `12 ∫ P = 0`.

Integrability on `D₁₄₄` is `DualSeries.integrableOn_dualIntegrand`, moved by the substitution
(`NormalizerSubst.integrableOn_domainN_comp_vadd`).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.PsiRankinSelberg.DualDropH

open TauTrack TauTrack.PsiRankinSelberg TwistTheta TwistFE ShimuraLink ShimuraUnfold PairingWeight
  ShimuraInputs ShimuraContinuation DualWeight DualSeries NormalizerSubst F1Form F1Shifts
  Eta26Form

/-! ### The dual weight -/

/-- **The dual weight** `φ_η'(c, d) = 144 [144 ∣ d] G(c)` on `ℤ²`. -/
noncomputable def dualPhi (p : ℤ × ℤ) : ℂ :=
  symplFT etaWeight ((p.1 : ZMod 144), (p.2 : ZMod 144))

theorem dualPhi_eq (p : ℤ × ℤ) :
    dualPhi p = (if ((p.2 : ℤ) : ZMod 144) = 0 then 144 else 0) * gaussEta (p.1 : ZMod 144) :=
  symplFT_etaWeight ((p.1 : ZMod 144), (p.2 : ZMod 144))

theorem norm_dualPhi_le (p : ℤ × ℤ) : ‖dualPhi p‖ ≤ ∑ w, ‖symplFT etaWeight w‖ := by
  have := Finset.single_le_sum (f := fun w ↦ ‖symplFT etaWeight w‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ ((p.1 : ZMod 144), (p.2 : ZMod 144)))
  exact this

/-- **`G(xv) η(v) = G(x)`** for a unit `v`. -/
theorem gaussEta_mul_unit (x : ZMod 144) (v : (ZMod 144)ˣ) :
    etaShimura (v : ZMod 144) * gaussEta (x * v) = gaussEta x := by
  unfold gaussEta
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Units.mulRight v) _ _ fun r ↦ ?_
  rw [Units.mulRight_apply, map_mul etaShimura, show r * ↑v * x = r * (x * ↑v) by ring]
  ring

/-- **The shear `d ↦ d − 12kc` fixes the dual weight**: `G(c) = 0` unless `12 ∣ c`. -/
theorem dualPhi_shear (k : ℤ) (u : ℤ × ℤ) : dualPhi (u.1, u.2 - 12 * k * u.1) = dualPhi u := by
  rw [dualPhi_eq, dualPhi_eq]
  by_cases h12 : (12 : ℤ) ∣ u.1
  · obtain ⟨m, hm⟩ := h12
    have h0 : ((12 * k * u.1 : ℤ) : ZMod 144) = 0 := by
      rw [hm, show 12 * k * (12 * m) = 144 * (k * m) by ring]
      push_cast
      rw [show (144 : ZMod 144) = 0 from rfl, zero_mul]
    simp only
    rw [Int.cast_sub, h0, sub_zero]
  · simp only
    rw [gaussEta_intCast]
    simp [h12]

/-- `(c, d)γ'^{−1} = (cd_γ − d c', d a_γ − 144 b_γ c)`. -/
theorem rowMul_levelConj_inv (γ : Gamma0 144) (u : ℤ × ℤ) :
    rowMul u (levelConj γ)⁻¹ =
      (u.1 * (γ : SL(2, ℤ)) 1 1 - u.2 * (levelConj γ) 1 0,
        u.2 * (γ : SL(2, ℤ)) 0 0 - 144 * (γ : SL(2, ℤ)) 0 1 * u.1) := by
  simp only [rowMul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, levelConj_00, levelConj_01, levelConj_11]
  ext <;> simp <;> ring

/-- The character of the unfolding at `γ`: `χ₁₂(γ) ψ̄(γ) = η(d_γ)`. -/
theorem chiAt_mul_conj (γ : Gamma0 144) :
    chiAt chiF γ * conj (chiAt psi144 γ) =
      etaShimura (((Gamma0Map 144).toHomUnits γ : (ZMod 144)ˣ) : ZMod 144) := by
  rw [etaShimura_unit]

theorem toHomUnits_val (γ : Gamma0 144) :
    (((Gamma0Map 144).toHomUnits γ : (ZMod 144)ˣ) : ZMod 144) = (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 144) := by
  rw [MonoidHom.coe_toHomUnits]
  rfl

/-- `a_γ d_γ ≡ 1 (144)`. -/
theorem a_mul_d (γ : Gamma0 144) :
    (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod 144) * (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 144) = 1 := by
  have hdet := (γ : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two, lowerLeft_levelConj γ] at hdet
  have h := congrArg (Int.cast : ℤ → ZMod 144) hdet
  push_cast at h
  rw [show (144 : ZMod 144) = 0 from rfl] at h
  simpa using h

/-- **The dual weight is an eigen-weight for `Γ₀(144)`**:
`χ₁₂(γ) ψ̄(γ) φ_η'((c, d)γ'^{−1}) = φ_η'(c, d)`. -/
theorem dualPhi_eigen (γ : Gamma0 144) (u : ℤ × ℤ) :
    chiAt chiF γ * conj (chiAt psi144 γ) * dualPhi (rowMul u (levelConj γ)⁻¹) = dualPhi u := by
  have had := a_mul_d γ
  rw [chiAt_mul_conj, rowMul_levelConj_inv, dualPhi_eq, dualPhi_eq]
  set v := ((Gamma0Map 144).toHomUnits γ : (ZMod 144)ˣ) with hvdef
  have hv : (v : ZMod 144) = (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 144) := toHomUnits_val γ
  have h2 : ((u.2 * (γ : SL(2, ℤ)) 0 0 - 144 * (γ : SL(2, ℤ)) 0 1 * u.1 : ℤ) : ZMod 144) =
      (u.2 : ZMod 144) * (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod 144) := by
    push_cast
    rw [show (144 : ZMod 144) = 0 from rfl]
    ring
  rw [h2]
  by_cases hu : ((u.2 : ℤ) : ZMod 144) = 0
  · have h1 : ((u.1 * (γ : SL(2, ℤ)) 1 1 - u.2 * (levelConj γ) 1 0 : ℤ) : ZMod 144) =
        (u.1 : ZMod 144) * (v : ZMod 144) := by
      push_cast
      rw [hu, hv]
      ring
    simp only [h1, hu, zero_mul, ↓reduceIte]
    rw [← gaussEta_mul_unit (u.1 : ZMod 144) v]
    ring
  · have hne : (u.2 : ZMod 144) * (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod 144) ≠ 0 := by
      intro h
      apply hu
      have := congrArg (· * (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 144)) h
      simp only [zero_mul] at this
      rwa [mul_assoc, had, mul_one] at this
    simp only [hne, hu, ↓reduceIte]
    ring

/-! ### The forms -/

theorem formF_mem (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    etaF r hr ∈ cuspFormCharSpace 2 chiF := by
  rw [← charF_eq_chiF r hr]
  exact etaF_mem r hr

theorem f1G_mem_cuspFormCharSpace : f1G ∈ cuspFormCharSpace 2 chiF :=
  Submodule.add_mem _ (formF_mem rF1 _) (Submodule.smul_mem _ _ (formF_mem rF2 _))

theorem f1H_mem_cuspFormCharSpace : f1H ∈ cuspFormCharSpace 2 chiF :=
  Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (formF_mem rF3 _)
    (formF_mem rF1 _)) (Submodule.smul_mem _ _ (formF_mem rF4 _)))
    (Submodule.smul_mem _ _ (formF_mem rF2 _))

theorem f1G_mem_functionCharSpace : ⇑f1G ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF :=
  (coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace 2 chiF f1G).mpr f1G_mem_cuspFormCharSpace

theorem f1H_mem_functionCharSpace : ⇑f1H ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF :=
  (coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace 2 chiF f1H).mpr f1H_mem_cuspFormCharSpace

/-! ### The support of `f₂` -/

theorem sq_mod_three_ne_two : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide

/-- **`f₂` has no coefficient on `n ≡ 5 (12)`**: no `a² + 3b²` is `2` mod `3`. -/
theorem coeff_eta26Series_five {n : ℕ} (hn : n % 12 = 5) : PowerSeries.coeff n eta26Series = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := two_mul_coeff_eta26_sq N (by omega)
  have hempty : ∑ v ∈ normBox3 (N + 1), (v.1 ^ 2 - 3 * v.2 ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [mem_normBox3] at hv
    exfalso
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hv
    push_cast at h3
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero] at h3
    have hN : ((N + 1 : ℕ) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, show (N + 1) % 3 = 2 by omega]
      rfl
    exact sq_mod_three_ne_two _ (h3.trans (by exact_mod_cast hN))
  rw [hempty] at h
  linarith

/-- **A twelfth-root average of shifts vanishes off the support**: if the `q`-coefficients of `f`
vanish on `n ≡ m (12)`, then `Σ_{k < 12} e(−mk/12) f(z + k/12) = 0`. -/
theorem sum_shift_eq_zero_of_support {Γ : Subgroup (GL (Fin 2) ℝ)} {k₀ : ℤ}
    (f : CuspForm Γ k₀) (hper : (1 : ℝ) ∈ Γ.strictPeriods) {m : ℕ} (hm : m < 12)
    (hf : ∀ n : ℕ, n % 12 = m → (qExpansion 1 f).coeff n = 0) (z : ℍ) :
    ∑ k ∈ Finset.range 12, cexp (-(2 * π * I * ((k * m : ℕ) : ℂ) / 12)) * f (((k : ℝ) / 12) +ᵥ z) =
      0 := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hper⟩
  have hs := hasSum_sum (s := Finset.range 12) fun k _ ↦
    (ModularForm.hasSum_qExpansion (f := f) one_pos hper (((k : ℝ) / 12) +ᵥ z)).mul_left
      (cexp (-(2 * π * I * ((k * m : ℕ) : ℂ) / 12)))
  refine hs.unique ?_
  convert hasSum_zero using 1
  funext n
  by_cases hn : n % 12 = m
  · simp [hf n hn]
  -- the geometric sum of `x = e((n − m)/12)` over `k < 12`
  set x := cexp (2 * π * I * (((n : ℤ) - m : ℤ) : ℂ) / 12) with hx
  have hterm : ∀ k : ℕ, cexp (-(2 * π * I * ((k * m : ℕ) : ℂ) / 12)) *
      ((qExpansion 1 f).coeff n * Function.Periodic.qParam 1 ((((k : ℝ) / 12) +ᵥ z : ℍ) : ℂ) ^ n) =
      (qExpansion 1 f).coeff n * Function.Periodic.qParam 1 (z : ℂ) ^ n * x ^ k := by
    intro k
    rw [hx, UpperHalfPlane.coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hx12 : x ^ 12 = 1 := by
    rw [hx, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨(n : ℤ) - m, by push_cast; ring⟩
  have hx1 : x ≠ 1 := by
    intro h
    rw [hx, Complex.exp_eq_one_iff] at h
    obtain ⟨j, hj⟩ := h
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [div_eq_iff (by norm_num : (12 : ℂ) ≠ 0)] at hj
    have h3 : (2 * π * I) * (((n : ℤ) - m : ℤ) : ℂ) = (2 * π * I) * (12 * j) := by
      rw [hj]; ring
    have h' := mul_left_cancel₀ hπ h3
    have h'' : (n : ℤ) - m = 12 * j := by exact_mod_cast h'
    omega
  rw [geom_sum_eq hx1, hx12, sub_self, zero_div, mul_zero]

/-- **`Σ_{k < 12} e(5k/12) \overline{f₂(z + k/12)} = 0`.** -/
theorem sum_conj_eta26_shift (z : ℍ) :
    ∑ k ∈ Finset.range 12, cexp (2 * π * I * ((k * 5 : ℕ) : ℂ) / 12) *
      conj (eta26Form (((k : ℝ) / 12) +ᵥ z)) = 0 := by
  have hf : ∀ n : ℕ, n % 12 = 5 → (qExpansion 1 eta26Form).coeff n = 0 := fun n hn ↦ by
    rw [qExpansion_eta26Form_coeff, coeff_eta26Series_five hn, Int.cast_zero]
  have h := sum_shift_eq_zero_of_support eta26Form (one_mem_strictPeriods_Gamma1_map 12)
    (m := 5) (by norm_num) hf z
  have h' := congrArg (starRingEnd ℂ) h
  rw [map_sum, map_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h'
  have he : (starRingEnd ℂ) (-(2 * π * I * ((k * 5 : ℕ) : ℂ) / 12)) =
      2 * π * I * ((k * 5 : ℕ) : ℂ) / 12 := by
    simp only [map_neg, map_div₀, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    ring
  rw [map_mul, ← Complex.exp_conj, he]

/-! ### `h` drops out -/

theorem dualIntegrand_f1H_invariant (s : ℂ) :
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 144 → ∀ z : ℍ,
      dualIntegrand f1H eta26Form dualPhi s (γ • z) = dualIntegrand f1H eta26Form dualPhi s z :=
  fun γ hγ z ↦ dualIntegrand_smul f1H_mem_functionCharSpace eta26Form_mem_functionCharSpace
    dualPhi_eigen s ⟨γ, hγ⟩ z

/-- The `h`-integrand at `z + k/12`. -/
theorem dualIntegrand_f1H_vadd (s : ℂ) (k : ℕ) (z : ℍ) :
    dualIntegrand f1H eta26Form dualPhi s ((((k : ℤ) : ℝ) / 12) +ᵥ z) =
      cexp (2 * π * I * ((k * 5 : ℕ) : ℂ) / 12) * conj (eta26Form (((k : ℝ) / 12) +ᵥ z)) *
        (f1H z * ((z.im ^ 3 : ℝ) : ℂ) * ((z.im : ℂ))⁻¹ * wSeries dualPhi (scalePt 144 z) s) := by
  rw [dualIntegrand_vadd]
  have hsh : (fun u : ℤ × ℤ ↦ dualPhi (u.1, u.2 - 12 * (k : ℤ) * u.1)) = dualPhi :=
    funext fun u ↦ dualPhi_shear k u
  rw [hsh, pairing, UpperHalfPlane.vadd_im]
  simp only [Int.cast_natCast]
  rw [f1H_vadd]
  push_cast
  ring

/-- **`∫_{D₁₄₄} h f̄₂ y² E'(144z, s) dμ = 0`** for `Re s > 3/2`. -/
theorem integral_dualIntegrand_f1H {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ z in domainN 144, dualIntegrand f1H eta26Form dualPhi s z = 0 := by
  set P := dualIntegrand f1H eta26Form dualPhi s
  have hP := dualIntegrand_f1H_invariant s
  have hint : IntegrableOn P (domainN 144) :=
    integrableOn_dualIntegrand f1H eta26Form norm_dualPhi_le hs
  have hk : ∀ k ∈ Finset.range 12,
      ∫ z in domainN 144, P ((((k : ℤ) : ℝ) / 12) +ᵥ z) = ∫ z in domainN 144, P z :=
    fun k _ ↦ setIntegral_domainN_comp_vadd k hP
  have hsum : ∫ z in domainN 144, ∑ k ∈ Finset.range 12, P ((((k : ℤ) : ℝ) / 12) +ᵥ z) =
      12 * ∫ z in domainN 144, P z := by
    rw [integral_finsetSum (f := fun (k : ℕ) z ↦ P ((((k : ℤ) : ℝ) / 12) +ᵥ z)) _
        fun k _ ↦ integrableOn_domainN_comp_vadd (k : ℤ) hP hint,
      Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hzero : ∀ z, ∑ k ∈ Finset.range 12, P ((((k : ℤ) : ℝ) / 12) +ᵥ z) = 0 := by
    intro z
    simp only [P, dualIntegrand_f1H_vadd]
    rw [← Finset.sum_mul, sum_conj_eta26_shift, zero_mul]
  simp only [hzero, integral_zero] at hsum
  have : (12 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hsum.symm).resolve_left this

/-- **`h` drops out of the dual integral**: for `Re s > 3/2`,
`∫_{D₁₄₄} f₁ f̄₂ y² E'(144z, s) dμ = ∫_{D₁₄₄} g f̄₂ y² E'(144z, s) dμ`. -/
theorem integral_dual_f1_eq_g {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ z in domainN 144, dualIntegrand f1Form eta26Form dualPhi s z =
      ∫ z in domainN 144, dualIntegrand f1G eta26Form dualPhi s z := by
  set c : ℂ := (w24 ^ 3 + w24 ^ 9) / 2
  have hpt : ∀ z, dualIntegrand f1Form eta26Form dualPhi s z =
      dualIntegrand f1G eta26Form dualPhi s z + c * dualIntegrand f1H eta26Form dualPhi s z := by
    intro z
    simp only [dualIntegrand, pairing, f1Form_eq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hpt]
  rw [integral_add (integrableOn_dualIntegrand f1G eta26Form norm_dualPhi_le hs)
    ((integrableOn_dualIntegrand f1H eta26Form norm_dualPhi_le hs).const_mul c),
    integral_const_mul, integral_dualIntegrand_f1H hs, mul_zero, add_zero]

/-- The dual integrand of `f₁` is the integrand of stage 5(b) at the dual weight. -/
theorem dualIntegrand_f1Form_eq (s : ℂ) (z : ℍ) :
    dualIntegrand f1Form eta26Form dualPhi s z =
      pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ *
        twistSeries (scalePt 144 z) (symplFT etaWeight) s := rfl

end TauTrack.PsiRankinSelberg.DualDropH
