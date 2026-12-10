module

public import TauTrack.PsiRankinSelberg.ShimuraUnfold
public import TauTrack.PsiRankinSelberg.ShimuraLink
public import TauTrack.PsiRankinSelberg.F1Form
public import TauTrack.PsiRankinSelberg.Eta26Form
public import TauTrack.RankinSelberg.StripLIntegral
public import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# The two inputs of the Shimura unfolding, for cusp forms and for `f₁`, `f₂`

S69 stage 4(f)(ii)–(iii) (`docs/S69-RANKIN-SELBERG-P.md`). `integral_shimura_eq` takes two named
inputs: the strip integral of `|f ḡ| y^{k + σ}` is finite (`hfin`) and the coefficient series
`Σ |aₙ bₙ| (4πn)^{−(s + k − 1)} Γ(σ + k − 1)` converges (`hsum`). For cusp forms both follow from
coefficient bounds:

* `hfin` by the arithmetic–geometric mean inequality
  `|f||g| y^{k + σ} ≤ |f|² y^k y^{σ − 1/2} + |g|² y^{k+1} y^{σ − 1/2}` (`enorm_shimuraG_le`), whose two
  strip integrals are the Rankin–Selberg series of `f` and of `g` (`lintegral_strip_eq_tsum`), so
  `hfin` reduces to `Σ |aₙ|² n^{−(σ + k − 3/2)}` and `Σ |bₙ|² n^{−(σ + k − 1/2)}`
  (`lintegral_shimuraG_ne_top`);
* both those series and `hsum` converge for `σ > 5/2` by Hecke's bound `aₙ = O(n^{k/2})`
  (Mathlib's `CuspFormClass.qExpansion_isBigO`; `summable_norm_mul_coeff`).

`σ > 5/2` is not the sharp range, but it is enough: the identity on `Re s > 5/2` determines the
continuation (stage 5).

For `f₁ ∈ S₂(Γ₀(144), χ₁₂)` and `f₂ = η(2z)³η(6z)³ ∈ S₃(Γ₀(12), χ₋₃)`, raised to level 144
(TauCeti's `slash_scaleGL_mem_functionCharSpace_of_dvd` with `d = 1`), the character of the unfolding
is `η = χ₁₂ χ̄₋₃` on `(ℤ/144)ˣ` (`etaShimura`), which agrees with `χ₋₄` on integers prime to `6`
(`etaShimura_natCast`). The result is `integral_shimura_f1_f2`:

  `∫_{Γ₀(144)\ℍ} f₁ f̄₂ y³ · y^{−1} E(z, s) dμ
     = 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`   for `Re s > 5/2`,

and, by `ShimuraLink`, `E(z, s) = 144^{−s} · twistSeries (144 z) (r ↦ η(r₂)) s`
(`integral_shimura_f1_f2_twist`).
-/

@[expose] public section

open MeasureTheory Filter Asymptotics UpperHalfPlane ModularForm TauCeti TauCeti.ModularForm
open CongruenceSubgroup Complex
open scoped Real ComplexConjugate ENNReal Topology MatrixGroups

namespace TauTrack.PsiRankinSelberg.ShimuraInputs

open TauTrack.RankinSelberg StripPair ShimuraUnfold PairingWeight PrimitiveSplit

/-! ### Coefficient series from `O`-bounds -/

/-- `(1/(4πn))^t = O(n^{−t})`. -/
theorem isBigO_one_div_four_pi_rpow (t : ℝ) :
    (fun n : ℕ ↦ (1 / (4 * π * n)) ^ t) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-t) := by
  have h := (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-t)) atTop).const_mul_left ((4 * π) ^ (-t))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hn'.le, mul_inv,
    Real.rpow_neg (by positivity), Real.rpow_neg hn'.le]

/-- **Summability from coefficient bounds**: if `aₙ = O(n^{e₁})`, `bₙ = O(n^{e₂})` and
`e₁ + e₂ + 1 < t`, then `Σ |aₙ||bₙ| (4πn)^{−t} C` converges. -/
theorem summable_norm_mul_coeff {a b : ℕ → ℂ} {e₁ e₂ t : ℝ}
    (ha : a =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e₁) (hb : b =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e₂)
    (ht : e₁ + e₂ + 1 < t) (C : ℝ) :
    Summable fun n ↦ ‖a n‖ * ‖b n‖ * ((1 / (4 * π * n)) ^ t * C) := by
  have h := (ha.norm_left.mul hb.norm_left).mul (isBigO_one_div_four_pi_rpow t)
  have hs : Summable fun n : ℕ ↦ ‖a n‖ * ‖b n‖ * (1 / (4 * π * n)) ^ t := by
    refine summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (show e₁ + e₂ - t < -1 by linarith))
      (h.congr' EventuallyEq.rfl ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_add hn', ← Real.rpow_add hn', sub_eq_add_neg]
  exact (hs.mul_right C).congr fun n ↦ by ring

/-! ### Cusp forms of width one -/

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ}

/-- A cusp form for a group with period `1` is a `q`-series in the sense of `StripPair`. -/
theorem isQSeries_cuspForm (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (F : CuspForm Γ k) :
    IsQSeries F where
  per := SlashInvariantFormClass.periodic_comp_ofComplex F hΓ
  holo := ModularFormClass.holo F
  bdd := ModularFormClass.bdd_at_infty F

/-- A cusp form has no constant term. -/
theorem qExpansion_coeff_zero_cuspForm (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (F : CuspForm Γ k) :
    (qExpansion 1 F).coeff 0 = 0 := by
  rw [qExpansion_coeff_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero F one_pos hΓ)
    (SlashInvariantFormClass.periodic_comp_ofComplex F hΓ)]
  exact (CuspFormClass.zero_at_infty F).valueAtInfty_eq_zero

/-- **Hecke's bound at width one**: `aₙ = O(n^{k/2})`. -/
theorem coeff_isBigO (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ k) :
    (fun n ↦ (qExpansion 1 F).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) / 2) := by
  have h := CuspFormClass.qExpansion_isBigO F
  rwa [hw] at h

omit [Γ.IsArithmetic] in
theorem one_mem_strictPeriods (hw : Γ.strictWidthInfty = 1) : (1 : ℝ) ∈ Γ.strictPeriods := by
  have h := Subgroup.strictWidthInfty_mem_strictPeriods (𝒢 := Γ)
  rwa [hw] at h

/-! ### The strip input by the arithmetic–geometric mean -/

/-- **Pointwise AM–GM**: `|f||g| y^{k+1} y^{σ−1} ≤ |f|² y^k y^{σ−1/2} + |g|² y^{k+1} y^{σ−1/2}`. -/
theorem enorm_shimuraG_le {k : ℕ} (f g : ℍ → ℂ) (s : ℂ) (z : ℍ) :
    ‖shimuraG k f g s z‖ₑ ≤
      ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ (k : ℤ)) * imPow (s.re - 1 / 2) z +
        ENNReal.ofReal (‖g z‖ ^ 2 * z.im ^ ((k + 1 : ℕ) : ℤ)) * imPow (s.re - 1 / 2) z := by
  have hy := z.im_pos
  set a := ‖f z‖
  set b := ‖g z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hnorm : ‖shimuraG k f g s z‖ =
      a * b * z.im ^ (k + 1) * (z.im ^ (s.re - 1 / 2) / Real.sqrt z.im) := by
    rw [shimuraG, pairing, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_cpow_eq_rpow_re_of_pos hy,
      Real.sqrt_eq_rpow, ← Real.rpow_sub hy]
    congr 2
    simp only [Complex.sub_re, Complex.one_re]
    ring
  rw [← ofReal_norm, hnorm, imPow, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := z.im ^ (s.re - 1 / 2)
  have hw : 0 ≤ w := by positivity
  set r := Real.sqrt z.im
  have hr : 0 < r := Real.sqrt_pos.mpr hy
  have hr2 : z.im = r ^ 2 := (Real.sq_sqrt hy.le).symm
  simp only [zpow_natCast]
  rw [hr2]
  have key : a * b * r ≤ a ^ 2 + b ^ 2 * r ^ 2 := by
    nlinarith [sq_nonneg (a - b * r), mul_nonneg (mul_nonneg ha hb) hr.le]
  calc a * b * (r ^ 2) ^ (k + 1) * (w / r) = (r ^ 2) ^ k * w * (a * b * r) := by
        field_simp
        ring
    _ ≤ (r ^ 2) ^ k * w * (a ^ 2 + b ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = a ^ 2 * (r ^ 2) ^ k * w + b ^ 2 * (r ^ 2) ^ (k + 1) * w := by ring

theorem tsum_ofReal_ne_top {u : ℕ → ℝ} (hu : Summable u) (h0 : ∀ n, 0 ≤ u n) :
    ∑' n, ENNReal.ofReal (u n) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hu]
  exact ENNReal.ofReal_ne_top

theorem coeffTerm_nonneg (c : ℂ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 ≤ ‖c‖ ^ 2 * ((1 / (4 * π * n)) ^ t * Real.Gamma t) :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos ht).le)

/-- **The strip input from the two Rankin–Selberg series.** -/
theorem lintegral_shimuraG_ne_top {k : ℕ} (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (hΓ' : (1 : ℝ) ∈ Γ'.strictPeriods) (F : CuspForm Γ k) (G : CuspForm Γ' ((k + 1 : ℕ) : ℤ))
    {s : ℂ} (hk : 0 < s.re - 1 / 2 + k - 1)
    (hF : Summable fun n : ℕ ↦ ‖(qExpansion 1 F).coeff n‖ ^ 2 *
      ((1 / (4 * π * n)) ^ (s.re - 1 / 2 + k - 1) * Real.Gamma (s.re - 1 / 2 + k - 1)))
    (hG : Summable fun n : ℕ ↦ ‖(qExpansion 1 G).coeff n‖ ^ 2 *
      ((1 / (4 * π * n)) ^ (s.re - 1 / 2 + k) * Real.Gamma (s.re - 1 / 2 + k))) :
    ∫⁻ z in strip, ‖shimuraG k F G s z‖ₑ ≠ ⊤ := by
  have hσ1 : 0 < (s.re - 1 / 2) + (((k : ℕ) : ℤ) : ℝ) - 1 := by push_cast; linarith
  have hσ2 : 0 < (s.re - 1 / 2) + (((k + 1 : ℕ) : ℤ) : ℝ) - 1 := by push_cast; linarith
  have h1 := lintegral_strip_eq_tsum hΓ F hσ1
  have h2 := lintegral_strip_eq_tsum hΓ' G hσ2
  have hmeas : Measurable fun z : ℍ ↦
      ENNReal.ofReal (‖F z‖ ^ 2 * z.im ^ (k : ℤ)) * imPow (s.re - 1 / 2) z := by
    have hc : Continuous fun z : ℍ ↦ ‖F z‖ ^ 2 * z.im ^ (k : ℤ) :=
      ((ModularFormClass.continuous F).norm.pow 2).mul
        (UpperHalfPlane.continuous_im.zpow₀ _ fun z ↦ Or.inl z.im_pos.ne')
    exact (ENNReal.measurable_ofReal.comp hc.measurable).mul
      (ENNReal.measurable_ofReal.comp
        (UpperHalfPlane.continuous_im.measurable.pow_const (s.re - 1 / 2)))
  have hle : ∫⁻ z in strip, ‖shimuraG k F G s z‖ₑ ≤
      ∫⁻ z in strip, (ENNReal.ofReal (‖F z‖ ^ 2 * z.im ^ (k : ℤ)) * imPow (s.re - 1 / 2) z +
        ENNReal.ofReal (‖G z‖ ^ 2 * z.im ^ ((k + 1 : ℕ) : ℤ)) * imPow (s.re - 1 / 2) z) :=
    lintegral_mono fun z ↦ enorm_shimuraG_le (k := k) F G s z
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_add_left hmeas, h1, h2]
  have e1 : s.re - 1 / 2 + (((k : ℕ) : ℤ) : ℝ) - 1 = s.re - 1 / 2 + k - 1 := by push_cast; ring
  have e2 : s.re - 1 / 2 + (((k + 1 : ℕ) : ℤ) : ℝ) - 1 = s.re - 1 / 2 + k := by push_cast; ring
  rw [e1, e2]
  have hk' : 0 < s.re - 1 / 2 + k := by linarith
  have t1 := tsum_ofReal_ne_top hF fun n ↦ coeffTerm_nonneg ((qExpansion 1 F).coeff n) hk n
  have t2 := tsum_ofReal_ne_top hG fun n ↦ coeffTerm_nonneg ((qExpansion 1 G).coeff n) hk' n
  exact ENNReal.add_ne_top.mpr ⟨t1, t2⟩

/-! ### Both inputs from Hecke's bound, for `Re s > 5/2` -/

theorem summable_sq_coeff (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ k) {t : ℝ}
    (ht : (k : ℝ) + 1 < t) (C : ℝ) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 F).coeff n‖ ^ 2 * ((1 / (4 * π * n)) ^ t * C) := by
  have h := summable_norm_mul_coeff (coeff_isBigO hw F) (coeff_isBigO hw F)
    (show (k : ℝ) / 2 + (k : ℝ) / 2 + 1 < t by linarith) C
  exact h.congr fun n ↦ by ring

/-- **`hfin` for cusp forms of width one, `Re s > 5/2`.** -/
theorem lintegral_shimuraG_ne_top_of_width {k : ℕ} (hw : Γ.strictWidthInfty = 1)
    (hw' : Γ'.strictWidthInfty = 1) (F : CuspForm Γ k) (G : CuspForm Γ' ((k + 1 : ℕ) : ℤ))
    {s : ℂ} (hs : 5 / 2 < s.re) :
    ∫⁻ z in strip, ‖shimuraG k F G s z‖ₑ ≠ ⊤ :=
  lintegral_shimuraG_ne_top (one_mem_strictPeriods hw) (one_mem_strictPeriods hw') F G
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    (summable_sq_coeff hw F (by push_cast; linarith) _)
    (summable_sq_coeff hw' G (by push_cast; linarith) _)

/-- **`hsum` for cusp forms of width one, `Re s > 5/2`.** -/
theorem summable_shimura_coeff {k : ℕ} (hw : Γ.strictWidthInfty = 1)
    (hw' : Γ'.strictWidthInfty = 1) (F : CuspForm Γ k) (G : CuspForm Γ' ((k + 1 : ℕ) : ℤ))
    {s : ℂ} (hs : 5 / 2 < s.re) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 F).coeff n * conj ((qExpansion 1 G).coeff n)‖ *
      ((1 / (4 * π * n)) ^ (s + k - 1).re * Real.Gamma (s + k - 1).re) := by
  have ht : ((k : ℤ) : ℝ) / 2 + (((k + 1 : ℕ) : ℤ) : ℝ) / 2 + 1 < (s + k - 1).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    push_cast
    linarith
  have h := summable_norm_mul_coeff (coeff_isBigO hw F) (coeff_isBigO hw' G) ht
    (Real.Gamma (s + k - 1).re)
  exact h.congr fun n ↦ by rw [norm_mul, Complex.norm_conj]

/-! ### `f₁` and `f₂` at level `144` -/

section F1F2

open F1Form Eta26Form ThetaCoeffs Matrix.SpecialLinearGroup

theorem width_Gamma1 (N : ℕ) : ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty = 1 :=
  strictWidthInfty_Gamma1 N

/-- `f₁ ∈ M₂(Γ₀(144), χ₁₂)` as a function. -/
theorem f1Form_mem_functionCharSpace : ⇑f1Form ∈ functionCharSpace ((2 : ℕ) : ℤ) chiF :=
  (coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace 2 chiF f1Form).mpr
    f1Form_mem_cuspFormCharSpace

/-- The character of `f₂` read at level `144`: `u ↦ χ₋₃(u mod 12)`. -/
noncomputable abbrev psi144 : (ZMod 144)ˣ →* ℂˣ :=
  eta26Char.comp (ZMod.unitsMap (show 12 ∣ 144 by norm_num))

/-- **`f₂ ∈ M₃(Γ₀(144), χ₋₃)`**: the level-`12` form raised to level `144` (`d = 1`). -/
theorem eta26Form_mem_functionCharSpace :
    ⇑eta26Form ∈ functionCharSpace ((2 + 1 : ℕ) : ℤ) psi144 := by
  have h := slash_scaleGL_mem_functionCharSpace_of_dvd (d := 1) (M := 12) (N := 144)
    (by norm_num) ((coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace 3 eta26Char
      eta26Form).mpr eta26Form_mem_cuspFormCharSpace)
  rwa [scaleGL_one, SlashAction.slash_one] at h

theorem conj_psi144 (u : (ZMod 144)ˣ) : conj (psi144 u : ℂ) = psi144 u := by
  rw [MonoidHom.comp_apply, eta26Char_eq, map_intCast]

/-- **The character of the unfolding**, `η = χ₁₂ χ̄₋₃` on `(ℤ/144)ˣ`. -/
noncomputable def etaShimura : DirichletCharacter ℂ 144 :=
  MulChar.ofUnitHom (chiF * psi144)

theorem etaShimura_unit (u : (ZMod 144)ˣ) :
    etaShimura (u : ZMod 144) = chiF u * conj (psi144 u : ℂ) := by
  rw [etaShimura, MulChar.ofUnitHom_coe, conj_psi144]
  rfl

theorem coprime_144 {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) : Nat.Coprime n 144 := by
  have c2 : Nat.Coprime n 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have c3 : Nat.Coprime n 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  exact (show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 by norm_num) ▸
    Nat.Coprime.mul_right (c2.pow_right 4) (c3.pow_right 2)

/-- **`η = χ₋₄` on integers prime to `6`** (`χ₁₂ χ₋₃ = χ₋₄`, `ThetaCoeffs.chi12_mul_chiM3`). -/
theorem etaShimura_natCast {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    etaShimura (n : ZMod 144) = chiM4 n := by
  set u := ZMod.unitOfCoprime n (coprime_144 h2 h3)
  have hu : (u : ZMod 144) = n := ZMod.coe_unitOfCoprime n _
  rw [← hu, etaShimura_unit, conj_psi144, MonoidHom.comp_apply, eta26Char_eq,
    show chiF = charF rF1 (Or.inl rfl) from rfl, charF_eq, ZMod.unitsMap_val, hu,
    ZMod.cast_natCast (show 12 ∣ 144 by norm_num), ZMod.val_natCast, ZMod.val_natCast]
  have e12 : chi12 (n % 144) = chi12 n := by
    simp only [chi12, Nat.mod_mod_of_dvd n (show 12 ∣ 144 by norm_num)]
  have e3 : chiM3 (n % 12) = chiM3 n := by
    simp only [chiM3, Nat.mod_mod_of_dvd n (show 3 ∣ 12 by norm_num)]
  rw [e12, e3, ← chi12_mul_chiM3 n h2 h3]
  push_cast
  ring

/-- `η` vanishes on integers sharing a factor with `6`. -/
theorem etaShimura_natCast_eq_zero {n : ℕ} (h : ¬ Nat.Coprime n 6) :
    etaShimura (n : ZMod 144) = 0 := by
  refine MulChar.map_nonunit _ fun hu ↦ h ?_
  have h144 := (ZMod.isUnit_iff_coprime n 144).mp hu
  exact Nat.Coprime.coprime_dvd_right (show 6 ∣ 144 by norm_num) h144

/-- **The Shimura identity for `f₁`, `f₂`**: for `Re s > 5/2`,
`∫_{Γ₀(144)\ℍ} f₁ f̄₂ y³ · y^{−1} E(z, s) dμ = 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`. -/
theorem integral_shimura_f1_f2 {s : ℂ} (hs : 5 / 2 < s.re) :
    ∫ z in domainN 144, pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm z etaShimura s v =
      2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1)) := by
  have e : s + ((2 : ℕ) : ℂ) - 1 = s + 1 := by push_cast; ring
  have h := integral_shimura_eq (N := 144) (k := 2) f1Form_mem_functionCharSpace
    eta26Form_mem_functionCharSpace
    (isQSeries_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) f1Form)
    (isQSeries_cuspForm (one_mem_strictPeriods (width_Gamma1 12)) eta26Form)
    (qExpansion_coeff_zero_cuspForm (one_mem_strictPeriods (width_Gamma1 144)) f1Form)
    etaShimura etaShimura_unit (by linarith)
    (lintegral_shimuraG_ne_top_of_width (k := 2) (width_Gamma1 144) (width_Gamma1 12)
      f1Form eta26Form hs)
    (summable_shimura_coeff (k := 2) (width_Gamma1 144) (width_Gamma1 12) f1Form eta26Form hs)
  rw [e] at h
  exact h

/-- **The same with `E(z, s) = 144^{−s} · twistSeries (144 z) (r ↦ η(r₂)) s`** (`ShimuraLink`). -/
theorem integral_shimura_f1_f2_twist {s : ℂ} (hs : 5 / 2 < s.re) :
    ∫ z in domainN 144, pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ *
        (((144 : ℕ) : ℂ) ^ s)⁻¹ *
          TwistFE.twistSeries (ShimuraLink.scalePt 144 z) (fun r ↦ etaShimura r.2) s =
      2 * LSeries (fun m ↦ etaShimura m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 f1Form).coeff n * conj ((qExpansion 1 eta26Form).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + 1) * Gamma (s + 1)) := by
  have hfun : (fun z : ℍ ↦ pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ *
        (((144 : ℕ) : ℂ) ^ s)⁻¹ *
          TwistFE.twistSeries (ShimuraLink.scalePt 144 z) (fun r ↦ etaShimura r.2) s) =
      fun z ↦ pairing 2 f1Form eta26Form z * ((z.im : ℂ))⁻¹ *
        ∑' v, shimuraTerm z etaShimura s v := by
    funext z
    rw [ShimuraLink.tsum_shimuraTerm_eq_twistSeries]
    ring
  rw [hfun]
  exact integral_shimura_f1_f2 hs

end F1F2

end TauTrack.PsiRankinSelberg.ShimuraInputs
