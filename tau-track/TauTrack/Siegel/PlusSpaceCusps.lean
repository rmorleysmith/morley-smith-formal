module

public import TauTrack.Siegel.PlusSpace
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Kohnen's plus space of cusp forms, and the map from Jacobi cusp forms of index one

Stage 2 of an unpublished working note P2. `PlusCuspForm k` is the space `S⁺_{k−½}(Γ₀(4))` for even `k`,
given by a `q`-expansion `h = Σ_{N ≥ 1} c(N) q^N` with:
* the plus condition `c(N) = 0` unless `N ≡ 0, 3 (mod 4)`;
* the law `h(γz) = j(γ, z)^{2k−1} h(z)` on `Γ₀(4)`, with Tau Ceti's theta multiplier `j = θ(γz)/θ(z)`;
* vanishing at every cusp, in the form `‖h(γz)‖² / |cz + d|^{2k−1} → 0` at `i∞` for every
  `γ ∈ SL₂(ℤ)` (`normSlashSq`). This is `|h|γ|²` without choosing a square root of `cz + d`.

For a Jacobi cusp form `φ` of weight `k = 2m ≥ 4` and index 1, `h = Σ c(N)q^N` is such a form
(`toPlusCuspForm`), and `φ ↦ h` is injective (`toFun_eq_of_qser_discPart_eq`).

The cusp proof:
* Hecke's bound for Jacobi cusp forms (`norm_jc_le`) gives `|c(N)| ≤ B N^m`, hence
  `‖h(w)‖ ≤ K (Im w)^{−m} (1 + (Im w)^{−1})` (`norm_qser_le`).
* `‖h(γ′w)‖² = |c′w + d′|^{2k−1} ‖h(w)‖²` on `Γ₀(4)` (`norm_sq_qser_discPart_smul`).
* `γT^{4n}γ⁻¹ ∈ Γ₀(4)`, so `normSlashSq` has period 4 for every `γ` (`normSlashSq_T_four_mul_smul`).
* On the strip `|Re z| ≤ 2`, `Im z ≥ 1`, the growth bound gives `normSlashSq ≤ M / Im z`
  (`normSlashSq_le_of_strip`), which needs `m ≥ 2`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

/-! ## Growth of a `q`-series with coefficients `O(N^m)` -/

/-- `‖Σ b(N) q^N‖ ≤ B m! (2/π)^m v^{−m} (1 + v^{−1})` when `|b(N)| ≤ B N^m` and `b(N) = 0` for
`N ≤ 0`, at height `v = Im τ`. -/
theorem norm_qser_le {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {B : ℝ} {m : ℕ}
    (hB : ∀ n : ℤ, 1 ≤ n → ‖b n‖ ≤ B * (n : ℝ) ^ m) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖qser b τ‖ ≤ B * m.factorial * (2 / π) ^ m * τ.im⁻¹ ^ m * (1 + τ.im⁻¹) := by
  set v := τ.im with hv
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB 1 le_rfl)
    simpa using this
  set K := B * m.factorial * (2 / π) ^ m * v⁻¹ ^ m with hK
  set r := Real.exp (-(3 * π * v / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (show -(3 * π * v / 2) < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at this
  set f : ℤ → ℝ := fun n ↦ ‖b n‖ * Real.exp (-(2 * π * n * v)) with hf
  have hfs : Summable f := hb v hτ
  have hterm : ∀ n : ℕ, f n ≤ K * r ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hf, Nat.cast_zero, hb0 0 le_rfl, norm_zero, zero_mul, pow_zero, mul_one]
      positivity
    have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hbn := hB n h1
    have hpe := pow_mul_exp_le m (v := n * v) (by positivity)
    have e1 : Real.exp (-(2 * π * n * v)) =
        Real.exp (-(π * (n * v) / 2)) * Real.exp (n * (-(3 * π * v / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : (n : ℝ) ^ m = ((n : ℝ) * v) ^ m * v⁻¹ ^ m := by
      rw [mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ.ne', one_pow, mul_one]
    have hbn' : ‖b n‖ ≤ B * (n : ℝ) ^ m := by simpa using hbn
    calc f n = ‖b n‖ * Real.exp (-(2 * π * n * v)) := by simp [hf]
      _ ≤ B * (n : ℝ) ^ m * Real.exp (-(2 * π * n * v)) := by gcongr
      _ = B * (((n : ℝ) * v) ^ m * Real.exp (-(π * (n * v) / 2))) * v⁻¹ ^ m * r ^ n := by
          rw [e1, e2, hr, ← Real.exp_natCast_mul]; ring
      _ ≤ B * (m.factorial * (2 / π) ^ m) * v⁻¹ ^ m * r ^ n := by gcongr
      _ = K * r ^ n := by rw [hK]; ring
  have hneg : ∀ n : ℕ, f (-(n + 1 : ℤ)) = 0 := by
    intro n
    simp only [hf, hb0 _ (by omega : -((n : ℤ) + 1) ≤ 0), norm_zero, zero_mul]
  have hnorm : (fun n : ℤ ↦ ‖b n * cexp (2 * π * I * (n * τ))‖) = f := by
    funext n; rw [norm_mul, norm_cexp_qn]
  have hgeo : Summable fun n : ℕ ↦ K * r ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left K
  have hnat : Summable fun n : ℕ ↦ f n := hfs.comp_injective Nat.cast_injective
  have hnat' : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) :=
    hfs.comp_injective fun a b h ↦ by simpa using h
  have hinv : (1 - r)⁻¹ ≤ 1 + v⁻¹ := by
    have h1r : 0 < 1 - r := by linarith
    have hexp : 1 + v ≤ Real.exp (3 * π * v / 2) := by
      have := Real.add_one_le_exp (3 * π * v / 2)
      nlinarith [Real.pi_gt_three]
    have hrv : r * (1 + v) ≤ 1 := by
      have he : r * Real.exp (3 * π * v / 2) = 1 := by
        rw [hr, ← Real.exp_add]; simp
      calc r * (1 + v) ≤ r * Real.exp (3 * π * v / 2) := by gcongr
        _ = 1 := he
    rw [inv_eq_one_div, div_le_iff₀ h1r]
    have key : (1 + v⁻¹) * (1 - r) - 1 = v⁻¹ * (1 - r * (1 + v)) := by
      field_simp
      ring
    have := mul_nonneg (inv_pos.mpr hτ).le (sub_nonneg.mpr hrv)
    linarith
  calc ‖qser b τ‖ ≤ ∑' n : ℤ, ‖b n * cexp (2 * π * I * (n * τ))‖ := by
        refine norm_tsum_le_tsum_norm ?_
        rw [hnorm]; exact hfs
    _ = ∑' n : ℤ, f n := by rw [hnorm]
    _ = ∑' n : ℕ, f n + ∑' n : ℕ, f (-(n + 1 : ℤ)) := tsum_of_nat_of_neg_add_one hnat hnat'
    _ = ∑' n : ℕ, f n := by rw [tsum_congr hneg, tsum_zero, add_zero]
    _ ≤ ∑' n : ℕ, K * r ^ n := hnat.tsum_le_tsum hterm hgeo
    _ = K * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ K * (1 + v⁻¹) := by gcongr
    _ = _ := by rw [hK]

/-! ## `|f|_{k−½} γ|²` and its period -/

/-- `‖f(γz)‖² / |cz + d|^{2k−1}`: the square of `|f|_{k−½}γ|`, with no square root of `cz + d`. -/
noncomputable def normSlashSq (k : ℤ) (f : ℂ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) : ℝ :=
  ‖f (γ • z : ℍ)‖ ^ 2 / ‖(γ 1 0 : ℂ) * z + γ 1 1‖ ^ (2 * k - 1)

theorem coe_SL_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]

/-- **Period 4**: if `‖f(γ′w)‖² = |c′w + d′|^{2k−1}‖f(w)‖²` on `Γ₀(4)`, then for every `γ ∈ SL₂(ℤ)`,
`normSlashSq k f γ` is invariant under `z ↦ z + 4n`, because `γT^{4n}γ⁻¹ ∈ Γ₀(4)`. -/
theorem normSlashSq_T_four_mul_smul {k : ℤ} {f : ℂ → ℂ}
    (hf : ∀ γ' : SL(2, ℤ), γ' ∈ Gamma0 4 → ∀ w : ℍ,
      ‖f (γ' • w : ℍ)‖ ^ 2 = ‖(γ' 1 0 : ℂ) * w + γ' 1 1‖ ^ (2 * k - 1) * ‖f w‖ ^ 2)
    (γ : SL(2, ℤ)) (n : ℤ) (z : ℍ) :
    normSlashSq k f γ (ModularGroup.T ^ (4 * n) • z) = normSlashSq k f γ z := by
  set γ' : SL(2, ℤ) := γ * ModularGroup.T ^ (4 * n) * γ⁻¹ with hγ'
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have hγ'M : (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 4 * n; 0, 1] * !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] := by
    rw [hγ', Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ModularGroup.coe_T_zpow]
  have h10 : γ' 1 0 = -(4 * n) * γ 1 0 ^ 2 := by
    rw [hγ'M]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h11 : γ' 1 1 = 1 + 4 * n * γ 0 0 * γ 1 0 := by
    rw [hγ'M]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  have hmem : γ' ∈ Gamma0 4 :=
    mem_Gamma0_iff_dvd.mpr ⟨-(n * γ 1 0 ^ 2), by rw [h10]; push_cast; ring⟩
  have hact : γ' • (γ • z) = γ • (ModularGroup.T ^ (4 * n) • z) := by
    rw [← mul_smul, ← mul_smul, hγ', inv_mul_cancel_right]
  have hcoeT : ((ModularGroup.T ^ (4 * n) • z : ℍ) : ℂ) = z + ((4 * n : ℤ) : ℂ) :=
    ModularGroup.coe_T_zpow_smul_eq z
  have hD := den_ne_zero' hdet z.im_pos
  have hdetC : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdet
  have hden : ((γ' 1 0 : ℂ) * (γ • z : ℍ) + γ' 1 1) * ((γ 1 0 : ℂ) * z + γ 1 1) =
      (γ 1 0 : ℂ) * (ModularGroup.T ^ (4 * n) • z : ℍ) + γ 1 1 := by
    rw [h10, h11, coe_SL_smul, hcoeT, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
    push_cast
    linear_combination (4 * (n : ℂ) * γ 1 0) * hdetC
  have hne : ‖(γ' 1 0 : ℂ) * (γ • z : ℍ) + γ' 1 1‖ ^ (2 * k - 1) ≠ 0 :=
    zpow_ne_zero _ (norm_ne_zero_iff.mpr
      (den_ne_zero' (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ') (γ • z).im_pos))
  unfold normSlashSq
  rw [← hact, hf γ' hmem, ← hden, norm_mul, mul_zpow]
  field_simp

/-! ## The bound on a strip, and vanishing at every cusp -/

/-- On the strip `|Re z| ≤ 2`, `Im z ≥ 1`: `normSlashSq k f γ z ≤ M / Im z`, when
`‖f(w)‖ ≤ K v^{−m}(1 + v^{−1})` with `k = 2m ≥ 4`. -/
theorem normSlashSq_le_of_strip {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {f : ℂ → ℂ}
    {K : ℝ} (hgrow : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ K * w.im⁻¹ ^ m * (1 + w.im⁻¹))
    (γ : SL(2, ℤ)) :
    ∃ M : ℝ, ∀ z : ℍ, |z.re| ≤ 2 → 1 ≤ z.im → normSlashSq k f γ z ≤ M / z.im := by
  set C₁ : ℝ := 3 * |(γ 1 0 : ℝ)| + |(γ 1 1 : ℝ)| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨K ^ 2 * C₁ * (1 + C₁ ^ 2) ^ 2, fun z hx hy ↦ ?_⟩
  set y := z.im with hydef
  have hy0 : 0 < y := by linarith
  set D : ℂ := (γ 1 0 : ℂ) * z + γ 1 1 with hDdef
  set R := ‖D‖ with hRdef
  have hD : D ≠ 0 := den_ne_zero' (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ) z.im_pos
  have hR0 : 0 < R := norm_pos_iff.mpr hD
  have hRle : R ≤ C₁ * y := by
    have hz : ‖(z : ℂ)‖ ≤ |z.re| + y := by
      have := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
      rwa [show |(z : ℂ).im| = y from abs_of_pos z.im_pos] at this
    have hc0 : 0 ≤ |(γ 1 0 : ℝ)| := abs_nonneg _
    have hd0 : 0 ≤ |(γ 1 1 : ℝ)| := abs_nonneg _
    calc R ≤ ‖(γ 1 0 : ℂ) * z‖ + ‖(γ 1 1 : ℂ)‖ := norm_add_le _ _
      _ = |(γ 1 0 : ℝ)| * ‖(z : ℂ)‖ + |(γ 1 1 : ℝ)| := by
          rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      _ ≤ |(γ 1 0 : ℝ)| * (2 + y) + |(γ 1 1 : ℝ)| := by
          gcongr; linarith
      _ ≤ C₁ * y := by rw [hC₁]; nlinarith
  have him : (γ • z : ℍ).im = y / R ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_eq_norm_sq]
  set X := R ^ 2 / y with hXdef
  have hX0 : 0 < X := by positivity
  have hXy : X * y = R ^ 2 := div_mul_cancel₀ _ hy0.ne'
  have hfw : ‖f (γ • z : ℍ)‖ ≤ K * X ^ m * (1 + X) := by
    have h := hgrow (γ • z : ℍ) (γ • z).im_pos
    have e : ((γ • z : ℍ) : ℂ).im⁻¹ = X := by
      rw [UpperHalfPlane.coe_im, him, hXdef, inv_div]
    rwa [e] at h
  have hsq : ‖f (γ • z : ℍ)‖ ^ 2 ≤ K ^ 2 * X ^ (2 * m) * (1 + X) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfw 2
    calc _ ≤ (K * X ^ m * (1 + X)) ^ 2 := this
      _ = _ := by ring
  have hz : R ^ (2 * k - 1) = X ^ (2 * m) * y ^ (2 * m) / R := by
    rw [hkm, zpow_sub_one₀ hR0.ne', show 2 * (2 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← mul_pow, hXy, ← pow_mul, div_eq_mul_inv]
    ring_nf
  have hX1 : 1 + X ≤ (1 + C₁ ^ 2) * y := by
    have : X ≤ C₁ ^ 2 * y := by
      rw [hXdef, div_le_iff₀ hy0]
      nlinarith [hRle, hR0.le]
    nlinarith
  have hy4 : y ^ 4 ≤ y ^ (2 * m) := pow_le_pow_right₀ hy (by omega)
  have hns : normSlashSq k f γ z = ‖f (γ • z : ℍ)‖ ^ 2 / R ^ (2 * k - 1) := rfl
  rw [hns, hz, div_div_eq_mul_div]
  have hXm : 0 < X ^ (2 * m) := by positivity
  have hym : 0 < y ^ (2 * m) := by positivity
  calc ‖f (γ • z : ℍ)‖ ^ 2 * R / (X ^ (2 * m) * y ^ (2 * m))
      ≤ K ^ 2 * X ^ (2 * m) * (1 + X) ^ 2 * R / (X ^ (2 * m) * y ^ (2 * m)) := by gcongr
    _ = K ^ 2 * (1 + X) ^ 2 * R / y ^ (2 * m) := by field_simp
    _ ≤ K ^ 2 * ((1 + C₁ ^ 2) * y) ^ 2 * (C₁ * y) / y ^ (2 * m) := by gcongr
    _ = K ^ 2 * C₁ * (1 + C₁ ^ 2) ^ 2 * (y ^ 3 / y ^ (2 * m)) := by ring
    _ ≤ K ^ 2 * C₁ * (1 + C₁ ^ 2) ^ 2 * (1 / y) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ hym hy0]
        nlinarith
    _ = _ := by ring

/-- **Vanishing at every cusp**: `normSlashSq k f γ → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`, from the
norm law on `Γ₀(4)` and the growth bound, for `k = 2m ≥ 4`. -/
theorem tendsto_normSlashSq {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {f : ℂ → ℂ} {K : ℝ}
    (hf : ∀ γ' : SL(2, ℤ), γ' ∈ Gamma0 4 → ∀ w : ℍ,
      ‖f (γ' • w : ℍ)‖ ^ 2 = ‖(γ' 1 0 : ℂ) * w + γ' 1 1‖ ^ (2 * k - 1) * ‖f w‖ ^ 2)
    (hgrow : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ K * w.im⁻¹ ^ m * (1 + w.im⁻¹)) (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq k f γ) UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨M, hM⟩ := normSlashSq_le_of_strip hkm hm hgrow γ
  have hM' : ∀ z : ℍ, 1 ≤ z.im → normSlashSq k f γ z ≤ M / z.im := by
    intro z hz
    set n : ℤ := ⌊(z.re + 2) / 4⌋ with hn
    set z₀ : ℍ := ModularGroup.T ^ (4 * (-n)) • z with hz₀
    have hc : (z₀ : ℂ) = z + ((4 * -n : ℤ) : ℂ) := ModularGroup.coe_T_zpow_smul_eq z
    have hre : z₀.re = z.re - 4 * n := by
      change (z₀ : ℂ).re = _
      rw [hc]
      simp
      ring
    have him : z₀.im = z.im := by
      change (z₀ : ℂ).im = _
      rw [hc]
      simp
    have hstrip : |z₀.re| ≤ 2 := by
      have h1 := Int.floor_le ((z.re + 2) / 4)
      have h2 := Int.lt_floor_add_one ((z.re + 2) / 4)
      rw [hre, abs_le]
      constructor <;> linarith
    have hzz : ModularGroup.T ^ (4 * n) • z₀ = z := by
      rw [hz₀, ← mul_smul, ← zpow_add, show 4 * n + 4 * -n = 0 by ring, zpow_zero, one_smul]
    have hper := normSlashSq_T_four_mul_smul hf γ n z₀
    rw [hzz] at hper
    rw [hper, ← him]
    exact hM z₀ hstrip (him ▸ hz)
  have hlim : Tendsto (fun z : ℍ ↦ M / z.im) UpperHalfPlane.atImInfty (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun z ↦ div_nonneg (sq_nonneg _) (zpow_nonneg (norm_nonneg _) _)
  · exact (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz ↦ hM' z hz⟩

/-! ## Kohnen's plus space of cusp forms -/

/-- **`S⁺_{k−½}(Γ₀(4))`** for even `k`, by `q`-expansion `h = Σ c(N) q^N`:
* `c(N) = 0` for `N ≤ 0`, and the plus condition `c(N) = 0` unless `N ≡ 0, 3 (mod 4)`
  (Kohnen's `(−1)^{k−1} N ≡ 0, 1 (mod 4)` for even `k`);
* `h(γz) = j(γ, z)^{2k−1} h(z)` on `Γ₀(4)`, with the theta multiplier `j = θ(γz)/θ(z)`;
* `‖h(γz)‖² / |cz + d|^{2k−1} → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`.

Holomorphy on `ℍ` follows from the absolute convergence (`PlusCuspForm.differentiableOn`). -/
structure PlusCuspForm (k : ℤ) where
  /-- The coefficients `c(N)` of `h = Σ c(N) q^N`. -/
  coeff : ℤ → ℂ
  qsummable : QSummable coeff
  coeff_nonpos : ∀ N ≤ 0, coeff N = 0
  coeff_plus : ∀ N, coeff N ≠ 0 → N % 4 = 0 ∨ N % 4 = 3
  transform : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 4 → ∀ z : ℍ,
    qser coeff (γ • z : ℍ) = thetaAutomorphy γ z ^ (2 * k - 1) * qser coeff z
  zero_at_cusps : ∀ γ : SL(2, ℤ),
    Tendsto (normSlashSq k (qser coeff) γ) UpperHalfPlane.atImInfty (𝓝 0)

theorem PlusCuspForm.differentiableOn {k : ℤ} (h : PlusCuspForm k) :
    DifferentiableOn ℂ (qser h.coeff) {τ : ℂ | 0 < τ.im} :=
  differentiableOn_qser h.qsummable h.coeff_nonpos

/-! ## From Jacobi cusp forms of index one -/

variable {k : ℤ} {c₀ : ℤ → ℂ}

theorem qsummable_discPart (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    QSummable (discPart c₀) := by
  intro y hy
  have h := summable_norm_discPart φ hφ (τ := y * I) (by simpa using hy)
  refine h.congr fun N ↦ ?_
  rw [norm_mul, norm_cexp_qn]
  simp

/-- **Hecke's bound on the plus coefficients**: `|c(N)| ≤ B N^m` for `k = 2m`, from `norm_jc_le`. -/
theorem exists_norm_discPart_le {m : ℕ} (hkm : k = 2 * m) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    ∃ B : ℝ, ∀ N : ℤ, 1 ≤ N → ‖discPart c₀ N‖ ≤ B * (N : ℝ) ^ m := by
  obtain ⟨B, hB0, hB⟩ := norm_jc_le (by omega) hneg φ hφ
  refine ⟨B * Real.exp (π / 2), fun N hN ↦ ?_⟩
  unfold discPart
  split_ifs with h
  · obtain ⟨n, r, hnr⟩ : ∃ n r : ℤ, 4 * n - r ^ 2 = N := by
      rcases h with h | h
      · exact ⟨N / 4, 0, by omega⟩
      · exact ⟨(N + 1) / 4, 1, by omega⟩
    have h' := hB n r (by omega)
    rw [jc, hnr] at h'
    have e : ((N : ℤ) : ℝ) ^ ((k : ℝ) / 2) = (N : ℝ) ^ m := by
      rw [hkm]
      push_cast
      rw [show (2 * (m : ℝ)) / 2 = m by ring, Real.rpow_natCast]
    rwa [e] at h'
  · rw [norm_zero]
    positivity

/-- The norm form of the weight `k − ½` law: `‖h(γz)‖² = |cz + d|^{2k−1} ‖h(z)‖²` on `Γ₀(4)`. -/
theorem norm_sq_qser_discPart_smul (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hk : Even k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    ‖qser (discPart c₀) (γ • z : ℍ)‖ ^ 2 =
      ‖(γ 1 0 : ℂ) * z + γ 1 1‖ ^ (2 * k - 1) * ‖qser (discPart c₀) z‖ ^ 2 := by
  have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
  have hκn : ‖(kroneckerSym (-1) (γ 1 1) : ℂ)‖ = 1 := by
    have h := congrArg norm hκ
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hj2 : ‖thetaAutomorphy γ z‖ ^ 2 = ‖(γ 1 0 : ℂ) * z + γ 1 1‖ := by
    rw [← norm_pow, thetaAutomorphy_sq_eq_kroneckerSym_mul hγ z, norm_mul, hκn, one_mul]
  rw [qser_discPart_smul φ hφ hk hγ z, norm_mul, mul_pow, norm_zpow, ← hj2, ← zpow_natCast,
    ← zpow_mul, ← zpow_natCast (‖thetaAutomorphy γ z‖) 2, ← zpow_mul, mul_comm (2 * k - 1)]

/-- **`φ ↦ h` lands in the plus space**: for a Jacobi cusp form of weight `k = 2m ≥ 4` and index 1,
`h = Σ c(N) q^N` is in `S⁺_{k−½}(Γ₀(4))` (Eichler–Zagier, Theorem 5.4, for cusp forms). -/
noncomputable def toPlusCuspForm {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    PlusCuspForm k where
  coeff := discPart c₀
  qsummable := qsummable_discPart φ hφ
  coeff_nonpos := discPart_neg hneg
  coeff_plus N hN := by
    unfold discPart at hN
    split_ifs at hN with h
    · exact h
    · exact absurd rfl hN
  transform γ hγ z := qser_discPart_smul φ hφ ⟨m, by omega⟩ hγ z
  zero_at_cusps γ := by
    obtain ⟨B, hB⟩ := exists_norm_discPart_le hkm hneg φ hφ
    exact tendsto_normSlashSq hkm hm
      (fun γ' hγ' w ↦ norm_sq_qser_discPart_smul φ hφ ⟨m, by omega⟩ hγ' w)
      (K := B * m.factorial * (2 / π) ^ m)
      (fun w hw ↦ norm_qser_le (qsummable_discPart φ hφ) (discPart_neg hneg) hB hw) γ

theorem toPlusCuspForm_coeff {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    (toPlusCuspForm hkm hm hneg φ hφ).coeff = discPart c₀ := rfl

/-- **`φ ↦ h` is injective**: Jacobi cusp forms of index one with the same `h` on `ℍ` are equal on
`ℍ × ℂ`. -/
theorem toFun_eq_of_qser_discPart_eq {c₀' : ℤ → ℂ} (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hneg' : ∀ N ≤ 0, c₀' N = 0) (φ φ' : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hφ' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ'.toFun τ z))
    (heq : ∀ τ : ℂ, 0 < τ.im → qser (discPart c₀) τ = qser (discPart c₀') τ)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : φ.toFun τ z = φ'.toFun τ z := by
  have hc : ∀ N, discPart c₀ N = discPart c₀' N := by
    refine coef_eq_of_hasSum_one (g := qser (discPart c₀)) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · exact hasSum_qser (qsummable_discPart φ hφ) (discPart_neg hneg) hτ
    · rw [heq τ hτ]
      exact hasSum_qser (qsummable_discPart φ' hφ') (discPart_neg hneg') hτ
  have hjc : ∀ n r, jc c₀ n r = jc c₀' n r := fun n r ↦ by
    rw [← jc_discPart, ← jc_discPart c₀' n r]
    exact hc _
  have h1 := hφ τ hτ z
  simp only [hjc] at h1
  exact h1.unique (hφ' τ hτ z)

/-- **The example `φ_{10,1}`**: its `h = q³ + ⋯` is a plus cusp form of weight `19/2`. -/
noncomputable def phiTenPlus : PlusCuspForm 10 :=
  toPlusCuspForm (m := 5) (by norm_num) (by norm_num) phiC0_nonpos phiTenForm hasSum_jc_phiC0

theorem phiTenPlus_coeff_three : phiTenPlus.coeff 3 = 1 := by
  show discPart phiC0 3 = 1
  simp [discPart, phiC0_three]

end TauTrack.Siegel.PlusSpace
