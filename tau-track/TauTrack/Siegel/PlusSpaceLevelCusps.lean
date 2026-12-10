module

public import TauTrack.Siegel.PlusSpaceLevel
public import TauTrack.Siegel.PlusSpaceCusps
public import TauTrack.Siegel.JacobiBoundIndex
public import TauTrack.Siegel.CuspForm
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# `h` vanishes at every cusp of `Γ₀(4N)`

For a Jacobi cusp form `φ` of even weight `k = 2m ≥ 4` and index `N ≥ 1`, stage 4
(`PlusSpaceLevel.lean`) built `h = Σ c*(D) q^D` with the law of weight `k − ½` on `Γ₀(4N)`. Here `h` also
vanishes at every cusp, in stage 2's form `‖h(γz)‖²/|cz + d|^{2k−1} → 0` for every `γ ∈ SL₂(ℤ)`
(`tendsto_normSlashSq_cStar`). With the law, `h` is a cusp form of weight `k − ½` on `Γ₀(4N)`. No
primality of `N` is needed.

* `norm_coef_le_index` (`JacobiBoundIndex.lean`): Hecke's bound at index `N`.
* `exists_norm_cStar_le`: `c*(D)` is a sum of `2N` coefficients of discriminant `D`, so
  `|c*(D)| ≤ B D^m`. `cStar_eq_zero_of_cusp`: `c*(D) = 0` for `D ≤ 0`.
* `normSlashSq_T_mul_smul`: `normSlashSq` has period `L` when the norm law holds on `Γ₀(L)`, since
  `γT^{Ln}γ⁻¹ ∈ Γ₀(L)`. `normSlashSq_le_of_strip_width` and `tendsto_normSlashSq_level` are stage 2's
  strip argument with the strip `|Re z| ≤ L`.
* `tendsto_normSlashSq_fourierJacobi`: for a Siegel cusp form of degree two and even weight `k ≥ 4`,
  the `h` of every Fourier–Jacobi coefficient vanishes at every cusp of `Γ₀(4N)`.

P2 stage 4, open item (ii) at level `4N` (an unpublished working note).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

/-! ## Period `L`, and the strip `|Re z| ≤ A` -/

/-- **Period `L`**: if `‖f(γ′w)‖² = |c′w + d′|^{2k−1}‖f(w)‖²` on `Γ₀(L)`, then for every `γ ∈ SL₂(ℤ)`,
`normSlashSq k f γ` is invariant under `z ↦ z + Ln`, because `γT^{Ln}γ⁻¹ ∈ Γ₀(L)`. -/
theorem normSlashSq_T_mul_smul (L : ℕ) {k : ℤ} {f : ℂ → ℂ}
    (hf : ∀ γ' : SL(2, ℤ), γ' ∈ Gamma0 L → ∀ w : ℍ,
      ‖f (γ' • w : ℍ)‖ ^ 2 = ‖(γ' 1 0 : ℂ) * w + γ' 1 1‖ ^ (2 * k - 1) * ‖f w‖ ^ 2)
    (γ : SL(2, ℤ)) (n : ℤ) (z : ℍ) :
    normSlashSq k f γ (ModularGroup.T ^ ((L : ℤ) * n) • z) = normSlashSq k f γ z := by
  set γ' : SL(2, ℤ) := γ * ModularGroup.T ^ ((L : ℤ) * n) * γ⁻¹ with hγ'
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have hγ'M : (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (L : ℤ) * n; 0, 1] *
        !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] := by
    rw [hγ', Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ModularGroup.coe_T_zpow]
  have h10 : γ' 1 0 = -((L : ℤ) * n) * γ 1 0 ^ 2 := by
    rw [hγ'M]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h11 : γ' 1 1 = 1 + (L : ℤ) * n * γ 0 0 * γ 1 0 := by
    rw [hγ'M]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  have hmem : γ' ∈ Gamma0 L :=
    mem_Gamma0_iff_dvd.mpr ⟨-(n * γ 1 0 ^ 2), by rw [h10]; ring⟩
  have hact : γ' • (γ • z) = γ • (ModularGroup.T ^ ((L : ℤ) * n) • z) := by
    rw [← mul_smul, ← mul_smul, hγ', inv_mul_cancel_right]
  have hcoeT : ((ModularGroup.T ^ ((L : ℤ) * n) • z : ℍ) : ℂ) = z + (((L : ℤ) * n : ℤ) : ℂ) :=
    ModularGroup.coe_T_zpow_smul_eq z
  have hD := den_ne_zero' hdet z.im_pos
  have hdetC : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdet
  have hden : ((γ' 1 0 : ℂ) * (γ • z : ℍ) + γ' 1 1) * ((γ 1 0 : ℂ) * z + γ 1 1) =
      (γ 1 0 : ℂ) * (ModularGroup.T ^ ((L : ℤ) * n) • z : ℍ) + γ 1 1 := by
    rw [h10, h11, coe_SL_smul, hcoeT, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
    push_cast
    linear_combination ((L : ℂ) * n * γ 1 0) * hdetC
  have hne : ‖(γ' 1 0 : ℂ) * (γ • z : ℍ) + γ' 1 1‖ ^ (2 * k - 1) ≠ 0 :=
    zpow_ne_zero _ (norm_ne_zero_iff.mpr
      (den_ne_zero' (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ') (γ • z).im_pos))
  unfold normSlashSq
  rw [← hact, hf γ' hmem, ← hden, norm_mul, mul_zpow]
  field_simp

/-- On the strip `|Re z| ≤ A`, `Im z ≥ 1`: `normSlashSq k f γ z ≤ M / Im z`, when
`‖f(w)‖ ≤ K v^{−m}(1 + v^{−1})` with `k = 2m ≥ 4`. Stage 2's `normSlashSq_le_of_strip` is `A = 2`. -/
theorem normSlashSq_le_of_strip_width {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) {f : ℂ → ℂ}
    {K : ℝ} (hgrow : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ K * w.im⁻¹ ^ m * (1 + w.im⁻¹))
    (γ : SL(2, ℤ)) {A : ℝ} (hA : 0 ≤ A) :
    ∃ M : ℝ, ∀ z : ℍ, |z.re| ≤ A → 1 ≤ z.im → normSlashSq k f γ z ≤ M / z.im := by
  set C₁ : ℝ := (A + 1) * |(γ 1 0 : ℝ)| + |(γ 1 1 : ℝ)| with hC₁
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
      _ ≤ |(γ 1 0 : ℝ)| * (A + y) + |(γ 1 1 : ℝ)| := by
          gcongr; linarith
      _ ≤ C₁ * y := by
          rw [hC₁]
          nlinarith [mul_le_mul_of_nonneg_left hy (mul_nonneg hc0 hA),
            mul_le_mul_of_nonneg_left hy hd0]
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

/-- **Vanishing at every cusp, level `L`**: `normSlashSq k f γ → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`,
from the norm law on `Γ₀(L)` and the growth bound, for `k = 2m ≥ 4`. -/
theorem tendsto_normSlashSq_level (L : ℕ) [NeZero L] {k : ℤ} {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    {f : ℂ → ℂ} {K : ℝ}
    (hf : ∀ γ' : SL(2, ℤ), γ' ∈ Gamma0 L → ∀ w : ℍ,
      ‖f (γ' • w : ℍ)‖ ^ 2 = ‖(γ' 1 0 : ℂ) * w + γ' 1 1‖ ^ (2 * k - 1) * ‖f w‖ ^ 2)
    (hgrow : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ K * w.im⁻¹ ^ m * (1 + w.im⁻¹)) (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq k f γ) UpperHalfPlane.atImInfty (𝓝 0) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨M, hM⟩ := normSlashSq_le_of_strip_width hkm hm hgrow γ hL.le
  have hM' : ∀ z : ℍ, 1 ≤ z.im → normSlashSq k f γ z ≤ M / z.im := by
    intro z hz
    set n : ℤ := ⌊z.re / L⌋ with hn
    set z₀ : ℍ := ModularGroup.T ^ ((L : ℤ) * (-n)) • z with hz₀
    have hc : (z₀ : ℂ) = z + (((L : ℤ) * -n : ℤ) : ℂ) := ModularGroup.coe_T_zpow_smul_eq z
    have hre : z₀.re = z.re - L * n := by
      change (z₀ : ℂ).re = _
      rw [hc]
      simp
      ring
    have him : z₀.im = z.im := by
      change (z₀ : ℂ).im = _
      rw [hc]
      simp
    have hstrip : |z₀.re| ≤ L := by
      have h1 : (n : ℝ) * L ≤ z.re := by
        have := Int.floor_le (z.re / L)
        rwa [le_div_iff₀ hL] at this
      have h2 : z.re < ((n : ℝ) + 1) * L := by
        have := Int.lt_floor_add_one (z.re / L)
        rwa [div_lt_iff₀ hL] at this
      rw [hre, abs_le]
      constructor <;> nlinarith
    have hzz : ModularGroup.T ^ ((L : ℤ) * n) • z₀ = z := by
      rw [hz₀, ← mul_smul, ← zpow_add, show (L : ℤ) * n + (L : ℤ) * -n = 0 by ring, zpow_zero,
        one_smul]
    have hper := normSlashSq_T_mul_smul L hf γ n z₀
    rw [hzz] at hper
    rw [hper, ← him]
    exact hM z₀ hstrip (him ▸ hz)
  have hlim : Tendsto (fun z : ℍ ↦ M / z.im) UpperHalfPlane.atImInfty (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun z ↦ div_nonneg (sq_nonneg _) (zpow_nonneg (norm_nonneg _) _)
  · exact (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz ↦ hM' z hz⟩

/-! ## The coefficients `c*(D)` of a cusp form -/

variable {k : ℤ} (N : ℕ) [NeZero N]

/-- For a cusp form, `c*(D) = 0` when `D ≤ 0`: every term has discriminant `D`. -/
theorem cStar_eq_zero_of_cusp {c : ℤ → ℤ → ℂ}
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) {D : ℤ} (hD : D ≤ 0) :
    cStar N c D = 0 := by
  unfold cStar
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  split_ifs with h
  · apply hcusp
    have e := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
    linarith
  · rfl

/-- **Hecke's bound for `c*`**: `|c*(D)| ≤ B D^m` for `k = 2m`. Each of the `2N` terms is a coefficient
of discriminant `D` (`norm_coef_le_index`). -/
theorem exists_norm_cStar_le {m : ℕ} (hkm : k = 2 * m) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    ∃ B : ℝ, ∀ D : ℤ, 1 ≤ D → ‖cStar N c D‖ ≤ B * (D : ℝ) ^ m := by
  obtain ⟨B, hB0, hB⟩ := norm_coef_le_index N (by omega) φ hc hcusp
  refine ⟨2 * N * (B * Real.exp (π / (2 * N))), fun D hD ↦ ?_⟩
  have hterm : ∀ μ : ZMod (2 * N),
      ‖(if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
        c ((D + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0)‖ ≤
        B * Real.exp (π / (2 * N)) * (D : ℝ) ^ m := by
    intro μ
    split_ifs with h
    · have e := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
      have hdisc : 4 * (N : ℤ) * ((D + (μ.val : ℤ) ^ 2) / (4 * N)) - (μ.val : ℤ) ^ 2 = D := by
        linarith
      have h' := hB _ _ (by rw [hdisc]; exact hD)
      rw [hdisc] at h'
      have e2 : ((D : ℤ) : ℝ) ^ ((k : ℝ) / 2) = (D : ℝ) ^ m := by
        rw [hkm]
        push_cast
        rw [show (2 * (m : ℝ)) / 2 = m by ring, Real.rpow_natCast]
      rwa [e2] at h'
    · rw [norm_zero]
      have : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ D by omega)
      positivity
  calc ‖cStar N c D‖
      ≤ ∑ μ : ZMod (2 * N), ‖(if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
          c ((D + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : ZMod (2 * N), B * Real.exp (π / (2 * N)) * (D : ℝ) ^ m :=
        Finset.sum_le_sum fun μ _ ↦ hterm μ
    _ = 2 * N * (B * Real.exp (π / (2 * N))) * (D : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

theorem qsummable_cStar (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    QSummable (cStar N c) := by
  intro y hy
  have h := summable_norm_cStar N φ hc (τ := y * I) (by simpa using hy)
  refine h.congr fun D ↦ ?_
  rw [norm_mul, norm_cexp_qn]
  simp

/-- The norm form of the weight `k − ½` law on `Γ₀(4N)`: `‖h(γz)‖² = |cz + d|^{2k−1} ‖h(z)‖²`. -/
theorem norm_sq_qser_cStar_smul (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hk : Even k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) (z : ℍ) :
    ‖qser (cStar N c) (γ • z : ℍ)‖ ^ 2 =
      ‖(γ 1 0 : ℂ) * z + γ 1 1‖ ^ (2 * k - 1) * ‖qser (cStar N c) z‖ ^ 2 := by
  have h4N : ((4 * N : ℕ) : ℤ) ∣ γ 1 0 := mem_Gamma0_iff_dvd.mp hγ
  have h4N' : 4 * (N : ℤ) ∣ γ 1 0 := by exact_mod_cast h4N
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr (dvd_trans ⟨N, by push_cast; ring⟩ h4N')
  have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
  have hκn : ‖(kroneckerSym (-1) (γ 1 1) : ℂ)‖ = 1 := by
    have h := congrArg norm hκ
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hj2 : ‖thetaAutomorphy γ z‖ ^ 2 = ‖(γ 1 0 : ℂ) * z + γ 1 1‖ := by
    rw [← norm_pow, thetaAutomorphy_sq_eq_kroneckerSym_mul hγ4 z, norm_mul, hκn, one_mul]
  rw [qser_cStar_smul N φ hc hk hγ z, norm_mul, mul_pow, norm_zpow, ← hj2, ← zpow_natCast,
    ← zpow_mul, ← zpow_natCast (‖thetaAutomorphy γ z‖) 2, ← zpow_mul, mul_comm (2 * k - 1)]

/-! ## `h` vanishes at every cusp -/

/-- **`h` vanishes at every cusp of `Γ₀(4N)`**: for a Jacobi cusp form of weight `k = 2m ≥ 4` and
index `N`, `‖h(γz)‖²/|cz + d|^{2k−1} → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`. -/
theorem tendsto_normSlashSq_cStar {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (φ : JacobiForm k N)
    {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq k (qser (cStar N c)) γ) UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_norm_cStar_le N hkm φ hc hcusp
  have hgrow : ∀ w : ℂ, 0 < w.im → ‖qser (cStar N c) w‖ ≤
      (B * m.factorial * (2 / π) ^ m) * w.im⁻¹ ^ m * (1 + w.im⁻¹) := fun w hw ↦
    norm_qser_le (qsummable_cStar N φ hc) (fun D hD ↦ cStar_eq_zero_of_cusp N hcusp hD) hB hw
  have hk : Even k := ⟨m, by omega⟩
  exact tendsto_normSlashSq_level (4 * N) hkm hm
    (fun γ' hγ' w ↦ norm_sq_qser_cStar_smul N φ hc hk hγ' w) hgrow γ

/-- **Siegel cusp forms**: for `F` a cusp form of degree two and even weight `k = 2m ≥ 4`, the `h` of
the `N`-th Fourier–Jacobi coefficient vanishes at every cusp of `Γ₀(4N)`. The coefficient at
`(n, r/2; r/2, N)` vanishes when `4Nn − r² ≤ 0`, since the matrix is then not positive definite. -/
theorem tendsto_normSlashSq_fourierJacobi {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    (F : SiegelModularForm (Fin 2) k) (hF : F.IsCusp) (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq k (qser (cStar N fun n r ↦ F.coeff (fjMatrix N n r))) γ)
      UpperHalfPlane.atImInfty (𝓝 0) := by
  refine tendsto_normSlashSq_cStar N hkm hm (F.fourierJacobi N)
    (fun _ hτ z ↦ by exact hasSum_fjCoeff F N hτ z) (fun n r hD ↦ hF _ fun hpd ↦ ?_) γ
  have hdet := hpd.det_pos
  rw [Matrix.det_fin_two] at hdet
  simp only [fjMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at hdet
  have : ((4 * N * n - r ^ 2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hD
  push_cast at this hdet
  nlinarith

end TauTrack.Siegel.PlusSpace
