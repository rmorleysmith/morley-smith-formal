module

public import TauTrack.RankinSelberg.StripLIntegral
public import TauTrack.RankinSelberg.CosetSum
public import TauTrack.Haberland.VectorEichler
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import Mathlib.Tactic

/-!
# The Rankin–Selberg identity

For a level-one cusp form `f = ∑ aₙ qⁿ` of weight `k > 0` and real `σ > 1`, with `s = σ + k − 1`
and `E(z, σ) = ∑_{gcd(c, d) = 1} y^σ / |c z + d|^{2σ}` the coprime Eisenstein series
(`Zeros/CoprimeEisenstein.lean`),

**`∫_𝒟 |f(z)|² yᵏ E(z, σ) dμ = 2 Γ(s) ∑ₙ |aₙ|² (4πn)^{−s}`**   (`rankinSelberg`),

as an identity of extended nonnegative reals (both sides may a priori be infinite; the right side
is finite since `aₙ = O(n^{k/2})`).

The proof assembles the steps: `|f|² yᵏ` is invariant under `PSL(2, ℤ)` (`petersson_slash_SL`);
the unfolding (`lintegral_strip_eq_lintegral_fdo`) turns the integral over the strip into the
integral over `𝒟ᵒ` against the coset sum, which is `E(z, σ)/2` (`two_mul_tsum_imPow_coset`); and
the strip integral is `∑ |aₙ|² (4πn)^{−s} Γ(s)` (`lintegral_strip_eq_tsum`: Parseval in `x`, the
Gamma integral in `y`).

The identity is that of Rankin (Proc. Cambridge Philos. Soc. 35 (1939)) and Selberg (Arch. Math.
Naturvid. 43 (1940)); the references are recorded in `docs/batches/S41-progress.md`.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, step 6).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-- **`|f|² yᵏ` is invariant under `PSL(2, ℤ)`.** -/
theorem norm_sq_mul_im_zpow_smul (f : CuspForm 𝒮ℒ k) (g : PSL(2, ℤ)) (z : ℍ) :
    ‖f (g • z)‖ ^ 2 * (g • z).im ^ k = ‖f z‖ ^ 2 * z.im ^ k := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pslMk_smul]
  have h := UpperHalfPlane.petersson_slash_SL k ⇑f ⇑f γ z
  rw [TauTrack.Haberland.slash_SL_eq f γ, petersson_self_eq_ofReal,
    petersson_self_eq_ofReal] at h
  have h' := Complex.ofReal_injective h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  exact h'.symm

/-- **The Rankin–Selberg identity**: for `σ > 1`,
`∫_𝒟ᵒ |f|² yᵏ E(z, σ) dμ = 2 ∑ₙ |aₙ|² (4πn)^{−s} Γ(s)`, `s = σ + k − 1`. -/
theorem rankinSelberg (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (coprimeEisenstein σ z) =
      2 * ∑' n : ℕ, ENNReal.ofReal (‖(qExpansion 1 f).coeff n‖ ^ 2 *
        ((1 / (4 * π * n)) ^ (σ + k - 1) * Real.Gamma (σ + k - 1))) := by
  have hs : 0 < σ + k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [← lintegral_strip_eq_tsum one_mem_strictPeriods_SL f hs]
  have hcont : Continuous fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k :=
    ((ModularFormClass.continuous f).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.zpow₀ k fun z ↦ Or.inl z.im_ne_zero)
  rw [lintegral_strip_eq_lintegral_fdo (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k))
    (ENNReal.measurable_ofReal.comp hcont.measurable)
    (fun g z ↦ by rw [norm_sq_mul_im_zpow_smul]) σ]
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun isOpen_fdo.measurableSet fun z _ ↦ ?_
  rw [← two_mul_tsum_imPow_coset hσ z]
  ring

end TauTrack.RankinSelberg
