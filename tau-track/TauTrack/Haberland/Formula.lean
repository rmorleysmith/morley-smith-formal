module

public import TauTrack.Haberland.TopDecay
public import TauTrack.Haberland.PeterssonPlane
import Mathlib.Tactic

/-!
# Haberland's formula

For level-one cusp forms `f`, `g` of weight `k = w + 2`, `w` even, with period polynomials
`r_f`, `r_g` (TauCeti's `periodPolynomial`),

**`6 (−2i)^{w+1} ⟨g, f⟩ = conj {r̄_f, r_g}`**   (`haberland`),

where `⟨g, f⟩ = ∫_𝒟 conj(g) f yᵏ dx dy / y²` is TauCeti's `peterssonInner k 𝒟 g f` (the Petersson
product `(f, g)` of Paşol–Popa), `{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩` is the bracket of
`TauTrack.Cohomology.bracket`, and `r̄_f` has conjugated coefficients. Since
`(−2i)^{w+1} = −(2i)^{k−1} = C_k` for `w` even, this is Haberland's formula in the form of
Paşol–Popa, arXiv 1202.5802, Theorem 3.2(a): `6 C_k (f, g) = ⟨ρ_f ∣ (T − T⁻¹), ρ̄_g⟩`.

## The proof

* Green's theorem for the boundary form `G dz̄`, `G = −Φ_f ḡ`, on the truncated fundamental domain
  `{|x| ≤ 1/2, √(1 − x²) ≤ y ≤ √(1 − x²) + T}` (`green_boundaryG`), written as the image of the
  rectangle `[−1/2, 1/2] × [0, T]` under the shear `(u, v) ↦ (u, √(1 − u²) + v)`. The shear
  preserves area (`measurePreserving_shear`), so the rectangle integral is the integral over the
  truncated domain (`setIntegral_Icc_shear`).
* As `T → ∞` the truncated domains increase to the fundamental domain, the area integral tends to
  the Petersson product (`PeterssonPlane`), and the top edge tends to `0` (`tendsto_topIntegral`).
* The arc: `6 ∫_arc G dz̄ = conj {r̄_f, r_g}` (`six_mul_integral_bottom`), from the reflection of
  the arc by `S` and the relations of the vector-valued Eichler integral at `i` and `ρ`.

Part of S34(c) in `docs/ROADMAP.md`; it removes the block on the polarization of S31(b).
-/

@[expose] public section

open Complex MvPolynomial MulOpposite OnePoint Matrix.SpecialLinearGroup ModularGroup Set Filter
  MeasureTheory
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols TauTrack.Cohomology
open scoped MatrixGroups ModularForm ComplexConjugate Topology

namespace TauTrack.Haberland

variable {k : ℤ} {w : ℕ}

/-! ## The shear preserves area -/

/-- The shear by the arc, as a measurable equivalence of the plane. -/
noncomputable def shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := shear arcHeight
  invFun p := (p.1, p.2 - arcHeight p.1)
  left_inv p := by simp [shear]
  right_inv p := by simp [shear]
  measurable_toFun :=
    measurable_fst.prodMk ((continuous_arcHeight.measurable.comp measurable_fst).add measurable_snd)
  measurable_invFun :=
    measurable_fst.prodMk (measurable_snd.sub (continuous_arcHeight.measurable.comp measurable_fst))

theorem coe_shearEquiv : ⇑shearEquiv = shear arcHeight := rfl

/-- **The shear preserves area.** -/
theorem measurePreserving_shear : MeasurePreserving (shear arcHeight) volume volume := by
  rw [Measure.volume_eq_prod]
  have h := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun u y ↦ arcHeight u + y)
    ((continuous_arcHeight.measurable.comp measurable_fst).add measurable_snd)
    (Eventually.of_forall fun u ↦
      Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) (arcHeight u))
  exact h

/-- The truncated fundamental domain `{|x| ≤ 1/2, √(1 − x²) ≤ y ≤ √(1 − x²) + T}`. -/
def fdTrunc (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ arcHeight p.1 ≤ p.2 ∧ p.2 ≤ arcHeight p.1 + T}

theorem measurableSet_fdTrunc (T : ℝ) : MeasurableSet (fdTrunc T) := by
  have hh : Measurable fun p : ℝ × ℝ ↦ arcHeight p.1 :=
    continuous_arcHeight.measurable.comp measurable_fst
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le hh measurable_snd).inter
      (measurableSet_le measurable_snd (hh.add measurable_const)))

theorem shear_preimage_fdTrunc (T : ℝ) :
    shear arcHeight ⁻¹' fdTrunc T = Icc ((-(1 / 2) : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), T) := by
  ext p
  simp only [mem_preimage, fdTrunc, shear, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩

/-- The rectangle integral of a function of the sheared point is the integral over the truncated
fundamental domain. -/
theorem setIntegral_Icc_shear (Ψ : ℝ × ℝ → ℂ) (T : ℝ) :
    ∫ p in Icc ((-(1 / 2) : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), T), Ψ (shear arcHeight p) =
      ∫ q in fdTrunc T, Ψ q := by
  rw [← shear_preimage_fdTrunc]
  exact measurePreserving_shear.setIntegral_preimage_emb shearEquiv.measurableEmbedding Ψ _

theorem fdTrunc_mono : Monotone fdTrunc := fun _ _ hST _ ⟨h1, h2, h3⟩ ↦
  ⟨h1, h2, h3.trans (by linarith)⟩

theorem iUnion_fdTrunc : ⋃ n : ℕ, fdTrunc n = fdPlane := by
  ext p
  simp only [mem_iUnion, fdTrunc, fdPlane, mem_ofPred_eq]
  constructor
  · rintro ⟨n, h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (p.2 - arcHeight p.1)
    exact ⟨n, h1, h2, by linarith⟩

/-! ## The area integrand and the Petersson product -/

/-- The area integrand `f ḡ (z̄ − z)ʷ` at the point `z = x + iy`. -/
noncomputable def areaIntegrand (w : ℕ) (f g : ℍ → ℂ) (q : ℝ × ℝ) : ℂ :=
  f (ofComplex (toC q)) * conj (g (ofComplex (toC q))) * (conj (toC q) - toC q) ^ w

/-- On the fundamental domain the area integrand is `(−2i)ʷ` times the plane form of the
Petersson integrand of `(g, f)`. -/
theorem areaIntegrand_eq (f g : CuspForm 𝒮ℒ ((w : ℤ) + 2)) {q : ℝ × ℝ} (hq : q ∈ fdPlane) :
    areaIntegrand w f g q =
      (-2 * I) ^ w * planeIntegrand (fun τ ↦ petersson ((w : ℤ) + 2) g f τ) q := by
  have hpos : 0 < q.2 := (arcHeight_pos (sq_lt_one_of_mem_Icc hq.1)).trans_le hq.2
  have him : (toC q).im = q.2 := by simp [toC_apply]
  have hτ : ((ofComplex (toC q) : ℍ) : ℂ) = toC q := by
    rw [ofComplex_apply_of_im_pos (by rw [him]; exact hpos)]
  have hτim : (ofComplex (toC q)).im = q.2 := by
    rw [← UpperHalfPlane.coe_im, hτ, him]
  have hconj : conj (toC q) - toC q = -2 * I * q.2 := by
    apply Complex.ext <;> simp [toC_apply]
    ring
  rw [areaIntegrand, planeIntegrand, petersson, hτim, hconj]
  have hq2 : (q.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hz : ((q.2 : ℝ) : ℂ) ^ ((w : ℤ) + 2) = (q.2 : ℂ) ^ (w + 2) := by
    rw [show ((w : ℤ) + 2) = ((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hz]
  field_simp
  ring

/-- The area integrand is integrable over the fundamental domain. -/
theorem integrableOn_areaIntegrand (f g : CuspForm 𝒮ℒ ((w : ℤ) + 2)) :
    IntegrableOn (areaIntegrand w f g) fdPlane := by
  have h := (integrableOn_fd_iff (fun τ ↦ petersson ((w : ℤ) + 2) g f τ)).mp
    (integrableOn_petersson_fd_left ((w : ℤ) + 2) 𝒮ℒ g f)
  have h2 : IntegrableOn (fun q ↦ (-2 * I) ^ w *
      planeIntegrand (fun τ ↦ petersson ((w : ℤ) + 2) g f τ) q) fdPlane := h.const_mul _
  exact h2.congr_fun (fun q hq ↦ (areaIntegrand_eq f g hq).symm) measurableSet_fdPlane

/-- The area integral over the fundamental domain is the Petersson product. -/
theorem setIntegral_areaIntegrand (f g : CuspForm 𝒮ℒ ((w : ℤ) + 2)) :
    ∫ q in fdPlane, areaIntegrand w f g q =
      (-2 * I) ^ w * UpperHalfPlane.peterssonInner ((w : ℤ) + 2) ModularGroup.fd g f := by
  rw [setIntegral_congr_fun measurableSet_fdPlane fun q hq ↦ areaIntegrand_eq f g hq,
    integral_const_mul, UpperHalfPlane.peterssonInner_def, setIntegral_fd]

/-! ## Haberland's formula -/

/-- **Haberland's formula.** For level-one cusp forms `f`, `g` of weight `w + 2`, `w` even,

`6 (−2i)^{w+1} ⟨g, f⟩ = conj {r̄_f, r_g}`,

with `⟨g, f⟩ = ∫_𝒟 conj(g) f yᵏ dμ` TauCeti's Petersson product over the standard fundamental
domain, `r_f`, `r_g` the period polynomials, `r̄_f` the conjugate of `r_f`, and
`{P, Q} = ⟨P ∣ T − P ∣ T⁻¹, Q⟩`. -/
theorem haberland (hw : Even w) (f g : CuspForm 𝒮ℒ ((w : ℤ) + 2)) :
    6 * (-2 * I) ^ (w + 1) * UpperHalfPlane.peterssonInner ((w : ℤ) + 2) ModularGroup.fd g f =
      conj (bracket ℂ w (binaryConj w (periodPolynomial rfl f)) (periodPolynomial rfl g)) := by
  set B := ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
    (1 - ((deriv arcHeight u : ℝ) : ℂ) * I) * boundaryG w f g (arcPt u) with hB
  -- Green on each truncated domain
  have hgreen : ∀ n : ℕ, -2 * I * ∫ q in fdTrunc n, areaIntegrand w f g q =
      B - topIntegral w f g n := by
    intro n
    rw [← integral_const_mul, ← setIntegral_Icc_shear (fun q ↦ -2 * I * areaIntegrand w f g q),
      ← green_boundaryG rfl f g (Nat.cast_nonneg n)]
    rfl
  -- the limits
  have hlim1 : Tendsto (fun n : ℕ ↦ -2 * I * ∫ q in fdTrunc n, areaIntegrand w f g q) atTop
      (𝓝 (-2 * I * ∫ q in fdPlane, areaIntegrand w f g q)) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (f := areaIntegrand w f g)
      (fun n : ℕ ↦ measurableSet_fdTrunc n) (fdTrunc_mono.comp Nat.mono_cast)
      (by rw [iUnion_fdTrunc]; exact integrableOn_areaIntegrand f g)
    rw [iUnion_fdTrunc] at h
    exact h.const_mul _
  have hlim2 : Tendsto (fun n : ℕ ↦ B - topIntegral w f g n) atTop (𝓝 (B - 0)) :=
    tendsto_const_nhds.sub ((tendsto_topIntegral f g).comp tendsto_natCast_atTop_atTop)
  have hmain : -2 * I * ∫ q in fdPlane, areaIntegrand w f g q = B := by
    rw [sub_zero] at hlim2
    exact tendsto_nhds_unique (hlim1.congr fun n ↦ hgreen n) hlim2
  rw [setIntegral_areaIntegrand] at hmain
  rw [← six_mul_integral_bottom rfl hw f g, ← hB, ← hmain]
  ring

end TauTrack.Haberland
