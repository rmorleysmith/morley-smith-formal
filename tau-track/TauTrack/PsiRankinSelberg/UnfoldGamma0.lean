module

public import TauTrack.RankinSelberg.Unfolding
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Unfolding against any subgroup containing `Γ∞`

S69 stage 4(a) (`docs/S69-RANKIN-SELBERG-P.md`). Let `H ≤ PSL(2, ℤ)` contain the stabiliser
`Γ∞ = ⟨T⟩` of the cusp `∞`, and let `s` be any fundamental domain for `H`. For every `1`-periodic
`G` on `ℍ`,

  `∫_{strip} G dμ = ∫_s Σ_{p ∈ H/Γ∞} G(p⁻¹ z) dμ`

(`lintegral_strip_eq_fd_tsum` for `G ≥ 0`; `integral_strip_eq_fd_tsum` for complex `G` with
`∫_{strip} ‖G‖ < ∞`). The proof: the translates `p⁻¹ s` tile a fundamental domain for `Γ∞`
(TauCeti's `subgroup_iUnion_out_inv_smul`, read in `PSL(2, ℤ)` through
`isFundamentalDomain_subgroupOf_iff`); so does the strip; the integrals of a `Γ∞`-invariant function
over two fundamental domains agree; and each translate moves back to `s`.

At `H = PSL(2, ℤ)` this is `RankinSelberg/Unfolding.lean`. At `H = Γ̄₀(N)` it is the unfolding step
of Shimura's integral, with `Γ∞ \ Γ₀(N)` in place of `Γ∞ \ SL(2, ℤ)`.
-/

@[expose] public section

open MeasureTheory UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open TauTrack.RankinSelberg CongruenceSubgroup
open scoped MatrixGroups Pointwise ENNReal

namespace TauTrack.PsiRankinSelberg.UnfoldGamma0

variable {H : Subgroup PSL(2, ℤ)}

/-- **The translates of a fundamental domain for `H` over `H/Γ∞` tile one for `Γ∞`.** -/
theorem isFundamentalDomain_GammaInf_iUnion (hH : GammaInf ≤ H) {s : Set ℍ}
    (hs : IsFundamentalDomain H s volume) :
    IsFundamentalDomain GammaInf
      (⋃ p : H ⧸ GammaInf.subgroupOf H, ((p.out : H))⁻¹ • s) volume := by
  have h := hs.subgroup_iUnion_out_inv_smul (GammaInf.subgroupOf H)
  rw [isFundamentalDomain_subgroupOf_iff, inf_of_le_left hH] at h
  exact h

theorem GammaInf_invariant {G : ℍ → ℂ} (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z)
    (g : GammaInf) (z : ℍ) : G (g • z) = G z := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  change G ((Tpsl ^ m) • z) = G z
  rw [Tpsl_zpow_smul, hG]

theorem GammaInf_invariant' {G : ℍ → ℝ≥0∞} (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z)
    (g : GammaInf) (z : ℍ) : G (g • z) = G z := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  change G ((Tpsl ^ m) • z) = G z
  rw [Tpsl_zpow_smul, hG]

/-- Distinct cosets give a.e.-disjoint translates. -/
theorem aedisjoint_out_inv_smul {s : Set ℍ} (hs : IsFundamentalDomain H s volume)
    {p p' : H ⧸ GammaInf.subgroupOf H} (hpp' : p ≠ p') :
    AEDisjoint volume (((p.out : H))⁻¹ • s) (((p'.out : H))⁻¹ • s) := by
  have hne : ((p.out : H))⁻¹ ≠ ((p'.out : H))⁻¹ := fun h ↦
    hpp' (by rw [← Quotient.out_eq p, ← Quotient.out_eq p', inv_inj.mp h])
  exact hs.aedisjoint hne

/-- Each translate of `s` moves back to `s`. -/
theorem setLIntegral_smul (G : ℍ → ℝ≥0∞) (g : H) (s : Set ℍ) :
    ∫⁻ z in g • s, G z = ∫⁻ z in s, G (g • z) := by
  rw [← Set.image_smul, ← (measurePreserving_smul g volume).setLIntegral_comp_emb
    (measurableEmbedding_const_smul g) G s]

theorem setIntegral_smul (G : ℍ → ℂ) (g : H) (s : Set ℍ) :
    ∫ z in g • s, G z = ∫ z in s, G (g • z) := by
  rw [← Set.image_smul, ← (measurePreserving_smul g volume).setIntegral_image_emb
    (measurableEmbedding_const_smul g) G s]

/-- **Unfolding, nonnegative form.** For `Γ∞ ≤ H`, a fundamental domain `s` for `H` and a
measurable `1`-periodic `G ≥ 0`,
`∫_{strip} G dμ = ∫_s Σ_{p ∈ H/Γ∞} G(p⁻¹ z) dμ`. -/
theorem lintegral_strip_eq_fd_tsum (hH : GammaInf ≤ H) {s : Set ℍ}
    (hs : IsFundamentalDomain H s volume) (G : ℍ → ℝ≥0∞) (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) :
    ∫⁻ z in strip, G z =
      ∫⁻ z in s, ∑' p : H ⧸ GammaInf.subgroupOf H, G (((p.out : H))⁻¹ • z) := by
  rw [isFundamentalDomain_strip.setLIntegral_eq (isFundamentalDomain_GammaInf_iUnion hH hs) G
      (GammaInf_invariant' hG),
    lintegral_iUnion₀ (fun p ↦ hs.nullMeasurableSet_smul _)
      (fun p p' hpp' ↦ aedisjoint_out_inv_smul hs hpp') G]
  simp only [setLIntegral_smul]
  exact (lintegral_tsum (f := fun (p : H ⧸ GammaInf.subgroupOf H) z ↦ G (((p.out : H))⁻¹ • z))
    fun p ↦ (hGm.comp (measurable_const_smul _)).aemeasurable).symm

/-- The unfolded sum of norms is the strip integral of the norm. -/
theorem lintegral_fd_tsum_norm (hH : GammaInf ≤ H) {s : Set ℍ}
    (hs : IsFundamentalDomain H s volume) {G : ℍ → ℂ} (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) :
    ∑' p : H ⧸ GammaInf.subgroupOf H, ∫⁻ z in s, ‖G (((p.out : H))⁻¹ • z)‖ₑ =
      ∫⁻ z in strip, ‖G z‖ₑ := by
  rw [lintegral_strip_eq_fd_tsum hH hs _ hGm.eNorm (fun n z ↦ by rw [hG])]
  exact (lintegral_tsum (f := fun (p : H ⧸ GammaInf.subgroupOf H) z ↦
    ‖G (((p.out : H))⁻¹ • z)‖ₑ) fun p ↦ (hGm.eNorm.comp (measurable_const_smul _)).aemeasurable).symm

/-- **Unfolding, complex form.** For `Γ∞ ≤ H`, a fundamental domain `s` for `H` and a measurable
`1`-periodic `G` with `∫_{strip} ‖G‖ < ∞`, the sum `Σ_{p ∈ H/Γ∞} G(p⁻¹ z)` converges absolutely for
almost every `z ∈ s`, and `∫_{strip} G dμ = ∫_s Σ_{p ∈ H/Γ∞} G(p⁻¹ z) dμ`. -/
theorem integral_strip_eq_fd_tsum (hH : GammaInf ≤ H) {s : Set ℍ}
    (hs : IsFundamentalDomain H s volume) {G : ℍ → ℂ} (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z)
    (hfin : ∫⁻ z in strip, ‖G z‖ₑ ≠ ⊤) :
    ∫ z in strip, G z =
      ∫ z in s, ∑' p : H ⧸ GammaInf.subgroupOf H, G (((p.out : H))⁻¹ • z) := by
  have hU := isFundamentalDomain_GammaInf_iUnion hH hs
  -- integrability on the union, from the strip
  have hint : IntegrableOn G (⋃ p : H ⧸ GammaInf.subgroupOf H, ((p.out : H))⁻¹ • s) volume := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← isFundamentalDomain_strip.setLIntegral_eq hU _
      (fun g z ↦ by simp only [GammaInf_invariant hG])]
    exact hfin.lt_top
  rw [isFundamentalDomain_strip.setIntegral_eq hU (GammaInf_invariant hG),
    integral_iUnion_ae (fun p ↦ hs.nullMeasurableSet_smul _)
      (fun p p' hpp' ↦ aedisjoint_out_inv_smul hs hpp') hint]
  simp only [setIntegral_smul]
  refine (integral_tsum (f := fun (p : H ⧸ GammaInf.subgroupOf H) z ↦ G (((p.out : H))⁻¹ • z))
    (fun p ↦ (hGm.comp (measurable_const_smul _)).aestronglyMeasurable) ?_).symm
  rw [lintegral_fd_tsum_norm hH hs hGm hG]
  exact hfin

/-! ### `Γ̄₀(N)` -/

/-- The image `Γ̄₀(N)` of `Γ₀(N)` in `PSL(2, ℤ)`. -/
noncomputable def Gamma0bar (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

theorem GammaInf_le_Gamma0bar (N : ℕ) : GammaInf ≤ Gamma0bar N := by
  rw [GammaInf, Subgroup.zpowers_le]
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T, ?_, rfl⟩
  rw [Gamma0_mem]
  simp [ModularGroup.T]

/-- **Unfolding at `Γ₀(N)`**, complex form, on TauCeti's tiling of a fundamental domain for
`Γ̄₀(N)` by translates of `𝒟ᵒ`. -/
theorem integral_strip_eq_Gamma0_tsum (N : ℕ) {G : ℍ → ℂ} (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z)
    (hfin : ∫⁻ z in strip, ‖G z‖ₑ ≠ ⊤) :
    ∫ z in strip, G z =
      ∫ z in ⋃ q : PSL(2, ℤ) ⧸ Gamma0bar N, ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ),
        ∑' p : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N),
          G (((p.out : Gamma0bar N))⁻¹ • z) :=
  integral_strip_eq_fd_tsum (GammaInf_le_Gamma0bar N)
    (isFundamentalDomain_iUnion_out_inv_smul_fdo _) hGm hG hfin

end TauTrack.PsiRankinSelberg.UnfoldGamma0
