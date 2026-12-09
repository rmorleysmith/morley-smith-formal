module

public import TauTrack.PsiRankinSelberg.PrimitiveSplit
public import TauTrack.PsiRankinSelberg.PairingWeight
public import TauTrack.PsiRankinSelberg.StripPair

/-!
# Shimura's unfolding at `Γ₀(N)`

S69 stage 4, assembled (`docs/S69-RANKIN-SELBERG-P.md`). Let `f` have weight `k` and character
`χ`, `g` weight `k + 1` and character `ψ`, on `Γ₀(N)`, both `q`-series with `a₀(f) = 0`, and let
`η` be the Dirichlet character modulo `N` with `η(u) = χ(u) ψ̄(u)`. Put
`H = f ḡ y^{k+1}` (`PairingWeight.pairing`, weight `−1` and character `η`) and
`E(z, s) = Σ_{v ∈ ℤ²} [N ∣ c] η(d) (c z̄ + d) (|cz + d|²/y)^{−s}` (`PrimitiveSplit.shimuraTerm`).

**Pointwise** (`pairing_mul_shimuraTerm`): for a primitive `v = (c, d)` with `N ∣ c` and `γ_v` with
bottom row `v`, `H(z) y^{−1} T(v) = H(γ_v z) Im(γ_v z)^{s−1}`. The character `η(d)` cancels the
character of `H`, and `(c z̄ + d)` cancels its weight `−1`.

**Unfolding** (`integral_shimura_eq`): for `Re s > 3/2`, over TauCeti's fundamental domain `D_N`
of `Γ̄₀(N)`,

  `∫_{D_N} H(z) y^{−1} E(z, s) dμ = 2 L(2s − 1, η) Σ aₙ \bar bₙ (4πn)^{−(s+k−1)} Γ(s + k − 1)`,

assuming `∫_{strip} |H| y^{Re s − 1} dμ < ∞` and the summability of the right side. The steps are
`PrimitiveSplit.tsum_shimuraTerm_eq` (sort by gcd), `CosetPairs.tsum_coset_eq_half_pairs_complex`
(pairs to cosets), `UnfoldGamma0.integral_strip_eq_Gamma0_tsum` (unfold), and
`StripPair.integral_strip_mul_conj` (Parseval and the Mellin transform).
-/

@[expose] public section

open Complex MeasureTheory UpperHalfPlane ModularGroup CongruenceSubgroup TauCeti
open TauCeti.ModularForm
open TauTrack.RankinSelberg TauTrack.PsiRankinSelberg.TwistTheta TauTrack.PsiRankinSelberg.UnfoldGamma0
  TauTrack.PsiRankinSelberg.CosetPairs TauTrack.PsiRankinSelberg.PrimitiveSplit TauTrack.PsiRankinSelberg.PairingWeight
  TauTrack.PsiRankinSelberg.StripPair
open scoped MatrixGroups ComplexConjugate Real Pointwise

namespace TauTrack.PsiRankinSelberg.ShimuraUnfold

theorem qf_eq_normSq (z : ℍ) (c d : ℤ) :
    qf z c d = Complex.normSq ((c : ℂ) * z + d) / z.im := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  rw [qf, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

theorem pf_eq_conj (z : ℍ) (c d : ℤ) : pf z c d = conj ((c : ℂ) * z + d) := by
  rw [pf_eq]
  simp

/-- `(y/n)^{s−1} = (y/n)^s · n/y` and `(y/n)^s = ((n/y)^s)⁻¹` for `n, y > 0`. -/
theorem cpow_ratio {y n : ℝ} (hy : 0 < y) (hn : 0 < n) (s : ℂ) :
    (((y / n : ℝ) : ℂ) ^ (s - 1)) = ((n / y : ℝ) : ℂ) * (((n / y : ℝ) : ℂ) ^ s)⁻¹ := by
  have h1 : ((y / n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hy hn).ne'
  rw [Complex.cpow_sub _ _ h1, Complex.cpow_one,
    show ((y / n : ℝ) : ℂ) = ((n / y : ℝ) : ℂ)⁻¹ by push_cast; field_simp,
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (div_pos hn hy).le]
      exact Real.pi_pos.ne)]
  field_simp

variable {N : ℕ} [NeZero N]

/-- **The pointwise identity**: for a pair `v = (c, d)`, `(c, d) = 1`, `N ∣ c`, with
`γ_v ∈ Γ₀(N)` of bottom row `v`, `H(z) y^{−1} T(v) = H(γ_v z) Im(γ_v z)^{s−1}`. -/
theorem pairing_mul_shimuraTerm {k : ℕ} {χ ψ : (ZMod N)ˣ →* ℂˣ} {f g : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) (hg : g ∈ functionCharSpace (k + 1 : ℕ) ψ)
    (η : DirichletCharacter ℂ N) (hη : ∀ u : (ZMod N)ˣ, η (u : ZMod N) = χ u * conj (ψ u : ℂ))
    (s : ℂ) (v : PairsN N) (z : ℍ) :
    pairing k f g z * ((z.im : ℂ))⁻¹ * shimuraTerm z η s (v.1 : Fin 2 → ℤ) =
      pairing k f g (pairLift v.1 • z) * (((pairLift v.1 • z).im : ℝ) : ℂ) ^ (s - 1) := by
  set γ : Gamma0 N := ⟨pairLift v.1, pairLift_mem v⟩ with hγ
  have hrow := pairLift_row v.1
  have hc : (pairLift v.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (v.1 : Fin 2 → ℤ) 0 := congrFun hrow 0
  have hd : (pairLift v.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (v.1 : Fin 2 → ℤ) 1 := congrFun hrow 1
  set D : ℂ := denom (pairLift v.1 : SL(2, ℤ)) z with hD
  have hD0 : D ≠ 0 := denom_ne_zero _ z
  have hDv : D = (((v.1 : Fin 2 → ℤ) 0 : ℤ) : ℂ) * z + (((v.1 : Fin 2 → ℤ) 1 : ℤ) : ℂ) := by
    rw [hD, ModularGroup.denom_apply, hc, hd]
  have hnorm : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD0
  have hy := z.im_pos
  -- the character
  have hu : (((Gamma0Map N).toHomUnits γ : (ZMod N)ˣ) : ZMod N) =
      (((v.1 : Fin 2 → ℤ) 1 : ℤ) : ZMod N) := by
    rw [MonoidHom.coe_toHomUnits]
    change ((pairLift v.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod N) = _
    rw [hd]
  have hηd : η (((v.1 : Fin 2 → ℤ) 1 : ℤ) : ZMod N) = chiAt χ γ * conj (chiAt ψ γ) := by
    rw [← hu, hη]
  -- the two sides
  have hT : shimuraTerm z η s (v.1 : Fin 2 → ℤ) =
      chiAt χ γ * conj (chiAt ψ γ) * conj D / ((Complex.normSq D / z.im : ℝ) : ℂ) ^ s := by
    unfold shimuraTerm
    simp only [v.2, ↓reduceIte]
    rw [hηd, pf_eq_conj, qf_eq_normSq, ← hDv]
  have hP := pairing_smul hf hg γ z
  rw [hT, show pairLift v.1 • z = (γ : SL(2, ℤ)) • z from rfl, hP,
    ModularGroup.im_smul_eq_div_normSq, ← hD, cpow_ratio hy hnorm s]
  have hnD : ((Complex.normSq D : ℝ) : ℂ) = D * conj D := Complex.mul_conj D |>.symm
  have hcD : conj D ≠ 0 := (map_ne_zero _).mpr hD0
  have hyc : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpow : ((Complex.normSq D / z.im : ℝ) : ℂ) ^ s ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact (Complex.ofReal_ne_zero.mpr (div_pos hnorm hy).ne') h.1
  rw [Complex.ofReal_div, hnD]
  rw [Complex.ofReal_div, hnD] at hpow
  field_simp

/-! ### The unfolding -/

theorem _root_.TauTrack.PsiRankinSelberg.StripPair.IsQSeries.vadd {f : ℍ → ℂ} (hf : IsQSeries f) (n : ℤ) (z : ℍ) :
    f ((n : ℝ) +ᵥ z) = f z := by
  have h := hf.per.int_mul n (z : ℂ)
  simp only [Function.comp_apply, mul_one, ofComplex_apply] at h
  rw [← h]
  congr 1
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos (by simpa using z.im_pos), UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- TauCeti's fundamental domain for `Γ̄₀(N)`: translates of `𝒟ᵒ`. -/
noncomputable abbrev domainN (N : ℕ) : Set ℍ :=
  ⋃ q : PSL(2, ℤ) ⧸ Gamma0bar N, ((q.out : PSL(2, ℤ)))⁻¹ • (fdo : Set ℍ)

/-- The unfolded integrand `G(w) = H(w) Im(w)^{s−1}`. -/
noncomputable def shimuraG (k : ℕ) (f g : ℍ → ℂ) (s : ℂ) (w : ℍ) : ℂ :=
  pairing k f g w * ((w.im : ℝ) : ℂ) ^ (s - 1)

theorem shimuraG_vadd {k : ℕ} {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g) (s : ℂ)
    (n : ℤ) (z : ℍ) : shimuraG k f g s ((n : ℝ) +ᵥ z) = shimuraG k f g s z := by
  simp only [shimuraG, pairing, hf.vadd, hg.vadd, UpperHalfPlane.vadd_im]

theorem measurable_shimuraG {k : ℕ} {f g : ℍ → ℂ} (hf : IsQSeries f) (hg : IsQSeries g)
    (s : ℂ) : Measurable (shimuraG k f g s) := by
  have hfc := (MDifferentiable.continuous hf.holo).measurable
  have hgc := (MDifferentiable.continuous hg.holo).measurable
  have him : Measurable fun w : ℍ ↦ w.im := UpperHalfPlane.continuous_im.measurable
  unfold shimuraG pairing
  exact ((hfc.mul (Complex.continuous_conj.measurable.comp hgc)).mul
    (Complex.measurable_ofReal.comp (him.pow_const _))).mul
    ((Complex.measurable_ofReal.comp him).pow_const _)

theorem shimuraG_eq {k : ℕ} (f g : ℍ → ℂ) (s : ℂ) (w : ℍ) :
    shimuraG k f g s w = f w * conj (g w) * ((w.im : ℂ) ^ ((s + k - 1) + 1)) := by
  have hy : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_pos.ne'
  rw [shimuraG, pairing, mul_assoc, show (s + k - 1) + 1 = (s - 1) + ((k + 1 : ℕ) : ℂ) by
    push_cast; ring, Complex.cpow_add _ _ hy, Complex.cpow_natCast]
  push_cast
  ring

/-- **Shimura's unfolding at `Γ₀(N)`.** -/
theorem integral_shimura_eq {k : ℕ} {χ ψ : (ZMod N)ˣ →* ℂˣ} {f g : ℍ → ℂ}
    (hfχ : f ∈ functionCharSpace k χ) (hgψ : g ∈ functionCharSpace (k + 1 : ℕ) ψ)
    (hf : IsQSeries f) (hg : IsQSeries g) (ha0 : (qExpansion 1 f).coeff 0 = 0)
    (η : DirichletCharacter ℂ N) (hη : ∀ u : (ZMod N)ˣ, η (u : ZMod N) = χ u * conj (ψ u : ℂ))
    {s : ℂ} (hs : 3 / 2 < s.re)
    (hfin : ∫⁻ z in strip, ‖shimuraG k f g s z‖ₑ ≠ ⊤)
    (hsum : Summable fun n : ℕ ↦ ‖(qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n)‖ *
      ((1 / (4 * π * n)) ^ (s + k - 1).re * Real.Gamma (s + k - 1).re)) :
    ∫ z in domainN N, pairing k f g z * ((z.im : ℂ))⁻¹ * ∑' v, shimuraTerm z η s v =
      2 * LSeries (fun m ↦ η m) (2 * s - 1) *
        ∑' n : ℕ, (qExpansion 1 f).coeff n * conj ((qExpansion 1 g).coeff n) *
          ((1 / (4 * π * n : ℝ) : ℂ) ^ (s + k - 1) * Gamma (s + k - 1)) := by
  have hG := shimuraG_vadd (k := k) hf hg s
  -- pointwise: the series is `2 L(2s − 1, η)` times the coset sum
  have hpt : ∀ z : ℍ, pairing k f g z * ((z.im : ℂ))⁻¹ * ∑' v, shimuraTerm z η s v =
      2 * LSeries (fun m ↦ η m) (2 * s - 1) *
        ∑' p : Gamma0bar N ⧸ GammaInf.subgroupOf (Gamma0bar N),
          shimuraG k f g s (((p.out : Gamma0bar N))⁻¹ • z) := by
    intro z
    have hsv : Summable fun v : PairsN N ↦ shimuraG k f g s (pairLift v.1 • z) := by
      have h := ((summable_shimuraTerm z η s hs).comp_injective
        (i := fun v : PairsN N ↦ (v.1 : Fin 2 → ℤ))
        (Subtype.val_injective.comp Subtype.val_injective)).mul_left
        (pairing k f g z * ((z.im : ℂ))⁻¹)
      refine h.congr fun v ↦ ?_
      simp only [Function.comp_apply]
      rw [pairing_mul_shimuraTerm hfχ hgψ η hη s v z, shimuraG]
    rw [tsum_shimuraTerm_eq z η s hs, mul_left_comm, ← tsum_mul_left,
      show (∑' v : PairsN N, pairing k f g z * ((z.im : ℂ))⁻¹ * shimuraTerm z η s (v.1 : Fin 2 → ℤ))
        = ∑' v : PairsN N, shimuraG k f g s (pairLift v.1 • z) from tsum_congr fun v ↦ by
          rw [pairing_mul_shimuraTerm hfχ hgψ η hη s v z, shimuraG],
      ← tsum_coset_eq_half_pairs_complex hG z hsv]
    ring
  rw [setIntegral_congr_fun (show MeasurableSet (domainN N) from MeasurableSet.iUnion fun q ↦
      isOpen_fdo.measurableSet.const_smul _) fun z _ ↦ hpt z, integral_const_mul,
    ← integral_strip_eq_Gamma0_tsum N (measurable_shimuraG hf hg s) hG hfin]
  have hint : IntegrableOn (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1)))
      strip := by
    have hm : Measurable fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1)) := by
      rw [show (fun z : ℍ ↦ f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1))) =
        shimuraG k f g s from funext fun w ↦ (shimuraG_eq f g s w).symm]
      exact measurable_shimuraG hf hg s
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp only [← shimuraG_eq]
    exact hfin.lt_top
  rw [show (fun z ↦ shimuraG k f g s z) = fun z : ℍ ↦
      f z * conj (g z) * ((z.im : ℂ) ^ ((s + k - 1) + 1)) from funext (shimuraG_eq f g s),
    integral_strip_mul_conj hf hg ha0 (by simp; linarith) hint hsum]

end TauTrack.PsiRankinSelberg.ShimuraUnfold
