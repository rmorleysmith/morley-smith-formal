module

public import TauTrack.Siegel.PlusSpaceLevelSqfree
public import TauTrack.Siegel.PlusSpaceLevelCusps
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.Analysis.Complex.Sqrt

/-!
# The image at squarefree index: `S⁺_{k−½}(Γ₀(4N)) → J^cusp_{k,N}`

Stage 4, open item (i) of an unpublished working note P2: the converse of `toPlusCuspFormLevel`
(stage 4 and `PlusSpaceLevelCusps.lean`) for every squarefree `N`.

Let `h = Σ c(D) q^D` have weight `k − ½` on `Γ₀(4N)` with the theta multiplier (`k` even), vanish at the
cusps, and satisfy the plus condition `c(D) = 0` unless `−D` is a square mod `4N`. Put
`h_μ(τ) = Σ_{D ≡ −μ² (4N)} c(D)/m(μ) e(Dτ/4N)` for `μ mod 2N`, with `m(μ) = #{ν mod 2N : ν² ≡ μ² (4N)}`
(`rootCount`; `1` or `2` at prime `N`), and `θ_μ(τ, z) = Σ_{r ≡ μ (2N)} e(r²τ/4N + rz)`. Then
`φ = Σ_μ h_μ θ_μ` is a Jacobi cusp form of weight `k` and index `N` with coefficients
`c(4Nn − r²)/m(r)`, which depend only on the discriminant (`jcLevel_disc`); `h ↦ φ ↦ h` is the identity,
and `φ ↦ h ↦ φ` is the identity on forms whose coefficients depend only on the discriminant (all forms
at prime `N`). For squarefree `N` those are the forms fixed by the Atkin–Lehner involutions `W_d`.

**The `S`-law of `(h_μ)`** is the whole content:
`h_μ(−1/τ) = τ^k (−2Niτ)^{−1/2} Σ_ν e(μν/2N) h_ν(τ)`. It comes from `Γ₀(4N)` alone:
* `γ = (a b; 4N d) ∈ Γ₀(4N)` sends `(τ − d)/4N` to `(−1/τ + a)/4N`, so
  `Σ_μ e(−aμ²/4N) h_μ(−1/τ) = j^{2k−1} Σ_μ e(dμ²/4N) h_μ(τ)`, one relation for each `a` prime to `4N`;
* completing the square turns the candidate right side into `C·gauss(−a)·Σ_μ e(dμ²/4N) h_μ(τ)`;
* the constant is read off from `θ(τ) = Σ q^{r²}` at the same `γ`: its own index-`N` decomposition
  and Poisson summation give `(−2Niτ)^{1/2} = gauss(−a)·j`, with `θ ≠ 0` on `ℍ`;
* for `N` an odd prime the rank lemma (`PlusSpaceLevelRank.lean`) turns the relations into the
  `S`-law; for `N` odd and squarefree its analogue (`PlusSpaceLevelSqfree.lean`) does, once the defect
  is shown to depend only on `μ² mod 4N` (`sDefect_congr`, by `ν ↦ εν` with `ε² ≡ 1 (4N)`);
* for `N = 2M`, `M` odd, the relations give only `X_μ = 0` for odd `μ` and `X_{μ+N} = X_μ`
  (`rank_two_mul`). The `T`-laws and `−1/τ + 1 = −1/x`, `x = −1/(τ − 1) − 1`, give
  `(h_μ + h_{μ+N})(−1/τ)` from `(h_μ − h_{μ+N})(−1/x)`; the double sum collapses to the Gauss sum over
  odd residues (`sum_one_sub_neg_one_pow_phase4N`), and the branch identity
  `(−2Nix)^{1/2}(−2Niw)^{1/2} = (1 + i)√N (−2Niτ)^{1/2}` (`cpow_half_mul_cpow_half_level`) closes it
  (`sDefect_add_shift_eq_zero`). The value `Σ_{μ mod 2N} e(μ²/4N) = (1 + i)√N` (`gauss4N_one`) is read
  off from Shimura's theta multiplier (TauCeti's `thetaAutomorphy_eq_of_mem_Gamma0`) at
  `γ = (−1 0; 4N −1)`. At `N = 2` this was done by hand first (`hComp_two_S_add`).

Not here: non-squarefree `N`, where the inverse of `φ ↦ h` must separate `μ` in one class of
`μ² mod 4N` through the `S`-law. `N = 4` is done in `PlusSpaceLevelFour.lean` (the Fricke component and
the `S²` argument of `PlusSpaceComponents.lean`); `N = 8, 9, 12, …` are open. Exact numerics
(`scripts/numerics/s72_plus_space_composite.py`) give `dim J^{W,cusp}_{k,N} = dim S⁺_{k−½}(Γ₀(4N))` with
`φ ↦ h` onto, for `N = 4, 6, 8, 9, 10, 12, 15`.

The classical statement is Eichler–Zagier (1985), Theorem 5.6, proved there by dimension formulas;
the `Γ₀(4N)` argument is C. H. Kim (Bull. LMS 2006) and Cho–Choie (arXiv:1002.1528, §3). Using `θ` to
supply the Gauss sum is the route taken here.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

variable (N : ℕ)

/-! ## Residues mod `2N` -/

/-- `ℤ/2N × ℤ ≃ ℤ`, `(μ, s) ↦ μ + 2Ns`. -/
def zmodIntEquiv [NeZero N] : ZMod (2 * N) × ℤ ≃ ℤ where
  toFun p := p.1.val + 2 * N * p.2
  invFun r := ((r : ZMod (2 * N)), (r - ((r : ZMod (2 * N)).val : ℤ)) / (2 * N))
  left_inv p := by
    have hc : (((p.1.val : ℤ) + 2 * N * p.2 : ℤ) : ZMod (2 * N)) = p.1 := by
      push_cast
      rw [show (2 * (N : ZMod (2 * N))) = 0 by exact_mod_cast ZMod.natCast_self (2 * N)]
      simp
    have h2N : (2 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
    simp only [hc]
    rw [show (p.1.val : ℤ) + 2 * N * p.2 - p.1.val = 2 * N * p.2 by ring,
      Int.mul_ediv_cancel_left _ h2N]
  right_inv r := by
    have hd := two_mul_dvd_val_sub N (μ := (r : ZMod (2 * N))) (x := r) rfl
    have := Int.mul_ediv_cancel' ((dvd_neg.mpr hd).trans (by rw [neg_sub]))
    simp only
    linarith

/-- **Splitting a series over `ℤ` by residues mod `2N`.** -/
theorem eq_sum_zmod_of_hasSum [NeZero N] {f : ℤ → ℂ} {A : ℂ} (hf : HasSum f A)
    {B : ZMod (2 * N) → ℂ} (hB : ∀ μ : ZMod (2 * N), HasSum (fun s : ℤ ↦ f (μ.val + 2 * N * s)) (B μ)) :
    A = ∑ μ : ZMod (2 * N), B μ := by
  have h1 := ((zmodIntEquiv N).hasSum_iff).mpr hf
  have h2 := h1.prod_fiberwise fun μ ↦ hB μ
  exact h2.unique (hasSum_fintype B)

/-! ## The theta functions `θ_μ` of index `N` -/

/-- The term `e(r²τ/4N + rz)`. -/
noncomputable def thetaIndexTerm (r : ℤ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * ((r : ℂ) ^ 2 * τ / (4 * N) + r * z))

/-- `θ_μ(τ, z) = Σ_{r ≡ μ (2N)} e(r²τ/4N + rz) = e(μ²τ/4N + μz) ϑ(μτ + 2Nz, 2Nτ)`. -/
noncomputable def thetaIndex (μ : ℤ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z)) *
    jacobiTheta₂ (μ * τ + 2 * N * z) (2 * N * τ)

theorem im_two_mul_natCast_pos [NeZero N] {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * (N : ℂ) * τ).im := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (2 * (N : ℂ) * τ).im = 2 * N * τ.im := by simp
  rw [this]; positivity

theorem hasSum_thetaIndex [NeZero N] (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun s : ℤ ↦ thetaIndexTerm N (μ + 2 * N * s) τ z) (thetaIndex N μ τ z) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := (hasSum_jacobiTheta₂_term (μ * τ + 2 * N * z) (im_two_mul_natCast_pos N hτ)).mul_left
    (cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z)))
  unfold thetaIndex
  convert h using 1
  funext s
  unfold thetaIndexTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem phase4N_two_mul_congr [NeZero N] (μ : ZMod (2 * N)) (s ν : ℤ) :
    phase4N N (2 * (μ.val : ℤ) * ν) = phase4N N (2 * ((μ.val : ℤ) + 2 * N * s) * ν) :=
  phase4N_congr N ⟨-(s * ν), by ring⟩

theorem phase4N_sq_add_congr [NeZero N] (μ : ZMod (2 * N)) (s t : ℤ) :
    phase4N N (t * (μ.val : ℤ) ^ 2) = phase4N N (t * ((μ.val : ℤ) + 2 * N * s) ^ 2) := by
  apply phase4N_congr
  rw [← mul_sub]
  exact (four_mul_dvd_sq_sub_sq N ⟨-s, by ring⟩).mul_left t

/-- **The twisted sum**: `Σ_{μ mod 2N} e(μν/2N) θ_μ(τ, z) = ϑ(z + ν/2N, τ/2N)`. -/
theorem jacobiTheta₂_eq_sum_thetaIndex [NeZero N] (ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z + ν / (2 * N)) (τ / (2 * N)) =
      ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν) * thetaIndex N μ.val τ z := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : 0 < (τ / (2 * N)).im := by
    have : (τ / (2 * N)).im = τ.im / (2 * N) := by
      rw [show (2 * (N : ℂ)) = ((2 * N : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    rw [this]; positivity
  refine eq_sum_zmod_of_hasSum N (hasSum_jacobiTheta₂_term _ hh) fun μ ↦ ?_
  have h := (hasSum_thetaIndex N μ.val hτ z).mul_left (phase4N N (2 * μ.val * ν))
  convert h using 1
  funext s
  rw [phase4N_two_mul_congr N μ s ν]
  unfold jacobiTheta₂_term thetaIndexTerm phase4N
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem im_neg_inv_pos_level {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [Complex.div_im]
  simp only [neg_re, one_re, neg_im, one_im, neg_zero, zero_mul, zero_div, neg_mul, one_mul,
    zero_sub, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr hτ0)

/-- **The `S`-law of the thetas, twisted form**: from the functional equation of `ϑ`,
`Σ_{μ mod 2N} e(μν/2N) θ_μ(−1/τ, z/τ) = (−2Niτ)^{1/2} e(Nz²/τ) θ_ν(τ, z)`. -/
theorem sum_thetaIndex_S [NeZero N] (ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν) * thetaIndex N μ.val (-1 / τ) (z / τ) =
      (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (N * z ^ 2 / τ)) *
        thetaIndex N ν τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← jacobiTheta₂_eq_sum_thetaIndex N ν (im_neg_inv_pos_level hτ) (z / τ),
    show z / τ + ν / (2 * N) = (2 * N * z + ν * τ) / (2 * N * τ) by field_simp,
    show (-1 / τ) / (2 * N) = -1 / (2 * N * τ) by field_simp,
    jacobiTheta₂_S (im_two_mul_natCast_pos N hτ)]
  have e : cexp (π * I * (2 * N * z + ν * τ) ^ 2 / (2 * N * τ)) =
      cexp (2 * π * I * (N * z ^ 2 / τ)) * cexp (2 * π * I * ((ν : ℂ) ^ 2 * τ / (4 * N) + ν * z)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  unfold thetaIndex
  rw [e, show 2 * N * z + ν * τ = ν * τ + 2 * N * z by ring]
  ring

/-- **`θ` split by residues mod `2N`**: `θ((x + t)/4N) = Σ_{μ mod 2N} e(tμ²/4N) θ_μ(x, 0)`, with
`θ(y) = Σ_r e(r²y) = jacobiTheta(2y)`. -/
theorem jacobiTheta_eq_sum_thetaIndex [NeZero N] (t : ℤ) {x : ℂ} (hx : 0 < x.im) :
    jacobiTheta (2 * ((x + t) / (4 * N))) =
      ∑ μ : ZMod (2 * N), phase4N N (t * (μ.val : ℤ) ^ 2) * thetaIndex N μ.val x 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : 0 < (2 * ((x + t) / (4 * N))).im := by
    have : (2 * ((x + t) / (4 * N))).im = x.im / (2 * N) := by
      rw [show 2 * ((x + t) / (4 * N)) = (x + t) / ((2 * N : ℝ) : ℂ) by push_cast; field_simp; ring,
        Complex.div_ofReal_im]
      simp
    rw [this]; positivity
  rw [jacobiTheta_eq_jacobiTheta₂]
  refine eq_sum_zmod_of_hasSum N (hasSum_jacobiTheta₂_term _ hh) fun μ ↦ ?_
  have h := (hasSum_thetaIndex N μ.val hx 0).mul_left (phase4N N (t * (μ.val : ℤ) ^ 2))
  convert h using 1
  funext s
  rw [phase4N_sq_add_congr N μ s t]
  unfold jacobiTheta₂_term thetaIndexTerm phase4N
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ## Kohnen's plus space at level `4N` -/

/-- **Cusp forms in the plus space at level `4N`**: `h = Σ c(D) q^D` with
* `c(D) = 0` for `D ≤ 0`, and unless `−D` is a square mod `4N`;
* `h(γz) = j(γ, z)^{2k−1} h(z)` on `Γ₀(4N)`, with the theta multiplier `j = θ(γz)/θ(z)`;
* `‖h(γz)‖² / |cz + d|^{2k−1} → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`.

At `N = 1` this is `PlusCuspForm` (`PlusSpaceCusps.lean`). -/
structure PlusCuspFormLevel (N : ℕ) [NeZero N] (k : ℤ) where
  /-- The coefficients `c(D)` of `h = Σ c(D) q^D`. -/
  coeff : ℤ → ℂ
  qsummable : QSummable coeff
  coeff_nonpos : ∀ D ≤ 0, coeff D = 0
  coeff_plus : ∀ D, coeff D ≠ 0 → ∃ μ : ZMod (2 * N), (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0
  transform : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N) → ∀ z : ℍ,
    qser coeff (γ • z : ℍ) = thetaAutomorphy γ z ^ (2 * k - 1) * qser coeff z
  zero_at_cusps : ∀ γ : SL(2, ℤ),
    Tendsto (normSlashSq k (qser coeff) γ) UpperHalfPlane.atImInfty (𝓝 0)

variable {k : ℤ}

/-- **`φ ↦ h` at level `4N`**: a Jacobi cusp form of even weight `k = 2m ≥ 4` and index `N` gives a
plus cusp form of weight `k − ½` on `Γ₀(4N)` (stage 4 and `PlusSpaceLevelCusps.lean`). -/
noncomputable def toPlusCuspFormLevel [NeZero N] {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) : PlusCuspFormLevel N k where
  coeff := cStar N c
  qsummable := qsummable_cStar N φ hc
  coeff_nonpos := fun _ hD ↦ cStar_eq_zero_of_cusp N hcusp hD
  coeff_plus := fun D hD ↦ by
    by_contra hne
    push Not at hne
    exact hD (cStar_eq_zero N c hne)
  transform := fun _ hγ z ↦ qser_cStar_smul N φ hc ⟨m, by omega⟩ hγ z
  zero_at_cusps := tendsto_normSlashSq_cStar N hkm hm φ hc hcusp

theorem toPlusCuspFormLevel_coeff [NeZero N] {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    (toPlusCuspFormLevel N hkm hm φ hc hcusp).coeff = cStar N c := rfl

/-! ## Square classes mod `4N` -/

/-- `μ = −μ` in `ℤ/2N` iff `N ∣ μ`. -/
theorem eq_neg_iff_dvd_val [NeZero N] (μ : ZMod (2 * N)) : μ = -μ ↔ (N : ℤ) ∣ μ.val := by
  constructor
  · intro h
    have h0 : (((μ.val : ℤ) + μ.val : ℤ) : ZMod (2 * N)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      nth_rewrite 2 [h]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    push_cast at h0
    obtain ⟨l, hl⟩ := h0
    exact ⟨l, by linarith⟩
  · rintro ⟨l, hl⟩
    exact eq_neg_of_two_mul_dvd_add N ⟨l, by rw [hl]; ring⟩

theorem rootCount_neg_val [NeZero N] (μ : ZMod (2 * N)) :
    rootCount N (-μ).val = rootCount N μ.val := by
  have h4 := four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N (neg_val_cast N μ))
  rw [neg_sq] at h4
  exact rootCount_congr N h4

theorem emod_add_neg_val_sq [NeZero N] (D : ℤ) (μ : ZMod (2 * N)) :
    (D + ((-μ).val : ℤ) ^ 2) % (4 * N) = (D + (μ.val : ℤ) ^ 2) % (4 * N) := by
  have h4 := four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N (neg_val_cast N μ))
  rw [neg_sq] at h4
  refine Int.modEq_iff_dvd.mpr ?_
  rw [show D + (μ.val : ℤ) ^ 2 - (D + ((-μ).val : ℤ) ^ 2) =
    -(((-μ).val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2) by ring]
  exact dvd_neg.mpr h4

/-- **Each square class is hit `m(μ)` times**: if `−D ≡ μ₀² (4N)` then
`Σ_{μ mod 2N, μ² ≡ −D} 1/m(μ) = 1`, since every `μ` in the class has `m(μ) = m(μ₀)`, the size of the
class. -/
theorem sum_inv_rootCount [NeZero N] {D : ℤ} {μ₀ : ZMod (2 * N)}
    (h0 : (D + (μ₀.val : ℤ) ^ 2) % (4 * N) = 0) :
    ∑ μ : ZMod (2 * N), (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) =
      1 := by
  have hcls : ∀ μ : ZMod (2 * N), (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 ↔
      (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 := by
    intro μ
    constructor
    · intro h
      have := dvd_sub (Int.dvd_of_emod_eq_zero h) (Int.dvd_of_emod_eq_zero h0)
      convert this using 1
      ring
    · intro h
      apply Int.emod_eq_zero_of_dvd
      have := dvd_add (Int.dvd_of_emod_eq_zero h0) h
      convert this using 1
      ring
  have hterm : ∀ μ : ZMod (2 * N),
      (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) =
        (if (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 then 1 else 0) *
          (1 / rootCount N μ₀.val) := by
    intro μ
    by_cases hμ : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2
    · simp only [(hcls μ).mpr hμ, hμ, ↓reduceIte, one_mul, rootCount_congr N hμ]
    · simp only [show ¬ (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 from fun h ↦ hμ ((hcls μ).mp h), hμ,
        ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.sum_mul]
  exact mul_one_div_cancel (rootCount_ne_zero N _)

/-! ## The components `h_μ` -/

/-- `c` cut to `D ≡ −μ² (4N)` and divided by `m(μ)`. -/
noncomputable def levelPart [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) (D : ℤ) : ℂ :=
  if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then b D / rootCount N μ.val else 0

theorem norm_levelPart_le [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) (D : ℤ) :
    ‖levelPart N b μ D‖ ≤ ‖b D‖ := by
  unfold levelPart
  split_ifs
  · rw [norm_div]
    exact div_le_self (norm_nonneg _) (one_le_norm_rootCount N _)
  · simp

theorem qsummable_levelPart [NeZero N] {b : ℤ → ℂ} (hb : QSummable b) (μ : ZMod (2 * N)) :
    QSummable (levelPart N b μ) :=
  fun y hy ↦ (hb y hy).of_nonneg_of_le (fun _ ↦ by positivity)
    (fun D ↦ mul_le_mul_of_nonneg_right (norm_levelPart_le N b μ D) (Real.exp_pos _).le)

theorem levelPart_nonpos [NeZero N] {b : ℤ → ℂ} (hb0 : ∀ D ≤ 0, b D = 0) (μ : ZMod (2 * N)) :
    ∀ D ≤ 0, levelPart N b μ D = 0 :=
  fun D hD ↦ by simp [levelPart, hb0 D hD]

theorem levelPart_neg [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) :
    levelPart N b (-μ) = levelPart N b μ := by
  funext D
  unfold levelPart
  rw [emod_add_neg_val_sq, rootCount_neg_val]

/-- `h_μ` depends only on `μ² mod 4N`. -/
theorem levelPart_congr [NeZero N] (b : ℤ → ℂ) {μ ν : ZMod (2 * N)}
    (h : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (ν.val : ℤ) ^ 2) : levelPart N b μ = levelPart N b ν := by
  funext D
  unfold levelPart
  have hiff : (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 ↔ (D + (ν.val : ℤ) ^ 2) % (4 * N) = 0 := by
    constructor
    · intro h0
      apply Int.emod_eq_zero_of_dvd
      have := dvd_sub (Int.dvd_of_emod_eq_zero h0) h
      convert this using 1
      ring
    · intro h0
      apply Int.emod_eq_zero_of_dvd
      have := dvd_add (Int.dvd_of_emod_eq_zero h0) h
      convert this using 1
      ring
  simp only [hiff, rootCount_congr N h]

theorem im_div_four_mul_pos [NeZero N] {x : ℂ} (hx : 0 < x.im) : 0 < (x / (4 * N)).im := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (x / (4 * N)).im = x.im / (4 * N) := by
    rw [show (4 * (N : ℂ)) = ((4 * N : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
  rw [this]; positivity

theorem im_add_intCast_div_pos [NeZero N] {x : ℂ} (hx : 0 < x.im) (t : ℤ) :
    0 < ((x + t) / (4 * N)).im :=
  im_div_four_mul_pos N (by simpa using hx)

/-- `γ = (a b; 4N d) ∈ Γ₀(4N)`. -/
def gammaLevel {a b d : ℤ} (h : a * d - 4 * N * b = 1) : SL(2, ℤ) :=
  ⟨!![a, b; 4 * N, d], by rw [Matrix.det_fin_two_of]; linarith⟩

theorem gammaLevel_mem {a b d : ℤ} (h : a * d - 4 * N * b = 1) : gammaLevel N h ∈ Gamma0 (4 * N) := by
  rw [mem_Gamma0_iff_dvd]
  simp [gammaLevel]

/-- The point `(τ − d)/4N ∈ ℍ`. -/
noncomputable def wPoint [NeZero N] {τ : ℂ} (hτ : 0 < τ.im) (d : ℤ) : ℍ :=
  ⟨(τ + ((-d : ℤ) : ℂ)) / (4 * N), im_add_intCast_div_pos N hτ (-d)⟩

/-- **`γ` sends `(τ − d)/4N` to `(−1/τ + a)/4N`.** -/
theorem coe_gammaLevel_smul [NeZero N] {a b d : ℤ} (h : a * d - 4 * N * b = 1) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ((gammaLevel N h • wPoint N hτ d : ℍ) : ℂ) = (-1 / τ + a) / (4 * N) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hh : (a : ℂ) * d - 4 * N * b = 1 := by exact_mod_cast h
  rw [coe_SL_smul]
  simp only [gammaLevel, wPoint, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, UpperHalfPlane.coe_mk]
  push_cast
  rw [show 4 * (N : ℂ) * ((τ + -d) / (4 * N)) + d = τ by field_simp; ring]
  field_simp
  linear_combination -hh

theorem gammaLevel_den [NeZero N] {a b d : ℤ} (h : a * d - 4 * N * b = 1) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ((gammaLevel N h 1 0 : ℤ) : ℂ) * (wPoint N hτ d : ℂ) + (gammaLevel N h 1 1 : ℤ) = τ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [gammaLevel, wPoint, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring

/-- **`j^{2k} = τ^k`** at `γ = (a b; 4N d)` and `(τ − d)/4N`, for even `k`. -/
theorem thetaAutomorphy_gammaLevel_zpow [NeZero N] (hk : Even k) {a b d : ℤ}
    (h : a * d - 4 * N * b = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) ^ (2 * k) = τ ^ k := by
  have hγ4 : gammaLevel N h ∈ Gamma0 4 :=
    mem_Gamma0_iff_dvd.mpr (dvd_trans ⟨N, by push_cast; ring⟩
      (mem_Gamma0_iff_dvd.mp (gammaLevel_mem N h)))
  have hκ : (kroneckerSym (-1) (gammaLevel N h 1 1) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one (by simp)
  have hj2 := thetaAutomorphy_sq_eq_kroneckerSym_mul hγ4 (wPoint N hτ d)
  rw [gammaLevel_den N h hτ] at hj2
  have hj4 : thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) ^ 4 = τ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hj2, mul_pow, hκ, one_mul]
  obtain ⟨m, rfl⟩ := hk
  rw [show 2 * (m + m) = 4 * m by ring, zpow_mul, zpow_ofNat, hj4, ← zpow_ofNat, ← zpow_mul]
  congr 1
  ring

/-- **The Gauss sum from `θ`**: at `γ = (a b; 4N d)`, `(−2Niτ)^{1/2} = gauss4N(−a) · j(γ, (τ − d)/4N)`.
Both sides come from `θ((τ − d)/4N)`: its index-`N` decomposition, the twisted `S`-law of the
`θ_μ` and completing the square give `(−2Niτ)^{1/2} θ((τ − d)/4N) = gauss4N(−d) θ((−1/τ + a)/4N)`,
and `θ(γw) = j θ(w)` with `θ ≠ 0`. -/
theorem cpow_eq_gauss4N_mul_thetaAutomorphy [NeZero N] {a b d : ℤ} (h : a * d - 4 * N * b = 1)
    {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) =
      gauss4N N (-a) * thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) := by
  have had : (4 * N : ℤ) ∣ a * d - 1 := ⟨b, by linarith⟩
  have hda : (4 * N : ℤ) ∣ d * a - 1 := ⟨b, by linarith⟩
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hA
  set j := thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) with hj
  have hθ0 : jacobiTheta (2 * ((wPoint N hτ d : ℍ) : ℂ)) ≠ 0 := jacobiTheta_two_mul_ne_zero _
  have hθ := jacobiTheta_two_mul_smul (gammaLevel N h) (wPoint N hτ d)
  rw [coe_gammaLevel_smul N h hτ, ← hj] at hθ
  have hw : ((wPoint N hτ d : ℍ) : ℂ) = (τ + ((-d : ℤ) : ℂ)) / (4 * N) := rfl
  -- `A θ((τ − d)/4N) = Σ_ν e(−dν²/4N) A θ_ν(τ, 0)`
  have hL : A * jacobiTheta (2 * ((wPoint N hτ d : ℍ) : ℂ)) =
      ∑ μ : ZMod (2 * N), phase4N N (a * (μ.val : ℤ) ^ 2) * gauss4N N (-d) *
        thetaIndex N μ.val (-1 / τ) 0 := by
    rw [hw, jacobiTheta_eq_sum_thetaIndex N (-d) hτ, Finset.mul_sum]
    have hS : ∀ ν : ZMod (2 * N), A * thetaIndex N ν.val τ 0 =
        ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) 0 := by
      intro ν
      have := sum_thetaIndex_S N ν.val hτ 0
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Complex.exp_zero, mul_one] at this
      rw [this]
    calc ∑ ν : ZMod (2 * N), A * (phase4N N (-d * (ν.val : ℤ) ^ 2) * thetaIndex N ν.val τ 0)
        = ∑ ν : ZMod (2 * N), phase4N N (-d * (ν.val : ℤ) ^ 2) *
            ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) 0 := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← hS]; ring
      _ = ∑ μ : ZMod (2 * N), (∑ ν : ZMod (2 * N),
            phase4N N (-d * (ν.val : ℤ) ^ 2 + 2 * ν.val * μ.val)) * thetaIndex N μ.val (-1 / τ) 0 := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [phase4N_add, show 2 * (ν.val : ℤ) * μ.val = 2 * μ.val * ν.val by ring]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [sum_phase4N_complete N hda]
  have hR : ∑ μ : ZMod (2 * N), phase4N N (a * (μ.val : ℤ) ^ 2) * gauss4N N (-d) *
      thetaIndex N μ.val (-1 / τ) 0 = gauss4N N (-d) * jacobiTheta (2 * ((-1 / τ + a) / (4 * N))) := by
    rw [jacobiTheta_eq_sum_thetaIndex N a (im_neg_inv_pos_level hτ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hR, hθ, gauss4N_neg_eq N had] at hL
  apply mul_right_cancel₀ hθ0
  rw [hL]
  ring

namespace PlusCuspFormLevel

variable {N} [NeZero N] (H : PlusCuspFormLevel N k)

/-- `h_μ(τ) = Σ_{D ≡ −μ² (4N)} c(D)/m(μ) e(Dτ/4N)`. -/
noncomputable def hComp (μ : ZMod (2 * N)) (τ : ℂ) : ℂ := qser (levelPart N H.coeff μ) (τ / (4 * N))

theorem hComp_neg (μ : ZMod (2 * N)) : H.hComp (-μ) = H.hComp μ := by
  funext τ
  unfold hComp
  rw [levelPart_neg]

theorem hComp_congr {μ ν : ZMod (2 * N)} (h : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (ν.val : ℤ) ^ 2) :
    H.hComp μ = H.hComp ν := by
  funext τ
  unfold hComp
  rw [levelPart_congr N _ h]

/-- **`h((x + t)/4N) = Σ_{μ mod 2N} e(−tμ²/4N) h_μ(x)`**: each `D` with `c(D) ≠ 0` lies in the class
of `−μ²` for exactly `m(μ)` values of `μ`. -/
theorem qser_add_div {x : ℂ} (hx : 0 < x.im) (t : ℤ) :
    qser H.coeff ((x + t) / (4 * N)) =
      ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * H.hComp μ x := by
  have hx4 := im_div_four_mul_pos N hx
  have hsum := hasSum_sum (s := Finset.univ) fun μ _ ↦
    (hasSum_qser (qsummable_levelPart N H.qsummable μ) (levelPart_nonpos N H.coeff_nonpos μ)
      hx4).mul_left (phase4N N (-t * (μ.val : ℤ) ^ 2))
  refine (hasSum_qser H.qsummable H.coeff_nonpos (im_add_intCast_div_pos N hx t)).unique ?_
  convert hsum using 1
  · funext D
    by_cases hD : H.coeff D = 0
    · simp [levelPart, hD]
    obtain ⟨μ₀, h0⟩ := H.coeff_plus D hD
    have hterm : ∀ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) *
        (levelPart N H.coeff μ D * cexp (2 * π * I * (D * (x / (4 * N))))) =
        H.coeff D * cexp (2 * π * I * (D * ((x + t) / (4 * N)))) *
          (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) := by
      intro μ
      unfold levelPart
      split_ifs with hc
      · have hp : phase4N N (-t * (μ.val : ℤ) ^ 2) = phase4N N (t * D) := by
          apply phase4N_congr
          obtain ⟨l, hl⟩ := Int.dvd_of_emod_eq_zero hc
          exact ⟨-(t * l), by linear_combination (-t) * hl⟩
        rw [hp]
        unfold phase4N
        have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
        have e : cexp (2 * π * I * ((t * D : ℤ) : ℂ) / (4 * N)) *
            cexp (2 * π * I * (D * (x / (4 * N)))) = cexp (2 * π * I * (D * ((x + t) / (4 * N)))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          field_simp
          ring
        linear_combination (H.coeff D / rootCount N μ.val) * e
      · ring
    rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.mul_sum, sum_inv_rootCount N h0, mul_one]
  · rfl

theorem cpow_ne_zero_level {τ : ℂ} (hτ : 0 < τ.im) : (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [Ne, Complex.cpow_eq_zero_iff]
  intro h
  have := h.1
  simp only [neg_mul, neg_eq_zero, mul_eq_zero, I_ne_zero, OfNat.ofNat_ne_zero, Nat.cast_eq_zero,
    false_or] at this
  rcases this with h1 | h1
  · exact NeZero.ne N h1
  · exact hτ0 h1

/-- **The defect of the `S`-law**: `X_μ(τ) = h_μ(−1/τ) − τᵏ(−2Niτ)^{−1/2} Σ_ν e(μν/2N) h_ν(τ)`. -/
noncomputable def sDefect (τ : ℂ) (μ : ZMod (2 * N)) : ℂ :=
  H.hComp μ (-1 / τ) - τ ^ k / (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) *
    ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ

theorem sDefect_neg (τ : ℂ) (μ : ZMod (2 * N)) : H.sDefect τ (-μ) = H.sDefect τ μ := by
  have hsum_neg : ∑ ν : ZMod (2 * N), phase4N N (2 * ((-μ).val : ℤ) * ν.val) * H.hComp ν τ =
      ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod (2 * N)))
      (fun ν ↦ phase4N N (2 * ((-μ).val : ℤ) * ν.val) * H.hComp ν τ)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    obtain ⟨p, hp⟩ := two_mul_dvd_val_sub N (neg_val_cast N μ)
    obtain ⟨q, hq⟩ := two_mul_dvd_val_sub N (neg_val_cast N ν)
    have e1 : ((-μ).val : ℤ) = -μ.val + 2 * N * p := by linarith
    have e2 : ((-ν).val : ℤ) = -ν.val + 2 * N * q := by linarith
    have hph : phase4N N (2 * ((-μ).val : ℤ) * ((-ν).val : ℤ)) = phase4N N (2 * μ.val * ν.val) :=
      phase4N_congr N ⟨-(q * μ.val) - p * ν.val + 2 * N * p * q, by rw [e1, e2]; ring⟩
    simp only [Equiv.neg_apply]
    rw [hph, hComp_neg]
  unfold sDefect
  rw [hComp_neg, hsum_neg]

/-- **The relations from `Γ₀(4N)`**: `Σ_μ e(−aμ²/4N) X_μ(τ) = 0` for every `a` prime to `4N`. -/
theorem sum_phase4N_sDefect (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) (a : ℤ)
    (ha : IsCoprime a (4 * N)) :
    ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * H.sDefect τ μ = 0 := by
  unfold sDefect
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hA
  set C := τ ^ k / A with hC
  have hA0 : A ≠ 0 := cpow_ne_zero_level (N := N) hτ
  obtain ⟨u, v, huv⟩ := ha
  have h : a * u - 4 * N * (-v) = 1 := by linear_combination huv
  have had : (4 * N : ℤ) ∣ a * u - 1 := ⟨-v, by linarith⟩
  have hθ := cpow_eq_gauss4N_mul_thetaAutomorphy N h hτ
  rw [← hA] at hθ
  have hj := thetaAutomorphy_gammaLevel_zpow N hk h hτ
  set j := thetaAutomorphy (gammaLevel N h) (wPoint N hτ u) with hjdef
  have hj0 : j ≠ 0 := thetaAutomorphy_ne_zero _ _
  have hjk : j ^ (2 * k - 1) = C * gauss4N N (-a) := by
    apply mul_right_cancel₀ hj0
    rw [← zpow_add_one₀ hj0, sub_add_cancel, hj, hC, mul_assoc, ← hθ, div_mul_cancel₀ _ hA0]
  have hT := H.transform (gammaLevel N h) (gammaLevel_mem N h) (wPoint N hτ u)
  rw [coe_gammaLevel_smul N h hτ, ← hjdef] at hT
  rw [show ((wPoint N hτ u : ℍ) : ℂ) = (τ + ((-u : ℤ) : ℂ)) / (4 * N) from rfl,
    H.qser_add_div (im_neg_inv_pos_level hτ) a,
    H.qser_add_div hτ (-u)] at hT
  have hsq : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N),
      phase4N N (-a * (μ.val : ℤ) ^ 2) * phase4N N (2 * μ.val * ν.val) =
      phase4N N (u * (ν.val : ℤ) ^ 2) * gauss4N N (-a) := by
    intro ν
    rw [← sum_phase4N_complete N had]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← phase4N_add]
  calc ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * (H.hComp μ (-1 / τ) -
        C * ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ)
      = ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * H.hComp μ (-1 / τ) -
          C * ∑ ν : ZMod (2 * N), (∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) *
            phase4N N (2 * μ.val * ν.val)) * H.hComp ν τ := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
        ring
    _ = 0 := by
        simp only [neg_neg] at hT
        rw [hT]
        simp_rw [hsq]
        rw [hjk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        ring

/-- At odd prime `N` the rank lemma kills the defect. -/
theorem sDefect_eq_zero_of_ne_two (hN : N.Prime) (hN2 : N ≠ 2) (hk : Even k) {τ : ℂ}
    (hτ : 0 < τ.im) (μ : ZMod (2 * N)) : H.sDefect τ μ = 0 :=
  eq_zero_of_sum_phase4N N hN hN2 (X := H.sDefect τ) (fun μ ↦ H.sDefect_neg τ μ)
    (fun a ha ↦ H.sum_phase4N_sDefect hk hτ a ha) μ

/-- **The defect depends only on `μ² mod 4N`** at squarefree `N`: if `μ' ≡ εμ (2N)` with
`ε² ≡ 1 (4N)` (`exists_sq_one_of_sq_eq_sqfree`), substitute `ν ↦ εν`. -/
theorem sDefect_congr (hsq : Squarefree N) (τ : ℂ) {μ μ' : ZMod (2 * N)}
    (h : (4 * N : ℤ) ∣ (μ'.val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2) : H.sDefect τ μ' = H.sDefect τ μ := by
  obtain ⟨ε, hε1, hε2⟩ := exists_sq_one_of_sq_eq_sqfree hsq h
  have hεε : (ε : ZMod (2 * N)) * ε = 1 := by
    have h0 : ((ε * ε - 1 : ℤ) : ZMod (2 * N)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact dvd_trans (⟨2, by ring⟩ : (2 * N : ℤ) ∣ 4 * N) (by convert hε1 using 1; ring)
    push_cast at h0
    linear_combination h0
  let u : (ZMod (2 * N))ˣ := ⟨ε, ε, hεε, hεε⟩
  have hsum : ∑ ν : ZMod (2 * N), phase4N N (2 * μ'.val * ν.val) * H.hComp ν τ =
      ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ := by
    rw [← Equiv.sum_comp u.mulLeft (fun ν ↦ phase4N N (2 * μ'.val * ν.val) * H.hComp ν τ)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hu : u.mulLeft ν = (ε : ZMod (2 * N)) * ν := rfl
    rw [hu]
    have hcast : ((ε * ν.val : ℤ) : ZMod (2 * N)) = (ε : ZMod (2 * N)) * ν := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    obtain ⟨A, hA⟩ := two_mul_dvd_val_sub N hcast
    obtain ⟨B, hB⟩ := hε1
    obtain ⟨C, hC⟩ := hε2
    set x : ℤ := (((ε : ZMod (2 * N)) * ν).val : ℤ) with hx
    have hcomp : (4 * N : ℤ) ∣ x ^ 2 - (ν.val : ℤ) ^ 2 :=
      ⟨B * (ν.val : ℤ) ^ 2 + A * ε * ν.val + N * A ^ 2, by
        linear_combination (x + ε * ν.val + 2 * N * A) * hA + (ν.val : ℤ) ^ 2 * hB⟩
    rw [H.hComp_congr hcomp]
    congr 1
    apply phase4N_congr
    exact ⟨2 * B * μ.val * ν.val + ε * μ.val * A + ε * ν.val * C + 2 * N * A * C, by
      linear_combination 2 * x * hC + 2 * (ε * μ.val + 2 * N * C) * hA +
        2 * (μ.val : ℤ) * ν.val * hB⟩
  unfold sDefect
  rw [H.hComp_congr h, hsum]

/-- At odd squarefree `N` the rank lemma (`eq_zero_of_sum_phase4N_sqfree`) kills the defect. -/
theorem sDefect_eq_zero_sqfree (hsq : Squarefree N) (hodd : Odd N) (hk : Even k) {τ : ℂ}
    (hτ : 0 < τ.im) (μ : ZMod (2 * N)) : H.sDefect τ μ = 0 :=
  eq_zero_of_sum_phase4N_sqfree hsq hodd (X := H.sDefect τ)
    (fun _ _ h ↦ H.sDefect_congr hsq τ h)
    (fun a ha ↦ H.sum_phase4N_sDefect hk hτ a ha) μ

end PlusCuspFormLevel

/-! ## The Jacobi form `φ = Σ_μ h_μ θ_μ` -/

/-- The coefficients `c(4Nn − r²)/m(r)` of `φ`. -/
noncomputable def jcLevel [NeZero N] (b : ℤ → ℂ) (n r : ℤ) : ℂ :=
  b (4 * N * n - r ^ 2) / rootCount N r

/-- **The coefficients `c(4Nn − r²)/m(r)` depend only on the discriminant `4Nn − r²`.** -/
theorem jcLevel_disc [NeZero N] (b : ℤ → ℂ) {n r n' r' : ℤ}
    (h : 4 * N * n - r ^ 2 = 4 * N * n' - r' ^ 2) : jcLevel N b n r = jcLevel N b n' r' := by
  unfold jcLevel
  rw [h, rootCount_congr N (r := r) (s := r') ⟨n - n', by linear_combination -h⟩]

theorem rootCount_add_two_mul [NeZero N] (r s : ℤ) : rootCount N (r + 2 * N * s) = rootCount N r :=
  rootCount_congr N ⟨r * s + N * s ^ 2, by ring⟩

/-- For fixed `μ`: `(M, s) ↦ (M + μs + Ns², μ + 2Ns)`. -/
def thetaIdxLevel [NeZero N] (μ : ZMod (2 * N)) (Ms : ℤ × ℤ) : ℤ × ℤ :=
  (Ms.1 + μ.val * Ms.2 + N * Ms.2 ^ 2, μ.val + 2 * N * Ms.2)

theorem thetaIdxLevel_injective [NeZero N] (μ : ZMod (2 * N)) :
    Function.Injective (thetaIdxLevel N μ) := by
  have h2N : (2 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  rintro ⟨M, s⟩ ⟨M', s'⟩ h
  simp only [thetaIdxLevel, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs : s = s' := mul_left_cancel₀ h2N (by linarith)
  subst hs
  have : M = M' := by linarith
  rw [this]

/-! ### Index two: `ω = e(1/8)` and the branch identity -/

theorem phase4N_natCast_eq_pow (n : ℕ) : phase4N N n = phase4N N 1 ^ n := by
  induction n with
  | zero => simp [phase4N_zero]
  | succ n ih => rw [Nat.cast_succ, phase4N_add, ih, pow_succ]

theorem phase4N_two_eq {x : ℤ} (n : ℕ) (h : (8 : ℤ) ∣ x - n) : phase4N 2 x = phase4N 2 1 ^ n :=
  (phase4N_congr 2 (by rw [show (4 * ((2 : ℕ) : ℤ)) = 8 by norm_num]; exact h)).trans
    (phase4N_natCast_eq_pow 2 n)

theorem phase4N_two_one_pow_four : phase4N 2 1 ^ 4 = -1 := by
  have h := phase4N_neg_two_mul 2 1
  rw [phase4N_two_eq 4 (by norm_num)] at h
  simpa using h

theorem phase4N_two_one_re_im : (phase4N 2 1).re = √2 / 2 ∧ (phase4N 2 1).im = √2 / 2 := by
  have : phase4N 2 1 = cexp (((π / 4 : ℝ) : ℂ) * I) := by
    unfold phase4N; congr 1; push_cast; ring
  rw [this, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, rfl⟩

theorem phase4N_two_one_sq : phase4N 2 1 ^ 2 = I := by
  obtain ⟨hre, him⟩ := phase4N_two_one_re_im
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, mul_re, hre, him, I_re]; ring
  · simp only [sq, mul_im, hre, him, I_im]; linear_combination h2 / 2

theorem abs_im_lt_re_cpow_half {u : ℂ} (hu : 0 < u.re) :
    |(u ^ (1 / 2 : ℂ)).im| < (u ^ (1 / 2 : ℂ)).re := by
  rw [one_div, cpow_inv_two_re, abs_cpow_inv_two_im]
  apply Real.sqrt_lt_sqrt
  · have := Complex.re_le_norm u; linarith
  · linarith

theorem re_neg_I_mul_pos {x : ℂ} (hx : 0 < x.im) : 0 < (-I * (2 * ((2 : ℕ) : ℂ) * x)).re := by
  simp; linarith

/-- **The branch at index two**: `(−4ix)^{1/2}(−4iw)^{1/2} = 2e(1/8)(−4iτ)^{1/2}` when `xw = −τ`, all
three in `ℍ`. Both sides square to `16τ` and have positive real part. -/
theorem cpow_half_mul_cpow_half_two {τ x w : ℂ} (hτ : 0 < τ.im) (hx : 0 < x.im) (hw : 0 < w.im)
    (hxw : x * w = -τ) :
    (-I * (2 * ((2 : ℕ) : ℂ) * x)) ^ (1 / 2 : ℂ) * (-I * (2 * ((2 : ℕ) : ℂ) * w)) ^ (1 / 2 : ℂ) =
      2 * phase4N 2 1 * (-I * (2 * ((2 : ℕ) : ℂ) * τ)) ^ (1 / 2 : ℂ) := by
  set p := (-I * (2 * ((2 : ℕ) : ℂ) * x)) ^ (1 / 2 : ℂ) with hp
  set q := (-I * (2 * ((2 : ℕ) : ℂ) * w)) ^ (1 / 2 : ℂ) with hq
  set s := (-I * (2 * ((2 : ℕ) : ℂ) * τ)) ^ (1 / 2 : ℂ) with hs
  set ω := phase4N 2 1 with hω
  have sq_half : ∀ u : ℂ, (u ^ (1 / 2 : ℂ)) ^ 2 = u := fun u ↦ by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have ha2 : (p * q) ^ 2 = 16 * τ := by
    rw [mul_pow, hp, hq, sq_half, sq_half]
    push_cast
    linear_combination (-16 : ℂ) * hxw + (16 * x * w) * I_sq
  have hb2 : (2 * ω * s) ^ 2 = 16 * τ := by
    rw [mul_pow, mul_pow, hs, sq_half, hω, phase4N_two_one_sq]
    push_cast
    linear_combination (-16 * τ) * I_sq
  have hpq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos hx)
  have hqq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos hw)
  have hsq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos hτ)
  rw [← hp] at hpq
  rw [← hq] at hqq
  rw [← hs] at hsq
  have hare : 0 < (p * q).re := by
    rw [mul_re]
    have h1 := abs_nonneg p.im
    have h2 := abs_nonneg q.im
    have h3 : |p.im| * |q.im| < p.re * q.re := by
      calc |p.im| * |q.im| ≤ |p.im| * q.re := mul_le_mul_of_nonneg_left hqq.le h1
        _ < p.re * q.re := mul_lt_mul_of_pos_right hpq (by linarith)
    have h4 := le_abs_self (p.im * q.im)
    rw [abs_mul] at h4
    linarith
  have hbre : 0 < (2 * ω * s).re := by
    obtain ⟨hre, him⟩ := phase4N_two_one_re_im
    rw [← hω] at hre him
    have hsqrt : (0 : ℝ) < √2 := by positivity
    have : (2 * ω * s).re = √2 * (s.re - s.im) := by
      simp only [mul_re, mul_im, hre, him, re_ofNat, im_ofNat]
      ring
    rw [this]
    have := le_abs_self s.im
    exact mul_pos hsqrt (by linarith)
  have hprod : (p * q - 2 * ω * s) * (p * q + 2 * ω * s) = 0 := by
    linear_combination ha2 - hb2
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg Complex.re h
    simp only [add_re, zero_re] at this
    linarith

theorem sum_zmod_two_mul_two (f : ZMod (2 * 2) → ℂ) : ∑ μ, f μ = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- The factor `σᵏ (−4iσ)^{−1/2}` of the `S`-law at index two. -/
noncomputable def sFactorTwo (k : ℤ) (σ : ℂ) : ℂ := σ ^ k / (-I * (2 * ((2 : ℕ) : ℂ) * σ)) ^ (1 / 2 : ℂ)

/-- `2e(1/8) C(x) C(w) = C(τ)` when `xw = −τ` and `k` is even. -/
theorem sFactorTwo_mul {k : ℤ} (hk : Even k) {τ x w : ℂ} (hτ : 0 < τ.im) (hx : 0 < x.im)
    (hw : 0 < w.im) (hxw : x * w = -τ) :
    2 * phase4N 2 1 * (sFactorTwo k x * sFactorTwo k w) = sFactorTwo k τ := by
  have hB := cpow_half_mul_cpow_half_two hτ hx hw hxw
  have h0 : ∀ {y : ℂ}, 0 < y.im → (-I * (2 * ((2 : ℕ) : ℂ) * y)) ^ (1 / 2 : ℂ) ≠ 0 :=
    fun hy ↦ PlusCuspFormLevel.cpow_ne_zero_level (N := 2) hy
  have hω : phase4N 2 1 ≠ 0 := phase4N_ne_zero 2 1
  unfold sFactorTwo
  rw [div_mul_div_comm, ← mul_zpow, hxw, hk.neg_zpow, hB]
  field_simp [h0 hτ, h0 hx, h0 hw, hω]

/-- Product of two absolutely convergent series over `ℤ`, indexed by `ℤ × ℤ`. -/
theorem hasSum_prod_mul_level {f g : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : ℤ × ℤ ↦ f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable))

/-- **The elliptic law of `θ_μ`**: `θ_μ(τ, z + lτ + n) = e(−N(l²τ + 2lz)) θ_μ(τ, z)`. -/
theorem thetaIndex_elliptic (μ l n : ℤ) (τ z : ℂ) :
    thetaIndex N μ τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thetaIndex N μ τ z := by
  unfold thetaIndex
  rw [show (μ : ℂ) * τ + 2 * N * (z + l * τ + n) = ((μ : ℂ) * τ + 2 * N * z) + l * (2 * N * τ) +
      ((2 * N * n : ℤ) : ℂ) by push_cast; ring,
    jacobiTheta₂_add_int_mul_add_int,
    show 2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * (z + l * τ + n)) =
      ((μ * n : ℤ) : ℂ) * (2 * π * I) +
        (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z) + 2 * π * I * (μ * l * τ)) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  have e : cexp (2 * π * I * (μ * l * τ)) *
      cexp (-(π * I * ((l : ℂ) ^ 2 * (2 * N * τ) + 2 * l * (μ * τ + 2 * N * z)))) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z)) *
    jacobiTheta₂ (μ * τ + 2 * N * z) (2 * N * τ) * e

theorem differentiableAt_thetaIndex [NeZero N] (μ : ℤ) (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thetaIndex N μ p.1 p.2) p := by
  have hJ : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jacobiTheta₂ q.1 q.2)
      ((μ : ℂ) * p.1 + 2 * N * p.2, 2 * N * p.1) :=
    (hasFDerivAt_jacobiTheta₂ _ (im_two_mul_natCast_pos N hp)).differentiableAt
  have hmap : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ ((μ : ℂ) * p.1 + 2 * N * p.2, 2 * N * p.1)) p := by
    fun_prop
  have hE : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ cexp (2 * π * I * ((μ : ℂ) ^ 2 * p.1 / (4 * N) + μ * p.2))) p := by
    fun_prop
  have h3 := hJ.comp p hmap
  exact hE.mul h3

/-! ### Even squarefree index: the Gauss sum and the branch -/

/-- **The quadratic Gauss sum** `Σ_{μ mod 2N} e(μ²/4N) = (1 + i)√N`, read off from Shimura's theta
multiplier `j(γ, z) = ε_d⁻¹ (c/d) √(cz + d)` at `γ = (−1 0; 4N −1)` and `τ = i`
(`cpow_eq_gauss4N_mul_thetaAutomorphy`, TauCeti's `thetaAutomorphy_eq_of_mem_Gamma0`). -/
theorem gauss4N_one [NeZero N] : gauss4N N 1 = (1 + I) * (√(N : ℝ) : ℂ) := by
  have h : (-1 : ℤ) * (-1) - 4 * N * 0 = 1 := by ring
  have hI : (0 : ℝ) < I.im := by simp
  have key := cpow_eq_gauss4N_mul_thetaAutomorphy N h hI
  have hγ : gammaLevel N h ∈ Gamma0 4 :=
    mem_Gamma0_iff_dvd.mpr (dvd_trans ⟨N, by push_cast; ring⟩
      (mem_Gamma0_iff_dvd.mp (gammaLevel_mem N h)))
  rw [thetaAutomorphy_eq_of_mem_Gamma0 hγ] at key
  have e11 : (gammaLevel N h) 1 1 = -1 := by simp [gammaLevel]
  have e10 : (gammaLevel N h) 1 0 = 4 * N := by simp [gammaLevel]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hz : ((4 * N : ℤ) : ℂ) * ((wPoint N hI (-1) : ℍ) : ℂ) + ((-1 : ℤ) : ℂ) = I := by
    show ((4 * N : ℤ) : ℂ) * ((I + ((-(-1) : ℤ) : ℂ)) / (4 * N)) + ((-1 : ℤ) : ℂ) = I
    push_cast
    field_simp
    ring
  have hk : (kroneckerSym (4 * N) (-1) : ℂ) = 1 := by
    rw [kroneckerSym_neg_one_right, ite_eq_right (not_lt.mpr (by positivity)), Int.cast_one]
  have hw : Complex.sqrt I = phase4N 2 1 := by
    rw [sqrt_I_eq_exp]; unfold phase4N; congr 1; push_cast; ring
  have hL : (-I * (2 * N * I)) ^ (1 / 2 : ℂ) = (√(2 * N : ℝ) : ℂ) := by
    rw [ofReal_sqrt_eq_cpow (by positivity)]
    congr 1
    push_cast
    linear_combination (-2 * (N : ℂ)) * I_sq
  rw [e11, e10, hz, hk, thetaMultiplierPhase_neg_one, hw, hL, neg_neg] at key
  obtain ⟨hre, him⟩ := phase4N_two_one_re_im
  have hω : phase4N 2 1 = (√2 / 2 : ℝ) + (√2 / 2 : ℝ) * I := by
    apply Complex.ext <;> simp [hre, him]
  have h2N : (√(2 * N : ℝ) : ℂ) = √2 * √(N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have hc : (I)⁻¹ * 1 * phase4N 2 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero I_ne_zero) one_ne_zero) (phase4N_ne_zero 2 1)
  apply mul_right_cancel₀ hc
  rw [← key, inv_I, hω, h2N]
  push_cast
  linear_combination ((√(N : ℝ) : ℂ) * √2 / 2 * (I + 2)) * I_sq

theorem re_neg_I_mul_pos_level [NeZero N] {x : ℂ} (hx : 0 < x.im) :
    0 < (-I * (2 * N * x)).re := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : (-I * (2 * N * x)).re = 2 * N * x.im := by simp
  rw [e]
  positivity

/-- **The branch at index `N`**: `(−2Nix)^{1/2}(−2Niw)^{1/2} = (1 + i)√N (−2Niτ)^{1/2}` when
`xw = −τ`, all three in `ℍ`. Both sides square to `4N²τ` and have positive real part. -/
theorem cpow_half_mul_cpow_half_level [NeZero N] {τ x w : ℂ} (hτ : 0 < τ.im) (hx : 0 < x.im)
    (hw : 0 < w.im) (hxw : x * w = -τ) :
    (-I * (2 * N * x)) ^ (1 / 2 : ℂ) * (-I * (2 * N * w)) ^ (1 / 2 : ℂ) =
      gauss4N N 1 * (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) := by
  rw [gauss4N_one]
  set p := (-I * (2 * N * x)) ^ (1 / 2 : ℂ) with hp
  set q := (-I * (2 * N * w)) ^ (1 / 2 : ℂ) with hq
  set s := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hs
  set r : ℂ := (√(N : ℝ) : ℂ) with hr
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr2 : r ^ 2 = N := by rw [hr, sq]; exact mul_self_ofReal_sqrt hN.le
  have sq_half : ∀ u : ℂ, (u ^ (1 / 2 : ℂ)) ^ 2 = u := fun u ↦ by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have ha2 : (p * q) ^ 2 = 4 * N ^ 2 * τ := by
    rw [mul_pow, hp, hq, sq_half, sq_half]
    linear_combination (-4 * (N : ℂ) ^ 2) * hxw + (4 * (N : ℂ) ^ 2 * x * w) * I_sq
  have hb2 : ((1 + I) * r * s) ^ 2 = 4 * N ^ 2 * τ := by
    rw [mul_pow, mul_pow, hs, sq_half, hr2]
    linear_combination (-2 * (N : ℂ) ^ 2 * τ * (I + 2)) * I_sq
  have hpq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos_level N hx)
  have hqq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos_level N hw)
  have hsq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos_level N hτ)
  rw [← hp] at hpq
  rw [← hq] at hqq
  rw [← hs] at hsq
  have hare : 0 < (p * q).re := by
    rw [mul_re]
    have h1 := abs_nonneg p.im
    have h2 := abs_nonneg q.im
    have h3 : |p.im| * |q.im| < p.re * q.re := by
      calc |p.im| * |q.im| ≤ |p.im| * q.re := mul_le_mul_of_nonneg_left hqq.le h1
        _ < p.re * q.re := mul_lt_mul_of_pos_right hpq (by linarith)
    have h4 := le_abs_self (p.im * q.im)
    rw [abs_mul] at h4
    linarith
  have hbre : 0 < ((1 + I) * r * s).re := by
    have hsqrt : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr hN
    have : ((1 + I) * r * s).re = √(N : ℝ) * (s.re - s.im) := by
      simp only [hr, mul_re, mul_im, add_re, add_im, one_re, one_im, I_re, I_im, ofReal_re,
        ofReal_im]
      ring
    rw [this]
    have := le_abs_self s.im
    exact mul_pos hsqrt (by linarith)
  have hprod : (p * q - (1 + I) * r * s) * (p * q + (1 + I) * r * s) = 0 := by
    linear_combination ha2 - hb2
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg Complex.re h
    simp only [add_re, zero_re] at this
    linarith

/-- The factor `σᵏ (−2Niσ)^{−1/2}` of the `S`-law at index `N`. -/
noncomputable def sFactorLevel (k : ℤ) (σ : ℂ) : ℂ := σ ^ k / (-I * (2 * N * σ)) ^ (1 / 2 : ℂ)

/-- `(1 + i)√N C(x) C(w) = C(τ)` when `xw = −τ` and `k` is even. -/
theorem sFactorLevel_mul [NeZero N] {k : ℤ} (hk : Even k) {τ x w : ℂ} (hτ : 0 < τ.im)
    (hx : 0 < x.im) (hw : 0 < w.im) (hxw : x * w = -τ) :
    gauss4N N 1 * (sFactorLevel N k x * sFactorLevel N k w) = sFactorLevel N k τ := by
  have hB := cpow_half_mul_cpow_half_level N hτ hx hw hxw
  have h0 : ∀ {y : ℂ}, 0 < y.im → (-I * (2 * N * y)) ^ (1 / 2 : ℂ) ≠ 0 :=
    fun hy ↦ PlusCuspFormLevel.cpow_ne_zero_level (N := N) hy
  have hG : gauss4N N 1 ≠ 0 := by
    rw [gauss4N_one]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    refine mul_ne_zero (fun h ↦ ?_) (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne')
    have := congrArg Complex.re h
    simp at this
  unfold sFactorLevel
  rw [div_mul_div_comm, ← mul_zpow, hxw, hk.neg_zpow, hB]
  field_simp [h0 hτ, h0 hx, h0 hw, hG]

/-- `e(2(μ + N)ν/4N) = e(2μν/4N) (−1)^ν`. -/
theorem phase4N_two_mul_val_add_natCast [NeZero N] (μ ν : ZMod (2 * N)) :
    phase4N N (2 * ((μ + (N : ZMod (2 * N))).val : ℤ) * ν.val) =
      phase4N N (2 * μ.val * ν.val) * (-1) ^ ν.val := by
  obtain ⟨t, ht⟩ := exists_val_add_natCast μ
  rw [phase4N_congr N (x := 2 * ((μ + (N : ZMod (2 * N))).val : ℤ) * ν.val)
    (y := 2 * μ.val * ν.val + -(2 * N * ν.val)) ⟨ν.val * (1 + t), by rw [ht]; ring⟩,
    phase4N_add, phase4N_neg_two_mul, zpow_natCast]

/-- `(−1)^{(−κ).val} = (−1)^{κ.val}` on `ℤ/2N`. -/
theorem neg_one_pow_val_neg [NeZero N] (κ : ZMod (2 * N)) :
    (-1 : ℂ) ^ (-κ).val = (-1) ^ κ.val := by
  obtain ⟨q, hq⟩ := two_mul_dvd_val_sub N (neg_val_cast N κ)
  have e : (((-κ).val : ℕ) : ℤ) = -κ.val + 2 * (N * q) := by linarith
  generalize (N : ℤ) * q = w at e
  have h2 : (-κ).val % 2 = κ.val % 2 := by omega
  rw [neg_one_pow_eq_pow_mod_two, h2, ← neg_one_pow_eq_pow_mod_two]

/-- **The odd-class Gauss sum at `N = 2M`**: `Σ_ρ (1 − (−1)^ρ) e((ρ² + 2ρc)/4N) =
e(−c²/4N) (1 + i)√N (1 + (−1)^c)`. -/
theorem sum_one_sub_neg_one_pow_phase4N [NeZero N] {M : ℕ} (hNM : N = 2 * M) (hodd : Odd M)
    (c : ℤ) :
    ∑ ρ : ZMod (2 * N), (1 - (-1) ^ ρ.val) * phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * c) =
      phase4N N (-c ^ 2) * gauss4N N 1 * (1 + (-1) ^ c) := by
  have huv : (4 * N : ℤ) ∣ (-1) * (-1) - 1 := ⟨0, by ring⟩
  have h1 : ∀ c' : ℤ, ∑ ρ : ZMod (2 * N), phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * c') =
      phase4N N (-c' ^ 2) * gauss4N N 1 := by
    intro c'
    have := sum_phase4N_complete N huv c'
    simp only [neg_neg, one_mul, neg_mul] at this
    rw [← this]
  have h2 : ∑ ρ : ZMod (2 * N), (-1) ^ ρ.val * phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * c) =
      phase4N N (-(c - N) ^ 2) * gauss4N N 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← zpow_natCast, ← phase4N_neg_two_mul N ρ.val, ← phase4N_add]
    congr 1
    ring
  have hNz : (N : ℤ) = 2 * M := by rw [hNM]; push_cast; ring
  have h3 : phase4N N (-(c - N) ^ 2) = -(-1) ^ c * phase4N N (-c ^ 2) := by
    rw [phase4N_congr N (x := -(c - N) ^ 2) (y := -c ^ 2 + -(2 * N * c) + -(2 * N * M))
      ⟨c, by rw [hNz]; ring⟩, phase4N_add, phase4N_add, phase4N_neg_two_mul, phase4N_neg_two_mul,
      zpow_natCast, hodd.neg_one_pow]
    ring
  calc _ = ∑ ρ : ZMod (2 * N), phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * c) -
        ∑ ρ : ZMod (2 * N), (-1) ^ ρ.val * phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * c) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        ring
    _ = _ := by rw [h1, h2, h3]; ring

namespace PlusCuspFormLevel

variable {N} [NeZero N] (H : PlusCuspFormLevel N k)

/-- `h_μ(τ) = Σ_M c(4NM − μ²)/m(μ) e((4NM − μ²)τ/4N)`. -/
theorem hasSum_hComp (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun M : ℤ ↦ H.coeff (4 * N * M - (μ.val : ℤ) ^ 2) / rootCount N μ.val *
      cexp (2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * (τ / (4 * N)))))
      (H.hComp μ τ) := by
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  have hq := hasSum_qser (qsummable_levelPart N H.qsummable μ) (levelPart_nonpos N H.coeff_nonpos μ)
    (im_div_four_mul_pos N hτ)
  have hg : Function.Injective (fun M : ℤ ↦ 4 * N * M - (μ.val : ℤ) ^ 2) := by
    intro M M' hM
    simp only [sub_left_inj] at hM
    exact mul_left_cancel₀ h4N hM
  have hf : ∀ D ∉ Set.range (fun M : ℤ ↦ 4 * N * M - (μ.val : ℤ) ^ 2),
      levelPart N H.coeff μ D * cexp (2 * π * I * (D * (τ / (4 * N)))) = 0 := by
    intro D hD
    have : levelPart N H.coeff μ D = 0 := by
      unfold levelPart
      rw [ite_eq_right_iff]
      intro hc
      exfalso
      obtain ⟨M, hM⟩ := Int.dvd_of_emod_eq_zero hc
      exact hD ⟨M, by simp only; linarith⟩
    rw [this, zero_mul]
  show HasSum _ (qser (levelPart N H.coeff μ) (τ / (4 * N)))
  convert (hg.hasSum_iff hf).mpr hq using 1
  funext M
  simp only [Function.comp_apply, levelPart, show (4 * N * M - (μ.val : ℤ) ^ 2 + (μ.val : ℤ) ^ 2) %
    (4 * N) = 0 by rw [sub_add_cancel]; exact Int.mul_emod_right _ _, ↓reduceIte]

/-- **The `T`-law of the components**: `h_μ(τ + t) = e(−tμ²/4N) h_μ(τ)`. -/
theorem hComp_add_int (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) (t : ℤ) :
    H.hComp μ (τ + t) = phase4N N (-t * (μ.val : ℤ) ^ 2) * H.hComp μ τ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hτ' : 0 < (τ + t).im := by simpa using hτ
  refine (H.hasSum_hComp μ hτ').unique ?_
  convert (H.hasSum_hComp μ hτ).mul_left (phase4N N (-t * (μ.val : ℤ) ^ 2)) using 1
  funext M
  unfold phase4N
  rw [show 2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * ((τ + t) / (4 * N))) =
      ((M * t : ℤ) : ℂ) * (2 * π * I) + (2 * π * I * ((-t * (μ.val : ℤ) ^ 2 : ℤ) : ℂ) / (4 * N) +
        2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * (τ / (4 * N)))) by
      push_cast; field_simp; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  ring

/-! ### Index two

At `N = 2` the relations of `sum_phase4N_sDefect` give `X₁ = 0` and `X₀ = X₂` only. With
`u = h₀ − h₂` and `g = h₀ + h₂` they are the laws `h₁(−1/τ) = C(τ)u(τ)` and `u(−1/τ) = 4C(τ)h₁(τ)`.
The `T`-laws `u(τ + 1) = g(τ)`, `h₁(τ − 1) = e(1/8)h₁(τ)` and the route
`−1/τ + 1 = −1/x`, `x = −1/(τ − 1) − 1`, give `g(−1/τ) = 4e(1/8)C(x)C(τ − 1)g(τ)`, and the branch
identity `sFactorTwo_mul` turns this into `g(−1/τ) = 2C(τ)g(τ)`, the missing relation. This is the
case `M = 1` of `sDefect_eq_zero_two_mul` below, kept as the worked example. -/

theorem hComp_three (H₂ : PlusCuspFormLevel 2 k) : H₂.hComp 3 = H₂.hComp 1 := by
  rw [show (3 : ZMod (2 * 2)) = -1 from rfl, hComp_neg]

theorem zmod_two_mul_two_val :
    (0 : ZMod (2 * 2)).val = 0 ∧ (1 : ZMod (2 * 2)).val = 1 ∧ (2 : ZMod (2 * 2)).val = 2 ∧
      (3 : ZMod (2 * 2)).val = 3 := ⟨rfl, rfl, rfl, rfl⟩

theorem sDefect_two_zero (H₂ : PlusCuspFormLevel 2 k) (σ : ℂ) :
    H₂.sDefect σ 0 = H₂.hComp 0 (-1 / σ) -
      sFactorTwo k σ * (H₂.hComp 0 σ + 2 * H₂.hComp 1 σ + H₂.hComp 2 σ) := by
  obtain ⟨v0, v1, v2, v3⟩ := zmod_two_mul_two_val
  change H₂.hComp 0 (-1 / σ) - sFactorTwo k σ * ∑ ν : ZMod (2 * 2),
    phase4N 2 (2 * ((0 : ZMod (2 * 2)).val : ℤ) * ν.val) * H₂.hComp ν σ = _
  rw [sum_zmod_two_mul_two, hComp_three]
  simp only [v0, v1, v2, v3]
  push_cast
  rw [phase4N_zero 2]
  ring

theorem sDefect_two_one (H₂ : PlusCuspFormLevel 2 k) (σ : ℂ) :
    H₂.sDefect σ 1 = H₂.hComp 1 (-1 / σ) - sFactorTwo k σ * (H₂.hComp 0 σ - H₂.hComp 2 σ) := by
  obtain ⟨v0, v1, v2, v3⟩ := zmod_two_mul_two_val
  change H₂.hComp 1 (-1 / σ) - sFactorTwo k σ * ∑ ν : ZMod (2 * 2),
    phase4N 2 (2 * ((1 : ZMod (2 * 2)).val : ℤ) * ν.val) * H₂.hComp ν σ = _
  rw [sum_zmod_two_mul_two, hComp_three]
  simp only [v0, v1, v2, v3]
  push_cast
  rw [phase4N_zero 2, phase4N_two_eq (x := 2) 2 (by norm_num), phase4N_two_eq (x := 4) 4 (by norm_num),
    phase4N_two_eq (x := 6) 6 (by norm_num)]
  linear_combination (-(sFactorTwo k σ * (phase4N 2 1 ^ 2 * H₂.hComp 1 σ + H₂.hComp 2 σ))) *
    phase4N_two_one_pow_four

theorem sDefect_two_two (H₂ : PlusCuspFormLevel 2 k) (σ : ℂ) :
    H₂.sDefect σ 2 = H₂.hComp 2 (-1 / σ) -
      sFactorTwo k σ * (H₂.hComp 0 σ - 2 * H₂.hComp 1 σ + H₂.hComp 2 σ) := by
  obtain ⟨v0, v1, v2, v3⟩ := zmod_two_mul_two_val
  change H₂.hComp 2 (-1 / σ) - sFactorTwo k σ * ∑ ν : ZMod (2 * 2),
    phase4N 2 (2 * ((2 : ZMod (2 * 2)).val : ℤ) * ν.val) * H₂.hComp ν σ = _
  rw [sum_zmod_two_mul_two, hComp_three]
  simp only [v0, v1, v2, v3]
  push_cast
  rw [phase4N_zero 2, phase4N_two_eq (x := 4) 4 (by norm_num), phase4N_two_eq (x := 8) 0 (by norm_num),
    phase4N_two_eq (x := 12) 4 (by norm_num)]
  linear_combination (-(2 * sFactorTwo k σ * H₂.hComp 1 σ)) * phase4N_two_one_pow_four

/-- At `N = 2` the relations give `X₁ = 0` and `X₀ = X₂` (from `a = 1` and `a = 5`). -/
theorem sDefect_two_rel (H₂ : PlusCuspFormLevel 2 k) (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    H₂.sDefect σ 1 = 0 ∧ H₂.sDefect σ 0 = H₂.sDefect σ 2 := by
  obtain ⟨v0, v1, v2, v3⟩ := zmod_two_mul_two_val
  have h3 : H₂.sDefect σ 3 = H₂.sDefect σ 1 := by
    rw [show (3 : ZMod (2 * 2)) = -1 from rfl, sDefect_neg]
  have hω4 := phase4N_two_one_pow_four
  have hω0 : phase4N 2 1 ≠ 0 := phase4N_ne_zero 2 1
  have h1 := H₂.sum_phase4N_sDefect hk hσ 1 isCoprime_one_left
  have h5 := H₂.sum_phase4N_sDefect hk hσ 5
    (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  rw [sum_zmod_two_mul_two] at h1 h5
  simp only [v0, v1, v2, v3] at h1 h5
  push_cast at h1 h5
  rw [phase4N_zero 2, phase4N_two_eq (x := -1) 7 (by norm_num),
    phase4N_two_eq (x := -4) 4 (by norm_num), phase4N_two_eq (x := -9) 7 (by norm_num), h3] at h1
  rw [phase4N_zero 2, phase4N_two_eq (x := -5) 3 (by norm_num),
    phase4N_two_eq (x := -20) 4 (by norm_num), phase4N_two_eq (x := -45) 3 (by norm_num), h3] at h5
  have hX1 : H₂.sDefect σ 1 = 0 := by
    have h : (4 * phase4N 2 1 ^ 3) * H₂.sDefect σ 1 = 0 := by
      linear_combination h5 - h1 + 2 * phase4N 2 1 ^ 3 * H₂.sDefect σ 1 * hω4
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hω0))
  refine ⟨hX1, ?_⟩
  linear_combination h5 - 2 * phase4N 2 1 ^ 3 * hX1 - H₂.sDefect σ 2 * hω4

/-- **The missing relation at `N = 2`**: `g = h₀ + h₂` has `g(−1/τ) = 2C(τ) g(τ)`. -/
theorem hComp_two_S_add (H₂ : PlusCuspFormLevel 2 k) (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) :
    H₂.hComp 0 (-1 / τ) + H₂.hComp 2 (-1 / τ) =
      2 * sFactorTwo k τ * (H₂.hComp 0 τ + H₂.hComp 2 τ) := by
  obtain ⟨v0, v1, v2, v3⟩ := zmod_two_mul_two_val
  have hω4 := phase4N_two_one_pow_four
  have L1 : ∀ {σ : ℂ}, 0 < σ.im →
      H₂.hComp 1 (-1 / σ) = sFactorTwo k σ * (H₂.hComp 0 σ - H₂.hComp 2 σ) := fun hσ ↦ by
    have := (H₂.sDefect_two_rel hk hσ).1
    rw [sDefect_two_one] at this
    exact sub_eq_zero.mp this
  have L2 : ∀ {σ : ℂ}, 0 < σ.im →
      H₂.hComp 0 (-1 / σ) - H₂.hComp 2 (-1 / σ) = 4 * sFactorTwo k σ * H₂.hComp 1 σ := fun hσ ↦ by
    have := (H₂.sDefect_two_rel hk hσ).2
    rw [sDefect_two_zero, sDefect_two_two] at this
    linear_combination this
  have T0 : ∀ {σ : ℂ}, 0 < σ.im → ∀ t : ℤ, H₂.hComp 0 (σ + t) = H₂.hComp 0 σ := fun hσ t ↦ by
    rw [H₂.hComp_add_int 0 hσ t, v0]
    simp [phase4N_zero]
  have T2 : ∀ {σ : ℂ}, 0 < σ.im → ∀ t : ℤ, (t = 1 ∨ t = -1) →
      H₂.hComp 2 (σ + t) = -H₂.hComp 2 σ := fun hσ t ht ↦ by
    rw [H₂.hComp_add_int 2 hσ t, v2]
    rcases ht with rfl | rfl
    · rw [phase4N_two_eq (x := -1 * ((2 : ℕ) : ℤ) ^ 2) 4 (by norm_num), hω4]; ring
    · rw [phase4N_two_eq (x := -(-1) * ((2 : ℕ) : ℤ) ^ 2) 4 (by norm_num), hω4]; ring
  have T1 : ∀ {σ : ℂ}, 0 < σ.im →
      H₂.hComp 1 (σ + ((-1 : ℤ) : ℂ)) = phase4N 2 1 * H₂.hComp 1 σ := fun hσ ↦ by
    rw [H₂.hComp_add_int 1 hσ (-1), v1]
    norm_num
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set w : ℂ := τ + ((-1 : ℤ) : ℂ) with hw
  have hwim : 0 < w.im := by simpa [hw] using hτ
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwim
  set y : ℂ := -1 / w with hy
  have hyim : 0 < y.im := im_neg_inv_pos_level hwim
  set x : ℂ := y + ((-1 : ℤ) : ℂ) with hx
  have hxim : 0 < x.im := by simpa [hx] using hyim
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxim
  have hxw : x * w = -τ := by
    rw [hx, hy, hw]
    have : τ + ((-1 : ℤ) : ℂ) ≠ 0 := by rw [← hw]; exact hw0
    field_simp
    push_cast
    ring
  have hSx : -1 / x = -1 / τ + ((1 : ℤ) : ℂ) := by
    have hxw' : x = -τ / w := by rw [eq_div_iff hw0, hxw]
    rw [hxw', hw]
    have : τ + ((-1 : ℤ) : ℂ) ≠ 0 := by rw [← hw]; exact hw0
    field_simp
    push_cast
    ring
  have hSτ : 0 < (-1 / τ).im := im_neg_inv_pos_level hτ
  calc H₂.hComp 0 (-1 / τ) + H₂.hComp 2 (-1 / τ)
      = H₂.hComp 0 (-1 / τ + ((1 : ℤ) : ℂ)) - H₂.hComp 2 (-1 / τ + ((1 : ℤ) : ℂ)) := by
        rw [T0 hSτ, T2 hSτ 1 (Or.inl rfl)]; ring
    _ = 4 * sFactorTwo k x * H₂.hComp 1 x := by rw [← hSx]; exact L2 hxim
    _ = 4 * sFactorTwo k x * (phase4N 2 1 * (sFactorTwo k w *
          (H₂.hComp 0 (τ + ((-1 : ℤ) : ℂ)) - H₂.hComp 2 (τ + ((-1 : ℤ) : ℂ))))) := by
        rw [hx, T1 hyim, hy, L1 hwim]
    _ = 2 * (2 * phase4N 2 1 * (sFactorTwo k x * sFactorTwo k w)) *
          (H₂.hComp 0 τ + H₂.hComp 2 τ) := by
        rw [T0 hτ, T2 hτ (-1) (Or.inr rfl)]; ring
    _ = 2 * sFactorTwo k τ * (H₂.hComp 0 τ + H₂.hComp 2 τ) := by
        rw [sFactorTwo_mul hk hτ hxim hwim hxw]

/-- **The `S`-law at index two**: all four defects vanish. -/
theorem sDefect_eq_zero_two (H₂ : PlusCuspFormLevel 2 k) (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im)
    (μ : ZMod (2 * 2)) : H₂.sDefect τ μ = 0 := by
  obtain ⟨h1, h02⟩ := H₂.sDefect_two_rel hk hτ
  have hadd : H₂.sDefect τ 0 + H₂.sDefect τ 2 = 0 := by
    rw [sDefect_two_zero, sDefect_two_two]
    linear_combination H₂.hComp_two_S_add hk hτ
  have h3 : H₂.sDefect τ 3 = H₂.sDefect τ 1 := by
    rw [show (3 : ZMod (2 * 2)) = -1 from rfl, sDefect_neg]
  have hcases : ∀ ν : ZMod (2 * 2), ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by decide
  rcases hcases μ with rfl | rfl | rfl | rfl
  · linear_combination hadd / 2 + h02 / 2
  · exact h1
  · linear_combination hadd / 2 - h02 / 2
  · rw [h3, h1]

/-- **The `T`-trick at `N = 2M`**: if the defect vanishes on odd `μ` and is invariant under
`μ ↦ μ + N` (all that the relations give, `rank_two_mul`), then `X_μ + X_{μ+N} = 0` for even `μ`.
Route `−1/τ + 1 = −1/x`, `x = −1/(τ − 1) − 1`, as at `N = 2`: `u = h_μ − h_{μ+N}` has
`u(τ + 1) = e(−μ²/4N)(h_μ + h_{μ+N})(τ)`, the odd-class Gauss sum
(`sum_one_sub_neg_one_pow_phase4N`) collapses the double sum, and the branch identity
(`sFactorLevel_mul`) supplies the constant. -/
theorem sDefect_add_shift_eq_zero {M : ℕ} (hNM : N = 2 * M) (hodd : Odd M) (hk : Even k)
    (L1 : ∀ σ : ℂ, 0 < σ.im → ∀ ρ : ZMod (2 * N), Odd ρ.val → H.sDefect σ ρ = 0)
    (L2 : ∀ σ : ℂ, 0 < σ.im → ∀ μ : ZMod (2 * N), H.sDefect σ (μ + N) = H.sDefect σ μ)
    {τ : ℂ} (hτ : 0 < τ.im) (μ : ZMod (2 * N)) (hμ : Even μ.val) :
    H.sDefect τ μ + H.sDefect τ (μ + N) = 0 := by
  set C := sFactorLevel N k with hC
  set h := H.hComp with hh
  have hSD : ∀ σ ν, H.sDefect σ ν =
      h ν (-1 / σ) - C σ * ∑ κ : ZMod (2 * N), phase4N N (2 * ν.val * κ.val) * h κ σ :=
    fun _ _ ↦ rfl
  have hshift : ∀ σ : ℂ, ∑ κ : ZMod (2 * N),
      phase4N N (2 * ((μ + (N : ZMod (2 * N))).val : ℤ) * κ.val) * h κ σ =
      ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (-1) ^ κ.val * h κ σ := by
    intro σ
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [phase4N_two_mul_val_add_natCast]
  -- the laws the relations give
  have U : ∀ {σ : ℂ}, 0 < σ.im → h μ (-1 / σ) - h (μ + N) (-1 / σ) =
      C σ * ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (1 - (-1) ^ κ.val) * h κ σ := by
    intro σ hσ
    have := L2 σ hσ μ
    rw [hSD, hSD, hshift] at this
    have e : ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (1 - (-1) ^ κ.val) * h κ σ =
        ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * h κ σ -
          ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (-1) ^ κ.val * h κ σ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      ring
    rw [e]
    linear_combination -this
  have V : ∀ {σ : ℂ}, 0 < σ.im → ∀ ρ : ZMod (2 * N), (1 - (-1) ^ ρ.val) * h ρ (-1 / σ) =
      (1 - (-1) ^ ρ.val) * (C σ * ∑ κ : ZMod (2 * N), phase4N N (2 * ρ.val * κ.val) * h κ σ) := by
    intro σ hσ ρ
    rcases Nat.even_or_odd ρ.val with hρ | hρ
    · rw [hρ.neg_one_pow]
      ring
    · have := L1 σ hσ ρ hρ
      rw [hSD] at this
      rw [sub_eq_zero.mp this]
  -- the route
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set w : ℂ := τ + ((-1 : ℤ) : ℂ) with hw
  have hwim : 0 < w.im := by simpa [hw] using hτ
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwim
  set y : ℂ := -1 / w with hy
  have hyim : 0 < y.im := im_neg_inv_pos_level hwim
  set x : ℂ := y + ((-1 : ℤ) : ℂ) with hx
  have hxim : 0 < x.im := by simpa [hx] using hyim
  have hxw : x * w = -τ := by
    rw [hx, hy, hw]
    have : τ + ((-1 : ℤ) : ℂ) ≠ 0 := by rw [← hw]; exact hw0
    field_simp
    push_cast
    ring
  have hSx : -1 / x = -1 / τ + ((1 : ℤ) : ℂ) := by
    have hxw' : x = -τ / w := by rw [eq_div_iff hw0, hxw]
    rw [hxw', hw]
    have : τ + ((-1 : ℤ) : ℂ) ≠ 0 := by rw [← hw]; exact hw0
    field_simp
    push_cast
    ring
  have hSτ : 0 < (-1 / τ).im := im_neg_inv_pos_level hτ
  set A := h μ (-1 / τ) + h (μ + N) (-1 / τ) with hA
  -- step 1: `u(−1/τ + 1) = e(−μ²/4N) A`
  have e1 : phase4N N (-1 * (μ.val : ℤ) ^ 2) * A = h μ (-1 / x) - h (μ + N) (-1 / x) := by
    rw [hSx, hh, H.hComp_add_int μ hSτ 1, H.hComp_add_int (μ + N) hSτ 1,
      phase4N_val_add_natCast hNM hodd odd_one μ, hμ.neg_one_pow]
    ring
  -- steps 2–3: the `S`-law of `u` at `x`, then `T` and the odd `S`-law at `w`
  have e4 : ∀ ρ : ZMod (2 * N), phase4N N (2 * μ.val * ρ.val) * (1 - (-1) ^ ρ.val) * h ρ x =
      C w * ∑ κ : ZMod (2 * N), ((1 - (-1) ^ ρ.val) *
        phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * ((μ.val : ℤ) + κ.val))) *
          (phase4N N ((κ.val : ℤ) ^ 2) * h κ τ) := by
    intro ρ
    have v := V hwim ρ
    have hyw : -1 / w = y := rfl
    rw [hyw] at v
    have hT : h ρ x = phase4N N (-(-1) * (ρ.val : ℤ) ^ 2) * h ρ y := by
      rw [hx, hh]; exact H.hComp_add_int ρ hyim (-1)
    rw [hT]
    calc phase4N N (2 * μ.val * ρ.val) * (1 - (-1) ^ ρ.val) *
          (phase4N N (-(-1) * (ρ.val : ℤ) ^ 2) * h ρ y)
        = phase4N N (2 * μ.val * ρ.val) * phase4N N (-(-1) * (ρ.val : ℤ) ^ 2) *
            ((1 - (-1) ^ ρ.val) * h ρ y) := by ring
      _ = phase4N N (2 * μ.val * ρ.val) * phase4N N (-(-1) * (ρ.val : ℤ) ^ 2) *
            ((1 - (-1) ^ ρ.val) *
              (C w * ∑ κ : ZMod (2 * N), phase4N N (2 * ρ.val * κ.val) * h κ w)) := by rw [v]
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        have hTk : h κ w = phase4N N (-(-1) * (κ.val : ℤ) ^ 2) * h κ τ := by
          rw [hw, hh]; exact H.hComp_add_int κ hτ (-1)
        have hP : phase4N N (2 * μ.val * ρ.val) * phase4N N (-(-1) * (ρ.val : ℤ) ^ 2) *
            phase4N N (2 * ρ.val * κ.val) =
              phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * ((μ.val : ℤ) + κ.val)) := by
          rw [← phase4N_add, ← phase4N_add]
          congr 1
          ring
        rw [hTk, ← hP]
        simp only [neg_neg, one_mul]
        ring
  -- step 4: the odd-class Gauss sum
  have e5 : ∀ κ : ZMod (2 * N), ∑ ρ : ZMod (2 * N), (1 - (-1) ^ ρ.val) *
        phase4N N ((ρ.val : ℤ) ^ 2 + 2 * ρ.val * ((μ.val : ℤ) + κ.val)) =
      gauss4N N 1 * (phase4N N (-1 * (μ.val : ℤ) ^ 2) *
        (phase4N N (-(2 * μ.val * κ.val)) * phase4N N (-((κ.val : ℤ) ^ 2)) * (1 + (-1) ^ κ.val))) := by
    intro κ
    have hP : phase4N N (-((μ.val : ℤ) + κ.val) ^ 2) = phase4N N (-1 * (μ.val : ℤ) ^ 2) *
        (phase4N N (-(2 * μ.val * κ.val)) * phase4N N (-((κ.val : ℤ) ^ 2))) := by
      rw [← phase4N_add, ← phase4N_add]
      congr 1
      ring
    rw [sum_one_sub_neg_one_pow_phase4N N hNM hodd, zpow_add₀ (by norm_num), zpow_natCast,
      zpow_natCast, hμ.neg_one_pow, hP]
    ring
  -- step 5: reindex `κ ↦ −κ`
  have e6 : ∑ κ : ZMod (2 * N), phase4N N (-(2 * μ.val * κ.val)) * (1 + (-1) ^ κ.val) * h κ τ =
      ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (1 + (-1) ^ κ.val) * h κ τ := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod (2 * N)))]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    simp only [Equiv.neg_apply]
    obtain ⟨q, hq⟩ := two_mul_dvd_val_sub N (neg_val_cast N κ)
    rw [neg_one_pow_val_neg, hh, hComp_neg, phase4N_congr N (x := -(2 * μ.val * ((-κ).val : ℤ)))
      (y := 2 * μ.val * κ.val) ⟨-(μ.val * q), by linear_combination (-2 * (μ.val : ℤ)) * hq⟩]
  have hP0 : phase4N N (-1 * (μ.val : ℤ) ^ 2) ≠ 0 := phase4N_ne_zero N _
  have hmain : A = C τ * ∑ κ : ZMod (2 * N),
      phase4N N (2 * μ.val * κ.val) * (1 + (-1) ^ κ.val) * h κ τ := by
    apply mul_left_cancel₀ hP0
    have hCτ : C τ = gauss4N N 1 * (C x * C w) := (sFactorLevel_mul N hk hτ hxim hwim hxw).symm
    rw [e1, U hxim, Finset.sum_congr rfl fun ρ _ ↦ e4 ρ, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, e5]
    rw [← e6, hCτ]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hκ : phase4N N (-((κ.val : ℤ) ^ 2)) * phase4N N ((κ.val : ℤ) ^ 2) = 1 := by
      rw [← phase4N_add, neg_add_cancel, phase4N_zero]
    linear_combination (C x * C w * gauss4N N 1 * phase4N N (-1 * (μ.val : ℤ) ^ 2) *
      phase4N N (-(2 * μ.val * κ.val)) * (1 + (-1) ^ κ.val) * h κ τ) * hκ
  rw [hSD, hSD, hshift]
  have e7 : ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (1 + (-1) ^ κ.val) * h κ τ =
      ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * h κ τ +
        ∑ κ : ZMod (2 * N), phase4N N (2 * μ.val * κ.val) * (-1) ^ κ.val * h κ τ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    ring
  rw [e7] at hmain
  linear_combination hmain

/-- **The `S`-law at `N = 2M`**, `M` odd: the rank lemma (`rank_two_mul`) and the `T`-trick
(`sDefect_add_shift_eq_zero`) kill every defect. -/
theorem sDefect_eq_zero_two_mul (hsq : Squarefree N) {M : ℕ} (hNM : N = 2 * M) (hodd : Odd M)
    (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) (μ : ZMod (2 * N)) : H.sDefect τ μ = 0 := by
  have hsqM : Squarefree M := hsq.squarefree_of_dvd ⟨2, by omega⟩
  have R : ∀ σ : ℂ, 0 < σ.im → (∀ β : ZMod (2 * N), Odd β.val → H.sDefect σ β = 0) ∧
      (∀ β : ZMod (2 * N), H.sDefect σ (β + N) = H.sDefect σ β) := fun σ hσ ↦
    rank_two_mul hNM hsqM hodd (X := H.sDefect σ) (fun _ _ h ↦ H.sDefect_congr hsq σ h)
      (fun a ha ↦ H.sum_phase4N_sDefect hk hσ a ha)
  rcases Nat.even_or_odd μ.val with hμ | hμ
  · have hadd := H.sDefect_add_shift_eq_zero hNM hodd hk (fun σ hσ ↦ (R σ hσ).1)
      (fun σ hσ ↦ (R σ hσ).2) hτ μ hμ
    rw [(R τ hτ).2 μ] at hadd
    linear_combination hadd / 2
  · exact (R τ hτ).1 μ hμ

/-- **The defect vanishes** for squarefree `N` and even `k`. -/
theorem sDefect_eq_zero (hN : Squarefree N) (hk : Even k) {τ : ℂ}
    (hτ : 0 < τ.im) (μ : ZMod (2 * N)) : H.sDefect τ μ = 0 := by
  rcases Nat.even_or_odd N with he | hodd
  · obtain ⟨M, hNM, hoddM, -⟩ := exists_odd_sqfree_of_even hN he
    exact H.sDefect_eq_zero_two_mul hN hNM hoddM hk hτ μ
  · exact H.sDefect_eq_zero_sqfree hN hodd hk hτ μ

/-- **The `S`-law of the components**, for squarefree `N` and even `k`:
`h_μ(−1/τ) = τ^k (−2Niτ)^{−1/2} Σ_{ν mod 2N} e(μν/2N) h_ν(τ)`. -/
theorem hComp_S (hN : Squarefree N) (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im)
    (μ : ZMod (2 * N)) :
    H.hComp μ (-1 / τ) = τ ^ k / (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) *
      ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ :=
  sub_eq_zero.mp (H.sDefect_eq_zero hN hk hτ μ)

/-- `φ(τ, z) = Σ_{μ mod 2N} h_μ(τ) θ_μ(τ, z)`. -/
noncomputable def jacobiFun (τ z : ℂ) : ℂ :=
  ∑ μ : ZMod (2 * N), H.hComp μ τ * thetaIndex N μ.val τ z

/-- **The slice `r ≡ μ (2N)` of the expansion is `h_μ θ_μ`.** -/
theorem hasSum_slice (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ if ((nr.2 : ZMod (2 * N)) = μ) then
      jcLevel N H.coeff nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) else 0)
      (H.hComp μ τ * thetaIndex N μ.val τ z) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hA := H.hasSum_hComp μ hτ
  have hθ := hasSum_thetaIndex N μ.val hτ z
  have hP := hasSum_prod_mul_level hA hθ
  refine ((thetaIdxLevel_injective N μ).hasSum_iff ?_).mp ?_
  · intro nr hnr
    rw [ite_eq_right_iff]
    intro hc
    exfalso
    apply hnr
    obtain ⟨l, hl⟩ := two_mul_dvd_val_sub N hc
    refine ⟨(nr.1 - μ.val * (-l) - N * (-l) ^ 2, -l), ?_⟩
    simp only [thetaIdxLevel]
    ext
    · ring
    · simp only; linarith
  · convert hP using 1
    funext ⟨M, s⟩
    simp only [Function.comp_apply, thetaIdxLevel]
    have hc : (((μ.val : ℤ) + 2 * N * s : ℤ) : ZMod (2 * N)) = μ := by
      push_cast
      rw [show (2 * (N : ZMod (2 * N))) = 0 by exact_mod_cast ZMod.natCast_self (2 * N)]
      simp
    simp only [hc, ↓reduceIte]
    unfold jcLevel thetaIndexTerm
    rw [rootCount_add_two_mul, show 4 * N * (M + μ.val * s + N * s ^ 2) - ((μ.val : ℤ) + 2 * N * s) ^ 2 =
      4 * N * M - (μ.val : ℤ) ^ 2 by ring, mul_assoc (H.coeff _ / _) (cexp _) (cexp _),
      ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring

/-- **The expansion**: `φ(τ, z) = Σ_{n, r} c(4Nn − r²)/m(r) qⁿζʳ`. -/
theorem hasSum_jacobiFun {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jcLevel N H.coeff nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (H.jacobiFun τ z) := by
  have h := hasSum_sum (s := Finset.univ) fun μ _ ↦ H.hasSum_slice μ hτ z
  convert h using 1
  funext nr
  rw [Finset.sum_ite_eq]
  · simp
  · rfl

/-- **The S-law of `φ`** for squarefree `N`: `φ(−1/τ, z/τ) = τᵏ e(Nz²/τ) φ(τ, z)`. -/
theorem jacobiFun_S (hN : Squarefree N) (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    H.jacobiFun (-1 / τ) (z / τ) =
      τ ^ k * cexp (2 * π * I * ((N : ℤ) : ℂ) * (z ^ 2 / τ)) * H.jacobiFun τ z := by
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hAdef
  have hA0 : A ≠ 0 := cpow_ne_zero_level (N := N) hτ
  have hS : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) *
      thetaIndex N μ.val (-1 / τ) (z / τ) =
        A * cexp (2 * π * I * (N * z ^ 2 / τ)) * thetaIndex N ν.val τ z :=
    fun ν ↦ sum_thetaIndex_S N _ hτ z
  unfold jacobiFun
  have hswap : ∑ μ : ZMod (2 * N), H.hComp μ (-1 / τ) * thetaIndex N μ.val (-1 / τ) (z / τ) =
      τ ^ k / A * ∑ ν : ZMod (2 * N), H.hComp ν τ * ∑ μ : ZMod (2 * N),
        phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) (z / τ) := by
    simp_rw [H.hComp_S hN hk hτ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [hS]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Int.cast_natCast]
  field_simp

/-- **The T-law of `φ`**, from the expansion. -/
theorem jacobiFun_T {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : H.jacobiFun (τ + 1) z = H.jacobiFun τ z := by
  have h1 := H.hasSum_jacobiFun (τ := τ + 1) (by simpa using hτ) z
  refine h1.unique ?_
  convert H.hasSum_jacobiFun hτ z using 1
  funext nr
  congr 1
  rw [show 2 * π * I * (nr.1 * (τ + 1) + nr.2 * z) =
      (nr.1 : ℂ) * (2 * π * I) + 2 * π * I * (nr.1 * τ + nr.2 * z) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **The elliptic law of `φ`.** -/
theorem jacobiFun_elliptic (l n : ℤ) (τ z : ℂ) :
    H.jacobiFun τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * H.jacobiFun τ z := by
  unfold jacobiFun
  simp_rw [thetaIndex_elliptic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

theorem differentiableAt_jacobiFun (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ H.jacobiFun p.1 p.2) p := by
  have h4 : 0 < (p.1 / (4 * N)).im := im_div_four_mul_pos N hp
  have hq : ∀ μ : ZMod (2 * N), DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ H.hComp μ p.1) p := by
    intro μ
    have hD := differentiableOn_qser (qsummable_levelPart N H.qsummable μ)
      (levelPart_nonpos N H.coeff_nonpos μ)
    have hU : {τ : ℂ | 0 < τ.im} ∈ nhds (p.1 / (4 * N)) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h4
    exact (hD.differentiableAt hU).comp p
      (by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1 / (4 * N)) p)
  have hterm : ∀ μ ∈ (Finset.univ : Finset (ZMod (2 * N))), DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ H.hComp μ p.1 * thetaIndex N μ.val p.1 p.2) p := fun μ _ ↦
    (hq μ).mul (differentiableAt_thetaIndex N μ.val p hp)
  unfold jacobiFun
  exact DifferentiableAt.fun_sum hterm

theorem jcLevel_eq_zero {n r : ℤ} (h : 4 * N * n - r ^ 2 ≤ 0) : jcLevel N H.coeff n r = 0 := by
  unfold jcLevel
  rw [H.coeff_nonpos _ h, zero_div]

/-- **`h ↦ φ` at squarefree level**: a plus cusp form of weight `k − ½` on `Γ₀(4N)` gives a Jacobi
cusp form of weight `k` and index `N` with coefficients `c(4Nn − r²)/m(r)`. -/
noncomputable def toJacobiForm (hN : Squarefree N) (hk : Even k) :
    JacobiForm k N where
  toFun := H.jacobiFun
  holo := H.differentiableAt_jacobiFun
  modular := modular_of_S_T (fun τ hτ z ↦ H.jacobiFun_S hN hk hτ z)
    (fun τ hτ z ↦ H.jacobiFun_T hτ z)
  elliptic := H.jacobiFun_elliptic
  expansion := ⟨fun n r ↦ jcLevel N H.coeff n r, fun n r h ↦ by
    by_contra hlt
    push Not at hlt
    exact h (H.jcLevel_eq_zero (by linarith)), fun _ hτ z ↦ H.hasSum_jacobiFun hτ z⟩

theorem toJacobiForm_toFun (hN : Squarefree N) (hk : Even k) :
    (H.toJacobiForm hN hk).toFun = H.jacobiFun := rfl

/-- `c*` of the coefficients `c(4Nn − r²)/m(r)` gives back `c`. -/
theorem cStar_jcLevel (D : ℤ) : cStar N (jcLevel N H.coeff) D = H.coeff D := by
  by_cases hD : ∃ μ₀ : ZMod (2 * N), (D + (μ₀.val : ℤ) ^ 2) % (4 * N) = 0
  · obtain ⟨μ₀, h0⟩ := hD
    have h1 := sum_inv_rootCount N h0
    unfold cStar
    calc ∑ μ : ZMod (2 * N), (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
          jcLevel N H.coeff ((D + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0)
        = H.coeff D * ∑ μ : ZMod (2 * N), (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
            1 / rootCount N μ.val else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          split_ifs with hμ
          · unfold jcLevel
            rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hμ), add_sub_cancel_right]
            ring
          · ring
      _ = H.coeff D := by rw [h1, mul_one]
  · push Not at hD
    rw [cStar_eq_zero N _ hD]
    by_contra hne
    obtain ⟨μ, hμ⟩ := H.coeff_plus D (Ne.symm hne)
    exact hD μ hμ

end PlusCuspFormLevel

/-! ## The isomorphism `J^cusp_{k,N} ≅ S⁺_{k−1/2}(Γ₀(4N))` -/

/-- **`h ↦ φ ↦ h` is the identity** for squarefree `N`. -/
theorem toPlusCuspFormLevel_toJacobiForm_coeff [NeZero N] (hN : Squarefree N)
    {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (H : PlusCuspFormLevel N k) :
    (toPlusCuspFormLevel N hkm hm (H.toJacobiForm hN ⟨m, by omega⟩)
      (fun _ hτ z ↦ H.hasSum_jacobiFun hτ z) (fun _ _ h ↦ H.jcLevel_eq_zero h)).coeff =
      H.coeff := by
  funext D
  exact H.cStar_jcLevel D

/-- **`φ ↦ h ↦ φ` is the identity on `ℍ × ℂ`** at prime `N`. -/
theorem toJacobiForm_toPlusCuspFormLevel [NeZero N] (hN : N.Prime) {m : ℕ}
    (hkm : k = 2 * m) (hm : 2 ≤ m) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ((toPlusCuspFormLevel N hkm hm φ hc hcusp).toJacobiForm hN.squarefree
      ⟨m, by omega⟩).toFun τ z = φ.toFun τ z := by
  set H := toPlusCuspFormLevel N hkm hm φ hc hcusp
  refine toFun_eq_of_cStar_eq N (Or.inr hN) _ φ ⟨m, by omega⟩
    (fun _ hτ' z' ↦ H.hasSum_jacobiFun hτ' z') hc (fun D ↦ ?_) τ hτ z
  rw [H.cStar_jcLevel D]
  rfl

/-- **`φ ↦ h ↦ φ` is the identity on forms whose coefficients depend only on the discriminant**,
for squarefree `N`. These are the forms invariant under the Atkin–Lehner involutions `W_d` on
`ℤ/2N`. -/
theorem toJacobiForm_toPlusCuspFormLevel_of_disc [NeZero N]
    (hN : Squarefree N) {m : ℕ}
    (hkm : k = 2 * m) (hm : 2 ≤ m) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0)
    (hD : ∀ n r n' r' : ℤ, 4 * N * n - r ^ 2 = 4 * N * n' - r' ^ 2 → c n r = c n' r')
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ((toPlusCuspFormLevel N hkm hm φ hc hcusp).toJacobiForm hN ⟨m, by omega⟩).toFun τ z =
      φ.toFun τ z := by
  set H := toPlusCuspFormLevel N hkm hm φ hc hcusp
  refine toFun_eq_of_cStar_eq_of_disc N _ φ (fun _ hτ' z' ↦ H.hasSum_jacobiFun hτ' z') hc
    (fun _ _ _ _ h ↦ jcLevel_disc N H.coeff h) hD (fun D ↦ ?_) τ hτ z
  rw [H.cStar_jcLevel D]
  rfl

/-- **The image** (Eichler–Zagier, Theorem 5.6, at prime `N`), for squarefree `N`: every plus
cusp form of weight `k − ½` on `Γ₀(4N)` is the `h` of a Jacobi cusp form of
weight `k` and index `N` whose coefficients depend only on the discriminant. -/
theorem exists_jacobiForm_of_plusCuspFormLevel [NeZero N] (hN : Squarefree N)
    {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m) (H : PlusCuspFormLevel N k) :
    ∃ (φ : JacobiForm k N) (c : ℤ → ℤ → ℂ)
      (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
        HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
          (φ.toFun τ z))
      (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0),
      (∀ n r n' r' : ℤ, 4 * N * n - r ^ 2 = 4 * N * n' - r' ^ 2 → c n r = c n' r') ∧
      (toPlusCuspFormLevel N hkm hm φ hc hcusp).coeff = H.coeff :=
  ⟨H.toJacobiForm hN ⟨m, by omega⟩, jcLevel N H.coeff, fun _ hτ z ↦ H.hasSum_jacobiFun hτ z,
    fun _ _ h ↦ H.jcLevel_eq_zero h, fun _ _ _ _ h ↦ jcLevel_disc N H.coeff h,
    toPlusCuspFormLevel_toJacobiForm_coeff N hN hkm hm H⟩

end TauTrack.Siegel.PlusSpace
