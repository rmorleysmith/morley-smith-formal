module

public import TauTrack.SiegelEisenstein.GarrettPullback
public import TauTrack.Siegel.FundamentalDomain
public import TauTrack.Siegel.Theta
public import TauCeti.Analysis.Complex.UniformLimit
public import TauTrack.Siegel.SiegelPhiHom
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# The genus-two Siegel Eisenstein series as a Siegel modular form

`SiegelEisenstein/LagrangianNonSplitSum.lean` wrote the weight-`k` Siegel Eisenstein series of degree two as a sum
over Plücker points, `Pl_k(z, τ, w) = Σ_p ⟨p, π(z, τ, w)⟩^{−k}`, and `SiegelEisenstein/GarrettPullback.lean` proved
Garrett's formula for its values on the diagonal. Here the series becomes an element of
`M_k(Sp₄(ℤ))` in the corpus's sense (`SiegelModularForm (Fin 2) k`), and Garrett's formula
becomes a statement about the restriction map `M_k(Sp₄(ℤ)) → M_k ⊗ M_k`.

* `pairZ`, `pairZ_plucker`: the pairing at a symmetric `Z` is `det(CZ + D)`.
* `pairZ_smul`, `slash_siegelE2Fun`: **`Sp₄(ℤ)` invariance**, from the cocycle relation and the
  permutation `p ↦ p·γ^{(2)}` of the Plücker points.
* `sq_pair_ge`: **`|⟨p, π(X + iY)⟩|² = d′² + a² det(Y)² + tr((P′Y)²)`**, where `d′ = ⟨p, π(X)⟩`
  and `P′ = P + a·adj X` are the coordinates of `p` translated by `X` (the Plücker relation
  `ad − bc = −x²` is what makes the cross terms cancel), and on `Y ≥ κ` this is at least
  `d′² + a²κ⁴ + κ² tr P′²`. The two positivity facts `tr(P²E) ≥ 0`, `tr(PEPE) ≥ 0` for `E ≥ 0`
  are `trP2E_nonneg`, `trPEPE_nonneg`, each a sum of squares.
* `norm_castv_le`: the five coordinates `a, b, c, d, x` control the sup norm on Plücker points
  (the sixth is `p₁₃ = −p₀₂`, the Lagrangian condition).
* `lower_Lfun`, `lower_pairZ`: **`|⟨p, π(Z)⟩| ≥ κ²/(6(1 + R)²) · ‖p‖`** on
  `Im Z ≥ κ`, `|Re Z_{ij}| ≤ R`, for `0 < κ ≤ 1`.
* `isBoundedAtInfinity_siegelE2Fun`: bounded on `Im Z ≥ 1` (shear into `|Re Z_{ij}| ≤ ½`).
* `differentiableOn_e2Ext`, `isHolomorphic_siegelE2Fun`: holomorphic, by locally uniform
  convergence and TauCeti's uniform-limit theorem in several variables.
* `siegelEisenstein2 k hk : SiegelModularForm (Fin 2) k` for `k > 6`, with
  `siegelEisenstein2_diagZ`: on `diag(z, w)` it is `Pl_k(z, 0, w)/2`.
* `garrett_restriction`: **Garrett's formula for the restriction of `E⁽²⁾_k` to `ℍ × ℍ`**,
  `ζ(k)ζ(2k − 2)(E⁽²⁾_k|_{diag} − E_k ⊗ E_k) = Σ_F 2C_k L(Sym² F, 2k − 2)/⟨F, F⟩ · F ⊗ F`.
* `siegelPhi_siegelEisenstein2`: **`Φ E⁽²⁾_k = E_k`** for even `k > 6`, read off Garrett's
  formula through the corpus's limit description of `Φ` (`tendsto_siegelPhi`): on the diagonal,
  `E_k(w) → 1` and every cusp form `F(w) → 0` as `Im w → ∞`.

## Status (29 Nov 2026)

* Proved: everything above, standard axioms only.
* `k > 6` comes from the sup-norm lattice sum over `ℤ⁶` (`summable_bound`); the classical range
  is `k > 3`. Moderate (sum over the five-dimensional cone).
* Not shown: the Fourier coefficients of `E⁽²⁾_k` (Maass's formula via Cohen's function `H(k − 1, N)`),
  and that `E⁽²⁾_k` spans the orthogonal complement of the cusp forms with the Klingen
  Eisenstein series. Both substantial.
-/

@[expose] public section

open Matrix Metric Filter

namespace TauTrack.Siegel


/-- The Plücker pairing at a `2 × 2` matrix: `⟨p, π(Z)⟩` with `z = Z₀₀`, `τ = Z₀₁`, `w = Z₁₁`. -/
def pairZ (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Lfun p (Z 0 0) (Z 0 1) (Z 1 1)

theorem eq_of_isSymm {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsSymm) :
    Z = !![Z 0 0, Z 0 1; Z 0 1, Z 1 1] := by
  have h : Z 1 0 = Z 0 1 := by
    have := congrFun (congrFun hZ 0) 1
    simpa [transpose_apply] using this
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]

theorem pairZ_plucker (γ : symplecticGroup (Fin 2) ℤ) (Z : SiegelUpperHalfSpace (Fin 2)) :
    pairZ (plucker γ.1) Z.1 = j (ofInt γ).1 Z.1 := by
  rw [pairZ, Lfun_plucker, ← eq_of_isSymm Z.2.1]

theorem pluckerPerm_plucker (γ δ : symplecticGroup (Fin 2) ℤ) :
    ((pluckerPerm γ ⟨plucker δ.1, δ, rfl⟩ : pluckerSet 2) : _ → ℤ) = plucker (δ * γ).1 := by
  show plucker δ.1 ᵥ* compoundSp γ.1 = plucker (δ.1 * γ.1)
  rw [plucker_mul]; rfl

/-- **The term relation**: `j(γ, Z)^{−k} ⟨p, π(γZ)⟩^{−k} = ⟨p·γ, π(Z)⟩^{−k}`. -/
theorem pairZ_smul (k : ℤ) (γ : symplecticGroup (Fin 2) ℤ) (Z : SiegelUpperHalfSpace (Fin 2))
    (p : pluckerSet 2) :
    j (ofInt γ).1 Z.1 ^ (-k) * pairZ p.1 (ofInt γ • Z).1 ^ (-k) =
      pairZ (pluckerPerm γ p).1 Z.1 ^ (-k) := by
  obtain ⟨p, δ, rfl⟩ := p
  rw [pluckerPerm_plucker, pairZ_plucker, pairZ_plucker, map_mul, Submonoid.coe_mul,
    j_mul _ _ (isUnit_den (ofInt γ).2 Z.2), smul_val, mul_zpow, mul_comm]

/-- **The genus-two Siegel Eisenstein series of weight `k`**, `½ Σ_p ⟨p, π(Z)⟩^{−k}` over the
Plücker points: each coset of `P(ℤ) \ Sp(4, ℤ)` appears twice, as `±p`. -/
noncomputable def siegelE2Fun (k : ℕ) (Z : SiegelUpperHalfSpace (Fin 2)) : ℂ :=
  (1 / 2) * ∑' p : pluckerSet 2, pairZ p.1 Z.1 ^ (-(k : ℤ))

theorem slash_siegelE2Fun (k : ℕ) (γ : symplecticGroup (Fin 2) ℤ) :
    slash k (ofInt γ) (siegelE2Fun k) = siegelE2Fun k := by
  funext Z
  rw [slash_apply, siegelE2Fun, siegelE2Fun, mul_left_comm, ← tsum_mul_left]
  congr 1
  simp_rw [pairZ_smul]
  exact (pluckerPerm γ).tsum_eq (fun p ↦ pairZ p.1 Z.1 ^ (-(k : ℤ)))

/-- **On the diagonal it is the Plücker series of `SiegelEisenstein/GarrettPullback.lean`**, halved. -/
theorem siegelE2Fun_diagZ (k : ℕ) (z w : UpperHalfPlane) :
    siegelE2Fun k (diagZ z w) = holPl k z 0 w / 2 := by
  rw [siegelE2Fun, holPl, diagZ_val]
  simp [pairZ]
  ring





theorem trP2E_nonneg (b c x e₁ e₂ e₁₂ : ℝ) (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h : e₁₂ ^ 2 ≤ e₁ * e₂) :
    0 ≤ (b ^ 2 + x ^ 2) * e₁ + (c ^ 2 + x ^ 2) * e₂ - 2 * x * (b + c) * e₁₂ := by
  rcases h1.lt_or_eq with h1 | h1
  · have key : e₁ * ((b ^ 2 + x ^ 2) * e₁ + (c ^ 2 + x ^ 2) * e₂ - 2 * x * (b + c) * e₁₂) =
        (b * e₁ - x * e₁₂) ^ 2 + (-x * e₁ + c * e₁₂) ^ 2 + (c ^ 2 + x ^ 2) * (e₁ * e₂ - e₁₂ ^ 2) := by
      ring
    have hs := sub_nonneg.mpr h
    refine (mul_nonneg_iff_of_pos_left h1).mp ?_
    rw [key]; positivity
  · subst h1
    have : e₁₂ = 0 := by nlinarith [sq_nonneg e₁₂]
    subst this
    nlinarith [sq_nonneg c, sq_nonneg x]

theorem trPEPE_nonneg (b c x e₁ e₂ e₁₂ : ℝ) (h1 : 0 ≤ e₁) (h : e₁₂ ^ 2 ≤ e₁ * e₂) :
    0 ≤ b ^ 2 * e₁ ^ 2 + c ^ 2 * e₂ ^ 2 + 2 * b * c * e₁₂ ^ 2 + 2 * x ^ 2 * (e₁ * e₂ + e₁₂ ^ 2) -
      4 * x * e₁₂ * (b * e₁ + c * e₂) := by
  rcases h1.lt_or_eq with h1 | h1
  · have key : e₁ ^ 2 * (b ^ 2 * e₁ ^ 2 + c ^ 2 * e₂ ^ 2 + 2 * b * c * e₁₂ ^ 2 +
        2 * x ^ 2 * (e₁ * e₂ + e₁₂ ^ 2) - 4 * x * e₁₂ * (b * e₁ + c * e₂)) =
        (b * e₁ ^ 2 - 2 * x * e₁ * e₁₂ + c * e₁₂ ^ 2) ^ 2 +
          2 * (e₁ * e₂ - e₁₂ ^ 2) * (-x * e₁ + c * e₁₂) ^ 2 + (e₁ * e₂ - e₁₂ ^ 2) ^ 2 * c ^ 2 := by
      ring
    have hs := sub_nonneg.mpr h
    refine (mul_nonneg_iff_of_pos_left (by positivity : 0 < e₁ ^ 2)).mp ?_
    rw [key]; positivity
  · subst h1
    have : e₁₂ = 0 := by nlinarith [sq_nonneg e₁₂]
    subst this
    nlinarith [sq_nonneg (c * e₂)]


/-- **The lower bound on `Im Z ≥ κ`**: with `d′ = ⟨p, π(X)⟩` and `P′ = P + a·adj X`,
`|⟨p, π(X + iY)⟩|² = d′² + a² det(Y)² + tr((P′Y)²) ≥ d′² + a²κ⁴ + κ² tr P′²`. -/
theorem sq_pair_ge (a b c d x x₁ x₂ x₁₂ y₁ y₂ y₁₂ κ : ℝ) (hκ : 0 ≤ κ)
    (hrel : a * d - b * c = -x ^ 2) (h1 : κ ≤ y₁) (h2 : κ ≤ y₂)
    (h : y₁₂ ^ 2 ≤ (y₁ - κ) * (y₂ - κ)) :
    (a * (x₁ * x₂ - x₁₂ ^ 2) + b * x₁ + c * x₂ + d - 2 * x * x₁₂) ^ 2 + a ^ 2 * κ ^ 4 +
      κ ^ 2 * ((b + a * x₂) ^ 2 + (c + a * x₁) ^ 2 + 2 * (x + a * x₁₂) ^ 2) ≤
    (a * (x₁ * x₂ - y₁ * y₂ - x₁₂ ^ 2 + y₁₂ ^ 2) + b * x₁ + c * x₂ + d - 2 * x * x₁₂) ^ 2 +
      (a * (x₁ * y₂ + y₁ * x₂ - 2 * x₁₂ * y₁₂) + b * y₁ + c * y₂ - 2 * x * y₁₂) ^ 2 := by
  have hA := trP2E_nonneg (b + a * x₂) (c + a * x₁) (x + a * x₁₂) (y₁ - κ) (y₂ - κ) y₁₂ (sub_nonneg.2 h1) (sub_nonneg.2 h2) h
  have hB := trPEPE_nonneg (b + a * x₂) (c + a * x₁) (x + a * x₁₂) (y₁ - κ) (y₂ - κ) y₁₂ (sub_nonneg.2 h1) h
  have hD : κ ^ 2 ≤ y₁ * y₂ - y₁₂ ^ 2 := by
    nlinarith [mul_nonneg hκ (sub_nonneg.2 h1), mul_nonneg hκ (sub_nonneg.2 h2)]
  have hD2 : κ ^ 4 ≤ (y₁ * y₂ - y₁₂ ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg κ) hD 2
    calc κ ^ 4 = (κ ^ 2) ^ 2 := by ring
      _ ≤ _ := this
  have key : (a * (x₁ * x₂ - y₁ * y₂ - x₁₂ ^ 2 + y₁₂ ^ 2) + b * x₁ + c * x₂ + d - 2 * x * x₁₂) ^ 2 +
      (a * (x₁ * y₂ + y₁ * x₂ - 2 * x₁₂ * y₁₂) + b * y₁ + c * y₂ - 2 * x * y₁₂) ^ 2 =
      (a * (x₁ * x₂ - x₁₂ ^ 2) + b * x₁ + c * x₂ + d - 2 * x * x₁₂) ^ 2 + a ^ 2 * κ ^ 4 +
      κ ^ 2 * ((b + a * x₂) ^ 2 + (c + a * x₁) ^ 2 + 2 * (x + a * x₁₂) ^ 2) + a ^ 2 * ((y₁ * y₂ - y₁₂ ^ 2) ^ 2 - κ ^ 4) + 2 * κ * (((b + a * x₂) ^ 2 + (x + a * x₁₂) ^ 2) * (y₁ - κ) + ((c + a * x₁) ^ 2 + (x + a * x₁₂) ^ 2) * (y₂ - κ) - 2 * (x + a * x₁₂) * ((b + a * x₂) + (c + a * x₁)) * y₁₂) + ((b + a * x₂) ^ 2 * (y₁ - κ) ^ 2 + (c + a * x₁) ^ 2 * (y₂ - κ) ^ 2 + 2 * (b + a * x₂) * (c + a * x₁) * y₁₂ ^ 2 + 2 * (x + a * x₁₂) ^ 2 * ((y₁ - κ) * (y₂ - κ) + y₁₂ ^ 2) - 4 * (x + a * x₁₂) * y₁₂ * ((b + a * x₂) * (y₁ - κ) + (c + a * x₁) * (y₂ - κ))) := by
    linear_combination (-2 * (y₁ * y₂ - y₁₂ ^ 2)) * hrel
  rw [key]
  have := mul_nonneg (sq_nonneg a) (sub_nonneg.2 hD2)
  have := mul_nonneg (mul_nonneg zero_le_two hκ) hA
  linarith



theorem pc_swap (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) (i j : Fin 4) (h : i ≠ j)
    (hs : ({j, i} : Finset (Fin (2 + 2))) ∈ Set.powersetCard (Fin (2 + 2)) 2) :
    p ⟨{j, i}, hs⟩ = pc p i j h := by
  rw [pc]; congr 2; exact Finset.pair_comm j i

theorem pc_one_three {p} (hp : p ∈ pluckerSet 2) : pc p 1 3 (by decide) = -qx p := by
  obtain ⟨γ, rfl⟩ := hp
  have := pl2_isotropic γ
  simp only [pl2] at this
  simp only [qx, pc]; linarith

/-- **Five coordinates control the sup norm on Plücker points**: `p₁₃ = −p₀₂`. -/
theorem norm_castv_le {p} (hp : p ∈ pluckerSet 2) {M : ℝ} (hM : 0 ≤ M)
    (ha : |(qa p : ℝ)| ≤ M) (hb : |(qb p : ℝ)| ≤ M) (hc : |(qc p : ℝ)| ≤ M)
    (hd : |(qd p : ℝ)| ≤ M) (hx : |(qx p : ℝ)| ≤ M) : ‖castv p‖ ≤ M := by
  have h13 := pc_one_three hp
  rw [pi_norm_le_iff_of_nonneg hM]
  rintro ⟨S, hS⟩
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
  rw [Real.norm_eq_abs, castv]
  have hc' : |(pc p 1 2 (by decide) : ℝ)| ≤ M := by
    simpa [qc, abs_neg] using hc
  have h13' : |(pc p 1 3 (by decide) : ℝ)| ≤ M := by
    rw [h13]; push_cast; rwa [abs_neg]
  fin_cases i <;> fin_cases j <;> beta_reduce at hS ⊢
  all_goals first
    | exact absurd rfl hij
    | exact ha | exact hb | exact hd | exact hx | exact hc' | exact h13'
    | (rw [pc_swap p _ _ (by decide)]; first
        | exact ha | exact hb | exact hd | exact hx | exact hc' | exact h13')


theorem abs_five_le (A B C D E : ℝ) : |A - B - C - D + E| ≤ |A| + |B| + |C| + |D| + |E| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B,
    le_abs_self C, neg_abs_le C, le_abs_self D, neg_abs_le D, le_abs_self E, neg_abs_le E]

theorem abs_sub_mul_le {A B y s R : ℝ} (hA : |A| ≤ s) (hB : |B| ≤ s) (hy : |y| ≤ R) :
    |A - B * y| ≤ (1 + R) * s := by
  have hs : 0 ≤ s := (abs_nonneg _).trans hA
  calc |A - B * y| ≤ |A| + |B| * |y| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ s + s * R := by gcongr
    _ = (1 + R) * s := by ring

/-- **The uniform lower bound**: on `Im Z ≥ κ` (`0 < κ ≤ 1`) with `|Re Z_{ij}| ≤ R`,
`|⟨p, π(Z)⟩| ≥ κ² / (6(1 + R)²) · ‖p‖` for every Plücker point `p`. -/
theorem lower_Lfun {κ R : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 ≤ R) {p} (hp : p ∈ pluckerSet 2)
    {z τ w : ℂ} (h1 : κ ≤ z.im) (h2 : κ ≤ w.im) (h : τ.im ^ 2 ≤ (z.im - κ) * (w.im - κ))
    (hz : |z.re| ≤ R) (hτ : |τ.re| ≤ R) (hw : |w.re| ≤ R) :
    κ ^ 2 / (6 * (1 + R) ^ 2) * ‖castv p‖ ≤ ‖Lfun p z τ w‖ := by
  have hre : (Lfun p z τ w).re =
      (qa p : ℝ) * (z.re * w.re - z.im * w.im - τ.re ^ 2 + τ.im ^ 2) + (qb p : ℝ) * z.re + (qc p : ℝ) * w.re + (qd p : ℝ)
        - 2 * (qx p : ℝ) * τ.re := by
    simp only [Lfun, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.sub_im, Complex.intCast_re, Complex.intCast_im, pow_two, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  have him : (Lfun p z τ w).im =
      (qa p : ℝ) * (z.re * w.im + z.im * w.re - 2 * τ.re * τ.im) + (qb p : ℝ) * z.im + (qc p : ℝ) * w.im - 2 * (qx p : ℝ) * τ.im := by
    simp only [Lfun, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.intCast_re, Complex.intCast_im, pow_two, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  set a : ℝ := ((qa p : ℤ) : ℝ)
  set b : ℝ := ((qb p : ℤ) : ℝ)
  set c : ℝ := ((qc p : ℤ) : ℝ)
  set d : ℝ := ((qd p : ℤ) : ℝ)
  set x : ℝ := ((qx p : ℤ) : ℝ)
  have hrel : a * d - b * c = -x ^ 2 := by
    have := rel_of_mem hp; simp only [a, b, c, d, x]; exact_mod_cast this
  have hsq := sq_pair_ge a b c d x z.re w.re τ.re z.im w.im τ.im κ hκ.le hrel h1 h2 h
  have hnorm : ‖Lfun p z τ w‖ ^ 2 = (Lfun p z τ w).re ^ 2 + (Lfun p z τ w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set b' := b + a * w.re
  set c' := c + a * z.re
  set x' := x + a * τ.re
  set d' := a * (z.re * w.re - τ.re ^ 2) + b * z.re + c * w.re + d - 2 * x * τ.re
  set S := d' ^ 2 + a ^ 2 + b' ^ 2 + c' ^ 2 + x' ^ 2
  set s := Real.sqrt S
  have hκ2 : κ ^ 2 ≤ 1 := by
    calc κ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hκ.le hκ1 2
      _ = 1 := one_pow 2
  have hκ4 : κ ^ 4 ≤ κ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hκ2 (sq_nonneg κ)
    calc κ ^ 4 = κ ^ 2 * κ ^ 2 := by ring
      _ ≤ κ ^ 2 * 1 := this
      _ = κ ^ 2 := mul_one _
  have hSd : S = d' ^ 2 + a ^ 2 + b' ^ 2 + c' ^ 2 + x' ^ 2 := rfl
  have q1 := sq_nonneg d'; have q2 := sq_nonneg a; have q3 := sq_nonneg b'
  have q4 := sq_nonneg c'; have q5 := sq_nonneg x'
  have hlow : κ ^ 4 * S ≤ ‖Lfun p z τ w‖ ^ 2 := by
    rw [hnorm, hre, him]
    refine le_trans ?_ hsq
    have r1 := mul_le_mul_of_nonneg_right hκ4 q3
    have r2 := mul_le_mul_of_nonneg_right hκ4 q4
    have r3 := mul_le_mul_of_nonneg_right hκ4 q5
    have r4 := mul_le_mul_of_nonneg_right (hκ4.trans hκ2) q1
    have r5 := mul_nonneg (sq_nonneg κ) q5
    rw [hSd]
    linarith
  have hS0 : 0 ≤ S := by rw [hSd]; positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha : |a| ≤ s := Real.abs_le_sqrt (by rw [hSd]; linarith)
  have hb' : |b'| ≤ s := Real.abs_le_sqrt (by rw [hSd]; linarith)
  have hc' : |c'| ≤ s := Real.abs_le_sqrt (by rw [hSd]; linarith)
  have hx' : |x'| ≤ s := Real.abs_le_sqrt (by rw [hSd]; linarith)
  have hd' : |d'| ≤ s := Real.abs_le_sqrt (by rw [hSd]; linarith)
  have hb : |b| ≤ (1 + R) * s := by
    have := abs_sub_mul_le hb' ha hw; rwa [show b' - a * w.re = b by ring] at this
  have hc : |c| ≤ (1 + R) * s := by
    have := abs_sub_mul_le hc' ha hz; rwa [show c' - a * z.re = c by ring] at this
  have hx : |x| ≤ (1 + R) * s := by
    have := abs_sub_mul_le hx' ha hτ; rwa [show x' - a * τ.re = x by ring] at this
  have hu : |z.re * w.re - τ.re ^ 2| ≤ 2 * R ^ 2 := by
    calc |z.re * w.re - τ.re ^ 2| ≤ |z.re| * |w.re| + |τ.re| ^ 2 := by
          rw [← abs_mul, ← sq_abs τ.re]
          exact (abs_sub _ _).trans (by rw [abs_pow, sq_abs, sq_abs])
      _ ≤ R * R + R ^ 2 := by gcongr
      _ = 2 * R ^ 2 := by ring
  have hd : |d| ≤ 6 * (1 + R) ^ 2 * s := by
    have e : d = d' - a * (z.re * w.re - τ.re ^ 2) - b * z.re - c * w.re + 2 * x * τ.re := by ring
    rw [e]
    refine (abs_five_le _ _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
    calc |d'| + |a| * |z.re * w.re - τ.re ^ 2| + |b| * |z.re| + |c| * |w.re| + 2 * |x| * |τ.re|
        ≤ s + s * (2 * R ^ 2) + (1 + R) * s * R + (1 + R) * s * R + 2 * ((1 + R) * s) * R := by
          gcongr
      _ ≤ 6 * (1 + R) ^ 2 * s := by
          have := mul_nonneg hR hs0; have := mul_nonneg (mul_nonneg hR hR) hs0; linarith
  have hK : (1 + R) * s ≤ 6 * (1 + R) ^ 2 * s := by
    have := mul_nonneg hR hs0; have := mul_nonneg (mul_nonneg hR hR) hs0; linarith
  have hK1 : s ≤ 6 * (1 + R) ^ 2 * s := by
    have := mul_nonneg hR hs0; have := mul_nonneg (mul_nonneg hR hR) hs0; linarith
  have hcast : ‖castv p‖ ≤ 6 * (1 + R) ^ 2 * s := by
    refine norm_castv_le hp (by positivity) (ha.trans hK1) (hb.trans hK) (hc.trans hK) hd
      (hx.trans hK)
  have hks : κ ^ 2 * s ≤ ‖Lfun p z τ w‖ := by
    have : (κ ^ 2 * s) ^ 2 ≤ ‖Lfun p z τ w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS0]
      calc (κ ^ 2) ^ 2 * S = κ ^ 4 * S := by ring
        _ ≤ _ := hlow
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp this
  calc κ ^ 2 / (6 * (1 + R) ^ 2) * ‖castv p‖ ≤ κ ^ 2 / (6 * (1 + R) ^ 2) * (6 * (1 + R) ^ 2 * s) := by
        gcongr
    _ = κ ^ 2 * s := by field_simp
    _ ≤ _ := hks


/-! ## Regions `Im Z ≥ κ`, `|Re Z| ≤ R` -/

theorem psd_two {Y : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℝ} (h : (Y - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)
    (hY : Y 1 0 = Y 0 1) :
    κ ≤ Y 0 0 ∧ κ ≤ Y 1 1 ∧ Y 0 1 ^ 2 ≤ (Y 0 0 - κ) * (Y 1 1 - κ) := by
  have h0 : 0 ≤ (Y - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := h.diag_nonneg
  have h1 : 0 ≤ (Y - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 := h.diag_nonneg
  have hd := h.det_nonneg
  rw [det_fin_two] at hd
  simp [hY] at h0 h1 hd
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- **The lower bound at a symmetric matrix** with `Im W ≥ κ` and `|Re W_{ij}| ≤ R`. -/
theorem lower_pairZ {κ R : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 ≤ R) {p} (hp : p ∈ pluckerSet 2)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.IsSymm)
    (hY : (W.map Complex.im - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)
    (hX : ∀ i j, |(W i j).re| ≤ R) :
    κ ^ 2 / (6 * (1 + R) ^ 2) * ‖castv p‖ ≤ ‖pairZ p W‖ := by
  have hs : W 1 0 = W 0 1 := by
    have := congrFun (congrFun hW 0) 1; simpa [transpose_apply] using this
  obtain ⟨h1, h2, h3⟩ := psd_two hY (by simp [hs])
  simp only [map_apply] at h1 h2 h3
  exact lower_Lfun hκ hκ1 hR hp h1 h2 h3 (hX 0 0) (hX 0 1) (hX 1 1)

theorem norm_zpow_le_of_lower {k : ℕ} {m N : ℝ} (hm : 0 < m) (hN : 0 < N) {L : ℂ}
    (hL : m * N ≤ ‖L‖) : ‖L ^ (-(k : ℤ))‖ ≤ (m ^ k)⁻¹ * N ^ (-(k : ℝ)) := by
  rw [norm_zpow, _root_.zpow_neg, zpow_natCast, Real.rpow_neg hN.le, Real.rpow_natCast, ← mul_inv,
    ← mul_pow]
  exact inv_anti₀ (pow_pos (mul_pos hm hN) k) (pow_le_pow_left₀ (mul_pos hm hN).le hL k)

theorem ne_zero_of_lower {m N : ℝ} (hm : 0 < m) (hN : 0 < N) {L : ℂ} (hL : m * N ≤ ‖L‖) :
    L ≠ 0 := by
  rintro rfl; rw [norm_zero] at hL; linarith [mul_pos hm hN]

/-! ## Boundedness at infinity -/

theorem j_gT (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : S.IsSymm) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    j (ofInt (gT S hS)).1 W = 1 := by
  simp [j, den, ofInt_val, gT, fromBlocks_map, cx]

/-- **`E⁽²⁾_k` is bounded on `Im Z ≥ 1`**: shear `Z` into `|Re Z_{ij}| ≤ ½`, then the uniform lower
bound with `κ = 1`, `R = ½` dominates the series by a convergent lattice sum. -/
theorem isBoundedAtInfinity_siegelE2Fun {k : ℕ} (hk : 6 < k) :
    IsBoundedAtInfinity (siegelE2Fun k) := by
  set m : ℝ := 1 ^ 2 / (6 * (1 + 1 / 2) ^ 2)
  have hm : 0 < m := by positivity
  refine ⟨1, ‖(1 / 2 : ℂ)‖ * ∑' p : pluckerSet 2, (m ^ k)⁻¹ * ‖castv p.1‖ ^ (-(k : ℝ)),
    fun Z hZ ↦ ?_⟩
  obtain ⟨S, hS, hred⟩ := exists_shearReduced Z
  have e : siegelE2Fun k Z = siegelE2Fun k (ofInt (gT S hS) • Z) := by
    have := congrFun (slash_siegelE2Fun k (gT S hS)) Z
    rw [slash_apply, j_gT, _root_.one_zpow, one_mul] at this
    exact this.symm
  have him : (ofInt (gT S hS) • Z).1.map Complex.im = Z.1.map Complex.im := by
    rw [smul_gT_val]; ext i j; simp
  rw [e, siegelE2Fun, norm_mul]
  gcongr
  refine tsum_of_norm_bounded (summable_bound hk m).hasSum fun p ↦ ?_
  refine norm_zpow_le_of_lower hm (castv_ne_zero p.2 Z) ?_
  exact lower_pairZ one_pos le_rfl (by norm_num) p.2 (ofInt (gT S hS) • Z).2.1 (by rwa [him])
    hred

/-! ## Holomorphy -/

theorem symPart_of_apply (X : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) :
    symPart (Matrix.of X) i j = (1 / 2) * (X i j + X j i) := by
  simp [symPart]

theorem differentiable_pairZ_symPart (p : Set.powersetCard (Fin (2 + 2)) 2 → ℤ) :
    Differentiable ℂ fun X : Fin 2 → Fin 2 → ℂ ↦ pairZ p (symPart (Matrix.of X)) := by
  have e : (fun X : Fin 2 → Fin 2 → ℂ ↦ pairZ p (symPart (Matrix.of X))) = fun X ↦
      Lfun p ((1 / 2) * (X 0 0 + X 0 0)) ((1 / 2) * (X 0 1 + X 1 0)) ((1 / 2) * (X 1 1 + X 1 1)) := by
    funext X; simp only [pairZ, symPart_of_apply]
  rw [e]; unfold Lfun; fun_prop

/-- The series on the open set `domain (Fin 2)` of square matrices with symmetric part in `ℍ₂`. -/
noncomputable def e2Ext (k : ℕ) (X : Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑' p : pluckerSet 2, pairZ p.1 (symPart (Matrix.of X)) ^ (-(k : ℤ))

theorem norm_entry_le (X : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) : ‖X i j‖ ≤ ‖X‖ :=
  (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)

/-- **Holomorphy**: locally uniform convergence (the lower bound on a neighbourhood
`Im ≥ κ`, `|Re| ≤ ‖X₀‖ + 1`) and the uniform-limit theorem in several variables. -/
theorem differentiableOn_e2Ext {k : ℕ} (hk : 6 < k) :
    DifferentiableOn ℂ (e2Ext k) (domain (Fin 2)) := by
  intro X₀ hX₀
  obtain ⟨c, hc, hP⟩ := exists_pos_posDef_sub hX₀.2
  let g : (Fin 2 → Fin 2 → ℂ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := fun X => imSym X - c • 1
  have hg : Continuous g := continuous_imSym.sub continuous_const
  have ho : IsOpen (g ⁻¹' {A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) | (A : Matrix (Fin 2) (Fin 2) ℝ).PosDef}) :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hg
  have hmem : ∀ X, X ∈ g ⁻¹' {A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) | (A : Matrix (Fin 2) (Fin 2) ℝ).PosDef} ↔
      ((symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    fun X => by simp [g, imSym]
  set U := g ⁻¹' {A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) | (A : Matrix (Fin 2) (Fin 2) ℝ).PosDef} ∩
    ball X₀ 1
  have hU : IsOpen U := ho.inter isOpen_ball
  have hX₀U : X₀ ∈ U := ⟨(hmem X₀).mpr hP, mem_ball_self one_pos⟩
  set κ := min c 1
  set R := ‖X₀‖ + 1
  have hκ : 0 < κ := lt_min hc one_pos
  have hR : 0 ≤ R := by positivity
  set m := κ ^ 2 / (6 * (1 + R) ^ 2)
  have hm : 0 < m := by positivity
  have hlow : ∀ p : pluckerSet 2, ∀ X ∈ U, m * ‖castv p.1‖ ≤ ‖pairZ p.1 (symPart (Matrix.of X))‖ := by
    intro p X hX
    refine lower_pairZ hκ (min_le_right _ _) hR p.2 (symPart_isSymm _)
      (posSemidef_sub_of_le (min_le_left _ _) ((hmem X).mp hX.1).posSemidef) fun i j ↦ ?_
    have hXb : ‖X‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' X X₀
      have h2 : ‖X - X₀‖ < 1 := by rw [← dist_eq_norm]; exact hX.2
      linarith
    rw [symPart_of_apply]
    calc |((1 / 2) * (X i j + X j i)).re| ≤ ‖(1 / 2) * (X i j + X j i)‖ := Complex.abs_re_le_norm _
      _ ≤ (1 / 2) * (‖X i j‖ + ‖X j i‖) := by
          rw [norm_mul]; gcongr
          · norm_num
          · exact norm_add_le _ _
      _ ≤ (1 / 2) * (R + R) := by gcongr <;> exact (norm_entry_le X _ _).trans hXb
      _ = R := by ring
  have hT := tendstoUniformlyOn_tsum (f := fun (p : pluckerSet 2) X ↦
      pairZ p.1 (symPart (Matrix.of X)) ^ (-(k : ℤ))) (summable_bound hk m)
    (fun p X hX ↦ norm_zpow_le_of_lower hm (castv_ne_zero p.2 (diagZ UpperHalfPlane.I UpperHalfPlane.I))
      (hlow p X hX))
  have hD : DifferentiableOn ℂ (e2Ext k) U := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) hU
    refine DifferentiableOn.fun_sum fun p _ ↦ fun X hX ↦ ?_
    exact ((differentiable_pairZ_symPart p.1 X).zpow (Or.inl (ne_zero_of_lower hm
      (castv_ne_zero p.2 (diagZ UpperHalfPlane.I UpperHalfPlane.I)) (hlow p X hX)))).differentiableWithinAt
  exact (hD.differentiableAt (hU.mem_nhds hX₀U)).differentiableWithinAt

theorem isHolomorphic_siegelE2Fun {k : ℕ} (hk : 6 < k) : IsHolomorphic (siegelE2Fun k) := by
  refine ((differentiableOn_e2Ext hk).const_mul (1 / 2 : ℂ)).congr fun X hX ↦ ?_
  rw [extend_apply hX]
  rfl

/-! ## The Siegel modular form -/

/-- **The genus-two Siegel Eisenstein series `E⁽²⁾_k ∈ M_k(Sp₄(ℤ))`** for `k > 6`:
`E⁽²⁾_k(Z) = ½ Σ_p ⟨p, π(Z)⟩^{−k} = Σ_{P(ℤ)\Sp₄(ℤ)} det(CZ + D)^{−k}`. -/
noncomputable def siegelEisenstein2 (k : ℕ) (hk : 6 < k) : SiegelModularForm (Fin 2) k where
  toFun := siegelE2Fun k
  holo := isHolomorphic_siegelE2Fun hk
  slash_eq := slash_siegelE2Fun k
  bdd := isBoundedAtInfinity_siegelE2Fun hk

theorem siegelEisenstein2_apply {k : ℕ} (hk : 6 < k) (Z : SiegelUpperHalfSpace (Fin 2)) :
    siegelEisenstein2 k hk Z = siegelE2Fun k Z := rfl

/-- **The restriction to the diagonal is the Plücker series of Garrett's formula.** -/
theorem siegelEisenstein2_diagZ {k : ℕ} (hk : 6 < k) (z w : UpperHalfPlane) :
    siegelEisenstein2 k hk (diagZ z w) = holPl k z 0 w / 2 :=
  siegelE2Fun_diagZ k z w

/-! ## Garrett's formula as a statement about restriction -/

open UpperHalfPlane hiding I
open scoped Nat Topology MatrixGroups ModularForm ComplexOrder
open TauCeti HeckeRing.GL2 ArithmeticFunction EisensteinSeries

/-- **Garrett's pullback formula, read through the Siegel modular form**: the restriction of
`E⁽²⁾_k ∈ M_k(Sp₄(ℤ))` to the diagonal `ℍ × ℍ ↪ ℍ₂` is
`E_k ⊗ E_k + Σ_F c_F F ⊗ F`, with `ζ(k)ζ(2k − 2) c_F = 2 C_k L(Sym² F, 2k − 2)/⟨F, F⟩`. -/
theorem garrett_restriction {k : ℕ} (hk : 6 < k) [Fintype (Newform 1 (k : ℤ))] (z w : ℍ) :
    riemannZeta k * riemannZeta (2 * k - 2) *
      (siegelEisenstein2 k hk (diagZ z w) -
        ModularForm.E (by omega : 3 ≤ k) z * ModularForm.E (by omega : 3 ≤ k) w) =
      ∑ F : Newform 1 (k : ℤ),
        2 * ((-2 * Real.pi * Complex.I) ^ k / (k - 1)!) *
          (((1 / (4 * Real.pi)) ^ ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) : ℝ) : ℂ) *
        LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k - 2) /
          CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F) *
        levelOneNewformBasis _ F z * levelOneNewformBasis _ F w := by
  rw [siegelEisenstein2_diagZ]
  exact garrett_pullback hk z w

theorem diagPoint_eq_diagZ (z w : ℍ) : diagPoint z w = diagZ z w :=
  Subtype.ext (by rw [diagZ_val]; rfl)

theorem riemannZeta_mul_ne_zero {k : ℕ} (hk : 6 < k) :
    riemannZeta k * riemannZeta (2 * k - 2) ≠ 0 := by
  refine mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re ?_) (riemannZeta_ne_zero_of_one_lt_re ?_)
  · simp; exact_mod_cast (by omega : 1 < k)
  · simp; have : (7 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

/-- **Siegel's `Φ` sends `E⁽²⁾_k` to `E_k`** (`k > 6` even), read off Garrett's formula: on the
diagonal, `E_k(w) → 1` and every cusp form `F(w) → 0` as `Im w → ∞`. -/
theorem siegelPhi_siegelEisenstein2 {k : ℕ} (hk : 6 < k) (he : Even k)
    [Fintype (Newform 1 (k : ℤ))] (z : ℍ) :
    (siegelEisenstein2 k hk).siegelPhi z = ModularForm.E (by omega : 3 ≤ k) z := by
  set Zt := riemannZeta k * riemannZeta (2 * k - 2)
  have hZ : Zt ≠ 0 := riemannZeta_mul_ne_zero hk
  set c : Newform 1 (k : ℤ) → ℂ := fun F ↦
    2 * ((-2 * Real.pi * Complex.I) ^ k / (k - 1)!) *
      (((1 / (4 * Real.pi)) ^ ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) : ℝ) : ℂ) *
    LSeries (fun n ↦ TauTrack.RankinSelberg.symSq F n) (2 * k - 2) /
      CuspForm.peterssonInnerFd (levelOneNewformBasis _ F) (levelOneNewformBasis _ F)
  have key : ∀ w : ℍ, siegelEisenstein2 k hk (diagPoint z w) =
      ModularForm.E (by omega : 3 ≤ k) z * ModularForm.E (by omega : 3 ≤ k) w +
        Zt⁻¹ * ∑ F : Newform 1 (k : ℤ), c F * levelOneNewformBasis _ F z * levelOneNewformBasis _ F w := by
    intro w
    have h := garrett_restriction hk z w
    rw [diagPoint_eq_diagZ]
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hZ, one_mul]
    ring
  have h1 := (siegelEisenstein2 k hk).tendsto_siegelPhi z
  have h2 : Filter.Tendsto (fun w : ℍ ↦
      ModularForm.E (by omega : 3 ≤ k) z * ModularForm.E (by omega : 3 ≤ k) w +
        Zt⁻¹ * ∑ F : Newform 1 (k : ℤ), c F * levelOneNewformBasis _ F z * levelOneNewformBasis _ F w)
      atImInfty (𝓝 (ModularForm.E (by omega : 3 ≤ k) z * 1 +
        Zt⁻¹ * ∑ F : Newform 1 (k : ℤ), c F * levelOneNewformBasis _ F z * 0)) := by
    refine (tendsto_const_nhds.mul (EisensteinSeries.tendsto_E_atImInfty _ he)).add
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun F _ ↦ tendsto_const_nhds.mul ?_))
    exact CuspFormClass.zero_at_infty (levelOneNewformBasis _ F)
  simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h2
  exact tendsto_nhds_unique (h1.congr key) h2

end TauTrack.Siegel

