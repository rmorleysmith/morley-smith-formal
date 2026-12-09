module

public import TauTrack.Siegel.PlusSpaceLevel
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus

/-!
# Laws of half-integral weight with a character, and Tunnell's forms

`HalfIntegralLaw L n χ f` says that `f` transforms on `Γ₀(L)` like a form of weight `n/2` with the
theta multiplier and the character `χ`:

  `f(γ z) = χ(d) · j(γ, z)^n · f(z)`  for `γ = (a b; c d) ∈ Γ₀(L)`,

with `j(γ, z) = θ(γ z)/θ(z)` (`TauCeti.thetaAutomorphy`). This is Shimura's normalisation (1973):
weight `n/2` and character `χ`. The laws form a graded monoid: exponents add and characters
multiply (`HalfIntegralLaw.mul`), as for eta quotients (`PsiRankinSelberg/EtaCharMul`). The members proved here:

* `halfIntegralLaw_thetaScaled`: `θ(m z)` has `n = 1` on `Γ₀(4m)` with the character `(m/d)`.
  The matrix `(a, m b; c/m, d) ∈ Γ₀(4)` carries `m z` to `m · γ z`, and the Kronecker symbol is
  multiplicative in its numerator.
* `halfIntegralLaw_qser_cStar`: the `h` of a Jacobi form of even weight `k` and index `N`
  (`PlusSpaceLevel`) has `n = 2k − 1` on `Γ₀(4N)` with trivial character.
* `halfIntegralLaw_of_integral`: a law of integral weight `k` with character `χ` on `Γ₀(L)`,
  `4 ∣ L`, is the law `n = 2k` with character `χ · (−1/·)^k`, since `j² = (−1/d)(cz + d)`.
  So every eta quotient of level `4 ∣ N` enters (`halfIntegralLaw_etaQuotient`, from the
  Newman–Gordon–Hughes–Ligozat law in TauCeti).

**Tunnell's forms** (Tunnell 1983, the congruent number problem): the ternary theta series
`θ(z)θ(2z)θ(8z)` and `θ(z)θ(2z)θ(32z)` (generating functions of `x² + 2y² + 8z²` and
`x² + 2y² + 32z²`) have weight `3/2` with trivial character on `Γ₀(32)` and `Γ₀(128)`; and
`η(8z)η(16z)θ(2z)`, `η(8z)η(16z)θ(4z)` have weight `3/2` on `Γ₀(128)` with characters `1` and
`(2/·)`. The last two follow from the eta monoid and the theta monoid together.
-/

@[expose] public section

open Complex
open scoped Real UpperHalfPlane MatrixGroups ModularForm

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti TauCeti.ModularForm CongruenceSubgroup

variable {k : ℤ}

/-! ### `θ(m z)` on `Γ₀(4m)` -/

/-- `(m c / d) = (m / d)(c / d)` for a positive integer `m` and every `c, d`. -/
theorem kroneckerSym_natCast_mul_left {m : ℕ} (hm : 0 < m) (c d : ℤ) :
    kroneckerSym (m * c) d = kroneckerSym m d * kroneckerSym c d := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [mul_zero, kroneckerSym_zero_left]
    by_cases h : d = 1 ∨ d = -1
    · rcases h with rfl | rfl
      · simp [kroneckerSym_one_right]
      · simp [kroneckerSym_neg_one_right, not_lt.mpr (Int.natCast_nonneg m)]
    · simp [h]
  · exact kroneckerSym_mul_left (by exact_mod_cast hm.ne') hc d

/-- `θ(m z) = Σ_s q^{m s²}`. -/
noncomputable def thetaScaled (m : ℕ) (z : ℂ) : ℂ := jacobiTheta (2 * (m * z))

/-- **`θ(m z)` on `Γ₀(4m)`**: `θ(m · γ z) = (m/d) j(γ, z) θ(m z)`. -/
theorem thetaScaled_smul {m : ℕ} [NeZero m] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * m)) (z : ℍ) :
    thetaScaled m ((γ • z : ℍ) : ℂ) =
      (kroneckerSym m (γ 1 1) : ℂ) * thetaAutomorphy γ z * thetaScaled m z := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ 1 0 = m * (4 * c) := by
    obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
    exact ⟨t, by rw [ht]; push_cast; ring⟩
  have hγ' : conjScale m γ (4 * c) hc ∈ Gamma0 4 :=
    mem_Gamma0_iff_dvd.mpr (by simp [coe_conjScale])
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr ⟨m * c, by rw [hc]; push_cast; ring⟩
  have h1 := jacobiTheta_two_mul_smul_of_mem_Gamma0 hγ' (scaleGL m • z)
  rw [conjScale_smul_scaleGL_smul, coe_scaleGL_smul, coe_scaleGL_smul] at h1
  unfold thetaScaled
  rw [h1, thetaAutomorphy_eq_of_mem_Gamma0 hγ4 z]
  have e11 : (conjScale m γ (4 * c) hc) 1 1 = γ 1 1 := by simp [coe_conjScale]
  have e10 : (conjScale m γ (4 * c) hc) 1 0 = 4 * c := by simp [coe_conjScale]
  have hcop : (m : ℤ).gcd (γ 1 1) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact (γ.isCoprime_row 1).of_isCoprime_of_dvd_left ⟨4 * c, hc⟩
  have hsq : (kroneckerSym m (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one hcop
  have hs : ((4 * c : ℤ) : ℂ) * (m * (z : ℂ)) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * z + γ 1 1 := by
    rw [hc]; push_cast; ring
  have hK : kroneckerSym (γ 1 0) (γ 1 1) = kroneckerSym m (γ 1 1) * kroneckerSym (4 * c) (γ 1 1) := by
    rw [hc, kroneckerSym_natCast_mul_left hm]
  rw [e11, e10, hs, hK, Int.cast_mul]
  linear_combination (-((thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (4 * c) (γ 1 1) : ℂ) *
    Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1) * jacobiTheta (2 * (m * (z : ℂ))))) * hsq

/-! ### The predicate and its monoid structure -/

/-- **`f` has weight `n/2` on `Γ₀(L)` with the theta multiplier and the character `χ`**:
`f(γ z) = χ(d) j(γ, z)^n f(z)` for every `γ ∈ Γ₀(L)` and `z ∈ ℍ`. -/
def HalfIntegralLaw (L : ℕ) (n : ℤ) (χ : ℤ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 L → ∀ z : ℍ,
    f ((γ • z : ℍ) : ℂ) = χ (γ 1 1) * thetaAutomorphy γ z ^ n * f z

namespace HalfIntegralLaw

variable {L L' : ℕ} {n n' : ℤ} {χ ψ : ℤ → ℂ} {f g : ℂ → ℂ}

/-- The unit: constants have `n = 0` and trivial character. -/
theorem const (a : ℂ) : HalfIntegralLaw L 0 1 fun _ ↦ a := fun _ _ _ ↦ by simp

/-- **Exponents add and characters multiply.** -/
theorem mul (hf : HalfIntegralLaw L n χ f) (hg : HalfIntegralLaw L n' ψ g) :
    HalfIntegralLaw L (n + n') (χ * ψ) (f * g) := fun γ hγ z ↦ by
  simp only [Pi.mul_apply, hf γ hγ z, hg γ hγ z, zpow_add₀ (thetaAutomorphy_ne_zero γ z)]
  ring

theorem add (hf : HalfIntegralLaw L n χ f) (hg : HalfIntegralLaw L n χ g) :
    HalfIntegralLaw L n χ (f + g) := fun γ hγ z ↦ by
  simp only [Pi.add_apply, hf γ hγ z, hg γ hγ z]
  ring

theorem sub (hf : HalfIntegralLaw L n χ f) (hg : HalfIntegralLaw L n χ g) :
    HalfIntegralLaw L n χ (f - g) := fun γ hγ z ↦ by
  simp only [Pi.sub_apply, hf γ hγ z, hg γ hγ z]
  ring

theorem const_mul (a : ℂ) (hf : HalfIntegralLaw L n χ f) :
    HalfIntegralLaw L n χ fun z ↦ a * f z := fun γ hγ z ↦ by
  simp only [hf γ hγ z]
  ring

/-- A law on `Γ₀(L)` holds on `Γ₀(L')` for `L ∣ L'`. -/
theorem of_dvd (h : L ∣ L') (hf : HalfIntegralLaw L n χ f) : HalfIntegralLaw L' n χ f :=
  fun γ hγ z ↦ hf γ (mem_Gamma0_iff_dvd.mpr
    (dvd_trans (Int.natCast_dvd_natCast.mpr h) (mem_Gamma0_iff_dvd.mp hγ))) z

theorem congr_char (hf : HalfIntegralLaw L n χ f)
    (h : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 L → χ (γ 1 1) = ψ (γ 1 1)) : HalfIntegralLaw L n ψ f :=
  fun γ hγ z ↦ by rw [hf γ hγ z, h γ hγ]

theorem of_exp_eq (hf : HalfIntegralLaw L n χ f) (h : n = n') : HalfIntegralLaw L n' χ f :=
  h ▸ hf

end HalfIntegralLaw

/-! ### Members -/

/-- `θ(m z)`: weight `1/2` on `Γ₀(4m)` with the character `(m/·)`. -/
theorem halfIntegralLaw_thetaScaled (m : ℕ) [NeZero m] :
    HalfIntegralLaw (4 * m) 1 (fun d ↦ (kroneckerSym m d : ℂ)) (thetaScaled m) :=
  fun γ hγ z ↦ by rw [thetaScaled_smul hγ z, zpow_one]

/-- **The `h` of a Jacobi form of even weight `k` and index `N`**: weight `k − ½` on `Γ₀(4N)`. -/
theorem halfIntegralLaw_qser_cStar (N : ℕ) [NeZero N] (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) (hk : Even k) :
    HalfIntegralLaw (4 * N) (2 * k - 1) 1 (qser (cStar N c)) :=
  fun _ hγ z ↦ by rw [qser_cStar_smul N φ (c := c) hc hk hγ z, Pi.one_apply, one_mul]

/-- **Integral weight inside half-integral weight**: on `Γ₀(L)` with `4 ∣ L`, the law
`f(γz) = χ(d)(cz + d)^k f(z)` is the law of weight `2k/2` with character `χ · (−1/·)^k`. -/
theorem halfIntegralLaw_of_integral {L : ℕ} (h4 : 4 ∣ L) {k : ℤ} {χ : ℤ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 L → ∀ z : ℍ,
      f ((γ • z : ℍ) : ℂ) = χ (γ 1 1) * ((γ 1 0 : ℂ) * z + γ 1 1) ^ k * f z) :
    HalfIntegralLaw L (2 * k) (fun d ↦ χ d * (kroneckerSym (-1) d : ℂ) ^ k) f := by
  intro γ hγ z
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr
    (dvd_trans (Int.natCast_dvd_natCast.mpr h4) (mem_Gamma0_iff_dvd.mp hγ))
  have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
  have hj2 := thetaAutomorphy_sq_eq_kroneckerSym_mul hγ4 z
  have hD : (γ 1 0 : ℂ) * z + γ 1 1 =
      (kroneckerSym (-1) (γ 1 1) : ℂ) * thetaAutomorphy γ z ^ 2 := by
    rw [hj2, ← mul_assoc, ← sq, hκ, one_mul]
  rw [hf γ hγ z, hD, mul_zpow, zpow_mul, zpow_ofNat]
  ring

/-- **Eta quotients of level `4 ∣ N`**: `∏ η(δz)^{r_δ}` of weight `k` has weight `2k/2` with
the character `∏_δ (δ/·)^{r_δ}`. -/
theorem halfIntegralLaw_etaQuotient {N : ℕ} [NeZero N] (h4 : 4 ∣ N) {r : ℕ → ℤ} {k : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ) :
    HalfIntegralLaw N (2 * k) (fun d ↦ ∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ r δ)
      (etaQuotient N r) := by
  refine (halfIntegralLaw_of_integral h4 (χ := fun d ↦ (kroneckerSym (-1) d : ℂ) ^ k *
    ∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ r δ) fun γ hγ z ↦ ?_).congr_char fun γ _ ↦ ?_
  · have h := congrFun (etaQuotient_slash_eq_smul hk h24 h24' hγ) z
    rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [ModularGroup.denom_apply] at h
    have hne : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
      rwa [ModularGroup.denom_apply] at this
    rw [zpow_neg, ← div_eq_mul_inv, div_eq_iff (zpow_ne_zero _ hne)] at h
    rw [h]
    ring
  · have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
    have : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ k * (kroneckerSym (-1) (γ 1 1) : ℂ) ^ k = 1 := by
      rw [← mul_zpow, ← sq, hκ, one_zpow]
    linear_combination (∏ δ ∈ N.divisors, (kroneckerSym δ (γ 1 1) : ℂ) ^ r δ) * this

/-- **Example: Igusa's `χ₁₀`.** For every index `N ≥ 1`, the `h` of the `N`-th Fourier–Jacobi
coefficient of `χ₁₀` has weight `19/2` on `Γ₀(4N)` with trivial character. -/
theorem halfIntegralLaw_chiTen (N : ℕ) [NeZero N] :
    HalfIntegralLaw (4 * N) 19 1 (qser (cStar N fun n r ↦ chiTen.coeff (fjMatrix N n r))) :=
  (halfIntegralLaw_qser_cStar N (chiTen.fourierJacobi N)
    (c := fun n r ↦ chiTen.coeff (fjMatrix N n r)) (fun _ hτ z ↦ by exact hasSum_fjCoeff chiTen N hτ z)
    ⟨5, rfl⟩).of_exp_eq (by norm_num)

/-! ### Tunnell's forms of weight `3/2` -/

/-- `(2^{2e} / d) = 1` for odd `d`. -/
theorem kroneckerSym_two_pow_two_mul {d : ℤ} (hd : Odd d) (e : ℕ) :
    kroneckerSym (2 ^ (2 * e)) d = 1 :=
  kroneckerSym_eq_one_of_isSquare ⟨2 ^ e, by ring⟩
    (Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_two_left.mpr hd).pow_left)

/-- `(a/d)(b/d) = (ab/d)` in `ℂ` for nonzero `a, b`. -/
theorem kroneckerSym_mul_cast {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (d : ℤ) :
    (kroneckerSym a d : ℂ) * kroneckerSym b d = kroneckerSym (a * b) d := by
  rw [kroneckerSym_mul_left ha hb, Int.cast_mul]

/-- **Tunnell's first ternary theta series** `θ(z)θ(2z)θ(8z) = Σ q^{x² + 2y² + 8z²}`. -/
noncomputable def tunnellTheta₈ : ℂ → ℂ := thetaScaled 1 * thetaScaled 2 * thetaScaled 8

/-- **Tunnell's second ternary theta series** `θ(z)θ(2z)θ(32z) = Σ q^{x² + 2y² + 32z²}`. -/
noncomputable def tunnellTheta₃₂ : ℂ → ℂ := thetaScaled 1 * thetaScaled 2 * thetaScaled 32

/-- `θ(z)θ(2z)θ(8z)` has weight `3/2` on `Γ₀(32)` with trivial character. -/
theorem halfIntegralLaw_tunnellTheta₈ : HalfIntegralLaw 32 3 1 tunnellTheta₈ := by
  have h1 := (halfIntegralLaw_thetaScaled 1).of_dvd (L' := 32) (by norm_num)
  have h2 := (halfIntegralLaw_thetaScaled 2).of_dvd (L' := 32) (by norm_num)
  have h8 := (halfIntegralLaw_thetaScaled 8).of_dvd (L' := 32) (by norm_num)
  refine (((h1.mul h2).mul h8).of_exp_eq (by norm_num)).congr_char fun γ hγ ↦ ?_
  have hd : Odd (γ 1 1) := odd_apply_one_one_of_mem_Gamma0 (by decide) hγ
  simp only [Pi.mul_apply, Pi.one_apply, Nat.cast_one, Nat.cast_ofNat, kroneckerSym_one_left,
    Int.cast_one, one_mul]
  rw [kroneckerSym_mul_cast (by norm_num) (by norm_num), show (2 : ℤ) * 8 = 2 ^ (2 * 2) by norm_num,
    kroneckerSym_two_pow_two_mul hd, Int.cast_one]

/-- `θ(z)θ(2z)θ(32z)` has weight `3/2` on `Γ₀(128)` with trivial character. -/
theorem halfIntegralLaw_tunnellTheta₃₂ : HalfIntegralLaw 128 3 1 tunnellTheta₃₂ := by
  have h1 := (halfIntegralLaw_thetaScaled 1).of_dvd (L' := 128) (by norm_num)
  have h2 := (halfIntegralLaw_thetaScaled 2).of_dvd (L' := 128) (by norm_num)
  have h32 := (halfIntegralLaw_thetaScaled 32).of_dvd (L' := 128) (by norm_num)
  refine (((h1.mul h2).mul h32).of_exp_eq (by norm_num)).congr_char fun γ hγ ↦ ?_
  have hd : Odd (γ 1 1) := odd_apply_one_one_of_mem_Gamma0 (by decide) hγ
  simp only [Pi.mul_apply, Pi.one_apply, Nat.cast_one, Nat.cast_ofNat, kroneckerSym_one_left,
    Int.cast_one, one_mul]
  rw [kroneckerSym_mul_cast (by norm_num) (by norm_num), show (2 : ℤ) * 32 = 2 ^ (2 * 3) by norm_num,
    kroneckerSym_two_pow_two_mul hd, Int.cast_one]

/-- The exponents of `η(8z)η(16z)` at level `128`. -/
def tunnellEtaExp (δ : ℕ) : ℤ := if δ = 8 ∨ δ = 16 then 1 else 0

theorem divisors_one_two_eight : Nat.divisors 128 = {1, 2, 4, 8, 16, 32, 64, 128} := by decide

theorem tunnellEtaExp_sum : ∑ δ ∈ Nat.divisors 128, tunnellEtaExp δ = 2 * 1 := by
  rw [divisors_one_two_eight]; decide

theorem tunnellEtaExp_sum_mul : (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 128, (δ : ℤ) * tunnellEtaExp δ := by
  rw [divisors_one_two_eight]; decide

theorem tunnellEtaExp_sum_mul' :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 128, ((128 / δ : ℕ) : ℤ) * tunnellEtaExp δ := by
  rw [divisors_one_two_eight]; decide

/-- The eta quotient is `η(8z)η(16z)`. -/
theorem etaQuotient_tunnellEtaExp (τ : ℂ) :
    etaQuotient 128 tunnellEtaExp τ = ModularForm.eta (8 * τ) * ModularForm.eta (16 * τ) := by
  rw [etaQuotient_apply, divisors_one_two_eight]
  simp [tunnellEtaExp]

/-- The character of `η(8z)η(16z)` is `(8/d)(16/d)` on odd `d`. -/
theorem prod_kroneckerSym_tunnellEtaExp (d : ℤ) :
    ∏ δ ∈ Nat.divisors 128, (kroneckerSym δ d : ℂ) ^ tunnellEtaExp δ =
      (kroneckerSym 8 d : ℂ) * kroneckerSym 16 d := by
  rw [divisors_one_two_eight]
  simp [tunnellEtaExp]

/-- **Tunnell's form for odd `n`**: `η(8z)η(16z)θ(2z)` has weight `3/2` on `Γ₀(128)` with trivial
character. The eta monoid gives weight `1` with character `(−2/·)`, the theta monoid `θ(2z)` with
`(2/·)`, and `j² = (−1/d)(cz + d)` joins them. -/
theorem halfIntegralLaw_tunnellEta₂ :
    HalfIntegralLaw 128 3 1 (etaQuotient 128 tunnellEtaExp * thetaScaled 2) := by
  have he := halfIntegralLaw_etaQuotient (N := 128) (by norm_num) tunnellEtaExp_sum
    tunnellEtaExp_sum_mul tunnellEtaExp_sum_mul'
  have h2 := (halfIntegralLaw_thetaScaled 2).of_dvd (L' := 128) (by norm_num)
  refine ((he.mul h2).of_exp_eq (by norm_num)).congr_char fun γ hγ ↦ ?_
  have hd : Odd (γ 1 1) := odd_apply_one_one_of_mem_Gamma0 (by decide) hγ
  simp only [Pi.mul_apply, Pi.one_apply, prod_kroneckerSym_tunnellEtaExp, Nat.cast_ofNat]
  rw [kroneckerSym_mul_cast (by norm_num) (by norm_num), kroneckerSym_mul_cast (by norm_num)
    (by norm_num), show (8 : ℤ) * 16 * 2 = 2 ^ (2 * 4) by norm_num, kroneckerSym_two_pow_two_mul hd,
    Int.cast_one]

/-- **Tunnell's form for even `n`**: `η(8z)η(16z)θ(4z)` has weight `3/2` on `Γ₀(128)` with the
character `(2/·)`. -/
theorem halfIntegralLaw_tunnellEta₄ :
    HalfIntegralLaw 128 3 (fun d ↦ (kroneckerSym 2 d : ℂ))
      (etaQuotient 128 tunnellEtaExp * thetaScaled 4) := by
  have he := halfIntegralLaw_etaQuotient (N := 128) (by norm_num) tunnellEtaExp_sum
    tunnellEtaExp_sum_mul tunnellEtaExp_sum_mul'
  have h4 := (halfIntegralLaw_thetaScaled 4).of_dvd (L' := 128) (by norm_num)
  refine ((he.mul h4).of_exp_eq (by norm_num)).congr_char fun γ hγ ↦ ?_
  have hd : Odd (γ 1 1) := odd_apply_one_one_of_mem_Gamma0 (by decide) hγ
  simp only [Pi.mul_apply, prod_kroneckerSym_tunnellEtaExp, Nat.cast_ofNat]
  rw [kroneckerSym_mul_cast (by norm_num) (by norm_num), kroneckerSym_mul_cast (by norm_num)
    (by norm_num), show (8 : ℤ) * 16 * 4 = 2 * 2 ^ (2 * 4) by norm_num, ← kroneckerSym_mul_cast
    (by norm_num) (by norm_num), kroneckerSym_two_pow_two_mul hd, Int.cast_one, mul_one]

end TauTrack.Siegel.PlusSpace
