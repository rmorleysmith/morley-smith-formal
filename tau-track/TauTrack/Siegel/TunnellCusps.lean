module

public import TauTrack.Siegel.TunnellSeries
public import TauTrack.Siegel.PlusSpaceCusps

/-!
# Tunnell's forms at the cusps

Cusp conditions in weight `3/2` without a square root of `cz + d`, in stage 2's form
`normSlashSq 2 g γ z = ‖g(γz)‖²/|cz + d|³` (`PlusSpaceCusps.lean`). That is `|g²|₃γ|` (`normSlashSq_eq_norm_slash`),
so it is enough that `g²` be an eta quotient of weight 3 with the right orders at the cusps:

* `tunnellSqForm₂`, `tunnellSqForm₄`: `g₁² = η(4z)¹⁰η(16z)²/(η(2z)⁴η(8z)²)` and `g₂² = η(8z)¹²/(η(4z)⁴η(16z)²)`
  are cusp forms of weight 3 on `Γ₁(128)` (Tau Ceti's `etaQuotientCuspForm`: orders at the cusps `1/d`,
  `d ∣ 128`, all positive). Here `g₁ = η(8z)η(16z)θ(2z)`, `g₂ = η(8z)η(16z)θ(4z)`, and
  `θ(mz) = η(2mz)⁵/(η(mz)²η(4mz)²)` (`thetaScaled_mul_eta`, Gauss's, S56 `jacobiTheta_mul_eta`).
* **`tendsto_normSlashSq_tunnellEta₂`, `tendsto_normSlashSq_tunnellEta₄`**: Tunnell's two forms vanish at
  every cusp: `‖g(γz)‖²/|cz + d|³ → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`.
* `ternarySqForm₈`, `ternarySqForm₃₂`: `(θ(z)θ(2z)θ(8z))²` and `(θ(z)θ(2z)θ(32z))²` are modular forms of weight 3 on
  `Γ₁(32)` and `Γ₁(128)` (orders `≥ 0`, zero at some cusps).
* **`exists_normSlashSq_tunnellTheta₈_le`, `exists_normSlashSq_tunnellTheta₃₂_le`**: Tunnell's ternary theta series
  are holomorphic at every cusp.

With `halfIntegralLaw_tunnellEta₂`, `halfIntegralLaw_tunnellEta₄` (stage 4) this makes `g₁` a cusp form of weight
`3/2` on `Γ₀(128)` with trivial character and `g₂` one with character `(2/·)`, in the sense of stage 2: law,
holomorphy, and vanishing at every cusp. The classical statement is Tunnell's (1983); the route through the
squares, as eta quotients of weight 3, is the eta monoid of S69 (`docs/ETA-MONOID.md`).

P2 stage 4, open item (ii) at level 128 (an unpublished working note).
-/

@[expose] public section

open Complex Filter Topology UpperHalfPlane
open scoped Real MatrixGroups ModularForm

namespace TauTrack.Siegel.Tunnell

open TauTrack TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder TauCeti TauCeti.ModularForm CongruenceSubgroup TauTrack.Siegel.PlusSpace
  Matrix.SpecialLinearGroup

theorem eta_natCast_mul_ne_zero (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    ModularForm.eta ((d : ℂ) * τ) ≠ 0 := by
  refine ModularForm.eta_ne_zero ?_
  show 0 < ((d : ℂ) * τ).im
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  exact mul_pos (by exact_mod_cast hd) τ.im_pos

/-- Gauss's `θ(mτ)·η(mτ)²·η(4mτ)² = η(2mτ)⁵` (S56 `jacobiTheta_mul_eta` at `mτ`). -/
theorem thetaScaled_mul_eta (m : ℕ) (hm : 0 < m) (τ : ℍ) :
    thetaScaled m τ * ModularForm.eta ((m : ℂ) * τ) ^ 2 *
        ModularForm.eta (((4 * m : ℕ) : ℂ) * τ) ^ 2 =
      ModularForm.eta (((2 * m : ℕ) : ℂ) * τ) ^ 5 := by
  have him : 0 < ((m : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hm) τ.im_pos
  have h := jacobiTheta_mul_eta ⟨(m : ℂ) * τ, him⟩
  rw [thetaScaled]
  push_cast
  rw [mul_assoc 4, mul_assoc 2]
  exact h

/-! ### The squares of `g₁`, `g₂` as eta quotients of weight 3 -/

/-- The exponents of `g₁² = η(4z)¹⁰η(16z)²/(η(2z)⁴η(8z)²)`. -/
def tunnellSqExp₂ (δ : ℕ) : ℤ :=
  if δ = 2 then -4 else if δ = 4 then 10 else if δ = 8 then -2 else if δ = 16 then 2 else 0

/-- The exponents of `g₂² = η(8z)¹²/(η(4z)⁴η(16z)²)`. -/
def tunnellSqExp₄ (δ : ℕ) : ℤ :=
  if δ = 4 then -4 else if δ = 8 then 12 else if δ = 16 then -2 else 0

/-- **`g₁² = (η(8z)η(16z)θ(2z))²` is a cusp form of weight 3 on `Γ₁(128)`**, by the eta-quotient
criterion: its orders at the cusps `1/d`, `d ∣ 128`, are all positive. -/
noncomputable def tunnellSqForm₂ : CuspForm ((Gamma1 128).map (mapGL ℝ)) 3 :=
  etaQuotientCuspForm 128 tunnellSqExp₂ 3
    (by rw [divisors_one_two_eight]; decide)
    (by rw [divisors_one_two_eight]; decide)
    (by rw [divisors_one_two_eight]; decide)
    (by
      intro d hd
      rw [divisors_one_two_eight] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_one_two_eight]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [tunnellSqExp₂, Finset.sum_insert])

/-- **`g₂² = (η(8z)η(16z)θ(4z))²` is a cusp form of weight 3 on `Γ₁(128)`.** -/
noncomputable def tunnellSqForm₄ : CuspForm ((Gamma1 128).map (mapGL ℝ)) 3 :=
  etaQuotientCuspForm 128 tunnellSqExp₄ 3
    (by rw [divisors_one_two_eight]; decide)
    (by rw [divisors_one_two_eight]; decide)
    (by rw [divisors_one_two_eight]; decide)
    (by
      intro d hd
      rw [divisors_one_two_eight] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_one_two_eight]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [tunnellSqExp₄, Finset.sum_insert])

theorem tunnellSqForm₂_apply (τ : ℍ) :
    tunnellSqForm₂ τ = ((etaQuotient 128 tunnellEtaExp * thetaScaled 2) τ) ^ 2 := by
  simp only [tunnellSqForm₂, coe_etaQuotientCuspForm]
  have hθ := thetaScaled_mul_eta 2 (by norm_num) τ
  have h2 := eta_natCast_mul_ne_zero 2 (by norm_num) τ
  have h4 := eta_natCast_mul_ne_zero 4 (by norm_num) τ
  have h8 := eta_natCast_mul_ne_zero 8 (by norm_num) τ
  push_cast at hθ h2 h4 h8
  rw [etaQuotient_apply, divisors_one_two_eight, Pi.mul_apply, etaQuotient_tunnellEtaExp]
  norm_num [tunnellSqExp₂, Finset.prod_insert]
  set a := ModularForm.eta (2 * (τ : ℂ))
  set b := ModularForm.eta (4 * (τ : ℂ))
  set c := ModularForm.eta (8 * (τ : ℂ))
  set d := ModularForm.eta (16 * (τ : ℂ))
  set t := thetaScaled 2 τ
  field_simp
  linear_combination (-(d ^ 2 * (t * a ^ 2 * c ^ 2 + b ^ 5))) * hθ

theorem tunnellSqForm₄_apply (τ : ℍ) :
    tunnellSqForm₄ τ = ((etaQuotient 128 tunnellEtaExp * thetaScaled 4) τ) ^ 2 := by
  simp only [tunnellSqForm₄, coe_etaQuotientCuspForm]
  have hθ := thetaScaled_mul_eta 4 (by norm_num) τ
  have h4 := eta_natCast_mul_ne_zero 4 (by norm_num) τ
  have h16 := eta_natCast_mul_ne_zero 16 (by norm_num) τ
  push_cast at hθ h4 h16
  rw [etaQuotient_apply, divisors_one_two_eight, Pi.mul_apply, etaQuotient_tunnellEtaExp]
  norm_num [tunnellSqExp₄, Finset.prod_insert]
  set b := ModularForm.eta (4 * (τ : ℂ))
  set c := ModularForm.eta (8 * (τ : ℂ))
  set d := ModularForm.eta (16 * (τ : ℂ))
  set t := thetaScaled 4 τ
  field_simp
  linear_combination (-(c ^ 2 * (t * b ^ 2 * d ^ 2 + c ^ 5))) * hθ

/-! ### Vanishing at every cusp -/

/-- `‖g(γz)‖²/|cz + d|³` is `|g²|₃γ|`. -/
theorem normSlashSq_eq_norm_slash (f : ℍ → ℂ) {g : ℂ → ℂ} (hf : ∀ τ : ℍ, f τ = g τ ^ 2)
    (γ : SL(2, ℤ)) (z : ℍ) : normSlashSq 2 g γ z = ‖(f ∣[(3 : ℤ)] γ) z‖ := by
  rw [ModularForm.SL_slash_apply, hf, ModularGroup.denom_apply, normSlashSq, norm_mul, norm_pow,
    norm_zpow, zpow_neg, div_eq_mul_inv]
  norm_num

/-- If `g²` is a cusp form of weight 3 on `Γ₁(N)`, then `‖g(γz)‖²/|cz + d|³ → 0` at `i∞` for every
`γ ∈ SL₂(ℤ)`: `g` vanishes at every cusp in weight `3/2`, with no square root of `cz + d`. -/
theorem tendsto_normSlashSq_of_sq {N : ℕ} [NeZero N] (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) 3)
    {g : ℂ → ℂ} (hF : ∀ τ : ℍ, F τ = g τ ^ 2) (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq 2 g γ) atImInfty (𝓝 0) := by
  have h := (CuspFormClass.zero_at_infty_slash F γ).norm
  rw [norm_zero] at h
  exact h.congr fun z ↦ (normSlashSq_eq_norm_slash F hF γ z).symm

/-- **`η(8z)η(16z)θ(2z)` vanishes at every cusp** (weight `3/2`, level 128). -/
theorem tendsto_normSlashSq_tunnellEta₂ (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq 2 (etaQuotient 128 tunnellEtaExp * thetaScaled 2) γ) atImInfty (𝓝 0) :=
  tendsto_normSlashSq_of_sq tunnellSqForm₂ tunnellSqForm₂_apply γ

/-- **`η(8z)η(16z)θ(4z)` vanishes at every cusp** (weight `3/2`, level 128). -/
theorem tendsto_normSlashSq_tunnellEta₄ (γ : SL(2, ℤ)) :
    Tendsto (normSlashSq 2 (etaQuotient 128 tunnellEtaExp * thetaScaled 4) γ) atImInfty (𝓝 0) :=
  tendsto_normSlashSq_of_sq tunnellSqForm₄ tunnellSqForm₄_apply γ

/-! ### The ternary theta series are bounded at every cusp -/

theorem divisors_thirtyTwo : Nat.divisors 32 = {1, 2, 4, 8, 16, 32} := by decide

/-- The exponents of `(θ(z)θ(2z)θ(8z))² = η(2z)⁶η(4z)⁶η(16z)¹⁰/(η(z)⁴η(8z)⁸η(32z)⁴)`. -/
def ternarySqExp₈ (δ : ℕ) : ℤ :=
  if δ = 1 then -4 else if δ = 2 then 6 else if δ = 4 then 6 else if δ = 8 then -8 else
    if δ = 16 then 10 else if δ = 32 then -4 else 0

/-- The exponents of `(θ(z)θ(2z)θ(32z))² = η(2z)⁶η(4z)⁶η(64z)¹⁰/(η(z)⁴η(8z)⁴η(32z)⁴η(128z)⁴)`. -/
def ternarySqExp₃₂ (δ : ℕ) : ℤ :=
  if δ = 1 then -4 else if δ = 2 then 6 else if δ = 4 then 6 else if δ = 8 then -4 else
    if δ = 32 then -4 else if δ = 64 then 10 else if δ = 128 then -4 else 0

/-- `(θ(z)θ(2z)θ(8z))²` is a modular form of weight 3 on `Γ₁(32)`: its orders at the cusps are
`≥ 0` (zero at `1` and `1/8`). -/
noncomputable def ternarySqForm₈ : ModularForm ((Gamma1 32).map (mapGL ℝ)) 3 :=
  etaQuotientModularForm 32 ternarySqExp₈ 3
    (by rw [divisors_thirtyTwo]; decide)
    (by rw [divisors_thirtyTwo]; decide)
    (by rw [divisors_thirtyTwo]; decide)
    (by
      intro d hd
      rw [divisors_thirtyTwo] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_thirtyTwo]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ternarySqExp₈, Finset.sum_insert])

/-- `(θ(z)θ(2z)θ(32z))²` is a modular form of weight 3 on `Γ₁(128)`. -/
noncomputable def ternarySqForm₃₂ : ModularForm ((Gamma1 128).map (mapGL ℝ)) 3 :=
  etaQuotientModularForm 128 ternarySqExp₃₂ 3
    (by rw [divisors_one_two_eight]; decide)
    (by rw [divisors_one_two_eight]; decide)
    (by rw [divisors_one_two_eight]; decide)
    (by
      intro d hd
      rw [divisors_one_two_eight] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [etaQuotientOrder_def, divisors_one_two_eight]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ternarySqExp₃₂, Finset.sum_insert])

theorem ternarySqForm₈_apply (τ : ℍ) : ternarySqForm₈ τ = tunnellTheta₈ τ ^ 2 := by
  simp only [ternarySqForm₈, coe_etaQuotientModularForm]
  have h1 := thetaScaled_mul_eta 1 (by norm_num) τ
  have h2 := thetaScaled_mul_eta 2 (by norm_num) τ
  have h8 := thetaScaled_mul_eta 8 (by norm_num) τ
  have n1 := eta_natCast_mul_ne_zero 1 (by norm_num) τ
  have n2 := eta_natCast_mul_ne_zero 2 (by norm_num) τ
  have n4 := eta_natCast_mul_ne_zero 4 (by norm_num) τ
  have n8 := eta_natCast_mul_ne_zero 8 (by norm_num) τ
  have n32 := eta_natCast_mul_ne_zero 32 (by norm_num) τ
  norm_num at h1 h2 h8 n1 n2 n4 n8 n32
  rw [etaQuotient_apply, divisors_thirtyTwo, tunnellTheta₈, Pi.mul_apply, Pi.mul_apply]
  norm_num [ternarySqExp₈, Finset.prod_insert]
  set a1 := ModularForm.eta (τ : ℂ)
  set a2 := ModularForm.eta (2 * (τ : ℂ))
  set a4 := ModularForm.eta (4 * (τ : ℂ))
  set a8 := ModularForm.eta (8 * (τ : ℂ))
  set a16 := ModularForm.eta (16 * (τ : ℂ))
  set a32 := ModularForm.eta (32 * (τ : ℂ))
  have e1 : thetaScaled 1 τ = a2 ^ 5 / (a1 ^ 2 * a4 ^ 2) := by
    field_simp; linear_combination h1
  have e2 : thetaScaled 2 τ = a4 ^ 5 / (a2 ^ 2 * a8 ^ 2) := by
    field_simp; linear_combination h2
  have e8 : thetaScaled 8 τ = a16 ^ 5 / (a8 ^ 2 * a32 ^ 2) := by
    field_simp; linear_combination h8
  rw [e1, e2, e8]
  field_simp

theorem ternarySqForm₃₂_apply (τ : ℍ) : ternarySqForm₃₂ τ = tunnellTheta₃₂ τ ^ 2 := by
  simp only [ternarySqForm₃₂, coe_etaQuotientModularForm]
  have h1 := thetaScaled_mul_eta 1 (by norm_num) τ
  have h2 := thetaScaled_mul_eta 2 (by norm_num) τ
  have h32 := thetaScaled_mul_eta 32 (by norm_num) τ
  have n1 := eta_natCast_mul_ne_zero 1 (by norm_num) τ
  have n2 := eta_natCast_mul_ne_zero 2 (by norm_num) τ
  have n4 := eta_natCast_mul_ne_zero 4 (by norm_num) τ
  have n8 := eta_natCast_mul_ne_zero 8 (by norm_num) τ
  have n32 := eta_natCast_mul_ne_zero 32 (by norm_num) τ
  have n128 := eta_natCast_mul_ne_zero 128 (by norm_num) τ
  norm_num at h1 h2 h32 n1 n2 n4 n8 n32 n128
  rw [etaQuotient_apply, divisors_one_two_eight, tunnellTheta₃₂, Pi.mul_apply, Pi.mul_apply]
  norm_num [ternarySqExp₃₂, Finset.prod_insert]
  set a1 := ModularForm.eta (τ : ℂ)
  set a2 := ModularForm.eta (2 * (τ : ℂ))
  set a4 := ModularForm.eta (4 * (τ : ℂ))
  set a8 := ModularForm.eta (8 * (τ : ℂ))
  set a32 := ModularForm.eta (32 * (τ : ℂ))
  set a64 := ModularForm.eta (64 * (τ : ℂ))
  set a128 := ModularForm.eta (128 * (τ : ℂ))
  have e1 : thetaScaled 1 τ = a2 ^ 5 / (a1 ^ 2 * a4 ^ 2) := by
    field_simp; linear_combination h1
  have e2 : thetaScaled 2 τ = a4 ^ 5 / (a2 ^ 2 * a8 ^ 2) := by
    field_simp; linear_combination h2
  have e32 : thetaScaled 32 τ = a64 ^ 5 / (a32 ^ 2 * a128 ^ 2) := by
    field_simp; linear_combination h32
  rw [e1, e2, e32]
  field_simp

/-- If `g²` is a modular form of weight 3 on `Γ₁(N)`, then `‖g(γz)‖²/|cz + d|³` is bounded near
`i∞` for every `γ ∈ SL₂(ℤ)`: `g` is holomorphic at every cusp in weight `3/2`. -/
theorem exists_normSlashSq_le_of_sq {N : ℕ} [NeZero N]
    (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) 3) {g : ℂ → ℂ} (hF : ∀ τ : ℍ, F τ = g τ ^ 2)
    (γ : SL(2, ℤ)) : ∃ M : ℝ, ∀ᶠ z in atImInfty, normSlashSq 2 g γ z ≤ M := by
  obtain ⟨c, hc⟩ := Asymptotics.IsBigO.bound (ModularFormClass.bdd_at_infty_slash F γ)
  refine ⟨c, hc.mono fun z hz ↦ ?_⟩
  rw [normSlashSq_eq_norm_slash F hF γ z]
  simpa using hz

/-- **`θ(z)θ(2z)θ(8z)` is holomorphic at every cusp** (weight `3/2`, level 32). -/
theorem exists_normSlashSq_tunnellTheta₈_le (γ : SL(2, ℤ)) :
    ∃ M : ℝ, ∀ᶠ z in atImInfty, normSlashSq 2 tunnellTheta₈ γ z ≤ M :=
  exists_normSlashSq_le_of_sq ternarySqForm₈ ternarySqForm₈_apply γ

/-- **`θ(z)θ(2z)θ(32z)` is holomorphic at every cusp** (weight `3/2`, level 128). -/
theorem exists_normSlashSq_tunnellTheta₃₂_le (γ : SL(2, ℤ)) :
    ∃ M : ℝ, ∀ᶠ z in atImInfty, normSlashSq 2 tunnellTheta₃₂ γ z ≤ M :=
  exists_normSlashSq_le_of_sq ternarySqForm₃₂ ternarySqForm₃₂_apply γ

end TauTrack.Siegel.Tunnell
