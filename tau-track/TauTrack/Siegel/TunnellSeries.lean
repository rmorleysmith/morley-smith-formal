module

public import TauTrack.Siegel.HalfIntegralLaw
public import TauTrack.PsiRankinSelberg.F1Form
public import TauTrack.BirchSwinnertonDyerCM.CentralValue27FermatSeries

/-!
# Tunnell's forms as theta products

With `θ(τ) = Σ_{t ∈ ℤ} q^{t²}`, `q = e^{2πiτ}` (`thetaScaled m τ = θ(mτ)`):

* **`eta_eight_mul_eta_sixteen`**: `η(8τ)η(16τ) = (θ(τ) − θ(4τ))·(θ(32τ) − θ(8τ)/2)`, so the weight-one
  form `η(8z)η(16z)` of level 128 is the theta series `½·Σ_{x odd, y ∈ ℤ} (−1)^y q^{x² + 8y²}`.
* **`tunnell_eq_theta`**: Tunnell's forms are theta products,
  `η(8τ)η(16τ)θ(2mτ) = (θ(τ) − θ(4τ))·θ(2mτ)·(θ(32τ) − θ(8τ)/2)`; `m = 1, 2` are the forms
  `η(8z)η(16z)θ(2z)` and `η(8z)η(16z)θ(4z)` whose weight-`3/2` laws on `Γ₀(128)` are
  `halfIntegralLaw_tunnellEta₂` and `halfIntegralLaw_tunnellEta₄`.
* `hasSum_tunnellSeries`: their `q`-expansions, with integer coefficients `tunnellSeries m`.
* **`two_mul_coeff_tunnellSeries`**: for odd `n`, `2·cₙ = 2·#{x² + 2m·y² + 32z² = n} −
  #{x² + 2m·y² + 8z² = n}` (points of `ℤ³`), and **`coeff_tunnellSeries_eq_zero_iff`**: `cₙ = 0` exactly
  when `#{x² + 2m·y² + 8z² = n} = 2·#{x² + 2m·y² + 32z² = n}`.

The last is the analytic side of Tunnell's criterion (J. Tunnell, *A classical Diophantine problem
and modular forms of weight 3/2*, Invent. Math. 72 (1983)): for odd squarefree `n`, the index `n` with
`m = 1` is the case of `n`, and with `m = 2` the case of `2n`. The link from `cₙ` to `L(Eₙ, 1)` (Waldspurger's theorem)
and from there to congruent numbers (Coates–Wiles, and BSD for the converse) is not here.

The route: the series identity is `ψ(x)·φ(−x) = P(x)·P(x²)` (`psiT_mul_thetaS`), with
`ψ(x) = Σ_{k ∈ ℤ} x^{k(2k−1)}`, `φ(−x) = Σ_t (−1)^t x^{t²}` and Euler's `P(x) = ∏(1 − xⁿ)`. It is the
product of Gauss's two identities already in the corpus, `ψ(x)·P(x) = P(x²)²` (S56
`psiT_mul_pent`) and `P(x)² = P(x²)·φ(−x)` (S54 `pent_sq_eq_thetaS`). Two lattice embeddings turn it
into thetas: the odd squares `φ(x) − φ(x⁴) = Σ_{t odd} x^{t²} = 2x·ψ(x⁸)` (`t = 2u + 1`,
`phi_sub_expand_four`) and the sign twist `2φ(x⁴) − φ(x) = φ(−x)` (`two_expand_four_phi_sub`).
Evaluation on the disc (`Rep`) and `phiFun_qParam` (S56) carry it to `ℍ`. Script:
`scripts/numerics/s72_tunnell_weight_three_halves.py`.

Library record, 4 Dec 2026: octo on the Mathlib database ("Tunnell theorem congruent number ternary
quadratic form count", "eta(8z) eta(16z) theta series of x^2 + 8y^2 weight one") returned neither;
`grep -i "tunnell\|congruent number\|congruentNumber"` over `.lake/packages/*` (Mathlib, TauCeti,
batteries, …) found nothing.

P2 stage 4, open item (iii) of an unpublished working note; BSD option D of an unpublished working note.
-/

@[expose] public section

open PowerSeries

set_option linter.deprecated false

namespace TauTrack.Siegel.Tunnell

open TauTrack TauTrack.EtaQuotients TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder TauTrack.PsiRankinSelberg.F1Lattice
  TauTrack.PsiRankinSelberg.F1Form

local notation "P" => pentagonalSeries ℤ

/-! ### Three identities of power series -/

/-- `φ(x⁴) = Σ_{t even} x^{t²}`. -/
theorem expand_four_phi :
    expand 4 (by norm_num) phi = ser Lattice.sq (fun t ↦ if Even t then 1 else 0) := by
  rw [phi, expand_ser 4 (by norm_num) Lattice.sq _ sq_nonneg']
  refine ser_embed (fun t : ℤ ↦ 2 * t) (fun a b h ↦ by simpa using h) _ _ _ _
    (finFib_mul 4 (by norm_num) finFib_sq) finFib_sq (fun t ↦ ?_) (fun t ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Lattice.sq]; push_cast; ring
  · simp
  · rw [if_neg]
    rintro ⟨k, hk⟩
    exact hu k (by omega)

/-- `φ(x) − φ(x⁴) = Σ_{t odd} x^{t²} = x·ψ(x⁴)`, with `ψ = Σ_{u ∈ ℤ} x^{u(u+1)}`: `t = 2u + 1`. -/
theorem phi_sub_expand_four :
    phi - expand 4 (by norm_num) phi = X * expand 4 (by norm_num) psi := by
  rw [expand_four_phi, phi, ← ser_sub finFib_sq, psi, expand_ser 4 (by norm_num) ob _ ob_nonneg,
    ← pow_one (X : ℤ⟦X⟧), X_pow_mul_ser 1 _ _ fun u ↦ mul_nonneg (by norm_num) (ob_nonneg u)]
  symm
  refine ser_embed (fun u : ℤ ↦ 2 * u + 1) (fun a b h ↦ by simpa using h) _ _ _ _
    (fun N ↦ (finFib_mul 4 (by norm_num) finFib_ob (N - 1)).subset fun v hv ↦ ?_) finFib_sq
    (fun u ↦ ?_) (fun u ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Set.mem_setOf_eq] at hv ⊢
    omega
  · simp only [Lattice.sq, ob]; push_cast; ring
  · rw [if_neg]
    · norm_num
    · rw [Int.not_even_iff_odd]
      exact ⟨u, rfl⟩
  · rw [if_pos, sub_self]
    rw [← Int.not_odd_iff_even]
    rintro ⟨k, hk⟩
    exact ht k hk.symm

/-- `2φ(x⁴) − φ(x) = φ(−x) = Σ_t (−1)^t x^{t²}`. -/
theorem two_expand_four_phi_sub : C 2 * expand 4 (by norm_num) phi - phi = thetaS := by
  rw [expand_four_phi, ← ser_const_mul 2 _ _ finFib_sq, phi, ← ser_sub finFib_sq, thetaS]
  refine ser_congr fun t ↦ ?_
  rcases Int.even_or_odd t with h | h
  · rw [if_pos h, sg, Int.negOnePow_even _ h]
    norm_num
  · rw [if_neg (Int.not_even_iff_odd.mpr h), sg, Int.negOnePow_odd _ h]
    norm_num

/-- **`ψ(x)·φ(−x) = P(x)·P(x²)`**, from Gauss's `ψ(x)·P(x) = P(x²)²` and `P(x)² = P(x²)·φ(−x)`. -/
theorem psiT_mul_thetaS : psiT * thetaS = P * expand 2 two_ne_zero P := by
  apply mul_left_cancel₀ pentagonalSeries_ne_zero
  linear_combination thetaS * psiT_mul_pent - expand 2 two_ne_zero P * pent_sq_eq_thetaS

/-- `2φ(x³²) − φ(x⁸) = φ(−x⁸)`. -/
theorem two_expand_thirtyTwo_phi_sub :
    C 2 * expand 32 (by norm_num) phi - expand 8 (by norm_num) phi =
      expand 8 (by norm_num) thetaS := by
  have e : expand 32 (by norm_num) phi = expand 8 (by norm_num) (expand 4 (by norm_num) phi) :=
    expand_mul 8 (by norm_num) 4 (by norm_num) phi
  rw [← two_expand_four_phi_sub, map_sub, map_mul, expand_C, e]

/-- **The series of `η(8z)η(16z)`**: `(φ(x) − φ(x⁴))·(2φ(x³²) − φ(x⁸)) = 2x·P(x⁸)·P(x¹⁶)`. -/
theorem tunnell_series :
    (phi - expand 4 (by norm_num) phi) *
        (C 2 * expand 32 (by norm_num) phi - expand 8 (by norm_num) phi) =
      C 2 * (X * expand 8 (by norm_num) P * expand 16 (by norm_num) P) := by
  have e1 : expand 4 (by norm_num) (expand 2 two_ne_zero psiT) = expand 8 (by norm_num) psiT :=
    (expand_mul 4 (by norm_num) 2 two_ne_zero psiT).symm
  have e2 : expand 16 (by norm_num) P = expand 8 (by norm_num) (expand 2 two_ne_zero P) :=
    expand_mul 8 (by norm_num) 2 two_ne_zero P
  rw [phi_sub_expand_four, two_expand_thirtyTwo_phi_sub, psi_eq_two_psiTwo, psiTwo, map_mul,
    expand_C, e1, e2]
  have h := congrArg (expand 8 (by norm_num)) psiT_mul_thetaS
  rw [map_mul, map_mul] at h
  linear_combination (C 2 * X) * h

/-! ### On the disc and on the upper half-plane -/

section Functions

open Complex UpperHalfPlane Function TauCeti TauCeti.ModularForm TauTrack.Siegel.PlusSpace

theorem rep_sub {A B : ℤ⟦X⟧} {F G : ℂ → ℂ} (hA : Rep A F) (hB : Rep B G) :
    Rep (A - B) (fun q ↦ F q - G q) := by
  have h := rep_add hA ((rep_const (-1)).mul hB)
  have e : A + C (-1) * B = A - B := by rw [map_neg, map_one]; ring
  rw [e] at h
  intro q hq
  obtain ⟨h1, h2⟩ := h q hq
  exact ⟨h1, by rw [h2]; push_cast; ring⟩

/-- **`(φ(q) − φ(q⁴))·(2φ(q³²) − φ(q⁸)) = 2q·∏(1 − q⁸ⁿ)(1 − q¹⁶ⁿ)`** on the unit disc. -/
theorem tunnell_fun {q : ℂ} (hq : ‖q‖ < 1) :
    (phiFun q - phiFun (q ^ 4)) * (2 * phiFun (q ^ 32) - phiFun (q ^ 8)) =
      2 * (q * (∏' n : ℕ, (1 - (q ^ 8) ^ (n + 1))) * ∏' n : ℕ, (1 - (q ^ 16) ^ (n + 1))) := by
  have hL := (rep_sub rep_phi (rep_expand rep_phi 4 (by norm_num))).mul
    (rep_sub ((rep_const 2).mul (rep_expand rep_phi 32 (by norm_num)))
      (rep_expand rep_phi 8 (by norm_num)))
  have hR := (rep_const 2).mul ((Rep.var.mul (rep_expand Rep.euler 8 (by norm_num))).mul
    (rep_expand Rep.euler 16 (by norm_num)))
  have h := rep_eq_of_eq hL hR tunnell_series hq
  push_cast at h
  exact h

/-- `φ(q^m)` at `q = e^{2πiτ}` is `θ(mτ)`. -/
theorem phiFun_qParam_pow (m : ℕ) (hm : 0 < m) (τ : ℍ) :
    phiFun (Periodic.qParam 1 (τ : ℂ) ^ m) = thetaScaled m τ := by
  have him : 0 < ((m : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hm) τ.im_pos
  have h := phiFun_qParam ⟨(m : ℂ) * τ, him⟩
  have hq : Periodic.qParam 1 ((m : ℂ) * τ) = Periodic.qParam 1 (τ : ℂ) ^ m := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [← hq]
  exact h

/-- `η(8τ)η(16τ) = q·∏(1 − q⁸ⁿ)(1 − q¹⁶ⁿ)`. -/
theorem eta_eight_mul_eta_sixteen_eq_prod (τ : ℂ) :
    ModularForm.eta (8 * τ) * ModularForm.eta (16 * τ) =
      Periodic.qParam 1 τ * (∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ 8) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ 16) ^ (n + 1)) := by
  have h8 := eta_natCast_mul 8 τ
  have h16 := eta_natCast_mul 16 τ
  push_cast at h8 h16
  have hQ : Periodic.qParam 24 (8 * τ) * Periodic.qParam 24 (16 * τ) = Periodic.qParam 1 τ := by
    simp only [Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h8, h16]
  linear_combination ((∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ 8) ^ (n + 1))) *
    ∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ 16) ^ (n + 1))) * hQ

/-- **`η(8τ)η(16τ) = (θ(τ) − θ(4τ))·(θ(32τ) − θ(8τ)/2)`**, with `θ(τ) = Σ_{t ∈ ℤ} q^{t²}`:
the weight-one form of level 128 is the theta series `½Σ_{x odd, y ∈ ℤ} (−1)^y q^{x² + 8y²}`. -/
theorem eta_eight_mul_eta_sixteen (τ : ℍ) :
    ModularForm.eta (8 * (τ : ℂ)) * ModularForm.eta (16 * (τ : ℂ)) =
      (thetaScaled 1 τ - thetaScaled 4 τ) * (thetaScaled 32 τ - thetaScaled 8 τ / 2) := by
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  have hF := tunnell_fun hq
  have h1 : phiFun (Periodic.qParam 1 (τ : ℂ)) = thetaScaled 1 τ := by
    simpa using phiFun_qParam_pow 1 one_pos τ
  rw [h1, phiFun_qParam_pow 4 (by norm_num), phiFun_qParam_pow 32 (by norm_num),
    phiFun_qParam_pow 8 (by norm_num)] at hF
  rw [eta_eight_mul_eta_sixteen_eq_prod]
  linear_combination (-1 / 2 : ℂ) * hF

/-- **Tunnell's forms as theta products**: `η(8τ)η(16τ)θ(2mτ) =
(θ(τ) − θ(4τ))·θ(2mτ)·(θ(32τ) − θ(8τ)/2)`; `m = 1, 2` are `g₁` and `g₂` of `HalfIntegralLaw`. -/
theorem tunnell_eq_theta (m : ℕ) (τ : ℍ) :
    (etaQuotient 128 tunnellEtaExp * thetaScaled (2 * m)) τ =
      (thetaScaled 1 τ - thetaScaled 4 τ) * thetaScaled (2 * m) τ *
        (thetaScaled 32 τ - thetaScaled 8 τ / 2) := by
  rw [Pi.mul_apply, etaQuotient_tunnellEtaExp, eta_eight_mul_eta_sixteen]
  ring

end Functions

/-! ### Tunnell's coefficients -/

/-- `φ(x)·φ(x^a)·φ(x^b)` is the theta series of `x² + a·y² + b·z²`. -/
theorem coeff_phi_mul_expand_mul_expand (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    coeff n (phi * (expand a ha phi * expand b hb phi)) =
      ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + a * v.2.1 ^ 2 + b * v.2.2 ^ 2 = n}, (1 : ℤ) := by
  have hna : ∀ t, 0 ≤ (a : ℤ) * Lattice.sq t := fun t ↦ mul_nonneg (Nat.cast_nonneg a) (sq_nonneg' t)
  have hnb : ∀ t, 0 ≤ (b : ℤ) * Lattice.sq t := fun t ↦ mul_nonneg (Nat.cast_nonneg b) (sq_nonneg' t)
  rw [phi, expand_ser a ha _ _ sq_nonneg', expand_ser b hb _ _ sq_nonneg',
    ser_mul _ _ _ _ hna hnb (finFib_mul a ha finFib_sq) (finFib_mul b hb finFib_sq),
    ser_mul Lattice.sq _ (fun p : ℤ × ℤ ↦ (a : ℤ) * Lattice.sq p.1 + (b : ℤ) * Lattice.sq p.2) _
      sq_nonneg' (fun p ↦ add_nonneg (hna p.1) (hnb p.2)) finFib_sq
      (finFib_prod _ _ hna hnb (finFib_mul a ha finFib_sq) (finFib_mul b hb finFib_sq)),
    coeff_ser]
  simp only [mul_one, Lattice.sq, add_assoc]

/-- The integer `q`-series of `η(8z)η(16z)θ(2mz)`. -/
noncomputable def tunnellSeries (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  X * expand 8 (by norm_num) P * expand 16 (by norm_num) P *
    expand (2 * m) (mul_ne_zero two_ne_zero (NeZero.ne m)) phi

/-- **Tunnell's coefficients.** For odd `n`, twice the `n`-th coefficient of `η(8z)η(16z)θ(2mz)` is
`2·#{x² + 2m·y² + 32z² = n} − #{x² + 2m·y² + 8z² = n}`. -/
theorem two_mul_coeff_tunnellSeries (m : ℕ) [NeZero m] {n : ℕ} (hn : Odd n) :
    2 * coeff n (tunnellSeries m) =
      2 * ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * m * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}, (1 : ℤ) -
        ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * m * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}, (1 : ℤ) := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm0
  have e4 : expand 4 (by norm_num) phi = expand 2 two_ne_zero (expand 2 two_ne_zero phi) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero phi
  have e32 : expand 32 (by norm_num) phi = expand 2 two_ne_zero (expand 16 (by norm_num) phi) :=
    expand_mul 2 two_ne_zero 16 (by norm_num) phi
  have e8 : expand 8 (by norm_num) phi = expand 2 two_ne_zero (expand 4 (by norm_num) phi) :=
    expand_mul 2 two_ne_zero 4 (by norm_num) phi
  have e2m : expand (2 * m) hm phi = expand 2 two_ne_zero (expand m hm0 phi) :=
    expand_mul 2 two_ne_zero m hm0 phi
  have hE : expand 2 two_ne_zero (expand 2 two_ne_zero phi *
      (C 2 * expand 16 (by norm_num) phi - expand 4 (by norm_num) phi) * expand m hm0 phi) =
      expand 4 (by norm_num) phi *
        (C 2 * expand 32 (by norm_num) phi - expand 8 (by norm_num) phi) * expand (2 * m) hm phi := by
    rw [map_mul, map_mul, map_sub, map_mul, expand_C, ← e4, ← e32, ← e8, ← e2m]
  have key : C 2 * tunnellSeries m =
      C 2 * (phi * (expand (2 * m) hm phi * expand 32 (by norm_num) phi)) -
        phi * (expand (2 * m) hm phi * expand 8 (by norm_num) phi) -
          expand 2 two_ne_zero (expand 2 two_ne_zero phi *
            (C 2 * expand 16 (by norm_num) phi - expand 4 (by norm_num) phi) * expand m hm0 phi) := by
    rw [tunnellSeries]
    linear_combination (-(expand (2 * m) hm phi)) * tunnell_series + hE
  have h := congrArg (coeff n) key
  rw [coeff_C_mul, map_sub, map_sub, coeff_C_mul,
    coeff_expand_of_not_dvd 2 two_ne_zero _ (fun h2 ↦ Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr h2)),
    coeff_phi_mul_expand_mul_expand, coeff_phi_mul_expand_mul_expand, sub_zero] at h
  push_cast at h
  exact h

/-- **Tunnell's criterion, analytic side**: for odd `n`, the `n`-th coefficient of
`η(8z)η(16z)θ(2mz)` vanishes exactly when `#{x² + 2m·y² + 8z² = n} = 2·#{x² + 2m·y² + 32z² = n}`. -/
theorem coeff_tunnellSeries_eq_zero_iff (m : ℕ) [NeZero m] {n : ℕ} (hn : Odd n) :
    coeff n (tunnellSeries m) = 0 ↔
      ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * m * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}, (1 : ℤ) =
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * m * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}, (1 : ℤ) := by
  have h := two_mul_coeff_tunnellSeries m hn
  constructor <;> intro h' <;> linarith

section Functions

open Complex UpperHalfPlane Function TauCeti TauCeti.ModularForm TauTrack.Siegel.PlusSpace

theorem rep_tunnellSeries (m : ℕ) [NeZero m] :
    Rep (tunnellSeries m) (fun q ↦ q * (∏' n : ℕ, (1 - (q ^ 8) ^ (n + 1))) *
      (∏' n : ℕ, (1 - (q ^ 16) ^ (n + 1))) * phiFun (q ^ (2 * m))) :=
  ((Rep.var.mul (rep_expand Rep.euler 8 (by norm_num))).mul
    (rep_expand Rep.euler 16 (by norm_num))).mul (rep_expand rep_phi (2 * m) _)

/-- **The `q`-expansion of Tunnell's form** `η(8τ)η(16τ)θ(2mτ) = Σ_n cₙ qⁿ`, `cₙ` the coefficients
of `tunnellSeries m`. -/
theorem hasSum_tunnellSeries (m : ℕ) [NeZero m] (τ : ℍ) :
    HasSum (fun n ↦ ((coeff n (tunnellSeries m) : ℤ) : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
      ((etaQuotient 128 tunnellEtaExp * thetaScaled (2 * m)) τ) := by
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := rep_tunnellSeries m _ hq
  beta_reduce at he
  rw [Pi.mul_apply, etaQuotient_tunnellEtaExp, eta_eight_mul_eta_sixteen_eq_prod,
    ← phiFun_qParam_pow (2 * m) (Nat.pos_of_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne m))) τ,
    ← he]
  exact hs.of_norm.hasSum

end Functions

end TauTrack.Siegel.Tunnell
