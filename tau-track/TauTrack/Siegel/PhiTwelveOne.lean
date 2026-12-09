module

public import TauTrack.Siegel.PhiTenOne

/-!
# The Jacobi form `φ_{12,1} = η¹⁸ Σ ϑ_j(0)² ϑ_k(0)² ϑ_i(z)²`

The three even theta functions, on Mathlib's `jacobiTheta₂ z τ = Σ_n e^{2πinz + πin²τ}`:

* `thThree τ z = ϑ₃(τ, z) = jacobiTheta₂ z τ`,
* `thFour τ z = ϑ₄(τ, z) = jacobiTheta₂ (z + ½) τ`,
* `thTwo τ z = ϑ₂(τ, z) = e^{πiτ/4 + πiz} jacobiTheta₂ (z + τ/2) τ`.

Three facts about `jacobiTheta₂`, each proved term by term:

* `theta2_tau_add_one`: `θ(z, τ + 1) = θ(z + ½, τ)`, because `n² − n` is even;
* `theta2_shift`: `θ(w + lτ + m, τ) = e^{−πi(l²τ + 2lw)} θ(w, τ)`;
* `theta2_S`: `θ(w/τ, −1/τ) = (−iτ)^{1/2} e^{πiw²/τ} θ(w, τ)` (Mathlib's functional equation).

They give the classical table. Under `T`: `ϑ₃ ↦ ϑ₄`, `ϑ₄ ↦ ϑ₃`, `ϑ₂ ↦ e^{πi/4} ϑ₂`. Under `S`:
`ϑ₃ ↦ ϑ₃`, `ϑ₄ ↦ ϑ₂`, `ϑ₂ ↦ ϑ₄`, each with the factor `(−iτ)^{1/2} e^{πiz²/τ}`. So `T` and `S`
permute the three even thetas as the transpositions `(3 4)` and `(2 4)`: the six permutations of
`{ϑ₂, ϑ₃, ϑ₄}` are `SL(2, ℤ)/Γ(2) ≅ S₃`.

The bracket `B = ϑ₃(0)²ϑ₄(0)²ϑ₂(z)² + ϑ₂(0)²ϑ₄(0)²ϑ₃(z)² + ϑ₂(0)²ϑ₃(0)²ϑ₄(z)²` is the sum over the
three ways of choosing which theta carries `z`; the permutations move its three terms among
themselves. `T` multiplies it by `i` and `S` by `(−iτ)³ e^{2πiz²/τ}`; against `η¹⁸`
(`−i` and `−iτ⁹`) the phases cancel.

* **`phiTwelve τ z = η(τ)¹⁸ B(τ, z)`** satisfies the laws of weight 12 and index 1
  (`phiTwelve_S`, `phiTwelve_T`, `phiTwelve_elliptic`, `phiTwelve_modular`).

`phiTwelve = 12 φ_{12,1}` in Eichler–Zagier's normalisation, `= Δ · φ_{0,1}`, with
`φ_{0,1} = (ζ + 10 + ζ⁻¹) + ⋯` the weak Jacobi form of weight 0.

Credits: Jacobi (1829); Eichler–Zagier, *The Theory of Jacobi Forms* (1985), §9 for `φ_{12,1}` and
`φ_{0,1}`; the theta-quotient form `φ_{0,1} = 4 Σ ϑ_i(z)²/ϑ_i(0)²` is classical.
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Siegel

/-! ## Three facts about `jacobiTheta₂` -/

/-- **`θ(z, τ + 1) = θ(z + ½, τ)`**, because `n² − n` is even. -/
theorem theta2_tau_add_one (z τ : ℂ) : jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term]
  have e : 2 * π * I * n * z + π * I * (n : ℂ) ^ 2 * (τ + 1) =
      π * I * (((-n : ℤ) : ℂ) ^ 2 + ((-n : ℤ) : ℂ)) +
        (2 * π * I * n * (z + 1 / 2) + π * I * (n : ℂ) ^ 2 * τ) := by
    push_cast; ring
  rw [e, Complex.exp_add, cexp_pi_I_mul_sq_add, one_mul]

/-- **The quasi-periodicity** `θ(w + lτ + m, τ) = e^{−πi(l²τ + 2lw)} θ(w, τ)`. -/
theorem theta2_shift (l m : ℤ) (w τ : ℂ) :
    jacobiTheta₂ (w + l * τ + m) τ =
      cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * w))) * jacobiTheta₂ w τ := by
  unfold jacobiTheta₂
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.addRight l).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight, jacobiTheta₂_term, Int.cast_add]
  rw [← Complex.exp_add]
  have e : 2 * π * I * k * (w + l * τ + m) + π * I * (k : ℂ) ^ 2 * τ =
      ((k * m : ℤ) : ℂ) * (2 * π * I) + (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * w)) +
        (2 * π * I * ((k : ℂ) + l) * w + π * I * ((k : ℂ) + l) ^ 2 * τ)) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **`θ(w/τ, −1/τ) = (−iτ)^{1/2} e^{πiw²/τ} θ(w, τ)`.** -/
theorem theta2_S {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiTheta₂ (w / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * jacobiTheta₂ w τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hfe := jacobiTheta₂_functional_equation w τ
  have hc : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hτ0 (by simpa using h.1)
  have he : cexp (π * I * w ^ 2 / τ) * cexp (-π * I * w ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show π * I * w ^ 2 / τ + -π * I * w ^ 2 / τ = 0 by ring,
      Complex.exp_zero]
  calc jacobiTheta₂ (w / τ) (-1 / τ)
      = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
        (cexp (π * I * w ^ 2 / τ) * cexp (-π * I * w ^ 2 / τ)) *
          jacobiTheta₂ (w / τ) (-1 / τ) := by
        rw [mul_one_div_cancel hc, he]; ring
    _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * (1 / (-I * τ) ^ (1 / 2 : ℂ) *
        cexp (-π * I * w ^ 2 / τ) * jacobiTheta₂ (w / τ) (-1 / τ)) := by ring
    _ = _ := by rw [← hfe]

/-! ## The three even thetas -/

/-- `ϑ₃(τ, z) = Σ_n q^{n²/2} ζⁿ`. -/
noncomputable def thThree (τ z : ℂ) : ℂ := jacobiTheta₂ z τ

/-- `ϑ₄(τ, z) = Σ_n (−1)ⁿ q^{n²/2} ζⁿ`. -/
noncomputable def thFour (τ z : ℂ) : ℂ := jacobiTheta₂ (z + 1 / 2) τ

/-- `ϑ₂(τ, z) = Σ_n q^{(n+½)²/2} ζ^{n+½}`. -/
noncomputable def thTwo (τ z : ℂ) : ℂ :=
  cexp (π * I * τ / 4 + π * I * z) * jacobiTheta₂ (z + τ / 2) τ

/-! ### `T` -/

theorem thThree_T (τ z : ℂ) : thThree (τ + 1) z = thFour τ z := theta2_tau_add_one z τ

theorem thFour_T (τ z : ℂ) : thFour (τ + 1) z = thThree τ z := by
  rw [thFour, theta2_tau_add_one, show z + 1 / 2 + 1 / 2 = z + 1 by ring, jacobiTheta₂_add_left,
    thThree]

theorem thTwo_T (τ z : ℂ) : thTwo (τ + 1) z = cexp (π * I / 4) * thTwo τ z := by
  rw [thTwo, thTwo, theta2_tau_add_one, show z + (τ + 1) / 2 + 1 / 2 = z + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 + π * I * z = π * I / 4 + (π * I * τ / 4 + π * I * z) by ring,
    Complex.exp_add]
  ring

theorem thTwo_sq_T (τ z : ℂ) : thTwo (τ + 1) z ^ 2 = I * thTwo τ z ^ 2 := by
  rw [thTwo_T, mul_pow, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-! ### `S` -/

theorem sq_S_factor (τ w t : ℂ) :
    ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * t) ^ 2 =
      (-I * τ) * cexp (2 * π * I * w ^ 2 / τ) * t ^ 2 := by
  have hsq : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  rw [mul_pow, mul_pow, hsq, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (π * I * w ^ 2 / τ) = 2 * π * I * w ^ 2 / τ by push_cast; ring]

theorem thThree_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thThree (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * thThree τ z :=
  theta2_S hτ z

theorem thFour_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thFour (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * thTwo τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := theta2_S hτ (z + τ / 2)
  rw [show (z + τ / 2) / τ = z / τ + 1 / 2 by field_simp] at h
  rw [thFour, h, thTwo]
  have he : cexp (π * I * (z + τ / 2) ^ 2 / τ) =
      cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * z) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [he]
  ring

theorem thTwo_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thTwo (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * thFour τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := theta2_S hτ (z - 1 / 2)
  rw [show (z - 1 / 2) / τ = z / τ + -1 / τ / 2 by field_simp; ring] at h
  have h1 : jacobiTheta₂ (z - 1 / 2) τ = jacobiTheta₂ (z + 1 / 2) τ := by
    rw [← jacobiTheta₂_add_left (z - 1 / 2) τ, show z - 1 / 2 + 1 = z + 1 / 2 by ring]
  rw [thTwo, h, h1, thFour]
  have he : cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ)) * cexp (π * I * (z - 1 / 2) ^ 2 / τ) =
      cexp (π * I * z ^ 2 / τ) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  calc cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ)) *
        ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (z - 1 / 2) ^ 2 / τ) * jacobiTheta₂ (z + 1 / 2) τ)
      = (-I * τ) ^ (1 / 2 : ℂ) * (cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ)) *
          cexp (π * I * (z - 1 / 2) ^ 2 / τ)) * jacobiTheta₂ (z + 1 / 2) τ := by ring
    _ = _ := by rw [he]

/-! ### The elliptic laws of the squares -/

theorem sq_phase (k : ℤ) (X t : ℂ) :
    (cexp (π * I * k) * cexp (-(π * I * X)) * t) ^ 2 = cexp (-(2 * π * I * X)) * t ^ 2 := by
  rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (π * I * k) = k * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul,
    show ((2 : ℕ) : ℂ) * -(π * I * X) = -(2 * π * I * X) by push_cast; ring]

theorem thThree_shift (l m : ℤ) (τ z : ℂ) :
    thThree τ (z + l * τ + m) =
      cexp (π * I * (0 : ℤ)) * cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thThree τ z := by
  rw [thThree, theta2_shift, thThree]
  simp

theorem thFour_shift (l m : ℤ) (τ z : ℂ) :
    thFour τ (z + l * τ + m) =
      cexp (π * I * (-l : ℤ)) * cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thFour τ z := by
  rw [thFour, show z + l * τ + m + 1 / 2 = (z + 1 / 2) + l * τ + m by ring, theta2_shift, thFour,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem thTwo_shift (l m : ℤ) (τ z : ℂ) :
    thTwo τ (z + l * τ + m) =
      cexp (π * I * (m : ℤ)) * cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thTwo τ z := by
  rw [thTwo, show z + l * τ + m + τ / 2 = (z + τ / 2) + l * τ + m by ring, theta2_shift, thTwo]
  have e : cexp (π * I * τ / 4 + π * I * (z + l * τ + m)) *
      cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * (z + τ / 2)))) =
      cexp (π * I * (m : ℤ)) * cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) *
        cexp (π * I * τ / 4 + π * I * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc cexp (π * I * τ / 4 + π * I * (z + l * τ + m)) *
        (cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * (z + τ / 2)))) * jacobiTheta₂ (z + τ / 2) τ)
      = (cexp (π * I * τ / 4 + π * I * (z + l * τ + m)) *
          cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * (z + τ / 2))))) *
          jacobiTheta₂ (z + τ / 2) τ := by ring
    _ = _ := by rw [e]; ring

/-! ## `φ_{12,1}` -/

/-- The bracket `ϑ₃(0)²ϑ₄(0)²ϑ₂(z)² + ϑ₂(0)²ϑ₄(0)²ϑ₃(z)² + ϑ₂(0)²ϑ₃(0)²ϑ₄(z)²`. -/
noncomputable def phiBracket (τ z : ℂ) : ℂ :=
  thThree τ 0 ^ 2 * thFour τ 0 ^ 2 * thTwo τ z ^ 2 +
    thTwo τ 0 ^ 2 * thFour τ 0 ^ 2 * thThree τ z ^ 2 +
      thTwo τ 0 ^ 2 * thThree τ 0 ^ 2 * thFour τ z ^ 2

/-- **`φ(τ, z) = η(τ)¹⁸ B(τ, z)`** `= 12 φ_{12,1} = Δ φ_{0,1}`. -/
noncomputable def phiTwelve (τ z : ℂ) : ℂ := η τ ^ 18 * phiBracket τ z

theorem phiBracket_T (τ z : ℂ) : phiBracket (τ + 1) z = I * phiBracket τ z := by
  unfold phiBracket
  simp only [thThree_T, thFour_T, thTwo_sq_T]
  ring

theorem phiTwelve_T (τ z : ℂ) : phiTwelve (τ + 1) z = phiTwelve τ z := by
  unfold phiTwelve
  rw [eta_pow_add_one, phiBracket_T]
  linear_combination (-(η τ ^ 18 * phiBracket τ z)) * I_sq

theorem phiBracket_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    phiBracket (-1 / τ) (z / τ) =
      (-I * τ) ^ 3 * cexp (2 * π * I * z ^ 2 / τ) * phiBracket τ z := by
  have h0 : ∀ {f g : ℂ → ℂ → ℂ}, (∀ w, f (-1 / τ) (w / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * g τ w) →
      f (-1 / τ) 0 ^ 2 = (-I * τ) * g τ 0 ^ 2 := by
    intro f g h
    have := h 0
    rw [zero_div] at this
    rw [this, sq_S_factor]
    simp
  have h3 := h0 (thThree_S hτ)
  have h4 := h0 (thFour_S hτ)
  have h2 := h0 (thTwo_S hτ)
  unfold phiBracket
  rw [h3, h4, h2, thThree_S hτ, thFour_S hτ, thTwo_S hτ, sq_S_factor, sq_S_factor, sq_S_factor]
  ring

theorem phiTwelve_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    phiTwelve (-1 / τ) (z / τ) =
      τ ^ (12 : ℤ) * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ)) * phiTwelve τ z := by
  unfold phiTwelve
  rw [eta_pow_S hτ, phiBracket_S hτ,
    show 2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ) = 2 * π * I * z ^ 2 / τ by push_cast; ring,
    show (τ ^ (12 : ℤ)) = τ ^ 12 by norm_cast]
  linear_combination (τ ^ 12 * η τ ^ 18 * cexp (2 * π * I * z ^ 2 / τ) * phiBracket τ z) *
    (I ^ 2 - 1) * I_sq

theorem phiTwelve_elliptic (l n : ℤ) (τ z : ℂ) :
    phiTwelve τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * phiTwelve τ z := by
  unfold phiTwelve phiBracket
  rw [thThree_shift, thFour_shift, thTwo_shift, sq_phase, sq_phase, sq_phase]
  push_cast
  ring_nf

theorem phiTwelve_modular : ∀ p q r s : ℤ, p * s - q * r = 1 → ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    phiTwelve ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ (12 : ℤ) *
        cexp (2 * π * I * ((1 : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) * phiTwelve τ z :=
  modular_of_S_T (k := 12) (m := 1) (fun _ hτ z ↦ phiTwelve_S hτ z)
    (fun τ _ z ↦ phiTwelve_T τ z)

end TauTrack.Siegel
