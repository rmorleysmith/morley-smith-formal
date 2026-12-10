module

public import TauTrack.Siegel.PhiTenOne
public import TauTrack.Siegel.JacobiIndexOne

/-!
# `φ_{10,1}` as a Jacobi form, and its Maass lift `χ₁₀`

* `differentiableAt_phiTen`: `φ_{10,1}` is holomorphic on `ℍ × ℂ` (Mathlib: `jacobiTheta₂` jointly,
  `eta`).
* The expansion. `η(τ)¹⁸ = e^{3πiτ/2} P(q)` with `P(q) = ∏_{n ≥ 1}(1 − qⁿ)¹⁸`, holomorphic on the unit
  disc (Mathlib `differentiableOn_tprod_one_sub_pow_pow`), so `P(q) = Σ_j p_j q^j` by Taylor's
  theorem (`hasSum_etaProd`, `p_0 = 1`). With `ϑ² = Σ_{a, b} ϑ_a ϑ_b` the term `(j, a, b)` of
  `−η¹⁸ϑ²` is `κ(j, a, b) e^{2πi(nτ + rz)}` (`phi_term`) at
  `n = j + 1 + a(a+1)/2 + b(b+1)/2`, `r = a + b + 1`, `κ = p_j (−1)^{a+b}`. Grouping by `(n, r)`
  (`phiCoef`, `hasSum_phiTen`) gives the Fourier expansion.
* `disc_phiIdx`: **`4n − r² = 4j + 3 + (a − b)²`**, so every coefficient sits at discriminant
  `≥ 3`: `φ_{10,1}` is a cusp form.
* **`phiTenForm : JacobiForm 10 1`**, with `c(n, r) = c₀(4n − r²)` (`jc_phiC0`, from
  `JacobiIndexOne.lean`), `c₀(N) = 0` for `N ≤ 0` (`phiC0_nonpos`) and `c₀(3) = 1` (`phiC0_three`:
  the coefficient of `qζ` is `1`, the single term `j = a = b = 0`).
* **`chiTen : SiegelModularForm (Fin 2) 10`**, the Maass lift of `φ_{10,1}` (Igusa's `χ₁₀` up to
  normalisation), with `A(1, 1, 1) = 1` (`coeff₂_chiTen_one`), and `hecke_chiTen`: if `c₀` is
  Kohnen-eigen at `p` with eigenvalue `a`, then `T(p)χ₁₀ = (a + p⁹ + p⁸)χ₁₀`.

Credits: Eichler–Zagier (1985), Theorem 3.6 and §6; Maass (1979); Igusa (1962) for `χ₁₀`.
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Siegel

/-! ## Holomorphy -/

theorem differentiableAt_thetaOne (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thetaOne p.1 p.2) p := by
  have e : (fun p : ℂ × ℂ ↦ thetaOne p.1 p.2) = fun p ↦
      cexp (π * I * p.1 / 4 + π * I * (p.2 + 1 / 2)) * jacobiTheta₂ (p.2 + 1 / 2 + p.1 / 2) p.1 := by
    funext p; exact thetaOne_eq p.1 p.2
  rw [e]
  have hJ : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jacobiTheta₂ q.1 q.2)
      (p.2 + 1 / 2 + p.1 / 2, p.1) := (hasFDerivAt_jacobiTheta₂ _ hp).differentiableAt
  have hmap : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (p.2 + 1 / 2 + p.1 / 2, p.1)) p := by fun_prop
  have hE : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ cexp (π * I * p.1 / 4 + π * I * (p.2 + 1 / 2))) p := by fun_prop
  have h2 := hJ.comp p hmap
  exact hE.mul h2

theorem differentiableAt_phiTen (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ phiTen p.1 p.2) p := by
  have hη : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ η p.1) p :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp p differentiableAt_fst
  exact ((hη.pow 18).mul ((differentiableAt_thetaOne p hp).pow 2)).neg

/-! ## The expansion of `η¹⁸` -/

/-- `P(q) = ∏_{n ≥ 1} (1 − qⁿ)¹⁸`. -/
noncomputable def etaProd (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 18

/-- The Taylor coefficients `p_j` of `P`. -/
noncomputable def etaCoef (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * iteratedDeriv j etaProd 0

theorem hasSum_etaProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun j : ℕ ↦ etaCoef j * q ^ j) (etaProd q) := by
  have h := Complex.hasSum_taylorSeries_on_ball (f := etaProd) (c := 0) (r := 1)
    (differentiableOn_tprod_one_sub_pow_pow 18) (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq)
  convert h using 1
  funext j
  simp only [etaCoef, sub_zero, smul_eq_mul]
  ring

theorem etaCoef_zero : etaCoef 0 = 1 := by
  simp [etaCoef, etaProd]

theorem norm_cexp_two_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (2 * π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.pi_pos]

theorem eta_pow_eq {τ : ℂ} (hτ : 0 < τ.im) :
    η τ ^ 18 = cexp (3 * π * I * τ / 2) * etaProd (cexp (2 * π * I * τ)) := by
  have hq := norm_cexp_two_pi_I_lt_one hτ
  unfold ModularForm.eta etaProd
  simp only [eta_q_eq_pow]
  have hq24 : Function.Periodic.qParam 24 τ ^ 18 = cexp (3 * π * I * τ / 2) := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, (multipliable_one_sub_pow hq).tprod_pow 18, hq24]

/-! ## The expansion of `ϑ²` and of `φ_{10,1}` -/

theorem hasSum_thetaOne_sq {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun ab : ℤ × ℤ ↦ thetaOneTerm ab.1 τ z * thetaOneTerm ab.2 τ z) (thetaOne τ z ^ 2) := by
  rw [sq]
  have h1 := summable_norm_thetaOneTerm hτ z
  have h2 := summable_mul_of_summable_norm (f := fun n : ℤ ↦ thetaOneTerm n τ z)
    (g := fun n : ℤ ↦ thetaOneTerm n τ z) h1 h1
  exact HasSum.mul (f := fun n : ℤ ↦ thetaOneTerm n τ z) (g := fun n : ℤ ↦ thetaOneTerm n τ z)
    (hasSum_thetaOneTerm hτ z) (hasSum_thetaOneTerm hτ z) h2

/-- `a(a + 1)/2`. -/
def tri (a : ℤ) : ℤ := a * (a + 1) / 2

theorem tri_mul_two (a : ℤ) : tri a * 2 = a * (a + 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_succ_self a))

theorem tri_cast (a : ℤ) : (tri a : ℂ) = (a : ℂ) * (a + 1) / 2 := by
  have h := congrArg (fun x : ℤ ↦ (x : ℂ)) (tri_mul_two a)
  push_cast at h
  linear_combination h / 2

/-- The place `(n, r) = (j + 1 + a(a+1)/2 + b(b+1)/2, a + b + 1)` of the term `(j, a, b)`. -/
def phiIdx (x : ℕ × ℤ × ℤ) : ℤ × ℤ :=
  ((x.1 : ℤ) + 1 + tri x.2.1 + tri x.2.2, x.2.1 + x.2.2 + 1)

/-- The coefficient `κ(j, a, b) = −p_j e^{πi(a + b + 1)} = p_j (−1)^{a+b}`. -/
noncomputable def phiKappa (x : ℕ × ℤ × ℤ) : ℂ :=
  -(etaCoef x.1 * cexp (π * I * ((x.2.1 : ℂ) + x.2.2 + 1)))

theorem phi_term (x : ℕ × ℤ × ℤ) (τ z : ℂ) :
    -(cexp (3 * π * I * τ / 2) * ((etaCoef x.1 * cexp (2 * π * I * τ) ^ x.1) *
      (thetaOneTerm x.2.1 τ z * thetaOneTerm x.2.2 τ z))) =
      phiKappa x * cexp (2 * π * I * ((phiIdx x).1 * τ + (phiIdx x).2 * z)) := by
  obtain ⟨j, a, b⟩ := x
  simp only [phiKappa, phiIdx, thetaOneTerm]
  rw [← Complex.exp_natCast_mul]
  have key : cexp (3 * π * I * τ / 2) * cexp (j * (2 * π * I * τ)) *
      cexp (π * I * ((a : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((a : ℂ) + 1 / 2) * (z + 1 / 2)) *
      cexp (π * I * ((b : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((b : ℂ) + 1 / 2) * (z + 1 / 2)) =
      cexp (π * I * ((a : ℂ) + b + 1)) *
        cexp (2 * π * I * ((((j : ℤ) + 1 + tri a + tri b : ℤ) : ℂ) * τ +
          ((a + b + 1 : ℤ) : ℂ) * z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    rw [tri_cast, tri_cast]
    ring
  linear_combination (-etaCoef j) * key

theorem hasSum_phiTen_triple {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun x : ℕ × ℤ × ℤ ↦
      phiKappa x * cexp (2 * π * I * ((phiIdx x).1 * τ + (phiIdx x).2 * z))) (phiTen τ z) := by
  have hq := norm_cexp_two_pi_I_lt_one hτ
  have hP := hasSum_etaProd hq
  have hT := hasSum_thetaOne_sq hτ z
  have hPn : Summable fun j : ℕ ↦ ‖etaCoef j * cexp (2 * π * I * τ) ^ j‖ :=
    summable_norm_iff.mpr hP.summable
  have hTn : Summable fun ab : ℤ × ℤ ↦ ‖thetaOneTerm ab.1 τ z * thetaOneTerm ab.2 τ z‖ :=
    summable_norm_iff.mpr hT.summable
  have hPT := summable_mul_of_summable_norm
    (f := fun j : ℕ ↦ etaCoef j * cexp (2 * π * I * τ) ^ j)
    (g := fun ab : ℤ × ℤ ↦ thetaOneTerm ab.1 τ z * thetaOneTerm ab.2 τ z) hPn hTn
  have hm := HasSum.mul (f := fun j : ℕ ↦ etaCoef j * cexp (2 * π * I * τ) ^ j)
    (g := fun ab : ℤ × ℤ ↦ thetaOneTerm ab.1 τ z * thetaOneTerm ab.2 τ z) hP hT hPT
  have h := hm.mul_left (-(cexp (3 * π * I * τ / 2)))
  have hval : -(cexp (3 * π * I * τ / 2)) * (etaProd (cexp (2 * π * I * τ)) * thetaOne τ z ^ 2) =
      phiTen τ z := by
    rw [phiTen, eta_pow_eq hτ]; ring
  rw [hval] at h
  convert h using 1
  funext x
  rw [← phi_term]
  ring

/-- The Fourier coefficient `c(n, r) = Σ_{(j, a, b) ↦ (n, r)} κ(j, a, b)`. -/
noncomputable def phiCoef (n r : ℤ) : ℂ :=
  ∑' x : {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)}, phiKappa x.1

/-- **The Fourier expansion of `φ_{10,1}`.** -/
theorem hasSum_phiTen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ phiCoef nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (phiTen τ z) := by
  have h := hasSum_phiTen_triple hτ z
  have h2 := ((Equiv.sigmaFiberEquiv phiIdx).hasSum_iff).mpr h
  refine h2.sigma fun y ↦ ?_
  obtain ⟨n, r⟩ := y
  have hs : Summable fun c : {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)} ↦
      phiKappa c.1 * cexp (2 * π * I * ((phiIdx c.1).1 * τ + (phiIdx c.1).2 * z)) :=
    h.summable.subtype (fun x ↦ phiIdx x = (n, r))
  have hE : ∀ c : {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)},
      phiKappa c.1 * cexp (2 * π * I * ((phiIdx c.1).1 * τ + (phiIdx c.1).2 * z)) =
        phiKappa c.1 * cexp (2 * π * I * ((n : ℂ) * τ + r * z)) := by
    intro c; rw [c.2]
  simp only [hE] at hs
  have h3 := hs.hasSum
  rw [tsum_mul_right] at h3
  convert h3 using 1
  · funext c
    exact hE c
  · rfl

/-! ## The coefficients -/

/-- **`4n − r² = 4j + 3 + (a − b)²`.** -/
theorem disc_phiIdx (x : ℕ × ℤ × ℤ) :
    4 * (phiIdx x).1 - (phiIdx x).2 ^ 2 = 4 * (x.1 : ℤ) + 3 + (x.2.1 - x.2.2) ^ 2 := by
  obtain ⟨j, a, b⟩ := x
  simp only [phiIdx]
  linear_combination 2 * tri_mul_two a + 2 * tri_mul_two b

theorem three_le_of_phiCoef_ne_zero {n r : ℤ} (h : phiCoef n r ≠ 0) : 3 ≤ 4 * n - r ^ 2 := by
  by_contra hlt
  apply h
  have : IsEmpty {x : ℕ × ℤ × ℤ // phiIdx x = (n, r)} := ⟨fun x ↦ by
    have hd := disc_phiIdx x.1
    rw [x.2] at hd
    have hj : (0 : ℤ) ≤ (x.1.1 : ℤ) := Int.natCast_nonneg _
    exact hlt (by simp only at hd; nlinarith [sq_nonneg (x.1.2.1 - x.1.2.2)])⟩
  simp [phiCoef]

/-- **`φ_{10,1}` as a Jacobi form of weight 10 and index 1.** -/
noncomputable def phiTenForm : JacobiForm 10 1 where
  toFun := phiTen
  holo := differentiableAt_phiTen
  modular := phiTen_modular
  elliptic := phiTen_elliptic
  expansion := ⟨phiCoef, fun n r h ↦ by
    have := three_le_of_phiCoef_ne_zero h; nlinarith, fun _ hτ z ↦ hasSum_phiTen hτ z⟩

/-- `c₀(N)` of `φ_{10,1}`. -/
noncomputable def phiC0 : ℤ → ℂ := indexOneC phiCoef

theorem jc_phiC0 (n r : ℤ) : jc phiC0 n r = phiCoef n r :=
  jc_indexOneC phiTenForm (fun _ hτ z ↦ hasSum_phiTen hτ z) n r

theorem hasSum_jc_phiC0 : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc phiC0 nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (phiTenForm.toFun τ z) := by
  intro τ hτ z
  simp only [jc_phiC0]
  exact hasSum_phiTen hτ z

/-- **`φ_{10,1}` is a cusp form**: `c₀(N) = 0` for `N ≤ 0`. -/
theorem phiC0_nonpos : ∀ N ≤ 0, phiC0 N = 0 := by
  intro N hN
  unfold phiC0 indexOneC
  split_ifs with h0 h3
  · by_contra h
    have := three_le_of_phiCoef_ne_zero h
    norm_num at this
    omega
  · by_contra h
    have := three_le_of_phiCoef_ne_zero h
    norm_num at this
    omega
  · rfl

theorem phiCoef_one_one : phiCoef 1 1 = 1 := by
  have hx : phiIdx (0, 0, 0) = (1, 1) := by decide
  let x0 : {x : ℕ × ℤ × ℤ // phiIdx x = (1, 1)} := ⟨(0, 0, 0), hx⟩
  have huniq : ∀ x : {x : ℕ × ℤ × ℤ // phiIdx x = (1, 1)}, x = x0 := by
    rintro ⟨⟨j, a, b⟩, h⟩
    simp only [phiIdx, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ta := tri_mul_two a
    have tb := tri_mul_two b
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have hb : b = -a := by linarith
    subst hb
    have hsum : (j : ℤ) + a ^ 2 = 0 := by nlinarith
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    have hj0 : j = 0 := by subst ha; omega
    subst ha hj0
    rfl
  rw [phiCoef, tsum_eq_single x0 (fun x hx ↦ absurd (huniq x) hx)]
  simp [x0, phiKappa, etaCoef_zero, Complex.exp_pi_mul_I]

/-- **`c₀(3) = 1`**: the coefficient of `qζ` in `φ_{10,1} = (ζ − 2 + ζ⁻¹)q + ⋯`. -/
theorem phiC0_three : phiC0 3 = 1 := by
  unfold phiC0 indexOneC
  norm_num
  exact phiCoef_one_one

/-! ## The Maass lift `χ₁₀` -/

/-- **`χ₁₀`, the Maass lift of `φ_{10,1}`**, a Siegel modular form of weight 10 for `Sp₄(ℤ)`. -/
noncomputable def chiTen : SiegelModularForm (Fin 2) 10 :=
  maassLiftOfCusp (k := 10) (c₀ := phiC0) (by norm_num) ⟨5, by norm_num⟩ phiC0_nonpos phiTenForm
    hasSum_jc_phiC0

theorem coeff₂_chiTen (t : ℤ × ℤ × ℤ) : chiTen.coeff₂ t = maassG 10 (discPart phiC0) t :=
  coeff₂_maassLiftOfCusp _ _ _ _ _ t

/-- **`A(1, 1, 1) = 1`**: the coefficient of `χ₁₀` at `T = (1 ½; ½ 1)`. -/
theorem coeff₂_chiTen_one : chiTen.coeff₂ (1, 1, 1) = 1 := by
  rw [coeff₂_chiTen]
  simp [maassG, maassA, cont3, disc3, discPart, phiC0_three]

/-- **The Saito–Kurokawa eigenvalue of `χ₁₀`**, given that `c₀` is Kohnen-eigen at `p`. -/
theorem hecke_chiTen {p : ℕ} [NeZero p] (hp : p.Prime) (a : ℂ)
    (hK : KohnenEigen p 10 (discPart phiC0) a) :
    hecke 10 p chiTen = (a + (p : ℂ) ^ (10 - 1 : ℤ) + (p : ℂ) ^ (10 - 2 : ℤ)) • chiTen :=
  hecke_maassLiftOfCusp hp _ _ _ _ _ a hK

end TauTrack.Siegel
