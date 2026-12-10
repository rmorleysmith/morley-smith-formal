module

public import TauTrack.Siegel.PhiTwelveOne
public import TauTrack.Siegel.PhiTenForm

/-!
# `φ_{12,1}` as a Jacobi cusp form

* `differentiableAt_phiTwelve`: holomorphy on `ℍ × ℂ`.
* **Eighth-series.** Every factor of `η¹⁸ ϑ_a(0)² ϑ_b(0)² ϑ_c(z)²` is a sum of terms
  `κ e^{2πi(Nτ/8 + Rz/2)}` with `N, R ∈ ℤ` (`eTerm`): `η¹⁸` has `N = 6 + 8j`, `ϑ₃, ϑ₄` have
  `N = 4k²`, `R = 2k` and `ϑ₂` has `N = (2k + 1)²`, `R = 2k + 1`. Products of such series are
  such series (`hasSum_eTerm_mul`), and grouping by `(N, R)` (`hasSum_fiber_eTerm`) expands `φ` as
  `Σ C(N, R) e^{2πi(Nτ/8 + Rz/2)}`.
* **Integral exponents from the laws.** The coefficients `C` are unique (`eCoef_unique`). The law
  `φ(τ + 1, z) = φ(τ, z)` multiplies `C(N, R)` by `e^{2πiN/8}`, so `C(N, R) = 0` unless `8 ∣ N`;
  `φ(τ, z + 1) = φ(τ, z)` gives `2 ∣ R`. So `φ = Σ c(n, r) qⁿ ζʳ` with `c(n, r) = C(8n, 2r)`.
  The pairing of the three terms that makes the half-integral powers cancel is never written out:
  the modular law does it.
* **Discriminants.** Every term of the three products has `2N − R² ≥ 12`, that is
  `4n − r² ≥ 3` (`disc_A`, `disc_B`, `disc_C`): `φ` is a cusp form.
* **`phiTwelveForm : JacobiForm 12 1`**, `c₀(N) = 0` for `N ≤ 0`, and **`c₀(3) = 1`**: the
  coefficient of `qζ` comes from one term only, `j = 0` and all theta indices `0` in
  `η¹⁸ϑ₃(0)²ϑ₄(0)²ϑ₂(z)²`.
* **`chiTwelveLift : SiegelModularForm (Fin 2) 12`**, the Maass lift, with `A(1, 1, 1) = 1`.

Credits: Eichler–Zagier (1985), §9; Maass (1979).
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Siegel

/-! ## Holomorphy -/

theorem differentiableAt_jt (p : ℂ × ℂ) (hp : 0 < p.1.im) {w : ℂ × ℂ → ℂ}
    (hw : DifferentiableAt ℂ w p) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ (w p) p.1) p := by
  have hJ : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jacobiTheta₂ q.1 q.2) (w p, p.1) :=
    (hasFDerivAt_jacobiTheta₂ (w p) hp).differentiableAt
  have hmap : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (w p, p.1)) p := hw.prodMk differentiableAt_fst
  exact hJ.comp p hmap

theorem differentiableAt_thThree (p : ℂ × ℂ) (hp : 0 < p.1.im) {w : ℂ × ℂ → ℂ}
    (hw : DifferentiableAt ℂ w p) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thThree p.1 (w p)) p :=
  differentiableAt_jt p hp hw

theorem differentiableAt_thFour (p : ℂ × ℂ) (hp : 0 < p.1.im) {w : ℂ × ℂ → ℂ}
    (hw : DifferentiableAt ℂ w p) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thFour p.1 (w p)) p :=
  differentiableAt_jt p hp (w := fun p ↦ w p + 1 / 2) (hw.add_const _)

theorem differentiableAt_thTwo (p : ℂ × ℂ) (hp : 0 < p.1.im) {w : ℂ × ℂ → ℂ}
    (hw : DifferentiableAt ℂ w p) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thTwo p.1 (w p)) p := by
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1 / 2) p := by fun_prop
  have h4 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ π * I * p.1 / 4) p := by fun_prop
  have hJ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ (w p + p.1 / 2) p.1) p :=
    differentiableAt_jt p hp (w := fun p ↦ w p + p.1 / 2) (hw.add h2)
  have hE : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ cexp (π * I * p.1 / 4 + π * I * w p)) p :=
    (h4.add (hw.const_mul _)).cexp
  exact hE.mul hJ

theorem differentiableAt_phiTwelve (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ phiTwelve p.1 p.2) p := by
  have hη : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ η p.1) p :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp p differentiableAt_fst
  have h0 : DifferentiableAt ℂ (fun _ : ℂ × ℂ ↦ (0 : ℂ)) p := differentiableAt_const _
  have hz : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2) p := differentiableAt_snd
  have a3 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thThree p.1 0 ^ 2) p :=
    (differentiableAt_thThree p hp h0).pow 2
  have a4 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thFour p.1 0 ^ 2) p :=
    (differentiableAt_thFour p hp h0).pow 2
  have a2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thTwo p.1 0 ^ 2) p :=
    (differentiableAt_thTwo p hp h0).pow 2
  have b3 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thThree p.1 p.2 ^ 2) p :=
    (differentiableAt_thThree p hp hz).pow 2
  have b4 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thFour p.1 p.2 ^ 2) p :=
    (differentiableAt_thFour p hp hz).pow 2
  have b2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thTwo p.1 p.2 ^ 2) p :=
    (differentiableAt_thTwo p hp hz).pow 2
  have tA : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ thThree p.1 0 ^ 2 * thFour p.1 0 ^ 2 * thTwo p.1 p.2 ^ 2) p :=
    (a3.mul a4).mul b2
  have tB : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ thTwo p.1 0 ^ 2 * thFour p.1 0 ^ 2 * thThree p.1 p.2 ^ 2) p :=
    (a2.mul a4).mul b3
  have tC : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ thTwo p.1 0 ^ 2 * thThree p.1 0 ^ 2 * thFour p.1 p.2 ^ 2) p :=
    (a2.mul a3).mul b4
  have hB : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ phiBracket p.1 p.2) p := by
    have e : (fun p : ℂ × ℂ ↦ phiBracket p.1 p.2) = fun p ↦
        thThree p.1 0 ^ 2 * thFour p.1 0 ^ 2 * thTwo p.1 p.2 ^ 2 +
          thTwo p.1 0 ^ 2 * thFour p.1 0 ^ 2 * thThree p.1 p.2 ^ 2 +
            thTwo p.1 0 ^ 2 * thThree p.1 0 ^ 2 * thFour p.1 p.2 ^ 2 := by
      funext p; rw [phiBracket]
    rw [e]
    exact (tA.add tB).add tC
  have e : (fun p : ℂ × ℂ ↦ phiTwelve p.1 p.2) = fun p ↦ η p.1 ^ 18 * phiBracket p.1 p.2 := by
    funext p; rw [phiTwelve]
  rw [e]
  exact (hη.pow 18).mul hB

/-! ## Eighth-series -/

/-- The term `κ e^{2πi(Nτ/8 + Rz/2)}`. -/
noncomputable def eTerm (κ : ℂ) (N R : ℤ) (τ z : ℂ) : ℂ :=
  κ * cexp (2 * π * I * (N * τ / 8 + R * z / 2))

theorem hasSum_prod_mul {ι ι' : Type*} {f : ι → ℂ} {g : ι' → ℂ} {s s' : ℂ} (h : HasSum f s)
    (h' : HasSum g s') : HasSum (fun x : ι × ι' ↦ f x.1 * g x.2) (s * s') := by
  have hn := summable_norm_iff.mpr h.summable
  have hn' := summable_norm_iff.mpr h'.summable
  exact HasSum.mul h h' (summable_mul_of_summable_norm hn hn')

theorem eTerm_mul (κ κ' : ℂ) (N N' R R' : ℤ) (τ z : ℂ) :
    eTerm (κ * κ') (N + N') (R + R') τ z = eTerm κ N R τ z * eTerm κ' N' R' τ z := by
  rw [eTerm, eTerm, eTerm, mul_mul_mul_comm κ, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasSum_eTerm_mul {ι ι' : Type*} {κ : ι → ℂ} {N R : ι → ℤ} {κ' : ι' → ℂ} {N' R' : ι' → ℤ}
    {τ z s s' : ℂ} (h : HasSum (fun i ↦ eTerm (κ i) (N i) (R i) τ z) s)
    (h' : HasSum (fun i ↦ eTerm (κ' i) (N' i) (R' i) τ z) s') :
    HasSum (fun x : ι × ι' ↦ eTerm (κ x.1 * κ' x.2) (N x.1 + N' x.2) (R x.1 + R' x.2) τ z)
      (s * s') := by
  have hm := hasSum_prod_mul h h'
  convert hm using 1
  funext x
  exact eTerm_mul _ _ _ _ _ _ τ z

/-- A series in `z` evaluated at `0` is a series with `R = 0`. -/
theorem hasSum_eTerm_zero {ι : Type*} {κ : ι → ℂ} {N R : ι → ℤ} {τ s : ℂ}
    (h : HasSum (fun i ↦ eTerm (κ i) (N i) (R i) τ 0) s) (z : ℂ) :
    HasSum (fun i ↦ eTerm (κ i) (N i) ((fun _ ↦ 0) i) τ z) s := by
  convert h using 2 with i
  simp [eTerm]

theorem hasSum_eta_e {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun j : ℕ ↦ eTerm (etaCoef j) (6 + 8 * j) ((fun _ ↦ 0) j) τ z) (η τ ^ 18) := by
  have h := (hasSum_etaProd (norm_cexp_two_pi_I_lt_one hτ)).mul_left (cexp (3 * π * I * τ / 2))
  rw [← eta_pow_eq hτ] at h
  convert h using 1
  funext j
  simp only [eTerm]
  rw [← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasSum_thThree_e {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasSum (fun k : ℤ ↦ eTerm ((fun _ ↦ 1) k) (4 * k ^ 2) (2 * k) τ w) (thThree τ w) := by
  rw [thThree]
  convert hasSum_jacobiTheta₂_term w hτ using 2 with k
  simp only [eTerm, jacobiTheta₂_term, one_mul]
  congr 1
  push_cast
  ring

theorem hasSum_thFour_e {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasSum (fun k : ℤ ↦ eTerm (cexp (π * I * k)) (4 * k ^ 2) (2 * k) τ w) (thFour τ w) := by
  rw [thFour]
  convert hasSum_jacobiTheta₂_term (w + 1 / 2) hτ using 2 with k
  simp only [eTerm, jacobiTheta₂_term]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasSum_thTwo_e {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasSum (fun k : ℤ ↦ eTerm ((fun _ ↦ 1) k) ((2 * k + 1) ^ 2) (2 * k + 1) τ w) (thTwo τ w) := by
  rw [thTwo]
  convert (hasSum_jacobiTheta₂_term (w + τ / 2) hτ).mul_left
    (cexp (π * I * τ / 4 + π * I * w)) using 2 with k
  simp only [eTerm, jacobiTheta₂_term, one_mul]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Grouping by `(N, R)` -/

/-- `C(y) = Σ_{idx x = y} κ(x)`. -/
noncomputable def fiberCoef {ι : Type*} (κ : ι → ℂ) (idx : ι → ℤ × ℤ) (y : ℤ × ℤ) : ℂ :=
  ∑' x : {x // idx x = y}, κ x.1

theorem hasSum_fiber_eTerm {ι : Type*} {κ : ι → ℂ} {N R : ι → ℤ} {τ z s : ℂ}
    (h : HasSum (fun i ↦ eTerm (κ i) (N i) (R i) τ z) s) :
    HasSum (fun y : ℤ × ℤ ↦ eTerm (fiberCoef κ (fun i ↦ (N i, R i)) y) y.1 y.2 τ z) s := by
  have h2 := ((Equiv.sigmaFiberEquiv (fun i ↦ (N i, R i))).hasSum_iff).mpr h
  refine h2.sigma fun y ↦ ?_
  have hs : Summable fun c : {x // (N x, R x) = y} ↦ eTerm (κ c.1) (N c.1) (R c.1) τ z :=
    h.summable.subtype _
  have hE : ∀ c : {x // (N x, R x) = y},
      eTerm (κ c.1) (N c.1) (R c.1) τ z =
        κ c.1 * cexp (2 * π * I * (y.1 * τ / 8 + y.2 * z / 2)) := by
    intro c
    have h1 : N c.1 = y.1 := congrArg Prod.fst c.2
    have h2 : R c.1 = y.2 := congrArg Prod.snd c.2
    rw [eTerm, h1, h2]
  simp only [hE] at hs
  have h3 := hs.hasSum
  rw [tsum_mul_right] at h3
  convert h3 using 1
  · funext c
    exact hE c
  · rfl

theorem exists_of_fiberCoef_ne_zero {ι : Type*} {κ : ι → ℂ} {idx : ι → ℤ × ℤ} {y : ℤ × ℤ}
    (h : fiberCoef κ idx y ≠ 0) : ∃ x, idx x = y := by
  by_contra hne
  push Not at hne
  have : IsEmpty {x // idx x = y} := ⟨fun x ↦ hne x.1 x.2⟩
  exact h (by simp [fiberCoef])

/-- **The coefficients of an eighth-series are unique.** -/
theorem eCoef_unique {C C' : ℤ × ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun y : ℤ × ℤ ↦ eTerm (C y) y.1 y.2 τ z) (f τ z))
    (h' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun y : ℤ × ℤ ↦ eTerm (C' y) y.1 y.2 τ z) (f τ z))
    (y : ℤ × ℤ) : C y = C' y := by
  have conv : ∀ D : ℤ × ℤ → ℂ, (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun y : ℤ × ℤ ↦ eTerm (D y) y.1 y.2 τ z) (f τ z)) → ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ D (nr.1, nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (f (8 * τ) (2 * z)) := by
    intro D hD τ hτ z
    have h8 : 0 < (8 * τ).im := by simp; linarith
    convert hD (8 * τ) h8 (2 * z) using 1
    funext nr
    rw [eTerm]
    congr 2
    ring
  exact coef_eq_of_hasSum_two (c := fun n r ↦ C (n, r)) (c' := fun n r ↦ C' (n, r))
    (f := fun τ z ↦ f (8 * τ) (2 * z)) (conv C h) (conv C' h') y.1 y.2

theorem eTerm_add_one_left (κ : ℂ) (N R : ℤ) (τ z : ℂ) :
    eTerm κ N R (τ + 1) z = eTerm (κ * cexp (2 * π * I * N / 8)) N R τ z := by
  rw [eTerm, eTerm, mul_assoc κ, ← Complex.exp_add]
  congr 2
  ring

theorem eTerm_add_one_right (κ : ℂ) (N R : ℤ) (τ z : ℂ) :
    eTerm κ N R τ (z + 1) = eTerm (κ * cexp (π * I * R)) N R τ z := by
  rw [eTerm, eTerm, mul_assoc κ, ← Complex.exp_add]
  congr 2
  ring

theorem dvd_of_cexp_eq_one {d : ℕ} (hd : (d : ℂ) ≠ 0) {M : ℤ} (h : cexp (2 * π * I * M / d) = 1) :
    (d : ℤ) ∣ M := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  field_simp at hn
  exact_mod_cast hn

/-- **Integrality from the laws `T` and `z ↦ z + 1`.** -/
theorem eCoef_integral {C : ℤ × ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun y : ℤ × ℤ ↦ eTerm (C y) y.1 y.2 τ z) (f τ z))
    (hT : ∀ τ z, f (τ + 1) z = f τ z) (hZ : ∀ τ z, f τ (z + 1) = f τ z) {y : ℤ × ℤ}
    (hy : C y ≠ 0) : 8 ∣ y.1 ∧ 2 ∣ y.2 := by
  constructor
  · have hu := eCoef_unique (C' := fun y ↦ C y * cexp (2 * π * I * y.1 / 8)) h (fun τ hτ z ↦ by
      have := h (τ + 1) (by simpa using hτ) z
      rw [hT] at this
      simpa only [eTerm_add_one_left] using this) y
    have he : cexp (2 * π * I * y.1 / 8) = 1 := by
      have := congrArg (· / C y) hu
      simp only [mul_div_assoc] at this
      field_simp at this
      exact this.symm
    have := dvd_of_cexp_eq_one (d := 8) (by norm_num) (by exact_mod_cast he)
    exact_mod_cast this
  · have hu := eCoef_unique (C' := fun y ↦ C y * cexp (π * I * y.2)) h (fun τ hτ z ↦ by
      have := h τ hτ (z + 1)
      rw [hZ] at this
      simpa only [eTerm_add_one_right] using this) y
    have he : cexp (2 * π * I * y.2 / 2) = 1 := by
      have := congrArg (· / C y) hu
      field_simp at this
      rw [show 2 * π * I * (y.2 : ℂ) / 2 = π * I * y.2 by ring]
      exact this.symm
    have := dvd_of_cexp_eq_one (d := 2) (by norm_num) (by exact_mod_cast he)
    exact_mod_cast this

/-! ## The three products -/

/-- Indices `(j, k₁, …, k₆)`: `j` for `η¹⁸`, `k₁, k₂, k₃, k₄` for the thetas at `0` and `k₅, k₆`
for the thetas at `z`. -/
abbrev I7 := ((((((ℕ × ℤ) × ℤ) × ℤ) × ℤ) × ℤ) × ℤ)

/-- `κ` for `η¹⁸ϑ₃(0)²ϑ₄(0)²ϑ₂(z)²`. -/
noncomputable def kappaA (x : I7) : ℂ :=
  etaCoef x.1.1.1.1.1.1 * cexp (π * I * x.1.1.1.2) * cexp (π * I * x.1.1.2)

/-- `κ` for `η¹⁸ϑ₂(0)²ϑ₄(0)²ϑ₃(z)²`. -/
noncomputable def kappaB (x : I7) : ℂ :=
  etaCoef x.1.1.1.1.1.1 * cexp (π * I * x.1.1.1.2) * cexp (π * I * x.1.1.2)

/-- `κ` for `η¹⁸ϑ₂(0)²ϑ₃(0)²ϑ₄(z)²`. -/
noncomputable def kappaC (x : I7) : ℂ :=
  etaCoef x.1.1.1.1.1.1 * cexp (π * I * x.1.2) * cexp (π * I * x.2)

/-- `8 ×` the `q`-exponent of a term of `η¹⁸ϑ₃(0)²ϑ₄(0)²ϑ₂(z)²`. -/
def idxNA (x : I7) : ℤ :=
  6 + 8 * (x.1.1.1.1.1.1 : ℤ) + 4 * x.1.1.1.1.1.2 ^ 2 + 4 * x.1.1.1.1.2 ^ 2 + 4 * x.1.1.1.2 ^ 2 +
    4 * x.1.1.2 ^ 2 + (2 * x.1.2 + 1) ^ 2 + (2 * x.2 + 1) ^ 2

/-- `8 ×` the `q`-exponent of a term of the other two products. -/
def idxNB (x : I7) : ℤ :=
  6 + 8 * (x.1.1.1.1.1.1 : ℤ) + (2 * x.1.1.1.1.1.2 + 1) ^ 2 + (2 * x.1.1.1.1.2 + 1) ^ 2 +
    4 * x.1.1.1.2 ^ 2 + 4 * x.1.1.2 ^ 2 + 4 * x.1.2 ^ 2 + 4 * x.2 ^ 2

def idxA (x : I7) : ℤ × ℤ := (idxNA x, 2 * x.1.2 + 2 * x.2 + 2)

def idxB (x : I7) : ℤ × ℤ := (idxNB x, 2 * x.1.2 + 2 * x.2)

theorem hasSum_termA {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun x : I7 ↦ eTerm (kappaA x) (idxA x).1 (idxA x).2 τ z)
      (η τ ^ 18 * (thThree τ 0 ^ 2 * thFour τ 0 ^ 2 * thTwo τ z ^ 2)) := by
  have a3 := hasSum_eTerm_zero (hasSum_thThree_e hτ 0) z
  have a4 := hasSum_eTerm_zero (hasSum_thFour_e hτ 0) z
  have b2 := hasSum_thTwo_e hτ z
  have h := hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eTerm_mul
    (hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eta_e hτ z) a3) a3) a4) a4) b2) b2
  rw [show η τ ^ 18 * (thThree τ 0 ^ 2 * thFour τ 0 ^ 2 * thTwo τ z ^ 2) =
    η τ ^ 18 * thThree τ 0 * thThree τ 0 * thFour τ 0 * thFour τ 0 * thTwo τ z * thTwo τ z by ring]
  convert h using 1
  funext x
  simp only [kappaA, idxA, idxNA]
  congr 1 <;> ring

theorem hasSum_termB {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun x : I7 ↦ eTerm (kappaB x) (idxB x).1 (idxB x).2 τ z)
      (η τ ^ 18 * (thTwo τ 0 ^ 2 * thFour τ 0 ^ 2 * thThree τ z ^ 2)) := by
  have a2 := hasSum_eTerm_zero (hasSum_thTwo_e hτ 0) z
  have a4 := hasSum_eTerm_zero (hasSum_thFour_e hτ 0) z
  have b3 := hasSum_thThree_e hτ z
  have h := hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eTerm_mul
    (hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eta_e hτ z) a2) a2) a4) a4) b3) b3
  rw [show η τ ^ 18 * (thTwo τ 0 ^ 2 * thFour τ 0 ^ 2 * thThree τ z ^ 2) =
    η τ ^ 18 * thTwo τ 0 * thTwo τ 0 * thFour τ 0 * thFour τ 0 * thThree τ z * thThree τ z by ring]
  convert h using 1
  funext x
  simp only [kappaB, idxB, idxNB]
  congr 1 <;> ring

theorem hasSum_termC {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun x : I7 ↦ eTerm (kappaC x) (idxB x).1 (idxB x).2 τ z)
      (η τ ^ 18 * (thTwo τ 0 ^ 2 * thThree τ 0 ^ 2 * thFour τ z ^ 2)) := by
  have a2 := hasSum_eTerm_zero (hasSum_thTwo_e hτ 0) z
  have a3 := hasSum_eTerm_zero (hasSum_thThree_e hτ 0) z
  have b4 := hasSum_thFour_e hτ z
  have h := hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eTerm_mul
    (hasSum_eTerm_mul (hasSum_eTerm_mul (hasSum_eta_e hτ z) a2) a2) a3) a3) b4) b4
  rw [show η τ ^ 18 * (thTwo τ 0 ^ 2 * thThree τ 0 ^ 2 * thFour τ z ^ 2) =
    η τ ^ 18 * thTwo τ 0 * thTwo τ 0 * thThree τ 0 * thThree τ 0 * thFour τ z * thFour τ z by ring]
  convert h using 1
  funext x
  simp only [kappaC, idxB, idxNB]
  congr 1 <;> ring

/-- **`2N − R² = 12 + 16j + 8(k₁² + k₂² + k₃² + k₄²) + 4(k₅ − k₆)²`.** -/
theorem disc_A (x : I7) : 2 * (idxA x).1 - (idxA x).2 ^ 2 = 12 + 16 * (x.1.1.1.1.1.1 : ℤ) +
    8 * (x.1.1.1.1.1.2 ^ 2 + x.1.1.1.1.2 ^ 2 + x.1.1.1.2 ^ 2 + x.1.1.2 ^ 2) +
      4 * (x.1.2 - x.2) ^ 2 := by
  simp only [idxA, idxNA]; ring

/-- **`2N − R² = 12 + 16j + 2(2k₁ + 1)² + 2(2k₂ + 1)² + 8(k₃² + k₄²) + 4(k₅ − k₆)²`.** -/
theorem disc_B (x : I7) : 2 * (idxB x).1 - (idxB x).2 ^ 2 = 12 + 16 * (x.1.1.1.1.1.1 : ℤ) +
    2 * (2 * x.1.1.1.1.1.2 + 1) ^ 2 + 2 * (2 * x.1.1.1.1.2 + 1) ^ 2 +
      8 * (x.1.1.1.2 ^ 2 + x.1.1.2 ^ 2) + 4 * (x.1.2 - x.2) ^ 2 := by
  simp only [idxB, idxNB]; ring

theorem twelve_le_disc_A (x : I7) : 12 ≤ 2 * (idxA x).1 - (idxA x).2 ^ 2 := by
  rw [disc_A]
  have hj : (0 : ℤ) ≤ (x.1.1.1.1.1.1 : ℤ) := Int.natCast_nonneg _
  nlinarith [sq_nonneg x.1.1.1.1.1.2, sq_nonneg x.1.1.1.1.2, sq_nonneg x.1.1.1.2,
    sq_nonneg x.1.1.2, sq_nonneg (x.1.2 - x.2)]

theorem sixteen_le_disc_B (x : I7) : 16 ≤ 2 * (idxB x).1 - (idxB x).2 ^ 2 := by
  rw [disc_B]
  have hj : (0 : ℤ) ≤ (x.1.1.1.1.1.1 : ℤ) := Int.natCast_nonneg _
  have odd_sq : ∀ k : ℤ, 1 ≤ (2 * k + 1) ^ 2 := fun k ↦ by
    rcases le_or_gt 0 k with h | h <;> nlinarith
  have h1 := odd_sq x.1.1.1.1.1.2
  have h2 := odd_sq x.1.1.1.1.2
  nlinarith [sq_nonneg (x.1.1.1.2), sq_nonneg (x.1.1.2), sq_nonneg (x.1.2 - x.2)]

/-! ## The expansion of `φ` -/

/-- `C(N, R)`, the coefficient of `e^{2πi(Nτ/8 + Rz/2)}` in `φ`. -/
noncomputable def phiTwelveE (y : ℤ × ℤ) : ℂ :=
  fiberCoef kappaA idxA y + fiberCoef kappaB idxB y + fiberCoef kappaC idxB y

theorem eTerm_add (a b : ℂ) (N R : ℤ) (τ z : ℂ) :
    eTerm (a + b) N R τ z = eTerm a N R τ z + eTerm b N R τ z := by
  simp only [eTerm, add_mul]

theorem hasSum_phiTwelveE {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun y : ℤ × ℤ ↦ eTerm (phiTwelveE y) y.1 y.2 τ z) (phiTwelve τ z) := by
  have hA := hasSum_fiber_eTerm (hasSum_termA hτ z)
  have hB := hasSum_fiber_eTerm (hasSum_termB hτ z)
  have hC := hasSum_fiber_eTerm (hasSum_termC hτ z)
  have h := (hA.add hB).add hC
  rw [show phiTwelve τ z = η τ ^ 18 * (thThree τ 0 ^ 2 * thFour τ 0 ^ 2 * thTwo τ z ^ 2) +
      η τ ^ 18 * (thTwo τ 0 ^ 2 * thFour τ 0 ^ 2 * thThree τ z ^ 2) +
      η τ ^ 18 * (thTwo τ 0 ^ 2 * thThree τ 0 ^ 2 * thFour τ z ^ 2) by
    unfold phiTwelve phiBracket; ring]
  convert h using 1
  funext y
  rw [phiTwelveE, eTerm_add, eTerm_add]

theorem phiTwelve_add_one_right (τ z : ℂ) : phiTwelve τ (z + 1) = phiTwelve τ z := by
  have h := phiTwelve_elliptic 0 1 τ z
  simpa using h

theorem phiTwelveE_dvd {y : ℤ × ℤ} (hy : phiTwelveE y ≠ 0) : 8 ∣ y.1 ∧ 2 ∣ y.2 :=
  eCoef_integral (fun _ hτ z ↦ hasSum_phiTwelveE hτ z) (fun τ z ↦ phiTwelve_T τ z)
    phiTwelve_add_one_right hy

theorem phiTwelveE_disc {y : ℤ × ℤ} (hy : phiTwelveE y ≠ 0) : 12 ≤ 2 * y.1 - y.2 ^ 2 := by
  unfold phiTwelveE at hy
  by_cases hA : fiberCoef kappaA idxA y = 0
  · by_cases hB : fiberCoef kappaB idxB y = 0
    · have hC : fiberCoef kappaC idxB y ≠ 0 := by
        intro hC; rw [hA, hB, hC] at hy; simp at hy
      obtain ⟨x, hx⟩ := exists_of_fiberCoef_ne_zero hC
      have := sixteen_le_disc_B x; rw [hx] at this; linarith
    · obtain ⟨x, hx⟩ := exists_of_fiberCoef_ne_zero hB
      have := sixteen_le_disc_B x; rw [hx] at this; linarith
  · obtain ⟨x, hx⟩ := exists_of_fiberCoef_ne_zero hA
    have := twelve_le_disc_A x; rw [hx] at this; exact this

/-- `c(n, r) = C(8n, 2r)`. -/
noncomputable def phiTwelveCoef (n r : ℤ) : ℂ := phiTwelveE (8 * n, 2 * r)

/-- **The Fourier expansion of `φ`.** -/
theorem hasSum_phiTwelve {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ phiTwelveCoef nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (phiTwelve τ z) := by
  let g : ℤ × ℤ → ℤ × ℤ := fun nr ↦ (8 * nr.1, 2 * nr.2)
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g, Prod.mk.injEq] at hab
    ext <;> omega
  have hoff : ∀ y, y ∉ Set.range g → eTerm (phiTwelveE y) y.1 y.2 τ z = 0 := by
    intro y hy
    by_contra hne
    have hC : phiTwelveE y ≠ 0 := fun h ↦ hne (by rw [h, eTerm, zero_mul])
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := phiTwelveE_dvd hC
    exact hy ⟨(a, b), by simp only [g]; ext <;> simp [ha, hb]⟩
  have h := (hg.hasSum_iff hoff).mpr (hasSum_phiTwelveE hτ z)
  convert h using 1
  funext nr
  simp only [Function.comp_apply, g, eTerm, phiTwelveCoef]
  congr 2
  push_cast
  ring

theorem three_le_of_phiTwelveCoef_ne_zero {n r : ℤ} (h : phiTwelveCoef n r ≠ 0) :
    3 ≤ 4 * n - r ^ 2 := by
  have := phiTwelveE_disc h
  simp only at this
  nlinarith

/-- **`φ` as a Jacobi form of weight 12 and index 1.** -/
noncomputable def phiTwelveForm : JacobiForm 12 1 where
  toFun := phiTwelve
  holo := differentiableAt_phiTwelve
  modular := phiTwelve_modular
  elliptic := phiTwelve_elliptic
  expansion := ⟨phiTwelveCoef, fun n r h ↦ by
    have := three_le_of_phiTwelveCoef_ne_zero h; nlinarith, fun _ hτ z ↦ hasSum_phiTwelve hτ z⟩

/-- `c₀(N)` of `φ`. -/
noncomputable def phiTwelveC0 : ℤ → ℂ := indexOneC phiTwelveCoef

theorem jc_phiTwelveC0 (n r : ℤ) : jc phiTwelveC0 n r = phiTwelveCoef n r :=
  jc_indexOneC phiTwelveForm (fun _ hτ z ↦ hasSum_phiTwelve hτ z) n r

theorem hasSum_jc_phiTwelveC0 : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc phiTwelveC0 nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (phiTwelveForm.toFun τ z) := by
  intro τ hτ z
  simp only [jc_phiTwelveC0]
  exact hasSum_phiTwelve hτ z

/-- **`φ` is a cusp form**: `c₀(N) = 0` for `N ≤ 0`. -/
theorem phiTwelveC0_nonpos : ∀ N ≤ 0, phiTwelveC0 N = 0 := by
  intro N hN
  unfold phiTwelveC0 indexOneC
  split_ifs with h0 h3
  · by_contra h
    have := three_le_of_phiTwelveCoef_ne_zero h
    omega
  · by_contra h
    have := three_le_of_phiTwelveCoef_ne_zero h
    omega
  · rfl

theorem fiberCoef_A_eight_two : fiberCoef kappaA idxA (8, 2) = 1 := by
  let x0 : {x : I7 // idxA x = (8, 2)} := ⟨((((((0, 0), 0), 0), 0), 0), 0), by decide⟩
  have huniq : ∀ x : {x : I7 // idxA x = (8, 2)}, x = x0 := by
    rintro ⟨⟨⟨⟨⟨⟨⟨j, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, hx⟩
    have hd := disc_A ((((((j, k1), k2), k3), k4), k5), k6)
    rw [hx] at hd
    have h2 := congrArg Prod.snd hx
    simp only [idxA] at h2 hd
    have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    have s1 := sq_nonneg k1
    have s2 := sq_nonneg k2
    have s3 := sq_nonneg k3
    have s4 := sq_nonneg k4
    have s5 := sq_nonneg (k5 - k6)
    have e1 : k1 = 0 := by nlinarith
    have e2 : k2 = 0 := by nlinarith
    have e3 : k3 = 0 := by nlinarith
    have e4 : k4 = 0 := by nlinarith
    have e56 : k5 - k6 = 0 := by nlinarith
    have ej : (j : ℤ) = 0 := by nlinarith
    have e5 : k5 = 0 := by omega
    have e6 : k6 = 0 := by omega
    have ej' : j = 0 := by exact_mod_cast ej
    subst e1 e2 e3 e4 e5 e6 ej'
    rfl
  rw [fiberCoef, tsum_eq_single x0 (fun x hx ↦ absurd (huniq x) hx)]
  simp [x0, kappaA, etaCoef_zero]

theorem fiberCoef_B_eight_two (κ : I7 → ℂ) : fiberCoef κ idxB (8, 2) = 0 := by
  have : IsEmpty {x : I7 // idxB x = (8, 2)} := ⟨fun x ↦ by
    have h := sixteen_le_disc_B x.1
    rw [x.2] at h
    norm_num at h⟩
  simp [fiberCoef]

/-- **`c₀(3) = 1`**: the coefficient of `qζ` in `φ = (ζ + 10 + ζ⁻¹)q + ⋯`. -/
theorem phiTwelveC0_three : phiTwelveC0 3 = 1 := by
  unfold phiTwelveC0 indexOneC phiTwelveCoef phiTwelveE
  norm_num
  rw [fiberCoef_A_eight_two, fiberCoef_B_eight_two, fiberCoef_B_eight_two]
  norm_num

/-! ## The Maass lift `χ₁₂` -/

/-- **The Maass lift of `φ_{12,1}`**, a Siegel cusp form of weight 12 for `Sp₄(ℤ)`. -/
noncomputable def chiTwelveLift : SiegelModularForm (Fin 2) 12 :=
  maassLiftOfCusp (k := 12) (c₀ := phiTwelveC0) (by norm_num) ⟨6, by norm_num⟩
    phiTwelveC0_nonpos phiTwelveForm hasSum_jc_phiTwelveC0

theorem coeff₂_chiTwelveLift (t : ℤ × ℤ × ℤ) :
    chiTwelveLift.coeff₂ t = maassG 12 (discPart phiTwelveC0) t :=
  coeff₂_maassLiftOfCusp _ _ _ _ _ t

/-- **`A(1, 1, 1) = 1`.** -/
theorem coeff₂_chiTwelveLift_one : chiTwelveLift.coeff₂ (1, 1, 1) = 1 := by
  rw [coeff₂_chiTwelveLift]
  simp [maassG, maassA, cont3, disc3, discPart, phiTwelveC0_three]

end TauTrack.Siegel
