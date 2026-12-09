module

public import TauTrack.Siegel.PlusSpaceLevelImage
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# Theta components and the `S²` argument

The image theorem at squarefree index (`PlusSpaceLevelImage.lean`) builds the theta components
`h_μ` of `φ` from `h` by cutting `h` to one class of `μ² mod 4N` and dividing by the number of roots.
At non-squarefree `N` one class holds several orbits of `μ ↦ ±μ` (`{0, 4}` at `N = 4`), and the
components inside a class must be separated through the `S`-law. This file gives the general frame.

* **Families of components** (`CompData`): coefficient families `b_μ(D)`, `μ mod 2N`, supported on
  `D ≡ −μ² (4N)`, `D > 0`, with `b_{−μ} = b_μ`. Their components `F_μ(τ) = Σ_D b_μ(D) e(Dτ/4N)` and
  `φ = Σ_μ F_μ θ_μ`, with coefficients `c(n, r) = b_r(4Nn − r²)`. If the `F_μ` satisfy the `S`-law,
  `φ` is a Jacobi cusp form (`CompData.toJacobiForm`).
* **The `S²` argument** (`sDefectOf_neg_inv`, `sDefectOf_eq_zero`): for an even family `G` the defect
  `X(σ) = G(−1/σ) − C(σ) S G(σ)` satisfies `X(−1/σ) = −C(−1/σ) S X(σ)`, because `S² = −1` and
  `C(σ) C(−1/σ) 2N = 1`. So if the class sums of `X` vanish at every point, so do the class sums of
  `S X`, and a finite linear condition on `ℤ/2N` (`SepProperty N`: an even vector whose class sums
  and whose Fourier transform's class sums vanish is zero) gives `X = 0`.
* **Theta decomposition of a Jacobi form** (`CompData.ofJacobi`): the components of a Jacobi cusp
  form of even weight, and their `S`-law (`comp_S_ofJacobi`), from the modular law of `φ` and the
  independence of the `θ_μ` (`eq_zero_of_sum_thetaIndex`: shift `z` by `1/2N` and evaluate at
  `z = −μτ/2N`, where `θ_μ = e(−μ²τ/4N) θ(2Nτ) ≠ 0`).
* **Uniqueness** (`comp_eq_of_classSum_eq`): under `SepProperty N`, two families with the `S`-law
  and the same class sums are equal. So `φ ↦ h` is injective on all of `J^cusp_{k,N}` whenever
  `SepProperty N` holds.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ## The `S²` argument -/

/-- `(−2Niσ)^{1/2}(−2Ni(−1/σ))^{1/2} = 2N`: the product squares to `4N²` and has positive real part. -/
theorem cpow_half_mul_cpow_half_neg_inv {σ : ℂ} (hσ : 0 < σ.im) :
    (-I * (2 * N * σ)) ^ (1 / 2 : ℂ) * (-I * (2 * N * (-1 / σ))) ^ (1 / 2 : ℂ) = 2 * N := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  set p := (-I * (2 * N * σ)) ^ (1 / 2 : ℂ) with hp
  set q := (-I * (2 * N * (-1 / σ))) ^ (1 / 2 : ℂ) with hq
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have sq_half : ∀ u : ℂ, (u ^ (1 / 2 : ℂ)) ^ 2 = u := fun u ↦ by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have ha2 : (p * q) ^ 2 = (2 * N) ^ 2 := by
    have hX : σ * (-1 / σ) = -1 := by field_simp
    rw [mul_pow, hp, hq, sq_half, sq_half]
    linear_combination (I ^ 2 * 4 * (N : ℂ) ^ 2) * hX + (-4 * (N : ℂ) ^ 2) * I_sq
  have hpq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos_level N hσ)
  have hqq := abs_im_lt_re_cpow_half (re_neg_I_mul_pos_level N (im_neg_inv_pos_level hσ))
  rw [← hp] at hpq
  rw [← hq] at hqq
  have hare : 0 < (p * q).re := by
    rw [mul_re]
    have h1 := abs_nonneg p.im
    have h3 : |p.im| * |q.im| < p.re * q.re := by
      calc |p.im| * |q.im| ≤ |p.im| * q.re := mul_le_mul_of_nonneg_left hqq.le h1
        _ < p.re * q.re := mul_lt_mul_of_pos_right hpq (by linarith [abs_nonneg q.im])
    have h4 := le_abs_self (p.im * q.im)
    rw [abs_mul] at h4
    linarith
  have hprod : (p * q - 2 * N) * (p * q + 2 * N) = 0 := by linear_combination ha2
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg Complex.re h
    simp only [add_re, zero_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at this
    rw [mul_re] at hare
    linarith

/-- `C(σ) C(−1/σ) 2N = 1` for even `k`. -/
theorem sFactorLevel_mul_neg_inv (hk : Even k) {σ : ℂ} (hσ : 0 < σ.im) :
    sFactorLevel N k σ * sFactorLevel N k (-1 / σ) * (2 * N) = 1 := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hB := cpow_half_mul_cpow_half_neg_inv (N := N) hσ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold sFactorLevel
  rw [div_mul_div_comm, ← mul_zpow, hB, show σ * (-1 / σ) = -1 by field_simp, hk.neg_one_zpow]
  field_simp

theorem sFactorLevel_ne_zero {σ : ℂ} (hσ : 0 < σ.im) : sFactorLevel N k σ ≠ 0 := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  unfold sFactorLevel
  exact div_ne_zero (zpow_ne_zero _ hσ0) (PlusCuspFormLevel.cpow_ne_zero_level (N := N) hσ)

/-- **Orthogonality on `ℤ/2N`**: `Σ_ν e(2νx/4N) = 2N` if `2N ∣ x`, else `0`. -/
theorem sum_phase4N_two_mul_val (x : ℤ) :
    ∑ ν : ZMod (2 * N), phase4N N (2 * ν.val * x) = if (2 * N : ℤ) ∣ x then (2 * N : ℂ) else 0 := by
  have : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩
  have h := sum_range_exp_mul (2 * N) x
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hterm : ∀ t : ℕ, cexp (2 * π * I * t * x / ((2 * N : ℕ) : ℂ)) = phase4N N (2 * t * x) := by
    intro t
    unfold phase4N
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hterm] at h
  push_cast at h
  rw [← h]
  exact Finset.sum_nbij' (fun ν ↦ ν.val) (fun t ↦ (t : ZMod (2 * N)))
    (fun ν _ ↦ Finset.mem_range.mpr (ZMod.val_lt ν)) (fun _ _ ↦ Finset.mem_univ _)
    (fun ν _ ↦ ZMod.natCast_zmod_val ν)
    (fun t ht ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp ht)) (fun _ _ ↦ rfl)

theorem two_mul_dvd_add_iff (μ κ : ZMod (2 * N)) :
    (2 * N : ℤ) ∣ (μ.val : ℤ) + κ.val ↔ κ = -μ := by
  constructor
  · intro h
    rw [eq_neg_of_two_mul_dvd_add N h, neg_neg]
  · rintro rfl
    obtain ⟨p, hp⟩ := two_mul_dvd_val_sub N (neg_val_cast N μ)
    exact ⟨p, by linarith⟩

/-- `Σ_ν e(μν/2N) e(νκ/2N) = 2N [κ = −μ]`. -/
theorem sum_phase4N_mul_phase4N (μ κ : ZMod (2 * N)) :
    ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * phase4N N (2 * ν.val * κ.val) =
      if κ = -μ then (2 * N : ℂ) else 0 := by
  rw [← if_congr (two_mul_dvd_add_iff μ κ) rfl rfl, ← sum_phase4N_two_mul_val]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← phase4N_add]
  congr 1
  ring

variable (N) in
/-- The finite Fourier transform `x ↦ (Σ_ν e(μν/2N) x_ν)_μ` on `ℤ/2N`. -/
noncomputable def zFourier (x : ZMod (2 * N) → ℂ) (μ : ZMod (2 * N)) : ℂ :=
  ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * x ν

variable (N) in
/-- The class sum of `x` over `μ² ≡ μ₀² (4N)`. -/
noncomputable def sqClassSum (x : ZMod (2 * N) → ℂ) (μ₀ : ZMod (2 * N)) : ℂ :=
  ∑ μ : ZMod (2 * N), if (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 then x μ else 0

theorem sqClassSum_mul (c : ℂ) (x : ZMod (2 * N) → ℂ) (μ₀ : ZMod (2 * N)) :
    sqClassSum N (fun μ ↦ c * x μ) μ₀ = c * sqClassSum N x μ₀ := by
  unfold sqClassSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  split_ifs <;> simp

theorem sqClassSum_sub (x y : ZMod (2 * N) → ℂ) (μ₀ : ZMod (2 * N)) :
    sqClassSum N (fun μ ↦ x μ - y μ) μ₀ = sqClassSum N x μ₀ - sqClassSum N y μ₀ := by
  unfold sqClassSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  split_ifs <;> simp

theorem zFourier_neg {x : ZMod (2 * N) → ℂ} (hx : ∀ μ, x (-μ) = x μ) (μ : ZMod (2 * N)) :
    zFourier N x (-μ) = zFourier N x μ := by
  unfold zFourier
  rw [← Equiv.sum_comp (Equiv.neg (ZMod (2 * N)))
    (fun ν ↦ phase4N N (2 * ((-μ).val : ℤ) * ν.val) * x ν)]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  obtain ⟨p, hp⟩ := two_mul_dvd_val_sub N (neg_val_cast N μ)
  obtain ⟨q, hq⟩ := two_mul_dvd_val_sub N (neg_val_cast N ν)
  have e1 : ((-μ).val : ℤ) = -μ.val + 2 * N * p := by linarith
  have e2 : ((-ν).val : ℤ) = -ν.val + 2 * N * q := by linarith
  have hph : phase4N N (2 * ((-μ).val : ℤ) * ((-ν).val : ℤ)) = phase4N N (2 * μ.val * ν.val) :=
    phase4N_congr N ⟨-(q * μ.val) - p * ν.val + 2 * N * p * q, by rw [e1, e2]; ring⟩
  simp only [Equiv.neg_apply]
  rw [hph, hx]

variable (N) in
/-- **The separation property at index `N`**: an even vector on `ℤ/2N` whose class sums over
`μ² mod 4N` vanish, and whose Fourier transform's class sums vanish too, is zero. -/
def SepProperty : Prop :=
  ∀ x : ZMod (2 * N) → ℂ, (∀ μ, x (-μ) = x μ) → (∀ μ₀, sqClassSum N x μ₀ = 0) →
    (∀ μ₀, sqClassSum N (zFourier N x) μ₀ = 0) → ∀ μ, x μ = 0

/-- **The core of the `S²` argument**: an even family `G` on `ℍ` with `G(−1/σ) = c(σ) S G(σ)`,
`c(σ) ≠ 0`, whose class sums vanish everywhere, vanishes, given `SepProperty N`. -/
theorem eq_zero_of_classSum_of_fourier (hsep : SepProperty N) {G : ZMod (2 * N) → ℂ → ℂ}
    (hG : ∀ μ, G (-μ) = G μ) {c : ℂ → ℂ} (hc : ∀ σ : ℂ, 0 < σ.im → c σ ≠ 0)
    (hS : ∀ σ : ℂ, 0 < σ.im → ∀ μ, G μ (-1 / σ) = c σ * zFourier N (fun ν ↦ G ν σ) μ)
    (hP : ∀ σ : ℂ, 0 < σ.im → ∀ μ₀, sqClassSum N (fun μ ↦ G μ σ) μ₀ = 0)
    {σ : ℂ} (hσ : 0 < σ.im) (μ : ZMod (2 * N)) : G μ σ = 0 := by
  refine hsep (fun μ ↦ G μ σ) (fun μ ↦ by rw [hG]) (hP σ hσ) (fun μ₀ ↦ ?_) μ
  have h := hP (-1 / σ) (im_neg_inv_pos_level hσ) μ₀
  simp_rw [hS σ hσ] at h
  rw [sqClassSum_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (hc σ hσ)

variable (N) in
/-- **The `S`-defect of a family**:
`X_μ(σ) = G_μ(−1/σ) − C(σ) Σ_ν e(μν/2N) G_ν(σ)`. -/
noncomputable def sDefectOf (k : ℤ) (G : ZMod (2 * N) → ℂ → ℂ) (σ : ℂ) (μ : ZMod (2 * N)) : ℂ :=
  G μ (-1 / σ) - sFactorLevel N k σ * zFourier N (fun ν ↦ G ν σ) μ

theorem sDefectOf_neg {G : ZMod (2 * N) → ℂ → ℂ} (hG : ∀ μ, G (-μ) = G μ) (σ : ℂ)
    (μ : ZMod (2 * N)) : sDefectOf N k G σ (-μ) = sDefectOf N k G σ μ := by
  unfold sDefectOf
  rw [hG, zFourier_neg (fun ν ↦ by rw [hG])]

/-- **`S² = −1` on defects**: for an even family, `X(−1/σ) = −C(−1/σ) S X(σ)`. -/
theorem sDefectOf_neg_inv (hk : Even k) {G : ZMod (2 * N) → ℂ → ℂ} (hG : ∀ μ, G (-μ) = G μ)
    {σ : ℂ} (hσ : 0 < σ.im) (μ : ZMod (2 * N)) :
    sDefectOf N k G (-1 / σ) μ =
      -sFactorLevel N k (-1 / σ) * zFourier N (sDefectOf N k G σ) μ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hinv : -1 / (-1 / σ) = σ := by field_simp
  have hCC := sFactorLevel_mul_neg_inv (N := N) hk hσ
  set C := sFactorLevel N k σ
  set C' := sFactorLevel N k (-1 / σ)
  have hD : ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) *
      (C * ∑ κ : ZMod (2 * N), phase4N N (2 * ν.val * κ.val) * G κ σ) = C * (2 * N * G μ σ) := by
    calc _ = ∑ ν : ZMod (2 * N), ∑ κ : ZMod (2 * N), C * (phase4N N (2 * μ.val * ν.val) *
          phase4N N (2 * ν.val * κ.val) * G κ σ) := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          ring
      _ = C * ∑ κ : ZMod (2 * N), (∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) *
          phase4N N (2 * ν.val * κ.val)) * G κ σ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = C * (2 * N * G μ σ) := by
          simp_rw [sum_phase4N_mul_phase4N, ite_mul, zero_mul]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hG]
  unfold sDefectOf zFourier
  rw [hinv]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hD]
  linear_combination (-G μ σ) * hCC

/-- **The `S²` argument**: under `SepProperty N`, an even family whose `S`-defect has vanishing
class sums everywhere satisfies the `S`-law. -/
theorem sDefectOf_eq_zero (hsep : SepProperty N) (hk : Even k) {G : ZMod (2 * N) → ℂ → ℂ}
    (hG : ∀ μ, G (-μ) = G μ)
    (hP : ∀ σ : ℂ, 0 < σ.im → ∀ μ₀, sqClassSum N (sDefectOf N k G σ) μ₀ = 0)
    {σ : ℂ} (hσ : 0 < σ.im) (μ : ZMod (2 * N)) : sDefectOf N k G σ μ = 0 :=
  eq_zero_of_classSum_of_fourier (G := fun μ σ ↦ sDefectOf N k G σ μ) hsep
    (fun μ ↦ funext fun σ ↦ sDefectOf_neg hG σ μ)
    (c := fun σ ↦ -sFactorLevel N k (-1 / σ))
    (fun _ hσ ↦ neg_ne_zero.mpr (sFactorLevel_ne_zero (im_neg_inv_pos_level hσ)))
    (fun _ hσ μ ↦ sDefectOf_neg_inv hk hG hσ μ) hP hσ μ

/-! ## Relations of the defect -/

/-- **The `Γ₀(4N)` relation of a defect in terms of twisted sums**: with `au ≡ 1 (4N)`,
`Σ_μ e(−aμ²/4N) X_μ(σ) = Σ_μ e(−aμ²/4N) G_μ(−1/σ) − C(σ) g(−a) Σ_ν e(uν²/4N) G_ν(σ)`. -/
theorem sum_phase4N_sDefectOf (G : ZMod (2 * N) → ℂ → ℂ) {a u : ℤ}
    (hau : (4 * N : ℤ) ∣ a * u - 1) (σ : ℂ) :
    ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * sDefectOf N k G σ μ =
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * G μ (-1 / σ) -
        sFactorLevel N k σ * gauss4N N (-a) *
          ∑ ν : ZMod (2 * N), phase4N N (-(-u) * (ν.val : ℤ) ^ 2) * G ν σ := by
  have hsq : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N),
      phase4N N (-a * (μ.val : ℤ) ^ 2) * phase4N N (2 * μ.val * ν.val) =
      phase4N N (u * (ν.val : ℤ) ^ 2) * gauss4N N (-a) := by
    intro ν
    rw [← sum_phase4N_complete N hau]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← phase4N_add]
  unfold sDefectOf zFourier
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  calc ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * (sFactorLevel N k σ *
        ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * G ν σ)
      = ∑ μ : ZMod (2 * N), ∑ ν : ZMod (2 * N), sFactorLevel N k σ *
          (phase4N N (-a * (μ.val : ℤ) ^ 2) * phase4N N (2 * μ.val * ν.val) * G ν σ) := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        ring
    _ = sFactorLevel N k σ * ∑ ν : ZMod (2 * N), (∑ μ : ZMod (2 * N),
          phase4N N (-a * (μ.val : ℤ) ^ 2) * phase4N N (2 * μ.val * ν.val)) * G ν σ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := by
        simp_rw [hsq, neg_neg]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        ring

/-- **Transfer of the `Γ₀(4N)` relations**: if two families have the same twisted sums
`Σ_μ e(−tμ²/4N) G_μ(x)` for every `t` and `x ∈ ℍ`, their defects satisfy the same relations. -/
theorem sum_phase4N_sDefectOf_eq {G G' : ZMod (2 * N) → ℂ → ℂ}
    (hR : ∀ t : ℤ, ∀ x : ℂ, 0 < x.im → ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * G μ x =
      ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * G' μ x)
    {a : ℤ} (ha : IsCoprime a (4 * N)) {σ : ℂ} (hσ : 0 < σ.im) :
    ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * sDefectOf N k G σ μ =
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * sDefectOf N k G' σ μ := by
  obtain ⟨u, v, huv⟩ := ha
  have hau : (4 * N : ℤ) ∣ a * u - 1 := ⟨-v, by linarith⟩
  rw [sum_phase4N_sDefectOf G hau, sum_phase4N_sDefectOf G' hau, hR a _ (im_neg_inv_pos_level hσ),
    hR (-u) σ hσ]

/-- **The relation at `a = 0`**: `Σ_μ X_μ(σ) = Σ_μ G_μ(−1/σ) − 2N C(σ) G_0(σ)`. -/
theorem sum_sDefectOf (G : ZMod (2 * N) → ℂ → ℂ) (σ : ℂ) :
    ∑ μ : ZMod (2 * N), sDefectOf N k G σ μ =
      ∑ μ : ZMod (2 * N), G μ (-1 / σ) - sFactorLevel N k σ * (2 * N * G 0 σ) := by
  have horth : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) =
      if ν = 0 then (2 * N : ℂ) else 0 := by
    intro ν
    rw [sum_phase4N_two_mul_val]
    have hiff : (2 * N : ℤ) ∣ (ν.val : ℤ) ↔ ν = 0 := by
      constructor
      · intro hd
        have h0 := eq_of_two_mul_dvd_sub N (μ := ν) (ν := 0) (by simpa using hd)
        exact h0
      · rintro rfl
        simp
    exact if_congr hiff rfl rfl
  unfold sDefectOf zFourier
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, horth, ite_mul, zero_mul]
  simp

/-! ## Families of components -/

/-- **A family of theta components**: coefficients `b_μ(D)`, `μ mod 2N`, with `b_μ(D) = 0` for
`D ≤ 0` and unless `D ≡ −μ² (4N)`, and `b_{−μ} = b_μ`. -/
structure CompData (N : ℕ) [NeZero N] where
  /-- The coefficients `b_μ(D)` of `F_μ(τ) = Σ_D b_μ(D) e(Dτ/4N)`. -/
  b : ZMod (2 * N) → ℤ → ℂ
  qsummable : ∀ μ, QSummable (b μ)
  nonpos : ∀ μ, ∀ D ≤ 0, b μ D = 0
  support : ∀ μ D, (D + (μ.val : ℤ) ^ 2) % (4 * N) ≠ 0 → b μ D = 0
  neg : ∀ μ, b (-μ) = b μ

namespace CompData

variable (F : CompData N)

/-- `F_μ(τ) = Σ_D b_μ(D) e(Dτ/4N)`. -/
noncomputable def comp (μ : ZMod (2 * N)) (τ : ℂ) : ℂ := qser (F.b μ) (τ / (4 * N))

theorem comp_neg (μ : ZMod (2 * N)) : F.comp (-μ) = F.comp μ := by
  funext τ
  unfold comp
  rw [F.neg]

/-- `F_μ(τ) = Σ_M b_μ(4NM − μ²) e((4NM − μ²)τ/4N)`. -/
theorem hasSum_comp (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun M : ℤ ↦ F.b μ (4 * N * M - (μ.val : ℤ) ^ 2) *
      cexp (2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * (τ / (4 * N)))))
      (F.comp μ τ) := by
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  have hq := hasSum_qser (F.qsummable μ) (F.nonpos μ) (im_div_four_mul_pos N hτ)
  have hg : Function.Injective (fun M : ℤ ↦ 4 * N * M - (μ.val : ℤ) ^ 2) := by
    intro M M' hM
    simp only [sub_left_inj] at hM
    exact mul_left_cancel₀ h4N hM
  have hf : ∀ D ∉ Set.range (fun M : ℤ ↦ 4 * N * M - (μ.val : ℤ) ^ 2),
      F.b μ D * cexp (2 * π * I * (D * (τ / (4 * N)))) = 0 := by
    intro D hD
    rw [F.support μ D (fun hc ↦ hD ?_), zero_mul]
    obtain ⟨M, hM⟩ := Int.dvd_of_emod_eq_zero hc
    exact ⟨M, by simp only; linarith⟩
  exact (hg.hasSum_iff hf).mpr hq

/-- **The `T`-law**: `F_μ(τ + t) = e(−tμ²/4N) F_μ(τ)`. -/
theorem comp_add_int (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) (t : ℤ) :
    F.comp μ (τ + t) = phase4N N (-t * (μ.val : ℤ) ^ 2) * F.comp μ τ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hτ' : 0 < (τ + t).im := by simpa using hτ
  refine (F.hasSum_comp μ hτ').unique ?_
  convert (F.hasSum_comp μ hτ).mul_left (phase4N N (-t * (μ.val : ℤ) ^ 2)) using 1
  funext M
  unfold phase4N
  rw [show 2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * ((τ + t) / (4 * N))) =
      ((M * t : ℤ) : ℂ) * (2 * π * I) + (2 * π * I * ((-t * (μ.val : ℤ) ^ 2 : ℤ) : ℂ) / (4 * N) +
        2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * (τ / (4 * N)))) by
      push_cast; field_simp; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  ring

theorem differentiableAt_comp (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (F.comp μ) τ := by
  have h4 : 0 < (τ / (4 * N)).im := im_div_four_mul_pos N hτ
  have hD := differentiableOn_qser (F.qsummable μ) (F.nonpos μ)
  have hU : {τ : ℂ | 0 < τ.im} ∈ nhds (τ / (4 * N)) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h4
  exact (hD.differentiableAt hU).comp τ (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ ↦ τ / (4 * N)) τ)

/-! ### The Jacobi form `φ = Σ_μ F_μ θ_μ` -/

/-- The coefficients `c(n, r) = b_r(4Nn − r²)`. -/
noncomputable def jc (n r : ℤ) : ℂ := F.b (r : ZMod (2 * N)) (4 * N * n - r ^ 2)

/-- `φ(τ, z) = Σ_{μ mod 2N} F_μ(τ) θ_μ(τ, z)`. -/
noncomputable def jacobiFun (τ z : ℂ) : ℂ :=
  ∑ μ : ZMod (2 * N), F.comp μ τ * thetaIndex N μ.val τ z

/-- **The slice `r ≡ μ (2N)` of the expansion is `F_μ θ_μ`.** -/
theorem hasSum_slice (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ if ((nr.2 : ZMod (2 * N)) = μ) then
      F.jc nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) else 0)
      (F.comp μ τ * thetaIndex N μ.val τ z) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hA := F.hasSum_comp μ hτ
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
    unfold jc thetaIndexTerm
    rw [hc, show 4 * N * (M + μ.val * s + N * s ^ 2) - ((μ.val : ℤ) + 2 * N * s) ^ 2 =
      4 * N * M - (μ.val : ℤ) ^ 2 by ring, mul_assoc (F.b μ _) (cexp _) (cexp _),
      ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring

/-- **The expansion**: `φ(τ, z) = Σ_{n, r} b_r(4Nn − r²) qⁿζʳ`. -/
theorem hasSum_jacobiFun {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ F.jc nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (F.jacobiFun τ z) := by
  have h := hasSum_sum (s := Finset.univ) fun μ _ ↦ F.hasSum_slice μ hτ z
  convert h using 1
  funext nr
  rw [Finset.sum_ite_eq]
  · simp
  · rfl

theorem jacobiFun_T {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : F.jacobiFun (τ + 1) z = F.jacobiFun τ z := by
  have h1 := F.hasSum_jacobiFun (τ := τ + 1) (by simpa using hτ) z
  refine h1.unique ?_
  convert F.hasSum_jacobiFun hτ z using 1
  funext nr
  congr 1
  rw [show 2 * π * I * (nr.1 * (τ + 1) + nr.2 * z) =
      (nr.1 : ℂ) * (2 * π * I) + 2 * π * I * (nr.1 * τ + nr.2 * z) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem jacobiFun_elliptic (l n : ℤ) (τ z : ℂ) :
    F.jacobiFun τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * F.jacobiFun τ z := by
  unfold jacobiFun
  simp_rw [thetaIndex_elliptic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

theorem differentiableAt_jacobiFun (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ F.jacobiFun p.1 p.2) p := by
  have hq : ∀ μ : ZMod (2 * N), DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ F.comp μ p.1) p :=
    fun μ ↦ (F.differentiableAt_comp μ hp).comp p (by fun_prop)
  have hterm : ∀ μ ∈ (Finset.univ : Finset (ZMod (2 * N))), DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ F.comp μ p.1 * thetaIndex N μ.val p.1 p.2) p := fun μ _ ↦
    (hq μ).mul (differentiableAt_thetaIndex N μ.val p hp)
  unfold jacobiFun
  exact DifferentiableAt.fun_sum hterm

/-- **The `S`-law of the components**:
`F_μ(−1/τ) = τᵏ(−2Niτ)^{−1/2} Σ_ν e(μν/2N) F_ν(τ)`. -/
def SLaw (k : ℤ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → ∀ μ : ZMod (2 * N),
    F.comp μ (-1 / τ) = sFactorLevel N k τ * ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * F.comp ν τ

/-- The right side of the `S`-law, paired with `θ_μ(−1/τ, z/τ)`, sums to `τᵏ e(Nz²/τ) φ(τ, z)`. -/
theorem sum_sLaw_thetaIndex {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∑ μ : ZMod (2 * N), sFactorLevel N k τ * zFourier N (fun ν ↦ F.comp ν τ) μ *
      thetaIndex N μ.val (-1 / τ) (z / τ) =
      τ ^ k * cexp (2 * π * I * ((N : ℤ) : ℂ) * (z ^ 2 / τ)) * F.jacobiFun τ z := by
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hAdef
  have hA0 : A ≠ 0 := PlusCuspFormLevel.cpow_ne_zero_level (N := N) hτ
  have hS' : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) *
      thetaIndex N μ.val (-1 / τ) (z / τ) =
        A * cexp (2 * π * I * (N * z ^ 2 / τ)) * thetaIndex N ν.val τ z :=
    fun ν ↦ sum_thetaIndex_S N _ hτ z
  have hswap : ∑ μ : ZMod (2 * N), sFactorLevel N k τ * zFourier N (fun ν ↦ F.comp ν τ) μ *
      thetaIndex N μ.val (-1 / τ) (z / τ) =
      τ ^ k / A * ∑ ν : ZMod (2 * N), F.comp ν τ * ∑ μ : ZMod (2 * N),
        phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) (z / τ) := by
    simp_rw [zFourier, sFactorLevel, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [hS']
  unfold jacobiFun
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Int.cast_natCast]
  field_simp

theorem jacobiFun_S (hS : F.SLaw k) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    F.jacobiFun (-1 / τ) (z / τ) =
      τ ^ k * cexp (2 * π * I * ((N : ℤ) : ℂ) * (z ^ 2 / τ)) * F.jacobiFun τ z := by
  rw [← F.sum_sLaw_thetaIndex hτ z]
  unfold jacobiFun
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hS τ hτ μ]
  rfl

theorem jc_eq_zero {n r : ℤ} (h : 4 * N * n - r ^ 2 ≤ 0) : F.jc n r = 0 :=
  F.nonpos _ _ h

/-- **`F ↦ φ`**: a family with the `S`-law gives a Jacobi cusp form of weight `k`, index `N`. -/
noncomputable def toJacobiForm (hS : F.SLaw k) : JacobiForm k N where
  toFun := F.jacobiFun
  holo := F.differentiableAt_jacobiFun
  modular := modular_of_S_T (fun τ hτ z ↦ F.jacobiFun_S hS hτ z)
    (fun τ hτ z ↦ F.jacobiFun_T hτ z)
  elliptic := F.jacobiFun_elliptic
  expansion := ⟨fun n r ↦ F.jc n r, fun n r h ↦ by
    by_contra hlt
    push Not at hlt
    exact h (F.jc_eq_zero (by linarith)), fun _ hτ z ↦ F.hasSum_jacobiFun hτ z⟩

theorem toJacobiForm_toFun (hS : F.SLaw k) : (F.toJacobiForm hS).toFun = F.jacobiFun := rfl

/-- `c*` of the coefficients is the class sum `Σ_{μ² ≡ −D} b_μ(D)`. -/
theorem cStar_jc (D : ℤ) :
    cStar N F.jc D = ∑ μ : ZMod (2 * N), if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then F.b μ D else 0 := by
  unfold cStar
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  split_ifs with hμ
  · unfold jc
    rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hμ), add_sub_cancel_right]
    simp
  · rfl

/-- **`h((x + t)/4N) = Σ_μ e(−tμ²/4N) F_μ(x)`**, with `h = Σ_D c*(D) q^D` the class-sum series. -/
theorem hasSum_cStar_add_div {x : ℂ} (hx : 0 < x.im) (t : ℤ) :
    HasSum (fun D : ℤ ↦ cStar N F.jc D * cexp (2 * π * I * (D * ((x + t) / (4 * N)))))
      (∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * F.comp μ x) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hsum := hasSum_sum (s := Finset.univ) fun μ _ ↦
    (hasSum_qser (F.qsummable μ) (F.nonpos μ) (im_div_four_mul_pos N hx)).mul_left
      (phase4N N (-t * (μ.val : ℤ) ^ 2))
  have hv : ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * F.comp μ x =
      ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * qser (F.b μ) (x / (4 * N)) := rfl
  rw [hv]
  convert hsum using 1
  funext D
  rw [cStar_jc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  split_ifs with hc
  · have hp : phase4N N (-t * (μ.val : ℤ) ^ 2) = phase4N N (t * D) := by
      apply phase4N_congr
      obtain ⟨l, hl⟩ := Int.dvd_of_emod_eq_zero hc
      exact ⟨-(t * l), by linear_combination (-t) * hl⟩
    rw [hp]
    unfold phase4N
    have e : cexp (2 * π * I * ((t * D : ℤ) : ℂ) / (4 * N)) *
        cexp (2 * π * I * (D * (x / (4 * N)))) = cexp (2 * π * I * (D * ((x + t) / (4 * N)))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [← e]
    ring
  · rw [F.support μ D hc]
    ring

theorem qser_cStar_add_div {x : ℂ} (hx : 0 < x.im) (t : ℤ) :
    qser (cStar N F.jc) ((x + t) / (4 * N)) =
      ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * F.comp μ x :=
  (F.hasSum_cStar_add_div hx t).tsum_eq

/-- The class sums of the coefficients are the coefficients `c*(D)` on their class. -/
theorem sqClassSum_b (D : ℤ) (μ₀ : ZMod (2 * N)) :
    sqClassSum N (fun μ ↦ F.b μ D) μ₀ =
      if (D + (μ₀.val : ℤ) ^ 2) % (4 * N) = 0 then cStar N F.jc D else 0 := by
  rw [cStar_jc]
  unfold sqClassSum
  split_ifs with h0
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hiff : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 ↔
        (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 := by
      obtain ⟨l, hl⟩ := Int.dvd_of_emod_eq_zero h0
      constructor
      · rintro ⟨m, hm⟩
        exact Int.emod_eq_zero_of_dvd ⟨l + m, by linarith⟩
      · intro h1
        obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h1
        exact ⟨m - l, by linarith⟩
    exact if_congr hiff rfl rfl
  · refine Finset.sum_eq_zero fun μ _ ↦ ?_
    split_ifs with h1
    · refine F.support μ D fun h2 ↦ h0 ?_
      obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h2
      obtain ⟨l, hl⟩ := h1
      exact Int.emod_eq_zero_of_dvd ⟨m - l, by linarith⟩
    · rfl

theorem hasSum_sqClassSum_comp {σ : ℂ} (hσ : 0 < σ.im) (μ₀ : ZMod (2 * N)) :
    HasSum (fun D : ℤ ↦ sqClassSum N (fun μ ↦ F.b μ D) μ₀ * cexp (2 * π * I * (D * (σ / (4 * N)))))
      (sqClassSum N (fun μ ↦ F.comp μ σ) μ₀) := by
  have h : ∀ μ ∈ (Finset.univ : Finset (ZMod (2 * N))), HasSum (fun D : ℤ ↦
      (if (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 then F.b μ D else 0) *
        cexp (2 * π * I * (D * (σ / (4 * N)))))
      (if (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 then F.comp μ σ else 0) := by
    intro μ _
    split_ifs
    · exact hasSum_qser (F.qsummable μ) (F.nonpos μ) (im_div_four_mul_pos N hσ)
    · simp
  unfold sqClassSum
  convert hasSum_sum h using 1
  funext D
  rw [Finset.sum_mul]

end CompData

/-! ## Linear independence of the `θ_μ` -/

/-- `θ_μ(τ, z + j/2N) = e(jμ/2N) θ_μ(τ, z)`. -/
theorem thetaIndex_add_div (μ j : ℤ) (τ z : ℂ) :
    thetaIndex N μ τ (z + j / (2 * N)) = phase4N N (2 * j * μ) * thetaIndex N μ τ z := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : jacobiTheta₂ ((μ * τ + 2 * N * z) + j) (2 * N * τ) = jacobiTheta₂ (μ * τ + 2 * N * z) (2 * N * τ) := by
    simpa using jacobiTheta₂_add_int_mul_add_int ((μ : ℂ) * τ + 2 * N * z) (2 * N * τ) 0 j
  unfold thetaIndex phase4N
  rw [show (μ : ℂ) * τ + 2 * N * (z + j / (2 * N)) = (μ * τ + 2 * N * z) + j by field_simp; ring, h,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- `θ_μ(τ, −μτ/2N) = e(−μ²τ/4N) θ(2Nτ) ≠ 0`. -/
theorem thetaIndex_ne_zero (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaIndex N μ τ (-(μ * τ) / (2 * N)) ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold thetaIndex
  rw [show (μ : ℂ) * τ + 2 * N * (-(μ * τ) / (2 * N)) = 0 by field_simp; ring,
    ← jacobiTheta_eq_jacobiTheta₂]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (TauCeti.jacobiTheta_ne_zero (im_two_mul_natCast_pos N hτ))

/-- **The `θ_μ(τ, ·)`, `μ mod 2N`, are linearly independent**: shift `z` by `j/2N`, which multiplies
`θ_μ` by `e(jμ/2N)`, sum against `e(−jμ₀/2N)`, and evaluate where `θ_{μ₀} ≠ 0`. -/
theorem eq_zero_of_sum_thetaIndex {τ : ℂ} (hτ : 0 < τ.im) {A : ZMod (2 * N) → ℂ}
    (h : ∀ z : ℂ, ∑ μ : ZMod (2 * N), A μ * thetaIndex N μ.val τ z = 0) (μ₀ : ZMod (2 * N)) :
    A μ₀ = 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set z₀ : ℂ := -(((μ₀.val : ℤ) : ℂ) * τ) / (2 * N) with hz₀
  have key : ∑ ν : ZMod (2 * N), phase4N N (2 * ν.val * (-(μ₀.val : ℤ))) *
      ∑ μ : ZMod (2 * N), A μ * thetaIndex N μ.val τ (z₀ + ((ν.val : ℤ) : ℂ) / (2 * N)) = 0 :=
    Finset.sum_eq_zero fun ν _ ↦ by rw [h, mul_zero]
  have expand : ∑ ν : ZMod (2 * N), phase4N N (2 * ν.val * (-(μ₀.val : ℤ))) *
      ∑ μ : ZMod (2 * N), A μ * thetaIndex N μ.val τ (z₀ + ((ν.val : ℤ) : ℂ) / (2 * N)) =
      2 * N * (A μ₀ * thetaIndex N μ₀.val τ z₀) := by
    simp_rw [thetaIndex_add_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ μ : ZMod (2 * N), (∑ ν : ZMod (2 * N),
          phase4N N (2 * ν.val * ((μ.val : ℤ) - μ₀.val))) * (A μ * thetaIndex N μ.val τ z₀) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [show (2 * ν.val * ((μ.val : ℤ) - μ₀.val) : ℤ) =
            2 * ν.val * (-(μ₀.val : ℤ)) + 2 * ((ν.val : ℕ) : ℤ) * μ.val by ring, phase4N_add]
          ring
      _ = 2 * N * (A μ₀ * thetaIndex N μ₀.val τ z₀) := by
          rw [Finset.sum_eq_single μ₀]
          · rw [sum_phase4N_two_mul_val, sub_self]
            simp only [dvd_zero, ↓reduceIte]
          · intro μ _ hne
            have hnd : ¬ (2 * N : ℤ) ∣ (μ.val : ℤ) - μ₀.val := fun hd ↦ hne (eq_of_two_mul_dvd_sub N hd)
            rw [sum_phase4N_two_mul_val]
            simp only [hnd, ↓reduceIte, zero_mul]
          · simp
  have h2 : 2 * (N : ℂ) * (A μ₀ * thetaIndex N μ₀.val τ z₀) = 0 := expand ▸ key
  have hθ : thetaIndex N μ₀.val τ z₀ ≠ 0 := thetaIndex_ne_zero μ₀.val hτ
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    exact mul_ne_zero two_ne_zero hN h3
  · exact (mul_eq_zero.mp h3).resolve_right hθ

/-! ## The components of a Jacobi form -/

variable (N) in
/-- The coefficient family of `φ = Σ c(n, r) qⁿζʳ`: `b_μ(D) = c((D + μ²)/4N, μ)` on `D ≡ −μ² (4N)`. -/
noncomputable def jacobiCoeffFamily (c : ℤ → ℤ → ℂ) (μ : ZMod (2 * N)) (D : ℤ) : ℂ :=
  if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then c ((D + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0

theorem jacobiCoeffFamily_apply (c : ℤ → ℤ → ℂ) (μ : ZMod (2 * N)) (n : ℤ) :
    jacobiCoeffFamily N c μ (4 * N * n - (μ.val : ℤ) ^ 2) = c n μ.val := by
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  unfold jacobiCoeffFamily
  rw [sub_add_cancel]
  simp only [Int.mul_emod_right, ↓reduceIte]
  rw [Int.mul_ediv_cancel_left _ h4N]

section ofJacobi

variable (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
  (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ.toFun τ z))
  (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0)

include hc in
theorem qsummable_jacobiCoeffFamily (μ : ZMod (2 * N)) : QSummable (jacobiCoeffFamily N c μ) := by
  intro y hy
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  set τ₀ : ℂ := ((4 * N * y : ℝ) : ℂ) * I with hτ₀
  have hτ₀im : τ₀.im = 4 * N * y := by simp [hτ₀]
  have hτ₀pos : 0 < τ₀.im := by rw [hτ₀im]; positivity
  have hs := (summable_norm_iff.mpr (hc τ₀ hτ₀pos 0).summable).comp_injective
    (i := fun n : ℤ ↦ (n, (μ.val : ℤ))) (fun a b h ↦ by simpa using h)
  have hg : Function.Injective (fun n : ℤ ↦ 4 * N * n - (μ.val : ℤ) ^ 2) := by
    intro a b hab
    simp only [sub_left_inj] at hab
    exact mul_left_cancel₀ h4N hab
  refine (hg.summable_iff ?_).mp ?_
  · intro D hD
    unfold jacobiCoeffFamily
    split_ifs with h0
    · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h0
      exact absurd ⟨n, by simp only; linarith⟩ hD
    · simp
  · refine (hs.mul_right (Real.exp (2 * π * (μ.val : ℝ) ^ 2 * y))).congr fun n ↦ ?_
    simp only [Function.comp_apply, jacobiCoeffFamily_apply, mul_zero, add_zero, norm_mul,
      norm_cexp_qn, hτ₀im]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

include hc in
theorem jacobiCoeffFamily_neg (hk : Even k) (μ : ZMod (2 * N)) :
    jacobiCoeffFamily N c (-μ) = jacobiCoeffFamily N c μ := by
  funext D
  unfold jacobiCoeffFamily
  rw [emod_add_neg_val_sq]
  split_ifs with h
  · obtain ⟨p, hp⟩ := two_mul_dvd_val_sub N (neg_val_cast N μ)
    have e1 : ((-μ).val : ℤ) = -μ.val + 2 * N * p := by linarith
    obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
    have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
    have hD1 : (D + (μ.val : ℤ) ^ 2) / (4 * N) = n := by rw [hn, Int.mul_ediv_cancel_left _ h4N]
    have hD2 : (D + ((-μ).val : ℤ) ^ 2) / (4 * N) = n + (-(μ.val : ℤ)) * p + N * p ^ 2 := by
      rw [show D + ((-μ).val : ℤ) ^ 2 = 4 * N * (n + (-(μ.val : ℤ)) * p + N * p ^ 2) by
        rw [e1]; linear_combination hn, Int.mul_ediv_cancel_left _ h4N]
    rw [hD1, hD2, e1, coef_shift_index φ hc n (-(μ.val : ℤ)) p, coef_neg_of_even φ hk hc]
  · rfl

include hcusp in
theorem jacobiCoeffFamily_nonpos (μ : ZMod (2 * N)) :
    ∀ D ≤ 0, jacobiCoeffFamily N c μ D = 0 := by
  intro D hD
  unfold jacobiCoeffFamily
  split_ifs with h
  · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
    have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
    rw [hn, Int.mul_ediv_cancel_left _ h4N]
    exact hcusp _ _ (by linarith)
  · rfl

/-- **The theta components of a Jacobi cusp form** of even weight. -/
noncomputable def CompData.ofJacobi (hk : Even k) : CompData N where
  b := jacobiCoeffFamily N c
  qsummable := qsummable_jacobiCoeffFamily φ hc
  nonpos := jacobiCoeffFamily_nonpos hcusp
  support := fun μ D h ↦ by simp only [jacobiCoeffFamily, h, ↓reduceIte]
  neg := jacobiCoeffFamily_neg φ hc hk

include hc in
theorem CompData.jc_ofJacobi (hk : Even k) (n r : ℤ) :
    (CompData.ofJacobi φ hc hcusp hk).jc n r = c n r := by
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  obtain ⟨l, hl⟩ := two_mul_dvd_val_sub N (μ := (r : ZMod (2 * N))) (x := r) rfl
  set v : ℤ := ((r : ZMod (2 * N)).val : ℤ) with hv
  have e : v = r + 2 * N * l := by linarith
  unfold CompData.jc CompData.ofJacobi jacobiCoeffFamily
  simp only
  rw [← hv, show 4 * N * n - r ^ 2 + v ^ 2 = 4 * N * (n + r * l + N * l ^ 2) by rw [e]; ring]
  simp only [Int.mul_emod_right, ↓reduceIte]
  rw [Int.mul_ediv_cancel_left _ h4N, e, coef_shift_index φ hc n r l]

include hc in
theorem CompData.jacobiFun_ofJacobi (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (CompData.ofJacobi φ hc hcusp hk).jacobiFun τ z = φ.toFun τ z := by
  refine ((CompData.ofJacobi φ hc hcusp hk).hasSum_jacobiFun hτ z).unique ?_
  simp_rw [CompData.jc_ofJacobi φ hc hcusp hk]
  exact hc τ hτ z

/-- **The `S`-law of the theta components of a Jacobi form**, from the modular law and the
independence of the `θ_μ(−1/τ, ·)`. -/
theorem CompData.sLaw_ofJacobi (hk : Even k) : (CompData.ofJacobi φ hc hcusp hk).SLaw k := by
  intro τ hτ μ
  set F := CompData.ofJacobi φ hc hcusp hk with hFdef
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hY := eq_zero_of_sum_thetaIndex (N := N) (im_neg_inv_pos_level hτ)
    (A := fun μ ↦ F.comp μ (-1 / τ) - sFactorLevel N k τ * zFourier N (fun ν ↦ F.comp ν τ) μ)
    ?_ μ
  · exact sub_eq_zero.mp hY
  intro w
  have hw : w = (τ * w) / τ := by field_simp
  rw [hw]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [F.sum_sLaw_thetaIndex hτ (τ * w)]
  have hmod := φ.modular 0 (-1) 1 0 (by norm_num) τ hτ (τ * w)
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, zero_add, one_mul, add_zero]
    at hmod
  have h1 : ∑ μ : ZMod (2 * N), F.comp μ (-1 / τ) * thetaIndex N μ.val (-1 / τ) (τ * w / τ) =
      F.jacobiFun (-1 / τ) (τ * w / τ) := rfl
  have hJ1 : F.jacobiFun (-1 / τ) (τ * w / τ) = φ.toFun (-1 / τ) (τ * w / τ) :=
    CompData.jacobiFun_ofJacobi φ hc hcusp hk (im_neg_inv_pos_level hτ) _
  have hJ2 : F.jacobiFun τ (τ * w) = φ.toFun τ (τ * w) :=
    CompData.jacobiFun_ofJacobi φ hc hcusp hk hτ _
  rw [h1, hJ1, hJ2, hmod, sub_self]

end ofJacobi

/-! ## Uniqueness from the class sums -/

theorem zFourier_sub (x y : ZMod (2 * N) → ℂ) (μ : ZMod (2 * N)) :
    zFourier N (fun ν ↦ x ν - y ν) μ = zFourier N x μ - zFourier N y μ := by
  unfold zFourier
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

/-- **Uniqueness**: under `SepProperty N`, two families with the `S`-law and the same class sums
`c*(D)` have the same components. -/
theorem CompData.comp_eq_of_cStar_eq (hsep : SepProperty N) {F F' : CompData N} (hS : F.SLaw k)
    (hS' : F'.SLaw k) (h : ∀ D, cStar N F.jc D = cStar N F'.jc D) {σ : ℂ} (hσ : 0 < σ.im)
    (μ : ZMod (2 * N)) : F.comp μ σ = F'.comp μ σ := by
  have := eq_zero_of_classSum_of_fourier (G := fun μ σ ↦ F.comp μ σ - F'.comp μ σ) hsep
    (fun μ ↦ by funext σ; rw [F.comp_neg, F'.comp_neg])
    (c := sFactorLevel N k) (fun _ hσ ↦ sFactorLevel_ne_zero hσ)
    (fun σ hσ μ ↦ by
      show F.comp μ (-1 / σ) - F'.comp μ (-1 / σ) =
        sFactorLevel N k σ * zFourier N (fun ν ↦ F.comp ν σ - F'.comp ν σ) μ
      rw [hS σ hσ μ, hS' σ hσ μ, zFourier_sub]
      unfold zFourier
      ring)
    (fun σ hσ μ₀ ↦ by
      rw [sqClassSum_sub, sub_eq_zero]
      refine (F.hasSum_sqClassSum_comp hσ μ₀).unique ?_
      have h' := F'.hasSum_sqClassSum_comp hσ μ₀
      simp_rw [CompData.sqClassSum_b, ← h] at h' ⊢
      exact h')
    hσ μ
  exact sub_eq_zero.mp this

/-- **`φ ↦ h` is injective on all of `J^cusp_{k,N}`** whenever `SepProperty N` holds. -/
theorem toFun_eq_of_cStar_eq_of_sep (hsep : SepProperty N) (hk : Even k) (φ φ' : JacobiForm k N)
    {c c' : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ'.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0)
    (hcusp' : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c' n r = 0)
    (h : ∀ D : ℤ, cStar N c D = cStar N c' D) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = φ'.toFun τ z := by
  set F := CompData.ofJacobi φ hc hcusp hk
  set F' := CompData.ofJacobi φ' hc' hcusp' hk
  have hF : F.jc = c := funext fun n ↦ funext fun r ↦ CompData.jc_ofJacobi φ hc hcusp hk n r
  have hF' : F'.jc = c' := funext fun n ↦ funext fun r ↦ CompData.jc_ofJacobi φ' hc' hcusp' hk n r
  rw [← CompData.jacobiFun_ofJacobi φ hc hcusp hk hτ, ← CompData.jacobiFun_ofJacobi φ' hc' hcusp' hk hτ]
  unfold CompData.jacobiFun
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [CompData.comp_eq_of_cStar_eq hsep (CompData.sLaw_ofJacobi φ hc hcusp hk)
    (CompData.sLaw_ofJacobi φ' hc' hcusp' hk) (by rw [hF, hF']; exact h) hτ μ]

end TauTrack.Siegel.PlusSpace
