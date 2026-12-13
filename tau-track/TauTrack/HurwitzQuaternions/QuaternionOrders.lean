module

public import TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic
public import TauTrack.GrossZagier.Embeddings
public import Mathlib.Tactic

/-!
# Definite quaternion algebras over `ℚ`: Euclid, centralisers, Skolem–Noether (S73 route B)

For `B = ℍ[ℚ, c₁, 0, c₃]` with `c₁, c₃ < 0` (lane D's convention; `nrd` is lane D's reduced norm
`GrossZagier.nrd`):

* `nrd_mul`, `nrd_nonneg`, `nrd_eq_zero_iff`; `mkUnit`: a quaternion of nonzero norm is a unit,
  with inverse `nrd(q)⁻¹·q̄`.
* **`classNumberOne_of_euclid`**: an order with integral norms in which every `q ∈ B` has some
  `h ∈ 𝒪` with `nrd(q − h) < 1` has class number one (`OptimalEmbeddingsPic.ClassNumberOne`): a
  nonzero element of least norm generates any left ideal. This is Hurwitz's argument (1896).
* **`centraliser_of_sq`**: if `t² = d ∈ ℚ` with `d < 0`, then every `b` commuting with `t` lies in
  `ℚ + ℚt`.
* **`exists_intertwiner`** (Skolem–Noether, by hand): if `x² = y² = d < 0`, then `εx = yε` for a
  unit `ε`; take `ε = −d − yx`, or a commutator `xv − vx` when that vanishes.
-/

@[expose] public section

open Quaternion Submodule

namespace TauTrack.HurwitzQuaternions.QuaternionOrders

open TauTrack.GrossZagier TauTrack.HurwitzQuaternions.OptimalEmbeddingsPic

variable {c₁ c₃ : ℚ}

/-! ## The reduced norm -/

theorem star_mul_eq_nrd (q : ℍ[ℚ, c₁, 0, c₃]) :
    star q * q = ((nrd q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  ext <;> simp <;> (try unfold nrd) <;> ring

theorem nrd_mul (a b : ℍ[ℚ, c₁, 0, c₃]) : nrd (a * b) = nrd a * nrd b := by
  unfold nrd
  simp
  ring

@[simp] theorem nrd_one : nrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
  simp [nrd]

@[simp] theorem nrd_zero : nrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 := by
  simp [nrd]

theorem nrd_coe (r : ℚ) : nrd ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = r ^ 2 := by
  simp [nrd]

theorem nrd_nonneg (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (q : ℍ[ℚ, c₁, 0, c₃]) : 0 ≤ nrd q := by
  unfold nrd
  have h1 : 0 ≤ -c₁ * q.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ -c₃ * q.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ c₁ * c₃ * q.imK ^ 2 := mul_nonneg (mul_pos_of_neg_of_neg hc₁ hc₃).le (sq_nonneg _)
  nlinarith [sq_nonneg q.re]

theorem nrd_eq_zero_iff (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℍ[ℚ, c₁, 0, c₃]} :
    nrd q = 0 ↔ q = 0 := by
  constructor
  · intro h
    unfold nrd at h
    have h1 : 0 ≤ -c₁ * q.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ -c₃ * q.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ c₁ * c₃ * q.imK ^ 2 :=
      mul_nonneg (mul_pos_of_neg_of_neg hc₁ hc₃).le (sq_nonneg _)
    have h0 : q.re ^ 2 = 0 := by nlinarith [sq_nonneg q.re]
    have hI : -c₁ * q.imI ^ 2 = 0 := by nlinarith [sq_nonneg q.re]
    have hJ : -c₃ * q.imJ ^ 2 = 0 := by nlinarith [sq_nonneg q.re]
    have hK : c₁ * c₃ * q.imK ^ 2 = 0 := by nlinarith [sq_nonneg q.re]
    have hc₁' : -c₁ ≠ 0 := by linarith
    have hc₃' : -c₃ ≠ 0 := by linarith
    have hc₁₃ : c₁ * c₃ ≠ 0 := (mul_pos_of_neg_of_neg hc₁ hc₃).ne'
    ext
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp hI).resolve_left hc₁')
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp hJ).resolve_left hc₃')
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp hK).resolve_left hc₁₃)
  · rintro rfl
    exact nrd_zero

/-- A quaternion of nonzero norm, as a unit: `q⁻¹ = nrd(q)⁻¹·q̄`. -/
noncomputable def mkUnit (q : ℍ[ℚ, c₁, 0, c₃]) (h : nrd q ≠ 0) : ℍ[ℚ, c₁, 0, c₃]ˣ where
  val := q
  inv := (nrd q)⁻¹ • star q
  val_inv := by
    rw [mul_smul_comm, mul_star_eq_nrd]
    ext <;> simp [h]
  inv_val := by
    rw [smul_mul_assoc, star_mul_eq_nrd]
    ext <;> simp [h]

@[simp] theorem coe_mkUnit (q : ℍ[ℚ, c₁, 0, c₃]) (h : nrd q ≠ 0) :
    (mkUnit q h : ℍ[ℚ, c₁, 0, c₃]) = q := rfl

theorem nrd_ne_zero_of_unit (u : ℍ[ℚ, c₁, 0, c₃]ˣ) : nrd (u : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
  have h := congrArg nrd u.mul_inv
  rw [nrd_mul, nrd_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-! ## Euclid implies class number one -/

/-- **Hurwitz's argument**: an order with integral norms that is Euclidean for `nrd` has class
number one. -/
theorem classNumberOne_of_euclid (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (𝒪 : Subalgebra ℤ ℍ[ℚ, c₁, 0, c₃])
    (hint : ∀ x ∈ 𝒪, ∃ n : ℕ, nrd x = n)
    (heuc : ∀ q : ℍ[ℚ, c₁, 0, c₃], ∃ h ∈ 𝒪, nrd (q - h) < 1) : ClassNumberOne 𝒪 := by
  classical
  intro I hI hne c hc
  set cv : ℍ[ℚ, c₁, 0, c₃] := (c : ℍ[ℚ, c₁, 0, c₃]) with hcv
  have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ nrd (x * cv) = n := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨n, hn⟩ := hint _ (hc x hx)
    exact ⟨n, x, hx, hx0, hn⟩
  obtain ⟨α, hαI, hα0, hαn⟩ := Nat.find_spec hex
  have hmin : ∀ y ∈ I, y ≠ 0 → ((Nat.find hex : ℕ) : ℚ) ≤ nrd (y * cv) := by
    intro y hy hy0
    obtain ⟨m, hm⟩ := hint _ (hc y hy)
    rw [hm]
    exact_mod_cast Nat.find_min' hex ⟨y, hy, hy0, hm⟩
  have hnα : nrd α ≠ 0 := fun h => hα0 ((nrd_eq_zero_iff hc₁ hc₃).mp h)
  have hpos : 0 < nrd (α * cv) := by
    rw [nrd_mul]
    exact mul_pos ((nrd_nonneg hc₁ hc₃ α).lt_of_ne' hnα)
      ((nrd_nonneg hc₁ hc₃ _).lt_of_ne' (nrd_ne_zero_of_unit c))
  set u := mkUnit α hnα with hu
  refine ⟨u, le_antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨h, hh, hlt⟩ := heuc (y * ↑u⁻¹)
    have hzI : y - h * α ∈ I := I.sub_mem hy (hI (Submodule.mul_mem_mul hh hαI))
    have hz : (y - h * α) * cv = (y * ↑u⁻¹ - h) * (α * cv) := by
      have hui : (↑u⁻¹ : ℍ[ℚ, c₁, 0, c₃]) * α = 1 := u.inv_mul
      calc (y - h * α) * cv = y * (↑u⁻¹ * α) * cv - h * α * cv := by rw [hui, mul_one, sub_mul]
        _ = (y * ↑u⁻¹ - h) * (α * cv) := by simp only [sub_mul, mul_assoc]
    have hz0 : y - h * α = 0 := by
      by_contra hz0
      have h1 := hmin _ hzI hz0
      rw [hz, nrd_mul, ← hαn] at h1
      have h2 : nrd (y * (↑u⁻¹ : ℍ[ℚ, c₁, 0, c₃]) - h) * nrd (α * cv) < nrd (α * cv) :=
        mul_lt_of_lt_one_left hpos hlt
      linarith
    rw [mem_om_mul_span]
    exact ⟨h, hh, (sub_eq_zero.mp hz0).symm⟩
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := mem_om_mul_span.mp hx
    exact hI (Submodule.mul_mem_mul ho hαI)

/-! ## Commutators -/

theorem comm_imI (b t : ℍ[ℚ, c₁, 0, c₃]) :
    (b * t - t * b).imI = 2 * c₃ * (b.imK * t.imJ - b.imJ * t.imK) := by
  simp
  ring

theorem comm_imJ (b t : ℍ[ℚ, c₁, 0, c₃]) :
    (b * t - t * b).imJ = 2 * c₁ * (b.imI * t.imK - b.imK * t.imI) := by
  simp
  ring

theorem comm_imK (b t : ℍ[ℚ, c₁, 0, c₃]) :
    (b * t - t * b).imK = 2 * (b.imI * t.imJ - b.imJ * t.imI) := by
  simp
  ring

theorem comm_re (b t : ℍ[ℚ, c₁, 0, c₃]) : (b * t - t * b).re = 0 := by
  simp
  ring

/-- An element of square `d < 0` has zero real part and is not a scalar. -/
theorem re_eq_zero_of_sq {t : ℍ[ℚ, c₁, 0, c₃]} {d : ℚ}
    (hd : d < 0) (ht : t * t = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃])) : t.re = 0 := by
  by_contra h0
  have hI := congrArg QuaternionAlgebra.imI ht
  have hJ := congrArg QuaternionAlgebra.imJ ht
  have hK := congrArg QuaternionAlgebra.imK ht
  have hR := congrArg QuaternionAlgebra.re ht
  simp at hI hJ hK hR
  have e1 : t.imI = 0 := by
    have : t.re * t.imI = 0 := by linear_combination (1 / 2 : ℚ) * hI
    exact (mul_eq_zero.mp this).resolve_left h0
  have e2 : t.imJ = 0 := by
    have : t.re * t.imJ = 0 := by linear_combination (1 / 2 : ℚ) * hJ
    exact (mul_eq_zero.mp this).resolve_left h0
  have e3 : t.imK = 0 := by
    have : t.re * t.imK = 0 := by linear_combination (1 / 2 : ℚ) * hK
    exact (mul_eq_zero.mp this).resolve_left h0
  rw [e1, e2, e3] at hR
  nlinarith [sq_nonneg t.re]

/-- **The centraliser of `t` with `t² = d < 0` is `ℚ + ℚt`.** -/
theorem centraliser_of_sq (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {t : ℍ[ℚ, c₁, 0, c₃]} {d : ℚ}
    (hd : d < 0) (ht : t * t = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃])) {b : ℍ[ℚ, c₁, 0, c₃]}
    (hb : b * t = t * b) : ∃ r s : ℚ, b = ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • t := by
  have ht0 := re_eq_zero_of_sq hd ht
  have hz : b * t - t * b = 0 := sub_eq_zero.mpr hb
  have eI := comm_imI b t
  have eJ := comm_imJ b t
  have eK := comm_imK b t
  rw [hz] at eI eJ eK
  simp only [QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero] at eI eJ eK
  have f1 : b.imK * t.imJ = b.imJ * t.imK := by
    have : 2 * c₃ * (b.imK * t.imJ - b.imJ * t.imK) = 0 := eI.symm
    have h2 : 2 * c₃ ≠ 0 := by linarith
    linear_combination (mul_eq_zero.mp this).resolve_left h2
  have f2 : b.imI * t.imK = b.imK * t.imI := by
    have : 2 * c₁ * (b.imI * t.imK - b.imK * t.imI) = 0 := eJ.symm
    have h2 : 2 * c₁ ≠ 0 := by linarith
    linear_combination (mul_eq_zero.mp this).resolve_left h2
  have f3 : b.imI * t.imJ = b.imJ * t.imI := by linear_combination (-1 / 2 : ℚ) * eK
  have hR := congrArg QuaternionAlgebra.re ht
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_coe, ht0] at hR
  rcases ne_or_eq t.imI 0 with hx | hx
  · refine ⟨b.re, b.imI / t.imI, ?_⟩
    ext
    · simp [ht0]
    · simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_coe, QuaternionAlgebra.imI_smul,
        smul_eq_mul, zero_add]
      rw [div_mul_cancel₀ _ hx]
    · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imJ_smul,
        smul_eq_mul, zero_add]
      rw [div_mul_eq_mul_div, eq_div_iff hx]
      linear_combination -f3
    · simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_coe, QuaternionAlgebra.imK_smul,
        smul_eq_mul, zero_add]
      rw [div_mul_eq_mul_div, eq_div_iff hx]
      linear_combination -f2
  rcases ne_or_eq t.imJ 0 with hy | hy
  · refine ⟨b.re, b.imJ / t.imJ, ?_⟩
    ext
    · simp [ht0]
    · simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_coe, QuaternionAlgebra.imI_smul,
        smul_eq_mul, zero_add, hx, mul_zero]
      have h0 : b.imI * t.imJ = 0 := by rw [f3, hx, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_right hy
    · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imJ_smul,
        smul_eq_mul, zero_add]
      rw [div_mul_cancel₀ _ hy]
    · simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_coe, QuaternionAlgebra.imK_smul,
        smul_eq_mul, zero_add]
      rw [div_mul_eq_mul_div, eq_div_iff hy]
      linear_combination f1
  have hzk : t.imK ≠ 0 := by
    intro hzk
    rw [hx, hy, hzk] at hR
    simp at hR
    linarith
  refine ⟨b.re, b.imK / t.imK, ?_⟩
  ext
  · simp [ht0]
  · simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_coe, QuaternionAlgebra.imI_smul,
      smul_eq_mul, zero_add, hx, mul_zero]
    have h0 : b.imI * t.imK = 0 := by rw [f2, hx, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_right hzk
  · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imJ_smul,
      smul_eq_mul, zero_add, hy, mul_zero]
    have h0 : b.imJ * t.imK = 0 := by rw [← f1, hy, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_right hzk
  · simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_coe, QuaternionAlgebra.imK_smul,
      smul_eq_mul, zero_add]
    rw [div_mul_cancel₀ _ hzk]

/-! ## Skolem–Noether by hand -/

/-- `w = xv − vx` anticommutes with `x` when `x²` is a scalar. -/
theorem comm_anticomm (x v : ℍ[ℚ, c₁, 0, c₃]) {d : ℚ}
    (hx : x * x = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃])) :
    (x * v - v * x) * x = -(x * (x * v - v * x)) := by
  have hc : v * ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * v :=
    (Algebra.commutes' d v).symm
  calc (x * v - v * x) * x = x * v * x - v * (x * x) := by noncomm_ring
    _ = x * v * x - (x * x) * v := by rw [hx, hc]
    _ = -(x * (x * v - v * x)) := by noncomm_ring

/-- **Skolem–Noether, by hand**: two elements with the same negative square are conjugate. -/
theorem exists_intertwiner (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {x y : ℍ[ℚ, c₁, 0, c₃]} {d : ℚ}
    (hd : d < 0) (hx : x * x = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]))
    (hy : y * y = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃])) :
    ∃ ε : ℍ[ℚ, c₁, 0, c₃]ˣ, (ε : ℍ[ℚ, c₁, 0, c₃]) * x = y * ε := by
  have hdc : ∀ (r : ℚ) (v : ℍ[ℚ, c₁, 0, c₃]), v * ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
      ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * v := fun r v => (Algebra.commutes' r v).symm
  set ρ : ℍ[ℚ, c₁, 0, c₃] := (((-d : ℚ)) : ℍ[ℚ, c₁, 0, c₃]) - y * x with hρ
  have hρx : ρ * x = y * ρ := by
    have h1 : ρ * x = ((-d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * x - y * (x * x) := by
      rw [hρ]; noncomm_ring
    have h2 : y * ρ = y * ((-d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) - (y * y) * x := by
      rw [hρ]; noncomm_ring
    rw [h1, h2, hx, hy, hdc d y, hdc (-d) y]
    push_cast
    noncomm_ring
  by_cases hρ0 : ρ = 0
  · -- `yx = −d`, so `y = −x`; a commutator `w = xv − vx ≠ 0` anticommutes with `x`.
    have hyx : y = -x := by
      have h1 : y * x = ((-d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [hρ, sub_eq_zero] at hρ0; exact hρ0.symm
      have h2 : y * (x * x) = ((-d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * x := by rw [← mul_assoc, h1]
      rw [hx, hdc d] at h2
      have hd0 : (d : ℚ) ≠ 0 := hd.ne
      have h3 : ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * (y + x) = 0 := by
        rw [mul_add, h2]; push_cast; noncomm_ring
      have hdu : ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * ((d⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
        rw [← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hd0, QuaternionAlgebra.coe_one]
      have : y + x = 0 := by
        calc y + x = ((d⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * (((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * (y + x)) := by
              rw [← mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hd0,
                QuaternionAlgebra.coe_one, one_mul]
          _ = 0 := by rw [h3, mul_zero]
      exact eq_neg_of_add_eq_zero_left this
    have hx0 := re_eq_zero_of_sq hd hx
    -- choose `v ∈ {i, j}` with `xv ≠ vx`
    have hex : ∃ v : ℍ[ℚ, c₁, 0, c₃], x * v - v * x ≠ 0 := by
      by_contra hall
      have hall' : ∀ v : ℍ[ℚ, c₁, 0, c₃], x * v - v * x = 0 := fun v => by
        by_contra h
        exact hall ⟨v, h⟩
      have a1 : (-2 * c₁) * x.imK = 0 := by
        have h := comm_imJ x ⟨0, 1, 0, 0⟩
        rw [hall'] at h
        dsimp only at h
        rw [QuaternionAlgebra.imJ_zero] at h
        linear_combination -h
      have a2 : (-2 : ℚ) * x.imJ = 0 := by
        have h := comm_imK x ⟨0, 1, 0, 0⟩
        rw [hall'] at h
        dsimp only at h
        rw [QuaternionAlgebra.imK_zero] at h
        linear_combination -h
      have a3 : (2 : ℚ) * x.imI = 0 := by
        have h := comm_imK x ⟨0, 0, 1, 0⟩
        rw [hall'] at h
        dsimp only at h
        rw [QuaternionAlgebra.imK_zero] at h
        linear_combination -h
      have e1 : x.imK = 0 := (mul_eq_zero.mp a1).resolve_left (by linarith)
      have e2 : x.imJ = 0 := (mul_eq_zero.mp a2).resolve_left (by norm_num)
      have e3 : x.imI = 0 := (mul_eq_zero.mp a3).resolve_left (by norm_num)
      have hx00 : x = 0 := by ext <;> simp [hx0, e1, e2, e3]
      rw [hx00, zero_mul] at hx
      have := congrArg QuaternionAlgebra.re hx
      simp at this
      linarith
    obtain ⟨v, hv⟩ := hex
    have hnv : nrd (x * v - v * x) ≠ 0 := fun h => hv ((nrd_eq_zero_iff hc₁ hc₃).mp h)
    refine ⟨mkUnit _ hnv, ?_⟩
    rw [coe_mkUnit, comm_anticomm x v hx, hyx]
    noncomm_ring
  · have hn : nrd ρ ≠ 0 := fun h => hρ0 ((nrd_eq_zero_iff hc₁ hc₃).mp h)
    exact ⟨mkUnit ρ hn, hρx⟩

end TauTrack.HurwitzQuaternions.QuaternionOrders
