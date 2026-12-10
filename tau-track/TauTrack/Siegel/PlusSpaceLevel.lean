module

public import TauTrack.Siegel.PlusSpaceConverse
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Index `N` to level `4N`: the weight `k − ½` law on `Γ₀(4N)`

Stage 4 of an unpublished working note P2: stage 1 (`PlusSpace.lean`) for a Jacobi form of any index
`N ≥ 1`.

For `φ ∈ J_{k,N}` the value at the `2N`-torsion point `jτ′/2N` of `τ′ = 4Nτ`, corrected by `q^{j²}`,
is `T_j(τ) = q^{j²} φ(4Nτ, 2jτ)` (`torsionTerm`). It depends only on `j mod 2N`
(`torsionTerm_add`), and `γ = (a b; c d) ∈ Γ₀(4N)` sends it to `(cτ + d)^k T_{ja}(τ)`
(`torsionTerm_modular`). Since `a` is a unit mod `2N`, the sum
`P_N(τ) = Σ_{j mod 2N} T_j(τ)` has weight `k` on `Γ₀(4N)` with trivial character (`plusPN_modular`).
For `N = 1` it is stage 1's `φ(4τ, 0) + q·φ(4τ, 2τ)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

variable {k : ℤ}

/-- **The elliptic law on coefficients, index `m`**: `c(n + rl + ml², r + 2ml) = c(n, r)`. -/
theorem coef_shift_index {m : ℤ} (φ : JacobiForm k m) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r l : ℤ) : c (n + r * l + m * l ^ 2) (r + 2 * m * l) = c n r := by
  let c' : ℤ → ℤ → ℂ := fun n' r' ↦ c (n' - r' * l + m * l ^ 2) (r' - 2 * m * l)
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun nr ↦ (nr.1 + nr.2 * l + m * l ^ 2, nr.2 + 2 * m * l)
      invFun := fun nr ↦ (nr.1 - nr.2 * l + m * l ^ 2, nr.2 - 2 * m * l)
      left_inv := fun nr ↦ by ext <;> simp; ring
      right_inv := fun nr ↦ by ext <;> simp; ring }
  have hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z) := by
    intro τ hτ z
    have h1 := (hc τ hτ (z + l * τ)).mul_left
      (cexp (2 * π * I * (m : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z)))
    have hel := φ.elliptic l 0 τ z
    simp only [Int.cast_zero, add_zero] at hel
    have hval : cexp (2 * π * I * (m : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z)) * φ.toFun τ (z + l * τ) =
        φ.toFun τ z := by
      rw [hel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hval] at h1
    rw [← σ.hasSum_iff]
    convert h1 using 1
    funext nr
    simp only [Function.comp_apply, c', σ, Equiv.coe_fn_mk]
    have e1 : nr.1 + nr.2 * l + m * l ^ 2 - (nr.2 + 2 * m * l) * l + m * l ^ 2 = nr.1 := by ring
    have e2 : nr.2 + 2 * m * l - 2 * m * l = nr.2 := by ring
    rw [e1, e2, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h := coef_eq_of_hasSum_two hc' hc (n + r * l + m * l ^ 2) (r + 2 * m * l)
  rw [← h]
  simp only [c']
  congr 1 <;> ring

variable (N : ℕ)

/-- `T_j(τ) = q^{j²} φ(4Nτ, 2jτ)`: `φ` at the `2N`-torsion point `jτ′/2N` of `τ′ = 4Nτ`. -/
noncomputable def torsionTerm (φ : JacobiForm k N) (j : ℤ) (τ : ℂ) : ℂ :=
  cexp (2 * π * I * ((j : ℂ) ^ 2 * τ)) * φ.toFun (4 * N * τ) (2 * j * τ)

/-- `T_j` depends only on `j mod 2N`. -/
theorem torsionTerm_add (φ : JacobiForm k N) (j t : ℤ) (τ : ℂ) :
    torsionTerm N φ (j + 2 * N * t) τ = torsionTerm N φ j τ := by
  unfold torsionTerm
  have hz : 2 * ((j + 2 * N * t : ℤ) : ℂ) * τ = 2 * j * τ + t * (4 * N * τ) + ((0 : ℤ) : ℂ) := by
    push_cast; ring
  rw [hz, φ.elliptic, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem torsionTerm_congr (φ : JacobiForm k N) {j j' : ℤ} (h : j ≡ j' [ZMOD (2 * N)]) (τ : ℂ) :
    torsionTerm N φ j τ = torsionTerm N φ j' τ := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.mp h.symm)
  rw [show j' = j + 2 * N * (-t) by linarith, torsionTerm_add]

/-- **`γ ∈ Γ₀(4N)` moves `T_j` to `T_{ja}`**: `T_j(γτ) = (cτ + d)^k T_{ja}(τ)`. -/
theorem torsionTerm_modular [NeZero N] (φ : JacobiForm k N) {a b c d : ℤ} (h : a * d - b * c = 1)
    (hc : 4 * (N : ℤ) ∣ c) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    torsionTerm N φ j ((a * τ + b) / (c * τ + d)) =
      ((c : ℂ) * τ + d) ^ k * torsionTerm N φ (j * a) τ := by
  obtain ⟨c', rfl⟩ := hc
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hD := den_ne_zero' h hτ
  have h' : a * d - 4 * N * b * c' = 1 := by linear_combination h
  have hτ' : 0 < (4 * (N : ℂ) * τ).im := by
    have : (4 * (N : ℂ) * τ).im = 4 * N * τ.im := by simp
    rw [this]; positivity
  have hh : (a : ℂ) * d - 4 * N * b * c' = 1 := by exact_mod_cast h'
  set D : ℂ := ((4 * N * c' : ℤ) : ℂ) * τ + d with hDdef
  have hden : (c' : ℂ) * (4 * N * τ) + d = D := by rw [hDdef]; push_cast; ring
  have e4 : 4 * (N : ℂ) * ((a * τ + b) / D) =
      ((a : ℂ) * (4 * N * τ) + ((4 * N * b : ℤ) : ℂ)) / ((c' : ℂ) * (4 * N * τ) + d) := by
    rw [hden, mul_div_assoc']
    congr 1
    push_cast
    ring
  have e2 : 2 * (j : ℂ) * ((a * τ + b) / D) =
      (2 * j * (a * τ + b)) / ((c' : ℂ) * (4 * N * τ) + d) := by
    rw [hden, mul_div_assoc]
  have t3 : φ.toFun (4 * N * τ) (2 * j * (a * τ + b)) =
      φ.toFun (4 * N * τ) (2 * ((j * a : ℤ) : ℂ) * τ) := by
    have hz : 2 * (j : ℂ) * (a * τ + b) =
        2 * ((j * a : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ) * (4 * N * τ) + ((2 * j * b : ℤ) : ℂ) := by
      push_cast; ring
    rw [hz, φ.elliptic]
    simp
  have t2 := φ.modular a (4 * N * b) c' d h' (4 * N * τ) hτ' (2 * j * (a * τ + b))
  rw [← e4, ← e2, t3, hden] at t2
  have hsum : (j : ℂ) ^ 2 * ((a * τ + b) / D) + (N : ℂ) * ((c' : ℂ) * (2 * j * (a * τ + b)) ^ 2 / D) =
      ((j * a : ℤ) : ℂ) ^ 2 * τ + ((j ^ 2 * a * b : ℤ) : ℂ) := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD, hDdef]
    push_cast
    linear_combination (-(j : ℂ) ^ 2 * (a * τ + b)) * hh
  have key : cexp (2 * π * I * ((j : ℂ) ^ 2 * ((a * τ + b) / D))) *
      cexp (2 * π * I * ((N : ℤ) : ℂ) * ((c' : ℂ) * (2 * j * (a * τ + b)) ^ 2 / D)) =
      cexp (2 * π * I * (((j * a : ℤ) : ℂ) ^ 2 * τ)) := by
    rw [← Complex.exp_add, show 2 * π * I * ((j : ℂ) ^ 2 * ((a * τ + b) / D)) +
        2 * π * I * ((N : ℤ) : ℂ) * ((c' : ℂ) * (2 * j * (a * τ + b)) ^ 2 / D) =
        2 * π * I * (((j * a : ℤ) : ℂ) ^ 2 * τ) + ((j ^ 2 * a * b : ℤ) : ℂ) * (2 * π * I) by
      push_cast at hsum ⊢; linear_combination (2 * π * I) * hsum,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold torsionTerm
  rw [t2, ← key]
  ring

/-- `P_N(τ) = Σ_{j mod 2N} q^{j²} φ(4Nτ, 2jτ)`. -/
noncomputable def plusPN [NeZero N] (φ : JacobiForm k N) (τ : ℂ) : ℂ :=
  ∑ x : ZMod (2 * N), torsionTerm N φ (x.val : ℤ) τ

theorem two_mul_natCast_zmod : (2 * (N : ZMod (2 * N))) = 0 := by
  exact_mod_cast ZMod.natCast_self (2 * N)

/-- **`P_N` has weight `k` on `Γ₀(4N)`**, with trivial character, from the modular and elliptic laws
of `φ` alone. -/
theorem plusPN_modular [NeZero N] (φ : JacobiForm k N) {a b c d : ℤ} (h : a * d - b * c = 1)
    (hc : 4 * (N : ℤ) ∣ c) {τ : ℂ} (hτ : 0 < τ.im) :
    plusPN N φ ((a * τ + b) / (c * τ + d)) = ((c : ℂ) * τ + d) ^ k * plusPN N φ τ := by
  have hs : ∑ x : ZMod (2 * N), torsionTerm N φ ((x.val : ℤ) * a) τ =
      ∑ x : ZMod (2 * N), torsionTerm N φ (x.val : ℤ) τ := by
    obtain ⟨c', rfl⟩ := hc
    have hu : (a : ZMod (2 * N)) * d = 1 := by
      have e : a * d = 1 + 2 * N * (2 * b * c') := by linear_combination h
      rw [← Int.cast_mul, e]
      push_cast
      rw [two_mul_natCast_zmod]
      ring
    let u : (ZMod (2 * N))ˣ := ⟨a, d, hu, (mul_comm _ _).trans hu⟩
    have hcongr : ∀ x : ZMod (2 * N), torsionTerm N φ ((x.val : ℤ) * a) τ =
        torsionTerm N φ (((x * u).val : ℕ) : ℤ) τ := by
      intro x
      apply torsionTerm_congr
      rw [show (2 * (N : ℤ)) = ((2 * N : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp [u]
    simp_rw [hcongr]
    exact Equiv.sum_comp (u.mulRight) (fun y ↦ torsionTerm N φ (y.val : ℤ) τ)
  unfold plusPN
  simp_rw [torsionTerm_modular N φ h hc _ hτ]
  rw [← Finset.mul_sum, hs]

/-! ## The theta decomposition: `h·θ = P_N` -/

theorem exists_eq_val_add [NeZero N] (x : ZMod (2 * N)) {r : ℤ} (h : (r : ZMod (2 * N)) = x) :
    ∃ l : ℤ, r = x.val + 2 * N * l := by
  have h' : ((x.val : ℤ) : ZMod (2 * N)) = (r : ZMod (2 * N)) := by rw [h]; simp
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'
  exact ⟨l, by push_cast at hl; linarith⟩

/-- `c*(D) = Σ_{μ mod 2N, μ² ≡ −D (4N)} c((D + μ²)/4N, μ)`: the coefficient of `q^D` in
`h(τ) = Σ_μ h_μ(4Nτ)`. -/
noncomputable def cStar [NeZero N] (c : ℤ → ℤ → ℂ) (D : ℤ) : ℂ :=
  ∑ μ : ZMod (2 * N), if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
    c ((D + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0

/-- The term of `h·θ` at `((D, s), μ)`: `c((D + μ²)/4N, μ) q^{D + s²}` when `μ² ≡ −D (4N)`. -/
noncomputable def starTerm (c : ℤ → ℤ → ℂ) (τ : ℂ) (p : (ℤ × ℤ) × ZMod (2 * N)) : ℂ :=
  (if (p.1.1 + (p.2.val : ℤ) ^ 2) % (4 * N) = 0 then
    c ((p.1.1 + (p.2.val : ℤ) ^ 2) / (4 * N)) p.2.val else 0) *
    cexp (2 * π * I * (((p.1.1 + p.1.2 ^ 2 : ℤ) : ℂ) * τ))

/-- For fixed `j`: `(n, r) ↦ ((4Nn − r², r + j), r mod 2N)`. -/
def torsionIdx (j : ℤ) (nr : ℤ × ℤ) : (ℤ × ℤ) × ZMod (2 * N) :=
  ((4 * N * nr.1 - nr.2 ^ 2, nr.2 + j), (nr.2 : ZMod (2 * N)))

theorem torsionIdx_injective [NeZero N] (j : ℤ) : Function.Injective (torsionIdx N j) := by
  rintro ⟨n, r⟩ ⟨n', r'⟩ h
  simp only [torsionIdx, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  have hr : r = r' := by linarith
  subst hr
  have hN : (4 * N : ℤ) ≠ 0 := by
    have := NeZero.ne N; positivity
  have : (4 * N : ℤ) * n = 4 * N * n' := by linarith
  exact Prod.ext (mul_left_cancel₀ hN this) rfl

/-- **The plus condition at level `4N`**: `c*(D) = 0` unless `−D` is a square mod `4N`. -/
theorem cStar_eq_zero [NeZero N] (c : ℤ → ℤ → ℂ) {D : ℤ}
    (hD : ∀ μ : ZMod (2 * N), (D + (μ.val : ℤ) ^ 2) % (4 * N) ≠ 0) : cStar N c D = 0 :=
  Finset.sum_eq_zero fun μ _ ↦ by simp only [hD μ, ↓reduceIte]

theorem differentiableAt_torsionTerm (φ : JacobiForm k N) (j : ℤ) {τ : ℂ}
    (hτ : 0 < (4 * (N : ℂ) * τ).im) : DifferentiableAt ℂ (torsionTerm N φ j) τ := by
  have hJ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ φ.toFun p.1 p.2)
      (4 * (N : ℂ) * τ, 2 * (j : ℂ) * τ) := φ.holo _ hτ
  have hmap : DifferentiableAt ℂ (fun w : ℂ ↦ ((4 * (N : ℂ) * w, 2 * (j : ℂ) * w) : ℂ × ℂ)) τ := by
    fun_prop
  have h3 := hJ.comp τ hmap
  have hE : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * ((j : ℂ) ^ 2 * w))) τ := by
    fun_prop
  exact hE.mul h3

theorem differentiableAt_plusPN [NeZero N] (φ : JacobiForm k N) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (plusPN N φ) τ := by
  have h4 : 0 < (4 * (N : ℂ) * τ).im := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have : (4 * (N : ℂ) * τ).im = 4 * N * τ.im := by simp
    rw [this]; positivity
  have e : plusPN N φ = ∑ x : ZMod (2 * N), torsionTerm N φ (x.val : ℤ) := by
    funext w
    simp only [plusPN, Finset.sum_apply]
  rw [e]
  exact DifferentiableAt.sum fun x _ ↦ differentiableAt_torsionTerm N φ _ h4

section Expansion

variable [NeZero N] (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
  (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (φ.toFun τ z))
include hc

/-- The slice `s − μ ≡ j (mod 2N)` of `h·θ` is `T_j`. -/
theorem hasSum_starTerm_slice (x : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun p : (ℤ × ℤ) × ZMod (2 * N) ↦
      if ((p.1.2 : ZMod (2 * N)) - p.2 = x) then starTerm N c τ p else 0)
      (torsionTerm N φ (x.val : ℤ) τ) := by
  have hN : (4 * N : ℤ) ≠ 0 := by
    have := NeZero.ne N; positivity
  have hτ' : 0 < (4 * (N : ℂ) * τ).im := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have : (4 * (N : ℂ) * τ).im = 4 * N * τ.im := by simp
    rw [this]; positivity
  set j : ℤ := (x.val : ℤ) with hj
  have h1 := (hc (4 * N * τ) hτ' (2 * j * τ)).mul_left (cexp (2 * π * I * ((j : ℂ) ^ 2 * τ)))
  refine ((torsionIdx_injective N j).hasSum_iff ?_).mp ?_
  · intro p hp
    split_ifs with hx
    swap
    · rfl
    unfold starTerm
    split_ifs with hdiv
    swap
    · rw [zero_mul]
    exfalso
    apply hp
    obtain ⟨⟨D, s⟩, μ⟩ := p
    simp only at hx hdiv
    have hrμ : ((s - j : ℤ) : ZMod (2 * N)) = μ := by
      rw [hj]; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hx
    obtain ⟨l, hl⟩ := exists_eq_val_add N μ hrμ
    have hdvd : (4 * N : ℤ) ∣ D + (s - j) ^ 2 := by
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hdiv
      exact ⟨t + μ.val * l + N * l ^ 2, by rw [hl]; linear_combination ht⟩
    refine ⟨((D + (s - j) ^ 2) / (4 * N), s - j), ?_⟩
    simp only [torsionIdx, Int.mul_ediv_cancel' hdvd, hrμ]
    congr 2 <;> ring
  · have hT : torsionTerm N φ j τ =
        cexp (2 * π * I * ((j : ℂ) ^ 2 * τ)) * φ.toFun (4 * N * τ) (2 * j * τ) := rfl
    rw [hT]
    convert h1 using 1
    funext ⟨n, r⟩
    simp only [Function.comp_apply, torsionIdx]
    have hx' : ((r + j : ℤ) : ZMod (2 * N)) - (r : ZMod (2 * N)) = x := by
      rw [hj]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    simp only [hx', ↓reduceIte]
    unfold starTerm
    simp only
    generalize hv : (((r : ZMod (2 * N)).val : ℕ) : ℤ) = v
    obtain ⟨l, hl⟩ := exists_eq_val_add N (r : ZMod (2 * N)) rfl
    rw [hv] at hl
    have e : 4 * N * n - r ^ 2 + v ^ 2 = 4 * N * (n - v * l - N * l ^ 2) := by rw [hl]; ring
    simp only [e, Int.mul_emod_right, ↓reduceIte]
    rw [Int.mul_ediv_cancel_left _ hN]
    have hcoef : c (n - v * l - N * l ^ 2) v = c n r := by
      rw [← coef_shift_index φ hc (n - v * l - N * l ^ 2) v l]
      congr 1
      · ring
      · rw [hl]
    rw [hcoef, mul_left_comm (cexp _) (c n r), ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **`h·θ` as a series over `((D, s), μ)` sums to `P_N`.** -/
theorem hasSum_starTerm {τ : ℂ} (hτ : 0 < τ.im) : HasSum (starTerm N c τ) (plusPN N φ τ) := by
  have h := hasSum_sum (s := Finset.univ) (fun x _ ↦ hasSum_starTerm_slice N φ hc x hτ)
  show HasSum _ (∑ x : ZMod (2 * N), torsionTerm N φ (x.val : ℤ) τ)
  convert h using 1
  funext p
  rw [Finset.sum_ite_eq]
  simp

/-- **The theta decomposition in series form**: `Σ_{(D, s)} c*(D) q^{D + s²} = P_N(τ)`. -/
theorem hasSum_cStar_term {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun Ds : ℤ × ℤ ↦ cStar N c Ds.1 * cexp (2 * π * I * (((Ds.1 + Ds.2 ^ 2 : ℤ) : ℂ) * τ)))
      (plusPN N φ τ) := by
  refine (hasSum_starTerm N φ hc hτ).prod_fiberwise (fun Ds ↦ ?_)
  convert hasSum_fintype (fun μ : ZMod (2 * N) ↦ starTerm N c τ (Ds, μ)) using 1
  unfold cStar starTerm
  rw [Finset.sum_mul]

/-- The `s = 0` slice: `D ↦ c*(D) q^D` is absolutely summable. -/
theorem summable_norm_cStar {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun D : ℤ ↦ ‖cStar N c D * cexp (2 * π * I * (D * τ))‖ := by
  have hn := summable_norm_iff.mpr (hasSum_cStar_term N φ hc hτ).summable
  have := hn.comp_injective (i := fun D : ℤ ↦ (D, (0 : ℤ))) (fun a b h ↦ by simpa using h)
  refine this.congr fun D ↦ ?_
  simp

/-- **`h(τ)θ(τ) = P_N(τ)`**, with `h = Σ c*(D) q^D` and `θ(τ) = Σ q^{s²}`. -/
theorem qser_cStar_mul_theta {τ : ℂ} (hτ : 0 < τ.im) :
    qser (cStar N c) τ * jacobiTheta (2 * τ) = plusPN N φ τ := by
  have hsN := summable_norm_cStar N φ hc hτ
  have hh : HasSum (fun D : ℤ ↦ cStar N c D * cexp (2 * π * I * (D * τ))) (qser (cStar N c) τ) :=
    (summable_norm_iff (E := ℂ)
      (f := fun D : ℤ ↦ cStar N c D * cexp (2 * π * I * (D * τ)))).mp hsN |>.hasSum
  have hθN := summable_norm_theta hτ
  have hθ : HasSum (fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))) (jacobiTheta (2 * τ)) :=
    (summable_norm_iff (E := ℂ)
      (f := fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ)))).mp hθN |>.hasSum
  have hS : Summable fun x : ℤ × ℤ ↦ (cStar N c x.1 * cexp (2 * π * I * (x.1 * τ))) *
      cexp (π * I * (x.2 : ℂ) ^ 2 * (2 * τ)) :=
    summable_mul_of_summable_norm (R := ℂ)
      (f := fun D : ℤ ↦ cStar N c D * cexp (2 * π * I * (D * τ)))
      (g := fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))) hsN hθN
  have hprod := HasSum.mul (f := fun D : ℤ ↦ cStar N c D * cexp (2 * π * I * (D * τ)))
    (g := fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))) hh hθ hS
  have heq : (fun x : ℤ × ℤ ↦ cStar N c x.1 * cexp (2 * π * I * (x.1 * τ)) *
      cexp (π * I * (x.2 : ℂ) ^ 2 * (2 * τ))) =
      fun Ds : ℤ × ℤ ↦ cStar N c Ds.1 * cexp (2 * π * I * (((Ds.1 + Ds.2 ^ 2 : ℤ) : ℂ) * τ)) := by
    funext ⟨D, s⟩
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq] at hprod
  exact hprod.unique (hasSum_cStar_term N φ hc hτ)

/-- **`h` is holomorphic on `ℍ`**: `h = P_N/θ`. -/
theorem differentiableOn_qser_cStar : DifferentiableOn ℂ (qser (cStar N c)) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ : 0 < τ.im := hτ
  have hU : {τ : ℂ | 0 < τ.im} ∈ nhds τ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ
  have h2 : 0 < (2 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hτ
  have hθ0 : jacobiTheta (2 * τ) ≠ 0 := TauCeti.jacobiTheta_two_mul_ne_zero ⟨τ, hτ⟩
  have hT : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta (2 * w)) τ :=
    (differentiableAt_jacobiTheta h2).comp τ (by fun_prop)
  refine (((differentiableAt_plusPN N φ hτ).div hT hθ0).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hU] with w hw
  have hθw : jacobiTheta (2 * w) ≠ 0 := TauCeti.jacobiTheta_two_mul_ne_zero ⟨w, hw⟩
  rw [Pi.div_apply, ← qser_cStar_mul_theta N φ hc hw, mul_div_cancel_right₀ _ hθw]

/-- **`h` has weight `k − ½` on `Γ₀(4N)` with the theta multiplier**: for even `k`, every
`γ ∈ Γ₀(4N)` and `z ∈ ℍ`, `h(γz) = j(γ, z)^{2k−1} h(z)`. -/
theorem qser_cStar_smul (hk : Even k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) (z : ℍ) :
    qser (cStar N c) ((γ • z : ℍ) : ℂ) = thetaAutomorphy γ z ^ (2 * k - 1) * qser (cStar N c) z := by
  have h4N : ((4 * N : ℕ) : ℤ) ∣ γ 1 0 := mem_Gamma0_iff_dvd.mp hγ
  have h4N' : 4 * (N : ℤ) ∣ γ 1 0 := by exact_mod_cast h4N
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr (dvd_trans ⟨N, by push_cast; ring⟩ h4N')
  have hj0 : thetaAutomorphy γ z ≠ 0 := thetaAutomorphy_ne_zero γ z
  have hθ0 : jacobiTheta (2 * (z : ℂ)) ≠ 0 := jacobiTheta_two_mul_ne_zero z
  have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
  have hj4 : thetaAutomorphy γ z ^ 4 = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 2 := by
    calc thetaAutomorphy γ z ^ 4 = (thetaAutomorphy γ z ^ 2) ^ 2 := by ring
      _ = _ := by rw [thetaAutomorphy_sq_eq_kroneckerSym_mul hγ4 z, mul_pow, hκ, one_mul]
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have hcoe : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]
  obtain ⟨m, rfl⟩ := hk
  have hDk : ((γ 1 0 : ℂ) * z + γ 1 1) ^ (m + m) = thetaAutomorphy γ z ^ (2 * (m + m)) := by
    rw [show m + m = 2 * m by ring, zpow_mul, show 2 * (2 * m) = 4 * m by ring, zpow_mul,
      zpow_ofNat, zpow_ofNat, hj4]
  have hP : plusPN N φ ((γ • z : ℍ) : ℂ) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ (m + m) * plusPN N φ z := by
    rw [hcoe]
    exact plusPN_modular N φ hdet h4N' z.im_pos
  have e1 := qser_cStar_mul_theta N φ hc (γ • z).im_pos
  have e2 := qser_cStar_mul_theta N φ hc z.im_pos
  rw [jacobiTheta_two_mul_smul, hP, ← e2, hDk] at e1
  have hsplit : thetaAutomorphy γ z ^ (2 * (m + m)) =
      thetaAutomorphy γ z ^ (2 * (m + m) - 1) * thetaAutomorphy γ z := by
    rw [← zpow_add_one₀ hj0, sub_add_cancel]
  apply mul_right_cancel₀ (mul_ne_zero hj0 hθ0)
  rw [e1, hsplit]
  ring

end Expansion

/-- **Every Fourier–Jacobi coefficient of a Siegel form gives a form of half-integral weight**: for
`F` of even weight `k` and degree two and every `N ≥ 1`, the `h` of `φ_N` has weight `k − ½` on
`Γ₀(4N)` with the theta multiplier. -/
theorem qser_cStar_fourierJacobi_smul (F : SiegelModularForm (Fin 2) k) (hk : Even k) [NeZero N]
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) (z : ℍ) :
    qser (cStar N fun n r ↦ F.coeff (fjMatrix N n r)) ((γ • z : ℍ) : ℂ) =
      thetaAutomorphy γ z ^ (2 * k - 1) * qser (cStar N fun n r ↦ F.coeff (fjMatrix N n r)) z :=
  qser_cStar_smul N (F.fourierJacobi N) (c := fun n r ↦ F.coeff (fjMatrix N n r))
    (fun _ hτ z ↦ by exact hasSum_fjCoeff F N hτ z) hk hγ z

end TauTrack.Siegel.PlusSpace
