module

public import TauTrack.PsiRankinSelberg.F1Lattice
public import TauTrack.PsiRankinSelberg.Eta26Form
public import TauTrack.LatticeLadder.HalfPlaneLifts

/-!
# `f₁` as a cusp form of weight 2 on `Γ₁(144)`

S69 stage 1(d) (`docs/S69-RANKIN-SELBERG-P.md`, script `scripts/numerics/zeta12_f1_eta.py`). With
`E(z) = Σ_{n ≥ 1} χ₋₃(n) n q^{n²}` and `θ(z) = Σ_{t ∈ ℤ} q^{t²}`, the two eta-quotient identities

  `E(z) = η(3z)²η(12z)²/η(6z)`,   `θ(z) = η(2z)⁵/(η(z)²η(4z)²)`

(`eBlock`, `thBlock`) make the four products of `F1Lattice` eta quotients of weight 2 and level 144:

  `F₁ = E(z)θ(36z)`,  `F₂ = E(4z)θ(9z)`,  `F₃ = E(z)θ(4z)`,  `F₄ = E(4z)θ(z)`.

Each meets the criterion of Newman, Gordon–Hughes and Ligozat (TauCeti `etaQuotientCuspForm`):
`Σ r_δ = 4`, Newman's two congruences mod 24, and a positive order at every cusp. These are the
"admissibility" conditions met in June 2026 (`Fugue/02-threads/composition-algebra.md`,
`eta_compose.py`). The first identity is Jacobi's `P²ψ = 2A₁` (S54 `pent_sq_mul_psi`) with Gauss's
`ψ·P(x²) = 2P(x⁴)²` (S56 `psiTwo_mul_pent`); the second is Gauss's `φ` (S56 `phi_mul_pent`).

So `f₁ = F₁ + 2F₂ + ((w³ + w⁹)/2)(F₃ − F₁ + 2F₄ − 2F₂)` is a cusp form on `Γ₁(144)` whose `n`-th
coefficient is the Hecke theta coefficient `aₙ = Σ_{α primary, Nα = n} ω₁(α)ᾱ`
(`qExpansion_f1Form_coeff`), with `w = e^{2πi/24}`, `w³ + w⁹ = √−2`. The nebentypus of every `F_i`
is `χ₁₂(d) = (3/d)` (`charF_eq`, by multiplicativity of `(δ/d)` in `δ = 2^i3^j`), so
`f₁ ∈ S₂(Γ₀(144), χ₁₂)` (`f1Form_mem_cuspFormCharSpace`). From the libraries: `L(f₁, s) = Σ aₙn^{−s}`
on `Re s > 2`, `L(f₁, ·)` is entire, and Hecke's two-form functional equation at level 144 holds.
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

set_option linter.deprecated false

namespace TauTrack.PsiRankinSelberg.F1Form

open TauTrack TauTrack.EtaQuotients TauTrack.CMCurves TauTrack.LatticeCounts TauTrack.LatticeCounts.Lattice TauTrack.CMCurves.Lattice TauTrack.LatticeLadder TauTrack.PsiRankinSelberg
  TauTrack.PsiRankinSelberg.ThetaCoeffs TauTrack.PsiRankinSelberg.F1Lattice TauTrack.PsiRankinSelberg.Eta26Form

local notation "P" => pentagonalSeries ℤ

/-! ### Power-series identities -/

/-- A lattice series over `Bool` with exponent `0` is the constant `2`. -/
theorem ser_bool : ser (fun _ : Bool ↦ (0 : ℤ)) (fun _ ↦ 1) = C 2 := by
  ext N
  rw [coeff_ser, coeff_C]
  split_ifs with h
  · subst h
    simp [finsum_eq_sum_of_fintype]
  · have : {b : Bool | (0 : ℤ) = (N : ℤ)} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [this, finsum_mem_empty]

/-- `ψ = Σ_{u ∈ ℤ} X^{u(u+1)}` is twice `Ψ(x²) = Σ_{k ∈ ℤ} X^{2k(2k−1)}`: `u = 2k − 1` or `u = −2k`. -/
theorem psi_eq_two_psiTwo : psi = C 2 * psiTwo := by
  rw [psiTwo_eq, mul_comm, ← ser_bool,
    ser_mul _ _ _ _ (fun k ↦ mul_nonneg (by norm_num) (pen4_nonneg k)) (fun _ ↦ le_rfl)
      (finFib_mul 2 two_ne_zero finFib_pen4) (fun N ↦ Set.toFinite _), psi]
  symm
  refine ser_embed (fun p : ℤ × Bool ↦ if p.2 then -2 * p.1 else 2 * p.1 - 1) ?_ _ _ _ _
    (finFib_prod _ _ (fun k ↦ mul_nonneg (by norm_num) (pen4_nonneg k)) (fun _ ↦ le_rfl)
      (finFib_mul 2 two_ne_zero finFib_pen4) (fun N ↦ Set.toFinite _)) finFib_ob ?_
    (fun _ ↦ (one_mul 1).symm) ?_
  · rintro ⟨k, b⟩ ⟨k', b'⟩ h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      simp only [Prod.mk.injEq, reduceCtorEq, and_true, and_false] <;> omega
  · rintro ⟨k, b⟩
    cases b <;> simp only [ob, pen4, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  · intro u hu
    exfalso
    rcases Int.emod_two_eq_zero_or_one u with h | h
    · exact hu (-(u / 2), true) (by simp only [↓reduceIte]; omega)
    · exact hu ((u + 1) / 2, false) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-- Gauss: `ψ·P(x²) = 2P(x⁴)²`. -/
theorem psi_mul_pent : psi * expand 2 two_ne_zero P = C 2 * expand 4 (by norm_num) P ^ 2 := by
  rw [psi_eq_two_psiTwo, mul_assoc, psiTwo_mul_pent]

/-- `A₁·P(x²) = P²·P(x⁴)²`, from Jacobi's `P²ψ = 2A₁` and Gauss's `ψ·P(x²) = 2P(x⁴)²`. -/
theorem A1_mul_pent : A1 * expand 2 two_ne_zero P = P ^ 2 * expand 4 (by norm_num) P ^ 2 := by
  refine mul_left_cancel₀ (fun h : (C 2 : ℤ⟦X⟧) = 0 ↦ by
    have := congrArg (coeff 0) h; rw [coeff_zero_C, map_zero] at this; norm_num at this) ?_
  linear_combination (-expand 2 two_ne_zero P) * pent_sq_mul_psi + P ^ 2 * psi_mul_pent

/-- `E = X·A₁(X³)`. -/
theorem eSer_eq : eSer = X * expand 3 (by norm_num) A1 := by
  rw [A1, expand_ser 3 (by norm_num) _ _ a1e_nonneg, ← pow_one (X : ℤ⟦X⟧),
    X_pow_mul_ser 1 _ _ (fun m ↦ mul_nonneg (by norm_num) (a1e_nonneg m)), eSer]
  exact ser_congr_exp _ fun m ↦ by unfold a1e; push_cast; ring

/-- **`E(z) = η(3z)²η(12z)²/η(6z)`** as power series: `E·P(x⁶) = X·P(x³)²·P(x¹²)²`. -/
theorem eSer_mul_pent :
    eSer * expand 6 (by norm_num) P =
      X * expand 3 (by norm_num) P ^ 2 * expand 12 (by norm_num) P ^ 2 := by
  have e6 : expand 6 (by norm_num) P = expand 3 (by norm_num) (expand 2 two_ne_zero P) :=
    expand_mul 3 (by norm_num) 2 two_ne_zero P
  have e12 : expand 12 (by norm_num) P = expand 3 (by norm_num) (expand 4 (by norm_num) P) :=
    expand_mul 3 (by norm_num) 4 (by norm_num) P
  have h := congrArg (expand 3 (by norm_num)) A1_mul_pent
  rw [map_mul, map_mul, map_pow, map_pow, ← e6, ← e12] at h
  rw [eSer_eq]
  linear_combination X * h

/-! ### On the disc -/

theorem abs_coeff_eSer_le (n : ℕ) : |coeff n eSer| ≤ n := by
  rw [eSer, coeff_ser]
  have hS : {m : ℤ | (3 * m + 1) ^ 2 = (n : ℤ)}.Subsingleton := by
    intro m hm m' hm'
    simp only [Set.mem_setOf_eq] at hm hm'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hm.trans hm'.symm) with h | h <;> omega
  rcases hS.eq_empty_or_singleton with h | ⟨m, h⟩
  · rw [h, finsum_mem_empty]
    positivity
  · have hm : (3 * m + 1) ^ 2 = (n : ℤ) := by
      have : m ∈ {m : ℤ | (3 * m + 1) ^ 2 = (n : ℤ)} := by rw [h]; rfl
      exact this
    rw [h, finsum_mem_singleton, ← hm, ← sq_abs]
    exact Int.le_self_sq _

/-- The sum of `E` on the disc. -/
noncomputable def eFun (q : ℂ) : ℂ := ∑' n : ℕ, (eSer.coeff n : ℂ) * q ^ n

theorem rep_eSer : Rep eSer eFun := by
  intro q hq
  refine ⟨?_, rfl⟩
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖) (by simpa using hq)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  rw [norm_mul, norm_pow, pow_one]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  rw [Complex.norm_intCast]
  exact_mod_cast abs_coeff_eSer_le n

/-- `E(q)·P(q⁶) = q·P(q³)²·P(q¹²)²` on the disc. -/
theorem eFun_mul_euler {q : ℂ} (hq : ‖q‖ < 1) :
    eFun q * ∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1)) =
      q * (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 - (q ^ 12) ^ (n + 1))) ^ 2 := by
  have h1 := (rep_eSer.mul (rep_expand Rep.euler 6 (by norm_num))) q hq
  have h2 := ((Rep.var.mul ((rep_expand Rep.euler 3 (by norm_num)).pow two_ne_zero)).mul
    ((rep_expand Rep.euler 12 (by norm_num)).pow two_ne_zero)) q hq
  rw [eSer_mul_pent] at h1
  exact h1.2.symm.trans h2.2

/-! ### The two blocks -/

theorem norm_qParam_pow_lt (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    ‖Periodic.qParam 1 (τ : ℂ) ^ d‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos) hd.ne'

/-- **`E(dz) = η(3dz)²η(12dz)²/η(6dz)`.** -/
theorem eBlock (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    η (((3 * d : ℕ) : ℂ) * τ) ^ 2 * η (((12 * d : ℕ) : ℂ) * τ) ^ 2 =
      eFun (Periodic.qParam 1 (τ : ℂ) ^ d) * η (((6 * d : ℕ) : ℂ) * τ) := by
  have hE := eFun_mul_euler (norm_qParam_pow_lt d hd τ)
  set q := Periodic.qParam 1 (τ : ℂ) with hq
  rw [show (q ^ d) ^ 3 = q ^ (3 * d) by ring, show (q ^ d) ^ 6 = q ^ (6 * d) by ring,
    show (q ^ d) ^ 12 = q ^ (12 * d) by ring] at hE
  have hQ : Periodic.qParam 24 (((3 * d : ℕ) : ℂ) * τ) ^ 2 *
      Periodic.qParam 24 (((12 * d : ℕ) : ℂ) * τ) ^ 2 =
        Periodic.qParam 24 (((6 * d : ℕ) : ℂ) * τ) * q ^ d := by
    simp only [hq, Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eta_natCast_mul, eta_natCast_mul, eta_natCast_mul, ← hq]
  linear_combination ((∏' n : ℕ, (1 - (q ^ (3 * d)) ^ (n + 1))) ^ 2 *
    (∏' n : ℕ, (1 - (q ^ (12 * d)) ^ (n + 1))) ^ 2) * hQ -
    Periodic.qParam 24 (((6 * d : ℕ) : ℂ) * τ) * hE

/-- **`θ(dz) = η(2dz)⁵/(η(dz)²η(4dz)²)`.** -/
theorem thBlock (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    η (((2 * d : ℕ) : ℂ) * τ) ^ 5 =
      phiFun (Periodic.qParam 1 (τ : ℂ) ^ d) * η ((d : ℂ) * τ) ^ 2 *
        η (((4 * d : ℕ) : ℂ) * τ) ^ 2 := by
  have hT := phiFun_mul_euler (norm_qParam_pow_lt d hd τ)
  set q := Periodic.qParam 1 (τ : ℂ) with hq
  rw [show (q ^ d) ^ 2 = q ^ (2 * d) by ring, show (q ^ d) ^ 4 = q ^ (4 * d) by ring] at hT
  have hQ : Periodic.qParam 24 (((2 * d : ℕ) : ℂ) * τ) ^ 5 =
      Periodic.qParam 24 ((d : ℂ) * τ) ^ 2 * Periodic.qParam 24 (((4 * d : ℕ) : ℂ) * τ) ^ 2 := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eta_natCast_mul, eta_natCast_mul, eta_natCast_mul, ← hq]
  linear_combination (∏' n : ℕ, (1 - (q ^ (2 * d)) ^ (n + 1))) ^ 5 * hQ -
    Periodic.qParam 24 ((d : ℂ) * τ) ^ 2 * Periodic.qParam 24 (((4 * d : ℕ) : ℂ) * τ) ^ 2 * hT

/-! ### The four eta quotients on `Γ₁(144)` -/

theorem divisors_144 : Nat.divisors 144 = {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144} := by
  decide

/-- `F₁ = E(z)θ(36z) = η(3z)²η(12z)²η(72z)⁵ / (η(6z)η(36z)²η(144z)²)`. -/
def rF1 : ℕ → ℤ := fun d ↦
  if d = 3 then 2 else if d = 6 then -1 else if d = 12 then 2 else
  if d = 36 then -2 else if d = 72 then 5 else if d = 144 then -2 else 0

/-- `F₂ = E(4z)θ(9z) = η(12z)²η(48z)²η(18z)⁵ / (η(24z)η(9z)²η(36z)²)`. -/
def rF2 : ℕ → ℤ := fun d ↦
  if d = 12 then 2 else if d = 24 then -1 else if d = 48 then 2 else
  if d = 9 then -2 else if d = 18 then 5 else if d = 36 then -2 else 0

/-- `F₃ = E(z)θ(4z) = η(3z)²η(12z)²η(8z)⁵ / (η(6z)η(4z)²η(16z)²)`. -/
def rF3 : ℕ → ℤ := fun d ↦
  if d = 3 then 2 else if d = 6 then -1 else if d = 12 then 2 else
  if d = 4 then -2 else if d = 8 then 5 else if d = 16 then -2 else 0

/-- `F₄ = E(4z)θ(z) = η(12z)²η(48z)²η(2z)⁵ / (η(24z)η(z)²η(4z)²)`. -/
def rF4 : ℕ → ℤ := fun d ↦
  if d = 12 then 2 else if d = 24 then -1 else if d = 48 then 2 else
  if d = 1 then -2 else if d = 2 then 5 else if d = 4 then -2 else 0

/-- The weight: `Σ r_δ = 4 = 2·2`. -/
theorem rF_sum (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    ∑ δ ∈ Nat.divisors 144, r δ = 2 * 2 := by
  rw [divisors_144]; rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Newman's first congruence `Σ δ r_δ ≡ 0 (24)`. -/
theorem rF_newman (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 144, (δ : ℤ) * r δ := by
  rw [divisors_144]; rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Newman's second congruence `Σ (144/δ) r_δ ≡ 0 (24)`. -/
theorem rF_newman' (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 144, ((144 / δ : ℕ) : ℤ) * r δ := by
  rw [divisors_144]; rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem lig_aux (r : ℕ → ℤ) (h : ∀ d ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144} : Finset ℕ),
    0 < ∑ δ ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144} : Finset ℕ),
      (Nat.gcd δ d ^ 2 * r δ : ℚ) / (24 * δ)) :
    ∀ d ∈ Nat.divisors 144, 0 < etaQuotientOrder 144 r d := by
  intro d hd
  rw [etaQuotientOrder_def, divisors_144]
  rw [divisors_144] at hd
  exact_mod_cast h d hd

set_option maxHeartbeats 1000000 in
theorem lig1 : ∀ d ∈ Nat.divisors 144, 0 < etaQuotientOrder 144 rF1 d := lig_aux _ <| by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num [rF1, Finset.sum_insert]

set_option maxHeartbeats 1000000 in
theorem lig2 : ∀ d ∈ Nat.divisors 144, 0 < etaQuotientOrder 144 rF2 d := lig_aux _ <| by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num [rF2, Finset.sum_insert]

set_option maxHeartbeats 1000000 in
theorem lig3 : ∀ d ∈ Nat.divisors 144, 0 < etaQuotientOrder 144 rF3 d := lig_aux _ <| by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num [rF3, Finset.sum_insert]

set_option maxHeartbeats 1000000 in
theorem lig4 : ∀ d ∈ Nat.divisors 144, 0 < etaQuotientOrder 144 rF4 d := lig_aux _ <| by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num [rF4, Finset.sum_insert]

/-- Ligozat: the order at every cusp `1/c`, `c ∣ 144`, is positive. -/
theorem rF_ligozat (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    ∀ d ∈ Nat.divisors 144, 0 < etaQuotientOrder 144 r d := by
  rcases hr with rfl | rfl | rfl | rfl
  exacts [lig1, lig2, lig3, lig4]

/-- The cusp form of exponents `r`, one of `rF1`, …, `rF4`. -/
noncomputable def etaF (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ) :=
  etaQuotientCuspForm 144 r 2 (rF_sum r hr) (rF_newman r hr) (rF_newman' r hr) (rF_ligozat r hr)

noncomputable def formF1 := etaF rF1 (Or.inl rfl)
noncomputable def formF2 := etaF rF2 (Or.inr (Or.inl rfl))
noncomputable def formF3 := etaF rF3 (Or.inr (Or.inr (Or.inl rfl)))
noncomputable def formF4 := etaF rF4 (Or.inr (Or.inr (Or.inr rfl)))

theorem eta_ne (k : ℕ) (hk : 0 < k) (τ : ℍ) : η ((k : ℂ) * τ) ≠ 0 :=
  _root_.ModularForm.eta_ne_zero <| by simpa using mul_pos (Nat.cast_pos.2 hk) τ.im_pos

/-- `E(dz)` as a quotient. -/
theorem eFun_eq (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    eFun (Periodic.qParam 1 (τ : ℂ) ^ d) = η (((3 * d : ℕ) : ℂ) * τ) ^ 2 *
      η (((12 * d : ℕ) : ℂ) * τ) ^ 2 / η (((6 * d : ℕ) : ℂ) * τ) := by
  rw [eq_div_iff (eta_ne _ (by omega) τ), eBlock d hd τ]

/-- `θ(dz)` as a quotient. -/
theorem phiFun_eq (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    phiFun (Periodic.qParam 1 (τ : ℂ) ^ d) = η (((2 * d : ℕ) : ℂ) * τ) ^ 5 /
      (η ((d : ℂ) * τ) ^ 2 * η (((4 * d : ℕ) : ℂ) * τ) ^ 2) := by
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (eta_ne _ hd τ)) (pow_ne_zero _ (eta_ne _ (by omega) τ))),
    thBlock d hd τ]
  ring

theorem etaF_apply (r : ℕ → ℤ) (hr) (τ : ℍ) :
    etaF r hr τ = ∏ δ ∈ Nat.divisors 144, η ((δ : ℂ) * τ) ^ r δ := by
  simp only [etaF, coe_etaQuotientCuspForm]
  rw [etaQuotient_apply]

theorem formF1_eq (τ : ℍ) :
    formF1 τ = eFun (Periodic.qParam 1 (τ : ℂ)) * phiFun (Periodic.qParam 1 (τ : ℂ) ^ 36) := by
  have h1 := eFun_eq 1 one_pos τ
  have h2 := phiFun_eq 36 (by norm_num) τ
  have n6 := eta_ne 6 (by norm_num) τ
  have n36 := eta_ne 36 (by norm_num) τ
  have n144 := eta_ne 144 (by norm_num) τ
  rw [pow_one] at h1
  rw [h1, h2, formF1, etaF_apply, divisors_144]
  norm_num [rF1, Finset.prod_insert] at n6 n36 n144 ⊢
  field_simp

theorem formF2_eq (τ : ℍ) :
    formF2 τ = eFun (Periodic.qParam 1 (τ : ℂ) ^ 4) * phiFun (Periodic.qParam 1 (τ : ℂ) ^ 9) := by
  have h1 := eFun_eq 4 (by norm_num) τ
  have h2 := phiFun_eq 9 (by norm_num) τ
  have n24 := eta_ne 24 (by norm_num) τ
  have n9 := eta_ne 9 (by norm_num) τ
  have n36 := eta_ne 36 (by norm_num) τ
  rw [h1, h2, formF2, etaF_apply, divisors_144]
  norm_num [rF2, Finset.prod_insert] at n24 n9 n36 ⊢
  field_simp

theorem formF3_eq (τ : ℍ) :
    formF3 τ = eFun (Periodic.qParam 1 (τ : ℂ)) * phiFun (Periodic.qParam 1 (τ : ℂ) ^ 4) := by
  have h1 := eFun_eq 1 one_pos τ
  have h2 := phiFun_eq 4 (by norm_num) τ
  have n6 := eta_ne 6 (by norm_num) τ
  have n4 := eta_ne 4 (by norm_num) τ
  have n16 := eta_ne 16 (by norm_num) τ
  rw [pow_one] at h1
  rw [h1, h2, formF3, etaF_apply, divisors_144]
  norm_num [rF3, Finset.prod_insert] at n6 n4 n16 ⊢
  field_simp

theorem formF4_eq (τ : ℍ) :
    formF4 τ = eFun (Periodic.qParam 1 (τ : ℂ) ^ 4) * phiFun (Periodic.qParam 1 (τ : ℂ)) := by
  have h1 := eFun_eq 4 (by norm_num) τ
  have h2 := phiFun_eq 1 one_pos τ
  have n24 := eta_ne 24 (by norm_num) τ
  have n1 := eta_ne 1 (by norm_num) τ
  have n4 := eta_ne 4 (by norm_num) τ
  rw [pow_one] at h2
  rw [h1, h2, formF4, etaF_apply, divisors_144]
  norm_num [rF4, Finset.prod_insert] at n24 n1 n4 ⊢
  field_simp

/-! ### The `q`-expansions -/

theorem coeff_formF1 (n : ℕ) : (qExpansion 1 formF1).coeff n = ((F1ser.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep formF1 F1ser (rep_eSer.mul (rep_expand rep_phi 36 (by norm_num)))
    formF1_eq n

theorem coeff_formF2 (n : ℕ) : (qExpansion 1 formF2).coeff n = ((F2ser.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep formF2 F2ser
    ((rep_expand rep_eSer 4 (by norm_num)).mul (rep_expand rep_phi 9 (by norm_num))) formF2_eq n

theorem coeff_formF3 (n : ℕ) : (qExpansion 1 formF3).coeff n = ((F3ser.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep formF3 F3ser (rep_eSer.mul (rep_expand rep_phi 4 (by norm_num)))
    formF3_eq n

theorem coeff_formF4 (n : ℕ) : (qExpansion 1 formF4).coeff n = ((F4ser.coeff n : ℤ) : ℂ) :=
  qExpansion_coeff_of_rep formF4 F4ser ((rep_expand rep_eSer 4 (by norm_num)).mul rep_phi)
    formF4_eq n

/-! ### `f₁` -/

/-- `w = e^{2πi/24}`; `w³ + w⁹ = √−2`. -/
noncomputable abbrev w24 : ℂ := cexp (2 * π * I / 24)

/-- **`f₁ = F₁ + 2F₂ + ((w³ + w⁹)/2)(F₃ − F₁ + 2F₄ − 2F₂)`**, a cusp form of weight 2 on `Γ₁(144)`. -/
noncomputable def f1Form : CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ) :=
  formF1 + (2 : ℂ) • formF2 + ((w24 ^ 3 + w24 ^ 9) / 2) • (formF3 - formF1 + (2 : ℂ) • formF4 - (2 : ℂ) • formF2)

theorem cf_add (f g : CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ)) (n : ℕ) :
    (qExpansion 1 ⇑(f + g)).coeff n = (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n := by
  rw [CuspForm.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map 144) f g]
  simp

theorem cf_sub (f g : CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ)) (n : ℕ) :
    (qExpansion 1 ⇑(f - g)).coeff n = (qExpansion 1 f).coeff n - (qExpansion 1 g).coeff n := by
  rw [CuspForm.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma1_map 144) f g]
  simp

theorem cf_smul (c : ℂ) (f : CuspForm ((Gamma1 144).map (mapGL ℝ)) (2 : ℤ)) (n : ℕ) :
    (qExpansion 1 ⇑(c • f)).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map 144) c f]
  simp

/-- **`f₁` is the theta series of the Hecke character `Φ₁`**: the `n`-th coefficient of the cusp
form `f1Form ∈ S₂(Γ₁(144))` is `aₙ = Σ_{α primary, Nα = n} ω₁(α)ᾱ` (`ThetaCoeffs.coeffA`), for
every `n`. -/
theorem qExpansion_f1Form_coeff (n : ℕ) :
    (qExpansion 1 f1Form).coeff n = coeffA w24 w24_rel (n : ℤ) := by
  have h := two_mul_coeffA w24 w24_rel n
  simp only [map_add, map_sub, coeff_C_mul, Int.cast_add, Int.cast_sub, Int.cast_mul] at h
  simp only [f1Form, cf_add, cf_sub, cf_smul, coeff_formF1, coeff_formF2, coeff_formF3,
    coeff_formF4]
  push_cast at h ⊢
  linear_combination (-1 / 2 : ℂ) * h

/-! ### The nebentypus is `χ₁₂` -/

/-- The character of `etaF r` from the eta-quotient criterion. -/
noncomputable abbrev charF (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    (ZMod 144)ˣ →* ℂˣ :=
  etaQuotientChar 144 r 2 (rF_sum r hr) (rF_newman r hr) (rF_newman' r hr)

theorem etaF_mem (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    etaF r hr ∈ cuspFormCharSpace 2 (charF r hr) :=
  etaQuotientCuspForm_mem_cuspFormCharSpace 144 r 2 (rF_sum r hr) (rF_newman r hr)
    (rF_newman' r hr) (rF_ligozat r hr)

theorem kr_pm {a d : ℤ} (h : a.gcd d = 1) : kroneckerSym a d = 1 ∨ kroneckerSym a d = -1 := by
  exact mul_self_eq_one_iff.mp (by rw [← _root_.sq]; exact sq_kroneckerSym_eq_one h)

/-- For `d > 0` prime to `6`: `(−1/d)²·∏_δ (δ/d)^{r_δ} = (3/d)`, by multiplicativity in the top
argument (`(δ/d) = (2/d)^i(3/d)^j` for `δ = 2^i3^j`). -/
theorem symb_eq (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) (d : ℤ) (hd : 0 < d)
    (h2 : (2 : ℤ).gcd d = 1) (h3 : (3 : ℤ).gcd d = 1) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) * ∏ δ ∈ Nat.divisors 144, (kroneckerSym δ d : ℂ) ^ r δ =
      (kroneckerSym 3 d : ℂ) := by
  have hm : (-1 : ℤ).gcd d = 1 := by simp [Int.gcd]
  have kmul : ∀ x y : ℤ, kroneckerSym (x * y) d = kroneckerSym x d * kroneckerSym y d :=
    kroneckerSym_mul_left_of_ne_neg_one (by omega)
  have k1 : kroneckerSym 1 d = 1 := kroneckerSym_one_left d
  have k4 : kroneckerSym 4 d = kroneckerSym 2 d * kroneckerSym 2 d := by rw [← kmul]; norm_num
  have k6 : kroneckerSym 6 d = kroneckerSym 2 d * kroneckerSym 3 d := by rw [← kmul]; norm_num
  have k8 : kroneckerSym 8 d = kroneckerSym 2 d * kroneckerSym 4 d := by rw [← kmul]; norm_num
  have k9 : kroneckerSym 9 d = kroneckerSym 3 d * kroneckerSym 3 d := by rw [← kmul]; norm_num
  have k12 : kroneckerSym 12 d = kroneckerSym 4 d * kroneckerSym 3 d := by rw [← kmul]; norm_num
  have k16 : kroneckerSym 16 d = kroneckerSym 4 d * kroneckerSym 4 d := by rw [← kmul]; norm_num
  have k18 : kroneckerSym 18 d = kroneckerSym 2 d * kroneckerSym 9 d := by rw [← kmul]; norm_num
  have k24 : kroneckerSym 24 d = kroneckerSym 8 d * kroneckerSym 3 d := by rw [← kmul]; norm_num
  have k36 : kroneckerSym 36 d = kroneckerSym 4 d * kroneckerSym 9 d := by rw [← kmul]; norm_num
  have k48 : kroneckerSym 48 d = kroneckerSym 16 d * kroneckerSym 3 d := by rw [← kmul]; norm_num
  have k72 : kroneckerSym 72 d = kroneckerSym 8 d * kroneckerSym 9 d := by rw [← kmul]; norm_num
  have k144 : kroneckerSym 144 d = kroneckerSym 16 d * kroneckerSym 9 d := by rw [← kmul]; norm_num
  rw [divisors_144]
  rcases kr_pm h2 with a | a <;> rcases kr_pm h3 with b | b <;> rcases kr_pm hm with c | c <;>
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [rF1, rF2, rF3, rF4, Finset.prod_insert, k1, k4, k6, k8, k9, k12, k16, k18, k24, k36,
      k48, k72, k144, a, b, c] <;> norm_num

/-- `(3/v) = χ₁₂(v)` for `v < 144` prime to `144`. -/
theorem kr3_chi12 (v : ℕ) (hv : v < 144) (hcop : v.Coprime 144) :
    kroneckerSym 3 (v : ℤ) = chi12 v := by
  interval_cases v <;> first
    | (exfalso; revert hcop; decide)
    | (rw [kroneckerSym_eq_jacobiSym _ (by decide)]; norm_num [chi12])

/-- **The nebentypus of each `F_i` is `χ₁₂`**: `χ(d) = (3/d) = (12/d)`. -/
theorem charF_eq (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) (u : (ZMod 144)ˣ) :
    (charF r hr u : ℂ) = (chi12 (u : ZMod 144).val : ℂ) := by
  rw [etaQuotientChar_apply (rF_sum r hr) (rF_newman r hr) (rF_newman' r hr) u
    (d := ((u : ZMod 144).val : ℤ)) (by simp)]
  have hcop := ZMod.val_coe_unit_coprime u
  have hlt := ZMod.val_lt (u : ZMod 144)
  set v := (u : ZMod 144).val
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h] at hcop; norm_num at hcop
    · exact h
  have g2 : (2 : ℤ).gcd v = 1 := by
    have : Nat.Coprime 2 v := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 144) hcop).symm
    exact_mod_cast this
  have g3 : (3 : ℤ).gcd v = 1 := by
    have : Nat.Coprime 3 v := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 144) hcop).symm
    exact_mod_cast this
  rw [symb_eq r hr _ (by exact_mod_cast hv0) g2 g3, kr3_chi12 v hlt hcop]

/-- The common character `χ₁₂` of the four `F_i`, as `charF rF1`. -/
noncomputable abbrev chiF : (ZMod 144)ˣ →* ℂˣ := charF rF1 (Or.inl rfl)

theorem charF_eq_chiF (r : ℕ → ℤ) (hr : r = rF1 ∨ r = rF2 ∨ r = rF3 ∨ r = rF4) :
    charF r hr = chiF :=
  MonoidHom.ext fun u ↦ Units.ext (by rw [charF_eq, charF_eq])

/-- **`f₁ ∈ S₂(Γ₀(144), χ₁₂)`**: `f1Form` lies in the `χ₁₂`-eigenspace of the diamond operators. -/
theorem f1Form_mem_cuspFormCharSpace : f1Form ∈ cuspFormCharSpace 2 chiF := by
  have m1 : formF1 ∈ cuspFormCharSpace 2 chiF := etaF_mem rF1 _
  have m2 : formF2 ∈ cuspFormCharSpace 2 chiF := by
    rw [← charF_eq_chiF rF2 (Or.inr (Or.inl rfl))]; exact etaF_mem rF2 _
  have m3 : formF3 ∈ cuspFormCharSpace 2 chiF := by
    rw [← charF_eq_chiF rF3 (Or.inr (Or.inr (Or.inl rfl)))]; exact etaF_mem rF3 _
  have m4 : formF4 ∈ cuspFormCharSpace 2 chiF := by
    rw [← charF_eq_chiF rF4 (Or.inr (Or.inr (Or.inr rfl)))]; exact etaF_mem rF4 _
  unfold f1Form
  exact Submodule.add_mem _ (Submodule.add_mem _ m1 (Submodule.smul_mem _ _ m2))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ m3 m1)
      (Submodule.smul_mem _ _ m4)) (Submodule.smul_mem _ _ m2)))

/-! ### The `L`-function from the libraries -/

/-- **`Σ aₙ n^{−s} = L(f₁, s)`** for `Re s > 2`, with `aₙ` the Hecke theta coefficients of `Φ₁`. -/
theorem hasSum_L_f1 {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ coeffA w24 w24_rel (n : ℤ) / (n : ℂ) ^ s)
      (ModularForm.L (by norm_num : (0 : ℤ) < 2) f1Form s) := by
  have h := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 2) f1Form (s := s)
    (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  convert h using 2 with n
  rw [qExpansion_f1Form_coeff]

/-- `L(f₁, ·)` is entire. -/
theorem differentiable_L_f1 :
    Differentiable ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 2) f1Form) :=
  CuspForm.differentiable_L _ _

/-- Hecke's two-form functional equation for `f₁` at level 144. -/
theorem functional_equation_f1 (s : ℂ) :
    CuspForm.frickeCompletedL f1Form ((144 : ℕ).toPNat (NeZero.pos 144)) (((2 : ℤ) : ℂ) - s) =
      Complex.I ^ (2 : ℤ) * CuspForm.frickeCompletedL (normalizedFrickeOperatorCusp 2 f1Form)
        ((144 : ℕ).toPNat (NeZero.pos 144)) s :=
  CuspForm.frickeCompletedL_functional_equation_gamma1 f1Form s

end TauTrack.PsiRankinSelberg.F1Form
