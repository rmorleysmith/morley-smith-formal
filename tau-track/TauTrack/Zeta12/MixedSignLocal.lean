module

public import TauTrack.Zeta12.ForcedZeros

/-!
# The mixed sign law from local constants

S68. `ForcedZeros.lean` took the root number of `f ⊗ g`, with `f = f_{ψ_i^j}` and `g = f_{ψ_ρ^l}`,
as the definition `bbSignMixed`, a formula read off from PARI. Here it is **derived**. The
derivation uses the standard properties of local constants, stated below as inputs, and proves
the arithmetic that turns them into `bbSignMixed`.

## The derivation

`f` has weight `k₁ = j + 1`, level `2^{a₂}` and nebentypus `χ_f = χ₋₄^{j+1}`. `g` has weight
`k₂ = l + 1`, level `3^{a₃}` and nebentypus `χ_g = χ₋₃^{l+1}`. Both have real coefficients, so both
are self-dual. The conductors are coprime, and `w(f ⊗ g) = ε_∞ · ε₂ · ε₃` with:

* **`ε_∞ = (−1)^{max(k₁, k₂)}`.** The archimedean factor of `D_{k₁} ⊗ D_{k₂}` is
  `Γ_ℂ(s + (k₁+k₂)/2 − 1) Γ_ℂ(s + |k₁−k₂|/2)`, discrete series of weights `k₁ + k₂ − 1` and
  `|k₁ − k₂| + 1`, so `ε_∞ = i^{k₁+k₂−1} · i^{|k₁−k₂|+1}`. `epsInf_eq` evaluates this.
* **`ε₂ = χ_f(−1) · χ_g(2)^{a₂}`.** At `2`, `g` is an unramified principal series
  `μ₁ ⊞ μ₂` with `μ₁μ₂(2) = χ_g(2)`, so `ε₂(π_f ⊗ π_g) = ε(π_f ⊗ μ₁) ε(π_f ⊗ μ₂)`. Two
  properties give the value:
  - the unramified twist rule, `ε(π ⊗ μ) = μ(ϖ)^{a(π)} ε(π)`;
  - `ε(π)ε(π̃) = ω_π(−1)` with `π̃ ≅ π`, so `ε₂(π_f)² = ω_{f,2}(−1) = χ_f(−1)`, since `2` is the
    only finite place where `ω_f` ramifies.

  `epsUnr_eq` is the product step.
* **`ε₃ = χ_g(−1) · χ_f(3)^{a₃}`**, likewise.

The conductor exponents come from the conductors of the Hecke characters. The level of
`f_{ψ^j}` is `|d_K| · N(𝔣(ψ^j))`. The local character `ψ_𝔭` on `𝒪_𝔭^×` is trivial on `U^c`
(`c` the conductor exponent of `ψ`) and is `u ↦ u` on the roots of unity, which represent
`𝒪_𝔭^× / U^c`. So `𝔣(ψ^j)` is read off the filtration `U^m ∩ μ_K`:

* `filtI`: in `ℤ[i]`, `𝔭 = (1 + i)`. `U¹ ∩ μ₄ = μ₄`, `U² ∩ μ₄ = {±1}`, `U³ ∩ μ₄ = {1}`.
* `filtRho`: in `ℤ[ρ]`, `𝔭 = (1 + 2ρ) = (√−3)`. `U¹ ∩ μ₆ = μ₃`, `U² ∩ μ₆ = {1}`.
* `trivOnI_iff`, `trivOnRho_iff`: **`ψ_i^j` has conductor exponent 3, 2, 0** for `j` odd,
  `j ≡ 2 (mod 4)`, `4 ∣ j`. **`ψ_ρ^l` has 2, 1, 0** for `3 ∤ l`, `l ≡ 3 (mod 6)`, `6 ∣ l`. So
  `a₂ = 2 + c_i(j)` (levels 32, 16, 4) and `a₃ = 1 + c_ρ(l)` (levels 27, 9, 3), as in the table
  of `zeta12_beilinson_bloch.py`.

## Main result

* **`rootNumberLocal_eq_bbSignMixed`**: for `j, l ≥ 1` with `j + l` odd, the product of the local
  constants equals `bbSignMixed j l`. That is the formula of `ForcedZeros`, now derived and no
  longer read off from PARI.
* `rootNumberLocal_eq_min`: the closed form is `w = (−1)^{min(k₁,k₂)} · χ_g(2)^{a₂} · χ_f(3)^{a₃}`.

## Inputs (classical, not formalised: TauCeti has conductors of characters but no local constants)

1. The local constants of `GL₂`: the unramified twist rule, `ε(π)ε(π̃) = ω_π(−1)`, the
   archimedean value `i^k` for the discrete series of weight `k`, and `w = ∏_v ε_v` for the
   Rankin–Selberg `L`-function with coprime conductors (Jacquet; Deligne; Tate).
2. Hecke and Shimura's description of `f_{ψ^j}`: level `|d_K| N(𝔣(ψ^j))` and nebentypus
   `χ_K^{j+1}`; and Deuring's: `ψ_𝔭(u) = u` on roots of unity, with `μ_K` representing
   `𝒪_𝔭^× / U^c`.

None of these inputs mentions `bbSignMixed`. The arithmetic from them to the formula is proved
here, and so are the conductor computations.
-/

@[expose] public section

namespace TauTrack.Zeta12.MixedSignLocal

open TauTrack.Zeta12

/-! ### The filtrations on the roots of unity -/

/-- `ℤ[i]`, `i² = −1`. -/
abbrev Zi : Type := QuadraticAlgebra ℤ (-1) 0

/-- `ℤ[ρ]`, `ρ² = −1 − ρ`. -/
abbrev Zr : Type := QuadraticAlgebra ℤ (-1) (-1)

attribute [local simp] QuadraticAlgebra.re_ofNat QuadraticAlgebra.im_ofNat QuadraticAlgebra.re_one
  QuadraticAlgebra.im_one

/-- The uniformizer `1 + i` above `2`. -/
def piI : Zi := ⟨1, 1⟩

/-- `μ₄ = {iⁿ}`: `1, i, −1, −i`. -/
def unitI : Fin 4 → Zi := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]

theorem unitI_eq_pow (n : Fin 4) : unitI n = (⟨0, 1⟩ : Zi) ^ (n : ℕ) := by
  fin_cases n <;> ext <;> simp [unitI, pow_succ]

/-- The uniformizer `1 + 2ρ = √−3` above `3`. -/
def piR : Zr := ⟨1, 2⟩

/-- `μ₆ = {ζⁿ}`, `ζ = 1 + ρ = −ρ²`: `1, 1 + ρ, ρ, −1, −1 − ρ, −ρ`. -/
def unitR : Fin 6 → Zr := ![⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨0, -1⟩]

theorem unitR_eq_pow (n : Fin 6) : unitR n = (⟨1, 1⟩ : Zr) ^ (n : ℕ) := by
  fin_cases n <;> ext <;> simp [unitR, pow_succ]

theorem piI_sq : piI ^ 2 = (⟨0, 2⟩ : Zi) := by ext <;> simp [piI, pow_succ]

theorem piI_cube : piI ^ 3 = (⟨-2, 2⟩ : Zi) := by ext <;> simp [piI, pow_succ]

theorem piR_sq : piR ^ 2 = (⟨-3, 0⟩ : Zr) := by ext <;> simp [piR, pow_succ]

/-- **Divisibility by `(1 + i)^m` in coordinates.** -/
theorem dvd_piI_iff (z : Zi) : piI ∣ z ↔ (z.re + z.im) % 2 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg QuadraticAlgebra.re hw
    have h2 := congrArg QuadraticAlgebra.im hw
    simp [piI] at h1 h2
    omega
  · intro h
    refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
    ext <;> simp [piI] <;> omega

theorem dvd_piI_sq_iff (z : Zi) : piI ^ 2 ∣ z ↔ z.re % 2 = 0 ∧ z.im % 2 = 0 := by
  rw [piI_sq]
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg QuadraticAlgebra.re hw
    have h2 := congrArg QuadraticAlgebra.im hw
    simp at h1 h2
    omega
  · intro h
    refine ⟨⟨z.im / 2, -(z.re / 2)⟩, ?_⟩
    ext <;> simp <;> omega

theorem dvd_piI_cube_iff (z : Zi) :
    piI ^ 3 ∣ z ↔ z.re % 2 = 0 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 0 := by
  rw [piI_cube]
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg QuadraticAlgebra.re hw
    have h2 := congrArg QuadraticAlgebra.im hw
    simp at h1 h2
    omega
  · intro h
    refine ⟨⟨(z.im - z.re) / 4, (-z.re - z.im) / 4⟩, ?_⟩
    ext <;> simp <;> omega

/-- **Divisibility by `(√−3)^m` in coordinates.** -/
theorem dvd_piR_iff (z : Zr) : piR ∣ z ↔ (z.re + z.im) % 3 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg QuadraticAlgebra.re hw
    have h2 := congrArg QuadraticAlgebra.im hw
    simp [piR] at h1 h2
    omega
  · intro h
    refine ⟨⟨(2 * z.im - z.re) / 3, (z.im - 2 * z.re) / 3⟩, ?_⟩
    ext <;> simp [piR] <;> omega

theorem dvd_piR_sq_iff (z : Zr) : piR ^ 2 ∣ z ↔ z.re % 3 = 0 ∧ z.im % 3 = 0 := by
  rw [piR_sq]
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg QuadraticAlgebra.re hw
    have h2 := congrArg QuadraticAlgebra.im hw
    simp at h1 h2
    omega
  · intro h
    refine ⟨⟨-(z.re / 3), -(z.im / 3)⟩, ?_⟩
    ext <;> simp <;> omega

/-- **The filtration on `μ₄`**: every unit is `≡ 1 mod (1 + i)`; `iⁿ ≡ 1 mod (1 + i)²` iff `n` is
even; `iⁿ ≡ 1 mod (1 + i)³` iff `n = 0`. -/
theorem filtI (n : Fin 4) :
    piI ∣ unitI n - 1 ∧ (piI ^ 2 ∣ unitI n - 1 ↔ (n : ℕ) % 2 = 0) ∧
      (piI ^ 3 ∣ unitI n - 1 ↔ (n : ℕ) = 0) := by
  rw [dvd_piI_iff, dvd_piI_sq_iff, dvd_piI_cube_iff]
  fin_cases n <;> simp [unitI]

/-- **The filtration on `μ₆`**: `ζⁿ ≡ 1 mod √−3` iff `n` is even (`ζⁿ ∈ μ₃`); `ζⁿ ≡ 1 mod 3` iff
`n = 0`. -/
theorem filtRho (n : Fin 6) :
    (piR ∣ unitR n - 1 ↔ (n : ℕ) % 2 = 0) ∧ (piR ^ 2 ∣ unitR n - 1 ↔ (n : ℕ) = 0) := by
  rw [dvd_piR_iff, dvd_piR_sq_iff]
  fin_cases n <;> simp [unitR]

/-! ### Conductor exponents of `ψ^j` -/

/-- `ψ_i^j` (as `iⁿ ↦ i^{jn}` on `μ₄`) is trivial on `U^m ∩ μ₄`. -/
def TrivOnI (j m : ℕ) : Prop := ∀ n : Fin 4, piI ^ m ∣ unitI n - 1 → (j * n) % 4 = 0

/-- `ψ_ρ^l` (as `ζⁿ ↦ ζ^{ln}` on `μ₆`) is trivial on `U^m ∩ μ₆`. -/
def TrivOnRho (l m : ℕ) : Prop := ∀ n : Fin 6, piR ^ m ∣ unitR n - 1 → (l * n) % 6 = 0

/-- The conductor exponent of `ψ_i^j` at `1 + i`. -/
def condI (j : ℕ) : ℕ := if j % 4 = 0 then 0 else if j % 2 = 0 then 2 else 3

/-- The conductor exponent of `ψ_ρ^l` at `√−3`. -/
def condRho (l : ℕ) : ℕ := if l % 6 = 0 then 0 else if l % 3 = 0 then 1 else 2

/-- **The conductor of `ψ_i^j`**: `ψ_i^j` is trivial on `U^m ∩ μ₄` exactly when
`m ≥ condI j`. -/
theorem trivOnI_iff (j m : ℕ) : TrivOnI j m ↔ condI j ≤ m := by
  have key : ∀ n : Fin 4, piI ^ m ∣ unitI n - 1 ↔
      (m ≤ 1 ∨ (m = 2 ∧ (n : ℕ) % 2 = 0) ∨ (n : ℕ) = 0) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := filtI n
    constructor
    · intro h
      rcases Nat.lt_or_ge m 2 with hm | hm
      · exact Or.inl (by omega)
      rcases Nat.lt_or_ge m 3 with hm' | hm'
      · exact Or.inr (Or.inl ⟨by omega, h2.mp ((pow_dvd_pow piI hm).trans h)⟩)
      · exact Or.inr (Or.inr (h3.mp ((pow_dvd_pow piI hm').trans h)))
    · rintro (hm | ⟨rfl, hn⟩ | hn)
      · interval_cases m
        · simp
        · simpa using h1
      · exact h2.mpr hn
      · have : n = 0 := Fin.ext hn
        subst this
        exact ⟨0, by ext <;> simp [unitI]⟩
  unfold TrivOnI
  simp only [key, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp only [Fin.val_zero, Fin.val_succ, Fin.isValue, and_true, or_true, zero_add,
    Nat.reduceAdd, Nat.reduceMod, mul_zero, mul_one, Nat.zero_mod, imp_true_iff, true_and]
  unfold condI
  rcases (show m ≤ 1 ∨ m = 2 ∨ 3 ≤ m by omega) with hm | rfl | hm
  · simp only [hm, true_or, forall_const]
    split_ifs <;> omega
  · norm_num
    split_ifs <;> omega
  · simp only [show ¬ m ≤ 1 by omega, show m ≠ 2 by omega, false_or, and_false,
      OfNat.ofNat_ne_zero, one_ne_zero, IsEmpty.forall_iff, and_true, true_iff]
    split_ifs <;> omega

/-- **The conductor of `ψ_ρ^l`**: `ψ_ρ^l` is trivial on `U^m ∩ μ₆` exactly when
`m ≥ condRho l`. -/
theorem trivOnRho_iff (l m : ℕ) : TrivOnRho l m ↔ condRho l ≤ m := by
  have key : ∀ n : Fin 6, piR ^ m ∣ unitR n - 1 ↔
      (m = 0 ∨ (m = 1 ∧ (n : ℕ) % 2 = 0) ∨ (n : ℕ) = 0) := by
    intro n
    obtain ⟨h1, h2⟩ := filtRho n
    constructor
    · intro h
      rcases Nat.lt_or_ge m 1 with hm | hm
      · exact Or.inl (by omega)
      rcases Nat.lt_or_ge m 2 with hm' | hm'
      · exact Or.inr (Or.inl ⟨by omega, h1.mp ((pow_dvd_pow piR hm).trans h)⟩)
      · exact Or.inr (Or.inr (h2.mp ((pow_dvd_pow piR hm').trans h)))
    · rintro (rfl | ⟨rfl, hn⟩ | hn)
      · simp
      · simpa using h1.mpr hn
      · have : n = 0 := Fin.ext hn
        subst this
        exact ⟨0, by ext <;> simp [unitR]⟩
  unfold TrivOnRho
  simp only [key, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp only [Fin.val_zero, Fin.val_succ, Fin.isValue, and_true, or_true, zero_add,
    Nat.reduceAdd, Nat.reduceMod, mul_zero, mul_one, Nat.zero_mod, imp_true_iff, true_and]
  unfold condRho
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
  · simp only [true_or, forall_const]
    split_ifs <;> omega
  · norm_num
    split_ifs <;> omega
  · norm_num [show m ≠ 0 by omega, show m ≠ 1 by omega]
    split_ifs <;> omega

/-- The level exponent of `f_{ψ_i^j}` at 2: `v₂(4 · 2^{c})`. -/
def levelTwo (j : ℕ) : ℕ := 2 + condI j

/-- The level exponent of `f_{ψ_ρ^l}` at 3: `v₃(3 · 3^{c})`. -/
def levelThree (l : ℕ) : ℕ := 1 + condRho l

/-- The levels `32, 16, 32, 4` and `27, 27, 9, 27, 27, 3` of the table. -/
theorem levels_table :
    (List.range 6).map (fun j ↦ 2 ^ levelTwo (j + 1)) = [32, 16, 32, 4, 32, 16] ∧
      (List.range 6).map (fun l ↦ 3 ^ levelThree (l + 1)) = [27, 27, 9, 27, 27, 3] := by
  decide

/-! ### The local constants -/

/-- **`ε_∞` of `D_{k₁} ⊗ D_{k₂}`**: `i^{k₁+k₂−1} · i^{|k₁−k₂|+1} = (−1)^{max(k₁,k₂)}`. -/
theorem epsInf_eq (k₁ k₂ : ℕ) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    Complex.I ^ (k₁ + k₂ - 1) * Complex.I ^ (max k₁ k₂ - min k₁ k₂ + 1) =
      (-1 : ℂ) ^ max k₁ k₂ := by
  rw [← pow_add, show k₁ + k₂ - 1 + (max k₁ k₂ - min k₁ k₂ + 1) = 2 * max k₁ k₂ by omega,
    pow_mul, Complex.I_sq]

/-- **The unramified product step**: if `ε(π ⊗ μ) = μ(ϖ)^a ε(π)` for `μ = μ₁, μ₂`, then
`ε(π ⊗ μ₁)ε(π ⊗ μ₂) = (μ₁μ₂)(ϖ)^a · ε(π)²`. -/
theorem epsUnr_eq {R : Type*} [CommMonoid R] (μ₁ μ₂ ε : R) (a : ℕ) :
    (μ₁ ^ a * ε) * (μ₂ ^ a * ε) = (μ₁ * μ₂) ^ a * ε ^ 2 := by
  rw [mul_pow, sq]; ac_rfl

/-- `χ₋₄` and `χ₋₃` at `−1, 2, 3` (the values the derivation uses). -/
def locChiFour (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
def locChiThree (n : ℤ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- **The root number from local constants**, for `f = f_{ψ_i^j}` and `g = f_{ψ_ρ^l}`:
`ε_∞ · (χ_f(−1)χ_g(2)^{a₂}) · (χ_g(−1)χ_f(3)^{a₃})`, with `χ_f = χ₋₄^{j+1}`, `χ_g = χ₋₃^{l+1}`,
`a₂ = levelTwo j`, `a₃ = levelThree l`. -/
def rootNumberLocal (j l : ℕ) : ℤ :=
  (-1) ^ max (j + 1) (l + 1) *
    (locChiFour (-1) ^ (j + 1) * (locChiThree 2 ^ (l + 1)) ^ levelTwo j) *
    (locChiThree (-1) ^ (l + 1) * (locChiFour 3 ^ (j + 1)) ^ levelThree l)

theorem rootNumberLocal_eq_pow (j l : ℕ) :
    rootNumberLocal j l = (-1) ^ (max (j + 1) (l + 1) + (j + 1) + (l + 1) * levelTwo j + (l + 1) +
      (j + 1) * levelThree l) := by
  have c4 : locChiFour (-1) = -1 := by decide
  have c4' : locChiFour 3 = -1 := by decide
  have c3 : locChiThree (-1) = -1 := by decide
  have c3' : locChiThree 2 = -1 := by decide
  unfold rootNumberLocal
  rw [c4, c4', c3, c3']
  simp only [← pow_mul, ← pow_add]
  ring_nf

theorem levelTwo_cases (j : ℕ) :
    (j % 2 = 1 ∧ levelTwo j = 5) ∨ (j % 4 = 2 ∧ levelTwo j = 4) ∨ (j % 4 = 0 ∧ levelTwo j = 2) := by
  unfold levelTwo condI
  split_ifs <;> omega

theorem levelThree_cases (l : ℕ) :
    (l % 3 ≠ 0 ∧ levelThree l = 3) ∨ (l % 6 = 3 ∧ levelThree l = 2) ∨
      (l % 6 = 0 ∧ levelThree l = 1) := by
  unfold levelThree condRho
  split_ifs <;> omega

/-- **The mixed sign law, derived**: the local constants give `bbSignMixed`. -/
theorem rootNumberLocal_eq_bbSignMixed (j l : ℕ) (hjl : (j + l) % 2 = 1) :
    rootNumberLocal j l = bbSignMixed j l := by
  rw [rootNumberLocal_eq_pow]
  unfold bbSignMixed
  have hM : ∀ M : ℕ, -(-1 : ℤ) ^ M * 1 = (-1) ^ (M + 1) := fun M ↦ by ring
  have hM' : ∀ M : ℕ, -(-1 : ℤ) ^ M * -1 = (-1) ^ M := fun M ↦ by ring
  rcases levelTwo_cases j with ⟨hj, h2⟩ | ⟨hj, h2⟩ | ⟨hj, h2⟩ <;>
    rcases levelThree_cases l with ⟨hl, h3⟩ | ⟨hl, h3⟩ | ⟨hl, h3⟩ <;>
    rw [h2, h3] <;>
    split_ifs <;>
    first
      | omega
      | (rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := max _ _)]; congr 1; omega)
      | (rw [hM, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := max _ _ + 1)];
          congr 1; omega)
      | (rw [hM', neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := max _ _)];
          congr 1; omega)

/-- **The closed form**: `w(f ⊗ g) = (−1)^{min(k₁,k₂)} · χ_g(2)^{a₂} · χ_f(3)^{a₃}`, because
`(−1)^{max} χ_f(−1)χ_g(−1) = (−1)^{max + k₁ + k₂} = (−1)^{min}`. -/
theorem rootNumberLocal_eq_min (j l : ℕ) :
    rootNumberLocal j l = (-1) ^ min (j + 1) (l + 1) *
      (locChiThree 2 ^ (l + 1)) ^ levelTwo j * (locChiFour 3 ^ (j + 1)) ^ levelThree l := by
  have c4 : locChiFour (-1) = -1 := by decide
  have c3 : locChiThree (-1) = -1 := by decide
  unfold rootNumberLocal
  rw [c4, c3]
  have hpow : ((-1 : ℤ) ^ max (j + 1) (l + 1)) * ((-1) ^ (j + 1) * (-1) ^ (l + 1)) =
      (-1) ^ min (j + 1) (l + 1) := by
    rw [← pow_add, ← pow_add]
    rcases le_total (j + 1) (l + 1) with h | h
    · rw [max_eq_right h, min_eq_left h, show l + 1 + (j + 1 + (l + 1)) = (j + 1) + 2 * (l + 1) by
        ring, pow_add, pow_mul]; simp
    · rw [max_eq_left h, min_eq_right h, show j + 1 + (j + 1 + (l + 1)) = (l + 1) + 2 * (j + 1) by
        ring, pow_add, pow_mul]; simp
  rw [← hpow]
  ring

end TauTrack.Zeta12.MixedSignLocal
