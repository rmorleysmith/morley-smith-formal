module

public import TauTrack.Siegel.JacobiBound
public import TauTrack.Siegel.LevelOneSeries
public import TauTrack.Siegel.PhiTenForm
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Multiplier
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# From Jacobi forms of index one to Kohnen's plus space: the weight `k − ½` law

For a Jacobi form `φ(τ, z) = Σ c(4n − r²) qⁿζʳ` of weight `k` and index 1, put
`h(τ) = Σ_N c(N) q^N` over `N ≡ 0, 3 (mod 4)` (`qser (discPart c₀)`). This file proves that `h`
transforms like a modular form of weight `k − ½` on `Γ₀(4)` with the theta multiplier (Eichler–Zagier,
Theorem 5.4, the direction `J_{k,1} → M⁺_{k−1/2}`, transformation law), for even `k`.

The route avoids square roots and generators of `Γ₀(4)`:
* `plusP φ τ = φ(4τ, 0) + q·φ(4τ, 2τ)` satisfies `plusP(γτ) = (cτ + d)^k plusP(τ)` for every
  `γ ∈ Γ₀(4)` (`plusP_modular`), from the modular and elliptic laws of `φ` only (the second term is the
  value at the 2-torsion point `z = τ′/2` of `τ′ = 4τ`).
* `h(τ)θ(τ) = plusP(τ)` with `θ(τ) = Σ q^{s²}` (`qser_discPart_mul_theta`): the pairs `(N, s)` with
  `N ≡ −s²` come from `φ(4τ, 0)` and those with `N ≡ −(s − 1)²` from `q·φ(4τ, 2τ)` (`plusMap`).
* Tau Ceti's theta multiplier `j(γ, τ) = θ(γτ)/θ(τ)` satisfies `j² = χ₄(d)(cτ + d)`
  (`thetaAutomorphy_sq_of_mem_Gamma0`), so for even `k`, `(cτ + d)^k = j^{2k}` and
  **`h(γτ) = j(γ, τ)^{2k−1} h(τ)`** (`qser_discPart_smul`).

Not here: the cusp conditions, the converse map, and Kohnen's isomorphism `S⁺_{k−1/2} ≅ S_{2k−2}`.
Account: an unpublished working note P2.
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel

variable {k : ℤ}

/-- `plusP φ τ = φ(4τ, 0) + q·φ(4τ, 2τ)`. -/
noncomputable def plusP (φ : JacobiForm k 1) (τ : ℂ) : ℂ :=
  φ.toFun (4 * τ) 0 + cexp (2 * π * I * τ) * φ.toFun (4 * τ) (2 * τ)

/-- **`plusP` has weight `k` on `Γ₀(4)`**, from the modular and elliptic laws of `φ`. -/
theorem plusP_modular (φ : JacobiForm k 1) {a b c d : ℤ} (h : a * d - b * c = 1) (hc : 4 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    plusP φ ((a * τ + b) / (c * τ + d)) = ((c : ℂ) * τ + d) ^ k * plusP φ τ := by
  obtain ⟨c', rfl⟩ := hc
  have hD := den_ne_zero' h hτ
  have h' : a * d - 4 * b * c' = 1 := by linear_combination h
  have hτ' : 0 < (4 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  obtain ⟨l, hl⟩ : ∃ l : ℤ, a = 2 * l + 1 := by
    have : a * d = 1 + 4 * b * c' := by linear_combination h'
    have hodd : Odd a := by
      apply Int.Odd.of_mul_left (n := d)
      rw [this]
      exact ⟨2 * b * c', by ring⟩
    exact hodd
  have ha : (a : ℂ) = 2 * l + 1 := by rw [hl]; push_cast; ring
  have hh : (a : ℂ) * d - 4 * b * c' = 1 := by exact_mod_cast h'
  set D : ℂ := ((4 * c' : ℤ) : ℂ) * τ + d with hDdef
  have hden : (c' : ℂ) * (4 * τ) + d = D := by rw [hDdef]; push_cast; ring
  -- `4γτ = γ'(4τ)` with `γ' = (a, 4b; c', d)`
  have e4 : 4 * ((a * τ + b) / D) =
      ((a : ℂ) * (4 * τ) + ((4 * b : ℤ) : ℂ)) / ((c' : ℂ) * (4 * τ) + d) := by
    rw [hden, mul_div_assoc']
    congr 1
    push_cast
    ring
  have e2 : 2 * ((a * τ + b) / D) = (2 * (a * τ + b)) / ((c' : ℂ) * (4 * τ) + d) := by
    rw [hden, mul_div_assoc]
  have t1 : φ.toFun (4 * ((a * τ + b) / D)) 0 = D ^ k * φ.toFun (4 * τ) 0 := by
    have := φ.modular a (4 * b) c' d h' (4 * τ) hτ' 0
    rw [zero_div, ← e4, hden] at this
    simpa using this
  -- the value at `z = 2(aτ + b)` moved to the 2-torsion point `4τ/2` by the elliptic law
  have t3 : φ.toFun (4 * τ) (2 * (a * τ + b)) =
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * (l ^ 2 * (4 * τ) + 2 * l * (4 * τ / 2)))) *
        φ.toFun (4 * τ) (4 * τ / 2) := by
    have hz : 2 * ((a : ℂ) * τ + b) = 4 * τ / 2 + l * (4 * τ) + ((2 * b : ℤ) : ℂ) := by
      rw [ha]; push_cast; ring
    rw [hz, φ.elliptic]
  have t2 := φ.modular a (4 * b) c' d h' (4 * τ) hτ' (2 * (a * τ + b))
  rw [← e4, ← e2, t3, hden] at t2
  unfold plusP
  rw [t1, t2, show 4 * τ / 2 = 2 * τ by ring]
  -- the exponents: `(aτ + b)/D + 4c'(aτ + b)²/D − (a² − 1)τ = τ + ab`
  have hsum : (a * τ + b) / D + c' * (2 * (a * τ + b)) ^ 2 / D = a * (a * τ + b) := by
    rw [← add_div, div_eq_iff hD, hDdef]
    push_cast
    linear_combination (-((a : ℂ) * τ + b)) * hh
  have key : cexp (2 * π * I * ((a * τ + b) / D)) *
      cexp (2 * π * I * ((1 : ℤ) : ℂ) * (c' * (2 * (a * τ + b)) ^ 2 / D)) *
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * (l ^ 2 * (4 * τ) + 2 * l * (2 * τ)))) =
      cexp (2 * π * I * τ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have e : 2 * π * I * ((a * τ + b) / D) +
        2 * π * I * ((1 : ℤ) : ℂ) * (c' * (2 * (a * τ + b)) ^ 2 / D) =
        2 * π * I * ((a * τ + b) / D + c' * (2 * (a * τ + b)) ^ 2 / D) := by
      push_cast; ring
    have : 2 * π * I * ((a * τ + b) / D) +
        2 * π * I * ((1 : ℤ) : ℂ) * (c' * (2 * (a * τ + b)) ^ 2 / D) +
        -(2 * π * I * ((1 : ℤ) : ℂ) * (l ^ 2 * (4 * τ) + 2 * l * (2 * τ))) =
        2 * π * I * τ + ((a * b : ℤ) : ℂ) * (2 * π * I) := by
      rw [e, hsum]
      push_cast
      rw [ha]
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← key]
  ring

/-! ## The theta decomposition `h · θ = plusP` -/

variable {c₀ : ℤ → ℂ}

/-- The terms of `h(τ)θ(τ)`: `(N, s) ↦ c(N) q^{N + s²}`, with `c` cut to `N ≡ 0, 3 (mod 4)`. -/
noncomputable def plusTerm (c₀ : ℤ → ℂ) (τ : ℂ) (Ns : ℤ × ℤ) : ℂ :=
  discPart c₀ Ns.1 * cexp (2 * π * I * (((Ns.1 : ℂ) + (Ns.2 : ℂ) ^ 2) * τ))

/-- The index map: `(n, r) ↦ (4n − r², r)` from `φ(4τ, 0)` and `(n, r) ↦ (4n − r², r + 1)` from
`q·φ(4τ, 2τ)`. -/
def plusMap : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | Sum.inl nr => (4 * nr.1 - nr.2 ^ 2, nr.2)
  | Sum.inr nr => (4 * nr.1 - nr.2 ^ 2, nr.2 + 1)

theorem plusMap_injective : Function.Injective plusMap := by
  rintro (⟨n, r⟩ | ⟨n, r⟩) (⟨n', r'⟩ | ⟨n', r'⟩) h <;>
    simp only [plusMap, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
  · subst h2
    have : n = n' := by linarith
    rw [this]
  · subst h2
    have : 4 * (n - n') = 2 * r' + 1 := by linear_combination h1
    omega
  · subst h2
    have : 4 * (n' - n) = 2 * r + 1 := by linear_combination (-1 : ℤ) * h1
    omega
  · have h2' : r = r' := by linarith
    subst h2'
    have : n = n' := by linarith
    rw [this]

/-- Every `(N, s)` with `N ≡ 0, 3 (mod 4)` is hit: `N ≡ −s²` or `N ≡ −(s − 1)² (mod 4)`. -/
theorem plusTerm_eq_zero_of_not_mem (τ : ℂ) (Ns : ℤ × ℤ) (h : Ns ∉ Set.range plusMap) :
    plusTerm c₀ τ Ns = 0 := by
  obtain ⟨N, s⟩ := Ns
  by_cases hN : N % 4 = 0 ∨ N % 4 = 3
  swap
  · simp only [plusTerm, discPart, hN, ↓reduceIte, zero_mul]
  exfalso
  apply h
  have hd := Int.emod_add_mul_ediv N 4
  obtain ⟨t, rfl | rfl⟩ := Int.even_or_odd' s
  · rcases hN with hN | hN
    · refine ⟨Sum.inl (N / 4 + t ^ 2, 2 * t), Prod.ext ?_ rfl⟩
      show 4 * (N / 4 + t ^ 2) - (2 * t) ^ 2 = N
      linear_combination hd - hN
    · refine ⟨Sum.inr (N / 4 + t ^ 2 - t + 1, 2 * t - 1), Prod.ext ?_ ?_⟩
      · show 4 * (N / 4 + t ^ 2 - t + 1) - (2 * t - 1) ^ 2 = N
        linear_combination hd - hN
      · show 2 * t - 1 + 1 = 2 * t
        ring
  · rcases hN with hN | hN
    · refine ⟨Sum.inr (N / 4 + t ^ 2, 2 * t), Prod.ext ?_ rfl⟩
      show 4 * (N / 4 + t ^ 2) - (2 * t) ^ 2 = N
      linear_combination hd - hN
    · refine ⟨Sum.inl (N / 4 + t ^ 2 + t + 1, 2 * t + 1), Prod.ext ?_ rfl⟩
      show 4 * (N / 4 + t ^ 2 + t + 1) - (2 * t + 1) ^ 2 = N
      linear_combination hd - hN

theorem summable_norm_theta {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun s : ℤ ↦ ‖cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))‖ := by
  have h2 : 0 < (2 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hτ
  refine summable_norm_iff.mpr (((summable_jacobiTheta₂_term_iff 0 (2 * τ)).mpr h2).congr ?_)
  intro s
  simp [jacobiTheta₂_term]

variable (φ : JacobiForm k 1)
  (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (φ.toFun τ z))
include hφ

/-- **The theta decomposition in series form**: `Σ_{(N, s)} c(N) q^{N + s²} = plusP φ τ`. -/
theorem hasSum_plusTerm {τ : ℂ} (hτ : 0 < τ.im) : HasSum (plusTerm c₀ τ) (plusP φ τ) := by
  have hτ' : 0 < (4 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  have hA := hφ (4 * τ) hτ' 0
  have hB := (hφ (4 * τ) hτ' (2 * τ)).mul_left (cexp (2 * π * I * τ))
  refine (plusMap_injective.hasSum_iff (plusTerm_eq_zero_of_not_mem τ)).mp ?_
  refine HasSum.sum ?_ ?_
  · convert hA using 1
    funext ⟨n, r⟩
    simp only [Function.comp_apply, plusTerm, plusMap]
    rw [show discPart c₀ (4 * n - r ^ 2) = jc c₀ n r from jc_discPart c₀ n r]
    congr 2
    push_cast
    ring
  · convert hB using 1
    funext ⟨n, r⟩
    simp only [Function.comp_apply, plusTerm, plusMap]
    rw [show discPart c₀ (4 * n - r ^ 2) = jc c₀ n r from jc_discPart c₀ n r,
      mul_left_comm (cexp _), ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The `s = 0` slice: `N ↦ c(N) q^N` is absolutely summable. -/
theorem summable_norm_discPart {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun N : ℤ ↦ ‖discPart c₀ N * cexp (2 * π * I * (N * τ))‖ := by
  have hn := summable_norm_iff.mpr (hasSum_plusTerm φ hφ hτ).summable
  have := hn.comp_injective (i := fun N : ℤ ↦ (N, (0 : ℤ)))
    (fun a b h ↦ by simpa using h)
  refine this.congr fun N ↦ ?_
  simp [plusTerm]

/-- **`h(τ)θ(τ) = φ(4τ, 0) + q·φ(4τ, 2τ)`**, with `h = Σ c(N) q^N` over `N ≡ 0, 3 (mod 4)` and
`θ(τ) = Σ q^{s²}` (Eichler–Zagier, Theorem 5.4, the theta decomposition read at `z = 0` and
`z = τ′/2`). -/
theorem qser_discPart_mul_theta {τ : ℂ} (hτ : 0 < τ.im) :
    qser (discPart c₀) τ * jacobiTheta (2 * τ) = plusP φ τ := by
  have hsN := summable_norm_discPart φ hφ hτ
  have hh : HasSum (fun N : ℤ ↦ discPart c₀ N * cexp (2 * π * I * (N * τ)))
      (qser (discPart c₀) τ) :=
    (summable_norm_iff (E := ℂ)
      (f := fun N : ℤ ↦ discPart c₀ N * cexp (2 * π * I * (N * τ)))).mp hsN |>.hasSum
  have hθN := summable_norm_theta hτ
  have hθ : HasSum (fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))) (jacobiTheta (2 * τ)) :=
    (summable_norm_iff (E := ℂ)
      (f := fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ)))).mp hθN |>.hasSum
  have hS : Summable fun x : ℤ × ℤ ↦ (discPart c₀ x.1 * cexp (2 * π * I * (x.1 * τ))) *
      cexp (π * I * (x.2 : ℂ) ^ 2 * (2 * τ)) :=
    summable_mul_of_summable_norm (R := ℂ)
      (f := fun N : ℤ ↦ discPart c₀ N * cexp (2 * π * I * (N * τ)))
      (g := fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))) hsN hθN
  have hprod := HasSum.mul (f := fun N : ℤ ↦ discPart c₀ N * cexp (2 * π * I * (N * τ)))
    (g := fun s : ℤ ↦ cexp (π * I * (s : ℂ) ^ 2 * (2 * τ))) hh hθ hS
  have heq : (fun x : ℤ × ℤ ↦ discPart c₀ x.1 * cexp (2 * π * I * (x.1 * τ)) *
      cexp (π * I * (x.2 : ℂ) ^ 2 * (2 * τ))) = plusTerm c₀ τ := by
    funext ⟨N, s⟩
    simp only [plusTerm]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [heq] at hprod
  exact hprod.unique (hasSum_plusTerm φ hφ hτ)

/-- **`h` is holomorphic on `ℍ`**: `h = plusP φ / θ` and `θ(τ) = jacobiTheta(2τ)` has no zeros there. -/
theorem differentiableOn_qser_discPart :
    DifferentiableOn ℂ (qser (discPart c₀)) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ : 0 < τ.im := hτ
  have hU : {τ : ℂ | 0 < τ.im} ∈ nhds τ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ
  have h4 : 0 < (4 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  have h2 : 0 < (2 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hτ
  have hθ0 : jacobiTheta (2 * τ) ≠ 0 := TauCeti.jacobiTheta_two_mul_ne_zero ⟨τ, hτ⟩
  have hA : DifferentiableAt ℂ (fun w : ℂ ↦ φ.toFun (4 * w) 0) τ := by
    have := (φ.holo (4 * τ, 0) h4).comp τ
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ ((4 * w, 0) : ℂ × ℂ)) τ)
    exact this
  have hB : DifferentiableAt ℂ (fun w : ℂ ↦ φ.toFun (4 * w) (2 * w)) τ := by
    have := (φ.holo (4 * τ, 2 * τ) h4).comp τ
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ ((4 * w, 2 * w) : ℂ × ℂ)) τ)
    exact this
  have hP : DifferentiableAt ℂ (plusP φ) τ :=
    hA.add ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * π * I * w)) τ).mul hB)
  have hT : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta (2 * w)) τ :=
    (differentiableAt_jacobiTheta h2).comp τ (by fun_prop)
  refine ((hP.div hT hθ0).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hU] with w hw
  have hθw : jacobiTheta (2 * w) ≠ 0 := TauCeti.jacobiTheta_two_mul_ne_zero ⟨w, hw⟩
  rw [Pi.div_apply, ← qser_discPart_mul_theta φ hφ hw, mul_div_cancel_right₀ _ hθw]

/-! ## The weight `k − ½` law on `Γ₀(4)` -/

open TauCeti CongruenceSubgroup in
/-- **`h` has weight `k − ½` on `Γ₀(4)` with the theta multiplier**: for even `k`, every
`γ ∈ Γ₀(4)` and `z ∈ ℍ`, `h(γz) = j(γ, z)^{2k−1} h(z)` with `j(γ, z) = θ(γz)/θ(z)`
(Eichler–Zagier, Theorem 5.4; Kohnen's plus space at level 4). -/
theorem qser_discPart_smul (hk : Even k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4)
    (z : UpperHalfPlane) :
    qser (discPart c₀) ((γ • z : UpperHalfPlane) : ℂ) =
      thetaAutomorphy γ z ^ (2 * k - 1) * qser (discPart c₀) z := by
  have hj0 : thetaAutomorphy γ z ≠ 0 := thetaAutomorphy_ne_zero γ z
  have hθ0 : jacobiTheta (2 * (z : ℂ)) ≠ 0 := jacobiTheta_two_mul_ne_zero z
  -- `j⁴ = (cz + d)²`
  have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
  have hj4 : thetaAutomorphy γ z ^ 4 = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 2 := by
    calc thetaAutomorphy γ z ^ 4 = (thetaAutomorphy γ z ^ 2) ^ 2 := by ring
      _ = _ := by rw [thetaAutomorphy_sq_eq_kroneckerSym_mul hγ z, mul_pow, hκ, one_mul]
  -- the coordinates of `γ`
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have h4 : (4 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hcoe : ((γ • z : UpperHalfPlane) : ℂ) =
      ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]
  obtain ⟨m, rfl⟩ := hk
  have hDk : ((γ 1 0 : ℂ) * z + γ 1 1) ^ (m + m) = thetaAutomorphy γ z ^ (2 * (m + m)) := by
    rw [show m + m = 2 * m by ring, zpow_mul, show 2 * (2 * m) = 4 * m by ring, zpow_mul,
      zpow_ofNat, zpow_ofNat, hj4]
  have hP : plusP φ ((γ • z : UpperHalfPlane) : ℂ) =
      ((γ 1 0 : ℂ) * z + γ 1 1) ^ (m + m) * plusP φ z := by
    rw [hcoe]
    exact plusP_modular φ hdet h4 z.im_pos
  have e1 := qser_discPart_mul_theta φ hφ (γ • z).im_pos
  have e2 := qser_discPart_mul_theta φ hφ z.im_pos
  rw [jacobiTheta_two_mul_smul, hP, ← e2, hDk] at e1
  have hsplit : thetaAutomorphy γ z ^ (2 * (m + m)) =
      thetaAutomorphy γ z ^ (2 * (m + m) - 1) * thetaAutomorphy γ z := by
    rw [← zpow_add_one₀ hj0, sub_add_cancel]
  apply mul_right_cancel₀ (mul_ne_zero hj0 hθ0)
  rw [e1, hsplit]
  ring

omit hφ in
open TauCeti CongruenceSubgroup in
/-- **The example `φ_{10,1}`**: its `h = q³ + ⋯` has weight `19/2` on `Γ₀(4)` with the theta
multiplier (the plus form matching `Δ·E₆` of weight 18 under Kohnen's isomorphism, not proved
here). -/
theorem qser_phiC0_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : UpperHalfPlane) :
    qser (discPart phiC0) ((γ • z : UpperHalfPlane) : ℂ) =
      thetaAutomorphy γ z ^ (19 : ℤ) * qser (discPart phiC0) z := by
  have := qser_discPart_smul phiTenForm hasSum_jc_phiC0 ⟨5, rfl⟩ hγ z
  norm_num at this
  exact this

end TauTrack.Siegel.PlusSpace
