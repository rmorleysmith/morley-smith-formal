module

public import TauTrack.PsiRankinSelberg.RankinHecke
public import TauTrack.Zeta12.TateGlobal

/-!
# Stage 6: the analytic sign is Tate's root number

S69 stage 6 (`docs/S69-RANKIN-SELBERG-P.md`).

Hecke's functional equation has the shape `Λ(ψ, 4 − s) = W · Λ(ψ̄, s)`, and Tate's global formula
computes `W = W_∞ · χ_u(12) · τ(χ_f)/√144 = −1` from the global Gauss sum `τ = −12`
(`Zeta12.TateGlobal.tateW_eq`). Here both sides meet.

* **`ψ̄` gives the same function.** The coefficients of `L_RS` are real: `aₙ b̄ₙ = cₙ(g) bₙ` is an
  integer (`abCoeff_conj`; `h` lives on `n ≡ 5 (12)`, where `b` vanishes), and `η(m)m³` is real
  (`sqEta_conj`). So `Λ_ψ̄(t) := \overline{Λ_ψ(t̄)}` equals `Λ_ψ(t)`: on `Re t > 7/2` from the
  Dirichlet series and the real Gamma factors (`completedRSbar_eq_of_re`), everywhere by the identity
  theorem (`completedRSbar_eq`).
* **The sign** (`completedRS_four_sub_tateW`):
  `Λ_ψ(4 − t) = W · Λ_ψ̄(t)` with `W = tateW i τ(χ_f)`, Tate's root number, for every `t`; the same
  for the other conventions `s = −i` and `χ̄_f` (`completedRS_four_sub_tateW_all`).

So the root number found analytically, by unfolding the dual Rankin–Selberg integral at the two cusp
orbits of `Γ₀(144)` (stage 5(c)), is the root number given by the Gauss sum of the finite part
`χ_f` of `ψ` and its infinity type (S68).
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm
open scoped Real ComplexConjugate MatrixGroups ModularForm LSeries.notation

namespace TauTrack.PsiRankinSelberg.RankinTate

open TauTrack TauTrack.PsiRankinSelberg ShimuraInputs F1Form F1Shifts Eta26Form EisensteinDual DualSign RankinL

/-! ### Real coefficients -/

theorem abCoeff_conj (n : ℕ) : conj (abCoeff n) = abCoeff n := by
  have h : abCoeff n = (qExpansion 1 f1G).coeff n * conj ((qExpansion 1 eta26Form).coeff n) :=
    (coeff_g_mul_eta26 n).symm
  rw [h, coeff_f1G, qExpansion_eta26Form_coeff]
  simp only [map_mul, map_intCast]

theorem etaShimura_natCast_conj (k : ℕ) :
    conj (etaShimura (k : ZMod 144) : ℂ) = etaShimura (k : ZMod 144) := by
  rw [show ((k : ℕ) : ZMod 144) = (((k : ℕ) : ℤ) : ZMod 144) by simp, etaShimura_intCast]
  split_ifs
  · simp
  · simp [chiFour]

theorem sqEta_conj (n : ℕ) : conj (sqEta n) = sqEta n := by
  rw [sqEta]
  split_ifs
  · rw [map_mul (starRingEnd ℂ), etaShimura_natCast_conj, map_pow, map_natCast (starRingEnd ℂ)]
  · simp

theorem rsCoeff_conj (n : ℕ) : conj (rsCoeff n) = rsCoeff n := by
  rw [rsCoeff, LSeries.convolution_def]
  simp only [map_sum, map_mul, sqEta_conj, abCoeff_conj]

/-! ### Conjugating the completed function -/

theorem conj_ofReal_cpow_conj {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    conj ((x : ℂ) ^ conj z) = (x : ℂ) ^ z := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx]; exact Real.pi_pos.ne), conj_ofReal,
    conj_conj]

theorem conj_LSeries_conj (f : ℕ → ℂ) (t : ℂ) :
    conj (LSeries f (conj t)) = LSeries (fun n ↦ conj (f n)) t := by
  rw [LSeries, LSeries, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
    show ((n : ℂ)) = ((n : ℝ) : ℂ) by norm_cast, conj_ofReal_cpow_conj (Nat.cast_nonneg n)]

/-- `Λ_ψ̄(t) = \overline{Λ_ψ(t̄)}`, the completed function of the dual character. -/
noncomputable def completedRSbar (t : ℂ) : ℂ := conj (completedRS (conj t))

theorem differentiable_completedRSbar : Differentiable ℂ completedRSbar := by
  intro t
  have h : completedRSbar = conj ∘ completedRS ∘ conj := rfl
  rw [h, differentiableAt_conj_conj_iff]
  exact differentiable_completedRS _

theorem completedRSbar_eq_of_re {t : ℂ} (ht : 7 / 2 < t.re) : completedRSbar t = completedRS t := by
  have ht' : 7 / 2 < (conj t).re := by rwa [conj_re]
  rw [completedRSbar, completedRS_eq ht', completedRS_eq ht]
  have e144 : (144 : ℂ) = ((144 : ℝ) : ℂ) := by norm_num
  have h1 : conj ((144 : ℂ) ^ (conj t - 1)) = (144 : ℂ) ^ (t - 1) := by
    rw [e144, show conj t - 1 = conj (t - 1) by simp, conj_ofReal_cpow_conj (by norm_num)]
  have h2 : conj ((π : ℂ) ^ (1 - conj t)) = (π : ℂ) ^ (1 - t) := by
    rw [show 1 - conj t = conj (1 - t) by simp, conj_ofReal_cpow_conj Real.pi_pos.le]
  have h3 : conj (((4 * π : ℝ) : ℂ) ^ (-conj t)) = ((4 * π : ℝ) : ℂ) ^ (-t) := by
    rw [show -conj t = conj (-t) by simp, conj_ofReal_cpow_conj (by positivity)]
  have h4 : conj (Gamma (conj t - 1)) = Gamma (t - 1) := by
    rw [show conj t - 1 = conj (t - 1) by simp, Gamma_conj, conj_conj]
  have h5 : conj (Gamma (conj t)) = Gamma t := by rw [Gamma_conj, conj_conj]
  have h6 : conj (LSeries rsCoeff (conj t)) = LSeries rsCoeff t := by
    rw [conj_LSeries_conj]
    simp only [rsCoeff_conj]
  simp only [map_mul, map_ofNat, h1, h2, h3, h4, h5, h6]

/-- **`Λ_ψ̄ = Λ_ψ`** everywhere. -/
theorem completedRSbar_eq (t : ℂ) : completedRSbar t = completedRS t :=
  eq_of_eq_on_re_gt differentiable_completedRSbar differentiable_completedRS (7 / 2)
    (fun _ h ↦ completedRSbar_eq_of_re h) t

/-! ### The sign is Tate's -/

/-- **Stage 6**: `Λ(ψ, 4 − t) = W · Λ(ψ̄, t)` for every `t`, with `W` Tate's global root number
`W_∞ · χ_u(12) · τ(χ_f)/√144` (`Zeta12.TateGlobal.tateW`, convention `s = i`). -/
theorem completedRS_four_sub_tateW (t : ℂ) :
    completedRS (4 - t) =
      Zeta12.TateGlobal.tateW I (Zeta12.TateGlobal.gaussGlobal Zeta12.TateGlobal.w24) *
        completedRSbar t := by
  rw [completedRS_four_sub, completedRSbar_eq, Zeta12.TateGlobal.tateW_eq.1]
  ring

/-- The same in all four conventions of `TateGlobal` (`s = ±i`, `χ_f` or `χ̄_f`). -/
theorem completedRS_four_sub_tateW_all (t : ℂ) :
    let W := Zeta12.TateGlobal.tateW
    let τ := Zeta12.TateGlobal.gaussGlobal Zeta12.TateGlobal.w24
    let τ' := Zeta12.TateGlobal.gaussGlobalBar Zeta12.TateGlobal.w24
    completedRS (4 - t) = W I τ * completedRSbar t ∧
      completedRS (4 - t) = W (-I) τ * completedRSbar t ∧
      completedRS (4 - t) = W I τ' * completedRSbar t ∧
      completedRS (4 - t) = W (-I) τ' * completedRSbar t := by
  intro W τ τ'
  obtain ⟨h1, h2, h3, h4⟩ := Zeta12.TateGlobal.tateW_eq
  simp only [W, τ, τ', h1, h2, h3, h4, completedRS_four_sub, completedRSbar_eq, neg_one_mul,
    and_self]

end TauTrack.PsiRankinSelberg.RankinTate
