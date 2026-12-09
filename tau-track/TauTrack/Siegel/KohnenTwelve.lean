module

public import TauTrack.Siegel.JacobiDimTwelve
public import TauTrack.Siegel.KohnenTen

/-!
# `χ₁₂` is a Hecke eigenform

The argument of `KohnenTen.lean` at weight 12. The first Fourier–Jacobi coefficient of `T(p)χ₁₂`
is a Jacobi cusp form of weight 12 and index 1 whose coefficients are Kohnen's operator on
`c₀ = c₀^{φ_{12,1}}` plus `(p¹¹ + p¹⁰) c₀` (`heckeRHS_maassA_one`, generic in `k`), so by
`J^cusp_{12,1} = ℂ φ_{12,1}` (`JacobiDimTwelve.lean`) they are a multiple of `c₀`.

* **`kohnenEigen_phiTwelveC0`**: `c₀(p²N) + (−N/p) p¹⁰ c₀(N) + p²¹ c₀(N/p²) = a_p c₀(N)` with
  `a_p = c₀(3p²) + (−3/p) p¹⁰`.
* **`hecke_chiTwelveLift_eigen`**: **`T(p)χ₁₂ = (c₀(3p²) + (−3/p) p¹⁰ + p¹⁰ + p¹¹) χ₁₂`** for every
  prime `p`.

`a_p` is the eigenvalue of `Δ E₁₀`, the weight-22 newform attached to `φ_{12,1}` by the
Shimura–Kohnen correspondence: `a_2 = c₀(12) − 2¹⁰ = 736 − 1024 = −288`, and
`λ_2 = −288 + 1024 + 2048 = 2784` (numerics, not in Lean). Credits: Maass (1979), Andrianov (1979),
Eichler–Zagier (1985) §6, Kohnen (1980).
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel

/-- **The Saito–Kurokawa eigenvalue of `χ₁₂`**, given that `c₀` is Kohnen-eigen at `p`. -/
theorem hecke_chiTwelveLift {p : ℕ} [NeZero p] (hp : p.Prime) (a : ℂ)
    (hK : KohnenEigen p 12 (discPart phiTwelveC0) a) :
    hecke 12 p chiTwelveLift =
      (a + (p : ℂ) ^ (12 - 1 : ℤ) + (p : ℂ) ^ (12 - 2 : ℤ)) • chiTwelveLift :=
  hecke_maassLiftOfCusp hp _ _ _ _ _ a hK

/-- `c₀'(N)`: Kohnen's `T(p²)` on `c₀ = c₀^{φ_{12,1}}` at `N`, plus `(p¹¹ + p¹⁰) c₀(N)`; the
coefficients of the first Fourier–Jacobi coefficient of `T(p)χ₁₂`. -/
noncomputable def kohnenTwelve (p : ℕ) (N : ℤ) : ℂ :=
  discPart phiTwelveC0 ((p : ℤ) ^ 2 * N) +
    (kronDisc (-N) p : ℂ) * (p : ℂ) ^ ((12 : ℤ) - 2) * discPart phiTwelveC0 N +
    (p : ℂ) ^ (2 * (12 : ℤ) - 3) *
      (if (p : ℤ) ^ 2 ∣ N then discPart phiTwelveC0 (N / (p : ℤ) ^ 2) else 0) +
    ((p : ℂ) ^ ((12 : ℤ) - 1) + (p : ℂ) ^ ((12 : ℤ) - 2)) * discPart phiTwelveC0 N

/-- **The first Fourier–Jacobi coefficient of `T(p)χ₁₂`** has coefficients `c₀'(4n − r²)`. -/
theorem coeff_hecke_chiTwelveLift_one {p : ℕ} [NeZero p] (hp : p.Prime) (n r : ℤ) :
    (hecke 12 p chiTwelveLift).coeff (fjMatrix 1 n r) = jc (kohnenTwelve p) n r := by
  have e : (hecke 12 p chiTwelveLift).coeff (fjMatrix 1 n r) =
      (hecke 12 p chiTwelveLift).coeff₂ (n, r, 1) := rfl
  rw [e, coeff₂_hecke_eq_heckeRHS hp,
    show chiTwelveLift.coeff₂ = maassG 12 (discPart phiTwelveC0) from funext coeff₂_chiTwelveLift, heckeRHS_maassG_one hp _ _ (discPart_neg phiTwelveC0_nonpos),
    heckeRHS_maassA_one hp _ _ (discSupported_discPart _)]
  rfl

theorem kohnenTwelve_nonpos (p : ℕ) : ∀ N ≤ 0, kohnenTwelve p N = 0 := by
  intro N hN
  have hz := discPart_neg phiTwelveC0_nonpos
  have hp2 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
  unfold kohnenTwelve
  rw [hz _ (mul_nonpos_of_nonneg_of_nonpos hp2 hN), hz N hN]
  split_ifs with h
  · rcases eq_or_lt_of_le hp2 with h0 | h0
    · rw [← h0, Int.ediv_zero, hz 0 le_rfl]; simp
    · rw [hz _ (Int.ediv_nonpos_of_nonpos_of_neg hN h0)]; simp
  · simp

/-- **Dimension one applied to `T(p)χ₁₂`**: `c₀' = c₀'(3) · c₀`. -/
theorem kohnenTwelve_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∀ N, N % 4 = 0 ∨ N % 4 = 3 → kohnenTwelve p N = kohnenTwelve p 3 * phiTwelveC0 N := by
  refine jacobi_twelve_one_eq ((hecke 12 p chiTwelveLift).fourierJacobi 1) (fun τ hτ z ↦ ?_)
    (kohnenTwelve_nonpos p)
  have h := hasSum_fjCoeff (hecke 12 p chiTwelveLift) 1 hτ z
  simp only [coeff_hecke_chiTwelveLift_one hp] at h
  exact h

/-- **Kohnen's relation for `φ_{12,1}`**, at every prime. -/
theorem kohnenEigen_phiTwelveC0 {p : ℕ} [NeZero p] (hp : p.Prime) :
    KohnenEigen p 12 (discPart phiTwelveC0)
      (kohnenTwelve p 3 - (p : ℂ) ^ ((12 : ℤ) - 1) - (p : ℂ) ^ ((12 : ℤ) - 2)) := by
  intro N hN
  have h := kohnenTwelve_eq hp N hN
  have hd : discPart phiTwelveC0 N = phiTwelveC0 N := by unfold discPart; rw [if_pos hN]
  generalize kohnenTwelve p 3 = K at h ⊢
  unfold kohnenTwelve at h
  rw [hd] at h ⊢
  linear_combination h

/-- **`T(p)χ₁₂ = c₀'(3) χ₁₂`** for every prime `p`. -/
theorem hecke_chiTwelveLift_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke 12 p chiTwelveLift = kohnenTwelve p 3 • chiTwelveLift := by
  rw [hecke_chiTwelveLift hp _ (kohnenEigen_phiTwelveC0 hp), sub_sub, add_assoc, sub_add_cancel]

theorem kohnenTwelve_three {p : ℕ} (hp : p.Prime) :
    kohnenTwelve p 3 = phiTwelveC0 ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ 10 +
      (p : ℂ) ^ 10 + (p : ℂ) ^ 11 := by
  have h2 : 2 ≤ p := hp.two_le
  have hndvd : ¬ (p : ℤ) ^ 2 ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast h2
      nlinarith
    omega
  have hm : ((p : ℤ) ^ 2 * 3) % 4 = 0 ∨ ((p : ℤ) ^ 2 * 3) % 4 = 3 := by
    rcases sq_mod_four (p : ℤ) with h | h <;> omega
  unfold kohnenTwelve
  rw [if_neg hndvd]
  simp only [discPart, if_pos hm, show (3 : ℤ) % 4 = 3 by norm_num, or_true, ite_true,
    phiTwelveC0_three]
  norm_num
  ring

/-- **The Saito–Kurokawa eigenvalue of `χ₁₂`**, unconditionally:
`T(p)χ₁₂ = (c₀(3p²) + (−3/p) p¹⁰ + p¹⁰ + p¹¹) χ₁₂`. -/
theorem hecke_chiTwelveLift_eigen {p : ℕ} [NeZero p] (hp : p.Prime) :
    hecke 12 p chiTwelveLift = (phiTwelveC0 ((p : ℤ) ^ 2 * 3) +
      (kronDisc (-3) p : ℂ) * (p : ℂ) ^ 10 + (p : ℂ) ^ 10 + (p : ℂ) ^ 11) • chiTwelveLift := by
  rw [hecke_chiTwelveLift_eq hp, kohnenTwelve_three hp]

end TauTrack.Siegel
