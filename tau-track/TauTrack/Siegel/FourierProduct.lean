module

public import TauTrack.Siegel.FourierDegreeTwo
public import TauTrack.Siegel.GradedRing

/-!
# The Fourier coefficients of a product, in degree two

For Siegel modular forms `F`, `G` of degree two and weights `k`, `l`, with coefficients
`A(n, r, m) = F.coeff₂ (n, r, m)` and `B = G.coeff₂`:

* `coeff₂_mul`: **`(FG)(t) = ∑_s A(s) B(t − s)`**, a Cauchy product over `ℤ³`. Both expansions
  converge absolutely, so their product can be regrouped by `t = s + u`
  (`HasSum.mul`, `HasSum.prod_fiberwise`), and the coefficients are read off by uniqueness
  (`coeff₂_eq_of_hasSum`).
* `coeff₂_nonneg_of_ne_zero`: a non-zero coefficient sits at `n, m ≥ 0`, `r² ≤ 4nm` (the matrix
  `(2n r; r 2m)` is positive semidefinite).
* `coeff₂_mul_eq_sum`: **the convolution is finite**: `s` runs over the box `0 ≤ s₁ ≤ n`,
  `0 ≤ s₃ ≤ m`, `|s₂| ≤ n + m`. So every coefficient of a product is a finite sum, which is how
  the script `scripts/numerics/siegel_spinor_pencil.py` computes the Igusa monomials.

This is stage A of the route to Siegel eigenvalues as theorems (`docs/SIEGEL-EIGEN-ROUTE.md`).
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace TauTrack.Siegel

variable {k l : ℤ}

theorem qexp_add (s u : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    qexp s Z * qexp u Z = qexp (s + u) Z := by
  rw [qexp, qexp, qexp, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- `(t, s) ↦ (s, t − s)`, the regrouping of a Cauchy product by `t = s + u`. -/
def convEquiv : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) where
  toFun x := (x.2, x.1 - x.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- **Cauchy product over `ℤ³`, regrouped by `t = s + u`.** For absolutely summable expansions
`∑ a(s) q(s) = A`, `∑ b(u) q(u) = B` with `q(s)q(u) = q(s + u)`, `q ≠ 0`:
`∑_t (∑_s a(s) b(t − s)) q(t) = AB`. -/
theorem hasSum_cauchy {a b q : ℤ × ℤ × ℤ → ℂ} (hq : ∀ s u, q s * q u = q (s + u))
    (hq0 : ∀ t, q t ≠ 0) {A B : ℂ} (hA : HasSum (fun s ↦ a s * q s) A)
    (hB : HasSum (fun s ↦ b s * q s) B) (hAn : Summable fun s ↦ ‖a s * q s‖)
    (hBn : Summable fun s ↦ ‖b s * q s‖) :
    HasSum (fun t ↦ (∑' s, a s * b (t - s)) * q t) (A * B) := by
  have hpair : Summable fun x : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) ↦ (a x.1 * q x.1) * (b x.2 * q x.2) :=
    summable_mul_of_summable_norm (f := fun s ↦ a s * q s) (g := fun s ↦ b s * q s) hAn hBn
  have hprod := HasSum.mul (f := fun s ↦ a s * q s) (g := fun s ↦ b s * q s) hA hB hpair
  set P : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → ℂ := fun x ↦ (a x.1 * q x.1) * (b x.2 * q x.2) with hP
  have h : HasSum (P ∘ convEquiv) (A * B) := (Equiv.hasSum_iff convEquiv).mpr hprod
  have he : P ∘ convEquiv = fun x ↦ (a x.2 * b (x.1 - x.2)) * q x.1 := by
    funext x
    have hx : q x.1 = q x.2 * q (x.1 - x.2) := by rw [hq]; simp
    simp only [Function.comp_apply, hP, convEquiv, Equiv.coe_fn_mk]
    rw [hx]
    ring
  rw [he] at h
  refine h.prod_fiberwise fun t ↦ ?_
  have hs : Summable fun s ↦ (a s * b (t - s)) * q t := h.summable.prod_factor t
  have hs' : Summable fun s ↦ a s * b (t - s) := by
    have := hs.mul_right (q t)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ (hq0 t)] using this
  exact hs'.hasSum.mul_right (q t)

theorem qexp_ne_zero (t : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : qexp t Z ≠ 0 :=
  Complex.exp_ne_zero _

theorem SiegelModularForm.summable_norm_coeff₂ (F : SiegelModularForm (Fin 2) k)
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    Summable fun s ↦ ‖F.coeff₂ s * qexp s Z.1‖ := by
  have h' := (F.summable_norm_fourier Z.2).comp_injective triMatrix_injective
  refine h'.congr fun s ↦ ?_
  simp only [Function.comp_apply, SiegelModularForm.coeff₂]
  rw [cexp_fpair_triMatrix s Z.2.1]

/-- **The coefficients of a product are the Cauchy product of the coefficients.** -/
theorem SiegelModularForm.coeff₂_mul (F : SiegelModularForm (Fin 2) k)
    (G : SiegelModularForm (Fin 2) l) (t : ℤ × ℤ × ℤ) :
    (F.mul G).coeff₂ t = ∑' s, F.coeff₂ s * G.coeff₂ (t - s) := by
  refine (F.mul G).coeff₂_eq_of_hasSum
    (b := fun t ↦ ∑' s, F.coeff₂ s * G.coeff₂ (t - s)) (fun Z ↦ ?_) t
  have h := hasSum_cauchy (fun s u ↦ qexp_add s u Z.1) (fun t ↦ qexp_ne_zero t Z.1)
    (F.hasSum_coeff₂ Z) (G.hasSum_coeff₂ Z) (F.summable_norm_coeff₂ Z) (G.summable_norm_coeff₂ Z)
  simpa only [SiegelModularForm.coe_mul, Pi.mul_apply] using h

/-- A non-zero coefficient sits at a positive semidefinite `(2n r; r 2m)`. -/
theorem SiegelModularForm.coeff₂_nonneg_of_ne_zero (F : SiegelModularForm (Fin 2) k)
    {t : ℤ × ℤ × ℤ} (h : F.coeff₂ t ≠ 0) :
    0 ≤ t.1 ∧ 0 ≤ t.2.2 ∧ t.2.1 ^ 2 ≤ 4 * t.1 * t.2.2 := by
  have hP := F.posSemidef_of_coeff_ne_zero h
  obtain ⟨n, r, m⟩ := t
  have key : ∀ a b : ℝ, 0 ≤ 2 * n * a ^ 2 + 2 * r * a * b + 2 * m * b ^ 2 := by
    intro a b
    have := hP.dotProduct_mulVec_nonneg ![a, b]
    simp [triMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at this
    nlinarith [this]
  have h0 := key 1 0
  have h1 := key 0 1
  have h2 := key (2 * m) (-r)
  have h3 := key r (-2 * n)
  have h4 := key 1 1
  have h5 := key 1 (-1)
  have hn : (0 : ℝ) ≤ n := by linarith
  have hm : (0 : ℝ) ≤ m := by linarith
  have hr : (r : ℝ) ^ 2 ≤ 4 * n * m := by
    rcases hm.lt_or_eq with hm' | hm'
    · nlinarith
    · rcases hn.lt_or_eq with hn' | hn'
      · rw [← hm'] at h3 ⊢; nlinarith
      · rw [← hm'] at h4 h5 ⊢; rw [← hn'] at h4 h5 ⊢
        have : (r : ℝ) = 0 := by linarith
        rw [this]; norm_num
  exact ⟨by exact_mod_cast hn, by exact_mod_cast hm, by exact_mod_cast hr⟩

/-- The box that holds every `s` with `A(s)B(t − s) ≠ 0`. -/
def convBox (t : ℤ × ℤ × ℤ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (0, -(t.1 + t.2.2), 0) (t.1, t.1 + t.2.2, t.2.2)

theorem mem_convBox_of_ne_zero (F : SiegelModularForm (Fin 2) k)
    (G : SiegelModularForm (Fin 2) l) {t s : ℤ × ℤ × ℤ}
    (h : F.coeff₂ s * G.coeff₂ (t - s) ≠ 0) : s ∈ convBox t := by
  obtain ⟨h1, h2, h3⟩ := F.coeff₂_nonneg_of_ne_zero (left_ne_zero_of_mul h)
  obtain ⟨g1, g2, g3⟩ := G.coeff₂_nonneg_of_ne_zero (right_ne_zero_of_mul h)
  simp only [Prod.fst_sub, Prod.snd_sub] at g1 g2 g3
  have ha : 4 * s.1 * s.2.2 ≤ (s.1 + s.2.2) ^ 2 := by nlinarith [sq_nonneg (s.1 - s.2.2)]
  have hb : (s.1 + s.2.2) ^ 2 ≤ (t.1 + t.2.2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hr' := abs_le_of_sq_le_sq' (h3.trans (ha.trans hb)) (by linarith)
  rw [convBox, Finset.mem_Icc]
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  simp only at *
  exact ⟨⟨h1, hr'.1, h2⟩, ⟨by linarith, hr'.2, by linarith⟩⟩

/-- **The coefficients of a product are a finite sum** over `convBox t`. -/
theorem SiegelModularForm.coeff₂_mul_eq_sum (F : SiegelModularForm (Fin 2) k)
    (G : SiegelModularForm (Fin 2) l) (t : ℤ × ℤ × ℤ) :
    (F.mul G).coeff₂ t = ∑ s ∈ convBox t, F.coeff₂ s * G.coeff₂ (t - s) := by
  rw [F.coeff₂_mul G t]
  exact tsum_eq_sum fun s hs ↦ by
    by_contra h
    exact hs (mem_convBox_of_ne_zero F G h)

end TauTrack.Siegel
