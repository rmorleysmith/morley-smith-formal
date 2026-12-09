module

public import TauTrack.Siegel.FourierSeriesForm
public import TauTrack.Siegel.MaassHecke
public import TauTrack.Siegel.JacobiVForm
public import TauTrack.Siegel.JacobiModular
public import TauTrack.Siegel.Generation

/-!
# The Maass lift (S66, stage B1)

Let `φ` be a Jacobi form of even weight `k` and index `1` whose Fourier coefficients are
`c(n, r) = c₀(4n − r²)`, with `c₀(N) = 0` for `N ≤ 0` (a cusp form) and `c₀` of polynomial growth.
Then

  `V φ (Z) = ∑_{m ≥ 1} (V_m φ)(τ, z) e^{2πi m τ'}
          = ∑ A(n, r, m) e^{2πi(nτ + rz + mτ')}`,   `A(n, r, m) = Σ_{d ∣ (n,r,m)} d^{k−1} c₀((4nm − r²)/d²)`

is a Siegel modular form of degree two and weight `k` (`maassLift`), with coefficients
`maassG k c₀` (`coeff₂_maassLift`). This is Maass's lift (Maass 1979; Eichler–Zagier §6). With
`hecke_eq_smul_of_maass` (D′) it is a `T(p)`-eigenform with eigenvalue `a + p^{k−1} + p^{k−2}`
as soon as `c₀` is a Kohnen `T(p²)`-eigenvector with eigenvalue `a` (`hecke_maassLift`).

## The proof

* Analysis (`FourierSeriesForm.lean`): the coefficients are supported on `n, m > 0`, `4nm > r²`
  (`psdSupported_maassG`) and grow polynomially (`polyBounded_maassG`), so the series is
  holomorphic and bounded at infinity.
* Translations: the series is a Fourier series in `Z`.
* `GL₂(ℤ)`: `A` depends only on the content and the discriminant of the binary form `(n, r, m)`,
  both `GL₂(ℤ)`-invariant, and on the sign of `n`, which `GL₂(ℤ)` keeps on definite forms
  (`maassG_conjT`).
* The embedded `S = (0 −1; 1 0)` acting on `τ`: grouping by `m` gives the Fourier–Jacobi expansion
  `∑_m (V_m φ)(τ, z) e^{2πimτ'}` (`hasSum_fj_lift`, via `coefV_eq_maassG`), and each `V_m φ` is a
  Jacobi form of index `m` (`JacobiForm.V`), whose factor `e^{2πim z²/τ}` cancels the shift
  `τ' ↦ τ' − z²/τ` (`slash_S1_fser`).
* `J = S₁ W S₁ W` with `W` the swap `τ ↔ τ'` (`gJ_eq`), and `W ∈ GL₂(ℤ)`. So the series is invariant
  under `J`, the translations and `GL₂(ℤ)`, which generate `Sp₄(ℤ)` (`standardSubgroup_eq_top`).

Credits: Maass (1979); Eichler–Zagier, *The theory of Jacobi forms* (1985), §6; Andrianov; the
generation of `Sp₄(ℤ)` used here is Hua–Reiner's (our `Generation.lean`).
-/

@[expose] public section

open Matrix Complex
open scoped Real ComplexOrder

namespace TauTrack.Siegel

variable {k : ℤ} {c₀ : ℤ → ℂ}

/-! ## Support and growth of the Maass coefficients -/

theorem maassG_eq_zero_of_disc_nonpos (hneg : ∀ N ≤ 0, c₀ N = 0) {t : ℤ × ℤ × ℤ}
    (h : disc3 t ≤ 0) : maassG k c₀ t = 0 := by
  unfold maassG
  split_ifs
  · exact maassA_eq_zero_of_disc_nonpos k hneg h
  · rfl

theorem pos_of_maassG_ne_zero (hneg : ∀ N ≤ 0, c₀ N = 0) {t : ℤ × ℤ × ℤ}
    (h : maassG k c₀ t ≠ 0) : 0 < t.1 ∧ 0 < t.2.2 ∧ 0 < disc3 t := by
  have hn : 0 < t.1 := by
    by_contra hn
    exact h (by unfold maassG; rw [if_neg hn])
  have hD : 0 < disc3 t := by
    by_contra hD
    exact h (maassG_eq_zero_of_disc_nonpos hneg (not_lt.mp hD))
  refine ⟨hn, ?_, hD⟩
  unfold disc3 at hD
  by_contra hm
  push_neg at hm
  nlinarith [sq_nonneg t.2.1]

theorem psdSupported_maassG (hneg : ∀ N ≤ 0, c₀ N = 0) : PSDSupported (maassG k c₀) := by
  intro t h
  obtain ⟨hn, hm, hD⟩ := pos_of_maassG_ne_zero hneg h
  unfold disc3 at hD
  exact ⟨hn.le, hm.le, by linarith⟩

theorem cont3_le {t : ℤ × ℤ × ℤ} (hn : 0 < t.1) : (cont3 t : ℤ) ≤ t.1 := by
  have h : (cont3 t : ℤ) ∣ t.1 := (dvd_cont3_iff.mp dvd_rfl).1
  exact Int.le_of_dvd hn h

theorem polyBounded_maassG (hk : 1 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) :
    PolyBounded (maassG k c₀) := by
  obtain ⟨C, K, hC⟩ := hpoly
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp at h
    exact (norm_nonneg _).trans h
  refine ⟨C, 1 + (k - 1).toNat + 2 * K, fun t ↦ ?_⟩
  by_cases h0 : maassG k c₀ t = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨hn, hm, hD⟩ := pos_of_maassG_ne_zero hneg h0
  obtain ⟨n, r, m⟩ := t
  simp only at hn hm hD ⊢
  have hcont := cont3_le (t := (n, r, m)) hn
  have hG : maassG k c₀ (n, r, m) = maassA k c₀ (n, r, m) := by
    unfold maassG; rw [if_pos hn]
  rw [hG, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n),
    abs_of_pos (by exact_mod_cast hm : (0 : ℝ) < m)]
  set X : ℝ := 1 + n + m with hX
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hDle : (disc3 (n, r, m) : ℝ) + 1 ≤ X ^ 2 := by
    have : ((disc3 (n, r, m) : ℤ) : ℝ) = 4 * n * m - r ^ 2 := by simp [disc3]
    rw [this, hX]
    nlinarith [sq_nonneg (r : ℝ), sq_nonneg ((n : ℝ) - m)]
  have hterm : ∀ d ∈ (cont3 (n, r, m)).divisors,
      ‖(d : ℂ) ^ (k - 1) * c₀ (disc3 (n, r, m) / (d : ℤ) ^ 2)‖ ≤
        X ^ (k - 1).toNat * (C * (X ^ 2) ^ K) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdc : d ≤ cont3 (n, r, m) := Nat.divisor_le hd
    have hdX : (d : ℝ) ≤ X := by
      have : ((d : ℤ) : ℝ) ≤ n := by
        have : (d : ℤ) ≤ n := le_trans (by exact_mod_cast hdc) hcont
        exact_mod_cast this
      push_cast at this
      linarith [show (0 : ℝ) < m from by exact_mod_cast hm]
    rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · have e : (k - 1) = ((k - 1).toNat : ℤ) := (Int.toNat_of_nonneg (by linarith)).symm
      rw [e, zpow_natCast, norm_pow, Complex.norm_natCast]
      exact pow_le_pow_left₀ (by positivity) hdX _
    · refine (hC _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ K) hC0)
      have hd2 : (0 : ℤ) < (d : ℤ) ^ 2 := by positivity
      have hq0 : 0 ≤ disc3 (n, r, m) / (d : ℤ) ^ 2 := Int.ediv_nonneg hD.le hd2.le
      have hq : disc3 (n, r, m) / (d : ℤ) ^ 2 ≤ disc3 (n, r, m) := Int.ediv_le_self _ hD.le
      have hq' : ((disc3 (n, r, m) / (d : ℤ) ^ 2 : ℤ) : ℝ) ≤ (disc3 (n, r, m) : ℝ) := by
        exact_mod_cast hq
      rw [abs_of_nonneg (by exact_mod_cast hq0)]
      linarith
  unfold maassA
  calc ‖∑ d ∈ (cont3 (n, r, m)).divisors, (d : ℂ) ^ (k - 1) * c₀ (disc3 (n, r, m) / (d : ℤ) ^ 2)‖
      ≤ ∑ d ∈ (cont3 (n, r, m)).divisors,
          ‖(d : ℂ) ^ (k - 1) * c₀ (disc3 (n, r, m) / (d : ℤ) ^ 2)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ (cont3 (n, r, m)).divisors, X ^ (k - 1).toNat * (C * (X ^ 2) ^ K) :=
        Finset.sum_le_sum hterm
    _ = (cont3 (n, r, m)).divisors.card * (X ^ (k - 1).toNat * (C * (X ^ 2) ^ K)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ X * (X ^ (k - 1).toNat * (C * (X ^ 2) ^ K)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (cont3 (n, r, m)).divisors.card ≤ cont3 (n, r, m) := Nat.card_divisors_le_self _
        have h2 : ((cont3 (n, r, m) : ℤ) : ℝ) ≤ n := by exact_mod_cast hcont
        have h3 : ((cont3 (n, r, m)).divisors.card : ℝ) ≤ cont3 (n, r, m) := by exact_mod_cast h1
        push_cast at h2
        linarith [show (0 : ℝ) < m from by exact_mod_cast hm]
    _ = C * X ^ (1 + (k - 1).toNat + 2 * K) := by ring

/-! ## `GL₂(ℤ)` -/

theorem disc3_conjT (U : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ × ℤ × ℤ) :
    disc3 (conjT U t) = U.det ^ 2 * disc3 t := by
  simp only [disc3, conjT, Matrix.det_fin_two]
  ring

theorem dvd3_conjT {d : ℤ} {t : ℤ × ℤ × ℤ} (h : Dvd3 d t) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    Dvd3 d (conjT U t) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  simp only [Dvd3, conjT, ha, hb, hc]
  exact ⟨⟨a * U 0 0 ^ 2 + b * U 0 0 * U 1 0 + c * U 1 0 ^ 2, by ring⟩,
    ⟨2 * a * U 0 0 * U 0 1 + b * (U 0 0 * U 1 1 + U 0 1 * U 1 0) + 2 * c * U 1 0 * U 1 1, by ring⟩,
    ⟨a * U 0 1 ^ 2 + b * U 0 1 * U 1 1 + c * U 1 1 ^ 2, by ring⟩⟩

theorem cont3_conjT {U V : Matrix (Fin 2) (Fin 2) ℤ} (hUV : U * V = 1) (t : ℤ × ℤ × ℤ) :
    cont3 (conjT U t) = cont3 t := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h := dvd3_conjT (dvd_cont3_iff.mp (dvd_refl (cont3 (conjT U t)))) V
    rw [conjT_mul, hUV, conjT_one] at h
    exact dvd_cont3_iff.mpr h
  · exact dvd_cont3_iff.mpr (dvd3_conjT (dvd_cont3_iff.mp dvd_rfl) U)

theorem det_sq_eq_one {U V : Matrix (Fin 2) (Fin 2) ℤ} (hUV : U * V = 1) : U.det ^ 2 = 1 := by
  have h : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1 <;> rw [h1] <;> norm_num

theorem pos_conjT {U V : Matrix (Fin 2) (Fin 2) ℤ} (hUV : U * V = 1) {t : ℤ × ℤ × ℤ}
    (hn : 0 < t.1) (hD : 0 < disc3 t) : 0 < (conjT U t).1 := by
  have hdet := det_sq_eq_one hUV
  obtain ⟨n, r, m⟩ := t
  simp only [conjT, disc3, Matrix.det_fin_two] at *
  set a := U 0 0
  set c := U 1 0
  have key : 4 * n * (n * a ^ 2 + r * a * c + m * c ^ 2) =
      (2 * n * a + r * c) ^ 2 + (4 * n * m - r ^ 2) * c ^ 2 := by ring
  by_cases hc : c = 0
  · have ha : a ≠ 0 := by
      intro ha
      rw [ha, hc] at hdet
      simp at hdet
    rw [hc]
    have : 0 < a ^ 2 := by positivity
    nlinarith
  · have : 0 < c ^ 2 := by positivity
    have h4 : 0 < 4 * n * (n * a ^ 2 + r * a * c + m * c ^ 2) := by
      rw [key]; nlinarith [sq_nonneg (2 * n * a + r * c)]
    by_contra hneg
    push_neg at hneg
    nlinarith

theorem maassG_conjT (hneg : ∀ N ≤ 0, c₀ N = 0) {U V : Matrix (Fin 2) (Fin 2) ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (t : ℤ × ℤ × ℤ) :
    maassG k c₀ (conjT U t) = maassG k c₀ t := by
  have hdisc : disc3 (conjT U t) = disc3 t := by rw [disc3_conjT, det_sq_eq_one hUV, one_mul]
  by_cases hD : 0 < disc3 t
  · have hpos : 0 < (conjT U t).1 ↔ 0 < t.1 := by
      constructor
      · intro h
        have := pos_conjT hVU h (hdisc ▸ hD)
        rwa [conjT_mul, hUV, conjT_one] at this
      · exact fun h ↦ pos_conjT hUV h hD
    have hA : maassA k c₀ (conjT U t) = maassA k c₀ t := by
      unfold maassA; rw [cont3_conjT hUV, hdisc]
    unfold maassG
    by_cases h : 0 < t.1
    · rw [if_pos (hpos.mpr h), if_pos h, hA]
    · rw [if_neg (fun h' ↦ h (hpos.mp h')), if_neg h]
  · rw [maassG_eq_zero_of_disc_nonpos hneg (by rw [hdisc]; exact not_lt.mp hD),
      maassG_eq_zero_of_disc_nonpos hneg (not_lt.mp hD)]

/-! ## The Fourier–Jacobi expansion -/

/-- The Jacobi coefficients of index one, `c(n, r) = c₀(4n − r²)`. -/
def jc (c₀ : ℤ → ℂ) (n r : ℤ) : ℂ := c₀ (4 * n - r ^ 2)

theorem coefV_eq_maassG (hneg : ∀ N ≤ 0, c₀ N = 0) {l : ℕ} (hl : 0 < l) (n r : ℤ) :
    coefV k l (jc c₀) n r = maassG k c₀ (n, r, l) := by
  have hl0 : l ≠ 0 := hl.ne'
  have hterm : ∀ a ∈ l.divisors, (a : ℤ) ∣ n → (a : ℤ) ∣ r →
      jc c₀ (l * n / (a : ℤ) ^ 2) (r / a) = c₀ (disc3 (n, r, l) / (a : ℤ) ^ 2) := by
    intro a ha hn hr
    have hal : (a : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors ha)
    have ha0 : (a : ℤ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors ha; positivity
    obtain ⟨n1, rfl⟩ := hn
    obtain ⟨r1, rfl⟩ := hr
    obtain ⟨l1, hl1⟩ := hal
    rw [jc, disc3, hl1]
    simp only
    have hsq : (a : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    rw [show (a : ℤ) * l1 * ((a : ℤ) * n1) = (a : ℤ) ^ 2 * (l1 * n1) by ring,
      Int.mul_ediv_cancel_left _ hsq, Int.mul_ediv_cancel_left _ ha0,
      show 4 * ((a : ℤ) * n1) * ((a : ℤ) * l1) - ((a : ℤ) * r1) ^ 2 =
        (a : ℤ) ^ 2 * (4 * n1 * l1 - r1 ^ 2) by ring, Int.mul_ediv_cancel_left _ hsq]
    congr 1
    ring
  unfold coefV maassG
  by_cases hn : 0 < n
  · rw [if_pos hn]
    unfold maassA
    rw [← Finset.sum_filter]
    have hset : Finset.filter (fun a : ℕ ↦ (a : ℤ) ∣ n ∧ (a : ℤ) ∣ r) l.divisors =
        (cont3 (n, r, (l : ℤ))).divisors := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hc0 : cont3 (n, r, (l : ℤ)) ≠ 0 := by
        intro h
        have := (dvd_cont3_iff (d := 0)).mp (by rw [h])
        obtain ⟨-, -, h3⟩ := this
        simp at h3
        exact hl0 h3
      rw [dvd_cont3_iff]
      simp only [Dvd3, Int.natCast_dvd_natCast]
      tauto
    rw [hset]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨h1, h2, -⟩ := dvd_cont3_iff.mp (Nat.dvd_of_mem_divisors ha)
    have ha' : a ∈ l.divisors := by
      rw [← hset] at ha; exact (Finset.mem_filter.mp ha).1
    rw [hterm a ha' h1 h2]
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    split_ifs with h
    · rw [hterm a ha h.1 h.2, hneg, mul_zero]
      have hd2 : (0 : ℤ) < (a : ℤ) ^ 2 := by
        have := Nat.pos_of_mem_divisors ha; positivity
      refine Int.ediv_nonpos_of_nonpos_of_neg ?_ hd2
      simp only [disc3]
      have : (0 : ℤ) ≤ l := by positivity
      nlinarith [sq_nonneg r]
    · rfl

/-- The `m`-th Fourier–Jacobi term of the lift at `(τ, z, τ')`. -/
noncomputable def fjLift (k : ℤ) (φ : JacobiForm k 1) (τ z τ' : ℂ) (m : ℤ) : ℂ :=
  if 0 < m then jacobiV k m.toNat φ.toFun τ z * cexp (2 * π * I * (m * τ')) else 0

/-- `(m, (n, r)) ↦ (n, r, m)`. -/
def fjEquiv : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ where
  toFun x := (x.2.1, x.2.2, x.1)
  invFun t := (t.2.2, t.1, t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem im_pos_00 (Z : SiegelUpperHalfSpace (Fin 2)) : 0 < (Z.1 0 0).im := by
  have := Z.2.2.diag_pos (i := 0)
  simpa using this

/-- **The Fourier–Jacobi expansion of the lift**: `F(Z) = ∑_{m ≥ 1} (V_m φ)(τ, z) e^{2πimτ'}`. -/
theorem hasSum_fj_lift (hk : 1 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fjLift k φ (Z.1 0 0) (Z.1 0 1) (Z.1 1 1)) (fser (maassG k c₀) Z) := by
  have h := hasSum_fser (psdSupported_maassG hneg) (polyBounded_maassG hk hneg hpoly) Z
  have h' := (fjEquiv.hasSum_iff).mpr h
  refine h'.prod_fiberwise fun m ↦ ?_
  simp only [Function.comp_apply, fjEquiv, Equiv.coe_fn_mk]
  by_cases hm : 0 < m
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    have hl : 0 < l := by exact_mod_cast hm
    have hj := (hasSum_jacobiV (k := k) hφ hl (im_pos_00 Z) (Z.1 0 1)).mul_right
      (cexp (2 * π * I * ((l : ℤ) * Z.1 1 1)))
    rw [fjLift, if_pos hm, Int.toNat_natCast]
    convert hj using 1
    funext nr
    rw [coefV_eq_maassG hneg hl]
    simp only [qexp]
    rw [mul_assoc (maassG k c₀ _), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [fjLift, if_neg hm]
    convert hasSum_zero with nr
    have : maassG k c₀ (nr.1, nr.2, m) = 0 := by
      by_contra h0
      exact hm (pos_of_maassG_ne_zero hneg h0).2.1
    rw [this, zero_mul]

/-! ## The embedded `S` -/

theorem hS1 : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num

/-- `S = (0 −1; 1 0)` acting on `τ`. -/
def S1 : symplecticGroup (Fin 2) ℤ := jacobiEmbed 0 (-1) 1 0 hS1

theorem eq_two (Z : SiegelUpperHalfSpace (Fin 2)) :
    Z.1 = !![Z.1 0 0, Z.1 0 1; Z.1 0 1, Z.1 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z.2.1.apply 0 1]

theorem slash_S1_fser (hk : 1 ≤ k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) :
    slash k (ofInt S1) (fser (maassG k c₀)) = fser (maassG k c₀) := by
  funext Z
  set τ := Z.1 0 0
  set z := Z.1 0 1
  set τ' := Z.1 1 1
  have hZe := eq_two Z
  have hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ) := hZe ▸ Z.2
  have hτ : 0 < τ.im := im_pos_00 Z
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hact : (ofInt S1 • Z).1 = !![(((0 : ℤ) : ℂ) * τ + ((-1 : ℤ) : ℂ)) / (((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ)),
      z / (((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ)); z / (((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ)),
      τ' - ((1 : ℤ) : ℂ) * z ^ 2 / (((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ))] := by
    rw [smul_val, hZe]
    exact act_jacobiEmbed 0 (-1) 1 0 hS1 hZ
  have hj : j (ofInt S1).1 Z.1 = τ := by
    rw [hZe, S1, j_jacobiEmbed]; simp; rfl
  have hnew := hasSum_fj_lift hk hneg hpoly φ hφ (ofInt S1 • Z)
  have hold := (hasSum_fj_lift hk hneg hpoly φ hφ Z).mul_left (τ ^ k)
  have hterm : fjLift k φ ((ofInt S1 • Z).1 0 0) ((ofInt S1 • Z).1 0 1) ((ofInt S1 • Z).1 1 1) =
      fun m ↦ τ ^ k * fjLift k φ τ z τ' m := by
    funext m
    rw [hact]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    unfold fjLift
    split_ifs with hm
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
      have hl : 0 < l := by exact_mod_cast hm
      have hmod := (φ.V l hl).modular 0 (-1) 1 0 hS1 τ hτ z
      rw [JacobiForm.V_apply, JacobiForm.V_apply] at hmod
      rw [Int.toNat_natCast, hmod]
      have e : cexp (2 * π * I * ((1 * (l : ℤ) : ℤ) : ℂ) *
            (((1 : ℤ) : ℂ) * z ^ 2 / (((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ)))) *
          cexp (2 * π * I * (((l : ℤ) : ℂ) * (τ' - ((1 : ℤ) : ℂ) * z ^ 2 /
            (((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ))))) =
          cexp (2 * π * I * (((l : ℤ) : ℂ) * τ')) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : ((1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ) = τ := by push_cast; ring
      rw [← e]
      rw [e2]
      ring
    · ring
  rw [hterm] at hnew
  have hval : fser (maassG k c₀) (ofInt S1 • Z) = τ ^ k * fser (maassG k c₀) Z :=
    hnew.unique hold
  rw [slash_apply, hj, hval, ← mul_assoc, ← zpow_add₀ hτ0, neg_add_cancel, zpow_zero, one_mul]

/-! ## `J = S₁ W S₁ W` -/

/-- The swap `(τ, z, τ') ↦ (τ', z, τ)`. -/
def Wsw : symplecticGroup (Fin 2) ℤ := gU swapV swapV swapV_mul

theorem swapV_transpose : swapVᵀ = swapV := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem gJ_eq : (gJ : symplecticGroup (Fin 2) ℤ) = S1 * Wsw * S1 * Wsw := by
  apply Subtype.ext
  simp only [gJ, S1, Wsw, jacobiEmbed, gU, Submonoid.coe_mul, swapV_transpose]
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
  simp only [swapV]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-! ## Invariance under `Sp₄(ℤ)` -/

theorem slash_maassG_of_mem (hk : 1 ≤ k) (hke : Even k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    {γ : symplecticGroup (Fin 2) ℤ} (hγ : γ ∈ standardSubgroup (Fin 2)) :
    slash k (ofInt γ) (fser (maassG k c₀)) = fser (maassG k c₀) := by
  have hS := slash_S1_fser hk hneg hpoly φ hφ
  have hW : slash k (ofInt Wsw) (fser (maassG k c₀)) = fser (maassG k c₀) :=
    slash_gU_fser hke swapV swapV swapV_mul swapV_mul (maassG_conjT hneg swapV_mul swapV_mul)
  induction hγ using Subgroup.closure_induction with
  | mem γ hγ =>
    rcases hγ with rfl | ⟨S, hS', rfl⟩ | ⟨U, V, hVU, hUV, rfl⟩
    · rw [gJ_eq, map_mul, map_mul, map_mul, slash_mul, slash_mul, slash_mul, hS, hW, hS, hW]
    · exact slash_gT_fser k S hS'
    · exact slash_gU_fser hke U V hUV hVU (maassG_conjT hneg hUV hVU)
  | one => rw [map_one, slash_one]
  | mul γ δ _ _ hγ hδ => rw [map_mul, slash_mul, hγ, hδ]
  | inv γ _ hγ =>
    have h : slash k (ofInt γ⁻¹) (slash k (ofInt γ) (fser (maassG k c₀))) =
        fser (maassG k c₀) := by
      rw [← slash_mul, ← map_mul, mul_inv_cancel, map_one, slash_one]
    rwa [hγ] at h

/-! ## The lift -/

/-- **The Maass lift** of a Jacobi cusp form `φ` of even weight `k` and index one with
coefficients `c₀(4n − r²)` of polynomial growth: a Siegel modular form of degree two. -/
noncomputable def maassLift (hk : 1 ≤ k) (hke : Even k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) : SiegelModularForm (Fin 2) k where
  toFun := fser (maassG k c₀)
  holo := isHolomorphic_fser (psdSupported_maassG hneg) (polyBounded_maassG hk hneg hpoly)
  slash_eq γ := slash_maassG_of_mem hk hke hneg hpoly φ hφ
    ((standardSubgroup_eq_top (Fin 2)) ▸ Subgroup.mem_top γ)
  bdd := isBoundedAtInfinity_fser (psdSupported_maassG hneg) (polyBounded_maassG hk hneg hpoly)

/-- **The coefficients of the lift** are Maass's `A(n, r, m) = Σ_d d^{k−1} c₀((4nm − r²)/d²)`. -/
theorem coeff₂_maassLift (hk : 1 ≤ k) (hke : Even k) (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) (t : ℤ × ℤ × ℤ) :
    (maassLift hk hke hneg hpoly φ hφ).coeff₂ t = maassG k c₀ t :=
  (maassLift hk hke hneg hpoly φ hφ).coeff₂_eq_of_hasSum
    (fun Z ↦ hasSum_fser (psdSupported_maassG hneg) (polyBounded_maassG hk hneg hpoly) Z) t

/-- **The Saito–Kurokawa eigenvalue of the lift.** If `c₀` is a Kohnen `T(p²)`-eigenvector with
eigenvalue `a`, the lift is a `T(p)`-eigenform with eigenvalue `a + p^{k−1} + p^{k−2}`. -/
theorem hecke_maassLift {p : ℕ} [NeZero p] (hp : p.Prime) (hk : 1 ≤ k) (hke : Even k)
    (hneg : ∀ N ≤ 0, c₀ N = 0)
    (hpoly : ∃ C : ℝ, ∃ K : ℕ, ∀ N, ‖c₀ N‖ ≤ C * (1 + |(N : ℝ)|) ^ K) (φ : JacobiForm k 1)
    (hφ : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z)) (a : ℂ) (hK : KohnenEigen p k c₀ a) (hc4 : DiscSupported c₀) :
    hecke k p (maassLift hk hke hneg hpoly φ hφ) =
      (a + (p : ℂ) ^ (k - 1) + (p : ℂ) ^ (k - 2)) • maassLift hk hke hneg hpoly φ hφ :=
  hecke_eq_smul_of_maass hp c₀ a hK hc4 hneg _ (coeff₂_maassLift hk hke hneg hpoly φ hφ)

end TauTrack.Siegel
