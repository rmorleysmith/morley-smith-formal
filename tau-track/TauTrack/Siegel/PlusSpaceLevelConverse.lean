module

public import TauTrack.Siegel.PlusSpaceLevel
public import TauTrack.Siegel.JacobiUnique

/-!
# `h` determines `φ` at level `4N`, for `N` prime

For a Jacobi form `φ` of even weight `k` and index `N` with coefficients `c(n, r)`, stage 4
(`PlusSpaceLevel.lean`) built `h = Σ c*(D) q^D` of weight `k − ½` on `Γ₀(4N)`, with
`c*(D) = Σ_{μ mod 2N, μ² ≡ −D (4N)} c((D + μ²)/4N, μ)`. Here, for `N = 1` or `N` prime:

* `dvd_sub_or_dvd_add_of_sq`: **the square roots of a residue mod `4N` are `±μ` mod `2N`.** If
  `4N ∣ μ² − ν²`, squares mod 4 force `μ − ν = 2a`, `μ + ν = 2b`, and then `N ∣ ab`.
* `coef_neg_of_even`: `c(n, −r) = c(n, r)`, from the modular law at `−I` (`φ(τ, −z) = φ(τ, z)`) and
  uniqueness of coefficients (`JacobiUnique.lean`).
* **`cStar_eq_rootCount_mul`**: `c*(4Nn − r²) = m(r)·c(n, r)`, with `m(r) = 1` if `N ∣ r` and `2`
  otherwise. Each `μ ≡ ±r` contributes `c(n, r)` by the elliptic law on coefficients (`coef_shift_index`)
  and the evenness; no other `μ` occurs. Here `m(r) = #{ν mod 2N : ν² ≡ r² (4N)}` (`rootCount`), which
  is `1` or `2` at prime `N` (`rootCount_of_prime`).
* **`hasSum_cStar_div`**: the reconstruction `φ(τ, z) = Σ_{n, r} c*(4Nn − r²)/m(r)·qⁿζʳ`, and
  **`toFun_eq_of_cStar_eq`**: `φ ↦ h` is injective.
* `coeff_fjMatrix_eq_cStar_div`: for a Siegel form `F` of degree two and even weight, and `N` prime, the
  coefficient at `(n, r/2; r/2, N)` is `c*(4Nn − r²)/m(r)`: it depends only on `4Nn − r²` and on whether
  `N ∣ r`.

For composite `N` the first step fails (`μ = 0, 4` are both square roots of `0` mod 16 for `N = 4`), and
`c*` mixes coefficients from different classes. At any index, `c*(4Nn − r²) = m(r)·c(n, r)` still holds
when `c(n, r)` depends only on `4Nn − r²` (`cStar_eq_rootCount_mul_of_disc`), and `φ ↦ h` is injective
on such forms (`toFun_eq_of_cStar_eq_of_disc`). The classical source is Eichler–Zagier (1985) §5, where
`N = 1` or prime is the case treated `[memory]`. Not here: which `h` arise (the image), i.e. that every
form of weight `k − ½` on `Γ₀(4N)` with the plus condition comes from a Jacobi form; at `N = 1` that is
stage 3 (`PlusSpaceConverse.lean`).

P2 stage 4, open item (i) of an unpublished working note.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel

variable {k : ℤ}

/-- The expansion of `φ(τ, −z)`: reindex `r ↦ −r`. -/
theorem hasSum_neg_index {c : ℤ → ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 (-nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (f τ (-z)) := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have h' := (σ.hasSum_iff).mpr (h τ hτ (-z))
  convert h' using 1
  funext nr
  simp only [Function.comp_apply, σ, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst,
    Prod.map_snd, id_eq, Equiv.neg_apply]
  push_cast
  ring_nf

/-- **`c(n, −r) = c(n, r)` for even weight**, from the modular law at `−I`: `φ(τ, −z) = φ(τ, z)`. -/
theorem coef_neg_of_even {N : ℤ} (φ : JacobiForm k N) (hk : Even k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r : ℤ) : c n (-r) = c n r := by
  have hsym : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, φ.toFun τ (-z) = φ.toFun τ z := by
    intro τ hτ z
    have h := φ.modular (-1) 0 0 (-1) (by norm_num) τ hτ z
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, zero_add, add_zero, neg_one_mul,
      div_neg, div_one, mul_zero, Complex.exp_zero, mul_one, hk.neg_one_zpow, one_mul, neg_neg,
      neg_zero] at h
    exact h
  refine coef_eq_of_hasSum_two (c := fun n r ↦ c n (-r)) (f := φ.toFun) (fun τ hτ z ↦ ?_) hc n r
  rw [← hsym τ hτ z]
  exact hasSum_neg_index hc τ hτ z

/-! ### Square roots modulo `4N` -/

/-- **For `N = 1` or `N` prime, the square roots of a residue mod `4N` are `±μ` mod `2N`.** If
`4N ∣ μ² − ν²`, then `μ − ν = 2a` (squares mod 4 fix the parity) and `μ + ν = 2b`, so `N ∣ ab`. -/
theorem dvd_sub_or_dvd_add_of_sq {N : ℕ} (hN : N = 1 ∨ N.Prime) {μ ν : ℤ}
    (h : (4 * N : ℤ) ∣ μ ^ 2 - ν ^ 2) : (2 * N : ℤ) ∣ μ - ν ∨ (2 * N : ℤ) ∣ μ + ν := by
  have h2 : (2 : ℤ) ∣ μ ^ 2 - ν ^ 2 := dvd_trans ⟨2 * N, by ring⟩ h
  have hpar : (2 : ℤ) ∣ μ - ν := by
    by_contra hne
    have ho : Odd (μ - ν) := Int.not_even_iff_odd.mp fun he ↦ hne (even_iff_two_dvd.mp he)
    have ho' : Odd (μ + ν) := by
      rw [show μ + ν = (μ - ν) + 2 * ν by ring]
      exact ho.add_even (even_two_mul ν)
    have hodd : Odd (μ ^ 2 - ν ^ 2) := by
      rw [show μ ^ 2 - ν ^ 2 = (μ - ν) * (μ + ν) by ring]
      exact ho.mul ho'
    exact Int.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
  obtain ⟨a, ha⟩ := hpar
  have hsq : μ ^ 2 - ν ^ 2 = 4 * (a * (a + ν)) := by
    have : μ = 2 * a + ν := by linarith
    rw [this]; ring
  rw [hsq] at h
  have hN' : (N : ℤ) ∣ a * (a + ν) := Int.dvd_of_mul_dvd_mul_left (by norm_num) h
  rcases hN with rfl | hp
  · left
    rw [ha]
    exact ⟨a, by push_cast; ring⟩
  · rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hN' with ⟨b, hb⟩ | ⟨b, hb⟩
    · left
      rw [ha, hb]
      exact ⟨b, by ring⟩
    · right
      rw [show μ + ν = 2 * (a + ν) by linarith, hb]
      exact ⟨b, by ring⟩

/-! ### `c*(D)` is a multiple of one coefficient -/

/-- **The root count** `m(r) = #{ν mod 2N : ν² ≡ r² (4N)}`, the number of `μ mod 2N` that `c*` collects
into the class of `D = 4Nn − r²`. For `N = 1` or `N` prime it is `1` if `N ∣ r` and `2` otherwise
(`rootCount_of_prime`). -/
noncomputable def rootCount (N : ℕ) [NeZero N] (r : ℤ) : ℂ :=
  ∑ ν : ZMod (2 * N), if (4 * N : ℤ) ∣ (ν.val : ℤ) ^ 2 - r ^ 2 then 1 else 0

theorem rootCount_eq_card (N : ℕ) [NeZero N] (r : ℤ) :
    rootCount N r = ((Finset.univ.filter fun ν : ZMod (2 * N) ↦
      (4 * N : ℤ) ∣ (ν.val : ℤ) ^ 2 - r ^ 2).card : ℂ) := by
  rw [rootCount, Finset.sum_boole]

/-- `r mod 2N` is a square root of `r² mod 4N`. -/
theorem dvd_val_intCast_sq_sub (N : ℕ) [NeZero N] (r : ℤ) :
    (4 * N : ℤ) ∣ (((r : ZMod (2 * N)).val : ℤ)) ^ 2 - r ^ 2 := by
  rw [ZMod.val_intCast]
  push_cast
  refine ⟨-(r / (2 * N)) * (r % (2 * N)) - N * (r / (2 * N)) ^ 2, ?_⟩
  have h := Int.emod_def r (2 * N)
  linear_combination (r % (2 * N) + r + 2 * N * (r / (2 * N))) * h

theorem card_rootCount_ne_zero (N : ℕ) [NeZero N] (r : ℤ) :
    (Finset.univ.filter fun ν : ZMod (2 * N) ↦ (4 * N : ℤ) ∣ (ν.val : ℤ) ^ 2 - r ^ 2).card ≠ 0 :=
  Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ (r : ZMod (2 * N)),
    dvd_val_intCast_sq_sub N r⟩)

theorem rootCount_ne_zero (N : ℕ) [NeZero N] (r : ℤ) : rootCount N r ≠ 0 := by
  rw [rootCount_eq_card]
  exact Nat.cast_ne_zero.mpr (card_rootCount_ne_zero N r)

theorem one_le_norm_rootCount (N : ℕ) [NeZero N] (r : ℤ) : 1 ≤ ‖rootCount N r‖ := by
  rw [rootCount_eq_card, Complex.norm_natCast]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_rootCount_ne_zero N r)

/-- `m(r)` depends only on `r² mod 4N`. -/
theorem rootCount_congr (N : ℕ) [NeZero N] {r s : ℤ} (h : (4 * N : ℤ) ∣ r ^ 2 - s ^ 2) :
    rootCount N r = rootCount N s := by
  unfold rootCount
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hiff : (4 * N : ℤ) ∣ (ν.val : ℤ) ^ 2 - r ^ 2 ↔ (4 * N : ℤ) ∣ (ν.val : ℤ) ^ 2 - s ^ 2 := by
    constructor
    · intro h'
      have := dvd_add h' h
      convert this using 1
      ring
    · intro h'
      have := dvd_sub h' h
      convert this using 1
      ring
  simp only [hiff]

/-- **For `N = 1` or `N` prime, `m(r) = 1` if `N ∣ r` and `2` otherwise**: the roots are `±r`. -/
theorem rootCount_of_prime (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (r : ℤ) :
    rootCount N r = if (N : ℤ) ∣ r then 1 else 2 := by
  rw [rootCount_eq_card]
  have hfilt : (Finset.univ.filter fun ν : ZMod (2 * N) ↦ (4 * N : ℤ) ∣ (ν.val : ℤ) ^ 2 - r ^ 2) =
      {(r : ZMod (2 * N)), ((-r : ℤ) : ZMod (2 * N))} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hv : (((ν.val : ℤ)) : ZMod (2 * N)) = ν := by simp
    constructor
    · intro h
      rcases dvd_sub_or_dvd_add_of_sq hN h with ⟨l, hl⟩ | ⟨l, hl⟩
      · left
        rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-l, by push_cast; linarith⟩
      · right
        rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-l, by push_cast; linarith⟩
    · rintro (rfl | rfl)
      · exact dvd_val_intCast_sq_sub N r
      · have := dvd_val_intCast_sq_sub N (-r)
        rwa [neg_sq] at this
  rw [hfilt]
  by_cases hr : (N : ℤ) ∣ r
  · have hab : ((r : ℤ) : ZMod (2 * N)) = ((-r : ℤ) : ZMod (2 * N)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      obtain ⟨l, hl⟩ := hr
      exact ⟨-l, by push_cast; linarith⟩
    rw [hab, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    simp only [hr, ↓reduceIte, Nat.cast_one]
  · have hab : ((r : ℤ) : ZMod (2 * N)) ≠ ((-r : ℤ) : ZMod (2 * N)) := by
      intro h
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
      obtain ⟨l, hl⟩ := h
      push_cast at hl
      exact hr ⟨-l, by linarith⟩
    rw [Finset.card_pair hab]
    simp only [hr, ↓reduceIte]
    norm_num

/-- **`c*(4Nn − r²) = m(r)·c(n, r)` for `N = 1` or `N` prime and even weight**, with `m(r) = 1` if
`N ∣ r` and `2` otherwise: the `μ mod 2N` in `c*` are `±r`, and each contributes `c(n, r)` by the
elliptic law (`coef_shift_index`) and `c(n, −r) = c(n, r)` (`coef_neg_of_even`). -/
theorem cStar_eq_rootCount_mul (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (φ : JacobiForm k N)
    (hk : Even k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (n r : ℤ) : cStar N c (4 * N * n - r ^ 2) = rootCount N r * c n r := by
  classical
  have h4N : (4 * (N : ℤ)) ≠ 0 := by
    have := NeZero.ne N
    omega
  have key : ∀ μ : ZMod (2 * N),
      (if (4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
        c ((4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0) =
      if μ = (r : ZMod (2 * N)) ∨ μ = ((-r : ℤ) : ZMod (2 * N)) then c n r else 0 := by
    intro μ
    have hv : (((μ.val : ℤ)) : ZMod (2 * N)) = μ := by simp
    by_cases hμ : μ = (r : ZMod (2 * N)) ∨ μ = ((-r : ℤ) : ZMod (2 * N))
    · rw [ite_eq_left hμ]
      obtain ⟨ε, hε, l, hl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∃ l : ℤ, (μ.val : ℤ) = ε * r + 2 * N * l := by
        rcases hμ with h | h
        · rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
          obtain ⟨l, hl⟩ := h
          push_cast at hl
          exact ⟨1, Or.inl rfl, -l, by linarith⟩
        · rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
          obtain ⟨l, hl⟩ := h
          push_cast at hl
          exact ⟨-1, Or.inr rfl, -l, by linarith⟩
      have hD : 4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2 = 4 * N * (n + ε * l * r + N * l ^ 2) := by
        rw [hl]
        rcases hε with rfl | rfl <;> ring
      rw [hD, ite_eq_left (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ h4N, hl]
      rcases hε with rfl | rfl
      · have h := coef_shift_index φ hc n r l
        convert h using 2 <;> ring
      · have h := coef_shift_index φ hc n (-r) l
        rw [coef_neg_of_even φ hk hc] at h
        convert h using 2 <;> ring
    · rw [ite_eq_right hμ, ite_eq_right]
      intro hcond
      apply hμ
      have hdvd : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - r ^ 2 := by
        have h1 := Int.dvd_of_emod_eq_zero hcond
        have h2 : (4 * N : ℤ) ∣ 4 * N * n := dvd_mul_right _ _
        have h3 := dvd_sub h1 h2
        convert h3 using 1
        ring
      rcases dvd_sub_or_dvd_add_of_sq hN hdvd with ⟨l, hl⟩ | ⟨l, hl⟩
      · left
        rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-l, by push_cast; linarith⟩
      · right
        rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-l, by push_cast; linarith⟩
  rw [cStar, Finset.sum_congr rfl fun μ _ ↦ key μ]
  by_cases hr : (N : ℤ) ∣ r
  · have hab : ((r : ℤ) : ZMod (2 * N)) = ((-r : ℤ) : ZMod (2 * N)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      obtain ⟨l, hl⟩ := hr
      exact ⟨-l, by push_cast; linarith⟩
    simp only [hab, or_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      rootCount_of_prime N hN, hr, one_mul]
  · have hab : ((r : ℤ) : ZMod (2 * N)) ≠ ((-r : ℤ) : ZMod (2 * N)) := by
      intro h
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
      obtain ⟨l, hl⟩ := h
      push_cast at hl
      exact hr ⟨-l, by linarith⟩
    have hsplit : ∀ μ : ZMod (2 * N),
        (if μ = (r : ZMod (2 * N)) ∨ μ = ((-r : ℤ) : ZMod (2 * N)) then c n r else 0) =
          (if μ = (r : ZMod (2 * N)) then c n r else 0) +
            (if μ = ((-r : ℤ) : ZMod (2 * N)) then c n r else 0) := by
      intro μ
      by_cases h1 : μ = (r : ZMod (2 * N))
      · subst h1
        simp only [hab, or_false, ↓reduceIte, add_zero]
      · by_cases h2 : μ = ((-r : ℤ) : ZMod (2 * N))
        · subst h2
          simp only [hab.symm, false_or, ↓reduceIte, zero_add]
        · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun μ _ ↦ hsplit μ, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, rootCount_of_prime N hN, hr]
    ring

/-! ### `h` determines `φ` -/

/-- **The reconstruction**: `φ(τ, z) = Σ_{n, r} c*(4Nn − r²)/m(r) qⁿζʳ`. -/
theorem hasSum_cStar_div (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (φ : JacobiForm k N)
    (hk : Even k) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ cStar N c (4 * N * nr.1 - nr.2 ^ 2) / rootCount N nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ.toFun τ z) := by
  convert hc τ hτ z using 1
  funext nr
  rw [cStar_eq_rootCount_mul N hN φ hk hc, mul_div_cancel_left₀ _ (rootCount_ne_zero N _)]

/-- **`φ ↦ h` is injective at prime index** (and index one), for even weight: two Jacobi forms of
index `N` with the same `c*` are equal. -/
theorem toFun_eq_of_cStar_eq (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime) (φ φ' : JacobiForm k N)
    (hk : Even k) {c c' : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ'.toFun τ z))
    (h : ∀ D : ℤ, cStar N c D = cStar N c' D) (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = φ'.toFun τ z := by
  have h1 := hasSum_cStar_div N hN φ hk hc τ hτ z
  simp only [h] at h1
  exact h1.unique (hasSum_cStar_div N hN φ' hk hc' τ hτ z)

/-- **Siegel forms of degree two**: for `N` prime and even `k`, the coefficient of `F` at
`T = (n, r/2; r/2, N)` is `c*(4Nn − r²)/m(r)`, computed from the `h` of the `N`-th Fourier–Jacobi
coefficient. So it depends only on `4Nn − r²` and on whether `N ∣ r`. -/
theorem coeff_fjMatrix_eq_cStar_div (N : ℕ) [NeZero N] (hN : N = 1 ∨ N.Prime)
    (F : SiegelModularForm (Fin 2) k) (hk : Even k) (n r : ℤ) :
    F.coeff (fjMatrix N n r) =
      cStar N (fun n r ↦ F.coeff (fjMatrix N n r)) (4 * N * n - r ^ 2) / rootCount N r := by
  rw [cStar_eq_rootCount_mul N hN (F.fourierJacobi N) hk
    (fun _ hτ z ↦ by exact hasSum_fjCoeff F N hτ z), mul_div_cancel_left₀ _ (rootCount_ne_zero N _)]

/-! ### Coefficients that depend only on the discriminant, at any index -/

/-- **`c*(4Nn − r²) = m(r)·c(n, r)` when `c(n, r)` depends only on `4Nn − r²`**, at any index `N`:
every `μ` in `c*` has `μ² ≡ r² (4N)` and contributes the same coefficient. -/
theorem cStar_eq_rootCount_mul_of_disc (N : ℕ) [NeZero N] {c : ℤ → ℤ → ℂ}
    (hD : ∀ n r n' r' : ℤ, 4 * N * n - r ^ 2 = 4 * N * n' - r' ^ 2 → c n r = c n' r') (n r : ℤ) :
    cStar N c (4 * N * n - r ^ 2) = rootCount N r * c n r := by
  unfold cStar rootCount
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hiff : (4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2) % (4 * N) = 0 ↔
      (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - r ^ 2 := by
    constructor
    · intro h
      have := dvd_sub (Int.dvd_of_emod_eq_zero h) (dvd_mul_right (4 * N : ℤ) n)
      convert this using 1
      ring
    · intro h
      apply Int.emod_eq_zero_of_dvd
      have := dvd_add h (dvd_mul_right (4 * N : ℤ) n)
      convert this using 1
      ring
  by_cases hμ : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - r ^ 2
  · simp only [hiff.mpr hμ, hμ, ↓reduceIte, one_mul]
    apply hD
    rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hiff.mpr hμ))]
    ring
  · simp only [show ¬ (4 * N * n - r ^ 2 + (μ.val : ℤ) ^ 2) % (4 * N) = 0 from
      fun h ↦ hμ (hiff.mp h), hμ, ↓reduceIte, zero_mul]

/-- **`φ ↦ h` is injective on forms whose coefficients depend only on the discriminant**, at any
index `N`. For squarefree `N` these are the forms invariant under the Atkin–Lehner involutions
`W_d` on `ℤ/2N`. -/
theorem toFun_eq_of_cStar_eq_of_disc (N : ℕ) [NeZero N] (φ φ' : JacobiForm k N)
    {c c' : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hc' : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c' nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ'.toFun τ z))
    (hD : ∀ n r n' r' : ℤ, 4 * N * n - r ^ 2 = 4 * N * n' - r' ^ 2 → c n r = c n' r')
    (hD' : ∀ n r n' r' : ℤ, 4 * N * n - r ^ 2 = 4 * N * n' - r' ^ 2 → c' n r = c' n' r')
    (h : ∀ D : ℤ, cStar N c D = cStar N c' D) (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = φ'.toFun τ z := by
  have e : ∀ n r : ℤ, c' n r = c n r := fun n r ↦
    mul_left_cancel₀ (rootCount_ne_zero N r) ((cStar_eq_rootCount_mul_of_disc N hD' n r).symm.trans
      ((h _).symm.trans (cStar_eq_rootCount_mul_of_disc N hD n r)))
  have h' := hc' τ hτ z
  simp only [e] at h'
  exact (hc τ hτ z).unique h'

end TauTrack.Siegel.PlusSpace
