module

public import TauTrack.GaloisSelmer.Herbrand

/-!
# The Stickelberger scalar of `ω⁶⁷⁹` modulo 691 vanishes (S74 §3m)

§3g kills the `ω^j`-part of `Cl(ℚ(μ_ℓ))` when the Stickelberger scalar
`∑_a ⌊2a/ℓ⌋ ω^{−j}(a)` is nonzero mod `ℓ` (`eq_zero_of_stickelbergerScalar_ne_zero`, `b = 2`). For
`ℓ = 691` and `ω^{679} = ω⁻¹¹` it is zero, as `691 ∣ B₁₂` requires: Herbrand's route is closed
here, and `Δ` supplies the class instead (`RibetDelta.lean`).

The sum over `(ℤ/691)ˣ` is moved to a sum over `ℕ`: `ω^{−679}(a) = a¹¹` since `a⁶⁹⁰ = 1`, the
term at `0` vanishes, and `ZMod 691` is `Fin 691`. The kernel then checks
`691 ∣ ∑_{a < 691} ⌊2a/691⌋ a¹¹` in about a second. (The first version evaluated the sum over the
units directly: three minutes and more than 16 GB.)
-/

@[expose] public section

namespace TauTrack.GaloisSelmer

/-- The scalar over `ℕ`: `⌊2a/691⌋ = 1` exactly for `a ≥ 346`, and `ω^{−679}(a) = a¹¹`. -/
theorem sixNineOne_natSum_mod :
    (∑ a ∈ Finset.range 691, 2 * a / 691 * a ^ 11) % 691 = 0 := by
  decide +kernel

/-- **The Stickelberger scalar of `ω⁶⁷⁹` at `b = 2` vanishes modulo 691.** -/
theorem stickelbergerScalar_sixNineOne_sixSevenNine :
    ∑ a : (ZMod 691)ˣ, ((2 * (a : ZMod 691).val / 691 : ℕ) : ZMod 691) *
      ((a ^ 679)⁻¹ : (ZMod 691)ˣ) = 0 := by
  have : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  set f : ℕ → ZMod 691 := fun n ↦ ((2 * n / 691 : ℕ) : ZMod 691) * (n : ZMod 691) ^ 11 with hf
  have h11 : ∀ a : (ZMod 691)ˣ, (((a ^ 679)⁻¹ : (ZMod 691)ˣ) : ZMod 691) = (a : ZMod 691) ^ 11 := by
    intro a
    have h690 : a ^ 690 = 1 := ZMod.units_pow_card_sub_one_eq_one 691 a
    rw [inv_eq_of_mul_eq_one_right (b := a ^ 11) (by rw [← pow_add]; exact h690),
      Units.val_pow_eq_pow_val]
  have hg : ∀ x : ZMod 691, ((2 * x.val / 691 : ℕ) : ZMod 691) * x ^ 11 = f x.val := by
    intro x; simp only [hf, ZMod.natCast_zmod_val]
  calc _ = ∑ a : (ZMod 691)ˣ, f (a : ZMod 691).val := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [h11, hg]
    _ = ∑ x ∈ (Finset.univ : Finset (ZMod 691)).erase 0, f x.val := by
        refine Finset.sum_bij' (fun a _ ↦ (a : ZMod 691))
          (fun x hx ↦ Units.mk0 x (Finset.ne_of_mem_erase hx)) (fun a _ ↦ ?_) (fun _ _ ↦ by simp)
          (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
        simp [Finset.mem_erase, a.ne_zero]
    _ = ∑ x : ZMod 691, f x.val := Finset.sum_erase _ (by simp [hf])
    _ = ∑ n ∈ Finset.range 691, f n := Fin.sum_univ_eq_sum_range f 691
    _ = ((∑ n ∈ Finset.range 691, 2 * n / 691 * n ^ 11 : ℕ) : ZMod 691) := by
        push_cast [hf]; rfl
    _ = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero sixNineOne_natSum_mod)

end TauTrack.GaloisSelmer
