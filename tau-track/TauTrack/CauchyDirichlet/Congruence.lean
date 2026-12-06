module

public import TauTrack.CauchyDirichlet.Witt
public import TauTrack.RamanujanTau.Basic
public import TauTrack.ElevenFive.Congruence
import Mathlib.Tactic

/-!
# Congruences at primes are congruences everywhere

Two multiplicative functions whose prime powers obey Hecke recursions
`f(p^{e+2}) = f(p) f(p^{e+1}) − c_p f(pᵉ)` are determined by the pairs `(f(p), c_p)`. Hence a ring
homomorphism `φ` (reduction modulo an ideal, typically) that identifies the pairs at every prime
identifies the functions everywhere.

* `mapAF φ f`, `isMultiplicative_mapAF`: an arithmetic function pushed along `φ`.
* `map_eq_of_hecke`: **congruence at primes implies congruence everywhere.** If `φ (f p) = φ (g p)`
  and `φ c_p = φ d_p` at every prime, then `φ (f n) = φ (g n)` for every `n`.
* `sigma_prime_pow_rec`: `σ_k(p^{e+2}) = σ_k(p) σ_k(p^{e+1}) − p^k σ_k(pᵉ)`.
* `ramanujanTau_modEq_iff_prime`: `τ(n) ≡ σ₁₁(n) (mod 691)` for every `n` if and only if it holds
  at every prime.
* `heckePoly_tau_mod_691`: **the Witt reading.** Modulo 691 the local `L`-polynomial of `Δ` at `p`
  is `(1 − X)(1 − p^{11} X)`, the image of the Witt vector `[1] + [p^{11}]`, which is the local
  `L`-polynomial of the Eisenstein series `E₁₂`. An Eisenstein congruence says that the Satake
  parameters of the cusp form reduce to the Teichmüller vectors of `1` and `p^{k−1}`.
* `heckePoly_newform11_mod_5`: the same for the level-11 newform modulo 5 at `p ≠ 11`:
  `1 − a_p X + p X² ≡ (1 − X)(1 − pX)`, the Witt vector `[1] + [p]` of the weight-2 Eisenstein
  series.

The congruence `τ(n) ≡ σ₁₁(n) (mod 691)` is Ramanujan's (1916); the corpus proves it in
`RamanujanTau/Basic.lean` (`ramanujanTau_congr`) and `Schottky/LatticeCongruence24.lean`.
-/

@[expose] public section

open ArithmeticFunction PowerSeries
open scoped ArithmeticFunction.sigma

namespace TauTrack.CauchyDirichlet

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `φ ∘ f` as an arithmetic function. -/
def mapAF (φ : R →+* S) (f : ArithmeticFunction R) : ArithmeticFunction S :=
  ⟨fun n => φ (f n), by simp⟩

@[simp] theorem mapAF_apply (φ : R →+* S) (f : ArithmeticFunction R) (n : ℕ) :
    mapAF φ f n = φ (f n) := rfl

theorem isMultiplicative_mapAF (φ : R →+* S) {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : (mapAF φ f).IsMultiplicative :=
  ⟨by simp [hf.map_one], fun hmn => by simp [hf.map_mul_of_coprime hmn]⟩

/-- **Congruence at primes implies congruence everywhere.** -/
theorem map_eq_of_hecke (φ : R →+* S) {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (c d : ℕ → R)
    (hfrec : ∀ p : ℕ, p.Prime → ∀ e, f (p ^ (e + 2)) = f p * f (p ^ (e + 1)) - c p * f (p ^ e))
    (hgrec : ∀ p : ℕ, p.Prime → ∀ e, g (p ^ (e + 2)) = g p * g (p ^ (e + 1)) - d p * g (p ^ e))
    (hpr : ∀ p : ℕ, p.Prime → φ (f p) = φ (g p)) (hc : ∀ p : ℕ, p.Prime → φ (c p) = φ (d p))
    (n : ℕ) : φ (f n) = φ (g n) := by
  have key : mapAF φ f = mapAF φ g := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_mapAF φ hf) _
      (isMultiplicative_mapAF φ hg)).mpr fun p e hp => ?_
    simp only [mapAF_apply]
    have two : ∀ e, φ (f (p ^ e)) = φ (g (p ^ e)) ∧ φ (f (p ^ (e + 1))) = φ (g (p ^ (e + 1))) := by
      intro e
      induction e with
      | zero => simp [hf.map_one, hg.map_one, hpr p hp]
      | succ e ih =>
        refine ⟨ih.2, ?_⟩
        rw [hfrec p hp, hgrec p hp, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
          hpr p hp, hc p hp, ih.1, ih.2]
    exact (two e).1
  simpa using congrArg (fun F => F n) key

/-- `σ_k(p^{e+2}) = σ_k(p) σ_k(p^{e+1}) − p^k σ_k(pᵉ)`. -/
theorem sigma_prime_pow_rec (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (σ k (p ^ (e + 2)) : ℤ) =
      σ k p * σ k (p ^ (e + 1)) - (p : ℤ) ^ k * σ k (p ^ e) := by
  have hσ : ∀ i, (σ k (p ^ i) : ℤ) = ∑ j ∈ Finset.range (i + 1), ((p : ℤ) ^ k) ^ j := by
    intro i
    rw [sigma_apply_prime_pow hp]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
  have h1 : (σ k p : ℤ) = 1 + (p : ℤ) ^ k := by
    simpa [Finset.sum_range_succ, add_comm] using hσ 1
  rw [h1, hσ, hσ, hσ]
  set x : ℤ := (p : ℤ) ^ k
  rw [show e + 2 + 1 = (e + 1) + 1 + 1 by omega, Finset.sum_range_succ _ (e + 1 + 1),
    Finset.sum_range_succ _ (e + 1)]
  ring

/-- **`τ ≡ σ₁₁ (mod 691)` everywhere if and only if at primes.** -/
theorem ramanujanTau_modEq_iff_prime :
    (∀ n, ramanujanTau n ≡ σ 11 n [ZMOD 691]) ↔
      ∀ p : ℕ, p.Prime → ramanujanTau p ≡ σ 11 p [ZMOD 691] := by
  refine ⟨fun h p _ => h p, fun h n => ?_⟩
  let φ := Int.castRingHom (ZMod 691)
  let σ' : ArithmeticFunction ℤ := ⟨fun n => (σ 11 n : ℤ), by simp⟩
  have hσ' : σ'.IsMultiplicative :=
    ⟨by simp [σ'], fun hmn => by simp [σ', isMultiplicative_sigma.map_mul_of_coprime hmn]⟩
  have := map_eq_of_hecke φ ramanujanTau_isMultiplicative hσ' (fun p => (p : ℤ) ^ 11)
    (fun p => (p : ℤ) ^ 11) (fun p hp e => ramanujanTau_prime_pow hp e)
    (fun p hp e => sigma_prime_pow_rec 11 hp e)
    (fun p hp => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h p hp)) (fun _ _ => rfl) n
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp this

/-- **The Witt reading of Ramanujan's congruence.** Modulo 691, the local `L`-polynomial of `Δ` at
`p` is the image of the Witt vector `[1] + [p^{11}]`: `(1 − X)(1 − p^{11} X)`. -/
theorem heckePoly_tau_mod_691 {p : ℕ} (hp : p.Prime) :
    heckePoly ((ramanujanTau p : ℤ) : ZMod 691) ((p : ZMod 691) ^ 11) =
      wittSeries (teichmuller (1 : ZMod 691) + teichmuller ((p : ZMod 691) ^ 11)).coeff := by
  have h : ((ramanujanTau p : ℤ) : ZMod 691) = 1 + (p : ZMod 691) ^ 11 := by
    have hs : (σ 11 p : ℤ) = 1 + (p : ℤ) ^ 11 := by
      have := sigma_apply_prime_pow (k := 11) (i := 1) hp
      rw [pow_one] at this
      rw [this]
      simp [Finset.sum_range_succ]
    rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (ramanujanTau_congr p), hs]
    push_cast
    ring
  rw [h, ← one_mul ((p : ZMod 691) ^ 11), ← heckePoly_eq_wittSeries]
  ring_nf

/-- **The Witt reading at level 11.** For `p ≠ 11`, modulo 5 the local `L`-polynomial of the
newform of level 11 is the image of `[1] + [p]`: `(1 − X)(1 − pX)`. -/
theorem heckePoly_newform11_mod_5 {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) :
    heckePoly ((newform11 p : ℤ) : ZMod 5) (p : ZMod 5) =
      wittSeries (teichmuller (1 : ZMod 5) + teichmuller (p : ZMod 5)).coeff := by
  have h : ((newform11 p : ℤ) : ZMod 5) = 1 + (p : ZMod 5) := by
    rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (ElevenFive.newform11_prime_modEq hp h11)]
    push_cast
    ring
  rw [h, ← one_mul (p : ZMod 5), ← heckePoly_eq_wittSeries]
  ring_nf

end TauTrack.CauchyDirichlet
