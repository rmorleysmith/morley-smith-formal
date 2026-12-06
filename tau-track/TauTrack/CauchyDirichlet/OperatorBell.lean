module

public import TauTrack.CauchyDirichlet.Hecke
public import TauTrack.CauchyDirichlet.Brandt
import Mathlib.Tactic

/-!
# The operator Bell series of the Hecke operators

`Bell.lean` sieves a multiplicative arithmetic function at a prime by
`(∑ f(pᵉ) Yᵉ) (1 − aY + cY²) = 1`. This file proves the same identity one level up, for the Hecke
operators themselves, before any eigenform is chosen:

  `(1 − T_p Y + p^{k−1} Y²) · ∑_{e ≥ 0} T_{pᵉ} Yᵉ = 1`

in the power series ring over the (noncommutative) ring of `ℂ`-linear endomorphisms of `ℂ⟦q⟧`.

* `mul_bellOf_eq_one`: in any ring `A`, a sequence with `T₀ = 1`, `T₁ = t` and
  `T_{e+2} = t T_{e+1} − c T_e` has generating series inverse to `1 − tY + cY²`, for central `c`.
* `heckeLin k n`: `heckeSeries k n` as a `ℂ`-linear endomorphism of `ℂ⟦q⟧`.
* `heckeSeries_prime_pow_succ_succ`: the recursion
  `T_p T_{p^{e+1}} = T_{p^{e+2}} + p^{k−1} T_{pᵉ}`, on every `q`-series, from `T_{pᵉ} =
  ∑ᵢ p^{i(k−1)} V_{pⁱ} U_{p^{e−i}}` and the relations `U_p V_{p^{i+1}} = V_{pⁱ}`, `U_p V_1 U_{pᵉ} =
  U_{p^{e+1}}`.
* `heckeBell_mul`: **the operator Bell series**,
  `(1 − T_p Y + p^{k−1} Y²) · ∑ T_{pᵉ} Yᵉ = 1` in `(End ℂ⟦q⟧)⟦Y⟧`.
* `heckeSeries_coprime_mul`: `T_m T_n = T_{mn}` for coprime `m, n`, on every `q`-series. With
  `heckeBell_mul`, `n ↦ T_n` is a multiplicative function with values in the operators, whose Bell
  series at each `p` is `(1 − T_p Y + p^{k−1} Y²)⁻¹`: the formal Euler product
  `∑ T_n n^{−s} = ∏_p (1 − T_p p^{−s} + p^{k−1−2s})⁻¹`.
* `BrandtSystem.powB`, `BrandtSystem.brandtBell_mul`: the same for Brandt matrices, whose
  prime-power matrices are defined by the recursion with `c = p`.

Hecke's theory (1937). The identities hold on all `q`-series because they hold already for the
operators `U_d, V_a`; modularity is used only to say that the operators preserve modular forms.
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.CauchyDirichlet

/-! ## The abstract sieve in a noncommutative ring -/

section Abstract

variable {A : Type*} [Ring A]

/-- The generating series `∑ T_e Yᵉ`. -/
noncomputable def bellOf (T : ℕ → A) : PowerSeries A := PowerSeries.mk T

/-- `1 − tY + cY²` over a ring `A`. -/
noncomputable def heckePolyOf (t c : A) : PowerSeries A := 1 - C t * X + C c * X ^ 2

theorem coeff_heckePolyOf_mul (t c : A) (F : PowerSeries A) (n : ℕ) :
    coeff n (heckePolyOf t c * F) =
      coeff n F - (if 1 ≤ n then t * coeff (n - 1) F else 0) +
        (if 2 ≤ n then c * coeff (n - 2) F else 0) := by
  rw [heckePolyOf, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    coeff_C_mul, coeff_C_mul, show (X : PowerSeries A) * F = X ^ 1 * F by rw [pow_one],
    coeff_X_pow_mul', coeff_X_pow_mul', mul_ite, mul_ite, mul_zero, mul_zero]

/-- **The sieve, over any ring.** If `T₀ = 1`, `T₁ = t` and `T_{e+2} = t T_{e+1} − c T_e`, then
`(1 − tY + cY²) ∑ T_e Yᵉ = 1`. -/
theorem mul_bellOf_eq_one (t c : A) (T : ℕ → A) (h0 : T 0 = 1) (h1 : T 1 = t)
    (hrec : ∀ e, t * T (e + 1) = T (e + 2) + c * T e) :
    heckePolyOf t c * bellOf T = 1 := by
  ext n
  rw [coeff_heckePolyOf_mul, coeff_one]
  simp only [bellOf, coeff_mk]
  rcases n with _ | _ | e
  · simp [h0]
  · simp [h0, h1]
  · simp only [show 1 ≤ e + 1 + 1 by omega, show 2 ≤ e + 1 + 1 by omega, ite_true,
      show e + 1 + 1 - 1 = e + 1 by omega, show e + 1 + 1 - 2 = e by omega, hrec]
    simp

end Abstract

/-! ## Hecke operators as endomorphisms -/

/-- `heckeSeries k n` as a `ℂ`-linear endomorphism of `ℂ⟦q⟧`. -/
noncomputable def heckeLin (k : ℤ) (n : ℕ) : Module.End ℂ ℂ⟦X⟧ where
  toFun := heckeSeries k n
  map_add' F G := by
    ext m
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' a F := by
    ext m
    simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem heckeLin_apply (k : ℤ) (n : ℕ) (F : ℂ⟦X⟧) : heckeLin k n F = heckeSeries k n F :=
  rfl

theorem U_one (F : ℂ⟦X⟧) : U 1 F = F := by ext m; simp

theorem U_U (a b : ℕ) (F : ℂ⟦X⟧) : U a (U b F) = U (b * a) F := by
  ext m; simp [mul_assoc]

theorem U_V_mul {a : ℕ} (ha : a ≠ 0) (b : ℕ) (F : ℂ⟦X⟧) : U a (V (a * b) F) = V b F := by
  ext m
  simp only [coeff_U, coeff_V]
  by_cases hb : b ∣ m
  · obtain ⟨j, rfl⟩ := hb
    rw [ite_eq_left (show a * b ∣ a * (b * j) from mul_dvd_mul_left a ⟨j, rfl⟩),
      ite_eq_left (show b ∣ b * j from ⟨j, rfl⟩)]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · rw [show a * (b * j) = (a * b) * j by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) hb0),
        Nat.mul_div_cancel_left _ hb0]
  · rw [ite_eq_right (fun h => hb (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha) h)),
      ite_eq_right hb]

theorem heckeSeries_one (k : ℤ) (F : ℂ⟦X⟧) : heckeSeries k 1 F = F := by
  rw [heckeSeries_eq_sum k one_ne_zero, Nat.divisors_one, Finset.sum_singleton]
  simp [V_one_left, U_one]

/-- `T_{pᵉ} = ∑_{i ≤ e} p^{i(k−1)} V_{pⁱ} U_{p^{e−i}}`. -/
theorem heckeSeries_prime_pow (k : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) (F : ℂ⟦X⟧) :
    heckeSeries k (p ^ e) F =
      ∑ i ∈ range (e + 1), ((p : ℂ) ^ (k - 1)) ^ i • V (p ^ i) (U (p ^ (e - i)) F) := by
  rw [heckeSeries_eq_sum k (pow_ne_zero _ hp.ne_zero), Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
    ← zpow_mul, mul_comm]

/-- **The Hecke recursion on every `q`-series**: `T_p T_{p^{e+1}} = T_{p^{e+2}} + p^{k−1} T_{pᵉ}`. -/
theorem heckeSeries_prime_pow_succ_succ (k : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) (F : ℂ⟦X⟧) :
    heckeSeries k p (heckeSeries k (p ^ (e + 1)) F) =
      heckeSeries k (p ^ (e + 2)) F + (p : ℂ) ^ (k - 1) • heckeSeries k (p ^ e) F := by
  have hp0 := hp.ne_zero
  rw [heckeSeries_prime k hp, heckeSeries_prime_pow k hp, heckeSeries_prime_pow k hp,
    heckeSeries_prime_pow k hp]
  set c : ℂ := (p : ℂ) ^ (k - 1)
  -- `U_p` of the sum
  have hU : U p (∑ i ∈ range (e + 1 + 1), c ^ i • V (p ^ i) (U (p ^ (e + 1 - i)) F)) =
      U (p ^ (e + 2)) F +
        ∑ i ∈ range (e + 1), c ^ (i + 1) • V (p ^ i) (U (p ^ (e - i)) F) := by
    have hlin : ∀ (s : Finset ℕ) (G : ℕ → ℂ⟦X⟧) (a : ℕ → ℂ),
        U p (∑ i ∈ s, a i • G i) = ∑ i ∈ s, a i • U p (G i) := by
      intro s G a
      ext m
      simp [map_sum]
    rw [hlin, Finset.sum_range_succ']
    have h0 : c ^ 0 • U p (V (p ^ 0) (U (p ^ (e + 1 - 0)) F)) = U (p ^ (e + 2)) F := by
      rw [pow_zero, one_smul, pow_zero, V_one_left, Nat.sub_zero, U_U, ← pow_succ]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ' p i, U_V_mul hp0, show e + 1 - (i + 1) = e - i by omega]
  have hV : c • V p (∑ i ∈ range (e + 1 + 1), c ^ i • V (p ^ i) (U (p ^ (e + 1 - i)) F)) =
      ∑ i ∈ range (e + 1 + 1), c ^ (i + 1) • V (p ^ (i + 1)) (U (p ^ (e + 1 - i)) F) := by
    have hVlin : ∀ (s : Finset ℕ) (G : ℕ → ℂ⟦X⟧) (a : ℕ → ℂ),
        V p (∑ i ∈ s, a i • G i) = ∑ i ∈ s, a i • V p (G i) := by
      intro s G a
      ext m
      simp only [coeff_V, map_sum, coeff_smul, smul_eq_mul]
      split_ifs <;> simp
    rw [hVlin, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V_V hp0 (pow_ne_zero _ hp0), smul_smul, ← pow_succ', ← pow_succ']
  rw [hU, hV]
  -- assemble: `T_{p^{e+2}} = U_{p^{e+2}} + ∑_{i ≤ e+1} c^{i+1} V_{p^{i+1}} U_{p^{e+1−i}}`
  rw [show e + 2 + 1 = e + 1 + 1 + 1 by omega, Finset.sum_range_succ' _ (e + 1 + 1)]
  simp only [pow_zero, one_smul, V_one_left, Nat.sub_zero,
    show ∀ i, e + 2 - (i + 1) = e + 1 - i from fun i => by omega]
  rw [Finset.smul_sum]
  simp only [smul_smul, ← pow_succ']
  abel

/-- The Hecke operators at `pᵉ` and their Bell series in `(End ℂ⟦q⟧)⟦Y⟧`. -/
noncomputable def heckeBell (k : ℤ) (p : ℕ) : PowerSeries (Module.End ℂ ℂ⟦X⟧) :=
  bellOf fun e => heckeLin k (p ^ e)

/-- **The operator Bell series.** `(1 − T_p Y + p^{k−1} Y²) · ∑_{e ≥ 0} T_{pᵉ} Yᵉ = 1` in the power
series ring over the endomorphisms of `ℂ⟦q⟧`. -/
theorem heckeBell_mul (k : ℤ) {p : ℕ} (hp : p.Prime) :
    heckePolyOf (heckeLin k p) (((p : ℂ) ^ (k - 1)) • 1) * heckeBell k p = 1 := by
  refine mul_bellOf_eq_one _ _ _ ?_ ?_ fun e => ?_
  · ext1 F
    simp [heckeSeries_one]
  · simp
  · ext1 F
    simp only [mul_apply_eq_comp, heckeLin_apply,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact heckeSeries_prime_pow_succ_succ k hp e F

/-! ## Coprime multiplicativity -/

theorem U_sum_smul (d : ℕ) (s : Finset ℕ) (G : ℕ → ℂ⟦X⟧) (a : ℕ → ℂ) :
    U d (∑ i ∈ s, a i • G i) = ∑ i ∈ s, a i • U d (G i) := by
  ext m
  simp [map_sum]

theorem V_sum_smul (d : ℕ) (s : Finset ℕ) (G : ℕ → ℂ⟦X⟧) (a : ℕ → ℂ) :
    V d (∑ i ∈ s, a i • G i) = ∑ i ∈ s, a i • V d (G i) := by
  ext m
  simp only [coeff_V, map_sum, coeff_smul, smul_eq_mul]
  split_ifs <;> simp

/-- `U_d V_b = V_b U_d` for coprime `d, b`. -/
theorem U_V_comm {d b : ℕ} (h : d.Coprime b) (F : ℂ⟦X⟧) : U d (V b F) = V b (U d F) := by
  ext m
  simp only [coeff_U, coeff_V]
  by_cases hb : b ∣ m
  · obtain ⟨j, rfl⟩ := hb
    rw [ite_eq_left (dvd_mul_of_dvd_right ⟨j, rfl⟩ d), ite_eq_left ⟨j, rfl⟩]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · rw [show d * (b * j) = b * (d * j) by ring, Nat.mul_div_cancel_left _ hb0,
        Nat.mul_div_cancel_left _ hb0]
  · rw [ite_eq_right (fun h' => hb ((Nat.Coprime.dvd_mul_left h.symm).mp h')), ite_eq_right hb]

/-- **`T_m T_n = T_{mn}` for coprime `m, n`**, on every `q`-series. -/
theorem heckeSeries_coprime_mul (k : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n)
    (F : ℂ⟦X⟧) : heckeSeries k m (heckeSeries k n F) = heckeSeries k (m * n) F := by
  rw [heckeSeries_eq_sum k hn, heckeSeries_eq_sum k hm, heckeSeries_eq_sum k (mul_ne_zero hm hn),
    Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image fun x hx y hy h => hmn.mul_injOn_divisors hx hy h, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [U_sum_smul, V_sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha' := Nat.dvd_of_mem_divisors ha
  have hb' := Nat.dvd_of_mem_divisors hb
  have hcop : (m / a).Coprime b :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd ha') (Nat.Coprime.coprime_dvd_right hb' hmn)
  rw [U_V_comm hcop, V_V (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb).ne', U_U,
    smul_smul, Nat.cast_mul, mul_zpow, mul_comm (n / b), Nat.div_mul_div_comm ha' hb']

/-- The same at the level of endomorphisms: `n ↦ T_n` is multiplicative. -/
theorem heckeLin_coprime_mul (k : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    heckeLin k m * heckeLin k n = heckeLin k (m * n) := by
  ext1 F
  rw [mul_apply_eq_comp]
  exact heckeSeries_coprime_mul k hm hn hmn F

/-! ## Brandt matrices -/

namespace BrandtSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The prime-power Brandt matrices, from `B(1) = 1`, `B(p)` and
`B(p^{e+2}) = B(p) B(p^{e+1}) − p B(pᵉ)`. -/
def powB (Bp : Matrix ι ι ℤ) (p : ℤ) : ℕ → Matrix ι ι ℤ
  | 0 => 1
  | 1 => Bp
  | e + 2 => Bp * powB Bp p (e + 1) - p • powB Bp p e

/-- **The Brandt Bell series**: `(1 − B(p) Y + p Y²) · ∑ B(pᵉ) Yᵉ = 1`. -/
theorem brandtBell_mul (Bp : Matrix ι ι ℤ) (p : ℤ) :
    heckePolyOf Bp (p • 1) * bellOf (powB Bp p) = 1 :=
  mul_bellOf_eq_one _ _ _ rfl rfl fun e => by
    simp only [powB, smul_mul_assoc, one_mul]
    abel

end BrandtSystem

end TauTrack.CauchyDirichlet
