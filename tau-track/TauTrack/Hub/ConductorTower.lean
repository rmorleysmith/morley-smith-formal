module

public import TauTrack.Hub.RelativePencil
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
public import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Hub: the conductor tower in genus one, by orders and by Bell series

In an imaginary quadratic field `K` with character `χ`, the orders containing `ℤ[π]` at a prime `ℓ`
are `O_{ℓ^j} = ℤ + ℓ^j O_K` for `j ≤ a`, where `ℓ^a` is the `ℓ`-part of the conductor of `ℤ[π]`.
This file proves two things about them.

* `picWeight_prime_pow`, `sum_picWeight_prime_pow`: by TauCeti's class number formula for orders
  (Cox 7.24, `card_pic_intAddMulOrder_mul_index_eq`), each order contributes
  `#Pic(O_{ℓ^j})·[O_K^× : O_{ℓ^j}^×] = h_K·ℓ^{j−1}(ℓ − χ(ℓ))`. The sum over the tower is `h_K` times
  Cohen's local factor `σ₁(ℓ^a) − χ(ℓ)σ₁(ℓ^{a−1})` (`sum_picWeight_eq_cohen`). So the genus-one order
  sum of G8 is a sum of Picard groups. Its factor is `cohen_local_orders`, which is S65's `cohen_G` at
  `k′ = 0` (`cohen_kplus_local`).
* `cohen_bellSeries`: the Bell series of the tower is
  `Σ_a (σ₁(ℓ^a) − χσ₁(ℓ^{a−1}))·X^a = (1 − χX)/((1 − X)(1 − ℓX))`. That is the local factor of
  `ζ(s)ζ(s − 1)/L(s, χ)`, the Dirichlet series of `μχ ⋆ σ₁`. In `N` it holds for any `N`, so over
  `K⁺` it is the factor at `N𝔩` of `ζ_{K⁺}(s)ζ_{K⁺}(s − 1)/L_{K⁺}(s, χ)`.

This is the Eisenstein side. The order sums and their Bell series are built from `ζ`, `L` and `σ`.
Cusp forms such as `τ` are what the weighted moments leave once these are taken out
(`Hub/TauFromCurves.lean`). Their own Euler products come from Hecke, not from the order sum.

Credits: Dedekind and Weber for orders; Cox (*Primes of the form x² + ny²*, Theorem 7.24) for the
class number of orders, formalised in TauCeti; Hurwitz and Kronecker for `H`; Cohen (1975).
-/

@[expose] public section

open PowerSeries TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
  TauCeti.Multiquadratic

namespace TauTrack.Hub

variable {K : Type*} [Field K] [NumberField K]

/-- `#Pic(O_f)·[O_K^× : O_f^×]`, the weight of the order of conductor `f`. -/
noncomputable def picWeight (K : Type*) [Field K] [NumberField K] (f : ℕ) [NeZero f] : ℤ :=
  (Nat.card (Pic (intAddMulOrder K f)) : ℤ) *
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* NumberField.RingOfIntegers K)).range.index

theorem picWeight_one (hK : Module.finrank ℚ K = 2) :
    picWeight K 1 = Nat.card (ClassGroup (NumberField.RingOfIntegers K)) := by
  rw [picWeight, card_pic_intAddMulOrder_mul_index_eq hK 1]
  simp

/-- **One step of the tower**: `#Pic(O_{ℓ^{j+1}})·[O_K^× : O^×] = h_K·(ℓ^{j+1} − χ(ℓ)ℓ^j)`. -/
theorem picWeight_prime_pow (hK : Module.finrank ℚ K = 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ)
    [NeZero (ℓ ^ (j + 1))] :
    picWeight K (ℓ ^ (j + 1)) = Nat.card (ClassGroup (NumberField.RingOfIntegers K)) *
      ((ℓ : ℤ) ^ (j + 1) -
        fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ *
          (ℓ : ℤ) ^ j) := by
  rw [picWeight, card_pic_intAddMulOrder_mul_index_eq hK, Nat.primeFactors_prime_pow
    (Nat.succ_ne_zero j) hℓ, Finset.prod_singleton, hℓ.factorization_pow,
    Finsupp.single_eq_same, Nat.add_sub_cancel]
  ring

/-- **The tower sums to Cohen's factor**:
`Σ_{j ≤ a} #Pic(O_{ℓ^j})·[O_K^× : O^×] = h_K·(1 + Σ_{j < a}(ℓ^{j+1} − χ(ℓ)ℓ^j))`. -/
theorem sum_picWeight_prime_pow (hK : Module.finrank ℚ K = 2) {ℓ : ℕ} (hℓ : ℓ.Prime)
    [NeZero ℓ] (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), picWeight K (ℓ ^ j) =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) *
        (1 + ∑ j ∈ Finset.range a, ((ℓ : ℤ) ^ (j + 1) -
          fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ *
            (ℓ : ℤ) ^ j)) := by
  rw [Finset.sum_range_succ', mul_add, mul_one, add_comm, Finset.mul_sum]
  congr 1
  · simp only [pow_zero]; exact picWeight_one hK
  · exact Finset.sum_congr rfl fun j _ ↦ picWeight_prime_pow hK hℓ j

/-- **The order sum of genus one is Cohen's function**: over `ℂ`,
`Σ_{j ≤ a} #Pic(O_{ℓ^j})·[O_K^× : O^×] = h_K·(σ₁(ℓ^a) − χ(ℓ)σ₁(ℓ^{a−1}))`. -/
theorem sum_picWeight_eq_cohen (hK : Module.finrank ℚ K = 2) {ℓ : ℕ} (hℓ : ℓ.Prime)
    [NeZero ℓ] (a : ℕ) :
    ((∑ j ∈ Finset.range (a + 1), picWeight K (ℓ ^ j) : ℤ) : ℂ) =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) *
        (Siegel.sigP ℓ (a + 1) -
          (fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ : ℂ) *
            Siegel.sigP ℓ a) := by
  rw [sum_picWeight_prime_pow hK hℓ a, cohen_local_orders]
  push_cast
  ring

/-! ### The Bell series of the tower -/

theorem sigP_series_mul_one_sub (N : ℂ) :
    mk (fun a ↦ Siegel.sigP N (a + 1)) * (1 - X) = mk (fun a ↦ N ^ a) := by
  ext n
  rcases n with _ | n
  · simp [Siegel.sigP]
  · rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk, Siegel.sigP,
      Siegel.sigP, Finset.sum_range_succ (n := n + 1)]
    ring

theorem geom_series_mul (N : ℂ) : mk (fun a ↦ N ^ a) * (1 - C N * X) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_succ_mul_X, mul_comm, coeff_C_mul, coeff_mk,
      coeff_mk, coeff_one]
    simp [pow_succ]
    ring

/-- **The Bell series of the conductor tower**:
`(Σ_a (σ₁(N^a) − χσ₁(N^{a−1}))X^a)·(1 − X)(1 − NX) = 1 − χX`, the local factor of
`ζ(s)ζ(s − 1)/L(s, χ)` at a prime of norm `N`. -/
theorem cohen_bellSeries (N χ : ℂ) :
    mk (fun a ↦ Siegel.sigP N (a + 1) - χ * Siegel.sigP N a) * ((1 - X) * (1 - C N * X)) =
      1 - C χ * X := by
  have hshift : mk (fun a ↦ Siegel.sigP N (a + 1) - χ * Siegel.sigP N a) =
      mk (fun a ↦ Siegel.sigP N (a + 1)) * (1 - C χ * X) := by
    ext n
    rcases n with _ | n
    · simp [Siegel.sigP]
    · rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_succ_mul_X, mul_comm, coeff_C_mul,
        coeff_mk, coeff_mk, coeff_mk]
  rw [hshift, mul_comm (mk _) (1 - C χ * X), mul_assoc, ← mul_assoc (mk _),
    sigP_series_mul_one_sub, geom_series_mul, mul_one]

/-! ### When `w_K = 2`, the weight is the class number of the order -/

/-- **The unit index is `1` when `w_K = 2`.** In an imaginary quadratic field whose only roots of
unity are `±1`, every unit is `±1`, so it already lies in every order. -/
theorem unitIndex_eq_one (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    (hw : NumberField.Units.torsionOrder K = 2) (f : ℕ) [NeZero f] :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* NumberField.RingOfIntegers K)).range.index = 1 := by
  rw [Subgroup.index_eq_one, eq_top_iff]
  intro u _
  have hu : u ∈ NumberField.Units.torsion K := by
    rw [TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hK]; trivial
  rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two hw ⟨u, hu⟩
    with h | h
  · simp only at h; rw [h]; exact Subgroup.one_mem _
  · simp only at h
    rw [h]
    refine ⟨-1, Units.ext ?_⟩
    simp

/-- With `w_K = 2`, the weight of the order of conductor `f` is its class number. -/
theorem picWeight_eq_card_pic (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    (hw : NumberField.Units.torsionOrder K = 2) (f : ℕ) [NeZero f] :
    picWeight K f = Nat.card (Pic (intAddMulOrder K f)) := by
  rw [picWeight, unitIndex_eq_one hK hw, Nat.cast_one, mul_one]

/-- **The class numbers up the tower** (`w_K = 2`):
`Σ_{j ≤ a} h(ℤ + ℓ^j O_K) = h_K·(σ₁(ℓ^a) − χ(ℓ)σ₁(ℓ^{a−1}))`. -/
theorem sum_card_pic_eq_cohen (hK : Module.finrank ℚ K = 2) [NumberField.IsTotallyComplex K]
    (hw : NumberField.Units.torsionOrder K = 2) {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), (Nat.card (Pic (intAddMulOrder K (ℓ ^ j))) : ℂ)) =
      Nat.card (ClassGroup (NumberField.RingOfIntegers K)) *
        (Siegel.sigP ℓ (a + 1) -
          (fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ : ℂ) *
            Siegel.sigP ℓ a) := by
  rw [← sum_picWeight_eq_cohen hK hℓ a]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by rw [picWeight_eq_card_pic hK hw]; push_cast; rfl

end TauTrack.Hub
