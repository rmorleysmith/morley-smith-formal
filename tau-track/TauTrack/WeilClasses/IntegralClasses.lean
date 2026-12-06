module

public import TauTrack.WeilClasses.PureSpinor
public import TauTrack.CyclesOnTori.AbelJacobiClass
import Mathlib.Tactic

/-!
# Integral classes: `θ^c/c!` is a primitive vector of `Λ^{2c}(ℤ^{2g})`

S47 and stage 2 work in `Λ^*ℝ^{2g}`, which forgets the lattice. Here the classes live in the exterior algebra of a
module over any commutative ring `R` (for `R = ℤ`: the lattice `Λ^*H₁(A, ℤ)`).

* `divPowL ν l m`: the `m`-th elementary symmetric function of the classes `ν_k`, `k` in the list `l`, in any ring,
  by the recursion `e_{m+1}(k :: l) = e_{m+1}(l) + ν_k·e_m(l)`. `map_divPowL`: ring homomorphisms preserve it.
* `sum_pow_eq_factorial_smul_divPowL`: **`(Σ ν_k)^m = m!·e_m(ν)`** for commuting classes of square zero. So
  `e_m = θ^m/m!` is the divided power, and it is defined over `ℤ`.
* `contractLeft_pair_mul`: `δ ⌟ (x ∧ y ∧ z) = δ(x)·(y ∧ z) − δ(y)·(x ∧ z) + x ∧ y ∧ (δ ⌟ z)`.
* `DualFrame a b α β`: vectors `a_k, b_k` and functionals `α_k, β_k` dual to them.
* `contractLeft_divPowL_mul`, `contractLeft_divPowL`: a functional that kills every `a_j, b_j` of the list passes
  through `e_m`.
* `lower_divPowL`: **`β_k ⌟ (α_k ⌟ e_{m+1}(k :: l)) = e_m(l)`**: two contractions act as `∂/∂ν_k`.
* `exists_dual_divPowL_eq_one`: **for `c ≤ |l|` there is a linear functional `φ` on the exterior algebra with
  `φ(e_c) = 1`.**
* `isUnit_of_divPowL_eq_smul`: **`e_c` is primitive**: if `e_c = m·x` then `m` is a unit.
* `dvd_of_smul_eq_smul_divPowL`: if `n·x = m·e_c` then `n ∣ m`: the line through `e_c` meets the lattice in `ℤ·e_c`.
* `dvd_factorial_of_sum_pow_eq_smul`: **`θ^c` is divisible by `c!` and by nothing more**: if `θ^c = m·x` then `m ∣ c!`.
* The standard lattice `ℤ^{2g} = ℤ^{Fin g ⊕ Fin g}`: `latticeTheta g`, `latticeDivPow g c`, `latticeTheta_pow`
  (`θ^c = c!·e_c`), `latticeDivPow_primitive` (`e_c = m·x ⟹ m = ±1`), `latticeDivPow_saturated`,
  `dvd_factorial_of_latticeTheta_pow`.
* `latticeToReal g`, the ring homomorphism `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}`, and `latticeToReal_divPow`: **it carries `e_c` to
  S47's `esymmClass g c`**, which is a Hodge class at every `Z ∈ ℍ_g` (stage 2, `esymmClass_mem_siegel`).
  `latticeDivPow_hodge`: so `e_c` is an integral Hodge class on every principally polarised torus, and it is
  primitive.

S48 stage 11(a) (`docs/batches/S48-progress.md`).
-/

@[expose] public section

open ExteriorAlgebra

namespace TauTrack.WeilClasses

open TauTrack.CyclesOnTori

local notation:70 δ " ⌟ " s:71 => (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm _ _)) δ) s

/-! ### Divided powers of a sum of classes, in any ring -/

section DivPow

variable {A : Type*} [Ring A] {κ : Type*}

/-- `e_m(ν)`: the `m`-th elementary symmetric function of the classes `ν_k`, `k` in the list. -/
def divPowL (ν : κ → A) : List κ → ℕ → A
  | _, 0 => 1
  | [], _ + 1 => 0
  | k :: l, m + 1 => divPowL ν l (m + 1) + ν k * divPowL ν l m

@[simp]
theorem divPowL_zero (ν : κ → A) (l : List κ) : divPowL ν l 0 = 1 := by
  cases l <;> simp [divPowL]

@[simp]
theorem divPowL_nil_succ (ν : κ → A) (m : ℕ) : divPowL ν [] (m + 1) = 0 := by
  simp [divPowL]

theorem divPowL_cons_succ (ν : κ → A) (k : κ) (l : List κ) (m : ℕ) :
    divPowL ν (k :: l) (m + 1) = divPowL ν l (m + 1) + ν k * divPowL ν l m := by
  simp [divPowL]

/-- Ring homomorphisms preserve `e_m`. -/
theorem map_divPowL {B : Type*} [Ring B] (f : A →+* B) (ν : κ → A) (l : List κ) (m : ℕ) :
    f (divPowL ν l m) = divPowL (fun k => f (ν k)) l m := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons k l ih =>
    cases m with
    | zero => simp
    | succ m => rw [divPowL_cons_succ, divPowL_cons_succ, map_add, map_mul, ih, ih]

/-- For commuting `x, s` with `x² = 0`: `(x + s)^{m+1} = s^{m+1} + (m + 1)·x·s^m`. -/
theorem add_pow_succ_of_mul_self_eq_zero {x s : A} (hc : Commute x s) (hx : x * x = 0) (m : ℕ) :
    (x + s) ^ (m + 1) = s ^ (m + 1) + (m + 1) • (x * s ^ m) := by
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    have hxs : x * s ^ m * x = 0 := by
      rw [mul_assoc, ← (hc.pow_right m).eq, ← mul_assoc, hx, zero_mul]
    have hsx : s ^ (m + 1) * x = x * s ^ (m + 1) := ((hc.pow_right (m + 1)).eq).symm
    have e1 : (s ^ (m + 1) + (m + 1) • (x * s ^ m)) * (x + s) =
        s ^ (m + 1) * x + s ^ (m + 1) * s + ((m + 1) • (x * s ^ m * x) + (m + 1) • (x * s ^ m * s)) := by
      rw [add_mul, mul_add, smul_mul_assoc, mul_add, smul_add]
    rw [pow_succ, ih, e1, hxs, hsx, smul_zero, zero_add, mul_assoc x, ← pow_succ, ← pow_succ,
      succ_nsmul (x * s ^ (m + 1)) (m + 1)]
    abel

/-- **`(Σ ν_k)^m = m!·e_m(ν)`** for commuting classes of square zero. -/
theorem sum_pow_eq_factorial_smul_divPowL (ν : κ → A) (hcomm : ∀ i j, Commute (ν i) (ν j))
    (hsq : ∀ i, ν i * ν i = 0) (l : List κ) (m : ℕ) :
    (l.map ν).sum ^ m = m.factorial • divPowL ν l m := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons k l ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hc : Commute (ν k) (l.map ν).sum := by
        refine Commute.list_sum_right _ _ fun y hy => ?_
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        exact hcomm k j
      rw [List.map_cons, List.sum_cons, add_pow_succ_of_mul_self_eq_zero hc (hsq k), ih, ih,
        divPowL_cons_succ, smul_add, mul_smul_comm, smul_smul, Nat.factorial_succ]

end DivPow

/-! ### Contractions -/

section Contraction

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {κ : Type*}

/-- The class of the pair `a_k ∧ b_k`. -/
def pairClass (a b : κ → M) (k : κ) : ExteriorAlgebra R M :=
  ι R (a k) * ι R (b k)

theorem pairClass_mul_self (a b : κ → M) (k : κ) :
    pairClass (R := R) a b k * pairClass a b k = 0 :=
  wedgePair_mul_self (a k) (b k)

theorem pairClass_commute (a b : κ → M) (i j : κ) :
    Commute (pairClass (R := R) a b i) (pairClass a b j) :=
  wedgePair_commute (a i) (b i) (a j) (b j)

/-- `δ ⌟ (x ∧ y ∧ z) = δ(x)·(y ∧ z) − δ(y)·(x ∧ z) + x ∧ y ∧ (δ ⌟ z)`. -/
theorem contractLeft_pair_mul (d : Module.Dual R M) (x y : M) (z : ExteriorAlgebra R M) :
    d ⌟ (ι R x * ι R y * z) = d x • (ι R y * z) - d y • (ι R x * z) + ι R x * ι R y * (d ⌟ z) := by
  rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, mul_sub,
    mul_smul_comm, mul_assoc]
  abel

/-- Vectors `a_k, b_k` with functionals `α_k, β_k` dual to them. -/
structure DualFrame [DecidableEq κ] (a b : κ → M) (α β : κ → Module.Dual R M) : Prop where
  αa : ∀ i j, α i (a j) = if i = j then 1 else 0
  αb : ∀ i j, α i (b j) = 0
  βa : ∀ i j, β i (a j) = 0
  βb : ∀ i j, β i (b j) = if i = j then 1 else 0

/-- A functional that kills every `a_j, b_j` of the list passes through `e_m`. -/
theorem contractLeft_divPowL_mul (a b : κ → M) (d : Module.Dual R M) (l : List κ)
    (hd : ∀ j ∈ l, d (a j) = 0 ∧ d (b j) = 0) (m : ℕ) (z : ExteriorAlgebra R M) :
    d ⌟ (divPowL (pairClass a b) l m * z) = divPowL (pairClass a b) l m * (d ⌟ z) := by
  induction l generalizing m z with
  | nil => cases m <;> simp
  | cons k l ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hl : ∀ j ∈ l, d (a j) = 0 ∧ d (b j) = 0 := fun j hj => hd j (List.mem_cons_of_mem k hj)
      obtain ⟨hka, hkb⟩ := hd k List.mem_cons_self
      rw [divPowL_cons_succ, add_mul, add_mul, map_add, ih hl, pairClass, mul_assoc (ι R (a k) * ι R (b k)),
        contractLeft_pair_mul, hka, hkb, zero_smul, zero_smul, sub_zero, zero_add, ih hl]
      simp only [mul_assoc]

theorem contractLeft_divPowL (a b : κ → M) (d : Module.Dual R M) (l : List κ)
    (hd : ∀ j ∈ l, d (a j) = 0 ∧ d (b j) = 0) (m : ℕ) :
    d ⌟ (divPowL (pairClass (R := R) a b) l m) = 0 := by
  have h := contractLeft_divPowL_mul a b d l hd m 1
  rwa [mul_one, CliffordAlgebra.contractLeft_one, mul_zero] at h

variable [DecidableEq κ]

/-- **Two contractions lower the degree**: `β_k ⌟ (α_k ⌟ e_{m+1}(k :: l)) = e_m(l)` when `k ∉ l`. -/
theorem lower_divPowL {a b : κ → M} {α β : κ → Module.Dual R M} (h : DualFrame a b α β) (k : κ)
    (l : List κ) (hk : k ∉ l) (m : ℕ) :
    β k ⌟ (α k ⌟ (divPowL (pairClass a b) (k :: l) (m + 1))) = divPowL (pairClass (R := R) a b) l m := by
  have hne : ∀ j ∈ l, k ≠ j := fun j hj e => hk (by rw [e]; exact hj)
  have hα : ∀ j ∈ l, α k (a j) = 0 ∧ α k (b j) = 0 := fun j hj =>
    ⟨by simp [h.αa, hne j hj], h.αb k j⟩
  have hβ : ∀ j ∈ l, β k (a j) = 0 ∧ β k (b j) = 0 := fun j hj =>
    ⟨h.βa k j, by simp [h.βb, hne j hj]⟩
  have hαk : α k (a k) = 1 := by simp [h.αa]
  have hβk : β k (b k) = 1 := by simp [h.βb]
  rw [divPowL_cons_succ, map_add, contractLeft_divPowL a b (α k) l hα, zero_add, pairClass,
    contractLeft_pair_mul, contractLeft_divPowL a b (α k) l hα, mul_zero, add_zero, hαk,
    h.αb, one_smul, zero_smul, sub_zero, CliffordAlgebra.contractLeft_ι_mul,
    contractLeft_divPowL a b (β k) l hβ, mul_zero, sub_zero, hβk, one_smul]

/-- For `c ≤ |l|` some composite of contractions sends `e_c` to `1`. -/
theorem exists_linearMap_divPowL_eq_one {a b : κ → M} {α β : κ → Module.Dual R M} (h : DualFrame a b α β)
    (l : List κ) (hl : l.Nodup) (c : ℕ) (hc : c ≤ l.length) :
    ∃ Φ : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M, Φ (divPowL (pairClass a b) l c) = 1 := by
  induction l generalizing c with
  | nil =>
    obtain rfl : c = 0 := by simpa using hc
    exact ⟨LinearMap.id, by simp⟩
  | cons k l ih =>
    cases c with
    | zero => exact ⟨LinearMap.id, by simp⟩
    | succ c =>
      obtain ⟨hk, hl'⟩ := List.nodup_cons.1 hl
      obtain ⟨Φ, hΦ⟩ := ih hl' c (by simpa using hc)
      refine ⟨Φ ∘ₗ CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (β k) ∘ₗ
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (α k), ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, lower_divPowL h k l hk c, hΦ]

/-- **A linear functional with value `1` on `e_c`**, for `c ≤ |l|`. -/
theorem exists_dual_divPowL_eq_one {a b : κ → M} {α β : κ → Module.Dual R M} (h : DualFrame a b α β)
    (l : List κ) (hl : l.Nodup) (c : ℕ) (hc : c ≤ l.length) :
    ∃ φ : Module.Dual R (ExteriorAlgebra R M), φ (divPowL (pairClass a b) l c) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_divPowL_eq_one h l hl c hc
  refine ⟨(ExteriorAlgebra.algebraMapInv (R := R) (M := M)).toLinearMap ∘ₗ Φ, ?_⟩
  rw [LinearMap.comp_apply, hΦ, AlgHom.toLinearMap_apply, map_one]

/-- **`e_c` is primitive**: if `e_c = m·x` then `m` is a unit. -/
theorem isUnit_of_divPowL_eq_smul {a b : κ → M} {α β : κ → Module.Dual R M} (h : DualFrame a b α β)
    (l : List κ) (hl : l.Nodup) (c : ℕ) (hc : c ≤ l.length) {m : R} {x : ExteriorAlgebra R M}
    (hx : divPowL (pairClass a b) l c = m • x) : IsUnit m := by
  obtain ⟨φ, hφ⟩ := exists_dual_divPowL_eq_one h l hl c hc
  rw [hx, map_smul, smul_eq_mul] at hφ
  exact IsUnit.of_mul_eq_one _ hφ

/-- **The line through `e_c` meets the lattice in the multiples of `e_c`**: if `n·x = m·e_c` then `n ∣ m`. -/
theorem dvd_of_smul_eq_smul_divPowL {a b : κ → M} {α β : κ → Module.Dual R M} (h : DualFrame a b α β)
    (l : List κ) (hl : l.Nodup) (c : ℕ) (hc : c ≤ l.length) {m n : R} {x : ExteriorAlgebra R M}
    (hx : n • x = m • divPowL (pairClass a b) l c) : n ∣ m := by
  obtain ⟨φ, hφ⟩ := exists_dual_divPowL_eq_one h l hl c hc
  have h2 := congrArg φ hx
  rw [map_smul, map_smul, hφ, smul_eq_mul, smul_eq_mul, mul_one] at h2
  exact ⟨φ x, h2.symm⟩

/-- **`θ^c` is divisible by `c!` and by nothing more**: if `θ^c = m·x` then `m ∣ c!`. -/
theorem dvd_factorial_of_sum_pow_eq_smul {a b : κ → M} {α β : κ → Module.Dual R M} (h : DualFrame a b α β)
    (l : List κ) (hl : l.Nodup) (c : ℕ) (hc : c ≤ l.length) {m : R} {x : ExteriorAlgebra R M}
    (hx : (l.map (pairClass a b)).sum ^ c = m • x) : m ∣ (c.factorial : R) := by
  obtain ⟨φ, hφ⟩ := exists_dual_divPowL_eq_one h l hl c hc
  rw [sum_pow_eq_factorial_smul_divPowL _ (pairClass_commute a b) (pairClass_mul_self a b)] at hx
  have h2 := congrArg φ hx
  rw [map_nsmul, hφ, map_smul, smul_eq_mul, nsmul_eq_mul, mul_one] at h2
  exact ⟨φ x, h2⟩

end Contraction

/-! ### The standard lattice -/

section Lattice

variable (R : Type*) [CommRing R] (κ : Type*) [DecidableEq κ]

/-- The basis vector `a_k` of `R^{κ ⊕ κ}`. -/
def stdA (k : κ) : κ ⊕ κ → R := Pi.single (Sum.inl k) 1

/-- The basis vector `b_k` of `R^{κ ⊕ κ}`. -/
def stdB (k : κ) : κ ⊕ κ → R := Pi.single (Sum.inr k) 1

/-- The standard basis of `R^{κ ⊕ κ}` with the coordinate functionals is a dual frame. -/
theorem dualFrame_std :
    DualFrame (R := R) (stdA R κ) (stdB R κ)
      (fun k => (LinearMap.proj (Sum.inl k) : Module.Dual R (κ ⊕ κ → R)))
      (fun k => (LinearMap.proj (Sum.inr k) : Module.Dual R (κ ⊕ κ → R))) where
  αa i j := by simp [stdA, Pi.single_apply]
  αb i j := by simp [stdB]
  βa i j := by simp [stdA]
  βb i j := by simp [stdB, Pi.single_apply]

end Lattice

section Integers

open TauTrack.CyclesOnTori TauTrack.HodgeStructures TauTrack.Siegel
open scoped IsMulCommutative

variable {g : ℕ}

/-- `θ = Σ a_k ∧ b_k` in `Λ²ℤ^{2g}`. -/
def latticeTheta (g : ℕ) : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ) :=
  ∑ k : Fin g, pairClass (stdA ℤ (Fin g)) (stdB ℤ (Fin g)) k

/-- `θ^c/c!` in `Λ^{2c}ℤ^{2g}`: the sum of the products of `c` of the classes `a_k ∧ b_k`. -/
def latticeDivPow (g c : ℕ) : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ) :=
  divPowL (pairClass (stdA ℤ (Fin g)) (stdB ℤ (Fin g))) (List.finRange g) c

theorem latticeTheta_eq (g : ℕ) :
    latticeTheta g = ((List.finRange g).map (pairClass (stdA ℤ (Fin g)) (stdB ℤ (Fin g)))).sum := by
  rw [latticeTheta, Fin.sum_univ_def]

/-- **`θ^c = c!·(θ^c/c!)`** in the integral exterior algebra. -/
theorem latticeTheta_pow (g c : ℕ) : latticeTheta g ^ c = c.factorial • latticeDivPow g c := by
  rw [latticeTheta_eq, sum_pow_eq_factorial_smul_divPowL _ (pairClass_commute _ _) (pairClass_mul_self _ _),
    latticeDivPow]

/-- **`θ^c/c!` is a primitive vector of the lattice `Λ^{2c}ℤ^{2g}`**, for `c ≤ g`. -/
theorem latticeDivPow_primitive {c : ℕ} (hc : c ≤ g) {m : ℤ} {x : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ)}
    (hx : latticeDivPow g c = m • x) : m = 1 ∨ m = -1 :=
  Int.isUnit_iff.1 (isUnit_of_divPowL_eq_smul (dualFrame_std ℤ (Fin g)) (List.finRange g)
    (List.nodup_finRange g) c (by simpa using hc) hx)

/-- **The rational line through `θ^c` meets the lattice in `ℤ·θ^c/c!`**: if `n·x = m·(θ^c/c!)` with `x` integral,
then `n ∣ m`. -/
theorem latticeDivPow_saturated {c : ℕ} (hc : c ≤ g) {m n : ℤ} {x : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ)}
    (hx : n • x = m • latticeDivPow g c) : n ∣ m :=
  dvd_of_smul_eq_smul_divPowL (dualFrame_std ℤ (Fin g)) (List.finRange g) (List.nodup_finRange g) c
    (by simpa using hc) hx

/-- **`θ^c` is divisible by `c!` and by nothing more**, for `c ≤ g`. -/
theorem dvd_factorial_of_latticeTheta_pow {c : ℕ} (hc : c ≤ g) {m : ℤ}
    {x : ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ)} (hx : latticeTheta g ^ c = m • x) :
    m ∣ (c.factorial : ℤ) := by
  rw [latticeTheta_eq] at hx
  exact dvd_factorial_of_sum_pow_eq_smul (dualFrame_std ℤ (Fin g)) (List.finRange g)
    (List.nodup_finRange g) c (by simpa using hc) hx

/-! ### From the lattice to `Λ^*ℝ^{2g}` -/

/-- In a commutative ring `e_m` of a list without repetition is S46's `esymmF` of its set. -/
theorem esymmF_toFinset_eq_divPowL {C : Type*} [CommRing C] {κ : Type*} [DecidableEq κ] (x : κ → C)
    (l : List κ) (hl : l.Nodup) (m : ℕ) : esymmF l.toFinset x m = divPowL x l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => simp [esymmF_zero]
    | succ m => simp [esymmF_empty_succ]
  | cons k l ih =>
    obtain ⟨hk, hl'⟩ := List.nodup_cons.1 hl
    cases m with
    | zero => simp [esymmF_zero]
    | succ m =>
      rw [List.toFinset_cons, esymmF_insert (by simpa using hk), ih hl', ih hl', divPowL_cons_succ]

/-- S47's `esymmClass` is `e_c` of the axis classes. -/
theorem esymmClass_eq_divPowL (g c : ℕ) :
    esymmClass g c = divPowL (axisClass (g := g)) (List.finRange g) c := by
  have h := esymmF_toFinset_eq_divPowL (axisClass' (g := g)) (List.finRange g) (List.nodup_finRange g) c
  rw [List.toFinset_finRange] at h
  have h2 := congrArg (axisAlg g).val.toRingHom h
  rw [map_divPowL] at h2
  exact h2

/-- The linear map `ℤ^{2g} → Λ^*ℝ^{2g}`, `v ↦ ι(v)`. -/
noncomputable def latticeToRealLin (g : ℕ) : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] ExteriorAlgebra ℝ (Eg g) :=
  ((ι ℝ : Eg g →ₗ[ℝ] ExteriorAlgebra ℝ (Eg g)).toAddMonoidHom.comp
    ((Int.castAddHom ℝ).compLeft (Fin g ⊕ Fin g))).toIntLinearMap

/-- **The ring homomorphism `Λ^*ℤ^{2g} → Λ^*ℝ^{2g}`.** -/
noncomputable def latticeToReal (g : ℕ) :
    ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ) →+* ExteriorAlgebra ℝ (Eg g) :=
  (ExteriorAlgebra.lift ℤ ⟨latticeToRealLin g, fun _ => ι_sq_zero _⟩ :
    ExteriorAlgebra ℤ (Fin g ⊕ Fin g → ℤ) →ₐ[ℤ] ExteriorAlgebra ℝ (Eg g)).toRingHom

theorem latticeToReal_ι (v : Fin g ⊕ Fin g → ℤ) :
    latticeToReal g (ι ℤ v) = ι ℝ (fun j => (v j : ℝ)) := by
  simp [latticeToReal, latticeToRealLin]
  rfl

theorem latticeToReal_pairClass (k : Fin g) :
    latticeToReal g (pairClass (stdA ℤ (Fin g)) (stdB ℤ (Fin g)) k) = axisClass k := by
  have ha : (fun j => ((stdA ℤ (Fin g) k j : ℤ) : ℝ)) = eg (Sum.inl k) := by
    funext j
    simp [stdA, eg, Pi.single_apply]
  have hb : (fun j => ((stdB ℤ (Fin g) k j : ℤ) : ℝ)) = eg (Sum.inr k) := by
    funext j
    simp [stdB, eg, Pi.single_apply]
  rw [pairClass, map_mul, latticeToReal_ι, latticeToReal_ι, ha, hb, axisClass]

/-- **The integral class `θ^c/c!` maps to S47's real class `esymmClass g c`.** -/
theorem latticeToReal_divPow (g c : ℕ) : latticeToReal g (latticeDivPow g c) = esymmClass g c := by
  rw [latticeDivPow, map_divPowL, esymmClass_eq_divPowL]
  congr 1
  funext k
  exact latticeToReal_pairClass k

/-- **`θ^c/c!` is an integral Hodge class on every principally polarised torus**: its image in `Λ^*ℝ^{2g}` is
fixed by the Deligne circle of `Z`, for every `Z ∈ ℍ_g`. With `latticeDivPow_primitive` it is primitive. -/
theorem latticeDivPow_hodge (Z : SiegelUpperHalfSpace (Fin g)) (c : ℕ) :
    latticeToReal g (latticeDivPow g c) ∈ hodgeSubalgebra (siegelJ Z).mulVecLin := by
  rw [latticeToReal_divPow]
  exact esymmClass_mem_siegel Z c

end Integers

end TauTrack.WeilClasses
