module

public import TauTrack.Siegel.ThetaFourier
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.Algebra.Module.ZLattice.RealModel

/-!
# Counting root configurations

For an integral lattice `M` and a rational matrix `T` with `2` on the diagonal, the tuples of
lattice vectors with Gram matrix `T` are tuples of roots. This file turns their number into a
finite count that the kernel can evaluate.

* `repNumber_realModel`: the representation numbers of the real model `M.realModel` (the ones
  in the Fourier coefficients of `siegelTheta`) are counts of `Config M T`.
* `card_config_congr`: isometric lattices have the same counts.
* `RootCoding`: a coding of the roots of `M` by a finite type `K`.
* `card_codeConfig_of_cert`: the count is `#roots × (the count with one entry fixed at a root
  c₀)`, given a certificate listing every root as an iterated reflection of `c₀`. Reflections are
  isometries that permute the roots, so all fibres have the same size.
* `card_fiber_D4`: for `T` the Cartan matrix of `D₄` and `c₀` the central root, the fibre is the
  number of ordered triples of neighbours of `c₀` (`⟨c₀, a⟩ = −1`) that are pairwise orthogonal.

The method is the classical one for counting root subsystems: transitivity of the Weyl group on
the roots of a simply laced root system, and the count at one root.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.RootConfig

open TauCeti TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (M : IntegralLattice V)
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Configurations -/

/-- Tuples of lattice vectors with Gram matrix `T`. -/
def Config (T : Matrix n n ℚ) : Type _ :=
  {y : n → M.carrier // ∀ i j, M.form (y i) (y j) = T i j}

variable {M} in
/-- Isometric lattices have equinumerous configurations. -/
theorem card_config_congr {W : Type*} [AddCommGroup W] [Module ℚ W] {M' : IntegralLattice W}
    (e : TauCeti.IntegralLattice.Isometry M M') (T : Matrix n n ℚ) :
    Nat.card (Config M T) = Nat.card (Config M' T) := by
  refine Nat.card_congr
    { toFun := fun y => ⟨fun i => ⟨e (y.1 i), (e.apply_mem_carrier_iff _).2 (y.1 i).2⟩,
        fun i j => by simpa using y.2 i j⟩
      invFun := fun y => ⟨fun i => ⟨e.symm (y.1 i), (e.symm.apply_mem_carrier_iff _).2 (y.1 i).2⟩,
        fun i j => by simpa using y.2 i j⟩
      left_inv := fun y => Subtype.ext (funext fun i => Subtype.ext (by simp))
      right_inv := fun y => Subtype.ext (funext fun i => Subtype.ext (by simp)) }

open TauTrack.Siegel in
/-- **The representation numbers of the real model are configuration counts.** -/
theorem repNumber_realModel (hM : M.IsPosDef) (T : Matrix n n ℤ) :
    repNumber (M.realModel hM) (T.map (Int.cast : ℤ → ℝ)) =
      Nat.card (Config M (T.map (Int.cast : ℤ → ℚ))) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨fun i => (M.realModelCarrierEquiv hM).symm (x.1 i), fun i j => ?_⟩
      invFun := fun y => ⟨fun i => M.realModelCarrierEquiv hM (y.1 i), ?_⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun y => Subtype.ext (funext fun i => by simp) }
  · have h := congrFun (congrFun x.2 i) j
    rw [gramL_apply, Matrix.map_apply] at h
    have hx : ∀ k, ((x.1 k : M.RealModelSpace hM)) =
        M.realModelMap hM ((M.realModelCarrierEquiv hM).symm (x.1 k)) := fun k => by
      rw [← coe_realModelCarrierEquiv, LinearEquiv.apply_symm_apply]
    rw [hx i, hx j, inner_realModelMap] at h
    rw [Matrix.map_apply]
    exact_mod_cast h
  · ext i j
    rw [gramL_apply, Matrix.map_apply, coe_realModelCarrierEquiv, coe_realModelCarrierEquiv,
      inner_realModelMap, y.2 i j, Matrix.map_apply]
    push_cast
    rfl

/-! ## Reflections in roots -/

/-- The reflection `x ↦ x − ⟨x, r⟩ r`. -/
def reflect (r x : V) : V := x - M.form x r • r

theorem form_reflect {r : V} (hr : M.form r r = 2) (x y : V) :
    M.form (reflect M r x) (reflect M r y) = M.form x y := by
  have hs : M.form r y = M.form y r := M.isSymm.eq r y
  simp only [reflect, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hr, hs]
  ring

theorem reflect_reflect {r : V} (hr : M.form r r = 2) (x : V) :
    reflect M r (reflect M r x) = x := by
  simp only [reflect, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hr]
  module

theorem reflect_mem {r x : V} (hr : r ∈ M.carrier) (hx : x ∈ M.carrier) :
    reflect M r x ∈ M.carrier := by
  have h := M.integralForm_cast ⟨x, hx⟩ ⟨r, hr⟩
  simp only at h
  rw [reflect, ← h, Int.cast_smul_eq_zsmul]
  exact M.carrier.sub_mem hx (zsmul_mem hr _)

/-! ## Codings of the roots -/

/-- A coding of the roots (norm-2 vectors) of `M` by a finite type `K`. -/
structure RootCoding (K : Type*) where
  /-- The root with a given code. -/
  ρ : K → V
  mem : ∀ k, ρ k ∈ M.carrier
  norm : ∀ k, M.form (ρ k) (ρ k) = 2
  inj : Function.Injective ρ
  surj : ∀ x ∈ M.carrier, M.form x x = 2 → ∃ k, ρ k = x

variable {M} {K : Type*} [Fintype K] [DecidableEq K] (C : RootCoding M K)

/-- The reflection in the root with code `r`, on codes. -/
noncomputable def RootCoding.refl (r k : K) : K :=
  (C.surj _ (reflect_mem M (C.mem r) (C.mem k))
    (by rw [form_reflect M (C.norm r)]; exact C.norm k)).choose

theorem RootCoding.ρ_refl (r k : K) : C.ρ (C.refl r k) = reflect M (C.ρ r) (C.ρ k) :=
  (C.surj _ (reflect_mem M (C.mem r) (C.mem k))
    (by rw [form_reflect M (C.norm r)]; exact C.norm k)).choose_spec

theorem RootCoding.refl_refl (r k : K) : C.refl r (C.refl r k) = k :=
  C.inj (by rw [C.ρ_refl, C.ρ_refl, reflect_reflect M (C.norm r)])

/-- Configurations of codes. -/
def CodeConfig (T : Matrix n n ℚ) : Type _ :=
  {κ : n → K // ∀ i j, M.form (C.ρ (κ i)) (C.ρ (κ j)) = T i j}

noncomputable instance (T : Matrix n n ℚ) : Fintype (CodeConfig C T) := by
  classical
  unfold CodeConfig; infer_instance

/-- If every diagonal entry of `T` is `2`, configurations are configurations of codes. -/
theorem card_config_eq_code {T : Matrix n n ℚ} (hT : ∀ i, T i i = 2) :
    Nat.card (Config M T) = Fintype.card (CodeConfig C T) := by
  have hcode : ∀ y : Config M T, ∀ i, ∃ k, C.ρ k = (y.1 i : V) := fun y i =>
    C.surj _ (y.1 i).2 (by rw [y.2 i i, hT i])
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun y => ⟨fun i => (hcode y i).choose, fun i j => by
        rw [(hcode y i).choose_spec, (hcode y j).choose_spec]; exact y.2 i j⟩
      invFun := fun κ => ⟨fun i => ⟨C.ρ (κ.1 i), C.mem _⟩, κ.2⟩
      left_inv := fun y => Subtype.ext (funext fun i => Subtype.ext (hcode y i).choose_spec)
      right_inv := fun κ => Subtype.ext (funext fun i => C.inj (hcode _ i).choose_spec) }

/-- The fibre of the code configurations over the code at position `o`. -/
def Fiber (T : Matrix n n ℚ) (o : n) (c : K) : Type _ := {κ : CodeConfig C T // κ.1 o = c}

noncomputable instance (T : Matrix n n ℚ) (o : n) (c : K) : Fintype (Fiber C T o c) := by
  classical
  unfold Fiber; infer_instance

theorem card_codeConfig_eq_sum (T : Matrix n n ℚ) (o : n) :
    Fintype.card (CodeConfig C T) = ∑ c : K, Fintype.card (Fiber C T o c) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun κ : CodeConfig C T => κ.1 o).symm

/-- **Reflections preserve the fibre counts.** -/
theorem card_fiber_refl (T : Matrix n n ℚ) (o : n) (r c : K) :
    Fintype.card (Fiber C T o (C.refl r c)) = Fintype.card (Fiber C T o c) := by
  refine Fintype.card_congr
    { toFun := fun κ => ⟨⟨fun i => C.refl r (κ.1.1 i), fun i j => ?_⟩, ?_⟩
      invFun := fun κ => ⟨⟨fun i => C.refl r (κ.1.1 i), fun i j => ?_⟩, ?_⟩
      left_inv := fun κ => ?_
      right_inv := fun κ => ?_ }
  · rw [C.ρ_refl, C.ρ_refl, form_reflect M (C.norm r)]; exact κ.1.2 i j
  · simp only; rw [κ.2, C.refl_refl]
  · rw [C.ρ_refl, C.ρ_refl, form_reflect M (C.norm r)]; exact κ.1.2 i j
  · simp only; rw [κ.2]
  · apply Subtype.ext; apply Subtype.ext; funext i; simp [C.refl_refl]
  · apply Subtype.ext; apply Subtype.ext; funext i; simp [C.refl_refl]

/-! ## Reachability by a certificate -/

/-- The order condition of a certificate: each entry `(k, p, r)` has `p` among the codes seen
before it. -/
def orderOK : List K → List (K × K × K) → Bool
  | _, [] => true
  | seen, e :: rest => decide (e.2.1 ∈ seen) && orderOK (e.1 :: seen) rest

/-- **Reachability.** If a certificate is ordered and each entry `(k, p, r)` has `k` the
reflection of `p` in `r`, every code it reaches has the fibre count of the base codes. -/
theorem card_fiber_of_cert (T : Matrix n n ℚ) (o : n) (c₀ : K) :
    ∀ (seen : List K) (cert : List (K × K × K)),
      (∀ s ∈ seen, Fintype.card (Fiber C T o s) = Fintype.card (Fiber C T o c₀)) →
      orderOK seen cert = true →
      (∀ e ∈ cert, C.ρ e.1 = reflect M (C.ρ e.2.2) (C.ρ e.2.1)) →
      ∀ k ∈ seen ++ cert.map Prod.fst,
        Fintype.card (Fiber C T o k) = Fintype.card (Fiber C T o c₀)
  | seen, [], hs, _, _ => by simpa using hs
  | seen, e :: rest, hs, hord, hρ => by
    simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq] at hord
    have he : e.1 = C.refl e.2.2 e.2.1 :=
      C.inj (by rw [C.ρ_refl]; exact hρ e (List.mem_cons_self ..))
    have hs' : ∀ s ∈ e.1 :: seen,
        Fintype.card (Fiber C T o s) = Fintype.card (Fiber C T o c₀) := by
      intro s hs1
      rcases List.mem_cons.1 hs1 with rfl | h
      · rw [he, card_fiber_refl]; exact hs _ hord.1
      · exact hs s h
    have ih := card_fiber_of_cert T o c₀ (e.1 :: seen) rest hs' hord.2
      (fun e' he' => hρ e' (List.mem_cons_of_mem _ he'))
    intro k hk
    simp only [List.map_cons, List.mem_append, List.mem_cons] at hk
    apply ih
    simp only [List.mem_append, List.mem_cons]
    tauto

/-- **The count is the number of roots times one fibre.** -/
theorem card_codeConfig_of_cert (T : Matrix n n ℚ) (o : n) (c₀ : K) (cert : List (K × K × K))
    (hord : orderOK [c₀] cert = true)
    (hρ : ∀ e ∈ cert, C.ρ e.1 = reflect M (C.ρ e.2.2) (C.ρ e.2.1))
    (hcov : ∀ k : K, k ∈ c₀ :: cert.map Prod.fst) :
    Fintype.card (CodeConfig C T) = Fintype.card K * Fintype.card (Fiber C T o c₀) := by
  rw [card_codeConfig_eq_sum C T o, Finset.card_univ.symm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact card_fiber_of_cert C T o c₀ [c₀] cert (by simp) hord hρ k (by simpa using hcov k)

/-! ## The `D₄` fibre as a nested count -/

/-- Ordered triples from `N`, pairwise orthogonal for `ip`, as a nested count. -/
def count3 {K : Type*} [DecidableEq K] (N : Finset K) (ip : K → K → ℤ) : ℕ :=
  ∑ a ∈ N, ∑ b ∈ N, (N.filter fun d => ip a b = 0 ∧ ip a d = 0 ∧ ip b d = 0).card

/-- The Cartan matrix of `D₄` over `ℚ` (centre `1`, leaves `0, 2, 3`). -/
abbrev cartanD4 : Matrix (Fin 4) (Fin 4) ℚ := (CartanMatrix.D 4).map (Int.cast : ℤ → ℚ)

theorem cartanD4_eq : cartanD4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CartanMatrix.D]

/-- **The `D₄` fibre at a central root `c₀`** counts ordered triples of neighbours of `c₀`
(`⟨c₀, a⟩ = −1`) that are pairwise orthogonal. Here `ip = 4 ⟨·, ·⟩` on codes. -/
theorem card_fiber_D4 (ip : K → K → ℤ) (hip : ∀ a b, M.form (C.ρ a) (C.ρ b) = (ip a b : ℚ) / 4)
    (c₀ : K) :
    Fintype.card (Fiber C cartanD4 1 c₀) = count3 (Finset.univ.filter fun a => ip c₀ a = -4) ip := by
  have hip' : ∀ a b, ip a b = 4 * M.form (C.ρ a) (C.ρ b) := fun a b => by rw [hip]; ring
  have hsymm : ∀ a b, M.form (C.ρ a) (C.ρ b) = M.form (C.ρ b) (C.ρ a) := fun a b => M.isSymm.eq _ _
  let Q : K × K × K → Prop := fun p => ip c₀ p.1 = -4 ∧ ip c₀ p.2.1 = -4 ∧ ip c₀ p.2.2 = -4 ∧
    ip p.1 p.2.1 = 0 ∧ ip p.1 p.2.2 = 0 ∧ ip p.2.1 p.2.2 = 0
  have hform : ∀ a b (z : ℚ), M.form (C.ρ a) (C.ρ b) = z ↔ ip a b = 4 * z := fun a b z => by
    rw [hip]; constructor <;> intro h
    · have : (ip a b : ℚ) = 4 * z := by linarith
      exact_mod_cast this
    · rw [h]; ring
  let e : Fiber C cartanD4 1 c₀ ≃ {p : K × K × K // Q p} :=
    { toFun := fun κ => ⟨(κ.1.1 0, κ.1.1 2, κ.1.1 3), by
        have h := κ.1.2
        have h1 := κ.2
        simp only [cartanD4_eq] at h
        have t : ∀ i j, (ip (κ.1.1 i) (κ.1.1 j) : ℚ) = 4 * cartanD4 i j := fun i j =>
          (hform _ _ _).1 (κ.1.2 i j)
        simp only [cartanD4_eq] at t
        have t10 := t 1 0; have t12 := t 1 2; have t13 := t 1 3
        have t02 := t 0 2; have t03 := t 0 3; have t23 := t 2 3
        simp only [h1] at t10 t12 t13
        norm_num at t10 t12 t13 t02 t03 t23
        exact ⟨by exact_mod_cast t10, by exact_mod_cast t12, by exact_mod_cast t13,
          by exact_mod_cast t02, by exact_mod_cast t03, by exact_mod_cast t23⟩⟩
      invFun := fun p => ⟨⟨![p.1.1, c₀, p.1.2.1, p.1.2.2], fun i j => by
        obtain ⟨h10, h12, h13, h02, h03, h23⟩ := p.2
        have hd : ∀ a, ip a a = 8 := fun a => by
          have := (hform _ _ _).1 (C.norm a); norm_num at this; exact_mod_cast this
        have hs : ∀ a b, ip a b = ip b a := fun a b => by
          have := hip' a b; rw [hsymm, ← hip'] at this; exact_mod_cast this
        refine (hform _ _ _).2 ?_
        rw [cartanD4_eq]
        fin_cases i <;> fin_cases j <;>
          simp [hd, h10, h12, h13, h02, h03, h23, hs _ c₀, hs p.1.2.1 p.1.1, hs p.1.2.2 p.1.1,
            hs p.1.2.2 p.1.2.1] <;> norm_num⟩, rfl⟩
      left_inv := fun κ => by
        apply Subtype.ext; apply Subtype.ext
        funext i
        fin_cases i <;> simp [κ.2]
      right_inv := fun p => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hfil : (Finset.univ.filter Q) = ((Finset.univ.filter fun a => ip c₀ a = -4) ×ˢ
      (Finset.univ.filter fun a => ip c₀ a = -4) ×ˢ (Finset.univ.filter fun a => ip c₀ a = -4)).filter
      fun p => ip p.1 p.2.1 = 0 ∧ ip p.1 p.2.2 = 0 ∧ ip p.2.1 p.2.2 = 0 := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Q]; tauto
  rw [hfil, count3, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

end TauTrack.Hub.RootConfig
