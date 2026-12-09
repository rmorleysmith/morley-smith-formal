module

public import TauTrack.Hub.CheckerboardRoots
public import TauTrack.Hub.D4Certs

/-!
# The `D₄` representation numbers of `D₁₆⁺` and `E₈`

The number of 4-tuples of vectors of a lattice with Gram matrix the Cartan matrix of `D₄`:

* `card_config_D16`: `D₁₆⁺` has `480 · 4368 = 2096640`;
* `card_config_E8`: `E₈` has `240 · 15120 = 3628800`.

The proof is a count by the kernel. `RootConfig.card_codeConfig_of_cert` reduces each count to
`#roots × (fibre at e₀ − e₁)`, given a reflection certificate (`TauTrack.Hub.D4Certs`, generated
by `scripts/numerics/schottky_d4_certs.py`), and `RootConfig.card_fiber_D4` makes the fibre a
nested count of pairwise orthogonal neighbour triples. The certificate's order, its reflection
identities, its coverage of all roots, and the fibre counts `4368` and `15120` are checked by
`decide +kernel`, in the kernel; no compiled code is trusted.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.D4Count

open TauCeti TauCeti.IntegralLattice TauTrack.Hub.RootConfig TauTrack.Hub.CheckerboardRoots
  TauTrack.Hub.D4Certs

/-! ## Inner products on codes -/

/-- `4⟨ρ a, v/2⟩` for an `E₈` code `a`. -/
def ipE : E8Code → (Fin 8 → ℤ) → ℤ
  | .inl q, v => ip4I q v
  | .inr s, v => sgn (s.1 0) * v 0 + sgn (s.1 1) * v 1 + sgn (s.1 2) * v 2 + sgn (s.1 3) * v 3 +
      sgn (s.1 4) * v 4 + sgn (s.1 5) * v 5 + sgn (s.1 6) * v 6 + sgn (s.1 7) * v 7

theorem sum_ρ₂E_mul (a : E8Code) (v : Fin 8 → ℤ) : ∑ l, ρ₂E a l * v l = ipE a v := by
  rcases a with q | s
  · exact sum_ρ₂I_mul q v
  · simp only [ρ₂E, ρ₂H, ipE, Fin.sum_univ_eight]

theorem form_codingD16 (a b : IntCode (8 * 2)) :
    (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)).form (codingD16.ρ a) (codingD16.ρ b) =
      (ip4I a (ρ₂I b) : ℚ) / 4 := by
  show (checkerboardPlusLattice _ _).form (half (ρ₂I a)) (half (ρ₂I b)) = _
  rw [form_half, sum_ρ₂I_mul]

theorem form_codingE8 (h8 : 8 ∣ 8) (a b : E8Code) :
    (checkerboardPlusLattice 8 h8).form ((codingE8 h8).ρ a) ((codingE8 h8).ρ b) =
      (ipE a (ρ₂E b) : ℚ) / 4 := by
  show (checkerboardPlusLattice _ _).form (half (ρ₂E a)) (half (ρ₂E b)) = _
  rw [form_half, sum_ρ₂E_mul]

/-! ## Reflections in doubled coordinates -/

/-- In doubled coordinates the reflection `p − ⟨p, r⟩ r` reads `4k = 4p − 4⟨p, r⟩ r`. -/
theorem half_eq_reflect {m : ℕ} (hm : 8 ∣ m) (k p r : Fin m → ℤ)
    (h : ∀ l, 4 * k l = 4 * p l - (∑ l', p l' * r l') * r l) :
    half k = reflect (checkerboardPlusLattice m hm) (half r) (half p) := by
  funext l
  rw [reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, form_half]
  simp only [half]
  have hq : ((4 * k l : ℤ) : ℚ) = ((4 * p l - (∑ l', p l' * r l') * r l : ℤ) : ℚ) := by rw [h l]
  push_cast at hq ⊢
  linear_combination hq / 8

/-! ## Reading the certificates -/

/-- An integral code from a raw one, if `i < j < m`. -/
def toIntCode (m : ℕ) (q : RawInt) : Option (IntCode m) :=
  if h : q.1 < q.2.1 ∧ q.2.1 < m then
    some ⟨(⟨q.1, by omega⟩, ⟨q.2.1, h.2⟩, q.2.2.1, q.2.2.2), Fin.mk_lt_mk.mpr h.1⟩
  else none

/-- An `E₈` code from a raw one, if it is one. -/
def toE8Code : RawE8 → Option E8Code
  | .inl q => (toIntCode 8 q).map Sum.inl
  | .inr f => if h : Even (Finset.univ.filter fun l => f l = false).card then
      some (.inr ⟨f, h⟩) else none

/-- A triple of codes from a raw triple. -/
def toTriple {R K : Type*} (f : R → Option K) (e : R × R × R) : Option (K × K × K) :=
  match f e.1, f e.2.1, f e.2.2 with
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

/-! ## `D₁₆⁺` -/

/-- The base root `e₀ − e₁` of `D₁₆⁺`. -/
def c16 : IntCode (8 * 2) := ⟨(⟨0, by norm_num⟩, ⟨1, by norm_num⟩, true, false), by decide⟩

/-- The reflection certificate for `D₁₆⁺`. -/
def cert16 : List (IntCode (8 * 2) × IntCode (8 * 2) × IntCode (8 * 2)) :=
  certRaw16.filterMap (toTriple (toIntCode (8 * 2)))

set_option maxRecDepth 100000 in
theorem orderOK_cert16 : orderOK [c16] cert16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem refl_cert16 : ∀ e ∈ cert16, ∀ l, 4 * ρ₂I e.1 l =
    4 * ρ₂I e.2.1 l - ip4I e.2.1 (ρ₂I e.2.2) * ρ₂I e.2.2 l := by decide +kernel

set_option maxRecDepth 100000 in
theorem cover_cert16 : ∀ k : IntCode (8 * 2), k ∈ c16 :: cert16.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem card_intCode16 : Fintype.card (IntCode (8 * 2)) = 480 := by decide +kernel

set_option maxRecDepth 100000 in
theorem count3_16 : count3 (Finset.univ.filter fun a => ip4I c16 (ρ₂I a) = -4)
    (fun a b : IntCode (8 * 2) => ip4I a (ρ₂I b)) = 4368 := by decide +kernel

theorem cartanD4_diag (i : Fin 4) : cartanD4 i i = 2 := by
  rw [cartanD4_eq]; fin_cases i <;> simp

/-- **`D₁₆⁺` represents the `D₄` root lattice `480 · 4368 = 2096640` times.** -/
theorem card_config_D16 :
    Nat.card (Config (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) cartanD4) = 2096640 := by
  rw [card_config_eq_code codingD16 cartanD4_diag,
    card_codeConfig_of_cert codingD16 cartanD4 1 c16 cert16 orderOK_cert16
      (fun e he => half_eq_reflect _ _ _ _ fun l => by
        rw [sum_ρ₂I_mul]; exact refl_cert16 e he l)
      cover_cert16,
    card_fiber_D4 codingD16 _ form_codingD16, card_intCode16, count3_16]

/-! ## `E₈ = D₈⁺` -/

/-- The base root `e₀ − e₁` of `E₈`. -/
def c8 : E8Code := .inl ⟨(⟨0, by norm_num⟩, ⟨1, by norm_num⟩, true, false), by decide⟩

/-- The reflection certificate for `E₈`. -/
def cert8 : List (E8Code × E8Code × E8Code) := certRaw8.filterMap (toTriple toE8Code)

set_option maxRecDepth 100000 in
theorem orderOK_cert8 : orderOK [c8] cert8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem refl_cert8 : ∀ e ∈ cert8, ∀ l, 4 * ρ₂E e.1 l =
    4 * ρ₂E e.2.1 l - ipE e.2.1 (ρ₂E e.2.2) * ρ₂E e.2.2 l := by decide +kernel

set_option maxRecDepth 100000 in
theorem cover_cert8 : ∀ k : E8Code, k ∈ c8 :: cert8.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem card_e8Code : Fintype.card E8Code = 240 := by decide +kernel

set_option maxRecDepth 100000 in
theorem count3_8 : count3 (Finset.univ.filter fun a => ipE c8 (ρ₂E a) = -4)
    (fun a b : E8Code => ipE a (ρ₂E b)) = 15120 := by decide +kernel

/-- **`E₈` represents the `D₄` root lattice `240 · 15120 = 3628800` times.** -/
theorem card_config_E8 (h8 : 8 ∣ 8) :
    Nat.card (Config (checkerboardPlusLattice 8 h8) cartanD4) = 3628800 := by
  rw [card_config_eq_code (codingE8 h8) cartanD4_diag,
    card_codeConfig_of_cert (codingE8 h8) cartanD4 1 c8 cert8 orderOK_cert8
      (fun e he => half_eq_reflect _ _ _ _ fun l => by
        rw [sum_ρ₂E_mul]; exact refl_cert8 e he l)
      cover_cert8,
    card_fiber_D4 (codingE8 h8) _ (form_codingE8 h8), card_e8Code, count3_8]

end TauTrack.Hub.D4Count
