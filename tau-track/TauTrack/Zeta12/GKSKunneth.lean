module

public import Mathlib

/-!
# The modified diagonal is homologically trivial: the Künneth computation

S68, construction sheet `docs/CS-GKS-TRIPLE.md`, item C2a. For a curve `C` with a point `e`, the
Gross–Kudla–Schoen cycle on `C³` is

`Δ_GKS = Δ₁₂₃ − Δ₁₂ − Δ₁₃ − Δ₂₃ + Δ₁ + Δ₂ + Δ₃`,

where `Δ₁₂₃` is the small diagonal, `Δ₁₂ = {(x, x, e)}`, `Δ₁ = {(x, e, e)}` and so on. The cohomology
class of a cycle `Z` is determined by its pairing with the Künneth classes, `a ⊗ b ⊗ c ↦ ∫_Z a b c`,
and on the image of a map `x ↦ (f₁ x, f₂ x, f₃ x)` this is `∫_C f₁*a · f₂*b · f₃*c`. The constant
map to `e` pulls a class back to its value at `e`, the augmentation `ε`. So the class of `Δ_GKS` is
the trilinear form `gksPairing`.

We model `H*(C)` as a `K`-algebra `A` with an augmentation `ε : A →ₐ[K] K` (restriction to `e`) and
a trace `∫ : A →ₗ[K] K` (integration over `C`). Two properties of curves are used: `∫ 1 = 0`
(integration sees only `H²`), and `∫ x y z = 0` when `ε x = ε y = ε z = 0` (`H^{≥3}(C) = 0`).

* `gksPairing_eq`: the form is `∫ (a − ε a)(b − ε b)(c − ε c)`, inclusion–exclusion.
* `gksPairing_eq_zero`: so the class of `Δ_GKS` vanishes: Gross–Schoen's computation (1995,
  Prop. 3.1), here in one line from the cube condition.
* `gksPairing_one_right` and the like: the pairings with `a ⊗ b ⊗ 1` vanish using `∫ 1 = 0` only,
  the cohomological shadow of the projections `C³ → C²` killing `Δ_GKS`.
* `curveModel ω`: for any bilinear form `ω` on `V` (the cup product on `H¹`, symplectic for a curve
  of genus `g` with `V = K^{2g}`), the algebra `K ⊕ V ⊕ K` with
  `(a, v, s)(b, w, t) = (ab, a w + b v, a t + b s + ω v w)`, realised by left multiplications. It
  satisfies both hypotheses (`curveModel_integral_one`, `curveModel_cube`) with
  `∫ v w = ω v w` (`curveModel_integral_mul`), so the statement is about the actual cohomology ring
  of a curve of any genus, not an empty hypothesis.

What is a model here: the identification of cycle classes with these pairings (a cycle class map
and Künneth formula), which no library has (listing of 1 Dec 2026 in `CS-GKS-TRIPLE.md`).
-/

@[expose] public section

namespace TauTrack.Zeta12.GKSKunneth

section Abstract

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K) (I : A →ₗ[K] K)

/-- The pairing of the class of `Δ_GKS` with `a ⊗ b ⊗ c`: the seven pieces `Δ₁₂₃, Δ₁₂, Δ₁₃, Δ₂₃,
Δ₁, Δ₂, Δ₃`, each `∫_C` of the pulled-back classes, the constant map giving `ε`. -/
def gksPairing (a b c : A) : K :=
  I (a * b * c) - I (a * b) * ε c - I (a * c) * ε b - I (b * c) * ε a
    + I a * ε b * ε c + I b * ε a * ε c + I c * ε a * ε b

variable {ε I}

/-- Inclusion–exclusion: the pairing is `∫ (a − ε a)(b − ε b)(c − ε c)`. -/
theorem gksPairing_eq (h1 : I 1 = 0) (a b c : A) :
    gksPairing ε I a b c = I ((a - ε a • 1) * (b - ε b • 1) * (c - ε c • 1)) := by
  simp only [gksPairing, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_sub, map_smul, smul_eq_mul, h1, mul_zero]
  ring

/-- **The class of `Δ_GKS` vanishes** in the Künneth model of a curve. -/
theorem gksPairing_eq_zero (h1 : I 1 = 0)
    (hcube : ∀ x y z : A, ε x = 0 → ε y = 0 → ε z = 0 → I (x * y * z) = 0) (a b c : A) :
    gksPairing ε I a b c = 0 := by
  rw [gksPairing_eq h1]
  exact hcube _ _ _ (by simp) (by simp) (by simp)

/-- Pairing with `a ⊗ b ⊗ 1` (pushing forward to the first two factors) vanishes. -/
theorem gksPairing_one_right (h1 : I 1 = 0) (a b : A) : gksPairing ε I a b 1 = 0 := by
  rw [gksPairing_eq h1]; simp

theorem gksPairing_one_mid (h1 : I 1 = 0) (a c : A) : gksPairing ε I a 1 c = 0 := by
  rw [gksPairing_eq h1]; simp

theorem gksPairing_one_left (h1 : I 1 = 0) (b c : A) : gksPairing ε I 1 b c = 0 := by
  rw [gksPairing_eq h1]; simp

end Abstract

section Model

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (ω : V →ₗ[K] V →ₗ[K] K)

/-- Left multiplication by `(a, v, s)` in `H⁰ ⊕ H¹ ⊕ H²` with cup product `ω` on `H¹`. -/
def mulL (x : K × V × K) : (K × V × K) →ₗ[K] (K × V × K) where
  toFun y := (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1, x.1 * y.2.2 + y.1 * x.2.2 + ω x.2.1 y.2.1)
  map_add' y z := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;>
      first | ring1 | module
  map_smul' c y := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply,
      smul_add, smul_smul, mul_comm c] <;> ring

variable {ω}

@[simp] theorem mulL_apply (x y : K × V × K) :
    mulL ω x y = (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1,
      x.1 * y.2.2 + y.1 * x.2.2 + ω x.2.1 y.2.1) := rfl

theorem mulL_mulL (x y z : K × V × K) : mulL ω x (mulL ω y z) = mulL ω (mulL ω x y) z := by
  ext <;> simp only [mulL_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] <;> first | ring1 | module

theorem mulL_add (x y : K × V × K) : mulL ω (x + y) = mulL ω x + mulL ω y := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.add_apply, mulL_apply]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply] <;>
    first | ring1 | module

theorem mulL_one_zero (y : K × V × K) : mulL ω (1, 0, 0) y = y := by
  ext <;> simp

theorem mulL_apply_unit (x : K × V × K) : mulL ω x (1, 0, 0) = x := by
  ext <;> simp

variable (ω) in
/-- The cohomology ring of a curve: `K ⊕ V ⊕ K` with cup product `ω` on `V`, as the algebra of its
left multiplications. -/
def curveModel : Subalgebra K (Module.End K (K × V × K)) where
  carrier := Set.range (mulL ω)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulL ω x y, LinearMap.ext fun z ↦ (mulL_mulL x y z).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, mulL_add x y⟩
  algebraMap_mem' c := ⟨(c, 0, 0), LinearMap.ext fun z ↦ by
    ext <;> simp [Algebra.algebraMap_eq_smul_one]⟩

/-- The class of `(a, v, s)` in the model. -/
def emb (x : K × V × K) : curveModel ω := ⟨mulL ω x, x, rfl⟩

theorem emb_surjective : Function.Surjective (emb (ω := ω)) := by
  rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

/-- Coordinates of an element of the model: its value on the unit. -/
def coord (f : curveModel ω) : K × V × K := (f : Module.End K (K × V × K)) (1, 0, 0)

@[simp] theorem coord_emb (x : K × V × K) : coord (emb (ω := ω) x) = x := mulL_apply_unit x

theorem coord_mul (f g : curveModel ω) : coord (f * g) = mulL ω (coord f) (coord g) := by
  obtain ⟨x, rfl⟩ := emb_surjective f
  obtain ⟨y, rfl⟩ := emb_surjective g
  simp only [coord_emb]
  exact congrArg (fun h : Module.End K (K × V × K) ↦ h (1, 0, 0)) rfl |>.trans
    (by simp [emb])

variable (ω) in
/-- Restriction to the base point: the `H⁰` coordinate. -/
def augmentation : curveModel ω →ₐ[K] K where
  toFun f := (coord f).1
  map_one' := by simp [coord]
  map_mul' f g := by rw [coord_mul]; rfl
  map_zero' := by simp [coord]
  map_add' f g := by simp [coord]
  commutes' c := by simp [coord, Algebra.algebraMap_eq_smul_one]

variable (ω) in
/-- Integration over the curve: the `H²` coordinate. -/
def integral : curveModel ω →ₗ[K] K where
  toFun f := (coord f).2.2
  map_add' f g := by simp [coord]
  map_smul' c f := by simp [coord]

theorem curveModel_integral_one : integral ω 1 = 0 := by simp [integral, coord]

/-- The pairing on `H¹` is the cup product `ω`. -/
theorem curveModel_integral_mul (v w : V) :
    integral ω (emb (0, v, 0) * emb (0, w, 0)) = ω v w := by
  change (coord (emb (ω := ω) (0, v, 0) * emb (0, w, 0))).2.2 = ω v w
  simp [coord_mul]

theorem curveModel_cube (f g h : curveModel ω) (hf : augmentation ω f = 0)
    (hg : augmentation ω g = 0) (hh : augmentation ω h = 0) : integral ω (f * g * h) = 0 := by
  change (coord f).1 = 0 at hf
  change (coord g).1 = 0 at hg
  change (coord h).1 = 0 at hh
  change (coord (f * g * h)).2.2 = 0
  simp [coord_mul, hf, hg, hh]

/-- **Gross–Schoen in the model of a curve of any genus**: the class of `Δ_GKS` pairs to zero with
every `a ⊗ b ⊗ c`. -/
theorem curveModel_gksPairing_eq_zero (a b c : curveModel ω) :
    gksPairing (augmentation ω) (integral ω) a b c = 0 := by
  apply gksPairing_eq_zero curveModel_integral_one
  intro x y z hx hy hz
  exact curveModel_cube x y z hx hy hz

end Model

end TauTrack.Zeta12.GKSKunneth
