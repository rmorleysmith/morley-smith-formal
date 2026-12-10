module

public import TauTrack.GaloisSelmer.FLSplit
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimeField

/-!
# The Fontaine–Laffaille functor in rank one: a period object and `jump j ↦ ω^j`

Step 3 (c′) of S74 (`docs/S74-GALOIS-SELMER.md`). Fontaine–Laffaille's contravariant functor is
`T*(M) = Hom_{Fil,φ}(M, A)` for a period object `A` with a Galois action. For objects killed by `p`
the period object is a quotient of `O_{K̄}/p`, with `Fil^i` the multiples of `π^i`, `π^{p−1} = −p`, and
`φ_i = p^{−i}φ`: `φ_i(π^i y) = (π^i y)^p / p^i = (−1)^i π^i y^p`. This file builds that object in
TauCeti's category of filtered Frobenius modules over `(𝔽_p, id, 0)` and computes `T*` on rank one.

* `frobDiv`, `frobDiv_pow_mul`: `φ_i(π^i y) = (−1)^i π^i y^p` is well defined on `π^i R` in any
  `𝔽_p`-algebra (`π^i(y − y′) = 0` gives `π^i(y − y′)^p = 0`).
* **`flPeriod π hπ`**: for `π^{p−1} = 0`, the filtered Frobenius module on `R` with
  `Fil^i = π^{max(i,0)} R` and these divided Frobenius maps (zero in negative degrees).
* **`flPeriodHom g c hg`**: a ring endomorphism with `g π = c π`, `c ∈ 𝔽_p`, is an endomorphism of
  the period object (`c^p = c`). So a group acting on `R` this way acts on
  `T*(M) = (M ⟶ flPeriod π hπ)` by composition.
* **`homRankOneEquiv`**: for the rank-one object of jump `j` with `φ^j = u`, morphisms into any `E`
  over `(W, id, 0)` are the `x ∈ Fil^j E` with `φ^j x = u x`.
* **`IsTamePeriod p ι π`**: `R` spanned over a field `k` by `1` and `π R`, `π^{p−1} = 0`, and
  `π^{p−2}` killed by no nonzero scalar. For `0 ≤ j ≤ p − 2` and `u ≠ 0`:
  - `IsTamePeriod.mem_rankOne_iff`, `hom_rankOne_iff`: `T*(M_j(u)) = {c π^j : c^p = (−1)^j u c}`;
  - **`hom_rankOne_inertia`**: a ring endomorphism fixing `k` with `π ↦ ζπ` acts by `ζ^j`;
  - **`hom_rankOne_frob`**: one fixing `π` and acting as `a ↦ a^p` on `k` acts by `(−1)^j u`;
  - `hom_rankOne_eq_smul`: `T*(M_j(u))` has `𝔽_p`-dimension at most one;
  - `exists_hom_rankOne_ne_zero_of_isAlgClosed`: it is nonzero when `k` is algebraically closed.
* **The model** `k[π]/(π^{p−1})` (`AdjoinRoot`), the tame part of `O_{K̄}/p` for
  `K̄ ⊇ ℚ_p^{ur}(π)`, `π^{p−1} = −p`: `isTamePeriod_adjoinRoot`, with inertia
  `tamePeriodInertia ζ` and Frobenius `tamePeriodFrob`. **`flRankOne_adjoinRoot`** collects the
  four statements above on it; `exists_hom_rankOne_zmod`: over `k = 𝔽_p` with `u = (−1)^j`, the
  vector `π^j` is a nonzero element of `T*(M_j)`.

So the rank-one object of jump `j` goes to `ω^j ⊗ unr((−1)^j u)`, with `ζ = ω(σ)` for `σ` in
inertia. This is the convention used in `FLSplit.lean`. The link to `G_{ℚ_p}`: inertia acts on
`π = (−p)^{1/(p−1)}` by `σ(π) = ζ(σ)π`, `ζ(σ)` TauCeti's `inertiaKummerCharacter (p − 1) _ (−p)`
(`coe_inertiaKummerCharacter_apply`), and `O_{ℚ_p^{ur}(π)}/p = W(k̄)[π]/p = k̄[π]/(π^{p−1})`. That
identification, and the agreement of `Hom(−, flPeriod)` with Fontaine–Laffaille's `A_cris` functor on
rank-one objects, are cited, not formalised. The tame model cannot see the wild (peu ramifié)
extensions of rank two.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule Polynomial

namespace TauTrack.GaloisSelmer

universe u

/-! ## The divided Frobenius on `π^n R` -/

section frobDiv

variable (p : ℕ) [hp : Fact p.Prime]
variable {R : Type u} [CommRing R] [Algebra (ZMod p) R] [CharP R p]

/-- `π^n y ↦ (−1)^n π^n y^p`, defined on all of `R` by a choice of `y` (zero off `π^n R`). -/
noncomputable def frobDiv (π : R) (n : ℕ) (x : R) : R :=
  open Classical in
  if h : ∃ y, π ^ n * y = x then (-1) ^ n * π ^ n * h.choose ^ p else 0

variable {p}

omit [Algebra (ZMod p) R] in
theorem pow_mul_frob_eq {π : R} {n : ℕ} {y y' : R} (h : π ^ n * y = π ^ n * y') :
    π ^ n * y ^ p = π ^ n * y' ^ p := by
  have h0 : π ^ n * (y - y') = 0 := by rw [mul_sub, h, sub_self]
  have h1 : π ^ n * (y - y') ^ p = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
    rw [hm, pow_succ', ← mul_assoc, h0, zero_mul]
  rw [sub_pow_char, mul_sub, sub_eq_zero] at h1
  exact h1

omit [Algebra (ZMod p) R] in
theorem frobDiv_pow_mul (π : R) (n : ℕ) (y : R) :
    frobDiv p π n (π ^ n * y) = (-1) ^ n * π ^ n * y ^ p := by
  unfold frobDiv
  split_ifs with h
  · rw [mul_assoc, mul_assoc, pow_mul_frob_eq h.choose_spec]
  · exact absurd ⟨y, rfl⟩ h

omit [Algebra (ZMod p) R] in
theorem frobDiv_add (π : R) (n : ℕ) (y y' : R) :
    frobDiv p π n (π ^ n * y + π ^ n * y') =
      frobDiv p π n (π ^ n * y) + frobDiv p π n (π ^ n * y') := by
  rw [← mul_add, frobDiv_pow_mul, frobDiv_pow_mul, frobDiv_pow_mul, add_pow_char]
  ring

theorem frobDiv_smul (π : R) (n : ℕ) (c : ZMod p) (y : R) :
    frobDiv p π n (c • (π ^ n * y)) = c • frobDiv p π n (π ^ n * y) := by
  rw [← mul_smul_comm, frobDiv_pow_mul, frobDiv_pow_mul, smul_pow, ZMod.pow_card, mul_smul_comm]

end frobDiv

/-! ## The period object -/

section period

variable {p : ℕ} [hp : Fact p.Prime]
variable (R : Type u) [CommRing R] [Algebra (ZMod p) R] [CharP R p]

/-- `Fil^i = π^{max(i,0)} R`, as an `𝔽_p`-submodule. -/
def flPeriodFil (π : R) (i : ℤ) : Submodule (ZMod p) R :=
  (Ideal.span {π ^ i.toNat}).restrictScalars (ZMod p)

variable {R}

omit [CharP R p] in
theorem mem_flPeriodFil {π : R} {i : ℤ} {x : R} :
    x ∈ flPeriodFil (p := p) R π i ↔ ∃ y, π ^ i.toNat * y = x := by
  simp only [flPeriodFil, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
  exact exists_congr fun y ↦ by rw [mul_comm]

/-- The divided Frobenius map `φ_i` on `Fil^i`, for `i ≥ 0`. -/
noncomputable def flPeriodPhiNat (π : R) (i : ℤ) : flPeriodFil (p := p) R π i →ₗ[ZMod p] R where
  toFun x := frobDiv p π i.toNat x
  map_add' x x' := by
    obtain ⟨y, hy⟩ := mem_flPeriodFil.1 x.2
    obtain ⟨y', hy'⟩ := mem_flPeriodFil.1 x'.2
    simp only [Submodule.coe_add, ← hy, ← hy', frobDiv_add]
  map_smul' c x := by
    obtain ⟨y, hy⟩ := mem_flPeriodFil.1 x.2
    simp only [SetLike.val_smul, ← hy, frobDiv_smul, RingHom.id_apply]

/-- **The period object**: `R` with `Fil^i = π^{max(i,0)} R` and `φ_i(π^i y) = (−1)^i π^i y^p` for
`i ≥ 0`, `φ_i = 0` for `i < 0`, over `(𝔽_p, id, 0)`. Needs `π^{p−1} = 0` (from `π^{p−1} = −p`). -/
noncomputable def flPeriod (π : R) (hπ : π ^ (p - 1) = 0) :
    FilteredFrobeniusModule.{u} (RingHom.id (ZMod p)) (0 : ZMod p) where
  toModuleCat := ModuleCat.of (ZMod p) R
  fil := flPeriodFil R π
  fil_antitone i j hij x hx := by
    obtain ⟨y, rfl⟩ := mem_flPeriodFil.1 hx
    refine mem_flPeriodFil.2 ⟨π ^ (j.toNat - i.toNat) * y, ?_⟩
    rw [← mul_assoc, ← pow_add, show i.toNat + (j.toNat - i.toNat) = j.toNat by omega]
  iSup_fil := top_le_iff.1 (le_iSup_of_le 0 fun x _ ↦ mem_flPeriodFil.2 ⟨x, by simp⟩)
  iInf_fil := by
    refine le_bot_iff.1 (iInf_le_of_le ((p - 1 : ℕ) : ℤ) fun x hx ↦ ?_)
    obtain ⟨y, rfl⟩ := mem_flPeriodFil.1 hx
    simp [hπ]
  phi i := if 0 ≤ i then flPeriodPhiNat π i else 0
  phi_succ i x hx := by
    rw [zero_smul]
    split_ifs with hi
    · obtain ⟨w, rfl⟩ := mem_flPeriodFil.1 hx
      show frobDiv p π i.toNat (π ^ (i + 1).toNat * w) = 0
      rw [show (i + 1).toNat = i.toNat + 1 by omega, pow_succ, mul_assoc, frobDiv_pow_mul,
        mul_pow]
      have hz : π ^ i.toNat * π ^ p = 0 := by
        rw [← pow_add, show i.toNat + p = (p - 1) + (i.toNat + 1) by
          have := hp.out.two_le; omega, pow_add, hπ, zero_mul]
      linear_combination ((-1) ^ i.toNat * w ^ p) * hz
    · rfl

theorem flPeriod_mem_fil {π : R} {hπ : π ^ (p - 1) = 0} {i : ℤ} {x : R} :
    x ∈ (flPeriod π hπ).fil i ↔ ∃ y, π ^ i.toNat * y = x := mem_flPeriodFil

theorem flPeriod_phi_pow_mul {π : R} {hπ : π ^ (p - 1) = 0} {i : ℤ} (hi : 0 ≤ i) (y : R) (hx) :
    (flPeriod π hπ).phi i ⟨π ^ i.toNat * y, hx⟩ = (-1) ^ i.toNat * π ^ i.toNat * y ^ p := by
  show (if 0 ≤ i then flPeriodPhiNat π i else 0) _ = _
  simp only [hi, ↓reduceIte]
  exact frobDiv_pow_mul π i.toNat y

theorem flPeriod_phi_eq {π : R} {hπ : π ^ (p - 1) = 0} {i : ℤ} (hi : 0 ≤ i) {x z : R}
    (hxz : x = π ^ i.toNat * z) (hx : x ∈ (flPeriod π hπ).fil i) :
    (flPeriod π hπ).phi i ⟨x, hx⟩ = (-1) ^ i.toNat * π ^ i.toNat * z ^ p := by
  subst hxz
  exact flPeriod_phi_pow_mul hi z hx

theorem flPeriod_phi_of_neg {π : R} {hπ : π ^ (p - 1) = 0} {i : ℤ} (hi : i < 0) (x) :
    (flPeriod π hπ).phi i x = 0 := by
  show (if 0 ≤ i then flPeriodPhiNat π i else 0) x = 0
  simp only [show ¬ 0 ≤ i by omega, ↓reduceIte]
  rfl

end period

/-! ## The Galois action -/

section galois

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type u} [CommRing R] [Algebra (ZMod p) R] [CharP R p]

omit [CharP R p] in
theorem ringHom_algebraMap_zmod (g : R →+* R) (c : ZMod p) :
    g (algebraMap (ZMod p) R c) = algebraMap (ZMod p) R c := by
  have : g.comp (algebraMap (ZMod p) R) = algebraMap (ZMod p) R := Subsingleton.elim _ _
  exact RingHom.congr_fun this c

/-- A ring endomorphism as an `𝔽_p`-linear map. -/
def ringHomLinear (g : R →+* R) : R →ₗ[ZMod p] R where
  toFun := g
  map_add' := map_add g
  map_smul' c x := by
    simp only [Algebra.smul_def, map_mul, ringHom_algebraMap_zmod, RingHom.id_apply]

omit [CharP R p] in
theorem flPeriodFil_ringHom_mem {π : R} (g : R →+* R) (c : ZMod p)
    (hg : g π = algebraMap (ZMod p) R c * π) {i : ℤ} {x : R}
    (hx : x ∈ flPeriodFil (p := p) R π i) : g x ∈ flPeriodFil (p := p) R π i := by
  obtain ⟨y, rfl⟩ := mem_flPeriodFil.1 hx
  refine mem_flPeriodFil.2 ⟨algebraMap (ZMod p) R c ^ i.toNat * g y, ?_⟩
  rw [map_mul, map_pow, hg, mul_pow]
  ring

theorem flPeriod_phi_ringHom {π : R} {hπ : π ^ (p - 1) = 0} (g : R →+* R) (c : ZMod p)
    (hg : g π = algebraMap (ZMod p) R c * π) (i : ℤ) (x : R) (hx : x ∈ (flPeriod π hπ).fil i)
    (hgx : g x ∈ (flPeriod π hπ).fil i) :
    g ((flPeriod π hπ).phi i ⟨x, hx⟩) = (flPeriod π hπ).phi i ⟨g x, hgx⟩ := by
  by_cases hi : 0 ≤ i
  · obtain ⟨y, rfl⟩ := (flPeriod_mem_fil (hπ := hπ)).1 hx
    have e : g (π ^ i.toNat * y) =
        π ^ i.toNat * (algebraMap (ZMod p) R c ^ i.toNat * g y) := by
      rw [map_mul, map_pow, hg, mul_pow]
      ring
    have hcn : (algebraMap (ZMod p) R c ^ i.toNat) ^ p = algebraMap (ZMod p) R c ^ i.toNat := by
      rw [← pow_mul, mul_comm, pow_mul, ← map_pow, ZMod.pow_card]
    rw [flPeriod_phi_pow_mul hi y hx, flPeriod_phi_eq hi e]
    simp only [map_mul, map_pow, map_neg, map_one, hg, mul_pow]
    rw [hcn]
    ring
  · rw [flPeriod_phi_of_neg (by omega), flPeriod_phi_of_neg (by omega)]
    exact map_zero g

/-- **The Galois action on the period object.** A ring endomorphism `g` with `g π = c π`,
`c ∈ 𝔽_p`, preserves `Fil^i` and commutes with every `φ_i`, since `c^p = c`. -/
noncomputable def flPeriodHom {π : R} {hπ : π ^ (p - 1) = 0} (g : R →+* R) (c : ZMod p)
    (hg : g π = algebraMap (ZMod p) R c * π) : flPeriod π hπ ⟶ flPeriod π hπ where
  hom := ringHomLinear (R := R) g
  map_fil _ _ hx := flPeriodFil_ringHom_mem (π := π) g c hg hx
  hom_phi i x hx := flPeriod_phi_ringHom g c hg i x hx _

theorem flPeriodHom_hom_apply {π : R} {hπ : π ^ (p - 1) = 0} (g : R →+* R) (c : ZMod p)
    (hg : g π = algebraMap (ZMod p) R c * π) (x : R) :
    (flPeriodHom (hπ := hπ) g c hg).hom x = g x := rfl

end galois

/-! ## Morphisms out of a rank-one object -/

section rankOne

variable {W : Type u} [CommRing W]

/-- **Morphisms out of the rank-one object of jump `j` with `φ^j = u`**, into any `E` over
`(W, id, 0)`, are the `x ∈ Fil^j E` with `φ^j x = u x` (the conditions in degrees below `j` hold
because `φ^i = 0 · φ^{i+1}` there). -/
def homRankOneEquiv (E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) (u : W) (j : ℤ) :
    (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j ⟶ E) ≃
      {x : E // ∃ hx : x ∈ E.fil j, E.phi j ⟨x, hx⟩ = u • x} where
  toFun f := ⟨f.hom (1 : W), f.map_fil j ((mem_concentrated_fil_iff _ j).2 (Or.inl le_rfl)), by
    have := f.hom_phi j (1 : W) ((mem_concentrated_fil_iff _ j).2 (Or.inl le_rfl))
    rw [concentrated_phi_self] at this
    rw [← this, LinearMap.smul_apply, LinearMap.id_apply]
    exact LinearMap.map_smul _ u 1⟩
  invFun x :=
    { hom := LinearMap.toSpanSingleton W E x.1
      map_fil := fun i a ha ↦ by
        rcases (mem_concentrated_fil_iff _ j).1 ha with hi | rfl
        · exact E.fil_antitone hi (Submodule.smul_mem _ a x.2.1)
        · simp
      hom_phi := fun i a ha ↦ by
        obtain ⟨hx, hφ⟩ := x.2
        show (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) j).phi i ⟨a, ha⟩ • x.1 =
          E.phi i ⟨a • x.1, _⟩
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [concentrated_phi_of_le _ j hlt.le]
          obtain ⟨n, hn⟩ : ∃ n, (j - i).toNat = n + 1 := ⟨(j - i).toNat - 1, by omega⟩
          rw [hn, zero_pow (Nat.succ_ne_zero n), zero_smul, zero_smul]
          have hmem : a • x.1 ∈ E.fil (i + 1) :=
            E.fil_antitone (by omega) (Submodule.smul_mem _ a hx)
          rw [E.phi_succ i _ hmem, zero_smul]
        · rw [concentrated_phi_self]
          have : (⟨a • x.1, Submodule.smul_mem _ a hx⟩ : E.fil i) = a • ⟨x.1, hx⟩ := rfl
          rw [show (⟨a • x.1, _⟩ : E.fil i) = ⟨a • x.1, Submodule.smul_mem _ a hx⟩ from rfl, this,
            map_smulₛₗ, hφ, RingHom.id_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
            smul_eq_mul, mul_comm]
        · have ha0 : a = 0 := ((mem_concentrated_fil_iff _ j).1 ha).resolve_left (by omega)
          subst ha0
          have h0 : ∀ hm, E.phi i ⟨(0 : W) • x.1, hm⟩ = 0 := fun hm ↦ by
            rw [show (⟨(0 : W) • x.1, hm⟩ : E.fil i) = 0 from Subtype.ext (zero_smul _ _),
              map_zero]
          rw [concentrated_phi_of_lt _ j hgt]
          exact (zero_smul _ _).trans (h0 _).symm }
  left_inv f := hom_ext (LinearMap.ext_ring (by simp))
  right_inv x := Subtype.ext (by simp)

end rankOne

/-! ## The tame period `k[π]/(π^{p−1})` -/

/-- **A tame period**: `R` is spanned over the field `k` (through `ι`) by `1` and `π`-multiples,
with `π^{p−1} = 0` and `π^{p−2}` killed by no nonzero scalar. The model is `k[π]/(π^{p−1})`
(`isTamePeriod_adjoinRoot`); for `π^{p−1} = −p` it is the tame part of `O_{K̄}/p`. -/
structure IsTamePeriod (p : ℕ) {k R : Type*} [Field k] [CommRing R] (ι : k →+* R) (π : R) :
    Prop where
  pow_eq_zero : π ^ (p - 1) = 0
  decomp : ∀ y : R, ∃ a z, y = ι a + π * z
  free : ∀ a, ι a * π ^ (p - 2) = 0 → a = 0

section tame

variable {p : ℕ} [hp : Fact p.Prime]
variable {k R : Type} [Field k] [Algebra (ZMod p) k] [CommRing R] [Algebra (ZMod p) R] [CharP R p]

omit [CharP R p] in
theorem ringHom_comp_algebraMap_zmod (ι : k →+* R) (u : ZMod p) :
    ι (algebraMap (ZMod p) k u) = algebraMap (ZMod p) R u := by
  have : ι.comp (algebraMap (ZMod p) k) = algebraMap (ZMod p) R := Subsingleton.elim _ _
  exact RingHom.congr_fun this u

namespace IsTamePeriod

variable {ι : k →+* R} {π : R}

omit [Algebra (ZMod p) k] [Algebra (ZMod p) R] in
theorem pow_char_eq (h : IsTamePeriod p ι π) (a : k) (z : R) :
    (ι a + π * z) ^ p = ι a ^ p := by
  have hπp : π ^ p = 0 := by
    have h1 : π ^ p = π ^ (p - 1) * π := by
      rw [← pow_succ]
      congr 1
      have := hp.out.two_le
      omega
    rw [h1, h.pow_eq_zero, zero_mul]
  rw [add_pow_char, mul_pow, hπp, zero_mul, add_zero]

omit hp [Algebra (ZMod p) k] [Algebra (ZMod p) R] [CharP R p] in
theorem mul_pow_ne_zero (h : IsTamePeriod p ι π) {c : k} (hc0 : c ≠ 0) {j : ℕ} (hj : j ≤ p - 2) :
    ι c * π ^ j ≠ 0 := by
  intro h0
  apply hc0
  apply h.free
  rw [show p - 2 = j + (p - 2 - j) by omega, pow_add, ← mul_assoc, h0, zero_mul]

/-- The computation behind `T*(M_j)`: a solution `π^j y` of `(−1)^j π^j y^p = u π^j y` is a scalar
multiple `a π^j` with `a^p = (−1)^j u a`. -/
theorem solve (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    (a : k) (z : R)
    (he : (-1) ^ j * π ^ j * (ι a + π * z) ^ p =
      algebraMap (ZMod p) R u * (π ^ j * (ι a + π * z))) :
    a ^ p = (-1) ^ j * algebraMap (ZMod p) k u * a ∧ π ^ j * (ι a + π * z) = ι a * π ^ j := by
  rw [h.pow_char_eq] at he
  obtain ⟨n, hn⟩ : ∃ n, p - 2 = n + j := ⟨p - 2 - j, by omega⟩
  have hp1 : p - 1 = n + j + 1 := by have := hp.out.two_le; omega
  have hzero : π ^ n * π ^ j * π = 0 := by
    rw [← pow_add, ← pow_succ, ← hp1, h.pow_eq_zero]
  have hb : (-1) ^ j * a ^ p - algebraMap (ZMod p) k u * a = 0 := by
    apply h.free
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, ringHom_comp_algebraMap_zmod]
    rw [hn, pow_add]
    linear_combination π ^ n * he + (algebraMap (ZMod p) R u * z) * hzero
  have hb' : (-1) ^ j * ι a ^ p - algebraMap (ZMod p) R u * ι a = 0 := by
    have := congrArg ι hb
    simpa only [map_sub, map_mul, map_pow, map_neg, map_one, ringHom_comp_algebraMap_zmod,
      map_zero] using this
  have hUz : algebraMap (ZMod p) R u * (π ^ j * (π * z)) = 0 := by
    linear_combination π ^ j * hb' - he
  have hU : algebraMap (ZMod p) R u⁻¹ * algebraMap (ZMod p) R u = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hu, map_one]
  have hz : π ^ j * (π * z) = 0 := by
    linear_combination algebraMap (ZMod p) R u⁻¹ * hUz - (π ^ j * (π * z)) * hU
  have hsq : ((-1 : k) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  exact ⟨by linear_combination (-1 : k) ^ j * hb - a ^ p * hsq, by linear_combination hz⟩

/-- **The solutions of the rank-one equations in the tame period**: for `u ≠ 0` and
`0 ≤ j ≤ p − 2`, the `x ∈ Fil^j` with `φ_j x = u x` are exactly the `c π^j` with
`c^p = (−1)^j u c`. -/
theorem mem_rankOne_iff (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2) {x : R} :
    (∃ hx : x ∈ (flPeriod π h.pow_eq_zero).fil (j : ℤ),
        (flPeriod π h.pow_eq_zero).phi j ⟨x, hx⟩ = u • x) ↔
      ∃ c : k, c ^ p = (-1) ^ j * algebraMap (ZMod p) k u * c ∧ x = ι c * π ^ j := by
  constructor
  · rintro ⟨hx, hφ⟩
    obtain ⟨y, rfl⟩ := (flPeriod_mem_fil (hπ := h.pow_eq_zero)).1 hx
    obtain ⟨a, z, rfl⟩ := h.decomp y
    rw [flPeriod_phi_pow_mul (Int.natCast_nonneg j) _ hx, Algebra.smul_def] at hφ
    simp only [Int.toNat_natCast] at hφ ⊢
    obtain ⟨h1, h2⟩ := h.solve hu hj a z hφ
    exact ⟨a, h1, h2⟩
  · rintro ⟨c, hc, rfl⟩
    have hxz : ι c * π ^ j = π ^ (j : ℤ).toNat * ι c := by rw [Int.toNat_natCast, mul_comm]
    refine ⟨(flPeriod_mem_fil (hπ := h.pow_eq_zero)).2 ⟨ι c, hxz.symm⟩, ?_⟩
    rw [flPeriod_phi_eq (Int.natCast_nonneg j) hxz, Algebra.smul_def]
    simp only [Int.toNat_natCast]
    have hc' := congrArg ι hc
    simp only [map_mul, map_pow, map_neg, map_one, ringHom_comp_algebraMap_zmod] at hc'
    have hsq : ((-1 : R) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    show ((-1) ^ j * π ^ j * ι c ^ p : R) = algebraMap (ZMod p) R u * (ι c * π ^ j)
    linear_combination ((-1) ^ j * π ^ j) * hc' + (algebraMap (ZMod p) R u * ι c * π ^ j) * hsq

/-- **`T*(M_j)` in the tame period**: a morphism from the rank-one object of jump `j`
(`φ^j = u`) sends `1` to `c π^j` with `c^p = (−1)^j u c`. -/
theorem hom_rankOne_iff (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      flPeriod π h.pow_eq_zero) :
    ∃ c : k, c ^ p = (-1) ^ j * algebraMap (ZMod p) k u * c ∧ f.hom 1 = ι c * π ^ j :=
  (h.mem_rankOne_iff hu hj).1 (homRankOneEquiv _ u j f).2

/-- **Inertia acts on `T*(M_j)` by `ζ^j`**: a ring endomorphism fixing the scalars with
`g π = ζ π` acts on every morphism `M_j ⟶ A` by `ζ^j`. -/
theorem hom_rankOne_inertia (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2) (g : R →+* R) (ζ : ZMod p) (hg : g π = algebraMap (ZMod p) R ζ * π)
    (hgι : ∀ a, g (ι a) = ι a)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      flPeriod π h.pow_eq_zero) :
    (f ≫ flPeriodHom g ζ hg).hom 1 = ζ ^ j • f.hom 1 := by
  obtain ⟨c, -, hc⟩ := h.hom_rankOne_iff hu hj f
  show g (f.hom 1 : R) = _
  rw [hc]
  refine Eq.trans ?_ (Algebra.smul_def (ζ ^ j) (ι c * π ^ j : R)).symm
  rw [map_mul, map_pow, hg, hgι, map_pow]
  ring

/-- **Frobenius acts on `T*(M_j)` by `(−1)^j u`**: a ring endomorphism fixing `π` and acting on
the scalars by `a ↦ a^p` acts on every morphism `M_j ⟶ A` by `(−1)^j u`. -/
theorem hom_rankOne_frob (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2) (g : R →+* R) (hg : g π = algebraMap (ZMod p) R 1 * π)
    (hgι : ∀ a, g (ι a) = ι (a ^ p))
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      flPeriod π h.pow_eq_zero) :
    (f ≫ flPeriodHom g 1 hg).hom 1 = ((-1) ^ j * u) • f.hom 1 := by
  obtain ⟨c, hcp, hc⟩ := h.hom_rankOne_iff hu hj f
  show g (f.hom 1 : R) = _
  rw [hc]
  refine Eq.trans ?_ (Algebra.smul_def ((-1) ^ j * u) (ι c * π ^ j : R)).symm
  rw [map_mul, map_pow, hg, hgι, hcp, map_one, one_mul]
  simp only [map_mul, map_pow, map_neg, map_one, ringHom_comp_algebraMap_zmod]
  ring

/-- **`T*(M_j)` has `𝔽_p`-dimension at most one**: once one morphism is nonzero at `1`, every
other is an `𝔽_p`-multiple of it there. -/
theorem hom_rankOne_eq_smul (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2)
    (f f' : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      flPeriod π h.pow_eq_zero) (hf : f.hom 1 ≠ 0) :
    ∃ l : ZMod p, f'.hom 1 = l • f.hom 1 := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  obtain ⟨c, hcp, hc⟩ := h.hom_rankOne_iff hu hj f
  obtain ⟨c', hcp', hc'⟩ := h.hom_rankOne_iff hu hj f'
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hf
    rw [hc, map_zero, zero_mul]
    rfl
  have hε : (-1) ^ j * algebraMap (ZMod p) k u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ((_root_.map_ne_zero _).2 hu)
  have hmem : c' / c ∈ (⊥ : Subfield k) := by
    rw [Subfield.mem_bot_iff_pow_eq_self k p, div_pow, hcp, hcp', mul_div_mul_left _ _ hε]
  rw [Subfield.bot_eq_of_zmod_algebra p] at hmem
  obtain ⟨l, hl⟩ := RingHom.mem_fieldRange.1 hmem
  refine ⟨l, ?_⟩
  rw [hc, hc']
  refine Eq.trans ?_ (Algebra.smul_def l (ι c * π ^ j : R)).symm
  rw [← ringHom_comp_algebraMap_zmod ι l, hl, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc0]

/-- **A nonzero vector of `T*(M_j)`** from any `c ≠ 0` with `c^p = (−1)^j u c`. -/
theorem exists_hom_rankOne_ne_zero (h : IsTamePeriod p ι π) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2) {c : k} (hc0 : c ≠ 0) (hc : c ^ p = (-1) ^ j * algebraMap (ZMod p) k u * c) :
    ∃ f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      flPeriod π h.pow_eq_zero, f.hom 1 = ι c * π ^ j ∧ f.hom 1 ≠ 0 := by
  have e : ((homRankOneEquiv _ u j).symm ⟨ι c * π ^ j, (h.mem_rankOne_iff hu hj).2
      ⟨c, hc, rfl⟩⟩).hom 1 = ι c * π ^ j :=
    congrArg Subtype.val ((homRankOneEquiv _ u j).apply_symm_apply _)
  refine ⟨_, e, ?_⟩
  rw [e]
  exact h.mul_pow_ne_zero hc0 hj

/-- Over an algebraically closed `k`, `T*(M_j) ≠ 0`. -/
theorem exists_hom_rankOne_ne_zero_of_isAlgClosed [IsAlgClosed k] (h : IsTamePeriod p ι π)
    {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2) :
    ∃ f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      flPeriod π h.pow_eq_zero, f.hom 1 ≠ 0 := by
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hε : (-1) ^ j * algebraMap (ZMod p) k u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ((_root_.map_ne_zero _).2 hu)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((-1) ^ j * algebraMap (ZMod p) k u) hp1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hp1.ne'] at hc
    exact hε hc.symm
  have hcp : c ^ p = c ^ (p - 1) * c := by
    rw [← pow_succ]
    congr 1
    omega
  obtain ⟨f, -, hf⟩ := h.exists_hom_rankOne_ne_zero hu hj hc0 (by rw [hcp, hc])
  exact ⟨f, hf⟩

end IsTamePeriod

end tame

/-! ## The model `k[π]/(π^{p−1})` -/

section adjoin

open AdjoinRoot

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k] [CharP k p]

instance charP_adjoinRoot_X_pow : CharP (AdjoinRoot (X ^ (p - 1) : k[X])) p := by
  refine charP_of_injective_algebraMap (R := k) ?_ p
  rw [AdjoinRoot.algebraMap_eq]
  refine of.injective_of_degree_ne_zero ?_
  rw [degree_X_pow]
  have := hp.out.two_le
  exact_mod_cast (show p - 1 ≠ 0 by omega)

omit [Algebra (ZMod p) k] [CharP k p] in
/-- **The model is a tame period.** -/
theorem isTamePeriod_adjoinRoot :
    IsTamePeriod p (of (X ^ (p - 1) : k[X])) (root (X ^ (p - 1) : k[X])) where
  pow_eq_zero := by rw [← mk_X, ← map_pow, mk_self]
  decomp y := by
    obtain ⟨g, rfl⟩ := mk_surjective y
    refine ⟨g.coeff 0, mk _ (divX g), ?_⟩
    conv_lhs => rw [← X_mul_divX_add g]
    rw [map_add, map_mul, mk_X, mk_C]
    ring
  free a ha := by
    rw [← mk_C, ← mk_X, ← map_pow, ← map_mul, mk_eq_zero, X_pow_dvd_iff] at ha
    have := ha (p - 2) (by have := hp.out.two_le; omega)
    simpa only [coeff_C_mul_X_pow, ↓reduceIte] using this

omit [Algebra (ZMod p) k] [CharP k p] in
theorem root_pow_eq_zero : root (X ^ (p - 1) : k[X]) ^ (p - 1) = 0 :=
  isTamePeriod_adjoinRoot.pow_eq_zero

omit [CharP k p] in
/-- **Tame inertia on the model**: `π ↦ ζ π`, the identity on `k`. -/
noncomputable def tamePeriodInertia (ζ : ZMod p) :
    AdjoinRoot (X ^ (p - 1) : k[X]) →+* AdjoinRoot (X ^ (p - 1) : k[X]) :=
  lift (of _) (algebraMap (ZMod p) _ ζ * root _) (by rw [eval₂_X_pow, mul_pow, root_pow_eq_zero,
    mul_zero])

omit [CharP k p] in
theorem tamePeriodInertia_root (ζ : ZMod p) :
    tamePeriodInertia ζ (root (X ^ (p - 1) : k[X])) =
      algebraMap (ZMod p) _ ζ * root (X ^ (p - 1) : k[X]) :=
  lift_root _

omit [CharP k p] in
theorem tamePeriodInertia_of (ζ : ZMod p) (a : k) :
    tamePeriodInertia ζ (of (X ^ (p - 1) : k[X]) a) = of (X ^ (p - 1) : k[X]) a :=
  lift_of _

/-- **Frobenius on the model**: `π ↦ π`, `a ↦ a^p` on `k`. -/
noncomputable def tamePeriodFrob :
    AdjoinRoot (X ^ (p - 1) : k[X]) →+* AdjoinRoot (X ^ (p - 1) : k[X]) :=
  lift ((of _).comp (frobenius k p)) (root _) (by rw [eval₂_X_pow, root_pow_eq_zero])

omit [Algebra (ZMod p) k] in
theorem tamePeriodFrob_root :
    tamePeriodFrob (root (X ^ (p - 1) : k[X])) = root (X ^ (p - 1) : k[X]) :=
  lift_root _

omit [Algebra (ZMod p) k] in
theorem tamePeriodFrob_of (a : k) :
    tamePeriodFrob (of (X ^ (p - 1) : k[X]) a) = of (X ^ (p - 1) : k[X]) (a ^ p) := by
  rw [tamePeriodFrob, lift_of, RingHom.comp_apply, frobenius_def]

/-- **The Fontaine–Laffaille functor in rank one** on the model `k[π]/(π^{p−1})`, `k`
algebraically closed of characteristic `p`. For `u ∈ 𝔽_p^×` and `0 ≤ j ≤ p − 2`, the space
`T*(M_j) = Hom(M_j, A)` of the rank-one object of jump `j` with `φ^j = u`:
* is nonzero;
* has `𝔽_p`-dimension at most one;
* carries tame inertia `π ↦ ζ π` as `ζ^j` (the character `ω^j`);
* carries Frobenius as `(−1)^j u` (the unramified character `unr((−1)^j u)`). -/
theorem flRankOne_adjoinRoot [IsAlgClosed k] {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2) :
    (∃ f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
        flPeriod (root (X ^ (p - 1) : k[X])) root_pow_eq_zero, f.hom 1 ≠ 0) ∧
    (∀ f f' : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
        flPeriod (root (X ^ (p - 1) : k[X])) root_pow_eq_zero,
        f.hom 1 ≠ 0 → ∃ l : ZMod p, f'.hom 1 = l • f.hom 1) ∧
    (∀ (ζ : ZMod p)
        (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
          flPeriod (root (X ^ (p - 1) : k[X])) root_pow_eq_zero),
        (f ≫ flPeriodHom (tamePeriodInertia ζ) ζ (tamePeriodInertia_root ζ)).hom 1 =
          ζ ^ j • f.hom 1) ∧
    (∀ f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
        flPeriod (root (X ^ (p - 1) : k[X])) root_pow_eq_zero,
        (f ≫ flPeriodHom tamePeriodFrob 1
          (by rw [map_one, one_mul, tamePeriodFrob_root])).hom 1 =
          ((-1) ^ j * u) • f.hom 1) :=
  ⟨isTamePeriod_adjoinRoot.exists_hom_rankOne_ne_zero_of_isAlgClosed hu hj,
    fun f f' hf ↦ isTamePeriod_adjoinRoot.hom_rankOne_eq_smul hu hj f f' hf,
    fun ζ f ↦ isTamePeriod_adjoinRoot.hom_rankOne_inertia hu hj _ ζ _ (tamePeriodInertia_of ζ) f,
    fun f ↦ isTamePeriod_adjoinRoot.hom_rankOne_frob hu hj _ _ tamePeriodFrob_of f⟩

/-- Over `𝔽_p` itself, with `u = (−1)^j`: the vector `π^j` spans `T*(M_j)`. -/
theorem exists_hom_rankOne_zmod {j : ℕ} (hj : j ≤ p - 2) :
    ∃ f : concentrated (0 : ZMod p)
        (((-1) ^ j : ZMod p) • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
        flPeriod (root (X ^ (p - 1) : (ZMod p)[X])) root_pow_eq_zero,
      f.hom 1 = root (X ^ (p - 1) : (ZMod p)[X]) ^ j ∧ f.hom 1 ≠ 0 := by
  have hu : ((-1) ^ j : ZMod p) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hsq : (((-1) ^ j : ZMod p)) * ((-1) ^ j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  obtain ⟨f, hf, hf0⟩ := isTamePeriod_adjoinRoot.exists_hom_rankOne_ne_zero (k := ZMod p) hu hj
    one_ne_zero (by rw [one_pow, mul_one, Algebra.algebraMap_self, RingHom.id_apply, hsq])
  exact ⟨f, by rw [hf, map_one, one_mul], hf0⟩

end adjoin

end TauTrack.GaloisSelmer
