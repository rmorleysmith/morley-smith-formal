module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Concentrated
public import Mathlib.Algebra.Module.Projective

/-!
# Fontaine–Laffaille extensions with the higher jump below split

Step 3 (c) of S74 (`docs/S74-GALOIS-SELMER.md`), on the Fontaine–Laffaille side. In TauCeti's
category of filtered Frobenius modules (`TauCeti.FilteredFrobeniusModule`), over `(W, id, ϖ)` and on
an object `E` killed by `ϖ`, take a morphism `p : E ⟶ B` onto an object `B` with a single jump `b`
(`concentrated ϖ ψ b`, `ψ` bijective). If `p` is strict in degree `b` and its kernel lies in
`Fil^{b+1} E` (every jump of the kernel is above `b`), then `p` has a section: the extension splits.

* **`exists_comp_eq_id_of_ker_le_fil`**. Proof: lift `B` into `Fil^b E` linearly (`s₀`); the defect
  `δ = φ^b s₀ − s₀ ψ` lands in `ker p ⊆ Fil^{b+1}`, where `φ^b = ϖ φ^{b+1} = 0`; so `s = s₀ + δ ψ⁻¹`
  commutes with `φ^b`.
* **`not_exists_comp_eq_id_peu`**: the hypothesis on the kernel is needed. On `W²` with
  `Fil^1 = W e₂`, `φ^0 = (x, z) ↦ (x, 0)`, `φ^1(z e₂) = z(y e₁ + e₂)`, the projection onto the jump-`1`
  object `W` has no section when `y ≠ 0`; its kernel `W e₁` has jump `0`.

Over `W(𝔽_ℓ) = ℤ_ℓ` (where `σ = id`) with `ϖ = ℓ`, these are Fontaine–Laffaille's torsion modules.
Read through the Fontaine–Laffaille functor (exact and fully faithful on weights in `[0, ℓ − 2]`;
Fontaine–Laffaille 1982, cited), with its contravariance (FL sub ↔ Galois quotient), the first
statement says: a `G_{ℚ_ℓ}`-extension with trivial sub and quotient `ω^j`, `1 ≤ j ≤ ℓ − 2`, coming from
a crystalline lattice splits. The second gives the non-split extensions with sub `ω` and quotient `1`
(the peu ramifié line of `H¹(ℚ_ℓ, μ_ℓ)`). The functor is not formalised here.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule

namespace TauTrack.GaloisSelmer

universe v u

section split

variable {W : Type u} [CommRing W] {ϖ : W}
variable {V : Type v} [AddCommGroup V] [Module W V] [Module.Projective W V]

/-- **Fontaine–Laffaille splitting.** Over `(W, id, ϖ)`, let `E` be killed by `ϖ` and
`p : E ⟶ concentrated ϖ ψ b` with `ψ` bijective, strict in degree `b`, and with kernel in
`Fil^{b+1} E`. Then `p` has a section. -/
theorem exists_comp_eq_id_of_ker_le_fil {E : FilteredFrobeniusModule.{v} (RingHom.id W) ϖ}
    (hϖ : ∀ x : E, ϖ • x = 0) (ψ : V →ₗ[W] V) (hψ : Function.Bijective ψ) (b : ℤ)
    (p : E ⟶ concentrated ϖ ψ b)
    (hsurj : ∀ v : V, ∃ x ∈ E.fil b, p.hom x = v)
    (hker : ∀ x : E, p.hom x = 0 → x ∈ E.fil (b + 1)) :
    ∃ s : concentrated ϖ ψ b ⟶ E, s ≫ p = 𝟙 _ := by
  classical
  let q : E.fil b →ₗ[W] V := p.hom.comp (E.fil b).subtype
  have hq : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨x, hx, rfl⟩ := hsurj v
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨s₀, hs₀⟩ := q.exists_rightInverse_of_surjective hq
  have hs₀v : ∀ v, p.hom (s₀ v : E) = v := fun v ↦ LinearMap.congr_fun hs₀ v
  let e := LinearEquiv.ofBijective ψ hψ
  let δ : V →ₗ[W] E := (E.phi b).comp s₀ - (E.fil b).subtype.comp (s₀.comp ψ)
  let h : V →ₗ[W] E := δ.comp e.symm.toLinearMap
  let s : V →ₗ[W] E := (E.fil b).subtype.comp s₀ + h
  have hδ : ∀ u, p.hom (δ u) = 0 := by
    intro u
    have h1 := p.hom_phi b (s₀ u : E) (s₀ u).2
    rw [concentrated_phi_self, hs₀v] at h1
    simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_sub,
      hs₀v]
    rw [h1, sub_self]
  have hhker : ∀ v, h v ∈ E.fil (b + 1) := fun v ↦ hker _ (hδ _)
  have hhF : ∀ v, h v ∈ E.fil b := fun v ↦ E.fil_antitone (by omega) (hhker v)
  have hφh : ∀ v, E.phi b ⟨h v, hhF v⟩ = 0 := by
    intro v
    rw [E.phi_succ b (h v) (hhker v), hϖ]
  have hsF : ∀ v, s v ∈ E.fil b := fun v ↦ add_mem (s₀ v).2 (hhF v)
  have hhψ : ∀ v, h (ψ v) = δ v := by
    intro v
    simp only [h, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show e.symm (ψ v) = v from e.symm_apply_apply v]
  have hps : ∀ v, p.hom (s v) = v := by
    intro v
    simp only [s, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_add,
      hs₀v]
    rw [show p.hom (h v) = 0 from hδ _, add_zero]
  refine ⟨⟨s, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩, ?_⟩
  · rcases (mem_concentrated_fil_iff ψ b).1 hx with hi | rfl
    · exact E.fil_antitone hi (hsF x)
    · simp
  · rcases lt_trichotomy i b with hlt | rfl | hgt
    · rw [concentrated_phi_of_le ψ b hlt.le]
      obtain ⟨n, hn⟩ : ∃ n, (b - i).toNat = n + 1 := ⟨(b - i).toNat - 1, by omega⟩
      rw [hn, map_smul, pow_succ, mul_smul, hϖ, smul_zero]
      have hmem : s x ∈ E.fil (i + 1) := E.fil_antitone (by omega) (hsF x)
      rw [E.phi_succ i (s x) hmem, hϖ]
    · rw [concentrated_phi_self]
      have hsplit : (⟨s x, hsF x⟩ : E.fil i) = s₀ x + ⟨h x, hhF x⟩ := Subtype.ext rfl
      rw [show (⟨s x, _⟩ : E.fil i) = ⟨s x, hsF x⟩ from rfl, hsplit, map_add, hφh, add_zero]
      simp only [s, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [hhψ]
      simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      abel
    · have hx0 : x = 0 := ((mem_concentrated_fil_iff ψ b).1 hx).resolve_left (by omega)
      subst hx0
      have h0 : ∀ hm : s 0 ∈ E.fil i, E.phi i ⟨s 0, hm⟩ = 0 := fun hm ↦ by
        rw [show (⟨s 0, hm⟩ : E.fil i) = 0 from Subtype.ext (map_zero s), map_zero]
      rw [concentrated_phi_of_lt ψ b hgt, h0, map_zero]
  · refine hom_ext (LinearMap.ext fun v ↦ ?_)
    exact hps v

end split

/-! ## The other orientation: a non-split extension -/

section peu

variable {W : Type u} [CommRing W]

/-- The filtration of the peu ramifié example on `W²`: `W²` in degrees `≤ 0`, `W e₂` in degree `1`. -/
def peuFil (i : ℤ) : Submodule W (W × W) :=
  if i ≤ 0 then ⊤ else if i = 1 then LinearMap.range (LinearMap.inr W W W) else ⊥

/-- The divided Frobenius maps of the example, on all of `W²`: `φ^0 (x, z) = (x, 0)`,
`φ^1 (x, z) = (y z, z)`, zero otherwise. -/
noncomputable def peuPhi (y : W) (i : ℤ) : (W × W) →ₗ[W] (W × W) :=
  if i = 0 then LinearMap.inl W W W ∘ₗ LinearMap.fst W W W
  else if i = 1 then (y • LinearMap.inl W W W + LinearMap.inr W W W) ∘ₗ LinearMap.snd W W W
  else 0

theorem mem_peuFil_one {x : W × W} : x ∈ peuFil (W := W) 1 ↔ x.1 = 0 := by
  simp only [peuFil, show ¬ (1 : ℤ) ≤ 0 by omega, ite_false, ite_true, LinearMap.mem_range,
    LinearMap.inr_apply]
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨x.2, Prod.ext h.symm rfl⟩

theorem peuPhi_eq_zero_of_mem (y : W) {i : ℤ} {x : W × W} (hx : x ∈ peuFil (i + 1)) :
    peuPhi y i x = 0 := by
  by_cases h0 : i = 0
  · subst h0
    rw [zero_add, mem_peuFil_one] at hx
    simp [peuPhi, hx]
  by_cases h1 : i = 1
  · subst h1
    have hx0 : x = 0 := by simpa [peuFil] using hx
    simp [peuPhi, hx0]
  simp [peuPhi, h0, h1]

/-- **The peu ramifié example**: on `W²` over `(W, id, 0)`, `Fil^1 = W e₂`, `φ^0 (x, z) = (x, 0)`,
`φ^1 (z e₂) = z (y e₁ + e₂)`. It is an extension of the jump-`1` object `W` by the jump-`0` object
`W e₁`. -/
noncomputable def peuModule (y : W) : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W) where
  toModuleCat := ModuleCat.of W (W × W)
  fil := peuFil
  fil_antitone a b hab := by
    simp only [peuFil]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  iSup_fil := top_le_iff.1 (le_iSup_of_le 0 (by simp [peuFil]))
  iInf_fil := le_bot_iff.1 (iInf_le_of_le 2 (by simp [peuFil]))
  phi i := (peuPhi y i).comp (peuFil i).subtype
  phi_succ i x hx := by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, zero_smul]
    exact peuPhi_eq_zero_of_mem y hx

theorem peuPhi_snd (y : W) (i : ℤ) (x : W × W) :
    (peuPhi y i x).2 = if i ≤ 1 then (0 : W) ^ (1 - i).toNat * x.2 else 0 := by
  by_cases h0 : i = 0
  · subst h0
    simp [peuPhi]
  by_cases h1 : i = 1
  · subst h1
    simp [peuPhi]
  have hz : (peuPhi y i x).2 = 0 := by simp [peuPhi, h0, h1]
  rw [hz]
  split_ifs with hi
  · obtain ⟨n, hn⟩ : ∃ n, (1 - i).toNat = n + 1 := ⟨(1 - i).toNat - 1, by omega⟩
    rw [hn, zero_pow (Nat.succ_ne_zero n), zero_mul]
  · rfl

theorem peu_map_fil {i : ℤ} {x : W × W} (hx : x ∈ peuFil (W := W) i) :
    x.2 ∈ (concentrated (0 : W) (LinearMap.id : W →ₗ[W] W) 1).fil i := by
  rw [mem_concentrated_fil_iff]
  by_cases hi : i ≤ 1
  · exact Or.inl hi
  · right
    have hx0 : x = 0 := by
      simpa [peuFil, show ¬ i ≤ 0 by omega, show i ≠ 1 by omega] using hx
    simp [hx0]

theorem peu_hom_phi (y : W) {i : ℤ} {x : W × W}
    (hx' : x.2 ∈ (concentrated (0 : W) (LinearMap.id : W →ₗ[W] W) 1).fil i) :
    (peuPhi y i x).2 = (concentrated (0 : W) (LinearMap.id : W →ₗ[W] W) 1).phi i ⟨x.2, hx'⟩ := by
  rw [peuPhi_snd]
  by_cases hi : i ≤ 1
  · rw [concentrated_phi_of_le _ 1 hi]
    simp [hi, smul_eq_mul]
  · rw [concentrated_phi_of_lt _ 1 (not_le.mp hi)]
    simp [hi]

/-- The projection of the example onto its jump-`1` quotient `W` (with `φ^1 = id`). -/
noncomputable def peuProj (y : W) :
    peuModule y ⟶ concentrated (0 : W) (LinearMap.id : W →ₗ[W] W) 1 where
  hom := LinearMap.snd W W W
  map_fil _ x hx := peu_map_fil (x := (x : W × W)) hx
  hom_phi _ x hx := peu_hom_phi y (x := (x : W × W)) (peu_map_fil hx)

/-- **The other orientation does not split.** For `y ≠ 0` the projection of `peuModule y` onto its
jump-`1` quotient has no section. Its kernel `W e₁` has jump `0`, so it does not lie in `Fil^2`, and
`exists_comp_eq_id_of_ker_le_fil` does not apply. -/
theorem not_exists_comp_eq_id_peu {y : W} (hy : y ≠ 0) :
    ¬ ∃ s : concentrated (0 : W) (LinearMap.id : W →ₗ[W] W) 1 ⟶ peuModule y,
      s ≫ peuProj y = 𝟙 _ := by
  rintro ⟨s, hs⟩
  set v : W × W := s.hom (1 : W) with hv
  have hv1 : v ∈ peuFil (W := W) 1 :=
    s.map_fil 1 ((mem_concentrated_fil_iff _ 1).2 (Or.inl le_rfl))
  have hv2 : v.2 = 1 := by
    have := congrArg (fun f ↦ f.hom (1 : W)) hs
    exact this
  have hphi := s.hom_phi 1 (1 : W) ((mem_concentrated_fil_iff _ 1).2 (Or.inl le_rfl))
  rw [concentrated_phi_self] at hphi
  have hphi' : v = peuPhi y 1 v := hphi
  have h1 : v.1 = y := by
    rw [hphi']
    simp [peuPhi, hv2]
  exact hy (h1.symm.trans (mem_peuFil_one.1 hv1))

theorem peuProj_ker_not_le (y : W) [Nontrivial W] :
    (1, 0) ∈ LinearMap.ker (peuProj y).hom ∧ ((1 : W), (0 : W)) ∉ peuFil (W := W) (1 + 1) := by
  refine ⟨rfl, ?_⟩
  simp [peuFil]

end peu

end TauTrack.GaloisSelmer
