module

public import TauTrack.BSDLadder.Newform37Shells
public import TauTrack.BSDLadder.Newform11
public import TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
public import Mathlib.Tactic

/-!
# `cusp37a = (θ_C − θ_D)/2` as a TauCeti `Newform 37 2`, with Fricke sign `+1`

S52 built `cusp37a`, a cusp form of weight 2 on `Γ₀(37)` from the theta series of two quaternion
lattices of level 37, and proved `T₂ cusp37a = −2·cusp37a` by the Sturm bound
(`LevelThirtySeven/HeckeTwo.lean`). The obstacle to a TauCeti `Newform` (sheet CS-L37) was the eigen-equation
for every Hecke operator: no dimension formula for `S₂(Γ₀(37))` is in Lean. It is passed here by
**multiplicity one for the triple `(T₂, T₃, T₅)`**, which needs only the Sturm bound:

* `heckeT_three_cusp37a`, `heckeT_five_cusp37a`: `T₃ f = −3f` and `T₅ f = −2f`, by the Sturm bound
  (seven coefficients of `T_p f − λ f`, which need `a_{5·6} = a₃₀`; `Newform37Shells.lean`).
* `eq_smul_f37χ_of_eigen`: **the joint eigenspace `T₂ = −2`, `T₃ = −3`, `T₅ = −2` in `S₂(Γ₀(37))`
  is the line `ℂ f`.** A form `g` in it with `a₁ = 0` has, by the Hecke recurrences,
  `a₂ = a₃ = a₄ = a₅ = a₆ = 0` (`a₄ = −2a₂ − 2a₁`, `a₆ = −2a₃`), and the Sturm bound for `Γ₀(37)`
  (seven coefficients) makes it 0.
* `heckeGen_f37χ_eq_smul`: **`f` is an eigenvector of `T_p` for every prime `p ≠ 37`.** The
  `Γ₀(37)` Hecke ring is commutative (TauCeti's Atkin–Lehner anti-involution, Shimura Prop. 3.8),
  so `T_p f` lies in the joint eigenspace, which is `ℂ f`.
* `f37χ_mem_cuspFormsNew`: `f` is new (the only proper divisor level of 37 is 1, where `S₂ = 0`).
* `newform37 : Newform 37 2`, with `coe_newform37 : ⇑newform37.toCuspForm = ⇑cusp37a`; through
  TauCeti's `EigenformAwayFromLevel.ofForallPrime`.
* `qExpansion_newform37_coeff_eq40`: its coefficients up to `q⁴⁰`; `a₃₇ = −1`.
* `frickeSign_newform37`: **the Fricke sign is `+1`**: TauCeti's bad-prime formula
  `a_p = −ε_p (√p)^{k−2}` at `p = 37` with `a₃₇ = −1` (Atkin–Lehner `[memory]`: `a_p = −w_p` in
  weight 2). So the sign of the functional equation is `i²·1 = −1`
  (`rootNumber_newform37`), and the analytic rank is odd (`odd_analyticRank_newform37`).

The modularity of 37a1 is not used: every statement is about the theta series. No named inputs.

Classical sources: J. Sturm, *On the congruence of modular forms* (1987) for the bound;
A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970) for newforms
and `a_p = −w_p`; M. Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die
Kongruenzzetafunktion* (1954) for the theta series of quaternion orders (`[memory]`).

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder.Newform37

open TauTrack.LevelThirtySeven TauTrack.ManinSymbols

/-! ### The trivial-character line -/

/-- `cusp37a` in the trivial-character space `S₂(Γ₁(37), 1)`. -/
def f37χ : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
  ⟨res cusp37a, restrict_mem_cuspFormCharSpace_one cusp37a⟩

theorem coe_f37χ : ⇑(f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) = ⇑cusp37a := by
  simp [f37χ, res]

theorem coeff_f37χ (m : ℕ) (hm : m < 41) :
    (qExpansion 1 (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m =
      (coeffs37.getD m 0 : ℤ) := by
  rw [coe_f37χ]
  exact qExpansion_cusp37a_coeff_eq40 m hm

theorem f37χ_ne_zero : (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := coeff_f37χ 1 (by norm_num)
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp [coeffs37] at h1

/-! ### The Sturm checks at 3 and 5 -/

/-- The trivial character at a prime, and the weight-2 power. -/
theorem one_char_mul_pow {p : ℕ} (hp : Nat.Coprime p 37) :
    ((1 : (ZMod 37)ˣ →* ℂˣ) (ZMod.unitOfCoprime p hp) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
  simp

/-- **`T_p cusp37a = λ·cusp37a` from seven coefficients**, for a prime `p ≤ 6` prime to 37: the
form `T_p f − λ f` has trivial character, its `i`-th coefficient is
`a_{pi} + p·a_{i/p} − λ a_i` (TauCeti's recurrence for `T_p`), and the Sturm bound at level 37
needs `i ≤ 6`. -/
theorem heckeT_prime_cusp37a_of_coeffs {p : ℕ} (hp : p.Prime) (hp37 : Nat.Coprime p 37) (ev : ℤ)
    (hp6 : p * 6 < 41)
    (hc : ∀ i < 7, coeffs37.getD (p * i) 0 +
      (if p ∣ i then (p : ℤ) * coeffs37.getD (i / p) 0 else 0) = ev * coeffs37.getD i 0) :
    heckeTCuspNat (N := 37) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp37a) =
      (ev : ℂ) • res cusp37a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : res cusp37a ∈ cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one cusp37a
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a ∈
      cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv 37 2 ⟨_, hsum⟩ = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map 37
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := 37) 2 p (res cusp37a)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res cusp37a) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-(ev : ℂ)) • res cusp37a)
      one_pos h1
    have e : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) :
        ℍ → ℂ) = ⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a)) +
          (-(ev : ℂ)) • ⇑(res cusp37a) := rfl
    have e2 : (⇑((-(ev : ℂ)) • res cusp37a) : ℍ → ℂ) = (-(ev : ℂ)) • ⇑(res cusp37a) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hp37 (1 : (ZMod 37)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res cusp37a) : ℍ → ℂ) = ⇑cusp37a := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres, one_char_mul_pow,
      qExpansion_cusp37a_coeff_eq40 (p * i) (by nlinarith),
      qExpansion_cusp37a_coeff_eq40 i (by omega)]
    have hci := congrArg (Int.cast : ℤ → ℂ) (hc i hi)
    by_cases hd : p ∣ i
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [qExpansion_cusp37a_coeff_eq40 (i / p)
        (lt_of_le_of_lt (Nat.div_le_self i p) (by omega))]
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
    · simp only [hd, ↓reduceIte] at hci ⊢
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
  have hfun : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) :
      ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  refine DFunLike.ext _ _ fun τ ↦ ?_
  have h := congrFun hfun τ
  have e : (⇑(heckeTCuspNat (N := 37) 2 p (res cusp37a) + (-(ev : ℂ)) • res cusp37a) τ) =
      heckeTCuspNat (N := 37) 2 p (res cusp37a) τ + (-(ev : ℂ)) * res cusp37a τ := rfl
  have e' : (⇑((ev : ℂ) • res cusp37a) τ) = (ev : ℂ) * res cusp37a τ := rfl
  rw [e, Pi.zero_apply] at h
  rw [e']
  linear_combination h

/-- **`T₃ cusp37a = −3·cusp37a`.** -/
theorem heckeT_three_cusp37a :
    heckeTCuspNat (N := 37) 2 3 (_hn := ⟨Nat.prime_three.ne_zero⟩) (res cusp37a) =
      ((-3 : ℤ) : ℂ) • res cusp37a :=
  heckeT_prime_cusp37a_of_coeffs Nat.prime_three (by norm_num) (-3) (by norm_num) (by decide)

/-- **`T₅ cusp37a = −2·cusp37a`.** -/
theorem heckeT_five_cusp37a :
    heckeTCuspNat (N := 37) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) (res cusp37a) =
      ((-2 : ℤ) : ℂ) • res cusp37a :=
  heckeT_prime_cusp37a_of_coeffs Nat.prime_five (by norm_num) (-2) (by norm_num) (by decide)

/-! ### Multiplicity one for `(T₂, T₃, T₅)` -/

/-- The Hecke ring generator at a prime acts on the trivial-character space as `T_p`. -/
theorem coe_heckeGen {p : ℕ} (hp : p.Prime)
    (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ)) :
    (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) g :
        CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) =
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 1 hp g

/-- The Hecke recurrence of an eigenvector of the generator at a good prime. -/
theorem coeff_prime_mul_of_heckeGen_eq_smul {p : ℕ} (hp : p.Prime) (hp37 : Nat.Coprime p 37)
    {g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ)} {c : ℂ}
    (h : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) g = c • g) (m : ℕ) :
    (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff (p * m) =
      c * (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m -
        if p ∣ m then (p : ℂ) *
          (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff (m / p) else 0 := by
  have hT : heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩)
      (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) =
      c • (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := by
    rw [← coe_heckeGen hp, h]
    rfl
  have := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hp37 g.property c).1
    hT m
  rw [this, one_char_mul_pow]

/-- **The joint eigenspace `T₂ = −2`, `T₃ = −3`, `T₅ = −2` is the line `ℂ f`.** -/
theorem eq_smul_f37χ_of_eigen (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ))
    (h2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) g = (-2 : ℂ) • g)
    (h3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) g = (-3 : ℂ) • g)
    (h5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) g = (-2 : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff 1 • f37χ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • f37χ with hh
  have hf2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) f37χ =
      (-2 : ℂ) • f37χ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_two]
    exact_mod_cast heckeT_two_cusp37a
  have hf3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) f37χ =
      (-3 : ℂ) • f37χ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_three]
    exact_mod_cast heckeT_three_cusp37a
  have hf5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) f37χ =
      (-2 : ℂ) • f37χ := by
    apply Subtype.ext
    rw [coe_heckeGen Nat.prime_five]
    exact_mod_cast heckeT_five_cusp37a
  have e2 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 2) h = (-2 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h2, hf2, smul_sub, smul_comm]
  have e3 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 3) h = (-3 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h3, hf3, smul_sub, smul_comm]
  have e5 : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 5) h = (-2 : ℂ) • h := by
    rw [hh, map_sub, map_smul, h5, hf5, smul_sub, smul_comm]
  -- the coefficients of `h`
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map 37
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c • (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) -
          c • ⇑(f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c • (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c • ⇑(f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, coeff_f37χ 1 (by norm_num), ← hc]
    simp [coeffs37]
  have r2 : ∀ m, a (2 * m) = -2 * a m - if 2 ∣ m then ((2 : ℕ) : ℂ) * a (m / 2) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_two (by norm_num) e2
  have r3 : ∀ m, a (3 * m) = -3 * a m - if 3 ∣ m then ((3 : ℕ) : ℂ) * a (m / 3) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_three (by norm_num) e3
  have r5 : ∀ m, a (5 * m) = -2 * a m - if 5 ∣ m then ((5 : ℕ) : ℂ) * a (m / 5) else 0 :=
    coeff_prime_mul_of_heckeGen_eq_smul Nat.prime_five (by norm_num) e5
  have a2 : a 2 = 0 := by simpa [a1] using r2 1
  have a3 : a 3 = 0 := by simpa [a1] using r3 1
  have a5 : a 5 = 0 := by simpa [a1] using r5 1
  have a4 : a 4 = 0 := by simpa [a1, a2] using r2 2
  have a6 : a 6 = 0 := by simpa [a3] using r2 3
  have hzero : cuspFormCharSpaceOneEquiv 37 2 h = 0 := by
    apply cuspForm37_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv 37 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    change a i = 0
    interval_cases i
    exacts [a0, a1, a2, a3, a4, a5, a6]
  have h0 : h = 0 := by
    have := congrArg (cuspFormCharSpaceOneEquiv 37 2).symm hzero
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  rw [hh, sub_eq_zero] at h0
  exact h0

/-- The `Γ₀(37)` Hecke ring is commutative: the generators at two primes commute on the
trivial-character space. -/
theorem heckeGen_comm (p q : ℕ) (g : cuspFormCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ)) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) g) =
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) g) := by
  have h := (Commute.map
    (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution 37)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self 37)
      (heckeTGeneratorGamma0 37 q) (heckeTGeneratorGamma0 37 p))
    (heckeRingHomCuspCharSpace (N := 37) 2 (1 : (ZMod 37)ˣ →* ℂˣ))).eq
  exact LinearMap.congr_fun h g

/-- **`f` is an eigenvector of the Hecke generator at every `p`**: the generator commutes with
those at 2, 3, 5, so it preserves their joint eigenspace `ℂ f`. -/
theorem heckeGen_f37χ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) f37χ = c • f37χ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 p) f37χ with hg
  have hf : ∀ (q : ℕ) (hq : q.Prime) (ev : ℂ),
      heckeTCuspNat (N := 37) 2 q (_hn := ⟨hq.ne_zero⟩) (res cusp37a) = ev • res cusp37a →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) g = ev • g := by
    intro q hq ev hT
    have hfq : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 37 q) f37χ = ev • f37χ := by
      apply Subtype.ext
      rw [coe_heckeGen hq]
      exact hT
    rw [hg, heckeGen_comm p q, hfq, map_smul]
  refine ⟨_, eq_smul_f37χ_of_eigen g ?_ ?_ ?_⟩
  · exact hf 2 Nat.prime_two (-2) (by exact_mod_cast heckeT_two_cusp37a)
  · exact hf 3 Nat.prime_three (-3) (by exact_mod_cast heckeT_three_cusp37a)
  · exact hf 5 Nat.prime_five (-2) (by exact_mod_cast heckeT_five_cusp37a)

/-! ### Newness -/

/-- **`f` is new**: the only proper divisor level of 37 is 1, where `S₂ = 0`. -/
theorem f37χ_mem_cuspFormsNew :
    (f37χ : CuspForm ((Gamma1 37).map (mapGL ℝ)) 2) ∈ cuspFormsNew 37 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 37)).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 37) _ using 2
  ext τ
  simp

/-! ### The newform -/

/-- **`cusp37a = (θ_C − θ_D)/2` as a TauCeti newform of level 37, weight 2, trivial
nebentypus.** -/
def newform37 : Newform 37 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime f37χ.property f37χ_ne_zero
    fun p _ _ ↦ heckeGen_f37χ_eq_smul p
  isNew := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact f37χ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm, coeff_f37χ 1 (by norm_num)]
    simp [coeffs37]

theorem coe_newform37 : ⇑newform37.toCuspForm = ⇑cusp37a := by
  simp [newform37, coe_f37χ]

theorem newform37_χ : newform37.χ = 1 := by
  simp [newform37]

theorem qExpansion_newform37_coeff_eq40 (m : ℕ) (hm : m < 41) :
    (qExpansion 1 newform37.toCuspForm).coeff m = (coeffs37.getD m 0 : ℤ) := by
  simp only [newform37, EigenformAwayFromLevel.ofForallPrime_toCuspForm]
  exact coeff_f37χ m hm

/-! ### The Fricke sign -/

/-- **The Fricke sign of `cusp37a` is `+1`**: `a₃₇ = −ε₃₇·(√37)⁰` and `a₃₇ = −1`. -/
theorem frickeSign_newform37 : newform37.frickeSign newform37_χ = 1 := by
  have hpsq : ¬ 37 ^ 2 ∣ 37 := by norm_num
  have h := newform37.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform37_χ
    (by norm_num : Nat.Prime 37) dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform37.atkinLehnerSign_self newform37_χ, qExpansion_newform37_coeff_eq40 37 (by norm_num),
    coeffs37_thirty_seven] at h
  push_cast at h
  linear_combination h

/-- **The sign of the functional equation of `L(cusp37a, s)` is `i²·(+1) = −1`.** -/
theorem rootNumber_newform37 :
    Complex.I ^ (2 : ℤ) * newform37.frickeSign newform37_χ = -1 := by
  rw [frickeSign_newform37, zpow_two, Complex.I_mul_I, mul_one]

/-- **The analytic rank of `cusp37a` is odd**, from the root number `−1` (TauCeti's parity
theorem). -/
theorem odd_analyticRank_newform37 :
    Odd (newform37.analyticRank (by norm_num : (0 : ℤ) < 2)) := by
  have hr := newform37.neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign newform37_χ
    (by norm_num : (0 : ℤ) < 2)
  rw [rootNumber_newform37] at hr
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).1 hr

/-- **The `Modularity37` input of S51 has a witness for its form**: `newform37` has trivial
nebentypus and `a₃₇ = −1`; only `coeff` (modularity of 37a1) is not proved. -/
theorem newform37_coeff_thirty_seven : (qExpansion 1 newform37.toCuspForm).coeff 37 = -1 := by
  rw [qExpansion_newform37_coeff_eq40 37 (by norm_num), coeffs37_thirty_seven]
  push_cast
  ring

end TauTrack.BSDLadder.Newform37
