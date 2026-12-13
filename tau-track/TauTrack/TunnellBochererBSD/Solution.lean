module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauTrack.GrossZagier.TunnellCongruentNumber
import TauTrack.GrossZagier.OrbitalBocherer37
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Solution: Tunnell's Congruent-Number Criterion (`n ≡ 3 mod 8`) and Explicit Quaternary Theta and Gram-Count Identities at Levels 32 and 37

Proves all nine statements in `TauTrack.TunnellBochererBSD.Challenge` via
`TauTrack.GrossZagier.TunnellCongruentNumber`, `TauTrack.GrossZagier.TunnellWaldspurger`,
`TauTrack.GrossZagier.YoshidaGenusTwo`, `TauTrack.GrossZagier.BochererBridge`, and
`TauTrack.GrossZagier.OrbitalBocherer37`.
-/

@[expose] public section

namespace TunnellBochererBSD

open scoped Matrix MatrixGroups BigOperators Classical
open TauCeti ModularForm CongruenceSubgroup
open TauTrack.GrossZagier
open TauTrack.BirchSwinnertonDyerCM TauTrack.LatticeLadder

/-- A natural number `n` is a congruent number if `n = a b / 2` is the area of a right triangle
with rational sides `a, b, c : ℚ` satisfying `a² + b² = c²`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- The congruent-number elliptic curve `E_n : y² = x³ − n² x` over `ℚ`. -/
noncomputable def congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  (⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- `F : ℂ → ℂ` is an entire analytic continuation of the Hasse–Weil `L`-series `W.LSeries` of
`W / ℚ` if `F` is differentiable on all of `ℂ` and agrees with `W.LSeries` for `Re s > 2`. -/
def IsEntireContinuation (W : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 2 < s.re → F s = W.LSeries s

/-- The rank clause of the Birch and Swinnerton-Dyer conjecture for `W / ℚ`: `W.LSeries` admits an
entire continuation to `ℂ`, and every entire continuation `F` has `ord_{s=1} F = rank W(ℚ)`. -/
def BSDRankClause (W : WeierstrassCurve ℚ) : Prop :=
  (∃ F : ℂ → ℂ, IsEntireContinuation W F) ∧
    ∀ F : ℂ → ℂ, IsEntireContinuation W F →
      analyticOrderAt F 1 = Module.finrank ℤ W.toAffine.Point

/-- `4 × 4` Gram matrix of `2 · nrd` on the first Pizer order `R₁ ⊂ B_{2,∞}` of reduced
discriminant `32` (index `16` in the Hurwitz maximal order `𝒪_H`). -/
def gram32R1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 1, 1; -1, 2, -1, -1; 1, -1, 22, -10; 1, -1, -10, 22]

/-- `4 × 4` Gram matrix of `2 · nrd` on the second Pizer order `R₂ ⊂ B_{2,∞}` of reduced
discriminant `32` (index `16` in the Hurwitz maximal order `𝒪_H`). -/
def gram32R2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, -1, 0; -1, 6, 1, 1; -1, 1, 18, 3; 0, 1, 3, 6]

/-- `4 × 4` Gram matrix of `2 · nrd` on the connecting ideal lattice `I₁₂ ⊂ B_{2,∞}` between the
Pizer orders `R₁` and `R₂` of reduced discriminant `32`. -/
def gram32I12 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6, 3, 0, -2; 3, 6, -2, 0; 0, -2, 8, -4; -2, 0, -4, 8]

/-- Explicit `4 × 4` positive-definite even integer Gram matrix (in the background, `2 · nrd` on a
maximal order `R₂ ⊂ B_{37,∞}`). -/
def gram37C : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 1, 0, 1; 1, 8, 1, 4; 0, 1, 10, -2; 1, 4, -2, 12]

/-- Explicit `4 × 4` positive-definite even integer Gram matrix (in the background, `2 · nrd` on a
connecting ideal lattice `I₂₃ ⊂ B_{37,∞}`). -/
def gram37D : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, -1, -1, 0; -1, 4, 2, 1; -1, 2, 6, -2; 0, 1, -2, 20]

/-- Genus-2 integer Gram representation number `r_G^{(2)}(T) = #{X ∈ (ℤ⁴)² : X_iᵀ G X_j = T_{ij}}`. -/
noncomputable def quatRep2 (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  {X : Fin 2 → (Fin 4 → ℤ) | ∀ i j : Fin 2, dotProduct (X i) (G.mulVec (X j)) = T i j}.ncard

/-- Degree-`n` Siegel theta series of a `4 × 4` integer Gram matrix `G`:
`Θ_G^{(n)}(Z) = ∑_{X ∈ (ℤ⁴)ⁿ} exp(π i · tr(G(X) Z))`. -/
noncomputable def quatSiegelTheta {n : Type*} [Fintype n]
    (G : Matrix (Fin 4) (Fin 4) ℤ) (Z : Matrix n n ℂ) : ℂ :=
  ∑' X : n → (Fin 4 → ℤ),
    Complex.exp (Real.pi * Complex.I *
      ∑ i : n, ∑ j : n, ((dotProduct (X i) (G.mulVec (X j)) : ℤ) : ℂ) * Z j i)

/-- The Gauss-reduced principal even `2 × 2` matrix `!![2, b; b, (|D| + b²)/2]` (`b = |D| mod 2`)
of discriminant `D < 0`. -/
def principalMatRed (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let b := D.natAbs % 2
  !![2, (b : ℤ); (b : ℤ), ((D.natAbs : ℤ) + (b : ℤ) ^ 2) / 2]

/-- Explicit genus-2 Gram-count combination built from `gram32R1`, `gram32R2`, `gram32I12`:
`(r_{R₁}^{(2)}(T) − 3 r_{R₂}^{(2)}(T) + 2 r_{I₁₂}^{(2)}(T)) / 6`. -/
noncomputable def yoshidaCoeff32 (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gram32R1 T : ℤ) - 3 * (quatRep2 gram32R2 T : ℤ) +
    2 * (quatRep2 gram32I12 T : ℤ) : ℤ) : ℚ) / 6

/-- Explicit all-genera quaternary theta combination built from `gram32R1`, `gram32R2`, `gram32I12`:
`(1/6) (Θ_{R₁} − 3 Θ_{R₂} + 2 Θ_{I₁₂})`. -/
noncomputable def yoshida32 {n : Type*} [Fintype n] (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 6) *
    (quatSiegelTheta gram32R1 Z -
      3 * quatSiegelTheta gram32R2 Z +
      2 * quatSiegelTheta gram32I12 Z)

/-- Explicit genus-2 Gram-count difference built from `gram37C` and `gram37D`:
`(r_C^{(2)}(T) − r_D^{(2)}(T)) / 2`. -/
noncomputable def yoshidaCoeff37a (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gram37C T : ℤ) - (quatRep2 gram37D T : ℤ) : ℤ) : ℚ) / 2

/-- Positive-definite even `2 × 2` integer matrix of discriminant `D = T_{01}² − T_{00} T_{11}`
(including both primitive and imprimitive forms). -/
def IsPosDefEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  T 0 1 = T 1 0 ∧ Even (T 0 0) ∧ Even (T 1 1) ∧ 0 < T 0 0 ∧ (T 0 1) ^ 2 - T 0 0 * T 1 1 = D

/-- Gauss-reduced positive-definite even `2 × 2` integer matrix of discriminant `D` (counting both
primitive and imprimitive forms). -/
def IsGaussReducedEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsPosDefEvenMat2 D T ∧ |2 * T 0 1| ≤ T 0 0 ∧ T 0 0 ≤ T 1 1 ∧
    ((2 * T 0 1 = -T 0 0 → False) ∧ (T 0 0 = T 1 1 → 0 ≤ T 0 1))

/-- Proper `SL(2, ℤ)`-automorphism group `{γ ∈ SL(2, ℤ) : γᵀ T γ = T}` of a `2 × 2` matrix `T`. -/
def autSL2 (T : Matrix (Fin 2) (Fin 2) ℤ) : Set SL(2, ℤ) :=
  {γ : SL(2, ℤ) | (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (γ : Matrix (Fin 2) (Fin 2) ℤ) = T}

/-- Cardinality `#autSL2(T)` of the proper `SL(2, ℤ)`-automorphism group of `T`. -/
noncomputable def autSL2Card (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Nat.card (autSL2 T)

/-! ### Alignment Bridges to `TauTrack.GrossZagier` -/

private theorem isCongruentNumber_eq (n : ℕ) :
    IsCongruentNumber n ↔ TunnellCongruentNumber.IsCongruentNumber n :=
  Iff.rfl

private theorem congruentCurve_eq (n : ℕ) :
    congruentCurve n = TunnellCongruentNumber.congruentCurve n :=
  rfl

private theorem principalMatRed_eq (D : ℤ) :
    principalMatRed D = BochererBridge.principalMatRed D :=
  rfl

private theorem yoshidaCoeff32_eq (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaCoeff32 T = BochererBridge.yoshidaCoeff32 T :=
  rfl

private theorem yoshidaCoeff37a_eq (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaCoeff37a T = BochererBridge.yoshidaCoeff37a T :=
  rfl

private theorem isGaussReducedEvenMat2_iff (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    IsGaussReducedEvenMat2 D T ↔ OrbitalBocherer37.IsGaussReducedEvenMat2 D T :=
  Iff.rfl

private theorem autSL2Card_eq (T : Matrix (Fin 2) (Fin 2) ℤ) :
    autSL2Card T = OrbitalBocherer37.autSL2Card T :=
  rfl

/-- Two entire continuations of `W.LSeries` agree everywhere on `ℂ` by the identity theorem. -/
private theorem eq_of_isEntireContinuation {W : WeierstrassCurve ℚ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsEntireContinuation W F₁) (h₂ : IsEntireContinuation W F₂) : F₁ = F₂ := by
  have ha₁ : AnalyticOnNhd ℂ F₁ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h₁.1
  have ha₂ : AnalyticOnNhd ℂ F₂ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h₂.1
  have hev : F₁ =ᶠ[nhds (3 : ℂ)] F₂ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | (2 : ℝ) < z.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num),
        fun z hz ↦ (h₁.2 z hz).trans (h₂.2 z hz).symm⟩
  funext z
  exact ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ isPreconnected_univ
    (Set.mem_univ (3 : ℂ)) hev (Set.mem_univ z)

/-- `ModularForm.L two_pos eta32FormGamma0` is an entire continuation of `(congruentCurve 1).LSeries`. -/
private theorem isEntireContinuation_L_eta32 :
    IsEntireContinuation (congruentCurve 1)
      (ModularForm.L two_pos TunnellQuaternions.eta32FormGamma0) := by
  refine ⟨CuspForm.differentiable_L two_pos TunnellQuaternions.eta32FormGamma0, fun s hs ↦ ?_⟩
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos TunnellQuaternions.eta32FormGamma0
    (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  have hL' : ModularForm.L two_pos TunnellQuaternions.eta32FormGamma0 s =
      LSeries
        (fun m ↦ (UpperHalfPlane.qExpansion 1 TunnellQuaternions.eta32FormGamma0).coeff m) s := by
    simpa using hL.symm
  rw [hL', congruentCurve_eq, TunnellCongruentNumber.congruentCurve_one_eq_E32Q,
    WeierstrassCurve.LSeries]
  congr 1
  funext m
  simp [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff, modularity_32a]

/-- `ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0)` is an entire continuation of
`(congruentCurve n).LSeries` for every squarefree `n ≡ 3 (mod 8)`. -/
private theorem isEntireContinuation_L_twistChiD {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    IsEntireContinuation (congruentCurve n)
      (ModularForm.L two_pos
        (RankinSelbergOne.twistChiD 32 hD_fund TunnellQuaternions.eta32FormGamma0)) := by
  refine ⟨CuspForm.differentiable_L two_pos _, fun s hs ↦ ?_⟩
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos
    (RankinSelbergOne.twistChiD 32 hD_fund TunnellQuaternions.eta32FormGamma0)
    (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos
        (RankinSelbergOne.twistChiD 32 hD_fund TunnellQuaternions.eta32FormGamma0) s =
      LSeries (fun m ↦ (UpperHalfPlane.qExpansion 1
        (RankinSelbergOne.twistChiD 32 hD_fund TunnellQuaternions.eta32FormGamma0)).coeff m) s := by
    simpa using hL.symm
  rw [hL', congruentCurve_eq, WeierstrassCurve.LSeries]
  congr 1
  funext m
  exact TunnellCongruentNumber.qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction
    hn_sq hn8 hD_fund m

/-- Coordinate equivalence identifies `quatSiegelTheta G Z` with `siegelTheta (evenQuaternaryLattice G) Z`. -/
private theorem quatSiegelTheta_eq_siegelTheta {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix (Fin 4) (Fin 4) ℤ) [YoshidaGenusTwo.PosDefEvenQuaternary G]
    (Z : Matrix n n ℂ) :
    quatSiegelTheta G Z = TauTrack.Siegel.siegelTheta (YoshidaGenusTwo.evenQuaternaryLattice G) Z := by
  let e : (Fin 4 → ℤ) ≃ YoshidaGenusTwo.evenQuaternaryLattice G :=
    (YoshidaGenusTwo.quatCoordEquiv G).toEquiv
  let pe : (n → (Fin 4 → ℤ)) ≃ (n → YoshidaGenusTwo.evenQuaternaryLattice G) :=
    Equiv.piCongrRight fun _ ↦ e
  rw [TauTrack.Siegel.siegelTheta, ← pe.tsum_eq]
  refine tsum_congr fun X ↦ ?_
  rw [TauTrack.Siegel.thetaTerm]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, TauTrack.Siegel.cx,
    Matrix.map_apply, TauTrack.Siegel.gramL_apply, pe, Equiv.piCongrRight_apply, Pi.map_apply, e,
    LinearEquiv.coe_toEquiv, YoshidaGenusTwo.inner_quatCoordEquiv_eq_dotProduct,
    Complex.ofReal_intCast]

private theorem yoshida32_eq_yoshidaCusp32 {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    yoshida32 Z = YoshidaGenusTwo.yoshidaCusp32 Z := by
  have h1 : gram32R1 = TunnellQuaternions.gramR1.G := rfl
  have h2 : gram32R2 = TunnellQuaternions.gramR2.G := rfl
  have h12 : gram32I12 = TunnellQuaternions.gramI12.G := rfl
  rw [yoshida32, h1, h2, h12,
    quatSiegelTheta_eq_siegelTheta TunnellQuaternions.gramR1.G Z,
    quatSiegelTheta_eq_siegelTheta TunnellQuaternions.gramR2.G Z,
    quatSiegelTheta_eq_siegelTheta TunnellQuaternions.gramI12.G Z]
  rfl

/-! ### Proofs of the Nine Challenge Statements -/

theorem torsion_and_congruentNumber_iff_finrank {n : ℕ} (hn : 0 < n) :
    (∀ P : (congruentCurve n).toAffine.Point, IsOfFinAddOrder P → 2 • P = 0) ∧
      (IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0) :=
  ⟨fun _ hP ↦ TunnellCongruentNumber.two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve hn hP,
   TunnellCongruentNumber.isCongruentNumber_iff_finrank_ne_zero hn⟩

theorem fermat_and_bsd_rank_clause_congruentCurve_one :
    (¬ ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u ^ 4 - v ^ 4 = w ^ 2) ∧
      ¬ IsCongruentNumber 1 ∧
      Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 1) ∧
      (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F → F 1 ≠ 0) := by
  have hrank0 : Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 := by
    rw [congruentCurve_eq, TunnellCongruentNumber.congruentCurve_one_eq_E32Q]
    exact TunnellCongruentNumber.finrank_point_E32Q
  have hne0 : ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F → F 1 ≠ 0 := by
    intro F hF
    rw [eq_of_isEntireContinuation hF isEntireContinuation_L_eta32]
    exact TunnellWaldspurger.L_eta32_one_ne_zero
  refine ⟨TunnellCongruentNumber.not_exists_pow_four_sub_pow_four_eq_sq,
    TunnellCongruentNumber.not_isCongruentNumber_one, hrank0,
    ⟨⟨_, isEntireContinuation_L_eta32⟩, fun F hF ↦ ?_⟩, hne0⟩
  have hana : AnalyticAt ℂ F 1 :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF.1) 1 (Set.mem_univ 1)
  rw [hrank0, Nat.cast_zero, hana.analyticOrderAt_eq_zero]
  exact hne0 F hF

theorem exists_entire_continuation_congruentCurve :
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      ∃ F : ℂ → ℂ, IsEntireContinuation (congruentCurve n) F) ∧
    (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 3) F → F 1 ≠ 0) ∧
    (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 11) F → F 1 ≠ 0) ∧
    (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 19) F → F 1 ≠ 0) := by
  refine ⟨fun {n} hn_sq hn8 ↦ ?_, fun F hF ↦ ?_, fun F hF ↦ ?_, fun F hF ↦ ?_⟩
  · have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
    exact ⟨_, isEntireContinuation_L_twistChiD hn_sq hn8⟩
  · have hsq : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
    have : NeZero (-(3 : ℤ)).natAbs := ⟨by decide⟩
    rw [eq_of_isEntireContinuation hF (isEntireContinuation_L_twistChiD hsq (by decide)),
      ne_eq, TunnellWaldspurger.L_twist_eta32_one_eq_zero_iff hsq (by decide),
      TunnellWaldspurger.coeff_tunnellSeries_one_three]
    decide
  · have hsq : Squarefree (11 : ℕ) := (by decide : Nat.Prime 11).squarefree
    have : NeZero (-(11 : ℤ)).natAbs := ⟨by decide⟩
    rw [eq_of_isEntireContinuation hF (isEntireContinuation_L_twistChiD hsq (by decide)),
      ne_eq, TunnellWaldspurger.L_twist_eta32_one_eq_zero_iff hsq (by decide),
      TunnellCongruentNumber.coeff_tunnellSeries_one_eleven]
    decide
  · have hsq : Squarefree (19 : ℕ) := (by decide : Nat.Prime 19).squarefree
    have : NeZero (-(19 : ℤ)).natAbs := ⟨by decide⟩
    rw [eq_of_isEntireContinuation hF (isEntireContinuation_L_twistChiD hsq (by decide)),
      ne_eq, TunnellWaldspurger.L_twist_eta32_one_eq_zero_iff hsq (by decide),
      TunnellCongruentNumber.coeff_tunnellSeries_one_nineteen]
    decide

theorem tunnell_waldspurger_central_L_ratio {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {Fn F3 : ℂ → ℂ} (hFn : IsEntireContinuation (congruentCurve n) Fn)
    (hF3 : IsEntireContinuation (congruentCurve 3) F3) :
    ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / ((Real.sqrt (3 : ℝ) : ℂ) * F3 1) =
      ((((2 * ({v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard : ℤ) -
        ({v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard : ℤ)) : ℤ) : ℂ) ^ 2) /
        16 := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  have : NeZero (-(3 : ℤ)).natAbs := ⟨by decide⟩
  have hsq3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
  rw [eq_of_isEntireContinuation hFn (isEntireContinuation_L_twistChiD hn_sq hn8),
    eq_of_isEntireContinuation hF3 (isEntireContinuation_L_twistChiD hsq3 (by decide)),
    TunnellWaldspurger.L_twist_eta32_ratio_eq hn_sq hn8,
    TunnellQuaternions.coeff_tunnellSeries_one_eq_emb_sub hn8,
    TunnellQuaternions.ncard_tunnell32_eq hn8,
    TunnellQuaternions.ncard_tunnell8_eq hn8]
  push_cast
  ring

theorem L_congruentCurve_one_eq_zero_iff_ternary {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {F : ℂ → ℂ} (hF : IsEntireContinuation (congruentCurve n) F) :
    F 1 = 0 ↔
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
        2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  rw [eq_of_isEntireContinuation hF (isEntireContinuation_L_twistChiD hn_sq hn8),
    TunnellWaldspurger.L_twist_eta32_one_eq_zero_iff hn_sq hn8,
    TunnellCongruentNumber.coeff_tunnellSeries_one_eq_zero_iff_ncard hn8]

theorem tunnell_congruent_number_iff {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hBSD : BSDRankClause (congruentCurve n)) :
    IsCongruentNumber n ↔
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
        2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard := by
  have hn_pos : 0 < n := by omega
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  let F₀ := ModularForm.L two_pos
    (RankinSelbergOne.twistChiD 32
      (GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
      TunnellQuaternions.eta32FormGamma0)
  have hF₀ : IsEntireContinuation (congruentCurve n) F₀ :=
    isEntireContinuation_L_twistChiD hn_sq hn8
  have hana : AnalyticAt ℂ F₀ 1 :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF₀.1) 1 (Set.mem_univ 1)
  have hrank0_iff : Module.finrank ℤ (congruentCurve n).toAffine.Point = 0 ↔ F₀ 1 ≠ 0 := by
    rw [← Nat.cast_eq_zero (R := ℕ∞), ← hBSD.2 F₀ hF₀, hana.analyticOrderAt_eq_zero]
  rw [(torsion_and_congruentNumber_iff_finrank hn_pos).2, ne_eq, hrank0_iff, not_not,
    L_congruentCurve_one_eq_zero_iff_ternary hn_sq hn8 hF₀]

theorem congruent_number_219_central_zero :
    IsCongruentNumber 219 ∧
      Module.finrank ℤ (congruentCurve 219).toAffine.Point ≠ 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 219) F → F 1 = 0 := by
  have hsq219 : Squarefree (219 : ℕ) := by
    rw [show (219 : ℕ) = 3 * 73 by norm_num, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 73).squarefree⟩
  have : NeZero (-(219 : ℤ)).natAbs := ⟨by decide⟩
  refine ⟨TunnellCongruentNumber.isCongruentNumber_219,
    TunnellCongruentNumber.finrank_point_congruentCurve_219_ne_zero, fun F hF ↦ ?_⟩
  rw [eq_of_isEntireContinuation hF (isEntireContinuation_L_twistChiD hsq219 (by decide)),
    (TunnellWaldspurger.L_twist_eta32_one_eq_zero_iff hsq219 (by decide)).mpr
      TunnellCongruentNumber.coeff_tunnellSeries_one_219]

theorem yoshida_genus_two_birth_and_bocherer_32 :
    (∀ Z : Matrix (Fin 0) (Fin 0) ℂ, yoshida32 Z = 0) ∧
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ, 0 < (Z 0 0).im → yoshida32 Z = 0) ∧
    (∀ (m : Type) [Fintype m] [DecidableEq m] (Z : Matrix m m ℂ),
      Z.IsSymm → (Z.map Complex.im).PosDef →
      Filter.Tendsto
        (fun t : ℝ ↦
          yoshida32 (Matrix.fromBlocks Z 0 0 (Matrix.of fun _ _ : Fin 1 ↦ Complex.I * (t : ℂ))))
        Filter.atTop (nhds (yoshida32 Z))) ∧
    (∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z.IsSymm ∧ (Z.map Complex.im).PosDef ∧ yoshida32 Z ≠ 0) ∧
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      ∀ {Fn F3 : ℂ → ℂ},
        IsEntireContinuation (congruentCurve n) Fn →
        IsEntireContinuation (congruentCurve 3) F3 →
        ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / ((Real.sqrt (3 : ℝ) : ℂ) * F3 1) =
          (yoshidaCoeff32 (principalMatRed (-(n : ℤ))) : ℂ) ^ 2 / 4 ∧
        (Fn 1 = 0 ↔ yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0)) := by
  refine ⟨fun Z ↦ ?_, fun Z hZ ↦ ?_, fun m _ _ Z hZ_symm hZ_pos ↦ ?_, ?_,
    fun {n} hn_sq hn8 {Fn F3} hFn hF3 ↦ ?_⟩
  · rw [yoshida32_eq_yoshidaCusp32]
    exact YoshidaGenusTwo.yoshidaCusp32_genus0 Z
  · rw [yoshida32_eq_yoshidaCusp32]
    let τ : UpperHalfPlane := ⟨Z 0 0, hZ⟩
    have hZτ : Z = TauTrack.Siegel.DegreeOne.m1 (τ : ℂ) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hZτ]
    exact YoshidaGenusTwo.yoshidaCusp32_genus1 τ
  · simp_rw [yoshida32_eq_yoshidaCusp32]
    have hpinch := YoshidaGenusTwo.tendsto_yoshidaCusp32_pinch ⟨Z, hZ_symm, hZ_pos⟩
    refine hpinch.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    congr 1
    dsimp only [TauTrack.Siegel.pinch]
    rw [max_eq_left ht]
    congr 1
    ext i j
    fin_cases i; fin_cases j
    simp [TauTrack.Siegel.itPt, TauTrack.Siegel.cx]
  · obtain ⟨⟨Z, hZ_symm, hZ_pos⟩, hne⟩ := YoshidaGenusTwo.exists_yoshidaCusp32_genus2_ne_zero
    exact ⟨Z, hZ_symm, hZ_pos, by rwa [yoshida32_eq_yoshidaCusp32]⟩
  · have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
    have : NeZero (-(3 : ℤ)).natAbs := ⟨by decide⟩
    have hsq3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
    rw [yoshidaCoeff32_eq, principalMatRed_eq]
    refine ⟨?_, ?_⟩
    · rw [eq_of_isEntireContinuation hFn (isEntireContinuation_L_twistChiD hn_sq hn8),
        eq_of_isEntireContinuation hF3 (isEntireContinuation_L_twistChiD hsq3 (by decide)),
        TunnellWaldspurger.L_twist_eta32_ratio_eq hn_sq hn8,
        BochererBridge.yoshidaCoeff32_principalMat hn8, Rat.cast_intCast]
    · rw [eq_of_isEntireContinuation hFn (isEntireContinuation_L_twistChiD hn_sq hn8),
        BochererBridge.L_twist_eta32_eq_zero_iff_yoshidaCoeff32 hn_sq hn8]

theorem orbital_bocherer_dichotomy_37a :
    (∀ {D : ℤ}, D < 0 →
      (∑ᶠ T ∈ {T | IsGaussReducedEvenMat2 D T},
        yoshidaCoeff37a T / (autSL2Card T : ℚ)) = 0) ∧
    (∀ {D : ℤ}, D < 0 → 4 ∣ D ^ 2 - D →
      {T | IsGaussReducedEvenMat2 D T}.ncard = 1 →
      yoshidaCoeff37a (principalMatRed D) = 0) ∧
    (∀ D ∈ ({-3, -4, -7, -8, -11, -19, -43, -67, -163} : Set ℤ),
      yoshidaCoeff37a (principalMatRed D) = 0) ∧
    ({T | IsGaussReducedEvenMat2 (-15) T} = {!![2, 1; 1, 8], !![4, 1; 1, 4]} ∧
      yoshidaCoeff37a !![2, 1; 1, 8] / (autSL2Card !![2, 1; 1, 8] : ℚ) -
        yoshidaCoeff37a !![4, 1; 1, 4] / (autSL2Card !![4, 1; 1, 4] : ℚ) = 2) ∧
    ({T | IsGaussReducedEvenMat2 (-23) T} =
        {!![2, 1; 1, 12], !![4, 1; 1, 6], !![4, -1; -1, 6]} ∧
      ∀ {ω : ℂ}, 1 + ω + ω ^ 2 = 0 →
        (yoshidaCoeff37a !![2, 1; 1, 12] : ℂ) / (autSL2Card !![2, 1; 1, 12] : ℂ) +
          ω * ((yoshidaCoeff37a !![4, 1; 1, 6] : ℂ) / (autSL2Card !![4, 1; 1, 6] : ℂ)) +
          ω ^ 2 *
            ((yoshidaCoeff37a !![4, -1; -1, 6] : ℂ) /
              (autSL2Card !![4, -1; -1, 6] : ℂ)) =
            3 / 2) := by
  have hset_eq : ∀ D : ℤ,
      {T | IsGaussReducedEvenMat2 D T} =
        ((OrbitalBocherer37.reducedEvenForms D : Finset _) : Set _) := fun D ↦ by
    ext T
    simp [isGaussReducedEvenMat2_iff, OrbitalBocherer37.mem_reducedEvenForms_iff]
  have hdich := OrbitalBocherer37.orbitalBocherer37a_dichotomy
  refine ⟨fun {D} hD ↦ ?_, fun {D} hD hD4 hcard ↦ ?_, fun D hD ↦ ?_, ⟨?_, ?_⟩, ⟨?_, fun hω ↦ ?_⟩⟩
  · rw [hset_eq D, finsum_mem_coe_finset]
    exact OrbitalBocherer37.orbitalBochererSum37a_eq_zero hD
  · rw [hset_eq D, Set.ncard_coe_finset] at hcard
    rw [yoshidaCoeff37a_eq, principalMatRed_eq]
    exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one hD hD4 hcard
  · obtain ⟨h3, h4, h7, h8, h11, h19, h43, h67, h163⟩ :=
      OrbitalBocherer37.card_reducedEvenForms_heegner
    rw [yoshidaCoeff37a_eq, principalMatRed_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h3
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h4
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h7
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h8
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h11
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h19
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h43
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h67
    · exact OrbitalBocherer37.yoshidaCoeff37a_principalMatRed_eq_zero_of_card_eq_one
        (by decide) (by decide) h163
  · rw [hset_eq (-15), OrbitalBocherer37.reducedEvenForms_neg15]
    simp
  · exact hdich.2.2.1.2
  · rw [hset_eq (-23), OrbitalBocherer37.reducedEvenForms_neg23]
    simp
  · exact hdich.2.2.2.2 hω

end TunnellBochererBSD
