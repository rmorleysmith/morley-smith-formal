module

public import TauTrack.Siegel.Fourier
public import TauTrack.Siegel.TorusLift
public import TauTrack.Siegel.ParametricRect
public import TauTrack.Siegel.ThetaInversionLattice
import Mathlib.Tactic

/-!
# The Fourier coefficients of a Siegel modular form: stages B.2 and C

For a Siegel modular form `F` and `W ∈ ℍ_n`, the function of a real `n × n` array `x`

  `slice F W x = F(W + X + Xᵀ)`     (`X` the matrix of `x`)

is continuous and periodic under `ℤ^{n × n}`. Its Fourier coefficient at an integral matrix `M` is
`fc F W M`. The pairing in the exponent is `fpair M Z = ∑_{i,j} M_ij Z_ij = tr(Mᵀ Z)`.

* `SiegelModularForm.fc_add_cx`: for `N` real symmetric,
  `fc F (W + N) M = e^{πi ⟨M, N⟩} fc F W M` (invariance of Haar measure on the torus).
* `SiegelModularForm.fc_add_I_smul_cx`: for `N` real symmetric with `Im W + tN > 0` on `[0, 1]`,
  `fc F (W + iN) M = e^{−π ⟨M, N⟩} fc F W M`. This is Cauchy's theorem on the unit square for
  `w ↦ F(W + wN + X + Xᵀ)`, integrated over `x` (`parametric_eq_of_translation_invariant`).
* `SiegelModularForm.coeff`: the Fourier coefficient `a(M)`, a number that does not depend on a
  base point.
* `SiegelModularForm.fc_eq`: **`fc F Z M = a(M) e^{πi ⟨M, Z⟩}` for every `Z ∈ ℍ_n`.**

The cone of positive definite matrices is convex, so any two imaginary parts are joined by a
segment; no connectedness argument is needed.

Batch S4, stages B.2 and C (Siegel track, `docs/ROADMAP.md`; outline in `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open Matrix Complex MeasureTheory
open scoped Real

namespace TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℤ}

/-! ## The pairing `⟨M, Z⟩ = ∑ M_ij Z_ij` -/

/-- The pairing `⟨M, Z⟩ = ∑_{i,j} M_ij Z_ij = tr(Mᵀ Z)` of an integral with a complex matrix. -/
def fpair (M : Matrix n n ℤ) (Z : Matrix n n ℂ) : ℂ := ∑ i, ∑ j, (M i j : ℂ) * Z i j

theorem fpair_add (M : Matrix n n ℤ) (Z W : Matrix n n ℂ) :
    fpair M (Z + W) = fpair M Z + fpair M W := by
  simp only [fpair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem fpair_smul (M : Matrix n n ℤ) (c : ℂ) (Z : Matrix n n ℂ) :
    fpair M (c • Z) = c * fpair M Z := by
  simp only [fpair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem fpair_sub (M : Matrix n n ℤ) (Z W : Matrix n n ℂ) :
    fpair M (Z - W) = fpair M Z - fpair M W := by
  simp only [fpair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem fpair_eq_trace (M : Matrix n n ℤ) (Z : Matrix n n ℂ) :
    fpair M Z = ((ci M)ᵀ * Z).trace := by
  simp only [fpair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ci,
    Matrix.map_apply]
  exact Finset.sum_comm

/-! ## The slice of a function on `ℍ_n` along the real directions -/

/-- The real symmetric matrix `X + Xᵀ` of an array `x`. -/
def symOf (b : n × n → ℝ) : Matrix n n ℝ := Matrix.of fun i j => b (i, j) + b (j, i)

theorem symOf_isSymm (b : n × n → ℝ) : (symOf b).IsSymm := by
  ext i j
  simp [symOf, add_comm]

theorem symOf_add (a b : n × n → ℝ) : symOf (a + b) = symOf a + symOf b := by
  ext i j
  simp [symOf]
  ring

/-- `x ↦ F(W + X + Xᵀ)`, a function on real `n × n` arrays. -/
noncomputable def slice (F : SiegelUpperHalfSpace n → ℂ) (W : Matrix n n ℂ) (x : n × n → ℝ) : ℂ :=
  extend F (fun i j => (W + cx (symOf x)) i j)

theorem slice_add (F : SiegelUpperHalfSpace n → ℂ) (W : Matrix n n ℂ) (x b : n × n → ℝ) :
    slice F W (x + b) = slice F (W + cx (symOf b)) x := by
  unfold slice
  rw [symOf_add, cx_add, add_assoc, add_comm (cx (symOf x))]

theorem cx_isSymm {N : Matrix n n ℝ} (hN : N.IsSymm) : (cx N).IsSymm := by
  rw [IsSymm, ← cx_transpose, hN.eq]

theorem map_im_add_cx (W : Matrix n n ℂ) (N : Matrix n n ℝ) :
    (W + cx N).map Complex.im = W.map Complex.im := by
  ext i j
  simp [cx]

theorem isSiegel_add_cx {W : Matrix n n ℂ} (hW : IsSiegel W) {N : Matrix n n ℝ} (hN : N.IsSymm) :
    IsSiegel (W + cx N) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_add, hW.1.eq, (cx_isSymm hN).eq]
  · rw [map_im_add_cx]
    exact hW.2

/-- The symmetric integral matrix of an integral array. -/
def symOfInt (m : n × n → ℤ) : Matrix n n ℤ := Matrix.of fun i j => m (i, j) + m (j, i)

theorem symOfInt_isSymm (m : n × n → ℤ) : (symOfInt m).IsSymm := by
  ext i j
  simp [symOfInt, add_comm]

theorem cx_symOf_intCast (m : n × n → ℤ) :
    cx (symOf fun p => (m p : ℝ)) = ci (symOfInt m) := by
  ext i j
  simp [cx, ci, symOf, symOfInt]

/-- **The slice of a Siegel modular form is periodic.** -/
theorem SiegelModularForm.slice_add_int (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : IsSiegel W) (x : n × n → ℝ) (m : n × n → ℤ) :
    slice F W (x + fun p => (m p : ℝ)) = slice F W x := by
  have h1 := isSiegel_add_cx hW (symOf_isSymm x)
  have h2 := isSiegel_add_ci h1 (symOfInt_isSymm m)
  have e : W + cx (symOf (x + fun p => (m p : ℝ))) = W + cx (symOf x) + ci (symOfInt m) := by
    rw [symOf_add, cx_add, cx_symOf_intCast, add_assoc]
  unfold slice
  rw [e, extend_of_isSiegel F h2, extend_of_isSiegel F h1]
  exact F.map_add_ci ⟨_, h1⟩ (symOfInt_isSymm m)

/-- The slice of a holomorphic function is continuous. -/
theorem continuous_slice {F : SiegelUpperHalfSpace n → ℂ} (hF : IsHolomorphic F)
    {W : Matrix n n ℂ} (hW : IsSiegel W) : Continuous (slice F W) := by
  have h1 : Continuous fun x : n × n → ℝ => (fun i j => (W + cx (symOf x)) i j : n → n → ℂ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun x : n × n → ℝ => W i j + ((x (i, j) + x (j, i) : ℝ) : ℂ)
    fun_prop
  exact hF.continuousOn.comp_continuous h1
    fun x => mem_domain_of_isSiegel (isSiegel_add_cx hW (symOf_isSymm x))

/-- The Fourier coefficient of the slice at the integral matrix `M`. -/
noncomputable def fc (F : SiegelUpperHalfSpace n → ℂ) (W : Matrix n n ℂ) (M : Matrix n n ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (torusLift (slice F W)) (fun p : n × n => M p.1 p.2)

/-! ## Real translations -/

/-- Translation of the base point by `X + Xᵀ`. -/
theorem SiegelModularForm.fc_add_symOf (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : IsSiegel W) (b : n × n → ℝ) (M : Matrix n n ℤ) :
    fc F (W + cx (symOf b)) M =
      cexp (2 * π * I * ∑ p : n × n, (M p.1 p.2 : ℂ) * b p) * fc F W M := by
  unfold fc
  rw [← mFourierCoeff_torusLift_add (F.slice_add_int hW) b]
  congr 2
  funext x
  exact (slice_add F W x b).symm

/-- **Real translations**: `fc F (W + N) M = e^{πi ⟨M, N⟩} fc F W M` for `N` real symmetric. -/
theorem SiegelModularForm.fc_add_cx (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : IsSiegel W) {N : Matrix n n ℝ} (hN : N.IsSymm) (M : Matrix n n ℤ) :
    fc F (W + cx N) M = cexp (π * I * fpair M (cx N)) * fc F W M := by
  have e : symOf (fun p : n × n => N p.1 p.2 / 2) = N := by
    ext i j
    have := hN.apply i j
    simp only [symOf, Matrix.of_apply]
    rw [this]
    ring
  have h := F.fc_add_symOf hW (fun p : n × n => N p.1 p.2 / 2) M
  rw [e] at h
  have hexp : 2 * π * I * ∑ p : n × n, (M p.1 p.2 : ℂ) * ((N p.1 p.2 / 2 : ℝ) : ℂ) =
      π * I * fpair M (cx N) := by
    rw [Fintype.sum_prod_type]
    simp only [fpair, cx, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h, hexp]

/-! ## Imaginary translations -/

theorem map_im_add_smul_cx (W : Matrix n n ℂ) (N : Matrix n n ℝ) (w : ℂ) :
    (W + w • cx N).map Complex.im = W.map Complex.im + w.im • N := by
  ext i j
  simp [cx]

theorem isSiegel_add_smul_cx {W : Matrix n n ℂ} (hW : W.IsSymm) {N : Matrix n n ℝ}
    (hN : N.IsSymm) {w : ℂ} (hpos : (W.map Complex.im + w.im • N).PosDef) :
    IsSiegel (W + w • cx N) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_add, transpose_smul, hW.eq, (cx_isSymm hN).eq]
  · rw [map_im_add_smul_cx]
    exact hpos

/-- The unit box, on which Mathlib computes Fourier coefficients. -/
def unitBox (d : Type*) : Set (d → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

theorem measurableSet_unitBox (d : Type*) [Fintype d] : MeasurableSet (unitBox d) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

theorem unitBox_subset (d : Type*) :
    unitBox d ⊆ Set.pi Set.univ fun _ : d => Set.Icc (0 : ℝ) 1 :=
  fun _ hx i _ => Set.Ioc_subset_Icc_self (hx i)

/-- The integrand of the contour shift: the slice at `W + wN`, times the character at `M`, times
the factor `e^{−πi ⟨M, N⟩ w}` that makes the integral over `x` invariant under real shifts of
`w`. -/
noncomputable def shiftKernel (F : SiegelUpperHalfSpace n → ℂ) (W : Matrix n n ℂ)
    (N : Matrix n n ℝ) (M : Matrix n n ℤ) (x : n × n → ℝ) (w : ℂ) : ℂ :=
  cexp (-(2 * π * I * ∑ p : n × n, (M p.1 p.2 : ℂ) * x p)) * slice F (W + w • cx N) x *
    cexp (-(π * I * fpair M (cx N) * w))

/-- The integral of the kernel over the unit box is the Fourier coefficient times the twist. -/
theorem SiegelModularForm.integral_shiftKernel (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : W.IsSymm) {N : Matrix n n ℝ} (hN : N.IsSymm) (M : Matrix n n ℤ) {w : ℂ}
    (hpos : (W.map Complex.im + w.im • N).PosDef) :
    ∫ x in unitBox (n × n), shiftKernel F W N M x w =
      fc F (W + w • cx N) M * cexp (-(π * I * fpair M (cx N) * w)) := by
  unfold shiftKernel fc
  rw [integral_mul_const,
    mFourierCoeff_torusLift (F.slice_add_int (isSiegel_add_smul_cx hW hN hpos))]
  rfl

theorem mem_unitSquare_im {w : ℂ} (hw : w ∈ unitSquare) : w.im ∈ Set.Icc (0 : ℝ) 1 := hw.2

/-- The kernel is jointly continuous on `ℝ^{n × n} × [0,1]²`. -/
theorem continuousOn_shiftKernel {F : SiegelUpperHalfSpace n → ℂ} (hF : IsHolomorphic F)
    {W : Matrix n n ℂ} (hW : W.IsSymm) {N : Matrix n n ℝ} (hN : N.IsSymm) (M : Matrix n n ℤ)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (W.map Complex.im + t • N).PosDef) (C : Set (n × n → ℝ)) :
    ContinuousOn (Function.uncurry (shiftKernel F W N M)) (C ×ˢ unitSquare) := by
  have hg : Continuous fun q : (n × n → ℝ) × ℂ =>
      (fun i j => (W + q.2 • cx N + cx (symOf q.1)) i j : n → n → ℂ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun q : (n × n → ℝ) × ℂ =>
      W i j + q.2 * (N i j : ℂ) + ((q.1 (i, j) + q.1 (j, i) : ℝ) : ℂ)
    fun_prop
  have h1 : ContinuousOn (fun q : (n × n → ℝ) × ℂ => slice F (W + q.2 • cx N) q.1)
      (C ×ˢ unitSquare) := by
    refine hF.continuousOn.comp hg.continuousOn ?_
    rintro ⟨x, w⟩ ⟨-, hw⟩
    exact mem_domain_of_isSiegel (isSiegel_add_cx
      (isSiegel_add_smul_cx hW hN (hpos _ (mem_unitSquare_im hw))) (symOf_isSymm x))
  have h2 : Continuous fun q : (n × n → ℝ) × ℂ =>
      cexp (-(2 * π * I * ∑ p : n × n, (M p.1 p.2 : ℂ) * q.1 p)) := by fun_prop
  have h3 : Continuous fun q : (n × n → ℝ) × ℂ => cexp (-(π * I * fpair M (cx N) * q.2)) := by
    fun_prop
  exact (h2.continuousOn.mul h1).mul h3.continuousOn

/-- The kernel is holomorphic in `w` on the unit square. -/
theorem differentiableOn_shiftKernel {F : SiegelUpperHalfSpace n → ℂ} (hF : IsHolomorphic F)
    {W : Matrix n n ℂ} (hW : W.IsSymm) {N : Matrix n n ℝ} (hN : N.IsSymm) (M : Matrix n n ℤ)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (W.map Complex.im + t • N).PosDef) (x : n × n → ℝ) :
    DifferentiableOn ℂ (shiftKernel F W N M x) unitSquare := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have hmem := mem_domain_of_isSiegel (isSiegel_add_cx
    (isSiegel_add_smul_cx hW hN (hpos _ (mem_unitSquare_im hw))) (symOf_isSymm x))
  have h1 : DifferentiableAt ℂ (extend F) (fun i j => (W + w • cx N + cx (symOf x)) i j) :=
    hF.differentiableAt (isOpen_domain.mem_nhds hmem)
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => (fun i j => (W + w • cx N + cx (symOf x)) i j : n → n → ℂ)) w := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    change DifferentiableAt ℂ (fun w : ℂ => W i j + w * (N i j : ℂ) + cx (symOf x) i j) w
    fun_prop
  have h3 : DifferentiableAt ℂ
      (extend F ∘ fun w : ℂ => (fun i j => (W + w • cx N + cx (symOf x)) i j : n → n → ℂ)) w :=
    h1.comp w h2
  have h4 : DifferentiableAt ℂ (fun w : ℂ => slice F (W + w • cx N) x) w := h3
  unfold shiftKernel
  exact (h4.const_mul _).mul (by fun_prop)

/-- **Imaginary translations**: for `N` real symmetric with `Im W + tN` positive definite on
`[0, 1]`, `fc F (W + iN) M = e^{−π ⟨M, N⟩} fc F W M`. -/
theorem SiegelModularForm.fc_add_I_smul_cx (F : SiegelModularForm n k) {W : Matrix n n ℂ}
    (hW : W.IsSymm) {N : Matrix n n ℝ} (hN : N.IsSymm) (M : Matrix n n ℤ)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (W.map Complex.im + t • N).PosDef) :
    fc F (W + I • cx N) M = cexp (π * I * fpair M (I • cx N)) * fc F W M := by
  have hinv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x in unitBox (n × n), shiftKernel F W N M x (s + t * I) =
        ∫ x in unitBox (n × n), shiftKernel F W N M x (t * I) := by
    intro s _ t ht
    have him1 : ((s : ℂ) + t * I).im = t := by simp
    have him2 : ((t : ℂ) * I).im = t := by simp
    have hV := isSiegel_add_smul_cx hW hN (w := (t : ℂ) * I) (by rw [him2]; exact hpos t ht)
    rw [F.integral_shiftKernel hW hN M (by rw [him1]; exact hpos t ht),
      F.integral_shiftKernel hW hN M (by rw [him2]; exact hpos t ht)]
    have e : W + ((s : ℂ) + t * I) • cx N = W + ((t : ℂ) * I) • cx N + cx (s • N) := by
      have : cx (s • N) = (s : ℂ) • cx N := by
        ext i j
        simp [cx]
      rw [this, add_smul]
      abel
    have hpair : fpair M (cx (s • N)) = s * fpair M (cx N) := by
      have : cx (s • N) = (s : ℂ) • cx N := by
        ext i j
        simp [cx]
      rw [this, fpair_smul]
    rw [e, F.fc_add_cx hV (hN.smul s), hpair, mul_right_comm, ← Complex.exp_add, mul_comm]
    congr 2
    ring
  have key : ∫ x in unitBox (n × n), shiftKernel F W N M x I =
      ∫ x in unitBox (n × n), shiftKernel F W N M x 0 :=
    parametric_eq_of_translation_invariant (μ := (volume : Measure (n × n → ℝ)))
      (isCompact_univ_pi fun _ : n × n => isCompact_Icc) (unitBox_subset (n × n))
      (measurableSet_unitBox (n × n))
      (continuousOn_shiftKernel F.holo hW hN M hpos _)
      (fun x _ => differentiableOn_shiftKernel F.holo hW hN M hpos x) hinv
  rw [F.integral_shiftKernel hW hN M (by simpa using hpos 1 (by simp)),
    F.integral_shiftKernel hW hN M (by simpa using hpos 0 (by simp))] at key
  rw [zero_smul, add_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at key
  rw [← key, fpair_smul, mul_comm, mul_assoc, ← Complex.exp_add]
  have : -(π * I * fpair M (cx N) * I) + π * I * (I * fpair M (cx N)) = 0 := by ring
  rw [this, Complex.exp_zero, mul_one]

/-! ## The coefficient -/

theorem posDef_segment {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (A + t • (B - A)).PosDef := by
  have e : A + t • (B - A) = (1 - t) • A + t • B := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    simpa using hA
  · exact Matrix.PosDef.posSemidef_add (hA.posSemidef.smul (sub_nonneg.mpr ht.2)) (hB.smul h0)

/-- **The Fourier coefficient `a(M)` of a Siegel modular form** at the integral matrix `M`,
normalised so that `F(Z) = ∑_M a(M) e^{πi ⟨M, Z⟩}`. It is defined at the base point `i·1`;
`fc_eq` shows that every base point gives the same number. -/
noncomputable def SiegelModularForm.coeff (F : SiegelModularForm n k) (M : Matrix n n ℤ) : ℂ :=
  fc F (I • (1 : Matrix n n ℂ)) M * cexp (-(π * I * fpair M (I • (1 : Matrix n n ℂ))))

theorem I_smul_one_isSymm : ((I : ℂ) • (1 : Matrix n n ℂ)).IsSymm := by
  rw [IsSymm, transpose_smul, transpose_one]

theorem map_im_I_smul_one : ((I : ℂ) • (1 : Matrix n n ℂ)).map Complex.im = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- **The Fourier coefficients of the slice at any point of `ℍ_n`**:
`fc F Z M = a(M) e^{πi ⟨M, Z⟩}`. -/
theorem SiegelModularForm.fc_eq (F : SiegelModularForm n k) {Z : Matrix n n ℂ} (hZ : IsSiegel Z)
    (M : Matrix n n ℤ) : fc F Z M = F.coeff M * cexp (π * I * fpair M Z) := by
  set X : Matrix n n ℝ := Z.map Complex.re with hX
  set Y : Matrix n n ℝ := Z.map Complex.im with hY
  have hXs : X.IsSymm := by
    ext i j
    simp [hX, hZ.1.apply i j]
  have hYs : Y.IsSymm := by
    ext i j
    simp [hY, hZ.1.apply i j]
  have hZeq : Z = I • (1 : Matrix n n ℂ) + I • cx (Y - 1) + cx X := by
    ext i j
    apply Complex.ext <;> by_cases h : i = j <;> simp [hX, hY, cx, h]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((I : ℂ) • (1 : Matrix n n ℂ)).map Complex.im + t • (Y - 1)).PosDef := by
    intro t ht
    rw [map_im_I_smul_one]
    exact posDef_segment Matrix.PosDef.one hZ.2 ht
  have h1 := F.fc_add_I_smul_cx I_smul_one_isSymm (hYs.sub Matrix.isSymm_one) M hseg
  have hV : IsSiegel (I • (1 : Matrix n n ℂ) + I • cx (Y - 1)) := by
    have := isSiegel_add_smul_cx I_smul_one_isSymm (hYs.sub Matrix.isSymm_one) (w := I)
      (by simpa using hseg 1 (by simp))
    exact this
  have h2 := F.fc_add_cx hV hXs M
  rw [← hZeq, h1] at h2
  rw [h2, SiegelModularForm.coeff]
  have hp : fpair M Z = fpair M (I • (1 : Matrix n n ℂ)) + fpair M (I • cx (Y - 1)) +
      fpair M (cx X) := by
    conv_lhs => rw [hZeq]
    rw [fpair_add, fpair_add]
  have hexp : cexp (π * I * fpair M (cx X)) * cexp (π * I * fpair M (I • cx (Y - 1))) =
      cexp (-(π * I * fpair M (I • (1 : Matrix n n ℂ)))) *
        cexp (π * I * (fpair M (I • (1 : Matrix n n ℂ)) + fpair M (I • cx (Y - 1)) +
          fpair M (cx X))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hp]
  linear_combination (fc F (I • (1 : Matrix n n ℂ)) M) * hexp

end TauTrack.Siegel
