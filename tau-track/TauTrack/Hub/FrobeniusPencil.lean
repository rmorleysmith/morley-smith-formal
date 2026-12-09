module

public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
public import TauTrack.SingularSeries.PluckerPrimePowers

/-!
# Hub: the Frobenius pencil is a Siegel index

For an elliptic curve `E` over `𝔽_q` with Frobenius `π` and trace `a = a_q`, TauCeti proves that the
degree on the Frobenius pencil is a binary quadratic form (`TauCeti.Isogeny.Hom.
degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace`):

  `deg(rπ − s) = q r² − a rs + s²`.

Write it as the genus-two Fourier index `T_E = (q, −a, 1)` of S65. Then (`degree_frobPencil_eq_linT`)

  `deg(rπ − s) = ℓ_{T_E}(s², r², rs)`,

the pairing of `T_E` with the Veronese point `(s², r², rs)`, which is a null vector of `bc − x²`
(`veronese_null`). So **isogeny degrees on the pencil are the values of the Siegel index on the null
cone.** Degrees are non-negative, so `T_E` is positive semi-definite: `Δ(T_E) = a² − 4q ≤ 0`
(`discT_frobIndex_nonpos`, which is TauCeti's Hasse bound `frobeniusTrace_sq_le_four_mul_card`). That
is the condition for `T_E` to index a Fourier coefficient of `E⁽²⁾_k`.

At `k = 2` that coefficient is proportional to Cohen's `H(1, 4q − a²) = H(4q − a²)`. For `q = p` this
counts the curves over `𝔽_p` of trace `a` (Deuring 1941; script V4 in
`scripts/numerics/frobenius_pencil_volcano.py`). Over `ℂ`, `Hub/NullCone.lean` has the same
determinant `t² − 4n` as the Gram determinant of the four curves of an endomorphism `α`, and its
negativity is the Hodge index theorem.

Credits: Hasse (1933), Weil's proof through the degree form (Silverman, *AEC* V.1.1); the degree form
and the Hasse bound in Lean are TauCeti's (with provenance noted there). Ours: the reading of the
degree form as a Siegel index on the Veronese null cone.
-/

@[expose] public section

open WeierstrassCurve TauCeti.Isogeny TauCeti.Isogeny.Hom TauTrack.Siegel

namespace TauTrack.Hub

variable {F : Type*} [Field F] [Finite F]

/-- The Frobenius pencil as a genus-two Fourier index: `T_E = (q, −a_q, 1)`. -/
noncomputable def frobIndex (W : WeierstrassCurve F) : ℤ × ℤ × ℤ :=
  ((Nat.card F : ℤ), -W.frobeniusTrace, 1)

theorem discT_frobIndex (W : WeierstrassCurve F) :
    discT (frobIndex W) = W.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ) := by
  simp [discT, frobIndex]; ring

/-- **Hasse's bound says that the Frobenius pencil is a Siegel index**: `Δ(T_E) ≤ 0`. -/
theorem discT_frobIndex_nonpos (W : WeierstrassCurve F) : discT (frobIndex W) ≤ 0 := by
  rw [discT_frobIndex]
  have := W.frobeniusTrace_sq_le_four_mul_card
  push_cast at this
  linarith

/-- The Veronese point `(s², r², rs)` is null for `bc − x²`. -/
theorem veronese_null (r s : ℤ) : coneF (s ^ 2) (r ^ 2) (r * s) = 0 := by
  simp [coneF]; ring

/-- **The degree on the Frobenius pencil is the Siegel index on the Veronese null cone**:
`deg(rπ − s) = ℓ_{T_E}(s², r², rs)`. -/
theorem degree_frobPencil_eq_linT (K : Type*) [Field K] [Algebra F K] [IsSepClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (r s : ℤ) :
    ((r • ofIsogeny (baseChangeFrobenius K W) - s • Hom.id (W⁄K).toAffine).degree : ℤ) =
      linT (frobIndex W) (s ^ 2) (r ^ 2) (r * s) := by
  rw [degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace]
  simp [linT, frobIndex]; ring

end TauTrack.Hub
