module

public import TauTrack.PsiRankinSelberg.EtaCharMul

/-!
# The Shimura integrand: weights differing by one, characters multiplying

S69 stage 4(d) (`docs/S69-RANKIN-SELBERG-P.md`). For `f` of weight `k` and character `χ`, and
`g` of weight `k + 1` and character `ψ`, on `Γ₀(N)`, the function

  `H(z) = f(z) · \overline{g(z)} · y^{k+1}`   (`pairing`)

satisfies, for `γ ∈ Γ₀(N)` with bottom row `(c, d)`,

  `H(γz) = χ(d) \overline{ψ(d)} (cz + d)^{−1} H(z)`   (`pairing_smul`).

So `H` has weight `−1` and character `χψ̄` (for `S69`: `f₁` of weight 2 with `χ₁₂`, `f₂` of weight 3
with `χ₋₃`, so `χψ̄ = χ₁₂χ₋₃ = χ₋₄`). This is the graded-monoid fact of `docs/ETA-MONOID.md` on the
level of functions: weights add (`k − (k + 1) = −1`, with `ḡ` of weight `−(k+1)` in the holomorphic
variable and `y^{k+1}` cancelling the antiholomorphic part) and characters multiply. It is what
makes `H(z) y^{−1} E_φ(z, s)` invariant under `Γ₀(N)`.

`charSpace_smul` is the pointwise form `f(γz) = χ(d)(cz + d)^k f(z)` of membership in
TauCeti's `functionCharSpace`.
-/

@[expose] public section

open TauCeti TauCeti.ModularForm UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

namespace TauTrack.PsiRankinSelberg.PairingWeight

variable {N : ℕ} [NeZero N]

/-- The character value at the lower-right entry of `γ ∈ Γ₀(N)`. -/
noncomputable abbrev chiAt (χ : (ZMod N)ˣ →* ℂˣ) (γ : Gamma0 N) : ℂ :=
  (χ ((Gamma0Map N).toHomUnits γ) : ℂ)

omit [NeZero N] in
/-- **Pointwise form of the character space**: `f(γz) = χ(d)(cz + d)^k f(z)`. -/
theorem charSpace_smul {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) (γ : Gamma0 N) (z : ℍ) :
    f ((γ : SL(2, ℤ)) • z) = chiAt χ γ * denom (γ : SL(2, ℤ)) z ^ k * f z := by
  have h := congrFun ((mem_functionCharSpace_iff _ _ _).mp hf γ) z
  rw [show Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) = ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
    from rfl, ← ModularForm.SL_slash, ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at h
  have hD : denom (γ : SL(2, ℤ)) z ≠ 0 := denom_ne_zero _ z
  rw [zpow_neg, ← div_eq_mul_inv, div_eq_iff (zpow_ne_zero _ hD)] at h
  rw [h, chiAt]
  ring

/-- **The Shimura integrand** `f · ḡ · y^{k+1}`. -/
noncomputable def pairing (k : ℕ) (f g : ℍ → ℂ) (z : ℍ) : ℂ :=
  f z * conj (g z) * ((z.im ^ (k + 1) : ℝ) : ℂ)

theorem normSq_denom_eq (γ : SL(2, ℤ)) (z : ℍ) :
    ((Complex.normSq (denom γ z) : ℝ) : ℂ) = denom γ z * conj (denom γ z) := by
  rw [Complex.mul_conj]

/-- **Weight `−1`, character `χψ̄`**: `H(γz) = χ(d) ψ̄(d) (cz + d)^{−1} H(z)`. -/
theorem pairing_smul {k : ℕ} {χ ψ : (ZMod N)ˣ →* ℂˣ} {f g : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) (hg : g ∈ functionCharSpace (k + 1 : ℕ) ψ)
    (γ : Gamma0 N) (z : ℍ) :
    pairing k f g ((γ : SL(2, ℤ)) • z) =
      chiAt χ γ * conj (chiAt ψ γ) * (denom (γ : SL(2, ℤ)) z)⁻¹ * pairing k f g z := by
  have hD : denom (γ : SL(2, ℤ)) z ≠ 0 := denom_ne_zero _ z
  have hDc : conj (denom (γ : SL(2, ℤ)) z) ≠ 0 := (map_ne_zero _).mpr hD
  rw [pairing, pairing, charSpace_smul hf, charSpace_smul hg, ModularGroup.im_smul_eq_div_normSq,
    div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, normSq_denom_eq]
  simp only [zpow_natCast, map_mul, map_pow]
  field_simp
  ring

end TauTrack.PsiRankinSelberg.PairingWeight
