import LambertDigits.Additive.PhaseKernelLimits

/-! # The proved collision kernel at an arbitrary phase intensity -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
first moment paired with a constant phase intensity. -/
theorem phaseTargetFirstMoment {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β : ℝ) :
    F.fTarget (fun _ _ => β) / J = β * F.b := by
  have he : F.fTarget (fun _ _ => β) = β * F.fTarget (fun _ _ => 1) := by
    simp only [ReadField.fTarget,one_mul,mul_sum,mul_assoc,mul_left_comm]
  rw [he,mul_div_assoc]
  simp only [ReadField.fTarget,ReadField.b,one_mul]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the constant
phase quadratic target is the exact cell count times β squared. -/
theorem phaseTargetSecondMoment {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β : ℝ) :
    F.qTarget (fun _ _ => β) = (J : ℝ) * β^2 := by
  simp only [ReadField.qTarget,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← sum_mul,F.π_sum,one_mul]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the closed
finite collision lower bound with the actual phase intensity and any
fixed incidence-to-cell ratio.  No correlation input is used. -/
theorem phaseCollisionNormalizedLowerBound
    {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (I c mStar : ℕ) (m : S → Fin k → ℕ)
    (hgeo : Geometry F I c mStar m) (hJ : 0 < J)
    (eta : ℝ) (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6))
    (hmass : ∀ s i a, F.referenceHitMass s i a ≤ eta)
    (β σ χ r : ℝ) (hβ : 0 ≤ β) (hχ : 0 ≤ χ) (hr : 0 ≤ r)
    (hI : (I : ℝ)/J ≤ r) (hS : F.s2Star I mStar eta/J ≤ σ)
    (hK : (c : ℝ)*F.Kbar/J ≤ χ) :
    2*β*F.b - β^2 - σ - 2*χ - 4*Real.sqrt ((β+2)*r*χ) ≤ F.Ptwo/J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hII : (I : ℝ) ≤ r*J := (div_le_iff₀ hJr).mp hI
  have hKK : (c : ℝ)*F.Kbar ≤ χ*J := (div_le_iff₀ hJr).mp hK
  have hnum : (c : ℝ)*(β+2)*I*F.Kbar ≤ ((β+2)*r*χ)*(J : ℝ)^2 := by
    have h := mul_le_mul hKK hII (Nat.cast_nonneg I) (by positivity : 0 ≤ χ*(J : ℝ))
    have hh := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ β+2)
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hnum
  rw [Real.sqrt_mul (by positivity : 0 ≤ (β+2)*r*χ),
    Real.sqrt_sq (Nat.cast_nonneg J)] at hsqrt
  have hsqrt' : Real.sqrt ((c : ℝ)*(β+2)*I*F.Kbar)/J ≤ Real.sqrt ((β+2)*r*χ) :=
    (div_le_iff₀ hJr).mpr hsqrt
  have hraw := LambertDigits.Probability.Coupling.core_collision_contract F I c mStar m hgeo hJ eta heta hsmall hmass
    β (fun _ _ => β) (fun _ _ => ⟨hβ,le_rfl⟩) (β+2) (by linarith)
  have hnorm := div_le_div_of_nonneg_right hraw hJr.le
  have heq :
      (2*F.fTarget (fun _ _ => β) - F.qTarget (fun _ _ => β) -
        F.s2Star I mStar eta -
        2*((c : ℝ)*F.Kbar + 2*Real.sqrt ((c : ℝ)*(β+2)*I*F.Kbar)))/J =
      2*β*F.b - β^2 - F.s2Star I mStar eta/J -
        2*((c : ℝ)*F.Kbar/J) - 4*(Real.sqrt ((c : ℝ)*(β+2)*I*F.Kbar)/J) := by
    rw [phaseTargetSecondMoment]
    have hf := phaseTargetFirstMoment F β
    field_simp [hJr.ne'] at hf ⊢
    nlinarith
  rw [heq] at hnorm
  linarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseCollisionNormalizedLowerBound
