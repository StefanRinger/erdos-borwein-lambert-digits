import LambertDigits.Probability.Coupling.FiniteContracts

/-!
# The literal arithmetic antipinning inequality through the existing field bridge
-/

noncomputable section
open LambertDigits.Arithmetic.Model
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-antipin (Equation B.40), the actual finite conditional
square sum, divided by the original incidence count I. -/
theorem arithmeticFiniteAntipinning {S : Type} [Fintype S] {J k I degree m : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) {multiplicity : S → Fin k → ℕ}
    (G : LambertDigits.Arithmetic.Model.Geometry F I degree m multiplicity)
    (hI : 0 < I) {η m₁ : ℝ} (hη : 0 < η) (hsmall : η ≤ Real.exp (-6))
    (hq : ∀ s i a, F.referenceHitMass s i a ≤ η)
    (hm : (m : ℝ) ≤ m₁) :
    (LambertDigits.Probability.Coupling.toCore F).S2 / (I : ℝ) ≤
      Real.sqrt η + 3 * m₁ * F.Kbar / ((I : ℝ) * Real.log (1 / η)) := by
  have hIR : (0 : ℝ) < I := by exact_mod_cast hI
  have hlogη : Real.log η ≤ -6 := by simpa using Real.log_le_log hη hsmall
  have hlog : 0 < Real.log (1 / η) := by
    rw [one_div, Real.log_inv]
    linarith
  have hK0 : 0 ≤ F.Kbar := by
    rw [← LambertDigits.Probability.Coupling.to_core_Kbar]
    exact (LambertDigits.Probability.Coupling.toCore F).Kbar_nonneg
  have hs := (LambertDigits.Probability.Coupling.toCore F).antipinning
    (LambertDigits.Probability.Coupling.geometry_to_core G) hη hsmall hq
  rw [LambertDigits.Probability.Coupling.to_core_S2_star] at hs
  have hd := div_le_div_of_nonneg_right hs hIR.le
  have heq : F.s2Star I m η / (I : ℝ) =
      Real.sqrt η + 3 * (m : ℝ) * F.Kbar / ((I : ℝ) * Real.log (1 / η)) := by
    unfold LambertDigits.Arithmetic.Model.ReadField.s2Star
    field_simp
  rw [heq] at hd
  apply hd.trans
  gcongr

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.arithmeticFiniteAntipinning
