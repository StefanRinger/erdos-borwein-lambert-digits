import LambertDigits.NumberFields.Binary.Law.SignedModelLimit
import LambertDigits.NumberFields.Binary.Law.CaseIISignedLink

/-! # The complete signed low-frequency estimate

Case II. The actual arithmetic signed source reaches
its growing exact record, then a fixed signed record, whose mean is zero.
No model, correlation, phase, or character assumption remains beyond the
explicit arithmetic character identity proved for the field in Case II.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law
set_option backward.isDefEq.respectTransparency false

/-- The actual signed rational kernel tends to zero, before restricting the mark. -/
theorem originalSignedKernelZeroUniform {c : ℕ} (d : PartiallyActiveData c 1)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hnon : χ ≠ 1) (P₀ : ℕ)
    (hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P₀)
    (hχ : ∀ p : ℕ, p.Prime → P₀ < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1)
    (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖Doubled.originalRationalKernelSum d 1 0 X u (Icc 1 (H X))
        (complexPairTest (d.signedMarkedTest T))‖ ≤ ε := by
  letI : NeZero q := ⟨hq.ne'⟩
  filter_upwards [originalSignedDynamicModelUniform d hq χ P₀ hχ T hT (ε / 2) (by linarith),
    signedDynamicModelZeroUniform d χ hnon P₀ hS₀ hχ T hT (ε / 2) (by linarith)]
    with X htransfer hmodel
  intro u hu
  have heq : Doubled.rationalModelKernelSum d 1 0 X u (Icc 1 (H X))
      (complexPairTest (d.signedPeriodicMark q (P X) (2 * P X) χ T)) =
      complexLabelModelSum d (d.signedPeriodicMark q (P X) (2 * P X) χ T)
        (d.middleMean X u) (Doubled.doubleWidth X) u (Icc 1 (H X)) := by
    simp only [Doubled.rationalModelKernelSum, complexLabelModelSum,
      Nat.cast_one, one_mul, Int.cast_zero, add_zero, div_one]
    rfl
  have hfirst := htransfer u hu
  rw [heq] at hfirst
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add hfirst (hmodel u hu)).trans (by linarith))

/-- Case II: the literal signed low arc vanishes.
-/
theorem caseIISignedLowUniform {c t : ℕ} (d : PartiallyActiveData c t) (ht : t = 1)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hnon : χ ≠ 1) (P₀ : ℕ)
    (hS₀ : ∀ p ∈ d.factors.S₀, p ≤ P₀)
    (hχ : ∀ p : ℕ, p.Prime → P₀ < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1)
    (R γ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖caseIISignedLowContribution d R γ X u‖ ≤ ε := by
  cases ht
  filter_upwards [originalSignedKernelZeroUniform d hq χ hnon P₀ hS₀ hχ
    (caseIIOriginalMark c R γ) (caseIIOriginalMark_norm c R γ) ε hε] with X hX
  intro u hu
  rw [caseIISignedLow_eq_rationalKernelSum d rfl]
  exact hX u hu

#print axioms originalSignedKernelZeroUniform
#print axioms caseIISignedLowUniform
end LambertDigits.NumberFields.Binary.Law
