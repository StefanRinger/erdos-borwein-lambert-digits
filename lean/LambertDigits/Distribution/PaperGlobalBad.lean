import LambertDigits.Foundations.Analytic.PaperGlobalBadUniform

/-! # The literal simultaneous Appendix bad-event bound
-/

noncomputable section
open Filter Real LambertDigits.Collision
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: eq:res-global-bad (Equation C.9), the common arithmetic bad
set for all integer shifts |b|≤H has mass at most 46 lambda^(-9),
uniformly on every original real scale sqrt(X)≤u≤X. -/
theorem paperGlobalBadMassUniform :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      LambertDigits.Foundations.Analytic.paperGlobalBadMass X u ≤ 46 * (lambda X) ^ (-9 : ℝ) :=
  LambertDigits.Foundations.Analytic.paperGlobalBadMassUniform

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.paperGlobalBadMassUniform
