

import LambertDigits.Arithmetic.Model.Positions

noncomputable section
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:positions (Lemma A.4), total variation between the actual
two-stage source position and the actual uniform interval position. -/
theorem positionsTotalVariation {N : ℝ} {Q d D : ℕ} (hQ : 0 < Q)
    (hNQ : 2 * (Q : ℝ) ≤ N) (hd : 0 < d) (hdN : (d : ℝ) ≤ N) (hdD : d ≤ D) :
    LambertDigits.Arithmetic.Model.positionsTV N Q d ≤ 4 * ((Q : ℝ) + D) / N :=
  LambertDigits.Arithmetic.Model.positionsTV_le hQ hNQ hd hdN hdD

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.positionsTotalVariation
