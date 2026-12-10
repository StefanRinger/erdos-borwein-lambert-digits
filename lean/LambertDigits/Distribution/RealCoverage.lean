import LambertDigits.Foundations.Analytic.RealActiveCoverage
import LambertDigits.Foundations.Analytic.RealCellProtocolHeights

/-! Literal real-source coverage from Lemma.  The scalar form also
allows any positive angle, since this counting statement does not consume
the finite-type hypothesis used by the separate mantissa estimate.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Topology
namespace LambertDigits.Distribution

/-- Paper: lem:coverage (Lemma F.18).
-/
alias realActiveCoverageUnderEveryCoupling :=
  LambertDigits.Foundations.Analytic.realActiveCoverageUnderEveryCoupling

/-- Paper: lem:coverage (Lemma F.18), positivity of the literal angle
alpha_0 = log(beta)/log(a).
-/
theorem coverageAnglePositive {a : ℕ} (data : MStarDataDiv a)
    {β : ℝ} (hβ : 1 < β) : 0 < log β / log (a : ℝ) := by
  have ha : (1 : ℝ) < a := by
    exact_mod_cast (show 1 < a by have := data.two_le_a; omega)
  exact div_pos (log_pos hβ) (log_pos ha)

/-- Paper: lem:coverage (Lemma F.18), the common read length has exactly
its displayed paper normalization, before rounding.
-/
theorem coverageReadLengthEq (scale : ℝ → ℝ) (B η0 Y : ℝ) :
    LambertDigits.Foundations.Analytic.RealCoverage.readLength scale (4 / (η0 * log B)) Y =
      ⌊scale Y ^ 2⌋₊ + ⌈4 * scale Y / (η0 * log B)⌉₊ := by
  unfold LambertDigits.Foundations.Analytic.RealCoverage.readLength LambertDigits.Foundations.Analytic.RealCoverage.wordLength
  congr 2
  ring

/-- Paper: lem:coverage (Lemma F.18). The literal angle is log(beta)/log(a), the search length is
floor(lambda^2)+ceil(4*lambda/(eta_0*log(B))), and kappa is at least two. The real N, genuine Ecap field, complete Poisson field, actual protocol,
all couplings and the unnormalized M*ell*alpha_0 remain in the conclusion. Only eta_0 > 0 and B > 1 are needed for this counting statement.
-/
theorem realPaperCoverage {a : ℕ} (data : MStarDataDiv a)
    {B β η0 κ : ℝ} (hB : 1 < B) (hβ : 1 < β)
    (hη0 : 0 < η0) (hκ : 2 ≤ κ) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop,
        LambertDigits.Foundations.Analytic.RealActiveCoverageAt data (coverageAnglePositive data hβ)
          κ (4 / (η0 * log B)) (ε Y) Y := by
  exact LambertDigits.Foundations.Analytic.realActiveCoverageUnderEveryCoupling data
    (coverageAnglePositive data hβ) (by linarith)
    (le_of_lt (div_pos (by norm_num) (mul_pos hη0 (log_pos hB))))

end LambertDigits.Distribution
