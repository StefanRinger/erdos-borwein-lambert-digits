import LambertDigits.Rates.ArithmeticEntropy
import LambertDigits.Rates.AtomClosure

/-! Complete arithmetic mean-entropy closure before scalar rate absorption. -/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

/-- The selected source keeps the literal common-tail event pointwise. -/
theorem selectedData_tail_good (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) (angle : ℝ) (center : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) (Y s n : ℕ)
    (hgood : ¬(selectedData d B theta angle center bottom gap reserve).tailEvent Y s n)
    (r : (selectedData d B theta angle center bottom gap reserve).Dilation Y) :
    |signedSeriesFarTail d.coeff B (ceilIndex r n)
      ((selectedData d B theta angle center bottom gap reserve).J Y)| <
      1 / (B : ℝ) ^ ((selectedData d B theta angle center bottom gap reserve).L Y) :=
  tailEvent_good d B Y n hgood r

/-- All five arithmetic ingredients give the actual
mean digit-entropy bound. The only displayed number-theoretic parameters
are the finite-type constants of the independent logarithmic ratio. -/
theorem selectedData_mean_entropy_le_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) {K : ℝ} (hK : 0 < K)
    (κ c₀ : ℝ) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|) :
    let theta := atomTheta d κ
      (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B)))
    let C := selectedData d B theta (logRatio a B) (vbar d) (L0 d K)
      (atomK d K κ) (reserveThreshold d (logRatio a B))
    ∀ᶠ Y in atTop,
      meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B))
        B (ell d Y) (D d Y) Y ≤ entropyBudget C B Y := by
  dsimp only
  apply mean_entropy_le_budget _ hB (selectedData_parameters _ _ _ _ _ _ _ _)
    (selectedData_coefficient_identity _ _ _ _ _ _ _ _)
    (localAtoms_selectedData d hB hK κ c₀ hκ hc₀ htype)
  exact Eventually.of_forall (fun Y s hs n hn hgood r => selectedData_tail_good _ _ _ _ _ _ _ _ Y s n hgood r)

end LambertDigits.Rates.Arithmetic

#print axioms LambertDigits.Rates.Arithmetic.selectedData_mean_entropy_le_budget
