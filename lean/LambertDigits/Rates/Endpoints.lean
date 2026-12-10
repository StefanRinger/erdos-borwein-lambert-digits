import LambertDigits.Rates.ScalarCoverage
import LambertDigits.Rates.ArithmeticRemainderRate
import LambertDigits.Rates.ArithmeticMeanClosure
import LambertDigits.Rates.MeanRate
import LambertDigits.Resonance.Natural.BakerFiniteType

/-! # Optimized scalar word discrepancy

Every arithmetic source hypothesis of the asymptotic bounds is discharged.
The separate algorithmic threshold assertion is not part of these statements.
-/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

/-- The actual mean entropy has the optimized budget for every fixed
finite-type logarithmic ratio. -/
theorem mean_digit_entropy_rate_of_finiteType (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (κ c₀ : ℝ) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B))
        B (ell d Y) (D d Y) Y ≤ C * budgetWeight (nu d Y) := by
  let K := rateBottomConstant a B
  have hK : 0 < K := rateBottomConstant_pos a B
  obtain ⟨Cc,hCc,hcov⟩ := optimizedData_coverage_rate d hB hK (by linarith : 0 < κ)
    (rateBottomConstant_large d hB)
  obtain ⟨Cr,hCr,hrest⟩ := selectedData_remainder_rate d hB
    (atomTheta d κ (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
    (logRatio a B) (vbar d) (L0 d K) (atomK d K κ) (reserveThreshold d (logRatio a B))
  obtain ⟨C,hC,hbudget⟩ := entropyBudget_le_budget_of_bounds d hB K κ hCc.le hCr.le hcov hrest
  have hmean := selectedData_mean_entropy_le_budget d hB hK κ c₀ hκ hc₀ htype
  refine ⟨C,hC,?_⟩
  filter_upwards [hmean,hbudget] with Y hm hb
  exact hm.trans hb

/-- Optimized individual-word conclusion:
all real dyadic scales and all ordinary prefixes, uniformly in word length. -/
theorem uniform_digit_word_rate_of_finiteType (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (htype : HasFiniteType (logRatio a B)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B)) r Y w -
            1 / (B : ℝ)^r| ≤ C * wordRate (activeNu d Y)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B)) r N w -
            1 / (B : ℝ)^r| ≤ C * wordRate (prefixNu d.P₀ N) + 5 / sqrt N) := by
  obtain ⟨κ,c₀,hκ,hc₀,ht⟩ := htype
  obtain ⟨C,hC,hm⟩ := mean_digit_entropy_rate_of_finiteType d hB κ c₀ hκ hc₀ ht
  apply real_and_prefix_word_rate_of_mean_budget d _ hB
    (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt (by omega : 0 < B) _ n) hC.le hm
  filter_upwards [inverse_ell_le_budget_eventually d,wordBoundary_le_budget_eventually d]
    with Y h1 h2
  exact ⟨h1,h2⟩

/-- No finite-type premise remains: the existing complete Baker proof
supplies the needed constants. -/
theorem uniform_digit_word_rate (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (hind : MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B)) r Y w -
            1 / (B : ℝ)^r| ≤ C * wordRate (activeNu d Y)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) →
          |prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (integerCoefficientSeries d.coeff B)) r N w -
            1 / (B : ℝ)^r| ≤ C * wordRate (prefixNu d.P₀ N) + 5 / sqrt N) :=
  uniform_digit_word_rate_of_finiteType d hB
    (LambertDigits.Resonance.Natural.finiteType_of_independent d.two_le_a hB hind)

/-- Positive-index coefficient equality preserves the actual canonical digits. -/
theorem integerSeries_eq_of_coeff (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (B : ℕ) {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B g = integerCoefficientSeries d.coeff B := by
  have he : LambertDigits.Resonance.ZeroBlocks.seriesValue B g = integerCoefficientSeries g B := by
    simpa only [LambertDigits.Resonance.ZeroBlocks.seriesValue, integerCoefficientSeries] using
      (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (g n : ℝ) / (B : ℝ)^n))
  rw [he]
  unfold integerCoefficientSeries
  apply tsum_congr
  intro n
  rw [hg (n+1) (by omega)]

#print axioms mean_digit_entropy_rate_of_finiteType
#print axioms uniform_digit_word_rate
#print axioms integerSeries_eq_of_coeff
end LambertDigits.Rates.Arithmetic
