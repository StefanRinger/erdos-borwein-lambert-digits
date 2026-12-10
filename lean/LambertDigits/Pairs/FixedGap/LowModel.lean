import LambertDigits.Pairs.FixedGap.RecordedIndicator
import LambertDigits.Pairs.FixedGap.KernelExpectation
import LambertDigits.Pairs.FixedGap.ModelParameters
import LambertDigits.Pairs.FixedGap.PairModelTest

/-! # The recorded periodic test under the actual Poisson coupling -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the full normalized
Poisson pair preserves every uniform test bound. -/
theorem poissonDifferenceExpectationBound {μ : ℝ} (hμ : 0 ≤ μ)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    ‖poissonDifferenceExpectation μ F‖ ≤ M := by
  have hs : HasSum (fun nm => poissonPairMass μ nm * M) M := by
    simpa only [one_mul] using (poissonPairMassHasSum hμ).mul_right M
  apply tsum_of_norm_bounded hs
  intro nm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (poissonPairMassNonnegative hμ nm)]
  exact mul_le_mul_of_nonneg_left (hF _) (poissonPairMassNonnegative hμ nm)

/-- Paper: lem:sg-progressions (Lemma C.2), the normalized
recorded model has exactly D(s,W) as its main coefficient. -/
theorem recordedModelCoefficient {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} (hu : 0 < u)
    (b : ℕ) (m s : ℤ) {W : ℕ} (hW : 0 < W) :
    (((W : ℝ) / u : ℝ) : ℂ) *
      (((u / modelPeriod u : ℝ) : ℂ) *
        ∑ a ∈ progressionSubclasses (modelPeriod u) W (naturalResidue W s),
          recordedIndicator d u b m a.val) = (classFactor d b m s W u : ℂ) := by
  rw [← recordedClassMass d u b m s hW]
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hQ : (modelPeriod u : ℂ) ≠ 0 := by exact_mod_cast (modelPeriod_pos u).ne'
  push_cast
  field_simp

/-- Paper: lem:sg-progressions (Lemma C.2), the actual bounded
recorded kernel test is compared with the full Poisson law and exact D. -/
theorem recordedKernelModelTest {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u L M : ℝ} (hu : 0 < u)
    (b : ℕ) (m s : ℤ) {W : ℕ} (hW : 0 < W) (hWQ : W ∣ modelPeriod u)
    (C : ∀ a : Fin (modelPeriod u),
      TwoShiftsPairCoupling u (LambertDigits.Correlation.Interface.lam u) (modelPeriod u)
        (modelPrimes u) (b : ℤ) a)
    (hK : ∀ x : ℝ, ‖kernel L x‖ ≤ M) :
    ‖(((W : ℝ) / u : ℝ) : ℂ) *
        (∑ n ∈ initialClass u W (naturalResidue W s),
          recordedIndicator d u b m n * kernel L (pairDifference (modelPrimes u) (b : ℤ) n)) -
      (classFactor d b m s W u : ℂ) *
        poissonDifferenceExpectation (modelMean u) (fun j => kernel L j)‖ ≤
      (1 + (W : ℝ) / u) * (8 * M / LambertDigits.Correlation.Interface.lam u ^ 4) + (modelPeriod u : ℝ) / u * M := by
  let B := poissonDifferenceExpectation (modelMean u) (fun j => kernel L j)
  have htest := progressionPoissonDifferenceTestWithRounding hu (modelPeriod_pos u)
    hW hWQ C (naturalResidue W s) (recordedIndicator d u b m)
    (recordedIndicatorNorm d u b m) (recordedIndicatorPeriodic d u b m)
    (fun j => kernel L j) (fun j => hK j)
  have hB : ‖B‖ ≤ M :=
    poissonDifferenceExpectationBound (modelMeanNonnegative u) _ (fun j => hK j)
  have hid :
      (((W : ℝ) / u : ℝ) : ℂ) *
          ((∑ n ∈ initialClass u W (naturalResidue W s),
              recordedIndicator d u b m n * kernel L
                (pairDifference (modelPrimes u) (b : ℤ) n)) -
            (((u / modelPeriod u : ℝ) : ℂ) *
              ∑ a ∈ progressionSubclasses (modelPeriod u) W (naturalResidue W s),
                recordedIndicator d u b m a.val) * B) =
        (((W : ℝ) / u : ℝ) : ℂ) *
          (∑ n ∈ initialClass u W (naturalResidue W s),
            recordedIndicator d u b m n * kernel L
              (pairDifference (modelPrimes u) (b : ℤ) n)) -
          (classFactor d b m s W u : ℂ) * B := by
    rw [mul_sub, ← mul_assoc, recordedModelCoefficient d hu b m s hW]
  rw [← hid, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (W : ℝ) / u)]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  apply htest.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left hB
    (show 0 ≤ (modelPeriod u : ℝ) / u by positivity)

/-- Paper: lem:sg-progressions (Lemma C.2), replacing the Poisson
kernel expectation by p₀ costs at most its genuine local-law error. -/
theorem recordedKernelMainTerm {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u L M ε : ℝ} (hu : 0 < u)
    (b : ℕ) (m s : ℤ) {W : ℕ} (hW : 0 < W) (hWQ : W ∣ modelPeriod u)
    (C : ∀ a : Fin (modelPeriod u),
      TwoShiftsPairCoupling u (LambertDigits.Correlation.Interface.lam u) (modelPeriod u)
        (modelPrimes u) (b : ℤ) a)
    (hK : ∀ x : ℝ, ‖kernel L x‖ ≤ M)
    (hmain : ‖poissonDifferenceExpectation (modelMean u) (fun j => kernel L j) -
      (centralMass u : ℂ)‖ ≤ ε) :
    ‖(((W : ℝ) / u : ℝ) : ℂ) *
        (∑ n ∈ initialClass u W (naturalResidue W s),
          recordedIndicator d u b m n * kernel L (pairDifference (modelPrimes u) (b : ℤ) n)) -
      (centralMass u * classFactor d b m s W u : ℝ)‖ ≤
      (1 + (W : ℝ) / u) * (8 * M / LambertDigits.Correlation.Interface.lam u ^ 4) +
        (modelPeriod u : ℝ) / u * M + ε := by
  let B := poissonDifferenceExpectation (modelMean u) (fun j => kernel L j)
  let D := classFactor d b m s W u
  have hD := classFactorBounds d b m s u hW hWQ
  have htest := recordedKernelModelTest d hu b m s hW hWQ C hK
  have hmain' : ‖(D : ℂ) * (B - centralMass u)‖ ≤ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD.1]
    exact ((mul_le_mul_of_nonneg_right hD.2 (norm_nonneg _)).trans_eq (one_mul _)).trans hmain
  have he (z : ℂ) : z - (centralMass u * D : ℝ) =
      (z - (D : ℂ) * B) + (D : ℂ) * (B - centralMass u) := by push_cast; ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add htest hmain')

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedKernelMainTerm
