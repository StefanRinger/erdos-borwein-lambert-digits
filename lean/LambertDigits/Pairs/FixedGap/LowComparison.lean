import LambertDigits.Pairs.FixedGap.LowFinite
import LambertDigits.Pairs.FixedGap.GridExpectation

/-! # Normalized low-frequency exchange and dependent-shift comparison -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the good-event
replacement after the exact W/u normalization. -/
theorem normalizedLowExchange {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    {u : ℝ} (hu : 0 < u) (b : ℕ) (m : ℤ) (W s : ℕ)
    (hS : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u)
    {L M : ℝ} (hM : 0 ≤ M) (hK : ∀ x : ℝ, ‖kernel L x‖ ≤ M) :
    ‖(((W : ℝ) / u : ℝ) : ℂ) * (∑ n ∈ initialClass u W s, trueLowPart d b m L n) -
      (((W : ℝ) / u : ℝ) : ℂ) *
        (∑ n ∈ initialClass u W s, recordedLowPart d u b m L n)‖ ≤
      (2 * M) * ((W : ℝ) / u * ((badSource u W s b).card : ℝ)) := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (W : ℝ) / u)]
  calc
    _ ≤ (W : ℝ) / u * (2 * M * ((badSource u W s b).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (lowArithmeticExchange d hu.le b m W s hS horder hM hK)
        (by positivity)
    _ = _ := by ring

/-- Paper: lem:sg-progressions (Lemma C.2), the dependent
recorded shift has the p₀-weighted arithmetic envelope bound, uniformly in W. -/
theorem recordedKernelShiftBound :
    ∃ R : ℝ, 0 < R ∧
      ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u L w : ℝ},
      0 < u → 0 < L → 0 ≤ w → w ≤ L →
      ∀ (b : ℕ) (m : ℤ) {W : ℕ}, 0 < W → W ∣ modelPeriod u → ∀ s : ℕ,
      (∀ a : Fin (modelPeriod u),
        TwoShiftsPairCoupling u (LambertDigits.Correlation.Interface.lam u) (modelPeriod u)
          (modelPrimes u) (b : ℤ) a) →
      (∀ n, |recordedShift d u b m n| ≤ w) →
      ‖(((W : ℝ) / u : ℝ) : ℂ) *
          (∑ n ∈ initialClass u W s, recordedLowPart d u b m L n) -
        (((W : ℝ) / u : ℝ) : ℂ) *
          (∑ n ∈ initialClass u W s, recordedIndicator d u b m n *
            kernel L (pairDifference (modelPrimes u) (b : ℤ) n))‖ ≤
        (R * w / L ^ 2) * (1 + (W : ℝ) / u) *
          (centralMass u * (1 + 2 * L) + 8 / LambertDigits.Correlation.Interface.lam u ^ 4) := by
  obtain ⟨R, hR, hshift⟩ := kernelShiftSumBound
  refine ⟨R, hR, ?_⟩
  intro c t d u L w hu hL hw hwL b m W hW hWQ s C hδ
  have hpoint := hshift (initialClass u W s) L w hL hw hwL
    (recordedIndicator d u b m)
    (fun n => (pairDifference (modelPrimes u) (b : ℤ) n : ℝ))
    (recordedShift d u b m) (recordedIndicatorNorm d u b m) hδ
  have hgrid := progressionGridEnvelope hu hL (modelPeriod_pos u) hW hWQ C s
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (W : ℝ) / u)]
  calc
    _ ≤ (W : ℝ) / u * ((R * w / L ^ 2) *
        ∑ n ∈ initialClass u W s, gridProfile L
          (pairDifference (modelPrimes u) (b : ℤ) n)) :=
      mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ = (R * w / L ^ 2) * ((W : ℝ) / u *
        ∑ n ∈ initialClass u W s, gridProfile L
          (pairDifference (modelPrimes u) (b : ℤ) n)) := by ring
    _ ≤ (R * w / L ^ 2) * ((1 + (W : ℝ) / u) *
        (centralMass u * (1 + 2 * L) + 8 / LambertDigits.Correlation.Interface.lam u ^ 4)) :=
      mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ = _ := by ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedKernelShiftBound
