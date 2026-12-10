import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropyCountable
import LambertDigits.Probability.BudgetCountableBasis
/-! # E1 as a theorem about an actual integer-valued probability law

The general countable bound is connected to the existing measure-theoretic
Shannon entropy from LambertDigits.Probability. The factor `log 2` remains explicitly visible
in this formulation as well.
-/

noncomputable section
open MeasureTheory Real
open scoped BigOperators

namespace LambertDigits.Foundations.Entropy

/-- An integrable nonnegative observable on ℤ has the expected
summable discrete moment series. -/
theorem summable_measureReal_mul_of_integrable (μ : Measure ℤ) [IsFiniteMeasure μ]
    (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf : Integrable f μ) :
    Summable (fun z : ℤ => μ.real {z} * f z) := by
  have hh := integrable_sum_dirac_iff (f := f) (x := fun z : ℤ => z)
    (c := fun z => μ {z}) (fun z => measure_ne_top μ {z})
  rw [Measure.sum_smul_dirac] at hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _), measureReal_def] using hh.mp hf

/-- The real atom masses of a probability measure on ℤ sum to one. -/
theorem hasSum_measureReal_singletons (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    HasSum (fun z : ℤ => μ.real {z}) 1 := by
  have hs : Summable (fun z : ℤ => μ.real {z}) := by
    simpa only [mul_one] using summable_measureReal_mul_of_integrable μ
      (fun _ => (1 : ℝ)) (fun _ => by norm_num) (integrable_const (1 : ℝ))
  have hv : (∑' z : ℤ, μ.real {z}) = 1 := by
    have hh := (integral_countable (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℤ => (1 : ℝ)) μ)).symm
    simpa [integral_const, measureReal_def, smul_eq_mul] using hh
  simpa only [hv] using hs.hasSum

/-- Lemma(E1) in its full measure-theoretic law formulation.
In particular, `LambertDigits.Probability.finiteEntropy μ` is proved, not assumed.
-/
theorem entropy_E1_measure (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (c : ℤ) {m : ℝ} (hint : Integrable (fun z : ℤ => |(z : ℝ) - (c : ℝ)|) μ)
    (hmean : (∫ z : ℤ, |(z : ℝ) - (c : ℝ)| ∂μ) ≤ m) :
    LambertDigits.Probability.finiteEntropy μ ∧
      LambertDigits.Probability.entropyMass μ / log 2 ≤ logb 2 (1 + m) + 3 := by
  have hs := summable_measureReal_mul_of_integrable μ
    (fun z : ℤ => |(z : ℝ) - (c : ℝ)|) (fun _ => abs_nonneg _) hint
  have hm : (∑' z : ℤ, μ.real {z} * |(z : ℝ) - (c : ℝ)|) ≤ m := by
    simpa only [integral_countable hint, smul_eq_mul] using hmean
  obtain ⟨hent, hbound⟩ := entropy_E1_countable (fun z : ℤ => μ.real {z})
    (fun _ => measureReal_nonneg) (hasSum_measureReal_singletons μ) c hs hm
  have hfinite : LambertDigits.Probability.finiteEntropy μ :=
    (LambertDigits.Probability.finite_entropy_iff_summable μ).mpr (by
      simpa only [negMulLog, neg_mul, mul_neg] using hent)
  refine ⟨hfinite, ?_⟩
  rw [LambertDigits.Probability.entropy_mass_eq_tsum μ hfinite]
  simpa only [negMulLog, neg_mul, mul_neg] using hbound

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_E1_measure
#print axioms LambertDigits.Foundations.Entropy.entropy_E1_measure
