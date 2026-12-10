import LambertDigits.Digits.Laws.CompoundPoisson
import Mathlib.Probability.Independence.Integration

/-!
# Characteristic function of the actual compound-Poisson column law

The Poisson count and the independent jumps are the random variables used in
`CompoundPoisson`.  The formula holds at every real frequency.  Its proof uses
finite independence and the complex exponential series, with no new assumptions.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal

namespace LambertDigits.Digits.Laws
noncomputable section

theorem integral_poissonOne_complex_pow (z : ℂ) :
    (∫ n : ℕ, z ^ n ∂poissonOne) = Complex.exp (z - 1) := by
  rw [poissonOne, integral_poissonMeasure]
  simp only [NNReal.coe_one, one_pow, mul_one, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_natCast]
  calc
    (∑' n : ℕ, ((Real.exp (-1) : ℝ) : ℂ) / (n.factorial : ℂ) * z ^ n) =
        ((Real.exp (-1) : ℝ) : ℂ) * ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      ring
    _ = ((Real.exp (-1) : ℝ) : ℂ) * Complex.exp z := by
      rw [(NormedSpace.expSeries_div_hasSum_exp z).tsum_eq, Complex.exp_eq_exp_ℂ]
    _ = Complex.exp (z - 1) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

theorem integrable_phaseChar_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) :
    Integrable (fun a => phaseChar (f a)) μ :=
  Integrable.of_bound (continuous_phaseChar.measurable.comp hf).aestronglyMeasurable 1
    (Eventually.of_forall (fun a => (norm_phaseChar (f a)).le))

theorem integral_phaseChar_compound_given_count (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) (t : ℝ) :
    (∫ ω : BinarySample, phaseChar (t * (compoundPoissonValue (n, ω) : ℝ)) ∂columnProduct ν) =
      (∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂ν) ^ n := by
  have hX : iIndepFun (fun i : Fin n => fun ω : BinarySample => ω i) (columnProduct ν) :=
    iIndepFun.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective
      (iIndepFun_infinitePi (fun _ : ℕ => measurable_id))
  calc
    _ = ∫ ω : BinarySample, ∏ i : Fin n, phaseChar (t * (ω i : ℝ)) ∂columnProduct ν := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      simp only [compoundPoissonValue, Nat.cast_sum, mul_sum, phaseChar_sum]
      exact (Fin.prod_univ_eq_prod_range (fun i => phaseChar (t * (ω i : ℝ))) n).symm
    _ = ∏ i : Fin n, ∫ ω : BinarySample, phaseChar (t * (ω i : ℝ)) ∂columnProduct ν :=
      hX.integral_fun_prod_comp (f := fun (_ : Fin n) (u : ℕ) => phaseChar (t * (u : ℝ)))
        (fun i => (measurable_pi_apply (i : ℕ)).aemeasurable)
        (fun _ => Measurable.of_discrete.aestronglyMeasurable)
    _ = _ := by
      have hcoord : ∀ i : Fin n,
          (∫ ω : BinarySample, phaseChar (t * (ω i : ℝ)) ∂columnProduct ν) =
            ∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂ν := by
        intro i
        exact (hasLaw_column ν i).integral_comp
          (f := fun u : ℕ => phaseChar (t * (u : ℝ))) Measurable.of_discrete.aestronglyMeasurable
      simp_rw [hcoord]
      simp

theorem compoundPoissonLaw_characteristic (ν : Measure ℕ) [IsProbabilityMeasure ν] (t : ℝ) :
    (∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂compoundPoissonLaw ν) =
      Complex.exp ((∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂ν) - 1) := by
  rw [compoundPoissonLaw,
    integral_map measurable_compoundPoissonValue.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  unfold compoundSampleMeasure
  rw [integral_prod _ (integrable_phaseChar_comp _ _ (by fun_prop))]
  simp_rw [integral_phaseChar_compound_given_count]
  exact integral_poissonOne_complex_pow _
theorem summable_integerMarkDensity_characteristic (π : MarkDensity) (hπ : marksDensities π)
    (t : ℝ) :
    Summable (fun u : ℕ => (integerMarkDensity π hπ u : ℂ) * phaseChar (t * (u : ℝ))) := by
  apply (summable_integerMarkDensity π hπ).of_norm_bounded
  intro u
  rw [norm_mul, norm_phaseChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integerMarkDensity_nonneg π hπ u)]

theorem integerMarkLaw_characteristic (π : MarkDensity) (hπ : marksDensities π) (t : ℝ) :
    (∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂integerMarkLaw π hπ) =
      ∑' u : ℕ, (integerMarkDensity π hπ u : ℂ) * phaseChar (t * (u : ℝ)) := by
  rw [integerMarkLaw, integral_sum_dirac (by simp)]
  simp_rw [ENNReal.toReal_ofReal (integerMarkDensity_nonneg π hπ _), Complex.real_smul]

theorem hasSum_integerMarkDensity_characteristic_sub_one (π : MarkDensity)
    (hπ : marksDensities π) (t : ℝ) :
    HasSum (fun u : ℕ => (integerMarkDensity π hπ u : ℂ) * (phaseChar (t * (u : ℝ)) - 1))
      ((∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂integerMarkLaw π hπ) - 1) := by
  have hp : HasSum (fun u : ℕ => (integerMarkDensity π hπ u : ℂ)) 1 := by
    simpa only [integerMarkDensity_tsum_eq_one, Complex.ofReal_one] using
      Complex.hasSum_ofReal.mpr (summable_integerMarkDensity π hπ).hasSum
  have hc : HasSum (fun u : ℕ => (integerMarkDensity π hπ u : ℂ) * phaseChar (t * (u : ℝ)))
      (∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂integerMarkLaw π hπ) := by
    rw [integerMarkLaw_characteristic]
    exact (summable_integerMarkDensity_characteristic π hπ t).hasSum
  simpa only [mul_sub, mul_one] using hc.sub hp

/-- The exact compound-Poisson characteristic function, for every real frequency. -/
theorem tauColumnLaw_characteristic (π : MarkDensity) (hπ : marksDensities π) (t : ℝ) :
    (∫ u : ℕ, phaseChar (t * (u : ℝ)) ∂tauColumnLaw π hπ) =
      Complex.exp (∑' u : ℕ, (integerMarkDensity π hπ u : ℂ) *
        (phaseChar (t * (u : ℝ)) - 1)) := by
  rw [tauColumnLaw, compoundPoissonLaw_characteristic,
    (hasSum_integerMarkDensity_characteristic_sub_one π hπ t).tsum_eq]

end
end LambertDigits.Digits.Laws
