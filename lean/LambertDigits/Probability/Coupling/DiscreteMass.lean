import LambertDigits.Arithmetic.Model.ModelData
import LambertDigits.Probability.BudgetCountableBasis

/-!
# Exact bridge between real discrete masses and probability measures

The summability requirements are established in both directions.
In particular, no divergent real `tsum` is identified with finite KL divergence.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory InformationTheory
open LambertDigits.Arithmetic.Model

namespace LambertDigits.Probability.Coupling

/-- The given real probability mass, without truncation. -/
def discretePMF {A : Type} (p : DiscreteDistribution A) : PMF A :=
  ⟨fun a => ENNReal.ofReal (p.mass a), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg p.nonneg p.sum.summable, p.sum.tsum_eq]
    simp)⟩

def discreteMeasure {A : Type} [MeasurableSpace A] (p : DiscreteDistribution A) :
    Measure A := (discretePMF p).toMeasure

instance discreteMeasure_probability {A : Type} [MeasurableSpace A]
    (p : DiscreteDistribution A) : IsProbabilityMeasure (discreteMeasure p) := by
  unfold discreteMeasure
  infer_instance

@[simp] theorem discrete_measure_atom {A : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A) (a : A) :
    discreteMeasure p {a} = ENNReal.ofReal (p.mass a) := by
  rw [discreteMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  rfl

@[simp] theorem discrete_measure_atom_real {A : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A) (a : A) :
    (discreteMeasure p).real {a} = p.mass a := by
  rw [measureReal_def, discrete_measure_atom, ENNReal.toReal_ofReal (p.nonneg a)]

/-- Atomic masses determine a finite measure on a countable space. -/
theorem measure_eq_of_atom_real {A : Type} [Countable A] [MeasurableSpace A]
    {μ ν : Measure A} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, μ.real {a} = ν.real {a}) : μ = ν := by
  apply Measure.ext_of_singleton
  intro a
  calc
    μ {a} = ENNReal.ofReal (μ.real {a}) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ {a})).symm
    _ = ENNReal.ofReal (ν.real {a}) := congrArg ENNReal.ofReal (h a)
    _ = ν {a} := ENNReal.ofReal_toReal (measure_ne_top ν {a})

/-- The real mass of a set as the series of its atomic masses. -/
theorem measure_real_apply_countable {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsFiniteMeasure μ] (T : Set A) :
    μ.real T = ∑' a, if a ∈ T then μ.real {a} else 0 := by
  rw [measureReal_def, ← μ.tsum_indicator_apply_singleton T ((Set.to_countable T).measurableSet),
    ENNReal.tsum_toReal_eq (fun a => by
      by_cases h : a ∈ T <;> simp [h, measure_ne_top])]
  apply tsum_congr
  intro a
  by_cases h : a ∈ T <;> simp [h, measureReal_def]

theorem discrete_measure_apply_real {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A) (T : Set A) :
    (discreteMeasure p).real T = ∑' a, if a ∈ T then p.mass a else 0 := by
  rw [measure_real_apply_countable]
  simp only [discrete_measure_atom_real]

/-- The pushforward measure has exactly the prescribed real fiber sum. -/
theorem discrete_measure_map_atom_real {A B : Type} [Countable A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (p : DiscreteDistribution A) (f : A → B) (b : B) :
    ((discreteMeasure p).map f).real {b} =
      ∑' a, if f a = b then p.mass a else 0 := by
  rw [map_measureReal_apply (measurable_of_countable f) (measurableSet_singleton b),
    discrete_measure_apply_real]
  rfl

@[simp] theorem product_measure_atom_real {k : ℕ}
    (q : Fin k → DiscreteDistribution ℕ) (x : Fin k → ℕ) :
    (Measure.pi (fun i => discreteMeasure (q i))).real {x} = productMass q x := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, discrete_measure_atom_real, productMass]

/-- Absolute continuity from the explicitly nonzero reference atoms. -/
theorem discrete_measure_absolutely_continuous {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (ν : Measure A) [IsFiniteMeasure ν]
    (hac : ∀ a, p.mass a ≠ 0 → ν.real {a} ≠ 0) : discreteMeasure p ≪ ν := by
  apply LambertDigits.Probability.absolute_continuous_of_atoms
  intro a ha hν
  have hp : p.mass a ≠ 0 := by
    intro hz
    apply ha
    simp [hz]
  exact hac a hp (by simp [measureReal_def, hν])

/-- On countable spaces, real integrability is equivalent to absolute
summability of the weighted atomic sum. -/
theorem integrable_iff_summable_atom_mul {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsFiniteMeasure μ] (f : A → ℝ) :
    Integrable f μ ↔ Summable (fun a => μ.real {a} * f a) := by
  have hh := integrable_sum_dirac_iff (f := f) (x := fun a : A => a)
    (c := fun a => μ {a}) (fun a => measure_ne_top μ {a})
  rw [Measure.sum_smul_dirac] at hh
  rw [hh]
  have hs := (summable_norm_iff (f := fun a => μ.real {a} * f a))
  simpa only [norm_mul, measureReal_def, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg] using hs

/-- The KL summand is the weighted log likelihood ratio, including the zero mass case. -/
theorem klSummand_eq_atom_mul_llr {A : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ ν : Measure A)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν) (a : A) :
    klSummand (fun a => μ.real {a}) (fun a => ν.real {a}) a =
      μ.real {a} * llr μ ν a := by
  by_cases hμ : μ.real {a} = 0
  · simp [klSummand, hμ]
  · have hμa : μ {a} ≠ 0 := by
      intro hz
      exact hμ (by simp [measureReal_def, hz])
    have hνa : ν {a} ≠ 0 := fun hz => hμa (hac hz)
    simp only [klSummand, hμ, if_false, LambertDigits.Probability.llr_atom μ ν hac a hνa]

/-- Summability of the real KL series is exactly the required integrability of the log likelihood ratio. -/
theorem kl_integrable_iff_summable {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (ν : Measure A) [IsProbabilityMeasure ν] (hac : discreteMeasure p ≪ ν) :
    Integrable (llr (discreteMeasure p) ν) (discreteMeasure p) ↔
      Summable (klSummand p.mass (fun a => ν.real {a})) := by
  rw [integrable_iff_summable_atom_mul]
  have heq : (fun a => (discreteMeasure p).real {a} * llr (discreteMeasure p) ν a) =
      klSummand p.mass (fun a => ν.real {a}) := by
    funext a
    simpa only [discrete_measure_atom_real] using
      (klSummand_eq_atom_mul_llr (discreteMeasure p) ν hac a).symm
  rw [heq]

/-- Finite measure KL divergence supplies the explicitly required summability. -/
theorem summable_kl_of_klDiv_ne_top {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (ν : Measure A) [IsProbabilityMeasure ν]
    (hfin : klDiv (discreteMeasure p) ν ≠ ⊤) :
    Summable (klSummand p.mass (fun a => ν.real {a})) := by
  have h := klDiv_ne_top_iff.mp hfin
  exact (kl_integrable_iff_summable p ν h.1).mp h.2

/-- The exact value of the real KL series when measure KL divergence is finite. -/
theorem kl_div_to_real_eq_discrete_kl {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (ν : Measure A) [IsProbabilityMeasure ν]
    (hfin : klDiv (discreteMeasure p) ν ≠ ⊤) :
    (klDiv (discreteMeasure p) ν).toReal =
      discreteKL p.mass (fun a => ν.real {a}) := by
  have h := klDiv_ne_top_iff.mp hfin
  rw [toReal_klDiv h.1 h.2, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_countable h.2]
  unfold discreteKL
  apply tsum_congr
  intro a
  simpa only [smul_eq_mul, discrete_measure_atom_real] using
    (klSummand_eq_atom_mul_llr (discreteMeasure p) ν h.1 a).symm

/-- Summability and absolute continuity give finite measure KL divergence. -/
theorem kl_div_discrete_measure_ne_top {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (ν : Measure A) [IsProbabilityMeasure ν] (hac : discreteMeasure p ≪ ν)
    (hs : Summable (klSummand p.mass (fun a => ν.real {a}))) :
    klDiv (discreteMeasure p) ν ≠ ⊤ :=
  klDiv_ne_top hac ((kl_integrable_iff_summable p ν hac).mpr hs)

/-- The two notions of KL divergence agree under the explicit hypotheses. -/
theorem kl_div_discrete_measure {A : Type} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (ν : Measure A) [IsProbabilityMeasure ν] (hac : discreteMeasure p ≪ ν)
    (hs : Summable (klSummand p.mass (fun a => ν.real {a}))) :
    klDiv (discreteMeasure p) ν =
      ENNReal.ofReal (discreteKL p.mass (fun a => ν.real {a})) := by
  have hf := kl_div_discrete_measure_ne_top p ν hac hs
  rw [← kl_div_to_real_eq_discrete_kl p ν hf, ENNReal.ofReal_toReal hf]

/-- Finite remainder entropies are exactly summable Shannon series. -/
theorem finite_entropy_discrete_measure_iff {A : Type} [Countable A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : DiscreteDistribution A) :
    LambertDigits.Probability.finiteEntropy (discreteMeasure p) ↔
      Summable (fun a => -p.mass a * Real.log (p.mass a)) := by
  rw [LambertDigits.Probability.finite_entropy_iff_summable]
  simp only [discrete_measure_atom_real, mul_neg, neg_mul]

theorem measure_entropy_discrete_measure {A : Type} [Countable A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : DiscreteDistribution A)
    (hs : Summable (fun a => -p.mass a * Real.log (p.mass a))) :
    LambertDigits.Probability.entropyMass (discreteMeasure p) = discreteEntropy p := by
  rw [LambertDigits.Probability.entropy_mass_eq_tsum _ ((finite_entropy_discrete_measure_iff p).mpr hs)]
  simp only [discrete_measure_atom_real, discreteEntropy, mul_neg, neg_mul]

#print axioms kl_div_discrete_measure
#print axioms summable_kl_of_klDiv_ne_top
#print axioms kl_div_to_real_eq_discrete_kl
#print axioms measure_entropy_discrete_measure

end LambertDigits.Probability.Coupling
