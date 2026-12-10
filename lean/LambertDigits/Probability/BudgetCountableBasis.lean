import LambertDigits.Probability.MassBridge
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Entropy of countable discrete probability laws

Finite entropy means exactly summability of the nonnegative Shannon
summands. A merely total real `tsum` does not replace this assumption.
The identity with the finite core is established.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open Finset MeasureTheory

namespace LambertDigits.Probability

/-- The information value of an atom, with the usual irrelevant zero
value on atoms of mass zero. -/
def informationMass {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : α) : ℝ :=
  -Real.log (μ.real {a})

/-- Real Shannon entropy, always used together with the finite-entropy
condition in countable statements. -/
def entropyMass {α : Type*} [MeasurableSpace α] (μ : Measure α) : ℝ :=
  ∫ a, informationMass μ a ∂μ

/-- Finiteness of discrete Shannon entropy, not an assumption about KL. -/
def finiteEntropy {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  Integrable (informationMass μ) μ

theorem informationMass_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (a : α) :
    0 ≤ informationMass μ a :=
  neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)

theorem entropy_mass_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : 0 ≤ entropyMass μ :=
  integral_nonneg (informationMass_nonneg μ)

theorem finite_entropy_iff_summable {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    finiteEntropy μ ↔
      Summable (fun a => μ.real {a} * (-Real.log (μ.real {a}))) := by
  have hh := integrable_sum_dirac_iff (f := informationMass μ)
    (x := fun a : α => a) (c := fun a => μ {a}) (fun a => measure_ne_top μ {a})
  rw [Measure.sum_smul_dirac] at hh
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (informationMass_nonneg μ _)] at hh
  simpa only [finiteEntropy, measureReal_def, informationMass] using hh

theorem entropy_mass_eq_tsum {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (hμ : finiteEntropy μ) :
    entropyMass μ = ∑' a, μ.real {a} * (-Real.log (μ.real {a})) := by
  rw [entropyMass, integral_countable hμ]
  rfl

theorem finite_entropy_mass_of_law {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) : finiteEntropy (massOfLaw p) :=
  Integrable.of_finite

@[simp] theorem entropy_mass_mass_of_law {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) :
    entropyMass (massOfLaw p) = entropy p.mass := by
  rw [entropyMass, integral_fintype (finite_entropy_mass_of_law p),
    entropy_eq_expectation]
  simp only [expectation, smul_eq_mul, informationMass, mass_of_law_atom_real]

/-- An atom is bounded by its marginal image atom. -/
theorem atom_le_map_atom {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) (f : α → β) (hf : Measurable f) (a : α) :
    μ {a} ≤ (μ.map f) {f a} := by
  rw [Measure.map_apply hf (measurableSet_singleton (f a))]
  exact measure_mono (Set.singleton_subset_iff.mpr rfl)

theorem atom_real_le_map_atom_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → β) (hf : Measurable f) (a : α) :
    μ.real {a} ≤ (μ.map f).real {f a} := by
  rw [map_measureReal_apply hf (measurableSet_singleton (f a))]
  exact measureReal_mono (Set.singleton_subset_iff.mpr rfl)

/-- The atom masses of a product law. -/
theorem prod_atom {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (a : α) (b : β) :
    μ.prod ν {(a, b)} = μ {a} * ν {b} := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

end LambertDigits.Probability
