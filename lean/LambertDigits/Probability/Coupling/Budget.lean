import LambertDigits.Probability.Coupling.DiscreteMass
import LambertDigits.Arithmetic.Model.Assumptions
import LambertDigits.Arithmetic.Model.ModelConnection
import LambertDigits.Probability.Endpoints

/-!
# Universal countable budget contract

The existing S-B theorem requires only finite entropies of the remainder
marginals. The independent Z coordinates may have arbitrary entropy,
including infinite entropy. All measure laws are identified from the
given fields of the budget data; the dependent remainder field is not
replaced by a product.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory InformationTheory
open LambertDigits.Arithmetic.Model

namespace LambertDigits.Probability.Coupling

/-- An independent pair product of real masses corresponds to the product of their measures. -/
theorem discrete_measure_product {A B : Type} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : DiscreteDistribution A) (q : DiscreteDistribution B) :
    discreteMeasure (p.product q) = (discreteMeasure p).prod (discreteMeasure q) := by
  apply measure_eq_of_atom_real
  intro ab
  rw [discrete_measure_atom_real]
  change p.mass ab.1 * q.mass ab.2 = _
  rw [measureReal_def, LambertDigits.Probability.prod_atom, ENNReal.toReal_mul]
  simp only [← measureReal_def, discrete_measure_atom_real]

namespace BudgetData
variable {k : ℕ} (d : LambertDigits.Arithmetic.Model.BudgetData k)

/-- The entire Z marginal, not just its individual coordinates, is the product. -/
theorem Z_mass :
    (discreteMeasure d.shared).map Prod.fst =
      Measure.pi (fun i => discreteMeasure (d.Z i)) := by
  apply measure_eq_of_atom_real
  intro z
  rw [discrete_measure_map_atom_real, product_measure_atom_real]
  change (d.shared.image Prod.fst).mass z = productMass d.Z z
  rw [DiscreteDistribution.image_fst_mass, d.zIndependent]
  rfl

/-- The given W marginals come from the same joint law. -/
theorem W_mass (i : Fin k) :
    LambertDigits.Probability.budgetRestMass (discreteMeasure d.shared) Prod.snd i =
      discreteMeasure (d.W i) := by
  unfold LambertDigits.Probability.budgetRestMass
  apply measure_eq_of_atom_real
  intro w
  rw [discrete_measure_map_atom_real, discrete_measure_atom_real]
  rw [← d.W_marginal i w]
  apply tsum_congr
  intro zw
  split_ifs <;> rfl

/-- The actual X law is the pushforward of the given coupling. -/
theorem X_mass :
    (discreteMeasure d.shared).map (fun zw i => d.f i (zw.1 i) (zw.2 i)) =
      discreteMeasure d.X := by
  apply measure_eq_of_atom_real
  intro x
  rw [discrete_measure_map_atom_real, discrete_measure_atom_real]
  simpa only [funext_iff] using d.xImage x

/-- The reference is a pushforward of an independent Z/W product only at each individual site. -/
theorem q_mass (i : Fin k) :
    LambertDigits.Probability.budgetReferenceMass (fun j => discreteMeasure (d.Z j))
      (LambertDigits.Probability.budgetRestMass (discreteMeasure d.shared) Prod.snd) d.f i =
        discreteMeasure (d.q i) := by
  rw [LambertDigits.Probability.budgetReferenceMass, W_mass d i, ← discrete_measure_product]
  apply measure_eq_of_atom_real
  intro x
  rw [discrete_measure_map_atom_real, discrete_measure_atom_real]
  rw [← d.qImage i x]
  apply tsum_congr
  intro zw
  split_ifs <;> rfl

/-- The measure budget conclusion from the countable S-B theorem, with unchanged data. -/
theorem budget_mass :
    klDiv (discreteMeasure d.X) (Measure.pi (fun i => discreteMeasure (d.q i))) ≤
      ENNReal.ofReal (2 * ∑ i, discreteEntropy (d.W i)) := by
  have hH (i : Fin k) : LambertDigits.Probability.finiteEntropy
      (LambertDigits.Probability.budgetRestMass (discreteMeasure d.shared) Prod.snd i) := by
    rw [W_mass d i]
    exact (finite_entropy_discrete_measure_iff (d.W i)).mpr (d.wEntropyFinite i)
  have h := LambertDigits.Probability.s_b_countable (discreteMeasure d.shared)
    (fun i => discreteMeasure (d.Z i)) Prod.fst Prod.snd d.f
    measurable_fst measurable_snd (Z_mass d) d.injective hH
  rw [X_mass d] at h
  have hq := funext (q_mass d)
  rw [hq] at h
  have hEnt (i : Fin k) : LambertDigits.Probability.entropyMass
      (LambertDigits.Probability.budgetRestMass (discreteMeasure d.shared) Prod.snd i) =
        discreteEntropy (d.W i) := by
    rw [W_mass d i]
    exact measure_entropy_discrete_measure _ (d.wEntropyFinite i)
  simpa only [hEnt] using h

/-- Summability and the real budget follow together from finite measure KL divergence. -/
theorem budget_real :
    Summable (klSummand d.X.mass (productMass d.q)) ∧
    discreteKL d.X.mass (productMass d.q) ≤ 2 * ∑ i, discreteEntropy (d.W i) := by
  let ν := Measure.pi (fun i => discreteMeasure (d.q i))
  have hfin : klDiv (discreteMeasure d.X) ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (budget_mass d)
  have hs := summable_kl_of_klDiv_ne_top d.X ν hfin
  have heq := kl_div_to_real_eq_discrete_kl d.X ν hfin
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (budget_mass d)
  have hnn : 0 ≤ 2 * ∑ i, discreteEntropy (d.W i) := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    rw [← measure_entropy_discrete_measure _ (d.wEntropyFinite i)]
    exact LambertDigits.Probability.entropy_mass_nonneg _
  rw [ENNReal.toReal_ofReal hnn, heq] at hle
  constructor
  · simpa only [ν, product_measure_atom_real] using hs
  · simpa only [ν, product_measure_atom_real] using hle

end BudgetData

/-- S-B is fully discharged, including its universal quantifier. -/
theorem core_budget_contract : LambertDigits.Arithmetic.Model.kernelContractBudget := by
  intro k d
  exact BudgetData.budget_real d

#print axioms core_budget_contract

end LambertDigits.Probability.Coupling
