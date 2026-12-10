import LambertDigits.Resonance.Geometry.Converse.OccupancyPoisson
import Mathlib.Logic.Equiv.Prod

/-! # Occupancy of complete class vectors at distinct physical sites

The construction uses events depending on every class count at a
site, including the typical-card test. The complete vectors at distinct
sites are independent under the literal product-Poisson weight. This
file derives the no-hit and reserve bounds from that exact product law.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {Site Class : Type*} [Fintype Site] [DecidableEq Site] [Fintype Class]

/-- The flat source weight is exactly the product of complete site-vector weights. -/
theorem poissonVectorWeight_curry (mean : Class → ℝ) (x : Site × Class → ℕ) :
    poissonProductWeight (fun tb : Site × Class => mean tb.2) x =
      finiteProductWeight (fun _t : Site => poissonProductWeight mean)
        ((Equiv.curry Site Class ℕ) x) := by
  simp only [poissonProductWeight, finiteProductWeight, Fintype.prod_prod_type]
  rfl

/-- Reindexing the literal full source as independent site vectors preserves all event masses. -/
theorem poissonVectorEventMass_curry (mean : Class → ℝ) (E : Set (Site → Class → ℕ)) :
    weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
        ((Equiv.curry Site Class ℕ) ⁻¹' E) =
      weightedEventMass (finiteProductWeight (fun _t : Site => poissonProductWeight mean)) E := by
  have hw : poissonProductWeight (fun tb : Site × Class => mean tb.2) =
      finiteProductWeight (fun _t : Site => poissonProductWeight mean) ∘ Equiv.curry Site Class ℕ := by
    funext x
    exact poissonVectorWeight_curry mean x
  rw [hw, weightedEventMass_equiv]

/-- The exact marginal of every complete physical site vector. -/
theorem poisson_vector_coordinate_mass {mean : Class → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    (E : Site → Set (Class → ℕ)) (i : Site) :
    weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
        {x | (fun b => x (i, b)) ∈ E i} = weightedEventMass (poissonProductWeight mean) (E i) := by
  change weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
    ((Equiv.curry Site Class ℕ) ⁻¹' {x | x i ∈ E i}) = _
  rw [poissonVectorEventMass_curry]
  exact weightedEventMass_coordinate (fun _ => poissonProductWeight_nonneg hmean)
    (fun _ => hasSum_poissonProductWeight hmean) E i

/-- Exact independence of two complete site vectors, including zero class means. -/
theorem poisson_vector_two_site_mass {mean : Class → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    (E : Site → Set (Class → ℕ)) {i j : Site} (hij : i ≠ j) :
    weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
        {x | (fun b => x (i, b)) ∈ E i ∧ (fun b => x (j, b)) ∈ E j} =
      weightedEventMass (poissonProductWeight mean) (E i) *
        weightedEventMass (poissonProductWeight mean) (E j) := by
  change weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
    ((Equiv.curry Site Class ℕ) ⁻¹' {x | x i ∈ E i ∧ x j ∈ E j}) = _
  rw [poissonVectorEventMass_curry]
  exact weightedEventMass_two_coordinates (fun _ => poissonProductWeight_nonneg hmean)
    (fun _ => hasSum_poissonProductWeight hmean) E hij

/-- no typical full-card hit at a base site
has the exponential product-law bound. The event at each site may use
all of that site's class counts.
-/
theorem poisson_vector_noHit_on_sites {mean : Class → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    (S : Finset Site) (E : Site → Set (Class → ℕ)) :
    weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
        {x | ∀ i ∈ S, (fun b => x (i, b)) ∉ E i} ≤
      Real.exp (-(∑ i ∈ S, weightedEventMass (poissonProductWeight mean) (E i))) := by
  change weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
    ((Equiv.curry Site Class ℕ) ⁻¹' {x | ∀ i ∈ S, x i ∉ E i}) ≤ _
  rw [poissonVectorEventMass_curry]
  let F : Site → Set (Class → ℕ) := fun i => if i ∈ S then E i else ∅
  have h := weightedEventMass_noHit_le_exp (fun _ => poissonProductWeight_nonneg hmean)
    (fun _ => hasSum_poissonProductWeight hmean) F
  have hevent : {x : Site → Class → ℕ | ∀ i, x i ∉ F i} = {x | ∀ i ∈ S, x i ∉ E i} := by
    ext x
    constructor
    · intro hx i hi
      simpa only [F, if_pos hi] using hx i
    · intro hx i
      by_cases hi : i ∈ S
      · simpa only [F, if_pos hi] using hx i hi
      · simp only [F, if_neg hi, Set.notMem_empty, not_false_eq_true]
  have hmass : (∑ i : Site, weightedEventMass (poissonProductWeight mean) (F i)) =
      ∑ i ∈ S, weightedEventMass (poissonProductWeight mean) (E i) := by
    have hf (i : Site) : weightedEventMass (poissonProductWeight mean) (F i) =
        if i ∈ S then weightedEventMass (poissonProductWeight mean) (E i) else 0 := by
      by_cases hi : i ∈ S <;> simp only [F, hi, if_true, if_false, weightedEventMass_empty]
    simp only [hf]
    exact Fintype.sum_ite_mem S _
  rw [hevent, hmass] at h
  exact h

/-- the actual typical full-card reserve count
satisfies the same lower-tail bound as a scalar Bernoulli occupancy count.
-/
theorem poisson_vector_reserve_failure {mean : Class → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    {threshold : ℝ} (hthreshold : 0 < threshold) (S : Finset Site)
    (E : Site → Set (Class → ℕ))
    (hmeanCount : 4 * threshold ≤ ∑ i ∈ S, weightedEventMass (poissonProductWeight mean) (E i)) :
    weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
        {x | (((S.filter (fun i => (fun b => x (i, b)) ∈ E i)).card : ℝ)) < 2 * threshold} ≤
      4 / (∑ i ∈ S, weightedEventMass (poissonProductWeight mean) (E i)) := by
  let w := poissonProductWeight (fun tb : Site × Class => mean tb.2)
  let A : Site → Set (Site × Class → ℕ) := fun i => {x | (fun b => x (i, b)) ∈ E i}
  have hw : ∀ x, 0 ≤ w x := poissonProductWeight_nonneg (fun tb => hmean tb.2)
  have hs : HasSum w 1 := hasSum_poissonProductWeight (fun tb => hmean tb.2)
  have hm (i : Site) : weightedEventMass w (A i) =
      weightedEventMass (poissonProductWeight mean) (E i) := poisson_vector_coordinate_mass hmean E i
  have hp (i : Site) (_hi : i ∈ S) (j : Site) (_hj : j ∈ S) (hij : i ≠ j) :
      weightedEventMass w (A i ∩ A j) = weightedEventMass w (A i) * weightedEventMass w (A j) := by
    rw [hm, hm]
    exact poisson_vector_two_site_mass hmean E hij
  have hM : 0 < ∑ i ∈ S, weightedEventMass w (A i) := by
    simp only [hm]
    linarith
  have h := eventSites_lower_tail hw hs S A hp hM
  simp only [hm] at h
  apply (weightedEventMass_mono hw hs.summable ?_).trans h
  intro x hx
  change (((S.filter (fun i => (fun b => x (i, b)) ∈ E i)).card : ℝ)) < _
  change (((S.filter (fun i => (fun b => x (i, b)) ∈ E i)).card : ℝ)) < 2 * threshold at hx
  linarith

#print axioms poisson_vector_coordinate_mass
#print axioms poisson_vector_noHit_on_sites
#print axioms poisson_vector_reserve_failure

end LambertDigits.MultiValue.Model.Exponential
