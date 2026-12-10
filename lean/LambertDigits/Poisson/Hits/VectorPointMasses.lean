import LambertDigits.Poisson.Hits.MomentsVectorData
import LambertDigits.Probability.PoissonVector
import LambertDigits.Probability.WindowDistribution

/-!
# Individual lattice masses of independent Poisson vectors

The lattice cell is a Euclidean ball of radius 1/2. It contains exactly
one natural vector, and its boundary contains no lattice point.
The calculation includes dimension zero and zero Poisson parameters.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Classical Topology ENNReal NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- Distinct natural vectors have Euclidean distance at least one. -/
theorem nat_count_vector_dist_lt_one_iff {r : ℕ} (v w : Fin r → ℕ) :
    dist (natCountVector v) (natCountVector w) < 1 ↔ v = w := by
  constructor
  · intro h
    funext j
    have hc := (PiLp.dist_apply_le (natCountVector v) (natCountVector w) j).trans_lt h
    simp only [nat_count_vector_apply, Real.dist_eq] at hc
    have hvw : v j < w j + 1 := by
      exact_mod_cast (show (v j : ℝ) < (w j : ℝ) + 1 by
        linarith [(abs_lt.mp hc).2])
    have hwv : w j < v j + 1 := by
      exact_mod_cast (show (w j : ℝ) < (v j : ℝ) + 1 by
        linarith [(abs_lt.mp hc).1])
    omega
  · rintro rfl
    simp

/-- An open continuity cell around the desired natural hit vector. -/
def poissonVectorCell {r : ℕ} (v : Fin r → ℕ) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  Metric.ball (natCountVector v) (1 / 2)

theorem nat_count_vector_mem_poisson_vector_cell_iff {r : ℕ} (v w : Fin r → ℕ) :
    natCountVector w ∈ poissonVectorCell v ↔ w = v := by
  constructor
  · intro h
    apply (nat_count_vector_dist_lt_one_iff w v).mp
    exact (Metric.mem_ball.mp h).trans (by norm_num)
  · rintro rfl
    simp [poissonVectorCell]

theorem poisson_vector_cell_preimage {r : ℕ} (v : Fin r → ℕ) :
    natCountVector ⁻¹' poissonVectorCell v = {v} := by
  ext w
  exact nat_count_vector_mem_poisson_vector_cell_iff v w

theorem poisson_vector_cell_boundary_preimage {r : ℕ} (v : Fin r → ℕ) :
    natCountVector ⁻¹' frontier (poissonVectorCell v) = ∅ := by
  ext w
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hw
  have hs := Metric.frontier_ball_subset_sphere hw
  have hd : dist (natCountVector w) (natCountVector v) = (1 / 2 : ℝ) :=
    Metric.mem_sphere.mp hs
  have he : w = v := (nat_count_vector_dist_lt_one_iff w v).mp (by rw [hd]; norm_num)
  subst w
  simp at hd

/-- The real Poisson product measure is exactly the pushforward
of the natural product measure under the same count vector embedding. -/
theorem poisson_vector_mass_eq_nat_map {r : ℕ} (mu : Fin r → ℝ≥0) :
    LambertDigits.Probability.poissonVectorMass mu =
      (Measure.pi (fun j => poissonMeasure (mu j))).map natCountVector := by
  have hpi := Measure.pi_map_pi (μ := fun j => poissonMeasure (mu j))
    (f := fun _ => (Nat.cast : ℕ → ℝ)) (fun _ => .of_discrete)
  rw [LambertDigits.Probability.poissonVectorMass, ← hpi,
    Measure.map_map (measurable_toLp 2 (Fin r → ℝ)) (by fun_prop)]
  rfl

theorem poisson_vector_cell_zero_boundary {r : ℕ} (mu : Fin r → ℝ≥0) (v : Fin r → ℕ) :
    LambertDigits.Probability.poissonVectorMass mu (frontier (poissonVectorCell v)) = 0 := by
  rw [poisson_vector_mass_eq_nat_map,
    Measure.map_apply (by fun_prop) isClosed_frontier.measurableSet,
    poisson_vector_cell_boundary_preimage, measure_empty]

/-- The individual vector mass is the product of the actual Poisson masses. -/
theorem poisson_vector_cell_point_mass {r : ℕ} (mu : Fin r → ℝ≥0) (v : Fin r → ℕ) :
    (LambertDigits.Probability.poissonVectorMass mu).real (poissonVectorCell v) =
      ∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ) := by
  rw [measureReal_def, poisson_vector_mass_eq_nat_map,
    Measure.map_apply (by fun_prop)
      (show MeasurableSet (poissonVectorCell v) from measurableSet_ball),
    poisson_vector_cell_preimage, Measure.pi_singleton, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro j _
  exact poissonMeasure_real_singleton (mu j) (v j)

/-- Weak convergence gives every individual vector point mass;
no limit is interchanged with an infinite sum. -/
theorem poisson_vector_cell_tendsto_of_weak {r : ℕ} {A : Type*} {l : Filter A}
    (p : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin r)))
    (mu : Fin r → ℝ≥0) (v : Fin r → ℕ)
    (hweak : Tendsto p l (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu))) :
    Tendsto (fun a => (p a : Measure (EuclideanSpace ℝ (Fin r))).real
      (poissonVectorCell v)) l
      (𝓝 (∏ j : Fin r, Real.exp (-(mu j : ℝ)) * (mu j : ℝ) ^ (v j) /
        (Nat.factorial (v j) : ℝ))) := by
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hweak (poisson_vector_cell_zero_boundary mu v)
  have hreal := (ENNReal.tendsto_toReal
    (measure_ne_top (LambertDigits.Probability.poissonVectorMass mu) (poissonVectorCell v))).comp hm
  change Tendsto (fun a => (p a : Measure (EuclideanSpace ℝ (Fin r))).real
    (poissonVectorCell v)) l
    (𝓝 ((LambertDigits.Probability.poissonVectorMass mu).real (poissonVectorCell v))) at hreal
  rwa [poisson_vector_cell_point_mass] at hreal

#print axioms nat_count_vector_dist_lt_one_iff
#print axioms poisson_vector_mass_eq_nat_map
#print axioms poisson_vector_cell_zero_boundary
#print axioms poisson_vector_cell_point_mass
#print axioms poisson_vector_cell_tendsto_of_weak

end LambertDigits.Poisson.Hits
