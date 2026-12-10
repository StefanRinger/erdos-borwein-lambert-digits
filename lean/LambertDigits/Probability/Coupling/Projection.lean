import LambertDigits.Probability.Coupling.Data
import LambertDigits.Probability.Coupling.DiscreteMass
import LambertDigits.Arithmetic.Model.Assumptions
import LambertDigits.Probability.Endpoints

/-! # Countable list projection with unchanged initial information

Each fiber remains the fiber sum prescribed by the LambertDigits.Arithmetic.Model list projection
contract. The measure theoretic projection theorem is applied to the entire
natural number alphabet. The admissible lists of the input field are not
replaced: only the exactly identified P and q weights are used to compare
the numerical quantities. In particular, there is no truncation or
additional independence.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory InformationTheory
open LambertDigits.Arithmetic.Model

namespace LambertDigits.Probability.Coupling

variable {S : Type} [Fintype S] {J k : ℕ}

/-- The countable source measures and their actual initial weights. -/
def projectionSource (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    LambertDigits.Probability.MassSourceField S J k (fun _ _ => ℕ) where
  pi := F.π
  pi_nonneg := F.π_nonneg
  pi_sum := F.π_sum
  P s := discreteMeasure (P s)
  q s i := discreteMeasure (q s i)
  A := A
  P_prob _ := inferInstance
  q_prob _ _ := inferInstance
  P_ac := by
    intro s
    apply discrete_measure_absolutely_continuous
    intro x hx
    rw [product_measure_atom_real]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hll s x hx i)

/-- The projected path weight is exactly the weight prescribed by the contract. -/
theorem projection_source_P (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (h : isListProjection F P q A) (s : S) (x : LambertDigits.Probability.path J k) :
    (projectionSource F P q A hll).projection.P s x = F.P s x := by
  change ((discreteMeasure (P s)).map (fun y i => A s i (y i))).real {x} = F.P s x
  rw [discrete_measure_map_atom_real, h.1 s x]
  apply tsum_congr
  intro y
  simp only [funext_iff]

/-- The site references are also exactly the same fiber sums. -/
theorem projection_source_q (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (h : isListProjection F P q A) (s : S) (i : Fin k) (z : LambertDigits.Probability.targetList J) :
    (projectionSource F P q A hll).projection.q s i z = F.q s i z := by
  change ((discreteMeasure (q s i)).map (A s i)).real {z} = F.q s i z
  rw [discrete_measure_map_atom_real, h.2 s i z]
  apply tsum_congr
  intro y
  by_cases hy : A s i y = z <;> simp only [hy, if_true, if_false]

/-- The measure adapter has exactly the finite real KL divergence of the original field. -/
theorem projection_source_K (F : LambertDigits.Arithmetic.Model.ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (h : isListProjection F P q A) (s : S) :
    (projectionSource F P q A hll).projection.K s = F.KL s := by
  rw [← to_core_K F s]
  unfold LambertDigits.Probability.ReadField.K LambertDigits.Probability.kl LambertDigits.Probability.ReadField.reference
  simp only [projection_source_P F P q A hll h, projection_source_q F P q A hll h,
    to_core_P, to_core_q]

/-- S-P in the literal interface of the arithmetic library. -/
theorem core_projection_contract : LambertDigits.Arithmetic.Model.kernelContractProjection := by
  intro S _ J k F P q A h hs hll
  let Q := projectionSource F P q A hll
  have hfin (s : S) : klDiv (Q.P s) (Measure.pi (Q.q s)) ≠ ⊤ := by
    apply kl_div_discrete_measure_ne_top (P s) (Measure.pi (fun i => discreteMeasure (q s i)))
      (Q.P_ac s)
    simpa only [product_measure_atom_real] using hs s
  constructor
  · intro s
    have hle : ENNReal.ofReal (Q.projection.K s) ≤
        klDiv (Q.P s) (Measure.pi (Q.q s)) := by
      rw [Q.projection_k_mass]
      exact LambertDigits.Probability.s_p_countable_kl (Q.P s) (Q.q s) (Q.A s)
    have hreal := ENNReal.toReal_mono (hfin s) hle
    rw [ENNReal.toReal_ofReal (Q.projection.K_nonneg s)] at hreal
    have hval : (klDiv (Q.P s) (Measure.pi (Q.q s))).toReal =
        discreteKL (P s).mass (productMass (q s)) := by
      change (klDiv (discreteMeasure (P s))
        (Measure.pi (fun i => discreteMeasure (q s i)))).toReal = _
      simpa only [product_measure_atom_real] using
        kl_div_to_real_eq_discrete_kl (P s)
          (Measure.pi (fun i => discreteMeasure (q s i))) (hfin s)
    rw [hval] at hreal
    simpa only [Q, projection_source_K F P q A hll h s] using hreal
  · intro s i a
    have hhit := Q.projection_reference_hits s i a
    have hleft : Q.projection.referenceHits s i a = F.referenceHitMass s i a := by
      rw [← to_core_reference_hit F s i a]
      simp only [LambertDigits.Probability.ReadField.reference_hits_eq, Q,
        projection_source_q F P q A hll h, to_core_q]
    rw [hleft] at hhit
    change F.referenceHitMass s i a =
      (discreteMeasure (q s i)).real {z | a ∈ A s i z} at hhit
    rw [hhit, discrete_measure_apply_real]
    apply tsum_congr
    intro y
    by_cases hy : a ∈ A s i y <;> simp only [Set.mem_ofPred_eq, hy, if_true, if_false]

#print axioms core_projection_contract

end LambertDigits.Probability.Coupling
