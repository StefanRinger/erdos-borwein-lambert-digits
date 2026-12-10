import LambertDigits.Pisot.Transfer.DyadicTorusMean
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Actual empirical probability measures for the torus entropy passage

The finite law is the normalized sum of Dirac masses at the real orbit
positions. The empty-scale convention is irrelevant above scale one.
Compactness and the uniqueness-of-cluster-points criterion are Mathlib facts.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ENNReal BigOperators

namespace LambertDigits.Pisot.Transfer

def finiteOrbitMeasure {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    (s : Finset ℕ) : Measure (UnitAddTorus (Fin q)) :=
  (s.card : ℝ≥0∞)⁻¹ • ∑ n ∈ s, Measure.dirac (x n)

theorem finiteOrbitMeasure_probability {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) (s : Finset ℕ) (hs : s.Nonempty) :
    IsProbabilityMeasure (finiteOrbitMeasure x s) := by
  have hc : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  constructor
  simp only [finiteOrbitMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel hc (by simp)

theorem finiteOrbitMeasure_integral {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) (s : Finset ℕ)
    (F : UnitAddTorus (Fin q) → ℂ) :
    (∫ z, F z ∂finiteOrbitMeasure x s) = complexFiniteMean s (fun n => F (x n)) := by
  rw [finiteOrbitMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    complexFiniteMean, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

def dyadicOrbitLaw {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    (Y : ℝ) : ProbabilityMeasure (UnitAddTorus (Fin q)) :=
  if hs : (LambertDigits.Foundations.Entropy.positions Y).Nonempty then
    ⟨finiteOrbitMeasure x (LambertDigits.Foundations.Entropy.positions Y), finiteOrbitMeasure_probability x _ hs⟩
  else ⟨Measure.dirac (x 0), inferInstance⟩

theorem dyadicOrbitLaw_coe {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    {Y : ℝ} (hY : 1 ≤ Y) :
    (dyadicOrbitLaw x Y : Measure (UnitAddTorus (Fin q))) =
      finiteOrbitMeasure x (LambertDigits.Foundations.Entropy.positions Y) := by
  have hs : (LambertDigits.Foundations.Entropy.positions Y).Nonempty := LambertDigits.Averages.dyadicSet_nonempty hY
  have heq : dyadicOrbitLaw x Y =
      (⟨finiteOrbitMeasure x (LambertDigits.Foundations.Entropy.positions Y), finiteOrbitMeasure_probability x _ hs⟩ :
        ProbabilityMeasure (UnitAddTorus (Fin q))) := by
    exact dif_pos hs
  exact congrArg (fun ν : ProbabilityMeasure (UnitAddTorus (Fin q)) =>
    (ν : Measure (UnitAddTorus (Fin q)))) heq

def haarLaw (q : ℕ) : ProbabilityMeasure (UnitAddTorus (Fin q)) :=
  ⟨LambertDigits.Averages.jointTorusHaar (Fin q), inferInstance⟩

/-- A weak limit of the genuine dyadic empirical laws gives exactly the
continuous-test limits required by the dyadic-to-Cesaro theorem. -/
theorem haarGeneric_of_dyadicOrbitLaw_tendsto {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q))
    (h : Tendsto (dyadicOrbitLaw x) atTop (𝓝 (haarLaw q))) :
    LambertDigits.Pisot.Geometry.HaarGeneric x := by
  apply haarGeneric_of_dyadic_tests x
  intro F
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.mkOfCompact F)
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  rw [dyadicOrbitLaw_coe x hY, finiteOrbitMeasure_integral]
  rfl

/-- The compactness step. Identification of each weak cluster law
by entropy remains an explicit premise here.
-/
theorem haarGeneric_of_dyadic_cluster_laws {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q))
    (h : ∀ ν : ProbabilityMeasure (UnitAddTorus (Fin q)),
      MapClusterPt ν atTop (dyadicOrbitLaw x) → ν = haarLaw q) :
    LambertDigits.Pisot.Geometry.HaarGeneric x :=
  haarGeneric_of_dyadicOrbitLaw_tendsto x (tendsto_nhds_of_unique_mapClusterPt h)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.finiteOrbitMeasure_probability
#print axioms LambertDigits.Pisot.Transfer.finiteOrbitMeasure_integral
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_of_dyadicOrbitLaw_tendsto
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_of_dyadic_cluster_laws
