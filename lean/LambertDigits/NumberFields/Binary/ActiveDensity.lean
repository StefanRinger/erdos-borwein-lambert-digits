import LambertDigits.NumberFields.Ideals.IdealClassDensity
import LambertDigits.MultiValue.Model.Mass

/-! # The exact Mertens law of all active primes of a number field -/
noncomputable section
open Filter Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical BigOperators NumberField Topology
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The actual density of the disjoint active prime union. -/
def activeDensity : ℝ := ∑ b : Fin (Module.finrank ℚ K), idealClassDensity K b

/-- The identity root permutation gives a positive summand. -/
theorem activeDensity_pos : 0 < activeDensity K := by
  obtain ⟨b, hb⟩ := exists_idealPrimeValue_eq K (degree_add_one_mem_valueSet K)
  have hpos := (idealClassDensity_pos_iff K b).mpr (hb.symm ▸ degree_add_one_mem_valueSet K)
  exact hpos.trans_le (Finset.single_le_sum (fun j _ =>
    fixedPointDistribution_nonneg (FieldGaloisGroup K) (FieldRoots K) (activeCountIndex K j))
    (mem_univ b))

/-- Disjoint finite summation preserves the exact bounded Mertens error. -/
theorem idealActivePrimes_mertens :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealActivePrimes K) (activeDensity K) := by
  choose C hC hbound using idealPrimeClass_mertens K
  refine ⟨∑ b, C b, sum_nonneg (fun b _ => hC b), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with x hx
  rw [← idealMultiValueData_activePrimes K, ← (idealMultiValueData K).sum_classMass]
  change |(∑ b, LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum (idealPrimeClass K b) x) -
    (∑ b, idealClassDensity K b) * Real.log (Real.log x)| ≤ ∑ b, C b
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun b _ => hx b))

#print axioms idealActivePrimes_mertens
end LambertDigits.NumberFields.Binary
