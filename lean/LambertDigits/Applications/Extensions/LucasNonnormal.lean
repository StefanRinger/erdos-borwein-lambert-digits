

import LambertDigits.Applications.Extensions.LucasFoundations
import LambertDigits.Pisot.Parry.Endpoints

/-! # Corollary, epsilon = +1: nonnormality without literature parameters
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.NumberFields.Galois

/-- The actual degree-two power orbit has Cesaro mean distance zero from zero. -/
theorem lucasPlus_pair_mean_zero {k : ℤ} (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ => LambertDigits.Pisot.Geometry.torusMeanDistance
      (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) 2) (fun _ => 0) N) atTop (𝓝 0) := by
  have hp := LambertDigits.Pisot.Transfer.quadraticBeta_isPisot (lucasPlus_parameters hk)
  have ht := LambertDigits.Pisot.Transfer.torusMeanDistance_zero_of_sparse_support hp
    LambertDigits.NumberFields.Quadratic.h (lucasPlus_hasSum hk) (by norm_num : (0 : ℝ) ≤ 1)
    lucas_h_prefix lucas_h_sparse
  rw [LambertDigits.Pisot.Transfer.quadraticBeta_degree (lucasPlus_parameters hk)] at ht
  exact ht

theorem lucasPlus_meanPeriodic {k : ℤ} (hk : 3 ≤ k) :
    LambertDigits.Pisot.Geometry.MeanPeriodicApproximation
      (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
        (LambertDigits.Pisot.Transfer.quadraticVSeries k 1)
        (LambertDigits.Pisot.Geometry.pisotDegree (LambertDigits.Pisot.Transfer.quadraticBeta k 1))) := by
  rw [lucasPlus_series_eq_h hk]
  exact LambertDigits.Pisot.Transfer.meanPeriodicApproximation_of_sparse_support
    (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot (lucasPlus_parameters hk))
    LambertDigits.NumberFields.Quadratic.h (by norm_num : (0 : ℝ) ≤ 1) lucas_h_prefix lucas_h_sparse

/-- Part (2a), nonnormality, with BM and the prime-divergence input discharged. -/
theorem cor_10_7_eps_plus_not_normal {k : ℤ} (hk : 3 ≤ k) :
    ¬ LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k 1)
      (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) := by
  have hp := LambertDigits.Pisot.Transfer.quadraticBeta_isPisot (lucasPlus_parameters hk)
  intro hn
  exact LambertDigits.Pisot.Geometry.not_haarGeneric_of_powerOrbit_meanPeriodic hp
    (lucasPlus_meanPeriodic hk)
    ((LambertDigits.Pisot.Parry.lemma_9_2_ii hp _).mp hn)

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.lucasPlus_pair_mean_zero
#print axioms LambertDigits.NumberFields.Galois.lucasPlus_meanPeriodic
#print axioms LambertDigits.NumberFields.Galois.cor_10_7_eps_plus_not_normal
