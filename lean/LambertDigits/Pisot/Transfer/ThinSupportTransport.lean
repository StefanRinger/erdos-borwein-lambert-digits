import LambertDigits.Pisot.Transfer.ThinSupportTorus
import LambertDigits.Foundations.Canonical.Pisot_Geometry.Endpoints

/-!
# Exact transport by sparse bounded-mean coefficients

This is an application of the existing reversible mean-periodic transport.
Only the greedy version uses Bertrand--Mathis.
-/

noncomputable section

open Finset

namespace LambertDigits.Pisot.Transfer

theorem haarGeneric_add_sparse_betaSeries_iff {β t C : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (u : ℕ → ℤ) (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : SparseCoefficientSupport u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (t + LambertDigits.Pisot.Geometry.betaSeries β u) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
        LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_iff hβ
    (meanPeriodicApproximation_of_sparse_support hβ u hC hmean hu)

theorem betaNormal_add_sparse_betaSeries_iff
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger) {β t C : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (u : ℕ → ℤ) (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : SparseCoefficientSupport u) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (t + LambertDigits.Pisot.Geometry.betaSeries β u) ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal β t := by
  rw [LambertDigits.Pisot.Geometry.lemma_9_2_ii hBM hβ, LambertDigits.Pisot.Geometry.lemma_9_2_ii hBM hβ]
  exact haarGeneric_add_sparse_betaSeries_iff hβ u hC hmean hu

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.haarGeneric_add_sparse_betaSeries_iff
#print axioms LambertDigits.Pisot.Transfer.betaNormal_add_sparse_betaSeries_iff
