import LambertDigits.Primes.ShortSums.KorobovFibers
import LambertDigits.Primes.ShortSums.InhomogeneousEnergy

/-! # The second mean value controls all difference fibers -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

def differenceFrequencies {I D : Type*} [Fintype I] (f : I → D → ℤ) (s : ℕ) :
    Finset (D → ℤ) := by
  classical
  exact (univ : Finset ((Fin s → I) × (Fin s → I))).image
    (fun xy => tupleFrequency f xy.1 - tupleFrequency f xy.2)

theorem difference_fiber_le {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (s : ℕ) (d : D → ℤ) :
    ((univ : Finset ((Fin s → I) × (Fin s → I))).filter
      (fun xy => tupleFrequency f xy.1 - tupleFrequency f xy.2 = d)).card ≤
        frequencyEnergy f s := by
  classical
  have h := inhomogeneous_energy_le (tupleFrequency f : (Fin s → I) → D → ℤ) univ d
  rw [fiber_energy_tuple] at h
  refine le_trans (Finset.card_le_card ?_) h
  intro xy hxy
  simpa only [mem_filter, mem_product, mem_univ, true_and] using hxy

theorem sum_difference_kernel_le {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (s : ℕ) (K : (D → ℤ) → ℝ)
    (hK : ∀ d ∈ differenceFrequencies f s, 0 ≤ K d) :
    (∑ xy : (Fin s → I) × (Fin s → I), K (tupleFrequency f xy.1 - tupleFrequency f xy.2)) ≤
      (frequencyEnergy f s : ℝ) * ∑ d ∈ differenceFrequencies f s, K d := by
  classical
  letI : DecidableEq (D → ℤ) := Classical.decEq _
  rw [Finset.sum_comp (s := (univ : Finset ((Fin s → I) × (Fin s → I)))) K
    (fun xy => tupleFrequency f xy.1 - tupleFrequency f xy.2)]
  unfold differenceFrequencies at hK ⊢
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hK d hd)
  norm_cast
  convert difference_fiber_le f s d using 1
  congr 1
  ext xy
  simp

#print axioms sum_difference_kernel_le

end LambertDigits.Primes.ShortSums
