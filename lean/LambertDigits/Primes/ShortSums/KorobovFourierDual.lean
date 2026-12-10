import LambertDigits.Primes.ShortSums.WeightedMoments
import LambertDigits.Primes.ShortSums.KorobovDifferences

/-! # Finite Fourier dualization with the second exact mean value

The frequency majorant is not yet specialized. The statement holds
for every finite nonnegative sampling and weights of norm at most 1.
-/

noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate

namespace LambertDigits.Primes.ShortSums

theorem weighted_moment_fourier_le {I A D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (ε : I → ℂ) (hε : ∀ i, ‖ε i‖ ≤ 1) (s : ℕ)
    (S : Finset A) (w : A → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a)
    (α : A → UnitAddTorus D) :
    (∑ a ∈ S, w a * ‖∑ i : I, ε i * UnitAddTorus.mFourier (f i) (α a)‖ ^ (2 * s)) ≤
      (frequencyEnergy f s : ℝ) *
        ∑ d ∈ differenceFrequencies f s,
          ‖∑ a ∈ S, (w a : ℂ) * UnitAddTorus.mFourier d (α a)‖ := by
  classical
  let L : ℝ := ∑ a ∈ S, w a *
    ‖∑ i : I, ε i * UnitAddTorus.mFourier (f i) (α a)‖ ^ (2 * s)
  let K : (D → ℤ) → ℂ := fun d =>
    ∑ a ∈ S, (w a : ℂ) * UnitAddTorus.mFourier d (α a)
  have hL0 : 0 ≤ L := sum_nonneg fun a ha => mul_nonneg (hw a ha)
    (pow_nonneg (norm_nonneg _) _)
  have hL : (L : ℂ) = ∑ xy : (Fin s → I) × (Fin s → I),
      (tupleWeight ε xy.1 * conj (tupleWeight ε xy.2)) *
        K (tupleFrequency f xy.1 - tupleFrequency f xy.2) := by
    dsimp [L, K]
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, weighted_moment_expansion, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro xy _
    apply sum_congr rfl
    intro a _
    ring
  have hc (xy : (Fin s → I) × (Fin s → I)) :
      ‖tupleWeight ε xy.1 * conj (tupleWeight ε xy.2)‖ ≤ 1 := by
    rw [norm_mul, norm_conj]
    exact mul_le_one₀ (norm_tuple_weight_le_one ε hε xy.1) (norm_nonneg _)
      (norm_tuple_weight_le_one ε hε xy.2)
  calc
    _ = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    _ = ‖∑ xy : (Fin s → I) × (Fin s → I),
        (tupleWeight ε xy.1 * conj (tupleWeight ε xy.2)) *
          K (tupleFrequency f xy.1 - tupleFrequency f xy.2)‖ := by rw [hL]
    _ ≤ ∑ xy : (Fin s → I) × (Fin s → I),
        ‖(tupleWeight ε xy.1 * conj (tupleWeight ε xy.2)) *
          K (tupleFrequency f xy.1 - tupleFrequency f xy.2)‖ := norm_sum_le _ _
    _ ≤ ∑ xy : (Fin s → I) × (Fin s → I),
        ‖K (tupleFrequency f xy.1 - tupleFrequency f xy.2)‖ := by
      apply sum_le_sum
      intro xy _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc xy)
    _ ≤ (frequencyEnergy f s : ℝ) *
        ∑ d ∈ differenceFrequencies f s, ‖K d‖ :=
      sum_difference_kernel_le f s (fun d => ‖K d‖) (fun _ _ => norm_nonneg _)
    _ = _ := rfl

#print axioms weighted_moment_fourier_le

end LambertDigits.Primes.ShortSums
