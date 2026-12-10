import LambertDigits.Pairs.EqualValues.Decomposition
import LambertDigits.Pairs.EqualValues.Weights
import LambertDigits.Pairs.EqualValues.Summation
import LambertDigits.Pairs.EqualValues.LocalBound
import LambertDigits.Pairs.EqualValues.Extension

/-!
# Complete EPS endpoints for both signs

Local contracts are provided as auxiliary interfaces.
The two main endpoints insert their established inputs and have no
additional mathematical parameters.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

theorem linear_of_local (F : ℝ → ℕ) (A : ℝ → ℕ → ℕ)
    (hGap : distanceDecomposition F A)
    (hWeight : eulerWeightMean) (hKernel : weightedKernelSum)
    (hLocal : localBound A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (F x : ℝ) ≤ C * x := by
  obtain ⟨B, C, hB, hC, x₀, hx₀, hlocal⟩ := hLocal
  refine ⟨C * Real.exp B, mul_pos hC (Real.exp_pos B), x₀, hx₀, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := le_trans (by norm_num) (hx₀.trans hx)
  have hR : 0 < epsScale x := by
    unfold epsScale
    have := Real.sqrt_nonneg (Real.log (Real.log x))
    linarith
  have hw : ∀ k : ℕ, 0 ≤ primeWeight B k := by
    intro k
    apply prod_nonneg
    intro p hp
    exact add_nonneg (by norm_num) (div_nonneg hB (Nat.cast_nonneg p))
  have hsum := hKernel (primeWeight B) hw (Real.exp B) (Real.exp_pos B).le
    (hWeight B hB) (epsScale x) hR (Nat.log 2 ⌊x⌋₊)
  calc
    (F x : ℝ) = ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊), (A x k : ℝ) := by
      rw [hGap x, Nat.cast_sum]
    _ ≤ ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊),
        C * x * primeWeight B k * collisionKernel (epsScale x) k := by
      apply sum_le_sum
      intro k hk
      exact hlocal x hx k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = C * x * ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊),
        primeWeight B k * collisionKernel (epsScale x) k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ ≤ C * x * Real.exp B :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le hx0)
    _ = (C * Real.exp B) * x := by ring

/-- A local envelope implies the EPS bound; all three finite summation
steps and the exact gap count are already established here. -/
theorem epsLinear_of_local (hLocal : localPlusBound) : LambertDigits.Arithmetic.Model.EPSLinear :=
  linear_of_local LambertDigits.Arithmetic.Model.F gapPlus distance_decomposition_plus
    euler_weight_mean weighted_kernel_sum hLocal

theorem epsMinusLinear_of_local (hLocal : localMinusBound) : LambertDigits.Arithmetic.Model.EPSMinusLinear :=
  linear_of_local LambertDigits.Arithmetic.Model.Fminus gapMinus distance_decomposition_minus
    euler_weight_mean weighted_kernel_sum hLocal

/-- Conditional connection to the local Gaussian bound as an auxiliary interface. -/
theorem epsLinear_of_gauss (hGauss : largeSourcesPlusBound) : LambertDigits.Arithmetic.Model.EPSLinear :=
  epsLinear_of_local (local_plus_bound_of_large_sources hGauss)

theorem epsMinusLinear_of_gauss (hGauss : largeSourcesMinusBound) : LambertDigits.Arithmetic.Model.EPSMinusLinear :=
  epsMinusLinear_of_local (local_minus_bound_of_large_sources hGauss)

/-- EPS III, Theorem: a linear number of unordered plus-source pairs
for every sufficiently large real argument, with no literature assumption.
-/
theorem epsLinear : LambertDigits.Arithmetic.Model.EPSLinear :=
  epsLinear_of_gauss large_sources_plus_bound

/-- The same fully established pair bound for the existing
natural-number minus function. -/
theorem epsMinusLinear : LambertDigits.Arithmetic.Model.EPSMinusLinear :=
  epsMinusLinear_of_gauss large_sources_minus_bound

#check @LambertDigits.Pairs.EqualValues.linear_of_local
#check @LambertDigits.Pairs.EqualValues.epsLinear_of_local
#check @LambertDigits.Pairs.EqualValues.epsMinusLinear_of_local
#check @LambertDigits.Pairs.EqualValues.epsLinear_of_gauss
#check @LambertDigits.Pairs.EqualValues.epsMinusLinear_of_gauss
#check @LambertDigits.Pairs.EqualValues.epsLinear
#check @LambertDigits.Pairs.EqualValues.epsMinusLinear

#print axioms linear_of_local
#print axioms epsLinear_of_local
#print axioms epsMinusLinear_of_local
#print axioms epsLinear_of_gauss
#print axioms epsMinusLinear_of_gauss
#print axioms epsLinear
#print axioms epsMinusLinear

end LambertDigits.Pairs.EqualValues
