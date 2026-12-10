import LambertDigits.Collision.TestFunctions
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.Moment

/-!
# The marked exponent moment from the established moment (3.32)

This is the elementary transfer for the exponent `v₂(τ(n))`;
the passage to collision counts and large gaps is not included here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

theorem vTau_le_OmegaIn (n : ℕ) :
    LambertDigits.Digits.Laws.vTau n ≤ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
  rw [LambertDigits.Arithmetic.Model.OmegaIn_univ_eq_cardFactors]
  exact vTau_le_cardFactors n

theorem moment332_of_exponent_majorant (E : ℕ → ℕ)
    (hE : ∀ n, E n ≤ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n)
    (z : ℝ) (hz1 : 1 < z) (hz2 : z < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 2 ≤ v →
      (∑ n ∈ Icc 1 ⌊v⌋₊, z ^ E n) ≤
        C * v * Real.exp ((z - 1) * ∑ p ∈ (⌊v⌋₊).primesLE, (p : ℝ)⁻¹) := by
  obtain ⟨C, hC, hmoment⟩ := LambertDigits.Arithmetic.Model.moment332 z hz1 hz2
  refine ⟨C, hC, ?_⟩
  intro v hv
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊v⌋₊, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n :=
      sum_le_sum (fun n hn => pow_le_pow_right₀ hz1.le (hE n))
    _ ≤ _ := by
      simpa only [Set.mem_univ, filter_true] using hmoment Set.univ v hv

/-- The marked moment needs neither the model theorem nor the correlation theorem. -/
theorem vTau_moment332 (z : ℝ) (hz1 : 1 < z) (hz2 : z < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 2 ≤ v →
      (∑ n ∈ Icc 1 ⌊v⌋₊, z ^ LambertDigits.Digits.Laws.vTau n) ≤
        C * v * Real.exp ((z - 1) * ∑ p ∈ (⌊v⌋₊).primesLE, (p : ℝ)⁻¹) :=
  moment332_of_exponent_majorant LambertDigits.Digits.Laws.vTau vTau_le_OmegaIn z hz1 hz2

#print axioms vTau_le_OmegaIn
#print axioms vTau_moment332

end LambertDigits.Collision
