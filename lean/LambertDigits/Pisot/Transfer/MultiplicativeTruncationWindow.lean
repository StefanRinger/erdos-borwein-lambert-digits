import LambertDigits.Pisot.Transfer.MultiplicativeTruncationSource
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSigned

/-! # Positivity and range of every coefficient in the signed model window -/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

/-- Uniform over the entire signed coefficient window, not merely over
the row offsets which are eventually read by the frame. -/
theorem eventually_multiplicative_shifts_arithmetic_bounds {η c : ℝ}
    (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ s ∈ range (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)),
      ∀ t ∈ multiplicativeShifts η c Y,
        ∀ n ∈ apClass (multiplicativeN Y) (LambertDigits.Foundations.Entropy.frameworkModulus (multiplicativeD Y)) s,
          2 ≤ (n : ℤ) + t ∧ signedArithmeticValue n t ≤ 3 * multiplicativeN Y := by
  filter_upwards [eventually_multiplicative_cut_lengths hη hc,
    multiplicative_d_tendsto.eventually_ge_atTop 1] with Y hlen hD
  intro s _ t ht n hn
  have hnrange := mem_Ioc.mp (mem_filter.mp hn).1
  have hleft : (multiplicativeH η c Y + 1) * multiplicativeD Y + 1 ≤ multiplicativeN Y := by
    have hh : multiplicativeH η c Y + 2 ≤ Y := by omega
    have hm := Nat.mul_le_mul_left (multiplicativeD Y) hh
    dsimp [multiplicativeN]
    nlinarith
  have hright : multiplicativeD Y *
      (multiplicativeEll Y + multiplicativeH η c Y + 1) ≤ multiplicativeN Y := by
    exact Nat.mul_le_mul_left _ (by omega)
  have htlo := (mem_Icc.mp ht).1
  have hthi := (mem_Icc.mp ht).2
  change -((((multiplicativeH η c Y + 1) * multiplicativeD Y : ℕ) : ℤ)) ≤ t at htlo
  change t ≤ (((multiplicativeD Y *
    (multiplicativeEll Y + multiplicativeH η c Y + 1) : ℕ) : ℤ)) at hthi
  have hnlo : (multiplicativeN Y : ℤ) < n := by exact_mod_cast hnrange.1
  have hnhi : (n : ℤ) ≤ 2 * multiplicativeN Y := by exact_mod_cast hnrange.2
  have hleftZ : (((multiplicativeH η c Y + 1) * multiplicativeD Y : ℕ) : ℤ) + 1 ≤
      multiplicativeN Y := by exact_mod_cast hleft
  have hrightZ : (((multiplicativeD Y *
      (multiplicativeEll Y + multiplicativeH η c Y + 1) : ℕ) : ℤ)) ≤
        multiplicativeN Y := by exact_mod_cast hright
  have htwo : 2 ≤ (n : ℤ) + t := by omega
  refine ⟨htwo, ?_⟩
  have hupper : (n : ℤ) + t ≤ 3 * multiplicativeN Y := by omega
  have hcast := signed_arithmetic_value_cast (show 0 ≤ (n : ℤ) + t by omega)
  omega

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_shifts_arithmetic_bounds
