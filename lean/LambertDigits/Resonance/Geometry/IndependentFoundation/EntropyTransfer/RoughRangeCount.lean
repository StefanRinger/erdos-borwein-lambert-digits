import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedPrimeTails
import Mathlib.Data.Nat.ModEq

/-! Counting a residue class in an initial interval of natural numbers. -/
namespace LambertDigits.Digits.Foundation.EntropyTransfer
open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

theorem range_modEq_card_error {q : ℕ} (hq : 0 < q) (m a : ℕ) :
    |(((range m).filter (fun h => Nat.ModEq q h a)).card : ℝ)-(m : ℝ)/q| ≤ 1 := by
  have hc := Nat.count_modEq_card m hq a
  rw [Nat.count_eq_card_filter_range] at hc
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmod : ((m%q : ℕ) : ℝ)/(q : ℝ) < 1 := by
    apply (div_lt_one hqr).mpr
    exact_mod_cast Nat.mod_lt m hq
  have hmod0 : (0 : ℝ) ≤ ((m%q : ℕ) : ℝ)/(q : ℝ) := by positivity
  have hd : (m : ℝ)/(q : ℝ) = ((m/q : ℕ) : ℝ)+((m%q : ℕ) : ℝ)/(q : ℝ) := by
    apply (div_eq_iff hqr.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ hqr.ne']
    exact_mod_cast (show m = m/q*q+m%q by simpa only [Nat.mul_comm] using (Nat.div_add_mod m q).symm)
  rw [hc,hd]
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

end
end LambertDigits.Digits.Foundation.EntropyTransfer
