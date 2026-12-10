import LambertDigits.Rates.WordDyadic
import LambertDigits.Rates.RateMonotone

/-! # The uniform ordinary-prefix rate at the printed active mass -/

noncomputable section
open Real Filter
open scoped Topology

namespace LambertDigits.Rates

/-- The dyadic conclusion at all real scales implies the actual ordinary
prefix bound for every word length, at `nu = log(A(N)-1)`. -/
theorem prefix_word_rate_of_real_word_rate (a : ℕ → ℕ) {B : ℕ}
    (hB : 2 ≤ B) {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P)
    {C : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ᶠ Y : ℝ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
        C * wordRate (log (LambertDigits.Normality.Divergence.activeMass P Y))) :
    ∀ᶠ N : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |prefixWordFrequency a r N w - 1 / (B : ℝ) ^ r| ≤
        C * wordRate (prefixNu P N) + 5 / sqrt N := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hlocal
  have hsqrt : Tendsto (fun n : ℕ => sqrt (n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (wordRate_prefix_comparison_eventually hP), hsqrt.eventually_ge_atTop Y₀,
    eventually_ge_atTop (1 : ℕ)] with N hmass hN₀ hN
  intro r hr w hw
  apply all_prefix_word_frequencies_of_dyadic a hB hN
    (mul_nonneg hC (wordRate_nonneg (rateMonotonicityThreshold_ge_one.trans hmass.1)))
    ?_ r hr w hw
  intro Y hY hYN k hk v hv
  exact (hY₀ Y (hN₀.trans hY) k hk v hv).trans
    (mul_le_mul_of_nonneg_left (hmass.2 Y hY hYN) hC)

#print axioms prefix_word_rate_of_real_word_rate

end LambertDigits.Rates
