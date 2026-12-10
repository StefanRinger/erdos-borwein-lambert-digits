import LambertDigits.Resonance.ZeroBlocks.Assumptions
import LambertDigits.Resonance.ZeroBlocks.Exponential
import LambertDigits.Resonance.ZeroBlocks.Normality

/-! # Closing the quantitative and normality implications

The arithmetic assembly of Section is kept as a named contract. The
exponential absorption and the contradiction to ordinary normality are
proved here with the actual word-frequency definition.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.ZeroBlocks

/-- Step 6: remove the fixed prefactor and the relative error. -/
theorem zero_block_input_of_bound (h : resonanceBound) : zeroBlockInput := by
  intro c r t hc hr ht g hg ε hε
  obtain ⟨A, hA, err, herr, hbound⟩ := h c r t hc hr ht g hg ε hε
  have htwo := eventual_exp_lower_of_relative_error hε hA err
    (fun L => lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L))
    herr (hbound.mono fun L hL => hL.1)
  have hone : ∀ᶠ L : ℕ in atTop,
      (∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L) := by
    by_cases hg0 : ∀ n : ℕ, 0 < n → 0 ≤ g n
    · have hh := eventual_exp_lower_of_relative_error hε hA err
        (fun L => lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L))
        herr (hbound.mono fun L hL => hL.2 hg0)
      exact hh.mono fun L hL _ => hL
    · exact Eventually.of_forall (fun L hn => (hg0 hn).elim)
  exact Filter.eventually_atTop.mp (htwo.and hone)

/-- Discharges the normality comparison contract. -/
theorem normality_comparison : normalityComparison := by
  intro B hB α hα L hL
  exact normal_lowerFrequency_zeroEvent_le hB hL hα

/-- Discharges the exponential comparison contract. -/
theorem exponential_comparison_property : exponentialComparison := by
  intro B hB d hd
  exact exponential_comparison hB hd

end LambertDigits.Resonance.ZeroBlocks
