import LambertDigits.MultiValue.Model.Resonant.Approximation
import LambertDigits.MultiValue.Model.Resonant.Representation
import LambertDigits.MultiValue.Model.Support
import LambertDigits.Resonance.ZeroBlocks.Exponential
import LambertDigits.Resonance.ZeroBlocks.Normality
import LambertDigits.Resonance.ZeroBlocks.RealScales

/-! # Resonant zero blocks for the divergence coefficient class -/

noncomputable section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Resonance.ZeroBlocks

/-- natural scales with one length threshold for actual signed and nonnegative coefficients.
-/
theorem theoremZero_nat {c r t : ℕ} (d : Data c r) (hc : 2 ≤ c) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) := by
  obtain ⟨A, hA, err, herr, hbound⟩ := zeroApproximation d t hc ht g hg ε hε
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
/-- the exact conclusion for genuine multi-value data.
-/
theorem theoremZero 
    {c r t : ℕ} (d : Data c r) (hc : 2 ≤ c) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
        realLowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          realLowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)) := by
  simpa only [realLowerFrequency_eq] using theoremZero_nat d hc ht hg hε

/-- the exact conclusion for genuine multi-value data.
-/
theorem notNormalOfSupport 
    {c r t : ℕ} (d : Data c r) (hc : 2 ≤ c) (ht : 1 ≤ t)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hδ : supportDensity g < Real.log (c ^ t : ℕ)) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) := by
  have hB : 2 ≤ c ^ t := le_trans hc (Nat.le_pow (by omega))
  obtain ⟨ε, hε, hlarge⟩ := exponential_comparison hB hδ
  obtain ⟨Lε, hLε⟩ := theoremZero_nat d hc ht hg hε
  obtain ⟨L, hL, hL1, hgap⟩ :=
    ((eventually_ge_atTop Lε).and ((eventually_ge_atTop 1).and hlarge)).exists
  intro hnormal
  exact (not_lt_of_ge ((hLε L hL).1.trans
    (normal_lowerFrequency_zeroEvent_le hB hL1 hnormal))) hgap

/-- the exact conclusion for genuine multi-value data.
-/
theorem notNormalOfBaseThree 
    {c r t : ℕ} (d : Data c r) (hc : 2 ≤ c) (ht : 1 ≤ t)
    (hB : 3 ≤ c ^ t) {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (seriesValue (c ^ t) g) :=
  notNormalOfSupport d hc ht hg ((supportDensity_le_one g).trans_lt (one_lt_log_of_three_le hB))

#print axioms theoremZero
#print axioms notNormalOfBaseThree

end LambertDigits.MultiValue.Model.Resonant
