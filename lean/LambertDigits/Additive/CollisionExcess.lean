import LambertDigits.Additive.Collision

/-! # The complete dilation excess for additive collisions

The three elementary LambertDigits.Additive.Model declarations give the
collision excess; no logarithmic scale-selection endpoint is imported.
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped BigOperators Topology

namespace LambertDigits.Additive.Model

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the unchanged full excess. -/
def excessF (f : ℕ → ℕ) (Y : ℝ) : ℝ :=
  dilationMean (fun u => max 0 (C_f f u - 1 / 2)) Y

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the full dilation sum. -/
theorem excess_f_eq (f : ℕ → ℕ) (Y : ℝ) :
    excessF f Y =
      (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y,
        max 0 (C_f f ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d) - 1 / 2)) /
          ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ) := rfl

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), positivity of the excess. -/
theorem excess_f_nonneg (f : ℕ → ℕ) (Y : ℝ) : 0 ≤ excessF f Y :=
  dilation_mean_nonneg (fun _ => le_max_left _ _) Y

end LambertDigits.Additive.Model

namespace LambertDigits.Additive
open LambertDigits.Additive.Model

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the tame full excess
vanishes at every real scale without selecting a scale set. -/
theorem tameCollisionExcessTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    Tendsto (excessF f) atTop (𝓝 0) := by
  have hpos : Tendsto (fun u : ℝ => max 0 (C_f f u - 1 / 2)) atTop (𝓝 0) := by
    simpa only [sub_self, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ))).max
        ((tameCollisionTendsto hAS hf hz).sub_const (1 / 2))
  exact LambertDigits.Correlation.Natural.dilation_mean_tendsto_zero hpos

end LambertDigits.Additive

#check @LambertDigits.Additive.tameCollisionExcessTendsto
#print axioms LambertDigits.Additive.Model.excess_f_eq
#print axioms LambertDigits.Additive.Model.excess_f_nonneg
#print axioms LambertDigits.Additive.tameCollisionExcessTendsto
