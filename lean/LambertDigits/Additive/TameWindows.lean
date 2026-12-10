import LambertDigits.Additive.PoissonModel
import LambertDigits.Additive.Model.TameCharPositions
import LambertDigits.Foundations.Canonical.Poisson_Hits.Undilation
import LambertDigits.Poisson.Hits.VectorSelection

/-! # Complete tame additive Poisson windows at every real scale

The general characteristic restoration theorem for tame additive Poisson windows.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive.Model
open TameModel

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused restoration of
the actual characteristic windows from the full positive excess. -/
theorem characteristic_f_on {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Ys : Set ℝ) (hex : Tendsto (excessF f) (atTop ⊓ 𝓟 Ys) (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (test_f f R theta))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta)) := by
  have hmodel := model_window_f_from_excess hf C hC1 hC
    inf_le_left hex R hR (fun _ => theta)
  have hrestore := dilation_error_f_tendsto hf C hC1 hC inf_le_left
    (poissonModelFamily f C)
    ((poisson_model_family_eventually f C).filter_mono inf_le_left) R hR theta hmodel
  exact undilation_on (test_f f R theta) (fun m => (norm_test_f f R theta m).le)
    Ys (LambertDigits.Digits.Laws.poissonMinus R theta) hrestore

end LambertDigits.Additive.Model

namespace LambertDigits.Additive
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), all finite Poisson windows
for a tame additive function on the complete real scale filter. -/
theorem tameWindows (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    windowPoissonOn (LambertDigits.Additive.Model.H f) Set.univ := by
  obtain ⟨C, hC1, hC⟩ := hz
  have hex : Tendsto (excessF f) (atTop ⊓ 𝓟 Set.univ) (𝓝 0) := by
    simpa only [Filter.principal_univ, inf_top_eq] using
      tameCollisionExcessTendsto hAS hf ⟨C, hC1, hC⟩
  intro R hR theta
  change Tendsto (LambertDigits.Digits.Laws.scaleMean (test_f f R theta))
    (atTop ⊓ 𝓟 Set.univ) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta))
  exact characteristic_f_on hf C hC1 hC Set.univ hex R (by omega) theta

end LambertDigits.Additive

#check @LambertDigits.Additive.Model.characteristic_f_on
#check @LambertDigits.Additive.tameWindows
#print axioms LambertDigits.Additive.Model.characteristic_f_on
#print axioms LambertDigits.Additive.tameWindows
