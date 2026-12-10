import LambertDigits.Additive.PoissonModel
import LambertDigits.Additive.Model.TameCharPositions
import LambertDigits.Foundations.Canonical.Poisson_Hits.Undilation
import LambertDigits.Pairs.Arithmetic.UnmarkedNaturalLaws
import LambertDigits.Pairs.Arithmetic.BigOmegaCounts

/-! # Correlation-free tame-plus Poisson windows on the original scales -/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
Every original tame-plus characteristic window converges on the supplied
filter of scales under its actual excess hypothesis. No AS or correlation
input is used, and the original scale filter is preserved. -/
theorem tamePlusCharacteristicOfExcess {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (excessF f) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m =>
      windowVectorTest theta (fun j => H f (m+(j.val+1)))))
      l (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta)) := by
  obtain ⟨C,hC1,hC⟩ := hz
  have hmodel := model_window_f_from_excess hf C hC1 hC
    hl hex R hR (fun _ => theta)
  have hrestore := dilation_error_f_tendsto hf C hC1 hC hl
    (poissonModelFamily f C)
    ((poisson_model_family_eventually f C).filter_mono hl) R hR theta hmodel
  have hY : Tendsto (fun Y : ℝ => Y) l atTop := tendsto_id.mono_left hl
  have hk := LambertDigits.Probability.dilation_absolute_limit (test_f f R theta)
    (fun m => (norm_test_f f R theta m).le) (fun Y : ℝ => Y)
    LambertDigits.Arithmetic.Model.PaperParameter.D (LambertDigits.Digits.Laws.poissonMinus R theta) hY
    (Eventually.of_forall LambertDigits.Arithmetic.Model.PaperParameter.D_pos) hrestore
  apply hk.congr'
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).filter_mono hl] with Y hY0
  exact LambertDigits.Poisson.Hits.kernel_scales_mean_eq_digits (test_f f R theta) hY0

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
All joint tame-plus windows hold on the same chosen set of scales. -/
theorem tamePlusWindowsOfExcess {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    (Ys : Set ℝ)
    (hex : Tendsto (excessF f) (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    windowPoissonOn (H f) Ys := by
  intro R hR theta
  exact tamePlusCharacteristicOfExcess hf hz inf_le_left hex R (by omega) theta

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), final paragraph.
The actual finite vector of preimage counts converges jointly to
independent Poisson variables on the original selected scale set. -/
theorem tamePlusJointOnScales {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    (Ys : Set ℝ)
    (hex : Tendsto (excessF f) (atTop ⊓ 𝓟 Ys) (𝓝 0))
    {R : ℕ} (rho : Fin R → ℤ) (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift (H f) rho)) (atTop ⊓ 𝓟 Ys)
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  LambertDigits.Poisson.Hits.patterns_poisson_weak (tamePlusWindowsOfExcess hf hz Ys hex) rho hrho

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-plus
extension. The all-scale excess gives actual dyadic and natural words.
-/
theorem tamePlusNaturalWordsOfExcess {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    (hex : Tendsto (excessF f) atTop (𝓝 0)) :
    UnmarkedNaturalWordLaws (H f) := by
  apply naturalWordsOfWindows
  exact tamePlusWindowsOfExcess hf hz Set.univ (by simpa using hex)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the requested
Omega-plus example uses its explicitly defined multiplicity preimage count. -/
theorem bigOmegaPlusWindowsOfExcess (Ys : Set ℝ)
    (hex : Tendsto (excessF ArithmeticFunction.cardFactors)
      (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    windowPoissonOn bigOmegaPlusCount Ys := by
  rw [bigOmegaPlusCountEq]
  exact tamePlusWindowsOfExcess bigOmegaClass bigOmegaTame Ys hex

/-- Paper: cor:res-natural-conditional (Corollary 3.10), the requested
Omega-plus example. All actual joint dyadic and natural frequencies follow
from its original excess, without an external correlation theorem.
-/
theorem bigOmegaPlusNaturalWordsOfExcess
    (hex : Tendsto (excessF ArithmeticFunction.cardFactors) atTop (𝓝 0)) :
    UnmarkedNaturalWordLaws bigOmegaPlusCount := by
  rw [bigOmegaPlusCountEq]
  exact tamePlusNaturalWordsOfExcess bigOmegaClass bigOmegaTame hex

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePlusCharacteristicOfExcess
#print axioms LambertDigits.Pairs.Arithmetic.tamePlusJointOnScales
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaPlusNaturalWordsOfExcess
