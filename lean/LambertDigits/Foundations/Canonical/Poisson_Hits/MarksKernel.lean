import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksPairBound
import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsTauFirst

/-!
# The completed marked model-window theorem

The prescribed density is the established elementaryMarkDensity.
The first moment and the factor-two pair transfer are concrete theorems.
The S-W core is used directly; its window contract is not an assumption.
The scale filter remains unchanged throughout.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Joint marked model windows from the full positive collision excess.
The conditional absolute errors are averaged. -/
theorem tau_window_error_tendsto
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) l (𝓝 0))
    (theta : ℝ → Fin (R * TauArray.G R) → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => tauWindowFamily Y R)
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) (theta Y)) l (𝓝 0) :=
  tau_window_error_tendsto_moments hBudget hProjektion
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR hl F hF
    (tau_weighted_first_moment R hR hl F hF)
    (tau_model_positive_pair_error LambertDigits.Digits.Laws.elementaryMarkDensity R hR hl F hF hex) theta

/-- Lemma produces the actual model family. No additional realization,
moment, pair or window assumption remains.
-/
theorem tau_model_window_from_excess
    (h26 : modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) l (𝓝 0))
    (theta : ℝ → Fin (R * TauArray.G R) → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (tauModelFamily Y R hR))
      (fun _ => tauWindowFamily Y R)
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) (theta Y)) l (𝓝 0) :=
  tau_window_error_tendsto hBudget hProjektion R hR hl
    (fun Y => tauModelFamily Y R hR)
    ((tau_model_family_eventually h26 R hR).filter_mono hl) hex theta

#print axioms tau_window_error_tendsto
#print axioms tau_model_window_from_excess

end LambertDigits.Poisson.Hits
