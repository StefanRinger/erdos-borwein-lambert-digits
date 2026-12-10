import LambertDigits.Partial.OriginalArcHighFrequency
import LambertDigits.Partial.OriginalLowUpper

/-! # The original pair upper condition for partial activity

The low contribution is completely proved for every original datum.
The high contribution uses the existing AS correlation input, and the
far contribution uses the proved full-Omega moment. Both branches end
at the paper's original positive excess, on every real scale.
-/

noncomputable section
open Filter Finset LambertDigits.Collision LambertDigits.Correlation.Interface
open scoped Classical Topology BigOperators

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the original U-class
positive excess at every real scale when kappa differs from one half.
The existing AS input is the only analytical provider and is discharged
in the assembly layer.
-/
theorem partialOriginalPaperExcess (hAS : TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (r : ℕ) (hr : 0 < r) :
    ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0) := by
  intro R _hR
  apply originalPaperExcessTendstoOfLowHigh d hr R
  · intro γ _hγ ε hε
    exact originalArcLowRealUniform d hr R γ ε hε
  · intro γ hγ ε hε
    obtain ⟨hγrange, hγcop⟩ := Finset.mem_filter.mp hγ
    have hγlt : γ < (c ^ r) ^ R := Finset.mem_range.mp hγrange
    filter_upwards [partialOriginalHighFrequencyUniform d hAS hhalf ε hε] with X hX
    intro u hu
    exact hX r R γ hγlt hγcop u hu.1 hu.2

/-- Paper: thm:res-partial (Theorem 3.19(ii)) and prop:half-import
(Proposition E.16(i)), the original U-class positive excess in the half
case. The absolute mismatch constant precedes all original data, base
powers and retained class moduli.
-/
theorem halfOriginalPaperExcess (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      d.factors.κ₀ = (1 / 2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
      (∀ᶠ X : ℝ in atTop,
        C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
      ∀ r : ℕ, 0 < r → ∀ R : ℕ, 0 < R →
        Tendsto (d.paperExcess r R) atTop (𝓝 0) := by
  obtain ⟨C_AS, hC, hHigh⟩ := halfOriginalHighFrequencyUniform hHalf
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hhalf A' hA' hDelta r hr R _hR
  apply originalPaperExcessTendstoOfLowHigh d hr R
  · intro γ _hγ ε hε
    exact originalArcLowRealUniform d hr R γ ε hε
  · intro γ hγ ε hε
    obtain ⟨hγrange, hγcop⟩ := Finset.mem_filter.mp hγ
    have hγlt : γ < (c ^ r) ^ R := Finset.mem_range.mp hγrange
    filter_upwards [hHigh d hhalf A' hA' hDelta ε hε] with X hX
    intro u hu
    exact hX r R γ hγlt hγcop u hu.1 hu.2

end LambertDigits.Partial
