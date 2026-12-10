import LambertDigits.Partial.OriginalArcBounds
import LambertDigits.Partial.OriginalClassCorrelations
import LambertDigits.Partial.ActivePhaseTest

/-!
# Uniform high frequencies on all arcs of the original marked pair sum

The actual original class, exponent and initial factors are unchanged.
Only the arithmetic progression modulus is one.  The t arc Jacobians
cancel their count, and the number of positive gaps is H.
-/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-high-bound (Equation C.6; Theorem),
nonhalf AS makes the original marked high contribution uniformly vanish,
with the threshold before all original class moduli and representatives.
-/
theorem partialOriginalHighFrequencyUniform (hAS : TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r R γ : ℕ,
      γ < (c ^ r) ^ R → Nat.Coprime γ c → ∀ u : ℝ,
        Real.sqrt X ≤ u → u ≤ X → ‖originalArcHighContribution d r R γ X u‖ ≤ ε := by
  obtain ⟨error, herror, hdecay, X₀, _hX₀, hsource⟩ :=
    partialOriginalMarkCorrelationDecay d hAS hhalf
  have hlim : Tendsto (fun X => 2 * (lambda X ^ (2 : ℕ) * error X)) atTop (𝓝 0) := by
    simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, mul_zero] using hdecay.const_mul 2
  filter_upwards [eventually_ge_atTop X₀, lambda_tendsto.eventually_gt_atTop 0,
    eventually_H_le_two_sq, hlim.eventually (ge_mem_nhds hε)] with X hX hl hH hsmall
  intro r R γ hγlt hγ u hu huX
  have hHradius : (H X : ℝ) ≤ shortGapRadius X := by
    exact hH.trans (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, shortGapRadius] using
      (Nat.le_ceil (2 * lam X ^ (2 : ℕ))))
  apply (originalArcHighContributionBound d r R γ hl (herror X) ?_).trans
    ((mul_le_mul_of_nonneg_right hH (herror X)).trans (by nlinarith [hsmall]))
  intro θ hθ b hb
  have hθneg : DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) (-θ * t) := by
    intro k
    have he : -θ * (t : ℝ) - (k : ℝ) = -(θ * t - ((-k : ℤ) : ℝ)) := by push_cast; ring
    rw [he, abs_neg]
    exact highFrequencyHalfThreshold hl.le hθ (-k)
  have hzero : |((0 : ℤ) : ℝ)| ≤ shortGapRadius X := by
    simpa only [Int.cast_zero, abs_zero, shortGapRadius] using
      (Nat.cast_nonneg (⌈2 * lam X ^ (2 : ℕ)⌉₊) : (0 : ℝ) ≤ _)
  have hb' := mem_Icc.mp hb
  have hbgap : |((b : ℤ) : ℝ)| ≤ shortGapRadius X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hb'.2 : (b : ℝ) ≤ H X).trans hHradius
  have hneq : (0 : ℤ) ≠ (b : ℤ) := by exact_mod_cast (by omega : (0 : ℕ) ≠ b)
  rw [originalPairPhaseMeanCorrelation d hγlt hγ, norm_mul, norm_ePhase, one_mul]
  exact hsource X hX (r * R) (originalClassUnit d r R γ hγ)
    (originalClassUnit d r R γ hγ) (-θ) θ hθneg 0 0 b hneq hzero hbgap u hu huX

/-- Paper: prop:half-import (Proposition E.16(i)) and eq:res-high-bound
(Equation C.6; Theorem), the same original high sum in
the half case under the literal eventual mismatch condition.
-/
theorem halfOriginalHighFrequencyUniform (hHalf : HalfPolynomialCorrelationSource) :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t),
      d.factors.κ₀ = (1 / 2 : ℝ) → ∀ A' : ℝ, 1 ≤ A' →
      (∀ᶠ X : ℝ in atTop,
        C_AS * Real.log (lam X) ≤ halfMismatch d.factors.P₀ A' X) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ r R γ : ℕ,
        γ < (c ^ r) ^ R → Nat.Coprime γ c → ∀ u : ℝ,
          Real.sqrt X ≤ u → u ≤ X → ‖originalArcHighContribution d r R γ X u‖ ≤ ε := by
  obtain ⟨C_AS, hC, error, herror, hdecay, hsource⟩ :=
    halfOriginalMarkCorrelationDecay hHalf
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hhalf A' hA' hDelta ε hε
  obtain ⟨X₀, _hX₀, hsource⟩ := hsource d hhalf A' hA'
  have hlim : Tendsto (fun X => 2 * (lambda X ^ (2 : ℕ) * error X)) atTop (𝓝 0) := by
    simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, mul_zero] using hdecay.const_mul 2
  filter_upwards [eventually_ge_atTop X₀, hDelta, lambda_tendsto.eventually_gt_atTop 0,
    eventually_H_le_two_sq, hlim.eventually (ge_mem_nhds hε)] with X hX hDeltaX hl hH hsmall
  intro r R γ hγlt hγ u hu huX
  have hHradius : (H X : ℝ) ≤ shortGapRadius X := by
    exact hH.trans (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, shortGapRadius] using
      (Nat.le_ceil (2 * lam X ^ (2 : ℕ))))
  apply (originalArcHighContributionBound d r R γ hl (herror X) ?_).trans
    ((mul_le_mul_of_nonneg_right hH (herror X)).trans (by nlinarith [hsmall]))
  intro θ hθ b hb
  have hθneg : DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) (-θ * t) := by
    intro k
    have he : -θ * (t : ℝ) - (k : ℝ) = -(θ * t - ((-k : ℤ) : ℝ)) := by push_cast; ring
    rw [he, abs_neg]
    exact highFrequencyHalfThreshold hl.le hθ (-k)
  have hzero : |((0 : ℤ) : ℝ)| ≤ shortGapRadius X := by
    simpa only [Int.cast_zero, abs_zero, shortGapRadius] using
      (Nat.cast_nonneg (⌈2 * lam X ^ (2 : ℕ)⌉₊) : (0 : ℝ) ≤ _)
  have hb' := mem_Icc.mp hb
  have hbgap : |((b : ℤ) : ℝ)| ≤ shortGapRadius X := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hb'.2 : (b : ℝ) ≤ H X).trans hHradius
  have hneq : (0 : ℤ) ≠ (b : ℤ) := by exact_mod_cast (by omega : (0 : ℕ) ≠ b)
  rw [originalPairPhaseMeanCorrelation d hγlt hγ, norm_mul, norm_ePhase, one_mul]
  exact hsource X hX hDeltaX (r * R) (originalClassUnit d r R γ hγ)
    (originalClassUnit d r R γ hγ) (-θ) θ hθneg 0 0 b hneq hzero hbgap u hu huX

end LambertDigits.Partial
