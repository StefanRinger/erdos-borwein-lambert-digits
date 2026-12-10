import LambertDigits.Foundations.Analytic.PaperParameterUniform
import LambertDigits.Foundations.Analytic.PaperCappedLabels
import LambertDigits.Foundations.Analytic.SignedPrefixBounds

/-! Uniform literal the corresponding statement on every real scale.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-capped-decomposition (Equation C.10), all recorded
bounds, the exact Q-periodicity, and both original one-point identities
hold together on the literal simultaneous good event at every real scale. -/
theorem paperCappedDecompositionUniform :
    ∀ᶠ X : ℝ in atTop,
      Function.Periodic (paperCappedPrimeRecord d X) (LambertDigits.Arithmetic.Model.PaperParameter.Q X) ∧
      (∀ m : ℕ, 0 ≤ ((paperCappedPrimeRecord d X m).1 : ℝ) ∧
        ((paperCappedPrimeRecord d X m).1 : ℝ) ≤ d.initialExponent + d.C * w X) ∧
      (∀ r : ℕ, Function.Periodic (paperCappedLabel d r X) (LambertDigits.Arithmetic.Model.PaperParameter.Q X)) ∧
      ∀ u ∈ Set.Icc (sqrt X) X, ∀ n ∈ LambertDigits.Arithmetic.Model.sample u,
        paperGlobalGood X u n → ∀ b : ℤ, b.natAbs ≤ H X →
        d.unitMark (signedSource n b) = (paperCappedPrimeRecord d X (signedSource n b)).2 ∧
        d.exponent (signedSource n b) = t *
          (windowCount (middleActiveWindow d.factors.P₀ X u) (signedSource n b) +
            paperUpperActiveCount d.factors.P₀ X u (signedSource n b)) +
          (paperCappedPrimeRecord d X (signedSource n b)).1 ∧
        ∀ r : ℕ, paperCappedLabel d r X (signedSource n b) =
          (d.unitMark (signedSource n b),
           ((d.exponent (signedSource n b) : ℤ) - (r : ℤ) * signedSource n b) % t) := by
  filter_upwards [paperParametersUniform d, eventually_H_le_sqrt] with X hp hH
  refine ⟨paperCappedPrimeRecordPeriodic d X,
    fun m => paperCappedPrimeRecordBounds d X m hp.1,
    fun r => paperCappedLabelPeriodic d r X hp.2.1, ?_⟩
  intro u hu n hn hg b hb
  have hpos := (signedSourceDyadicPrefix ((sqrt_nonneg X).trans hu.1)
    (hH.trans hu.1) hb hn).1
  have hm : signedSource n b ≠ 0 := by
    unfold signedSource
    omega
  have hpoint := paperCappedSourceIdentities d hm (hg b hb) hp.1 (hp.2.2.2 u hu).1
  exact ⟨hpoint.1, hpoint.2,
    fun r => paperCappedLabelEqOriginal d r hm (hg b hb) hp.1 (hp.2.2.2 u hu).1⟩

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperCappedDecompositionUniform
