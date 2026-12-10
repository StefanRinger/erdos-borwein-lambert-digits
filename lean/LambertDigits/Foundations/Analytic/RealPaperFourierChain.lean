import LambertDigits.Foundations.Analytic.RealZeroFourierChain

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Digits.Foundation.Resonant
open scoped BigOperators Classical Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: zero:local, the entire Fourier bound for
the literal independent cores of the paper's real source window.
-/
theorem realPaperFourierChain {a : ℕ} (d : MStarDataDiv a)
    (c r t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1≤L) :
    ∀ᶠ N : ℝ in atTop,
      let P := (realPaperWindow d c r t ε η L N).primeWindow d
      let v := bernoulliVariance (fun p => (p:ℝ)⁻¹) P
      activeMass d.P₀ N/2≤v ∧
      (∀θ:ℝ,|θ|≤Real.pi →
        ‖bernoulliCharacteristic (fun p => (p:ℝ)⁻¹) P θ‖ ≤
          Real.exp (-2*v*θ^2/Real.pi^2)) ∧
      sSup (Set.range (bernoulliAtom P)) ≤
        (∫θ in -Real.pi..Real.pi,Real.exp (-2*v*θ^2/Real.pi^2))/(2*Real.pi) ∧
      (∫θ in -Real.pi..Real.pi,Real.exp (-2*v*θ^2/Real.pi^2))/(2*Real.pi)
        ≤1/Real.sqrt v ∧
      1/Real.sqrt v ≤2/Real.sqrt (activeMass d.P₀ N) := by
  have hu : (1:ℝ)≤Parameter.level L := by
    exact_mod_cast (show 1≤Parameter.level L by
      unfold Parameter.level Parameter.order
      exact one_le_pow₀ (one_le_pow₀ hL))
  simpa only [realPaperWindowPrimeWindow,realZeroVariance] using
    realZeroFourierChain d.active_divergence hu

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realPaperFourierChain
