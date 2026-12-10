import LambertDigits.Foundations.Analytic.RealCellProtocol
import LambertDigits.Foundations.Analytic.RealCellCenters
import LambertDigits.Foundations.Analytic.RealActiveReadWindow
import LambertDigits.Foundations.Analytic.RealAPPrimeMeans

/-! Literal formulation of the corresponding statement on the original real source.
The protocol is the existing bottom/reserve protocol evaluated on its
actual Ecap member cells. Both full field marginals are fixed, while
the joint law is otherwise arbitrary.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Averages
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:coverage (Lemma F.18), the literal unnormalized
coverage conclusion at one real scale. The displayed probability space
may depend on the residue; no independence or preferred coupling is used.
Every existence witness below is only a proved parameter admissibility fact.
-/
def RealActiveCoverageAt {a : ℕ} (data : MStarDataDiv a) {angle : ℝ}
    (hangle : 0 < angle) (κ Cpad ε Y : ℝ) : Prop :=
  let D := data.activeDilation Y
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let N := data.activeSampleSize Y
  let P := data.activeWindowPrimes Y
  let μ := data.activeWindowMass Y
  let b := realActiveVarianceCenter data Y
  let L := RealCoverage.wordLength data.activeScale Y
  let J := RealCoverage.readLength data.activeScale Cpad Y
  let H := poissonCellHeight μ
  let L0 := RealCoverage.tolerance data.activeScale Y
  let k := atomGap (a : ℝ) κ H L0
  let τ := RealCoverage.reserveThreshold data.activeScale data.activeWindowMass angle Y
  let T := realCellReadWindow D J
  ∃ (hN : 2 * (Q : ℝ) ≤ N) (hμ : 0 ≤ μ) (hbμ : (b : ℝ) < μ) (hH : 0 < H),
    ∀ Ω : Fin Q → Type, ∀ p : (s : Fin Q) → Ω s → ℝ,
      (∀ s ω, 0 ≤ p s ω) → (∀ s, HasSum (p s) 1) →
      ∀ W : (s : Fin Q) → Ω s → (↥T → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D),
      (∀ s w, weightedPushforward (p s) (W s) w =
        (realAPSample N Q s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).law
          (Pisot.signedPaperRemainderField data D P Q T s.val) w) →
      ∀ Z : (s : Fin Q) → Ω s → (↥T → ℕ),
      (∀ s x, weightedPushforward (p s) (Z s) x =
        poissonProductWeight (fun _ : ↥T => μ) x) →
      (1 - ε) * (Fintype.card ↥(Ioc (D / 2) D) : ℝ) * (L : ℝ) * angle ≤
        uniformMean (fun s : Fin Q => ∑' ω : Ω s, p s ω *
          ∑ r : ↥(Ioc (D / 2) D),
            (realRowPivotCount data s.val hangle hμ (realActiveVarianceCenterNonneg data Y)
              hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y)
              (W s ω) L0 k τ (Z s ω) r.property : ℝ)) * (k + L0 : ℕ)

end LambertDigits.Foundations.Analytic
