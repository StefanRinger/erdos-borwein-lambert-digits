import LambertDigits.Normality.Divergence.ExponentialParameters
import LambertDigits.Normality.Divergence.Exponential.Model
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedAPSeriesNormality
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-!
# Concrete remaining inputs for the divergence-class exponential argument

These are propositions used as explicit theorem parameters, never axioms.
They concern the actual signed coefficient series, the literal active scales,
and finite arithmetic-progression samples. No normality conclusion is hidden
in their definitions. All three arithmetic contracts below now have closed providers;
their definitions remain for the explicit audit trail of the construction.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: lem:tail (Lemma F.5), the actual common exceptional event for
    all dilations in the retained block. The residue parameter is intentionally
    irrelevant to the event; its probability is averaged on the real AP classes. -/
def actualCommonTailEvent {a : ℕ} (d : MStarDataDiv a) (B : ℕ)
    (g : ℕ → ℤ) (Y _r n : ℕ) : Prop :=
  ∃ e : ↥(Finset.Ioc (d.dilationNat Y / 2) (d.dilationNat Y)),
    1 / (B : ℝ) ^ d.wordLengthNat Y ≤
      |LambertDigits.Digits.Foundation.EntropyTransfer.signedSeriesFarTail g B
        (LambertDigits.Digits.Foundation.EntropyTransfer.ceilIndex e n) (d.truncationLengthNat B Y)|

/-- Paper: lem:tail (Lemma F.5), probability contract for the
    concrete common event. The provider activeCommonTailInput is now proved in CommonTail. -/
def ActiveCommonTailInput : Prop :=
  ∀ {a B : ℕ} (d : MStarDataDiv a), 2 ≤ B →
    ∀ (g : ℕ → ℤ), (∀ n : ℕ, 0 < n → g n = d.coeff n) →
      Tendsto (fun Y : ℕ => LambertDigits.Digits.Foundation.EntropyTransfer.averageAPBadProbability
        (actualCommonTailEvent d B g Y) (d.activeSampleSizeNat Y) (d.modulusNat Y))
        atTop (nhds 0)

/-- Paper: thm:I (Theorem 5.1), explicit actual arithmetic truncation
    entropy estimate. It is the real signed word entropy, not a model law.
    The closed provider actualTruncationEntropyInput is in Exponential.ActualEntropy. -/
def ActualTruncationEntropyInput : Prop :=
  ∀ {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    (g : ℕ → ℤ), (∀ n : ℕ, 0 < n → g n = d.coeff n) →
    LambertDigits.Resonance.Geometry.Converse.HasFiniteType (LambertDigits.Resonance.Geometry.Converse.logRatio a B) →
      Tendsto (fun Y : ℕ => LambertDigits.Digits.Foundation.EntropyTransfer.averageAPSignedTruncatedCeilingDeficit
        (by omega : 0 < B) g (d.wordLengthNat Y) (d.truncationLengthNat B Y)
        (d.dilationNat Y) (d.activeSampleSizeNat Y) (d.modulusNat Y)) atTop (nhds 0)

/-- Paper: par:orders, isolated geometric contract.
    Both estimates have the closed provider exponentialGeometryInput.
-/
def ExponentialGeometryInput : Prop :=
  ∀ {a : ℕ} (d : MStarDataDiv a),
    Tendsto (fun Y : ℕ => (d.wordLengthNat Y : ℝ) / (Y : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun Y : ℕ => (d.modulusNat Y : ℝ) / (d.activeSampleSizeNat Y : ℝ))
        atTop (nhds 0)

/-- Paper: thm:I (Theorem 5.1), named local-atom contract on the same
    actual finite code and full Poisson law used in the arithmetic assembly. -/
def LocalAtomInput {a : ℕ} {d : MStarDataDiv a}
    (C : Exponential.ModelData d) {B : ℕ} (hB : 0 < B) : Prop :=
  C.LocalAtoms hB

/-- Paper: thm:I (Theorem 5.1), named coverage contract for the
    actual selected cards and their explicit arithmetic coupling. -/
def CardCoverageInput {a : ℕ} {d : MStarDataDiv a}
    (C : Exponential.ModelData d) (B : ℕ) : Prop := C.CardCoverage B

end LambertDigits.Normality.Divergence
