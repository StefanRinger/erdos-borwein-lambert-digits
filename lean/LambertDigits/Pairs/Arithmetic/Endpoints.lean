import LambertDigits.Pairs.Arithmetic.OriginalCountingLaws
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceLower
import LambertDigits.Pairs.Arithmetic.NaturalResonance

/-! # The complete marked counting and natural-frequency endpoints
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: prop:arith-interface (Proposition 3.3).
The three original marked clauses, including the weaker signed mean
criterion and an arbitrary unchanged set of real scales. -/
def ArithmeticCountingInterface {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) : Prop :=
  d.lowerBounds r ∧
  (∀ R : ℕ, 0 < R → ∀ Ys : Set ℝ,
    Tendsto (d.paperExcess r R) (atTop ⊓ 𝓟 Ys) (𝓝 0) →
      OriginalJointCountingLaw d r R (atTop ⊓ 𝓟 Ys)) ∧
  (∀ R : ℕ, 0 < R → ∀ Ys : Set ℝ,
    limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) (atTop ⊓ 𝓟 Ys) ≤ 0 →
      OriginalJointCountingLaw d r R (atTop ⊓ 𝓟 Ys))

/-- Paper: prop:arith-interface (Proposition 3.3).
All marked clauses hold for every positive activity, including one half.
Only the explicit pair premises of part (ii) are conditional. -/
theorem arithmeticCountingInterface {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r) :
    ArithmeticCountingInterface d r :=
  ⟨arithmeticCountingLowerBounds d r hr,
    fun R hR Ys hex => markedCountingLawsOnScales d r R hr hR Ys hex,
    fun R hR Ys hu => markedCountingLawsOnScalesOfSignedMean d r R hr hR Ys hu⟩

/-- Paper: prop:arith-interface (Proposition 3.3), fully active data.
The original pure coefficients, exponent, marks and model are unchanged. -/
theorem fullyActiveArithmeticCountingInterface {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (r : ℕ) (hr : 0 < r) :
    ArithmeticCountingInterface (fullyActiveData d) r :=
  arithmeticCountingInterface (fullyActiveData d) r hr

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
All original phase-conditioned hitting and circle laws, both natural
word-frequency clauses and the sign reflection are retained together.
-/
theorem naturalCollisionFrequencies {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r)
    (hex : ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    (∀ R : ℕ, 0 < R → OriginalJointCountingLaw d r R atTop) ∧
    d.allScaleLaw r ∧ d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r := by
  refine ⟨?_, naturalConditionalResonance d r hr hex⟩
  intro R hR
  exact ⟨markedCountingPhaseLaw d r R hr hR le_rfl (hex R hR),
    markedCountingMixtureLaw d r R hr hR le_rfl (hex R hR)⟩

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The literal aggregate cumulative limsup bound alone gives the complete
original hitting, circle and natural word conclusions.
-/
theorem naturalCollisionFrequenciesFromUpper {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r : ℕ) (hr : 0 < r)
    (hupper : ∀ R : ℕ, 0 < R →
      limsup (fun X : ℝ => ((d.totalCumulativePairs r R X / X : ℝ) : EReal)) atTop ≤
        (d.totalCollisionConstant r R : EReal)) :
    (∀ R : ℕ, 0 < R → OriginalJointCountingLaw d r R atTop) ∧
    d.allScaleLaw r ∧ d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  naturalCollisionFrequencies d r hr
    (fun R hR => markedExcessTendstoOfCumulativeUpper d r R hr (hupper R hR))

/-- Paper: cor:res-natural-conditional (Corollary 3.10), fully active data.
-/
theorem fullyActiveNaturalCollisionFrequencies {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (r : ℕ) (hr : 0 < r)
    (hex : ∀ R : ℕ, 0 < R →
      Tendsto ((fullyActiveData d).paperExcess r R) atTop (𝓝 0)) :
    (∀ R : ℕ, 0 < R → OriginalJointCountingLaw (fullyActiveData d) r R atTop) ∧
    (fullyActiveData d).allScaleLaw r ∧ (fullyActiveData d).naturalWordLaw r ∧
      (fullyActiveData d).unrestrictedNaturalWordLaw r :=
  naturalCollisionFrequencies (fullyActiveData d) r hr hex

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.arithmeticCountingInterface
#print axioms LambertDigits.Pairs.Arithmetic.naturalCollisionFrequencies
#print axioms LambertDigits.Pairs.Arithmetic.naturalCollisionFrequenciesFromUpper
