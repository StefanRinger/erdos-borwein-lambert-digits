import LambertDigits.Profiles.Adaptive.PositiveFrameworkCode

/-! # Finite entropy under lossless source and observation coding -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveFramework
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32).
The entropy density of an injectively coded mass is the pushforward
of its original entropy density, including points outside the code image.
-/
theorem entropyDensityEncoded {Ω : Type*} (C : SourceCode Ω) (p : Ω → ℝ) :
    (fun n => -(imageMass p C.encode n) * log (imageMass p C.encode n)) =
      imageMass (fun ω => -(p ω) * log (p ω)) C.encode := by
  funext n
  by_cases hn : ∃ ω, C.encode ω = n
  · obtain ⟨ω,rfl⟩ := hn
    rw [encodedMassAtCode,encodedMassAtCode]
  · have hne : ∀ ω, C.encode ω ≠ n := fun ω h => hn ⟨ω,h⟩
    simp only [imageMass,hne,if_false,tsum_zero,neg_zero,zero_mul]

/-- Paper: prop:positive (Proposition F.32).
Finite entropy is preserved when the observable itself is coded
injectively. This is separate from coding the joint source.
-/
theorem finiteEntropyEncodedObservable {Ω α : Type*} (C : SourceCode α)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α)
    (hX : finiteEntropy p X) :
    finiteEntropy p (fun ω => C.encode (X ω)) := by
  unfold finiteEntropy at hX ⊢
  rw [← pushforwardComposition hs X C.encode,entropyDensityEncoded]
  exact (encodedMassHasSum C hX.hasSum).summable

/-- Paper: prop:positive (Proposition F.32).
Finite entropy is preserved when the whole source is coded and the
same observable is decoded from that common source.
-/
theorem finiteEntropyEncodedSource {Ω α : Type*} (C : SourceCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α)
    (hX : finiteEntropy p X) :
    finiteEntropy (imageMass p C.encode) (fun n => X (C.decode n)) := by
  unfold finiteEntropy at hX ⊢
  rw [pushforwardEncoded C hs X]
  exact hX

/-- Paper: prop:positive (Proposition F.32), injective source coding preserves
an arbitrary real series, including its non-summable convention.
-/
theorem tsumEncoded {Ω : Type*} (C : SourceCode Ω) (p : Ω → ℝ) :
    (∑' n, imageMass p C.encode n) = ∑' ω, p ω := by
  by_cases hp : Summable p
  · exact (encodedMassHasSum C hp.hasSum).tsum_eq
  · have hcoded : ¬ Summable (imageMass p C.encode) := by
      intro h
      apply hp
      exact (h.comp_injective C.leftInverse.injective).congr
        (fun ω => encodedMassAtCode C p ω)
    rw [tsum_eq_zero_of_not_summable hcoded, tsum_eq_zero_of_not_summable hp]

/-- Paper: prop:positive (Proposition F.32), coding the complete remainder
observable preserves its bit entropy exactly.
-/
theorem entropyEncodedObservation {Ω α : Type*} (C : SourceCode α)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) :
    discreteEntropyBit p (fun ω => C.encode (X ω)) =
      discreteEntropyBit p X := by
  unfold discreteEntropyBit
  rw [← pushforwardComposition hs X C.encode, entropyDensityEncoded, tsumEncoded]

end LambertDigits.Profiles.Adaptive.PositiveFramework
