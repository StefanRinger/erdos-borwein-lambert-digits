import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropyFramework

/-! # Lossless coding of a joint countable source

Selective proof copy of section 009 of the canonical complete framework.
The code preserves the joint source, every observed law and conditional entropy.
-/

open LambertDigits.Foundations.Entropy

/-!
# Lossless encoding of a countable joint source

The sieve couplings already live on countable discrete spaces.
Representing the frame source on ℕ is therefore not an additional
independence assumption. This adapter preserves every joint pushforward
law; it encodes the entire source at once.
-/

open Real
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

/-- Paper: prop:positive (Proposition F.32).
A code and a total decoder, exact on the original source. The mass
outside the code image is zero, so decoder values there are irrelevant.
-/
structure SourceCode (Ω : Type*) where
  encode : Ω → ℕ
  decode : ℕ → Ω
  leftInverse : Function.LeftInverse decode encode

/-- Paper: prop:positive (Proposition F.32).
Every nonempty countable source admits such a code.
-/
def naturalSourceCode (Ω : Type*) [Countable Ω] [Nonempty Ω] : SourceCode Ω :=
  let e := Classical.choose (exists_injective_nat Ω)
  let he := Classical.choose_spec (exists_injective_nat Ω)
  ⟨e, Function.invFun e, Function.leftInverse_invFun he⟩

/-- Paper: prop:positive (Proposition F.32).
Composition of countable real pushforwards. The whole source is
pushed forward; no product law is substituted.
-/
theorem pushforwardComposition {Ω α β : Type*}
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) (Y : α → β) :
    imageMass (imageMass p X) Y = imageMass p (fun ω => Y (X ω)) := by
  simp only [image_mass_eq_weighted_pushforward]
  funext b
  change LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
      (LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward p X) {a | Y a = b} = _
  rw [LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_pushforward hs]
  rfl

/-- Paper: prop:positive (Proposition F.32).
Coded source masses are nonnegative.
-/
theorem encodedMassNonneg {Ω : Type*} (C : SourceCode Ω)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    ∀ n, 0 ≤ imageMass p C.encode n := by
  intro n
  rw [image_mass_eq_weighted_pushforward]
  exact LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass_nonneg hp _

/-- Paper: prop:positive (Proposition F.32).
Coded source masses retain the original normalization.
-/
theorem encodedMassHasSum {Ω : Type*} (C : SourceCode Ω)
    {p : Ω → ℝ} {m : ℝ} (hs : HasSum p m) :
    HasSum (imageMass p C.encode) m := by
  rw [image_mass_eq_weighted_pushforward]
  exact LambertDigits.Digits.Foundation.EntropyTransfer.hasSum_weightedPushforward hs C.encode

/-- Paper: prop:positive (Proposition F.32).
Direct adapter for the discrete laws already supplied by `LambertDigits.Arithmetic.Model` and
`LambertDigits.Sieve`. Only the common source is recoded; all observations are decoded
through the same `C`.
-/
def SourceCode.naturalLaw {Ω : Type} (C : SourceCode Ω)
    (L : LambertDigits.Arithmetic.Model.DiscreteDistribution Ω) : LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ where
  mass := imageMass L.mass C.encode
  nonneg := encodedMassNonneg C L.nonneg
  sum := encodedMassHasSum C L.sum

/-- Paper: prop:positive (Proposition F.32).
Every observed law, including every joint tuple law, is unchanged.
-/
theorem pushforwardEncoded {Ω α : Type*} (C : SourceCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) :
    imageMass (imageMass p C.encode) (fun n => X (C.decode n)) = imageMass p X := by
  rw [pushforwardComposition hs]
  congr 1
  funext ω
  rw [C.leftInverse ω]

/-- Paper: prop:positive (Proposition F.32).
-/
theorem SourceCode.naturalLawPushforward {Ω α : Type} (C : SourceCode Ω)
    (L : LambertDigits.Arithmetic.Model.DiscreteDistribution Ω) (X : Ω → α) :
    imageMass (C.naturalLaw L).mass (fun n => X (C.decode n)) =
      imageMass L.mass X :=
  pushforwardEncoded C L.sum.summable X

/-- Paper: prop:positive (Proposition F.32).
Shannon entropy is preserved for any observation, with precisely
the same convention about the real entropy series on both sides.
-/
theorem entropyEncoded {Ω α : Type*} (C : SourceCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) :
    discreteEntropyBit (imageMass p C.encode) (fun n => X (C.decode n)) =
      discreteEntropyBit p X := by
  unfold discreteEntropyBit
  rw [pushforwardEncoded C hs X]

/-- Paper: prop:positive (Proposition F.32).
Conditional entropy is preserved under the same code on both
observations, so arbitrary dependence is retained.
-/
theorem conditionalEntropyEncoded {Ω α β : Type*} (C : SourceCode Ω)
    {p : Ω → ℝ} (hs : Summable p) (X : Ω → α) (Y : Ω → β) :
    conditionalEntropyBit (imageMass p C.encode)
      (fun n => X (C.decode n)) (fun n => Y (C.decode n)) =
      conditionalEntropyBit p X Y := by
  unfold conditionalEntropyBit
  rw [entropyEncoded C hs (fun ω => (X ω, Y ω)),
    entropyEncoded C hs Y]

/-- Paper: prop:positive (Proposition F.32).
The pushforward of a weighted source is the coded source multiplied
by the decoded weight. This is a pointwise identity, without assumptions
of independence or boundedness.
-/
theorem weightedPushforwardEncoded {Ω : Type*} (C : SourceCode Ω)
    (p g : Ω → ℝ) (n : ℕ) :
    imageMass (fun ω => p ω * g ω) C.encode n =
      imageMass p C.encode n * g (C.decode n) := by
  unfold imageMass
  rw [← tsum_mul_right]
  apply tsum_congr
  intro ω
  by_cases he : C.encode ω = n
  · have hd : C.decode n = ω := by rw [← he, C.leftInverse ω]
    simp only [he, ite_true, hd]
  · simp only [he, ite_false, zero_mul]

/-- Paper: prop:positive (Proposition F.32).
Every genuinely summable expected gain is unchanged by coding.
-/
theorem expectationEncoded {Ω : Type*} (C : SourceCode Ω)
    (p g : Ω → ℝ) (hg : Summable (fun ω => p ω * g ω)) :
    HasSum (fun n => imageMass p C.encode n * g (C.decode n))
      (∑' ω, p ω * g ω) := by
  have h := encodedMassHasSum C hg.hasSum
  exact h.congr_fun (fun n => (weightedPushforwardEncoded C p g n).symm)

/-- Paper: prop:positive (Proposition F.32).
Injectivity makes each mass on the code image exactly its original
mass. This also allows summability to be recovered in the reverse direction.
-/
theorem encodedMassAtCode {Ω : Type*} (C : SourceCode Ω)
    (p : Ω → ℝ) (ω : Ω) : imageMass p C.encode (C.encode ω) = p ω := by
  unfold imageMass
  rw [tsum_eq_single ω]
  · simp
  · intro b hb
    have he : C.encode b ≠ C.encode ω := fun h => hb (C.leftInverse.injective h)
    simp only [he, ite_false]

/-- Paper: prop:positive (Proposition F.32).
No summability information is lost. Thus a summability conclusion
obtained after coding, for example from cross entropy, returns to the
original coupled source.
-/
theorem summableWeightedEncodedIff {Ω : Type*} (C : SourceCode Ω)
    (p g : Ω → ℝ) :
    Summable (fun n => imageMass p C.encode n * g (C.decode n)) ↔
      Summable (fun ω => p ω * g ω) := by
  constructor
  · intro h
    have hc := h.comp_injective C.leftInverse.injective
    apply hc.congr
    intro ω
    change imageMass p C.encode (C.encode ω) * g (C.decode (C.encode ω)) = p ω * g ω
    rw [encodedMassAtCode, C.leftInverse ω]
  · intro h
    exact (expectationEncoded C p g h).summable

end LambertDigits.Profiles.Adaptive.PositiveFramework

end
