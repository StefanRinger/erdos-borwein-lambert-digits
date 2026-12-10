import LambertDigits.ResonanceVocabulary

/-! # Counting conclusions with both additive signs

Every scale in these predicates is real, and the
plus and minus maps have separate conditional laws.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- The full or near mean of the collision count for the integer height
n-f(n), with the original dilation family.
-/
def minusCollisionMean (f : ℕ → ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ dilationIndices Y η,
    minusCollision f ((dilationScale Y : ℝ) * Y / d)) /
      (dilationIndices Y η).card

/-- The epsilon-form lower bounds for every real dyadic and natural
empty-height count of n-f(n), retaining every positive source.
-/
def minusVoidLower (f : ℕ → ℕ) (a : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    (a - ε) * Y ≤ (dyadicCount (minusEmptyHeight f) Y : ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    (a - ε) * X ≤ (prefixCount (minusEmptyHeight f) X : ℝ))

/-- The independent-Poisson height law on a prescribed set of real output
scales, for every injective finite list of integer offsets.
-/
def countPoissonLawOn (H : ℕ → ℕ) (Ys : Set ℝ) : Prop :=
  ∀ {R : ℕ} (offsets : Fin R → ℤ), Function.Injective offsets →
    Tendsto (dyadicVectorDistribution (shiftedCounts H offsets))
      (atTop ⊓ 𝓟 Ys)
      (𝓝 (poissonVectorDistribution (fun _ : Fin R => 1)))

/-- All unmarked clauses of the arithmetic counting interface for one tame
prime-unit additive function: both collision lower bounds, separate positive
and signed excess criteria, and both void lower bounds.
-/
def tameCountingConclusion (f : ℕ → ℕ) : Prop :=
  (∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ Y : ℝ in atTop, 1 / 2 - ε ≤ plusCollisionMean f Y η ∧
      1 / 2 - ε ≤ minusCollisionMean f Y η) ∧
  (((1 / 2 : ℝ) : EReal) ≤
    liminf (fun X : ℝ => (((plusCumulativePairs f X : ℝ) / X) : EReal)) atTop) ∧
  (((1 / 2 : ℝ) : EReal) ≤
    liminf (fun X : ℝ => (((minusCumulativePairs f X : ℝ) / X) : EReal)) atTop) ∧
  (∀ Ys : Set ℝ,
    (Tendsto (plusCollisionExcess f) (atTop ⊓ 𝓟 Ys) (𝓝 0) →
      countPoissonLawOn (representationCount f) Ys) ∧
    (Tendsto (minusCollisionExcess f) (atTop ⊓ 𝓟 Ys) (𝓝 0) →
      countPoissonLawOn (minusRepresentationCount f) Ys) ∧
    (limsup (fun Y : ℝ => (plusSignedExcess f Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0 → countPoissonLawOn (representationCount f) Ys) ∧
    (limsup (fun Y : ℝ => (minusSignedExcess f Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0 → countPoissonLawOn (minusRepresentationCount f) Ys)) ∧
  (plusDyadicVoidLower f (Real.exp (-1)) ∧
    plusNaturalVoidLower f (Real.exp (-1))) ∧
  minusVoidLower f (Real.exp (-1))

end LambertDigits
