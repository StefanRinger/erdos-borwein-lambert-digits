import LambertDigits.Profiles.Adaptive.PositiveFiberTransport
import LambertDigits.Profiles.Adaptive.PositiveCentralImagesActual

/-! # Complete image families from bounds only at retained coordinates -/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), arbitrary coordinates
outside the retained remainder range are completed with zero remainder.
-/
def boundedRemainder (μ : ℝ) (b : ℕ) : ℕ := if (b : ℝ) ≤ sqrt μ then b else 0

/-- Paper: prop:positive (Proposition F.32), the completion has
the required bound without any restriction on the original rest.
-/
theorem boundedRemainderLe (μ : ℝ) (b : ℕ) :
    (boundedRemainder μ b : ℝ) ≤ sqrt μ := by
  unfold boundedRemainder
  split_ifs with h
  · exact h
  · exact_mod_cast sqrt_nonneg μ

/-- Paper: prop:positive (Proposition F.32), only retained
coordinates must match the original observable; every family coordinate
still has a complete genuine law, range and interval concentration.
-/
structure ProfileImageFamily (ψ : ℕ → ℤ) (b : ℕ → ℕ) (t : ℕ → ℝ)
    (μ χ R q θ : ℝ) (hμ : 0 < μ) (hχ : 2 ≤ χ) where
  family : CentralImageFamily μ χ hμ hχ
  center : ℕ → ℝ
  valueEq : ∀ j, (b j : ℝ) ≤ sqrt μ → ∀ z,
    family.value j z = integerImageValue (fun z => ψ (z+b j)) (center j) (t j) z
  widthEq : ∀ j, (family.summand j).upper-(family.summand j).lower = R*t j
  capEq : ∀ j, (family.summand j).cap = θ
  concentration : ∀ j, IntervalConcentration (family.summand j) (q*t j) θ

/-- Paper: prop:positive (Proposition F.32), a family can be
constructed from the actual bounded-rest models even when the original
rest is arbitrarily large at discarded coordinates.
-/
theorem profileImageFamilyExists (ψ : ℕ → ℤ) (b : ℕ → ℕ) (t : ℕ → ℝ)
    (ht : ∀ j, 0 < t j) {μ χ R q θ : ℝ} (hμ : 0 < μ) (hχ : 2 ≤ χ)
    (hmodels : ∀ b : ℕ, (b : ℝ) ≤ sqrt μ → ∀ t : ℝ, 0 < t →
      Nonempty (FiniteImageModel (poissonCentralSample hμ hχ) (fun z => ψ (z+b)) R t q θ)) :
    Nonempty (ProfileImageFamily ψ b t μ χ R q θ hμ hχ) := by
  let M := fun j => Classical.choice
    (hmodels (boundedRemainder μ (b j)) (boundedRemainderLe μ (b j)) (t j) (ht j))
  let F := centralImageFamily hμ hχ (fun j z => ψ (z+boundedRemainder μ (b j))) R t q θ M
  refine ⟨{
    family := F
    center := fun j => (M j).center
    valueEq := ?_
    widthEq := ?_
    capEq := fun j => (M j).capEq
    concentration := fun j => (M j).concentration }⟩
  · intro j hj z
    change integerImageValue (fun z => ψ (z+boundedRemainder μ (b j))) (M j).center (t j) z = _
    simp only [boundedRemainder, hj, ite_true]
  · intro j
    change (M j).summand.upper-(M j).summand.lower = _
    rw [(M j).upperEq,(M j).lowerEq,sub_zero]

end LambertDigits.Profiles.Adaptive.PositiveTower

namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveTower

/-- Paper: prop:positive (Proposition F.32), complete actual
Poisson image families on every sufficiently large real scale, uniform
over all original rest values and all positive coordinate weights.
-/
theorem profileImageFamiliesEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, ∃ hmu : 0 < poissonMean s Y, ∃ hu : 2 ≤ radius s Y,
      ∀ b : ℕ → ℕ, ∀ t : ℕ → ℝ, (∀ j, 0 < t j) →
        Nonempty (ProfileImageFamily ψ b t (poissonMean s Y) (radius s Y)
          (centralRange c Γ s Y) (centralStep s Y) (intervalCap c Γ s Y) hmu hu) := by
  filter_upwards [centralImageModelsEventually hK hs] with Y hY
  obtain ⟨hmu, hu, hmodels⟩ := hY
  exact ⟨hmu,hu,fun b t ht => profileImageFamilyExists ψ b t ht hmu hu hmodels⟩

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.boundedRemainderLe
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.profileImageFamilyExists
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.profileImageFamiliesEventually
