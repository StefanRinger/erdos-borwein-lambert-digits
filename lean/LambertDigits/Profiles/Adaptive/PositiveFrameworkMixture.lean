import LambertDigits.Profiles.Adaptive.PositiveFrameworkCode
import LambertDigits.Foundations.Canonical.Foundations_Entropy.MixtureEntropy

/-! # Exact joint-law transport through residue-wise source coding -/
noncomputable section
open Finset Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.PositiveFramework
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), coding preserves every observation
of the single common residue mixture.
-/
theorem mixturePushforwardEncoded {Ω α : Type*} {Q : ℕ} (hQ : 0 < Q)
    (C : SourceCode Ω) (p : Fin Q → Ω → ℝ)
    (hp : ∀ a ω, 0 ≤ p a ω) (hs : ∀ a, HasSum (p a) 1)
    (X : Fin Q × Ω → α) :
    imageMass (uniformMixedMass (fun a => imageMass (p a) C.encode))
      (fun x => X (x.1, C.decode x.2)) =
        imageMass (uniformMixedMass p) X := by
  funext b
  rw [image_mass_mixture hQ _ (fun a => encodedMassNonneg C (hp a))
    (fun a => encodedMassHasSum C (hs a)), image_mass_mixture hQ p hp hs]
  congr 1
  apply sum_congr rfl
  intro a _
  exact congrFun (pushforwardEncoded C (hs a).summable (fun ω => X (a,ω))) b

/-- Paper: prop:positive (Proposition F.32), coding preserves the exact entropy
of the common residue mixture, without a concavity loss.
-/
theorem mixtureEntropyEncoded {Ω α : Type*} {Q : ℕ} (hQ : 0 < Q)
    (C : SourceCode Ω) (p : Fin Q → Ω → ℝ)
    (hp : ∀ a ω, 0 ≤ p a ω) (hs : ∀ a, HasSum (p a) 1)
    (X : Fin Q × Ω → α) :
    discreteEntropyBit (uniformMixedMass (fun a => imageMass (p a) C.encode))
      (fun x => X (x.1, C.decode x.2)) =
        discreteEntropyBit (uniformMixedMass p) X := by
  unfold discreteEntropyBit
  rw [mixturePushforwardEncoded hQ C p hp hs X]

/-- Paper: prop:positive (Proposition F.32), the recovery entropy of the
single common residue mixture is unchanged by source coding.
-/
theorem mixtureConditionalEntropyEncoded {Ω α β : Type*} {Q : ℕ} (hQ : 0 < Q)
    (C : SourceCode Ω) (p : Fin Q → Ω → ℝ)
    (hp : ∀ a ω, 0 ≤ p a ω) (hs : ∀ a, HasSum (p a) 1)
    (X : Fin Q × Ω → α) (Y : Fin Q × Ω → β) :
    conditionalEntropyBit (uniformMixedMass (fun a => imageMass (p a) C.encode))
      (fun x => X (x.1, C.decode x.2)) (fun x => Y (x.1, C.decode x.2)) =
        conditionalEntropyBit (uniformMixedMass p) X Y := by
  unfold conditionalEntropyBit
  rw [mixtureEntropyEncoded hQ C p hp hs (fun ω => (X ω,Y ω)),
    mixtureEntropyEncoded hQ C p hp hs Y]

end LambertDigits.Profiles.Adaptive.PositiveFramework
