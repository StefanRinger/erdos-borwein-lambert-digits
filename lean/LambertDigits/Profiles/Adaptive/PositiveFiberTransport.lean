import LambertDigits.Profiles.Adaptive.PositiveCentralImagesModel
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonExampleAssembly

/-! # Exact nonlinear profile images on the original Poisson count source

Selected pure pushforward algebra from the former pivot-convolution segment.
All plateau atoms are retained in the original finite sample law.
-/
noncomputable section
open Finset Real Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), a family of actual
pushforwards of the central count law, with exact support and masses.
-/
structure CentralImageFamily (μ χ : ℝ) (hμ : 0 < μ) (hχ : 2 ≤ χ) where
  value : ℕ → ℕ → ℝ
  summand : ℕ → FiniteSummand
  supportEq : ∀ j, (summand j).support = (poissonCentral μ χ).image (value j)
  massEq : ∀ j x, (summand j).mass x = (poissonCentralSample hμ hχ).law (value j) x

/-- Paper: prop:positive (Proposition F.32), the newly constructed
true image models provide precisely the finite-family interface.
-/
def centralImageFamily {μ χ : ℝ} (hμ : 0 < μ) (hχ : 2 ≤ χ)
    (f : ℕ → ℕ → ℤ) (R : ℝ) (t : ℕ → ℝ) (q θ : ℝ)
    (M : ∀ j, FiniteImageModel (poissonCentralSample hμ hχ) (f j) R (t j) q θ) :
    CentralImageFamily μ χ hμ hχ where
  value := fun j => integerImageValue (f j) (M j).center (t j)
  summand := fun j => (M j).summand
  supportEq := fun j => (M j).supportEq
  massEq := fun j x => congrFun (M j).massEq x

/-- Paper: prop:positive (Proposition F.32).
Summing over image values is exactly summing over the original count law.
This uses the existing general pushforward identity, not injectivity.
-/
theorem CentralImageFamily.expectation {μ χ : ℝ} {hμ : 0 < μ} {hχ : 2 ≤ χ}
    (F : CentralImageFamily μ χ hμ hχ) (j : ℕ) (f : ℝ → ℝ) :
    (∑ x ∈ (F.summand j).support, (F.summand j).mass x * f x) =
      ∑ z : centralValue μ χ, poissonCentralWeight μ χ z * f (F.value j z) := by
  rw [F.supportEq j]
  simp_rw [F.massEq j]
  have h := (poissonCentralSample hμ hχ).sum_law_mul (F.value j) f
  change (∑ x ∈ (poissonCentral μ χ).image (F.value j),
    (poissonCentralSample hμ hχ).law (F.value j) x * f x) =
      ∑ z ∈ poissonCentral μ χ, poissonCentralWeight μ χ z * f (F.value j z) at h
  change (∑ x ∈ (poissonCentral μ χ).image (F.value j),
    (poissonCentralSample hμ hχ).law (F.value j) x * f x) =
      ∑ z : centralValue μ χ, poissonCentralWeight μ χ z * f (F.value j z)
  rw [h]
  change (∑ z ∈ poissonCentral μ χ, poissonCentralWeight μ χ z * f (F.value j z)) = _
  rw [← Finset.sum_coe_sort]

/-- Paper: prop:positive (Proposition F.32).
The actual sum of profile contributions along one ordered pivot list.
-/
def imageListSum {μ χ : ℝ} {hμ : 0 < μ} {hχ : 2 ≤ χ}
    (F : CentralImageFamily μ χ hμ hχ) :
    (js : List ℕ) → centralListsValues μ χ js → ℝ
  | [], _ => 0
  | j :: js, z => F.value j z.1 + imageListSum F js z.2

/-- Paper: prop:positive (Proposition F.32).
The genuine product of the original count laws equals the convolution
of their aggregated profile image laws.
-/
theorem imageListExpectationEqualsConvolution {μ χ : ℝ} {hμ : 0 < μ} {hχ : 2 ≤ χ}
    (F : CentralImageFamily μ χ hμ hχ) (js : List ℕ) (f : ℝ → ℝ) :
    (∑ z : centralListsValues μ χ js,
      centralListsMass μ χ js z * f (imageListSum F js z)) =
        finiteSumEventMass (js.map F.summand) f := by
  induction js generalizing f with
  | nil => simp [centralListsValues, centralListsMass, imageListSum,
      finiteSumEventMass]
  | cons j js ih =>
      change (∑ z : centralValue μ χ × centralListsValues μ χ js,
        (poissonCentralWeight μ χ z.1 * centralListsMass μ χ js z.2) *
          f (F.value j z.1 + imageListSum F js z.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc]
      change _ = ∑ x ∈ (F.summand j).support, (F.summand j).mass x *
        finiteSumEventMass (js.map F.summand) (fun y => f (x + y))
      calc
        _ = ∑ z : centralValue μ χ, poissonCentralWeight μ χ z *
            finiteSumEventMass (js.map F.summand) (fun y => f (F.value j z + y)) := by
          apply sum_congr rfl
          intro z _
          rw [← mul_sum]
          congr 1
          exact ih (fun y => f (F.value j z + y))
        _ = _ := (F.expectation j (fun x =>
          finiteSumEventMass (js.map F.summand) (fun y => f (x + y)))).symm

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.centralImageFamily
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.CentralImageFamily.expectation
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.imageListExpectationEqualsConvolution
