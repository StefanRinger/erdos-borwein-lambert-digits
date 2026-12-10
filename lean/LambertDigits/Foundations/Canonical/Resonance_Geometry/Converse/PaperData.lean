import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperFramework
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderClosure

/-! # The actual Section data on the literal read geometry

The private geometry carrier below has dummy remainder fields solely
because `ExponentialData` bundles geometry and coding. The public
`paperData` immediately replaces all of them with the actual finite
V/Q/Ecap image code and its true decoded coefficient. No arbitrary
coefficient, AP law, or remainder entropy survives in the public data.

Only the retained-card selection and its atom factor are parameters.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

variable {a : ℕ} (d : MStarData a)

private def paperGeometry (B : ℕ) (theta : ℕ → ℝ) : ExponentialData d where
  D := ExponentialParameters.D
  L := ExponentialParameters.ell
  J := ExponentialParameters.J (chosenTailExponent d) B
  Q := ExponentialParameters.Q
  w := ExponentialParameters.w
  z := ExponentialParameters.z
  remainderSize := fun _ _ => 1
  remainder := fun _ _ _ => 0
  coefficient := fun _ _ _ _ _ => 0
  site := fun Y s r j => ⟨ceilingSourceOffset r s j, by
    have hr := mem_Ioc.mp r.2
    have hj := (mem_Ioc.mp j.2).2
    exact (ceilingSourceOffset_lt (by omega : 0 < (r : ℕ)) hr.2 hj s).trans
      (Nat.lt_succ_self _)⟩
  site_eq := by
    intro Y s r j
    have hr := mem_Ioc.mp r.2
    have h := mul_ceilIndex_eq_residueOffset (by omega : 0 < (r : ℕ))
      (Nat.ModEq.refl s)
    have he : ceilIndex (r : ℕ) s * (r : ℕ) - s = ceilingResidueOffset r s := by
      rw [Nat.mul_comm, h]
      omega
    change ceilingSourceOffset r s j = _
    rw [he]
    unfold ceilingSourceOffset
    omega
  pivotCounts := fun _ _ _ _ _ => ⟨0, Nat.zero_lt_succ _⟩
  theta := theta
  tailEvent := fun Y _ n => actualCommonTailEvent d B (chosenTailExponent d) Y n

abbrev PaperSelection (B : ℕ) (theta : ℕ → ℝ) :=
  ∀ Y s, (paperGeometry d B theta).PaperProtocolValue Y s →
    (paperGeometry d B theta).Source Y → (paperGeometry d B theta).PivotRecord Y

/-- The genuine finite remainder code, actual coefficient decoder and
full prime-count source at the paper's literal parameter functions. -/
def paperData (B : ℕ) (theta : ℕ → ℝ) (pivot : PaperSelection d B theta) :
    ExponentialData d :=
  (paperGeometry d B theta).withPaperRemainder pivot

private theorem paperGeometry_parameters (B : ℕ) (theta : ℕ → ℝ) :
    (paperGeometry d B theta).PaperParameter (chosenTailExponent d) B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem paperData_parameters (B : ℕ) (theta : ℕ → ℝ) (pivot : PaperSelection d B theta) :
    (paperData d B theta pivot).PaperParameter (chosenTailExponent d) B :=
  (paperGeometry d B theta).withPaperRemainder_paperParameters
    (paperGeometry_parameters d B theta) pivot

/-- The four arithmetic/model inputs are all theorems for
one and the same actual finite code, coefficient and source law. -/
theorem paperData_actual_inputs {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1) :
    (paperData d B theta pivot).coefficientsIdentity ∧
      (paperData d B theta pivot).modelApproximation ∧
        (paperData d B theta pivot).remainderEntropy B ∧
          (paperData d B theta pivot).FrameworkConditions B := by
  have hi := (paperGeometry d B theta).withPaperRemainder_actual_inputs
    (paperGeometry_parameters d B theta) (chosenTailExponent_valid d) hB pivot htheta rfl
  have hr := (paperGeometry d B theta).remainder_entropy_of_paper_parameters
    (paperGeometry_parameters d B theta) (chosenTailExponent_valid d).1 hB pivot
  exact ⟨hi.1, hi.2.1, hr, hi.2.2⟩

#print axioms paperData_parameters
#print axioms paperData_actual_inputs

end LambertDigits.Resonance.Geometry.Converse
