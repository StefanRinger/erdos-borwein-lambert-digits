import LambertDigits.Normality.Divergence.Exponential.Frame

/-!
# One actual finite code and full count source at the literal active scales

The private geometry constructor contains dummy coding fields only because
ModelData bundles geometry and coding. The public paperData immediately
replaces them with the genuine finite (V,Q,Ecap) image code and decoder.
Only the retained-card selection and its atom factor remain parameters.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential

variable {a : ℕ} (d : MStarDataDiv a)

private def paperGeometry (B : ℕ) (theta : ℕ → ℝ) : ModelData d where
  D := d.dilationNat
  L := d.wordLengthNat
  J := d.truncationLengthNat B
  Q := d.modulusNat
  w := fun Y => ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊
  z := fun Y => d.activeWindowUpper (Y : ℝ)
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
  tailEvent := actualCommonTailEvent d B d.coeff

abbrev PaperSelection (B : ℕ) (theta : ℕ → ℝ) :=
  ∀ Y s, (paperGeometry d B theta).PaperProtocolValue Y s →
    (paperGeometry d B theta).Source Y → (paperGeometry d B theta).PivotRecord Y

/-- Paper: F:structure, the genuine finite remainder code,
    actual coefficient decoder and complete prime-count source.
-/
def paperData (B : ℕ) (theta : ℕ → ℝ) (pivot : PaperSelection d B theta) :
    ModelData d :=
  (paperGeometry d B theta).withPaperRemainder pivot

/-- Paper: par:orders, definitional literal active parameters.
-/
private theorem paperGeometry_parameters (B : ℕ) (theta : ℕ → ℝ) :
    (paperGeometry d B theta).PaperParameters B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Paper: par:orders, the actual finite code uses the literal active parameters.
-/
theorem paperData_parameters (B : ℕ) (theta : ℕ → ℝ) (pivot : PaperSelection d B theta) :
    (paperData d B theta pivot).PaperParameters B :=
  (paperGeometry d B theta).withPaperRemainder_paperParameters
    (paperGeometry_parameters d B theta) pivot

/-- Paper: F:structure, lem:model (Lemma F.6), and lem:tail
    (Lemma F.5), the actual coefficient identity, full model approximation
    and common-tail frame for a single concrete finite code.
-/
theorem paperData_arithmetic_inputs {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1) :
    (paperData d B theta pivot).CoefficientIdentity ∧
      (paperData d B theta pivot).ModelApproximation ∧
        (paperData d B theta pivot).FrameConditions B := by
  exact (paperGeometry d B theta).withPaperRemainder_actual_inputs
    (paperGeometry_parameters d B theta) hB pivot htheta rfl

end LambertDigits.Normality.Divergence.Exponential
