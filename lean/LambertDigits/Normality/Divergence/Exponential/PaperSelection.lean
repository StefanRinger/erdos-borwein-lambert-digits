import LambertDigits.Normality.Divergence.Exponential.ConcretePivots

namespace LambertDigits.Normality.Divergence.Exponential

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {a : ℕ} (d : MStarDataDiv a)

def zeroPaperSelection (B : ℕ) (theta : ℕ → ℝ) : PaperSelection d B theta :=
  fun _ _ _ _ _ => 0

def neutralPaperData (B : ℕ) (theta : ℕ → ℝ) : ModelData d :=
  paperData d B theta (zeroPaperSelection d B theta)

def finiteSelectionOnProtocol (B : ℕ) (theta : ℕ → ℝ)
    (select : ∀ Y s, (neutralPaperData d B theta).Remainder Y s →
      (neutralPaperData d B theta).Source Y → (neutralPaperData d B theta).PivotRecord Y) :
    PaperSelection d B theta :=
  fun Y s W x =>
    if h : ∃ w : (neutralPaperData d B theta).Remainder Y s,
        ((neutralPaperData d B theta).paperProtocol Y s).decode w = W then
      select Y s h.choose x
    else fun _ => 0

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem finiteSelectionOnProtocol_decode (B : ℕ) (theta : ℕ → ℝ)
    (select : ∀ Y s, (neutralPaperData d B theta).Remainder Y s →
      (neutralPaperData d B theta).Source Y → (neutralPaperData d B theta).PivotRecord Y)
    (Y s : ℕ) (w : (neutralPaperData d B theta).Remainder Y s)
    (x : (neutralPaperData d B theta).Source Y) :
    finiteSelectionOnProtocol d B theta select Y s
      (((neutralPaperData d B theta).paperProtocol Y s).decode w) x = select Y s w x := by
  have h : ∃ v : (neutralPaperData d B theta).Remainder Y s,
      ((neutralPaperData d B theta).paperProtocol Y s).decode v =
        ((neutralPaperData d B theta).paperProtocol Y s).decode w := ⟨w, rfl⟩
  unfold finiteSelectionOnProtocol
  split_ifs with h'
  · have he : h'.choose = w :=
      ((neutralPaperData d B theta).paperProtocol Y s).decode_injective h'.choose_spec
    rw [he]
  · exact (h' h).elim

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem paperData_finiteSelection_pivot (B : ℕ) (theta : ℕ → ℝ)
    (select : ∀ Y s, (neutralPaperData d B theta).Remainder Y s →
      (neutralPaperData d B theta).Source Y → (neutralPaperData d B theta).PivotRecord Y)
    (Y s : ℕ) (w : (neutralPaperData d B theta).Remainder Y s)
    (x : (neutralPaperData d B theta).Source Y) :
    (paperData d B theta (finiteSelectionOnProtocol d B theta select)).pivotCounts Y s w x =
      select Y s w x := by
  exact finiteSelectionOnProtocol_decode d B theta select Y s w x

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem paperData_code_eq_neutral {B : ℕ} (hB : 0 < B) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta) (Y s : ℕ)
    (w : (neutralPaperData d B theta).Remainder Y s)
    (x : (neutralPaperData d B theta).Source Y) :
    (paperData d B theta pivot).code hB Y s w x =
      (neutralPaperData d B theta).code hB Y s w x := rfl

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem paperData_coefficient_eq_neutral (B : ℕ) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta) :
    (paperData d B theta pivot).coefficient = (neutralPaperData d B theta).coefficient := rfl

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem paperData_remainder_eq_neutral (B : ℕ) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta) :
    (paperData d B theta pivot).remainder = (neutralPaperData d B theta).remainder := rfl

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem paperData_site_eq_neutral (B : ℕ) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta) :
    (paperData d B theta pivot).site = (neutralPaperData d B theta).site := rfl

def actualPaperSelection (B : ℕ) (theta : ℕ → ℝ) (angle : ℝ)
    (vbar : ℕ → ℤ) (L0 k : ℕ → ℕ) (τ : ℕ → ℝ) : PaperSelection d B theta :=
  finiteSelectionOnProtocol d B theta (fun Y s w x =>
    (neutralPaperData d B theta).actualPivotCounts Y s w angle (vbar Y) (L0 Y) (k Y) (τ Y) x)

def selectedPaperData (B : ℕ) (theta : ℕ → ℝ) (angle : ℝ)
    (vbar : ℕ → ℤ) (L0 k : ℕ → ℕ) (τ : ℕ → ℝ) : ModelData d :=
  paperData d B theta (actualPaperSelection d B theta angle vbar L0 k τ)

/-- Paper: X:atom, the concrete selection on the same true finite remainder code.
-/
theorem selectedPaperData_pivot (B : ℕ) (theta : ℕ → ℝ) (angle : ℝ)
    (vbar : ℕ → ℤ) (L0 k : ℕ → ℕ) (τ : ℕ → ℝ) (Y s : ℕ)
    (w : (neutralPaperData d B theta).Remainder Y s)
    (x : (neutralPaperData d B theta).Source Y) :
    (selectedPaperData d B theta angle vbar L0 k τ).pivotCounts Y s w x =
      (neutralPaperData d B theta).actualPivotCounts Y s w angle (vbar Y) (L0 Y) (k Y) (τ Y) x :=
  paperData_finiteSelection_pivot d B theta _ Y s w x

#print axioms finiteSelectionOnProtocol_decode
#print axioms paperData_finiteSelection_pivot
#print axioms paperData_code_eq_neutral
#print axioms paperData_coefficient_eq_neutral
#print axioms paperData_remainder_eq_neutral
#print axioms paperData_site_eq_neutral
#print axioms selectedPaperData_pivot

end
end LambertDigits.Normality.Divergence.Exponential
