import LambertDigits.MultiValue.Model.Exponential.PaperSelection
import LambertDigits.MultiValue.Model.Exponential.ConcreteAtoms

/-! # The named local-atom input of the actual multi-value carrier

the only remaining inputs in this wrapper are the
explicit deterministic scale inequalities. The atom itself, its full
source law and the coarsening to the pivot record have been proved.
-/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential

set_option backward.isDefEq.respectTransparency false

/-- numerical scale inequalities supply the actual
local-atom field of the concrete finite remainder carrier.
-/
theorem selectedPaperData_localAtoms_of_scales
    {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {B : ℕ} (hB : 0 < B) (theta : ℕ → ℝ)
    (P : ℕ → SelectionParameters rank) (kappa c₀ : ℝ)
    (hscales : ∀ᶠ Y in atTop,
      (neutralPaperData d B theta).ActualAtomScales B Y (P Y) kappa c₀) :
    (selectedPaperData d B theta P).LocalAtoms hB := by
  filter_upwards [hscales] with Y hY
  intro s hs w word e
  change weightedEventMass ((neutralPaperData d B theta).reference Y)
      {x | (neutralPaperData d B theta).code hB Y s w x = word ∧
        (selectedPaperData d B theta P).pivotCounts Y s w x = e} ≤
    weightedEventMass ((neutralPaperData d B theta).reference Y)
      {x | (selectedPaperData d B theta P).pivotCounts Y s w x = e} *
      Real.exp (-(neutralPaperData d B theta).score Y e)
  simp_rw [selectedPaperData_pivot]
  exact (neutralPaperData d B theta).actual_local_atom_of_scales hB Y s w (P Y)
    kappa c₀ hY word e

#print axioms selectedPaperData_localAtoms_of_scales

end LambertDigits.MultiValue.Model.Exponential
