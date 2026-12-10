import LambertDigits.Resonance.SplitAssembly
import LambertDigits.Resonance.Coverage

/-! # The two-class card estimate on the resonant lattice -/

namespace LambertDigits.Resonance.Lattice
open SplitPoisson

theorem splitCards : SplitCards := by
  intro c r t hc hr ht hB d δ hδ _ hm
  have hs := scales_valid d hc hr ht hδ hm
  have hl := means_large d hδ hm
  exact cards_of_coverage d hB hs hl
    (hs.coverage _ _ _ (hs.split_hits rfl rfl hl))

end LambertDigits.Resonance.Lattice
