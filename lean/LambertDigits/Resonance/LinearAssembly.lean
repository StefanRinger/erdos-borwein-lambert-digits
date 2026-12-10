import LambertDigits.Resonance.LinearAtoms
import LambertDigits.Resonance.LinearCells
import LambertDigits.Resonance.LinearCoverage
import LambertDigits.Resonance.LinearScales

/-! # The linear count on a nonresonant full-card model -/

noncomputable section
open Filter
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters

/-- The same marked cards supply the information score and the marginal word bound. -/
theorem linearCards : LinearCards := by
  intro B hB hind d η he hlow
  obtain ⟨p⟩ := exists_windowPivot d
  obtain ⟨κ,c₀,hκ,hc₀,hκη,ht,hp⟩ := exists_budget_constants d p hB hind he
  let θ := p.atomTheta κ (p.atomBudgetConstant B κ)
  have hθ := p.atomBudgetConstant_pos hB κ
  have hκ' : 0 < κ := by linarith
  have hb := budget_eventually p (masked d B θ) (masked_parameters d B θ)
    hB hκ hc₀ ht hp rfl he hκη hlow
  refine ⟨θ, pivot d B θ (p.selection B κ), p.atomTheta_between_zero_one_eventually hκ' hθ, ?_, ?_⟩
  · exact coverage d hB p hκ' hθ
      (cell_coverage d hB θ p κ (hb.mono fun _ h => zero_lt_one.trans_le h.one_le_mean))
  · exact atoms d B θ (p.selection B κ) (by omega) hb (fun _ => rfl) (fun _ => rfl)

end LambertDigits.Resonance.Lattice.Linear

#print axioms LambertDigits.Resonance.Lattice.Linear.linearCards
