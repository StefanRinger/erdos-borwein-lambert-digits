import LambertDigits.Rates.EffectiveAtomSelection

/-! Finite full-source atom bounds using the explicit numerical threshold. -/
namespace LambertDigits.Rates.EffectiveAtoms.ModelData
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
variable {a : ℕ} {d : MStarDataDiv a} (C : LambertDigits.Normality.Divergence.Exponential.ModelData d)

/-- Exact raw-fiber marginalization at one explicitly checked scale. -/
theorem actual_local_atom_of_explicit_chains {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log B)
    (hμ : 36 ≤ C.mean Y) (hθ : 0 < C.theta Y)
    (hchains : ∀ x₀ : C.Source Y,
      Nonempty (ExplicitActualAtomChain C B Y s w angle hangle vbar L0 k τ x₀
        ktype c₀ ha hk hc₀ htype))
    (word : JointWordAlphabet B (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {x | C.code hB Y s w x = word ∧ C.actualPivotCounts Y s w angle vbar L0 k τ x = e} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualPivotCounts Y s w angle vbar L0 k τ x = e} * Real.exp (-C.score Y e) := by
  apply C.actual_pivots_marginal_of_raw_atoms hB Y s w angle vbar L0 k τ word _ e
  intro x₀
  obtain ⟨K⟩ := hchains x₀
  exact actual_raw_atom_of_explicit_chain C hB Y s w angle hangle vbar L0 k τ x₀
    ktype c₀ ha hk hc₀ htype hlog hμ (poissonCellHeight_pos_of_large hμ) hθ K word

end
end LambertDigits.Rates.EffectiveAtoms.ModelData
