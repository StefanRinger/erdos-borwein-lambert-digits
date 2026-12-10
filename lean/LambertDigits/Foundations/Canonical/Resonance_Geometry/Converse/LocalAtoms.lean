import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperSelection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteAtomChain

/-!
# Local atoms of the actual paper data

The finite deterministic chain of maps is first applied on every genuine
raw fiber. The unbounded raw transcript is then marginalized exactly.
The remaining finite variable consists of exactly the actual pivot counts
for the same selection and the same remainder record.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

set_option backward.isDefEq.respectTransparency false

namespace ExponentialData
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem actual_local_atom_of_chains {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log B)
    (hμ : 36 ≤ C.mean Y) (hθ : 0 < C.theta Y)
    (hchains : ∀ x₀ : C.Source Y,
      Nonempty (C.ActualAtomChain B Y s w angle hangle vbar L0 k τ x₀
        ktype c₀ ha hk hc₀ htype))
    (word : JointWordAlphabet B (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {x | C.code hB Y s w x = word ∧ C.actualPivotCounts Y s w angle vbar L0 k τ x = e} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualPivotCounts Y s w angle vbar L0 k τ x = e} * Real.exp (-C.score Y e) := by
  apply C.actual_pivots_marginal_of_raw_atoms hB Y s w angle vbar L0 k τ word _ e
  intro x₀
  obtain ⟨K⟩ := hchains x₀
  exact C.actual_raw_atom_of_chain hB Y s w angle hangle vbar L0 k τ x₀
    ktype c₀ ha hk hc₀ htype hlog hμ (poissonCellHeight_pos_of_large hμ) hθ K word

end ExponentialData

/-- The named local-atom input for the public actual paper data follows
from the explicit deterministic chains. No raw-fiber atom estimate is
left as a premise. -/
theorem selectedPaperData_localAtoms_of_chains {a B : ℕ} (d : MStarData a)
    (hB : 0 < B) (theta : ℕ → ℝ) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℕ → ℤ) (L0 k : ℕ → ℕ) (τ : ℕ → ℝ)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log B)
    (hμ : ∀ᶠ Y in atTop, 36 ≤ (neutralPaperData d B theta).mean Y)
    (hθ : ∀ᶠ Y in atTop, 0 < theta Y)
    (hchains : ∀ᶠ Y in atTop, ∀ s ∈ range ((neutralPaperData d B theta).Q Y),
      ∀ w : (neutralPaperData d B theta).Remainder Y s,
      ∀ x₀ : (neutralPaperData d B theta).Source Y,
        Nonempty ((neutralPaperData d B theta).ActualAtomChain B Y s w angle hangle
          (vbar Y) (L0 Y) (k Y) (τ Y) x₀ ktype c₀ ha hk hc₀ htype)) :
    (selectedPaperData d B theta angle vbar L0 k τ).localAtoms hB := by
  filter_upwards [hμ, hθ, hchains] with Y hμY hθY hchainsY
  intro s hs w word e
  change weightedEventMass ((neutralPaperData d B theta).reference Y)
      {x | (neutralPaperData d B theta).code hB Y s w x = word ∧
        (selectedPaperData d B theta angle vbar L0 k τ).pivotCounts Y s w x = e} ≤
    weightedEventMass ((neutralPaperData d B theta).reference Y)
      {x | (selectedPaperData d B theta angle vbar L0 k τ).pivotCounts Y s w x = e} *
      Real.exp (-(neutralPaperData d B theta).score Y e)
  simp_rw [selectedPaperData_pivot]
  exact (neutralPaperData d B theta).actual_local_atom_of_chains hB Y s w angle hangle
    (vbar Y) (L0 Y) (k Y) (τ Y) ktype c₀ ha hk hc₀ htype hlog hμY hθY
    (hchainsY s hs w) word e

#print axioms ExponentialData.actual_local_atom_of_chains
#print axioms selectedPaperData_localAtoms_of_chains

end
end LambertDigits.Resonance.Geometry.Converse
