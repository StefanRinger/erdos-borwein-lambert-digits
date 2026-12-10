import LambertDigits.Rates.ConcreteAtomSelection
import LambertDigits.Normality.Divergence.Exponential.LocalAtoms

/-! # Closed local-atom estimate at the actual optimized arithmetic scales -/
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Arithmetic

/-- Actual full-source atoms after exact raw-protocol marginalization. -/
theorem selectedData_localAtoms_of_chains {a B : ℕ} (d : MStarDataDiv a)
    (hB : 0 < B) (theta : ℕ → ℝ) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℕ → ℤ) (L0 k : ℕ → ℕ) (τ : ℕ → ℝ)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log B)
    (hμ : ∀ᶠ Y in atTop, 36 ≤ (neutralData d B theta).mean Y)
    (hθ : ∀ᶠ Y in atTop, 0 < theta Y)
    (hchains : ∀ᶠ Y in atTop, ∀ s ∈ range ((neutralData d B theta).Q Y),
      ∀ w : (neutralData d B theta).Remainder Y s,
      ∀ x₀ : (neutralData d B theta).Source Y,
        Nonempty ((neutralData d B theta).ActualAtomChain B Y s w angle hangle
          (vbar Y) (L0 Y) (k Y) (τ Y) x₀ ktype c₀ ha hk hc₀ htype)) :
    (selectedData d B theta angle vbar L0 k τ).LocalAtoms hB := by
  filter_upwards [hμ, hθ, hchains] with Y hμY hθY hchainsY
  intro s hs w word e
  change weightedEventMass ((neutralData d B theta).reference Y)
      {x | (neutralData d B theta).code hB Y s w x = word ∧
        (selectedData d B theta angle vbar L0 k τ).pivotCounts Y s w x = e} ≤
    weightedEventMass ((neutralData d B theta).reference Y)
      {x | (selectedData d B theta angle vbar L0 k τ).pivotCounts Y s w x = e} *
      Real.exp (-(neutralData d B theta).score Y e)
  simp_rw [selectedData_pivot]
  exact (neutralData d B theta).actual_local_atom_of_chains hB Y s w angle hangle
    (vbar Y) (L0 Y) (k Y) (τ Y) ktype c₀ ha hk hc₀ htype hlog hμY hθY
    (hchainsY s hs w) word e

/-- The complete genuine full-source local-atom theorem for the actual selected data. -/
theorem localAtoms_selectedData {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    {bottom : ℝ} (hbottom : 0 < bottom) (κ c₀ : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|) :
    (selectedData d B
      (atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
      (logRatio a B) (vbar d) (L0 d bottom)
      (atomK d bottom κ)
      (reserveThreshold d (logRatio a B))).LocalAtoms (by omega : 0 < B) := by
  let angle := logRatio a B
  let cstar := paperReserveConstant angle
  let theta := atomTheta d κ (paperAtomConstant angle κ cstar)
  let C := neutralData d B theta
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have hcstar : 0 < cstar := paperReserveConstant_pos hangle
  have hconstant : 0 < paperAtomConstant angle κ cstar := paperAtomConstant_pos hangle hcstar
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hlog : Real.log a * angle = Real.log B := by
    dsimp only [angle, logRatio]
    field_simp [(Real.log_pos ha).ne']
  have hparam : HasOptimizedParameters C B := neutralData_parameters d B theta
  have hchains := OptimizedAtoms.actualAtomChain_of_optimizedParameters C hparam
    hB hbottom κ c₀ cstar hk hc₀ hcstar htype (fun _ => rfl)
  have hμ : ∀ᶠ Y in atTop, 36 ≤ C.mean Y :=
    by simpa only [OptimizedAtoms.mean_eq_optimized C hparam] using (mu_tendsto d).eventually_ge_atTop 36
  have hθ : ∀ᶠ Y in atTop, 0 < theta Y := by
    filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0] with Y hH
    exact div_pos (mul_pos hconstant (cellWidth_pos hH)) (varrho_pos d Y)
  apply selectedData_localAtoms_of_chains d (by omega : 0 < B) theta angle hangle
    (vbar d) (L0 d bottom) (atomK d bottom κ)
    (reserveThreshold d angle) κ c₀ ha hk hc₀ htype hlog hμ hθ
  filter_upwards [hchains] with Y hchainsY
  intro s hs w x₀
  exact hchainsY s w (vbar d Y) x₀

#print axioms selectedData_localAtoms_of_chains
#print axioms localAtoms_selectedData
end LambertDigits.Rates.Arithmetic
