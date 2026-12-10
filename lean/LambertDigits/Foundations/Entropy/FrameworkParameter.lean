import LambertDigits.Foundations.Entropy.FrameworkData
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Elementary parameter and filter connections for the framework -/

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

theorem framework_modulus_pos (D : ℕ) : 0 < frameworkModulus D := by
  apply Nat.mul_pos (LambertDigits.Arithmetic.Model.divisor_modulus_pos D)
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

theorem dilatation_pos {D d : ℕ} (hd : d ∈ dilations D) : 0 < d :=
  lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hd).1

theorem dilatation_le {D d : ℕ} (hd : d ∈ dilations D) : d ≤ D :=
  (Finset.mem_Ioc.mp hd).2

theorem dilations_card (D : ℕ) : (dilations D).card = D - D / 2 := by
  exact Nat.card_Ioc _ _

theorem dilations_card_pos {D : ℕ} (hD : 0 < D) : 0 < (dilations D).card := by
  rw [dilations_card]
  exact Nat.sub_pos_of_lt (Nat.div_lt_self hD (by decide : 1 < 2))

theorem framework_scales_tendsto (𝒴 : Set ℝ) :
    Tendsto (fun Y : ℝ => Y) (FrameworkData.scalesFilter 𝒴) atTop :=
  inf_le_left

theorem framework_scales_eventually_pos (𝒴 : Set ℝ) :
    ∀ᶠ Y in FrameworkData.scalesFilter 𝒴, 0 < Y :=
  (framework_scales_tendsto 𝒴).eventually_gt_atTop 0

namespace FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] {F : FrameworkData Θ} {μ : Measure Θ}
    {𝒴 : Set ℝ} (hF : F.Assumptions μ 𝒴)

include hF

theorem capacity_rate_tendsto :
    Tendsto (fun Y => Real.logb 2 (F.K (F.scale Y).ell) / ((F.scale Y).ell : ℝ))
      (scalesFilter 𝒴) (𝓝 F.h) :=
  hF.alphabet_rate.comp hF.ell_tendsto

theorem inverse_length_tendsto :
    Tendsto (fun Y => 1 / ((F.scale Y).ell : ℝ)) (scalesFilter 𝒴) (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp hF.ell_tendsto

theorem eventual_positive_dimensions :
    ∀ᶠ Y in scalesFilter 𝒴,
      0 < (F.scale Y).ell ∧ 0 < (F.scale Y).M ∧ 0 < (F.scale Y).N Y := by
  filter_upwards [hF.ell_tendsto.eventually_gt_atTop 0,
    hF.D_tendsto.eventually_gt_atTop 0, framework_scales_eventually_pos 𝒴]
    with Y hl hD hY
  refine ⟨hl, dilations_card_pos hD, ?_⟩
  exact mul_pos (by exact_mod_cast hD) hY

/-- The finite entropy cost of the coupling, divided by `M*ell`, vanishes.
This is the dimension bookkeeping used before the arithmetic or local estimates. -/
theorem coupling_cost_tendsto :
    Tendsto (fun Y => 1 / ((F.scale Y).M * (F.scale Y).ell : ℝ) +
      F.error Y * (Real.logb 2 (F.K (F.scale Y).ell) / ((F.scale Y).ell : ℝ)))
      (scalesFilter 𝒴) (𝓝 0) := by
  have hflag : Tendsto (fun Y => 1 / ((F.scale Y).M * (F.scale Y).ell : ℝ))
      (scalesFilter 𝒴) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (inverse_length_tendsto hF)
    filter_upwards [(eventual_positive_dimensions hF)] with Y hY
    have hl : (0 : ℝ) < (F.scale Y).ell := by exact_mod_cast hY.1
    have hMnat : 1 ≤ (F.scale Y).M := hY.2.1
    have hM : (1 : ℝ) ≤ (F.scale Y).M := by exact_mod_cast hMnat
    exact one_div_le_one_div_of_le hl (by nlinarith)
  have hproduct := hF.errorZero.mul (capacity_rate_tendsto hF)
  simpa only [zero_mul, add_zero] using hflag.add hproduct

end FrameworkData

#print axioms framework_modulus_pos
#print axioms FrameworkData.coupling_cost_tendsto

end LambertDigits.Foundations.Entropy
