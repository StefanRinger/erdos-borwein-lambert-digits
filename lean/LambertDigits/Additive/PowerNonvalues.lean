import LambertDigits.Additive.NonlinearVoidRestoration
import LambertDigits.Additive.NonlinearOutputSources
import LambertDigits.Additive.NonlinearPositions
import LambertDigits.Additive.NonlinearExteriorRates
import LambertDigits.Additive.PowerSourceMass

/-! # Original nonlinear nonvalues and repeated sources, without correlation -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

namespace Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
inner nonlinear void is restored to the original arithmetic nonvalue word
test with its already proved genuine outside-source cost. -/
theorem innerVoidLeOutputExterior (alpha η Y : ℝ) :
    innerVoidSampleMean alpha η Y ≤
      outputWordMean alpha η Y (TameModel.emptyIndicator (powerOmegaShift alpha))+
        exteriorCellMean alpha η Y := by
  exact nonlinearInnerVoidSampleLeOutputExterior (powerOmegaShift alpha) (words η Y)
    (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) (PaperParameter.N Y)
    (PaperParameter.Q_pos Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
original inner-source void is an original output nonvalue up to a vanishing
true exterior-source mean, with no correlation hypothesis. -/
theorem innerVoidLeOutputEventually {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠY : ℝ in atTop,innerVoidSampleMean alpha η Y ≤
      outputWordMean alpha η Y (TameModel.emptyIndicator (powerOmegaShift alpha))+ε := by
  filter_upwards [(exteriorCellMeanTendsto ha ha3 hη hhalf).eventually
    (ge_mem_nhds hε)] with Y herr
  exact (innerVoidLeOutputExterior alpha η Y).trans (add_le_add le_rfl herr)

end Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
dyadic nonvalue test is exactly the original finite nonvalue count. -/
theorem powerVoidDyadicMean (alpha Y : ℝ) :
    dyadicMean (TameModel.emptyIndicator (powerOmegaShift alpha)) Y=
      (LambertDigits.Additive.Model.Vdyadic (powerOmegaShift alpha) Y : ℝ)/Y := by
  simp [dyadicMean,intervalSum,TameModel.emptyIndicator,LambertDigits.Additive.Model.Vdyadic,dyadicCount]
  congr 3
  ext m
  simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), through
every real dyadic scale the original nonlinear nonvalue proportion is at
least exp(-1)-o(1). All field, source, exterior and position inputs are proved;
no ordinary correlation input is used. -/
theorem powerVoidDyadicLowerEventually {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠY : ℝ in atTop,Real.exp (-1)-ε ≤ (LambertDigits.Additive.Model.Vdyadic (powerOmegaShift alpha) Y : ℝ)/Y := by
  have ha0 : 0 < alpha := by linarith
  let η : ℝ := min (1/4) (ε/32)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hhalf : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hηeps : η ≤ ε/32 := min_le_right _ _
  filter_upwards [Nonlinear.innerVoidLowerEventually ha ha3 hη hhalf (ε/4) (by positivity),
    Nonlinear.innerVoidLeOutputEventually ha0 ha3 hη hhalf (ε/4) (by positivity),
    Nonlinear.outputWordMeanUpperEventually ha0 ha3 (ε/4) (by positivity)]
    with Y hinner houter hposition
  have hp := hposition η hη (by linarith) (TameModel.emptyIndicator (powerOmegaShift alpha))
    (TameModel.empty_indicator_nonneg _) (TameModel.empty_indicator_le_one _)
  rw [powerVoidDyadicMean] at hp
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original nonlinear nonvalues have the exact dyadic lower-bound predicate,
without a correlation or density-existence assumption. -/
theorem powerDyadicNonvalues {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    dyadicLowerBound (powerOmegaShift alpha) (Real.exp (-1)) := by
  intro ε hε
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp
    ((powerVoidDyadicLowerEventually ha ha3 ε hε).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max 1 Y₀,le_max_left _ _,?_⟩
  intro Y hY
  have h := hY₀ Y ((le_max_right _ _).trans hY)
  exact (le_div_iff₀ (show 0 < Y by linarith [h.2])).mp h.1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), original
nonvalues have natural lower density at least exp(-1), through every real
prefix endpoint and independently of AS. -/
theorem powerGlobalNonvalues {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    globalLowerBound (powerOmegaShift alpha) (Real.exp (-1)) :=
  global_of_dyadic _ _ (powerDyadicNonvalues ha ha3)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
lower natural density of the original nonlinear nonvalue set has the
universal lower bound exp(-1), without AS. -/
theorem powerNonvalueLowerDensity {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage (shift (powerOmegaShift alpha)))ᶜ :=
  lowerDensity_of_global _ _ (powerGlobalNonvalues ha ha3)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original nonlinear repeated sources have the same exp(-1) lower-density
bound at every real prefix endpoint, with no correlation assumption. -/
theorem powerRepeatedSourcesLower {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    ∀ε : ℝ,0 < ε → ∃X₀ : ℝ,1 ≤ X₀ ∧ ∀X : ℝ,X₀ ≤ X →
      (Real.exp (-1)-ε)*X ≤ (repeatedSources (powerOmegaShift alpha) X : ℝ) :=
  powerRepeatedSourcesLowerFromVoids (by linarith) _ (powerGlobalNonvalues ha ha3)

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerDyadicNonvalues
#print axioms LambertDigits.Additive.powerGlobalNonvalues
#print axioms LambertDigits.Additive.powerRepeatedSourcesLower
