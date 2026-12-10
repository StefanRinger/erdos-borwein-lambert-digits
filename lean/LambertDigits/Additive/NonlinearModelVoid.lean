import LambertDigits.Additive.NonlinearVoidCriterion
import LambertDigits.Additive.NonlinearFieldNormalization

/-! # The actual nonlinear model void lower bound at every real scale -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
nonlinear model field has the claimed universal empty-cell lower bound,
with all atom, entropy, geometry and upper-intensity inputs discharged. -/
theorem fieldVoidEventually {alpha η : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : Couplings alpha Y,
      Real.exp (-1)-ε ≤ (field alpha η Y K).empty := by
  have ha0 : 0 < alpha := by linarith
  have hη1 : η ≤ 1 := by linarith
  obtain ⟨A,hA,hK⟩ := fieldNormalizedBudgetEventually ha0 ha3 hη hηhalf
  obtain ⟨δ,hδ,Y₀,hcrit⟩ := voidCriterion ha A 2 1 hA.le (by norm_num) (by norm_num) ε hε
  filter_upwards [hK,eventually_ge_atTop Y₀,
    scaleTendsto.eventually_ge_atTop 1,PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    marginLtWordLengthEventually ha0 ha3,
    (incidenceRatioTendsto ha0 ha3 hη hη1).eventually (ge_mem_nhds (by norm_num : (1 : ℝ)<2)),
    fieldAtomsEventually ha0 η,fieldIntensityUpperEventually ha0 ha3 hη hηhalf hδ]
    with Y hK hY hlam hnu hx hI hatom hb K
  have hcut := fieldCutoffBounds (by linarith : 0 ≤ PaperParameter.nu Y)
  exact hcrit Y hY (field alpha η Y K) (incidenceCount alpha η Y)
    ((PaperArray.smallBudget Y+1)^2) (PaperArray.mStar Y) (fieldMultiplicity alpha η Y)
    (fieldGeometryAtScale alpha hηhalf hlam hnu K) (cellCountPositive hη hη1 hx)
    hI hcut.2 hcut.1 (hK K) (hatom K) (hb K)

end LambertDigits.Additive.Nonlinear
