import LambertDigits.Additive.GroupedModelVoid
import LambertDigits.Additive.GroupedRestorationRates
import LambertDigits.Additive.GroupedPatternOutputRates
import LambertDigits.Additive.PatternMean
import LambertDigits.Additive.PatternLowerTransfer

/-! # Correlation-free original nonvalue patterns on every real scale -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive
namespace GroupedTame
open PaperParameter TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual inner source patterns have the asserted lower coefficient after
all model and coupling inputs have been discharged, without AS. -/
theorem innerVoidLowerEventually (F : Finset ℕ) {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (hC : ∀p v : ℕ,p.Prime → 1≤v → f (p^v)≤C*v)
    {η : ℝ} (hη : 0<η) (hhalf : η≤1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠY : ℝ in atTop,Real.exp (-(F.card : ℝ))-ε≤ innerVoidSampleMean F f C Y η := by
  obtain ⟨YM,_,hM⟩ := TameParameters.model_coupling_threshold C
  filter_upwards [fieldVoidEventually F hf.additive C hC hη hhalf (ε/2) (by positivity),
    fieldVoidLeInnerEventually F hf C hη hhalf (ε/2) (by positivity),
    eventually_ge_atTop YM] with Y hv hs hYM
  let K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a :=
    fun a => Classical.choice (hM Y hYM a)
  have hl := hv (goodClass C Y) K
  have hu := hs K
  linarith

end GroupedTame

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
genuine tame source construction gives the original nonvalue-pattern
lower bound on all real dyadic scales, with no correlation input. -/
theorem tameNonvaluePatternDyadicLower {f : ℕ → ℕ} (hf : Class f)
    (hz : tame f) (F : Finset ℕ) :
    PatternDyadicLower f F (Real.exp (-(F.card : ℝ))) := by
  obtain ⟨C,hC1,hC⟩ := hz
  intro ε hε
  let η : ℝ := min (1/8) (ε/32)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hηquarter : η≤1/4 := (min_le_left _ _).trans (by norm_num)
  have hηhalf : η≤1/2 := by linarith
  have hηone : η≤1 := by linarith
  have hηε : η≤ε/32 := min_le_right _ _
  have he4 : 0<ε/4 := by positivity
  have hmain : ∀ᶠY : ℝ in atTop,
      Real.exp (-(F.card : ℝ))-ε≤ dyadicMean (patternVoidIndicator f F) Y := by
    filter_upwards [GroupedTame.innerVoidLowerEventually F hf C hC hη hηhalf (ε/4) he4,
      GroupedTame.innerVoidLeOutputEventually F hf C hC1 hC hη hηquarter (ε/4) he4,
      GroupedTame.outputSampleUpperEventually F C (ε/4) he4] with Y hl hi hp
    have hu := hp η hη hηone (patternVoidIndicator f F)
      (patternVoidIndicatorNonneg f F) (patternVoidIndicatorLeOne f F)
    linarith
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hmain
  refine ⟨max 1 Y₀,le_max_left _ _,?_⟩
  intro Y hY
  have hY1 : 1≤Y := (le_max_left _ _).trans hY
  have h := hY₀ Y ((le_max_right _ _).trans hY)
  rw [patternVoidDyadicMean] at h
  exact (le_div_iff₀ (by linarith : 0<Y)).mp h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original arbitrary additive function has the all-real-scale pattern bound.
The fixed prime-power cuts have been removed; no AS, model, intensity or
truncation assumption remains. -/
theorem nonvaluePatternDyadicLower {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) :
    PatternDyadicLower w F (Real.exp (-(F.card : ℝ))) :=
  patternLowerFromTame hw F _ (fun _ hf hz => tameNonvaluePatternDyadicLower hf hz F)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
same original pattern lower bound holds on every sufficiently large
natural prefix, independently of the correlation input. -/
theorem nonvaluePatternPrefixLower {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) :
    ∀ε : ℝ,0<ε → ∃X₀ : ℝ,1≤X₀ ∧ ∀X : ℝ,X₀≤X →
      (Real.exp (-(F.card : ℝ))-ε)*X≤
        (prefixCount (fun m => ∀f∈F,H w (m+f)=0) X : ℝ) :=
  patternPrefixLowerFromDyadic w F _ (nonvaluePatternDyadicLower hw F)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal lower natural density of the full nonvalue-pattern set is at
least exp(-|F|), with no correlation input. -/
theorem nonvaluePatternLowerNaturalDensity {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) :
    Real.exp (-(F.card : ℝ))≤ lowerNaturalDensity {m | ∀f∈F,H w (m+f)=0} :=
  patternLowerDensityFromDyadic w F _ (nonvaluePatternDyadicLower hw F)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.GroupedTame.innerVoidLowerEventually
#print axioms LambertDigits.Additive.tameNonvaluePatternDyadicLower
#print axioms LambertDigits.Additive.nonvaluePatternDyadicLower
#print axioms LambertDigits.Additive.nonvaluePatternPrefixLower
#print axioms LambertDigits.Additive.nonvaluePatternLowerNaturalDensity
