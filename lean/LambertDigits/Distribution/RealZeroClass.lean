import LambertDigits.Foundations.Analytic.RealZeroNoHit

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Distribution
open LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: lem:zero:class (Lemma F.24). Source declaration: `LambertDigits.Normality.Divergence.ZeroWindow.classGoodProbabilityLiteral`.
-/
theorem realZeroClassLowerBound {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) {τ:ℝ} (hτ:0<τ) :
    ∀ᶠ N:ℝ in atTop,
      let f:=realPaperWindow d c r t ε η L N
      ∀ s:Fin (supportModulus f.w),
      (∀ j∈Ioc 0 f.S,f.modelHit d c r t s.val j≤1/4) →
      f.Upsilon d c r t s.val≤(Parameter.order L:ℝ)/10 →
      (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j)) *
        (1-4*f.Phi d c r t s.val/(3*f.M₀ c t))-
      (1+f.Phi d c r t s.val/f.M₀ c t)*
        (2*Real.exp (-((2*Parameter.order L-2:ℕ):ℝ))+
          2*Parameter.epsilon1 L*Real.exp ((Parameter.order L:ℝ)/10))-τ≤
      f.classGoodProbability d c r t N s :=
  LambertDigits.Foundations.Analytic.realZeroClassLowerUniform d hc ht hη hL hτ

/-- Paper: lem:zero:class (Lemma F.24). Source declaration: `LambertDigits.Normality.Divergence.literal_bonferroni_remainder_tendsto_zero`.
-/
theorem realZeroClassErrorTendsto {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:1≤L) :
    Tendsto (realZeroClassRemainder d c r t ε η L) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.realZeroClassRemainderTendsto d hc ht hη hL

/-- Paper: zero:nohit. Source declaration: `LambertDigits.Resonance.ZeroBlocks.class_noHit_lower_of_tuples`.
-/
theorem realZeroNoHitLowerBound {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) {τ:ℝ} (hτ:0<τ) :
    ∀ᶠ N:ℝ in atTop,
      let f:=realPaperWindow d c r t ε η L N
      ∀s:Fin (supportModulus f.w),
      f.Upsilon d c r t s.val≤(Parameter.order L:ℝ)/10 →
      (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j))-
        2*Real.exp (-2*(Parameter.order L:ℝ))-
        2*Parameter.epsilon1 L*Real.exp ((Parameter.order L:ℝ)/10)-τ≤
        zeroNoHitProbability f d c r t N s :=
  LambertDigits.Foundations.Analytic.realZeroNoHitLowerUniform d hc ht hη hL hτ

/-- Paper: zero:nohit. Source declaration: `LambertDigits.Resonance.ZeroBlocks.class_noHit_lower_of_tuples`.
-/
theorem realZeroNoHitWithRemainder {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) :
    ∀ᶠ N:ℝ in atTop,
      let f:=realPaperWindow d c r t ε η L N
      ∀s:Fin (supportModulus f.w),
      f.Upsilon d c r t s.val≤(Parameter.order L:ℝ)/10 →
      (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j))-
        2*Real.exp (-2*(Parameter.order L:ℝ))-
        2*Parameter.epsilon1 L*Real.exp ((Parameter.order L:ℝ)/10)-
        realZeroClassRemainder d c r t ε η L N≤zeroNoHitProbability f d c r t N s :=
  LambertDigits.Foundations.Analytic.realZeroNoHitLower d hc ht hη hL

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.realZeroClassLowerBound
#print axioms LambertDigits.Distribution.realZeroClassErrorTendsto
#print axioms LambertDigits.Distribution.realZeroNoHitLowerBound
#print axioms LambertDigits.Distribution.realZeroNoHitWithRemainder
