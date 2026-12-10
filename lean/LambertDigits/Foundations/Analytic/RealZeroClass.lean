import LambertDigits.Foundations.Analytic.RealZeroLiteralLaws
import LambertDigits.Normality.Divergence.ZeroResidueAverages

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:zero:class (Lemma F.24), the exact common real-source absolute error.
-/
def realZeroClassRemainder {a:ℕ} (d:MStarDataDiv a) (c r t:ℕ) (ε η:ℝ) (L:ℕ) (N:ℝ) : ℝ :=
  let f:=realPaperWindow d c r t ε η L N
  f.tupleRemainder N (Parameter.order L) * f.tupleTestCount (Parameter.order L) (f.M₀ c t)

/-- Paper: lem:zero:class (Lemma F.24), exact agreement with the printed threshold.
-/
theorem realPaperWindowThreshold {a:ℕ} (d:MStarDataDiv a) (c r t:ℕ) (ε η:ℝ) (L:ℕ) (N:ℝ) :
    (realPaperWindow d c r t ε η L N).M₀ c t = Parameter.threshold (c^t) ε := by
  simp only [ZeroWindow.M₀,realPaperWindow,Parameter.threshold]
  ring

/-- Paper: lem:zero:class (Lemma F.24), the total marked and unmarked error vanishes on the original real scale.
-/
theorem realZeroClassRemainderTendsto {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:1≤L) :
    Tendsto (realZeroClassRemainder d c r t ε η L) atTop (𝓝 0) := by
  have hB : 2≤c^t := hc.trans (Nat.le_pow (by omega))
  have hk : 1≤Parameter.order L := by unfold Parameter.order; nlinarith
  have hM : 0<Parameter.threshold (c^t) ε := by
    unfold Parameter.threshold
    have hb : (0:ℝ)<c^t := by positivity
    positivity
  convert realZeroClassActualRemainderTendsto d.active_divergence hB hη hk hM using 1
  funext N
  unfold realZeroClassRemainder
  dsimp only
  rw [realPaperWindowThreshold]
  simp only [ZeroWindow.tupleRemainder,ZeroWindow.tupleTestCount,realPaperWindow,
    realZeroTupleRemainder,realZeroSupportModulus,zeroClassTestCount]

/-- Paper: lem:zero:class (Lemma F.24), the printed two-factor lower bound with one common actual remainder for every residue class.
-/
theorem realZeroClassLower {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) :
    ∀ᶠ N:ℝ in atTop,
      let f:=realPaperWindow d c r t ε η L N
      ∀ s:Fin (supportModulus f.w),
      (∀ j∈Ioc 0 f.S,f.modelHit d c r t s.val j≤1/4) →
      f.Upsilon d c r t s.val≤(Parameter.order L:ℝ)/10 →
      (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j)) *
        (1-4*f.Phi d c r t s.val/(3*f.M₀ c t))-
      (1+f.Phi d c r t s.val/f.M₀ c t)*
        (2*Real.exp (-((2*Parameter.order L-2:ℕ):ℝ))+
          2*Parameter.epsilon1 L*Real.exp ((Parameter.order L:ℝ)/10))-
      realZeroClassRemainder d c r t ε η L N≤f.classGoodProbability d c r t N s := by
  have hk : 2≤Parameter.order L := by unfold Parameter.order; nlinarith
  filter_upwards [realPaperWindowSieveSetup d hc ht hη hL,
    (realZeroSmallCutoffTendsto d.active_divergence).eventually
      (exceptional_primes_eventually_below d)] with N hsieve hS
  dsimp only
  intro s hquarter hmean
  let f:=realPaperWindow d c r t ε η L N
  have hmean' : (∑j∈Ioc 0 f.S,f.modelHit d c r t s.val j)≤(Parameter.order L:ℝ)/10 :=
    (sum_le_sum (fun j _=>f.modelHit_le_hitProbability d c r t s.val j)).trans hmean
  have hΦ : (∑j∈Ioc 0 f.S,f.modelTail d c r t s.val j)≤f.Phi d c r t s.val :=
    sum_le_sum (fun j _=>f.modelTail_le_tailExpectation d c r t s.val j)
  exact f.classGoodProbabilityLiteral d hc r t N (Parameter.order L) (Parameter.level L)
    hsieve hk hS s (f.Phi d c r t s.val) hquarter hmean' hΦ (Parameter.epsilon1 L)
      (by unfold Parameter.epsilon1; positivity)

/-- Paper: lem:zero:class (Lemma F.24), the literal uniform o (1) statement over every real source and every good residue class.
-/
theorem realZeroClassLowerUniform {a c r t L:ℕ} (d:MStarDataDiv a)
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
      f.classGoodProbability d c r t N s := by
  filter_upwards [realZeroClassLower d hc ht hη hL,
    (realZeroClassRemainderTendsto d hc ht hη (by omega : 1≤L)).eventually
      (gt_mem_nhds hτ)] with N hN hR
  dsimp only at hN ⊢
  intro s hquarter hmean
  have h:=hN s hquarter hmean
  linarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realPaperWindowThreshold
#print axioms LambertDigits.Foundations.Analytic.realZeroClassRemainderTendsto
#print axioms LambertDigits.Foundations.Analytic.realZeroClassLower
#print axioms LambertDigits.Foundations.Analytic.realZeroClassLowerUniform
