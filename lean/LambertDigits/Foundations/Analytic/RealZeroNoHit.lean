import LambertDigits.Foundations.Analytic.ZeroNoHitFinite

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:nohit, unmarked finite tests are contained in the common class error.
-/
theorem zeroUnmarkedRemainderLeClass {a c:ℕ} (f:ZeroWindow) (d:MStarDataDiv a)
    (hc:2≤c) (t:ℕ) {N:ℝ} {k u:ℕ} (hsieve:f.SieveSetup N k u) :
    f.tupleRemainder N k*(∑m∈range (2*k),((Ioc 0 f.S).card.choose m:ℝ))≤
      f.tupleRemainder N k*f.tupleTestCount k (f.M₀ c t) := by
  have hM : 0<f.M₀ c t := by
    unfold ZeroWindow.M₀
    have hcpos : (0:ℝ)<c := by exact_mod_cast (show 0<c by omega)
    positivity
  apply mul_le_mul_of_nonneg_left _ (ZeroWindow.tupleRemainder_nonneg hsieve)
  unfold ZeroWindow.tupleTestCount
  exact le_add_of_nonneg_right (by positivity)

/-- Paper: zero:nohit, the actual no-hit event with the printed exponential factors and a common real-source error.
-/
theorem realZeroNoHitLower {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) :
    ∀ᶠ N:ℝ in atTop,
      let f:=realPaperWindow d c r t ε η L N
      ∀s:Fin (supportModulus f.w),
      f.Upsilon d c r t s.val≤(Parameter.order L:ℝ)/10 →
      (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j))-
        2*Real.exp (-2*(Parameter.order L:ℝ))-
        2*Parameter.epsilon1 L*Real.exp ((Parameter.order L:ℝ)/10)-
        realZeroClassRemainder d c r t ε η L N≤zeroNoHitProbability f d c r t N s := by
  have hk : 1≤Parameter.order L := by unfold Parameter.order; nlinarith
  filter_upwards [realPaperWindowSieveSetup d hc ht hη hL,
    (realZeroSmallCutoffTendsto d.active_divergence).eventually
      (exceptional_primes_eventually_below d)] with N hsieve hS
  dsimp only
  intro s hmean
  let f:=realPaperWindow d c r t ε η L N
  have hmean' : (∑j∈Ioc 0 f.S,f.modelHit d c r t s.val j)≤(Parameter.order L:ℝ)/10 :=
    (sum_le_sum (fun j _=>f.modelHit_le_hitProbability d c r t s.val j)).trans hmean
  have h:=zeroNoHitFinite f d hc r t N (Parameter.order L) (Parameter.level L)
    hsieve hk hS s hmean' (Parameter.epsilon1 L) (by unfold Parameter.epsilon1; positivity)
  have he:=zeroUnmarkedRemainderLeClass f d hc t hsieve
  change _≤realZeroClassRemainder d c r t ε η L N at he
  linarith

/-- Paper: zero:nohit, the full displayed no-hit bound with uniform o (1) over original real scales.
-/
theorem realZeroNoHitLowerUniform {a c r t L:ℕ} (d:MStarDataDiv a)
    {ε η:ℝ} (hc:2≤c) (ht:1≤t) (hη:0<η) (hL:22≤L) {τ:ℝ} (hτ:0<τ) :
    ∀ᶠ N:ℝ in atTop,
      let f:=realPaperWindow d c r t ε η L N
      ∀s:Fin (supportModulus f.w),
      f.Upsilon d c r t s.val≤(Parameter.order L:ℝ)/10 →
      (∏j∈Ioc 0 f.S,(1-f.modelHit d c r t s.val j))-
        2*Real.exp (-2*(Parameter.order L:ℝ))-
        2*Parameter.epsilon1 L*Real.exp ((Parameter.order L:ℝ)/10)-τ≤
        zeroNoHitProbability f d c r t N s := by
  filter_upwards [realZeroNoHitLower d hc ht hη hL,
    (realZeroClassRemainderTendsto d hc ht hη (by omega : 1≤L)).eventually
      (gt_mem_nhds hτ)] with N hN hR
  dsimp only at hN ⊢
  intro s hmean
  have h:=hN s hmean
  linarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.zeroUnmarkedRemainderLeClass
#print axioms LambertDigits.Foundations.Analytic.realZeroNoHitLower
#print axioms LambertDigits.Foundations.Analytic.realZeroNoHitLowerUniform
