import LambertDigits.Foundations.Analytic.RealZeroWindow
import LambertDigits.Normality.Divergence.ZeroLiteralLaws

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Sieve.RelativeSieve
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:zero:laws (Lemma F.23). One original real-scale threshold works
for all residue classes, selected sites, and bounded tests of the exact cores.
-/
theorem realLiteralCoreLaw {a c r t L : ℕ} (d : MStarDataDiv a)
    {ε η : ℝ} (hc : 2 ≤ c) (ht : 1 ≤ t) (hη : 0 < η) (hL : 22 ≤ L) :
    ∀ᶠ N : ℝ in atTop,
      let f := realPaperWindow d c r t ε η L N
      ∀ s : Fin (supportModulus f.w), ∀ T : Finset ℕ,
        T ⊆ Ioc 0 f.S → 0 < T.card → T.card ≤ 2 * Parameter.order L →
        ∀ F : (↥(f.primeWindow d) → Offset T → ℕ) → ℝ,
          (∀ v, 0 ≤ F v ∧ F v ≤ 1) →
          (∀ v ∈ (patternsSupport (I := Offset T) (J := ↥(f.primeWindow d))),
            F v ≠ 0 → ∀ j : Offset T,
              (patternsProduct T (f.primeWindow d) v j : ℝ) ≤ f.cut) →
          ∀ hSample : (probe (N : ℝ) (supportModulus f.w) s).Nonempty,
          |(arithmeticPrimePatternsLaw (N : ℝ) (supportModulus f.w) T
              (f.primeWindow d) s hSample).mean F -
            (primeIndependentBernoulli T (f.primeWindow d)
              (fun p => (f.primeWindow_prime d p.val p.property).pos)).mean F| ≤
            literalSieveEpsilon (Parameter.order L) *
              (primeIndependentBernoulli T (f.primeWindow d)
                (fun p => (f.primeWindow_prime d p.val p.property).pos)).mean F +
              realZeroCoreRemainder d.P₀ (Parameter.order L) N := by
  filter_upwards [realPaperWindowSieveSetup d hc ht hη hL,
    realZeroTupleRemainderLeCore d.P₀ (Parameter.order L)] with N hsieve hR
  dsimp only
  intro s T hTS hT hTk F hF hcut hSample
  have h := (realPaperWindow d c r t ε η L N).coreLawLiteral d (N : ℝ)
    (Parameter.order L) (Parameter.level L) hsieve s T hTS hT hTk F hF hcut
  have hR' : (realPaperWindow d c r t ε η L N).tupleRemainder (N : ℝ) (Parameter.order L) ≤
      realZeroCoreRemainder d.P₀ (Parameter.order L) N := by
    simpa only [ZeroWindow.tupleRemainder, realPaperWindow, realZeroTupleRemainder,
      realZeroSupportModulus] using hR
  exact h.trans (add_le_add le_rfl hR')

/-- Paper: lem:zero:laws (Lemma F.23). The printed additive remainder
vanishes after exactly S^(2k+1) possible site tests.
-/
theorem realLiteralCoreRemainderTendsto {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Tendsto (fun N : ℝ => (realZeroSiteCount P B η N : ℝ) ^ (2 * k + 1) *
      realZeroCoreRemainder P k N) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (realZeroCoreRemainderWeightedTendsto hdiv hB hη k (2 * k + 1))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    unfold realZeroCoreRemainder
    positivity
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
      (by unfold realZeroCoreRemainder; positivity)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realLiteralCoreLaw
#print axioms LambertDigits.Foundations.Analytic.realLiteralCoreRemainderTendsto
