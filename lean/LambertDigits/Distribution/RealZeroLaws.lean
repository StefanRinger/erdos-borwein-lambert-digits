import LambertDigits.Foundations.Analytic.RealZeroLiteralLaws
noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Distribution
open LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Sieve.RelativeSieve

/-- Paper: lem:zero:laws (Lemma F.23). Source declaration: `LambertDigits.Normality.Divergence.literalCoreLawEventually`.
-/
theorem realZeroCoreLaws {a c r t L : ℕ} (d : MStarDataDiv a)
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
              realZeroCoreRemainder d.P₀ (Parameter.order L) N :=
  LambertDigits.Foundations.Analytic.realLiteralCoreLaw d hc ht hη hL

/-- Paper: lem:zero:laws (Lemma F.23). Source declaration: `LambertDigits.Normality.Divergence.literalCoreRemainder_tendsto_zero`.
-/
theorem realZeroCoreRemainder {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Tendsto (fun N : ℝ => (realZeroSiteCount P B η N : ℝ) ^ (2 * k + 1) *
      realZeroCoreRemainder P k N) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.realLiteralCoreRemainderTendsto hdiv hB hη k

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.realZeroCoreLaws
#print axioms LambertDigits.Distribution.realZeroCoreRemainder
