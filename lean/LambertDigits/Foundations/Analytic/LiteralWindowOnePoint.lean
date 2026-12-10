import LambertDigits.Foundations.Analytic.LiteralWeightedOnePoint
import LambertDigits.Normality.Divergence.ZeroFiniteExceptions

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:onepoint, exact weighted upper-active count on a finite prefix.
-/
theorem literalWindowPrimeOverflow {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 2 ≤ c) (hwz : f.w ≤ f.z) (hS : ∀ p ∈ d.S₀, p ≤ f.w) (X : ℕ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m),
      (1 + literalZeroHeight d c f.w m)) ≤
      (X : ℝ) * d.residueHeightMeanBound c * f.factorialTail d X := by
  have heq : (Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m) =
      (Ioc 0 X).filter (fun m => f.Δ + 1 ≤
        ((f.upperPrimes d X).filter (fun p => p ∣ m)).card) := by
    apply filter_congr
    intro m hm
    rw [← f.upperActivePrimes_eq d (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2]
    change f.Δ < d.upperActiveCount f.z m ↔ f.Δ + 1 ≤ d.upperActiveCount f.z m
    omega
  rw [heq]
  simpa only [ZeroWindow.factorialTail, mul_div_assoc] using
    literalWeightedPrimeOverflow d hc f.w hS (f.upperPrimes d X)
      (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
      (fun p hp => hwz.trans_lt (mem_filter.mp hp).2.2) X (f.Δ + 1)

/-- Paper: zero:onepoint, exact weighted active-core count on a finite prefix.
-/
theorem literalWindowCoreTail {a c X : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 2 ≤ c) (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hX : 0 < X)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ)),
      (1 + literalZeroHeight d c f.w m)) ≤
      (X : ℝ) * d.residueHeightMeanBound c * f.rankinTail d η := by
  have heq : (Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ)) =
      (Ioc 0 X).filter (fun m => f.cut <
        (primeProduct ((f.middlePrimes d).filter (fun p => p ∣ m)) : ℝ)) := by
    apply filter_congr
    intro m hm
    rw [f.activeCore_eq d (mem_Ioc.mp hm).1]
  rw [heq]
  have hh := literalWeightedCoreTail d hc f.w hS (f.middlePrimes d)
    (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2.2) hη hcut hX
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hh' := (div_le_iff₀ hXr).mp hh
  simpa only [ZeroWindow.rankinTail, mul_assoc, mul_comm, mul_left_comm] using hh'

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalWindowPrimeOverflow
#print axioms LambertDigits.Foundations.Analytic.literalWindowCoreTail
