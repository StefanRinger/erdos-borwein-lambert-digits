import LambertDigits.Additive.PrimePreservingTruncation
import LambertDigits.Additive.ActivePrimeWindow
import LambertDigits.Additive.ColoredPoissonBudget

/-! # Exact active-parameter and colour transport under prime preservation

These are identities of the original arithmetic data. They allow the
phase field to use the truncated source function while retaining every
original active prime, colour, Poisson mean and weighted large-prime rest.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

variable {f w : ℕ → ℕ} (hprime : ∀ p : ℕ, p.Prime → f p = w p)

include hprime

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Prime preservation keeps every literal prime-colour reciprocal weight. -/
theorem primePreservingColorWeight (b : ℕ) : primeColorWeight f b = primeColorWeight w b := by
  funext p
  by_cases hp : p.Prime
  · simp only [primeColorWeight, hp, hprime p hp]
  · simp only [primeColorWeight, hp, false_and, ite_false]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The divergent colours and hence their exact gcd are unchanged. -/
theorem primePreservingColorGcd (C : ℕ) :
    divergentPrimeColors f C = divergentPrimeColors w C ∧
      activePrimeGcd f C = activePrimeGcd w C := by
  have h : divergentPrimeColors f C = divergentPrimeColors w C := by
    simp only [divergentPrimeColors, primePreservingColorWeight hprime]
  exact ⟨h, by simp only [activePrimeGcd, h]⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full actual active prime set is unchanged, with zero weights retained. -/
theorem primePreservingActiveSet : Active.primeSet f = Active.primeSet w := by
  ext p
  simp only [Active.primeSet, Set.mem_ofPred_eq]
  constructor
  · intro hp
    exact ⟨hp.1, by simpa only [hprime p hp.1] using hp.2⟩
  · intro hp
    exact ⟨hp.1, by simpa only [hprime p hp.1] using hp.2⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal active scale is unchanged on every real input. -/
theorem primePreservingActiveScale (Y : ℝ) : Active.activeScale f Y = Active.activeScale w Y := by
  simp only [Active.activeScale, primePreservingActiveSet hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The logarithmic active scale is unchanged. -/
theorem primePreservingLogScale (Y : ℝ) : Active.logScale f Y = Active.logScale w Y := by
  simp only [Active.logScale, primePreservingActiveScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual dilation cutoff is unchanged. -/
theorem primePreservingDilation (Y : ℝ) : Active.dilation f Y = Active.dilation w Y := by
  simp only [Active.dilation, primePreservingLogScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual sample scale N=DY is unchanged. -/
theorem primePreservingSampleScale (Y : ℝ) : Active.sampleScale f Y = Active.sampleScale w Y := by
  simp only [Active.sampleScale, primePreservingDilation hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual height margin is unchanged for the same fixed growth constant. -/
theorem primePreservingMargin (C : ℝ) (Y : ℝ) : Active.margin f C Y = Active.margin w C Y := by
  simp only [Active.margin, primePreservingActiveScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase-compatible word length is unchanged. -/
theorem primePreservingWordLength (C : ℝ) (g : ℕ) (Y : ℝ) :
    Active.wordLength f C g Y = Active.wordLength w C g Y := by
  simp only [Active.wordLength, primePreservingMargin hprime, primePreservingActiveScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The rounded prime cutoff is unchanged. -/
theorem primePreservingPrimeCutoff (Y : ℝ) : Active.primeCutoff f Y = Active.primeCutoff w Y := by
  simp only [Active.primeCutoff, primePreservingActiveScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every saturated modulus exponent is unchanged. -/
theorem primePreservingModulusExponent (Y : ℝ) (p : ℕ) :
    Active.modulusExponent f Y p = Active.modulusExponent w Y p := by
  simp only [Active.modulusExponent, primePreservingLogScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original common saturated arithmetic modulus is unchanged. -/
theorem primePreservingModulus (Y : ℝ) : Active.modulus f Y = Active.modulus w Y := by
  simp only [Active.modulus, primePreservingPrimeCutoff hprime, primePreservingModulusExponent hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual upper model-window endpoint is unchanged. -/
theorem primePreservingWindowUpper (Y : ℝ) : Active.windowUpper f Y = Active.windowUpper w Y := by
  simp only [Active.windowUpper, primePreservingSampleScale hprime, primePreservingActiveScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The logarithmic-square remainder cap is unchanged. -/
theorem primePreservingCap (Y : ℝ) : Active.cap f Y = Active.cap w Y := by
  simp only [Active.cap, primePreservingLogScale hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The entire original offset set is unchanged. -/
theorem primePreservingOffsets (C : ℝ) (g : ℕ) (Y : ℝ) :
    Active.offsets f C g Y = Active.offsets w C g Y := by
  simp only [Active.offsets, primePreservingDilation hprime,
    primePreservingWordLength hprime, primePreservingMargin hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual active prime window is unchanged at every real scale. -/
theorem primePreservingPrimeWindow (Y : ℝ) : Active.primeWindow f Y = Active.primeWindow w Y := by
  unfold Active.primeWindow LambertDigits.Pisot.Transfer.activeWindowPrimes
  rw [primePreservingPrimeCutoff hprime, primePreservingWindowUpper hprime]
  apply filter_congr
  intro p hp
  dsimp only
  rw [hprime p (Nat.mem_primesLE.mp hp).2]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true total Poisson mean is unchanged. -/
theorem primePreservingWindowMass (Y : ℝ) : Active.windowMass f Y = Active.windowMass w Y := by
  simp only [Active.windowMass, primePreservingPrimeWindow hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine active divergence hypothesis transports by exact set equality. -/
theorem primePreservingDivergence
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet w)) :
    LambertDigits.Normality.Divergence.ActivePrimeDivergence (Active.primeSet f) := by
  simpa only [primePreservingActiveSet hprime] using hdiv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual weighted large-prime remainder is unchanged. -/
theorem primePreservingLargePrimeCount (upper : ℝ) (n t : ℕ) :
    weightedLargePrimeCount f upper n t = weightedLargePrimeCount w upper n t := by
  apply sum_congr rfl
  intro p hp
  exact hprime p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The capped actual arithmetic rest is unchanged, even before a good event. -/
theorem primePreservingCappedRest (C cap : ℕ) (upper : ℝ) (n t : ℕ) :
    cappedWeightedPrimeRest f C cap upper n t = cappedWeightedPrimeRest w C cap upper n t := by
  simp only [cappedWeightedPrimeRest, primePreservingLargePrimeCount hprime]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original scalar colour is unchanged at every prime in the model window. -/
theorem primePreservingValueColor (C : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hfC : ∀ p ∈ P, f p ≤ C) (hwC : ∀ p ∈ P, w p ≤ C) :
    valueColor f C P hfC = valueColor w C P hwC := by
  funext p
  apply Fin.ext
  exact hprime p (hP p p.property)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The weighted arithmetic window count keeps the original prime values exactly. -/
theorem primePreservingWindowCounts (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    weightedPrimeCounts f T P n = weightedPrimeCounts w T P n := by
  funext t
  apply sum_congr rfl
  intro p _
  rw [hprime p (hP p p.property)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Transport the actual full colour coupling while leaving its joint law literal. -/
def primePreservingCoupling (C : ℕ) (T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hfC : ∀ p ∈ P, f p ≤ C) (hwC : ∀ p ∈ P, w p ≤ C)
    {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hwC) a) :
    ColorModelCoupling N ξ Q T P (valueColor f C P hfC) a where
  law := K.law
  arith_marginal := K.arith_marginal
  poisson_marginal := by
    rw [primePreservingValueColor hprime C P hP hfC hwC]
    exact K.poisson_marginal
  error := by
    rw [primePreservingValueColor hprime C P hP hfC hwC]
    exact K.error

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The transported coupling has exactly the original joint law, with no new
random variables and no added independence assumption. -/
theorem primePreservingCouplingLaw (C : ℕ) (T P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hfC : ∀ p ∈ P, f p ≤ C) (hwC : ∀ p ∈ P, w p ≤ C)
    {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hwC) a) :
    (primePreservingCoupling hprime C T P hP hfC hwC K).law = K.law := rfl

end LambertDigits.Additive
