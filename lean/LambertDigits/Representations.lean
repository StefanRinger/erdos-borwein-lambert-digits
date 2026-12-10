import LambertDigits.VocabularyCore

/-! # Representations and equal values

English statements for the paper.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology symmDiff
namespace LambertDigits

/-- Theorem 4.1 (thm:additive-shift). Nonvalues and multiplicities of n+w(n) satisfy the lower bounds and every finite Poisson law on natural and real dyadic scales. -/
theorem additive_shift_poisson_laws :
    ∀ {w : ℕ → ℕ} (hw : PrimeUnitAdditive w),
    (((∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → (Real.exp (-1) - ε) * Y ≤ (dyadicNonvalueCount w Y : ℝ)) ∧
    Real.exp (-1) ≤
      lowerNaturalDensity (positiveImage (additiveShift w))ᶜ ∧
    (∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → c * x ≤ (multipleRepresentationCount w x : ℝ))) ∧
    (∀ k : ℕ,
      Tendsto (naturalFrequency (fun m => representationCount w m = k)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ))) ∧
      Tendsto (dyadicMean (fun m => if representationCount w m = k then 1 else 0)) atTop
        (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      |naturalFrequency (fun m => representationCount w m = k) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε ∧
      |dyadicMean (fun m => if representationCount w m = k then 1 else 0) X -
        Real.exp (-1) / (Nat.factorial k : ℝ)| < ε) ∧
    (Tendsto (naturalFrequency (fun m => representationCount w m = 0)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (naturalFrequency (fun m => representationCount w m = 1)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (naturalFrequency (fun m => 2 ≤ representationCount w m)) atTop
      (𝓝 (1 - 2 * Real.exp (-1))))) ∧
    Tendsto (naturalFrequency
      (fun m => m ∈ positiveImage (additiveShift w))) atTop
      (𝓝 (1 - Real.exp (-1))) ∧
    ∀ {r : ℕ} (rho : Fin r → ℤ), Function.Injective rho →
      Tendsto (dyadicVectorDistribution
        (shiftedCounts (representationCount w) rho)) atTop
        (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
      Tendsto (prefixVectorDistribution
        (shiftedCounts (representationCount w) rho)) atTop
        (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
      ∀ v : Fin r → ℕ,
        Tendsto (naturalFrequency (fun m =>
          shiftedCounts (representationCount w) rho m = v)) atTop
          (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) ∧
        Tendsto (dyadicMean
          (fun m => if shiftedCounts (representationCount w) rho m = v then 1 else 0)) atTop
          (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) := by
  exact @LambertDigits.Distribution.additiveShift

/-- Corollary 4.4 (cor:additive-shift-pairs). Repeated sources have density exp(−1), and distinct ordered source pairs satisfy the independent lower bound of coefficient one. -/
theorem additive_shift_repeated_sources :
    ∀ {w : ℕ→ℕ} (hw : PrimeUnitAdditive w),
    (∀ε : ℝ,0<ε→∃X₀ : ℝ,1 ≤ X₀ ∧ ∀X : ℝ,X₀ ≤ X→
      (Real.exp (-1)-ε)*X ≤ (repeatedSourceCount w X : ℝ)) ∧
    (∀ε : ℝ,0<ε→∃N₀ : ℕ,1 ≤ N₀ ∧ ∀N : ℕ,N₀ ≤ N→
      (1-ε)*(N : ℝ) ≤ (orderedCollisionCount w N : ℝ)) ∧
    Tendsto (fun X : ℝ=>(repeatedSourceCount w X : ℝ)/X)
      atTop (𝓝 (Real.exp (-1))) := by
  exact @LambertDigits.Distribution.additiveShiftPairs

/-- Corollary 4.5 (cor:additive-shift-extensions). Bounded prime values, nonlinear prime-factor shifts, and finite nonvalue patterns obey the stated lower bounds and natural or dyadic Poisson laws. -/
theorem additive_shift_extensions :
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w) (C : ℕ)
        (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
        (hdiv : activeSetDivergence (additiveActivePrimes w)),
    0 < activePrimeGcd w C ∧ activePrimeGcd w C ≤ C ∧
    (∀ b : ℕ,
      0 ≤ shiftResidueDensity w (activePrimeGcd w C) b ∧
      shiftResidueDensity w (activePrimeGcd w C) b ≤ 1 ∧
      Tendsto (naturalFrequency
        (fun n => (n+w n)%activePrimeGcd w C=b)) atTop
        (𝓝 (shiftResidueDensity w (activePrimeGcd w C) b))) ∧
    (∑ b ∈ range (activePrimeGcd w C),
      shiftResidueDensity w (activePrimeGcd w C) b)=1) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w) (C : ℕ)
        (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
        (hdiv : activeSetDivergence (additiveActivePrimes w)),
    let g := activePrimeGcd w C
    (∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      Real.exp (-(g : ℝ)*shiftResidueDensity w g b)-ε ≤
        (g : ℝ)/Y*(phaseDyadicVoidCount w g b Y : ℝ)) ∧
    hasDyadicNonvalueLowerBound w (phaseVoidConstant w g) ∧
    hasPrefixNonvalueLowerBound w (phaseVoidConstant w g) ∧
    Real.exp (-1) ≤ phaseVoidConstant w g) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w) (C : ℕ)
        (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → w p ≤ C)
        (hdiv : activeSetDivergence (additiveActivePrimes w)),
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (phaseVoidConstant w (activePrimeGcd w C)-ε)*X ≤
        (repeatedSourceCount w X : ℝ)) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w) (C : ℕ)
        (hC : 1≤C) (hbound : ∀ p : ℕ, p.Prime → w p≤C)
        (hdiv : activeSetDivergence (additiveActivePrimes w)),
    let g := activePrimeGcd w C
    (∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
      (phaseCollisionConstant w g-ε)*(N : ℝ)≤(orderedCollisionCount w N : ℝ)) ∧
      1≤phaseCollisionConstant w g) ∧
    (∀ (w : ℕ → ℕ) {c : ℕ} (hc : 1 ≤ c)
        (hprime : ∀ p : ℕ, p.Prime → w p = c),
    activePrimeGcd w c = c) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w)
        {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
        (b : Fin c) (v : ℕ),
    Tendsto (fun Y : ℝ => (c : ℝ)/Y*(phaseDyadicAtomCount w c b v Y : ℝ))
      atTop (𝓝 (phasePoissonAtom w c b v))) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w)
        {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c)
        (b : Fin c) (v : ℕ),
    Tendsto (fun X : ℝ => (c : ℝ)/X*(phasePrefixAtomCount w c b v X : ℝ))
      atTop (𝓝 (phasePoissonAtom w c b v))) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w)
        {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c) (v : ℕ),
    Tendsto (fun Y : ℝ =>
      (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter (fun m => representationCount w m=v)).card : ℝ)/Y)
      atTop (𝓝 ((∑ b : Fin c, phasePoissonAtom w c b v)/(c : ℝ)))) ∧
    (∀ {w : ℕ → ℕ} (hw : isNonnegativeAdditive w)
        {c : ℕ} (hc : 0<c) (hprime : ∀ p : ℕ, p.Prime → w p=c) (v : ℕ),
    Tendsto (naturalFrequency (fun m => representationCount w m=v))
      atTop (𝓝 ((∑ b : Fin c, phasePoissonAtom w c b v)/(c : ℝ)))) ∧
    (∀ {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3),
    hasDyadicNonvalueLowerBound (powerFactorCountShift alpha) (Real.exp (-1)) ∧
    hasPrefixNonvalueLowerBound (powerFactorCountShift alpha) (Real.exp (-1)) ∧
    Real.exp (-1) ≤ lowerNaturalDensity
      (positiveImage (additiveShift (powerFactorCountShift alpha)))ᶜ) ∧
    (∀ {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3),
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.exp (-1)-ε)*X ≤ (repeatedSourceCount (powerFactorCountShift alpha) X : ℝ)) ∧
    (∀ {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3),
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (1-ε)*X ≤ (orderedCollisionCount (powerFactorCountShift alpha) ⌊X⌋₊ : ℝ)) ∧
    (∀ {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3)
        {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho),
    Tendsto (dyadicVectorDistribution
      (shiftedCounts (representationCount (powerFactorCountShift alpha)) rho)) atTop
      (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (prefixVectorDistribution
      (shiftedCounts (representationCount (powerFactorCountShift alpha)) rho)) atTop
      (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (naturalFrequency (fun m =>
        shiftedCounts (representationCount (powerFactorCountShift alpha)) rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ)))) ∧
    (∀ {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) (k : ℕ),
    Tendsto (naturalFrequency (fun m => representationCount (powerFactorCountShift alpha) m = k)) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial k : ℝ)))) ∧
    (∀ {w : ℕ → ℕ} (hw : PrimeUnitAdditive w) (F : Finset ℕ),
    (∀ε : ℝ,0<ε → ∃Y₀ : ℝ,1≤Y₀ ∧ ∀Y : ℝ,Y₀≤Y →
      (Real.exp (-(F.card : ℝ))-ε)*Y≤
        (dyadicCount (fun m => ∀f∈F,representationCount w (m+f)=0) Y : ℝ)) ∧
    (∀ε : ℝ,0<ε → ∃X₀ : ℝ,1≤X₀ ∧ ∀X : ℝ,X₀≤X →
      (Real.exp (-(F.card : ℝ))-ε)*X≤
        (prefixCount (fun m => ∀f∈F,representationCount w (m+f)=0) X : ℝ)) ∧
    Real.exp (-(F.card : ℝ)) ≤ lowerNaturalDensity {m | ∀f∈F,representationCount w (m+f)=0}) ∧
    (∀ {w : ℕ → ℕ} (hw : PrimeUnitAdditive w)
        (F : Finset ℕ) (hF : F.Nonempty),
    Tendsto (naturalFrequency (fun m => ∀ f ∈ F, representationCount w (m + f) = 0))
      atTop (𝓝 (Real.exp (-(F.card : ℝ)))) ∧
    Tendsto (dyadicMean
      (fun m => if ∀ f ∈ F, representationCount w (m + f) = 0 then 1 else 0))
      atTop (𝓝 (Real.exp (-(F.card : ℝ))))) := by
  exact ⟨@LambertDigits.Distribution.boundedPrimeResidueDensities,
    @LambertDigits.Distribution.boundedPrimeNonvalues,
    @LambertDigits.Distribution.boundedPrimeRepeatedSources,
    @LambertDigits.Distribution.boundedPrimeOrderedCollisions,
    @LambertDigits.Additive.constantPrimeGcdEq,
    @LambertDigits.Distribution.constantPrimeDyadicPhaseAtoms,
    @LambertDigits.Distribution.constantPrimeNaturalPhaseAtoms,
    @LambertDigits.Distribution.constantPrimeDyadicMixture,
    @LambertDigits.Distribution.constantPrimeNaturalMixture,
    @LambertDigits.Distribution.nonlinearNonvalues,
    @LambertDigits.Distribution.nonlinearRepeatedSources,
    @LambertDigits.Distribution.nonlinearOrderedCollisions,
    @LambertDigits.Distribution.nonlinearJointLaws,
    @LambertDigits.Distribution.nonlinearNaturalAtom,
    @LambertDigits.Distribution.nonvaluePatternLowerBounds,
    @LambertDigits.Distribution.nonvaluePatternLaws⟩

/-- Corollary 4.6 (cor:eps-almost-all). The cumulative source and pair counts have the Erdős–Sárközy–Pomerance asymptotics, also under the sufficient cumulative upper test. -/
theorem cumulative_equal_value_asymptotics :
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (Real.exp (-1)-ε)*x≤(partnerSourceCount x : ℝ)) ∧
    (∀ε : ℝ,0<ε → ∃x₀ : ℝ,1≤x₀ ∧ ∀x : ℝ,x₀≤x →
      (1/2-ε)*x≤(unorderedOmegaCollisionCount x : ℝ)) ∧
    (∃C : ℝ,0<C ∧ ∀x : ℝ,1≤x → (unorderedOmegaCollisionCount x : ℝ)≤C*x) ∧
    equalValueAsymptotics atTop ∧
    (hasCumulativeCollisionUpperBound → equalValueAsymptotics atTop) := by
  exact @LambertDigits.Distribution.epsAlmostAll

/-- Corollary 4.7 (cor:single-gap). Every fixed-gap marked equality has its real-scale asymptotic, with the explicit prime-factor rates and positive divisor-ratio constants. -/
theorem fixed_gap_equal_value_laws :
    (∀ {c t : ℕ} (d : PureLocalFactors c t)
        (b : ℕ) (hb : 1 ≤ b) (m : ℤ) (S : Set (ℤ × ℤ)),
    ∃ κ : ℝ, hasGapPhaseDensity d b m S κ ∧
      Tendsto (normalizedGapPrefixCount d b m S) atTop (𝓝 κ)) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*Real.sqrt (Real.pi*logLogScale x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun n => ArithmeticFunction.cardDistinctFactors n=ArithmeticFunction.cardDistinctFactors (n+b))).card : ℝ)-1| ≤
            C*fixedGapErrorRate x) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*Real.sqrt (Real.pi*logLogScale x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun n => ArithmeticFunction.cardFactors n=ArithmeticFunction.cardFactors (n+b))).card : ℝ)-1| ≤
            C*fixedGapErrorRate x) ∧
    (∀ (a a' : ℕ),
    Tendsto (fun x : ℝ =>
      (((Finset.Ioc 0 ⌊x⌋₊).filter
        (fun n => a'*divisorOddPart (n+1)=a*divisorOddPart n)).card : ℝ)/x)
      atTop (𝓝 (divisorRatioConstant a a'))) ∧
    (0 < divisorEqualityConstant ∧
      Tendsto (fun x : ℝ => (2*Real.sqrt (Real.pi*logLogScale x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun n => divisorCount n=divisorCount (n+1))).card : ℝ))
        atTop (𝓝 divisorEqualityConstant)) ∧
    (∀ {a a' : ℕ} (ha : Odd a) (ha' : Odd a')
        (hcop : Nat.Coprime a a') (m : ℤ),
    0 < divisorRatioConstant a a' ∧
      Tendsto (fun x : ℝ => (2*Real.sqrt (Real.pi*logLogScale x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n =>
          (divisorCount (n+1) : ℝ)=
            (2 : ℝ)^m*(a : ℝ)/(a' : ℝ)*(divisorCount n : ℝ))).card : ℝ))
        atTop (𝓝 (divisorRatioConstant a a'))) ∧
    (divisorEqualityConstant = divisorRatioConstant 1 1) := by
  exact ⟨@LambertDigits.Distribution.singleGapOnEveryRealScale,
    @LambertDigits.Distribution.omegaEqualPrefixRate,
    @LambertDigits.Distribution.bigOmegaEqualPrefixRate,
    @LambertDigits.Distribution.tauRatioConstantDensity,
    @LambertDigits.Distribution.tauEqualityLaw,
    @LambertDigits.Distribution.tauRatioLaw,
    rfl⟩

end LambertDigits
