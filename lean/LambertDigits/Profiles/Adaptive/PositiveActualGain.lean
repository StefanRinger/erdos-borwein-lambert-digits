import LambertDigits.Profiles.Adaptive.PositiveCandidateTestLoss

/-! # The real expected model-record gain in every adaptive source class -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveCoverage PositiveTower LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the actual common-source bit gain, with the original dependent W and Z coordinates.
-/
def candidateGainMean (ψ : ℕ→ℤ) (f : ℕ→ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ→ℝ) (Y : ℝ)
    (a : Fin (frameworkModulus (dilation s Y)))
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a) : ℝ :=
  ∑' nz, C.law.mass nz * pivotGainBits (intervalCap c Γ s Y)
    (Fintype.card (hiddenCoordinate (candidateCoarseRecord f B c Γ s Y a
      (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩) nz.2)))

/-- Paper: prop:positive (Proposition F.32), the genuine expected record gain has only central-Poisson and actual arithmetic test losses.
-/
theorem candidateGainMeanLowerEventually
    {ψ : ℕ→ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ→ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2≤B) {f : ℕ→ℕ} (hf : IsFactorCount f) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a,
      ((originalCandidateSet B c Γ s Y a.val).card : ℝ)*
        (1-1/(radius s Y)^2-candidateRestLoss s Y)*logb 2 (1/intervalCap c Γ s Y) ≤
          candidateGainMean ψ f B c Γ s Y a C := by
  filter_upwards [candidateRestTestLossEventually hK hs hB hf,
    (poissonMeanTendsto hK hs).eventually_gt_atTop 0,
    (radiusTendsto hK hs).eventually_gt_atTop 0,
    intervalCapBoundsEventually hK hs] with Y hrest hmu hu hθ
  intro a C
  have h := recordGainMeanLower C.law.mass C.law.nonneg C.law.sum
    (fun nz => nz.2) hmu hu hθ.1 hθ.2.le (originalCandidateSet B c Γ s Y a.val)
    (fun i _ n => couplingCoordinateWeightedLaw C i n)
    (fun nz i => candidateRestTest f B c Γ s Y a (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩) i)
    (candidateRestLoss s Y) (fun i hi => ?_)
  · exact h
  · have hh := hrest a C i hi
    simp only [weightedEventMass,Set.indicator,Set.mem_setOf_eq,DiscreteDistribution.eventMass] at hh ⊢
    convert hh using 1
    apply tsum_congr
    intro nz
    by_cases he : ¬candidateRestTest f B c Γ s Y a (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩) i
    · simp only [he,if_true]
    · simp only [he,if_false]

/-- Paper: prop:positive (Proposition F.32), the actual average expected gain over the original equal-weight residue classes.
-/
def candidateGainAPMean (ψ : ℕ→ℤ) (f : ℕ→ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ→ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) : ℝ :=
  (∑ a, candidateGainMean ψ f B c Γ s Y a (C a))/(frameworkModulus (dilation s Y) : ℝ)

/-- Paper: prop:positive (Proposition F.32), the combined one-candidate loss.
-/
def candidateTotalLoss (s : ℕ→ℝ) (Y : ℝ) : ℝ :=
  1/(radius s Y)^2+candidateRestLoss s Y

/-- Paper: prop:positive (Proposition F.32), the complete one-candidate loss vanishes through all scales.
-/
theorem candidateTotalLossTendsto
    {ψ : ℕ→ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ→ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (candidateTotalLoss s) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ)≠0)).comp (radiusTendsto hK hs))
  change Tendsto (fun Y => 1/(radius s Y)^2+candidateRestLoss s Y) atTop (𝓝 0)
  simpa only [one_div,Function.comp_def,zero_add] using h.add (candidateRestLossTendsto hK hs)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateGainMeanLowerEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateTotalLossTendsto
