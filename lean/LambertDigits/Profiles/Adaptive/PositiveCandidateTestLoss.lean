import LambertDigits.Profiles.Adaptive.PositiveRetainedCandidates

/-! # The real rest-test loss under the full, dependent coupling -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Profiles.Adaptive.PositiveCoverage
open LambertDigits.Arithmetic.Model

/-- Paper: prop:positive (Proposition F.32), event inclusion only on the positive-mass support suffices.
-/
theorem eventMassMonoOnSupport {A : Type} (p : DiscreteDistribution A)
    (E F : A→Prop) (hEF : ∀ a,p.mass a≠0 → E a → F a) :
    p.eventMass E ≤ p.eventMass F := by
  unfold DiscreteDistribution.eventMass
  apply Summable.tsum_le_tsum _ (p.event_summable E) (p.event_summable F)
  intro a
  by_cases hp : p.mass a=0
  · simp [hp]
  · by_cases he : E a
    · simp [he,hEF a hp he]
    · by_cases hf : F a
      · simpa only [he,hf,if_false,if_true] using p.nonneg a
      · simp [he,hf]
end LambertDigits.Profiles.Adaptive.PositiveCoverage

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveCandidates PositiveCoverage LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the decoded candidate-test failure is covered by the actual V-tail and square exception on the same coupling.
-/
theorem candidateRestTestLoss {ψ : ℕ→ℤ} {f : ℕ→ℕ} (hf : IsFactorCount f)
    {B : ℕ} {c Γ : ℝ} {s : ℕ→ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ)≤sampleScale s Y)
    (hP : ∀ p∈primeWindow s Y,dilation s Y<p)
    (hL : 0<blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y≤ell Y)
    (a : Fin (frameworkModulus (dilation s Y)))
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)
    (i : Offset (offsets B s Y)) (hi : i∈originalCandidateSet B c Γ s Y a.val) :
    C.law.eventMass (fun nz => ¬candidateRestTest f B c Γ s Y a
      (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩) i) ≤
        C.law.eventMass (fun nz => candidateSourceBad s Y i.val nz.1) := by
  apply eventMassMonoOnSupport
  intro nz hp hbad
  have hn : nz.1∈probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a := by
    by_contra hn
    exact hp (C.zeroOutsideSource hn nz.2)
  obtain ⟨dj,hj,rfl⟩ := mem_image.mp hi
  by_contra hgood
  apply hbad
  exact ⟨dj,hj,rfl,candidateDecodedRemainderGood hf hN hP hL hfit hn hj hgood⟩

/-- Paper: prop:positive (Proposition F.32), the actual W-dependent test has a common vanishing failure bound for every original candidate and every AP coupling.
-/
theorem candidateRestTestLossEventually
    {ψ : ℕ→ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ→ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2≤B) {f : ℕ→ℕ} (hf : IsFactorCount f) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a,
      ∀ i∈originalCandidateSet B c Γ s Y a.val,
        C.law.eventMass (fun nz => ¬candidateRestTest f B c Γ s Y a
          (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩) i) ≤ candidateRestLoss s Y := by
  filter_upwards [candidateSourceBadCouplingEventually hK hs hB,readScaleEventually hK hs,
    primeWindowAboveDilation hK hs,(blockMarginTendsto hK hs).eventually_gt_atTop 0,
    pivotBoundariesFitEventually hK hs hB] with Y hbad hN hP hL hfit
  intro a C i hi
  exact (candidateRestTestLoss hf hN hP hL hfit a C i hi).trans (hbad a C i.val i.property)

/-- Paper: prop:positive (Proposition F.32), each original coordinate of the same coupling has its exact unconditional Poisson marginal.
-/
theorem couplingCoordinateWeightedLaw {B : ℕ} {s : ℕ→ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))}
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)
    (i : Offset (offsets B s Y)) (n : ℕ) :
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward C.law.mass (fun nz => nz.2 i) n =
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (poissonMean s Y) n := by
  classical
  have h := congrArg (fun p : DiscreteDistribution ℕ => p.mass n) (C.coordinateLaw i)
  simp only [DiscreteDistribution.image,DiscreteDistribution.image_mass,
    poissonDistribution,poissonMean,mean,one_div,LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward,
    LambertDigits.Digits.Foundation.PoissonCells.poissonWeight,PaperParameter.poissonMass,LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass,
    Set.indicator,Set.mem_setOf_eq] at h ⊢
  convert h using 1
  apply tsum_congr
  intro nz
  by_cases he : nz.2 i=n <;> simp only [he,if_true,if_false]

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateRestTestLossEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.couplingCoordinateWeightedLaw
