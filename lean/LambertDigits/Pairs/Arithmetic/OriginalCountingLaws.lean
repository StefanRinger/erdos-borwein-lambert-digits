import LambertDigits.Pairs.Arithmetic.CountingWindowLaws
import LambertDigits.Pairs.Arithmetic.OriginalCellEmbedding

/-! # Proposition in its original height/subcell coordinates
-/
noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The literal N_{j+1,rho,gamma}(m) converge jointly, with m uniform in its
original time phase, to independent Poisson variables of the stated rates. -/
theorem markedCountingPhaseLaw (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (fun Y => uniformCountLaw
      (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ.val Y)
      (paperCellCounts d r R)) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (paperCellRates d r R ψ.val))) := by
  simpa only [paperCellSelectedCount d r R hr, paperCellSelectedRate] using
    selectedMarkedPhaseWeak d r R R hr hR hR
      (paperCellEmbedding r R ((c ^ r) ^ R)) hl hex ψ

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The actual unconditioned uniform sample converges to the equal mixture
of the original phase-dependent independent Poisson laws. -/
theorem markedCountingMixtureLaw (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0)) :
    Tendsto (fun Y => uniformCountLaw (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) (paperCellCounts d r R)) l
      (𝓝 (equalPhaseMixture (fun ψ : Fin (LambertDigits.Binary.phasePeriod r t) =>
        LambertDigits.Probability.poissonVectorDistribution (paperCellRates d r R ψ.val)))) := by
  simpa only [paperCellSelectedCount d r R hr, paperCellSelectedRate] using
    selectedMarkedMixtureWeak d r R R hr hR hR
      (paperCellEmbedding r R ((c ^ r) ^ R)) hl hex

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed-mean criterion. -/
theorem markedCountingPhaseLawOfSignedMean (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0)
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (fun Y => uniformCountLaw
      (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ.val Y)
      (paperCellCounts d r R)) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (paperCellRates d r R ψ.val))) := by
  simpa only [paperCellSelectedCount d r R hr, paperCellSelectedRate] using
    selectedMarkedPhaseWeakOfSignedMean d r R R hr hR hR
      (paperCellEmbedding r R ((c ^ r) ^ R)) hl hupper ψ

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed-mean criterion. -/
theorem markedCountingMixtureLawOfSignedMean (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0) :
    Tendsto (fun Y => uniformCountLaw (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) (paperCellCounts d r R)) l
      (𝓝 (equalPhaseMixture (fun ψ : Fin (LambertDigits.Binary.phasePeriod r t) =>
        LambertDigits.Probability.poissonVectorDistribution (paperCellRates d r R ψ.val)))) := by
  simpa only [paperCellSelectedCount d r R hr, paperCellSelectedRate] using
    selectedMarkedMixtureWeakOfSignedMean d r R R hr hR hR
      (paperCellEmbedding r R ((c ^ r) ^ R)) hl hupper

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The exact original joint laws, including their equal phase mixture. -/
def OriginalJointCountingLaw (r R : ℕ) (l : Filter ℝ) : Prop :=
  (∀ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
    Tendsto (fun Y => uniformCountLaw
      (LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ.val Y)
      (paperCellCounts d r R)) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (paperCellRates d r R ψ.val)))) ∧
  Tendsto (fun Y => uniformCountLaw (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) (paperCellCounts d r R)) l
    (𝓝 (equalPhaseMixture (fun ψ : Fin (LambertDigits.Binary.phasePeriod r t) =>
      LambertDigits.Probability.poissonVectorDistribution (paperCellRates d r R ψ.val))))

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
Every prescribed set of real output scales is retained unchanged. -/
theorem markedCountingLawsOnScales (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    (Ys : Set ℝ) (hex : Tendsto (d.paperExcess r R) (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    OriginalJointCountingLaw d r R (atTop ⊓ 𝓟 Ys) :=
  ⟨markedCountingPhaseLaw d r R hr hR inf_le_left hex,
    markedCountingMixtureLaw d r R hr hR inf_le_left hex⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The same original scale set works simultaneously for every fixed window. -/
theorem markedAllWindowsOnScales (r : ℕ) (hr : 0 < r) (Ys : Set ℝ)
    (hex : ∀ R : ℕ, 0 < R → Tendsto (d.paperExcess r R) (atTop ⊓ 𝓟 Ys) (𝓝 0)) :
    ∀ R : ℕ, 0 < R → OriginalJointCountingLaw d r R (atTop ⊓ 𝓟 Ys) :=
  fun R hR => markedCountingLawsOnScales d r R hr hR Ys (hex R hR)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed-mean criterion. -/
theorem markedCountingLawsOnScalesOfSignedMean (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    (Ys : Set ℝ)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) :
    OriginalJointCountingLaw d r R (atTop ⊓ 𝓟 Ys) :=
  ⟨markedCountingPhaseLawOfSignedMean d r R hr hR inf_le_left hupper,
    markedCountingMixtureLawOfSignedMean d r R hr hR inf_le_left hupper⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), signed-mean criterion. -/
theorem markedAllWindowsOnScalesOfSignedMean (r : ℕ) (hr : 0 < r) (Ys : Set ℝ)
    (hupper : ∀ R : ℕ, 0 < R →
      limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) (atTop ⊓ 𝓟 Ys) ≤ 0) :
    ∀ R : ℕ, 0 < R → OriginalJointCountingLaw d r R (atTop ⊓ 𝓟 Ys) :=
  fun R hR => markedCountingLawsOnScalesOfSignedMean d r R hr hR Ys (hupper R hR)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.markedCountingPhaseLaw
#print axioms LambertDigits.Pairs.Arithmetic.markedCountingMixtureLaw
#print axioms LambertDigits.Pairs.Arithmetic.markedAllWindowsOnScalesOfSignedMean
