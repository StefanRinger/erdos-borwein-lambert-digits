import LambertDigits.Profiles.Adaptive.PositiveAtomAdapter
import LambertDigits.Profiles.Adaptive.PositiveFrameworkFiniteEntropy

/-! # Exact finite-entropy and alphabet fields for the profile frame

Both the whole dependent coupling and the Poisson observable are coded
injectively. The full Poisson law has finite entropy; its support is not
truncated to make the frame field hold.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveFramework
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- A joint atom cap remains exact after coding its additional record.
Inaccessible natural-number records have zero mass on both sides. -/
theorem jointAtomBoundEncodedRecord {Ω α E : Type*} (C : SourceCode E)
    (p : Ω → ℝ) (A : Ω → α) (η : Ω → E) (g : E → ℝ)
    (hatom : ∀ a e,
      imageMass p (fun ω => (A ω,η ω)) (a,e) ≤
        imageMass p η e * (2 : ℝ)^(-g e)) :
    ∀ a e,
      imageMass p (fun ω => (A ω,C.encode (η ω))) (a,e) ≤
        imageMass p (fun ω => C.encode (η ω)) e * (2 : ℝ)^(-g (C.decode e)) := by
  intro a e
  by_cases he : ∃ z, C.encode z=e
  · obtain ⟨z,rfl⟩ := he
    rw [C.leftInverse z]
    simpa only [imageMass,Prod.mk.injEq,C.leftInverse.injective.eq_iff]
      using hatom a z
  · have hne : ∀ ω, C.encode (η ω)≠e := fun ω h => he ⟨η ω,h⟩
    simp only [imageMass,Prod.mk.injEq,hne,and_false,if_false,tsum_zero,zero_mul,le_refl]

end LambertDigits.Profiles.Adaptive.PositiveFramework

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveFramework LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), every true model name lies
in the common full base-B digit alphabet, for every rest and model state.
-/
theorem recordModelNamesInAlphabet {B : ℕ} (hB : 2 ≤ B)
    (f : ℕ → ℕ) (ψ : ℕ → ℤ) {s : ℕ → ℝ} {Y : ℝ}
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y)
    (z : Offset (offsets B s Y) → ℕ) (d : CandidateRow s Y) :
    recordModelNames B f ψ a w z d ∈ digitsAlphabet B (ell Y) :=
  model_digits_name_mem_alphabet (by omega : 0 < B) (ell Y)
    (recordModelSum B f ψ a w z d)

/-- Paper: prop:positive (Proposition F.32), all actual record gains
are nonnegative at every sufficiently large real scale.
-/
theorem recordPivotGainNonnegEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (B : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ e : Offset (offsets B s Y) → Option ℕ,
      0 ≤ pivotGainBits (intervalCap c Γ s Y)
        (Fintype.card (hiddenCoordinate e)) := by
  filter_upwards [intervalCapBoundsEventually hK hs] with Y hθ e
  exact pivotGainBitsNonneg hθ.1 hθ.2.le _

/-- Paper: prop:positive (Proposition F.32), the model coordinate of
the actual dependent source has exactly the full Poisson reference law.
-/
theorem couplingPoissonModelMass {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))}
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)
    (hμ : 0 ≤ poissonMean s Y) :
    imageMass C.law.mass Prod.snd =
      (poissonReferenceProduct (I := Offset (offsets B s Y)) (poissonMean s Y) hμ).mass := by
  funext z
  calc
    _ = (C.law.image Prod.snd).mass z := rfl
    _ = (poissonLaw (offsets B s Y) (primeWindow s Y)).mass z :=
      congrArg (fun p => p.mass z) C.model
    _ = _ := by
      simp only [poisson_law_mass,poissonReferenceProduct,natProductLaw,
        poissonDistribution,poissonMean,mean,one_div]

/-- Paper: prop:positive (Proposition F.32), the true model coordinate
has finite entropy on the original common coupling, without truncation.
-/
theorem couplingModelFiniteEntropy {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))}
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a) :
    finiteEntropy C.law.mass Prod.snd := by
  unfold finiteEntropy
  rw [couplingPoissonModelMass C (poissonMeanNonneg s Y)]
  simpa only [Real.negMulLog] using
    (poisson_product_neg_mul_log_summable (I := Offset (offsets B s Y)) (poissonMeanNonneg s Y))

/-- Paper: prop:positive (Proposition F.32), the exact finite-entropy
field of the frame after separately coding the common source and its
Poisson observable. Both codes are injective; all original dependence is kept.
-/
theorem couplingEncodedModelFiniteEntropy {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))}
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)
    (sourceCode : SourceCode (ℕ × (Offset (offsets B s Y) → ℕ)))
    (modelCode : SourceCode (Offset (offsets B s Y) → ℕ)) :
    finiteEntropy (sourceCode.naturalLaw C.law).mass
      (fun n => modelCode.encode (sourceCode.decode n).2) := by
  apply finiteEntropyEncodedSource sourceCode C.law.sum.summable
    (fun nz => modelCode.encode nz.2)
  exact finiteEntropyEncodedObservable modelCode C.law.sum.summable Prod.snd
    (couplingModelFiniteEntropy C)

/-- Paper: prop:positive (Proposition F.32), every function of the full
model vector has precisely the corresponding Poisson pushforward law.
-/
theorem couplingModelPushforward {α : Type*} {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))}
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)
    (hμ : 0 ≤ poissonMean s Y) (X : (Offset (offsets B s Y) → ℕ) → α) :
    imageMass C.law.mass (fun nz => X nz.2) =
      imageMass (poissonReferenceProduct (I := Offset (offsets B s Y))
        (poissonMean s Y) hμ).mass X := by
  rw [← pushforwardComposition C.law.sum.summable Prod.snd X,
    couplingPoissonModelMass C hμ]

/-- Paper: prop:positive (Proposition F.32), the same full-model law after
losslessly coding the dependent common source into the natural numbers.
-/
theorem encodedCouplingModelPushforward {α : Type} {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    {a : Fin (frameworkModulus (dilation s Y))}
    (C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)
    (sourceCode : SourceCode (ℕ × (Offset (offsets B s Y) → ℕ)))
    (hμ : 0 ≤ poissonMean s Y) (X : (Offset (offsets B s Y) → ℕ) → α) :
    imageMass (sourceCode.naturalLaw C.law).mass
      (fun n => X (sourceCode.decode n).2) =
      imageMass (poissonReferenceProduct (I := Offset (offsets B s Y))
        (poissonMean s Y) hμ).mass X := by
  rw [sourceCode.naturalLawPushforward C.law (fun nz => X nz.2)]
  exact couplingModelPushforward C hμ X

/-- Paper: prop:positive (Proposition F.32), the actual model-name/record
atom bound on every original coupling, with its source already encoded.
The arbitrary rest parameter remains fixed inside this model-only estimate.
-/
theorem encodedCouplingDigitAtomBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a,
      ∀ sourceCode : SourceCode (ℕ × (Offset (offsets B s Y) → ℕ)),
      ∀ w : FullRecordValue B s Y,
      ∀ e : Offset (offsets B s Y) → Option ℕ,
      ∀ x : CandidateRow s Y → Fin (ell Y) → ℕ,
        imageMass (sourceCode.naturalLaw C.law).mass
          (fun n => (recordModelNames B f ψ a w (sourceCode.decode n).2,
            candidateCoarseRecord f B c Γ s Y a w (sourceCode.decode n).2)) (x,e) ≤
        imageMass (sourceCode.naturalLaw C.law).mass
          (fun n => candidateCoarseRecord f B c Γ s Y a w (sourceCode.decode n).2) e *
            (2 : ℝ)^(-pivotGainBits (intervalCap c Γ s Y)
              (Fintype.card (hiddenCoordinate e))) := by
  filter_upwards [recordDigitAtomBoundEventually hK hs hB f] with Y hY
  obtain ⟨hμ,hatom⟩ := hY
  intro a C sourceCode w e x
  rw [encodedCouplingModelPushforward C sourceCode hμ.le
    (fun z => (recordModelNames B f ψ a w z,candidateCoarseRecord f B c Γ s Y a w z)),
    encodedCouplingModelPushforward C sourceCode hμ.le
      (candidateCoarseRecord f B c Γ s Y a w)]
  exact hatom a w e x

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.PositiveFramework.entropyDensityEncoded
#print axioms LambertDigits.Profiles.Adaptive.PositiveFramework.finiteEntropyEncodedObservable
#print axioms LambertDigits.Profiles.Adaptive.PositiveFramework.finiteEntropyEncodedSource
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordModelNamesInAlphabet
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordPivotGainNonnegEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.couplingPoissonModelMass
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.couplingModelFiniteEntropy
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.couplingEncodedModelFiniteEntropy
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.couplingModelPushforward
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.encodedCouplingModelPushforward
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.encodedCouplingDigitAtomBoundEventually
#print axioms LambertDigits.Profiles.Adaptive.PositiveFramework.jointAtomBoundEncodedRecord
