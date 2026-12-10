import LambertDigits.Profiles.Adaptive.PositiveFrameData
import LambertDigits.Profiles.Adaptive.PositiveAtomEntropy

/-! # The atom, finite-entropy and alphabet fields of the actual profile frame -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveFramework LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual frame model has
finite entropy after coding, with the full Poisson law and no support cutoff.
-/
theorem positiveFrameScaleModelFiniteEntropy
    (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    ∀ a, finiteEntropy ((positiveFrameScale ψ f B c Γ s Y C).p a)
      ((positiveFrameScale ψ f B c Γ s Y C).zStar a) := by
  intro a
  exact couplingEncodedModelFiniteEntropy (C a) (frameSourceCode B s Y) (frameCounterCode B s Y)

/-- Paper: prop:positive (Proposition F.32), the genuine model belongs
to the full common digit alphabet, uniformly even at massless coded inputs.
-/
theorem positiveFrameScaleModelAlphabet
    (ψ : ℕ → ℤ) (f : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    ∀ θ a w z d, (positiveFrameScale ψ f B c Γ s Y C).modelName θ a w z d ∈
      digitsAlphabet B (ell Y) := by
  intro θ a w z d
  exact recordModelNamesInAlphabet hB f ψ a ((frameRestCode B s Y).decode w)
    ((frameCounterCode B s Y).decode z) d

/-- Paper: prop:positive (Proposition F.32), nonnegative gains in the
literal frame, including natural-number codes outside the record image.
-/
theorem positiveFrameScaleGainNonnegEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    (f : ℕ → ℕ) (B : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ C : ∀ a : Fin (frameworkModulus (dilation s Y)),
        ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
          (offsets B s Y) (primeWindow s Y) a,
      ∀ a w e, 0 ≤ (positiveFrameScale ψ f B c Γ s Y C).gain a w e := by
  filter_upwards [recordPivotGainNonnegEventually hK hs B] with Y hY C a w e
  exact hY ((frameCoarseCode B s Y).decode e)

/-- Paper: prop:positive (Proposition F.32), the complete atom field of
the actual frame on the encoded common source. No atom hypothesis remains.
-/
theorem positiveFrameScaleAtomBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    (f : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ C : ∀ a : Fin (frameworkModulus (dilation s Y)),
        ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
          (offsets B s Y) (primeWindow s Y) a,
      ∀ θ a w x e,
        (∑' ω, if (positiveFrameScale ψ f B c Γ s Y C).modelName θ a w
              ((positiveFrameScale ψ f B c Γ s Y C).zStar a ω) = x ∧
            (positiveFrameScale ψ f B c Γ s Y C).eta a w
              ((positiveFrameScale ψ f B c Γ s Y C).zStar a ω) = e
          then (positiveFrameScale ψ f B c Γ s Y C).p a ω else 0) ≤
        (∑' ω, if (positiveFrameScale ψ f B c Γ s Y C).eta a w
            ((positiveFrameScale ψ f B c Γ s Y C).zStar a ω) = e
          then (positiveFrameScale ψ f B c Γ s Y C).p a ω else 0) *
          (2 : ℝ)^(-(positiveFrameScale ψ f B c Γ s Y C).gain a w e) := by
  filter_upwards [encodedCouplingDigitAtomBoundEventually hK hs hB f]
    with Y hY C θ a w x e
  have h := jointAtomBoundEncodedRecord (frameCoarseCode B s Y)
    ((frameSourceCode B s Y).naturalLaw (C a).law).mass
    (fun n => recordModelNames B f ψ a ((frameRestCode B s Y).decode w)
      ((frameSourceCode B s Y).decode n).2)
    (fun n => candidateCoarseRecord f B c Γ s Y a ((frameRestCode B s Y).decode w)
      ((frameSourceCode B s Y).decode n).2)
    (fun e => pivotGainBits (intervalCap c Γ s Y)
      (Fintype.card (hiddenCoordinate e)))
    (fun x e => hY a (C a) (frameSourceCode B s Y) ((frameRestCode B s Y).decode w) e x) x e
  have hdecode : ∀ z, (frameCounterCode B s Y).decode
      ((frameCounterCode B s Y).encode z) = z :=
    fun z => (frameCounterCode B s Y).leftInverse z
  simp only [positiveFrameScale,imageMass,Prod.mk.injEq,hdecode] at h ⊢
  convert h using 2
  congr 1
  funext ω
  split_ifs <;> rfl

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameScaleModelFiniteEntropy
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameScaleModelAlphabet
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameScaleGainNonnegEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameScaleAtomBoundEventually
