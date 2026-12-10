import LambertDigits.Profiles.Adaptive.PositiveFrameData
import LambertDigits.Profiles.Adaptive.PositiveSourceLaws
import LambertDigits.Profiles.Adaptive.PositiveFrameworkFiniteEntropy
import LambertDigits.Profiles.Adaptive.PositiveRecoveryEntropy

/-! # Exact source, discrepancy and remainder fields of the profile frame -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport PositiveFramework PositiveSource PositiveRecovery
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the literal uniform arithmetic source
is unchanged by coding its entire joint coupling.
-/
theorem positiveFrameSourceLaw (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    ∀ a n, imageMass ((positiveFrameScale ψ f B c Γ s Y C).p a)
      ((positiveFrameScale ψ f B c Γ s Y C).source a) n =
        uniformMass (residueClassesSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a) n := by
  intro a n
  change imageMass ((frameSourceCode B s Y).naturalLaw (C a).law).mass
    (fun k => ((frameSourceCode B s Y).decode k).1) n = _
  rw [(frameSourceCode B s Y).naturalLawPushforward (C a).law Prod.fst]
  simpa only [DiscreteDistribution.image_mass, imageMass, counterProbeEqFrameworkProbe]
    using (C a).source n

/-- Paper: prop:positive (Proposition F.32), every event is preserved by the
lossless common-source code.
-/
theorem sourceEventEncoded {Ω : Type} (code : SourceCode Ω)
    (L : DiscreteDistribution Ω) (E : Ω → Prop) :
    (∑' k, if E (code.decode k) then (code.naturalLaw L).mass k else 0) =
      L.eventMass E := by
  have h := congrFun (code.naturalLawPushforward L (fun ω => decide (E ω))) true
  simpa only [imageMass,decide_eq_true_eq,DiscreteDistribution.eventMass] using h

/-- Paper: prop:positive (Proposition F.32), the one vector coupling error
remains exactly the proved discrepancy after both count vectors are coded.
-/
theorem positiveFrameCouplingError (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    ∀ a, (∑' k, if (positiveFrameScale ψ f B c Γ s Y C).Z a k ≠
      (positiveFrameScale ψ f B c Γ s Y C).zStar a k
      then (positiveFrameScale ψ f B c Γ s Y C).p a k else 0) ≤ 4/(lambda Y)^4 := by
  change ∀ a : Fin (frameworkModulus (dilation s Y)), _
  intro a
  change (∑' k, if (frameCounterCode B s Y).encode
      (count (offsets B s Y) (primeWindow s Y) ((frameSourceCode B s Y).decode k).1) ≠
      (frameCounterCode B s Y).encode ((frameSourceCode B s Y).decode k).2
    then ((frameSourceCode B s Y).naturalLaw (C a).law).mass k else 0) ≤ _
  simp only [(frameCounterCode B s Y).leftInverse.injective.ne_iff]
  convert (sourceEventEncoded (frameSourceCode B s Y) (C a).law
    (fun nz : FrameState B s Y =>
      count (offsets B s Y) (primeWindow s Y) nz.1 ≠ nz.2)).le.trans (C a).error using 1
  apply tsum_congr
  intro k
  split_ifs <;> rfl

/-- Paper: prop:positive (Proposition F.32), the coded finite rest observation
has exactly the actual progression-sample entropy.
-/
theorem positiveFrameRestEntropy (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a)
    (a : Fin (frameworkModulus (dilation s Y))) :
    discreteEntropyBit ((positiveFrameScale ψ f B c Γ s Y C).p a)
      ((positiveFrameScale ψ f B c Γ s Y C).W a) =
        (LambertDigits.Averages.progressionSample (sampleScale s Y)
          (frameworkModulus (dilation s Y)) a.val (framework_modulus_pos _) hN).H
          (fun n => fullRestRecord ψ f B s Y ⟨a,n⟩) := by
  change discreteEntropyBit (imageMass (C a).law.mass (frameSourceCode B s Y).encode)
    (fun k => frameRest ψ f B s Y a ((frameSourceCode B s Y).decode k).1) = _
  rw [entropyEncoded (frameSourceCode B s Y) (C a).law.sum.summable
    (fun nz : FrameState B s Y => frameRest ψ f B s Y a nz.1)]
  have he : imageMass (C a).law.mass (fun nz => frameRest ψ f B s Y a nz.1) =
      imageMass (C a).law.mass (fun nz => (frameRestCode B s Y).encode
        (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩)) := by
    apply pushforwardEqOnSupport
    intro nz hnz
    have hn : nz.1 ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a := by
      by_contra hn
      exact hnz ((C a).zeroOutsideSource hn nz.2)
    exact if_pos hn
  calc
    _ = discreteEntropyBit (C a).law.mass (fun nz => (frameRestCode B s Y).encode
        (fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩)) := by
      unfold discreteEntropyBit
      rw [he]
    _ = discreteEntropyBit (C a).law.mass
        (fun nz => fullRestRecord ψ f B s Y ⟨a,(nz.1 : ℤ)⟩) :=
      entropyEncodedObservation (frameRestCode B s Y) (C a).law.sum.summable _
    _ = _ := arithmeticSourceEntropy (C a) (framework_modulus_pos _) hN
      (fun n : ℤ => fullRestRecord ψ f B s Y ⟨a,n⟩)

/-- Paper: prop:positive (Proposition F.32), exact identity of the frame's
normalized AP-average rest entropy and the already proved actual cost.
-/
theorem positiveFrameRestCost (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    (positiveFrameScale ψ f B c Γ s Y C).meanRemainderEntropy /
      ((positiveFrameScale ψ f B c Γ s Y C).M *
        (positiveFrameScale ψ f B c Γ s Y C).ell : ℝ) = fullRestAPCost ψ f B s Y := by
  rw [fullRestAPCost,dif_pos hN]
  unfold FrameworkScale.meanRemainderEntropy
  change ((∑ a : Fin (frameworkModulus (dilation s Y)),
      discreteEntropyBit ((positiveFrameScale ψ f B c Γ s Y C).p a)
        ((positiveFrameScale ψ f B c Γ s Y C).W a)) /
      (frameworkModulus (dilation s Y) : ℝ)) /
      ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card * (ell Y : ℝ)) = _
  congr 1
  rw [div_eq_mul_inv,one_div,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact positiveFrameRestEntropy ψ f B c Γ s Y hN C a

end LambertDigits.Profiles.Adaptive.Adaptive
