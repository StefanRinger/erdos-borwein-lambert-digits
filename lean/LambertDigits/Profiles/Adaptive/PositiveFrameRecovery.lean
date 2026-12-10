import LambertDigits.Profiles.Adaptive.PositiveFrameData
import LambertDigits.Profiles.Adaptive.PositiveSourceLaws
import LambertDigits.Profiles.Adaptive.PositiveRecoveryCost

/-! # Exact recovery cost of the single actual profile frame

Both reconstructed and true names are observations of the same residue mixture.
Lossless source coding, the exact source marginal and the actual record decoder
identify its conditional entropy with the already estimated ReadSample cost.
-/
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport PositiveFramework PositiveSource
open PositiveRecovery LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the frame reconstructs precisely
its actual truncated profile names on every arithmetic source point.
-/
theorem frameModelNamesAtSource
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    {a : Fin (frameworkModulus (dilation s Y))} {n : ℕ}
    (hn : n ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a) :
    recordModelNames B f ψ a
      ((frameRestCode B s Y).decode (frameRest ψ f B s Y a n))
      (count (offsets B s Y) (primeWindow s Y) n) =
        (fun d : RecoveryRow s Y => modelDigitsName B (ell Y)
          (profileTruncation B f ψ (readNumber d.val 0 (n : ℤ)) (extendedLength B Y))) := by
  have han : (⟨a,(n : ℤ)⟩ : ReadPoint s Y) ∈ (readSample s Y hN).s :=
    natSourceInMixture (framework_modulus_pos _) hN hn
  rw [frameRestAtSource hn]
  funext d
  unfold recordModelNames
  congr 1
  have h := recordModelSumAtSource (ψ := ψ) (B := B) hf hN hP han d
  simpa only [Int.toNat_natCast, readNumberNatCast, Nat.add_zero] using h

/-- Paper: prop:positive (Proposition F.32), exact conditional entropy of
reconstructed and true names in the concrete single common mixture.
There is no additional AP averaging or concavity loss.
-/
theorem positiveFrameRecoveryEntropy
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    conditionalEntropyBit (positiveFrameScale ψ f B c Γ s Y C).mixedMass
      ((positiveFrameScale ψ f B c Γ s Y C).reconstructedNames ())
      ((positiveFrameScale ψ f B c Γ s Y C).trueNames
        (fun _ : Unit => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) ()) =
          recoverySampleCost f ψ B s Y hN := by
  let X : Fin (frameworkModulus (dilation s Y)) × FrameState B s Y →
      RecoveryRow s Y → Fin (ell Y) → ℕ := fun x =>
    recordModelNames B f ψ x.1
      ((frameRestCode B s Y).decode (frameRest ψ f B s Y x.1 x.2.1))
      (count (offsets B s Y) (primeWindow s Y) x.2.1)
  let T : Fin (frameworkModulus (dilation s Y)) × FrameState B s Y →
      RecoveryRow s Y → Fin (ell Y) → ℕ := fun x d =>
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) (ell Y)
      (readCeilingIndex d.val x.2.1)
  let U : ReadPoint s Y → RecoveryRow s Y → Fin (ell Y) → ℕ := fun an d =>
    modelDigitsName B (ell Y)
      (profileTruncation B f ψ (readNumber d.val 0 an.2) (extendedLength B Y))
  let V : ReadPoint s Y → RecoveryRow s Y → Fin (ell Y) → ℕ := fun an d =>
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) (ell Y)
      (readNumber d.val 0 an.2)
  have hmodel : (positiveFrameScale ψ f B c Γ s Y C).reconstructedNames () =
      (fun x => X (x.1, (frameSourceCode B s Y).decode x.2)) := by
    funext x
    dsimp only [FrameworkScale.reconstructedNames, positiveFrameScale, X]
    rw [(frameCounterCode B s Y).leftInverse]
  have htrue : (positiveFrameScale ψ f B c Γ s Y C).trueNames
      (fun _ : Unit => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) () =
      (fun x => T (x.1, (frameSourceCode B s Y).decode x.2)) := rfl
  have hsupport (x : Fin (frameworkModulus (dilation s Y)) × FrameState B s Y)
      (hx : uniformMixedMass (fun a => (C a).law.mass) x ≠ 0) :
      x.2.1 ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) x.1 := by
    rcases x with ⟨a,n,z⟩
    by_contra hn
    apply hx
    dsimp only [uniformMixedMass]
    rw [(C a).zeroOutsideSource hn z, zero_div]
  calc
    _ = conditionalEntropyBit (uniformMixedMass (fun a => (C a).law.mass)) X T := by
      rw [hmodel, htrue]
      exact mixtureConditionalEntropyEncoded (framework_modulus_pos _) (frameSourceCode B s Y)
        (fun a => (C a).law.mass) (fun a => (C a).law.nonneg)
        (fun a => (C a).law.sum) X T
    _ = conditionalEntropyBit (uniformMixedMass (fun a => (C a).law.mass))
        (fun x => U ⟨x.1,(x.2.1 : ℤ)⟩) (fun x => V ⟨x.1,(x.2.1 : ℤ)⟩) := by
      apply conditionalEntropyEqOnSupport
      · intro x hx
        exact frameModelNamesAtSource hf hN hP (hsupport x hx)
      · intro x _
        funext d
        dsimp only [T, V]
        rw [readNumberNatCast, Nat.add_zero]
    _ = recoverySampleCost f ψ B s Y hN :=
      arithmeticMixtureConditionalEntropy C (framework_modulus_pos _) hN U V

/-- Paper: prop:positive (Proposition F.32), the frame parameter is the
one-point probability space, so its integrated cost is the actual sample cost.
-/
theorem positiveFrameRecoveryIntegral
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    (positiveFrameScale ψ f B c Γ s Y C).reconstructionCost (Measure.dirac ())
      (fun _ : Unit => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) =
        recoverySampleCost f ψ B s Y hN := by
  unfold FrameworkScale.reconstructionCost
  rw [integral_dirac]
  exact positiveFrameRecoveryEntropy hf hN hP C

/-- Paper: prop:positive (Proposition F.32), exact normalized recovery cost
of the concrete frame; the previously proved limit applies without a new hypothesis.
-/
theorem positiveFrameRecoveryCost
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    (positiveFrameScale ψ f B c Γ s Y C).reconstructionCost (Measure.dirac ())
      (fun _ : Unit => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) /
        ((positiveFrameScale ψ f B c Γ s Y C).M *
          ((positiveFrameScale ψ f B c Γ s Y C).ell : ℝ)) =
      normalizedRecoveryCost f ψ B s Y := by
  rw [positiveFrameRecoveryIntegral hf hN hP C, normalizedRecoveryCost, dif_pos hN]
  rfl

end LambertDigits.Profiles.Adaptive.Adaptive
