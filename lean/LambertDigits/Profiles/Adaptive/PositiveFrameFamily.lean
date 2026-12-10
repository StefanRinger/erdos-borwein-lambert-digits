import LambertDigits.Profiles.Adaptive.PositiveFrameData
import LambertDigits.Profiles.Adaptive.AdaptiveCoupling
import LambertDigits.Profiles.Adaptive.AdaptiveRemainderAPScales
import LambertDigits.Arithmetic.Model.PositionsTransfer

/-! # The single all-scale family for the positive profile theorem

The genuine coupling is selected only when it exists. Before the eventual
coupling regime a dummy scale is used with the same literal dilation and
word length, so the analytic scale functions are unchanged everywhere.
-/
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport PositiveFramework
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), simultaneous existence of the
actual arithmetic/Poisson source in all residue classes at one scale.
-/
def profileCouplingsExist (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) : Prop :=
  ∀ a : Fin (frameworkModulus (dilation s Y)),
    Nonempty (ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
      (offsets B s Y) (primeWindow s Y) a)

/-- Paper: prop:positive (Proposition F.32), one choice of the whole
residue-indexed coupling family from its proved existence.
-/
def selectedProfileCouplings (B : ℕ) (s : ℕ → ℝ) (Y : ℝ)
    (hC : profileCouplingsExist B s Y) :
    ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a :=
  fun a => Classical.choice (hC a)

/-- Paper: prop:positive (Proposition F.32), an arbitrary extension before
the coupling regime. Its D and ell are still the literal adaptive parameters.
-/
def defaultProfileFrameScale (s : ℕ → ℝ) (Y : ℝ) : FrameworkScale Unit where
  D := dilation s Y
  ell := ell Y
  p _ n := if n=0 then 1 else 0
  source _ _ := 0
  Z _ _ := 0
  zStar _ _ := 0
  W _ _ := 0
  restAlphabet := {0}
  modelName _ _ _ _ _ _ := 0
  eta _ _ _ := 0
  gain _ _ _ := 0

/-- Paper: prop:positive (Proposition F.32), the actual scale family is
selected from the proved coupling on all sufficiently large real scales.
-/
def selectedProfileFrameScale (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ) : FrameworkScale Unit :=
  if hC : profileCouplingsExist B s Y then
    positiveFrameScale ψ f B c Γ s Y (selectedProfileCouplings B s Y hC)
  else defaultProfileFrameScale s Y

/-- Paper: prop:positive (Proposition F.32), the one true digit itinerary
frame used for the normality conclusion. The phase space is a point.
-/
def positiveFrameFamily (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) : FrameworkData Unit where
  a _ := LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)
  K r := B^r
  alphabet r _ := digitsAlphabet B r
  scale := selectedProfileFrameScale ψ f B c Γ s
  h := logb 2 B
  error Y := 4/(lambda Y)^4
  gainError := candidateGainDeficit B c Γ s

/-- Paper: prop:positive (Proposition F.32), exact identification of the
selected scale once the actual couplings are available.
-/
theorem positiveFrameFamilyScaleEq (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ) (hC : profileCouplingsExist B s Y) :
    (positiveFrameFamily ψ f B c Γ s).scale Y =
      positiveFrameScale ψ f B c Γ s Y (selectedProfileCouplings B s Y hC) := by
  simp only [positiveFrameFamily,selectedProfileFrameScale,dif_pos hC]

/-- Paper: prop:positive (Proposition F.32), the actual frame agrees with
one family of genuine couplings through every sufficiently large real scale.
-/
theorem positiveFrameFamilyScaleEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ C : ∀ a : Fin (frameworkModulus (dilation s Y)),
        ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
          (offsets B s Y) (primeWindow s Y) a,
        (positiveFrameFamily ψ f B c Γ s).scale Y = positiveFrameScale ψ f B c Γ s Y C := by
  filter_upwards [couplingEventually hK hs hB] with Y hC
  exact ⟨selectedProfileCouplings B s Y hC, positiveFrameFamilyScaleEq ψ f B c Γ s Y hC⟩

/-- Paper: prop:positive (Proposition F.32), literal dilation at every scale.
-/
@[simp] theorem positiveFrameFamilyDilation (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) :
    ((positiveFrameFamily ψ f B c Γ s).scale Y).D = dilation s Y := by
  change (selectedProfileFrameScale ψ f B c Γ s Y).D = dilation s Y
  unfold selectedProfileFrameScale
  split_ifs <;> rfl

/-- Paper: prop:positive (Proposition F.32), literal word length at every scale.
-/
@[simp] theorem positiveFrameFamilyLength (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) :
    ((positiveFrameFamily ψ f B c Γ s).scale Y).ell = ell Y := by
  change (selectedProfileFrameScale ψ f B c Γ s Y).ell = ell Y
  unfold selectedProfileFrameScale
  split_ifs <;> rfl

/-- Paper: prop:positive (Proposition F.32), literal arithmetic sample scale.
-/
@[simp] theorem positiveFrameFamilySampleScale (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) :
    ((positiveFrameFamily ψ f B c Γ s).scale Y).N Y = sampleScale s Y := by
  simp only [FrameworkScale.N,positiveFrameFamilyDilation,sampleScale]

/-- Paper: prop:positive (Proposition F.32), the digit frame entropy rate is positive.
-/
theorem positiveFrameFamilyEntropyRatePositive (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (c Γ : ℝ) (s : ℕ → ℝ) :
    0 < (positiveFrameFamily ψ f B c Γ s).h :=
  logb_pos one_lt_two (by exact_mod_cast (show 1<B by omega))

/-- Paper: prop:positive (Proposition F.32), the actual itinerary has the full digit alphabet.
-/
theorem positiveFrameFamilyAlphabet (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (c Γ : ℝ) (s : ℕ → ℝ) :
    ∀ r θ m, name ((positiveFrameFamily ψ f B c Γ s).a θ) r m ∈
      (positiveFrameFamily ψ f B c Γ s).alphabet r θ := by
  intro r θ m
  exact digits_name_mem_alphabet (by omega : 0<B) (profileSeries B f ψ) r m

/-- Paper: prop:positive (Proposition F.32), exact cardinal bound for the common alphabet.
-/
theorem positiveFrameFamilyAlphabetCard (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) :
    ∀ r θ, ((positiveFrameFamily ψ f B c Γ s).alphabet r θ).card ≤
      (positiveFrameFamily ψ f B c Γ s).K r := by
  intro r θ
  exact (digits_alphabet_card B r).le

/-- Paper: prop:positive (Proposition F.32), asymptotic alphabet rate is exactly log₂B.
-/
theorem positiveFrameFamilyAlphabetRate (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) :
    Tendsto (fun r : ℕ => logb 2 ((positiveFrameFamily ψ f B c Γ s).K r)/(r : ℝ))
      atTop (𝓝 (positiveFrameFamily ψ f B c Γ s).h) :=
  digits_alphabet_rate_tendsto B

/-- Paper: prop:positive (Proposition F.32), the frame dilation diverges.
-/
theorem positiveFrameFamilyDilationTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (f : ℕ → ℕ) (B : ℕ) :
    Tendsto (fun Y => ((positiveFrameFamily ψ f B c Γ s).scale Y).D) atTop atTop := by
  simpa only [positiveFrameFamilyDilation] using dilationTendsto hK hs

/-- Paper: prop:positive (Proposition F.32), the frame word length diverges.
-/
theorem positiveFrameFamilyLengthTendsto (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) :
    Tendsto (fun Y => ((positiveFrameFamily ψ f B c Γ s).scale Y).ell) atTop atTop := by
  simpa only [positiveFrameFamilyLength] using LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto

/-- Paper: prop:positive (Proposition F.32), the word length is negligible at the output scale.
-/
theorem positiveFrameFamilyLengthSmall (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) :
    Tendsto (fun Y => (((positiveFrameFamily ψ f B c Γ s).scale Y).ell : ℝ)/Y)
      atTop (𝓝 0) := by
  simpa only [positiveFrameFamilyLength] using LambertDigits.Arithmetic.Model.PaperParameter.ell_div_Y_tendsto

/-- Paper: prop:positive (Proposition F.32), the adaptive modulus has a
vanishing normalized boundary cost, from the already proved stronger sqrt bound.
-/
theorem adaptiveFrameModulusSmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => ((frameworkModulus (dilation s Y) : ℝ)+(dilation s Y : ℝ))/
      sampleScale s Y) atTop (𝓝 0) := by
  have hQ : Tendsto (fun Y => (frameworkModulus (dilation s Y) : ℝ)/sampleScale s Y)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (frameModulusDivSqrtTendsto hK hs)
    · filter_upwards [(sampleScaleTendsto hK hs).eventually_ge_atTop 1] with Y hN
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [(sampleScaleTendsto hK hs).eventually_ge_atTop 1] with Y hN
      have hN0 : 0 < sampleScale s Y := by linarith
      have hsqrt : sqrt (sampleScale s Y) ≤ sampleScale s Y := by
        apply (sqrt_le_iff).mpr
        constructor
        · linarith
        · nlinarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sqrt_pos.mpr hN0) hsqrt
  have hD : Tendsto (fun Y => (dilation s Y : ℝ)/sampleScale s Y) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    have hd : (dilation s Y : ℝ)≠0 := by exact_mod_cast (dilationPos s Y).ne'
    change Y⁻¹ = (dilation s Y : ℝ)/((dilation s Y : ℝ)*Y)
    field_simp [hd,hY.ne']
  simpa only [add_div,add_zero] using hQ.add hD

/-- Paper: prop:positive (Proposition F.32), the exact modulus clause of the frame.
-/
theorem positiveFrameFamilyModulusSmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (f : ℕ → ℕ) (B : ℕ) :
    Tendsto (fun Y => ((frameworkModulus ((positiveFrameFamily ψ f B c Γ s).scale Y).D : ℝ)+
      ((positiveFrameFamily ψ f B c Γ s).scale Y).D)/
      ((positiveFrameFamily ψ f B c Γ s).scale Y).N Y) atTop (𝓝 0) := by
  simpa only [positiveFrameFamilyDilation,positiveFrameFamilySampleScale]
    using adaptiveFrameModulusSmall hK hs

/-- Paper: prop:positive (Proposition F.32), the actual vector-coupling error vanishes.
-/
theorem positiveFrameFamilyErrorTendsto (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) :
    Tendsto (positiveFrameFamily ψ f B c Γ s).error atTop (𝓝 0) := by
  change Tendsto (fun Y => (4 : ℝ)/(lambda Y)^4) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (4 : ℕ)≠0)).comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), the exact proved deficit rate is used by the frame.
-/
theorem positiveFrameFamilyGainErrorTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    (f : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (positiveFrameFamily ψ f B c Γ s).gainError atTop (𝓝 0) :=
  candidateGainDeficitTendsto hK hs hB

/-- Every real observable on the one-point phase space is integrable
under every finite measure; there is no measurability assumption to leave open. -/
theorem unitObservableIntegrable (μ : Measure Unit) [IsFiniteMeasure μ] (g : Unit → ℝ) :
    Integrable g μ := by
  have heq : g = fun _ => g () := by
    funext θ
    exact congrArg g (Subsingleton.elim θ ())
  rw [heq]
  exact integrable_const _

/-- Paper: prop:positive (Proposition F.32), all four integrability fields
of the single-point phase frame hold at every real scale.
-/
theorem positiveFrameFamilyIntegrability (ψ : ℕ → ℤ) (f : ℕ → ℕ)
    (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (μ : Measure Unit) [IsFiniteMeasure μ] :
    (∀ r Y, Integrable (fun θ => empiricalNamesEntropy
      ((positiveFrameFamily ψ f B c Γ s).a θ) r Y) μ) ∧
    (∀ Y, Integrable (fun θ => discreteEntropyBit
      ((positiveFrameFamily ψ f B c Γ s).scale Y).mixedMass
      (((positiveFrameFamily ψ f B c Γ s).scale Y).reconstructedNames θ)) μ) ∧
    (∀ Y, Integrable (fun θ => discreteEntropyBit
      ((positiveFrameFamily ψ f B c Γ s).scale Y).mixedMass
      (((positiveFrameFamily ψ f B c Γ s).scale Y).trueNames
        (positiveFrameFamily ψ f B c Γ s).a θ)) μ) ∧
    (∀ Y, Integrable (fun θ => conditionalEntropyBit
      ((positiveFrameFamily ψ f B c Γ s).scale Y).mixedMass
      (((positiveFrameFamily ψ f B c Γ s).scale Y).reconstructedNames θ)
      (((positiveFrameFamily ψ f B c Γ s).scale Y).trueNames
        (positiveFrameFamily ψ f B c Γ s).a θ)) μ) :=
  ⟨fun _ _ => unitObservableIntegrable μ _,fun _ => unitObservableIntegrable μ _,
    fun _ => unitObservableIntegrable μ _,fun _ => unitObservableIntegrable μ _⟩

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameFamilyScaleEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.adaptiveFrameModulusSmall
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameFamilyGainErrorTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameFamilyIntegrability
