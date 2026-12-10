import LambertDigits.Profiles.Adaptive.PositiveReadEvents
import LambertDigits.Profiles.Adaptive.PositiveFlatEntropy
import LambertDigits.Profiles.Adaptive.AdaptiveReadRates

/-! # The complete scalar flat correction on the genuine AP mixture

All arithmetic moments and all count-event inputs are discharged. A single
threshold works for every moving row and position. Both choices of f and
both directions of the eventual monotonicity of the profile are retained.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual read integer
is strictly positive at every point of the common source.
-/
theorem readPositionPositive {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (j : ℕ)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    0 < readCeilingPosition d j an.2 := by
  have hQ : (0 : ℝ) < frameworkModulus (dilation s Y) := by
    exact_mod_cast framework_modulus_pos (dilation s Y)
  have hb := mixtureSupportBounds (framework_modulus_pos _) hN han
  have hn : (0 : ℝ) < an.2 := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hceil : (0 : ℤ) < ⌈(an.2 : ℝ)/(d : ℝ)⌉ := Int.ceil_pos.mpr (div_pos hn hdR)
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  change 0 < ⌈(an.2 : ℝ)/(d : ℝ)⌉+(j : ℤ)
  omega

/-- Paper: prop:positive (Proposition F.32), the genuine correction
that is recorded once for every read row and position.
-/
def readCorrection (ψ : ℕ → ℤ) (f : ℕ → ℕ) (s : ℕ → ℝ)
    (Y : ℝ) (d j : ℕ) (n : ℤ) : ℤ :=
  ψ (f (readNumber d j n))-ψ (readCounter s Y d j n)

/-- Paper: prop:positive (Proposition F.32), the scalar entropy of
the actual read correction is uniformly o(1) on the flat branch, with no
moment, source, coupling, or independence assumption left in the head.
-/
theorem flatReadEntropyUniformlySmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
        ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y), ∀ j : ℕ, j ≤ extendedLength B Y →
          (readSample s Y hN).H (fun an => readCorrection ψ f s Y d j an.2) < ε := by
  have hC : 0 ≤ Window.remainderMomentConstant := by
    unfold Window.remainderMomentConstant
    positivity
  filter_upwards [readMomentsEventually hK hs hB hf,readCounterTailEventually hK hs hB,
    readFlatChangeEventually hK hs hB f,primeWindowAboveDilation hK hs,
    flatEntropyUniformlySmall hK hs readFirstMomentConstant Window.remainderMomentConstant
      readFirstMomentConstantPositive.le hC hε]
    with Y hmom htail hchange hP hentropy
  intro hflat
  obtain ⟨hN,hmom⟩ := hmom
  refine ⟨hN,?_⟩
  intro d hd j hj
  let z := fun an : ReadPoint s Y => readCounter s Y d j an.2
  let r := fun an : ReadPoint s Y => readRemainder f s Y d j an.2
  have hreconstruct : ∀ an ∈ (readSample s Y hN).s,
      z an+r an = f (readNumber d j an.2) := by
    intro an han
    exact readCounterAddRemainder hf (dilatation_pos hd) (dilatation_le hd) hP
      (readPositionPositive hN (dilatation_pos hd) j han)
  have hmean : (readSample s Y hN).mean (fun an =>
      ((z an+r an : ℕ) : ℝ)+(z an : ℝ)) ≤ readFirstMomentConstant*lambda Y := by
    calc
      _ = (readSample s Y hN).mean (fun an =>
          (f (readNumber d j an.2) : ℝ)+(readCounter s Y d j an.2 : ℝ)) := by
        apply Sample.mean_congr
        intro an han
        rw [hreconstruct an han]
      _ ≤ _ := (hmom d hd j hj).2
  have h := hentropy hflat (ReadPoint s Y) (readSample s Y hN) z r
    (hmom d hd j hj).1 hmean (htail hN d hd j hj) (hchange hflat hN d hd j hj)
  have he : (readSample s Y hN).H (fun an => positiveCorrection ψ (z an+r an) (z an)) =
      (readSample s Y hN).H (fun an => readCorrection ψ f s Y d j an.2) := by
    apply Sample.H_congr
    intro an han
    unfold positiveCorrection readCorrection
    rw [hreconstruct an han]
  rwa [he] at h

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatReadEntropyUniformlySmall
