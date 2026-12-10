import LambertDigits.Profiles.Adaptive.AdaptiveReadOffsets
import LambertDigits.Profiles.Adaptive.PositiveFlatTail

/-! # The actual count-tail and change events on the common AP mixture -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), every natural source
point occurs in the exact integer residue mixture.
-/
theorem readNaturalPointMem {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {a : Fin (frameworkModulus (dilation s Y))} {n : ℕ}
    (hn : n ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a) :
    (⟨a,(n : ℤ)⟩ : ReadPoint s Y) ∈ (readSample s Y hN).s := by
  have hN0 : 0 ≤ sampleScale s Y := by
    have hQ : (0 : ℝ) ≤ frameworkModulus (dilation s Y) := Nat.cast_nonneg _
    linarith
  change (⟨a,(n : ℤ)⟩ : ReadPoint s Y) ∈
    (univ : Finset (Fin (frameworkModulus (dilation s Y)))).sigma
      (fun a => progressionSet (sampleScale s Y) (frameworkModulus (dilation s Y)) a.val)
  apply mem_sigma.mpr
  refine ⟨mem_univ _,?_⟩
  rw [← residue_classes_sample_int_image hN0 (framework_modulus_pos _) a]
  apply mem_image.mpr
  exact ⟨n,by rwa [← couplingProbeEqFrameProbe],rfl⟩

/-- Paper: prop:positive (Proposition F.32), a uniform natural
source-event bound transfers to the genuine common integer mixture.
-/
theorem readEventMixtureBound {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (E : ReadPoint s Y → Prop) (M : ℝ)
    (hE : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty,
      sampleEvent (Sample.uniformOn _ hS) (fun n => E ⟨a,(n : ℤ)⟩) ≤ M) :
    sampleEvent (readSample s Y hN) E ≤ M := by
  apply progressionMixtureEventBound (framework_modulus_pos _) hN E M
  intro a
  have hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty :=
    initial_class_nonempty (framework_modulus_pos _) hN
  have h := hE a hS
  rw [naturalProgressionEvent (framework_modulus_pos _) hN a hS] at h
  apply le_trans _ h
  apply sampleEventMono
  intro n hn hEn
  have han : (⟨a,n⟩ : ReadPoint s Y) ∈ (readSample s Y hN).s :=
    mem_sigma.mpr ⟨mem_univ _,hn⟩
  have he := (readPointOriginal hN han).2
  simpa only [he] using hEn

/-- Paper: prop:positive (Proposition F.32), the actual common
read source satisfies the count-tail bound uniformly over all rows.
-/
theorem readCounterTailEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y), ∀ j : ℕ, j ≤ extendedLength B Y →
        sampleEvent (readSample s Y hN) (fun an => flatCountRadius Y <
          |(readCounter s Y d j an.2 : ℝ)-poissonMean s Y|) ≤
            4/lambda Y^4+2/nu Y^4 := by
  filter_upwards [couplingEventually hK hs hB,flatActualCountTailEventually hK hs B]
    with Y hcoupling htail
  intro hN d hd j hj
  apply readEventMixtureBound hN
  intro a hS
  obtain ⟨C⟩ := hcoupling a
  have h := htail a C hS (readOffsetCoordinate a.val (dilatation_pos hd) (dilatation_le hd) hj)
  apply le_trans _ h
  apply sampleEventMono
  intro n hn hEn
  have he := readCounterEqModel hN (dilatation_pos hd) (dilatation_le hd) hj
    (readNaturalPointMem hN hn)
  simpa only [Int.toNat_natCast,he] using hEn

/-- Paper: prop:positive (Proposition F.32), the actual dependent
remainder has the good-change bound on that same common source.
-/
theorem readFlatChangeEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∀ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y), ∀ j : ℕ, j ≤ extendedLength B Y →
        sampleEvent (readSample s Y hN) (fun an =>
          readRemainder f s Y d j an.2 ≤ flatRestBound Y ∧
          |(readCounter s Y d j an.2 : ℝ)-poissonMean s Y| ≤ flatCountRadius Y ∧
          positiveCorrection ψ
            (readCounter s Y d j an.2+readRemainder f s Y d j an.2)
            (readCounter s Y d j an.2) ≠ 0) ≤ flatChangeRate c Y := by
  filter_upwards [couplingEventually hK hs hB,flatActualChangeBoundEventually hK hs B]
    with Y hcoupling hchange
  intro hflat hN d hd j hj
  apply readEventMixtureBound hN
  intro a hS
  obtain ⟨C⟩ := hcoupling a
  have h := hchange hflat a C hS
    (readOffsetCoordinate a.val (dilatation_pos hd) (dilatation_le hd) hj)
    (fun n => readRemainder f s Y d j (n : ℤ))
  apply le_trans _ h
  apply sampleEventMono
  intro n hn hEn
  have he := readCounterEqModel hN (dilatation_pos hd) (dilatation_le hd) hj
    (readNaturalPointMem hN hn)
  simp only [Int.toNat_natCast] at he
  simpa only [flatChangeEvent,← he,and_left_comm] using hEn

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readCounterTailEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readFlatChangeEventually
