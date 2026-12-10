import LambertDigits.Profiles.Adaptive.PositiveFullRecord
import LambertDigits.Profiles.Adaptive.PositiveDistinctReadback

/-! # Exact common-record decoding at every actual row read -/
noncomputable section
open Filter Finset Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveEntropy PositiveSource

/-- Paper: prop:positive (Proposition F.32), the actual whole-site coordinate of a read index.
-/
def recordReadOffset {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (a : Fin (frameworkModulus (dilation s Y))) (dj : ReadIndex B s Y) :
    LambertDigits.Arithmetic.Model.ModelImport.Offset (offsets B s Y) :=
  readOffsetCoordinate (j := dj.2.val) a.val (dilatation_pos dj.1.property) (dilatation_le dj.1.property)
    (by have := dj.2.isLt; omega)

/-- Paper: prop:positive (Proposition F.32), the nonnegative shift decoded from the genuine common record.
-/
def recordRemainder (f : ℕ → ℕ) {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (a : Fin (frameworkModulus (dilation s Y))) (w : FullRecordValue B s Y)
    (dj : ReadIndex B s Y) : ℕ :=
  match w with
  | Sum.inl VE =>
    let t := recordReadOffset a dj
    if f = ArithmeticFunction.cardDistinctFactors then
      sharedEntry VE.1 t + smallCount (dilation s Y)
        (fixedReadNumber (dilation s Y) dj.1.val a.val dj.2.val)
    else omegaRemainderFromShared dj.1.val (fixedSmallCount (dilation s Y) a.val t.val)
      (sharedEntry VE.1 t) (sharedEntry VE.2 t)
  | Sum.inr _ => 0

/-- Paper: prop:positive (Proposition F.32), the flat integer correction read from the same common record.
-/
def recordCorrection {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (w : FullRecordValue B s Y) (dj : ReadIndex B s Y) : ℤ :=
  match w with
  | Sum.inl _ => 0
  | Sum.inr K => K dj

/-- Paper: prop:positive (Proposition F.32), the common steep decoder reconstructs both factor counts exactly.
-/
theorem recordRemainderAtSteepSource
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    (hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s)
    (dj : ReadIndex B s Y) :
    f (readNumber dj.1.val dj.2.val an.2) = readCounter s Y dj.1.val dj.2.val an.2 +
      recordRemainder f an.1 (fullRestRecord ψ f B s Y an) dj := by
  have hj : dj.2.val ≤ extendedLength B Y := by have := dj.2.isLt; omega
  by_cases hfω : f = ArithmeticFunction.cardDistinctFactors
  · subst f
    simpa only [recordRemainder,fullRestRecord,if_pos hsteep,if_pos rfl,ite_true,
      recordReadOffset] using distinctFromActualSteepRecord hN hP dj.1.property hj han
  · have hfΩ : f = ArithmeticFunction.cardFactors := hf.resolve_left hfω
    subst f
    simpa only [recordRemainder,fullRestRecord,if_pos hsteep,if_neg hfω,
      recordReadOffset] using omegaFromActualSteepRecord hN hP dj.1.property hj han

/-- Paper: prop:positive (Proposition F.32), exact arithmetic reconstruction from the single common W, on both coding branches.
-/
theorem recordReconstruction
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s)
    (dj : ReadIndex B s Y) :
    ψ (readCounter s Y dj.1.val dj.2.val an.2 +
        recordRemainder f an.1 (fullRestRecord ψ f B s Y an) dj) +
      recordCorrection (fullRestRecord ψ f B s Y an) dj =
        ψ (f (readNumber dj.1.val dj.2.val an.2)) := by
  by_cases hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y
  · rw [← recordRemainderAtSteepSource hf hN hP hsteep han dj]
    simp only [recordCorrection,fullRestRecord,if_pos hsteep,add_zero]
  · simp only [recordRemainder,recordCorrection,fullRestRecord,if_neg hsteep,
      Nat.add_zero,readCorrectionVector,readCorrection]
    ring

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordReconstruction
