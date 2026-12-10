import LambertDigits.Profiles.Adaptive.PositiveMaskedRead
import LambertDigits.Profiles.Adaptive.PositiveFlatReadEntropy

/-! # Exact Omega reconstruction from the actual finite steep record -/
noncomputable section
open Filter Finset Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveEntropy PositiveSource

/-- Paper: prop:positive (Proposition F.32), the actual read number
is positive on the source used by both entropy codings.
-/
theorem readNumberPositive {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (j : ℕ)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    0 < readNumber d j an.2 :=
  Int.natAbs_pos.mpr (ne_of_gt (readPositionPositive hN hd j han))

/-- Paper: prop:positive (Proposition F.32), the source offset
and the actual ceiling read satisfy the exact integer identity.
-/
theorem readSiteIdentity {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y) (j : ℕ)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    an.2.toNat+readOffset d an.1.val j = d*readNumber d j an.2 := by
  have h := readOffsetSourceIdentity hd hdD (readPointModEq hN han) j
  have hm := readNumberNatCast d j an.2.toNat
  rw [(readPointOriginal hN han).2] at hm
  rwa [← hm] at h

/-- Paper: prop:positive (Proposition F.32), the source counter
is the exact whole-site window count read by the reconstruction formula.
-/
theorem readCounterEqWholeWindow {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y) (j : ℕ)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    readCounter s Y d j an.2 = windowCount (primeWindow s Y)
      (an.2.toNat+readOffset d an.1.val j) := by
  rw [readSiteIdentity hN hd hdD j han]
  exact primeDivisorCountEqWindow _ (primeWindowPrime s Y)
    (Nat.mul_pos hd (readNumberPositive hN hd j han))

/-- Paper: prop:positive (Proposition F.32), the Omega value read
by each actual row is reconstructed from the one shared finite record.
The row's known Omega(d) is subtracted only by the decoder.
-/
theorem omegaFromActualSteepRecord {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    {d j : ℕ} (hd : d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y))
    (hj : j ≤ extendedLength B Y)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    let t := readOffsetCoordinate an.1.val (dilatation_pos hd) (dilatation_le hd) hj
    ArithmeticFunction.cardFactors (readNumber d j an.2) = readCounter s Y d j an.2+
      omegaRemainderFromShared d (fixedSmallCount (dilation s Y) an.1.val t.val)
        (sharedEntry (steepRestRecord B s Y an).1 t)
        (sharedEntry (steepRestRecord B s Y an).2 t) := by
  dsimp only
  have hvalues := steepRecordReadback an.1 an.2 hd hj
  dsimp only at hvalues
  rw [hvalues.1,hvalues.2]
  have h := omegaReadFromSharedValues (primeWindow s Y) (dilatation_pos hd)
    (dilatation_le hd) (readNumberPositive hN (dilatation_pos hd) j han) hP
    (readSiteIdentity hN (dilatation_pos hd) (dilatation_le hd) j han).symm
    (readPointModEq hN han)
  rw [← readCounterEqWholeWindow hN (dilatation_pos hd) (dilatation_le hd) j han] at h
  exact h

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.omegaFromActualSteepRecord
