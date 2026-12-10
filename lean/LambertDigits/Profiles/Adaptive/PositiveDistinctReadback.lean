import LambertDigits.Profiles.Adaptive.PositiveOmegaReadback

/-! # Exact omega reconstruction from the same finite steep record -/
noncomputable section
open Filter Finset Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveEntropy PositiveSource

/-- Paper: prop:positive (Proposition F.32), a positive canonical
row read determined solely by the residue, row and position.
-/
def fixedReadNumber (D d a j : ℕ) : ℕ :=
  readCeilingIndex d (frameworkModulus D+a)+j

/-- Paper: prop:positive (Proposition F.32), the canonical row
read is positive, including the zero source residue.
-/
theorem fixedReadNumberPositive (D : ℕ) {d : ℕ} (hd : 0 < d) (a j : ℕ) :
    0 < fixedReadNumber D d a j := by
  have hQ := framework_modulus_pos D
  have h := (readCeilingBounds hd (frameworkModulus D+a)).1
  unfold fixedReadNumber
  by_contra hn
  have he : readCeilingIndex d (frameworkModulus D+a) = 0 := by omega
  rw [he,Nat.mul_zero] at h
  omega

/-- Paper: prop:positive (Proposition F.32), the canonical positive
row read lies in exactly the original cofactor congruence class.
-/
theorem fixedReadSiteModEq {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ dilation s Y) (j : ℕ)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    Nat.ModEq (frameworkModulus (dilation s Y)) (d*readNumber d j an.2)
      (d*fixedReadNumber (dilation s Y) d an.1.val j) := by
  have hrep : Nat.ModEq (frameworkModulus (dilation s Y))
      (frameworkModulus (dilation s Y)+an.1.val) an.1.val := by
    simpa only [zero_add] using
      (Nat.modulus_modEq_zero (n := frameworkModulus (dilation s Y))).add_right an.1.val
  have hsite := readSiteIdentity hN hd hdD j han
  have href := readOffsetSourceIdentity hd hdD hrep j
  change frameworkModulus (dilation s Y)+an.1.val+readOffset d an.1.val j =
    d*fixedReadNumber (dilation s Y) d an.1.val j at href
  rw [← hsite,← href]
  exact ((readPointModEq hN han).add_right _).trans (hrep.add_right _).symm

/-- Paper: prop:positive (Proposition F.32), the omega value read
by each actual row is reconstructed from the shared V record and fixed residue data.
-/
theorem distinctFromActualSteepRecord {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    {d j : ℕ} (hd : d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y))
    (hj : j ≤ extendedLength B Y)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s) :
    let t := readOffsetCoordinate an.1.val (dilatation_pos hd) (dilatation_le hd) hj
    ArithmeticFunction.cardDistinctFactors (readNumber d j an.2) = readCounter s Y d j an.2+
      (sharedEntry (steepRestRecord B s Y an).1 t+
        smallCount (dilation s Y) (fixedReadNumber (dilation s Y) d an.1.val j)) := by
  dsimp only
  have hvalues := steepRecordReadback an.1 an.2 hd hj
  dsimp only at hvalues
  rw [hvalues.1]
  have h := distinctReadFromSharedValue (primeWindow s Y) (dilatation_pos hd)
    (dilatation_le hd) (readNumberPositive hN (dilatation_pos hd) j han)
    (fixedReadNumberPositive _ (dilatation_pos hd) _ _) hP
    (fixedReadSiteModEq hN (dilatation_pos hd) (dilatation_le hd) j han)
  rw [← readSiteIdentity hN (dilatation_pos hd) (dilatation_le hd) j han] at h
  rw [← readCounterEqWholeWindow hN (dilatation_pos hd) (dilatation_le hd) j han] at h
  exact h

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.distinctFromActualSteepRecord
