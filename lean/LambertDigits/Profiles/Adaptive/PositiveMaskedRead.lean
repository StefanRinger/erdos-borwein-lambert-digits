import LambertDigits.Profiles.Adaptive.PositiveSharedReconstruction
import LambertDigits.Profiles.Adaptive.AdaptiveReadOffsets

/-! # Exact readback from the genuine once-per-offset record -/
noncomputable section
open Filter Finset Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive.PositiveSource
open LambertDigits.Foundations.Entropy PositiveEntropy Adaptive

/-- Paper: prop:positive (Proposition F.32), extracting one natural
shared value from the fixed Option-vector record.
-/
def sharedEntry {T : Finset ℕ} (W : Fin T.card → Option ℤ) (t : T) : ℕ :=
  ((W (T.equivFin t)).getD 0).toNat

/-- Paper: prop:positive (Proposition F.32), every genuine row
read belongs to the exact source-residue divisibility mask.
-/
theorem readOffsetInMask {D d : ℕ} (a : Fin (frameworkModulus D))
    (hd : d ∈ LambertDigits.Foundations.Entropy.dilations D) (j : ℕ) :
    readPredicate D (readOffset d a.val j) a := by
  refine ⟨d,hd,?_⟩
  rw [readOffsetAdd (dilatation_pos hd)]
  exact dvd_mul_right _ _

/-- Paper: prop:positive (Proposition F.32), the actual masked
value can be read back exactly, without dependence assumptions.
-/
theorem sharedEntryMasked {D : ℕ} {T : Finset ℕ} (X : ℕ → ℤ → ℕ)
    (a : Fin (frameworkModulus D)) (n : ℤ) (t : T) (hr : readPredicate D t.val a) :
    sharedEntry (maskedOffsetRecord D T (fun t n => (X t n : ℤ)) ⟨a,n⟩) t = X t.val n := by
  simp [sharedEntry,maskedOffsetRecord,hr]

/-- Paper: prop:positive (Proposition F.32), the genuine V and
excess values occupy the same shared read coordinate.
-/
theorem steepRecordReadback {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (a : Fin (frameworkModulus (dilation s Y))) (n : ℤ)
    {d j : ℕ} (hd : d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y))
    (hj : j ≤ extendedLength B Y) :
    let t := readOffsetCoordinate a.val (dilatation_pos hd) (dilatation_le hd) hj
    sharedEntry (steepRestRecord B s Y ⟨a,n⟩).1 t =
        remainderCount (dilation s Y) (primeWindow s Y) (n.toNat+t.val) ∧
    sharedEntry (steepRestRecord B s Y ⟨a,n⟩).2 t = omegaExcess (n.toNat+t.val) := by
  dsimp only
  constructor
  · exact sharedEntryMasked
      (fun t n => remainderCount (dilation s Y) (primeWindow s Y) (n.toNat+t)) a n _
      (readOffsetInMask a hd j)
  · exact sharedEntryMasked (fun t n => omegaExcess (n.toNat+t)) a n _ (readOffsetInMask a hd j)

/-- Paper: prop:positive (Proposition F.32), the two established
prime-count conventions agree at every positive original site.
-/
theorem primeDivisorCountEqWindow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : 0 < n) : primeDivisorCount P n = windowCount P n := by
  unfold primeDivisorCount windowCount
  congr 1
  ext p
  simp only [mem_filter,mem_inter,Nat.mem_primeFactors]
  constructor
  · intro h
    exact ⟨⟨hP p h.1,h.2,hn.ne'⟩,h.1⟩
  · intro h
    exact ⟨h.2,h.1.2.1⟩

end LambertDigits.Profiles.Adaptive.PositiveSource
#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.steepRecordReadback
#print axioms LambertDigits.Profiles.Adaptive.PositiveSource.primeDivisorCountEqWindow
