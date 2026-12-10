import LambertDigits.Profiles.Adaptive.PositiveFiberTransportFamily
import LambertDigits.Profiles.Adaptive.PositiveBaseWeights
import LambertDigits.Profiles.Adaptive.PositiveRecordDecoder
import LambertDigits.Profiles.Adaptive.ProfileCentering

/-! # The genuine model row uses the actual common-record decoder -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower

/-- Paper: prop:positive (Proposition F.32), the actual finite
profile row with a shared original count vector and fixed rest parameters.
-/
def modelProfileSum {I : Type*} (B : ℕ) (ψ : ℕ → ℤ) (L : ℕ)
    (offset : Fin L → I) (b : Fin L → ℕ) (correction : Fin L → ℤ) (z : I → ℕ) : ℝ :=
  ∑ j : Fin L, ((ψ (z (offset j)+b j)+correction j : ℤ) : ℝ)/(B : ℝ)^(j.val+1)

/-- Paper: prop:positive (Proposition F.32), all revealed values,
fixed corrections, and coordinate-specific image centers belong to one
deterministic record translation.
-/
def modelProfileTranslation {I : Type*} (B : ℕ) (ψ : ℕ → ℤ) (L : ℕ)
    (offset : Fin L → I) (b : Fin L → ℕ) (correction : Fin L → ℤ)
    (e : I → Option ℕ) (center : Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, if e (offset j) = none then
    (center j+(correction j : ℝ))/(B : ℝ)^(j.val+1)
  else ((ψ ((e (offset j)).getD 0+b j)+correction j : ℤ) : ℝ)/(B : ℝ)^(j.val+1)

/-- Paper: prop:positive (Proposition F.32), exact deterministic
record splitting, with arbitrary image centers and no monotonicity or
probabilistic independence assumption.
-/
theorem modelProfileSumSplit {I : Type*} (B : ℕ) (ψ : ℕ → ℤ) (L : ℕ)
    (offset : Fin L → I) (b : Fin L → ℕ) (correction : Fin L → ℤ)
    (e : I → Option ℕ) (center : Fin L → ℝ) (z : I → ℕ)
    (hz : ∀ i n, e i = some n → z i = n) :
    modelProfileSum B ψ L offset b correction z =
      modelProfileTranslation B ψ L offset b correction e center +
        ∑ j : Fin L, if e (offset j) = none then
          integerImageValue (fun z => ψ (z+b j)) (center j) (baseWeight B (j.val+1))
            (z (offset j)) else 0 := by
  unfold modelProfileSum modelProfileTranslation
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases he : e (offset j) with
  | none =>
    simp only [he, ite_true, integerImageValue, baseWeight, Int.cast_add]
    ring
  | some n =>
    have hzn := hz (offset j) n he
    simp only [he, Option.some_ne_none, ite_false, Option.getD_some, hzn, add_zero]

end LambertDigits.Profiles.Adaptive.PositiveTower

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveTower PositiveSource LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the positive-offset
row position as an index of the actual shared remainder record.
-/
def recordRowIndex {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (d : ↥(dilations (dilation s Y))) (j : Fin (extendedLength B Y)) : ReadIndex B s Y :=
  (d, ⟨j.val+1, by have := j.isLt; omega⟩)

/-- Paper: prop:positive (Proposition F.32), the model row is
literally decoded from the one common W using the original read offsets.
-/
def recordModelSum (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ)
    {s : ℕ → ℝ} {Y : ℝ} (a : Fin (frameworkModulus (dilation s Y)))
    (w : FullRecordValue B s Y) (z : Offset (offsets B s Y) → ℕ)
    (d : ↥(dilations (dilation s Y))) : ℝ :=
  modelProfileSum B ψ (extendedLength B Y)
    (fun j => recordReadOffset a (recordRowIndex d j))
    (fun j => recordRemainder f a w (recordRowIndex d j))
    (fun j => recordCorrection w (recordRowIndex d j)) z

/-- Paper: prop:positive (Proposition F.32), evaluated at the
genuine arithmetic count vector, the common-record model row equals
the actual finite profile series at the exact ceiling position.
-/
theorem recordModelSumAtSource
    {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y)
    (hP : ∀ p ∈ primeWindow s Y, dilation s Y < p)
    {an : ReadPoint s Y} (han : an ∈ (readSample s Y hN).s)
    (d : ↥(dilations (dilation s Y))) :
    recordModelSum B f ψ an.1 (fullRestRecord ψ f B s Y an)
      (count (offsets B s Y) (primeWindow s Y) an.2.toNat) d =
        profileTruncation B f ψ (readCeilingIndex d.val an.2.toNat) (extendedLength B Y) := by
  unfold recordModelSum modelProfileSum profileTruncation
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => (ψ (f (readCeilingIndex d.val an.2.toNat+j+1)) : ℝ)/(B : ℝ)^(j+1))
    (extendedLength B Y)]
  apply sum_congr rfl
  intro j _
  have hj : j.val+1 ≤ extendedLength B Y := by omega
  have hc := recordReconstruction (ψ := ψ) hf hN hP han (recordRowIndex d j)
  have hm := readCounterEqModel (B := B) hN
    (dilatation_pos d.property) (dilatation_le d.property) hj han
  have hn := readNumberNatCast d.val (j.val+1) an.2.toNat
  rw [(readPointOriginal hN han).2] at hn
  change ψ (readCounter s Y d.val (j.val+1) an.2+
      recordRemainder f an.1 (fullRestRecord ψ f B s Y an) (recordRowIndex d j))+
      recordCorrection (fullRestRecord ψ f B s Y an) (recordRowIndex d j) =
        ψ (f (readNumber d.val (j.val+1) an.2)) at hc
  rw [hm, hn] at hc
  have hr := congrArg (fun x : ℤ => (x : ℝ)/(B : ℝ)^(j.val+1)) hc
  simpa only [recordReadOffset, recordRowIndex, Nat.add_assoc] using hr

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.modelProfileSumSplit
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.recordModelSumAtSource
