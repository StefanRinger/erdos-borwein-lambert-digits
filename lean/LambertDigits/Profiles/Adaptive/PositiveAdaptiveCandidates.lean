import LambertDigits.Profiles.Adaptive.PositiveCandidateRows
import LambertDigits.Profiles.Adaptive.PositiveBlockRates
import LambertDigits.Profiles.Adaptive.PositiveRecordDecoder

/-! # The literal adaptive first-candidate field and its true roughness coverage -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveCandidates

/-- Paper: prop:positive (Proposition F.32), the actual finite octave of rows.
-/
abbrev CandidateRow (s : ℕ → ℝ) (Y : ℝ) := ↥(LambertDigits.Foundations.Entropy.dilations (dilation s Y))

/-- Paper: prop:positive (Proposition F.32), first rough positions in the literal complete adaptive blocks.
-/
def originalCandidateRows (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) (a : ℕ) :
    Finset (CandidateRow s Y × ℕ) :=
  candidateRowField (dilation s Y) (initialCutoff B Y) (pivotGap B c Γ s Y)
    (blockMargin s Y) (pivotBlockCount B c Γ s Y) a

/-- Paper: prop:positive (Proposition F.32), the whole offset field covers every selected block.
-/
theorem candidateOffsetCapacity (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :
    dilation s Y * (ell Y+1) ≤ dilation s Y * (extendedLength B Y+1)+1 := by
  have hL : ell Y+1 ≤ extendedLength B Y+1 := by unfold extendedLength; omega
  exact (Nat.mul_le_mul_left _ hL).trans (Nat.le_succ _)

/-- Paper: prop:positive (Proposition F.32), the total original model coordinate; its fallback never occurs on a candidate.
-/
def candidateCoordinate (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) (a : ℕ)
    (dj : CandidateRow s Y × ℕ) : LambertDigits.Arithmetic.Model.ModelImport.Offset (offsets B s Y) :=
  let t := candidateOffsetFin (C := dilation s Y*(extendedLength B Y+1)+1) (by omega) a dj
  ⟨t.val, Finset.mem_range.mpr t.isLt⟩

/-- Paper: prop:positive (Proposition F.32), the actual candidates inside the one common model alphabet.
-/
def originalCandidateSet (B : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) (Y : ℝ) (a : ℕ) :
    Finset (LambertDigits.Arithmetic.Model.ModelImport.Offset (offsets B s Y)) :=
  (originalCandidateRows B c Γ s Y a).image (candidateCoordinate B s Y a)

/-- Paper: prop:positive (Proposition F.32), every complete selected block fits between the literal boundaries.
-/
theorem actualBlocksFit {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y) :
    initialCutoff B Y+pivotBlockCount B c Γ s Y*(pivotGap B c Γ s Y+blockMargin s Y)+
      blockMargin s Y ≤ ell Y :=
  Adaptive.fullBlocksFit _ _ _ _ hfit

/-- Paper: prop:positive (Proposition F.32), exact coordinate at each selected candidate.
-/
theorem candidateCoordinateValue {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} {a : ℕ}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    {dj : CandidateRow s Y × ℕ} (hj : dj ∈ originalCandidateRows B c Γ s Y a) :
    (candidateCoordinate B s Y a dj).val = candidateOffset dj.1.val a dj.2 :=
  candidateOffsetFinValue hL (actualBlocksFit hfit) (by omega) (candidateOffsetCapacity B s Y) hj

/-- Paper: prop:positive (Proposition F.32), no candidate in any row shares a model coordinate with another.
-/
theorem candidateCoordinateInjective {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} {a : ℕ}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y) :
    Set.InjOn (candidateCoordinate B s Y a)
      (↑(originalCandidateRows B c Γ s Y a) : Set (CandidateRow s Y × ℕ)) := by
  intro dj hdj ek hek heq
  apply candidateOffsetFinInjective hL (actualBlocksFit hfit) (by omega)
    (candidateOffsetCapacity B s Y) hdj hek
  exact Fin.ext (congrArg Subtype.val heq)

/-- Paper: prop:positive (Proposition F.32), exact cardinality of the genuine common-field candidate set.
-/
theorem originalCandidateSetCard {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y) (a : ℕ) :
    (originalCandidateSet B c Γ s Y a).card =
      (candidateField (dilation s Y) (initialCutoff B Y) (pivotGap B c Γ s Y)
        (blockMargin s Y) (pivotBlockCount B c Γ s Y) a).card := by
  rw [originalCandidateSet,card_image_iff.mpr (candidateCoordinateInjective hL hfit)]
  exact candidateRowFieldCard _ _ _ _ _ _

/-- Paper: prop:positive (Proposition F.32), the candidate source uses exactly the analysed Euler product.
-/
theorem frameRoughDensityEq (D : ℕ) :
    LambertDigits.Foundations.Entropy.Roughness.rho (framePrimes D) = PrimeGapNormality.Prime.eulerProdNat D := by
  have hP : framePrimes D = Nat.primesLE D := by
    ext p
    constructor
    · intro hp
      have hh := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by have := mem_range.mp hh.1; omega,hh.2⟩
    · intro hp
      have hh := Nat.mem_primesLE.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hh.2⟩
  simp only [LambertDigits.Foundations.Entropy.Roughness.rho,PrimeGapNormality.Prime.eulerProdNat,hP,one_div]

/-- Paper: prop:positive (Proposition F.32), true residue-averaged candidate coverage, with only the proved roughness loss.
-/
theorem originalCandidateMean {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y) :
    ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card : ℝ)*(pivotBlockCount B c Γ s Y : ℝ)*
      (1-1/((blockMargin s Y : ℝ)*roughDensity s Y)) ≤
        (∑ a : Fin (frameworkModulus (dilation s Y)),
          ((originalCandidateSet B c Γ s Y a.val).card : ℝ))/(frameworkModulus (dilation s Y) : ℝ) := by
  simp_rw [originalCandidateSetCard hL hfit]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ =>
    ((candidateField (dilation s Y) (initialCutoff B Y) (pivotGap B c Γ s Y)
      (blockMargin s Y) (pivotBlockCount B c Γ s Y) a).card : ℝ))]
  simpa only [frameRoughDensityEq,roughDensity] using
    candidateFieldMean (dilation s Y) (initialCutoff B Y) (pivotGap B c Γ s Y)
      (pivotBlockCount B c Γ s Y) hL

/-- Paper: prop:positive (Proposition F.32), actual row positions obey the numerical tower boundaries.
-/
theorem originalCandidatePositions {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} {a j : ℕ}
    (hL : 0 < blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y ≤ ell Y)
    {d : CandidateRow s Y} (hj : (d,j) ∈ originalCandidateRows B c Γ s Y a) :
    initialCutoff B Y ≤ j ∧ j+blockMargin s Y ≤ ell Y :=
  candidateFieldPositions hL (actualBlocksFit hfit) (memCandidateRowField.mp hj)

/-- Paper: prop:positive (Proposition F.32), the actual first-candidate row spacing is strict.
-/
theorem originalCandidateSeparation {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} {a j t : ℕ}
    (hL : 0 < blockMargin s Y) {d : CandidateRow s Y}
    (hj : (d,j) ∈ originalCandidateRows B c Γ s Y a)
    (ht : (d,t) ∈ originalCandidateRows B c Γ s Y a) (hjt : j<t) :
    j+pivotGap B c Γ s Y<t :=
  candidateFieldSeparation hL (memCandidateRowField.mp hj) (memCandidateRowField.mp ht) hjt

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.originalCandidateMean
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.originalCandidateSeparation
