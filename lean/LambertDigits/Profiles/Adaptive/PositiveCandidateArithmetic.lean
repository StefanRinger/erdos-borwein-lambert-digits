import LambertDigits.Profiles.Adaptive.PositiveAdaptiveCandidates
import LambertDigits.Profiles.Adaptive.PositiveCandidateSourceLoss

/-! # The real decoded remainder on every rough candidate -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCoverage
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), roughness and absence of large squares imply squarefreeness of the actual cofactor.
-/
theorem roughCofactorSquarefree {D d m : ℕ} (hm : 0 < m) (hR : isRough D m)
    (hQ : ∀ p : ℕ, p.Prime → D<p → ¬p^2∣d*m) : Squarefree m := by
  apply Nat.squarefree_of_factorization_le_one hm.ne'
  intro p
  by_cases hp : p.Prime
  · by_cases hpD : p ≤ D
    · rw [Nat.factorization_eq_zero_of_not_dvd (hR p hp hpD)]
      exact Nat.zero_le 1
    · by_contra hle
      have hsq : p^2∣m := (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
      exact hQ p hp (by omega) (dvd_mul_of_dvd_right hsq d)
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le 1

/-- Paper: prop:positive (Proposition F.32), on every good rough candidate both actual factor counts have remainder exactly V.
-/
theorem factorCountOnGoodCandidate {f : ℕ → ℕ} (hf : IsFactorCount f)
    {D d m : ℕ} (P : Finset ℕ) (hd : 0<d) (hdD : d≤D) (hm : 0<m)
    (hP : ∀ p∈P,D<p) (hR : isRough D m)
    (hQ : ∀ p : ℕ,p.Prime → D<p → ¬p^2∣d*m) :
    f m = windowCount P (d*m)+remainderCount D P (d*m) := by
  have hω := structure_omega P hd hdD hm hP
  rw [small_count_eq_zero_of_rough hR,Nat.add_zero] at hω
  rcases hf with rfl | rfl
  · exact hω
  · have he := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hm.ne').mpr
      (roughCofactorSquarefree hm hR hQ)
    exact he.symm.trans hω
end LambertDigits.Profiles.Adaptive.PositiveCoverage

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveCandidates PositiveSource PositiveCoverage LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), a total read index for a candidate row, clipped only outside the genuine candidate field.
-/
def candidateReadIndex {B : ℕ} {s : ℕ → ℝ} {Y : ℝ}
    (dj : CandidateRow s Y × ℕ) : ReadIndex B s Y :=
  (dj.1,⟨min dj.2 (extendedLength B Y),by omega⟩)

/-- Paper: prop:positive (Proposition F.32), actual candidates are never clipped by the total read-index decoder.
-/
theorem candidateReadIndexValue {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ} {a : ℕ}
    (hL : 0<blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y≤ell Y)
    {dj : CandidateRow s Y × ℕ} (hj : dj∈originalCandidateRows B c Γ s Y a) :
    (candidateReadIndex (B:=B) dj).2.val=dj.2 := by
  have hpos := originalCandidatePositions hL hfit hj
  have hjL : dj.2≤extendedLength B Y := by unfold extendedLength; omega
  exact min_eq_left hjL

/-- Paper: prop:positive (Proposition F.32), the model candidate and the common record read use exactly the same coordinate.
-/
theorem candidateCoordinateEqRead {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (a : Fin (frameworkModulus (dilation s Y)))
    (hL : 0<blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y≤ell Y)
    {dj : CandidateRow s Y × ℕ} (hj : dj∈originalCandidateRows B c Γ s Y a.val) :
    candidateCoordinate B s Y a.val dj=recordReadOffset a (candidateReadIndex dj) := by
  apply Subtype.ext
  rw [candidateCoordinateValue hL hfit hj]
  change candidateOffset dj.1.val a.val dj.2 =
    readOffset dj.1.val a.val (candidateReadIndex (B:=B) dj).2.val
  rw [candidateReadIndexValue hL hfit hj]
  rfl

/-- Paper: prop:positive (Proposition F.32), every actual original candidate is rough at each point of its own source progression.
-/
theorem candidateReadRough {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ)≤sampleScale s Y)
    {a : Fin (frameworkModulus (dilation s Y))} {n : ℕ}
    (hn : n∈probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a)
    {dj : CandidateRow s Y × ℕ} (hj : dj∈originalCandidateRows B c Γ s Y a.val) :
    isRough (dilation s Y) (readNumber dj.1.val dj.2 (n : ℤ)) := by
  have han := readNaturalPointMem hN hn
  have h := candidateFieldAtSource (memCandidateRowField.mp hj) (readPointModEq hN han)
  rw [readNumberNatCast]
  exact h.1

/-- Paper: prop:positive (Proposition F.32), on the actual source, a good original candidate passes the decoded remainder test on both coding branches.
-/
theorem candidateDecodedRemainderGood {ψ : ℕ → ℤ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {B : ℕ} {c Γ : ℝ} {s : ℕ → ℝ} {Y : ℝ}
    (hN : 2*(frameworkModulus (dilation s Y) : ℝ)≤sampleScale s Y)
    (hP : ∀ p∈primeWindow s Y,dilation s Y<p)
    (hL : 0<blockMargin s Y) (hfit : initialCutoff B Y+blockMargin s Y≤ell Y)
    {a : Fin (frameworkModulus (dilation s Y))} {n : ℕ}
    (hn : n∈probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a)
    {dj : CandidateRow s Y × ℕ} (hj : dj∈originalCandidateRows B c Γ s Y a.val)
    (hgood : ¬candidateSourceBad s Y (candidateCoordinate B s Y a.val dj).val n) :
    (recordRemainder f a (fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩) (candidateReadIndex dj) : ℝ)≤
      sqrt (poissonMean s Y) := by
  by_cases hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y
  · have han := readNaturalPointMem hN hn
    have hjval := candidateReadIndexValue hL hfit hj
    have hd := dilatation_pos dj.1.property
    have hdD := dilatation_le dj.1.property
    have hm := readNumberPositive hN hd dj.2 han
    have hsite := readSiteIdentity hN hd hdD dj.2 han
    simp only [Int.toNat_natCast] at hsite
    have hcoord := candidateCoordinateValue hL hfit hj
    change (candidateCoordinate B s Y a.val dj).val=readOffset dj.1.val a.val dj.2 at hcoord
    have hgood' := not_or.mp hgood
    have hQ : ∀ p : ℕ,p.Prime → dilation s Y<p → ¬p^2∣dj.1.val*readNumber dj.1.val dj.2 (n : ℤ) := by
      intro p hp hpD hdiv
      apply hgood'.2
      refine ⟨p,hp,hpD,?_⟩
      rw [hcoord,hsite]
      exact hdiv
    have hfread := factorCountOnGoodCandidate hf (primeWindow s Y) hd hdD hm hP
      (candidateReadRough hN hn hj) hQ
    rw [← hsite,← hcoord] at hfread
    have hcount := readCounterEqWholeWindow hN hd hdD dj.2 han
    simp only [Int.toNat_natCast] at hcount
    rw [← hcoord] at hcount
    have hdecode := recordRemainderAtSteepSource (ψ := ψ) (B := B) hf hN hP hsteep han (candidateReadIndex dj)
    rw [hjval] at hdecode
    have he : recordRemainder f a (fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩) (candidateReadIndex dj)=
        remainderCount (dilation s Y) (primeWindow s Y) (n+(candidateCoordinate B s Y a.val dj).val) := by
      change f (readNumber dj.1.val dj.2 (n : ℤ)) = readCounter s Y dj.1.val dj.2 (n : ℤ)+_ at hdecode
      rw [hcount] at hdecode
      exact Nat.add_left_cancel (hdecode.symm.trans hfread)
    rw [he]
    exact le_of_not_gt hgood'.1
  · simp only [fullRestRecord,if_neg hsteep,recordRemainder,Nat.cast_zero]
    exact sqrt_nonneg _

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateDecodedRemainderGood
