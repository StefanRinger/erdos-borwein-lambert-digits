import LambertDigits.Foundations.Analytic.RecordAlgebra
import LambertDigits.Pisot.Transfer.ActiveStructure
import LambertDigits.Normality.Divergence.Exponential.Members

/-! unrestricted counting and special-case adapters for F.1.
The small active count depends on the row; the large count remains
at the common original offset. No analysis or entropy assumption
is required.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:structure (Lemma F.1(a)), omega_0 of the actual positive
argument, counting every active prime once. -/
def activeFactorCount (P₀ : Set ℕ) (m : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p => p ∈ P₀)).card

/-- Paper: lem:structure (Lemma F.1(a)), the small active prime count. -/
def smallActiveCount (P₀ : Set ℕ) (D m : ℕ) : ℕ :=
  (D.primesLE.filter (fun p => p ∈ P₀ ∧ p ∣ m)).card

/-- Paper: lem:structure (Lemma F.1(a)), the row-specific deterministic
correction, including negative integer row indices and residue zero. -/
def rowActiveCorrection (P₀ : Set ℕ) (D r s : ℕ) (j : ℤ) : ℕ :=
  (D.primesLE.filter (fun p => p ∈ P₀ ∧
    (p : ℤ) ∣ LambertDigits.Pisot.Transfer.activeRowsValue r s j)).card

/-- Recover the signed row index from the known residue, dilation and
physical offset; no random source value enters this decoder. -/
def rowIndexFromOffset (r s : ℕ) (t : ℤ) : ℤ :=
  (t - (LambertDigits.Foundations.Entropy.candidatesOffset r s 0 : ℤ)) / (r : ℤ)

/-- Paper: lem:structure (Lemma F.1(a)), a positive dilation makes
the physical offset determine the signed row index uniquely. -/
theorem rowIndexFromOffsetCorrect {r : ℕ} (hr : 0 < r) (s : ℕ) (j : ℤ) :
    rowIndexFromOffset r s (LambertDigits.Pisot.Transfer.activeRowsOffset r s j) = j := by
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold rowIndexFromOffset LambertDigits.Pisot.Transfer.activeRowsOffset
  calc
    ((LambertDigits.Foundations.Entropy.candidatesOffset r s 0 : ℤ) + (r : ℤ) * j -
        (LambertDigits.Foundations.Entropy.candidatesOffset r s 0 : ℤ)) / (r : ℤ) = ((r : ℤ) * j) / r := by
      congr 1
      ring
    _ = j := Int.mul_ediv_cancel_left j hrZ

/-- Paper: lem:structure (Lemma F.1(a)), gamma is literally a
function of (s,r,t), before n is sampled. -/
def offsetActiveCorrection (P₀ : Set ℕ) (D r s : ℕ) (t : ℤ) : ℕ :=
  rowActiveCorrection P₀ D r s (rowIndexFromOffset r s t)

/-- Paper: lem:structure (Lemma F.1(a)), the offset-only and
row-index descriptions of the known correction agree exactly. -/
theorem offsetActiveCorrectionOfRow (P₀ : Set ℕ) (D : ℕ) {r : ℕ}
    (hr : 0 < r) (s : ℕ) (j : ℤ) :
    offsetActiveCorrection P₀ D r s (LambertDigits.Pisot.Transfer.activeRowsOffset r s j) =
      rowActiveCorrection P₀ D r s j := by
  rw [offsetActiveCorrection, rowIndexFromOffsetCorrect hr]

/-- Paper: lem:structure (Lemma F.1(a)), exact small/large active
factor partition at every positive integer. -/
theorem activeFactorCountSplit {a : ℕ} (d : MStarDataDiv a) (D m : ℕ)
    (hm : 0 < m) :
    activeFactorCount d.P₀ m = smallActiveCount d.P₀ D m +
      (paperLargeActivePrimes d D m).card := by
  let A := m.primeFactors.filter (fun p => p ∈ d.P₀)
  have hlo : A.filter (fun p => p ≤ D) =
      D.primesLE.filter (fun p => p ∈ d.P₀ ∧ p ∣ m) := by
    ext p
    simp only [A, mem_filter, Nat.mem_primeFactors_of_ne_zero hm.ne', Nat.mem_primesLE]
    tauto
  have hhi : A.filter (fun p => ¬p ≤ D) = paperLargeActivePrimes d D m := by
    ext p
    simp only [A, LambertDigits.Normality.Divergence.Exponential.paperLargeActivePrimes,
      LambertDigits.Normality.Divergence.Exponential.paperLargePrimes,
      Nat.support_factorization, mem_filter, not_le]
    tauto
  have hh := Finset.card_filter_add_card_filter_not (s := A) (fun p => p ≤ D)
  rw [hlo, hhi] at hh
  exact hh.symm

/-- Paper: lem:structure (Lemma F.1(a)), the actual large-prime
partition is shared at the common numerator r*m; gamma remains row-specific. -/
theorem activeFactorCountAtCofactor {a D r m : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hr : 0 < r) (hrD : r ≤ D) (hm : 0 < m)
    (hP : ∀ p ∈ P, p ∈ d.P₀) (hPD : ∀ p ∈ P, D < p) :
    activeFactorCount d.P₀ m = primeCountIn P (r * m) +
      (paperOutsideActivePrimes d D P (r * m)).card + smallActiveCount d.P₀ D m := by
  have hlarge : paperLargeActivePrimes d D (r * m) =
      paperLargeActivePrimes d D m := by
    unfold LambertDigits.Normality.Divergence.Exponential.paperLargeActivePrimes
    rw [LambertDigits.Normality.Divergence.Exponential.paperLargePrimes_mul hr hrD hm]
  have hsplit := paperLargeActive_count_split d D P (r * m)
    (Nat.mul_pos hr hm) hP hPD
  have hcount := activeFactorCountSplit d D m hm
  rw [hlarge] at hsplit
  omega

/-- Paper: lem:structure (Lemma F.1(a)), the small correction is fixed
by the residue and row even when the row index is negative. -/
theorem smallActiveCountOnSignedRow (P₀ : Set ℕ) {D r n s : ℕ}
    (hr : 0 < r) (hrD : r ≤ D)
    (hns : Nat.ModEq (LambertDigits.Foundations.Entropy.frameworkModulus D) n s) (j : ℤ)
    (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j) :
    smallActiveCount P₀ D (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat =
      rowActiveCorrection P₀ D r s j := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  have hcast : ((LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat : ℤ) =
      LambertDigits.Pisot.Transfer.activeRowsValue r n j := Int.toNat_of_nonneg (by omega)
  have hdvd : p ∣ (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat ↔
      (p : ℤ) ∣ LambertDigits.Pisot.Transfer.activeRowsValue r n j := by
    rw [← hcast]
    exact_mod_cast (Iff.rfl : p ∣ (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat ↔
      p ∣ (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat)
  have hknown := LambertDigits.Pisot.Transfer.active_rows_value_small_prime_division hr hrD hns
    (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 j
  exact and_congr_right (fun _ => hdvd.trans hknown)

/-- Paper: lem:structure (Lemma F.1(b)), the full-prime active count
is the original omega, rather than a new counting convention. -/
theorem activeFactorCountAllPrimes (m : ℕ) :
    activeFactorCount {p : ℕ | p.Prime} m = ArithmeticFunction.cardDistinctFactors m := by
  have hfilter : m.primeFactors.filter (fun p : ℕ => p.Prime) = m.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  unfold activeFactorCount
  simp only [Set.mem_ofPred_eq]
  rw [hfilter, ArithmeticFunction.cardDistinctFactors_apply,
    ← Nat.toFinset_factors, List.card_toFinset]

/-- Paper: lem:structure (Lemma F.1(d)), squarefree rough cofactors
leave exactly the exceptional zero-valuation constant times a^V. -/
theorem roughSquarefreeRecordValue {a D r m : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hr : 0 < r) (hrD : r ≤ D) (hm : 0 < m)
    (hrough : RoughAt D m) (hsq : Squarefree m)
    (hS : ∀ p ∈ d.S₀, p ≤ D) :
    (paperRestRecord d D P (r * m)).value d r =
      (d.coeff 1 : ℝ) * (a : ℝ) ^
        (paperRestRecord d D P (r * m)).outsideActiveCount := by
  have hnonsq : ∀ p : ℕ, p.Prime → D < p → ¬p ^ 2 ∣ 1 * m := by
    intro p hp _ hp2
    have hv := (hp.pow_dvd_iff_le_factorization hm.ne').mp (by simpa using hp2)
    have hle := (Nat.squarefree_iff_factorization_le_one hm.ne').mp hsq p
    omega
  have hV : (paperRestRecord d D P (r * m)).outsideActiveCount =
      (paperRestRecord d D P m).outsideActiveCount := by
    change (paperOutsideActivePrimes d D P (r * m)).card = _
    rw [paperOutsideActivePrimes_mul d P hr hrD hm]
    rfl
  rw [paperRestRecord_value_mul d P hr hrD hm, hV]
  simpa only [one_mul] using paperRestRecord_member_value d P
    (r := 1) (by decide) hm hrough hnonsq hS

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.rowIndexFromOffsetCorrect
#print axioms LambertDigits.Foundations.Analytic.rowIndexFromOffsetCorrect
#check @LambertDigits.Foundations.Analytic.offsetActiveCorrectionOfRow
#print axioms LambertDigits.Foundations.Analytic.offsetActiveCorrectionOfRow
#check @LambertDigits.Foundations.Analytic.activeFactorCountSplit
#print axioms LambertDigits.Foundations.Analytic.activeFactorCountSplit
#check @LambertDigits.Foundations.Analytic.activeFactorCountAtCofactor
#print axioms LambertDigits.Foundations.Analytic.activeFactorCountAtCofactor
#check @LambertDigits.Foundations.Analytic.smallActiveCountOnSignedRow
#print axioms LambertDigits.Foundations.Analytic.smallActiveCountOnSignedRow
#check @LambertDigits.Foundations.Analytic.activeFactorCountAllPrimes
#print axioms LambertDigits.Foundations.Analytic.activeFactorCountAllPrimes
#check @LambertDigits.Foundations.Analytic.roughSquarefreeRecordValue
#print axioms LambertDigits.Foundations.Analytic.roughSquarefreeRecordValue
