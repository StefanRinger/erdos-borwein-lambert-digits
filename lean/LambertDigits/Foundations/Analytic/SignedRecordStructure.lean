import LambertDigits.Foundations.Analytic.RecordCounts
import LambertDigits.Normality.Divergence.Pisot.SignedRecords

/-! one shared signed V/Q/Ecap record for all structural
statements the corresponding statement(a-d). For the finite statement, r>=2 suffices; for every
paper row r in (D/2,D], this holds automatically when D>=4.
The actual cofactor may still equal exactly 1. The extra condition
r>=2 serves solely the existing positive AP-expansion adapter.

The subsequent AdditiveRecordStructure adapter adds the additive
dummy payload b_p(v)=1. The statement here is the complete multiplicative
record statement; full activity is explicitly not required.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:structure (Lemma F.1), replacing a signed shift by
its known residue representative preserves exactly the cap divisibility. -/
theorem signedCapDivisibility {Q : ℕ} (hQ : 0 < Q) (p s : ℕ) (t : ℤ) :
    p ^ Q.factorization p ∣ s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q t ↔
      (p : ℤ) ^ Q.factorization p ∣ (s : ℤ) + t := by
  have hdiv : p ^ Q.factorization p ∣ Q := Nat.ordProj_dvd Q p
  have hdivZ : (p : ℤ) ^ Q.factorization p ∣ (Q : ℤ) := by exact_mod_cast hdiv
  have hmod : Int.ModEq (Q : ℤ)
      ((s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q t : ℕ) : ℤ) ((s : ℤ) + t) := by
    push_cast
    exact (LambertDigits.Pisot.Transfer.signed_remainder_representative_mod_eq hQ t).add_left s
  have hh := (Int.ModEq.of_dvd hdivZ hmod).dvd_iff
  constructor
  · intro h
    exact hh.mp (by exact_mod_cast h)
  · intro h
    exact_mod_cast hh.mpr h

/-- Paper: lem:structure (Lemma F.1), the Ecap field is the literal
set of prime/valuation pairs selected by p^v_p(Q) dividing s+t in Z. -/
theorem signedRecordEcapLiteral {a : ℕ} (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) {Q : ℕ} (hQ : 0 < Q)
    (s n p v : ℕ) (t : ℤ) :
    (p, v) ∈ (Pisot.signedPaperRemainder d D P Q s t n).ecap ↔
      p.Prime ∧ p ≤ D ∧ (p : ℤ) ^ Q.factorization p ∣ (s : ℤ) + t ∧
        v = (LambertDigits.Pisot.Transfer.signedArithmeticValue n t).factorization p := by
  change (p, v) ∈ LambertDigits.Normality.Divergence.Exponential.paperEcap D Q (s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q t)
    0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) ↔ _
  rw [LambertDigits.Normality.Divergence.Exponential.mem_paperEcap]
  simp only [Nat.add_zero]
  rw [signedCapDivisibility hQ p s t]

/-- Paper: lem:structure (Lemma F.1), naturalization preserves the
actual positive integer cofactor and the common signed source numerator. -/
theorem signedCofactorSourceIdentity {D r n s : ℕ}
    (hr : 0 < r) (hrD : r ≤ D)
    (hns : Nat.ModEq (LambertDigits.Foundations.Entropy.frameworkModulus D) n s) (j : ℤ)
    (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j) :
    LambertDigits.Pisot.Transfer.signedArithmeticValue n (LambertDigits.Pisot.Transfer.activeRowsOffset r s j) =
      r * (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat := by
  have hid := LambertDigits.Pisot.Transfer.active_rows_offset_source_identity hr hrD hns j
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hpos : 0 ≤ (n : ℤ) + LambertDigits.Pisot.Transfer.activeRowsOffset r s j := by
    rw [hid]
    exact mul_nonneg hrZ.le (by omega)
  have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos
  have hmcast : ((LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat : ℤ) =
      LambertDigits.Pisot.Transfer.activeRowsValue r n j := Int.toNat_of_nonneg (by omega)
  apply Int.natCast_inj.mp
  rw [hcast, Nat.cast_mul, hmcast, hid]

/-- Paper: lem:structure (Lemma F.1), the common signed compressed
record expands correctly even when the genuine cofactor is exactly one. -/
theorem signedRowRecordExpansion {a N Q D r n s : ℕ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hQeq : Q = LambertDigits.Foundations.Entropy.frameworkModulus D) (hr : 2 ≤ r) (hrD : r ≤ D)
    (hn : n ∈ apClass N Q s) (j : ℤ)
    (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j) :
    (Pisot.signedPaperRemainder d D P Q s
      (LambertDigits.Pisot.Transfer.activeRowsOffset r s j) n).expand Q
      (s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q (LambertDigits.Pisot.Transfer.activeRowsOffset r s j)) 0 =
      paperRestRecord d D P
        (r * (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat) := by
  have hns : Nat.ModEq (LambertDigits.Foundations.Entropy.frameworkModulus D) n s := by
    simpa only [hQeq] using (mem_filter.mp hn).2
  have hid := LambertDigits.Pisot.Transfer.active_rows_offset_source_identity
    (by omega : 0 < r) hrD hns j
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hnt : 2 ≤ (n : ℤ) + LambertDigits.Pisot.Transfer.activeRowsOffset r s j := by
    rw [hid]
    nlinarith
  rw [Pisot.signed_paper_remainder_expand d P hQ hn _ hnt,
    signedCofactorSourceIdentity (by omega : 0 < r) hrD hns j hm]

/-- Paper: lem:structure, lem:active-structure (Lemma F.1(a-d)),
F:structure, the complete multiplicative structure from
one literal signed V/Q/Ecap record. The local excess and coefficient are
explicit functions of that record and known row data; inactive repeated
primes are retained throughout.
-/
theorem signedMultiplicativeStructure {a N Q D r n s : ℕ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hQeq : Q = LambertDigits.Foundations.Entropy.frameworkModulus D) (hr : 2 ≤ r) (hrD : r ≤ D)
    (hn : n ∈ apClass N Q s) (j : ℤ)
    (hm : 1 ≤ LambertDigits.Pisot.Transfer.activeRowsValue r n j)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hP : ∀ p ∈ P, p ∈ d.P₀) (hPD : ∀ p ∈ P, D < p) :
    let m := (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat
    let t := LambertDigits.Pisot.Transfer.activeRowsOffset r s j
    let W := Pisot.signedPaperRemainder d D P Q s t n
    let R := W.expand Q (s + LambertDigits.Pisot.Transfer.signedRemainderRepresentative Q t) 0
    activeFactorCount d.P₀ m =
        primeCountIn P (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) +
          R.outsideActiveCount + offsetActiveCorrection d.P₀ D r s t ∧
    recordExcess R r = LambertDigits.Profiles.Adaptive.omegaExcess m ∧
    (d.coeff m : ℝ) =
      (a : ℝ) ^ primeCountIn P (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) * R.value d r ∧
    IntegerPowerLocalization a (R.value d r) ∧
    (Squarefree m → recordExcess R r = 0) ∧
    (RoughAt D m → Squarefree m → R.value d r =
      (d.coeff 1 : ℝ) * (a : ℝ) ^ R.outsideActiveCount) := by
  have hns : Nat.ModEq (LambertDigits.Foundations.Entropy.frameworkModulus D) n s := by
    simpa only [hQeq] using (mem_filter.mp hn).2
  have hr0 : 0 < r := by omega
  have hm0 : 0 < (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat := by omega
  dsimp only
  rw [signedRowRecordExpansion d P hQ hQeq hr hrD hn j hm,
    signedCofactorSourceIdentity hr0 hrD hns j hm,
    offsetActiveCorrectionOfRow d.P₀ D hr0 s j]
  refine ⟨?_, recordExcessAtCofactor d P hr0 hrD hm0,
    coeff_eq_offsetCount_mul_paperRest d D P r _ hr0 hrD hm0 hS hP hPD,
    recordValueLocalized d _ r, ?_, ?_⟩
  · have hh := activeFactorCountAtCofactor d P hr0 hrD hm0 hP hPD
    rw [smallActiveCountOnSignedRow d.P₀ hr0 hrD hns j hm] at hh
    exact hh
  · intro hsq
    rw [recordExcessAtCofactor d P hr0 hrD hm0]
    exact squarefreeExcessZero hm0 hsq
  · intro hrough hsq
    exact roughSquarefreeRecordValue d P hr0 hrD hm0 hrough hsq hS

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.signedCapDivisibility
#print axioms LambertDigits.Foundations.Analytic.signedCapDivisibility
#check @LambertDigits.Foundations.Analytic.signedRecordEcapLiteral
#print axioms LambertDigits.Foundations.Analytic.signedRecordEcapLiteral
#check @LambertDigits.Foundations.Analytic.signedCofactorSourceIdentity
#print axioms LambertDigits.Foundations.Analytic.signedCofactorSourceIdentity
#check @LambertDigits.Foundations.Analytic.signedRowRecordExpansion
#print axioms LambertDigits.Foundations.Analytic.signedRowRecordExpansion
#check @LambertDigits.Foundations.Analytic.signedMultiplicativeStructure
#print axioms LambertDigits.Foundations.Analytic.signedMultiplicativeStructure
