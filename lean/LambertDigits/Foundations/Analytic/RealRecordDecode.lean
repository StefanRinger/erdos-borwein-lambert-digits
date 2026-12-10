import LambertDigits.Foundations.Analytic.RealAPPrimeMeans
import LambertDigits.Foundations.Analytic.RecordCounts
import LambertDigits.Normality.Divergence.Pisot.SignedRecords

/-! literal Ecap reconstruction. The actual `PaperEcapRestRecord` is
unchanged. A temporary arithmetic interval (v-1,2(v-1)] is used only
to consume the original scale-free valuation decoder at the same integer v;
no probability, source scale, modulus, or record is replaced.
-/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Pisot.Transfer
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:structure, lem:coverage (Lemmas F.18/the corresponding statement), the actual
capped V/Q/Ecap record expands from its known congruence, independently
of any choice of source scale.
-/
theorem signedRecordExpandOfCongruence {a Q D s n : ℕ}
    (data : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hns : Nat.ModEq Q n s) (t : ℤ) (hnt : 2 ≤ (n : ℤ) + t) :
    (Pisot.signedPaperRemainder data D P Q s t n).expand Q
      (s + signedRemainderRepresentative Q t) 0 =
      paperRestRecord data D P (signedArithmeticValue n t) := by
  have hnon : 0 ≤ (n : ℤ) + t := by omega
  have htwo : 2 ≤ signedArithmeticValue n t := by
    have hc := signed_arithmetic_value_cast hnon
    omega
  have hres : Nat.ModEq Q (signedArithmeticValue n t)
      (s + signedRemainderRepresentative Q t) :=
    (signed_arithmetic_value_mod_eq hQ t hnon).trans (hns.add_right _)
  have haux : signedArithmeticValue n t ∈
      apClass (signedArithmeticValue n t - 1) Q
        (s + signedRemainderRepresentative Q t) :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hres⟩
  simpa only [Pisot.signedPaperRemainder, Nat.add_zero] using
    paperEcapRestRecord_expand data (D := D) (t := 0) P hQ haux

/-- Paper: lem:structure, lem:coverage (Lemmas F.18/the corresponding statement), exact
reconstruction on the original real arithmetic source.
-/
theorem realSignedRecordExpand {a Q D s n : ℕ} {N : ℝ}
    (data : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hn : n ∈ LambertDigits.Arithmetic.Model.initialClass N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    (Pisot.signedPaperRemainder data D P Q s t n).expand Q
      (s + signedRemainderRepresentative Q t) 0 =
      paperRestRecord data D P (signedArithmeticValue n t) :=
  signedRecordExpandOfCongruence data P hQ (mem_filter.mp hn).2 t hnt

/-- Paper: lem:structure, lem:coverage (Lemmas F.18/the corresponding statement), the exact
capped record at a positive literal signed row decodes to its true numerator
record. In particular a cofactor equal to one is retained.
-/
theorem realSignedRowRecordExpand {a D r s n : ℕ} {N : ℝ}
    (data : MStarDataDiv a) (P : Finset ℕ) (hr : 2 ≤ r) (hrD : r ≤ D)
    (hn : n ∈ LambertDigits.Arithmetic.Model.initialClass N (LambertDigits.Foundations.Entropy.frameworkModulus D) s)
    (j : ℤ) (hm : 1 ≤ activeRowsValue r n j) :
    (Pisot.signedPaperRemainder data D P (LambertDigits.Foundations.Entropy.frameworkModulus D) s
      (activeRowsOffset r s j) n).expand (LambertDigits.Foundations.Entropy.frameworkModulus D)
        (s + signedRemainderRepresentative (LambertDigits.Foundations.Entropy.frameworkModulus D)
          (activeRowsOffset r s j)) 0 =
      paperRestRecord data D P (signedArithmeticValue n (activeRowsOffset r s j)) := by
  apply realSignedRecordExpand data P (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hn
  rw [active_rows_offset_source_identity (by omega : 0 < r) hrD
    (mem_filter.mp hn).2 j]
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
  nlinarith

end LambertDigits.Foundations.Analytic
