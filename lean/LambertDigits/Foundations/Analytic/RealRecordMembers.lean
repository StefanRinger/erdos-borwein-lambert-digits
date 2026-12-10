import LambertDigits.Foundations.Analytic.UnsharedRealSources
import LambertDigits.Foundations.Analytic.RealRowSquares

/-! for the first actual the corresponding statement decoder
seam.  The member test evaluates the existing `PaperRestRecord.value`;
its exceptional factor and signed powers are not simplified away.
-/
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:coverage (Lemma F.18), the actual member test at one
signed row, evaluated on the existing full remainder record.
-/
def signedRecordMember {a : ℕ} (data : MStarDataDiv a) (D r s : ℕ)
    (j vbar : ℤ) (L0 : ℕ) (W : PaperRestRecord D) : Prop :=
  signedRowRough D r s j ∧ ∃ e : ℤ,
    W.value data r = (data.coeff 1 : ℝ) * (a : ℝ) ^ e ∧ |e - vbar| ≤ (L0 : ℤ)

/-- Paper: lem:coverage (Lemma F.18), the local good-event decoder
holds on each original real source point. The only possible membership
failures are the existing square event and centered outside-count event.
-/
theorem realRecordMemberOfGood {a D r n s : ℕ} (data : MStarDataDiv a)
    (P : Finset ℕ) {N : ℝ} (hr : r ∈ Ioc (D / 2) D)
    (hn : n ∈ LambertDigits.Arithmetic.Model.initialClass N (LambertDigits.Foundations.Entropy.frameworkModulus D) s)
    (hS : ∀ p ∈ data.S₀, p ≤ D) (j vbar : ℤ) (L0 : ℕ)
    (hR : signedRowRough D r s j) (hrow : 0 < LambertDigits.Pisot.Transfer.activeRowsValue r n j)
    (hgood : ¬paperMembershipBad data D P vbar L0
      (LambertDigits.Pisot.Transfer.signedArithmeticValue n (LambertDigits.Pisot.Transfer.activeRowsOffset r s j))) :
    signedRecordMember data D r s j vbar L0
      (paperRestRecord data D P
        (LambertDigits.Pisot.Transfer.signedArithmeticValue n (LambertDigits.Pisot.Transfer.activeRowsOffset r s j))) := by
  let m := (LambertDigits.Pisot.Transfer.activeRowsValue r n j).toNat
  let v := LambertDigits.Pisot.Transfer.signedArithmeticValue n (LambertDigits.Pisot.Transfer.activeRowsOffset r s j)
  have hr0 : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  have hm : 0 < m := by dsimp only [m]; omega
  have hnum : v = r * m := realRowNumeratorNat hr0 (mem_Ioc.mp hr).2
    (mem_filter.mp hn).2 j hrow.le
  have hactualR := signedRoughAtRealSource hr hn hR
  have hrough : LambertDigits.Resonance.Geometry.Converse.RoughAt D m := by
    intro p hp hpD hdiv
    apply hactualR p hp hpD
    have hcast : (m : ℤ) = LambertDigits.Pisot.Transfer.activeRowsValue r n j := Int.toNat_of_nonneg hrow.le
    rw [← hcast]
    exact_mod_cast hdiv
  have hQ : ∀ p : ℕ, p.Prime → D < p → ¬p ^ 2 ∣ r * m := by
    intro p hp hpD hdiv
    apply hgood
    refine Or.inl ⟨p, hp, hpD, ?_⟩
    change p ^ 2 ∣ v
    rwa [hnum]
  have hdev : |((paperRestRecord data D P v).outsideActiveCount : ℤ) - vbar| ≤ L0 := by
    by_contra h
    exact hgood (Or.inr (lt_of_not_ge h))
  refine ⟨hR, ((paperRestRecord data D P v).outsideActiveCount : ℤ), ?_, hdev⟩
  have hvalue := paperRestRecord_member_value data P hr0 hm hrough hQ hS
  rw [← hnum] at hvalue
  simpa only [zpow_natCast, v] using hvalue

end LambertDigits.Foundations.Analytic
