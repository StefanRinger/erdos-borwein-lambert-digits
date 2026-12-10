import LambertDigits.Foundations.Analytic.ArbitraryCouplingMarginals
import LambertDigits.Foundations.Analytic.RealRecordMembers
import LambertDigits.Foundations.Analytic.RealRecordDecode

/-! the genuine Ecap remainder coordinate
under an arbitrary coupling. Its small-prime decoder is the existing
expand map. No artificial full-valuation record is substituted for W.
-/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:coverage (Lemma F.18), a genuine decoded remainder
coordinate under any coupling can fail the actual member test only at
the original large-square/common-center exceptional event.
-/
theorem arbitraryCouplingSignedRecordMemberLoss {Ω : Type*} {a D r : ℕ} {N : ℝ}
    (data : MStarDataDiv a) (P : Finset ℕ) (hr : r ∈ Ioc (D / 2) D)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D)) (j b : ℤ) (L0 : ℕ)
    (hS : ∀ p ∈ data.S₀, p ≤ D) (hR : signedRowRough D r s.val j)
    (hrow : ∀ n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s,
      0 < activeRowsValue r n j)
    (htwo : ∀ n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s,
      2 ≤ (n : ℤ) + activeRowsOffset r s.val j)
    (p : Ω → ℝ) (hp : HasSum p 1) (W : Ω → PaperEcapRestRecord D)
    (hW : ∀ w, weightedPushforward p W w =
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).law
        (Pisot.signedPaperRemainder data D P (LambertDigits.Foundations.Entropy.frameworkModulus D) s.val
          (activeRowsOffset r s.val j)) w) :
    weightedEventMass p {ω | ¬ signedRecordMember data D r s.val j b L0
      ((W ω).expand (LambertDigits.Foundations.Entropy.frameworkModulus D)
        (s.val + signedRemainderRepresentative (LambertDigits.Foundations.Entropy.frameworkModulus D)
          (activeRowsOffset r s.val j)) 0)} ≤
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).expectation
        (fun n => if paperMembershipBad data D P b L0
          (signedArithmeticValue n (activeRowsOffset r s.val j))
          then (1 : ℝ) else 0) := by
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let S := realAPSample N Q s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN
  let t := activeRowsOffset r s.val j
  let W₀ := Pisot.signedPaperRemainder data D P Q s.val t
  let E (w : PaperEcapRestRecord D) : Prop :=
    ¬ signedRecordMember data D r s.val j b L0
      (w.expand Q (s.val + signedRemainderRepresentative Q t) 0)
  change weightedEventMass p {ω | E (W ω)} ≤ S.expectation _
  rw [arbitraryCouplingRemainderEvent S W₀ p hp W hW E]
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (S.w_nonneg n hn)
  by_cases hb : paperMembershipBad data D P b L0 (signedArithmeticValue n t)
  · simp only [if_pos hb]
    split_ifs <;> norm_num
  · have hm : ¬ E (W₀ n) := by
      dsimp only [E, W₀]
      apply not_not.mpr
      rw [realSignedRecordExpand data P (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hn t (htwo n hn)]
      exact realRecordMemberOfGood data P hr hn hS j b L0 hR (hrow n hn) hb
    simp only [if_neg hm]
    split_ifs <;> norm_num

end LambertDigits.Foundations.Analytic
