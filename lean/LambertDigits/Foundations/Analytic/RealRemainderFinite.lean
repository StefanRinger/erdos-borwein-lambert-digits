import LambertDigits.Foundations.Analytic.RealEntropyBudgets

/-! the exact displayed the corresponding statement finite estimate
in bits on the literal real source. The remaining hypotheses are finite
scale inequalities and the actual the corresponding statement outside-coordinate entropy bound;
no hypothesis is equivalent to the remainder conclusion.
-/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the literal displayed real-source coordinate entropy bound in bits. -/
theorem realMeanSignedReadEntropyBitsLe {a Q D X : ℕ} {N nu C : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 2 ≤ D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (hC : 0 ≤ C) (hnu : 1 ≤ nu) (hlognu : 1 ≤ log nu)
    (hrepeated : realRepeatedMomentBound N Q D X ≤ 1)
    (hsmall : realSmallResidualMomentBound N Q X ≤ 2) (T : Finset ℤ)
    (hnt : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (hOutside : ∀ s : Fin Q, ∀ t ∈ T, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideActiveCount) ≤
        log (5 * nu + C) + 3 * log 2) :
    (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t) / log 2) / Q ≤
      realRemainderLogConstant d C * log nu * (T.card : ℝ) * octaveDivisorDensity D Q +
        realRemainderCapConstant * (T.card : ℝ) / log (D : ℝ) := by
  have hD0 : 0 < D := by omega
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  have h := realMeanSignedReadEntropyLe d P hQ hN hD0 hmodulus hS hread hcut T
    hnt hX (log (5 * nu + C) + 3 * log 2) hOutside
  have hlarge := realLargeRecordLogBudget d hN0 hD0 hC hnu hlognu hrepeated
  have hcap := realSmallRecordLogBudget hN0 hD hsmall
  have hrho : 0 ≤ octaveDivisorDensity D Q := by
    unfold octaveDivisorDensity
    positivity
  have hbudget := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hlarge hrho) hcap)
    (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)
  have hnat := h.trans hbudget
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlogD : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (show 1 < D by omega))
  have hbit := div_le_div_of_nonneg_right hnat hlog2.le
  have hlhs :
      (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
        (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t) / log 2) / Q =
      ((∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
        (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t)) / Q) / log 2 := by
    simp_rw [← sum_div]
    ring
  rw [hlhs]
  convert hbit using 1
  field_simp
  <;> ring

end LambertDigits.Foundations.Analytic
