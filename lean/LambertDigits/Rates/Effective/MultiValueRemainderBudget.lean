import LambertDigits.Rates.Effective.MultiValueRemainderRead
import LambertDigits.Foundations.Analytic.RealEntropyBudgets

/-! # Scalar budgets for the literal multi-value remainder estimate -/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence
open LambertDigits.MultiValue.Model.Exponential
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective.MultiValueReal

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- `lem:Frest`, the explicit entropy
coefficient for the class vector and the class-labelled repeated payload.
-/
def realRemainderLogConstant (d : LambertDigits.MultiValue.Model.MultiValueData a) (C : ℝ) : ℝ :=
  ((rank : ℝ) * (1 + log (5 + C) + 3 * log 2) +
    (log 2 + 1 + log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ))) / log 2

/-- `lem:Frest`, the class-labelled payload
factor is at least one, so its logarithmic entropy cost is nonnegative.
-/
theorem realRepeatedPayloadLogNonneg (d : LambertDigits.MultiValue.Model.MultiValueData a) :
    0 ≤ log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
  apply log_nonneg
  have hk : 1 ≤ d.majorantBase := by have := d.two_le_majorantBase; omega
  exact_mod_cast (show 1 ≤ 4 * (rank + 1) * d.majorantBase ^ 2 by
    have hp : 1 ≤ d.majorantBase ^ 2 := one_le_pow₀ hk
    nlinarith)

/-- `lem:Frest`, both displayed coefficients
are positive; the cap coefficient is unchanged from the one-value record.
-/
theorem realRemainderConstantsPos (d : LambertDigits.MultiValue.Model.MultiValueData a)
    {C : ℝ} (hC : 0 ≤ C) :
    0 < realRemainderLogConstant d C ∧ 0 < realRemainderCapConstant := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have h5 : 0 ≤ log (5 + C) := log_nonneg (by linarith)
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  have h3 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  have hp := realRepeatedPayloadLogNonneg d
  unfold realRemainderLogConstant realRemainderCapConstant
  constructor <;> positivity

/-- `lem:Frest`, every original large-record
cost fits in the fixed class-dependent multiple of `log nu`.
-/
theorem realLargeRecordLogBudget {Q D X : ℕ} {N nu C : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (hN : 0 ≤ N) (hD : 0 < D)
    (hC : 0 ≤ C) (hnu : 1 ≤ nu) (hlognu : 1 ≤ log nu)
    (hrepeated : realRepeatedMomentBound N Q D X ≤ 1) :
    realLargeRecordEntropyBudget d N Q D X (log (5 * nu + C) + 3 * log 2) ≤
      (realRemainderLogConstant d C * log 2) * log nu := by
  have hmu := realRepeatedMomentBoundPos hN hD Q X
  have hgeo := realGeometricEntropyLe hmu hrepeated
  have hp := realRepeatedPayloadLogNonneg d
  have hm := mul_le_mul_of_nonneg_right hrepeated hp
  have hnupos : 0 < nu := by linarith
  have h5 : 0 < 5 + C := by linarith
  have hlog : log (5 * nu + C) ≤ log nu + log (5 + C) := by
    have hb : 5 * nu + C ≤ nu * (5 + C) := by nlinarith
    have hh := log_le_log (by nlinarith : 0 < 5 * nu + C) hb
    rw [log_mul hnupos.ne' h5.ne'] at hh
    exact hh
  have hc : 0 ≤ log (5 + C) := log_nonneg (by linarith)
  have h2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hout : log (5 * nu + C) + 3 * log 2 ≤
      (1 + log (5 + C) + 3 * log 2) * log nu := by
    nlinarith [mul_nonneg (show 0 ≤ log (5 + C) + 3 * log 2 by positivity)
      (sub_nonneg.mpr hlognu)]
  have hpay : natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
      realRepeatedMomentBound N Q D X * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) ≤
      log 2 + 1 + log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
    norm_num at hgeo
    simpa only [one_mul] using add_le_add hgeo hm
  have hpayScaled : log 2 + 1 + log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) ≤
      (log 2 + 1 + log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ)) * log nu := by
    exact le_mul_of_one_le_right (by positivity) hlognu
  unfold realLargeRecordEntropyBudget
  apply (add_le_add (mul_le_mul_of_nonneg_left hout (Nat.cast_nonneg rank)) hpay).trans
  apply (add_le_add le_rfl hpayScaled).trans_eq
  unfold realRemainderLogConstant
  rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

/-- `lem:Frest` (the corresponding statement), the literal displayed
finite sum of all read-coordinate entropies, on the real signed source.
-/
theorem realMeanSignedReadEntropyBitsLe {Q D X : ℕ} {N nu C : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 2 ≤ D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (hC : 0 ≤ C) (hnu : 1 ≤ nu) (hlognu : 1 ≤ log nu)
    (hrepeated : realRepeatedMomentBound N Q D X ≤ 1)
    (hsmall : realSmallResidualMomentBound N Q X ≤ 2) (T : Finset ℤ)
    (hnt : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (hOutside : ∀ s : Fin Q, ∀ t ∈ T, ∀ b : Fin rank,
      (realAPSample N Q s hQ hN).H (fun n =>
        (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount b) ≤
          log (5 * nu + C) + 3 * log 2) :
    (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t) / log 2) / Q ≤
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
        (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t) / log 2) / Q =
      ((∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
        (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t)) / Q) / log 2 := by
    simp_rw [← sum_div]
    ring
  rw [hlhs]
  convert hbit using 1
  field_simp
  <;> ring

#print axioms realRepeatedPayloadLogNonneg
#print axioms realRemainderConstantsPos
#print axioms realLargeRecordLogBudget
#print axioms realMeanSignedReadEntropyBitsLe

end LambertDigits.Rates.Effective.MultiValueReal
