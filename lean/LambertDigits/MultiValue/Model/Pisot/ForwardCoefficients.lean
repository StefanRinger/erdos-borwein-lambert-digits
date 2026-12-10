import LambertDigits.MultiValue.Model.Pisot.ArithmeticData
import LambertDigits.MultiValue.Model.Exponential.MembershipBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Pisot (framework_modulus_eq_dilation_crt_modulus)
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot

/-- Exact reconstruction of the genuine forward coefficients from the signed record.
-/
theorem multiplicative_protocol_decode_forward {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y s n : ℕ) (hN : 2 ≤ multiplicativeN d Y)
    (hn : n ∈ apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s)
    (r : multiplicativeDilation d Y) (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) :
    (((multiplicativeProtocol d Y s).decode
      ((multiplicativeProtocol d Y s).encode n)
        (multiplicativeForwardIndex d Y (multiplicativeSite d Y s r j))).expand
          (frameworkModulus (multiplicativeD d Y))
          (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d Y))
            ((multiplicativeSite d Y s r j).val : ℤ)) 0) =
      paperRestRecord d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
        (n + (multiplicativeSite d Y s r j).val) := by
  rw [(multiplicativeProtocol d Y s).decode_encode hn]
  change (signedPaperRemainderField d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
    (frameworkModulus (multiplicativeD d Y)) (multiplicativeShifts d Y) s n
      (multiplicativeForwardIndex d Y (multiplicativeSite d Y s r j))).expand _ _ _ = _
  simp only [signedPaperRemainderField, multiplicativeForwardIndex,
    if_pos (multiplicative_site_mem_signed_read_mask d Y s r j)]
  have hnt : 2 ≤ (n : ℤ) + ((multiplicativeSite d Y s r j).val : ℤ) := by
    have hnN := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have ht := Int.natCast_nonneg (multiplicativeSite d Y s r j).val
    omega
  have hh := signed_paper_remainder_expand (D := multiplicativeD d Y) d (multiplicativeClassPrimes d Y)
    (framework_modulus_pos _) hn ((multiplicativeSite d Y s r j).val : ℤ) hnt
  simpa only [signedArithmeticValue, ← Nat.cast_add, Int.toNat_natCast] using hh

/-- Exact reconstruction of the genuine forward coefficients from the signed record.
-/
theorem multiplicative_forward_coefficient_at_source {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y s n : ℕ) (hN : 2 ≤ multiplicativeN d Y)
    (hn : n ∈ apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s)
    (r : multiplicativeDilation d Y) (j : ↥(Ioc 0 (multiplicativeLPrime d Y))) :
    multiplicativeForwardCoefficient d Y s
      ((multiplicativeProtocol d Y s).encode n) r j =
      (paperRestRecord d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
        (n + (multiplicativeSite d Y s r j).val)).value d r := by
  dsimp only [multiplicativeForwardCoefficient]
  rw [multiplicative_protocol_decode_forward d Y s n hN hn r j]

/-- Exact reconstruction of the genuine forward coefficients from the signed record.
-/
theorem multiplicative_arithmetic_data_coefficients {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d) :
    (multiplicativeArithmeticData d theta pivot).CoefficientIdentity := by
  let C := multiplicativeArithmeticData d theta pivot
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD d Y := by
    filter_upwards [(LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_tendsto d.majorantModel).eventually_ge_atTop (d.S₀.sup id)] with Y hD
    intro p hp
    exact (le_sup hp).trans hD
  filter_upwards [hS, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_le_w_eventually d.majorantModel,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.N_tendsto d.majorantModel).eventually_ge_atTop 2] with Y hSY hw hN
  intro s hs n hn r j
  have hN' : 2 ≤ multiplicativeN d Y := by exact_mod_cast hN
  have hDw : C.D Y ≤ C.w Y := hw
  have hrQ : (r : ℕ) ∣ C.Q Y := by
    change (r : ℕ) ∣ frameworkModulus (multiplicativeD d Y)
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact dvd_dilationCRTModulus (C.dilation_pos r) (mem_Ioc.mp r.property).2
  have hh := C.coeff_eq_count_mul_paperRest Y s n r j hSY hDw hrQ hn
  have hc := multiplicative_forward_coefficient_at_source d Y s n hN' hn r j
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (∏ b : Fin rank, (a b : ℝ) ^ C.counts Y n (C.site Y s r j, b)) *
      multiplicativeForwardCoefficient d Y s
        ((multiplicativeProtocol d Y s).encode n) r j
  rw [hc]
  have hpr : C.primes Y = multiplicativeClassPrimes d Y :=
    funext (multiplicative_arithmetic_data_primes d theta pivot Y)
  rw [hpr] at hh
  exact hh

#print axioms multiplicative_arithmetic_data_coefficients

end LambertDigits.MultiValue.Model.Pisot
