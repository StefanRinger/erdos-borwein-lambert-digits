import LambertDigits.Rates.Pisot.Arithmetic.ArithmeticData
import LambertDigits.Normality.Divergence.Exponential.MembershipBound

noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
set_option backward.isDefEq.respectTransparency false
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential
open scoped Classical BigOperators Topology

namespace LambertDigits.Rates.Pisot.Arithmetic

/-- Exact reconstruction of the genuine forward coefficients from the signed record. -/
theorem multiplicative_protocol_decode_forward {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y s n : ℕ) (hN : 2 ≤ multiplicativeN d padding Y)
    (hn : n ∈ apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s)
    (r : multiplicativeDilation d padding Y) (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) :
    (((multiplicativeProtocol d padding Y s).decode
      ((multiplicativeProtocol d padding Y s).encode n)
        (multiplicativeForwardIndex d padding Y (multiplicativeSite d padding Y s r j))).expand
          (frameworkModulus (multiplicativeD d padding Y))
          (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD d padding Y))
            ((multiplicativeSite d padding Y s r j).val : ℤ)) 0) =
      paperRestRecord d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
        (n + (multiplicativeSite d padding Y s r j).val) := by
  rw [(multiplicativeProtocol d padding Y s).decode_encode hn]
  change (signedPaperRemainderField d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
    (frameworkModulus (multiplicativeD d padding Y)) (multiplicativeShifts d padding Y) s n
      (multiplicativeForwardIndex d padding Y (multiplicativeSite d padding Y s r j))).expand _ _ _ = _
  simp only [signedPaperRemainderField, multiplicativeForwardIndex,
    if_pos (multiplicative_site_mem_signed_read_mask d padding Y s r j)]
  have hnt : 2 ≤ (n : ℤ) + ((multiplicativeSite d padding Y s r j).val : ℤ) := by
    have hnN := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have ht := Int.natCast_nonneg (multiplicativeSite d padding Y s r j).val
    omega
  have hh := signed_paper_remainder_expand (D := multiplicativeD d padding Y) d (multiplicativePrimes d padding Y)
    (framework_modulus_pos _) hn ((multiplicativeSite d padding Y s r j).val : ℤ) hnt
  simpa only [signedArithmeticValue, ← Nat.cast_add, Int.toNat_natCast] using hh

/-- Exact reconstruction of the genuine forward coefficients from the signed record. -/
theorem multiplicative_forward_coefficient_at_source {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y s n : ℕ) (hN : 2 ≤ multiplicativeN d padding Y)
    (hn : n ∈ apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s)
    (r : multiplicativeDilation d padding Y) (j : ↥(Ioc 0 (multiplicativeLPrime d padding Y))) :
    multiplicativeForwardCoefficient d padding Y s
      ((multiplicativeProtocol d padding Y s).encode n) r j =
      (paperRestRecord d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
        (n + (multiplicativeSite d padding Y s r j).val)).value d r := by
  dsimp only [multiplicativeForwardCoefficient]
  rw [multiplicative_protocol_decode_forward d padding Y s n hN hn r j]

/-- Exact reconstruction of the genuine forward coefficients from the signed record. -/
theorem multiplicative_arithmetic_data_coefficients {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) :
    (multiplicativeArithmeticData d padding theta pivot).CoefficientIdentity := by
  let C := multiplicativeArithmeticData d padding theta pivot
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD d padding Y := by
    filter_upwards [(LambertDigits.Rates.Arithmetic.D_tendsto d).eventually_ge_atTop (d.S₀.sup id)] with Y hD
    intro p hp
    exact (le_sup hp).trans hD
  filter_upwards [hS, LambertDigits.Rates.Arithmetic.D_le_w_eventually d,
    (LambertDigits.Rates.Arithmetic.N_tendsto d).eventually_ge_atTop 2] with Y hSY hw hN
  intro s hs n hn r j
  have hN' : 2 ≤ multiplicativeN d padding Y := by exact_mod_cast hN
  have hDw : C.D Y ≤ C.w Y := hw
  have hrQ : (r : ℕ) ∣ C.Q Y := by
    change (r : ℕ) ∣ frameworkModulus (multiplicativeD d padding Y)
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact dvd_dilationCRTModulus (C.dilation_pos r) (mem_Ioc.mp r.property).2
  have hh := C.coeff_eq_count_mul_paperRest Y s n r j hSY hDw hrQ hn
  have hc := multiplicative_forward_coefficient_at_source d padding Y s n hN' hn r j
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
      multiplicativeForwardCoefficient d padding Y s
        ((multiplicativeProtocol d padding Y s).encode n) r j
  rw [hc]
  have hpr : C.primes Y = multiplicativePrimes d padding Y :=
    multiplicative_arithmetic_data_primes d padding theta pivot Y
  rw [hpr] at hh
  exact hh

#print axioms multiplicative_arithmetic_data_coefficients

end LambertDigits.Rates.Pisot.Arithmetic
