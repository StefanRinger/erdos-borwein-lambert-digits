import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticData

/-! # Reconstruction of the true forward coefficients from the signed record -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

theorem multiplicative_protocol_decode_forward {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y s n : ℕ) (hN : 2 ≤ multiplicativeN Y)
    (hn : n ∈ apClass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s)
    (r : multiplicativeDilation Y) (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) :
    (((multiplicativeProtocol d eta c Y s).decode
      ((multiplicativeProtocol d eta c Y s).encode n)
        (multiplicativeForwardIndex eta c Y (multiplicativeSite eta c Y s r j))).expand
          (frameworkModulus (multiplicativeD Y))
          (s + signedRemainderRepresentative (frameworkModulus (multiplicativeD Y))
            ((multiplicativeSite eta c Y s r j).val : ℤ)) 0) =
      paperRestRecord d (multiplicativeD Y) (multiplicativePrimes d Y)
        (n + (multiplicativeSite eta c Y s r j).val) := by
  rw [(multiplicativeProtocol d eta c Y s).decode_encode hn]
  change (signedPaperRemainderField d (multiplicativeD Y) (multiplicativePrimes d Y)
    (frameworkModulus (multiplicativeD Y)) (multiplicativeShifts eta c Y) s n
      (multiplicativeForwardIndex eta c Y (multiplicativeSite eta c Y s r j))).expand _ _ _ = _
  simp only [signedPaperRemainderField, multiplicativeForwardIndex,
    if_pos (multiplicative_site_mem_signed_read_mask eta c Y s r j)]
  have hnt : 2 ≤ (n : ℤ) + ((multiplicativeSite eta c Y s r j).val : ℤ) := by
    have hnN := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have ht := Int.natCast_nonneg (multiplicativeSite eta c Y s r j).val
    omega
  have hh := signed_paper_remainder_expand (D := multiplicativeD Y) d (multiplicativePrimes d Y)
    (framework_modulus_pos _) hn ((multiplicativeSite eta c Y s r j).val : ℤ) hnt
  simpa only [signedArithmeticValue, ← Nat.cast_add, Int.toNat_natCast] using hh

theorem multiplicative_forward_coefficient_at_source {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y s n : ℕ) (hN : 2 ≤ multiplicativeN Y)
    (hn : n ∈ apClass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s)
    (r : multiplicativeDilation Y) (j : ↥(Ioc 0 (multiplicativeLPrime eta c Y))) :
    multiplicativeForwardCoefficient d eta c Y s
      ((multiplicativeProtocol d eta c Y s).encode n) r j =
      (paperRestRecord d (multiplicativeD Y) (multiplicativePrimes d Y)
        (n + (multiplicativeSite eta c Y s r j).val)).value d r := by
  dsimp only [multiplicativeForwardCoefficient]
  rw [multiplicative_protocol_decode_forward d eta c Y s n hN hn r j]

theorem multiplicative_arithmetic_data_coefficients {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d eta c) :
    (multiplicativeArithmeticData d eta c theta pivot).coefficientsIdentity := by
  let C := multiplicativeArithmeticData d eta c theta pivot
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD Y := by
    filter_upwards [multiplicative_d_tendsto.eventually_ge_atTop (d.S₀.sup id)] with Y hD
    intro p hp
    exact (le_sup hp).trans hD
  filter_upwards [hS, ExponentialParameters.D_le_w_eventually,
    multiplicative_n_tendsto.eventually_ge_atTop 2] with Y hSY hw hN
  intro s hs n hn r j
  have hN' : 2 ≤ multiplicativeN Y := by exact_mod_cast hN
  have hDw : C.D Y ≤ C.w Y := hw
  have hrQ : (r : ℕ) ∣ C.Q Y := by
    change (r : ℕ) ∣ frameworkModulus (multiplicativeD Y)
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact dvd_dilationCRTModulus (C.dilation_pos r) (mem_Ioc.mp r.property).2
  have hh := C.coeff_eq_count_mul_paperRest Y s n r j hSY hDw hrQ hn
  have hc := multiplicative_forward_coefficient_at_source d eta c Y s n hN' hn r j
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
      multiplicativeForwardCoefficient d eta c Y s
        ((multiplicativeProtocol d eta c Y s).encode n) r j
  rw [hc]
  have hpr : C.primes Y = multiplicativePrimes d Y :=
    multiplicative_arithmetic_data_primes d eta c theta pivot Y
  rw [hpr] at hh
  exact hh

#print axioms multiplicative_arithmetic_data_coefficients

end LambertDigits.Pisot.Transfer
