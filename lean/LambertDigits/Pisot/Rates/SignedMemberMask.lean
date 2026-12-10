import LambertDigits.Pisot.Rates.EffectiveSourceBounds
import LambertDigits.Rates.Effective.CoverageMass
import LambertDigits.Rates.Pisot.Arithmetic.ForwardCoefficients
import LambertDigits.Rates.Pisot.Arithmetic.Members

/-! Finite member-mask control on the actual signed arithmetic source. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence.Exponential.APMoments LambertDigits.Normality.Divergence.Exponential.PaperVariance
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Rates.Effective
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pisot.Rates
variable {a : ℕ}
/-- `thm:rate-pisot`: the mask constant is uniform over every actual bounded offset.
-/

theorem signed_membership_bad_at (d : MStarDataDiv a) (Y : ℕ)
    (hlambda : 4096 ≤ lambda d Y) (hnu : 198 ≤ nu d Y)
    (hsize : 3 * N d Y < (varianceCut d Y + 1) ^ 4)
    (hbd : varianceBoundary d Y ≤ 1)
    (hrep : (D d Y : ℝ) * repeatedBoundary d Y ≤ 1)
    (s t : ℕ) (ht : t ≤ N d Y) (L : ℕ) (hL : 0 < L)
    (hAP : 2 * Q d Y ≤ N d Y) :
    (apSample (N d Y) (Q d Y) s (Q_pos d Y) hAP).expectation (fun n =>
      if paperMembershipBad d (D d Y)
        (activePrimeWindow d.P₀ (w d Y) (z d Y)) (vbar d Y) L (n + t)
      then 1 else 0) ≤
        2 / (D d Y : ℝ) + (10 * nu d Y + 30) / (L : ℝ) ^ 2 := by
  have hs := sigma_le_five_nu_add_two_at d Y hlambda hnu
  have hr := LambertDigits.Rates.Effective.repeatedMoment_le_two_div_at d Y hrep
  have hX : ∀ n ∈ apClass (N d Y) (Q d Y) s, n + t ≤ 3 * N d Y := by
    intro n hn
    have hh := (mem_Ioc.mp ((mem_filter.mp hn).1)).2
    omega
  have hm := ap_membership_bad_le d (activePrimeWindow d.P₀ (w d Y) (z d Y))
    (Q_pos d Y) hAP (D_pos d Y) (Q_prime_support d Y) s t L hL
    (fun n hn => (hX n hn).trans_lt hsize) hX
  apply hm.trans
  apply add_le_add hr
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hc : ((variancePrimes d Y).card : ℝ) ≤ varianceCut d Y := by
    exact_mod_cast variancePrimes_card_le d Y
  have hvar : 24 * (Q d Y : ℝ) * ((variancePrimes d Y).card : ℝ) ^ 2 / N d Y ≤
      varianceBoundary d Y := by
    unfold varianceBoundary
    gcongr
  change 2 * sigma d Y +
    24 * (Q d Y : ℝ) * ((variancePrimes d Y).card : ℝ) ^ 2 / N d Y + 25 ≤ _
  linarith

/-- `thm:rate-pisot`: actual signed-record coefficients at every explicit scale.
-/
theorem signed_arithmetic_coefficients_of_mass (d : MStarDataDiv a) (padding : ℝ)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    coefficientIdentityAt (multiplicativeArithmeticData d padding theta pivot) Y := by
  let C := multiplicativeArithmeticData d padding theta pivot
  have har := signed_arithmetic_old_tests d padding Y hmass
  have hSY : ∀ p ∈ d.S₀, p ≤ multiplicativeD d padding Y := exceptional_primes_le_dilation d 2 Y har
  have hw := dilation_le_small_cutoff d 2 Y har
  have hN := two_modulus_le_sample d 2 Y har
  intro s hs n hn r j
  have hN' : 2 ≤ multiplicativeN d padding Y := by change 2 ≤ N d Y; have := Q_pos d Y; omega
  have hDw : C.D Y ≤ C.w Y := hw
  have hrQ : (r:ℕ) ∣ C.Q Y := by
    change (r:ℕ) ∣ frameworkModulus (multiplicativeD d padding Y)
    rw [framework_modulus_eq_dilation_crt_modulus]
    exact dvd_dilationCRTModulus (C.dilation_pos r) (mem_Ioc.mp r.property).2
  have hh := C.coeff_eq_count_mul_paperRest Y s n r j hSY hDw hrQ hn
  have hc := multiplicative_forward_coefficient_at_source d padding Y s n hN' hn r j
  change (d.coeff (ceilIndex (r:ℕ) n+(j:ℕ)):ℝ) =
    (a:ℝ)^C.counts Y n (C.site Y s r j) *
      multiplicativeForwardCoefficient d padding Y s ((multiplicativeProtocol d padding Y s).encode n) r j
  rw [hc]
  have hpr : C.primes Y = multiplicativePrimes d padding Y :=
    multiplicative_arithmetic_data_primes d padding theta pivot Y
  rw [hpr] at hh
  exact hh

/-- `thm:rate-pisot`: the coupled signed-source mask has literal constant 30.
-/
theorem signed_member_loss_of_mass (d : MStarDataDiv a) {padding : ℝ} (hp : 0 ≤ padding)
    (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) {K : ℝ} (hK : 0 < K)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    let C := multiplicativeArithmeticData d padding theta pivot
    ∀ s ∈ range (C.Q Y), ∀ r:C.Dilation Y, ∀ j:↥(Ioc 0 (C.J Y)),
      RoughAt (C.D Y) (ceilIndex (r:ℕ) s+(j:ℕ)) →
      weightedEventMass (C.coupling Y s)
        {z | ¬C.PaperMember Y s (C.remainder Y s z.1) (vbar d Y) (L0 d K Y) r j} ≤
          memberOutBound d 30 K Y := by
  dsimp only
  let C := multiplicativeArithmeticData d padding theta pivot
  have h : HasOptimizedSignedParameters C padding :=
    multiplicative_arithmetic_data_parameter d padding theta pivot
  have har := signed_arithmetic_old_tests d padding Y hmass
  have hAP := two_modulus_le_sample d 2 Y har
  have hSY := exceptional_primes_le_dilation d 2 Y har
  have hDw := dilation_le_small_cutoff d 2 Y har
  have hn := nu_ge_198 d 2 Y har
  have hL : 0 < L0 d K Y := by
    apply Nat.ceil_pos.mpr
    exact mul_pos (mul_pos hK (rpow_pos_of_pos (activeNu_pos d (Y:ℝ)) _)) (log_pos (by linarith))
  have hcoeff := signed_arithmetic_coefficients_of_mass d padding theta pivot Y hmass
  intro s hs r j hR
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN : 2*C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, LambertDigits.Rates.Pisot.Arithmetic.scale_eq_optimized C h] using hAP
  have hDw' : C.D Y ≤ C.w Y := by simpa only [h.D_eq, h.w_eq] using hDw
  have hS : ∀ p ∈ d.S₀, p ≤ C.D Y := by simpa only [h.D_eq] using hSY
  apply (LambertDigits.Rates.Pisot.Arithmetic.coupling_member_loss_le C h Y s hQ hN hS hDw'
    (vbar d Y) (L0 d K Y) r j hR (fun n hn => hcoeff s hs n hn r j)).trans
  have ht : (C.site Y s r j:ℕ) ≤ N d Y := by
    have hh := (C.site Y s r j).isLt
    change (C.site Y s r j:ℕ) < C.D Y*(C.J Y+1)+1 at hh
    apply (Nat.le_of_lt_succ hh).trans
    rw [h.D_eq, h.J_eq]
    change D d Y*(multiplicativeLPrime d padding Y+1) ≤ D d Y*Y
    apply Nat.mul_le_mul_left
    have hc := signed_cut_lengths_of_mass d hp Y hmass
    dsimp only [multiplicativeLPrime]
    omega
  have hbad := signed_membership_bad_at d Y (mass_ge_4096 d 2 Y har) hn
    (variance_cut_size d 2 Y har) (variance_boundary_le_one d 2 Y har)
    (repeated_boundary_le_one d 2 Y har) s (C.site Y s r j:ℕ) ht (L0 d K Y) hL hAP
  simpa only [LambertDigits.Rates.Pisot.Arithmetic.scale_eq_optimized C h, h.Q_eq, h.D_eq,
    LambertDigits.Rates.Pisot.Arithmetic.primes_eq_optimized C h, primes, memberOutBound] using hbad

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.signed_membership_bad_at
#print axioms LambertDigits.Pisot.Rates.signed_arithmetic_coefficients_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_member_loss_of_mass
