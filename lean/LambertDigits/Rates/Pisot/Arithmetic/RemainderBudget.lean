import LambertDigits.Rates.Pisot.Arithmetic.RemainderSource
import LambertDigits.Rates.Pisot.Arithmetic.ModelBounds
import LambertDigits.Rates.ArithmeticRemainderExplicitMoments
import LambertDigits.Rates.ArithmeticIndexBounds

/-! (Q2), actual signed Pisot remainder entropy in bits. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical BigOperators Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

/-- The actual averaged entropy of the complete signed remainder on its coupled source. -/
def multiplicativeMeanRemainderEntropy (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD d padding Y)),
    discreteEntropyBit (multiplicativeMassNat d padding Y s) (multiplicativeWNat d padding Y s)) /
      (frameworkModulus (multiplicativeD d padding Y) : ℝ)

/-- The sharp signed read-window capacity uses the same factor four as Q2. -/
theorem multiplicative_window_card_le_four_at (Y : ℕ)
    (hL : 2*multiplicativeH d padding Y+3≤multiplicativeEll d padding Y) :
    ((multiplicativeShifts d padding Y).card:ℝ)≤
      4*((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y := by
  have hd : (1:ℝ)≤multiplicativeD d padding Y := by
    exact_mod_cast LambertDigits.Rates.Arithmetic.D_pos d Y
  have hl : (2:ℝ)*(multiplicativeH d padding Y:ℝ)+3≤multiplicativeEll d padding Y := by exact_mod_cast hL
  have hm : multiplicativeD d padding Y≤2*(dilations (multiplicativeD d padding Y)).card := by
    rw [dilations,Nat.card_Ioc]; omega
  have hm' : (multiplicativeD d padding Y:ℝ)≤2*((dilations (multiplicativeD d padding Y)).card:ℝ) := by exact_mod_cast hm
  have hlen : (multiplicativeEll d padding Y:ℝ)+2*multiplicativeH d padding Y+2≤2*multiplicativeEll d padding Y-1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlen (show (0:ℝ)≤multiplicativeD d padding Y by positivity)
  have hmass := mul_le_mul_of_nonneg_right hm' (show (0:ℝ)≤multiplicativeEll d padding Y by positivity)
  rw [multiplicative_shifts_card]
  push_cast
  nlinarith

theorem eventually_multiplicative_padding_le_word (hpadding : 0≤padding) :
    ∀ᶠ Y in atTop, 2*multiplicativeH d padding Y+3≤multiplicativeEll d padding Y := by
  filter_upwards [(padding_div_wordLength_tendsto_zero d padding hpadding).eventually_le_const
      (by norm_num : (0:ℝ)<1/4),
    d.wordLengthNat_tendsto.eventually_ge_atTop 6] with Y hh hl
  have hl' : (6:ℝ)≤multiplicativeEll d padding Y := by exact_mod_cast hl
  have hh' := (div_le_iff₀ (by linarith : (0:ℝ)<multiplicativeEll d padding Y)).mp hh
  have hf : (2:ℝ)*(multiplicativeH d padding Y:ℝ)+3≤multiplicativeEll d padding Y := by linarith
  exact_mod_cast hf

/-- Finite Q2 for the genuine signed source, with the explicit constant 104. -/
theorem multiplicative_remainder_bits_budget_at (Y : ℕ)
    (hK : ∀ s, Nonempty (multiplicativeCoupling d padding Y s))
    (hlambda : 4096≤LambertDigits.Rates.Arithmetic.lambda d Y)
    (hD : 72≤LambertDigits.Rates.Arithmetic.D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(LambertDigits.Rates.Arithmetic.D d Y:ℝ))
    (hb : (LambertDigits.Rates.Arithmetic.D d Y:ℝ)*LambertDigits.Rates.Arithmetic.repeatedBoundary d Y≤1)
    (hAP : 2*LambertDigits.Rates.Arithmetic.Q d Y≤LambertDigits.Rates.Arithmetic.N d Y)
    (hS : ∀ p∈d.S₀,p≤LambertDigits.Rates.Arithmetic.D d Y)
    (hL : 2*multiplicativeH d padding Y+3≤multiplicativeEll d padding Y)
    (hnt : ∀ s∈range (frameworkModulus (multiplicativeD d padding Y)),
      ∀ t∈multiplicativeShifts d padding Y,
      ∀ n∈apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s,
        2≤(n:ℤ)+t ∧ signedArithmeticValue n t≤3*multiplicativeN d padding Y) :
    0≤multiplicativeMeanRemainderEntropy d padding Y ∧
    multiplicativeMeanRemainderEntropy d padding Y /
      (((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y)≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (LambertDigits.Rates.Arithmetic.D d Y)*
          (log (5*LambertDigits.Rates.Arithmetic.nu d Y+104)/log 2+4)+
        20*((smallPrimeWindow (LambertDigits.Rates.Arithmetic.D d Y)).card:ℝ)/(LambertDigits.Rates.Arithmetic.D d Y:ℝ) := by
  have hQ : 0<frameworkModulus (multiplicativeD d padding Y) := framework_modulus_pos _
  have hN : 2*frameworkModulus (multiplicativeD d padding Y)≤multiplicativeN d padding Y := by
    simpa only [modulus_eq_active] using hAP
  let H (s:ℕ) := (apSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s hQ hN).H
    (signedPaperRemainderField d (multiplicativeD d padding Y) (multiplicativePrimes d padding Y)
      (frameworkModulus (multiplicativeD d padding Y)) (multiplicativeShifts d padding Y) s)
  have heq : multiplicativeMeanRemainderEntropy d padding Y=
      ((∑ s∈range (frameworkModulus (multiplicativeD d padding Y)),H s)/
        (frameworkModulus (multiplicativeD d padding Y):ℝ))/log 2 := by
    unfold multiplicativeMeanRemainderEntropy
    simp_rw [multiplicative_w_nat_entropy_eq d padding Y _ (hK _) hN]
    change ((∑ s:Fin (frameworkModulus (multiplicativeD d padding Y)),H s.val/log 2)/
      (frameworkModulus (multiplicativeD d padding Y):ℝ))=_
    rw [←sum_div,Fin.sum_univ_eq_sum_range H]
    ring
  have hmod : ∀ p∈(frameworkModulus (multiplicativeD d padding Y)).factorization.support,
      p≤multiplicativeD d padding Y := by
    simpa only [modulus_eq_active] using LambertDigits.Rates.Arithmetic.Q_prime_support d Y
  have hread : ∀ r∈Ioc (multiplicativeD d padding Y/2) (multiplicativeD d padding Y),
      r∣frameworkModulus (multiplicativeD d padding Y) := by
    intro r hr
    rw [modulus_eq_active]
    exact LambertDigits.Rates.Arithmetic.dilation_dvd_Q d Y hr
  have hcut : ∀ p∈smallPrimeWindow (multiplicativeD d padding Y),
      multiplicativeD d padding Y≤p^(frameworkModulus (multiplicativeD d padding Y)).factorization p := by
    intro p hp
    rw [modulus_eq_active]
    exact (LambertDigits.Rates.Arithmetic.Q_prime_power d Y hp).le
  have hf := mean_signed_paper_remainder_field_entropy_le d hQ hN
    (LambertDigits.Rates.Arithmetic.D_pos d Y) hmod hS hread hcut (multiplicativeShifts d padding Y)
    (LambertDigits.Rates.Arithmetic.w d Y) (LambertDigits.Rates.Arithmetic.z d Y)
    (fun s hs t ht n hn => (hnt s hs t ht n hn).1)
    (fun s hs t ht n hn => (hnt s hs t ht n hn).2)
  let rho := LambertDigits.Arithmetic.Model.divisorDensity (LambertDigits.Rates.Arithmetic.D d Y)
  let piRatio := ((smallPrimeWindow (LambertDigits.Rates.Arithmetic.D d Y)).card:ℝ)/(LambertDigits.Rates.Arithmetic.D d Y:ℝ)
  let V := largeRecordEntropyBudget d (LambertDigits.Rates.Arithmetic.N d Y) (LambertDigits.Rates.Arithmetic.Q d Y)
    (LambertDigits.Rates.Arithmetic.D d Y) (3*LambertDigits.Rates.Arithmetic.N d Y) (LambertDigits.Rates.Arithmetic.w d Y) (LambertDigits.Rates.Arithmetic.z d Y)
  let E := natMeanEntropyBound (smallResidualMomentBound (LambertDigits.Rates.Arithmetic.N d Y)
    (LambertDigits.Rates.Arithmetic.Q d Y) (3*LambertDigits.Rates.Arithmetic.N d Y))
  let ellV := log (5*LambertDigits.Rates.Arithmetic.nu d Y+104)
  have hf' : (∑ s∈range (frameworkModulus (multiplicativeD d padding Y)),H s)/
      (frameworkModulus (multiplicativeD d padding Y):ℝ)≤
      ((multiplicativeShifts d padding Y).card:ℝ)*(rho*V+piRatio*E) := by
    simpa only [H,rho,V,E,piRatio,multiplicativePrimes,LambertDigits.Rates.Arithmetic.primes,
      modulus_eq_active,multiplicativeN,multiplicativeD,LambertDigits.Rates.Arithmetic.Q,
      framework_modulus_eq_dilation_crt_modulus,
      LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.octaveDensity_eq_divisorDensity] using hf
  have hr0 : 0≤rho := LambertDigits.Arithmetic.Model.divisor_density_nonneg _
  have hp0 : 0≤piRatio := by unfold piRatio; positivity
  have hn : 1≤LambertDigits.Rates.Arithmetic.N d Y := by have := LambertDigits.Rates.Arithmetic.Q_pos d Y; omega
  have hv : V≤ellV+2 := LambertDigits.Rates.Arithmetic.largeRecordEntropy_le_explicit_at d Y hlambda hD hDlog hb
  have he : E≤3 := LambertDigits.Rates.Arithmetic.smallResidualEntropy_le_three_at d Y hn hb
  have hterms := add_le_add (mul_le_mul_of_nonneg_left hv hr0) (mul_le_mul_of_nonneg_left he hp0)
  have hnu : 0≤LambertDigits.Rates.Arithmetic.nu d Y := log_nonneg (by linarith : 1≤LambertDigits.Rates.Arithmetic.lambda d Y)
  have hlog0 : 0≤ellV := log_nonneg (by linarith)
  have htarget0 : 0≤rho*(ellV+2)+piRatio*3 := by positivity
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hM : (0:ℝ)<(dilations (multiplicativeD d padding Y)).card :=
    Nat.cast_pos.mpr (dilations_card_pos (LambertDigits.Rates.Arithmetic.D_pos d Y))
  have hEll : (0:ℝ)<multiplicativeEll d padding Y := by exact_mod_cast (show 0<multiplicativeEll d padding Y by omega)
  have hcap := multiplicative_window_card_le_four_at d padding Y hL
  constructor
  · rw [heq]
    exact div_nonneg (div_nonneg (sum_nonneg (fun s _ => Sample.H_nonneg _ _))
      (Nat.cast_nonneg _)) hlog2.le
  · have hh := hf'.trans (mul_le_mul_of_nonneg_left hterms (Nat.cast_nonneg _))
    have hm := hh.trans (mul_le_mul_of_nonneg_right hcap htarget0)
    have hn' := div_le_div_of_nonneg_right hm hlog2.le
    rw [←heq] at hn'
    have hfinal := div_le_div_of_nonneg_right hn' (mul_pos hM hEll).le
    have heq' : (4*((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y*
        (rho*(ellV+2)+piRatio*3)/log 2)/
        (((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y)=
        (4/log 2)*(rho*(ellV+2)+piRatio*3) := by field_simp <;> ring
    rw [heq'] at hfinal
    apply hfinal.trans
    have hfour : 8/log (2:ℝ)≤16 := (div_le_iff₀ hlog2).mpr (by linarith [LambertDigits.Rates.erdos_log_two_lower])
    have htwenty : 12/log (2:ℝ)≤20 := (div_le_iff₀ hlog2).mpr (by linarith [LambertDigits.Rates.erdos_log_two_lower])
    have hr := mul_le_mul_of_nonneg_left hfour hr0
    have hp := mul_le_mul_of_nonneg_left htwenty hp0
    have halgebra : (4/log 2)*(rho*(ellV+2)+piRatio*3)≤4*rho*(ellV/log 2+4)+20*piRatio := by
      ring_nf at hr hp ⊢
      linarith only [hr,hp]
    convert halgebra using 1 <;> dsimp only [rho,ellV,piRatio] <;> ring

end LambertDigits.Rates.Pisot.Arithmetic
