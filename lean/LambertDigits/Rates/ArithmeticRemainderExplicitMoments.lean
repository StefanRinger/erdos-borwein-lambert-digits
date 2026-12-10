import LambertDigits.Rates.ArithmeticMertensExplicit
import LambertDigits.Rates.ArithmeticRemainderMoments
import LambertDigits.Rates.BinaryEntropyBound

/-! Explicit finite bounds for every genuine common-remainder first moment. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section

/-- A numerical geometric-entropy modulus, with no asymptotic threshold. -/
theorem natMeanEntropyBound_le_two_sqrt {mu : ℝ} (hmu : 0≤mu) (hmu1 : mu≤1) :
    natMeanEntropyBound mu≤2*sqrt mu := by
  have hs := sqrt_nonneg mu
  have he : negMulLog mu=2*sqrt mu*negMulLog (sqrt mu) := by
    nth_rw 1 [←sq_sqrt hmu]
    simp only [negMulLog_def,log_pow]
    ring
  have hn := mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self hs)
    (show 0≤2*sqrt mu by positivity)
  rw [←he] at hn
  have hl := log_le_sub_one_of_pos (show 0<mu+1 by linarith)
  have hlm := mul_le_mul_of_nonneg_left hl (show 0≤mu+1 by linarith)
  unfold natMeanEntropyBound
  simp only [negMulLog_def] at hn
  nlinarith [sq_sqrt hmu,mul_nonneg hmu (sub_nonneg.mpr hmu1)]

variable {a : ℕ} (d : MStarDataDiv a)

theorem repeatedBoundary_le_one_at (Y : ℕ)
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) : repeatedBoundary d Y≤1 := by
  have hD : (1:ℝ)≤D d Y := by exact_mod_cast D_pos d Y
  have hpos : 0≤repeatedBoundary d Y := by unfold repeatedBoundary; positivity
  nlinarith

theorem repeatedMoment_le_two_div_at (Y : ℕ)
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3*N d Y)≤2/(D d Y:ℝ) := by
  have hd : (0:ℝ)<D d Y := by exact_mod_cast D_pos d Y
  have hb' : repeatedBoundary d Y≤1/(D d Y:ℝ) :=
    (le_div_iff₀ hd).mpr (by nlinarith only [hb])
  change 1/(D d Y:ℝ)+repeatedBoundary d Y≤_
  calc
    _ ≤ 1/(D d Y:ℝ)+1/(D d Y:ℝ) := add_le_add le_rfl hb'
    _ = _ := by ring

/-- The actual repeated-prime record contributes at most one nat under
fully displayed finite scale conditions. -/
theorem repeatedRecordEntropy_le_one_at (Y : ℕ)
    (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    natMeanEntropyBound (repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3*N d Y))+
      repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3*N d Y)*
        log (8*d.majorantBase^2:ℕ)≤1 := by
  let mu := repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3*N d Y)
  have hmu : 0≤mu := by unfold mu repeatedMomentBound; positivity
  have hDpos : (0:ℝ)<D d Y := by exact_mod_cast D_pos d Y
  have hDr : (72:ℝ)≤D d Y := by exact_mod_cast hD
  have hmuD : mu≤2/(D d Y:ℝ) := repeatedMoment_le_two_div_at d Y hb
  have hmu16 : mu≤1/16 := hmuD.trans ((div_le_iff₀ hDpos).mpr (by linarith))
  have hsqrt := sqrt_le_sqrt hmu16
  have hsix : sqrt (1/16:ℝ)=1/4 := by
    rw [show (1/16:ℝ)=(1/4:ℝ)^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ)≤1/4)]
  rw [hsix] at hsqrt
  have hentropy := natMeanEntropyBound_le_two_sqrt hmu (by linarith)
  have hK : 1≤8*d.majorantBase^2 := by
    have hk := d.two_le_majorantBase
    nlinarith [one_le_pow₀ (by omega : 1≤d.majorantBase) (n:=2)]
  have hlog : 0≤log (8*d.majorantBase^2:ℕ) := log_nonneg (by exact_mod_cast hK)
  have hmul := mul_le_mul_of_nonneg_right hmuD hlog
  have hlogterm : (2/(D d Y:ℝ))*log (8*d.majorantBase^2:ℕ)≤1/2 := by
    calc
      _ = 2*log (8*d.majorantBase^2:ℕ)/(D d Y:ℝ) := by ring
      _ ≤ 1/2 := (div_le_iff₀ hDpos).mpr (by linarith)
  linarith

theorem smallResidualMoment_le_two_at (Y : ℕ) (hN : 1≤N d Y)
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y)≤2 := by
  have hb := repeatedBoundary_le_one_at d Y hb
  have hs : (1:ℝ)≤Nat.sqrt (3*N d Y) := by
    exact_mod_cast (show 1≤Nat.sqrt (3*N d Y) by apply Nat.le_sqrt.mpr; omega)
  have hnum := mul_le_mul_of_nonneg_right hs
    (show 0≤4*(Q d Y:ℝ)*(Nat.log 2 (3*N d Y):ℝ) by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (N d Y): (0:ℝ)≤N d Y)
  unfold smallResidualMomentBound
  unfold repeatedBoundary at hb
  ring_nf at hdiv hb ⊢
  linarith

theorem outsideMoment_le_explicit_at (Y : ℕ) (hlambda : 4096≤lambda d Y)
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    outsideMomentBound (D d Y) (w d Y) (z d Y) (N d Y) (Q d Y) (3*N d Y)+1≤
      5*nu d Y+104 := by
  obtain ⟨hY,_⟩ := lambda_large_scale d Y hlambda
  have hn : 1≤N d Y := (by omega : 1≤Y).trans (Y_le_N d Y)
  have hlo := lower_prime_window_le_of_mass d Y hlambda
  have hhi := full_upper_window_le_of_mass d Y hlambda
  have hb := repeatedBoundary_le_one_at d Y hb
  have hl : (1:ℝ)≤Nat.log 2 (3*N d Y) := by
    exact_mod_cast Nat.log_pos (by decide : 1<2) (by omega : 2≤3*N d Y)
  have hsmall : 4*(Q d Y:ℝ)*(Nat.sqrt (3*N d Y):ℝ)/N d Y≤repeatedBoundary d Y := by
    unfold repeatedBoundary
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0≤4*(Q d Y:ℝ)*(Nat.sqrt (3*N d Y):ℝ) by positivity)
    simpa only [mul_one] using hh
  have hupper := OutsideWindow.primeReciprocalSum_floor_le_primeWindow (z d Y) (3*N d Y)
  unfold outsideMomentBound
  linarith

/-- The actual large-record entropy with the fixed additive constant 104. -/
theorem largeRecordEntropy_le_explicit_at (Y : ℕ) (hlambda : 4096≤lambda d Y)
    (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y)≤
      log (5*nu d Y+104)+2 := by
  have ho := outsideMoment_le_explicit_at d Y hlambda hb
  have he := repeatedRecordEntropy_le_one_at d Y hD hDlog hb
  have hp := outsideMomentBound_pos (D d Y) (w d Y) (z d Y) (N d Y) (Q d Y) (3*N d Y)
  have hh := log_le_log (by linarith : 0<outsideMomentBound (D d Y) (w d Y) (z d Y)
    (N d Y) (Q d Y) (3*N d Y)+1) ho
  unfold largeRecordEntropyBudget
  linarith

theorem smallResidualEntropy_le_three_at (Y : ℕ) (hN : 1≤N d Y)
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    natMeanEntropyBound (smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y))≤3 := by
  have hy := smallResidualMoment_le_two_at d Y hN hb
  have hp := smallResidualMomentBound_pos (N d Y) (Q d Y) (3*N d Y)
  have h := natMeanEntropyBound_le_log_add_one hp
  have hl := log_le_log (by linarith : 0<smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y)+1)
    (by linarith : smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y)+1≤3)
  linarith [LambertDigits.Rates.erdos_log_three_upper]

end
end LambertDigits.Rates.Arithmetic
