import LambertDigits.Rates.ArithmeticMembership
import LambertDigits.Rates.ArithmeticMembers
import LambertDigits.Rates.ArithmeticRemainderTwentyFiveMoments

/-! # Finite explicit membership masks

`thm:rate`, condition Q3. The actual omitted-prime center
and the actual arithmetic membership event obey a fixed numerical bound.
Every scale condition is stated as a finite inequality. This module does
not assert that a common effective mass threshold has been constructed.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments PaperVariance
open LambertDigits.Resonance.Geometry.Converse.APVariance LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology

namespace LambertDigits.Rates.Effective

variable {a : ℕ}

/-- `thm:rate`, Q3: the omitted-prime cutoff is at most the sample
size whenever the actual sample is positive.
-/
theorem varianceCut_le_sample_at (d : MStarDataDiv a) (Y : ℕ)
    (hN : 1 ≤ N d Y) : varianceCut d Y ≤ N d Y := by
  have hNreal : (1 : ℝ) ≤ N d Y := by exact_mod_cast hN
  have hr : (N d Y : ℝ) ^ (1 / 3 : ℝ) ≤ N d Y := by
    calc
      _ ≤ (N d Y : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hNreal (by norm_num)
      _ = _ := rpow_one _
  have hh := (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) (1 / 3))).trans hr
  exact_mod_cast hh

/-- `thm:rate`, Q3: the actual deterministic omitted-prime center
has the fixed bound `5 * nu + 2` once the displayed mass tests hold.
-/
theorem sigma_le_five_nu_add_two_at (d : MStarDataDiv a) (Y : ℕ)
    (hlambda : 4096 ≤ lambda d Y) (hnu : 198 ≤ nu d Y) :
    sigma d Y ≤ 5 * nu d Y + 2 := by
  have hlo := lower_prime_window_le_nu_at d Y hlambda hnu
  have hhi := full_upper_window_le_of_mass d Y hlambda
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hlambda
  have hcut : varianceCut d Y ≤ N d Y :=
    varianceCut_le_sample_at d Y ((by omega : 1 ≤ Y).trans (Y_le_N d Y))
  let U := variancePrimes d Y
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ w d Y)
    (fun p => 1 / (p : ℝ))
  have hsublo : U.filter (fun p => p ≤ w d Y) ⊆ middleWindow (D d Y) (w d Y) := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr, hD, _, _⟩ := (mem_truncatedOutsidePrimes d (D d Y)
      (activePrimeWindow d.P₀ (w d Y) (z d Y)) (varianceCut d Y) p).mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hD, hpw⟩, hpr⟩
  have hsubhi : U.filter (fun p => ¬p ≤ w d Y) ⊆
      (3 * N d Y).primesLE.filter (fun p => z d Y < (p : ℝ)) := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr, _hD, hC, hact, hnot⟩ :=
      (mem_truncatedOutsidePrimes d (D d Y)
        (activePrimeWindow d.P₀ (w d Y) (z d Y)) (varianceCut d Y) p).mp hp
    have hz : ⌊z d Y⌋₊ < p := by
      by_contra hz
      exact hnot ((mem_activePrimeWindow d.P₀ (w d Y) p (z d Y)).mpr
        ⟨hpr, hact, by omega, by omega⟩)
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨by omega, hpr⟩, Nat.lt_of_floor_lt hz⟩
  have hmean : sigma d Y ≤ primeReciprocalSum (D d Y) (w d Y) +
      LambertDigits.Arithmetic.Model.primeWindow (z d Y) ((3 * N d Y : ℕ) : ℝ) := by
    change (∑ p ∈ U, 1 / (p : ℝ)) ≤ _
    rw [← hsplit]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg hsublo (fun _ _ _ => by positivity)
    · simpa only [LambertDigits.Arithmetic.Model.primeWindow, Nat.floor_natCast, one_div] using
        (sum_le_sum_of_subset_of_nonneg hsubhi (fun _ _ _ => by positivity))
  linarith

/-- `thm:rate`, Q3: rounding the same center does not require a
new threshold or a scale-dependent choice.
-/
theorem vbar_le_six_nu_at (d : MStarDataDiv a) (Y : ℕ)
    (hlambda : 4096 ≤ lambda d Y) (hnu : 198 ≤ nu d Y) :
    (vbar d Y : ℝ) ≤ 6 * nu d Y := by
  have hs := sigma_le_five_nu_add_two_at d Y hlambda hnu
  have he := (abs_le.mp (vbar_error d Y)).1
  linarith

/-- `thm:rate`, Q3: the actual repeated-prime error is at most
`2 / D` under its displayed finite boundary test.
-/
theorem repeatedMoment_le_two_div_at (d : MStarDataDiv a) (Y : ℕ)
    (hb : (D d Y : ℝ) * repeatedBoundary d Y ≤ 1) :
    LambertDigits.Normality.Divergence.Exponential.APMoments.repeatedMomentBound (N d Y) (Q d Y) (D d Y) (3 * N d Y) ≤
      2 / (D d Y : ℝ) :=
  LambertDigits.Rates.Arithmetic.repeatedMoment_le_two_div_at d Y hb

/-- `thm:rate`, condition Q3: every arithmetic-progression
residue and every physical site share the literal mask constant `30`.
The four additional scale tests are finite inequalities, not a threshold
selected from an eventual statement.
-/
theorem paperMembershipBad_mass_at (d : MStarDataDiv a) (B Y : ℕ)
    (hlambda : 4096 ≤ lambda d Y) (hnu : 198 ≤ nu d Y)
    (hsize : 3 * N d Y < (varianceCut d Y + 1) ^ 4)
    (hT : T d B Y ≤ N d Y)
    (hbd : varianceBoundary d Y ≤ 1)
    (hrep : (D d Y : ℝ) * repeatedBoundary d Y ≤ 1)
    (s t : ℕ) (ht : t ≤ T d B Y) (L : ℕ) (hL : 0 < L)
    (hAP : 2 * Q d Y ≤ N d Y) :
    (apSample (N d Y) (Q d Y) s (Q_pos d Y) hAP).expectation (fun n =>
      if paperMembershipBad d (D d Y)
        (activePrimeWindow d.P₀ (w d Y) (z d Y)) (vbar d Y) L (n + t)
      then 1 else 0) ≤
        2 / (D d Y : ℝ) + (10 * nu d Y + 30) / (L : ℝ) ^ 2 := by
  have hs := sigma_le_five_nu_add_two_at d Y hlambda hnu
  have hr := repeatedMoment_le_two_div_at d Y hrep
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

/-- `thm:rate`, Q3: the original coupled retained-card membership
mask has the same numerical constant `30`. Coefficient identities and
all scale tests are supplied at this single scale.
-/
theorem actual_member_loss_at {d : MStarDataDiv a} (C : ModelData d)
    {B : ℕ} (h : HasOptimizedParameters C B) (Y : ℕ) (K : ℝ)
    (hlambda : 4096 ≤ lambda d Y) (hnu : 198 ≤ nu d Y)
    (hsize : 3 * N d Y < (varianceCut d Y + 1) ^ 4)
    (hT : T d B Y ≤ N d Y)
    (hbd : varianceBoundary d Y ≤ 1)
    (hrep : (D d Y : ℝ) * repeatedBoundary d Y ≤ 1)
    (hAP : 2 * Q d Y ≤ N d Y)
    (hSY : ∀ p ∈ d.S₀, p ≤ D d Y) (hDw : D d Y ≤ w d Y)
    (hL : 0 < L0 d K Y)
    (hcoeff : ∀ s ∈ range (C.Q Y),
      ∀ n ∈ apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
          (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
            C.coefficient Y s (C.remainder Y s n) r j)
    (s : ℕ) (hs : s ∈ range (C.Q Y)) (r : C.Dilation Y)
    (j : ↥(Ioc 0 (C.J Y)))
    (hR : RoughAt (C.D Y) (ceilIndex (r : ℕ) s + (j : ℕ))) :
    weightedEventMass (C.coupling Y s)
      {z | ¬C.PaperMember Y s (C.remainder Y s z.1)
        (vbar d Y) (L0 d K Y) r j} ≤ memberOutBound d 30 K Y := by
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN : 2 * C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, scale_eq_optimized C h] using hAP
  have hDw' : C.D Y ≤ C.w Y := by simpa only [h.D_eq, h.w_eq] using hDw
  have hS : ∀ p ∈ d.S₀, p ≤ C.D Y := by simpa only [h.D_eq] using hSY
  apply (coupling_member_loss_le C h Y s hQ hN hS hDw'
    (vbar d Y) (L0 d K Y) r j hR (fun n hn => hcoeff s hs n hn r j)).trans
  have ht : (C.site Y s r j : ℕ) ≤ T d B Y := by
    have hh := (C.site Y s r j).isLt
    change (C.site Y s r j : ℕ) < C.D Y * (C.J Y + 1) + 1 at hh
    simpa only [h.D_eq, h.J_eq, T] using (Nat.le_of_lt_succ hh)
  have hbad := paperMembershipBad_mass_at d B Y hlambda hnu hsize hT hbd hrep
    s (C.site Y s r j : ℕ) ht (L0 d K Y) hL hAP
  simpa only [scale_eq_optimized C h, h.Q_eq, h.D_eq, primes_eq_optimized C h,
    primes, memberOutBound] using hbad

#print axioms varianceCut_le_sample_at
#print axioms sigma_le_five_nu_add_two_at
#print axioms vbar_le_six_nu_at
#print axioms repeatedMoment_le_two_div_at
#print axioms paperMembershipBad_mass_at
#print axioms actual_member_loss_at

end LambertDigits.Rates.Effective
