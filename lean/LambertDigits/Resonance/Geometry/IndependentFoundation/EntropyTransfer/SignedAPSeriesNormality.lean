import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedSeriesWords

/-!
# Actual signed AP truncations and ordinary normality

The true signed coefficient series is attached to the same unchanged
ordinary word definition and moving-ceiling entropy criterion as the
nonnegative series. The finite carry cost is m*log(3), plus one common
exception flag. Actual signed truncation entropy, the common absolute
tail event and its actual AP average remain explicit inputs. This is not
an instantiation of those inputs for an arbitrary monotone profile psi.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Sample

theorem H_signedTruncatedSeriesWords_le_actual_fintype {ι κ : Type*} [Fintype κ]
    (S : Sample ι) {B : ℕ} (hB : 2 ≤ B) (g : ℕ → ℤ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L J : ℕ) (index : ι → κ → ℕ) (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬E i → ∀ d,
      |signedSeriesFarTail g B (index i d) J| < 1/(B : ℝ)^L) :
    S.H (fun i d => wordCodeFin (by omega : 0 < B) L
      (signedTruncatedSeriesTail g B (index i d) J)) ≤
      S.H (fun i d => orbitWord (by omega : 0 < B) L
        (integerCoefficientSeries g B) (index i d))+
      (Fintype.card κ : ℝ)*log 3+log 2+
      (∑ i ∈ S.s with E i, S.w i)*((Fintype.card κ : ℝ)*(L : ℝ)*log B) := by
  let e := (Fintype.equivFin κ).symm
  let T := fun i d => wordCodeFin (by omega : 0 < B) L
    (signedTruncatedSeriesTail g B (index i d) J)
  let X := fun i d => orbitWord (by omega : 0 < B) L
    (integerCoefficientSeries g B) (index i d)
  have h := S.H_signedTruncatedSeriesWords_le_actual (m := Fintype.card κ) hB g hs L J
    (fun i j => index i (e j)) E (fun i hi hE j => htail i hi hE (e j))
  change S.H (fun i j => T i (e j)) ≤ S.H (fun i j => X i (e j))+_+_+_ at h
  rw [S.H_pi_reindex e T,S.H_pi_reindex e X] at h
  exact h

end Sample

def truncatedSignedCeilingWord {B : ℕ} (hB : 0 < B) (g : ℕ → ℤ)
    (L J D n : ℕ) : ↥(Ioc (D/2) D) → Fin (B^L) :=
  fun d => wordCodeFin hB L (signedTruncatedSeriesTail g B (ceilIndex d n) J)

def averageAPSignedTruncatedCeilingDeficit {B : ℕ} (hB : 0 < B) (g : ℕ → ℤ)
    (L J D N Q : ℕ) : ℝ :=
  1-((∑ a ∈ range Q, apEntropy (truncatedSignedCeilingWord hB g L J D) N Q a)/(Q : ℝ))/
    (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

def signedJointTailFlagCost (B L D : ℕ) : ℝ :=
  (((Ioc (D/2) D).card : ℝ)*log 3+log 2)/
    (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

theorem signedJointTailFlagCost_le {B L D : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D) :
    signedJointTailFlagCost B L D ≤ (log 3+log 2)/((L : ℝ)*log B) := by
  have hc : 1 ≤ (Ioc (D/2) D).card := by
    rw [Nat.card_Ioc]
    have hh := Nat.div_lt_self hD (by norm_num : 1 < 2)
    omega
  have hcR : (1 : ℝ) ≤ (Ioc (D/2) D).card := by exact_mod_cast hc
  have hshort : 0 < (L : ℝ)*log B := mul_pos (by exact_mod_cast hL)
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  have hcapge : (L : ℝ)*log B ≤ ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B := by
    rw [mul_assoc]
    nlinarith
  calc
    signedJointTailFlagCost B L D = log 3/((L : ℝ)*log B)+
        log 2/(((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) := by
      unfold signedJointTailFlagCost
      have hc0 : ((Ioc (D/2) D).card : ℝ) ≠ 0 := by linarith
      field_simp
      <;> ring
    _ ≤ log 3/((L : ℝ)*log B)+log 2/((L : ℝ)*log B) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hshort hcapge)
    _ = _ := by ring

theorem apEntropy_signedTruncatedCeiling_le_actual {B N Q : ℕ}
    (hB : 2 ≤ B) (hQ : 0 < Q) (hN : 2*Q ≤ N) (g : ℕ → ℤ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L J D a : ℕ) (E : ℕ → Prop)
    (htail : ∀ n ∈ Resonant.apClass N Q a, ¬E n → ∀ d : ↥(Ioc (D/2) D),
      |signedSeriesFarTail g B (ceilIndex d n) J| < 1/(B : ℝ)^L) :
    apEntropy (truncatedSignedCeilingWord (by omega : 0 < B) g L J D) N Q a ≤
      apEntropy (jointCeilingWord (by omega : 0 < B) (integerCoefficientSeries g B) L D) N Q a+
      ((Ioc (D/2) D).card : ℝ)*log 3+log 2+
      Resonant.apMean N Q a (fun n => if E n then 1 else 0)*
        (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) := by
  let S := apSample N Q a hQ hN
  have h := S.H_signedTruncatedSeriesWords_le_actual_fintype hB g hs L J
    (fun n (d : ↥(Ioc (D/2) D)) => ceilIndex d n) E htail
  rw [S.eventMass_eq_expectation_indicator] at h
  change _ ≤ _+_+_+(apSample N Q a hQ hN).expectation
    (fun n => if E n then 1 else 0)*_ at h
  rw [apSample_expectation] at h
  change (apSample N Q a hQ hN).H (truncatedSignedCeilingWord (by omega : 0 < B) g L J D) ≤
    (apSample N Q a hQ hN).H
      (jointCeilingWord (by omega : 0 < B) (integerCoefficientSeries g B) L D)+_+_+_ at h
  simpa only [apSample_H,Fintype.card_coe] using h

/-- The single common tail event is averaged on the actual arithmetic classes. -/
theorem averageAPJointDeficit_le_signedTruncated_add_tail {B L D N Q : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D) (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (g : ℕ → ℤ) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (J : ℕ) (E : ℕ → ℕ → Prop)
    (htail : ∀ a ∈ range Q, ∀ n ∈ Resonant.apClass N Q a, ¬E a n →
      ∀ d : ↥(Ioc (D/2) D), |signedSeriesFarTail g B (ceilIndex d n) J| < 1/(B : ℝ)^L) :
    averageAPJointCeilingDeficit (by omega : 0 < B) (integerCoefficientSeries g B) L D N Q ≤
      averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B) g L J D N Q+
        signedJointTailFlagCost B L D+averageAPBadProbability E N Q := by
  have hB0 : 0 < B := by omega
  let T := truncatedSignedCeilingWord hB0 g L J D
  let X := jointCeilingWord hB0 (integerCoefficientSeries g B) L D
  let cap := ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B
  let cost := ((Ioc (D/2) D).card : ℝ)*log 3+log 2
  have hcap : 0 < cap := jointWord_capacity_pos hB hL hD
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have havg : (∑ a ∈ range Q, apEntropy T N Q a)/(Q : ℝ) ≤
      (∑ a ∈ range Q, apEntropy X N Q a)/(Q : ℝ)+cost+averageAPBadProbability E N Q*cap := by
    have hsum := sum_le_sum (s := range Q) (fun a ha =>
      apEntropy_signedTruncatedCeiling_le_actual hB hQ hN g hs L J D a (E a) (htail a ha))
    have hh := div_le_div_of_nonneg_right hsum hQr.le
    refine hh.trans_eq ?_
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
    dsimp [T,X,cost,cap,averageAPBadProbability]
    field_simp
    <;> ring
  have hnorm := div_le_div_of_nonneg_right havg hcap.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hcap.ne'] at hnorm
  unfold averageAPJointCeilingDeficit averageAPSignedTruncatedCeilingDeficit signedJointTailFlagCost
  change 1-(∑ a ∈ range Q, apEntropy X N Q a)/(Q : ℝ)/cap ≤
    1-(∑ a ∈ range Q, apEntropy T N Q a)/(Q : ℝ)/cap+cost/cap+_
  linarith

/-- Actual signed AP-truncation entropy, not a model entropy, reaches the
unchanged ordinary normality of the genuine signed infinite series. -/
theorem isNormal_of_averageAP_signedTruncatedSeries_entropy {B : ℕ}
    (hB : 2 ≤ B) (g : ℕ → ℤ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (D L J Q : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M) (hQ : ∀ᶠ M in atTop, 0 < Q M)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (hrescale : Tendsto (fun M => (Q M : ℝ)/((D M*M : ℕ) : ℝ)) atTop (𝓝 0))
    (E : ℕ → ℕ → ℕ → Prop)
    (htail : ∀ᶠ M in atTop, ∀ a ∈ range (Q M),
      ∀ n ∈ Resonant.apClass (D M*M) (Q M) a, ¬E M a n →
      ∀ d : ↥(Ioc (D M/2) (D M)),
        |signedSeriesFarTail g B (ceilIndex d n) (J M)| < 1/(B : ℝ)^(L M))
    (hbad : Tendsto (fun M => averageAPBadProbability (E M) (D M*M) (Q M)) atTop (𝓝 0))
    (htrunc : Tendsto (fun M => averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
      g (L M) (J M) (D M) (D M*M) (Q M)) atTop (𝓝 0)) :
    BinaryObstruction.IsNormal B (integerCoefficientSeries g B) := by
  have hN : ∀ᶠ M in atTop, 0 < D M*M := by
    filter_upwards [hD,eventually_gt_atTop (0 : ℕ)] with M hDM hM
    exact Nat.mul_pos hDM hM
  have hsize := eventually_two_mul_le_of_ratio_tendsto_zero
    (fun M => D M*M) Q hN hrescale
  have hflag : Tendsto (fun M => (log 3+log 2)/((L M : ℝ)*log B)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat.comp hL).const_mul ((log 3+log 2)/log B)
    simpa only [Function.comp_apply,mul_zero] using
      h.congr (fun M => by simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]; ring)
  have hupper := (htrunc.add hflag).add hbad
  simp only [add_zero] at hupper
  apply isNormal_of_averageAP_jointCeiling_entropy hB (integerCoefficientSeries g B)
    D L Q hD hQ hL hscale hrescale
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hD,hQ,hsize,hL.eventually_gt_atTop 0] with M hDM hQM hsz hLM
    exact (residueMixture_jointDeficit_nonneg hB hLM hDM hQM hsz _).trans
      (residueMixture_jointDeficit_le_average hB hLM hDM hQM hsz _)
  · filter_upwards [hD,hQ,hsize,hL.eventually_gt_atTop 0,htail] with M hDM hQM hsz hLM ht
    exact (averageAPJointDeficit_le_signedTruncated_add_tail hB hLM hDM hQM hsz g hs
      (J M) (E M) ht).trans
      (add_le_add (add_le_add le_rfl (signedJointTailFlagCost_le hB hLM hDM)) le_rfl)

/-- The actual nonnegative absolute-coefficient tail also supplies the
signed criterion, with no separate signed summability or tail premise. -/
theorem isNormal_of_averageAP_signedTruncatedSeries_entropy_of_natAbs {B : ℕ}
    (hB : 2 ≤ B) (g : ℕ → ℤ)
    (habs : Summable (fun n : ℕ => ((g n).natAbs : ℝ)/(B : ℝ)^n))
    (D L J Q : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M) (hQ : ∀ᶠ M in atTop, 0 < Q M)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (hrescale : Tendsto (fun M => (Q M : ℝ)/((D M*M : ℕ) : ℝ)) atTop (𝓝 0))
    (E : ℕ → ℕ → ℕ → Prop)
    (htail : ∀ᶠ M in atTop, ∀ a ∈ range (Q M),
      ∀ n ∈ Resonant.apClass (D M*M) (Q M) a, ¬E M a n →
      ∀ d : ↥(Ioc (D M/2) (D M)),
        Resonant.aSeriesFarTail (fun k => (g k).natAbs) B (ceilIndex d n) (J M) <
          1/(B : ℝ)^(L M))
    (hbad : Tendsto (fun M => averageAPBadProbability (E M) (D M*M) (Q M)) atTop (𝓝 0))
    (htrunc : Tendsto (fun M => averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
      g (L M) (J M) (D M) (D M*M) (Q M)) atTop (𝓝 0)) :
    BinaryObstruction.IsNormal B (integerCoefficientSeries g B) := by
  have hB0 : 0 < B := by omega
  apply isNormal_of_averageAP_signedTruncatedSeries_entropy hB g
    (summable_signedSeries_of_natAbs hB0 habs) D L J Q hD hQ hL hscale hrescale E _ hbad htrunc
  filter_upwards [htail] with M hM
  intro a ha n hn hE d
  exact (abs_signedSeriesFarTail_le_natAbs hB0 habs (ceilIndex d n) (J M)).trans_lt
    (hM a ha n hn hE d)

end
end LambertDigits.Digits.Foundation.EntropyTransfer
