import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ActualSeriesWords
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ResidueJointNormality

/-!
# Actual truncated AP joint entropy and small tails imply ordinary normality

Every entropy below is computed from the literal truncated coefficient
series on an actual dyadic arithmetic class. The finite tail/carry theorem
is reindexed onto the true octave coordinates, averaged over the actual
classes, and attached to the already proved AP joint-entropy criterion.
Summability, the displayed common good tail event, the actual truncated
entropy input and the actual averaged exceptional probability remain
visible. No model entropy is silently identified with an arithmetic law.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

namespace Sample

/-- An exact relabelling of a finite vector does not change its entropy. -/
theorem H_pi_reindex {ι κ δ α : Type*}
    [DecidableEq (κ → α)] [DecidableEq (δ → α)]
    (S : Sample ι) (e : κ ≃ δ) (X : ι → δ → α) :
    S.H (fun i j => X i (e j)) = S.H X := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i hi j hj h
    funext k
    exact congrFun h (e k)
  · apply S.H_le_of_determined
    intro i hi j hj h
    funext k
    have hh := congrFun h (e.symm k)
    simpa only [Equiv.apply_symm_apply] using hh

theorem eventMass_eq_expectation_indicator {ι : Type*} (S : Sample ι)
    (E : ι → Prop) [DecidablePred E] :
    (∑ i ∈ S.s with E i, S.w i) = S.expectation (fun i => if E i then 1 else 0) := by
  simp only [Sample.expectation,sum_filter,mul_ite,mul_one,mul_zero]

/-- The actual series-tail theorem on any finite coordinate type. -/
theorem H_truncatedSeriesWords_le_actual_fintype {ι κ : Type*} [Fintype κ]
    (S : Sample ι) {B : ℕ} (hB : 2 ≤ B) (g : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L J : ℕ) (index : ι → κ → ℕ) (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬E i → ∀ d,
      Resonant.aSeriesFarTail g B (index i d) J < 1/(B : ℝ)^L) :
    S.H (fun i d => wordCodeFin (by omega : 0 < B) L
      (truncatedSeriesTail g B (index i d) J)) ≤
      S.H (fun i d => orbitWord (by omega : 0 < B) L
        (positiveCoefficientSeries g B) (index i d)) +
      (Fintype.card κ : ℝ)*log 2+log 2+
      (∑ i ∈ S.s with E i, S.w i)*((Fintype.card κ : ℝ)*(L : ℝ)*log B) := by
  let e := (Fintype.equivFin κ).symm
  let T := fun i d => wordCodeFin (by omega : 0 < B) L
    (truncatedSeriesTail g B (index i d) J)
  let X := fun i d => orbitWord (by omega : 0 < B) L
    (positiveCoefficientSeries g B) (index i d)
  have h := S.H_truncatedSeriesWords_le_actual (m := Fintype.card κ) hB g hs L J
    (fun i j => index i (e j)) E (fun i hi hE j => htail i hi hE (e j))
  change S.H (fun i j => T i (e j)) ≤ S.H (fun i j => X i (e j))+_+_+_ at h
  rw [S.H_pi_reindex e T,S.H_pi_reindex e X] at h
  exact h

end Sample

def truncatedCeilingWord {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ)
    (L J D n : ℕ) : ↥(Ioc (D/2) D) → Fin (B^L) :=
  fun d => wordCodeFin hB L (truncatedSeriesTail g B (ceilIndex d n) J)

def averageAPTruncatedCeilingDeficit {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ)
    (L J D N Q : ℕ) : ℝ :=
  1 - ((∑ a ∈ range Q, apEntropy (truncatedCeilingWord hB g L J D) N Q a)/(Q : ℝ)) /
    (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

def averageAPBadProbability (E : ℕ → ℕ → Prop) (N Q : ℕ) : ℝ :=
  (∑ a ∈ range Q, Resonant.apMean N Q a (fun n => if E a n then 1 else 0))/(Q : ℝ)

/-- The finite carry loss for the actual octave, before any averaging. -/
theorem apEntropy_truncatedCeiling_le_actual {B N Q : ℕ}
    (hB : 2 ≤ B) (hQ : 0 < Q) (hN : 2*Q ≤ N) (g : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L J D a : ℕ) (E : ℕ → Prop)
    (htail : ∀ n ∈ Resonant.apClass N Q a, ¬E n → ∀ d : ↥(Ioc (D/2) D),
      Resonant.aSeriesFarTail g B (ceilIndex d n) J < 1/(B : ℝ)^L) :
    apEntropy (truncatedCeilingWord (by omega : 0 < B) g L J D) N Q a ≤
      apEntropy (jointCeilingWord (by omega : 0 < B) (positiveCoefficientSeries g B) L D) N Q a +
        ((Ioc (D/2) D).card : ℝ)*log 2+log 2+
        Resonant.apMean N Q a (fun n => if E n then 1 else 0)*
          (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) := by
  let S := apSample N Q a hQ hN
  have h := S.H_truncatedSeriesWords_le_actual_fintype hB g hs L J
    (fun n (d : ↥(Ioc (D/2) D)) => ceilIndex d n) E htail
  rw [S.eventMass_eq_expectation_indicator] at h
  change _ ≤ _+_+_+(apSample N Q a hQ hN).expectation
    (fun n => if E n then 1 else 0)*_ at h
  rw [apSample_expectation] at h
  change (apSample N Q a hQ hN).H (truncatedCeilingWord (by omega : 0 < B) g L J D) ≤
    (apSample N Q a hQ hN).H
      (jointCeilingWord (by omega : 0 < B) (positiveCoefficientSeries g B) L D)+_+_+_ at h
  simpa only [apSample_H,Fintype.card_coe] using h

def jointTailFlagCost (B L D : ℕ) : ℝ :=
  (((Ioc (D/2) D).card : ℝ)*log 2+log 2) /
    (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

theorem jointTailFlagCost_le {B L D : ℕ} (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D) :
    jointTailFlagCost B L D ≤ 2*log 2/((L : ℝ)*log B) := by
  have hc : 1 ≤ (Ioc (D/2) D).card := by
    rw [Nat.card_Ioc]
    have hh := Nat.div_lt_self hD (by norm_num : 1 < 2)
    omega
  have hcR : (1 : ℝ) ≤ (Ioc (D/2) D).card := by exact_mod_cast hc
  have hshort : 0 < (L : ℝ)*log B := mul_pos (by exact_mod_cast hL)
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  have hcap := jointWord_capacity_pos hB hL hD
  have hcapge : (L : ℝ)*log B ≤ ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B := by
    rw [mul_assoc]
    nlinarith
  calc
    jointTailFlagCost B L D = log 2/((L : ℝ)*log B)+
        log 2/(((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) := by
      unfold jointTailFlagCost
      have hc0 : ((Ioc (D/2) D).card : ℝ) ≠ 0 := by linarith
      field_simp
      <;> ring
    _ ≤ log 2/((L : ℝ)*log B)+log 2/((L : ℝ)*log B) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hshort hcapge)
    _ = _ := by ring

/-- A literal finite average over actual AP samples, with the common-event
cost paid once per sample and no alphabet-dependent continuity modulus. -/
theorem averageAPJointDeficit_le_truncated_add_tail {B L D N Q : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D) (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (g : ℕ → ℕ) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (J : ℕ) (E : ℕ → ℕ → Prop)
    (htail : ∀ a ∈ range Q, ∀ n ∈ Resonant.apClass N Q a, ¬E a n →
      ∀ d : ↥(Ioc (D/2) D), Resonant.aSeriesFarTail g B (ceilIndex d n) J < 1/(B : ℝ)^L) :
    averageAPJointCeilingDeficit (by omega : 0 < B) (positiveCoefficientSeries g B) L D N Q ≤
      averageAPTruncatedCeilingDeficit (by omega : 0 < B) g L J D N Q +
        jointTailFlagCost B L D+averageAPBadProbability E N Q := by
  have hB0 : 0 < B := by omega
  let T := truncatedCeilingWord hB0 g L J D
  let X := jointCeilingWord hB0 (positiveCoefficientSeries g B) L D
  let cap := ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B
  let cost := ((Ioc (D/2) D).card : ℝ)*log 2+log 2
  have hcap : 0 < cap := jointWord_capacity_pos hB hL hD
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have havg : (∑ a ∈ range Q, apEntropy T N Q a)/(Q : ℝ) ≤
      (∑ a ∈ range Q, apEntropy X N Q a)/(Q : ℝ)+cost+averageAPBadProbability E N Q*cap := by
    have hsum := sum_le_sum (s := range Q) (fun a ha =>
      apEntropy_truncatedCeiling_le_actual hB hQ hN g hs L J D a (E a) (htail a ha))
    have hh := div_le_div_of_nonneg_right hsum hQr.le
    refine hh.trans_eq ?_
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
    dsimp [T,X,cost,cap,averageAPBadProbability]
    field_simp
    <;> ring
  have hnorm := div_le_div_of_nonneg_right havg hcap.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hcap.ne'] at hnorm
  unfold averageAPJointCeilingDeficit averageAPTruncatedCeilingDeficit jointTailFlagCost
  change 1-(∑ a ∈ range Q, apEntropy X N Q a)/(Q : ℝ)/cap ≤
    1-(∑ a ∈ range Q, apEntropy T N Q a)/(Q : ℝ)/cap+cost/cap+_
  linarith

/-- Full elementary closure from actual finite truncations to the unchanged
ordinary normality definition of the positive-index infinite series. -/
theorem isNormal_of_averageAP_truncatedSeries_entropy {B : ℕ}
    (hB : 2 ≤ B) (g : ℕ → ℕ)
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
        Resonant.aSeriesFarTail g B (ceilIndex d n) (J M) < 1/(B : ℝ)^(L M))
    (hbad : Tendsto (fun M => averageAPBadProbability (E M) (D M*M) (Q M)) atTop (𝓝 0))
    (htrunc : Tendsto (fun M => averageAPTruncatedCeilingDeficit (by omega : 0 < B)
      g (L M) (J M) (D M) (D M*M) (Q M)) atTop (𝓝 0)) :
    BinaryObstruction.IsNormal B (positiveCoefficientSeries g B) := by
  have hN : ∀ᶠ M in atTop, 0 < D M*M := by
    filter_upwards [hD,eventually_gt_atTop (0 : ℕ)] with M hDM hM
    exact Nat.mul_pos hDM hM
  have hsize := eventually_two_mul_le_of_ratio_tendsto_zero
    (fun M => D M*M) Q hN hrescale
  have hflag : Tendsto (fun M => 2*log 2/((L M : ℝ)*log B)) atTop (𝓝 0) := by
    have h := (word_entropy_flag_cost_tendsto_zero L hL (B := B)).const_mul 2
    simpa only [mul_zero,mul_div_assoc] using h
  have hupper := (htrunc.add hflag).add hbad
  simp only [add_zero] at hupper
  apply isNormal_of_averageAP_jointCeiling_entropy hB (positiveCoefficientSeries g B)
    D L Q hD hQ hL hscale hrescale
  apply squeeze_zero' _ _ hupper
  · filter_upwards [hD,hQ,hsize,hL.eventually_gt_atTop 0] with M hDM hQM hsz hLM
    exact (residueMixture_jointDeficit_nonneg hB hLM hDM hQM hsz _).trans
      (residueMixture_jointDeficit_le_average hB hLM hDM hQM hsz _)
  · filter_upwards [hD,hQ,hsize,hL.eventually_gt_atTop 0,htail] with M hDM hQM hsz hLM ht
    exact (averageAPJointDeficit_le_truncated_add_tail hB hLM hDM hQM hsz g hs
      (J M) (E M) ht).trans
      (add_le_add (add_le_add le_rfl (jointTailFlagCost_le hB hLM hDM)) le_rfl)

end
end LambertDigits.Digits.Foundation.EntropyTransfer
