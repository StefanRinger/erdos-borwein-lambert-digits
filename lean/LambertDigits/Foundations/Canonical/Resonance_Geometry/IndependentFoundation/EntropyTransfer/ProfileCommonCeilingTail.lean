import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ProfileWordTail
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CommonCeilingTail
import LambertDigits.Foundations.Canonical.Resonance_Geometry.IndependentFoundation.EntropyTransfer.ProfileTailScale

/-!
# The actual common general-profile tail on every moving dilation octave

This file combines the literal fractional profile bound, true ceiling
fibres, the finite union over all dilations, and one actual AP-mixture
comparison. The bad event is explicitly defined from the original
infinite coefficient series and is independent of the residue label.
Its small probability is proved from elementary parameter bounds; no
tail probability, entropy deficit, or normality assertion is assumed.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real Filter LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

def profileCommonTailEvent (G : ℕ → ℕ) (B D L J n : ℕ) : Prop :=
  commonCeilingTailEvent (fun k => aSeriesFarTail (profileProduct G) B k J)
    D (halfWordThreshold B L) n

/-- Every actual dilation has a strictly sub-word-cell tail outside the
single displayed common exception; no AP membership is needed here. -/
theorem profileCommonTailEvent_good (G : ℕ → ℕ) {B D L J n : ℕ}
    (hB : 0 < B) (hgood : ¬profileCommonTailEvent G B D L J n)
    (d : ↥(Ioc (D/2) D)) :
    aSeriesFarTail (profileProduct G) B (ceilIndex d n) J < 1/(B : ℝ)^L :=
  commonCeilingHalfTailEvent_good hB hgood d

/-- The complete finite actual AP bad-event bound, with the AP endpoint
cost paid once after taking the union over the genuine dilation octave. -/
theorem averageAPBadProbability_profileCommonTail_le
    (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ)^η ≤ 2) (hsmallA : A^η ≤ 3/2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C*A^v)
    {B D M L J Q : ℕ} (hB : 2 ≤ B) (hD : 1 ≤ D) (hM : 0 < M)
    (hQ : 0 < Q) (hLJ : L ≤ J) :
    averageAPBadProbability (fun _ n => profileCommonTailEvent G B D L J n) (D*M) Q ≤
      profileWordTailConstant C η B * profileJointTailFactor ((B : ℝ)^η) M D L J+
        3*(D : ℝ)/(M : ℝ)+(Q : ℝ)/(D*M : ℕ) := by
  let u := profileWordTailConstant C η B*profileWordTailFactor ((B : ℝ)^η) M L J
  have hu : 0 ≤ u := mul_nonneg (profileWordTailConstant_nonneg C η B)
    (profileWordTailFactor_nonneg (Real.rpow_nonneg (Nat.cast_nonneg B) η) M L J)
  have hpoint : ∀ d ∈ Ioc (D/2) D,
      dyadicMean (D*M/d) (fun k =>
        if halfWordThreshold B L < aSeriesFarTail (profileProduct G) B k J then 1 else 0) ≤ u := by
    intro d hd
    have hscale := octave_floor_scale_bounds hM hd
    exact profile_farTail_word_threshold_dyadic_le G hG0 hη hη1 hC hA hG1 hsmallA
      hgrowth hB (hM.trans_le hscale.1) hscale.2 hLJ
  have h := averageAPBadProbability_commonCeilingEvent_le_D hD hM hQ
    (fun _ k => halfWordThreshold B L < aSeriesFarTail (profileProduct G) B k J)
    u hu hpoint
  apply h.trans_eq
  unfold u profileWordTailFactor profileJointTailFactor
  ring

/-- The actual common exception tends to zero from numerical polynomial
log-log bounds, with a genuine positive exponential cutoff margin. -/
theorem averageAPBadProbability_profileCommonTail_tendsto_zero
    (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ)^η ≤ 2) (hsmallA : A^η ≤ 3/2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C*A^v)
    {B : ℕ} (hB : 2 ≤ B)
    (D L J Q : ℕ → ℕ) {CT CD CJ CQ : ℝ}
    (hCD : 0 ≤ CD) (hCJ : 0 ≤ CJ)
    (hrate : 1 < CT*log ((B : ℝ)^η)) (d j q : ℕ)
    (hDpos : ∀ᶠ M in atTop, 1 ≤ D M) (hQpos : ∀ᶠ M in atTop, 0 < Q M)
    (hD : ∀ᶠ M in atTop, (D M : ℝ) ≤ CD*profileTailLogLog M^d)
    (hJ : ∀ᶠ M in atTop, ((J M+2 : ℕ) : ℝ) ≤ CJ*profileTailLogLog M^j)
    (hLJ : ∀ᶠ M in atTop, L M ≤ J M)
    (hgap : ∀ᶠ M in atTop, CT*profileTailLogLog M ≤ ((J M-L M : ℕ) : ℝ))
    (hQ : ∀ᶠ M in atTop, (Q M : ℝ) ≤ exp (CQ*profileTailLogLog M^q)) :
    Tendsto (fun M => averageAPBadProbability
      (fun _ n => profileCommonTailEvent G B (D M) (L M) (J M) n)
      (D M*M) (Q M)) atTop (𝓝 0) := by
  have hb : 1 < (B : ℝ)^η := Real.one_lt_rpow
    (by exact_mod_cast (show 1 < B by omega)) hη
  have hlim := profile_common_tail_budget_tendsto_zero hb hCD hCJ hrate d j q
    D L J Q CQ (profileWordTailConstant C η B) hDpos hD hJ hgap hQ
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun M => by
      unfold averageAPBadProbability
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg fun a _ => Resonant.apMean_nonneg
        (fun n _ => by split <;> norm_num)
  · filter_upwards [hDpos,hQpos,hLJ,eventually_gt_atTop (0 : ℕ)] with M hDM hQM hLJM hM
    exact averageAPBadProbability_profileCommonTail_le G hG0 hη hη1 hC hA hG1 hsmallA
      hgrowth hB hDM hM hQM hLJM

/-- The cutoff itself is chosen here. Both the gap and its polynomial
size are proved for the actual ceiling, while the word length may grow. -/
theorem averageAPBadProbability_profileCommonTail_cutoff_tendsto_zero
    (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ)^η ≤ 2) (hsmallA : A^η ≤ 3/2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C*A^v)
    {B : ℕ} (hB : 2 ≤ B)
    (D L Q : ℕ → ℕ) {CT CD CL CQ : ℝ}
    (hCD : 0 ≤ CD) (hCL : 0 ≤ CL)
    (hrate : 1 < CT*log ((B : ℝ)^η)) (d p q : ℕ) (hp : 1 ≤ p)
    (hDpos : ∀ᶠ M in atTop, 1 ≤ D M) (hQpos : ∀ᶠ M in atTop, 0 < Q M)
    (hD : ∀ᶠ M in atTop, (D M : ℝ) ≤ CD*profileTailLogLog M^d)
    (hL : ∀ᶠ M in atTop, (L M : ℝ) ≤ CL*profileTailLogLog M^p)
    (hQ : ∀ᶠ M in atTop, (Q M : ℝ) ≤ exp (CQ*profileTailLogLog M^q)) :
    Tendsto (fun M => averageAPBadProbability
      (fun _ n => profileCommonTailEvent G B (D M) (L M)
        (profileTailCutoff CT M (L M)) n) (D M*M) (Q M)) atTop (𝓝 0) := by
  have hb : 1 < (B : ℝ)^η := Real.one_lt_rpow
    (by exact_mod_cast (show 1 < B by omega)) hη
  have hCT : 0 ≤ CT := by
    by_contra h
    have hh := mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge h).le (log_pos hb).le
    linarith
  apply averageAPBadProbability_profileCommonTail_tendsto_zero G hG0 hη hη1 hC hA hG1
    hsmallA hgrowth hB D L (fun M => profileTailCutoff CT M (L M)) Q
    hCD (show 0 ≤ CL+CT+3 by linarith) hrate d p q hDpos hQpos hD
  · filter_upwards [hL,profileTailLogLog_tendsto_atTop.eventually_ge_atTop 1] with M hLM hx
    exact profileTailCutoff_polynomial_bound hCT hCL hp hx hLM
  · exact Eventually.of_forall fun M => profileTailCutoff_ge CT M (L M)
  · exact Eventually.of_forall fun M => profileTailCutoff_gap CT M (L M)
  · exact hQ

end
end LambertDigits.Digits.Foundation.EntropyTransfer
