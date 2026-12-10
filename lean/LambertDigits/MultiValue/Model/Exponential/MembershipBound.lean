import LambertDigits.MultiValue.Model.Exponential.MembershipLoss
import LambertDigits.MultiValue.Model.Exponential.WindowMass

/-! # Actual vector membership loss at the paper parameters

every class has its own deterministic center.
The established total active scales majorize all class variances. The
number of classes is fixed, so the resulting loss has the same two
vanishing normalizations as the one-value loss.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence.Exponential.PaperVariance (roundedCenter roundedCenter_error)
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Exponential.MembershipParameters

variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

abbrev N := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.N d.majorantModel
abbrev D := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D d.majorantModel
abbrev Q := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q d.majorantModel
abbrev T := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.T d.majorantModel
abbrev w := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.w d.majorantModel
abbrev z := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.z d.majorantModel
abbrev L0 := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0 d.majorantModel
abbrev nu := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu d.majorantModel
abbrev varrho := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho d.majorantModel
abbrev varianceCut := LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varianceCut d.majorantModel

/-- the true class windows at the paper scale.
-/
def windows (Y : ℕ) (b : Fin rank) : Finset ℕ := activePrimeWindow (d.P b) (w d Y) (z d Y)

/-- the primes entering the class's deterministic center.
-/
def variancePrimes (Y : ℕ) (b : Fin rank) : Finset ℕ :=
  PaperVariance.truncatedOutsidePrimes d b (D d Y) (windows d Y) (varianceCut d Y)

/-- the actual class-specific truncated mean.
-/
def sigma (Y : ℕ) (b : Fin rank) : ℝ := reciprocalMean (variancePrimes d Y b)

/-- one vector of integer centers for every residue and row.
-/
def center (Y : ℕ) (b : Fin rank) : ℤ := roundedCenter (sigma d Y b)

/-- the true vector loss is bounded by the
fixed number of classes times the established scalar loss.
-/
def memberOutBound (C : ℝ) (Y : ℕ) : ℝ :=
  rank * LambertDigits.Normality.Divergence.Exponential.ActiveParameters.memberOutBound d.majorantModel C Y

/-- each omitted class set is contained in the
omitted set of the active union, with the same actual interval endpoints.
-/
theorem variancePrimes_subset_union (Y : ℕ) (b : Fin rank) :
    variancePrimes d Y b ⊆
      LambertDigits.Normality.Divergence.Exponential.ActiveParameters.variancePrimes d.majorantModel Y := by
  intro p hp
  obtain ⟨hpprime, hpD, hpC, hpb, hnot⟩ :=
    (PaperVariance.mem_truncatedOutsidePrimes d b (D d Y)
      (windows d Y) (varianceCut d Y) p).mp hp
  apply (LambertDigits.Normality.Divergence.Exponential.PaperVariance.mem_truncatedOutsidePrimes
    d.majorantModel (D d Y) (activePrimeWindow d.P₀ (w d Y) (z d Y))
      (varianceCut d Y) p).mpr
  refine ⟨hpprime, hpD, hpC, ⟨b, hpb⟩, ?_⟩
  intro hpW
  apply hnot
  have h := (mem_activePrimeWindow d.P₀ (w d Y) p (z d Y)).mp hpW
  exact (mem_activePrimeWindow (d.P b) (w d Y) p (z d Y)).mpr
    ⟨h.1, hpb, h.2.2⟩

/-- one total-mean bound controls every class center.
-/
theorem sigma_le_union (Y : ℕ) (b : Fin rank) :
    sigma d Y b ≤ LambertDigits.Normality.Divergence.Exponential.ActiveParameters.sigma d.majorantModel Y :=
  sum_le_sum_of_subset_of_nonneg (variancePrimes_subset_union d Y b)
    (fun _ _ _ => by positivity)

/-- all actual truncated class sets have the
same deterministic cardinality bound.
-/
theorem variancePrimes_card_le (Y : ℕ) (b : Fin rank) :
    (variancePrimes d Y b).card ≤ varianceCut d Y :=
  (card_le_card (variancePrimes_subset_union d Y b)).trans
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.variancePrimes_card_le d.majorantModel Y)

/-- all centers are nonnegative.
-/
theorem center_nonneg (Y : ℕ) (b : Fin rank) : 0 ≤ center d Y b := by
  apply Int.floor_nonneg.mpr
  have hh := reciprocalMean_nonneg (variancePrimes d Y b)
  change 0 ≤ sigma d Y b at hh
  linarith

/-- every center obeys the same six-nu bound,
uniformly over all classes, including empty classes.
-/
theorem center_le_six_nu_eventually :
    ∀ᶠ Y in atTop, ∀ b : Fin rank, (center d Y b : ℝ) ≤ 6 * nu d Y := by
  obtain ⟨C, _, hmean⟩ :=
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.sigma_le_eventually d.majorantModel
  filter_upwards [hmean,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.nu_tendsto d.majorantModel).eventually_ge_atTop
      (C + 1)] with Y hmean hnu
  intro b
  have hsig := sigma_le_union d Y b
  have herr := (abs_le.mp (roundedCenter_error (sigma d Y b))).1
  change -(1 / 2 : ℝ) ≤ sigma d Y b - (center d Y b : ℝ) at herr
  linarith

/-- the true arithmetic membership bound is
uniform over every residue, offset, and positive membership radius.
-/
theorem paperMembershipBad_mass_eventually {B : ℕ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop,
      ∀ s t : ℕ, t ≤ T d B Y → ∀ L : ℕ, 0 < L →
        ∀ hN : 2 * Q d Y ≤ N d Y,
        (apSample (N d Y) (Q d Y) s
          (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_pos d.majorantModel Y) hN).expectation
          (fun n => if paperMembershipBad d (D d Y) (windows d Y) (center d Y)
            L (n + t) then 1 else 0) ≤
          rank * (2 / (D d Y : ℝ) + (10 * nu d Y + C) / (L : ℝ)^2) := by
  obtain ⟨C, hC, hmean⟩ :=
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.sigma_le_eventually d.majorantModel
  refine ⟨2 * C + 26, by linarith, ?_⟩
  filter_upwards [hmean,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varianceCut_size_eventually d.majorantModel,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.T_le_N_eventually d.majorantModel hB,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varianceBoundary_tendsto_zero
      d.majorantModel).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.repeatedMoment_le_two_div_eventually
      d.majorantModel] with Y hs hsize hT hbd hrep
  intro s t ht L hL hN
  have hX : ∀ n ∈ apClass (N d Y) (Q d Y) s, n + t ≤ 3 * N d Y := by
    intro n hn
    have hh := (mem_Ioc.mp (mem_filter.mp hn).1).2
    change T d B Y ≤ N d Y at hT
    omega
  have hm := PaperVariance.ap_membership_bad_le d (windows d Y)
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_pos d.majorantModel Y) hN
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_pos d.majorantModel Y)
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_prime_support d.majorantModel Y)
    s t L hL (fun n hn => (hX n hn).trans_lt hsize) hX
  change _ ≤ _ at hm
  apply hm.trans
  have hvar (b : Fin rank) :
      (2 * PaperVariance.outsideMean d b (D d Y) (windows d Y) (varianceCut d Y) +
        24 * (Q d Y : ℝ) *
          (PaperVariance.truncatedOutsidePrimes d b (D d Y) (windows d Y)
            (varianceCut d Y)).card^2 / N d Y + 25) / (L : ℝ)^2 ≤
        (10 * nu d Y + (2 * C + 26)) / (L : ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hsig := sigma_le_union d Y b
    have hc : ((variancePrimes d Y b).card : ℝ) ≤ varianceCut d Y := by
      exact_mod_cast variancePrimes_card_le d Y b
    have hboundary :
        24 * (Q d Y : ℝ) * ((variancePrimes d Y b).card : ℝ)^2 / N d Y ≤
        LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varianceBoundary d.majorantModel Y := by
      unfold LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varianceBoundary
      gcongr
    change 2 * sigma d Y b +
      24 * (Q d Y : ℝ) * ((variancePrimes d Y b).card : ℝ)^2 / N d Y + 25 ≤ _
    linarith
  have hsum := sum_le_sum (s := (univ : Finset (Fin rank))) (fun b _ => hvar b)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hsum
  have hrank : (1 : ℝ) ≤ rank := by exact_mod_cast d.rank_pos
  have hrep' : (2 : ℝ) / D d Y ≤ rank * (2 / (D d Y : ℝ)) := by
    nlinarith [show (0 : ℝ) ≤ 2 / (D d Y : ℝ) by positivity]
  change _ ≤ _ at hrep
  nlinarith [hrep, hsum]

/-- the actual paper radius gives the loss
used by the full-card coverage estimate.
-/
theorem actual_memberOutBound_eventually {B : ℕ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop,
      ∀ s t : ℕ, t ≤ T d B Y → ∀ hN : 2 * Q d Y ≤ N d Y,
        (apSample (N d Y) (Q d Y) s
          (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_pos d.majorantModel Y) hN).expectation
          (fun n => if paperMembershipBad d (D d Y) (windows d Y) (center d Y)
            (L0 d Y) (n + t) then 1 else 0) ≤ memberOutBound d C Y := by
  obtain ⟨C, hC, hbound⟩ := paperMembershipBad_mass_eventually d hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_tendsto d.majorantModel).eventually_ge_atTop 1]
      with Y hb hL
  intro s t ht hN
  change 1 ≤ L0 d Y at hL
  exact hb s t ht (L0 d Y) (by omega) hN

/-- the vector loss is eventually nonnegative.
-/
theorem memberOutBound_nonneg_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y in atTop, 0 ≤ memberOutBound d C Y := by
  filter_upwards [LambertDigits.Normality.Divergence.Exponential.ActiveParameters.memberOutBound_nonneg_eventually
    d.majorantModel hC] with Y hY
  exact mul_nonneg (Nat.cast_nonneg rank) hY

/-- the actual vector membership loss vanishes.
-/
theorem memberOutBound_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (memberOutBound d C) atTop (𝓝 0) := by
  change Tendsto (fun Y => (rank : ℝ) *
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.memberOutBound d.majorantModel C Y)
    atTop (𝓝 0)
  simpa only [mul_zero] using
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.memberOutBound_tendsto_zero
      d.majorantModel hC).const_mul (rank : ℝ)

/-- the sum of all actual centers has a
fixed logarithmic bound, hence is negligible against the word scale.
-/
theorem sum_center_le_six_rank_nu_eventually :
    ∀ᶠ Y in atTop, (∑ b : Fin rank, (center d Y b : ℝ)) ≤ 6 * rank * nu d Y := by
  filter_upwards [center_le_six_nu_eventually d] with Y hY
  have hh := sum_le_sum (s := (univ : Finset (Fin rank))) (fun b _ => hY b)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hh
  nlinarith only [hh]

/-- the membership loss is negligible even
after division by the central Poisson acceptance probability.
-/
theorem memberOutBound_div_varrho_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y => memberOutBound d C Y / varrho d Y) atTop (𝓝 0) := by
  simpa only [memberOutBound, mul_div_assoc, mul_zero] using
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.memberOutBound_div_varrho_tendsto_zero
      d.majorantModel hC).const_mul (rank : ℝ)

end LambertDigits.MultiValue.Model.Exponential.MembershipParameters
