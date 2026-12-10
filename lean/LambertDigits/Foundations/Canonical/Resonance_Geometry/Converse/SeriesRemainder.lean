import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelPaper
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderBoundaryScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.IndependentFoundation.EntropyTransfer.ProfileCommonCeilingTail
import LambertDigits.Foundations.Canonical.Resonance_Geometry.GrowthWitness

/-! # Actual signed common tails at the literal Section cutoff

A fixed padding of the auxiliary word threshold absorbs the exceptional
constant C0. The actual truncation cutoff remains ell+ceil(4 lambda/(eta log B)).
No varying threshold is substituted into a fixed-threshold limit theorem.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

def TailExponent {a : ℕ} (d : MStarData a) (eta : ℝ) : Prop :=
  0 < eta ∧ eta ≤ 1 ∧ (d.majorantBase : ℝ) ^ eta ≤ 3 / 2

theorem exists_tailExponent {a : ℕ} (d : MStarData a) : ∃ eta, TailExponent d eta := by
  obtain ⟨eta, hpos, hone, hsmall, _⟩ := LambertDigits.Resonance.Geometry.exists_absoluteTail_growth_exponent d
  exact ⟨eta, hpos, hone, hsmall⟩

namespace ExponentialParameters

theorem lambda_eq_profile (Y : ℕ) : lambda Y = profileTailLogLog Y := rfl

theorem ell_div_Y_tendsto_zero :
    Tendsto (fun Y => (ell Y : ℝ) / Y) atTop (𝓝 0) := by
  have hlim := LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop)
  apply squeeze_zero' (Eventually.of_forall (fun Y => by positivity)) _ hlim
  exact Eventually.of_forall (fun Y =>
    div_le_div_of_nonneg_right (Nat.floor_le (sq_nonneg (lambda Y))) (Nat.cast_nonneg Y))

theorem Q_le_exp_polynomial_eventually :
    ∀ᶠ Y in atTop, (Q Y : ℝ) ≤ exp (2 * lambda Y ^ 2) := by
  filter_upwards [D_tendsto.eventually_ge_atTop 2, D_le_quarter_lambda_eventually,
    lambda_tendsto.eventually_ge_atTop 0] with Y hD hDlambda hlambda
  have hlog := log_dilationCRTModulus_le hD
  have hbound : log (Q Y : ℝ) ≤ 2 * lambda Y ^ 2 :=
    hlog.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (D Y : ℝ) ≤ lambda Y) 2)
      (by norm_num))
  simpa only [exp_log (Nat.cast_pos.mpr (Q_pos Y))] using exp_le_exp.mpr hbound

theorem padded_tail_gap_eventually {eta : ℝ} {B : ℕ}
    (heta : 0 < eta) (hB : 2 ≤ B) (padding : ℕ) :
    ∀ᶠ Y in atTop, ell Y + padding ≤ J eta B Y ∧
      (tailFactor eta B / 2) * profileTailLogLog Y ≤
        ((J eta B Y - (ell Y + padding) : ℕ) : ℝ) := by
  have hC := tailFactor_pos heta hB
  filter_upwards [lambda_tendsto.eventually_ge_atTop
    ((padding : ℝ) / (tailFactor eta B / 2)), lambda_tendsto.eventually_ge_atTop 0]
    with Y hlambda hlambda0
  have hhalf : 0 < tailFactor eta B / 2 := by positivity
  have hpad : (padding : ℝ) ≤ (tailFactor eta B / 2) * lambda Y := by
    have h := (div_le_iff₀ hhalf).mp hlambda
    nlinarith
  have hceil : tailFactor eta B * lambda Y ≤ (H0 eta B Y : ℝ) := Nat.le_ceil _
  have hpadR : (padding : ℝ) ≤ H0 eta B Y := by nlinarith
  have hpadN : padding ≤ H0 eta B Y := by exact_mod_cast hpadR
  refine ⟨by dsimp only [J]; omega, ?_⟩
  rw [J, Nat.add_sub_add_left, Nat.cast_sub hpadN, ← lambda_eq_profile]
  nlinarith

theorem profile_padded_common_tail_tendsto_zero {a B : ℕ} (d : MStarData a)
    {eta : ℝ} (heta : TailExponent d eta) (hB : 2 ≤ B) (padding : ℕ) :
    Tendsto (fun Y => averageAPBadProbability
      (fun _ n => profileCommonTailEvent d.majorantProfile B (D Y) (ell Y + padding)
        (J eta B Y) n) (N Y) (Q Y)) atTop (𝓝 0) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlog : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hrate : 1 < (tailFactor eta B / 2) * log ((B : ℝ) ^ eta) := by
    rw [log_rpow hB0]
    unfold tailFactor
    have he : (4 / (eta * log (B : ℝ)) / 2) * (eta * log (B : ℝ)) = 2 := by
      field_simp [heta.1.ne', hlog.ne']
      <;> ring
    rw [he]
    norm_num
  have hD : ∀ᶠ Y in atTop, (D Y : ℝ) ≤ 1 * profileTailLogLog Y ^ 1 := by
    filter_upwards [D_le_quarter_lambda_eventually, lambda_tendsto.eventually_ge_atTop 0]
      with Y hD hlambda
    simpa only [one_mul, pow_one, ← lambda_eq_profile] using
      (show (D Y : ℝ) ≤ lambda Y by linarith)
  have hJ : ∀ᶠ Y in atTop, ((J eta B Y + 2 : ℕ) : ℝ) ≤
      3 * profileTailLogLog Y ^ 2 := by
    filter_upwards [J_add_one_le_two_lambda_sq_eventually heta.1 hB,
      lambda_tendsto.eventually_ge_atTop 1] with Y hJ hlambda
    rw [← lambda_eq_profile]
    push_cast
    nlinarith
  have hgap := padded_tail_gap_eventually heta.1 hB padding
  have hh := averageAPBadProbability_profileCommonTail_tendsto_zero
    d.majorantProfile d.majorantProfile_zero heta.1 heta.2.1
    (C := 1) (A := (d.majorantBase : ℝ)) (by norm_num) (Nat.cast_nonneg _)
    (by simpa only [d.majorantProfile_one] using heta.2.2.trans (by norm_num : (3 / 2 : ℝ) ≤ 2))
    heta.2.2
    (by intro v hv; simp only [MStarData.majorantProfile, Nat.cast_pow, one_mul, le_refl])
    hB D (fun Y => ell Y + padding) (J eta B) Q
    (CT := tailFactor eta B / 2) (CD := 1) (CJ := 3) (CQ := 2)
    (by norm_num) (by norm_num) hrate 1 2 2
    (Eventually.of_forall (fun Y => D_pos Y)) (Eventually.of_forall Q_pos)
    hD hJ (hgap.mono (fun _ h => h.1)) (hgap.mono (fun _ h => h.2))
    (by simpa only [lambda_eq_profile] using Q_le_exp_polynomial_eventually)
  exact hh

end ExponentialParameters

def chosenTailExponent {a : ℕ} (d : MStarData a) : ℝ :=
  Classical.choose (exists_tailExponent d)

theorem chosenTailExponent_valid {a : ℕ} (d : MStarData a) :
    TailExponent d (chosenTailExponent d) := Classical.choose_spec (exists_tailExponent d)

def tailWordPadding {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B) : ℕ :=
  Classical.choose (pow_unbounded_of_one_lt d.C₀
    (by exact_mod_cast (show 1 < B by omega) : (1 : ℝ) < B))

theorem tailWordPadding_bound {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B) :
    d.C₀ ≤ (B : ℝ) ^ tailWordPadding d hB :=
  (Classical.choose_spec (pow_unbounded_of_one_lt d.C₀
    (by exact_mod_cast (show 1 < B by omega) : (1 : ℝ) < B))).le

def actualCommonTailEvent {a : ℕ} (d : MStarData a) (B : ℕ) (eta : ℝ)
    (Y n : ℕ) : Prop :=
  ∃ r : ↥(Ioc (ExponentialParameters.D Y / 2) (ExponentialParameters.D Y)),
    1 / (B : ℝ) ^ ExponentialParameters.ell Y ≤
      |signedSeriesFarTail d.coeff B (ceilIndex (r : ℕ) n) (ExponentialParameters.J eta B Y)|

theorem actualCommonTailEvent_good {a B : ℕ} (d : MStarData a) (eta : ℝ)
    (Y n : ℕ) (hgood : ¬actualCommonTailEvent d B eta Y n)
    (r : ↥(Ioc (ExponentialParameters.D Y / 2) (ExponentialParameters.D Y))) :
    |signedSeriesFarTail d.coeff B (ceilIndex (r : ℕ) n) (ExponentialParameters.J eta B Y)| <
      1 / (B : ℝ) ^ ExponentialParameters.ell Y := by
  exact lt_of_not_ge (fun h => hgood ⟨r, h⟩)

theorem actualCommonTailEvent_subset_profile {a B : ℕ}
    (d : MStarData a) (hB : 2 ≤ B) (eta : ℝ) (Y n : ℕ) :
    actualCommonTailEvent d B eta Y n →
      profileCommonTailEvent d.majorantProfile B (ExponentialParameters.D Y)
        (ExponentialParameters.ell Y + tailWordPadding d hB)
          (ExponentialParameters.J eta B Y) n := by
  rintro ⟨r, hr⟩
  by_contra hgood
  have hb : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hg : IsMStar a d.coeff := ⟨d, fun _ _ => rfl⟩
  have hmajor := profileCommonTailEvent_good d.majorantProfile (by omega : 0 < B) hgood r
  have hbound : |signedSeriesFarTail d.coeff B (ceilIndex (r : ℕ) n)
        (ExponentialParameters.J eta B Y)| ≤ d.C₀ * aSeriesFarTail
          (profileProduct d.majorantProfile) B (ceilIndex (r : ℕ) n)
            (ExponentialParameters.J eta B Y) := by
    rw [signedFarTail_eq]
    exact (abs_signedFarTail_le hB hg _ _).trans
      (absoluteFarTail_le_profile d (fun _ _ => rfl) hB _ _)
  have hsmall := mul_lt_mul_of_pos_left hmajor d.C₀_pos
  have hlast : d.C₀ * (1 / (B : ℝ) ^ (ExponentialParameters.ell Y + tailWordPadding d hB)) ≤
      1 / (B : ℝ) ^ ExponentialParameters.ell Y := by
    calc
      _ ≤ (B : ℝ) ^ tailWordPadding d hB *
          (1 / (B : ℝ) ^ (ExponentialParameters.ell Y + tailWordPadding d hB)) :=
        mul_le_mul_of_nonneg_right (tailWordPadding_bound d hB) (by positivity)
      _ = _ := by rw [pow_add]; field_simp [ne_of_gt hb]
  exact (not_lt_of_ge hr) (hbound.trans_lt (hsmall.trans_le hlast))

theorem averageAPBadProbability_mono (E F : ℕ → ℕ → Prop) (N Q : ℕ)
    (hEF : ∀ s n, E s n → F s n) :
    averageAPBadProbability E N Q ≤ averageAPBadProbability F N Q := by
  unfold averageAPBadProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  apply sum_le_sum
  intro s hs
  unfold apMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro n hn
  by_cases he : E s n
  · rw [if_pos he, if_pos (hEF s n he)]
  · rw [if_neg he]
    split_ifs <;> norm_num

theorem actualCommonTailEvent_tendsto_zero {a B : ℕ}
    (d : MStarData a) {eta : ℝ} (heta : TailExponent d eta) (hB : 2 ≤ B) :
    Tendsto (fun Y => averageAPBadProbability (fun _ n => actualCommonTailEvent d B eta Y n)
      (ExponentialParameters.N Y) (ExponentialParameters.Q Y)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _
    (ExponentialParameters.profile_padded_common_tail_tendsto_zero d heta hB (tailWordPadding d hB))
  · exact Eventually.of_forall (fun Y => by
      unfold averageAPBadProbability
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro s hs
      exact apMean_nonneg (fun n hn => by split_ifs <;> norm_num))
  · exact Eventually.of_forall (fun Y => averageAPBadProbability_mono _ _ _ _
      (fun s n => actualCommonTailEvent_subset_profile d hB eta Y n))

#print axioms exists_tailExponent
#print axioms ExponentialParameters.padded_tail_gap_eventually
#print axioms ExponentialParameters.profile_padded_common_tail_tendsto_zero
#print axioms actualCommonTailEvent_subset_profile
#print axioms actualCommonTailEvent_tendsto_zero

end LambertDigits.Resonance.Geometry.Converse
