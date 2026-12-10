import LambertDigits.Normality.Divergence.Exponential.VarianceScales

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments PaperVariance LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: lem:var (Lemma F.2), the lower omitted window has the
sharper logarithmic bound needed for the literal coefficient five. -/
theorem lower_prime_window_sharp_eventually :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop,
      primeReciprocalSum (D d Y) (w d Y) ≤ nu d Y + C := by
  obtain ⟨b, hb⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  let C := |b| + 1 + log 12
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hwNat : Tendsto (w d) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp (lambda_tendsto d))
  have hwCast : Tendsto (fun Y => (w d Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwNat
  have hM := (hb.comp hwCast).eventually_le_const (by linarith : b < b + 1)
  filter_upwards [hM, hwCast.eventually_gt_atTop 1,
    (lambda_tendsto d).eventually_gt_atTop 0,
    (nu_tendsto d).eventually_ge_atTop 1] with Y hm hw hl hn
  have hpre : primeReciprocalSum (D d Y) (w d Y) ≤
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w d Y) := by
    simpa only [primeReciprocalSum, one_div] using
      primeReciprocalSum_le_prefix (D d Y) (w d Y)
  have hprefix : PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w d Y) =
      LambertDigits.Arithmetic.Model.primeReciprocal (w d Y : ℝ) := by simp [LambertDigits.Arithmetic.Model.primeReciprocal]
  rw [hprefix] at hpre
  have hlog : log (w d Y : ℝ) ≤ 12 * nu d Y := by
    have hh := log_le_log (by linarith : (0 : ℝ) < w d Y)
      (Nat.floor_le (by positivity : 0 ≤ lambda d Y ^ 12))
    simpa only [log_pow, nu, Nat.cast_ofNat] using hh
  have hn0 : 0 < nu d Y := by linarith
  have hloglog := log_le_log (log_pos hw) hlog
  rw [log_mul (by norm_num : (12 : ℝ) ≠ 0) hn0.ne'] at hloglog
  have hlognu := log_le_self hn0.le
  dsimp [Function.comp_def] at hm
  dsimp [C]
  linarith [le_abs_self b]

/-- Paper: lem:var (Lemma F.2), full-prime Mertens controls the actual
upper omitted window with displacement four times nu. -/
theorem full_upper_window_le_eventually :
    ∀ᶠ Y in atTop,
      LambertDigits.Arithmetic.Model.primeWindow (z d Y) ((3 * N d Y : ℕ) : ℝ) ≤ 4 * nu d Y + 2 := by
  obtain ⟨X₀, _hX₀, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  have hzLim := d.activeWindowUpper_tendsto.comp tendsto_natCast_atTop_atTop
  have hNLim := d.activeSampleSize_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hzLim.eventually_ge_atTop X₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      d.eventually_activeWindowUpper_le_scale,
    hNLim.eventually_ge_atTop 3] with Y hz hzy hN
  change X₀ ≤ d.activeWindowUpper (Y : ℝ) at hz
  change 3 ≤ d.activeSampleSize (Y : ℝ) at hN
  have hN0 : 0 < d.activeSampleSize (Y : ℝ) := by linarith
  have hN1 : 1 < d.activeSampleSize (Y : ℝ) := by linarith
  have hyN : (Y : ℝ) ≤ d.activeSampleSize (Y : ℝ) :=
    LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) (Nat.cast_nonneg Y)
  have hz3 : d.activeWindowUpper (Y : ℝ) ≤
      3 * d.activeSampleSize (Y : ℝ) := by linarith
  have hPrime := (abs_le.mp (hM (d.activeWindowUpper (Y : ℝ))
    (3 * d.activeSampleSize (Y : ℝ)) hz hz3)).2
  rw [OutsideWindow.log_log_upper_eq d (Y : ℝ) hN1] at hPrime
  have hLog3 : log (3 : ℝ) ≤ log (d.activeSampleSize (Y : ℝ)) :=
    log_le_log (by norm_num) hN
  have hLogDouble : log (3 * d.activeSampleSize (Y : ℝ)) ≤
      2 * log (d.activeSampleSize (Y : ℝ)) := by
    rw [log_mul (by norm_num) hN0.ne']
    linarith
  have hLogLog : log (log (3 * d.activeSampleSize (Y : ℝ))) ≤
      log (log (d.activeSampleSize (Y : ℝ))) + 1 := by
    have h := log_le_log (log_pos (by linarith :
      1 < 3 * d.activeSampleSize (Y : ℝ))) hLogDouble
    rw [log_mul (by norm_num) (log_pos hN1).ne'] at h
    have htwo : log (2 : ℝ) ≤ 1 := by
      have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    linarith
  rw [Nat.cast_mul, Nat.cast_ofNat, N_cast, nu_eq]
  change LambertDigits.Arithmetic.Model.primeWindow (d.activeWindowUpper (Y : ℝ))
    (3 * d.activeSampleSize (Y : ℝ)) ≤ 4 * d.activeNu (Y : ℝ) + 2
  linarith

/-- Paper: lem:var (Lemma F.2), the actual deterministic center has
the literal coefficient five, with no active-density assumption. -/
theorem sigma_le_eventually :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop, sigma d Y ≤ 5 * nu d Y + C := by
  obtain ⟨C, hC, hlo⟩ := lower_prime_window_sharp_eventually d
  refine ⟨C + 2, by linarith, ?_⟩
  filter_upwards [hlo, full_upper_window_le_eventually d,
    varianceCut_le_N_eventually d] with Y hlo hhi hcut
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

/-- Paper: lem:var (Lemma F.2), the literal center is rounded with error at most a half. -/
theorem vbar_error (Y : ℕ) : |sigma d Y - (vbar d Y : ℝ)| ≤ 1 / 2 :=
  roundedCenter_error _

/-- Paper: lem:var (Lemma F.2), the actual common center is nonnegative. -/
theorem vbar_nonneg (Y : ℕ) : 0 ≤ vbar d Y := by
  apply Int.floor_nonneg.mpr
  have hh := reciprocalMean_nonneg (variancePrimes d Y)
  change 0 ≤ sigma d Y at hh
  linarith

/-- Paper: lem:var (Lemma F.2), the common center satisfies the literal six-nu bound. -/
theorem vbar_le_six_nu_eventually :
    ∀ᶠ Y in atTop, (vbar d Y : ℝ) ≤ 6 * nu d Y := by
  obtain ⟨C, _hC, hbound⟩ := sigma_le_eventually d
  filter_upwards [hbound, (nu_tendsto d).eventually_ge_atTop (C + 1)] with Y hs hn
  have he := (abs_le.mp (vbar_error d Y)).1
  linarith

#check lower_prime_window_sharp_eventually
#print axioms lower_prime_window_sharp_eventually
#check full_upper_window_le_eventually
#print axioms full_upper_window_le_eventually
#check sigma_le_eventually
#print axioms sigma_le_eventually
#check vbar_error
#print axioms vbar_error
#check vbar_nonneg
#print axioms vbar_nonneg
#check vbar_le_six_nu_eventually
#print axioms vbar_le_six_nu_eventually

end
end LambertDigits.Normality.Divergence.Exponential.ActiveParameters
