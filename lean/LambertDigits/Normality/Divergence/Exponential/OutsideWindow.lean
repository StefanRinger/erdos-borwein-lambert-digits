import LambertDigits.Normality.Divergence.Exponential.BoundaryScales

/-!
# Actual outside-window moments at the divergent active scale

Only the classical reciprocal-prime theorem for all primes is used.
The active prime set itself is required to satisfy divergence alone.
-/

namespace LambertDigits.Normality.Divergence.Exponential.OutsideWindow

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open APMoments
open scoped Classical Topology
noncomputable section

/-- Paper: lem:Frest (Lemma F.3), the lower omitted prime window has an
elementary harmonic upper bound. -/
theorem primeReciprocalSum_le_log (D w : ℕ) :
    primeReciprocalSum D w ≤ 1 + log (w : ℝ) := by
  have hsub : middleWindow D w ⊆ smallPrimeWindow w := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    exact mem_smallPrimeWindow.mpr ⟨hpP, (mem_Ioc.mp hpI).2⟩
  calc
    _ ≤ ∑ p ∈ smallPrimeWindow w, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ smallPrimeWindow w, 1 / ((p : ℝ)-1) := by
      apply sum_le_sum
      intro p hp
      have hpr : (2 : ℝ) ≤ p := by
        exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ ≤ _ := smallPrime_reciprocal_le_log w

/-- Paper: lem:Frest (Lemma F.3), the upper omitted window is bounded by
the corresponding full-prime reciprocal sum. -/
theorem primeReciprocalSum_floor_le_primeWindow (z : ℝ) (X : ℕ) :
    primeReciprocalSum ⌊z⌋₊ (Nat.sqrt X) ≤ LambertDigits.Arithmetic.Model.primeWindow z (X : ℝ) := by
  have hsub : middleWindow ⌊z⌋₊ (Nat.sqrt X) ⊆
      X.primesLE.filter (fun p => z < (p : ℝ)) := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    obtain ⟨hpz, hpX⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hpX.trans (Nat.sqrt_le_self X), hpP⟩,
        Nat.lt_of_floor_lt hpz⟩
  simp only [primeReciprocalSum, LambertDigits.Arithmetic.Model.primeWindow, Nat.floor_natCast, one_div]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Paper: lem:Frest (Lemma F.3), the lower omitted window costs at most
thirteen times the logarithm of the actual active mass. -/
theorem lower_prime_window_le_eventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      primeReciprocalSum (d.dilationNat Y)
        ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊ ≤
          13 * d.activeNu (Y : ℝ) := by
  filter_upwards [(d.activeNu_tendsto.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with Y hnu
  change 1 ≤ d.activeNu (Y : ℝ) at hnu
  have hA := d.activeScale_ge_two (Y : ℝ)
  have hA0 := d.activeScale_pos (Y : ℝ)
  have hw : 0 < ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊ :=
    Nat.floor_pos.mpr (one_le_pow₀ (by linarith : 1 ≤ d.activeScale (Y : ℝ)))
  have hwr : (0 : ℝ) < ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊ :=
    Nat.cast_pos.mpr hw
  have hlog := log_le_log hwr (Nat.floor_le
    (by positivity : 0 ≤ d.activeScale (Y : ℝ) ^ (12 : ℕ)))
  rw [log_pow, ← d.activeNu_eq] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact (primeReciprocalSum_le_log _ _).trans (by linarith)

/-- Paper: par:orders, the actual upper prime boundary
has exactly the prescribed logarithmic displacement.
-/
theorem log_log_upper_eq {a : ℕ} (d : MStarDataDiv a) (Y : ℝ)
    (hN : 1 < d.activeSampleSize Y) :
    log (log (d.activeWindowUpper Y)) =
      log (log (d.activeSampleSize Y)) - 4 * d.activeNu Y := by
  have hN0 : 0 < d.activeSampleSize Y := lt_trans zero_lt_one hN
  have hA0 := d.activeScale_pos Y
  rw [d.activeWindowUpper_eq, Real.log_rpow hN0,
    Real.log_mul (inv_ne_zero (pow_ne_zero _ hA0.ne')) (Real.log_pos hN).ne',
    Real.log_inv, Real.log_pow, d.activeNu_eq]
  norm_num
  ring

/-- Paper: lem:Frest (Lemma F.3), the upper omitted window costs at most
six times the logarithm of the actual active mass. -/
theorem upper_prime_window_le_eventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      primeReciprocalSum ⌊d.activeWindowUpper (Y : ℝ)⌋₊
        (Nat.sqrt (3 * d.activeSampleSizeNat Y)) ≤
          6 * d.activeNu (Y : ℝ) := by
  obtain ⟨X₀, _hX₀, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  have hzLim := d.activeWindowUpper_tendsto.comp tendsto_natCast_atTop_atTop
  have hnuLim := d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop
  have hNLim := d.activeSampleSize_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hzLim.eventually_ge_atTop X₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      d.eventually_activeWindowUpper_le_scale,
    hnuLim.eventually_ge_atTop 1, hNLim.eventually_ge_atTop 3] with Y hz hzy hnu hN
  change X₀ ≤ d.activeWindowUpper (Y : ℝ) at hz
  change 1 ≤ d.activeNu (Y : ℝ) at hnu
  change 3 ≤ d.activeSampleSize (Y : ℝ) at hN
  have hN0 : 0 < d.activeSampleSize (Y : ℝ) := by linarith
  have hN1 : 1 < d.activeSampleSize (Y : ℝ) := by linarith
  have hyN : (Y : ℝ) ≤ d.activeSampleSize (Y : ℝ) :=
    LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) (Nat.cast_nonneg Y)
  have hz3 : d.activeWindowUpper (Y : ℝ) ≤
      3 * d.activeSampleSize (Y : ℝ) := by linarith
  have hPrime := (abs_le.mp (hM (d.activeWindowUpper (Y : ℝ))
    (3 * d.activeSampleSize (Y : ℝ)) hz hz3)).2
  rw [log_log_upper_eq d (Y : ℝ) hN1] at hPrime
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
  have hBound : LambertDigits.Arithmetic.Model.primeWindow (d.activeWindowUpper (Y : ℝ))
      ((3 * d.activeSampleSizeNat Y : ℕ) : ℝ) ≤ 6 * d.activeNu (Y : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, d.activeSampleSizeNat_cast]
    linarith
  exact (primeReciprocalSum_floor_le_primeWindow _ _).trans hBound

/-- Paper: lem:Frest (Lemma F.3), the actual AP outside moment is
at most twenty-one times the logarithm of the divergent active mass. -/
theorem outsideMoment_le_eventually {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      outsideMomentBound (d.dilationNat Y)
        ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊
        (d.activeWindowUpper (Y : ℝ))
        (d.activeSampleSizeNat Y) (d.modulusNat Y)
        (3 * d.activeSampleSizeNat Y) ≤ 21 * d.activeNu (Y : ℝ) := by
  filter_upwards [lower_prime_window_le_eventually d, upper_prime_window_le_eventually d,
    (BoundaryScales.outside_boundary_tendsto_zero d).eventually_le_const
      (by norm_num : (0 : ℝ) < 1),
    (d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with Y hlo hhi he hnu
  change 1 ≤ d.activeNu (Y : ℝ) at hnu
  unfold outsideMomentBound
  linarith

#check primeReciprocalSum_le_log
#check primeReciprocalSum_floor_le_primeWindow
#check lower_prime_window_le_eventually
#check log_log_upper_eq
#check upper_prime_window_le_eventually
#check outsideMoment_le_eventually
#print axioms primeReciprocalSum_le_log
#print axioms primeReciprocalSum_floor_le_primeWindow
#print axioms lower_prime_window_le_eventually
#print axioms log_log_upper_eq
#print axioms upper_prime_window_le_eventually
#print axioms outsideMoment_le_eventually

end
end LambertDigits.Normality.Divergence.Exponential.OutsideWindow
