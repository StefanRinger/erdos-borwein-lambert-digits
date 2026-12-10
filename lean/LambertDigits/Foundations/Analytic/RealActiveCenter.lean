import LambertDigits.Foundations.Analytic.RealActiveCutoff
import LambertDigits.Normality.Divergence.Exponential.OutsideWindow

/-! actual real common center. One full-prime Mertens witness is chosen
before all active data. Proof route from OutsideUniformCenter and
VarianceCenter, now entirely over Y:Real and the unchanged real N.
The original active window is used directly, with no Nat scale adapter.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the lower omitted prime
window has one absolute constant before every active datum and all real Y. -/
theorem realActiveLowerWindowUniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a),
      ∀ᶠ Y : ℝ in atTop,
        primeReciprocalSum (d.activeDilation Y) ⌊d.activeScale Y ^ (12 : ℕ)⌋₊ ≤
          d.activeNu Y + C := by
  obtain ⟨b, hb⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  let C := |b| + 1 + log 12
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a d
  let w : ℝ → ℕ := fun Y => ⌊d.activeScale Y ^ (12 : ℕ)⌋₊
  have hwNat : Tendsto w atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp d.activeScale_tendsto)
  have hwCast : Tendsto (fun Y : ℝ => (w Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwNat
  have hM := (hb.comp hwCast).eventually_le_const (by linarith : b < b + 1)
  filter_upwards [hM, hwCast.eventually_gt_atTop 1,
    d.activeNu_tendsto.eventually_ge_atTop 1] with Y hm hw hn
  have hpre : primeReciprocalSum (d.activeDilation Y) (w Y) ≤
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w Y) := by
    simpa only [primeReciprocalSum, one_div] using
      primeReciprocalSum_le_prefix (d.activeDilation Y) (w Y)
  have hprefix : PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w Y) =
      LambertDigits.Arithmetic.Model.primeReciprocal (w Y : ℝ) := by simp [LambertDigits.Arithmetic.Model.primeReciprocal]
  rw [hprefix] at hpre
  have hlog : log (w Y : ℝ) ≤ 12 * d.activeNu Y := by
    have hh := log_le_log (by linarith : (0 : ℝ) < w Y)
      (Nat.floor_le (pow_nonneg (d.activeScale_pos Y).le 12))
    rw [log_pow, ← d.activeNu_eq] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hn0 : 0 < d.activeNu Y := by linarith
  have hloglog := log_le_log (log_pos hw) hlog
  rw [log_mul (by norm_num : (12 : ℝ) ≠ 0) hn0.ne'] at hloglog
  have hlognu := log_le_self hn0.le
  dsimp only [Function.comp_def] at hm
  change primeReciprocalSum (d.activeDilation Y) (w Y) ≤ d.activeNu Y + C
  dsimp only [C]
  linarith [le_abs_self b]

/-- Paper: lem:rest, lem:var (Lemma F.2), the unchanged real upper
omitted window costs four nu plus two by full-prime Mertens. -/
theorem realActiveUpperWindowBound {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      LambertDigits.Arithmetic.Model.primeWindow (d.activeWindowUpper Y) (3 * d.activeSampleSize Y) ≤
        4 * d.activeNu Y + 2 := by
  obtain ⟨X₀, _hX₀, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  filter_upwards [d.activeWindowUpper_tendsto.eventually_ge_atTop X₀,
    d.eventually_activeWindowUpper_le_scale,
    d.activeSampleSize_tendsto.eventually_ge_atTop 3,
    eventually_ge_atTop (0 : ℝ)] with Y hz hzy hN hY
  have hN0 : 0 < d.activeSampleSize Y := by linarith
  have hN1 : 1 < d.activeSampleSize Y := by linarith
  have hyN : Y ≤ d.activeSampleSize Y :=
    LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) hY
  have hz3 : d.activeWindowUpper Y ≤ 3 * d.activeSampleSize Y := by linarith
  have hPrime := (abs_le.mp (hM (d.activeWindowUpper Y)
    (3 * d.activeSampleSize Y) hz hz3)).2
  rw [OutsideWindow.log_log_upper_eq d Y hN1] at hPrime
  have hLog3 : log (3 : ℝ) ≤ log (d.activeSampleSize Y) :=
    log_le_log (by norm_num) hN
  have hLogDouble : log (3 * d.activeSampleSize Y) ≤
      2 * log (d.activeSampleSize Y) := by
    rw [log_mul (by norm_num) hN0.ne']
    linarith
  have hLogLog : log (log (3 * d.activeSampleSize Y)) ≤
      log (log (d.activeSampleSize Y)) + 1 := by
    have hh := log_le_log (log_pos (by linarith :
      1 < 3 * d.activeSampleSize Y)) hLogDouble
    rw [log_mul (by norm_num) (log_pos hN1).ne'] at hh
    have htwo : log (2 : ℝ) ≤ 1 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    linarith
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual omitted
reciprocal mean has coefficient five with a single absolute constant,
chosen before the base, datum, real source scale, residue, and offset. -/
theorem realActiveOutsideCenterUniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a),
      ∀ᶠ Y : ℝ in atTop,
        realActiveVarianceMean d Y ≤ 5 * d.activeNu Y + C := by
  obtain ⟨C, hC, hlo⟩ := realActiveLowerWindowUniform
  refine ⟨C + 2, by linarith, ?_⟩
  intro a d
  filter_upwards [hlo d, realActiveUpperWindowBound d,
    d.activeSampleSize_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (0 : ℝ)] with Y hlo hhi hN hY
  let U := realActiveVariancePrimes d Y
  let w : ℕ := ⌊d.activeScale Y ^ (12 : ℕ)⌋₊
  have hcut := realVarianceCutLe hN
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ w)
    (fun p => 1 / (p : ℝ))
  have hsublo : U.filter (fun p => p ≤ w) ⊆ middleWindow (d.activeDilation Y) w := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr, hD, _, _⟩ := (mem_truncatedOutsidePrimes d (d.activeDilation Y)
      (d.activeWindowPrimes Y) (realVarianceCut (d.activeSampleSize Y)) p).mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hD, hpw⟩, hpr⟩
  have hsubhi : U.filter (fun p => ¬p ≤ w) ⊆
      (⌊3 * d.activeSampleSize Y⌋₊).primesLE.filter
        (fun p => d.activeWindowUpper Y < (p : ℝ)) := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr, _hD, hC, hact, hnot⟩ :=
      (mem_truncatedOutsidePrimes d (d.activeDilation Y) (d.activeWindowPrimes Y)
        (realVarianceCut (d.activeSampleSize Y)) p).mp hp
    have hlow : d.activeScale Y ^ (12 : ℕ) < (p : ℝ) :=
      Nat.lt_of_floor_lt (show w < p by omega)
    have hz : d.activeWindowUpper Y < (p : ℝ) := by
      by_contra hz
      apply hnot
      apply (d.mem_activeWindowPrimes hY p).mpr
      refine ⟨hpr, hact, hlow, ?_⟩
      simpa only [d.activeWindowUpper_eq] using le_of_not_gt hz
    have hpN : (p : ℝ) ≤ d.activeSampleSize Y :=
      (by exact_mod_cast hC : (p : ℝ) ≤ realVarianceCut (d.activeSampleSize Y)).trans hcut
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith), hpr⟩, hz⟩
  have hmean : realActiveVarianceMean d Y ≤
      primeReciprocalSum (d.activeDilation Y) w +
        LambertDigits.Arithmetic.Model.primeWindow (d.activeWindowUpper Y) (3 * d.activeSampleSize Y) := by
    change (∑ p ∈ U, 1 / (p : ℝ)) ≤ _
    rw [← hsplit]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg hsublo (fun _ _ _ => by positivity)
    · simpa only [LambertDigits.Arithmetic.Model.primeWindow, one_div] using
        (sum_le_sum_of_subset_of_nonneg hsubhi (fun _ _ _ => by positivity))
  change primeReciprocalSum (d.activeDilation Y) w ≤ d.activeNu Y + C at hlo
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual common center
has its exact half-unit rounding error at every real scale. -/
theorem realActiveVarianceCenterError {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    |realActiveVarianceMean d Y - (realActiveVarianceCenter d Y : ℝ)| ≤ 1 / 2 :=
  roundedCenter_error _

end LambertDigits.Foundations.Analytic
