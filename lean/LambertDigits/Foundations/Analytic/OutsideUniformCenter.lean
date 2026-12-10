import LambertDigits.Normality.Divergence.Exponential.VarianceCenter

/-! The same full-prime Mertens witness is
chosen once before every active datum. The proof uses
LambertDigits.Normality.Divergence.Exponential.VarianceCenter.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), one absolute lower-window
constant chosen before the base and every actual active datum.
Only the eventual threshold may depend on the datum.
Source declaration: ActiveParameters.lower_prime_window_sharp_eventually. -/
theorem activeLowerWindowUniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a),
      ∀ᶠ Y : ℕ in atTop,
        primeReciprocalSum (D d Y) (w d Y) ≤ nu d Y + C := by
  obtain ⟨b, hb⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  let C := |b| + 1 + log 12
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a d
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

/-- Paper: lem:rest, lem:var (Lemma F.2), the literal coefficient five
with one absolute constant before every active datum; sigma remains the
actual cube-root reciprocal sum independent of source residue and offset.
Source declaration: ActiveParameters.sigma_le_eventually. -/
theorem activeOutsideCenterUniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a),
      ∀ᶠ Y : ℕ in atTop, sigma d Y ≤ 5 * nu d Y + C := by
  obtain ⟨C, hC, hlo⟩ := activeLowerWindowUniform
  refine ⟨C + 2, by linarith, ?_⟩
  intro a d
  filter_upwards [hlo d, full_upper_window_le_eventually d,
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

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.activeLowerWindowUniform
#print axioms LambertDigits.Foundations.Analytic.activeOutsideCenterUniform
