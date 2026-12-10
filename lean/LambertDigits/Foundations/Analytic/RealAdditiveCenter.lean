import LambertDigits.Foundations.Analytic.RealAdditiveCutoff

/-! literal real additive center. Both omitted windows use the literal
additive lambda=loglogY. The full-prime Mertens witness gives an absolute
constant; no active-density or rounded-scale replacement is present.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the true additive lower
omitted window costs nu plus one absolute constant over real scales. -/
theorem realAdditiveLowerWindowBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
      primeReciprocalSum (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
        ⌊LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ (12 : ℕ)⌋₊ ≤
          LambertDigits.Arithmetic.Model.PaperParameter.nu Y + C := by
  obtain ⟨b, hb⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  let C := |b| + 1 + log 12
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  let w : ℝ → ℕ := fun Y => ⌊LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ (12 : ℕ)⌋₊
  have hwNat : Tendsto w atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
        LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto)
  have hwCast : Tendsto (fun Y : ℝ => (w Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwNat
  have hM := (hb.comp hwCast).eventually_le_const (by linarith : b < b + 1)
  filter_upwards [hM, hwCast.eventually_gt_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 0]
      with Y hm hw hn hlam
  have hpre : primeReciprocalSum (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (w Y) ≤
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w Y) := by
    simpa only [primeReciprocalSum, one_div] using
      primeReciprocalSum_le_prefix (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (w Y)
  have hprefix : PrimeGapNormality.Prime.mertensPrimeReciprocalSum (w Y) =
      LambertDigits.Arithmetic.Model.primeReciprocal (w Y : ℝ) := by simp [LambertDigits.Arithmetic.Model.primeReciprocal]
  rw [hprefix] at hpre
  have hlog : log (w Y : ℝ) ≤ 12 * LambertDigits.Arithmetic.Model.PaperParameter.nu Y := by
    have hh := log_le_log (by linarith : (0 : ℝ) < w Y)
      (Nat.floor_le (pow_nonneg hlam 12))
    rw [log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hn0 : 0 < LambertDigits.Arithmetic.Model.PaperParameter.nu Y := by linarith
  have hloglog := log_le_log (log_pos hw) hlog
  rw [log_mul (by norm_num : (12 : ℝ) ≠ 0) hn0.ne'] at hloglog
  have hlognu := log_le_self hn0.le
  dsimp only [Function.comp_def] at hm
  change primeReciprocalSum (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (w Y) ≤
    LambertDigits.Arithmetic.Model.PaperParameter.nu Y + C
  dsimp only [C]
  linarith [le_abs_self b]

/-- Paper: lem:rest, lem:var (Lemma F.2), the upper omitted window
is evaluated at the literal real rpow endpoint, with error at most two. -/
theorem realAdditiveUpperWindowBound :
    ∀ᶠ Y : ℝ in atTop,
      LambertDigits.Arithmetic.Model.primeWindow
        (LambertDigits.Arithmetic.Model.PaperParameter.N Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹))
        (3 * LambertDigits.Arithmetic.Model.PaperParameter.N Y) ≤ 4 * LambertDigits.Arithmetic.Model.PaperParameter.nu Y + 2 := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.eventually_remainder_prime_window_distance,
    eventually_gt_atTop (0 : ℝ)] with Y hM hY
  have hh := (abs_le.mp hM).2
  rw [LambertDigits.Arithmetic.Model.PaperParameter.window_upper_eq_mean_upper_bound hY] at hh
  change LambertDigits.Arithmetic.Model.primeWindow
    (LambertDigits.Arithmetic.Model.PaperParameter.N Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹))
    (3 * LambertDigits.Arithmetic.Model.PaperParameter.N Y) - 4 * LambertDigits.Arithmetic.Model.PaperParameter.nu Y ≤ 2 at hh
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the true common additive
reciprocal center has coefficient five with an absolute constant. -/
theorem realAdditiveOutsideCenterBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
      realAdditiveVarianceMean Y ≤ 5 * LambertDigits.Arithmetic.Model.PaperParameter.nu Y + C := by
  obtain ⟨C, hC, hlo⟩ := realAdditiveLowerWindowBound
  refine ⟨C + 2, by linarith, ?_⟩
  filter_upwards [hlo, realAdditiveUpperWindowBound,
    LambertDigits.Arithmetic.Model.PaperParameter.N_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with Y hlo hhi hN hY
  let U := realAdditiveVariancePrimes Y
  let w : ℕ := ⌊LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ (12 : ℕ)⌋₊
  have hcut := realVarianceCutLe hN
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ w)
    (fun p => 1 / (p : ℝ))
  have hsublo : U.filter (fun p => p ≤ w) ⊆
      middleWindow (LambertDigits.Arithmetic.Model.PaperParameter.D Y) w := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr, hD, _, _⟩ := (mem_truncatedOutsidePrimes additivePrimeCountData
      (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
      (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y)) p).mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hD, hpw⟩, hpr⟩
  have hsubhi : U.filter (fun p => ¬p ≤ w) ⊆
      (⌊3 * LambertDigits.Arithmetic.Model.PaperParameter.N Y⌋₊).primesLE.filter
        (fun p => LambertDigits.Arithmetic.Model.PaperParameter.N Y ^
          ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹) < (p : ℝ)) := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpr, _hD, hC, _hact, hnot⟩ :=
      (mem_truncatedOutsidePrimes additivePrimeCountData
        (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
        (realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y)) p).mp hp
    have hlow : LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ (12 : ℕ) < (p : ℝ) :=
      Nat.lt_of_floor_lt (show w < p by omega)
    have hz : LambertDigits.Arithmetic.Model.PaperParameter.N Y ^
        ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹) < (p : ℝ) := by
      by_contra hz
      apply hnot
      exact (realAdditiveWindowMembership hY p).mpr ⟨hpr, hlow, le_of_not_gt hz⟩
    have hpN : (p : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.N Y :=
      (by exact_mod_cast hC : (p : ℝ) ≤
        realVarianceCut (LambertDigits.Arithmetic.Model.PaperParameter.N Y)).trans hcut
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith), hpr⟩, hz⟩
  have hmean : realAdditiveVarianceMean Y ≤
      primeReciprocalSum (LambertDigits.Arithmetic.Model.PaperParameter.D Y) w +
        LambertDigits.Arithmetic.Model.primeWindow
          (LambertDigits.Arithmetic.Model.PaperParameter.N Y ^ ((LambertDigits.Arithmetic.Model.PaperParameter.lambda Y ^ 4)⁻¹))
          (3 * LambertDigits.Arithmetic.Model.PaperParameter.N Y) := by
    change (∑ p ∈ U, 1 / (p : ℝ)) ≤ _
    rw [← hsplit]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg hsublo (fun _ _ _ => by positivity)
    · simpa only [LambertDigits.Arithmetic.Model.primeWindow, one_div] using
        (sum_le_sum_of_subset_of_nonneg hsubhi (fun _ _ _ => by positivity))
  change primeReciprocalSum (LambertDigits.Arithmetic.Model.PaperParameter.D Y) w ≤
    LambertDigits.Arithmetic.Model.PaperParameter.nu Y + C at hlo
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the prescribed common
additive center has the same exact half-unit rounding error. -/
theorem realAdditiveVarianceCenterError (Y : ℝ) :
    |realAdditiveVarianceMean Y - (realAdditiveVarianceCenter Y : ℝ)| ≤ 1 / 2 :=
  roundedCenter_error _

end LambertDigits.Foundations.Analytic
