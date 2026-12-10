import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PrimeWindowScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderBoundaryScales

/-! # The actual outside-count cost is logarithmic in nu

The lower omitted window is bounded by the elementary prime harmonic
bound; the upper window is the very same Mertens remainder window.
No growth estimate for the outside expectation is assumed.
-/

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments
open scoped Classical Topology
noncomputable section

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
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (mem_smallPrimeWindow.mp hp).1.two_le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ ≤ _ := smallPrime_reciprocal_le_log w

theorem primeReciprocalSum_floor_le_primeWindow (z : ℝ) (X : ℕ) :
    primeReciprocalSum ⌊z⌋₊ (Nat.sqrt X) ≤ LambertDigits.Arithmetic.Model.primeWindow z (X : ℝ) := by
  have hsub : middleWindow ⌊z⌋₊ (Nat.sqrt X) ⊆ X.primesLE.filter (fun p => z < (p : ℝ)) := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    obtain ⟨hpz, hpX⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpX.trans (Nat.sqrt_le_self X), hpP⟩,
      Nat.lt_of_floor_lt hpz⟩
  simp only [primeReciprocalSum, LambertDigits.Arithmetic.Model.primeWindow, Nat.floor_natCast, one_div]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem lower_prime_window_le_eventually :
    ∀ᶠ Y in atTop, primeReciprocalSum (D Y) (w Y) ≤ 13 * nu Y := by
  filter_upwards [w_tendsto.eventually_ge_atTop 1, lambda_tendsto.eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop 1] with Y hw hlam hn
  have hwr : (0 : ℝ) < w Y := by exact_mod_cast (show 0 < w Y by omega)
  have hlog := log_le_log hwr (Nat.floor_le (by positivity : 0 ≤ lambda Y ^ 12))
  rw [log_pow] at hlog
  change log (w Y : ℝ) ≤ 12 * nu Y at hlog
  exact (primeReciprocalSum_le_log (D Y) (w Y)).trans (by linarith)

theorem upper_prime_window_le_eventually :
    ∀ᶠ Y in atTop, primeReciprocalSum ⌊z Y⌋₊ (Nat.sqrt (3*N Y)) ≤ 6 * nu Y := by
  have hS := (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop).eventually
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_remainder_prime_window_distance
  filter_upwards [hS, nu_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)] with Y h hn hY
  have hz := z_eq_window_upper hY
  have hs : LambertDigits.Arithmetic.Model.primeWindow (z Y) ((3*N Y : ℕ) : ℝ) ≤ 6 * nu Y := by
    rw [hz, Nat.cast_mul, Nat.cast_ofNat, N_cast]
    have hh := (abs_le.mp h).2
    change LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.Arithmetic.Model.PaperParameter.windowUpper (Y : ℝ))
      (3*LambertDigits.Arithmetic.Model.PaperParameter.N (Y : ℝ)) - 4*nu Y ≤ 2 at hh
    linarith
  exact (primeReciprocalSum_floor_le_primeWindow (z Y) (3*N Y)).trans hs

theorem outsideMoment_le_eventually :
    ∀ᶠ Y in atTop, outsideMomentBound (D Y) (w Y) (z Y) (N Y) (Q Y) (3*N Y) ≤ 21 * nu Y := by
  filter_upwards [lower_prime_window_le_eventually, upper_prime_window_le_eventually,
    outside_boundary_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    nu_tendsto.eventually_ge_atTop 1] with Y hlo hhi he hn
  unfold outsideMomentBound
  linarith

#print axioms lower_prime_window_le_eventually
#print axioms upper_prime_window_le_eventually
#print axioms outsideMoment_le_eventually

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
