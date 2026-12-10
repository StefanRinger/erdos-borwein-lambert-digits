import LambertDigits.Digits.Foundation.Vendored.Prime.MertensSecond
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded

/-! # Absolute reciprocal-prime bounds

The constants `B₀` and `C_M` preceding Lemma are derived from the unchanged
vendored Mertens-II theorem. They are absolute: no progression modulus, residue,
arithmetic function or frequency parameter occurs before their existential quantifiers.
-/

open Finset Real
open PrimeGapNormality.Prime

namespace LambertDigits.Averages

/-- Reciprocal-prime mass up to a real cutoff, as used in Lemma and Proposition.
-/
noncomputable def primeReciprocalMass (x : ℝ) : ℝ :=
  mertensPrimeReciprocalSum ⌊x⌋₊

/-- Explicit finite-sum form of the real-cutoff reciprocal-prime mass. -/
theorem primeReciprocalMass_eq_sum (x : ℝ) :
    primeReciprocalMass x = ∑ p ∈ (⌊x⌋₊).primesLE, (1 : ℝ) / p := by
  simp [primeReciprocalMass, mertensPrimeReciprocalSum, one_div]

/-- The natural-cutoff Mertens-II error is globally bounded. -/
theorem exists_abs_mertensNat_error_le :
    ∃ C : ℝ, ∀ n : ℕ,
      |mertensPrimeReciprocalSum n - log (log n)| ≤ C := by
  obtain ⟨b, hb⟩ := exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hb).exists_norm_le
  refine ⟨C, fun n => ?_⟩
  simpa only [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩

/-- Replacing a real cutoff at least two by its floor changes `log log` by at most `log 2`. -/
theorem log_log_floor_bounds {x : ℝ} (hx : 2 ≤ x) :
    log (log (⌊x⌋₊ : ℝ)) ≤ log (log x) ∧
      log (log x) ≤ log (log (⌊x⌋₊ : ℝ)) + log 2 := by
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn' : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxnext : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxpow : x ≤ (⌊x⌋₊ : ℝ) ^ 2 := by nlinarith
  have hnlog : 0 < log (⌊x⌋₊ : ℝ) := log_pos (by linarith)
  constructor
  · exact log_le_log hnlog (log_le_log (by linarith) hnx)
  · calc log (log x) ≤ log (log ((⌊x⌋₊ : ℝ) ^ 2)) :=
          log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hxpow)
      _ = log (log (⌊x⌋₊ : ℝ)) + log 2 := by
          rw [log_pow, log_mul (by norm_num) hnlog.ne']
          ring

/-- Absolute real-cutoff Mertens error, uniform for every cutoff at least two. -/
theorem exists_abs_primeReciprocalMass_error_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalMass x - log (log x)| ≤ C := by
  obtain ⟨K, hK⟩ := exists_abs_mertensNat_error_le
  refine ⟨|K| + log 2 + 1, ?_, ?_⟩
  · have := log_pos one_lt_two
    have := abs_nonneg K
    linarith
  · intro x hx
    have hnat := hK ⌊x⌋₊
    have hfloor := log_log_floor_bounds hx
    rw [abs_le] at hnat ⊢
    dsimp only [primeReciprocalMass]
    have hKabs := le_abs_self K
    have hlog := log_pos one_lt_two
    constructor <;> linarith [hnat.1, hnat.2, hfloor.1, hfloor.2]

/-- An absolute Mertens error controls every real-cutoff reciprocal-prime band. -/
theorem primeReciprocalMass_sub_le {C : ℝ}
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalMass x - log (log x)| ≤ C)
    {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    primeReciprocalMass b - primeReciprocalMass a ≤
      log (log b) - log (log a) + 2 * C := by
  have ha' := (abs_le.mp (hC a ha)).1
  have hb' := (abs_le.mp (hC b hb)).2
  linarith

/-- The absolute constants `B₀ ≥ 2` and `C_M ≥ 1` used in Lemma exist.
-/
theorem exists_mertensConstants :
    ∃ B₀ C_M : ℝ, 2 ≤ B₀ ∧ 1 ≤ C_M ∧
      (∀ t : ℝ, 2 ≤ t → primeReciprocalMass (t ^ 2) - primeReciprocalMass t ≤ B₀) ∧
      (∀ t : ℝ, 3 ≤ t → primeReciprocalMass t ≤ log (log t) + C_M) := by
  obtain ⟨C, hC1, hC⟩ := exists_abs_primeReciprocalMass_error_le
  refine ⟨max 2 (log 2 + 2 * C), C, le_max_left _ _, hC1, ?_, ?_⟩
  · intro t ht
    have h := primeReciprocalMass_sub_le hC ht (by nlinarith : 2 ≤ t ^ 2)
    have hlog : 0 < log t := log_pos (by linarith)
    rw [log_pow, log_mul (by norm_num) hlog.ne'] at h
    norm_num only [Nat.cast_ofNat] at h
    exact (by linarith : primeReciprocalMass (t ^ 2) - primeReciprocalMass t ≤
      log 2 + 2 * C).trans (le_max_right _ _)
  · intro t ht
    have h := (abs_le.mp (hC t (by linarith))).2
    linarith

end LambertDigits.Averages
