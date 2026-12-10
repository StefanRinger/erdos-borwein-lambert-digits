import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.Parameters

/-!
# Frequency accuracy and the enlarged Fejér multiplier

The explicit accuracy `2TF+4` makes the band-CRT error smaller than the finite
frequency budget. The Fejér multiplier `C=D` eventually satisfies its required
first-moment inequality, while keeping `F≤D²`.
-/

open Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- The frequency-box cardinality is dominated by an elementary power of four.
-/
theorem frequency_card_le_four_pow (T F : ℕ) : (2 * F) ^ T ≤ 4 ^ (2 * T * F) := by
  have hbase : 2 * F ≤ 4 ^ (2 * F) :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by norm_num) _)
  have h := Nat.pow_le_pow_left hbase T
  rw [← pow_mul] at h
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- The enlarged integer accuracy leaves the full `1/512` frequency margin
used in Proposition.
-/
theorem band_accuracy_error_le (T F : ℕ) (hF : 0 < F) {G : ℝ} (hG : 1 ≤ G) :
    2 * (4 : ℝ) ^ (-(G + (2 * T * F + 4 : ℕ))) ≤
      1 / (512 * ((2 * F : ℕ) : ℝ) ^ T) := by
  have hnat : 1024 * (2 * F) ^ T ≤ 4 ^ (2 * T * F + 5) := by
    rw [pow_add]
    norm_num
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 1024 (frequency_card_le_four_pow T F)
  have hnat' : (1024 : ℝ) * ((2 * F : ℕ) : ℝ) ^ T ≤
      (4 : ℝ) ^ (2 * T * F + 5 : ℕ) := by exact_mod_cast hnat
  have hexp : ((2 * T * F + 5 : ℕ) : ℝ) ≤ G + (2 * T * F + 4 : ℕ) := by
    push_cast
    linarith
  have hp := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp
  rw [rpow_natCast] at hp
  have hden := hnat'.trans hp
  have hbase : (0 : ℝ) < (2 * F : ℕ) := by positivity
  have hpos : (0 : ℝ) < 1024 * ((2 * F : ℕ) : ℝ) ^ T := by positivity
  rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← div_eq_mul_inv]
  calc 2 / (4 : ℝ) ^ (G + (2 * T * F + 4 : ℕ)) ≤
      2 / (1024 * ((2 * F : ℕ) : ℝ) ^ T) :=
        div_le_div_of_nonneg_left (by norm_num) hpos hden
    _ = 1 / (512 * ((2 * F : ℕ) : ℝ) ^ T) := by ring

/-- Eventually the simple multiplier `D` dominates `2 log D+4`
(Proposition, Fejér first moment).
-/
theorem eventually_two_log_add_four_le_nat :
    ∀ᶠ D : ℕ in atTop, 2 * log (D : ℝ) + 4 ≤ D := by
  have ht : Tendsto (fun D : ℕ => log (D : ℝ) / D) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 8] with D hlog hD
  have hd : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < D)).mp hlog
  linarith

/-- The enlarged Fejér multiplier satisfies all scalar first-moment assumptions
eventually, uniformly in the fixed base.
-/
theorem eventually_subwindow_fejer_admissible (B : ℕ) :
    ∀ᶠ D : ℕ in atTop, 4 ≤ D ∧
      2 * log (subwindowGridBase B D : ℕ) + 4 ≤ D := by
  filter_upwards [eventually_two_log_add_four_le_nat, eventually_ge_atTop 4] with D hlog hD
  refine ⟨hD, ?_⟩
  by_cases hb : subwindowGridBase B D = 0
  · simp only [hb, Nat.cast_zero, log_zero, mul_zero, zero_add]
    exact_mod_cast hD
  have hs : (0 : ℝ) < subwindowGridBase B D := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hbound : (subwindowGridBase B D : ℝ) ≤ D := by
    exact_mod_cast subwindowGridBase_le (B := B) (D := D) (by omega)
  have h := log_le_log hs hbound
  linarith

end LambertDigits.Averages
