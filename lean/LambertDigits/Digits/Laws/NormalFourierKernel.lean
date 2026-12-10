import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import LambertDigits.Digits.Laws.Phases
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fourier averages of ordinary normal orbits

Finite cylinder frequencies give the exact complex mean of every fixed word
observable. Uniform mesh approximation then supplies the genuine continuous
Fourier averages of the multiplication-by-B orbit.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

set_option maxHeartbeats 800000

/-- The local floor code at an orbit point. -/
noncomputable def wordCode (B R : ℕ) (y : ℝ) : ℕ :=
  ⌊(B : ℝ) ^ R * Int.fract y⌋₊

theorem wordCode_eq_wordAt (B R : ℕ) (x : ℝ) (m : ℕ) :
    wordCode B R ((B : ℝ)^m*x) = LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B R x m := rfl

theorem wordCode_lt {B : ℕ} (hB : 0 < B) (R : ℕ) (y : ℝ) : wordCode B R y < B^R := by
  have hF : (0 : ℝ) < (B : ℝ)^R := pow_pos (by exact_mod_cast hB) R
  unfold wordCode
  rw [Nat.floor_lt (mul_nonneg hF.le (Int.fract_nonneg y))]
  push_cast
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one y) hF

/-- A complex observable of a fixed word has the uniform finite-alphabet mean. -/
theorem tendsto_wordCode_complexMean_of_isNormal {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) (R : ℕ) (F : ℕ → ℂ) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ range N, F (wordCode B R ((B : ℝ) ^ m * x))) / (N : ℂ)) atTop
      (𝓝 ((∑ v ∈ range (B ^ R), F v) / (B : ℂ) ^ R)) := by
  classical
  let C (N v : ℕ) := ((range N).filter fun m => wordCode B R ((B : ℝ) ^ m * x) = v).card
  have hfreq (v : ℕ) (hv : v < B ^ R) :
      Tendsto (fun N : ℕ => (C N v : ℂ) / N) atTop (𝓝 (((B : ℂ) ^ R)⁻¹)) := by
    have hh : Tendsto (fun N : ℕ => (C N v : ℝ) / N) atTop
        (𝓝 (((B : ℝ) ^ R)⁻¹)) := by
      convert hx R v hv using 1
      · funext N
        dsimp [C, wordCode, LambertDigits.Digits.Foundation.BinaryObstruction.wordAt]
        congr 2
      · simp only [one_div]
    have hc := Complex.continuous_ofReal.tendsto (((B : ℝ) ^ R)⁻¹) |>.comp hh
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow] using hc
  have hid (N : ℕ) :
      (∑ m ∈ range N, F (wordCode B R ((B : ℝ) ^ m * x))) / (N : ℂ) =
        ∑ v ∈ range (B ^ R), F v * ((C N v : ℂ) / N) := by
    simp only [← mul_div_assoc]
    rw [← sum_div]
    congr 1
    calc
      _ = ∑ m ∈ range N, ∑ v ∈ range (B ^ R),
          if wordCode B R ((B : ℝ) ^ m * x) = v then F v else 0 := by
        apply sum_congr rfl
        intro m _
        simp [wordCode_lt hB R, eq_comm]
      _ = ∑ v ∈ range (B ^ R), ∑ m ∈ range N,
          if wordCode B R ((B : ℝ) ^ m * x) = v then F v else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro v _
        simp [C, ← sum_filter, mul_comm]
  have hh := tendsto_finsetSum (range (B ^ R))
    (fun v hv => (hfreq v (mem_range.mp hv)).const_mul (F v))
  have hlim : (∑ v ∈ range (B ^ R), F v * ((B : ℂ) ^ R)⁻¹) =
      (∑ v ∈ range (B ^ R), F v) / (B : ℂ) ^ R := by rw [← sum_mul, div_eq_mul_inv]
  rw [hlim] at hh
  simpa only [← hid] using hh

/-- The actual word code approximates the fractional part to one mesh cell. -/
theorem abs_fract_sub_wordCode_div_le {B : ℕ} (hB : 0 < B) (R : ℕ) (y : ℝ) :
    |Int.fract y - (wordCode B R y : ℝ) / (B : ℝ) ^ R| ≤ 1 / (B : ℝ) ^ R := by
  have hBR : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast hB) R
  have hcell : (wordCode B R y : ℝ) / (B : ℝ)^R ≤ Int.fract y ∧
      Int.fract y < ((wordCode B R y : ℝ) + 1) / (B : ℝ)^R := by
    constructor
    · rw [div_le_iff₀ hBR]
      simpa only [wordCode, mul_comm] using
        Nat.floor_le (mul_nonneg hBR.le (Int.fract_nonneg y))
    · rw [lt_div_iff₀ hBR]
      simpa only [wordCode, mul_comm] using
        Nat.lt_floor_add_one ((B : ℝ)^R * Int.fract y)
  rw [abs_of_nonneg (sub_nonneg.mpr hcell.1)]
  have hh : ((wordCode B R y : ℝ) + 1) / (B : ℝ) ^ R =
      (wordCode B R y : ℝ) / (B : ℝ) ^ R + 1 / (B : ℝ) ^ R := by rw [add_div]
  linarith [hcell.2]

/-- Uniform pointwise Fourier error, valid at every orbit point and frequency. -/
theorem norm_phaseChar_wordCode_sub_le {B : ℕ} (hB : 0 < B)
    (R : ℕ) (h y : ℝ) :
    ‖phaseChar (h * Int.fract y) -
      phaseChar (h * ((wordCode B R y : ℝ) / (B : ℝ) ^ R))‖ ≤
      2 * Real.pi * |h| / (B : ℝ) ^ R := by
  calc
    _ ≤ 2 * Real.pi * |h * Int.fract y - h * ((wordCode B R y : ℝ) / (B : ℝ) ^ R)| :=
      norm_phaseChar_sub_le _ _
    _ = (2 * Real.pi * |h|) * |Int.fract y - (wordCode B R y : ℝ) / (B : ℝ) ^ R| := by
      rw [← mul_sub, abs_mul]
      ring
    _ ≤ (2 * Real.pi * |h|) * (1 / (B : ℝ) ^ R) :=
      mul_le_mul_of_nonneg_left (abs_fract_sub_wordCode_div_le hB R y) (by positivity)
    _ = _ := by ring

/-- The approximation is uniform in the sample size; no averaging of errors is assumed. -/
theorem norm_phaseChar_mean_wordCode_sub_le {B : ℕ} (hB : 0 < B)
    (R : ℕ) (h x : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(∑ m ∈ range N, phaseChar (h * Int.fract ((B : ℝ) ^ m * x))) / (N : ℂ) -
      (∑ m ∈ range N, phaseChar (h * ((wordCode B R ((B : ℝ) ^ m * x) : ℝ) /
        (B : ℝ) ^ R))) / (N : ℂ)‖ ≤ 2 * Real.pi * |h| / (B : ℝ) ^ R := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hNR).mpr
  calc
    _ ≤ ∑ m ∈ range N, ‖phaseChar (h * Int.fract ((B : ℝ) ^ m * x)) -
        phaseChar (h * ((wordCode B R ((B : ℝ) ^ m * x) : ℝ) / (B : ℝ) ^ R))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _m ∈ range N, 2 * Real.pi * |h| / (B : ℝ) ^ R :=
      sum_le_sum (fun m _ => norm_phaseChar_wordCode_sub_le hB R h _)
    _ = _ := by simp [mul_comm]

/-- Genuine Cesaro Fourier cancellation for an ordinary normal orbit.
The word length is chosen after the tolerance and before the sample threshold. -/
theorem tendsto_phaseChar_orbit_of_isNormal {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) {h : ℤ} (hh : h ≠ 0) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ range N, phaseChar ((h : ℝ) * ((B : ℝ) ^ m * x))) / (N : ℂ))
      atTop (𝓝 0) := by
  have hB0 : 0 < B := by omega
  have hp : Tendsto (fun R : ℕ => B ^ R) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have he : Tendsto (fun R : ℕ => 2 * Real.pi * |(h : ℝ)| / (B : ℝ) ^ R)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi * |(h : ℝ)|)).comp hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hRF, hRε⟩ := ((hp.eventually (eventually_gt_atTop h.natAbs)).and
    (he.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))).exists
  have hgrid : (∑ v ∈ range (B ^ R),
      phaseChar ((h : ℝ) * ((v : ℝ) / (B : ℝ) ^ R))) = 0 := by
    simpa only [Nat.cast_pow, mul_div_assoc] using
      sum_phaseChar_grid_eq_zero (pow_pos hB0 R) hh hRF
  have hs := tendsto_wordCode_complexMean_of_isNormal hB0 hx R
    (fun v => phaseChar ((h : ℝ) * ((v : ℝ) / (B : ℝ) ^ R)))
  rw [hgrid, zero_div] at hs
  filter_upwards [(Metric.tendsto_nhds.mp hs) (ε / 2) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  rw [dist_zero_right] at hN ⊢
  have heq : (∑ m ∈ range N, phaseChar ((h : ℝ) * ((B : ℝ) ^ m * x))) =
      ∑ m ∈ range N, phaseChar ((h : ℝ) * Int.fract ((B : ℝ) ^ m * x)) := by
    apply sum_congr rfl
    intro m _
    exact (phaseChar_int_mul_fract h _).symm
  rw [heq]
  have herr := norm_phaseChar_mean_wordCode_sub_le hB0 R (h : ℝ) x (by omega : 0 < N)
  calc
    _ ≤ ‖(∑ m ∈ range N, phaseChar ((h : ℝ) * Int.fract ((B : ℝ) ^ m * x))) / (N : ℂ) -
        (∑ m ∈ range N, phaseChar ((h : ℝ) *
          ((wordCode B R ((B : ℝ) ^ m * x) : ℝ) / (B : ℝ) ^ R))) / (N : ℂ)‖ +
        ‖(∑ m ∈ range N, phaseChar ((h : ℝ) *
          ((wordCode B R ((B : ℝ) ^ m * x) : ℝ) / (B : ℝ) ^ R))) / (N : ℂ)‖ :=
      (norm_le_insert' _ _).trans_eq (add_comm _ _)
    _ < ε := by linarith

end LambertDigits.Digits.Laws
