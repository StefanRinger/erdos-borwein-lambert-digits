import LambertDigits.Digits.Laws.UniformDistribution

/-! # Literal logarithmic uniform distribution and its Fourier test -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Laws

/-- Logarithmic uniform distribution modulo one over all half-open intervals. -/
def IsLogEquidistributedModOne (y : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ =>
      (∑ m ∈ (Icc 1 N).filter (fun m => Int.fract (y m) ∈ Set.Ico a b),
        (1 : ℝ)/m)/Real.log N) atTop (𝓝 (b-a))

theorem IsLogEquidistributedModOne.word_frequency {y : ℕ → ℝ}
    (hy : IsLogEquidistributedModOne y) (R v : ℕ) (hv : v < 2^R) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ (Icc 1 N).filter (fun m => wordCode 2 R (y m) = v),
        (1 : ℝ)/m)/Real.log N) atTop (𝓝 (((2 : ℝ)^R)⁻¹)) := by
  have hF : (0 : ℝ) < (2 : ℝ)^R := by positivity
  have hvR : (v : ℝ)+1 ≤ (2 : ℝ)^R := by exact_mod_cast hv
  have hh := hy ((v : ℝ)/(2 : ℝ)^R) (((v : ℝ)+1)/(2 : ℝ)^R)
    (by positivity) (div_le_div_of_nonneg_right (by linarith) hF.le)
    ((div_le_one hF).mpr hvR)
  have hdiff : ((v : ℝ)+1)/(2 : ℝ)^R - (v : ℝ)/(2 : ℝ)^R = ((2 : ℝ)^R)⁻¹ := by ring
  rw [hdiff] at hh
  have hset (N : ℕ) :
      (Icc 1 N).filter (fun m => wordCode 2 R (y m) = v) =
      (Icc 1 N).filter (fun m => Int.fract (y m) ∈
        Set.Ico ((v : ℝ)/(2 : ℝ)^R) (((v : ℝ)+1)/(2 : ℝ)^R)) := by
    ext m
    simp only [mem_filter, wordCode_eq_iff_fract_mem (by decide : 0 < (2 : ℕ)), Nat.cast_ofNat]
  simpa only [hset] using hh

theorem IsLogEquidistributedModOne.word_complexMean {y : ℕ → ℝ}
    (hy : IsLogEquidistributedModOne y) (R : ℕ) (F : ℕ → ℂ) :
    Tendsto (logMean (fun m => F (wordCode 2 R (y m)))) atTop
      (𝓝 ((∑ v ∈ range (2^R), F v)/(2 : ℂ)^R)) := by
  let C (N v : ℕ) : ℂ :=
    ∑ m ∈ (Icc 1 N).filter (fun m => wordCode 2 R (y m) = v), (1 : ℂ)/(m : ℂ)
  have hfreq (v : ℕ) (hv : v < 2^R) :
      Tendsto (fun N : ℕ => C N v/(Real.log N : ℂ)) atTop (𝓝 (((2 : ℂ)^R)⁻¹)) := by
    have hh := Complex.continuous_ofReal.tendsto (((2 : ℝ)^R)⁻¹) |>.comp
      (hy.word_frequency R v hv)
    simpa only [C, Function.comp_def, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one] using hh
  have hid (N : ℕ) : logMean (fun m => F (wordCode 2 R (y m))) N =
      ∑ v ∈ range (2^R), F v * (C N v/(Real.log N : ℂ)) := by
    simp only [logMean, ← mul_div_assoc]
    rw [← sum_div]
    congr 1
    calc
      _ = ∑ m ∈ Icc 1 N, ∑ v ∈ range (2^R),
          if wordCode 2 R (y m) = v then F v/(m : ℂ) else 0 := by
        apply sum_congr rfl
        intro m _
        simp [wordCode_lt (by decide : 0 < (2 : ℕ)) R, eq_comm]
      _ = ∑ v ∈ range (2^R), ∑ m ∈ Icc 1 N,
          if wordCode 2 R (y m) = v then F v/(m : ℂ) else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro v _
        rw [← sum_filter]
        simp only [C, Finset.mul_sum, mul_one_div]
  have hh := tendsto_finsetSum (range (2^R))
    (fun v hv => (hfreq v (mem_range.mp hv)).const_mul (F v))
  have hlim : (∑ v ∈ range (2^R), F v * ((2 : ℂ)^R)⁻¹) =
      (∑ v ∈ range (2^R), F v)/(2 : ℂ)^R := by rw [← sum_mul, div_eq_mul_inv]
  rw [hlim] at hh
  simpa only [← hid] using hh

private theorem norm_fourier_wordLogMean_sub_le (R : ℕ) (h : ℝ) (y : ℕ → ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    ‖logMean (fun m => phaseChar (h * Int.fract (y m))) N -
      logMean (fun m => phaseChar (h * ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R))) N‖ ≤
      (2*Real.pi*|h|/(2 : ℝ)^R)*(LambertDigits.Averages.harm N/Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have heq : logMean (fun m => phaseChar (h * Int.fract (y m))) N -
      logMean (fun m => phaseChar (h * ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R))) N =
      (∑ m ∈ Icc 1 N, ((phaseChar (h * Int.fract (y m)) -
        phaseChar (h * ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R)))/(m : ℂ))) /
          (Real.log N : ℂ) := by
    simp only [logMean, ← sub_div, ← sum_sub_distrib]
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
  calc
    _ ≤ (∑ m ∈ Icc 1 N, ‖(phaseChar (h * Int.fract (y m)) -
        phaseChar (h * ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R)))/(m : ℂ)‖)/Real.log N :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hlog.le
    _ ≤ (∑ m ∈ Icc 1 N, (2*Real.pi*|h|/(2 : ℝ)^R)/(m : ℝ))/Real.log N := by
      apply div_le_div_of_nonneg_right _ hlog.le
      apply sum_le_sum
      intro m _
      rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
      exact norm_phaseChar_wordCode_sub_le (by decide) R h _
    _ = _ := by
      rw [LambertDigits.Averages.harm]
      simp only [div_eq_mul_inv, one_mul, ← Finset.mul_sum]
      ring

/-- Logarithmic interval uniform distribution forces Fourier vanishing. -/
theorem IsLogEquidistributedModOne.fourier_log {y : ℕ → ℝ}
    (hy : IsLogEquidistributedModOne y) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (logMean (fun m => phaseChar ((k : ℝ)*y m))) atTop (𝓝 0) := by
  have hp : Tendsto (fun R : ℕ => 2^R) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have he : Tendsto (fun R : ℕ => 2*Real.pi*|(k : ℝ)|/(2 : ℝ)^R) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi*|(k : ℝ)|)).comp hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hRF, hRε⟩ := ((hp.eventually (eventually_gt_atTop k.natAbs)).and
    (he.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/4)))).exists
  have hgrid : (∑ v ∈ range (2^R), phaseChar ((k : ℝ)*((v : ℝ)/(2 : ℝ)^R))) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] using
      sum_phaseChar_grid_eq_zero (pow_pos (by decide : 0 < (2 : ℕ)) R) hk hRF
  have hs := hy.word_complexMean R (fun v => phaseChar ((k : ℝ)*((v : ℝ)/(2 : ℝ)^R)))
  rw [hgrid, zero_div] at hs
  filter_upwards [(Metric.tendsto_nhds.mp hs) (ε/2) (by positivity),
      eventually_ge_atTop (2 : ℕ),
      LambertDigits.Averages.tendsto_harm_div_log.eventually_lt_const (by norm_num : (1 : ℝ) < 2)]
      with N hN hNpos hH
  rw [dist_zero_right] at hN ⊢
  have heq : (fun m => phaseChar ((k : ℝ)*y m)) =
      (fun m => phaseChar ((k : ℝ)*Int.fract (y m))) := by
    funext m
    exact (phaseChar_int_mul_fract k _).symm
  rw [heq]
  have herr := norm_fourier_wordLogMean_sub_le R (k : ℝ) y hNpos
  have herr' : ‖logMean (fun m => phaseChar ((k : ℝ)*Int.fract (y m))) N -
      logMean (fun m => phaseChar ((k : ℝ)*((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R))) N‖ < ε/2 := by
    have he0 : 0 ≤ 2*Real.pi*|(k : ℝ)|/(2 : ℝ)^R := by positivity
    have hm := mul_le_mul_of_nonneg_left hH.le he0
    nlinarith
  calc
    _ ≤ ‖logMean (fun m => phaseChar ((k : ℝ)*Int.fract (y m))) N -
        logMean (fun m => phaseChar ((k : ℝ)*((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R))) N‖ +
        ‖logMean (fun m => phaseChar ((k : ℝ)*((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R))) N‖ :=
      (norm_le_insert' _ _).trans_eq (add_comm _ _)
    _ < ε := by linarith

/-- Corollary: literal failure of logarithmic uniform distribution.
-/
theorem baileyCrandall_not_log_equidistributed
    (h : ¬ Tendsto (logMean (fun m =>
      phaseChar ((2 : ℝ)^m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))) atTop (𝓝 0)) :
    ¬ IsLogEquidistributedModOne baileyCrandall := by
  intro heq
  apply baileyCrandall_log_not_tendsto_zero h
  simpa only [Int.cast_one, one_mul] using heq.fourier_log (by decide : (1 : ℤ) ≠ 0)

end LambertDigits.Digits.Laws
