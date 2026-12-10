import LambertDigits.Digits.Laws.BaileyFourier

/-!
# Literal uniform distribution and the Fourier contradiction

Uniform distribution is defined by frequencies of all half-open
intervals in [0,1]. Its Fourier consequence is established rather
than used as the definition. The sample is exactly `1 ≤ m ≤ N`.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Laws

/-- Usual ordinary uniform distribution modulo one over all intervals. -/
def IsEquidistributedModOne (y : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun m => Int.fract (y m) ∈ Set.Ico a b)).card : ℝ)/(N : ℝ))
      atTop (𝓝 (b-a))

theorem wordCode_eq_iff_fract_mem {B : ℕ} (hB : 0 < B) (R v : ℕ) (y : ℝ) :
    wordCode B R y = v ↔
      Int.fract y ∈ Set.Ico ((v : ℝ)/(B : ℝ)^R) (((v : ℝ)+1)/(B : ℝ)^R) := by
  have hF : (0 : ℝ) < (B : ℝ)^R := pow_pos (by exact_mod_cast hB) R
  unfold wordCode
  rw [Nat.floor_eq_iff (mul_nonneg hF.le (Int.fract_nonneg y)), Set.mem_Ico,
    div_le_iff₀ hF, lt_div_iff₀ hF]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem IsEquidistributedModOne.word_frequency {y : ℕ → ℝ}
    (hy : IsEquidistributedModOne y) (R v : ℕ) (hv : v < 2^R) :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun m => wordCode 2 R (y m) = v)).card : ℝ)/N)
      atTop (𝓝 (((2 : ℝ)^R)⁻¹)) := by
  have hF : (0 : ℝ) < (2 : ℝ)^R := by positivity
  have hvR : (v : ℝ)+1 ≤ (2 : ℝ)^R := by exact_mod_cast hv
  have hh := hy ((v : ℝ)/(2 : ℝ)^R) (((v : ℝ)+1)/(2 : ℝ)^R)
    (by positivity) (div_le_div_of_nonneg_right (by linarith) hF.le)
    ((div_le_one hF).mpr hvR)
  have hdiff : ((v : ℝ)+1)/(2 : ℝ)^R - (v : ℝ)/(2 : ℝ)^R = ((2 : ℝ)^R)⁻¹ := by ring
  rw [hdiff] at hh
  convert hh using 1
  funext N
  congr 2
  congr 1
  ext m
  simp only [mem_filter, wordCode_eq_iff_fract_mem (by decide : 0 < (2 : ℕ)), Nat.cast_ofNat]

theorem IsEquidistributedModOne.word_complexMean {y : ℕ → ℝ}
    (hy : IsEquidistributedModOne y) (R : ℕ) (F : ℕ → ℂ) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, F (wordCode 2 R (y m)))/(N : ℂ)) atTop
      (𝓝 ((∑ v ∈ range (2^R), F v)/(2 : ℂ)^R)) := by
  let C (N v : ℕ) := ((Icc 1 N).filter (fun m => wordCode 2 R (y m) = v)).card
  have hfreq (v : ℕ) (hv : v < 2^R) :
      Tendsto (fun N : ℕ => (C N v : ℂ)/N) atTop (𝓝 (((2 : ℂ)^R)⁻¹)) := by
    have hh := Complex.continuous_ofReal.tendsto (((2 : ℝ)^R)⁻¹) |>.comp
      (hy.word_frequency R v hv)
    simpa only [C, Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hh
  have hid (N : ℕ) :
      (∑ m ∈ Icc 1 N, F (wordCode 2 R (y m)))/(N : ℂ) =
        ∑ v ∈ range (2^R), F v * ((C N v : ℂ)/N) := by
    simp only [← mul_div_assoc]
    rw [← sum_div]
    congr 1
    calc
      _ = ∑ m ∈ Icc 1 N, ∑ v ∈ range (2^R),
          if wordCode 2 R (y m) = v then F v else 0 := by
        apply sum_congr rfl
        intro m _
        simp [wordCode_lt (by decide : 0 < (2 : ℕ)) R, eq_comm]
      _ = ∑ v ∈ range (2^R), ∑ m ∈ Icc 1 N,
          if wordCode 2 R (y m) = v then F v else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro v _
        simp [C, ← sum_filter, mul_comm]
  have hh := tendsto_finsetSum (range (2^R))
    (fun v hv => (hfreq v (mem_range.mp hv)).const_mul (F v))
  have hlim : (∑ v ∈ range (2^R), F v * ((2 : ℂ)^R)⁻¹) =
      (∑ v ∈ range (2^R), F v)/(2 : ℂ)^R := by rw [← sum_mul, div_eq_mul_inv]
  rw [hlim] at hh
  simpa only [← hid] using hh

private theorem norm_fourier_wordMean_sub_le (R : ℕ) (h : ℝ) (y : ℕ → ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖(∑ m ∈ Icc 1 N, phaseChar (h * Int.fract (y m)))/(N : ℂ) -
      (∑ m ∈ Icc 1 N, phaseChar (h * ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R)))/(N : ℂ)‖ ≤
      2*Real.pi*|h|/(2 : ℝ)^R := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hNR).mpr
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ‖phaseChar (h * Int.fract (y m)) -
        phaseChar (h * ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc 1 N, 2*Real.pi*|h|/(2 : ℝ)^R :=
      sum_le_sum (fun m _ => norm_phaseChar_wordCode_sub_le (by decide) R h _)
    _ = _ := by simp [mul_comm]

/-- Usual interval uniform distribution implies Fourier vanishing. -/
theorem IsEquidistributedModOne.fourier_cesaro {y : ℕ → ℝ}
    (hy : IsEquidistributedModOne y) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, phaseChar ((k : ℝ)*y m))/(N : ℂ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun R : ℕ => 2^R) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have he : Tendsto (fun R : ℕ => 2*Real.pi*|(k : ℝ)|/(2 : ℝ)^R) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi*|(k : ℝ)|)).comp hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hRF, hRε⟩ := ((hp.eventually (eventually_gt_atTop k.natAbs)).and
    (he.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/2)))).exists
  have hgrid : (∑ v ∈ range (2^R), phaseChar ((k : ℝ)*((v : ℝ)/(2 : ℝ)^R))) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] using
      sum_phaseChar_grid_eq_zero (pow_pos (by decide : 0 < (2 : ℕ)) R) hk hRF
  have hs := hy.word_complexMean R (fun v => phaseChar ((k : ℝ)*((v : ℝ)/(2 : ℝ)^R)))
  rw [hgrid, zero_div] at hs
  filter_upwards [(Metric.tendsto_nhds.mp hs) (ε/2) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  rw [dist_zero_right] at hN ⊢
  have heq : (∑ m ∈ Icc 1 N, phaseChar ((k : ℝ)*y m)) =
      ∑ m ∈ Icc 1 N, phaseChar ((k : ℝ)*Int.fract (y m)) := by
    apply sum_congr rfl
    intro m _
    exact (phaseChar_int_mul_fract k _).symm
  rw [heq]
  have herr := norm_fourier_wordMean_sub_le R (k : ℝ) y (by omega : 0 < N)
  calc
    _ ≤ ‖(∑ m ∈ Icc 1 N, phaseChar ((k : ℝ)*Int.fract (y m)))/(N : ℂ) -
        (∑ m ∈ Icc 1 N, phaseChar ((k : ℝ)*
          ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R)))/(N : ℂ)‖ +
        ‖(∑ m ∈ Icc 1 N, phaseChar ((k : ℝ)*
          ((wordCode 2 R (y m) : ℝ)/(2 : ℝ)^R)))/(N : ℂ)‖ :=
      (norm_le_insert' _ _).trans_eq (add_comm _ _)
    _ < ε := by linarith

/-- Corollary: literal failure of ordinary uniform distribution.
-/
theorem baileyCrandall_not_equidistributed
    (h : ¬ Tendsto (logMean (fun m =>
      phaseChar ((2 : ℝ)^m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))) atTop (𝓝 0)) :
    ¬ IsEquidistributedModOne baileyCrandall := by
  intro heq
  apply baileyCrandall_cesaro_not_tendsto_zero h
  simpa only [Int.cast_one, one_mul] using heq.fourier_cesaro (by decide : (1 : ℤ) ≠ 0)

end LambertDigits.Digits.Laws
