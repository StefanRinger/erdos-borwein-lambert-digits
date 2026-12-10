import LambertDigits.Pisot.Transfer.SpectralStrip
import LambertDigits.Pisot.Transfer.Basis

/-!
# A natural-valued alphabet bound with the exact entropy rate

The bound is a harmless integer majorant of the real geometric bound:
ceil(C) * (q r + 1)^q * ceil(beta^r). Its logarithmic rate is log_2 beta.
No spurious words are introduced into the actual alphabet.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem logb_affine_nat_div_tendsto (q : ℕ) :
    Tendsto (fun r : ℕ => Real.logb 2 ((q : ℝ) * r + 1) / (r : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℕ => Real.logb 2 (r : ℝ) / (r : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := (2 : ℝ)) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst : Tendsto (fun r : ℕ => Real.logb 2 ((q : ℝ) + 1) / (r : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun r : ℕ =>
      Real.logb 2 ((q : ℝ) + 1) / (r : ℝ) + Real.logb 2 (r : ℝ) / (r : ℝ))
      atTop (𝓝 0) := by simpa using hconst.add hlog
  apply squeeze_zero' _ _ hu
  · exact Eventually.of_forall (fun r => div_nonneg
      (Real.logb_nonneg (by norm_num) (by
        have hn : (0 : ℝ) ≤ (q : ℝ) * r := mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg r)
        linarith)) (Nat.cast_nonneg r))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hrR
    have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hlin : (q : ℝ) * r + 1 ≤ ((q : ℝ) + 1) * r := by nlinarith
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (q : ℝ) * r + 1) hlin
    rw [Real.logb_mul hq0.ne' hr0.ne'] at h
    simpa only [add_div] using div_le_div_of_nonneg_right h hr0.le

theorem natCeil_logb_pow_rate {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun r : ℕ => Real.logb 2 (⌈β ^ r⌉₊ : ℝ) / (r : ℝ))
      atTop (𝓝 (Real.logb 2 β)) := by
  have hu : Tendsto (fun r : ℕ => Real.logb 2 β + 1 / (r : ℝ)) atTop
      (𝓝 (Real.logb 2 β)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun r : ℕ => (1 : ℝ) / r) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
    have hb0 : 0 < β ^ r := pow_pos (zero_lt_one.trans hβ) r
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      hb0 (Nat.le_ceil (β ^ r))
    rw [Real.logb_pow] at h
    exact (le_div_iff₀ hr0).mpr (by simpa only [mul_comm] using h)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
    have hb0 : 0 < β ^ r := pow_pos (zero_lt_one.trans hβ) r
    have hb1 : 1 ≤ β ^ r := one_le_pow₀ hβ.le
    have hc0 : (0 : ℝ) < (⌈β ^ r⌉₊ : ℝ) := hb0.trans_le (Nat.le_ceil _)
    have hceil : (⌈β ^ r⌉₊ : ℝ) ≤ 2 * β ^ r :=
      (Nat.ceil_lt_add_one hb0.le).le.trans (by linarith)
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc0 hceil
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hb0.ne', Real.logb_pow] at h
    have h2 : Real.logb 2 (2 : ℝ) = 1 := by norm_num
    rw [h2] at h
    apply (div_le_iff₀ hr0).mpr
    calc
      _ ≤ 1 + (r : ℝ) * Real.logb 2 β := h
      _ = (Real.logb 2 β + 1 / (r : ℝ)) * r := by field_simp; ring

def cubeAlphabetBound (C : ℝ) (q : ℕ) (β : ℝ) (r : ℕ) : ℕ :=
  ⌈C⌉₊ * (q * r + 1) ^ q * ⌈β ^ r⌉₊

theorem cubeAlphabetBound_pos {C β : ℝ} (hC : 0 < C) (hβ : 1 < β)
    (q r : ℕ) : 0 < cubeAlphabetBound C q β r := by
  unfold cubeAlphabetBound
  exact Nat.mul_pos (Nat.mul_pos (Nat.ceil_pos.mpr hC) (by positivity))
    (Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans hβ) r))

theorem cubeAlphabetBound_majorizes {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (q r : ℕ) : C * ((q : ℝ) * r + 1) ^ q * β ^ r ≤ cubeAlphabetBound C q β r := by
  simp only [cubeAlphabetBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
    (Nat.le_ceil (β ^ r)) (pow_nonneg hβ r) (by positivity)

theorem cubeAlphabetBound_rate {C β : ℝ} (hC : 0 < C) (hβ : 1 < β) (q : ℕ) :
    Tendsto (fun r : ℕ => Real.logb 2 (cubeAlphabetBound C q β r : ℝ) / (r : ℝ))
      atTop (𝓝 (Real.logb 2 β)) := by
  have hc0 : (0 : ℝ) < (⌈C⌉₊ : ℝ) := hC.trans_le (Nat.le_ceil C)
  have hc : Tendsto (fun r : ℕ => Real.logb 2 (⌈C⌉₊ : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := (hc.add ((logb_affine_nat_div_tendsto q).const_mul (q : ℝ))).add
    (natCeil_logb_pow_rate hβ)
  simp only [mul_zero, zero_add] at hlim
  apply hlim.congr
  intro r
  have hp : (0 : ℝ) < ((q : ℝ) * r + 1) ^ q := by positivity
  have hb : (0 : ℝ) < (⌈β ^ r⌉₊ : ℝ) :=
    (pow_pos (zero_lt_one.trans hβ) r).trans_le (Nat.le_ceil _)
  simp only [cubeAlphabetBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [Real.logb_mul (mul_pos hc0 hp).ne' hb.ne', Real.logb_mul hc0.ne' hp.ne', Real.logb_pow]
  ring

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.natCeil_logb_pow_rate
#print axioms LambertDigits.Pisot.Transfer.cubeAlphabetBound_majorizes
#print axioms LambertDigits.Pisot.Transfer.cubeAlphabetBound_rate
