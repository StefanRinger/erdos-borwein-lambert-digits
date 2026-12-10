import LambertDigits.Additive.Model.TSources
import LambertDigits.Additive.Model.TArithmetic

/-!
# First moment on T

The exact source balance loses at most log_2(N)+w(4) sources at the right
boundary. Every natural density of T therefore transfers to the first
moment of the restricted representation counts.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

/-- The explicit natural-number boundary balance, valid also for small N. -/
theorem sum_HT_nat_bounds {w : ℕ → ℕ} (hw : Class w) (N : ℕ) :
    Tcount N ≤ (∑ m ∈ Icc 1 N, HT w m) + (Nat.log 2 N + w 4) ∧
      (∑ m ∈ Icc 1 N, HT w m) ≤ Tcount N := by
  apply sum_HT_bounds_of_displacement w N (Nat.log 2 N + w 4)
  intro n hn hT
  exact (T_growth hw hT).trans
    (Nat.add_le_add_right (Nat.log_mono_right (mem_Icc.mp hn).2) (w 4))

theorem sum_HT_real_bounds {w : ℕ → ℕ} (hw : Class w) (N : ℕ) :
    (Tcount N : ℝ) - ((Nat.log 2 N + w 4 : ℕ) : ℝ) ≤
        ∑ m ∈ Icc 1 N, (HT w m : ℝ) ∧
      (∑ m ∈ Icc 1 N, (HT w m : ℝ)) ≤ (Tcount N : ℝ) := by
  have hb := sum_HT_nat_bounds hw N
  constructor
  · have h : (Tcount N : ℝ) ≤
        (∑ m ∈ Icc 1 N, (HT w m : ℝ)) + ((Nat.log 2 N + w 4 : ℕ) : ℝ) := by
      exact_mod_cast hb.1
    linarith
  · exact_mod_cast hb.2

/-- The logarithmic boundary is o(N); the logarithm estimate is
taken from Mathlib. -/
theorem natLog_add_div_tendsto_zero (c : ℕ) :
    Tendsto (fun N : ℕ => ((Nat.log 2 N + c : ℕ) : ℝ) / N)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ) / N) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop
      (b := (2 : ℝ)) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have hc : Tendsto (fun N : ℕ => (c : ℝ) / N) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c : ℝ)
  have hu : Tendsto (fun N : ℕ => (Real.logb 2 (N : ℝ) + (c : ℝ)) / N)
      atTop (𝓝 0) := by
    simpa only [← add_div, zero_add] using hlog.add hc
  apply squeeze_zero (fun N => by positivity) _ hu
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  simp only [Nat.cast_add]
  have hlogN := Real.natLog_le_logb N 2
  norm_num only [Nat.cast_ofNat] at hlogN
  linarith

/-- Every density of T is also the limit of the normalized first moment. -/
theorem sum_HT_mean_tendsto {w : ℕ → ℕ} (hw : Class w) {d : ℝ}
    (hT : Tendsto (fun N : ℕ => (Tcount N : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, (HT w m : ℝ)) / N)
      atTop (𝓝 d) := by
  have hlo : Tendsto (fun N : ℕ => (Tcount N : ℝ) / N -
      ((Nat.log 2 N + w 4 : ℕ) : ℝ) / N) atTop (𝓝 d) := by
    simpa only [sub_zero] using hT.sub (natLog_add_div_tendsto_zero (w 4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hT
  · intro N
    have h := div_le_div_of_nonneg_right (sum_HT_real_bounds hw N).1
      (Nat.cast_nonneg N)
    simpa only [sub_div] using h
  · intro N
    exact div_le_div_of_nonneg_right (sum_HT_real_bounds hw N).2 (Nat.cast_nonneg N)

/-- The same first-moment limit on all real scales. -/
theorem sum_HT_real_mean_tendsto {w : ℕ → ℕ} (hw : Class w) {d : ℝ}
    (hT : Tendsto (fun N : ℕ => (Tcount N : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (fun x : ℝ => (∑ m ∈ Icc 1 ⌊x⌋₊, (HT w m : ℝ)) / x)
      atTop (𝓝 d) := by
  have hf := (sum_HT_mean_tendsto hw hT).comp
    (tendsto_nat_floor_atTop (α := ℝ))
  have h := hf.mul (tendsto_nat_floor_div_atTop (R := ℝ))
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hfloor : (⌊x⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.floor_pos.mpr hx))
  exact div_mul_div_cancel₀ hfloor

/-- Epsilon-threshold form for the later Cauchy--Schwarz assembly. -/
theorem sum_HT_eventually_lower {w : ℕ → ℕ} (hw : Class w) {d : ℝ}
    (hT : Tendsto (fun N : ℕ => (Tcount N : ℝ) / N) atTop (𝓝 d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (d - ε) * N ≤ ∑ m ∈ Icc 1 N, (HT w m : ℝ) := by
  have he := (sum_HT_mean_tendsto hw hT).eventually_const_le
    (show d - ε < d by linarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp he
  refine ⟨max 1 N0, le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := (le_max_left 1 N0).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  exact (le_div_iff₀ hNp).mp (hN0 N ((le_max_right 1 N0).trans hN))

#print axioms sum_HT_nat_bounds
#print axioms sum_HT_mean_tendsto
#print axioms sum_HT_real_mean_tendsto
#print axioms sum_HT_eventually_lower

end LambertDigits.Additive.Model
