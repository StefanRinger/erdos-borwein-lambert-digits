import LambertDigits.Foundations.Analytic.RealZeroWindow
import LambertDigits.Normality.Divergence.ZeroScaleComparison

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: zero:onepoint, the unchanged real prime cutoff.
-/
def realZeroUpperCutoff (L : ℕ) (N : ℝ) : ℝ := N ^ (1 / (Parameter.level L : ℝ))

/-- Paper: zero:onepoint, the integer endpoint of the unchanged real prime window.
-/
def realZeroPrimeCutoff (L : ℕ) (N : ℝ) : ℕ := ⌊realZeroUpperCutoff L N⌋₊

/-- Paper: zero:onepoint, a fixed real dilation changes log log by o(1).
-/
theorem realLogLogMultiple {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun x : ℝ => Real.log (Real.log (c * x)) - Real.log (Real.log x))
      atTop (𝓝 0) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hquot : Tendsto (fun x : ℝ => Real.log (c * x) / Real.log x) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 + Real.log c / Real.log x) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (Real.tendsto_log_atTop.const_div_atTop (Real.log c))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.log_mul hc0.ne' (zero_lt_one.trans hx).ne']
    field_simp [(Real.log_pos hx).ne']
    ring
  have h := hquot.log one_ne_zero
  simp only [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hcx : 1 < c * x := hx.trans_le (by nlinarith)
  exact Real.log_div (Real.log_pos hcx).ne' (Real.log_pos hx).ne'

/-- Paper: zero:onepoint, the full upper-prime reciprocal budget, uniformly over active subwindows and real sources.
-/
theorem realUpperPrimeReciprocalBudget {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ ⌊N ^ (1 / u)⌋₊ < p ∧ p ≤ ⌊3 * N⌋₊) →
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ 1 + Real.log u := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  obtain ⟨X, hX2, hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold (1 / 2) (by norm_num)
  have hU := tendsto_rpow_atTop (one_div_pos.mpr hu0)
  filter_upwards [hU.eventually_ge_atTop X,
    (realLogLogMultiple (c := 3) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (1 : ℝ)] with N hNX hlog hN
  intro P hP
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hUN : N ^ (1 / u) ≤ N := by
    calc
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN.le ((div_le_one hu0).mpr hu)
      _ = _ := Real.rpow_one _
  have hsum : (∑ p ∈ P, 1 / (p : ℝ)) ≤ LambertDigits.Arithmetic.Model.primeWindow (N ^ (1 / u)) (3 * N) := by
    unfold LambertDigits.Arithmetic.Model.primeWindow
    simp only [one_div]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hP p hp).2.2, (hP p hp).1⟩,
        by simpa only [one_div] using (Nat.lt_of_floor_lt (hP p hp).2.1)⟩
    · intro p _ _
      positivity
  have hmain := (abs_le.mp (hM _ _ hNX (by linarith : N ^ (1 / u) ≤ 3 * N))).2
  have hlogU : Real.log (Real.log (N ^ (1 / u))) = Real.log (Real.log N) - Real.log u := by
    rw [Real.log_rpow hN0, Real.log_mul (one_div_ne_zero hu0.ne') (Real.log_pos hN).ne',
      one_div, Real.log_inv]
    ring
  rw [hlogU] at hmain
  linarith

/-- Paper: zero:onepoint, the literal factorial overflow rate on every real scale.
-/
theorem realFactorialTailBudget (ε : ℝ) (t r : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ realZeroPrimeCutoff L N < p ∧ p ≤ ⌊3 * N⌋₊) →
      (∑ p ∈ P, 1 / (p : ℝ)) ^ (Parameter.buffer ε t r L + 1) /
        ((Parameter.buffer ε t r L + 1).factorial : ℝ) ≤ Parameter.rho1 ε t r L := by
  have hu : (1 : ℝ) ≤ Parameter.level L := by
    exact_mod_cast (show 1 ≤ Parameter.level L by unfold Parameter.level Parameter.order; exact one_le_pow₀ (one_le_pow₀ hL))
  filter_upwards [realUpperPrimeReciprocalBudget hu] with N hN
  intro P hP
  have hsum0 : 0 ≤ ∑ p ∈ P, 1 / (p : ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hsum := hN P hP
  have hf := LambertDigits.Digits.Foundation.Resonant.power_div_factorial_le_exp_ratio hsum0
    (by omega : 0 < Parameter.buffer ε t r L + 1)
  apply hf.trans
  unfold Parameter.rho1
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  gcongr

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realLogLogMultiple
#print axioms LambertDigits.Foundations.Analytic.realUpperPrimeReciprocalBudget
#print axioms LambertDigits.Foundations.Analytic.realFactorialTailBudget
