import LambertDigits.Divisors.PolynomialDisplacement

/-! # Exact arithmetic windows for polynomial Lambert coefficients

The existing recurrence proof applies after absolute convergence is
supplied by the polynomial bound. It identifies the same displacement
with the forward divisor window, including the coefficient at one.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Filter Finset LambertDigits.Applications.Classical LambertDigits.Thin LambertDigits.Averages
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors

/-- Polynomial coefficient growth also bounds the complete divisor sum. -/
theorem CoefficientPolynomialBound.fullDivisorSum {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) :
    CoefficientPolynomialBound (LambertDigits.Pisot.Geometry.fullDivisorSum c) := by
  obtain ⟨C, hC, e, hb⟩ := hc
  refine ⟨C, hC, e+1, ?_⟩
  intro n hn
  calc
    |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| ≤ ∑ a ∈ n.divisors, |(c a : ℝ)| := by
      rw [LambertDigits.Pisot.Geometry.fullDivisorSum, Int.cast_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ n.divisors, C * (n : ℝ)^e := by
      apply sum_le_sum
      intro a ha
      exact (hb a (Nat.pos_of_mem_divisors ha)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg a)
            (by exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ha)) e) hC.le)
    _ ≤ (n : ℝ) * (C * (n : ℝ)^e) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.card_divisors_le_self n) (by positivity)
    _ = C * (n : ℝ)^(e+1) := by ring

/-- The actual complete divisor power series converges absolutely. -/
theorem summable_fullDivisorSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) :
    Summable (fun n : ℕ => (LambertDigits.Pisot.Geometry.fullDivisorSum c (n+1) : ℝ) /
      (B : ℝ)^(n+1)) := by
  obtain ⟨C, hC, e, hb⟩ := hc.fullDivisorSum
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hnorm : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hB0.le)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
  have hs0 : Summable (fun n : ℕ => (n : ℝ)^e * ((B : ℝ)⁻¹)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one e hnorm
  have hs1 : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^e * ((B : ℝ)⁻¹)^(n+1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hs : Summable (fun n : ℕ => C * (((n+1 : ℕ) : ℝ)^e * ((B : ℝ)⁻¹)^(n+1))) :=
    hs1.mul_left C
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hB0 _), div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (C * ((n+1 : ℕ) : ℝ)^e) * ((B : ℝ)⁻¹)^(n+1) :=
      mul_le_mul_of_nonneg_right (hb _ (by omega)) (by positivity)
    _ = _ := by ring

/-- Exact Lambert rearrangement under polynomial growth. -/
theorem fullDivisorSeries_eq_lambertSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) :
    additiveSeries B (LambertDigits.Pisot.Geometry.fullDivisorSum c) = lambertSeries B c := by
  obtain ⟨C, hC, e, hb⟩ := hc
  have hl := betaSeries_fullDivisorSum_eq_lambertValue
    (by exact_mod_cast hB : (1 : ℝ) < B) hb
  rw [LambertDigits.Pisot.Geometry.betaSeries, tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ) / (B : ℝ)^n)] at hl
  rw [lambertSeries_eq_lambertValue hB ⟨C,hC,e,hb⟩]
  exact hl

theorem summable_windowSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    Summable (fun i : ℕ => (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + 1) : ℝ) /
      (B : ℝ) ^ (i + 1)) :=
  summable_arithmeticTail_of_summable (by omega) (summable_fullDivisorSeries hB hc) N

theorem summable_coefficient_orbRem {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    Summable (fun a : ℕ => (c a : ℝ) * orbRem B a N) := by
  apply ((summable_thinDisplacement hB hc N).add (summable_lambertSeries hB hc)).congr
  intro a
  rw [displacementKernel_eq_orbRem_sub]
  ring

theorem tsum_coefficient_orbRem {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    (∑' a : ℕ, (c a : ℝ) * orbRem B a N) =
      lambertSeries B c + thinDisplacement B c N := by
  have h := (summable_thinDisplacement hB hc N).tsum_add (summable_lambertSeries hB hc)
  rw [add_comm (lambertSeries B c)]
  change _ = (∑' a : ℕ, (c a : ℝ) * displacementKernel B N a) +
    ∑' a : ℕ, (c a : ℝ) / ((B : ℝ) ^ a - 1)
  rw [← h]
  apply tsum_congr
  intro a
  rw [displacementKernel_eq_orbRem_sub]
  ring

theorem displacement_recurrence {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    lambertSeries B c + thinDisplacement B c (N + 1) =
      (B : ℝ) * (lambertSeries B c + thinDisplacement B c N) -
        (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + 1) : ℝ) := by
  let f : ℕ → ℝ := fun a => if a ∣ N + 1 then (c a : ℝ) else 0
  have hzero : ∀ a ∉ (N + 1).divisors, f a = 0 := by
    intro a ha
    have hd : ¬ a ∣ N + 1 := by
      intro hd
      exact ha (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    simp [f, hd]
  have hsf : Summable f := summable_of_ne_finset_zero hzero
  have hsum : (∑' a : ℕ, f a) = (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + 1) : ℝ) := by
    rw [tsum_eq_sum hzero]
    simp only [LambertDigits.Pisot.Geometry.fullDivisorSum, Int.cast_sum]
    exact sum_congr rfl (fun a ha => by simp [f, Nat.dvd_of_mem_divisors ha])
  rw [← tsum_coefficient_orbRem hB hc (N + 1), ← tsum_coefficient_orbRem hB hc N,
    ← hsum, ← tsum_mul_left, ← ((summable_coefficient_orbRem hB hc N).mul_left (B : ℝ)).tsum_sub hsf]
  apply tsum_congr
  intro a
  rw [orbRem_succ hB]
  by_cases ha : a ∣ N + 1 <;> simp [f, ha] <;> ring

theorem windowSeries_recurrence {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    windowSeries B c (N + 1) = (B : ℝ) * windowSeries B c N -
      (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + 1) : ℝ) := by
  have hb0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have h := (summable_windowSeries hB hc N).tsum_eq_zero_add
  have htail : (∑' b : ℕ, (LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (b + 1) + 1) : ℝ) /
      (B : ℝ) ^ (b + 1 + 1)) = windowSeries B c (N + 1) / B := by
    rw [windowSeries, arithmeticTail, ← tsum_div_const]
    apply tsum_congr
    intro b
    rw [show N + (b + 1) + 1 = N + 1 + b + 1 by omega, pow_succ, div_mul_eq_div_div]
  simp only [Nat.add_zero, zero_add, pow_one] at h
  rw [htail] at h
  change windowSeries B c N = _ at h
  field_simp at h
  nlinarith [h]

/-- The exact new representation of D_N in (9.1), for all N ≥ 0. -/
theorem thinDisplacement_eq_window_sub {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    thinDisplacement B c N = windowSeries B c N - lambertSeries B c := by
  have h : ∀ N : ℕ, windowSeries B c N = lambertSeries B c + thinDisplacement B c N := by
    intro N
    induction N with
    | zero =>
      simpa only [windowSeries, arithmeticTail, additiveSeries, Nat.zero_add,
        thinDisplacement_time_zero, add_zero] using fullDivisorSeries_eq_lambertSeries hB hc
    | succ N ih =>
      rw [windowSeries_recurrence hB hc, ih, ← displacement_recurrence hB hc]
  linarith [h N]

/-- The exact integer displacement for the actual arithmetic window. -/
theorem thin_displacement_window_integer {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (N : ℕ) :
    ∃ z : ℤ, ((B : ℝ) ^ N - 1) * lambertSeries B c -
      (windowSeries B c N - lambertSeries B c) = (z : ℝ) := by
  rw [← thinDisplacement_eq_window_sub hB hc]
  exact thin_displacement_integer hB hc N

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.CoefficientPolynomialBound.fullDivisorSum
#print axioms LambertDigits.Divisors.summable_fullDivisorSeries
#print axioms LambertDigits.Divisors.fullDivisorSeries_eq_lambertSeries
#print axioms LambertDigits.Divisors.summable_windowSeries
#print axioms LambertDigits.Divisors.summable_coefficient_orbRem
#print axioms LambertDigits.Divisors.tsum_coefficient_orbRem
#print axioms LambertDigits.Divisors.displacement_recurrence
#print axioms LambertDigits.Divisors.windowSeries_recurrence
#print axioms LambertDigits.Divisors.thinDisplacement_eq_window_sub
#print axioms LambertDigits.Divisors.thin_displacement_window_integer
