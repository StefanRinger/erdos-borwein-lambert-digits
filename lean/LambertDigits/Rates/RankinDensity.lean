import LambertDigits.Rates.RankinCRT
import LambertDigits.Arithmetic.Model.DivisorDensityIdentification

/-!
# The complete two-sided Rankin bound for the actual divisor density

The finite CRT inequality is passed to the limit. In particular its
lower-parameter factor is the full `G_y`, not the weaker squarefree factor.
-/

noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Averages.Ordinary
open scoped Topology Classical

namespace LambertDigits.Rates

theorem upper_rankin_ge_one {z k : ℝ} (hz : 1 < z) {v : ℕ} (hv : k ≤ v) :
    1 ≤ Real.exp (-k * Real.log z) * z ^ v := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), ← Real.exp_add,
    Real.one_le_exp_iff]
  have hlog := Real.log_nonneg hz.le
  nlinarith

theorem lower_rankin_ge_one {y k : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {v : ℕ} (hv : (v : ℝ) ≤ k) :
    1 ≤ Real.exp (-k * Real.log y) * y ^ v := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy0, ← Real.exp_add,
    Real.one_le_exp_iff]
  have hlog := Real.log_nonpos hy0.le hy1.le
  nlinarith

/-- The two Rankin alternatives cover the literal octave event on every
complete prime-power period. -/
theorem octaveDensity_le_finiteRankin {D K : ℕ} (hK : D ≤ K)
    {z y : ℝ} (hz : 1 < z) (hy0 : 0 < y) (hy1 : y < 1) (k : ℝ) :
    octaveDensity D ≤
      Real.exp (-k * Real.log z) * rankinConditionalMean D K 1 z +
        Real.exp (-k * Real.log y) *
          ∑ d ∈ Ioc (D / 2) D, rankinConditionalMean D K d y := by
  have hpoint (n : ZMod (rankinModulus D K)) :
      (if octaveHit D n.val then (1 : ℝ) else 0) ≤
        Real.exp (-k * Real.log z) * z ^ rankinMultiplicity D K n.val +
          Real.exp (-k * Real.log y) *
            ∑ d ∈ Ioc (D / 2) D,
              if d ∣ n.val then y ^ rankinMultiplicity D K n.val else 0 := by
    have hsum0 : 0 ≤ ∑ d ∈ Ioc (D / 2) D,
        if d ∣ n.val then y ^ rankinMultiplicity D K n.val else 0 := by
      apply sum_nonneg
      intro d hd
      split_ifs <;> positivity
    by_cases hhit : octaveHit D n.val
    · rw [if_pos hhit]
      by_cases hlarge : k ≤ rankinMultiplicity D K n.val
      · exact (upper_rankin_ge_one hz hlarge).trans (le_add_of_nonneg_right (by positivity))
      · obtain ⟨d, hlo, hhi, hdiv⟩ := hhit
        have hsingle : y ^ rankinMultiplicity D K n.val ≤
            ∑ e ∈ Ioc (D / 2) D,
              if e ∣ n.val then y ^ rankinMultiplicity D K n.val else 0 := by
          have h := single_le_sum (f := fun e : ℕ =>
            if e ∣ n.val then y ^ rankinMultiplicity D K n.val else 0)
            (fun e _ => by split_ifs <;> positivity) (mem_Ioc.mpr ⟨hlo, hhi⟩)
          simpa only [if_pos hdiv] using h
        calc
          1 ≤ Real.exp (-k * Real.log y) * y ^ rankinMultiplicity D K n.val :=
            lower_rankin_ge_one hy0 hy1 (le_of_not_ge hlarge)
          _ ≤ Real.exp (-k * Real.log y) *
              ∑ e ∈ Ioc (D / 2) D,
                if e ∣ n.val then y ^ rankinMultiplicity D K n.val else 0 :=
            mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [if_neg hhit]
      positivity
  have h := rankinMean_mono hpoint
  rw [rankinMean_octaveHit hK, rankinMean_add, rankinMean_mul,
    rankinMean_mul, uniformMean_sum] at h
  simpa only [rankinConditionalMean, one_dvd, if_true] using h

/-- The complete Rankin inequality, with the exact geometric mean values. -/
theorem octaveDensity_le_completeRankin {D : ℕ} (hD : 1 ≤ D)
    {z y : ℝ} (hz1 : 1 < z) (hz2 : z < 2) (hy0 : 0 < y) (hy1 : y < 1) (k : ℝ) :
    octaveDensity D ≤
      Real.exp (-k * Real.log z) * rankinEulerProduct z D +
        Real.exp (-k * Real.log y) *
          (∑ d ∈ Ioc (D / 2) D, factorWeight y d / d) * rankinEulerProduct y D := by
  have hzlim : Tendsto (fun K : ℕ => rankinConditionalMean D K 1 z) atTop
      (𝓝 (rankinEulerProduct z D)) := by
    simpa using rankinConditionalMean_tendsto (d := 1) one_ne_zero hD
      (by linarith : 0 ≤ z) hz2
  have hylim : Tendsto
      (fun K : ℕ => ∑ d ∈ Ioc (D / 2) D, rankinConditionalMean D K d y) atTop
      (𝓝 ((∑ d ∈ Ioc (D / 2) D, factorWeight y d / d) * rankinEulerProduct y D)) := by
    rw [sum_mul]
    apply tendsto_finsetSum
    intro d hd
    exact rankinConditionalMean_tendsto
      (by have := (mem_Ioc.mp hd).1; omega) (mem_Ioc.mp hd).2 hy0.le (by linarith)
  have hlim := (hzlim.const_mul (Real.exp (-k * Real.log z))).add
    (hylim.const_mul (Real.exp (-k * Real.log y)))
  have h := ge_of_tendsto hlim (show ∀ᶠ K : ℕ in atTop,
      octaveDensity D ≤ Real.exp (-k * Real.log z) * rankinConditionalMean D K 1 z +
        Real.exp (-k * Real.log y) *
          ∑ d ∈ Ioc (D / 2) D, rankinConditionalMean D K d y by
    filter_upwards [eventually_ge_atTop D] with K hK
    exact octaveDensity_le_finiteRankin hK hz1 hy0 hy1 k)
  simpa only [mul_assoc] using h

/-- The actual density from the original arithmetic model satisfies the
complete Rankin inequality for the Erdős divisor-density bound. -/
theorem divisorDensity_le_completeRankin {D : ℕ} (hD : 1 ≤ D)
    {z y : ℝ} (hz1 : 1 < z) (hz2 : z < 2) (hy0 : 0 < y) (hy1 : y < 1) (k : ℝ) :
    LambertDigits.Arithmetic.Model.divisorDensity D ≤
      Real.exp (-k * Real.log z) * rankinEulerProduct z D +
        Real.exp (-k * Real.log y) *
          (∑ d ∈ Ioc (D / 2) D, factorWeight y d / d) * rankinEulerProduct y D := by
  rw [LambertDigits.Arithmetic.Model.divisor_density_eq_octave_density]
  exact octaveDensity_le_completeRankin hD hz1 hz2 hy0 hy1 k

end LambertDigits.Rates
