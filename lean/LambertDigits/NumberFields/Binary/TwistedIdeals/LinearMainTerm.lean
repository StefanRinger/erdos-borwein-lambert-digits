import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Eliminating a literal linear ideal-counting term

In the qualitative case-IV route, periodic lattice counting first yields
a coefficient `c` in the actual partial sums. Boundedness of the logarithm
of the actual twisted Euler series forces `c = 0`. This step only uses the
proved Abelian theorem for the actual Dirichlet series, and introduces no
analytic continuation or zero-free-region hypothesis.
-/

noncomputable section
open Filter Finset Asymptotics
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.TwistedIdeals

/-- A bounded actual Dirichlet series has no nonzero linear coefficient
in its actual summatory function. -/
theorem linearMainTerm_eq_zero_of_series_bounded (a : ℕ → ℂ) (c : ℂ)
    (hmean : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k) / n) atTop (𝓝 c))
    (hsum : ∀ s : ℝ, 1 < s → LSeriesSummable a s)
    (hbounded : IsBoundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ))
      (fun s : ℝ => ‖LSeries a s‖)) : c = 0 := by
  have hAbel := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div hmean hsum
  have hsmall : Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.sub_const 1).ofReal.mono_left inf_le_left :
      Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 - 1 : ℝ) : ℂ)))
  have hzero := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hsmall hbounded
  have hzero' : Tendsto (fun s : ℝ => (s - 1) * LSeries a s)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    apply hzero.congr
    intro s
    simp [Pi.smul_apply, smul_eq_mul]
  exact tendsto_nhds_unique hAbel hzero'

/-- Even a one-sided upper bound for the actual logarithm eliminates
the linear main term. The logarithm may be arbitrarily negative. -/
theorem linearMainTerm_eq_zero_of_log_bounded (a : ℕ → ℂ) (c : ℂ)
    (hmean : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k) / n) atTop (𝓝 c))
    (hsum : ∀ s : ℝ, 1 < s → LSeriesSummable a s)
    (C : ℝ) (hlog : ∀ᶠ s : ℝ in 𝓝[>] 1, Real.log ‖LSeries a s‖ ≤ C) : c = 0 := by
  apply linearMainTerm_eq_zero_of_series_bounded a c hmean hsum
  refine isBoundedUnder_of_eventually_le (a := Real.exp C) ?_
  filter_upwards [hlog] with s hs
  by_cases hz : ‖LSeries a s‖ = 0
  · rw [hz]; exact (Real.exp_pos _).le
  · have hp : 0 < ‖LSeries a s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    calc
      _ = Real.exp (Real.log ‖LSeries a s‖) := (Real.exp_log hp).symm
      _ ≤ Real.exp C := Real.exp_le_exp.mpr hs

end LambertDigits.NumberFields.Binary.TwistedIdeals
