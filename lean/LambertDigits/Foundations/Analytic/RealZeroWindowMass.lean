import LambertDigits.Foundations.Analytic.RealZeroWindowGeometry

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence

/-- Paper: zero:local, the exact logarithmic active
window loss, with a constant independent of the residue class and scale.
-/
theorem realZeroWindowLogLoss {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {u : ℝ} (hu : 1 ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      activeMass P (N : ℝ) - 2 -
        (∑ p ∈ realZeroActiveWindow P u N, (p : ℝ)⁻¹) ≤
          Real.log (activeMass P (N : ℝ)) / 2 + Real.log u + C := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hA : Tendsto (fun N : ℝ => activeMass P (N : ℝ)) atTop atTop :=
    activeMass_tendsto_atTop hdiv
  have hL : Tendsto (fun N : ℝ => Real.exp (Real.sqrt (activeMass P (N : ℝ))))
      atTop atTop := Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp hA)
  have hU : Tendsto (fun N : ℝ => (N : ℝ) ^ (1 / u)) atTop atTop :=
    tendsto_rpow_atTop (one_div_pos.mpr hu0)
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X₁, _hX₁, hM₁⟩ := hB 1 (by norm_num)
  obtain ⟨X₂, _hX₂, hM₂⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  refine ⟨|B| + 2, by positivity, ?_⟩
  filter_upwards [realZeroWindowGeometry P hu,
    hL.eventually_ge_atTop X₁, hU.eventually_ge_atTop X₂,
    eventually_gt_atTop (1 : ℝ)] with N hgeom hLX hUX hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hA0 : 0 ≤ activeMass P (N : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (activeMass_ge_two P (N : ℝ))
  have hsmall := (abs_le.mp (hM₁ _ hLX)).2
  have hlarge := (abs_le.mp (hM₂ _ _ hUX hgeom.2)).2
  rw [Real.log_exp, Real.log_sqrt hA0] at hsmall
  have hlogU : Real.log (Real.log ((N : ℝ) ^ (1 / u))) =
      Real.log (Real.log (N : ℝ)) - Real.log u := by
    rw [Real.log_rpow hN0, Real.log_mul (one_div_ne_zero hu0.ne')
      (Real.log_pos hN1).ne', one_div, Real.log_inv]
    ring
  rw [hlogU] at hlarge
  have hloss := (LambertDigits.Pisot.Transfer.active_window_loss (primeIndicator P)
    (Real.exp_pos _).le hgeom.1 hgeom.2).2
  rw [primeIndicatorMass_eq] at hloss
  have hw : (realZeroSmallCutoff P N : ℝ) ≤
      Real.exp (Real.sqrt (activeMass P (N : ℝ))) :=
    Nat.floor_le (Real.exp_pos _).le
  have hsub : LambertDigits.Pisot.Transfer.activeWindowPrimes (primeIndicator P)
      (Real.exp (Real.sqrt (activeMass P (N : ℝ)))) ((N : ℝ) ^ (1 / u)) ⊆
        realZeroActiveWindow P u N := by
    rw [realZeroActiveWindowEqExisting]
    intro p hp
    obtain ⟨hp, hlow, hactive⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hw.trans_lt hlow, hactive⟩
  have hsum : LambertDigits.Pisot.Transfer.activeWindowMass (primeIndicator P)
      (Real.exp (Real.sqrt (activeMass P (N : ℝ)))) ((N : ℝ) ^ (1 / u)) ≤
        ∑ p ∈ realZeroActiveWindow P u N, (p : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  linarith [le_abs_self B]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroWindowLogLoss
