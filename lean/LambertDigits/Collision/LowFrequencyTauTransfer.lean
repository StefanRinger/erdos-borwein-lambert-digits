import LambertDigits.Collision.LowFrequencyTauModel
import LambertDigits.Collision.MarksPoissonApproximation

/-!
# From the growing periodic mark cutoff to the true Poisson sum

The actual absolute weight mass
of the Poisson kernel coefficients is bounded. Returning from
`periodicMark (P X)` to the actual mark therefore costs only O(1/P),
without a factor H. This step is uniform in u and even in all mark classes.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem marks_intersection_real_tendsto :
    Tendsto (fun X : ℝ => (P X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto

theorem six_div_p_tendsto :
    Tendsto (fun X => 6 / (P X : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop marks_intersection_real_tendsto

theorem periodic_marked_poisson_sum_eq (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) :
    periodicMarkedPoissonSum R γ X u =
      periodicMarksPoissonSum (P X) R γ X u := rfl

/-- The absolute weight mass is summed before taking the limit.
The period length of the growing cutoff does not enter the cost. -/
theorem tau_periods_intersection_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ R : ℕ, ∀ γ : LambertDigits.Digits.Laws.OddResidue R,
        ‖periodicMarkedPoissonSum R γ X u - marksPoissonSum R γ X u‖ ≤ ε := by
  obtain ⟨C, hC, hGewichte⟩ := poisson_kernel_weight_norm_sum_bound
  have hRate : Tendsto (fun X => (6 / (P X : ℝ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using six_div_p_tendsto.mul_const C
  filter_upwards [L₀_tendsto.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1, eventually_H_le_sqrt,
    LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop 1,
    hRate.eventually (ge_mem_nhds hε)] with X hL hsqrt hH hP hsmall
  intro u hu R γ
  change 1 ≤ P X at hP
  rw [periodic_marked_poisson_sum_eq, norm_sub_rev]
  calc
    _ ≤ (6 / (P X : ℝ)) * ∑ b ∈ Icc 1 (H X), ‖poissonKernelWeight X u b‖ :=
      marks_poisson_sum_periodic_error hP R γ (hsqrt.trans hu.1) (hH.trans hu.1)
    _ ≤ (6 / (P X : ℝ)) * C :=
      mul_le_mul_of_nonneg_left (hGewichte X u hL) (by positivity)
    _ ≤ ε := hsmall

/-- The entire actual marked low frequency sum is close to the true
marked Poisson sum. Only Lemma remains as an input.
-/
theorem low_tau_transfer_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ∀ R : ℕ, ∀ γ : LambertDigits.Digits.Laws.OddResidue R,
        ‖deepTauContribution R γ X u - marksPoissonSum R γ X u‖ ≤ ε := by
  have he : 0 < ε / 2 := by linarith
  filter_upwards [low_tau_model_transfer_uniform hModell (ε / 2) he,
    tau_periods_intersection_uniform (ε / 2) he] with X hMod hSchnitt
  intro u hu R γ
  calc
    _ ≤ ‖deepTauContribution R γ X u - periodicMarkedPoissonSum R γ X u‖ +
        ‖periodicMarkedPoissonSum R γ X u - marksPoissonSum R γ X u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hMod u hu R γ) (hSchnitt u hu R γ)
    _ = ε := by ring

#print axioms tau_periods_intersection_uniform
#print axioms low_tau_transfer_uniform

end LambertDigits.Collision
