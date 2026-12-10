import LambertDigits.Foundations.Canonical.Collision.FourierTauDecomposition
import LambertDigits.Foundations.Canonical.Collision.IntegratedDeviation

/-!
# Absolute integrated deviation of the actual marked collisions

For each fixed mark class, the absolute
deviation is integrated first. The finite class sum is taken afterwards;
the subsequent scale theorem chooses one set for all R.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Collision

theorem Ctau_abs_integrable (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (c : ℝ)
    {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u - c| / u) (Set.Icc a b) := by
  have hm : Measurable (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u - c|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((measurable_Ctau R γ).sub measurable_const).norm
  apply weighted_integrable_on_of_local_bound hm ha
    (by positivity : (0 : ℝ) ≤ 4 * max b 0 + |c|)
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  rw [abs_abs]
  calc
    |LambertDigits.Sieve.Shared.Ctau R γ u - c| ≤ |LambertDigits.Sieve.Shared.Ctau R γ u| + |c| := abs_sub _ _
    _ = LambertDigits.Sieve.Shared.Ctau R γ u + |c| := by rw [abs_of_nonneg (Ctau_nonneg R γ hu0.le)]
    _ ≤ 4 * max b 0 + |c| := by
      have hh := Ctau_le_four_mul R γ hu0
      have hb := hu.2.trans (le_max_left b 0)
      linarith

theorem high_tau_contribution_div_integrable (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => highTauContribution R γ X u / (u : ℂ)) (scalesMass X) := by
  let f : ℕ → ℝ → ℝ → ℂ := fun b θ u =>
    (highFactor X b θ * normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ)
      1 0 0 (b : ℤ) u) / (u : ℂ)
  have hf (b : ℕ) : Integrable (Function.uncurry (f b))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_prod
      (fun θ => tauMarkTest R γ (-θ)) (tauMarkTest R γ)
      (fun n => ((continuous_tauMarkTest R γ n).comp continuous_neg).measurable)
      (fun n => (continuous_tauMarkTest R γ n).measurable)
      (fun θ n => tauMarkTest_bound R γ (-θ) n)
      (fun θ n => tauMarkTest_bound R γ θ n)
      (highFactor X b) (high_factor_continuous X b).measurable
      (fun θ => (norm_high_factor X b θ).le.trans (high_weight_le_one X θ)) 0 0 b hX
  have hs := integrable_finsetSum (Icc 1 (H X)) (fun b _ => (hf b).integral_prod_right)
  simpa only [f, Function.uncurry, integral_div, ← sum_div, highTauContribution, highContribution] using hs

theorem norm_high_tau_contribution_div_integrable (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => ‖highTauContribution R γ X u‖ / u) (scalesMass X) := by
  apply (high_tau_contribution_div_integrable R γ hX).norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)) hu.1
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]

theorem integrated_tau_class_upper_bound (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (c : ℝ)
    {X ε : ℝ} (hX : 1 < X) (hL : 4 ≤ L₀ X)
    (hLow : ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      ‖deepTauContribution R γ X u - (c : ℂ)‖ ≤ ε) :
    logarithmicMean (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u - c|) X ≤
      (boundaryErrorMinus X + ε) / 2 +
        logarithmicMean (fun u => ‖highTauContribution R γ X u‖) X := by
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hs0 : 0 < Real.sqrt X := lt_of_lt_of_le zero_lt_one hs
  have hc : Integrable (fun u : ℝ => (boundaryErrorMinus X + ε) / u) (scalesMass X) :=
    weighted_integrable_on_of_local_bound measurable_const hs
      (abs_nonneg (boundaryErrorMinus X + ε)) (fun _ _ => le_rfl)
  have hh := norm_high_tau_contribution_div_integrable R γ hX.le
  have hi := Ctau_abs_integrable R γ c (b := X) hs
  have hmono : (∫ u in Set.Icc (Real.sqrt X) X, |LambertDigits.Sieve.Shared.Ctau R γ u - c| / u) ≤
      ∫ u in Set.Icc (Real.sqrt X) X,
        ((boundaryErrorMinus X + ε) / u + ‖highTauContribution R γ X u‖ / u) := by
    apply integral_mono_ae hi (hc.add hh)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu1 : 1 ≤ u := hs.trans hu.1
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hbase := absolute_tau_le_frequency_error R γ c hL hu0
    have hfar := far_tau_le R γ hu1 hu.2
    have hend : (H X : ℝ) ^ 2 / u ≤ (H X : ℝ) ^ 2 / Real.sqrt X :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs0 hu.1
    have hl := hLow u hu.1 hu.2
    have hpoint : |LambertDigits.Sieve.Shared.Ctau R γ u - c| ≤
        boundaryErrorMinus X + ε + ‖highTauContribution R γ X u‖ := by
      unfold boundaryErrorMinus
      linarith
    simpa only [Pi.add_apply, add_div] using div_le_div_of_nonneg_right hpoint hu0.le
  simp only [scalesMass] at hc hh
  rw [integral_add hc hh] at hmono
  have hd := div_le_div_of_nonneg_right hmono (Real.log_pos hX).le
  rw [add_div] at hd
  change logarithmicMean (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u - c|) X ≤
    logarithmicMean (fun _ => boundaryErrorMinus X + ε) X +
      logarithmicMean (fun u => ‖highTauContribution R γ X u‖) X at hd
  rw [logarithmic_mean_const _ hX] at hd
  exact hd

theorem integrated_tau_class_of_low (hImport : correlationImport)
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (c : ℝ)
    (hLow : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X → ‖deepTauContribution R γ X u - (c : ℂ)‖ ≤ ε) :
    Tendsto (logarithmicMean (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u - c|))
      atTop (𝓝 0) := by
  have he : Tendsto (fun X => boundaryErrorMinus X / 2 +
      logarithmicMean (fun u => ‖highTauContribution R γ X u‖) X) atTop (𝓝 0) := by
    simpa only [zero_div, add_zero] using
      (boundary_error_minus_tendsto.div_const 2).add (high_frequency_tau_tendsto hImport R γ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hLow ε hε, he.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop (1 : ℝ), L₀_tendsto.eventually_ge_atTop 4] with X hl herr hX hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (logarithmic_mean_nonneg (fun u => abs_nonneg _) hX.le)]
  have hh := integrated_tau_class_upper_bound R γ c hX hL hl
  linarith

theorem logarithmic_mean_tau_sum (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ)
    {X : ℝ} (hX : 1 ≤ X) :
    logarithmicMean (absoluteTau π R) X =
      ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        logarithmicMean (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u - (π R γ) ^ 2 / 2|) X := by
  unfold logarithmicMean absoluteTau
  simp_rw [sum_div]
  rw [integral_finsetSum univ (fun γ _ =>
    Ctau_abs_integrable R γ _ (Real.one_le_sqrt.mpr hX)), sum_div]

/-- The entire marked analytic conclusion follows once the precise
low-frequency contract is supplied. The class sum is finite;
no union of frequency-dependent exceptional scales is taken. -/
theorem integrated_collision_tau_of_low (hImport : correlationImport)
    (hLow : lowFrequencyTau) : integratedCollisionTau := by
  intro R hR
  have hh (γ : LambertDigits.Digits.Laws.OddResidue R) := integrated_tau_class_of_low hImport R γ
    ((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2) (hLow R hR γ)
  have hs : Tendsto (fun X => ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
      logarithmicMean (fun u => |LambertDigits.Sieve.Shared.Ctau R γ u -
        (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2|) X) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun γ _ => hh γ)
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact (logarithmic_mean_tau_sum LambertDigits.Digits.Laws.elementaryMarkDensity R hX).symm

#print axioms integrated_collision_tau_of_low

end LambertDigits.Collision
