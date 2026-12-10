import LambertDigits.Pisot.Transfer.Basis
import Mathlib.Analysis.Subadditive

/-! # Averaging the invariant block-entropy rates

This is the second dominated-convergence step of Lemma. The
subadditive block family, its actual measurability and its uniform bound
are explicit inputs. Fekete's lemma is reused from Mathlib.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem entropy_div_bddBelow (H : ℕ → ℝ) (hH : ∀ r, 0 ≤ H r) :
    BddBelow (Set.range (fun r : ℕ => H r / (r : ℝ))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact div_nonneg (hH r) (Nat.cast_nonneg r)

theorem subadditive_entropy_rate_nonneg (H : ℕ → ℝ)
    (hsub : Subadditive H) (hH : ∀ r, 0 ≤ H r) :
    0 ≤ hsub.lim := by
  exact ge_of_tendsto (hsub.tendsto_lim (entropy_div_bddBelow H hH))
    (Eventually.of_forall fun r => div_nonneg (hH r) (Nat.cast_nonneg r))

/-- No generator or maximum-entropy theorem is assumed in this analytic step. -/
theorem averaged_subadditive_entropy_rate
    {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (H : Θ → ℕ → ℝ) (hsub : ∀ θ, Subadditive (H θ))
    (hmeas : ∀ r, Measurable (fun θ => H θ r))
    {C h : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ θ r, 0 ≤ H θ r ∧ H θ r ≤ C * (r : ℝ))
    (hlower : ∀ r : ℕ, 1 ≤ r → h ≤ (∫ θ, H θ r ∂μ) / (r : ℝ)) :
    h ≤ ∫ θ, (hsub θ).lim ∂μ := by
  have hlim (θ : Θ) : Tendsto (fun r : ℕ => H θ r / (r : ℝ)) atTop
      (𝓝 (hsub θ).lim) :=
    (hsub θ).tendsto_lim (entropy_div_bddBelow (H θ) (fun r => (hbound θ r).1))
  have hnorm (r : ℕ) (θ : Θ) : ‖H θ r / (r : ℝ)‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hbound θ r).1 (Nat.cast_nonneg r))]
    by_cases hr : r = 0
    · simpa [hr] using hC
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hr)).mpr (hbound θ r).2
  have hint : Tendsto (fun r : ℕ => ∫ θ, H θ r / (r : ℝ) ∂μ) atTop
      (𝓝 (∫ θ, (hsub θ).lim ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : Θ => C)
      (fun r => ((hmeas r).div_const (r : ℝ)).aestronglyMeasurable)
      (integrable_const C) (fun r => ae_of_all μ (hnorm r)) (ae_of_all μ hlim)
  apply ge_of_tendsto hint
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  rw [integral_div]
  exact hlower r hr

/-- If all partition rates lie below one invariant-measure entropy bound,
the averaged lower bounds force that bound to attain the full entropy. -/
theorem entropy_bound_eq_of_averaged_blocks
    {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (H : Θ → ℕ → ℝ) (hsub : ∀ θ, Subadditive (H θ))
    (hmeas : ∀ r, Measurable (fun θ => H θ r))
    {C h κ : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ θ r, 0 ≤ H θ r ∧ H θ r ≤ C * (r : ℝ))
    (hlower : ∀ r : ℕ, 1 ≤ r → h ≤ (∫ θ, H θ r ∂μ) / (r : ℝ))
    (hκ : κ ≤ h) (hrate : ∀ θ, (hsub θ).lim ≤ κ) : κ = h := by
  have hlo := averaged_subadditive_entropy_rate μ H hsub hmeas hC hbound hlower
  have hupper : (∫ θ, (hsub θ).lim ∂μ) ≤ κ := by
    have hnonneg : 0 ≤ᵐ[μ] (fun θ => (hsub θ).lim) :=
      ae_of_all μ (fun θ => subadditive_entropy_rate_nonneg (H θ) (hsub θ)
        (fun r => (hbound θ r).1))
    simpa using
      integral_mono_of_nonneg hnonneg (integrable_const κ) (ae_of_all μ hrate)
  exact le_antisymm hκ (hlo.trans hupper)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.subadditive_entropy_rate_nonneg
#print axioms LambertDigits.Pisot.Transfer.averaged_subadditive_entropy_rate
#print axioms LambertDigits.Pisot.Transfer.entropy_bound_eq_of_averaged_blocks
