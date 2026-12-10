import LambertDigits.Partial.ActiveHighFrequency

/-! # Natural positive excess for the actual active periodic source classes

The pointwise inequality bounds the low-frequency excess.
The logarithmic integration and scale-selection conclusions are omitted. -/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision MeasureTheory
open LambertDigits.Binary LambertDigits.Binary.ProxyDistantPairs
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem active_classes_excess_pointwise (f : ℕ → ℝ)
    (hf : ∀ n, f n = 0 ∨ f n = 1) {X u ε v : ℝ}
    (hX : 1 ≤ X) (hu : 1 ≤ u) (huX : u ≤ X) (hε : 0 ≤ ε) (hL : 4 ≤ L₀ X)
    (hlow : ‖d.activeProxyKernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
      (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) - (v : ℂ)‖ ≤ ε) :
    d.activeClassesExcess (fun n => f n = 1) v u ≤
      farError t X + ε + ‖d.activeProxyHighSum f X u‖ := by
  have hp := d.active_classes_collision_mean_short_far (fun n => f n = 1) X
    (show 0 < u by linarith)
  have hfars := d.active_far_mean_le hu huX
  have he : |d.activeShortMean (fun n => f n = 1) X u - v| ≤
      ε + ‖d.activeProxyHighSum f X u‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
      d.active_short_mean_low_high f hf hL]
    calc
      _ ≤ ‖d.activeProxyKernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
          (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) - (v : ℂ)‖ +
          ‖d.activeProxyHighSum f X u‖ := by
        simpa only [add_sub_right_comm] using norm_add_le
          (d.activeProxyKernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
            (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) - (v : ℂ))
          (d.activeProxyHighSum f X u)
      _ ≤ _ := add_le_add hlow le_rfl
  unfold activeClassesExcess
  apply max_le
  · exact add_nonneg (add_nonneg (farError_nonneg t hX) hε) (norm_nonneg _)
  · have ha := le_abs_self (d.activeShortMean (fun n => f n = 1) X u - v)
    linarith

end LambertDigits.NumberFields.Galois.PartiallyActiveData

namespace LambertDigits.Partial
open LambertDigits.Binary.FiniteAutocorrelation
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual active
periodic-class collision excess vanishes through all real scales.
-/
theorem classExcessTendstoOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    {M : ℕ} [NeZero M] (f : ℕ → ℝ) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) :
    Tendsto (d.activeClassesExcess (fun n => f n = 1)
      ((t : ℝ) * (residueAverage (t * M) f) ^ 2 / 2)) atTop (𝓝 0) := by
  let v : ℝ := (t : ℝ) * (residueAverage (t * M) f) ^ 2 / 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [d.active_proxy_classes_kernel_uniform f hper hf ξ hphase (ε / 3) hε3,
    hhigh (t * M)
      (Nat.mul_pos d.one_le_t (Nat.pos_of_ne_zero (NeZero.ne M))) f hper hf (ε / 3) hε3,
    (farError_tendsto d.one_le_t).eventually (gt_mem_nhds hε3),
    eventually_ge_atTop (1 : ℝ), L₀_tendsto.eventually_ge_atTop 4]
    with X hlow hhigh hfar hX hL
  have hsqrt : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hlow' : ‖d.activeProxyKernelSum X X (Icc 1 (H X / t)) (fun q => t * q)
      (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) - (v : ℂ)‖ ≤ ε / 3 := by
    simpa only [scaledCollisionCutoff, v, Complex.ofReal_div,
      Complex.ofReal_ofNat] using hlow X ⟨hsqrt, le_rfl⟩
  have hb := d.active_classes_excess_pointwise f hf hX hX le_rfl hε3.le hL hlow'
  have hhighX := hhigh X hsqrt le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (d.active_classes_excess_nonneg (fun n => f n = 1) v X)]
  linarith

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the nonhalf AS source
closes the actual periodic-class excess on every real scale.
-/
theorem activeClassExcessTendsto
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    {M : ℕ} [NeZero M] (f : ℕ → ℝ) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) :
    Tendsto (d.activeClassesExcess (fun n => f n = 1)
      ((t : ℝ) * (residueAverage (t * M) f) ^ 2 / 2)) atTop (𝓝 0) :=
  classExcessTendstoOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    f hper hf ξ hphase

end LambertDigits.Partial
