import LambertDigits.Foundations.Canonical.Binary.ProxyCollisionClosure
import LambertDigits.Foundations.Canonical.Binary.ProxyClassScales

/-!
# Integrated positive excess of actual finite-class collisions

The high-frequency import is used only for the actual artificial-unit
class tests. The low-frequency model and the far-pair remainder have
already been proved. All integrals below are genuinely locally integrable.
The source-pair quantity is independent of the artificial encoding.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyIntegratedCollision
open LambertDigits.Collision FiniteEncoding ProxyClasses ProxyFourier ProxyCollisionKernel
  ProxyHighFrequency ProxyCollisionClosure ProxyClassScales
  ProxyPairDistance ProxyDistantPairs

def finiteClassExcess (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (u : ℝ) : ℝ :=
  collisionExcess t (sourceClass sites S₀ k t x ξ)
    (collisionCenter sites S₀ k t x ξ) u

def finiteClassHigh {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (X u : ℝ) : ℂ :=
  highSum (fun θ => codeMarkTest tags (configurationUnit tags tags.bound x) (-θ))
    (codeMarkTest tags (configurationUnit tags tags.bound x))
    t ξ.val X u (Icc 1 (H X / t)) (fun q => t * q)

theorem finiteClassExcess_nonneg (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (u : ℝ) :
    0 ≤ finiteClassExcess sites S₀ k t x ξ u := collisionExcess_nonneg _ _ _ _

theorem finiteClassExcess_measurable (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) :
    Measurable (finiteClassExcess sites S₀ k t x ξ) :=
  measurable_collisionExcess _ _ _

theorem finiteClassExcess_integrable (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t)
    {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => finiteClassExcess sites S₀ k t x ξ u / u) (Set.Icc a b) :=
  collisionExcess_integrable _ _ _ ha

theorem finiteClassExcess_pointwise_le
    {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t)
    {X u ε : ℝ} (hX : 1 ≤ X) (hu : 1 ≤ u) (huX : u ≤ X)
    (hε : 0 ≤ ε) (hL : 4 ≤ L₀ X)
    (hlow : ‖kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
      (fun q => pairWeight tags (configurationUnit tags tags.bound x)
        (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
      (collisionCenter sites S₀ k t x ξ : ℂ)‖ ≤ ε) :
    finiteClassExcess sites S₀ k t x ξ u ≤ farError t X + ε +
      (1 / (t : ℝ)) * ‖finiteClassHigh tags x ξ X u‖ := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  have hp := classCollisionMean_le_short_add_far ht
    (sourceClass sites S₀ k t x ξ) X (show 0 < u by linarith)
  have hf := farMean_le t hu huX
  have he := finiteClass_full_error_le tags x ξ hL hlow
  rw [fullSum_eq_shortClassMean tags hc, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  change |shortClassMean t (sourceClass sites S₀ k t x ξ) X u -
    collisionCenter sites S₀ k t x ξ| ≤
      ε + (1 / (t : ℝ)) * ‖finiteClassHigh tags x ξ X u‖ at he
  unfold finiteClassExcess collisionExcess
  apply max_le
  · exact add_nonneg (add_nonneg (farError_nonneg t hX) hε)
      (mul_nonneg (by positivity) (norm_nonneg _))
  · have ha := le_abs_self
      (shortClassMean t (sourceClass sites S₀ k t x ξ) X u -
        collisionCenter sites S₀ k t x ξ)
    linarith

theorem finiteClassExcess_log_le
    {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t)
    {X ε : ℝ} (hX : 1 < X) (hε : 0 ≤ ε) (hL : 4 ≤ L₀ X)
    (hlow : ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
        (fun q => pairWeight tags (configurationUnit tags tags.bound x)
          (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
        (collisionCenter sites S₀ k t x ξ : ℂ)‖ ≤ ε) :
    logarithmicMean (finiteClassExcess sites S₀ k t x ξ) X ≤
      (farError t X + ε) / 2 + (1 / (t : ℝ)) *
        logarithmicMean (fun u => ‖finiteClassHigh tags x ξ X u‖) X := by
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hcst : Integrable (fun u : ℝ => (farError t X + ε) / u) (scalesMass X) :=
    weighted_integrable_on_of_local_bound measurable_const hs
      (abs_nonneg (farError t X + ε)) (fun _ _ => le_rfl)
  have hhigh : Integrable (fun u => ‖finiteClassHigh tags x ξ X u‖ / u)
      (scalesMass X) :=
    finiteClasses_highSum_norm_div_integrable tags _ _ t ξ.val
      (Icc 1 (H X / t)) (fun q => t * q) hX.le
  have hactual := finiteClassExcess_integrable sites S₀ k t x ξ (b := X) hs
  have hmono : (∫ u in Set.Icc (Real.sqrt X) X,
      finiteClassExcess sites S₀ k t x ξ u / u) ≤
      ∫ u in Set.Icc (Real.sqrt X) X,
        ((farError t X + ε) / u +
          (1 / (t : ℝ)) * (‖finiteClassHigh tags x ξ X u‖ / u)) := by
    apply integral_mono_ae hactual (hcst.add (hhigh.const_mul (1 / (t : ℝ))))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu1 : 1 ≤ u := hs.trans hu.1
    have hh := finiteClassExcess_pointwise_le tags hc x ξ hX.le hu1 hu.2 hε hL
      (hlow u hu)
    simpa only [Pi.add_apply, add_div, mul_div_assoc] using
      div_le_div_of_nonneg_right hh (show 0 ≤ u by linarith)
  simp only [scalesMass] at hcst hhigh
  rw [integral_add hcst (hhigh.const_mul (1 / (t : ℝ))), integral_const_mul] at hmono
  have hd := div_le_div_of_nonneg_right hmono (Real.log_pos hX).le
  rw [add_div, mul_div_assoc] at hd
  change logarithmicMean (finiteClassExcess sites S₀ k t x ξ) X ≤
    logarithmicMean (fun _ => farError t X + ε) X +
      (1 / (t : ℝ)) * logarithmicMean (fun u => ‖finiteClassHigh tags x ξ X u‖) X at hd
  rw [logarithmic_mean_const _ hX] at hd
  exact hd

/-- The literal finite-class pair excess has vanishing logarithmic mean.
The artificial tags disappear from the conclusion. -/
theorem finiteClass_integrated_excess (hImport : correlationImport)
    (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {sites S₀ : Finset ℕ} {k t : ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) :
    Tendsto (fun X => logarithmicMean (finiteClassExcess sites S₀ k t x ξ) X)
      atTop (𝓝 0) := by
  obtain ⟨tags⟩ := exists_primeTags (ValuationActiveTag sites S₀ k) 2
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  have hhigh : Tendsto (fun X => logarithmicMean
      (fun u => ‖finiteClassHigh tags x ξ X u‖) X) atTop (𝓝 0) :=
    binary_finiteClasses_highSum_tendsto hImport tags _ _ t ξ.val ht t ht
  have herr : Tendsto (fun X => farError t X / 2 + (1 / (t : ℝ)) *
      logarithmicMean (fun u => ‖finiteClassHigh tags x ξ X u‖) X) atTop (𝓝 0) := by
    simpa only [zero_div, mul_zero, add_zero] using
      ((farError_tendsto ht).div_const 2).add (hhigh.const_mul (1 / (t : ℝ)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [finiteClass_low_uniform hModell tags (by norm_num) hprime x ξ ε hε,
    herr.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop (1 : ℝ),
    L₀_tendsto.eventually_ge_atTop 4] with X hlow hsmall hX hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (logarithmic_mean_nonneg (finiteClassExcess_nonneg sites S₀ k t x ξ) hX.le)]
  have hh := finiteClassExcess_log_le tags (by norm_num) x ξ hX hε.le hL hlow
  linarith

#print axioms finiteClassExcess_log_le
#print axioms finiteClass_integrated_excess

end LambertDigits.Binary.ProxyIntegratedCollision
