import LambertDigits.Additive.NonlinearCoupling
import LambertDigits.Additive.PowerOmegaTailRates
import LambertDigits.Additive.PowerSourceBoundary

/-! # Vanishing true source boundaries for the nonlinear read window -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
read length is negligible even after division by the square root of the output scale. -/
theorem readLengthOverSqrtTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (fun Y : ℝ => ((readLength alpha Y+1 : ℕ) : ℝ)/sqrt Y)
      atTop (𝓝 0) := by
  apply squeeze_zero' (by
    filter_upwards [] with Y
    exact div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)) ?_ (lambdaPowerOverSqrtTendsto 3)
  filter_upwards [offsetsCardBound ha ha3] with Y hT
  have hD := PaperParameter.D_pos Y
  have hlen : readLength alpha Y+1≤(offsets alpha Y).card := by
    rw [offsetsCard]
    nlinarith
  exact div_le_div_of_nonneg_right
    ((Nat.cast_le.mpr hlen).trans hT) (sqrt_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
power displacement cap plus one is negligible compared with sqrt X. -/
theorem displacementOverSqrtTendsto {alpha : ℝ} (ha : 0<alpha) :
    Tendsto (fun X : ℝ => ((powerSourceDisplacementCap alpha X : ℝ)+1)/sqrt X)
      atTop (𝓝 0) := by
  let C : ℝ := (2/log 2)^alpha+1
  have hlog : Tendsto (fun X : ℝ => (log X)^alpha/sqrt X) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop alpha (by norm_num : (0 : ℝ)<1/2)).tendsto_div_nhds_zero
  have hlim := hlog.const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero' (by
    filter_upwards [] with X
    positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ),lambda_tendsto.eventually_ge_atTop 0]
    with X hX hlam
  have hb := powerSourceDisplacementCapBound ha.le hX hlam
  have he : exp (alpha*lambda X)=(log X)^alpha := by
    rw [mul_comm,exp_mul,lambda,exp_log (log_pos (by linarith : 1<X))]
  rw [he] at hb
  exact (div_le_div_of_nonneg_right hb (sqrt_nonneg _)).trans_eq (by dsimp [C]; ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the larger
common cap still has a vanishing square-root quotient on the original output scale. -/
theorem extendedDisplacementOverSqrtTendsto {alpha : ℝ} (ha : 0<alpha) :
    Tendsto (fun Y : ℝ => ((powerSourceDisplacementCap alpha (3*Y) : ℝ)+1)/sqrt Y)
      atTop (𝓝 0) := by
  have h := ((displacementOverSqrtTendsto ha).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ)<3))).const_mul (sqrt 3)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  dsimp only [Function.comp_def, id_eq]
  rw [sqrt_mul (by norm_num : (0 : ℝ)≤3)]
  have h3 : sqrt (3 : ℝ)≠0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hs : sqrt Y≠0 := (sqrt_pos.mpr hY).ne'
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), this is the
actual uniform source-boundary majorant with the literal padded read length. -/
def collisionBoundaryMajorant (alpha Y : ℝ) : ℝ :=
  ((readLength alpha Y+1 : ℕ) : ℝ)*
    ((powerSourceDisplacementCap alpha (3*Y) : ℝ)+1)/Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear source-boundary majorant vanishes on every real scale. -/
theorem collisionBoundaryMajorantTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (collisionBoundaryMajorant alpha) atTop (𝓝 0) := by
  have h := (readLengthOverSqrtTendsto ha ha3).mul (extendedDisplacementOverSqrtTendsto ha)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  change _=collisionBoundaryMajorant alpha Y
  rw [div_mul_div_comm,mul_self_sqrt hY]
  rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every source
in the truly extended read interval satisfies the same explicit outer cap. -/
theorem extendedSourceDisplacementBound {alpha Y u : ℝ} (ha : 0≤alpha)
    (hY : 0≤Y) (hulo : Y≤u) (huhi : u≤2*Y)
    (hL : (readLength alpha Y : ℝ)+1≤Y) (n : ℕ)
    (hn : n∈Ioc ⌊u⌋₊ (⌊2*u⌋₊+readLength alpha Y+1)) :
    powerOmegaShift alpha n≤powerSourceDisplacementCap alpha (3*Y) := by
  have hh := mem_Ioc.mp hn
  apply powerValueMonotone ha
  apply (omega_le_natLog (by omega : n≠0)).trans
  apply Nat.log_mono_right
  apply (Nat.le_floor_iff (by positivity : (0 : ℝ)≤2*(3*Y))).mpr
  have hnR : (n : ℝ)≤(⌊2*u⌋₊ : ℝ)+(readLength alpha Y : ℝ)+1 := by exact_mod_cast hh.2
  have hfloor := Nat.floor_le (by linarith : 0≤2*u)
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
boundary term is uniformly controlled before the moving dilation average. -/
theorem collisionBoundaryLeMajorant {alpha Y u : ℝ} (hY : 0<Y) (hu : Y≤u) :
    boundedSourceCollisionBoundary (powerSourceDisplacementCap alpha (3*Y)) u
      (readLength alpha Y)≤collisionBoundaryMajorant alpha Y := by
  unfold boundedSourceCollisionBoundary collisionBoundaryMajorant
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) hY hu

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.collisionBoundaryMajorantTendsto
#print axioms LambertDigits.Additive.Nonlinear.extendedSourceDisplacementBound
