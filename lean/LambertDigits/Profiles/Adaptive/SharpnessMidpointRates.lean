import LambertDigits.Profiles.Adaptive.SharpnessMidpointEvents
import LambertDigits.Profiles.Adaptive.ArithmeticGaussian

/-! # Uniform genuine midpoint-event rates, before the stage diagonal -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Sharpness
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu lambda_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
Poisson means tend to infinity on every original real scale.
-/
theorem poissonMeanTendsto : Tendsto Window.mu atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_
    ((Tendsto.atTop_div_const (by norm_num : (0 : ℝ)<2) lambda_tendsto))
  filter_upwards [Window.muDeviationEventually] with Y hY
  exact hY.2.2

/-- Paper: rem:profile-window-sharpness (Remark F.34), the genuine
arithmetic remainder moment is negligible relative to the Poisson mean.
-/
theorem remainderMomentRatioTendsto :
    Tendsto (fun Y=>nu Y^2/Window.mu Y) atTop (𝓝 0) := by
  have hbase : Tendsto (fun Y=>nu Y^2/lambda Y) atTop (𝓝 0) := by
    have h := Window.logOverRootTendsto.pow 2
    norm_num only [zero_pow (by decide : (2 : ℕ)≠0)] at h
    apply h.congr'
    filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hY
    rw [div_pow,sq_sqrt hY]
  apply squeeze_zero' (Eventually.of_forall (fun Y=>div_nonneg (sq_nonneg _) (Window.muNonneg _)))
    ?_ (show Tendsto (fun Y=>2*(nu Y^2/lambda Y)) atTop (𝓝 0) by
      simpa using hbase.const_mul 2)
  filter_upwards [Window.muDeviationEventually,lambda_tendsto.eventually_gt_atTop 0] with Y hmean hlam
  calc
    _ ≤ nu Y^2/(lambda Y/2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmean.2.2
    _ = _ := by ring

/-- Paper: rem:profile-window-sharpness (Remark F.34), all scale errors
in the literal midpoint estimate, retaining the original moment constant.
-/
def midpointScaleError (δ : ℝ) (R : ℕ) (Y : ℝ) : ℝ :=
  4/lambda Y^4+64*Window.remainderMomentConstant/δ^2*(nu Y^2/Window.mu Y)+
    (8*(R : ℝ)+5)*(2/sqrt (Window.mu Y))

/-- Paper: rem:profile-window-sharpness (Remark F.34), the finite
phase-uniform estimate has only vanishing real-scale remainders.
-/
theorem midpointScaleErrorTendsto (δ : ℝ) (R : ℕ) :
    Tendsto (midpointScaleError δ R) atTop (𝓝 0) := by
  have hfirst : Tendsto (fun Y=>4/lambda Y^4) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (4 : ℕ)≠0)).comp lambda_tendsto)).const_mul 4
  have hmiddle := remainderMomentRatioTendsto.const_mul (64*Window.remainderMomentConstant/δ^2)
  have hroot := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp poissonMeanTendsto)
  have hlast : Tendsto (fun Y=>(8*(R : ℝ)+5)*(2/sqrt (Window.mu Y))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using (hroot.const_mul 2).const_mul (8*(R : ℝ)+5)
  change Tendsto (fun Y=>4/lambda Y^4+64*Window.remainderMomentConstant/δ^2*(nu Y^2/Window.mu Y)+(8*(R : ℝ)+5)*(2/sqrt (Window.mu Y))) atTop (𝓝 0)
  simpa only [mul_zero,zero_add,add_zero] using (hfirst.add hmiddle).add hlast

/-- Paper: rem:profile-window-sharpness (Remark F.34), the true
arithmetic midpoint bound holds uniformly in the translated phase and offset.
-/
theorem midpointEventEventually {B : ℕ} (hB : 2 ≤ B) {f : ℕ→ℕ} (hf : IsFactorCount f)
    {R : ℕ} (hR : 0<R) {δ : ℝ} (hδ : 0<δ) (hδsmall : δ ≤ 1/2)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∃hY : 2 ≤ Y,∀j : LambertDigits.Arithmetic.Model.ModelImport.Offset (Window.offsets B Y),∀phase : ℝ,
      sampleEvent (Window.sourceSample Y hY)
        (fun n=>nearInteger phase δ (4*sqrt (f (n+j.val) : ℝ))) ≤
        (8*(R : ℝ)+5)*(8*δ)+2/(R : ℝ)^2+ε := by
  filter_upwards [Window.couplingEventually hB,Window.remainderSecondMomentEventually hB hf,
    poissonMeanTendsto.eventually_ge_atTop 2,
    poissonMeanTendsto.eventually_ge_atTop (4*(R : ℝ)^2),
    (midpointScaleErrorTendsto δ R).eventually (ge_mem_nhds hε)] with Y hC hmom hμ hlarge herr
  obtain ⟨hY,hmom⟩ := hmom
  obtain ⟨C⟩ := hC
  refine ⟨hY,?_⟩
  intro j phase
  have hfinite := midpointEventFinite hY hf C j hR hδ hδsmall hμ hlarge phase
  have hmoment := div_le_div_of_nonneg_right (hmom j)
    (sq_nonneg (δ*sqrt (Window.mu Y)/8))
  have hden : (δ*sqrt (Window.mu Y)/8)^2=δ^2*Window.mu Y/64 := by
    rw [div_pow,mul_pow,sq_sqrt (Window.muNonneg Y)]
    norm_num
  have herrorid : 4/lambda Y^4+
      Window.remainderMomentConstant*nu Y^2/(δ*sqrt (Window.mu Y)/8)^2+
      (8*(R : ℝ)+5)*(8*δ+2/sqrt (Window.mu Y))+2/(R : ℝ)^2 =
      (8*(R : ℝ)+5)*(8*δ)+2/(R : ℝ)^2+midpointScaleError δ R Y := by
    rw [hden]
    unfold midpointScaleError
    field_simp
    <;> ring
  apply hfinite.trans
  calc
    _ ≤ 4/lambda Y^4+
      Window.remainderMomentConstant*nu Y^2/(δ*sqrt (Window.mu Y)/8)^2+
      (8*(R : ℝ)+5)*(8*δ+2/sqrt (Window.mu Y))+2/(R : ℝ)^2 := by linarith
    _ = _ := herrorid
    _ ≤ _ := by linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), finitely many
actual neighbouring sources use a genuine union bound with no window-length loss.
-/
theorem midpointWindowEventEventually {B : ℕ} (hB : 2 ≤ B) {f : ℕ→ℕ} (hf : IsFactorCount f)
    {R : ℕ} (hR : 0<R) {δ : ℝ} (hδ : 0<δ) (hδsmall : δ ≤ 1/2)
    (r : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop, ∃hY : 2 ≤ Y,∀phase : ℝ,
      sampleEvent (Window.sourceSample Y hY)
        (fun n=>∃j : Fin r,nearInteger phase δ (4*sqrt (f (n+(j.val+1)) : ℝ))) ≤
        (r : ℝ)*((8*(R : ℝ)+5)*(8*δ)+2/(R : ℝ)^2)+ε := by
  have heps : 0<ε/((r : ℝ)+1) := by positivity
  filter_upwards [midpointEventEventually hB hf hR hδ hδsmall (ε/((r : ℝ)+1)) heps,
    fixedOffsetsEventually hB r] with Y hY hr
  obtain ⟨hY,hpoint⟩ := hY
  refine ⟨hY,?_⟩
  intro phase
  have hbound (j : Fin r) : sampleEvent (Window.sourceSample Y hY)
      (fun n=>nearInteger phase δ (4*sqrt (f (n+(j.val+1)) : ℝ))) ≤
      (8*(R : ℝ)+5)*(8*δ)+2/(R : ℝ)^2+ε/((r : ℝ)+1) := by
    exact hpoint ⟨j.val+1,mem_Icc.mpr ⟨by omega,by omega⟩⟩ phase
  have hunion := sampleEventFiniteUnion (Window.sourceSample Y hY) (univ : Finset (Fin r))
    (fun j n=>nearInteger phase δ (4*sqrt (f (n+(j.val+1)) : ℝ)))
  simp only [mem_univ,true_and] at hunion
  apply hunion.trans
  calc
    _ ≤ ∑_j : Fin r,((8*(R : ℝ)+5)*(8*δ)+2/(R : ℝ)^2+ε/((r : ℝ)+1)) :=
      sum_le_sum (fun j _=>hbound j)
    _ = (r : ℝ)*((8*(R : ℝ)+5)*(8*δ)+2/(R : ℝ)^2)+
      (r : ℝ)*(ε/((r : ℝ)+1)) := by simp; ring
    _ ≤ _ := by
      have hmul : (r : ℝ)*(ε/((r : ℝ)+1)) ≤ ε := by
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0<(r : ℝ)+1)).mpr
        nlinarith
      linarith

end LambertDigits.Profiles.Adaptive.Sharpness
#print axioms LambertDigits.Profiles.Adaptive.Sharpness.midpointWindowEventEventually
