import LambertDigits.Additive.PositiveKernelTruncation
import LambertDigits.Additive.SinglePoissonConcentration
import LambertDigits.Additive.TwoSiteMeanBounds
import LambertDigits.Additive.NonlinearParameters

/-! # Full positive mass of the actual one-site Poisson kernel -/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
constants retain their exact value under the literal Poisson law. -/
theorem singlePoissonMeanConst (μ : ℝ) (c : ℂ) :
    singlePoissonMean μ (fun _=>c)=c := by
  unfold singlePoissonMean
  rw [tsum_mul_right,←Complex.ofReal_tsum,(poisson_mass_has_sum μ).tsum_eq]
  simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the finite positive exponent sum is controlled by its two real boundary
distances and the actual centered Poisson tail. -/
theorem singlePoissonPositiveMassError :
    ∃A B : ℝ, 0<A ∧ 0<B ∧ ∀μ L h : ℝ, 0≤μ → 2≤L → 0<h →
      ∀K H : ℕ, 1≤H → (H : ℝ)≤μ-h → μ+h+(H : ℝ)≤K →
        ‖(∑k∈range (K+1),singlePoissonKernelMass μ L k)-1‖≤
          A*L/(H : ℝ)+(B+1)*μ/h^2 := by
  obtain ⟨A,hA,hcentral⟩ := positiveKernelTruncationBound
  obtain ⟨B,hB,hgrid⟩ := kernel_nat_finset_norm_bound
  obtain ⟨C,hC,hkernel⟩ := kernel_uniform_bound
  refine ⟨A,B,hA,hB,?_⟩
  intro μ L h hμ hL hh K H hH hleft hright
  have hg (z : ℕ) : ‖positiveKernelSum L K z‖≤B := by
    calc
      _ ≤ ∑k∈range (K+1),‖kernel L ((z : ℝ)-(k : ℝ))‖ := norm_sum_le _ _
      _ ≤ B := by
        simpa only [Int.cast_sub,Int.cast_natCast] using
          (hgrid L (by linarith) (range (K+1)) (z : ℤ))
  have he : (∑k∈range (K+1),singlePoissonKernelMass μ L k)=
      singlePoissonMean μ (positiveKernelSum L K) := by
    symm
    exact singlePoissonMeanFinsetSum hμ (range (K+1))
      (fun k z => kernel L ((z : ℝ)-(k : ℝ))) (fun _ => C/L)
      (fun _ _ _ => hkernel L (by linarith) _)
  have hs : singlePoissonMean μ (positiveKernelSum L K)-1=
      singlePoissonMean μ (fun z => positiveKernelSum L K z-1) := by
    have hc := complex_mean_sub (poissonDistribution μ hμ)
      (positiveKernelSum L K) (fun _=>1) (M:=max B 1)
      (fun z => (hg z).trans (le_max_left _ _))
      (fun z => by simpa using le_max_right B (1 : ℝ))
    change singlePoissonMean μ (positiveKernelSum L K)-
      singlePoissonMean μ (fun _=>1)=_ at hc
    rwa [singlePoissonMeanConst] at hc
  rw [he,hs]
  have hc : ∀z : ℕ, |(z : ℝ)-μ|≤h →
      ‖positiveKernelSum L K z-1‖≤A*L/(H : ℝ) := by
    intro z hz
    obtain ⟨hzl,hzu⟩ := abs_le.mp hz
    exact hcentral L hL K z H hH
      (by exact_mod_cast (show (H : ℝ)≤z by linarith))
      (by exact_mod_cast (show (z : ℝ)+(H : ℝ)≤K by linarith))
  have hb (z : ℕ) : ‖positiveKernelSum L K z-1‖≤B+1 := by
    simpa only [norm_one] using (norm_sub_le (positiveKernelSum L K z) (1 : ℂ)).trans (add_le_add (hg z) le_rfl)
  calc
    _ ≤ A*L/(H : ℝ)+(B+1)*singlePoissonCenteredTail μ h :=
      singlePoissonMeanTwoBounds hμ (by positivity) _ hb hc
    _ ≤ A*L/(H : ℝ)+(B+1)*(μ/h^2) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (singlePoissonCenteredTailLe hμ hh) (by linarith))
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the required kernel width is negligible against the Poisson mean scale. -/
theorem powerKernelWidthRatioTendsto :
    Tendsto (fun X => L₀ X/LambertDigits.Collision.lambda X) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<3/4)).comp
    LambertDigits.Collision.lambda_tendsto
  apply h.congr'
  filter_upwards [LambertDigits.Collision.lambda_tendsto.eventually_gt_atTop 0] with X hX
  dsimp only [Function.comp_apply,L₀]
  rw [show -(3/4 : ℝ)=1/4-1 by ring,Real.rpow_sub hX,Real.rpow_one]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the finite positive sum of actual kernel coefficients converges to one,
uniformly at all inner real scales and with the paper's exact exponent cap. -/
theorem singlePoissonPositiveMassUniform {alpha : ℝ} (ha : 1/2<alpha)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖(∑k∈range (Nonlinear.exponentCap alpha X+1),
        singlePoissonKernelMass (ModelImport.mean (twoShiftPrimeWindow X u))
          (L₀ X) k)-1‖≤ε := by
  obtain ⟨A,B,hA,hB,herror⟩ := singlePoissonPositiveMassError
  have hfirst := powerKernelWidthRatioTendsto.const_mul (16*A)
  have hsecond : Tendsto (fun X => (B+1)*128/LambertDigits.Collision.lambda X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop LambertDigits.Collision.lambda_tendsto
  have htotal : Tendsto (fun X => 16*A*(L₀ X/LambertDigits.Collision.lambda X)+
      (B+1)*128/LambertDigits.Collision.lambda X) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hfirst.add hsecond
  filter_upwards [twoSiteMeanEventuallyBounds,
    LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop 16,
    L₀_tendsto.eventually_ge_atTop 2,htotal.eventually (ge_mem_nhds hε)]
    with X hmean hscale hL hrate
  intro u hu
  let t := LambertDigits.Collision.lambda X
  let μ := ModelImport.mean (twoShiftPrimeWindow X u)
  let H : ℕ := ⌊t/8⌋₊
  have ht : 16≤t := hscale
  have htp : 0<t := by linarith
  have hHlo : t/16≤(H : ℝ) := by
    have hf := Nat.lt_floor_add_one (t/8)
    change t/8<(H : ℝ)+1 at hf
    linarith
  have hHhi : (H : ℝ)≤t/8 := Nat.floor_le (by positivity)
  have hH : 1≤H := by exact_mod_cast (show (1 : ℝ)≤H by linarith)
  have hμlo : t/2≤μ := (hmean u hu).1
  have hμhi : μ≤2*t := (hmean u hu).2
  have hcap : (3*alpha+4)*t≤(Nonlinear.exponentCap alpha X : ℝ) := Nat.le_ceil _
  have hp := herror μ (L₀ X) (t/8) (ModelImport.mean_nonneg _) hL
    (by positivity) (Nonlinear.exponentCap alpha X) H hH
    (by linarith) (by nlinarith)
  refine hp.trans (le_trans ?_ hrate)
  have hL0 : 0≤L₀ X := by linarith
  have hf : A*L₀ X/(H : ℝ)≤16*A*(L₀ X/t) := by
    calc
      _ ≤ A*L₀ X/(t/16) := div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo
      _ = _ := by ring
  have hs : (B+1)*μ/(t/8)^2≤(B+1)*128/t := by
    calc
      _ ≤ (B+1)*(2*t)/(t/8)^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hμhi (by linarith)) (sq_nonneg _)
      _ = _ := by field_simp; ring
  exact add_le_add hf hs

end LambertDigits.Additive
