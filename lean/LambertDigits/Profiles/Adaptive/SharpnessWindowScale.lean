import LambertDigits.Profiles.Adaptive.SharpnessRootTransform

/-! # Prescribed sub-root windows and freely delayed stage thresholds -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), adding the
fixed endpoint margin does not change the prescribed sub-root decay.
-/
theorem sharpnessWindowScaleTendsto (W : ℝ → ℝ)
    (hW : Tendsto (fun x : ℝ => W x/sqrt x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (W x+1)/sqrt x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => 1/sqrt x) atTop (𝓝 0) :=
    tendsto_sqrt_atTop.const_div_atTop 1
  simpa only [add_div,zero_add] using hW.add hi

/-- Paper: rem:profile-window-sharpness (Remark F.34), every fixed
finite derivative majorant can be made small after an integer stage
endpoint, including the two-unit boundary margin used by the construction.
-/
theorem sharpnessWindowStageThreshold (W : ℝ → ℝ)
    (hW : Tendsto (fun x : ℝ => W x/sqrt x) atTop (𝓝 0))
    (L ε : ℝ) (hε : 0<ε) :
    ∃n₀ : ℕ,4≤n₀ ∧ ∀x : ℝ,0≤x → (n₀ : ℝ)-2≤4*sqrt x →
      L*((W x+1)/sqrt x)<ε := by
  have hlim := (sharpnessWindowScaleTendsto W hW).const_mul L
  simp only [mul_zero] at hlim
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  let T : ℝ := max 1 X
  let n₀ : ℕ := max 4 ⌈4*sqrt T+2⌉₊
  refine ⟨n₀,le_max_left _ _,?_⟩
  intro x hx hy
  have hn : 4*sqrt T+2≤(n₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈4*sqrt T+2⌉₊)
  have hroot : sqrt T≤sqrt x := by linarith
  have hTx : T≤x := (sqrt_le_sqrt_iff hx).mp hroot
  exact hX x ((le_max_right _ _).trans hTx)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exact
positive-root difference is bounded using the original x denominator.
-/
theorem sharpnessRootDistanceBound {x x' r : ℝ} (hx : 0<x) (hx' : 0≤x')
    (hr : 0≤r) (hd : |x'-x|≤r) :
    |4*sqrt x'-4*sqrt x|≤4*r/sqrt x := by
  have hs : 0<sqrt x := sqrt_pos.mpr hx
  have hs' : 0≤sqrt x' := sqrt_nonneg _
  have hprod : (sqrt x'-sqrt x)*(sqrt x'+sqrt x)=x'-x := by
    nlinarith [sq_sqrt hx.le,sq_sqrt hx']
  have hm : |sqrt x'-sqrt x| *(sqrt x'+sqrt x)=|x'-x| := by
    rw [←hprod,abs_mul,abs_of_nonneg (by positivity : 0≤sqrt x'+sqrt x)]
  have hsmall : |sqrt x'-sqrt x| *sqrt x≤r := by
    calc
      _ ≤ |sqrt x'-sqrt x| *(sqrt x'+sqrt x) := by gcongr; linarith
      _ = |x'-x| := hm
      _ ≤ r := hd
  have hquot := (le_div_iff₀ hs).mpr hsmall
  calc
    _ = 4*|sqrt x'-sqrt x| := by rw [←mul_sub,abs_mul]; norm_num
    _ ≤ 4*(r/sqrt x) := mul_le_mul_of_nonneg_left hquot (by norm_num)
    _ = _ := by ring

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessWindowStageThreshold
#print axioms LambertDigits.Profiles.Adaptive.sharpnessRootDistanceBound
