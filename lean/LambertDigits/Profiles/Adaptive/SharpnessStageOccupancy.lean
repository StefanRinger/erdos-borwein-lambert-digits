import LambertDigits.Profiles.Adaptive.CommonWindow

/-! # Every actual sampled coefficient lies in the chosen root stage -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Sharpness
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu lambda_tendsto)
open LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), the literal
the corresponding statement(c) radius is eventually at most half of the actual central scale.
-/
theorem commonRadiusLeHalfEventually :
    ∀ᶠY : ℝ in atTop,sqrt (lambda Y)*nu Y ≤ lambda Y/2 := by
  filter_upwards [Window.logOverRootTendsto.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ)<1/2)),lambda_tendsto.eventually_gt_atTop 0]
    with Y hsmall hlam
  have hsqrt := sqrt_pos.mpr hlam
  have hnu := (div_le_iff₀ hsqrt).mp hsmall
  have hmul := mul_le_mul_of_nonneg_right hnu hsqrt.le
  nlinarith [sq_sqrt hlam.le]

/-- Paper: rem:profile-window-sharpness (Remark F.34), a genuine
central arithmetic value lies between half and twice the root centre.
-/
theorem rootBandOfCentral {x h : ℝ} (hh : 0<h)
    (hdev : |x-h| ≤ h/2) :
    2*sqrt h ≤ 4*sqrt x ∧ 4*sqrt x<8*sqrt h := by
  have hx : 0 ≤ x := by have hlo := (abs_le.mp hdev).1; linarith
  have hlo := (abs_le.mp hdev).1
  have hhi := (abs_le.mp hdev).2
  have hsx := sqrt_nonneg x
  have hsh := sqrt_pos.mpr hh
  have hxsq := sq_sqrt hx
  have hhsq := sq_sqrt hh.le
  constructor <;> nlinarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), the already
proved common the corresponding statement(c) event places all K(Y) coefficients in the desired stage.
-/
theorem commonEventRootBandEventually {B : ℕ} {f : ℕ→ℕ} (hf : IsFactorCount f)
    (n₀ : ℕ) :
    ∀ᶠY : ℝ in atTop, 2*(n₀ : ℝ)<4*sqrt (lambda Y) ∧
      ∀n : ℕ,Window.commonEvent B f 1 Y n →
        ∀j : Offset (Window.offsets B Y),
          (n₀ : ℝ) ≤ 4*sqrt (f (n+j.val) : ℝ) ∧
          4*sqrt (f (n+j.val) : ℝ)<8*sqrt (lambda Y) := by
  filter_upwards [Window.commonEventInclusions (B:=B) hf (by norm_num : (0 : ℝ)<1),
    commonRadiusLeHalfEventually,lambda_tendsto.eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp lambda_tendsto).eventually_gt_atTop ((n₀ : ℝ)/2)]
    with Y hinc hrad hlam hroot
  dsimp only [Function.comp_def] at hroot
  refine ⟨by linarith,?_⟩
  intro n hn j
  have hd := (hinc n hn).1 j
  simp only [one_mul] at hd
  have hb := rootBandOfCentral hlam (hd.trans hrad)
  exact ⟨by linarith [hb.1],hb.2⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), actual
all-window stage escape has arbitrarily small original sample mass.
-/
theorem stageBandMassEventually {B : ℕ} (hB : 2 ≤ B) {f : ℕ→ℕ} (hf : IsFactorCount f)
    (n₀ : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠY : ℝ in atTop,∃hY : 2 ≤ Y,
      2*(n₀ : ℝ)<4*sqrt (lambda Y) ∧
      sampleEvent (Window.sourceSample Y hY)
        (fun n=>∃j : Offset (Window.offsets B Y),
          ¬((n₀ : ℝ) ≤ 4*sqrt (f (n+j.val) : ℝ) ∧
            4*sqrt (f (n+j.val) : ℝ)<8*sqrt (lambda Y))) ≤ ε := by
  filter_upwards [commonEventRootBandEventually (B:=B) hf n₀,
    Window.commonMassBounds hB hf (by norm_num : (0 : ℝ)<1),
    (Window.commonLossTendsto B (by norm_num : (0 : ℝ)<1)).eventually (ge_mem_nhds hε),
    eventually_ge_atTop (2 : ℝ)] with Y hband hmass hloss hY
  refine ⟨hY,hband.1,?_⟩
  calc
    _ ≤ sampleEvent (Window.sourceSample Y hY) (fun n=>¬Window.commonEvent B f 1 Y n) := by
      apply sampleEventMono
      intro n _ hn hgood
      obtain ⟨j,hj⟩ := hn
      exact hj (hband.2 n hgood j)
    _ = 1-Window.commonMass B f 1 Y := by
      rw [sampleEventComplement]
      congr 1
      exact sampleEventUniform (Window.source Y) (Window.sourceNonempty hY) _
    _ ≤ ε := by linarith [hmass.1]

end LambertDigits.Profiles.Adaptive.Sharpness
#print axioms LambertDigits.Profiles.Adaptive.Sharpness.stageBandMassEventually
